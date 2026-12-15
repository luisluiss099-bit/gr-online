#!/usr/bin/env python3
# Servidor do modo online do Gangstar Rio Legacy Edition Remaster V1 (AL64), etapa 2 (1.16): a pe, carros, carona, socos e tiros.
# So repassa o estado de cada jogador para os outros (10 vezes por segundo). Nao guarda save nem nada do jogo.
# Roda no Termux, no PC (Windows/Linux/Mac com Python 3), numa VPS ou no Render (gratis, sem cartao).
# So usa a biblioteca padrao do Python.
#
#   python servidor.py                     UDP na porta 7777, ate 8 jogadores
#   python servidor.py --porta 7777 --max 16
#   python servidor.py --fantasma          cada jogador ve um "fantasma" que repete os passos dele 2 s depois
#                                          (para testar sozinho, com um celular so)
#   python servidor.py --ws 8080           tambem aceita WebSocket na porta 8080 (jogo: servidor = ws://IP:8080)
#   python servidor.py --render            modo Render: so WebSocket, na porta que o Render manda ($PORT)
#                                          (jogo: servidor = wss://SEU-SERVICO.onrender.com)
#
# Protocolo (little-endian; todo pacote comeca com b'GR', versao, tipo). No UDP, um pacote por datagrama;
# no WebSocket, um pacote por mensagem binaria.
#   1 OLA     cliente -> servidor: token u32, nome 16 bytes (UTF-8)
#   2 BEMVINDO servidor -> cliente: id u8, max u8
#   3 ESTADO  cliente -> servidor: seq u32, flags u8, x y z f32, direcao f32 (rad), velocidade f32 (cm/s)
#   4 MUNDO   servidor -> cliente: n u8, n x (id u8, seq u32, flags u8, x y z f32, direcao f32, velocidade f32)
#             10 vezes por segundo, so com quem esta a ate 300 m; nao vai quando nao ha ninguem perto
#   5 NOMES   servidor -> cliente: n u8, n x (id u8, nome 16 bytes)
#   6 TCHAU   cliente -> servidor
#   7 CHEIO   servidor -> cliente
#   8 EVENTO  cliente -> servidor: tipo u8 + dados (soco, tiro, entrar no carro); servidor -> clientes perto: id u8 + tipo + dados
#   9 ESTADO2 cliente -> servidor: ESTADO + 18 bytes (carro: modelo s16, assento s8, dono u8, angulo/vx/vy f32, arma s8, extra u8)
#  10 MUNDO2  servidor -> cliente: como o MUNDO, cada entrada com os 18 bytes do ESTADO2 (para quem manda ESTADO2)
# flags: 1 = a pe e visivel, 2 = em veiculo, 4 = morto/carregando
import argparse, asyncio, base64, collections, hashlib, os, ssl, struct, sys, time

VER = 1
OLA, BEMVINDO, ESTADO, MUNDO, NOMES, TCHAU, CHEIO, EVENTO, ESTADO2, MUNDO2 = 1, 2, 3, 4, 5, 6, 7, 8, 9, 10
EXT_VAZIO = struct.pack('<hbBfffbB', -1, -1, 255, 0.0, 0.0, 0.0, -1, 0)
EXT_TAM = len(EXT_VAZIO)
ST = struct.Struct('<IB5f')            # estado: seq, flags, x, y, z, direcao, velocidade
ENT = struct.Struct('<BIB5f')          # entrada do MUNDO
TIMEOUT = 6.0
FANTASMA_ATRASO = 2.0
RAIO_VISAO = 30000.0                   # cm: so manda quem esta a ate 300 m (o jogo mostra ate 150 m)
F_FORA = 4
ID_FANTASMA = 100                      # id do fantasma = 100 + id do jogador
WS_GUID = b'258EAFA5-E914-47DA-95CA-C5AB0DC85B11'


def log(msg):
    print(time.strftime('%H:%M:%S ') + msg, flush=True)


class Jogador:
    def __init__(self, jid, con, token, nome):
        self.id, self.con, self.token, self.nome = jid, con, token, nome
        self.visto = time.monotonic()
        self.estado = None                # (seq, flags, x, y, z, dir, vel)
        self.ext = EXT_VAZIO              # 1.16: carro, assento, arma (bytes do ESTADO2)
        self.v2 = False                   # cliente novo (manda ESTADO2, recebe MUNDO2)
        self.hist = collections.deque()   # (tempo, estado) para o fantasma


class Sala:
    """Estado do jogo, igual para UDP e WebSocket. 'con' e qualquer objeto com .enviar(bytes), .fechar() e .desc."""

    def __init__(self, maximo, fantasma):
        self.max, self.fantasma = maximo, fantasma
        self.por_con = {}
        self.ultimo_nomes = 0.0

    def livre(self):
        usados = {j.id for j in self.por_con.values()}
        return next((i for i in range(1, self.max + 1) if i not in usados), None)

    def pacote(self, con, pkt):
        if len(pkt) < 4 or pkt[:2] != b'GR' or pkt[2] != VER:
            return
        t, agora = pkt[3], time.monotonic()
        j = self.por_con.get(con)
        if t == OLA and len(pkt) >= 4 + 4 + 16:
            token = struct.unpack_from('<I', pkt, 4)[0]
            nome = pkt[8:24].split(b'\0')[0].decode('utf-8', 'replace') or 'Jogador'
            if j is None:   # mesmo jogador voltando por outra conexao (rede trocou): reaproveita o lugar
                velho = next((x for x in self.por_con.values() if x.token == token), None)
                if velho:
                    del self.por_con[velho.con]
                    if velho.con is not con:
                        velho.con.fechar()
                    velho.con = con; self.por_con[con] = j = velho
            if j is None:
                jid = self.livre()
                if jid is None:
                    con.enviar(b'GR' + bytes([VER, CHEIO])); return
                j = self.por_con[con] = Jogador(jid, con, token, nome)
                log('[+] %s entrou (id %d, %s) - %d online' % (nome, jid, con.desc, len(self.por_con)))
                self.ultimo_nomes = 0.0
            if j.nome != nome:            # trocou o nome no jogo
                log('[*] %s agora e %s' % (j.nome, nome)); j.nome = nome; self.ultimo_nomes = 0.0
            j.visto = agora
            con.enviar(b'GR' + bytes([VER, BEMVINDO, j.id, self.max]))
        elif t in (ESTADO, ESTADO2) and j and len(pkt) >= 4 + ST.size:
            j.visto = agora
            j.estado = ST.unpack_from(pkt, 4)
            if t == ESTADO2 and len(pkt) >= 4 + ST.size + EXT_TAM:
                j.v2 = True; j.ext = bytes(pkt[4 + ST.size:4 + ST.size + EXT_TAM])
            if self.fantasma:
                j.hist.append((agora, j.estado))
                while j.hist and agora - j.hist[0][0] > FANTASMA_ATRASO + 1.0:
                    j.hist.popleft()
        elif t == EVENTO and j and 5 <= len(pkt) <= 64 and j.estado:
            j.visto = agora
            pk = b'GR' + bytes([VER, EVENTO, j.id]) + bytes(pkt[4:])
            me, r2 = j.estado, RAIO_VISAO * RAIO_VISAO
            for o in self.por_con.values():
                e = o.estado
                if o is j or not o.v2 or not e: continue
                if (e[2] - me[2]) ** 2 + (e[3] - me[3]) ** 2 > r2: continue
                o.con.enviar(pk)
        elif t == TCHAU and j:
            self.sair(con, 'saiu')

    def sair(self, con, porque):
        j = self.por_con.pop(con, None)
        if j:
            log('[-] %s %s - %d online' % (j.nome, porque, len(self.por_con)))
            self.ultimo_nomes = 0.0

    def nomes_pkt(self):
        lst = []
        for j in self.por_con.values():
            lst.append(struct.pack('<B', j.id) + j.nome.encode('utf-8')[:16].ljust(16, b'\0'))
            if self.fantasma:
                lst.append(struct.pack('<B', ID_FANTASMA + j.id) + ('Fantasma ' + j.nome).encode('utf-8')[:16].ljust(16, b'\0'))
        return b'GR' + bytes([VER, NOMES, len(lst)]) + b''.join(lst)

    def tick(self):
        agora = time.monotonic()
        for con, j in list(self.por_con.items()):
            if agora - j.visto > TIMEOUT:
                self.sair(con, 'caiu (sem resposta)')
                con.fechar()
        if agora - self.ultimo_nomes > 2.0:
            self.ultimo_nomes = agora
            pk = self.nomes_pkt()
            for con in self.por_con:
                con.enviar(pk)
        # Economia de banda (o Render gratis da 5 GB/mes de saida): 10 vezes por segundo, so jogadores perto,
        # e nada para quem esta sozinho ou fora do jogo (menu, carregando). NOMES (a cada 2 s) mantem a conexao viva.
        r2 = RAIO_VISAO * RAIO_VISAO
        for con, j in self.por_con.items():
            me = j.estado
            if not me or me[1] & F_FORA:
                continue
            ents = []
            for o in self.por_con.values():
                e = o.estado
                if o is j or not e or e[1] & F_FORA: continue
                if (e[2] - me[2]) ** 2 + (e[3] - me[3]) ** 2 > r2: continue
                ents.append(ENT.pack(o.id, *e) + (o.ext if j.v2 else b''))
            if self.fantasma:
                alvo, antigo = agora - FANTASMA_ATRASO, None
                for tm, st in j.hist:
                    if tm <= alvo: antigo = st
                    else: break
                if antigo and not antigo[1] & F_FORA:
                    ents.append(ENT.pack(ID_FANTASMA + j.id, *antigo) + (EXT_VAZIO if j.v2 else b''))
            if not ents:
                continue
            ents = ents[:40]
            con.enviar(b'GR' + bytes([VER, MUNDO2 if j.v2 else MUNDO, len(ents)]) + b''.join(ents))


# ------------------------------------------------------------------ UDP
class ConUDP:
    def __init__(self, tr, addr):
        self.tr, self.addr, self.desc = tr, addr, 'UDP %s:%d' % addr[:2]

    def enviar(self, b):
        try: self.tr.sendto(b, self.addr)
        except OSError: pass

    def fechar(self):
        pass


class ProtoUDP(asyncio.DatagramProtocol):
    def __init__(self, sala):
        self.sala, self.cons = sala, {}

    def connection_made(self, tr):
        self.tr = tr

    def datagram_received(self, pkt, addr):
        con = self.cons.get(addr)
        if con is None:
            if len(self.cons) > 256:   # limpa enderecos que ja sairam
                vivos = set(self.sala.por_con)
                self.cons = {a: c for a, c in self.cons.items() if c in vivos}
            con = self.cons[addr] = ConUDP(self.tr, addr)
        self.sala.pacote(con, pkt)

    def error_received(self, exc):
        pass


# ------------------------------------------------------------------ WebSocket (RFC 6455, so o que o jogo usa)
class ConWS:
    def __init__(self, w, desc):
        self.w, self.desc, self.fechado = w, desc, False

    def quadro(self, op, dados):
        n = len(dados)
        if n < 126: cab = struct.pack('!BB', 0x80 | op, n)
        elif n < 65536: cab = struct.pack('!BBH', 0x80 | op, 126, n)
        else: cab = struct.pack('!BBQ', 0x80 | op, 127, n)
        return cab + dados

    def enviar(self, b, op=2):
        if self.fechado: return
        if self.w.transport.get_write_buffer_size() > 256 * 1024:   # cliente travado: nao acumula
            return
        try: self.w.write(self.quadro(op, b))
        except Exception: self.fechado = True

    def fechar(self):
        if not self.fechado:
            self.fechado = True
            try: self.w.write(self.quadro(8, b'')); self.w.close()
            except Exception: pass


async def ws_cliente(sala, r, w):
    peer = w.get_extra_info('peername') or ('?', 0)
    try:
        cab = await asyncio.wait_for(r.readuntil(b'\r\n\r\n'), 15)
    except Exception:
        w.close(); return
    linhas = cab.decode('latin-1').split('\r\n')
    hdr = {}
    for l in linhas[1:]:
        if ':' in l:
            k, v = l.split(':', 1); hdr[k.strip().lower()] = v.strip()
    desc = 'WS %s' % (hdr.get('x-forwarded-for', '').split(',')[0].strip() or peer[0])
    chave = hdr.get('sec-websocket-key')
    if 'websocket' not in hdr.get('upgrade', '').lower() or not chave:
        corpo = b'Servidor online do Gangstar Rio Legacy Edition Remaster V1: OK\n'
        w.write(b'HTTP/1.1 200 OK\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: %d\r\nConnection: close\r\n\r\n' % len(corpo) + corpo)
        try: await w.drain()
        except Exception: pass
        w.close(); return
    aceita = base64.b64encode(hashlib.sha1(chave.encode() + WS_GUID).digest())
    w.write(b'HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: ' + aceita + b'\r\n\r\n')
    sock = w.get_extra_info('socket')
    if sock is not None:
        try:
            import socket as _s; sock.setsockopt(_s.IPPROTO_TCP, _s.TCP_NODELAY, 1)
        except Exception: pass
    con = ConWS(w, desc)
    try:
        while True:
            b0, b1 = await asyncio.wait_for(r.readexactly(2), TIMEOUT + 4)
            op, n = b0 & 0x0f, b1 & 0x7f
            if n == 126: n = struct.unpack('!H', await r.readexactly(2))[0]
            elif n == 127: n = struct.unpack('!Q', await r.readexactly(8))[0]
            if n > 65536: break
            mask = await r.readexactly(4) if b1 & 0x80 else None
            dados = await r.readexactly(n)
            if mask:
                dados = bytes(c ^ mask[i & 3] for i, c in enumerate(dados))
            if op == 2: sala.pacote(con, dados)
            elif op == 9: con.enviar(dados, 10)          # ping -> pong
            elif op == 8: break                          # fechar
    except (asyncio.IncompleteReadError, asyncio.TimeoutError, ConnectionError, OSError):
        pass
    finally:
        if con in sala.por_con:
            sala.sair(con, 'desconectou')
        con.fechar()


# ------------------------------------------------------------------ principal
async def principal(a):
    sala = Sala(a.max, a.fantasma)
    loop = asyncio.get_running_loop()
    onde = []
    if a.porta:
        await loop.create_datagram_endpoint(lambda: ProtoUDP(sala), local_addr=('0.0.0.0', a.porta))
        onde.append('UDP %d' % a.porta)
    if a.ws:
        ctx = None
        if a.cert:
            ctx = ssl.create_default_context(ssl.Purpose.CLIENT_AUTH); ctx.load_cert_chain(a.cert, a.chave)
        await asyncio.start_server(lambda r, w: ws_cliente(sala, r, w), '0.0.0.0', a.ws, ssl=ctx)
        onde.append('%s %d' % ('WebSocket TLS' if ctx else 'WebSocket', a.ws))
    log('Servidor online AL64 (%s), ate %d jogadores%s' % (', '.join(onde), a.max, ', com fantasma' if a.fantasma else ''))
    if a.render:
        log('No jogo: servidor = wss://<nome-do-servico>.onrender.com')
    else:
        if a.porta: log('No jogo (UDP): servidor = <IP deste aparelho>:%d  (no mesmo celular: 127.0.0.1:%d)' % (a.porta, a.porta))
        if a.ws: log('No jogo (WebSocket): servidor = ws://<IP deste aparelho>:%d' % a.ws)
        log('Ctrl+C para parar.')
    while True:
        await asyncio.sleep(0.1)
        sala.tick()


def main():
    ap = argparse.ArgumentParser(description='Servidor online do Gangstar Rio Legacy Edition Remaster V1')
    ap.add_argument('--porta', type=int, default=7777, help='porta UDP (0 desliga)')
    ap.add_argument('--ws', type=int, default=0, help='porta WebSocket (0 desliga)')
    ap.add_argument('--render', action='store_true', help='Render e parecidos: so WebSocket, na porta da variavel PORT')
    ap.add_argument('--max', type=int, default=8, help='jogadores (padrao 8, maximo 32)')
    ap.add_argument('--fantasma', action='store_true', help='mostra a cada jogador um fantasma com os passos dele 2 s atrasados')
    ap.add_argument('--cert', help=argparse.SUPPRESS)   # testes: WebSocket com TLS proprio
    ap.add_argument('--chave', help=argparse.SUPPRESS)
    a = ap.parse_args()
    a.max = max(1, min(32, a.max))
    if os.environ.get('FANTASMA', '') in ('1', 'sim', 'true'):
        a.fantasma = True
    if a.render:
        a.porta, a.ws = 0, int(os.environ.get('PORT', '10000'))
    asyncio.run(principal(a))


if __name__ == '__main__':
    try:
        main()
    except KeyboardInterrupt:
        print('\nServidor parado.')
