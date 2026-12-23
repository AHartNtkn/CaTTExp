import re, sys
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import catt
TOK = re.compile(r'\s*(\(|\)|\[|\]|;|,|[A-Za-z_][A-Za-z_0-9\']*|\d+)')
def tokens(s):
    out = []; i = 0
    while i < len(s):
        m = TOK.match(s, i)
        if not m:
            if s[i:].strip() == '': break
            raise ValueError(s[i:i+40])
        out.append(m.group(1)); i = m.end()
    return out
class P:
    def __init__(s, toks): s.t = toks; s.i = 0
    def peek(s): return s.t[s.i] if s.i < len(s.t) else None
    def next(s): x = s.t[s.i]; s.i += 1; return x
    def atom(s):
        x = s.next()
        if x == '(':
            e = s.expr()
            if s.peek() == ',':
                items = [e]
                while s.peek() == ',':
                    s.next(); items.append(s.expr())
                e = ('tuple', items)
            assert s.next() == ')'
            return e
        if x == '[':
            items = []
            if s.peek() != ']':
                items.append(s.expr())
                while s.peek() == ';':
                    s.next(); items.append(s.expr())
            assert s.next() == ']'
            return ('list', items)
        if x.isdigit(): return ('num', int(x))
        return ('id', x)
    def expr(s):
        h = s.atom()
        args = []
        while s.peek() not in (None, ')', ']', ';', ','):
            args.append(s.atom())
        return ('app', h, args) if args else h
def conv(e):
    """convert to catt python syntax"""
    if e[0] == 'id':
        n = e[1]
        if n == 'star': return catt.STAR
        if n == 'empty': return ('ctx', ())
        if n == 'sub_empty': return ('sub', ())
        raise ValueError(n)
    if e[0] == 'tuple': return tuple(conv(x) for x in e[1])
    if e[0] == 'list': return [conv(x) for x in e[1]]
    if e[0] == 'num': return e[1]
    h, args = e[1][1], e[2]
    a = [conv(x) for x in args]
    if h == 'var': return ('v', a[0])
    if h == 'arr': return ('->', a[0], a[1], a[2])
    if h == 'extend': return ('ctx', a[0][1] + (a[1],))
    if h == 'sub_extend': return ('sub', a[0][1] + (a[1],))
    if h == 'coh': return catt.mk_coh(a[0][1], a[1], a[2][1])
    raise ValueError(h)
def parse_eval(text):
    i = text.index('=', text.index('     = ') )
    body = text[i+1:]
    j = body.rindex('\n     :')
    return conv(P(tokens(body[:j])).expr())
# printing to Rocq
def r_ty(A, out):
    if A == catt.STAR: return 'star'
    key = ('T', A)
    if key in out['tmemo']: return out['tmemo'][key]
    s = '(arr %s %s %s)' % (r_ty(A[1], out), r_tm(A[2], out), r_tm(A[3], out))
    if len(s) > 60:
        name = 'h%d' % len(out['defs'])
        out['defs'].append('Definition %s : Ty K := %s.' % (name, s))
        s = name
    out['tmemo'][key] = s
    return s
def r_ctx(P, out):
    key = ('C', P)
    if key in out['tmemo']: return out['tmemo'][key]
    s = '(ctx [%s])' % '; '.join(r_ty(B, out) for B in P)
    name = 'k%d' % len(out['defs'])
    out['defs'].append('Definition %s : Ctx K := %s.' % (name, s))
    out['tmemo'][key] = name
    return name
def r_tm(t, out):
    if t[0] == 'v': return '(var %d)' % t[1]
    k = id(t)
    if k in out['memo']: return out['memo'][k][1]
    s = '(coh %s %s (subs [%s]))' % (r_ctx(t[1], out), r_ty(t[2], out), '; '.join(r_tm(u, out) for u in t[3]))
    if len(s) > 120:
        name = 'g%d' % len(out['defs'])
        out['defs'].append('Definition %s : Tm K := %s.' % (name, s))
        s = name
    out['memo'][k] = (t, s)
    return s
