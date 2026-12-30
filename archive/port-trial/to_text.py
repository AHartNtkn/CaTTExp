"""to_text.py DIR Name OUT.txt: turn DIR/NameData.v and DIR/Name_vm.v (from to_rocq.py) into
the text file that the compiled Rocq and Lean programs read."""
import re, sys
d, n, out = sys.argv[1:4]
data = open(f'{d}/{n}Data.v').read()
v = open(f'{d}/{n}_vm.v').read()
N, QN, g, t, A, qg, qA = re.search(
    r'runCertQ (\d+) its js fs (\d+) qs (\d+) (\d+) \[(.*?)\] (\d+) \[(.*?)\]', v).groups()
lines = [f'{N} {QN} {g} {t} {qg}', A.replace(';', ''), qA.replace(';', '')]
for nm in ('its', 'js', 'fs', 'qs'):
    body = re.search(r'Definition %s : list string := \[(.*?)\]%%pstring' % nm, data, re.S).group(1)
    ss = re.findall(r'"([^"]*)"', body)
    lines += [str(len(ss))] + ss
open(out, 'w').write('\n'.join(lines) + '\n')
