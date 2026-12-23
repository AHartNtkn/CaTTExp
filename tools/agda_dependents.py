"""Type-check every module that depends on a set of changed Agda modules.

A module that only Archive.agda or Checks.agda reaches is not checked by a
Core.agda run, so a change that passes Core can still break it (this
happened 2026-12-22: Binder/LiftSubExamples, reached only from Archive,
broke after a change to Binder/Sub). This script finds every module under
src/ that imports a changed module, directly or indirectly, wherever it is
reached from, and type-checks them.

Usage:
  python3 tools/agda_dependents.py [--list] [--base REF] [MODULE ...]

  MODULE   a module name (CaTTExp.Binder.Sub) or a path (archive/agda/src/CaTTExp/Binder/Sub.agda).
  --base REF
           also take as changed every .agda file that differs between REF and
           the working tree (for example --base origin/main).
  --list   only print the dependents and the modules that would be checked.
  --heap G heap for each Agda run in GB (default 9).

Only the maximal dependents are run: those that no other dependent imports.
Checking a module also checks everything it imports, so this covers every
dependent, the changed modules included. The entry points Core, Checks,
Archive and Everything are left out, because they only re-export. Exit
status 1 if any run fails. Agda must be on PATH (2.6.4 or later).
"""
import argparse
import glob
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, 'archive', 'agda', 'src')
ENTRY = {'Core', 'Checks', 'Archive', 'Everything'}
IMPORT_RE = re.compile(r'^\s*(?:open\s+)?import\s+([^\s(;]+)', re.M)
COMMENT_RE = re.compile(r'\{-.*?-\}', re.S)


def module_of(path):
    rel = os.path.relpath(os.path.abspath(path), SRC)
    return rel[:-len('.agda')].replace(os.sep, '.')


def path_of(mod):
    return os.path.join(SRC, *mod.split('.')) + '.agda'


def read_graph():
    graph = {}
    for f in glob.glob(os.path.join(SRC, '**', '*.agda'), recursive=True):
        text = COMMENT_RE.sub('', open(f, encoding='utf-8').read())
        text = '\n'.join(l.split('--', 1)[0] if l.lstrip().startswith('--') else l
                         for l in text.split('\n'))
        graph[module_of(f)] = set(IMPORT_RE.findall(text))
    return graph


def changed_from_git(base):
    out = subprocess.run(['git', 'diff', '--name-only', base, '--', 'archive/agda/src'],
                         cwd=ROOT, capture_output=True, text=True, check=True).stdout
    return {module_of(os.path.join(ROOT, p)) for p in out.split()
            if p.endswith('.agda') and os.path.exists(os.path.join(ROOT, p))}


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('modules', nargs='*')
    ap.add_argument('--base')
    ap.add_argument('--list', action='store_true')
    ap.add_argument('--heap', default='9')
    a = ap.parse_args()

    graph = read_graph()
    changed = set()
    for m in a.modules:
        changed.add(module_of(m) if m.endswith('.agda') else m)
    if a.base:
        changed |= changed_from_git(a.base)
    unknown = sorted(m for m in changed if m not in graph)
    if unknown:
        sys.exit('unknown modules: ' + ', '.join(unknown))
    if not changed:
        sys.exit('no changed modules given')

    deps = set(changed)
    grew = True
    while grew:
        grew = False
        for m, imps in graph.items():
            if m not in deps and imps & deps:
                deps.add(m)
                grew = True
    deps -= ENTRY
    maximal = sorted(m for m in deps if not any(m in graph[d] for d in deps if d != m))

    print('changed:', ', '.join(sorted(changed)))
    print('dependents (%d):' % len(deps - changed))
    for m in sorted(deps - changed):
        print('  ' + m)
    print('to check (%d maximal):' % len(maximal))
    for m in maximal:
        print('  ' + m)
    if a.list:
        return 0

    failed = []
    for m in maximal:
        print('== checking', m, flush=True)
        r = subprocess.run(['agda', '+RTS', '-M%sG' % a.heap, '-RTS', path_of(m)],
                           cwd=ROOT, capture_output=True, text=True,
                           env=dict(os.environ, LC_ALL='C.UTF-8'))
        if r.returncode != 0:
            failed.append(m)
            msg = [l for l in (r.stdout + r.stderr).split('\n') if not l.lstrip().startswith('Checking')]
            print('\n'.join(msg[:40]))
    if failed:
        print('FAILED:', ', '.join(failed))
        return 1
    print('all %d dependents type-check' % len(deps))
    return 0


if __name__ == '__main__':
    sys.exit(main())
