"""Check the split of the Agda build into archive/agda/src/Core.agda, archive/agda/src/Checks.agda and
archive/agda/src/Archive.agda.

Core.agda and Checks.agda together import the modules that spec/ cites (by path such as
`Uniform/Kernel.agda`, `Binder/BrepLim`, or by name such as
`CaTTExp.Strict.OmegaSound.sound-in`) together with their imports; Checks.agda holds the cited example modules
that only evaluate checks and take over a minute each, and nothing in Core may
import them. Archive.agda imports every other module of Everything.agda. This script
reports, with no Agda run:

  1. spec-cited modules that Core.agda and Checks.agda do not reach (move
     them to Core);
  2. modules imported directly by Archive.agda that Core.agda or Checks.agda
     already reaches
     (harmless, but they can be dropped from Archive);
  3. modules imported directly by Everything.agda (new additions that should
     go into Core.agda or Archive.agda instead);
  4. .agda files under archive/agda/src/CaTTExp that no entry point reaches, except
     archive/agda/src/CaTTExp/Generated (checked from Generated/All.agda) and the modules
     in CHECKED_SEPARATELY below, each with its reason;
  5. modules of Checks.agda that Core.agda reaches (Core would get slow).

Usage: python3 tools/agda_split_check.py   (exit status 1 if (1), (3) or (5) is nonempty)
"""
import collections
import glob
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, 'archive', 'agda', 'src')


# Modules that no entry point imports on purpose, each checked on its own.
CHECKED_SEPARATELY = {
    'CaTTExp.ConesTr2Slow':
        'about 25 min per check (contexts of several hundred thousand nodes); '
        'the same checks run compiled in tools/agda-run/ConesTr2Run.agda',
}


def module_table():
    mods = {}
    for path in glob.glob(os.path.join(SRC, '**', '*.agda'), recursive=True):
        name = os.path.relpath(path, SRC)[:-5].replace(os.sep, '.')
        text = open(path, encoding='utf8').read()
        mods[name] = set(re.findall(r'^\s*(?:open\s+)?import\s+([A-Za-z0-9_.]+)', text, re.M))
    return mods


def direct_imports(mods, name):
    return {m for m in mods.get(name, ()) if m in mods}


def closure(mods, roots):
    seen, stack = set(), list(roots)
    while stack:
        m = stack.pop()
        if m in seen or m not in mods:
            continue
        seen.add(m)
        stack.extend(mods[m])
    return seen


def spec_citations(mods):
    names = set(mods)
    suffix = collections.defaultdict(set)
    for m in names:
        parts = m.split('.')
        for i in range(1, len(parts)):
            suffix['.'.join(parts[i:])].add(m)
    cited = set()
    for path in glob.glob(os.path.join(ROOT, 'spec', '*.md')):
        text = re.sub(r'```.*', '', open(path, encoding='utf8').read())
        for span in re.findall(r'`([^`]+)`', text):
            for tok in re.split(r'[\s,;()]+', span):
                tok = re.sub(r'^src/', '', tok.strip().rstrip('.'))
                tok = re.sub(r'\.agda$', '', tok).replace('/', '.')
                if not tok:
                    continue
                parts = tok.split('.')
                for k in range(len(parts), 0, -1):
                    cand = '.'.join(parts[:k])
                    hit = {cand} if cand in names else suffix.get(cand, set())
                    if 'CaTTExp.' + cand in names:
                        hit = {'CaTTExp.' + cand}
                    if hit:
                        if len(hit) == 1:
                            cited |= hit
                        break
    return cited


def main():
    mods = module_table()
    core = closure(mods, ['Core'])
    checks_direct = direct_imports(mods, 'Checks')
    spec_side = core | closure(mods, ['Checks'])
    archive_direct = direct_imports(mods, 'Archive')
    everything_direct = direct_imports(mods, 'Everything') - {'Core', 'Checks', 'Archive'}
    reached = closure(mods, ['Everything']) | closure(mods, ['CaTTExp.Generated.All'])
    cited = spec_citations(mods) - {'Everything', 'Core', 'Checks', 'Archive'}
    cited = {m for m in cited if not m.startswith('CaTTExp.Generated.')}
    missing = sorted(m for m in cited if m not in spec_side and m in closure(mods, ['Everything']))
    redundant = sorted(archive_direct & spec_side)
    slow_core = sorted(checks_direct & core)
    loose = sorted(everything_direct)
    unreached = sorted(m for m in mods if m.startswith('CaTTExp.') and m not in reached
                       and m not in CHECKED_SEPARATELY)
    for title, items in [('spec-cited, not reached by Core.agda or Checks.agda', missing),
                         ('in Archive.agda but already reached by Core.agda or Checks.agda', redundant),
                         ('imported directly by Everything.agda', loose),
                         ('reached by no entry point (Everything, Generated/All)', unreached),
                         ('in Checks.agda but reached by Core.agda', slow_core)]:
        print(f'{title}: {len(items)}')
        for m in items:
            print('  ' + m)
    sys.exit(1 if missing or loose or slow_core else 0)


if __name__ == '__main__':
    main()
