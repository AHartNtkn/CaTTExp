# write lines L as a vignette; own names already used in the library get the suffix _NUM
import re,glob,json
V='/home/user/CaTTExp/checker/vignettes/'
def write(L,num,skip=()):
    lib=set()
    for f in glob.glob(V+'[0-9]*.ktt'):
        if any(f.startswith(V+str(s)+'-') for s in skip): continue
        lib|=set(re.findall(r"^(?:let|coh|con|check) ([A-Za-z0-9_']+)",open(f).read(),re.M))
    s='\n'.join(L)+'\n'
    M=json.load(open('/mnt/project-files/checker-branches/ren2.json'))
    def rl(l):
        for a,b in M.items():
            if re.search(r"[({][^(){}:]*(?<![A-Za-z0-9_'.])"+re.escape(a)+r"(?![A-Za-z0-9_'])[^(){}:]* :",l) or re.match(r"(let|coh|con) "+re.escape(a)+r" ",l): continue
            l=re.sub(r"(?<![A-Za-z0-9_'.])"+re.escape(a)+r"(?![A-Za-z0-9_'])",b,l)
        return l
    s='\n'.join(rl(l) for l in s.split('\n'))
    own=set(re.findall(r"^(?:let|coh|con) ([A-Za-z0-9_']+)",s,re.M))
    for n in own&lib: s=re.sub(r"(?<![A-Za-z0-9_'.])"+re.escape(n)+r"(?![A-Za-z0-9_'])(?!\s*:)" if False else r"(?<![A-Za-z0-9_'])"+re.escape(n)+r"(?![A-Za-z0-9_'])",n+'_'+str(num),s)
    open(V+f'zz-{num}.ktt','w').write(s); print('renamed',sorted(own&lib))
