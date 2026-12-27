"use strict";
// Run with node directed-universe-family-places-check.js.
// Finite structural pass on the object-grade fragment after old typing.
// Strings stand for interned old expressions in their supplied scopes.
// The old traversal supplies fixed coefficients, positions, comma and
// formation rows. This file does not infer those facts from raw syntax.

function accepts(prefix, old, entry) {
  const sorts = new Set(), unique = new Set();
  for (const [kind, name] of prefix) {
    if (kind === "sort" && !sorts.has(name)) sorts.add(name);
    else if (kind === "diagonal" && sorts.has(name)) unique.add(name);
    else return false;
  }
  if (!sorts.has(entry.out)) return false;
  if (entry.bind !== undefined)
    return ["first", "last"].includes(entry.bind) &&
      unique.has(entry.out) && unique.has(entry.input);

  const {keep, extra, result, retainedStars, identity, proofs} = entry;
  // identity is the earlier syntactic comparison of the two telescopes
  // and the substitution. keep already has the substitution applied.
  const inputs = keep.concat(extra);
  if (!inputs.every(p => sorts.has(p.sort))) return false;
  if (!identity || extra.length)
    if (!unique.has(entry.out) || !extra.every(p => unique.has(p.sort)))
      return false;

  function bound(goal, tree, scope) {
    if (!Array.isArray(tree)) return false;
    const [rule, key, ...children] = tree;
    switch (rule) {
    case "fixed":
      return children.length === 0 && old.fixed.includes(goal) && key === goal;
    case "input": {
      const p = Number.isInteger(key) && inputs[key];
      return !!p && children.length === 0 && p.value === goal &&
        (p.scope === "*" || p.scope === scope);
    }
    case "comma": {
      const c = old.commas[key];
      return !!c && c.scope === scope && c.total === goal &&
        children.length === 2 && bound(c.base, children[0], scope) &&
        bound(c.slice, children[1], c.pointScope);
    }
    case "form": {
      const f = old.forms[key];
      return !!f && f.scope === scope && f.value === goal &&
        children.length === f.slots.length &&
        f.slots.every(([v, s], i) => bound(v, children[i], s));
    }
    default: return false;
    }
  }
  const goals = retainedStars.concat(result);
  return proofs.length === goals.length &&
    goals.every((goal, i) => bound(goal, proofs[i], "root"));
}

const sorts = [["sort", "W"], ["sort", "V"]];
const prefix = sorts.concat([["diagonal", "W"]]);
const old = {
  fixed: ["seed"],
  commas: [{scope:"root", pointScope:"b", base:"B", total:"E", slice:"a/b"}],
  forms: [{scope:"root", value:"F", slots:[["B","root"],["A","short"]]}]
};
const input = (sort, value, scope = "*") => ({sort,value,scope});
const base = ["input",0], fibre = ["input",1], total = ["comma",0,base,fibre];
const comma = {
  identity:true, out:"V", retainedStars:["B","E"], result:"E",
  keep:[input("V","B"),input("V","a/b","b")], extra:[], proofs:[base,total,total]
};
const mixed = {
  identity:false, out:"W", retainedStars:["A"], result:"A",
  keep:[input("V","A")], extra:[input("W","Z")], proofs:[base,base]
};
const form = {
  identity:true, out:"V", retainedStars:[], result:"F", extra:[],
  keep:[input("V","B"),input("V","A","short")], proofs:[["form",0,base,fibre]]
};
const seed = {identity:true, out:"V", retainedStars:[], result:"seed",
  keep:[], extra:[], proofs:[["fixed","seed"]]};
let count = 0;
function check(label, expected, e, earlier = prefix) {
  if (accepts(earlier, old, e) !== expected) throw Error(label);
  ++count;
}
check("comma with witnesses", true, comma, sorts);
check("no fibre", false, {...comma,keep:comma.keep.slice(0,1)});
check("wrong point", false, {...comma,keep:[comma.keep[0],input("V","a/b","other")]});
check("extra object", false, {...comma,retainedStars:["B","E","Z"],proofs:[base,total,base,total]});
check("mixed", true, mixed);
check("no projection yet", false, mixed, sorts);
check("forward citation", false, mixed, [["diagonal","W"],...sorts]);
check("lost choice of output", false, {...mixed,out:"V"});
check("lost choice of input", false, {...mixed,extra:[input("V","Z")]});
check("hidden nullary parameter", false, {...seed,identity:false});
check("fixed seed", true, seed);
check("fresh seed", false, {...seed,result:"Z",proofs:[["fixed","Z"]]});
check("nested slot", true, form);
check("missing slot", false, {...form,proofs:[["form",0,base]]});
check("longer prefix", false, {...form,keep:[form.keep[0],input("V","A","root")]});
for (const bind of ["first","last"]) {
  check(bind,true,{bind,out:"W",input:"W"});
  check(bind+" hidden inputs",false,{bind,out:"W",input:"V"});
  check(bind+" many results",false,{bind,out:"V",input:"W"});
}

// For every subset of the eight possible (h, Q) requests with h a bit,
// Q empty, singleton or repeated first grade or singleton second grade,
// compare original operations with the small presentation. Include
// multiplicities of retained witnesses and all mixed input/output supports.
let cases = 0;
const requests = [0,1].flatMap(h => [[],[0],[0,0],[1]].map(q=>({h,q})));
for(let mask=0;mask<2**requests.length;mask++){
  const actual = requests.filter((_,i)=>mask & (1<<i));
  const image = new Set(actual.map(({h,q})=>4*h+q.reduce((a,k)=>a|(1<<k),0)));
  for(let u=0;u<4;u++) for(let v=0;v<4;v++) for(let n=0;n<9;n++){
    const needed = h => (h ? Math.floor(n/3) : n%3) > 0 && !(v & (1<<h));
    const before = actual.some(({h,q})=>needed(h) && q.every(k=>u & (1<<k)));
    const after = [...image].some(i=>needed(i>>2) && ((i&3)&u)===(i&3));
    if (before !== after) throw Error("mixed support");
    ++cases;
  }
}
console.log({structural:count,mixed:cases});
