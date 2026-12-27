"use strict";
// node directed-universe-family-splitting-check.js
// Post-typing object-grade fragment. Handles for types, terms, slots
// and point contexts refer to results of the old checks. No parser.
const reject = () => { throw new RangeError("invalid certificate"); };
function requireFact(condition) { if (!condition) reject(); }
function index(list, i) {
  requireFact(Number.isInteger(i) && i >= 0 && i < list.length);
  return list[i];
}
function plan(structural, entries, old) {
  const names = new Set(), marked = new Set();
  for (const row of structural) {
    const [kind, x] = row;
    requireFact(typeof x === "string" && row.length === 2);
    if (kind === "sort") {
      requireFact(!names.has(x));
      names.add(x);
    } else {
      // "diagonal" means the old cell with both projections and match checked.
      requireFact(kind === "diagonal" && names.has(x) && !marked.has(x));
      marked.add(x);
    }
  }
  const ordinary = [], generated = [];
  for (const e of entries) {
    requireFact(names.has(e.out));
    const determined = marked.has(e.out);
    if (e.bind !== undefined) {
      requireFact(["first","last"].includes(e.bind) &&
        determined && marked.has(e.input));
      generated.push(e);
      continue;
    }
    requireFact(e.inputs.every(p => names.has(p.sort)));
    // Infer the object fields from the whole typed telescope.
    const goals = [e.result];
    if (!determined)
      for (const field of e.theta)
        if (field.type === "star") goals.push(field.name);
    function check(goal, cert, ctx) {
      requireFact(Array.isArray(cert) && cert.length >= 2);
      const [rule, k, ...subs] = cert;
      if (rule === "input") {
        const p = index(e.inputs, k);
        requireFact(subs.length === 0 && p.term === goal && p.scopes.includes(ctx));
      } else if (rule === "fixed") {
        requireFact(subs.length === 0 && index(old.fixed,k) === goal);
      } else if (rule === "comma") {
        const row = index(old.commas,k);
        requireFact(row.scope === ctx && row.total === goal && subs.length === 2);
        check(row.base, subs[0], ctx);
        check(row.slice, subs[1], row.point);
      } else if (rule === "form") {
        const row = index(old.forms,k);
        requireFact(row.scope === ctx && row.result === goal &&
          row.slots.length === subs.length);
        row.slots.forEach(([term,scope],i) => check(term,subs[i],scope));
      } else if (rule === "move") {
        const row = index(old.ids,k);
        requireFact(row.scope === ctx && row.to === goal && subs.length === 1);
        check(row.from, subs[0], ctx);
      } else reject();
    }
    requireFact(goals.length === e.bounds.length);
    goals.forEach((g,i)=>check(g,e.bounds[i],"root"));
    (determined ? generated : ordinary).push(e);
  }
  // The probe takes the actual arguments. This partition does not drop
  // any position and it is not a dependency order between the two groups.
  return {ordinary,generated};
}

const structural = [["sort","P"],["sort","W"],["diagonal","P"]];
const old = {
  fixed:["K"],
  commas:[{scope:"root",total:"E",base:"B",slice:"a/b",point:"point"}],
  forms:[{scope:"root",result:"F",slots:[["B","root"],["A","short"]]}],
  ids:[{scope:"root",from:"K",to:"K2"}]
};
const star = name=>({name,type:"star"});
const pos = (term,sort="W",...scopes)=>({term,sort,scopes});
const p0=["input",0],p1=["input",1],total=["comma",0,p0,p1];
const comma = {out:"W",theta:[star("B"),star("E"),{name:"a",type:"map"}],
  inputs:[pos("B","P","root"),pos("a/b","W","point")],
  result:"E",bounds:[total,p0,total]};
const large = {out:"P",theta:[star("Z")],inputs:[pos("K","W","point")],
  result:"K",bounds:[["fixed",0]]};
const nested = {out:"P",theta:[star("Z")],
  inputs:[pos("B","W","root"),pos("A","W","short")],
  result:"F",bounds:[["form",0,p0,p1]]};
let checks = 0;
function test(label,expected,entries,ctx=structural) {
  let actual;
  try {
    const result = plan(ctx,entries,old);
    actual = [result.ordinary.length,result.generated.length].join("/");
  } catch (e) {
    if (!(e instanceof RangeError) || e.message !== "invalid certificate") throw e;
    actual = "reject";
  }
  if (actual !== expected) throw Error(label+" got "+actual);
  ++checks;
}
test("mutual","1/1",[comma,large]);
test("extra star","reject",[{...comma,theta:[...comma.theta,star("Z")]}]);
test("no fibre","reject",[{...comma,inputs:comma.inputs.slice(0,1)}]);
test("wrong fibre","reject",[{...comma,inputs:[comma.inputs[0],pos("a/b","W","other")]}]);
test("wrong slot","reject",[{...comma,bounds:[total,p1,total]}]);
test("nonunique large input","0/1",[large]);
test("nonunique large output","reject",[{...large,out:"W"}]);
test("unbounded grade","reject",[{...large,result:"Z"}]);
test("no diagonal","reject",[large],structural.slice(0,2));
test("forward","reject",[large],[structural[2],...structural.slice(0,2)]);
test("duplicate","reject",[large],[...structural,structural[0]]);
test("transport","0/1",[{...large,result:"K2",bounds:[["move",0,["fixed",0]]]}]);
test("wrong transport","reject",[{...large,bounds:[["move",0,["fixed",0]]]}]);
test("slots","0/1",[nested]);
test("missing slot","reject",[{...nested,bounds:[["form",0,p0]]}]);
test("long context","reject",[{...nested,inputs:[nested.inputs[0],pos("A","W","root")]}]);
for (const bind of ["first","last"]) {
  test(bind,"0/1",[{bind,out:"P",input:"P"}]);
  test(bind+" output","reject",[{bind,out:"W",input:"P"}]);
  test(bind+" input","reject",[{bind,out:"P",input:"W"}]);
}
test("unknown binder","reject",[{bind:"both",out:"P",input:"P"}]);

// Every monotone update on two predicate bits and two witness-support
// bits of the form G_i = OR of a subset of 4 fixed guards per bit.
// Compare direct simultaneous iteration, exhaustive least prefixed points,
// and the rule quantifying over every probe contained in the candidate.
// This part checks supports only. Bit order is P0 P1 W0 W1.
const guards = [[0,4,8,12],[1,4,8,5],[0,1,2,10],[2,4,6,9]];
const contains = (a,b)=>(a&b)===b;
const enabled = guards.map(row => Array.from({length:16},(_,x)=>
  row.reduce((m,g,i)=>contains(x,g)?m|(1<<i):m,0)));
function fix(f,limit) {
  let x=0;
  for(let j=0;j<=limit;j++){
    const y=f(x);
    if(y===x)return x;
    if(!contains(y,x))throw Error("decrease");
    x=y;
  }
  throw Error("height");
}
let systems=0;
for(let rules=0;rules<65536;rules++){
  function step(x) {
    let y=0;
    for(let i=0;i<4;i++) if((rules>>(4*i)) & enabled[i][x]) y|=1<<i;
    return y;
  }
  const direct=fix(step,4);
  let intersection=15;
  for(let x=0;x<16;x++) if(contains(x,step(x)))intersection&=x;
  const a=[0,1,2,3].map(t=>fix(w=>step(t|w)&12,2));
  const p=fix(m=>{
    let out=0;
    for(let t=0;t<4;t++)if(contains(m,t))out |= step(t|a[t])&3;
    return out;
  },2);
  if(direct!==intersection || direct!==(p|a[p])) throw Error("split "+rules);
  systems++;
}
// The two-element set over the one-object groupoid with swap action.
// Every fibre is inhabited. There is no section fixed by the loop.
const sections=[0,1].filter(x=>x===1-x);
if(sections.length)throw Error("support shortcut");
// Preservation on actual witnesses over closed predicates.
// P0; a,b from P0 into W0; P1 from W0; c from P1 and W0 into W1;
// P2 from W1; d from P2 into W0. Every target must have all three
// predicates. A(all) has W0 = [a,b,d], W1 = [c(a),c(b),c(d)].
// The back edge d adds a new witness after both other grades are active.
function vectors(n,k) {
  if(k===0) return [[]];
  return vectors(n,k-1).flatMap(xs=>Array.from({length:n},(_,i)=>xs.concat(i)));
}
let targets=0, mapPairs=0, lostByMerging=0;
for(let n=1;n<=3;n++)for(let m=1;m<=3;m++){
  const f0=vectors(n,3), f1=vectors(m,3);
  for(const [a,b,d] of f0)for(const c of vectors(m,n)){
    let lifts=0;
    for(const u of f0)for(const v of f1){
      ++mapPairs;
      if(u[0]!==a || u[1]!==b || u[2]!==d)continue;
      if(!v.every((z,i)=>z===c[u[i]]))continue;
      ++lifts;
    }
    if(lifts!==1)throw Error("comparison count "+lifts);
    if(a!==b)++lostByMerging;
    ++targets;
  }
}
console.log({checks,systems,swapSections:sections.length,targets,mapPairs,lostByMerging});
