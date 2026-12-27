// Finite order checks for the comparison and substitution arguments.
// Run with node directed-universe-family-audit-check.js. No dependencies.
"use strict";
function check(ok) {
    if (!ok) throw new Error("failed finite order check");
}
const count = {adjunctions: 0, restrictions: 0, wholeOnly: 0,
               closureOperators: 0, partialTables: 0, skipped: 0};

// A represented judgment over three values. Memberships are bit masks.
// Two instances, with any input set and one output at each.
const below = (a,b) => (a & b) === a;
const instances = [];
for (let x = 0; x < 8; ++x)
    for (const y of [1,2,4]) instances.push([x,y]);
for (const [x,y] of instances) for (const [u,v] of instances) {
    for (let a = 0; a < 8; ++a) {
        const whole = !below(x|u,a) || below(y|v,a);
        const active = (below(x,a) ? y : 0) | (below(u,a) ? v : 0);
        let all = true;
        for (let mask = 0; mask < 4; ++mask) {
            const inputs = (mask & 1 ? x : 0) | (mask & 2 ? u : 0);
            const outputs = (mask & 1 ? y : 0) | (mask & 2 ? v : 0);
            all = all && (!below(inputs,a) || below(outputs,a));
        }
        check(all === below(active,a));
        count.restrictions++;
        if (whole && !all) count.wholeOnly++;
    }
}

// All closure systems on three values, including non-chain examples.
// One fibre of a cover with two points. The right adjoint uses intersection.
for (let m = 128; m < 256; ++m) {
    const sets = Array.from({length:8}, (_,i)=>i).filter(i=>m & (1<<i));
    if (!sets.every(a=>sets.every(b=>sets.includes(a&b)))) continue;
    const close = a => sets.reduce((acc,z)=>below(a,z) ? acc&z : acc, 7);
    for (const a of sets) for (const b of sets) for (const z of sets) {
        check(below(close(a|b),z) === (below(a,z) && below(b,z)));
        check(below(z,a&b) === (below(z,a) && below(z,b)));
        check(close(a&b)===(a&b));
        count.adjunctions++;
    }
}

// Ordered seed demands and four candidate cuts, with the greatest available.
// Every map of a partial table satisfying the unit and all pairwise tests
// must be rounding to the least adequate member of its realized image.
for (let domain = 1; domain < 16; ++domain) {
    const ds = [0,1,2,3].filter(i=>domain & (1<<i));
    for (let code=0; code < 4 ** ds.length; ++code) {
        const answers = ds.map((_,i)=>(code >> (2*i)) & 3);
        if (!ds.every((d,i)=> d <= answers[i] &&
            answers.every(a=> d > a || answers[i] <= a))) continue;
        for (const [i,d] of ds.entries())
            check(answers[i]===Math.min(...answers.filter(a=>d<=a)));
        count.partialTables++;
        if (domain===15) {
            count.closureOperators++;
            if (answers[0]===0 && answers[1]>1) count.skipped++;
        }
    }
}
check(count.closureOperators===8 && count.skipped===2);
check(count.wholeOnly>0);
console.log(JSON.stringify(count));
