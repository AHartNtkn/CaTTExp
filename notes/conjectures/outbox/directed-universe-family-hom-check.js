// Run with node directed-universe-family-hom-check.js.
// B has two objects with nonidentity hom H. A diagram sends the
// first object to 1, the second to F, and H to a functor v : H -> F.
// For strict finite categories a strict pullback tests the formula
// in the note when the relevant objects are gaunt.
"use strict";
function check(x) {
    if (!x) throw Error("hom comparison failed");
}
const points = [0, 1, 2];
const pairs = points.flatMap(a => points.map(b => [a,b])).filter(([a,b]) => a!==b);
const all = points.flatMap(a => points.flatMap(b => points.map(c => [a,b,c])));
function orders() {
    const results = [];
    for (let m=0; m<64; ++m) {
        const le = (a,b) => a===b ||
            pairs.some(([x,y],i) => a===x && b===y && ((m>>i)&1));
        if (pairs.some(([x,y])=>le(x,y)&&le(y,x))) continue;
        if (all.some(([a,b,c])=>le(a,b)&&le(b,c)&&!le(a,c))) continue;
        results.push(le);
    }
    return results;
}
let diagrams = 0, targets = 0, losses = 0;
const posets = orders();
check(posets.length===19);
for (const H of posets) for (const F of posets) for (const v of all) {
    if (pairs.some(([a,b])=>H(a,b)&&!F(v[a],v[b]))) continue;
    diagrams++;
    const arrows = points.flatMap(x=>points.filter(y=>F(x,y)).map(y=>[x,y]));
    for (const c of points) {
        // In the Grothendieck construction the cross arrows into c
        // are h with v(h) <= c. Its 2-cells are inequalities in H
        // with a commuting triangle, automatic in a poset.
        const groth = points.filter(h=>F(v[h],c));
        const pb = points.flatMap(h=>arrows.filter(([x,y])=>x===v[h]&&y===c)
            .map(([x,y])=>[h,x,y]));
        check(groth.length===pb.length && pb.every(([h],i)=>h===groth[i]));
        let loses = false;
        for (const [h,x,y] of pb) for (const [k,u,w] of pb) {
            const square = F(x,u) && F(y,w);
            check(H(h,k)===(H(h,k)&&square));
            if (h!==k && H(h,k)) loses = true;
        }
        targets++;
        if (loses) losses++;
    }
}
// Nonthin example. H has two parallel generators p,q : 0 -> 1.
// F has parallel u,v : a -> b, w : b -> c, distinct wu,wv : a -> c.
// The transport takes p to u and q to v. Test all candidate squares
// between cross arrows with common target c, including wrong triangles.
const transport = {p:"u", q:"v"};
const pullback = [];
for (const alpha of ["p","q"]) for (const top of ["wu","wv"]) {
    for (const left of ["u","v"]) {
        if ("w"+left!==top) continue;    // square in Arr(F), right edge id
        if (left!==transport[alpha]) continue; // match the H cell
        pullback.push([alpha,top]);
    }
}
check(JSON.stringify(pullback)===JSON.stringify([["p","wu"],["q","wv"]]));
console.log(JSON.stringify({diagrams,targets,losses,parallel:pullback.length}));
