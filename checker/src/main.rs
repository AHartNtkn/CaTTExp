mod approx;
mod canon;
mod betacl;
mod check;
mod cyl;
mod elab;
mod gray;
mod parse;
mod pasting;
mod stats;
mod agda;
mod kexport;
mod rexport;
mod dagx;
mod insert;
mod fill;
mod cohinv;
mod slotcell;
mod sig;
mod ophead;
mod arrow;
mod cone;
mod mufirst;
mod acone;
mod acsig;
mod chain2;
mod acbeta;
mod acut;
mod adf;
mod aclamc;
mod acbca;
mod acrt;
mod grpd;
mod grpd2;
mod rewrite;
mod syntax;

use std::time::Instant;

fn fmt_size(n: u128) -> String {
    if n >= u128::MAX / 2 {
        return "overflow".into();
    }
    if n < 10_000 {
        format!("{}", n)
    } else {
        format!("{:.2e}", n as f64)
    }
}

fn main() {
    // deep terms (e.g. succ^3000) recurse deeply in the checker
    let h = std::thread::Builder::new().stack_size(4 << 30).spawn(real_main).unwrap();
    std::process::exit(h.join().unwrap_or(1));
}

fn real_main() -> i32 {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() {
        eprintln!("usage: kcheck [--quiet] [--md] [--no-lam-inv] [--pseudo-default] [--lint-marks] [--infer-marks] [--hole-sweep] [--goals] [--rw-sweep] [--rw-auto-inverse] [--serve] [--section-all] [--raw-print] [--unfold-opaque] [--opaque-all] [--agda OUT] [--dagjson DIR] FILE.ktt ...");
        return 2;
    }
    if args.iter().any(|a| a == "--serve") {
        return serve(args.iter().any(|a| a == "--no-lam-inv"));
    }
    let quiet = args.iter().any(|a| a == "--quiet");
    let md = args.iter().any(|a| a == "--md");
    let lam_inv = !args.iter().any(|a| a == "--no-lam-inv");
    let agda_out = args.iter().position(|a| a == "--agda").and_then(|i| args.get(i + 1).cloned());
    let mut export = agda::Export::new();
    let kagda_out = args.iter().position(|a| a == "--agda-kernel").and_then(|i| args.get(i + 1).cloned());
    let mut kexport = kexport::KExport::new();
    let rocq_out = args.iter().position(|a| a == "--rocq").and_then(|i| args.get(i + 1).cloned());
    let mut rexport = rexport::RExport::default();
    let dag_dir = args.iter().position(|a| a == "--dagjson").and_then(|i| args.get(i + 1).cloned());
    let mut sources: Vec<String> = vec![];
    let mut all_ok = true;
    for (fi, f) in args.iter().enumerate().filter(|(i, a)| !a.starts_with("--") && !(*i > 0 && (args[*i - 1] == "--agda" || args[*i - 1] == "--agda-kernel" || args[*i - 1] == "--rocq" || args[*i - 1] == "--dagjson"))).map(|(_, a)| a).enumerate() {
        let path = std::path::Path::new(f);
        let mut el = elab::Elab::new();
        el.ck.lam_inv = lam_inv;
        el.ck.old_inv = args.iter().any(|a| a == "--old-inv");
        el.ck.unfold_inv = !args.iter().any(|a| a == "--fold-inv");
        el.pseudo_default = args.iter().any(|a| a == "--pseudo-default");
        el.lint = args.iter().any(|a| a == "--lint-marks");
        el.infer = args.iter().any(|a| a == "--infer-marks");
        el.sweep = args.iter().any(|a| a == "--hole-sweep");
        el.section_all = args.iter().any(|a| a == "--section-all");
        el.ck.raw_print = args.iter().any(|a| a == "--raw-print");
        el.goals = args.iter().any(|a| a == "--goals");
        if args.iter().any(|a| a == "--cohinv-audit") {
            el.ck.cohinv_audit = Some((0, 0, Default::default(), 0, 0));
        }
        el.rw_sweep = args.iter().any(|a| a == "--rw-sweep");
        el.unfold_opaque = args.iter().any(|a| a == "--unfold-opaque");
        el.opaque_all = args.iter().any(|a| a == "--opaque-all");
        el.rw_auto_inverse = args.iter().any(|a| a == "--rw-auto-inverse");
        let t0 = Instant::now();
        if let Err(e) = el.run_file(path) {
            eprintln!("{}: {}", f, e);
            all_ok = false;
            continue;
        }
        let total = t0.elapsed();
        if args.iter().any(|a| a == "--canon") && !canon::run(&mut el) {
            all_ok = false;
        }
        if el.unfold_opaque {
            el.unfold_opaque_all();
            for l in &el.unfold_out {
                println!("unfold-opaque {}", l);
                if l.contains("rejected") || l.contains("unfolded term has type") {
                    all_ok = false;
                }
            }
        }
        if let Some(dir) = &dag_dir {
            let mut j = dagx::Json::default();
            let nh = j.heads(&mut el.ck, f);
            let checks = el.checks.clone();
            let mut nc = 0;
            for (label, vs, a, w) in &checks {
                if j.check(&mut el.ck, label, vs, *a, *w) {
                    nc += 1;
                } else {
                    nc += j.des_premises(&mut el.ck, label, vs, *w);
                }
            }
            let stem = path.file_stem().unwrap().to_string_lossy().to_string();
            let out = std::path::Path::new(dir).join(format!("{}.json", stem));
            std::fs::write(&out, j.render()).expect("cannot write the JSON export");
            eprintln!("wrote {}: {} heads, {} pure checks", out.display(), nh, nc);
        }
        if agda_out.is_some() {
            sources.push(f.clone());
            let prefix = format!("f{}", fi);
            for h in 0..el.ck.st.heads.len() as u32 {
                if let Err(e) = export.head(&mut el.ck, &prefix, h, true) {
                    eprintln!("{}: head {} not exported: {}", f, h, e);
                }
            }
            for (label, vs, _, w) in el.checks.clone() {
                export.marks(&mut el.ck, &prefix, &label, &vs, w);
            }
        }
        if kagda_out.is_some() {
            if agda_out.is_none() {
                sources.push(f.clone());
            }
            let prefix = format!("f{}", fi);
            kexport.begin_file();
            for (label, vs, a, w) in el.checks.clone() {
                kexport.check(&mut el.ck, &prefix, &label, &vs, a, w);
            }
            for (label, vs, a, w) in el.rejected.clone() {
                kexport.reject(&mut el.ck, &prefix, &label, &vs, a, w);
            }
        }
        if rocq_out.is_some() {
            rexport.begin_file();
            for (label, vs, a, w) in el.checks.clone() {
                rexport.check(&mut el.ck, &label, &vs, a, w);
            }
            for (label, vs, a, w) in el.rejected.clone() {
                rexport.reject(&mut el.ck, &label, &vs, a, w);
            }
            let mut hs: Vec<_> = el.ck.heads.keys().copied().collect();
            hs.sort();
            for h in hs {
                let name = el.ck.st.head_names.get(&h).cloned().unwrap_or(format!("#{}", h));
                rexport.head(&mut el.ck, &name, h, true);
            }
            for (label, h) in el.rejected_heads.clone() {
                rexport.head(&mut el.ck, &label, h, false);
            }
        }
        if md {
            println!("| item | line | result | check time | DAG nodes | tree size | heads |");
            println!("|---|---|---|---|---|---|---|");
        }
        let mut fails = 0;
        for r in &el.results {
            if !r.ok {
                fails += 1;
            }
            if quiet && r.ok {
                continue;
            }
            let status = match (r.ok, r.expect_fail) {
                (true, false) => "ok",
                (true, true) => "rejected (expected)",
                (false, false) => "FAILED",
                (false, true) => "ACCEPTED (expected rejection)",
            };
            let time = if r.micros < 1000 { format!("{} µs", r.micros) } else { format!("{:.1} ms", r.micros as f64 / 1000.0) };
            if md {
                println!(
                    "| `{}` | {}:{} | {} | {} | {} | {} | {} |",
                    r.name, r.file, r.line, status, time, r.dag, fmt_size(r.tree), r.heads
                );
            } else {
                println!(
                    "{:<44} {:>18}:{:<4} {:<22} {:>10}  dag {:>6}  tree {:>9}  heads {:>3}",
                    r.name, r.file, r.line, status, time, r.dag, fmt_size(r.tree), r.heads
                );
            }
            // the producer lines describe an accepted term; a rejected item's
            // speculative insertions are not reported (review N1 of PR 1054)
            let accepted = r.ok != r.expect_fail;
            if !accepted {
            } else if r.holes > 0 || r.lifts > 0 {
                let mut v = vec![];
                if r.holes > 0 { v.push(format!("{} hole{} filled", r.holes, if r.holes == 1 { "" } else { "s" })); }
                if r.lifts > 0 { v.push(format!("{} lift{} or famil{} by cases", r.lifts, if r.lifts == 1 { "" } else { "s" }, if r.lifts == 1 { "y" } else { "ies" })); }
                println!("    └ {} (S73(a)); {} coherence head{} produced; re-checked by the kernel", v.join(", "), r.inserted, if r.inserted == 1 { "" } else { "s" });
            } else if r.inserted > 0 {
                println!("    └ {} coherence head{} inserted (T₁), re-checked by the kernel", r.inserted, if r.inserted == 1 { "" } else { "s" });
            }
            if accepted && r.rewrites > 0 {
                println!("    └ {} cell{} applied by rw, re-checked by the kernel", r.rewrites, if r.rewrites == 1 { "" } else { "s" });
            }
            if accepted && r.curried > 0 {
                println!("    └ {} currying step{} inserted (Q8.3), re-checked by the kernel", r.curried, if r.curried == 1 { "" } else { "s" });
            }
            if r.trw.iter().any(|x| *x > 0) {
                let lab = ["declared filler", "head telescope parameter", "T-cum built from registered lemmas", "T-lim built (n ≤ −1)", "T-init (refused)", "the μ's own sq (refused)"];
                let v: Vec<String> = (0..6).filter(|i| r.trw[*i] > 0).map(|i| format!("{} {}", r.trw[i], lab[i])).collect();
                println!("    └ truncation witnesses (S74): {}; each a kernel term whose type the kernel checks", v.join(", "));
            }
            for rep in &r.reports {
                println!("    └ {}", rep);
            }
            if !r.msg.is_empty() && (!r.ok || r.expect_fail || r.msg.starts_with("contracted context in the order")) {
                println!("    └ {}", r.msg);
            }
        }
        if let Some((ok, no, why, mx, tot)) = &el.ck.cohinv_audit {
            println!("cohinv-audit: built {} not {} given {} legacy {} datum {} maxdag {} totaldag {}", ok, no, el.ck.cohinv_given, el.ck.cohinv_legacy, el.ck.cohinv_datum, mx, tot);
            let mut lk: Vec<_> = el.ck.cohinv_legacy_kinds.iter().collect();
            lk.sort();
            for (k, n) in lk {
                println!("    └ legacy {} × {}", n, k);
            }
            let mut w: Vec<_> = why.iter().collect();
            w.sort_by(|a, b| b.1.cmp(a.1));
            for (k, n) in w.iter().take(8) {
                println!("    └ {} × {}", n, k);
            }
        }
        println!(
            "{}: {} items, {} failed, total {:.1} ms, {} distinct term nodes, {} coherence heads checked",
            f,
            el.results.len(),
            fails,
            total.as_secs_f64() * 1000.0,
            el.ck.st.tms.len(),
            el.ck.cnt.heads_checked
        );
        for l in &el.lint_out {
            println!("lint {}", l);
        }
        if el.sweep {
            let mut tally: std::collections::BTreeMap<String, usize> = Default::default();
            for (item, h, v) in &el.sweep_out {
                let key = if v.starts_with("filled (") { v.clone() } else if v.starts_with("not filled") { "not filled".into() } else if v.starts_with("filled, but") { "filled, item fails".into() } else if v.starts_with("no type known") { "no type known at the hole".into() } else { v.clone() };
                *tally.entry(key).or_default() += 1;
                if !v.starts_with("filled (") {
                    println!("sweep {} [{}]: {}", item, h, v);
                }
            }
            println!("sweep {}: {} sites, {:?}", f, el.sweep_out.len(), tally);
        }
        if el.rw_sweep {
            let (mut n, mut okc, mut okn) = (0, 0, 0);
            for (item, k, vs) in &el.rw_sweep_out {
                n += 1;
                if vs[0] == "cells: ok" { okc += 1; }
                if vs[1] == "names: ok" || (vs[1] == "names: same as cells" && vs[0] == "cells: ok") { okn += 1; }
                println!("rw-sweep {} [{} cell{}]: {}", item, k, if *k == 1 { "" } else { "s" }, vs.join("; "));
            }
            println!("rw-sweep {}: {} items, {} re-proved by rw over their cells, {} by lemma names", f, n, okc, okn);
        }
        if fails > 0 {
            all_ok = false;
        }
    }
    if let Some(out) = agda_out {
        let stem = std::path::Path::new(&out).file_stem().unwrap().to_string_lossy().to_string();
        std::fs::write(&out, export.module(&stem, &sources)).expect("cannot write the Agda module");
        eprintln!(
            "wrote {}: {} heads, {} accepted, {} mark claims ({} checks skipped: context not pure)",
            out, export.n_heads, export.n_accepted, export.n_marks, export.n_mark_skipped
        );
    }
    if let Some(out) = rocq_out {
        std::fs::write(&out, &rexport.out).expect("cannot write the export");
        eprintln!("wrote {}: {} accepted items, {} refused items; not exported:", out, rexport.accepted, rexport.refused);
        for (why, n) in &rexport.skipped {
            eprintln!("  {:4} {}", n, why);
        }
        if std::env::var("KEXPORT_VERBOSE").is_ok() {
            for (l, w) in &rexport.skipped_items {
                eprintln!("  skipped {}: {}", l, w);
            }
        }
    }
    if let Some(out) = kagda_out {
        let stem = std::path::Path::new(&out).file_stem().unwrap().to_string_lossy().to_string();
        std::fs::write(&out, kexport.module(&stem, &sources)).expect("cannot write the Agda module");
        eprintln!("wrote {}: {} checks, {} inv claims, {} negative controls; not exported: {:?}", out, kexport.n_checks, kexport.n_marks, kexport.n_rejects, kexport.skipped);
        if std::env::var("KEXPORT_VERBOSE").is_ok() {
            for (l, w) in &kexport.skipped_items {
                eprintln!("  skipped {}: {}", l, w);
            }
        }
    }
    if all_ok { 0 } else { 1 }
}

/// `--serve` (S75(d)): a goal query loop for an editor. Each input line is
/// `FILE:LINE` (or `FILE`); the file is re-checked from disk with the goal
/// display on, and the answer is the item that contains LINE (the last item
/// starting at or before it in FILE): its verdict, message, goal displays
/// and rw traces, then a line `--END--`. With no LINE, every item that
/// failed or has a goal display. Checking is from scratch each time
/// (milliseconds on the vignettes), so edits are always seen.
fn serve(no_lam_inv: bool) -> i32 {
    use std::io::{BufRead, Write};
    let stdin = std::io::stdin();
    let mut out = std::io::stdout();
    for line in stdin.lock().lines() {
        let Ok(q) = line else { break };
        let q = q.trim();
        if q.is_empty() {
            continue;
        }
        if q == "quit" {
            break;
        }
        let (f, at) = match q.rsplit_once(':') {
            Some((f, l)) if l.parse::<usize>().is_ok() => (f.to_string(), Some(l.parse::<usize>().unwrap())),
            _ => (q.to_string(), None),
        };
        let path = std::path::Path::new(&f);
        let mut el = elab::Elab::new();
        el.ck.lam_inv = !no_lam_inv;
        el.goals = true;
        let fname = path.file_name().map(|s| s.to_string_lossy().to_string()).unwrap_or_default();
        match el.run_file(path) {
            Err(e) => {
                let _ = writeln!(out, "error {}", e);
            }
            Ok(()) => {
                let mine: Vec<&stats::ItemResult> = el.results.iter().filter(|r| r.file == fname).collect();
                let pick: Vec<&stats::ItemResult> = match at {
                    Some(l) => mine.iter().filter(|r| r.line <= l).max_by_key(|r| r.line).into_iter().copied().collect(),
                    None => mine.iter().filter(|r| !r.ok || r.reports.iter().any(|x| x.starts_with("goal") || x.starts_with("rw at"))).copied().collect(),
                };
                if pick.is_empty() {
                    let _ = writeln!(out, "no item at {}", q);
                }
                for r in pick {
                    let status = match (r.ok, r.expect_fail) {
                        (true, false) => "ok",
                        (true, true) => "rejected (expected)",
                        (false, false) => "FAILED",
                        (false, true) => "ACCEPTED (expected rejection)",
                    };
                    let _ = writeln!(out, "{}:{} {}: {}", r.file, r.line, r.name, status);
                    for rep in &r.reports {
                        let _ = writeln!(out, "  {}", rep);
                    }
                    if !r.msg.is_empty() && (!r.ok || r.expect_fail) {
                        let _ = writeln!(out, "  {}", r.msg);
                    }
                }
            }
        }
        let _ = writeln!(out, "--END--");
        let _ = out.flush();
    }
    0
}
