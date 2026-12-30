//! `draw{ … }`, `layers{ … }` and `drag` (S198, notes/drawn-two-cells.md §8):
//! the rows of a picture to a layout. The layouts are in `draw.rs`.

use super::*;
use crate::draw::{Layer, Layout};

enum Piece {
    /// `_`: one wire
    Any,
    /// a map, the wires that it is composed of
    Wires(Vec<TmId>),
    Vertex(TmId, Vec<TmId>, Vec<TmId>),
}

impl Elab {
    /// The rows of `draw{…}` (heights false) or `layers{…}` as a 2-cell. In a
    /// row with several vertices the right one comes first. The expected type
    /// gives the source word when the first row does not, and the bracketing
    /// of both ends.
    pub(super) fn draw_expr(&mut self, heights: bool, rows: &[Vec<Expr>], line: usize, want: Option<TyId>) -> R<TmId> {
        let at = |e: String| if e.starts_with("line ") { e } else { format!("line {}: {}", line, e) };
        let ends = match want {
            Some(w) if self.ck.is_two_cell(w) => Some(self.ck.arr_parts(w, "a drawing").map_err(at)?),
            Some(w) => return Err(at(format!("a drawing is a 2-cell between maps, and {} is expected", self.ck.pp_ty(w)))),
            None => None,
        };
        let lay = self.draw_rows(heights, rows, ends.map(|e| e.1)).map_err(at)?;
        let (mut from, mut to) = (None, None);
        if let Some((_, s, u)) = ends {
            for (end, word, what) in [(s, lay.src.clone(), "source"), (u, lay.words().pop().unwrap(), "target")] {
                let (_, w) = self.ck.draw_word(end).map_err(at)?;
                if !self.ck.same_word(&w, &word) {
                    return Err(at(format!("the {} of the drawing is {}, and {} is expected", what, self.show_word(&word), self.show_word(&w))));
                }
            }
            (from, to) = (Some(s), Some(u));
        }
        self.ck.draw_term(&lay, from, to).map_err(at)
    }

    fn show_word(&self, w: &[TmId]) -> String {
        if w.is_empty() { "the empty word".into() } else { w.iter().map(|t| self.ck.pp(*t)).collect::<Vec<_>>().join(" ") }
    }

    fn piece(&mut self, e: &Expr) -> R<Piece> {
        if matches!(e, Expr::Id(n, _) if n == "_") {
            return Ok(Piece::Any);
        }
        let t = self.expr(e)?;
        let ty = self.ck.infer(t)?;
        if self.ck.is_two_cell(ty) {
            let (_, s, u) = self.ck.arr_parts(ty, "a vertex")?;
            let (i, o) = (self.ck.draw_word(s)?.1, self.ck.draw_word(u)?.1);
            return Ok(Piece::Vertex(t, i, o));
        }
        match self.ck.draw_word(t) {
            Ok((_, w)) => Ok(Piece::Wires(w)),
            Err(_) => Err(format!("a row of a drawing has maps, 2-cells between maps, and _ for a wire, and {} is none of these", self.ck.pp(t))),
        }
    }

    fn draw_rows(&mut self, heights: bool, rows: &[Vec<Expr>], src: Option<TmId>) -> R<Layout> {
        let mut lay: Option<Layout> = match src {
            Some(s) => {
                let (at, src) = self.ck.draw_word(s)?;
                Some(Layout { at, src, layers: vec![] })
            }
            None => None,
        };
        let mut word: Vec<TmId> = lay.as_ref().map(|l| l.src.clone()).unwrap_or_default();
        for (n, row) in rows.iter().enumerate() {
            let ps = row.iter().map(|e| self.piece(e)).collect::<R<Vec<_>>>()?;
            if lay.is_none() {
                // the first row names the source word
                for p in &ps {
                    match p {
                        Piece::Any => return Err("the first row of a drawing names its wires, unless the expected type gives them".into()),
                        Piece::Wires(w) | Piece::Vertex(_, w, _) => word.extend(w),
                    }
                }
                let Some(first) = row.first() else { return Err("the first row of a drawing is empty".into()) };
                let t = self.expr(first)?;
                let mut ty = self.ck.infer(t)?;
                while let Ty::Arr(b, s, _) = self.ck.st.tyv(ty) {
                    if b == self.ck.st.star {
                        lay = Some(Layout { at: s, src: word.clone(), layers: vec![] });
                    }
                    ty = b;
                }
                for p in word.windows(2) {
                    let (a, b) = (self.ck.infer(p[0])?, self.ck.infer(p[1])?);
                    if self.ck.arr_parts(a, "a wire")?.2 != self.ck.arr_parts(b, "a wire")?.1 {
                        return Err(format!("row 1: {} and {} are side by side, and the target of the first is not the source of the second", self.ck.pp(p[0]), self.ck.pp(p[1])));
                    }
                }
            }
            let places = self.place(&ps, &word, 0, 0, true);
            let places = if places.is_empty() { self.place(&ps, &word, 0, 0, false) } else { places };
            let shown = self.show_word(&word);
            let at = match places.len() {
                1 => places.into_iter().next().unwrap(),
                0 => return Err(format!("row {} does not fit. The wires before it are {}{}", n + 1, shown, self.needs(&ps))),
                _ => return Err(format!("row {} fits in more than one place. The wires before it are {}; write _ for each wire that passes", n + 1, shown)),
            };
            let l = lay.as_mut().unwrap();
            for (p, pos) in ps.iter().zip(&at).rev() {
                if let Piece::Vertex(t, i, o) = p {
                    l.layers.push(Layer { pos: *pos, cell: *t, ins: i.clone(), outs: o.clone() });
                    word.splice(*pos..*pos + i.len(), o.iter().copied());
                }
            }
        }
        let lay = lay.ok_or("an empty drawing needs an expected type")?;
        if heights {
            return Ok(lay);
        }
        if let Some(x) = lay.loose() {
            return Err(format!("{} has no wire on one side, so a drawing without heights does not say when it happens. Write layers{{ … }}, where each row is a height", self.ck.pp(x.cell)));
        }
        lay.reorder(&lay.first_order()).ok_or("internal: the canonical layout is not a layout".into())
    }

    fn needs(&self, ps: &[Piece]) -> String {
        let mut v: Vec<String> = ps
            .iter()
            .filter_map(|p| match p {
                Piece::Vertex(t, i, _) => Some(format!("; {} needs {}", self.ck.pp(*t), self.show_word(i))),
                _ => None,
            })
            .collect();
        v.dedup();
        v.concat()
    }

    /// The places of a row's pieces in a word, at most two answers. With
    /// `full`, every wire is in the row. Without, wires may be left out.
    fn place(&mut self, ps: &[Piece], word: &[TmId], k: usize, from: usize, full: bool) -> Vec<Vec<usize>> {
        let Some(p) = ps.get(k) else {
            return if full && from < word.len() { vec![] } else { vec![vec![]] };
        };
        let mut out = vec![];
        let last = if full { from } else { word.len() };
        for pos in from..=last {
            let n = match p {
                Piece::Any => 1,
                Piece::Wires(w) | Piece::Vertex(_, w, _) => w.len(),
            };
            if pos + n > word.len() {
                break;
            }
            let ok = match p {
                Piece::Any => true,
                Piece::Wires(w) | Piece::Vertex(_, w, _) => self.ck.same_word(w, &word[pos..pos + n]),
            };
            if !ok {
                continue;
            }
            for mut rest in self.place(ps, word, k + 1, pos + n, full) {
                rest.insert(0, pos);
                out.push(rest);
                if out.len() == 2 {
                    return out;
                }
            }
        }
        out
    }
}
