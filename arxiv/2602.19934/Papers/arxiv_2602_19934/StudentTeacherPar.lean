module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Ježil, Dimitrios Tsintsilidas,
   "Parallelism and Adaptivity in Student-Teacher Witnessing", arXiv:2602.19934,
   https://arxiv.org/abs/2602.19934. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19934.StudentTeacherBase
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Parallelism Separation in Student--Teacher Games (`thm:st2`)

This module formalizes Section 2.2 (`student-teacher.tex:67-99`) and Theorem 1.4 (`thm:st2`,
`introduction.tex:155-165`) of `arXiv:2602.19934`:

* `parSearchProblem`: the `TFΣ^p_{i+2}` parallelism search problem `R_par` (`Ψ`), finding either
  an index `l < numChunks x` with `x_l ∉ L` or a sequence of valid witnesses for all `l`.
* `parSearchProblem_mem_ST`: upper bound `R_par ∈ ST^{Σ^p_i}[1 + r₁(m), q₁(m)]` whenever
  `numChunks x ≤ r₁(m) * q₁(m)` and `1 ≤ q₁(m)`.
* `parallelism_separation_of_scheme`: general parameterized collapse `R_par ∈ ST[1 + r₂, q₂]`
  with `r₂(|pack n xs|) * q₂(|pack n xs|) < p(n)` implies `L ∈ Δ^p_{i+1}/poly` (reused directly
  in `Separations.lean` for `thm:bbsep` and `thm:lindbbsep`).
* `thm_st2` and `thm_st2_two_rounds`: parallelism separations for arbitrary round/query budgets
  and the two-round strict inclusion `ST^{Σ^p_i}[2, q(m) - 1] ⊊ ST^{Σ^p_i}[2, q(m)]`.
-/

public section

namespace Papers.arxiv_2602_19934

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-- The `TFΣ^p_{i+2}` parallelism search problem `R_par` (`student-teacher.tex:76-83`):
given chunks `x_0, …, x_{k-1}` from `scheme`, output either:
* tag `false` + unary index `l < k` claiming `x_l ∉ L` (refuted by a witness `z` for `x_l`), or
* tag `true` + concatenated witnesses `y_0, …, y_{k-1}` valid for every `l < k` (verified
  directly by the `Δ^p_{i+1}` matrix independently of `z`). -/
@[expose] noncomputable def parSearchProblem (i : ℕ) (scheme : ChunkScheme) (pL : Polynomial ℕ)
    (V : List Bool × List Bool → Bool)
    (hV : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i) V
      (encPair encBits encBits) encBool) : TFSigmaPProblem i :=
  let Pk : Polynomial ℕ := scheme.hnumChunks.polyBounded.exists_polynomial.choose
  let hPk : ∀ x, scheme.numChunks x ≤ Pk.eval x.length :=
    scheme.hnumChunks.polyBounded.exists_polynomial.choose_spec
  let Py : Polynomial ℕ := 1 + Pk + Pk * pL
  { pY := Py
    pZ := pL
    φ := fun t =>
      let x := t.1
      let y := t.2.1
      let z := t.2.2
      let k := scheme.numChunks x
      let wLen := pL.eval (scheme.chunkLen x)
      decide (y.length ≤ Py.eval x.length) &&
        (if y.headD false then
          let body := y.tail
          decide (body.length = k * wLen) &&
            (List.range k).all (fun l =>
              let xl := scheme.getChunk x l
              let yl := (body.drop (l * wLen)).take (pL.eval xl.length)
              V (xl, yl))
        else
          let body := y.tail
          let l := (body.take (Pk.eval x.length)).count true
          let xl := scheme.getChunk x l
          decide (l < k) && !(V (xl, z.take (pL.eval xl.length))))
    hφ := by
      let enc3 := encPair encBits (encPair encBits encBits)
      have hx : ComputableInPolyTime (fun t : List Bool × List Bool × List Bool => t.1)
          enc3 encBits := ComputableInPolyTime.fst _ _
      have hy : ComputableInPolyTime (fun t : List Bool × List Bool × List Bool => t.2.1)
          enc3 encBits := (ComputableInPolyTime.snd _ _).fst'
      have hz : ComputableInPolyTime (fun t : List Bool × List Bool × List Bool => t.2.2)
          enc3 encBits := (ComputableInPolyTime.snd _ _).snd'
      have hk := scheme.hnumChunks.comp hx
      have hcl := scheme.hchunkLen.comp hx
      have hwLen := (ComputableInPolyTime.unary_eval pL).comp hcl
      have hPyx := (ComputableInPolyTime.unary_eval Py).comp
        (ComputableInPolyTime.length_bits.comp hx)
      have hPkx := (ComputableInPolyTime.unary_eval Pk).comp
        (ComputableInPolyTime.length_bits.comp hx)
      have hyBnd := ComputableInPolyTime.unary_le.comp
        ((ComputableInPolyTime.length_bits.comp hy).prod hPyx)
      have htag : ComputableInPolyTime
          (fun t : List Bool × List Bool × List Bool => t.2.1.headD false) enc3 encBool :=
        (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp hy
      have hbody : ComputableInPolyTime
          (fun t : List Bool × List Bool × List Bool => t.2.1.tail) enc3 encBits :=
        ComputableInPolyTime.bitsDropWithInput hy (.const 1) |>.of_enc_eq fun t => by
          simp [List.drop_one]
      have hoptB : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
          (fun t : List Bool × List Bool × List Bool =>
            let body := t.2.1.tail
            let k := scheme.numChunks t.1
            let wLen := pL.eval (scheme.chunkLen t.1)
            decide (body.length = k * wLen) &&
              (List.range k).all (fun l =>
                let xl := scheme.getChunk t.1 l
                let yl := (body.drop (l * wLen)).take (pL.eval xl.length)
                V (xl, yl))) enc3 encBool := by
        have hblen := (ComputableInPolyTime.decide_eq'
          (ComputableInPolyTime.length_bits.comp hbody)
          (ComputableInPolyTime.unary_mul.comp (hk.prod hwLen))).computableInPolyTimeWithOracle
            (canonicalSigmaPOracle i)
        have hall : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
            (fun t : List Bool × List Bool × List Bool =>
              (List.range (scheme.numChunks t.1)).all (fun l =>
                let xl := scheme.getChunk t.1 l
                let yl := (t.2.1.tail.drop (l * pL.eval (scheme.chunkLen t.1))).take
                  (pL.eval xl.length)
                V (xl, yl))) enc3 encBool := by
          refine oracle_allRange (pred := fun t l =>
              let xl := scheme.getChunk t.1 l
              let yl := (t.2.1.tail.drop (l * pL.eval (scheme.chunkLen t.1))).take
                (pL.eval xl.length)
              V (xl, yl)) hk ?_
          have ht := ComputableInPolyTime.fst enc3 encUnary
          have hl := ComputableInPolyTime.snd enc3 encUnary
          have hxl := scheme.hgetChunk.comp ((hx.comp ht).prod hl)
          have hxlW := (ComputableInPolyTime.unary_eval pL).comp
            (ComputableInPolyTime.length_bits.comp hxl)
          have hyl := ComputableInPolyTime.bitsTakeWithInput
            (ComputableInPolyTime.bitsDropWithInput (hbody.comp ht)
              (ComputableInPolyTime.unary_mul.comp (hl.prod (hwLen.comp ht)))) hxlW
          exact hV.preprocess (hxl.prod hyl)
        exact (hblen.prod hall).map ComputableInPolyTime.bool_and
      have hoptA : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
          (fun t : List Bool × List Bool × List Bool =>
            let body := t.2.1.tail
            let l := (body.take (Pk.eval t.1.length)).count true
            let xl := scheme.getChunk t.1 l
            decide (l < scheme.numChunks t.1) && !(V (xl, t.2.2.take (pL.eval xl.length))))
          enc3 encBool := by
        have htake := ComputableInPolyTime.bitsTakeWithInput hbody hPkx
        have hl := ComputableInPolyTime.countWithInput
          ((bits_encList_polyTime encBool).1.comp htake) (.const true)
        have hxl := scheme.hgetChunk.comp (hx.prod hl)
        have hxlW := (ComputableInPolyTime.unary_eval pL).comp
          (ComputableInPolyTime.length_bits.comp hxl)
        have hw := ComputableInPolyTime.bitsTakeWithInput hz hxlW
        have hlt := (ComputableInPolyTime.unary_lt.comp (hl.prod hk)).computableInPolyTimeWithOracle
          (canonicalSigmaPOracle i)
        have hnotV := (hV.preprocess (hxl.prod hw)).map ComputableInPolyTime.bool_not
        exact (hlt.prod hnotV).map ComputableInPolyTime.bool_and
      have hbr := oracle_cond (htag.computableInPolyTimeWithOracle _) hoptB hoptA
      exact ((hyBnd.computableInPolyTimeWithOracle _).prod hbr).map ComputableInPolyTime.bool_and
    hbound := by
      intro x y h
      have h0 := h (List.replicate (pL.eval x.length) false) (by simp)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
      exact h0.1
    htotal := by
      classical
      intro x
      by_cases hall : ∀ l < scheme.numChunks x,
          ∃ w : List Bool, w.length = pL.eval (scheme.getChunk x l).length ∧
            V (scheme.getChunk x l, w) = true
      · let slot (l : ℕ) : List Bool :=
          if h : l < scheme.numChunks x then
            padBits (hall l h).choose (pL.eval (scheme.chunkLen x))
          else List.replicate (pL.eval (scheme.chunkLen x)) false
        have hslot_len (l : ℕ) : (slot l).length = pL.eval (scheme.chunkLen x) := by
          dsimp only [slot]; split_ifs <;> simp [length_padBits]
        let body := ((List.range (scheme.numChunks x)).map slot).flatten
        have hbody_len : body.length = scheme.numChunks x * pL.eval (scheme.chunkLen x) := by
          simp only [body, List.length_flatten, List.map_map, Function.comp_def, hslot_len,
            List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
        refine ⟨true :: body, fun z _ => ?_⟩
        have hylen : (true :: body).length ≤ Py.eval x.length := by
          simp only [List.length_cons, hbody_len, Py, Polynomial.eval_add, Polynomial.eval_one,
            Polynomial.eval_mul]
          have h1 := Nat.mul_le_mul (hPk x) (poly_eval_mono pL (scheme.hchunkLen_le x))
          omega
        simp only [hylen, decide_true, Bool.true_and, List.headD_cons, ↓reduceIte, List.tail_cons,
          hbody_len, List.all_eq_true, List.mem_range]
        intro l hl
        have hle_w : pL.eval (scheme.getChunk x l).length ≤ pL.eval (scheme.chunkLen x) :=
          poly_eval_mono pL (scheme.hchunk_le x l)
        have hchunk : (body.drop (l * pL.eval (scheme.chunkLen x))).take
            (pL.eval (scheme.chunkLen x)) = slot l := by
          have h1 := chunkAt_flatten (xs := (List.range (scheme.numChunks x)).map slot)
            (n := pL.eval (scheme.chunkLen x)) (j := l)
            (fun u hu => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu; exact hslot_len i)
            (by simp [hl])
          rw [chunkAt_eq, List.getD_eq_getElem _ _ (by simp [hl]), List.getElem_map,
            List.getElem_range] at h1
          exact h1
        have hyl_eq : (body.drop (l * pL.eval (scheme.chunkLen x))).take
            (pL.eval (scheme.getChunk x l).length) = (hall l hl).choose := by
          have : (body.drop (l * pL.eval (scheme.chunkLen x))).take
              (pL.eval (scheme.getChunk x l).length) =
              ((body.drop (l * pL.eval (scheme.chunkLen x))).take
                (pL.eval (scheme.chunkLen x))).take (pL.eval (scheme.getChunk x l).length) := by
            rw [List.take_take, Nat.min_eq_left hle_w]
          rw [this, hchunk]
          simp only [slot, hl, ↓reduceDIte]
          exact take_padBits_of_le (hall l hl).choose_spec.1 hle_w
        rw [hyl_eq]
        exact (hall l hl).choose_spec.2
      · push Not at hall
        obtain ⟨l, hl, hnoW⟩ := hall
        let y := false :: List.replicate l true
        refine ⟨y, fun z hz => ?_⟩
        have hl_le : l ≤ Pk.eval x.length := Nat.le_of_lt (lt_of_lt_of_le hl (hPk x))
        have hylen : y.length ≤ Py.eval x.length := by
          simp only [y, List.length_cons, List.length_replicate, Py, Polynomial.eval_add,
            Polynomial.eval_one, Polynomial.eval_mul]
          omega
        have hcnt : ((List.replicate l true).take (Pk.eval x.length)).count true = l := by
          rw [List.take_of_length_le (by simp [hl_le]), List.count_replicate]
          simp
        have hw_len : (z.take (pL.eval (scheme.getChunk x l).length)).length =
            pL.eval (scheme.getChunk x l).length := by
          have hle_m : pL.eval (scheme.getChunk x l).length ≤ pL.eval x.length :=
            poly_eval_mono pL ((scheme.hchunk_le x l).trans (scheme.hchunkLen_le x))
          simp only [List.length_take, hz]
          exact Nat.min_eq_left hle_m
        have hVfalse : V (scheme.getChunk x l, z.take (pL.eval (scheme.getChunk x l).length)) =
            false := by
          cases h : V (scheme.getChunk x l, z.take (pL.eval (scheme.getChunk x l).length))
          · rfl
          · exact absurd h (hnoW _ hw_len)
        simp only [y, hylen, decide_true, Bool.true_and, List.headD_cons, Bool.false_eq_true,
          ↓reduceIte, List.tail_cons, hcnt, hl, hVfalse, Bool.not_false] }

theorem parSearchProblem_pY (i : ℕ) (scheme : ChunkScheme) (pL : Polynomial ℕ)
    (V : List Bool × List Bool → Bool) (hV) :
    (parSearchProblem i scheme pL V hV).pY =
      1 + scheme.hnumChunks.polyBounded.exists_polynomial.choose +
        scheme.hnumChunks.polyBounded.exists_polynomial.choose * pL := by rfl

theorem parSearchProblem_pZ (i : ℕ) (scheme : ChunkScheme) (pL : Polynomial ℕ)
    (V : List Bool × List Bool → Bool) (hV) :
    (parSearchProblem i scheme pL V hV).pZ = pL := by rfl

theorem parSearchProblem_φ (i : ℕ) (scheme : ChunkScheme) (pL : Polynomial ℕ)
    (V : List Bool × List Bool → Bool) (hV) (t : List Bool × List Bool × List Bool) :
    (parSearchProblem i scheme pL V hV).φ t =
      (let Pk := scheme.hnumChunks.polyBounded.exists_polynomial.choose
       let Py := 1 + Pk + Pk * pL
       let x := t.1; let y := t.2.1; let z := t.2.2
       let k := scheme.numChunks x; let wLen := pL.eval (scheme.chunkLen x)
       decide (y.length ≤ Py.eval x.length) &&
         (if y.headD false then
           let body := y.tail
           decide (body.length = k * wLen) &&
             (List.range k).all (fun l =>
               let xl := scheme.getChunk x l
               let yl := (body.drop (l * wLen)).take (pL.eval xl.length)
               V (xl, yl))
         else
           let l := (y.tail.take (Pk.eval x.length)).count true
           decide (l < k) &&
             !(V (scheme.getChunk x l, z.take (pL.eval (scheme.getChunk x l).length))))) := by rfl

/-- Upper bound (`student-teacher.tex:85`): `parSearchProblem` lies in
`ST^{Σ^p_i}[1 + r₁(m), q₁(m)]` whenever `numChunks x ≤ r₁(|x|) * q₁(|x|)` and `1 ≤ q₁(|x|)`. -/
theorem parSearchProblem_mem_ST (i : ℕ) (scheme : ChunkScheme) (pL : Polynomial ℕ)
    (V : List Bool × List Bool → Bool)
    (hV : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i) V
      (encPair encBits encBits) encBool)
    (r₁ q₁ : ℕ → ℕ)
    (hr₁ : ComputableInPolyTime r₁ encUnary encUnary)
    (hq₁ : ComputableInPolyTime q₁ encUnary encUnary)
    (hq₁_pos : ∀ m, 1 ≤ q₁ m)
    (hcov : ∀ x, scheme.numChunks x ≤ r₁ x.length * q₁ x.length) :
    parSearchProblem i scheme pL V hV ∈ StudentTeacherClass i (fun m => 1 + r₁ m) q₁ := by
  let Pk : Polynomial ℕ := scheme.hnumChunks.polyBounded.exists_polynomial.choose
  let hPk : ∀ x, scheme.numChunks x ≤ Pk.eval x.length :=
    scheme.hnumChunks.polyBounded.exists_polynomial.choose_spec
  let f : List Bool × ℕ × List (List (List Bool)) → List (List Bool) := fun inp =>
    let x := inp.1
    let t := inp.2.1
    let hist := inp.2.2
    let m := x.length
    let q := q₁ m
    let k := scheme.numChunks x
    let wLen := pL.eval (scheme.chunkLen x)
    if t < r₁ m then
      (List.range q).map (fun j =>
        let l := min (t * q + j) k
        false :: List.replicate l true)
    else
      let body := ((List.range k).map (fun l =>
        let s := l / q
        let j := l - s * q
        let z := (hist.getD s []).getD j []
        padBits (z.take (pL.eval (scheme.getChunk x l).length)) wLen)).flatten
      List.replicate q (true :: body)
  have hf_pt : ComputableInPolyTime f studentInputEnc (encList encBits) := by
    have hx := ComputableInPolyTime.fst encBits (encPair encUnary (encList (encList encBits)))
    have ht := (ComputableInPolyTime.snd encBits
      (encPair encUnary (encList (encList encBits)))).fst'
    have hhist := (ComputableInPolyTime.snd encBits
      (encPair encUnary (encList (encList encBits)))).snd'
    have hm := ComputableInPolyTime.length_bits.comp hx
    have hr := hr₁.comp hm
    have hq := hq₁.comp hm
    have hk := scheme.hnumChunks.comp hx
    have hcl := scheme.hchunkLen.comp hx
    have hwLen := (ComputableInPolyTime.unary_eval pL).comp hcl
    have hcond := ComputableInPolyTime.unary_lt.comp (ht.prod hr)
    have hbr1 : ComputableInPolyTime
        (fun inp : List Bool × ℕ × List (List (List Bool)) =>
          (List.range (q₁ inp.1.length)).map (fun j =>
            false :: List.replicate (min (inp.2.1 * q₁ inp.1.length + j) (scheme.numChunks inp.1))
              true))
        studentInputEnc (encList encBits) := by
      refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hq) ?_
      have hi := ComputableInPolyTime.fst studentInputEnc encUnary
      have hj := ComputableInPolyTime.snd studentInputEnc encUnary
      have hl := ComputableInPolyTime.unary_min.comp
        ((ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.unary_mul.comp ((ht.comp hi).prod (hq.comp hi))).prod hj)).prod
          (hk.comp hi))
      have hrep : ComputableInPolyTime
          (fun p : (List Bool × ℕ × List (List (List Bool))) × ℕ =>
            List.replicate (min (p.1.2.1 * q₁ p.1.1.length + p.2) (scheme.numChunks p.1.1)) true)
          (encPair studentInputEnc encUnary) encBits :=
        (bits_encList_polyTime encBool).2.comp
          (ComputableInPolyTime.replicate hl (.const true))
      exact ComputableInPolyTime.bitsAppend (.const [false]) hrep
    have hbr2 : ComputableInPolyTime
        (fun inp : List Bool × ℕ × List (List (List Bool)) =>
          let x := inp.1
          let hist := inp.2.2
          let q := q₁ x.length
          let k := scheme.numChunks x
          let wLen := pL.eval (scheme.chunkLen x)
          let body := ((List.range k).map (fun l =>
            let s := l / q
            let j := l - s * q
            let z := (hist.getD s []).getD j []
            padBits (z.take (pL.eval (scheme.getChunk x l).length)) wLen)).flatten
          List.replicate q (true :: body))
        studentInputEnc (encList encBits) := by
      have hslots : ComputableInPolyTime
          (fun inp : List Bool × ℕ × List (List (List Bool)) =>
            (List.range (scheme.numChunks inp.1)).map (fun l =>
              let s := l / q₁ inp.1.length
              let j := l - s * q₁ inp.1.length
              let z := (inp.2.2.getD s []).getD j []
              padBits (z.take (pL.eval (scheme.getChunk inp.1 l).length))
                (pL.eval (scheme.chunkLen inp.1))))
          studentInputEnc (encList encBits) := by
        refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hk) ?_
        have hi := ComputableInPolyTime.fst studentInputEnc encUnary
        have hl := ComputableInPolyTime.snd studentInputEnc encUnary
        have hq' := hq.comp hi
        have hs := computableInPolyTime_unary_div.comp (hl.prod hq')
        have hj := ComputableInPolyTime.unary_sub.comp
          (hl.prod (ComputableInPolyTime.unary_mul.comp (hs.prod hq')))
        have hrow := ComputableInPolyTime.listGetDWithInput (hhist.comp hi) hs []
        have hz := ComputableInPolyTime.listGetDWithInput hrow hj []
        have hxl := scheme.hgetChunk.comp ((hx.comp hi).prod hl)
        have hxlW := (ComputableInPolyTime.unary_eval pL).comp
          (ComputableInPolyTime.length_bits.comp hxl)
        exact computableInPolyTime_padBits
          (ComputableInPolyTime.bitsTakeWithInput hz hxlW) (hwLen.comp hi)
      have hbody := computableInPolyTime_flattenBits.comp hslots
      have hword := ComputableInPolyTime.bitsAppend (.const [true]) hbody
      exact ComputableInPolyTime.replicate hq hword
    have hite := ComputableInPolyTime.ite' hcond hbr1 hbr2
    convert hite using 1
    funext inp
    by_cases h : inp.2.1 < r₁ inp.1.length <;> simp [f, h]
  rw [mem_StudentTeacherClass_iff]
  refine ⟨f, hf_pt.computableInPolyTimeWithOracle _, fun x zs hzs => ?_⟩
  set m := x.length
  set q := q₁ m
  set k := scheme.numChunks x
  set wLen := pL.eval (scheme.chunkLen x)
  have hq_pos : 1 ≤ q := hq₁_pos m
  by_cases hwinEarly : ∃ t < r₁ m, ∃ j < q,
      (parSearchProblem i scheme pL V hV).φ
        (x, (f (x, t, (List.range t).map zs)).getD j [], (zs t).getD j []) = true
  · obtain ⟨t, ht, j, hj, hφ⟩ := hwinEarly
    exact ⟨t, by omega, j, hj, hφ⟩
  · push Not at hwinEarly
    -- Every Option-A query in rounds `0, …, r₁ m - 1` was refuted, giving witnesses for `l < k`.
    have hwit_all : ∀ l < k,
        let s := l / q
        let j := l - s * q
        let z := (zs s).getD j []
        V (scheme.getChunk x l, z.take (pL.eval (scheme.getChunk x l).length)) = true := by
      intro l hl
      set s := l / q
      set j := l - s * q
      have hs_lt : s < r₁ m := by
        have hle : k ≤ r₁ m * q := hcov x
        have hlt : l < q * r₁ m := by rw [Nat.mul_comm]; exact lt_of_lt_of_le hl hle
        exact Nat.div_lt_of_lt_mul hlt
      have hj_lt : j < q := by
        have hmod : s * q + l % q = l := by rw [Nat.mul_comm]; exact Nat.div_add_mod l q
        have : j = l % q := by omega
        rw [this]
        exact Nat.mod_lt l (by omega)
      have hlj : s * q + j = l := by
        have hmod : s * q + l % q = l := by rw [Nat.mul_comm]; exact Nat.div_add_mod l q
        omega
      have hfalse := hwinEarly s hs_lt j hj_lt
      have hy_eq :
          (f (x, s, (List.range s).map zs)).getD j [] = false :: List.replicate l true := by
        dsimp only [f]
        change (if s < r₁ m then (List.range q).map _ else _).getD j [] = _
        simp only [hs_lt, ↓reduceIte]
        rw [List.getD_eq_getElem _ _ (by simp [hj_lt]), List.getElem_map, List.getElem_range,
          hlj, Nat.min_eq_left (Nat.le_of_lt hl)]
      rw [hy_eq] at hfalse
      dsimp only [parSearchProblem] at hfalse
      have hl_le_Pk : l ≤ Pk.eval m := Nat.le_of_lt (lt_of_lt_of_le hl (hPk x))
      have hylen : (false :: List.replicate l true).length ≤ (1 + Pk + Pk * pL).eval m := by
        simp only [List.length_cons, List.length_replicate, Polynomial.eval_add,
          Polynomial.eval_one, Polynomial.eval_mul]
        omega
      have hcnt : ((List.replicate l true).take (Pk.eval m)).count true = l := by
        rw [List.take_of_length_le (by simp [hl_le_Pk]), List.count_replicate]
        simp
      change (decide ((false :: List.replicate l true).length ≤ (1 + Pk + Pk * pL).eval m) &&
        if (false :: List.replicate l true).headD false then _
        else decide (((false :: List.replicate l true).tail.take (Pk.eval m)).count true < k) &&
          !V (scheme.getChunk x
                (((false :: List.replicate l true).tail.take (Pk.eval m)).count true),
            ((zs s).getD j []).take (pL.eval
              (scheme.getChunk x
                (((false :: List.replicate l true).tail.take (Pk.eval m)).count true)).length))) ≠
        true at hfalse
      simp only [hylen, decide_true, Bool.true_and, List.headD_cons, Bool.false_eq_true,
        ↓reduceIte, List.tail_cons, hcnt, hl] at hfalse
      have hfalse' : V (scheme.getChunk x l,
          ((zs s).getD j []).take (pL.eval (scheme.getChunk x l).length)) ≠ false := by
        intro hf; rw [hf] at hfalse; exact hfalse rfl
      exact Bool.eq_true_of_not_eq_false hfalse'
    -- In final round `t = r₁ m`, query `0` outputs Option B packing all `k` witnesses.
    refine ⟨r₁ m, by omega, 0, by omega, ?_⟩
    let hist := (List.range (r₁ m)).map zs
    let slot (l : ℕ) : List Bool :=
      let s := l / q
      let j := l - s * q
      let z := (hist.getD s []).getD j []
      padBits (z.take (pL.eval (scheme.getChunk x l).length)) wLen
    have hslot_len (l : ℕ) : (slot l).length = wLen := length_padBits _ _
    let body := ((List.range k).map slot).flatten
    have hbody_len : body.length = k * wLen := by
      simp only [body, List.length_flatten, List.map_map, Function.comp_def, hslot_len,
        List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
    have hy_final : (f (x, r₁ m, hist)).getD 0 [] = true :: body := by
      dsimp only [f]
      change (if r₁ m < r₁ m then _ else List.replicate q (true :: body)).getD 0 [] = _
      simp only [lt_self_iff_false, ↓reduceIte]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
    rw [hy_final]
    dsimp only [parSearchProblem]
    have hylen : (true :: body).length ≤ (1 + Pk + Pk * pL).eval m := by
      simp only [List.length_cons, hbody_len, Polynomial.eval_add, Polynomial.eval_one,
        Polynomial.eval_mul]
      have h1 := Nat.mul_le_mul (hPk x) (poly_eval_mono pL (scheme.hchunkLen_le x))
      have h2 : k * wLen ≤ Pk.eval m * pL.eval m := h1
      omega
    change (decide ((true :: body).length ≤ (1 + Pk + Pk * pL).eval m) &&
      if (true :: body).headD false then
        decide ((true :: body).tail.length = k * wLen) &&
          (List.range k).all (fun l =>
            V (scheme.getChunk x l,
              ((true :: body).tail.drop (l * wLen)).take (pL.eval (scheme.getChunk x l).length)))
      else _) = true
    simp only [hylen, decide_true, Bool.true_and, List.headD_cons, ↓reduceIte, List.tail_cons,
      hbody_len, List.all_eq_true, List.mem_range]
    intro l hl
    set s := l / q
    set j := l - s * q
    have hs_lt : s < r₁ m := by
      have hlt : l < q * r₁ m := by rw [Nat.mul_comm]; exact lt_of_lt_of_le hl (hcov x)
      exact Nat.div_lt_of_lt_mul hlt
    have hj_lt : j < q := by
      have hmod : s * q + l % q = l := by rw [Nat.mul_comm]; exact Nat.div_add_mod l q
      have : j = l % q := by omega
      rw [this]; exact Nat.mod_lt l (by omega)
    have hhist_s : hist.getD s [] = zs s := by
      rw [List.getD_eq_getElem _ _ (by simp [hist, hs_lt])]
      simp [hist]
    have hz_len : ((zs s).getD j []).length = pL.eval m := by
      have h1 := hzs s (by omega)
      have hmem : (zs s).getD j [] ∈ zs s := by
        rw [List.getD_eq_getElem _ _ (by rw [h1.1]; exact hj_lt)]; exact List.getElem_mem _
      exact h1.2 _ hmem
    have hle_m : pL.eval (scheme.getChunk x l).length ≤ pL.eval m :=
      poly_eval_mono pL ((scheme.hchunk_le x l).trans (scheme.hchunkLen_le x))
    have hle_w : pL.eval (scheme.getChunk x l).length ≤ wLen :=
      poly_eval_mono pL (scheme.hchunk_le x l)
    have hchunk : (body.drop (l * wLen)).take wLen = slot l := by
      have h1 := chunkAt_flatten (xs := (List.range k).map slot) (n := wLen) (j := l)
        (fun u hu => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu; exact hslot_len i)
        (by simp [hl])
      rw [chunkAt_eq, List.getD_eq_getElem _ _ (by simp [hl]), List.getElem_map,
        List.getElem_range] at h1
      exact h1
    have hyl_eq : (body.drop (l * wLen)).take (pL.eval (scheme.getChunk x l).length) =
        ((zs s).getD j []).take (pL.eval (scheme.getChunk x l).length) := by
      have : (body.drop (l * wLen)).take (pL.eval (scheme.getChunk x l).length) =
          ((body.drop (l * wLen)).take wLen).take (pL.eval (scheme.getChunk x l).length) := by
        rw [List.take_take, Nat.min_eq_left hle_w]
      rw [this, hchunk]
      dsimp only [slot]
      change (padBits (((hist.getD s []).getD j []).take
        (pL.eval (scheme.getChunk x l).length)) wLen).take _ = _
      rw [hhist_s]
      exact take_padBits_of_le (by rw [List.length_take, hz_len, Nat.min_eq_left hle_m]) hle_w
    rw [hyl_eq]
    exact hwit_all l hl

/-- General parameterized parallelism collapse (`student-teacher.tex:87-98`):
if `parSearchProblem` for `scheme` is solved in `1 + r₂(m)` rounds with `q₂(m)` queries per round,
and for all `n ≥ N₀` we have a poly-time packer `pack n xs` realizing `p(n)` chunks of width `n`
with `r₂(|pack n xs|) * q₂(|pack n xs|) < p(n)`, then `L ∈ Δ^p_{i+1}/poly`. -/
theorem parallelism_separation_of_scheme {i : ℕ} (scheme : ChunkScheme) (pL : Polynomial ℕ)
    (V : List Bool × List Bool → Bool)
    (hV : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i) V
      (encPair encBits encBits) encBool)
    {r₂ q₂ : ℕ → ℕ}
    (hr₂ : ComputableInPolyTime r₂ encUnary encUnary)
    (hq₂ : ComputableInPolyTime q₂ encUnary encUnary)
    (hST : parSearchProblem i scheme pL V hV ∈ StudentTeacherClass i (fun m => 1 + r₂ m) q₂)
    (N₀ : ℕ) (p : ℕ → ℕ) (hp_poly : PolynomiallyBounded p)
    (pack : ℕ → List (List Bool) → List Bool)
    (hpack : ComputableInPolyTime (fun q : ℕ × List (List Bool) => pack q.1 q.2)
      (encPair encUnary (encList encBits)) encBits)
    (hpack_spec : ∀ n ≥ N₀, 2 ≤ p n ∧ ∀ xs : List (List Bool),
      xs.length = p n → (∀ u ∈ xs, u.length = n) →
      let X := pack n xs
      scheme.numChunks X = p n ∧ scheme.chunkLen X = n ∧
        (∀ j < p n, scheme.getChunk X j = xs.getD j []) ∧
        r₂ X.length * q₂ X.length < p n) :
    {x : List Bool | ∃ y : List Bool, y.length = pL.eval x.length ∧ V (x, y) = true} ∈
      DeltaPPoly (i + 1) := by
  classical
  let L : Set (List Bool) :=
    {x : List Bool | ∃ y : List Bool, y.length = pL.eval x.length ∧ V (x, y) = true}
  obtain ⟨f, hf, hwin⟩ := mem_StudentTeacherClass_iff.mp hST
  let Pk : Polynomial ℕ := scheme.hnumChunks.polyBounded.exists_polynomial.choose
  let hPk : ∀ x, scheme.numChunks x ≤ Pk.eval x.length :=
    scheme.hnumChunks.polyBounded.exists_polynomial.choose_spec
  let wit (u : List Bool) : List Bool :=
    if h : u ∈ L then h.choose else List.replicate (pL.eval u.length) false
  have hwit_len (u : List Bool) : (wit u).length = pL.eval u.length := by
    dsimp only [wit]; split_ifs with h
    · exact h.choose_spec.1
    · simp
  have hwit_ok {u : List Bool} (hu : u ∈ L) : V (u, wit u) = true := by
    simp only [wit, hu, ↓reduceDIte]; exact hu.choose_spec.2
  -- Extract Option-A index (or `numChunks X` for Option B / out-of-range).
  let optAIdx (X : List Bool) (y : List Bool) : ℕ :=
    if y.headD false then scheme.numChunks X
    else (y.tail.take (Pk.eval X.length)).count true
  -- Canonical full Teacher reply on `X`.
  let fullReply (X : List Bool) (ys : List (List Bool)) : List (List Bool) :=
    let m := X.length
    (List.range (q₂ m)).map (fun j =>
      let yj := ys.getD j []
      let l := optAIdx X yj
      if l < scheme.numChunks X then padBits (wit (scheme.getChunk X l)) (pL.eval m)
      else List.replicate (pL.eval m) false)
  -- Simulated Teacher reply using ONLY pre-stored witnesses of `S` (skipping `pos`).
  let simReply (X : List Bool) (S : List (List Bool × List Bool)) (pos : ℕ)
      (ys : List (List Bool)) : List (List Bool) :=
    let m := X.length
    (List.range (q₂ m)).map (fun j =>
      let yj := ys.getD j []
      let l := optAIdx X yj
      if l < scheme.numChunks X ∧ l ≠ pos then
        padBits (lookupWitness S pos l) (pL.eval m)
      else List.replicate (pL.eval m) false)
  let simFoundOn (S : List (List Bool × List Bool)) (x : List Bool) : Bool :=
    let n := x.length
    let pos := insertPos S x
    let X := pack n (insertKey S x)
    let k := scheme.numChunks X
    let m := X.length
    let q := q₂ m
    let wLen := pL.eval (scheme.chunkLen X)
    let rounds := 1 + r₂ m
    if decide (pos < k) && decide (k = S.length + 1) && decide (scheme.chunkLen X = n) then
      let finalSt := iterFun rounds
        (fun st : Bool × List (List (List Bool)) =>
          let ys := f (X, st.2.length, st.2)
          let foundNow := (List.range q).any (fun j =>
            let yj := ys.getD j []
            let body := yj.tail
            let w := (body.drop (pos * wLen)).take (pL.eval n)
            yj.headD false && decide (body.length = k * wLen) && V (x, w))
          (st.1 || foundNow, st.2 ++ [simReply X S pos ys]))
        (false, [])
      finalSt.1
    else false
  let encPairBB := encPair encBits encBits
  let dec : List Bool × List Bool → Bool := fun inp =>
    let adv := stAdviceDecoder.decode inp.1
    let x := inp.2
    let inQ := (List.range adv.1.length).any (fun idx =>
      let pair := adv.1.getD idx ([], [])
      decide (pair.1 = x) && decide (pair.2.length = pL.eval x.length) && V (x, pair.2))
    let inS := (List.range adv.2.length).any (fun idx =>
      simFoundOn (adv.2.getD idx []) x)
    inQ || inS
  -- Step 1: `simFoundOn` is computable in polynomial time with oracle.
  have hsimFound : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
      (fun q : List (List Bool × List Bool) × List Bool => simFoundOn q.1 q.2)
      (encPair (encList encPairBB) encBits) encBool := by
    let encSX := encPair (encList encPairBB) encBits
    have hS := ComputableInPolyTime.fst (encList encPairBB) encBits
    have hx := ComputableInPolyTime.snd (encList encPairBB) encBits
    have hn := ComputableInPolyTime.length_bits.comp hx
    have hpos : ComputableInPolyTime
        (fun q : List (List Bool × List Bool) × List Bool => insertPos q.1 q.2) encSX encUnary := by
      have h := ComputableInPolyTime.countPWithInput
        (test := fun (q : List (List Bool × List Bool) × List Bool) (p : List Bool × List Bool) =>
          lexLt p.1 q.2) hS (by
        have hq1 := ComputableInPolyTime.fst encSX encPairBB
        have hp := ComputableInPolyTime.snd encSX encPairBB
        exact computableInPolyTime_lexLt.comp (hp.fst'.prod (hx.comp hq1)))
      convert h using 1
      funext q
      exact insertPos_eq q.1 q.2
    have hkeys : ComputableInPolyTime
        (fun q : List (List Bool × List Bool) × List Bool => q.1.map Prod.fst)
        encSX (encList encBits) :=
      (ComputableInPolyTime.map (ComputableInPolyTime.fst encBits encBits)).comp hS
    have hinsKey : ComputableInPolyTime
        (fun q : List (List Bool × List Bool) × List Bool => insertKey q.1 q.2)
        encSX (encList encBits) := by
      have h1 := ComputableInPolyTime.listTakeWithInput hkeys hpos
      have h2 := (ComputableInPolyTime.cons encBits).comp (hx.prod (.const []))
      have h3 := ComputableInPolyTime.listDropWithInput hkeys hpos
      have h := (ComputableInPolyTime.listAppend encBits).comp
        (((ComputableInPolyTime.listAppend encBits).comp (h1.prod h2)).prod h3)
      convert h using 1
      funext q
      exact insertKey_eq q.1 q.2
    have hX := hpack.comp (hn.prod hinsKey)
    have hm := ComputableInPolyTime.length_bits.comp hX
    have hk := scheme.hnumChunks.comp hX
    have hq := hq₂.comp hm
    have hrounds : ComputableInPolyTime
        (fun q : List (List Bool × List Bool) × List Bool =>
          1 + r₂ (pack q.2.length (insertKey q.1 q.2)).length) encSX encUnary :=
      ComputableInPolyTime.unary_add.comp ((ComputableInPolyTime.const 1).prod (hr₂.comp hm))
    have hcl := scheme.hchunkLen.comp hX
    have hwLen := (ComputableInPolyTime.unary_eval pL).comp hcl
    have hpn := (ComputableInPolyTime.unary_eval pL).comp hn
    have hPkm := (ComputableInPolyTime.unary_eval Pk).comp hm
    have hpLm := (ComputableInPolyTime.unary_eval pL).comp hm
    let encSt := encPair encBool (encList (encList encBits))
    let encT := encPair encBool (encList encBits)
    have hstepInner : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
        (fun p : (List (List Bool × List Bool) × List Bool) × (Bool × List (List (List Bool))) =>
          let S := p.1.1
          let x := p.1.2
          let pos := insertPos S x
          let X := pack x.length (insertKey S x)
          let k := scheme.numChunks X
          let wLen := pL.eval (scheme.chunkLen X)
          let ys := f (X, p.2.2.length, p.2.2)
          let foundNow := (List.range (q₂ X.length)).any (fun j =>
            let yj := ys.getD j []
            let body := yj.tail
            let w := (body.drop (pos * wLen)).take (pL.eval x.length)
            yj.headD false && decide (body.length = k * wLen) && V (x, w))
          (foundNow, ys))
        (encPair encSX encSt) encT := by
      let encP := encPair encSX encSt
      have hp1 := ComputableInPolyTime.fst encSX encSt
      have hp2 := ComputableInPolyTime.snd encSX encSt
      have hhist := hp2.snd'
      have hys : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
          (fun p : (List (List Bool × List Bool) × List Bool) ×
              (Bool × List (List (List Bool))) =>
            f (pack p.1.2.length (insertKey p.1.1 p.1.2), p.2.2.length, p.2.2))
          encP (encList encBits) :=
        hf.preprocess ((hX.comp hp1).prod
          (((ComputableInPolyTime.length_list (encList encBits)).comp hhist).prod hhist))
      let encPY := encPair encP (encList encBits)
      have hpy1 := ComputableInPolyTime.fst encP (encList encBits)
      have hpy_ys := ComputableInPolyTime.snd encP (encList encBits)
      have hfound : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
          (fun py : ((List (List Bool × List Bool) × List Bool) ×
              (Bool × List (List (List Bool)))) × List (List Bool) =>
            let S := py.1.1.1
            let x := py.1.1.2
            let pos := insertPos S x
            let X := pack x.length (insertKey S x)
            let k := scheme.numChunks X
            let wLen := pL.eval (scheme.chunkLen X)
            (List.range (q₂ X.length)).any (fun j =>
              let yj := py.2.getD j []
              let body := yj.tail
              let w := (body.drop (pos * wLen)).take (pL.eval x.length)
              yj.headD false && decide (body.length = k * wLen) && V (x, w)))
          encPY encBool := by
        refine oracle_anyRange (pred := fun py j =>
            let S := py.1.1.1
            let x := py.1.1.2
            let pos := insertPos S x
            let X := pack x.length (insertKey S x)
            let k := scheme.numChunks X
            let wLen := pL.eval (scheme.chunkLen X)
            let yj := py.2.getD j []
            let body := yj.tail
            let w := (body.drop (pos * wLen)).take (pL.eval x.length)
            yj.headD false && decide (body.length = k * wLen) && V (x, w))
          (hq.comp (hp1.comp hpy1)) ?_
        have ha := ComputableInPolyTime.fst encPY encUnary
        have hj := ComputableInPolyTime.snd encPY encUnary
        have hyj := ComputableInPolyTime.listGetDWithInput (hpy_ys.comp ha) hj []
        have htag : ComputableInPolyTime _ (encPair encPY encUnary) encBool :=
          (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp hyj
        have hbody : ComputableInPolyTime
            (fun r : (((List (List Bool × List Bool) × List Bool) ×
                (Bool × List (List (List Bool)))) × List (List Bool)) × ℕ =>
              (r.1.2.getD r.2 []).tail) (encPair encPY encUnary) encBits :=
          (ComputableInPolyTime.bitsDropWithInput hyj (.const 1)).of_enc_eq fun _ => by
            simp [List.drop_one]
        have hpos_a := hpos.comp (hp1.comp (hpy1.comp ha))
        have hpn_a := hpn.comp (hp1.comp (hpy1.comp ha))
        have hx_a := hx.comp (hp1.comp (hpy1.comp ha))
        have hk_a := hk.comp (hp1.comp (hpy1.comp ha))
        have hwLen_a := hwLen.comp (hp1.comp (hpy1.comp ha))
        have hw := ComputableInPolyTime.bitsTakeWithInput
          (ComputableInPolyTime.bitsDropWithInput hbody
            (ComputableInPolyTime.unary_mul.comp (hpos_a.prod hwLen_a))) hpn_a
        have hlenEq := ComputableInPolyTime.decide_eq'
          (ComputableInPolyTime.length_bits.comp hbody)
          (ComputableInPolyTime.unary_mul.comp (hk_a.prod hwLen_a))
        have hc12 :=
          (ComputableInPolyTime.bool_and.comp (htag.prod hlenEq)).computableInPolyTimeWithOracle
            (canonicalSigmaPOracle i)
        have hVw := hV.preprocess (hx_a.prod hw)
        exact (hc12.prod hVw).map ComputableInPolyTime.bool_and
      exact oracle_bind_with
        (g := fun (p : (List (List Bool × List Bool) × List Bool) ×
            (Bool × List (List (List Bool)))) (ys : List (List Bool)) =>
          let S := p.1.1
          let x := p.1.2
          let pos := insertPos S x
          let X := pack x.length (insertKey S x)
          let k := scheme.numChunks X
          let wLen := pL.eval (scheme.chunkLen X)
          ((List.range (q₂ X.length)).any (fun j =>
              let yj := ys.getD j []
              let body := yj.tail
              let w := (body.drop (pos * wLen)).take (pL.eval x.length)
              yj.headD false && decide (body.length = k * wLen) && V (x, w)),
            ys))
        hys (hfound.prod (hpy_ys.computableInPolyTimeWithOracle (canonicalSigmaPOracle i)))
    let comb : (List (List Bool × List Bool) × List Bool) →
        (Bool × List (List (List Bool))) → (Bool × List (List Bool)) →
        (Bool × List (List (List Bool))) :=
      fun q st res =>
        let S := q.1
        let x := q.2
        let pos := insertPos S x
        let X := pack x.length (insertKey S x)
        (st.1 || res.1, st.2 ++ [simReply X S pos res.2])
    have hcomb : ComputableInPolyTime
        (fun r : ((List (List Bool × List Bool) × List Bool) ×
            (Bool × List (List (List Bool)))) × (Bool × List (List Bool)) => comb r.1.1 r.1.2 r.2)
        (encPair (encPair encSX encSt) encT) encSt := by
      let encAll := encPair (encPair encSX encSt) encT
      have hr1 := ComputableInPolyTime.fst (encPair encSX encSt) encT
      have hr2 := ComputableInPolyTime.snd (encPair encSX encSt) encT
      have hq' := hr1.fst'
      have hst' := hr1.snd'
      have hnewF := ComputableInPolyTime.bool_or' hst'.fst' hr2.fst'
      have hys' := hr2.snd'
      have hreply : ComputableInPolyTime
          (fun r : ((List (List Bool × List Bool) × List Bool) ×
              (Bool × List (List (List Bool)))) × (Bool × List (List Bool)) =>
            simReply (pack r.1.1.2.length (insertKey r.1.1.1 r.1.1.2))
              r.1.1.1 (insertPos r.1.1.1 r.1.1.2) r.2.2)
          encAll (encList encBits) := by
        refine ComputableInPolyTime.mapWithInput
          (ComputableInPolyTime.range.comp (hq.comp hq')) ?_
        have ha := ComputableInPolyTime.fst encAll encUnary
        have hj := ComputableInPolyTime.snd encAll encUnary
        have hqa := hq'.comp ha
        have hyj := ComputableInPolyTime.listGetDWithInput (hys'.comp ha) hj []
        have htag : ComputableInPolyTime _ (encPair encAll encUnary) encBool :=
          (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp hyj
        have hbody : ComputableInPolyTime
            (fun p : (((List (List Bool × List Bool) × List Bool) ×
                (Bool × List (List (List Bool)))) × (Bool × List (List Bool))) × ℕ =>
              (p.1.2.2.getD p.2 []).tail) (encPair encAll encUnary) encBits :=
          (ComputableInPolyTime.bitsDropWithInput hyj (.const 1)).of_enc_eq fun _ => by
            simp [List.drop_one]
        have hcnt := ComputableInPolyTime.countWithInput
          ((bits_encList_polyTime encBool).1.comp
            (ComputableInPolyTime.bitsTakeWithInput hbody (hPkm.comp hqa)))
          (.const true)
        have hl : ComputableInPolyTime
            (fun p : (((List (List Bool × List Bool) × List Bool) ×
                (Bool × List (List (List Bool)))) × (Bool × List (List Bool))) × ℕ =>
              optAIdx (pack p.1.1.1.2.length (insertKey p.1.1.1.1 p.1.1.1.2))
                (p.1.2.2.getD p.2 [])) (encPair encAll encUnary) encUnary :=
          ComputableInPolyTime.ite' htag (hk.comp hqa) hcnt
        have hlt := ComputableInPolyTime.unary_lt.comp (hl.prod (hk.comp hqa))
        have hne := ComputableInPolyTime.decide_ne hl (hpos.comp hqa)
        have hcond := ComputableInPolyTime.bool_and.comp (hlt.prod hne)
        have hltp := ComputableInPolyTime.unary_lt.comp (hl.prod (hpos.comp hqa))
        have hwit1 := (ComputableInPolyTime.listGetDWithInput (hS.comp hqa) hl ([], [])).snd'
        have hwit2 := (ComputableInPolyTime.listGetDWithInput (hS.comp hqa)
          (ComputableInPolyTime.unary_sub.comp (hl.prod (.const 1))) ([], [])).snd'
        have hwitL : ComputableInPolyTime
            (fun p : (((List (List Bool × List Bool) × List Bool) ×
                (Bool × List (List (List Bool)))) × (Bool × List (List Bool))) × ℕ =>
              lookupWitness p.1.1.1.1 (insertPos p.1.1.1.1 p.1.1.1.2)
                (optAIdx (pack p.1.1.1.2.length (insertKey p.1.1.1.1 p.1.1.1.2))
                  (p.1.2.2.getD p.2 []))) (encPair encAll encUnary) encBits := by
          have h := ComputableInPolyTime.ite' hltp hwit1 hwit2
          convert h using 1
          funext p; rw [lookupWitness_eq]; simp only [Function.comp_apply, decide_eq_true_eq]
        have hyes := computableInPolyTime_padBits hwitL (hpLm.comp hqa)
        have hno : ComputableInPolyTime
            (fun p : (((List (List Bool × List Bool) × List Bool) ×
                (Bool × List (List (List Bool)))) × (Bool × List (List Bool))) × ℕ =>
              List.replicate
                (pL.eval (pack p.1.1.1.2.length (insertKey p.1.1.1.1 p.1.1.1.2)).length) false)
            (encPair encAll encUnary) encBits :=
          (bits_encList_polyTime encBool).2.comp
            (ComputableInPolyTime.replicate (hpLm.comp hqa) (.const false))
        have hite := ComputableInPolyTime.ite' hcond hyes hno
        convert hite using 1
        funext p
        by_cases c1 : optAIdx (pack p.1.1.1.2.length (insertKey p.1.1.1.1 p.1.1.1.2))
            (p.1.2.2.getD p.2 []) <
            scheme.numChunks (pack p.1.1.1.2.length (insertKey p.1.1.1.1 p.1.1.1.2)) ∧
            optAIdx (pack p.1.1.1.2.length (insertKey p.1.1.1.1 p.1.1.1.2))
            (p.1.2.2.getD p.2 []) ≠ insertPos p.1.1.1.1 p.1.1.1.2 <;> simp
      have hsing := (ComputableInPolyTime.cons (encList encBits)).comp (hreply.prod (.const []))
      have happ := (ComputableInPolyTime.listAppend (encList encBits)).comp (hst'.snd'.prod hsing)
      exact hnewF.prod happ
    have hgrowthPoly : PolyBounded (fun q => (encSX q).length)
        (fun q =>
          let m := (pack q.2.length (insertKey q.1 q.2)).length
          2 * (q₂ m * (2 * pL.eval m + 1)) + 1) := by
      have hqP := hq.polyBounded
      have hpP := hpLm.polyBounded
      exact ((PolyBounded.const 2).mul
        (hqP.mul (((PolyBounded.const 2).mul hpP).add (.const 1)))).add (.const 1)
    have hiter := oracle_iterateWith_of_combine_bound
      (encS := encSt) (encT := encT)
      (count := fun q => 1 + r₂ (pack q.2.length (insertKey q.1 q.2)).length)
      (initial := fun _ => (false, []))
      (inner := fun q st =>
        let X := pack q.2.length (insertKey q.1 q.2)
        let k := scheme.numChunks X
        let wLen := pL.eval (scheme.chunkLen X)
        let ys := f (X, st.2.length, st.2)
        let pos := insertPos q.1 q.2
        let foundNow := (List.range (q₂ X.length)).any (fun j =>
          let yj := ys.getD j []
          let body := yj.tail
          let w := (body.drop (pos * wLen)).take (pL.eval q.2.length)
          yj.headD false && decide (body.length = k * wLen) && V (q.2, w))
        (foundNow, ys))
      (combine := comb)
      hrounds (.const (false, [])) hstepInner hcomb hgrowthPoly
      (fun q st res => by
        dsimp only [encSt, comb, simReply]
        simp only [length_encPair, encBool_apply, List.length_singleton, encList_append,
          encList_cons, encList_nil, List.length_append, List.append_nil, length_frame,
          length_encList, List.map_map, Function.comp_def, encBits_apply]
        have hel : ∀ j ∈ List.range (q₂ (pack q.2.length (insertKey q.1 q.2)).length),
            2 * (if optAIdx (pack q.2.length (insertKey q.1 q.2)) (res.2.getD j []) <
                scheme.numChunks (pack q.2.length (insertKey q.1 q.2)) ∧
                optAIdx (pack q.2.length (insertKey q.1 q.2)) (res.2.getD j []) ≠
                insertPos q.1 q.2 then
              padBits (lookupWitness q.1 (insertPos q.1 q.2)
                (optAIdx (pack q.2.length (insertKey q.1 q.2)) (res.2.getD j [])))
                (pL.eval (pack q.2.length (insertKey q.1 q.2)).length)
            else List.replicate (pL.eval (pack q.2.length (insertKey q.1 q.2)).length) false).length
              + 1 = 2 * pL.eval (pack q.2.length (insertKey q.1 q.2)).length + 1 := by
          intro j _; split_ifs <;> simp [length_padBits]
        rw [List.map_congr_left hel, List.map_const', List.length_range, List.sum_replicate,
          smul_eq_mul]
        omega)
    have hguard : ComputableInPolyTime
        (fun q : List (List Bool × List Bool) × List Bool =>
          decide (insertPos q.1 q.2 < scheme.numChunks (pack q.2.length (insertKey q.1 q.2))) &&
            decide (scheme.numChunks (pack q.2.length (insertKey q.1 q.2)) = q.1.length + 1) &&
            decide (scheme.chunkLen (pack q.2.length (insertKey q.1 q.2)) = q.2.length))
        encSX encBool := by
      have hc1 := ComputableInPolyTime.unary_lt.comp (hpos.prod hk)
      have hc2 := ComputableInPolyTime.decide_eq' hk
        (ComputableInPolyTime.unary_add.comp
          (((ComputableInPolyTime.length_list encPairBB).comp hS).prod (.const 1)))
      have hc3 := ComputableInPolyTime.decide_eq' hcl hn
      exact ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp (hc1.prod hc2)).prod hc3)
    have hres := oracle_cond (hguard.computableInPolyTimeWithOracle _)
      (hiter.map (ComputableInPolyTime.fst encBool (encList (encList encBits))))
      ((ComputableInPolyTime.const false).computableInPolyTimeWithOracle _)
    convert hres using 1
  -- Step 2: `dec` is computable in polynomial time with oracle.
  have hdec : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i) dec
      (encPair encBits encBits) encBool := by
    have hadv :=
      stAdviceDecoder.computableInPolyTime.comp (ComputableInPolyTime.fst encBits encBits)
    have hx := ComputableInPolyTime.snd encBits encBits
    have hinQ : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
        (fun inp : List Bool × List Bool =>
          let adv := stAdviceDecoder.decode inp.1
          (List.range adv.1.length).any (fun idx =>
            let pair := adv.1.getD idx ([], [])
            decide (pair.1 = inp.2) && decide (pair.2.length = pL.eval inp.2.length) &&
              V (inp.2, pair.2)))
        (encPair encBits encBits) encBool := by
      refine oracle_anyRange (pred := fun inp idx =>
          let pair := (stAdviceDecoder.decode inp.1).1.getD idx ([], [])
          decide (pair.1 = inp.2) && decide (pair.2.length = pL.eval inp.2.length) &&
            V (inp.2, pair.2))
        ((ComputableInPolyTime.length_list encPairBB).comp hadv.fst') ?_
      have hi := ComputableInPolyTime.fst (encPair encBits encBits) encUnary
      have hidx := ComputableInPolyTime.snd (encPair encBits encBits) encUnary
      have hpair := ComputableInPolyTime.listGetDWithInput (hadv.fst'.comp hi) hidx ([], [])
      have hx' := hx.comp hi
      have hc1 := ComputableInPolyTime.decide_eq' hpair.fst' hx'
      have hc2 := ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.length_bits.comp hpair.snd')
        ((ComputableInPolyTime.unary_eval pL).comp (ComputableInPolyTime.length_bits.comp hx'))
      have hc12 :=
        (ComputableInPolyTime.bool_and.comp (hc1.prod hc2)).computableInPolyTimeWithOracle
          (canonicalSigmaPOracle i)
      have hVp := hV.preprocess (hx'.prod hpair.snd')
      exact (hc12.prod hVp).map ComputableInPolyTime.bool_and
    have hinS : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
        (fun inp : List Bool × List Bool =>
          let adv := stAdviceDecoder.decode inp.1
          (List.range adv.2.length).any (fun idx => simFoundOn (adv.2.getD idx []) inp.2))
        (encPair encBits encBits) encBool := by
      refine oracle_anyRange (pred := fun inp idx =>
          simFoundOn ((stAdviceDecoder.decode inp.1).2.getD idx []) inp.2)
        ((ComputableInPolyTime.length_list (encList encPairBB)).comp hadv.snd') ?_
      have hi := ComputableInPolyTime.fst (encPair encBits encBits) encUnary
      have hidx := ComputableInPolyTime.snd (encPair encBits encBits) encUnary
      have hSi := ComputableInPolyTime.listGetDWithInput (hadv.snd'.comp hi) hidx []
      exact hsimFound.preprocess (hSi.prod (hx.comp hi))
    exact (hinQ.prod hinS).map ComputableInPolyTime.bool_or
  -- Step 3: Soundness of `simFoundOn`.
  have hsim_sound : ∀ S x, simFoundOn S x = true → x ∈ L := by
    intro S x htrue
    dsimp only [simFoundOn] at htrue
    split_ifs at htrue with hgd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hgd
    set X := pack x.length (insertKey S x)
    set k := scheme.numChunks X
    set wLen := pL.eval (scheme.chunkLen X)
    set pos := insertPos S x
    obtain ⟨⟨hpos_lt, _⟩, hcl_eq⟩ := hgd
    have hinv : ∀ t : ℕ,
        (iterFun t
          (fun st : Bool × List (List (List Bool)) =>
            let ys := f (X, st.2.length, st.2)
            let foundNow := (List.range (q₂ X.length)).any (fun j =>
              let yj := ys.getD j []
              let body := yj.tail
              let w := (body.drop (pos * wLen)).take (pL.eval x.length)
              yj.headD false && decide (body.length = k * wLen) && V (x, w))
            (st.1 || foundNow, st.2 ++ [simReply X S pos ys]))
          (false, [])).1 = true → x ∈ L := by
      intro t
      induction t with
      | zero => rw [iterFun_zero]; intro h; cases h
      | succ t ih =>
        rw [iterFun_succ]
        intro h
        simp only [Bool.or_eq_true] at h
        rcases h with h1 | h2
        · exact ih h1
        · obtain ⟨j, _, hj⟩ := List.any_eq_true.mp h2
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
          refine ⟨_, ?_, hj.2⟩
          have hwLen_eq : wLen = pL.eval x.length := by rw [← hcl_eq]
          rw [List.length_take, List.length_drop, hj.1.2, hwLen_eq]
          have hmul : (pos + 1) * pL.eval x.length ≤ k * pL.eval x.length :=
            Nat.mul_le_mul_right _ (by omega)
          rw [add_mul, one_mul] at hmul
          omega
    exact hinv _ htrue
  -- Step 4: Good pairs & greedy cover.
  let Uset (n : ℕ) : Finset (List Bool) :=
    (Finset.univ : Finset (Fin n → Bool)).image List.ofFn |>.filter (fun u => u ∈ L)
  have hUset_mem (n : ℕ) (u : List Bool) : u ∈ Uset n ↔ u.length = n ∧ u ∈ L := by
    simp only [Uset, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨g, rfl⟩, hu⟩; exact ⟨List.length_ofFn, hu⟩
    · rintro ⟨rfl, hu⟩; exact ⟨⟨fun i => u[i], List.ofFn_getElem⟩, hu⟩
  have hUset_card (n : ℕ) : (Uset n).card ≤ 2 ^ n := by
    calc (Uset n).card
        ≤ ((Finset.univ : Finset (Fin n → Bool)).image List.ofFn).card := Finset.card_filter_le _ _
      _ ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_image_le
      _ = 2 ^ n := by simp
  let mkPairList (A : Finset (List Bool)) : List (List Bool × List Bool) :=
    (finsetSortBits A).map (fun u => (u, wit u))
  -- `(S, x)` is good if in the first `r₂ X.length` rounds no parallel query is Option A on `pos`.
  let goodPair (n : ℕ) (S : Finset (List Bool)) (x : List Bool) : Prop :=
    let A := insert x S
    let xs := finsetSortBits A
    let X := pack n xs
    let pos := insertPos (mkPairList S) x
    ∀ t < r₂ X.length, ∀ j < q₂ X.length,
      optAIdx X ((f (X, t, runHist f (fullReply X) X t)).getD j []) ≠ pos
  have hcover_large : ∀ n ≥ N₀,
      ∃ (Ss : List (Finset (List Bool))) (Qrem : Finset (List Bool)),
        Ss.length ≤ n * p n ∧
        (∀ S ∈ Ss, S ⊆ Uset n ∧ S.card = p n - 1) ∧
        Qrem ⊆ Uset n ∧ Qrem.card < p n ∧
        ∀ x ∈ Uset n, x ∈ Qrem ∨ ∃ S ∈ Ss, x ∉ S ∧ goodPair n S x := by
    intro n hn
    have hsp := hpack_spec n hn
    refine exists_good_cover (Uset n) (goodPair n) hsp.1 (hUset_card n) ?_
    intro A hAU hAcard
    let xs := finsetSortBits A
    have hxs_len : xs.length = p n := (finsetSortBits_length A).trans hAcard
    have hxs_w : ∀ u ∈ xs, u.length = n := fun u hu =>
      ((hUset_mem n u).mp (hAU (finsetSortBits_mem.mp hu))).1
    let X := pack n xs
    have hXsp := hsp.2 xs hxs_len hxs_w
    have hprod_lt : r₂ X.length * q₂ X.length < p n := hXsp.2.2.2
    let queried : Finset ℕ :=
      ((Finset.range (r₂ X.length)) ×ˢ (Finset.range (q₂ X.length))).image
        (fun tj => optAIdx X ((f (X, tj.1, runHist f (fullReply X) X tj.1)).getD tj.2 []))
    have hqueried_card : queried.card < p n := by
      calc queried.card
          ≤ ((Finset.range (r₂ X.length)) ×ˢ (Finset.range (q₂ X.length))).card :=
            Finset.card_image_le
        _ = r₂ X.length * q₂ X.length := by rw [Finset.card_product, Finset.card_range,
            Finset.card_range]
        _ < p n := hprod_lt
    have hex_pos : ∃ pos ∈ Finset.range (p n), pos ∉ queried := by
      by_contra hall
      push Not at hall
      have hsub : Finset.range (p n) ⊆ queried := fun a ha => hall a ha
      have := Finset.card_le_card hsub
      rw [Finset.card_range] at this
      omega
    obtain ⟨pos, hpos_mem, hpos_not⟩ := hex_pos
    have hpos_lt : pos < p n := Finset.mem_range.mp hpos_mem
    let x := xs.getD pos []
    have hx_mem : x ∈ A := by
      rw [← finsetSortBits_mem]
      change xs.getD pos [] ∈ xs
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _
    refine ⟨x, hx_mem, ?_⟩
    have hins_eq : insert x (A.erase x) = A := Finset.insert_erase hx_mem
    have hkey_eq : insertKey (mkPairList (A.erase x)) x = xs := by
      have hmk_keys : (mkPairList (A.erase x)).map Prod.fst = finsetSortBits (A.erase x) := by
        simp [mkPairList, List.map_map, Function.comp_def]
      have h1 := insertKey_eq_finsetSortBits (S := mkPairList (A.erase x)) (A := A.erase x) (x := x)
        (by rw [hmk_keys]; exact finsetSortBits_pairwise _)
        (fun u => by rw [hmk_keys]; exact finsetSortBits_mem)
        (Finset.notMem_erase x A)
      rwa [hins_eq] at h1
    have hpos_eq : insertPos (mkPairList (A.erase x)) x = pos := by
      have h1 := insertKey_getD_pos (mkPairList (A.erase x)) x
      rw [hkey_eq] at h1
      have hnd : xs.Nodup := finsetSortBits_nodup A
      have hp1 : insertPos (mkPairList (A.erase x)) x < xs.length := by
        have := insertKey_length (mkPairList (A.erase x)) x
        rw [hkey_eq, hxs_len] at this
        have hle : insertPos (mkPairList (A.erase x)) x ≤ (mkPairList (A.erase x)).length :=
          insertPos_le_length _ _
        omega
      have hp2 : pos < xs.length := by omega
      rw [List.getD_eq_getElem _ _ hp1] at h1
      have h2 : xs[pos] = x := (List.getD_eq_getElem _ _ hp2).symm
      exact (List.Nodup.getElem_inj_iff hnd).mp (h1.trans h2.symm)
    intro t ht j hj
    simp only [hins_eq] at ht hj ⊢
    rw [hpos_eq]
    intro heq
    exact hpos_not (Finset.mem_image.mpr
      ⟨(t, j), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ht, Finset.mem_range.mpr hj⟩, heq⟩)
  let advData (n : ℕ) :
      List (List Bool × List Bool) × List (List (List Bool × List Bool)) :=
    if h : n ≥ N₀ then
      let Ss := (hcover_large n h).choose
      let Qrem := (hcover_large n h).choose_spec.choose
      (mkPairList Qrem, Ss.map mkPairList)
    else (mkPairList (Uset n), [])
  let advice (n : ℕ) : List Bool := stAdviceEnc (advData n)
  have hadv_poly : PolynomiallyBounded (fun n => (advice n).length) := by
    refine stAdvice_polynomiallyBounded pL N₀ p hp_poly advData fun n hn => ?_
    simp only [advData, hn, ↓reduceDIte]
    obtain ⟨hSs_len, hSs_sub, hQsub, hQcard, _⟩ := (hcover_large n hn).choose_spec.choose_spec
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [mkPairList, finsetSortBits_length] using hQcard
    · intro q hq
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hq
      have hu' := (hUset_mem n u).mp (hQsub (finsetSortBits_mem.mp hu))
      exact ⟨hu'.1, by rw [hwit_len, hu'.1]⟩
    · simpa using hSs_len
    · intro S' hS'
      obtain ⟨S, hS_mem, rfl⟩ := List.mem_map.mp hS'
      refine ⟨?_, ?_⟩
      · simp only [mkPairList, List.length_map, finsetSortBits_length, (hSs_sub S hS_mem).2]
        exact Nat.sub_le _ _
      · intro q hq
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hq
        have hu' := (hUset_mem n u).mp ((hSs_sub S hS_mem).1 (finsetSortBits_mem.mp hu))
        exact ⟨hu'.1, by rw [hwit_len, hu'.1]⟩
  -- Step 5: Correctness `x ∈ L ↔ dec (advice x.length, x) = true`.
  refine mem_DeltaPPoly_succ_of_decider advice hadv_poly dec hdec fun x => ?_
  have hdec_adv : stAdviceDecoder.decode (advice x.length) = advData x.length :=
    stAdviceDecoder.decode_enc _
  constructor
  · intro hxL
    set n := x.length
    have hxU : x ∈ Uset n := (hUset_mem n x).mpr ⟨rfl, hxL⟩
    simp only [dec, hdec_adv, Bool.or_eq_true]
    by_cases hn : n ≥ N₀
    · simp only [advData, hn, ↓reduceDIte]
      set Ss := (hcover_large n hn).choose
      set Qrem := (hcover_large n hn).choose_spec.choose
      obtain ⟨_, hSs_sub, hQsub, _, hcov⟩ := (hcover_large n hn).choose_spec.choose_spec
      rcases hcov x hxU with hxQ | ⟨S, hS_mem, hxnotS, hgoodSx⟩
      · left
        have hmem_pair : (x, wit x) ∈ mkPairList Qrem :=
          List.mem_map.mpr ⟨x, finsetSortBits_mem.mpr hxQ, rfl⟩
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem_pair
        refine List.any_eq_true.mpr ⟨idx, List.mem_range.mpr hidx_lt, ?_⟩
        rw [List.getD_eq_getElem _ _ hidx_lt, hidx_eq]
        simp [hwit_len, hwit_ok hxL]
      · right
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hS_mem
        have hidx_map : idx < (Ss.map mkPairList).length := by rw [List.length_map]; exact hidx_lt
        refine List.any_eq_true.mpr ⟨idx, List.mem_range.mpr hidx_map, ?_⟩
        rw [List.getD_eq_getElem _ _ hidx_map, List.getElem_map, hidx_eq]
        let Slist := mkPairList S
        let pos := insertPos Slist x
        let xs := insertKey Slist x
        let X := pack n xs
        have hSsubU := (hSs_sub S hS_mem).1
        have hScard := (hSs_sub S hS_mem).2
        have hmk_keys : Slist.map Prod.fst = finsetSortBits S := by
          simp [Slist, mkPairList, List.map_map, Function.comp_def]
        have hxs_sort : xs = finsetSortBits (insert x S) :=
          insertKey_eq_finsetSortBits
            (by rw [hmk_keys]; exact finsetSortBits_pairwise _)
            (fun u => by rw [hmk_keys]; exact finsetSortBits_mem) hxnotS
        have hxs_len : xs.length = p n := by
          rw [hxs_sort, finsetSortBits_length, Finset.card_insert_of_notMem hxnotS, hScard]
          have := (hpack_spec n hn).1; omega
        have hxs_w : ∀ u ∈ xs, u.length = n := by
          intro u hu
          rw [hxs_sort, finsetSortBits_mem, Finset.mem_insert] at hu
          rcases hu with rfl | huS
          · rfl
          · exact ((hUset_mem n u).mp (hSsubU huS)).1
        have hXsp := (hpack_spec n hn).2 xs hxs_len hxs_w
        have hSlist_len : Slist.length = p n - 1 := by
          simp [Slist, mkPairList, finsetSortBits_length, hScard]
        have hpos_lt : pos < p n := by
          have : pos ≤ Slist.length := insertPos_le_length _ _
          have := (hpack_spec n hn).1; omega
        have hguard_ok : (decide (pos < scheme.numChunks X) &&
            decide (scheme.numChunks X = Slist.length + 1) &&
            decide (scheme.chunkLen X = n)) = true := by
          have hp2 := (hpack_spec n hn).1
          rw [hXsp.1, hXsp.2.1, hSlist_len]
          simp only [hpos_lt, decide_true, Bool.true_and, Bool.and_true, decide_eq_true_eq]
          omega
        let simStep : Bool × List (List (List Bool)) → Bool × List (List (List Bool)) :=
          fun st =>
            let ys := f (X, st.2.length, st.2)
            let foundNow := (List.range (q₂ X.length)).any (fun j =>
              let yj := ys.getD j []
              let body := yj.tail
              let w := (body.drop (pos * pL.eval (scheme.chunkLen X))).take (pL.eval n)
              yj.headD false && decide (body.length = scheme.numChunks X *
                pL.eval (scheme.chunkLen X)) && V (x, w))
            (st.1 || foundNow, st.2 ++ [simReply X Slist pos ys])
        have hsim_eq : simFoundOn Slist x = (iterFun (1 + r₂ X.length) simStep (false, [])).1 := by
          dsimp only [simFoundOn]
          change (if decide (pos < scheme.numChunks X) &&
              decide (scheme.numChunks X = Slist.length + 1) &&
              decide (scheme.chunkLen X = n) then _ else false) = _
          rw [hguard_ok]
          rfl
        change simFoundOn Slist x = true
        rw [hsim_eq]
        have hgetX_pos : scheme.getChunk X pos = x := by
          rw [hXsp.2.2.1 pos hpos_lt]
          exact insertKey_getD_pos Slist x
        have hgetX_mem : ∀ l < p n, scheme.getChunk X l ∈ Uset n := by
          intro l hl
          rw [hXsp.2.2.1 l hl]
          have hmem : xs.getD l [] ∈ xs := by
            rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
          rw [hxs_sort, finsetSortBits_mem, Finset.mem_insert] at hmem
          rw [hxs_sort]
          rcases hmem with hEq | huS
          · rw [hEq]; exact hxU
          · exact hSsubU huS
        have hlookup_wit : ∀ l < p n, l ≠ pos →
            lookupWitness Slist pos l = wit (scheme.getChunk X l) := by
          intro l hl hne
          rw [hXsp.2.2.1 l hl]
          have hget := insertKey_getD_ne Slist x (by omega) hne
          change xs.getD l [] = _ at hget
          rw [hget]
          rw [lookupWitness_eq]
          by_cases hlt : l < pos
          · simp only [pos, hlt, ↓reduceIte]
            have hltS : l < Slist.length := by omega
            rw [List.getD_eq_getElem _ _ hltS]
            simp [Slist, mkPairList]
          · simp only [pos, hlt, ↓reduceIte]
            have hltS : l - 1 < Slist.length := by omega
            rw [List.getD_eq_getElem _ _ hltS]
            simp [Slist, mkPairList]
        -- Since `(S, x)` is good, `sim` history equals `full` history for ALL `t ≤ r₂ X.length`!
        have hhist_eq : ∀ t ≤ r₂ X.length,
            (iterFun t simStep (false, [])).2 = runHist f (fullReply X) X t := by
          intro t ht
          induction t with
          | zero => rw [iterFun_zero, runHist_zero]
          | succ t ih =>
            have ht_lt : t < r₂ X.length := by omega
            have hprev := ih (Nat.le_of_lt ht_lt)
            rw [iterFun_succ]
            dsimp only [simStep]
            rw [hprev, runHist_length, runHist_succ]
            congr 1; congr 1
            set ys := f (X, t, runHist f (fullReply X) X t)
            dsimp only [simReply, fullReply]
            refine List.map_congr_left fun j hj => ?_
            have hj_lt : j < q₂ X.length := List.mem_range.mp hj
            have hne_pos : optAIdx X (ys.getD j []) ≠ pos := by
              have hg := hgoodSx
              dsimp only [goodPair] at hg
              rw [← hxs_sort] at hg
              exact hg t ht_lt j hj_lt
            by_cases hlt_k : optAIdx X (ys.getD j []) < scheme.numChunks X
            · change (if optAIdx X (ys.getD j []) < scheme.numChunks X ∧
                    optAIdx X (ys.getD j []) ≠ pos then _ else _) =
                  if optAIdx X (ys.getD j []) < scheme.numChunks X then _ else _
              split_ifs with h1
              · rw [hlookup_wit _ (hXsp.1 ▸ hlt_k) hne_pos]
              · exact absurd ⟨hlt_k, hne_pos⟩ h1
            · change (if optAIdx X (ys.getD j []) < scheme.numChunks X ∧
                    optAIdx X (ys.getD j []) ≠ pos then _ else _) =
                  if optAIdx X (ys.getD j []) < scheme.numChunks X then _ else _
              simp only [hlt_k, false_and, ↓reduceIte]
        -- Apply `hwin` to the canonical full Teacher `zs t := fullReply X (...)`.
        let zs : ℕ → List (List Bool) := fun t =>
          fullReply X (f (X, t, runHist f (fullReply X) X t))
        have hzs_ok : ∀ t < 1 + r₂ X.length, (zs t).length = q₂ X.length ∧
            ∀ z ∈ zs t, z.length = pL.eval X.length := by
          intro t _
          refine ⟨by simp [zs, fullReply], fun z hz => ?_⟩
          simp only [zs, fullReply, List.mem_map] at hz
          obtain ⟨j, _, rfl⟩ := hz
          split_ifs <;> simp [length_padBits]
        obtain ⟨t, ht, j, hj, hφ⟩ := hwin X zs hzs_ok
        rw [← runHist_eq_map] at hφ
        set ys := f (X, t, runHist f (fullReply X) X t)
        set yj := ys.getD j []
        dsimp only [parSearchProblem] at hφ
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hφ
        -- `yj` cannot be Option A (every chunk is in `Uset n ⊆ L` and `fullReply` gives `wit`).
        have htag_true : yj.headD false = true := by
          by_contra htag_f
          have htag_f' : yj.headD false = false := Bool.eq_false_iff.mpr htag_f
          have hφ2 := hφ.2
          simp only [htag_f', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
            decide_eq_true_eq, Bool.not_eq_true'] at hφ2
          set l := (yj.tail.take (Pk.eval X.length)).count true
          have hopt_eq : optAIdx X yj = l := by
            dsimp only [optAIdx]
            rw [htag_f']; rfl
          have hl_lt_k : l < scheme.numChunks X := hφ2.1
          have hl_lt_p : l < p n := hXsp.1 ▸ hl_lt_k
          have hzt_j :
              (zs t).getD j [] = padBits (wit (scheme.getChunk X l)) (pL.eval X.length) := by
            dsimp only [zs, fullReply]
            rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]
            change (if optAIdx X yj < scheme.numChunks X then _ else _) = _
            rw [hopt_eq]
            simp [hl_lt_k]
          have hxl_le : pL.eval (scheme.getChunk X l).length ≤ pL.eval X.length :=
            poly_eval_mono pL ((scheme.hchunk_le X l).trans (scheme.hchunkLen_le X))
          have hwit_take : ((zs t).getD j []).take (pL.eval (scheme.getChunk X l).length) =
              wit (scheme.getChunk X l) := by
            rw [hzt_j]
            exact take_padBits_of_le (hwit_len _) hxl_le
          have hVwit : V (scheme.getChunk X l, wit (scheme.getChunk X l)) = true :=
            hwit_ok ((hUset_mem n _).mp (hgetX_mem l hl_lt_p)).2
          have hfalse := hφ2.2
          rw [hwit_take, hVwit] at hfalse
          cases hfalse
        -- Therefore `yj` is Option B with valid witnesses for all `l < k`, in particular `l = pos`!
        have hφ2 := hφ.2
        simp only [htag_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true, List.mem_range] at hφ2
        have hVpos : V (x, (yj.tail.drop (pos * pL.eval (scheme.chunkLen X))).take (pL.eval n)) =
            true := by
          have h1 := hφ2.2 pos (hXsp.1.symm ▸ hpos_lt)
          rwa [hgetX_pos] at h1
        -- So at step `t + 1 ≤ 1 + r₂ X.length`, `simStep` sets `found = true`!
        have hstep_true : (iterFun (t + 1) simStep (false, [])).1 = true := by
          rw [iterFun_succ]
          dsimp only [simStep]
          rw [hhist_eq t (by omega), runHist_length]
          simp only [Bool.or_eq_true]
          right
          refine List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj, ?_⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨htag_true, hφ2.1⟩, hVpos⟩
        have hmono : ∀ d, (iterFun (t + 1 + d) simStep (false, [])).1 = true := by
          intro d
          induction d with
          | zero => exact hstep_true
          | succ d ih =>
            rw [← Nat.add_assoc, iterFun_succ]
            dsimp only [simStep]
            rw [ih]; rfl
        have hfin := hmono (1 + r₂ X.length - (t + 1))
        rw [Nat.add_sub_cancel' (by omega)] at hfin
        exact hfin
    · simp only [advData, hn, ↓reduceDIte]
      left
      have hmem_pair : (x, wit x) ∈ mkPairList (Uset n) :=
        List.mem_map.mpr ⟨x, finsetSortBits_mem.mpr hxU, rfl⟩
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem_pair
      refine List.any_eq_true.mpr ⟨idx, List.mem_range.mpr hidx_lt, ?_⟩
      rw [List.getD_eq_getElem _ _ hidx_lt, hidx_eq]
      simp [hwit_len, hwit_ok hxL]
  · intro htrue
    simp only [dec, hdec_adv, Bool.or_eq_true] at htrue
    rcases htrue with hQ | hS
    · obtain ⟨idx, _, hidx⟩ := List.any_eq_true.mp hQ
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hidx
      exact ⟨((advData x.length).1.getD idx ([], [])).2, hidx.1.2, hidx.2⟩
    · obtain ⟨idx, _, hidx⟩ := List.any_eq_true.mp hS
      exact hsim_sound _ x hidx

/-- **Theorem 1.4 (`thm:st2`, general form, `introduction.tex:160-164`,
`student-teacher.tex:68-98`)**:
If `Σ^p_{i+1} ⊈ Δ^p_{i+1}/poly`, then for unary polynomial-time functions `r₁, q₁, r₂, q₂` with
`m ↦ r₁ m * q₁ m` strongly sublinear, unbounded, and monotone, `∀ m, 1 ≤ q₁ m`, and
`∀ᶠ m, r₂ m * q₂ m < r₁ m * q₁ m`, we have
`ST^{Σ^p_i}[1 + r₁(m), q₁(m)] ⊈ ST^{Σ^p_i}[1 + r₂(m), q₂(m)]`. -/
theorem thm_st2 {i : ℕ} {r₁ q₁ r₂ q₂ : ℕ → ℕ}
    (hsep : ¬ SigmaP (i + 1) encBits ⊆ DeltaPPoly (i + 1))
    (hmono : Monotone (fun m => r₁ m * q₁ m))
    (hunbdd : IsUnbounded (fun m => r₁ m * q₁ m))
    (hsub : IsStronglySublinear (fun m => r₁ m * q₁ m))
    (hr₁ : ComputableInPolyTime r₁ encUnary encUnary)
    (hq₁ : ComputableInPolyTime q₁ encUnary encUnary)
    (hr₂ : ComputableInPolyTime r₂ encUnary encUnary)
    (hq₂ : ComputableInPolyTime q₂ encUnary encUnary)
    (hq₁_pos : ∀ m, 1 ≤ q₁ m)
    (hlt : ∃ M₀, ∀ m ≥ M₀, r₂ m * q₂ m < r₁ m * q₁ m) :
    ¬ StudentTeacherClass i (fun m => 1 + r₁ m) q₁ ⊆
        StudentTeacherClass i (fun m => 1 + r₂ m) q₂ := by
  classical
  intro hsub_st
  apply hsep
  intro L hL
  obtain ⟨pL, V, hV, hLV⟩ := (mem_SigmaP_succ_iff_exists_verifier i L).mp hL
  have hLeq : L =
      {x : List Bool | ∃ y : List Bool, y.length = pL.eval x.length ∧ V (x, y) = true} :=
    Set.ext hLV
  rw [hLeq]
  let g : ℕ → ℕ := fun m => r₁ m * q₁ m
  have hg : ComputableInPolyTime g encUnary encUnary :=
    ComputableInPolyTime.unary_mul.comp (hr₁.prod hq₁)
  let scheme := flatChunkScheme g hg
  have hP_in : parSearchProblem i scheme pL V hV ∈
      StudentTeacherClass i (fun m => 1 + r₁ m) q₁ :=
    parSearchProblem_mem_ST i scheme pL V hV r₁ q₁ hr₁ hq₁ hq₁_pos
      (fun x => by simp only [scheme, flatChunkScheme_numChunks, g, le_rfl])
  have hP_small : parSearchProblem i scheme pL V hV ∈
      StudentTeacherClass i (fun m => 1 + r₂ m) q₂ :=
    hsub_st hP_in
  obtain ⟨d, hd, M, hM⟩ := hsub.exists_bound
  obtain ⟨n₁, hn₁⟩ := exists_fixedPoint_mul hmono hunbdd hsub.isSublinear
  obtain ⟨m₂, hm₂⟩ := hunbdd.exists_ge 2
  obtain ⟨M₀, hM₀⟩ := hlt
  let N₀ := max (max (max n₁ m₂) M₀) 1
  let p : ℕ → ℕ := fun n =>
    if h : n ≥ N₀ then
      (hn₁ n (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
        (le_max_left _ _)) h)).choose
    else 2
  have hp_spec : ∀ n ≥ N₀, 2 ≤ p n ∧ g (n * p n) = p n ∧ M₀ ≤ n * p n := by
    intro n hn
    have hn_n1 : n₁ ≤ n :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hn
    have hn_m2 : m₂ ≤ n :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _) |>.trans hn
    have hn_M0 : M₀ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    simp only [p, hn, ↓reduceDIte]
    have hspec := (hn₁ n hn_n1).choose_spec
    have h2 : 2 ≤ g n := hm₂.trans (hmono hn_m2)
    have hle : g n ≤ g (n * (hn₁ n hn_n1).choose) :=
      hmono (Nat.le_mul_of_pos_right n (by omega))
    have hM0_le : M₀ ≤ n * (hn₁ n hn_n1).choose :=
      hn_M0.trans (Nat.le_mul_of_pos_right n (by omega))
    have h2k : 2 ≤ (hn₁ n hn_n1).choose := by
      dsimp only [g] at hle
      rw [hspec.2] at hle
      exact h2.trans hle
    exact ⟨h2k, hspec.2, hM0_le⟩
  have hp_poly : PolynomiallyBounded p := by
    refine PolynomiallyBounded.mono_of_le (g := fun n => max M (n ^ (d - 1)) + 2)
      (by fun_prop) fun n => ?_
    by_cases hn : n ≥ N₀
    · have hsp := hp_spec n hn
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      exact (fixedPoint_mul_le_poly hd hM hn1 (by omega) hsp.2.1).trans (Nat.le_add_right _ 2)
    · simp only [p, hn, ↓reduceDIte]; omega
  refine parallelism_separation_of_scheme scheme pL V hV hr₂ hq₂ hP_small N₀ p hp_poly
    (fun _ xs => xs.flatten)
    (computableInPolyTime_flattenBits.comp (ComputableInPolyTime.snd encUnary (encList encBits)))
    ?_
  intro n hn
  have hsp := hp_spec n hn
  have hpn_pos : 0 < p n := by have := hsp.1; omega
  refine ⟨hsp.1, fun xs hxs_len hxs_w => ?_⟩
  have hflat_len : xs.flatten.length = n * p n := by
    rw [List.length_flatten, List.map_congr_left hxs_w, List.map_const', hxs_len,
      List.sum_replicate, smul_eq_mul, Nat.mul_comm]
  have hnum : scheme.numChunks xs.flatten = p n := by
    simp only [scheme, flatChunkScheme_numChunks, hflat_len, hsp.2.1]
  have hcl : scheme.chunkLen xs.flatten = n := by
    simp only [scheme, flatChunkScheme_chunkLen, hflat_len, hsp.2.1]
    exact Nat.mul_div_cancel n hpn_pos
  refine ⟨hnum, hcl, fun j hj => ?_, ?_⟩
  · simp only [scheme, flatChunkScheme_getChunk, hflat_len, hsp.2.1,
      Nat.mul_div_cancel n hpn_pos]
    exact chunkAt_flatten hxs_w (by omega)
  · rw [hflat_len]
    calc r₂ (n * p n) * q₂ (n * p n) < g (n * p n) := hM₀ (n * p n) hsp.2.2
      _ = p n := hsp.2.1

/-- **Theorem 1.4 (`thm:st2`, two-round strict inclusion, `introduction.tex:156-159`)**:
If `Σ^p_{i+1} ⊈ Δ^p_{i+1}/poly`, then for any strongly sublinear, unbounded, monotone,
polynomial-time `q` with `∀ m, 2 ≤ q m`,
`ST^{Σ^p_i}[2, q(m) - 1] ⊊ ST^{Σ^p_i}[2, q(m)]`. -/
theorem thm_st2_two_rounds {i : ℕ} {q : ℕ → ℕ}
    (hsep : ¬ SigmaP (i + 1) encBits ⊆ DeltaPPoly (i + 1))
    (hmono : Monotone q) (hunbdd : IsUnbounded q) (hsub : IsStronglySublinear q)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (hq2 : ∀ m, 2 ≤ q m) :
    StudentTeacherClass i (fun _ => 2) (fun m => q m - 1) ⊂
      StudentTeacherClass i (fun _ => 2) q := by
  have hqsub : ComputableInPolyTime (fun m => q m - 1) encUnary encUnary :=
    ComputableInPolyTime.unary_sub.comp (hq.prod (.const 1))
  refine ⟨StudentTeacherClass.mono hqsub (fun _ => le_rfl) (fun m => Nat.sub_le (q m) 1), ?_⟩
  have h1mul : q = (fun m => 1 * q m) := funext fun m => (one_mul (q m)).symm
  exact thm_st2 (r₁ := fun _ => 1) (q₁ := q) (r₂ := fun _ => 1) (q₂ := fun m => q m - 1)
    hsep (h1mul ▸ hmono) (h1mul ▸ hunbdd) (h1mul ▸ hsub)
    (.const 1) hq (.const 1) hqsub (fun m => by have := hq2 m; omega)
    ⟨0, fun m _ => by have := hq2 m; omega⟩

end Papers.arxiv_2602_19934
