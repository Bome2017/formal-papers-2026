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
import Mathlib.Data.Fintype.Card

/-!
# Adaptivity Separation in Student--Teacher Games (`thm:st1` and `thm:sgall`)

This module formalizes Section 2.1 (`student-teacher.tex:8-65`) and Theorem 1.2 (`thm:sgall`) /
Theorem 1.3 (`thm:st1`) of `arXiv:2602.19934`:

* `adaptSearchProblem`: the `TFΣ^p_{i+2}` search problem `R_adapt` parameterized by a
  `ChunkScheme`.
* `adaptSearchProblem_mem_ST`: upper bound `R_adapt ∈ ST^{Σ^p_i}[r(m) + 1, 1]`.
* `adaptivity_separation_of_scheme`: general parameterized collapse `R_adapt ∈ ST[r₁, q₁]` with
  `r₁(|pack n xs|) ≤ p(n)` implies `L ∈ Δ^p_{i+1}/poly` (reused in `Separations.lean`).
* `thm_st1`: `Σ^p_{i+1} ⊈ Δ^p_{i+1}/poly → ST^{Σ^p_i}[r(m) + 1, 1] ⊈ ST^{Σ^p_i}[r(m), q(m)]`.
* `thm_sgall`: `NP ⊈ P/poly → ST[r(m), 1] ⊊ ST[r(m) + 1, 1]`.
-/

public section

namespace Papers.arxiv_2602_19934

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-- The `TFΣ^p_{i+2}` adaptivity search problem `R_adapt` (`student-teacher.tex:16-23`):
given chunks `x_0, …, x_{k-1}` specified by `scheme`, output a witness for every chunk belonging
to the `Σ^p_{i+1}` language verified by `(pL, V)`. -/
@[expose] noncomputable def adaptSearchProblem (i : ℕ) (scheme : ChunkScheme) (pL : Polynomial ℕ)
    (V : List Bool × List Bool → Bool)
    (hV : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i) V
      (encPair encBits encBits) encBool) : TFSigmaPProblem i :=
  let Pk : Polynomial ℕ := scheme.hnumChunks.polyBounded.exists_polynomial.choose
  let hPk : ∀ x, scheme.numChunks x ≤ Pk.eval x.length :=
    scheme.hnumChunks.polyBounded.exists_polynomial.choose_spec
  { pY := Pk * pL
    pZ := Pk + pL
    φ := fun t =>
      let x := t.1
      let y := t.2.1
      let z := t.2.2
      let k := scheme.numChunks x
      let wLen := pL.eval (scheme.chunkLen x)
      decide (y.length = k * wLen) &&
        (let j := (z.take (Pk.eval x.length)).count true
         if j < k then
           let xj := scheme.getChunk x j
           let wj := (z.drop (Pk.eval x.length)).take (pL.eval xj.length)
           let yj := (y.drop (j * wLen)).take (pL.eval xj.length)
           if V (xj, wj) then V (xj, yj) else true
         else true)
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
      have hyOk := ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.length_bits.comp hy)
        (ComputableInPolyTime.unary_mul.comp (hk.prod hwLen))
      have hPkx := (ComputableInPolyTime.unary_eval Pk).comp
        (ComputableInPolyTime.length_bits.comp hx)
      have hj : ComputableInPolyTime
          (fun t : List Bool × List Bool × List Bool =>
            (t.2.2.take (Pk.eval t.1.length)).count true) enc3 encUnary := by
        have htake := ComputableInPolyTime.bitsTakeWithInput hz hPkx
        have hlist := (bits_encList_polyTime encBool).1.comp htake
        exact ComputableInPolyTime.countWithInput hlist (.const true)
      have hxj := scheme.hgetChunk.comp (hx.prod hj)
      have hxjW := (ComputableInPolyTime.unary_eval pL).comp
        (ComputableInPolyTime.length_bits.comp hxj)
      have hwj := ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput hz hPkx) hxjW
      have hyj := ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput hy
          (ComputableInPolyTime.unary_mul.comp (hj.prod hwLen))) hxjW
      have hVw := hV.preprocess (hxj.prod hwj)
      have hVy := hV.preprocess (hxj.prod hyj)
      have hbranch := oracle_cond hVw hVy
        ((ComputableInPolyTime.const true).computableInPolyTimeWithOracle _)
      have hjlt :=
        (ComputableInPolyTime.unary_lt.comp (hj.prod hk)).computableInPolyTimeWithOracle
          (canonicalSigmaPOracle i)
      have hinner := oracle_ite hjlt hbranch
        ((ComputableInPolyTime.const true).computableInPolyTimeWithOracle _)
      have hprod := (hyOk.computableInPolyTimeWithOracle _).prod hinner
      exact hprod.map ComputableInPolyTime.bool_and
    hbound := by
      intro x y h
      have h0 := h (List.replicate ((Pk + pL).eval x.length) false) (by simp)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
      rw [h0.1, Polynomial.eval_mul]
      exact Nat.mul_le_mul (hPk x) (poly_eval_mono pL (scheme.hchunkLen_le x))
    htotal := by
      classical
      intro x
      let slot (j : ℕ) : List Bool :=
        let xj := scheme.getChunk x j
        if h : ∃ w : List Bool, w.length = pL.eval xj.length ∧ V (xj, w) = true then
          padBits h.choose (pL.eval (scheme.chunkLen x))
        else List.replicate (pL.eval (scheme.chunkLen x)) false
      have hslot_len (j : ℕ) : (slot j).length = pL.eval (scheme.chunkLen x) := by
        dsimp only [slot]
        split_ifs <;> simp [length_padBits]
      let y := ((List.range (scheme.numChunks x)).map slot).flatten
      refine ⟨y, fun z hz => ?_⟩
      have hylen : y.length = scheme.numChunks x * pL.eval (scheme.chunkLen x) := by
        simp only [y, List.length_flatten, List.map_map, Function.comp_def, hslot_len,
          List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
      dsimp only
      simp only [hylen, decide_true, Bool.true_and]
      set j := (z.take (Pk.eval x.length)).count true
      split_ifs with hjk hVw
      · set xj := scheme.getChunk x j
        set wj := (z.drop (Pk.eval x.length)).take (pL.eval xj.length)
        have hle_w : pL.eval xj.length ≤ pL.eval (scheme.chunkLen x) :=
          poly_eval_mono pL (scheme.hchunk_le x j)
        have hle_m : pL.eval xj.length ≤ pL.eval x.length :=
          poly_eval_mono pL ((scheme.hchunk_le x j).trans (scheme.hchunkLen_le x))
        have hwj_len : wj.length = pL.eval xj.length := by
          simp only [wj, List.length_take, List.length_drop, hz, Polynomial.eval_add]
          omega
        have hex : ∃ w : List Bool, w.length = pL.eval xj.length ∧ V (xj, w) = true :=
          ⟨wj, hwj_len, hVw⟩
        have hchunk_y : (y.drop (j * pL.eval (scheme.chunkLen x))).take
            (pL.eval (scheme.chunkLen x)) = slot j := by
          have h1 := chunkAt_flatten (xs := (List.range (scheme.numChunks x)).map slot)
            (n := pL.eval (scheme.chunkLen x)) (j := j)
            (fun u hu => by
              obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
              exact hslot_len i)
            (by simp [hjk])
          rw [chunkAt_eq, List.getD_eq_getElem _ _ (by simp [hjk]), List.getElem_map,
            List.getElem_range] at h1
          exact h1
        have hyj_eq : (y.drop (j * pL.eval (scheme.chunkLen x))).take (pL.eval xj.length) =
            hex.choose := by
          have : (y.drop (j * pL.eval (scheme.chunkLen x))).take (pL.eval xj.length) =
              ((y.drop (j * pL.eval (scheme.chunkLen x))).take
                (pL.eval (scheme.chunkLen x))).take (pL.eval xj.length) := by
            rw [List.take_take, Nat.min_eq_left hle_w]
          rw [this, hchunk_y]
          dsimp only [slot, xj]
          split_ifs with h'
          · exact take_padBits_of_le hex.choose_spec.1 hle_w
          · exact absurd hex h'
        rw [hyj_eq]
        exact hex.choose_spec.2
      · rfl
      · rfl }

theorem adaptSearchProblem_pZ (i : ℕ) (scheme : ChunkScheme) (pL : Polynomial ℕ)
    (V : List Bool × List Bool → Bool) (hV) :
    (adaptSearchProblem i scheme pL V hV).pZ =
      scheme.hnumChunks.polyBounded.exists_polynomial.choose + pL := by rfl

/-- Upper bound (`student-teacher.tex:25`): `adaptSearchProblem` is solvable in `r(m) + 1`
adaptive rounds with `1` query per round whenever `scheme.numChunks x ≤ r x.length`. -/
theorem adaptSearchProblem_mem_ST (i : ℕ) (scheme : ChunkScheme) (pL : Polynomial ℕ)
    (V : List Bool × List Bool → Bool)
    (hV : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i) V
      (encPair encBits encBits) encBool)
    (r : ℕ → ℕ) (hr : ∀ x, scheme.numChunks x ≤ r x.length) :
    adaptSearchProblem i scheme pL V hV ∈
      StudentTeacherClass i (fun m => r m + 1) (fun _ => 1) := by
  let Pk : Polynomial ℕ := scheme.hnumChunks.polyBounded.exists_polynomial.choose
  let buildSlot : (List Bool × ℕ × List (List (List Bool))) → ℕ → List Bool := fun inp j =>
    let x := inp.1
    let hist := inp.2.2
    let xj := scheme.getChunk x j
    let wLen := pL.eval (scheme.chunkLen x)
    let xjW := pL.eval xj.length
    let s := findFirstNat hist.length (fun idx =>
      let z := (hist.getD idx []).getD 0 []
      let jz := (z.take (Pk.eval x.length)).count true
      let wz := (z.drop (Pk.eval x.length)).take xjW
      decide (jz = j) && decide (wz.length = xjW) && V (xj, wz))
    if s < hist.length then
      let z := (hist.getD s []).getD 0 []
      padBits ((z.drop (Pk.eval x.length)).take xjW) wLen
    else List.replicate wLen false
  let f : List Bool × ℕ × List (List (List Bool)) → List (List Bool) := fun inp =>
    [((List.range (scheme.numChunks inp.1)).map (buildSlot inp)).flatten]
  have hf : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i) f
      studentInputEnc (encList encBits) := by
    let encPairJ := encPair studentInputEnc encUnary
    have hinp := ComputableInPolyTime.fst studentInputEnc encUnary
    have hj := ComputableInPolyTime.snd studentInputEnc encUnary
    have hx := hinp.fst'
    have hhist := hinp.snd'.snd'
    have hxj := scheme.hgetChunk.comp (hx.prod hj)
    have hwLen := (ComputableInPolyTime.unary_eval pL).comp (scheme.hchunkLen.comp hx)
    have hxjW := (ComputableInPolyTime.unary_eval pL).comp
      (ComputableInPolyTime.length_bits.comp hxj)
    have hPkx := (ComputableInPolyTime.unary_eval Pk).comp
      (ComputableInPolyTime.length_bits.comp hx)
    have hpred : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
        (fun q : ((List Bool × ℕ × List (List (List Bool))) × ℕ) × ℕ =>
          let x := q.1.1.1
          let hist := q.1.1.2.2
          let j := q.1.2
          let xj := scheme.getChunk x j
          let xjW := pL.eval xj.length
          let z := (hist.getD q.2 []).getD 0 []
          let jz := (z.take (Pk.eval x.length)).count true
          let wz := (z.drop (Pk.eval x.length)).take xjW
          decide (jz = j) && decide (wz.length = xjW) && V (xj, wz))
        (encPair encPairJ encUnary) encBool := by
      have hq1 := ComputableInPolyTime.fst encPairJ encUnary
      have hidx := ComputableInPolyTime.snd encPairJ encUnary
      have hrow := ComputableInPolyTime.listGetDWithInput (hhist.comp hq1) hidx []
      have hz := ComputableInPolyTime.listGetDWithInput hrow (.const 0) []
      have htake := ComputableInPolyTime.bitsTakeWithInput hz (hPkx.comp hq1)
      have hjz := ComputableInPolyTime.countWithInput
        ((bits_encList_polyTime encBool).1.comp htake) (.const true)
      have hwz := ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput hz (hPkx.comp hq1)) (hxjW.comp hq1)
      have hc1 := ComputableInPolyTime.decide_eq' hjz (hj.comp hq1)
      have hc2 := ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.length_bits.comp hwz) (hxjW.comp hq1)
      have hc12 :=
        (ComputableInPolyTime.bool_and.comp (hc1.prod hc2)).computableInPolyTimeWithOracle
          (canonicalSigmaPOracle i)
      have hVc := hV.preprocess ((hxj.comp hq1).prod hwz)
      exact (hc12.prod hVc).map ComputableInPolyTime.bool_and
    have hs : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
        (fun q : (List Bool × ℕ × List (List (List Bool))) × ℕ =>
          findFirstNat q.1.2.2.length (fun idx =>
            let x := q.1.1
            let hist := q.1.2.2
            let j := q.2
            let xj := scheme.getChunk x j
            let xjW := pL.eval xj.length
            let z := (hist.getD idx []).getD 0 []
            let jz := (z.take (Pk.eval x.length)).count true
            let wz := (z.drop (Pk.eval x.length)).take xjW
            decide (jz = j) && decide (wz.length = xjW) && V (xj, wz)))
        encPairJ encUnary :=
      oracle_findFirstRange
        (pred := fun q idx =>
          let x := q.1.1
          let hist := q.1.2.2
          let j := q.2
          let xj := scheme.getChunk x j
          let xjW := pL.eval xj.length
          let z := (hist.getD idx []).getD 0 []
          let jz := (z.take (Pk.eval x.length)).count true
          let wz := (z.drop (Pk.eval x.length)).take xjW
          decide (jz = j) && decide (wz.length = xjW) && V (xj, wz))
        ((ComputableInPolyTime.length_list (encList encBits)).comp hhist) hpred
    have hpost : ComputableInPolyTime
        (fun r : ((List Bool × ℕ × List (List (List Bool))) × ℕ) × ℕ =>
          let inp := r.1.1
          let j := r.1.2
          let s := r.2
          let x := inp.1
          let hist := inp.2.2
          let xj := scheme.getChunk x j
          let wLen := pL.eval (scheme.chunkLen x)
          let xjW := pL.eval xj.length
          if s < hist.length then
            let z := (hist.getD s []).getD 0 []
            padBits ((z.drop (Pk.eval x.length)).take xjW) wLen
          else List.replicate wLen false)
        (encPair encPairJ encUnary) encBits := by
      have hr1 := ComputableInPolyTime.fst encPairJ encUnary
      have hs' := ComputableInPolyTime.snd encPairJ encUnary
      have hlt := ComputableInPolyTime.unary_lt.comp
        (hs'.prod (((ComputableInPolyTime.length_list (encList encBits)).comp hhist).comp hr1))
      have hrow := ComputableInPolyTime.listGetDWithInput (hhist.comp hr1) hs' []
      have hz := ComputableInPolyTime.listGetDWithInput hrow (.const 0) []
      have hwz := ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput hz (hPkx.comp hr1)) (hxjW.comp hr1)
      have hyes := computableInPolyTime_padBits hwz (hwLen.comp hr1)
      have hno : ComputableInPolyTime
          (fun r : ((List Bool × ℕ × List (List (List Bool))) × ℕ) × ℕ =>
            List.replicate (pL.eval (scheme.chunkLen r.1.1.1)) false)
          (encPair encPairJ encUnary) encBits :=
        (bits_encList_polyTime encBool).2.comp
          (ComputableInPolyTime.replicate (hwLen.comp hr1) (.const false))
      have hite := ComputableInPolyTime.ite' hlt hyes hno
      convert hite using 1
      funext r
      by_cases h : r.2 < r.1.1.2.2.length <;> simp [h]
    have hboundPoly : PolyBounded (fun inp => (studentInputEnc inp).length)
        (fun inp => pL.eval (scheme.chunkLen inp.1)) :=
      ((ComputableInPolyTime.unary_eval pL).comp
        (scheme.hchunkLen.comp (ComputableInPolyTime.fst _ _))).polyBounded
    have hmap := oracle_mapRange
      (count := fun inp : List Bool × ℕ × List (List (List Bool)) => scheme.numChunks inp.1)
      (inner := fun inp j =>
        findFirstNat inp.2.2.length (fun idx =>
          let x := inp.1
          let hist := inp.2.2
          let xj := scheme.getChunk x j
          let xjW := pL.eval xj.length
          let z := (hist.getD idx []).getD 0 []
          let jz := (z.take (Pk.eval x.length)).count true
          let wz := (z.drop (Pk.eval x.length)).take xjW
          decide (jz = j) && decide (wz.length = xjW) && V (xj, wz)))
      (post := fun inp j s =>
        let x := inp.1
        let hist := inp.2.2
        let xj := scheme.getChunk x j
        let wLen := pL.eval (scheme.chunkLen x)
        let xjW := pL.eval xj.length
        if s < hist.length then
          let z := (hist.getD s []).getD 0 []
          padBits ((z.drop (Pk.eval x.length)).take xjW) wLen
        else List.replicate wLen false)
      (scheme.hnumChunks.comp (ComputableInPolyTime.fst _ _)) hs hpost hboundPoly
      (fun inp j s => by
        simp only [encBits_apply]
        split_ifs <;> simp [length_padBits])
    have hflat := hmap.map computableInPolyTime_flattenBits
    exact hflat.map ((ComputableInPolyTime.cons encBits).comp (.prod .id' (.const [])))
  rw [mem_StudentTeacherClass_iff]
  refine ⟨f, hf, fun x zs hzs => ?_⟩
  by_contra hno
  push Not at hno
  let k := scheme.numChunks x
  let wLen := pL.eval (scheme.chunkLen x)
  have hslot_len : ∀ t hist j, (buildSlot (x, t, hist) j).length = wLen := by
    intro t hist j; dsimp only [buildSlot]; split_ifs <;> simp [length_padBits, wLen]
  have hround : ∀ t : Fin (k + 1),
      let z := (zs t.1).getD 0 []
      let j := (z.take (Pk.eval x.length)).count true
      j < k ∧
        V (scheme.getChunk x j, (z.drop (Pk.eval x.length)).take
          (pL.eval (scheme.getChunk x j).length)) = true ∧
        V (scheme.getChunk x j,
          (((f (x, t.1, (List.range t.1).map zs)).getD 0 []).drop (j * wLen)).take
            (pL.eval (scheme.getChunk x j).length)) = false := by
    intro t
    have ht_lt : t.1 < r x.length + 1 := Nat.lt_succ_of_le ((Nat.le_of_lt_succ t.2).trans (hr x))
    have hfalse := hno t.1 ht_lt 0 (by omega)
    have hy_len : ((f (x, t.1, (List.range t.1).map zs)).getD 0 []).length = k * wLen := by
      simp only [f, List.getD_cons_zero, List.length_flatten, List.map_map, Function.comp_def,
        hslot_len, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul, k]
    dsimp only [adaptSearchProblem] at hfalse
    rw [hy_len] at hfalse
    simp only [k, wLen, decide_true, Bool.true_and] at hfalse
    dsimp only
    split_ifs at hfalse with h1 h2
    · refine ⟨h1, h2, ?_⟩
      cases h : V _
      · rfl
      · rw [h] at hfalse; exact absurd rfl hfalse
    · exact absurd rfl hfalse
    · exact absurd rfl hfalse
  let idxFn : Fin (k + 1) → Fin k := fun t =>
    ⟨(((zs t.1).getD 0 []).take (Pk.eval x.length)).count true, (hround t).1⟩
  have hlt_ne : ∀ (t₁ t₂ : Fin (k + 1)), t₁.1 < t₂.1 → idxFn t₁ ≠ idxFn t₂ := by
    intro t₁ t₂ hlt heq
    have h1 := hround t₁
    have h2 := hround t₂
    have hj_eq : (idxFn t₁).1 = (idxFn t₂).1 := congrArg Fin.val heq
    set j := (idxFn t₂).1
    have hj_lt : j < k := (idxFn t₂).2
    let hist₂ := (List.range t₂.1).map zs
    have ht₁_lt_hist : t₁.1 < hist₂.length := by simp [hist₂, hlt]
    have hhist_get : (hist₂.getD t₁.1 []).getD 0 [] = (zs t₁.1).getD 0 [] := by
      rw [List.getD_eq_getElem _ _ ht₁_lt_hist]
      simp [hist₂]
    have ht₁_ok : t₁.1 < r x.length + 1 :=
      Nat.lt_succ_of_le ((Nat.le_of_lt_succ t₁.2).trans (hr x))
    have hz₁_len : ((zs t₁.1).getD 0 []).length = (Pk + pL).eval x.length := by
      have hlen1 : (zs t₁.1).length = 1 := (hzs t₁.1 ht₁_ok).1
      have hmem : (zs t₁.1).getD 0 [] ∈ zs t₁.1 := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      exact (hzs t₁.1 ht₁_ok).2 _ hmem
    have hw₁_len : (((zs t₁.1).getD 0 []).drop (Pk.eval x.length) |>.take
        (pL.eval (scheme.getChunk x j).length)).length =
        pL.eval (scheme.getChunk x j).length := by
      have hle_m : pL.eval (scheme.getChunk x j).length ≤ pL.eval x.length :=
        poly_eval_mono pL ((scheme.hchunk_le x j).trans (scheme.hchunkLen_le x))
      simp only [List.length_take, List.length_drop, hz₁_len, Polynomial.eval_add]
      omega
    have hex_s : ∃ idx < hist₂.length,
        (let z := (hist₂.getD idx []).getD 0 []
         let jz := (z.take (Pk.eval x.length)).count true
         let wz := (z.drop (Pk.eval x.length)).take (pL.eval (scheme.getChunk x j).length)
         decide (jz = j) && decide (wz.length = pL.eval (scheme.getChunk x j).length) &&
           V (scheme.getChunk x j, wz)) = true := by
      refine ⟨t₁.1, ht₁_lt_hist, ?_⟩
      simp only [hhist_get, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hj_eq, hw₁_len⟩, hj_eq ▸ h1.2.1⟩
    set s := findFirstNat hist₂.length (fun idx =>
      let z := (hist₂.getD idx []).getD 0 []
      let jz := (z.take (Pk.eval x.length)).count true
      let wz := (z.drop (Pk.eval x.length)).take (pL.eval (scheme.getChunk x j).length)
      decide (jz = j) && decide (wz.length = pL.eval (scheme.getChunk x j).length) &&
        V (scheme.getChunk x j, wz))
    have hs_lt : s < hist₂.length := findFirstNat_lt_iff.mpr hex_s
    have hs_spec := findFirstNat_spec hs_lt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs_spec
    have hchunk_y : (((f (x, t₂.1, hist₂)).getD 0 []).drop (j * wLen)).take wLen =
        buildSlot (x, t₂.1, hist₂) j := by
      have h1' := chunkAt_flatten (xs := (List.range k).map (buildSlot (x, t₂.1, hist₂)))
        (n := wLen) (j := j)
        (fun u hu => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
          exact hslot_len _ _ i)
        (by simp [hj_lt])
      rw [chunkAt_eq, List.getD_eq_getElem _ _ (by simp [hj_lt]), List.getElem_map,
        List.getElem_range] at h1'
      exact h1'
    have hle_w : pL.eval (scheme.getChunk x j).length ≤ wLen :=
      poly_eval_mono pL (scheme.hchunk_le x j)
    have hyj_eq : (((f (x, t₂.1, hist₂)).getD 0 []).drop (j * wLen)).take
        (pL.eval (scheme.getChunk x j).length) =
        (((hist₂.getD s []).getD 0 []).drop (Pk.eval x.length)).take
          (pL.eval (scheme.getChunk x j).length) := by
      have : (((f (x, t₂.1, hist₂)).getD 0 []).drop (j * wLen)).take
          (pL.eval (scheme.getChunk x j).length) =
          ((((f (x, t₂.1, hist₂)).getD 0 []).drop (j * wLen)).take wLen).take
            (pL.eval (scheme.getChunk x j).length) := by
        rw [List.take_take, Nat.min_eq_left hle_w]
      rw [this, hchunk_y]
      dsimp only [buildSlot]
      change List.take _ (if s < hist₂.length then _ else _) = _
      simp only [hs_lt, ↓reduceIte]
      exact take_padBits_of_le hs_spec.1.2 hle_w
    have hfalse2 := h2.2.2
    rw [hyj_eq, hs_spec.2] at hfalse2
    cases hfalse2
  have hinj : Function.Injective idxFn := by
    intro t₁ t₂ heq
    rcases lt_trichotomy t₁.1 t₂.1 with hlt | hval | hgt
    · exact absurd heq (hlt_ne t₁ t₂ hlt)
    · exact Fin.ext hval
    · exact absurd heq.symm (hlt_ne t₂ t₁ hgt)
  have hcard := Fintype.card_le_of_injective idxFn hinj
  simp only [Fintype.card_fin] at hcard
  omega

/-- General parametrized adaptivity collapse (`student-teacher.tex:27-65`):
if `adaptSearchProblem` for `scheme` is solved in `r₁` rounds with `q₁` queries per round, and
there is a polynomially bounded `p(n)` with a poly-time packer `pack n xs` realizing `p(n)`
chunks of length `n` where `r₁(|pack n xs|) ≤ p(n)` for all `n ≥ N₀`, then the `Σ^p_{i+1}`
language verified by `(pL, V)` lies in `Δ^p_{i+1}/poly`. -/
theorem adaptivity_separation_of_scheme {i : ℕ} (scheme : ChunkScheme) (pL : Polynomial ℕ)
    (V : List Bool × List Bool → Bool)
    (hV : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i) V
      (encPair encBits encBits) encBool)
    {r₁ q₁ : ℕ → ℕ}
    (hr₁ : ComputableInPolyTime r₁ encUnary encUnary)
    (hq₁ : ComputableInPolyTime q₁ encUnary encUnary)
    (hST : adaptSearchProblem i scheme pL V hV ∈ StudentTeacherClass i r₁ q₁)
    (N₀ : ℕ) (p : ℕ → ℕ) (hp_poly : PolynomiallyBounded p)
    (pack : ℕ → List (List Bool) → List Bool)
    (hpack : ComputableInPolyTime (fun q : ℕ × List (List Bool) => pack q.1 q.2)
      (encPair encUnary (encList encBits)) encBits)
    (hpack_spec : ∀ n ≥ N₀, 2 ≤ p n ∧ ∀ xs : List (List Bool),
      xs.length = p n → (∀ u ∈ xs, u.length = n) →
      let X := pack n xs
      scheme.numChunks X = p n ∧ scheme.chunkLen X = n ∧
        (∀ j < p n, scheme.getChunk X j = xs.getD j []) ∧ r₁ X.length ≤ p n) :
    {x : List Bool | ∃ y : List Bool, y.length = pL.eval x.length ∧ V (x, y) = true} ∈
      DeltaPPoly (i + 1) := by
  classical
  let L : Set (List Bool) :=
    {x : List Bool | ∃ y : List Bool, y.length = pL.eval x.length ∧ V (x, y) = true}
  obtain ⟨f, hf, hwin⟩ := mem_StudentTeacherClass_iff.mp hST
  let Pk : Polynomial ℕ := scheme.hnumChunks.polyBounded.exists_polynomial.choose
  let hPk : ∀ x, scheme.numChunks x ≤ Pk.eval x.length :=
    scheme.hnumChunks.polyBounded.exists_polynomial.choose_spec
  let ceLen (m : ℕ) : ℕ := Pk.eval m + pL.eval m
  let wit (u : List Bool) : List Bool :=
    if h : u ∈ L then h.choose else List.replicate (pL.eval u.length) false
  have hwit_len (u : List Bool) : (wit u).length = pL.eval u.length := by
    dsimp only [wit]; split_ifs with h
    · exact h.choose_spec.1
    · simp
  have hwit_ok {u : List Bool} (hu : u ∈ L) : V (u, wit u) = true := by
    simp only [wit, hu, ↓reduceDIte]; exact hu.choose_spec.2
  -- Canonical full Teacher reply on `X`.
  let fullIdx (X : List Bool) (ys : List (List Bool)) : ℕ :=
    let k := scheme.numChunks X
    let q := q₁ X.length
    let wLen := pL.eval (scheme.chunkLen X)
    findFirstNat k (fun l =>
      let xl := scheme.getChunk X l
      (List.range q).all (fun j =>
        let yj := ys.getD j []
        let yjl := (yj.drop (l * wLen)).take (pL.eval xl.length)
        !(decide (yj.length = k * wLen) && V (xl, yjl))))
  let fullReply (X : List Bool) (ys : List (List Bool)) : List (List Bool) :=
    let m := X.length
    let l := fullIdx X ys
    let z := if l < scheme.numChunks X then
        encodeIndexCE (Pk.eval m) (pL.eval m) l (wit (scheme.getChunk X l))
      else List.replicate (ceLen m) false
    List.replicate (q₁ m) z
  -- Simulated Teacher reply using only pre-stored witnesses of `S` (skipping `pos`).
  let simIdx (X : List Bool) (pos : ℕ) (ys : List (List Bool)) : ℕ :=
    let k := scheme.numChunks X
    let q := q₁ X.length
    let wLen := pL.eval (scheme.chunkLen X)
    findFirstNat k (fun l =>
      decide (l ≠ pos) &&
        (List.range q).all (fun j =>
          let yj := ys.getD j []
          let xl := scheme.getChunk X l
          let yjl := (yj.drop (l * wLen)).take (pL.eval xl.length)
          !(decide (yj.length = k * wLen) && V (xl, yjl))))
  let simReply (X : List Bool) (S : List (List Bool × List Bool)) (pos : ℕ)
      (ys : List (List Bool)) : List (List Bool) :=
    let m := X.length
    let l := simIdx X pos ys
    let z := if l < scheme.numChunks X then
        encodeIndexCE (Pk.eval m) (pL.eval m) l (lookupWitness S pos l)
      else List.replicate (ceLen m) false
    List.replicate (q₁ m) z
  let simFoundOn (S : List (List Bool × List Bool)) (x : List Bool) : Bool :=
    let n := x.length
    let pos := insertPos S x
    let X := pack n (insertKey S x)
    let k := scheme.numChunks X
    let m := X.length
    let q := q₁ m
    let wLen := pL.eval (scheme.chunkLen X)
    let rounds := r₁ m
    if decide (pos < k) && decide (k = S.length + 1) && decide (scheme.chunkLen X = n) then
      let finalSt := iterFun rounds
        (fun st : Bool × List (List (List Bool)) =>
          let ys := f (X, st.2.length, st.2)
          let foundNow := (List.range q).any (fun j =>
            let yj := ys.getD j []
            let w := (yj.drop (pos * wLen)).take (pL.eval n)
            decide (yj.length = k * wLen) && V (x, w))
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
    have hq := hq₁.comp hm
    have hrounds : ComputableInPolyTime
        (fun q : List (List Bool × List Bool) × List Bool =>
          r₁ (pack q.2.length (insertKey q.1 q.2)).length) encSX encUnary :=
      hr₁.comp hm
    have hcl := scheme.hchunkLen.comp hX
    have hwLen := (ComputableInPolyTime.unary_eval pL).comp hcl
    have hpn := (ComputableInPolyTime.unary_eval pL).comp hn
    have hPkm := (ComputableInPolyTime.unary_eval Pk).comp hm
    have hpLm := (ComputableInPolyTime.unary_eval pL).comp hm
    let encSt := encPair encBool (encList (encList encBits))
    have hstepInner : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
        (fun p : (List (List Bool × List Bool) × List Bool) × (Bool × List (List (List Bool))) =>
          let S := p.1.1
          let x := p.1.2
          let pos := insertPos S x
          let X := pack x.length (insertKey S x)
          let k := scheme.numChunks X
          let wLen := pL.eval (scheme.chunkLen X)
          let ys := f (X, p.2.2.length, p.2.2)
          let foundNow := (List.range (q₁ X.length)).any (fun j =>
            let yj := ys.getD j []
            let w := (yj.drop (pos * wLen)).take (pL.eval x.length)
            decide (yj.length = k * wLen) && V (x, w))
          (foundNow, simIdx X pos ys))
        (encPair encSX encSt) (encPair encBool encUnary) := by
      let encP := encPair encSX encSt
      have hp1 := ComputableInPolyTime.fst encSX encSt
      have hp2 := ComputableInPolyTime.snd encSX encSt
      have hhist := hp2.snd'
      have hX_p := hX.comp hp1
      have hys : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
          (fun p : (List (List Bool × List Bool) × List Bool) ×
              (Bool × List (List (List Bool))) =>
            f (pack p.1.2.length (insertKey p.1.1 p.1.2), p.2.2.length, p.2.2))
          encP (encList encBits) :=
        hf.preprocess (hX_p.prod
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
            (List.range (q₁ X.length)).any (fun j =>
              let yj := py.2.getD j []
              let w := (yj.drop (pos * wLen)).take (pL.eval x.length)
              decide (yj.length = k * wLen) && V (x, w)))
          encPY encBool := by
        refine oracle_anyRange (pred := fun py j =>
            let S := py.1.1.1
            let x := py.1.1.2
            let pos := insertPos S x
            let X := pack x.length (insertKey S x)
            let k := scheme.numChunks X
            let wLen := pL.eval (scheme.chunkLen X)
            let yj := py.2.getD j []
            let w := (yj.drop (pos * wLen)).take (pL.eval x.length)
            decide (yj.length = k * wLen) && V (x, w))
          (hq.comp (hp1.comp hpy1)) ?_
        have ha := ComputableInPolyTime.fst encPY encUnary
        have hj := ComputableInPolyTime.snd encPY encUnary
        have hyj := ComputableInPolyTime.listGetDWithInput (hpy_ys.comp ha) hj []
        have hpos_a := hpos.comp (hp1.comp (hpy1.comp ha))
        have hpn_a := hpn.comp (hp1.comp (hpy1.comp ha))
        have hx_a := hx.comp (hp1.comp (hpy1.comp ha))
        have hk_a := hk.comp (hp1.comp (hpy1.comp ha))
        have hwLen_a := hwLen.comp (hp1.comp (hpy1.comp ha))
        have hw := ComputableInPolyTime.bitsTakeWithInput
          (ComputableInPolyTime.bitsDropWithInput hyj
            (ComputableInPolyTime.unary_mul.comp (hpos_a.prod hwLen_a))) hpn_a
        have hlenEq := (ComputableInPolyTime.decide_eq'
          (ComputableInPolyTime.length_bits.comp hyj)
          (ComputableInPolyTime.unary_mul.comp (hk_a.prod hwLen_a))).computableInPolyTimeWithOracle
            (canonicalSigmaPOracle i)
        have hVw := hV.preprocess (hx_a.prod hw)
        exact (hlenEq.prod hVw).map ComputableInPolyTime.bool_and
      have hidx : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
          (fun py : ((List (List Bool × List Bool) × List Bool) ×
              (Bool × List (List (List Bool)))) × List (List Bool) =>
            simIdx (pack py.1.1.2.length (insertKey py.1.1.1 py.1.1.2))
              (insertPos py.1.1.1 py.1.1.2) py.2)
          encPY encUnary := by
        refine oracle_findFirstRange (pred := fun py l =>
            let S := py.1.1.1
            let x := py.1.1.2
            let pos := insertPos S x
            let X := pack x.length (insertKey S x)
            let k := scheme.numChunks X
            let wLen := pL.eval (scheme.chunkLen X)
            decide (l ≠ pos) &&
              (List.range (q₁ X.length)).all (fun j =>
                let yj := py.2.getD j []
                let xl := scheme.getChunk X l
                let yjl := (yj.drop (l * wLen)).take (pL.eval xl.length)
                !(decide (yj.length = k * wLen) && V (xl, yjl))))
          (hk.comp (hp1.comp hpy1)) ?_
        let encPYL := encPair encPY encUnary
        have hb := ComputableInPolyTime.fst encPY encUnary
        have hl := ComputableInPolyTime.snd encPY encUnary
        have hne := (ComputableInPolyTime.decide_ne hl
          (hpos.comp (hp1.comp (hpy1.comp hb)))).computableInPolyTimeWithOracle
            (canonicalSigmaPOracle i)
        have hall : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
            (fun pyl : (((List (List Bool × List Bool) × List Bool) ×
                (Bool × List (List (List Bool)))) × List (List Bool)) × ℕ =>
              let X := pack pyl.1.1.1.2.length (insertKey pyl.1.1.1.1 pyl.1.1.1.2)
              let k := scheme.numChunks X
              let wLen := pL.eval (scheme.chunkLen X)
              (List.range (q₁ X.length)).all (fun j =>
                let yj := pyl.1.2.getD j []
                let xl := scheme.getChunk X pyl.2
                let yjl := (yj.drop (pyl.2 * wLen)).take (pL.eval xl.length)
                !(decide (yj.length = k * wLen) && V (xl, yjl))))
            encPYL encBool := by
          refine oracle_allRange (pred := fun pyl j =>
              let X := pack pyl.1.1.1.2.length (insertKey pyl.1.1.1.1 pyl.1.1.1.2)
              let k := scheme.numChunks X
              let wLen := pL.eval (scheme.chunkLen X)
              let yj := pyl.1.2.getD j []
              let xl := scheme.getChunk X pyl.2
              let yjl := (yj.drop (pyl.2 * wLen)).take (pL.eval xl.length)
              !(decide (yj.length = k * wLen) && V (xl, yjl)))
            (hq.comp (hp1.comp (hpy1.comp hb))) ?_
          have hc := ComputableInPolyTime.fst encPYL encUnary
          have hj := ComputableInPolyTime.snd encPYL encUnary
          have hXc := hX.comp (hp1.comp (hpy1.comp (hb.comp hc)))
          have hlc := hl.comp hc
          have hxl := scheme.hgetChunk.comp (hXc.prod hlc)
          have hxlW := (ComputableInPolyTime.unary_eval pL).comp
            (ComputableInPolyTime.length_bits.comp hxl)
          have hkc := hk.comp (hp1.comp (hpy1.comp (hb.comp hc)))
          have hwLenc := hwLen.comp (hp1.comp (hpy1.comp (hb.comp hc)))
          have hyj := ComputableInPolyTime.listGetDWithInput (hpy_ys.comp (hb.comp hc)) hj []
          have hyjl := ComputableInPolyTime.bitsTakeWithInput
            (ComputableInPolyTime.bitsDropWithInput hyj
              (ComputableInPolyTime.unary_mul.comp (hlc.prod hwLenc))) hxlW
          have hlenEq := (ComputableInPolyTime.decide_eq'
            (ComputableInPolyTime.length_bits.comp hyj)
            (ComputableInPolyTime.unary_mul.comp (hkc.prod hwLenc))).computableInPolyTimeWithOracle
              (canonicalSigmaPOracle i)
          have hVxl := hV.preprocess (hxl.prod hyjl)
          exact ((hlenEq.prod hVxl).map ComputableInPolyTime.bool_and).map
            ComputableInPolyTime.bool_not
        exact (hne.prod hall).map ComputableInPolyTime.bool_and
      exact oracle_bind_with
        (g := fun (p : (List (List Bool × List Bool) × List Bool) ×
            (Bool × List (List (List Bool)))) (ys : List (List Bool)) =>
          let S := p.1.1
          let x := p.1.2
          let pos := insertPos S x
          let X := pack x.length (insertKey S x)
          let k := scheme.numChunks X
          let wLen := pL.eval (scheme.chunkLen X)
          ((List.range (q₁ X.length)).any (fun j =>
              let yj := ys.getD j []
              let w := (yj.drop (pos * wLen)).take (pL.eval x.length)
              decide (yj.length = k * wLen) && V (x, w)),
            simIdx X pos ys))
        hys (hfound.prod hidx)
    let comb : (List (List Bool × List Bool) × List Bool) →
        (Bool × List (List (List Bool))) → (Bool × ℕ) → (Bool × List (List (List Bool))) :=
      fun q st res =>
        let S := q.1
        let x := q.2
        let pos := insertPos S x
        let X := pack x.length (insertKey S x)
        let m := X.length
        let l := res.2
        let z := if l < scheme.numChunks X then
            encodeIndexCE (Pk.eval m) (pL.eval m) l (lookupWitness S pos l)
          else List.replicate (ceLen m) false
        (st.1 || res.1, st.2 ++ [List.replicate (q₁ m) z])
    have hcomb : ComputableInPolyTime
        (fun r : ((List (List Bool × List Bool) × List Bool) ×
            (Bool × List (List (List Bool)))) × (Bool × ℕ) => comb r.1.1 r.1.2 r.2)
        (encPair (encPair encSX encSt) (encPair encBool encUnary)) encSt := by
      let encAll := encPair (encPair encSX encSt) (encPair encBool encUnary)
      have hr1 := ComputableInPolyTime.fst (encPair encSX encSt) (encPair encBool encUnary)
      have hr2 := ComputableInPolyTime.snd (encPair encSX encSt) (encPair encBool encUnary)
      have hq' := hr1.fst'
      have hst' := hr1.snd'
      have hnewF := ComputableInPolyTime.bool_or' hst'.fst' hr2.fst'
      have hl' := hr2.snd'
      have hlt := ComputableInPolyTime.unary_lt.comp (hl'.prod (hk.comp hq'))
      have hS' := hS.comp hq'
      have hpos' := hpos.comp hq'
      have hltp := ComputableInPolyTime.unary_lt.comp (hl'.prod hpos')
      have hwit1 := (ComputableInPolyTime.listGetDWithInput hS' hl' ([], [])).snd'
      have hwit2 := (ComputableInPolyTime.listGetDWithInput hS'
        (ComputableInPolyTime.unary_sub.comp (hl'.prod (.const 1))) ([], [])).snd'
      have hwitL : ComputableInPolyTime
          (fun r : ((List (List Bool × List Bool) × List Bool) ×
              (Bool × List (List (List Bool)))) × (Bool × ℕ) =>
            lookupWitness r.1.1.1 (insertPos r.1.1.1 r.1.1.2) r.2.2) encAll encBits := by
        have h := ComputableInPolyTime.ite' hltp hwit1 hwit2
        convert h using 1
        funext r; rw [lookupWitness_eq]
        by_cases c : r.2.2 < insertPos r.1.1.1 r.1.1.2 <;> simp [c]
      have hzYes := computableInPolyTime_encodeIndexCE (hPkm.comp hq') (hpLm.comp hq') hl' hwitL
      have hceLen := ComputableInPolyTime.unary_add.comp ((hPkm.comp hq').prod (hpLm.comp hq'))
      have hzNo : ComputableInPolyTime
          (fun r : ((List (List Bool × List Bool) × List Bool) ×
              (Bool × List (List (List Bool)))) × (Bool × ℕ) =>
            List.replicate (ceLen (pack r.1.1.2.length (insertKey r.1.1.1 r.1.1.2)).length) false)
          encAll encBits :=
        (bits_encList_polyTime encBool).2.comp
          (ComputableInPolyTime.replicate hceLen (.const false))
      have hz : ComputableInPolyTime
          (fun r : ((List (List Bool × List Bool) × List Bool) ×
              (Bool × List (List (List Bool)))) × (Bool × ℕ) =>
            let X := pack r.1.1.2.length (insertKey r.1.1.1 r.1.1.2)
            let m := X.length
            let l := r.2.2
            if l < scheme.numChunks X then
              encodeIndexCE (Pk.eval m) (pL.eval m) l
                (lookupWitness r.1.1.1 (insertPos r.1.1.1 r.1.1.2) l)
            else List.replicate (ceLen m) false) encAll encBits := by
        have h := ComputableInPolyTime.ite' hlt hzYes hzNo
        convert h using 1
        funext r
        by_cases c : r.2.2 < scheme.numChunks (pack r.1.1.2.length (insertKey r.1.1.1 r.1.1.2)) <;>
          simp [c]
      have hrep := ComputableInPolyTime.replicate (hq.comp hq') hz
      have hsing := (ComputableInPolyTime.cons (encList encBits)).comp (hrep.prod (.const []))
      have happ := (ComputableInPolyTime.listAppend (encList encBits)).comp (hst'.snd'.prod hsing)
      exact hnewF.prod happ
    have hgrowthPoly : PolyBounded (fun q => (encSX q).length)
        (fun q =>
          let m := (pack q.2.length (insertKey q.1 q.2)).length
          2 * (q₁ m * (2 * ceLen m + 1)) + 1) := by
      have hqP := hq.polyBounded
      have hceP := (ComputableInPolyTime.unary_add.comp (hPkm.prod hpLm)).polyBounded
      exact ((PolyBounded.const 2).mul
        (hqP.mul (((PolyBounded.const 2).mul hceP).add (.const 1)))).add (.const 1)
    have hiter := oracle_iterateWith_of_combine_bound
      (encS := encSt) (encT := encPair encBool encUnary)
      (count := fun q => r₁ (pack q.2.length (insertKey q.1 q.2)).length)
      (initial := fun _ => (false, []))
      (inner := fun q st =>
        let X := pack q.2.length (insertKey q.1 q.2)
        let k := scheme.numChunks X
        let wLen := pL.eval (scheme.chunkLen X)
        let ys := f (X, st.2.length, st.2)
        let pos := insertPos q.1 q.2
        let foundNow := (List.range (q₁ X.length)).any (fun j =>
          let yj := ys.getD j []
          let w := (yj.drop (pos * wLen)).take (pL.eval q.2.length)
          decide (yj.length = k * wLen) && V (q.2, w))
        (foundNow, simIdx X pos ys))
      (combine := comb)
      hrounds (.const (false, [])) hstepInner hcomb hgrowthPoly
      (fun q st res => by
        dsimp only [encSt, comb]
        simp only [length_encPair, encBool_apply, List.length_singleton, encList_append,
          encList_cons, encList_nil, List.length_append, List.append_nil, length_frame,
          length_encList]
        have hzLen : (if res.2 < scheme.numChunks (pack q.2.length (insertKey q.1 q.2)) then
            encodeIndexCE (Pk.eval (pack q.2.length (insertKey q.1 q.2)).length)
              (pL.eval (pack q.2.length (insertKey q.1 q.2)).length) res.2
              (lookupWitness q.1 (insertPos q.1 q.2) res.2)
          else List.replicate (ceLen (pack q.2.length (insertKey q.1 q.2)).length) false).length =
            ceLen (pack q.2.length (insertKey q.1 q.2)).length := by
          split_ifs <;> simp [length_encodeIndexCE, ceLen]
        simp only [List.map_replicate, encBits_apply, hzLen, List.sum_replicate, smul_eq_mul]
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
            let foundNow := (List.range (q₁ X.length)).any (fun j =>
              let yj := ys.getD j []
              let w := (yj.drop (pos * wLen)).take (pL.eval x.length)
              decide (yj.length = k * wLen) && V (x, w))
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
          rw [List.length_take, List.length_drop, hj.1, hwLen_eq]
          have hmul : (pos + 1) * pL.eval x.length ≤ k * pL.eval x.length :=
            Nat.mul_le_mul_right _ (by omega)
          rw [add_mul, one_mul] at hmul
          omega
    exact hinv _ htrue
  -- Step 4: Construct polynomial-size advice using `exists_good_cover`.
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
  let goodPair (n : ℕ) (S : Finset (List Bool)) (x : List Bool) : Prop :=
    let A := insert x S
    let xs := finsetSortBits A
    let X := pack n xs
    let pos := insertPos (mkPairList S) x
    ∀ t < r₁ X.length - 1,
      fullIdx X (f (X, t, runHist f (fullReply X) X t)) ≠ pos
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
    have hrX_le : r₁ X.length ≤ p n := hXsp.2.2.2
    let picked : Finset ℕ := (Finset.range (r₁ X.length - 1)).image
      (fun t => fullIdx X (f (X, t, runHist f (fullReply X) X t)))
    have hpicked_card : picked.card < p n := by
      have h1 : picked.card ≤ (Finset.range (r₁ X.length - 1)).card := Finset.card_image_le
      rw [Finset.card_range] at h1
      have hp2 : 2 ≤ p n := hsp.1
      omega
    have hex_pos : ∃ pos ∈ Finset.range (p n), pos ∉ picked := by
      by_contra hall
      push Not at hall
      have hsub : Finset.range (p n) ⊆ picked := fun a ha => hall a ha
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
      have hp1 : insertPos (mkPairList (A.erase x)) x < xs.length := by
        have := insertKey_length (mkPairList (A.erase x)) x
        rw [hkey_eq, hxs_len] at this
        have := insertPos_le_length (mkPairList (A.erase x)) x; omega
      rw [List.getD_eq_getElem _ _ hp1] at h1
      have h2 : xs[pos]'(by omega) = x := (List.getD_eq_getElem _ _ (by omega)).symm
      exact (List.Nodup.getElem_inj_iff (finsetSortBits_nodup A)).mp (h1.trans h2.symm)
    intro t ht; simp only [hins_eq] at ht ⊢; rw [hpos_eq]
    exact fun heq => hpos_not (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, heq⟩)
  let advData (n : ℕ) :
      List (List Bool × List Bool) × List (List (List Bool × List Bool)) :=
    if h : n ≥ N₀ then
      (mkPairList (hcover_large n h).choose_spec.choose, (hcover_large n h).choose.map mkPairList)
    else (mkPairList (Uset n), [])
  let advice (n : ℕ) : List Bool := stAdviceEnc (advData n)
  have hadv_poly : PolynomiallyBounded (fun n => (advice n).length) := by
    refine stAdvice_polynomiallyBounded pL N₀ p hp_poly advData fun n hn => ?_
    simp only [advData, hn, ↓reduceDIte]
    obtain ⟨hSs_len, hSs_sub, hQsub, hQcard, _⟩ := (hcover_large n hn).choose_spec.choose_spec
    refine ⟨by simpa [mkPairList, finsetSortBits_length] using hQcard, ?_,
      by simpa using hSs_len, ?_⟩
    · intro q hq
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hq
      have hu' := (hUset_mem n u).mp (hQsub (finsetSortBits_mem.mp hu))
      exact ⟨hu'.1, by rw [hwit_len, hu'.1]⟩
    · intro S' hS'
      obtain ⟨S, hS_mem, rfl⟩ := List.mem_map.mp hS'
      refine ⟨?_, fun q hq => ?_⟩
      · simp only [mkPairList, List.length_map, finsetSortBits_length, (hSs_sub S hS_mem).2]
        exact Nat.sub_le _ _
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hq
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
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem
          (List.mem_map.mpr ⟨x, finsetSortBits_mem.mpr hxQ, rfl⟩ : (x, wit x) ∈ mkPairList Qrem)
        refine List.any_eq_true.mpr ⟨idx, List.mem_range.mpr hidx_lt, ?_⟩
        rw [List.getD_eq_getElem _ _ hidx_lt, hidx_eq]; simp [hwit_len, hwit_ok hxL]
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
            let foundNow := (List.range (q₁ X.length)).any (fun j =>
              let yj := ys.getD j []
              let w := (yj.drop (pos * pL.eval (scheme.chunkLen X))).take (pL.eval n)
              decide (yj.length = scheme.numChunks X * pL.eval (scheme.chunkLen X)) && V (x, w))
            (st.1 || foundNow, st.2 ++ [simReply X Slist pos ys])
        have hsim_eq : simFoundOn Slist x = (iterFun (r₁ X.length) simStep (false, [])).1 := by
          dsimp only [simFoundOn]
          change (if decide (pos < scheme.numChunks X) &&
              decide (scheme.numChunks X = Slist.length + 1) &&
              decide (scheme.chunkLen X = n) then _ else false) = _
          rw [hguard_ok]
          rfl
        change simFoundOn Slist x = true
        rw [hsim_eq]
        by_contra hnotFound
        have hfalse : ∀ t ≤ r₁ X.length, (iterFun t simStep (false, [])).1 = false := by
          intro t ht
          by_contra htr
          have htr' : (iterFun t simStep (false, [])).1 = true :=
            Bool.eq_true_of_not_eq_false htr
          have hmono : ∀ d, (iterFun (t + d) simStep (false, [])).1 = true := by
            intro d
            induction d with
            | zero => exact htr'
            | succ d ih =>
              rw [← Nat.add_assoc, iterFun_succ]
              dsimp only [simStep]
              rw [ih]; rfl
          have hfin := hmono (r₁ X.length - t)
          rw [Nat.add_sub_cancel' ht] at hfin
          exact hnotFound hfin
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
        have hstep_sim : ∀ t ≤ r₁ X.length - 1,
            (iterFun t simStep (false, [])).2 = runHist f (fullReply X) X t := by
          intro t ht
          induction t with
          | zero => rw [iterFun_zero, runHist_zero]
          | succ t ih =>
            have ht_lt : t < r₁ X.length - 1 := by omega
            have hprev := ih (Nat.le_of_lt ht_lt)
            rw [iterFun_succ]
            dsimp only [simStep]
            rw [hprev, runHist_length, runHist_succ]
            congr 1; congr 1
            set ys := f (X, t, runHist f (fullReply X) X t)
            have hf1 := hfalse (t + 1) (by omega)
            rw [iterFun_succ] at hf1
            dsimp only [simStep] at hf1
            rw [hprev, runHist_length] at hf1
            simp only [Bool.or_eq_false_iff] at hf1
            have hno_pos : (List.range (q₁ X.length)).all (fun j =>
                let yj := ys.getD j []
                let xl := scheme.getChunk X pos
                let yjl := (yj.drop (pos * pL.eval (scheme.chunkLen X))).take (pL.eval xl.length)
                !(decide (yj.length = scheme.numChunks X * pL.eval (scheme.chunkLen X)) &&
                  V (xl, yjl))) = true := by
              rw [List.all_eq_true]
              intro j hj
              have hjn := List.any_eq_false.mp hf1.2 j hj
              rw [hgetX_pos]
              simp only [Bool.not_eq_true']
              exact Bool.eq_false_iff.mpr hjn
            let Pfull (l : ℕ) : Bool :=
              let xl := scheme.getChunk X l
              (List.range (q₁ X.length)).all (fun j =>
                let yj := ys.getD j []
                let yjl := (yj.drop (l * pL.eval (scheme.chunkLen X))).take (pL.eval xl.length)
                !(decide (yj.length = scheme.numChunks X * pL.eval (scheme.chunkLen X)) &&
                  V (xl, yjl)))
            have hfull_le : fullIdx X ys ≤ pos := by
              by_contra hgt
              push Not at hgt
              have hmin := findFirstNat_min (p := Pfull) hgt
              dsimp only [Pfull] at hmin
              rw [hno_pos] at hmin; cases hmin
            have hfull_ne : fullIdx X ys ≠ pos := by
              have hg := hgoodSx
              dsimp only [goodPair] at hg
              rw [← hxs_sort] at hg
              exact hg t ht_lt
            have hfull_lt_pos : fullIdx X ys < pos := lt_of_le_of_ne hfull_le hfull_ne
            have hfull_lt_k : fullIdx X ys < scheme.numChunks X := by rw [hXsp.1]; omega
            have hsim_eq_full : simIdx X pos ys = fullIdx X ys := by
              apply Nat.le_antisymm
              · by_contra hgt
                push Not at hgt
                have hmin := findFirstNat_min (p := fun l => decide (l ≠ pos) && Pfull l) hgt
                have hsp' : Pfull (fullIdx X ys) = true := findFirstNat_spec hfull_lt_k
                simp [ne_of_lt hfull_lt_pos, hsp'] at hmin
              · by_contra hlt
                push Not at hlt
                have hsp' := findFirstNat_spec (p := fun l => decide (l ≠ pos) && Pfull l)
                  (lt_trans hlt hfull_lt_k)
                simp only [Bool.and_eq_true] at hsp'
                have hmin := findFirstNat_min (p := Pfull) hlt
                rw [hsp'.2] at hmin; cases hmin
            dsimp only [simReply, fullReply]
            rw [hsim_eq_full]
            simp only [hfull_lt_k, ↓reduceIte]
            rw [hlookup_wit (fullIdx X ys) (by omega) hfull_ne]
        have hr_pos : 1 ≤ r₁ X.length := by
          by_contra h0
          obtain ⟨t, ht, _⟩ := hwin X (fun _ => []) (fun t ht => by omega)
          omega
        let zs : ℕ → List (List Bool) := fun t =>
          if t < r₁ X.length - 1 then
            fullReply X (f (X, t, runHist f (fullReply X) X t))
          else
            List.replicate (q₁ X.length)
              (encodeIndexCE (Pk.eval X.length) (pL.eval X.length) pos (wit x))
        have hzs_ok : ∀ t < r₁ X.length, (zs t).length = q₁ X.length ∧
            ∀ z ∈ zs t, z.length = (Pk + pL).eval X.length := by
          intro t ht
          dsimp only [zs]
          split_ifs
          · refine ⟨by simp [fullReply], fun z hz => ?_⟩
            simp only [fullReply, List.mem_replicate] at hz
            rw [hz.2]
            split_ifs <;> simp [length_encodeIndexCE, ceLen, Polynomial.eval_add]
          · refine ⟨by simp, fun z hz => ?_⟩
            simp only [List.mem_replicate] at hz
            rw [hz.2, length_encodeIndexCE, Polynomial.eval_add]
        have hhist_zs : ∀ t < r₁ X.length,
            (List.range t).map zs = runHist f (fullReply X) X t := by
          intro t ht
          rw [runHist_eq_map]
          refine List.map_congr_left fun s hs => ?_
          have hs_lt : s < r₁ X.length - 1 := by
            have := List.mem_range.mp hs; omega
          simp [zs, hs_lt]
        obtain ⟨t, ht, j, hj, hφ⟩ := hwin X zs hzs_ok
        rw [hhist_zs t ht] at hφ
        set ys := f (X, t, runHist f (fullReply X) X t)
        set yj := ys.getD j []
        have hft1 := hfalse (t + 1) (by omega)
        rw [iterFun_succ] at hft1
        dsimp only [simStep] at hft1
        rw [hstep_sim t (by omega), runHist_length] at hft1
        simp only [Bool.or_eq_false_iff] at hft1
        have hno_pos_t : (List.range (q₁ X.length)).all (fun j' =>
            let yj' := ys.getD j' []
            let xl := scheme.getChunk X pos
            let yjl := (yj'.drop (pos * pL.eval (scheme.chunkLen X))).take (pL.eval xl.length)
            !(decide (yj'.length = scheme.numChunks X * pL.eval (scheme.chunkLen X)) &&
              V (xl, yjl))) = true := by
          rw [List.all_eq_true]
          intro j' hj'
          have hjn := List.any_eq_false.mp hft1.2 j' hj'
          rw [hgetX_pos]
          simp only [Bool.not_eq_true']
          exact Bool.eq_false_iff.mpr hjn
        by_cases ht_last : t < r₁ X.length - 1
        · set l := fullIdx X ys
          have hl_le : l ≤ pos := by
            by_contra hgt; push Not at hgt
            have hmin := findFirstNat_min hgt
            rw [hno_pos_t] at hmin; cases hmin
          have hl_lt_p : l < p n := lt_of_le_of_lt hl_le hpos_lt
          have hl_lt_k : l < scheme.numChunks X := by rw [hXsp.1]; exact hl_lt_p
          have hfail_j := List.all_eq_true.mp (findFirstNat_spec hl_lt_k) j (List.mem_range.mpr hj)
          have hzt_j : (zs t).getD j [] =
              encodeIndexCE (Pk.eval X.length) (pL.eval X.length) l
                (wit (scheme.getChunk X l)) := by
            simp only [zs, ht_last, ↓reduceIte, fullReply]
            change (List.replicate (q₁ X.length) (if l < scheme.numChunks X then _ else _)).getD j
              [] = _
            simp only [hl_lt_k, ↓reduceIte]
            rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_replicate]
          dsimp only [adaptSearchProblem] at hφ
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hφ
          rw [hzt_j] at hφ
          have hidx_dec : ((encodeIndexCE (Pk.eval X.length) (pL.eval X.length) l
              (wit (scheme.getChunk X l))).take (Pk.eval X.length)).count true = l :=
            decode_encodeIndexCE_idx _ (Nat.le_of_lt (lt_of_lt_of_le hl_lt_k (hPk X)))
          have hwit_dec : ((encodeIndexCE (Pk.eval X.length) (pL.eval X.length) l
              (wit (scheme.getChunk X l))).drop (Pk.eval X.length)).take
              (pL.eval (scheme.getChunk X l).length) = wit (scheme.getChunk X l) :=
            decode_encodeIndexCE_wit (hwit_len _)
              (poly_eval_mono pL ((scheme.hchunk_le X l).trans (scheme.hchunkLen_le X)))
          have hVwit : V (scheme.getChunk X l, wit (scheme.getChunk X l)) = true :=
            hwit_ok ((hUset_mem n _).mp (hgetX_mem l hl_lt_p)).2
          have hφ2 : V (scheme.getChunk X l, (yj.drop (l * pL.eval (scheme.chunkLen X))).take
              (pL.eval (scheme.getChunk X l).length)) = true := by
            have h := hφ.2; rw [hidx_dec] at h
            simp only [hl_lt_k, ↓reduceIte] at h
            rw [hwit_dec, hVwit] at h
            simpa using h
          have hfail_j' : !(decide (yj.length = scheme.numChunks X * pL.eval (scheme.chunkLen X)) &&
              V (scheme.getChunk X l, (yj.drop (l * pL.eval (scheme.chunkLen X))).take
                (pL.eval (scheme.getChunk X l).length))) = true := hfail_j
          rw [hφ.1, hφ2] at hfail_j'; simp at hfail_j'
        · have hzt_j : (zs t).getD j [] =
              encodeIndexCE (Pk.eval X.length) (pL.eval X.length) pos (wit x) := by
            simp only [zs, ht_last, ↓reduceIte]
            rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_replicate]
          have hpos_lt_k : pos < scheme.numChunks X := by rw [hXsp.1]; exact hpos_lt
          dsimp only [adaptSearchProblem] at hφ
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hφ
          rw [hzt_j] at hφ
          have hidx_dec : ((encodeIndexCE (Pk.eval X.length) (pL.eval X.length) pos (wit x)).take
              (Pk.eval X.length)).count true = pos :=
            decode_encodeIndexCE_idx _ (Nat.le_of_lt (lt_of_lt_of_le hpos_lt_k (hPk X)))
          have hwit_dec : ((encodeIndexCE (Pk.eval X.length) (pL.eval X.length) pos (wit x)).drop
              (Pk.eval X.length)).take (pL.eval x.length) = wit x :=
            decode_encodeIndexCE_wit (hwit_len x) (by
              have := (scheme.hchunk_le X pos).trans (scheme.hchunkLen_le X)
              rw [hgetX_pos] at this; exact poly_eval_mono pL this)
          have hφ2 : V (x, (yj.drop (pos * pL.eval (scheme.chunkLen X))).take
              (pL.eval x.length)) = true := by
            have h := hφ.2; rw [hidx_dec] at h
            simp only [hpos_lt_k, ↓reduceIte, hgetX_pos] at h
            rw [hwit_dec, hwit_ok hxL] at h
            simpa using h
          have hfail_j := List.all_eq_true.mp hno_pos_t j (List.mem_range.mpr hj)
          rw [hgetX_pos] at hfail_j
          have hfail_j' : !(decide (yj.length = scheme.numChunks X * pL.eval (scheme.chunkLen X)) &&
              V (x, (yj.drop (pos * pL.eval (scheme.chunkLen X))).take
                (pL.eval x.length))) = true := hfail_j
          rw [hφ.1, hφ2] at hfail_j'; simp at hfail_j'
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

/-- **Theorem 1.3 (`thm:st1`, `introduction.tex:143-148`, `student-teacher.tex:8-65`)**:
If `Σ^p_{i+1} ⊈ Δ^p_{i+1}/poly`, then for any strongly sublinear, unbounded, monotone,
polynomial-time function `r` and any polynomial-time function `q`,
`ST^{Σ^p_i}[r(m) + 1, 1] ⊈ ST^{Σ^p_i}[r(m), q(m)]`. -/
theorem thm_st1 {i : ℕ} {r q : ℕ → ℕ}
    (hsep : ¬ SigmaP (i + 1) encBits ⊆ DeltaPPoly (i + 1))
    (hmono : Monotone r) (hunbdd : IsUnbounded r) (hsub : IsStronglySublinear r)
    (hr : ComputableInPolyTime r encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary) :
    ¬ StudentTeacherClass i (fun m => r m + 1) (fun _ => 1) ⊆ StudentTeacherClass i r q := by
  classical
  intro hsub_st
  apply hsep
  intro L hL
  obtain ⟨pL, V, hV, hLV⟩ := (mem_SigmaP_succ_iff_exists_verifier i L).mp hL
  have hLeq : L =
      {x : List Bool | ∃ y : List Bool, y.length = pL.eval x.length ∧ V (x, y) = true} :=
    Set.ext hLV
  rw [hLeq]
  let scheme := flatChunkScheme r hr
  have hP_in : adaptSearchProblem i scheme pL V hV ∈
      StudentTeacherClass i (fun m => r m + 1) (fun _ => 1) :=
    adaptSearchProblem_mem_ST i scheme pL V hV r
      (fun x => by simp only [scheme, flatChunkScheme_numChunks, le_rfl])
  have hP_small : adaptSearchProblem i scheme pL V hV ∈ StudentTeacherClass i r q :=
    hsub_st hP_in
  obtain ⟨d, hd, M, hM⟩ := hsub.exists_bound
  obtain ⟨n₁, hn₁⟩ := exists_fixedPoint_mul hmono hunbdd hsub.isSublinear
  obtain ⟨m₂, hm₂⟩ := hunbdd.exists_ge 2
  let N₀ := max (max n₁ m₂) 1
  let p : ℕ → ℕ := fun n =>
    if h : n ≥ N₀ then (hn₁ n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h)).choose
    else 2
  have hp_spec : ∀ n ≥ N₀, 2 ≤ p n ∧ r (n * p n) = p n := by
    intro n hn
    have hn_ge_n1 : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn_ge_m2 : m₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    simp only [p, hn, ↓reduceDIte]
    have hspec := (hn₁ n hn_ge_n1).choose_spec
    have h2 : 2 ≤ r n := hm₂.trans (hmono hn_ge_m2)
    have hle : r n ≤ r (n * (hn₁ n hn_ge_n1).choose) :=
      hmono (Nat.le_mul_of_pos_right n (by omega))
    exact ⟨by omega, hspec.2⟩
  have hp_poly : PolynomiallyBounded p := by
    refine PolynomiallyBounded.mono_of_le (g := fun n => max M (n ^ (d - 1)) + 2)
      (by fun_prop) fun n => ?_
    by_cases hn : n ≥ N₀
    · have hsp := hp_spec n hn
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      exact (fixedPoint_mul_le_poly hd hM hn1 (by omega) hsp.2).trans (Nat.le_add_right _ 2)
    · simp only [p, hn, ↓reduceDIte]; omega
  refine adaptivity_separation_of_scheme scheme pL V hV hr hq hP_small N₀ p hp_poly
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
    simp only [scheme, flatChunkScheme_numChunks, hflat_len, hsp.2]
  have hcl : scheme.chunkLen xs.flatten = n := by
    simp only [scheme, flatChunkScheme_chunkLen, hflat_len, hsp.2]
    exact Nat.mul_div_cancel n hpn_pos
  refine ⟨hnum, hcl, fun j hj => ?_, by rw [hflat_len, hsp.2]⟩
  simp only [scheme, flatChunkScheme_getChunk, hflat_len, hsp.2, Nat.mul_div_cancel n hpn_pos]
  exact chunkAt_flatten hxs_w (by omega)

/-- **Theorem 1.2 (`thm:sgall`, `introduction.tex:129-134`, Krajíček--Pudlák--Sgall 1990)**:
If `NP ⊈ P/poly`, then for any strongly sublinear, unbounded, monotone, polynomial-time `r`,
`ST[r(m), 1] ⊊ ST[r(m) + 1, 1]`. -/
theorem thm_sgall {r : ℕ → ℕ}
    (hsep : ¬ NP encBits ⊆ (Cslib.Circuits.Boolean.PPoly : Set (Set (List Bool))))
    (hmono : Monotone r) (hunbdd : IsUnbounded r) (hsub : IsStronglySublinear r)
    (hr : ComputableInPolyTime r encUnary encUnary) :
    StudentTeacherClass 0 r (fun _ => 1) ⊂
      StudentTeacherClass 0 (fun m => r m + 1) (fun _ => 1) := by
  refine ⟨StudentTeacherClass.mono (.const 1) (fun m => Nat.le_succ (r m)) (fun _ => le_rfl), ?_⟩
  rw [← SigmaP_one, ← DeltaPPoly_one_eq_PPoly] at hsep
  exact thm_st1 hsep hmono hunbdd hsub hr (.const 1)

end Papers.arxiv_2602_19934
