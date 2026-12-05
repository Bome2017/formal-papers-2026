module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniruddha Samanta, Deepshikha, Kinkar
   Chandra Das, "Energy of signed graphs and the vertex cover number", arXiv:2610.24146,
   https://arxiv.org/abs/2610.24146. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_24146.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Lower Bound on Signed Graph Energy via the Vertex Cover Number

This module establishes the main lower bound `2 * τ(G) ≤ ℰ(Γ)` for finite signed simple graphs,
together with the local orthogonal-projection bound on `Γ - N[v]`, the edge defect `F_{uv}` and
its nonnegativity and equality characterization, the global closed-neighborhood sum bounds, the
componentwise equality criterion, and the vanishing of `F_{uv}` on extremal graphs without
isolated vertices.

## Main declarations

- `adjAbs_diag_nonneg`, `adjAbs_diag_mul_ge`, `adjAbs_diag_pos_of_nonisolated`
- `signedEnergy_induce_sdiff_closedNeighbor_le`
- `edgeDefect`, `edgeDefectSym2`, `edgeDefect_nonneg`, `edgeDefect_eq_zero_iff`
- `sum_signedEnergy_induce_sdiff_closedNeighbor_le`
- `sum_induce_sdiff_closedNeighbor_signedEnergy_ge`
- `signedEnergy_ge_two_mul_vertexCoverNum`
- `signedEnergy_eq_two_mul_vertexCoverNum_iff_components`
- `edgeDefect_eq_zero_of_extremal`
-/

public section

namespace Papers.arxiv_2610_24146

open SimpleGraph Matrix
open scoped InnerProductSpace

section EdgeAndLocalBounds

variable {V : Type*}

/-- Diagonal entries of `|A(Γ)|` are nonnegative. -/
theorem adjAbs_diag_nonneg [Finite V] (S : SignedGraph V) (v : V) :
    0 ≤ adjAbs S v v :=
  (adjAbs_posSemidef S).diag_nonneg

/-- For every edge `uv`, `(1 + |B_{uv}|)^2 ≤ B_{uu} B_{vv}` where `B = |A(Γ)|`. -/
theorem adjAbs_diag_mul_ge [Finite V] {S : SignedGraph V} {u v : V} (huv : S.ground.Adj u v) :
    (1 + |adjAbs S u v|) ^ 2 ≤ adjAbs S u u * adjAbs S v v := by
  let f : Fin 2 → V := ![u, v]
  have hdetP : 0 ≤ ((adjPosPart S).submatrix f f).det :=
    ((adjPosPart_posSemidef S).submatrix f).det_nonneg
  have hdetQ : 0 ≤ ((adjNegPart S).submatrix f f).det :=
    ((adjNegPart_posSemidef S).submatrix f).det_nonneg
  rw [Matrix.det_fin_two] at hdetP hdetQ
  simp only [Matrix.submatrix_apply, f, Matrix.cons_val_zero, Matrix.cons_val_one]
    at hdetP hdetQ
  rw [(adjParts_diag S u).1, (adjParts_diag S v).1, adjPosPart_symm S v u,
    adjPosPart_eq_half_abs_add] at hdetP
  rw [(adjParts_diag S u).2, (adjParts_diag S v).2, adjNegPart_symm S v u,
    adjNegPart_eq_half_abs_sub] at hdetQ
  have hplus : (adjAbs S u v + S.adjMatrix ℝ u v) ^ 2 ≤ adjAbs S u u * adjAbs S v v := by
    nlinarith
  have hminus : (adjAbs S u v - S.adjMatrix ℝ u v) ^ 2 ≤ adjAbs S u u * adjAbs S v v := by
    nlinarith
  have hs : S.adjMatrix ℝ u v = 1 ∨ S.adjMatrix ℝ u v = -1 := by
    rw [S.adjMatrix_apply_of_adj ℝ huv]
    rcases Int.units_eq_one_or (S.edgeSign huv) with h | h <;> simp [h]
  rcases hs with h | h <;> rcases le_total 0 (adjAbs S u v) with hz | hz
  · have h1 : (1 + |adjAbs S u v|) ^ 2 = (adjAbs S u v + S.adjMatrix ℝ u v) ^ 2 := by
      rw [h, abs_of_nonneg hz]; ring
    exact h1 ▸ hplus
  · have h1 : (1 + |adjAbs S u v|) ^ 2 = (adjAbs S u v - S.adjMatrix ℝ u v) ^ 2 := by
      rw [h, abs_of_nonpos hz]; ring
    exact h1 ▸ hminus
  · have h1 : (1 + |adjAbs S u v|) ^ 2 = (adjAbs S u v - S.adjMatrix ℝ u v) ^ 2 := by
      rw [h, abs_of_nonneg hz]; ring
    exact h1 ▸ hminus
  · have h1 : (1 + |adjAbs S u v|) ^ 2 = (adjAbs S u v + S.adjMatrix ℝ u v) ^ 2 := by
      rw [h, abs_of_nonpos hz]; ring
    exact h1 ▸ hplus

/-- Every non-isolated vertex `v` has strictly positive vertex energy `B_{vv} > 0`. -/
theorem adjAbs_diag_pos_of_nonisolated [Finite V] {S : SignedGraph V} {v : V}
    (hv : ∃ u, S.ground.Adj v u) :
    0 < adjAbs S v v := by
  obtain ⟨u, huv⟩ := hv
  have hmul := adjAbs_diag_mul_ge huv
  have hge1 : (1 : ℝ) ≤ adjAbs S v v * adjAbs S u u := by
    have h0 : (0 : ℝ) ≤ |adjAbs S v u| := abs_nonneg _
    nlinarith
  have hv0 : 0 ≤ adjAbs S v v := adjAbs_diag_nonneg S v
  have hu0 : 0 ≤ adjAbs S u u := adjAbs_diag_nonneg S u
  by_contra hle
  have hzero : adjAbs S v v = 0 := le_antisymm (not_lt.mp hle) hv0
  rw [hzero, zero_mul] at hge1
  linarith

/-- Local energy bound on `Γ - N[v]` for a non-isolated vertex `v`. -/
theorem signedEnergy_induce_sdiff_closedNeighbor_le [Finite V] (S : SignedGraph V)
    {v : V} (hv : ∃ u, S.ground.Adj v u)
    [Fintype {u : V // u ∉ S.ground.neighborSet v ∧ u ≠ v}] :
    signedEnergy (S.induce {u : V | u ∉ S.ground.neighborSet v ∧ u ≠ v}) ≤
      (∑ u : {u : V // u ∉ S.ground.neighborSet v ∧ u ≠ v}, adjAbs S u.1 u.1) -
        (∑ u : {u : V // u ∉ S.ground.neighborSet v ∧ u ≠ v}, adjAbs S u.1 v ^ 2) /
          adjAbs S v v := by
  classical
  let _ := Fintype.ofFinite V
  let Sset : Set V := {u : V | u ∉ S.ground.neighborSet v ∧ u ≠ v}
  obtain ⟨p, hp⟩ := exists_gram_of_posSemidef (adjPosPart_posSemidef S)
  obtain ⟨q, hq⟩ := exists_gram_of_posSemidef (adjNegPart_posSemidef S)
  have hBpos : 0 < adjAbs S v v := adjAbs_diag_pos_of_nonisolated hv
  let β : ℝ := adjAbs S v v / 2
  have hβpos : 0 < β := by positivity
  have hβne : β ≠ 0 := hβpos.ne'
  have hpv : ⟪p v, p v⟫_ℝ = β := by
    rw [← hp v v]
    exact (adjParts_diag S v).1
  have hqv : ⟪q v, q v⟫_ℝ = β := by
    rw [← hq v v]
    exact (adjParts_diag S v).2
  let p' : ↥Sset → EuclideanSpace ℝ V := fun u ↦ p u.1 - (adjPosPart S u.1 v / β) • p v
  let q' : ↥Sset → EuclideanSpace ℝ V := fun u ↦ q u.1 - (adjNegPart S u.1 v / β) • q v
  let X : Matrix ↥Sset ↥Sset ℝ := Matrix.of fun u w ↦ ⟪p' u, p' w⟫_ℝ
  let Y : Matrix ↥Sset ↥Sset ℝ := Matrix.of fun u w ↦ ⟪q' u, q' w⟫_ℝ
  have hX : X.PosSemidef := posSemidef_of_gram p'
  have hY : Y.PosSemidef := posSemidef_of_gram q'
  have hX_apply : ∀ u w : ↥Sset,
      X u w = adjPosPart S u.1 w.1 - adjPosPart S u.1 v * adjPosPart S w.1 v / β := by
    intro u w
    change ⟪p u.1 - (adjPosPart S u.1 v / β) • p v,
      p w.1 - (adjPosPart S w.1 v / β) • p v⟫_ℝ = _
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right]
    rw [← hp u.1 w.1, ← hp u.1 v, ← hp v w.1, hpv]
    rw [adjPosPart_symm S v w.1]
    field_simp
    ring
  have hY_apply : ∀ u w : ↥Sset,
      Y u w = adjNegPart S u.1 w.1 - adjNegPart S u.1 v * adjNegPart S w.1 v / β := by
    intro u w
    change ⟪q u.1 - (adjNegPart S u.1 v / β) • q v,
      q w.1 - (adjNegPart S w.1 v / β) • q v⟫_ℝ = _
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right]
    rw [← hq u.1 w.1, ← hq u.1 v, ← hq v w.1, hqv]
    rw [adjNegPart_symm S v w.1]
    field_simp
    ring
  have hnotAdj : ∀ u : ↥Sset, ¬ S.ground.Adj u.1 v := by
    intro u hAdj
    exact u.2.1 ((S.ground.mem_neighborSet v u.1).mpr hAdj.symm)
  have hPQ_eq : ∀ u : ↥Sset,
      adjPosPart S u.1 v = adjAbs S u.1 v / 2 ∧
        adjNegPart S u.1 v = adjAbs S u.1 v / 2 :=
    fun u ↦ adjParts_of_not_adj S (hnotAdj u)
  have hXY : (S.induce Sset).adjMatrix ℝ = X - Y := by
    ext u w
    rw [Matrix.sub_apply, hX_apply u w, hY_apply u w]
    obtain ⟨hPu, hQu⟩ := hPQ_eq u
    obtain ⟨hPw, hQw⟩ := hPQ_eq w
    have hdiff : adjPosPart S u.1 w.1 - adjNegPart S u.1 w.1 = S.adjMatrix ℝ u.1 w.1 := by
      have hA := congrArg (fun Z : Matrix V V ℝ ↦ Z u.1 w.1)
        (adjMatrix_eq_adjPosPart_sub_adjNegPart S)
      exact hA.symm
    have hcancel : adjPosPart S u.1 v * adjPosPart S w.1 v / β =
        adjNegPart S u.1 v * adjNegPart S w.1 v / β := by
      rw [hPu, hPw, hQu, hQw]
    have hind : (S.induce Sset).adjMatrix ℝ u w = S.adjMatrix ℝ u.1 w.1 := by
      by_cases hadj : (S.induce Sset).ground.Adj u w
      · have hadj' : S.ground.Adj u.1 w.1 := hadj
        rw [(S.induce Sset).adjMatrix_apply_of_adj ℝ hadj,
          S.adjMatrix_apply_of_adj ℝ hadj',
          SignedGraph.edgeSign_induce S Sset hadj']
      · have hadj' : ¬ S.ground.Adj u.1 w.1 := hadj
        rw [(S.induce Sset).adjMatrix_apply_of_not_adj ℝ hadj,
          S.adjMatrix_apply_of_not_adj ℝ hadj']
    rw [hind]
    linarith
  have hvar := signedEnergy_le_trace_add_trace hXY hX hY
  have htr : X.trace + Y.trace =
      (∑ u : ↥Sset, adjAbs S u.1 u.1) -
        (∑ u : ↥Sset, adjAbs S u.1 v ^ 2) / adjAbs S v v := by
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [hX_apply u u, hY_apply u u]
    obtain ⟨hPu, hQu⟩ := hPQ_eq u
    have hBdiag : adjPosPart S u.1 u.1 + adjNegPart S u.1 u.1 = adjAbs S u.1 u.1 := by
      have hB := congrArg (fun Z : Matrix V V ℝ ↦ Z u.1 u.1)
        (adjAbs_eq_adjPosPart_add_adjNegPart S)
      exact hB.symm
    rw [hPu, hQu]
    dsimp only [β]
    rw [← hBdiag]
    field_simp
    ring
  exact hvar.trans_eq htr

end EdgeAndLocalBounds

section EdgeDefectAndSum

variable {V : Type*}

/-- The edge defect `F_{uv}` associated to a pair of vertices `u, v` of a signed graph. -/
noncomputable def edgeDefect [Finite V] (S : SignedGraph V) (u v : V) : ℝ :=
  ((adjAbs S u u - 1) ^ 2 - adjAbs S u v ^ 2) / adjAbs S u u +
    ((adjAbs S v v - 1) ^ 2 - adjAbs S u v ^ 2) / adjAbs S v v

theorem edgeDefect_def [Finite V] (S : SignedGraph V) (u v : V) :
    edgeDefect S u v =
      ((adjAbs S u u - 1) ^ 2 - adjAbs S u v ^ 2) / adjAbs S u u +
        ((adjAbs S v v - 1) ^ 2 - adjAbs S u v ^ 2) / adjAbs S v v := by
  unfold edgeDefect
  rfl

/-- Symmetry of the edge defect: `F_{uv} = F_{vu}`. -/
theorem edgeDefect_symm [Finite V] (S : SignedGraph V) (u v : V) :
    edgeDefect S u v = edgeDefect S v u := by
  simp only [edgeDefect_def, adjAbs_symm S u v, add_comm]

/-- The edge defect lifted to unordered pairs `Sym2 V`. -/
noncomputable def edgeDefectSym2 [Finite V] (S : SignedGraph V) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨edgeDefect S, edgeDefect_symm S⟩ e

theorem edgeDefectSym2_def [Finite V] (S : SignedGraph V) (e : Sym2 V) :
    edgeDefectSym2 S e = Sym2.lift ⟨edgeDefect S, edgeDefect_symm S⟩ e := by
  unfold edgeDefectSym2
  rfl

@[simp]
theorem edgeDefectSym2_mk [Finite V] (S : SignedGraph V) (u v : V) :
    edgeDefectSym2 S s(u, v) = edgeDefect S u v := by
  rw [edgeDefectSym2_def, Sym2.lift_mk]

private theorem edgeDefect_decomp [Finite V] {S : SignedGraph V} {u v : V}
    (huv : S.ground.Adj u v) :
    let x := adjAbs S u u
    let y := adjAbs S v v
    let z := adjAbs S u v
    let r := Real.sqrt (x * y)
    let A := x + y - 2 * r
    let B := x * y + 1 - z ^ 2 - 2 * r
    0 < x ∧ 0 < y ∧ 0 < r ∧ r ^ 2 = x * y ∧ 1 + |z| ≤ r ∧
      0 ≤ A ∧ A = (Real.sqrt x - Real.sqrt y) ^ 2 ∧ 0 ≤ B ∧
      edgeDefect S u v = (2 * r * (A + B) + A * B) / (x * y) := by
  intro x y z r A B
  have hx : 0 < x := adjAbs_diag_pos_of_nonisolated ⟨v, huv⟩
  have hy : 0 < y := adjAbs_diag_pos_of_nonisolated ⟨u, huv.symm⟩
  have hxy : 0 < x * y := mul_pos hx hy
  have hedge : (1 + |z|) ^ 2 ≤ x * y := adjAbs_diag_mul_ge huv
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hxy
  have hr_sq : r ^ 2 = x * y := Real.sq_sqrt hxy.le
  have h1z_le : 1 + |z| ≤ r := Real.le_sqrt_of_sq_le hedge
  have hz_sq : z ^ 2 ≤ (r - 1) ^ 2 := by
    rw [← sq_abs z]
    have h0z : 0 ≤ |z| := abs_nonneg z
    nlinarith only [h0z, h1z_le]
  have hB : 0 ≤ B := by
    dsimp only [B]
    linarith only [hr_sq, hz_sq]
  have hsqrt_mul : Real.sqrt x * Real.sqrt y = r := (Real.sqrt_mul hx.le y).symm
  have hsx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have hsy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
  have hA_eq : A = (Real.sqrt x - Real.sqrt y) ^ 2 := by
    dsimp only [A]
    nlinarith only [hsqrt_mul, hsx, hsy]
  have hA : 0 ≤ A := hA_eq ▸ sq_nonneg _
  have hform : edgeDefect S u v = (2 * r * (A + B) + A * B) / (x * y) := by
    rw [edgeDefect_def]
    have hxne : x ≠ 0 := hx.ne'
    have hyne : y ≠ 0 := hy.ne'
    have hnum : (x + y) * (x * y + 1 - z ^ 2) - 4 * (x * y) = 2 * r * (A + B) + A * B := by
      dsimp only [A, B]
      nlinarith only [hr_sq]
    rw [← hnum]
    change ((x - 1) ^ 2 - z ^ 2) / x + ((y - 1) ^ 2 - z ^ 2) / y = _
    field_simp
    ring
  exact ⟨hx, hy, hr_pos, hr_sq, h1z_le, hA, hA_eq, hB, hform⟩

/-- Nonnegativity of `edgeDefect` on every edge `uv`. -/
theorem edgeDefect_nonneg [Finite V] {S : SignedGraph V} {u v : V} (huv : S.ground.Adj u v) :
    0 ≤ edgeDefect S u v := by
  obtain ⟨hx, hy, hr, -, -, hA, -, hB, heq⟩ := edgeDefect_decomp huv
  rw [heq]
  positivity

/-- Equality characterization for `edgeDefect S u v = 0` on an edge `uv`. -/
theorem edgeDefect_eq_zero_iff [Finite V] {S : SignedGraph V} {u v : V}
    (huv : S.ground.Adj u v) :
    edgeDefect S u v = 0 ↔ adjAbs S u u = adjAbs S v v ∧ adjAbs S u u = 1 + |adjAbs S u v| := by
  let x := adjAbs S u u
  let y := adjAbs S v v
  let z := adjAbs S u v
  change edgeDefect S u v = 0 ↔ x = y ∧ x = 1 + |z|
  constructor
  · intro hzero
    obtain ⟨hx, hy, hr_pos, hr_sq, h1z_le, hA, hA_eq, hB, hform⟩ := edgeDefect_decomp huv
    set r := Real.sqrt (x * y)
    set A := x + y - 2 * r
    set B := x * y + 1 - z ^ 2 - 2 * r
    rw [hform, div_eq_zero_iff] at hzero
    have hsum0 : 2 * r * (A + B) + A * B = 0 := hzero.resolve_right (mul_pos hx hy).ne'
    have hmul0 : 0 ≤ A * B := mul_nonneg hA hB
    have h2r : 0 < 2 * r := by positivity
    have hAB_pos : 0 ≤ A + B := add_nonneg hA hB
    have hprod0 : 2 * r * (A + B) = 0 := by nlinarith only [hsum0, hmul0, h2r, hAB_pos]
    have hAB_zero : A + B = 0 := (mul_eq_zero.mp hprod0).resolve_left h2r.ne'
    have hA0 : A = 0 := by linarith only [hA, hB, hAB_zero]
    have hB0 : B = 0 := by linarith only [hA, hB, hAB_zero]
    have hsqrt_eq : Real.sqrt x = Real.sqrt y := by
      linarith only [sq_eq_zero_iff.mp (hA_eq ▸ hA0)]
    have hxy_eq : x = y := by
      have hsq := congrArg (· ^ 2) hsqrt_eq
      rwa [Real.sq_sqrt hx.le, Real.sq_sqrt hy.le] at hsq
    have hr_eq : r = x := by
      dsimp only [r]
      rw [← hxy_eq]
      exact Real.sqrt_mul_self hx.le
    have hz_eq : |z| ^ 2 = (r - 1) ^ 2 := by
      rw [sq_abs]
      linarith only [show x * y + 1 - z ^ 2 - 2 * r = 0 from hB0, hr_sq]
    have h0r1 : 0 ≤ r - 1 := by linarith only [abs_nonneg z, h1z_le]
    have hfac : (|z| - (r - 1)) * (|z| + (r - 1)) = 0 := by linarith only [hz_eq]
    have habs_eq : |z| = r - 1 := by
      rcases mul_eq_zero.mp hfac with h | h <;> linarith only [h, abs_nonneg z, h0r1]
    exact ⟨hxy_eq, by linarith only [hr_eq, habs_eq]⟩
  · rintro ⟨hxy_eq, hxz⟩
    rw [edgeDefect_def]
    change ((x - 1) ^ 2 - z ^ 2) / x + ((y - 1) ^ 2 - z ^ 2) / y = 0
    rw [← hxy_eq, hxz]
    have h1 : (1 + |z| - 1) ^ 2 - z ^ 2 = 0 := by
      rw [add_sub_cancel_left, sq_abs, sub_self]
    rw [h1, zero_div, add_zero]

/-- Nonnegativity of `edgeDefectSym2` on every edge of `S.ground`. -/
theorem edgeDefectSym2_nonneg [Finite V] {S : SignedGraph V} {e : Sym2 V}
    (he : e ∈ S.ground.edgeSet) :
    0 ≤ edgeDefectSym2 S e := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [edgeDefectSym2_mk]
    exact edgeDefect_nonneg ((S.ground.mem_edgeSet).mp he)

private theorem sum_neighborFinset_eq_dart_sum [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : V → V → ℝ) :
    ∑ v : V, ∑ u ∈ G.neighborFinset v, h v u = ∑ d : G.Dart, h d.fst d.snd := by
  rw [← Finset.sum_sigma (Finset.univ : Finset V) (fun v ↦ G.neighborFinset v)
    (fun p : (Σ _ : V, V) ↦ h p.1 p.2)]
  refine Finset.sum_bij
    (fun p hp ↦ ⟨(p.1, p.2), (G.mem_neighborFinset p.1 p.2).mp (Finset.mem_sigma.mp hp).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨v₁, u₁⟩ _ ⟨v₂, u₂⟩ _ hEq
    cases hEq
    rfl
  · intro d _
    refine ⟨⟨d.fst, d.snd⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_univ _, (G.mem_neighborFinset d.fst d.snd).mpr d.adj⟩, ?_⟩
    cases d
    rfl

private theorem sum_neighborFinset_eq_edgeFinset_sum [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (g : V → V → ℝ) :
    2 * ∑ v : V, ∑ u ∈ G.neighborFinset v, g v u =
      2 * ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ g u v + g v u, fun _ _ ↦ add_comm _ _⟩ e := by
  classical
  let f : Sym2 V → ℝ := Sym2.lift ⟨fun u v ↦ g u v + g v u, fun _ _ ↦ add_comm _ _⟩
  let symmEquiv : G.Dart ≃ G.Dart :=
    { toFun := SimpleGraph.Dart.symm
      invFun := SimpleGraph.Dart.symm
      left_inv := SimpleGraph.Dart.symm_symm
      right_inv := SimpleGraph.Dart.symm_symm }
  have hsym : ∑ d : G.Dart, g d.fst d.snd = ∑ d : G.Dart, g d.snd d.fst :=
    Fintype.sum_equiv symmEquiv _ _ fun _ ↦ rfl
  have htwo : 2 * ∑ v : V, ∑ u ∈ G.neighborFinset v, g v u = ∑ d : G.Dart, f d.edge :=
    calc 2 * ∑ v : V, ∑ u ∈ G.neighborFinset v, g v u
      _ = ∑ d : G.Dart, g d.fst d.snd + ∑ d : G.Dart, g d.fst d.snd := by
            rw [sum_neighborFinset_eq_dart_sum, two_mul]
      _ = ∑ d : G.Dart, g d.fst d.snd + ∑ d : G.Dart, g d.snd d.fst :=
            congrArg (_ + ·) hsym
      _ = ∑ d : G.Dart, f d.edge := by rw [← Finset.sum_add_distrib]; rfl
  rw [htwo]
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset G.Dart)) (t := G.edgeFinset)
    (g := fun d : G.Dart ↦ d.edge) (f := fun d : G.Dart ↦ f d.edge)
    (fun d _ ↦ G.mem_edgeFinset.mpr d.adj)
  rw [← hfiber, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hconst : ∑ d ∈ (Finset.univ.filter fun d : G.Dart ↦ d.edge = e), f d.edge =
      ∑ _d ∈ (Finset.univ.filter fun d : G.Dart ↦ d.edge = e), f e :=
    Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
  rw [hconst, Finset.sum_const, G.dart_edge_fiber_card e (G.mem_edgeFinset.mp he),
    nsmul_eq_mul, Nat.cast_ofNat]

/-- Global upper bound on the sum of `ℰ(Γ - N[v])` for graphs with no isolated vertices. -/
theorem sum_signedEnergy_induce_sdiff_closedNeighbor_le [Fintype V] (S : SignedGraph V)
    [DecidableRel S.ground.Adj] (hnoiso : ∀ v : V, ∃ u : V, S.ground.Adj v u) :
    ∑ v : V, signedEnergy (S.induce {u : V | u ∉ S.ground.neighborSet v ∧ u ≠ v}) ≤
      (Fintype.card V : ℝ) * signedEnergy S - 4 * (S.ground.edgeFinset.card : ℝ) -
        ∑ e ∈ S.ground.edgeFinset, edgeDefectSym2 S e := by
  classical
  let x : V → ℝ := fun v ↦ adjAbs S v v
  let z : V → V → ℝ := fun u v ↦ adjAbs S u v
  let Sset : V → Set V := fun v ↦ {u : V | u ∉ S.ground.neighborSet v ∧ u ≠ v}
  have hxpos : ∀ v : V, 0 < x v := fun v ↦ adjAbs_diag_pos_of_nonisolated (hnoiso v)
  have hsum_le :
      ∑ v : V, signedEnergy (S.induce (Sset v)) ≤
        (∑ v : V, ∑ u : ↥(Sset v), x u.1) -
          ∑ v : V, (∑ u : ↥(Sset v), z u.1 v ^ 2) / x v := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun v _ ↦ signedEnergy_induce_sdiff_closedNeighbor_le S (hnoiso v)
  have hT1 :
      ∑ v : V, ∑ u : ↥(Sset v), x u.1 =
        (Fintype.card V : ℝ) * signedEnergy S -
          ∑ v : V, ((S.ground.degree v : ℝ) + 1) * x v := by
    have h1 : ∀ v : V, ∑ u : ↥(Sset v), x u.1 = ∑ u : V, if u ∈ Sset v then x u else 0 := by
      intro v
      rw [← Finset.sum_toFinset_eq_subtype (fun u : V ↦ u ∈ Sset v) x]
      have hflt : ({u : V | u ∈ Sset v} : Set V).toFinset =
          Finset.univ.filter (fun u : V ↦ u ∈ Sset v) := by ext u; simp
      rw [hflt, Finset.sum_filter]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hinner : ∀ u : V,
        (∑ v : V, if u ∈ Sset v then x u else 0) =
          ((Fintype.card V : ℝ) - ((S.ground.degree u : ℝ) + 1)) * x u := by
      intro u
      have hflt : (Finset.univ.filter fun v : V ↦ u ∈ Sset v) =
          Finset.univ \ insert u (S.ground.neighborFinset u) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Sset, Set.mem_ofPred_eq, Finset.mem_insert, mem_neighborFinset, mem_neighborSet,
          not_or]
        rw [S.ground.adj_comm, ne_comm, and_comm]
      rw [← Finset.sum_filter, hflt, Finset.sum_const, nsmul_eq_mul]
      have hcard_ins : (insert u (S.ground.neighborFinset u)).card = S.ground.degree u + 1 := by
        rw [Finset.card_insert_of_notMem (by simp), S.ground.card_neighborFinset_eq_degree u]
      have hle : S.ground.degree u + 1 ≤ Fintype.card V := by
        rw [← hcard_ins, ← Finset.card_univ]; exact Finset.card_le_univ _
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard_ins,
        Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
    simp_rw [hinner, sub_mul, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum]
    have htr : ∑ u : V, x u = signedEnergy S := by rw [← adjAbs_trace S, Matrix.trace]; rfl
    rw [htr]
  have hT2 :
      ∑ v : V, (∑ u : ↥(Sset v), z u.1 v ^ 2) / x v =
        ∑ v : V, ((S.ground.degree v : ℝ) / x v - x v -
          (∑ u ∈ S.ground.neighborFinset v, z u v ^ 2) / x v) := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hsymm_sq : ∑ u : V, z u v ^ 2 = (S.ground.degree v : ℝ) := by
      rw [← sum_sq_adjAbs_eq_degree S v]
      exact Finset.sum_congr rfl fun u _ ↦ by dsimp only [z]; rw [adjAbs_symm S u v]
    have hSset_sub : ∑ u : ↥(Sset v), z u.1 v ^ 2 =
        ∑ u ∈ (Finset.univ \ insert v (S.ground.neighborFinset v)), z u v ^ 2 := by
      rw [← Finset.sum_toFinset_eq_subtype (fun u : V ↦ u ∈ Sset v) (fun u ↦ z u v ^ 2)]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext u; simp [Sset, not_or, and_comm]
    have hsplit := Finset.sum_sdiff (s₁ := insert v (S.ground.neighborFinset v))
      (s₂ := (Finset.univ : Finset V)) (f := fun u : V ↦ z u v ^ 2) (Finset.subset_univ _)
    rw [Finset.sum_insert (by simp)] at hsplit
    have hT2v : ∑ u : ↥(Sset v), z u.1 v ^ 2 =
        (S.ground.degree v : ℝ) - x v ^ 2 - ∑ u ∈ S.ground.neighborFinset v, z u v ^ 2 := by
      dsimp only [x, z] at hsplit ⊢; linarith
    rw [hT2v]
    have hxv : x v ≠ 0 := (hxpos v).ne'
    field_simp
  have hdiff :
      (∑ v : V, ∑ u : ↥(Sset v), x u.1) - ∑ v : V, (∑ u : ↥(Sset v), z u.1 v ^ 2) / x v =
        (Fintype.card V : ℝ) * signedEnergy S -
          ∑ v : V, ∑ u ∈ S.ground.neighborFinset v, (x v + 1 / x v - z u v ^ 2 / x v) := by
    rw [hT1, hT2]
    have hcancel :
        (∑ v : V, ((S.ground.degree v : ℝ) + 1) * x v) +
            ∑ v : V, ((S.ground.degree v : ℝ) / x v - x v -
              (∑ u ∈ S.ground.neighborFinset v, z u v ^ 2) / x v) =
          ∑ v : V, ∑ u ∈ S.ground.neighborFinset v, (x v + 1 / x v - z u v ^ 2 / x v) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hxv : x v ≠ 0 := (hxpos v).ne'
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul, S.ground.card_neighborFinset_eq_degree v, Finset.sum_div]
      ring
    linarith
  let g : V → V → ℝ := fun v u ↦ ((x v - 1) ^ 2 - z u v ^ 2) / x v
  have hg_each : ∀ v : V,
      ∑ u ∈ S.ground.neighborFinset v, (x v + 1 / x v - z u v ^ 2 / x v) =
        2 * (S.ground.degree v : ℝ) + ∑ u ∈ S.ground.neighborFinset v, g v u := by
    intro v
    have hxv : x v ≠ 0 := (hxpos v).ne'
    have hterm : ∀ u : V, x v + 1 / x v - z u v ^ 2 / x v = 2 + g v u := fun u ↦ by
      dsimp only [g]; field_simp; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      S.ground.card_neighborFinset_eq_degree v, mul_comm]
  have hdeg_sum : ∑ v : V, 2 * (S.ground.degree v : ℝ) = 4 * (S.ground.edgeFinset.card : ℝ) := by
    rw [← Finset.mul_sum]
    have hds : (∑ v : V, (S.ground.degree v : ℝ)) = 2 * (S.ground.edgeFinset.card : ℝ) := by
      exact_mod_cast S.ground.sum_degrees_eq_twice_card_edges
    linarith
  have hdouble :
      ∑ v : V, ∑ u ∈ S.ground.neighborFinset v, g v u =
        ∑ e ∈ S.ground.edgeFinset, edgeDefectSym2 S e := by
    have h2 := sum_neighborFinset_eq_edgeFinset_sum S.ground g
    have hlift_eq :
        ∑ e ∈ S.ground.edgeFinset,
            Sym2.lift ⟨fun u v ↦ g u v + g v u, fun _ _ ↦ add_comm _ _⟩ e =
          ∑ e ∈ S.ground.edgeFinset, edgeDefectSym2 S e := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Sym2.lift_mk, edgeDefectSym2_mk, edgeDefect_def]
        dsimp only [g, x, z]; rw [adjAbs_symm S u v]
    rw [hlift_eq] at h2
    linarith
  have hfinal_eq :
      ∑ v : V, ∑ u ∈ S.ground.neighborFinset v, (x v + 1 / x v - z u v ^ 2 / x v) =
        4 * (S.ground.edgeFinset.card : ℝ) + ∑ e ∈ S.ground.edgeFinset, edgeDefectSym2 S e := by
    simp_rw [hg_each, Finset.sum_add_distrib, hdeg_sum, hdouble]
  rw [hdiff, hfinal_eq] at hsum_le
  linarith

end EdgeDefectAndSum

section MainLowerBound

private theorem sum_induce_sdiff_closedNeighbor_signedEnergy_ge_of {V : Type*} [Fintype V]
    (S : SignedGraph V) [DecidableRel S.ground.Adj]
    (h_ind : ∀ v : V,
      2 * ((S.ground.induce {u : V | u ∉ S.ground.neighborSet v ∧ u ≠ v}).vertexCoverNum.toNat
        : ℝ) ≤ signedEnergy (S.induce {u : V | u ∉ S.ground.neighborSet v ∧ u ≠ v})) :
    2 * (Fintype.card V : ℝ) * (S.ground.vertexCoverNum.toNat : ℝ) -
        4 * (S.ground.edgeFinset.card : ℝ) ≤
      ∑ v : V, signedEnergy (S.induce {u : V | u ∉ S.ground.neighborSet v ∧ u ≠ v}) := by
  have hterm : ∀ v : V,
      2 * (S.ground.vertexCoverNum.toNat : ℝ) - 2 * (S.ground.degree v : ℝ) ≤
        signedEnergy (S.induce {u : V | u ∉ S.ground.neighborSet v ∧ u ≠ v}) := by
    intro v
    have hcov := vertexCoverNum_toNat_sub_degree_le S.ground v
    have hv := h_ind v
    linarith
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset V)) ↦ hterm v
  simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum
  have hds : (∑ v : V, (S.ground.degree v : ℝ)) =
      2 * (S.ground.edgeFinset.card : ℝ) := by
    exact_mod_cast S.ground.sum_degrees_eq_twice_card_edges
  rw [hds] at hsum
  linarith

private theorem signedEnergy_ge_two_mul_vertexCoverNum_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (S : SignedGraph V),
      Fintype.card V = n →
      2 * (S.ground.vertexCoverNum.toNat : ℝ) ≤ signedEnergy S := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ S hcard
    classical
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
      rw [signedEnergy_eq_zero_of_isEmpty]
      have hτ0 : S.ground.vertexCoverNum.toNat = 0 := by
        have h := S.ground.indepNum_add_vertexCoverNum
        rw [hcard] at h
        omega
      rw [hτ0, Nat.cast_zero, mul_zero]
    · by_cases hiso : ∃ v : V, ∀ u : V, ¬ S.ground.Adj v u
      · obtain ⟨v, hv⟩ := hiso
        have hlt : Fintype.card {w : V // w ≠ v} < n := by
          rw [← hcard]
          refine Fintype.card_lt_of_injective_of_notMem (f := Subtype.val) (b := v)
            Subtype.val_injective ?_
          rintro ⟨⟨w, hw⟩, h⟩
          exact hw h
        have hIH := ih _ hlt (S.deleteVertex v) rfl
        have hτ : (S.deleteVertex v).ground.vertexCoverNum.toNat =
            S.ground.vertexCoverNum.toNat := by
          rw [SignedGraph.ground_deleteVertex]
          exact vertexCoverNum_toNat_deleteVertex_eq_of_isIsolated S.ground hv
        have hE : signedEnergy (S.deleteVertex v) = signedEnergy S :=
          signedEnergy_deleteVertex_of_isIsolated S hv
        rw [hτ, hE] at hIH
        exact hIH
      · push Not at hiso
        have h_ind : ∀ v : V,
            2 * ((S.ground.induce
              {u : V | u ∉ S.ground.neighborSet v ∧ u ≠ v}).vertexCoverNum.toNat : ℝ) ≤
              signedEnergy (S.induce {u : V | u ∉ S.ground.neighborSet v ∧ u ≠ v}) := by
          intro v
          let Sset : Set V := {u : V | u ∉ S.ground.neighborSet v ∧ u ≠ v}
          have hlt : Fintype.card ↥Sset < n := by
            rw [← hcard]
            refine Fintype.card_lt_of_injective_of_notMem (f := Subtype.val) (b := v)
              Subtype.val_injective ?_
            rintro ⟨⟨u, hu⟩, h⟩
            exact hu.2 h
          have hIH := ih _ hlt (S.induce Sset) rfl
          rwa [SignedGraph.ground_induce] at hIH
        have hlow := sum_induce_sdiff_closedNeighbor_signedEnergy_ge_of S h_ind
        have hupp := sum_signedEnergy_induce_sdiff_closedNeighbor_le S hiso
        have hF_nonneg : 0 ≤ ∑ e ∈ S.ground.edgeFinset, edgeDefectSym2 S e :=
          Finset.sum_nonneg fun e he ↦
            edgeDefectSym2_nonneg (S.ground.mem_edgeFinset.mp he)
        have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
          rw [hcard]
          exact_mod_cast hn
        nlinarith

/-- Main lower bound: `2 * τ(G) ≤ ℰ(Γ)` for every finite signed simple graph `Γ`. -/
theorem signedEnergy_ge_two_mul_vertexCoverNum {V : Type*} [Finite V] (S : SignedGraph V) :
    2 * (S.ground.vertexCoverNum.toNat : ℝ) ≤ signedEnergy S := by
  let _ := Fintype.ofFinite V
  exact signedEnergy_ge_two_mul_vertexCoverNum_aux (Fintype.card V) S rfl

/-- Global lower bound on the sum of `ℰ(Γ - N[v])` over all vertices `v`. -/
theorem sum_induce_sdiff_closedNeighbor_signedEnergy_ge {V : Type*} [Fintype V]
    (S : SignedGraph V) [DecidableRel S.ground.Adj] :
    2 * (Fintype.card V : ℝ) * (S.ground.vertexCoverNum.toNat : ℝ) -
        4 * (S.ground.edgeFinset.card : ℝ) ≤
      ∑ v : V, signedEnergy (S.induce {u : V | u ∉ S.ground.neighborSet v ∧ u ≠ v}) := by
  refine sum_induce_sdiff_closedNeighbor_signedEnergy_ge_of S fun v ↦ ?_
  have h := signedEnergy_ge_two_mul_vertexCoverNum
    (S.induce {u : V | u ∉ S.ground.neighborSet v ∧ u ≠ v})
  rwa [SignedGraph.ground_induce] at h

/-- A signed graph attains `ℰ(Γ) = 2 τ(G)` iff every connected component does. -/
theorem signedEnergy_eq_two_mul_vertexCoverNum_iff_components {V : Type*} [Finite V]
    (S : SignedGraph V) :
    signedEnergy S = 2 * (S.ground.vertexCoverNum.toNat : ℝ) ↔
      ∀ c : S.ground.ConnectedComponent,
        signedEnergy (S.induce c.supp) = 2 * (c.toSimpleGraph.vertexCoverNum.toNat : ℝ) := by
  let _ := Fintype.ofFinite V
  have hE := signedEnergy_eq_sum_connectedComponent S
  have hτ := vertexCoverNum_toNat_eq_sum_connectedComponent S.ground
  have hdiff :
      signedEnergy S - 2 * (S.ground.vertexCoverNum.toNat : ℝ) =
        ∑ c : S.ground.ConnectedComponent,
          (signedEnergy (S.induce c.supp) - 2 * (c.toSimpleGraph.vertexCoverNum.toNat : ℝ)) := by
    rw [hE, hτ, Nat.cast_sum, Finset.mul_sum, Finset.sum_sub_distrib]
  have hnonneg : ∀ c : S.ground.ConnectedComponent,
      0 ≤ signedEnergy (S.induce c.supp) - 2 * (c.toSimpleGraph.vertexCoverNum.toNat : ℝ) := by
    intro c
    have h := signedEnergy_ge_two_mul_vertexCoverNum (S.induce c.supp)
    rw [SignedGraph.ground_induce] at h
    exact sub_nonneg.mpr h
  rw [← sub_eq_zero, hdiff,
    Finset.sum_eq_zero_iff_of_nonneg (fun c _ ↦ hnonneg c)]
  refine ⟨fun h c ↦ sub_eq_zero.mp (h c (Finset.mem_univ c)),
    fun h c _ ↦ sub_eq_zero.mpr (h c)⟩

/-- On an extremal signed graph with no isolated vertices, `edgeDefect S u v = 0` on every
edge `uv`. -/
theorem edgeDefect_eq_zero_of_extremal {V : Type*} [Finite V] {S : SignedGraph V}
    (hnoiso : ∀ v : V, ∃ u : V, S.ground.Adj v u)
    (heq : signedEnergy S = 2 * (S.ground.vertexCoverNum.toNat : ℝ))
    {u v : V} (huv : S.ground.Adj u v) :
    edgeDefect S u v = 0 := by
  classical
  let _ := Fintype.ofFinite V
  have hlow := sum_induce_sdiff_closedNeighbor_signedEnergy_ge S
  have hupp := sum_signedEnergy_induce_sdiff_closedNeighbor_le S hnoiso
  rw [heq] at hupp
  have hsum_le : ∑ e ∈ S.ground.edgeFinset, edgeDefectSym2 S e ≤ 0 := by linarith
  have hnonneg : ∀ e ∈ S.ground.edgeFinset, 0 ≤ edgeDefectSym2 S e :=
    fun e he ↦ edgeDefectSym2_nonneg (S.ground.mem_edgeFinset.mp he)
  have hsum_nonneg : 0 ≤ ∑ e ∈ S.ground.edgeFinset, edgeDefectSym2 S e :=
    Finset.sum_nonneg hnonneg
  have hsum_zero : ∑ e ∈ S.ground.edgeFinset, edgeDefectSym2 S e = 0 :=
    le_antisymm hsum_le hsum_nonneg
  have hmem : s(u, v) ∈ S.ground.edgeFinset := S.ground.mem_edgeFinset.mpr huv
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero s(u, v) hmem
  simpa using hzero

end MainLowerBound

end Papers.arxiv_2610_24146
