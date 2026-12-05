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
public import Papers.arxiv_2610_24146.RookGraphs

import Papers.arxiv_2610_24146.LowerBound

/-!
# Equality Sufficiency, Rigidity, Boundary Case, and Grid Structure

This module formalizes Section 4.1 (`thm-suff`) and the first half of Section 4.2
(`prop-rigid`, `lem-values`, `def-classes`, `prop-boundary`, `lem-xor`) of Samanta, Deepshikha,
and Das (`arXiv:2610.24146`).

## Main declarations

- `signedEnergy_additiveRookGraph_self`, `signedEnergy_additiveRookGraph`: every signed graph
  switching-isomorphic to an additive rook graph `Rook_N(a, b)` (`N ≥ 1`) attains equality
  `ℰ(Γ) = 2 τ(G)`.
- `coverRatio`, `indepRatio`: vertex cover ratio `d = τ(G) / |V|` and independence ratio
  `e = α(G) / |V|`.
- `adjAbs_diag_eq_two_mul_coverRatio`, `abs_adjAbs_eq_coverRatio_sub_indepRatio`,
  `indepRatio_le_coverRatio`, `two_mul_indepNum_le_card`: rigidity on connected extremal
  graphs (`|V| ≥ 2`).
- `norm_sq_eq_coverRatio_of_gram`, `norm_sq_eq_coverRatio_of_gram_neg`, `adjParts_pair_of_adj`,
  `adjPosPart_eq_adjNegPart_of_not_adj`, `abs_adjPosPart_eq_coverRatio_iff`,
  `abs_adjNegPart_eq_coverRatio_iff`: spectral-part values and Gram vector equalities.
- `approxP`, `approxQ`, `approxP_equivalence`, `approxQ_equivalence`: row and column
  equivalence relations `≈_P` and `≈_Q`.
- `switchingIso_completeEquipartite_two_of_indepRatio_eq_coverRatio`,
  `switchingIso_rook_two_of_indepRatio_eq_coverRatio`: boundary case `α = n / 2`.
- `adj_iff_xor_approx`, `exists_signedGridGraph_of_extremal_lt`: XOR adjacency characterization
  and signed grid graph realization when `α < n / 2`.
-/

public section

namespace Papers.arxiv_2610_24146

open SimpleGraph Matrix
open scoped InnerProductSpace

/-! ### 1. Sufficiency: Additive Rook Graphs Attain Equality -/

section Sufficiency

private lemma posSemidef_mul_transpose_sub_div_ones {V : Type*} [Finite V] {N : ℕ} (hN : 1 ≤ N)
    (M : Matrix V (Fin N) ℝ) (hM : M *ᵥ 1 = 1) :
    (M * Mᵀ - (1 / (N : ℝ)) • Matrix.of fun (_ _ : V) ↦ (1 : ℝ)).PosSemidef := by
  let _ := Fintype.ofFinite V
  let J : Matrix V V ℝ := Matrix.of fun (_ _ : V) ↦ (1 : ℝ)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
    ext u v; simp [Matrix.transpose_apply, Matrix.mul_apply, mul_comm]
  · let y : Fin N → ℝ := Mᵀ *ᵥ x
    have hy_sq : x ⬝ᵥ (M * Mᵀ) *ᵥ x = ∑ i : Fin N, y i ^ 2 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      exact Finset.sum_congr rfl fun i _ ↦ (sq (y i)).symm
    have hsum_eq : ∑ v : V, x v = ∑ i : Fin N, y i := by
      have h1 : (1 : Fin N → ℝ) ⬝ᵥ y = (M *ᵥ 1) ⬝ᵥ x := by
        dsimp only [y]; rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [hM] at h1; simpa [dotProduct] using h1.symm
    have hJx : x ⬝ᵥ ((1 / (N : ℝ)) • J) *ᵥ x = (1 / (N : ℝ)) * (∑ v : V, x v) ^ 2 := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hJ : J *ᵥ x = fun _ ↦ ∑ v : V, x v := by ext u; simp [J, Matrix.mulVec, dotProduct]
      rw [hJ, dotProduct]; simp only [Finset.sum_mul, sq]
    have hcs : (∑ i : Fin N, y i) ^ 2 ≤ (N : ℝ) * ∑ i : Fin N, y i ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq
        (Finset.univ : Finset (Fin N)) (fun _ ↦ (1 : ℝ)) y
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hdiv : (1 / (N : ℝ)) * (∑ i : Fin N, y i) ^ 2 ≤ ∑ i : Fin N, y i ^ 2 := by
      rw [one_div, inv_mul_le_iff₀ hN_pos]; exact hcs
    change 0 ≤ star x ⬝ᵥ (M * Mᵀ - (1 / (N : ℝ)) • J) *ᵥ x
    rw [Matrix.sub_mulVec, dotProduct_sub]; simp only [star_trivial]
    rw [hy_sq, hJx, hsum_eq]; exact sub_nonneg.mpr hdiv

/-- Every additive rook graph `Rook_N(a, b)` with `N ≥ 1` attains `ℰ(Γ) = 2 τ(G)`. -/
theorem signedEnergy_additiveRookGraph_self {N : ℕ} (hN : 1 ≤ N) (a b : Fin N → ℕ) :
    signedEnergy (additiveRookGraph a b) =
      2 * ((additiveRookGraph a b).ground.vertexCoverNum.toNat : ℝ) := by
  apply le_antisymm _ (signedEnergy_ge_two_mul_vertexCoverNum (additiveRookGraph a b))
  let W := additiveMatrix a b
  let J : Matrix (GridVertex W) (GridVertex W) ℝ := Matrix.of fun _ _ ↦ 1
  let P' : Matrix (GridVertex W) (GridVertex W) ℝ :=
    rowIncMatrix W * (rowIncMatrix W)ᵀ - (1 / (N : ℝ)) • J
  let Q' : Matrix (GridVertex W) (GridVertex W) ℝ :=
    colIncMatrix W * (colIncMatrix W)ᵀ - (1 / (N : ℝ)) • J
  have hP' :=
    posSemidef_mul_transpose_sub_div_ones hN (rowIncMatrix W) (rowIncMatrix_mulVec_one W)
  have hQ' :=
    posSemidef_mul_transpose_sub_div_ones hN (colIncMatrix W) (colIncMatrix_mulVec_one W)
  have hPQ : (additiveRookGraph a b).adjMatrix ℝ = P' - Q' := by
    rw [additiveRookGraph_def, signedGridGraph_adjMatrix_eq W]
    dsimp only [P', Q']; rw [sub_sub_sub_cancel_right]
  have hvar := signedEnergy_le_trace_add_trace hPQ hP' hQ'
  have hJtr : J.trace = (Fintype.card (GridVertex W) : ℝ) := by simp [J, Matrix.trace]
  have hRtr : (rowIncMatrix W * (rowIncMatrix W)ᵀ).trace =
      (Fintype.card (GridVertex W) : ℝ) := by
    simp [Matrix.trace, rowIncMatrix_mul_transpose_diag W]
  have hCtr : (colIncMatrix W * (colIncMatrix W)ᵀ).trace =
      (Fintype.card (GridVertex W) : ℝ) := by
    simp [Matrix.trace, colIncMatrix_mul_transpose_diag W]
  have hN_ne : (N : ℝ) ≠ 0 := by positivity
  have hcard : (Fintype.card (GridVertex W) : ℝ) = (N : ℝ) * (rookOrder a b : ℝ) := by
    exact_mod_cast card_gridVertex_additiveMatrix a b
  have hτ : ((additiveRookGraph a b).ground.vertexCoverNum.toNat : ℝ) =
      ((N : ℝ) - 1) * (rookOrder a b : ℝ) := by
    rw [vertexCoverNum_toNat_additiveRookGraph a b, Nat.cast_mul, Nat.cast_sub hN, Nat.cast_one]
  have htrP : P'.trace = ((additiveRookGraph a b).ground.vertexCoverNum.toNat : ℝ) := by
    dsimp only [P']; rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hRtr, hJtr, hcard, hτ]
    field_simp
  have htrQ : Q'.trace = ((additiveRookGraph a b).ground.vertexCoverNum.toNat : ℝ) := by
    dsimp only [Q']; rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hCtr, hJtr, hcard, hτ]
    field_simp
  linarith

/-- Any signed graph switching-isomorphic to an additive rook graph `Rook_N(a, b)` with `N ≥ 1`
attains equality `ℰ(Γ) = 2 τ(G)`. -/
theorem signedEnergy_additiveRookGraph {V : Type*} [Finite V] {S : SignedGraph V} {N : ℕ}
    (hN : 1 ≤ N) {a b : Fin N → ℕ} (h : S.IsSwitchingIso (additiveRookGraph a b)) :
    signedEnergy S = 2 * (S.ground.vertexCoverNum.toNat : ℝ) := by
  rw [signedEnergy_eq_of_isSwitchingIso h]
  obtain ⟨e⟩ := h.ground_nonempty_iso
  rw [vertexCoverNum_toNat_eq_of_iso e]
  exact signedEnergy_additiveRookGraph_self hN a b

end Sufficiency

/-! ### 2. Cover and Independence Ratios and Extremal Rigidity -/

section RatiosAndRigidity

variable {V : Type*}

/-- The vertex cover ratio `τ(G) / |V|` of a finite simple graph. -/
noncomputable def coverRatio [Fintype V] (G : SimpleGraph V) : ℝ :=
  (G.vertexCoverNum.toNat : ℝ) / Fintype.card V

theorem coverRatio_def [Fintype V] (G : SimpleGraph V) :
    coverRatio G = (G.vertexCoverNum.toNat : ℝ) / Fintype.card V := by
  unfold coverRatio
  rfl

/-- The independence ratio `α(G) / |V|` of a finite simple graph. -/
noncomputable def indepRatio [Fintype V] (G : SimpleGraph V) : ℝ :=
  (G.indepNum : ℝ) / Fintype.card V

theorem indepRatio_def [Fintype V] (G : SimpleGraph V) :
    indepRatio G = (G.indepNum : ℝ) / Fintype.card V := by
  unfold indepRatio
  rfl

/-- On any nonempty finite graph, `coverRatio G + indepRatio G = 1`. -/
theorem coverRatio_add_indepRatio [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    coverRatio G + indepRatio G = 1 := by
  rw [coverRatio_def, indepRatio_def, ← add_div]
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : (G.vertexCoverNum.toNat : ℝ) + (G.indepNum : ℝ) = Fintype.card V := by
    exact_mod_cast vertexCoverNum_toNat_add_indepNum G
  rw [hsum, div_self hcard]

/-- On a connected graph with at least two vertices, `0 < coverRatio G`. -/
theorem coverRatio_pos_of_connected [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) :
    0 < coverRatio G := by
  rw [coverRatio_def]
  have hτ : 0 < (G.vertexCoverNum.toNat : ℝ) := by
    exact_mod_cast (one_le_vertexCoverNum_and_indepNum_of_connected hconn hcard).1
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
  exact div_pos hτ hn

/-- On a connected graph with at least two vertices, `0 < indepRatio G`. -/
theorem indepRatio_pos_of_connected [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) :
    0 < indepRatio G := by
  rw [indepRatio_def]
  have hα : 0 < (G.indepNum : ℝ) := by
    exact_mod_cast (one_le_vertexCoverNum_and_indepNum_of_connected hconn hcard).2
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
  exact div_pos hα hn

/-- On a connected graph with at least two vertices, `coverRatio G < 1`. -/
theorem coverRatio_lt_one_of_connected [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) :
    coverRatio G < 1 := by
  have _ := hconn.nonempty
  have hsum := coverRatio_add_indepRatio G
  have he := indepRatio_pos_of_connected hconn hcard
  linarith

/-- On a connected graph with at least two vertices, `indepRatio G < 1`. -/
theorem indepRatio_lt_one_of_connected [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) :
    indepRatio G < 1 := by
  have _ := hconn.nonempty
  have hsum := coverRatio_add_indepRatio G
  have hd := coverRatio_pos_of_connected hconn hcard
  linarith

@[simp]
theorem coverRatio_switchBy [Fintype V] (S : SignedGraph V) (η : V → ℤˣ) :
    coverRatio (S.switchBy η).ground = coverRatio S.ground := by
  rw [S.ground_switchBy η]

@[simp]
theorem indepRatio_switchBy [Fintype V] (S : SignedGraph V) (η : V → ℤˣ) :
    indepRatio (S.switchBy η).ground = indepRatio S.ground := by
  rw [S.ground_switchBy η]

private lemma adjAbs_diag_eq_of_extremal [Fintype V] {S : SignedGraph V}
    (hconn : S.ground.Connected) (hcard : 2 ≤ Fintype.card V)
    (heq : signedEnergy S = 2 * (S.ground.vertexCoverNum.toNat : ℝ)) (u v : V) :
    adjAbs S u u = adjAbs S v v := by
  have hnoiso : ∀ w : V, ∃ z : V, S.ground.Adj w z := by
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    exact fun w ↦ hconn.preconnected.exists_adj_of_nontrivial w
  have hwalk : ∀ {x y : V}, S.ground.Walk x y → adjAbs S x x = adjAbs S y y := by
    intro x y w
    induction w with
    | nil => rfl
    | @cons a b c hab _ ih =>
      have hf := edgeDefect_eq_zero_of_extremal hnoiso heq hab
      exact ((edgeDefect_eq_zero_iff hab).mp hf).1.trans ih
  exact hwalk (hconn u v).some

/-- On a connected extremal signed graph with at least two vertices, every diagonal entry of
`|A(Γ)|` equals `2 * coverRatio S.ground`. -/
theorem adjAbs_diag_eq_two_mul_coverRatio [Fintype V] {S : SignedGraph V}
    (hconn : S.ground.Connected) (hcard : 2 ≤ Fintype.card V)
    (heq : signedEnergy S = 2 * (S.ground.vertexCoverNum.toNat : ℝ)) (v : V) :
    adjAbs S v v = 2 * coverRatio S.ground := by
  have hconst : ∀ u : V, adjAbs S u u = adjAbs S v v :=
    fun u ↦ adjAbs_diag_eq_of_extremal hconn hcard heq u v
  have htr : (adjAbs S).trace = (Fintype.card V : ℝ) * adjAbs S v v := by
    simp only [Matrix.trace, Matrix.diag_apply]
    trans ∑ _u : V, adjAbs S v v
    · exact Finset.sum_congr rfl fun u _ ↦ hconst u
    · simp
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [adjAbs_trace, heq] at htr
  rw [coverRatio_def, mul_div_assoc']
  exact eq_div_of_mul_eq hn (by linarith)

/-- On a connected extremal signed graph with at least two vertices,
`|(|A(Γ)|)_{uv}| = coverRatio S.ground - indepRatio S.ground` on every edge `uv`. -/
theorem abs_adjAbs_eq_coverRatio_sub_indepRatio [Fintype V] {S : SignedGraph V}
    (hconn : S.ground.Connected) (hcard : 2 ≤ Fintype.card V)
    (heq : signedEnergy S = 2 * (S.ground.vertexCoverNum.toNat : ℝ))
    {u v : V} (huv : S.ground.Adj u v) :
    |adjAbs S u v| = coverRatio S.ground - indepRatio S.ground := by
  have hnoiso : ∀ w : V, ∃ z : V, S.ground.Adj w z := by
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    exact fun w ↦ hconn.preconnected.exists_adj_of_nontrivial w
  have hf := edgeDefect_eq_zero_of_extremal hnoiso heq huv
  have h1z := ((edgeDefect_eq_zero_iff huv).mp hf).2
  have hdiag := adjAbs_diag_eq_two_mul_coverRatio hconn hcard heq u
  have _ := hconn.nonempty
  have hsum := coverRatio_add_indepRatio S.ground
  linarith

/-- On a connected extremal signed graph with at least two vertices,
`indepRatio S.ground ≤ coverRatio S.ground`. -/
theorem indepRatio_le_coverRatio [Fintype V] {S : SignedGraph V}
    (hconn : S.ground.Connected) (hcard : 2 ≤ Fintype.card V)
    (heq : signedEnergy S = 2 * (S.ground.vertexCoverNum.toNat : ℝ)) :
    indepRatio S.ground ≤ coverRatio S.ground := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u⟩ := hconn.nonempty
  obtain ⟨v, huv⟩ := hconn.preconnected.exists_adj_of_nontrivial u
  have hdiff := abs_adjAbs_eq_coverRatio_sub_indepRatio hconn hcard heq huv
  have hnonneg : 0 ≤ |adjAbs S u v| := abs_nonneg _
  linarith

/-- On a connected extremal signed graph with at least two vertices, `2 * α(G) ≤ |V|`. -/
theorem two_mul_indepNum_le_card [Fintype V] {S : SignedGraph V}
    (hconn : S.ground.Connected) (hcard : 2 ≤ Fintype.card V)
    (heq : signedEnergy S = 2 * (S.ground.vertexCoverNum.toNat : ℝ)) :
    2 * S.ground.indepNum ≤ Fintype.card V := by
  have hle := indepRatio_le_coverRatio hconn hcard heq
  rw [indepRatio_def, coverRatio_def] at hle
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  have hατ : (S.ground.indepNum : ℝ) ≤ S.ground.vertexCoverNum.toNat :=
    (div_le_div_iff_of_pos_right hn_pos).mp hle
  have hατ_nat : S.ground.indepNum ≤ S.ground.vertexCoverNum.toNat := by exact_mod_cast hατ
  have hgallai := vertexCoverNum_toNat_add_indepNum S.ground
  omega

end RatiosAndRigidity

/-! ### 3. Spectral-Part Values and Equivalence Relations -/

section SpectralValuesAndClasses

variable {V : Type*}

/-- On a connected extremal signed graph with at least two vertices, every diagonal entry of
`A(Γ)₊` equals `coverRatio S.ground`. -/
theorem adjPosPart_diag_eq_coverRatio [Fintype V] {S : SignedGraph V}
    (hconn : S.ground.Connected) (hcard : 2 ≤ Fintype.card V)
    (heq : signedEnergy S = 2 * (S.ground.vertexCoverNum.toNat : ℝ)) (v : V) :
    adjPosPart S v v = coverRatio S.ground := by
  rw [(adjParts_diag S v).1, adjAbs_diag_eq_two_mul_coverRatio hconn hcard heq v]
  ring

/-- On a connected extremal signed graph with at least two vertices, every diagonal entry of
`A(Γ)₋` equals `coverRatio S.ground`. -/
theorem adjNegPart_diag_eq_coverRatio [Fintype V] {S : SignedGraph V}
    (hconn : S.ground.Connected) (hcard : 2 ≤ Fintype.card V)
    (heq : signedEnergy S = 2 * (S.ground.vertexCoverNum.toNat : ℝ)) (v : V) :
    adjNegPart S v v = coverRatio S.ground := by
  rw [(adjParts_diag S v).2, adjAbs_diag_eq_two_mul_coverRatio hconn hcard heq v]
  ring

/-- Every Gram vector `p v` of `A(Γ)₊` on a connected extremal signed graph has squared norm
`coverRatio S.ground`. -/
theorem norm_sq_eq_coverRatio_of_gram [Fintype V] {S : SignedGraph V}
    (hconn : S.ground.Connected) (hcard : 2 ≤ Fintype.card V)
    (heq : signedEnergy S = 2 * (S.ground.vertexCoverNum.toNat : ℝ))
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p : V → E}
    (hp : ∀ u v : V, adjPosPart S u v = ⟪p u, p v⟫_ℝ) (v : V) :
    ‖p v‖ ^ 2 = coverRatio S.ground := by
  rw [← real_inner_self_eq_norm_sq, ← hp v v]
  exact adjPosPart_diag_eq_coverRatio hconn hcard heq v

/-- Every Gram vector `q v` of `A(Γ)₋` on a connected extremal signed graph has squared norm
`coverRatio S.ground`. -/
theorem norm_sq_eq_coverRatio_of_gram_neg [Fintype V] {S : SignedGraph V}
    (hconn : S.ground.Connected) (hcard : 2 ≤ Fintype.card V)
    (heq : signedEnergy S = 2 * (S.ground.vertexCoverNum.toNat : ℝ))
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {q : V → E}
    (hq : ∀ u v : V, adjNegPart S u v = ⟪q u, q v⟫_ℝ) (v : V) :
    ‖q v‖ ^ 2 = coverRatio S.ground := by
  rw [← real_inner_self_eq_norm_sq, ← hq v v]
  exact adjNegPart_diag_eq_coverRatio hconn hcard heq v

/-- On an edge `uv` of a connected extremal signed graph, `(P_{uv}, Q_{uv})` equals either
`(A_{uv} d, -A_{uv} e)` or `(A_{uv} e, -A_{uv} d)`. -/
theorem adjParts_pair_of_adj [Fintype V] {S : SignedGraph V}
    (hconn : S.ground.Connected) (hcard : 2 ≤ Fintype.card V)
    (heq : signedEnergy S = 2 * (S.ground.vertexCoverNum.toNat : ℝ))
    {u v : V} (huv : S.ground.Adj u v) :
    (adjPosPart S u v = S.adjMatrix ℝ u v * coverRatio S.ground ∧
        adjNegPart S u v = -(S.adjMatrix ℝ u v * indepRatio S.ground)) ∨
      (adjPosPart S u v = S.adjMatrix ℝ u v * indepRatio S.ground ∧
        adjNegPart S u v = -(S.adjMatrix ℝ u v * coverRatio S.ground)) := by
  let s := S.adjMatrix ℝ u v
  let d := coverRatio S.ground
  let e := indepRatio S.ground
  have _ := hconn.nonempty
  have hde_sum : d + e = 1 := coverRatio_add_indepRatio S.ground
  have hde_le : e ≤ d := indepRatio_le_coverRatio hconn hcard heq
  have hB_abs : |adjAbs S u v| = d - e :=
    abs_adjAbs_eq_coverRatio_sub_indepRatio hconn hcard heq huv
  have hs_pm : s = 1 ∨ s = -1 := by
    dsimp only [s]
    rw [S.adjMatrix_apply_of_adj ℝ huv]
    rcases Int.units_eq_one_or (S.edgeSign huv) with h | h <;> simp [h]
  have hB_eq : adjAbs S u v = s * (d - e) ∨ adjAbs S u v = -(s * (d - e)) := by
    have h1 := (abs_eq (sub_nonneg.mpr hde_le)).mp hB_abs
    rcases hs_pm with hs | hs <;> rcases h1 with hB | hB
    · left; rw [hs, one_mul]; exact hB
    · right; rw [hs, one_mul]; exact hB
    · right; rw [hs]; linarith
    · left; rw [hs]; linarith
  have hP := adjPosPart_eq_half_abs_add S u v
  have hQ := adjNegPart_eq_half_abs_sub S u v
  change adjPosPart S u v = (adjAbs S u v + s) / 2 at hP
  change adjNegPart S u v = (adjAbs S u v - s) / 2 at hQ
  rcases hB_eq with hB | hB
  · left
    refine ⟨?_, ?_⟩
    · rw [hP, hB]; linear_combination -(s / 2) * hde_sum
    · rw [hQ, hB]; linear_combination (s / 2) * hde_sum
  · right
    refine ⟨?_, ?_⟩
    · rw [hP, hB]; linear_combination -(s / 2) * hde_sum
    · rw [hQ, hB]; linear_combination (s / 2) * hde_sum

/-- On any non-adjacent pair `u, v` (including `u = v`), `A(Γ)₊ u v = A(Γ)₋ u v`. -/
theorem adjPosPart_eq_adjNegPart_of_not_adj [Finite V] {S : SignedGraph V} {u v : V}
    (huv : ¬ S.ground.Adj u v) :
    adjPosPart S u v = adjNegPart S u v :=
  (adjParts_of_not_adj S huv).1.trans (adjParts_of_not_adj S huv).2.symm

/-- Characterization of `|P_{uv}| = coverRatio S.ground` via Gram vectors `p u = ± p v`. -/
theorem abs_adjPosPart_eq_coverRatio_iff [Fintype V] {S : SignedGraph V}
    (hconn : S.ground.Connected) (hcard : 2 ≤ Fintype.card V)
    (heq : signedEnergy S = 2 * (S.ground.vertexCoverNum.toNat : ℝ))
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p : V → E}
    (hp : ∀ u v : V, adjPosPart S u v = ⟪p u, p v⟫_ℝ) (u v : V) :
    |adjPosPart S u v| = coverRatio S.ground ↔ p u = p v ∨ p u = -p v := by
  have hd_pos : 0 < coverRatio S.ground := coverRatio_pos_of_connected hconn hcard
  let r := Real.sqrt (coverRatio S.ground)
  have hr_sq : r ^ 2 = coverRatio S.ground := Real.sq_sqrt hd_pos.le
  have hnorm : ∀ w : V, ‖p w‖ = r := fun w ↦ by
    rw [← Real.sqrt_sq (norm_nonneg (p w)),
      norm_sq_eq_coverRatio_of_gram hconn hcard heq hp w]
  rw [hp u v, ← hr_sq]
  exact abs_inner_eq_sq_iff (hnorm u) (hnorm v)

/-- Characterization of `|Q_{uv}| = coverRatio S.ground` via Gram vectors `q u = ± q v`. -/
theorem abs_adjNegPart_eq_coverRatio_iff [Fintype V] {S : SignedGraph V}
    (hconn : S.ground.Connected) (hcard : 2 ≤ Fintype.card V)
    (heq : signedEnergy S = 2 * (S.ground.vertexCoverNum.toNat : ℝ))
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {q : V → E}
    (hq : ∀ u v : V, adjNegPart S u v = ⟪q u, q v⟫_ℝ) (u v : V) :
    |adjNegPart S u v| = coverRatio S.ground ↔ q u = q v ∨ q u = -q v := by
  have hd_pos : 0 < coverRatio S.ground := coverRatio_pos_of_connected hconn hcard
  let r := Real.sqrt (coverRatio S.ground)
  have hr_sq : r ^ 2 = coverRatio S.ground := Real.sq_sqrt hd_pos.le
  have hnorm : ∀ w : V, ‖q w‖ = r := fun w ↦ by
    rw [← Real.sqrt_sq (norm_nonneg (q w)),
      norm_sq_eq_coverRatio_of_gram_neg hconn hcard heq hq w]
  rw [hq u v, ← hr_sq]
  exact abs_inner_eq_sq_iff (hnorm u) (hnorm v)

/-- Row equivalence relation `u ≈_P v` defined by `|(A(Γ)₊)_{uv}| = coverRatio S.ground`. -/
def approxP [Fintype V] (S : SignedGraph V) (u v : V) : Prop :=
  |adjPosPart S u v| = coverRatio S.ground

theorem approxP_def [Fintype V] (S : SignedGraph V) (u v : V) :
    approxP S u v ↔ |adjPosPart S u v| = coverRatio S.ground := by
  unfold approxP
  rfl

/-- Column equivalence relation `u ≈_Q v` defined by `|(A(Γ)₋)_{uv}| = coverRatio S.ground`. -/
def approxQ [Fintype V] (S : SignedGraph V) (u v : V) : Prop :=
  |adjNegPart S u v| = coverRatio S.ground

theorem approxQ_def [Fintype V] (S : SignedGraph V) (u v : V) :
    approxQ S u v ↔ |adjNegPart S u v| = coverRatio S.ground := by
  unfold approxQ
  rfl

private lemma abs_units_cast_real (x : ℤˣ) : |(x : ℝ)| = 1 := by
  rcases Int.units_eq_one_or x with h | h <;> simp [h]

@[simp]
theorem approxP_switchBy_iff [Fintype V] (S : SignedGraph V) (η : V → ℤˣ) (u v : V) :
    approxP (S.switchBy η) u v ↔ approxP S u v := by
  classical
  rw [approxP_def, approxP_def, coverRatio_switchBy]
  have huv := congrArg (fun M : Matrix V V ℝ ↦ M u v) (adjSwitchBy_parts S η).1
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at huv
  rw [huv, abs_mul, abs_mul, abs_units_cast_real, abs_units_cast_real, one_mul, mul_one]

@[simp]
theorem approxQ_switchBy_iff [Fintype V] (S : SignedGraph V) (η : V → ℤˣ) (u v : V) :
    approxQ (S.switchBy η) u v ↔ approxQ S u v := by
  classical
  rw [approxQ_def, approxQ_def, coverRatio_switchBy]
  have huv := congrArg (fun M : Matrix V V ℝ ↦ M u v) (adjSwitchBy_parts S η).2.1
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at huv
  rw [huv, abs_mul, abs_mul, abs_units_cast_real, abs_units_cast_real, one_mul, mul_one]

/-- Gram-vector characterization of `approxP S u v`. -/
theorem approxP_iff_gram [Fintype V] {S : SignedGraph V}
    (hconn : S.ground.Connected) (hcard : 2 ≤ Fintype.card V)
    (heq : signedEnergy S = 2 * (S.ground.vertexCoverNum.toNat : ℝ))
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p : V → E}
    (hp : ∀ u v : V, adjPosPart S u v = ⟪p u, p v⟫_ℝ) (u v : V) :
    approxP S u v ↔ p u = p v ∨ p u = -p v := by
  rw [approxP_def]
  exact abs_adjPosPart_eq_coverRatio_iff hconn hcard heq hp u v

/-- Gram-vector characterization of `approxQ S u v`. -/
theorem approxQ_iff_gram [Fintype V] {S : SignedGraph V}
    (hconn : S.ground.Connected) (hcard : 2 ≤ Fintype.card V)
    (heq : signedEnergy S = 2 * (S.ground.vertexCoverNum.toNat : ℝ))
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {q : V → E}
    (hq : ∀ u v : V, adjNegPart S u v = ⟪q u, q v⟫_ℝ) (u v : V) :
    approxQ S u v ↔ q u = q v ∨ q u = -q v := by
  rw [approxQ_def]
  exact abs_adjNegPart_eq_coverRatio_iff hconn hcard heq hq u v

private lemma eq_or_eq_neg_equivalence {E : Type*} [AddCommGroup E] (f : V → E) :
    Equivalence (fun u v : V ↦ f u = f v ∨ f u = -f v) := by
  refine ⟨fun _ ↦ Or.inl rfl, ?_, ?_⟩
  · rintro u v (h | h)
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h, neg_neg])
  · rintro u v w (h1 | h1) (h2 | h2)
    · exact Or.inl (h1.trans h2)
    · exact Or.inr (h1.trans h2)
    · exact Or.inr (h1.trans (congrArg Neg.neg h2))
    · exact Or.inl (h1.trans (by rw [h2, neg_neg]))

/-- `approxP S` is an equivalence relation on `V`. -/
theorem approxP_equivalence [Fintype V] {S : SignedGraph V}
    (hconn : S.ground.Connected) (hcard : 2 ≤ Fintype.card V)
    (heq : signedEnergy S = 2 * (S.ground.vertexCoverNum.toNat : ℝ)) :
    Equivalence (approxP S) := by
  obtain ⟨p, hp⟩ := exists_gram_of_posSemidef (adjPosPart_posSemidef S)
  have hiff : ∀ u v, approxP S u v ↔ p u = p v ∨ p u = -p v :=
    approxP_iff_gram hconn hcard heq hp
  have heqv := eq_or_eq_neg_equivalence p
  exact ⟨fun u ↦ (hiff u u).mpr (heqv.refl u),
    fun h ↦ (hiff _ _).mpr (heqv.symm ((hiff _ _).mp h)),
    fun h1 h2 ↦ (hiff _ _).mpr (heqv.trans ((hiff _ _).mp h1) ((hiff _ _).mp h2))⟩

/-- `approxQ S` is an equivalence relation on `V`. -/
theorem approxQ_equivalence [Fintype V] {S : SignedGraph V}
    (hconn : S.ground.Connected) (hcard : 2 ≤ Fintype.card V)
    (heq : signedEnergy S = 2 * (S.ground.vertexCoverNum.toNat : ℝ)) :
    Equivalence (approxQ S) := by
  obtain ⟨q, hq⟩ := exists_gram_of_posSemidef (adjNegPart_posSemidef S)
  have hiff : ∀ u v, approxQ S u v ↔ q u = q v ∨ q u = -q v :=
    approxQ_iff_gram hconn hcard heq hq
  have heqv := eq_or_eq_neg_equivalence q
  exact ⟨fun u ↦ (hiff u u).mpr (heqv.refl u),
    fun h ↦ (hiff _ _).mpr (heqv.symm ((hiff _ _).mp h)),
    fun h1 h2 ↦ (hiff _ _).mpr (heqv.trans ((hiff _ _).mp h1) ((hiff _ _).mp h2))⟩

/-- Reflexivity of `approxP S` on connected extremal graphs. -/
theorem approxP_self [Fintype V] {S : SignedGraph V}
    (hconn : S.ground.Connected) (hcard : 2 ≤ Fintype.card V)
    (heq : signedEnergy S = 2 * (S.ground.vertexCoverNum.toNat : ℝ)) (v : V) :
    approxP S v v :=
  (approxP_equivalence hconn hcard heq).refl v

/-- Reflexivity of `approxQ S` on connected extremal graphs. -/
theorem approxQ_self [Fintype V] {S : SignedGraph V}
    (hconn : S.ground.Connected) (hcard : 2 ≤ Fintype.card V)
    (heq : signedEnergy S = 2 * (S.ground.vertexCoverNum.toNat : ℝ)) (v : V) :
    approxQ S v v :=
  (approxQ_equivalence hconn hcard heq).refl v

end SpectralValuesAndClasses

/-! ### 4. Boundary Case `α = n / 2` -/

section BoundaryCase

variable {V : Type*}

/-- In the boundary case `indepRatio S.ground = coverRatio S.ground`, `S` is
switching-isomorphic to the all-positive complete bipartite graph `K_{a, a}` with
`|V| = 2 * a` and `a ≥ 1`. -/
theorem switchingIso_completeEquipartite_two_of_indepRatio_eq_coverRatio [Fintype V]
    {S : SignedGraph V} (hconn : S.ground.Connected) (hcard : 2 ≤ Fintype.card V)
    (heq : signedEnergy S = 2 * (S.ground.vertexCoverNum.toNat : ℝ))
    (hde : indepRatio S.ground = coverRatio S.ground) :
    ∃ a : ℕ, 1 ≤ a ∧ Fintype.card V = 2 * a ∧
      S.IsSwitchingIso (SimpleGraph.completeEquipartiteGraph 2 a).toAllPos := by
  classical
  have _ := hconn.nonempty
  have hsum := coverRatio_add_indepRatio S.ground
  have hd_val : coverRatio S.ground = 1 / 2 := by linarith
  have he_val : indepRatio S.ground = 1 / 2 := by linarith
  have hadj_P : ∀ ⦃u v : V⦄, S.ground.Adj u v → approxP S u v := by
    intro u v huv
    rw [approxP_def]
    have hs_abs : |S.adjMatrix ℝ u v| = 1 := by
      rw [S.adjMatrix_apply_of_adj ℝ huv]
      rcases Int.units_eq_one_or (S.edgeSign huv) with h | h <;> simp [h]
    rcases adjParts_pair_of_adj hconn hcard heq huv with ⟨hP, _⟩ | ⟨hP, _⟩
    · rw [hP, abs_mul, hs_abs, one_mul, abs_of_pos (coverRatio_pos_of_connected hconn hcard)]
    · rw [hP, ← hde, abs_mul, hs_abs, one_mul,
        abs_of_pos (indepRatio_pos_of_connected hconn hcard), hde]
  have hall_P : ∀ u v : V, approxP S u v := by
    have heqv := approxP_equivalence hconn hcard heq
    have hwalk : ∀ {x y : V}, S.ground.Walk x y → approxP S x y := by
      intro x y w
      induction w with
      | nil => exact heqv.refl _
      | @cons x z y hxz _ ih => exact heqv.trans (hadj_P hxz) ih
    intro u v
    exact hwalk (hconn u v).some
  obtain ⟨w⟩ := hconn.nonempty
  obtain ⟨p, hp⟩ := exists_gram_of_posSemidef (adjPosPart_posSemidef S)
  let η : V → ℤˣ := fun v ↦ if p v = p w then 1 else -1
  have hηp : ∀ v : V, (η v : ℝ) • p v = p w := by
    intro v
    have hv := (approxP_iff_gram hconn hcard heq hp v w).mp (hall_P v w)
    by_cases hvw : p v = p w
    · simp [η, hvw]
    · have hneg : p v = -p w := hv.resolve_left hvw
      have hηv : η v = -1 := ite_eq_right_iff.mpr fun h ↦ False.elim (hvw h)
      rw [hηv, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, hneg]
      simp
  let S' := S.switchBy η
  have hconn' : S'.ground.Connected := by rwa [S.ground_switchBy η]
  have heq' : signedEnergy S' = 2 * (S'.ground.vertexCoverNum.toNat : ℝ) := by
    rwa [S.ground_switchBy η, signedEnergy_switchBy S η]
  have hd' : coverRatio S'.ground = 1 / 2 := by simpa [S'] using hd_val
  have hP'_entry : ∀ u v : V, adjPosPart S' u v = 1 / 2 := by
    intro u v
    have hpart := (adjSwitchBy_parts S η).1
    have huv : adjPosPart S' u v = (η u : ℝ) * adjPosPart S u v * (η v : ℝ) := by
      have h := congrArg (fun M : Matrix V V ℝ ↦ M u v) hpart
      simpa [S'] using h
    rw [huv, hp u v]
    have hinner : (η u : ℝ) * ⟪p u, p v⟫_ℝ * (η v : ℝ) =
        ⟪(η u : ℝ) • p u, (η v : ℝ) • p v⟫_ℝ := by
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      ring
    rw [hinner, hηp u, hηp v, real_inner_self_eq_norm_sq,
      norm_sq_eq_coverRatio_of_gram hconn hcard heq hp w, hd_val]
  obtain ⟨q', hq'⟩ := exists_gram_of_posSemidef (adjNegPart_posSemidef S')
  have hq'_sq : ∀ v : V, ‖q' v‖ ^ 2 = 1 / 2 := fun v ↦ by
    rw [norm_sq_eq_coverRatio_of_gram_neg hconn' hcard heq' hq' v, hd']
  have hq'_norm : ∀ v : V, ‖q' v‖ = Real.sqrt (1 / 2) := fun v ↦ by
    rw [← Real.sqrt_sq (norm_nonneg (q' v)), hq'_sq v]
  have hq'_ne : q' w ≠ 0 := by
    intro h0
    have h := hq'_sq w
    rw [h0, norm_zero, zero_pow two_ne_zero] at h
    norm_num at h
  have hQ'_bound : ∀ u v : V, |adjNegPart S' u v| ≤ 1 / 2 := by
    intro u v
    rw [hq' u v]
    calc |⟪q' u, q' v⟫_ℝ| ≤ ‖q' u‖ * ‖q' v‖ := abs_real_inner_le_norm (q' u) (q' v)
      _ = Real.sqrt (1 / 2) * Real.sqrt (1 / 2) := by rw [hq'_norm u, hq'_norm v]
      _ = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  have hA'_eq : ∀ u v : V, S'.adjMatrix ℝ u v = 1 / 2 - adjNegPart S' u v := by
    intro u v
    have hA := congrArg (fun M : Matrix V V ℝ ↦ M u v)
      (adjMatrix_eq_adjPosPart_sub_adjNegPart S')
    rw [Matrix.sub_apply, hP'_entry u v] at hA
    exact hA
  have hS'_pos : ∀ ⦃u v : V⦄ (h : S'.ground.Adj u v),
      S'.edgeSign h = 1 ∧ q' u = -q' v := by
    intro u v h
    have hle : |adjNegPart S' u v| ≤ 1 / 2 := hQ'_bound u v
    have hbd := abs_le.mp hle
    have hA := hA'_eq u v
    rw [S'.adjMatrix_apply_of_adj ℝ h] at hA
    have hs_pos : S'.edgeSign h = 1 := by
      rcases Int.units_eq_one_or (S'.edgeSign h) with hs | hs
      · exact hs
      · exfalso
        rw [hs, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hA
        linarith [hbd.1, hbd.2]
    have hQval : adjNegPart S' u v = -(Real.sqrt (1 / 2) ^ 2) := by
      rw [hs_pos, Units.val_one, Int.cast_one] at hA
      rw [Real.sq_sqrt (by norm_num)]
      linarith
    rw [hq' u v] at hQval
    exact ⟨hs_pos, (inner_eq_neg_sq_iff_eq_neg (hq'_norm u) (hq'_norm v)).mp hQval⟩
  have hS'_notAdj : ∀ {u v : V}, ¬ S'.ground.Adj u v → q' u = q' v := by
    intro u v h
    have hA := hA'_eq u v
    rw [S'.adjMatrix_apply_of_not_adj ℝ h] at hA
    have hQval : adjNegPart S' u v = Real.sqrt (1 / 2) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      linarith
    rw [hq' u v] at hQval
    exact (inner_eq_sq_iff_eq (hq'_norm u) (hq'_norm v)).mp hQval
  have hq'_dich : ∀ v : V, q' v = q' w ∨ q' v = -q' w := by
    intro v
    by_cases hadj : S'.ground.Adj v w
    · exact Or.inr (hS'_pos hadj).2
    · exact Or.inl (hS'_notAdj hadj)
  have hne_neg : q' w ≠ -q' w := fun h ↦ hq'_ne (by
    have h2 : (2 : ℝ) • q' w = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num))
  let X : Finset V := Finset.univ.filter fun v : V ↦ q' v = q' w
  let Y : Finset V := Finset.univ.filter fun v : V ↦ q' v = -q' w
  have hX_ind : S'.ground.IsIndepSet (X : Set V) := by
    intro u hu v hv _ hadj
    simp only [X, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
    have hneg := (hS'_pos hadj).2
    rw [hu, hv] at hneg
    exact hne_neg hneg
  have hY_ind : S'.ground.IsIndepSet (Y : Set V) := by
    intro u hu v hv _ hadj
    simp only [Y, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
    have hneg := (hS'_pos hadj).2
    rw [hu, hv, neg_neg] at hneg
    exact hne_neg hneg.symm
  have hdisj : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro v hvX hvY
    simp only [X, Y, Finset.mem_filter, Finset.mem_univ, true_and] at hvX hvY
    exact hne_neg (hvX.symm.trans hvY)
  have hunion : X ∪ Y = Finset.univ := by
    ext v
    simp only [X, Y, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hq'_dich v
  have hcard_sum : X.card + Y.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hα_card : 2 * S'.ground.indepNum = Fintype.card V := by
    rw [S.ground_switchBy η]
    have h2 : (S.ground.indepNum : ℝ) / Fintype.card V = 1 / 2 := by rwa [← indepRatio_def]
    have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : 2 * (S.ground.indepNum : ℝ) = Fintype.card V := by
      field_simp [hn] at h2; linarith
    exact_mod_cast hmul
  have hX_le : X.card ≤ S'.ground.indepNum := hX_ind.card_le_indepNum
  have hY_le : Y.card ≤ S'.ground.indepNum := hY_ind.card_le_indepNum
  have hX_card : X.card = S'.ground.indepNum := by omega
  have hY_card : Y.card = S'.ground.indepNum := by omega
  let a : ℕ := S'.ground.indepNum
  have ha_pos : 1 ≤ a := by dsimp only [a]; omega
  have ha_card : Fintype.card V = 2 * a := hα_card.symm
  let eX : ↥X ≃ Fin a := Fintype.equivFinOfCardEq (by simp [a, hX_card])
  let eY : ↥Y ≃ Fin a := Fintype.equivFinOfCardEq (by simp [a, hY_card])
  let eV : V ≃ Fin 2 × Fin a :=
    { toFun := fun v ↦
        if h : v ∈ X then (0, eX ⟨v, h⟩)
        else (1, eY ⟨v, (Finset.mem_union.mp (hunion ▸ Finset.mem_univ v)).resolve_left h⟩)
      invFun := fun p ↦ if p.1 = 0 then (eX.symm p.2).1 else (eY.symm p.2).1
      left_inv := fun v ↦ by by_cases hv : v ∈ X <;> simp [hv]
      right_inv := fun ⟨i, k⟩ ↦ by
        fin_cases i
        · simp [(eX.symm k).2]
        · have hx : (eY.symm k).1 ∉ X := Finset.disjoint_right.mp hdisj (eY.symm k).2
          simp [hx] }
  have hadj_iff : ∀ u v : V, S'.ground.Adj u v ↔
      (SimpleGraph.completeEquipartiteGraph 2 a).Adj (eV u) (eV v) := by
    intro u v
    rw [SimpleGraph.completeEquipartiteGraph_adj]
    have hnot_adj_diff : ∀ {x y : V}, q' x = q' w → q' y = -q' w → S'.ground.Adj x y := by
      intro x y hx hy
      by_contra hn
      have heqv := hS'_notAdj hn
      rw [hx, hy] at heqv
      exact hne_neg heqv
    by_cases hu : u ∈ X <;> by_cases hv : v ∈ X
    · have hadj : ¬ S'.ground.Adj u v := fun h ↦ hX_ind hu hv h.ne h
      simp [eV, hu, hv, hadj]
    · have hvY : v ∈ Y := (Finset.mem_union.mp (hunion ▸ Finset.mem_univ v)).resolve_left hv
      have hadj : S'.ground.Adj u v :=
        hnot_adj_diff (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hvY).2
      simp [eV, hu, hv, hadj]
    · have huY : u ∈ Y := (Finset.mem_union.mp (hunion ▸ Finset.mem_univ u)).resolve_left hu
      have hadj : S'.ground.Adj u v :=
        (hnot_adj_diff (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp huY).2).symm
      simp [eV, hu, hv, hadj]
    · have huY : u ∈ Y := (Finset.mem_union.mp (hunion ▸ Finset.mem_univ u)).resolve_left hu
      have hvY : v ∈ Y := (Finset.mem_union.mp (hunion ▸ Finset.mem_univ v)).resolve_left hv
      have hadj : ¬ S'.ground.Adj u v := fun h ↦ hY_ind huY hvY h.ne h
      simp [eV, hu, hv, hadj]
  let φ : SignedGraph.SignedIso S' (SimpleGraph.completeEquipartiteGraph 2 a).toAllPos :=
    { toIso :=
        { toEquiv := eV
          map_rel_iff' := fun {u v} ↦ by
            rw [SignedGraph.ground_toAllPos]
            exact (hadj_iff u v).symm }
      map_edgeSign' := fun {u v} h ↦ by
        rw [(hS'_pos h).1, ← SignedGraph.edgeSign_toAllPos
          (SimpleGraph.completeEquipartiteGraph 2 a) ((hadj_iff u v).mp h)] }
  refine ⟨a, ha_pos, ha_card, ?_⟩
  exact (S.isSwitchingEquiv_of_switchBy η).isSwitchingIso.trans
    (SignedGraph.IsSignedIso.isSwitchingIso ⟨φ⟩)

/-- In the boundary case `indepRatio S.ground = coverRatio S.ground`, `S` is
switching-isomorphic to `Rook_2((a, 0), (0, 0))` with `|V| = 2 * a` and `a ≥ 1`. -/
theorem switchingIso_rook_two_of_indepRatio_eq_coverRatio [Fintype V]
    {S : SignedGraph V} (hconn : S.ground.Connected) (hcard : 2 ≤ Fintype.card V)
    (heq : signedEnergy S = 2 * (S.ground.vertexCoverNum.toNat : ℝ))
    (hde : indepRatio S.ground = coverRatio S.ground) :
    ∃ a : ℕ, 1 ≤ a ∧ Fintype.card V = 2 * a ∧
      S.IsSwitchingIso (additiveRookGraph ![a, 0] ![0, 0]) := by
  obtain ⟨a, ha_pos, ha_card, hiso⟩ :=
    switchingIso_completeEquipartite_two_of_indepRatio_eq_coverRatio hconn hcard heq hde
  have ha_fn : (fun i : Fin 2 ↦ if i.1 = 0 then a else 0) = ![a, 0] := by
    funext i; fin_cases i <;> rfl
  have hb_fn : (0 : Fin 2 → ℕ) = ![0, 0] := by
    funext i; fin_cases i <;> rfl
  have hrook := ex_members_completeEquipartite_pos_switchingIso (by omega : 1 ≤ 2) a
  rw [ha_fn, hb_fn] at hrook
  exact ⟨a, ha_pos, ha_card, hiso.trans hrook⟩

end BoundaryCase

/-! ### 5. Strict Case `α < n / 2`: XOR Adjacency and Signed Grid Structure -/

section StrictCaseXor

variable {V : Type*}

/-- When `indepRatio S.ground < coverRatio S.ground`, vertices `u` and `v` are adjacent if and
only if exactly one of `approxP S u v` and `approxQ S u v` holds. -/
theorem adj_iff_xor_approx [Fintype V] {S : SignedGraph V}
    (hconn : S.ground.Connected) (hcard : 2 ≤ Fintype.card V)
    (heq : signedEnergy S = 2 * (S.ground.vertexCoverNum.toNat : ℝ))
    (hlt : indepRatio S.ground < coverRatio S.ground) {u v : V} :
    S.ground.Adj u v ↔ Xor (approxP S u v) (approxQ S u v) := by
  constructor
  · intro hadj
    have hs_abs : |S.adjMatrix ℝ u v| = 1 := by
      rw [S.adjMatrix_apply_of_adj ℝ hadj]
      rcases Int.units_eq_one_or (S.edgeSign hadj) with h | h <;> simp [h]
    have hd_pos : 0 < coverRatio S.ground := coverRatio_pos_of_connected hconn hcard
    have he_pos : 0 < indepRatio S.ground := indepRatio_pos_of_connected hconn hcard
    rcases adjParts_pair_of_adj hconn hcard heq hadj with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
    · left
      refine ⟨?_, ?_⟩
      · rw [approxP_def, hP, abs_mul, hs_abs, one_mul, abs_of_pos hd_pos]
      · rw [approxQ_def, hQ, abs_neg, abs_mul, hs_abs, one_mul, abs_of_pos he_pos]
        exact hlt.ne
    · right
      refine ⟨?_, ?_⟩
      · rw [approxQ_def, hQ, abs_neg, abs_mul, hs_abs, one_mul, abs_of_pos hd_pos]
      · rw [approxP_def, hP, abs_mul, hs_abs, one_mul, abs_of_pos he_pos]
        exact hlt.ne
  · intro hxor
    by_contra hnadj
    have hPQ : adjPosPart S u v = adjNegPart S u v := adjPosPart_eq_adjNegPart_of_not_adj hnadj
    have hiff : approxP S u v ↔ approxQ S u v := by
      rw [approxP_def, approxQ_def, hPQ]
    rcases hxor with ⟨hP, hnQ⟩ | ⟨hQ, hnP⟩
    · exact hnQ (hiff.mp hP)
    · exact hnP (hiff.mpr hQ)

/-- When `indepRatio S.ground < coverRatio S.ground`, the ground graph of `S` is isomorphic to
that of a signed grid graph `Γ[W]` whose rows and columns index the `approxP` and `approxQ`
classes, with no zero rows or columns and a connected cell graph. -/
theorem exists_signedGridGraph_of_extremal_lt [Fintype V] {S : SignedGraph V}
    (hconn : S.ground.Connected) (hcard : 2 ≤ Fintype.card V)
    (heq : signedEnergy S = 2 * (S.ground.vertexCoverNum.toNat : ℝ))
    (hlt : indepRatio S.ground < coverRatio S.ground) :
    ∃ (s t : ℕ) (W : Matrix (Fin s) (Fin t) ℕ)
      (e : S.ground ≃g (signedGridGraph W).ground),
      (∀ u v : V, (e u).1.1 = (e v).1.1 ↔ approxP S u v) ∧
      (∀ u v : V, (e u).1.2 = (e v).1.2 ↔ approxQ S u v) ∧
      (∀ i : Fin s, ∃ j : Fin t, 0 < W i j) ∧
      (∀ j : Fin t, ∃ i : Fin s, 0 < W i j) ∧
      (cellGraph W).Connected := by
  classical
  let setP : Setoid V := ⟨approxP S, approxP_equivalence hconn hcard heq⟩
  let setQ : Setoid V := ⟨approxQ S, approxQ_equivalence hconn hcard heq⟩
  let _ : Fintype (Quotient setP) := @Quotient.fintype V inferInstance setP (Classical.decRel _)
  let _ : Fintype (Quotient setQ) := @Quotient.fintype V inferInstance setQ (Classical.decRel _)
  let s := Fintype.card (Quotient setP)
  let t := Fintype.card (Quotient setQ)
  let eP := Fintype.equivFin (Quotient setP)
  let eQ := Fintype.equivFin (Quotient setQ)
  let r : V → Fin s := fun v ↦ eP (Quotient.mk setP v)
  let c : V → Fin t := fun v ↦ eQ (Quotient.mk setQ v)
  have hr_iff : ∀ u v : V, r u = r v ↔ approxP S u v := fun u v ↦ by
    dsimp only [r]; rw [eP.injective.eq_iff, Quotient.eq (r := setP)]; rfl
  have hc_iff : ∀ u v : V, c u = c v ↔ approxQ S u v := fun u v ↦ by
    dsimp only [c]; rw [eQ.injective.eq_iff, Quotient.eq (r := setQ)]; rfl
  let cell (i : Fin s) (j : Fin t) : Finset V := Finset.univ.filter fun v : V ↦ r v = i ∧ c v = j
  let W : Matrix (Fin s) (Fin t) ℕ := Matrix.of fun i j ↦ (cell i j).card
  let f : ∀ i j, ↥(cell i j) ≃ Fin (W i j) :=
    fun i j ↦ Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; simp [W])
  have hcast : ∀ (v : V) (i : Fin s) (j : Fin t) (hi : r v = i) (hj : c v = j)
      (hv : v ∈ cell (r v) (c v)) (hv' : v ∈ cell i j),
      (⟨(r v, c v), f (r v) (c v) ⟨v, hv⟩⟩ : GridVertex W) = ⟨(i, j), f i j ⟨v, hv'⟩⟩ := by
    intro v i j hi hj hv hv'; subst hi; subst hj; rfl
  let eV : V ≃ GridVertex W :=
    { toFun := fun v ↦ ⟨(r v, c v), f (r v) (c v) ⟨v, by simp [cell]⟩⟩
      invFun := fun p ↦ ((f p.1.1 p.1.2).symm p.2).1
      left_inv := fun v ↦ by
        change ((f (r v) (c v)).symm (f (r v) (c v) ⟨v, by simp [cell]⟩)).1 = v
        rw [(f (r v) (c v)).symm_apply_apply]
      right_inv := fun ⟨⟨i, j⟩, k⟩ ↦ by
        dsimp only
        let u := ((f i j).symm k).1
        have hu_mem : u ∈ cell i j := ((f i j).symm k).2
        have hru : r u = i := (Finset.mem_filter.mp hu_mem).2.1
        have hcu : c u = j := (Finset.mem_filter.mp hu_mem).2.2
        rw [hcast u i j hru hcu (by simp [cell]) hu_mem]
        have hu_sub : (⟨u, hu_mem⟩ : ↥(cell i j)) = (f i j).symm k := Subtype.ext rfl
        rw [hu_sub, (f i j).apply_symm_apply] }
  let e : S.ground ≃g (signedGridGraph W).ground :=
    { toEquiv := eV
      map_rel_iff' := fun {u v} ↦ by
        dsimp only [Equiv.coe_fn_mk, eV]; rw [signedGridGraph_ground_adj_iff W]
        change Xor (r u = r v) (c u = c v) ↔ S.ground.Adj u v
        rw [hr_iff u v, hc_iff u v]
        exact (adj_iff_xor_approx hconn hcard heq hlt).symm }
  have hrow : ∀ i : Fin s, ∃ j : Fin t, 0 < W i j := fun i ↦ by
    obtain ⟨v, hv⟩ := (eP.surjective.comp Quotient.mk_surjective) i
    exact ⟨c v, Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv, rfl⟩⟩⟩
  have hcol : ∀ j : Fin t, ∃ i : Fin s, 0 < W i j := fun j ↦ by
    obtain ⟨v, hv⟩ := (eQ.surjective.comp Quotient.mk_surjective) j
    exact ⟨r v, Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl, hv⟩⟩⟩
  refine ⟨s, t, W, e, hr_iff, hc_iff, hrow, hcol,
    cellGraph_connected_of_signedGridGraph_connected W
      ((SimpleGraph.Iso.connected_iff e).mp hconn)⟩

end StrictCaseXor

end Papers.arxiv_2610_24146
