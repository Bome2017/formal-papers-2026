module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Proving a conjecture
   concerning chromatic number, size and least eigenvalue", arXiv:2608.03271,
   https://arxiv.org/abs/2608.03271. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03271.AlgebraicReduction
public import Papers.arxiv_2608_03271.Defs
public import PaperLib.Combinatorics.SpectralGraph.LeastEigenvalue
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Sum

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic

/-!
# Case 1 (`ω(G) = χ`) for `arXiv:2608.03271`

This module formalizes Case 1 (`ω(G) = χ`, `χ ≥ 3`) of the proof of Theorem 1 in
`proofte.tex`:

1. **Clique edge count and `s = 0` characterization**: every graph containing a `χ`-clique has at
   least `C(χ, 2)` edges, with equality iff `G ≃g K_χ ⊕g (n - χ)K_1`, where `λ(G)^2 = 1 = U_χ(0)`.
2. **Upper bound on `-λ(G)` when `s ≥ 1`**: decomposing `A(G) + τ I = J_C + (D + M)` and showing
   `D + M` is positive semidefinite via the bipartite edge-cut quadratic form and Cauchy–Schwarz,
   ruling out `-λ(G) = τ` by `∑_{v ∈ C} x_v = 0`.
3. **Small `s` regime (`1 ≤ s ≤ A_χ`)**: proving `τ^2 ≤ U_χ(s)`, hence `λ(G)^2 < U_χ(s)`.
4. **Large `s` regime (`s > A_χ`)**: bounding internal clique edges across the eigenvector cut
   `(X, Xᶜ)` below by `⌊(χ - 1)^2 / 4⌋`, showing `R_χ ≤ A_χ`, and proving
   `s + C(χ, 2) - ⌊(χ - 1)^2 / 4⌋ < U_χ(s)` for `s > R_χ`.
5. **Assembly (`clique_case_bound_and_eq`)**: combining `s = 0` and `s ≥ 1` into `λ(G)^2 ≤ U_χ(s)`
   and the exact equality characterization when `ω(G) = χ ≥ 3`.

## Main declarations

- `Papers.arxiv_2608_03271.choose_two_le_card_edgeFinset_of_isNClique`
- `Papers.arxiv_2608_03271.iso_completeGraph_sum_bot_of_isNClique_of_card_edgeFinset_le`
- `Papers.arxiv_2608_03271.leastAdjEigenvalue_sq_eq_one_of_iso_completeGraph_sum_bot`
- `Papers.arxiv_2608_03271.cliqueTau_mul_sub_one`
- `Papers.arxiv_2608_03271.neg_leastAdjEigenvalue_lt_cliqueTau`
- `Papers.arxiv_2608_03271.tau_sq_le_upperEigenSqBound_of_le_cliqueThreshA`
- `Papers.arxiv_2608_03271.cliqueThreshR_le_cliqueThreshA`
- `Papers.arxiv_2608_03271.leastAdjEigenvalue_sq_lt_upperEigenSqBound_of_pos`
- `Papers.arxiv_2608_03271.clique_case_bound_and_eq`

## Source correspondence

Corresponds to Case 1 (`\omega(G) = \chi`) in Section 3 of
`proofte.tex`, including `\label{c1}` (`-λ < τ`), the regime
`s ≤ A_χ`, and the regime `s > A_χ ≥ R_χ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_03271

open scoped Finset Matrix

/-! ### 1. Clique Edge Count and the `s = 0` Extremal Case -/

section CliqueZeroCase

private lemma card_filter_edgeFinset_subset_of_isClique {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} (hS : G.IsClique (S : Set V)) :
    #{e ∈ G.edgeFinset | e.toFinset ⊆ S} = S.card.choose 2 := by
  classical
  rw [SimpleGraph.card_filter_edgeFinset_toFinset_subset]
  let e : G.induce (S : Set V) ≃g (⊤ : SimpleGraph (S : Set V)) :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := fun {u v} ↦ by
        simp only [Equiv.refl_apply, SimpleGraph.induce_adj, SimpleGraph.top_adj, ne_eq]
        exact ⟨fun huv ↦ hS u.prop v.prop (Subtype.coe_ne_coe.mpr huv),
          fun h ↦ Subtype.coe_ne_coe.mp h.ne⟩ }
  rw [SimpleGraph.Iso.card_edgeFinset_eq e, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  have hcard : Fintype.card (S : Set V) = S.card := Fintype.card_coe S
  rw [hcard]

/-- Any finite simple graph containing a `χ`-clique has at least `χ.choose 2` edges. -/
theorem choose_two_le_card_edgeFinset_of_isNClique {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {χ : ℕ} {C : Finset V} (hC : G.IsNClique χ C) :
    χ.choose 2 ≤ G.edgeFinset.card := by
  classical
  rw [← hC.card_eq, ← card_filter_edgeFinset_subset_of_isClique hC.isClique]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- If a finite simple graph `G` has a `χ`-clique `C` and at most `χ.choose 2` edges, then
`χ ≤ |V|` and `G` is isomorphic to `K_χ ⊕g (|V| - χ)K_1`. -/
theorem iso_completeGraph_sum_bot_of_isNClique_of_card_edgeFinset_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {χ : ℕ} {C : Finset V}
    (hC : G.IsNClique χ C) (hm : G.edgeFinset.card ≤ χ.choose 2) :
    χ ≤ Fintype.card V ∧
      Nonempty (G ≃g SimpleGraph.completeGraph (Fin χ) ⊕g
        (⊥ : SimpleGraph (Fin (Fintype.card V - χ)))) := by
  classical
  have hχ_le : χ ≤ Fintype.card V := hC.card_eq ▸ Finset.card_le_univ C
  refine ⟨hχ_le, ?_⟩
  let E_C : Finset (Sym2 V) := {e ∈ G.edgeFinset | e.toFinset ⊆ C}
  have hE_card : E_C.card = χ.choose 2 := by
    rw [← hC.card_eq]; exact card_filter_edgeFinset_subset_of_isClique hC.isClique
  have hG_eq : E_C = G.edgeFinset :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hE_card]; exact hm)
  have hadj_iff (u v : V) : G.Adj u v ↔ u ∈ C ∧ v ∈ C ∧ u ≠ v :=
    ⟨fun huv ↦ by
      have hfin : s(u, v) ∈ G.edgeFinset :=
        SimpleGraph.mem_edgeFinset.mpr (G.mem_edgeSet.mpr huv)
      have hsub := (Finset.mem_filter.mp (hG_eq ▸ hfin)).2
      exact ⟨hsub (by simp), hsub (by simp), huv.ne⟩,
     fun ⟨hu, hv, huv⟩ ↦ hC.isClique hu hv huv⟩
  let eC : {v : V // v ∈ C} ≃ Fin χ := Fintype.equivFinOfCardEq (by simp [hC.card_eq])
  let eRest : {v : V // v ∉ C} ≃ Fin (Fintype.card V - χ) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl, hC.card_eq])
  let ψ : Fin χ ⊕ Fin (Fintype.card V - χ) ≃ V :=
    (Equiv.sumCongr eC.symm eRest.symm).trans (Equiv.sumCompl (· ∈ C))
  refine ⟨RelIso.symm { toEquiv := ψ, map_rel_iff' := ?_ }⟩
  rintro (i | i) (j | j)
  · simp only [ψ, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.sumCompl_apply_inl, SimpleGraph.sum_adj_inl, SimpleGraph.top_adj, ne_eq,
      hadj_iff, (eC.symm i).prop, (eC.symm j).prop, true_and]
    rw [Subtype.coe_inj, eC.symm.injective.eq_iff]
  · simp [ψ, hadj_iff, (eRest.symm j).prop]
  · simp [ψ, hadj_iff, (eRest.symm i).prop]
  · simp [ψ, hadj_iff, (eRest.symm i).prop]

/-- For `χ ≥ 2`, any finite simple graph isomorphic to `K_χ ⊕g t K_1` has least adjacency
eigenvalue `-1` and hence `leastAdjEigenvalue ^ 2 = 1`. -/
theorem leastAdjEigenvalue_sq_eq_one_of_iso_completeGraph_sum_bot {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {χ t : ℕ} (hχ : 2 ≤ χ)
    (e : G ≃g SimpleGraph.completeGraph (Fin χ) ⊕g (⊥ : SimpleGraph (Fin t))) :
    G.leastAdjEigenvalue ^ 2 = 1 := by
  rw [SimpleGraph.Iso.leastAdjEigenvalue_eq e, leastAdjEigenvalue_completeGraph_sum_bot hχ t]
  norm_num

end CliqueZeroCase

/-! ### 2. Claim 1: Upper Bound `-λ(G) < τ` When `s ≥ 1` -/

section ClaimOne

/-- The positive root `τ = cliqueTau s` satisfies `τ * (τ - 1) = s` for `0 ≤ s`. -/
theorem cliqueTau_mul_sub_one {s : ℝ} (hs : 0 ≤ s) : cliqueTau s * (cliqueTau s - 1) = s := by
  rw [cliqueTau_apply]
  have hsq : Real.sqrt (1 + 4 * s) ^ 2 = 1 + 4 * s := Real.sq_sqrt (by linarith)
  nlinarith

/-- For `0 < s`, `1 < cliqueTau s`. -/
theorem one_lt_cliqueTau {s : ℝ} (hs : 0 < s) : 1 < cliqueTau s := by
  rw [cliqueTau_apply]
  have hlt : 1 < Real.sqrt (1 + 4 * s) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + 4 * s) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
  linarith

private def cliqueDeletedGraph {V : Type*} (G : SimpleGraph V) (C : Finset V) :
    SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬ (u ∈ C ∧ v ∈ C)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hc ↦ h.2 ⟨hc.2, hc.1⟩⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

private lemma cliqueDeletedGraph_adj {V : Type*} (G : SimpleGraph V) (C : Finset V) (u v : V) :
    (cliqueDeletedGraph G C).Adj u v ↔ G.Adj u v ∧ ¬ (u ∈ C ∧ v ∈ C) := Iff.rfl

private lemma card_edgeFinset_cliqueDeletedGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {χ : ℕ} {C : Finset V} (hC : G.IsNClique χ C)
    [DecidableRel (cliqueDeletedGraph G C).Adj] :
    (cliqueDeletedGraph G C).edgeFinset.card = G.edgeFinset.card - χ.choose 2 := by
  classical
  have hedge : (cliqueDeletedGraph G C).edgeFinset =
      G.edgeFinset \ {e ∈ G.edgeFinset | e.toFinset ⊆ C} := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, cliqueDeletedGraph_adj,
        Finset.mem_sdiff, Finset.mem_filter, Sym2.toFinset_mk_eq, Finset.insert_subset_iff,
        Finset.singleton_subset_iff]
      tauto
  rw [hedge, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
    card_filter_edgeFinset_subset_of_isClique hC.isClique, hC.card_eq]

private lemma adjMatrix_add_cliqueTau_smul_one_eq {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} (hc : G.IsClique (C : Set V))
    [DecidableRel (cliqueDeletedGraph G C).Adj] (τ : ℝ) :
    G.adjMatrix ℝ + τ • (1 : Matrix V V ℝ) =
      Matrix.vecMulVec (fun v ↦ if v ∈ C then (1 : ℝ) else 0)
        (fun v ↦ if v ∈ C then (1 : ℝ) else 0) +
        (Matrix.diagonal (fun v ↦ if v ∈ C then τ - 1 else τ) +
          (cliqueDeletedGraph G C).adjMatrix ℝ) := by
  ext u v
  by_cases huv : u = v
  · subst huv
    simp only [Matrix.add_apply, SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl, ↓reduceIte,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, zero_add,
      Matrix.vecMulVec_apply, Matrix.diagonal_apply_eq]
    split_ifs <;> ring
  · simp only [Matrix.add_apply, SimpleGraph.adjMatrix_apply, Matrix.smul_apply,
      Matrix.one_apply_ne huv, smul_eq_mul, mul_zero, add_zero, Matrix.vecMulVec_apply,
      Matrix.diagonal_apply_ne _ huv, zero_add, cliqueDeletedGraph_adj]
    by_cases hu : u ∈ C <;> by_cases hv : v ∈ C
    · simp [hu, hv, hc hu hv huv]
    · simp [hu, hv]
    · simp [hu, hv]
    · simp [hu, hv]

private lemma dotProduct_vecMulVec_indicator {V : Type*} [Fintype V] [DecidableEq V]
    (C : Finset V) (x : V → ℝ) :
    x ⬝ᵥ (Matrix.vecMulVec (fun v ↦ if v ∈ C then (1 : ℝ) else 0)
      (fun v ↦ if v ∈ C then (1 : ℝ) else 0) *ᵥ x) = (∑ v ∈ C, x v) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
  have hsum : ∀ u : V, (∑ v ∈ C, if u ∈ C then x v else 0) = if u ∈ C then ∑ v ∈ C, x v else 0 :=
    fun u ↦ by split_ifs <;> simp
  simp_rw [hsum, mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_mul, sq]

private lemma clique_dm_quad_nonneg_and_eq_absurd {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {χ : ℕ} {C : Finset V}
    (hC : G.IsNClique χ C) (hs : 1 ≤ G.edgeFinset.card - χ.choose 2)
    [DecidableRel (cliqueDeletedGraph G C).Adj] (x : V → ℝ) :
    let s : ℝ := ((G.edgeFinset.card - χ.choose 2 : ℕ) : ℝ)
    let τ : ℝ := cliqueTau s
    let d : V → ℝ := fun v ↦ if v ∈ C then τ - 1 else τ
    0 ≤ x ⬝ᵥ ((Matrix.diagonal d + (cliqueDeletedGraph G C).adjMatrix ℝ) *ᵥ x) ∧
      (x ≠ 0 → ∑ v ∈ C, x v = 0 →
        x ⬝ᵥ ((Matrix.diagonal d + (cliqueDeletedGraph G C).adjMatrix ℝ) *ᵥ x) = 0 → False) := by
  intro s τ d
  let Grem := cliqueDeletedGraph G C
  let z : V → ℝ := fun v ↦ |x v|
  let y : V → ℝ := fun v ↦ Real.sqrt (d v) * z v
  let Vpos : Finset V := Finset.univ.filter fun v ↦ 0 < x v
  let Vneg : Finset V := Finset.univ.filter fun v ↦ x v < 0
  let Edir : Finset (V × V) := (Vpos ×ˢ Vneg).filter fun p ↦ Grem.Adj p.1 p.2
  let w : V × V → ℝ := fun p ↦ 1 / Real.sqrt (d p.1 * d p.2)
  let Q : ℝ := ∑ v : V, y v ^ 2
  let S : ℝ := ∑ p ∈ Edir, w p * (2 * y p.1 * y p.2)
  have hs_pos : 0 < s := Nat.cast_pos.mpr hs
  have hτ_gt : 1 < τ := one_lt_cliqueTau hs_pos
  have hτ_eq : τ * (τ - 1) = s := cliqueTau_mul_sub_one hs_pos.le
  have hd_pos (v : V) : 0 < d v := by dsimp [d]; split_ifs <;> linarith
  have hw_pos (p : V × V) : 0 < w p :=
    one_div_pos.mpr (Real.sqrt_pos.mpr (mul_pos (hd_pos p.1) (hd_pos p.2)))
  have hy_sq (v : V) : y v ^ 2 = d v * x v ^ 2 := by
    dsimp [y, z]; rw [mul_pow, Real.sq_sqrt (hd_pos v).le, sq_abs]
  have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun v _ ↦ sq_nonneg (y v)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun p _ ↦ mul_nonneg (hw_pos p).le (by
    have := (hd_pos p.1).le; have := (hd_pos p.2).le; dsimp [y, z]; positivity)
  have hcs : S ^ 2 ≤ (∑ p ∈ Edir, w p ^ 2) * (4 * ∑ p ∈ Edir, y p.1 ^ 2 * y p.2 ^ 2) := by
    have hmul := Finset.sum_mul_sq_le_sq_mul_sq Edir w (fun p ↦ 2 * y p.1 * y p.2)
    have h4 : (∑ p ∈ Edir, (2 * y p.1 * y p.2) ^ 2) = 4 * ∑ p ∈ Edir, y p.1 ^ 2 * y p.2 ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
    rwa [h4] at hmul
  have hsub_prod :
      4 * ∑ p ∈ Edir, y p.1 ^ 2 * y p.2 ^ 2 ≤
        4 * (∑ u ∈ Vpos, y u ^ 2) * (∑ v ∈ Vneg, y v ^ 2) := by
    have hsub : Edir ⊆ Vpos ×ˢ Vneg := Finset.filter_subset _ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun p : V × V ↦ y p.1 ^ 2 * y p.2 ^ 2) fun _ _ _ ↦ by positivity
    rw [Finset.sum_product] at hle; dsimp only at hle; rw [← Finset.sum_mul_sum] at hle
    linarith
  have hsplit_Q : (∑ u ∈ Vpos, y u ^ 2) + ∑ v ∈ Vneg, y v ^ 2 = Q := by
    have hdisj : Disjoint Vpos Vneg := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
      simp only [Vpos, Vneg, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; linarith
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_subset (f := fun v ↦ y v ^ 2) (Finset.subset_univ (Vpos ∪ Vneg))
      fun v _ hv ↦ by
        simp only [Finset.mem_union, Vpos, Vneg, Finset.mem_filter, Finset.mem_univ, true_and,
          not_or, not_lt] at hv
        simp [y, z, le_antisymm hv.1 hv.2]
  have hamgm : 4 * (∑ u ∈ Vpos, y u ^ 2) * (∑ v ∈ Vneg, y v ^ 2) ≤ Q ^ 2 := by
    rw [← hsplit_Q]; nlinarith [sq_nonneg ((∑ u ∈ Vpos, y u ^ 2) - ∑ v ∈ Vneg, y v ^ 2)]
  have hw_each : ∀ p ∈ Edir, w p ^ 2 ≤ 1 / s := fun p hp ↦ by
    have hnot := (Finset.mem_filter.mp hp).2.2
    have hd_ge : s ≤ d p.1 * d p.2 := by
      dsimp [d]; by_cases h1 : p.1 ∈ C <;> by_cases h2 : p.2 ∈ C
      · exact False.elim (hnot ⟨h1, h2⟩)
      all_goals simp [h1, h2]; nlinarith
    dsimp [w]
    rw [div_pow, one_pow, Real.sq_sqrt (mul_pos (hd_pos p.1) (hd_pos p.2)).le]
    exact one_div_le_one_div_of_le hs_pos hd_ge
  have hw_sum : ∑ p ∈ Edir, w p ^ 2 ≤ (Edir.card : ℝ) * (1 / s) :=
    (Finset.sum_le_sum hw_each).trans_eq (by simp)
  have hEdir_card : Edir.card ≤ Grem.edgeFinset.card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ s(p.1, p.2))
      (fun p hp ↦ SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2) fun p₁ hp₁ p₂ hp₂
        heq ↦ ?_
    have h1 := Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1
    have h2 := Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1
    have hx1 : 0 < x p₁.1 := (Finset.mem_filter.mp h1.1).2
    have hx2 : x p₂.2 < 0 := (Finset.mem_filter.mp h2.2).2
    rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, _⟩
    · exact Prod.ext ha hb
    · exact False.elim (by linarith [ha ▸ hx1, hx2])
  have hcard_le : (Edir.card : ℝ) * (1 / s) ≤ 1 := by
    have hle_s : (Edir.card : ℝ) ≤ s := by
      dsimp [s]; exact_mod_cast (hEdir_card.trans_eq (card_edgeFinset_cliqueDeletedGraph hC))
    calc (Edir.card : ℝ) * (1 / s) ≤ s * (1 / s) :=
          mul_le_mul_of_nonneg_right hle_s (one_div_nonneg.mpr hs_pos.le)
      _ = 1 := mul_one_div_cancel hs_pos.ne'
  have hS_le_Q : S ≤ Q := by
    have hf1 : ∑ p ∈ Edir, w p ^ 2 ≤ 1 := hw_sum.trans hcard_le
    have hS_sq : S ^ 2 ≤ Q ^ 2 := hcs.trans <|
      (mul_le_mul_of_nonneg_left (hsub_prod.trans hamgm)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
        ((mul_le_mul_of_nonneg_right hf1 (sq_nonneg _)).trans_eq (one_mul _))
    nlinarith [sq_nonneg (Q - S)]
  have hquad_ge : Q - S ≤ x ⬝ᵥ ((Matrix.diagonal d + Grem.adjMatrix ℝ) *ᵥ x) := by
    have hD : x ⬝ᵥ (Matrix.diagonal d *ᵥ x) = Q := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun v _ ↦ by rw [hy_sq v]; ring
    have hS_z : S = 2 * ∑ p ∈ Edir, z p.1 * z p.2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hs1 : Real.sqrt (d p.1) ≠ 0 := (Real.sqrt_pos.mpr (hd_pos p.1)).ne'
      have hs2 : Real.sqrt (d p.2) ≠ 0 := (Real.sqrt_pos.mpr (hd_pos p.2)).ne'
      dsimp [w, y]; rw [Real.sqrt_mul (hd_pos p.1).le]; field_simp
    have hM_ge : -S ≤ x ⬝ᵥ (Grem.adjMatrix ℝ *ᵥ x) := by
      rw [hS_z]
      let f : V → V → ℝ := fun u v ↦ if Grem.Adj u v then x u * x v else 0
      let g : V → V → ℝ := fun u v ↦ if (u, v) ∈ Edir then z u * z v else 0
      have hM_eq : x ⬝ᵥ (Grem.adjMatrix ℝ *ᵥ x) = ∑ u : V, ∑ v : V, f u v := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, SimpleGraph.adjMatrix_apply]
        exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
          dsimp [f]; split_ifs <;> ring
      have hg1 : ∑ p ∈ Edir, z p.1 * z p.2 = ∑ u : V, ∑ v : V, g u v := by
        rw [← Fintype.sum_prod_type', Finset.sum_ite_mem, Finset.univ_inter]
      have hg2 : ∑ p ∈ Edir, z p.1 * z p.2 = ∑ u : V, ∑ v : V, g v u := by
        rw [Finset.sum_comm, ← hg1]
      have hpoint (u v : V) : -(g u v + g v u) ≤ f u v := by
        dsimp [f, g]
        by_cases hadj : Grem.Adj u v
        · have huv : (u, v) ∈ Edir ↔ 0 < x u ∧ x v < 0 := by simp [Edir, Vpos, Vneg, hadj]
          have hvu : (v, u) ∈ Edir ↔ 0 < x v ∧ x u < 0 := by simp [Edir, Vpos, Vneg, hadj.symm]
          by_cases h1 : 0 < x u ∧ x v < 0
          · have h2 : ¬ (0 < x v ∧ x u < 0) := fun h ↦ by linarith [h1.1, h.2]
            simp only [hadj, huv.mpr h1, mt hvu.mp h2, ↓reduceIte, add_zero]
            nlinarith [abs_of_pos h1.1, abs_of_neg h1.2]
          · by_cases h2 : 0 < x v ∧ x u < 0
            · simp only [hadj, mt huv.mp h1, hvu.mpr h2, ↓reduceIte, zero_add]
              nlinarith [abs_of_neg h2.2, abs_of_pos h2.1]
            · simp only [hadj, mt huv.mp h1, mt hvu.mp h2, ↓reduceIte, add_zero, neg_zero]
              rcases lt_trichotomy (x u) 0 with hux | hux | hux
              · exact mul_nonneg_of_nonpos_of_nonpos hux.le (by by_contra! h; exact h2 ⟨h, hux⟩)
              · simp [hux]
              · exact mul_nonneg hux.le (by by_contra! h; exact h1 ⟨hux, h⟩)
        · have h1 : (u, v) ∉ Edir := fun h ↦ hadj (Finset.mem_filter.mp h).2
          have h2 : (v, u) ∉ Edir := fun h ↦ hadj (Finset.mem_filter.mp h).2.symm
          simp [hadj, h1, h2]
      rw [hM_eq]
      have hsum_le : -(∑ u : V, ∑ v : V, (g u v + g v u)) ≤ ∑ u : V, ∑ v : V, f u v := by
        simp only [← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hpoint u v
      simp_rw [Finset.sum_add_distrib, ← hg1, ← hg2, ← two_mul] at hsum_le
      linarith
    rw [Matrix.add_mulVec, dotProduct_add, hD]
    linarith
  refine ⟨by linarith, fun hx hsumC hDM0 ↦ ?_⟩
  have hS_eq_Q : S = Q := by linarith
  have hQ_pos : 0 < Q := by
    obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hx
    exact lt_of_lt_of_le (by rw [hy_sq v₀]; exact mul_pos (hd_pos v₀) (sq_pos_of_ne_zero hv₀))
      (Finset.single_le_sum (fun v _ ↦ sq_nonneg (y v)) (Finset.mem_univ v₀))
  have hw_sum_eq_one : ∑ p ∈ Edir, w p ^ 2 = 1 := by
    refine le_antisymm (hw_sum.trans hcard_le) ?_
    by_contra! hlt
    have hchain := hcs.trans (mul_le_mul_of_nonneg_left (hsub_prod.trans hamgm)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    rw [hS_eq_Q] at hchain
    nlinarith [mul_lt_mul_of_pos_right hlt (sq_pos_of_pos hQ_pos)]
  have hEdir_ne : Edir.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hw_sum_eq_one
    norm_num at hw_sum_eq_one
  have hEdir_C : ∀ p ∈ Edir, p.1 ∈ C ∨ p.2 ∈ C := fun p hp ↦ by
    by_contra hnot; rw [not_or] at hnot
    have hp_lt : w p ^ 2 < 1 / s := by
      dsimp [w]
      rw [div_pow, one_pow, Real.sq_sqrt (mul_pos (hd_pos p.1) (hd_pos p.2)).le,
        show d p.1 * d p.2 = τ ^ 2 by simp [d, hnot.1, hnot.2, sq]]
      exact one_div_lt_one_div_of_lt hs_pos (by nlinarith)
    have hstrict := Finset.sum_lt_sum hw_each ⟨p, hp, hp_lt⟩
    rw [Finset.sum_const, nsmul_eq_mul] at hstrict; linarith
  have hEdir_eq_prod : Edir = Vpos ×ˢ Vneg := by
    have h4_ge : Q ^ 2 ≤ 4 * ∑ p ∈ Edir, y p.1 ^ 2 * y p.2 ^ 2 := by
      have h1 := hcs; rw [hS_eq_Q, hw_sum_eq_one, one_mul] at h1; exact h1
    have hprod_eq :
        ∑ p ∈ Edir, y p.1 ^ 2 * y p.2 ^ 2 = ∑ p ∈ Vpos ×ˢ Vneg, y p.1 ^ 2 * y p.2 ^ 2 := by
      rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum]; linarith
    have hsdiff : ∑ p ∈ (Vpos ×ˢ Vneg) \ Edir, y p.1 ^ 2 * y p.2 ^ 2 = 0 := by
      have hadd := Finset.sum_sdiff (s₁ := Edir) (s₂ := Vpos ×ˢ Vneg)
        (Finset.filter_subset _ _) (f := fun p : V × V ↦ y p.1 ^ 2 * y p.2 ^ 2)
      linarith
    have hzero_on := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by positivity)).mp hsdiff
    have hsub_empty : (Vpos ×ˢ Vneg) \ Edir = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
      have hmem := Finset.mem_product.mp (Finset.mem_sdiff.mp hp).1
      have hpos : 0 < y p.1 ^ 2 * y p.2 ^ 2 := by
        rw [hy_sq p.1, hy_sq p.2]
        exact mul_pos
          (mul_pos (hd_pos p.1) (sq_pos_of_ne_zero (Finset.mem_filter.mp hmem.1).2.ne'))
          (mul_pos (hd_pos p.2) (sq_pos_of_ne_zero (Finset.mem_filter.mp hmem.2).2.ne))
      linarith [hzero_on p hp]
    rw [Finset.sdiff_eq_empty_iff_subset] at hsub_empty
    exact Finset.Subset.antisymm (Finset.filter_subset _ _) hsub_empty
  obtain ⟨p₀, hp₀⟩ := hEdir_ne
  have hp₀_prod := Finset.mem_product.mp (hEdir_eq_prod ▸ hp₀)
  rcases hEdir_C p₀ hp₀ with hp1C | hp2C
  · have hnonneg_C : ∀ v ∈ C, 0 ≤ x v := fun v hv ↦ by
      by_contra! hv_neg
      have hmem : (p₀.1, v) ∈ Edir := hEdir_eq_prod ▸
        Finset.mem_product.mpr ⟨hp₀_prod.1, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_neg⟩⟩
      exact (Finset.mem_filter.mp hmem).2.2 ⟨hp1C, hv⟩
    linarith [Finset.sum_pos' hnonneg_C ⟨p₀.1, hp1C, (Finset.mem_filter.mp hp₀_prod.1).2⟩]
  · have hnonpos_C : ∀ v ∈ C, x v ≤ 0 := fun v hv ↦ by
      by_contra! hv_pos
      have hmem : (v, p₀.2) ∈ Edir := hEdir_eq_prod ▸
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_pos⟩, hp₀_prod.2⟩
      exact (Finset.mem_filter.mp hmem).2.2 ⟨hv, hp2C⟩
    have hneg_pos := Finset.sum_pos' (fun v hv ↦ neg_nonneg.mpr (hnonpos_C v hv))
      ⟨p₀.2, hp2C, neg_pos.mpr (Finset.mem_filter.mp hp₀_prod.2).2⟩
    rw [Finset.sum_neg_distrib] at hneg_pos; linarith

/-- For a graph containing a `χ`-clique with `s = |E(G)| - C(χ, 2) ≥ 1`,
`-G.leastAdjEigenvalue < cliqueTau s`. -/
theorem neg_leastAdjEigenvalue_lt_cliqueTau {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {χ : ℕ} {C : Finset V}
    (hC : G.IsNClique χ C) (hs : 1 ≤ G.edgeFinset.card - χ.choose 2) :
    -G.leastAdjEigenvalue < cliqueTau ((G.edgeFinset.card - χ.choose 2 : ℕ) : ℝ) := by
  classical
  let s : ℝ := ((G.edgeFinset.card - χ.choose 2 : ℕ) : ℝ)
  let τ : ℝ := cliqueTau s
  have hdecomp := adjMatrix_add_cliqueTau_smul_one_eq hC.isClique τ
  have hpsd (y : V → ℝ) : 0 ≤ y ⬝ᵥ ((G.adjMatrix ℝ + τ • (1 : Matrix V V ℝ)) *ᵥ y) := by
    rw [hdecomp, Matrix.add_mulVec, dotProduct_add, dotProduct_vecMulVec_indicator C y]
    exact add_nonneg (sq_nonneg _) (clique_dm_quad_nonneg_and_eq_absurd hC hs y).1
  have hGne : G.edgeFinset.Nonempty := by
    rw [← Finset.card_pos]
    have := choose_two_le_card_edgeFinset_of_isNClique hC
    omega
  have : Nonempty V := by
    obtain ⟨e, _⟩ := hGne; induction e using Sym2.ind with | _ u _ => exact ⟨u⟩
  obtain ⟨x, hx, heig⟩ := G.exists_eigenvector_leastAdjEigenvalue
  have hxx_pos : 0 < x ⬝ᵥ x := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := x)).mpr hx
  have hle_tau : -G.leastAdjEigenvalue ≤ τ := by
    have h0 := hpsd x
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, heig, dotProduct_smul, smul_eq_mul] at h0
    have hmul : 0 ≤ (G.leastAdjEigenvalue + τ) * (x ⬝ᵥ x) := by linarith
    linarith [nonneg_of_mul_nonneg_left hmul hxx_pos]
  refine lt_of_le_of_ne hle_tau fun hneg_eq ↦ ?_
  have heig_neg : G.leastAdjEigenvalue = -τ := by linarith
  have hzero_dot : x ⬝ᵥ ((G.adjMatrix ℝ + τ • (1 : Matrix V V ℝ)) *ᵥ x) = 0 := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, heig_neg, neg_smul,
      neg_add_cancel, dotProduct_zero]
  rw [hdecomp, Matrix.add_mulVec, dotProduct_add, dotProduct_vecMulVec_indicator C x] at hzero_dot
  obtain ⟨hDM_nn, hDM_absurd⟩ := clique_dm_quad_nonneg_and_eq_absurd hC hs x
  have hsumC : ∑ v ∈ C, x v = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (∑ v ∈ C, x v)])
  exact hDM_absurd hx hsumC (by nlinarith [sq_nonneg (∑ v ∈ C, x v)])

end ClaimOne

/-! ### 3. Small `s` Regime (`1 ≤ s ≤ A_χ`) -/

section SmallSRegime

/-- For `χ ≥ 3` and `0 ≤ s ≤ cliqueThreshA χ`, `(cliqueTau s) ^ 2 ≤ upperEigenSqBound χ s`. -/
theorem tau_sq_le_upperEigenSqBound_of_le_cliqueThreshA {χ : ℕ} (hχ : 3 ≤ χ) {s : ℝ}
    (hs0 : 0 ≤ s) (hsA : s ≤ cliqueThreshA χ) :
    cliqueTau s ^ 2 ≤ upperEigenSqBound χ s := by
  rw [cliqueTau_apply, upperEigenSqBound_apply]
  rw [cliqueThreshA_apply] at hsA
  have hχ_real : (3 : ℝ) ≤ (χ : ℝ) := by exact_mod_cast hχ
  have hc_ge : (6 : ℝ) ≤ (χ : ℝ) * ((χ : ℝ) - 1) := by nlinarith
  have hsq1 : Real.sqrt (1 + 4 * s) ^ 2 = 1 + 4 * s := Real.sq_sqrt (by linarith)
  have hbound1 : Real.sqrt (1 + 4 * s) ≤ (χ : ℝ) * ((χ : ℝ) - 1) - 3 :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by linarith⟩
  have hsq_le : (s + Real.sqrt (1 + 4 * s)) ^ 2 ≤
      (s - 1) ^ 2 + 2 * (χ : ℝ) * ((χ : ℝ) - 1) * s := by
    have hid : (s + Real.sqrt (1 + 4 * s)) ^ 2 =
        (s - 1) ^ 2 + 2 * s * (Real.sqrt (1 + 4 * s) + 3) := by nlinarith [hsq1]
    have hmul : 2 * s * (Real.sqrt (1 + 4 * s) + 3) ≤ 2 * s * ((χ : ℝ) * ((χ : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hsqrt_le : s + Real.sqrt (1 + 4 * s) ≤
      Real.sqrt ((s - 1) ^ 2 + 2 * (χ : ℝ) * ((χ : ℝ) - 1) * s) :=
    Real.le_sqrt_of_sq_le hsq_le
  have htau_sq : ((1 + Real.sqrt (1 + 4 * s)) / 2) ^ 2 =
      (2 * s + 1 + Real.sqrt (1 + 4 * s)) / 2 := by nlinarith [hsq1]
  rw [htau_sq]
  linarith

/-- If `3 ≤ χ`, `G.IsNClique χ C`, and `1 ≤ s ≤ cliqueThreshA χ`, then
`G.leastAdjEigenvalue ^ 2 < upperEigenSqBound χ s`. -/
theorem leastAdjEigenvalue_sq_lt_upperEigenSqBound_of_le_cliqueThreshA {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {χ : ℕ} {C : Finset V}
    (hχ : 3 ≤ χ) (hC : G.IsNClique χ C) (hs1 : 1 ≤ G.edgeFinset.card - χ.choose 2)
    (hsA : ((G.edgeFinset.card - χ.choose 2 : ℕ) : ℝ) ≤ cliqueThreshA χ) :
    G.leastAdjEigenvalue ^ 2 <
      upperEigenSqBound χ ((G.edgeFinset.card - χ.choose 2 : ℕ) : ℝ) := by
  let s : ℝ := ((G.edgeFinset.card - χ.choose 2 : ℕ) : ℝ)
  have hlt : -G.leastAdjEigenvalue < cliqueTau s := neg_leastAdjEigenvalue_lt_cliqueTau hC hs1
  have hnonneg : 0 ≤ -G.leastAdjEigenvalue := neg_nonneg.mpr G.leastAdjEigenvalue_nonpos
  have hsq_lt : G.leastAdjEigenvalue ^ 2 < cliqueTau s ^ 2 := by nlinarith
  exact hsq_lt.trans_le
    (tau_sq_le_upperEigenSqBound_of_le_cliqueThreshA hχ (Nat.cast_nonneg _) hsA)

end SmallSRegime

/-! ### 4. Large `s` Regime (`s > A_χ`) -/

section LargeSRegime

/-- Combinatorial lower bound: whenever `a + b = χ`, `⌊(χ - 1)^2 / 4⌋ ≤ C(a, 2) + C(b, 2)`. -/
theorem floor_sq_sub_one_div_four_le_choose_two_add {a b χ : ℕ} (hab : a + b = χ) :
    (χ - 1) ^ 2 / 4 ≤ a.choose 2 + b.choose 2 := by
  have hchoose_z (n : ℕ) : 2 * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
    have hn : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    rcases n with _ | n
    · simp
    · zify at hn; simpa [Nat.cast_add, Nat.cast_one] using hn
  have hz_eq : 4 * ((a.choose 2 : ℤ) + b.choose 2) =
      ((a : ℤ) + b - 1) ^ 2 + ((a : ℤ) - b) ^ 2 - 1 := by
    have := hchoose_z a; have := hchoose_z b; linarith
  rcases Nat.even_or_odd χ with ⟨h, hh⟩ | ⟨h, hh⟩
  · rcases Nat.eq_zero_or_pos h with rfl | hh_pos
    · simp [show χ = 0 by omega]
    have hq : (χ - 1) ^ 2 / 4 = h ^ 2 - h := by
      have hle : h ≤ h ^ 2 := by nlinarith
      have hsq : (χ - 1) ^ 2 = 4 * (h ^ 2 - h) + 1 := by
        zify [show 1 ≤ χ by omega, hle]
        rw [show (χ : ℤ) = 2 * h by exact_mod_cast (by omega : χ = 2 * h)]; ring
      rw [hsq, Nat.mul_add_div (by omega)]; omega
    have hsum_z : (a : ℤ) + b = 2 * h := by exact_mod_cast (by omega : a + b = 2 * h)
    have hle_z : (4 * (h ^ 2 - h : ℕ) : ℤ) ≤ 4 * ((a.choose 2 : ℤ) + b.choose 2) := by
      have hle : h ≤ h ^ 2 := by nlinarith
      have hcast : ((h ^ 2 - h : ℕ) : ℤ) = (h : ℤ) ^ 2 - h := by
        rw [Nat.cast_sub hle, Nat.cast_pow]
      rw [hcast, hz_eq, hsum_z]; nlinarith [sq_nonneg ((a : ℤ) - b)]
    rw [hq]; omega
  · have hq : (χ - 1) ^ 2 / 4 = h ^ 2 := by
      rw [show χ - 1 = 2 * h by omega, mul_pow, show 2 ^ 2 = 4 by rfl,
        Nat.mul_div_right _ (by omega)]
    have hsum_z : (a : ℤ) + b = 2 * h + 1 := by exact_mod_cast (by omega : a + b = 2 * h + 1)
    have hne : (a : ℤ) - b ≠ 0 := by omega
    have hsq_ge : 1 ≤ ((a : ℤ) - b) ^ 2 := by
      have := Int.one_le_abs hne; nlinarith [sq_abs ((a : ℤ) - b)]
    have hle_z : 4 * (h : ℤ) ^ 2 ≤ 4 * ((a.choose 2 : ℤ) + b.choose 2) := by
      rw [hz_eq, hsum_z]; linarith
    have hle_nat : h ^ 2 ≤ a.choose 2 + b.choose 2 := by
      exact_mod_cast (by linarith : (h : ℤ) ^ 2 ≤ (a.choose 2 : ℤ) + b.choose 2)
    rw [hq]; exact hle_nat

/-- For any `χ`-clique `C` and vertex subset `X`, the cut subgraph `G.between X Xᶜ` leaves at
least `⌊(χ - 1)^2 / 4⌋` edges outside the cut. -/
theorem card_edgeFinset_between_compl_add_le_of_isNClique {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {χ : ℕ} {C : Finset V} (hC : G.IsNClique χ C)
    (X : Finset V) [DecidableRel (G.between (X : Set V) (X : Set V)ᶜ).Adj] :
    (G.between (X : Set V) (X : Set V)ᶜ).edgeFinset.card + (χ - 1) ^ 2 / 4 ≤
      G.edgeFinset.card := by
  classical
  let H := G.between (X : Set V) (X : Set V)ᶜ
  let C₁ : Finset V := C ∩ X
  let C₂ : Finset V := C \ X
  let E₁ : Finset (Sym2 V) := {e ∈ G.edgeFinset | e.toFinset ⊆ C₁}
  let E₂ : Finset (Sym2 V) := {e ∈ G.edgeFinset | e.toFinset ⊆ C₂}
  have hE1_card : E₁.card = C₁.card.choose 2 :=
    card_filter_edgeFinset_subset_of_isClique (hC.isClique.subset (by simp [C₁]))
  have hE2_card : E₂.card = C₂.card.choose 2 :=
    card_filter_edgeFinset_subset_of_isClique (hC.isClique.subset (by simp [C₂]))
  have hC_sum : C₁.card + C₂.card = χ := hC.card_eq ▸ Finset.card_inter_add_card_sdiff C X
  have hdisj_12 : Disjoint E₁ E₂ := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    induction e using Sym2.ind with | _ u v =>
      have hu1 := (Finset.mem_inter.mp ((Finset.mem_filter.mp h1).2 (by simp : u ∈ _))).2
      have hu2 := (Finset.mem_sdiff.mp ((Finset.mem_filter.mp h2).2 (by simp : u ∈ _))).2
      exact hu2 hu1
  have hdisj_H1 : Disjoint H.edgeFinset E₁ := Finset.disjoint_left.mpr fun e hH h1 ↦ by
    rw [G.edgeFinset_between_compl X, Finset.mem_filter] at hH
    induction e using Sym2.ind with | _ u v =>
      simp only [Sym2.lift_mk] at hH
      have hsub := (Finset.mem_filter.mp h1).2
      have hu := (Finset.mem_inter.mp (hsub (by simp : u ∈ _))).2
      have hv := (Finset.mem_inter.mp (hsub (by simp : v ∈ _))).2
      rcases hH.2 with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact h hv; exact h hu]
  have hdisj_H2 : Disjoint H.edgeFinset E₂ := Finset.disjoint_left.mpr fun e hH h2 ↦ by
    rw [G.edgeFinset_between_compl X, Finset.mem_filter] at hH
    induction e using Sym2.ind with | _ u v =>
      simp only [Sym2.lift_mk] at hH
      have hsub := (Finset.mem_filter.mp h2).2
      have hu := (Finset.mem_sdiff.mp (hsub (by simp : u ∈ _))).2
      have hv := (Finset.mem_sdiff.mp (hsub (by simp : v ∈ _))).2
      rcases hH.2 with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hu h; exact hv h]
  have hunion_sub : H.edgeFinset ∪ (E₁ ∪ E₂) ⊆ G.edgeFinset :=
    Finset.union_subset (SimpleGraph.edgeFinset_mono SimpleGraph.between_le)
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hcard_union :
      H.edgeFinset.card + (C₁.card.choose 2 + C₂.card.choose 2) ≤ G.edgeFinset.card := by
    rw [← hE1_card, ← hE2_card, ← Finset.card_union_of_disjoint hdisj_12,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj_H1, hdisj_H2⟩)]
    exact Finset.card_le_card hunion_sub
  dsimp [H] at hcard_union
  have hcomb := floor_sq_sub_one_div_four_le_choose_two_add hC_sum
  omega

/-- If `G` contains a `χ`-clique, then `G.leastAdjEigenvalue ^ 2 ≤ s + C(χ, 2) - ⌊(χ - 1)^2 / 4⌋`,
where `s = |E(G)| - C(χ, 2)`. -/
theorem leastAdjEigenvalue_sq_le_sub_of_isNClique {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {χ : ℕ} {C : Finset V} (hC : G.IsNClique χ C) :
    G.leastAdjEigenvalue ^ 2 ≤
      ((G.edgeFinset.card - χ.choose 2 : ℕ) : ℝ) + (χ.choose 2 : ℝ) -
        (((χ - 1) ^ 2 / 4 : ℕ) : ℝ) := by
  classical
  rcases isEmpty_or_nonempty V with _ | _
  · have hχ0 : χ = 0 := by rw [← hC.card_eq, Finset.eq_empty_of_isEmpty C, Finset.card_empty]
    simp [hχ0]
  · obtain ⟨x, hx, heig⟩ := G.exists_eigenvector_leastAdjEigenvalue
    let X : Finset V := Finset.univ.filter fun v ↦ 0 ≤ x v
    obtain ⟨_, _, _, hsq⟩ := G.leastAdjEigenvalue_sq_le_card_edgeFinset_between_compl hx heig
    have h1 : (((G.between (X : Set V) (X : Set V)ᶜ).edgeFinset.card +
        (χ - 1) ^ 2 / 4 : ℕ) : ℝ) ≤ (G.edgeFinset.card : ℝ) :=
      Nat.cast_le.mpr (card_edgeFinset_between_compl_add_le_of_isNClique G hC X)
    have h2 : (((G.edgeFinset.card - χ.choose 2 + χ.choose 2 : ℕ) : ℝ)) =
        (G.edgeFinset.card : ℝ) :=
      Nat.cast_inj.mpr (Nat.sub_add_cancel (choose_two_le_card_edgeFinset_of_isNClique hC))
    push_cast at h1 h2
    linarith

/-- For `χ ≥ 3`, `cliqueThreshR χ ≤ cliqueThreshA χ`. -/
theorem cliqueThreshR_le_cliqueThreshA {χ : ℕ} (hχ : 3 ≤ χ) :
    cliqueThreshR χ ≤ cliqueThreshA χ := by
  rw [cliqueThreshR_apply, cliqueThreshA_apply]
  rcases Nat.even_or_odd χ with ⟨h, hh⟩ | ⟨h, hh⟩
  · have hh_ge : 2 ≤ h := by omega
    have hle : h ≤ h ^ 2 := by nlinarith
    have hq_nat : (χ - 1) ^ 2 / 4 = h ^ 2 - h := by
      have hsq : (χ - 1) ^ 2 = 4 * (h ^ 2 - h) + 1 := by
        zify [show 1 ≤ χ by omega, hle]
        rw [show (χ : ℤ) = 2 * h by exact_mod_cast (by omega : χ = 2 * h)]; ring
      rw [hsq, Nat.mul_add_div (by omega)]; omega
    have hq_real : (((χ - 1) ^ 2 / 4 : ℕ) : ℝ) = (h : ℝ) ^ 2 - (h : ℝ) := by
      rw [hq_nat, Nat.cast_sub hle, Nat.cast_pow]
    have hχ_real : (χ : ℝ) = 2 * (h : ℝ) := by exact_mod_cast (by omega : χ = 2 * h)
    have h_real : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh_ge
    rw [hq_real, hχ_real]
    have hR_eq :
        ((2 * (h : ℝ) * (2 * (h : ℝ) - 1) - 2 * ((h : ℝ) ^ 2 - (h : ℝ))) *
          (2 * (h : ℝ) * (2 * (h : ℝ) - 1) - 2 * ((h : ℝ) ^ 2 - (h : ℝ)) - 2)) /
          (4 * ((h : ℝ) ^ 2 - (h : ℝ))) = (h : ℝ) * ((h : ℝ) + 1) := by
      rw [div_eq_iff (by nlinarith)]; ring
    have hid :
        (((2 * (h : ℝ) * (2 * (h : ℝ) - 1) - 3) ^ 2 - 1) / 4) - (h : ℝ) * ((h : ℝ) + 1) =
          2 * (2 * (h : ℝ) ^ 2 - 1) * ((h : ℝ) ^ 2 - (h : ℝ) - 1) := by ring
    have hdiff_nn : 0 ≤ 2 * (2 * (h : ℝ) ^ 2 - 1) * ((h : ℝ) ^ 2 - (h : ℝ) - 1) := by
      have : 0 ≤ 2 * (h : ℝ) ^ 2 - 1 := by nlinarith
      have : 0 ≤ (h : ℝ) ^ 2 - (h : ℝ) - 1 := by nlinarith
      positivity
    linarith
  · have hh_ge : 1 ≤ h := by omega
    have hq_nat : (χ - 1) ^ 2 / 4 = h ^ 2 := by
      rw [show χ - 1 = 2 * h by omega, mul_pow, show 2 ^ 2 = 4 by rfl,
        Nat.mul_div_right _ (by omega)]
    have hq_real : (((χ - 1) ^ 2 / 4 : ℕ) : ℝ) = (h : ℝ) ^ 2 := by rw [hq_nat]; push_cast; rfl
    have hχ_real : (χ : ℝ) = 2 * (h : ℝ) + 1 := by exact_mod_cast (by omega : χ = 2 * h + 1)
    have h_real : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh_ge
    have h_pos : (0 : ℝ) < (h : ℝ) := by linarith
    rw [hq_real, hχ_real]
    have hR_eq :
        (((2 * (h : ℝ) + 1) * ((2 * (h : ℝ) + 1) - 1) - 2 * (h : ℝ) ^ 2) *
          ((2 * (h : ℝ) + 1) * ((2 * (h : ℝ) + 1) - 1) - 2 * (h : ℝ) ^ 2 - 2)) /
          (4 * (h : ℝ) ^ 2) = ((h : ℝ) + 1) * ((h : ℝ) ^ 2 + (h : ℝ) - 1) / (h : ℝ) := by
      rw [div_eq_div_iff (by positivity) h_pos.ne']; ring
    have hid :
        ((((2 * (h : ℝ) + 1) * ((2 * (h : ℝ) + 1) - 1) - 3) ^ 2 - 1) / 4) -
            ((h : ℝ) + 1) * ((h : ℝ) ^ 2 + (h : ℝ) - 1) / (h : ℝ) =
          ((h : ℝ) - 1) * ((h : ℝ) + 1) *
            (4 * (h : ℝ) ^ 3 + 4 * (h : ℝ) ^ 2 - 2 * (h : ℝ) - 1) / (h : ℝ) := by
      rw [eq_div_iff h_pos.ne', sub_mul, div_mul_cancel₀ _ h_pos.ne']; ring
    have hdiff_nn :
        0 ≤ ((h : ℝ) - 1) * ((h : ℝ) + 1) *
          (4 * (h : ℝ) ^ 3 + 4 * (h : ℝ) ^ 2 - 2 * (h : ℝ) - 1) / (h : ℝ) := by
      have h1 : 0 ≤ (h : ℝ) - 1 := by linarith
      have h2 : 0 ≤ (h : ℝ) + 1 := by linarith
      have h3 : 0 ≤ 4 * (h : ℝ) ^ 3 + 4 * (h : ℝ) ^ 2 - 2 * (h : ℝ) - 1 := by nlinarith
      exact div_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h_pos.le
    linarith

/-- For `χ ≥ 3` and `cliqueThreshR χ < s`,
`s + C(χ, 2) - ⌊(χ - 1)^2 / 4⌋ < upperEigenSqBound χ s`. -/
theorem sub_cut_lt_upperEigenSqBound_of_cliqueThreshR_lt {χ : ℕ} (hχ : 3 ≤ χ) {s : ℝ}
    (hsR : cliqueThreshR χ < s) :
    s + (χ.choose 2 : ℝ) - (((χ - 1) ^ 2 / 4 : ℕ) : ℝ) < upperEigenSqBound χ s := by
  rw [cliqueThreshR_apply] at hsR
  dsimp only at hsR
  rw [upperEigenSqBound_apply]
  let q : ℝ := (((χ - 1) ^ 2 / 4 : ℕ) : ℝ)
  let c : ℝ := (χ : ℝ) * ((χ : ℝ) - 1)
  have hχ_real : (3 : ℝ) ≤ (χ : ℝ) := by exact_mod_cast hχ
  have hq_ge1 : (1 : ℝ) ≤ q := by
    have : 2 ≤ χ - 1 := by omega
    have : 4 ≤ (χ - 1) ^ 2 := by nlinarith
    dsimp [q]; exact_mod_cast (by omega : 1 ≤ (χ - 1) ^ 2 / 4)
  have h2q_le : 2 * q ≤ ((χ : ℝ) - 1) ^ 2 / 2 := by
    have hnat : 4 * ((χ - 1) ^ 2 / 4) ≤ (χ - 1) ^ 2 := Nat.mul_div_le _ _
    have h1 : ((χ - 1 : ℕ) : ℝ) = (χ : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have h4 : 4 * q ≤ ((χ : ℝ) - 1) ^ 2 := by
      rw [← h1]; dsimp [q]; exact_mod_cast hnat
    linarith
  have hc_sub_2q : 4 ≤ c - 2 * q := by dsimp [c]; nlinarith
  have h4qs : (c - 2 * q) * (c - 2 * q - 2) < 4 * q * s := by
    change ((c - 2 * q) * (c - 2 * q - 2)) / (4 * q) < s at hsR
    have := (div_lt_iff₀ (by linarith : 0 < 4 * q)).mp hsR
    linarith
  have hchoose_real : (χ.choose 2 : ℝ) = c / 2 := by
    rw [Nat.choose_two_right]
    have hnat : 2 * (χ * (χ - 1) / 2) = χ * (χ - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self χ).two_dvd
    have := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast [Nat.cast_sub (by omega : 1 ≤ χ)] at this
    linarith
  have hsq_lt : (s + (c - 2 * q - 1)) ^ 2 < (s - 1) ^ 2 + 2 * c * s := by
    have hid : ((s - 1) ^ 2 + 2 * c * s) - (s + (c - 2 * q - 1)) ^ 2 =
        4 * q * s - (c - 2 * q) * (c - 2 * q - 2) := by ring
    linarith
  have hsqrt_lt := Real.lt_sqrt_of_sq_lt hsq_lt
  have h2cs : 2 * (χ : ℝ) * ((χ : ℝ) - 1) * s = 2 * c * s := by dsimp [c]; ring
  rw [hchoose_real, h2cs]
  change s + c / 2 - q < (s + 1 + Real.sqrt ((s - 1) ^ 2 + 2 * c * s)) / 2
  linarith

/-- If `3 ≤ χ`, `G.IsNClique χ C`, and `cliqueThreshA χ < s`, then
`G.leastAdjEigenvalue ^ 2 < upperEigenSqBound χ s`. -/
theorem leastAdjEigenvalue_sq_lt_upperEigenSqBound_of_cliqueThreshA_lt {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {χ : ℕ} {C : Finset V}
    (hχ : 3 ≤ χ) (hC : G.IsNClique χ C)
    (hsA : cliqueThreshA χ < ((G.edgeFinset.card - χ.choose 2 : ℕ) : ℝ)) :
    G.leastAdjEigenvalue ^ 2 <
      upperEigenSqBound χ ((G.edgeFinset.card - χ.choose 2 : ℕ) : ℝ) :=
  (leastAdjEigenvalue_sq_le_sub_of_isNClique G hC).trans_lt
    (sub_cut_lt_upperEigenSqBound_of_cliqueThreshR_lt hχ
      (lt_of_le_of_lt (cliqueThreshR_le_cliqueThreshA hχ) hsA))

end LargeSRegime

/-! ### 5. Assembly of Case 1 (`ω(G) = χ`, `χ ≥ 3`) -/

section MainCliqueCase

/-- For `3 ≤ χ`, if `G` contains a `χ`-clique and `1 ≤ |E(G)| - C(χ, 2)`, then
`G.leastAdjEigenvalue ^ 2 < upperEigenSqBound χ (|E(G)| - C(χ, 2))`. -/
theorem leastAdjEigenvalue_sq_lt_upperEigenSqBound_of_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {χ : ℕ} {C : Finset V} (hχ : 3 ≤ χ)
    (hC : G.IsNClique χ C) (hs : 1 ≤ G.edgeFinset.card - χ.choose 2) :
    G.leastAdjEigenvalue ^ 2 <
      upperEigenSqBound χ ((G.edgeFinset.card - χ.choose 2 : ℕ) : ℝ) := by
  by_cases hsA : ((G.edgeFinset.card - χ.choose 2 : ℕ) : ℝ) ≤ cliqueThreshA χ
  · exact leastAdjEigenvalue_sq_lt_upperEigenSqBound_of_le_cliqueThreshA hχ hC hs hsA
  · exact leastAdjEigenvalue_sq_lt_upperEigenSqBound_of_cliqueThreshA_lt hχ hC (lt_of_not_ge hsA)

/-- Spectral-chromatic bound and equality characterization when `ω(G) = χ` and `χ ≥ 3`: if
`3 ≤ G.chromaticNumber.toNat` and `G.cliqueNum = G.chromaticNumber.toNat`, then
`λ(G)^2 ≤ U_χ(s)` where `s = |E(G)| - C(χ, 2)`, with equality if and only if `χ ≤ |V|` and
`G ≃g K_χ ⊕g (|V| - χ)K_1`. -/
theorem clique_case_bound_and_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hχ : 3 ≤ G.chromaticNumber.toNat)
    (hω : G.cliqueNum = G.chromaticNumber.toNat) :
    let χ := G.chromaticNumber.toNat
    let s : ℕ := G.edgeFinset.card - χ.choose 2
    G.leastAdjEigenvalue ^ 2 ≤ upperEigenSqBound χ (s : ℝ) ∧
      (G.leastAdjEigenvalue ^ 2 = upperEigenSqBound χ (s : ℝ) ↔
        (χ ≤ Fintype.card V ∧
          Nonempty (G ≃g SimpleGraph.completeGraph (Fin χ) ⊕g
            (⊥ : SimpleGraph (Fin (Fintype.card V - χ)))))) := by
  intro χ s
  obtain ⟨C, hC⟩ := G.exists_isNClique_cliqueNum
  have hC' : G.IsNClique χ C := by dsimp [χ]; rwa [← hω]
  have hchoose := choose_two_le_card_edgeFinset_of_isNClique hC'
  rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
  · obtain ⟨hcard, ⟨e⟩⟩ :=
      iso_completeGraph_sum_bot_of_isNClique_of_card_edgeFinset_le hC' (by omega)
    have hlam_sq := leastAdjEigenvalue_sq_eq_one_of_iso_completeGraph_sum_bot (by omega) e
    have hU0 : upperEigenSqBound χ (s : ℝ) = 1 := by
      rw [hs0, Nat.cast_zero, upperEigenSqBound_zero]
    rw [hlam_sq, hU0]
    exact ⟨le_rfl, iff_of_true rfl ⟨hcard, ⟨e⟩⟩⟩
  · have hlt := leastAdjEigenvalue_sq_lt_upperEigenSqBound_of_pos hχ hC' hs_pos
    refine ⟨hlt.le, ⟨fun heq ↦ absurd heq hlt.ne, ?_⟩⟩
    rintro ⟨_, ⟨e⟩⟩
    have hcard_eq : G.edgeFinset.card = χ.choose 2 := by
      rw [SimpleGraph.Iso.card_edgeFinset_eq e, card_edgeFinset_completeGraph_sum_bot]
    omega

end MainCliqueCase

end Papers.arxiv_2608_03271
