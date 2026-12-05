module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kübra Tanınmış, Elisabeth Gaar, Jon
   Lee, Ivana Ljubić, Markus Sinnl, "On solving integer bilevel optimization problems with a
   non-convex quadratic follower objective function using disjunctive cuts", arXiv:2610.01197,
   https://arxiv.org/abs/2610.01197v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_01197.DisjunctiveCuts

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Order.Compact

/-!
# CGLP Strong Duality, Normalized Attainment, and Extreme-Point Cut Separation

This module formalizes the convex-hull characterization of the primal perspective extended
formulation, Farkas strong duality for the cut generating linear program, compact optimal
attainment under `L₁` multiplier normalization, and the extreme-point disjunctive cut separation
theorems from Sections 2.4 and 2.5 of Tanınmış, Gaar, Lee, Ljubić, and Sinnl (`arXiv:2610.01197`).

## Main declarations

- `NodeRelaxation.mem_convexHull_disjunct_imp_exists_primal_on`,
  `NodeRelaxation.exists_primal_iff_mem_convexHull_on`,
  `NodeRelaxation.exists_primal_iff_mem_convexHull`: equivalence between primal perspective LP
  feasibility and membership in the disjunctive convex hull `conv(⋃ k, P ∩ D_k(Δŷ))`.
- `NodeRelaxation.not_exists_primal_of_extremePoint_on`,
  `NodeRelaxation.not_exists_primal_of_extremePoint`: primal CGLP infeasibility at any extreme
  point of a node relaxation `P` lying outside every active disjunct (without requiring
  boundedness of `ccrSLR`).
- `NodeRelaxation.cglp_farkas_on`, `NodeRelaxation.cglp_farkas`,
  `NodeRelaxation.cglp_unbounded_of_infeasible_on`, `NodeRelaxation.cglp_unbounded_of_infeasible`,
  `NodeRelaxation.cglp_norm_attains_pos_max_of_infeasible_on`,
  `NodeRelaxation.cglp_norm_attains_pos_max_of_infeasible`: Farkas alternative, dual cone
  unboundedness, and finite optimal attainment of the `L₁`-normalized CGLP.
- `NodeRelaxation.thm_separation_on`, `NodeRelaxation.thm_separation`,
  `NodeRelaxation.exists_violated_cglp_cut_of_bilevelInfeasible`: active-subset and full-index-set
  separation theorems guaranteeing a violated valid disjunctive cut at any extreme point in
  `int(T⁺(Δŷ))` and at any bilevel-infeasible extreme point of `P`.

## Source correspondence

- `\label{primalcglp}` (`arxiv.tex` lines 464–499):
  `NodeRelaxation.mem_convexHull_disjunct_imp_exists_primal_on`,
  `NodeRelaxation.exists_primal_iff_mem_convexHull_on`,
  `NodeRelaxation.exists_primal_iff_mem_convexHull`.
- `\label{eq:CGLP}` (`arxiv.tex` lines 485–506, 550–551):
  `NodeRelaxation.cglp_farkas_on`, `NodeRelaxation.cglp_farkas`,
  `NodeRelaxation.cglp_unbounded_of_infeasible_on`, `NodeRelaxation.cglp_unbounded_of_infeasible`,
  `NodeRelaxation.cglp_norm_attains_pos_max_of_infeasible_on`,
  `NodeRelaxation.cglp_norm_attains_pos_max_of_infeasible`.
- `\label{thm:separation}` (`arxiv.tex` lines 536–558, Theorem 6):
  `NodeRelaxation.not_exists_primal_of_extremePoint_on`,
  `NodeRelaxation.not_exists_primal_of_extremePoint`,
  `NodeRelaxation.thm_separation_on`, `NodeRelaxation.thm_separation`,
  `NodeRelaxation.exists_violated_cglp_cut_of_bilevelInfeasible`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_01197

open scoped Matrix
open Set

/-! ### Primal extended formulation and disjunctive convex hull -/

section PrimalConvexHull

variable {n₁ n₂ m₁ m₂ mCut : ℕ}

private lemma single_primal_feasible_on (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)
    {active : Finset (DisjunctIdx m₂ n₂)} {Δŷ : Fin n₂ → ℤ}
    {k₀ : DisjunctIdx m₂ n₂} (hk₀ : k₀ ∈ active)
    {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)}
    (hzP : z ∈ Rnode.carrier) (hzD : z ∈ Rnode.prob.disjunct Δŷ k₀) :
    ∃ u : CGLPPrimalSol n₁ n₂ m₂, Rnode.IsCGLPPrimalFeasibleOn active Δŷ z u := by
  classical
  let u : CGLPPrimalSol n₁ n₂ m₂ :=
    { xCopy := fun k ↦ if k = k₀ then z.1 else 0
      yCopy := fun k ↦ if k = k₀ then z.2 else 0
      lam := fun k ↦ if k = k₀ then 1 else 0 }
  obtain ⟨hzSLR, hzCut⟩ := Rnode.mem_carrier_iff.mp hzP
  obtain ⟨hzL, hzF⟩ := Rnode.prob.mem_slrRel_iff.mp hzSLR
  have hzL' := Rnode.prob.leaderConstr_iff.mp hzL
  obtain ⟨hzF1, hzF2⟩ := Rnode.prob.followerConstrReal_iff.mp hzF
  have hzD' := Rnode.prob.mem_disjunct_iff.mp hzD
  refine ⟨u, (Rnode.isCGLPPrimalFeasibleOn_def active Δŷ z u).symm ▸
    ⟨by simp [u, hk₀], by simp [u, hk₀], by simp [u, hk₀], fun k _ ↦ ?_⟩⟩
  by_cases hkk : k = k₀
  · subst hkk
    simp only [u, ↓reduceIte, one_mul, zero_le_one, and_true]
    exact ⟨hzL', hzF1, fun j ↦ (hzF2 j).1, fun j ↦ (hzF2 j).2, hzCut, hzD'⟩
  · simp [u, hkk]

private lemma convex_primal_feasible_set_on (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)
    (active : Finset (DisjunctIdx m₂ n₂)) (Δŷ : Fin n₂ → ℤ) :
    Convex ℝ {z | ∃ u : CGLPPrimalSol n₁ n₂ m₂, Rnode.IsCGLPPrimalFeasibleOn active Δŷ z u} := by
  rintro z₁ ⟨u₁, hu₁⟩ z₂ ⟨u₂, hu₂⟩ a b ha hb hab
  rw [Rnode.isCGLPPrimalFeasibleOn_def] at hu₁ hu₂
  obtain ⟨hx₁, hy₁, hl₁, hk₁⟩ := hu₁
  obtain ⟨hx₂, hy₂, hl₂, hk₂⟩ := hu₂
  let u : CGLPPrimalSol n₁ n₂ m₂ :=
    { xCopy := fun k ↦ a • u₁.xCopy k + b • u₂.xCopy k
      yCopy := fun k ↦ a • u₁.yCopy k + b • u₂.yCopy k
      lam := fun k ↦ a * u₁.lam k + b * u₂.lam k }
  refine ⟨u, ?_⟩
  rw [Rnode.isCGLPPrimalFeasibleOn_def]
  refine ⟨?_, ?_, ?_, fun k hk ↦ ?_⟩
  · simp only [u, Finset.sum_add_distrib, ← Finset.smul_sum, hx₁, hx₂, Prod.fst_add, Prod.smul_fst]
  · simp only [u, Finset.sum_add_distrib, ← Finset.smul_sum, hy₁, hy₂, Prod.snd_add, Prod.smul_snd]
  · simp only [u, Finset.sum_add_distrib, ← Finset.mul_sum, hl₁, hl₂, mul_one, hab]
  · obtain ⟨hM₁, hA₁, hlo₁, hhi₁, hC₁, hD₁, hnn₁⟩ := hk₁ k hk
    obtain ⟨hM₂, hA₂, hlo₂, hhi₂, hC₂, hD₂, hnn₂⟩ := hk₂ k hk
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, ?_,
      add_nonneg (mul_nonneg ha hnn₁) (mul_nonneg hb hnn₂)⟩
    · simp only [u, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left (hM₁ i) ha, mul_le_mul_of_nonneg_left (hM₂ i) hb]
    · simp only [u, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left (hA₁ i) ha, mul_le_mul_of_nonneg_left (hA₂ i) hb]
    · simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left (hlo₁ j) ha, mul_le_mul_of_nonneg_left (hlo₂ j) hb]
    · simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left (hhi₁ j) ha, mul_le_mul_of_nonneg_left (hhi₂ j) hb]
    · simp only [u, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left (hC₁ i) ha, mul_le_mul_of_nonneg_left (hC₂ i) hb]
    · simp only [u, dotProduct_add, dotProduct_smul, smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left hD₁ ha, mul_le_mul_of_nonneg_left hD₂ hb]

/-- Every point in `conv(⋃ k ∈ active, P ∩ D_k(Δŷ))` admits a feasible solution to the primal
perspective extended formulation on `active`. -/
theorem NodeRelaxation.mem_convexHull_disjunct_imp_exists_primal_on
    (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)
    {active : Finset (DisjunctIdx m₂ n₂)} {Δŷ : Fin n₂ → ℤ}
    {zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)}
    (hz : zStar ∈ convexHull ℝ (⋃ k ∈ active, Rnode.carrier ∩ Rnode.prob.disjunct Δŷ k)) :
    ∃ u : CGLPPrimalSol n₁ n₂ m₂, Rnode.IsCGLPPrimalFeasibleOn active Δŷ zStar u := by
  refine convexHull_min ?_ (convex_primal_feasible_set_on Rnode active Δŷ) hz
  intro z hzMem
  simp only [mem_iUnion] at hzMem
  obtain ⟨k₀, hk₀, hzP, hzD⟩ := hzMem
  exact single_primal_feasible_on Rnode hk₀ hzP hzD

private lemma unscale_copy_mem_inter (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)
    {active : Finset (DisjunctIdx m₂ n₂)} {Δŷ : Fin n₂ → ℤ}
    {zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} {u : CGLPPrimalSol n₁ n₂ m₂}
    (hprim : Rnode.IsCGLPPrimalFeasibleOn active Δŷ zStar u)
    {k : DisjunctIdx m₂ n₂} (hk : k ∈ active) (hpos : 0 < u.lam k) :
    ((u.lam k)⁻¹ • u.xCopy k, (u.lam k)⁻¹ • u.yCopy k) ∈
      Rnode.carrier ∩ Rnode.prob.disjunct Δŷ k := by
  rw [Rnode.isCGLPPrimalFeasibleOn_def] at hprim
  obtain ⟨hM, hA, hlo, hhi, hC, hD, _⟩ := hprim.2.2.2 k hk
  have hinv_nn : 0 ≤ (u.lam k)⁻¹ := inv_nonneg.mpr hpos.le
  have hcancel (c : ℝ) : (u.lam k)⁻¹ * (u.lam k * c) = c := by
    rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  refine ⟨Rnode.mem_carrier_iff.mpr ⟨Rnode.prob.mem_slrRel_iff.mpr
    ⟨Rnode.prob.leaderConstr_iff.mpr fun i ↦ ?_,
      Rnode.prob.followerConstrReal_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ⟨?_, ?_⟩⟩⟩, fun i ↦ ?_⟩,
    Rnode.prob.mem_disjunct_iff.mpr ?_⟩
  · simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (hM i) hinv_nn, hcancel (Rnode.prob.h i)]
  · simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (hA i) hinv_nn, hcancel (Rnode.prob.f i : ℝ)]
  · simp only [Pi.smul_apply, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (hlo j) hinv_nn, hcancel (Rnode.prob.ℓ j : ℝ)]
  · simp only [Pi.smul_apply, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (hhi j) hinv_nn, hcancel (Rnode.prob.u j : ℝ)]
  · simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (hC i) hinv_nn, hcancel (Rnode.rcut i)]
  · simp only [dotProduct_smul, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left hD hinv_nn, hcancel (Rnode.prob.disjunctRhs Δŷ k)]

private lemma primal_split_pos_zer (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)
    {active : Finset (DisjunctIdx m₂ n₂)} {Δŷ : Fin n₂ → ℤ}
    {zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} {u : CGLPPrimalSol n₁ n₂ m₂}
    (hprim : Rnode.IsCGLPPrimalFeasibleOn active Δŷ zStar u) :
    ∃ w r : (Fin n₁ → ℝ) × (Fin n₂ → ℝ),
      w + r = zStar ∧
      w ∈ convexHull ℝ (⋃ k ∈ active, Rnode.carrier ∩ Rnode.prob.disjunct Δŷ k) ∧
      (∀ z₀ ∈ Rnode.carrier, ∀ t : ℝ, 0 ≤ t → z₀ + t • r ∈ Rnode.carrier) := by
  classical
  obtain ⟨hxSum, hySum, hlamSum, hkPrim⟩ :=
    Rnode.isCGLPPrimalFeasibleOn_def active Δŷ zStar u ▸ hprim
  let pos := active.filter (fun k ↦ 0 < u.lam k)
  let zer := active.filter (fun k ↦ ¬ 0 < u.lam k)
  let w : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) := (∑ k ∈ pos, u.xCopy k, ∑ k ∈ pos, u.yCopy k)
  let r : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) := (∑ k ∈ zer, u.xCopy k, ∑ k ∈ zer, u.yCopy k)
  have hzer_lam : ∀ k ∈ zer, u.lam k = 0 := fun k hk ↦
    le_antisymm (not_lt.mp (Finset.mem_filter.mp hk).2)
      (hkPrim k (Finset.mem_filter.mp hk).1).2.2.2.2.2.2
  have hzer_y : ∀ k ∈ zer, u.yCopy k = 0 := fun k hk ↦ by
    obtain ⟨_, _, hlo, hhi, _, _, _⟩ := hkPrim k (Finset.mem_filter.mp hk).1
    ext j
    have h1 := hlo j; have h2 := hhi j
    rw [hzer_lam k hk, zero_mul] at h1 h2
    exact le_antisymm h2 h1
  have hwr : w + r = zStar := Prod.ext
    (by change (∑ k ∈ pos, u.xCopy k) + (∑ k ∈ zer, u.xCopy k) = zStar.1
        rw [Finset.sum_filter_add_sum_filter_not, hxSum])
    (by change (∑ k ∈ pos, u.yCopy k) + (∑ k ∈ zer, u.yCopy k) = zStar.2
        rw [Finset.sum_filter_add_sum_filter_not, hySum])
  have hpos_sum_lam : ∑ k ∈ pos, u.lam k = 1 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not active (fun k ↦ 0 < u.lam k) u.lam
    have h0 : ∑ k ∈ zer, u.lam k = 0 := Finset.sum_eq_zero hzer_lam
    change (∑ k ∈ pos, u.lam k) + (∑ k ∈ zer, u.lam k) = ∑ k ∈ active, u.lam k at hsplit
    linarith
  have hw_conv : w ∈ convexHull ℝ (⋃ k ∈ active, Rnode.carrier ∩ Rnode.prob.disjunct Δŷ k) := by
    let p := fun k ↦ ((u.lam k)⁻¹ • u.xCopy k, (u.lam k)⁻¹ • u.yCopy k)
    have hw_eq : w = ∑ k ∈ pos, u.lam k • p k := by
      have hterm : ∀ k ∈ pos, u.lam k • p k = (u.xCopy k, u.yCopy k) := fun k hk ↦ by
        have hpos_k : 0 < u.lam k := (Finset.mem_filter.mp hk).2
        ext j <;> simp [p, smul_smul, mul_inv_cancel₀ hpos_k.ne']
      rw [Finset.sum_congr rfl hterm]
      ext j <;> simp [w, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
    rw [hw_eq]
    refine (convex_convexHull ℝ _).sum_mem
      (fun k hk ↦ (Finset.mem_filter.mp hk).2.le) hpos_sum_lam fun k hk ↦ ?_
    obtain ⟨hkAct, hpos_k⟩ := Finset.mem_filter.mp hk
    exact subset_convexHull ℝ _
      (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hkAct, unscale_copy_mem_inter Rnode hprim hkAct hpos_k⟩⟩)
  refine ⟨w, r, hwr, hw_conv, fun z₀ hz₀ t ht ↦ ?_⟩
  obtain ⟨hzSLR, hzCut⟩ := Rnode.mem_carrier_iff.mp hz₀
  obtain ⟨hzL, hzF⟩ := Rnode.prob.mem_slrRel_iff.mp hzSLR
  have hzL' := Rnode.prob.leaderConstr_iff.mp hzL
  obtain ⟨hzF1, hzF2⟩ := Rnode.prob.followerConstrReal_iff.mp hzF
  have hr2 : r.2 = 0 := Finset.sum_eq_zero hzer_y
  have hz2_eq : (z₀ + t • r).2 = z₀.2 := by simp [hr2]
  have hmat_nn {m : ℕ} (M : Matrix (Fin m) (Fin n₁) ℝ) (N : Matrix (Fin m) (Fin n₂) ℝ)
      (rhs : Fin m → ℝ)
      (hrow : ∀ k ∈ active, ∀ i, u.lam k * rhs i ≤ (M *ᵥ u.xCopy k) i + (N *ᵥ u.yCopy k) i)
      (i : Fin m) : 0 ≤ (M *ᵥ r.1) i := by
    change 0 ≤ (M *ᵥ ∑ k ∈ zer, u.xCopy k) i
    rw [Matrix.mulVec_sum, Finset.sum_apply]
    refine Finset.sum_nonneg fun k hk ↦ ?_
    have hm := hrow k (Finset.mem_filter.mp hk).1 i
    rw [hzer_lam k hk, hzer_y k hk, zero_mul, Matrix.mulVec_zero, Pi.zero_apply, add_zero] at hm
    exact hm
  rw [Rnode.mem_carrier_iff]
  refine ⟨Rnode.prob.mem_slrRel_iff.mpr ⟨Rnode.prob.leaderConstr_iff.mpr fun i ↦ ?_,
    Rnode.prob.followerConstrReal_iff.mpr ⟨fun i ↦ ?_, fun j ↦ hz2_eq ▸ hzF2 j⟩⟩, fun i ↦ ?_⟩
  · rw [hz2_eq]
    simp only [Prod.fst_add, Prod.smul_fst, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    linarith [hzL' i, mul_nonneg ht (hmat_nn Rnode.prob.M Rnode.prob.N Rnode.prob.h
      (fun k hk ↦ (hkPrim k hk).1) i)]
  · rw [hz2_eq]
    simp only [Prod.fst_add, Prod.smul_fst, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    linarith [hzF1 i, mul_nonneg ht (hmat_nn (Rnode.prob.A.map Int.cast)
      (Rnode.prob.B.map Int.cast) (fun i ↦ (Rnode.prob.f i : ℝ))
      (fun k hk ↦ (hkPrim k hk).2.1) i)]
  · rw [hz2_eq]
    simp only [Prod.fst_add, Prod.smul_fst, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    linarith [hzCut i, mul_nonneg ht (hmat_nn Rnode.Pcut Rnode.Qcut Rnode.rcut
      (fun k hk ↦ (hkPrim k hk).2.2.2.2.1) i)]

private lemma convexHull_disjunct_subset_carrier (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)
    (active : Finset (DisjunctIdx m₂ n₂)) (Δŷ : Fin n₂ → ℤ) :
    convexHull ℝ (⋃ k ∈ active, Rnode.carrier ∩ Rnode.prob.disjunct Δŷ k) ⊆ Rnode.carrier := by
  refine convexHull_min ?_ Rnode.convex_carrier
  intro z hz
  simp only [mem_iUnion] at hz
  obtain ⟨_, _, hzP, _⟩ := hz
  exact hzP

/-- Under `IsBoundedSLR`, feasibility of the primal perspective extended formulation on `active` is
equivalent to membership of `zStar` in `conv(⋃ k ∈ active, P ∩ D_k(Δŷ))`. -/
theorem NodeRelaxation.exists_primal_iff_mem_convexHull_on
    (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)
    {active : Finset (DisjunctIdx m₂ n₂)} {Δŷ : Fin n₂ → ℤ}
    {zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)}
    (hbdd : Rnode.prob.IsBoundedSLR) :
    (∃ u : CGLPPrimalSol n₁ n₂ m₂, Rnode.IsCGLPPrimalFeasibleOn active Δŷ zStar u) ↔
      zStar ∈ convexHull ℝ (⋃ k ∈ active, Rnode.carrier ∩ Rnode.prob.disjunct Δŷ k) := by
  refine ⟨?_, Rnode.mem_convexHull_disjunct_imp_exists_primal_on⟩
  rintro ⟨u, hprim⟩
  obtain ⟨w, r, hwr, hw_conv, hr_rec⟩ := primal_split_pos_zer Rnode hprim
  have hw_carrier : w ∈ Rnode.carrier :=
    convexHull_disjunct_subset_carrier Rnode active Δŷ hw_conv
  have hr_zero : r = 0 := by
    by_contra hr_ne
    have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr_ne
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (Rnode.prob.isBoundedSLR_iff.mp hbdd)
    let t : ℝ := (max C 0 + ‖w‖ + 1) / ‖r‖
    have ht_nn : 0 ≤ t := div_nonneg (by positivity) hr_pos.le
    have hnorm_le : ‖w + t • r‖ ≤ C :=
      hC _ (Rnode.carrier_subset_slrRel (hr_rec w hw_carrier t ht_nn))
    have htri : ‖t • r‖ ≤ ‖w + t • r‖ + ‖w‖ := by
      simpa [add_sub_cancel_left] using norm_sub_le (w + t • r) w
    rw [norm_smul, Real.norm_of_nonneg ht_nn, div_mul_cancel₀ _ hr_pos.ne'] at htri
    linarith [le_max_left C 0]
  rw [hr_zero, add_zero] at hwr
  exact hwr ▸ hw_conv

/-- Under `IsBoundedSLR`, feasibility of the primal perspective extended formulation over the full
disjunct index set is equivalent to membership of `zStar` in `conv(⋃ k, P ∩ D_k(Δŷ))`. -/
theorem NodeRelaxation.exists_primal_iff_mem_convexHull
    (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut) {Δŷ : Fin n₂ → ℤ}
    {zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)}
    (hbdd : Rnode.prob.IsBoundedSLR) :
    (∃ u : CGLPPrimalSol n₁ n₂ m₂, Rnode.IsCGLPPrimalFeasible Δŷ zStar u) ↔
      zStar ∈ convexHull ℝ (⋃ k : DisjunctIdx m₂ n₂, Rnode.carrier ∩ Rnode.prob.disjunct Δŷ k) := by
  have heq : (⋃ k : DisjunctIdx m₂ n₂, Rnode.carrier ∩ Rnode.prob.disjunct Δŷ k) =
      ⋃ k ∈ (Finset.univ : Finset (DisjunctIdx m₂ n₂)),
        Rnode.carrier ∩ Rnode.prob.disjunct Δŷ k := by ext z; simp
  rw [heq, ← Rnode.exists_primal_iff_mem_convexHull_on hbdd]
  simp

/-! ### Extreme-point primal CGLP infeasibility without boundedness -/

/-- At any extreme point `zStar` of `P` that violates every active disjunct `D_k(Δŷ)`
(`k ∈ active`), the primal perspective extended formulation on `active` is infeasible (without
requiring `IsBoundedSLR`). -/
theorem NodeRelaxation.not_exists_primal_of_extremePoint_on
    (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)
    {active : Finset (DisjunctIdx m₂ n₂)} {Δŷ : Fin n₂ → ℤ}
    {zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)}
    (hext : zStar ∈ Set.extremePoints ℝ Rnode.carrier)
    (hnotD : ∀ k ∈ active, zStar ∉ Rnode.prob.disjunct Δŷ k) :
    ¬ ∃ u : CGLPPrimalSol n₁ n₂ m₂, Rnode.IsCGLPPrimalFeasibleOn active Δŷ zStar u := by
  rintro ⟨u, hprim⟩
  obtain ⟨w, r, hwr, hw_conv, hr_rec⟩ := primal_split_pos_zer Rnode hprim
  have hw_carrier : w ∈ Rnode.carrier :=
    convexHull_disjunct_subset_carrier Rnode active Δŷ hw_conv
  have hr_zero : r = 0 := by
    by_contra hr_ne
    have hw2r_carrier : w + (2 : ℝ) • r ∈ Rnode.carrier :=
      hr_rec w hw_carrier 2 (by norm_num)
    have hseg : zStar ∈ openSegment ℝ w (w + (2 : ℝ) • r) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      calc
        (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • (w + (2 : ℝ) • r)
            = ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • w + ((1 / 2 : ℝ) * 2) • r := by
              rw [smul_add, ← add_assoc, ← add_smul, smul_smul]
        _ = w + r := by norm_num
        _ = zStar := hwr
    have hweq : w = zStar :=
      (mem_extremePoints_iff_left.mp hext).2 w hw_carrier (w + (2 : ℝ) • r) hw2r_carrier hseg
    rw [hweq] at hwr
    exact hr_ne (add_left_cancel (hwr.trans (add_zero zStar).symm))
  rw [hr_zero, add_zero] at hwr
  exact Rnode.not_mem_convexHull_disjunct_of_extremePoint_on hext hnotD (hwr ▸ hw_conv)

/-- At any extreme point `zStar` of `P` that violates every disjunct `D_k(Δŷ)`, the primal
perspective extended formulation over the full disjunct index set is infeasible. -/
theorem NodeRelaxation.not_exists_primal_of_extremePoint
    (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut) {Δŷ : Fin n₂ → ℤ}
    {zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)}
    (hext : zStar ∈ Set.extremePoints ℝ Rnode.carrier)
    (hnotD : ∀ k : DisjunctIdx m₂ n₂, zStar ∉ Rnode.prob.disjunct Δŷ k) :
    ¬ ∃ u : CGLPPrimalSol n₁ n₂ m₂, Rnode.IsCGLPPrimalFeasible Δŷ zStar u := by
  rintro ⟨u, hprim⟩
  exact Rnode.not_exists_primal_of_extremePoint_on hext (fun k _ ↦ hnotD k)
    ⟨u, (Rnode.isCGLPPrimalFeasible_iff_univ Δŷ zStar u).mp hprim⟩

end PrimalConvexHull

/-! ### Farkas strong duality and compact normalized attainment -/

section FarkasAndAttainment

variable {n₁ n₂ m₁ m₂ mCut : ℕ}

private abbrev GlobalRow (n₁ n₂ : ℕ) : Type :=
  (Fin n₁ ⊕ Fin n₁) ⊕ (Fin n₂ ⊕ Fin n₂) ⊕ (Unit ⊕ Unit)

private abbrev LocalRow (m₁ m₂ n₂ mCut : ℕ) : Type :=
  (Fin m₁ ⊕ Fin m₂) ⊕ (Fin n₂ ⊕ Fin n₂) ⊕ (Fin mCut ⊕ Unit ⊕ Unit)

private abbrev LocalCol (n₁ n₂ : ℕ) : Type :=
  Fin n₁ ⊕ Fin n₂ ⊕ Unit

private def globalEntry {n₁ n₂ : ℕ} : GlobalRow n₁ n₂ → LocalCol n₁ n₂ → ℝ
  | Sum.inl (Sum.inl j₁), Sum.inl j => if j = j₁ then -1 else 0
  | Sum.inl (Sum.inr j₁), Sum.inl j => if j = j₁ then 1 else 0
  | Sum.inr (Sum.inl (Sum.inl j₂)), Sum.inr (Sum.inl j) => if j = j₂ then -1 else 0
  | Sum.inr (Sum.inl (Sum.inr j₂)), Sum.inr (Sum.inl j) => if j = j₂ then 1 else 0
  | Sum.inr (Sum.inr (Sum.inl ())), Sum.inr (Sum.inr ()) => -1
  | Sum.inr (Sum.inr (Sum.inr ())), Sum.inr (Sum.inr ()) => 1
  | _, _ => 0

private def globalRhs {n₁ n₂ : ℕ} (zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :
    GlobalRow n₁ n₂ → ℝ
  | Sum.inl (Sum.inl j₁) => -zStar.1 j₁
  | Sum.inl (Sum.inr j₁) => zStar.1 j₁
  | Sum.inr (Sum.inl (Sum.inl j₂)) => -zStar.2 j₂
  | Sum.inr (Sum.inl (Sum.inr j₂)) => zStar.2 j₂
  | Sum.inr (Sum.inr (Sum.inl ())) => -1
  | Sum.inr (Sum.inr (Sum.inr ())) => 1

private def localEntry (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut) (Δŷ : Fin n₂ → ℤ)
    (k : DisjunctIdx m₂ n₂) : LocalRow m₁ m₂ n₂ mCut → LocalCol n₁ n₂ → ℝ
  | Sum.inl (Sum.inl i), Sum.inl j => -Rnode.prob.M i j
  | Sum.inl (Sum.inl i), Sum.inr (Sum.inl j) => -Rnode.prob.N i j
  | Sum.inl (Sum.inl i), Sum.inr (Sum.inr ()) => Rnode.prob.h i
  | Sum.inl (Sum.inr i), Sum.inl j => -(Rnode.prob.A i j : ℝ)
  | Sum.inl (Sum.inr i), Sum.inr (Sum.inl j) => -(Rnode.prob.B i j : ℝ)
  | Sum.inl (Sum.inr i), Sum.inr (Sum.inr ()) => (Rnode.prob.f i : ℝ)
  | Sum.inr (Sum.inl (Sum.inl j₀)), Sum.inr (Sum.inl j) => if j = j₀ then -1 else 0
  | Sum.inr (Sum.inl (Sum.inl j₀)), Sum.inr (Sum.inr ()) => (Rnode.prob.ℓ j₀ : ℝ)
  | Sum.inr (Sum.inl (Sum.inr j₀)), Sum.inr (Sum.inl j) => if j = j₀ then 1 else 0
  | Sum.inr (Sum.inl (Sum.inr j₀)), Sum.inr (Sum.inr ()) => -(Rnode.prob.u j₀ : ℝ)
  | Sum.inr (Sum.inr (Sum.inl i)), Sum.inl j => -Rnode.Pcut i j
  | Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inl j) => -Rnode.Qcut i j
  | Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inr ()) => Rnode.rcut i
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))), Sum.inl j => -Rnode.prob.disjunctRowG k j
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))), Sum.inr (Sum.inl j) =>
      -Rnode.prob.disjunctRowH Δŷ k j
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))), Sum.inr (Sum.inr ()) =>
      Rnode.prob.disjunctRhs Δŷ k
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))), Sum.inr (Sum.inr ()) => -1
  | _, _ => 0

private def farkasMat (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)
    (active : Finset (DisjunctIdx m₂ n₂)) (Δŷ : Fin n₂ → ℤ) :
    Matrix
      (GlobalRow n₁ n₂ ⊕ ({k // k ∈ active} × LocalRow m₁ m₂ n₂ mCut))
      ({k // k ∈ active} × LocalCol n₁ n₂) ℝ :=
  Matrix.of fun r c ↦
    match r with
    | Sum.inl gr => globalEntry gr c.2
    | Sum.inr (k, lr) => if k = c.1 then localEntry Rnode Δŷ k.1 lr c.2 else 0

private def farkasRhs (active : Finset (DisjunctIdx m₂ n₂))
    (zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :
    GlobalRow n₁ n₂ ⊕ ({k // k ∈ active} × LocalRow m₁ m₂ n₂ mCut) → ℝ
  | Sum.inl gr => globalRhs zStar gr
  | Sum.inr _ => 0

private lemma localEntry_mulVec_le_zero_imp (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)
    (Δŷ : Fin n₂ → ℤ) (k : DisjunctIdx m₂ n₂)
    (xk : Fin n₁ → ℝ) (yk : Fin n₂ → ℝ) (lk : ℝ)
    (h : ∀ lr : LocalRow m₁ m₂ n₂ mCut,
      (∑ lc : LocalCol n₁ n₂,
        localEntry Rnode Δŷ k lr lc *
          (match lc with
          | Sum.inl j => xk j
          | Sum.inr (Sum.inl j) => yk j
          | Sum.inr (Sum.inr ()) => lk)) ≤ 0) :
    (∀ i, lk * Rnode.prob.h i ≤ (Rnode.prob.M *ᵥ xk) i + (Rnode.prob.N *ᵥ yk) i) ∧
      (∀ i, lk * (Rnode.prob.f i : ℝ) ≤
        (Rnode.prob.A.map Int.cast *ᵥ xk) i + (Rnode.prob.B.map Int.cast *ᵥ yk) i) ∧
      (∀ j, lk * (Rnode.prob.ℓ j : ℝ) ≤ yk j) ∧
      (∀ j, yk j ≤ lk * (Rnode.prob.u j : ℝ)) ∧
      (∀ i, lk * Rnode.rcut i ≤ (Rnode.Pcut *ᵥ xk) i + (Rnode.Qcut *ᵥ yk) i) ∧
      (lk * Rnode.prob.disjunctRhs Δŷ k ≤
        Rnode.prob.disjunctRowG k ⬝ᵥ xk + Rnode.prob.disjunctRowH Δŷ k ⬝ᵥ yk) ∧
      0 ≤ lk := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, ?_, ?_⟩
  · have hi := h (Sum.inl (Sum.inl i))
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, localEntry, neg_mul,
      Finset.sum_neg_distrib] at hi
    simp only [Matrix.mulVec, dotProduct]; linarith
  · have hi := h (Sum.inl (Sum.inr i))
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, localEntry, neg_mul,
      Finset.sum_neg_distrib] at hi
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]; linarith
  · have hj := h (Sum.inr (Sum.inl (Sum.inl j)))
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, localEntry, zero_mul,
      Finset.sum_const_zero, zero_add, ite_mul, neg_mul, one_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hj
    linarith
  · have hj := h (Sum.inr (Sum.inl (Sum.inr j)))
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, localEntry, zero_mul,
      Finset.sum_const_zero, zero_add, ite_mul, one_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, neg_mul] at hj
    linarith
  · have hi := h (Sum.inr (Sum.inr (Sum.inl i)))
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, localEntry, neg_mul,
      Finset.sum_neg_distrib] at hi
    simp only [Matrix.mulVec, dotProduct]; linarith
  · have h0 := h (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, localEntry, neg_mul,
      Finset.sum_neg_distrib] at h0
    simp only [dotProduct]; linarith
  · have h0 := h (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, localEntry, zero_mul,
      Finset.sum_const_zero, zero_add, neg_mul, one_mul] at h0
    linarith

private lemma exists_primal_of_farkasMat_le (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)
    (active : Finset (DisjunctIdx m₂ n₂)) (Δŷ : Fin n₂ → ℤ)
    (zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ))
    (v : {k // k ∈ active} × LocalCol n₁ n₂ → ℝ)
    (hv : farkasMat Rnode active Δŷ *ᵥ v ≤ farkasRhs active zStar) :
    ∃ u : CGLPPrimalSol n₁ n₂ m₂, Rnode.IsCGLPPrimalFeasibleOn active Δŷ zStar u := by
  classical
  let u : CGLPPrimalSol n₁ n₂ m₂ :=
    { xCopy := fun k ↦ if hk : k ∈ active then fun j ↦ v (⟨k, hk⟩, Sum.inl j) else 0
      yCopy := fun k ↦ if hk : k ∈ active then fun j ↦ v (⟨k, hk⟩, Sum.inr (Sum.inl j)) else 0
      lam := fun k ↦ if hk : k ∈ active then v (⟨k, hk⟩, Sum.inr (Sum.inr ())) else 0 }
  refine ⟨u, ?_⟩
  rw [Rnode.isCGLPPrimalFeasibleOn_def]
  refine ⟨?_, ?_, ?_, fun k hk ↦ ?_⟩
  · ext j₁
    have hsum : (∑ k ∈ active, u.xCopy k j₁) = ∑ k : {k // k ∈ active}, v (k, Sum.inl j₁) := by
      rw [← Finset.sum_coe_sort active (fun k ↦ u.xCopy k j₁)]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [u, k.2]
    rw [Finset.sum_apply, hsum]
    have hpos := hv (Sum.inl (Sum.inl (Sum.inl j₁)))
    have hneg := hv (Sum.inl (Sum.inl (Sum.inr j₁)))
    simp only [Matrix.mulVec, dotProduct, farkasMat, Matrix.of_apply, farkasRhs,
      Fintype.sum_prod_type, Fintype.sum_sum_type, globalEntry, globalRhs,
      zero_mul, Finset.sum_const_zero, add_zero, ite_mul, neg_mul, one_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_neg_distrib] at hpos hneg
    linarith
  · ext j₂
    have hsum : (∑ k ∈ active, u.yCopy k j₂) =
        ∑ k : {k // k ∈ active}, v (k, Sum.inr (Sum.inl j₂)) := by
      rw [← Finset.sum_coe_sort active (fun k ↦ u.yCopy k j₂)]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [u, k.2]
    rw [Finset.sum_apply, hsum]
    have hpos := hv (Sum.inl (Sum.inr (Sum.inl (Sum.inl j₂))))
    have hneg := hv (Sum.inl (Sum.inr (Sum.inl (Sum.inr j₂))))
    simp only [Matrix.mulVec, dotProduct, farkasMat, Matrix.of_apply, farkasRhs,
      Fintype.sum_prod_type, Fintype.sum_sum_type, globalEntry, globalRhs,
      zero_mul, Finset.sum_const_zero, zero_add, add_zero, ite_mul, neg_mul, one_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_neg_distrib] at hpos hneg
    linarith
  · have hsum : (∑ k ∈ active, u.lam k) =
        ∑ k : {k // k ∈ active}, v (k, Sum.inr (Sum.inr ())) := by
      rw [← Finset.sum_coe_sort active u.lam]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [u, k.2]
    rw [hsum]
    have hpos := hv (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))
    have hneg := hv (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))
    simp only [Matrix.mulVec, dotProduct, farkasMat, Matrix.of_apply, farkasRhs,
      Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_unique, globalEntry, globalRhs,
      zero_mul, Finset.sum_const_zero, zero_add, neg_mul, one_mul,
      Finset.sum_neg_distrib] at hpos hneg
    linarith
  · have hux : u.xCopy k = fun j ↦ v (⟨k, hk⟩, Sum.inl j) := by simp [u, hk]
    have huy : u.yCopy k = fun j ↦ v (⟨k, hk⟩, Sum.inr (Sum.inl j)) := by simp [u, hk]
    have hul : u.lam k = v (⟨k, hk⟩, Sum.inr (Sum.inr ())) := by simp [u, hk]
    rw [hux, huy, hul]
    refine localEntry_mulVec_le_zero_imp Rnode Δŷ k _ _ _ fun lr ↦ ?_
    have hlr := hv (Sum.inr (⟨k, hk⟩, lr))
    simp only [Matrix.mulVec, dotProduct, farkasMat, Matrix.of_apply, farkasRhs,
      Fintype.sum_prod_type] at hlr
    have hsingle :
        (∑ k' : {k // k ∈ active}, ∑ lc : LocalCol n₁ n₂,
          (if (⟨k, hk⟩ : {k // k ∈ active}) = k' then localEntry Rnode Δŷ k lr lc else 0) *
            v (k', lc)) =
        ∑ lc : LocalCol n₁ n₂, localEntry Rnode Δŷ k lr lc * v (⟨k, hk⟩, lc) := by
      rw [Fintype.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro k' hk'
        simp [hk'.symm]
    rw [hsingle] at hlr
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun lc _ ↦ ?_)) hlr
    rcases lc with j | j | ⟨⟩ <;> rfl

/-- Farkas strong duality for the primal and dual CGLP over any active disjunct subset `active`:
primal CGLP is infeasible at `zStar` if and only if there exists a dual-feasible pair
`(cut, mult)` on `active` strictly separating `zStar` (`0 < cut.eval zStar`). -/
theorem NodeRelaxation.cglp_farkas_on (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)
    (active : Finset (DisjunctIdx m₂ n₂)) (Δŷ : Fin n₂ → ℤ)
    (zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :
    (¬ ∃ u : CGLPPrimalSol n₁ n₂ m₂, Rnode.IsCGLPPrimalFeasibleOn active Δŷ zStar u) ↔
      ∃ (cut : CGLPCut n₁ n₂) (mult : CGLPDualMult m₁ m₂ n₂ mCut),
        Rnode.IsCGLPDualFeasibleOn active Δŷ cut mult ∧ 0 < cut.eval zStar := by
  constructor
  · intro hinf
    have hnot_mat : ¬ ∃ v : {k // k ∈ active} × LocalCol n₁ n₂ → ℝ,
        farkasMat Rnode active Δŷ *ᵥ v ≤ farkasRhs active zStar :=
      fun ⟨v, hv⟩ ↦ hinf (exists_primal_of_farkasMat_le Rnode active Δŷ zStar v hv)
    have hdual_ex :
        ∃ w : GlobalRow n₁ n₂ ⊕ ({k // k ∈ active} × LocalRow m₁ m₂ n₂ mCut) → ℝ,
          0 ≤ w ∧ (farkasMat Rnode active Δŷ)ᵀ *ᵥ w = 0 ∧ w ⬝ᵥ farkasRhs active zStar < 0 := by
      by_contra hno
      exact hnot_mat (((farkasMat Rnode active Δŷ).exists_mulVec_le_iff_not_exists_dual
        (farkasRhs active zStar)).mpr hno)
    obtain ⟨w, hw0, hDw, hwd⟩ := hdual_ex
    classical
    let cut : CGLPCut n₁ n₂ :=
      { α := fun j ↦ w (Sum.inl (Sum.inl (Sum.inl j))) - w (Sum.inl (Sum.inl (Sum.inr j)))
        β := fun j ↦ w (Sum.inl (Sum.inr (Sum.inl (Sum.inl j)))) -
            w (Sum.inl (Sum.inr (Sum.inl (Sum.inr j))))
        γ := w (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))) -
            w (Sum.inl (Sum.inr (Sum.inr (Sum.inr ())))) }
    let mult : CGLPDualMult m₁ m₂ n₂ mCut :=
      { ρ := fun k ↦ if hk : k ∈ active then
            fun i ↦ w (Sum.inr (⟨k, hk⟩, Sum.inl (Sum.inl i))) else 0
        μ := fun k ↦ if hk : k ∈ active then
            fun i ↦ w (Sum.inr (⟨k, hk⟩, Sum.inl (Sum.inr i))) else 0
        η := fun k ↦ if hk : k ∈ active then
            fun j ↦ w (Sum.inr (⟨k, hk⟩, Sum.inr (Sum.inl (Sum.inl j)))) else 0
        ζ := fun k ↦ if hk : k ∈ active then
            fun j ↦ w (Sum.inr (⟨k, hk⟩, Sum.inr (Sum.inl (Sum.inr j)))) else 0
        χ := fun k ↦ if hk : k ∈ active then
            fun i ↦ w (Sum.inr (⟨k, hk⟩, Sum.inr (Sum.inr (Sum.inl i)))) else 0
        θ := fun k ↦ if hk : k ∈ active then
            w (Sum.inr (⟨k, hk⟩, Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))) else 0 }
    refine ⟨cut, mult, ?_, ?_⟩
    · rw [Rnode.isCGLPDualFeasibleOn_def]
      intro k hk
      have hcol (lc : LocalCol n₁ n₂) :
          (∑ gr : GlobalRow n₁ n₂, globalEntry gr lc * w (Sum.inl gr)) +
            (∑ lr : LocalRow m₁ m₂ n₂ mCut,
              localEntry Rnode Δŷ k lr lc * w (Sum.inr (⟨k, hk⟩, lr))) = 0 := by
        have hc := congr_fun hDw (⟨k, hk⟩, lc)
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, farkasMat, Matrix.of_apply,
          Pi.zero_apply] at hc
        rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hc
        have hsingle :
            (∑ k' : {k // k ∈ active}, ∑ lr : LocalRow m₁ m₂ n₂ mCut,
              (if k' = ⟨k, hk⟩ then localEntry Rnode Δŷ k'.1 lr lc else 0) *
                w (Sum.inr (k', lr))) =
            ∑ lr : LocalRow m₁ m₂ n₂ mCut,
              localEntry Rnode Δŷ k lr lc * w (Sum.inr (⟨k, hk⟩, lr)) := by
          rw [Fintype.sum_eq_single ⟨k, hk⟩]
          · simp
          · intro k' hk'
            simp [hk']
        rw [hsingle] at hc
        exact hc
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · ext j
        have hj := hcol (Sum.inl j)
        simp only [Fintype.sum_sum_type, Fintype.sum_unique, globalEntry, localEntry,
          zero_mul, Finset.sum_const_zero, add_zero, zero_add, ite_mul, neg_mul, one_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_neg_distrib] at hj
        simp only [cut, mult, hk, ↓reduceDIte, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
          smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply]
        linarith [mul_comm (Rnode.prob.disjunctRowG k j)
          (w (Sum.inr (⟨k, hk⟩, Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))]
      · ext j
        have hj := hcol (Sum.inr (Sum.inl j))
        simp only [Fintype.sum_sum_type, Fintype.sum_unique, globalEntry, localEntry,
          zero_mul, Finset.sum_const_zero, add_zero, zero_add, ite_mul, neg_mul, one_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_neg_distrib] at hj
        simp only [cut, mult, hk, ↓reduceDIte, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
          Pi.zero_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Matrix.map_apply]
        linarith [mul_comm (Rnode.prob.disjunctRowH Δŷ k j)
          (w (Sum.inr (⟨k, hk⟩, Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))]
      · have hl := hcol (Sum.inr (Sum.inr ()))
        have hσ : 0 ≤ w (Sum.inr (⟨k, hk⟩, Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))) := hw0 _
        simp only [Fintype.sum_sum_type, Fintype.sum_unique, globalEntry, localEntry,
          zero_mul, Finset.sum_const_zero, zero_add, neg_mul, one_mul,
          Finset.sum_neg_distrib] at hl
        simp only [cut, mult, hk, ↓reduceDIte, dotProduct]
        linarith
      · intro i; simpa [mult, hk] using hw0 (Sum.inr (⟨k, hk⟩, Sum.inl (Sum.inl i)))
      · intro i; simpa [mult, hk] using hw0 (Sum.inr (⟨k, hk⟩, Sum.inl (Sum.inr i)))
      · intro j; simpa [mult, hk] using hw0 (Sum.inr (⟨k, hk⟩, Sum.inr (Sum.inl (Sum.inl j))))
      · intro j; simpa [mult, hk] using hw0 (Sum.inr (⟨k, hk⟩, Sum.inr (Sum.inl (Sum.inr j))))
      · intro i; simpa [mult, hk] using hw0 (Sum.inr (⟨k, hk⟩, Sum.inr (Sum.inr (Sum.inl i))))
      · simpa [mult, hk] using hw0 (Sum.inr (⟨k, hk⟩, Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))
    · simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, farkasRhs,
        mul_zero, Finset.sum_const_zero, add_zero, globalRhs] at hwd
      rw [CGLPCut.eval_apply]
      have hα_dot : cut.α ⬝ᵥ zStar.1 =
          (∑ j : Fin n₁, w (Sum.inl (Sum.inl (Sum.inl j))) * zStar.1 j) -
            (∑ j : Fin n₁, w (Sum.inl (Sum.inl (Sum.inr j))) * zStar.1 j) := by
        simp only [cut, dotProduct, sub_mul, Finset.sum_sub_distrib]
      have hβ_dot : cut.β ⬝ᵥ zStar.2 =
          (∑ j : Fin n₂, w (Sum.inl (Sum.inr (Sum.inl (Sum.inl j)))) * zStar.2 j) -
            (∑ j : Fin n₂, w (Sum.inl (Sum.inr (Sum.inl (Sum.inr j)))) * zStar.2 j) := by
        simp only [cut, dotProduct, sub_mul, Finset.sum_sub_distrib]
      have hα_neg : (∑ j : Fin n₁, w (Sum.inl (Sum.inl (Sum.inl j))) * -zStar.1 j) =
          -(∑ j : Fin n₁, w (Sum.inl (Sum.inl (Sum.inl j))) * zStar.1 j) := by
        simp [mul_neg, Finset.sum_neg_distrib]
      have hβ_neg : (∑ j : Fin n₂, w (Sum.inl (Sum.inr (Sum.inl (Sum.inl j)))) * -zStar.2 j) =
          -(∑ j : Fin n₂, w (Sum.inl (Sum.inr (Sum.inl (Sum.inl j)))) * zStar.2 j) := by
        simp [mul_neg, Finset.sum_neg_distrib]
      dsimp only [cut]
      linarith
  · rintro ⟨cut, mult, hdual, hpos⟩ ⟨u, hprim⟩
    exact not_lt_of_ge (Rnode.cglp_weak_duality_on hprim hdual) hpos

/-- Farkas strong duality for the primal and dual CGLP over the full disjunct index set. -/
theorem NodeRelaxation.cglp_farkas (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)
    (Δŷ : Fin n₂ → ℤ) (zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :
    (¬ ∃ u : CGLPPrimalSol n₁ n₂ m₂, Rnode.IsCGLPPrimalFeasible Δŷ zStar u) ↔
      ∃ (cut : CGLPCut n₁ n₂) (mult : CGLPDualMult m₁ m₂ n₂ mCut),
        Rnode.IsCGLPDualFeasible Δŷ cut mult ∧ 0 < cut.eval zStar := by
  simpa using Rnode.cglp_farkas_on Finset.univ Δŷ zStar

private def scaleCut (t : ℝ) (cut : CGLPCut n₁ n₂) : CGLPCut n₁ n₂ where
  α := t • cut.α
  β := t • cut.β
  γ := t * cut.γ

private def scaleMult (t : ℝ) (mult : CGLPDualMult m₁ m₂ n₂ mCut) :
    CGLPDualMult m₁ m₂ n₂ mCut where
  ρ := fun k ↦ t • mult.ρ k
  μ := fun k ↦ t • mult.μ k
  η := fun k ↦ t • mult.η k
  ζ := fun k ↦ t • mult.ζ k
  χ := fun k ↦ t • mult.χ k
  θ := fun k ↦ t * mult.θ k

private lemma scaleCut_eval (t : ℝ) (cut : CGLPCut n₁ n₂)
    (z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :
    (scaleCut t cut).eval z = t * cut.eval z := by
  rw [CGLPCut.eval_apply, CGLPCut.eval_apply]
  simp only [scaleCut, smul_dotProduct, smul_eq_mul]
  ring

private lemma scaleMult_l1NormOn (t : ℝ) (active : Finset (DisjunctIdx m₂ n₂))
    (mult : CGLPDualMult m₁ m₂ n₂ mCut) :
    (scaleMult t mult).l1NormOn active = t * mult.l1NormOn active := by
  rw [CGLPDualMult.l1NormOn_def, CGLPDualMult.l1NormOn_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [scaleMult, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

private lemma scale_dual_feasible_on {Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut}
    {active : Finset (DisjunctIdx m₂ n₂)} {Δŷ : Fin n₂ → ℤ}
    {cut : CGLPCut n₁ n₂} {mult : CGLPDualMult m₁ m₂ n₂ mCut}
    (hdual : Rnode.IsCGLPDualFeasibleOn active Δŷ cut mult) {t : ℝ} (ht : 0 ≤ t) :
    Rnode.IsCGLPDualFeasibleOn active Δŷ (scaleCut t cut) (scaleMult t mult) := by
  rw [Rnode.isCGLPDualFeasibleOn_def] at hdual ⊢
  intro k hk
  obtain ⟨hα, hβ, hγ, hρ, hμ, hη, hζ, hχ, hθ⟩ := hdual k hk
  refine ⟨?_, ?_, ?_, fun i ↦ mul_nonneg ht (hρ i), fun i ↦ mul_nonneg ht (hμ i),
    fun j ↦ mul_nonneg ht (hη j), fun j ↦ mul_nonneg ht (hζ j),
    fun i ↦ mul_nonneg ht (hχ i), mul_nonneg ht hθ⟩
  · simp only [scaleCut, scaleMult, Matrix.mulVec_smul]
    calc
      t • cut.α + t • (Rnode.prob.Mᵀ *ᵥ mult.ρ k) +
          t • ((Rnode.prob.A.map Int.cast)ᵀ *ᵥ mult.μ k) +
          t • (Rnode.Pcutᵀ *ᵥ mult.χ k) +
          (t * mult.θ k) • Rnode.prob.disjunctRowG k
        = t • (cut.α + Rnode.prob.Mᵀ *ᵥ mult.ρ k +
            (Rnode.prob.A.map Int.cast)ᵀ *ᵥ mult.μ k +
            Rnode.Pcutᵀ *ᵥ mult.χ k +
            mult.θ k • Rnode.prob.disjunctRowG k) := by simp only [smul_add, smul_smul]
      _ = 0 := by rw [hα, smul_zero]
  · simp only [scaleCut, scaleMult, Matrix.mulVec_smul]
    calc
      t • cut.β + t • (Rnode.prob.Nᵀ *ᵥ mult.ρ k) +
          t • ((Rnode.prob.B.map Int.cast)ᵀ *ᵥ mult.μ k) +
          t • mult.η k - t • mult.ζ k +
          t • (Rnode.Qcutᵀ *ᵥ mult.χ k) +
          (t * mult.θ k) • Rnode.prob.disjunctRowH Δŷ k
        = t • (cut.β + Rnode.prob.Nᵀ *ᵥ mult.ρ k +
            (Rnode.prob.B.map Int.cast)ᵀ *ᵥ mult.μ k +
            mult.η k - mult.ζ k +
            Rnode.Qcutᵀ *ᵥ mult.χ k +
            mult.θ k • Rnode.prob.disjunctRowH Δŷ k) := by
          simp only [smul_add, smul_sub, smul_smul]
      _ = 0 := by rw [hβ, smul_zero]
  · simp only [scaleCut, scaleMult, dotProduct_smul, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left hγ ht]

/-- Whenever primal CGLP on `active` is infeasible at `zStar`, the unnormalized dual CGLP objective
is unbounded above. -/
theorem NodeRelaxation.cglp_unbounded_of_infeasible_on
    (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)
    {active : Finset (DisjunctIdx m₂ n₂)} {Δŷ : Fin n₂ → ℤ}
    {zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)}
    (hinf : ¬ ∃ u : CGLPPrimalSol n₁ n₂ m₂, Rnode.IsCGLPPrimalFeasibleOn active Δŷ zStar u) :
    ∀ M : ℝ, ∃ (cut : CGLPCut n₁ n₂) (mult : CGLPDualMult m₁ m₂ n₂ mCut),
      Rnode.IsCGLPDualFeasibleOn active Δŷ cut mult ∧ M < cut.eval zStar := by
  obtain ⟨cut₀, mult₀, hdual₀, hpos₀⟩ := (Rnode.cglp_farkas_on active Δŷ zStar).mp hinf
  intro M
  let t : ℝ := (max M 0 + 1) / cut₀.eval zStar
  have ht_pos : 0 < t := div_pos (by positivity) hpos₀
  refine ⟨scaleCut t cut₀, scaleMult t mult₀, scale_dual_feasible_on hdual₀ ht_pos.le, ?_⟩
  rw [scaleCut_eval, div_mul_cancel₀ _ hpos₀.ne']
  linarith [le_max_left M 0]

/-- Whenever primal CGLP over the full disjunct index set is infeasible at `zStar`, the
unnormalized dual CGLP objective is unbounded above. -/
theorem NodeRelaxation.cglp_unbounded_of_infeasible
    (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut) {Δŷ : Fin n₂ → ℤ}
    {zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)}
    (hinf : ¬ ∃ u : CGLPPrimalSol n₁ n₂ m₂, Rnode.IsCGLPPrimalFeasible Δŷ zStar u) :
    ∀ M : ℝ, ∃ (cut : CGLPCut n₁ n₂) (mult : CGLPDualMult m₁ m₂ n₂ mCut),
      Rnode.IsCGLPDualFeasible Δŷ cut mult ∧ M < cut.eval zStar := by
  have hinf' : ¬ ∃ u, Rnode.IsCGLPPrimalFeasibleOn Finset.univ Δŷ zStar u := by simpa using hinf
  intro M
  obtain ⟨cut, mult, hdual, hlt⟩ := Rnode.cglp_unbounded_of_infeasible_on hinf' M
  exact ⟨cut, mult, (Rnode.isCGLPDualFeasible_iff_univ Δŷ cut mult).mpr hdual, hlt⟩

private lemma dual_block_sum_nonneg {Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut}
    {active : Finset (DisjunctIdx m₂ n₂)} {Δŷ : Fin n₂ → ℤ}
    {cut : CGLPCut n₁ n₂} {mult : CGLPDualMult m₁ m₂ n₂ mCut}
    (hdual : Rnode.IsCGLPDualFeasibleOn active Δŷ cut mult)
    {k : DisjunctIdx m₂ n₂} (hk : k ∈ active) :
    0 ≤ (∑ i, mult.ρ k i) + (∑ i, mult.μ k i) + (∑ j, mult.η k j) +
      (∑ j, mult.ζ k j) + (∑ i, mult.χ k i) + mult.θ k := by
  obtain ⟨_, _, _, hρ, hμ, hη, hζ, hχ, hθ⟩ :=
    (Rnode.isCGLPDualFeasibleOn_def active Δŷ cut mult ▸ hdual) k hk
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (Finset.sum_nonneg fun i _ ↦ hρ i) (Finset.sum_nonneg fun i _ ↦ hμ i))
    (Finset.sum_nonneg fun j _ ↦ hη j)) (Finset.sum_nonneg fun j _ ↦ hζ j))
    (Finset.sum_nonneg fun i _ ↦ hχ i)) hθ

private lemma l1NormOn_pos_of_dual_pos_eval {Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut}
    {active : Finset (DisjunctIdx m₂ n₂)} {Δŷ : Fin n₂ → ℤ}
    {zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)}
    {cut : CGLPCut n₁ n₂} {mult : CGLPDualMult m₁ m₂ n₂ mCut}
    (hact : active.Nonempty)
    (hdual : Rnode.IsCGLPDualFeasibleOn active Δŷ cut mult)
    (hpos : 0 < cut.eval zStar) :
    0 < mult.l1NormOn active := by
  rcases lt_or_eq_of_le (mult.l1NormOn_nonneg hdual) with hlt | heq
  · exact hlt
  · exfalso
    obtain ⟨k₀, hk₀⟩ := hact
    have hsum0 : mult.l1NormOn active = 0 := heq.symm
    rw [CGLPDualMult.l1NormOn_def] at hsum0
    have hk₀_zero :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦ dual_block_sum_nonneg hdual hk).mp hsum0 k₀ hk₀
    obtain ⟨hα, hβ, hγ, hρ, hμ, hη, hζ, hχ, hθ⟩ :=
      (Rnode.isCGLPDualFeasibleOn_def active Δŷ cut mult ▸ hdual) k₀ hk₀
    have hsρ_nn : 0 ≤ ∑ i, mult.ρ k₀ i := Finset.sum_nonneg fun i _ ↦ hρ i
    have hsμ_nn : 0 ≤ ∑ i, mult.μ k₀ i := Finset.sum_nonneg fun i _ ↦ hμ i
    have hsη_nn : 0 ≤ ∑ j, mult.η k₀ j := Finset.sum_nonneg fun j _ ↦ hη j
    have hsζ_nn : 0 ≤ ∑ j, mult.ζ k₀ j := Finset.sum_nonneg fun j _ ↦ hζ j
    have hsχ_nn : 0 ≤ ∑ i, mult.χ k₀ i := Finset.sum_nonneg fun i _ ↦ hχ i
    have hρ_z : mult.ρ k₀ = 0 := funext fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hρ i).mp (by linarith) i (Finset.mem_univ i)
    have hμ_z : mult.μ k₀ = 0 := funext fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hμ i).mp (by linarith) i (Finset.mem_univ i)
    have hη_z : mult.η k₀ = 0 := funext fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hη j).mp (by linarith) j (Finset.mem_univ j)
    have hζ_z : mult.ζ k₀ = 0 := funext fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hζ j).mp (by linarith) j (Finset.mem_univ j)
    have hχ_z : mult.χ k₀ = 0 := funext fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hχ i).mp (by linarith) i (Finset.mem_univ i)
    have hθ_z : mult.θ k₀ = 0 := by linarith
    rw [hρ_z, hμ_z, hχ_z, hθ_z] at hα
    simp only [Matrix.mulVec_zero, zero_smul, add_zero] at hα
    rw [hρ_z, hμ_z, hη_z, hζ_z, hχ_z, hθ_z] at hβ
    simp only [Matrix.mulVec_zero, zero_smul, add_zero, sub_zero] at hβ
    rw [hρ_z, hμ_z, hη_z, hζ_z, hχ_z, hθ_z] at hγ
    simp only [dotProduct_zero, mul_zero, sub_zero, add_zero] at hγ
    simp only [CGLPCut.eval_apply, hα, hβ, zero_dotProduct, zero_add] at hpos
    linarith

private abbrev DualIdx (m₁ m₂ n₂ mCut : ℕ) : Type :=
  DisjunctIdx m₂ n₂ × (Fin m₁ ⊕ Fin m₂ ⊕ Fin n₂ ⊕ Fin n₂ ⊕ Fin mCut ⊕ Unit)

private def vecToMult (v : DualIdx m₁ m₂ n₂ mCut → ℝ) : CGLPDualMult m₁ m₂ n₂ mCut where
  ρ := fun k i ↦ v (k, Sum.inl i)
  μ := fun k i ↦ v (k, Sum.inr (Sum.inl i))
  η := fun k j ↦ v (k, Sum.inr (Sum.inr (Sum.inl j)))
  ζ := fun k j ↦ v (k, Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))
  χ := fun k i ↦ v (k, Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))
  θ := fun k ↦ v (k, Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))

private def multToVecOn (active : Finset (DisjunctIdx m₂ n₂))
    (mult : CGLPDualMult m₁ m₂ n₂ mCut) : DualIdx m₁ m₂ n₂ mCut → ℝ :=
  fun ⟨k, idx⟩ ↦
    if k ∈ active then
      match idx with
      | Sum.inl i => mult.ρ k i
      | Sum.inr (Sum.inl i) => mult.μ k i
      | Sum.inr (Sum.inr (Sum.inl j)) => mult.η k j
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => mult.ζ k j
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) => mult.χ k i
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) => mult.θ k
    else 0

private def dualAlphaOf (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)
    (k : DisjunctIdx m₂ n₂) (mult : CGLPDualMult m₁ m₂ n₂ mCut) : Fin n₁ → ℝ :=
  -(Rnode.prob.Mᵀ *ᵥ mult.ρ k + (Rnode.prob.A.map Int.cast)ᵀ *ᵥ mult.μ k +
      Rnode.Pcutᵀ *ᵥ mult.χ k + mult.θ k • Rnode.prob.disjunctRowG k)

private def dualBetaOf (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut) (Δŷ : Fin n₂ → ℤ)
    (k : DisjunctIdx m₂ n₂) (mult : CGLPDualMult m₁ m₂ n₂ mCut) : Fin n₂ → ℝ :=
  -(Rnode.prob.Nᵀ *ᵥ mult.ρ k + (Rnode.prob.B.map Int.cast)ᵀ *ᵥ mult.μ k +
      mult.η k - mult.ζ k + Rnode.Qcutᵀ *ᵥ mult.χ k +
      mult.θ k • Rnode.prob.disjunctRowH Δŷ k)

private def dualGammaBoundOf (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut) (Δŷ : Fin n₂ → ℤ)
    (k : DisjunctIdx m₂ n₂) (mult : CGLPDualMult m₁ m₂ n₂ mCut) : ℝ :=
  Rnode.prob.h ⬝ᵥ mult.ρ k + (fun i ↦ (Rnode.prob.f i : ℝ)) ⬝ᵥ mult.μ k +
    (fun j ↦ (Rnode.prob.ℓ j : ℝ)) ⬝ᵥ mult.η k -
    (fun j ↦ (Rnode.prob.u j : ℝ)) ⬝ᵥ mult.ζ k +
    Rnode.rcut ⬝ᵥ mult.χ k + Rnode.prob.disjunctRhs Δŷ k * mult.θ k

private def optCutOf (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)
    {active : Finset (DisjunctIdx m₂ n₂)} (hact : active.Nonempty) (Δŷ : Fin n₂ → ℤ)
    (k₀ : DisjunctIdx m₂ n₂) (mult : CGLPDualMult m₁ m₂ n₂ mCut) : CGLPCut n₁ n₂ where
  α := dualAlphaOf Rnode k₀ mult
  β := dualBetaOf Rnode Δŷ k₀ mult
  γ := active.inf' hact (fun k ↦ dualGammaBoundOf Rnode Δŷ k mult)

private lemma continuous_finset_inf' {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → X → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.inf' hs (fun i ↦ f i x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    convert hf a (Finset.mem_singleton_self a) with x
    exact Finset.inf'_singleton _
  | cons a t hat ht ih =>
    convert (hf a (Finset.mem_cons_self a t)).inf
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)) with x
    exact Finset.inf'_cons ht _

private lemma continuous_dualAlphaOf_coord (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)
    (k : DisjunctIdx m₂ n₂) (j : Fin n₁) :
    Continuous (fun v : DualIdx m₁ m₂ n₂ mCut → ℝ ↦ dualAlphaOf Rnode k (vecToMult v) j) := by
  simp only [dualAlphaOf, vecToMult, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply]
  fun_prop

private lemma continuous_dualBetaOf_coord (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)
    (Δŷ : Fin n₂ → ℤ) (k : DisjunctIdx m₂ n₂) (j : Fin n₂) :
    Continuous (fun v : DualIdx m₁ m₂ n₂ mCut → ℝ ↦ dualBetaOf Rnode Δŷ k (vecToMult v) j) := by
  simp only [dualBetaOf, vecToMult, Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply]
  fun_prop

private lemma continuous_dualGammaBoundOf (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)
    (Δŷ : Fin n₂ → ℤ) (k : DisjunctIdx m₂ n₂) :
    Continuous (fun v : DualIdx m₁ m₂ n₂ mCut → ℝ ↦ dualGammaBoundOf Rnode Δŷ k (vecToMult v)) := by
  simp only [dualGammaBoundOf, vecToMult, dotProduct]
  fun_prop

private lemma continuous_l1NormOn_vec (active : Finset (DisjunctIdx m₂ n₂)) :
    Continuous (fun v : DualIdx m₁ m₂ n₂ mCut → ℝ ↦ (vecToMult v).l1NormOn active) := by
  simp only [CGLPDualMult.l1NormOn_def, vecToMult]
  fun_prop

private lemma multToVecOn_mem_Icc {Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut}
    {active : Finset (DisjunctIdx m₂ n₂)} {Δŷ : Fin n₂ → ℤ}
    {cut : CGLPCut n₁ n₂} {mult : CGLPDualMult m₁ m₂ n₂ mCut}
    (hnorm : Rnode.IsCGLPNormFeasibleOn active Δŷ cut mult) :
    ∀ idx : DualIdx m₁ m₂ n₂ mCut, multToVecOn active mult idx ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hdual, hl1⟩ := (Rnode.isCGLPNormFeasibleOn_iff active Δŷ cut mult).mp hnorm
  have hdual' := Rnode.isCGLPDualFeasibleOn_def active Δŷ cut mult ▸ hdual
  rintro ⟨k, subIdx⟩
  by_cases hk : k ∈ active
  · obtain ⟨_, _, _, hρ, hμ, hη, hζ, hχ, hθ⟩ := hdual' k hk
    have hk_le :
        (∑ i, mult.ρ k i) + (∑ i, mult.μ k i) + (∑ j, mult.η k j) +
          (∑ j, mult.ζ k j) + (∑ i, mult.χ k i) + mult.θ k ≤ 1 := by
      rw [CGLPDualMult.l1NormOn_def] at hl1
      exact (Finset.single_le_sum (fun _ hk' ↦ dual_block_sum_nonneg hdual hk') hk).trans hl1
    have hsρ_nn : 0 ≤ ∑ i, mult.ρ k i := Finset.sum_nonneg fun i _ ↦ hρ i
    have hsμ_nn : 0 ≤ ∑ i, mult.μ k i := Finset.sum_nonneg fun i _ ↦ hμ i
    have hsη_nn : 0 ≤ ∑ j, mult.η k j := Finset.sum_nonneg fun j _ ↦ hη j
    have hsζ_nn : 0 ≤ ∑ j, mult.ζ k j := Finset.sum_nonneg fun j _ ↦ hζ j
    have hsχ_nn : 0 ≤ ∑ i, mult.χ k i := Finset.sum_nonneg fun i _ ↦ hχ i
    rcases subIdx with i | i | j | j | i | ⟨⟩ <;>
      simp only [multToVecOn, hk, ↓reduceIte, mem_Icc]
    · exact ⟨hρ i, (Finset.single_le_sum (fun i' _ ↦ hρ i') (Finset.mem_univ i)).trans
        (by linarith)⟩
    · exact ⟨hμ i, (Finset.single_le_sum (fun i' _ ↦ hμ i') (Finset.mem_univ i)).trans
        (by linarith)⟩
    · exact ⟨hη j, (Finset.single_le_sum (fun j' _ ↦ hη j') (Finset.mem_univ j)).trans
        (by linarith)⟩
    · exact ⟨hζ j, (Finset.single_le_sum (fun j' _ ↦ hζ j') (Finset.mem_univ j)).trans
        (by linarith)⟩
    · exact ⟨hχ i, (Finset.single_le_sum (fun i' _ ↦ hχ i') (Finset.mem_univ i)).trans
        (by linarith)⟩
    · exact ⟨hθ, by linarith⟩
  · simp [multToVecOn, hk]

private def dualCompactFeasSet (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)
    (active : Finset (DisjunctIdx m₂ n₂)) (Δŷ : Fin n₂ → ℤ)
    (k₀ : DisjunctIdx m₂ n₂) : Set (DualIdx m₁ m₂ n₂ mCut → ℝ) :=
  (Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1) ∩
    ({v | (vecToMult v).l1NormOn active ≤ 1} ∩
      ⋂ k ∈ active,
        ({v | ∀ j, dualAlphaOf Rnode k (vecToMult v) j =
            dualAlphaOf Rnode k₀ (vecToMult v) j} ∩
          {v | ∀ j, dualBetaOf Rnode Δŷ k (vecToMult v) j =
            dualBetaOf Rnode Δŷ k₀ (vecToMult v) j}))

private lemma multToVecOn_mem_feas_and_eval_le (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)
    {active : Finset (DisjunctIdx m₂ n₂)} (hact : active.Nonempty) {Δŷ : Fin n₂ → ℤ}
    (zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ))
    {k₀ : DisjunctIdx m₂ n₂} (hk₀ : k₀ ∈ active)
    {cut' : CGLPCut n₁ n₂} {mult' : CGLPDualMult m₁ m₂ n₂ mCut}
    (hnorm' : Rnode.IsCGLPNormFeasibleOn active Δŷ cut' mult') :
    multToVecOn active mult' ∈ dualCompactFeasSet Rnode active Δŷ k₀ ∧
      cut'.eval zStar ≤
        (optCutOf Rnode hact Δŷ k₀ (vecToMult (multToVecOn active mult'))).eval zStar := by
  let v' := multToVecOn active mult'
  have hagree_ρ : ∀ k ∈ active, (vecToMult v').ρ k = mult'.ρ k :=
    fun k hk ↦ funext fun i ↦ by simp [vecToMult, v', multToVecOn, hk]
  have hagree_μ : ∀ k ∈ active, (vecToMult v').μ k = mult'.μ k :=
    fun k hk ↦ funext fun i ↦ by simp [vecToMult, v', multToVecOn, hk]
  have hagree_η : ∀ k ∈ active, (vecToMult v').η k = mult'.η k :=
    fun k hk ↦ funext fun j ↦ by simp [vecToMult, v', multToVecOn, hk]
  have hagree_ζ : ∀ k ∈ active, (vecToMult v').ζ k = mult'.ζ k :=
    fun k hk ↦ funext fun j ↦ by simp [vecToMult, v', multToVecOn, hk]
  have hagree_χ : ∀ k ∈ active, (vecToMult v').χ k = mult'.χ k :=
    fun k hk ↦ funext fun i ↦ by simp [vecToMult, v', multToVecOn, hk]
  have hagree_θ : ∀ k ∈ active, (vecToMult v').θ k = mult'.θ k :=
    fun k hk ↦ by simp [vecToMult, v', multToVecOn, hk]
  have hdual' := Rnode.isCGLPDualFeasibleOn_def active Δŷ cut' mult' ▸
    ((Rnode.isCGLPNormFeasibleOn_iff active Δŷ cut' mult').mp hnorm').1
  have hα_eq : ∀ k ∈ active, dualAlphaOf Rnode k (vecToMult v') = cut'.α := fun k hk ↦ by
    rw [dualAlphaOf, hagree_ρ k hk, hagree_μ k hk, hagree_χ k hk, hagree_θ k hk]
    exact (eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using (hdual' k hk).1)).symm
  have hβ_eq : ∀ k ∈ active, dualBetaOf Rnode Δŷ k (vecToMult v') = cut'.β := fun k hk ↦ by
    rw [dualBetaOf, hagree_ρ k hk, hagree_μ k hk, hagree_η k hk, hagree_ζ k hk,
      hagree_χ k hk, hagree_θ k hk]
    exact (eq_neg_of_add_eq_zero_left
      (by simpa [add_assoc, sub_eq_add_neg] using (hdual' k hk).2.1)).symm
  have hγ_le : ∀ k ∈ active, cut'.γ ≤ dualGammaBoundOf Rnode Δŷ k (vecToMult v') := fun k hk ↦ by
    have hk_γ := (hdual' k hk).2.2.1
    rw [dualGammaBoundOf, hagree_ρ k hk, hagree_μ k hk, hagree_η k hk, hagree_ζ k hk,
      hagree_χ k hk, hagree_θ k hk]
    linarith
  have hl1_eq : (vecToMult v').l1NormOn active = mult'.l1NormOn active := by
    rw [CGLPDualMult.l1NormOn_def, CGLPDualMult.l1NormOn_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hagree_ρ k hk, hagree_μ k hk, hagree_η k hk, hagree_ζ k hk, hagree_χ k hk, hagree_θ k hk]
  refine ⟨⟨fun idx _ ↦ multToVecOn_mem_Icc hnorm' idx,
      hl1_eq.le.trans ((Rnode.isCGLPNormFeasibleOn_iff active Δŷ cut' mult').mp hnorm').2,
      mem_iInter₂.mpr fun k hk ↦ ⟨fun j ↦ ?_, fun j ↦ ?_⟩⟩, ?_⟩
  · rw [hα_eq k hk, hα_eq k₀ hk₀]
  · rw [hβ_eq k hk, hβ_eq k₀ hk₀]
  · rw [CGLPCut.eval_apply, CGLPCut.eval_apply]
    dsimp only [optCutOf]
    rw [hα_eq k₀ hk₀, hβ_eq k₀ hk₀]
    linarith [(Finset.le_inf'_iff hact _).mpr hγ_le]

/-- When `active` is nonempty and primal CGLP on `active` is infeasible at `zStar`, the
`L₁`-normalized dual CGLP on `active` attains a finite maximum with strictly positive objective
value `0 < cut.eval zStar`. -/
theorem NodeRelaxation.cglp_norm_attains_pos_max_of_infeasible_on
    (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)
    {active : Finset (DisjunctIdx m₂ n₂)} {Δŷ : Fin n₂ → ℤ}
    {zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)}
    (hact : active.Nonempty)
    (hinf : ¬ ∃ u : CGLPPrimalSol n₁ n₂ m₂, Rnode.IsCGLPPrimalFeasibleOn active Δŷ zStar u) :
    ∃ (cut : CGLPCut n₁ n₂) (mult : CGLPDualMult m₁ m₂ n₂ mCut),
      Rnode.IsCGLPNormFeasibleOn active Δŷ cut mult ∧
        0 < cut.eval zStar ∧
        ∀ (cut' : CGLPCut n₁ n₂) (mult' : CGLPDualMult m₁ m₂ n₂ mCut),
          Rnode.IsCGLPNormFeasibleOn active Δŷ cut' mult' →
            cut'.eval zStar ≤ cut.eval zStar := by
  obtain ⟨cut₀, mult₀, hdual₀, hpos₀⟩ := (Rnode.cglp_farkas_on active Δŷ zStar).mp hinf
  have hl1_pos : 0 < mult₀.l1NormOn active := l1NormOn_pos_of_dual_pos_eval hact hdual₀ hpos₀
  let cut₁ := scaleCut (mult₀.l1NormOn active)⁻¹ cut₀
  let mult₁ := scaleMult (mult₀.l1NormOn active)⁻¹ mult₀
  have hnorm₁ : Rnode.IsCGLPNormFeasibleOn active Δŷ cut₁ mult₁ := by
    rw [Rnode.isCGLPNormFeasibleOn_iff]
    exact ⟨scale_dual_feasible_on hdual₀ (inv_nonneg.mpr hl1_pos.le),
      by rw [scaleMult_l1NormOn, inv_mul_cancel₀ hl1_pos.ne']⟩
  have hpos₁ : 0 < cut₁.eval zStar := by
    rw [scaleCut_eval]; exact mul_pos (inv_pos.mpr hl1_pos) hpos₀
  let k₀ : DisjunctIdx m₂ n₂ := hact.choose
  have hk₀ : k₀ ∈ active := hact.choose_spec
  have hCompact : IsCompact (dualCompactFeasSet Rnode active Δŷ k₀) := by
    refine (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
      (IsClosed.inter (isClosed_le (continuous_l1NormOn_vec active) continuous_const) ?_)
    refine isClosed_biInter fun k _ ↦ IsClosed.inter ?_ ?_
    · have heq : {v : DualIdx m₁ m₂ n₂ mCut → ℝ |
          ∀ j, dualAlphaOf Rnode k (vecToMult v) j = dualAlphaOf Rnode k₀ (vecToMult v) j} =
          ⋂ j : Fin n₁, {v | dualAlphaOf Rnode k (vecToMult v) j =
            dualAlphaOf Rnode k₀ (vecToMult v) j} := by ext v; simp
      rw [heq]
      exact isClosed_iInter fun j ↦ isClosed_eq (continuous_dualAlphaOf_coord Rnode k j)
        (continuous_dualAlphaOf_coord Rnode k₀ j)
    · have heq : {v : DualIdx m₁ m₂ n₂ mCut → ℝ |
          ∀ j, dualBetaOf Rnode Δŷ k (vecToMult v) j = dualBetaOf Rnode Δŷ k₀ (vecToMult v) j} =
          ⋂ j : Fin n₂, {v | dualBetaOf Rnode Δŷ k (vecToMult v) j =
            dualBetaOf Rnode Δŷ k₀ (vecToMult v) j} := by ext v; simp
      rw [heq]
      exact isClosed_iInter fun j ↦ isClosed_eq (continuous_dualBetaOf_coord Rnode Δŷ k j)
        (continuous_dualBetaOf_coord Rnode Δŷ k₀ j)
  have hProj₁ := multToVecOn_mem_feas_and_eval_le Rnode hact zStar hk₀ hnorm₁
  let obj : (DualIdx m₁ m₂ n₂ mCut → ℝ) → ℝ :=
    fun v ↦ (optCutOf Rnode hact Δŷ k₀ (vecToMult v)).eval zStar
  have hContObj : Continuous obj := by
    have hlin : Continuous (fun v : DualIdx m₁ m₂ n₂ mCut → ℝ ↦
        (∑ j : Fin n₁, dualAlphaOf Rnode k₀ (vecToMult v) j * zStar.1 j) +
          (∑ j : Fin n₂, dualBetaOf Rnode Δŷ k₀ (vecToMult v) j * zStar.2 j)) := by
      simp only [dualAlphaOf, dualBetaOf, vecToMult, Pi.neg_apply, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.map_apply]
      fun_prop
    have heq : obj = fun v ↦
        ((∑ j : Fin n₁, dualAlphaOf Rnode k₀ (vecToMult v) j * zStar.1 j) +
          (∑ j : Fin n₂, dualBetaOf Rnode Δŷ k₀ (vecToMult v) j * zStar.2 j)) +
          active.inf' hact (fun k ↦ dualGammaBoundOf Rnode Δŷ k (vecToMult v)) := by
      ext v; simp [obj, optCutOf, CGLPCut.eval_apply, dotProduct]
    rw [heq]
    exact hlin.add (continuous_finset_inf' active hact _ fun k _ ↦
      continuous_dualGammaBoundOf Rnode Δŷ k)
  obtain ⟨vStar, hvStarMem, hvStarMax⟩ :=
    hCompact.exists_isMaxOn ⟨_, hProj₁.1⟩ hContObj.continuousOn
  let multStar := vecToMult vStar
  let cutStar := optCutOf Rnode hact Δŷ k₀ multStar
  have hStarNorm : Rnode.IsCGLPNormFeasibleOn active Δŷ cutStar multStar := by
    obtain ⟨hCube, hl1, hEqs⟩ := hvStarMem
    rw [Rnode.isCGLPNormFeasibleOn_iff, Rnode.isCGLPDualFeasibleOn_def]
    refine ⟨fun k hk ↦ ?_, hl1⟩
    obtain ⟨hαEq, hβEq⟩ := mem_iInter₂.mp hEqs k hk
    have hαk : cutStar.α = dualAlphaOf Rnode k multStar := funext fun j ↦ (hαEq j).symm
    have hβk : cutStar.β = dualBetaOf Rnode Δŷ k multStar := funext fun j ↦ (hβEq j).symm
    have hγk : cutStar.γ ≤ dualGammaBoundOf Rnode Δŷ k multStar := Finset.inf'_le _ hk
    refine ⟨by rw [hαk, dualAlphaOf]; abel, by rw [hβk, dualBetaOf]; abel,
      by rw [dualGammaBoundOf] at hγk; linarith,
      fun i ↦ (hCube (k, Sum.inl i) (mem_univ _)).1,
      fun i ↦ (hCube (k, Sum.inr (Sum.inl i)) (mem_univ _)).1,
      fun j ↦ (hCube (k, Sum.inr (Sum.inr (Sum.inl j))) (mem_univ _)).1,
      fun j ↦ (hCube (k, Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) (mem_univ _)).1,
      fun i ↦ (hCube (k, Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) (mem_univ _)).1,
      (hCube (k, Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))) (mem_univ _)).1⟩
  refine ⟨cutStar, multStar, hStarNorm,
    hpos₁.trans_le (hProj₁.2.trans (isMaxOn_iff.mp hvStarMax _ hProj₁.1)),
    fun cut' mult' hnorm' ↦ ?_⟩
  have hProj' := multToVecOn_mem_feas_and_eval_le Rnode hact zStar hk₀ hnorm'
  exact hProj'.2.trans (isMaxOn_iff.mp hvStarMax _ hProj'.1)

/-- Whenever primal CGLP over the full disjunct index set is infeasible at `zStar`, the
`L₁`-normalized dual CGLP attains a finite maximum with strictly positive objective value
`0 < cut.eval zStar`. -/
theorem NodeRelaxation.cglp_norm_attains_pos_max_of_infeasible
    (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut) {Δŷ : Fin n₂ → ℤ}
    {zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)}
    (hinf : ¬ ∃ u : CGLPPrimalSol n₁ n₂ m₂, Rnode.IsCGLPPrimalFeasible Δŷ zStar u) :
    ∃ (cut : CGLPCut n₁ n₂) (mult : CGLPDualMult m₁ m₂ n₂ mCut),
      Rnode.IsCGLPNormFeasible Δŷ cut mult ∧
        0 < cut.eval zStar ∧
        ∀ (cut' : CGLPCut n₁ n₂) (mult' : CGLPDualMult m₁ m₂ n₂ mCut),
          Rnode.IsCGLPNormFeasible Δŷ cut' mult' →
            cut'.eval zStar ≤ cut.eval zStar := by
  have hact : (Finset.univ : Finset (DisjunctIdx m₂ n₂)).Nonempty := ⟨.obj, Finset.mem_univ _⟩
  have hinf' : ¬ ∃ u, Rnode.IsCGLPPrimalFeasibleOn Finset.univ Δŷ zStar u := by simpa using hinf
  obtain ⟨cut, mult, hnorm, hpos, hmax⟩ :=
    Rnode.cglp_norm_attains_pos_max_of_infeasible_on hact hinf'
  exact ⟨cut, mult, (Rnode.isCGLPNormFeasible_iff_univ Δŷ cut mult).mpr hnorm, hpos,
    fun cut' mult' h' ↦ hmax cut' mult' ((Rnode.isCGLPNormFeasible_iff_univ Δŷ cut' mult').mp h')⟩

end FarkasAndAttainment

/-! ### Headline disjunctive cut separation theorems -/

section SeparationTheorems

variable {n₁ n₂ m₁ m₂ mCut : ℕ}

/-- Active-subset separation theorem: if `active` is nonempty and `zStar` is an extreme point of
`P` violating every disjunct `D_k(Δŷ)` for `k ∈ active`, then primal CGLP on `active` is
infeasible, unnormalized dual CGLP on `active` is unbounded above, and `L₁`-normalized dual CGLP on
`active` attains a finite optimal solution `(cut, mult)` valid on `conv(⋃ k ∈ active, P ∩ D_k(Δŷ))`
and strictly violated by `zStar` (`0 < cut.eval zStar`). -/
theorem NodeRelaxation.thm_separation_on
    (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)
    {active : Finset (DisjunctIdx m₂ n₂)} {Δŷ : Fin n₂ → ℤ}
    {zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)}
    (hact : active.Nonempty)
    (hext : zStar ∈ Set.extremePoints ℝ Rnode.carrier)
    (hnotD : ∀ k ∈ active, zStar ∉ Rnode.prob.disjunct Δŷ k) :
    (¬ ∃ u : CGLPPrimalSol n₁ n₂ m₂, Rnode.IsCGLPPrimalFeasibleOn active Δŷ zStar u) ∧
      (∀ M : ℝ, ∃ (cut : CGLPCut n₁ n₂) (mult : CGLPDualMult m₁ m₂ n₂ mCut),
        Rnode.IsCGLPDualFeasibleOn active Δŷ cut mult ∧ M < cut.eval zStar) ∧
      ∃ (cut : CGLPCut n₁ n₂) (mult : CGLPDualMult m₁ m₂ n₂ mCut),
        Rnode.IsCGLPNormFeasibleOn active Δŷ cut mult ∧
          (∀ z ∈ convexHull ℝ (⋃ k ∈ active, Rnode.carrier ∩ Rnode.prob.disjunct Δŷ k),
            cut.eval z ≤ 0) ∧
          0 < cut.eval zStar ∧
          (∀ (cut' : CGLPCut n₁ n₂) (mult' : CGLPDualMult m₁ m₂ n₂ mCut),
            Rnode.IsCGLPNormFeasibleOn active Δŷ cut' mult' →
              cut'.eval zStar ≤ cut.eval zStar) := by
  have hinf := Rnode.not_exists_primal_of_extremePoint_on hext hnotD
  obtain ⟨cut, mult, hnorm, hpos, hmax⟩ :=
    Rnode.cglp_norm_attains_pos_max_of_infeasible_on hact hinf
  have hval :=
    ((Rnode.isCGLPNormFeasibleOn_iff active Δŷ cut mult).mp hnorm).1.valid_on_convexHull
  exact ⟨hinf, Rnode.cglp_unbounded_of_infeasible_on hinf, cut, mult, hnorm, hval, hpos, hmax⟩

/-- Disjunctive cut separation theorem: for any extreme point `zStar` of a node relaxation `P` and
any integer direction `Δŷ ∈ ℤ^{n₂}` with `R Δŷ ≠ 0` or `gᵀ Δŷ < 0` such that
`zStar ∈ int(T⁺(Δŷ))`, primal CGLP is infeasible, unnormalized dual CGLP is unbounded above, and
`L₁`-normalized dual CGLP attains a finite optimal solution `(cut, mult)` whose cut inequality
`cut.eval z ≤ 0` is valid on `conv(⋃ k, P ∩ D_k(Δŷ))` and strictly violated by `zStar`. -/
theorem NodeRelaxation.thm_separation
    (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut) {Δŷ : Fin n₂ → ℤ}
    {zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)}
    (hext : zStar ∈ Set.extremePoints ℝ Rnode.carrier)
    (hdir : Rnode.prob.R *ᵥ Δŷ ≠ 0 ∨ Rnode.prob.g ⬝ᵥ Δŷ < 0)
    (hint : zStar ∈ interior (Rnode.prob.tPlus Δŷ)) :
    (¬ ∃ u : CGLPPrimalSol n₁ n₂ m₂, Rnode.IsCGLPPrimalFeasible Δŷ zStar u) ∧
      (∀ M : ℝ, ∃ (cut : CGLPCut n₁ n₂) (mult : CGLPDualMult m₁ m₂ n₂ mCut),
        Rnode.IsCGLPDualFeasible Δŷ cut mult ∧ M < cut.eval zStar) ∧
      ∃ (cut : CGLPCut n₁ n₂) (mult : CGLPDualMult m₁ m₂ n₂ mCut),
        Rnode.IsCGLPNormFeasible Δŷ cut mult ∧
          (∀ z ∈ convexHull ℝ (⋃ k : DisjunctIdx m₂ n₂,
              Rnode.carrier ∩ Rnode.prob.disjunct Δŷ k),
            cut.eval z ≤ 0) ∧
          0 < cut.eval zStar ∧
          (∀ (cut' : CGLPCut n₁ n₂) (mult' : CGLPDualMult m₁ m₂ n₂ mCut),
            Rnode.IsCGLPNormFeasible Δŷ cut' mult' → cut'.eval zStar ≤ cut.eval zStar) := by
  have hzSLR : zStar ∈ Rnode.prob.slrRel := Rnode.carrier_subset_slrRel hext.1
  have hnotD : ∀ k : DisjunctIdx m₂ n₂, zStar ∉ Rnode.prob.disjunct Δŷ k :=
    Rnode.prob.not_mem_disjunct_of_mem_interior_tPlus_of_mem_slrRel hdir hint hzSLR
  have hact : (Finset.univ : Finset (DisjunctIdx m₂ n₂)).Nonempty := ⟨.obj, Finset.mem_univ _⟩
  obtain ⟨hinf, hunb, cut, mult, hnorm, _, hpos, hmax⟩ :=
    Rnode.thm_separation_on hact hext (fun k _ ↦ hnotD k)
  have hnormU : Rnode.IsCGLPNormFeasible Δŷ cut mult :=
    (Rnode.isCGLPNormFeasible_iff_univ Δŷ cut mult).mpr hnorm
  have hdualU : Rnode.IsCGLPDualFeasible Δŷ cut mult :=
    (Rnode.isCGLPDualFeasible_iff_univ Δŷ cut mult).mpr
      ((Rnode.isCGLPNormFeasibleOn_iff Finset.univ Δŷ cut mult).mp hnorm).1
  refine ⟨fun ⟨u, hu⟩ ↦ hinf ⟨u, (Rnode.isCGLPPrimalFeasible_iff_univ Δŷ zStar u).mp hu⟩,
    fun M ↦ ?_, cut, mult, hnormU, hdualU.valid_on_convexHull, hpos,
    fun cut' mult' h' ↦ hmax cut' mult' ((Rnode.isCGLPNormFeasible_iff_univ Δŷ cut' mult').mp h')⟩
  obtain ⟨c, m, hd, hlt⟩ := hunb M
  exact ⟨c, m, (Rnode.isCGLPDualFeasible_iff_univ Δŷ c m).mpr hd, hlt⟩

/-- Full separation procedure guarantee for bilevel-infeasible extreme points: for any extreme
point `zStar` of `P` that is bilevel-infeasible, there exist an integer direction `Δŷ ∈ ℤ^{n₂}`
with `R Δŷ ≠ 0 ∨ gᵀ Δŷ < 0` and `zStar ∈ int(T⁺(Δŷ))` together with an optimal solution
`(cut, mult)` of the `L₁`-normalized CGLP whose cut inequality `cut.eval z ≤ 0` is valid on
`F ∩ P` and strictly violated by `zStar`. -/
theorem NodeRelaxation.exists_violated_cglp_cut_of_bilevelInfeasible
    (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)
    {zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)}
    (hbi : Rnode.prob.IsBilevelInfeasible zStar)
    (hext : zStar ∈ Set.extremePoints ℝ Rnode.carrier) :
    ∃ (Δŷ : Fin n₂ → ℤ) (cut : CGLPCut n₁ n₂) (mult : CGLPDualMult m₁ m₂ n₂ mCut),
      (Rnode.prob.R *ᵥ Δŷ ≠ 0 ∨ Rnode.prob.g ⬝ᵥ Δŷ < 0) ∧
        zStar ∈ interior (Rnode.prob.tPlus Δŷ) ∧
        Rnode.IsCGLPNormFeasible Δŷ cut mult ∧
        (∀ z ∈ Rnode.prob.feasibleSet ∩ Rnode.carrier, cut.eval z ≤ 0) ∧
        0 < cut.eval zStar ∧
        (∀ (cut' : CGLPCut n₁ n₂) (mult' : CGLPDualMult m₁ m₂ n₂ mCut),
          Rnode.IsCGLPNormFeasible Δŷ cut' mult' → cut'.eval zStar ≤ cut.eval zStar) := by
  obtain ⟨Δŷ, hdir, hint⟩ := Rnode.prob.thm_existence hbi
  obtain ⟨_, _, cut, mult, hnorm, _, hpos, hmax⟩ := Rnode.thm_separation hext hdir hint
  have hdual : Rnode.IsCGLPDualFeasible Δŷ cut mult :=
    (Rnode.isCGLPDualFeasible_iff_univ Δŷ cut mult).mpr
      ((Rnode.isCGLPNormFeasibleOn_iff Finset.univ Δŷ cut mult).mp
        ((Rnode.isCGLPNormFeasible_iff_univ Δŷ cut mult).mp hnorm)).1
  exact ⟨Δŷ, cut, mult, hdir, hint, hnorm, hdual.valid_on_feasibleSet_inter hdir, hpos, hmax⟩

end SeparationTheorems

end Papers.arxiv_2610_01197
