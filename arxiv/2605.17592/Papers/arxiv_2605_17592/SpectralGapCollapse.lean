module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Ordered POVMs and Residual
   Collapse", arXiv:2605.17592, https://arxiv.org/abs/2605.17592. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17592.ResidualIteration
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.CStarAlgebra.Matrix

import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# Spectral-Gap Norm Convergence and Algebraic Structure of the Collapse Map

Formalization of the second half of Section 3 of James Tian, *Ordered POVMs and Residual Collapse*
(`arXiv:2605.17592`, `povm.tex`, Section 3, `thm:3-5` through
`rem:3-11`):

* Operator-norm convergence under the ordered kernel gap condition (`thm:3-5`) and on
  finite-dimensional Hilbert spaces (`cor:3-6`): `orderedCollapsedPartialSum`,
  `orderedCollapsedPartialSum_def`, `isPositiveContraction_orderedCollapsedPartialSum`,
  `ker_orderedCollapsedPartialSum`, `tendsto_norm_iteratedResidualTransform_of_gap`,
  `tendsto_norm_iteratedResidualTransform_finiteDimensional`.
* Counterexample on `ℓ²(ℕ)` where strong convergence does not improve to norm convergence
  (`ex:3-7`): `example3_7_no_norm_convergence`.
* Order-sensitive sharpening (`rem:3-8`), pairwise orthogonality and commutativity of the
  collapsed limiting POVM (`thm:3-9`), the `ℂ²` noncommuting example (`ex:3-10`), and the scalar
  `(1/2, 1/2)` distinction between collapsed limits and `Ψ`-fixed points (`rem:3-11`):
  `collapseMap_is_order_sensitive_sharpening`, `collapsedEffect_pairwise_orthogonal`,
  `collapsedEffect_mul_collapsedEscape`, `collapsedEscape_mul_collapsedEffect`,
  `collapsedEffect_commute_collapsedEscape`, `commute_collapseMap`,
  `example3_10_c2_noncommuting`, `example3_11_scalar_half_half`.

## Source correspondence

Cites `povm.tex` (`arXiv:2605.17592`):
* `thm:3-5`: `orderedCollapsedPartialSum`, `orderedCollapsedPartialSum_def`,
  `isPositiveContraction_orderedCollapsedPartialSum`, `ker_orderedCollapsedPartialSum`,
  `tendsto_norm_iteratedResidualTransform_of_gap`.
* `cor:3-6`: `tendsto_norm_iteratedResidualTransform_finiteDimensional`.
* `ex:3-7`: `example3_7_no_norm_convergence`.
* `rem:3-8`: `collapseMap_is_order_sensitive_sharpening`.
* `thm:3-9`: `collapsedEffect_pairwise_orthogonal`, `collapsedEffect_mul_collapsedEscape`,
  `collapsedEscape_mul_collapsedEffect`, `collapsedEffect_commute_collapsedEscape`,
  `commute_collapseMap`.
* `ex:3-10`: `example3_10_c2_noncommuting`.
* `rem:3-11`: `example3_11_scalar_half_half`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Topology
open scoped ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2605_17592

section GapAndFiniteDim

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The partial sum `G_r = ∑_{j < r} B_j = ∑_{j < r} P_j A_j P_j` of the first `r` collapsed
effects (`povm.tex`, Section 3 before `thm:3-5`). -/
@[expose] def orderedCollapsedPartialSum (A : DiscretePOVM ℕ H) (r : ℕ) : H →L[ℂ] H :=
  ∑ j ∈ Finset.range r, collapsedEffect A.effects j

theorem orderedCollapsedPartialSum_def (A : DiscretePOVM ℕ H) (r : ℕ) :
    orderedCollapsedPartialSum A r = ∑ j ∈ Finset.range r, collapsedEffect A.effects j :=
  rfl

theorem isPositiveContraction_orderedCollapsedPartialSum (A : DiscretePOVM ℕ H) (r : ℕ) :
    IsPositiveContraction (orderedCollapsedPartialSum A r) :=
  (isPositiveContraction_iff _).mpr
    ⟨Finset.sum_nonneg fun j _ ↦
      (isPositiveContraction_collapsedEffect A.isPositiveContraction j).nonneg,
      sum_collapsedEffect_le_one A.isPositiveContraction r⟩

/-- Kernel identity `ker G_r = F_r = ⋂_{j < r} ker A_j` (`povm.tex`, lines 1092–1108). -/
theorem ker_orderedCollapsedPartialSum (A : DiscretePOVM ℕ H) (r : ℕ) :
    (orderedCollapsedPartialSum A r).ker = orderedKernelSubspace A.effects r := by
  ext x
  rw [LinearMap.mem_ker, mem_orderedKernelSubspace_iff, orderedCollapsedPartialSum_def]
  change (∑ j ∈ Finset.range r, collapsedEffect A.effects j) x = 0 ↔ _
  simp only [FunLike.coe_sum, Finset.sum_apply]
  constructor
  · intro hsum j hj
    induction j using Nat.strong_induction_on with
    | ind j ihj =>
      have hz_Fj : x ∈ orderedKernelSubspace A.effects j :=
        (mem_orderedKernelSubspace_iff A.effects j x).mpr fun i hij ↦ ihj i hij (hij.trans hj)
      have hPjx : orderedKernelProj A.effects j x = x :=
        Submodule.starProjection_eq_self_iff.mpr hz_Fj
      have hre0 : RCLike.re ⟪∑ i ∈ Finset.range r, collapsedEffect A.effects i x, x⟫_ℂ = 0 := by
        rw [hsum, inner_zero_left, map_zero]
      rw [sum_inner, map_sum] at hre0
      have hBj0 : RCLike.re ⟪collapsedEffect A.effects j x, x⟫_ℂ = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
          re_inner_nonneg_of_nonneg
            (isPositiveContraction_collapsedEffect A.isPositiveContraction i).nonneg x)).mp
          hre0 j (Finset.mem_range.mpr hj)
      have hPj_adj : (orderedKernelProj A.effects j).adjoint = orderedKernelProj A.effects j :=
        (isStarProjection_orderedKernelProj A.effects j).isSelfAdjoint
      have hAj_inner : ⟪A.effects j x, x⟫_ℂ = ⟪collapsedEffect A.effects j x, x⟫_ℂ := by
        calc
          ⟪A.effects j x, x⟫_ℂ =
              ⟪A.effects j (orderedKernelProj A.effects j x),
                orderedKernelProj A.effects j x⟫_ℂ := by
            rw [hPjx]
          _ = ⟪(orderedKernelProj A.effects j).adjoint
              (A.effects j (orderedKernelProj A.effects j x)), x⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
          _ = ⟪collapsedEffect A.effects j x, x⟫_ℂ := by
            rw [hPj_adj]; rfl
      have hAj_re0 : RCLike.re ⟪A.effects j x, x⟫_ℂ = 0 := by
        rw [hAj_inner, hBj0]
      exact eq_zero_of_nonneg_of_re_inner_eq_zero (A.nonneg j) hAj_re0
  · intro hall
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hz_Fj : x ∈ orderedKernelSubspace A.effects j :=
      (mem_orderedKernelSubspace_iff A.effects j x).mpr fun i hij ↦
        hall i (hij.trans (Finset.mem_range.mp hj))
    have hPjx : orderedKernelProj A.effects j x = x :=
      Submodule.starProjection_eq_self_iff.mpr hz_Fj
    rw [collapsedEffect_def]
    change orderedKernelProj A.effects j (A.effects j (orderedKernelProj A.effects j x)) = 0
    rw [hPjx, hall j (Finset.mem_range.mp hj), map_zero]

private lemma orderedKernelProj_apply_mem (T : ℕ → H →L[ℂ] H) (k : ℕ) (v : H) :
    orderedKernelProj T k v ∈ orderedKernelSubspace T k := by
  rw [orderedKernelProj_def]
  exact Submodule.starProjection_apply_mem _ v

private lemma orderedKernelProj_apply_eq_zero_of_mem_orthogonal (T : ℕ → H →L[ℂ] H) (k : ℕ)
    {y : H} (hy : y ∈ (orderedKernelSubspace T k)ᗮ) :
    orderedKernelProj T k y = 0 := by
  apply eq_zero_of_nonneg_of_re_inner_eq_zero
    (IsPositiveContraction.of_isStarProjection (isStarProjection_orderedKernelProj T k)).nonneg
  have hmem : orderedKernelProj T k y ∈ orderedKernelSubspace T k :=
    orderedKernelProj_apply_mem T k y
  have hinner : ⟪orderedKernelProj T k y, y⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal (orderedKernelSubspace T k) y).mp hy _ hmem
  rw [hinner, map_zero]

private lemma sub_orderedKernelProj_mem_orthogonal (T : ℕ → H →L[ℂ] H) (k : ℕ) (v : H) :
    v - orderedKernelProj T k v ∈ (orderedKernelSubspace T k)ᗮ := by
  rw [orderedKernelProj_def]
  exact Submodule.sub_starProjection_mem_orthogonal v

private lemma tendsto_norm_iteratedResidualTransform_step (A : DiscretePOVM ℕ H) (k : ℕ)
    (hih : ∀ j < k, Tendsto (fun m : ℕ ↦
      ‖(iteratedResidualTransform A m).effects (Sum.inl j) - collapsedEffect A.effects j‖)
      atTop (𝓝 0))
    (hgap_k : ∃ ε : ℝ, 0 < ε ∧
      ε • (1 - orderedKernelProj A.effects k) ≤ orderedCollapsedPartialSum A k) :
    Tendsto (fun m : ℕ ↦
        ‖(iteratedResidualTransform A m).effects (Sum.inl k) - collapsedEffect A.effects k‖)
      atTop (𝓝 0) := by
  set Am : ℕ → ℕ → (H →L[ℂ] H) := fun m n ↦ (iteratedResidualTransform A m).effects (Sum.inl n)
  obtain ⟨S, hS_def⟩ : ∃ S : ℕ → (H →L[ℂ] H), S = fun m ↦ residualSeq (Am m) k := ⟨_, rfl⟩
  obtain ⟨S_inf, hS_inf_def⟩ : ∃ S_inf : H →L[ℂ] H,
      S_inf = 1 - orderedCollapsedPartialSum A k := ⟨_, rfl⟩
  have hAm_pc : ∀ m n : ℕ, IsPositiveContraction (Am m n) := fun m n ↦
    (iteratedResidualTransform A m).isPositiveContraction (Sum.inl n)
  have hS_pc : ∀ m : ℕ, IsPositiveContraction (S m) := fun m ↦ by
    rw [hS_def]; exact isPositiveContraction_residualSeq (hAm_pc m) k
  have hS_eq : ∀ m : ℕ, S m = 1 - ∑ j ∈ Finset.range k, Am (m + 1) j := by
    intro m
    rw [hS_def]
    have hsum := sum_extractedSeq_add_residualSeq (hAm_pc m) k
    have hext : ∑ j ∈ Finset.range k, extractedSeq (Am m) j =
        ∑ j ∈ Finset.range k, Am (m + 1) j := rfl
    rw [hext] at hsum
    exact eq_sub_of_add_eq' hsum
  have hS_tend : Tendsto (fun m : ℕ ↦ ‖S m - S_inf‖) atTop (𝓝 0) := by
    have hdiff : ∀ m : ℕ, S m - S_inf =
        ∑ j ∈ Finset.range k, (collapsedEffect A.effects j - Am (m + 1) j) := by
      intro m
      rw [hS_inf_def, hS_eq m, orderedCollapsedPartialSum_def]
      ext x
      simp [Finset.sum_sub_distrib]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (g := fun m : ℕ ↦ ∑ j ∈ Finset.range k, ‖Am (m + 1) j - collapsedEffect A.effects j‖)
      (fun m ↦ ?_) ?_
    · rw [hdiff m]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_sub_rev]
    · suffices ∀ s : Finset ℕ, (∀ j ∈ s, j < k) →
          Tendsto (fun m : ℕ ↦ ∑ j ∈ s, ‖Am (m + 1) j - collapsedEffect A.effects j‖)
            atTop (𝓝 0) from
        this (Finset.range k) fun _ hj ↦ Finset.mem_range.mp hj
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ihs =>
        intro hs
        simp only [Finset.sum_insert ha]
        have hadd :=
          ((hih a (hs a (Finset.mem_insert_self a s))).comp
            (tendsto_add_atTop_nat 1)).add (ihs fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
        rwa [add_zero] at hadd
  obtain ⟨Fk, hFk_def⟩ : ∃ Fk : Submodule ℂ H, Fk = orderedKernelSubspace A.effects k := ⟨_, rfl⟩
  obtain ⟨Pk, hPk_def⟩ : ∃ Pk : H →L[ℂ] H, Pk = orderedKernelProj A.effects k := ⟨_, rfl⟩
  have hPk_proj : IsStarProjection Pk :=
    hPk_def ▸ isStarProjection_orderedKernelProj A.effects k
  have hAm_ker : ∀ m j : ℕ, j < k → ∀ x ∈ Fk, Am m j x = 0 := by
    intro m
    induction m with
    | zero =>
      intro j hj x hx
      rw [hFk_def] at hx
      exact (mem_orderedKernelSubspace_iff A.effects k x).mp hx j hj
    | succ m ihm =>
      intro j hj x hx
      have hR_fix : ∀ i ≤ j, residualSeq (Am m) i x = x := by
        intro i
        induction i with
        | zero => intro _; rfl
        | succ i ihi =>
          intro hij
          have hRi := ihi (Nat.le_of_succ_le hij)
          have hsqrt_x : CFC.sqrt (residualSeq (Am m) i) x = x :=
            cfc_sqrt_apply_eq_self (isPositiveContraction_residualSeq (hAm_pc m) i) hRi
          rw [residualSeq_succ]
          change CFC.sqrt (residualSeq (Am m) i) ((1 - Am m i)
            (CFC.sqrt (residualSeq (Am m) i) x)) = x
          rw [hsqrt_x, sub_apply, one_apply_eq_self,
            ihm i (lt_of_lt_of_le (Nat.lt_succ_self i) (hij.trans (le_of_lt hj))) x hx,
            sub_zero, hsqrt_x]
      have hRj := hR_fix j le_rfl
      have hsqrt_x : CFC.sqrt (residualSeq (Am m) j) x = x :=
        cfc_sqrt_apply_eq_self (isPositiveContraction_residualSeq (hAm_pc m) j) hRj
      dsimp only [Am]
      rw [iteratedResidualTransform_succ_inl, extractedSeq_def]
      change CFC.sqrt (residualSeq (Am m) j) (Am m j (CFC.sqrt (residualSeq (Am m) j) x)) = 0
      rw [hsqrt_x, ihm j hj x hx, map_zero]
  have hSm_fix : ∀ m : ℕ, ∀ x ∈ Fk, S m x = x := by
    intro m x hx
    rw [hS_eq m, sub_apply, one_apply_eq_self]
    simp only [sum_apply]
    have hzero : ∑ j ∈ Finset.range k, Am (m + 1) j x = 0 :=
      Finset.sum_eq_zero fun j hj ↦ hAm_ker (m + 1) j (Finset.mem_range.mp hj) x hx
    rw [hzero, sub_zero]
  have hsqrt_fix : ∀ m : ℕ, ∀ x ∈ Fk, CFC.sqrt (S m) x = x := fun m x hx ↦
    cfc_sqrt_apply_eq_self (hS_pc m) (hSm_fix m x hx)
  have hsqrt_orth : ∀ m : ℕ, ∀ y ∈ Fkᗮ, CFC.sqrt (S m) y ∈ Fkᗮ := by
    intro m y hy
    rw [Submodule.mem_orthogonal] at hy ⊢
    intro x hx
    have hSsa : (CFC.sqrt (S m)).adjoint = CFC.sqrt (S m) := (hS_pc m).sqrt.isSelfAdjoint
    calc
      ⟪x, CFC.sqrt (S m) y⟫_ℂ = ⟪(CFC.sqrt (S m)).adjoint x, y⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
      _ = ⟪CFC.sqrt (S m) x, y⟫_ℂ := by rw [hSsa]
      _ = ⟪x, y⟫_ℂ := by rw [hsqrt_fix m x hx]
      _ = 0 := hy x hx
  obtain ⟨ε₀, hε₀_pos, hε₀_le⟩ := hgap_k
  rw [← hPk_def] at hε₀_le
  obtain ⟨ε, hε_def⟩ : ∃ ε : ℝ, ε = min ε₀ (1 / 2) := ⟨_, rfl⟩
  have hε_pos : 0 < ε := hε_def ▸ lt_min hε₀_pos (by norm_num)
  have hε_lt_one : ε < 1 := hε_def ▸ lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hε_le : ε • (1 - Pk) ≤ orderedCollapsedPartialSum A k := by
    have h1 : ε • (1 - Pk) ≤ ε₀ • (1 - Pk) := by
      rw [← sub_nonneg, ← sub_smul, hε_def]
      exact smul_nonneg (sub_nonneg.mpr (min_le_left _ _))
        (IsPositiveContraction.of_isStarProjection hPk_proj).one_sub.nonneg
    exact h1.trans hε₀_le
  obtain ⟨m₀, hm₀⟩ := Metric.tendsto_atTop.mp hS_tend (ε / 2) (half_pos hε_pos)
  obtain ⟨ρ, hρ_def⟩ : ∃ ρ : ℝ, ρ = Real.sqrt (1 - ε / 2) := ⟨_, rfl⟩
  have hρ_nonneg : 0 ≤ ρ := hρ_def ▸ Real.sqrt_nonneg _
  have hρ_lt_one : ρ < 1 := by
    rw [hρ_def]
    exact (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
  have hsqrt_contract : ∀ m ≥ m₀, ∀ y ∈ Fkᗮ, ‖CFC.sqrt (S m) y‖ ≤ ρ * ‖y‖ := by
    intro m hm y hy
    have hPy : Pk y = 0 := by
      rw [hPk_def]
      exact orderedKernelProj_apply_eq_zero_of_mem_orthogonal A.effects k (hFk_def ▸ hy)
    have hSinf_y : RCLike.re ⟪S_inf y, y⟫_ℂ ≤ (1 - ε) * ‖y‖ ^ 2 := by
      have hle1 : S_inf ≤ 1 - ε • (1 - Pk) := by
        rw [hS_inf_def, ContinuousLinearMap.le_def, ← ContinuousLinearMap.nonneg_iff_isPositive]
        have hsub : (1 - ε • (1 - Pk)) - (1 - orderedCollapsedPartialSum A k) =
            orderedCollapsedPartialSum A k - ε • (1 - Pk) := by abel
        rw [hsub, sub_nonneg]
        exact hε_le
      have hre := re_inner_le_of_le hle1 y
      have hrhs : RCLike.re ⟪(1 - ε • (1 - Pk)) y, y⟫_ℂ = (1 - ε) * ‖y‖ ^ 2 := by
        rw [sub_apply, inner_sub_left, one_apply_eq_self, smul_apply, sub_apply,
          one_apply_eq_self, hPy, sub_zero, map_sub, ← Complex.coe_smul, inner_smul_left,
          Complex.conj_ofReal]
        simp [inner_self_eq_norm_sq_to_K]
        norm_cast
        ring
      rwa [hrhs] at hre
    have hSm_diff : RCLike.re ⟪(S m - S_inf) y, y⟫_ℂ ≤ (ε / 2) * ‖y‖ ^ 2 := by
      have hdist : ‖S m - S_inf‖ < ε / 2 := by
        simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hm₀ m hm
      calc
        RCLike.re ⟪(S m - S_inf) y, y⟫_ℂ ≤ ‖⟪(S m - S_inf) y, y⟫_ℂ‖ := RCLike.re_le_norm _
        _ ≤ ‖(S m - S_inf) y‖ * ‖y‖ := norm_inner_le_norm _ _
        _ ≤ (‖S m - S_inf‖ * ‖y‖) * ‖y‖ := by
          gcongr; exact (S m - S_inf).le_opNorm y
        _ ≤ ((ε / 2) * ‖y‖) * ‖y‖ := by gcongr
        _ = (ε / 2) * ‖y‖ ^ 2 := by ring
    have hSm_re : RCLike.re ⟪S m y, y⟫_ℂ ≤ (1 - ε / 2) * ‖y‖ ^ 2 := by
      have heq : RCLike.re ⟪S m y, y⟫_ℂ =
          RCLike.re ⟪S_inf y, y⟫_ℂ + RCLike.re ⟪(S m - S_inf) y, y⟫_ℂ := by
        rw [sub_apply, inner_sub_left, map_sub]
        ring
      linarith
    have hsq : ‖CFC.sqrt (S m) y‖ ^ 2 ≤ (ρ * ‖y‖) ^ 2 := by
      rw [inner_sqrt_sq_eq_re_inner (hS_pc m).nonneg y, mul_pow, hρ_def,
        Real.sq_sqrt (by linarith)]
      exact hSm_re
    nlinarith [norm_nonneg (CFC.sqrt (S m) y), mul_nonneg hρ_nonneg (norm_nonneg y)]
  let Z : ℕ → (H →L[ℂ] H) := Nat.rec 1 (fun m Zm ↦ CFC.sqrt (S m) * Zm)
  have hAm_conj : ∀ m : ℕ, Am m k = Z m * A.effects k * (Z m).adjoint := by
    intro m
    induction m with
    | zero => simp [Z, Am, ContinuousLinearMap.adjoint_one]
    | succ m ih =>
      have hSsa : star (CFC.sqrt (S m)) = CFC.sqrt (S m) := (hS_pc m).sqrt.isSelfAdjoint.star_eq
      dsimp only [Am]
      rw [iteratedResidualTransform_succ_inl, extractedSeq_def]
      have hS_m : residualSeq (fun n ↦ (iteratedResidualTransform A m).effects (Sum.inl n)) k =
          S m := by
        rw [hS_def]
      rw [hS_m]
      change CFC.sqrt (S m) * Am m k * CFC.sqrt (S m) =
        (CFC.sqrt (S m) * Z m) * A.effects k * star (CFC.sqrt (S m) * Z m)
      rw [ih, star_mul, hSsa]
      simp only [mul_assoc]
      rfl
  have hZ_fix : ∀ m : ℕ, ∀ x ∈ Fk, Z m x = x := by
    intro m
    induction m with
    | zero => intro x _; rfl
    | succ m ih =>
      intro x hx
      change CFC.sqrt (S m) (Z m x) = x
      rw [ih x hx, hsqrt_fix m x hx]
  have hZ_orth_bound : ∀ m : ℕ, ∀ y ∈ Fkᗮ, Z m y ∈ Fkᗮ ∧ ‖Z m y‖ ≤ ‖y‖ := by
    intro m
    induction m with
    | zero => intro y hy; exact ⟨hy, le_rfl⟩
    | succ m ih =>
      intro y hy
      obtain ⟨hy_m, hnorm_m⟩ := ih y hy
      refine ⟨hsqrt_orth m (Z m y) hy_m, ?_⟩
      change ‖CFC.sqrt (S m) (Z m y)‖ ≤ ‖y‖
      exact ((CFC.sqrt (S m)).le_opNorm _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (hS_pc m).sqrt.norm_le_one).trans hnorm_m)
  have hZ_decay : ∀ d : ℕ, ∀ y ∈ Fkᗮ, ‖Z (m₀ + d) y‖ ≤ ρ ^ d * ‖y‖ := by
    intro d
    induction d with
    | zero => intro y hy; simpa using (hZ_orth_bound m₀ y hy).2
    | succ d ih =>
      intro y hy
      rw [← Nat.add_assoc]
      change ‖CFC.sqrt (S (m₀ + d)) (Z (m₀ + d) y)‖ ≤ ρ ^ (d + 1) * ‖y‖
      have hy_md : Z (m₀ + d) y ∈ Fkᗮ := (hZ_orth_bound (m₀ + d) y hy).1
      calc
        ‖CFC.sqrt (S (m₀ + d)) (Z (m₀ + d) y)‖ ≤ ρ * ‖Z (m₀ + d) y‖ :=
          hsqrt_contract (m₀ + d) (Nat.le_add_right m₀ d) _ hy_md
        _ ≤ ρ * (ρ ^ d * ‖y‖) := mul_le_mul_of_nonneg_left (ih y hy) hρ_nonneg
        _ = ρ ^ (d + 1) * ‖y‖ := by rw [pow_succ', mul_assoc]
  have hZ_tend : Tendsto (fun m : ℕ ↦ ‖Z m - Pk‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨D, hD⟩ := exists_pow_lt_of_lt_one hδ hρ_lt_one
    refine ⟨m₀ + D, fun m hm ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hop : ‖Z m - Pk‖ ≤ ρ ^ (m - m₀) := by
      refine (Z m - Pk).opNorm_le_bound (pow_nonneg hρ_nonneg _) fun v ↦ ?_
      have hPk_mem : Pk v ∈ Fk := by
        rw [hPk_def, hFk_def]
        exact orderedKernelProj_apply_mem A.effects k v
      have hv_split : (Z m - Pk) v = Z m (v - Pk v) := by
        have hv : v = Pk v + (v - Pk v) := (add_sub_cancel (Pk v) v).symm
        rw [sub_apply]
        conv_lhs => lhs; rw [hv, map_add, hZ_fix m (Pk v) hPk_mem]
        abel
      have horth_norm : ‖v - Pk v‖ ≤ ‖v‖ := by
        have h1Pk : IsPositiveContraction (1 - Pk) :=
          (IsPositiveContraction.of_isStarProjection hPk_proj).one_sub
        simpa using ((1 - Pk).le_opNorm v).trans
          (mul_le_of_le_one_left (norm_nonneg v) h1Pk.norm_le_one)
      have hPk_orth : v - Pk v ∈ Fkᗮ := by
        rw [hPk_def, hFk_def]
        exact sub_orderedKernelProj_mem_orthogonal A.effects k v
      have hmd : m₀ + (m - m₀) = m := Nat.add_sub_of_le ((Nat.le_add_right m₀ D).trans hm)
      rw [hv_split]
      calc
        ‖Z m (v - Pk v)‖ = ‖Z (m₀ + (m - m₀)) (v - Pk v)‖ := by rw [hmd]
        _ ≤ ρ ^ (m - m₀) * ‖v - Pk v‖ := hZ_decay (m - m₀) (v - Pk v) hPk_orth
        _ ≤ ρ ^ (m - m₀) * ‖v‖ := mul_le_mul_of_nonneg_left horth_norm (pow_nonneg hρ_nonneg _)
    exact hop.trans_lt ((pow_le_pow_of_le_one hρ_nonneg hρ_lt_one.le
      (Nat.le_sub_of_add_le (by omega))).trans_lt hD)
  have hZ_lim : Tendsto Z atTop (𝓝 Pk) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hZ_tend
  have hZadj_lim : Tendsto (fun m : ℕ ↦ (Z m).adjoint) atTop (𝓝 Pk) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have heq : (fun m : ℕ ↦ ‖(Z m).adjoint - Pk‖) = fun m ↦ ‖Z m - Pk‖ := by
      ext m
      have hPk_adj : Pk.adjoint = Pk := hPk_proj.isSelfAdjoint
      calc
        ‖(Z m).adjoint - Pk‖ = ‖(Z m - Pk).adjoint‖ := by
          rw [map_sub, hPk_adj]
        _ = ‖Z m - Pk‖ := ContinuousLinearMap.adjoint.norm_map _
    rw [heq]
    exact hZ_tend
  have hprod_lim : Tendsto (fun m : ℕ ↦ Z m * A.effects k * (Z m).adjoint) atTop
      (𝓝 (Pk * A.effects k * Pk)) :=
    (hZ_lim.mul tendsto_const_nhds).mul hZadj_lim
  have hAm_pt : ∀ m : ℕ, (iteratedResidualTransform A m).effects (Sum.inl k) =
      Z m * A.effects k * (Z m).adjoint := hAm_conj
  simp_rw [hAm_pt, collapsedEffect_def, ← hPk_def]
  exact tendsto_iff_norm_sub_tendsto_zero.mp hprod_lim

/-- Theorem 3.5 (`thm:3-5`): if for every `1 ≤ r ≤ k` there exists `ε_r > 0` such that
`G_r ≥ ε_r (1 - P_r)`, then `A^{(m)}_k` converges in operator norm to `P_k A_k P_k`. -/
theorem tendsto_norm_iteratedResidualTransform_of_gap (A : DiscretePOVM ℕ H) (k : ℕ)
    (hgap : ∀ r ∈ Finset.Icc 1 k,
      ∃ ε : ℝ, 0 < ε ∧ ε • (1 - orderedKernelProj A.effects r) ≤ orderedCollapsedPartialSum A r) :
    Tendsto (fun m : ℕ ↦
        ‖(iteratedResidualTransform A m).effects (Sum.inl k) - collapsedEffect A.effects k‖)
      atTop (𝓝 0) := by
  induction k using Nat.strong_induction_on with
  | ind k ihk =>
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp
    refine tendsto_norm_iteratedResidualTransform_step A k (fun j hj ↦ ?_)
      (hgap k (Finset.mem_Icc.mpr ⟨hk_pos, le_rfl⟩))
    refine ihk j hj fun r hr ↦ hgap r ?_
    rw [Finset.mem_Icc] at hr ⊢
    exact ⟨hr.1, hr.2.trans (le_of_lt hj)⟩

/-- Corollary 3.6 (`cor:3-6`): if `H` is finite-dimensional, then for every fixed `k : ℕ`,
`A^{(m)}_k` converges in operator norm as `m → ∞` to `P_k A_k P_k = collapsedEffect A.effects k`. -/
theorem tendsto_norm_iteratedResidualTransform_finiteDimensional
    [FiniteDimensional ℂ H] (A : DiscretePOVM ℕ H) (k : ℕ) :
    Tendsto (fun m : ℕ ↦
        ‖(iteratedResidualTransform A m).effects (Sum.inl k) - collapsedEffect A.effects k‖)
      atTop (𝓝 0) := by
  refine tendsto_norm_iteratedResidualTransform_of_gap A k fun r _ ↦ ?_
  set G := orderedCollapsedPartialSum A r
  set F := orderedKernelSubspace A.effects r
  set P := orderedKernelProj A.effects r
  have hG_pc := isPositiveContraction_orderedCollapsedPartialSum A r
  have hP_proj := isStarProjection_orderedKernelProj A.effects r
  have hG_ker : G.ker = F := ker_orderedCollapsedPartialSum A r
  by_cases hS_empty : (Metric.sphere (0 : Fᗮ) 1).Nonempty
  · have hcomp : IsCompact (Metric.sphere (0 : Fᗮ) 1) := isCompact_sphere (0 : Fᗮ) 1
    let f : Fᗮ → ℝ := fun u ↦ RCLike.re ⟪G (u : H), (u : H)⟫_ℂ
    have hf_cont : Continuous f := by
      have h1 : Continuous (fun u : Fᗮ ↦ (u : H)) := continuous_subtype_val
      exact (RCLike.continuous_re (K := ℂ)).comp ((G.continuous.comp h1).inner h1)
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := hcomp.exists_isMinOn hS_empty hf_cont.continuousOn
    set ε := f u₀
    have hu₀_norm : ‖(u₀ : H)‖ = 1 := by
      simpa using mem_sphere_zero_iff_norm.mp hu₀_mem
    have hε_pos : 0 < ε := by
      have h0 : 0 ≤ ε := re_inner_nonneg_of_nonneg hG_pc.nonneg (u₀ : H)
      refine lt_of_le_of_ne h0 fun hzero ↦ ?_
      have hGu₀ : G (u₀ : H) = 0 := eq_zero_of_nonneg_of_re_inner_eq_zero hG_pc.nonneg hzero.symm
      have hu₀_F : (u₀ : H) ∈ F := by
        have hmem : (u₀ : H) ∈ G.ker := LinearMap.mem_ker.mpr hGu₀
        rwa [hG_ker] at hmem
      have hu₀_zero : (u₀ : H) = 0 :=
        Submodule.disjoint_def.mp F.orthogonal_disjoint.symm (u₀ : H) u₀.2 hu₀_F
      rw [hu₀_zero, norm_zero] at hu₀_norm
      exact zero_ne_one hu₀_norm
    have hquad_orth : ∀ y ∈ Fᗮ, ε * ‖y‖ ^ 2 ≤ RCLike.re ⟪G y, y⟫_ℂ := by
      intro y hy
      by_cases hy0 : y = 0
      · simp [hy0]
      have hynorm : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
      let u : Fᗮ := (‖y‖⁻¹ : ℂ) • ⟨y, hy⟩
      have hu_sphere : u ∈ Metric.sphere (0 : Fᗮ) 1 := by
        simpa [u, mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y))] using
          inv_mul_cancel₀ hynorm
      have hfu : f u₀ ≤ f u := hu₀_min hu_sphere
      have hfu_eq : f u = ‖y‖⁻¹ ^ 2 * RCLike.re ⟪G y, y⟫_ℂ := by
        have hcoe : (u : H) = (‖y‖⁻¹ : ℂ) • y := rfl
        dsimp [f]
        rw [hcoe, map_smul, inner_smul_left, inner_smul_right, ← Complex.ofReal_inv,
          Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul]
        simp only [Complex.re_ofReal_mul]
        ring
      rw [hfu_eq] at hfu
      calc
        ε * ‖y‖ ^ 2 ≤ (‖y‖⁻¹ ^ 2 * RCLike.re ⟪G y, y⟫_ℂ) * ‖y‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hfu (sq_nonneg _)
        _ = RCLike.re ⟪G y, y⟫_ℂ := by
          field_simp [hynorm]
    refine ⟨ε, hε_pos, ?_⟩
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff']
    have hsmul_sa : IsSelfAdjoint (ε • (1 - P)) := by
      change star (ε • (1 - P)) = ε • (1 - P)
      rw [star_smul, star_trivial, hP_proj.one_sub.isSelfAdjoint.star_eq]
    refine ⟨hG_pc.isSelfAdjoint.sub hsmul_sa, fun x ↦ ?_⟩
    set y := x - P x
    have hy_orth : y ∈ Fᗮ := Submodule.sub_starProjection_mem_orthogonal x
    have hGPx : G (P x) = 0 := by
      have hmem : P x ∈ G.ker := by
        rw [hG_ker]
        exact Submodule.starProjection_apply_mem F x
      exact hmem
    have hGadj : G.adjoint = G := hG_pc.isSelfAdjoint
    have hGx_inner : ⟪G x, x⟫_ℂ = ⟪G y, y⟫_ℂ := by
      have hx_eq : x = P x + y := (add_sub_cancel (P x) x).symm
      conv_lhs => rw [hx_eq, map_add, hGPx, zero_add, inner_add_right]
      have hcross : ⟪G y, P x⟫_ℂ = 0 := by
        calc
          ⟪G y, P x⟫_ℂ = ⟪y, G.adjoint (P x)⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_right G y (P x)).symm
          _ = ⟪y, G (P x)⟫_ℂ := by rw [hGadj]
          _ = 0 := by rw [hGPx, inner_zero_right]
      rw [hcross, zero_add]
    have hGy_real : ⟪G y, y⟫_ℂ = ((RCLike.re ⟪G y, y⟫_ℂ : ℝ) : ℂ) := by
      refine (Complex.conj_eq_iff_re.mp ?_).symm
      calc
        starRingEnd ℂ ⟪G y, y⟫_ℂ = ⟪y, G y⟫_ℂ := inner_conj_symm _ _
        _ = ⟪G.adjoint y, y⟫_ℂ := (ContinuousLinearMap.adjoint_inner_left G y y).symm
        _ = ⟪G y, y⟫_ℂ := by rw [hGadj]
    have h1 : ⟪(1 - P) x, x⟫_ℂ = ⟪y, y⟫_ℂ := by
      have h1P_sa : (1 - P).adjoint = 1 - P := hP_proj.one_sub.isSelfAdjoint
      have h1P_idem : (1 - P) ((1 - P) x) = (1 - P) x :=
        congrArg (fun f : H →L[ℂ] H ↦ f x) hP_proj.one_sub.isIdempotentElem
      have hy_eq : (1 - P) x = y := rfl
      calc
        ⟪(1 - P) x, x⟫_ℂ = ⟪(1 - P) ((1 - P) x), x⟫_ℂ := by rw [h1P_idem]
        _ = ⟪(1 - P).adjoint ((1 - P) x), x⟫_ℂ := by rw [h1P_sa]
        _ = ⟪(1 - P) x, (1 - P) x⟫_ℂ := ContinuousLinearMap.adjoint_inner_left _ _ _
        _ = ⟪y, y⟫_ℂ := by rw [hy_eq]
    rw [sub_apply, smul_apply, inner_sub_left, hGx_inner, hGy_real]
    have hsmul_c : ⟪ε • (1 - P) x, x⟫_ℂ = ((ε * ‖y‖ ^ 2 : ℝ) : ℂ) := by
      change ⟪ε • y, x⟫_ℂ = ((ε * ‖y‖ ^ 2 : ℝ) : ℂ)
      have hy_x : ⟪y, x⟫_ℂ = ⟪y, y⟫_ℂ := h1
      rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, hy_x,
        inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    rw [hsmul_c]
    refine Complex.le_def.mpr ⟨?_, ?_⟩
    · simp only [RCLike.re_to_complex, Complex.sub_re, Complex.ofReal_re, Complex.zero_re]
      have hq := hquad_orth y hy_orth
      rw [RCLike.re_to_complex] at hq
      linarith
    · simp only [RCLike.re_to_complex, Complex.sub_im, Complex.ofReal_im, sub_self, Complex.zero_im]
  · refine ⟨1, zero_lt_one, ?_⟩
    rw [one_smul]
    have h1P0 : 1 - P = 0 := by
      ext x
      have hy_orth : x - P x ∈ Fᗮ := Submodule.sub_starProjection_mem_orthogonal x
      have hy0 : x - P x = 0 := by
        by_contra hne
        let u : Fᗮ := (‖x - P x‖⁻¹ : ℂ) • ⟨x - P x, hy_orth⟩
        have hunit : u ∈ Metric.sphere (0 : Fᗮ) 1 := by
          simpa [u, mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))] using
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)
        exact hS_empty ⟨u, hunit⟩
      exact hy0
    rw [h1P0]
    exact hG_pc.nonneg

end GapAndFiniteDim

section Example37

private def l2DiagCLM (d : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ n : ℕ, ‖d n‖ ≤ C) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ d n * x n, by
        change Memℓp (fun n ↦ d n * x n) 2
        rw [memℓp_gen_iff (by norm_num)]
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
          (((memℓp_gen_iff (by norm_num)).mp (lp.memℓp x)).mul_left (C ^ (2 : ℝ)))
        rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg _) (hd n) (by norm_num)) (by positivity)⟩
      map_add' := fun x y ↦ by
        ext n
        exact mul_add (d n) (x n) (y n)
      map_smul' := fun c x ↦ by
        ext n
        exact mul_left_comm (d n) c (x n) }
    C
    (fun x ↦ by
      have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by
        simp only [ENNReal.toReal_ofNat]
        norm_num
      rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (mul_nonneg hC (norm_nonneg x)) hp,
        lp.norm_rpow_eq_tsum hp, Real.mul_rpow hC (norm_nonneg x), lp.norm_rpow_eq_tsum hp]
      have hsumm1 : Summable (fun n : ℕ ↦ ‖d n * x n‖ ^ (2 : ℝ≥0∞).toReal) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
          (((memℓp_gen_iff hp).mp (lp.memℓp x)).mul_left (C ^ (2 : ℝ≥0∞).toReal))
        rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg _) (hd n) hp.le) (by positivity)
      rw [← Summable.tsum_mul_left _ ((memℓp_gen_iff hp).mp (lp.memℓp x))]
      refine hsumm1.tsum_le_tsum (fun n ↦ ?_)
        (((memℓp_gen_iff hp).mp (lp.memℓp x)).mul_left (C ^ (2 : ℝ≥0∞).toReal))
      change ‖d n * x n‖ ^ (2 : ℝ≥0∞).toReal ≤ C ^ (2 : ℝ≥0∞).toReal * ‖x n‖ ^ (2 : ℝ≥0∞).toReal
      rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (norm_nonneg _) (hd n) hp.le) (by positivity))

private lemma l2DiagCLM_apply (d : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ n : ℕ, ‖d n‖ ≤ C)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    l2DiagCLM d hC hd x n = d n * x n :=
  rfl

private lemma isPositiveContraction_l2DiagCLM {d : ℕ → ℝ}
    (hd0 : ∀ n : ℕ, 0 ≤ d n) (hd1 : ∀ n : ℕ, d n ≤ 1) :
    IsPositiveContraction
      (l2DiagCLM (fun n ↦ (d n : ℂ)) zero_le_one fun n ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (hd0 n)]
        exact hd1 n) := by
  set T := l2DiagCLM (fun n ↦ (d n : ℂ)) zero_le_one fun n ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (hd0 n)]
    exact hd1 n
  have hTsa : IsSelfAdjoint T := by
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
    calc
      ⟪(star T) x, y⟫_ℂ = ⟪T.adjoint x, y⟫_ℂ := rfl
      _ = ⟪x, T y⟫_ℂ := ContinuousLinearMap.adjoint_inner_left T y x
      _ = ∑' n : ℕ, ⟪x n, (d n : ℂ) * y n⟫_ℂ := lp.inner_eq_tsum x (T y)
      _ = ∑' n : ℕ, ⟪(d n : ℂ) * x n, y n⟫_ℂ := by
        congr 1; ext n
        simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
        ring
      _ = ⟪T x, y⟫_ℂ := (lp.inner_eq_tsum (T x) y).symm
  have hT_inner : ∀ x : lp (fun _ : ℕ ↦ ℂ) 2,
      ⟪T x, x⟫_ℂ = ((∑' n : ℕ, d n * ‖x n‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    have hsumm_d : Summable (fun n : ℕ ↦ d n * ‖x n‖ ^ 2) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (hd0 _) (sq_nonneg _)) (fun n ↦ ?_)
        (by simpa [Real.rpow_two] using (memℓp_gen_iff (by norm_num)).mp (lp.memℓp x))
      exact mul_le_of_le_one_left (sq_nonneg _) (hd1 n)
    have h1 : ⟪T x, x⟫_ℂ = ∑' n : ℕ, ((d n * ‖x n‖ ^ 2 : ℝ) : ℂ) := by
      rw [lp.inner_eq_tsum (T x) x]
      congr 1; ext n
      rw [l2DiagCLM_apply, RCLike.inner_apply, Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_conj_mul_self]
      simp only [map_mul, Complex.conj_ofReal]
      ring
    have hmap := Complex.ofRealCLM.map_tsum hsumm_d
    simp only [Complex.ofRealCLM_apply] at hmap
    exact h1.trans hmap.symm
  refine (isPositiveContraction_iff _).mpr ⟨?_, ?_⟩
  · rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
    refine ⟨hTsa, fun x ↦ ?_⟩
    rw [hT_inner x]
    exact Complex.le_def.mpr
      ⟨by simpa using tsum_nonneg fun n ↦ mul_nonneg (hd0 n) (sq_nonneg _), by simp⟩
  · rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff']
    refine ⟨IsSelfAdjoint.sub (star_one _) hTsa, fun x ↦ ?_⟩
    rw [sub_apply, one_apply_eq_self, inner_sub_left, hT_inner x]
    have hsumm_x : Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by
      simpa [Real.rpow_two] using (memℓp_gen_iff (by norm_num)).mp (lp.memℓp x)
    have hx_norm : ⟪x, x⟫_ℂ = ((∑' n : ℕ, ‖x n‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : ⟪x, x⟫_ℂ = ∑' n : ℕ, ((‖x n‖ ^ 2 : ℝ) : ℂ) := by
        rw [lp.inner_eq_tsum x x]
        congr 1; ext n
        rw [RCLike.inner_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
        ring
      have hmap := Complex.ofRealCLM.map_tsum hsumm_x
      simp only [Complex.ofRealCLM_apply] at hmap
      exact h1.trans hmap.symm
    rw [hx_norm, ← Complex.ofReal_sub]
    have hle_tsum : ∑' n : ℕ, d n * ‖x n‖ ^ 2 ≤ ∑' n : ℕ, ‖x n‖ ^ 2 :=
      Summable.tsum_le_tsum (fun n ↦ mul_le_of_le_one_left (sq_nonneg _) (hd1 n))
        (Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (hd0 _) (sq_nonneg _))
          (fun n ↦ mul_le_of_le_one_left (sq_nonneg _) (hd1 n)) hsumm_x) hsumm_x
    exact Complex.le_def.mpr ⟨by simpa using sub_nonneg.mpr hle_tsum, by simp⟩

/-- Example 3.7 (`ex:3-7`): on `H = ℓ²(ℕ)` with standard basis `(e_n)_{n ≥ 0}`, the commuting
ordered POVM `A = (A_0, 1 - A_0, 0, …)` defined by `A_0 e_n = (n + 1)⁻¹ e_n` has
`A^{(m)}_1 = (1 - A_0)^{m + 1} → 0` strongly as `m → ∞`, yet `‖A^{(m)}_1‖ = 1` for every `m`
and `A_0 ≥ ε • 1` fails for every `ε > 0`. -/
theorem example3_7_no_norm_convergence :
    ∃ A : DiscretePOVM ℕ (lp (fun _ : ℕ ↦ ℂ) 2),
      (∀ i j : ℕ, Commute (A.effects i) (A.effects j)) ∧
      (∀ m : ℕ, (iteratedResidualTransform A m).effects (Sum.inl 1) =
        (1 - A.effects 0) ^ (m + 1)) ∧
      (∀ x : lp (fun _ : ℕ ↦ ℂ) 2,
        Tendsto (fun m : ℕ ↦ (iteratedResidualTransform A m).effects (Sum.inl 1) x)
          atTop (𝓝 0)) ∧
      (∀ m : ℕ, ‖(iteratedResidualTransform A m).effects (Sum.inl 1)‖ = 1) ∧
      (∀ ε : ℝ, 0 < ε → ¬ (ε • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ≤
        orderedCollapsedPartialSum A 1)) := by
  let d : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℝ)
  have hd0 : ∀ n : ℕ, 0 ≤ d n := fun n ↦ by positivity
  have hd1 : ∀ n : ℕ, d n ≤ 1 := fun n ↦ by
    dsimp [d]
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let A₀ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    l2DiagCLM (fun n ↦ (d n : ℂ)) zero_le_one fun n ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (hd0 n)]
      exact hd1 n
  have hA₀_pc : IsPositiveContraction A₀ := isPositiveContraction_l2DiagCLM hd0 hd1
  let eff : ℕ → (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
    | 0 => A₀
    | 1 => 1 - A₀
    | _ + 2 => 0
  let A : DiscretePOVM ℕ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    { effects := eff
      nonneg := by
        rintro (_ | _ | k)
        · exact hA₀_pc.nonneg
        · exact hA₀_pc.one_sub.nonneg
        · exact le_rfl
      hasSum_id := fun x ↦ by
        have hfin : HasSum (fun n : ℕ ↦ eff n x) (∑ n ∈ ({0, 1} : Finset ℕ), eff n x) :=
          hasSum_sum_of_ne_finset_zero fun n hn ↦ by
            rcases n with _ | _ | k
            · exact (hn (by simp)).elim
            · exact (hn (by simp)).elim
            · rfl
        have hsum2 : ∑ n ∈ ({0, 1} : Finset ℕ), eff n x = x := by
          rw [Finset.sum_pair (by decide)]
          change A₀ x + (x - A₀ x) = x
          exact add_sub_cancel (A₀ x) x
        rwa [hsum2] at hfin }
  have hcomm : ∀ i j : ℕ, Commute (A.effects i) (A.effects j) := by
    rintro (_ | _ | i) (_ | _ | j) <;>
      simp [A, eff, Commute.refl, Commute.one_left, Commute.one_right, Commute.sub_left,
        Commute.sub_right]
  have hformula : ∀ m : ℕ, (iteratedResidualTransform A m).effects (Sum.inl 1) =
      (1 - A.effects 0) ^ (m + 1) := by
    intro m
    rw [iteratedResidualTransform_one_coord]
    have hA1 : A.effects 1 = 1 - A.effects 0 := rfl
    rw [hA1]
    exact sqrt_pow_mul_self_mul_sqrt_pow (A.isPositiveContraction 0).one_sub.nonneg m
  have hker0 : (A.effects 0).ker = ⊥ := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_bot]
    constructor
    · intro hx
      ext n
      have h0 : A₀ x n = 0 := congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v n) hx
      rw [l2DiagCLM_apply] at h0
      have hd_ne : ((d n : ℝ) : ℂ) ≠ 0 := by
        dsimp [d]
        exact_mod_cast (ne_of_gt (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ)))
      exact (mul_eq_zero.mp h0).resolve_left hd_ne
    · intro hx; rw [hx, map_zero]
  have hstrong : ∀ x : lp (fun _ : ℕ ↦ ℂ) 2,
      Tendsto (fun m : ℕ ↦ (iteratedResidualTransform A m).effects (Sum.inl 1) x) atTop (𝓝 0) := by
    intro x
    have ht := tendsto_iteratedResidualTransform_one_coord A x
    have hB1 : collapsedEffect A.effects 1 = 0 := by
      rw [collapsedEffect_def, orderedKernelProj_one, starProjection_congr hker0]
      simp
    rwa [hB1, zero_apply] at ht
  have hnorm_eq : ∀ m : ℕ, ‖(iteratedResidualTransform A m).effects (Sum.inl 1)‖ = 1 := by
    intro m
    refine le_antisymm
      ((iteratedResidualTransform A m).isPositiveContraction (Sum.inl 1)).norm_le_one ?_
    rw [hformula m]
    have hev : ∀ n : ℕ, (1 - d n) ^ (m + 1) ≤ ‖(1 - A.effects 0) ^ (m + 1)‖ := by
      intro n
      let en : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 n 1
      have hen_norm : ‖en‖ = 1 := by
        simp [en, lp.norm_single]
      have h1A_en : ∀ r : ℕ, ((1 - A.effects 0) ^ r) en =
          (((1 - d n) ^ r : ℝ) : ℂ) • en := by
        intro r
        induction r with
        | zero => simp
        | succ r ihr =>
          rw [pow_succ']
          change (1 - A.effects 0) (((1 - A.effects 0) ^ r) en) = _
          rw [ihr, map_smul]
          have hstep : (1 - A.effects 0) en = ((1 - d n : ℝ) : ℂ) • en := by
            ext k
            change en k - A₀ en k = ((1 - d n : ℝ) : ℂ) * en k
            rw [l2DiagCLM_apply]
            by_cases hkn : k = n
            · subst hkn
              simp [en, lp.single_apply, Complex.ofReal_sub]
            · simp [en, lp.single_apply, hkn]
          rw [hstep, smul_smul, ← Complex.ofReal_mul, ← pow_succ (1 - d n) r]
      have hnorm_apply : ‖((1 - A.effects 0) ^ (m + 1)) en‖ = (1 - d n) ^ (m + 1) := by
        rw [h1A_en (m + 1), norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr (hd1 n)) _), hen_norm, mul_one]
      have hle := ((1 - A.effects 0) ^ (m + 1)).le_opNorm en
      rw [hnorm_apply, hen_norm, mul_one] at hle
      exact hle
    have htend_seq : Tendsto (fun n : ℕ ↦ (1 - d n) ^ (m + 1)) atTop (𝓝 1) := by
      have hd_lim : Tendsto d atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hd_lim
      rw [sub_zero] at hsub
      simpa using hsub.pow (m + 1)
    exact le_of_tendsto' htend_seq hev
  have hno_gap : ∀ ε : ℝ, 0 < ε →
      ¬ (ε • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ≤
        orderedCollapsedPartialSum A 1) := by
    intro ε hε hle
    have hG1 : orderedCollapsedPartialSum A 1 = A.effects 0 := by
      rw [orderedCollapsedPartialSum_def, Finset.sum_range_one, collapsedEffect_zero]
    rw [hG1] at hle
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hdn_lt : d n < ε := by
      dsimp [d]
      rw [div_lt_iff₀ hn_pos]
      have h1 : 1 < ε * (n : ℝ) := (div_lt_iff₀' hε).mp hn
      linarith
    let en : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 n 1
    have hre := re_inner_le_of_le hle en
    have hen_norm : ‖en‖ = 1 := by
      simp [en, lp.norm_single]
    have hlhs : RCLike.re ⟪(ε • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) en, en⟫_ℂ =
        ε := by
      have hsmul_en : (ε • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) en =
          (ε : ℂ) • en := by
        ext k
        change (ε • en) k = ((ε : ℂ) • en) k
        rw [lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, Complex.real_smul,
          smul_eq_mul]
      rw [hsmul_en, inner_smul_left, Complex.conj_ofReal]
      simp only [RCLike.re_to_complex, inner_self_eq_norm_sq_to_K, hen_norm, one_pow, map_one,
        mul_one, Complex.ofReal_re]
    have hrhs : RCLike.re ⟪A.effects 0 en, en⟫_ℂ = d n := by
      have hAen : A.effects 0 en = ((d n : ℝ) : ℂ) • en := by
        ext k
        change A₀ en k = ((d n : ℝ) : ℂ) * en k
        rw [l2DiagCLM_apply]
        by_cases hkn : k = n
        · subst hkn; simp [en, lp.single_apply]
        · simp [en, lp.single_apply, hkn]
      rw [hAen, inner_smul_left, Complex.conj_ofReal]
      simp only [RCLike.re_to_complex, inner_self_eq_norm_sq_to_K, hen_norm, one_pow, map_one,
        mul_one, Complex.ofReal_re]
    rw [hlhs, hrhs] at hre
    linarith
  exact ⟨A, hcomm, hformula, hstrong, hnorm_eq, hno_gap⟩

end Example37

section CollapseStructureAndExamples

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Theorem 3.9 (`thm:3-9`, pairwise orthogonality): the surviving original coordinates
`B_k = P_k A_k P_k` of the collapsed limiting POVM are pairwise orthogonal: `B_i B_j = 0` for
`i ≠ j`. -/
theorem collapsedEffect_pairwise_orthogonal (A : DiscretePOVM ℕ H) {i j : ℕ} (hij : i ≠ j) :
    collapsedEffect A.effects i * collapsedEffect A.effects j = 0 :=
  collapsedEffect_comp_eq_zero_of_ne A.isPositiveContraction hij

/-- Theorem 3.9 (`thm:3-9`, right product with escape effect): for every `i : ℕ`,
`B_i B_esc = B_i - B_i ^ 2`. -/
theorem collapsedEffect_mul_collapsedEscape (A : DiscretePOVM ℕ H) (i : ℕ) :
    collapsedEffect A.effects i * collapsedEscape A =
      collapsedEffect A.effects i - collapsedEffect A.effects i ^ 2 := by
  set B := collapsedEffect A.effects
  have hB_pc := isPositiveContraction_collapsedEffect A.isPositiveContraction
  have hsumm : ∀ x : H, Summable (fun k : ℕ ↦ B k x) := fun x ↦
    summable_apply_of_sum_le_one (fun k ↦ (hB_pc k).nonneg)
      (sum_collapsedEffect_le_one A.isPositiveContraction) x
  set S := ContinuousLinearMap.strongLimitOfTendsto
    (fun N : ℕ ↦ ∑ k ∈ Finset.range N, B k)
    (fun x ↦ ⟨∑' k : ℕ, B k x, by simpa [sum_apply] using (hsumm x).hasSum.tendsto_sum_nat⟩)
  have hS_apply : ∀ x : H, S x = ∑' k : ℕ, B k x := fun x ↦
    ContinuousLinearMap.strongLimitOfTendsto_apply_eq _ _
      (by simpa [sum_apply] using (hsumm x).hasSum.tendsto_sum_nat)
  have hBiS : B i * S = B i ^ 2 := by
    ext x
    have hsum1 : HasSum (fun k : ℕ ↦ B i (B k x)) (B i (S x)) := by
      rw [hS_apply x]
      exact HasSum.map (hsumm x).hasSum (B i) (B i).continuous
    have hsum2 : HasSum (fun k : ℕ ↦ B i (B k x)) (B i (B i x)) := by
      refine hasSum_single i fun k hki ↦ ?_
      change (B i * B k) x = 0
      rw [collapsedEffect_pairwise_orthogonal A hki.symm, zero_apply]
    have heq := hsum1.unique hsum2
    simpa [sq] using heq
  have hesc : collapsedEscape A = 1 - S := rfl
  rw [hesc, mul_sub, mul_one, hBiS]

/-- Theorem 3.9 (`thm:3-9`, left product with escape effect): for every `i : ℕ`,
`B_esc B_i = B_i - B_i ^ 2`. -/
theorem collapsedEscape_mul_collapsedEffect (A : DiscretePOVM ℕ H) (i : ℕ) :
    collapsedEscape A * collapsedEffect A.effects i =
      collapsedEffect A.effects i - collapsedEffect A.effects i ^ 2 := by
  have hBi_sa : IsSelfAdjoint (collapsedEffect A.effects i) :=
    (isPositiveContraction_collapsedEffect A.isPositiveContraction i).isSelfAdjoint
  have hesc_sa : IsSelfAdjoint (collapsedEscape A) :=
    isSelfAdjoint_of_nonneg (collapsedEscape_nonneg A)
  have hstar := congrArg star (collapsedEffect_mul_collapsedEscape A i)
  rw [star_mul, star_sub, star_pow, hBi_sa.star_eq, hesc_sa.star_eq] at hstar
  exact hstar

/-- Theorem 3.9 (`thm:3-9`, commutativity with escape effect): every surviving coordinate `B_i`
commutes with `B_esc`. -/
theorem collapsedEffect_commute_collapsedEscape (A : DiscretePOVM ℕ H) (i : ℕ) :
    Commute (collapsedEffect A.effects i) (collapsedEscape A) := by
  rw [Commute, SemiconjBy, collapsedEffect_mul_collapsedEscape, collapsedEscape_mul_collapsedEffect]

/-- Theorem 3.9 (`thm:3-9`): the collapsed limiting POVM `collapseMap A = (B_0, B_1, …, B_esc)`
is commutative. -/
theorem commute_collapseMap (A : DiscretePOVM ℕ H) (α β : ℕ ⊕ Fin 1) :
    Commute ((collapseMap A).effects α) ((collapseMap A).effects β) := by
  rcases α with i | i <;> rcases β with j | j
  · by_cases hij : i = j
    · subst hij; exact Commute.refl _
    · rw [Commute, SemiconjBy, collapseMap_effects_inl, collapseMap_effects_inl,
        collapsedEffect_pairwise_orthogonal A hij,
        collapsedEffect_pairwise_orthogonal A (Ne.symm hij)]
  · fin_cases j
    exact collapsedEffect_commute_collapsedEscape A i
  · fin_cases i
    exact (collapsedEffect_commute_collapsedEscape A j).symm
  · fin_cases i; fin_cases j; exact Commute.refl _

/-- Example 3.10 (`ex:3-10`): explicit noncommuting ordered POVM on `ℂ²` (`EuclideanSpace ℂ
(Fin 2)`) with `A_0 = diag(2/5, 0)`, `A_1 = [[1/10, 1/10], [1/10, 3/10]]`,
`A_2 = 1 - A_0 - A_1 = [[1/2, -1/10], [-1/10, 7/10]]`, `A_k = 0` (`k ≥ 3`), showing
`A_0 A_1 ≠ A_1 A_0`, `B_0 = A_0`, `B_1 = diag(0, 3/10)`, `B_2 = 0`, `B_esc = diag(3/5, 7/10)`,
`B_0 B_esc = B_0 - B_0 ^ 2`, and `B_1 B_esc = B_1 - B_1 ^ 2`. -/
theorem example3_10_c2_noncommuting :
    ∃ A : DiscretePOVM ℕ (EuclideanSpace ℂ (Fin 2)),
      A.effects 0 * A.effects 1 ≠ A.effects 1 * A.effects 0 ∧
      (collapseMap A).effects (Sum.inl 0) =
        (Matrix.toEuclideanCLM : Matrix (Fin 2) (Fin 2) ℂ ≃⋆ₐ[ℂ] _)
          (!![(2 / 5 : ℂ), 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (collapseMap A).effects (Sum.inl 1) =
        (Matrix.toEuclideanCLM : Matrix (Fin 2) (Fin 2) ℂ ≃⋆ₐ[ℂ] _)
          (!![(0 : ℂ), 0; 0, 3 / 10] : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (collapseMap A).effects (Sum.inl 2) = 0 ∧
      (collapseMap A).effects (Sum.inr 0) =
        (Matrix.toEuclideanCLM : Matrix (Fin 2) (Fin 2) ℂ ≃⋆ₐ[ℂ] _)
          (!![(3 / 5 : ℂ), 0; 0, 7 / 10] : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (collapseMap A).effects (Sum.inl 0) * (collapseMap A).effects (Sum.inr 0) =
        (collapseMap A).effects (Sum.inl 0) - (collapseMap A).effects (Sum.inl 0) ^ 2 ∧
      (collapseMap A).effects (Sum.inl 1) * (collapseMap A).effects (Sum.inr 0) =
        (collapseMap A).effects (Sum.inl 1) - (collapseMap A).effects (Sum.inl 1) ^ 2 := by
  let toCLM : Matrix (Fin 2) (Fin 2) ℂ ≃⋆ₐ[ℂ]
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := Matrix.toEuclideanCLM
  let M₀ : Matrix (Fin 2) (Fin 2) ℂ := !![(2 / 5 : ℂ), 0; 0, 0]
  let M₁ : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 10 : ℂ), 1 / 10; 1 / 10, 3 / 10]
  let M₂ : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), -1 / 10; -1 / 10, 7 / 10]
  have hMsum : M₀ + M₁ + M₂ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [M₀, M₁, M₂]
  have hM₀_herm : M₀ᴴ = M₀ := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [M₀]
  have hM₁_herm : M₁ᴴ = M₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [M₁]
  have hM₂_herm : M₂ᴴ = M₂ := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [M₂]
  let A₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := toCLM M₀
  let A₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := toCLM M₁
  let A₂ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := toCLM M₂
  have hA₀_nonneg : 0 ≤ A₀ := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
    refine ⟨(by change star (toCLM M₀) = toCLM M₀; rw [← map_star]; exact congrArg toCLM hM₀_herm),
      fun x ↦ ?_⟩
    have h00 : M₀ 0 0 = 2 / 5 := by norm_num [M₀]
    have h01 : M₀ 0 1 = 0 := by norm_num [M₀]
    have h10 : M₀ 1 0 = 0 := by norm_num [M₀]
    have h11 : M₀ 1 1 = 0 := by norm_num [M₀]
    have h1 : ⟪A₀ x, x⟫_ℂ = (((2 / 5 : ℝ) * Complex.normSq (x 0) : ℝ) : ℂ) := by
      simp only [A₀, toCLM, PiLp.inner_apply, Matrix.ofLp_toEuclideanCLM, Fin.sum_univ_two,
        Matrix.mulVec, dotProduct, h00, h01, h10, h11, RCLike.inner_apply,
        Complex.normSq_eq_conj_mul_self, map_add, map_mul, map_div₀, map_zero, map_ofNat,
        Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
      ring
    rw [h1]
    exact Complex.le_def.mpr
      ⟨by simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 5) (Complex.normSq_nonneg _), by simp⟩
  have hA₁_nonneg : 0 ≤ A₁ := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
    refine ⟨(by change star (toCLM M₁) = toCLM M₁; rw [← map_star]; exact congrArg toCLM hM₁_herm),
      fun x ↦ ?_⟩
    have h00 : M₁ 0 0 = 1 / 10 := by norm_num [M₁]
    have h01 : M₁ 0 1 = 1 / 10 := by norm_num [M₁]
    have h10 : M₁ 1 0 = 1 / 10 := by norm_num [M₁]
    have h11 : M₁ 1 1 = 3 / 10 := by norm_num [M₁]
    have h1 : ⟪A₁ x, x⟫_ℂ =
        (((1 / 10 : ℝ) * Complex.normSq (x 0 + x 1) +
          (1 / 5 : ℝ) * Complex.normSq (x 1) : ℝ) : ℂ) := by
      simp only [A₁, toCLM, PiLp.inner_apply, Matrix.ofLp_toEuclideanCLM, Fin.sum_univ_two,
        Matrix.mulVec, dotProduct, h00, h01, h10, h11, RCLike.inner_apply,
        Complex.normSq_eq_conj_mul_self, map_add, map_mul, map_div₀, map_one, map_ofNat,
        Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat]
      ring
    rw [h1]
    exact Complex.le_def.mpr ⟨by
      simpa using add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10) (Complex.normSq_nonneg _))
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 5) (Complex.normSq_nonneg _)), by simp⟩
  have hA₂_nonneg : 0 ≤ A₂ := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
    refine ⟨(by change star (toCLM M₂) = toCLM M₂; rw [← map_star]; exact congrArg toCLM hM₂_herm),
      fun x ↦ ?_⟩
    have h00 : M₂ 0 0 = 1 / 2 := by norm_num [M₂]
    have h01 : M₂ 0 1 = -1 / 10 := by norm_num [M₂]
    have h10 : M₂ 1 0 = -1 / 10 := by norm_num [M₂]
    have h11 : M₂ 1 1 = 7 / 10 := by norm_num [M₂]
    have h1 : ⟪A₂ x, x⟫_ℂ =
        (((1 / 2 : ℝ) * Complex.normSq (x 0 - (1 / 5 : ℂ) * x 1) +
          (17 / 25 : ℝ) * Complex.normSq (x 1) : ℝ) : ℂ) := by
      simp only [A₂, toCLM, PiLp.inner_apply, Matrix.ofLp_toEuclideanCLM, Fin.sum_univ_two,
        Matrix.mulVec, dotProduct, h00, h01, h10, h11, RCLike.inner_apply,
        Complex.normSq_eq_conj_mul_self, map_add, map_sub, map_neg, map_mul, map_div₀, map_one,
        map_ofNat, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat]
      ring
    rw [h1]
    exact Complex.le_def.mpr ⟨by
      simpa using add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (Complex.normSq_nonneg _))
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 17 / 25) (Complex.normSq_nonneg _)), by simp⟩
  let eff : ℕ → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    | 0 => A₀
    | 1 => A₁
    | 2 => A₂
    | _ + 3 => 0
  let A : DiscretePOVM ℕ (EuclideanSpace ℂ (Fin 2)) :=
    { effects := eff
      nonneg := by
        rintro (_ | _ | _ | k)
        · exact hA₀_nonneg
        · exact hA₁_nonneg
        · exact hA₂_nonneg
        · exact le_rfl
      hasSum_id := fun x ↦ by
        have hfin : HasSum (fun n : ℕ ↦ eff n x) (∑ n ∈ ({0, 1, 2} : Finset ℕ), eff n x) :=
          hasSum_sum_of_ne_finset_zero fun n hn ↦ by
            rcases n with _ | _ | _ | k
            · exact (hn (by simp)).elim
            · exact (hn (by simp)).elim
            · exact (hn (by simp)).elim
            · rfl
        have hsum3 : ∑ n ∈ ({0, 1, 2} : Finset ℕ), eff n x = x := by
          have hs : ({0, 1, 2} : Finset ℕ) = insert 0 {1, 2} := rfl
          rw [hs, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
          change (A₀ + (A₁ + A₂)) x = x
          have h1 : A₀ + (A₁ + A₂) = 1 := by
            rw [← add_assoc]
            change toCLM M₀ + toCLM M₁ + toCLM M₂ = 1
            rw [← map_add, ← map_add, hMsum, map_one]
          rw [h1, one_apply_eq_self]
        rwa [hsum3] at hfin }
  have hnoncomm : A.effects 0 * A.effects 1 ≠ A.effects 1 * A.effects 0 := by
    intro heq
    have heq' : toCLM (M₀ * M₁) = toCLM (M₁ * M₀) := by
      simpa only [A, eff, A₀, A₁, map_mul] using heq
    have hm : M₀ * M₁ = M₁ * M₀ := EquivLike.injective toCLM heq'
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hm
    norm_num [M₀, M₁, Matrix.mul_apply] at h01
  let MP₁ : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), 0; 0, 1]
  let P₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := toCLM MP₁
  have hP₁_proj : IsStarProjection P₁ := by
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem]
      change toCLM MP₁ * toCLM MP₁ = toCLM MP₁
      rw [← map_mul]
      congr 1
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [MP₁, Matrix.mul_apply]
    · change star (toCLM MP₁) = toCLM MP₁
      rw [← map_star]
      congr 1
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [MP₁]
  have hP₁_eq : orderedKernelProj A.effects 1 = P₁ := by
    rw [orderedKernelProj_one]
    refine starProjection_eq_of_isStarProjection hP₁_proj (fun x ↦ ?_) (fun x hx ↦ ?_)
    · rw [LinearMap.mem_ker]
      refine PiLp.ext fun i ↦ ?_
      fin_cases i <;>
        simp [A, eff, A₀, P₁, toCLM, MP₁, M₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · rw [LinearMap.mem_ker] at hx
      have hx0 : x 0 = 0 := by
        have h0 : (2 / 5 : ℂ) * x 0 = 0 := by
          simpa [A, eff, A₀, toCLM, M₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
            congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hx
        exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
      refine PiLp.ext fun i ↦ ?_
      fin_cases i <;> simp [P₁, toCLM, MP₁, hx0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hF₂_bot : orderedKernelSubspace A.effects 2 = ⊥ := by
    ext x
    rw [mem_orderedKernelSubspace_iff, Submodule.mem_bot]
    constructor
    · intro hx
      have h0 : (2 / 5 : ℂ) * x 0 = 0 := by
        simpa [A, eff, A₀, toCLM, M₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
          congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) (hx 0 (by decide))
      have h1 : (1 / 10 : ℂ) * x 0 + (3 / 10 : ℂ) * x 1 = 0 := by
        simpa [A, eff, A₁, toCLM, M₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
          congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) (hx 1 (by decide))
      have hx0 : x 0 = 0 := (mul_eq_zero.mp h0).resolve_left (by norm_num)
      have hx1 : x 1 = 0 := by linear_combination (10 / 3 : ℂ) * h1 - (5 / 6 : ℂ) * h0
      refine PiLp.ext fun i ↦ ?_
      fin_cases i
      · exact hx0
      · exact hx1
    · intro hx j _; rw [hx]; exact map_zero _
  have hB₀ : (collapseMap A).effects (Sum.inl 0) = toCLM M₀ := by
    rw [collapseMap_effects_inl, collapsedEffect_zero]
  have hB₁ : (collapseMap A).effects (Sum.inl 1) =
      toCLM (!![(0 : ℂ), 0; 0, 3 / 10] : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [collapseMap_effects_inl, collapsedEffect_def, hP₁_eq]
    change toCLM MP₁ * toCLM M₁ * toCLM MP₁ = _
    rw [← map_mul, ← map_mul]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [MP₁, M₁, Matrix.mul_apply]
  have hB₂ : (collapseMap A).effects (Sum.inl 2) = 0 := by
    rw [collapseMap_effects_inl, collapsedEffect_def, orderedKernelProj_def,
      starProjection_congr hF₂_bot]
    simp
  have hB_ge3 : ∀ k : ℕ, (collapseMap A).effects (Sum.inl (k + 3)) = 0 := by
    intro k
    rw [collapseMap_effects_inl, collapsedEffect_def]
    have heff : A.effects (k + 3) = 0 := rfl
    rw [heff, mul_zero, zero_mul]
  have hBesc : (collapseMap A).effects (Sum.inr 0) =
      toCLM (!![(3 / 5 : ℂ), 0; 0, 7 / 10] : Matrix (Fin 2) (Fin 2) ℂ) := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hsum := (collapseMap A).hasSum_id x
    have hfin : HasSum (fun idx : ℕ ⊕ Fin 1 ↦ (collapseMap A).effects idx x)
        (∑ idx ∈ ({Sum.inl 0, Sum.inl 1, Sum.inr 0} : Finset (ℕ ⊕ Fin 1)),
          (collapseMap A).effects idx x) :=
      hasSum_sum_of_ne_finset_zero fun idx hidx ↦ by
        rcases idx with (_ | _ | _ | k) | j
        · exact (hidx (by simp)).elim
        · exact (hidx (by simp)).elim
        · rw [hB₂, zero_apply]
        · rw [hB_ge3 k, zero_apply]
        · fin_cases j; exact (hidx (by simp)).elim
    have heq := hfin.unique hsum
    have hs3 : ({Sum.inl 0, Sum.inl 1, Sum.inr 0} : Finset (ℕ ⊕ Fin 1)) =
        insert (Sum.inl 0) {Sum.inl 1, Sum.inr 0} := rfl
    rw [hs3, Finset.sum_insert (by decide), Finset.sum_pair (by decide), hB₀, hB₁] at heq
    have hdiff : (collapseMap A).effects (Sum.inr 0) x =
        (1 - toCLM M₀ - toCLM (!![(0 : ℂ), 0; 0, 3 / 10] : Matrix (Fin 2) (Fin 2) ℂ)) x := by
      have h1 : toCLM M₀ x +
          (toCLM (!![(0 : ℂ), 0; 0, 3 / 10] : Matrix (Fin 2) (Fin 2) ℂ) x +
            (collapseMap A).effects (Sum.inr 0) x) = x := heq
      rw [sub_apply, sub_apply, one_apply_eq_self]
      conv_rhs => lhs; lhs; rw [← h1]
      abel
    rw [hdiff]
    congr 1
    have h1_mat : (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
        toCLM (1 : Matrix (Fin 2) (Fin 2) ℂ) := (map_one toCLM).symm
    rw [h1_mat, ← map_sub, ← map_sub]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [M₀]
  refine ⟨A, hnoncomm, hB₀, hB₁, hB₂, hBesc, ?_, ?_⟩
  · have hprod₀ : M₀ * !![(3 / 5 : ℂ), 0; 0, 7 / 10] = M₀ - M₀ * M₀ := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [M₀, Matrix.mul_apply]
    calc (collapseMap A).effects (Sum.inl 0) * (collapseMap A).effects (Sum.inr 0)
        = toCLM M₀ * toCLM !![(3 / 5 : ℂ), 0; 0, 7 / 10] := by rw [hB₀, hBesc]
      _ = toCLM (M₀ * !![(3 / 5 : ℂ), 0; 0, 7 / 10]) := (map_mul toCLM _ _).symm
      _ = toCLM (M₀ - M₀ * M₀) := congrArg toCLM hprod₀
      _ = (collapseMap A).effects (Sum.inl 0) - (collapseMap A).effects (Sum.inl 0) ^ 2 := by
        rw [hB₀, sq, map_sub, map_mul]
  · have hprod₁ : !![(0 : ℂ), 0; 0, 3 / 10] * !![(3 / 5 : ℂ), 0; 0, 7 / 10] =
        !![(0 : ℂ), 0; 0, 3 / 10] - !![(0 : ℂ), 0; 0, 3 / 10] * !![(0 : ℂ), 0; 0, 3 / 10] := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply]
    calc (collapseMap A).effects (Sum.inl 1) * (collapseMap A).effects (Sum.inr 0)
        = toCLM !![(0 : ℂ), 0; 0, 3 / 10] * toCLM !![(3 / 5 : ℂ), 0; 0, 7 / 10] := by
          rw [hB₁, hBesc]
      _ = toCLM (!![(0 : ℂ), 0; 0, 3 / 10] * !![(3 / 5 : ℂ), 0; 0, 7 / 10]) :=
          (map_mul toCLM _ _).symm
      _ = toCLM (!![(0 : ℂ), 0; 0, 3 / 10] -
            !![(0 : ℂ), 0; 0, 3 / 10] * !![(0 : ℂ), 0; 0, 3 / 10]) := congrArg toCLM hprod₁
      _ = (collapseMap A).effects (Sum.inl 1) - (collapseMap A).effects (Sum.inl 1) ^ 2 := by
        rw [hB₁, sq, map_sub, map_mul]

/-- Remark 3.8 (`rem:3-8`): the collapse map `A ↦ collapseMap A` defines an order-sensitive
sharpening of an ordered POVM: `collapseMap A` is always a commutative `DiscretePOVM (ℕ ⊕ Fin 1)
H` whose surviving coordinates `B_k = P_k A_k P_k` are pairwise orthogonal and whose escape effect
`B_esc = 1 - ∑_k B_k` collects the remaining mass, and permuting the order of noncommuting
effects strictly changes the resulting collapsed POVM. -/
theorem collapseMap_is_order_sensitive_sharpening :
    (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (A : DiscretePOVM ℕ H),
      (∀ k : ℕ, (collapseMap A).effects (Sum.inl k) =
        orderedKernelProj A.effects k * A.effects k * orderedKernelProj A.effects k) ∧
      (∀ α β : ℕ ⊕ Fin 1, Commute ((collapseMap A).effects α) ((collapseMap A).effects β))) ∧
    ∃ (A A' : DiscretePOVM ℕ (EuclideanSpace ℂ (Fin 2))),
      A.effects 0 = A'.effects 1 ∧ A.effects 1 = A'.effects 0 ∧
      (∀ k : ℕ, A.effects (k + 2) = A'.effects (k + 2)) ∧
      (collapseMap A).effects (Sum.inl 1) ≠ (collapseMap A').effects (Sum.inl 0) := by
  refine ⟨fun A ↦ ⟨fun _ ↦ rfl, commute_collapseMap A⟩, ?_⟩
  obtain ⟨A, hnoncomm, -, -, -, -, -, -⟩ := example3_10_c2_noncommuting
  let eff' : ℕ → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    | 0 => A.effects 1
    | 1 => A.effects 0
    | k + 2 => A.effects (k + 2)
  let A' : DiscretePOVM ℕ (EuclideanSpace ℂ (Fin 2)) :=
    { effects := eff'
      nonneg := by
        rintro (_ | _ | k)
        · exact A.nonneg 1
        · exact A.nonneg 0
        · exact A.nonneg (k + 2)
      hasSum_id := fun x ↦ by
        have hswap : Equiv.swap (0 : ℕ) 1 0 = 1 := rfl
        have hswap1 : Equiv.swap (0 : ℕ) 1 1 = 0 := rfl
        have heq : (fun k : ℕ ↦ eff' k x) = fun k : ℕ ↦ A.effects (Equiv.swap 0 1 k) x := by
          ext (_ | _ | k)
          · simp [eff', hswap]
          · simp [eff', hswap1]
          · have hk0 : k + 2 ≠ 0 := by omega
            have hk1 : k + 2 ≠ 1 := by omega
            simp [eff', Equiv.swap_apply_of_ne_of_ne hk0 hk1]
        rw [heq]
        exact (Equiv.hasSum_iff (Equiv.swap (0 : ℕ) 1)).mpr (A.hasSum_id x) }
  refine ⟨A, A', rfl, rfl, fun _ ↦ rfl, ?_⟩
  intro heq
  have hA1 : A.effects 1 = (collapseMap A).effects (Sum.inl 1) := by
    rw [heq, collapseMap_effects_inl, collapsedEffect_zero]
  have hA0 : A.effects 0 = (collapseMap A).effects (Sum.inl 0) := by
    rw [collapseMap_effects_inl, collapsedEffect_zero]
  exact hnoncomm (by rw [hA0, hA1]; exact (commute_collapseMap A (Sum.inl 0) (Sum.inl 1)).eq)

/-- Remark 3.11 (`rem:3-11`): on `H = ℂ`, for `A = (1/2, 1/2, 0, …)`, the iterates satisfy
`A^{(m)}_0 = 1/2` and `A^{(m)}_1 = 2^{-(m+1)} → 0`, giving the collapsed limiting POVM
`B = collapseMap A = (1/2, 0, 0, …, 1/2)`, which is NOT a fixed point of `Ψ` because
`Ψ(B) = residualTransformOmegaFin B` splits the escape mass `1/2` into `(1/4, 1/4)`. -/
theorem example3_11_scalar_half_half :
    ∃ A : DiscretePOVM ℕ ℂ,
      (∀ m : ℕ, (iteratedResidualTransform A m).effects (Sum.inl 0) = (1 / 2 : ℂ) • 1) ∧
      (∀ m : ℕ, (iteratedResidualTransform A m).effects (Sum.inl 1) =
        ((1 / 2 : ℂ) ^ (m + 1)) • 1) ∧
      (collapseMap A).effects (Sum.inl 0) = (1 / 2 : ℂ) • 1 ∧
      (∀ k : ℕ, (collapseMap A).effects (Sum.inl (k + 1)) = 0) ∧
      (collapseMap A).effects (Sum.inr 0) = (1 / 2 : ℂ) • 1 ∧
      (residualTransformOmegaFin (collapseMap A)).effects (Sum.inl 0) = (1 / 2 : ℂ) • 1 ∧
      (∀ k : ℕ, (residualTransformOmegaFin (collapseMap A)).effects (Sum.inl (k + 1)) = 0) ∧
      (residualTransformOmegaFin (collapseMap A)).effects (Sum.inr 0) = (1 / 4 : ℂ) • 1 ∧
      (residualTransformOmegaFin (collapseMap A)).effects (Sum.inr 1) = (1 / 4 : ℂ) • 1 := by
  have hhalf_nonneg : 0 ≤ ((1 / 2 : ℂ) • (1 : ℂ →L[ℂ] ℂ)) := by
    have h1 : ((1 / 2 : ℂ) • (1 : ℂ →L[ℂ] ℂ)) = ((1 / 2 : ℝ) • (1 : ℂ →L[ℂ] ℂ)) := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      simp [Complex.real_smul]
    rw [h1]
    exact smul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) zero_le_one
  let eff : ℕ → (ℂ →L[ℂ] ℂ)
    | 0 => (1 / 2 : ℂ) • 1
    | 1 => (1 / 2 : ℂ) • 1
    | _ + 2 => 0
  let A : DiscretePOVM ℕ ℂ :=
    { effects := eff
      nonneg := by
        rintro (_ | _ | k)
        · exact hhalf_nonneg
        · exact hhalf_nonneg
        · exact le_rfl
      hasSum_id := fun x ↦ by
        have hfin : HasSum (fun n : ℕ ↦ eff n x) (∑ n ∈ ({0, 1} : Finset ℕ), eff n x) :=
          hasSum_sum_of_ne_finset_zero fun n hn ↦ by
            rcases n with _ | _ | k
            · exact (hn (by simp)).elim
            · exact (hn (by simp)).elim
            · rfl
        have hsum2 : ∑ n ∈ ({0, 1} : Finset ℕ), eff n x = x := by
          rw [Finset.sum_pair (by decide)]
          change (1 / 2 : ℂ) * x + (1 / 2 : ℂ) * x = x
          ring
        rwa [hsum2] at hfin }
  have h1_sub : (1 : ℂ →L[ℂ] ℂ) - (1 / 2 : ℂ) • 1 = (1 / 2 : ℂ) • 1 := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [sub_apply, one_apply_eq_self, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have hcoord1 : ∀ m : ℕ, (iteratedResidualTransform A m).effects (Sum.inl 1) =
      ((1 / 2 : ℂ) ^ (m + 1)) • 1 := by
    intro m
    rw [iteratedResidualTransform_one_coord]
    change CFC.sqrt (1 - eff 0) ^ m * eff 1 * CFC.sqrt (1 - eff 0) ^ m = _
    simp only [eff, h1_sub]
    rw [sqrt_pow_mul_self_mul_sqrt_pow hhalf_nonneg m]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ih]
      refine ContinuousLinearMap.ext fun x ↦ ?_
      simp only [mul_apply_eq_comp, FunLike.coe_smul, Pi.smul_apply, one_apply_eq_self,
        smul_eq_mul]
      rw [pow_succ']
      ring
  have hker0 : (A.effects 0).ker = ⊥ := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_bot]
    change (1 / 2 : ℂ) * x = 0 ↔ x = 0
    simp
  have hB_succ : ∀ k : ℕ, (collapseMap A).effects (Sum.inl (k + 1)) = 0 := by
    intro k
    rw [collapseMap_effects_inl, collapsedEffect_def]
    have hF_bot : orderedKernelSubspace A.effects (k + 1) = ⊥ :=
      le_bot_iff.mp
        ((antitone_orderedKernelSubspace A.effects (Nat.succ_le_succ (Nat.zero_le k))).trans
          (by rw [orderedKernelSubspace_one, hker0]))
    rw [orderedKernelProj_def, starProjection_congr hF_bot]
    simp
  have hBesc : (collapseMap A).effects (Sum.inr 0) = (1 / 2 : ℂ) • 1 := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hsum := (collapseMap A).hasSum_id x
    have hfin : HasSum (fun idx : ℕ ⊕ Fin 1 ↦ (collapseMap A).effects idx x)
        (∑ idx ∈ ({Sum.inl 0, Sum.inr 0} : Finset (ℕ ⊕ Fin 1)), (collapseMap A).effects idx x) :=
      hasSum_sum_of_ne_finset_zero fun idx hidx ↦ by
        rcases idx with (_ | k) | j
        · exact (hidx (by simp)).elim
        · rw [hB_succ k, zero_apply]
        · fin_cases j; exact (hidx (by simp)).elim
    have heq := hfin.unique hsum
    rw [Finset.sum_pair (by decide), collapseMap_effects_inl, collapsedEffect_zero] at heq
    change (1 / 2 : ℂ) * x + (collapseMap A).effects (Sum.inr 0) x = x at heq
    change (collapseMap A).effects (Sum.inr 0) x = (1 / 2 : ℂ) * x
    linear_combination heq
  let B_inl : ℕ → (ℂ →L[ℂ] ℂ) := fun k ↦ (collapseMap A).effects (Sum.inl k)
  have hR_B : ∀ n : ℕ, residualSeq B_inl (n + 1) = (1 / 2 : ℂ) • 1 := by
    intro n
    induction n with
    | zero =>
      rw [residualSeq_succ, residualSeq_zero, cfc_sqrt_one, one_mul, mul_one]
      change 1 - (collapseMap A).effects (Sum.inl 0) = (1 / 2 : ℂ) • 1
      rw [collapseMap_effects_inl, collapsedEffect_zero]
      exact h1_sub
    | succ n ih =>
      rw [residualSeq_succ_eq_sub
        (fun k ↦ (collapseMap A).isPositiveContraction (Sum.inl k)) (n + 1),
        ih, extractedSeq_def, ih]
      rw [hB_succ n, mul_zero, zero_mul, sub_zero]
  have hR_omega : residualLimit B_inl
      (fun k ↦ (collapseMap A).isPositiveContraction (Sum.inl k)) = (1 / 2 : ℂ) • 1 := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hlim1 := tendsto_residualSeq_residualLimit
      (fun k ↦ (collapseMap A).isPositiveContraction (Sum.inl k)) x
    have hlim2 : Tendsto (fun n : ℕ ↦ residualSeq B_inl n x) atTop
        (𝓝 (((1 / 2 : ℂ) • (1 : ℂ →L[ℂ] ℂ)) x)) := by
      rw [← tendsto_add_atTop_iff_nat 1]
      have heq : (fun n : ℕ ↦ residualSeq B_inl (n + 1) x) =
          fun _ ↦ ((1 / 2 : ℂ) • (1 : ℂ →L[ℂ] ℂ)) x := by
        ext n; rw [hR_B n]
      rw [heq]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim1 hlim2
  have hsqrt_half : CFC.sqrt ((1 / 2 : ℂ) • (1 : ℂ →L[ℂ] ℂ)) * ((1 / 2 : ℂ) • 1) *
      CFC.sqrt ((1 / 2 : ℂ) • (1 : ℂ →L[ℂ] ℂ)) = (1 / 4 : ℂ) • 1 := by
    rw [conj_sqrt_eq_mul_of_commute hhalf_nonneg (Commute.refl _)]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [mul_apply_eq_comp, FunLike.coe_smul, Pi.smul_apply, one_apply_eq_self, smul_eq_mul]
    ring
  refine ⟨A, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun m ↦ iteratedResidualTransform_zero_coord A m
  · exact hcoord1
  · rw [collapseMap_effects_inl, collapsedEffect_zero]
  · exact hB_succ
  · exact hBesc
  · rw [residualTransformOmegaFin_effects_inl, extractedSeq_def, residualSeq_zero,
      cfc_sqrt_one, one_mul, mul_one, collapseMap_effects_inl, collapsedEffect_zero]
  · intro k
    rw [residualTransformOmegaFin_effects_inl, extractedSeq_def]
    have hBk1 : (collapseMap A).effects (Sum.inl (k + 1)) = 0 := hB_succ k
    rw [hBk1, mul_zero, zero_mul]
  · change (residualTransformOmegaFin (collapseMap A)).effects (Sum.inr (Fin.castSucc 0)) = _
    rw [residualTransformOmegaFin_effects_inr_castSucc, finiteExtracted_def, Fin.val_zero,
      finiteResidual_zero, hR_omega]
    simp only [Nat.zero_lt_one, ↓reduceDIte]
    change CFC.sqrt ((1 / 2 : ℂ) • 1) * (collapseMap A).effects (Sum.inr 0) *
      CFC.sqrt ((1 / 2 : ℂ) • 1) = (1 / 4 : ℂ) • 1
    rw [hBesc]
    exact hsqrt_half
  · change (residualTransformOmegaFin (collapseMap A)).effects (Sum.inr (Fin.last 1)) = _
    rw [residualTransformOmegaFin_effects_inr_last]
    change finiteResidual (residualLimit B_inl _) _ (0 + 1) = _
    rw [hR_omega, finiteResidual_succ_eq_sub ((isPositiveContraction_iff _).mpr ⟨hhalf_nonneg, by
        rw [← h1_sub]; exact sub_le_self 1 hhalf_nonneg⟩)
        (fun k ↦ by
          split_ifs with hk
          · exact (collapseMap A).isPositiveContraction (Sum.inr ⟨k, hk⟩)
          · exact isPositiveContraction_zero) 0,
      finiteResidual_zero, finiteExtracted_def, finiteResidual_zero]
    simp only [Nat.zero_lt_one, ↓reduceDIte]
    change (1 / 2 : ℂ) • 1 - CFC.sqrt ((1 / 2 : ℂ) • 1) * (collapseMap A).effects (Sum.inr 0) *
      CFC.sqrt ((1 / 2 : ℂ) • 1) = (1 / 4 : ℂ) • 1
    rw [hBesc, hsqrt_half]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [sub_apply, FunLike.coe_smul, Pi.smul_apply, one_apply_eq_self, smul_eq_mul]
    ring

end CollapseStructureAndExamples

end Papers.arxiv_2605_17592
