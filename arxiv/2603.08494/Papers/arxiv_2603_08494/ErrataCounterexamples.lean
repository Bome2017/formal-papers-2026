module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changkai Li, "First-Order Geometry,
   Spectral Compression, and Structural Compatibility under Bounded Computation",
   arXiv:2603.08494, https://arxiv.org/abs/2603.08494. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2603_08494.CompatibilityThreshold
public import Papers.arxiv_2603_08494.FirstOrderDirection
public import Papers.arxiv_2603_08494.RuleKernel

/-!
# Theorem 2 Counterexamples and Non-Vacuity Realizations

Formal counterexamples (both eigenbasis-based and canonical `posEigenval` / `ruleKernel`) for the
operator-norm formula in Theorem 2 of Changkai Li, *First-Order Geometry, Spectral Compression, and
Structural Compatibility under Bounded Computation* (`arXiv:2603.08494`, Section 5.3, lines 464–469
and 513–516), together with concrete rank-deficient anisotropic realizations on both
`EuclideanSpace ℝ (Fin 3)` and its Riemannian manifold structure verifying joint satisfiability of
the hypotheses of Sections 2–6 (Theorem 1, Theorem 2, and Principle 3).

## Main declarations

* `Papers.arxiv_2603_08494.stdBasis3`: standard orthonormal basis of `EuclideanSpace ℝ (Fin 3)`.
* `Papers.arxiv_2603_08494.theorem2_opNorm_counterexample`: exhibits an anisotropic positive
  definite operator `H` on `EuclideanSpace ℝ (Fin 3)` with eigenvalues `4 ≥ 2 ≥ 1 > 0` and rank-1
  truncation `k = 1 < 3` satisfying all standing assumptions `(B1)`–`(B4)`, for which
  `‖H† - H_{C,1}†‖ = 1 = λ₃⁻¹ ≠ 1 / 2 = λ₂⁻¹`.
* `Papers.arxiv_2603_08494.theorem2_opNorm_counterexample_canonical`: establishes the same
  counterexample using the canonical spectral decomposition `hOp.posEigenval` and `hOp.ruleKernel 1`
  from `RuleKernel.lean`.
* `Papers.arxiv_2603_08494.nonVacuity_rankDeficient_system`: exhibits a proper 2-dimensional
  reachable subspace `V < ⊤` in `EuclideanSpace ℝ (Fin 3)`, a rank-deficient anisotropic
  computational geometry operator `H` with `ker H = Vᗮ ≠ ⊥` and eigenvalues `4 > 2 > 0`, a
  gradient `g ∉ V` with `H g ≠ 0`, and two admissible rule cones in `V` with nontrivial unit-sphere
  compatibility threshold `γ*_S = 1 > 0`.
* `Papers.arxiv_2603_08494.nonVacuity_manifold_system`: witnesses all manifold-level hypotheses
  and local predicates (`IsMeasurableSubspaceField`, `curve_mem_feasibleTangentCone`,
  `firstOrderOptimalDirection`, `exists_curve_firstOrderOptimalDirection`,
  `firstOrderNullDirection`, `ruleKernelApproximation`, `dominantRuleKernelApproximation`, and
  `manifoldCompatibilityThreshold`) on `EuclideanSpace ℝ (Fin 3)` equipped with its canonical
  Riemannian manifold structure `𝓘(ℝ, EuclideanSpace ℝ (Fin 3))`.

## Source correspondence

* `Papers.arxiv_2603_08494.theorem2_opNorm_counterexample` and
  `Papers.arxiv_2603_08494.theorem2_opNorm_counterexample_canonical` correspond to
  `main.tex` (Section 5.3–5.4, lines 464–469 and 513–516).
* `Papers.arxiv_2603_08494.nonVacuity_rankDeficient_system` and
  `Papers.arxiv_2603_08494.nonVacuity_manifold_system` verify joint satisfiability across
  Sections 2–6 (`main.tex`, lines 126–624).
-/

@[expose] public section

namespace Papers.arxiv_2603_08494

open Bundle
open scoped ENNReal Manifold Topology

section Helpers

private lemma isCompGeometryOp_spectralSum {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {r : ℕ} {u : Fin r → W} (hu : Orthonormal ℝ u)
    {V : Submodule ℝ W} (hspan : Submodule.span ℝ (Set.range u) = V)
    {lam : Fin r → ℝ} (hpos : ∀ i, 0 < lam i) :
    IsCompGeometryOp V (spectralSum Finset.univ u lam).toLinearMap := by
  let H : W →ₗ[ℝ] W := (spectralSum Finset.univ u lam).toLinearMap
  have heig : ∀ i : Fin r, H (u i) = lam i • u i := fun i ↦
    spectralSum_apply_of_mem hu lam (Finset.mem_univ i)
  have hSymm : H.IsSymmetric := fun x y ↦ by
    change inner ℝ (spectralSum Finset.univ u lam x) y =
      inner ℝ x (spectralSum Finset.univ u lam y)
    simp only [spectralSum_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm (u i) x]; ring
  have hInner : ∀ x : W, 0 ≤ inner ℝ x (H x) := fun x ↦ by
    change 0 ≤ inner ℝ x (spectralSum Finset.univ u lam x)
    simp only [spectralSum_apply, inner_sum, inner_smul_right]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [real_inner_comm x (u i), mul_assoc]
    exact mul_nonneg (hpos i).le (mul_self_nonneg _)
  have hRange : LinearMap.range H = V := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      change spectralSum Finset.univ u lam x ∈ V
      rw [spectralSum_apply]
      exact Submodule.sum_mem V fun i _ ↦ V.smul_mem _ (hspan ▸ Submodule.subset_span ⟨i, rfl⟩)
    · rw [← hspan, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨(lam i)⁻¹ • u i, ?_⟩
      rw [map_smul, heig i, smul_smul, inv_mul_cancel₀ (hpos i).ne', one_smul]
  exact IsCompGeometryOp.of_isPositive_range_eq
    ((LinearMap.isPositive_iff H).mpr ⟨hSymm, fun x ↦ real_inner_comm (H x) x ▸ hInner x⟩)
    hRange

private lemma exists_inner_ne_zero_of_span_eq_top {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {r : ℕ} {b : Fin r → W}
    (hspan : Submodule.span ℝ (Set.range b) = ⊤) {v : W} (hv : ‖v‖ = 1) :
    ∃ i : Fin r, inner ℝ (b i) v ≠ 0 := by
  by_contra hall
  push Not at hall
  have horth : v ∈ (Submodule.span ℝ (Set.range b))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    rcases (Submodule.mem_span_range_iff_exists_fun ℝ).mp hy with ⟨c, rfl⟩
    rw [sum_inner]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [inner_smul_left, RCLike.conj_to_real, hall i, mul_zero]
  rw [hspan, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at horth
  simp [horth] at hv

end Helpers

section Counterexample

/-- Standard orthonormal basis vector `i` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def stdBasis3 (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single i 1

/-- Unfolding lemma for `stdBasis3`. -/
theorem stdBasis3_def (i : Fin 3) :
    stdBasis3 i = EuclideanSpace.single i 1 :=
  rfl

/-- `stdBasis3` is orthonormal in `EuclideanSpace ℝ (Fin 3)`. -/
theorem orthonormal_stdBasis3 : Orthonormal ℝ stdBasis3 := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [stdBasis3_def, EuclideanSpace.inner_single_left]

/-- `stdBasis3` spans `⊤` in `EuclideanSpace ℝ (Fin 3)`. -/
theorem span_stdBasis3_eq_top :
    Submodule.span ℝ (Set.range stdBasis3) = ⊤ := by
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [finrank_span_eq_card orthonormal_stdBasis3.linearIndependent, Fintype.card_fin,
    finrank_euclideanSpace_fin]

private lemma inner_stdBasis3 (i j : Fin 3) :
    inner ℝ (stdBasis3 i) (stdBasis3 j) = if i = j then (1 : ℝ) else 0 :=
  orthonormal_iff_ite.mp orthonormal_stdBasis3 i j

/-- **Counterexample to the stated operator-norm bound in Theorem 2**: on
`W = EuclideanSpace ℝ (Fin 3)` with `V = ⊤`, `r = 3`, `k = 1`, and descending eigenvalues
`λ = ![4, 2, 1]`, the operator `H = ∑_{i=0}^2 λ_i u_i ⊗ u_iᵀ` satisfies `(B1)`–`(B4)` with
`range H = ⊤` and `ker H = ⊥`, yet
`‖H† - H_{C,1}†‖ = 1 = λ₂⁻¹ ≠ 1 / 2 = λ₁⁻¹` (in 0-based indexing). -/
theorem theorem2_opNorm_counterexample :
    let u : Fin 3 → EuclideanSpace ℝ (Fin 3) := stdBasis3
    let lam : Fin 3 → ℝ := ![4, 2, 1]
    let H : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (spectralSum Finset.univ u lam).toLinearMap
    IsCompGeometryOp ⊤ H ∧
      Orthonormal ℝ u ∧
      Submodule.span ℝ (Set.range u) = ⊤ ∧
      (∀ i, 0 < lam i) ∧
      Antitone lam ∧
      (∀ i, H (u i) = lam i • u i) ∧
      ‖H.moorePenroseInverse.toContinuousLinearMap - spectralRuleKernel u lam 1‖ = 1 ∧
      (lam ⟨1, by omega⟩)⁻¹ = (1 / 2 : ℝ) ∧
      ‖H.moorePenroseInverse.toContinuousLinearMap - spectralRuleKernel u lam 1‖ ≠
        (lam ⟨1, by omega⟩)⁻¹ := by
  intro u lam H
  have hu : Orthonormal ℝ u := orthonormal_stdBasis3
  have hspan : Submodule.span ℝ (Set.range u) = ⊤ := span_stdBasis3_eq_top
  have hpos : ∀ i : Fin 3, 0 < lam i := fun i ↦ by fin_cases i <;> norm_num [lam]
  have hanti : Antitone lam := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [lam]
  have heig : ∀ i : Fin 3, H (u i) = lam i • u i := fun i ↦
    spectralSum_apply_of_mem hu lam (Finset.mem_univ i)
  have hOp : IsCompGeometryOp ⊤ H := isCompGeometryOp_spectralSum hu hspan hpos
  have hNorm : ‖H.moorePenroseInverse.toContinuousLinearMap - spectralRuleKernel u lam 1‖ = 1 := by
    rw [hOp.opNorm_moorePenroseInverse_sub_spectralRuleKernel hu hspan hpos hanti heig
      (by omega : 1 < 3)]
    norm_num [lam]
  have hClaimed : (lam ⟨1, by omega⟩)⁻¹ = (1 / 2 : ℝ) := by norm_num [lam]
  refine ⟨hOp, hu, hspan, hpos, hanti, heig, hNorm, hClaimed, ?_⟩
  rw [hNorm, hClaimed]
  norm_num

/-- **Canonical-eigenbasis counterexample to the stated operator-norm bound in Theorem 2**: for
`H = ∑_{i=0}^2 λ_i u_i ⊗ u_iᵀ` on `EuclideanSpace ℝ (Fin 3)` with `V = ⊤` and descending eigenvalues
`![4, 2, 1]`, the canonical spectral decomposition from `RuleKernel.lean` satisfies
`hOp.posEigenval ⟨1, hfin⟩ = 2` and `hOp.posEigenval ⟨2, _⟩ = 1`, so
`‖H† - hOp.ruleKernel 1‖ = 1 ≠ 1 / 2 = (hOp.posEigenval ⟨1, hfin⟩)⁻¹`. -/
theorem theorem2_opNorm_counterexample_canonical :
    let H : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (spectralSum Finset.univ stdBasis3 ![4, 2, 1]).toLinearMap
    ∃ hOp : IsCompGeometryOp (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) H,
      ∃ hfin : 1 < Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))),
        ‖H.moorePenroseInverse.toContinuousLinearMap - hOp.ruleKernel 1‖ = 1 ∧
        (hOp.posEigenval ⟨1, hfin⟩)⁻¹ = (1 / 2 : ℝ) ∧
        ‖H.moorePenroseInverse.toContinuousLinearMap - hOp.ruleKernel 1‖ ≠
          (hOp.posEigenval ⟨1, hfin⟩)⁻¹ := by
  intro H
  let lam : Fin 3 → ℝ := ![4, 2, 1]
  have hpos : ∀ i : Fin 3, 0 < lam i := fun i ↦ by fin_cases i <;> norm_num [lam]
  have heig : ∀ i : Fin 3, H (stdBasis3 i) = lam i • stdBasis3 i := fun i ↦
    spectralSum_apply_of_mem orthonormal_stdBasis3 lam (Finset.mem_univ i)
  have hOp : IsCompGeometryOp (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) H :=
    isCompGeometryOp_spectralSum orthonormal_stdBasis3 span_stdBasis3_eq_top hpos
  have hr : Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) = 3 := by
    rw [finrank_top, finrank_euclideanSpace_fin]
  have hfin : 1 < Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) := by omega
  let idx : Fin 3 → Fin (Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)))) :=
    fun k ↦ ⟨k.1, by omega⟩
  let μ : Fin 3 → ℝ := fun k ↦ hOp.posEigenval (idx k)
  have hmul : ∀ k j : Fin 3,
      (μ k - lam j) * inner ℝ (stdBasis3 j) (hOp.posEigenvec (idx k)) = 0 := fun k j ↦ by
    have h1 : inner ℝ (stdBasis3 j) (H (hOp.posEigenvec (idx k))) =
        μ k * inner ℝ (stdBasis3 j) (hOp.posEigenvec (idx k)) := by
      rw [hOp.apply_posEigenvec (idx k), inner_smul_right]
    have h2 : inner ℝ (stdBasis3 j) (H (hOp.posEigenvec (idx k))) =
        lam j * inner ℝ (stdBasis3 j) (hOp.posEigenvec (idx k)) := by
      rw [← hOp.isSymmetric, heig j, inner_smul_left, RCLike.conj_to_real]
    linarith
  have hmem : ∀ k : Fin 3, μ k = 4 ∨ μ k = 2 ∨ μ k = 1 := fun k ↦ by
    obtain ⟨j, hj⟩ := exists_inner_ne_zero_of_span_eq_top span_stdBasis3_eq_top
      (hOp.orthonormal_posEigenvec.1 (idx k))
    have heq : μ k = lam j := sub_eq_zero.mp ((mul_eq_zero.mp (hmul k j)).resolve_right hj)
    fin_cases j <;> simp [lam] at heq ⊢ <;> tauto
  have hsurj : ∀ j : Fin 3, ∃ k : Fin 3, μ k = lam j := fun j ↦ by
    obtain ⟨i, hi⟩ := exists_inner_ne_zero_of_span_eq_top hOp.span_posEigenvec_eq
      (orthonormal_stdBasis3.1 j)
    let k : Fin 3 := ⟨i.1, by omega⟩
    have hik : i = idx k := Fin.ext rfl
    rw [hik, real_inner_comm] at hi
    exact ⟨k, sub_eq_zero.mp ((mul_eq_zero.mp (hmul k j)).resolve_right hi)⟩
  have h01 : μ 1 ≤ μ 0 := hOp.posEigenval_antitone (Fin.mk_le_mk.mpr (by decide))
  have h12 : μ 2 ≤ μ 1 := hOp.posEigenval_antitone (Fin.mk_le_mk.mpr (by decide))
  have hbnd : ∀ k : Fin 3, 1 ≤ μ k ∧ μ k ≤ 4 := fun k ↦ by
    rcases hmem k with h | h | h <;> rw [h] <;> norm_num
  have hμ0 : μ 0 = 4 := by
    obtain ⟨k, hk⟩ := hsurj 0; change μ k = 4 at hk
    fin_cases k <;> dsimp at hk <;> linarith [hbnd 0]
  have hμ2 : μ 2 = 1 := by
    obtain ⟨k, hk⟩ := hsurj 2; change μ k = 1 at hk
    fin_cases k <;> dsimp at hk <;> linarith [hbnd 2]
  have hμ1 : μ 1 = 2 := by
    obtain ⟨k, hk⟩ := hsurj 1; change μ k = 2 at hk
    fin_cases k <;> dsimp at hk <;> linarith
  have hlast : (⟨Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) - 1,
      Nat.sub_lt (Nat.zero_lt_of_lt hfin) one_pos⟩ :
      Fin (Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))))) = idx 2 :=
    Fin.ext (by dsimp [idx]; omega)
  have hNorm : ‖H.moorePenroseInverse.toContinuousLinearMap - hOp.ruleKernel 1‖ = 1 := by
    rw [hOp.opNorm_moorePenroseInverse_sub_ruleKernel hfin, hlast]
    change (μ 2)⁻¹ = 1; rw [hμ2, inv_one]
  have hClaimed : (hOp.posEigenval ⟨1, hfin⟩)⁻¹ = (1 / 2 : ℝ) := by
    change (μ 1)⁻¹ = (1 / 2 : ℝ); rw [hμ1]; norm_num
  exact ⟨hOp, hfin, hNorm, hClaimed, by rw [hNorm, hClaimed]; norm_num⟩

end Counterexample

section NonVacuity

/-- Closed convex sector cone `{x ∈ V | 0 ≤ ⟪e₂, x⟫ ∧ 2 * ⟪e₂, x⟫ ≤ c * ⟪e₁, x⟫}`. -/
noncomputable def linearSectorCone (V : Submodule ℝ (EuclideanSpace ℝ (Fin 3)))
    (e₁ e₂ : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    ProperCone ℝ (EuclideanSpace ℝ (Fin 3)) :=
  properConeOfClosedConvexCone
    { carrier := {x ∈ (V : Set (EuclideanSpace ℝ (Fin 3))) |
        0 ≤ inner ℝ e₂ x ∧ 2 * inner ℝ e₂ x ≤ c * inner ℝ e₁ x}
      add_mem' := by
        rintro x ⟨hxV, hx2, hx12⟩ y ⟨hyV, hy2, hy12⟩
        refine ⟨V.add_mem hxV hyV, ?_, ?_⟩
        · rw [inner_add_right]; linarith
        · rw [inner_add_right, inner_add_right]; linarith
      smul_mem' := by
        rintro r hr x ⟨hxV, hx2, hx12⟩
        refine ⟨V.smul_mem r hxV, ?_, ?_⟩
        · rw [inner_smul_right]; exact mul_nonneg hr.le hx2
        · rw [inner_smul_right, inner_smul_right]; nlinarith }
    (V.isClosed_of_finiteDimensional.inter
      ((isClosed_le (f := fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ))
          (g := fun x ↦ inner ℝ e₂ x) continuous_const (continuous_const.inner continuous_id)).inter
        (isClosed_le (f := fun x : EuclideanSpace ℝ (Fin 3) ↦ 2 * inner ℝ e₂ x)
          (g := fun x ↦ c * inner ℝ e₁ x)
          (continuous_const.mul (continuous_const.inner continuous_id))
          (continuous_const.mul (continuous_const.inner continuous_id)))))
    ⟨0, by simp⟩

/-- First sector cone in `V = span {e₀, e₁}` around `e₀`. -/
noncomputable def coneSector0 (V : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) :
    ProperCone ℝ (EuclideanSpace ℝ (Fin 3)) :=
  linearSectorCone V (stdBasis3 0) (stdBasis3 1) 1

/-- Second sector cone in `V = span {e₀, e₁}` around `e₁`. -/
noncomputable def coneSector1 (V : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) :
    ProperCone ℝ (EuclideanSpace ℝ (Fin 3)) :=
  linearSectorCone V (stdBasis3 1) (stdBasis3 0) 1

/-- Piecewise-linear cone-widening coupling family with threshold `γ*_S = 1`. -/
noncomputable def sectorCoupling (γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  let a := inner ℝ (stdBasis3 0) x
  let b := inner ℝ (stdBasis3 1) x
  if b ≤ a then a • stdBasis3 0 + ((1 + γ) * b) • stdBasis3 1
  else ((1 + γ) * a) • stdBasis3 0 + b • stdBasis3 1

private noncomputable def span01 : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  Submodule.span ℝ {stdBasis3 0, stdBasis3 1}

private lemma span01_ne_bot : span01 ≠ ⊥ := by
  intro hbot
  have h0 : stdBasis3 0 ∈ span01 := Submodule.subset_span (Set.mem_insert _ _)
  rw [hbot, Submodule.mem_bot] at h0
  have := congrArg (inner ℝ (stdBasis3 0)) h0
  simp [stdBasis3_def] at this

private lemma span01_ne_top : span01 ≠ ⊤ := by
  intro htop
  have h2 : stdBasis3 2 ∈ span01 := htop ▸ Submodule.mem_top
  rw [span01, Submodule.mem_span_pair] at h2
  rcases h2 with ⟨c₀, c₁, hc⟩
  have h22 := congrArg (inner ℝ (stdBasis3 2)) hc
  simp only [inner_add_right, inner_smul_right, inner_stdBasis3] at h22
  norm_num at h22

private lemma orthonormal_u2 :
    Orthonormal ℝ (![stdBasis3 0, stdBasis3 1] : Fin 2 → EuclideanSpace ℝ (Fin 3)) := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp <;> rw [inner_stdBasis3] <;> norm_num

private lemma span_u2_eq :
    Submodule.span ℝ
        (Set.range (![stdBasis3 0, stdBasis3 1] : Fin 2 → EuclideanSpace ℝ (Fin 3))) =
      span01 := by
  have hrange :
      Set.range (![stdBasis3 0, stdBasis3 1] : Fin 2 → EuclideanSpace ℝ (Fin 3)) =
        {stdBasis3 0, stdBasis3 1} := by
    ext x; simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [hrange, span01]

private lemma finrank_span01 : Module.finrank ℝ span01 = 2 := by
  rw [← span_u2_eq, finrank_span_eq_card orthonormal_u2.linearIndependent, Fintype.card_fin]

private lemma inner_comb01 (a b : ℝ) :
    inner ℝ (stdBasis3 0) (a • stdBasis3 0 + b • stdBasis3 1) = a ∧
      inner ℝ (stdBasis3 1) (a • stdBasis3 0 + b • stdBasis3 1) = b := by
  simp only [inner_add_right, inner_smul_right, inner_stdBasis3]
  norm_num

private lemma span01_coord {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ span01) :
    x = inner ℝ (stdBasis3 0) x • stdBasis3 0 + inner ℝ (stdBasis3 1) x • stdBasis3 1 := by
  rw [← span_u2_eq, Submodule.mem_span_range_iff_exists_fun ℝ] at hx
  rcases hx with ⟨c, rfl⟩
  rw [Fin.sum_univ_two]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [(inner_comb01 (c 0) (c 1)).1, (inner_comb01 (c 0) (c 1)).2]

private lemma coe_linearSectorCone (V : Submodule ℝ (EuclideanSpace ℝ (Fin 3)))
    (e₀ e₁ : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    (linearSectorCone V e₀ e₁ c : Set (EuclideanSpace ℝ (Fin 3))) =
      {x ∈ (V : Set (EuclideanSpace ℝ (Fin 3))) |
        0 ≤ inner ℝ e₁ x ∧ 2 * inner ℝ e₁ x ≤ c * inner ℝ e₀ x} :=
  rfl

private lemma span01_comb_mem (a b : ℝ) : a • stdBasis3 0 + b • stdBasis3 1 ∈ span01 :=
  span01.add_mem (span01.smul_mem _ (Submodule.subset_span (Set.mem_insert _ _)))
    (span01.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))

private lemma sectorCoupling_image_zero {γ : ℝ} (hγ : 0 ≤ γ) :
    sectorCoupling γ '' (coneSector0 span01 : Set (EuclideanSpace ℝ (Fin 3))) =
      {w ∈ (span01 : Set (EuclideanSpace ℝ (Fin 3))) |
        0 ≤ inner ℝ (stdBasis3 1) w ∧
          2 * inner ℝ (stdBasis3 1) w ≤ (1 + γ) * inner ℝ (stdBasis3 0) w} := by
  ext w
  simp only [Set.mem_image, SetLike.mem_coe, coneSector0, coe_linearSectorCone,
    Set.mem_ofPred_eq, one_mul]
  constructor
  · rintro ⟨x, ⟨_, hx1, hx2⟩, rfl⟩
    have hba : inner ℝ (stdBasis3 1) x ≤ inner ℝ (stdBasis3 0) x := by linarith
    rw [sectorCoupling, ite_eq_left hba, (inner_comb01 _ _).1, (inner_comb01 _ _).2]
    exact ⟨span01_comb_mem _ _, mul_nonneg (by linarith) hx1, by nlinarith⟩
  · rintro ⟨hwV, hw1, hw2⟩
    set a := inner ℝ (stdBasis3 0) w
    set b := inner ℝ (stdBasis3 1) w
    have h1γ : 0 < 1 + γ := by linarith
    let x : EuclideanSpace ℝ (Fin 3) := a • stdBasis3 0 + (b / (1 + γ)) • stdBasis3 1
    have hx0 : inner ℝ (stdBasis3 0) x = a := (inner_comb01 a (b / (1 + γ))).1
    have hx1 : inner ℝ (stdBasis3 1) x = b / (1 + γ) := (inner_comb01 a (b / (1 + γ))).2
    have hx1_nonneg : 0 ≤ inner ℝ (stdBasis3 1) x := hx1 ▸ div_nonneg hw1 h1γ.le
    have hx2 : 2 * inner ℝ (stdBasis3 1) x ≤ inner ℝ (stdBasis3 0) x := by
      rw [hx0, hx1, mul_div_assoc', div_le_iff₀ h1γ]; linarith
    refine ⟨x, ⟨span01_comb_mem _ _, hx1_nonneg, hx2⟩, ?_⟩
    rw [sectorCoupling,
      ite_eq_left (by linarith : inner ℝ (stdBasis3 1) x ≤ inner ℝ (stdBasis3 0) x),
      hx0, hx1, mul_div_cancel₀ _ h1γ.ne']
    exact (span01_coord hwV).symm

private lemma sectorCoupling_image_one {γ : ℝ} (hγ : 0 ≤ γ) :
    sectorCoupling γ '' (coneSector1 span01 : Set (EuclideanSpace ℝ (Fin 3))) =
      {w ∈ (span01 : Set (EuclideanSpace ℝ (Fin 3))) |
        0 ≤ inner ℝ (stdBasis3 0) w ∧
          2 * inner ℝ (stdBasis3 0) w ≤ (1 + γ) * inner ℝ (stdBasis3 1) w} := by
  ext w
  simp only [Set.mem_image, SetLike.mem_coe, coneSector1, coe_linearSectorCone,
    Set.mem_ofPred_eq, one_mul]
  constructor
  · rintro ⟨x, ⟨_, hx0, hx2⟩, rfl⟩
    rcases eq_or_lt_of_le (by linarith : inner ℝ (stdBasis3 0) x ≤ inner ℝ (stdBasis3 1) x) with
      heq | hlt
    · have h0 : inner ℝ (stdBasis3 0) x = 0 := by linarith
      have h1 : inner ℝ (stdBasis3 1) x = 0 := by linarith
      rw [sectorCoupling, ite_eq_left heq.ge, h0, h1, mul_zero, zero_smul, zero_smul, add_zero]
      exact ⟨span01.zero_mem, by simp, by simp⟩
    · rw [sectorCoupling, ite_eq_right (not_le_of_gt hlt), (inner_comb01 _ _).1,
        (inner_comb01 _ _).2]
      exact ⟨span01_comb_mem _ _, mul_nonneg (by linarith) hx0, by nlinarith⟩
  · rintro ⟨hwV, hw0, hw2⟩
    set a := inner ℝ (stdBasis3 0) w
    set b := inner ℝ (stdBasis3 1) w
    have h1γ : 0 < 1 + γ := by linarith
    rcases eq_or_lt_of_le (by nlinarith : 0 ≤ b) with hb0 | _
    · have ha0 : a = 0 := by nlinarith
      refine ⟨0, ⟨span01.zero_mem, by simp, by simp⟩, ?_⟩
      rw [sectorCoupling, inner_zero_right, inner_zero_right, ite_eq_left le_rfl, zero_smul,
        mul_zero, zero_smul, add_zero]
      have hw0' := span01_coord hwV
      rw [show inner ℝ (stdBasis3 0) w = 0 from ha0, show inner ℝ (stdBasis3 1) w = 0 from hb0.symm,
        zero_smul, zero_smul, add_zero] at hw0'
      exact hw0'.symm
    · let x : EuclideanSpace ℝ (Fin 3) := (a / (1 + γ)) • stdBasis3 0 + b • stdBasis3 1
      have hx0 : inner ℝ (stdBasis3 0) x = a / (1 + γ) := (inner_comb01 (a / (1 + γ)) b).1
      have hx1 : inner ℝ (stdBasis3 1) x = b := (inner_comb01 (a / (1 + γ)) b).2
      have hx2 : 2 * inner ℝ (stdBasis3 0) x ≤ inner ℝ (stdBasis3 1) x := by
        rw [hx0, hx1, mul_div_assoc', div_le_iff₀ h1γ]; linarith
      refine ⟨x, ⟨span01_comb_mem _ _, hx0 ▸ div_nonneg hw0 h1γ.le, hx2⟩, ?_⟩
      rw [sectorCoupling,
        ite_eq_right (by linarith : ¬ inner ℝ (stdBasis3 1) x ≤ inner ℝ (stdBasis3 0) x),
        hx0, hx1, mul_div_cancel₀ _ h1γ.ne']
      exact (span01_coord hwV).symm

private lemma isAdmissibleConeFamily_sector :
    IsAdmissibleConeFamily span01 ![coneSector0 span01, coneSector1 span01] := by
  intro i
  fin_cases i <;> intro x hx
  · change x ∈ (coneSector0 span01 : Set _) at hx
    rw [coneSector0, coe_linearSectorCone] at hx; exact hx.1
  · change x ∈ (coneSector1 span01 : Set _) at hx
    rw [coneSector1, coe_linearSectorCone] at hx; exact hx.1

private lemma isCouplingFamily_sector :
    IsCouplingFamily span01 ![coneSector0 span01, coneSector1 span01] sectorCoupling := by
  refine
    { apply_zero := fun x hx ↦ ?_
      image_mono := fun γ₁ γ₂ hγ₁ hle i ↦ ?_
      image_properCone := fun γ hγ i ↦ ?_ }
  · simp only [sectorCoupling, add_zero, one_mul]
    split_ifs <;> exact (span01_coord hx).symm
  · have hγ₂ : 0 ≤ γ₂ := hγ₁.trans hle
    fin_cases i
    · change sectorCoupling γ₁ '' (coneSector0 span01 : Set _) ⊆
        sectorCoupling γ₂ '' (coneSector0 span01 : Set _)
      rw [sectorCoupling_image_zero hγ₁, sectorCoupling_image_zero hγ₂]
      rintro w ⟨hwV, hw1, hw2⟩
      have hw0 : 0 ≤ inner ℝ (stdBasis3 0) w := by nlinarith
      exact ⟨hwV, hw1, by nlinarith⟩
    · change sectorCoupling γ₁ '' (coneSector1 span01 : Set _) ⊆
        sectorCoupling γ₂ '' (coneSector1 span01 : Set _)
      rw [sectorCoupling_image_one hγ₁, sectorCoupling_image_one hγ₂]
      rintro w ⟨hwV, hw0, hw2⟩
      have hw1 : 0 ≤ inner ℝ (stdBasis3 1) w := by nlinarith
      exact ⟨hwV, hw0, by nlinarith⟩
  · fin_cases i
    · refine ⟨linearSectorCone span01 (stdBasis3 0) (stdBasis3 1) (1 + γ),
        fun _ hx ↦ by rw [coe_linearSectorCone] at hx; exact hx.1, ?_⟩
      change (linearSectorCone span01 (stdBasis3 0) (stdBasis3 1) (1 + γ) : Set _) =
        sectorCoupling γ '' (coneSector0 span01 : Set _)
      rw [coe_linearSectorCone, sectorCoupling_image_zero hγ]
    · refine ⟨linearSectorCone span01 (stdBasis3 1) (stdBasis3 0) (1 + γ),
        fun _ hx ↦ by rw [coe_linearSectorCone] at hx; exact hx.1, ?_⟩
      change (linearSectorCone span01 (stdBasis3 1) (stdBasis3 0) (1 + γ) : Set _) =
        sectorCoupling γ '' (coneSector1 span01 : Set _)
      rw [coe_linearSectorCone, sectorCoupling_image_one hγ]

private lemma sphereFeasibleCouplingSet_sector :
    sphereFeasibleCouplingSet ![coneSector0 span01, coneSector1 span01] sectorCoupling =
      Set.Ici (1 : ℝ) := by
  ext γ
  simp only [mem_sphereFeasibleCouplingSet_iff, Set.mem_Ici]
  constructor
  · rintro ⟨hγ, ⟨w, hw_int, hw_sph⟩⟩
    rw [mem_coupledIntersection_iff] at hw_int
    have hw0 := hw_int 0
    have hw1 := hw_int 1
    change w ∈ sectorCoupling γ '' (coneSector0 span01 : Set _) at hw0
    change w ∈ sectorCoupling γ '' (coneSector1 span01 : Set _) at hw1
    rw [sectorCoupling_image_zero hγ] at hw0
    rw [sectorCoupling_image_one hγ] at hw1
    set a := inner ℝ (stdBasis3 0) w
    set b := inner ℝ (stdBasis3 1) w
    have hw_norm : ‖w‖ = 1 := by simpa [Metric.mem_sphere] using hw_sph
    have hab_pos : 0 < a + b := by
      by_contra hle
      have ha0 : a = 0 := by linarith [hw0.2.1, hw1.2.1]
      have hb0 : b = 0 := by linarith [hw0.2.1, hw1.2.1]
      have hw_zero : w = 0 := by simpa [a, b, ha0, hb0] using span01_coord hw0.1
      simp [hw_zero] at hw_norm
    nlinarith [hw0.2.2, hw1.2.2]
  · intro hγ1
    have hγ : 0 ≤ γ := by linarith
    refine ⟨hγ, ?_⟩
    let s := (Real.sqrt 2)⁻¹
    let w0 : EuclideanSpace ℝ (Fin 3) := s • stdBasis3 0 + s • stdBasis3 1
    have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
    have hw0_norm : ‖w0‖ = 1 := by
      have hsq : ‖w0‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_smul_left, inner_smul_left,
          RCLike.conj_to_real, (inner_comb01 s s).1, (inner_comb01 s s).2]
        have hs2 : s * s = 1 / 2 := by
          dsimp [s]; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
        linarith
      nlinarith [norm_nonneg w0]
    refine ⟨w0, ?_, by simpa [Metric.mem_sphere] using hw0_norm⟩
    rw [mem_coupledIntersection_iff]
    intro i
    fin_cases i
    · change w0 ∈ sectorCoupling γ '' (coneSector0 span01 : Set _)
      dsimp only [w0]
      rw [sectorCoupling_image_zero hγ, Set.mem_ofPred_eq,
        (inner_comb01 s s).1, (inner_comb01 s s).2]
      exact ⟨span01_comb_mem s s, hs_pos.le, by nlinarith⟩
    · change w0 ∈ sectorCoupling γ '' (coneSector1 span01 : Set _)
      dsimp only [w0]
      rw [sectorCoupling_image_one hγ, Set.mem_ofPred_eq,
        (inner_comb01 s s).1, (inner_comb01 s s).2]
      exact ⟨span01_comb_mem s s, hs_pos.le, by nlinarith⟩

/-- **Joint intended-domain non-vacuity realization**: exhibits a proper 2-dimensional reachable
subspace `V < ⊤` inside `EuclideanSpace ℝ (Fin 3)`, a genuinely rank-deficient anisotropic
computational geometry operator `H` with `ker H = Vᗮ ≠ ⊥` and positive eigenvalues `4 > 2 > 0`,
a payoff gradient `g ∉ V` with `H g ≠ 0`, and a family of two admissible cones in `V` coupled by
`sectorCoupling` with strictly positive unit-sphere compatibility threshold `γ*_S = 1 > 0`. -/
theorem nonVacuity_rankDeficient_system :
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
      Submodule.span ℝ {stdBasis3 0, stdBasis3 1}
    let uV : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![stdBasis3 0, stdBasis3 1]
    let lamV : Fin 2 → ℝ := ![4, 2]
    let H : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (spectralSum Finset.univ uV lamV).toLinearMap
    let g : EuclideanSpace ℝ (Fin 3) := stdBasis3 0 + stdBasis3 1 + stdBasis3 2
    let K : Fin 2 → ProperCone ℝ (EuclideanSpace ℝ (Fin 3)) := ![coneSector0 V, coneSector1 V]
    V ≠ ⊥ ∧
      V ≠ ⊤ ∧
      IsCompGeometryOp V H ∧
      H g ≠ 0 ∧
      optimalDirectionNormalized H g ∈ admissibleDirections V H ∧
      ‖H.moorePenroseInverse.toContinuousLinearMap - spectralRuleKernel uV lamV 1‖ =
        (1 / 2 : ℝ) ∧
      IsAdmissibleConeFamily V K ∧
      IsCouplingFamily V K sectorCoupling ∧
      sphereCompatibilityThreshold K sectorCoupling = 1 := by
  intro V uV lamV H g K
  have hposV : ∀ i : Fin 2, 0 < lamV i := fun i ↦ by fin_cases i <;> norm_num [lamV]
  have hantiV : Antitone lamV := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [lamV]
  have heigV : ∀ i : Fin 2, H (uV i) = lamV i • uV i := fun i ↦
    spectralSum_apply_of_mem orthonormal_u2 lamV (Finset.mem_univ i)
  have hOp : IsCompGeometryOp V H :=
    isCompGeometryOp_spectralSum orthonormal_u2 span_u2_eq hposV
  have hg_ne : H g ≠ 0 := by
    intro hzero
    have hg_ker : g ∈ Vᗮ := hOp.ker_eq ▸ LinearMap.mem_ker.mpr hzero
    have hinner0 := (Submodule.mem_orthogonal V g).mp hg_ker (stdBasis3 0)
      (Submodule.subset_span (Set.mem_insert _ _))
    simp only [g, inner_add_right, inner_stdBasis3] at hinner0
    norm_num at hinner0
  have hmem_adm := hOp.optimalDirectionNormalized_mem_admissibleDirections hg_ne
  have hNorm2 : ‖H.moorePenroseInverse.toContinuousLinearMap - spectralRuleKernel uV lamV 1‖ =
      (1 / 2 : ℝ) := by
    rw [hOp.opNorm_moorePenroseInverse_sub_spectralRuleKernel orthonormal_u2 span_u2_eq hposV
      hantiV heigV (by omega : 1 < 2)]
    norm_num [lamV]
  have hThresh : sphereCompatibilityThreshold K sectorCoupling = 1 := by
    rw [sphereCompatibilityThreshold_def]
    exact (congrArg sInf sphereFeasibleCouplingSet_sector).trans csInf_Ici
  exact ⟨span01_ne_bot, span01_ne_top, hOp, hg_ne, hmem_adm, hNorm2,
    isAdmissibleConeFamily_sector, isCouplingFamily_sector, hThresh⟩

/-- **Riemannian manifold non-vacuity realization**: witnesses all manifold-level hypotheses and
local predicates (`IsMeasurableSubspaceField`, `curve_mem_feasibleTangentCone`,
`firstOrderOptimalDirection`, `exists_curve_firstOrderOptimalDirection`,
`firstOrderNullDirection`, `ruleKernelApproximation`, `dominantRuleKernelApproximation`, and
`manifoldCompatibilityThreshold`) on `E3 := EuclideanSpace ℝ (Fin 3)` with model
`I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))`. -/
theorem nonVacuity_manifold_system :
    let E3 := EuclideanSpace ℝ (Fin 3)
    let I := 𝓘(ℝ, E3)
    let _ : MeasurableSpace E3 := borel E3
    let VField : Π θ : E3, Submodule ℝ (TangentSpace I θ) :=
      fun _ ↦ Submodule.span ℝ {stdBasis3 0, stdBasis3 1}
    let uV : Fin 2 → E3 := ![stdBasis3 0, stdBasis3 1]
    let lamV : Fin 2 → ℝ := ![4, 2]
    let H : TangentSpace I (stdBasis3 0) →ₗ[ℝ] TangentSpace I (stdBasis3 0) :=
      (spectralSum Finset.univ uV lamV).toLinearMap
    let C : E3 → ℝ := fun x ↦ ‖x‖ ^ 2
    let γ : ℝ → E3 := fun t ↦ (1 - t) • stdBasis3 0
    let J : E3 → ℝ := fun x ↦ inner ℝ (stdBasis3 0 + stdBasis3 1 + stdBasis3 2) x
    let J₀ : E3 → ℝ := fun x ↦ inner ℝ (stdBasis3 2) x
    let K : Fin 2 → ProperCone ℝ (TangentSpace I (stdBasis3 0)) :=
      ![coneSector0 (VField (stdBasis3 0)), coneSector1 (VField (stdBasis3 0))]
    IsMeasurableSubspaceField I VField ∧
      (∀ θ : E3, VField θ ≠ ⊥ ∧ VField θ ≠ ⊤) ∧
      IsCompGeometryOp (VField (stdBasis3 0)) H ∧
      1 < Module.finrank ℝ (VField (stdBasis3 0)) ∧
      (∀ x : E3, 0 ≤ C x) ∧
      C (stdBasis3 0) = 1 ∧
      MDifferentiableAt I 𝓘(ℝ) C (stdBasis3 0) ∧
      γ 0 = stdBasis3 0 ∧
      MDifferentiableWithinAt 𝓘(ℝ) I γ (Set.Ici 0) 0 ∧
      (∀ᶠ t in 𝓝[≥] (0 : ℝ), γ t ∈ feasibleSet C 1) ∧
      mfderivWithin 𝓘(ℝ) I γ (Set.Ici 0) 0 (1 : ℝ) ∈
        feasibleTangentCone I C (stdBasis3 0) ∧
      MDifferentiableAt I 𝓘(ℝ) J (stdBasis3 0) ∧
      H (TauCeti.Manifold.mgradient I J (stdBasis3 0)) ≠ 0 ∧
      optimalDirectionNormalized H (TauCeti.Manifold.mgradient I J (stdBasis3 0)) ∈
        admissibleDirections (VField (stdBasis3 0)) H ∧
      (∃ γJ : ℝ → E3, ∃ hγJ0 : γJ 0 = stdBasis3 0,
        ContMDiffAt 𝓘(ℝ) I 1 γJ 0 ∧
        TauCeti.Manifold.curveVelocity I γJ 0 =
          hγJ0 ▸ optimalDirectionNormalized H (TauCeti.Manifold.mgradient I J (stdBasis3 0))) ∧
      MDifferentiableAt I 𝓘(ℝ) J₀ (stdBasis3 0) ∧
      TauCeti.Manifold.mgradient I J₀ (stdBasis3 0) ≠ 0 ∧
      H (TauCeti.Manifold.mgradient I J₀ (stdBasis3 0)) = 0 ∧
      (∀ v ∈ admissibleDirections (VField (stdBasis3 0)) H,
        inner ℝ (TauCeti.Manifold.mgradient I J₀ (stdBasis3 0)) v = 0) ∧
      IsAdmissibleConeFamily (VField (stdBasis3 0)) K ∧
      IsCouplingFamily (VField (stdBasis3 0)) K sectorCoupling ∧
      (sphereFeasibleCouplingSet K sectorCoupling).Nonempty ∧
      sphereCompatibilityThreshold K sectorCoupling = 1 ∧
      (∀ ⦃γ' : ℝ⦄, 0 ≤ γ' → γ' < 1 →
        coupledIntersection K sectorCoupling γ' ∩
          Metric.sphere (0 : TangentSpace I (stdBasis3 0)) 1 = ∅) := by
  intro E3 I _ VField uV lamV H C γ J J₀ K
  have hMeas : IsMeasurableSubspaceField I VField := by
    intro p
    dsimp only [I]
    have hconst :
        (fun θ : (trivializationAt E3 (TangentSpace 𝓘(ℝ, E3)) p).baseSet ↦
          ((trivializationAt E3 (TangentSpace 𝓘(ℝ, E3)) p).continuousLinearMapAt ℝ θ.1).comp
            ((VField θ.1).starProjection.comp
              ((trivializationAt E3 (TangentSpace 𝓘(ℝ, E3)) p).symmL ℝ θ.1))) =
          fun _ ↦ span01.starProjection := by
      funext θ
      exact ContinuousLinearMap.ext fun x ↦ by
        rw [TangentBundle.continuousLinearMapAt_model_space, TangentBundle.symmL_model_space]
        exact ((VField θ.1).eq_starProjection_of_mem_orthogonal
          (span01.starProjection_apply_mem x) (span01.sub_starProjection_mem_orthogonal x)).symm
    rw [hconst]
    exact measurable_const
  have hV_ne : ∀ θ : E3, VField θ ≠ ⊥ ∧ VField θ ≠ ⊤ := fun _ ↦ ⟨span01_ne_bot, span01_ne_top⟩
  have hposV : ∀ i : Fin 2, 0 < lamV i := fun i ↦ by fin_cases i <;> norm_num [lamV]
  have hOpFlat : IsCompGeometryOp span01 (H : E3 →ₗ[ℝ] E3) :=
    isCompGeometryOp_spectralSum orthonormal_u2 span_u2_eq hposV
  have hOp : IsCompGeometryOp (VField (stdBasis3 0)) H :=
    ⟨hOpFlat.isSymmetric, hOpFlat.inner_nonneg, hOpFlat.range_eq, hOpFlat.ker_eq⟩
  have hfin : 1 < Module.finrank ℝ (VField (stdBasis3 0)) := by
    change 1 < Module.finrank ℝ span01; rw [finrank_span01]; norm_num
  have hC_nonneg : ∀ x : E3, 0 ≤ C x := fun x ↦ sq_nonneg ‖x‖
  have hC1 : C (stdBasis3 0) = 1 := by simp [C, orthonormal_stdBasis3.1 0]
  have hC : MDifferentiableAt I 𝓘(ℝ) C (stdBasis3 0) :=
    (((ContinuousLinearMap.hasFDerivAt (innerSL ℝ)).clm_apply
      (hasFDerivAt_id (stdBasis3 0))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦
        (real_inner_self_eq_norm_sq y).symm)).differentiableAt.mdifferentiableAt
  have hγ0 : γ 0 = stdBasis3 0 := by simp [γ]
  have hγ : MDifferentiableWithinAt 𝓘(ℝ) I γ (Set.Ici 0) 0 :=
    (((differentiableWithinAt_const (1 : ℝ)).sub differentiableWithinAt_id).smul
      (differentiableWithinAt_const (stdBasis3 0))).mdifferentiableWithinAt
  have hfeas : ∀ᶠ t in 𝓝[≥] (0 : ℝ), γ t ∈ feasibleSet C 1 := by
    refine Filter.eventually_of_mem (Ico_mem_nhdsGE zero_lt_one) fun t ht ↦ ?_
    rw [mem_feasibleSet_iff]
    change ‖(1 - t) • stdBasis3 0‖ ^ 2 ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2.le), orthonormal_stdBasis3.1 0,
      mul_one]
    nlinarith [ht.1, ht.2]
  have hCurve := curve_mem_feasibleTangentCone hγ0 hC1 hC hγ hfeas
  have hmgrad : ∀ (w x : E3),
      TauCeti.Manifold.mgradient I (fun y ↦ inner ℝ w y) x =
        (NormedSpace.fromTangentSpace x).symm w := fun w x ↦
    (TauCeti.Manifold.eq_mgradient_iff.mpr fun v ↦ by
      rw [mvfderiv_eq_fderiv, show (fun y ↦ inner ℝ w y) = ⇑(innerSL ℝ w) from rfl,
        (innerSL ℝ w).hasFDerivAt.fderiv]; rfl).symm
  have hJ : MDifferentiableAt I 𝓘(ℝ) J (stdBasis3 0) :=
    (innerSL ℝ (stdBasis3 0 + stdBasis3 1 + stdBasis3 2)).differentiableAt.mdifferentiableAt
  have hg : H (TauCeti.Manifold.mgradient I J (stdBasis3 0)) ≠ 0 := by
    rw [hmgrad]
    intro hzero
    have hg_ker : (stdBasis3 0 + stdBasis3 1 + stdBasis3 2) ∈ span01ᗮ :=
      hOpFlat.ker_eq ▸ LinearMap.mem_ker.mpr hzero
    have hinner0 := (Submodule.mem_orthogonal span01 _).mp hg_ker (stdBasis3 0)
      (Submodule.subset_span (Set.mem_insert _ _))
    simp only [inner_add_right, inner_stdBasis3] at hinner0
    norm_num at hinner0
  have hOpt := firstOrderOptimalDirection hJ hOp hg
  obtain ⟨γJ, hγJ0, hγJ_sm, hγJ_vel, _⟩ := exists_curve_firstOrderOptimalDirection hJ hOp hg
  have hJ₀ : MDifferentiableAt I 𝓘(ℝ) J₀ (stdBasis3 0) :=
    (innerSL ℝ (stdBasis3 2)).differentiableAt.mdifferentiableAt
  have hg₀_ne : TauCeti.Manifold.mgradient I J₀ (stdBasis3 0) ≠ 0 := by
    rw [hmgrad]
    intro hzero
    have h2 := congrArg (NormedSpace.fromTangentSpace (stdBasis3 0)) hzero
    rw [ContinuousLinearEquiv.apply_symm_apply, map_zero] at h2
    have hnorm : ‖stdBasis3 2‖ = 1 := orthonormal_stdBasis3.1 2
    simp [h2] at hnorm
  have hg₀ : H (TauCeti.Manifold.mgradient I J₀ (stdBasis3 0)) = 0 := by
    rw [hmgrad]
    refine (hOpFlat.ker_eq ▸ (Submodule.mem_orthogonal span01 _).mpr fun x hx ↦ ?_ :
      stdBasis3 2 ∈ LinearMap.ker (H : E3 →ₗ[ℝ] E3))
    rw [span01, Submodule.mem_span_pair] at hx
    rcases hx with ⟨c₀, c₁, rfl⟩
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_stdBasis3]
    norm_num
  have hNull := firstOrderNullDirection hJ₀ hOp hg₀
  have _hRK := ruleKernelApproximation J (stdBasis3 0) hOp hfin
  have _hDRK := dominantRuleKernelApproximation J (stdBasis3 0) hOp hfin
  have hK : IsAdmissibleConeFamily (VField (stdBasis3 0)) K := isAdmissibleConeFamily_sector
  have hL : IsCouplingFamily (VField (stdBasis3 0)) K sectorCoupling :=
    ⟨isCouplingFamily_sector.apply_zero, isCouplingFamily_sector.image_mono,
      isCouplingFamily_sector.image_properCone⟩
  have hsphereSet : sphereFeasibleCouplingSet K sectorCoupling = Set.Ici (1 : ℝ) := by
    have hEq : sphereFeasibleCouplingSet K sectorCoupling =
        sphereFeasibleCouplingSet ![coneSector0 span01, coneSector1 span01]
          sectorCoupling := by
      ext γ'
      refine and_congr_right fun _ ↦ (congrArg Set.Nonempty (Set.ext fun w : E3 ↦ ?_)).to_iff
      let wT : TangentSpace I (stdBasis3 0) :=
        (NormedSpace.fromTangentSpace (stdBasis3 0)).symm w
      change (w ∈ coupledIntersection K sectorCoupling γ' ∧
          wT ∈ Metric.sphere (0 : TangentSpace I (stdBasis3 0)) 1) ↔
        (w ∈ coupledIntersection ![coneSector0 span01, coneSector1 span01]
          sectorCoupling γ' ∧ w ∈ Metric.sphere (0 : E3) 1)
      rw [Metric.mem_sphere, dist_zero_right, norm_tangentSpace_vectorSpace,
        ContinuousLinearEquiv.apply_symm_apply, Metric.mem_sphere, dist_zero_right]
      rfl
    exact hEq.trans sphereFeasibleCouplingSet_sector
  have hneS : (sphereFeasibleCouplingSet K sectorCoupling).Nonempty :=
    ⟨1, hsphereSet ▸ Set.mem_Ici.mpr le_rfl⟩
  have hThresh : sphereCompatibilityThreshold K sectorCoupling = 1 := by
    change sInf (sphereFeasibleCouplingSet K sectorCoupling) = 1
    rw [hsphereSet, csInf_Ici]
  let _ : MeasurableSpace (TangentSpace I (stdBasis3 0)) :=
    borel (TangentSpace I (stdBasis3 0))
  have _ : BorelSpace (TangentSpace I (stdBasis3 0)) := ⟨rfl⟩
  have hManifoldP3 :=
    manifoldCompatibilityThreshold (stdBasis3 0) (VField (stdBasis3 0)) hK hL hneS
  have hSubThresh : ∀ ⦃γ' : ℝ⦄, 0 ≤ γ' → γ' < 1 →
      coupledIntersection K sectorCoupling γ' ∩
        Metric.sphere (0 : TangentSpace I (stdBasis3 0)) 1 = ∅ := by
    intro γ' hγ' hlt; rw [← hThresh] at hlt; exact hManifoldP3.2.2.2.1 hγ' hlt
  exact ⟨hMeas, hV_ne, hOp, hfin, hC_nonneg, hC1, hC, hγ0, hγ, hfeas, hCurve,
    hJ, hg, hOpt.1, ⟨γJ, hγJ0, hγJ_sm, hγJ_vel⟩, hJ₀, hg₀_ne, hg₀, hNull.1,
    hK, hL, hneS, hThresh, hSubThresh⟩

end NonVacuity

end Papers.arxiv_2603_08494
