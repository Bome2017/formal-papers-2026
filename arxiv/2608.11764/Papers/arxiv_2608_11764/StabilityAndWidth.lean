module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Francis Dixon, "Schur-Riesz
   Variational Enrichment: A Generalized Refinement Framework for Finite Elements",
   arXiv:2608.11764, https://arxiv.org/abs/2608.11764. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.KolmogorovWidth
public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Moments.CovarianceBilin
public import Papers.arxiv_2608_11764.Defs
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic

import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.Duality
import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.KolmogorovCalculus
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Quotient--Riesz Stability, Projected-Ellipsoid Widths, and Variational Gain (`arXiv:2608.11764`)

This module formalizes the core stability, approximation-width, exact Galerkin gain, operator
covariance, minimum-residual covariance, and discrete inf--sup stability results of Section 2 and
Appendix A of `arXiv:2608.11764` under standard Lean axioms.

## Main definitions
- `Papers.arxiv_2608_11764.levelInnovation`: orthogonal level innovation map
  `R_ℓ = (I - P_{V_ℓ}) S_ℓ` for a nested sequence of subspaces.
- `Papers.arxiv_2608_11764.innovationQuotientOp`: quotient innovation map
  `Q̄ : (E ⧸ ker Q) →L[ℝ] Y` factoring `Q = Q̄ ∘ mkQL`.
- `Papers.arxiv_2608_11764.coerciveInnovationOp`, `Papers.arxiv_2608_11764.coerciveSchurGram`,
  `Papers.arxiv_2608_11764.coerciveSchurResidual`: energy-space innovation, Gram, and residual
  operators associated with a symmetric coercive bilinear form.
- `Papers.arxiv_2608_11764.discreteInfSupConst`: discrete inf--sup constant `β_R(B, W, Y_h)`.

## Main results
- `Papers.arxiv_2608_11764.quotient_riesz_stability`: Quotient--Riesz stability (Theorem 2.1,
  `prop:main-successive-stability`) together with exact duplicate invariance in `ker R_ℓ`.
- `Papers.arxiv_2608_11764.projected_ellipsoid_width_eq_singularValue` and
  `Papers.arxiv_2608_11764.projected_ellipsoid_width_eq_sqrt_eigenvalue`: Projected-ellipsoid
  width identity (Proposition 2.2, `prop:conditional-width`). Note that `Metric.kolmogorovWidth`,
  `ContinuousLinearMap.singularValue`, and `LinearMap.singularValues` are 0-indexed in Lean, so
  `k`-th width `d_k` matches `singularValue k` and `√(eigenvalues ⟨k, hk⟩)`, corresponding to
  `σ_{k+1} = √λ_{k+1}` in 1-based notation.
- `Papers.arxiv_2608_11764.galerkin_gain_identity` and
  `Papers.arxiv_2608_11764.galerkin_gain_coercive_bilin`: Galerkin gain identity, computability
  without `u`, quotient Riesz bounds, and symmetric coercive bilinear-form specialization
  (Theorem 2.3, `thm:main-exact-gain`).
- `Papers.arxiv_2608_11764.expected_schurGain_eq_trace`,
  `Papers.arxiv_2608_11764.expected_schurGain_eq_trace_covarianceOperator`, and
  `Papers.arxiv_2608_11764.expected_schurGain_scalar_normalized`: Covariance form of Galerkin
  gain and its normalized scalar specialization (Proposition A.1, `prop:operator-covariance-gain`).
- `Papers.arxiv_2608_11764.minres_expected_drop_eq_trace` and
  `Papers.arxiv_2608_11764.infsup_trial_error_control`: Minimum-residual covariance form and
  inf--sup trial error control (Theorem A.2, `thm:minres-operator-covariance`).
- `Papers.arxiv_2608_11764.discreteInfSupConst_mono_test`,
  `Papers.arxiv_2608_11764.discreteInfSupConst_ge_of_fortin`, and
  `Papers.arxiv_2608_11764.discreteInfSupConst_sq_eq_min_eigenvalue`: monotonicity, Fortin
  lower bound, and Rayleigh-quotient eigenvalue formula for discrete inf--sup stability
  (`eq:main-discrete-infsup`).
-/

public section

namespace Papers.arxiv_2608_11764

open scoped InnerProductSpace

/-! ### Section 1: Quotient--Riesz Stability (Theorem 2.1, `prop:main-successive-stability`) -/

section QuotientRieszStability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Orthogonal level innovation map `R_ℓ = (I - P_{V_ℓ}) S_ℓ` removing the previous nested
subspace `V_ℓ` (0-indexed: level `ℓ : Fin m` removes `V ℓ` and lands in `V (ℓ + 1)`). -/
noncomputable def levelInnovation {m : ℕ} {E : Fin m → Type*}
    [∀ ℓ, NormedAddCommGroup (E ℓ)] [∀ ℓ, InnerProductSpace ℝ (E ℓ)]
    (V : ℕ → Submodule ℝ H) [∀ k, (V k).HasOrthogonalProjection]
    (S : ∀ ℓ : Fin m, E ℓ →L[ℝ] H) (ℓ : Fin m) : E ℓ →L[ℝ] H :=
  (V ℓ.1)ᗮ.starProjection.comp (S ℓ)

omit [CompleteSpace H] in
theorem levelInnovation_def {m : ℕ} {E : Fin m → Type*}
    [∀ ℓ, NormedAddCommGroup (E ℓ)] [∀ ℓ, InnerProductSpace ℝ (E ℓ)]
    (V : ℕ → Submodule ℝ H) [∀ k, (V k).HasOrthogonalProjection]
    (S : ∀ ℓ : Fin m, E ℓ →L[ℝ] H) (ℓ : Fin m) :
    levelInnovation V S ℓ = (V ℓ.1)ᗮ.starProjection.comp (S ℓ) := by
  rfl

omit [CompleteSpace H] in
@[simp]
theorem levelInnovation_apply {m : ℕ} {E : Fin m → Type*}
    [∀ ℓ, NormedAddCommGroup (E ℓ)] [∀ ℓ, InnerProductSpace ℝ (E ℓ)]
    (V : ℕ → Submodule ℝ H) [∀ k, (V k).HasOrthogonalProjection]
    (S : ∀ ℓ : Fin m, E ℓ →L[ℝ] H) (ℓ : Fin m) (x : E ℓ) :
    levelInnovation V S ℓ x = (V ℓ.1)ᗮ.starProjection (S ℓ x) := by
  rfl

omit [CompleteSpace H] in
/-- Exact duplicate invariance: vectors in `ker R_ℓ` vanish under both `R_ℓ` and the quotient
projection onto `(ker R_ℓ)ᗮ`. -/
theorem levelInnovation_duplicate_invariance {E₀ : Type*}
    [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [CompleteSpace E₀]
    (R : E₀ →L[ℝ] H) (x : E₀) :
    (x ∈ LinearMap.ker R.toLinearMap →
      R x = 0 ∧ (LinearMap.ker R.toLinearMap)ᗮ.starProjection x = 0) ∧
    R ((LinearMap.ker R.toLinearMap)ᗮ.starProjection x) = R x := by
  have _ : CompleteSpace (LinearMap.ker R.toLinearMap) := R.isClosed_ker.completeSpace_coe
  have _ : (LinearMap.ker R.toLinearMap).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  constructor
  · intro hx
    refine ⟨hx, ?_⟩
    simp [Submodule.starProjection_eq_self_iff.mpr hx]
  · have hsplit := (LinearMap.ker R.toLinearMap).starProjection_add_starProjection_orthogonal x
    have hker : R ((LinearMap.ker R.toLinearMap).starProjection x) = 0 :=
      (LinearMap.ker R.toLinearMap).starProjection_apply_mem x
    calc
      R ((LinearMap.ker R.toLinearMap)ᗮ.starProjection x)
          = R ((LinearMap.ker R.toLinearMap).starProjection x) +
              R ((LinearMap.ker R.toLinearMap)ᗮ.starProjection x) := by rw [hker, zero_add]
      _ = R ((LinearMap.ker R.toLinearMap).starProjection x +
              (LinearMap.ker R.toLinearMap)ᗮ.starProjection x) := (map_add R _ _).symm
      _ = R x := by rw [hsplit]

omit [CompleteSpace H] in
private theorem levelInnovation_mem_succ {m : ℕ} {E : Fin m → Type*}
    [∀ ℓ, NormedAddCommGroup (E ℓ)] [∀ ℓ, InnerProductSpace ℝ (E ℓ)]
    (V : ℕ → Submodule ℝ H) [∀ k, (V k).HasOrthogonalProjection] (hV : Monotone V)
    (S : ∀ ℓ : Fin m, E ℓ →L[ℝ] H)
    (hS : ∀ ℓ : Fin m, LinearMap.range (S ℓ).toLinearMap ≤ V (ℓ.1 + 1))
    (ℓ : Fin m) (x : E ℓ) :
    levelInnovation V S ℓ x ∈ V (ℓ.1 + 1) := by
  rw [levelInnovation_apply]
  have hsub : (V ℓ.1)ᗮ.starProjection (S ℓ x) = S ℓ x - (V ℓ.1).starProjection (S ℓ x) :=
    eq_sub_of_add_eq' ((V ℓ.1).starProjection_add_starProjection_orthogonal (S ℓ x))
  rw [hsub]
  exact (V (ℓ.1 + 1)).sub_mem (hS ℓ ⟨x, rfl⟩)
    (hV (Nat.le_succ ℓ.1) ((V ℓ.1).starProjection_apply_mem (S ℓ x)))

omit [CompleteSpace H] in
private theorem inner_levelInnovation_eq_zero_of_ne {m : ℕ} {E : Fin m → Type*}
    [∀ ℓ, NormedAddCommGroup (E ℓ)] [∀ ℓ, InnerProductSpace ℝ (E ℓ)]
    (V : ℕ → Submodule ℝ H) [∀ k, (V k).HasOrthogonalProjection] (hV : Monotone V)
    (S : ∀ ℓ : Fin m, E ℓ →L[ℝ] H)
    (hS : ∀ ℓ : Fin m, LinearMap.range (S ℓ).toLinearMap ≤ V (ℓ.1 + 1))
    {i j : Fin m} (hij : i ≠ j) (x : E i) (y : E j) :
    ⟪levelInnovation V S i x, levelInnovation V S j y⟫_ℝ = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hmem : levelInnovation V S i x ∈ V j.1 :=
      hV (Nat.succ_le_of_lt hlt) (levelInnovation_mem_succ V hV S hS i x)
    exact (Submodule.mem_orthogonal _ _).1 ((V j.1)ᗮ.starProjection_apply_mem (S j y)) _ hmem
  · rw [real_inner_comm]
    have hmem : levelInnovation V S j y ∈ V i.1 :=
      hV (Nat.succ_le_of_lt hgt) (levelInnovation_mem_succ V hV S hS j y)
    exact (Submodule.mem_orthogonal _ _).1 ((V i.1)ᗮ.starProjection_apply_mem (S i x)) _ hmem

omit [CompleteSpace H] in
private theorem norm_sq_sum_pairwise_orth {m : ℕ} (f : Fin m → H)
    (horth : ∀ i j : Fin m, i ≠ j → ⟪f i, f j⟫_ℝ = 0) :
    ‖∑ i : Fin m, f i‖ ^ 2 = ∑ i : Fin m, ‖f i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · exact real_inner_self_eq_norm_sq (f i)
  · intro j _ hji
    exact horth i j hji.symm
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- **Theorem 2.1 (`prop:main-successive-stability`, Quotient--Riesz stability)**:
Given nested subspaces `V_0 ≤ V_1 ≤ ⋯`, bounded level synthesis maps `S_ℓ : E_ℓ →L[ℝ] H` with
`range S_ℓ ≤ V_{ℓ+1}`, orthogonal innovation maps `R_ℓ = (I - P_{V_ℓ}) S_ℓ`, uniform quotient
Riesz bounds `δ I ⪯ D_ℓ ⪯ Δ I` on `(ker R_ℓ)ᗮ`, and a compatible block-elimination factorization
`S^{(m)} = R^{(m)} ∘ L_m` with `‖L_m‖ ≤ M` and `‖L_m⁻¹‖ ≤ K`, every quotient coefficient vector `c`
satisfies `(δ / K^2) ‖c‖^2 ≤ ‖S^{(m)} c‖^2 ≤ Δ M^2 ‖c‖^2`. -/
theorem quotient_riesz_stability {m : ℕ} {E : Fin m → Type*}
    [∀ ℓ, NormedAddCommGroup (E ℓ)] [∀ ℓ, InnerProductSpace ℝ (E ℓ)] [∀ ℓ, CompleteSpace (E ℓ)]
    {C_m : Type*} [NormedAddCommGroup C_m] [NormedSpace ℝ C_m]
    (V : ℕ → Submodule ℝ H) [∀ k, (V k).HasOrthogonalProjection] (hV : Monotone V)
    (S : ∀ ℓ : Fin m, E ℓ →L[ℝ] H)
    (hS : ∀ ℓ : Fin m, LinearMap.range (S ℓ).toLinearMap ≤ V (ℓ.1 + 1))
    (L_m : C_m ≃L[ℝ] PiLp 2 (fun ℓ : Fin m => (LinearMap.ker (levelInnovation V S ℓ).toLinearMap)ᗮ))
    (S_m : C_m →L[ℝ] H)
    (hfact : ∀ c : C_m, S_m c = ∑ ℓ : Fin m, levelInnovation V S ℓ (L_m c ℓ : E ℓ))
    {δ Δ M K : ℝ} (hδ : 0 ≤ δ) (hΔ : 0 ≤ Δ) (hM : 0 ≤ M) (hK : 0 < K)
    (hriesz : ∀ (ℓ : Fin m) (x : E ℓ),
      x ∈ (LinearMap.ker (levelInnovation V S ℓ).toLinearMap)ᗮ →
        δ * ‖x‖ ^ 2 ≤ ⟪x, schurGram (levelInnovation V S ℓ) x⟫_ℝ ∧
        ⟪x, schurGram (levelInnovation V S ℓ) x⟫_ℝ ≤ Δ * ‖x‖ ^ 2)
    (hLM : ∀ c : C_m, ‖L_m c‖ ≤ M * ‖c‖)
    (hLK : ∀ d, ‖L_m.symm d‖ ≤ K * ‖d‖)
    (c : C_m) :
    (δ / K ^ 2) * ‖c‖ ^ 2 ≤ ‖S_m c‖ ^ 2 ∧ ‖S_m c‖ ^ 2 ≤ Δ * M ^ 2 * ‖c‖ ^ 2 := by
  set d := L_m c
  have hnorm_eq : ‖S_m c‖ ^ 2 =
      ∑ ℓ : Fin m, ⟪(d ℓ : E ℓ), schurGram (levelInnovation V S ℓ) (d ℓ : E ℓ)⟫_ℝ := by
    rw [hfact c, norm_sq_sum_pairwise_orth]
    · refine Finset.sum_congr rfl fun ℓ _ => ?_
      exact (inner_schurGram_self (levelInnovation V S ℓ) (d ℓ : E ℓ)).symm
    · intro i j hij
      exact inner_levelInnovation_eq_zero_of_ne V hV S hS hij _ _
  have hd_norm : ∑ ℓ : Fin m, ‖(d ℓ : E ℓ)‖ ^ 2 = ‖d‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    rfl
  constructor
  · have hlow_sum : δ * ‖d‖ ^ 2 ≤ ‖S_m c‖ ^ 2 := by
      rw [hnorm_eq, ← hd_norm, Finset.mul_sum]
      exact Finset.sum_le_sum fun ℓ _ => (hriesz ℓ (d ℓ : E ℓ) (d ℓ).2).1
    have hc_le : ‖c‖ ≤ K * ‖d‖ := by
      have h := hLK d
      simpa [d] using h
    have hc_sq : ‖c‖ ^ 2 / K ^ 2 ≤ ‖d‖ ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hK)]
      have hsq : ‖c‖ ^ 2 ≤ (K * ‖d‖) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg c, mul_nonneg hK.le (norm_nonneg d)]) hc_le
      linarith [mul_pow K ‖d‖ 2]
    calc
      (δ / K ^ 2) * ‖c‖ ^ 2 = δ * (‖c‖ ^ 2 / K ^ 2) := by ring
      _ ≤ δ * ‖d‖ ^ 2 := mul_le_mul_of_nonneg_left hc_sq hδ
      _ ≤ ‖S_m c‖ ^ 2 := hlow_sum
  · have hup_sum : ‖S_m c‖ ^ 2 ≤ Δ * ‖d‖ ^ 2 := by
      rw [hnorm_eq, ← hd_norm, Finset.mul_sum]
      exact Finset.sum_le_sum fun ℓ _ => (hriesz ℓ (d ℓ : E ℓ) (d ℓ).2).2
    have hd_sq : ‖d‖ ^ 2 ≤ M ^ 2 * ‖c‖ ^ 2 := by
      have hsq : ‖d‖ ^ 2 ≤ (M * ‖c‖) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg d, mul_nonneg hM (norm_nonneg c)]) (hLM c)
      linarith [mul_pow M ‖c‖ 2]
    calc
      ‖S_m c‖ ^ 2 ≤ Δ * ‖d‖ ^ 2 := hup_sum
      _ ≤ Δ * (M ^ 2 * ‖c‖ ^ 2) := mul_le_mul_of_nonneg_left hd_sq hΔ
      _ = Δ * M ^ 2 * ‖c‖ ^ 2 := by ring

end QuotientRieszStability

/-! ### Section 2: Projected-Ellipsoid Width Identity (Proposition 2.2, `prop:conditional-width`) -/

section ProjectedEllipsoidWidth

variable {Y E : Type*}
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Quotient innovation operator `Q̄ : (E ⧸ ker Q) →L[ℝ] Y` induced by `Q : E →L[ℝ] Y`. -/
noncomputable def innovationQuotientOp (Q : E →L[ℝ] Y) :
    (E ⧸ LinearMap.ker Q.toLinearMap) →L[ℝ] Y :=
  (LinearMap.ker Q.toLinearMap).liftQL Q le_rfl

omit [CompleteSpace Y] [FiniteDimensional ℝ E] in
theorem innovationQuotientOp_comp_mkQL (Q : E →L[ℝ] Y) :
    innovationQuotientOp Q ∘L (LinearMap.ker Q.toLinearMap).mkQL = Q := by
  ext x
  rfl

omit [CompleteSpace Y] in
private theorem isCompactOperator_of_finiteDimensional_domain (Q : E →L[ℝ] Y) :
    IsCompactOperator Q := by
  have hfg : (LinearMap.range Q.toLinearMap).FG :=
    Module.Finite.iff_fg.mp (LinearMap.finiteDimensional_range Q.toLinearMap)
  exact LinearMap.HasFiniteRange.isCompactOperator hfg

private theorem singularValues_schurGram_eq_eigenvalues (Q : E →L[ℝ] Y) {n : ℕ}
    (hn : Module.finrank ℝ E = n) {k : ℕ} (hk : k < n) :
    (schurGram Q).toLinearMap.singularValues k =
      (isSymmetric_schurGram Q).eigenvalues hn ⟨k, hk⟩ := by
  set D : E →ₗ[ℝ] E := (schurGram Q).toLinearMap
  have hD : D.IsSymmetric := isSymmetric_schurGram Q
  set e := hD.eigenvectorBasis hn
  set μ : Fin n → ℝ := hD.eigenvalues hn
  have hμ_nonneg : ∀ i : Fin n, 0 ≤ μ i := by
    intro i
    have heig := hD.apply_eigenvectorBasis hn i
    have hnorm : ‖e i‖ = 1 := e.orthonormal.1 i
    have h1 : ⟪e i, D (e i)⟫_ℝ = μ i := by
      rw [heig, inner_smul_right, real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one]
      rfl
    have h2 : 0 ≤ ⟪e i, D (e i)⟫_ℝ := by
      change 0 ≤ ⟪e i, schurGram Q (e i)⟫_ℝ
      rw [inner_schurGram_self]
      exact sq_nonneg _
    linarith
  have hμ_sq_anti : Antitone (fun i : Fin n => μ i ^ 2) := by
    intro i j hij
    have hle : μ j ≤ μ i := hD.eigenvalues_antitone hn hij
    exact sq_le_sq' (by linarith [hμ_nonneg i, hμ_nonneg j]) hle
  have hsq_eig : ∀ i : Fin n, (LinearMap.adjoint D ∘ₗ D) (e i) = (μ i ^ 2 : ℝ) • e i := by
    intro i
    rw [hD.adjoint_eq, LinearMap.comp_apply, hD.apply_eigenvectorBasis hn i, map_smul,
      hD.apply_eigenvectorBasis hn i, smul_smul, sq]
    rfl
  have hsq_eq : D.singularValues k ^ 2 = μ ⟨k, hk⟩ ^ 2 := by
    simpa using LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      D e hμ_sq_anti hsq_eig ⟨k, hk⟩
  have hnonneg : 0 ≤ D.singularValues k := D.singularValues_nonneg k
  nlinarith [sq_nonneg (D.singularValues k - μ ⟨k, hk⟩), hμ_nonneg ⟨k, hk⟩]

/-- **Proposition 2.2 (`prop:conditional-width`, Projected-ellipsoid width identity, singular-value
and Gram form)**: For finite-dimensional `E` and bounded `Q : E →L[ℝ] Y`, the 0-indexed Kolmogorov
`k`-width of `K_C = Q(B_E)` (equivalently `Q̄(B_{E / ker Q})`) equals the `k`-th singular value
`σ_{k+1}(Q) = Q.singularValue k` and `√((schurGram Q).singularValue k)`. -/
theorem projected_ellipsoid_width_eq_singularValue (Q : E →L[ℝ] Y) (k : ℕ) :
    Metric.kolmogorovWidth ℝ (Q '' Metric.closedBall (0 : E) 1) k = (Q.singularValue k : ℝ) ∧
    Metric.kolmogorovWidth ℝ
      (innovationQuotientOp Q '' Metric.closedBall (0 : E ⧸ LinearMap.ker Q.toLinearMap) 1) k =
        (Q.singularValue k : ℝ) ∧
    (Q.singularValue k : ℝ) = Real.sqrt ((schurGram Q).singularValue k : ℝ) := by
  have hQ_width :
      Metric.kolmogorovWidth ℝ (Q '' Metric.closedBall (0 : E) 1) k = (Q.singularValue k : ℝ) := by
    rw [Metric.kolmogorovWidth_image_closedBall_eq_kolmogorovNumber,
      ContinuousLinearMap.kolmogorovNumber_eq_singularValue]
  have hQbar_width :
      Metric.kolmogorovWidth ℝ
        (innovationQuotientOp Q '' Metric.closedBall (0 : E ⧸ LinearMap.ker Q.toLinearMap) 1) k =
          (Q.singularValue k : ℝ) := by
    rw [Metric.kolmogorovWidth_image_closedBall_eq_kolmogorovNumber,
      ← ContinuousLinearMap.kolmogorovNumber_comp_mkQL (LinearMap.ker Q.toLinearMap),
      innovationQuotientOp_comp_mkQL, ContinuousLinearMap.kolmogorovNumber_eq_singularValue]
  have hsqrt : (Q.singularValue k : ℝ) = Real.sqrt ((schurGram Q).singularValue k : ℝ) := by
    have hcomp : IsCompactOperator Q := isCompactOperator_of_finiteDimensional_domain Q
    have hsq := ContinuousLinearMap.singularValue_adjoint_comp_self hcomp k
    rw [schurGram_def, hsq, Real.sqrt_sq (NNReal.coe_nonneg _)]
  exact ⟨hQ_width, hQbar_width, hsqrt⟩

/-- **Proposition 2.2 (`prop:conditional-width`, Eigenvalue form)**: For `k < dim E`, the 0-indexed
Kolmogorov `k`-width of `Q(B_E)` equals `√λ_k(D)`, the square root of the `k`-th ordered eigenvalue
of `D = Q* Q` (corresponding to `√λ_{k+1}(D)` in 1-based indexing). -/
theorem projected_ellipsoid_width_eq_sqrt_eigenvalue (Q : E →L[ℝ] Y) {n : ℕ}
    (hn : Module.finrank ℝ E = n) {k : ℕ} (hk : k < n) :
    Metric.kolmogorovWidth ℝ (Q '' Metric.closedBall (0 : E) 1) k =
      Real.sqrt ((isSymmetric_schurGram Q).eigenvalues hn ⟨k, hk⟩) := by
  have ⟨h1, _, h3⟩ := projected_ellipsoid_width_eq_singularValue Q k
  rw [h1, h3, ContinuousLinearMap.singularValue_eq_linearMap_singularValues,
    singularValues_schurGram_eq_eigenvalues Q hn hk]

/-- **Proposition 2.2 (`prop:conditional-width`, Width in `Zᗮ`)**: For `Q = innovationOp Z T C`,
the Kolmogorov `k`-width measured inside the orthogonal complement `Zᗮ` coincides with the ambient
width and equals `σ_{k+1}(Q) = √((schurGram Q).singularValue k)`. -/
theorem projected_ellipsoid_width_in_orthogonal {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (Z : Submodule ℝ Y) [Z.HasOrthogonalProjection] (T : X →L[ℝ] Y) (C : E →L[ℝ] X) (k : ℕ) :
    let Q := innovationOp Z T C
    let Q_orth : E →L[ℝ] Zᗮ := Zᗮ.orthogonalProjectionOnto.comp (T.comp C)
    Metric.kolmogorovWidth ℝ (Q_orth '' Metric.closedBall (0 : E) 1) k =
      (Q.singularValue k : ℝ) ∧
    Metric.kolmogorovWidth ℝ (Q_orth '' Metric.closedBall (0 : E) 1) k =
      Real.sqrt ((schurGram Q).singularValue k : ℝ) := by
  intro Q Q_orth
  have hgram : schurGram Q_orth = schurGram Q := by
    ext x
    apply ext_inner_left ℝ
    intro y
    rw [inner_schurGram, inner_schurGram]
    change ⟪(Zᗮ.orthogonalProjectionOnto (T (C y)) : Y),
      (Zᗮ.orthogonalProjectionOnto (T (C x)) : Y)⟫_ℝ =
        ⟪innovationOp Z T C y, innovationOp Z T C x⟫_ℝ
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_orthogonalProjectionOnto_apply,
      innovationOp_apply, innovationOp_apply]
  have hcomp_orth : IsCompactOperator Q_orth :=
    isCompactOperator_of_finiteDimensional_domain Q_orth
  have hcomp : IsCompactOperator Q := isCompactOperator_of_finiteDimensional_domain Q
  have hsv_eq : (Q_orth.singularValue k : ℝ) = (Q.singularValue k : ℝ) := by
    have h1 := ContinuousLinearMap.singularValue_adjoint_comp_self hcomp_orth k
    have h2 := ContinuousLinearMap.singularValue_adjoint_comp_self hcomp k
    have hsq : (Q_orth.singularValue k : ℝ) ^ 2 = (Q.singularValue k : ℝ) ^ 2 := by
      rw [← h1, ← h2, ← schurGram_def, ← schurGram_def, hgram]
    nlinarith [NNReal.coe_nonneg (Q_orth.singularValue k), NNReal.coe_nonneg (Q.singularValue k)]
  have hw_orth :
      Metric.kolmogorovWidth ℝ (Q_orth '' Metric.closedBall (0 : E) 1) k =
        (Q_orth.singularValue k : ℝ) :=
    (projected_ellipsoid_width_eq_singularValue Q_orth k).1
  have hsqrt := (projected_ellipsoid_width_eq_singularValue Q k).2.2
  exact ⟨by rw [hw_orth, hsv_eq], by rw [hw_orth, hsv_eq, hsqrt]⟩

end ProjectedEllipsoidWidth

/-! ### Section 3: Galerkin Gain Identity (Theorem 2.3, `thm:main-exact-gain`) -/

section GalerkinGain

variable {V E : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Theorem 2.3 (`thm:main-exact-gain`, Hilbert energy-space form)**:
For an orthogonally complemented space `V_m ⊆ V` and finite-dimensional candidate map
`C : E →L[ℝ] V`, setting `Q = (I - P_{V_m}) C` and `u_m = P_{V_m} u`:
1. The squared energy-error drop equals `schurGain Q (u - u_m)`.
2. For any `F : StrongDual ℝ V` representing `u` (`∀ v, ⟪u, v⟫ = F v`), the residual vector
   `b = Q* (u - u_m)` satisfies `⟪b, z⟫ = F (Q z) - ⟪u_m, Q z⟫` (computable without `u`).
3. If `A_C I ⪯ D ⪯ B_C I` on `(ker Q)ᗮ`, then `‖b‖² / B_C ≤ schurGain Q (u - u_m) ≤ ‖b‖² / A_C`. -/
theorem galerkin_gain_identity (V_m : Submodule ℝ V) [V_m.HasOrthogonalProjection]
    (C : E →L[ℝ] V) [(V_m ⊔ LinearMap.range C.toLinearMap).HasOrthogonalProjection]
    (u : V) (F : StrongDual ℝ V) (hF : ∀ v : V, ⟪u, v⟫_ℝ = F v)
    {A_C B_C : ℝ} (hA : 0 < A_C) (hB : 0 < B_C)
    (hriesz : ∀ z ∈ (LinearMap.ker (innovationOp V_m (ContinuousLinearMap.id ℝ V) C).toLinearMap)ᗮ,
      A_C * ‖z‖ ^ 2 ≤ ⟪z, schurGram (innovationOp V_m (ContinuousLinearMap.id ℝ V) C) z⟫_ℝ ∧
      ⟪z, schurGram (innovationOp V_m (ContinuousLinearMap.id ℝ V) C) z⟫_ℝ ≤ B_C * ‖z‖ ^ 2) :
    let Q := innovationOp V_m (ContinuousLinearMap.id ℝ V) C
    let u_m := V_m.starProjection u
    ‖u - u_m‖ ^ 2 - ‖u - (V_m ⊔ LinearMap.range C.toLinearMap).starProjection u‖ ^ 2 =
        schurGain Q (u - u_m) ∧
    (∀ z : E, ⟪schurResidual Q (u - u_m), z⟫_ℝ = F (Q z) - ⟪u_m, Q z⟫_ℝ) ∧
    ‖schurResidual Q (u - u_m)‖ ^ 2 / B_C ≤ schurGain Q (u - u_m) ∧
    schurGain Q (u - u_m) ≤ ‖schurResidual Q (u - u_m)‖ ^ 2 / A_C := by
  intro Q u_m
  have hdrop :
      ‖u - u_m‖ ^ 2 - ‖u - (V_m ⊔ LinearMap.range C.toLinearMap).starProjection u‖ ^ 2 =
        schurGain Q (u - u_m) := by
    have _ :
        (V_m ⊔ LinearMap.range
          ((ContinuousLinearMap.id ℝ V).comp C).toLinearMap).HasOrthogonalProjection :=
      hasOrthogonalProjection_sup_range_comp V_m (ContinuousLinearMap.id ℝ V) C
    simpa [minresResidual_def, u_m, Q] using
      schurGain_eq_residual_drop V_m (ContinuousLinearMap.id ℝ V) C u
  have hcomp : ∀ z : E, ⟪schurResidual Q (u - u_m), z⟫_ℝ = F (Q z) - ⟪u_m, Q z⟫_ℝ := by
    intro z
    rw [schurResidual_def, ContinuousLinearMap.adjoint_inner_left, inner_sub_left, hF (Q z)]
  have hlow := div_le_schurGain_of_upper_bound Q (u - u_m) hB (fun z hz => (hriesz z hz).2)
  have hup := schurGain_le_div_of_lower_bound Q (u - u_m) hA (fun z hz => (hriesz z hz).1)
  exact ⟨hdrop, hcomp, hlow, hup⟩

/-- Innovation operator `Q_a = (I - P_W^a) ∘ C` for a coercive bilinear form `B`. -/
noncomputable def coerciveInnovationOp {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    (W : Submodule ℝ V) [CompleteSpace W] (C : E →L[ℝ] V) : E →L[ℝ] V :=
  (ContinuousLinearMap.id ℝ V - hB.galerkinProjector W).comp C

omit [CompleteSpace V] [FiniteDimensional ℝ E] in
theorem coerciveInnovationOp_def {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    (W : Submodule ℝ V) [CompleteSpace W] (C : E →L[ℝ] V) :
    coerciveInnovationOp hB W C =
      (ContinuousLinearMap.id ℝ V - hB.galerkinProjector W).comp C := by
  rfl

omit [CompleteSpace V] [FiniteDimensional ℝ E] in
@[simp]
theorem coerciveInnovationOp_apply {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    (W : Submodule ℝ V) [CompleteSpace W] (C : E →L[ℝ] V) (z : E) :
    coerciveInnovationOp hB W C z = C z - hB.galerkinProjector W (C z) := by
  rfl

/-- Energy Schur Gram operator `D_a = Q_a* A Q_a : E →L[ℝ] E` satisfying
`⟪x, D_a y⟫ = B (Q_a x) (Q_a y)` for a coercive bilinear form `B`. -/
noncomputable def coerciveSchurGram {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    (W : Submodule ℝ V) [CompleteSpace W] (C : E →L[ℝ] V) : E →L[ℝ] E :=
  (coerciveInnovationOp hB W C).adjoint.comp
    ((hB.continuousLinearEquivOfBilin : V →L[ℝ] V).comp (coerciveInnovationOp hB W C))

theorem coerciveSchurGram_def {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    (W : Submodule ℝ V) [CompleteSpace W] (C : E →L[ℝ] V) :
    coerciveSchurGram hB W C =
      (coerciveInnovationOp hB W C).adjoint.comp
        ((hB.continuousLinearEquivOfBilin : V →L[ℝ] V).comp (coerciveInnovationOp hB W C)) := by
  rfl

/-- Energy Schur residual `b_a = Q_a* A (u - u_m) ∈ E` satisfying
`⟪b_a, z⟫ = B (u - u_m) (Q_a z)`. -/
noncomputable def coerciveSchurResidual {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    (W : Submodule ℝ V) [CompleteSpace W] (C : E →L[ℝ] V) (u : V) : E :=
  (coerciveInnovationOp hB W C).adjoint
    (hB.continuousLinearEquivOfBilin (u - hB.galerkinProjector W u))

theorem coerciveSchurResidual_def {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    (W : Submodule ℝ V) [CompleteSpace W] (C : E →L[ℝ] V) (u : V) :
    coerciveSchurResidual hB W C u =
      (coerciveInnovationOp hB W C).adjoint
        (hB.continuousLinearEquivOfBilin (u - hB.galerkinProjector W u)) := by
  rfl

/-- **Theorem 2.3 (`thm:main-exact-gain`, Symmetric coercive bilinear-form specialization)**:
For a symmetric coercive bilinear form `B` on a Hilbert space `V`, using
`IsCoercive.galerkinProjector` on `W` and `W ⊔ range C`, the drop in squared energy error
`B(u - u_m, u - u_m)` equals the Schur quadratic form `⟪b_a, D_a† b_a⟫`, and `b_a` is computable
from `F`, `u_m`, and `Q_a` alone. -/
theorem galerkin_gain_coercive_bilin {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    (hSymm : ∀ x y : V, B x y = B y x) (W : Submodule ℝ V) [CompleteSpace W]
    (C : E →L[ℝ] V) [CompleteSpace (W ⊔ LinearMap.range C.toLinearMap : Submodule ℝ V)]
    (u : V) (F : StrongDual ℝ V) (hF : ∀ v : V, B u v = F v) :
    let u_m := hB.galerkinProjector W u
    let u_new := hB.galerkinProjector (W ⊔ LinearMap.range C.toLinearMap) u
    let Q_a := coerciveInnovationOp hB W C
    let D_a := coerciveSchurGram hB W C
    let b_a := coerciveSchurResidual hB W C u
    B (u - u_m) (u - u_m) - B (u - u_new) (u - u_new) =
      ⟪b_a, D_a.toLinearMap.moorePenroseInverse b_a⟫_ℝ ∧
    (∀ z : E, ⟪b_a, z⟫_ℝ = F (Q_a z) - B u_m (Q_a z)) := by
  intro u_m u_new Q_a D_a b_a
  have hD_inner : ∀ x y : E, ⟪x, D_a y⟫_ℝ = B (Q_a y) (Q_a x) := by
    intro x y
    change ⟪x, Q_a.adjoint (hB.continuousLinearEquivOfBilin (Q_a y))⟫_ℝ = _
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm,
      hB.continuousLinearEquivOfBilin_apply]
  have hD_symm : D_a.toLinearMap.IsSymmetric := by
    intro x y
    change ⟪D_a x, y⟫_ℝ = ⟪x, D_a y⟫_ℝ
    rw [real_inner_comm, hD_inner, hD_inner, hSymm]
  have hker_eq : LinearMap.ker D_a.toLinearMap = LinearMap.ker Q_a.toLinearMap := by
    have ⟨α, hα, hcoer⟩ := hB
    ext x
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    constructor
    · intro hx
      have h0 : B (Q_a x) (Q_a x) = 0 := by
        rw [← hD_inner x x, hx, inner_zero_right]
      have hle : α * ‖Q_a x‖ ^ 2 ≤ 0 := by linarith [hcoer (Q_a x)]
      have hsq : ‖Q_a x‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖Q_a x‖]
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq)
    · intro hx
      change Q_a.adjoint (hB.continuousLinearEquivOfBilin (Q_a x)) = 0
      rw [hx, map_zero, map_zero]
  have hb_orth : b_a ∈ (LinearMap.ker Q_a.toLinearMap)ᗮ := by
    intro z hz
    rw [LinearMap.mem_ker] at hz
    rw [real_inner_comm]
    change ⟪Q_a.adjoint (hB.continuousLinearEquivOfBilin (u - u_m)), z⟫_ℝ = 0
    rw [ContinuousLinearMap.adjoint_inner_left, show Q_a z = 0 from hz, inner_zero_right]
  have hrange_D : LinearMap.range D_a.toLinearMap = (LinearMap.ker Q_a.toLinearMap)ᗮ := by
    have hle : LinearMap.range D_a.toLinearMap ≤ (LinearMap.ker Q_a.toLinearMap)ᗮ := by
      rintro _ ⟨x, rfl⟩ z hz
      rw [LinearMap.mem_ker] at hz
      change ⟪z, D_a x⟫_ℝ = 0
      rw [hD_inner, show Q_a z = 0 from hz, map_zero]
    apply Submodule.eq_of_le_of_finrank_eq hle
    have h1 := LinearMap.finrank_range_add_finrank_ker D_a.toLinearMap
    have h2 := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker Q_a.toLinearMap)
    rw [hker_eq] at h1
    omega
  set c_star := D_a.toLinearMap.moorePenroseInverse b_a
  have hDc : D_a c_star = b_a := by
    rw [← hrange_D] at hb_orth
    rcases hb_orth with ⟨z, hz⟩
    change D_a.toLinearMap (D_a.toLinearMap.moorePenroseInverse b_a) = b_a
    rw [← hz]
    exact (LinearMap.isMoorePenroseInverse_moorePenroseInverse D_a.toLinearMap).apply_apply_apply z
  have hb_inner : ∀ z : E, ⟪b_a, z⟫_ℝ = B (u - u_m) (Q_a z) := by
    intro z
    change ⟪Q_a.adjoint (hB.continuousLinearEquivOfBilin (u - u_m)), z⟫_ℝ = _
    rw [ContinuousLinearMap.adjoint_inner_left, hB.continuousLinearEquivOfBilin_apply]
  have hu_new_eq : u_new = u_m + Q_a c_star := by
    refine (hB.eq_galerkinProjector (W ⊔ LinearMap.range C.toLinearMap) ?_ ?_).symm
    · have hQ_mem : Q_a c_star ∈ W ⊔ LinearMap.range C.toLinearMap := by
        rw [coerciveInnovationOp_apply]
        exact Submodule.sub_mem _ (Submodule.mem_sup_right ⟨c_star, rfl⟩)
          (Submodule.mem_sup_left (hB.galerkinProjector_mem W (C c_star)))
      exact Submodule.add_mem _ (Submodule.mem_sup_left (hB.galerkinProjector_mem W u)) hQ_mem
    · intro v hv
      rcases Submodule.mem_sup.1 hv with ⟨w, hw, _, ⟨z, rfl⟩, rfl⟩
      have hQw : B (Q_a c_star) w = 0 := by
        rw [coerciveInnovationOp_apply]
        exact hB.apply_sub_galerkinProjector_eq_zero W (C c_star) hw
      have h1 : B (u_m + Q_a c_star) w = B u w := by
        rw [map_add, add_apply, hQw, add_zero]
        exact hB.apply_galerkinProjector_eq W u hw
      have hQC : B (Q_a c_star) (Q_a z) = B (u - u_m) (Q_a z) := by
        rw [← hD_inner z c_star, hDc, real_inner_comm, hb_inner]
      have hC_split : C z = hB.galerkinProjector W (C z) + Q_a z := by
        rw [coerciveInnovationOp_apply]
        abel
      have h2 : B (u_m + Q_a c_star) (C z) = B u (C z) := by
        rw [hC_split, map_add, map_add, map_add, add_apply, add_apply]
        have hP1 := hB.apply_galerkinProjector_eq W u (hB.galerkinProjector_mem W (C z))
        have hP2 : B (Q_a c_star) (hB.galerkinProjector W (C z)) = 0 := by
          rw [coerciveInnovationOp_apply]
          exact hB.apply_sub_galerkinProjector_eq_zero W (C c_star)
            (hB.galerkinProjector_mem W (C z))
        have hsub : B (u - u_m) (Q_a z) = B u (Q_a z) - B u_m (Q_a z) := by
          rw [map_sub, sub_apply]
        linarith
      rw [(B (u_m + Q_a c_star)).map_add, (B u).map_add]
      exact congrArg₂ (· + ·) h1 h2
  have hpyth := hB.apply_sub_self_eq_add_of_symm (W ⊔ LinearMap.range C.toLinearMap) hSymm u
    (Submodule.mem_sup_left (hB.galerkinProjector_mem W u))
  have hdiff : u_new - u_m = Q_a c_star := by rw [hu_new_eq]; abel
  constructor
  · have hgain : B (u_new - u_m) (u_new - u_m) = ⟪b_a, c_star⟫_ℝ := by
      rw [hdiff, ← hD_inner c_star c_star, hDc, real_inner_comm]
    linarith
  · intro z
    rw [hb_inner, map_sub, sub_apply, hF (Q_a z)]

end GalerkinGain

/-! ### Section 4: Covariance Form of Galerkin Gain (Proposition A.1) -/

section CovarianceGain

variable {Ω Y E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Proposition A.1 (`prop:operator-covariance-gain`, General trace form)**:
If a random element `g : Ω → Y` has second-moment/covariance operator `Cov : Y →L[ℝ] Y` satisfying
`∫ ω, ⟪g ω, x⟫ * ⟪g ω, y⟫ ∂μ = ⟪x, Cov y⟫`, then
`∫ ω, schurGain Q (g ω) ∂μ = tr(D† Q* Cov Q)`. -/
theorem expected_schurGain_eq_trace (μ : MeasureTheory.Measure Ω)
    (Q : E →L[ℝ] Y) (g : Ω → Y) (Cov : Y →L[ℝ] Y)
    (hint : ∀ x y : Y, MeasureTheory.Integrable (fun ω => ⟪g ω, x⟫_ℝ * ⟪g ω, y⟫_ℝ) μ)
    (hcov : ∀ x y : Y, ∫ ω, ⟪g ω, x⟫_ℝ * ⟪g ω, y⟫_ℝ ∂μ = ⟪x, Cov y⟫_ℝ) :
    ∫ ω, schurGain Q (g ω) ∂μ =
      LinearMap.trace ℝ E
        ((schurGram Q).toLinearMap.moorePenroseInverse ∘ₗ
          (Q.adjoint ∘L Cov ∘L Q).toLinearMap) := by
  set e := stdOrthonormalBasis ℝ E
  set Dinv := (schurGram Q).toLinearMap.moorePenroseInverse
  have hexpand : ∀ ω : Ω,
      schurGain Q (g ω) =
        ∑ j, ∑ i, (⟪g ω, Q (e i)⟫_ℝ * ⟪g ω, Q (e j)⟫_ℝ) * ⟪e i, Dinv (e j)⟫_ℝ := by
    intro ω
    set b := schurResidual Q (g ω)
    have hcoeff : ∀ i, ⟪e i, b⟫_ℝ = ⟪g ω, Q (e i)⟫_ℝ := by
      intro i
      dsimp [b]
      rw [schurResidual_def, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    rw [schurGain_def]
    change ⟪b, Dinv b⟫_ℝ = _
    conv_lhs => rw [← e.sum_repr' b]
    rw [map_sum, sum_inner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hcoeff i, hcoeff j]
    ring
  simp_rw [hexpand]
  rw [MeasureTheory.integral_finsetSum _ (fun j _ =>
    MeasureTheory.integrable_finsetSum _ (fun i _ => (hint (Q (e i)) (Q (e j))).mul_const _))]
  rw [LinearMap.trace_eq_sum_inner _ e]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MeasureTheory.integral_finsetSum _ (fun i _ => (hint (Q (e i)) (Q (e j))).mul_const _)]
  have hinner :
      ∑ i, (∫ ω, (⟪g ω, Q (e i)⟫_ℝ * ⟪g ω, Q (e j)⟫_ℝ) * ⟪e i, Dinv (e j)⟫_ℝ ∂μ) =
        ∑ i, ⟪(Q.adjoint ∘L Cov ∘L Q) (e j), e i⟫_ℝ * ⟪e i, Dinv (e j)⟫_ℝ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MeasureTheory.integral_mul_const, hcov (Q (e i)) (Q (e j))]
    congr 1
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
  rw [hinner, e.sum_inner_mul_inner, LinearMap.comp_apply]
  change ⟪(Q.adjoint ∘L Cov ∘L Q) (e j), Dinv (e j)⟫_ℝ =
    ⟪e j, Dinv ((Q.adjoint ∘L Cov ∘L Q) (e j))⟫_ℝ
  rw [real_inner_comm, isSymmetric_moorePenroseInverse_schurGram Q]

/-- **Proposition A.1 (`prop:operator-covariance-gain`, `ProbabilityTheory.covarianceOperator`
form)**: For an `L²` random element `g : Ω → Y`, the expected Schur gain equals the trace formula
with `Cov = ProbabilityTheory.covarianceOperator (μ.map g)` (which agrees with the centered
covariance bilinear form when `∫ ω, g ω ∂μ = 0`). -/
theorem expected_schurGain_eq_trace_covarianceOperator
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (μ : MeasureTheory.Measure Ω) (Q : E →L[ℝ] Y) (g : Ω → Y)
    (hg_meas : AEMeasurable g μ) (hg_L2 : MeasureTheory.MemLp g 2 μ) :
    ∫ ω, schurGain Q (g ω) ∂μ =
      LinearMap.trace ℝ E
        ((schurGram Q).toLinearMap.moorePenroseInverse ∘ₗ
          (Q.adjoint ∘L ProbabilityTheory.covarianceOperator (μ.map g) ∘L Q).toLinearMap) := by
  have hmem_map : MeasureTheory.MemLp id 2 (μ.map g) :=
    (MeasureTheory.memLp_map_measure_iff aestronglyMeasurable_id hg_meas).2 hg_L2
  have hint : ∀ x y : Y, MeasureTheory.Integrable (fun ω => ⟪g ω, x⟫_ℝ * ⟪g ω, y⟫_ℝ) μ := by
    intro x y
    have h1 : MeasureTheory.MemLp (fun ω => ⟪g ω, x⟫_ℝ) 2 μ :=
      ((innerSL ℝ).flip x).comp_memLp' hg_L2
    have h2 : MeasureTheory.MemLp (fun ω => ⟪g ω, y⟫_ℝ) 2 μ :=
      ((innerSL ℝ).flip y).comp_memLp' hg_L2
    exact h1.integrable_mul h2
  have hcov : ∀ x y : Y,
      ∫ ω, ⟪g ω, x⟫_ℝ * ⟪g ω, y⟫_ℝ ∂μ =
        ⟪x, ProbabilityTheory.covarianceOperator (μ.map g) y⟫_ℝ := by
    intro x y
    have hpos := ProbabilityTheory.isPositive_covarianceOperator (μ := μ.map g)
    have hsymm := hpos.isSymmetric
    have h1 : ⟪x, ProbabilityTheory.covarianceOperator (μ.map g) y⟫_ℝ =
        ⟪ProbabilityTheory.covarianceOperator (μ.map g) x, y⟫_ℝ := by
      exact (hsymm x y).symm
    rw [h1, ProbabilityTheory.covarianceOperator_inner hmem_map x y]
    have hcont : Continuous (fun z : Y => ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ) :=
      (continuous_const.inner continuous_id).mul (continuous_const.inner continuous_id)
    rw [MeasureTheory.integral_map hg_meas hcont.aestronglyMeasurable]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [real_inner_comm x (g ω), real_inner_comm y (g ω)]
  exact expected_schurGain_eq_trace μ Q g (ProbabilityTheory.covarianceOperator (μ.map g))
    hint hcov

/-- **Proposition A.1 (`prop:operator-covariance-gain`, Normalized scalar specialization)**:
For `E = ℝ` and `Q t = t • q` with `‖q‖ = 1`, `∫ ω, schurGain Q (g ω) ∂μ = ⟪q, Cov q⟫_ℝ`. -/
theorem expected_schurGain_scalar_normalized (μ : MeasureTheory.Measure Ω)
    (q : Y) (hq : ‖q‖ = 1) (g : Ω → Y) (Cov : Y →L[ℝ] Y)
    (hint : ∀ x y : Y, MeasureTheory.Integrable (fun ω => ⟪g ω, x⟫_ℝ * ⟪g ω, y⟫_ℝ) μ)
    (hcov : ∀ x y : Y, ∫ ω, ⟪g ω, x⟫_ℝ * ⟪g ω, y⟫_ℝ ∂μ = ⟪x, Cov y⟫_ℝ) :
    let Q : ℝ →L[ℝ] Y := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) q
    ∫ ω, schurGain Q (g ω) ∂μ = ⟪q, Cov q⟫_ℝ := by
  intro Q
  have hQ_apply : ∀ t : ℝ, Q t = t • q := fun t => by simp [Q]
  have hQadj : ∀ y : Y, Q.adjoint y = ⟪q, y⟫_ℝ := by
    intro y
    have h := ContinuousLinearMap.adjoint_inner_right Q (1 : ℝ) y
    simp only [hQ_apply, one_smul, real_inner_eq_re_inner, RCLike.re_to_real] at h
    simpa [RCLike.inner_apply, real_inner_comm] using h
  have hD_id : schurGram Q = ContinuousLinearMap.id ℝ ℝ := by
    ext
    rw [schurGram_apply, hQ_apply, hQadj, inner_smul_right, real_inner_self_eq_norm_sq, hq]
    simp
  have hDinv_id : (schurGram Q).toLinearMap.moorePenroseInverse = LinearMap.id := by
    rw [hD_id]
    have hmp := LinearMap.isMoorePenroseInverse_moorePenroseInverse (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
    ext
    have h1 := hmp.apply_apply_apply (1 : ℝ)
    simpa using h1
  rw [expected_schurGain_eq_trace μ Q g Cov hint hcov, hDinv_id, LinearMap.id_comp]
  have htr : LinearMap.trace ℝ ℝ (Q.adjoint ∘L Cov ∘L Q).toLinearMap =
      (Q.adjoint ∘L Cov ∘L Q) 1 := by
    rw [LinearMap.trace_eq_sum_inner _ (OrthonormalBasis.singleton (Fin 1) ℝ)]
    simp [OrthonormalBasis.singleton]
  rw [htr, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hQ_apply 1, one_smul,
    hQadj]

end CovarianceGain

/-! ### Section 5: Minimum-Residual Covariance Form (Theorem A.2) -/

section MinresCovariance

variable {Ω X Y E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem schurResidual_innovationOp_minresResidual
    (Z : Submodule ℝ Y) [Z.HasOrthogonalProjection] (T : X →L[ℝ] Y) (C : E →L[ℝ] X) (g : Y) :
    schurResidual (innovationOp Z T C) (minresResidual Z g) =
      schurResidual (innovationOp Z T C) g := by
  apply ext_inner_right ℝ
  intro e
  rw [schurResidual_def, schurResidual_def, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left, minresResidual_def, inner_sub_left]
  have horth : ⟪Z.starProjection g, innovationOp Z T C e⟫_ℝ = 0 := by
    rw [innovationOp_apply]
    exact (Submodule.mem_orthogonal _ _).1 (Zᗮ.starProjection_apply_mem (T (C e))) _
      (Z.starProjection_apply_mem g)
  rw [horth, sub_zero]

/-- **Theorem A.2 (`thm:minres-operator-covariance`, Minimum-residual covariance form)**:
For `Q = innovationOp Z_m T C`, the expected decrease in squared minimum-residual error caused by
adjoining `T ∘ C` equals `tr(D† Q* Cov Q)`. -/
theorem minres_expected_drop_eq_trace (μ : MeasureTheory.Measure Ω)
    (Z_m : Submodule ℝ Y) [Z_m.HasOrthogonalProjection] (T : X →L[ℝ] Y) (C : E →L[ℝ] X)
    [(Z_m ⊔ LinearMap.range (T.comp C).toLinearMap).HasOrthogonalProjection]
    (g : Ω → Y) (Cov : Y →L[ℝ] Y)
    (hint : ∀ x y : Y, MeasureTheory.Integrable (fun ω => ⟪g ω, x⟫_ℝ * ⟪g ω, y⟫_ℝ) μ)
    (hcov : ∀ x y : Y, ∫ ω, ⟪g ω, x⟫_ℝ * ⟪g ω, y⟫_ℝ ∂μ = ⟪x, Cov y⟫_ℝ) :
    let Q := innovationOp Z_m T C
    ∫ ω, (‖minresResidual Z_m (g ω)‖ ^ 2 -
        ‖minresResidual (Z_m ⊔ LinearMap.range (T.comp C).toLinearMap) (g ω)‖ ^ 2) ∂μ =
      LinearMap.trace ℝ E
        ((schurGram Q).toLinearMap.moorePenroseInverse ∘ₗ
          (Q.adjoint ∘L Cov ∘L Q).toLinearMap) := by
  intro Q
  have hpt : ∀ ω : Ω,
      ‖minresResidual Z_m (g ω)‖ ^ 2 -
          ‖minresResidual (Z_m ⊔ LinearMap.range (T.comp C).toLinearMap) (g ω)‖ ^ 2 =
        schurGain Q (g ω) := by
    intro ω
    rw [schurGain_eq_residual_drop Z_m T C (g ω), schurGain_def, schurGain_def,
      schurResidual_innovationOp_minresResidual]
  simp_rw [hpt]
  exact expected_schurGain_eq_trace μ Q g Cov hint hcov

/-- **Theorem A.2 (`thm:minres-operator-covariance`, Inf--sup trial error control)**:
If `B : X →L[ℝ] Z` has inf--sup lower bound `∀ w, β * ‖w‖ ≤ ‖B w‖` with `0 < β`, then the
residual norm controls the trial error `β * ‖u - u_m‖ ≤ ‖B (u - u_m)‖` and
`‖u - u_m‖ ≤ ‖B (u - u_m)‖ / β`. -/
theorem infsup_trial_error_control {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (B : X →L[ℝ] Z) {β : ℝ} (hβ : 0 < β) (hinfsup : ∀ w : X, β * ‖w‖ ≤ ‖B w‖) (u u_m : X) :
    β * ‖u - u_m‖ ≤ ‖B (u - u_m)‖ ∧ ‖u - u_m‖ ≤ ‖B (u - u_m)‖ / β :=
  ⟨hinfsup (u - u_m), (le_div_iff₀' hβ).2 (hinfsup (u - u_m))⟩

end MinresCovariance

/-! ### Section 6: Discrete Inf--Sup Stability (`eq:main-discrete-infsup`) -/

section DiscreteInfSup

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Discrete inf--sup constant `β_R(B, W, Y_h)` on a trial subspace `W ⊆ X` and test subspace
`Y_h ⊆ Y` for a continuous variational operator `B : X →L[ℝ] StrongDual ℝ Y`. -/
noncomputable def discreteInfSupConst (B : X →L[ℝ] StrongDual ℝ Y)
    (W : Submodule ℝ X) (Y_h : Submodule ℝ Y) : ℝ :=
  sSup { β : ℝ | 0 ≤ β ∧ ∀ w ∈ W, β * ‖w‖ ≤ ‖(B w).comp Y_h.subtypeL‖ }

theorem discreteInfSupConst_def (B : X →L[ℝ] StrongDual ℝ Y)
    (W : Submodule ℝ X) (Y_h : Submodule ℝ Y) :
    discreteInfSupConst B W Y_h =
      sSup { β : ℝ | 0 ≤ β ∧ ∀ w ∈ W, β * ‖w‖ ≤ ‖(B w).comp Y_h.subtypeL‖ } := by
  rfl

private theorem bddAbove_discreteInfSupSet (B : X →L[ℝ] StrongDual ℝ Y)
    {W : Submodule ℝ X} (hW : ∃ w ∈ W, w ≠ 0) (Y_h : Submodule ℝ Y) :
    BddAbove { β : ℝ | 0 ≤ β ∧ ∀ w ∈ W, β * ‖w‖ ≤ ‖(B w).comp Y_h.subtypeL‖ } := by
  rcases hW with ⟨w₀, hw₀, hne⟩
  refine ⟨‖B‖, ?_⟩
  rintro β ⟨_, hβ⟩
  have hwpos : 0 < ‖w₀‖ := norm_pos_iff.2 hne
  have h1 : β * ‖w₀‖ ≤ ‖(B w₀).comp Y_h.subtypeL‖ := hβ w₀ hw₀
  have h2 : ‖(B w₀).comp Y_h.subtypeL‖ ≤ ‖B w₀‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
    exact (B w₀).le_opNorm y.1
  have h3 : ‖B w₀‖ ≤ ‖B‖ * ‖w₀‖ := B.le_opNorm w₀
  nlinarith

theorem discreteInfSupConst_nonneg (B : X →L[ℝ] StrongDual ℝ Y)
    (W : Submodule ℝ X) (Y_h : Submodule ℝ Y) :
    0 ≤ discreteInfSupConst B W Y_h := by
  rw [discreteInfSupConst_def]
  exact Real.sSup_nonneg (fun _ h => h.1)

theorem le_discreteInfSupConst_iff (B : X →L[ℝ] StrongDual ℝ Y)
    {W : Submodule ℝ X} (hW : ∃ w ∈ W, w ≠ 0) (Y_h : Submodule ℝ Y)
    {β : ℝ} (hβ : 0 ≤ β) :
    β ≤ discreteInfSupConst B W Y_h ↔ ∀ w ∈ W, β * ‖w‖ ≤ ‖(B w).comp Y_h.subtypeL‖ := by
  rw [discreteInfSupConst_def]
  have hne : ({ r : ℝ | 0 ≤ r ∧ ∀ w ∈ W, r * ‖w‖ ≤ ‖(B w).comp Y_h.subtypeL‖ }).Nonempty :=
    ⟨0, le_rfl, fun w _ => by simp⟩
  have hbdd := bddAbove_discreteInfSupSet B hW Y_h
  constructor
  · intro hle w hw
    by_cases hw0 : w = 0
    · simp [hw0]
    · have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
      have hsup : sSup { r : ℝ | 0 ≤ r ∧ ∀ v ∈ W, r * ‖v‖ ≤ ‖(B v).comp Y_h.subtypeL‖ } ≤
          ‖(B w).comp Y_h.subtypeL‖ / ‖w‖ := by
        refine csSup_le hne ?_
        rintro r ⟨_, hr⟩
        exact (le_div_iff₀ hwpos).2 (hr w hw)
      have := hle.trans hsup
      exact (le_div_iff₀ hwpos).1 this
  · intro h
    exact le_csSup hbdd ⟨hβ, h⟩

/-- Monotonicity of the discrete inf--sup constant (`eq:main-discrete-infsup`): enlarging the test
space `Y_h ≤ Y_h'` cannot decrease `β_R(B, W, ·)`. -/
theorem discreteInfSupConst_mono_test (B : X →L[ℝ] StrongDual ℝ Y)
    (W : Submodule ℝ X) {Y_h Y_h' : Submodule ℝ Y} (hY : Y_h ≤ Y_h') :
    discreteInfSupConst B W Y_h ≤ discreteInfSupConst B W Y_h' := by
  by_cases hW : ∃ w ∈ W, w ≠ 0
  · refine (le_discreteInfSupConst_iff B hW Y_h' (discreteInfSupConst_nonneg B W Y_h)).2 ?_
    intro w hw
    have h1 := (le_discreteInfSupConst_iff B hW Y_h (discreteInfSupConst_nonneg B W Y_h)).1
      le_rfl w hw
    have h2 : ‖(B w).comp Y_h.subtypeL‖ ≤ ‖(B w).comp Y_h'.subtypeL‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
      have := ((B w).comp Y_h'.subtypeL).le_opNorm ⟨y.1, hY y.2⟩
      simpa using this
    exact h1.trans h2
  · have hWbot : ∀ w ∈ W, w = 0 := by
      intro w hw
      by_contra hne
      exact hW ⟨w, hw, hne⟩
    have hunbdd : ∀ Z : Submodule ℝ Y,
        ¬ BddAbove { β : ℝ | 0 ≤ β ∧ ∀ w ∈ W, β * ‖w‖ ≤ ‖(B w).comp Z.subtypeL‖ } := by
      intro Z ⟨M, hM⟩
      have hmem : max M 0 + 1 ∈
          { β : ℝ | 0 ≤ β ∧ ∀ w ∈ W, β * ‖w‖ ≤ ‖(B w).comp Z.subtypeL‖ } := by
        refine ⟨by linarith [le_max_right M 0], fun w hw => ?_⟩
        rw [hWbot w hw]
        simp
      have := hM hmem
      linarith [le_max_left M 0]
    rw [discreteInfSupConst_def, discreteInfSupConst_def,
      Real.sSup_of_not_bddAbove (hunbdd Y_h), Real.sSup_of_not_bddAbove (hunbdd Y_h')]

/-- Fortin's lemma (`eq:main-discrete-infsup`): if `B` has continuous inf--sup constant `β_B` on
`W` and `PiOp : Y →L[ℝ] Y_h` is a Fortin operator (`B w (PiOp y) = B w y` for all `w ∈ W`,
`y ∈ Y`) with `‖PiOp‖ ≤ C_F` (`0 < C_F`), then `β_R(B, W, Y_h) ≥ β_B / C_F`. -/
theorem discreteInfSupConst_ge_of_fortin (B : X →L[ℝ] StrongDual ℝ Y)
    {W : Submodule ℝ X} (hW : ∃ w ∈ W, w ≠ 0) (Y_h : Submodule ℝ Y)
    {β_B C_F : ℝ} (hβ : 0 ≤ β_B) (hCF : 0 < C_F)
    (hinfsup : ∀ w ∈ W, β_B * ‖w‖ ≤ ‖B w‖)
    (PiOp : Y →L[ℝ] Y_h) (hfortin : ∀ w ∈ W, ∀ y : Y, B w (PiOp y : Y) = B w y)
    (hPi : ‖PiOp‖ ≤ C_F) :
    β_B / C_F ≤ discreteInfSupConst B W Y_h := by
  refine (le_discreteInfSupConst_iff B hW Y_h (div_nonneg hβ hCF.le)).2 fun w hw => ?_
  have hBw : ‖B w‖ ≤ ‖(B w).comp Y_h.subtypeL‖ * C_F := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) hCF.le) fun y => ?_
    calc
      ‖B w y‖ = ‖((B w).comp Y_h.subtypeL) (PiOp y)‖ := by rw [← hfortin w hw y]; rfl
      _ ≤ ‖(B w).comp Y_h.subtypeL‖ * ‖PiOp y‖ := ((B w).comp Y_h.subtypeL).le_opNorm (PiOp y)
      _ ≤ ‖(B w).comp Y_h.subtypeL‖ * (C_F * ‖y‖) := by
        gcongr
        exact (PiOp.le_opNorm y).trans (mul_le_mul_of_nonneg_right hPi (norm_nonneg y))
      _ = ‖(B w).comp Y_h.subtypeL‖ * C_F * ‖y‖ := by ring
  have h1 : β_B * ‖w‖ ≤ ‖(B w).comp Y_h.subtypeL‖ * C_F := (hinfsup w hw).trans hBw
  rw [div_mul_eq_mul_div, div_le_iff₀ hCF]
  exact h1

end DiscreteInfSup

section DiscreteInfSupEigenvalue

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **Rayleigh-quotient / minimum-eigenvalue formula (`eq:main-discrete-infsup`)**:
When `B w y = ⟪T w, y⟫` on Hilbert spaces `X, Y`, `W ⊆ X` is finite-dimensional and nontrivial,
and `Y_h ⊆ Y` is orthogonally complemented, setting `T_h = P_{Y_h} ∘ T|_W` gives
`β_R(B, W, Y_h)^2 = λ_min(T_h* T_h)`. -/
theorem discreteInfSupConst_sq_eq_min_eigenvalue
    (B : X →L[ℝ] StrongDual ℝ Y) (T : X →L[ℝ] Y) (hBT : ∀ x y, B x y = ⟪T x, y⟫_ℝ)
    (W : Submodule ℝ X) [FiniteDimensional ℝ W] [Nontrivial W]
    (Y_h : Submodule ℝ Y) [Y_h.HasOrthogonalProjection] :
    let T_h : W →L[ℝ] Y := Y_h.starProjection.comp (T.comp W.subtypeL)
    have hpos : 0 < Module.finrank ℝ W := Module.finrank_pos
    discreteInfSupConst B W Y_h ^ 2 =
      (isSymmetric_schurGram T_h).eigenvalues rfl
        ⟨Module.finrank ℝ W - 1, Nat.sub_lt hpos zero_lt_one⟩ := by
  intro T_h hpos
  set n := Module.finrank ℝ W
  set lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hpos zero_lt_one⟩
  have hsymm := isSymmetric_schurGram T_h
  set e := hsymm.eigenvectorBasis rfl
  set lamMin := hsymm.eigenvalues rfl lastIdx
  have hW_ne : ∃ w ∈ W, w ≠ 0 := by
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    exact ⟨w.1, w.2, fun h => hw (Subtype.ext h)⟩
  have hnorm_eq : ∀ w : W, ‖(B w.1).comp Y_h.subtypeL‖ = ‖T_h w‖ := by
    intro w
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
      change |B w.1 y.1| ≤ ‖Y_h.starProjection (T w.1)‖ * ‖y.1‖
      have hproj : ⟪T w.1, y.1⟫_ℝ = ⟪Y_h.starProjection (T w.1), y.1⟫_ℝ := by
        rw [Y_h.inner_starProjection_left_eq_right, Y_h.starProjection_eq_self_iff.mpr y.2]
      rw [hBT, hproj]
      exact abs_real_inner_le_norm _ _
    · by_cases h0 : T_h w = 0
      · simp [h0]
      · set y0 : Y_h := ⟨T_h w, Y_h.starProjection_apply_mem (T w.1)⟩
        have hy0_pos : 0 < ‖y0‖ := norm_pos_iff.2 (fun h => h0 (congrArg Subtype.val h))
        have h1 : ‖T_h w‖ ^ 2 ≤ ‖(B w.1).comp Y_h.subtypeL‖ * ‖y0‖ := by
          have hle := ((B w.1).comp Y_h.subtypeL).le_opNorm y0
          have heval : ((B w.1).comp Y_h.subtypeL) y0 = ‖T_h w‖ ^ 2 := by
            change B w.1 (Y_h.starProjection (T w.1)) = ‖Y_h.starProjection (T w.1)‖ ^ 2
            have hproj : ⟪T w.1, Y_h.starProjection (T w.1)⟫_ℝ =
                ⟪Y_h.starProjection (T w.1), Y_h.starProjection (T w.1)⟫_ℝ := by
              rw [Y_h.inner_starProjection_left_eq_right,
                Y_h.starProjection_eq_self_iff.mpr (Y_h.starProjection_apply_mem (T w.1))]
            rw [hBT, hproj, real_inner_self_eq_norm_sq]
          rw [heval, Real.norm_of_nonneg (sq_nonneg _)] at hle
          exact hle
        have hy0_eq : ‖y0‖ = ‖T_h w‖ := rfl
        rw [hy0_eq] at h1 hy0_pos
        nlinarith
  have hlam_nonneg : 0 ≤ lamMin := by
    have heig := hsymm.apply_eigenvectorBasis rfl lastIdx
    have hnorm : ‖e lastIdx‖ = 1 := e.orthonormal.1 lastIdx
    have h1 : ⟪e lastIdx, schurGram T_h (e lastIdx)⟫_ℝ = lamMin := by
      change ⟪e lastIdx, (schurGram T_h).toLinearMap (e lastIdx)⟫_ℝ = lamMin
      rw [heig, inner_smul_right, real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one]
      rfl
    rw [inner_schurGram_self] at h1
    linarith [sq_nonneg ‖T_h (e lastIdx)‖]
  have hlow : Real.sqrt lamMin ≤ discreteInfSupConst B W Y_h := by
    refine (le_discreteInfSupConst_iff B hW_ne Y_h (Real.sqrt_nonneg _)).2 fun w hw => ?_
    set w' : W := ⟨w, hw⟩
    rw [show ‖(B w).comp Y_h.subtypeL‖ = ‖T_h w'‖ from hnorm_eq w']
    have hsq : lamMin * ‖w'‖ ^ 2 ≤ ‖T_h w'‖ ^ 2 := by
      rw [← inner_schurGram_self]
      have hdecomp : w' = ∑ i : Fin n, ⟪e i, w'⟫_ℝ • e i := (e.sum_repr' w').symm
      have hnorm_w : ‖w'‖ ^ 2 = ∑ i : Fin n, ⟪e i, w'⟫_ℝ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← e.sum_inner_mul_inner w' w']
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [real_inner_comm w' (e i), sq]
      have hquad : ⟪w', schurGram T_h w'⟫_ℝ =
          ∑ i : Fin n, hsymm.eigenvalues rfl i * ⟪e i, w'⟫_ℝ ^ 2 := by
        conv_lhs => rw [hdecomp]
        rw [map_sum, sum_inner]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_sum, Finset.sum_eq_single i]
        · rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
          have heig : schurGram T_h (e i) = hsymm.eigenvalues rfl i • e i :=
            hsymm.apply_eigenvectorBasis rfl i
          rw [heig, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow,
            mul_one]
          ring
        · intro j _ hji
          rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
          have heig : schurGram T_h (e j) = hsymm.eigenvalues rfl j • e j :=
            hsymm.apply_eigenvectorBasis rfl j
          rw [heig, inner_smul_right, e.orthonormal.2 hji.symm, mul_zero, mul_zero, mul_zero]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      rw [hnorm_w, hquad, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hle : lamMin ≤ hsymm.eigenvalues rfl i :=
        hsymm.eigenvalues_antitone rfl (Nat.le_sub_one_of_lt i.2)
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    have hsq' : (Real.sqrt lamMin * ‖w'‖) ^ 2 ≤ ‖T_h w'‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hlam_nonneg]
      exact hsq
    exact le_of_sq_le_sq hsq' (norm_nonneg _)
  have hup : discreteInfSupConst B W Y_h ≤ Real.sqrt lamMin := by
    have h := (le_discreteInfSupConst_iff B hW_ne Y_h (discreteInfSupConst_nonneg B W Y_h)).1
      le_rfl (e lastIdx : X) (e lastIdx).2
    rw [show ‖(B (e lastIdx : X)).comp Y_h.subtypeL‖ = ‖T_h (e lastIdx)‖ from hnorm_eq (e lastIdx),
      show ‖(e lastIdx : X)‖ = 1 from e.orthonormal.1 lastIdx, mul_one] at h
    have hTe : ‖T_h (e lastIdx)‖ ^ 2 = lamMin := by
      rw [← inner_schurGram_self]
      change ⟪e lastIdx, (schurGram T_h).toLinearMap (e lastIdx)⟫_ℝ = lamMin
      rw [hsymm.apply_eigenvectorBasis rfl lastIdx, inner_smul_right, real_inner_self_eq_norm_sq,
        e.orthonormal.1 lastIdx, one_pow, mul_one]
      rfl
    have hTe_eq : ‖T_h (e lastIdx)‖ = Real.sqrt lamMin := by
      rw [← hTe, Real.sqrt_sq (norm_nonneg _)]
    linarith
  have heq : discreteInfSupConst B W Y_h = Real.sqrt lamMin := le_antisymm hup hlow
  rw [heq, Real.sq_sqrt hlam_nonneg]

end DiscreteInfSupEigenvalue

end Papers.arxiv_2608_11764
