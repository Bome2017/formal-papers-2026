module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyajyoti Achar, Md Hasan Ali Biswas,
   Ramesh Manna, "Characterization of Fourier transform of Hilbert space Valued functions",
   arXiv:2610.36957 (v1), https://arxiv.org/abs/2610.36957v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36957.DistributionalConv

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Continuous Characterization Step 1 and Diagonal Unitary Normalization

This module provides Hilbert-basis, Gaussian, and smooth-bump helpers together with Section 3
Step 1 (`T' 0 = 0`, `T' (constDist (e k)) = constDist (α k • e k)` with `‖α k‖ = 1`, and
diagonal unitary normalization) of `Fourier_Char.tex`
(`arXiv:2610.36957v1`), valid for every dimension `n : ℕ` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_36957.hilbertBasis_ext`, `Papers.arxiv_2610_36957.inner_basis_self`,
  `Papers.arxiv_2610_36957.basis_ne_zero`, `Papers.arxiv_2610_36957.eq_inner_smul_of_ortho`:
  Hilbert-basis coordinate and orthogonality helpers.
* `Papers.arxiv_2610_36957.stdGaussianScalar`, `Papers.arxiv_2610_36957.bumpSchwartz`,
  `Papers.arxiv_2610_36957.bumpMulSchwartz`: Gaussian and smooth cutoff Schwartz helpers.
* `Papers.arxiv_2610_36957.constDist_injective`,
  `Papers.arxiv_2610_36957.isOrthoTo_constDist_iff`,
  `Papers.arxiv_2610_36957.eq_zero_of_forall_isOrthoTo`: constant-distribution and
  orthogonality lemmas.
* `Papers.arxiv_2610_36957.hilbertDiagUnitary`: diagonal unitary on `H` normalizing `T' (e_k)`.
* `Papers.arxiv_2610_36957.t_zero_dist`, `Papers.arxiv_2610_36957.t_const_ek_unit`,
  `Papers.arxiv_2610_36957.diagUnitary_normalize`: Step 1 normalization.

## Source correspondence

* `Fourier_Char.tex` (arXiv:2610.36957v1):
  Section 3 Step 1 (`L533-568`).

## Formalization Notes

None in this module.
-/

public section

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators Convolution FourierTransform RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2610_36957

/-! ### Basic Hilbert-Basis, Gaussian, Bump, and Constant-Distribution Helpers -/

section Helpers

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Extensionality on `H` along inner products with a Hilbert basis `e`. -/
theorem hilbertBasis_ext (e : HilbertBasis ℕ ℂ H) {u v : H}
    (h : ∀ k : ℕ, inner ℂ (e k) u = inner ℂ (e k) v) : u = v :=
  e.repr.injective (lp.ext (funext fun k ↦ by
    rw [e.repr_apply_apply, e.repr_apply_apply]; exact h k))

/-- Each Hilbert basis vector `e k` has unit self-inner product. -/
theorem inner_basis_self (e : HilbertBasis ℕ ℂ H) (k : ℕ) :
    inner ℂ (e k) (e k) = (1 : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 k]; norm_num

/-- Every Hilbert basis vector `e k` is nonzero. -/
theorem basis_ne_zero (e : HilbertBasis ℕ ℂ H) (k : ℕ) : e k ≠ 0 := fun h0 ↦ by
  have h1 := inner_basis_self e k
  rw [h0, inner_zero_right] at h1
  exact zero_ne_one h1

/-- A vector orthogonal to every `e l` with `l ≠ k` is a scalar multiple of `e k`. -/
theorem eq_inner_smul_of_ortho (e : HilbertBasis ℕ ℂ H) (k : ℕ) {v : H}
    (h : ∀ l ≠ k, inner ℂ (e l) v = 0) : v = inner ℂ (e k) v • e k := by
  refine hilbertBasis_ext e fun l ↦ ?_
  by_cases hl : l = k
  · subst hl; rw [inner_smul_right, inner_basis_self, mul_one]
  · rw [h l hl, inner_smul_right, e.orthonormal.2 hl, mul_zero]

/-- Standard normalized scalar Gaussian `x ↦ exp (-π ‖x‖^2)` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def stdGaussianScalar (n : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n)) (b := (Real.pi : ℂ))
    (by rw [Complex.ofReal_re]; exact Real.pi_pos)

/-- The standard scalar Gaussian is everywhere nonzero. -/
theorem stdGaussianScalar_ne_zero (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    stdGaussianScalar n x ≠ 0 := by
  rw [stdGaussianScalar, SchwartzMap.gaussian_apply]; exact Complex.exp_ne_zero _

/-- The standard scalar Gaussian has unit integral over `EuclideanSpace ℝ (Fin n)`. -/
theorem integral_stdGaussianScalar (n : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin n), stdGaussianScalar n x = 1 := by
  have h0 : 𝓕⁻ (stdGaussianScalar n) 0 = 1 := by
    rw [stdGaussianScalar, SchwartzMap.fourierInv_gaussian,
      div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
    simp
  simpa [SchwartzMap.fourierInv_coe, Real.fourierInv_eq] using h0

/-- Evaluation of `constDist u` on `tensorVec φ v`. -/
theorem constDist_tensorVec (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (u v : H) :
    constDist u (tensorVec φ v) = (∫ x, φ x) * inner ℂ u v := by
  rw [constDist_apply]
  have hEq : (fun x : EuclideanSpace ℝ (Fin n) ↦ inner ℂ u (tensorVec φ v x)) =
      fun x ↦ φ x * inner ℂ u v := by
    ext x; simp [tensorVec_apply, inner_smul_right]
  rw [hEq, integral_mul_const]

/-- `constDist : H → SchwartzDual n H` is injective. -/
theorem constDist_injective : Function.Injective (constDist (n := n) (H := H)) := by
  intro u v huv
  have hdiff := congrArg (fun Λ : SchwartzDual n H ↦
    Λ (tensorVec (stdGaussianScalar n) (u - v))) huv
  rw [constDist_tensorVec, constDist_tensorVec, integral_stdGaussianScalar, one_mul, one_mul]
    at hdiff
  have h0 : inner ℂ (u - v) (u - v) = 0 := by rw [inner_sub_left, hdiff, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

/-- `constDist u` is orthogonal to `v` iff `inner ℂ v u = 0`. -/
theorem isOrthoTo_constDist_iff (u v : H) :
    IsOrthoTo (constDist (n := n) u) v ↔ inner ℂ v u = 0 := by
  refine ⟨fun h ↦ ?_, fun h φ ↦ ?_⟩
  · have h0 := h (stdGaussianScalar n)
    rw [constDist_tensorVec, integral_stdGaussianScalar, one_mul,
      ← inner_conj_symm u v, map_eq_zero] at h0
    exact h0
  · rw [constDist_tensorVec, ← inner_conj_symm u v, h, map_zero, mul_zero]

/-- A distribution orthogonal to every `e k` vanishes identically. -/
theorem eq_zero_of_forall_isOrthoTo (e : HilbertBasis ℕ ℂ H)
    {Λ : SchwartzDual n H} (hΛ : ∀ k : ℕ, IsOrthoTo Λ (e k)) : Λ = 0 := by
  ext f
  have htend := Λ.continuous.continuousAt.tendsto.comp (tendsto_sum_tensorVec_innerProj e f)
  have hzero : (fun N : ℕ ↦ Λ (∑ l ∈ Finset.range N, tensorVec (innerProj (e l) f) (e l))) =
      fun _ ↦ 0 := by
    ext N; rw [map_sum]; exact Finset.sum_eq_zero fun l _ ↦ hΛ l (innerProj (e l) f)
  rw [zero_apply]
  refine tendsto_nhds_unique htend ?_
  rw [show (⇑Λ ∘ fun N : ℕ ↦ ∑ l ∈ Finset.range N, tensorVec (innerProj (e l) f) (e l)) =
      fun _ ↦ 0 from hzero]
  exact tendsto_const_nhds

/-- A Schwartz function whose embedding is orthogonal to every `e l` (`l ≠ k`) is a rank-one
tensor `tensorVec (innerProj (e k) ψ) (e k)`. -/
theorem schwartz_eq_tensorVec_innerProj_of_isOrthoTo
    (e : HilbertBasis ℕ ℂ H) {k : ℕ} {ψ : 𝓢(EuclideanSpace ℝ (Fin n), H)}
    (hψ : ∀ l ≠ k, IsOrthoTo (embedSchwartz ψ) (e l)) :
    ψ = tensorVec (innerProj (e k) ψ) (e k) := by
  apply embedSchwartz_injective; ext f
  rw [apply_eq_apply_proj_of_isOrthoTo e hψ f, embedSchwartz_apply, embedSchwartz_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [tensorVec_apply, innerProj_apply, inner_smul_left, inner_smul_right, mul_comm]

/-- The embedded tensor `embedSchwartz (tensorVec φ (e k))` is orthogonal to `e l` for `l ≠ k`. -/
theorem embedSchwartz_tensorVec_isOrthoTo (e : HilbertBasis ℕ ℂ H)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) {k l : ℕ} (hlk : l ≠ k) :
    IsOrthoTo (embedSchwartz (tensorVec φ (e k))) (e l) := fun ψ ↦ by
  simp [embedSchwartz_apply, tensorVec_apply, inner_smul_left, inner_smul_right,
    e.orthonormal.2 hlk.symm]

/-- Complex-valued Schwartz map induced by a smooth compactly supported real-valued function. -/
noncomputable def realToSchwartz {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_supp : HasCompactSupport f) (hf_cd : ContDiff ℝ (⊤ : ℕ∞) f) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  (hf_supp.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hf_cd)

/-- Pointwise evaluation of `realToSchwartz`. -/
theorem realToSchwartz_apply {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_supp : HasCompactSupport f) (hf_cd : ContDiff ℝ (⊤ : ℕ∞) f)
    (x : EuclideanSpace ℝ (Fin n)) : realToSchwartz hf_supp hf_cd x = (f x : ℂ) := by
  rw [realToSchwartz]; exact HasCompactSupport.toSchwartzMap_toFun _ _ x

/-- Complex-valued Schwartz map associated with a smooth bump function `b`. -/
noncomputable def bumpSchwartz {n : ℕ} {c : EuclideanSpace ℝ (Fin n)}
    (b : ContDiffBump c) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  realToSchwartz b.hasCompactSupport b.contDiff

/-- Pointwise evaluation of `bumpSchwartz`. -/
theorem bumpSchwartz_apply {n : ℕ} {c : EuclideanSpace ℝ (Fin n)} (b : ContDiffBump c)
    (x : EuclideanSpace ℝ (Fin n)) : bumpSchwartz b x = (b x : ℂ) := by
  rw [bumpSchwartz, realToSchwartz_apply]

/-- Complex-valued Schwartz map obtained by multiplying a smooth bump `b` by a smooth `g`. -/
noncomputable def bumpMulSchwartz {n : ℕ} {c : EuclideanSpace ℝ (Fin n)}
    (b : ContDiffBump c) {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  ((b.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right).toSchwartzMap
    ((Complex.ofRealCLM.contDiff.comp b.contDiff).mul hg)

/-- Pointwise evaluation of `bumpMulSchwartz`. -/
theorem bumpMulSchwartz_apply {n : ℕ} {c : EuclideanSpace ℝ (Fin n)}
    (b : ContDiffBump c) {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (x : EuclideanSpace ℝ (Fin n)) : bumpMulSchwartz b hg x = (b x : ℂ) * g x := by
  rw [bumpMulSchwartz]; exact HasCompactSupport.toSchwartzMap_toFun _ _ x

/-- `x ↦ deltaCoord e x k` is injective. -/
theorem deltaCoord_point_inj (e : HilbertBasis ℕ ℂ H) (k : ℕ)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} (h : deltaCoord e x₁ k = deltaCoord e x₂ k) :
    x₁ = x₂ := by
  by_contra hne
  have hr : 0 < dist x₁ x₂ := dist_pos.mpr hne
  let b : ContDiffBump x₁ := ⟨dist x₁ x₂ / 2, dist x₁ x₂, half_pos hr, half_lt_self hr⟩
  have hb1 : b x₁ = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr).le)
  have hb2 : b x₂ = 0 := b.zero_of_le_dist (by rw [dist_comm])
  have hev := congrArg (fun Λ : SchwartzDual n H ↦ Λ (tensorVec (bumpSchwartz b) (e k))) h
  simp only [deltaCoord_apply, tensorVec_apply, bumpSchwartz_apply, hb1, hb2, Complex.ofReal_one,
    Complex.ofReal_zero, one_smul, zero_smul, inner_basis_self, inner_zero_right] at hev
  exact one_ne_zero hev

end Helpers

/-! ### Step 1: Zero, `constDist (e k)`, and Diagonal Unitary Normalization -/

section Step1

private theorem unit_conj_mul {z : ℂ} (hz : ‖z‖ = 1) : starRingEnd ℂ z * z = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num

private noncomputable def diagLpLinear (u : ℕ → ℂ) (hu : ∀ k : ℕ, ‖u k‖ = 1) :
    lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun f := ⟨fun k ↦ u k * f k, (lp.memℓp f).mono' fun k ↦ by
    change ‖u k * f k‖ ≤ ‖f k‖; simp [hu k]⟩
  map_add' f g := by ext k; exact mul_add (u k) (f k) (g k)
  map_smul' c f := by ext k; exact mul_left_comm (u k) c (f k)

private noncomputable def diagLpEquiv (u : ℕ → ℂ) (hu : ∀ k : ℕ, ‖u k‖ = 1) :
    lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  let eqv : lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    LinearEquiv.ofLinearMap (diagLpLinear u hu)
      (diagLpLinear (fun k ↦ starRingEnd ℂ (u k)) (fun k ↦ by simp [hu k]))
      (by ext f k; dsimp [diagLpLinear]
          rw [← mul_assoc, mul_comm (u k), unit_conj_mul (hu k), one_mul])
      (by ext f k; dsimp [diagLpLinear]; rw [← mul_assoc, unit_conj_mul (hu k), one_mul])
  ⟨eqv, fun f ↦ by
    have hinner : inner ℂ (eqv f) (eqv f) = inner ℂ f f := by
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum]; congr 1; ext k
      change inner ℂ (u k * f k) (u k * f k) = inner ℂ (f k) (f k)
      rw [RCLike.inner_apply, RCLike.inner_apply, map_mul,
        show u k * f k * (starRingEnd ℂ (u k) * starRingEnd ℂ (f k)) =
          (starRingEnd ℂ (u k) * u k) * (f k * starRingEnd ℂ (f k)) by ring,
        unit_conj_mul (hu k), one_mul]
    have hsq : ‖eqv f‖ ^ 2 = ‖f‖ ^ 2 := by
      simpa only [inner_self_eq_norm_sq] using congrArg RCLike.re hinner
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq⟩

/-- Diagonal unitary operator on `H` multiplying each basis vector `e k` by `u k` with
`‖u k‖ = 1`. -/
noncomputable def hilbertDiagUnitary {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ ℂ H) (u : ℕ → ℂ) (hu : ∀ k : ℕ, ‖u k‖ = 1) : H ≃ₗᵢ[ℂ] H :=
  (e.repr.trans (diagLpEquiv u hu)).trans e.repr.symm

/-- Definitional coordinate action of `hilbertDiagUnitary`. -/
theorem hilbertDiagUnitary_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ ℂ H) (u : ℕ → ℂ) (hu : ∀ k : ℕ, ‖u k‖ = 1) (x : H) (k : ℕ) :
    e.repr (hilbertDiagUnitary e u hu x) k = u k * e.repr x k := by
  rw [hilbertDiagUnitary, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    e.repr.apply_symm_apply]
  rfl

/-- Coordinate action of `hilbertDiagUnitary` on inner products with `e k`. -/
theorem inner_hilbertDiagUnitary {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ ℂ H) (u : ℕ → ℂ) (hu : ∀ k : ℕ, ‖u k‖ = 1) (k : ℕ) (x : H) :
    inner ℂ (e k) (hilbertDiagUnitary e u hu x) = u k * inner ℂ (e k) x := by
  rw [← e.repr_apply_apply, ← e.repr_apply_apply, hilbertDiagUnitary_def]

/-- Action of `hilbertDiagUnitary` on basis vector `e k`. -/
@[simp]
theorem hilbertDiagUnitary_basis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ ℂ H) (u : ℕ → ℂ) (hu : ∀ k : ℕ, ‖u k‖ = 1) (k : ℕ) :
    hilbertDiagUnitary e u hu (e k) = u k • e k := by
  refine hilbertBasis_ext e fun l ↦ ?_
  rw [inner_hilbertDiagUnitary, inner_smul_right]
  by_cases hl : l = k
  · subst l; rfl
  · rw [e.orthonormal.2 hl, mul_zero, mul_zero]

/-- Action of `(hilbertDiagUnitary e u hu).symm` on basis vector `e k`. -/
@[simp]
theorem hilbertDiagUnitary_symm_basis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ ℂ H) (u : ℕ → ℂ) (hu : ∀ k : ℕ, ‖u k‖ = 1) (k : ℕ) :
    (hilbertDiagUnitary e u hu).symm (e k) = starRingEnd ℂ (u k) • e k := by
  apply (hilbertDiagUnitary e u hu).injective
  rw [LinearIsometryEquiv.apply_symm_apply, map_smul, hilbertDiagUnitary_basis, smul_smul,
    unit_conj_mul (hu k), one_smul]

/-- Step 1 (`L536`): orthogonality preservation implies `T' 0 = 0`. -/
theorem t_zero_dist {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ ℂ H) {T' : SchwartzDual n H → SchwartzDual n H}
    (h_ortho : ∀ Λ k, IsOrthoTo Λ (e k) → IsOrthoTo (T' Λ) (e k)) :
    T' 0 = 0 :=
  eq_zero_of_forall_isOrthoTo e fun k ↦ h_ortho 0 k (fun _ ↦ by simp)

/-- Step 1 (`L538-565`): if `T' (constDist (e k))` is a constant distribution, it equals
`constDist (α k • e k)` for a unit scalar `‖α k‖ = 1`. -/
theorem t_const_ek_unit {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ ℂ H)
    {T : 𝓢(EuclideanSpace ℝ (Fin n), H) → 𝓢(EuclideanSpace ℝ (Fin n), H)}
    {T' : SchwartzDual n H → SchwartzDual n H}
    (hT_bij : Function.Bijective T) (hT'_bij : Function.Bijective T')
    (hext : ∀ f, T' (embedSchwartz f) = embedSchwartz (T f))
    (hprod : ∀ Λ g h, T' (distTripleProd Λ g h) = distTripleProd (T' Λ) (T g) (T h))
    (h_ortho : ∀ Λ k, IsOrthoTo Λ (e k) → IsOrthoTo (T' Λ) (e k))
    (h_const : ∀ k : ℕ, ∃ v : H, T' (constDist (e k)) = constDist v) :
    ∃ α : ℕ → ℂ, (∀ k, ‖α k‖ = 1) ∧ ∀ k, T' (constDist (e k)) = constDist (α k • e k) := by
  have hT'0 : T' 0 = 0 := t_zero_dist e h_ortho
  have hzero_const : (0 : SchwartzDual n H) = constDist 0 := by ext φ; simp
  have hunit (k : ℕ) : ∃ c : ℂ, ‖c‖ = 1 ∧ T' (constDist (e k)) = constDist (c • e k) := by
    obtain ⟨v, hv⟩ := h_const k
    let c : ℂ := inner ℂ (e k) v
    have hv_eq : v = c • e k := eq_inner_smul_of_ortho e k fun l hl ↦ by
      have ho := h_ortho (constDist (e k)) l ((isOrthoTo_constDist_iff _ _).mpr
        (e.orthonormal.2 hl))
      rwa [hv, isOrthoTo_constDist_iff] at ho
    have hc_ne : c ≠ 0 := fun hc0 ↦ by
      have hT0 : T' (constDist (e k)) = T' 0 := by
        rw [hv, hv_eq, hc0, zero_smul, hT'0, hzero_const]
      exact basis_ne_zero e k (constDist_injective (hzero_const ▸ hT'_bij.injective hT0))
    have hproj (ψ₁ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
        T (tensorVec (innerProj (e k) ψ₁) (e k)) =
          tensorVec (innerProj (c • e k) (T ψ₁)) (c • e k) := by
      apply embedSchwartz_injective; rw [distTripleProd_eq_iff]; intro F G
      obtain ⟨f, rfl⟩ := hT_bij.surjective F
      obtain ⟨g, rfl⟩ := hT_bij.surjective G
      have hsub : T (prodSubalgebraElem (constDist_mem_inProdSubalgebra (e k)) ψ₁ f) =
          prodSubalgebraElem (constDist_mem_inProdSubalgebra (c • e k)) (T ψ₁) (T f) := by
        apply embedSchwartz_injective
        rw [← hext, embedSchwartz_prodSubalgebraElem, hprod, hv, hv_eq,
          embedSchwartz_prodSubalgebraElem]
      have h1 := congrArg T' (eq_T_ONB_1 (e k) (e k) ψ₁ f g)
      rwa [← distTripleProd_embedSchwartz, hprod, hext, hprod, hv, hv_eq, hsub,
        ← eq_T_ONB_1 (c • e k) (c • e k) (T ψ₁) (T f) (T g),
        ← distTripleProd_embedSchwartz] at h1
    have hsmul :
        constDist (n := n) (c • e k) = (‖c‖ ^ 2 : ℂ) • constDist (n := n) (c • e k) := by
      rw [distTripleProd_eq_iff]; intro F G
      obtain ⟨ψ₁, rfl⟩ := hT_bij.surjective F
      obtain ⟨ψ₂, rfl⟩ := hT_bij.surjective G
      have heq := eq_T_ONB_2 (constDist (n := n) (e k)) (e k) (e k) ψ₁ ψ₂
      have hek1 := distProdTripleOp_ek_smul_self (n := n) e k 1
      rw [one_smul] at hek1; rw [hek1] at heq
      have hT_eq := congrArg T' heq
      rwa [hprod, hprod, hv, hv_eq, hproj ψ₁,
        ← eq_T_ONB_2 (constDist (c • e k)) (c • e k) (c • e k) (T ψ₁) (T ψ₂),
        distProdTripleOp_ek_constDist_smul] at hT_eq
    have hne0 : constDist (n := n) (c • e k) ≠ 0 := fun h0 ↦
      hc_ne ((smul_eq_zero.mp (constDist_injective (hzero_const ▸ h0))).resolve_right
        (basis_ne_zero e k))
    obtain ⟨φ₀, hφ₀⟩ : ∃ φ₀, constDist (n := n) (c • e k) φ₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hne0 (by ext φ; exact hall φ)
    have hev := congrArg (fun Λ : SchwartzDual n H ↦ Λ φ₀) hsmul
    rw [smul_apply, smul_eq_mul] at hev
    have hsqR : ‖c‖ ^ 2 = 1 := Complex.ofReal_injective (by
      simpa [← Complex.ofReal_pow] using
        mul_right_cancel₀ hφ₀ (hev.symm.trans (one_mul _).symm))
    exact ⟨c, (sq_eq_one_iff.mp hsqR).resolve_right (by linarith [norm_nonneg c]),
      hv.trans (congrArg constDist hv_eq)⟩
  choose α hα_norm hα_eq using hunit
  exact ⟨α, hα_norm, hα_eq⟩

/-- Step 1 (`L566`): diagonal unitary normalization reducing `T' (constDist (e k))` to
`constDist (e k)` while preserving all hypotheses and pointwise inner products. -/
theorem diagUnitary_normalize {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (e : HilbertBasis ℕ ℂ H)
    {T : 𝓢(EuclideanSpace ℝ (Fin n), H) → 𝓢(EuclideanSpace ℝ (Fin n), H)}
    {T' : SchwartzDual n H → SchwartzDual n H}
    (hT_bij : Function.Bijective T) (hT'_bij : Function.Bijective T')
    (hext : ∀ f, T' (embedSchwartz f) = embedSchwartz (T f))
    (hconv : ∀ Λ g h, T' (distTripleConv Λ g h) = distTripleConv (T' Λ) (T g) (T h))
    (hprod : ∀ Λ g h, T' (distTripleProd Λ g h) = distTripleProd (T' Λ) (T g) (T h))
    (h_ortho : ∀ Λ k, IsOrthoTo Λ (e k) → IsOrthoTo (T' Λ) (e k))
    (h_refl : ∀ f, T (reflectCLM _ H f) = reflectCLM _ H (T f))
    (h_const : ∀ k : ℕ, ∃ v : H, T' (constDist (e k)) = constDist v) :
    ∃ (W : H ≃ₗᵢ[ℂ] H)
      (T₁ : 𝓢(EuclideanSpace ℝ (Fin n), H) → 𝓢(EuclideanSpace ℝ (Fin n), H))
      (T₁' : SchwartzDual n H → SchwartzDual n H),
      (∀ f ξ, T₁ f ξ = W (T f ξ)) ∧
      Function.Bijective T₁ ∧ Function.Bijective T₁' ∧
      (∀ f, T₁' (embedSchwartz f) = embedSchwartz (T₁ f)) ∧
      (∀ Λ g h, T₁' (distTripleConv Λ g h) = distTripleConv (T₁' Λ) (T₁ g) (T₁ h)) ∧
      (∀ Λ g h, T₁' (distTripleProd Λ g h) = distTripleProd (T₁' Λ) (T₁ g) (T₁ h)) ∧
      (∀ Λ k, IsOrthoTo Λ (e k) → IsOrthoTo (T₁' Λ) (e k)) ∧
      (∀ f, T₁ (reflectCLM _ H f) = reflectCLM _ H (T₁ f)) ∧
      (∀ k, T₁' (constDist (e k)) = constDist (e k)) ∧
      (∀ f g ξ, inner ℂ (T₁ g ξ) (T₁ f ξ) = inner ℂ (T g ξ) (T f ξ)) := by
  obtain ⟨α, hα_norm, hα_eq⟩ := t_const_ek_unit e hT_bij hT'_bij hext hprod h_ortho h_const
  let W : H ≃ₗᵢ[ℂ] H :=
    hilbertDiagUnitary e (fun k ↦ starRingEnd ℂ (α k)) (fun k ↦ by simp [hα_norm k])
  let P_W : 𝓢(EuclideanSpace ℝ (Fin n), H) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), H) :=
    SchwartzMap.postcompCLM (𝕜 := ℂ) (W : H →L[ℂ] H)
  let P_Ws : 𝓢(EuclideanSpace ℝ (Fin n), H) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), H) :=
    SchwartzMap.postcompCLM (𝕜 := ℂ) (W.symm : H →L[ℂ] H)
  have hP_left (f : 𝓢(EuclideanSpace ℝ (Fin n), H)) : P_Ws (P_W f) = f := by
    ext x; exact W.symm_apply_apply (f x)
  have hP_right (f : 𝓢(EuclideanSpace ℝ (Fin n), H)) : P_W (P_Ws f) = f := by
    ext x; exact W.apply_symm_apply (f x)
  let T₁ : 𝓢(EuclideanSpace ℝ (Fin n), H) → 𝓢(EuclideanSpace ℝ (Fin n), H) := fun f ↦ P_W (T f)
  let T₁' : SchwartzDual n H → SchwartzDual n H := fun Λ ↦ (T' Λ).comp P_Ws
  have hconv_comm (φ g h : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
      P_Ws (scalarVecConv (hilbertConv φ (reflectCLM _ H (P_W h))) (reflectCLM _ H (P_W g))) =
        scalarVecConv (hilbertConv (P_Ws φ) (reflectCLM _ H h)) (reflectCLM _ H g) := by
    have hhil : hilbertConv φ (reflectCLM _ H (P_W h)) =
        hilbertConv (P_Ws φ) (reflectCLM _ H h) := by
      ext y; rw [hilbertConv_apply, hilbertConv_apply]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      change inner ℂ (W (h (-(y - z)))) (φ z) = inner ℂ (h (-(y - z))) (W.symm (φ z))
      rw [← W.inner_map_map (h (-(y - z))) (W.symm (φ z)), W.apply_symm_apply]
    rw [hhil]; ext x
    let q₁ := hilbertConv (P_Ws φ) (reflectCLM _ H h)
    let q₂ := reflectCLM _ H (P_W g)
    have hq_int : Integrable (fun y ↦ q₁ y • q₂ (x - y)) :=
      (q₁.integrable.norm.mul_const (SchwartzMap.seminorm ℝ 0 0 q₂)).mono'
        ((q₁.continuous.smul (q₂.continuous.comp
          (continuous_const.sub continuous_id))).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y ↦ by
          rw [norm_smul]; exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ q₂ _)
            (norm_nonneg _))
    change (W.symm : H →L[ℂ] H) (scalarVecConv _ _ x) = scalarVecConv _ _ x
    rw [scalarVecConv_apply, scalarVecConv_apply,
      ((W.symm : H →L[ℂ] H).integral_comp_comm hq_int).symm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    simp [q₁, q₂, P_W, reflectCLM_apply, map_smul]
  refine ⟨W, T₁, T₁', (fun _ _ ↦ rfl), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun f g h ↦ hT_bij.injective (by simpa [T₁, hP_left] using congrArg P_Ws h),
      fun g ↦ let ⟨f, hf⟩ := hT_bij.surjective (P_Ws g); ⟨f, by simp [T₁, hf, hP_right]⟩⟩
  · exact ⟨fun Λ₁ Λ₂ h ↦ hT'_bij.injective (by
        ext f; simpa [T₁', hP_left] using congrArg (fun Δ : SchwartzDual n H ↦ Δ (P_W f)) h),
      fun Δ ↦ let ⟨Λ, hΛ⟩ := hT'_bij.surjective (Δ.comp P_W)
        ⟨Λ, by ext f; simp [T₁', hΛ, hP_right]⟩⟩
  · intro f; ext φ
    simp only [T₁', T₁, ContinuousLinearMap.coe_comp, Function.comp_apply, hext,
      embedSchwartz_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    change inner ℂ (T f x) (W.symm (φ x)) = inner ℂ (W (T f x)) (φ x)
    rw [← W.inner_map_map (T f x) (W.symm (φ x)), W.apply_symm_apply]
  · intro Λ g h; ext φ
    simp only [T₁', T₁, ContinuousLinearMap.coe_comp, Function.comp_apply, distTripleConv_apply,
      hconv, hconv_comm]
  · intro Λ g h; ext φ
    simp only [T₁', T₁, ContinuousLinearMap.coe_comp, Function.comp_apply, distTripleProd_apply,
      hprod]
    congr 1; ext x
    have h1 : hilbertProd φ (reflectCLM _ H (P_W (T h))) x =
        hilbertProd (P_Ws φ) (reflectCLM _ H (T h)) x := by
      rw [hilbertProd_apply, hilbertProd_apply]
      change inner ℂ (W (T h (-(-x)))) (φ x) = inner ℂ (T h (-(-x))) (W.symm (φ x))
      rw [← W.inner_map_map (T h (-(-x))) (W.symm (φ x)), W.apply_symm_apply]
    rw [scalarVecMul_apply, SchwartzMap.postcompCLM_apply, scalarVecMul_apply, h1, map_smul,
      reflectCLM_apply, reflectCLM_apply, SchwartzMap.postcompCLM_apply]
    congr 1; exact (W.symm_apply_apply (T g (-x))).symm
  · intro Λ k hΛ φ
    have hsub : P_Ws (tensorVec φ (e k)) = tensorVec (α k • φ) (e k) := by
      ext x
      have hsym : W.symm (e k) = α k • e k := by simp [W]
      simp [P_Ws, tensorVec_apply, map_smul, hsym, smul_smul, mul_comm]
    change T' Λ (P_Ws (tensorVec φ (e k))) = 0
    rw [hsub]; exact h_ortho Λ k hΛ _
  · intro f; ext x; simp [T₁, P_W, h_refl, reflectCLM_apply]
  · intro k; ext φ
    simp only [T₁', ContinuousLinearMap.coe_comp, Function.comp_apply, hα_eq k, constDist_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [show P_Ws φ x = W.symm (φ x) from rfl, ← W.inner_map_map (α k • e k) (W.symm (φ x)),
      W.apply_symm_apply, map_smul, hilbertDiagUnitary_basis, smul_smul,
      mul_comm (α k), unit_conj_mul (hα_norm k), one_smul]
  · intro f g ξ; exact W.inner_map_map (T g ξ) (T f ξ)

end Step1

end Papers.arxiv_2610_36957
