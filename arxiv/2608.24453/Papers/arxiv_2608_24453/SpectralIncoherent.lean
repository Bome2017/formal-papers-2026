module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kuehn, Giacomo Landi, "Unstable
   Manifolds for the Kuramoto Model: Convergence to the Ott-Antonsen Manifold",
   arXiv:2608.24453, https://arxiv.org/abs/2608.24453. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2608_24453.KuramotoModel
public import Papers.arxiv_2608_24453.SpectralAnalysis

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Spectral Analysis of General and Symmetric Incoherent Kuramoto Equilibria

Formalizes Proposition 0.2 Part (v), Remark 0.1 (`Spectral_Analysis.tex`), and the independent
circulant-matrix proof in Appendix B (`Appendix.tex`) of Kuehn and Landi (`arXiv:2608.24453`),
proved under standard Lean axioms.

## Main declarations

- `generalIncoherentEigPos`, `generalIncoherentEigNeg`, `linearIndependent_cosVec_sinVec`,
  `kuramotoJacobianCLM_of_isGeneralIncoherent`, `eigenspace_zero_of_isGeneralIncoherent`,
  `generalIncoherentEigNeg_pos`, `generalIncoherentEigPos_lt`,
  `eigenspace_pos_finrank_of_sum_ne_zero`, `eigenspace_neg_finrank_of_sum_ne_zero`,
  `eigenspace_sup_of_sum_ne_zero`, `eigenspace_half_of_sum_eq_zero`,
  `hasEigenvalue_of_isGeneralIncoherent_iff`: general incoherent spectrum and Remark 0.1 bounds.
- `counterexample_prop_spectral_v_dim_two`: `N = 3, K = 1` incoherent counterexample showing
  multiplicity `2 ≠ 1` when `∑_j exp(2i θ_j) = 0`.
- `eigenspace_half_incoherentEquilibrium`, `kuramotoJacobian_incoherentEquilibrium_apply`,
  `circulantFourierVec_dotProduct_conj`,
  `kuramotoJacobian_incoherentEquilibrium_mulVec_circulantFourierVec`,
  `eigenspace_zero_incoherentEquilibrium_via_circulant`,
  `eigenspace_half_incoherentEquilibrium_via_circulant`: Remark 0.1 and Appendix B circulant
  proofs.

## Source correspondence (`arXiv:2608.24453`)

- `Spectral_Analysis.tex` (`\label{prop_spectral}` Part (v), `\label{rk_eigenspace}`)
- `Appendix.tex` (`\label{App_B}`)

## Formalization Notes

Proposition 0.2(v) claims both nonzero eigenvalues have 1-dimensional eigenspaces; when
`∑_j exp(2i θ_j) = 0` (such as `incoherentEquilibrium N q` for `N ≥ 3`), the two merge at `K / 2`
with a 2-dimensional eigenspace (`counterexample_prop_spectral_v_dim_two`).
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2608_24453

private lemma hasEigenvalue_of_finrank_pos {N : ℕ}
    (T : Module.End ℝ (EuclideanSpace ℝ (Fin N))) (μ : ℝ)
    (hpos : 0 < Module.finrank ℝ (Module.End.eigenspace T μ)) :
    Module.End.HasEigenvalue T μ := by
  rw [Module.End.hasEigenvalue_iff]
  intro hbot; rw [hbot, finrank_bot] at hpos; exact lt_irrefl 0 hpos

/-! ### 1. Proposition 0.2 Part (v) & Remark 0.1: General Incoherent Equilibrium -/

section GeneralIncoherentSpectrum

/-- Larger positive eigenvalue `λ₂ = (K / 2)(1 + (1 / N)|∑_j exp(2i θ_j)|)` (Prop. 0.2(v)). -/
noncomputable def generalIncoherentEigPos (K : ℝ) (N : ℕ) (θ : Fin N → ℝ) : ℝ :=
  (K / 2) * (1 + (1 / (N : ℝ)) * ‖∑ j : Fin N, Complex.exp (2 * Complex.I * (θ j : ℂ))‖)

theorem generalIncoherentEigPos_def (K : ℝ) (N : ℕ) (θ : Fin N → ℝ) :
    generalIncoherentEigPos K N θ =
      (K / 2) * (1 + (1 / (N : ℝ)) * ‖∑ j : Fin N, Complex.exp (2 * Complex.I * (θ j : ℂ))‖) :=
  by rfl

/-- Smaller positive eigenvalue `λ₃ = (K / 2)(1 - (1 / N)|∑_j exp(2i θ_j)|)` (Prop. 0.2(v)). -/
noncomputable def generalIncoherentEigNeg (K : ℝ) (N : ℕ) (θ : Fin N → ℝ) : ℝ :=
  (K / 2) * (1 - (1 / (N : ℝ)) * ‖∑ j : Fin N, Complex.exp (2 * Complex.I * (θ j : ℂ))‖)

theorem generalIncoherentEigNeg_def (K : ℝ) (N : ℕ) (θ : Fin N → ℝ) :
    generalIncoherentEigNeg K N θ =
      (K / 2) * (1 - (1 / (N : ℝ)) * ‖∑ j : Fin N, Complex.exp (2 * Complex.I * (θ j : ℂ))‖) :=
  by rfl

/-- From condition `(B)`, `∑_j cos(θ_j) = 0`. -/
theorem sum_cos_eq_zero_of_isGeneralIncoherent {N : ℕ} {θ : Fin N → ℝ}
    (hinc : IsGeneralIncoherent θ) :
    ∑ j : Fin N, Real.cos (θ j) = 0 := by
  have hre := congrArg Complex.re (isGeneralIncoherent_iff.mp hinc)
  rw [Complex.re_sum, Complex.zero_re] at hre
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm.trans hre
  rw [mul_comm Complex.I (θ j : ℂ), Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]

/-- From condition `(B)`, `∑_j sin(θ_j) = 0`. -/
theorem sum_sin_eq_zero_of_isGeneralIncoherent {N : ℕ} {θ : Fin N → ℝ}
    (hinc : IsGeneralIncoherent θ) :
    ∑ j : Fin N, Real.sin (θ j) = 0 := by
  have him := congrArg Complex.im (isGeneralIncoherent_iff.mp hinc)
  rw [Complex.im_sum, Complex.zero_im] at him
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm.trans him
  rw [mul_comm Complex.I (θ j : ℂ), Complex.exp_mul_I]
  simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]

/-- Condition `(B)` plus `∃ i₀ i₁, θ_{i₀} - θ_{i₁} ∉ πℤ` forces `3 ≤ N`. -/
theorem three_le_of_isGeneralIncoherent_of_not_pi_diff {N : ℕ} {θ : Fin N → ℝ}
    (hinc : IsGeneralIncoherent θ) (hnd : ∃ i₀ i₁ : Fin N, ∀ k : ℤ, θ i₀ - θ i₁ ≠ k * Real.pi) :
    3 ≤ N := by
  obtain ⟨i₀, i₁, hdiff⟩ := hnd
  have hne : i₀ ≠ i₁ := fun h ↦ hdiff 0 (by rw [h]; simp)
  have h2le : 2 ≤ N := by
    by_contra hlt; have hlt' : N ≤ 1 := by omega
    exact hne (Fin.ext (by omega))
  by_contra hlt3; have hN2 : N = 2 := by omega
  subst hN2
  have hsum := isGeneralIncoherent_iff.mp hinc; rw [Fin.sum_univ_two] at hsum
  have hexp : Complex.exp (Complex.I * (θ 0 : ℂ)) = -Complex.exp (Complex.I * (θ 1 : ℂ)) :=
    eq_neg_of_add_eq_zero_left hsum
  have hratio : Complex.exp (Complex.I * ((θ 0 - θ 1 - Real.pi : ℝ) : ℂ)) = 1 := by
    have harg : Complex.I * ((θ 0 - θ 1 - Real.pi : ℝ) : ℂ) =
        Complex.I * (θ 0 : ℂ) - Complex.I * (θ 1 : ℂ) - Complex.I * (Real.pi : ℂ) := by
      push_cast; ring
    rw [harg, Complex.exp_sub, Complex.exp_sub, hexp, mul_comm Complex.I (Real.pi : ℂ),
      Complex.exp_pi_mul_I]
    have hne0 : Complex.exp (Complex.I * (θ 1 : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hne0]
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hratio
  have him : θ 0 - θ 1 - Real.pi = (m : ℝ) * (2 * Real.pi) := by
    simpa [mul_comm] using congrArg Complex.im hm
  have h01 : θ 0 - θ 1 = ((2 * m + 1 : ℤ) : ℝ) * Real.pi := by push_cast; linarith
  fin_cases i₀ <;> fin_cases i₁
  · exact hne rfl
  · exact hdiff (2 * m + 1) h01
  · exact hdiff (-(2 * m + 1)) (by push_cast; linarith)
  · exact hne rfl

/-- Linear independence of `cosVec θ` and `sinVec θ` under `hnd`. -/
theorem linearIndependent_cosVec_sinVec {N : ℕ} {θ : Fin N → ℝ}
    (hnd : ∃ i₀ i₁ : Fin N, ∀ k : ℤ, θ i₀ - θ i₁ ≠ k * Real.pi) :
    LinearIndependent ℝ ![cosVec θ, sinVec θ] := by
  obtain ⟨i₀, i₁, hdiff⟩ := hnd
  have hsin_ne : Real.sin (θ i₀ - θ i₁) ≠ 0 := fun hs ↦ by
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs; exact hdiff k hk.symm
  rw [Fintype.linearIndependent_iff]; intro g hg
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin N) ↦ x i₀) hg
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin N) ↦ x i₁) hg
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, cosVec_apply, sinVec_apply, PiLp.zero_apply] at h0 h1
  have hdet : Real.sin (θ i₀) * Real.cos (θ i₁) - Real.cos (θ i₀) * Real.sin (θ i₁) =
      Real.sin (θ i₀ - θ i₁) := (Real.sin_sub (θ i₀) (θ i₁)).symm
  have hg0' : g 0 * Real.sin (θ i₀ - θ i₁) = 0 := by
    rw [← hdet]; linear_combination Real.sin (θ i₁) * (-h0) + Real.sin (θ i₀) * h1
  have hg1' : g 1 * Real.sin (θ i₀ - θ i₁) = 0 := by
    rw [← hdet]; linear_combination Real.cos (θ i₁) * h0 + Real.cos (θ i₀) * (-h1)
  have hg0 : g 0 = 0 := (mul_eq_zero.mp hg0').resolve_right hsin_ne
  have hg1 : g 1 = 0 := (mul_eq_zero.mp hg1').resolve_right hsin_ne
  intro j; fin_cases j <;> assumption

/-- Dimension of `span {cosVec θ, sinVec θ}` is `2` under `hnd`. -/
theorem finrank_span_cosVec_sinVec {N : ℕ} {θ : Fin N → ℝ}
    (hnd : ∃ i₀ i₁ : Fin N, ∀ k : ℤ, θ i₀ - θ i₁ ≠ k * Real.pi) :
    Module.finrank ℝ (Submodule.span ℝ {cosVec θ, sinVec θ}) = 2 := by
  have hrange : Set.range ![cosVec θ, sinVec θ] = {cosVec θ, sinVec θ} := by
    ext v; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨j, rfl⟩; fin_cases j <;> simp,
      by rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩]⟩
  rw [← hrange, finrank_span_eq_card (linearIndependent_cosVec_sinVec hnd), Fintype.card_fin]

/-- Rank-2 operator formula for `DV(θ)` at any general incoherent equilibrium `θ`. -/
theorem kuramotoJacobianCLM_of_isGeneralIncoherent (K : ℝ) {N : ℕ}
    {θ : EuclideanSpace ℝ (Fin N)} (hinc : IsGeneralIncoherent θ)
    (v : EuclideanSpace ℝ (Fin N)) :
    kuramotoJacobianCLM K N θ v =
      (K / N) • (⟪cosVec θ, v⟫ • cosVec θ + ⟪sinVec θ, v⟫ • sinVec θ) := by
  have hsc : ∑ j : Fin N, Real.cos (θ j) = 0 := sum_cos_eq_zero_of_isGeneralIncoherent hinc
  have hss : ∑ j : Fin N, Real.sin (θ j) = 0 := sum_sin_eq_zero_of_isGeneralIncoherent hinc
  ext i
  simp only [kuramotoJacobianCLM_apply, kuramotoJacobian_mulVec_apply, PiLp.smul_apply,
    PiLp.add_apply, smul_eq_mul, cosVec_apply, sinVec_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]
  congr 1
  have hexpand :
      (∑ j : Fin N, Real.cos (θ j - θ i) * (v j - v i)) =
        Real.cos (θ i) * (∑ j : Fin N, v j * Real.cos (θ j)) +
          Real.sin (θ i) * (∑ j : Fin N, v j * Real.sin (θ j)) -
          v i * (Real.cos (θ i) * (∑ j : Fin N, Real.cos (θ j)) +
            Real.sin (θ i) * (∑ j : Fin N, Real.sin (θ j))) := by
    simp only [Real.cos_sub, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexpand, hsc, hss]; ring

private lemma eigenspace_zero_of_rankTwo {K : ℝ} {N : ℕ}
    (T : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (u₁ u₂ : EuclideanSpace ℝ (Fin N)) (hKN : K / (N : ℝ) ≠ 0)
    (hli : LinearIndependent ℝ ![u₁, u₂])
    (hT : ∀ v, T v = (K / N) • (⟪u₁, v⟫ • u₁ + ⟪u₂, v⟫ • u₂)) :
    Module.End.eigenspace T.toLinearMap 0 = (Submodule.span ℝ {u₁, u₂})ᗮ := by
  ext v; rw [Module.End.mem_eigenspace_iff, Submodule.mem_orthogonal]
  simp only [ContinuousLinearMap.coe_coe, zero_smul, hT]
  constructor
  · intro hv u hu
    have hlin : ⟪u₁, v⟫ • u₁ + ⟪u₂, v⟫ • u₂ = 0 := (smul_eq_zero.mp hv).resolve_left hKN
    have hcoeff := Fintype.linearIndependent_iff.mp hli ![⟪u₁, v⟫, ⟪u₂, v⟫]
      (by simpa [Fin.sum_univ_two] using hlin)
    rw [Submodule.mem_span_pair] at hu; obtain ⟨a, b, rfl⟩ := hu
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    have h0 : ⟪u₁, v⟫ = 0 := hcoeff 0
    have h1 : ⟪u₂, v⟫ = 0 := hcoeff 1
    rw [h0, h1]; simp
  · intro hv
    have h0 : ⟪u₁, v⟫ = 0 := hv u₁ (Submodule.subset_span (Set.mem_insert _ _))
    have h1 : ⟪u₂, v⟫ = 0 :=
      hv u₂ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    simp [h0, h1]

/-- Prop. 0.2 (v), `λ₁ = 0`: zero eigenspace is `(span {cosVec θ, sinVec θ})ᗮ`. -/
theorem eigenspace_zero_of_isGeneralIncoherent {K : ℝ} (hK : 0 < K) {N : ℕ}
    {θ : EuclideanSpace ℝ (Fin N)} (hinc : IsGeneralIncoherent θ)
    (hnd : ∃ i₀ i₁ : Fin N, ∀ k : ℤ, θ i₀ - θ i₁ ≠ k * Real.pi) :
    Module.End.eigenspace (kuramotoJacobianCLM K N θ).toLinearMap 0 =
      (Submodule.span ℝ {cosVec θ, sinVec θ})ᗮ :=
  have h3 : 3 ≤ N := three_le_of_isGeneralIncoherent_of_not_pi_diff hinc hnd
  eigenspace_zero_of_rankTwo (kuramotoJacobianCLM K N θ) (cosVec θ) (sinVec θ)
    (div_ne_zero hK.ne' (Nat.cast_ne_zero.mpr (by omega))) (linearIndependent_cosVec_sinVec hnd)
    (kuramotoJacobianCLM_of_isGeneralIncoherent K hinc)

/-- Prop. 0.2 (v): zero eigenspace has dimension `N - 2`. -/
theorem finrank_eigenspace_zero_of_isGeneralIncoherent {K : ℝ} (hK : 0 < K) {N : ℕ}
    {θ : EuclideanSpace ℝ (Fin N)} (hinc : IsGeneralIncoherent θ)
    (hnd : ∃ i₀ i₁ : Fin N, ∀ k : ℤ, θ i₀ - θ i₁ ≠ k * Real.pi) :
    Module.finrank ℝ (Module.End.eigenspace (kuramotoJacobianCLM K N θ).toLinearMap 0) = N - 2 := by
  rw [eigenspace_zero_of_isGeneralIncoherent hK hinc hnd]
  have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {cosVec θ, sinVec θ})
  rw [finrank_span_cosVec_sinVec hnd, finrank_euclideanSpace_fin] at hadd; omega

private lemma gram_identities {N : ℕ} (θ : Fin N → ℝ) :
    ⟪cosVec θ, cosVec θ⟫ + ⟪sinVec θ, sinVec θ⟫ = (N : ℝ) ∧
      ⟪cosVec θ, cosVec θ⟫ - ⟪sinVec θ, sinVec θ⟫ =
        (∑ j : Fin N, Complex.exp (2 * Complex.I * (θ j : ℂ))).re ∧
      2 * ⟪cosVec θ, sinVec θ⟫ =
        (∑ j : Fin N, Complex.exp (2 * Complex.I * (θ j : ℂ))).im ∧
      ‖∑ j : Fin N, Complex.exp (2 * Complex.I * (θ j : ℂ))‖ ^ 2 =
        (⟪cosVec θ, cosVec θ⟫ - ⟪sinVec θ, sinVec θ⟫) ^ 2 + 4 * ⟪cosVec θ, sinVec θ⟫ ^ 2 := by
  have htr : ⟪cosVec θ, cosVec θ⟫ + ⟪sinVec θ, sinVec θ⟫ = (N : ℝ) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, cosVec_apply, sinVec_apply,
      ← Finset.sum_add_distrib]
    calc ∑ j : Fin N, (Real.cos (θ j) * Real.cos (θ j) + Real.sin (θ j) * Real.sin (θ j))
        = ∑ _j : Fin N, (1 : ℝ) := Finset.sum_congr rfl fun j _ ↦ by
            simpa only [sq] using Real.cos_sq_add_sin_sq (θ j)
      _ = (N : ℝ) := by simp
  have hre : ⟪cosVec θ, cosVec θ⟫ - ⟪sinVec θ, sinVec θ⟫ =
      (∑ j : Fin N, Complex.exp (2 * Complex.I * (θ j : ℂ))).re := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, cosVec_apply, sinVec_apply,
      ← Finset.sum_sub_distrib, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show 2 * Complex.I * (θ j : ℂ) = ((2 * θ j : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
      Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
      Real.cos_two_mul]
    have := Real.cos_sq_add_sin_sq (θ j); nlinarith
  have him : 2 * ⟪cosVec θ, sinVec θ⟫ =
      (∑ j : Fin N, Complex.exp (2 * Complex.I * (θ j : ℂ))).im := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, cosVec_apply, sinVec_apply,
      Finset.mul_sum, Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show 2 * Complex.I * (θ j : ℂ) = ((2 * θ j : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp only [Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, Complex.sin_ofReal_re,
      Complex.I_im, mul_one, Complex.sin_ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add,
      Real.sin_two_mul]
    ring
  have hnorm : ‖∑ j : Fin N, Complex.exp (2 * Complex.I * (θ j : ℂ))‖ ^ 2 =
      (⟪cosVec θ, cosVec θ⟫ - ⟪sinVec θ, sinVec θ⟫) ^ 2 + 4 * ⟪cosVec θ, sinVec θ⟫ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← hre, ← him]; ring
  exact ⟨htr, hre, him, hnorm⟩

/-- Strict bound `‖∑_j exp(2i θ_j)‖ < N` whenever `hnd` holds (Remark 0.1). -/
theorem norm_sum_cexp_two_lt {N : ℕ} {θ : Fin N → ℝ}
    (hnd : ∃ i₀ i₁ : Fin N, ∀ k : ℤ, θ i₀ - θ i₁ ≠ k * Real.pi) :
    ‖∑ j : Fin N, Complex.exp (2 * Complex.I * (θ j : ℂ))‖ < (N : ℝ) := by
  have hli := linearIndependent_cosVec_sinVec hnd
  have hc_ne : cosVec θ ≠ 0 := fun hc0 ↦ by
    have := Fintype.linearIndependent_iff.mp hli ![1, 0] (by simp [Fin.sum_univ_two, hc0]) 0
    simp at this
  have hcc_pos : 0 < ⟪cosVec θ, cosVec θ⟫ := real_inner_self_pos.mpr hc_ne
  let w : EuclideanSpace ℝ (Fin N) :=
    ⟪cosVec θ, cosVec θ⟫ • sinVec θ - ⟪cosVec θ, sinVec θ⟫ • cosVec θ
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    have hlin : (-⟪cosVec θ, sinVec θ⟫) • cosVec θ + ⟪cosVec θ, cosVec θ⟫ • sinVec θ = 0 := by
      dsimp [w] at hw0; rw [sub_eq_zero] at hw0; rw [neg_smul, ← hw0, neg_add_cancel]
    have h1 := Fintype.linearIndependent_iff.mp hli
      ![-⟪cosVec θ, sinVec θ⟫, ⟪cosVec θ, cosVec θ⟫] (by simpa [Fin.sum_univ_two] using hlin) 1
    simp only [Matrix.cons_val_one] at h1
    exact hcc_pos.ne' h1
  have hw_pos : 0 < ⟪w, w⟫ := real_inner_self_pos.mpr hw_ne
  have hww : ⟪w, w⟫ = ⟪cosVec θ, cosVec θ⟫ *
      (⟪cosVec θ, cosVec θ⟫ * ⟪sinVec θ, sinVec θ⟫ - ⟪cosVec θ, sinVec θ⟫ ^ 2) := by
    dsimp [w]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial,
      real_inner_comm (sinVec θ) (cosVec θ)]
    ring
  have hdet_pos : 0 < ⟪cosVec θ, cosVec θ⟫ * ⟪sinVec θ, sinVec θ⟫ -
      ⟪cosVec θ, sinVec θ⟫ ^ 2 := by nlinarith
  obtain ⟨htr, _, _, hnorm⟩ := gram_identities θ
  have hsq_lt : ‖∑ j : Fin N, Complex.exp (2 * Complex.I * (θ j : ℂ))‖ ^ 2 < (N : ℝ) ^ 2 := by
    nlinarith
  have hNpos : 0 < (N : ℝ) := by obtain ⟨i₀, _, _⟩ := hnd; exact Nat.cast_pos.mpr (Fin.pos i₀)
  nlinarith [norm_nonneg (∑ j : Fin N, Complex.exp (2 * Complex.I * (θ j : ℂ)))]

/-- Remark 0.1 strict lower bound: `0 < generalIncoherentEigNeg K N θ`. -/
theorem generalIncoherentEigNeg_pos {K : ℝ} (hK : 0 < K) {N : ℕ} {θ : Fin N → ℝ}
    (hnd : ∃ i₀ i₁ : Fin N, ∀ k : ℤ, θ i₀ - θ i₁ ≠ k * Real.pi) :
    0 < generalIncoherentEigNeg K N θ := by
  have hlt := norm_sum_cexp_two_lt hnd
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (norm_nonneg _) hlt
  rw [generalIncoherentEigNeg_def]
  have hfrac : (1 / (N : ℝ)) * ‖∑ j : Fin N, Complex.exp (2 * Complex.I * (θ j : ℂ))‖ < 1 := by
    rw [one_div, inv_mul_lt_iff₀ hNpos, mul_one]; exact hlt
  nlinarith

/-- Remark 0.1 strict upper bound: `generalIncoherentEigPos K N θ < K`. -/
theorem generalIncoherentEigPos_lt {K : ℝ} (hK : 0 < K) {N : ℕ} {θ : Fin N → ℝ}
    (hnd : ∃ i₀ i₁ : Fin N, ∀ k : ℤ, θ i₀ - θ i₁ ≠ k * Real.pi) :
    generalIncoherentEigPos K N θ < K := by
  have hlt := norm_sum_cexp_two_lt hnd
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (norm_nonneg _) hlt
  rw [generalIncoherentEigPos_def]
  have hfrac : (1 / (N : ℝ)) * ‖∑ j : Fin N, Complex.exp (2 * Complex.I * (θ j : ℂ))‖ < 1 := by
    rw [one_div, inv_mul_lt_iff₀ hNpos, mul_one]; exact hlt
  nlinarith

/-- Strict ordering `generalIncoherentEigNeg < generalIncoherentEigPos` when
`∑_j exp(2i θ_j) ≠ 0`. -/
theorem generalIncoherentEigNeg_lt_pos {K : ℝ} (hK : 0 < K) {N : ℕ} {θ : Fin N → ℝ}
    (hN : 0 < N) (hne : ∑ j : Fin N, Complex.exp (2 * Complex.I * (θ j : ℂ)) ≠ 0) :
    generalIncoherentEigNeg K N θ < generalIncoherentEigPos K N θ := by
  rw [generalIncoherentEigNeg_def, generalIncoherentEigPos_def]
  have hnorm_pos : 0 < ‖∑ j : Fin N, Complex.exp (2 * Complex.I * (θ j : ℂ))‖ :=
    norm_pos_iff.mpr hne
  have hterm : 0 < (1 / (N : ℝ)) * ‖∑ j : Fin N, Complex.exp (2 * Complex.I * (θ j : ℂ))‖ :=
    mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr hN)) hnorm_pos
  nlinarith

private lemma mem_eigenspace_nonzero_generalIncoherent_iff {K : ℝ} (_hK : 0 < K) {N : ℕ}
    {θ : EuclideanSpace ℝ (Fin N)} (hinc : IsGeneralIncoherent θ)
    (hnd : ∃ i₀ i₁ : Fin N, ∀ k : ℤ, θ i₀ - θ i₁ ≠ k * Real.pi)
    {μ : ℝ} (hμ : μ ≠ 0) (v : EuclideanSpace ℝ (Fin N)) :
    v ∈ Module.End.eigenspace (kuramotoJacobianCLM K N θ).toLinearMap μ ↔
      ∃ a b : ℝ, v = a • cosVec θ + b • sinVec θ ∧
        (K / N) * (⟪cosVec θ, cosVec θ⟫ * a + ⟪cosVec θ, sinVec θ⟫ * b) = μ * a ∧
        (K / N) * (⟪cosVec θ, sinVec θ⟫ * a + ⟪sinVec θ, sinVec θ⟫ * b) = μ * b := by
  have hli := linearIndependent_cosVec_sinVec hnd
  rw [Module.End.mem_eigenspace_iff]
  simp only [ContinuousLinearMap.coe_coe, kuramotoJacobianCLM_of_isGeneralIncoherent K hinc]
  have hinner : ∀ a b : ℝ,
      ⟪cosVec θ, a • cosVec θ + b • sinVec θ⟫ =
          ⟪cosVec θ, cosVec θ⟫ * a + ⟪cosVec θ, sinVec θ⟫ * b ∧
        ⟪sinVec θ, a • cosVec θ + b • sinVec θ⟫ =
          ⟪cosVec θ, sinVec θ⟫ * a + ⟪sinVec θ, sinVec θ⟫ * b := fun a b ↦ by
    constructor
    · rw [inner_add_right, inner_smul_right, inner_smul_right]; ring
    · rw [inner_add_right, inner_smul_right, inner_smul_right,
        real_inner_comm (sinVec θ) (cosVec θ)]
      ring
  constructor
  · intro hv
    have hv_span : v ∈ Submodule.span ℝ {cosVec θ, sinVec θ} := by
      have hv' : v = μ⁻¹ • ((K / N) • (⟪cosVec θ, v⟫ • cosVec θ + ⟪sinVec θ, v⟫ • sinVec θ)) := by
        rw [hv, inv_smul_smul₀ hμ]
      rw [hv']
      refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ ?_))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
      · exact Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hv_span
    obtain ⟨hc, hs⟩ := hinner a b
    rw [hc, hs] at hv
    have hzero : ((K / N) * (⟪cosVec θ, cosVec θ⟫ * a + ⟪cosVec θ, sinVec θ⟫ * b) - μ * a) •
          cosVec θ +
        ((K / N) * (⟪cosVec θ, sinVec θ⟫ * a + ⟪sinVec θ, sinVec θ⟫ * b) - μ * b) • sinVec θ =
          0 := by
      have hsub : (K / N) • ((⟪cosVec θ, cosVec θ⟫ * a + ⟪cosVec θ, sinVec θ⟫ * b) • cosVec θ +
            (⟪cosVec θ, sinVec θ⟫ * a + ⟪sinVec θ, sinVec θ⟫ * b) • sinVec θ) -
          μ • (a • cosVec θ + b • sinVec θ) = 0 := by rw [hv, sub_self]
      rw [← hsub]; module
    have hcoeff := Fintype.linearIndependent_iff.mp hli
      ![(K / N) * (⟪cosVec θ, cosVec θ⟫ * a + ⟪cosVec θ, sinVec θ⟫ * b) - μ * a,
        (K / N) * (⟪cosVec θ, sinVec θ⟫ * a + ⟪sinVec θ, sinVec θ⟫ * b) - μ * b]
      (by simpa [Fin.sum_univ_two] using hzero)
    exact ⟨a, b, rfl, sub_eq_zero.mp (hcoeff 0), sub_eq_zero.mp (hcoeff 1)⟩
  · rintro ⟨a, b, rfl, h1, h2⟩
    obtain ⟨hc, hs⟩ := hinner a b
    rw [hc, hs, smul_add, smul_smul, smul_smul, h1, h2, ← smul_smul, ← smul_smul, ← smul_add]

private lemma finrank_eigenspace_rank1_gram {K : ℝ} (hK : 0 < K) {N : ℕ}
    {θ : EuclideanSpace ℝ (Fin N)} (hinc : IsGeneralIncoherent θ)
    (hnd : ∃ i₀ i₁ : Fin N, ∀ k : ℤ, θ i₀ - θ i₁ ≠ k * Real.pi)
    {μ p q : ℝ} (hμ_pos : 0 < μ) (hKN : K / (N : ℝ) ≠ 0)
    (hμν : μ = (K / N) * (⟪cosVec θ, cosVec θ⟫ - p))
    (hpq_ne : p + q ≠ 0) (hpq_mul : p * q = ⟪cosVec θ, sinVec θ⟫ ^ 2)
    (hDν : ⟪sinVec θ, sinVec θ⟫ - (⟪cosVec θ, cosVec θ⟫ - p) = q) :
    Module.finrank ℝ (Module.End.eigenspace (kuramotoJacobianCLM K N θ).toLinearMap μ) = 1 := by
  set A := ⟪cosVec θ, cosVec θ⟫; set B := ⟪cosVec θ, sinVec θ⟫; set D := ⟪sinVec θ, sinVec θ⟫
  set ν := A - p
  have hli := linearIndependent_cosVec_sinVec hnd
  let v₀ : EuclideanSpace ℝ (Fin N) :=
    if q ≠ 0 then q • cosVec θ - B • sinVec θ else (p + q) • sinVec θ
  have hv₀_ne : v₀ ≠ 0 := by
    dsimp [v₀]; by_cases hq : q ≠ 0
    · rw [ite_eq_left hq]; intro h0
      have hlin : q • cosVec θ + (-B) • sinVec θ = 0 := by rw [neg_smul, ← sub_eq_add_neg]; exact h0
      have hc := Fintype.linearIndependent_iff.mp hli ![q, -B]
        (by simpa [Fin.sum_univ_two] using hlin) 0
      exact hq hc
    · rw [ite_eq_right hq]; intro h0
      have h1 := Fintype.linearIndependent_iff.mp hli ![0, p + q]
        (by simpa [Fin.sum_univ_two] using h0) 1
      exact hpq_ne h1
  have heq : Module.End.eigenspace (kuramotoJacobianCLM K N θ).toLinearMap μ =
      Submodule.span ℝ {v₀} := by
    ext v
    rw [mem_eigenspace_nonzero_generalIncoherent_iff hK hinc hnd hμ_pos.ne' v,
      Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, b, rfl, h1, h2⟩; rw [hμν] at h1 h2
      have he1 : p * a + B * b = 0 := by
        have h1' : (K / N) * (A * a + B * b) = (K / N) * (ν * a) := by rw [h1]; ring
        have := mul_left_cancel₀ hKN h1'; linarith
      have he2 : B * a + q * b = 0 := by
        have h2' : (K / N) * (B * a + D * b) = (K / N) * (ν * b) := by rw [h2]; ring
        have h2'' := mul_left_cancel₀ hKN h2'
        linear_combination h2'' - b * hDν
      dsimp [v₀]
      by_cases hq : q ≠ 0
      · rw [ite_eq_left hq]; refine ⟨a / q, ?_⟩
        have hb : -(a / q * B) = b := by field_simp [hq]; linarith
        rw [smul_sub, smul_smul, smul_smul, div_mul_cancel₀ a hq, sub_eq_add_neg, ← neg_smul, hb]
      · rw [ite_eq_right hq]; have hq0 : q = 0 := not_ne_iff.mp hq
        have hB0 : B = 0 := sq_eq_zero_iff.mp (by rw [← hpq_mul, hq0, mul_zero])
        have ha0 : a = 0 := (mul_eq_zero.mp (by
          rw [hq0, add_zero]; rw [hB0, zero_mul, add_zero] at he1; exact he1 :
            (p + q) * a = 0)).resolve_left hpq_ne
        refine ⟨b / (p + q), ?_⟩
        rw [ha0, zero_smul, zero_add, smul_smul, div_mul_cancel₀ b hpq_ne]
    · rintro ⟨t, rfl⟩; dsimp [v₀]
      by_cases hq : q ≠ 0
      · rw [ite_eq_left hq]
        refine ⟨t * q, -(t * B), by rw [smul_sub, smul_smul, smul_smul, sub_eq_add_neg,
          ← neg_smul], ?_, ?_⟩
        · rw [hμν]; change (K / N) * (A * (t * q) + B * -(t * B)) = (K / N * ν) * (t * q)
          have h : A * (t * q) + B * -(t * B) = ν * (t * q) := by
            have : ν = A - p := rfl; rw [this]; linear_combination t * hpq_mul
          rw [h, mul_assoc]
        · rw [hμν]; change (K / N) * (B * (t * q) + D * -(t * B)) = (K / N * ν) * -(t * B)
          have h : B * (t * q) + D * -(t * B) = ν * -(t * B) := by
            have : D - ν = q := hDν; linear_combination -(B * t) * this
          rw [h, mul_assoc]
      · rw [ite_eq_right hq]; have hq0 : q = 0 := not_ne_iff.mp hq
        have hB0 : B = 0 := sq_eq_zero_iff.mp (by rw [← hpq_mul, hq0, mul_zero])
        refine ⟨0, t * (p + q), by rw [zero_smul, zero_add, smul_smul], ?_, ?_⟩
        · rw [hμν]; change (K / N) * (A * 0 + B * (t * (p + q))) = (K / N * ν) * 0
          simp [hB0]
        · rw [hμν]
          change (K / N) * (B * 0 + D * (t * (p + q))) = (K / N * ν) * (t * (p + q))
          have hD : D = ν := by linarith
          rw [hB0, hD]; ring
  rw [heq, finrank_span_singleton hv₀_ne]

/-- Case A (`∑_j exp(2i θ_j) ≠ 0`): `generalIncoherentEigPos` has a 1-dimensional eigenspace. -/
theorem eigenspace_pos_finrank_of_sum_ne_zero {K : ℝ} (hK : 0 < K) {N : ℕ}
    {θ : EuclideanSpace ℝ (Fin N)} (hinc : IsGeneralIncoherent θ)
    (hnd : ∃ i₀ i₁ : Fin N, ∀ k : ℤ, θ i₀ - θ i₁ ≠ k * Real.pi)
    (hne : ∑ j : Fin N, Complex.exp (2 * Complex.I * (θ j : ℂ)) ≠ 0) :
    Module.finrank ℝ (Module.End.eigenspace (kuramotoJacobianCLM K N θ).toLinearMap
      (generalIncoherentEigPos K N θ)) = 1 := by
  have h3 : 3 ≤ N := three_le_of_isGeneralIncoherent_of_not_pi_diff hinc hnd
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨htr, _, _, hnorm⟩ := gram_identities θ
  set A := ⟪cosVec θ, cosVec θ⟫; set D := ⟪sinVec θ, sinVec θ⟫
  set r := ‖∑ j : Fin N, Complex.exp (2 * Complex.I * (θ j : ℂ))‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hne
  have hμν : generalIncoherentEigPos K N θ = (K / N) * (A - ((A - D) - r) / 2) := by
    rw [generalIncoherentEigPos_def]; dsimp [r]; field_simp [hN0]; linarith
  exact finrank_eigenspace_rank1_gram (p := ((A - D) - r) / 2) (q := (-(A - D) - r) / 2)
    hK hinc hnd
    (lt_trans (generalIncoherentEigNeg_pos hK hnd)
      (generalIncoherentEigNeg_lt_pos hK (by omega) hne))
    (div_ne_zero hK.ne' hN0) hμν (by linarith) (by linear_combination hnorm / 4) (by ring)

/-- Case A (`∑_j exp(2i θ_j) ≠ 0`): `generalIncoherentEigNeg` has a 1-dimensional eigenspace. -/
theorem eigenspace_neg_finrank_of_sum_ne_zero {K : ℝ} (hK : 0 < K) {N : ℕ}
    {θ : EuclideanSpace ℝ (Fin N)} (hinc : IsGeneralIncoherent θ)
    (hnd : ∃ i₀ i₁ : Fin N, ∀ k : ℤ, θ i₀ - θ i₁ ≠ k * Real.pi)
    (hne : ∑ j : Fin N, Complex.exp (2 * Complex.I * (θ j : ℂ)) ≠ 0) :
    Module.finrank ℝ (Module.End.eigenspace (kuramotoJacobianCLM K N θ).toLinearMap
      (generalIncoherentEigNeg K N θ)) = 1 := by
  have h3 : 3 ≤ N := three_le_of_isGeneralIncoherent_of_not_pi_diff hinc hnd
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨htr, _, _, hnorm⟩ := gram_identities θ
  set A := ⟪cosVec θ, cosVec θ⟫; set D := ⟪sinVec θ, sinVec θ⟫
  set r := ‖∑ j : Fin N, Complex.exp (2 * Complex.I * (θ j : ℂ))‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hne
  have hμν : generalIncoherentEigNeg K N θ = (K / N) * (A - ((A - D) + r) / 2) := by
    rw [generalIncoherentEigNeg_def]; dsimp [r]; field_simp [hN0]; linarith
  exact finrank_eigenspace_rank1_gram (p := ((A - D) + r) / 2) (q := (-(A - D) + r) / 2)
    hK hinc hnd (generalIncoherentEigNeg_pos hK hnd)
    (div_ne_zero hK.ne' hN0) hμν (by linarith) (by linear_combination hnorm / 4) (by ring)

/-- Case A (`∑_j exp(2i θ_j) ≠ 0`): the two 1-dimensional eigenspaces span
`span {cosVec θ, sinVec θ}`. -/
theorem eigenspace_sup_of_sum_ne_zero {K : ℝ} (hK : 0 < K) {N : ℕ}
    {θ : EuclideanSpace ℝ (Fin N)} (hinc : IsGeneralIncoherent θ)
    (hnd : ∃ i₀ i₁ : Fin N, ∀ k : ℤ, θ i₀ - θ i₁ ≠ k * Real.pi)
    (hne : ∑ j : Fin N, Complex.exp (2 * Complex.I * (θ j : ℂ)) ≠ 0) :
    Module.End.eigenspace (kuramotoJacobianCLM K N θ).toLinearMap
        (generalIncoherentEigPos K N θ) ⊔
      Module.End.eigenspace (kuramotoJacobianCLM K N θ).toLinearMap
        (generalIncoherentEigNeg K N θ) =
      Submodule.span ℝ {cosVec θ, sinVec θ} := by
  have h3 : 3 ≤ N := three_le_of_isGeneralIncoherent_of_not_pi_diff hinc hnd
  have hlt := generalIncoherentEigNeg_lt_pos hK (by omega) hne
  have hneg_pos := generalIncoherentEigNeg_pos hK hnd
  have hle_pos : Module.End.eigenspace (kuramotoJacobianCLM K N θ).toLinearMap
      (generalIncoherentEigPos K N θ) ≤ Submodule.span ℝ {cosVec θ, sinVec θ} := fun v hv ↦ by
    obtain ⟨a, b, rfl, _, _⟩ := (mem_eigenspace_nonzero_generalIncoherent_iff hK hinc hnd
      (lt_trans hneg_pos hlt).ne' v).mp hv
    exact Submodule.mem_span_pair.mpr ⟨a, b, rfl⟩
  have hle_neg : Module.End.eigenspace (kuramotoJacobianCLM K N θ).toLinearMap
      (generalIncoherentEigNeg K N θ) ≤ Submodule.span ℝ {cosVec θ, sinVec θ} := fun v hv ↦ by
    obtain ⟨a, b, rfl, _, _⟩ := (mem_eigenspace_nonzero_generalIncoherent_iff hK hinc hnd
      hneg_pos.ne' v).mp hv
    exact Submodule.mem_span_pair.mpr ⟨a, b, rfl⟩
  have hdisj : Disjoint
      (Module.End.eigenspace (kuramotoJacobianCLM K N θ).toLinearMap
        (generalIncoherentEigPos K N θ))
      (Module.End.eigenspace (kuramotoJacobianCLM K N θ).toLinearMap
        (generalIncoherentEigNeg K N θ)) := by
    rw [Submodule.disjoint_def]; intro v hv1 hv2
    rw [Module.End.mem_eigenspace_iff] at hv1 hv2
    have hsub : (generalIncoherentEigPos K N θ - generalIncoherentEigNeg K N θ) • v = 0 := by
      rw [sub_smul, ← hv1, ← hv2, sub_self]
    exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hlt.ne')
  refine Submodule.eq_of_le_of_finrank_eq (sup_le hle_pos hle_neg) ?_
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (Module.End.eigenspace (kuramotoJacobianCLM K N θ).toLinearMap (generalIncoherentEigPos K N θ))
    (Module.End.eigenspace (kuramotoJacobianCLM K N θ).toLinearMap (generalIncoherentEigNeg K N θ))
  have hinf0 : Module.finrank ℝ ↥(Module.End.eigenspace (kuramotoJacobianCLM K N θ).toLinearMap
      (generalIncoherentEigPos K N θ) ⊓ Module.End.eigenspace
      (kuramotoJacobianCLM K N θ).toLinearMap (generalIncoherentEigNeg K N θ)) = 0 := by
    rw [hdisj.eq_bot, finrank_bot]
  rw [hinf0, add_zero, eigenspace_pos_finrank_of_sum_ne_zero hK hinc hnd hne,
    eigenspace_neg_finrank_of_sum_ne_zero hK hinc hnd hne] at hsum
  rw [hsum, finrank_span_cosVec_sinVec hnd]

/-- Case B (`∑_j exp(2i θ_j) = 0`): both eigenvalues coincide at `K / 2`. -/
theorem generalIncoherentEig_eq_half_of_sum_eq_zero (K : ℝ) {N : ℕ} {θ : Fin N → ℝ}
    (hz : ∑ j : Fin N, Complex.exp (2 * Complex.I * (θ j : ℂ)) = 0) :
    generalIncoherentEigPos K N θ = K / 2 ∧ generalIncoherentEigNeg K N θ = K / 2 := by
  simp [generalIncoherentEigPos_def, generalIncoherentEigNeg_def, hz]

/-- Case B (`∑_j exp(2i θ_j) = 0`): the eigenspace of `K / 2` is `span {cosVec θ, sinVec θ}`. -/
theorem eigenspace_half_of_sum_eq_zero {K : ℝ} (hK : 0 < K) {N : ℕ}
    {θ : EuclideanSpace ℝ (Fin N)} (hinc : IsGeneralIncoherent θ)
    (hnd : ∃ i₀ i₁ : Fin N, ∀ k : ℤ, θ i₀ - θ i₁ ≠ k * Real.pi)
    (hz : ∑ j : Fin N, Complex.exp (2 * Complex.I * (θ j : ℂ)) = 0) :
    Module.End.eigenspace (kuramotoJacobianCLM K N θ).toLinearMap (K / 2) =
      Submodule.span ℝ {cosVec θ, sinVec θ} := by
  have h3 : 3 ≤ N := three_le_of_isGeneralIncoherent_of_not_pi_diff hinc hnd
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨htr, hre, him, _⟩ := gram_identities θ
  rw [hz, Complex.zero_re] at hre; rw [hz, Complex.zero_im] at him
  have hA : ⟪cosVec θ, cosVec θ⟫ = (N : ℝ) / 2 := by linarith
  have hD : ⟪sinVec θ, sinVec θ⟫ = (N : ℝ) / 2 := by linarith
  have hB : ⟪cosVec θ, sinVec θ⟫ = 0 := by linarith
  ext v
  rw [mem_eigenspace_nonzero_generalIncoherent_iff hK hinc hnd (by positivity) v,
    Submodule.mem_span_pair]
  simp only [hA, hD, hB, zero_mul, add_zero, zero_add]
  have hcancel : ∀ t : ℝ, (K / N) * ((N : ℝ) / 2 * t) = K / 2 * t := fun t ↦ by field_simp [hN0]
  simp only [hcancel, and_self, and_true]
  exact ⟨fun ⟨a, b, h⟩ ↦ ⟨a, b, h.symm⟩, fun ⟨a, b, h⟩ ↦ ⟨a, b, h.symm⟩⟩

/-- Case B (`∑_j exp(2i θ_j) = 0`): the eigenspace of `K / 2` has dimension `2`. -/
theorem finrank_eigenspace_half_of_sum_eq_zero {K : ℝ} (hK : 0 < K) {N : ℕ}
    {θ : EuclideanSpace ℝ (Fin N)} (hinc : IsGeneralIncoherent θ)
    (hnd : ∃ i₀ i₁ : Fin N, ∀ k : ℤ, θ i₀ - θ i₁ ≠ k * Real.pi)
    (hz : ∑ j : Fin N, Complex.exp (2 * Complex.I * (θ j : ℂ)) = 0) :
    Module.finrank ℝ (Module.End.eigenspace (kuramotoJacobianCLM K N θ).toLinearMap (K / 2)) = 2 :=
  by rw [eigenspace_half_of_sum_eq_zero hK hinc hnd hz, finrank_span_cosVec_sinVec hnd]

/-- Complete spectrum characterization for a general incoherent equilibrium (`Prop. 0.2 (v)`). -/
theorem hasEigenvalue_of_isGeneralIncoherent_iff {K : ℝ} (hK : 0 < K) {N : ℕ}
    {θ : EuclideanSpace ℝ (Fin N)} (hinc : IsGeneralIncoherent θ)
    (hnd : ∃ i₀ i₁ : Fin N, ∀ k : ℤ, θ i₀ - θ i₁ ≠ k * Real.pi) (μ : ℝ) :
    Module.End.HasEigenvalue (kuramotoJacobianCLM K N θ).toLinearMap μ ↔
      (2 < N ∧ μ = 0) ∨ μ = generalIncoherentEigPos K N θ ∨ μ = generalIncoherentEigNeg K N θ := by
  have h3 : 3 ≤ N := three_le_of_isGeneralIncoherent_of_not_pi_diff hinc hnd
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hKN : K / (N : ℝ) ≠ 0 := div_ne_zero hK.ne' hN0
  constructor
  · intro hμ
    by_cases hμ0 : μ = 0
    · exact Or.inl ⟨by omega, hμ0⟩
    · right; rw [Module.End.hasEigenvalue_iff] at hμ
      obtain ⟨v, hv, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
      obtain ⟨a, b, rfl, h1, h2⟩ :=
        (mem_eigenspace_nonzero_generalIncoherent_iff hK hinc hnd hμ0 v).mp hv
      have hab : a ≠ 0 ∨ b ≠ 0 := by by_contra h; push Not at h; exact hv_ne (by simp [h.1, h.2])
      obtain ⟨htr, _, _, hnorm⟩ := gram_identities θ
      set A := ⟪cosVec θ, cosVec θ⟫; set B := ⟪cosVec θ, sinVec θ⟫; set D := ⟪sinVec θ, sinVec θ⟫
      set r := ‖∑ j : Fin N, Complex.exp (2 * Complex.I * (θ j : ℂ))‖
      set ν := (N : ℝ) * μ / K
      have hμν : μ = (K / N) * ν := by dsimp [ν]; field_simp [hK.ne', hN0]
      rw [hμν] at h1 h2
      have he1 : (A - ν) * a + B * b = 0 := by
        have h1' : (K / N) * (A * a + B * b) = (K / N) * (ν * a) := by rw [h1]; ring
        have := mul_left_cancel₀ hKN h1'; linarith
      have he2 : B * a + (D - ν) * b = 0 := by
        have h2' : (K / N) * (B * a + D * b) = (K / N) * (ν * b) := by rw [h2]; ring
        have := mul_left_cancel₀ hKN h2'; linarith
      have hdet : (A - ν) * (D - ν) - B ^ 2 = 0 := by
        rcases hab with ha | hb
        · exact (mul_eq_zero.mp (by linear_combination (D - ν) * he1 - B * he2 :
            ((A - ν) * (D - ν) - B ^ 2) * a = 0)).resolve_right ha
        · exact (mul_eq_zero.mp (by linear_combination -B * he1 + (A - ν) * he2 :
            ((A - ν) * (D - ν) - B ^ 2) * b = 0)).resolve_right hb
      have hfac : (ν - ((N : ℝ) + r) / 2) * (ν - ((N : ℝ) - r) / 2) = 0 := by
        have hAD : (A - ν) * (D - ν) = (ν - (N : ℝ) / 2) ^ 2 - ((A - D) / 2) ^ 2 := by
          have hA2 : A - ν = ((A - D) / 2) - (ν - (N : ℝ) / 2) := by linarith
          have hD2 : D - ν = -((A - D) / 2) - (ν - (N : ℝ) / 2) := by linarith
          rw [hA2, hD2]; ring
        rw [hAD] at hdet; nlinarith
      rcases mul_eq_zero.mp hfac with hpos | hneg
      · left; rw [generalIncoherentEigPos_def, hμν, sub_eq_zero.mp hpos]; dsimp [r]
        field_simp [hN0]
      · right; rw [generalIncoherentEigNeg_def, hμν, sub_eq_zero.mp hneg]; dsimp [r]
        field_simp [hN0]
  · rintro (⟨_, h0⟩ | hpos | hneg)
    · rw [h0]; exact hasEigenvalue_of_finrank_pos _ 0
        (by rw [finrank_eigenspace_zero_of_isGeneralIncoherent hK hinc hnd]; omega)
    · rw [hpos]; by_cases hz : ∑ j : Fin N, Complex.exp (2 * Complex.I * (θ j : ℂ)) = 0
      · rw [(generalIncoherentEig_eq_half_of_sum_eq_zero K hz).1]
        exact hasEigenvalue_of_finrank_pos _ (K / 2)
          (by rw [finrank_eigenspace_half_of_sum_eq_zero hK hinc hnd hz]; omega)
      · exact hasEigenvalue_of_finrank_pos _ (generalIncoherentEigPos K N θ)
          (by rw [eigenspace_pos_finrank_of_sum_ne_zero hK hinc hnd hz]; omega)
    · rw [hneg]; by_cases hz : ∑ j : Fin N, Complex.exp (2 * Complex.I * (θ j : ℂ)) = 0
      · rw [(generalIncoherentEig_eq_half_of_sum_eq_zero K hz).2]
        exact hasEigenvalue_of_finrank_pos _ (K / 2)
          (by rw [finrank_eigenspace_half_of_sum_eq_zero hK hinc hnd hz]; omega)
      · exact hasEigenvalue_of_finrank_pos _ (generalIncoherentEigNeg K N θ)
          (by rw [eigenspace_neg_finrank_of_sum_ne_zero hK hinc hnd hz]; omega)

/-- For every `3 ≤ N`, `incoherentEquilibrium N q` satisfies `∃ i₀ i₁, ∀ k, θ i₀ - θ i₁ ≠ k π`. -/
theorem exists_not_pi_diff_incoherentEquilibrium {N : ℕ} (hN : 3 ≤ N) (q : ℝ) :
    ∃ i₀ i₁ : Fin N, ∀ k : ℤ,
      incoherentEquilibrium N q i₀ - incoherentEquilibrium N q i₁ ≠ k * Real.pi := by
  refine ⟨⟨1, by omega⟩, ⟨0, by omega⟩, fun k hk ↦ ?_⟩
  simp only [incoherentEquilibrium_apply, Nat.cast_one, Nat.cast_zero] at hk
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiff : Real.pi * ((2 * 1 + 1 - (N : ℝ)) / N) + q -
      (Real.pi * ((2 * 0 + 1 - (N : ℝ)) / N) + q) = 2 * Real.pi / N := by field_simp [hN0]; ring
  rw [hdiff] at hk
  have hkN : (k : ℝ) * (N : ℝ) = 2 := by
    have : 2 * Real.pi = (k : ℝ) * Real.pi * N := (div_eq_iff hN0).mp hk
    nlinarith [Real.pi_pos]
  have hki : k * (N : ℤ) = 2 := by exact_mod_cast hkN
  have hle : (N : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) ⟨k, by rw [mul_comm]; exact hki.symm⟩
  omega

/-- Counterexample for `Prop. 0.2 (v)`: at `N = 3, K = 1`,
`θ = incoherentEquilibrium 3 0`, both hypotheses hold yet `finrank (eigenspace (K/2)) = 2 ≠ 1`. -/
theorem counterexample_prop_spectral_v_dim_two :
    IsGeneralIncoherent (incoherentEquilibrium 3 0) ∧
      (∃ i₀ i₁ : Fin 3, ∀ k : ℤ,
        incoherentEquilibrium 3 0 i₀ - incoherentEquilibrium 3 0 i₁ ≠ k * Real.pi) ∧
      Module.finrank ℝ (Module.End.eigenspace
        (kuramotoJacobianCLM 1 3 (incoherentEquilibrium 3 0)).toLinearMap
        (generalIncoherentEigPos 1 3 (incoherentEquilibrium 3 0))) = 2 := by
  have hinc : IsGeneralIncoherent (incoherentEquilibrium 3 0) :=
    isGeneralIncoherent_incoherentEquilibrium (by decide) 0
  have hnd := exists_not_pi_diff_incoherentEquilibrium (N := 3) (by decide) 0
  have hz := sum_cexp_two_incoherentEquilibrium (N := 3) (by decide) 0
  refine ⟨hinc, hnd, ?_⟩
  rw [(generalIncoherentEig_eq_half_of_sum_eq_zero 1 hz).1]
  exact finrank_eigenspace_half_of_sum_eq_zero (by norm_num) hinc hnd hz

end GeneralIncoherentSpectrum

/-! ### 2. Remark 0.1 & Appendix B: Circulant Proof for the Incoherent Equilibrium -/

section RemarkAndAppendixB

/-- Remark 0.1: at `incoherentEquilibrium N q` (`3 ≤ N`), `λ₂ = K / 2`. -/
theorem generalIncoherentEigPos_incoherentEquilibrium (K : ℝ) {N : ℕ} (hN : 3 ≤ N) (q : ℝ) :
    generalIncoherentEigPos K N (incoherentEquilibrium N q) = K / 2 :=
  (generalIncoherentEig_eq_half_of_sum_eq_zero K (sum_cexp_two_incoherentEquilibrium hN q)).1

/-- Remark 0.1: at `incoherentEquilibrium N q` (`3 ≤ N`), `λ₃ = K / 2`. -/
theorem generalIncoherentEigNeg_incoherentEquilibrium (K : ℝ) {N : ℕ} (hN : 3 ≤ N) (q : ℝ) :
    generalIncoherentEigNeg K N (incoherentEquilibrium N q) = K / 2 :=
  (generalIncoherentEig_eq_half_of_sum_eq_zero K (sum_cexp_two_incoherentEquilibrium hN q)).2

/-- Rotation invariance of `span {cosVec (θ^N_q), sinVec (θ^N_q)}` (Remark 0.1). -/
theorem span_cosVec_sinVec_incoherentEquilibrium (N : ℕ) (q : ℝ) :
    Submodule.span ℝ {cosVec (incoherentEquilibrium N q), sinVec (incoherentEquilibrium N q)} =
      Submodule.span ℝ {harmonicSinVec N, harmonicCosVec N} := by
  let α : ℝ := Real.pi * ((1 - (N : ℝ)) / N) + q
  have hangle :
      ∀ i : Fin N, incoherentEquilibrium N q i = 2 * Real.pi * (i : ℝ) / N + α := fun i ↦ by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
    simp only [incoherentEquilibrium_apply, α]; field_simp [hN0]; ring
  have hcos_eq : cosVec (incoherentEquilibrium N q) =
      Real.cos α • harmonicCosVec N - Real.sin α • harmonicSinVec N := by
    ext i; simp only [cosVec_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      harmonicCosVec_apply, harmonicSinVec_apply, hangle i, Real.cos_add]; ring
  have hsin_eq : sinVec (incoherentEquilibrium N q) =
      Real.sin α • harmonicCosVec N + Real.cos α • harmonicSinVec N := by
    ext i; simp only [sinVec_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      harmonicCosVec_apply, harmonicSinVec_apply, hangle i, Real.sin_add]; ring
  have hcs2 : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  have hhc : harmonicCosVec N = Real.cos α • cosVec (incoherentEquilibrium N q) +
      Real.sin α • sinVec (incoherentEquilibrium N q) := by
    rw [hcos_eq, hsin_eq]; symm
    calc Real.cos α • (Real.cos α • harmonicCosVec N - Real.sin α • harmonicSinVec N) +
          Real.sin α • (Real.sin α • harmonicCosVec N + Real.cos α • harmonicSinVec N)
        = (Real.cos α ^ 2 + Real.sin α ^ 2) • harmonicCosVec N := by module
      _ = harmonicCosVec N := by rw [hcs2, one_smul]
  have hhs : harmonicSinVec N = (-Real.sin α) • cosVec (incoherentEquilibrium N q) +
      Real.cos α • sinVec (incoherentEquilibrium N q) := by
    rw [hcos_eq, hsin_eq]; symm
    calc (-Real.sin α) • (Real.cos α • harmonicCosVec N - Real.sin α • harmonicSinVec N) +
          Real.cos α • (Real.sin α • harmonicCosVec N + Real.cos α • harmonicSinVec N)
        = (Real.cos α ^ 2 + Real.sin α ^ 2) • harmonicSinVec N := by module
      _ = harmonicSinVec N := by rw [hcs2, one_smul]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro x (rfl | rfl)
    · rw [hcos_eq, sub_eq_add_neg, ← neg_smul, add_comm]
      exact Submodule.mem_span_pair.mpr ⟨-Real.sin α, Real.cos α, rfl⟩
    · rw [hsin_eq, add_comm]; exact Submodule.mem_span_pair.mpr ⟨Real.cos α, Real.sin α, rfl⟩
  · rintro x (rfl | rfl)
    · rw [hhs]; exact Submodule.mem_span_pair.mpr ⟨-Real.sin α, Real.cos α, rfl⟩
    · rw [hhc]; exact Submodule.mem_span_pair.mpr ⟨Real.cos α, Real.sin α, rfl⟩

/-- Remark 0.1 exact unstable eigenspace formula for `θ^N_q` (`3 ≤ N`). -/
theorem eigenspace_half_incoherentEquilibrium {K : ℝ} (hK : 0 < K) {N : ℕ} (hN : 3 ≤ N) (q : ℝ) :
    Module.End.eigenspace (kuramotoJacobianCLM K N (incoherentEquilibrium N q)).toLinearMap
        (K / 2) =
      Submodule.span ℝ {harmonicSinVec N, harmonicCosVec N} := by
  rw [eigenspace_half_of_sum_eq_zero hK (isGeneralIncoherent_incoherentEquilibrium (by omega) q)
    (exists_not_pi_diff_incoherentEquilibrium hN q) (sum_cexp_two_incoherentEquilibrium hN q),
    span_cosVec_sinVec_incoherentEquilibrium]

/-- Appendix B circulant entry formula for `DV(θ^N_q)`. -/
theorem kuramotoJacobian_incoherentEquilibrium_apply (K : ℝ) {N : ℕ} (hN : 2 ≤ N) (q : ℝ)
    (i j : Fin N) :
    kuramotoJacobian K N (incoherentEquilibrium N q) i j =
      (K / N) * Real.cos (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / N) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiff : ∀ a b : Fin N, incoherentEquilibrium N q a - incoherentEquilibrium N q b =
      2 * Real.pi * ((a : ℝ) - (b : ℝ)) / N := fun a b ↦ by
    simp only [incoherentEquilibrium_apply]; field_simp [hN0]; ring
  by_cases hij : i = j
  · subst hij; rw [kuramotoJacobian_apply_diag]
    simp only [sub_self, mul_zero, zero_div, Real.cos_zero]
    congr 1
    have hinc := isGeneralIncoherent_incoherentEquilibrium hN q
    have hfull : (∑ k : Fin N,
        Real.cos (incoherentEquilibrium N q k - incoherentEquilibrium N q i)) = 0 := by
      simp only [Real.cos_sub, Finset.sum_add_distrib, ← Finset.sum_mul,
        sum_cos_eq_zero_of_isGeneralIncoherent hinc, sum_sin_eq_zero_of_isGeneralIncoherent hinc,
        zero_mul, add_zero]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hfull
    simp only [sub_self, Real.cos_zero] at hfull; linarith
  · rw [kuramotoJacobian_apply_ne K N _ hij, hdiff j i]

private lemma sum_cexp_two_pi_mul_div_eq {N : ℕ} (hN : 0 < N) (m : ℤ) :
    (∑ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j : ℂ) / (N : ℂ))) =
      if (N : ℤ) ∣ m then (N : ℂ) else 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hN0c : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  split_ifs with hdvd
  · obtain ⟨r, rfl⟩ := hdvd
    calc ∑ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * ((N * r : ℤ) : ℂ) * (j : ℂ) / N)
        = ∑ _j : Fin N, (1 : ℂ) := Finset.sum_congr rfl fun j _ ↦ by
            have harg : 2 * Real.pi * Complex.I * ((N * r : ℤ) : ℂ) * (j : ℂ) / (N : ℂ) =
                ((r * (j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
              push_cast; field_simp [hN0c]
            rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      _ = (N : ℂ) := by simp
  · let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ))
    have hζ1 : ζ ≠ 1 := fun h ↦ by
      obtain ⟨r, hr⟩ := Complex.exp_eq_one_iff.mp h
      have him : 2 * Real.pi * (m : ℝ) / N = (r : ℝ) * (2 * Real.pi) := by
        have := congrArg Complex.im hr
        have hlhs : (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ)).im =
            2 * Real.pi * (m : ℝ) / N := by
          rw [show 2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ) =
              ((2 * Real.pi * (m : ℝ) / N : ℝ) : ℂ) * Complex.I by push_cast; ring]; simp
        rw [hlhs] at this; simpa [mul_comm] using this
      have hmr : (m : ℝ) = (N : ℝ) * (r : ℝ) := by
        have : 2 * Real.pi * (m : ℝ) = (r : ℝ) * (2 * Real.pi) * N := (div_eq_iff hN0).mp him
        nlinarith [Real.pi_pos]
      exact hdvd ⟨r, by exact_mod_cast hmr⟩
    have hζN : ζ ^ N = 1 := by
      dsimp [ζ]; rw [← Complex.exp_nat_mul]
      have harg : (N : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ)) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hN0c]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hterm : ∀ j : Fin N,
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j : ℂ) / (N : ℂ)) = ζ ^ (j : ℕ) :=
      fun j ↦ by dsimp [ζ]; rw [← Complex.exp_nat_mul]; congr 1; ring
    simp_rw [hterm]
    have hmul : ∀ n : ℕ, (ζ - 1) * ∑ j : Fin n, ζ ^ (j : ℕ) = ζ ^ n - 1 := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
          rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
          rw [mul_add, ih]; ring
    have hNmul := hmul N; rw [hζN, sub_self] at hNmul
    exact (mul_eq_zero.mp hNmul).resolve_left (sub_ne_zero.mpr hζ1)

/-- Hermitian orthogonality of `circulantFourierVec N k` (`Appendix B`). -/
theorem circulantFourierVec_dotProduct_conj {N : ℕ} (hN : 0 < N) (k l : Fin N) :
    (∑ j : Fin N, star (circulantFourierVec N k j) * circulantFourierVec N l j) =
      if k = l then (N : ℂ) else 0 := by
  have hterm : ∀ j : Fin N, star (circulantFourierVec N k j) * circulantFourierVec N l j =
      Complex.exp (2 * Real.pi * Complex.I * (((l : ℤ) - (k : ℤ) : ℤ) : ℂ) * (j : ℂ) /
        (N : ℂ)) := fun j ↦ by
    simp only [circulantFourierVec_apply, RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1; simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_natCast, Int.cast_sub, Int.cast_natCast]; ring
  simp_rw [hterm, sum_cexp_two_pi_mul_div_eq hN]
  have hdvd_iff : (N : ℤ) ∣ (l : ℤ) - (k : ℤ) ↔ k = l := by
    constructor
    · rintro ⟨r, hr⟩
      have hkl : (l : ℤ) - (k : ℤ) < N := by omega
      have hlk : -(N : ℤ) < (l : ℤ) - (k : ℤ) := by omega
      have hr0 : r = 0 := by nlinarith
      subst hr0; exact Fin.ext (by omega)
    · rintro rfl; simp
  simp [hdvd_iff]

/-- Appendix B circulant eigenvector equation for `incoherentEquilibrium N q` (`3 ≤ N`). -/
theorem kuramotoJacobian_incoherentEquilibrium_mulVec_circulantFourierVec (K : ℝ) {N : ℕ}
    (hN : 3 ≤ N) (q : ℝ) (k : Fin N) :
    (kuramotoJacobian K N (incoherentEquilibrium N q)).map Complex.ofReal *ᵥ
        circulantFourierVec N k =
      (((K / 2) * (if k.1 = 1 then 1 else 0) +
          (K / 2) * (if k.1 = N - 1 then 1 else 0) : ℝ) : ℂ) •
        circulantFourierVec N k := by
  have hNpos : 0 < N := by omega
  have hN0c : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
  have hcos_exp : ∀ j : Fin N,
      ((kuramotoJacobian K N (incoherentEquilibrium N q) i j : ℝ) : ℂ) *
          circulantFourierVec N k j =
        ((K : ℂ) / (2 * N)) *
          (Complex.exp (-(2 * Real.pi * Complex.I * (i : ℂ) / (N : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I * (((k : ℤ) + 1 : ℤ) : ℂ) * (j : ℂ) / (N : ℂ)) +
          Complex.exp (2 * Real.pi * Complex.I * (i : ℂ) / (N : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (((k : ℤ) - 1 : ℤ) : ℂ) * (j : ℂ) / (N : ℂ))) :=
    fun j ↦ by
    rw [kuramotoJacobian_incoherentEquilibrium_apply K (by omega) q i j, Complex.ofReal_mul,
      Complex.ofReal_cos, circulantFourierVec_apply, Complex.cos]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast,
      Complex.ofReal_ofNat]
    have h1 : Complex.exp (2 * Real.pi * ((j : ℂ) - (i : ℂ)) / N * Complex.I) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / N) =
        Complex.exp (-(2 * Real.pi * Complex.I * (i : ℂ) / N)) *
          Complex.exp (2 * Real.pi * Complex.I * (((k : ℤ) + 1 : ℤ) : ℂ) * (j : ℂ) / N) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp (-(2 * Real.pi * ((j : ℂ) - (i : ℂ)) / N * Complex.I)) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / N) =
        Complex.exp (2 * Real.pi * Complex.I * (i : ℂ) / N) *
          Complex.exp (2 * Real.pi * Complex.I * (((k : ℤ) - 1 : ℤ) : ℂ) * (j : ℂ) / N) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [← h1, ← h2]
    have hexp_neg : -(2 * Real.pi * ((j : ℂ) - (i : ℂ)) / N * Complex.I) =
        -(2 * Real.pi * ((j : ℂ) - (i : ℂ)) / N) * Complex.I := by ring
    rw [hexp_neg]; ring
  simp_rw [hcos_exp, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_cexp_two_pi_mul_div_eq hNpos]
  have hdvd_plus : (N : ℤ) ∣ (k : ℤ) + 1 ↔ k.1 = N - 1 := by
    constructor
    · rintro ⟨r, hr⟩
      have hk_lt : (k : ℤ) < N := Int.ofNat_lt.mpr k.isLt
      have hk_nonneg : (0 : ℤ) ≤ k := Int.natCast_nonneg _
      have hr1 : r = 1 := by nlinarith
      subst hr1; omega
    · intro hk; exact ⟨1, by omega⟩
  have hdvd_minus : (N : ℤ) ∣ (k : ℤ) - 1 ↔ k.1 = 1 := by
    constructor
    · rintro ⟨r, hr⟩
      have hk_lt : (k : ℤ) < N := Int.ofNat_lt.mpr k.isLt
      have hk_nonneg : (0 : ℤ) ≤ k := Int.natCast_nonneg _
      have hr0 : r = 0 := by nlinarith
      subst hr0; omega
    · intro hk; exact ⟨0, by omega⟩
  simp only [hdvd_plus, hdvd_minus, circulantFourierVec_apply]
  have hexp_Nm1 : k.1 = N - 1 → Complex.exp (-(2 * Real.pi * Complex.I * (i : ℂ) / N)) =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (i : ℂ) / N) := fun hk ↦ by
    have hdiff : 2 * Real.pi * Complex.I * (k : ℂ) * (i : ℂ) / N -
        -(2 * Real.pi * Complex.I * (i : ℂ) / N) = ((i : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hk' : (k : ℂ) = (N : ℂ) - 1 := by
        rw [hk, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      rw [hk']; field_simp [hN0c]; ring
    have hmul := Complex.exp_nat_mul (2 * Real.pi * Complex.I) i.1
    rw [Complex.exp_two_pi_mul_I, one_pow] at hmul
    rw [show 2 * Real.pi * Complex.I * (k : ℂ) * (i : ℂ) / N =
        -(2 * Real.pi * Complex.I * (i : ℂ) / N) + (i.1 : ℂ) * (2 * Real.pi * Complex.I) by
      linear_combination hdiff, Complex.exp_add, hmul, mul_one]
  by_cases h1 : k.1 = 1
  · have h2 : (1 : ℕ) ≠ N - 1 := by omega
    simp only [h1, h2, ↓reduceIte, mul_zero, zero_add, mul_one, add_zero, Nat.cast_one]
    push_cast; field_simp [hN0c]
  · by_cases h2 : k.1 = N - 1
    · rw [hexp_Nm1 h2]
      have h1' : N - 1 ≠ 1 := by omega
      simp only [h2, h1', ↓reduceIte, mul_zero, add_zero, mul_one, zero_add]
      push_cast; field_simp [hN0c]
    · simp [h1, h2]

private lemma kuramotoJacobianCLM_incoherentEquilibrium_via_circulant (K : ℝ) {N : ℕ}
    (hN : 3 ≤ N) (q : ℝ) (v : EuclideanSpace ℝ (Fin N)) :
    kuramotoJacobianCLM K N (incoherentEquilibrium N q) v =
      (K / N) • (⟪harmonicCosVec N, v⟫ • harmonicCosVec N +
        ⟪harmonicSinVec N, v⟫ • harmonicSinVec N) := by
  have hNpos : 0 < N := by omega
  have hN0c : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  let vC : Fin N → ℂ := fun j ↦ (v j : ℂ)
  let c : Fin N → ℂ := fun k ↦ ∑ j : Fin N, star (circulantFourierVec N k j) * vC j
  have hv_expand : vC = (1 / (N : ℂ)) • ∑ k : Fin N, c k • circulantFourierVec N k := by
    ext i; simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, c, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin N,
        (∑ k : Fin N, star (circulantFourierVec N k j) * vC j * circulantFourierVec N k i) =
          vC j * (if j = i then (N : ℂ) else 0) := fun j ↦ by
      have hpull :
          (∑ k : Fin N, star (circulantFourierVec N k j) * vC j * circulantFourierVec N k i) =
            vC j * ∑ k : Fin N, star (circulantFourierVec N j k) * circulantFourierVec N i k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [circulantFourierVec_apply]
        rw [show (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ)) =
            2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (N : ℂ) by ring,
          show (2 * Real.pi * Complex.I * (k : ℂ) * (i : ℂ) / (N : ℂ)) =
            2 * Real.pi * Complex.I * (i : ℂ) * (k : ℂ) / (N : ℂ) by ring]
        ring
      rw [hpull, circulantFourierVec_dotProduct_conj hNpos j i]
    simp_rw [hinner]; rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, one_div]; field_simp [hN0c]
    · intro j _ hji; simp [hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  let A := (kuramotoJacobian K N (incoherentEquilibrium N q)).map Complex.ofReal
  have hAv : A *ᵥ vC =
      (1 / (N : ℂ)) • ∑ k : Fin N, c k •
        ((((K / 2) * (if k.1 = 1 then 1 else 0) +
            (K / 2) * (if k.1 = N - 1 then 1 else 0) : ℝ) : ℂ) • circulantFourierVec N k) := by
    conv_lhs => rw [hv_expand]
    rw [Matrix.mulVec_smul]; congr 1; rw [Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Matrix.mulVec_smul,
        kuramotoJacobian_incoherentEquilibrium_mulVec_circulantFourierVec K hN q k]
  let k₁ : Fin N := ⟨1, by omega⟩; let k₂ : Fin N := ⟨N - 1, by omega⟩
  have hk12 : k₁ ≠ k₂ := fun h ↦ by have := congrArg Fin.val h; simp [k₁, k₂] at this; omega
  have hsum2 :
      (∑ k : Fin N, c k •
        ((((K / 2) * (if k.1 = 1 then 1 else 0) +
            (K / 2) * (if k.1 = N - 1 then 1 else 0) : ℝ) : ℂ) • circulantFourierVec N k)) =
        ((K : ℂ) / 2) • (c k₁ • circulantFourierVec N k₁ + c k₂ • circulantFourierVec N k₂) := by
    rw [← Finset.sum_subset (Finset.subset_univ ({k₁, k₂} : Finset (Fin N)))]
    · rw [Finset.sum_pair hk12]
      have h1ne : k₁.1 ≠ N - 1 := by simp [k₁]; omega
      have h2ne : k₂.1 ≠ 1 := by simp [k₂]; omega
      ext i; simp [k₁, k₂, h1ne, h2ne]; ring
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, k₁, k₂] at hk
      simp [hk.1, hk.2]
  have hc1 : c k₁ = (⟪harmonicCosVec N, v⟫ : ℂ) - Complex.I * (⟪harmonicSinVec N, v⟫ : ℂ) := by
    simp only [c, vC, circulantFourierVec_apply, k₁, Nat.cast_one, mul_one,
      RCLike.star_def, ← Complex.exp_conj, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      harmonicCosVec_apply, harmonicSinVec_apply, Complex.ofReal_sum, Complex.ofReal_mul,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_natCast]
    rw [show 2 * (Real.pi : ℂ) * -Complex.I * (j : ℂ) / (N : ℂ) =
        ((-(2 * Real.pi * (j : ℝ) / N) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hc2 : c k₂ = (⟪harmonicCosVec N, v⟫ : ℂ) + Complex.I * (⟪harmonicSinVec N, v⟫ : ℂ) := by
    simp only [c, vC, circulantFourierVec_apply, k₂, RCLike.star_def, ← Complex.exp_conj,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, harmonicCosVec_apply,
      harmonicSinVec_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_natCast]
    have harg : 2 * (Real.pi : ℂ) * -Complex.I * (((N - 1 : ℕ) : ℂ)) * (j : ℂ) / (N : ℂ) =
        ((2 * Real.pi * (j : ℝ) / N : ℝ) : ℂ) * Complex.I +
          ((-(j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; push_cast; field_simp [hN0c]; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  ext i
  have hreal : ((A *ᵥ vC) i).re = kuramotoJacobianCLM K N (incoherentEquilibrium N q) v i := by
    simp only [A, vC, kuramotoJacobianCLM_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Complex.re_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [← hreal, hAv, hsum2]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hc1, hc2, circulantFourierVec_apply,
    k₁, k₂, Nat.cast_one, mul_one]
  have hw1 : Complex.exp (2 * Real.pi * Complex.I * (i : ℂ) / (N : ℂ)) =
      (harmonicCosVec N i : ℂ) + (harmonicSinVec N i : ℂ) * Complex.I := by
    rw [show 2 * Real.pi * Complex.I * (i : ℂ) / (N : ℂ) =
        ((2 * Real.pi * (i : ℝ) / N : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp [harmonicCosVec_apply, harmonicSinVec_apply]
  have hw2 : Complex.exp (2 * Real.pi * Complex.I * ((N - 1 : ℕ) : ℂ) * (i : ℂ) / (N : ℂ)) =
      (harmonicCosVec N i : ℂ) - (harmonicSinVec N i : ℂ) * Complex.I := by
    have harg : 2 * Real.pi * Complex.I * ((N - 1 : ℕ) : ℂ) * (i : ℂ) / (N : ℂ) =
        ((-(2 * Real.pi * (i : ℝ) / N) : ℝ) : ℂ) * Complex.I +
          ((i : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; push_cast; field_simp [hN0c]; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; simp [harmonicCosVec_apply, harmonicSinVec_apply]; ring
  rw [hw1, hw2]
  have hcomb :
      1 / (N : ℂ) * ((K : ℂ) / 2 *
        (((⟪harmonicCosVec N, v⟫ : ℂ) - Complex.I * (⟪harmonicSinVec N, v⟫ : ℂ)) *
          ((harmonicCosVec N i : ℂ) + (harmonicSinVec N i : ℂ) * Complex.I) +
        ((⟪harmonicCosVec N, v⟫ : ℂ) + Complex.I * (⟪harmonicSinVec N, v⟫ : ℂ)) *
          ((harmonicCosVec N i : ℂ) - (harmonicSinVec N i : ℂ) * Complex.I))) =
        (((K / N) * (⟪harmonicCosVec N, v⟫ * harmonicCosVec N i +
          ⟪harmonicSinVec N, v⟫ * harmonicSinVec N i) : ℝ) : ℂ) := by
    push_cast
    linear_combination (K : ℂ) / (N : ℂ) *
      (⟪harmonicSinVec N, v⟫ : ℂ) * (harmonicSinVec N i : ℂ) * (-Complex.I_sq)
  rw [hcomb, Complex.ofReal_re]
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, harmonicCosVec_apply,
    harmonicSinVec_apply]

/-- Linear independence of `harmonicCosVec N` and `harmonicSinVec N` for `3 ≤ N` (Appendix B). -/
theorem linearIndependent_harmonicCosVec_harmonicSinVec {N : ℕ} (hN : 3 ≤ N) :
    LinearIndependent ℝ ![harmonicCosVec N, harmonicSinVec N] := by
  let θ : Fin N → ℝ := fun i ↦ 2 * Real.pi * (i : ℝ) / N
  have hnd : ∃ i₀ i₁ : Fin N, ∀ k : ℤ, θ i₀ - θ i₁ ≠ k * Real.pi := by
    refine ⟨⟨1, by omega⟩, ⟨0, by omega⟩, fun k hk ↦ ?_⟩
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [θ] at hk
    simp only [Nat.cast_one, mul_one, Nat.cast_zero, mul_zero, zero_div, sub_zero] at hk
    have hkN : (k : ℝ) * (N : ℝ) = 2 := by
      have : 2 * Real.pi = (k : ℝ) * Real.pi * N := (div_eq_iff hN0).mp hk
      nlinarith [Real.pi_pos]
    have hki : k * (N : ℤ) = 2 := by exact_mod_cast hkN
    have hle : (N : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) ⟨k, by rw [mul_comm]; exact hki.symm⟩
    omega
  have hc : cosVec θ = harmonicCosVec N := by ext i; simp [θ]
  have hs : sinVec θ = harmonicSinVec N := by ext i; simp [θ]
  rw [← hc, ← hs]
  exact linearIndependent_cosVec_sinVec hnd

/-- Appendix B Lemma (part 1): independent circulant derivation of `0`-eigenspace. -/
theorem eigenspace_zero_incoherentEquilibrium_via_circulant {K : ℝ} (hK : 0 < K) {N : ℕ}
    (hN : 3 ≤ N) (q : ℝ) :
    Module.End.eigenspace (kuramotoJacobianCLM K N (incoherentEquilibrium N q)).toLinearMap 0 =
      (Submodule.span ℝ {harmonicCosVec N, harmonicSinVec N})ᗮ :=
  eigenspace_zero_of_rankTwo (kuramotoJacobianCLM K N (incoherentEquilibrium N q))
    (harmonicCosVec N) (harmonicSinVec N)
    (div_ne_zero hK.ne' (Nat.cast_ne_zero.mpr (by omega)))
    (linearIndependent_harmonicCosVec_harmonicSinVec hN)
    (kuramotoJacobianCLM_incoherentEquilibrium_via_circulant K hN q)

/-- Appendix B Lemma (part 2): independent circulant derivation of `K / 2`-eigenspace. -/
theorem eigenspace_half_incoherentEquilibrium_via_circulant {K : ℝ} (hK : 0 < K) {N : ℕ}
    (hN : 3 ≤ N) (q : ℝ) :
    Module.End.eigenspace (kuramotoJacobianCLM K N (incoherentEquilibrium N q)).toLinearMap
        (K / 2) =
      Submodule.span ℝ {harmonicCosVec N, harmonicSinVec N} := by
  have hNpos : 0 < N := by omega
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have h2sum : (∑ j : Fin N,
      Complex.exp (2 * Complex.I * ((2 * Real.pi * (j : ℝ) / N : ℝ) : ℂ))) = 0 := by
    have hrewrite :
        (∑ j : Fin N, Complex.exp (2 * Complex.I * ((2 * Real.pi * (j : ℝ) / N : ℝ) : ℂ))) =
          ∑ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) * (j : ℂ) / (N : ℂ)) :=
      Finset.sum_congr rfl fun j _ ↦ by congr 1; push_cast; ring
    rw [hrewrite, sum_cexp_two_pi_mul_div_eq hNpos]
    have hndvd : ¬((N : ℤ) ∣ 2) := fun h ↦ by have := Int.le_of_dvd (by norm_num) h; omega
    simp [hndvd]
  obtain ⟨htr, hre, him, _⟩ := gram_identities (fun j : Fin N ↦ 2 * Real.pi * (j : ℝ) / N)
  rw [h2sum, Complex.zero_re] at hre; rw [h2sum, Complex.zero_im] at him
  have hcos_eq : cosVec (fun j : Fin N ↦ 2 * Real.pi * (j : ℝ) / N) = harmonicCosVec N := by
    ext j; simp
  have hsin_eq : sinVec (fun j : Fin N ↦ 2 * Real.pi * (j : ℝ) / N) = harmonicSinVec N := by
    ext j; simp
  rw [hcos_eq, hsin_eq] at htr hre him
  have hcc : ⟪harmonicCosVec N, harmonicCosVec N⟫ = (N : ℝ) / 2 := by linarith
  have hss : ⟪harmonicSinVec N, harmonicSinVec N⟫ = (N : ℝ) / 2 := by linarith
  have hcs : ⟪harmonicCosVec N, harmonicSinVec N⟫ = 0 := by linarith
  ext v; rw [Module.End.mem_eigenspace_iff, Submodule.mem_span_pair]
  simp only [ContinuousLinearMap.coe_coe,
    kuramotoJacobianCLM_incoherentEquilibrium_via_circulant K hN q]
  constructor
  · intro hv
    refine ⟨(2 / N) * ⟪harmonicCosVec N, v⟫, (2 / N) * ⟪harmonicSinVec N, v⟫, ?_⟩
    have hK2 : K / 2 ≠ 0 := by positivity
    have hv' := congrArg (fun x ↦ (K / 2)⁻¹ • x) hv
    rw [inv_smul_smul₀ hK2, smul_smul, smul_add, smul_smul, smul_smul] at hv'
    have hcoeff : (K / 2)⁻¹ * (K / N) = 2 / N := by field_simp [hK.ne', hN0]
    rw [hcoeff] at hv'; exact hv'
  · rintro ⟨a, b, rfl⟩
    have hsc : ⟪harmonicSinVec N, harmonicCosVec N⟫ = 0 := by
      rw [real_inner_comm]; exact hcs
    rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
      inner_smul_right, hcc, hss, hcs, hsc]
    simp only [mul_zero, add_zero, zero_add, smul_add, smul_smul]
    have hcoeff : K / (N : ℝ) * (a * ((N : ℝ) / 2)) = K / 2 * a := by field_simp [hN0]
    have hcoeff' : K / (N : ℝ) * (b * ((N : ℝ) / 2)) = K / 2 * b := by field_simp [hN0]
    rw [hcoeff, hcoeff']

end RemarkAndAppendixB

end Papers.arxiv_2608_24453
