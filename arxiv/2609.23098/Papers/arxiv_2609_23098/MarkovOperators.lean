module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksii Kachaiev, "A short operator proof
   of Hoeffding inequalities for Markov chains", arXiv:2609.23098 (v1),
   https://arxiv.org/abs/2609.23098. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Kernel.Invariance

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Integral

/-!
# L²(π) Markov Operators, León–Perron Operator, and Contraction Factorization

Formalization of the Section 2 `L²(π)` operator setup and the León–Perron contraction
factorization `P = Q_λ^{1/2} K Q_λ^{1/2}` (`‖K‖ = 1`) from Oleksii Kachaiev, *"A short operator
proof of Hoeffding inequalities for Markov chains"* (`arXiv:2609.23098v1`).

## Main declarations

* `constOne`: the unit constant function `1` in `Lp ℂ 2 π`.
* `constProj`: the orthogonal projection `Π h = ⟪1, h⟫ • 1` onto constants.
* `markovOp`: the bounded Markov transition operator `(P h)(x) = ∫ x', h x' ∂P x` on `Lp ℂ 2 π`.
* `absSpectralGap`: the absolute spectral gap `1 - ‖markovOp P π hπ - constProj π‖`.
* `leonPerronOp` and `leonPerronSqrt`: the León–Perron operator `Q_λ = Π + λ (I - Π)` and its
  positive square root `Q_λ^{1/2} = Π + √λ (I - Π)`.
* `contractionFactorOp`: the contraction factor `K` in `P = Q_λ^{1/2} K Q_λ^{1/2}` with `‖K‖ = 1`.
* `markovOp_eq_leonPerronSqrt_mul_contractionFactorOp`: `P = Q_λ^{1/2} K Q_λ^{1/2}`.

## Source correspondence

* Section 2, Notation & Setup (`main.tex`, lines 226–243):
  `constOne`, `constProj`, `markovOp`, `absSpectralGap`, `leonPerronOp`, `leonPerronSqrt`.
* Section 2, León–Perron operator domination setup (`\label{lem:op-bound}`, `main.tex`,
  lines 314–329):
  `contractionFactorOp`, `norm_contractionFactorOp_le_one`, `norm_contractionFactorOp_eq_one`,
  `markovOp_eq_leonPerronSqrt_mul_contractionFactorOp`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_23098

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal InnerProduct

section MarkovOperators

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### Constant function and orthogonal projection onto constants -/

/-- The constant function `x ↦ (1 : ℂ)` viewed as an element of `Lp ℂ 2 π`. -/
def constOne (π : Measure 𝒳) [IsProbabilityMeasure π] : Lp ℂ 2 π :=
  (memLp_const (1 : ℂ)).toLp (fun _ ↦ (1 : ℂ))

/-- Definition lemma for `constOne`. -/
theorem constOne_def (π : Measure 𝒳) [IsProbabilityMeasure π] :
    constOne π = (memLp_const (1 : ℂ)).toLp (fun _ ↦ (1 : ℂ)) :=
  (rfl)

/-- `constOne π` is `π`-almost everywhere equal to `1`. -/
theorem constOne_ae_eq (π : Measure 𝒳) [IsProbabilityMeasure π] :
    (constOne π : 𝒳 → ℂ) =ᵐ[π] fun _ ↦ (1 : ℂ) :=
  (memLp_const (1 : ℂ)).coeFn_toLp

/-- `constOne π` has unit `L^2(π)` norm when `π` is a probability measure. -/
@[simp]
theorem norm_constOne (π : Measure 𝒳) [IsProbabilityMeasure π] :
    ‖constOne π‖ = 1 := by
  rw [constOne_def, Lp.norm_toLp,
    eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero π)]
  simp

/-- The self inner product of `constOne π` in `Lp ℂ 2 π` is `1`. -/
theorem inner_constOne_self (π : Measure 𝒳) [IsProbabilityMeasure π] :
    inner ℂ (constOne π) (constOne π) = 1 := by
  rw [inner_self_eq_norm_sq_to_K, norm_constOne]
  norm_num

/-- Taking the inner product with `constOne π` on the left computes the `π`-integral. -/
theorem inner_constOne_eq_integral (π : Measure 𝒳) [IsProbabilityMeasure π] (h : Lp ℂ 2 π) :
    inner ℂ (constOne π) h = ∫ x, h x ∂π := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [constOne_ae_eq π] with x hx
  simp [hx]

/-- Orthogonal projection `Π h = ⟪1, h⟫ • 1 = (∫ x, h x ∂π) • 1` onto constant functions
in `Lp ℂ 2 π`. -/
def constProj (π : Measure 𝒳) [IsProbabilityMeasure π] : Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π :=
  InnerProductSpace.rankOne ℂ (constOne π) (constOne π)

/-- Definition lemma for `constProj`. -/
theorem constProj_def (π : Measure 𝒳) [IsProbabilityMeasure π] :
    constProj π = InnerProductSpace.rankOne ℂ (constOne π) (constOne π) :=
  (rfl)

/-- Pointwise action of `constProj π` in terms of the inner product. -/
@[simp]
theorem constProj_apply (π : Measure 𝒳) [IsProbabilityMeasure π] (h : Lp ℂ 2 π) :
    constProj π h = inner ℂ (constOne π) h • constOne π :=
  (rfl)

/-- Pointwise action of `constProj π` as multiplication by the `π`-integral. -/
theorem constProj_apply_eq_integral (π : Measure 𝒳) [IsProbabilityMeasure π] (h : Lp ℂ 2 π) :
    constProj π h = (∫ x, h x ∂π) • constOne π := by
  rw [constProj_apply, inner_constOne_eq_integral]

/-- `constProj π` fixes `constOne π`. -/
theorem constProj_constOne (π : Measure 𝒳) [IsProbabilityMeasure π] :
    constProj π (constOne π) = constOne π := by
  simp

/-- `constProj π` is self-adjoint on `Lp ℂ 2 π`. -/
theorem isSelfAdjoint_constProj (π : Measure 𝒳) [IsProbabilityMeasure π] :
    IsSelfAdjoint (constProj π) :=
  ContinuousLinearMap.isSelfAdjoint_iff'.mpr (InnerProductSpace.adjoint_rankOne _ _)

/-- `constProj π` is idempotent: `Π * Π = Π`. -/
@[simp]
theorem constProj_mul_constProj (π : Measure 𝒳) [IsProbabilityMeasure π] :
    constProj π * constProj π = constProj π := by
  ext h : 1
  change constProj π (constProj π h) = constProj π h
  simp

/-- The operator norm of `constProj π` equals `1`. -/
@[simp]
theorem norm_constProj (π : Measure 𝒳) [IsProbabilityMeasure π] :
    ‖constProj π‖ = 1 := by
  rw [constProj_def, InnerProductSpace.norm_rankOne, norm_constOne, mul_one]

/-- The operator norm of `constProj π` is at most `1`. -/
theorem norm_constProj_le_one (π : Measure 𝒳) [IsProbabilityMeasure π] :
    ‖constProj π‖ ≤ 1 :=
  (norm_constProj π).le

private lemma inner_constProj_sub_constProj (π : Measure 𝒳) [IsProbabilityMeasure π]
    (h : Lp ℂ 2 π) :
    inner ℂ (constProj π h) ((1 - constProj π) h) = 0 := by
  have h1 : ContinuousLinearMap.adjoint (constProj π) ((1 - constProj π) h) = 0 := by
    rw [(isSelfAdjoint_constProj π).adjoint_eq]
    have hmul : (constProj π * constProj π) h = constProj π h := by
      rw [constProj_mul_constProj]
    simp only [sub_apply, one_apply_eq_self, map_sub]
    change constProj π h - (constProj π * constProj π) h = 0
    rw [hmul, sub_self]
  rw [← ContinuousLinearMap.adjoint_inner_right, h1, inner_zero_right]

private lemma norm_sub_constProj_le (π : Measure 𝒳) [IsProbabilityMeasure π] (h : Lp ℂ 2 π) :
    ‖(1 - constProj π) h‖ ≤ ‖h‖ := by
  have horth : (inner ℂ (constProj π h) ((1 - constProj π) h)).re = 0 := by
    rw [inner_constProj_sub_constProj, Complex.zero_re]
  have hsum : constProj π h + (1 - constProj π) h = h := by simp
  have hpyth := norm_add_sq (𝕜 := ℂ) (constProj π h) ((1 - constProj π) h)
  rw [hsum, RCLike.re_to_complex, horth] at hpyth
  have hsq : ‖(1 - constProj π) h‖ ^ 2 ≤ ‖h‖ ^ 2 := by linarith [sq_nonneg ‖constProj π h‖]
  nlinarith [norm_nonneg ((1 - constProj π) h), norm_nonneg h]

private lemma norm_constProj_add_of_orth (π : Measure 𝒳) [IsProbabilityMeasure π]
    {T : Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π} (hLT : constProj π * T = 0) (hRT : T * constProj π = 0) :
    ‖constProj π + T‖ ≤ max 1 ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (le_trans zero_le_one (le_max_left 1 ‖T‖)) fun h ↦ ?_
  set u := constProj π h
  set v := (1 - constProj π) h
  have huv : u + v = h := by simp [u, v]
  have horth_uv : (inner ℂ u v).re = 0 := by
    rw [inner_constProj_sub_constProj, Complex.zero_re]
  have hpyth_h : ‖h‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    have := norm_add_sq (𝕜 := ℂ) u v
    rw [huv, RCLike.re_to_complex, horth_uv] at this
    linarith
  have hTu : T u = 0 := by
    change (T * constProj π) h = 0
    rw [hRT, zero_apply]
  have hTv : T h = T v := by
    calc
      T h = T (u + v) := by rw [huv]
      _ = T u + T v := map_add T u v
      _ = T v := by rw [hTu, zero_add]
  have horth_out : (inner ℂ u (T v)).re = 0 := by
    have hadj : ContinuousLinearMap.adjoint (constProj π) (T v) = 0 := by
      rw [(isSelfAdjoint_constProj π).adjoint_eq]
      change (constProj π * T) v = 0
      rw [hLT, zero_apply]
    have h0 : inner ℂ u (T v) = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hadj, inner_zero_right]
    rw [h0, Complex.zero_re]
  have hact : (constProj π + T) h = u + T v := by
    rw [add_apply, hTv]
  have hpyth_out : ‖(constProj π + T) h‖ ^ 2 = ‖u‖ ^ 2 + ‖T v‖ ^ 2 := by
    have := norm_add_sq (𝕜 := ℂ) u (T v)
    rw [← hact, RCLike.re_to_complex, horth_out] at this
    linarith
  set M := max 1 ‖T‖
  have hM0 : 0 ≤ M := le_trans zero_le_one (le_max_left 1 ‖T‖)
  have h1M : 1 ≤ M := le_max_left 1 ‖T‖
  have hTM : ‖T‖ ≤ M := le_max_right 1 ‖T‖
  have hTv_le : ‖T v‖ ≤ M * ‖v‖ :=
    (ContinuousLinearMap.le_opNorm T v).trans (mul_le_mul_of_nonneg_right hTM (norm_nonneg v))
  have hsq : ‖(constProj π + T) h‖ ^ 2 ≤ (M * ‖h‖) ^ 2 := by
    calc
      ‖(constProj π + T) h‖ ^ 2 = ‖u‖ ^ 2 + ‖T v‖ ^ 2 := hpyth_out
      _ ≤ (M * ‖u‖) ^ 2 + (M * ‖v‖) ^ 2 := by
        gcongr
        nlinarith [norm_nonneg u]
      _ = M ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by ring
      _ = (M * ‖h‖) ^ 2 := by rw [← hpyth_h]; ring
  nlinarith [norm_nonneg ((constProj π + T) h), mul_nonneg hM0 (norm_nonneg h)]

/-! ### Markov transition operator on `L^2(π)` -/

private def markovFun (P : Kernel 𝒳 𝒳) (h : 𝒳 → ℂ) (x : 𝒳) : ℂ :=
  ∫ x', h x' ∂P x

private lemma integrable_comp_of_invariant {P : Kernel 𝒳 𝒳} {π : Measure 𝒳}
    (hπ : P.Invariant π) {E : Type*} [NormedAddCommGroup E] {g : 𝒳 → E}
    (hg : Integrable g π) : Integrable g (P ∘ₘ π) := by
  have hdef : P ∘ₘ π = π := hπ.def
  rwa [hdef]

private lemma integral_kernel_integral_eq {P : Kernel 𝒳 𝒳}
    {π : Measure 𝒳} (hπ : P.Invariant π)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : 𝒳 → E}
    (hg : Integrable g π) :
    ∫ x, ∫ x', g x' ∂P x ∂π = ∫ x, g x ∂π := by
  have hg' : Integrable g (P ∘ₘ π) := integrable_comp_of_invariant hπ hg
  have hcomp : ∫ x', g x' ∂(P ∘ₘ π) = ∫ x, ∫ x', g x' ∂P x ∂π := by
    rw [Measure.comp_eq_comp_const_apply]
    have hg'' : Integrable g ((P ∘ₖ Kernel.const Unit π) ()) := by
      simpa [Kernel.comp_apply] using hg'
    simpa [Kernel.const_apply] using ProbabilityTheory.Kernel.integral_comp hg''
  rw [← hcomp]
  have hdef : P ∘ₘ π = π := hπ.def
  rw [hdef]

private lemma sq_integral_le_integral_sq {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {g : 𝒳 → ℝ} (hg : MemLp g 2 μ) :
    (∫ x, g x ∂μ) ^ 2 ≤ ∫ x, g x ^ 2 ∂μ := by
  set c := ∫ x, g x ∂μ
  have hg1 : Integrable g μ := hg.integrable one_le_two
  have hg2 : Integrable (fun x ↦ g x ^ 2) μ := hg.integrable_sq
  have hnonneg : 0 ≤ ∫ x, (g x ^ 2 - 2 * c * g x + c ^ 2) ∂μ := by
    refine integral_nonneg fun x ↦ ?_
    have : g x ^ 2 - 2 * c * g x + c ^ 2 = (g x - c) ^ 2 := by ring
    rw [this]
    exact sq_nonneg _
  have hlin : ∫ x, (g x ^ 2 - 2 * c * g x + c ^ 2) ∂μ =
      (∫ x, g x ^ 2 ∂μ) - 2 * c * (∫ x, g x ∂μ) + c ^ 2 := by
    have hsub := integral_sub hg2 (hg1.const_mul (2 * c))
    have hadd := integral_add (hg2.sub (hg1.const_mul (2 * c))) (integrable_const (c ^ 2))
    simp only [Pi.sub_apply, integral_const_mul, integral_const,
      probReal_univ, one_smul] at hadd hsub
    linarith
  rw [hlin] at hnonneg
  dsimp [c] at hnonneg
  linarith

private lemma memLp_markovFun_and_norm_le (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    {π : Measure 𝒳} (hπ : P.Invariant π) (h : Lp ℂ 2 π) :
    MemLp (markovFun P h) 2 π ∧
      eLpNorm (markovFun P h) 2 π ≤ eLpNorm h 2 π := by
  have hmeas : AEStronglyMeasurable (markovFun P h) π :=
    (Lp.stronglyMeasurable h).integral_kernel.aestronglyMeasurable
  have hsq_int : Integrable (fun x ↦ ‖h x‖ ^ 2) π := (Lp.memLp h).norm.integrable_sq
  have hsq_comp : Integrable (fun x ↦ ‖h x‖ ^ 2) (P ∘ₘ π) :=
    integrable_comp_of_invariant hπ hsq_int
  have hae_sq : ∀ᵐ x ∂π, Integrable (fun x' ↦ ‖h x'‖ ^ 2) (P x) :=
    Measure.ae_integrable_of_integrable_comp hsq_comp
  have hint_dom : Integrable (fun x ↦ ∫ x', ‖h x'‖ ^ 2 ∂P x) π := by
    have hnorm := Measure.integrable_integral_norm_of_integrable_comp hsq_comp
    refine hnorm.congr (Eventually.of_forall fun x ↦ ?_)
    simp
  have hpt : ∀ᵐ x ∂π, ‖markovFun P h x‖ ^ 2 ≤ ∫ x', ‖h x'‖ ^ 2 ∂P x := by
    filter_upwards [hae_sq] with x hx
    have hmem : MemLp (fun x' ↦ ‖h x'‖) 2 (P x) :=
      (memLp_two_iff_integrable_sq (Lp.stronglyMeasurable h).norm.aestronglyMeasurable).mpr hx
    calc
      ‖markovFun P h x‖ ^ 2 ≤ (∫ x', ‖h x'‖ ∂P x) ^ 2 := by
        gcongr
        exact norm_integral_le_integral_norm _
      _ ≤ ∫ x', ‖h x'‖ ^ 2 ∂P x := sq_integral_le_integral_sq hmem
  have hmarkov_sq : Integrable (fun x ↦ ‖markovFun P h x‖ ^ 2) π :=
    hint_dom.mono' (hmeas.norm.pow 2) (by
      filter_upwards [hpt] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hx)
  refine ⟨(memLp_two_iff_integrable_sq_norm hmeas).mpr hmarkov_sq, ?_⟩
  have hnorm_sq_eq (f : 𝒳 → ℂ) (hf : MemLp f 2 π) :
      (eLpNorm f 2 π).toReal ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂π := by
    let hlp := hf.toLp f
    have h1 : (eLpNorm f 2 π).toReal = ‖hlp‖ := (Lp.norm_toLp f hf).symm
    rw [h1, ← RCLike.ofReal_inj (K := ℂ)]
    push_cast
    rw [← inner_self_eq_norm_sq_to_K (𝕜 := ℂ), L2.inner_def]
    simp_rw [inner_self_eq_norm_sq_to_K]
    norm_cast
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    simp [hlp, hx]
  have hmem_m : MemLp (markovFun P h) 2 π :=
    (memLp_two_iff_integrable_sq_norm hmeas).mpr hmarkov_sq
  have hsq_real : (eLpNorm (markovFun P h) 2 π).toReal ^ 2 ≤ (eLpNorm h 2 π).toReal ^ 2 := by
    rw [hnorm_sq_eq _ hmem_m, hnorm_sq_eq _ (Lp.memLp h)]
    calc
      ∫ x, ‖markovFun P h x‖ ^ 2 ∂π ≤ ∫ x, ∫ x', ‖h x'‖ ^ 2 ∂P x ∂π :=
        integral_mono_ae hmarkov_sq hint_dom hpt
      _ = ∫ x, ‖h x‖ ^ 2 ∂π := integral_kernel_integral_eq hπ hsq_int
  have htoReal : (eLpNorm (markovFun P h) 2 π).toReal ≤ (eLpNorm h 2 π).toReal := by
    nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (markovFun P h) 2 π),
      ENNReal.toReal_nonneg (a := eLpNorm h 2 π)]
  exact (ENNReal.toReal_le_toReal hmem_m.eLpNorm_ne_top (Lp.eLpNorm_ne_top h)).mp htoReal

/-- The Markov transition operator `(P h)(x) = ∫ x', h x' ∂P x` on `Lp ℂ 2 π` associated
with a `π`-invariant Markov kernel `P`. -/
def markovOp (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π) :
    Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ (memLp_markovFun_and_norm_le P hπ h).1.toLp (markovFun P h)
      map_add' := fun h₁ h₂ ↦ by
        apply Lp.ext
        have hi₁ : Integrable (h₁ : 𝒳 → ℂ) (P ∘ₘ π) :=
          integrable_comp_of_invariant hπ ((Lp.memLp h₁).integrable one_le_two)
        have hi₂ : Integrable (h₂ : 𝒳 → ℂ) (P ∘ₘ π) :=
          integrable_comp_of_invariant hπ ((Lp.memLp h₂).integrable one_le_two)
        have hae₁ := Measure.ae_integrable_of_integrable_comp hi₁
        have hae₂ := Measure.ae_integrable_of_integrable_comp hi₂
        have hsum_ae : ((h₁ + h₂ : Lp ℂ 2 π) : 𝒳 → ℂ) =ᵐ[P ∘ₘ π] fun x ↦ h₁ x + h₂ x := by
          have hdef : P ∘ₘ π = π := hπ.def
          rw [hdef]
          exact Lp.coeFn_add h₁ h₂
        have hae_sum := Measure.ae_ae_of_ae_comp hsum_ae
        filter_upwards [(memLp_markovFun_and_norm_le P hπ (h₁ + h₂)).1.coeFn_toLp,
          Lp.coeFn_add ((memLp_markovFun_and_norm_le P hπ h₁).1.toLp (markovFun P h₁))
            ((memLp_markovFun_and_norm_le P hπ h₂).1.toLp (markovFun P h₂)),
          (memLp_markovFun_and_norm_le P hπ h₁).1.coeFn_toLp,
          (memLp_markovFun_and_norm_le P hπ h₂).1.coeFn_toLp,
          hae₁, hae₂, hae_sum] with x hx12 hxadd hx1 hx2 hi1x hi2x hsumx
        rw [hx12, hxadd, Pi.add_apply, hx1, hx2]
        dsimp [markovFun]
        rw [← integral_add hi1x hi2x]
        exact integral_congr_ae hsumx
      map_smul' := fun c h ↦ by
        apply Lp.ext
        have hsmul_ae : ((c • h : Lp ℂ 2 π) : 𝒳 → ℂ) =ᵐ[P ∘ₘ π] fun x ↦ c • h x := by
          have hdef : P ∘ₘ π = π := hπ.def
          rw [hdef]
          exact Lp.coeFn_smul c h
        have hae_smul := Measure.ae_ae_of_ae_comp hsmul_ae
        filter_upwards [(memLp_markovFun_and_norm_le P hπ (c • h)).1.coeFn_toLp,
          Lp.coeFn_smul c ((memLp_markovFun_and_norm_le P hπ h).1.toLp (markovFun P h)),
          (memLp_markovFun_and_norm_le P hπ h).1.coeFn_toLp, hae_smul] with x hxc hxsmul hxh hsmulx
        simp only [RingHom.id_apply, hxsmul, Pi.smul_apply] at hxc ⊢
        rw [hxc, hxh]
        dsimp [markovFun]
        rw [integral_congr_ae hsmulx, integral_smul, smul_eq_mul] }
    1
    fun h ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top h) (memLp_markovFun_and_norm_le P hπ h).2

/-- Almost-everywhere pointwise representation `(markovOp P π hπ h)(x) = ∫ x', h x' ∂P x`. -/
theorem markovOp_ae_eq (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π) (h : Lp ℂ 2 π) :
    (markovOp P π hπ h : 𝒳 → ℂ) =ᵐ[π] fun x ↦ ∫ x', h x' ∂P x :=
  (memLp_markovFun_and_norm_le P hπ h).1.coeFn_toLp

/-- `markovOp P π hπ` is a contraction on `Lp ℂ 2 π`: `‖P‖ ≤ 1`. -/
theorem norm_markovOp_le_one (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π) :
    ‖markovOp P π hπ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `markovOp P π hπ` fixes the constant function `1`: `P 1 = 1`. -/
@[simp]
theorem markovOp_constOne (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π) :
    markovOp P π hπ (constOne π) = constOne π := by
  apply Lp.ext
  have hae_comp : (constOne π : 𝒳 → ℂ) =ᵐ[P ∘ₘ π] fun _ ↦ (1 : ℂ) := by
    have hdef : P ∘ₘ π = π := hπ.def
    rw [hdef]
    exact constOne_ae_eq π
  filter_upwards [markovOp_ae_eq P π hπ (constOne π), constOne_ae_eq π,
    Measure.ae_ae_of_ae_comp hae_comp] with x hPx h1x haex
  rw [hPx, h1x, integral_congr_ae haex]
  simp

/-- Invariance of `π` implies `∫ x, (P h)(x) ∂π = ∫ x, h(x) ∂π` for all `h ∈ L^2(π)`. -/
theorem integral_markovOp (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π) (h : Lp ℂ 2 π) :
    ∫ x, (markovOp P π hπ h) x ∂π = ∫ x, h x ∂π := by
  rw [integral_congr_ae (markovOp_ae_eq P π hπ h)]
  exact integral_kernel_integral_eq hπ ((Lp.memLp h).integrable one_le_two)

/-- The adjoint of `markovOp P π hπ` fixes `constOne π`: `P† 1 = 1`. -/
@[simp]
theorem adjoint_markovOp_constOne (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π) :
    ContinuousLinearMap.adjoint (markovOp P π hπ) (constOne π) = constOne π := by
  refine ext_inner_right ℂ fun h ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_constOne_eq_integral,
    integral_markovOp P π hπ, inner_constOne_eq_integral]

/-- Right-multiplying `markovOp P π hπ` by `constProj π` yields `constProj π`: `P Π = Π`. -/
@[simp]
theorem markovOp_mul_constProj (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π) :
    markovOp P π hπ * constProj π = constProj π := by
  ext h : 1
  change markovOp P π hπ (constProj π h) = constProj π h
  simp [map_smul]

/-- Left-multiplying `markovOp P π hπ` by `constProj π` yields `constProj π`: `Π P = Π`. -/
@[simp]
theorem constProj_mul_markovOp (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π) :
    constProj π * markovOp P π hπ = constProj π := by
  ext h : 1
  change constProj π (markovOp P π hπ h) = constProj π h
  simp [inner_constOne_eq_integral, integral_markovOp]

/-! ### Absolute spectral gap, León–Perron operator, and contraction factorization -/

/-- The `L^2(π)` absolute spectral gap `1 - ‖P - Π‖` of a `π`-invariant Markov kernel `P`. -/
def absSpectralGap (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π) : ℝ :=
  1 - ‖markovOp P π hπ - constProj π‖

/-- Definition lemma for `absSpectralGap`. -/
theorem absSpectralGap_def (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π) :
    absSpectralGap P π hπ = 1 - ‖markovOp P π hπ - constProj π‖ :=
  (rfl)

/-- The León–Perron operator `Q_λ = Π + λ (I - Π) = λ I + (1 - λ) Π` on `Lp ℂ 2 π`. -/
def leonPerronOp (π : Measure 𝒳) [IsProbabilityMeasure π] (lam : ℝ) :
    Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π :=
  constProj π + (lam : ℂ) • (1 - constProj π)

/-- Definition lemma for `leonPerronOp`. -/
theorem leonPerronOp_def (π : Measure 𝒳) [IsProbabilityMeasure π] (lam : ℝ) :
    leonPerronOp π lam = constProj π + (lam : ℂ) • (1 - constProj π) :=
  (rfl)

/-- Equivalent form `Q_λ = λ • 1 + (1 - λ) • Π`. -/
theorem leonPerronOp_eq_add (π : Measure 𝒳) [IsProbabilityMeasure π] (lam : ℝ) :
    leonPerronOp π lam = (lam : ℂ) • 1 + (1 - (lam : ℂ)) • constProj π := by
  rw [leonPerronOp_def, smul_sub, sub_smul, one_smul]
  abel

/-- `leonPerronOp π lam` fixes `constOne π`. -/
@[simp]
theorem leonPerronOp_constOne (π : Measure 𝒳) [IsProbabilityMeasure π] (lam : ℝ) :
    leonPerronOp π lam (constOne π) = constOne π := by
  rw [leonPerronOp_def, add_apply, FunLike.coe_smul, Pi.smul_apply, sub_apply,
    one_apply_eq_self, constProj_constOne, sub_self, smul_zero, add_zero]

/-- `leonPerronOp π lam` is self-adjoint for every real `lam`. -/
theorem isSelfAdjoint_leonPerronOp (π : Measure 𝒳) [IsProbabilityMeasure π] (lam : ℝ) :
    IsSelfAdjoint (leonPerronOp π lam) := by
  rw [leonPerronOp_def]
  refine (isSelfAdjoint_constProj π).add ?_
  rw [ContinuousLinearMap.isSelfAdjoint_iff', ← ContinuousLinearMap.star_eq_adjoint, star_smul,
    Complex.star_def, Complex.conj_ofReal, star_sub, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_one,
    (isSelfAdjoint_constProj π).adjoint_eq]

private lemma constProj_mul_one_sub (π : Measure 𝒳) [IsProbabilityMeasure π] :
    constProj π * (1 - constProj π) = 0 := by
  rw [mul_sub, mul_one, constProj_mul_constProj, sub_self]

private lemma one_sub_mul_constProj (π : Measure 𝒳) [IsProbabilityMeasure π] :
    (1 - constProj π) * constProj π = 0 := by
  rw [sub_mul, one_mul, constProj_mul_constProj, sub_self]

private lemma one_sub_mul_one_sub (π : Measure 𝒳) [IsProbabilityMeasure π] :
    (1 - constProj π) * (1 - constProj π) = 1 - constProj π := by
  rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, constProj_mul_constProj]
  abel

/-- For `0 ≤ lam ≤ 1`, `‖leonPerronOp π lam‖ ≤ 1`. -/
theorem norm_leonPerronOp_le_one (π : Measure 𝒳) [IsProbabilityMeasure π]
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    ‖leonPerronOp π lam‖ ≤ 1 := by
  rw [leonPerronOp_def]
  set T : Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π := (lam : ℂ) • (1 - constProj π)
  have hLT : constProj π * T = 0 := by
    ext h : 1
    change constProj π ((lam : ℂ) • (1 - constProj π) h) = 0
    rw [map_smul]
    have h0' : constProj π ((1 - constProj π) h) = 0 := by
      change (constProj π * (1 - constProj π)) h = 0
      rw [constProj_mul_one_sub, zero_apply]
    rw [h0', smul_zero]
  have hRT : T * constProj π = 0 := by
    ext h : 1
    change (lam : ℂ) • ((1 - constProj π) (constProj π h)) = 0
    have h0' : (1 - constProj π) (constProj π h) = 0 := by
      change ((1 - constProj π) * constProj π) h = 0
      rw [one_sub_mul_constProj, zero_apply]
    rw [h0', smul_zero]
  have hT_norm : ‖T‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h ↦ ?_
    rw [smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg h0, one_mul]
    calc
      lam * ‖(1 - constProj π) h‖ ≤ 1 * ‖h‖ :=
        mul_le_mul h1 (norm_sub_constProj_le π h) (norm_nonneg _) zero_le_one
      _ = ‖h‖ := one_mul _
  exact (norm_constProj_add_of_orth π hLT hRT).trans (max_le le_rfl hT_norm)

/-- The positive square root `Q_λ^{1/2} = Π + √λ (I - Π)` of the León–Perron operator. -/
def leonPerronSqrt (π : Measure 𝒳) [IsProbabilityMeasure π] (lam : ℝ) :
    Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π :=
  constProj π + (Real.sqrt lam : ℂ) • (1 - constProj π)

/-- Definition lemma for `leonPerronSqrt`. -/
theorem leonPerronSqrt_def (π : Measure 𝒳) [IsProbabilityMeasure π] (lam : ℝ) :
    leonPerronSqrt π lam = constProj π + (Real.sqrt lam : ℂ) • (1 - constProj π) :=
  (rfl)

/-- `leonPerronSqrt π lam` fixes `constOne π`. -/
@[simp]
theorem leonPerronSqrt_constOne (π : Measure 𝒳) [IsProbabilityMeasure π] (lam : ℝ) :
    leonPerronSqrt π lam (constOne π) = constOne π := by
  rw [leonPerronSqrt_def, add_apply, FunLike.coe_smul, Pi.smul_apply, sub_apply,
    one_apply_eq_self, constProj_constOne, sub_self, smul_zero, add_zero]

/-- `leonPerronSqrt π lam` is self-adjoint for every real `lam`. -/
theorem isSelfAdjoint_leonPerronSqrt (π : Measure 𝒳) [IsProbabilityMeasure π] (lam : ℝ) :
    IsSelfAdjoint (leonPerronSqrt π lam) := by
  rw [leonPerronSqrt_def]
  refine (isSelfAdjoint_constProj π).add ?_
  rw [ContinuousLinearMap.isSelfAdjoint_iff', ← ContinuousLinearMap.star_eq_adjoint, star_smul,
    Complex.star_def, Complex.conj_ofReal, star_sub, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_one,
    (isSelfAdjoint_constProj π).adjoint_eq]

/-- `leonPerronSqrt π lam` squares to `leonPerronOp π lam` for `0 ≤ lam`. -/
theorem leonPerronSqrt_mul_leonPerronSqrt (π : Measure 𝒳) [IsProbabilityMeasure π]
    {lam : ℝ} (h0 : 0 ≤ lam) :
    leonPerronSqrt π lam * leonPerronSqrt π lam = leonPerronOp π lam := by
  simp only [leonPerronSqrt_def, leonPerronOp_def, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, constProj_mul_constProj, constProj_mul_one_sub, one_sub_mul_constProj,
    one_sub_mul_one_sub, smul_smul, smul_zero, add_zero, zero_add]
  congr 2
  exact_mod_cast Real.mul_self_sqrt h0

/-- The contraction factor `K` in the León–Perron factorization `P = Q_λ^{1/2} K Q_λ^{1/2}`,
defined as `Π + λ⁻¹ (P - Π)` for `λ ≠ 0` and `I` for `λ = 0`. -/
def contractionFactorOp (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π) (lam : ℝ) :
    Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π :=
  if lam = 0 then 1 else constProj π + ((lam⁻¹ : ℝ) : ℂ) • (markovOp P π hπ - constProj π)

/-- Definition lemma for `contractionFactorOp`. -/
theorem contractionFactorOp_def (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π) (lam : ℝ) :
    contractionFactorOp P π hπ lam =
      if lam = 0 then 1 else constProj π + ((lam⁻¹ : ℝ) : ℂ) • (markovOp P π hπ - constProj π) :=
  (rfl)

/-- `contractionFactorOp P π hπ lam` fixes `constOne π`. -/
@[simp]
theorem contractionFactorOp_constOne (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π) (lam : ℝ) :
    contractionFactorOp P π hπ lam (constOne π) = constOne π := by
  rw [contractionFactorOp_def]
  split_ifs
  · simp
  · rw [add_apply, FunLike.coe_smul, Pi.smul_apply, sub_apply, markovOp_constOne,
      constProj_constOne, sub_self, smul_zero, add_zero]

/-- For any `lam ≥ ‖P - Π‖` with `0 ≤ lam`, `contractionFactorOp P π hπ lam` is nonexpansive:
`‖K‖ ≤ 1`. -/
theorem norm_contractionFactorOp_le_one (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π)
    {lam : ℝ} (h0 : 0 ≤ lam) (hlam : ‖markovOp P π hπ - constProj π‖ ≤ lam) :
    ‖contractionFactorOp P π hπ lam‖ ≤ 1 := by
  rw [contractionFactorOp_def]
  split_ifs with hzero
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h ↦ by simp
  · have hpos : 0 < lam := lt_of_le_of_ne h0 (Ne.symm hzero)
    set T : Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π := ((lam⁻¹ : ℝ) : ℂ) • (markovOp P π hπ - constProj π)
    have hLT : constProj π * T = 0 := by
      ext h : 1
      change constProj π (((lam⁻¹ : ℝ) : ℂ) • (markovOp P π hπ - constProj π) h) = 0
      rw [map_smul]
      have h0' : constProj π ((markovOp P π hπ - constProj π) h) = 0 := by
        change (constProj π * (markovOp P π hπ - constProj π)) h = 0
        rw [mul_sub, constProj_mul_markovOp, constProj_mul_constProj, sub_self, zero_apply]
      rw [h0', smul_zero]
    have hRT : T * constProj π = 0 := by
      ext h : 1
      change ((lam⁻¹ : ℝ) : ℂ) • ((markovOp P π hπ - constProj π) (constProj π h)) = 0
      have h0' : (markovOp P π hπ - constProj π) (constProj π h) = 0 := by
        change ((markovOp P π hπ - constProj π) * constProj π) h = 0
        rw [sub_mul, markovOp_mul_constProj, constProj_mul_constProj, sub_self, zero_apply]
      rw [h0', smul_zero]
    have hT_norm : ‖T‖ ≤ 1 := by
      refine (norm_smul_le ((lam⁻¹ : ℝ) : ℂ) (markovOp P π hπ - constProj π)).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr h0), inv_mul_le_iff₀ hpos, mul_one]
      exact hlam
    exact (norm_constProj_add_of_orth π hLT hRT).trans (max_le le_rfl hT_norm)

/-- For any `lam ≥ ‖P - Π‖` with `0 ≤ lam`, `‖K‖ = 1` (since `K 1 = 1` and `‖1‖ = 1`). -/
theorem norm_contractionFactorOp_eq_one (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π)
    {lam : ℝ} (h0 : 0 ≤ lam) (hlam : ‖markovOp P π hπ - constProj π‖ ≤ lam) :
    ‖contractionFactorOp P π hπ lam‖ = 1 := by
  refine le_antisymm (norm_contractionFactorOp_le_one P π hπ h0 hlam) ?_
  have h1 := (contractionFactorOp P π hπ lam).le_opNorm (constOne π)
  rw [contractionFactorOp_constOne, norm_constOne, mul_one] at h1
  exact h1

/-- León–Perron contraction factorization: `P = Q_λ^{1/2} K Q_λ^{1/2}` whenever
`0 ≤ lam` and `‖P - Π‖ ≤ lam`. -/
theorem markovOp_eq_leonPerronSqrt_mul_contractionFactorOp (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π)
    {lam : ℝ} (h0 : 0 ≤ lam) (hlam : ‖markovOp P π hπ - constProj π‖ ≤ lam) :
    markovOp P π hπ =
      leonPerronSqrt π lam * contractionFactorOp P π hπ lam * leonPerronSqrt π lam := by
  by_cases hzero : lam = 0
  · subst hzero
    have hdiff : markovOp P π hπ - constProj π = 0 :=
      norm_le_zero_iff.mp hlam
    have hP : markovOp P π hπ = constProj π := sub_eq_zero.mp hdiff
    simp [hP, leonPerronSqrt_def, contractionFactorOp_def]
  · have hK : contractionFactorOp P π hπ lam =
        constProj π + ((lam⁻¹ : ℝ) : ℂ) • (markovOp P π hπ - constProj π) := by
      rw [contractionFactorOp_def, ite_eq_right]
      exact fun h ↦ absurd h hzero
    set D : Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π := markovOp P π hπ - constProj π
    set R : Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π := 1 - constProj π
    have hPD : constProj π * D = 0 := by simp [D, mul_sub]
    have hDP : D * constProj π = 0 := by simp [D, sub_mul]
    have hRD : R * D = D := by rw [sub_mul, one_mul, hPD, sub_zero]
    have hDR : D * R = D := by rw [mul_sub, mul_one, hDP, sub_zero]
    have h1 : (constProj π + (Real.sqrt lam : ℂ) • R) *
        (constProj π + ((lam⁻¹ : ℝ) : ℂ) • D) =
        constProj π + ((Real.sqrt lam * lam⁻¹ : ℝ) : ℂ) • D := by
      rw [add_mul, mul_add, mul_add, constProj_mul_constProj, mul_smul_comm, hPD, smul_zero,
        smul_mul_assoc, one_sub_mul_constProj, smul_zero, smul_mul_assoc, mul_smul_comm, hRD,
        smul_smul, add_zero, zero_add]
      push_cast
      rfl
    have h2 : (constProj π + ((Real.sqrt lam * lam⁻¹ : ℝ) : ℂ) • D) *
        (constProj π + (Real.sqrt lam : ℂ) • R) =
        constProj π + D := by
      rw [add_mul, mul_add, mul_add, constProj_mul_constProj, mul_smul_comm, constProj_mul_one_sub,
        smul_zero, smul_mul_assoc, hDP, smul_zero, smul_mul_assoc, mul_smul_comm, hDR,
        smul_smul, add_zero, zero_add]
      have hscalar : ((Real.sqrt lam * lam⁻¹ : ℝ) : ℂ) * (Real.sqrt lam : ℂ) = 1 := by
        have hr : Real.sqrt lam * lam⁻¹ * Real.sqrt lam = 1 := by
          calc
            Real.sqrt lam * lam⁻¹ * Real.sqrt lam =
                (Real.sqrt lam * Real.sqrt lam) * lam⁻¹ := by ring
            _ = lam * lam⁻¹ := by rw [Real.mul_self_sqrt h0]
            _ = 1 := mul_inv_cancel₀ hzero
        exact_mod_cast hr
      rw [hscalar, one_smul]
    rw [hK, leonPerronSqrt_def]
    change markovOp P π hπ =
      (constProj π + (Real.sqrt lam : ℂ) • R) *
        (constProj π + ((lam⁻¹ : ℝ) : ℂ) • D) *
        (constProj π + (Real.sqrt lam : ℂ) • R)
    rw [h1, h2]
    simp [D]

end MarkovOperators

end

end Papers.arxiv_2609_23098
