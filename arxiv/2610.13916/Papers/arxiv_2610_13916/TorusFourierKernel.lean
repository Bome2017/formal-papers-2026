module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksii Kachaiev, Luc Brogat-Motte, Silvia
   Villa, Lorenzo Rosasco, "Markov Chain Convergence in Kernel-Induced Geometry",
   arXiv:2610.13916 (v1), https://arxiv.org/abs/2610.13916. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.SpectralGapBernstein.MarkovL2
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Papers.arxiv_2610_13916.IntegralProbabilityMetric

import PaperLib.Analysis.PositiveDefinite.Aronszajn
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Probability.Kernel.Composition.MapComap
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Torus Fourier Kernels and Drift--Noise Factorization

This module formalizes Appendix B.1 and the drift--noise factorization remark of
Kachaiev, Brogat-Motte, Villa, and Rosasco (`arXiv:2610.13916v1`) on the flat torus
`UnitAddTorus ι`:

1. **Torus Fourier kernels and Hilbert-scale power norms (`IsSymmetricFourierWeight`,
   `torusFourierKernel`, `torusFourierFeature`, `centeredTorusFourierKernel`, `fourierScaleConst`,
   `fourierScaleNormSq`, `fourierSignedDualNormSq`)**: continuity, symmetry, complex Fourier series
   representation, positive semidefiniteness, canonical Kolmogorov feature map, centering by
   removing the constant mode, Cauchy--Schwarz uniform Fourier embedding, and measure dual-norm /
   MMD bounds $\|\delta_x - \pi\|_{-\alpha} = \kappa_\alpha$ and
   $\|\mu - \pi\|_{-\alpha} \le \kappa_\alpha$.
2. **Additive-group drift--noise factorization (`driftNoiseKernel`, `koopmanFun`,
   `noiseConvFun`)**: factorization $P = U_F \circ Q_\xi$ and operator-norm submultiplicativity
   $\|U_F \circ_L Q_\xi\| \le \|U_F\|\,\|Q_\xi\|$.

## Source correspondence

- `fourier.tex`:
  - `\label{app:fourier-common}`, `\label{eq:fourier-general-kernel}`,
    `\label{eq:fourier-power-norm}`, `\label{eq:fourier-embedding-constant}`,
    `\label{eq:fourier-uniform-embedding}`, `\label{eq:fourier-measure-bound}`:
    `IsSymmetricFourierWeight`, `torusFourierKernel`, `torusFourierKernel_eq_complex_tsum`,
    `posSemidef_torusFourierKernel`, `torusFourierFeature`, `centeredTorusFourierKernel`,
    `centeredTorusFourierKernel_eq_sub`, `fourierScaleConst`, `fourierScaleNormSq`,
    `tsum_norm_mFourierCoeff_le`, `norm_apply_le_fourierScaleConst_mul`,
    `fourierSignedDualNormSq_dirac_volume`, `fourierSignedDualNormSq_prob_volume_le`.
  - `\label{rem:drift-noise}`: `driftNoiseKernel`, `koopmanFun`, `noiseConvFun`,
    `markovBochnerFun_driftNoiseKernel`, `opNorm_koopman_comp_noiseConv_le`,
    `fourierScaleNormSq_koopmanFun_add`.

-/

public section

noncomputable section

open ComplexConjugate Filter InnerProductSpace ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2610_13916

open MeasureTheory

/-! ### 1. Torus Fourier kernel, canonical feature map, and Hilbert-scale power norm -/

section TorusFourierKernel

variable {ι : Type*}

/-- Symmetric summable Fourier weight sequence: $a_0 \ge 0$, $a_m > 0$ ($m \ne 0$),
$a_{-m} = a_m$, and $\sum_m a_m < \infty$. -/
def IsSymmetricFourierWeight (a : (ι → ℤ) → ℝ) : Prop :=
  0 ≤ a 0 ∧ (∀ m, m ≠ 0 → 0 < a m) ∧ (∀ m, a (-m) = a m) ∧ Summable a

theorem isSymmetricFourierWeight_def (a : (ι → ℤ) → ℝ) :
    IsSymmetricFourierWeight a =
      (0 ≤ a 0 ∧ (∀ m, m ≠ 0 → 0 < a m) ∧ (∀ m, a (-m) = a m) ∧ Summable a) := by rfl

@[simp, grind =]
theorem isSymmetricFourierWeight_iff {a : (ι → ℤ) → ℝ} :
    IsSymmetricFourierWeight a ↔
      0 ≤ a 0 ∧ (∀ m, m ≠ 0 → 0 < a m) ∧ (∀ m, a (-m) = a m) ∧ Summable a := by rfl

theorem IsSymmetricFourierWeight.pos {a : (ι → ℤ) → ℝ}
    (ha : IsSymmetricFourierWeight a) {m : ι → ℤ} (hm : m ≠ 0) : 0 < a m := ha.2.1 m hm

theorem IsSymmetricFourierWeight.nonneg {a : (ι → ℤ) → ℝ}
    (ha : IsSymmetricFourierWeight a) (m : ι → ℤ) : 0 ≤ a m := by
  classical exact if hm : m = 0 then hm ▸ ha.1 else (ha.pos hm).le

theorem IsSymmetricFourierWeight.neg_eq {a : (ι → ℤ) → ℝ}
    (ha : IsSymmetricFourierWeight a) (m : ι → ℤ) : a (-m) = a m := ha.2.2.1 m

theorem IsSymmetricFourierWeight.summable {a : (ι → ℤ) → ℝ}
    (ha : IsSymmetricFourierWeight a) : Summable a := ha.2.2.2

private lemma hasSum_sum_elim {α : Type*} {f g : α → ℝ} {sf sg : ℝ}
    (hf : HasSum f sf) (hg : HasSum g sg) : HasSum (Sum.elim f g) (sf + sg) := by
  let f' : α ⊕ α → ℝ := fun s ↦ match s with | Sum.inl m => f m | Sum.inr _ => 0
  let g' : α ⊕ α → ℝ := fun s ↦ match s with | Sum.inl _ => 0 | Sum.inr m => g m
  have hf' : HasSum f' sf := (Sum.inl_injective.hasSum_iff (fun s hs ↦ by
    cases s with
    | inl m => exact (hs ⟨m, rfl⟩).elim
    | inr _ => rfl)).1 hf
  have hg' : HasSum g' sg := (Sum.inr_injective.hasSum_iff (fun s hs ↦ by
    cases s with
    | inl _ => rfl
    | inr m => exact (hs ⟨m, rfl⟩).elim)).1 hg
  have helim : f' + g' = Sum.elim f g := funext fun s ↦ by
    cases s <;> simp [f', g']
  exact helim ▸ hf'.add hg'

private lemma hasSum_zero_add_subtype_ne {α E : Type*} [Zero α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {f : α → E} {s : E}
    (hf : HasSum (fun m : {m : α // m ≠ 0} ↦ f m.1) s) : HasSum f (f 0 + s) := by
  classical
  let f₀ : α → E := fun m ↦ if m = 0 then f 0 else 0
  let f₁ : α → E := fun m ↦ if m = 0 then 0 else f m
  have hinj : Function.Injective (Subtype.val : {m : α // m ≠ 0} → α) := Subtype.val_injective
  have hf₁ : HasSum f₁ s := (hinj.hasSum_iff (fun m hm ↦ by
      have hm0 : m = 0 := by by_contra hne; exact hm ⟨⟨m, hne⟩, rfl⟩
      simp [f₁, hm0])).1 (by convert hf using 1; ext ⟨m, hm⟩; simp [f₁, hm])
  have hsum_eq : f₀ + f₁ = f := funext fun m ↦ by by_cases hm : m = 0 <;> simp [f₀, f₁, hm]
  have hf₀ : HasSum f₀ (f 0) := by simpa [f₀] using hasSum_ite_eq (0 : α) (f 0)
  exact hsum_eq ▸ hf₀.add hf₁

private lemma tsum_eq_zero_add_subtype_ne {α E : Type*} [Zero α] [AddCommGroup E]
    [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E] [T2Space E]
    {f : α → E} (hf : Summable f) : (∑' m : α, f m) = f 0 + ∑' m : {m : α // m ≠ 0}, f m.1 :=
  hf.hasSum.unique (hasSum_zero_add_subtype_ne (hf.comp_injective Subtype.val_injective).hasSum)

/-- Embedding constant $\kappa_\alpha := (\sum_{m \ne 0} a_m^\alpha)^{1/2}$. -/
def fourierScaleConst (a : (ι → ℤ) → ℝ) (α : ℝ) : ℝ :=
  Real.sqrt (∑' m : {m : ι → ℤ // m ≠ 0}, a m.1 ^ α)

theorem fourierScaleConst_def (a : (ι → ℤ) → ℝ) (α : ℝ) :
    fourierScaleConst a α = Real.sqrt (∑' m : {m : ι → ℤ // m ≠ 0}, a m.1 ^ α) := by rfl

theorem fourierScaleConst_nonneg (a : (ι → ℤ) → ℝ) (α : ℝ) : 0 ≤ fourierScaleConst a α :=
  Real.sqrt_nonneg _

theorem fourierScaleConst_sq {a : (ι → ℤ) → ℝ} (ha : ∀ m, m ≠ 0 → 0 ≤ a m) (α : ℝ) :
    fourierScaleConst a α ^ 2 = ∑' m : {m : ι → ℤ // m ≠ 0}, a m.1 ^ α :=
  Real.sq_sqrt (_root_.tsum_nonneg fun m ↦ Real.rpow_nonneg (ha m.1 m.2) α)

section FintypeTorus

variable [Fintype ι]

/-- Evaluation of `UnitAddTorus.mFourier m` at `0`. -/
theorem mFourier_apply_zero (m : ι → ℤ) :
    UnitAddTorus.mFourier m (0 : UnitAddTorus ι) = 1 := by
  have hne : UnitAddTorus.mFourier m (0 : UnitAddTorus ι) ≠ 0 := by
    rw [← norm_ne_zero_iff, UnitAddTorus.norm_mFourier_apply]; exact one_ne_zero
  exact mul_left_cancel₀ hne
    (by rw [← UnitAddTorus.mFourier_apply_add, add_zero, mul_one])

/-- Evaluation of `UnitAddTorus.mFourier m` at `-y`. -/
theorem mFourier_apply_neg (m : ι → ℤ) (y : UnitAddTorus ι) :
    UnitAddTorus.mFourier m (-y) = conj (UnitAddTorus.mFourier m y) := by
  have hne : UnitAddTorus.mFourier m y ≠ 0 := by
    rw [← norm_ne_zero_iff, UnitAddTorus.norm_mFourier_apply]; exact one_ne_zero
  refine mul_left_cancel₀ hne ?_
  rw [← UnitAddTorus.mFourier_apply_add, add_neg_cancel, mFourier_apply_zero,
    Complex.mul_conj', UnitAddTorus.norm_mFourier_apply, Complex.ofReal_one, one_pow]

private lemma mFourier_apply_sub (m : ι → ℤ) (x y : UnitAddTorus ι) :
    UnitAddTorus.mFourier m (x - y) =
      UnitAddTorus.mFourier m x * conj (UnitAddTorus.mFourier m y) := by
  rw [sub_eq_add_neg, UnitAddTorus.mFourier_apply_add, mFourier_apply_neg]

private lemma abs_mFourier_re_le_one (m : ι → ℤ) (z : UnitAddTorus ι) :
    |(UnitAddTorus.mFourier m z).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans_eq (UnitAddTorus.norm_mFourier_apply m z)

private lemma abs_mFourier_im_le_one (m : ι → ℤ) (z : UnitAddTorus ι) :
    |(UnitAddTorus.mFourier m z).im| ≤ 1 :=
  (Complex.abs_im_le_norm _).trans_eq (UnitAddTorus.norm_mFourier_apply m z)

/-- Real translation-invariant Fourier kernel
$k_a(x, y) := \sum_{m \in \mathbb{Z}^\iota} a_m \mathrm{Re}(e^{2\pi i m \cdot (x - y)})$. -/
def torusFourierKernel (a : (ι → ℤ) → ℝ) (x y : UnitAddTorus ι) : ℝ :=
  ∑' m : ι → ℤ, a m * (UnitAddTorus.mFourier m (x - y)).re

theorem torusFourierKernel_def (a : (ι → ℤ) → ℝ) (x y : UnitAddTorus ι) :
    torusFourierKernel a x y = ∑' m : ι → ℤ, a m * (UnitAddTorus.mFourier m (x - y)).re := by rfl

@[grind =]
theorem torusFourierKernel_apply (a : (ι → ℤ) → ℝ) (x y : UnitAddTorus ι) :
    torusFourierKernel a x y = ∑' m : ι → ℤ, a m * (UnitAddTorus.mFourier m (x - y)).re := by rfl

theorem torusFourierKernel_symm (a : (ι → ℤ) → ℝ) (x y : UnitAddTorus ι) :
    torusFourierKernel a x y = torusFourierKernel a y x := by
  rw [torusFourierKernel_def, torusFourierKernel_def]
  exact tsum_congr fun m ↦ congrArg (a m * ·)
    (by rw [show y - x = -(x - y) by abel, mFourier_apply_neg, Complex.conj_re])

@[simp, grind =]
theorem torusFourierKernel_self (a : (ι → ℤ) → ℝ) (x : UnitAddTorus ι) :
    torusFourierKernel a x x = ∑' m : ι → ℤ, a m := by
  rw [torusFourierKernel_def]
  exact tsum_congr fun m ↦ by rw [sub_self, mFourier_apply_zero, Complex.one_re, mul_one]

theorem continuous_torusFourierKernel {a : (ι → ℤ) → ℝ} (ha : IsSymmetricFourierWeight a) :
    Continuous (Function.uncurry (torusFourierKernel a)) := by
  refine continuous_tsum (fun m ↦ continuous_const.mul (Complex.continuous_re.comp
    ((UnitAddTorus.mFourier m).continuous.comp (continuous_fst.sub continuous_snd))))
    ha.summable fun m p ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha.nonneg m)]
  exact mul_le_of_le_one_right (ha.nonneg m) (abs_mFourier_re_le_one m _)

/-- Complex Fourier series identity
$(k_a(x, y) : \mathbb{C}) = \sum_{m \in \mathbb{Z}^\iota} a_m e^{2\pi i m \cdot (x - y)}$. -/
theorem torusFourierKernel_eq_complex_tsum {a : (ι → ℤ) → ℝ}
    (ha : IsSymmetricFourierWeight a) (x y : UnitAddTorus ι) :
    (torusFourierKernel a x y : ℂ) =
      ∑' m : ι → ℤ, (a m : ℂ) * UnitAddTorus.mFourier m (x - y) := by
  let F : (ι → ℤ) → ℂ := fun m ↦ (a m : ℂ) * UnitAddTorus.mFourier m (x - y)
  have hF : Summable F := Summable.of_norm_bounded ha.summable fun m ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha.nonneg m),
      UnitAddTorus.norm_mFourier_apply, mul_one]
  have hFneg : Summable (fun m : ι → ℤ ↦ F (-m)) := hF.comp_injective neg_injective
  have hpair (m : ι → ℤ) :
      F m + F (-m) = 2 * ((a m * (UnitAddTorus.mFourier m (x - y)).re : ℝ) : ℂ) := by
    dsimp only [F]
    rw [ha.neg_eq m, UnitAddTorus.mFourier_neg,
      show (a m : ℂ) * conj (UnitAddTorus.mFourier m (x - y)) =
        conj ((a m : ℂ) * UnitAddTorus.mFourier m (x - y)) by rw [map_mul, Complex.conj_ofReal],
      Complex.add_conj, Complex.re_ofReal_mul]
    push_cast; ring
  apply mul_left_cancel₀ (two_ne_zero' ℂ)
  calc 2 * (torusFourierKernel a x y : ℂ) = ∑' m, (F m + F (-m)) := by
        rw [torusFourierKernel_def, Complex.ofReal_tsum, ← tsum_mul_left]
        exact tsum_congr fun m ↦ (hpair m).symm
    _ = 2 * ∑' m, F m := by
        rw [hF.tsum_add hFneg]
        change (∑' b, F b) + (∑' b, F ((Equiv.neg (ι → ℤ)) b)) = 2 * ∑' m, F m
        rw [(Equiv.neg (ι → ℤ)).tsum_eq F, two_mul]

private def torusRealSeqCoord (a : (ι → ℤ) → ℝ) (x : UnitAddTorus ι) :
    (ι → ℤ) ⊕ (ι → ℤ) → ℝ
  | Sum.inl m => Real.sqrt (a m) * (UnitAddTorus.mFourier m x).re
  | Sum.inr m => Real.sqrt (a m) * (UnitAddTorus.mFourier m x).im

private def torusRealSeqFeature {a : (ι → ℤ) → ℝ}
    (ha_nn : ∀ m, 0 ≤ a m) (ha_sum : Summable a) (x : UnitAddTorus ι) :
    lp (fun _ : (ι → ℤ) ⊕ (ι → ℤ) ↦ ℝ) 2 :=
  ⟨torusRealSeqCoord a x, (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr (by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun s ↦ ?_)
      (hasSum_sum_elim ha_sum.hasSum ha_sum.hasSum).summable
    rcases s with m | m <;> dsimp only [torusRealSeqCoord, Sum.elim_inl, Sum.elim_inr] <;>
      rw [mul_pow, Real.sq_sqrt (ha_nn m)]
    · exact mul_le_of_le_one_right (ha_nn m)
        ((sq_le_one_iff_abs_le_one _).mpr (abs_mFourier_re_le_one m x))
    · exact mul_le_of_le_one_right (ha_nn m)
        ((sq_le_one_iff_abs_le_one _).mpr (abs_mFourier_im_le_one m x)))⟩

private lemma inner_torusRealSeqFeature {a : (ι → ℤ) → ℝ}
    (ha_nn : ∀ m, 0 ≤ a m) (ha_sum : Summable a) (x y : UnitAddTorus ι) :
    ⟪torusRealSeqFeature ha_nn ha_sum x, torusRealSeqFeature ha_nn ha_sum y⟫_ℝ =
      torusFourierKernel a x y := by
  rw [lp.inner_eq_tsum, torusFourierKernel_def]
  have hre : Summable (fun m ↦ a m * ((UnitAddTorus.mFourier m x).re *
      (UnitAddTorus.mFourier m y).re)) := Summable.of_norm_bounded ha_sum fun m ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha_nn m), abs_mul]
    exact mul_le_of_le_one_right (ha_nn m) ((mul_le_of_le_one_right (abs_nonneg _)
      (abs_mFourier_re_le_one m y)).trans (abs_mFourier_re_le_one m x))
  have him : Summable (fun m ↦ a m * ((UnitAddTorus.mFourier m x).im *
      (UnitAddTorus.mFourier m y).im)) := Summable.of_norm_bounded ha_sum fun m ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha_nn m), abs_mul]
    exact mul_le_of_le_one_right (ha_nn m) ((mul_le_of_le_one_right (abs_nonneg _)
      (abs_mFourier_im_le_one m y)).trans (abs_mFourier_im_le_one m x))
  have helim : (fun s : (ι → ℤ) ⊕ (ι → ℤ) ↦
      ⟪(torusRealSeqFeature ha_nn ha_sum x) s, (torusRealSeqFeature ha_nn ha_sum y) s⟫_ℝ) =
      Sum.elim (fun m ↦ a m * ((UnitAddTorus.mFourier m x).re * (UnitAddTorus.mFourier m y).re))
        (fun m ↦ a m * ((UnitAddTorus.mFourier m x).im * (UnitAddTorus.mFourier m y).im)) := by
    ext (m | m) <;> dsimp only [torusRealSeqFeature, torusRealSeqCoord, RCLike.inner_apply,
      conj_trivial, Sum.elim_inl, Sum.elim_inr]
    · change (Real.sqrt (a m) * (UnitAddTorus.mFourier m y).re) *
          (Real.sqrt (a m) * (UnitAddTorus.mFourier m x).re) = _
      linear_combination ((UnitAddTorus.mFourier m x).re *
        (UnitAddTorus.mFourier m y).re) * Real.mul_self_sqrt (ha_nn m)
    · change (Real.sqrt (a m) * (UnitAddTorus.mFourier m y).im) *
          (Real.sqrt (a m) * (UnitAddTorus.mFourier m x).im) = _
      linear_combination ((UnitAddTorus.mFourier m x).im *
        (UnitAddTorus.mFourier m y).im) * Real.mul_self_sqrt (ha_nn m)
  rw [helim, (hasSum_sum_elim hre.hasSum him.hasSum).tsum_eq, ← hre.tsum_add him]
  exact tsum_congr fun m ↦ by
    rw [mFourier_apply_sub]; simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

theorem posSemidef_torusFourierKernel {a : (ι → ℤ) → ℝ} (ha : IsSymmetricFourierWeight a) :
    Matrix.PosSemidef (torusFourierKernel a) :=
  TauCeti.posSemidef_of_inner_eq (inner_torusRealSeqFeature ha.nonneg ha.summable)

/-- Canonical Kolmogorov reproducing kernel Hilbert space of `torusFourierKernel a`. -/
abbrev TorusFourierRKHS {a : (ι → ℤ) → ℝ} (ha : IsSymmetricFourierWeight a) : Type _ :=
  (posSemidef_torusFourierKernel ha).KolmogorovSpace

/-- Canonical feature map $\phi_a(x) = k_a(x, \cdot)$ into `TorusFourierRKHS ha`. -/
def torusFourierFeature {a : (ι → ℤ) → ℝ} (ha : IsSymmetricFourierWeight a)
    (x : UnitAddTorus ι) : TorusFourierRKHS ha :=
  (posSemidef_torusFourierKernel ha).kolmogorovFeature x

theorem torusFourierFeature_def {a : (ι → ℤ) → ℝ} (ha : IsSymmetricFourierWeight a)
    (x : UnitAddTorus ι) :
    torusFourierFeature ha x = (posSemidef_torusFourierKernel ha).kolmogorovFeature x := by rfl

@[simp, grind =]
theorem inner_torusFourierFeature {a : (ι → ℤ) → ℝ} (ha : IsSymmetricFourierWeight a)
    (x y : UnitAddTorus ι) :
    ⟪torusFourierFeature ha x, torusFourierFeature ha y⟫_ℝ = torusFourierKernel a x y :=
  (posSemidef_torusFourierKernel ha).inner_kolmogorovFeature x y

@[simp, grind =]
theorem norm_torusFourierFeature_sq {a : (ι → ℤ) → ℝ} (ha : IsSymmetricFourierWeight a)
    (x : UnitAddTorus ι) : ‖torusFourierFeature ha x‖ ^ 2 = ∑' m : ι → ℤ, a m := by
  rw [torusFourierFeature_def, (posSemidef_torusFourierKernel ha).norm_kolmogorovFeature_sq,
    RCLike.re_to_real, torusFourierKernel_self]

theorem continuous_torusFourierFeature {a : (ι → ℤ) → ℝ} (ha : IsSymmetricFourierWeight a) :
    Continuous (torusFourierFeature ha) :=
  (posSemidef_torusFourierKernel ha).continuous_kolmogorovFeature
    (continuous_torusFourierKernel ha)

theorem stronglyMeasurable_torusFourierFeature {a : (ι → ℤ) → ℝ}
    (ha : IsSymmetricFourierWeight a) : StronglyMeasurable (torusFourierFeature ha) :=
  (continuous_torusFourierFeature ha).stronglyMeasurable

/-- Haar integral of `UnitAddTorus.mFourier m` vanishes for `m ≠ 0`. -/
theorem integral_mFourier_volume (m : ι → ℤ) :
    ∫ y : UnitAddTorus ι, UnitAddTorus.mFourier m y ∂volume = if m = 0 then 1 else 0 := by
  have h := TauCeti.UnitAddTorus.mFourierCoeff_mFourier (d := ι) 0 (-m)
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, neg_neg,
    UnitAddTorus.mFourier_zero] at h
  simp only [ContinuousMap.one_apply, smul_eq_mul, mul_one] at h
  rw [h, Pi.single_apply]
  by_cases hm : m = 0
  · simp [hm]
  · have hne : (0 : ι → ℤ) ≠ -m := fun h0 ↦ hm (neg_eq_zero.mp h0.symm)
    rw [ite_eq_right_iff.mpr fun h0 ↦ (hm h0).elim,
      ite_eq_right_iff.mpr fun h0 ↦ (hne h0.symm).elim]

/-- Haar integral of `star (UnitAddTorus.mFourier m ·)` vanishes for `m ≠ 0`. -/
theorem integral_star_mFourier_volume {m : ι → ℤ} (hm : m ≠ 0) :
    ∫ y : UnitAddTorus ι, star (UnitAddTorus.mFourier m y) ∂volume = 0 := by
  have h : (fun y : UnitAddTorus ι ↦ star (UnitAddTorus.mFourier m y)) =
      fun y ↦ UnitAddTorus.mFourier (-m) y := funext fun _ ↦ UnitAddTorus.mFourier_neg.symm
  rw [h, integral_mFourier_volume, ite_eq_right_iff.mpr fun h0 ↦ (hm (neg_eq_zero.mp h0)).elim]

theorem integral_torusFourierKernel_right {a : (ι → ℤ) → ℝ} (ha : IsSymmetricFourierWeight a)
    (x : UnitAddTorus ι) : ∫ y : UnitAddTorus ι, torusFourierKernel a x y ∂volume = a 0 := by
  have hint_c : ∫ y : UnitAddTorus ι, (torusFourierKernel a x y : ℂ) ∂volume = (a 0 : ℂ) := by
    have heq : (fun y ↦ (torusFourierKernel a x y : ℂ)) =
        fun y ↦ ∑' m : ι → ℤ, (a m : ℂ) * UnitAddTorus.mFourier m (x - y) :=
      funext (torusFourierKernel_eq_complex_tsum ha x)
    rw [heq, integral_tsum]
    · have hterm (m : ι → ℤ) :
          ∫ y, (a m : ℂ) * UnitAddTorus.mFourier m (x - y) ∂volume =
            if m = 0 then (a 0 : ℂ) else 0 := by
        have hsub : (fun y ↦ (a m : ℂ) * UnitAddTorus.mFourier m (x - y)) =
            fun y ↦ ((a m : ℂ) * UnitAddTorus.mFourier m x) * UnitAddTorus.mFourier (-m) y :=
          funext fun y ↦ by rw [mFourier_apply_sub, ← UnitAddTorus.mFourier_neg, mul_assoc]
        rw [hsub, integral_const_mul, integral_mFourier_volume]
        split_ifs with hneg hm hm
        · subst hm; simp [UnitAddTorus.mFourier_zero]
        · exact (hm (neg_eq_zero.mp hneg)).elim
        · exact (hneg (neg_eq_zero.mpr hm)).elim
        · rw [mul_zero]
      simp_rw [hterm, tsum_ite_eq]
    · exact fun m ↦ (continuous_const.mul ((UnitAddTorus.mFourier m).continuous.comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable
    · have hen (m : ι → ℤ) :
          (∫⁻ y, ‖(a m : ℂ) * UnitAddTorus.mFourier m (x - y)‖ₑ ∂volume) =
            ENNReal.ofReal (a m) := by
        have hc : (fun y ↦ ‖(a m : ℂ) * UnitAddTorus.mFourier m (x - y)‖ₑ) =
            fun _ ↦ ENNReal.ofReal (a m) := funext fun y ↦ by
          rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (ha.nonneg m), UnitAddTorus.norm_mFourier_apply, mul_one]
        rw [hc, lintegral_const, measure_univ, mul_one]
      simp_rw [hen, ← ENNReal.ofReal_tsum_of_nonneg ha.nonneg ha.summable]
      exact ENNReal.ofReal_ne_top
  have hre := congrArg Complex.re hint_c
  have hint_k : Integrable (fun y : UnitAddTorus ι ↦ torusFourierKernel a x y) volume :=
    ((continuous_torusFourierKernel ha).comp
      (Continuous.prodMk_right x)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change (∫ y : UnitAddTorus ι, Complex.ofRealCLM (torusFourierKernel a x y) ∂volume).re =
    (a 0 : ℂ).re at hre
  rw [Complex.ofRealCLM.integral_comp_comm hint_k] at hre
  simpa using hre

/-- Centered Fourier kernel
$\overline{k}_a(x, y) := \sum_{m \ne 0} a_m \mathrm{Re}(e^{2\pi i m \cdot (x - y)})$. -/
def centeredTorusFourierKernel (a : (ι → ℤ) → ℝ) (x y : UnitAddTorus ι) : ℝ :=
  ∑' m : {m : ι → ℤ // m ≠ 0}, a m.1 * (UnitAddTorus.mFourier m.1 (x - y)).re

theorem centeredTorusFourierKernel_def (a : (ι → ℤ) → ℝ) (x y : UnitAddTorus ι) :
    centeredTorusFourierKernel a x y =
      ∑' m : {m : ι → ℤ // m ≠ 0}, a m.1 * (UnitAddTorus.mFourier m.1 (x - y)).re := by rfl

theorem centeredTorusFourierKernel_eq_sub {a : (ι → ℤ) → ℝ} (ha : IsSymmetricFourierWeight a)
    (x y : UnitAddTorus ι) :
    centeredTorusFourierKernel a x y = torusFourierKernel a x y - a 0 := by
  have hg : Summable (fun m : ι → ℤ ↦ a m * (UnitAddTorus.mFourier m (x - y)).re) :=
    Summable.of_norm_bounded ha.summable fun m ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha.nonneg m)]
      exact mul_le_of_le_one_right (ha.nonneg m) (abs_mFourier_re_le_one m _)
  have hsplit := tsum_eq_zero_add_subtype_ne hg
  rw [UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, Complex.one_re, mul_one] at hsplit
  rw [torusFourierKernel_def, centeredTorusFourierKernel_def, hsplit]; ring

/-- Centered power-scale Fourier weight $m \mapsto 0$ ($m = 0$), $a_m^\alpha$ ($m \ne 0$). -/
def scaleFourierWeight (a : (ι → ℤ) → ℝ) (α : ℝ) (m : ι → ℤ) : ℝ :=
  if m = 0 then 0 else a m ^ α

theorem isSymmetricFourierWeight_scaleFourierWeight {a : (ι → ℤ) → ℝ}
    (ha : IsSymmetricFourierWeight a) {α : ℝ}
    (hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ a m.1 ^ α) :
    IsSymmetricFourierWeight (scaleFourierWeight a α) := by
  refine ⟨by simp [scaleFourierWeight], fun m hm ↦ ?_, fun m ↦ ?_, ?_⟩
  · simp only [scaleFourierWeight, ite_eq_right_iff.mpr fun h ↦ (hm h).elim]
    exact Real.rpow_pos_of_pos (ha.pos hm) α
  · simp only [scaleFourierWeight]
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 (neg_eq_zero.mp h1)).elim
    · exact (h1 (neg_eq_zero.mpr h2)).elim
    · rw [ha.neg_eq m]
  · have hsub : HasSum (fun m : {m : ι → ℤ // m ≠ 0} ↦ scaleFourierWeight a α m.1)
        (∑' m : {m : ι → ℤ // m ≠ 0}, a m.1 ^ α) := by
      convert hκ.hasSum using 1; ext m; simp [scaleFourierWeight, m.2]
    exact (hasSum_zero_add_subtype_ne hsub).summable

/-- Canonical Kolmogorov feature map $\overline{\phi}_{a, \alpha}$ of the centered power-scale
kernel $\overline{k}_{a, \alpha}(x, y) = \sum_{m \ne 0} a_m^\alpha e^{2\pi i m \cdot (x - y)}$. -/
def fourierScaleFeature {a : (ι → ℤ) → ℝ} (ha : IsSymmetricFourierWeight a) {α : ℝ}
    (hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ a m.1 ^ α) :
    UnitAddTorus ι → TorusFourierRKHS (isSymmetricFourierWeight_scaleFourierWeight ha hκ) :=
  torusFourierFeature (isSymmetricFourierWeight_scaleFourierWeight ha hκ)

theorem fourierScaleFeature_def {a : (ι → ℤ) → ℝ} (ha : IsSymmetricFourierWeight a) {α : ℝ}
    (hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ a m.1 ^ α) :
    fourierScaleFeature ha hκ =
      torusFourierFeature (isSymmetricFourierWeight_scaleFourierWeight ha hκ) := by rfl

theorem inner_fourierScaleFeature {a : (ι → ℤ) → ℝ} (ha : IsSymmetricFourierWeight a) {α : ℝ}
    (hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ a m.1 ^ α) (x y : UnitAddTorus ι) :
    ⟪fourierScaleFeature ha hκ x, fourierScaleFeature ha hκ y⟫_ℝ =
      torusFourierKernel (scaleFourierWeight a α) x y := by
  rw [fourierScaleFeature]; exact inner_torusFourierFeature _ x y

theorem continuous_fourierScaleFeature {a : (ι → ℤ) → ℝ} (ha : IsSymmetricFourierWeight a)
    {α : ℝ} (hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ a m.1 ^ α) :
    Continuous (fourierScaleFeature ha hκ) := by
  rw [fourierScaleFeature]; exact continuous_torusFourierFeature _

theorem stronglyMeasurable_fourierScaleFeature {a : (ι → ℤ) → ℝ}
    (ha : IsSymmetricFourierWeight a) {α : ℝ}
    (hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ a m.1 ^ α) :
    StronglyMeasurable (fourierScaleFeature ha hκ) := by
  rw [fourierScaleFeature]; exact stronglyMeasurable_torusFourierFeature _

theorem norm_fourierScaleFeature {a : (ι → ℤ) → ℝ} (ha : IsSymmetricFourierWeight a) {α : ℝ}
    (hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ a m.1 ^ α) (x : UnitAddTorus ι) :
    ‖fourierScaleFeature ha hκ x‖ = fourierScaleConst a α := by
  have hsub : HasSum (fun m : {m : ι → ℤ // m ≠ 0} ↦ scaleFourierWeight a α m.1)
      (∑' m : {m : ι → ℤ // m ≠ 0}, a m.1 ^ α) := by
    convert hκ.hasSum using 1; ext m; simp [scaleFourierWeight, m.2]
  have hfull := hasSum_zero_add_subtype_ne (f := scaleFourierWeight a α) hsub
  simp only [scaleFourierWeight, ↓reduceIte, zero_add] at hfull
  rw [← Real.sqrt_sq (norm_nonneg _), fourierScaleFeature, norm_torusFourierFeature_sq,
    hfull.tsum_eq, fourierScaleConst_def]

/-- Weighted Hilbert-scale power norm squared
$\|f\|_\alpha^2 := \sum_{m \ne 0} a_m^{-\alpha} |\widehat{f}(m)|^2$. -/
def fourierScaleNormSq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a : (ι → ℤ) → ℝ) (α : ℝ) (f : UnitAddTorus ι → E) : ℝ :=
  ∑' m : {m : ι → ℤ // m ≠ 0}, a m.1 ^ (-α) * ‖UnitAddTorus.mFourierCoeff f m.1‖ ^ 2

theorem fourierScaleNormSq_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a : (ι → ℤ) → ℝ) (α : ℝ) (f : UnitAddTorus ι → E) :
    fourierScaleNormSq a α f =
      ∑' m : {m : ι → ℤ // m ≠ 0}, a m.1 ^ (-α) * ‖UnitAddTorus.mFourierCoeff f m.1‖ ^ 2 := by
  rfl

/-- Cauchy--Schwarz Fourier series bound $\sum_{m \ne 0} |\widehat{f}(m)| \le
\kappa_\alpha \|f\|_\alpha$. -/
theorem tsum_norm_mFourierCoeff_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a : (ι → ℤ) → ℝ} (ha : ∀ m, m ≠ 0 → 0 < a m) {α : ℝ}
    (hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ a m.1 ^ α) {f : UnitAddTorus ι → E}
    (hf : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦
      a m.1 ^ (-α) * ‖UnitAddTorus.mFourierCoeff f m.1‖ ^ 2) :
    Summable (fun m : {m : ι → ℤ // m ≠ 0} ↦ ‖UnitAddTorus.mFourierCoeff f m.1‖) ∧
      (∑' m : {m : ι → ℤ // m ≠ 0}, ‖UnitAddTorus.mFourierCoeff f m.1‖) ≤
        fourierScaleConst a α * Real.sqrt (fourierScaleNormSq a α f) := by
  have hu_sq (m : {m : ι → ℤ // m ≠ 0}) : (a m.1 ^ (α / 2)) ^ 2 = a m.1 ^ α := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (ha m.1 m.2).le]; congr 1; norm_num
  have hv_sq (m : {m : ι → ℤ // m ≠ 0}) :
      (a m.1 ^ (-α / 2) * ‖UnitAddTorus.mFourierCoeff f m.1‖) ^ 2 =
        a m.1 ^ (-α) * ‖UnitAddTorus.mFourierCoeff f m.1‖ ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast (a m.1 ^ (-α / 2)), ← Real.rpow_mul (ha m.1 m.2).le]
    congr 2; norm_num
  let u : lp (fun _ : {m : ι → ℤ // m ≠ 0} ↦ ℝ) 2 := ⟨fun m ↦ a m.1 ^ (α / 2),
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr (by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, hu_sq] using hκ)⟩
  let v : lp (fun _ : {m : ι → ℤ // m ≠ 0} ↦ ℝ) 2 :=
    ⟨fun m ↦ a m.1 ^ (-α / 2) * ‖UnitAddTorus.mFourierCoeff f m.1‖,
      (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr (by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, hv_sq] using hf)⟩
  have huv_eq : (fun m : {m : ι → ℤ // m ≠ 0} ↦ ⟪u m, v m⟫_ℝ) =
      fun m ↦ ‖UnitAddTorus.mFourierCoeff f m.1‖ := funext fun m ↦ by
    change (a m.1 ^ (-α / 2) * ‖UnitAddTorus.mFourierCoeff f m.1‖) * a m.1 ^ (α / 2) = _
    rw [mul_comm, ← mul_assoc, mul_comm (a m.1 ^ (α / 2)), ← Real.rpow_add (ha m.1 m.2),
      show -α / 2 + α / 2 = 0 by ring, Real.rpow_zero, one_mul]
  have hu_norm : ‖u‖ = fourierScaleConst a α := by
    rw [← Real.sqrt_sq (norm_nonneg u), ← real_inner_self_eq_norm_sq, lp.inner_eq_tsum,
      fourierScaleConst_def]
    refine congrArg Real.sqrt (tsum_congr fun m ↦ ?_)
    change (a m.1 ^ (α / 2)) * (a m.1 ^ (α / 2)) = _
    rw [← sq, hu_sq]
  have hv_norm : ‖v‖ = Real.sqrt (fourierScaleNormSq a α f) := by
    rw [← Real.sqrt_sq (norm_nonneg v), ← real_inner_self_eq_norm_sq, lp.inner_eq_tsum,
      fourierScaleNormSq_def]
    refine congrArg Real.sqrt (tsum_congr fun m ↦ ?_)
    change (a m.1 ^ (-α / 2) * ‖UnitAddTorus.mFourierCoeff f m.1‖) *
        (a m.1 ^ (-α / 2) * ‖UnitAddTorus.mFourierCoeff f m.1‖) = _
    rw [← sq, hv_sq]
  refine ⟨huv_eq ▸ lp.summable_inner u v, ?_⟩
  calc (∑' m : {m : ι → ℤ // m ≠ 0}, ‖UnitAddTorus.mFourierCoeff f m.1‖)
      = ⟪u, v⟫_ℝ := by rw [lp.inner_eq_tsum, huv_eq]
    _ ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
    _ = fourierScaleConst a α * Real.sqrt (fourierScaleNormSq a α f) := by rw [hu_norm, hv_norm]

/-- Uniform embedding bound $\|f\|_\infty \le \kappa_\alpha \|f\|_\alpha$ on `UnitAddTorus ι`. -/
theorem norm_apply_le_fourierScaleConst_mul {a : (ι → ℤ) → ℝ} (ha : ∀ m, m ≠ 0 → 0 < a m)
    {α : ℝ} (hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ a m.1 ^ α)
    {f : C(UnitAddTorus ι, ℂ)} (hf0 : UnitAddTorus.mFourierCoeff f 0 = 0)
    (hf : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦
      a m.1 ^ (-α) * ‖UnitAddTorus.mFourierCoeff f m.1‖ ^ 2) (x : UnitAddTorus ι) :
    ‖f x‖ ≤ fourierScaleConst a α * Real.sqrt (fourierScaleNormSq a α f) := by
  obtain ⟨hsum_sub, hcs⟩ := tsum_norm_mFourierCoeff_le ha hκ hf
  have hall : Summable (fun m : ι → ℤ ↦ ‖UnitAddTorus.mFourierCoeff f m‖) :=
    (hasSum_zero_add_subtype_ne (f := fun m ↦ ‖UnitAddTorus.mFourierCoeff f m‖)
      hsum_sub.hasSum).summable
  have hfx := (UnitAddTorus.hasSum_mFourier_series_apply_of_summable hall.of_norm x).tsum_eq
  have hterm : Summable (fun m : ι → ℤ ↦
      ‖UnitAddTorus.mFourierCoeff f m • UnitAddTorus.mFourier m x‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun m ↦ by rw [smul_eq_mul, norm_mul, UnitAddTorus.norm_mFourier_apply, mul_one]) hall
  calc ‖f x‖ ≤ ∑' m : ι → ℤ, ‖UnitAddTorus.mFourierCoeff f m • UnitAddTorus.mFourier m x‖ :=
        hfx ▸ norm_tsum_le_tsum_norm hterm
    _ = ∑' m : ι → ℤ, ‖UnitAddTorus.mFourierCoeff f m‖ := tsum_congr fun m ↦ by
        rw [smul_eq_mul, norm_mul, UnitAddTorus.norm_mFourier_apply, mul_one]
    _ = ∑' m : {m : ι → ℤ // m ≠ 0}, ‖UnitAddTorus.mFourierCoeff f m.1‖ := by
        rw [tsum_eq_zero_add_subtype_ne hall, hf0, norm_zero, zero_add]
    _ ≤ fourierScaleConst a α * Real.sqrt (fourierScaleNormSq a α f) := hcs

/-- Dual Fourier norm squared of $\mu - \nu$:
$\|\mu - \nu\|_{-\alpha}^2 := \sum_{m \ne 0} a_m^\alpha
|\int \overline{e_m}\,\mathrm{d}\mu - \int \overline{e_m}\,\mathrm{d}\nu|^2$. -/
def fourierSignedDualNormSq (a : (ι → ℤ) → ℝ) (α : ℝ)
    (μ ν : Measure (UnitAddTorus ι)) : ℝ :=
  ∑' m : {m : ι → ℤ // m ≠ 0}, a m.1 ^ α *
    ‖∫ x, star (UnitAddTorus.mFourier m.1 x) ∂μ -
      ∫ x, star (UnitAddTorus.mFourier m.1 x) ∂ν‖ ^ 2

theorem fourierSignedDualNormSq_def (a : (ι → ℤ) → ℝ) (α : ℝ)
    (μ ν : Measure (UnitAddTorus ι)) :
    fourierSignedDualNormSq a α μ ν = ∑' m : {m : ι → ℤ // m ≠ 0}, a m.1 ^ α *
      ‖∫ x, star (UnitAddTorus.mFourier m.1 x) ∂μ -
        ∫ x, star (UnitAddTorus.mFourier m.1 x) ∂ν‖ ^ 2 := by rfl

theorem fourierSignedDualNormSq_volume_right (a : (ι → ℤ) → ℝ) (α : ℝ)
    (μ : Measure (UnitAddTorus ι)) :
    fourierSignedDualNormSq a α μ volume =
      ∑' m : {m : ι → ℤ // m ≠ 0},
        a m.1 ^ α * ‖∫ x, star (UnitAddTorus.mFourier m.1 x) ∂μ‖ ^ 2 :=
  tsum_congr fun m ↦ by rw [integral_star_mFourier_volume m.2, sub_zero]

@[simp, grind =]
theorem fourierSignedDualNormSq_dirac_volume {a : (ι → ℤ) → ℝ} (ha : ∀ m, m ≠ 0 → 0 ≤ a m)
    (α : ℝ) (x : UnitAddTorus ι) :
    fourierSignedDualNormSq a α (Measure.dirac x) volume = fourierScaleConst a α ^ 2 := by
  rw [fourierSignedDualNormSq_volume_right, fourierScaleConst_sq ha α]
  exact tsum_congr fun m ↦ by
    rw [integral_dirac, norm_star, UnitAddTorus.norm_mFourier_apply, one_pow, mul_one]

theorem fourierSignedDualNormSq_prob_volume_le {a : (ι → ℤ) → ℝ} (ha : ∀ m, m ≠ 0 → 0 ≤ a m)
    {α : ℝ} (hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ a m.1 ^ α)
    (μ : Measure (UnitAddTorus ι)) [IsProbabilityMeasure μ] :
    fourierSignedDualNormSq a α μ volume ≤ fourierScaleConst a α ^ 2 := by
  rw [fourierSignedDualNormSq_volume_right, fourierScaleConst_sq ha α]
  have hle (m : {m : ι → ℤ // m ≠ 0}) :
      a m.1 ^ α * ‖∫ x, star (UnitAddTorus.mFourier m.1 x) ∂μ‖ ^ 2 ≤ a m.1 ^ α := by
    have hn : ‖∫ x, star (UnitAddTorus.mFourier m.1 x) ∂μ‖ ≤ 1 :=
      (norm_integral_le_integral_norm _).trans (by simp [UnitAddTorus.norm_mFourier_apply])
    exact mul_le_of_le_one_right (Real.rpow_nonneg (ha m.1 m.2) α) (pow_le_one₀ (norm_nonneg _) hn)
  have hsum : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦
      a m.1 ^ α * ‖∫ x, star (UnitAddTorus.mFourier m.1 x) ∂μ‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (Real.rpow_nonneg (ha m.1 m.2) α) (sq_nonneg _))
      hle hκ
  exact hsum.tsum_le_tsum hle hκ

private def lpEvalCLM {J : Type*} (j : J) : lp (fun _ : J ↦ ℝ) 2 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ v j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun v ↦ by
      change ‖v j‖ ≤ 1 * ‖v‖
      rw [one_mul]
      exact lp.norm_apply_le_norm two_ne_zero v j)

theorem mmd_torusFourierFeature_sq {w : (ι → ℤ) → ℝ} (hw : IsSymmetricFourierWeight w)
    (μ ν : Measure (UnitAddTorus ι)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    mmd (torusFourierFeature hw) μ ν ^ 2 = ∑' m : ι → ℤ, w m *
      ‖∫ x, star (UnitAddTorus.mFourier m x) ∂μ -
        ∫ x, star (UnitAddTorus.mFourier m x) ∂ν‖ ^ 2 := by
  let hk := posSemidef_torusFourierKernel hw
  have hkc := continuous_torusFourierKernel hw
  have hμ := hk.integrable_kolmogorovFeature hkc μ
  have hν := hk.integrable_kolmogorovFeature hkc ν
  let Φ := torusRealSeqFeature hw.nonneg hw.summable
  let U := hk.kolmogorovIsometry Φ (inner_torusRealSeqFeature hw.nonneg hw.summable)
  have hΦ_eq : Φ = fun x ↦ U.toContinuousLinearMap (torusFourierFeature hw x) := funext fun x ↦
    (hk.kolmogorovIsometry_apply Φ (inner_torusRealSeqFeature hw.nonneg hw.summable) x).symm
  have hΦ_μ : Integrable Φ μ := hΦ_eq ▸ U.toContinuousLinearMap.integrable_comp hμ
  have hΦ_ν : Integrable Φ ν := hΦ_eq ▸ U.toContinuousLinearMap.integrable_comp hν
  have hμ' : Integrable (torusFourierFeature hw) μ := hμ
  have hν' : Integrable (torusFourierFeature hw) ν := hν
  have hU_sub :
      U (meanEmbedding (torusFourierFeature hw) μ - meanEmbedding (torusFourierFeature hw) ν) =
        (∫ x, Φ x ∂μ) - ∫ x, Φ x ∂ν := by
    rw [map_sub, meanEmbedding_def, meanEmbedding_def]
    change U.toContinuousLinearMap (∫ x, torusFourierFeature hw x ∂μ) -
        U.toContinuousLinearMap (∫ x, torusFourierFeature hw x ∂ν) = _
    rw [← U.toContinuousLinearMap.integral_comp_comm hμ',
      ← U.toContinuousLinearMap.integral_comp_comm hν', ← hΦ_eq]
  rw [mmd_eq_norm_meanEmbedding_sub hμ' hν', ← U.norm_map, hU_sub,
    ← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  have hcoord (σ : Measure (UnitAddTorus ι)) (hσ : Integrable Φ σ)
      (s : (ι → ℤ) ⊕ (ι → ℤ)) : (∫ x, Φ x ∂σ) s = ∫ x, Φ x s ∂σ :=
    ((lpEvalCLM s).integral_comp_comm hσ).symm
  have hpart (g : (ι → ℤ) → UnitAddTorus ι → ℝ)
      (hg_cont : ∀ m, Continuous (g m)) (hg_le : ∀ m x, |g m x| ≤ 1) :
      Summable (fun m : ι → ℤ ↦ w m * (∫ x, g m x ∂μ - ∫ x, g m x ∂ν) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (hw.nonneg m) (sq_nonneg _))
      (fun m ↦ mul_le_mul_of_nonneg_left ?_ (hw.nonneg m))
      (hw.summable.mul_right ((μ.real univ + ν.real univ) ^ 2))
    have hb (σ : Measure (UnitAddTorus ι)) [IsFiniteMeasure σ] :
        |∫ x, g m x ∂σ| ≤ σ.real univ :=
      abs_integral_le_integral_abs.trans ((integral_mono
        ((hg_cont m).abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (integrable_const 1) (hg_le m)).trans_eq (by simp))
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hb μ) (hb ν))) 2
  have hre_sum := hpart (fun m x ↦ (UnitAddTorus.mFourier m x).re)
    (fun m ↦ Complex.continuous_re.comp (UnitAddTorus.mFourier m).continuous) abs_mFourier_re_le_one
  have him_sum := hpart (fun m x ↦ (UnitAddTorus.mFourier m x).im)
    (fun m ↦ Complex.continuous_im.comp (UnitAddTorus.mFourier m).continuous) abs_mFourier_im_le_one
  have helim : (fun s : (ι → ℤ) ⊕ (ι → ℤ) ↦
      ⟪((∫ x, Φ x ∂μ) - ∫ x, Φ x ∂ν) s, ((∫ x, Φ x ∂μ) - ∫ x, Φ x ∂ν) s⟫_ℝ) =
      Sum.elim (fun m ↦ w m * (∫ x, (UnitAddTorus.mFourier m x).re ∂μ -
          ∫ x, (UnitAddTorus.mFourier m x).re ∂ν) ^ 2)
        (fun m ↦ w m * (∫ x, (UnitAddTorus.mFourier m x).im ∂μ -
          ∫ x, (UnitAddTorus.mFourier m x).im ∂ν) ^ 2) := by
    ext (m | m) <;> rw [lp.coeFn_sub, Pi.sub_apply, hcoord μ hΦ_μ, hcoord ν hΦ_ν] <;>
      dsimp only [Φ, torusRealSeqFeature, torusRealSeqCoord, RCLike.inner_apply, conj_trivial,
        Sum.elim_inl, Sum.elim_inr]
    · change (∫ x, Real.sqrt (w m) * (UnitAddTorus.mFourier m x).re ∂μ -
          ∫ x, Real.sqrt (w m) * (UnitAddTorus.mFourier m x).re ∂ν) *
          (∫ x, Real.sqrt (w m) * (UnitAddTorus.mFourier m x).re ∂μ -
          ∫ x, Real.sqrt (w m) * (UnitAddTorus.mFourier m x).re ∂ν) = _
      rw [integral_const_mul, integral_const_mul]
      linear_combination (∫ x, (UnitAddTorus.mFourier m x).re ∂μ -
        ∫ x, (UnitAddTorus.mFourier m x).re ∂ν) ^ 2 * Real.mul_self_sqrt (hw.nonneg m)
    · change (∫ x, Real.sqrt (w m) * (UnitAddTorus.mFourier m x).im ∂μ -
          ∫ x, Real.sqrt (w m) * (UnitAddTorus.mFourier m x).im ∂ν) *
          (∫ x, Real.sqrt (w m) * (UnitAddTorus.mFourier m x).im ∂μ -
          ∫ x, Real.sqrt (w m) * (UnitAddTorus.mFourier m x).im ∂ν) = _
      rw [integral_const_mul, integral_const_mul]
      linear_combination (∫ x, (UnitAddTorus.mFourier m x).im ∂μ -
        ∫ x, (UnitAddTorus.mFourier m x).im ∂ν) ^ 2 * Real.mul_self_sqrt (hw.nonneg m)
  rw [helim, (hasSum_sum_elim hre_sum.hasSum him_sum.hasSum).tsum_eq,
    ← hre_sum.tsum_add him_sum]
  refine tsum_congr fun m ↦ ?_
  have hint (σ : Measure (UnitAddTorus ι)) [IsFiniteMeasure σ] :
      Integrable (fun x ↦ star (UnitAddTorus.mFourier m x)) σ :=
    (continuous_star.comp (UnitAddTorus.mFourier m).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  set d : ℂ := ∫ x, star (UnitAddTorus.mFourier m x) ∂μ - ∫ x, star (UnitAddTorus.mFourier m x) ∂ν
  have hd_re : d.re = ∫ x, (UnitAddTorus.mFourier m x).re ∂μ -
      ∫ x, (UnitAddTorus.mFourier m x).re ∂ν := by
    change Complex.reCLM (∫ x, star (UnitAddTorus.mFourier m x) ∂μ) -
        Complex.reCLM (∫ x, star (UnitAddTorus.mFourier m x) ∂ν) = _
    rw [← Complex.reCLM.integral_comp_comm (hint μ), ← Complex.reCLM.integral_comp_comm (hint ν)]
    rfl
  have hd_im : d.im = -(∫ x, (UnitAddTorus.mFourier m x).im ∂μ -
      ∫ x, (UnitAddTorus.mFourier m x).im ∂ν) := by
    change Complex.imCLM (∫ x, star (UnitAddTorus.mFourier m x) ∂μ) -
        Complex.imCLM (∫ x, star (UnitAddTorus.mFourier m x) ∂ν) = _
    rw [← Complex.imCLM.integral_comp_comm (hint μ), ← Complex.imCLM.integral_comp_comm (hint ν)]
    change (∫ x, -(UnitAddTorus.mFourier m x).im ∂μ) -
      (∫ x, -(UnitAddTorus.mFourier m x).im ∂ν) = _
    rw [integral_neg, integral_neg]; ring
  have hnorm_d : ‖d‖ ^ 2 = d.re ^ 2 + d.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hnorm_d, hd_re, hd_im]; ring

theorem mmd_fourierScaleFeature_sq {a : (ι → ℤ) → ℝ} (ha : IsSymmetricFourierWeight a)
    {α : ℝ} (hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ a m.1 ^ α)
    (μ ν : Measure (UnitAddTorus ι)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    mmd (fourierScaleFeature ha hκ) μ ν ^ 2 = fourierSignedDualNormSq a α μ ν := by
  rw [fourierScaleFeature,
    mmd_torusFourierFeature_sq (isSymmetricFourierWeight_scaleFourierWeight ha hκ),
    fourierSignedDualNormSq_def]
  have hsum : Summable (fun m : {m : ι → ℤ // m ≠ 0} ↦ a m.1 ^ α *
      ‖∫ x, star (UnitAddTorus.mFourier m.1 x) ∂μ -
        ∫ x, star (UnitAddTorus.mFourier m.1 x) ∂ν‖ ^ 2) := by
    refine Summable.of_nonneg_of_le
      (fun m ↦ mul_nonneg (Real.rpow_nonneg (ha.pos m.2).le α) (sq_nonneg _))
      (fun m ↦ mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (ha.pos m.2).le α))
      (hκ.mul_right ((μ.real univ + ν.real univ) ^ 2))
    have hb (σ : Measure (UnitAddTorus ι)) [IsFiniteMeasure σ] :
        ‖∫ x, star (UnitAddTorus.mFourier m.1 x) ∂σ‖ ≤ σ.real univ :=
      (norm_integral_le_integral_norm _).trans_eq (by simp [UnitAddTorus.norm_mFourier_apply])
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add (hb μ) (hb ν))) 2
  have hsub : HasSum (fun m : {m : ι → ℤ // m ≠ 0} ↦ scaleFourierWeight a α m.1 *
      ‖∫ x, star (UnitAddTorus.mFourier m.1 x) ∂μ -
        ∫ x, star (UnitAddTorus.mFourier m.1 x) ∂ν‖ ^ 2)
      (∑' m : {m : ι → ℤ // m ≠ 0}, a m.1 ^ α *
        ‖∫ x, star (UnitAddTorus.mFourier m.1 x) ∂μ -
          ∫ x, star (UnitAddTorus.mFourier m.1 x) ∂ν‖ ^ 2) := by
    convert hsum.hasSum using 1; ext m; simp [scaleFourierWeight, m.2]
  have hfull := hasSum_zero_add_subtype_ne
    (f := fun m : ι → ℤ ↦ scaleFourierWeight a α m *
      ‖∫ x, star (UnitAddTorus.mFourier m x) ∂μ -
        ∫ x, star (UnitAddTorus.mFourier m x) ∂ν‖ ^ 2) hsub
  simp only [scaleFourierWeight, ↓reduceIte, zero_mul, zero_add] at hfull
  exact hfull.tsum_eq

end FintypeTorus

end TorusFourierKernel

/-! ### 2. Additive-group drift--noise factorization -/

section DriftNoiseFactorization

/-- Drift--noise transition kernel $P(x, \cdot) = \mathrm{Law}(F(x) + \xi_1)$ on an additive space
$G$. -/
def driftNoiseKernel {G : Type*} [Add G] [MeasurableSpace G] (F : G → G) (ξ : Measure G) :
    Kernel G G :=
  (Kernel.id ×ₖ Kernel.const G ξ).map (fun p : G × G ↦ F p.1 + p.2)

theorem driftNoiseKernel_def {G : Type*} [Add G] [MeasurableSpace G] (F : G → G)
    (ξ : Measure G) :
    driftNoiseKernel F ξ =
      (Kernel.id ×ₖ Kernel.const G ξ).map (fun p : G × G ↦ F p.1 + p.2) := by rfl

theorem driftNoiseKernel_apply {G : Type*} [Add G] [MeasurableSpace G] [MeasurableAdd₂ G]
    {F : G → G} (hF : Measurable F) (ξ : Measure G) [SFinite ξ] (x : G) :
    driftNoiseKernel F ξ x = ξ.map (fun u ↦ F x + u) := by
  have hΦ : Measurable (fun p : G × G ↦ F p.1 + p.2) :=
    (hF.comp measurable_fst).add measurable_snd
  have haddx : Measurable (fun u : G ↦ F x + u) := measurable_const_add (F x)
  rw [driftNoiseKernel_def, Kernel.map_apply _ hΦ, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply]
  ext s hs
  rw [Measure.map_apply hΦ hs, Measure.prod_apply (hΦ hs),
    lintegral_dirac' _ (measurable_measure_prodMk_left (hΦ hs)), Measure.map_apply haddx hs]
  rfl

theorem isMarkovKernel_driftNoiseKernel {G : Type*} [Add G] [MeasurableSpace G]
    [MeasurableAdd₂ G] {F : G → G} (hF : Measurable F) (ξ : Measure G)
    [IsProbabilityMeasure ξ] : IsMarkovKernel (driftNoiseKernel F ξ) :=
  Kernel.IsMarkovKernel.map _ ((hF.comp measurable_fst).add measurable_snd)

/-- Deterministic Koopman composition $(U_F f)(x) := f(F(x))$. -/
def koopmanFun {X E : Type*} (F : X → X) (f : X → E) (x : X) : E := f (F x)

theorem koopmanFun_def {X E : Type*} (F : X → X) (f : X → E) :
    koopmanFun F f = fun x ↦ f (F x) := by rfl

@[simp, grind =]
theorem koopmanFun_apply {X E : Type*} (F : X → X) (f : X → E) (x : X) :
    koopmanFun F f x = f (F x) := by rfl

/-- Additive noise convolution $(Q_\xi f)(x) := \int f(x + u)\,\xi(\mathrm{d}u)$. -/
def noiseConvFun {G E : Type*} [Add G] [MeasurableSpace G] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ξ : Measure G) (f : G → E) (x : G) : E := ∫ u, f (x + u) ∂ξ

theorem noiseConvFun_def {G E : Type*} [Add G] [MeasurableSpace G] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ξ : Measure G) (f : G → E) :
    noiseConvFun ξ f = fun x ↦ ∫ u, f (x + u) ∂ξ := by rfl

@[simp, grind =]
theorem noiseConvFun_apply {G E : Type*} [Add G] [MeasurableSpace G] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ξ : Measure G) (f : G → E) (x : G) :
    noiseConvFun ξ f x = ∫ u, f (x + u) ∂ξ := by rfl

/-- Drift--noise operator factorization $P f = U_F(Q_\xi f)$ for strongly measurable $f$. -/
theorem markovBochnerFun_driftNoiseKernel {G E : Type*} [Add G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : G → G} (hF : Measurable F) (ξ : Measure G) [SFinite ξ]
    {f : G → E} (hf : StronglyMeasurable f) :
    markovBochnerFun (driftNoiseKernel F ξ) f = koopmanFun F (noiseConvFun ξ f) := by
  ext x
  rw [markovBochnerFun_apply, driftNoiseKernel_apply hF ξ x,
    integral_map (measurable_const_add (F x)).aemeasurable hf.aestronglyMeasurable,
    koopmanFun_apply, noiseConvFun_apply]

/-- Submultiplicativity $\|U_F \circ_L Q_\xi\| \le \|U_F\|\,\|Q_\xi\|$ and pointwise intertwining
with `markovBochnerFun (driftNoiseKernel F ξ)`. -/
theorem opNorm_koopman_comp_noiseConv_le {G B V : Type*} [Add G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [SeminormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {F : G → G} (hF : Measurable F)
    (ξ : Measure G) [SFinite ξ] (ι : B → (G → V)) (U_F Q_ξ : B →L[ℝ] B)
    (hsm : ∀ b : B, StronglyMeasurable (ι b)) (hUF : ∀ b : B, ι (U_F b) = koopmanFun F (ι b))
    (hQξ : ∀ b : B, ι (Q_ξ b) = noiseConvFun ξ (ι b)) :
    (∀ b : B, ι ((U_F.comp Q_ξ) b) = markovBochnerFun (driftNoiseKernel F ξ) (ι b)) ∧
      ‖U_F.comp Q_ξ‖ ≤ ‖U_F‖ * ‖Q_ξ‖ :=
  ⟨fun b ↦ by rw [ContinuousLinearMap.comp_apply, hUF, hQξ,
    markovBochnerFun_driftNoiseKernel hF ξ (hsm b)], U_F.opNorm_comp_le Q_ξ⟩

/-- Translation Koopman action $f \mapsto (x \mapsto f(x + \omega))$ is an isometry for every
weighted Fourier power norm `fourierScaleNormSq a α`. -/
theorem fourierScaleNormSq_koopmanFun_add {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (a : (ι → ℤ) → ℝ) (α : ℝ) (ω : UnitAddTorus ι)
    (f : UnitAddTorus ι → E) :
    fourierScaleNormSq a α (koopmanFun (fun x ↦ x + ω) f) = fourierScaleNormSq a α f := by
  simp only [fourierScaleNormSq_def, koopmanFun_def, UnitAddTorus.mFourierCoeff_comp_add,
    norm_smul, UnitAddTorus.norm_mFourier_apply, one_mul]

end DriftNoiseFactorization


end Papers.arxiv_2610_13916
