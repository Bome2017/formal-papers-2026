module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blachar, Jonathan Hermon, Justin Salez,
   "Cutoff on abelian groups", arXiv:2611.23180, https://arxiv.org/abs/2611.23180. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.MarkovChain.GroupWalkMixing
public import PaperLib.Probability.MarkovProcess.ContinuousMixing
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

import Mathlib.Probability.Moments.SubGaussian

/-!
# Fourier Analysis on Cyclic Groups and Spectral Mixing Bounds

Discrete Fourier analysis on finite cyclic groups $\mathbb{Z}/n\mathbb{Z}$, spectral-radius
control of the spectral gap and continuous-time total-variation mixing via Poisson uniformization,
and concentration of the spectral radius for random symmetric jump distributions.

## Main declarations

- `ProbabilityTheory.fourierTransformZMod`,
  `ProbabilityTheory.fourierTransformZMod_eq_sum_stdAddChar`,
  `ProbabilityTheory.zmodConv`, `ProbabilityTheory.zmodConvPow`,
  `ProbabilityTheory.fourierTransformZMod_zero`, `ProbabilityTheory.fourierTransformZMod_neg`,
  `ProbabilityTheory.fourierTransformZMod_conv`, `ProbabilityTheory.fourierTransformZMod_convPow`,
  `ProbabilityTheory.norm_fourierTransformZMod_le_one`, `ProbabilityTheory.spectralRadiusZMod`,
  `ProbabilityTheory.spectralRadiusZMod_mem_Icc`, `ProbabilityTheory.parseval_zmod`:
  Fourier transform, additive convolution, spectral radius $\varrho(\mu) \in [0, 1]$, and
  Parseval's identity on $\mathbb{Z}/n\mathbb{Z}$.
- `ProbabilityTheory.zmodWalkGenerator`,
  `ProbabilityTheory.one_sub_spectralRadiusZMod_mul_sum_sq_le`,
  `ProbabilityTheory.one_sub_spectralRadiusZMod_le_spectralGap`,
  `ProbabilityTheory.zmod_tvDist_le_poisson_tail`: continuous-time random-walk generator on
  $\mathbb{Z}/n\mathbb{Z}$, spectral-gap lower bound $1 - \varrho(\mu) \le \mathrm{gap}$, and
  Poisson-tail total-variation mixing bound.
- `ProbabilityTheory.randomSymmMeasure`, `ProbabilityTheory.isProbDist_randomSymmMeasure`,
  `ProbabilityTheory.randomSymmMeasure_symm`,
  `ProbabilityTheory.fourierTransformZMod_randomSymmMeasure`,
  `ProbabilityTheory.real_cos_uniform_zmod_sum_eq_zero`,
  `ProbabilityTheory.prob_spectralRadiusZMod_randomSymmMeasure_ge_le`,
  `ProbabilityTheory.exists_randomSymmMeasure_spectralRadius_lt`: random symmetric jump
  distributions on $\mathbb{Z}/n\mathbb{Z}$, Hoeffding tail bound on the spectral radius, and
  existence of rapidly mixing sparse symmetric measures.

## Source correspondence

`draft.tex` (`arXiv:2611.23180v1`, Section 3.1):
- `\label{def:FT}`: `ProbabilityTheory.fourierTransformZMod`,
  `ProbabilityTheory.spectralRadiusZMod`.
- `\label{lm:UB}`: `ProbabilityTheory.zmodWalkGenerator`,
  `ProbabilityTheory.one_sub_spectralRadiusZMod_mul_sum_sq_le`,
  `ProbabilityTheory.one_sub_spectralRadiusZMod_le_spectralGap`,
  `ProbabilityTheory.zmod_tvDist_le_poisson_tail`.
- `\label{def:random}` / `\label{lm:random}`: `ProbabilityTheory.randomSymmMeasure`,
  `ProbabilityTheory.isProbDist_randomSymmMeasure`, `ProbabilityTheory.randomSymmMeasure_symm`,
  `ProbabilityTheory.fourierTransformZMod_randomSymmMeasure`,
  `ProbabilityTheory.real_cos_uniform_zmod_sum_eq_zero`,
  `ProbabilityTheory.prob_spectralRadiusZMod_randomSymmMeasure_ge_le`,
  `ProbabilityTheory.exists_randomSymmMeasure_spectralRadius_lt`.
-/

@[expose] public section

open scoped BigOperators Matrix NNReal ENNReal
open Finset MeasureTheory

open ProbabilityTheory

namespace Papers.arxiv_2611_23180

/-! ### 1. Fourier transform, additive convolution, and spectral radius on `ZMod n` -/

section FourierZMod

variable {n : ℕ} [NeZero n]

/-- Discrete Fourier transform $\widehat{\mu}(z) = \sum_{y \in \mathbb{Z}/n\mathbb{Z}}
\mu(y) \exp(2\pi i z y / n)$ on $\mathbb{Z}/n\mathbb{Z}$. -/
noncomputable def fourierTransformZMod (μ : ZMod n → ℝ) (z : ZMod n) : ℂ :=
  ∑ y : ZMod n, (μ y : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * ((z.val : ℂ) * (y.val : ℂ)) / (n : ℂ))

/-- Definitional expansion of `ProbabilityTheory.fourierTransformZMod`. -/
lemma fourierTransformZMod_def (μ : ZMod n → ℝ) :
    fourierTransformZMod μ = fun z ↦ ∑ y : ZMod n, (μ y : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((z.val : ℂ) * (y.val : ℂ)) / (n : ℂ)) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.fourierTransformZMod`. -/
@[simp, grind =]
lemma fourierTransformZMod_apply (μ : ZMod n → ℝ) (z : ZMod n) :
    fourierTransformZMod μ z = ∑ y : ZMod n, (μ y : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((z.val : ℂ) * (y.val : ℂ)) / (n : ℂ)) := rfl

private lemma exp_zmod_eq_stdAddChar (y z : ZMod n) :
    Complex.exp (2 * Real.pi * Complex.I * ((z.val : ℂ) * (y.val : ℂ)) / (n : ℂ)) =
      ZMod.stdAddChar (y * z) := by
  have hcast : (((z.val * y.val : ℕ) : ℤ) : ZMod n) = y * z := by
    push_cast; simp [mul_comm]
  rw [← hcast, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- Expression of `ProbabilityTheory.fourierTransformZMod` using `ZMod.stdAddChar`. -/
theorem fourierTransformZMod_eq_sum_stdAddChar (μ : ZMod n → ℝ) (z : ZMod n) :
    fourierTransformZMod μ z = ∑ y : ZMod n, (μ y : ℂ) * ZMod.stdAddChar (y * z) := by
  rw [fourierTransformZMod_apply]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [exp_zmod_eq_stdAddChar]

/-- Evaluation of `ProbabilityTheory.fourierTransformZMod` at `0`: $\widehat{\mu}(0) =
\sum_y \mu(y)$. -/
@[grind =]
theorem fourierTransformZMod_zero (μ : ZMod n → ℝ) :
    fourierTransformZMod μ 0 = ∑ y : ZMod n, (μ y : ℂ) := by
  simp

/-- For a probability distribution $\mu$ on $\mathbb{Z}/n\mathbb{Z}$, $\widehat{\mu}(0) = 1$. -/
theorem fourierTransformZMod_zero_of_isProbDist {μ : ZMod n → ℝ} (hμ : IsProbDist μ) :
    fourierTransformZMod μ 0 = 1 := by
  rw [fourierTransformZMod_zero, ← Complex.ofReal_sum, hμ.sum_eq_one, Complex.ofReal_one]

/-- Conjugation under sign flip: $\widehat{\mu}(-z) = \overline{\widehat{\mu}(z)}$ for real
$\mu : \mathbb{Z}/n\mathbb{Z} \to \mathbb{R}$. -/
theorem fourierTransformZMod_neg (μ : ZMod n → ℝ) (z : ZMod n) :
    fourierTransformZMod μ (-z) = starRingEnd ℂ (fourierTransformZMod μ z) := by
  simp_rw [fourierTransformZMod_eq_sum_stdAddChar, map_sum, map_mul, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [mul_neg, AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply, ← Circle.coe_inv,
    Circle.coe_inv_eq_conj]

/-- Symmetry of the Fourier transform for symmetric $\mu$: if $\mu(-y) = \mu(y)$, then
$\widehat{\mu}(-z) = \widehat{\mu}(z)$. -/
theorem fourierTransformZMod_neg_of_symm {μ : ZMod n → ℝ}
    (hsym : ∀ y : ZMod n, μ (-y) = μ y) (z : ZMod n) :
    fourierTransformZMod μ (-z) = fourierTransformZMod μ z := by
  simp_rw [fourierTransformZMod_eq_sum_stdAddChar]
  refine Fintype.sum_equiv (Equiv.neg (ZMod n)) _ _ fun y ↦ ?_
  simp [hsym y]

/-- Additive convolution $(\mu \star \nu)(x) = \sum_{y \in \mathbb{Z}/n\mathbb{Z}}
\mu(y)\,\nu(x - y)$ on $\mathbb{Z}/n\mathbb{Z}$. -/
def zmodConv (μ ν : ZMod n → ℝ) (x : ZMod n) : ℝ :=
  ∑ y : ZMod n, μ y * ν (x - y)

/-- Definitional expansion of `ProbabilityTheory.zmodConv`. -/
lemma zmodConv_def (μ ν : ZMod n → ℝ) :
    zmodConv μ ν = fun x ↦ ∑ y : ZMod n, μ y * ν (x - y) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.zmodConv`. -/
@[simp, grind =]
lemma zmodConv_apply (μ ν : ZMod n → ℝ) (x : ZMod n) :
    zmodConv μ ν x = ∑ y : ZMod n, μ y * ν (x - y) := rfl

/-- Bridge between additive convolution on `ZMod n` and `TauCeti.groupConv` on
`Multiplicative (ZMod n)`. -/
theorem zmodConv_eq_groupConv (μ ν : ZMod n → ℝ) (x : ZMod n) :
    zmodConv μ ν x = TauCeti.groupConv (G := Multiplicative (ZMod n))
      (μ ∘ Multiplicative.toAdd) (ν ∘ Multiplicative.toAdd) (Multiplicative.ofAdd x) := by
  rw [zmodConv_apply, TauCeti.groupConv_apply]
  refine Fintype.sum_equiv Multiplicative.ofAdd _ _ fun y ↦ ?_
  dsimp only [Function.comp_apply]
  congr 2
  rw [← ofAdd_neg, ← ofAdd_add, neg_add_eq_sub]
  rfl

/-- Additive convolution preserves `ProbabilityTheory.IsProbDist`. -/
theorem isProbDist_zmodConv {μ ν : ZMod n → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    IsProbDist (zmodConv μ ν) := by
  have hc := TauCeti.isProbDist_groupConv (hμ.comp_equiv Multiplicative.toAdd)
    (hν.comp_equiv Multiplicative.toAdd)
  have heq : zmodConv μ ν =
      TauCeti.groupConv (G := Multiplicative (ZMod n))
        (μ ∘ Multiplicative.toAdd) (ν ∘ Multiplicative.toAdd) ∘ Multiplicative.ofAdd := by
    ext x; exact zmodConv_eq_groupConv μ ν x
  rw [heq]
  exact hc.comp_equiv Multiplicative.ofAdd

/-- Iterated additive convolution power $\mu^{\star k}$ on $\mathbb{Z}/n\mathbb{Z}$, with
$\mu^{\star 0} = \delta_0$. -/
def zmodConvPow (μ : ZMod n → ℝ) : ℕ → ZMod n → ℝ
  | 0 => Pi.single 0 1
  | k + 1 => zmodConv μ (zmodConvPow μ k)

/-- Zero-th convolution power is the Dirac point mass at `0`. -/
@[simp, grind =]
lemma zmodConvPow_zero (μ : ZMod n → ℝ) : zmodConvPow μ 0 = Pi.single 0 1 := rfl

/-- Successor step of `ProbabilityTheory.zmodConvPow`. -/
@[simp, grind =]
lemma zmodConvPow_succ (μ : ZMod n → ℝ) (k : ℕ) :
    zmodConvPow μ (k + 1) = zmodConv μ (zmodConvPow μ k) := rfl

/-- First convolution power recovers $\mu$. -/
lemma zmodConvPow_one (μ : ZMod n → ℝ) : zmodConvPow μ 1 = μ := by
  ext x; rw [zmodConvPow_succ, zmodConvPow_zero, zmodConv_apply, Finset.sum_eq_single x]
  · simp
  · intro y _ hy; simp [Pi.single_eq_of_ne (sub_ne_zero.mpr (Ne.symm hy))]
  · intro hx; exact absurd (Finset.mem_univ x) hx

/-- Bridge between `ProbabilityTheory.zmodConvPow` and `TauCeti.groupConvPow` on
`Multiplicative (ZMod n)`. -/
theorem zmodConvPow_eq_groupConvPow (μ : ZMod n → ℝ) (k : ℕ) (x : ZMod n) :
    zmodConvPow μ k x = TauCeti.groupConvPow (G := Multiplicative (ZMod n))
      (μ ∘ Multiplicative.toAdd) k (Multiplicative.ofAdd x) := by
  induction k generalizing x with
  | zero =>
    rw [zmodConvPow_zero, TauCeti.groupConvPow_zero]
    by_cases hx : x = 0
    · subst hx; simp
    · simp [Pi.single_eq_of_ne hx, Pi.single_eq_of_ne (show Multiplicative.ofAdd x ≠ 1 from hx)]
  | succ k ih =>
    rw [zmodConvPow_succ, zmodConv_eq_groupConv, TauCeti.groupConvPow_succ]
    congr 1
    funext y
    exact ih (Multiplicative.toAdd y)

/-- Every convolution power of a probability distribution on $\mathbb{Z}/n\mathbb{Z}$ is a
probability distribution. -/
theorem isProbDist_zmodConvPow {μ : ZMod n → ℝ} (hμ : IsProbDist μ) (k : ℕ) :
    IsProbDist (zmodConvPow μ k) := by
  have hc := TauCeti.isProbDist_groupConvPow (hμ.comp_equiv Multiplicative.toAdd) k
  have heq : zmodConvPow μ k =
      TauCeti.groupConvPow (G := Multiplicative (ZMod n)) (μ ∘ Multiplicative.toAdd) k ∘
        Multiplicative.ofAdd := by
    ext x; exact zmodConvPow_eq_groupConvPow μ k x
  rw [heq]
  exact hc.comp_equiv Multiplicative.ofAdd

/-- Convolution-product property: $\widehat{\mu \star \nu}(z) = \widehat{\mu}(z)\,\widehat{\nu}(z)$
on $\mathbb{Z}/n\mathbb{Z}$. -/
theorem fourierTransformZMod_conv (μ ν : ZMod n → ℝ) (z : ZMod n) :
    fourierTransformZMod (zmodConv μ ν) z =
      fourierTransformZMod μ z * fourierTransformZMod ν z := by
  simp_rw [fourierTransformZMod_eq_sum_stdAddChar, zmodConv_apply, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  refine (Fintype.sum_equiv (Equiv.addLeft y) _ _ fun w ↦ ?_).symm
  simp only [Equiv.coe_addLeft, add_sub_cancel_left, add_mul, AddChar.map_add_eq_mul]
  ring

/-- Convolution power property: $\widehat{\mu^{\star k}}(z) = \widehat{\mu}(z)^k$. -/
theorem fourierTransformZMod_convPow (μ : ZMod n → ℝ) (k : ℕ) (z : ZMod n) :
    fourierTransformZMod (zmodConvPow μ k) z = fourierTransformZMod μ z ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, zmodConvPow_zero, fourierTransformZMod_eq_sum_stdAddChar,
      Finset.sum_eq_single 0]
    · simp
    · intro y _ hy; simp [Pi.single_eq_of_ne hy]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  | succ k ih =>
    rw [pow_succ', zmodConvPow_succ, fourierTransformZMod_conv, ih]

/-- For a probability distribution $\mu$ on $\mathbb{Z}/n\mathbb{Z}$, $|\widehat{\mu}(z)| \le 1$
for all $z \in \mathbb{Z}/n\mathbb{Z}$. -/
theorem norm_fourierTransformZMod_le_one {μ : ZMod n → ℝ} (hμ : IsProbDist μ) (z : ZMod n) :
    ‖fourierTransformZMod μ z‖ ≤ 1 := by
  rw [fourierTransformZMod_eq_sum_stdAddChar]
  calc ‖∑ y : ZMod n, (μ y : ℂ) * ZMod.stdAddChar (y * z)‖
      ≤ ∑ y : ZMod n, ‖(μ y : ℂ) * ZMod.stdAddChar (y * z)‖ := norm_sum_le _ _
    _ = ∑ y : ZMod n, μ y := Finset.sum_congr rfl fun y _ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hμ.nonneg y),
          ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]
    _ = 1 := hμ.sum_eq_one

/-- Spectral radius $\varrho(\mu) = \max_{z \in (\mathbb{Z}/n\mathbb{Z}) \setminus \{0\}}
|\widehat{\mu}(z)|$, defaulting to $0$ when $n \le 1$. -/
noncomputable def spectralRadiusZMod (μ : ZMod n → ℝ) : ℝ :=
  if h : 1 < n then
    (Finset.univ.erase (0 : ZMod n)).sup'
      ⟨1, Finset.mem_erase.mpr
        ⟨mt ZMod.one_eq_zero_iff.mp (by omega), Finset.mem_univ _⟩⟩
      (fun z ↦ ‖fourierTransformZMod μ z‖)
  else 0

/-- Definitional expansion of `ProbabilityTheory.spectralRadiusZMod`. -/
lemma spectralRadiusZMod_def (μ : ZMod n → ℝ) :
    spectralRadiusZMod μ =
      if h : 1 < n then
        (Finset.univ.erase (0 : ZMod n)).sup'
          ⟨1, Finset.mem_erase.mpr
            ⟨mt ZMod.one_eq_zero_iff.mp (by omega), Finset.mem_univ _⟩⟩
          (fun z ↦ ‖fourierTransformZMod μ z‖)
      else 0 := rfl

/-- On $\mathbb{Z}/1\mathbb{Z}$, `ProbabilityTheory.spectralRadiusZMod` vanishes. -/
lemma spectralRadiusZMod_of_le_one (hn : n ≤ 1) (μ : ZMod n → ℝ) :
    spectralRadiusZMod μ = 0 := by
  rw [spectralRadiusZMod_def, dite_eq_right (by omega)]

/-- Every nonzero frequency $z \ne 0$ satisfies $|\widehat{\mu}(z)| \le \varrho(\mu)$. -/
theorem norm_fourierTransformZMod_le_spectralRadiusZMod (μ : ZMod n → ℝ) {z : ZMod n}
    (hz : z ≠ 0) : ‖fourierTransformZMod μ z‖ ≤ spectralRadiusZMod μ := by
  have hn1 : 1 < n := by
    by_contra hle
    have hn : n = 1 := by have := NeZero.pos n; omega
    subst hn
    exact hz (Subsingleton.elim z 0)
  rw [spectralRadiusZMod_def, dite_eq_left hn1]
  exact Finset.le_sup' (fun w ↦ ‖fourierTransformZMod μ w‖)
    (Finset.mem_erase.mpr ⟨hz, Finset.mem_univ z⟩)

/-- Nonnegativity of `ProbabilityTheory.spectralRadiusZMod`. -/
lemma spectralRadiusZMod_nonneg (μ : ZMod n → ℝ) : 0 ≤ spectralRadiusZMod μ := by
  by_cases hn : 1 < n
  · rw [spectralRadiusZMod_def, dite_eq_left hn]
    exact (norm_nonneg _).trans (Finset.le_sup' (fun w ↦ ‖fourierTransformZMod μ w‖)
      (Finset.mem_erase.mpr
        ⟨mt ZMod.one_eq_zero_iff.mp (by omega), Finset.mem_univ (1 : ZMod n)⟩))
  · rw [spectralRadiusZMod_def, dite_eq_right hn]

/-- For a probability distribution $\mu$ on $\mathbb{Z}/n\mathbb{Z}$, $\varrho(\mu) \le 1$. -/
theorem spectralRadiusZMod_le_one {μ : ZMod n → ℝ} (hμ : IsProbDist μ) :
    spectralRadiusZMod μ ≤ 1 := by
  by_cases hn : 1 < n
  · rw [spectralRadiusZMod_def, dite_eq_left hn]
    exact Finset.sup'_le _ _ fun z _ ↦ norm_fourierTransformZMod_le_one hμ z
  · rw [spectralRadiusZMod_def, dite_eq_right hn]; exact zero_le_one

/-- For a probability distribution $\mu$ on $\mathbb{Z}/n\mathbb{Z}$,
$\varrho(\mu) \in [0, 1]$. -/
theorem spectralRadiusZMod_mem_Icc {μ : ZMod n → ℝ} (hμ : IsProbDist μ) :
    spectralRadiusZMod μ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨spectralRadiusZMod_nonneg μ, spectralRadiusZMod_le_one hμ⟩

private lemma sum_stdAddChar_mul_eq_ite (w : ZMod n) :
    ∑ z : ZMod n, ZMod.stdAddChar (w * z) = if w = 0 then (n : ℂ) else 0 := by
  split_ifs with hw
  · subst hw; simp [ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ψ := ZMod.stdAddChar.mulShift w)
      (fun h ↦ hw (ZMod.injective_stdAddChar (by simpa using DFunLike.congr_fun h 1)))

private lemma plancherel_inner_zmod (f g : ZMod n → ℝ) :
    ((n : ℂ) * ∑ x : ZMod n, ((f x * g x : ℝ) : ℂ)) =
      ∑ z : ZMod n, fourierTransformZMod f z * starRingEnd ℂ (fourierTransformZMod g z) := by
  have hterm (z : ZMod n) :
      fourierTransformZMod f z * starRingEnd ℂ (fourierTransformZMod g z) =
        ∑ x : ZMod n, ∑ y : ZMod n,
          ((f x * g y : ℝ) : ℂ) * ZMod.stdAddChar ((x - y) * z) := by
    rw [fourierTransformZMod_eq_sum_stdAddChar, fourierTransformZMod_eq_sum_stdAddChar,
      map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hconj : starRingEnd ℂ (ZMod.stdAddChar (y * z)) = ZMod.stdAddChar (-(y * z)) := by
      rw [ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj, Circle.coe_inv,
        ← ZMod.stdAddChar_apply, ← AddChar.map_neg_eq_inv]
    rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, hconj]
    have hchar : ZMod.stdAddChar (x * z) * ZMod.stdAddChar (-(y * z)) =
        ZMod.stdAddChar ((x - y) * z) := by
      rw [← AddChar.map_add_eq_mul, sub_mul, sub_eq_add_neg]
    calc (f x : ℂ) * ZMod.stdAddChar (x * z) * ((g y : ℂ) * ZMod.stdAddChar (-(y * z)))
        = ((f x * g y : ℝ) : ℂ) * (ZMod.stdAddChar (x * z) * ZMod.stdAddChar (-(y * z))) := by
          push_cast; ring
      _ = ((f x * g y : ℝ) : ℂ) * ZMod.stdAddChar ((x - y) * z) := by rw [hchar]
  have hsum :
      ∑ z : ZMod n, fourierTransformZMod f z * starRingEnd ℂ (fourierTransformZMod g z) =
        (n : ℂ) * ∑ x : ZMod n, ((f x * g x : ℝ) : ℂ) := by
    calc ∑ z : ZMod n, fourierTransformZMod f z * starRingEnd ℂ (fourierTransformZMod g z)
        = ∑ z : ZMod n, ∑ x : ZMod n, ∑ y : ZMod n,
            ((f x * g y : ℝ) : ℂ) * ZMod.stdAddChar ((x - y) * z) :=
          Finset.sum_congr rfl fun z _ ↦ hterm z
      _ = ∑ x : ZMod n, ∑ y : ZMod n, ((f x * g y : ℝ) : ℂ) *
            ∑ z : ZMod n, ZMod.stdAddChar ((x - y) * z) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [← Finset.mul_sum]
      _ = ∑ x : ZMod n, ∑ y : ZMod n,
            ((f x * g y : ℝ) : ℂ) * (if x - y = 0 then (n : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          rw [sum_stdAddChar_mul_eq_ite]
      _ = (n : ℂ) * ∑ x : ZMod n, ((f x * g x : ℝ) : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_eq_single x]
          · simp [mul_comm]
          · intro y _ hyx
            have hsub : x - y ≠ 0 := sub_ne_zero.mpr hyx.symm
            simp [hsub]
          · intro hx; exact absurd (Finset.mem_univ x) hx
  exact hsum.symm

/-- **Parseval's identity** on $\mathbb{Z}/n\mathbb{Z}$:
$n \sum_x f(x)^2 = \sum_z |\widehat{f}(z)|^2$. -/
theorem parseval_zmod (f : ZMod n → ℝ) :
    (n : ℝ) * ∑ x : ZMod n, (f x) ^ 2 =
      ∑ z : ZMod n, ‖fourierTransformZMod f z‖ ^ 2 := by
  have hC := plancherel_inner_zmod f f
  have hreal : (((n : ℝ) * ∑ x : ZMod n, (f x) ^ 2 : ℝ) : ℂ) =
      ((∑ z : ZMod n, ‖fourierTransformZMod f z‖ ^ 2 : ℝ) : ℂ) := by
    calc (((n : ℝ) * ∑ x : ZMod n, (f x) ^ 2 : ℝ) : ℂ)
        = (n : ℂ) * ∑ x : ZMod n, ((f x * f x : ℝ) : ℂ) := by
          push_cast; simp_rw [sq]
      _ = ∑ z : ZMod n, fourierTransformZMod f z * starRingEnd ℂ (fourierTransformZMod f z) :=
          hC
      _ = ∑ z : ZMod n, ((‖fourierTransformZMod f z‖ ^ 2 : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [Complex.mul_conj']
          push_cast; rfl
      _ = ((∑ z : ZMod n, ‖fourierTransformZMod f z‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  exact Complex.ofReal_injective hreal

/-- Centered Parseval identity for a probability distribution $\mu$ on $\mathbb{Z}/n\mathbb{Z}$:
$n \sum_{x} (\mu(x) - 1/n)^2 = \sum_{z \ne 0} |\widehat{\mu}(z)|^2$. -/
theorem parseval_zmod_sub_uniform {μ : ZMod n → ℝ} (hμ : IsProbDist μ) :
    (n : ℝ) * ∑ x : ZMod n, (μ x - (n : ℝ)⁻¹) ^ 2 =
      ∑ z ∈ Finset.univ.erase (0 : ZMod n), ‖fourierTransformZMod μ z‖ ^ 2 := by
  let f : ZMod n → ℝ := fun x ↦ μ x - (n : ℝ)⁻¹
  have hf0 : fourierTransformZMod f 0 = 0 := by
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    rw [fourierTransformZMod_zero, ← Complex.ofReal_sum]
    have hsum : ∑ x : ZMod n, f x = 0 := by
      simp [f, Finset.sum_sub_distrib, hμ.sum_eq_one, Finset.sum_const, ZMod.card, hn]
    rw [hsum, Complex.ofReal_zero]
  have hfne : ∀ z : ZMod n, z ≠ 0 → fourierTransformZMod f z = fourierTransformZMod μ z := by
    intro z hz
    simp_rw [fourierTransformZMod_eq_sum_stdAddChar, f, Complex.ofReal_sub, sub_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsum : ∑ y : ZMod n, ZMod.stdAddChar (y * z) = 0 := by
      simpa [mul_comm, hz] using sum_stdAddChar_mul_eq_ite z
    rw [hsum, mul_zero, sub_zero]
  rw [parseval_zmod f, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod n)), hf0, norm_zero,
    zero_pow (by decide), zero_add]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [hfne z (Finset.mem_erase.mp hz).1]

end FourierZMod

/-! ### 2. Spectral bounds (`lm:UB`) -/

section SpectralBounds

variable {n : ℕ} [NeZero n]

/-- Continuous-time random-walk generator $\mathcal{L}(x, y) = \mu(y - x) - \mathbf{1}_{x = y}$ on
$\mathbb{Z}/n\mathbb{Z}$. -/
def zmodWalkGenerator (μ : ZMod n → ℝ) : Matrix (ZMod n) (ZMod n) ℝ :=
  fun x y ↦ μ (y - x) - if x = y then 1 else 0

omit [NeZero n] in
/-- Definitional expansion of `ProbabilityTheory.zmodWalkGenerator`. -/
lemma zmodWalkGenerator_def (μ : ZMod n → ℝ) :
    zmodWalkGenerator μ = fun x y ↦ μ (y - x) - if x = y then 1 else 0 := rfl

omit [NeZero n] in
/-- Entrywise evaluation of `ProbabilityTheory.zmodWalkGenerator`. -/
@[simp, grind =]
lemma zmodWalkGenerator_apply (μ : ZMod n → ℝ) (x y : ZMod n) :
    zmodWalkGenerator μ x y = μ (y - x) - if x = y then 1 else 0 := rfl

/-- For any probability distribution $\mu$, `zmodWalkGenerator μ` is a Markov generator. -/
theorem isMarkovGenerator_zmodWalkGenerator {μ : ZMod n → ℝ} (hμ : IsProbDist μ) :
    (zmodWalkGenerator μ).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff]
  refine ⟨Matrix.isMetzler_iff.mpr fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · simp [zmodWalkGenerator_apply, hxy, hμ.nonneg]
  · simp only [zmodWalkGenerator_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    have hsum : ∑ y : ZMod n, μ (y - x) = 1 :=
      (Fintype.sum_equiv (Equiv.subRight x) (fun y ↦ μ (y - x)) μ fun _ ↦ rfl).trans hμ.sum_eq_one
    rw [hsum, sub_self]

/-- Every departure rate of `zmodWalkGenerator μ` is at most $1$ when `IsProbDist μ`. -/
theorem departureRate_zmodWalkGenerator_le_one {μ : ZMod n → ℝ} (hμ : IsProbDist μ)
    (x : ZMod n) : Matrix.departureRate (zmodWalkGenerator μ) x ≤ 1 := by
  rw [(isMarkovGenerator_zmodWalkGenerator hμ).departureRate_eq_neg_diag x,
    zmodWalkGenerator_apply, ite_eq_left rfl, sub_self]
  linarith [hμ.nonneg 0]

/-- The uniform distribution on $\mathbb{Z}/n\mathbb{Z}$ is stationary for
`zmodWalkGenerator μ`. -/
theorem uniformProb_vecMul_zmodWalkGenerator {μ : ZMod n → ℝ} (hμ : IsProbDist μ) :
    TauCeti.uniformProb (ZMod n) ᵥ* zmodWalkGenerator μ = 0 := by
  ext y
  simp only [Matrix.vecMul, dotProduct, TauCeti.uniformProb_apply, zmodWalkGenerator_apply,
    Pi.zero_apply, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hsum : ∑ x : ZMod n, μ (y - x) = 1 :=
    (Equiv.sum_comp (Equiv.subLeft y) μ).trans hμ.sum_eq_one
  have hite : (∑ x : ZMod n, if x = y then (1 : ℝ) else 0) = 1 := by simp
  rw [hsum, hite, sub_self, mul_zero]

/-- Powers of the rate-1 uniformized chain of `zmodWalkGenerator μ` correspond to
`ProbabilityTheory.zmodConvPow`. -/
theorem uniformizedChain_zmodWalkGenerator_one_pow (μ : ZMod n → ℝ) (k : ℕ) (x y : ZMod n) :
    (Matrix.uniformizedChain (zmodWalkGenerator μ) 1 ^ k) x y = zmodConvPow μ k (y - x) := by
  let P : Matrix (ZMod n) (ZMod n) ℝ := Matrix.of fun a b ↦ μ (b - a)
  have hstep : Matrix.uniformizedChain (zmodWalkGenerator μ) 1 = P := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp [P]
    · simp [P, hab]
  rw [hstep]
  induction k generalizing x y with
  | zero =>
    rw [pow_zero, Matrix.one_apply, zmodConvPow_zero]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy, Pi.single_eq_of_ne (sub_ne_zero.mpr (Ne.symm hxy))]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply, zmodConvPow_succ, zmodConv_apply]
    refine (Fintype.sum_equiv (Equiv.addRight x)
      (fun s ↦ μ s * zmodConvPow μ k (y - x - s))
      (fun w ↦ P x w * (P ^ k) w y) fun s ↦ ?_).symm
    dsimp only [Equiv.coe_addRight]
    rw [ih (s + x) y]
    dsimp only [P]
    rw [Matrix.of_apply]
    have h1 : s + x - x = s := by ring
    have h2 : y - (s + x) = y - x - s := by ring
    rw [h1, h2]

private lemma fourierTransformZMod_shift_conv (μ f : ZMod n → ℝ) (z : ZMod n) :
    fourierTransformZMod (fun x ↦ ∑ s : ZMod n, μ s * f (x + s)) z =
      starRingEnd ℂ (fourierTransformZMod μ z) * fourierTransformZMod f z := by
  rw [← fourierTransformZMod_neg μ z]
  simp_rw [fourierTransformZMod_eq_sum_stdAddChar, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight s)
    (fun x ↦ (μ s : ℂ) * (f (x + s) : ℂ) * ZMod.stdAddChar (x * z))
    (fun y ↦ (μ s : ℂ) * ZMod.stdAddChar (s * (-z)) * ((f y : ℂ) * ZMod.stdAddChar (y * z)))
    fun x ↦ ?_
  dsimp only [Equiv.coe_addRight]
  have hchar : ZMod.stdAddChar (s * (-z)) * ZMod.stdAddChar ((x + s) * z) =
      ZMod.stdAddChar (x * z) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  calc (μ s : ℂ) * (f (x + s) : ℂ) * ZMod.stdAddChar (x * z)
      = (μ s : ℂ) * ZMod.stdAddChar (s * (-z)) *
          ((f (x + s) : ℂ) * ZMod.stdAddChar ((x + s) * z)) := by
        rw [← hchar]; ring

private lemma sum_mul_conv_eq_fourier (μ f : ZMod n → ℝ) :
    ((n : ℝ) * ∑ x : ZMod n, f x * ∑ s : ZMod n, μ s * f (x + s)) =
      ∑ z : ZMod n, (fourierTransformZMod μ z).re * ‖fourierTransformZMod f z‖ ^ 2 := by
  let g : ZMod n → ℝ := fun x ↦ ∑ s : ZMod n, μ s * f (x + s)
  have hC := plancherel_inner_zmod f g
  have hre : (((n : ℝ) * ∑ x : ZMod n, f x * g x : ℝ) : ℂ) =
      ∑ z : ZMod n,
        fourierTransformZMod μ z * ((‖fourierTransformZMod f z‖ ^ 2 : ℝ) : ℂ) := by
    calc (((n : ℝ) * ∑ x : ZMod n, f x * g x : ℝ) : ℂ)
        = (n : ℂ) * ∑ x : ZMod n, ((f x * g x : ℝ) : ℂ) := by push_cast; rfl
      _ = ∑ z : ZMod n,
            fourierTransformZMod f z * starRingEnd ℂ (fourierTransformZMod g z) := hC
      _ = ∑ z : ZMod n, fourierTransformZMod μ z *
            (fourierTransformZMod f z * starRingEnd ℂ (fourierTransformZMod f z)) := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [fourierTransformZMod_shift_conv μ f z, map_mul, Complex.conj_conj]; ring
      _ = ∑ z : ZMod n,
            fourierTransformZMod μ z * ((‖fourierTransformZMod f z‖ ^ 2 : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [Complex.mul_conj']; push_cast; rfl
  have hre_part : (((n : ℝ) * ∑ x : ZMod n, f x * g x : ℝ) : ℂ).re =
      (∑ z : ZMod n,
        fourierTransformZMod μ z * ((‖fourierTransformZMod f z‖ ^ 2 : ℝ) : ℂ)).re :=
    congrArg Complex.re hre
  rw [Complex.ofReal_re, Complex.re_sum] at hre_part
  refine hre_part.trans (Finset.sum_congr rfl fun z _ ↦ ?_)
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- **Variational spectral bound**: for any zero-sum function $f : \mathbb{Z}/n\mathbb{Z} \to
\mathbb{R}$, $(1 - \varrho(\mu)) \sum_x f(x)^2 \le \langle f, -\mathcal{L} f \rangle$. -/
theorem one_sub_spectralRadiusZMod_mul_sum_sq_le {μ : ZMod n → ℝ} (hμ : IsProbDist μ)
    (f : ZMod n → ℝ) (hf : ∑ x : ZMod n, f x = 0) :
    (1 - spectralRadiusZMod μ) * ∑ x : ZMod n, (f x) ^ 2 ≤
      ∑ x : ZMod n, f x * (-∑ s : ZMod n, μ s * (f (x + s) - f x)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hf0 : fourierTransformZMod f 0 = 0 := by
    rw [fourierTransformZMod_zero, ← Complex.ofReal_sum, hf, Complex.ofReal_zero]
  have hbound :
      ∑ z : ZMod n, (fourierTransformZMod μ z).re * ‖fourierTransformZMod f z‖ ^ 2 ≤
      spectralRadiusZMod μ * ∑ z : ZMod n, ‖fourierTransformZMod f z‖ ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod n)), hf0, norm_zero,
      zero_pow (by decide), mul_zero, zero_add]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod n)), hf0, norm_zero,
      zero_pow (by decide), zero_add, Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz ↦ ?_
    have hre_le : (fourierTransformZMod μ z).re ≤ spectralRadiusZMod μ :=
      (Complex.re_le_norm _).trans
        (norm_fourierTransformZMod_le_spectralRadiusZMod μ (Finset.mem_erase.mp hz).1)
    exact mul_le_mul_of_nonneg_right hre_le (sq_nonneg _)
  have hmul : (n : ℝ) * ∑ x : ZMod n, f x * ∑ s : ZMod n, μ s * f (x + s) ≤
      spectralRadiusZMod μ * ((n : ℝ) * ∑ x : ZMod n, (f x) ^ 2) := by
    rw [sum_mul_conv_eq_fourier, parseval_zmod]; exact hbound
  have hconv_le : ∑ x : ZMod n, f x * ∑ s : ZMod n, μ s * f (x + s) ≤
      spectralRadiusZMod μ * ∑ x : ZMod n, (f x) ^ 2 := by
    nlinarith
  have hrhs : ∑ x : ZMod n, f x * (-∑ s : ZMod n, μ s * (f (x + s) - f x)) =
      (∑ x : ZMod n, (f x) ^ 2) - ∑ x : ZMod n, f x * ∑ s : ZMod n, μ s * f (x + s) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ.sum_eq_one, one_mul]
    ring
  rw [hrhs]
  linarith

/-- **Spectral-gap lower bound** (first part of the spectral bound lemma):
$1 - \varrho(\mu) \le \mathrm{gap}(P_\mu, \mathcal{U})$ for any probability distribution $\mu$ on
$\mathbb{Z}/n\mathbb{Z}$. -/
theorem one_sub_spectralRadiusZMod_le_spectralGap
    [MeasurableSpace (Multiplicative (ZMod n))]
    [MeasurableSingletonClass (Multiplicative (ZMod n))]
    {μ : ZMod n → ℝ} (hμ : IsProbDist μ) :
    1 - spectralRadiusZMod μ ≤
      (groupWalkKernel (fun g : Multiplicative (ZMod n) ↦ μ g.toAdd)
        (hμ.comp_equiv Multiplicative.toAdd)).spectralGap (uniformOn Set.univ) := by
  let ν : Multiplicative (ZMod n) → ℝ := fun g ↦ μ g.toAdd
  have hν : IsProbDist ν := hμ.comp_equiv Multiplicative.toAdd
  have hinv := invariant_uniformOn_groupWalkKernel ν hν
  by_cases hex : ∃ f : Multiplicative (ZMod n) → ℝ,
      0 < Kernel.stationaryVar
        (uniformOn (Set.univ : Set (Multiplicative (ZMod n)))) f
  · rw [hinv.le_spectralGap_iff_isPoincareConstant hex, Kernel.isPoincareConstant_iff]
    intro f
    let m : ℝ := (n : ℝ)⁻¹ * ∑ x : ZMod n, f (Multiplicative.ofAdd x)
    let g : ZMod n → ℝ := fun x ↦ f (Multiplicative.ofAdd x) - m
    have hg_sum : ∑ x : ZMod n, g x = 0 := by
      have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
        nsmul_eq_mul, m]
      field_simp [hn]; ring
    have hvar : Kernel.stationaryVar
        (uniformOn (Set.univ : Set (Multiplicative (ZMod n)))) f =
        (n : ℝ)⁻¹ * ∑ x : ZMod n, (g x) ^ 2 := by
      rw [stationaryVar_uniformOn_eq_half_sum]
      have hg_mul : ∑ x : Multiplicative (ZMod n), g x.toAdd = 0 :=
        (Fintype.sum_equiv Multiplicative.ofAdd
          g (fun x : Multiplicative (ZMod n) ↦ g x.toAdd) fun _ ↦ rfl).symm.trans hg_sum
      have heq_var : ∑ x : Multiplicative (ZMod n), ∑ y : Multiplicative (ZMod n),
          (f y - f x) ^ 2 =
          ∑ x : Multiplicative (ZMod n), ∑ y : Multiplicative (ZMod n),
            (g y.toAdd - g x.toAdd) ^ 2 := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        dsimp only [g]; rw [ofAdd_toAdd, ofAdd_toAdd]; ring
      rw [heq_var]
      have hhalf := half_sum_sq_sub_eq_unifL2Sq hg_mul
      simp only [Fintype.card_multiplicative, ZMod.card] at hhalf ⊢
      rw [hhalf]
      congr 1
      exact Fintype.sum_equiv Multiplicative.toAdd
        (fun x : Multiplicative (ZMod n) ↦ (g x.toAdd) ^ 2)
        (fun x : ZMod n ↦ (g x) ^ 2)
        fun _ ↦ rfl
    have hdir : (groupWalkKernel ν hν).dirichletEnergy
        (uniformOn (Set.univ : Set (Multiplicative (ZMod n)))) f =
        (n : ℝ)⁻¹ * ∑ x : ZMod n, g x * (-∑ s : ZMod n, μ s * (g (x + s) - g x)) := by
      rw [dirichletEnergy_groupWalkKernel_eq hν f, Fintype.card_multiplicative, ZMod.card]
      have heq_dir : ∑ x : Multiplicative (ZMod n), ∑ s : Multiplicative (ZMod n),
          ν s * (f (s * x) - f x) ^ 2 =
          ∑ x : ZMod n, ∑ s : ZMod n, μ s * (g (s + x) - g x) ^ 2 := by
        refine (Fintype.sum_equiv Multiplicative.ofAdd
          (fun x : ZMod n ↦ ∑ s : ZMod n, μ s * (g (s + x) - g x) ^ 2)
          (fun x : Multiplicative (ZMod n) ↦
            ∑ s : Multiplicative (ZMod n), ν s * (f (s * x) - f x) ^ 2)
          fun x ↦ ?_).symm
        exact Fintype.sum_equiv Multiplicative.ofAdd
          (fun s : ZMod n ↦ μ s * (g (s + x) - g x) ^ 2)
          (fun s : Multiplicative (ZMod n) ↦
            ν s * (f (s * Multiplicative.ofAdd x) - f (Multiplicative.ofAdd x)) ^ 2)
          fun s ↦ by
            simp only [ν, g, ofAdd_add, toAdd_ofAdd]
            ring
      rw [heq_dir]
      have hsub := unifDirichlet_eq_inner_sub
        (G := Multiplicative (ZMod n)) hν (fun x ↦ g x.toAdd)
      simp only [Fintype.card_multiplicative, ZMod.card] at hsub
      have h1 : ∑ x : Multiplicative (ZMod n), ∑ s : Multiplicative (ZMod n),
          ν s * (g (s * x).toAdd - g x.toAdd) ^ 2 =
          ∑ x : ZMod n, ∑ s : ZMod n, μ s * (g (s + x) - g x) ^ 2 := by
        refine (Fintype.sum_equiv Multiplicative.ofAdd
          (fun x : ZMod n ↦ ∑ s : ZMod n, μ s * (g (s + x) - g x) ^ 2)
          (fun x : Multiplicative (ZMod n) ↦
            ∑ s : Multiplicative (ZMod n), ν s * (g (s * x).toAdd - g x.toAdd) ^ 2)
          fun x ↦ ?_).symm
        exact Fintype.sum_equiv Multiplicative.ofAdd
          (fun s : ZMod n ↦ μ s * (g (s + x) - g x) ^ 2)
          (fun s : Multiplicative (ZMod n) ↦
            ν s * (g (s * Multiplicative.ofAdd x).toAdd -
              g (Multiplicative.ofAdd x).toAdd) ^ 2)
          fun s ↦ by simp [ν]
      have h2 : ∑ x : Multiplicative (ZMod n), g x.toAdd *
          (g x.toAdd - ∑ s : Multiplicative (ZMod n), ν s * g (s * x).toAdd) =
          ∑ x : ZMod n, g x * (-∑ s : ZMod n, μ s * (g (x + s) - g x)) := by
        refine (Fintype.sum_equiv Multiplicative.ofAdd
          (fun x : ZMod n ↦ g x * (-∑ s : ZMod n, μ s * (g (x + s) - g x)))
          (fun x : Multiplicative (ZMod n) ↦
            g x.toAdd * (g x.toAdd - ∑ s : Multiplicative (ZMod n), ν s * g (s * x).toAdd))
          fun x ↦ ?_).symm
        congr 1
        have hs : ∑ s : Multiplicative (ZMod n),
            ν s * g (s * Multiplicative.ofAdd x).toAdd =
            ∑ s : ZMod n, μ s * g (x + s) := by
          refine (Fintype.sum_equiv Multiplicative.ofAdd
            (fun s : ZMod n ↦ μ s * g (x + s))
            (fun s : Multiplicative (ZMod n) ↦
              ν s * g (s * Multiplicative.ofAdd x).toAdd)
            fun s ↦ ?_).symm
          simp [ν, toAdd_mul, add_comm]
        rw [hs]
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ.sum_eq_one, one_mul]
        rw [toAdd_ofAdd]
        ring
      rw [← h1, hsub, h2]
    rw [hvar, hdir, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (one_sub_spectralRadiusZMod_mul_sum_sq_le hμ g hg_sum)
      (inv_nonneg.mpr (Nat.cast_nonneg n))
  · classical
    have hn : n = 1 := by
      by_contra hne
      have h01 : (0 : ZMod n) ≠ 1 := Ne.symm (mt ZMod.one_eq_zero_iff.mp hne)
      let fx : Multiplicative (ZMod n) → ℝ := Pi.single (Multiplicative.ofAdd (0 : ZMod n)) 1
      apply hex ⟨fx, ?_⟩
      rw [stationaryVar_uniformOn_eq_half_sum]
      have hterm : 0 < (fx (Multiplicative.ofAdd 1) - fx (Multiplicative.ofAdd 0)) ^ 2 := by
        have hne1 : Multiplicative.ofAdd (1 : ZMod n) ≠ 1 := h01.symm
        dsimp only [fx]
        rw [ofAdd_zero, Pi.single_eq_of_ne hne1, Pi.single_eq_same]
        norm_num
      have hle := (Finset.single_le_sum (f := fun b ↦ (fx b - fx (Multiplicative.ofAdd 0)) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (Multiplicative.ofAdd (1 : ZMod n)))).trans
        (Finset.single_le_sum (f := fun a ↦ ∑ b, (fx b - fx a) ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ (Multiplicative.ofAdd (0 : ZMod n))))
      have hcard_pos : (0 : ℝ) < Fintype.card (Multiplicative (ZMod n)) :=
        Nat.cast_pos.mpr Fintype.card_pos
      exact mul_pos (by positivity) (lt_of_lt_of_le hterm hle)
    rw [Kernel.spectralGap_def, ite_eq_right hex, spectralRadiusZMod_of_le_one hn.le, sub_zero]

/-- Discrete-time Fourier upper bound:
$d_{\mathrm{TV}}(\mu^{\star k}, \mathcal{U}) \le \frac{1}{2}\sqrt{n}\,\varrho(\mu)^k$. -/
theorem tvDistVec_zmodConvPow_le {μ : ZMod n → ℝ} (hμ : IsProbDist μ) (k : ℕ) :
    tvDistVec (zmodConvPow μ k) (TauCeti.uniformProb (ZMod n)) ≤
      (1 / 2 : ℝ) * Real.sqrt n * spectralRadiusZMod μ ^ k := by
  have hcard : (Fintype.card (ZMod n) : ℝ) = n := by simp
  have hcs := tvDistVec_le_half_sqrt_card_mul_l2Dist
    (zmodConvPow μ k) (TauCeti.uniformProb (ZMod n))
  rw [hcard, l2Dist_apply] at hcs
  have hl2 : ∑ x : ZMod n, (zmodConvPow μ k x - TauCeti.uniformProb (ZMod n) x) ^ 2 ≤
      (spectralRadiusZMod μ ^ k) ^ 2 := by
    have hp := parseval_zmod_sub_uniform (isProbDist_zmodConvPow hμ k)
    simp only [TauCeti.uniformProb_apply, ZMod.card] at hp ⊢
    have hsum_le : ∑ z ∈ Finset.univ.erase (0 : ZMod n),
        ‖fourierTransformZMod (zmodConvPow μ k) z‖ ^ 2 ≤
        (n : ℝ) * (spectralRadiusZMod μ ^ k) ^ 2 := by
      calc ∑ z ∈ Finset.univ.erase (0 : ZMod n),
            ‖fourierTransformZMod (zmodConvPow μ k) z‖ ^ 2
          = ∑ z ∈ Finset.univ.erase (0 : ZMod n),
              (‖fourierTransformZMod μ z‖ ^ k) ^ 2 := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [fourierTransformZMod_convPow, norm_pow]
        _ ≤ ∑ _z ∈ Finset.univ.erase (0 : ZMod n), (spectralRadiusZMod μ ^ k) ^ 2 := by
            refine Finset.sum_le_sum fun z hz ↦ ?_
            have hle :=
              norm_fourierTransformZMod_le_spectralRadiusZMod μ (Finset.mem_erase.mp hz).1
            exact pow_le_pow_left₀ (by positivity)
              (pow_le_pow_left₀ (norm_nonneg _) hle k) 2
        _ = ((Finset.univ.erase (0 : ZMod n)).card : ℝ) * (spectralRadiusZMod μ ^ k) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * (spectralRadiusZMod μ ^ k) ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have hle_card : (Finset.univ.erase (0 : ZMod n)).card ≤ n := by
              calc (Finset.univ.erase (0 : ZMod n)).card
                  ≤ (Finset.univ : Finset (ZMod n)).card := Finset.card_le_univ _
                _ = n := ZMod.card n
            exact_mod_cast hle_card
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    nlinarith
  have hsqrt : Real.sqrt
      (∑ x : ZMod n, (zmodConvPow μ k x - TauCeti.uniformProb (ZMod n) x) ^ 2) ≤
      spectralRadiusZMod μ ^ k :=
    (Real.sqrt_le_sqrt hl2).trans_eq
      (Real.sqrt_sq (pow_nonneg (spectralRadiusZMod_nonneg μ) k))
  exact hcs.trans (mul_le_mul_of_nonneg_left hsqrt (by positivity))

/-- **Spectral-radius mixing bound** (second part of the spectral bound lemma): for any
probability distribution $\mu$ on $\mathbb{Z}/n\mathbb{Z}$, $t \ge 0$, and $r \in \mathbb{N}$,
$d_{\mathrm{TV}}(t) \le \sqrt{n}\,\varrho(\mu)^{r+1} + \sum_{k=0}^r e^{-t} t^k / k!$. -/
theorem zmod_tvDist_le_poisson_tail {μ : ZMod n → ℝ} (hμ : IsProbDist μ)
    {t : ℝ} (ht : 0 ≤ t) (r : ℕ) :
    (zmodWalkGenerator μ).ctmcMaxTvDist (TauCeti.uniformProb (ZMod n)) t ≤
      Real.sqrt n * spectralRadiusZMod μ ^ (r + 1) +
        ∑ k ∈ Finset.range (r + 1), Real.exp (-t) * t ^ k / (k.factorial : ℝ) := by
  have hsplit := Matrix.ctmcMaxTvDist_le_poisson_split (isMarkovGenerator_zmodWalkGenerator hμ)
    one_pos (departureRate_zmodWalkGenerator_le_one hμ) (uniformProb_vecMul_zmodWalkGenerator hμ)
    (TauCeti.isProbDist_uniformProb) ht (r + 1)
  have hmax : (Matrix.uniformizedChain (zmodWalkGenerator μ) 1).maxTvDist
      (TauCeti.uniformProb (ZMod n)) (r + 1) ≤ Real.sqrt n * spectralRadiusZMod μ ^ (r + 1) := by
    rw [Matrix.maxTvDist_eq_sup']
    refine Finset.sup'_le _ _ fun x _ ↦ ?_
    have htv_eq : tvDistVec ((Matrix.uniformizedChain (zmodWalkGenerator μ) 1 ^ (r + 1)) x)
        (TauCeti.uniformProb (ZMod n)) =
        tvDistVec (zmodConvPow μ (r + 1)) (TauCeti.uniformProb (ZMod n)) := by
      simp only [tvDistVec_apply, TauCeti.uniformProb_apply,
        uniformizedChain_zmodWalkGenerator_one_pow]
      congr 1
      exact Fintype.sum_equiv (Equiv.addRight (-x)) _ _ fun y ↦ by
        simp [Equiv.coe_addRight, sub_eq_add_neg]
    rw [htv_eq]
    have hbd := tvDistVec_zmodConvPow_le hμ (r + 1)
    have hnn : 0 ≤ Real.sqrt n * spectralRadiusZMod μ ^ (r + 1) :=
      mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (spectralRadiusZMod_nonneg μ) _)
    linarith
  have hpoiss : ∑ k ∈ Finset.range (r + 1),
      Real.exp (-(1 * t)) * ((1 * t) ^ k / (k.factorial : ℝ)) =
      ∑ k ∈ Finset.range (r + 1), Real.exp (-t) * t ^ k / (k.factorial : ℝ) := by
    refine Finset.sum_congr rfl fun k _ ↦ by
      simp_rw [one_mul]
      rw [mul_div_assoc']
  linarith [hsplit, hmax, hpoiss]

end SpectralBounds

/-! ### 3. Random symmetric measures mix quickly (`lm:random`) -/

section RandomSymmetricMeasure

/-- Random symmetric jump distribution $\mu = \frac{1}{d} \sum_{k=1}^d
\frac{\delta_{Y_k} + \delta_{-Y_k}}{2}$ on $\mathbb{Z}/n\mathbb{Z}$ induced by
$Y : \mathrm{Fin}\,d \to \mathbb{Z}/n\mathbb{Z}$. -/
noncomputable def randomSymmMeasure {n d : ℕ} (Y : Fin d → ZMod n) (x : ZMod n) : ℝ :=
  (1 / (d : ℝ)) * ∑ k : Fin d,
    ((if x = Y k then (1 / 2 : ℝ) else 0) + (if x = -Y k then (1 / 2 : ℝ) else 0))

/-- Definitional expansion of `ProbabilityTheory.randomSymmMeasure`. -/
lemma randomSymmMeasure_def {n d : ℕ} (Y : Fin d → ZMod n) :
    randomSymmMeasure Y = fun x ↦ (1 / (d : ℝ)) * ∑ k : Fin d,
      ((if x = Y k then (1 / 2 : ℝ) else 0) + (if x = -Y k then (1 / 2 : ℝ) else 0)) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.randomSymmMeasure`. -/
@[simp, grind =]
lemma randomSymmMeasure_apply {n d : ℕ} (Y : Fin d → ZMod n) (x : ZMod n) :
    randomSymmMeasure Y x = (1 / (d : ℝ)) * ∑ k : Fin d,
      ((if x = Y k then (1 / 2 : ℝ) else 0) + (if x = -Y k then (1 / 2 : ℝ) else 0)) := rfl

/-- For `d > 0` and `[NeZero n]`, `randomSymmMeasure Y` is a probability distribution on
$\mathbb{Z}/n\mathbb{Z}$. -/
theorem isProbDist_randomSymmMeasure {n d : ℕ} [NeZero n] (hd : 0 < d) (Y : Fin d → ZMod n) :
    IsProbDist (randomSymmMeasure Y) := by
  rw [isProbDist_iff]
  refine ⟨fun x ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ add_nonneg
    (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)), ?_⟩
  simp only [randomSymmMeasure_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner (k : Fin d) :
      ∑ x : ZMod n, ((if x = Y k then (1 / 2 : ℝ) else 0) +
        (if x = -Y k then (1 / 2 : ℝ) else 0)) = 1 := by
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp [hd_ne]

/-- Symmetry of `ProbabilityTheory.randomSymmMeasure`: $\mu(-x) = \mu(x)$. -/
theorem randomSymmMeasure_symm {n d : ℕ} (Y : Fin d → ZMod n) (x : ZMod n) :
    randomSymmMeasure Y (-x) = randomSymmMeasure Y x := by
  simp only [randomSymmMeasure_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : (-x = Y k) ↔ (x = -Y k) := neg_eq_iff_eq_neg
  have h2 : (-x = -Y k) ↔ (x = Y k) := neg_inj
  simp only [h1, h2, add_comm]

/-- Cosine formula for the Fourier transform of `randomSymmMeasure Y`:
$\widehat{\mu}(z) = \frac{1}{d} \sum_{k=1}^d \cos(2\pi z Y_k / n)$. -/
theorem fourierTransformZMod_randomSymmMeasure {n d : ℕ} [NeZero n] (Y : Fin d → ZMod n)
    (z : ZMod n) :
    fourierTransformZMod (randomSymmMeasure Y) z =
      (((1 / (d : ℝ)) * ∑ k : Fin d,
        Real.cos (2 * Real.pi * (z.val : ℝ) * ((Y k).val : ℝ) / (n : ℝ)) : ℝ) : ℂ) := by
  rw [fourierTransformZMod_eq_sum_stdAddChar]
  simp only [randomSymmMeasure_apply, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_add,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsum_k :
      ∑ y : ZMod n,
        (((if y = Y k then (1 / 2 : ℝ) else 0 : ℝ) : ℂ) +
          ((if y = -Y k then (1 / 2 : ℝ) else 0 : ℝ) : ℂ)) *
          ZMod.stdAddChar (y * z) =
        (1 / 2 : ℂ) * (ZMod.stdAddChar (Y k * z) + ZMod.stdAddChar (-(Y k * z))) := by
    simp only [apply_ite (Complex.ofReal), Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat, Complex.ofReal_zero, add_mul, Finset.sum_add_distrib, ite_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, neg_mul]
    ring
  rw [hsum_k]
  have hcos :
      (1 / 2 : ℂ) * (ZMod.stdAddChar (Y k * z) + ZMod.stdAddChar (-(Y k * z))) =
        (Real.cos (2 * (Real.pi * ((z.val : ℝ) * ((Y k).val : ℝ))) / (n : ℝ)) : ℂ) := by
    have hpos := (exp_zmod_eq_stdAddChar (Y k) z).symm
    have hneg : ZMod.stdAddChar (-(Y k * z)) =
        Complex.exp
          (-(2 * Real.pi * Complex.I * ((z.val : ℂ) * ((Y k).val : ℂ)) / (n : ℂ))) := by
      rw [AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply, ← Circle.coe_inv,
        Circle.coe_inv_eq_conj, ← ZMod.stdAddChar_apply]
      rw [hpos, ← Complex.exp_conj]
      congr 1
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_natCast]
      ring
    rw [hpos, hneg]
    set θ : ℝ := 2 * (Real.pi * ((z.val : ℝ) * ((Y k).val : ℝ))) / (n : ℝ)
    have harg1 : 2 * Real.pi * Complex.I * ((z.val : ℂ) * ((Y k).val : ℂ)) / (n : ℂ) =
        (θ : ℂ) * Complex.I := by
      simp only [θ]; push_cast; ring
    rw [harg1, Complex.ofReal_cos, Complex.cos]
    ring
  exact hcos

/-- Centeredness of the cosine harmonics on $\mathbb{Z}/n\mathbb{Z}$: for $z \ne 0$,
$\sum_{y \in \mathbb{Z}/n\mathbb{Z}} \cos(2\pi z y / n) = 0$. -/
theorem real_cos_uniform_zmod_sum_eq_zero {n : ℕ} [NeZero n] {z : ZMod n} (hz : z ≠ 0) :
    ∑ y : ZMod n, Real.cos (2 * Real.pi * (z.val : ℝ) * (y.val : ℝ) / (n : ℝ)) = 0 := by
  have hterm (y : ZMod n) :
      Real.cos (2 * Real.pi * (z.val : ℝ) * (y.val : ℝ) / (n : ℝ)) =
        (ZMod.stdAddChar (y * z)).re := by
    rw [← exp_zmod_eq_stdAddChar y z]
    set θ : ℝ := 2 * Real.pi * (z.val : ℝ) * (y.val : ℝ) / (n : ℝ)
    have harg : 2 * Real.pi * Complex.I * ((z.val : ℂ) * (y.val : ℂ)) / (n : ℂ) =
        (θ : ℂ) * Complex.I := by
      simp only [θ]; push_cast; ring
    rw [harg, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
      Complex.mul_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
    ring
  simp_rw [hterm, ← Complex.re_sum]
  have hsum : ∑ y : ZMod n, ZMod.stdAddChar (y * z) = 0 := by
    simpa [mul_comm, hz] using sum_stdAddChar_mul_eq_ite z
  rw [hsum, Complex.zero_re]

private lemma uniformFintype_pi_measure_eq {n d : ℕ} [NeZero n] :
    (PMF.uniformFintype (Fin d → ZMod n)).toMeasure =
      Measure.pi (fun _ : Fin d ↦ (PMF.uniformFintype (ZMod n)).toMeasure) := by
  refine Measure.ext_of_singleton fun Y ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton Y), PMF.uniformFintype_apply,
    Measure.pi_singleton, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ZMod.card]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
    PMF.uniformFintype_apply, ZMod.card]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.inv_pow]
  push_cast
  rfl

/-- Single-frequency Hoeffding tail bound for `randomSymmMeasure`: for $z \ne 0$ and $a \ge 0$,
$\mathbb{P}(|\widehat{\mu}(z)| \ge a) \le 2 e^{-d a^2 / 2}$. -/
theorem prob_norm_fourierTransformZMod_randomSymmMeasure_ge_le {n d : ℕ} [NeZero n] (hd : 0 < d)
    {z : ZMod n} (hz : z ≠ 0) {a : ℝ} (ha : 0 ≤ a) :
    (PMF.uniformFintype (Fin d → ZMod n)).toMeasure.real
        {Y : Fin d → ZMod n | a ≤ ‖fourierTransformZMod (randomSymmMeasure Y) z‖} ≤
      2 * Real.exp (-(d : ℝ) * a ^ 2 / 2) := by
  let Ω := Fin d → ZMod n
  let P : Measure Ω := (PMF.uniformFintype Ω).toMeasure
  let φ : ZMod n → ℝ :=
    fun y ↦ Real.cos (2 * Real.pi * (z.val : ℝ) * (y.val : ℝ) / (n : ℝ))
  let X : Fin d → Ω → ℝ := fun k Y ↦ φ (Y k)
  have hPi : P = Measure.pi (fun _ : Fin d ↦ (PMF.uniformFintype (ZMod n)).toMeasure) :=
    uniformFintype_pi_measure_eq
  have hind_coord : iIndepFun (fun k (Y : Ω) ↦ Y k) P := by
    rw [hPi]
    exact iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hind : iIndepFun X P := hind_coord.comp (fun _ ↦ φ) (fun _ ↦ measurable_of_finite _)
  have hind_neg : iIndepFun (fun k Y ↦ -X k Y) P :=
    hind.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
  have hint (k : Fin d) : P[X k] = 0 := by
    have h_int : Integrable (X k) P := Integrable.of_finite
    rw [integral_fintype h_int]
    have hreal (Y : Ω) : P.real {Y} = ((n : ℝ) ^ d)⁻¹ := by
      rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton Y),
        PMF.uniformFintype_apply, Fintype.card_fun, Fintype.card_fin, ZMod.card,
        ENNReal.toReal_inv]
      simp
    simp_rw [hreal, smul_eq_mul, ← Finset.mul_sum]
    have hsum_split : ∑ Y : Ω, X k Y =
        ((Fintype.card (∀ j : {j : Fin d // j ≠ k}, ZMod n) : ℕ) : ℝ) * ∑ y : ZMod n, φ y := by
      have hfib := Fintype.sum_equiv (Equiv.piSplitAt k (fun _ : Fin d ↦ ZMod n))
        (fun Y : Ω ↦ X k Y)
        (fun p : ZMod n × (∀ j : {j : Fin d // j ≠ k}, ZMod n) ↦ φ p.1)
        fun Y ↦ by simp [X, Equiv.piSplitAt]
      rw [hfib, Fintype.sum_prod_type]
      simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.mul_sum]
    have hsum_zero : ∑ Y : Ω, X k Y = 0 := by
      rw [hsum_split, real_cos_uniform_zmod_sum_eq_zero hz, mul_zero]
    rw [hsum_zero, mul_zero]
  have hint_neg (k : Fin d) : P[fun Y ↦ -X k Y] = 0 := by
    rw [integral_neg, hint k, neg_zero]
  have hsub (k : Fin d) : HasSubgaussianMGF (X k) 1 P := by
    have hcc := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := P)
      (X := X k) (a := -1) (b := 1) (measurable_of_finite _).aemeasurable
      (ae_of_all P fun Y ↦ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩) (hint k)
    have hc : (‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 = (1 : ℝ≥0) := by
      ext; norm_num
    rwa [hc] at hcc
  have hsub_neg (k : Fin d) : HasSubgaussianMGF (fun Y ↦ -X k Y) 1 P := by
    have hcc := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := P)
      (X := fun Y ↦ -X k Y) (a := -1) (b := 1) (measurable_of_finite _).aemeasurable
      (ae_of_all P fun Y ↦ ⟨by linarith [Real.cos_le_one (2 * Real.pi * (z.val : ℝ) *
        ((Y k).val : ℝ) / (n : ℝ))],
        by linarith [Real.neg_one_le_cos (2 * Real.pi * (z.val : ℝ) *
          ((Y k).val : ℝ) / (n : ℝ))]⟩) (hint_neg k)
    have hc : (‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 = (1 : ℝ≥0) := by
      ext; norm_num
    rwa [hc] at hcc
  have hpos_tail : P.real {Y : Ω | (d : ℝ) * a ≤ ∑ k : Fin d, X k Y} ≤
      Real.exp (-(d : ℝ) * a ^ 2 / 2) := by
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind
      (c := fun _ ↦ (1 : ℝ≥0)) (s := Finset.univ) (fun k _ ↦ hsub k)
      (mul_nonneg (Nat.cast_nonneg d) ha)
    refine h.trans_eq ?_
    congr 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_natCast, mul_one]
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    field_simp [hd_ne]
  have hneg_tail : P.real {Y : Ω | (d : ℝ) * a ≤ ∑ k : Fin d, (-X k Y)} ≤
      Real.exp (-(d : ℝ) * a ^ 2 / 2) := by
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind_neg
      (c := fun _ ↦ (1 : ℝ≥0)) (s := Finset.univ) (fun k _ ↦ hsub_neg k)
      (mul_nonneg (Nat.cast_nonneg d) ha)
    refine h.trans_eq ?_
    congr 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_natCast, mul_one]
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    field_simp [hd_ne]
  have hsub_set : {Y : Ω | a ≤ ‖fourierTransformZMod (randomSymmMeasure Y) z‖} ⊆
      {Y : Ω | (d : ℝ) * a ≤ ∑ k : Fin d, X k Y} ∪
        {Y : Ω | (d : ℝ) * a ≤ ∑ k : Fin d, (-X k Y)} := by
    intro Y hY
    rw [Set.mem_ofPred_eq, fourierTransformZMod_randomSymmMeasure, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ)),
      one_div] at hY
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have habs : (d : ℝ) * a ≤ |∑ k : Fin d, X k Y| := by
      have hmul := mul_le_mul_of_nonneg_left hY hd_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul] at hmul
    rcases le_abs.mp habs with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by simpa [Finset.sum_neg_distrib] using h2)
  have hunion := (measureReal_mono hsub_set (measure_ne_top P _)).trans
    (measureReal_union_le _ _)
  exact hunion.trans (by linarith)

/-- **Random symmetric measures mix quickly**: for $Y = (Y_1, \dots, Y_d)$ i.i.d. uniform on
$\mathbb{Z}/n\mathbb{Z}$ ($d \ge 1$) and $\mu = \frac{1}{d}\sum_{k=1}^d
\frac{\delta_{Y_k} + \delta_{-Y_k}}{2}$,
$\mathbb{P}\bigl(\varrho(\mu) \ge 2\sqrt{(\log n)/d}\bigr) \le \frac{1}{n}$. -/
theorem prob_spectralRadiusZMod_randomSymmMeasure_ge_le {n d : ℕ} [NeZero n] (hd : 0 < d) :
    (PMF.uniformFintype (Fin d → ZMod n)).toMeasure.real
        {Y : Fin d → ZMod n |
          2 * Real.sqrt (Real.log n / d) ≤ spectralRadiusZMod (randomSymmMeasure Y)} ≤
      (n : ℝ)⁻¹ := by
  let Ω := Fin d → ZMod n
  let P : Measure Ω := (PMF.uniformFintype Ω).toMeasure
  by_cases hn1 : n ≤ 1
  · have hn : n = 1 := by have := NeZero.pos n; omega
    subst hn
    simp only [Nat.cast_one, Real.log_one, zero_div, Real.sqrt_zero, mul_zero, inv_one]
    exact measureReal_le_one
  · have h1lt : 1 < n := Nat.lt_of_not_ge hn1
    let a : ℝ := 2 * Real.sqrt (Real.log n / d)
    have ha_nn : 0 ≤ a := by positivity
    let S : Finset (ZMod n) :=
      (Finset.univ.erase (0 : ZMod n)).filter (fun z ↦ z.val ≤ n / 2)
    have hcover : {Y : Ω | a ≤ spectralRadiusZMod (randomSymmMeasure Y)} ⊆
        ⋃ z ∈ S, {Y : Ω | a ≤ ‖fourierTransformZMod (randomSymmMeasure Y) z‖} := by
      intro Y hY
      rw [Set.mem_ofPred_eq, spectralRadiusZMod_def, dite_eq_left h1lt] at hY
      obtain ⟨z, hz_mem, hz_eq⟩ := Finset.exists_mem_eq_sup'
        ⟨1, Finset.mem_erase.mpr
          ⟨mt ZMod.one_eq_zero_iff.mp (by omega), Finset.mem_univ _⟩⟩
        (fun z ↦ ‖fourierTransformZMod (randomSymmMeasure Y) z‖)
      have hz_ne : z ≠ 0 := (Finset.mem_erase.mp hz_mem).1
      have hnorm : a ≤ ‖fourierTransformZMod (randomSymmMeasure Y) z‖ := by
        simpa only [← hz_eq] using hY
      by_cases hval : z.val ≤ n / 2
      · exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hz_mem, hval⟩) hnorm
      · have hneg_ne : -z ≠ 0 := neg_ne_zero.mpr hz_ne
        have hneg_val : (-z).val ≤ n / 2 := by
          rw [ZMod.neg_val, ite_eq_right hz_ne]
          omega
        have hnorm_neg : a ≤ ‖fourierTransformZMod (randomSymmMeasure Y) (-z)‖ := by
          rwa [fourierTransformZMod_neg_of_symm (randomSymmMeasure_symm Y) z]
        exact Set.mem_biUnion
          (Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨hneg_ne, Finset.mem_univ _⟩, hneg_val⟩)
          hnorm_neg
    have hbi :
        P.real (⋃ z ∈ S,
            {Y : Ω | a ≤ ‖fourierTransformZMod (randomSymmMeasure Y) z‖}) ≤
          ∑ z ∈ S,
            P.real {Y : Ω | a ≤ ‖fourierTransformZMod (randomSymmMeasure Y) z‖} := by
      have hm := measure_biUnion_finset_le (μ := P) S
        (fun z ↦ {Y : Ω | a ≤ ‖fourierTransformZMod (randomSymmMeasure Y) z‖})
      rw [Measure.real_def]
      refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top P _)
        hm).trans_eq ?_
      rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]
      rfl
    have hexp_eq : 2 * Real.exp (-(d : ℝ) * a ^ 2 / 2) = 2 / (n : ℝ) ^ 2 := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
      have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast h1lt.le)
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have ha2 : a ^ 2 = 4 * (Real.log n / d) := by
        dsimp only [a]; rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_nn hd_pos.le)]; norm_num
      rw [ha2]
      have hpow : -(d : ℝ) * (4 * (Real.log n / d)) / 2 = Real.log (((n : ℝ) ^ 2)⁻¹) := by
        rw [Real.log_inv, Real.log_pow]
        field_simp [hd_pos.ne']
        ring
      rw [hpow, Real.exp_log (inv_pos.mpr (pow_pos hn_pos 2)), div_eq_mul_inv]
    have hterm_le : ∀ z ∈ S,
        P.real {Y : Ω | a ≤ ‖fourierTransformZMod (randomSymmMeasure Y) z‖} ≤
          2 / (n : ℝ) ^ 2 := by
      intro z hz
      have hz_ne : z ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hz).1).1
      exact (prob_norm_fourierTransformZMod_randomSymmMeasure_ge_le hd hz_ne ha_nn).trans_eq
        hexp_eq
    have hcard_S : S.card ≤ n / 2 := by
      have hinj : Set.InjOn ZMod.val (S : Set (ZMod n)) :=
        fun x _ y _ h ↦ ZMod.val_injective n h
      have himg : S.image ZMod.val ⊆ Finset.Icc 1 (n / 2) := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨z, hz, rfl⟩
        have hz_ne : z ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hz).1).1
        have hz_val : z.val ≤ n / 2 := (Finset.mem_filter.mp hz).2
        exact Finset.mem_Icc.mpr ⟨ZMod.val_pos.mpr hz_ne, hz_val⟩
      calc S.card = (S.image ZMod.val).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 (n / 2)).card := Finset.card_le_card himg
        _ = n / 2 := by simp
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hS_real : (S.card : ℝ) ≤ (n : ℝ) / 2 := by
      have hnat : (S.card : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hcard_S
      exact hnat.trans (Nat.cast_div_le)
    calc P.real {Y : Ω | a ≤ spectralRadiusZMod (randomSymmMeasure Y)}
        ≤ P.real (⋃ z ∈ S,
            {Y : Ω | a ≤ ‖fourierTransformZMod (randomSymmMeasure Y) z‖}) :=
          measureReal_mono hcover (measure_ne_top P _)
      _ ≤ ∑ z ∈ S,
            P.real {Y : Ω | a ≤ ‖fourierTransformZMod (randomSymmMeasure Y) z‖} := hbi
      _ ≤ ∑ _z ∈ S, 2 / (n : ℝ) ^ 2 := Finset.sum_le_sum hterm_le
      _ = (S.card : ℝ) * (2 / (n : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n : ℝ) / 2) * (2 / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hS_real (by positivity)
      _ = (n : ℝ)⁻¹ := by field_simp [hn_pos.ne']

/-- Existence of a sparse symmetric measure on $\mathbb{Z}/n\mathbb{Z}$ ($n \ge 2$, $d \ge 1$)
with spectral radius strictly below $2\sqrt{(\log n)/d}$. -/
theorem exists_randomSymmMeasure_spectralRadius_lt {n d : ℕ} [NeZero n] (hn : 2 ≤ n)
    (hd : 0 < d) :
    ∃ Y : Fin d → ZMod n,
      spectralRadiusZMod (randomSymmMeasure Y) < 2 * Real.sqrt (Real.log n / d) := by
  let Ω := Fin d → ZMod n
  let P : Measure Ω := (PMF.uniformFintype Ω).toMeasure
  have hprob := prob_spectralRadiusZMod_randomSymmMeasure_ge_le (n := n) hd
  have hlt : (n : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < n))
  by_contra! hall
  have huniv : {Y : Ω | 2 * Real.sqrt (Real.log n / d) ≤
      spectralRadiusZMod (randomSymmMeasure Y)} = Set.univ :=
    Set.eq_univ_iff_forall.mpr hall
  rw [show (PMF.uniformFintype (Fin d → ZMod n)).toMeasure = P from rfl, huniv,
    probReal_univ] at hprob
  linarith

end RandomSymmetricMeasure

end Papers.arxiv_2611_23180
