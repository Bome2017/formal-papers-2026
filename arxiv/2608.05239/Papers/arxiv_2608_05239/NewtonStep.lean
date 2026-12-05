module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Li, Yi Liu, Lin Wang, "Persistence of
   invariant graphs for twist maps under analytic perturbations", arXiv:2608.05239,
   https://arxiv.org/abs/2608.05239v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2608_05239.Defs
public import Papers.arxiv_2608_05239.StripAlg
public import Papers.arxiv_2608_05239.StripCohomology
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Analytic Newton Compatibility Identity, Factorization, and One-Step Correction

Step 1 and Step 2 of the analytic Newton iteration for the scalar conjugacy equation
$\Delta_\omega u = f(\theta + u(\theta))$: the exact compatibility identity via a periodic
holomorphic primitive and symmetry of $\Delta_\omega$, the operator factorization of the linearized
operator $L v = \Delta_\omega v - f'(h) v$, and the construction and quadratic error estimates for
the one-step correction $v$ on shrinking complex strips.

## Main declarations

- `stripPrimitive`, `memStripAlg_stripPrimitive`, `hasDerivAt_stripPrimitive`: periodic
  holomorphic primitive of a zero-average function in $\mathcal{A}_{r_f}$.
- `stripAvg_deriv_mul_secondDiff`, `newtonCompatibility_integral`: exact compatibility identity
  $\langle (1 + u')(\Delta_\omega u - f \circ (\mathrm{Id} + u)) \rangle = 0$.
- `newtonFactorization`: exact operator factorization for $L(h' w)$.
- `newtonB1`, `newtonOneStepCorrection`: explicit exponent loss constant $B_1$ and the one-step
  analytic Newton correction $v = h' w$ with strip estimates and quadratic Taylor remainder.

## Source correspondence

From `Persistence_Analytic_IG_10.14.tex`:
- Step 1 (`\label{eq:newton-exact-compatibility}`, lines 895–918): `stripPrimitive`,
  `stripAvg_deriv_mul_secondDiff`, `newtonCompatibility_integral`.
- Step 2 (`\label{eq:newton-factorization}`, lines 920–1039):
  `newtonFactorization`, `newtonB1`, `newtonOneStepCorrection`.

## Formalization Notes

None.
-/

public section
open Filter MeasureTheory Set
open scoped Topology
namespace Papers.arxiv_2608_05239

/-! ### 1. Periodic holomorphic primitive and exact compatibility identity -/

/-- Periodic Fourier primitive
$V(z) = \sum_{k \ne 0} \frac{\widehat{f}(k)}{2\pi i k} e^{2\pi i k z}$ of a zero-average
function $f$ on horizontal strips. -/
noncomputable def stripPrimitive (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' k : ℤ,
    (if k = 0 then (0 : ℂ) else
      stripFourier f k / (2 * Real.pi * Complex.I * (k : ℂ))) *
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * z)

/-- Definitional formula for `stripPrimitive`. -/
theorem stripPrimitive_def (f : ℂ → ℂ) (z : ℂ) :
    stripPrimitive f z = ∑' k : ℤ,
      (if k = 0 then (0 : ℂ) else
        stripFourier f k / (2 * Real.pi * Complex.I * (k : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * z) := by rfl

/-- The Fourier primitive `stripPrimitive f` is unconditionally $1$-periodic on $\mathbb{C}$. -/
theorem stripPrimitive_periodic (f : ℂ → ℂ) : Function.Periodic (stripPrimitive f) 1 := by
  intro z
  dsimp only [stripPrimitive]
  refine tsum_congr fun k ↦ ?_
  have heq : 2 * Real.pi * Complex.I * (k : ℂ) * (z + 1) =
      2 * Real.pi * Complex.I * (k : ℂ) * z + (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma norm_stripPrimitive_coeff_le (f : ℂ → ℂ) (k : ℤ) :
    ‖if k = 0 then (0 : ℂ) else
        stripFourier f k / (2 * Real.pi * Complex.I * (k : ℂ))‖ ≤
      ‖stripFourier f k‖ := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, norm_div]
    have hden : 1 ≤ ‖2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)‖ := by
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
      have hnorm : ‖2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)‖ = 2 * Real.pi * |(k : ℝ)| := by
        simp [Complex.norm_real]
      rw [hnorm]
      nlinarith [Real.two_le_pi]
    exact div_le_self (norm_nonneg _) hden

private lemma norm_stripPrimitive_term_le {r' : ℝ} (f : ℂ → ℂ) (k : ℤ) {w : ℂ}
    (hw : w ∈ stripC r') :
    ‖(if k = 0 then (0 : ℂ) else stripFourier f k / (2 * Real.pi * Complex.I * (k : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * w)‖ ≤
      ‖stripFourier f k‖ * Real.exp (2 * Real.pi * r' * |(k : ℝ)|) := by
  rw [norm_mul, Complex.norm_exp]
  have hre : (2 * Real.pi * Complex.I * (k : ℂ) * w).re = -2 * Real.pi * (k : ℝ) * w.im := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre]
  have hexp : Real.exp (-2 * Real.pi * (k : ℝ) * w.im) ≤
      Real.exp (2 * Real.pi * r' * |(k : ℝ)|) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : -2 * Real.pi * (k : ℝ) * w.im ≤ |2 * Real.pi * (k : ℝ) * w.im| := by
      rw [show -2 * Real.pi * (k : ℝ) * w.im = -(2 * Real.pi * (k : ℝ) * w.im) by ring]
      exact neg_le_abs _
    have h2 : |2 * Real.pi * (k : ℝ) * w.im| = 2 * Real.pi * |w.im| * |(k : ℝ)| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
      ring
    have hwim : |w.im| ≤ r' := (mem_stripC_iff.mp hw).le
    calc
      -2 * Real.pi * (k : ℝ) * w.im ≤ 2 * Real.pi * |w.im| * |(k : ℝ)| := h1.trans_eq h2
      _ ≤ 2 * Real.pi * r' * |(k : ℝ)| := by gcongr
  exact mul_le_mul (norm_stripPrimitive_coeff_le f k) hexp (Real.exp_nonneg _) (norm_nonneg _)

/-- On every strictly narrower strip $0 < r' < r_f$, the Fourier primitive `stripPrimitive f`
belongs to `MemStripAlg r'`. -/
theorem memStripAlg_stripPrimitive {r' r_f : ℝ} (hr' : 0 < r') (hr'f : r' < r_f)
    {f : ℂ → ℂ} (hf : MemStripAlg r_f f) : MemStripAlg r' (stripPrimitive f) := by
  have hr_f : 0 < r_f := hr'.trans hr'f
  have hsum := summable_stripFourier_mul_exp hr_f hr'f hf
  let F : ℤ → ℂ → ℂ := fun k z ↦
    (if k = 0 then (0 : ℂ) else stripFourier f k / (2 * Real.pi * Complex.I * (k : ℂ))) *
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * z)
  have hF_diff : ∀ k : ℤ, DifferentiableOn ℂ (F k) (stripC r') := fun k ↦
    (((differentiable_id.const_mul _).cexp).const_mul _).differentiableOn
  have hdiff : DifferentiableOn ℂ (stripPrimitive f) (stripC r') :=
    Complex.differentiableOn_tsum_of_summable_norm hsum hF_diff (isOpen_stripC r')
      fun k w hw ↦ norm_stripPrimitive_term_le f k hw
  refine MemStripAlg.of_bound (stripPrimitive_periodic f) hdiff
    (M := ∑' k : ℤ, ‖stripFourier f k‖ * Real.exp (2 * Real.pi * r' * |(k : ℝ)|)) fun z hz ↦ ?_
  have hsum_z : Summable (fun k : ℤ ↦ F k z) :=
    Summable.of_norm_bounded hsum fun k ↦ norm_stripPrimitive_term_le f k hz
  exact (norm_tsum_le_tsum_norm hsum_z.norm).trans
    (hsum_z.norm.tsum_le_tsum (fun k ↦ norm_stripPrimitive_term_le f k hz) hsum)

/-- Whenever `MemStripAlg r_f f` and $\langle f \rangle = 0$, the Fourier primitive
`stripPrimitive f` is a complex derivative primitive of $f$ at every $z \in \mathrm{stripC}(r_f)$.
-/
theorem hasDerivAt_stripPrimitive {r_f : ℝ} (hr_f : 0 < r_f) {f : ℂ → ℂ} (hf : MemStripAlg r_f f)
    (hf_avg : stripAvg f = 0) {z : ℂ} (hz : z ∈ stripC r_f) :
    HasDerivAt (stripPrimitive f) (f z) z := by
  let r' : ℝ := (|z.im| + r_f) / 2
  have hzr' : z ∈ stripC r' := by
    rw [mem_stripC_iff] at hz ⊢
    dsimp [r']; linarith
  have hr' : 0 < r' := by
    have : 0 ≤ |z.im| := abs_nonneg _
    dsimp [r']; linarith
  have hr'f : r' < r_f := by
    rw [mem_stripC_iff] at hz
    dsimp [r']; linarith
  have hsum := summable_stripFourier_mul_exp hr_f hr'f hf
  let F : ℤ → ℂ → ℂ := fun k w ↦
    (if k = 0 then (0 : ℂ) else stripFourier f k / (2 * Real.pi * Complex.I * (k : ℂ))) *
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * w)
  have hF_diff : ∀ k : ℤ, DifferentiableOn ℂ (F k) (stripC r') := fun k ↦
    (((differentiable_id.const_mul _).cexp).const_mul _).differentiableOn
  have hhasSum := Complex.hasSum_deriv_of_summable_norm hsum hF_diff (isOpen_stripC r')
    (fun k w hw ↦ norm_stripPrimitive_term_le f k hw) hzr'
  have hderiv_term : ∀ k : ℤ, deriv (F k) z =
      stripFourier f k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * z) := by
    intro k
    by_cases hk : k = 0
    · subst hk
      have hF0 : F 0 = fun _ ↦ 0 := by ext w; simp [F]
      rw [hF0, deriv_const, stripFourier_zero, hf_avg, zero_mul]
    · have hline : HasDerivAt (fun w : ℂ ↦ 2 * Real.pi * Complex.I * (k : ℂ) * w)
          (2 * Real.pi * Complex.I * (k : ℂ)) z := by
        simpa using (hasDerivAt_id z).const_mul (2 * Real.pi * Complex.I * (k : ℂ))
      have hFk : HasDerivAt (F k)
          ((stripFourier f k / (2 * Real.pi * Complex.I * (k : ℂ))) *
            (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * z) *
              (2 * Real.pi * Complex.I * (k : ℂ)))) z := by
        simpa [F, hk] using (hline.cexp).const_mul
          (stripFourier f k / (2 * Real.pi * Complex.I * (k : ℂ)))
      have hden : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
        · exact_mod_cast Real.pi_ne_zero
        · exact_mod_cast hk
      rw [hFk.deriv]
      field_simp [hden]
  have hderiv_eq : deriv (stripPrimitive f) z = f z := by
    change deriv (fun w ↦ ∑' k : ℤ, F k w) z = f z
    rw [← hhasSum.tsum_eq]
    simp_rw [hderiv_term]
    exact tsum_stripFourier_mul_exp_eq hr_f hf hz
  have hprim_alg := memStripAlg_stripPrimitive hr' hr'f hf
  exact hderiv_eq ▸ (hprim_alg.differentiableAt hzr').hasDerivAt

private lemma hasDerivAt_ofReal_strip {R : ℝ} (hR : 0 < R) {g : ℂ → ℂ} (hg : MemStripAlg R g)
    (x : ℝ) : HasDerivAt (fun t : ℝ ↦ g (t : ℂ)) (deriv g (x : ℂ)) x :=
  (hg.differentiableAt (ofReal_mem_stripC hR x)).hasDerivAt.comp_ofReal

private lemma hasDerivAt_ofReal_strip_add {R : ℝ} (hR : 0 < R) {g : ℂ → ℂ} (hg : MemStripAlg R g)
    (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ g ((t : ℂ) + (c : ℂ))) (deriv g ((x : ℂ) + (c : ℂ))) x := by
  have hzc : (x : ℂ) + (c : ℂ) ∈ stripC R := add_ofReal_mem_stripC (ofReal_mem_stripC hR x) c
  have hid : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (c : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp.add_const (c : ℂ)
  have hc := ((hg.differentiableAt hzc).hasDerivAt.comp x hid)
  simpa [Function.comp_def] using hc

private lemma stripAvg_deriv_eq_zero {R : ℝ} (hR : 0 < R) {g : ℂ → ℂ} (hg : MemStripAlg R g) :
    stripAvg (deriv g) = 0 := by
  have hdu : MemStripAlg (R / 2) (deriv g) := by
    simpa [sub_half] using hg.deriv (half_pos hR)
  have hint : IntervalIntegrable (fun t : ℝ ↦ deriv g (t : ℂ)) volume 0 1 :=
    hdu.intervalIntegrable (half_pos hR) 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_ofReal_strip hR hg x) hint
  have hper : g (1 : ℂ) = g (0 : ℂ) := by simpa using hg.periodic (0 : ℂ)
  rw [stripAvg_def, hftc]
  simp only [Complex.ofReal_one, Complex.ofReal_zero]
  rw [hper, sub_self]

/-- Symmetry and integration by parts identity $\langle u' \Delta_\omega u \rangle = 0$ for
any periodic holomorphic function $u \in \mathcal{A}_R$ ($R > 0$). -/
theorem stripAvg_deriv_mul_secondDiff {R : ℝ} (hR : 0 < R) (ω : ℝ) {u : ℂ → ℂ}
    (hu : MemStripAlg R u) : stripAvg (fun z ↦ deriv u z * secondDiff ω u z) = 0 := by
  have hR2 : 0 < R / 2 := half_pos hR
  have hdu : MemStripAlg (R / 2) (deriv u) := by
    simpa [sub_half] using hu.deriv hR2
  have hu2 : MemStripAlg (R / 2) u := hu.mono (by linarith)
  have hp_alg : MemStripAlg (R / 2) (fun z ↦ deriv u z * u (z + (ω : ℂ))) :=
    hdu.mul (hu2.shiftPlus ω)
  have hm_alg : MemStripAlg (R / 2) (fun z ↦ deriv u z * u (z - (ω : ℂ))) :=
    hdu.mul (hu2.shiftMinus ω)
  have hz_alg : MemStripAlg (R / 2) (fun z ↦ deriv u z * u z) := hdu.mul hu2
  have hshift_alg : MemStripAlg (R / 2) (fun z ↦ u (z - (ω : ℂ)) * deriv u z) :=
    (hu2.shiftMinus ω).mul hdu
  have hshift_avg : stripAvg (fun z ↦ u z * deriv u (z + (ω : ℂ))) =
      stripAvg (fun z ↦ deriv u z * u (z - (ω : ℂ))) := by
    have h1 := stripAvg_comp_shift hR2 hshift_alg ω
    have heq1 : (fun z ↦ u (z - (ω : ℂ) + (ω : ℂ)) * deriv u (z + (ω : ℂ))) =
        fun z ↦ u z * deriv u (z + (ω : ℂ)) := by
      ext z; simp [sub_add_cancel]
    have heq2 : (fun z ↦ u (z - (ω : ℂ)) * deriv u z) =
        fun z ↦ deriv u z * u (z - (ω : ℂ)) := by
      ext z; ring
    simpa [heq1, heq2] using h1
  have hibp : stripAvg (fun z ↦ deriv u z * u (z + (ω : ℂ))) +
      stripAvg (fun z ↦ u z * deriv u (z + (ω : ℂ))) = 0 := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ u (t : ℂ) * u ((t : ℂ) + (ω : ℂ)))
          (deriv u (x : ℂ) * u ((x : ℂ) + (ω : ℂ)) +
            u (x : ℂ) * deriv u ((x : ℂ) + (ω : ℂ))) x := fun x _ ↦
      (hasDerivAt_ofReal_strip hR hu x).mul (hasDerivAt_ofReal_strip_add hR hu ω x)
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ deriv u (t : ℂ) * u ((t : ℂ) + (ω : ℂ)))
        volume 0 1 := hp_alg.intervalIntegrable hR2 0 1
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ u (t : ℂ) * deriv u ((t : ℂ) + (ω : ℂ)))
        volume 0 1 := (hu2.mul (hdu.shiftPlus ω)).intervalIntegrable hR2 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.add hint2)
    have hper0 : u (1 : ℂ) = u (0 : ℂ) := by simpa using hu.periodic (0 : ℂ)
    have hperω : u ((1 : ℂ) + (ω : ℂ)) = u ((0 : ℂ) + (ω : ℂ)) := by
      simpa [add_comm, add_assoc] using hu.periodic (ω : ℂ)
    rw [stripAvg_def, stripAvg_def, ← intervalIntegral.integral_add hint1 hint2, hftc]
    simp only [Complex.ofReal_one, Complex.ofReal_zero]
    rw [hper0, hperω, sub_self]
  have hdiag : stripAvg (fun z ↦ 2 * (deriv u z * u z)) = 0 := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ (u (t : ℂ)) ^ 2) (2 * (deriv u (x : ℂ) * u (x : ℂ))) x := by
      intro x _
      have hp := (hasDerivAt_ofReal_strip hR hu x).fun_pow 2
      exact hp.congr_deriv (by ring)
    have hint : IntervalIntegrable (fun t : ℝ ↦ 2 * (deriv u (t : ℂ) * u (t : ℂ))) volume 0 1 :=
      (hz_alg.smul 2).intervalIntegrable hR2 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hper0 : u (1 : ℂ) = u (0 : ℂ) := by simpa using hu.periodic (0 : ℂ)
    rw [stripAvg_def, hftc]
    simp only [Complex.ofReal_one, Complex.ofReal_zero]
    rw [hper0, sub_self]
  have hdecomp : (fun z : ℂ ↦ deriv u z * secondDiff ω u z) =
      fun z : ℂ ↦ (deriv u z * u (z + (ω : ℂ)) - 2 * (deriv u z * u z)) +
        deriv u z * u (z - (ω : ℂ)) := by
    ext z; simp only [secondDiff_apply]; ring
  rw [hdecomp, stripAvg_add hR2 (hp_alg.sub (hz_alg.smul 2)) hm_alg,
    stripAvg_sub hR2 hp_alg (hz_alg.smul 2), hdiag, sub_zero, ← hshift_avg, hibp]

private lemma memStripAlg_comp_add {r_f R : ℝ} (hR : 0 < R) {f u : ℂ → ℂ}
    (hf : MemStripAlg r_f f) (hu : MemStripAlg R u) (hdom : R + stripNorm R u < r_f) :
    MemStripAlg R (fun z ↦ f (z + u z)) ∧
      stripNorm R (fun z ↦ f (z + u z)) ≤ stripNorm r_f f := by
  have hr_f : 0 < r_f := lt_of_le_of_lt (by linarith [stripNorm_nonneg R u]) hdom
  have hmem_strip : ∀ z ∈ stripC R, z + u z ∈ stripC r_f := fun z hz ↦ by
    rw [mem_stripC_iff] at hz ⊢
    have hu_le : |(u z).im| ≤ stripNorm R u :=
      (Complex.abs_im_le_norm (u z)).trans (norm_le_stripNorm hu hz)
    have htri : |(z + u z).im| ≤ |z.im| + |(u z).im| := by
      simpa using abs_add_le z.im (u z).im
    linarith
  have hper : Function.Periodic (fun z ↦ f (z + u z)) 1 := fun z ↦ by
    change f (z + 1 + u (z + 1)) = f (z + u z)
    have hu1 : u (z + 1) = u z := hu.periodic z
    have hadd : z + 1 + u (z + 1) = (z + u z) + 1 := by rw [hu1]; ring
    rw [hadd, hf.periodic]
  have hdiff : DifferentiableOn ℂ (fun z ↦ f (z + u z)) (stripC R) := fun z hz ↦
    ((hf.differentiableAt (hmem_strip z hz)).comp z
      (differentiableAt_id.add (hu.differentiableAt hz))).differentiableWithinAt
  have hbd : ∀ z ∈ stripC R, ‖f (z + u z)‖ ≤ stripNorm r_f f := fun z hz ↦
    norm_le_stripNorm hf (hmem_strip z hz)
  exact ⟨MemStripAlg.of_bound hper hdiff hbd,
    stripNorm_le_of_forall_le (stripNorm_nonneg r_f f) hbd⟩

/-- Exact compatibility identity
$\langle (1 + u')(\Delta_\omega u - f(\mathrm{Id} + u)) \rangle = 0$ for every trial function
$u \in \mathcal{A}_R$ with $R + |u|_R < r_f$ and zero-average $f \in \mathcal{A}_{r_f}$. -/
theorem newtonCompatibility_integral {r_f R ω : ℝ} (hR : 0 < R) {f u : ℂ → ℂ}
    (hf : MemStripAlg r_f f) (hf_avg : stripAvg f = 0) (hu : MemStripAlg R u)
    (hdom : R + stripNorm R u < r_f) :
    stripAvg (fun z ↦ (1 + deriv u z) * (secondDiff ω u z - f (z + u z))) = 0 := by
  have hr_f : 0 < r_f := lt_of_le_of_lt (by linarith [stripNorm_nonneg R u]) hdom
  have hR2 : 0 < R / 2 := half_pos hR
  have hdu : MemStripAlg (R / 2) (deriv u) := by
    simpa [sub_half] using hu.deriv hR2
  have hfh_alg : MemStripAlg (R / 2) (fun z ↦ f (z + u z)) :=
    (memStripAlg_comp_add hR hf hu hdom).1.mono (by linarith)
  have hsd_alg : MemStripAlg (R / 2) (secondDiff ω u) := (hu.secondDiff ω).mono (by linarith)
  have hdusd_alg : MemStripAlg (R / 2) (fun z ↦ deriv u z * secondDiff ω u z) :=
    hdu.mul hsd_alg
  have hprim_avg : stripAvg (fun z ↦ (1 + deriv u z) * f (z + u z)) = 0 := by
    have h1du_alg : MemStripAlg (R / 2) (fun z ↦ 1 + deriv u z) :=
      (MemStripAlg.one (R / 2)).add hdu
    have hint : IntervalIntegrable (fun t : ℝ ↦ (1 + deriv u (t : ℂ)) * f ((t : ℂ) + u t))
        volume 0 1 := (h1du_alg.mul hfh_alg).intervalIntegrable hR2 0 1
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ stripPrimitive f ((t : ℂ) + u t))
          ((1 + deriv u (x : ℂ)) * f ((x : ℂ) + u (x : ℂ))) x := by
      intro x _
      have hx_mem : (x : ℂ) + u (x : ℂ) ∈ stripC r_f := by
        rw [mem_stripC_iff]
        have hu_le : ‖u (x : ℂ)‖ ≤ stripNorm R u := norm_ofReal_le_stripNorm hR hu x
        have him : |((x : ℂ) + u (x : ℂ)).im| ≤ ‖u (x : ℂ)‖ := by
          simpa using Complex.abs_im_le_norm (u (x : ℂ))
        linarith
      have hV := hasDerivAt_stripPrimitive hr_f hf hf_avg hx_mem
      have hh : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + u (t : ℂ)) (1 + deriv u (x : ℂ)) x :=
        (hasDerivAt_id x).ofReal_comp.fun_add (hasDerivAt_ofReal_strip hR hu x)
      exact (hV.comp x hh).congr_deriv (mul_comm _ _)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hper : stripPrimitive f ((1 : ℂ) + u (1 : ℂ)) =
        stripPrimitive f ((0 : ℂ) + u (0 : ℂ)) := by
      have hu1 : u (1 : ℂ) = u (0 : ℂ) := by simpa using hu.periodic (0 : ℂ)
      rw [hu1, show (1 : ℂ) + u (0 : ℂ) = ((0 : ℂ) + u (0 : ℂ)) + 1 by ring]
      exact stripPrimitive_periodic f ((0 : ℂ) + u (0 : ℂ))
    rw [stripAvg_def, hftc]
    simp only [Complex.ofReal_one, Complex.ofReal_zero]
    rw [hper, sub_self]
  have h1du_fh_alg : MemStripAlg (R / 2) (fun z ↦ (1 + deriv u z) * f (z + u z)) :=
    ((MemStripAlg.one (R / 2)).add hdu).mul hfh_alg
  have hdecomp : (fun z : ℂ ↦ (1 + deriv u z) * (secondDiff ω u z - f (z + u z))) =
      fun z : ℂ ↦ (secondDiff ω u z + deriv u z * secondDiff ω u z) -
        (1 + deriv u z) * f (z + u z) := by
    ext z; ring
  rw [hdecomp, stripAvg_sub hR2 (hsd_alg.add hdusd_alg) h1du_fh_alg,
    stripAvg_add hR2 hsd_alg hdusd_alg, stripAvg_secondDiff_eq_zero hR ω hu,
    stripAvg_deriv_mul_secondDiff hR ω hu, hprim_avg, add_zero, sub_zero]

/-! ### 2. Operator factorization and one-step Newton correction -/

private lemma diffMinus_mul_shiftPlus_diffPlus (h' w : ℂ → ℂ) (ω : ℝ) (z : ℂ) :
    diffMinus ω (fun ζ ↦ h' ζ * shiftPlus ω h' ζ * diffPlus ω w ζ) z =
      h' z * (secondDiff ω (fun ζ ↦ h' ζ * w ζ) z - w z * secondDiff ω h' z) := by
  simp only [diffMinus_apply, shiftPlus_apply, diffPlus_apply, secondDiff_apply, sub_add_cancel]
  ring

/-- Exact operator factorization for the linearized difference operator
$L(h' w) = \frac{1}{h'} D_-(h' h'_+ D_+ w) + w\, \partial_\theta(\Delta_\omega u - f \circ h)$
on $\mathrm{stripC}(R)$, where $h' = 1 + u'$. -/
theorem newtonFactorization {r_f R ω : ℝ} (hR : 0 < R) {f u : ℂ → ℂ} (hf : MemStripAlg r_f f)
    (hu : MemStripAlg R u) (hdom : R + stripNorm R u < r_f) (w : ℂ → ℂ) {z : ℂ}
    (hz : z ∈ stripC R) (hh'_ne : 1 + deriv u z ≠ 0) :
    secondDiff ω (fun ζ ↦ (1 + deriv u ζ) * w ζ) z -
        deriv f (z + u z) * ((1 + deriv u z) * w z) =
      (1 + deriv u z)⁻¹ *
          diffMinus ω (fun ζ ↦
            (1 + deriv u ζ) * (1 + deriv u (ζ + (ω : ℂ))) * diffPlus ω w ζ) z +
        w z * deriv (fun ζ ↦ secondDiff ω u ζ - f (ζ + u ζ)) z := by
  have hmem_z : z + u z ∈ stripC r_f := by
    rw [mem_stripC_iff] at hz ⊢
    have hu_le : |(u z).im| ≤ stripNorm R u :=
      (Complex.abs_im_le_norm (u z)).trans (norm_le_stripNorm hu hz)
    have htri : |(z + u z).im| ≤ |z.im| + |(u z).im| := by
      simpa using abs_add_le z.im (u z).im
    linarith
  have hdsd : DifferentiableAt ℂ (secondDiff ω u) z :=
    (hu.secondDiff ω).differentiableAt hz
  have hfh : DifferentiableAt ℂ (fun ζ ↦ f (ζ + u ζ)) z :=
    (hf.differentiableAt hmem_z).comp z (differentiableAt_id.add (hu.differentiableAt hz))
  have hderiv_fh : deriv (fun ζ ↦ f (ζ + u ζ)) z = deriv f (z + u z) * (1 + deriv u z) := by
    have hcomp := (hf.differentiableAt hmem_z).hasDerivAt.comp z
      ((hasDerivAt_id z).add (hu.differentiableAt hz).hasDerivAt)
    have hcd : deriv (f ∘ fun ζ ↦ ζ + u ζ) z = deriv f (z + u z) * (1 + deriv u z) := by
      simpa [Function.comp_def] using hcomp.deriv
    simpa [Function.comp_def] using hcd
  have hderiv_sd : deriv (secondDiff ω u) z = secondDiff ω (fun ζ ↦ 1 + deriv u ζ) z := by
    rw [deriv_secondDiff hR ω hu.differentiableOn hz]
    simp only [secondDiff_apply]; ring
  have hderiv_E : deriv (fun ζ ↦ secondDiff ω u ζ - f (ζ + u ζ)) z =
      secondDiff ω (fun ζ ↦ 1 + deriv u ζ) z - deriv f (z + u z) * (1 + deriv u z) := by
    change deriv (secondDiff ω u - fun ζ ↦ f (ζ + u ζ)) z = _
    rw [deriv_sub hdsd hfh, hderiv_sd, hderiv_fh]
  have hfac := diffMinus_mul_shiftPlus_diffPlus (fun ζ ↦ 1 + deriv u ζ) w ω z
  have hfac' : diffMinus ω (fun ζ ↦
      (1 + deriv u ζ) * (1 + deriv u (ζ + (ω : ℂ))) * diffPlus ω w ζ) z =
      (1 + deriv u z) *
        (secondDiff ω (fun ζ ↦ (1 + deriv u ζ) * w ζ) z -
          w z * secondDiff ω (fun ζ ↦ 1 + deriv u ζ) z) := hfac
  rw [hfac', hderiv_E]
  field_simp [hh'_ne]
  ring

/-- Unified derivative-loss exponent constant
$B_1 = 4B + \log 700 + \frac{2}{\beta e}$ for the one-step analytic Newton estimates. -/
noncomputable def newtonB1 (p D A : ℝ) : ℝ :=
  4 * cohomologyConst p D A + Real.log 700 + 2 / (cohomologyExp p * Real.exp 1)

/-- Definitional formula for `newtonB1`. -/
theorem newtonB1_def (p D A : ℝ) :
    newtonB1 p D A =
      4 * cohomologyConst p D A + Real.log 700 + 2 / (cohomologyExp p * Real.exp 1) := by rfl

/-- Strict positivity $0 < B_1$ whenever $0 < p < 1$, $0 < D$, $0 < A$. -/
theorem newtonB1_pos {p D A : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hA : 0 < A) :
    0 < newtonB1 p D A := by
  have hB := cohomologyConst_pos (D := D) hp0 hp1 hA
  have hβ := cohomologyExp_pos hp0 hp1
  have hlog : 0 < Real.log 700 := Real.log_pos (by norm_num)
  have h3 : 0 < 2 / (cohomologyExp p * Real.exp 1) := by positivity
  rw [newtonB1_def]; linarith

private lemma log_inv_le_rpow_neg_div' {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    Real.log (1 / t) ≤ t ^ (-β) / (β * Real.exp 1) := by
  have h2 := Real.log_le_sub_one_of_pos (div_pos (Real.rpow_pos_of_pos ht (-β)) (Real.exp_pos 1))
  rw [Real.log_div (Real.rpow_pos_of_pos ht (-β)).ne' (Real.exp_pos 1).ne', Real.log_exp,
    Real.log_rpow ht] at h2
  have h3 : (-β) * Real.log t ≤ t ^ (-β) / Real.exp 1 := by linarith
  have h4 : Real.log (1 / t) = (-Real.log t) := by rw [one_div, Real.log_inv]
  rw [h4, show -Real.log t = ((-β) * Real.log t) / β by field_simp [hβ.ne']]
  calc
    ((-β) * Real.log t) / β ≤ (t ^ (-β) / Real.exp 1) / β :=
      div_le_div_of_nonneg_right h3 hβ.le
    _ = t ^ (-β) / (β * Real.exp 1) := by ring

private lemma taylor_second_remainder {r R t : ℝ} (hr0 : 0 < r) (hR2r : R ≤ 2 * r) (ht0 : 0 < t)
    {f u v : ℂ → ℂ} (hf : MemStripAlg (4 * r) f) (hu : MemStripAlg R u)
    (hu_norm : stripNorm R u ≤ r / 2) (hv_norm : stripNorm (R - 2 * t) v ≤ r / 2)
    (hv : MemStripAlg (R - 2 * t) v) {ζ : ℂ} (hζ : ζ ∈ stripC (R - 2 * t)) :
    f (ζ + u ζ + v ζ) - f (ζ + u ζ) - deriv f (ζ + u ζ) * v ζ =
      (v ζ) ^ 2 * ∫ s in (0 : ℝ)..1,
        ((1 - s : ℝ) : ℂ) * iteratedDeriv 2 f (ζ + u ζ + (s : ℂ) * v ζ) := by
  have hζ_R : ζ ∈ stripC R := stripC_mono (by linarith) hζ
  have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ζ + u ζ + (s : ℂ) * v ζ ∈ stripC (3 * r) := by
    intro s hs
    rw [mem_stripC_iff] at hζ ⊢
    have hu_le : ‖u ζ‖ ≤ r / 2 := (norm_le_stripNorm hu hζ_R).trans hu_norm
    have hv_le : ‖v ζ‖ ≤ r / 2 := (norm_le_stripNorm hv hζ).trans hv_norm
    have him_u : |(u ζ).im| ≤ r / 2 := (Complex.abs_im_le_norm (u ζ)).trans hu_le
    have him_v : |((s : ℂ) * v ζ).im| ≤ r / 2 := by
      have h1 : |((s : ℂ) * v ζ).im| ≤ ‖(s : ℂ) * v ζ‖ := Complex.abs_im_le_norm _
      have h2 : ‖(s : ℂ) * v ζ‖ = |s| * ‖v ζ‖ := by simp [Complex.norm_real]
      have hs1 : |s| ≤ 1 := by rw [abs_of_nonneg hs.1]; exact hs.2
      nlinarith [norm_nonneg (v ζ)]
    have htri1 : |(ζ + u ζ + (s : ℂ) * v ζ).im| ≤ |ζ.im + (u ζ).im| + |((s : ℂ) * v ζ).im| := by
      simpa [Complex.add_im] using abs_add_le (ζ.im + (u ζ).im) ((s : ℂ) * v ζ).im
    have htri2 : |ζ.im + (u ζ).im| ≤ |ζ.im| + |(u ζ).im| := abs_add_le _ _
    linarith
  let W : ℝ → ℂ := fun s ↦ ζ + u ζ + (s : ℂ) * v ζ
  have hW_deriv : ∀ s : ℝ, HasDerivAt W (v ζ) s := fun s ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * v ζ) (v ζ) s := by
      simpa using (hasDerivAt_id s).ofReal_comp.mul_const (v ζ)
    simpa [W] using h1.const_add (ζ + u ζ)
  have hF_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ f (W x) + ((1 - x : ℝ) : ℂ) * deriv f (W x) * v ζ)
        (((1 - s : ℝ) : ℂ) * iteratedDeriv 2 f (W s) * (v ζ) ^ 2) s := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hWs : W s ∈ stripC (4 * r) := stripC_mono (by linarith) (hseg s hs)
    have hf_at : HasDerivAt f (deriv f (W s)) (W s) := (hf.differentiableAt hWs).hasDerivAt
    have hdf_at : HasDerivAt (deriv f) (iteratedDeriv 2 f (W s)) (W s) := by
      have hd1 : DifferentiableAt ℂ (deriv f) (W s) :=
        (hf.differentiableOn.deriv (isOpen_stripC (4 * r))).differentiableAt
          ((isOpen_stripC (4 * r)).mem_nhds hWs)
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using hd1.hasDerivAt
    have h1x : HasDerivAt (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ)) (-1 : ℂ) s := by
      have hreal : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
      simpa using hreal.ofReal_comp
    have hprod := (h1x.mul (hdf_at.comp s (hW_deriv s))).mul_const (v ζ)
    have hsum := (hf_at.comp s (hW_deriv s)).add hprod
    dsimp [Function.comp_def] at hsum
    exact hsum.congr_deriv (by ring)
  have hf2_alg : MemStripAlg (7 * r / 2) (iteratedDeriv 2 f) := by
    simpa [show 4 * r - r / 2 = 7 * r / 2 by ring] using hf.iteratedDeriv (half_pos hr0) 2
  have hW_cont : Continuous W :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ ((1 - s : ℝ) : ℂ) * iteratedDeriv 2 f (W s) * (v ζ) ^ 2) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
    have h1 : ContinuousOn (fun s : ℝ ↦ ((1 - s : ℝ) : ℂ)) (Set.Icc 0 1) :=
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn
    have h2 : ContinuousOn (fun s : ℝ ↦ iteratedDeriv 2 f (W s)) (Set.Icc 0 1) :=
      hf2_alg.continuousOn.comp hW_cont.continuousOn fun s hs ↦
        stripC_mono (by linarith) (hseg s hs)
    exact (h1.mul h2).mul continuousOn_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint
  have hval1 : f (W 1) + ((1 - (1 : ℝ) : ℝ) : ℂ) * deriv f (W 1) * v ζ = f (ζ + u ζ + v ζ) := by
    simp [W]
  have hval0 : f (W 0) + ((1 - (0 : ℝ) : ℝ) : ℂ) * deriv f (W 0) * v ζ =
      f (ζ + u ζ) + deriv f (ζ + u ζ) * v ζ := by
    simp [W]
  rw [hval1, hval0] at hftc
  have hmul : (∫ s in (0 : ℝ)..1,
      ((1 - s : ℝ) : ℂ) * iteratedDeriv 2 f (W s) * (v ζ) ^ 2) =
      (v ζ) ^ 2 * ∫ s in (0 : ℝ)..1, ((1 - s : ℝ) : ℂ) * iteratedDeriv 2 f (W s) := by
    rw [mul_comm ((v ζ) ^ 2), ← intervalIntegral.integral_mul_const]
  rw [← hmul, hftc]
  ring

private lemma isRealOnCircleC_comp_add {f u : ℂ → ℂ} (hf : IsRealOnCircleC f)
    (hu : IsRealOnCircleC u) : IsRealOnCircleC (fun z ↦ f (z + u z)) := by
  intro x
  have h1 : (x : ℂ) + u (x : ℂ) = ((x + (u (x : ℂ)).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_add, hu.ofReal_re]
  change (f ((x : ℂ) + u (x : ℂ))).im = 0
  rw [h1]
  exact hf (x + (u (x : ℂ)).re)

private lemma hprime_bounds {R : ℝ} (hR : 0 < R) {u : ℂ → ℂ} (hu : MemStripAlg R u)
    (hu_real : IsRealOnCircleC u) (hdu : MemStripAlg R (deriv u))
    (hdu_norm : stripNorm R (deriv u) ≤ 1 / 4) :
    (∀ z ∈ stripC R, 3 / 4 ≤ ‖1 + deriv u z‖ ∧ ‖1 + deriv u z‖ ≤ 5 / 4) ∧
      stripNorm R (fun z ↦ 1 + deriv u z) ≤ 5 / 4 ∧
      (∀ x : ℝ, 3 / 4 ≤ (1 + deriv u x).re ∧ (1 + deriv u x).re ≤ 5 / 4) := by
  have hz_bd : ∀ z ∈ stripC R, 3 / 4 ≤ ‖1 + deriv u z‖ ∧ ‖1 + deriv u z‖ ≤ 5 / 4 := by
    intro z hz
    have hduz : ‖deriv u z‖ ≤ 1 / 4 := (norm_le_stripNorm hdu hz).trans hdu_norm
    have hup : ‖1 + deriv u z‖ ≤ 5 / 4 :=
      (norm_add_le (1 : ℂ) (deriv u z)).trans (by norm_num; linarith)
    have hlow : 3 / 4 ≤ ‖1 + deriv u z‖ := by
      have h1 : (1 : ℝ) ≤ ‖1 + deriv u z‖ + ‖deriv u z‖ := by
        simpa [add_sub_cancel_right] using norm_sub_le (1 + deriv u z) (deriv u z)
      linarith
    exact ⟨hlow, hup⟩
  have hsn : stripNorm R (fun z ↦ 1 + deriv u z) ≤ 5 / 4 :=
    stripNorm_le_of_forall_le (by norm_num) fun z hz ↦ (hz_bd z hz).2
  have hdu_real : IsRealOnCircleC (deriv u) :=
    IsRealOnCircleC.deriv hR hu.differentiableOn hu_real
  have hre : ∀ x : ℝ, 3 / 4 ≤ (1 + deriv u x).re ∧ (1 + deriv u x).re ≤ 5 / 4 := by
    intro x
    have hx_mem : (x : ℂ) ∈ stripC R := ofReal_mem_stripC hR x
    have hdux : ‖deriv u (x : ℂ)‖ ≤ 1 / 4 := (norm_le_stripNorm hdu hx_mem).trans hdu_norm
    have habs : |(deriv u (x : ℂ)).re| ≤ 1 / 4 := by
      have hre_eq : ((deriv u (x : ℂ)).re : ℂ) = deriv u (x : ℂ) := hdu_real.ofReal_re x
      have hnorm : ‖((deriv u (x : ℂ)).re : ℂ)‖ = |(deriv u (x : ℂ)).re| := by
        rw [Complex.norm_real, Real.norm_eq_abs]
      rw [hre_eq] at hnorm
      rwa [← hnorm]
    rw [abs_le] at habs
    simp only [Complex.add_re, Complex.one_re]
    constructor <;> linarith
  exact ⟨hz_bd, hsn, hre⟩

private lemma exp_b1_bounds {p D A t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hA : 0 < A)
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    50 * t⁻¹ * Real.exp (2 * cohomologyConst p D A * t ^ (-cohomologyExp p)) ≤
        Real.exp (newtonB1 p D A * t ^ (-cohomologyExp p)) ∧
      700 * t ^ (-2 : ℤ) * Real.exp (4 * cohomologyConst p D A * t ^ (-cohomologyExp p)) ≤
        Real.exp (newtonB1 p D A * t ^ (-cohomologyExp p)) := by
  set B := cohomologyConst p D A
  set β := cohomologyExp p
  have hB : 0 < B := cohomologyConst_pos (D := D) hp0 hp1 hA
  have hβ : 0 < β := cohomologyExp_pos hp0 hp1
  have h1t : 1 ≤ t ^ (-β) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (neg_nonpos.mpr hβ.le)
  have ht_inv_ge : 1 ≤ t⁻¹ := one_le_inv₀ ht0 |>.mpr ht1
  have ht_inv_le_sq : t⁻¹ ≤ t ^ (-2 : ℤ) := by
    rw [zpow_neg, zpow_two, mul_inv]
    simpa using mul_le_mul_of_nonneg_left ht_inv_ge (inv_nonneg.mpr ht0.le)
  have hlog_inv : Real.log (t⁻¹) ≤ t ^ (-β) / (β * Real.exp 1) := by
    simpa [one_div] using log_inv_le_rpow_neg_div' hβ ht0
  have hlog_sq : Real.log (700 * t ^ (-2 : ℤ)) ≤
      (Real.log 700 + 2 / (β * Real.exp 1)) * t ^ (-β) := by
    have h700 : (0 : ℝ) < 700 := by norm_num
    have hsq_pos : 0 < t ^ (-2 : ℤ) := zpow_pos ht0 (-2)
    have hsq_eq : t ^ (-2 : ℤ) = (t⁻¹) ^ 2 := by rw [zpow_neg, zpow_two, mul_inv, sq]
    rw [Real.log_mul h700.ne' hsq_pos.ne', hsq_eq, Real.log_pow]
    have hlog700 : Real.log 700 ≤ Real.log 700 * t ^ (-β) :=
      le_mul_of_one_le_right (Real.log_nonneg (by norm_num)) h1t
    have h2log : (2 : ℝ) * Real.log (t⁻¹) ≤ (2 / (β * Real.exp 1)) * t ^ (-β) := by
      calc (2 : ℝ) * Real.log (t⁻¹) ≤ 2 * (t ^ (-β) / (β * Real.exp 1)) := by gcongr
        _ = (2 / (β * Real.exp 1)) * t ^ (-β) := by ring
    push_cast
    linarith
  have h700_exp : 700 * t ^ (-2 : ℤ) * Real.exp (4 * B * t ^ (-β)) ≤
      Real.exp (newtonB1 p D A * t ^ (-β)) := by
    have hpos : 0 < 700 * t ^ (-2 : ℤ) := mul_pos (by norm_num) (zpow_pos ht0 (-2))
    rw [← Real.exp_log hpos, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [newtonB1_def]
    have hsum : Real.log (700 * t ^ (-2 : ℤ)) + 4 * B * t ^ (-β) ≤
        (4 * B + Real.log 700 + 2 / (β * Real.exp 1)) * t ^ (-β) := by
      linarith
    simpa [B, β] using hsum
  have hexp24 : Real.exp (2 * B * t ^ (-β)) ≤ Real.exp (4 * B * t ^ (-β)) := by
    refine Real.exp_le_exp.mpr ?_
    have hrp : 0 ≤ t ^ (-β) := (Real.rpow_pos_of_pos ht0 (-β)).le
    nlinarith
  have h50_exp : 50 * t⁻¹ * Real.exp (2 * B * t ^ (-β)) ≤ Real.exp (newtonB1 p D A * t ^ (-β)) := by
    calc 50 * t⁻¹ * Real.exp (2 * B * t ^ (-β))
        ≤ 700 * t ^ (-2 : ℤ) * Real.exp (4 * B * t ^ (-β)) := by
          gcongr
          linarith
      _ ≤ Real.exp (newtonB1 p D A * t ^ (-β)) := h700_exp
  exact ⟨h50_exp, h700_exp⟩

private lemma newtonOneStep_quad_bound {p D A ω r R t : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hA : 0 < A) (hr0 : 0 < r) (hR2r : R ≤ 2 * r) (ht0 : 0 < t) (htr : t ≤ r)
    (ht1 : t ≤ 1) (htR : r ≤ R - 4 * t) {f u E w v : ℂ → ℂ} (hf : MemStripAlg (4 * r) f)
    (hf_norm : stripNorm (4 * r) f ≤ 1) (hu : MemStripAlg R u) (hu_norm : stripNorm R u ≤ r / 2)
    (hE_alg : MemStripAlg R E) (hw_alg : MemStripAlg (R - 2 * t) w)
    (hv_alg : MemStripAlg (R - 2 * t) v)
    (hw_norm : stripNorm (R - 2 * t) w ≤
      (170 / 9) * Real.exp (2 * cohomologyConst p D A * t ^ (-cohomologyExp p)) * stripNorm R E)
    (hv_norm : stripNorm (R - 2 * t) v ≤
      (425 / 18) * Real.exp (2 * cohomologyConst p D A * t ^ (-cohomologyExp p)) * stripNorm R E)
    (hv_small : stripNorm (R - 2 * t) v ≤ r / 2)
    (hquad_id : ∀ ζ ∈ stripC (R - 4 * t),
      secondDiff ω (fun ξ ↦ u ξ + v ξ) ζ - f (ζ + u ζ + v ζ) =
        w ζ * deriv E ζ - (v ζ) ^ 2 * ∫ s in (0 : ℝ)..1,
          ((1 - s : ℝ) : ℂ) * iteratedDeriv 2 f (ζ + u ζ + (s : ℂ) * v ζ)) :
    stripNorm (R - 4 * t)
        (fun ζ ↦ secondDiff ω (fun ξ ↦ u ξ + v ξ) ζ - f (ζ + u ζ + v ζ)) ≤
      Real.exp (newtonB1 p D A * t ^ (-cohomologyExp p)) * (stripNorm R E) ^ 2 := by
  set B := cohomologyConst p D A
  set β := cohomologyExp p
  have hB : 0 < B := cohomologyConst_pos (D := D) hp0 hp1 hA
  have hdE_alg : MemStripAlg (R - t) (deriv E) := hE_alg.deriv ht0
  have hdE_norm : stripNorm (R - t) (deriv E) ≤ t⁻¹ * stripNorm R E :=
    stripNorm_deriv_le ht0 hE_alg
  have hf2_alg : MemStripAlg (3 * r) (iteratedDeriv 2 f) := by
    simpa [show 4 * r - r = 3 * r by ring] using hf.iteratedDeriv hr0 2
  have hf2_norm : stripNorm (3 * r) (iteratedDeriv 2 f) ≤
      2 * r ^ (-2 : ℤ) * stripNorm (4 * r) f := by
    simpa [show 4 * r - r = 3 * r by ring] using stripNorm_iteratedDeriv_two_le hr0 hf
  have hb1_quad := (exp_b1_bounds (D := D) hp0 hp1 hA ht0 ht1).2
  have hpt : ∀ ζ ∈ stripC (R - 4 * t),
      ‖secondDiff ω (fun ξ ↦ u ξ + v ξ) ζ - f (ζ + u ζ + v ζ)‖ ≤
        700 * t ^ (-2 : ℤ) * Real.exp (4 * B * t ^ (-β)) * (stripNorm R E) ^ 2 := by
    intro ζ hζ
    rw [hquad_id ζ hζ]
    have hζ_2t : ζ ∈ stripC (R - 2 * t) := stripC_mono (by linarith) hζ
    have hζ_t : ζ ∈ stripC (R - t) := stripC_mono (by linarith) hζ
    have hζ_R : ζ ∈ stripC R := stripC_mono (by linarith) hζ
    have hw_ζ : ‖w ζ‖ ≤ 20 * Real.exp (2 * B * t ^ (-β)) * stripNorm R E :=
      (norm_le_stripNorm hw_alg hζ_2t).trans (hw_norm.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_nonneg _)) (stripNorm_nonneg R E)))
    have hdE_ζ : ‖deriv E ζ‖ ≤ t⁻¹ * stripNorm R E :=
      (norm_le_stripNorm hdE_alg hζ_t).trans hdE_norm
    have hterm1 : ‖w ζ * deriv E ζ‖ ≤
        20 * t⁻¹ * Real.exp (2 * B * t ^ (-β)) * (stripNorm R E) ^ 2 := by
      rw [norm_mul]
      calc ‖w ζ‖ * ‖deriv E ζ‖
          ≤ (20 * Real.exp (2 * B * t ^ (-β)) * stripNorm R E) * (t⁻¹ * stripNorm R E) :=
            mul_le_mul hw_ζ hdE_ζ (norm_nonneg _)
              (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_nonneg _)) (stripNorm_nonneg R E))
        _ = 20 * t⁻¹ * Real.exp (2 * B * t ^ (-β)) * (stripNorm R E) ^ 2 := by ring
    have hv_ζ : ‖v ζ‖ ≤ 25 * Real.exp (2 * B * t ^ (-β)) * stripNorm R E :=
      (norm_le_stripNorm hv_alg hζ_2t).trans (hv_norm.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_nonneg _)) (stripNorm_nonneg R E)))
    have hv2_ζ : ‖(v ζ) ^ 2‖ ≤ 625 * Real.exp (4 * B * t ^ (-β)) * (stripNorm R E) ^ 2 := by
      rw [norm_pow]
      have hexp4 : (Real.exp (2 * B * t ^ (-β))) ^ 2 = Real.exp (4 * B * t ^ (-β)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      calc ‖v ζ‖ ^ 2 ≤ (25 * Real.exp (2 * B * t ^ (-β)) * stripNorm R E) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hv_ζ 2
        _ = 625 * (Real.exp (2 * B * t ^ (-β))) ^ 2 * (stripNorm R E) ^ 2 := by ring
        _ = 625 * Real.exp (4 * B * t ^ (-β)) * (stripNorm R E) ^ 2 := by rw [hexp4]
    have hint_bd : ‖∫ s in (0 : ℝ)..1,
        ((1 - s : ℝ) : ℂ) * iteratedDeriv 2 f (ζ + u ζ + (s : ℂ) * v ζ)‖ ≤
        r ^ (-2 : ℤ) * stripNorm (4 * r) f := by
      have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ζ + u ζ + (s : ℂ) * v ζ ∈ stripC (3 * r) := by
        intro s hs
        rw [mem_stripC_iff] at hζ_2t ⊢
        have hu_le : ‖u ζ‖ ≤ r / 2 := (norm_le_stripNorm hu hζ_R).trans hu_norm
        have hv_le : ‖v ζ‖ ≤ r / 2 := (norm_le_stripNorm hv_alg hζ_2t).trans hv_small
        have him_u : |(u ζ).im| ≤ r / 2 := (Complex.abs_im_le_norm (u ζ)).trans hu_le
        have him_v : |((s : ℂ) * v ζ).im| ≤ r / 2 := by
          have h1 : |((s : ℂ) * v ζ).im| ≤ ‖(s : ℂ) * v ζ‖ := Complex.abs_im_le_norm _
          have h2 : ‖(s : ℂ) * v ζ‖ = |s| * ‖v ζ‖ := by simp [Complex.norm_real]
          have hs1 : |s| ≤ 1 := by rw [abs_of_nonneg hs.1]; exact hs.2
          nlinarith [norm_nonneg (v ζ)]
        have htri1 : |(ζ + u ζ + (s : ℂ) * v ζ).im| ≤
            |ζ.im + (u ζ).im| + |((s : ℂ) * v ζ).im| := by
          simpa [Complex.add_im] using abs_add_le (ζ.im + (u ζ).im) ((s : ℂ) * v ζ).im
        have htri2 : |ζ.im + (u ζ).im| ≤ |ζ.im| + |(u ζ).im| := abs_add_le _ _
        linarith
      have hnorm_in : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
          ‖((1 - s : ℝ) : ℂ) * iteratedDeriv 2 f (ζ + u ζ + (s : ℂ) * v ζ)‖ ≤
            (1 - s) * (2 * r ^ (-2 : ℤ) * stripNorm (4 * r) f) := fun s hs ↦ by
        have hs_cc : s ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hs
        have h1s : ‖((1 - s : ℝ) : ℂ)‖ = 1 - s := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs_cc.2])]
        have hf2_s : ‖iteratedDeriv 2 f (ζ + u ζ + (s : ℂ) * v ζ)‖ ≤
            2 * r ^ (-2 : ℤ) * stripNorm (4 * r) f :=
          (norm_le_stripNorm hf2_alg (hseg s hs_cc)).trans hf2_norm
        rw [norm_mul, h1s]
        exact mul_le_mul_of_nonneg_left hf2_s (by linarith [hs_cc.2])
      have hle := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (Filter.Eventually.of_forall hnorm_in)
        (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable
          (μ := volume) 0 1)
      have hint_val : (∫ s in (0 : ℝ)..1, (1 - s) * (2 * r ^ (-2 : ℤ) * stripNorm (4 * r) f)) =
          r ^ (-2 : ℤ) * stripNorm (4 * r) f := by
        rw [intervalIntegral.integral_mul_const]
        have hhalf : (∫ s in (0 : ℝ)..1, 1 - s) = 1 / 2 := by
          have hsub := intervalIntegral.integral_sub (intervalIntegrable_const (c := (1 : ℝ)))
            (continuous_id.intervalIntegrable (μ := volume) 0 1) (a := (0 : ℝ)) (b := 1)
          simpa using hsub.trans (by norm_num)
        rw [hhalf]; ring
      exact hle.trans_eq hint_val
    have hterm2 : ‖(v ζ) ^ 2 * ∫ s in (0 : ℝ)..1,
          ((1 - s : ℝ) : ℂ) * iteratedDeriv 2 f (ζ + u ζ + (s : ℂ) * v ζ)‖ ≤
        625 * r ^ (-2 : ℤ) * stripNorm (4 * r) f * Real.exp (4 * B * t ^ (-β)) *
          (stripNorm R E) ^ 2 := by
      rw [norm_mul]
      calc ‖(v ζ) ^ 2‖ * ‖∫ s in (0 : ℝ)..1,
              ((1 - s : ℝ) : ℂ) * iteratedDeriv 2 f (ζ + u ζ + (s : ℂ) * v ζ)‖
          ≤ (625 * Real.exp (4 * B * t ^ (-β)) * (stripNorm R E) ^ 2) *
              (r ^ (-2 : ℤ) * stripNorm (4 * r) f) :=
            mul_le_mul hv2_ζ hint_bd (norm_nonneg _)
              (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_nonneg _)) (sq_nonneg _))
        _ = 625 * r ^ (-2 : ℤ) * stripNorm (4 * r) f * Real.exp (4 * B * t ^ (-β)) *
              (stripNorm R E) ^ 2 := by ring
    have ht_inv_sq : t⁻¹ ≤ t ^ (-2 : ℤ) := by
      have ht1_le : (1 : ℝ) ≤ t⁻¹ := one_le_inv₀ ht0 |>.mpr ht1
      rw [zpow_neg, zpow_two, mul_inv]
      simpa using mul_le_mul_of_nonneg_left ht1_le (inv_nonneg.mpr ht0.le)
    have hr_inv_sq : r ^ (-2 : ℤ) ≤ t ^ (-2 : ℤ) := by
      rw [zpow_neg, zpow_neg, zpow_two, zpow_two, ← sq, ← sq]
      exact inv_anti₀ (sq_pos_of_pos ht0) (sq_le_sq' (by linarith) htr)
    have hexp24 : Real.exp (2 * B * t ^ (-β)) ≤ Real.exp (4 * B * t ^ (-β)) := by
      refine Real.exp_le_exp.mpr ?_
      have hrp : 0 ≤ t ^ (-β) := (Real.rpow_pos_of_pos ht0 (-β)).le
      nlinarith
    have h1_le : 20 * t⁻¹ * Real.exp (2 * B * t ^ (-β)) * (stripNorm R E) ^ 2 ≤
        20 * t ^ (-2 : ℤ) * Real.exp (4 * B * t ^ (-β)) * (stripNorm R E) ^ 2 := by
      gcongr
    have h2_le : 625 * r ^ (-2 : ℤ) * stripNorm (4 * r) f * Real.exp (4 * B * t ^ (-β)) *
          (stripNorm R E) ^ 2 ≤
        625 * t ^ (-2 : ℤ) * Real.exp (4 * B * t ^ (-β)) * (stripNorm R E) ^ 2 := by
      have hA' : 625 * r ^ (-2 : ℤ) * stripNorm (4 * r) f ≤ 625 * t ^ (-2 : ℤ) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hr_inv_sq (by norm_num)) hf_norm
          (stripNorm_nonneg _ _) (by positivity)
      have hB' : 0 ≤ Real.exp (4 * B * t ^ (-β)) * (stripNorm R E) ^ 2 := by positivity
      nlinarith
    calc ‖w ζ * deriv E ζ - (v ζ) ^ 2 * ∫ s in (0 : ℝ)..1,
            ((1 - s : ℝ) : ℂ) * iteratedDeriv 2 f (ζ + u ζ + (s : ℂ) * v ζ)‖
        ≤ ‖w ζ * deriv E ζ‖ + ‖(v ζ) ^ 2 * ∫ s in (0 : ℝ)..1,
            ((1 - s : ℝ) : ℂ) * iteratedDeriv 2 f (ζ + u ζ + (s : ℂ) * v ζ)‖ :=
          norm_sub_le _ _
      _ ≤ 20 * t ^ (-2 : ℤ) * Real.exp (4 * B * t ^ (-β)) * (stripNorm R E) ^ 2 +
            625 * t ^ (-2 : ℤ) * Real.exp (4 * B * t ^ (-β)) * (stripNorm R E) ^ 2 :=
          add_le_add (hterm1.trans h1_le) (hterm2.trans h2_le)
      _ = 645 * t ^ (-2 : ℤ) * Real.exp (4 * B * t ^ (-β)) * (stripNorm R E) ^ 2 := by ring
      _ ≤ 700 * t ^ (-2 : ℤ) * Real.exp (4 * B * t ^ (-β)) * (stripNorm R E) ^ 2 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by norm_num) (zpow_nonneg ht0.le _))
            (Real.exp_nonneg _)) (sq_nonneg _)
  refine stripNorm_le_of_forall_le (by positivity) fun ζ hζ ↦ ?_
  exact (hpt ζ hζ).trans (mul_le_mul_of_nonneg_right hb1_quad (sq_nonneg _))

/-- Construction and quantitative estimates for the one-step analytic Newton correction
$v = h' w$. -/
theorem newtonOneStepCorrection {p D A ω r R t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hD : 0 < D)
    (hA : 0 < A) (hω : StretchedDivisorBound ω p D A) (hr0 : 0 < r) (hrR : r < R)
    (hR2r : R ≤ 2 * r) (ht0 : 0 < t) (htr : t ≤ r) (ht1 : t ≤ 1) (htR : r ≤ R - 4 * t)
    {f u : ℂ → ℂ} (hf : MemStripAlg (4 * r) f) (hf_real : IsRealOnCircleC f)
    (hf_avg : stripAvg f = 0) (hf_norm : stripNorm (4 * r) f ≤ 1) (hu : MemStripAlg R u)
    (hu_real : IsRealOnCircleC u) (_hu_avg : stripAvg u = 0) (hu_norm : stripNorm R u ≤ r / 2)
    (hdu : MemStripAlg R (deriv u)) (hdu_norm : stripNorm R (deriv u) ≤ 1 / 4) :
    let E := fun ζ ↦ secondDiff ω u ζ - f (ζ + u ζ)
    ∃ v w : ℂ → ℂ,
      MemStripAlg (R - 2 * t) w ∧ MemStripAlg (R - 2 * t) v ∧
      MemStripAlg (R - 3 * t) (deriv v) ∧ stripAvg v = 0 ∧
      IsRealOnCircleC w ∧ IsRealOnCircleC v ∧
      (∀ ζ ∈ stripC (R - 2 * t), v ζ = (1 + deriv u ζ) * w ζ) ∧
      (∀ ζ ∈ stripC (R - 2 * t),
        secondDiff ω v ζ - deriv f (ζ + u ζ) * v ζ = -E ζ + w ζ * deriv E ζ) ∧
      stripNorm (R - 2 * t) w ≤
        (170 / 9) * Real.exp (2 * cohomologyConst p D A * t ^ (-cohomologyExp p)) *
          stripNorm R E ∧
      stripNorm (R - 2 * t) v ≤
        (425 / 18) * Real.exp (2 * cohomologyConst p D A * t ^ (-cohomologyExp p)) *
          stripNorm R E ∧
      stripNorm (R - 3 * t) (deriv v) ≤
        25 * t⁻¹ * Real.exp (2 * cohomologyConst p D A * t ^ (-cohomologyExp p)) *
          stripNorm R E ∧
      stripNorm (R - 2 * t) v + stripNorm (R - 3 * t) (deriv v) ≤
        Real.exp (newtonB1 p D A * t ^ (-cohomologyExp p)) * stripNorm R E ∧
      (stripNorm (R - 2 * t) v ≤ r / 2 →
        MemStripAlg (R - 4 * t) (fun ζ ↦ secondDiff ω (fun ξ ↦ u ξ + v ξ) ζ - f (ζ + u ζ + v ζ)) ∧
        (∀ ζ ∈ stripC (R - 4 * t),
          secondDiff ω (fun ξ ↦ u ξ + v ξ) ζ - f (ζ + u ζ + v ζ) =
            w ζ * deriv E ζ - (v ζ) ^ 2 * ∫ s in (0 : ℝ)..1,
              ((1 - s : ℝ) : ℂ) * iteratedDeriv 2 f (ζ + u ζ + (s : ℂ) * v ζ)) ∧
        stripNorm (R - 4 * t) (fun ζ ↦ secondDiff ω (fun ξ ↦ u ξ + v ξ) ζ - f (ζ + u ζ + v ζ)) ≤
          Real.exp (newtonB1 p D A * t ^ (-cohomologyExp p)) * (stripNorm R E) ^ 2) := by
  dsimp only
  have hR : 0 < R := hr0.trans hrR
  have hRt : 0 < R - t := by linarith
  have hR2t : 0 < R - 2 * t := by linarith
  have hR3t : 0 < R - 3 * t := by linarith
  have hR4t : 0 < R - 4 * t := by linarith
  have htR_lt : t < R := by linarith
  have htRt_lt : t < R - t := by linarith
  have hdom : R + stripNorm R u < 4 * r := by linarith
  set B := cohomologyConst p D A
  set β := cohomologyExp p
  let E : ℂ → ℂ := fun ζ ↦ secondDiff ω u ζ - f (ζ + u ζ)
  let h' : ℂ → ℂ := fun ζ ↦ 1 + deriv u ζ
  have hfh_alg_bd := memStripAlg_comp_add hR hf hu hdom
  have hE_alg : MemStripAlg R E := (hu.secondDiff ω).sub hfh_alg_bd.1
  have hE_real : IsRealOnCircleC E :=
    (hu_real.secondDiff ω).sub (isRealOnCircleC_comp_add hf_real hu_real)
  have hh'_alg : MemStripAlg R h' := (MemStripAlg.one R).add hdu
  have hh'_real : IsRealOnCircleC h' :=
    (IsRealOnCircleC.const_ofReal 1).add (IsRealOnCircleC.deriv hR hu.differentiableOn hu_real)
  obtain ⟨hh'_bd, hh'_norm, hh'_re⟩ := hprime_bounds hR hu hu_real hdu hdu_norm
  let g₁ : ℂ → ℂ := fun ζ ↦ -(h' ζ * E ζ)
  have hg₁_alg : MemStripAlg R g₁ := (hh'_alg.mul hE_alg).neg
  have hg₁_real : IsRealOnCircleC g₁ := (hh'_real.mul hE_real).neg
  have hg₁_avg : stripAvg g₁ = 0 := by
    have hcomp := newtonCompatibility_integral (ω := ω) hR hf hf_avg hu hdom
    change stripAvg (fun ζ ↦ -(h' ζ * E ζ)) = 0
    rw [stripAvg_neg, hcomp, neg_zero]
  have hg₁_norm : stripNorm R g₁ ≤ (5 / 4) * stripNorm R E := by
    have hneg : stripNorm R g₁ = stripNorm R (fun ζ ↦ h' ζ * E ζ) := stripNorm_neg R _
    rw [hneg]
    exact (stripNorm_mul_le hh'_alg hE_alg).trans
      (mul_le_mul_of_nonneg_right hh'_norm (stripNorm_nonneg R E))
  obtain ⟨hz_alg, hz_avg, hz_eq, hz_norm_raw, hz_real_imp, _⟩ :=
    exists_diffMinus_sol hp0 hp1 hD hA hω ht0 ht1 htR_lt hg₁_alg hg₁_avg
  set z : ℂ → ℂ := cohomMinusSol ω g₁
  have hz_real : IsRealOnCircleC z := hz_real_imp hg₁_real
  have hz_norm : stripNorm (R - t) z ≤ (5 / 4) * Real.exp (B * t ^ (-β)) * stripNorm R E := by
    calc stripNorm (R - t) z ≤ Real.exp (B * t ^ (-β)) * stripNorm R g₁ := hz_norm_raw
      _ ≤ Real.exp (B * t ^ (-β)) * ((5 / 4) * stripNorm R E) :=
          mul_le_mul_of_nonneg_left hg₁_norm (Real.exp_nonneg _)
      _ = (5 / 4) * Real.exp (B * t ^ (-β)) * stripNorm R E := by ring
  let invProd : ℂ → ℂ := fun ζ ↦ (h' ζ * h' (ζ + (ω : ℂ)))⁻¹
  have hprod_alg : MemStripAlg R (fun ζ ↦ h' ζ * h' (ζ + (ω : ℂ))) :=
    hh'_alg.mul (hh'_alg.shiftPlus ω)
  have hprod_ge : ∀ ζ ∈ stripC R, 9 / 16 ≤ ‖h' ζ * h' (ζ + (ω : ℂ))‖ := fun ζ hζ ↦ by
    rw [norm_mul]
    have h1 : 3 / 4 ≤ ‖h' ζ‖ := (hh'_bd ζ hζ).1
    have h2 : 3 / 4 ≤ ‖h' (ζ + (ω : ℂ))‖ := (hh'_bd _ (add_ofReal_mem_stripC hζ ω)).1
    nlinarith
  have hinv_alg : MemStripAlg R invProd :=
    MemStripAlg.inv_of_norm_ge (by norm_num : (0 : ℝ) < 9 / 16) hprod_alg hprod_ge
  have hinv_norm : stripNorm R invProd ≤ 16 / 9 :=
    (stripNorm_inv_le (by norm_num : (0 : ℝ) < 9 / 16) hprod_ge).trans_eq (by norm_num)
  have hinv_real : IsRealOnCircleC invProd := (hh'_real.mul (hh'_real.comp_shift ω)).inv
  have hinv_avg_im : (stripAvg invProd).im = 0 := hinv_real.stripAvg_im
  have hinv_avg_re : 16 / 25 ≤ (stripAvg invProd).re := by
    have hpt : ∀ x : ℝ, (16 / 25 : ℝ) ≤ (invProd (x : ℂ)).re := fun x ↦ by
      have h1 : 3 / 4 ≤ (h' (x : ℂ)).re ∧ (h' (x : ℂ)).re ≤ 5 / 4 := hh'_re x
      have h2 : 3 / 4 ≤ (h' ((x + ω : ℝ) : ℂ)).re ∧ (h' ((x + ω : ℝ) : ℂ)).re ≤ 5 / 4 :=
        hh'_re (x + ω)
      have hx1 : h' (x : ℂ) = ((h' (x : ℂ)).re : ℂ) := (hh'_real.ofReal_re x).symm
      have hx2 : h' ((x + ω : ℝ) : ℂ) = ((h' ((x + ω : ℝ) : ℂ)).re : ℂ) :=
        (hh'_real.ofReal_re (x + ω)).symm
      have hprod_re : h' (x : ℂ) * h' ((x : ℂ) + (ω : ℂ)) =
          (((h' (x : ℂ)).re * (h' ((x + ω : ℝ) : ℂ)).re : ℝ) : ℂ) := by
        rw [← Complex.ofReal_add x ω]
        conv_lhs => rw [hx1, hx2]
        rw [← Complex.ofReal_mul]
      have hinv_eq : invProd (x : ℂ) =
          ((((h' (x : ℂ)).re * (h' ((x + ω : ℝ) : ℂ)).re)⁻¹ : ℝ) : ℂ) := by
        dsimp only [invProd]
        rw [hprod_re, Complex.ofReal_inv]
      rw [hinv_eq, Complex.ofReal_re]
      have hprod_pos : 0 < (h' (x : ℂ)).re * (h' ((x + ω : ℝ) : ℂ)).re := by nlinarith
      have hprod_le : (h' (x : ℂ)).re * (h' ((x + ω : ℝ) : ℂ)).re ≤ 25 / 16 := by nlinarith
      simpa [show (25 / 16 : ℝ)⁻¹ = 16 / 25 by norm_num] using inv_anti₀ hprod_pos hprod_le
    have hofReal : (fun x : ℝ ↦ invProd (x : ℂ)) = fun x : ℝ ↦ ((invProd (x : ℂ)).re : ℂ) :=
      funext fun x ↦ (hinv_real.ofReal_re x).symm
    have havg_re : (stripAvg invProd).re = ∫ x in (0 : ℝ)..1, (invProd (x : ℂ)).re := by
      rw [stripAvg_def, hofReal, intervalIntegral.integral_ofReal, Complex.ofReal_re]
    rw [havg_re]
    have hint_re : IntervalIntegrable (fun x : ℝ ↦ (invProd (x : ℂ)).re) volume 0 1 :=
      (Complex.continuous_re.comp (hinv_alg.continuous_ofReal hR)).intervalIntegrable 0 1
    have hint_c : IntervalIntegrable (fun _ : ℝ ↦ (16 / 25 : ℝ)) volume 0 1 :=
      intervalIntegrable_const
    have hmono := intervalIntegral.integral_mono_on zero_le_one hint_c hint_re fun x _ ↦ hpt x
    simpa using hmono
  have hinv_avg_norm : 16 / 25 ≤ ‖stripAvg invProd‖ := by
    have hre_eq : ((stripAvg invProd).re : ℂ) = stripAvg invProd :=
      Complex.ext rfl hinv_avg_im.symm
    rw [← hre_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact hinv_avg_re
  have hinv_avg_ne : stripAvg invProd ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hinv_avg_norm)
  let c : ℂ := -(stripAvg (fun ζ ↦ z ζ * invProd ζ)) / stripAvg invProd
  have hzinv_alg : MemStripAlg (R - t) (fun ζ ↦ z ζ * invProd ζ) :=
    hz_alg.mul (hinv_alg.mono (by linarith))
  have hzinv_real : IsRealOnCircleC (fun ζ ↦ z ζ * invProd ζ) := hz_real.mul hinv_real
  have hc_im : c.im = 0 := by
    have hnum_eq : ((stripAvg (fun ζ ↦ z ζ * invProd ζ)).re : ℂ) =
        stripAvg (fun ζ ↦ z ζ * invProd ζ) := Complex.ext rfl hzinv_real.stripAvg_im.symm
    have hden_eq : ((stripAvg invProd).re : ℂ) = stripAvg invProd :=
      Complex.ext rfl hinv_avg_im.symm
    have hc_eq : c =
        ((-((stripAvg (fun ζ ↦ z ζ * invProd ζ)).re) / (stripAvg invProd).re : ℝ) : ℂ) := by
      dsimp only [c]
      rw [← hnum_eq, ← hden_eq]
      push_cast; rfl
    rw [hc_eq, Complex.ofReal_im]
  have hinv_Rt_norm : stripNorm (R - t) invProd ≤ 16 / 9 :=
    (stripNorm_mono (by linarith) hinv_alg).trans hinv_norm
  have hc_norm : ‖c‖ ≤ (25 / 9) * stripNorm (R - t) z := by
    have hnum_norm : ‖stripAvg (fun ζ ↦ z ζ * invProd ζ)‖ ≤
        (16 / 9) * stripNorm (R - t) z := by
      have h1 := norm_stripAvg_le_stripNorm hRt hzinv_alg
      have h2 := stripNorm_mul_le hz_alg (hinv_alg.mono (by linarith))
      have h3 : stripNorm (R - t) z * stripNorm (R - t) invProd ≤
          stripNorm (R - t) z * (16 / 9) :=
        mul_le_mul_of_nonneg_left hinv_Rt_norm (stripNorm_nonneg _ _)
      linarith
    have hden_pos : (0 : ℝ) < ‖stripAvg invProd‖ := by linarith
    dsimp only [c]
    rw [norm_div, norm_neg]
    calc ‖stripAvg (fun ζ ↦ z ζ * invProd ζ)‖ / ‖stripAvg invProd‖
        ≤ ((16 / 9) * stripNorm (R - t) z) / (16 / 25) :=
          div_le_div₀ (mul_nonneg (by norm_num) (stripNorm_nonneg _ _))
            hnum_norm (by norm_num) hinv_avg_norm
      _ = (25 / 9) * stripNorm (R - t) z := by ring
  let g₂ : ℂ → ℂ := fun ζ ↦ (z ζ + c) * invProd ζ
  have hg₂_alg : MemStripAlg (R - t) g₂ :=
    (hz_alg.add (MemStripAlg.const (R - t) c)).mul (hinv_alg.mono (by linarith))
  have hg₂_real : IsRealOnCircleC g₂ :=
    (hz_real.add (fun x ↦ by simp [hc_im])).mul hinv_real
  have hg₂_avg : stripAvg g₂ = 0 := by
    have hdecomp : g₂ = fun ζ ↦ z ζ * invProd ζ + c * invProd ζ := by ext ζ; dsimp [g₂]; ring
    rw [hdecomp, stripAvg_add hRt hzinv_alg ((hinv_alg.mono (by linarith)).smul c),
      stripAvg_smul]
    dsimp only [c]
    field_simp [hinv_avg_ne]
    ring
  have hg₂_norm : stripNorm (R - t) g₂ ≤ (544 / 81) * stripNorm (R - t) z := by
    have h1 : stripNorm (R - t) (fun ζ ↦ z ζ + c) ≤ (34 / 9) * stripNorm (R - t) z := by
      have hadd := stripNorm_add_le hz_alg (MemStripAlg.const (R - t) c)
      rw [stripNorm_const hRt c] at hadd
      linarith
    calc stripNorm (R - t) g₂
        ≤ stripNorm (R - t) (fun ζ ↦ z ζ + c) * stripNorm (R - t) invProd :=
          stripNorm_mul_le (hz_alg.add (MemStripAlg.const (R - t) c)) (hinv_alg.mono (by linarith))
      _ ≤ ((34 / 9) * stripNorm (R - t) z) * (16 / 9) :=
          mul_le_mul h1 hinv_Rt_norm (stripNorm_nonneg _ _)
            (mul_nonneg (by norm_num) (stripNorm_nonneg _ _))
      _ = (544 / 81) * stripNorm (R - t) z := by ring
  obtain ⟨hw₀_alg', hw₀_avg, hw₀_eq', hw₀_norm_raw', hw₀_real_imp, _⟩ :=
    exists_diffPlus_sol hp0 hp1 hD hA hω ht0 ht1 htRt_lt hg₂_alg hg₂_avg
  set w₀ : ℂ → ℂ := cohomPlusSol ω g₂
  have hR2t_eq : R - t - t = R - 2 * t := by ring
  have hw₀_alg : MemStripAlg (R - 2 * t) w₀ := hR2t_eq ▸ hw₀_alg'
  have hw₀_eq : ∀ ζ ∈ stripC (R - 2 * t), diffPlus ω w₀ ζ = g₂ ζ := by
    intro ζ hζ; exact hw₀_eq' ζ (hR2t_eq.symm ▸ hζ)
  have hw₀_real : IsRealOnCircleC w₀ := hw₀_real_imp hg₂_real
  have hw₀_norm : stripNorm (R - 2 * t) w₀ ≤
      (680 / 81) * Real.exp (2 * B * t ^ (-β)) * stripNorm R E := by
    have hraw : stripNorm (R - 2 * t) w₀ ≤ Real.exp (B * t ^ (-β)) * stripNorm (R - t) g₂ :=
      hR2t_eq ▸ hw₀_norm_raw'
    have hexp2 :
        Real.exp (B * t ^ (-β)) * Real.exp (B * t ^ (-β)) = Real.exp (2 * B * t ^ (-β)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc stripNorm (R - 2 * t) w₀
        ≤ Real.exp (B * t ^ (-β)) * ((544 / 81) * stripNorm (R - t) z) :=
          hraw.trans (mul_le_mul_of_nonneg_left hg₂_norm (Real.exp_nonneg _))
      _ ≤ Real.exp (B * t ^ (-β)) * ((544 / 81) *
            ((5 / 4) * Real.exp (B * t ^ (-β)) * stripNorm R E)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz_norm (by positivity))
            (Real.exp_nonneg _)
      _ = (680 / 81) * (Real.exp (B * t ^ (-β)) * Real.exp (B * t ^ (-β))) * stripNorm R E := by
          ring
      _ = (680 / 81) * Real.exp (2 * B * t ^ (-β)) * stripNorm R E := by rw [hexp2]
  let d : ℂ := -stripAvg (fun ζ ↦ h' ζ * w₀ ζ)
  have hh'w₀_alg : MemStripAlg (R - 2 * t) (fun ζ ↦ h' ζ * w₀ ζ) :=
    (hh'_alg.mono (by linarith)).mul hw₀_alg
  have hh'w₀_real : IsRealOnCircleC (fun ζ ↦ h' ζ * w₀ ζ) := hh'_real.mul hw₀_real
  have hd_im : d.im = 0 := by simp [d, hh'w₀_real.stripAvg_im]
  have hh'_R2t_norm : stripNorm (R - 2 * t) h' ≤ 5 / 4 :=
    (stripNorm_mono (by linarith) hh'_alg).trans hh'_norm
  have hd_norm : ‖d‖ ≤ (5 / 4) * stripNorm (R - 2 * t) w₀ := by
    dsimp only [d]
    rw [norm_neg]
    exact (norm_stripAvg_le_stripNorm hR2t hh'w₀_alg).trans
      ((stripNorm_mul_le (hh'_alg.mono (by linarith)) hw₀_alg).trans
        (mul_le_mul_of_nonneg_right hh'_R2t_norm (stripNorm_nonneg _ _)))
  let w : ℂ → ℂ := fun ζ ↦ w₀ ζ + d
  let v : ℂ → ℂ := fun ζ ↦ h' ζ * w ζ
  have hw_alg : MemStripAlg (R - 2 * t) w := hw₀_alg.add (MemStripAlg.const (R - 2 * t) d)
  have hw_real : IsRealOnCircleC w := hw₀_real.add (fun x ↦ by simp [hd_im])
  have hw_norm : stripNorm (R - 2 * t) w ≤
      (170 / 9) * Real.exp (2 * B * t ^ (-β)) * stripNorm R E := by
    have h1 : stripNorm (R - 2 * t) w ≤ (9 / 4) * stripNorm (R - 2 * t) w₀ := by
      have hadd := stripNorm_add_le hw₀_alg (MemStripAlg.const (R - 2 * t) d)
      rw [stripNorm_const hR2t d] at hadd
      linarith
    calc stripNorm (R - 2 * t) w ≤ (9 / 4) * stripNorm (R - 2 * t) w₀ := h1
      _ ≤ (9 / 4) * ((680 / 81) * Real.exp (2 * B * t ^ (-β)) * stripNorm R E) :=
          mul_le_mul_of_nonneg_left hw₀_norm (by norm_num)
      _ = (170 / 9) * Real.exp (2 * B * t ^ (-β)) * stripNorm R E := by ring
  have hv_alg : MemStripAlg (R - 2 * t) v := (hh'_alg.mono (by linarith)).mul hw_alg
  have hv_real : IsRealOnCircleC v := hh'_real.mul hw_real
  have hv_avg : stripAvg v = 0 := by
    have hh'_avg : stripAvg h' = 1 := by
      have hdecomp : h' = fun ζ ↦ (1 : ℂ → ℂ) ζ + deriv u ζ := rfl
      have hone : stripAvg (1 : ℂ → ℂ) = 1 := stripAvg_const 1
      rw [hdecomp, stripAvg_add hR (MemStripAlg.one R) hdu, hone, stripAvg_deriv_eq_zero hR hu,
        add_zero]
    have hv_decomp : v = fun ζ ↦ h' ζ * w₀ ζ + d * h' ζ := by ext ζ; dsimp [v, w]; ring
    rw [hv_decomp, stripAvg_add hR2t hh'w₀_alg ((hh'_alg.mono (by linarith)).smul d),
      stripAvg_smul, hh'_avg, mul_one]
    simp [d]
  have hv_norm : stripNorm (R - 2 * t) v ≤
      (425 / 18) * Real.exp (2 * B * t ^ (-β)) * stripNorm R E := by
    calc stripNorm (R - 2 * t) v ≤ stripNorm (R - 2 * t) h' * stripNorm (R - 2 * t) w :=
          stripNorm_mul_le (hh'_alg.mono (by linarith)) hw_alg
      _ ≤ (5 / 4) * ((170 / 9) * Real.exp (2 * B * t ^ (-β)) * stripNorm R E) :=
          mul_le_mul hh'_R2t_norm hw_norm (stripNorm_nonneg _ _) (by norm_num)
      _ = (425 / 18) * Real.exp (2 * B * t ^ (-β)) * stripNorm R E := by ring
  have hdv_alg : MemStripAlg (R - 3 * t) (deriv v) := by
    simpa [show R - 2 * t - t = R - 3 * t by ring] using hv_alg.deriv ht0
  have hdv_norm : stripNorm (R - 3 * t) (deriv v) ≤
      25 * t⁻¹ * Real.exp (2 * B * t ^ (-β)) * stripNorm R E := by
    have hcauchy : stripNorm (R - 3 * t) (deriv v) ≤ t⁻¹ * stripNorm (R - 2 * t) v := by
      simpa [show R - 2 * t - t = R - 3 * t by ring] using stripNorm_deriv_le ht0 hv_alg
    calc stripNorm (R - 3 * t) (deriv v)
        ≤ t⁻¹ * stripNorm (R - 2 * t) v := hcauchy
      _ ≤ t⁻¹ * ((425 / 18) * Real.exp (2 * B * t ^ (-β)) * stripNorm R E) :=
          mul_le_mul_of_nonneg_left hv_norm (inv_nonneg.mpr ht0.le)
      _ = (425 / 18) * t⁻¹ * Real.exp (2 * B * t ^ (-β)) * stripNorm R E := by ring
      _ ≤ 25 * t⁻¹ * Real.exp (2 * B * t ^ (-β)) * stripNorm R E := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
            (stripNorm_nonneg R E)
          exact mul_le_mul_of_nonneg_right (by norm_num) (inv_nonneg.mpr ht0.le)
  have hlin_defect : ∀ ζ ∈ stripC (R - 2 * t),
      secondDiff ω v ζ - deriv f (ζ + u ζ) * v ζ = -E ζ + w ζ * deriv E ζ := by
    intro ζ hζ
    have hζ_R : ζ ∈ stripC R := stripC_mono (by linarith) hζ
    have hh'_ne : h' ζ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hh'_bd ζ hζ_R).1)
    have hfac := newtonFactorization (ω := ω) hR hf hu hdom w hζ_R hh'_ne
    have hprod_eq : ∀ ξ ∈ stripC (R - 2 * t),
        h' ξ * h' (ξ + (ω : ℂ)) * diffPlus ω w ξ = z ξ + c := by
      intro ξ hξ
      have hξ_R : ξ ∈ stripC R := stripC_mono (by linarith) hξ
      have hh1_ne : h' ξ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hh'_bd ξ hξ_R).1)
      have hh2_ne : h' (ξ + (ω : ℂ)) ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hh'_bd _ (add_ofReal_mem_stripC hξ_R ω)).1)
      have hdp : diffPlus ω w ξ = g₂ ξ := by
        have h1 : diffPlus ω w ξ = diffPlus ω w₀ ξ := by
          simp only [diffPlus_apply, w]; ring
        rw [h1, hw₀_eq ξ hξ]
      rw [hdp]
      dsimp only [g₂, invProd]
      have hmul_ne : h' ξ * h' (ξ + (ω : ℂ)) ≠ 0 := mul_ne_zero hh1_ne hh2_ne
      field_simp [hmul_ne]
    have hζm : ζ - (ω : ℂ) ∈ stripC (R - 2 * t) := sub_ofReal_mem_stripC hζ ω
    have hdm : diffMinus ω (fun ξ ↦ h' ξ * h' (ξ + (ω : ℂ)) * diffPlus ω w ξ) ζ =
        -(h' ζ * E ζ) := by
      rw [diffMinus_apply, hprod_eq ζ hζ, hprod_eq (ζ - (ω : ℂ)) hζm]
      have hz_d : z ζ + c - (z (ζ - (ω : ℂ)) + c) = diffMinus ω z ζ := by
        simp only [diffMinus_apply]; ring
      rw [hz_d, hz_eq ζ (stripC_mono (by linarith) hζ)]
    change secondDiff ω v ζ - deriv f (ζ + u ζ) * (h' ζ * w ζ) = -E ζ + w ζ * deriv E ζ
    rw [show secondDiff ω v ζ - deriv f (ζ + u ζ) * (h' ζ * w ζ) =
        secondDiff ω (fun ξ ↦ h' ξ * w ξ) ζ - deriv f (ζ + u ζ) * (h' ζ * w ζ) from rfl]
    rw [hfac, hdm]
    have hcancel : (h' ζ)⁻¹ * -(h' ζ * E ζ) = -E ζ := by field_simp [hh'_ne]
    rw [hcancel]
  obtain ⟨hb1_corr, _hb1_quad⟩ := exp_b1_bounds (D := D) hp0 hp1 hA ht0 ht1
  have hcorr_b1 : stripNorm (R - 2 * t) v + stripNorm (R - 3 * t) (deriv v) ≤
      Real.exp (newtonB1 p D A * t ^ (-β)) * stripNorm R E := by
    have hv25 : stripNorm (R - 2 * t) v ≤ 25 * Real.exp (2 * B * t ^ (-β)) * stripNorm R E :=
      hv_norm.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_nonneg _)) (stripNorm_nonneg R E))
    have ht1_le : (1 : ℝ) ≤ t⁻¹ := one_le_inv₀ ht0 |>.mpr ht1
    have hsum : stripNorm (R - 2 * t) v + stripNorm (R - 3 * t) (deriv v) ≤
        50 * t⁻¹ * Real.exp (2 * B * t ^ (-β)) * stripNorm R E := by
      have h25 : 25 * Real.exp (2 * B * t ^ (-β)) * stripNorm R E ≤
          25 * t⁻¹ * Real.exp (2 * B * t ^ (-β)) * stripNorm R E :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (by norm_num) ht1_le) (Real.exp_nonneg _)) (stripNorm_nonneg R E)
      linarith
    exact hsum.trans (mul_le_mul_of_nonneg_right hb1_corr (stripNorm_nonneg R E))
  refine ⟨v, w, hw_alg, hv_alg, hdv_alg, hv_avg, hw_real, hv_real,
    fun _ _ ↦ rfl, hlin_defect, hw_norm, hv_norm, hdv_norm, hcorr_b1, ?_⟩
  intro hv_small
  have huv_alg : MemStripAlg (R - 2 * t) (fun ξ ↦ u ξ + v ξ) :=
    (hu.mono (by linarith)).add hv_alg
  have huv_norm : stripNorm (R - 2 * t) (fun ξ ↦ u ξ + v ξ) ≤ r := by
    have h1 := stripNorm_add_le (hu.mono (by linarith)) hv_alg
    have h2 : stripNorm (R - 2 * t) u ≤ r / 2 := (stripNorm_mono (by linarith) hu).trans hu_norm
    linarith
  have hdom_uv : (R - 2 * t) + stripNorm (R - 2 * t) (fun ξ ↦ u ξ + v ξ) < 4 * r := by linarith
  have hcomp_uv := (memStripAlg_comp_add hR2t hf huv_alg hdom_uv).1
  have hres_alg : MemStripAlg (R - 4 * t)
      (fun ζ ↦ secondDiff ω (fun ξ ↦ u ξ + v ξ) ζ - f (ζ + u ζ + v ζ)) := by
    have h1 : MemStripAlg (R - 2 * t)
        (fun ζ ↦ secondDiff ω (fun ξ ↦ u ξ + v ξ) ζ - f (ζ + u ζ + v ζ)) := by
      have heq : (fun ζ ↦ secondDiff ω (fun ξ ↦ u ξ + v ξ) ζ - f (ζ + u ζ + v ζ)) =
          fun ζ ↦ secondDiff ω (fun ξ ↦ u ξ + v ξ) ζ - f (ζ + (u ζ + v ζ)) := by
        ext ζ; ring_nf
      rw [heq]
      exact (huv_alg.secondDiff ω).sub hcomp_uv
    exact h1.mono (by linarith)
  have hquad_id : ∀ ζ ∈ stripC (R - 4 * t),
      secondDiff ω (fun ξ ↦ u ξ + v ξ) ζ - f (ζ + u ζ + v ζ) =
        w ζ * deriv E ζ - (v ζ) ^ 2 * ∫ s in (0 : ℝ)..1,
          ((1 - s : ℝ) : ℂ) * iteratedDeriv 2 f (ζ + u ζ + (s : ℂ) * v ζ) := by
    intro ζ hζ
    have hζ_2t : ζ ∈ stripC (R - 2 * t) := stripC_mono (by linarith) hζ
    have hsd_add : secondDiff ω (fun ξ ↦ u ξ + v ξ) ζ = secondDiff ω u ζ + secondDiff ω v ζ := by
      simp only [secondDiff_apply]; ring
    have htay := taylor_second_remainder hr0 hR2r ht0 hf hu hu_norm hv_small hv_alg hζ_2t
    have hld := hlin_defect ζ hζ_2t
    linear_combination hsd_add + hld - htay
  have hquad_bd := newtonOneStep_quad_bound (ω := ω) hp0 hp1 hA hr0 hR2r ht0 htr ht1 htR
    hf hf_norm hu hu_norm hE_alg hw_alg hv_alg hw_norm hv_norm hv_small hquad_id
  exact ⟨hres_alg, hquad_id, hquad_bd⟩

end Papers.arxiv_2608_05239
