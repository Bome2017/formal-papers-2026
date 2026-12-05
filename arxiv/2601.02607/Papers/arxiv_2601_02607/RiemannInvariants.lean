module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisio Juvenal Muchave, Pedro Henrique
   Silva Coutinho, Tiago Roux Oliveira, Miroslav Krstić, "Extremum Seeking Control for Wave-PDE
   Actuation with Distributed Effects", arXiv:2601.02607v1, https://arxiv.org/abs/2601.02607.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_02607.WaveWellPosedness

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz

/-!
# Characteristic Riemann Invariants and $L^2$/Sobolev Inversion Tools

Characteristic reflection factor $\mu = (c_0 - 1)/(c_0 + 1)$, damped $2D$-periodic Riemann
invariants $P(\tau)$, target-to-plant characteristic profile $J(s)$, and $L^2/H^1$ estimates
supporting Lemma 2 (`\label{Lema:2}`, `\eqref{eq:34}`–`\eqref{eq:40}`) for Muchave, Coutinho,
Oliveira, and Krstić (`arXiv:2601.02607v1`).

## Main declarations

- `Papers.arxiv_2601_02607.H1Ioo`, `Papers.arxiv_2601_02607.L2Ioo`:
  canonical Sobolev $H^1(0, D)$ and $L^2(0, D)$ spaces on $(0, D)$, with cross-module $L^2$
  helpers `intervalIntegral_zero_eq_setIntegral_Ioo`, `memLp_of_continuousOn_bounded`,
  `sq_add_three_le`, and `setIntegral_toLp_eq`.
- `Papers.arxiv_2601_02607.riemannMu`, `Papers.arxiv_2601_02607.riemannBase`,
  `Papers.arxiv_2601_02607.riemannShift`, `Papers.arxiv_2601_02607.riemannP`:
  reflection factor, base profile on $[0, 2D)$, and damped $2D$-periodic characteristic extension.
- `Papers.arxiv_2601_02607.invWaveJ`, `Papers.arxiv_2601_02607.invWaveJ_add_eq_target_plus`,
  `Papers.arxiv_2601_02607.invWaveJ_sub_eq_target_minus`:
  characteristic profile $J(s)$ on $(-D, \infty)$ inverting backstepping along characteristics.

## Source correspondence

- `SCL_two_column_template.tex` (`arXiv:2601.02607v1`):
  Section 3.1 (`\label{Lema:2}`, lines 481–514, `\eqref{eq:30}`–`\eqref{eq:40}`).
-/

public section

namespace Papers.arxiv_2601_02607

open MeasureTheory Set Filter Topology
open scoped ENNReal Interval

noncomputable section

/-- Canonical Sobolev space $H^1(0, D)$ on the open interval $(0, D)$. -/
abbrev H1Ioo (D : ℝ) := TauCeti.W1p volume ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩ 2

/-- Canonical Lebesgue space $L^2(0, D)$ on the open interval $(0, D)$. -/
abbrev L2Ioo (D : ℝ) := Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) D))

/-! ### Measure, `Lp`, and Cauchy–Schwarz Helpers on `(0, D)` -/

/-- Rewrites an interval integral on `0..D` (`0 ≤ D`) as a set integral over `Ioo 0 D`. -/
theorem intervalIntegral_zero_eq_setIntegral_Ioo {D : ℝ} (hD : 0 ≤ D) (f : ℝ → ℝ) :
    (∫ y in (0 : ℝ)..D, f y) = ∫ y in Ioo (0 : ℝ) D, f y := by
  rw [intervalIntegral.integral_of_le hD, MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- Every function continuous on `[a, b]` lies in `L²` on any measurable subset of `[a, b]`. -/
theorem memLp_of_continuousOn_bounded {a b : ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hsab : s ⊆ Icc a b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    MemLp f 2 (volume.restrict s) :=
  ContinuousOn.memLp_restrict_of_subset_isCompact hf isCompact_Icc hs hsab 2

/-- Any function in `L²(Ioo a b)` is interval integrable on `a..b` (`a ≤ b`). -/
theorem intervalIntegrable_of_memLp_Ioo {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) : IntervalIntegrable f volume a b :=
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr (hf.integrable one_le_two)

/-- Any function in `L²(Ioo a b)` has interval-integrable square on `a..b` (`a ≤ b`). -/
theorem sq_intervalIntegrable_of_memLp_Ioo {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) :
    IntervalIntegrable (fun y ↦ f y ^ 2) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr hf.integrable_sq

/-- Expresses `‖v‖²` for `v ∈ L²(0, D)` as `∫ 0..D, v(y)²`. -/
theorem norm_lp_sq_eq_intervalIntegral_Ioo {D : ℝ} (hD : 0 ≤ D) (v : L2Ioo D) :
    ‖v‖ ^ 2 = ∫ y in (0 : ℝ)..D, v y ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq v, intervalIntegral_zero_eq_setIntegral_Ioo hD]
  simp [Real.norm_eq_abs, sq_abs]

/-- Expresses `‖hf.toLp f‖²` as `∫ 0..D, f(y)²`. -/
theorem norm_lp_sq_eq_intervalIntegral_toLp {D : ℝ} (hD : 0 ≤ D) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) D))) :
    ‖hf.toLp f‖ ^ 2 = ∫ y in (0 : ℝ)..D, f y ^ 2 := by
  rw [MemLp.norm_toLp_sq hf, intervalIntegral_zero_eq_setIntegral_Ioo hD]
  simp [Real.norm_eq_abs, sq_abs]

/-- `x ↦ c - x` is measure-preserving from `Ioo (c - b) (c - a)` to `Ioo a b`. -/
theorem measurePreserving_sub_left_restrict {c a b : ℝ} :
    MeasurePreserving (fun x : ℝ ↦ c - x)
      (volume.restrict (Ioo (c - b) (c - a))) (volume.restrict (Ioo a b)) := by
  have hmp : MeasurePreserving (fun x : ℝ ↦ c - x) volume volume := by
    simpa [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_left volume c).comp (Measure.measurePreserving_neg volume)
  simpa [preimage_const_sub_Ioo c a b] using hmp.restrict_preimage (s := Ioo a b) measurableSet_Ioo

/-- `x ↦ x + d` is measure-preserving from `Ioo a b` to `Ioo (a + d) (b + d)`. -/
theorem measurePreserving_add_right_restrict {d a b : ℝ} :
    MeasurePreserving (fun x : ℝ ↦ x + d)
      (volume.restrict (Ioo a b)) (volume.restrict (Ioo (a + d) (b + d))) := by
  simpa [show (fun x : ℝ ↦ x + d) ⁻¹' Ioo (a + d) (b + d) = Ioo a b from by ext; simp] using
    (measurePreserving_add_right volume d).restrict_preimage (s := Ioo (a + d) (b + d))
      measurableSet_Ioo

/-- `x ↦ d + x` is measure-preserving from `Ioo a b` to `Ioo (d + a) (d + b)`. -/
theorem measurePreserving_add_left_restrict {d a b : ℝ} :
    MeasurePreserving (fun x : ℝ ↦ d + x)
      (volume.restrict (Ioo a b)) (volume.restrict (Ioo (d + a) (d + b))) := by
  simpa [show (fun x : ℝ ↦ d + x) ⁻¹' Ioo (d + a) (d + b) = Ioo a b from by ext; simp] using
    (measurePreserving_add_left volume d).restrict_preimage (s := Ioo (d + a) (d + b))
      measurableSet_Ioo

private lemma memLp_measure_zero {f : ℝ → ℝ} : MemLp f 2 (0 : Measure ℝ) :=
  (MemLp.zero' (p := (2 : ℝ≥0∞)) (μ := (0 : Measure ℝ)) (ε := ℝ)).ae_eq <|
    by change Filter.Eventually (fun x ↦ (0 : ℝ) = f x) (ae (0 : Measure ℝ)); simp

/-- Glues `L²` membership across an interior split point `c` on `Ioo a b`. -/
theorem memLp_piecewise_ite_Ioo {a c b : ℝ} {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo a c)))
    (hg : MemLp g 2 (volume.restrict (Ioo c b))) :
    MemLp (fun x ↦ if x < c then f x else g x) 2 (volume.restrict (Ioo a b)) := by
  have hL : MemLp (fun x ↦ if x < c then f x else g x) 2 (volume.restrict (Ioo a c)) :=
    hf.ae_eq <| (ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦
      (ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h).symm
  have hR : MemLp (fun x ↦ if x < c then f x else g x) 2 (volume.restrict (Ioo c b)) :=
    hg.ae_eq <| (ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦
      (ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx.1.le)).symm
  have hC : MemLp (fun x ↦ if x < c then f x else g x) 2 (volume.restrict ({c} : Set ℝ)) := by
    rw [Measure.restrict_eq_zero.mpr Real.volume_singleton]; exact memLp_measure_zero
  refine MemLp.restrict_of_subset_iUnion (ι := Fin 3)
    (t := ![Ioo a c, Ioo c b, ({c} : Set ℝ)]) (fun x hx ↦ ?_) fun i ↦ by fin_cases i <;> assumption
  rcases lt_trichotomy x c with h1 | rfl | h2
  exacts [mem_iUnion.mpr ⟨0, ⟨hx.1, h1⟩⟩, mem_iUnion.mpr ⟨2, rfl⟩, mem_iUnion.mpr ⟨1, ⟨h2, hx.2⟩⟩]

/-- Squared Cauchy–Schwarz inequality `(∫ f g)² ≤ (∫ f²) (∫ g²)` on `Ioo 0 D`. -/
theorem sq_integral_mul_le_Ioo {D : ℝ} (hD : 0 ≤ D) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hg : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) D))) :
    (∫ y in Ioo (0 : ℝ) D, f y * g y) ^ 2 ≤
      (∫ y in (0 : ℝ)..D, f y ^ 2) * (∫ y in (0 : ℝ)..D, g y ^ 2) := by
  have hHold := (MeasureTheory.abs_integral_le_integral_abs (f := fun y ↦ f y * g y)
      (μ := volume.restrict (Ioo (0 : ℝ) D))).trans <| by
    simpa only [← abs_mul] using MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
      (μ := volume.restrict (Ioo (0 : ℝ) D)) Real.HolderConjugate.two_two
      (.of_forall fun _ ↦ abs_nonneg _) (.of_forall fun _ ↦ abs_nonneg _)
      (by simpa [Real.norm_eq_abs] using hf.norm) (by simpa [Real.norm_eq_abs] using hg.norm)
  have hEq : ∀ h : ℝ → ℝ, (∫ y in Ioo (0 : ℝ) D, |h y| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
      √(∫ y in (0 : ℝ)..D, h y ^ 2) := fun h ↦ by
    rw [← intervalIntegral_zero_eq_setIntegral_Ioo hD, ← Real.sqrt_eq_rpow]
    congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by norm_cast; rw [sq_abs]
  have hSq := pow_le_pow_left₀ (abs_nonneg _) hHold 2
  rwa [hEq f, hEq g, sq_abs, mul_pow,
    Real.sq_sqrt (intervalIntegral.integral_nonneg hD fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (intervalIntegral.integral_nonneg hD fun _ _ ↦ sq_nonneg _)] at hSq

/-- Interval Cauchy–Schwarz inequality `(∫ a..b, f)² ≤ (b - a) ∫ a..b, f²` (`a ≤ b`). -/
theorem sq_intervalIntegral_le_mul {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntervalIntegrable (fun y ↦ f y ^ 2) volume a b) :
    (∫ y in a..b, f y) ^ 2 ≤ (b - a) * ∫ y in a..b, f y ^ 2 := by
  have hneg := TauCeti.integral_le_sqrt_mul_sqrt_integral_sq hab
    (by simpa only [neg_sq] using hf : IntervalIntegrable (fun y ↦ (-f y) ^ 2) volume a b)
  simp only [intervalIntegral.integral_neg, neg_sq] at hneg
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
    ⟨by linarith, TauCeti.integral_le_sqrt_mul_sqrt_integral_sq hab hf⟩) 2
  rwa [sq_abs, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hab),
    Real.sq_sqrt (intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _)] at hsq

/-- Set Cauchy–Schwarz inequality `(∫_{Ioo 0 D} f)² ≤ D ∫_0^D f²` (`0 ≤ D`). -/
theorem sq_integral_le_mul_sq_Ioo {D : ℝ} (hD : 0 ≤ D) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) D))) :
    (∫ y in Ioo (0 : ℝ) D, f y) ^ 2 ≤ D * ∫ y in (0 : ℝ)..D, f y ^ 2 := by
  rw [← intervalIntegral_zero_eq_setIntegral_Ioo hD]
  simpa only [sub_zero] using
    sq_intervalIntegral_le_mul hD (sq_intervalIntegrable_of_memLp_Ioo hD hf)

/-- Elementary three-term quadratic bound `(a + b + c)² ≤ 3 (a² + b² + c²)`. -/
theorem sq_add_three_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

/-- Elementary four-term quadratic bound `(a + b + c + d)² ≤ 4 (a² + b² + c² + d²)`. -/
theorem sq_add_four_le (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

/-- Integrates a pointwise bound `f² ≤ k (c a² + d + e b²)` over `(0, D)`. -/
theorem integral_sq_le_three_Ioo {D : ℝ} (hD : 0 < D) {f a b : ℝ → ℝ} {k c d e : ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (ha : MemLp a 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hb : MemLp b 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hPt : ∀ y ∈ Ioo (0 : ℝ) D, f y ^ 2 ≤ k * (c * a y ^ 2 + d + e * b y ^ 2)) :
    (∫ y in (0 : ℝ)..D, f y ^ 2) ≤
      k * (c * (∫ y in (0 : ℝ)..D, a y ^ 2) + D * d + e * ∫ y in (0 : ℝ)..D, b y ^ 2) := by
  have hA := sq_intervalIntegrable_of_memLp_Ioo hD.le ha
  have hMono : (∫ y in (0 : ℝ)..D, f y ^ 2) ≤
      ∫ y in (0 : ℝ)..D, k * (c * a y ^ 2 + d + e * b y ^ 2) := by
    rw [intervalIntegral_zero_eq_setIntegral_Ioo hD.le,
      intervalIntegral_zero_eq_setIntegral_Ioo hD.le]
    exact integral_mono_ae hf.integrable_sq ((((ha.integrable_sq.const_mul c).add
      (integrableOn_const (hs := measure_Ioo_lt_top.ne))).add
      (hb.integrable_sq.const_mul e)).const_mul k) ((ae_restrict_mem measurableSet_Ioo).mono hPt)
  rwa [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      ((hA.const_mul c).add (intervalIntegrable_const (c := d)))
      ((sq_intervalIntegrable_of_memLp_Ioo hD.le hb).const_mul e),
    intervalIntegral.integral_add (hA.const_mul c) (intervalIntegrable_const (c := d)),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hMono

/-- Replaces `(hf.toLp f)` by `f` inside `∫_{Ioo 0 D} _ * φ`. -/
theorem setIntegral_lp_mul_toLp {D : ℝ} {φ f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) D))) :
    (∫ y in Ioo (0 : ℝ) D, (hf.toLp f) y * φ y) = ∫ y in Ioo (0 : ℝ) D, f y * φ y :=
  integral_congr_ae (hf.coeFn_toLp.mono fun _ hy ↦ by dsimp only; rw [hy])

/-- Replaces `(hf.toLp f)` by `f` inside `∫_{Ioo 0 D} _`. -/
theorem setIntegral_toLp_eq {D : ℝ} {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) D))) :
    (∫ y in Ioo (0 : ℝ) D, (hf.toLp f) y) = ∫ y in Ioo (0 : ℝ) D, f y := by
  simpa using setIntegral_lp_mul_toLp (φ := fun _ ↦ 1) hf

/-- Continuity of `v ↦ ∫_{Ioo 0 D} v(y) φ(y)` on `L²(0, D)` for continuous `φ`. -/
theorem continuous_integral_mul_lp {D : ℝ} {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Continuous (fun v : L2Ioo D ↦ ∫ y in Ioo (0 : ℝ) D, v y * φ y) := by
  have hφLp := memLp_of_continuousOn_bounded measurableSet_Ioo Ioo_subset_Icc_self
    (hφ.continuousOn (s := Icc 0 D))
  have hEq : (fun v : L2Ioo D ↦ ∫ y in Ioo (0 : ℝ) D, v y * φ y) =
      fun v ↦ @inner ℝ _ _ v (hφLp.toLp φ) := by
    ext v; rw [L2.inner_def]
    exact integral_congr_ae <| hφLp.coeFn_toLp.mono fun _ hy ↦ by
      simp [hy, RCLike.inner_apply, mul_comm]
  rw [hEq]; exact continuous_id.inner continuous_const

/-- Integration by parts against a `C¹` test function for `u ∈ H¹(0, D)`. -/
theorem integral_contDiff_mul_grad_eq_sub {D : ℝ} (hD : 0 < D) (u : H1Ioo D)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    (∫ y in Ioo (0 : ℝ) D, φ y * TauCeti.W1p.gradient u y) =
      φ D * TauCeti.W1p.intervalRepresentativeL hD u ⟨D, right_mem_Icc.mpr hD.le⟩ -
      φ 0 * TauCeti.W1p.intervalRepresentativeL hD u ⟨0, left_mem_Icc.mpr hD.le⟩ -
      ∫ y in Ioo (0 : ℝ) D,
        deriv φ y * TauCeti.W1p.intervalRepresentativeL hD u (projIcc 0 D hD.le y) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) D)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hibp := (by simpa using (TauCeti.W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (1 : ℝ) :
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩
        (TauCeti.W1p.value u) (TauCeti.W1p.gradient u) 1).integral_deriv_smul_eq_sub
    ((Lp.memLp _).integrable one_le_two)
    ((TauCeti.W1p.intervalRepresentativeL hD u).continuous.comp continuous_projIcc).continuousOn
    (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hD u) hD.le hφ
  simp only [smul_eq_mul, Function.comp_apply, intervalIntegral_zero_eq_setIntegral_Ioo hD.le,
    projIcc_of_mem hD.le (left_mem_Icc.mpr hD.le),
    projIcc_of_mem hD.le (right_mem_Icc.mpr hD.le)] at hibp; linarith

/-- Expresses `∫_{Ioo 0 D} w` as `D w(D) - ∫_{Ioo 0 D} y w'(y)` for `w ∈ H¹(0, D)`. -/
theorem integral_value_eq_boundary_sub_mul_grad {D : ℝ} (hD : 0 < D) (w : H1Ioo D) :
    (∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value w y) =
      D * TauCeti.W1p.intervalRepresentativeL hD w ⟨D, right_mem_Icc.mpr hD.le⟩ -
        ∫ y in Ioo (0 : ℝ) D, y * TauCeti.W1p.gradient w y := by
  have h := integral_contDiff_mul_grad_eq_sub hD w contDiff_id
  simp only [id_eq, zero_mul, sub_zero, deriv_id, one_mul] at h
  rw [integral_congr_ae (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hD w)]; linarith

/-- Right-hand derivative of `τ ↦ ∫ 0..τ, g` within `[0, ∞)` for `g` continuous on `[0, ∞)`. -/
theorem hasDerivWithinAt_Ici_integral_contOn {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, g s) (g t) (Ici 0) t := by
  let gExt : ℝ → ℝ := fun s ↦ g (max s 0)
  have hgExt : Continuous gExt :=
    hg.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
  have hd : HasDerivWithinAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, gExt s) (gExt t) (Ici 0) t :=
    (intervalIntegral.integral_hasDerivAt_right (hgExt.intervalIntegrable 0 t)
      (hgExt.stronglyMeasurableAtFilter _ _) hgExt.continuousAt).hasDerivWithinAt
  have hEqOn : EqOn (fun τ ↦ ∫ s in (0 : ℝ)..τ, gExt s) (fun τ ↦ ∫ s in (0 : ℝ)..τ, g s)
      (Ici 0) := fun τ hτ ↦ intervalIntegral.integral_congr fun s hs ↦ by
    simp [gExt, max_eq_left (uIcc_of_le hτ ▸ hs).1]
  simpa [gExt, max_eq_left ht] using hd.congr hEqOn.symm (hEqOn ht).symm

/-! ### Characteristic Reflection and Damped `2D`-Shift Riemann Invariants -/

/-- Reflection factor $\mu = (c_0 - 1)/(c_0 + 1)$ satisfying $|\mu| < 1$ for $c_0 > 0$. -/
def riemannMu (c₀ : ℝ) : ℝ := (c₀ - 1) / (c₀ + 1)
theorem riemannMu_def : riemannMu = fun c₀ ↦ (c₀ - 1) / (c₀ + 1) := by rfl
@[simp, grind =] theorem riemannMu_apply (c₀ : ℝ) : riemannMu c₀ = (c₀ - 1) / (c₀ + 1) := by rfl

/-- Strict contraction property `|riemannMu c₀| < 1` for `c_0 > 0`. -/
theorem abs_riemannMu_lt_one {c₀ : ℝ} (hc₀ : 0 < c₀) : |riemannMu c₀| < 1 := by
  have hpos : 0 < c₀ + 1 := by linarith
  rw [riemannMu_apply, abs_div, abs_of_pos hpos, div_lt_one hpos, abs_lt]; constructor <;> linarith

/-- Base Riemann invariant $P_0(\tau)$ on $[0, 2D)$ from $(w_0', w_1)$. -/
def riemannBase (D : ℝ) (w₀' w₁ : ℝ → ℝ) (τ : ℝ) : ℝ :=
  if τ < D then (1 / 2) * (w₁ τ + w₀' τ) else -(1 / 2) * (w₁ (2 * D - τ) - w₀' (2 * D - τ))
theorem riemannBase_def (D : ℝ) (w₀' w₁ : ℝ → ℝ) : riemannBase D w₀' w₁ = fun τ ↦
    if τ < D then (1 / 2) * (w₁ τ + w₀' τ)
    else -(1 / 2) * (w₁ (2 * D - τ) - w₀' (2 * D - τ)) := by rfl
@[simp, grind =] theorem riemannBase_apply (D : ℝ) (w₀' w₁ : ℝ → ℝ) (τ : ℝ) :
    riemannBase D w₀' w₁ τ = if τ < D then (1 / 2) * (w₁ τ + w₀' τ)
      else -(1 / 2) * (w₁ (2 * D - τ) - w₀' (2 * D - τ)) := by rfl

/-- Damped $2D$-periodic extension `riemannShift D c₀ base τ = μ^n * base(τ - 2Dn)`. -/
def riemannShift (D c₀ : ℝ) (base : ℝ → ℝ) (τ : ℝ) : ℝ :=
  let n : ℕ := Int.toNat ⌊τ / (2 * D)⌋; riemannMu c₀ ^ n * base (τ - (2 * D) * (n : ℝ))
theorem riemannShift_def (D c₀ : ℝ) (base : ℝ → ℝ) : riemannShift D c₀ base = fun τ ↦
    riemannMu c₀ ^ Int.toNat ⌊τ / (2 * D)⌋ *
      base (τ - (2 * D) * (Int.toNat ⌊τ / (2 * D)⌋ : ℝ)) := by rfl
@[simp, grind =] theorem riemannShift_apply (D c₀ : ℝ) (base : ℝ → ℝ) (τ : ℝ) :
    riemannShift D c₀ base τ = riemannMu c₀ ^ Int.toNat ⌊τ / (2 * D)⌋ *
      base (τ - (2 * D) * (Int.toNat ⌊τ / (2 * D)⌋ : ℝ)) := by rfl

/-- Forward characteristic Riemann invariant $P(\tau)$ on $[0, \infty)$. -/
def riemannP (D c₀ : ℝ) (w₀' w₁ : ℝ → ℝ) (τ : ℝ) : ℝ :=
  riemannShift D c₀ (riemannBase D w₀' w₁) τ
theorem riemannP_def (D c₀ : ℝ) (w₀' w₁ : ℝ → ℝ) :
    riemannP D c₀ w₀' w₁ = riemannShift D c₀ (riemannBase D w₀' w₁) := by rfl
@[simp, grind =] theorem riemannP_apply (D c₀ : ℝ) (w₀' w₁ : ℝ → ℝ) (τ : ℝ) :
    riemannP D c₀ w₀' w₁ τ = riemannShift D c₀ (riemannBase D w₀' w₁) τ := by rfl

/-- On `[0, 2D)`, `riemannShift` agrees with `base`. -/
theorem riemannShift_of_lt {D c₀ : ℝ} {base : ℝ → ℝ} {τ : ℝ}
    (h0 : 0 ≤ τ) (hD : τ < 2 * D) : riemannShift D c₀ base τ = base τ := by
  have h2D : 0 < 2 * D := by linarith
  rw [riemannShift_apply, Int.floor_eq_zero_iff.mpr ⟨div_nonneg h0 h2D.le, (div_lt_one h2D).mpr hD⟩]
  simp

/-- On `[0, 2D)`, `riemannP` agrees with `riemannBase`. -/
theorem riemannP_of_lt {D c₀ : ℝ} {w₀' w₁ : ℝ → ℝ} {τ : ℝ} (h0 : 0 ≤ τ) (hD : τ < 2 * D) :
    riemannP D c₀ w₀' w₁ τ = riemannBase D w₀' w₁ τ := riemannShift_of_lt h0 hD

/-- Damped `2D`-shift relation `riemannShift (τ + 2D) = μ * riemannShift τ` for `τ ≥ 0`. -/
theorem riemannShift_shift_twoD {D c₀ : ℝ} (hD : 0 < D) (base : ℝ → ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    riemannShift D c₀ base (τ + 2 * D) = riemannMu c₀ * riemannShift D c₀ base τ := by
  have h2D : 0 < 2 * D := by linarith
  have hfl_nn : 0 ≤ ⌊τ / (2 * D)⌋ := Int.floor_nonneg.mpr (div_nonneg hτ h2D.le)
  have hfl_shift : ⌊(τ + 2 * D) / (2 * D)⌋ = ⌊τ / (2 * D)⌋ + 1 := by
    rw [show (τ + 2 * D) / (2 * D) = τ / (2 * D) + 1 by field_simp [h2D.ne'], Int.floor_add_one]
  set n : ℕ := Int.toNat ⌊τ / (2 * D)⌋
  have hn : Int.toNat ⌊(τ + 2 * D) / (2 * D)⌋ = n + 1 := by rw [hfl_shift]; omega
  rw [riemannShift_apply, riemannShift_apply, hn, pow_succ', mul_assoc,
    show τ + 2 * D - 2 * D * ((n + 1 : ℕ) : ℝ) = τ - 2 * D * (n : ℝ) by push_cast; ring]

/-- Damped `2D`-shift relation for `riemannP` (`τ ≥ 0`). -/
theorem riemannP_shift_twoD {D c₀ : ℝ} (hD : 0 < D) (w₀' w₁ : ℝ → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    riemannP D c₀ w₀' w₁ (τ + 2 * D) = riemannMu c₀ * riemannP D c₀ w₀' w₁ τ :=
  riemannShift_shift_twoD hD (riemannBase D w₀' w₁) hτ

/-- Iterated damped shift relation `riemannShift (τ + 2kD) = μ^k * riemannShift τ`. -/
theorem riemannShift_shift_twoD_iter {D c₀ : ℝ} (hD : 0 < D) (base : ℝ → ℝ)
    (k : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    riemannShift D c₀ base (τ + (k : ℝ) * (2 * D)) =
      riemannMu c₀ ^ k * riemannShift D c₀ base τ := by
  induction k generalizing τ with
  | zero => simp
  | succ k ih =>
    rw [show τ + ((k + 1 : ℕ) : ℝ) * (2 * D) = (τ + 2 * D) + (k : ℝ) * (2 * D) by push_cast; ring,
      ih (by linarith), riemannShift_shift_twoD hD base hτ, pow_succ']; ring

/-- Iterated damped shift relation for `riemannP` (`τ ≥ 0`). -/
theorem riemannP_shift_twoD_iter {D c₀ : ℝ} (hD : 0 < D) (w₀' w₁ : ℝ → ℝ)
    (k : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    riemannP D c₀ w₀' w₁ (τ + (k : ℝ) * (2 * D)) =
      riemannMu c₀ ^ k * riemannP D c₀ w₀' w₁ τ :=
  riemannShift_shift_twoD_iter hD (riemannBase D w₀' w₁) k hτ

/-- `L²(0, 2D)` membership of `riemannBase` from `w₀', w₁ ∈ L²(0, D)`. -/
theorem riemannBase_memLp {D : ℝ} (_hD : 0 < D) {w₀' w₁ : ℝ → ℝ}
    (hw₀' : MemLp w₀' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hw₁ : MemLp w₁ 2 (volume.restrict (Ioo (0 : ℝ) D))) :
    MemLp (riemannBase D w₀' w₁) 2 (volume.restrict (Ioo (0 : ℝ) (2 * D))) := by
  have h2_mp : MeasurePreserving (fun τ : ℝ ↦ 2 * D - τ)
      (volume.restrict (Ioo D (2 * D))) (volume.restrict (Ioo (0 : ℝ) D)) := by
    simpa [sub_self, show 2 * D - D = D by ring, show 2 * D - 0 = 2 * D by ring] using
      measurePreserving_sub_left_restrict (c := 2 * D) (a := 0) (b := D)
  exact (memLp_piecewise_ite_Ioo ((hw₁.add hw₀').const_mul (1 / 2 : ℝ))
    (((hw₁.sub hw₀').comp_measurePreserving h2_mp).const_mul (-(1 / 2 : ℝ)))).ae_eq <|
    .of_forall fun τ ↦ (riemannBase_apply D w₀' w₁ τ).symm

/-- Local `L²(a, b)` membership (`0 ≤ a`) of `riemannShift` for `base ∈ L²(0, 2D)`. -/
theorem riemannShift_memLp_Ioo {D c₀ : ℝ} (hD : 0 < D) {base : ℝ → ℝ}
    (hBase : MemLp base 2 (volume.restrict (Ioo (0 : ℝ) (2 * D)))) (a b : ℝ) (ha : 0 ≤ a) :
    MemLp (riemannShift D c₀ base) 2 (volume.restrict (Ioo a b)) := by
  let piece : ℕ → Set ℝ := fun k ↦ Ioo ((k : ℝ) * (2 * D)) (((k + 1 : ℕ) : ℝ) * (2 * D))
  have hpiece : ∀ k : ℕ, MemLp (riemannShift D c₀ base) 2 (volume.restrict (piece k)) := fun k ↦ by
    have hsub := measurePreserving_add_right_restrict (d := -((k : ℝ) * (2 * D)))
      (a := (k : ℝ) * (2 * D)) (b := ((k + 1 : ℕ) : ℝ) * (2 * D))
    rw [add_neg_cancel, show ((k + 1 : ℕ) : ℝ) * (2 * D) + -((k : ℝ) * (2 * D)) = 2 * D
      by push_cast; ring] at hsub
    have hmp : MeasurePreserving (fun τ : ℝ ↦ τ - (k : ℝ) * (2 * D))
        (volume.restrict (piece k)) (volume.restrict (Ioo (0 : ℝ) (2 * D))) := by
      simpa [piece, sub_eq_add_neg] using hsub
    refine ((hBase.comp_measurePreserving hmp).const_mul (riemannMu c₀ ^ k)).ae_eq <|
      (ae_restrict_mem measurableSet_Ioo).mono fun τ hτ ↦ ?_
    have h0 : 0 ≤ τ - (k : ℝ) * (2 * D) := by linarith [hτ.1]
    have hDlt : τ - (k : ℝ) * (2 * D) < 2 * D := by
      have hup : τ < ((k + 1 : ℕ) : ℝ) * (2 * D) := hτ.2; push_cast at hup; linarith
    change riemannMu c₀ ^ k * base (τ - (k : ℝ) * (2 * D)) = riemannShift D c₀ base τ
    rw [← riemannShift_of_lt (c₀ := c₀) (base := base) h0 hDlt,
      ← riemannShift_shift_twoD_iter hD base k h0, sub_add_cancel]
  have h2D : 0 < 2 * D := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (b / (2 * D))
  let pts : Set ℝ := ⋃ j ∈ Finset.range (N + 1), ({(j : ℝ) * (2 * D)} : Set ℝ)
  have hZeroPts : MemLp (riemannShift D c₀ base) 2 (volume.restrict pts) := by
    have hnull : volume pts = 0 :=
      (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun _ _ ↦ by simp
    rw [Measure.restrict_eq_zero.mpr hnull]; exact memLp_measure_zero
  refine MemLp.restrict_of_subset_iUnion (ι := Fin (N + 1))
    (t := fun i ↦ if i.1 < N then piece i.1 else pts) (fun τ hτ ↦ ?_) fun i ↦ by
      by_cases hi : i.1 < N <;> simp only [hi, ↓reduceIte]; exacts [hpiece i.1, hZeroPts]
  set k : ℕ := Int.toNat ⌊τ / (2 * D)⌋
  have hk_eq : (k : ℝ) = (⌊τ / (2 * D)⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (div_nonneg (ha.trans hτ.1.le) h2D.le))
  have hk_le : (k : ℝ) ≤ τ / (2 * D) := hk_eq ▸ Int.floor_le _
  have hk_lt_N : k < N := by
    exact_mod_cast hk_le.trans_lt ((div_lt_iff₀ h2D).mpr (hτ.2.trans ((div_lt_iff₀ h2D).mp hN)))
  rcases eq_or_lt_of_le ((le_div_iff₀ h2D).mp hk_le) with hEq | hGt
  · refine mem_iUnion.mpr ⟨⟨N, Nat.lt_succ_self N⟩, ?_⟩
    simp only [lt_self_iff_false, ↓reduceIte]
    exact mem_biUnion (Finset.mem_range.mpr (hk_lt_N.trans (Nat.lt_succ_self N)))
      (Set.mem_singleton_iff.mpr hEq.symm)
  · refine mem_iUnion.mpr ⟨⟨k, hk_lt_N.trans (Nat.lt_succ_self N)⟩, ?_⟩
    simpa only [hk_lt_N, ↓reduceIte] using ⟨hGt,
      (show ((k + 1 : ℕ) : ℝ) = (⌊τ / (2 * D)⌋ : ℝ) + 1 by push_cast; rw [hk_eq]) ▸
        (div_lt_iff₀ h2D).mp (Int.lt_floor_add_one _)⟩

/-- Local `L²(a, b)` membership (`0 ≤ a`) of `riemannP`. -/
theorem riemannP_memLp_Ioo {D c₀ : ℝ} (hD : 0 < D) {w₀' w₁ : ℝ → ℝ}
    (hw₀' : MemLp w₀' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hw₁ : MemLp w₁ 2 (volume.restrict (Ioo (0 : ℝ) D))) (a b : ℝ) (ha : 0 ≤ a) :
    MemLp (riemannP D c₀ w₀' w₁) 2 (volume.restrict (Ioo a b)) :=
  riemannShift_memLp_Ioo hD (riemannBase_memLp hD hw₀' hw₁) a b ha

/-- Interval integrability of `riemannShift` on `a..b` for `a, b ≥ 0`. -/
theorem riemannShift_intervalIntegrable {D c₀ : ℝ} (hD : 0 < D) {base : ℝ → ℝ}
    (hBase : MemLp base 2 (volume.restrict (Ioo (0 : ℝ) (2 * D))))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (riemannShift D c₀ base) volume a b :=
  (intervalIntegrable_of_memLp_Ioo (le_max_of_le_left ha)
    (riemannShift_memLp_Ioo (c₀ := c₀) hD hBase 0 (max a b) le_rfl)).mono_set <|
    (uIcc_of_le (le_max_of_le_left ha)).symm ▸
      uIcc_subset_Icc ⟨ha, le_max_left a b⟩ ⟨hb, le_max_right a b⟩

/-- Interval integrability of `riemannP` on `a..b` for `a, b ≥ 0`. -/
theorem riemannP_intervalIntegrable {D c₀ : ℝ} (hD : 0 < D) {w₀' w₁ : ℝ → ℝ}
    (hw₀' : MemLp w₀' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hw₁ : MemLp w₁ 2 (volume.restrict (Ioo (0 : ℝ) D))) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (riemannP D c₀ w₀' w₁) volume a b :=
  riemannShift_intervalIntegrable hD (riemannBase_memLp hD hw₀' hw₁) ha hb

private lemma riemannP_integral_on_Icc {D c₀ : ℝ} (hD : 0 < D) (w₀' w₁ : ℝ → ℝ)
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) D) :
    (∫ τ in (0 : ℝ)..z, riemannP D c₀ w₀' w₁ τ) =
      ∫ τ in (0 : ℝ)..z, (1 / 2 : ℝ) * (w₁ τ + w₀' τ) :=
  intervalIntegral.integral_congr_ae <| (volume.ae_ne D).mono fun τ hne hτ ↦ by
    have hltD : τ < D := lt_of_le_of_ne ((uIoc_of_le hz.1 ▸ hτ).2.trans hz.2) hne
    rw [riemannP_of_lt (uIoc_of_le hz.1 ▸ hτ).1.le (hltD.trans (by linarith)), riemannBase_apply,
      ite_eq_left hltD]

private lemma riemannBase_integral_right_on {D : ℝ} (w₀' w₁ : ℝ → ℝ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) D) :
    (∫ τ in D..(2 * D - x), riemannBase D w₀' w₁ τ) =
      -∫ y in x..D, (1 / 2 : ℝ) * (w₁ y - w₀' y) := by
  have hCong : (∫ τ in D..(2 * D - x), riemannBase D w₀' w₁ τ) =
      ∫ τ in D..(2 * D - x), -(1 / 2 : ℝ) * (w₁ (2 * D - τ) - w₀' (2 * D - τ)) :=
    intervalIntegral.integral_congr_ae <| .of_forall fun τ hτ ↦ by
      rw [uIoc_of_le (by linarith [hx.2])] at hτ
      rw [riemannBase_apply, ite_eq_right (not_lt.mpr hτ.1.le)]
  have hS := intervalIntegral.integral_comp_sub_left
    (f := fun y ↦ -(1 / 2 : ℝ) * (w₁ y - w₀' y)) (a := D) (b := 2 * D - x) (2 * D)
  rw [show 2 * D - (2 * D - x) = x by ring, show 2 * D - D = D by ring] at hS
  rw [hCong, hS, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Exact `L²(0, 2D)` energy identity `∫ 0..(2D), P₀² = (1/2) (∫ w₀'² + ∫ w₁²)`. -/
theorem riemannP_integral_base {D : ℝ} (hD : 0 < D) {w₀' w₁ : ℝ → ℝ}
    (hw₀' : MemLp w₀' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hw₁ : MemLp w₁ 2 (volume.restrict (Ioo (0 : ℝ) D))) :
    (∫ τ in (0 : ℝ)..(2 * D), riemannBase D w₀' w₁ τ ^ 2) =
      (1 / 2) * ((∫ y in (0 : ℝ)..D, w₀' y ^ 2) + ∫ y in (0 : ℝ)..D, w₁ y ^ 2) := by
  have hInt02 := sq_intervalIntegrable_of_memLp_Ioo (by linarith : (0 : ℝ) ≤ 2 * D)
    (riemannBase_memLp hD hw₀' hw₁)
  have hDmem : D ∈ uIcc (0 : ℝ) (2 * D) :=
    (uIcc_of_le (by linarith : (0 : ℝ) ≤ 2 * D)).symm ▸ ⟨hD.le, by linarith⟩
  have hLeft : (∫ τ in (0 : ℝ)..D, riemannBase D w₀' w₁ τ ^ 2) =
      ∫ τ in (0 : ℝ)..D, ((1 / 2 : ℝ) * (w₁ τ + w₀' τ)) ^ 2 :=
    intervalIntegral.integral_congr_ae <| (volume.ae_ne D).mono fun τ hne hτ ↦ by
      rw [riemannBase_apply, ite_eq_left (lt_of_le_of_ne (uIoc_of_le hD.le ▸ hτ).2 hne)]
  have hRight : (∫ τ in D..(2 * D), riemannBase D w₀' w₁ τ ^ 2) =
      ∫ y in (0 : ℝ)..D, ((1 / 2 : ℝ) * (w₁ y - w₀' y)) ^ 2 := by
    have hC : (∫ τ in D..(2 * D), riemannBase D w₀' w₁ τ ^ 2) =
        ∫ τ in D..(2 * D), (-(1 / 2 : ℝ) * (w₁ (2 * D - τ) - w₀' (2 * D - τ))) ^ 2 :=
      intervalIntegral.integral_congr_ae <| .of_forall fun τ hτ ↦ by
        rw [uIoc_of_le (by linarith)] at hτ
        rw [riemannBase_apply, ite_eq_right (not_lt.mpr hτ.1.le)]
    have hS := intervalIntegral.integral_comp_sub_left
      (f := fun y ↦ (-(1 / 2 : ℝ) * (w₁ y - w₀' y)) ^ 2) (a := D) (b := 2 * D) (2 * D)
    rw [sub_self, show 2 * D - D = D by ring] at hS
    exact hC.trans (hS.trans (intervalIntegral.integral_congr fun _ _ ↦ by ring))
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hInt02.mono_set (uIcc_subset_uIcc_left hDmem))
      (hInt02.mono_set (uIcc_subset_uIcc_right hDmem)), hLeft, hRight,
    ← intervalIntegral.integral_add
      (sq_intervalIntegrable_of_memLp_Ioo hD.le ((hw₁.add hw₀').const_mul (1 / 2 : ℝ)) :
        IntervalIntegrable (fun y ↦ ((1 / 2 : ℝ) * (w₁ y + w₀' y)) ^ 2) volume 0 D)
      (sq_intervalIntegrable_of_memLp_Ioo hD.le ((hw₁.sub hw₀').const_mul (1 / 2 : ℝ)) :
        IntervalIntegrable (fun y ↦ ((1 / 2 : ℝ) * (w₁ y - w₀' y)) ^ 2) volume 0 D),
    show (fun y ↦ ((1 / 2 : ℝ) * (w₁ y + w₀' y)) ^ 2 + ((1 / 2 : ℝ) * (w₁ y - w₀' y)) ^ 2) =
      fun y ↦ (1 / 2 : ℝ) * (w₀' y ^ 2 + w₁ y ^ 2) from funext fun _ ↦ by ring,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (sq_intervalIntegrable_of_memLp_Ioo hD.le hw₀')
      (sq_intervalIntegrable_of_memLp_Ioo hD.le hw₁)]

/-- `L²` norm of `riemannP` on `[2kD, 2(k+1)D]`. -/
theorem riemannP_integral_sq_shift {D c₀ : ℝ} (hD : 0 < D) {w₀' w₁ : ℝ → ℝ} (k : ℕ) :
    (∫ τ in ((k : ℝ) * (2 * D))..(((k + 1 : ℕ) : ℝ) * (2 * D)), riemannP D c₀ w₀' w₁ τ ^ 2) =
      (riemannMu c₀ ^ 2) ^ k * ∫ τ in (0 : ℝ)..(2 * D), riemannBase D w₀' w₁ τ ^ 2 := by
  have hSub := intervalIntegral.integral_comp_add_right
    (f := fun τ ↦ riemannP D c₀ w₀' w₁ τ ^ 2) (a := (0 : ℝ)) (b := 2 * D) ((k : ℝ) * (2 * D))
  rw [zero_add, show 2 * D + (k : ℝ) * (2 * D) = ((k + 1 : ℕ) : ℝ) * (2 * D) by push_cast; ring]
    at hSub
  rw [← hSub, show (∫ τ in (0 : ℝ)..(2 * D), riemannP D c₀ w₀' w₁ (τ + (k : ℝ) * (2 * D)) ^ 2) =
      ∫ τ in (0 : ℝ)..(2 * D), (riemannMu c₀ ^ 2) ^ k * riemannBase D w₀' w₁ τ ^ 2 from
    intervalIntegral.integral_congr_ae <| (volume.ae_ne (2 * D)).mono fun τ hne hτ ↦ by
      rw [uIoc_of_le (by linarith)] at hτ
      rw [riemannP_shift_twoD_iter hD w₀' w₁ k hτ.1.le,
        riemannP_of_lt hτ.1.le (lt_of_le_of_ne hτ.2 hne), mul_pow]; ring,
    intervalIntegral.integral_const_mul]

/-- Decaying `L²` window bound for `∫ t..(t + 2D), P²` (`t ≥ 0`). -/
theorem riemannP_integral_sq_window_le {D c₀ : ℝ} (hD : 0 < D) (hc₀ : 0 < c₀)
    {w₀' w₁ : ℝ → ℝ} (hw₀' : MemLp w₀' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hw₁ : MemLp w₁ 2 (volume.restrict (Ioo (0 : ℝ) D))) {t : ℝ} (ht : 0 ≤ t) :
    (∫ τ in t..(t + 2 * D), riemannP D c₀ w₀' w₁ τ ^ 2) ≤
      (1 / 2) * ((∫ y in (0 : ℝ)..D, w₀' y ^ 2) + ∫ y in (0 : ℝ)..D, w₁ y ^ 2) *
        (riemannMu c₀ ^ 2) ^ Int.toNat ⌊t / (2 * D)⌋ := by
  have h2D : 0 < 2 * D := by linarith
  set n : ℕ := Int.toNat ⌊t / (2 * D)⌋
  have hneq : (n : ℝ) = (⌊t / (2 * D)⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (div_nonneg ht h2D.le))
  have htn1 : (n : ℝ) * (2 * D) ≤ t := (le_div_iff₀ h2D).mp (hneq.symm ▸ Int.floor_le _)
  have htn2 : t < ((n : ℝ) + 1) * (2 * D) := (div_lt_iff₀ h2D).mp (hneq ▸ Int.lt_floor_add_one _)
  have hn2_le : (n : ℝ) * (2 * D) ≤ ((n + 2 : ℕ) : ℝ) * (2 * D) := by push_cast; linarith
  have hIntBig := sq_intervalIntegrable_of_memLp_Ioo hn2_le <|
    riemannP_memLp_Ioo (c₀ := c₀) hD hw₀' hw₁ _ _ (mul_nonneg (Nat.cast_nonneg n) h2D.le)
  have hIntW := hIntBig.mono_set (by
    rw [uIcc_of_le (by linarith : t ≤ t + 2 * D), uIcc_of_le hn2_le]
    exact Icc_subset_Icc htn1 (by push_cast; linarith))
  have hMidW : ((n + 1 : ℕ) : ℝ) * (2 * D) ∈ uIcc t (t + 2 * D) := by
    rw [uIcc_of_le (by linarith)]; push_cast; exact ⟨htn2.le, by linarith⟩
  have hMidB : ((n + 1 : ℕ) : ℝ) * (2 * D) ∈
      uIcc ((n : ℝ) * (2 * D)) (((n + 2 : ℕ) : ℝ) * (2 * D)) := by
    rw [uIcc_of_le hn2_le]; push_cast; constructor <;> linarith
  have hShiftB : (∫ τ in (((n + 1 : ℕ) : ℝ) * (2 * D))..(t + 2 * D), riemannP D c₀ w₀' w₁ τ ^ 2) =
      riemannMu c₀ ^ 2 * ∫ τ in ((n : ℝ) * (2 * D))..t, riemannP D c₀ w₀' w₁ τ ^ 2 := by
    have hC := intervalIntegral.integral_comp_add_right
      (f := fun τ ↦ riemannP D c₀ w₀' w₁ τ ^ 2) (a := (n : ℝ) * (2 * D)) (b := t) (2 * D)
    rw [show (n : ℝ) * (2 * D) + 2 * D = ((n + 1 : ℕ) : ℝ) * (2 * D) by push_cast; ring] at hC
    rw [← hC, show (∫ τ in ((n : ℝ) * (2 * D))..t, riemannP D c₀ w₀' w₁ (τ + 2 * D) ^ 2) =
        ∫ τ in ((n : ℝ) * (2 * D))..t, riemannMu c₀ ^ 2 * riemannP D c₀ w₀' w₁ τ ^ 2 from
      intervalIntegral.integral_congr_ae <| .of_forall fun τ hτ ↦ by
        rw [riemannP_shift_twoD hD w₀' w₁ ((mul_nonneg (Nat.cast_nonneg n) h2D.le).trans
          (uIoc_of_le htn1 ▸ hτ).1.le), mul_pow], intervalIntegral.integral_const_mul]
  have hBLe := (hShiftB ▸ mul_le_mul_of_nonneg_right (show riemannMu c₀ ^ 2 ≤ 1 by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _)
        (abs_riemannMu_lt_one hc₀).le 2).trans_eq (by norm_num))
    (intervalIntegral.integral_nonneg htn1 fun _ _ ↦ sq_nonneg _)).trans_eq (one_mul _)
  have htMem : t ∈ uIcc ((n : ℝ) * (2 * D)) (((n + 1 : ℕ) : ℝ) * (2 * D)) := by
    rw [uIcc_of_le (by push_cast; linarith)]; push_cast; exact ⟨htn1, htn2.le⟩
  have h1 : (∫ τ in t..(t + 2 * D), riemannP D c₀ w₀' w₁ τ ^ 2) ≤
      ∫ τ in ((n : ℝ) * (2 * D))..(((n + 1 : ℕ) : ℝ) * (2 * D)), riemannP D c₀ w₀' w₁ τ ^ 2 := by
    linarith [intervalIntegral.integral_add_adjacent_intervals
        (hIntW.mono_set (uIcc_subset_uIcc_left hMidW))
        (hIntW.mono_set (uIcc_subset_uIcc_right hMidW)),
      intervalIntegral.integral_add_adjacent_intervals
        ((hIntBig.mono_set (uIcc_subset_uIcc_left hMidB)).mono_set (uIcc_subset_uIcc_left htMem))
        ((hIntBig.mono_set (uIcc_subset_uIcc_left hMidB)).mono_set (uIcc_subset_uIcc_right htMem))]
  rw [riemannP_integral_sq_shift hD n, riemannP_integral_base hD hw₀' hw₁] at h1; linarith

/-- Exponential decay bound `(μ²)^⌊t/(2D)⌋ ≤ μ⁻² exp(-ρ t)` when `ρ ≤ -log(μ²) / (2D)`. -/
theorem riemannMu_pow_exp_le {D c₀ ρ : ℝ} (hD : 0 < D) (hc₀ : 0 < c₀) (hc1 : c₀ ≠ 1)
    (hρ : ρ ≤ -Real.log (riemannMu c₀ ^ 2) / (2 * D)) {t : ℝ} (ht : 0 ≤ t) :
    (riemannMu c₀ ^ 2) ^ Int.toNat ⌊t / (2 * D)⌋ ≤
      (1 / riemannMu c₀ ^ 2) * Real.exp (-ρ * t) := by
  set μ := riemannMu c₀
  have hμ_lt : μ ^ 2 < 1 :=
    (sq_abs μ).symm ▸ pow_lt_one₀ (abs_nonneg μ) (abs_riemannMu_lt_one hc₀) (by decide)
  have hμ_pos : 0 < μ ^ 2 := sq_pos_of_ne_zero fun h0 ↦
    hc1 (sub_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right (by linarith)))
  set n : ℕ := Int.toNat ⌊t / (2 * D)⌋
  have hnt : t / (2 * D) - 1 < (n : ℝ) := by
    have : (n : ℝ) = (⌊t / (2 * D)⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (div_nonneg ht (by linarith)))
    rw [this]; linarith [Int.lt_floor_add_one (t / (2 * D))]
  have hlog : Real.log (μ ^ 2) < 0 := Real.log_neg hμ_pos hμ_lt
  rw [show (μ ^ 2) ^ n = Real.exp ((n : ℝ) * Real.log (μ ^ 2)) from by
      rw [← Real.rpow_natCast (μ ^ 2) n, Real.rpow_def_of_pos hμ_pos, mul_comm],
    show 1 / μ ^ 2 = Real.exp (-Real.log (μ ^ 2)) from by
      rw [Real.exp_neg, Real.exp_log hμ_pos, one_div], ← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonpos_right hnt.le hlog.le, mul_le_mul_of_nonneg_right hρ ht,
    show t * ((-Real.log (μ ^ 2)) / (2 * D)) = -(t / (2 * D) * Real.log (μ ^ 2)) by ring]

/-- Spatial `L²(0, D)` bound for `P(t + y) ± P(t + 2D - y)` (`t ≥ 0`). -/
theorem intervalIntegral_sq_le_add_twoD {D c₀ : ℝ} (hD : 0 < D) (hc₀ : 0 < c₀)
    {w₀' w₁ : ℝ → ℝ} (hw₀' : MemLp w₀' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hw₁ : MemLp w₁ 2 (volume.restrict (Ioo (0 : ℝ) D))) {t : ℝ} (ht : 0 ≤ t) :
    (∫ y in (0 : ℝ)..D, (riemannP D c₀ w₀' w₁ (t + y) +
        riemannP D c₀ w₀' w₁ (t + 2 * D - y)) ^ 2) +
      (∫ y in (0 : ℝ)..D, (riemannP D c₀ w₀' w₁ (t + y) -
        riemannP D c₀ w₀' w₁ (t + 2 * D - y)) ^ 2) ≤
      ((∫ y in (0 : ℝ)..D, w₀' y ^ 2) + ∫ y in (0 : ℝ)..D, w₁ y ^ 2) *
        (riemannMu c₀ ^ 2) ^ Int.toNat ⌊t / (2 * D)⌋ := by
  set P := riemannP D c₀ w₀' w₁
  have hPaddM : MemLp (fun y ↦ P (t + y)) 2 (volume.restrict (Ioo (0 : ℝ) D)) :=
    (riemannP_memLp_Ioo (c₀ := c₀) hD hw₀' hw₁ t (t + D) ht).comp_measurePreserving
      (by simpa [add_zero] using measurePreserving_add_left_restrict (d := t) (a := 0) (b := D))
  have hPsubM : MemLp (fun y ↦ P (t + 2 * D - y)) 2 (volume.restrict (Ioo (0 : ℝ) D)) :=
    (riemannP_memLp_Ioo (c₀ := c₀) hD hw₀' hw₁ (t + D) (t + 2 * D)
      (by linarith)).comp_measurePreserving
      (by simpa [sub_self, show t + 2 * D - (t + D) = D by ring] using
        measurePreserving_sub_left_restrict (c := t + 2 * D) (a := t + D) (b := t + 2 * D))
  have hSum : (∫ y in (0 : ℝ)..D, (P (t + y) + P (t + 2 * D - y)) ^ 2) +
      (∫ y in (0 : ℝ)..D, (P (t + y) - P (t + 2 * D - y)) ^ 2) =
      2 * ((∫ y in (0 : ℝ)..D, P (t + y) ^ 2) + ∫ y in (0 : ℝ)..D, P (t + 2 * D - y) ^ 2) := by
    rw [← intervalIntegral.integral_add
        (sq_intervalIntegrable_of_memLp_Ioo hD.le (hPaddM.add hPsubM) :
          IntervalIntegrable (fun y ↦ (P (t + y) + P (t + 2 * D - y)) ^ 2) volume 0 D)
        (sq_intervalIntegrable_of_memLp_Ioo hD.le (hPaddM.sub hPsubM) :
          IntervalIntegrable (fun y ↦ (P (t + y) - P (t + 2 * D - y)) ^ 2) volume 0 D),
      ← intervalIntegral.integral_add (sq_intervalIntegrable_of_memLp_Ioo hD.le hPaddM)
        (sq_intervalIntegrable_of_memLp_Ioo hD.le hPsubM), ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hWin := sq_intervalIntegrable_of_memLp_Ioo (by linarith : t ≤ t + 2 * D)
    (riemannP_memLp_Ioo (c₀ := c₀) hD hw₀' hw₁ t (t + 2 * D) ht)
  have hMid : t + D ∈ uIcc t (t + 2 * D) :=
    (uIcc_of_le (by linarith : t ≤ t + 2 * D)).symm ▸ ⟨by linarith, by linarith⟩
  rw [hSum, show (∫ y in (0 : ℝ)..D, P (t + y) ^ 2) = ∫ τ in t..(t + D), P τ ^ 2 from by
      simpa [zero_add, add_comm t D] using
        intervalIntegral.integral_comp_add_left (f := fun τ ↦ P τ ^ 2) (a := 0) (b := D) t,
    show (∫ y in (0 : ℝ)..D, P (t + 2 * D - y) ^ 2) = ∫ τ in (t + D)..(t + 2 * D), P τ ^ 2 from by
      simpa [sub_zero, show t + 2 * D - D = t + D by ring] using
        intervalIntegral.integral_comp_sub_left
          (f := fun τ ↦ P τ ^ 2) (a := 0) (b := D) (t + 2 * D),
    intervalIntegral.integral_add_adjacent_intervals
      (hWin.mono_set (uIcc_subset_uIcc_left hMid)) (hWin.mono_set (uIcc_subset_uIcc_right hMid))]
  linarith [riemannP_integral_sq_window_le hD hc₀ hw₀' hw₁ ht]

/-- Integral recurrence for `∫ 0..t, P - ∫ 0..(t + 2D), P` using `P(τ + 2D) = μ P(τ)`. -/
theorem riemannP_integral_base_sub_add_twoD {D c₀ : ℝ} (hD : 0 < D) (_hc₀ : 0 < c₀)
    {w₀' w₁ : ℝ → ℝ} (hw₀' : MemLp w₀' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hw₁ : MemLp w₁ 2 (volume.restrict (Ioo (0 : ℝ) D))) {t : ℝ} (ht : 0 ≤ t) :
    (∫ τ in (0 : ℝ)..t, riemannP D c₀ w₀' w₁ τ) -
        (∫ τ in (0 : ℝ)..(t + 2 * D), riemannP D c₀ w₀' w₁ τ) =
      (2 / (c₀ + 1)) * (∫ τ in (0 : ℝ)..t, riemannP D c₀ w₀' w₁ τ) -
        ∫ τ in (0 : ℝ)..(2 * D), riemannBase D w₀' w₁ τ := by
  have h2D : 0 < 2 * D := by linarith
  have hShift : (∫ τ in (2 * D)..(t + 2 * D), riemannP D c₀ w₀' w₁ τ) =
      riemannMu c₀ * ∫ τ in (0 : ℝ)..t, riemannP D c₀ w₀' w₁ τ := by
    have hC := intervalIntegral.integral_comp_add_right
      (f := riemannP D c₀ w₀' w₁) (a := (0 : ℝ)) (b := t) (2 * D)
    rw [zero_add] at hC
    rw [← hC, show (∫ τ in (0 : ℝ)..t, riemannP D c₀ w₀' w₁ (τ + 2 * D)) =
        ∫ τ in (0 : ℝ)..t, riemannMu c₀ * riemannP D c₀ w₀' w₁ τ from
      intervalIntegral.integral_congr_ae <| .of_forall fun τ hτ ↦
        riemannP_shift_twoD hD w₀' w₁ (uIoc_of_le ht ▸ hτ).1.le,
      intervalIntegral.integral_const_mul]
  have hBaseEq : (∫ τ in (0 : ℝ)..(2 * D), riemannP D c₀ w₀' w₁ τ) =
      ∫ τ in (0 : ℝ)..(2 * D), riemannBase D w₀' w₁ τ :=
    intervalIntegral.integral_congr_ae <| (volume.ae_ne (2 * D)).mono fun τ hne hτ ↦
      riemannP_of_lt (uIoc_of_le h2D.le ▸ hτ).1.le (lt_of_le_of_ne (uIoc_of_le h2D.le ▸ hτ).2 hne)
  have hMu : 1 - riemannMu c₀ = 2 / (c₀ + 1) := by
    rw [riemannMu_apply]; field_simp [show c₀ + 1 ≠ 0 by linarith]; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (riemannP_intervalIntegrable (c₀ := c₀) hD hw₀' hw₁ le_rfl h2D.le)
      (riemannP_intervalIntegrable (c₀ := c₀) hD hw₀' hw₁ h2D.le (by linarith : 0 ≤ t + 2 * D)),
    hShift, hBaseEq, ← hMu]; ring

/-- Integral cancellation `∫ 0..(2D), P₀ = ∫ 0..D, w₀'`. -/
theorem riemannBase_integral_full {D : ℝ} (hD : 0 < D) {w₀' w₁ : ℝ → ℝ}
    (hw₀' : MemLp w₀' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hw₁ : MemLp w₁ 2 (volume.restrict (Ioo (0 : ℝ) D))) :
    (∫ τ in (0 : ℝ)..(2 * D), riemannBase D w₀' w₁ τ) = ∫ y in (0 : ℝ)..D, w₀' y := by
  have hw0 := intervalIntegrable_of_memLp_Ioo hD.le hw₀'
  have hw1 := intervalIntegrable_of_memLp_Ioo hD.le hw₁
  have hBase := intervalIntegrable_of_memLp_Ioo (by linarith : (0 : ℝ) ≤ 2 * D)
    (riemannBase_memLp hD hw₀' hw₁)
  have hDmem : D ∈ uIcc (0 : ℝ) (2 * D) :=
    (uIcc_of_le (by linarith : (0 : ℝ) ≤ 2 * D)).symm ▸ ⟨hD.le, by linarith⟩
  have hLeft : (∫ τ in (0 : ℝ)..D, riemannBase D w₀' w₁ τ) =
      ∫ y in (0 : ℝ)..D, (1 / 2 : ℝ) * (w₁ y + w₀' y) :=
    intervalIntegral.integral_congr_ae <| (volume.ae_ne D).mono fun τ hne hτ ↦ by
      rw [riemannBase_apply, ite_eq_left (lt_of_le_of_ne (uIoc_of_le hD.le ▸ hτ).2 hne)]
  have hRight := riemannBase_integral_right_on w₀' w₁ (left_mem_Icc.mpr hD.le)
  rw [sub_zero] at hRight
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hBase.mono_set (uIcc_subset_uIcc_left hDmem))
      (hBase.mono_set (uIcc_subset_uIcc_right hDmem)), hLeft, hRight, ← sub_eq_add_neg,
    ← intervalIntegral.integral_sub ((hw1.add hw0).const_mul (1 / 2 : ℝ))
      ((hw1.sub hw0).const_mul (1 / 2 : ℝ))]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Recovers `w₀(x)` from `∫ 0..x, P - ∫ 0..(2D - x), P` (`x ∈ [0, D]`). -/
theorem riemannP_zero_diff_eq {D c₀ : ℝ} (hD : 0 < D) {w₀_rep w₀' w₁ : ℝ → ℝ}
    (hw₀_ftc : ∀ x ∈ Icc (0 : ℝ) D, w₀_rep x - w₀_rep 0 = ∫ y in (0 : ℝ)..x, w₀' y)
    (hw₀_rep_D : w₀_rep D = 0)
    (hw₀' : MemLp w₀' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hw₁ : MemLp w₁ 2 (volume.restrict (Ioo (0 : ℝ) D))) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) D) :
    (∫ τ in (0 : ℝ)..x, riemannP D c₀ w₀' w₁ τ) -
        ∫ τ in (0 : ℝ)..(2 * D - x), riemannP D c₀ w₀' w₁ τ = w₀_rep x := by
  have hInt02 := riemannP_intervalIntegrable (c₀ := c₀) hD hw₀' hw₁
    le_rfl (by linarith [hx.2] : 0 ≤ 2 * D - x)
  have hDmem : D ∈ uIcc (0 : ℝ) (2 * D - x) :=
    (uIcc_of_le (by linarith [hx.2] : (0 : ℝ) ≤ 2 * D - x)).symm ▸ ⟨hD.le, by linarith [hx.2]⟩
  have h2 : (∫ τ in (0 : ℝ)..(2 * D - x), riemannP D c₀ w₀' w₁ τ) =
      (∫ τ in (0 : ℝ)..D, (1 / 2 : ℝ) * (w₁ τ + w₀' τ)) -
        ∫ y in x..D, (1 / 2 : ℝ) * (w₁ y - w₀' y) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hInt02.mono_set (uIcc_subset_uIcc_left hDmem))
        (hInt02.mono_set (uIcc_subset_uIcc_right hDmem)),
      riemannP_integral_on_Icc hD w₀' w₁ (right_mem_Icc.mpr hD.le),
      show (∫ τ in D..(2 * D - x), riemannP D c₀ w₀' w₁ τ) =
        ∫ τ in D..(2 * D - x), riemannBase D w₀' w₁ τ from
        intervalIntegral.integral_congr_ae <| (volume.ae_ne (2 * D)).mono fun τ hne hτ ↦
          riemannP_of_lt (hD.le.trans (uIoc_of_le (by linarith [hx.2] : D ≤ 2 * D - x) ▸ hτ).1.le)
            (lt_of_le_of_ne
              ((uIoc_of_le (by linarith [hx.2] : D ≤ 2 * D - x) ▸ hτ).2.trans (by linarith [hx.1]))
              hne), riemannBase_integral_right_on w₀' w₁ hx]; ring
  have hxmem : x ∈ uIcc (0 : ℝ) D := (uIcc_of_le hD.le).symm ▸ hx
  have hInt0 := intervalIntegrable_of_memLp_Ioo hD.le hw₀'
  have hSubU : uIcc x D ⊆ uIcc 0 D :=
    (uIcc_of_le hx.2).symm ▸ (uIcc_of_le hD.le).symm ▸ Icc_subset_Icc_left hx.1
  have hI := ((intervalIntegrable_of_memLp_Ioo hD.le hw₁).add hInt0).const_mul (1 / 2 : ℝ)
  have hSub2 : (∫ y in x..D, (1 / 2 : ℝ) * (w₁ y + w₀' y)) -
      (∫ y in x..D, (1 / 2 : ℝ) * (w₁ y - w₀' y)) = ∫ y in x..D, w₀' y := by
    rw [← intervalIntegral.integral_sub (hI.mono_set hSubU)
      ((((intervalIntegrable_of_memLp_Ioo hD.le hw₁).sub hInt0).const_mul (1 / 2 : ℝ)).mono_set
        hSubU)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [riemannP_integral_on_Icc hD w₀' w₁ hx, h2]
  linarith [hw₀_ftc x hx, hw₀_ftc D (right_mem_Icc.mpr hD.le), hw₀_rep_D,
    intervalIntegral.integral_add_adjacent_intervals
      (hI.mono_set (uIcc_subset_uIcc_left hxmem)) (hI.mono_set (uIcc_subset_uIcc_right hxmem)),
    intervalIntegral.integral_add_adjacent_intervals
      (hInt0.mono_set (uIcc_subset_uIcc_left hxmem))
      (hInt0.mono_set (uIcc_subset_uIcc_right hxmem))]

/-! ### Characteristic Wave Profile `invWaveJ` and Backstepping Algebraic Equivalence -/

/-- Differential combinations `γ'(x) ∓ λ γ(x)` of the backstepping kernel. -/
theorem gamma_deriv_pm_lam_mul {D c₀ KBar x : ℝ} (hc1 : c₀ ≠ 1) :
    (deriv (backsteppingGamma D c₀ KBar) x - (-D * KBar) * backsteppingGamma D c₀ KBar x =
      -(-D * KBar) * (1 + c₀) * backsteppingGamma D c₀ KBar 0 * Real.exp (-(-D * KBar) * x)) ∧
    (deriv (backsteppingGamma D c₀ KBar) x + (-D * KBar) * backsteppingGamma D c₀ KBar x =
      (-D * KBar) * (1 - c₀) * backsteppingGamma D c₀ KBar 0 * Real.exp ((-D * KBar) * x)) := by
  have h1c : 1 - c₀ ≠ 0 := sub_ne_zero.mpr hc1.symm
  rw [deriv_backsteppingGamma, backsteppingGamma_apply, backsteppingGamma_apply,
    backsteppingR_apply]; simp only [mul_zero, Real.exp_zero]
  have h1 : 1 + (1 + c₀) / (1 - c₀) * 1 = 2 / (1 - c₀) := by field_simp [h1c]; ring
  constructor <;> rw [h1] <;> field_simp [h1c] <;> ring

private lemma one_sub_sq_ne_zero {c₀ : ℝ} (hc₀ : 0 < c₀) (hc1 : c₀ ≠ 1) : 1 - c₀ ^ 2 ≠ 0 := by
  rw [show 1 - c₀ ^ 2 = (1 - c₀) * (1 + c₀) by ring]
  exact mul_ne_zero (sub_ne_zero.mpr hc1.symm) (by linarith)

/-- Coupled backward-forward characteristic wave $J(s)$ on $(-D, \infty)$. -/
def invWaveJ (D c₀ KBar Z₀ : ℝ) (w₀' w₁ : ℝ → ℝ) (s : ℝ) : ℝ :=
  let lam := -D * KBar; let γ0 := backsteppingGamma D c₀ KBar 0
  if 0 ≤ s then (2 / (c₀ + 1)) * riemannP D c₀ w₀' w₁ s - lam * γ0 * Z₀ * Real.exp (-lam * s)
  else (w₁ (-s) - w₀' (-s)) / (1 - c₀) - lam * γ0 * Z₀ * Real.exp (-lam * s)
theorem invWaveJ_def (D c₀ KBar Z₀ : ℝ) (w₀' w₁ : ℝ → ℝ) :
    invWaveJ D c₀ KBar Z₀ w₀' w₁ = fun s ↦ if 0 ≤ s then
        (2 / (c₀ + 1)) * riemannP D c₀ w₀' w₁ s -
          (-D * KBar) * backsteppingGamma D c₀ KBar 0 * Z₀ * Real.exp (-(-D * KBar) * s)
      else (w₁ (-s) - w₀' (-s)) / (1 - c₀) -
          (-D * KBar) * backsteppingGamma D c₀ KBar 0 * Z₀ * Real.exp (-(-D * KBar) * s) := by rfl

/-- Evaluation of `invWaveJ` on `s ≥ 0`. -/
theorem invWaveJ_nonneg {D c₀ KBar Z₀ : ℝ} {w₀' w₁ : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s) :
    invWaveJ D c₀ KBar Z₀ w₀' w₁ s = (2 / (c₀ + 1)) * riemannP D c₀ w₀' w₁ s -
      (-D * KBar) * backsteppingGamma D c₀ KBar 0 * Z₀ * Real.exp (-(-D * KBar) * s) := by
  rw [invWaveJ_def]; exact ite_eq_left hs

/-- Evaluation of `invWaveJ` on `s < 0`. -/
theorem invWaveJ_neg {D c₀ KBar Z₀ : ℝ} {w₀' w₁ : ℝ → ℝ} {s : ℝ} (hs : s < 0) :
    invWaveJ D c₀ KBar Z₀ w₀' w₁ s = (w₁ (-s) - w₀' (-s)) / (1 - c₀) -
      (-D * KBar) * backsteppingGamma D c₀ KBar 0 * Z₀ * Real.exp (-(-D * KBar) * s) := by
  rw [invWaveJ_def]; exact ite_eq_right (not_le.mpr hs)

/-- Recovers `J(t + x)` from the target Riemann invariant `(P, Z)` (`x ≥ 0`, `t ≥ 0`). -/
theorem invWaveJ_add_eq_target_plus {D c₀ KBar Z₀ : ℝ}
    (hc₀ : 0 < c₀) (hc1 : c₀ ≠ 1) (w₀' w₁ : ℝ → ℝ) {x t : ℝ} (hx0 : 0 ≤ x) (ht : 0 ≤ t) :
    invWaveJ D c₀ KBar Z₀ w₀' w₁ (t + x) =
      (((riemannP D c₀ w₀' w₁ (t + x) - riemannP D c₀ w₀' w₁ (t + 2 * D - x) -
          (-D * KBar) * backsteppingGamma D c₀ KBar x * (Z₀ * Real.exp (-(-D * KBar) * t))) -
        c₀ * (riemannP D c₀ w₀' w₁ (t + x) + riemannP D c₀ w₀' w₁ (t + 2 * D - x) +
          deriv (backsteppingGamma D c₀ KBar) x * (Z₀ * Real.exp (-(-D * KBar) * t)))) +
       ((riemannP D c₀ w₀' w₁ (t + x) + riemannP D c₀ w₀' w₁ (t + 2 * D - x) +
          deriv (backsteppingGamma D c₀ KBar) x * (Z₀ * Real.exp (-(-D * KBar) * t))) -
        c₀ * (riemannP D c₀ w₀' w₁ (t + x) - riemannP D c₀ w₀' w₁ (t + 2 * D - x) -
          (-D * KBar) * backsteppingGamma D c₀ KBar x * (Z₀ * Real.exp (-(-D * KBar) * t))))) /
      (1 - c₀ ^ 2) := by
  set lam := -D * KBar; have h1c : 1 - c₀ ≠ 0 := sub_ne_zero.mpr hc1.symm
  have h1pc : 1 + c₀ ≠ 0 := by linarith
  have h1c2 := one_sub_sq_ne_zero hc₀ hc1
  rw [invWaveJ_nonneg (add_nonneg ht hx0)]
  set P1 := riemannP D c₀ w₀' w₁ (t + x); set P2 := riemannP D c₀ w₀' w₁ (t + 2 * D - x)
  rw [show (((P1 - P2 - lam * backsteppingGamma D c₀ KBar x * (Z₀ * Real.exp (-lam * t))) -
        c₀ * (P1 + P2 + deriv (backsteppingGamma D c₀ KBar) x * (Z₀ * Real.exp (-lam * t)))) +
      ((P1 + P2 + deriv (backsteppingGamma D c₀ KBar) x * (Z₀ * Real.exp (-lam * t))) -
        c₀ * (P1 - P2 - lam * backsteppingGamma D c₀ KBar x * (Z₀ * Real.exp (-lam * t))))) /
      (1 - c₀ ^ 2) = (2 / (c₀ + 1)) * P1 + (deriv (backsteppingGamma D c₀ KBar) x -
        lam * backsteppingGamma D c₀ KBar x) * (Z₀ * Real.exp (-lam * t)) / (1 + c₀) from by
      field_simp [h1c, h1pc, h1c2]; ring,
    (gamma_deriv_pm_lam_mul hc1).1, show Real.exp (-lam * (t + x)) =
      Real.exp (-lam * x) * Real.exp (-lam * t) from by rw [← Real.exp_add]; congr 1; ring]
  dsimp only [lam]; field_simp [h1pc]; ring

/-- Recovers `J(t - x)` from the target Riemann invariant `(P, Z)` (`x ≤ D`, `t ≥ 0`). -/
theorem invWaveJ_sub_eq_target_minus {D c₀ KBar Z₀ : ℝ} (hD : 0 < D)
    (hc₀ : 0 < c₀) (hc1 : c₀ ≠ 1) (w₀' w₁ : ℝ → ℝ) {x t : ℝ} (hxD : x ≤ D) (ht : 0 ≤ t) :
    invWaveJ D c₀ KBar Z₀ w₀' w₁ (t - x) =
      (((riemannP D c₀ w₀' w₁ (t + x) - riemannP D c₀ w₀' w₁ (t + 2 * D - x) -
          (-D * KBar) * backsteppingGamma D c₀ KBar x * (Z₀ * Real.exp (-(-D * KBar) * t))) -
        c₀ * (riemannP D c₀ w₀' w₁ (t + x) + riemannP D c₀ w₀' w₁ (t + 2 * D - x) +
          deriv (backsteppingGamma D c₀ KBar) x * (Z₀ * Real.exp (-(-D * KBar) * t)))) -
       ((riemannP D c₀ w₀' w₁ (t + x) + riemannP D c₀ w₀' w₁ (t + 2 * D - x) +
          deriv (backsteppingGamma D c₀ KBar) x * (Z₀ * Real.exp (-(-D * KBar) * t))) -
        c₀ * (riemannP D c₀ w₀' w₁ (t + x) - riemannP D c₀ w₀' w₁ (t + 2 * D - x) -
          (-D * KBar) * backsteppingGamma D c₀ KBar x * (Z₀ * Real.exp (-(-D * KBar) * t))))) /
      (1 - c₀ ^ 2) := by
  set lam := -D * KBar; have h1c : 1 - c₀ ≠ 0 := sub_ne_zero.mpr hc1.symm
  have h1pc : 1 + c₀ ≠ 0 := by linarith
  have h1c2 := one_sub_sq_ne_zero hc₀ hc1
  set P1 := riemannP D c₀ w₀' w₁ (t + x); set P2 := riemannP D c₀ w₀' w₁ (t + 2 * D - x)
  rw [show (((P1 - P2 - lam * backsteppingGamma D c₀ KBar x * (Z₀ * Real.exp (-lam * t))) -
        c₀ * (P1 + P2 + deriv (backsteppingGamma D c₀ KBar) x * (Z₀ * Real.exp (-lam * t)))) -
      ((P1 + P2 + deriv (backsteppingGamma D c₀ KBar) x * (Z₀ * Real.exp (-lam * t))) -
        c₀ * (P1 - P2 - lam * backsteppingGamma D c₀ KBar x * (Z₀ * Real.exp (-lam * t))))) /
      (1 - c₀ ^ 2) = (-2 * P2 - (deriv (backsteppingGamma D c₀ KBar) x +
        lam * backsteppingGamma D c₀ KBar x) * (Z₀ * Real.exp (-lam * t))) / (1 - c₀) from by
      field_simp [h1c, h1pc, h1c2]; ring,
    sub_div, (gamma_deriv_pm_lam_mul hc1).2]
  dsimp only [lam]
  rw [show (-D * KBar) * (1 - c₀) * backsteppingGamma D c₀ KBar 0 * Real.exp (-D * KBar * x) *
        (Z₀ * Real.exp (-(-D * KBar) * t)) / (1 - c₀) =
      (-D * KBar) * backsteppingGamma D c₀ KBar 0 * Z₀ *
        (Real.exp (-D * KBar * x) * Real.exp (-(-D * KBar) * t)) by field_simp [h1c],
    ← Real.exp_add, show -D * KBar * x + -(-D * KBar) * t = -(-D * KBar) * (t - x) by ring]
  rcases le_or_gt 0 (t - x) with htx | htx
  · rw [invWaveJ_nonneg htx, show P2 = riemannMu c₀ * riemannP D c₀ w₀' w₁ (t - x) from
        (riemannP_shift_twoD hD w₀' w₁ htx ▸
          congrArg (riemannP D c₀ w₀' w₁) (by ring : t + 2 * D - x = t - x + 2 * D)),
      riemannMu_apply]; field_simp [h1c, h1pc]; ring
  · rw [invWaveJ_neg htx, show P2 = riemannBase D w₀' w₁ (2 * D - (x - t)) from
        (riemannP_of_lt (D := D) (τ := 2 * D - (x - t)) (by linarith) (by linarith) ▸
          congrArg (riemannP D c₀ w₀' w₁) (by ring : t + 2 * D - x = 2 * D - (x - t))),
      riemannBase_apply, ite_eq_right (not_lt.mpr (by linarith)),
      show 2 * D - (2 * D - (x - t)) = -(t - x) by ring]; field_simp [h1c]

/-- Local `L²(-D, b)` membership of `invWaveJ` for `w₀', w₁ ∈ L²(0, D)`. -/
theorem invWaveJ_memLp_Ioo {D c₀ KBar Z₀ : ℝ} (hD : 0 < D) (_hc1 : c₀ ≠ 1)
    {w₀' w₁ : ℝ → ℝ} (hw₀' : MemLp w₀' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hw₁ : MemLp w₁ 2 (volume.restrict (Ioo (0 : ℝ) D))) (b : ℝ) :
    MemLp (invWaveJ D c₀ KBar Z₀ w₀' w₁) 2 (volume.restrict (Ioo (-D) b)) := by
  let lam := -D * KBar; let γ0 := backsteppingGamma D c₀ KBar 0
  have hExp := memLp_of_continuousOn_bounded measurableSet_Ioo (s := Ioo (-D) b)
    Ioo_subset_Icc_self (by fun_prop : Continuous fun s : ℝ ↦
      lam * γ0 * Z₀ * Real.exp (-lam * s)).continuousOn
  have hNeg : MemLp (fun s ↦ (w₁ (-s) - w₀' (-s)) / (1 - c₀)) 2 (volume.restrict (Ioo (-D) 0)) := by
    simpa [div_eq_mul_inv, sub_zero, zero_sub] using
      ((hw₁.sub hw₀').comp_measurePreserving
        (measurePreserving_sub_left_restrict (c := 0) (a := 0) (b := D))).mul_const (1 - c₀)⁻¹
  let baseJ : ℝ → ℝ := fun s ↦
    if s < 0 then (w₁ (-s) - w₀' (-s)) / (1 - c₀) else (2 / (c₀ + 1)) * riemannP D c₀ w₀' w₁ s
  have hBase : MemLp baseJ 2 (volume.restrict (Ioo (-D) b)) := by
    rcases le_or_gt b 0 with hb0 | hb0
    · exact (hNeg.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hb0) le_rfl)).ae_eq
        ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by simp [baseJ, hs.2.trans_le hb0])
    · exact memLp_piecewise_ite_Ioo hNeg
        ((riemannP_memLp_Ioo hD hw₀' hw₁ 0 b le_rfl).const_mul (2 / (c₀ + 1)))
  refine (hBase.sub hExp).ae_eq (.of_forall fun s ↦ ?_)
  by_cases hs : 0 ≤ s
  · rw [invWaveJ_nonneg hs]; simp [baseJ, not_lt.mpr hs, lam, γ0]
  · rw [invWaveJ_neg (not_le.mp hs)]; simp [baseJ, not_le.mp hs, lam, γ0]

/-- Interval integrability of `invWaveJ` on `a..b` for `a, b ≥ -D`. -/
theorem invWaveJ_intervalIntegrable {D c₀ KBar Z₀ : ℝ} (hD : 0 < D) (hc1 : c₀ ≠ 1)
    {w₀' w₁ : ℝ → ℝ} (hw₀' : MemLp w₀' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hw₁ : MemLp w₁ 2 (volume.restrict (Ioo (0 : ℝ) D))) (a b : ℝ) (ha : -D ≤ a) (hb : -D ≤ b) :
    IntervalIntegrable (invWaveJ D c₀ KBar Z₀ w₀' w₁) volume a b :=
  (intervalIntegrable_of_memLp_Ioo (by linarith [le_max_left a b] : -D ≤ max a b + 1)
    (invWaveJ_memLp_Ioo (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀' hw₁ (max a b + 1))).mono_set <|
    (uIcc_of_le (by linarith [le_max_left a b] : -D ≤ max a b + 1)).symm ▸
      uIcc_subset_Icc ⟨ha, (le_max_left a b).trans (by linarith)⟩
        ⟨hb, (le_max_right a b).trans (by linarith)⟩

/-- Interval integrability of `x ↦ invWaveJ (c + x)` on `a..b` (`c + a, c + b ≥ -D`). -/
theorem invWaveJ_add_left_intervalIntegrable {D c₀ KBar Z₀ : ℝ} (hD : 0 < D) (hc1 : c₀ ≠ 1)
    {w₀' w₁ : ℝ → ℝ} (hw₀' : MemLp w₀' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hw₁ : MemLp w₁ 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (c a b : ℝ) (ha : -D ≤ c + a) (hb : -D ≤ c + b) :
    IntervalIntegrable (fun x ↦ invWaveJ D c₀ KBar Z₀ w₀' w₁ (c + x)) volume a b := by
  simpa [add_sub_cancel_left] using (invWaveJ_intervalIntegrable (Z₀ := Z₀) (KBar := KBar)
    hD hc1 hw₀' hw₁ (c + a) (c + b) ha hb).comp_add_left c

/-- Interval integrability of `x ↦ invWaveJ (c - x)` on `a..b` (`c - a, c - b ≥ -D`). -/
theorem invWaveJ_sub_left_intervalIntegrable {D c₀ KBar Z₀ : ℝ} (hD : 0 < D) (hc1 : c₀ ≠ 1)
    {w₀' w₁ : ℝ → ℝ} (hw₀' : MemLp w₀' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hw₁ : MemLp w₁ 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (c a b : ℝ) (ha : -D ≤ c - a) (hb : -D ≤ c - b) :
    IntervalIntegrable (fun x ↦ invWaveJ D c₀ KBar Z₀ w₀' w₁ (c - x)) volume a b := by
  simpa [sub_sub_cancel] using (invWaveJ_intervalIntegrable (Z₀ := Z₀) (KBar := KBar)
    hD hc1 hw₀' hw₁ (c - a) (c - b) ha hb).comp_sub_left c

/-- Spatial `L²(0, D)` membership of `x ↦ J(t + x)` and `x ↦ J(t - x)` (`t ≥ 0`). -/
theorem invWaveJ_slice_memLp_Ioo {D c₀ KBar Z₀ : ℝ} (hD : 0 < D) (hc1 : c₀ ≠ 1)
    {w₀' w₁ : ℝ → ℝ} (hw₀' : MemLp w₀' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hw₁ : MemLp w₁ 2 (volume.restrict (Ioo (0 : ℝ) D))) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun x ↦ invWaveJ D c₀ KBar Z₀ w₀' w₁ (t + x)) 2 (volume.restrict (Ioo (0 : ℝ) D)) ∧
    MemLp (fun x ↦ invWaveJ D c₀ KBar Z₀ w₀' w₁ (t - x)) 2 (volume.restrict (Ioo (0 : ℝ) D)) :=
  have hBig := invWaveJ_memLp_Ioo (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀' hw₁ (t + D)
  ⟨(hBig.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo (by linarith) le_rfl)
      le_rfl)).comp_measurePreserving (by simpa [add_zero] using
        measurePreserving_add_left_restrict (d := t) (a := 0) (b := D)),
    (hBig.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo (by linarith : -D ≤ t - D)
      (by linarith : t ≤ t + D)) le_rfl)).comp_measurePreserving (by
        simpa [sub_sub_cancel, sub_self] using
          measurePreserving_sub_left_restrict (c := t) (a := t - D) (b := t))⟩

/-- Initial velocity identity `(1/2)(J(y) + J(-y)) = v₀(y)` for `y ∈ (0, D)`. -/
theorem invWaveJ_v_zero_pt {D c₀ KBar Z₀ : ℝ} (hD : 0 < D) (hc₀ : 0 < c₀)
    (hc1 : c₀ ≠ 1) (u₀' v₀ : ℝ → ℝ) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) D) :
    let lam := -D * KBar
    let w₀' := fun x ↦ u₀' x - deriv (backsteppingGamma D c₀ KBar) x * Z₀ + c₀ * v₀ x
    let w₁ := fun x ↦ v₀ x + lam * backsteppingGamma D c₀ KBar x * Z₀ + c₀ * u₀' x
    (1 / 2) * (invWaveJ D c₀ KBar Z₀ w₀' w₁ (0 + y) +
      invWaveJ D c₀ KBar Z₀ w₀' w₁ (0 - y)) = v₀ y := by
  intro lam w₀' w₁; have h1c2 := one_sub_sq_ne_zero hc₀ hc1
  rw [invWaveJ_add_eq_target_plus (D := D) hc₀ hc1 w₀' w₁ hy.1.le le_rfl,
    invWaveJ_sub_eq_target_minus hD hc₀ hc1 w₀' w₁ hy.2.le le_rfl,
    show riemannP D c₀ w₀' w₁ (0 + y) = (1 / 2) * (w₁ y + w₀' y) from by
      rw [zero_add, riemannP_of_lt hy.1.le (hy.2.trans (by linarith)), riemannBase_apply,
        ite_eq_left hy.2],
    show riemannP D c₀ w₀' w₁ (0 + 2 * D - y) = -(1 / 2) * (w₁ y - w₀' y) from by
      rw [zero_add, riemannP_of_lt (by linarith [hy.2]) (by linarith [hy.1]), riemannBase_apply,
        ite_eq_right (not_lt.mpr (by linarith [hy.2])), show 2 * D - (2 * D - y) = y by ring],
    mul_zero, Real.exp_zero, mul_one]
  dsimp only [w₁, w₀', lam]; field_simp [h1c2]; ring

end

end Papers.arxiv_2601_02607
