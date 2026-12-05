module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Reno S. Cantuba, "Sufficient
   Conditions for Strong Natural Boundaries involving Lacunary Sequences", arXiv:2608.17197,
   https://arxiv.org/abs/2608.17197. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17197.Defs
public import Papers.arxiv_2608_17197.CircleMeasure

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Zero Harmonic Density, Weak Regularity Transfer, and Zero-Density Equivalence

Formalizes the sound results of Section 5 of `arXiv:2608.17197`:

* Weak-regularity propagation (`\label{zhdLem}`, `main.tex:226-277`): if `(n_k)` has zero
  harmonic density and `1 : Circle` is a weak regular point of $f(z) = \sum a_k z^{n_k}$, then
  every point `w : Circle` is a weak regular point of $f$
  (`forall_isWeakRegularPoint_of_hasZeroHarmonicDensity`).
* Zero-density equivalence (`main.tex:281`): for strictly increasing `n : ℕ → ℕ`, symmetric set
  density `HasZeroSetDensity n` is equivalent to `HasZeroDensity n`
  (`hasZeroSetDensity_iff_hasZeroDensity`).

## Source correspondence

* `main.tex` (`arXiv:2608.17197`, Section 5 `\label{GapSec}`):
  * `\label{zhdLem}` (`main.tex:226-277`): `forall_isWeakRegularPoint_of_hasZeroHarmonicDensity`.
  * `main.tex:281`: `hasZeroSetDensity_iff_hasZeroDensity`.

## Formalization Notes

See `README.md#formalization-notes` for Section 5 results (`zdLem` and literal `Theorem`)
that are false as stated.
-/

public section

namespace Papers.arxiv_2608_17197

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

/-! ### Arc geometry and Haar translation on the unit circle -/

/-- `1 : Circle` belongs to every nontrivial centered arc `Circle.centeredArc r`. -/
private lemma one_mem_centeredArc {r : ℝ} (hr0 : 0 < r) : (1 : Circle) ∈ Circle.centeredArc r :=
  ⟨0, by simpa using hr0, Circle.exp_zero⟩

/-- Any centered arc `Circle.centeredArc δ` with `0 < δ ≤ π` and `2 * sin (δ / 2) ≤ ε` lies in
`circleArc 1 ε`. -/
private lemma centeredArc_subset_circleArc_one {δ ε : ℝ} (hδ0 : 0 < δ) (hδpi : δ ≤ Real.pi)
    (hsin : 2 * Real.sin (δ / 2) ≤ ε) :
    Circle.centeredArc δ ⊆ circleArc 1 ε := by
  intro u hu
  rw [← circleArc_one_eq_centeredArc hδ0 hδpi, Set.mem_ofPred_eq] at hu
  rw [mem_circleArc_iff, Circle.coe_one]
  exact hu.trans_le hsin

/-- Difference of two angles in `(-δ / 3, δ / 3)` stays in `(-δ, δ)`, so `v * u⁻¹` lies in
`Circle.centeredArc δ` whenever `u, v ∈ Circle.centeredArc (δ / 3)`. -/
private lemma mul_inv_mem_centeredArc_of_mem {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ ≤ Real.pi)
    {u v : Circle} (hu : u ∈ Circle.centeredArc (δ / 3))
    (hv : v ∈ Circle.centeredArc (δ / 3)) :
    v * u⁻¹ ∈ Circle.centeredArc δ := by
  have hδ3_pi : δ / 3 ≤ Real.pi := by linarith
  rw [Circle.mem_centeredArc hδ3_pi] at hu hv
  refine ⟨Complex.arg (v : ℂ) - Complex.arg (u : ℂ), ?_, ?_⟩
  · simp only [Set.mem_ofPred_eq]
    calc |Complex.arg (v : ℂ) - Complex.arg (u : ℂ)|
        ≤ |Complex.arg (v : ℂ)| + |Complex.arg (u : ℂ)| := abs_sub _ _
      _ < δ / 3 + δ / 3 := add_lt_add hv hu
      _ < δ := by linarith
  · rw [Circle.exp_sub, Circle.exp_arg, Circle.exp_arg, div_eq_mul_inv]

/-- An element `v : Circle` lies in `circleArc w (2 * sin (δ / 6))` if and only if `w⁻¹ * v`
lies in `Circle.centeredArc (δ / 3)`. -/
private lemma mem_circleArc_iff_inv_mul_mem_centeredArc {w : Circle} {δ : ℝ}
    (hδ0 : 0 < δ) (hδpi : δ ≤ Real.pi) (v : Circle) :
    v ∈ circleArc w (2 * Real.sin (δ / 6)) ↔ w⁻¹ * v ∈ Circle.centeredArc (δ / 3) := by
  have hδ3_pos : 0 < δ / 3 := by positivity
  have hδ3_pi : δ / 3 ≤ Real.pi := by linarith
  rw [mem_circleArc_iff, ← circleArc_one_eq_centeredArc hδ3_pos hδ3_pi, Set.mem_ofPred_eq]
  change ‖(v : ℂ) - (w : ℂ)‖ < 2 * Real.sin (δ / 6) ↔
    ‖((w⁻¹ * v : Circle) : ℂ) - 1‖ < 2 * Real.sin ((δ / 3) / 2)
  have hsin : 2 * Real.sin ((δ / 3) / 2) = 2 * Real.sin (δ / 6) := by ring_nf
  have hnorm : ‖((w⁻¹ * v : Circle) : ℂ) - 1‖ = ‖(v : ℂ) - (w : ℂ)‖ := by
    have hmul : ((w⁻¹ * v : Circle) : ℂ) - 1 = ((w⁻¹ : Circle) : ℂ) * ((v : ℂ) - (w : ℂ)) := by
      rw [Circle.coe_mul, Circle.coe_inv, mul_sub, inv_mul_cancel₀ (Circle.coe_ne_zero w)]
    rw [hmul, norm_mul, Circle.norm_coe, one_mul]
  rw [hsin, hnorm]

/-- Left translation by `w` identifies the Haar set integral over
`circleArc w (2 * sin (δ / 6))` with the set integral over `Circle.centeredArc (δ / 3)`. -/
private lemma setIntegral_circleArc_eq_setIntegral_centeredArc {w : Circle} {δ : ℝ}
    (hδ0 : 0 < δ) (hδpi : δ ≤ Real.pi) (F : Circle → ℝ) :
    ∫ v in circleArc w (2 * Real.sin (δ / 6)), F v ∂(TauCeti.haarProb Circle) =
      ∫ v' in Circle.centeredArc (δ / 3), F (w * v') ∂(TauCeti.haarProb Circle) := by
  have hJ_meas : MeasurableSet (Circle.centeredArc (δ / 3)) :=
    (Circle.isOpen_centeredArc (δ / 3)).measurableSet
  have hW_meas : MeasurableSet (circleArc w (2 * Real.sin (δ / 6))) :=
    (isOpen_circleArc w _).measurableSet
  rw [← integral_indicator hW_meas, ← integral_indicator hJ_meas,
    ← integral_mul_left_eq_self (μ := TauCeti.haarProb Circle) _ w]
  refine integral_congr_ae (ae_of_all _ fun v' ↦ ?_)
  dsimp only
  by_cases hv' : v' ∈ Circle.centeredArc (δ / 3)
  · have hwv : w * v' ∈ circleArc w (2 * Real.sin (δ / 6)) := by
      rw [mem_circleArc_iff_inv_mul_mem_centeredArc hδ0 hδpi]
      simpa [mul_assoc] using hv'
    rw [Set.indicator_of_mem hv', Set.indicator_of_mem hwv]
  · have hwv : w * v' ∉ circleArc w (2 * Real.sin (δ / 6)) := by
      rw [mem_circleArc_iff_inv_mul_mem_centeredArc hδ0 hδpi]
      simpa [mul_assoc] using hv'
    rw [Set.indicator_of_notMem hv', Set.indicator_of_notMem hwv]

/-! ### Radon measure representation of lacunary series -/

/-- Continuity of the canonical inclusion `Circle → ℂ`. -/
private lemma continuous_circle_coe : Continuous fun u : Circle ↦ (u : ℂ) :=
  continuous_subtype_val

/-- Absolute summability of `k ↦ a k * z ^ n k` inside the open unit disc. -/
private lemma summable_norm_seriesEval_mul_pow {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n) (hconv : HasUnitDiscConvergence a n) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun k : ℕ ↦ ‖a k * z ^ n k‖ := by
  have hon : (lacunaryPowerSeries a n).OnOpenDisc 1 :=
    (hasUnitDiscConvergence_iff_onOpenDisc hn).mp hconv
  refine ((hon.summable_norm_coeff_mul_pow' hz).comp_injective hn.injective).congr fun k ↦ ?_
  simp only [Function.comp_apply, coeff_lacunaryPowerSeries_apply hn k]

/-- For `0 < r < 1`, `v ↦ seriesEval a n ((r : ℂ) * (v : ℂ))` is continuous on `Circle`. -/
private lemma continuous_seriesEval_mul_circle {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n) (hconv : HasUnitDiscConvergence a n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Continuous fun v : Circle ↦ seriesEval a n ((r : ℂ) * (v : ℂ)) := by
  refine (continuousOn_seriesEval hn hconv).comp_continuous
    (continuous_const.mul continuous_circle_coe) fun v ↦ ?_
  simp only [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hr0.le, Circle.norm_coe, mul_one]
  exact hr1

/-- Any continuous function on `Circle` is integrable with respect to any finite Borel measure on
`Circle`. -/
private lemma integrable_of_continuous_circle {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Circle} [IsFiniteMeasure μ]
    {f : Circle → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Polar Radon–Nikodym integral formula for the Fourier–Stieltjes transform of `ν` at an integer
character `m : ℕ`. -/
private lemma fourierStieltjes_nat_eq_integral_rnPhase
    (ν : StrongDual ℂ C(Circle, ℂ)) (m : ℕ) :
    fourierStieltjes ν
        (Circle.pontryaginDualMulEquivInt.symm (Multiplicative.ofAdd (m : ℤ))) =
      ∫ u : Circle, ((u⁻¹ : Circle) : ℂ) ^ m * ComplexRadon.rnPhase ν u
        ∂(ComplexRadon.totalVariationMeasure ν) := by
  rw [fourierStieltjes_apply, ComplexRadon.apply_eq_integral_rnPhase]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [PontryaginDual.toContinuousMapℂ_apply, Circle.pontryaginDualMulEquivInt_symm_apply]
  change ((((Circle.zpowContinuousMonoidHom (m : ℤ)) u)⁻¹ : Circle) : ℂ) *
      ComplexRadon.rnPhase ν u =
    ((u⁻¹ : Circle) : ℂ) ^ m * ComplexRadon.rnPhase ν u
  simp only [Circle.zpowContinuousMonoidHom_apply, Circle.coe_inv, zpow_natCast, Circle.coe_pow,
    inv_pow]

/-- Fourier–Stieltjes transform of `pointMassMeasure w⁻¹` at the character `z ↦ z ^ m` equals
`(w : ℂ) ^ m`. -/
private lemma fourierStieltjes_pointMassMeasure_inv_nat (w : Circle) (m : ℕ) :
    fourierStieltjes (pointMassMeasure w⁻¹)
        (Circle.pontryaginDualMulEquivInt.symm (Multiplicative.ofAdd (m : ℤ))) =
      (w : ℂ) ^ m := by
  rw [fourierStieltjes_pointMassMeasure, Circle.coe_inv, zpow_neg, inv_zpow, inv_inv, zpow_natCast]

/-- If `ν` interpolates the Fourier–Stieltjes transform of `pointMassMeasure w⁻¹` along `(n k)`,
then integrating `u ↦ seriesEval a n (z * (u⁻¹ : ℂ)) * rnPhase ν u` against `|ν|` reproduces
`seriesEval a n (z * (w : ℂ))` for every `‖z‖ < 1`. -/
private lemma integral_seriesEval_rnPhase_eq {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n) (hconv : HasUnitDiscConvergence a n)
    {w : Circle} {ν : StrongDual ℂ C(Circle, ℂ)}
    (hFS : ∀ k : ℕ,
      fourierStieltjes ν
          (Circle.pontryaginDualMulEquivInt.symm (Multiplicative.ofAdd (n k : ℤ))) =
        (w : ℂ) ^ n k)
    {z : ℂ} (hz : ‖z‖ < 1) :
    ∫ u : Circle,
        seriesEval a n (z * ((u⁻¹ : Circle) : ℂ)) * ComplexRadon.rnPhase ν u
          ∂(ComplexRadon.totalVariationMeasure ν) =
      seriesEval a n (z * (w : ℂ)) := by
  let ρ := ComplexRadon.totalVariationMeasure ν
  let F : ℕ → Circle → ℂ := fun k u ↦
    (a k * z ^ n k) * (((u⁻¹ : Circle) : ℂ) ^ n k * ComplexRadon.rnPhase ν u)
  have hF_int : ∀ k : ℕ, Integrable (F k) ρ := by
    intro k
    have hcont : Continuous fun u : Circle ↦ ((u⁻¹ : Circle) : ℂ) ^ n k :=
      (continuous_circle_coe.comp continuous_inv).pow (n k)
    have hmul : Integrable (fun u : Circle ↦ ((u⁻¹ : Circle) : ℂ) ^ n k *
        ComplexRadon.rnPhase ν u) ρ :=
      (ComplexRadon.integrable_rnPhase ν).bdd_mul hcont.aestronglyMeasurable
        (ae_of_all _ fun u ↦ by
          rw [norm_pow, Circle.norm_coe, one_pow])
    exact hmul.const_mul (a k * z ^ n k)
  have hF_norm_sum : Summable fun k : ℕ ↦ ∫ u : Circle, ‖F k u‖ ∂ρ := by
    have hsum_z : Summable fun k : ℕ ↦ ‖a k * z ^ n k‖ :=
      summable_norm_seriesEval_mul_pow hn hconv hz
    have h_eq : (fun k : ℕ ↦ ∫ u : Circle, ‖F k u‖ ∂ρ) =
        fun k : ℕ ↦ ‖a k * z ^ n k‖ * ρ.real Set.univ := by
      ext k
      have hae : (fun u : Circle ↦ ‖F k u‖) =ᵐ[ρ] fun _ ↦ ‖a k * z ^ n k‖ := by
        filter_upwards [ComplexRadon.ae_norm_rnPhase_eq_one ν] with u hu
        dsimp only [F]
        have hnorm_u : ‖((u⁻¹ : Circle) : ℂ)‖ = 1 := Circle.norm_coe u⁻¹
        rw [norm_mul (a k * z ^ n k), norm_mul _ (ComplexRadon.rnPhase ν u), norm_pow, hnorm_u,
          one_pow, hu, mul_one, mul_one]
      rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_comm]
    rw [h_eq]
    exact hsum_z.mul_right (ρ.real Set.univ)
  have htsum_eq :
      (fun u : Circle ↦ seriesEval a n (z * ((u⁻¹ : Circle) : ℂ)) * ComplexRadon.rnPhase ν u) =
        fun u : Circle ↦ ∑' k : ℕ, F k u := by
    ext u
    have hzu : ‖z * ((u⁻¹ : Circle) : ℂ)‖ < 1 := by
      rw [norm_mul, Circle.norm_coe, mul_one]
      exact hz
    have hsum_u : Summable fun k : ℕ ↦ a k * (z * ((u⁻¹ : Circle) : ℂ)) ^ n k :=
      (hasUnitDiscConvergence_def a n).mp hconv _ hzu
    rw [seriesEval_def, ← hsum_u.tsum_mul_right]
    refine tsum_congr fun k ↦ ?_
    dsimp only [F]
    rw [mul_pow]
    ring
  rw [htsum_eq, ← integral_tsum_of_summable_integral_norm hF_int hF_norm_sum, seriesEval_def]
  refine tsum_congr fun k ↦ ?_
  dsimp only [F]
  rw [integral_const_mul, ← fourierStieltjes_nat_eq_integral_rnPhase ν (n k), hFS k, mul_pow]
  ring

/-! ### Weak-regularity propagation under zero harmonic density -/

/-- Extracts a centered arc `Circle.centeredArc δ` (`0 < δ ≤ π`) and uniform `L¹` bound `M ≥ 0`
from `IsWeakRegularPoint a n 1`. -/
private lemma exists_centeredArc_bound_of_isWeakRegularPoint_one {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n) (hconv : HasUnitDiscConvergence a n)
    (h1 : IsWeakRegularPoint a n 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ Real.pi ∧ ∃ M : ℝ,
      ∀ r : ℝ, 0 < r → r < 1 →
        ∫ u in Circle.centeredArc δ, ‖seriesEval a n ((r : ℂ) * (u : ℂ))‖
          ∂(TauCeti.haarProb Circle) ≤ M := by
  obtain ⟨ε, hε, M, hM⟩ := isWeakRegularPoint_iff.mp h1
  let δ := min ε Real.pi
  have hδ0 : 0 < δ := lt_min hε Real.pi_pos
  have hδpi : δ ≤ Real.pi := min_le_right _ _
  have hsin : 2 * Real.sin (δ / 2) ≤ ε := by
    have h1' : Real.sin (δ / 2) ≤ δ / 2 := Real.sin_le (by positivity)
    linarith [min_le_left ε Real.pi]
  have hsub : Circle.centeredArc δ ⊆ circleArc 1 ε :=
    centeredArc_subset_circleArc_one hδ0 hδpi hsin
  refine ⟨δ, hδ0, hδpi, M, fun r hr0 hr1 ↦ ?_⟩
  have hcont : Continuous fun u : Circle ↦ ‖seriesEval a n ((r : ℂ) * (u : ℂ))‖ :=
    (continuous_seriesEval_mul_circle hn hconv hr0 hr1).norm
  have hint : IntegrableOn (fun u : Circle ↦ ‖seriesEval a n ((r : ℂ) * (u : ℂ))‖)
      (circleArc 1 ε) (TauCeti.haarProb Circle) :=
    (integrable_of_continuous_circle hcont).integrableOn
  exact (setIntegral_mono_set hint (ae_of_all _ fun _ ↦ norm_nonneg _)
    (Eventually.of_forall hsub)).trans (hM r hr0 hr1)

/-- For `u ∈ Circle.centeredArc (δ / 3)`, right-translation invariance of `TauCeti.haarProb Circle`
maps `∫ v' in Circle.centeredArc (δ / 3), ‖f(r v' u⁻¹)‖ dτ(v')` inside `Circle.centeredArc δ`. -/
private lemma inner_shift_integral_le {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n) (hconv : HasUnitDiscConvergence a n)
    {δ M r : ℝ} (hδ0 : 0 < δ) (hδpi : δ ≤ Real.pi) (hr0 : 0 < r) (hr1 : r < 1)
    (hM : ∫ z in Circle.centeredArc δ, ‖seriesEval a n ((r : ℂ) * (z : ℂ))‖
      ∂(TauCeti.haarProb Circle) ≤ M)
    {u : Circle} (hu : u ∈ Circle.centeredArc (δ / 3)) :
    ∫ v' in Circle.centeredArc (δ / 3),
        ‖seriesEval a n ((r : ℂ) * ((v' * u⁻¹ : Circle) : ℂ))‖
          ∂(TauCeti.haarProb Circle) ≤ M := by
  let J := Circle.centeredArc (δ / 3)
  let τ := TauCeti.haarProb Circle
  have hJ_meas : MeasurableSet J := (Circle.isOpen_centeredArc (δ / 3)).measurableSet
  have hpre_open : IsOpen ((fun z : Circle ↦ z * u) ⁻¹' J) :=
    (Circle.isOpen_centeredArc (δ / 3)).preimage (continuous_id.mul continuous_const)
  have hpre_sub : (fun z : Circle ↦ z * u) ⁻¹' J ⊆ Circle.centeredArc δ := by
    intro z hz
    have hzm : z * u ∈ J := hz
    simpa [mul_assoc] using mul_inv_mem_centeredArc_of_mem hδ0 hδpi hu hzm
  rw [← integral_indicator hJ_meas, ← integral_mul_right_eq_self (μ := τ) _ u]
  have hind_eq :
      (fun z : Circle ↦ J.indicator (fun v' ↦
          ‖seriesEval a n ((r : ℂ) * ((v' * u⁻¹ : Circle) : ℂ))‖) (z * u)) =
        ((fun z : Circle ↦ z * u) ⁻¹' J).indicator
          (fun z ↦ ‖seriesEval a n ((r : ℂ) * (z : ℂ))‖) := by
    ext z
    by_cases hz : z * u ∈ J
    · have hzp : z ∈ (fun x : Circle ↦ x * u) ⁻¹' J := hz
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem hzp, mul_inv_cancel_right]
    · have hzp : z ∉ (fun x : Circle ↦ x * u) ⁻¹' J := hz
      rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hzp]
  rw [hind_eq, integral_indicator hpre_open.measurableSet]
  have hcont : Continuous fun z : Circle ↦ ‖seriesEval a n ((r : ℂ) * (z : ℂ))‖ :=
    (continuous_seriesEval_mul_circle hn hconv hr0 hr1).norm
  have hint : IntegrableOn (fun z : Circle ↦ ‖seriesEval a n ((r : ℂ) * (z : ℂ))‖)
      (Circle.centeredArc δ) τ :=
    (integrable_of_continuous_circle hcont).integrableOn
  exact (setIntegral_mono_set hint (ae_of_all _ fun _ ↦ norm_nonneg _)
    (Eventually.of_forall hpre_sub)).trans hM

/-- Bounds `∫ v' in J, ‖f(r w v')‖ dτ(v')` by `‖ν‖ * M` using the Radon representation of
`f(r w v')` and Fubini's theorem on `τ|_J × |ν|`. -/
private lemma setIntegral_rotated_le_of_radon {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n) (hconv : HasUnitDiscConvergence a n)
    {δ M r : ℝ} (hδ0 : 0 < δ) (hδpi : δ ≤ Real.pi) (hr0 : 0 < r) (hr1 : r < 1)
    (hM : ∫ z in Circle.centeredArc δ, ‖seriesEval a n ((r : ℂ) * (z : ℂ))‖
      ∂(TauCeti.haarProb Circle) ≤ M)
    {w : Circle} {ν : StrongDual ℂ C(Circle, ℂ)}
    (hconc : ComplexRadon.totalVariationMeasure ν (Circle.centeredArc (δ / 3))ᶜ = 0)
    (hFS : ∀ k : ℕ,
      fourierStieltjes ν
          (Circle.pontryaginDualMulEquivInt.symm (Multiplicative.ofAdd (n k : ℤ))) =
        (w : ℂ) ^ n k) :
    ∫ v' in Circle.centeredArc (δ / 3),
        ‖seriesEval a n ((r : ℂ) * ((w * v' : Circle) : ℂ))‖
          ∂(TauCeti.haarProb Circle) ≤ ‖ν‖ * M := by
  let J := Circle.centeredArc (δ / 3)
  let τ := TauCeti.haarProb Circle
  let ρ := ComplexRadon.totalVariationMeasure ν
  let H : Circle → Circle → ℝ := fun v' u ↦
    ‖seriesEval a n ((r : ℂ) * ((v' * u⁻¹ : Circle) : ℂ))‖
  have hH_cont : Continuous (Function.uncurry H) := by
    refine Continuous.norm ((continuousOn_seriesEval hn hconv).comp_continuous ?_ fun p ↦ ?_)
    · exact continuous_const.mul (continuous_circle_coe.comp
        ((continuous_fst : Continuous fun p : Circle × Circle ↦ p.1).mul
          (continuous_snd : Continuous fun p : Circle × Circle ↦ p.2).inv))
    · simp only [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr0.le, Circle.norm_coe, mul_one]
      exact hr1
  have hH_prod : Integrable (Function.uncurry H) ((τ.restrict J).prod ρ) :=
    hH_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h_ptwise : ∀ v' : Circle,
      ‖seriesEval a n ((r : ℂ) * ((w * v' : Circle) : ℂ))‖ ≤ ∫ u : Circle, H v' u ∂ρ := by
    intro v'
    let z : ℂ := (r : ℂ) * (v' : ℂ)
    have hz : ‖z‖ < 1 := by
      simpa [z, Real.norm_of_nonneg hr0.le] using hr1
    have hzw : z * (w : ℂ) = (r : ℂ) * ((w * v' : Circle) : ℂ) := by
      rw [Circle.coe_mul]
      dsimp only [z]
      ring
    have hrep := integral_seriesEval_rnPhase_eq hn hconv hFS hz
    rw [hzw] at hrep
    rw [← hrep]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
    filter_upwards [ComplexRadon.ae_norm_rnPhase_eq_one ν] with u hu
    have hmul : z * ((u⁻¹ : Circle) : ℂ) = (r : ℂ) * ((v' * u⁻¹ : Circle) : ℂ) := by
      rw [Circle.coe_mul]
      dsimp only [z]
      ring
    rw [norm_mul, hu, mul_one, hmul]
  have hcont_lhs : Continuous fun v' : Circle ↦
      ‖seriesEval a n ((r : ℂ) * ((w * v' : Circle) : ℂ))‖ := by
    refine Continuous.norm ((continuousOn_seriesEval hn hconv).comp_continuous ?_ fun v' ↦ ?_)
    · exact continuous_const.mul (continuous_circle_coe.comp (continuous_const.mul continuous_id))
    · simp only [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr0.le, Circle.norm_coe, mul_one]
      exact hr1
  have h_step1 :
      ∫ v' in J, ‖seriesEval a n ((r : ℂ) * ((w * v' : Circle) : ℂ))‖ ∂τ ≤
        ∫ v' in J, (∫ u : Circle, H v' u ∂ρ) ∂τ :=
    integral_mono (integrable_of_continuous_circle hcont_lhs) hH_prod.integral_prod_left h_ptwise
  have h_swap :
      ∫ v' in J, (∫ u : Circle, H v' u ∂ρ) ∂τ =
        ∫ u : Circle, (∫ v' in J, H v' u ∂τ) ∂ρ :=
    integral_integral_swap hH_prod
  have hae_J : ∀ᵐ u ∂ρ, u ∈ J := by
    rw [ae_iff]
    exact hconc
  have h_step2 :
      ∫ u : Circle, (∫ v' in J, H v' u ∂τ) ∂ρ ≤ ∫ _ : Circle, M ∂ρ := by
    refine integral_mono_ae hH_prod.integral_prod_right (integrable_const M) ?_
    filter_upwards [hae_J] with u hu
    exact inner_shift_integral_le hn hconv hδ0 hδpi hr0 hr1 hM hu
  have h_const : ∫ _ : Circle, M ∂ρ = ‖ν‖ * M := by
    rw [integral_const, smul_eq_mul, ComplexRadon.real_totalVariationMeasure_univ ν]
  exact h_step1.trans (h_swap.le.trans (h_step2.trans_eq h_const))

/-- **Weak-regularity transfer under zero harmonic density**: if `(n_k)` has zero harmonic
density and `1 : Circle` is a weak regular point of $f(z) = \sum a_k z^{n_k}$, then every point
`w : Circle` is a weak regular point of $f$. -/
theorem forall_isWeakRegularPoint_of_hasZeroHarmonicDensity
    {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n) (hconv : HasUnitDiscConvergence a n)
    (hzhd : HasZeroHarmonicDensity n) (h1 : IsWeakRegularPoint a n 1) :
    ∀ w : Circle, IsWeakRegularPoint a n w := by
  obtain ⟨δ, hδ0, hδpi, M, hM⟩ :=
    exists_centeredArc_bound_of_isWeakRegularPoint_one hn hconv h1
  let J := Circle.centeredArc (δ / 3)
  have hJ_open : IsOpen J := Circle.isOpen_centeredArc (δ / 3)
  have hJ_ne : J.Nonempty := ⟨1, one_mem_centeredArc (by positivity)⟩
  have hε'_pos : 0 < 2 * Real.sin (δ / 6) := by
    have hlt : δ / 6 < Real.pi := by linarith
    exact mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) hlt)
  intro w
  obtain ⟨ν, hconc, hFS⟩ := (hasZeroHarmonicDensity_def n).mp hzhd J hJ_open hJ_ne
    (pointMassMeasure w⁻¹)
  have hFS' : ∀ k : ℕ,
      fourierStieltjes ν
          (Circle.pontryaginDualMulEquivInt.symm (Multiplicative.ofAdd (n k : ℤ))) =
        (w : ℂ) ^ n k := fun k ↦
    (hFS k).trans (fourierStieltjes_pointMassMeasure_inv_nat w (n k))
  rw [isWeakRegularPoint_iff]
  refine ⟨2 * Real.sin (δ / 6), hε'_pos, ‖ν‖ * M, fun r hr0 hr1 ↦ ?_⟩
  rw [setIntegral_circleArc_eq_setIntegral_centeredArc hδ0 hδpi]
  exact setIntegral_rotated_le_of_radon hn hconv hδ0 hδpi hr0 hr1 (hM r hr0 hr1) hconc hFS'

/-! ### Equivalence of symmetric set density and zero density -/

/-- Identifies the symmetric integer-counting cardinality `|E ∩ [-N, N]|` with the number of
indices `k < N + 1` satisfying `n k ≤ N`. -/
private lemma card_filter_Icc_eq_card_filter_range {n : ℕ → ℕ} (hn : StrictMono n) (N : ℕ)
    [DecidablePred fun m : ℤ ↦ ∃ k : ℕ, (n k : ℤ) = m] :
    ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun m ↦ ∃ k : ℕ, (n k : ℤ) = m).card =
      ((Finset.range (N + 1)).filter fun k ↦ n k ≤ N).card := by
  symm
  refine Finset.card_bij (fun k _ ↦ (n k : ℤ)) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ⟨k, rfl⟩⟩
    · linarith [Int.natCast_nonneg (n k), Int.natCast_nonneg N]
    · exact Int.ofNat_le.mpr hk.2
  · intro k₁ _ k₂ _ heq
    exact hn.injective (Int.natCast_inj.mp heq)
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨⟨_, hmN⟩, ⟨k, rfl⟩⟩ := hm
    have hnk : n k ≤ N := Int.ofNat_le.mp hmN
    have hk_lt : k < N + 1 := Nat.lt_succ_of_le ((hn.id_le k).trans hnk)
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, hnk⟩, rfl⟩

/-- At `N = n k`, every index `j ≤ k` satisfies `n j ≤ n k`, giving `k + 1` elements in the
range filter. -/
private lemma add_one_le_card_filter_range {n : ℕ → ℕ} (hn : StrictMono n) (k : ℕ) :
    k + 1 ≤ ((Finset.range (n k + 1)).filter fun j ↦ n j ≤ n k).card := by
  have hsub : Finset.range (k + 1) ⊆ (Finset.range (n k + 1)).filter fun j ↦ n j ≤ n k := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (hjk.trans (hn.id_le k))), hn.monotone hjk⟩
  simpa using Finset.card_le_card hsub

/-- If `k` is strictly smaller than the number of indices `j ≤ N` with `n j ≤ N`, then
`n k ≤ N`. -/
private lemma le_of_lt_card_filter_range {n : ℕ → ℕ} (hn : StrictMono n) {k N : ℕ}
    (hk : k < ((Finset.range (N + 1)).filter fun j ↦ n j ≤ N).card) :
    n k ≤ N := by
  by_contra hgt
  push Not at hgt
  have hsub : ((Finset.range (N + 1)).filter fun j ↦ n j ≤ N) ⊆ Finset.range k := by
    intro j hj
    rw [Finset.mem_filter] at hj
    exact Finset.mem_range.mpr (hn.lt_iff_lt.mp (hj.2.trans_lt hgt))
  exact hk.not_ge ((Finset.card_le_card hsub).trans_eq (Finset.card_range k))

/-- Symmetric set density implies `(k + 1) / n k → 0` for strictly increasing `n : ℕ → ℕ`. -/
private lemma hasZeroDensity_of_hasZeroSetDensity {n : ℕ → ℕ} (hn : StrictMono n)
    (hset : HasZeroSetDensity n) : HasZeroDensity n := by
  classical
  rw [hasZeroSetDensity_def] at hset
  rw [hasZeroDensity_def]
  have hcomp : Tendsto
      (fun k : ℕ ↦ 3 *
        ((((Finset.Icc (-(n k : ℤ)) (n k : ℤ)).filter
            fun m ↦ ∃ j : ℕ, (n j : ℤ) = m).card : ℕ) : ℝ) /
          ((2 * n k + 1 : ℕ) : ℝ))
      atTop (𝓝 0) := by
    simpa [mul_zero, mul_div_assoc] using (hset.comp hn.tendsto_atTop).const_mul (3 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomp
    (Eventually.of_forall fun k ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hnk_pos : (0 : ℝ) < (n k : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hk.trans (hn.id_le k)))
  have hcard :
      ((k + 1 : ℕ) : ℝ) ≤
        (((Finset.Icc (-(n k : ℤ)) (n k : ℤ)).filter
            fun m ↦ ∃ j : ℕ, (n j : ℤ) = m).card : ℝ) := by
    rw [card_filter_Icc_eq_card_filter_range hn (n k)]
    exact_mod_cast add_one_le_card_filter_range hn k
  have h2n : ((2 * n k + 1 : ℕ) : ℝ) ≤ 3 * (n k : ℝ) := by
    have h1 : (1 : ℝ) ≤ (n k : ℝ) := by exact_mod_cast hk.trans (hn.id_le k)
    push_cast
    linarith
  calc ((k + 1 : ℕ) : ℝ) / (n k : ℝ)
      ≤ (((Finset.Icc (-(n k : ℤ)) (n k : ℤ)).filter
            fun m ↦ ∃ j : ℕ, (n j : ℤ) = m).card : ℝ) / (n k : ℝ) :=
        div_le_div_of_nonneg_right hcard hnk_pos.le
    _ = (((Finset.Icc (-(n k : ℤ)) (n k : ℤ)).filter
            fun m ↦ ∃ j : ℕ, (n j : ℤ) = m).card : ℝ) *
          ((2 * n k + 1 : ℕ) : ℝ) / ((n k : ℝ) * ((2 * n k + 1 : ℕ) : ℝ)) := by
        have h2n_pos : (0 : ℝ) < ((2 * n k + 1 : ℕ) : ℝ) := by positivity
        field_simp [hnk_pos.ne', h2n_pos.ne']
    _ ≤ (((Finset.Icc (-(n k : ℤ)) (n k : ℤ)).filter
            fun m ↦ ∃ j : ℕ, (n j : ℤ) = m).card : ℝ) *
          (3 * (n k : ℝ)) / ((n k : ℝ) * ((2 * n k + 1 : ℕ) : ℝ)) := by
        gcongr
    _ = 3 *
          ((((Finset.Icc (-(n k : ℤ)) (n k : ℤ)).filter
              fun m ↦ ∃ j : ℕ, (n j : ℤ) = m).card : ℕ) : ℝ) /
            ((2 * n k + 1 : ℕ) : ℝ) := by
        have h2n_pos : (0 : ℝ) < ((2 * n k + 1 : ℕ) : ℝ) := by positivity
        field_simp [hnk_pos.ne', h2n_pos.ne']

/-- Zero density `(k + 1) / n k → 0` implies symmetric set density for strictly increasing
`n : ℕ → ℕ`. -/
private lemma hasZeroSetDensity_of_hasZeroDensity {n : ℕ → ℕ} (hn : StrictMono n)
    (hzd : HasZeroDensity n) : HasZeroSetDensity n := by
  classical
  rw [hasZeroDensity_def, Metric.tendsto_atTop] at hzd
  rw [hasZeroSetDensity_def, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := hzd ε hε
  let K₀ := max K₁ 1
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((K₀ : ℝ) / ε)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  rw [card_filter_Icc_eq_card_filter_range hn N]
  set c := ((Finset.range (N + 1)).filter fun j ↦ n j ≤ N).card
  have h2N_pos : (0 : ℝ) < ((2 * N + 1 : ℕ) : ℝ) := by positivity
  by_cases hc : c ≤ K₀
  · have hN₀_le : (N₀ : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) := by
      have hN' : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      push_cast
      linarith
    have hK₀_lt : (K₀ : ℝ) < ε * ((2 * N + 1 : ℕ) : ℝ) := by
      have hlt : (K₀ : ℝ) / ε < ((2 * N + 1 : ℕ) : ℝ) := hN₀.trans_le hN₀_le
      rw [mul_comm]
      exact (div_lt_iff₀ hε).mp hlt
    calc (c : ℝ) / ((2 * N + 1 : ℕ) : ℝ)
        ≤ (K₀ : ℝ) / ((2 * N + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hc) h2N_pos.le
      _ < ε := (div_lt_iff₀ h2N_pos).mpr (by linarith)
  · push Not at hc
    let k := c - 1
    have hk_eq : k + 1 = c := Nat.sub_add_cancel (Nat.one_le_of_lt hc)
    have hk_ge_K₀ : K₀ ≤ k := Nat.le_pred_of_lt hc
    have hk_ge_K₁ : K₁ ≤ k := (le_max_left K₁ 1).trans hk_ge_K₀
    have hk_ge_1 : 1 ≤ k := (le_max_right K₁ 1).trans hk_ge_K₀
    have hk_lt_c : k < c := Nat.sub_lt (Nat.zero_lt_of_lt hc) Nat.zero_lt_one
    have hnk_le_N : n k ≤ N := le_of_lt_card_filter_range hn hk_lt_c
    have hnk_pos : (0 : ℝ) < (n k : ℝ) := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (hk_ge_1.trans (hn.id_le k))
    have hnk_le_2N : (n k : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) := by
      have hle : (n k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnk_le_N
      push_cast
      linarith
    have hbound := hK₁ k hk_ge_K₁
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hbound
    calc (c : ℝ) / ((2 * N + 1 : ℕ) : ℝ)
        = ((k + 1 : ℕ) : ℝ) / ((2 * N + 1 : ℕ) : ℝ) := by rw [hk_eq]
      _ ≤ ((k + 1 : ℕ) : ℝ) / (n k : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hnk_pos hnk_le_2N
      _ < ε := hbound

/-- **Zero-density equivalence**: for any strictly increasing sequence `n : ℕ → ℕ`, symmetric set
density `HasZeroSetDensity n` is equivalent to `HasZeroDensity n`. -/
theorem hasZeroSetDensity_iff_hasZeroDensity {n : ℕ → ℕ} (hn : StrictMono n) :
    HasZeroSetDensity n ↔ HasZeroDensity n :=
  ⟨hasZeroDensity_of_hasZeroSetDensity hn, hasZeroSetDensity_of_hasZeroDensity hn⟩

end

end Papers.arxiv_2608_17197
