module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiantian Zhou, Yutian Lei, "Reversed
   inequality of the Herbst-type and the related Euler-Lagrange system", arXiv:2607.05928,
   https://arxiv.org/abs/2607.05928. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.05928/README.md.
-/

public import PaperLib.MeasureTheory.Integral.ReverseYoung
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2607_05928.Defs
public import TauCeti.MeasureTheory.Function.SchwarzRearrangement

import PaperLib.MeasureTheory.Function.ReversedRiesz
import PaperLib.MeasureTheory.Function.SymmetricRearrangement
import PaperLib.MeasureTheory.Integral.FunkHeckeSlice
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Reversed Young Inequality, Repaired Weighted Rearrangement, and Funk–Hecke Slice Formula

Formalization of the reversed Young convolution inequality on locally compact groups, the repaired
weighted Schwarz rearrangement inequalities for the Herbst potential `V_α` (together with explicit
real-carrier counterexamples on `ℝ¹` refuting all three parts of the literal unweighted-`h^*`
statement under all standing hypotheses), and the Funk–Hecke spherical slice formula, proved under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2607.05928».reversed_young_group_inequality`,
  `Papers.«arxiv-2607.05928».real_reversed_young_group_inequality`: reversed Young convolution
  inequality on locally compact groups with inversion-invariant left Haar measure.
- `Papers.«arxiv-2607.05928».weightedRearrangement`: the repaired weighted Schwarz rearrangement
  `h^*_w(y) = ‖y‖^{-α/q'} (h(·)‖·‖^{α/q'})^*(y)`.
- `Papers.«arxiv-2607.05928».repaired_weighted_riesz_rearrangement`,
  `Papers.«arxiv-2607.05928».signedLpNorm_le_weightedRearrangement`,
  `Papers.«arxiv-2607.05928».herbstPotential_radially_increasing_of_weighted_decreasing`,
  `Papers.«arxiv-2607.05928».herbstPotential_weightedRearrangement_radially_increasing`,
  `Papers.«arxiv-2607.05928».signedLpNorm_herbstPotential_weightedRearrangement_le`: repaired
  weighted rearrangement inequalities for the Herbst potential `V_α`.
- `Papers.«arxiv-2607.05928».counterexample_literal_weighted_riesz`,
  `Papers.«arxiv-2607.05928».counterexample_literal_potential_radially_increasing`,
  `Papers.«arxiv-2607.05928».counterexample_literal_potential_norm_le`: explicit real-carrier
  counterexamples on `EuclideanSpace ℝ (Fin 1)` refuting the literal unweighted-`h^*` version.
- `Papers.«arxiv-2607.05928».funk_hecke_sphere_constant_and_integral`,
  `Papers.«arxiv-2607.05928».funk_hecke_sphere_lintegral`: Funk–Hecke axial slice reduction on
  `S^{n-1}`.

## Source correspondence

- `20246.tex` (`arXiv:2607.05928v1`):
  - Lemma 2.1 (`\label{Rle1}`, `L544-557`): `reversed_young_group_inequality`,
    `real_reversed_young_group_inequality`.
  - Lemma 2.2 (`\label{lem2.3}`, `L562-577`): repaired via `weightedRearrangement`,
    `repaired_weighted_riesz_rearrangement`, `signedLpNorm_le_weightedRearrangement`,
    `herbstPotential_radially_increasing_of_weighted_decreasing`, and
    `signedLpNorm_herbstPotential_weightedRearrangement_le`; literal unweighted counterexamples in
    `counterexample_literal_weighted_riesz`,
    `counterexample_literal_potential_radially_increasing`, and
    `counterexample_literal_potential_norm_le`.
  - Lemma 2.3 (`\label{Rle2}`, `L581-591`): `funk_hecke_sphere_constant_and_integral`,
    `funk_hecke_sphere_lintegral`.

-/

public section

noncomputable section

namespace Papers.arxiv_2607_05928

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

/-! ### Part 1: Reversed Young convolution inequality on locally compact groups -/

/-- Reversed Young convolution inequality on a group with an inversion-invariant left Haar
measure: for `0 < p < 1`, `q < 0`, `s < 0`, and `1 / q + 1 = 1 / p + 1 / s`,
`‖g‖_{L^p(G,μ)} * ‖h‖_{L^s(G,μ)} ≤ ‖g * h‖_{L^q(G,μ)}`. -/
theorem reversed_young_group_inequality {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] {μ : Measure G} [SFinite μ]
    [μ.IsMulLeftInvariant] (hinv : ∀ A : Set G, MeasurableSet A → μ A⁻¹ = μ A)
    {g h : G → ℝ≥0∞} {p q s : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : q < 0) (hs : s < 0)
    (hpqs : 1 / q + 1 = 1 / p + 1 / s) (hg : AEMeasurable g μ) (hh : AEMeasurable h μ)
    (hh_top : ∀ᵐ x ∂μ, h x ≠ ⊤) :
    signedLpNorm g p μ * signedLpNorm h s μ ≤
      signedLpNorm (fun x ↦ ∫⁻ y, g y * h (y⁻¹ * x) ∂μ) q μ :=
  signedLpNorm_mul_le_signedLpNorm_conv_of_inv hinv hp0 hp1 hq hs hpqs hg hh hh_top

/-- Real-valued Bochner reversed Young convolution inequality for nonnegative functions on a
group with an inversion-invariant left Haar measure. -/
theorem real_reversed_young_group_inequality {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] {μ : Measure G} [SFinite μ]
    [μ.IsMulLeftInvariant] (hinv : ∀ A : Set G, MeasurableSet A → μ A⁻¹ = μ A)
    {g h : G → ℝ} {p q s : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : q < 0) (hs : s < 0)
    (hpqs : 1 / q + 1 = 1 / p + 1 / s) (hg : AEMeasurable g μ) (hh : AEMeasurable h μ)
    (hg0 : 0 ≤ᵐ[μ] g) (hh0 : 0 ≤ᵐ[μ] h)
    (hconv : ∀ᵐ x ∂μ, Integrable (fun y ↦ g y * h (y⁻¹ * x)) μ) :
    realSignedLpNorm g p μ * realSignedLpNorm h s μ ≤
      realSignedLpNorm (fun x ↦ ∫ y, g y * h (y⁻¹ * x) ∂μ) q μ := by
  have : μ.IsInvInvariant := ⟨Measure.ext fun A hA ↦ by rw [Measure.inv_apply, hinv A hA]⟩
  exact realSignedLpNorm_mul_le_realSignedLpNorm_conv hp0 hp1 hq hs hpqs hg hh hg0 hh0 hconv

/-! ### Part 2: Repaired weighted Schwarz rearrangement and literal counterexamples -/

/-- The weighted Schwarz rearrangement
`h^*_w(y) = ‖y‖^{-α/q'} * (z ↦ h(z) * ‖z‖^{α/q'})^*(y)` on `ℝⁿ`. -/
def weightedRearrangement (n : ℕ) (α q' : ℝ) (h : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ENNReal.ofReal (‖y‖ ^ (-(α / q'))) *
    TauCeti.schwarzRearrangement volume (fun z ↦ h z * ENNReal.ofReal (‖z‖ ^ (α / q'))) y

/-- Definitional unfolding of `weightedRearrangement`. -/
theorem weightedRearrangement_def (n : ℕ) (α q' : ℝ) (h : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    weightedRearrangement n α q' h = fun y ↦ ENNReal.ofReal (‖y‖ ^ (-(α / q'))) *
      TauCeti.schwarzRearrangement volume (fun z ↦ h z * ENNReal.ofReal (‖z‖ ^ (α / q'))) y := by
  rfl

/-- Pointwise evaluation of `weightedRearrangement`. -/
@[simp]
theorem weightedRearrangement_apply (n : ℕ) (α q' : ℝ) (h : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (y : EuclideanSpace ℝ (Fin n)) :
    weightedRearrangement n α q' h y = ENNReal.ofReal (‖y‖ ^ (-(α / q'))) *
      TauCeti.schwarzRearrangement volume (fun z ↦ h z * ENNReal.ofReal (‖z‖ ^ (α / q'))) y := by
  rfl

/-- Measurability of `weightedRearrangement n α q' h`. -/
theorem measurable_weightedRearrangement (n : ℕ) (α q' : ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    Measurable (weightedRearrangement n α q' h) := by
  rw [weightedRearrangement_def]
  exact (ENNReal.measurable_ofReal.comp ((continuous_norm.measurable).pow_const _)).mul
    (TauCeti.measurable_schwarzRearrangement volume _)

/-- Radial symmetry of `weightedRearrangement`. -/
theorem weightedRearrangement_eq_of_norm_eq (n : ℕ) (α q' : ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) {y₁ y₂ : EuclideanSpace ℝ (Fin n)}
    (hy : ‖y₁‖ = ‖y₂‖) :
    weightedRearrangement n α q' h y₁ = weightedRearrangement n α q' h y₂ := by
  simp only [weightedRearrangement_apply, hy,
    TauCeti.schwarzRearrangement_eq_of_norm_eq volume _ hy]

/-- Congruence of `weightedRearrangement` under `volume`-a.e. equality. -/
theorem weightedRearrangement_congr_ae {n : ℕ} (α q' : ℝ)
    {h₁ h₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (h : h₁ =ᵐ[volume] h₂) :
    weightedRearrangement n α q' h₁ = weightedRearrangement n α q' h₂ := by
  ext y
  simp only [weightedRearrangement_apply]
  congr 1
  exact congrFun (TauCeti.schwarzRearrangement_congr_ae volume
    (h.mono fun z hz ↦ by rw [hz])) y

/-- Multiplying `weightedRearrangement n α q' h y` by `‖y‖^{α/q'}` cancels the prefactor for
every nonzero `y`. -/
theorem weightedRearrangement_mul_weight_of_ne_zero {n : ℕ} (α q' : ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    weightedRearrangement n α q' h y * ENNReal.ofReal (‖y‖ ^ (α / q')) =
      TauCeti.schwarzRearrangement volume (fun z ↦ h z * ENNReal.ofReal (‖z‖ ^ (α / q'))) y := by
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hcancel : ENNReal.ofReal (‖y‖ ^ (-(α / q'))) * ENNReal.ofReal (‖y‖ ^ (α / q')) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hy_pos.le _),
      ← Real.rpow_add hy_pos, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  rw [weightedRearrangement_apply, mul_comm (ENNReal.ofReal _), mul_assoc, hcancel, mul_one]

/-- Almost-everywhere cancellation of the radial weight in `weightedRearrangement` for `1 ≤ n`. -/
theorem weightedRearrangement_mul_weight_ae_eq {n : ℕ} (hn : 1 ≤ n) (α q' : ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    (fun y ↦ weightedRearrangement n α q' h y * ENNReal.ofReal (‖y‖ ^ (α / q'))) =ᵐ[volume]
      TauCeti.schwarzRearrangement volume
        (fun z ↦ h z * ENNReal.ofReal (‖z‖ ^ (α / q'))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  filter_upwards [(volume : Measure (EuclideanSpace ℝ (Fin n))).ae_ne 0] with y hy
  exact weightedRearrangement_mul_weight_of_ne_zero α q' h hy

/-- Repaired weighted Riesz rearrangement inequality: replacing `g, h` by
`g^*, h^*_w` does not increase `∫⁻ x, ∫⁻ y, ‖x - y‖^{α/q' - n} g(x) h(y) ‖y‖^{α/q'}`. -/
theorem repaired_weighted_riesz_rearrangement {n : ℕ} (hn : 1 ≤ n) {α q' : ℝ}
    (hq'0 : 0 < q') (hq'1 : q' < 1) (hα : (n : ℝ) < α)
    {g h : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hg : AEMeasurable g volume) (hh : AEMeasurable h volume) :
    ∫⁻ x : EuclideanSpace ℝ (Fin n), ∫⁻ y : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (‖x - y‖ ^ (α / q' - (n : ℝ))) *
          TauCeti.schwarzRearrangement volume g x *
          weightedRearrangement n α q' h y * ENNReal.ofReal (‖y‖ ^ (α / q')) ≤
      ∫⁻ x : EuclideanSpace ℝ (Fin n), ∫⁻ y : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (‖x - y‖ ^ (α / q' - (n : ℝ))) * g x * h y *
          ENNReal.ofReal (‖y‖ ^ (α / q')) := by
  let htilde : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun z ↦ h z * ENNReal.ofReal (‖z‖ ^ (α / q'))
  have hhtilde : AEMeasurable htilde volume :=
    hh.mul (ENNReal.measurable_ofReal.comp
      (continuous_norm.measurable.pow_const _)).aemeasurable
  have hLHS :
      (∫⁻ x : EuclideanSpace ℝ (Fin n), ∫⁻ y : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (‖x - y‖ ^ (α / q' - (n : ℝ))) *
          TauCeti.schwarzRearrangement volume g x *
          weightedRearrangement n α q' h y * ENNReal.ofReal (‖y‖ ^ (α / q'))) =
      ∫⁻ x : EuclideanSpace ℝ (Fin n), ∫⁻ y : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (‖x - y‖ ^ (α / q' - (n : ℝ))) *
          TauCeti.schwarzRearrangement volume g x *
          TauCeti.schwarzRearrangement volume htilde y := by
    refine lintegral_congr fun x ↦ lintegral_congr_ae ?_
    filter_upwards [weightedRearrangement_mul_weight_ae_eq hn α q' h] with y hy
    rw [mul_assoc _ (weightedRearrangement n α q' h y), hy]
  have hRHS :
      (∫⁻ x : EuclideanSpace ℝ (Fin n), ∫⁻ y : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (‖x - y‖ ^ (α / q' - (n : ℝ))) * g x * h y *
          ENNReal.ofReal (‖y‖ ^ (α / q'))) =
      ∫⁻ x : EuclideanSpace ℝ (Fin n), ∫⁻ y : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (‖x - y‖ ^ (α / q' - (n : ℝ))) * g x * htilde y :=
    lintegral_congr fun x ↦ lintegral_congr fun y ↦ by dsimp only [htilde]; ring
  rw [hLHS, hRHS]
  exact lintegral_rpow_norm_sub_schwarzRearrangement_le
    (alpha_div_q'_sub_n_pos hq'0 hq'1 hα) hg hhtilde

private lemma schwarzRearrangement_rpow_of_pos {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (μ : Measure E) (f : E → ℝ≥0∞) {p : ℝ} (hp0 : 0 < p) (x : E) :
    (TauCeti.schwarzRearrangement μ f x) ^ p =
      TauCeti.schwarzRearrangement μ (fun z ↦ f z ^ p) x := by
  refine eq_of_forall_lt_iff fun t ↦ ?_
  have h1p : 0 < 1 / p := one_div_pos.2 hp0
  rw [← ENNReal.rpow_lt_rpow_iff h1p, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne',
    ENNReal.rpow_one, TauCeti.lt_schwarzRearrangement_iff, TauCeti.lt_schwarzRearrangement_iff]
  have hset : {y | t ^ (1 / p) < f y} = {y | t < f y ^ p} := by
    ext y; simp only [mem_ofPred_eq]
    constructor <;> intro hy
    · have h := (ENNReal.rpow_lt_rpow_iff hp0).2 hy
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at h
    · have h := (ENNReal.rpow_lt_rpow_iff h1p).2 hy
      rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at h
  rw [hset]

private lemma schwarzRearrangement_inv_rpow_norm_of_ne_zero {n : ℕ} (hn : 1 ≤ n)
    {γ : ℝ} (hγ : 0 < γ) {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    TauCeti.schwarzRearrangement volume
        (fun z : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (‖z‖ ^ (-γ))) y =
      ENNReal.ofReal (‖y‖ ^ (-γ)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  let E := EuclideanSpace ℝ (Fin n)
  let W : E → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖z‖ ^ (-γ))
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hvol_pos : 0 < volume (ball (0 : E) 1) := measure_ball_pos volume (0 : E) zero_lt_one
  refine eq_of_forall_lt_iff fun t ↦ ?_
  rw [TauCeti.lt_schwarzRearrangement_iff]
  rcases eq_or_ne t ⊤ with rfl | ht_top; · simp
  rcases eq_or_ne t 0 with rfl | ht0
  · have huniv : {z : E | 0 < W z} = {(0 : E)}ᶜ := by
      ext z; simp only [mem_ofPred_eq, mem_compl_iff, mem_singleton_iff, W]
      exact ⟨fun hz h0 ↦ by subst h0; simp [Real.zero_rpow (neg_ne_zero.2 hγ.ne')] at hz,
        fun hz ↦ ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (norm_pos_iff.2 hz) _)⟩
    have huniv_top : (volume : Measure E) univ = ⊤ := by simp
    rw [huniv, measure_compl (measurableSet_singleton 0) (by simp), huniv_top,
      measure_singleton, tsub_zero]
    exact ⟨fun _ ↦ ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hy_pos _),
      fun _ ↦ measure_ball_lt_top⟩
  · let r₀ : ℝ := t.toReal
    have hr₀ : 0 < r₀ := ENNReal.toReal_pos ht0 ht_top
    have ht_eq : t = ENNReal.ofReal r₀ := (ENNReal.ofReal_toReal ht_top).symm
    let R : ℝ := (r₀⁻¹) ^ (1 / γ)
    have hR_pos : 0 < R := Real.rpow_pos_of_pos (inv_pos.2 hr₀) _
    have hRγ : R ^ γ = r₀⁻¹ := by
      dsimp only [R]
      rw [← Real.rpow_mul (inv_nonneg.2 hr₀.le), one_div_mul_cancel hγ.ne', Real.rpow_one]
    have hiff : ∀ {z : E} (_ : z ≠ 0), t < W z ↔ ‖z‖ < R := fun {z} hz ↦ by
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.2 hz
      rw [ht_eq]; dsimp only [W]
      rw [ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hz_pos _),
        Real.rpow_neg hz_pos.le, lt_inv_comm₀ hr₀ (Real.rpow_pos_of_pos hz_pos _), ← hRγ]
      exact ⟨fun h ↦ by
          have := Real.rpow_lt_rpow (Real.rpow_nonneg hz_pos.le _) h (one_div_pos.2 hγ)
          rwa [← Real.rpow_mul hz_pos.le, ← Real.rpow_mul hR_pos.le,
            mul_one_div_cancel hγ.ne', Real.rpow_one, Real.rpow_one] at this,
        fun h ↦ Real.rpow_lt_rpow hz_pos.le h hγ⟩
    have hset : {z : E | t < W z} = ball (0 : E) R \ {(0 : E)} := by
      ext z; simp only [mem_ofPred_eq, Set.mem_sdiff, mem_ball_zero_iff, mem_singleton_iff]
      refine ⟨fun hlt ↦ ?_, fun ⟨hzR, hz⟩ ↦ (hiff hz).2 hzR⟩
      have hz : z ≠ 0 := by
        rintro rfl; rw [ht_eq] at hlt
        simp [W, Real.zero_rpow (neg_ne_zero.2 hγ.ne')] at hlt
      exact ⟨(hiff hz).1 hlt, hz⟩
    rw [hset, measure_sdiff (singleton_subset_iff.2 (mem_ball_self hR_pos))
      (measurableSet_singleton 0).nullMeasurableSet (by simp),
      measure_singleton, tsub_zero,
      Measure.addHaar_ball volume (0 : E) hy_pos.le,
      Measure.addHaar_ball volume (0 : E) hR_pos.le, finrank_euclideanSpace_fin,
      ENNReal.mul_lt_mul_iff_left hvol_pos.ne' measure_ball_lt_top.ne,
      ENNReal.ofReal_lt_ofReal_iff (pow_pos hR_pos n),
      pow_lt_pow_iff_left₀ (norm_nonneg y) hR_pos.le (by omega)]
    exact (hiff hy).symm

/-- Hardy–Littlewood `L^p` norm non-decrease for `weightedRearrangement`:
`signedLpNorm h p volume ≤ signedLpNorm (weightedRearrangement n α q' h) p volume`. -/
theorem signedLpNorm_le_weightedRearrangement {n : ℕ} (hn : 1 ≤ n) {α p q' : ℝ}
    (hp0 : 0 < p) (hq'0 : 0 < q') (hα : 0 < α)
    {h : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hh : AEMeasurable h volume) :
    signedLpNorm h p volume ≤ signedLpNorm (weightedRearrangement n α q' h) p volume := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  let E := EuclideanSpace ℝ (Fin n)
  let γ : ℝ := α * p / q'
  have hγ : 0 < γ := div_pos (mul_pos hα hp0) hq'0
  let W : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (‖y‖ ^ (-γ))
  let htilde : E → ℝ≥0∞ := fun z ↦ h z * ENNReal.ofReal (‖z‖ ^ (α / q'))
  have hW_meas : Measurable W :=
    ENNReal.measurable_ofReal.comp ((continuous_norm.measurable).pow_const _)
  have hhtilde : AEMeasurable htilde volume :=
    hh.mul (ENNReal.measurable_ofReal.comp
      (continuous_norm.measurable.pow_const _)).aemeasurable
  have hlhs_ae : (fun y : E ↦ h y ^ p) =ᵐ[volume] fun y : E ↦ W y * htilde y ^ p := by
    filter_upwards [(volume : Measure E).ae_ne 0] with y hy
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy
    dsimp only [W, htilde]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hy_pos _),
      ← Real.rpow_mul hy_pos.le, mul_comm (W y), mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hy_pos.le _), ← Real.rpow_add hy_pos,
      show α / q' * p + -γ = 0 by dsimp only [γ]; ring,
      Real.rpow_zero, ENNReal.ofReal_one, mul_one]
  have hrhs_ae : (fun y : E ↦ weightedRearrangement n α q' h y ^ p) =ᵐ[volume]
      fun y : E ↦ TauCeti.schwarzRearrangement volume W y *
        TauCeti.schwarzRearrangement volume (fun z ↦ htilde z ^ p) y := by
    filter_upwards [(volume : Measure E).ae_ne 0] with y hy
    rw [weightedRearrangement_apply, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      schwarzRearrangement_rpow_of_pos volume htilde hp0 y,
      schwarzRearrangement_inv_rpow_norm_of_ne_zero hn hγ hy]
    congr 1; dsimp only [W, γ]
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (norm_pos_iff.2 hy) _),
      ← Real.rpow_mul (norm_nonneg y), show -(α / q') * p = -(α * p / q') by ring]
  rw [signedLpNorm_def, signedLpNorm_def]
  refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.2 hp0.le)
  rw [lintegral_congr_ae hlhs_ae, lintegral_congr_ae hrhs_ae]
  exact TauCeti.lintegral_mul_le_lintegral_schwarzRearrangement_mul volume
    hW_meas.aemeasurable (hhtilde.pow_const p)

/-- Repaired radial monotonicity of `herbstPotential`: when `y ↦ h(y) * ‖y‖^{α/q'}` is radially
symmetric and radially nonincreasing, `herbstPotential n α q' h` is radially nondecreasing. -/
theorem herbstPotential_radially_increasing_of_weighted_decreasing {n : ℕ} (hn : 1 ≤ n)
    {α q' : ℝ} (hq'0 : 0 < q') (hq'1 : q' < 1) (hα : (n : ℝ) < α)
    {h : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {F : ℝ → ℝ≥0∞} (hF : AntitoneOn F (Ici 0))
    (hhF : ∀ᵐ y ∂volume, h y * ENNReal.ofReal (‖y‖ ^ (α / q')) = F ‖y‖)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} (hx : ‖x₁‖ ≤ ‖x₂‖) :
    herbstPotential n α q' h x₁ ≤ herbstPotential n α q' h x₂ := by
  have hcongr : ∀ x : EuclideanSpace ℝ (Fin n),
      herbstPotential n α q' h x =
        ∫⁻ y : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (‖x - y‖ ^ (α / q' - (n : ℝ))) * F ‖y‖ := fun x ↦ by
    rw [herbstPotential_apply]
    exact lintegral_congr_ae (hhF.mono fun y hy ↦ by dsimp only; rw [mul_assoc, hy])
  rw [hcongr x₁, hcongr x₂]
  exact lintegral_rpow_norm_sub_mul_radial_le_of_norm_le_fin hn
    (alpha_div_q'_sub_n_pos hq'0 hq'1 hα) hF hx

/-- The Herbst potential of `weightedRearrangement n α q' h` is radially nondecreasing. -/
theorem herbstPotential_weightedRearrangement_radially_increasing {n : ℕ} (hn : 1 ≤ n)
    {α q' : ℝ} (hq'0 : 0 < q') (hq'1 : q' < 1) (hα : (n : ℝ) < α)
    (h : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} (hx : ‖x₁‖ ≤ ‖x₂‖) :
    herbstPotential n α q' (weightedRearrangement n α q' h) x₁ ≤
      herbstPotential n α q' (weightedRearrangement n α q' h) x₂ := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨e₀, he₀⟩ := exists_norm_eq E zero_le_one
  let htilde : E → ℝ≥0∞ := fun z ↦ h z * ENNReal.ofReal (‖z‖ ^ (α / q'))
  let F : ℝ → ℝ≥0∞ := fun r ↦ TauCeti.schwarzRearrangement volume htilde (r • e₀)
  have hF_anti : AntitoneOn F (Ici 0) := fun r₁ hr₁ r₂ hr₂ hr ↦
    TauCeti.schwarzRearrangement_le_of_norm_le volume htilde (by
      rw [norm_smul, norm_smul, he₀, mul_one, mul_one,
        Real.norm_of_nonneg hr₁, Real.norm_of_nonneg hr₂]; exact hr)
  have hhF : ∀ᵐ y ∂volume,
      weightedRearrangement n α q' h y * ENNReal.ofReal (‖y‖ ^ (α / q')) = F ‖y‖ := by
    filter_upwards [weightedRearrangement_mul_weight_ae_eq hn α q' h] with y hy
    dsimp only [F, htilde] at hy ⊢; rw [hy]
    exact TauCeti.schwarzRearrangement_eq_of_norm_eq volume htilde
      (by rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg (norm_nonneg y)])
  exact herbstPotential_radially_increasing_of_weighted_decreasing hn hq'0 hq'1 hα hF_anti hhF hx

/-- Repaired weighted potential `L^q` norm inequality (`q = negConjugate q' < 0`):
`‖V_α(h^*_w)‖_{L^q(ℝⁿ)} ≤ ‖V_α(h)‖_{L^q(ℝⁿ)}`. -/
theorem signedLpNorm_herbstPotential_weightedRearrangement_le {n : ℕ} (hn : 1 ≤ n)
    {α q' : ℝ} (hq'0 : 0 < q') (hq'1 : q' < 1) (hα : (n : ℝ) < α)
    {h : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hh : AEMeasurable h volume) :
    signedLpNorm (herbstPotential n α q' (weightedRearrangement n α q' h))
        (negConjugate q') volume ≤
      signedLpNorm (herbstPotential n α q' h) (negConjugate q') volume := by
  let E := EuclideanSpace ℝ (Fin n)
  let hW := weightedRearrangement n α q' h
  have hhW_meas : Measurable hW := measurable_weightedRearrangement n α q' h
  rw [signedLpNorm_eq_iInf_lintegral_mul (aemeasurable_herbstPotential α q' hhW_meas.aemeasurable)
      hq'0 hq'1 (one_div_negConjugate_add q'),
    signedLpNorm_eq_iInf_lintegral_mul (aemeasurable_herbstPotential α q' hh)
      hq'0 hq'1 (one_div_negConjugate_add q')]
  refine le_iInf fun g ↦ le_iInf fun hg ↦ le_iInf fun hg_norm ↦ ?_
  let gS := TauCeti.schwarzRearrangement volume g
  have hgS_meas : Measurable gS := TauCeti.measurable_schwarzRearrangement volume g
  have hgS_norm : signedLpNorm gS q' volume = 1 := by
    rw [signedLpNorm_def, TauCeti.lintegral_rpow_schwarzRearrangement volume hg.aemeasurable hq'0,
      ← signedLpNorm_def, hg_norm]
  have hle_inf : (⨅ (f : E → ℝ≥0∞) (_ : Measurable f) (_ : signedLpNorm f q' volume = 1),
      ∫⁻ x : E, herbstPotential n α q' hW x * f x) ≤
      ∫⁻ x : E, herbstPotential n α q' hW x * gS x :=
    iInf₂_le_of_le gS hgS_meas (iInf_le _ hgS_norm)
  have hswap1 : (∫⁻ x : E, herbstPotential n α q' hW x * gS x) =
      ∫⁻ x : E, ∫⁻ y : E,
        ENNReal.ofReal (‖x - y‖ ^ (α / q' - (n : ℝ))) * gS x * hW y *
          ENNReal.ofReal (‖y‖ ^ (α / q')) := by
    refine lintegral_congr fun x ↦ ?_
    rw [herbstPotential_apply, ← lintegral_mul_const _ (by fun_prop)]
    exact lintegral_congr fun y ↦ by ring
  have hswap2 : (∫⁻ x : E, ∫⁻ y : E,
        ENNReal.ofReal (‖x - y‖ ^ (α / q' - (n : ℝ))) * g x * h y *
          ENNReal.ofReal (‖y‖ ^ (α / q'))) =
      ∫⁻ x : E, herbstPotential n α q' h x * g x := by
    refine lintegral_congr fun x ↦ ?_
    let hmk := hh.mk h
    have hhmk : Measurable hmk := hh.measurable_mk
    rw [herbstPotential_congr_ae α q' hh.ae_eq_mk x, herbstPotential_apply,
      ← lintegral_mul_const _ (by change Measurable fun y ↦ _ * hmk y * _; fun_prop)]
    exact lintegral_congr_ae (hh.ae_eq_mk.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy]; ring)
  exact hle_inf.trans (hswap1.le.trans ((repaired_weighted_riesz_rearrangement hn hq'0 hq'1 hα
    hg.aemeasurable hh).trans hswap2.le))

/-! #### Explicit 1D real-carrier counterexamples to literal unweighted rearrangement -/

private def finOneToReal : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := EuclideanSpace.single 0 t
  left_inv x := by ext i; fin_cases i; simp
  right_inv t := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    rw [EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]; rfl

private lemma setLIntegral_Ioo_split {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioo a c, f x = (∫⁻ x in Ioo a b, f x) + ∫⁻ x in Ioo b c, f x := by
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← Set.Ioc_union_Ioc_eq_Ioc hab hbc,
    lintegral_union measurableSet_Ioc
      (Set.disjoint_left.2 fun _ (h1 : _ ∈ Ioc a b) (h2 : _ ∈ Ioc b c) ↦ h1.2.not_gt h2.1),
    setLIntegral_congr Ioo_ae_eq_Ioc.symm, setLIntegral_congr Ioo_ae_eq_Ioc.symm]

private lemma lintegral_comp_neg_real (f : ℝ → ℝ≥0∞) :
    (∫⁻ x : ℝ, f (-x)) = ∫⁻ x : ℝ, f x := by
  have h := Measure.lintegral_comp_smul (μ := (volume : Measure ℝ)) f
    (show (-1 : ℝ) ≠ 0 by norm_num)
  simpa [Module.finrank_self] using h

private lemma schwarzRearrangement_indicator_Ioo_fin1 {a b : ℝ} (hab : a < b) :
    TauCeti.schwarzRearrangement volume
        ((finOneToReal ⁻¹' Ioo a b).indicator (1 : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞)) =
      (finOneToReal ⁻¹' Ioo (-((b - a) / 2)) ((b - a) / 2)).indicator 1 := by
  let R : ℝ := (b - a) / 2
  have hvol_pre : ∀ s : Set ℝ, MeasurableSet s →
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) (finOneToReal ⁻¹' s) = volume s :=
    fun s hs ↦ finOneToReal.measurePreserving.measure_preimage hs.nullMeasurableSet
  have hball_eq : ball (0 : EuclideanSpace ℝ (Fin 1)) R = finOneToReal ⁻¹' Ioo (-R) R := by
    ext x
    simp only [mem_ball_zero_iff, mem_preimage, mem_Ioo, ← finOneToReal.norm_map x,
      Real.norm_eq_abs, abs_lt]
  have hvol_eq : (volume : Measure (EuclideanSpace ℝ (Fin 1))) (ball 0 R) =
      volume (finOneToReal ⁻¹' Ioo a b) := by
    have : a ≤ b := hab.le
    rw [hball_eq, hvol_pre _ measurableSet_Ioo, hvol_pre _ measurableSet_Ioo,
      Real.volume_Ioo, Real.volume_Ioo]
    congr 1; dsimp only [R]; ring
  rw [show (1 : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞) = fun _ ↦ 1 from rfl,
    TauCeti.schwarzRearrangement_indicator, ← symmetrizedBall_def,
    symmetrizedBall_eq_ball_of_measure_ball_eq volume hvol_eq, hball_eq]

private lemma lintegral_ofReal_poly_Ioo {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : Continuous f) (hnn : ∀ x ∈ Ioo a b, 0 ≤ f x) :
    (∫⁻ x in Ioo a b, ENNReal.ofReal (f x)) = ENNReal.ofReal (∫ x in a..b, f x) := by
  have hint : IntegrableOn f (Ioc a b) volume :=
    (hf.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [intervalIntegral.integral_of_le hab,
    ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ by
        rcases eq_or_lt_of_le hx.2 with rfl | hlt
        · exact ge_of_tendsto (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (by
            rcases eq_or_lt_of_le hab with rfl | hlt'
            · exact absurd hx.1 (not_lt.2 le_rfl)
            · filter_upwards [Ioo_mem_nhdsLT hlt'] with y hy; exact hnn y hy)
        · exact hnn x ⟨hx.1, hlt⟩),
    setLIntegral_congr Ioo_ae_eq_Ioc.symm]

private lemma herbstPotential_fin1_quad_eval {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (x : EuclideanSpace ℝ (Fin 1)) :
    herbstPotential 1 (3 / 2) (1 / 2)
        ((finOneToReal ⁻¹' Ioo a b).indicator 1) x =
      ENNReal.ofReal ((((b ^ 4 + a ^ 4) / 4) * (finOneToReal x) ^ 2 -
        2 * ((b ^ 5 + a ^ 5) / 5) * (finOneToReal x) + (b ^ 6 + a ^ 6) / 6)) := by
  let t : ℝ := finOneToReal x
  have h1 : (3 / 2 : ℝ) / (1 / 2 : ℝ) - ((1 : ℕ) : ℝ) = 2 := by norm_num
  have h2 : (3 / 2 : ℝ) / (1 / 2 : ℝ) = 3 := by norm_num
  rw [herbstPotential_apply, h1, h2,
    ← finOneToReal.symm.measurePreserving.lintegral_comp_emb
      finOneToReal.symm.toHomeomorph.measurableEmbedding]
  have hpt : (fun y : ℝ ↦
        ENNReal.ofReal (‖x - finOneToReal.symm y‖ ^ (2 : ℝ)) *
          (finOneToReal ⁻¹' Ioo a b).indicator 1 (finOneToReal.symm y) *
          ENNReal.ofReal (‖finOneToReal.symm y‖ ^ (3 : ℝ))) =
      (Ioo a b).indicator (fun y ↦ ENNReal.ofReal ((t - y) ^ 2 * |y| ^ 3)) := by
    ext y
    have hxy : ‖x - finOneToReal.symm y‖ = |t - y| := by
      rw [← finOneToReal.norm_map, map_sub, LinearIsometryEquiv.apply_symm_apply,
        Real.norm_eq_abs]
    have hy : ‖finOneToReal.symm y‖ = |y| := by
      rw [finOneToReal.symm.norm_map, Real.norm_eq_abs]
    by_cases hmem : y ∈ Ioo a b
    · have hmem' : finOneToReal.symm y ∈ finOneToReal ⁻¹' Ioo a b := by
        simpa [mem_preimage] using hmem
      simp only [hmem, hmem', Set.indicator_of_mem, Pi.one_apply, mul_one, hxy, hy]
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)]
      norm_cast; rw [sq_abs]
    · have hmem' : finOneToReal.symm y ∉ finOneToReal ⁻¹' Ioo a b := by
        simpa [mem_preimage] using hmem
      simp [hmem, hmem']
  rw [hpt, lintegral_indicator measurableSet_Ioo, setLIntegral_Ioo_split ha hb]
  have hneg : (∫⁻ y in Ioo a 0, ENNReal.ofReal ((t - y) ^ 2 * |y| ^ 3)) =
      ENNReal.ofReal (a ^ 4 / 4 * t ^ 2 - 2 * (a ^ 5 / 5) * t + a ^ 6 / 6) := by
    have hcongr : (∫⁻ y in Ioo a 0, ENNReal.ofReal ((t - y) ^ 2 * |y| ^ 3)) =
        ∫⁻ y in Ioo a 0, ENNReal.ofReal (-((t - y) ^ 2 * y ^ 3)) :=
      setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ by
        rw [abs_of_neg hy.2]; congr 1; ring
    rw [hcongr, lintegral_ofReal_poly_Ioo ha (by fun_prop) fun y hy ↦ by
      have : y ^ 3 ≤ 0 := by nlinarith [hy.2, sq_nonneg y]
      nlinarith [sq_nonneg (t - y)]]
    congr 1
    have hexp : ∀ y : ℝ, -((t - y) ^ 2 * y ^ 3) =
        (-(t ^ 2)) * y ^ 3 + (2 * t) * y ^ 4 + (-1) * y ^ 5 := fun y ↦ by ring
    simp_rw [hexp]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
    ring
  have hpos : (∫⁻ y in Ioo 0 b, ENNReal.ofReal ((t - y) ^ 2 * |y| ^ 3)) =
      ENNReal.ofReal (b ^ 4 / 4 * t ^ 2 - 2 * (b ^ 5 / 5) * t + b ^ 6 / 6) := by
    have hcongr : (∫⁻ y in Ioo 0 b, ENNReal.ofReal ((t - y) ^ 2 * |y| ^ 3)) =
        ∫⁻ y in Ioo 0 b, ENNReal.ofReal ((t - y) ^ 2 * y ^ 3) :=
      setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ by rw [abs_of_pos hy.1]
    rw [hcongr, lintegral_ofReal_poly_Ioo hb (by fun_prop) fun y hy ↦
      mul_nonneg (sq_nonneg _) (pow_nonneg hy.1.le 3)]
    congr 1
    have hexp : ∀ y : ℝ, (t - y) ^ 2 * y ^ 3 =
        (t ^ 2) * y ^ 3 + (-2 * t) * y ^ 4 + 1 * y ^ 5 := fun y ↦ by ring
    simp_rw [hexp]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
    ring
  have hnn1 : 0 ≤ a ^ 4 / 4 * t ^ 2 - 2 * (a ^ 5 / 5) * t + a ^ 6 / 6 := by
    have : a ^ 4 / 4 * t ^ 2 - 2 * (a ^ 5 / 5) * t + a ^ 6 / 6 =
        a ^ 4 * ((t / 2 - 2 * a / 5) ^ 2 + a ^ 2 / 150) := by ring
    rw [this]; positivity
  have hnn2 : 0 ≤ b ^ 4 / 4 * t ^ 2 - 2 * (b ^ 5 / 5) * t + b ^ 6 / 6 := by
    have : b ^ 4 / 4 * t ^ 2 - 2 * (b ^ 5 / 5) * t + b ^ 6 / 6 =
        b ^ 4 * ((t / 2 - 2 * b / 5) ^ 2 + b ^ 2 / 150) := by ring
    rw [this]; positivity
  rw [hneg, hpos, ← ENNReal.ofReal_add hnn1 hnn2]
  congr 1; ring

/-- Real-carrier counterexample on `ℝ¹` refuting the literal unweighted-`h^*` weighted Riesz
rearrangement inequality under all standing reversed-Herbst hypotheses. -/
theorem counterexample_literal_weighted_riesz :
    ∃ (α p q' : ℝ) (g h : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞),
      0 < p ∧ p < 1 ∧ 0 < q' ∧ q' < 1 ∧ (1 : ℝ) < α ∧
      IsReversedHerbstCritical 1 α p q' ∧
      Measurable g ∧ Measurable h ∧
      (∫⁻ x : EuclideanSpace ℝ (Fin 1), ∫⁻ y : EuclideanSpace ℝ (Fin 1),
          ENNReal.ofReal (‖x - y‖ ^ (α / q' - 1)) * g x * h y *
            ENNReal.ofReal (‖y‖ ^ (α / q'))) <
        ∫⁻ x : EuclideanSpace ℝ (Fin 1), ∫⁻ y : EuclideanSpace ℝ (Fin 1),
          ENNReal.ofReal (‖x - y‖ ^ (α / q' - 1)) *
            TauCeti.schwarzRearrangement volume g x *
            TauCeti.schwarzRearrangement volume h y *
            ENNReal.ofReal (‖y‖ ^ (α / q')) := by
  let g : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ := (finOneToReal ⁻¹' Ioo 1 2).indicator 1
  let h : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ := (finOneToReal ⁻¹' Ioo (-1) 2).indicator 1
  refine ⟨3 / 2, 1 / 5, 1 / 2, g, h, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by rw [isReversedHerbstCritical_iff]; norm_num,
    measurable_one.indicator (measurableSet_Ioo.preimage finOneToReal.continuous.measurable),
    measurable_one.indicator (measurableSet_Ioo.preimage finOneToReal.continuous.measurable), ?_⟩
  have hgS : TauCeti.schwarzRearrangement volume g =
      (finOneToReal ⁻¹' Ioo (-(1 / 2)) (1 / 2)).indicator 1 := by
    dsimp only [g]; rw [schwarzRearrangement_indicator_Ioo_fin1 (by norm_num)]; norm_num
  have hhS : TauCeti.schwarzRearrangement volume h =
      (finOneToReal ⁻¹' Ioo (-(3 / 2)) (3 / 2)).indicator 1 := by
    dsimp only [h]; rw [schwarzRearrangement_indicator_Ioo_fin1 (by norm_num)]; norm_num
  have hpair : ∀ {a b c d : ℝ}, a ≤ 0 → 0 ≤ b → c ≤ d →
      (∫⁻ x : EuclideanSpace ℝ (Fin 1), ∫⁻ y : EuclideanSpace ℝ (Fin 1),
        ENNReal.ofReal (‖x - y‖ ^ ((3 / 2 : ℝ) / (1 / 2) - 1)) *
          (finOneToReal ⁻¹' Ioo c d).indicator 1 x *
          (finOneToReal ⁻¹' Ioo a b).indicator 1 y *
          ENNReal.ofReal (‖y‖ ^ ((3 / 2 : ℝ) / (1 / 2)))) =
      ENNReal.ofReal (((b ^ 4 + a ^ 4) / 4) * ((d ^ 3 - c ^ 3) / 3) -
        ((b ^ 5 + a ^ 5) / 5) * (d ^ 2 - c ^ 2) + ((b ^ 6 + a ^ 6) / 6) * (d - c)) := by
    intro a b c d ha hb hcd
    have hstep : ∀ x : EuclideanSpace ℝ (Fin 1),
        (∫⁻ y : EuclideanSpace ℝ (Fin 1),
          ENNReal.ofReal (‖x - y‖ ^ ((3 / 2 : ℝ) / (1 / 2) - 1)) *
            (finOneToReal ⁻¹' Ioo c d).indicator 1 x *
            (finOneToReal ⁻¹' Ioo a b).indicator 1 y *
            ENNReal.ofReal (‖y‖ ^ ((3 / 2 : ℝ) / (1 / 2)))) =
        (finOneToReal ⁻¹' Ioo c d).indicator 1 x *
          herbstPotential 1 (3 / 2) (1 / 2)
            ((finOneToReal ⁻¹' Ioo a b).indicator 1) x := fun x ↦ by
      rw [herbstPotential_apply, ← lintegral_const_mul' _ _ (by
        by_cases hx : x ∈ finOneToReal ⁻¹' Ioo c d <;> simp [hx])]
      exact lintegral_congr fun y ↦ by norm_cast; ring
    simp_rw [hstep, herbstPotential_fin1_quad_eval ha hb]
    rw [← finOneToReal.symm.measurePreserving.lintegral_comp_emb
      finOneToReal.symm.toHomeomorph.measurableEmbedding]
    have hpt : (fun t : ℝ ↦
        (finOneToReal ⁻¹' Ioo c d).indicator 1 (finOneToReal.symm t) *
          ENNReal.ofReal (((b ^ 4 + a ^ 4) / 4) * (finOneToReal (finOneToReal.symm t)) ^ 2 -
            2 * ((b ^ 5 + a ^ 5) / 5) * (finOneToReal (finOneToReal.symm t)) +
            (b ^ 6 + a ^ 6) / 6)) =
        (Ioo c d).indicator (fun t ↦
          ENNReal.ofReal (((b ^ 4 + a ^ 4) / 4) * t ^ 2 -
            2 * ((b ^ 5 + a ^ 5) / 5) * t + (b ^ 6 + a ^ 6) / 6)) := by
      ext t
      by_cases ht : t ∈ Ioo c d
      · have ht' : finOneToReal.symm t ∈ finOneToReal ⁻¹' Ioo c d := by simpa using ht
        simp [ht, ht']
      · have ht' : finOneToReal.symm t ∉ finOneToReal ⁻¹' Ioo c d := by simpa using ht
        simp [ht, ht']
    rw [hpt, lintegral_indicator measurableSet_Ioo,
      lintegral_ofReal_poly_Ioo hcd (by fun_prop) fun t _ ↦ by
        have h1 : ((b ^ 4 + a ^ 4) / 4) * t ^ 2 - 2 * ((b ^ 5 + a ^ 5) / 5) * t +
            (b ^ 6 + a ^ 6) / 6 =
            a ^ 4 * ((t / 2 - 2 * a / 5) ^ 2 + a ^ 2 / 150) +
              b ^ 4 * ((t / 2 - 2 * b / 5) ^ 2 + b ^ 2 / 150) := by ring
        rw [h1]; positivity]
    congr 1
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, integral_pow, integral_id, smul_eq_mul]
    ring
  rw [hgS, hhS, hpair (by norm_num) (by norm_num) (by norm_num),
    hpair (by norm_num) (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.2 (by norm_num)

/-- Real-carrier counterexample on `ℝ¹` refuting the literal unweighted-`h^*` `L^q` potential
monotonicity `‖V_α(h^*)‖_{L^q} ≤ ‖V_α(h)‖_{L^q}` under all standing reversed-Herbst hypotheses. -/
theorem counterexample_literal_potential_norm_le :
    ∃ (α p q' : ℝ) (h : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞),
      0 < p ∧ p < 1 ∧ 0 < q' ∧ q' < 1 ∧ (1 : ℝ) < α ∧
      IsReversedHerbstCritical 1 α p q' ∧
      Measurable h ∧
      signedLpNorm (herbstPotential 1 α q' h) (negConjugate q') volume <
        signedLpNorm (herbstPotential 1 α q' (TauCeti.schwarzRearrangement volume h))
          (negConjugate q') volume := by
  let h : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ := (finOneToReal ⁻¹' Ioo (-1) 2).indicator 1
  refine ⟨3 / 2, 1 / 5, 1 / 2, h, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by rw [isReversedHerbstCritical_iff]; norm_num,
    measurable_one.indicator (measurableSet_Ioo.preimage finOneToReal.continuous.measurable), ?_⟩
  have hq : negConjugate (1 / 2 : ℝ) = -1 := by rw [negConjugate_def]; norm_num
  have hhS : TauCeti.schwarzRearrangement volume h =
      (finOneToReal ⁻¹' Ioo (-(3 / 2)) (3 / 2)).indicator 1 := by
    dsimp only [h]; rw [schwarzRearrangement_indicator_Ioo_fin1 (by norm_num)]; norm_num
  let I₀ : ℝ≥0∞ := ∫⁻ u : ℝ, ENNReal.ofReal ((u ^ 2 + 1)⁻¹)
  have hI₀_pos : 0 < I₀ := by
    refine lt_of_lt_of_le ?_ (setLIntegral_le_lintegral (Ioo (0 : ℝ) 1) _)
    refine lt_of_lt_of_le ?_ (setLIntegral_mono' measurableSet_Ioo
      fun u (hu : u ∈ Ioo (0 : ℝ) 1) ↦ ENNReal.ofReal_le_ofReal
        (inv_anti₀ (by positivity) (by nlinarith [hu.1, hu.2] : u ^ 2 + 1 ≤ 2)))
    rw [setLIntegral_const, Real.volume_Ioo]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by norm_num)).ne' (by norm_num)
  have hI₀_top : I₀ < ⊤ := by
    have hsplit : (univ : Set ℝ) = Iic (-1) ∪ (Ioo (-1) 1 ∪ Ici 1) := by
      ext u; simp only [mem_univ, mem_union, mem_Iic, mem_Ioo, mem_Ici, true_iff]
      by_cases h1 : u ≤ -1; · exact Or.inl h1
      · by_cases h2 : 1 ≤ u; · exact Or.inr (Or.inr h2)
        · exact Or.inr (Or.inl ⟨not_le.1 h1, not_le.1 h2⟩)
    have htail : (∫⁻ u in Ici (1 : ℝ), ENNReal.ofReal ((u ^ 2 + 1)⁻¹)) < ⊤ := by
      rw [setLIntegral_congr Ioi_ae_eq_Ici.symm]
      refine (setLIntegral_mono' measurableSet_Ioi fun u (hu : 1 < u) ↦
        show ENNReal.ofReal ((u ^ 2 + 1)⁻¹) ≤ ENNReal.ofReal (u ^ (-2 : ℝ)) from
          ENNReal.ofReal_le_ofReal
            ((inv_anti₀ (by positivity) (by nlinarith : u ^ 2 ≤ u ^ 2 + 1)).trans_eq (by
              rw [← Real.rpow_two, ← Real.rpow_neg (by linarith : (0 : ℝ) ≤ u)]))).trans_lt ?_
      rw [TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one]
      exact ENNReal.ofReal_lt_top
    rw [show I₀ = ∫⁻ u in univ, ENNReal.ofReal ((u ^ 2 + 1)⁻¹) by rw [Measure.restrict_univ],
      hsplit]
    refine (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.2 ⟨?_,
      (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.2 ⟨?_, htail⟩)⟩)
    · have hneg : (∫⁻ u in Iic (-1 : ℝ), ENNReal.ofReal ((u ^ 2 + 1)⁻¹)) =
          ∫⁻ u in Ici (1 : ℝ), ENNReal.ofReal ((u ^ 2 + 1)⁻¹) := by
        rw [← lintegral_indicator measurableSet_Iic,
          ← lintegral_comp_neg_real
            ((Iic (-1 : ℝ)).indicator fun x ↦ ENNReal.ofReal ((x ^ 2 + 1)⁻¹))]
        have hcongr : (fun u : ℝ ↦
            (Iic (-1 : ℝ)).indicator (fun x ↦ ENNReal.ofReal ((x ^ 2 + 1)⁻¹)) (-u)) =
            (Ici (1 : ℝ)).indicator (fun u ↦ ENNReal.ofReal ((u ^ 2 + 1)⁻¹)) := by
          ext u; by_cases hu : 1 ≤ u
          · simp [hu, show -u ≤ -1 by linarith]
          · simp [hu, show ¬(-u ≤ -1) by linarith]
        rw [hcongr, lintegral_indicator measurableSet_Ici]
      rwa [hneg]
    · refine (setLIntegral_mono' measurableSet_Ioo fun u _ ↦
        ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (by nlinarith))).trans_lt ?_
      rw [setLIntegral_const, Real.volume_Ioo]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hquad_inv : ∀ {A B C : ℝ} (hA : 0 < A) (hD : 0 < A * C - B ^ 2),
      (∫⁻ x : EuclideanSpace ℝ (Fin 1),
        ENNReal.ofReal (A * (finOneToReal x) ^ 2 - 2 * B * (finOneToReal x) + C) ^ (-1 : ℝ)) =
      ENNReal.ofReal ((A * C - B ^ 2) ^ (-(1 / 2 : ℝ))) * I₀ := by
    intro A B C hA hD
    rw [← finOneToReal.symm.measurePreserving.lintegral_comp_emb
      finOneToReal.symm.toHomeomorph.measurableEmbedding]
    let m : ℝ := B / A
    let d : ℝ := (A * C - B ^ 2) / A
    have hd : 0 < d := div_pos hD hA
    let r : ℝ := (d / A) ^ (1 / 2 : ℝ)
    have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hd hA) _
    have hr2 : r ^ 2 = d / A := by
      dsimp only [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hd hA).le]; norm_num
    have hshift : (∫⁻ t : ℝ, ENNReal.ofReal (A * t ^ 2 - 2 * B * t + C) ^ (-1 : ℝ)) =
        ∫⁻ s : ℝ, ENNReal.ofReal (A * s ^ 2 + d) ^ (-1 : ℝ) := by
      rw [← (measurePreserving_add_right volume m).lintegral_comp_emb
        (Homeomorph.addRight m).measurableEmbedding]
      refine lintegral_congr fun s ↦ ?_
      congr 2; dsimp only [m, d]; field_simp [hA.ne']; ring
    have hscale := Measure.lintegral_comp_smul (μ := (volume : Measure ℝ))
      (fun s : ℝ ↦ ENNReal.ofReal (A * s ^ 2 + d) ^ (-1 : ℝ)) hr.ne'
    simp only [Module.finrank_self, pow_one, smul_eq_mul, abs_inv, abs_of_pos hr] at hscale
    have hlin : (∫⁻ x : ℝ, ENNReal.ofReal (A * (finOneToReal (finOneToReal.symm x)) ^ 2 -
        2 * B * finOneToReal (finOneToReal.symm x) + C) ^ (-1 : ℝ)) =
        ∫⁻ s : ℝ, ENNReal.ofReal (A * s ^ 2 + d) ^ (-1 : ℝ) := by
      simpa using hshift
    rw [hlin]
    have hmul := congrArg (ENNReal.ofReal r * ·) hscale
    rw [← mul_assoc, ← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne', ENNReal.ofReal_one,
      one_mul] at hmul
    rw [← hmul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hcoef : r / d = (A * C - B ^ 2) ^ (-(1 / 2 : ℝ)) := by
      have hsq1 : (r / d) ^ 2 = (A * C - B ^ 2)⁻¹ := by
        rw [div_pow, hr2]; dsimp only [d]; field_simp [hA.ne', hD.ne']
      have hsq2 : ((A * C - B ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2 = (A * C - B ^ 2)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hD.le,
          show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
      have hpos1 : 0 ≤ r / d := div_nonneg hr.le hd.le
      have hpos2 : 0 ≤ (A * C - B ^ 2) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hD.le _
      nlinarith [sq_nonneg (r / d - (A * C - B ^ 2) ^ (-(1 / 2 : ℝ)))]
    refine (lintegral_congr fun u ↦ ?_).trans (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
    have hpos_val : 0 < d * (u ^ 2 + 1) := by positivity
    have hquad_eq : A * (r * u) ^ 2 + d = d * (u ^ 2 + 1) := by
      rw [mul_pow, hr2]; field_simp [hA.ne']
    rw [hquad_eq, ENNReal.ofReal_rpow_of_pos hpos_val, Real.rpow_neg_one,
      ← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg hD.le _), ← hcoef]
    congr 1; field_simp [hd.ne', (by positivity : u ^ 2 + 1 ≠ 0)]
  rw [hq, hhS, signedLpNorm_def, signedLpNorm_def,
    show (1 : ℝ) / (-1 : ℝ) = -1 by norm_num]
  have hev1 : (∫⁻ x : EuclideanSpace ℝ (Fin 1),
        herbstPotential 1 (3 / 2) (1 / 2) h x ^ (-1 : ℝ)) =
      ENNReal.ofReal ((4561 / 600 : ℝ) ^ (-(1 / 2 : ℝ))) * I₀ := by
    have hcongr : ∀ x, herbstPotential 1 (3 / 2) (1 / 2) h x =
        ENNReal.ofReal ((17 / 4 : ℝ) * (finOneToReal x) ^ 2 -
          2 * (31 / 5) * (finOneToReal x) + 65 / 6) := by
      intro x; rw [herbstPotential_fin1_quad_eval (by norm_num) (by norm_num) x]; congr 1; ring
    simp_rw [hcongr]
    rw [hquad_inv (by norm_num) (by norm_num)]; norm_num
  have hev2 : (∫⁻ x : EuclideanSpace ℝ (Fin 1),
        herbstPotential 1 (3 / 2) (1 / 2)
          ((finOneToReal ⁻¹' Ioo (-(3 / 2)) (3 / 2)).indicator 1) x ^ (-1 : ℝ)) =
      ENNReal.ofReal ((19683 / 2048 : ℝ) ^ (-(1 / 2 : ℝ))) * I₀ := by
    have hcongr : ∀ x, herbstPotential 1 (3 / 2) (1 / 2)
          ((finOneToReal ⁻¹' Ioo (-(3 / 2)) (3 / 2)).indicator 1) x =
        ENNReal.ofReal ((81 / 32 : ℝ) * (finOneToReal x) ^ 2 -
          2 * 0 * (finOneToReal x) + 243 / 64) := by
      intro x; rw [herbstPotential_fin1_quad_eval (by norm_num) (by norm_num) x]; congr 1; ring
    simp_rw [hcongr]
    rw [hquad_inv (by norm_num) (by norm_num)]; norm_num
  rw [hev1, hev2, ENNReal.rpow_neg_one, ENNReal.rpow_neg_one, ENNReal.inv_lt_inv]
  refine (ENNReal.mul_lt_mul_iff_left hI₀_pos.ne' hI₀_top.ne).2 ?_
  rw [ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos (by norm_num) _)]
  exact Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (by norm_num)

/-- Real-carrier counterexample on `ℝ¹` refuting the literal unweighted radial monotonicity
("if `h` is radially decreasing, then `V_α(h)` is radially increasing") under all standing
reversed-Herbst hypotheses. -/
theorem counterexample_literal_potential_radially_increasing :
    ∃ (α p q' : ℝ) (h : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞)
      (x₁ x₂ : EuclideanSpace ℝ (Fin 1)),
      0 < p ∧ p < 1 ∧ 0 < q' ∧ q' < 1 ∧ (1 : ℝ) < α ∧
      IsReversedHerbstCritical 1 α p q' ∧
      Measurable h ∧
      (∀ y₁ y₂ : EuclideanSpace ℝ (Fin 1), ‖y₁‖ ≤ ‖y₂‖ → h y₂ ≤ h y₁) ∧
      ‖x₁‖ < ‖x₂‖ ∧
      herbstPotential 1 α q' h x₂ < herbstPotential 1 α q' h x₁ := by
  let h : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ := (ball (0 : EuclideanSpace ℝ (Fin 1)) 1).indicator 1
  let x₁ : EuclideanSpace ℝ (Fin 1) := 0
  let x₂ : EuclideanSpace ℝ (Fin 1) := finOneToReal.symm (1 / 2)
  refine ⟨6 / 5, 4 / 11, 4 / 5, h, x₁, x₂, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by rw [isReversedHerbstCritical_iff]; norm_num,
    measurable_one.indicator measurableSet_ball, fun y₁ y₂ hy ↦ by
      by_cases h2 : y₂ ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1
      · have h1 : y₁ ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
          mem_ball_zero_iff.2 (hy.trans_lt (mem_ball_zero_iff.1 h2))
        simp [h, h1, h2]
      · simp [h, h2],
    by rw [norm_zero, finOneToReal.symm.norm_map, Real.norm_eq_abs]; norm_num, ?_⟩
  have h1 : (6 / 5 : ℝ) / (4 / 5 : ℝ) - ((1 : ℕ) : ℝ) = 1 / 2 := by norm_num
  have h2 : (6 / 5 : ℝ) / (4 / 5 : ℝ) = 3 / 2 := by norm_num
  have hVx : ∀ t : ℝ, herbstPotential 1 (6 / 5) (4 / 5) h (finOneToReal.symm t) =
      ∫⁻ y in Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((|t + y| ^ (1 / 2 : ℝ) + |t - y| ^ (1 / 2 : ℝ)) * y ^ (3 / 2 : ℝ)) := by
    intro t
    rw [herbstPotential_apply, h1, h2,
      ← finOneToReal.symm.measurePreserving.lintegral_comp_emb
        finOneToReal.symm.toHomeomorph.measurableEmbedding]
    have hpt : (fun y : ℝ ↦
        ENNReal.ofReal (‖finOneToReal.symm t - finOneToReal.symm y‖ ^ (1 / 2 : ℝ)) *
          h (finOneToReal.symm y) * ENNReal.ofReal (‖finOneToReal.symm y‖ ^ (3 / 2 : ℝ))) =
        (Ioo (-1 : ℝ) 1).indicator (fun y ↦
          ENNReal.ofReal (|t - y| ^ (1 / 2 : ℝ) * |y| ^ (3 / 2 : ℝ))) := by
      ext y
      have hty : ‖finOneToReal.symm t - finOneToReal.symm y‖ = |t - y| := by
        rw [← map_sub, finOneToReal.symm.norm_map, Real.norm_eq_abs]
      have hy : ‖finOneToReal.symm y‖ = |y| := by
        rw [finOneToReal.symm.norm_map, Real.norm_eq_abs]
      have hball : finOneToReal.symm y ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ↔
          y ∈ Ioo (-1 : ℝ) 1 := by
        rw [mem_ball_zero_iff, hy, abs_lt, mem_Ioo]
      by_cases hm : y ∈ Ioo (-1 : ℝ) 1
      · simp only [h, hm, hball.2 hm, Set.indicator_of_mem, Pi.one_apply, mul_one, hty, hy]
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)]
      · simp [h, hm, mt hball.1 hm]
    rw [hpt, lintegral_indicator measurableSet_Ioo,
      setLIntegral_Ioo_split (by norm_num : (-1 : ℝ) ≤ 0) zero_le_one]
    have hneg : (∫⁻ y in Ioo (-1 : ℝ) 0,
          ENNReal.ofReal (|t - y| ^ (1 / 2 : ℝ) * |y| ^ (3 / 2 : ℝ))) =
        ∫⁻ y in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (|t + y| ^ (1 / 2 : ℝ) * y ^ (3 / 2 : ℝ)) := by
      rw [← lintegral_indicator measurableSet_Ioo,
        ← lintegral_comp_neg_real ((Ioo (-1 : ℝ) 0).indicator
          fun u ↦ ENNReal.ofReal (|t - u| ^ (1 / 2 : ℝ) * |u| ^ (3 / 2 : ℝ)))]
      have hcongr : (fun y : ℝ ↦ (Ioo (-1 : ℝ) 0).indicator
          (fun u ↦ ENNReal.ofReal (|t - u| ^ (1 / 2 : ℝ) * |u| ^ (3 / 2 : ℝ))) (-y)) =
          (Ioo (0 : ℝ) 1).indicator
            (fun y ↦ ENNReal.ofReal (|t + y| ^ (1 / 2 : ℝ) * y ^ (3 / 2 : ℝ))) := by
        ext y; by_cases hy : y ∈ Ioo (0 : ℝ) 1
        · have hy' : -y ∈ Ioo (-1 : ℝ) 0 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
          simp only [hy, hy', Set.indicator_of_mem, sub_neg_eq_add, abs_neg, abs_of_pos hy.1]
        · have hy' : -y ∉ Ioo (-1 : ℝ) 0 := fun h ↦ hy ⟨by linarith [h.2], by linarith [h.1]⟩
          simp [hy, hy']
      rw [hcongr, lintegral_indicator measurableSet_Ioo]
    have hpos : (∫⁻ y in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (|t - y| ^ (1 / 2 : ℝ) * |y| ^ (3 / 2 : ℝ))) =
        ∫⁻ y in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (|t - y| ^ (1 / 2 : ℝ) * y ^ (3 / 2 : ℝ)) :=
      setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ by rw [abs_of_pos hy.1]
    rw [hneg, hpos, ← lintegral_add_left (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    have hnn_y : 0 ≤ y ^ (3 / 2 : ℝ) := Real.rpow_nonneg hy.1.le _
    rw [← ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hnn_y)
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hnn_y)]
    congr 1; ring
  have hV0 : herbstPotential 1 (6 / 5) (4 / 5) h x₁ = ENNReal.ofReal (2 / 3) := by
    rw [show x₁ = finOneToReal.symm 0 by simp [x₁], hVx 0]
    have hcongr : (∫⁻ y in Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((|0 + y| ^ (1 / 2 : ℝ) + |0 - y| ^ (1 / 2 : ℝ)) * y ^ (3 / 2 : ℝ))) =
        ENNReal.ofReal 2 * ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (y ^ (2 : ℝ)) := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      rw [zero_add, zero_sub, abs_neg, abs_of_pos hy.1,
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      calc (y ^ (1 / 2 : ℝ) + y ^ (1 / 2 : ℝ)) * y ^ (3 / 2 : ℝ)
          = 2 * (y ^ (1 / 2 : ℝ) * y ^ (3 / 2 : ℝ)) := by ring
        _ = 2 * y ^ (2 : ℝ) := by rw [← Real.rpow_add hy.1]; norm_num
    rw [hcongr, TauCeti.lintegral_ofReal_rpow_Ioo (by norm_num) zero_le_one,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; norm_num
  have hVhalf : herbstPotential 1 (6 / 5) (4 / 5) h x₂ ≤ ENNReal.ofReal (1277 / 1920) := by
    rw [hVx (1 / 2), setLIntegral_Ioo_split (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
    have hb1 : (∫⁻ y in Ioo (0 : ℝ) (1 / 2),
        ENNReal.ofReal ((|(1 / 2 : ℝ) + y| ^ (1 / 2 : ℝ) + |(1 / 2 : ℝ) - y| ^ (1 / 2 : ℝ)) *
          y ^ (3 / 2 : ℝ))) ≤ ENNReal.ofReal (1 / 10) := by
      refine (setLIntegral_mono' (g := fun y ↦
          ENNReal.ofReal ((2 : ℝ) ^ (1 / 2 : ℝ) * y ^ (3 / 2 : ℝ))) measurableSet_Ioo
        fun y hy ↦ ENNReal.ofReal_le_ofReal ?_).trans ?_
      · rw [abs_of_pos (by linarith [hy.1] : 0 < 1 / 2 + y),
          abs_of_pos (by linarith [hy.2] : 0 < 1 / 2 - y)]
        have hsq : (1 / 2 + y) ^ (1 / 2 : ℝ) + (1 / 2 - y) ^ (1 / 2 : ℝ) ≤
            (2 : ℝ) ^ (1 / 2 : ℝ) := by
          have ha : 0 ≤ (1 / 2 + y) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith [hy.1]) _
          have hb : 0 ≤ (1 / 2 - y) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith [hy.2]) _
          have ha2 : ((1 / 2 + y) ^ (1 / 2 : ℝ)) ^ 2 = 1 / 2 + y := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [hy.1])]; norm_num
          have hb2 : ((1 / 2 - y) ^ (1 / 2 : ℝ)) ^ 2 = 1 / 2 - y := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [hy.2])]; norm_num
          have h2 : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          have hdiff : 0 ≤ ((1 / 2 + y) ^ (1 / 2 : ℝ) -
              (1 / 2 - y) ^ (1 / 2 : ℝ)) ^ 2 := sq_nonneg _
          nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 / 2 : ℝ)]
        exact mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hy.1.le (3 / 2 : ℝ))
      · simp_rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)]
        rw [lintegral_const_mul _ (by fun_prop),
          TauCeti.lintegral_ofReal_rpow_Ioo (by norm_num) (by norm_num),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        have hpow : (2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (3 / 2 + 1 : ℝ) = 1 / 4 := by
          rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
            ← Real.rpow_add (by norm_num), show (2 : ℝ)⁻¹ + -(3 / 2 + 1) = -2 by norm_num]
          norm_num
        linarith [show (2 : ℝ) ^ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (3 / 2 + 1 : ℝ) / (3 / 2 + 1)) =
          ((2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (3 / 2 + 1 : ℝ)) / (5 / 2) by ring]
    have hb2 : (∫⁻ y in Ioo (1 / 2 : ℝ) 1,
        ENNReal.ofReal ((|(1 / 2 : ℝ) + y| ^ (1 / 2 : ℝ) + |(1 / 2 : ℝ) - y| ^ (1 / 2 : ℝ)) *
          y ^ (3 / 2 : ℝ))) ≤ ENNReal.ofReal (217 / 384) := by
      refine (setLIntegral_mono' (g := fun y ↦ ENNReal.ofReal ((31 / 16 : ℝ) * y ^ (2 : ℕ)))
        measurableSet_Ioo fun y hy ↦ ENNReal.ofReal_le_ofReal ?_).trans ?_
      · have hy0 : 0 < y := by linarith [hy.1]
        rw [abs_of_pos (by linarith : 0 < 1 / 2 + y),
          abs_of_neg (by linarith [hy.1] : 1 / 2 - y < 0), neg_sub]
        have hsum : (1 / 2 + y) ^ (1 / 2 : ℝ) + (y - 1 / 2) ^ (1 / 2 : ℝ) ≤
            (31 / 16 : ℝ) * y ^ (1 / 2 : ℝ) := by
          have ha : 0 ≤ (1 / 2 + y) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
          have hb : 0 ≤ (y - 1 / 2) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith [hy.1]) _
          have ha2 : ((1 / 2 + y) ^ (1 / 2 : ℝ)) ^ 2 = 1 / 2 + y := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
          have hb2 : ((y - 1 / 2) ^ (1 / 2 : ℝ)) ^ 2 = y - 1 / 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [hy.1])]; norm_num
          have hy2 : (y ^ (1 / 2 : ℝ)) ^ 2 = y := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num
          have hab2 : ((1 / 2 + y) ^ (1 / 2 : ℝ) * (y - 1 / 2) ^ (1 / 2 : ℝ)) ^ 2 =
              y ^ 2 - 1 / 4 := by
            rw [mul_pow, ha2, hb2]; ring
          have hab_le : (1 / 2 + y) ^ (1 / 2 : ℝ) * (y - 1 / 2) ^ (1 / 2 : ℝ) ≤
              (449 / 512) * y := by
            nlinarith [mul_nonneg ha hb, hy.2, sq_nonneg y]
          nlinarith [Real.rpow_nonneg hy0.le (1 / 2 : ℝ)]
        calc ((1 / 2 + y) ^ (1 / 2 : ℝ) + (y - 1 / 2) ^ (1 / 2 : ℝ)) * y ^ (3 / 2 : ℝ)
            ≤ ((31 / 16 : ℝ) * y ^ (1 / 2 : ℝ)) * y ^ (3 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hy0.le _)
          _ = (31 / 16 : ℝ) * y ^ (2 : ℕ) := by
              rw [mul_assoc, ← Real.rpow_add hy0, show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num,
                Real.rpow_two]
      · simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 31 / 16)]
        rw [lintegral_const_mul _ (by fun_prop),
          lintegral_ofReal_poly_Ioo (by norm_num) (by fun_prop) (fun y _ ↦ sq_nonneg y),
          integral_pow, ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
    exact (add_le_add hb1 hb2).trans (by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num))
  rw [hV0]
  exact hVhalf.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.2 (by norm_num))

/-! ### Part 3: Funk–Hecke spherical slice formula -/

/-- Funk–Hecke spherical slice formula: for `2 ≤ n` and unit vectors `x₁, x₂ ∈ S^{n-1}`, the
spherical integral `∫_{S^{n-1}} φ(⟪x₁, y⟫) dσ(y)` is independent of `x₁` and equals
`ω_{n-2} ∫_{-1}^1 φ(t) (1 - t^2)^{(n-3)/2} dt`. -/
theorem funk_hecke_sphere_constant_and_integral {n : ℕ} (hn : 2 ≤ n)
    (x₁ x₂ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {φ : ℝ → ℝ}
    (hφ : Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      φ ⟪(x₁ : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫)
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) :
    (∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        φ ⟪(x₁ : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        φ ⟪(x₂ : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) ∧
    (∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        φ ⟪(x₁ : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      (volume : Measure (EuclideanSpace ℝ (Fin (n - 1)))).toSphere.real univ *
        ∫ t in (-1 : ℝ)..1, φ t * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)) :=
  ⟨integral_toSphere_inner_eq_const x₁ x₂ φ, intervalIntegral_toSphere_inner hn x₁ hφ⟩

/-- Extended-nonnegative Funk–Hecke spherical slice formula on `S^{n-1}` (`2 ≤ n`). -/
theorem funk_hecke_sphere_lintegral {n : ℕ} (hn : 2 ≤ n)
    (x₁ x₂ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    (∫⁻ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        φ ⟪(x₁ : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ∫⁻ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        φ ⟪(x₂ : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) ∧
    (∫⁻ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        φ ⟪(x₁ : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      (volume : Measure (EuclideanSpace ℝ (Fin (n - 1)))).toSphere univ *
        ∫⁻ t in Ioo (-1 : ℝ) 1,
          φ t * ENNReal.ofReal ((1 - t ^ 2) ^ (((n : ℝ) - 3) / 2))) :=
  ⟨lintegral_toSphere_inner_eq_const x₁ x₂ φ, lintegral_toSphere_inner hn x₁ hφ⟩

end Papers.arxiv_2607_05928

end
