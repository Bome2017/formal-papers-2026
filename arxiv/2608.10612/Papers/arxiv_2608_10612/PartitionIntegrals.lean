module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Wang, "Morrey's Derivation of
   Hydrodynamics from Statistical Mechanics: A Modern Exposition", arXiv:2608.10612,
   https://arxiv.org/abs/2608.10612. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2608_10612.APrioriBounds
public import Papers.arxiv_2608_10612.OneCellFactorization

import PaperLib.Analysis.Convex.ConvexConvergence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Partition Integrals, Rescaling, and Upper Bounds

Formalization of the first part of Section 6.1 (the correlation function `g_{Nkl}`, root factor
`D_{Nkl}`, exact rescaling `(6.15)`/`(6.24)` with counterexample, auxiliary repulsion series
`morreyPhiSeries` and `tauZero`, product bound `(6.11)`–`(6.12)`, and the upper bounds of
Lemma 6.2a `(6.6)`–`(6.7)`) of *Morrey's Derivation of Hydrodynamics from Statistical Mechanics:
A Modern Exposition* (`arXiv:2608.10612`, Section 6.1) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.10612».g_Nkl`, `Papers.«arxiv-2608.10612».D_Nkl`: shifted-coordinate
  correlation ratio `(5.22)` and root configuration factor `D_{Nkl}`.
* `Papers.«arxiv-2608.10612».C_Nkl_pow_eq_zero_rescaled`,
  `Papers.«arxiv-2608.10612».C_Nkl_eq_zero_rescaled`,
  `Papers.«arxiv-2608.10612».not_C_Nkl_eq_zero_rescaled_without_factor`: exact rescaling identity
  `(6.15)`/`(6.24)` with the required `1 - l / N` factor on `b` and counterexample without it.
* `Papers.«arxiv-2608.10612».morreyPhiSeries`, `Papers.«arxiv-2608.10612».posPartPhi`,
  `Papers.«arxiv-2608.10612».tauZero`, `Papers.«arxiv-2608.10612».morreyPhiSeries_one_eq`,
  `Papers.«arxiv-2608.10612».prod_one_sub_div_mul_ge_exp`,
  `Papers.«arxiv-2608.10612».one_sub_exp_wPos_step`: auxiliary series and inductive product bounds
  `(6.9)`–`(6.12)`.
* `Papers.«arxiv-2608.10612».C_Nkl_pow_le`, `Papers.«arxiv-2608.10612».D_Nkl_pow_le`: upper bounds
  `(6.6)`–`(6.7)` of Lemma 6.2a.

## Source correspondence

* `main.tex` (`arXiv:2608.10612`):
  - `(6.6)`–`(6.7)` upper bounds, `(6.9)`–`(6.12)`, `(6.15)`/`(6.24)` (lines 1760–1964,
    2205–2213): `g_Nkl` through `one_sub_exp_wPos_step`.

## Formalization notes

* Equations `(6.15)` and `(6.24)` (lines 1954–1957, 2207–2210) omit the factor `(1 - l / N)` on
  the second argument `b` (`not_C_Nkl_eq_zero_rescaled_without_factor`); see
  `Papers/arxiv-2608.10612/README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Metric Real Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2608_10612

/-! ### 1. Correlation `g_Nkl`, Root Factor `D_Nkl`, and Exact Rescaling `(6.15)`/`(6.24)` -/

/-- Shifted-coordinate finite-`N` correlation function `g_{Nkl}` in `(5.22)`. -/
def g_Nkl (N : ℕ) (k : ℝ) (l : ℕ) (K ε : ℝ) (Φ : ℝ → ℝ) (R : Set Space3)
    (x : Space3) (ξ : Fin l → Space3) (b : ℝ) : ℝ :=
  gamma_Nkl N k l K ε Φ R (fun j ↦ x + ε • ξ j) b

theorem g_Nkl_def (N : ℕ) (k : ℝ) (l : ℕ) (K ε : ℝ) (Φ : ℝ → ℝ) (R : Set Space3)
    (x : Space3) (ξ : Fin l → Space3) (b : ℝ) :
    g_Nkl N k l K ε Φ R x ξ b = gamma_Nkl N k l K ε Φ R (fun j ↦ x + ε • ξ j) b := rfl

/-- Root configuration factor `D_{N,k,l} = (D_{N,k,l}^{n-k})^{1/(n-k)}`. -/
def D_Nkl (N : ℕ) (k : ℝ) (l : ℕ) (K ε : ℝ) (Φ : ℝ → ℝ) (R : Set Space3)
    (x₀ : Config3 l) (b : ℝ) : ℝ :=
  (D_Nkl_pow N k l K ε Φ R x₀ b) ^ ((3 * (N : ℝ) / 2 - k)⁻¹)

theorem D_Nkl_def (N : ℕ) (k : ℝ) (l : ℕ) (K ε : ℝ) (Φ : ℝ → ℝ) (R : Set Space3)
    (x₀ : Config3 l) (b : ℝ) :
    D_Nkl N k l K ε Φ R x₀ b =
      (D_Nkl_pow N k l K ε Φ R x₀ b) ^ ((3 * (N : ℝ) / 2 - k)⁻¹) := rfl

/-- Exact finite-`N` rescaling identity for `C_Nkl_pow` corresponding to `(6.15)`/`(6.24)`,
retaining the necessary `(1 - l / N)` factor on `b`. -/
theorem C_Nkl_pow_eq_zero_rescaled {N l : ℕ} (hl : l ≤ N) (k K ε : ℝ) (Φ : ℝ → ℝ)
    (R : Set Space3) (b : ℝ) :
    C_Nkl_pow N k l K ε Φ R b =
      C_Nkl_pow (N - l) (k - 3 * (l : ℝ) / 2) 0 K ε Φ R (b * (1 - (l : ℝ) / (N : ℝ))) := by
  rw [C_Nkl_pow_def, C_Nkl_pow_def]; simp only [Nat.sub_zero]
  have hsub : ((N - l : ℕ) : ℝ) = (N : ℝ) - (l : ℝ) := Nat.cast_sub hl
  rw [show 3 * ((N - l : ℕ) : ℝ) / 2 - (k - 3 * (l : ℝ) / 2) = 3 * (N : ℝ) / 2 - k by
    rw [hsub]; ring]
  rcases eq_or_lt_of_le hl with rfl | hlt
  · have hw0 : ∀ y : Config3 (l - l), W_Nl_free K ε Φ y = 0 := fun y ↦ by
      rw [W_Nl_free_def, Finset.sum_eq_zero, mul_zero]; intro i _; exact absurd i.isLt (by omega)
    simp_rw [hw0, mul_zero]
  · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hl_lt : (l : ℝ) < N := by exact_mod_cast hlt
    rw [show b / (3 * (N : ℝ) / 2) =
        b * (1 - (l : ℝ) / (N : ℝ)) / (3 * ((N - l : ℕ) : ℝ) / 2) by
      rw [hsub]; field_simp [hN0, show (N : ℝ) - (l : ℝ) ≠ 0 by linarith]]

/-- Exact finite-`N` rescaling identity `(6.15)`/`(6.24)` for `C_Nkl` with `(1 - l / N)` on
`b`. -/
theorem C_Nkl_eq_zero_rescaled {N l : ℕ} (hl : l ≤ N) (k K ε : ℝ) (Φ : ℝ → ℝ)
    (R : Set Space3) (b : ℝ) :
    C_Nkl N k l K ε Φ R b =
      C_Nkl (N - l) (k - 3 * (l : ℝ) / 2) 0 K ε Φ R (b * (1 - (l : ℝ) / (N : ℝ))) := by
  rw [C_Nkl_def, C_Nkl_def, C_Nkl_pow_eq_zero_rescaled hl]
  have hsub : ((N - l : ℕ) : ℝ) = (N : ℝ) - (l : ℝ) := Nat.cast_sub hl
  rw [show 3 * ((N - l : ℕ) : ℝ) / 2 - (k - 3 * (l : ℝ) / 2) = 3 * (N : ℝ) / 2 - k by
    rw [hsub]; ring]

/-! ### 2. Measure, Measurability, and Product-Set Helpers -/

private lemma measure_pi_config3 (m : ℕ) (R : Set Space3) :
    volume (Set.pi Set.univ (fun _ : Fin m ↦ R)) = volume R ^ m := by
  rw [volume_pi, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem volume_real_pi_config3 (m : ℕ) (R : Set Space3) :
    volume.real (Set.pi Set.univ (fun _ : Fin m ↦ R)) = volume.real R ^ m := by
  rw [Measure.real_def, measure_pi_config3, ENNReal.toReal_pow, ← Measure.real_def]

theorem volume_lt_top_of_real_pos {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : 0 < μ.real s) : μ s < ⊤ :=
  lt_top_iff_ne_top.mpr fun h ↦ by
    rw [Measure.real_def, h, ENNReal.toReal_top] at hs; exact hs.false

theorem fact_volume_pi_lt_top (m : ℕ) {R : Set Space3} (hR : 0 < volume.real R) :
    Fact (volume (Set.pi Set.univ (fun _ : Fin m ↦ R)) < ⊤) :=
  ⟨by rw [measure_pi_config3]; exact ENNReal.pow_lt_top (volume_lt_top_of_real_pos hR)⟩

theorem volume_real_ball_pos {r : ℝ} (hr : 0 < r) (c : Space3) :
    0 < volume.real (Metric.ball c r) := by
  rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal (by positivity)]
  positivity

private lemma volume_coord_eq_zero {m : ℕ} (j : Fin (m + 1)) (f : (Fin m → Space3) → Space3)
    (hf : Measurable f) : volume {y : Config3 (m + 1) | y j = f (j.removeNth y)} = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Space3) j
  have hm := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ Space3) j
  let s : Set (Space3 × (Fin m → Space3)) := {p | p.1 = f p.2}
  have hs : MeasurableSet s := ((measurable_fst.sub (hf.comp measurable_snd))
    (measurableSet_singleton 0)).congr (by ext ⟨x, z⟩; simp [s, sub_eq_zero])
  rw [show {y : Config3 (m + 1) | y j = f (j.removeNth y)} = e ⁻¹' s from rfl,
    hm.measure_preimage hs.nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_apply_symm hs]
  simp [show ∀ z, volume ((fun x : Space3 ↦ (x, z)) ⁻¹' s) = 0 from fun z ↦ by
    rw [show (fun x : Space3 ↦ (x, z)) ⁻¹' s = {f z} from by ext x; simp [s], measure_singleton]]

theorem ae_injective_config3 (m : ℕ) : ∀ᵐ y : Config3 m ∂volume, Function.Injective y := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact Eventually.of_forall fun _ i _ ↦ i.elim0
  · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
    have hunion : {y : Config3 (m' + 1) | ¬ Function.Injective y} =
        ⋃ p ∈ (Finset.univ.offDiag : Finset (Fin (m' + 1) × Fin (m' + 1))),
          {y : Config3 (m' + 1) | y p.1 = y p.2} := by
      ext y; simp [Function.Injective, and_comm]
    rw [ae_iff, hunion]; simp_rw [← Finset.mem_coe]
    refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun p hp ↦ ?_
    obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq (Finset.mem_offDiag.mp hp).2.2.symm
    rw [show {y : Config3 (m' + 1) | y p.1 = y p.2} =
        {y : Config3 (m' + 1) | y p.1 = (p.1.removeNth y) j'} by
      ext y; simp [← hj', Fin.removeNth]]
    exact volume_coord_eq_zero p.1 (fun z ↦ z j') (measurable_pi_apply j')

theorem ae_disjoint_config3 (l m : ℕ) (x₀ : Config3 l) :
    ∀ᵐ y : Config3 m ∂volume, ∀ (i : Fin l) (j : Fin m), y j ≠ x₀ i := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact Eventually.of_forall fun _ _ j ↦ j.elim0
  · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
    rw [ae_iff, show {y : Config3 (m' + 1) | ¬ ∀ (i : Fin l) (j : Fin (m' + 1)), y j ≠ x₀ i} =
        ⋃ (i : Fin l) (j : Fin (m' + 1)), {y : Config3 (m' + 1) | y j = x₀ i} by ext y; simp]
    simp_rw [measure_iUnion_null_iff]
    exact fun i j ↦ volume_coord_eq_zero j (fun _ ↦ x₀ i) measurable_const

theorem continuous_posPart_rpow {p : ℝ} (hp : 0 ≤ p) :
    Continuous fun t : ℝ ↦ posPart t ^ p := by
  simp_rw [posPart_def]
  rcases hp.eq_or_lt with rfl | hp'
  · simpa using continuous_const
  · exact (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hp'.le

theorem hasMorreyPairPotential_continuousOn {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) : ContinuousOn Φ (Ioi 0) :=
  fun r hr ↦ (((hasMorreyPairPotential_iff Φ Φ' s δ).mp hΦ).2.2.1 r
    hr).continuousAt.continuousWithinAt

private lemma measurable_piecewise_Ioi {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) :
    Measurable fun r : ℝ ↦ if 0 < r then f r else 0 :=
  hf.measurable_piecewise (f := f) (g := 0) continuousOn_const measurableSet_Ioi

theorem hasMorreyPairPotential_bddBelow {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) : ∃ m ≥ 0, ∀ r > 0, -m ≤ Φ r := by
  obtain ⟨hs, _, _, _, hzero, hinf, _⟩ := (hasMorreyPairPotential_iff Φ Φ' s δ).mp hΦ
  obtain ⟨r₀, hr₀, hr₀_sub⟩ :=
    (nhdsGT_basis_Ioc (0 : ℝ)).mem_iff.mp (hzero (eventually_ge_atTop 1))
  obtain ⟨r₁, hr₁⟩ := Metric.tendsto_atTop.mp hinf 1 zero_lt_one
  obtain ⟨b₀, hb₀⟩ := isCompact_Icc.bddBelow_image ((hasMorreyPairPotential_continuousOn hΦ).mono
    fun r (hr : r ∈ Icc r₀ (max r₀ r₁)) ↦ hr₀.trans_le hr.1)
  refine ⟨max 0 (max (r₀ ^ (-s)) (-b₀)), le_max_left _ _, fun r hr ↦ ?_⟩
  rcases le_or_gt r r₀ with h1 | h1
  · have := (mul_nonneg_iff_of_pos_left (Real.rpow_pos_of_pos hr s)).mp
      (zero_le_one.trans (hr₀_sub ⟨hr, h1⟩))
    linarith [le_max_left (0 : ℝ) (max (r₀ ^ (-s)) (-b₀))]
  · rcases le_or_gt r (max r₀ r₁) with h2 | h2
    · linarith [hb₀ ⟨r, ⟨h1.le, h2⟩, rfl⟩, le_max_right (0 : ℝ) (max (r₀ ^ (-s)) (-b₀)),
        le_max_right (r₀ ^ (-s)) (-b₀)]
    · have hdist : |r ^ s * Φ r| < 1 := by
        simpa [Real.dist_eq] using hr₁ r ((le_max_right r₀ r₁).trans h2.le)
      have hmul := mul_le_mul_of_nonneg_left (abs_lt.mp hdist).1.le
        (Real.rpow_pos_of_pos hr (-s)).le
      rw [← mul_assoc, ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_mul] at hmul
      have hrpow := Real.rpow_le_rpow_of_nonpos hr₀ h1.le (z := -s) (by linarith)
      linarith [le_max_right (0 : ℝ) (max (r₀ ^ (-s)) (-b₀)), le_max_left (r₀ ^ (-s)) (-b₀)]

theorem aestronglyMeasurable_wFree {m : ℕ} (K ε : ℝ) {Φ : ℝ → ℝ}
    (hΦ : ContinuousOn Φ (Ioi 0)) (hε : 0 < ε) (S : Set (Config3 m)) :
    AEStronglyMeasurable (W_Nl_free K ε Φ) (volume.restrict S) := by
  let Φ₀ : ℝ → ℝ := fun r ↦ if 0 < r then Φ r else 0
  have hW₀ : Measurable fun y : Config3 m ↦ K * ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
      Φ₀ (‖y i - y j‖ / ε) :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      (measurable_piecewise_Ioi hΦ).comp (((continuous_pi_iff.mp continuous_id i).sub
        (continuous_pi_iff.mp continuous_id j)).norm.div_const ε).measurable)
  refine hW₀.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_of_ae (ae_injective_config3 m)] with y hy
  rw [W_Nl_free_def]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  simp [Φ₀, div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦
    (Finset.mem_erase.mp hj).1 (hy h).symm)) hε]

theorem aestronglyMeasurable_wCross {l m : ℕ} (K ε : ℝ) {Φ : ℝ → ℝ}
    (hΦ : ContinuousOn Φ (Ioi 0)) (hε : 0 < ε) (x₀ : Config3 l) (S : Set (Config3 m)) :
    AEStronglyMeasurable (W_Nl_cross K ε Φ x₀) (volume.restrict S) := by
  let Φ₀ : ℝ → ℝ := fun r ↦ if 0 < r then Φ r else 0
  have hW₀ : Measurable fun y : Config3 m ↦ 2 * K * ∑ i : Fin l, ∑ j : Fin m,
      Φ₀ (‖x₀ i - y j‖ / ε) :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      (measurable_piecewise_Ioi hΦ).comp ((continuous_const.sub
        (continuous_pi_iff.mp continuous_id j)).norm.div_const ε).measurable)
  refine hW₀.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_of_ae (ae_disjoint_config3 l m x₀)] with y hy
  rw [W_Nl_cross_def]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Φ₀, div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hy i j).symm)) hε]

theorem integrableOn_posPart_energy {m : ℕ} {R : Set Space3} {W : Config3 m → ℝ}
    {M c p : ℝ}
    (hW_meas : AEStronglyMeasurable W (volume.restrict (Set.pi Set.univ (fun _ : Fin m ↦ R))))
    (hW_lb : ∀ᵐ y ∂(volume.restrict (Set.pi Set.univ (fun _ : Fin m ↦ R))), -M ≤ W y)
    (hM : 0 ≤ M) (hc : 0 ≤ c) (hp : 0 ≤ p) (hR_pos : 0 < volume.real R) :
    IntegrableOn (fun y ↦ posPart (1 - c * W y) ^ p) (Set.pi Set.univ (fun _ : Fin m ↦ R)) := by
  have h_fin := fact_volume_pi_lt_top m hR_pos
  refine (integrable_const ((1 + c * M) ^ p)).mono'
    ((continuous_posPart_rpow hp).comp_aestronglyMeasurable
      (aestronglyMeasurable_const.sub (hW_meas.const_mul c))) ?_
  filter_upwards [hW_lb] with y hy
  have h1 : posPart (1 - c * W y) ≤ 1 + c * M := by
    rw [posPart_def]; exact max_le (by nlinarith) (by positivity)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (posPart_nonneg _) _)]
  exact Real.rpow_le_rpow (posPart_nonneg _) h1 hp

theorem wFree_fin_two_eq {K ε : ℝ} {Φ : ℝ → ℝ} (y : Config3 2) :
    W_Nl_free K ε Φ y = 2 * K * Φ (‖y 0 - y 1‖ / ε) := by
  rw [W_Nl_free_def, Fin.sum_univ_two, show (Finset.univ.erase (0 : Fin 2)) = {1} by decide,
    show (Finset.univ.erase (1 : Fin 2)) = {0} by decide, Finset.sum_singleton,
    Finset.sum_singleton, norm_sub_rev (y 1) (y 0)]; ring

theorem setIntegral_pos_of_open_sub {m : ℕ} {R : Set Space3} {U : Set (Config3 m)}
    {f : Config3 m → ℝ} (hU_sub : U ⊆ Set.pi Set.univ (fun _ : Fin m ↦ R))
    (hU_meas : MeasurableSet U) (hU_pos : 0 < volume.real U) (hf_nn : ∀ y, 0 ≤ f y)
    (hf_int : IntegrableOn f (Set.pi Set.univ (fun _ : Fin m ↦ R)))
    {c : ℝ} (hc : 0 < c) (hf_U : ∀ y ∈ U, c ≤ f y) :
    0 < ∫ y in Set.pi Set.univ (fun _ : Fin m ↦ R), f y := by
  have h1 : c * volume.real U ≤ ∫ y in U, f y := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const (hs := (volume_lt_top_of_real_pos hU_pos).ne))
      (hf_int.mono_set hU_sub) hU_meas hf_U
  linarith [mul_pos hc hU_pos,
    setIntegral_mono_set hf_int (Eventually.of_forall hf_nn) hU_sub.eventuallySubset]

/-- Counterexample showing `(6.15)` / `(6.24)` fails when the `(1 - l / N)` factor on `b` is
omitted, even for the canonical Morrey pair potential `Φ(r) = r^(-4)`. -/
theorem not_C_Nkl_eq_zero_rescaled_without_factor :
    let Φ : ℝ → ℝ := fun r ↦ r ^ (-4 : ℝ)
    let Φ' : ℝ → ℝ := fun r ↦ -4 * r ^ (-5 : ℝ)
    let R : Set Space3 := Metric.ball (0 : Space3) 2
    HasMorreyPairPotential Φ Φ' (7 / 2) 4 ∧
      C_Nkl 2 (0 - 3 * (1 : ℝ) / 2) 0 1 1 Φ R 384 < C_Nkl 3 0 1 1 1 Φ R 384 := by
  let Φ : ℝ → ℝ := fun r ↦ r ^ (-4 : ℝ)
  let Φ' : ℝ → ℝ := fun r ↦ -4 * r ^ (-5 : ℝ)
  let R : Set Space3 := Metric.ball (0 : Space3) 2
  have hΦ : HasMorreyPairPotential Φ Φ' (7 / 2) 4 := by
    simpa only [Φ, Φ', show (7 / 2 : ℝ) = (3 + 4) / 2 by norm_num,
      show (fun r : ℝ ↦ -4 * r ^ (-5 : ℝ)) = fun r ↦ -(4 : ℝ) * r ^ (-(4 : ℝ) - 1) by
        ext r; norm_num] using hasMorreyPairPotential_rpow_neg (σ := 4) (by norm_num)
  refine ⟨hΦ, ?_⟩
  let S : Set (Config3 2) := Set.pi Set.univ (fun _ : Fin 2 ↦ R)
  have hR_pos : 0 < volume.real R := volume_real_ball_pos (by norm_num) 0
  have hleft0 : C_Nkl 2 (0 - 3 * (1 : ℝ) / 2) 0 1 1 Φ R 384 = 0 := by
    rw [C_Nkl_def, C_Nkl_pow_def]; simp only [Nat.sub_zero]
    have hae : ∀ᵐ y ∂(volume.restrict S),
        posPart (1 - 384 / (3 * ((2 : ℕ) : ℝ) / 2) * W_Nl_free 1 1 Φ y) ^
          (3 * ((2 : ℕ) : ℝ) / 2 - (0 - 3 * (1 : ℝ) / 2)) = 0 := by
      filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_ball),
        ae_restrict_of_ae (ae_injective_config3 2)] with y hy hy_inj
      have hy0 : ‖y 0‖ < 2 := by simpa [S, R, Metric.mem_ball] using hy 0 (mem_univ 0)
      have hy1 : ‖y 1‖ < 2 := by simpa [S, R, Metric.mem_ball] using hy 1 (mem_univ 1)
      have hpos : 0 < ‖y 0 - y 1‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ Fin.zero_ne_one (hy_inj h))
      have hpow : (4 : ℝ) ^ (-4 : ℝ) ≤ ‖y 0 - y 1‖ ^ (-4 : ℝ) := Real.rpow_le_rpow_of_nonpos hpos
        ((norm_sub_le (y 0) (y 1)).trans (by linarith)) (by norm_num)
      have h4 : (4 : ℝ) ^ (-4 : ℝ) = (256 : ℝ)⁻¹ := by norm_num
      have hW : 2 * (256 : ℝ)⁻¹ ≤ W_Nl_free 1 1 Φ y := by
        rw [wFree_fin_two_eq, div_one, mul_one]; dsimp only [Φ]
        exact mul_le_mul_of_nonneg_left (h4 ▸ hpow) (by norm_num)
      have h128 : (384 : ℝ) / (3 * ((2 : ℕ) : ℝ) / 2) = 128 := by norm_num
      rw [h128]
      rw [posPart_of_nonpos (by linarith [hW]), Real.zero_rpow (by norm_num)]
    rw [integral_eq_zero_of_ae hae, mul_zero, Real.zero_rpow (by norm_num)]
  rw [hleft0]
  let e1 : Space3 := EuclideanSpace.single 0 (1 : ℝ)
  have he1 : ‖e1‖ = 1 := by simp [e1, PiLp.norm_single]
  let c0 : Space3 := -(19 / 10 : ℝ) • e1; let c1 : Space3 := (19 / 10 : ℝ) • e1
  let U : Set (Config3 2) := Set.pi Set.univ fun i : Fin 2 ↦
    if i = 0 then Metric.ball c0 (1 / 20) else Metric.ball c1 (1 / 20)
  have hc0 : ‖c0‖ = 19 / 10 := by simp [c0, norm_smul, he1]
  have hc1 : ‖c1‖ = 19 / 10 := by simp [c1, norm_smul, he1]
  have hU_sub : U ⊆ S := fun y hy i _ ↦ by
    have hbd (a b : Space3) (hab : ‖a - b‖ < 1 / 20) (hb : ‖b‖ = 19 / 10) : ‖a‖ < 2 := by
      have hna := norm_add_le (a - b) b; rw [sub_add_cancel] at hna; linarith
    have hyi := hy i (mem_univ i); fin_cases i
    · simpa [R, Metric.mem_ball] using hbd (y 0) c0
        (by simpa [U, Metric.mem_ball, dist_eq_norm] using hyi) hc0
    · simpa [R, Metric.mem_ball] using hbd (y 1) c1
        (by simpa [U, Metric.mem_ball, dist_eq_norm] using hyi) hc1
  have hU_pos : 0 < volume.real U := by
    rw [Measure.real_def, volume_pi, Measure.pi_pi, Fin.prod_univ_two]
    simp only [↓reduceIte, Fin.reduceEq, ENNReal.toReal_mul, ← Measure.real_def]
    exact mul_pos (volume_real_ball_pos (by norm_num) c0) (volume_real_ball_pos (by norm_num) c1)
  have hg_int := integrableOn_posPart_energy (M := 1) (c := 384 / (3 * ((3 : ℕ) : ℝ) / 2))
    (p := 3 * ((3 : ℕ) : ℝ) / 2 - 0)
    (aestronglyMeasurable_wFree 1 1 (hasMorreyPairPotential_continuousOn hΦ) one_pos S)
    (Eventually.of_forall fun y ↦ (by norm_num : (-1 : ℝ) ≤ 0).trans
      (by rw [wFree_fin_two_eq]; dsimp only [Φ]; positivity)) zero_le_one (by norm_num)
    (by norm_num) hR_pos
  have hg_U : ∀ y ∈ U, (1 / 20 : ℝ) ^ (9 / 2 : ℝ) ≤
      posPart (1 - 384 / (3 * ((3 : ℕ) : ℝ) / 2) * W_Nl_free 1 1 Φ y) ^
        (3 * ((3 : ℕ) : ℝ) / 2 - 0) := fun y hy ↦ by
    have h0 : ‖y 0 - c0‖ < 1 / 20 := by simpa [U, dist_eq_norm] using hy 0 (mem_univ 0)
    have h1 : ‖y 1 - c1‖ < 1 / 20 := by simpa [U, dist_eq_norm] using hy 1 (mem_univ 1)
    have h38 : ‖c1 - c0‖ = 38 / 10 := by
      dsimp only [c0, c1]; rw [neg_smul, sub_neg_eq_add, ← add_smul, norm_smul, he1]; norm_num
    have htri : ‖c1 - c0‖ ≤ ‖y 1 - c1‖ + ‖y 0 - y 1‖ + ‖y 0 - c0‖ :=
      calc ‖c1 - c0‖ = ‖(c1 - y 1) + (y 1 - y 0) + (y 0 - c0)‖ := congrArg norm (by abel)
        _ ≤ ‖(c1 - y 1) + (y 1 - y 0)‖ + ‖y 0 - c0‖ := norm_add_le _ _
        _ ≤ ‖y 1 - c1‖ + ‖y 0 - y 1‖ + ‖y 0 - c0‖ := by
          gcongr
          exact (norm_add_le _ _).trans_eq (by rw [norm_sub_rev (y 1) (y 0), norm_sub_rev])
    have h37 : (37 / 10 : ℝ) ^ (-4 : ℝ) = 10000 / 1874161 := by norm_num
    have hW_le : W_Nl_free 1 1 Φ y ≤ 2 * (10000 / 1874161 : ℝ) := by
      rw [wFree_fin_two_eq, div_one, mul_one, ← h37]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by norm_num)
        (by linarith) (by norm_num)) (by norm_num)
    have h256 : (384 : ℝ) / (3 * ((3 : ℕ) : ℝ) / 2) = 256 / 3 := by norm_num
    have hpos_ge : 1 / 20 ≤ 1 - 384 / (3 * ((3 : ℕ) : ℝ) / 2) * W_Nl_free 1 1 Φ y := by
      rw [h256]; linarith
    rw [show 3 * ((3 : ℕ) : ℝ) / 2 - 0 = (9 / 2 : ℝ) by norm_num, posPart_of_nonneg (by linarith)]
    exact Real.rpow_le_rpow (by norm_num) hpos_ge (by norm_num)
  have hint_pos := setIntegral_pos_of_open_sub hU_sub
    (MeasurableSet.univ_pi fun i ↦ by split_ifs <;> exact measurableSet_ball) hU_pos
    (fun _ ↦ Real.rpow_nonneg (posPart_nonneg _) _) hg_int (by positivity) hg_U
  rw [C_Nkl_def, C_Nkl_pow_def]
  exact Real.rpow_pos_of_pos (mul_pos (Real.rpow_pos_of_pos hR_pos _) hint_pos) _

/-! ### 3. Auxiliary Series `morreyPhiSeries`, `tauZero`, and Product Bound `(6.11)`–`(6.12)` -/

/-- Auxiliary power series `φ(h) = ∑_{ν=1}^∞ h^ν / (ν (ν + 1))` appearing in Lemma 6.2a. -/
def morreyPhiSeries (h : ℝ) : ℝ :=
  ∑' ν : ℕ, h ^ (ν + 1) / (((ν + 1 : ℕ) : ℝ) * ((ν + 2 : ℕ) : ℝ))

theorem morreyPhiSeries_def (h : ℝ) :
    morreyPhiSeries h = ∑' ν : ℕ, h ^ (ν + 1) / (((ν + 1 : ℕ) : ℝ) * ((ν + 2 : ℕ) : ℝ)) := rfl

/-- Positive part `Φ₀(r) = max (Φ r) 0` of the pair potential. -/
def posPartPhi (Φ : ℝ → ℝ) (r : ℝ) : ℝ := max (Φ r) 0

theorem posPartPhi_def (Φ : ℝ → ℝ) (r : ℝ) : posPartPhi Φ r = max (Φ r) 0 := rfl

/-- Mayer-type repulsion integral `τ₀(K, b, Φ) = ∫_{ℝ³} (1 - exp(-2 K b Φ₀(‖ξ‖))) dξ`. -/
def tauZero (K b : ℝ) (Φ : ℝ → ℝ) : ℝ :=
  ∫ ξ : Space3, (1 - Real.exp (-2 * K * b * posPartPhi Φ ‖ξ‖))

theorem tauZero_def (K b : ℝ) (Φ : ℝ → ℝ) :
    tauZero K b Φ = ∫ ξ : Space3, (1 - Real.exp (-2 * K * b * posPartPhi Φ ‖ξ‖)) := rfl

private lemma hasSum_inv_mul_succ :
    HasSum (fun ν : ℕ ↦ (1 : ℝ) / ((ν + 1 : ℕ) : ℝ) - 1 / ((ν + 2 : ℕ) : ℝ)) 1 := by
  have hsum : ∀ M : ℕ, ∑ ν ∈ Finset.range M,
      ((1 : ℝ) / ((ν + 1 : ℕ) : ℝ) - 1 / ((ν + 2 : ℕ) : ℝ)) = 1 - ((M : ℝ) + 1)⁻¹ := fun M ↦ by
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, ih]; push_cast; field_simp; ring
  have htend : Tendsto (fun M : ℕ ↦ ∑ ν ∈ Finset.range M,
      ((1 : ℝ) / ((ν + 1 : ℕ) : ℝ) - 1 / ((ν + 2 : ℕ) : ℝ))) atTop (𝓝 1) := by
    simp_rw [hsum]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun ν ↦ sub_nonneg.mpr
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.le_succ _))) 1).mpr htend

private lemma summable_morreyPhiSeries {h : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1) :
    Summable fun ν : ℕ ↦ h ^ (ν + 1) / (((ν + 1 : ℕ) : ℝ) * ((ν + 2 : ℕ) : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun ν ↦ ?_)
    hasSum_inv_mul_succ.summable
  exact (div_le_div_of_nonneg_right (pow_le_one₀ hh hh1) (by positivity)).trans_eq
    (by push_cast; field_simp; ring)

/-- Value `φ(1) = 1` of the auxiliary series. -/
theorem morreyPhiSeries_one_eq : morreyPhiSeries 1 = 1 := by
  rw [morreyPhiSeries_def, show (fun ν : ℕ ↦
      (1 : ℝ) ^ (ν + 1) / (((ν + 1 : ℕ) : ℝ) * ((ν + 2 : ℕ) : ℝ))) =
      fun ν : ℕ ↦ 1 / ((ν + 1 : ℕ) : ℝ) - 1 / ((ν + 2 : ℕ) : ℝ) by
    ext ν; push_cast; field_simp; ring]
  exact hasSum_inv_mul_succ.tsum_eq

theorem morreyPhiSeries_nonneg {h : ℝ} (hh : 0 ≤ h) : 0 ≤ morreyPhiSeries h := by
  rw [morreyPhiSeries_def]; exact tsum_nonneg fun _ ↦ by positivity

theorem morreyPhiSeries_le_one {h : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1) : morreyPhiSeries h ≤ 1 := by
  rw [← morreyPhiSeries_one_eq, morreyPhiSeries_def, morreyPhiSeries_def]
  exact Summable.tsum_le_tsum (fun _ ↦ div_le_div_of_nonneg_right
    ((pow_le_one₀ hh hh1).trans_eq (one_pow _).symm) (by positivity))
    (summable_morreyPhiSeries hh hh1) (summable_morreyPhiSeries zero_le_one le_rfl)

private lemma sum_range_pow_le_div {N : ℕ} (hN : 0 < N) (k : ℕ) :
    ∑ j ∈ Finset.range N, ((j : ℝ) / (N : ℝ)) ^ k ≤ (N : ℝ) / ((k + 1 : ℕ) : ℝ) := by
  have hstep : ∀ j : ℕ, ((k + 1 : ℕ) : ℝ) * (j : ℝ) ^ k ≤
      ((j + 1 : ℕ) : ℝ) ^ (k + 1) - (j : ℝ) ^ (k + 1) := fun j ↦ by
    have hbin := add_pow (j : ℝ) (1 : ℝ) (k + 1)
    rw [show ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 by push_cast; ring, hbin, Finset.sum_range_succ]
    have h1 := Finset.single_le_sum (s := Finset.range (k + 1))
      (f := fun m ↦ (j : ℝ) ^ m * (1 : ℝ) ^ (k + 1 - m) * ↑((k + 1).choose m))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, one_pow,
      Nat.choose_succ_self_right, Nat.cast_add] at h1 ⊢
    linarith
  have htel : ∑ j ∈ Finset.range N, (((j + 1 : ℕ) : ℝ) ^ (k + 1) - (j : ℝ) ^ (k + 1)) =
      (N : ℝ) ^ (k + 1) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      Finset.sum_range_sub (fun j : ℕ ↦ (j : ℝ) ^ (k + 1)) N
  have hsum : ((k + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range N, (j : ℝ) ^ k ≤ (N : ℝ) ^ (k + 1) := by
    rw [Finset.mul_sum]; exact (Finset.sum_le_sum fun j _ ↦ hstep j).trans_eq htel
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  simp_rw [div_pow, ← Finset.sum_div]
  rw [div_le_div_iff₀ (pow_pos hNpos k) (by positivity)]
  nlinarith [pow_succ' (N : ℝ) k]

/-- Inductive product lower bound `(6.11)`–`(6.12)`:
`∏ j ∈ Ico l N, (1 - (j / N) * h) ≥ exp (-N * φ(h))`. -/
theorem prod_one_sub_div_mul_ge_exp (l N : ℕ) {h : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1) :
    Real.exp (-(N : ℝ) * morreyPhiSeries h) ≤
      ∏ j ∈ Finset.Ico l N, (1 - (j : ℝ) / (N : ℝ) * h) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN; · simp
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hterm_pos : ∀ j ∈ Finset.range N, 0 < 1 - (j : ℝ) / (N : ℝ) * h := fun j hj ↦ by
    have hjN : (j : ℝ) / (N : ℝ) < 1 :=
      (div_lt_one hNpos).mpr (by exact_mod_cast Finset.mem_range.mp hj)
    linarith [mul_le_mul_of_nonneg_left hh1 (by positivity : 0 ≤ (j : ℝ) / (N : ℝ))]
  have hs_j : ∀ j ∈ Finset.range N,
      HasSum (fun ν : ℕ ↦ ((j : ℝ) / (N : ℝ) * h) ^ (ν + 1) / ((ν + 1 : ℕ) : ℝ))
        (-Real.log (1 - (j : ℝ) / (N : ℝ) * h)) := fun j hj ↦ by
    have habs : |(j : ℝ) / (N : ℝ) * h| < 1 := by
      rw [abs_of_nonneg (by positivity)]; linarith [hterm_pos j hj]
    simpa using Real.hasSum_pow_div_log_of_abs_lt_one habs
  have hsum_le : ∑ j ∈ Finset.Ico l N, -Real.log (1 - (j : ℝ) / (N : ℝ) * h) ≤
      (N : ℝ) * morreyPhiSeries h := by
    calc ∑ j ∈ Finset.Ico l N, -Real.log (1 - (j : ℝ) / (N : ℝ) * h)
        ≤ ∑ j ∈ Finset.range N, -Real.log (1 - (j : ℝ) / (N : ℝ) * h) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ Finset.mem_range.mpr
            (Finset.mem_Ico.mp hj).2) fun j hj _ ↦ neg_nonneg.mpr (Real.log_nonpos
              (hterm_pos j hj).le (by linarith [show 0 ≤ (j : ℝ) / N * h by positivity]))
      _ = ∑' ν : ℕ, ∑ j ∈ Finset.range N,
            ((j : ℝ) / (N : ℝ) * h) ^ (ν + 1) / ((ν + 1 : ℕ) : ℝ) := by
          rw [Finset.sum_congr rfl fun j hj ↦ (hs_j j hj).tsum_eq.symm,
            ← Summable.tsum_finsetSum fun j hj ↦ (hs_j j hj).summable]
      _ ≤ ∑' ν : ℕ, (N : ℝ) * (h ^ (ν + 1) / (((ν + 1 : ℕ) : ℝ) * ((ν + 2 : ℕ) : ℝ))) := by
          refine Summable.tsum_le_tsum (fun ν ↦ ?_) (summable_sum fun j hj ↦ (hs_j j hj).summable)
            ((summable_morreyPhiSeries hh hh1).mul_left (N : ℝ))
          have hfac : ∑ j ∈ Finset.range N,
                ((j : ℝ) / (N : ℝ) * h) ^ (ν + 1) / ((ν + 1 : ℕ) : ℝ) =
              (h ^ (ν + 1) / ((ν + 1 : ℕ) : ℝ)) *
                ∑ j ∈ Finset.range N, ((j : ℝ) / (N : ℝ)) ^ (ν + 1) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow]; ring
          rw [hfac]
          exact (mul_le_mul_of_nonneg_left (sum_range_pow_le_div hN (ν + 1))
            (by positivity)).trans_eq (by ring_nf)
      _ = (N : ℝ) * morreyPhiSeries h := by rw [tsum_mul_left, morreyPhiSeries_def]
  have hexp_le : -(N : ℝ) * morreyPhiSeries h ≤
      ∑ j ∈ Finset.Ico l N, Real.log (1 - (j : ℝ) / (N : ℝ) * h) := by
    rw [Finset.sum_neg_distrib] at hsum_le; linarith
  have hprod_eq : Real.exp (∑ j ∈ Finset.Ico l N, Real.log (1 - (j : ℝ) / (N : ℝ) * h)) =
      ∏ j ∈ Finset.Ico l N, (1 - (j : ℝ) / (N : ℝ) * h) := by
    rw [Real.exp_sum]; exact Finset.prod_congr rfl fun j hj ↦
      Real.exp_log (hterm_pos j (Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2))
  exact (Real.exp_le_exp.mpr hexp_le).trans_eq hprod_eq

/-! ### 4. Lemma 6.2a: Upper Bounds `(6.6)`–`(6.7)`, Lower Bounds `(6.8)`, and `k < 0` Erratum -/

private def cellCoord (x : Space3) (α : Fin 3) : ℤ := ⌊x α⌋
private def cellLInf (Δ : Fin 3 → ℤ) : ℕ := max (max (Δ 0).natAbs (Δ 1).natAbs) (Δ 2).natAbs

private lemma morrey_decay_bound {Φ Φ' : ℝ → ℝ} {s δ m : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (hm : ∀ r > 0, -m ≤ Φ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, -Φ r ≤ min m (C * r ^ (-s)) := by
  obtain ⟨hs, _, _, _, _, hinf, _⟩ := (hasMorreyPairPotential_iff Φ Φ' s δ).mp hΦ
  obtain ⟨r₁, hr₁⟩ := Metric.tendsto_atTop.mp hinf 1 zero_lt_one
  let r₂ : ℝ := max 1 r₁; have hr₂_pos : 0 < r₂ := by positivity
  refine ⟨max 1 (m * r₂ ^ s), by positivity, fun r hr ↦ le_min (by linarith [hm r hr]) ?_⟩
  rcases le_or_gt r r₂ with hr_le | hr_gt
  · have hneg := Real.rpow_le_rpow_of_nonpos hr hr_le (z := -s) (by linarith)
    have hmC : m ≤ max 1 (m * r₂ ^ s) * r ^ (-s) := by
      calc m = (m * r₂ ^ s) * r₂ ^ (-s) := by
            rw [mul_assoc, ← Real.rpow_add hr₂_pos, add_neg_cancel, Real.rpow_zero, mul_one]
        _ ≤ max 1 (m * r₂ ^ s) * r ^ (-s) :=
            mul_le_mul (le_max_right _ _) hneg (by positivity) (by positivity)
    linarith [hm r hr]
  · have hdist : |r ^ s * Φ r| < 1 := by
      simpa [Real.dist_eq] using hr₁ r ((le_max_right 1 r₁).trans hr_gt.le)
    have hrs_pos : 0 < r ^ (-s) := Real.rpow_pos_of_pos hr _
    have hmul := mul_le_mul_of_nonneg_left (abs_lt.mp hdist).1.le hrs_pos.le
    rw [← mul_assoc, ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_mul] at hmul
    nlinarith [mul_le_mul_of_nonneg_right (le_max_left 1 (m * r₂ ^ s)) hrs_pos.le]

private lemma cell_diff_bound (u v : Space3) (hd : 2 ≤ cellLInf (cellCoord u - cellCoord v)) :
    ((cellLInf (cellCoord u - cellCoord v) : ℝ) / 2) ≤ ‖u - v‖ := by
  have hcomp : ∀ α : Fin 3, 2 ≤ (cellCoord u α - cellCoord v α).natAbs →
      ((cellCoord u α - cellCoord v α).natAbs : ℝ) / 2 ≤ ‖u - v‖ := fun α hα ↦ by
    have hu1 := Int.floor_le (u α); have hu2 := Int.lt_floor_add_one (u α)
    have hv1 := Int.floor_le (v α); have hv2 := Int.lt_floor_add_one (v α)
    have hnat : ((⌊u α⌋ - ⌊v α⌋).natAbs : ℝ) - 1 ≤ |u α - v α| := by
      rcases le_total ⌊v α⌋ ⌊u α⌋ with hle | hle
      · rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonneg (sub_nonneg.mpr hle), Int.cast_sub]
        exact le_trans (by linarith) (le_abs_self _)
      · rw [show (⌊u α⌋ - ⌊v α⌋).natAbs = (⌊v α⌋ - ⌊u α⌋).natAbs from
          Int.natAbs_neg _ ▸ congrArg Int.natAbs (by ring), ← Int.cast_natCast,
          Int.ofNat_natAbs_of_nonneg (sub_nonneg.mpr hle), Int.cast_sub]
        exact le_trans (by linarith) (neg_le_abs _)
    have h2 : (2 : ℝ) ≤ (⌊u α⌋ - ⌊v α⌋).natAbs := by exact_mod_cast hα
    have hnorm : |u α - v α| ≤ ‖u - v‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) α
    dsimp only [cellCoord]; linarith
  have hex : ∃ α : Fin 3,
      cellLInf (cellCoord u - cellCoord v) = (cellCoord u α - cellCoord v α).natAbs := by
    dsimp only [cellLInf, Pi.sub_apply]
    rcases max_cases (max (cellCoord u 0 - cellCoord v 0).natAbs
        (cellCoord u 1 - cellCoord v 1).natAbs)
        (cellCoord u 2 - cellCoord v 2).natAbs with ⟨h, _⟩ | ⟨h, _⟩
    · rcases max_cases (cellCoord u 0 - cellCoord v 0).natAbs
        (cellCoord u 1 - cellCoord v 1).natAbs with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact ⟨0, h.trans h1⟩
      · exact ⟨1, h.trans h1⟩
    · exact ⟨2, h⟩
  obtain ⟨α, hα⟩ := hex; rw [hα] at hd ⊢; exact hcomp α hd

private lemma summable_lattice_weight {s C₀ m : ℝ} (hs : 3 < s) (hC₀ : 0 ≤ C₀) (hm0 : 0 ≤ m) :
    Summable fun Δ : Fin 3 → ℤ ↦ if cellLInf Δ ≤ 1 then m else C₀ * (cellLInf Δ : ℝ) ^ (-s) := by
  have hp : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(s / 3)) :=
    (summable_nat_add_iff 1).mpr ((Real.summable_nat_rpow_inv.mpr (by linarith)).congr fun n ↦
      (Real.rpow_neg (Nat.cast_nonneg _) _).symm)
  let g : ℤ → ℝ := fun z ↦ ((max 1 z.natAbs : ℕ) : ℝ) ^ (-(s / 3))
  have h1d_nat : Summable fun n : ℕ ↦ ((max 1 n : ℕ) : ℝ) ^ (-(s / 3)) :=
    (summable_nat_add_iff 1).mp (hp.congr fun n ↦ by rw [max_eq_right (Nat.le_add_left 1 n)])
  have h1d : Summable g := summable_int_iff_summable_nat_and_neg.mpr
    ⟨h1d_nat, h1d_nat.congr fun n ↦ by simp [g]⟩
  let e3 : (Fin 3 → ℤ) ≃ (ℤ × ℤ) × ℤ :=
    ⟨fun Δ ↦ ((Δ 0, Δ 1), Δ 2), fun t ↦ ![t.1.1, t.1.2, t.2],
      fun Δ ↦ by ext i; fin_cases i <;> rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
  have h3d : Summable fun Δ : Fin 3 → ℤ ↦ g (Δ 0) * g (Δ 1) * g (Δ 2) :=
    (e3.summable_iff (f := fun t : (ℤ × ℤ) × ℤ ↦ g t.1.1 * g t.1.2 * g t.2)).mpr
      ((h1d.mul_of_nonneg h1d (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_of_nonneg h1d
        (fun _ ↦ by positivity) (fun _ ↦ by positivity))
  refine Summable.of_nonneg_of_le (fun Δ ↦ by split_ifs <;> positivity) (fun Δ ↦ ?_)
    (h3d.mul_left (max m (C₀ * (2 : ℝ) ^ s)))
  have hg_ge : ∀ α : Fin 3, ((max 1 (cellLInf Δ) : ℕ) : ℝ) ^ (-(s / 3)) ≤ g (Δ α) := fun α ↦
    Real.rpow_le_rpow_of_nonpos (by positivity) (by
      exact_mod_cast (by dsimp only [cellLInf]; fin_cases α <;> dsimp <;> omega :
        max 1 (Δ α).natAbs ≤ max 1 (cellLInf Δ))) (by linarith)
  have hprod : ((max 1 (cellLInf Δ) : ℕ) : ℝ) ^ (-s) ≤ g (Δ 0) * g (Δ 1) * g (Δ 2) := by
    have hb : (0 : ℝ) < ((max 1 (cellLInf Δ) : ℕ) : ℝ) := by positivity
    rw [show -s = -(s / 3) + -(s / 3) + -(s / 3) by ring, Real.rpow_add hb, Real.rpow_add hb]
    exact mul_le_mul (mul_le_mul (hg_ge 0) (hg_ge 1) (by positivity) (by positivity))
      (hg_ge 2) (by positivity) (by positivity)
  split_ifs with hle
  · have hg1 : 1 ≤ g (Δ 0) * g (Δ 1) * g (Δ 2) := by
      simpa [show max 1 (cellLInf Δ) = 1 by omega] using hprod
    nlinarith [le_max_left m (C₀ * (2 : ℝ) ^ s)]
  · rw [show max 1 (cellLInf Δ) = cellLInf Δ by omega] at hprod
    have hC₀_le := (le_mul_of_one_le_right hC₀
      (Real.one_le_rpow (by norm_num) (by linarith))).trans (le_max_right m (C₀ * (2 : ℝ) ^ s))
    exact (mul_le_mul_of_nonneg_right hC₀_le (by positivity)).trans
      (mul_le_mul_of_nonneg_left hprod (by positivity))

private lemma lattice_quadratic_bound {Z : Finset (Fin 3 → ℤ)} {w : (Fin 3 → ℤ) → ℝ}
    {W₀ c : ℝ} (hw_nn : ∀ Δ, 0 ≤ w Δ) (hc : 0 < c)
    (hw_row : ∀ z ∈ Z, ∑ z' ∈ Z, w (z - z') ≤ W₀)
    (hw_col : ∀ z' ∈ Z, ∑ z ∈ Z, w (z - z') ≤ W₀) (a b : (Fin 3 → ℤ) → ℝ) :
    ∑ z ∈ Z, ∑ z' ∈ Z, a z * b z' * w (z - z') ≤
      (W₀ / 2) * (c * ∑ z ∈ Z, a z ^ 2 + c⁻¹ * ∑ z ∈ Z, b z ^ 2) := by
  have h1 : ∑ z ∈ Z, ∑ z' ∈ Z, a z * b z' * w (z - z') ≤
      ∑ z ∈ Z, ∑ z' ∈ Z, ((c / 2) * a z ^ 2 + (c⁻¹ / 2) * b z' ^ 2) * w (z - z') :=
    Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun z' _ ↦ mul_le_mul_of_nonneg_right
      (by have := sq_nonneg (c * a z - b z'); field_simp [hc.ne']; nlinarith) (hw_nn _)
  have hsplit : ∑ z ∈ Z, ∑ z' ∈ Z, ((c / 2) * a z ^ 2 + (c⁻¹ / 2) * b z' ^ 2) * w (z - z') =
      (c / 2) * (∑ z ∈ Z, a z ^ 2 * ∑ z' ∈ Z, w (z - z')) +
        (c⁻¹ / 2) * (∑ z' ∈ Z, b z' ^ 2 * ∑ z ∈ Z, w (z - z')) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Z) (t := Z) (f := fun z z' ↦ (c⁻¹ / 2) * b z' ^ 2 * w (z - z'))]
    simp_rw [mul_assoc, ← Finset.mul_sum]
  have hW : (c / 2) * (∑ z ∈ Z, a z ^ 2 * ∑ z' ∈ Z, w (z - z')) +
        (c⁻¹ / 2) * (∑ z' ∈ Z, b z' ^ 2 * ∑ z ∈ Z, w (z - z')) ≤
      (c / 2) * (∑ z ∈ Z, a z ^ 2 * W₀) + (c⁻¹ / 2) * (∑ z' ∈ Z, b z' ^ 2 * W₀) :=
    add_le_add
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z hz ↦
        mul_le_mul_of_nonneg_left (hw_row z hz) (sq_nonneg (a z))) (by positivity))
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z' hz' ↦
        mul_le_mul_of_nonneg_left (hw_col z' hz') (sq_nonneg (b z'))) (by positivity))
  refine (h1.trans_eq hsplit).trans (hW.trans_eq ?_); simp_rw [← Finset.sum_mul]; ring

private lemma sum_by_cell_eq {ι κ γ : Type*} [DecidableEq γ] (Z : Finset γ)
    (c1 : ι → γ) (c2 : κ → γ) (hc1 : ∀ i, c1 i ∈ Z) (hc2 : ∀ j, c2 j ∈ Z)
    (w : γ → γ → ℝ) [Fintype ι] [Fintype κ] :
    (∑ i : ι, ∑ j : κ, w (c1 i) (c2 j)) =
      ∑ z ∈ Z, ∑ z' ∈ Z, ((Finset.univ.filter fun i : ι ↦ c1 i = z).card : ℝ) *
        ((Finset.univ.filter fun j : κ ↦ c2 j = z').card : ℝ) * w z z' := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Z) (g := c1)
    (fun i _ ↦ hc1 i) (fun i ↦ ∑ j : κ, w (c1 i) (c2 j))]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have h1 : ∀ i ∈ Finset.univ.filter (fun i : ι ↦ c1 i = z), ∑ j : κ, w (c1 i) (c2 j) =
      ∑ z' ∈ Z, ((Finset.univ.filter fun j : κ ↦ c2 j = z').card : ℝ) * w z z' := fun i hi ↦ by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Z) (g := c2)
      (fun j _ ↦ hc2 j) (fun j ↦ w (c1 i) (c2 j))]
    refine Finset.sum_congr rfl fun z' _ ↦ ?_
    have hcongr : ∀ j ∈ Finset.univ.filter (fun j : κ ↦ c2 j = z'),
        w (c1 i) (c2 j) = w z z' := fun j hj ↦ by
      rw [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]
    rw [Finset.sum_congr rfl hcongr]; simp [mul_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma cell_repulsion_lower_bound {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (Target : ℝ) :
    ∃ L ≥ 0, ∀ {m : ℕ} (y' : Config3 m), Function.Injective y' →
      ∀ (Z : Finset (Fin 3 → ℤ)), (∀ j, cellCoord (y' j) ∈ Z) →
      Target * (∑ z ∈ Z, ((Finset.univ.filter fun j : Fin m ↦
        cellCoord (y' j) = z).card : ℝ) ^ 2) - (m : ℝ) * L ≤
      ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, Φ ‖y' j - y' k‖ := by
  obtain ⟨hs, _, _, _, hzero, hinf, _⟩ := (hasMorreyPairPotential_iff Φ Φ' s δ).mp hΦ
  let T : ℝ := max Target 0
  let F₁ : ℝ → ℝ := fun r ↦ Φ r - (4 * T) * max (2 - r) 0
  have hF₁_cont : ContinuousOn F₁ (Ioi 0) := (hasMorreyPairPotential_continuousOn hΦ).sub
    (continuous_const.mul ((continuous_const.sub continuous_id).max continuous_const)).continuousOn
  have hF₁_zero : Tendsto (fun r ↦ r ^ s * F₁ r) (𝓝[>] 0) atTop := by
    have hpow : Tendsto (fun r : ℝ ↦ r ^ s) (𝓝[>] 0) (𝓝 0) := by
      have hc := (Real.continuousAt_rpow_const (0 : ℝ) s (Or.inr (by linarith))).tendsto
      rw [Real.zero_rpow (by linarith)] at hc; exact hc.mono_left nhdsWithin_le_nhds
    have hmul : Tendsto (fun r : ℝ ↦ r ^ s * ((4 * T) * max (2 - r) 0)) (𝓝[>] 0) (𝓝 0) := by
      have hc2 : Continuous (fun r : ℝ ↦ (4 * T) * max (2 - r) 0) :=
        continuous_const.mul ((continuous_const.sub continuous_id).max continuous_const)
      simpa only [zero_mul] using hpow.mul ((hc2.tendsto 0).mono_left nhdsWithin_le_nhds)
    exact (hzero.atTop_add hmul.neg).congr fun r ↦ by dsimp only [F₁]; ring
  have hF₁_inf : Tendsto (fun r ↦ r ^ s * F₁ r) atTop (𝓝 0) :=
    hinf.congr' ((eventually_ge_atTop (2 : ℝ)).mono fun r hr ↦ by
      dsimp only [F₁]; rw [max_eq_right (by linarith), mul_zero, sub_zero])
  obtain ⟨L₁, hL₁, hbound⟩ := pair_sum_lower_bound_all_ones hs hF₁_cont hF₁_zero hF₁_inf
  refine ⟨L₁ + T, by positivity, fun {m} y' hy'_inj Z hy_mem ↦ ?_⟩
  let Yz : (Fin 3 → ℤ) → Finset (Fin m) := fun z ↦ Finset.univ.filter fun j ↦ cellCoord (y' j) = z
  let nz : (Fin 3 → ℤ) → ℝ := fun z ↦ ((Yz z).card : ℝ)
  have hnz_sum : ∑ z ∈ Z, nz z = (m : ℝ) := by
    simpa [nz, Yz] using Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Z)
      (g := fun j : Fin m ↦ cellCoord (y' j)) (fun j _ ↦ hy_mem j) (fun _ ↦ (1 : ℝ))
  have hsame : ∀ z ∈ Z, ∀ j ∈ Yz z, ∀ k ∈ (Yz z).erase j,
      (1 / 4 : ℝ) ≤ max (2 - ‖y' j - y' k‖) 0 := fun z _ j hj k hk ↦ by
    have hce : cellCoord (y' j) = cellCoord (y' k) :=
      (Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp (Finset.mem_erase.mp hk).2).2.symm
    have hcomp : ∀ α : Fin 3, |(y' j - y' k) α| < 1 := fun α ↦ by
      have h1 := Int.floor_le (y' j α); have h2 := Int.lt_floor_add_one (y' j α)
      have h3 := Int.floor_le (y' k α); have h4 := Int.lt_floor_add_one (y' k α)
      have heq : (⌊y' j α⌋ : ℝ) = ⌊y' k α⌋ := by exact_mod_cast congrFun hce α
      exact abs_lt.mpr
        ⟨by simp only [PiLp.sub_apply]; linarith, by simp only [PiLp.sub_apply]; linarith⟩
    have hsq : ‖y' j - y' k‖ ^ 2 ≤ (7 / 4 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have hsq_c : ∀ α : Fin 3, ‖(y' j - y' k) α‖ ^ 2 ≤ 1 := fun α ↦ by
        rw [Real.norm_eq_abs]; nlinarith [hcomp α, abs_nonneg ((y' j - y' k) α)]
      linarith [hsq_c 0, hsq_c 1, hsq_c 2]
    exact (by linarith [(abs_le_of_sq_le_sq' hsq (by norm_num)).2] :
      (1 / 4 : ℝ) ≤ 2 - ‖y' j - y' k‖).trans (le_max_left _ _)
  have hcell_ge : ∀ z ∈ Z, (nz z ^ 2 - nz z) / 4 ≤
      ∑ j ∈ Yz z, ∑ k ∈ (Yz z).erase j, max (2 - ‖y' j - y' k‖) 0 := fun z hz ↦ by
    have hcard : ∑ j ∈ Yz z, ∑ _ ∈ (Yz z).erase j, (1 / 4 : ℝ) = (nz z ^ 2 - nz z) / 4 := by
      have h1 : ∀ j ∈ Yz z, ∑ _ ∈ (Yz z).erase j, (1 / 4 : ℝ) = (nz z - 1) / 4 := fun j hj ↦ by
        rw [Finset.sum_const, Finset.card_erase_of_mem hj, nsmul_eq_mul,
          Nat.cast_sub (Finset.card_pos.mpr ⟨j, hj⟩), Nat.cast_one]
        dsimp only [nz]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]; dsimp only [nz]; ring
    exact hcard ▸ Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun k hk ↦ hsame z hz j hj k hk
  have hbi := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Z)
    (g := fun j : Fin m ↦ cellCoord (y' j)) (fun j _ ↦ hy_mem j)
    (fun j ↦ ∑ k ∈ Finset.univ.erase j, max (2 - ‖y' j - y' k‖) 0)).symm
  have hcore_ge : (∑ z ∈ Z, nz z ^ 2 - (m : ℝ)) / 4 ≤
      ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, max (2 - ‖y' j - y' k‖) 0 := by
    have hsub_all : ∑ z ∈ Z, ∑ j ∈ Yz z, ∑ k ∈ (Yz z).erase j, max (2 - ‖y' j - y' k‖) 0 ≤
        ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, max (2 - ‖y' j - y' k‖) 0 := by
      rw [hbi]; refine Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun j _ ↦
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase j (Finset.subset_univ _))
          fun _ _ _ ↦ le_max_right _ _
    have hsum_cells := (Finset.sum_le_sum hcell_ge).trans hsub_all
    rwa [← Finset.sum_div, Finset.sum_sub_distrib, hnz_sum] at hsum_cells
  have hF₁_sum := hbound m y' hy'_inj
  simp_rw [F₁, Finset.sum_sub_distrib, ← Finset.mul_sum] at hF₁_sum
  have hT_ge := mul_le_mul_of_nonneg_right (le_max_left Target 0)
    (Finset.sum_nonneg (s := Z) fun z _ ↦ sq_nonneg (nz z))
  linarith [hF₁_sum, hT_ge, mul_le_mul_of_nonneg_left hcore_ge (by positivity : 0 ≤ 4 * T)]

theorem free_plus_cross_lower_bound {Φ Φ' : ℝ → ℝ} {s δ m : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (hm0 : 0 ≤ m) (hm : ∀ r > 0, -m ≤ Φ r) :
    ∃ L ≥ 0, ∀ {ε : ℝ}, 0 < ε → ∀ {N l : ℕ}, l ≤ N →
      ∀ (x₀ : Config3 l) (y : Config3 (N - l)),
        Function.Injective y → (∀ i j, y j ≠ x₀ i) →
        -(N : ℝ) * L - ((l * (l - 1) : ℕ) : ℝ) * m ≤
          (∑ i : Fin (N - l), ∑ j ∈ Finset.univ.erase i, Φ (‖y i - y j‖ / ε)) +
            2 * ∑ i : Fin l, ∑ j : Fin (N - l), Φ (‖x₀ i - y j‖ / ε) := by
  obtain ⟨L₀, hL₀_nn, hL₀⟩ := morrey_pair_sum_lower_bound_rescaled hΦ
  rcases eq_or_lt_of_le hm0 with rfl | hm_pos
  · refine ⟨L₀, hL₀_nn, fun {ε} hε {N l} _ x₀ y hy hdisj ↦ ?_⟩
    have h1 := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin (N - l)))) fun i _ ↦
      Finset.sum_nonneg (s := Finset.univ.erase i) fun j hj ↦ by
        simpa using hm _ (div_pos (norm_pos_iff.mpr
          (sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hj).1 (hy h).symm)) hε)
    have h2 := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin l))) fun i _ ↦
      Finset.sum_nonneg (s := (Finset.univ : Finset (Fin (N - l)))) fun j _ ↦ by
        simpa using hm _ (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hdisj i j).symm)) hε)
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  obtain ⟨hs, _, _, _, _, _, _⟩ := (hasMorreyPairPotential_iff Φ Φ' s δ).mp hΦ
  obtain ⟨C, hC_pos, hC⟩ := morrey_decay_bound hΦ hm
  let w : (Fin 3 → ℤ) → ℝ := fun Δ ↦
    if cellLInf Δ ≤ 1 then m else C * (2 : ℝ) ^ s * (cellLInf Δ : ℝ) ^ (-s)
  have hw_nn : ∀ Δ, 0 ≤ w Δ := fun Δ ↦ by dsimp only [w]; split_ifs <;> positivity
  have hw_sum : Summable w := summable_lattice_weight hs (by positivity) hm0
  let W₀ : ℝ := ∑' Δ : Fin 3 → ℤ, w Δ
  have hW₀_pos : 0 < W₀ :=
    hm_pos.trans_le ((by simp [w, cellLInf] : w 0 = m) ▸ hw_sum.le_tsum 0 fun Δ _ ↦ hw_nn Δ)
  have hneg_bd : ∀ u v : Space3, u ≠ v → max (-Φ ‖u - v‖) 0 ≤ w (cellCoord u - cellCoord v) :=
    fun u v huv ↦ by
      have hmin := hC ‖u - v‖ (norm_pos_iff.mpr (sub_ne_zero.mpr huv))
      dsimp only [w]; split_ifs with hle
      · exact max_le (hmin.trans (min_le_left _ _)) hm0
      · have hd2 : 2 ≤ cellLInf (cellCoord u - cellCoord v) := by omega
        have hcell_pos : (0 : ℝ) < (cellLInf (cellCoord u - cellCoord v) : ℝ) / 2 := by
          have : (2 : ℝ) ≤ cellLInf (cellCoord u - cellCoord v) := by exact_mod_cast hd2
          linarith
        have hrpow := Real.rpow_le_rpow_of_nonpos hcell_pos
          (cell_diff_bound u v hd2) (z := -s) (by linarith)
        rw [Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num), neg_neg, mul_comm] at hrpow
        exact max_le (hmin.trans ((min_le_right _ _).trans
          ((mul_le_mul_of_nonneg_left hrpow hC_pos.le).trans_eq
            (mul_assoc _ _ _).symm))) (by positivity)
  let Target : ℝ := 2 * W₀ ^ 2 / m + 1
  obtain ⟨L_rep, hL_rep_nn, hL_rep⟩ := cell_repulsion_lower_bound hΦ Target
  let L : ℝ := max L₀ L_rep
  refine ⟨L, (le_max_left _ _).trans' hL₀_nn, fun {ε} hε {N l} hl x₀ y hy hdisj ↦ ?_⟩
  rcases le_or_gt l 1 with hl1 | hl2
  · have hx₀_inj : Function.Injective x₀ := fun i j _ ↦
      Fin.ext (by have := i.isLt; have := j.isLt; omega)
    have hx_inj : Function.Injective (joinConfig hl x₀ y) := fun a b hab ↦ by
      rw [joinConfig_def] at hab; dsimp only at hab; split_ifs at hab with ha hb hb
      · exact Fin.ext (by have := congrArg Fin.val (hx₀_inj hab); dsimp at this; exact this)
      · exact False.elim (hdisj ⟨a.1, ha⟩ ⟨b.1 - l, by omega⟩ hab.symm)
      · exact False.elim (hdisj ⟨b.1, hb⟩ ⟨a.1 - l, by omega⟩ hab)
      · have hsub : a.1 - l = b.1 - l := congrArg Fin.val (hy hab)
        have ha_ge : l ≤ a.1 := not_lt.mp ha; have hb_ge : l ≤ b.1 := not_lt.mp hb
        exact Fin.ext (by omega)
    have hsp := oneCell_energy_splitting_eq hl 1 ε Φ x₀ y
    rw [interactionEnergy_def, W_Nl_prescribed_def, W_Nl_cross_def, W_Nl_free_def] at hsp
    have hp0 : ∑ i : Fin l, ∑ j ∈ Finset.univ.erase i, Φ (‖x₀ i - x₀ j‖ / ε) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ by
        exfalso; have := (Finset.mem_erase.mp hj).1; have := i.isLt; have := j.isLt; omega
    have hll : l * (l - 1) = 0 := by rcases l with _ | _ | l <;> simp at hl1 ⊢
    rw [hp0, mul_zero, zero_add] at hsp; rw [hll, Nat.cast_zero, zero_mul, sub_zero]
    nlinarith [hL₀ hε N (joinConfig hl x₀ y) hx_inj, hsp,
      mul_le_mul_of_nonneg_left (le_max_left L₀ L_rep) (Nat.cast_nonneg (α := ℝ) N)]
  let x' : Config3 l := fun i ↦ ε⁻¹ • x₀ i; let y' : Config3 (N - l) := fun j ↦ ε⁻¹ • y j
  have hy'_inj : Function.Injective y' :=
    fun _ _ h ↦ hy (smul_right_injective Space3 (inv_ne_zero hε.ne') h)
  have hdisj' : ∀ i j, y' j ≠ x' i :=
    fun i j h ↦ hdisj i j (smul_right_injective Space3 (inv_ne_zero hε.ne') h)
  have hny : ∀ j k : Fin (N - l), ‖y' j - y' k‖ = ‖y j - y k‖ / ε := fun j k ↦ by
    dsimp only [y']
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε), div_eq_inv_mul]
  have hnxy : ∀ (i : Fin l) (j : Fin (N - l)), ‖x' i - y' j‖ = ‖x₀ i - y j‖ / ε := fun i j ↦ by
    dsimp only [x', y']
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε), div_eq_inv_mul]
  simp_rw [← hny, ← hnxy]
  let Φ_neg : ℝ → ℝ := fun r ↦ max (-Φ r) 0
  let Z : Finset (Fin 3 → ℤ) :=
    (Finset.univ.image fun j : Fin (N - l) ↦ cellCoord (y' j)) ∪
      (Finset.univ.image fun i : Fin l ↦ cellCoord (x' i))
  let nz : (Fin 3 → ℤ) → ℝ := fun z ↦
    ((Finset.univ.filter fun j : Fin (N - l) ↦ cellCoord (y' j) = z).card : ℝ)
  let mz : (Fin 3 → ℤ) → ℝ := fun z ↦
    ((Finset.univ.filter fun i : Fin l ↦ cellCoord (x' i) = z).card : ℝ)
  have hy_mem : ∀ j : Fin (N - l), cellCoord (y' j) ∈ Z := fun j ↦
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hx_mem : ∀ i : Fin l, cellCoord (x' i) ∈ Z := fun i ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hw_row : ∀ z ∈ Z, ∑ z' ∈ Z, w (z - z') ≤ W₀ := fun z _ ↦ by
    rw [← Finset.sum_image (f := w) fun _ _ _ _ h ↦ sub_right_inj.mp h]
    exact hw_sum.sum_le_tsum _ fun Δ _ ↦ hw_nn Δ
  have hw_col : ∀ z' ∈ Z, ∑ z ∈ Z, w (z - z') ≤ W₀ := fun z' _ ↦ by
    rw [← Finset.sum_image (f := w) fun _ _ _ _ h ↦ sub_left_inj.mp h]
    exact hw_sum.sum_le_tsum _ fun Δ _ ↦ hw_nn Δ
  have hneg_xy : 2 * ∑ i : Fin l, ∑ j : Fin (N - l), Φ_neg ‖x' i - y' j‖ ≤
      (m / 2) * (l : ℝ) ^ 2 + (2 * W₀ ^ 2 / m) * ∑ z ∈ Z, nz z ^ 2 := by
    have hmz_sum : ∑ z ∈ Z, mz z = (l : ℝ) := by
      simpa [mz] using Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Z)
        (g := fun i : Fin l ↦ cellCoord (x' i)) (fun i _ ↦ hx_mem i) (fun _ ↦ (1 : ℝ))
    have hm_sq : ∑ z ∈ Z, mz z ^ 2 ≤ (l : ℝ) ^ 2 :=
      hmz_sum ▸ Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hbound : 2 * ∑ i : Fin l, ∑ j : Fin (N - l), Φ_neg ‖x' i - y' j‖ ≤
        2 * ∑ z ∈ Z, ∑ z' ∈ Z, mz z * nz z' * w (z - z') := by
      rw [← sum_by_cell_eq Z (fun i ↦ cellCoord (x' i)) (fun j ↦ cellCoord (y' j)) hx_mem hy_mem
        fun z z' ↦ w (z - z')]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        hneg_bd _ _ (hdisj' i j).symm) (by norm_num)
    have hq2 := lattice_quadratic_bound hw_nn (by positivity : 0 < m / (2 * W₀))
      hw_row hw_col mz nz
    have hcalc2 : 2 * ((W₀ / 2) * ((m / (2 * W₀)) * ∑ z ∈ Z, mz z ^ 2 +
        (m / (2 * W₀))⁻¹ * ∑ z ∈ Z, nz z ^ 2)) =
        (m / 2) * ∑ z ∈ Z, mz z ^ 2 + (2 * W₀ ^ 2 / m) * ∑ z ∈ Z, nz z ^ 2 := by
      field_simp [hW₀_pos.ne', hm_pos.ne']
    linarith [hbound, mul_le_mul_of_nonneg_left hq2 (by norm_num : (0 : ℝ) ≤ 2),
      mul_le_mul_of_nonneg_left hm_sq (by positivity : 0 ≤ m / 2)]
  have hcross_split : 2 * ∑ i : Fin l, ∑ j : Fin (N - l), Φ ‖x' i - y' j‖ =
      2 * ∑ i : Fin l, ∑ j : Fin (N - l), posPartPhi Φ ‖x' i - y' j‖ -
        2 * ∑ i : Fin l, ∑ j : Fin (N - l), Φ_neg ‖x' i - y' j‖ := by
    simp_rw [show ∀ r, Φ r = posPartPhi Φ r - Φ_neg r from fun r ↦ by
      dsimp only [posPartPhi, Φ_neg]; rcases le_total 0 (Φ r) with h | h <;> simp [h],
      Finset.sum_sub_distrib]; ring
  have hcross_pos_nn : 0 ≤ 2 * ∑ i : Fin l, ∑ j : Fin (N - l), posPartPhi Φ ‖x' i - y' j‖ :=
    mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
  have hl_sq : (m / 2) * (l : ℝ) ^ 2 ≤ ((l * (l - 1) : ℕ) : ℝ) * m := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]
    have hl2r : (2 : ℝ) ≤ l := by exact_mod_cast hl2
    nlinarith [mul_nonneg
      (mul_nonneg (sub_nonneg.mpr hl2r) (by positivity : (0 : ℝ) ≤ l)) hm_pos.le]
  have hTarget_nz : 0 ≤ (Target - 2 * W₀ ^ 2 / m) * ∑ z ∈ Z, nz z ^ 2 :=
    mul_nonneg (by dsimp only [Target]; linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hL_rep_le : ((N - l : ℕ) : ℝ) * L_rep ≤ (N : ℝ) * L :=
    (mul_le_mul_of_nonneg_left (le_max_right L₀ L_rep) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N l)
        ((le_max_left L₀ L_rep).trans' hL₀_nn))
  linarith [hcross_split, hL_rep y' hy'_inj Z hy_mem, hneg_xy, hcross_pos_nn, hl_sq,
    hTarget_nz, hL_rep_le]

private lemma upper_bound_from_energy_lower {N m : ℕ} {k b M_const : ℝ} {R : Set Space3}
    {W : Config3 m → ℝ}
    (hW_meas : AEStronglyMeasurable W (volume.restrict (Set.pi Set.univ (fun _ : Fin m ↦ R))))
    (hW_lb : ∀ᵐ y ∂(volume.restrict (Set.pi Set.univ (fun _ : Fin m ↦ R))), -M_const ≤ W y)
    (hM_nn : 0 ≤ M_const) (hn_pos : 0 < 3 * (N : ℝ) / 2) (hkn : k ≤ 3 * (N : ℝ) / 2)
    (hb : 0 ≤ b) (hR_pos : 0 < volume.real R) :
    (volume.real R) ^ (-(m : ℝ)) *
      ∫ y in Set.pi Set.univ (fun _ : Fin m ↦ R),
        posPart (1 - (b / (3 * (N : ℝ) / 2)) * W y) ^ (3 * (N : ℝ) / 2 - k) ≤
      (1 + (b / (3 * (N : ℝ) / 2)) * M_const) ^ (3 * (N : ℝ) / 2 - k) := by
  let S : Set (Config3 m) := Set.pi Set.univ (fun _ : Fin m ↦ R)
  let n : ℝ := 3 * (N : ℝ) / 2
  have h_fin_S := fact_volume_pi_lt_top m hR_pos
  let B : ℝ := (1 + (b / n) * M_const) ^ (n - k)
  have hbound_ae : ∀ᵐ y ∂(volume.restrict S), posPart (1 - (b / n) * W y) ^ (n - k) ≤ B := by
    filter_upwards [hW_lb] with y hy
    have hmul : (b / n) * (-M_const) ≤ (b / n) * W y :=
      mul_le_mul_of_nonneg_left hy (div_nonneg hb hn_pos.le)
    exact Real.rpow_le_rpow (posPart_nonneg _)
      (by rw [posPart_def]; exact max_le (by linarith) (by positivity)) (sub_nonneg.mpr hkn)
  have hint_le : ∫ y in S, posPart (1 - (b / n) * W y) ^ (n - k) ≤ volume.real S * B :=
    (integral_mono_ae (integrableOn_posPart_energy hW_meas hW_lb hM_nn (div_nonneg hb hn_pos.le)
      (sub_nonneg.mpr hkn) hR_pos) (integrable_const B) hbound_ae).trans_eq
      (by rw [setIntegral_const, smul_eq_mul])
  have hvol_S : volume.real R ^ (-(m : ℝ)) * volume.real S = 1 := by
    rw [volume_real_pi_config3, ← Real.rpow_natCast (volume.real R) m,
      ← Real.rpow_add hR_pos, neg_add_cancel, Real.rpow_zero]
  calc volume.real R ^ (-(m : ℝ)) * ∫ y in S, posPart (1 - (b / n) * W y) ^ (n - k)
      ≤ volume.real R ^ (-(m : ℝ)) * (volume.real S * B) :=
        mul_le_mul_of_nonneg_left hint_le (Real.rpow_nonneg hR_pos.le _)
    _ = B := by rw [← mul_assoc, hvol_S, one_mul]

/-- Upper bound `(6.7)` parameterized by any uniform pair-sum constant `L ≥ 0`. -/
theorem C_Nkl_pow_le_of_pair_bound {Φ : ℝ → ℝ} (hΦ_cont : ContinuousOn Φ (Ioi 0))
    {L : ℝ} (hL_nn : 0 ≤ L)
    (hL : ∀ {ε' : ℝ}, 0 < ε' → ∀ (m : ℕ) (x : Config3 m), Function.Injective x →
      -(m : ℝ) * L ≤ ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, Φ (‖x i - x j‖ / ε'))
    {N l : ℕ} (hN : 0 < N) {k K ε b : ℝ} (hkn : k ≤ 3 * (N : ℝ) / 2)
    (hK : 0 ≤ K) (hε : 0 < ε) (hb : 0 ≤ b) {R : Set Space3} (hR_pos : 0 < volume.real R) :
    C_Nkl_pow N k l K ε Φ R b ≤ (1 + (2 / 3) * b * K * L) ^ (3 * (N : ℝ) / 2 - k) := by
  let S : Set (Config3 (N - l)) := Set.pi Set.univ (fun _ : Fin (N - l) ↦ R)
  have hW_lb : ∀ᵐ y ∂(volume.restrict S), -((N : ℝ) * K * L) ≤ W_Nl_free K ε Φ y := by
    filter_upwards [ae_restrict_of_ae (ae_injective_config3 (N - l))] with y hy
    rw [W_Nl_free_def]
    have h1 := mul_le_mul_of_nonneg_left (hL hε (N - l) y hy) hK
    have hNl : ((N - l : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N l
    nlinarith [mul_nonneg hK hL_nn]
  have h1 := upper_bound_from_energy_lower (N := N) (m := N - l) (k := k) (b := b)
    (M_const := (N : ℝ) * K * L) (aestronglyMeasurable_wFree K ε hΦ_cont hε S) hW_lb
    (by positivity) (by positivity) hkn hb hR_pos
  rw [C_Nkl_pow_def]
  rwa [show 1 + b / (3 * (N : ℝ) / 2) * ((N : ℝ) * K * L) = 1 + (2 / 3) * b * K * L by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; field_simp [hN0]] at h1

/-- Upper bound `(6.7)` of Lemma 6.2a for `C_{Nkl}^{n-k}`. -/
theorem C_Nkl_pow_le {Φ Φ' : ℝ → ℝ} {s δ : ℝ} (hΦ : HasMorreyPairPotential Φ Φ' s δ) :
    ∃ L ≥ 0, ∀ {N l : ℕ} {k K ε b : ℝ} {R : Set Space3},
      0 < N → k ≤ 3 * (N : ℝ) / 2 → 0 ≤ K → 0 < ε → 0 ≤ b → 0 < volume.real R →
      C_Nkl_pow N k l K ε Φ R b ≤ (1 + (2 / 3) * b * K * L) ^ (3 * (N : ℝ) / 2 - k) := by
  obtain ⟨L, hL_nn, hL⟩ := morrey_pair_sum_lower_bound_rescaled hΦ
  exact ⟨L, hL_nn, fun hN hkn hK hε hb hR_pos ↦
    C_Nkl_pow_le_of_pair_bound (hasMorreyPairPotential_continuousOn hΦ) hL_nn hL hN hkn
      hK hε hb hR_pos⟩

/-- Upper bound `(6.6)` of Lemma 6.2a for `D_{Nkl}^{n-k}` when `Φ ≥ -m` on `(0, ∞)`. -/
theorem D_Nkl_pow_le {Φ Φ' : ℝ → ℝ} {s δ m : ℝ} (hΦ : HasMorreyPairPotential Φ Φ' s δ)
    (hm0 : 0 ≤ m) (hm : ∀ r > 0, -m ≤ Φ r) :
    ∃ L ≥ 0, ∀ {N l : ℕ} {k K ε b : ℝ} {R : Set Space3} (x₀ : Config3 l),
      0 < N → l ≤ N → 0 ≤ k → k ≤ 3 * (N : ℝ) / 2 → 0 ≤ K → 0 < ε → 0 ≤ b →
      0 < volume.real R →
      D_Nkl_pow N k l K ε Φ R x₀ b ≤
        (1 + (2 / 3) * b * K * L) ^ (3 * (N : ℝ) / 2 - k) *
          Real.exp (((l : ℝ) * ((l : ℝ) - 1) * m * K * b) / (1 + (2 / 3) * b * K * L)) := by
  obtain ⟨L, hL_nn, hL⟩ := free_plus_cross_lower_bound hΦ hm0 hm
  refine ⟨L, hL_nn, fun {N l k K ε b R} x₀ hN hl hk0 hkn hK hε hb hR_pos ↦ ?_⟩
  let S : Set (Config3 (N - l)) := Set.pi Set.univ (fun _ : Fin (N - l) ↦ R)
  let W : Config3 (N - l) → ℝ := fun y ↦ W_Nl_free K ε Φ y + W_Nl_cross K ε Φ x₀ y
  have hcont := hasMorreyPairPotential_continuousOn hΦ
  have hW_meas : AEStronglyMeasurable W (volume.restrict S) :=
    (aestronglyMeasurable_wFree K ε hcont hε S).add
      (aestronglyMeasurable_wCross K ε hcont hε x₀ S)
  let M_const : ℝ := (N : ℝ) * K * L + (l : ℝ) * ((l : ℝ) - 1) * m * K
  have hl_cast : ((l * (l - 1) : ℕ) : ℝ) = (l : ℝ) * ((l : ℝ) - 1) := by
    rcases l with _ | l <;> [simp; (rw [Nat.add_sub_cancel, Nat.cast_mul]; push_cast; ring)]
  have hW_lb : ∀ᵐ y ∂(volume.restrict S), -M_const ≤ W y := by
    filter_upwards [ae_restrict_of_ae (ae_injective_config3 (N - l)),
      ae_restrict_of_ae (ae_disjoint_config3 l (N - l) x₀)] with y hy hy_disj
    have h1 := mul_le_mul_of_nonneg_left (hL hε hl x₀ y hy hy_disj) hK
    have hW_eq : W y = K * ((∑ i : Fin (N - l), ∑ j ∈ Finset.univ.erase i, Φ (‖y i - y j‖ / ε)) +
        2 * ∑ i : Fin l, ∑ j : Fin (N - l), Φ (‖x₀ i - y j‖ / ε)) := by
      dsimp only [W]; rw [W_Nl_free_def, W_Nl_cross_def]; ring
    rw [hW_eq, hl_cast] at *; dsimp only [M_const]; linarith
  have hn_pos : 0 < 3 * (N : ℝ) / 2 := by positivity
  have hll_nn : 0 ≤ (l : ℝ) * ((l : ℝ) - 1) := hl_cast ▸ Nat.cast_nonneg _
  have h1 := upper_bound_from_energy_lower (N := N) (m := N - l) (k := k) (b := b)
    (M_const := M_const) hW_meas hW_lb (by positivity) hn_pos hkn hb hR_pos
  have hD_eq : D_Nkl_pow N k l K ε Φ R x₀ b = volume.real R ^ (-((N - l : ℕ) : ℝ)) *
      ∫ y in S, posPart (1 - (b / (3 * (N : ℝ) / 2)) * W y) ^ (3 * (N : ℝ) / 2 - k) := by
    rw [D_Nkl_pow_def]; dsimp only; congr 1
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [W]; rw [mul_add, sub_sub]
  rw [hD_eq]
  let n : ℝ := 3 * (N : ℝ) / 2; let A : ℝ := 1 + (2 / 3) * b * K * L
  let B : ℝ := (l : ℝ) * ((l : ℝ) - 1) * m * K * b
  have hA_pos : 0 < A := by positivity
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hbase_eq : 1 + b / n * M_const = A * (1 + (B / A) / n) := by
    dsimp only [A, B, M_const, n]; field_simp [hN0, hA_pos.ne']; ring
  have hle_exp : 1 + (B / A) / n ≤ Real.exp ((B / A) / n) :=
    (add_comm 1 _).trans_le (Real.add_one_le_exp ((B / A) / n))
  have hexp2 : (1 + (B / A) / n) ^ (n - k) ≤ Real.exp (B / A) := by
    have hexp := Real.rpow_le_rpow (by positivity) hle_exp (sub_nonneg.mpr hkn)
    rw [← Real.exp_mul, show ((B / A) / n) * (n - k) = (B / A) * ((n - k) / n) by ring] at hexp
    exact hexp.trans (Real.exp_le_exp.mpr (mul_le_of_le_one_right
      (div_nonneg (by positivity) hA_pos.le) ((div_le_one hn_pos).mpr (sub_le_self _ hk0))))
  refine h1.trans ?_
  change (1 + b / n * M_const) ^ (n - k) ≤ A ^ (n - k) * Real.exp (B / A)
  rw [hbase_eq, Real.mul_rpow hA_pos.le (by positivity)]
  exact mul_le_mul_of_nonneg_left hexp2 (Real.rpow_nonneg hA_pos.le _)

private lemma toSphere_univ_space3 :
    (volume : Measure Space3).toSphere Set.univ = ENNReal.ofReal (4 * Real.pi) := by
  have h1 := TauCeti.integral_Ioo_pow_mul_toSphere_real_univ
    (μ := (volume : Measure Space3)) (R := 1)
  have hdim : Module.finrank ℝ Space3 - 1 = 2 := by rw [finrank_euclideanSpace, Fintype.card_fin]
  have hint : ∫ s in Set.Ioo (0 : ℝ) 1, s ^ 2 = 1 / 3 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow]
    norm_num
  have hball : volume.real (Metric.ball (0 : Space3) 1) = Real.pi * 4 / 3 := by
    rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow,
      one_mul, ENNReal.toReal_ofReal (by positivity)]
  rw [hdim, hint, hball] at h1
  have hreal : (volume : Measure Space3).toSphere.real Set.univ = 4 * Real.pi := by linarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top (volume : Measure Space3).toSphere Set.univ),
    ← Measure.real_def, hreal]

private lemma lintegral_ball_compl_rpow {r₁ s : ℝ} (hs : 3 < s) (hr₁ : 0 < r₁) :
    ∫⁻ ξ in {ξ : Space3 | r₁ < ‖ξ‖}, ENNReal.ofReal (‖ξ‖ ^ (-s)) =
      ENNReal.ofReal (4 * Real.pi * r₁ ^ (3 - s) / (s - 3)) := by
  have hmeas : MeasurableSet {ξ : Space3 | r₁ < ‖ξ‖} :=
    measurableSet_lt measurable_const measurable_norm
  let f : Space3 → ℝ≥0∞ := fun ξ ↦ if r₁ < ‖ξ‖ then ENNReal.ofReal (‖ξ‖ ^ (-s)) else 0
  have hf_meas : Measurable f :=
    Measurable.ite hmeas (measurable_norm.pow_const (-s)).ennreal_ofReal measurable_const
  have heq : ∫⁻ ξ in {ξ : Space3 | r₁ < ‖ξ‖}, ENNReal.ofReal (‖ξ‖ ^ (-s)) = ∫⁻ ξ : Space3, f ξ := by
    rw [← lintegral_indicator hmeas]
    exact lintegral_congr fun ξ ↦ by by_cases h : r₁ < ‖ξ‖ <;> simp [f, h]
  have hdim : Module.finrank ℝ Space3 - 1 = 2 := by rw [finrank_euclideanSpace, Fintype.card_fin]
  have heq_rad : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) *
      (if r₁ < r then ENNReal.ofReal (r ^ (-s)) else 0) =
      ∫⁻ r in Set.Ioi r₁, ENNReal.ofReal (r ^ (2 - s)) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun r ↦ ?_
    by_cases h0 : 0 < r <;> by_cases h1 : r₁ < r
    · simp only [Set.indicator_of_mem (show r ∈ Set.Ioi (0 : ℝ) from h0),
        Set.indicator_of_mem (show r ∈ Set.Ioi r₁ from h1), h1, ↓reduceIte]
      rw [← ENNReal.ofReal_mul (sq_nonneg r), ← Real.rpow_natCast r 2, ← Real.rpow_add h0,
        Nat.cast_ofNat, ← sub_eq_add_neg]
    · simp [h0, h1]
    · exact False.elim (h0 (hr₁.trans h1))
    · simp [h0, h1]
  have hrad : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ Space3 - 1)) *
      (if r₁ < r then ENNReal.ofReal (r ^ (-s)) else 0) =
      ENNReal.ofReal (r₁ ^ (3 - s) / (s - 3)) := by
    rw [hdim, heq_rad, ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_Ioi_rpow_of_lt (by linarith : 2 - s < -1) hr₁)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
        Real.rpow_nonneg (hr₁.trans hr).le _),
      integral_Ioi_rpow_of_lt (by linarith : 2 - s < -1) hr₁]
    congr 1
    rw [show (2 - s + 1 : ℝ) = -(s - 3) by ring]
    rw [show 3 - s = -(s - 3) by ring, neg_div_neg_eq]
  rw [heq, TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hf_meas]
  have hsphere : ∀ u : sphere (0 : Space3) 1,
      (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ Space3 - 1)) *
        f (r • (u : Space3))) = ENNReal.ofReal (r₁ ^ (3 - s) / (s - 3)) := fun u ↦ by
    rw [← hrad]
    exact setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
      simp [f, norm_smul, norm_eq_of_mem_sphere u, Real.norm_of_nonneg hr.le]
  simp_rw [hsphere, lintegral_const, toSphere_univ_space3,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ r₁ ^ (3 - s) / (s - 3))]
  congr 1; ring

private lemma integrableOn_rpow_neg_outside_ball {s r₁ : ℝ} (hs : 3 < s) (hr₁ : 0 < r₁) :
    IntegrableOn (fun ξ : Space3 ↦ ‖ξ‖ ^ (-s)) {ξ : Space3 | r₁ < ‖ξ‖} := by
  refine ⟨(measurable_norm.pow_const (-s)).aestronglyMeasurable.restrict, ?_⟩
  change ∫⁻ ξ in {ξ : Space3 | r₁ < ‖ξ‖}, ‖‖ξ‖ ^ (-s)‖ₑ < ⊤
  have hcongr : ∫⁻ ξ in {ξ : Space3 | r₁ < ‖ξ‖}, ‖‖ξ‖ ^ (-s)‖ₑ =
      ∫⁻ ξ in {ξ : Space3 | r₁ < ‖ξ‖}, ENNReal.ofReal (‖ξ‖ ^ (-s)) :=
    lintegral_congr fun ξ ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg ξ) _)]
  rw [hcongr, lintegral_ball_compl_rpow hs hr₁]
  exact ENNReal.ofReal_lt_top

private lemma aestronglyMeasurable_exp_sum_posPartPhi {p : ℕ} {Φ : ℝ → ℝ}
    (hcont : ContinuousOn Φ (Ioi 0)) (c ε : ℝ) (hε : 0 < ε) (u : Fin p → Space3)
    (S : Set Space3) :
    AEStronglyMeasurable (fun x : Space3 ↦
      Real.exp (c * ∑ i : Fin p, posPartPhi Φ (‖u i - x‖ / ε))) (volume.restrict S) := by
  let Φ₀ : ℝ → ℝ := fun r ↦ if 0 < r then max (Φ r) 0 else 0
  have hΦ₀ : Measurable Φ₀ :=
    measurable_piecewise_Ioi ((continuous_id.max continuous_const).comp_continuousOn hcont)
  have hg : Measurable (fun x : Space3 ↦ Real.exp (c * ∑ i : Fin p, Φ₀ (‖u i - x‖ / ε))) :=
    ((Finset.measurable_sum Finset.univ fun i _ ↦ hΦ₀.comp
      ((continuous_const.sub continuous_id).norm.div_const ε).measurable).const_mul c).exp
  refine hg.aestronglyMeasurable.restrict.congr ?_
  have hne : ∀ᵐ x : Space3 ∂volume, ∀ i : Fin p, x ≠ u i := by
    rw [ae_iff, show {x : Space3 | ¬ ∀ i : Fin p, x ≠ u i} = ⋃ i : Fin p, {u i} by
      ext x; simp [not_forall, eq_comm], measure_iUnion_null_iff]
    exact fun i ↦ measure_singleton (u i)
  filter_upwards [ae_restrict_of_ae hne] with x hx
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [posPartPhi_def]; exact ite_eq_left_iff.mpr fun h ↦
    False.elim (h (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hx i).symm)) hε))

private lemma integrable_tauZero_integrand {Φ Φ' : ℝ → ℝ} {s δ K b : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (hK : 0 ≤ K) (hb : 0 ≤ b) :
    Integrable fun ξ : Space3 ↦ 1 - Real.exp (-2 * K * b * posPartPhi Φ ‖ξ‖) := by
  obtain ⟨hs, _, _, _, _, hinf, _⟩ := (hasMorreyPairPotential_iff Φ Φ' s δ).mp hΦ
  obtain ⟨r₁, hr₁⟩ := Metric.tendsto_atTop.mp hinf 1 zero_lt_one
  let r₂ : ℝ := max 1 r₁; have hr₂_pos : 0 < r₂ := by positivity
  have hKb : 0 ≤ K * b := mul_nonneg hK hb
  let Φ₀ : ℝ → ℝ := fun r ↦ if 0 < r then max (Φ r) 0 else 0
  have hΦ₀ : Measurable Φ₀ := measurable_piecewise_Ioi
    ((continuous_id.max continuous_const).comp_continuousOn
      (hasMorreyPairPotential_continuousOn hΦ))
  let g : Space3 → ℝ := fun ξ ↦ 1 - Real.exp (-2 * K * b * Φ₀ ‖ξ‖)
  have hg_meas : Measurable g :=
    measurable_const.sub (((hΦ₀.comp measurable_norm).const_mul (-2 * K * b)).exp)
  have hball_int : IntegrableOn g (Metric.closedBall 0 r₂) := by
    have : Fact (volume (Metric.closedBall (0 : Space3) r₂) < ⊤) := ⟨measure_closedBall_lt_top⟩
    refine Integrable.of_bound hg_meas.aestronglyMeasurable.restrict 1
      (Eventually.of_forall fun ξ ↦ ?_)
    have hΦ₀_nn : 0 ≤ Φ₀ ‖ξ‖ := by dsimp only [Φ₀]; split_ifs <;> positivity
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))]
    linarith [Real.exp_pos (-2 * K * b * Φ₀ ‖ξ‖)]
  have hout_int : IntegrableOn g {ξ : Space3 | r₂ < ‖ξ‖} := by
    refine ((integrableOn_rpow_neg_outside_ball hs hr₂_pos).const_mul (2 * K * b)).mono
      hg_meas.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const measurable_norm)] with
        ξ hr_gt
    have hpos : 0 < ‖ξ‖ := hr₂_pos.trans hr_gt
    have hdist : |‖ξ‖ ^ s * Φ ‖ξ‖| < 1 := by
      simpa [Real.dist_eq] using hr₁ ‖ξ‖ ((le_max_right 1 r₁).trans hr_gt.le)
    have hΦ_le : Φ ‖ξ‖ ≤ ‖ξ‖ ^ (-s) := by
      have hmul := mul_le_mul_of_nonneg_left (abs_lt.mp hdist).2.le
        (Real.rpow_pos_of_pos hpos (-s)).le
      rwa [mul_one, ← mul_assoc, ← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero,
        one_mul] at hmul
    have hΦ₀_le : Φ₀ ‖ξ‖ ≤ ‖ξ‖ ^ (-s) := by
      simp only [Φ₀, hpos, ↓reduceIte]; exact max_le hΦ_le (by positivity)
    have hΦ₀_nn : 0 ≤ Φ₀ ‖ξ‖ := by simp only [Φ₀, hpos, ↓reduceIte]; positivity
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))),
      Real.norm_of_nonneg (by positivity)]
    exact (by linarith [Real.add_one_le_exp (-2 * K * b * Φ₀ ‖ξ‖)] :
      1 - Real.exp (-2 * K * b * Φ₀ ‖ξ‖) ≤ 2 * K * b * Φ₀ ‖ξ‖).trans
      (mul_le_mul_of_nonneg_left hΦ₀_le (by positivity))
  have hg_int : Integrable g := by
    rw [← integrableOn_univ, ← show Metric.closedBall (0 : Space3) r₂ ∪ {ξ : Space3 | r₂ < ‖ξ‖} =
      Set.univ by ext ξ; simp [Metric.mem_closedBall, dist_zero_right, le_or_gt]]
    exact hball_int.union hout_int
  refine hg_int.congr ?_
  filter_upwards [(Set.countable_singleton (0 : Space3)).ae_notMem volume] with ξ hξ
  dsimp only [g]; rw [show Φ₀ ‖ξ‖ = posPartPhi Φ ‖ξ‖ from by
    dsimp only [Φ₀]; rw [posPartPhi_def]
    exact ite_eq_left_iff.mpr fun h ↦ False.elim (h (norm_pos_iff.mpr hξ))]

private lemma one_sub_exp_sum_le {ι : Type*} (s : Finset ι) {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) :
    1 - Real.exp (-∑ i ∈ s, a i) ≤ ∑ i ∈ s, (1 - Real.exp (-a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hai := ha i (Finset.mem_insert_self i s)
    have has : ∀ j ∈ s, 0 ≤ a j := fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    have hexp_le : Real.exp (-a i) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h1_nn : 0 ≤ 1 - Real.exp (-∑ j ∈ s, a j) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [Finset.sum_nonneg has]))
    rw [show -(a i + ∑ j ∈ s, a j) = -a i + -∑ j ∈ s, a j by ring, Real.exp_add]
    nlinarith [ih has]

private lemma one_sub_exp_tauZero_integral_le {p : ℕ} {K ε b : ℝ} {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (hK : 0 ≤ K) (hε : 0 < ε) (hb : 0 ≤ b)
    {R : Set Space3} (hR_pos : 0 < volume.real R) (u : Fin p → Space3) :
    (volume.real R)⁻¹ *
      ∫ x in R, (1 - Real.exp (-2 * K * b * ∑ i : Fin p, posPartPhi Φ (‖u i - x‖ / ε))) ≤
      (p : ℝ) * (ε ^ 3 / volume.real R) * tauZero K b Φ := by
  have hKb : 0 ≤ K * b := mul_nonneg hK hb
  have hscale_f : (fun y : Space3 ↦ 1 - Real.exp (-2 * K * b * posPartPhi Φ (‖y‖ / ε))) =
      fun y ↦ (fun ξ : Space3 ↦ 1 - Real.exp (-2 * K * b * posPartPhi Φ ‖ξ‖)) (ε⁻¹ • y) := by
    ext y; dsimp only
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε), div_eq_inv_mul]
  have hint_scaled :
      Integrable fun y : Space3 ↦ 1 - Real.exp (-2 * K * b * posPartPhi Φ (‖y‖ / ε)) :=
    hscale_f ▸ (integrable_tauZero_integrand hΦ hK hb).comp_smul (inv_ne_zero hε.ne')
  have hint_trans : ∀ i : Fin p, Integrable fun x : Space3 ↦
      1 - Real.exp (-2 * K * b * posPartPhi Φ (‖u i - x‖ / ε)) :=
    fun i ↦ hint_scaled.comp_sub_left (u i)
  have hsingle : ∀ i : Fin p,
      ∫ x in R, (1 - Real.exp (-2 * K * b * posPartPhi Φ (‖u i - x‖ / ε))) ≤
        ε ^ 3 * tauZero K b Φ := fun i ↦ by
    have hnn : ∀ x : Space3, 0 ≤ 1 - Real.exp (-2 * K * b * posPartPhi Φ (‖u i - x‖ / ε)) :=
      fun x ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by
        have := le_max_right (Φ (‖u i - x‖ / ε)) 0; rw [← posPartPhi_def] at this; nlinarith))
    have hR_le := setIntegral_le_integral (s := R) (hint_trans i) (Eventually.of_forall hnn)
    have hsub_eq := integral_sub_left_eq_self
      (fun y : Space3 ↦ 1 - Real.exp (-2 * K * b * posPartPhi Φ (‖y‖ / ε))) volume (u i)
    have hsmul_eq : ∫ y : Space3, (1 - Real.exp (-2 * K * b * posPartPhi Φ (‖y‖ / ε))) =
        ε ^ 3 * tauZero K b Φ := by
      rw [hscale_f, MeasureTheory.Measure.integral_comp_smul_of_nonneg volume
        (fun ξ : Space3 ↦ 1 - Real.exp (-2 * K * b * posPartPhi Φ ‖ξ‖)) ε⁻¹,
        finrank_euclideanSpace, Fintype.card_fin, inv_pow, inv_inv, smul_eq_mul, tauZero_def]
      positivity
    linarith [hR_le, hsub_eq, hsmul_eq]
  have h_fin_R : Fact (volume R < ⊤) := ⟨volume_lt_top_of_real_pos hR_pos⟩
  have hlhs_int : IntegrableOn (fun x : Space3 ↦
      1 - Real.exp (-2 * K * b * ∑ i : Fin p, posPartPhi Φ (‖u i - x‖ / ε))) R :=
    (integrable_const (1 : ℝ)).mono' (aestronglyMeasurable_const.sub
      (aestronglyMeasurable_exp_sum_posPartPhi (hasMorreyPairPotential_continuousOn hΦ)
        (-2 * K * b) ε hε u R)) (Eventually.of_forall fun x ↦ by
      have hsum_nn : 0 ≤ ∑ i : Fin p, posPartPhi Φ (‖u i - x‖ / ε) :=
        Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))]
      linarith [Real.exp_pos (-2 * K * b * ∑ i : Fin p, posPartPhi Φ (‖u i - x‖ / ε))])
  have hint_le : ∫ x in R, (1 - Real.exp (-2 * K * b * ∑ i : Fin p, posPartPhi Φ (‖u i - x‖ / ε)))
      ≤ (p : ℝ) * (ε ^ 3 * tauZero K b Φ) :=
    calc _ ≤ ∫ x in R, ∑ i : Fin p, (1 - Real.exp (-2 * K * b * posPartPhi Φ (‖u i - x‖ / ε))) :=
          integral_mono hlhs_int
            (integrable_finsetSum Finset.univ fun i _ ↦ (hint_trans i).integrableOn) fun x ↦ by
              have ha : ∀ i ∈ Finset.univ, 0 ≤ 2 * K * b * posPartPhi Φ (‖u i - x‖ / ε) :=
                fun i _ ↦ by
                  have := le_max_right (Φ (‖u i - x‖ / ε)) 0
                  rw [← posPartPhi_def] at this; nlinarith
              have hneg_sum : -2 * K * b * ∑ i : Fin p, posPartPhi Φ (‖u i - x‖ / ε) =
                  -∑ i : Fin p, (2 * K * b * posPartPhi Φ (‖u i - x‖ / ε)) := by
                rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
                exact Finset.sum_congr rfl fun _ _ ↦ by ring
              rw [hneg_sum]
              exact (one_sub_exp_sum_le Finset.univ ha).trans_eq
                (Finset.sum_congr rfl fun _ _ ↦ by ring_nf)
      _ = ∑ i : Fin p, ∫ x in R, (1 - Real.exp (-2 * K * b * posPartPhi Φ (‖u i - x‖ / ε))) :=
          integral_finsetSum Finset.univ fun i _ ↦ (hint_trans i).integrableOn
      _ ≤ (p : ℝ) * (ε ^ 3 * tauZero K b Φ) := by
          simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin p))) fun i _ ↦ hsingle i
  exact (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hR_pos.le)).trans_eq (by ring)

private lemma sum_univ_erase_ite {n : ℕ} (a : Fin n) (h : Fin n → ℝ) :
    (∑ b ∈ Finset.univ.erase a, h b) = ∑ b : Fin n, (if b = a then 0 else h b) := by
  have ha :=
    Finset.add_sum_erase Finset.univ (fun b ↦ if b = a then 0 else h b) (Finset.mem_univ a)
  simp only [↓reduceIte, zero_add] at ha
  rw [← ha]; exact Finset.sum_congr rfl fun b hb ↦ by simp [(Finset.mem_erase.mp hb).1]

/-- Inductive lower bound `(6.9)`–`(6.11)` on the positive-part Boltzmann integral over `R^m`. -/
theorem one_sub_exp_wPos_step {K ε b : ℝ} {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (hK : 0 ≤ K) (hε : 0 < ε) (hb : 0 ≤ b)
    {R : Set Space3} (hR_pos : 0 < volume.real R)
    {N l' m : ℕ} (hN : 0 < N) (hlm : l' + m ≤ N) {D ρ : ℝ} (hD : 0 < D)
    (hscale : (N : ℝ) * D * ε ^ 3 = ρ * volume.real R)
    (hh1 : ρ * tauZero K b Φ / D ≤ 1) (x₀ : Config3 l') :
    let h := ρ * tauZero K b Φ / D
    ∏ j ∈ Finset.Ico l' (l' + m), (1 - (j : ℝ) / (N : ℝ) * h) ≤
      (volume.real R) ^ (-(m : ℝ)) *
        ∫ y in Set.pi Set.univ (fun _ : Fin m ↦ R),
          Real.exp
            (-b * (W_Nl_free K ε (posPartPhi Φ) y + W_Nl_cross K ε (posPartPhi Φ) x₀ y)) := by
  intro h
  have hτ_nn : 0 ≤ tauZero K b Φ := by
    rw [tauZero_def]; refine integral_nonneg fun ξ ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr ?_)
    have := le_max_right (Φ ‖ξ‖) 0; rw [← posPartPhi_def] at this; nlinarith [mul_nonneg hK hb]
  have hρ_nn : 0 ≤ ρ := nonneg_of_mul_nonneg_left (hscale ▸ by positivity) hR_pos
  have hh_nn : 0 ≤ h := div_nonneg (mul_nonneg hρ_nn hτ_nn) hD.le
  have hcont := hasMorreyPairPotential_continuousOn hΦ
  have hpos_cont : ContinuousOn (posPartPhi Φ) (Ioi 0) :=
    (continuous_id.max continuous_const).comp_continuousOn hcont
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hratio : ε ^ 3 / volume.real R * tauZero K b Φ = h / (N : ℝ) := by
    have hρ : ε ^ 3 / volume.real R = ρ / ((N : ℝ) * D) := by
      field_simp [hN0, hD.ne', hR_pos.ne']; linarith
    rw [hρ]; dsimp only [h]; field_simp [hN0, hD.ne']
  revert hlm; induction m with
  | zero =>
    intro _
    have hvol0 : volume (Set.pi Set.univ (fun _ : Fin 0 ↦ R)) = 1 := by
      rw [measure_pi_config3, pow_zero]
    have hS0 : Set.pi Set.univ (fun _ : Fin 0 ↦ R) = Set.univ := by ext y; simp
    have hw0 : ∀ y : Config3 0, Real.exp (-b * (W_Nl_free K ε (posPartPhi Φ) y +
        W_Nl_cross K ε (posPartPhi Φ) x₀ y)) = 1 := fun y ↦ by
      rw [W_Nl_free_def, W_Nl_cross_def]; simp
    simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, one_mul, hS0, Measure.restrict_univ,
      hw0, integral_const, smul_eq_mul, mul_one]
    rw [Measure.real_def, show volume (Set.univ : Set (Config3 0)) = 1 by
      simpa [hS0] using hvol0]; simp
  | succ m ih =>
    intro hlm; have ih' := ih (by omega)
    let S_m1 := Set.pi Set.univ (fun _ : Fin (m + 1) ↦ R)
    let S_m := Set.pi Set.univ (fun _ : Fin m ↦ R)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Space3) (Fin.last m)
    have hm := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ Space3) (Fin.last m)
    let Φ₀ := posPartPhi Φ
    let F : Config3 (m + 1) → ℝ :=
      fun y ↦ Real.exp (-b * (W_Nl_free K ε Φ₀ y + W_Nl_cross K ε Φ₀ x₀ y))
    have hF_bd : ∀ {m'} (y : Config3 m'),
        ‖Real.exp (-b * (W_Nl_free K ε Φ₀ y + W_Nl_cross K ε Φ₀ x₀ y))‖ ≤ 1 := fun y ↦ by
      have hW_nn : 0 ≤ W_Nl_free K ε Φ₀ y + W_Nl_cross K ε Φ₀ x₀ y := by
        rw [W_Nl_free_def, W_Nl_cross_def]
        exact add_nonneg (mul_nonneg hK (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          le_max_right _ _)) (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ le_max_right _ _))
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_one_iff.mpr (by nlinarith)
    have h_fin_m1 := fact_volume_pi_lt_top (m + 1) hR_pos
    have hF_int : IntegrableOn F S_m1 :=
      Integrable.of_bound (Real.continuous_exp.comp_aestronglyMeasurable
        (((aestronglyMeasurable_wFree K ε hpos_cont hε S_m1).add
          (aestronglyMeasurable_wCross K ε hpos_cont hε x₀ S_m1)).const_mul (-b)))
        1 (Eventually.of_forall hF_bd)
    have hpre_symm : e.symm ⁻¹' S_m1 = R ×ˢ S_m := by
      ext ⟨x, z⟩
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_imp_iff, e, S_m1,
        S_m, MeasurableEquiv.piFinSuccAbove_symm_apply]
      refine ⟨fun h ↦ ⟨by simpa using h (Fin.last m), fun i ↦ by simpa using h i.castSucc⟩,
        fun ⟨hx, hz⟩ ↦ Fin.lastCases (by simpa using hx) fun i ↦ by simpa using hz i⟩
    have hsplit_F : ∀ (x : Space3) (z : Config3 m), F (e.symm (x, z)) =
        Real.exp (-b * (W_Nl_free K ε Φ₀ z + W_Nl_cross K ε Φ₀ x₀ z)) *
          Real.exp (-2 * K * b * ((∑ i : Fin l', Φ₀ (‖x₀ i - x‖ / ε)) +
            ∑ j : Fin m, Φ₀ (‖z j - x‖ / ε))) := fun x z ↦ by
      let y := e.symm (x, z)
      have hy_last : y (Fin.last m) = x := by simp [y, e]
      have hy_cast : ∀ j : Fin m, y (Fin.castSucc j) = z j := fun j ↦ by simp [y, e]
      have hfree_eq : W_Nl_free K ε Φ₀ y =
          W_Nl_free K ε Φ₀ z + 2 * K * ∑ j : Fin m, Φ₀ (‖z j - x‖ / ε) := by
        rw [W_Nl_free_def, W_Nl_free_def]
        simp only [sum_univ_erase_ite, Fin.sum_univ_castSucc, Fin.castSucc_inj,
          Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm, ↓reduceIte, hy_last, hy_cast,
          Finset.sum_add_distrib]
        have hrev : ∑ j : Fin m, Φ₀ (‖x - z j‖ / ε) = ∑ j : Fin m, Φ₀ (‖z j - x‖ / ε) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [norm_sub_rev]
        rw [hrev]; ring
      have hcross_eq : W_Nl_cross K ε Φ₀ x₀ y =
          W_Nl_cross K ε Φ₀ x₀ z + 2 * K * ∑ i : Fin l', Φ₀ (‖x₀ i - x‖ / ε) := by
        rw [W_Nl_cross_def, W_Nl_cross_def]
        simp_rw [Fin.sum_univ_castSucc, Finset.sum_add_distrib, hy_cast, hy_last]; ring
      dsimp only [F]; rw [hfree_eq, hcross_eq, ← Real.exp_add]; congr 1; ring
    have hcomp_eq : ∫ y in S_m1, F y = ∫ p in R ×ˢ S_m, F (e.symm p) := by
      rw [← hm.symm.setIntegral_preimage_emb e.symm.measurableEmbedding F S_m1, hpre_symm]
    have hInt_prod :
        Integrable (fun p ↦ F (e.symm p)) ((volume.restrict R).prod (volume.restrict S_m)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← hpre_symm]
      exact (hm.symm.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr hF_int
    have hFub : ∫ p in R ×ˢ S_m, F (e.symm p) = ∫ z in S_m, ∫ x in R, F (e.symm (x, z)) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hInt_prod]
    have hinner : ∀ z : Config3 m,
        (1 - ((l' + m : ℕ) : ℝ) / (N : ℝ) * h) *
            Real.exp (-b * (W_Nl_free K ε Φ₀ z + W_Nl_cross K ε Φ₀ x₀ z)) ≤
          (volume.real R)⁻¹ * ∫ x in R, F (e.symm (x, z)) := fun z ↦ by
      let u : Fin (l' + m) → Space3 := Fin.append x₀ z
      have hFub_x : ∫ x in R, F (e.symm (x, z)) =
          Real.exp (-b * (W_Nl_free K ε Φ₀ z + W_Nl_cross K ε Φ₀ x₀ z)) *
            ∫ x in R, Real.exp (-2 * K * b * ∑ q : Fin (l' + m), Φ₀ (‖u q - x‖ / ε)) := by
        have hcongr : ∀ x : Space3, F (e.symm (x, z)) =
            Real.exp (-b * (W_Nl_free K ε Φ₀ z + W_Nl_cross K ε Φ₀ x₀ z)) *
              Real.exp (-2 * K * b * ∑ q : Fin (l' + m), Φ₀ (‖u q - x‖ / ε)) := fun x ↦ by
          rw [hsplit_F x z]; simp only [u, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
        simp_rw [hcongr, integral_const_mul]
      have h1_sub := one_sub_exp_tauZero_integral_le hΦ hK hε hb hR_pos u
      rw [mul_assoc _ (ε ^ 3 / volume.real R), hratio] at h1_sub
      have hsub_int : (volume.real R)⁻¹ *
          ∫ x in R, (1 - Real.exp (-2 * K * b * ∑ q : Fin (l' + m), Φ₀ (‖u q - x‖ / ε))) =
          1 - (volume.real R)⁻¹ *
            ∫ x in R, Real.exp (-2 * K * b * ∑ q : Fin (l' + m), Φ₀ (‖u q - x‖ / ε)) := by
        have h_fin_R : Fact (volume R < ⊤) := ⟨volume_lt_top_of_real_pos hR_pos⟩
        have hI2 : IntegrableOn (fun x : Space3 ↦
            Real.exp (-2 * K * b * ∑ q : Fin (l' + m), Φ₀ (‖u q - x‖ / ε))) R :=
          Integrable.of_bound
            (aestronglyMeasurable_exp_sum_posPartPhi hcont (-2 * K * b) ε hε u R)
            1 (Eventually.of_forall fun x ↦ by
              have hsum_nn : 0 ≤ ∑ q : Fin (l' + m), Φ₀ (‖u q - x‖ / ε) :=
                Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
              rw [Real.norm_of_nonneg (Real.exp_pos _).le]
              exact Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hK hb]))
        rw [integral_sub (integrableOn_const (hs := (volume_lt_top_of_real_pos hR_pos).ne)) hI2,
          setIntegral_const, smul_eq_mul, mul_one, mul_sub, inv_mul_cancel₀ hR_pos.ne']
      have hge_fac : 1 - ((l' + m : ℕ) : ℝ) / (N : ℝ) * h ≤
          (volume.real R)⁻¹ *
            ∫ x in R, Real.exp (-2 * K * b * ∑ q : Fin (l' + m), Φ₀ (‖u q - x‖ / ε)) := by
        change (volume.real R)⁻¹ *
            ∫ x in R, (1 - Real.exp (-2 * K * b * ∑ i : Fin (l' + m), Φ₀ (‖u i - x‖ / ε))) ≤
            ((l' + m : ℕ) : ℝ) * (h / (N : ℝ)) at h1_sub
        linarith [h1_sub, hsub_int, show ((l' + m : ℕ) : ℝ) * (h / (N : ℝ)) =
          ((l' + m : ℕ) : ℝ) / (N : ℝ) * h by ring]
      calc (1 - ((l' + m : ℕ) : ℝ) / (N : ℝ) * h) *
              Real.exp (-b * (W_Nl_free K ε Φ₀ z + W_Nl_cross K ε Φ₀ x₀ z))
          ≤ ((volume.real R)⁻¹ *
                ∫ x in R, Real.exp (-2 * K * b * ∑ q : Fin (l' + m), Φ₀ (‖u q - x‖ / ε))) *
              Real.exp (-b * (W_Nl_free K ε Φ₀ z + W_Nl_cross K ε Φ₀ x₀ z)) :=
            mul_le_mul_of_nonneg_right hge_fac (Real.exp_pos _).le
        _ = (volume.real R)⁻¹ * ∫ x in R, F (e.symm (x, z)) := by rw [hFub_x]; ring
    have hInt_m : IntegrableOn (fun z : Config3 m ↦
        Real.exp (-b * (W_Nl_free K ε Φ₀ z + W_Nl_cross K ε Φ₀ x₀ z))) S_m := by
      have h_fin_m := fact_volume_pi_lt_top m hR_pos
      exact Integrable.of_bound (Real.continuous_exp.comp_aestronglyMeasurable
        (((aestronglyMeasurable_wFree K ε hpos_cont hε S_m).add
          (aestronglyMeasurable_wCross K ε hpos_cont hε x₀ S_m)).const_mul (-b)))
        1 (Eventually.of_forall hF_bd)
    have hmono := integral_mono (hInt_m.const_mul _)
      (hInt_prod.integral_prod_right.const_mul (volume.real R)⁻¹) hinner
    rw [integral_const_mul, ← integral_const_mul] at hmono
    have hpow : (volume.real R) ^ (-((m + 1 : ℕ) : ℝ)) =
        (volume.real R) ^ (-(m : ℝ)) * (volume.real R)⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hR_pos]; congr 1; push_cast; ring
    have hint_outer_le : (1 - ((l' + m : ℕ) : ℝ) / (N : ℝ) * h) *
        ((volume.real R) ^ (-(m : ℝ)) *
          ∫ z in S_m, Real.exp (-b * (W_Nl_free K ε Φ₀ z + W_Nl_cross K ε Φ₀ x₀ z))) ≤
        (volume.real R) ^ (-((m + 1 : ℕ) : ℝ)) * ∫ y in S_m1, F y := by
      calc _ = (volume.real R) ^ (-(m : ℝ)) *
              ∫ z in S_m, (1 - ((l' + m : ℕ) : ℝ) / (N : ℝ) * h) *
                Real.exp (-b * (W_Nl_free K ε Φ₀ z + W_Nl_cross K ε Φ₀ x₀ z)) := by
            rw [integral_const_mul]; ring
        _ ≤ (volume.real R) ^ (-(m : ℝ)) *
              ∫ z in S_m, (volume.real R)⁻¹ * ∫ x in R, F (e.symm (x, z)) :=
            mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hR_pos.le _)
        _ = (volume.real R) ^ (-((m + 1 : ℕ) : ℝ)) * ∫ y in S_m1, F y := by
            rw [hpow, hcomp_eq, hFub, integral_const_mul]; ring
    have hfac_nn : 0 ≤ 1 - ((l' + m : ℕ) : ℝ) / (N : ℝ) * h := by
      have hlt : ((l' + m : ℕ) : ℝ) / (N : ℝ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr hN)]; exact_mod_cast (by omega : l' + m ≤ N)
      nlinarith [mul_le_mul hlt hh1 hh_nn zero_le_one]
    rw [show l' + (m + 1) = (l' + m) + 1 by omega,
      Finset.prod_Ico_succ_top (by omega : l' ≤ l' + m), mul_comm]
    exact (mul_le_mul_of_nonneg_left ih' hfac_nn).trans hint_outer_le

end Papers.arxiv_2608_10612
