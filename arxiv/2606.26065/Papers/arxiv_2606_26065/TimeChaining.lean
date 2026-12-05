module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangqian Zhao, "Localized Centered
   Second-Chaos Operator", arXiv:2606.26065, https://arxiv.org/abs/2606.26065v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_26065/README.md.
-/

public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2606_26065.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.ContinuousMap.Algebra
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Two-Parameter Banach-Valued Dyadic Chaining on `TimeSimplex T`

Formalizes Lemma `lem:time-lift` (`\eqref{eq:time-lift}`) of `arXiv:2606.26065` via two-parameter
dyadic partition-of-unity chaining on `Δ_T = {(t, s) : 0 ≤ s ≤ t ≤ T}`, modification uniqueness,
and the finite-supremum `L^p` estimate used in Theorem `thm:block`.

Main declarations: `isCompact_timeSimplex`, `instCompactSpaceTimeSimplex`, `nonempty_timeSimplex`,
`timeChainingConst`, `twoParam_banach_chaining`, `twoParam_banach_chaining_of_memLp`,
`exists_timeChainingConst`, `continuousModification_ae_eq_of_pointwise_ae`,
`eLpNorm_finset_iSup_enorm_le`, `eLpNorm_finset_sup_le`, `eLpNorm_finset_sup_le_of_memLp`.

Source: Section 3.1 (`zgq123456.tex`). Source discrepancies: None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_26065

open scoped ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

/-! ### 1. Geometry of `TimeSimplex T` and `simplexDist` -/

/-- The time simplex `Δ_T = {(t, s) : 0 ≤ s ≤ t ≤ T}` is compact in `ℝ × ℝ`. -/
theorem isCompact_timeSimplex (T : ℝ) : IsCompact (TimeSimplex T) := by
  have hsub : TimeSimplex T ⊆ Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) T := fun u hu ↦ by
    rw [mem_timeSimplex_iff] at hu; exact ⟨⟨by linarith, hu.2.2⟩, ⟨hu.1, hu.2.1.trans hu.2.2⟩⟩
  have hcl : IsClosed (TimeSimplex T) := by
    rw [show TimeSimplex T = {u : ℝ × ℝ | 0 ≤ u.2} ∩
        ({u : ℝ × ℝ | u.2 ≤ u.1} ∩ {u : ℝ × ℝ | u.1 ≤ T}) by ext u; simp]
    exact (isClosed_le continuous_const continuous_snd).inter
      ((isClosed_le continuous_snd continuous_fst).inter
        (isClosed_le continuous_fst continuous_const))
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hcl hsub

/-- Canonical `CompactSpace` instance on `↥(TimeSimplex T)`. -/
instance instCompactSpaceTimeSimplex (T : ℝ) : CompactSpace ↥(TimeSimplex T) :=
  isCompact_iff_compactSpace.mp (isCompact_timeSimplex T)

/-- For `0 ≤ T`, the time simplex `Δ_T` is nonempty, containing `(0, 0)`. -/
theorem nonempty_timeSimplex {T : ℝ} (hT : 0 ≤ T) : Nonempty ↥(TimeSimplex T) :=
  ⟨⟨(0, 0), by simp [hT]⟩⟩

/-- Nonnegativity of `simplexDist`. -/
lemma simplexDist_nonneg (u v : ℝ × ℝ) : 0 ≤ simplexDist u v := by
  rw [simplexDist_apply]; positivity

/-- Symmetry of `simplexDist`. -/
lemma simplexDist_comm (u v : ℝ × ℝ) : simplexDist u v = simplexDist v u := by
  simp only [simplexDist_apply, abs_sub_comm]

/-- Triangle inequality for `simplexDist`. -/
lemma simplexDist_triangle (u v w : ℝ × ℝ) :
    simplexDist u w ≤ simplexDist u v + simplexDist v w := by
  simp only [simplexDist_apply]; linarith [abs_sub_le u.1 v.1 w.1, abs_sub_le u.2 v.2 w.2]

/-- Product metric distance is bounded by `simplexDist`. -/
lemma dist_le_simplexDist (u v : ℝ × ℝ) : dist u v ≤ simplexDist u v := by
  rw [Prod.dist_eq, simplexDist_apply, Real.dist_eq, Real.dist_eq]
  exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

private lemma continuous_simplexDist_right {T : ℝ} (p : ℝ × ℝ) :
    Continuous (fun u : ↥(TimeSimplex T) ↦ simplexDist u.1 p) := by
  simp only [simplexDist_apply]
  exact ((continuous_fst.comp continuous_subtype_val).sub continuous_const).abs.add
    ((continuous_snd.comp continuous_subtype_val).sub continuous_const).abs

private lemma tendsto_dyadic_zero (c : ℝ) :
    Tendsto (fun m : ℕ ↦ c / (2 : ℝ) ^ m) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := c)).mul
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))

/-! ### 2. Two-Parameter Dyadic Grid and Partition of Unity on `TimeSimplex T` -/

private def gridFinset (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (2 ^ m + 1) ×ˢ Finset.range (2 ^ m + 1)).filter (fun p ↦ p.2 ≤ p.1)

private def gridPt (T : ℝ) (m : ℕ) (p : ℕ × ℕ) : ℝ × ℝ :=
  (T * (p.1 : ℝ) / (2 : ℝ) ^ m, T * (p.2 : ℝ) / (2 : ℝ) ^ m)

private lemma gridPt_mem_timeSimplex {T : ℝ} (hT : 0 ≤ T) {m : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ gridFinset m) : gridPt T m p ∈ TimeSimplex T := by
  simp only [gridFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [mem_timeSimplex_iff]; refine ⟨by dsimp [gridPt]; positivity,
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hp.2) hT) h2m.le, ?_⟩
  dsimp [gridPt]; rw [div_le_iff₀ h2m]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.lt_succ_iff.mp hp.1.1) hT

private lemma gridFinset_card_le (m : ℕ) : (gridFinset m).card ≤ 4 * 4 ^ m :=
  (Finset.card_filter_le _ _).trans <| by
    have h3 : 2 ^ m + 1 ≤ 2 * 2 ^ m := by have := Nat.one_le_pow m 2 (by norm_num); omega
    rw [Finset.card_product, Finset.card_range]
    exact (Nat.mul_le_mul h3 h3).trans_eq <| by rw [show 4 = 2 * 2 by rfl, mul_pow]; ring

private lemma exists_gridPt_dist_le {T : ℝ} (hT : 0 < T) (m : ℕ)
    {u : ℝ × ℝ} (hu : u ∈ TimeSimplex T) :
    ∃ p ∈ gridFinset m, simplexDist u (gridPt T m p) < 2 * T / (2 : ℝ) ^ m := by
  rw [mem_timeSimplex_iff] at hu; rcases hu with ⟨hs0, hst, htT⟩
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  set δ := T / (2 : ℝ) ^ m; have hδ : 0 < δ := div_pos hT h2m
  set k := ⌊u.1 / δ⌋₊; set l := ⌊u.2 / δ⌋₊
  have hlk : l ≤ k := Nat.floor_mono (div_le_div_of_nonneg_right hst hδ.le)
  have hk_le := Nat.floor_le (div_nonneg (hs0.trans hst) hδ.le)
  have hl_le := Nat.floor_le (div_nonneg hs0 hδ.le)
  have hkN : k ≤ 2 ^ m := by exact_mod_cast (by simpa using hk_le.trans (by
    dsimp [δ]; rw [div_div_eq_mul_div, div_le_iff₀ hT]; nlinarith) : (k : ℝ) ≤ (2 ^ m : ℕ))
  have hcoord (a : ℝ) (j : ℕ) (h0 : (j : ℝ) ≤ a / δ) (h1 : a / δ < j + 1) :
      |a - T * (j : ℝ) / (2 : ℝ) ^ m| < δ := by
    rw [show a - T * (j : ℝ) / (2 : ℝ) ^ m = δ * (a / δ - j) by
      dsimp [δ]; field_simp [h2m.ne', hT.ne'], abs_mul, abs_of_pos hδ,
      abs_of_nonneg (sub_nonneg.mpr h0)]; nlinarith
  refine ⟨(k, l), by simp [gridFinset, Nat.lt_succ_of_le hkN,
    Nat.lt_succ_of_le (hlk.trans hkN), hlk], ?_⟩
  rw [simplexDist_apply]; dsimp [gridPt]
  exact (add_lt_add (hcoord u.1 k hk_le (Nat.lt_floor_add_one _))
    (hcoord u.2 l hl_le (Nat.lt_floor_add_one _))).trans_eq (by dsimp [δ]; ring)

private def hatWeight (T : ℝ) (m : ℕ) (p : ℕ × ℕ) (u : ↥(TimeSimplex T)) : ℝ :=
  max 0 (2 * (T / (2 : ℝ) ^ m) - simplexDist u.1 (gridPt T m p))

private def totalWeight (T : ℝ) (m : ℕ) (u : ↥(TimeSimplex T)) : ℝ :=
  ∑ p ∈ gridFinset m, hatWeight T m p u

private lemma continuous_totalWeight (T : ℝ) (m : ℕ) : Continuous (totalWeight T m) := by
  classical
  change Continuous fun u ↦ ∑ p ∈ gridFinset m, hatWeight T m p u
  induction gridFinset m using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (continuous_const.max (continuous_const.sub (continuous_simplexDist_right _))).add ih

private lemma totalWeight_pos {T : ℝ} (hT : 0 < T) (m : ℕ) (u : ↥(TimeSimplex T)) :
    0 < totalWeight T m u := by
  obtain ⟨p₀, hp₀, hdist⟩ := exists_gridPt_dist_le hT m u.2
  exact (lt_max_of_lt_right (sub_pos.mpr (hdist.trans_eq (mul_div_assoc _ _ _)))).trans_le
    (Finset.single_le_sum (f := fun p ↦ hatWeight T m p u) (fun _ _ ↦ le_max_left _ _) hp₀)

private def phi (T : ℝ) (hT : 0 < T) (m : ℕ) (p : ℕ × ℕ) : C(↥(TimeSimplex T), ℝ) where
  toFun u := hatWeight T m p u / totalWeight T m u
  continuous_toFun :=
    (continuous_const.max (continuous_const.sub (continuous_simplexDist_right _))).div
      (continuous_totalWeight T m) fun u ↦ (totalWeight_pos hT m u).ne'

private lemma phi_nonneg {T : ℝ} (hT : 0 < T) (m : ℕ) (p : ℕ × ℕ) (u : ↥(TimeSimplex T)) :
    0 ≤ phi T hT m p u := div_nonneg (le_max_left _ _) (totalWeight_pos hT m u).le

private lemma sum_phi_eq_one {T : ℝ} (hT : 0 < T) (m : ℕ) (u : ↥(TimeSimplex T)) :
    ∑ p ∈ gridFinset m, phi T hT m p u = 1 := by
  change ∑ p ∈ gridFinset m, hatWeight T m p u / totalWeight T m u = 1
  rw [← Finset.sum_div]; exact div_self (totalWeight_pos hT m u).ne'

private lemma simplexDist_lt_of_phi_ne_zero {T : ℝ} (hT : 0 < T) (m : ℕ) {p : ℕ × ℕ}
    {u : ↥(TimeSimplex T)} (hphi : phi T hT m p u ≠ 0) :
    simplexDist u.1 (gridPt T m p) < 2 * (T / (2 : ℝ) ^ m) := by
  have hw : hatWeight T m p u ≠ 0 := fun h0 ↦ hphi (div_eq_zero_iff.mpr (Or.inl h0))
  linarith [show 0 < 2 * (T / (2 : ℝ) ^ m) - simplexDist u.1 (gridPt T m p) by
    simpa [hatWeight] using lt_of_le_of_ne (le_max_left _ _) (Ne.symm hw)]

private def scaleMap {T : ℝ} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (φ : C(↥(TimeSimplex T), ℝ)) : B →L[ℝ] C(↥(TimeSimplex T), B) :=
  LinearMap.mkContinuous
    { toFun b := ⟨fun u ↦ φ u • b, φ.continuous.smul continuous_const⟩
      map_add' b₁ b₂ := by ext u; exact smul_add (φ u) b₁ b₂
      map_smul' r b := by ext u; exact smul_comm (φ u) r b } ‖φ‖ fun b ↦
    (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg φ) (norm_nonneg b))).mpr fun u ↦ by
      change ‖φ u • b‖ ≤ ‖φ‖ * ‖b‖; rw [norm_smul, Real.norm_eq_abs]; gcongr
      exact (Real.norm_eq_abs _).symm.trans_le (ContinuousMap.norm_coe_le_norm φ u)

private def approxProcess {T : ℝ} (hT : 0 < T) {B Ω : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (X : (ℝ × ℝ) → Ω → B) (m : ℕ) (ω : Ω) : C(↥(TimeSimplex T), B) :=
  ∑ p ∈ gridFinset m, scaleMap (phi T hT m p) (X (gridPt T m p) ω)

private lemma approxProcess_apply {T : ℝ} (hT : 0 < T) {B Ω : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] (X : (ℝ × ℝ) → Ω → B) (m : ℕ) (ω : Ω)
    (u : ↥(TimeSimplex T)) :
    approxProcess hT X m ω u = ∑ p ∈ gridFinset m, phi T hT m p u • X (gridPt T m p) ω := by
  simp [approxProcess, scaleMap]

private lemma aestronglyMeasurable_approxProcess {T : ℝ} (hT : 0 < T) {B Ω : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace Ω] {P : Measure Ω}
    {X : (ℝ × ℝ) → Ω → B} (hX : ∀ u ∈ TimeSimplex T, AEStronglyMeasurable (X u) P) (m : ℕ) :
    AEStronglyMeasurable (approxProcess hT X m) P :=
  Finset.aestronglyMeasurable_fun_sum (gridFinset m) fun p hp ↦
    (scaleMap (phi T hT m p)).continuous.comp_aestronglyMeasurable
      (hX (gridPt T m p) (gridPt_mem_timeSimplex hT.le hp))

private def closePairs (T : ℝ) (m : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (gridFinset (m + 1) ×ˢ gridFinset m).filter
    fun qp ↦ simplexDist (gridPt T (m + 1) qp.1) (gridPt T m qp.2) < 3 * T / (2 : ℝ) ^ m

private lemma closePairs_card_le (T : ℝ) (m : ℕ) : (closePairs T m).card ≤ 64 * 16 ^ m :=
  (Finset.card_filter_le _ _).trans <| by
    rw [Finset.card_product]
    exact (Nat.mul_le_mul (gridFinset_card_le (m + 1)) (gridFinset_card_le m)).trans_eq <| by
      rw [pow_succ, show (16 : ℕ) = 4 * 4 by norm_num, mul_pow]; ring

private lemma phi_mul_eq_zero_of_not_close {T : ℝ} (hT : 0 < T) (m : ℕ)
    {qp : (ℕ × ℕ) × (ℕ × ℕ)} (u : ↥(TimeSimplex T)) (hnot : qp ∉ closePairs T m)
    (hmem : qp ∈ gridFinset (m + 1) ×ˢ gridFinset m) :
    phi T hT (m + 1) qp.1 u * phi T hT m qp.2 u = 0 := by
  by_contra hne
  have htri := simplexDist_triangle (gridPt T (m + 1) qp.1) u.1 (gridPt T m qp.2)
  rw [simplexDist_comm (gridPt T (m + 1) qp.1) u.1] at htri
  exact hnot (Finset.mem_filter.mpr ⟨hmem, by
    linarith [simplexDist_lt_of_phi_ne_zero hT (m + 1) (left_ne_zero_of_mul hne),
      simplexDist_lt_of_phi_ne_zero hT m (right_ne_zero_of_mul hne),
      show 2 * (T / (2 : ℝ) ^ (m + 1)) + 2 * (T / (2 : ℝ) ^ m) = 3 * T / (2 : ℝ) ^ m by
        rw [pow_succ]; ring]⟩)

private lemma lintegral_finset_sum_ae {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) P) :
    ∫⁻ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫⁻ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha, lintegral_add_left' (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma eLpNorm_finset_lpow_le {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ≥0∞) (hf : ∀ i ∈ s, AEMeasurable (f i) P) {p : ℝ} (hp : 0 < p) :
    eLpNorm (fun ω ↦ (∑ i ∈ s, f i ω ^ p) ^ (1 / p)) (ENNReal.ofReal p) P =
      (∑ i ∈ s, eLpNorm (f i) (ENNReal.ofReal p) P ^ p) ^ (1 / p) := by
  have hp0 := ENNReal.ofReal_ne_zero_iff.mpr hp; have htoReal := ENNReal.toReal_ofReal hp.le
  have hG := (Finset.aemeasurable_fun_sum s fun i hi ↦ (hf i hi).pow_const p).pow_const (1 / p)
  have hpow : eLpNorm (fun ω ↦ (∑ i ∈ s, f i ω ^ p) ^ (1 / p)) (ENNReal.ofReal p) P ^ p =
      ∑ i ∈ s, eLpNorm (f i) (ENNReal.ofReal p) P ^ p := by
    rw [show eLpNorm (fun ω ↦ (∑ i ∈ s, f i ω ^ p) ^ (1 / p)) (ENNReal.ofReal p) P ^ p =
        ∫⁻ ω, ((∑ i ∈ s, f i ω ^ p) ^ (1 / p)) ^ p ∂P by
      simpa [htoReal] using TauCeti.eLpNorm_rpow_eq_lintegral hp0 ENNReal.ofReal_ne_top hG,
      lintegral_congr fun ω ↦ by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one],
      lintegral_finset_sum_ae s fun i hi ↦ (hf i hi).pow_const p]
    exact Finset.sum_congr rfl fun i hi ↦ by
      simpa [htoReal] using
        (TauCeti.eLpNorm_rpow_eq_lintegral hp0 ENNReal.ofReal_ne_top (hf i hi)).symm
  simpa [← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne'] using congrArg (· ^ (1 / p)) hpow

private lemma norm_le_sum_rpow {ι E : Type*} [NormedAddCommGroup E] (s : Finset ι) (f : ι → E)
    {p : ℝ} (hp : 0 < p) {i : ι} (hi : i ∈ s) : ‖f i‖ ≤ (∑ j ∈ s, ‖f j‖ ^ p) ^ (1 / p) := by
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) (Finset.single_le_sum
    (f := fun j ↦ ‖f j‖ ^ p) (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hi)
    (one_div_nonneg.mpr hp.le)
  rwa [one_div, Real.rpow_rpow_inv (norm_nonneg _) hp.ne', ← one_div] at h2

private lemma approxProcess_diff_norm_le {T : ℝ} (hT : 0 < T) {B Ω : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (X : (ℝ × ℝ) → Ω → B) (m : ℕ) (p0 : ℝ) (hp0 : 0 < p0) (ω : Ω) :
    ‖approxProcess hT X (m + 1) ω - approxProcess hT X m ω‖ ≤
      (∑ qp ∈ closePairs T m,
        ‖X (gridPt T (m + 1) qp.1) ω - X (gridPt T m qp.2) ω‖ ^ p0) ^ (1 / p0) := by
  rw [ContinuousMap.norm_le _ (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _)]
  intro u; have hsum1 := sum_phi_eq_one hT (m + 1) u; have hsum0 := sum_phi_eq_one hT m u
  have hw_sum : ∑ qp ∈ closePairs T m, phi T hT (m + 1) qp.1 u * phi T hT m qp.2 u = 1 := by
    rw [Finset.sum_subset (show closePairs T m ⊆ _ from Finset.filter_subset _ _)
      fun _ hm hn ↦ phi_mul_eq_zero_of_not_close hT m u hn hm, Finset.sum_product]
    dsimp only; simp_rw [← Finset.mul_sum, hsum0, mul_one]; exact hsum1
  rw [ContinuousMap.sub_apply, show approxProcess hT X (m + 1) ω u - approxProcess hT X m ω u =
      ∑ qp ∈ closePairs T m, (phi T hT (m + 1) qp.1 u * phi T hT m qp.2 u) •
        (X (gridPt T (m + 1) qp.1) ω - X (gridPt T m qp.2) ω) from by
    symm; rw [Finset.sum_subset (show closePairs T m ⊆ _ from Finset.filter_subset _ _)
      fun _ hm hn ↦ by rw [phi_mul_eq_zero_of_not_close hT m u hn hm, zero_smul],
      Finset.sum_product]
    dsimp only; simp_rw [smul_sub, Finset.sum_sub_distrib, approxProcess_apply]; congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [← Finset.sum_smul, ← Finset.mul_sum, hsum0, mul_one]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [← Finset.sum_smul, ← Finset.sum_mul, hsum1, one_mul]]
  refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun qp hqp ↦ ?_).trans_eq
    (by rw [← Finset.sum_mul, hw_sum, one_mul])
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (phi_nonneg hT _ _ _) (phi_nonneg hT _ _ _))]
  exact mul_le_mul_of_nonneg_left (norm_le_sum_rpow (closePairs T m)
    (fun q ↦ X (gridPt T (m + 1) q.1) ω - X (gridPt T m q.2) ω) hp0 hqp)
    (mul_nonneg (phi_nonneg hT _ _ _) (phi_nonneg hT _ _ _))

private lemma eLpNorm_approxProcess_diff_le {T p0 θ R1 : ℝ} (hT : 0 < T)
    (hp0 : 2 ≤ p0) (hθ_pos : 0 < θ) (hR1 : 0 ≤ R1)
    {B Ω : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace Ω] {P : Measure Ω}
    {X : (ℝ × ℝ) → Ω → B} (hX_meas : ∀ u ∈ TimeSimplex T, AEStronglyMeasurable (X u) P)
    (hX_inc : ∀ u ∈ TimeSimplex T, ∀ v ∈ TimeSimplex T,
      eLpNorm (fun ω ↦ X u ω - X v ω) (ENNReal.ofReal p0) P ≤
        ENNReal.ofReal (R1 * simplexDist u v ^ θ)) (m : ℕ) :
    eLpNorm (fun ω ↦ approxProcess hT X (m + 1) ω - approxProcess hT X m ω)
        (ENNReal.ofReal p0) P ≤
      ENNReal.ofReal (64 ^ (1 / p0) * (3 * T) ^ θ * R1 * ((2 : ℝ) ^ (4 / p0 - θ)) ^ m) := by
  have hp0_pos : 0 < p0 := by linarith
  let Δ : ((ℕ × ℕ) × (ℕ × ℕ)) → Ω → B :=
    fun qp ω ↦ X (gridPt T (m + 1) qp.1) ω - X (gridPt T m qp.2) ω
  have hΔ_meas : ∀ qp ∈ closePairs T m, AEStronglyMeasurable (Δ qp) P := fun qp hqp ↦ by
    have hm := Finset.mem_product.mp (Finset.mem_filter.mp hqp).1
    exact (hX_meas _ (gridPt_mem_timeSimplex hT.le hm.1)).sub
      (hX_meas _ (gridPt_mem_timeSimplex hT.le hm.2))
  have hD_le_G : ∀ ω, ‖approxProcess hT X (m + 1) ω - approxProcess hT X m ω‖ₑ ≤
      (∑ qp ∈ closePairs T m, ‖Δ qp ω‖ₑ ^ p0) ^ (1 / p0) := fun ω ↦ by
    rw [← eNorm_norm, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _)]
    refine (ENNReal.ofReal_le_ofReal (approxProcess_diff_norm_le hT X m p0 hp0_pos ω)).trans_eq ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
        (by positivity), ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    simp_rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0_pos.le, ofReal_norm]; rfl
  have hterm : ∀ qp ∈ closePairs T m, eLpNorm (fun ω ↦ ‖Δ qp ω‖ₑ) (ENNReal.ofReal p0) P ^ p0 ≤
      ENNReal.ofReal ((R1 * (3 * T / (2 : ℝ) ^ m) ^ θ) ^ p0) := fun qp hqp ↦ by
    have hflt := Finset.mem_filter.mp hqp; have hm := Finset.mem_product.mp hflt.1
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0_pos.le]
    refine ENNReal.rpow_le_rpow ?_ hp0_pos.le; rw [eLpNorm_eNorm (Δ qp) (hΔ_meas qp hqp)]
    exact (hX_inc _ (gridPt_mem_timeSimplex hT.le hm.1) _
      (gridPt_mem_timeSimplex hT.le hm.2)).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (simplexDist_nonneg _ _)
          hflt.2.le hθ_pos.le) hR1))
  have hsimp : (64 * ((2 : ℝ) ^ 4) ^ m * (R1 * (3 * T / (2 : ℝ) ^ m) ^ θ) ^ p0) ^ (1 / p0) =
      64 ^ (1 / p0) * (3 * T) ^ θ * R1 * ((2 : ℝ) ^ (4 / p0 - θ)) ^ m := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by norm_num) (by positivity),
      one_div, Real.rpow_rpow_inv (by positivity) hp0_pos.ne', ← one_div,
      Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast ((2 : ℝ) ^ 4) m,
      ← Real.rpow_natCast (2 : ℝ) 4, Nat.cast_ofNat, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast ((2 : ℝ) ^ (4 / p0 - θ)) m, ← Real.rpow_mul (by norm_num),
      show 64 ^ (1 / p0) * (2 : ℝ) ^ (4 * ((m : ℝ) * (1 / p0))) *
          (R1 * ((3 * T) ^ θ / (2 : ℝ) ^ ((m : ℝ) * θ))) = 64 ^ (1 / p0) * (3 * T) ^ θ * R1 *
          ((2 : ℝ) ^ (4 * ((m : ℝ) * (1 / p0))) / (2 : ℝ) ^ ((m : ℝ) * θ)) by ring,
      ← Real.rpow_sub (by norm_num)]; congr 2; ring
  have h2 : ∑ qp ∈ closePairs T m, eLpNorm (fun ω ↦ ‖Δ qp ω‖ₑ) (ENNReal.ofReal p0) P ^ p0 ≤
      ENNReal.ofReal (64 * ((2 : ℝ) ^ 4) ^ m * (R1 * (3 * T / (2 : ℝ) ^ m) ^ θ) ^ p0) := by
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by
      exact_mod_cast (closePairs_card_le T m).trans_eq (by norm_num [pow_mul])) (by positivity))
  refine (eLpNorm_mono_eNorm (g := fun ω ↦ (∑ qp ∈ closePairs T m, ‖Δ qp ω‖ₑ ^ p0) ^ (1 / p0))
    ((aestronglyMeasurable_approxProcess hT hX_meas (m + 1)).sub
      (aestronglyMeasurable_approxProcess hT hX_meas m)) hD_le_G).trans ?_
  rw [eLpNorm_finset_lpow_le _ _ (fun qp hqp ↦ (hΔ_meas qp hqp).eNorm) hp0_pos]
  exact (ENNReal.rpow_le_rpow h2 (by positivity)).trans_eq
    (by rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), hsimp])

/-! ### 3. Chaining Constant and Lemma `lem:time-lift` -/

/-- Universal constant `C(T, p₀, θ) ≥ 4` appearing in `\eqref{eq:time-lift}`. -/
def timeChainingConst (T p0 θ : ℝ) : ℝ :=
  4 + max 0 (64 ^ (1 / p0) * (3 * max T 0) ^ θ / (1 - (2 : ℝ) ^ (4 / p0 - θ)))

/-- Definitional expansion of `timeChainingConst`. -/
lemma timeChainingConst_def (T p0 θ : ℝ) : timeChainingConst T p0 θ =
    4 + max 0 (64 ^ (1 / p0) * (3 * max T 0) ^ θ / (1 - (2 : ℝ) ^ (4 / p0 - θ))) := by
  unfold timeChainingConst; rfl

/-- `timeChainingConst T p0 θ` is always at least `4`. -/
lemma timeChainingConst_ge_four (T p0 θ : ℝ) : 4 ≤ timeChainingConst T p0 θ := by
  rw [timeChainingConst_def]
  linarith [le_max_left 0 (64 ^ (1 / p0) * (3 * max T 0) ^ θ / (1 - (2 : ℝ) ^ (4 / p0 - θ)))]

/-- Nonnegativity of `timeChainingConst T p0 θ`. -/
lemma timeChainingConst_nonneg (T p0 θ : ℝ) : 0 ≤ timeChainingConst T p0 θ :=
  (by norm_num : (0 : ℝ) ≤ 4).trans (timeChainingConst_ge_four T p0 θ)

private lemma eLpNorm_approxProcess_zero_le {T p0 R0 : ℝ} (hT : 0 < T) (hp0 : 2 ≤ p0)
    (hR0 : 0 ≤ R0) {B Ω : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [MeasurableSpace Ω] {P : Measure Ω} {X : (ℝ × ℝ) → Ω → B}
    (hX_meas : ∀ u ∈ TimeSimplex T, AEStronglyMeasurable (X u) P)
    (hX_bound : ∀ u ∈ TimeSimplex T, eLpNorm (X u) (ENNReal.ofReal p0) P ≤ ENNReal.ofReal R0) :
    eLpNorm (approxProcess hT X 0) (ENNReal.ofReal p0) P ≤ ENNReal.ofReal (4 * R0) := by
  have hpt : ∀ ω, ‖approxProcess hT X 0 ω‖ ≤
      (∑ p ∈ gridFinset 0, fun ω ↦ ‖X (gridPt T 0 p) ω‖) ω := fun ω ↦ by
    rw [Finset.sum_apply]
    refine (ContinuousMap.norm_le _ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mpr fun u ↦ ?_
    rw [approxProcess_apply]; refine (norm_sum_le _ _).trans <| Finset.sum_le_sum fun p hp ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (phi_nonneg hT 0 p u)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((Finset.single_le_sum
      (fun q _ ↦ phi_nonneg hT 0 q u) hp).trans_eq (sum_phi_eq_one hT 0 u))
  refine ((eLpNorm_mono_real (aestronglyMeasurable_approxProcess hT hX_meas 0) hpt).trans
    (eLpNorm_sum_le (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)))).trans ?_
  refine (Finset.sum_le_sum (g := fun _ ↦ ENNReal.ofReal R0) fun p hp ↦ by
    rw [eLpNorm_norm _ (hX_meas _ (gridPt_mem_timeSimplex hT.le hp))]
    exact hX_bound _ (gridPt_mem_timeSimplex hT.le hp)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (by simpa using gridFinset_card_le 0 : (gridFinset 0).card ≤ 4)) hR0)

private lemma twoParam_banach_chaining_pos {T p0 θ : ℝ} (hT : 0 < T)
    (hp0 : 2 ≤ p0) (hθ_pos : 0 < θ) (hp0_gt : 4 / θ < p0)
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {R0 R1 : ℝ} (hR0 : 0 ≤ R0) (hR1 : 0 ≤ R1) {X : (ℝ × ℝ) → Ω → B}
    (hX_meas : ∀ u ∈ TimeSimplex T, AEStronglyMeasurable (X u) P)
    (hX_bound : ∀ u ∈ TimeSimplex T, eLpNorm (X u) (ENNReal.ofReal p0) P ≤ ENNReal.ofReal R0)
    (hX_inc : ∀ u ∈ TimeSimplex T, ∀ v ∈ TimeSimplex T,
      eLpNorm (fun ω ↦ X u ω - X v ω) (ENNReal.ofReal p0) P ≤
        ENNReal.ofReal (R1 * simplexDist u v ^ θ)) :
    ∃ Y : Ω → C(↥(TimeSimplex T), B), AEStronglyMeasurable Y P ∧
      (∀ u (hu : u ∈ TimeSimplex T), ∀ᵐ ω ∂P, Y ω ⟨u, hu⟩ = X u ω) ∧
      (∀ {p : ℝ}, 2 ≤ p → p ≤ p0 → eLpNorm (fun ω ↦ ‖Y ω‖) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (timeChainingConst T p0 θ * (R0 + R1))) := by
  have hp0_pos : 0 < p0 := by linarith
  have h1_le_p0 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p0 :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)
  let r := (2 : ℝ) ^ (4 / p0 - θ); have hr_nn : 0 ≤ r := by positivity
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by
    linarith [(div_lt_iff₀ hp0_pos).mpr (mul_comm p0 θ ▸ (div_lt_iff₀ hθ_pos).mp hp0_gt)])
  let A := 64 ^ (1 / p0) * (3 * T) ^ θ * R1; let a : ℕ → ℝ := fun m ↦ A * r ^ m
  have ha_nn : ∀ m, 0 ≤ a m := fun m ↦ mul_nonneg (by positivity) (pow_nonneg hr_nn m)
  have ha_sum : Summable a := (summable_geometric_of_lt_one hr_nn hr_lt).mul_left A
  let Ym := approxProcess hT X
  let Dm : ℕ → Ω → C(↥(TimeSimplex T), B) := fun m ω ↦ Ym (m + 1) ω - Ym m ω
  have hYm_meas := aestronglyMeasurable_approxProcess hT hX_meas
  have hDm_meas : ∀ m, AEStronglyMeasurable (Dm m) P :=
    fun m ↦ (hYm_meas (m + 1)).sub (hYm_meas m)
  have hDm_bound := eLpNorm_approxProcess_diff_le hT hp0 hθ_pos hR1 hX_meas hX_inc
  have h_int_tsum : ∫⁻ ω, ∑' m : ℕ, ‖Dm m ω‖ₑ ∂P ≠ ⊤ := by
    rw [lintegral_tsum fun m ↦ (hDm_meas m).eNorm]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((tsum_le_tsum fun m ↦
      (eLpNorm_one_eq_lintegral_eNorm (hDm_meas m)).symm.le.trans
        ((eLpNorm_le_eLpNorm_of_exponent_le h1_le_p0).trans (hDm_bound m))).trans_eq
      (ENNReal.ofReal_tsum_of_nonneg ha_nn ha_sum).symm)
  have hsum_meas : AEMeasurable (fun ω ↦ ∑' m : ℕ, ‖Dm m ω‖ₑ) P := by
    simp_rw [ENNReal.tsum_eq_iSup_nat]
    exact AEMeasurable.iSup fun N ↦ Finset.aemeasurable_fun_sum _ fun m _ ↦ (hDm_meas m).eNorm
  have h_summable_ae : ∀ᵐ ω ∂P, Summable (fun m ↦ Dm m ω) := by
    filter_upwards [ae_lt_top' hsum_meas h_int_tsum] with ω hω
    have hnn : Summable (fun m : ℕ ↦ ‖Dm m ω‖₊) :=
      ENNReal.tsum_coe_ne_top_iff_summable.mp (by simpa [eNorm_eq_nnNorm] using hω.ne)
    exact Summable.of_norm (by simpa using NNReal.summable_coe.mpr hnn)
  have hteles : ∀ m ω, Ym 0 ω + ∑ k ∈ Finset.range m, Dm k ω = Ym m ω := fun m ω ↦ by
    dsimp [Dm]; rw [Finset.sum_range_sub (fun k ↦ Ym k ω) m, add_sub_cancel]
  let Y : Ω → C(↥(TimeSimplex T), B) := fun ω ↦ Ym 0 ω + ∑' m : ℕ, Dm m ω
  have h_tendsto_ae : ∀ᵐ ω ∂P, Tendsto (fun m ↦ Ym m ω) atTop (𝓝 (Y ω)) :=
    h_summable_ae.mono fun ω hω ↦ by
      simpa [Y, hteles] using (tendsto_const_nhds (x := Ym 0 ω)).add hω.hasSum.tendsto_sum_nat
  have hY_meas := aestronglyMeasurable_of_tendsto_ae atTop hYm_meas h_tendsto_ae
  have hconst_bound : 4 * R0 + A / (1 - r) ≤ timeChainingConst T p0 θ * (R0 + R1) := by
    have hCB : 64 ^ (1 / p0) * (3 * T) ^ θ / (1 - r) ≤ timeChainingConst T p0 θ := by
      rw [timeChainingConst_def, max_eq_left hT.le]; dsimp [r]
      linarith [le_max_right (0 : ℝ) (64 ^ (1 / p0) * (3 * T) ^ θ / (1 - (2 : ℝ) ^ (4 / p0 - θ)))]
    rw [show A / (1 - r) = (64 ^ (1 / p0) * (3 * T) ^ θ / (1 - r)) * R1 by dsimp [A]; ring]
    nlinarith [timeChainingConst_ge_four T p0 θ]
  have hYm_bound : ∀ m, eLpNorm (Ym m) (ENNReal.ofReal p0) P ≤
      ENNReal.ofReal (timeChainingConst T p0 θ * (R0 + R1)) := fun m ↦ by
    rw [show Ym m = Ym 0 + ∑ k ∈ Finset.range m, Dm k from
      funext fun ω ↦ by simpa [Finset.sum_apply] using (hteles m ω).symm]
    refine (eLpNorm_add_le h1_le_p0).trans ((add_le_add
      (eLpNorm_approxProcess_zero_le hT hp0 hR0 hX_meas hX_bound)
      ((eLpNorm_sum_le h1_le_p0).trans (Finset.sum_le_sum fun k _ ↦ hDm_bound k))).trans ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ ha_nn k,
      ← ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun k _ ↦ ha_nn k)]
    exact ENNReal.ofReal_le_ofReal (((add_le_add le_rfl (ha_sum.sum_le_tsum _ fun k _ ↦
      ha_nn k)).trans_eq (by dsimp [a]; rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt,
        ← div_eq_mul_inv])).trans hconst_bound)
  have hY_p0 := Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hYm_bound) hYm_meas
    hY_meas h_tendsto_ae
  refine ⟨Y, hY_meas, ?_, fun {p} _ hp_le ↦ ?_⟩
  · intro u hu; let pt : ↥(TimeSimplex T) := ⟨u, hu⟩
    have h_pt_bound : ∀ m, eLpNorm (fun ω ↦ Ym m ω pt - X u ω) (ENNReal.ofReal p0) P ≤
        ENNReal.ofReal (R1 * (2 * (T / (2 : ℝ) ^ m)) ^ θ) := fun m ↦ by
      rw [show (fun ω ↦ Ym m ω pt - X u ω) =
          ∑ p ∈ gridFinset m, (phi T hT m p pt) • (fun ω ↦ X (gridPt T m p) ω - X u ω) from by
        ext ω; simp only [Ym, approxProcess_apply, Finset.sum_apply, Pi.smul_apply]
        conv_lhs =>
          rw [show X u ω = ∑ p ∈ gridFinset m, phi T hT m p pt • X u ω by
            rw [← Finset.sum_smul, sum_phi_eq_one hT m pt, one_smul], ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun p _ ↦ by rw [smul_sub]]
      refine (eLpNorm_sum_le h1_le_p0).trans ((Finset.sum_le_sum
        (g := fun p ↦ ENNReal.ofReal (phi T hT m p pt) *
          ENNReal.ofReal (R1 * (2 * (T / (2 : ℝ) ^ m)) ^ θ)) fun p hp ↦ ?_).trans_eq ?_)
      · rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (phi_nonneg hT m p pt)]
        by_cases hphi0 : phi T hT m p pt = 0
        · simp [hphi0]
        · exact mul_le_mul_of_nonneg_left ((hX_inc _ (gridPt_mem_timeSimplex hT.le hp) u hu).trans
            (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
              (simplexDist_nonneg _ _) (simplexDist_comm (gridPt T m p) u ▸
                (simplexDist_lt_of_phi_ne_zero hT m hphi0).le) hθ_pos.le) hR1))) (by positivity)
      · rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun p _ ↦ phi_nonneg hT m p pt,
          sum_phi_eq_one hT m pt, ENNReal.ofReal_one, one_mul]
    have h_tendsto_zero : Tendsto (fun m : ℕ ↦ R1 * (2 * (T / (2 : ℝ) ^ m)) ^ θ) atTop (𝓝 0) := by
      simpa [mul_div_assoc, Real.zero_rpow hθ_pos.ne'] using (tendsto_const_nhds (x := R1)).mul
        ((Real.continuous_rpow_const hθ_pos.le).continuousAt.tendsto.comp
          (tendsto_dyadic_zero (2 * T)))
    have h_zero : eLpNorm (fun ω ↦ Y ω pt - X u ω) 1 P = 0 := by
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
      rw [zero_add, ENNReal.coe_nnreal_eq]
      refine Lp.eLpNorm_le_of_ae_tendsto ?_
        (fun m ↦ ((ContinuousMap.evalCLM ℝ pt).continuous.comp_aestronglyMeasurable
          (hYm_meas m)).sub (hX_meas u hu))
        (((ContinuousMap.evalCLM ℝ pt).continuous.comp_aestronglyMeasurable hY_meas).sub
          (hX_meas u hu))
        (h_tendsto_ae.mono fun ω hω ↦
          ((ContinuousMap.evalCLM ℝ pt).continuous.continuousAt.tendsto.comp hω).sub
            tendsto_const_nhds)
      filter_upwards [h_tendsto_zero.eventually (gt_mem_nhds (NNReal.coe_pos.mpr hε))] with m hm
      exact (eLpNorm_le_eLpNorm_of_exponent_le h1_le_p0).trans
        ((h_pt_bound m).trans (ENNReal.ofReal_le_ofReal hm.le))
    filter_upwards [(eLpNorm_eq_zero_iff one_ne_zero).mp h_zero] with ω hω
    exact sub_eq_zero.mp hω
  · rw [eLpNorm_norm Y hY_meas]
    exact (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hp_le)).trans hY_p0

/-- Lemma `lem:time-lift` (`\eqref{eq:time-lift}`): two-parameter Banach-valued dyadic chaining
on `TimeSimplex T`, producing an `AEStronglyMeasurable` `C(↥(TimeSimplex T), B)`-valued
continuous modification with uniform `L^p` sup-norm bound governed by `timeChainingConst T p0 θ`.
(Essential separability is carried by `AEStronglyMeasurable`; `0 < θ` suffices.) -/
theorem twoParam_banach_chaining {T p0 θ : ℝ} (hT : 0 ≤ T)
    (hp0 : 2 ≤ p0) (hθ_pos : 0 < θ) (hp0_gt : 4 / θ < p0)
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R0 R1 : ℝ} (hR0 : 0 ≤ R0) (hR1 : 0 ≤ R1) {X : (ℝ × ℝ) → Ω → B}
    (hX_meas : ∀ u ∈ TimeSimplex T, AEStronglyMeasurable (X u) P)
    (hX_bound : ∀ u ∈ TimeSimplex T, eLpNorm (X u) (ENNReal.ofReal p0) P ≤ ENNReal.ofReal R0)
    (hX_inc : ∀ u ∈ TimeSimplex T, ∀ v ∈ TimeSimplex T,
      eLpNorm (fun ω ↦ X u ω - X v ω) (ENNReal.ofReal p0) P ≤
        ENNReal.ofReal (R1 * simplexDist u v ^ θ)) :
    ∃ Y : Ω → C(↥(TimeSimplex T), B), AEStronglyMeasurable Y P ∧
      (∀ u (hu : u ∈ TimeSimplex T), ∀ᵐ ω ∂P, Y ω ⟨u, hu⟩ = X u ω) ∧
      (∀ {p : ℝ}, 2 ≤ p → p ≤ p0 → eLpNorm (fun ω ↦ ‖Y ω‖) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (timeChainingConst T p0 θ * (R0 + R1))) ∧
      (∀ {p : ℝ}, 2 ≤ p → p ≤ p0 → MemLp Y (ENNReal.ofReal p) P) ∧
      (∀ {p : ℝ}, 2 ≤ p → p ≤ p0 →
        (eLpNorm (fun ω ↦ ‖Y ω‖) (ENNReal.ofReal p) P).toReal ≤
          timeChainingConst T p0 θ * (R0 + R1)) := by
  obtain ⟨Y, hY_meas, hY_mod, hY_eLp⟩ : ∃ Y : Ω → C(↥(TimeSimplex T), B),
      AEStronglyMeasurable Y P ∧ (∀ u (hu : u ∈ TimeSimplex T), ∀ᵐ ω ∂P, Y ω ⟨u, hu⟩ = X u ω) ∧
      (∀ {p : ℝ}, 2 ≤ p → p ≤ p0 → eLpNorm (fun ω ↦ ‖Y ω‖) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (timeChainingConst T p0 θ * (R0 + R1))) := by
    rcases eq_or_lt_of_le hT with rfl | hT_pos
    · have h00 : (0, 0) ∈ TimeSimplex 0 := by simp
      have hY_meas := (ContinuousMap.continuous_of_continuous_uncurry
        (fun b : B ↦ ContinuousMap.const ↥(TimeSimplex 0) b)
        continuous_fst).comp_aestronglyMeasurable (hX_meas (0, 0) h00)
      refine ⟨fun ω ↦ ContinuousMap.const _ (X (0, 0) ω), hY_meas, fun u hu ↦ ?_,
        fun {p} _ hp_le ↦ ?_⟩
      · have hu0 : u = (0, 0) := by rw [mem_timeSimplex_iff] at hu; ext <;> linarith
        subst hu0; exact Eventually.of_forall fun _ ↦ rfl
      · refine (eLpNorm_norm _ hY_meas ▸ eLpNorm_mono_real hY_meas fun ω ↦
          (ContinuousMap.norm_le _ (norm_nonneg (X (0, 0) ω))).mpr fun _ ↦ by simp).trans ?_
        rw [eLpNorm_norm (X (0, 0)) (hX_meas (0, 0) h00)]
        refine ((eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hp_le)).trans
          (hX_bound (0, 0) h00)).trans (ENNReal.ofReal_le_ofReal ?_)
        nlinarith [timeChainingConst_ge_four 0 p0 θ]
    · exact twoParam_banach_chaining_pos hT_pos hp0 hθ_pos hp0_gt hR0 hR1 hX_meas hX_bound hX_inc
  refine ⟨Y, hY_meas, hY_mod, hY_eLp,
    fun {p} hp hp_le ↦ (eLpNorm_norm Y hY_meas ▸ hY_eLp hp hp_le).trans_lt ENNReal.ofReal_lt_top,
    fun {p} hp hp_le ↦ (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hY_eLp hp hp_le)).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (timeChainingConst_nonneg T p0 θ) (add_nonneg hR0 hR1)))⟩

/-- `MemLp` / `.toReal` formulation of `twoParam_banach_chaining` (Lemma `lem:time-lift`). -/
theorem twoParam_banach_chaining_of_memLp {T p0 θ : ℝ} (hT : 0 ≤ T)
    (hp0 : 2 ≤ p0) (hθ_pos : 0 < θ) (hp0_gt : 4 / θ < p0)
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R0 R1 : ℝ} (hR0 : 0 ≤ R0) (hR1 : 0 ≤ R1) {X : (ℝ × ℝ) → Ω → B}
    (hX_mem : ∀ u ∈ TimeSimplex T, MemLp (X u) (ENNReal.ofReal p0) P)
    (hX_bound : ∀ u ∈ TimeSimplex T,
      (eLpNorm (fun ω ↦ ‖X u ω‖) (ENNReal.ofReal p0) P).toReal ≤ R0)
    (hX_inc : ∀ u ∈ TimeSimplex T, ∀ v ∈ TimeSimplex T,
      (eLpNorm (fun ω ↦ ‖X u ω - X v ω‖) (ENNReal.ofReal p0) P).toReal ≤
        R1 * simplexDist u v ^ θ) :
    ∃ Y : Ω → C(↥(TimeSimplex T), B), AEStronglyMeasurable Y P ∧
      (∀ u (hu : u ∈ TimeSimplex T), ∀ᵐ ω ∂P, Y ω ⟨u, hu⟩ = X u ω) ∧
      (∀ {p : ℝ}, 2 ≤ p → p ≤ p0 → MemLp Y (ENNReal.ofReal p) P) ∧
      (∀ {p : ℝ}, 2 ≤ p → p ≤ p0 →
        (eLpNorm (fun ω ↦ ‖Y ω‖) (ENNReal.ofReal p) P).toReal ≤
          timeChainingConst T p0 θ * (R0 + R1)) := by
  obtain ⟨Y, hY_meas, hY_mod, _, hY_mem, hY_toReal⟩ := twoParam_banach_chaining hT hp0 hθ_pos
    hp0_gt hR0 hR1 (fun u hu ↦ (hX_mem u hu).aestronglyMeasurable) (fun u hu ↦ by
      rw [← ENNReal.ofReal_toReal (hX_mem u hu).eLpNorm_ne_top,
        ← eLpNorm_norm (X u) (hX_mem u hu).aestronglyMeasurable]
      exact ENNReal.ofReal_le_ofReal (hX_bound u hu))
    fun u hu v hv ↦ by
      have hsub := (hX_mem u hu).sub (hX_mem v hv)
      change eLpNorm (X u - X v) (ENNReal.ofReal p0) P ≤ _
      rw [← ENNReal.ofReal_toReal hsub.eLpNorm_ne_top,
        ← eLpNorm_norm (X u - X v) hsub.aestronglyMeasurable]
      exact ENNReal.ofReal_le_ofReal (hX_inc u hu v hv)
  exact ⟨Y, hY_meas, hY_mod, hY_mem, hY_toReal⟩

/-- Existential form of Lemma `lem:time-lift` (`C ≥ 0` depends only on `(T, p0, θ)`). -/
theorem exists_timeChainingConst {T p0 θ : ℝ} (hT : 0 ≤ T)
    (hp0 : 2 ≤ p0) (hθ_pos : 0 < θ) (hp0_gt : 4 / θ < p0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
        {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {R0 R1 : ℝ},
        0 ≤ R0 → 0 ≤ R1 → ∀ {X : (ℝ × ℝ) → Ω → B},
          (∀ u ∈ TimeSimplex T, MemLp (X u) (ENNReal.ofReal p0) P) →
          (∀ u ∈ TimeSimplex T, (eLpNorm (fun ω ↦ ‖X u ω‖) (ENNReal.ofReal p0) P).toReal ≤ R0) →
          (∀ u ∈ TimeSimplex T, ∀ v ∈ TimeSimplex T,
            (eLpNorm (fun ω ↦ ‖X u ω - X v ω‖) (ENNReal.ofReal p0) P).toReal ≤
              R1 * simplexDist u v ^ θ) →
          ∃ Y : Ω → C(↥(TimeSimplex T), B), AEStronglyMeasurable Y P ∧
            (∀ u (hu : u ∈ TimeSimplex T), ∀ᵐ ω ∂P, Y ω ⟨u, hu⟩ = X u ω) ∧
            (∀ {p : ℝ}, 2 ≤ p → p ≤ p0 → MemLp Y (ENNReal.ofReal p) P) ∧
            (∀ {p : ℝ}, 2 ≤ p → p ≤ p0 →
              (eLpNorm (fun ω ↦ ‖Y ω‖) (ENNReal.ofReal p) P).toReal ≤ C * (R0 + R1)) :=
  ⟨timeChainingConst T p0 θ, timeChainingConst_nonneg T p0 θ, fun {_} _ _ _ {_} _ {_} _ {_ _}
    hR0 hR1 {_} hX_mem hX_bound hX_inc ↦
    twoParam_banach_chaining_of_memLp hT hp0 hθ_pos hp0_gt hR0 hR1 hX_mem hX_bound hX_inc⟩

/-! ### 4. Modification Uniqueness and Finite-Supremum `L^p` Estimates -/

/-- Almost-everywhere uniqueness of continuous modifications on `TimeSimplex T`. -/
theorem continuousModification_ae_eq_of_pointwise_ae {T : ℝ} (hT : 0 ≤ T)
    {B Ω : Type*} [NormedAddCommGroup B] [MeasurableSpace Ω] {P : Measure Ω}
    {Y₁ Y₂ : Ω → C(↥(TimeSimplex T), B)}
    (h_pt : ∀ u (hu : u ∈ TimeSimplex T), ∀ᵐ ω ∂P, Y₁ ω ⟨u, hu⟩ = Y₂ ω ⟨u, hu⟩) :
    Y₁ =ᵐ[P] Y₂ := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · have h00 : (0, 0) ∈ TimeSimplex 0 := by simp
    filter_upwards [h_pt (0, 0) h00] with ω hω; ext u
    simpa [show u = ⟨(0, 0), h00⟩ from Subtype.ext (by
      have hu := u.2; rw [mem_timeSimplex_iff] at hu; ext <;> dsimp <;> linarith)] using hω
  · have h_all : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ p : {p : ℕ × ℕ // p ∈ gridFinset m},
        Y₁ ω ⟨gridPt T m p.1, gridPt_mem_timeSimplex hT p.2⟩ =
          Y₂ ω ⟨gridPt T m p.1, gridPt_mem_timeSimplex hT p.2⟩ :=
      ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun p ↦ h_pt _ (gridPt_mem_timeSimplex hT p.2)
    filter_upwards [h_all] with ω hω; ext u
    choose pm hpm hdist using fun m : ℕ ↦ exists_gridPt_dist_le hT_pos m u.2
    let um : ℕ → ↥(TimeSimplex T) := fun m ↦ ⟨_, gridPt_mem_timeSimplex hT (hpm m)⟩
    have hum : Tendsto um atTop (𝓝 u) := Metric.tendsto_atTop.mpr fun ε hε ↦
      eventually_atTop.mp (((tendsto_dyadic_zero (2 * T)).eventually (gt_mem_nhds hε)).mono
        fun m hm ↦ (dist_comm (um m) u ▸
          (dist_le_simplexDist _ _).trans (hdist m).le).trans_lt hm)
    have h1 := (Y₁ ω).continuous.continuousAt.tendsto.comp hum
    rw [show (⇑(Y₁ ω) ∘ um) = (⇑(Y₂ ω) ∘ um) from funext fun m ↦ hω m ⟨pm m, hpm m⟩] at h1
    exact tendsto_nhds_unique h1 ((Y₂ ω).continuous.continuousAt.tendsto.comp hum)

private lemma enorm_finset_iSup_norm_le {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (f : ι → E) : ‖⨆ i ∈ s, ‖f i‖‖ₑ ≤ ⨆ i ∈ s, ‖f i‖ₑ := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image (fun i ↦ ‖f i‖) hs
    have hnn : 0 ≤ ⨆ i ∈ s, ‖f i‖ :=
      Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn]
    exact (ENNReal.ofReal_le_ofReal (Real.iSup_le (fun i ↦ Real.iSup_le
      (fun hi ↦ hmax i hi) (norm_nonneg (f i₀))) (norm_nonneg (f i₀)))).trans
        (ofReal_norm (f i₀) ▸ le_iSup₂ (f := fun i _ ↦ ‖f i‖ₑ) i₀ hi₀)

/-- Explicit `L^p` bound for a finite supremum of `ℝ≥0∞`-valued measurable functions. -/
theorem eLpNorm_finset_iSup_enorm_le {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) P) {p : ℝ} (hp : 0 < p) :
    eLpNorm (fun ω ↦ ⨆ i ∈ s, f i ω) (ENNReal.ofReal p) P ≤
      (∑ i ∈ s, eLpNorm (f i) (ENNReal.ofReal p) P ^ p) ^ (1 / p) := by
  have hm : AEMeasurable (fun ω ↦ ⨆ i ∈ s, f i ω) P := by
    simpa only [Finset.mem_coe] using AEMeasurable.biSup (↑s) s.countable_toSet fun i hi ↦ hf i hi
  refine (eLpNorm_mono_eNorm (g := fun ω ↦ (∑ i ∈ s, f i ω ^ p) ^ (1 / p))
    hm.aestronglyMeasurable fun ω ↦ ?_).trans_eq (eLpNorm_finset_lpow_le s f hf hp)
  simpa using iSup₂_le fun i hi ↦ (by rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne',
    ENNReal.rpow_one] : f i ω = (f i ω ^ p) ^ p⁻¹) ▸ ENNReal.rpow_le_rpow
      (Finset.single_le_sum (f := fun j ↦ f j ω ^ p) (fun _ _ ↦ bot_le) hi)
      (inv_nonneg.mpr hp.le)

/-- Explicit `L^p` bound for a finite supremum of norms: `≤ |s|^{1/p} * M`. -/
theorem eLpNorm_finset_sup_le {ι Ω E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace Ω] {P : Measure Ω} (s : Finset ι) {Y : ι → Ω → E}
    (hY : ∀ i ∈ s, AEStronglyMeasurable (Y i) P) {p M : ℝ} (hp : 0 < p) (hM : 0 ≤ M)
    (hbound : ∀ i ∈ s, eLpNorm (Y i) (ENNReal.ofReal p) P ≤ ENNReal.ofReal M) :
    AEStronglyMeasurable (fun ω ↦ ⨆ i ∈ s, ‖Y i ω‖) P ∧
      eLpNorm (fun ω ↦ ⨆ i ∈ s, ‖Y i ω‖) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal ((s.card : ℝ) ^ (1 / p) * M) ∧
      (eLpNorm (fun ω ↦ ⨆ i ∈ s, ‖Y i ω‖) (ENNReal.ofReal p) P).toReal ≤
        (s.card : ℝ) ^ (1 / p) * M := by
  have hsup_meas : AEStronglyMeasurable (fun ω ↦ ⨆ i ∈ s, ‖Y i ω‖) P := by
    have hm : AEMeasurable (fun ω ↦ ⨆ i ∈ s, ‖Y i ω‖) P := by
      simpa only [Finset.mem_coe] using
        AEMeasurable.biSup (↑s) s.countable_toSet fun i hi ↦ (hY i hi).norm.aemeasurable
    exact hm.aestronglyMeasurable
  have h_eLp_le : eLpNorm (fun ω ↦ ⨆ i ∈ s, ‖Y i ω‖) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal ((s.card : ℝ) ^ (1 / p) * M) := by
    refine ((eLpNorm_mono_eNorm hsup_meas fun ω ↦
      enorm_finset_iSup_norm_le s (fun i ↦ Y i ω)).trans
      (eLpNorm_finset_iSup_enorm_le s (fun i hi ↦ (hY i hi).eNorm) hp)).trans ?_
    refine (ENNReal.rpow_le_rpow (Finset.sum_le_sum (g := fun _ ↦ ENNReal.ofReal (M ^ p))
      fun i hi ↦ by
        rw [eLpNorm_eNorm (Y i) (hY i hi), ← ENNReal.ofReal_rpow_of_nonneg hM hp.le]
        exact ENNReal.rpow_le_rpow (hbound i hi) hp.le) (one_div_nonneg.mpr hp.le)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_rpow_of_nonneg (by positivity)
        (by positivity), Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hM _),
      one_div, Real.rpow_rpow_inv hM hp.ne', ← one_div]
  exact ⟨hsup_meas, h_eLp_le, (ENNReal.toReal_mono ENNReal.ofReal_ne_top h_eLp_le).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hM))⟩

/-- `MemLp` / `.toReal` version of `eLpNorm_finset_sup_le`. -/
theorem eLpNorm_finset_sup_le_of_memLp {ι Ω E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace Ω] {P : Measure Ω} (s : Finset ι) {Y : ι → Ω → E}
    {p M : ℝ} (hmem : ∀ i ∈ s, MemLp (Y i) (ENNReal.ofReal p) P) (hp : 0 < p) (hM : 0 ≤ M)
    (hbound : ∀ i ∈ s, (eLpNorm (fun ω ↦ ‖Y i ω‖) (ENNReal.ofReal p) P).toReal ≤ M) :
    AEStronglyMeasurable (fun ω ↦ ⨆ i ∈ s, ‖Y i ω‖) P ∧
      MemLp (fun ω ↦ ⨆ i ∈ s, ‖Y i ω‖) (ENNReal.ofReal p) P ∧
      (eLpNorm (fun ω ↦ ⨆ i ∈ s, ‖Y i ω‖) (ENNReal.ofReal p) P).toReal ≤
        (s.card : ℝ) ^ (1 / p) * M := by
  obtain ⟨hmeas, heLp, htoReal⟩ := eLpNorm_finset_sup_le s
    (fun i hi ↦ (hmem i hi).aestronglyMeasurable) hp hM fun i hi ↦ by
      rw [← ENNReal.ofReal_toReal (hmem i hi).eLpNorm_ne_top,
        ← eLpNorm_norm (Y i) (hmem i hi).aestronglyMeasurable]
      exact ENNReal.ofReal_le_ofReal (hbound i hi)
  exact ⟨hmeas, heLp.trans_lt ENNReal.ofReal_lt_top, htoReal⟩

end Papers.arxiv_2606_26065
