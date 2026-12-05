module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude Gravel, "Algorithms, Complexity, and
   Entropy of the Bernard-Letac Fair-Sampling Construction", arXiv:2608.20234 (v2),
   https://arxiv.org/abs/2608.20234. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20234.Defs
public import Papers.arxiv_2608_20234.KummerAndFairness
public import Papers.arxiv_2608_20234.FairnessStopping
public import PaperLib.InformationTheory.Entropy.Shannon

import PaperLib.Probability.CoveringHittingTimes.MeanHitting
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Expected Stopping Time Product Formula and Composite Obstructions

Bernard–Letac's exact product formula for expected stopping times at prime moduli on countable
alphabets, simple-approximation remark, uniform specialization and asymptotics, and composite
obstructions (`arXiv:2608.20234v2`, Claude Gravel).

## Main declarations
- `expectedHittingTime`, `productET`, `renyiOrderSum_*`, `multipliable_productET`
- `monBaseDigit`, `avoidingCount_Hm_nsmul`, `avoidingCount_Hm_nsmul_add`,
  `avoidingCount_Hm_eq_prod`
- `thm_ET`, `prop_ET_uniform`, `tendsto_productET_uniform_div_simpleApprox_*`
- `truncation_one_lt_simpleApprox`, `fairBinary_*`, `Hm_eq_biInter_primeFactors`, `prop_composite`

## Source correspondence (`manuscript_arxiv_v2.tex`)
- Sec. 2 (`\label{sec:examples}`, L568–584), Sec. 3 (`\label{thm:ET}`, L593–603;
  `\label{rem:simple-approx}`, L605–614; `\label{prop:ET-uniform}`, L618–626;
  `\label{prop:composite}`, L667–672).

## Formalization Notes
None.
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter Topology

namespace Papers.arxiv_2608_20234

/-! ### Expected hitting time and continuous product `productET` -/

section ProductDefinitions

variable {I : Type*}

/-- Expected stopping time `E[T(H_m)]` for a probability distribution `π : PMF I`. -/
noncomputable def expectedHittingTime [MeasurableSpace I] (m : ℕ) (π : PMF I) : ℝ :=
  (∫⁻ ω, ENat.toENNReal (hittingTime (Hm I m) ω) ∂(sourceMeasure π)).toReal
/-- Definitional unfolding of `expectedHittingTime`. -/
lemma expectedHittingTime_def [MeasurableSpace I] (m : ℕ) (π : PMF I) :
    expectedHittingTime m π =
      (∫⁻ ω, ENat.toENNReal (hittingTime (Hm I m) ω) ∂(sourceMeasure π)).toReal := by rfl
/-- `expectedHittingTime m π` is always nonnegative. -/
lemma expectedHittingTime_nonneg [MeasurableSpace I] (m : ℕ) (π : PMF I) :
    0 ≤ expectedHittingTime m π := expectedHittingTime_def m π ▸ ENNReal.toReal_nonneg
/-- At `m = 0`, `Hm I 0` is empty so `hittingTime = ⊤` and the totalized `.toReal` vanishes. -/
@[simp, grind =] lemma expectedHittingTime_zero [MeasurableSpace I] (π : PMF I) :
    expectedHittingTime 0 π = 0 := by
  rw [expectedHittingTime_def]; simp [show ∀ ω : ℕ → I, ENat.toENNReal (hittingTime (Hm I 0) ω) =
    ⊤ from fun ω ↦ by rw [(hittingTime_eq_top_iff _ _).mpr fun n _ hm ↦
      (multinomialCoeff_pos (walkState n ω)).ne' (by simpa [mem_Hm] using hm)]; rfl]
/-- At `m = 1`, `Hm I 1 = Set.univ` so `hittingTime = 1` and `expectedHittingTime 1 π = 1`. -/
@[simp, grind =] lemma expectedHittingTime_one [MeasurableSpace I] (π : PMF I) :
    expectedHittingTime 1 π = 1 := by
  have h1 (ω : ℕ → I) : ENat.toENNReal (hittingTime (Hm I 1) ω) = 1 := by
    have hhit : hittingTime (Hm I 1) ω = 1 := le_antisymm (by
      rw [show (1 : WithTop ℕ) = ((1 : ℕ) : WithTop ℕ) from rfl, hittingTime_le_coe_iff]
      exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, by simp [mem_Hm]⟩) (one_le_hittingTime _ ω)
    rw [hhit]; exact ENat.toENNReal_one
  rw [expectedHittingTime_def]; simp [h1]

private lemma toENNReal_hittingTime_eq_untopA {E : Set (I →₀ ℕ)} {ω : ℕ → I}
    (h : hittingTime E ω ≠ ⊤) :
    ENat.toENNReal (hittingTime E ω) = ((hittingTime E ω).untopA : ℝ≥0∞) := by
  set k := (hittingTime E ω).untop h
  have hk : hittingTime E ω = (k : WithTop ℕ) := (WithTop.coe_untop _ h).symm
  have hu : (hittingTime E ω).untopA = k := by rw [hk]; rfl
  rw [hu, hk]; exact ENat.toENNReal_coe k

/-- For `1 ≤ m` and non-degenerate `π`, the real-valued `hittingTime (Hm I m)` is integrable. -/
lemma integrable_hittingTime_untopA [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I]
    {m : ℕ} (hm : 1 ≤ m) {π : PMF I} (hπ : IsNonDegenerate π) :
    Integrable (fun ω ↦ ((hittingTime (Hm I m) ω).untopA : ℝ)) (sourceMeasure π) := by
  refine ⟨(measurable_from_nat.comp (isStoppingTime_hittingTime (I := I)
    (Hm I m)).measurable'.untopA).aestronglyMeasurable, ?_⟩
  have hae : (fun ω ↦ ‖((hittingTime (Hm I m) ω).untopA : ℝ)‖ₑ) =ᵐ[sourceMeasure π]
      fun ω ↦ ENat.toENNReal (hittingTime (Hm I m) ω) := by
    filter_upwards [hittingTime_Hm_ae_ne_top hm hπ] with ω hω
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      toENNReal_hittingTime_eq_untopA hω]
  rw [hasFiniteIntegral_def, lintegral_congr_ae hae]
  exact lt_top_iff_ne_top.mpr (hittingTime_Hm_lintegral_ne_top hm hπ)

/-- For `1 ≤ m` and non-degenerate `π`, `expectedHittingTime m π` equals the Bochner integral
of `(hittingTime (Hm I m) ·).untopA`. -/
lemma expectedHittingTime_eq_integral [Countable I] [MeasurableSpace I]
    [DiscreteMeasurableSpace I] {m : ℕ} (hm : 1 ≤ m) {π : PMF I} (hπ : IsNonDegenerate π) :
    expectedHittingTime m π =
      ∫ ω, ((hittingTime (Hm I m) ω).untopA : ℝ) ∂(sourceMeasure π) := by
  have hae : (fun ω ↦ ENat.toENNReal (hittingTime (Hm I m) ω)) =ᵐ[sourceMeasure π]
      fun ω ↦ ENNReal.ofReal ((hittingTime (Hm I m) ω).untopA : ℝ) := by
    filter_upwards [hittingTime_Hm_ae_ne_top hm hπ] with ω hω
    rw [toENNReal_hittingTime_eq_untopA hω, ENNReal.ofReal_natCast]
  rw [expectedHittingTime_def, lintegral_congr_ae hae, ← integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
    (integrable_hittingTime_untopA hm hπ).aestronglyMeasurable]

/-- Tail-sum representation `expectedHittingTime m π = (∑' t : ℕ, P(T > t)).toReal`. -/
lemma expectedHittingTime_eq_tsum_measure_gt [Countable I] [MeasurableSpace I]
    [DiscreteMeasurableSpace I] (m : ℕ) (π : PMF I) :
    expectedHittingTime m π =
      (∑' t : ℕ, sourceMeasure π {ω | (t : WithTop ℕ) < hittingTime (Hm I m) ω}).toReal := by
  rw [expectedHittingTime_def, MeasureTheory.lintegral_toENNReal_eq_tsum_measure_gt _
    (isStoppingTime_hittingTime (I := I) (Hm I m)).measurable']

/-- Continuous-parameter Bernard–Letac product formula
`p * ∏_{n ≥ 1} (1 - U_n(π)^p) / (1 - U_n(π))`. -/
noncomputable def productET (π : PMF I) (p : ℝ) : ℝ :=
  p * ∏' n : ℕ, (1 - (renyiOrderSum π p (n + 1)) ^ p) / (1 - renyiOrderSum π p (n + 1))
/-- Definitional unfolding of `productET`. -/
lemma productET_def (π : PMF I) (p : ℝ) : productET π p = p * ∏' n : ℕ,
    (1 - (renyiOrderSum π p (n + 1)) ^ p) / (1 - renyiOrderSum π p (n + 1)) := by rfl
/-- At `p = 0`, `productET π 0 = 0`. -/
@[simp, grind =] lemma productET_zero (π : PMF I) : productET π 0 = 0 := by simp [productET_def]

/-- Total real probability mass `∑' i : I, (π i).toReal = 1`. -/
lemma tsum_toReal_eq_one (π : PMF I) : ∑' i : I, (π i).toReal = 1 := by
  have h := ENNReal.tsum_toReal_eq (f := fun i : I ↦ π i) (fun i ↦ π.apply_ne_top i)
  rw [π.tsum_coe, ENNReal.toReal_one] at h; exact h.symm

/-- For every `q ≥ 1` and `π : PMF I`, the power sum `∑' i, (π i).toReal ^ q` is summable. -/
lemma summable_rpow_toReal (π : PMF I) {q : ℝ} (hq : 1 ≤ q) :
    Summable (fun i : I ↦ (π i).toReal ^ q) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg q)
    (fun i ↦ ?_) (ENNReal.summable_toReal π.tsum_coe_ne_top)
  by_cases hi : (π i).toReal = 0
  · simp [hi, Real.zero_rpow (zero_lt_one.trans_le hq).ne']
  · simpa using Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne ENNReal.toReal_nonneg
      (Ne.symm hi)) (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (π.coe_le_one i)) hq

/-- At `n = 0`, `renyiOrderSum π p 0 = 1`. -/
@[simp, grind =] lemma renyiOrderSum_zero (π : PMF I) (p : ℝ) : renyiOrderSum π p 0 = 1 := by
  rw [renyiOrderSum_def, powerSum_def, pow_zero]; simpa using tsum_toReal_eq_one π

/-- For `1 ≤ p` and any `n : ℕ`, `0 < renyiOrderSum π p n`. -/
lemma renyiOrderSum_pos (π : PMF I) {p : ℝ} (hp : 1 ≤ p) (n : ℕ) : 0 < renyiOrderSum π p n := by
  rw [renyiOrderSum_def, powerSum_def]; obtain ⟨a, ha⟩ := π.support_nonempty
  exact (Real.rpow_pos_of_pos (ENNReal.toReal_pos ((π.mem_support_iff a).mp ha)
    (π.apply_ne_top a)) _).trans_le ((summable_rpow_toReal π (one_le_pow₀ hp)).le_tsum a
    fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)

/-- Any `π : PMF I` (even over an uncountable index set) attains its supremum
`⨆ i, (π i).toReal` at some element `i₀ : I`. -/
lemma exists_toReal_eq_iSup (π : PMF I) :
    ∃ i₀ : I, (∀ i : I, (π i).toReal ≤ (π i₀).toReal) ∧
      (⨆ i : I, (π i).toReal) = (π i₀).toReal := by
  classical
  obtain ⟨a, ha⟩ := π.support_nonempty; let _ : Nonempty I := ⟨a⟩; set c := (π a).toReal
  have hc : 0 < c := ENNReal.toReal_pos ((π.mem_support_iff a).mp ha) (π.apply_ne_top a)
  have hfin : {i : I | c ≤ (π i).toReal}.Finite := by
    by_contra hnot
    obtain ⟨s, hs_sub, hs_card⟩ := Set.Infinite.exists_subset_card_eq hnot (Nat.floor (1 / c) + 1)
    have h1 : (s.card : ℝ) * c ≤ 1 := by
      calc (s.card : ℝ) * c = ∑ _ ∈ s, c := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ s, (π i).toReal := Finset.sum_le_sum fun _ hi ↦ hs_sub hi
        _ ≤ 1 := ((ENNReal.summable_toReal π.tsum_coe_ne_top).sum_le_tsum s fun _ _ ↦
          ENNReal.toReal_nonneg).trans_eq (tsum_toReal_eq_one π)
    have hlt : 1 / c < (s.card : ℝ) := by
      rw [hs_card, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one (1 / c)
    nlinarith [show (1 / c) * c = 1 by field_simp]
  have ha_mem : a ∈ hfin.toFinset := hfin.mem_toFinset.mpr (le_refl c)
  obtain ⟨i₀, _, hi₀⟩ := hfin.toFinset.exists_max_image (fun i ↦ (π i).toReal) ⟨a, ha_mem⟩
  have hmax (i : I) : (π i).toReal ≤ (π i₀).toReal := if hi : i ∈ hfin.toFinset then hi₀ i hi
    else (not_le.mp fun h ↦ hi (hfin.mem_toFinset.mpr h)).le.trans (hi₀ a ha_mem)
  exact ⟨i₀, hmax, le_antisymm (ciSup_le hmax)
    (le_ciSup ⟨(π i₀).toReal, by rintro _ ⟨i, rfl⟩; exact hmax i⟩ i₀)⟩

/-- For every `π : PMF I`, `0 < ⨆ i : I, (π i).toReal`. -/
lemma iSup_toReal_pos (π : PMF I) : 0 < ⨆ i : I, (π i).toReal := by
  obtain ⟨a, ha⟩ := π.support_nonempty; obtain ⟨_, hmax, heq⟩ := exists_toReal_eq_iSup π
  exact heq ▸ (ENNReal.toReal_pos ((π.mem_support_iff a).mp ha)
    (π.apply_ne_top a)).trans_le (hmax a)

/-- If `π` is non-degenerate, then `⨆ i : I, (π i).toReal < 1`. -/
lemma iSup_toReal_lt_one {π : PMF I} (hπ : IsNonDegenerate π) : (⨆ i : I, (π i).toReal) < 1 := by
  obtain ⟨i₀, _, heq⟩ := exists_toReal_eq_iSup π; rw [heq]
  simpa using (ENNReal.toReal_lt_toReal (π.apply_ne_top i₀) ENNReal.one_ne_top).mpr
    ((isNonDegenerate_def π).mp hπ i₀)

/-- Bound `U_1(π) ≤ (⨆ i, (π i).toReal) ^ (p - 1)` for `1 ≤ p` (even on countable `I`). -/
lemma renyiOrderSum_le_max (π : PMF I) {p : ℝ} (hp : 1 ≤ p) :
    renyiOrderSum π p 1 ≤ (⨆ i : I, (π i).toReal) ^ (p - 1) := by
  obtain ⟨i₀, hmax, heq⟩ := exists_toReal_eq_iSup π; rw [heq, renyiOrderSum_def, powerSum_def,
    pow_one]
  refine ((summable_rpow_toReal π hp).tsum_le_tsum (fun i ↦ ?_)
    ((ENNReal.summable_toReal π.tsum_coe_ne_top).mul_right _)).trans_eq
    (by rw [tsum_mul_right, tsum_toReal_eq_one π, one_mul])
  by_cases hi : (π i).toReal = 0
  · simp [hi, Real.zero_rpow (zero_lt_one.trans_le hp).ne']
  · have hpos : 0 < (π i).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hi)
    nth_rw 1 [show p = 1 + (p - 1) by ring]; rw [Real.rpow_add hpos, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hpos.le (hmax i) (sub_nonneg.mpr hp)) hpos.le

/-- For non-degenerate `π`, `1 < p`, and `1 ≤ n`, `renyiOrderSum π p n < 1`. -/
lemma renyiOrderSum_lt_one {π : PMF I} (hπ : IsNonDegenerate π) {p : ℝ} (hp : 1 < p)
    {n : ℕ} (hn : 1 ≤ n) : renyiOrderSum π p n < 1 := by
  have hpn : 1 < p ^ n := one_lt_pow₀ hp (Nat.pos_iff_ne_zero.mp hn)
  rw [show renyiOrderSum π p n = renyiOrderSum π (p ^ n) 1 by
    simp [renyiOrderSum_def, powerSum_def]]
  exact (renyiOrderSum_le_max π hpn.le).trans_lt
    (Real.rpow_lt_one (iSup_toReal_pos π).le (iSup_toReal_lt_one hπ) (sub_pos.mpr hpn))

/-- Submultiplicative recursion `U_{n+1}(π) ≤ U_n(π)^p` for `1 ≤ p`. -/
lemma renyiOrderSum_succ_le_pow (π : PMF I) {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    renyiOrderSum π p (n + 1) ≤ (renyiOrderSum π p n) ^ p := by
  have hs := summable_rpow_toReal π (one_le_pow₀ hp (n := n))
  have hs1 := summable_rpow_toReal π (one_le_pow₀ hp (n := n + 1))
  set S := renyiOrderSum π p n
  have hS_eq : ∑' i : I, (π i).toReal ^ (p ^ n) = S := by rw [← powerSum_def, ← renyiOrderSum_def]
  rw [renyiOrderSum_def, powerSum_def]
  refine (hs1.tsum_le_tsum (fun i ↦ ?_) (hs.mul_right (S ^ (p - 1)))).trans_eq ?_
  · set a := (π i).toReal ^ (p ^ n); have ha : 0 ≤ a := Real.rpow_nonneg ENNReal.toReal_nonneg _
    rw [show (π i).toReal ^ (p ^ (n + 1)) = a ^ p by
      dsimp only [a]; rw [← Real.rpow_mul ENNReal.toReal_nonneg, pow_succ]]
    by_cases ha0 : a = 0
    · simp [ha0, Real.zero_rpow (zero_lt_one.trans_le hp).ne']
    · have hpos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nth_rw 1 [show p = 1 + (p - 1) by ring]; rw [Real.rpow_add hpos, Real.rpow_one]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha (hS_eq ▸ hs.le_tsum i fun _ _ ↦
        Real.rpow_nonneg ENNReal.toReal_nonneg _) (sub_nonneg.mpr hp)) ha
  · have hS1 : S * S ^ (p - 1) = S ^ (1 : ℝ) * S ^ (p - 1) := by rw [Real.rpow_one]
    rw [tsum_mul_right, hS_eq, hS1, ← Real.rpow_add (renyiOrderSum_pos π hp n)]; congr 1; ring

/-- Doubly exponential decay `U_{n+1}(π) ≤ U_1(π)^{p^n}` for `1 ≤ p`. -/
lemma renyiOrderSum_le_pow_pow (π : PMF I) {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    renyiOrderSum π p (n + 1) ≤ (renyiOrderSum π p 1) ^ (p ^ n) := by
  induction n with | zero => simp | succ n ih =>
    refine (renyiOrderSum_succ_le_pow π hp (n + 1)).trans ((Real.rpow_le_rpow
      (renyiOrderSum_pos π hp (n + 1)).le ih (zero_le_one.trans hp)).trans_eq ?_)
    rw [← Real.rpow_mul (renyiOrderSum_pos π hp 1).le, pow_succ]

private lemma renyiOrderSum_succ_le_geom {π : PMF I} (hπ : IsNonDegenerate π) {p : ℝ}
    (hp : 1 < p) (n : ℕ) :
    renyiOrderSum π p (n + 1) ≤ renyiOrderSum π p 1 * ((renyiOrderSum π p 1) ^ (p - 1)) ^ n := by
  set U1 := renyiOrderSum π p 1; have hU1 := renyiOrderSum_pos π hp.le 1
  have hbern : 1 + (n : ℝ) * (p - 1) ≤ p ^ n := by
    simpa [add_sub_cancel] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ p - 1) n
  refine (renyiOrderSum_le_pow_pow π hp.le n).trans ((Real.rpow_le_rpow_of_exponent_ge hU1
    (renyiOrderSum_lt_one hπ hp le_rfl).le hbern).trans_eq ?_)
  rw [Real.rpow_add hU1, Real.rpow_one, mul_comm (n : ℝ) (p - 1), Real.rpow_mul hU1.le,
    Real.rpow_natCast]
private lemma renyiOrderSum_pow_le {π : PMF I} (hπ : IsNonDegenerate π) {p : ℝ} (hp : 1 < p)
    (n : ℕ) : (renyiOrderSum π p (n + 1)) ^ p ≤ renyiOrderSum π p (n + 1) := by
  simpa using Real.rpow_le_rpow_of_exponent_ge (renyiOrderSum_pos π hp.le (n + 1))
    (renyiOrderSum_lt_one hπ hp (Nat.le_add_left 1 n)).le hp.le
private lemma renyiOrderSum_pow_le_one {π : PMF I} (hπ : IsNonDegenerate π) {p : ℝ} (hp : 1 < p)
    (n : ℕ) : (renyiOrderSum π p (n + 1)) ^ p ≤ 1 :=
  Real.rpow_le_one (renyiOrderSum_pos π hp.le (n + 1)).le
    (renyiOrderSum_lt_one hπ hp (Nat.le_add_left 1 n)).le (by positivity)

/-- Summability of `n ↦ U_{n+1}(π)` for non-degenerate `π` and `1 < p`. -/
lemma summable_renyiOrderSum_succ {π : PMF I} (hπ : IsNonDegenerate π) {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℕ ↦ renyiOrderSum π p (n + 1)) :=
  Summable.of_nonneg_of_le (fun n ↦ (renyiOrderSum_pos π hp.le (n + 1)).le)
    (renyiOrderSum_succ_le_geom hπ hp) ((summable_geometric_of_lt_one (Real.rpow_nonneg
      (renyiOrderSum_pos π hp.le 1).le _) (Real.rpow_lt_one (renyiOrderSum_pos π hp.le 1).le
      (renyiOrderSum_lt_one hπ hp le_rfl) (sub_pos.mpr hp))).mul_left (renyiOrderSum π p 1))

/-- Multipliability of the infinite product defining `productET π p` for `1 < p` and
non-degenerate `π`. -/
lemma multipliable_productET {π : PMF I} (hπ : IsNonDegenerate π) {p : ℝ} (hp : 1 < p) :
    Multipliable (fun n : ℕ ↦
      (1 - (renyiOrderSum π p (n + 1)) ^ p) / (1 - renyiOrderSum π p (n + 1))) := by
  let f : ℕ → ℝ := fun n ↦
    (1 - (renyiOrderSum π p (n + 1)) ^ p) / (1 - renyiOrderSum π p (n + 1)) - 1
  have hU1 := renyiOrderSum_lt_one hπ hp le_rfl
  have hsum_f : Summable f := by
    refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
      ((summable_renyiOrderSum_succ hπ hp).div_const (1 - renyiOrderSum π p 1))
    · have hu := renyiOrderSum_lt_one hπ hp (Nat.le_add_left 1 n)
      have hle := renyiOrderSum_pow_le hπ hp n
      dsimp only [f]; rw [sub_nonneg, le_div_iff₀ (sub_pos.mpr hu), one_mul]; linarith
    · have hu := renyiOrderSum_pos π hp.le (n + 1); have := Real.rpow_pos_of_pos hu p
      have : 1 - renyiOrderSum π p (n + 1) ≠ 0 :=
        (sub_pos.mpr (renyiOrderSum_lt_one hπ hp (Nat.le_add_left 1 n))).ne'
      have hu1 : renyiOrderSum π p (n + 1) ≤ renyiOrderSum π p 1 := by
        simpa using (renyiOrderSum_le_pow_pow π hp.le n).trans (Real.rpow_le_rpow_of_exponent_ge
          (renyiOrderSum_pos π hp.le 1) hU1.le (one_le_pow₀ hp.le))
      rw [show f n = (renyiOrderSum π p (n + 1) - (renyiOrderSum π p (n + 1)) ^ p) /
        (1 - renyiOrderSum π p (n + 1)) by dsimp only [f]; field_simp; ring]
      exact div_le_div₀ hu.le (by linarith) (sub_pos.mpr hU1) (by linarith)
  simpa [f] using Real.multipliable_one_add_of_summable hsum_f

/-- Convergence of the finite partial products `p * ∏ n ∈ range N, ...` to `productET π p`. -/
lemma tendsto_productET_range {π : PMF I} (hπ : IsNonDegenerate π) {p : ℝ} (hp : 1 < p) :
    Tendsto (fun N : ℕ ↦ p * ∏ n ∈ Finset.range N,
        (1 - (renyiOrderSum π p (n + 1)) ^ p) / (1 - renyiOrderSum π p (n + 1)))
      atTop (𝓝 (productET π p)) :=
  productET_def π p ▸ tendsto_const_nhds.mul (multipliable_productET hπ hp).tendsto_prod_tprod_nat

end ProductDefinitions

/-! ### Base-`p` digit decomposition and exact avoiding-path factorization -/

section AvoidingFactorization

variable {I : Type*}

/-- Componentwise `α`-th base-`p` digit vector `h_α(x) = (h_α(x_i))_{i ∈ I}` in `I →₀ ℕ`. -/
noncomputable def monBaseDigit (p α : ℕ) (x : I →₀ ℕ) : I →₀ ℕ :=
  x.mapRange (baseDigit p α) (baseDigit_zero p α)
/-- Definitional unfolding of `monBaseDigit`. -/
lemma monBaseDigit_def (p α : ℕ) (x : I →₀ ℕ) :
    monBaseDigit p α x = x.mapRange (baseDigit p α) (baseDigit_zero p α) := by rfl
/-- Evaluation of `monBaseDigit p α x` at index `i`. -/
@[simp, grind =] lemma monBaseDigit_apply (p α : ℕ) (x : I →₀ ℕ) (i : I) :
    monBaseDigit p α x i = baseDigit p α (x i) := Finsupp.mapRange_apply
/-- `monBaseDigit p α 0 = 0`. -/
@[simp, grind =] lemma monBaseDigit_zero (p α : ℕ) : monBaseDigit p α (0 : I →₀ ℕ) = 0 := by
  ext i; simp
/-- Weight of `monBaseDigit p α x` equals `∑ i ∈ x.support, baseDigit p α (x i)`. -/
lemma monWeight_monBaseDigit (p α : ℕ) (x : I →₀ ℕ) :
    monWeight (monBaseDigit p α x) = ∑ i ∈ x.support, baseDigit p α (x i) := by
  classical
  rw [monWeight_def, Finsupp.sum, Finset.sum_subset (fun i hi ↦ Finsupp.mem_support_iff.mpr
    fun h0 ↦ Finsupp.mem_support_iff.mp hi (by rw [monBaseDigit_apply, h0, baseDigit_zero]))
    fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi]
  exact Finset.sum_congr rfl fun i _ ↦ monBaseDigit_apply p α x i

private lemma apply_le_monWeight (x : I →₀ ℕ) (i : I) : x i ≤ monWeight x := by
  classical
  rw [monWeight_def, Finsupp.sum]
  exact if hi : i ∈ x.support then Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
    else by rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
private lemma baseDigit_succ (p α n : ℕ) : baseDigit p (α + 1) n = baseDigit p α (n / p) := by
  rw [baseDigit_def, baseDigit_def, pow_succ', Nat.div_div_eq_div_mul]
private lemma baseDigit_mul_add_zero {p : ℕ} (q r : ℕ) (hr : r < p) :
    baseDigit p 0 (p * q + r) = r := by
  rw [baseDigit_def, pow_zero, Nat.div_one, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
private lemma baseDigit_mul_add_succ {p : ℕ} (hp : 0 < p) (α q r : ℕ) (hr : r < p) :
    baseDigit p (α + 1) (p * q + r) = baseDigit p α q := by
  rw [baseDigit_succ, Nat.mul_add_div hp, Nat.div_eq_of_lt hr, add_zero]
private lemma wordCounts_take_ne {w : List I} {x : I →₀ ℕ} (hw : wordCounts w = x) {k : ℕ}
    (hk : k < w.length) : wordCounts (w.take k) ≠ x := fun heq ↦ by
  have h := congrArg monWeight heq
  rw [monWeight_wordCounts, List.length_take_of_le hk.le, ← hw, monWeight_wordCounts] at h; omega
private lemma sum_baseDigit_zero_p_nsmul_add {p : ℕ} (q r : I →₀ ℕ) (hr : ∀ i, r i < p) :
    ∑ i ∈ (p • q + r).support, baseDigit p 0 ((p • q + r) i) = monWeight r := by
  classical
  simp_rw [show ∀ i, baseDigit p 0 ((p • q + r) i) = r i from fun i ↦ by
    simpa using baseDigit_mul_add_zero (q i) (r i) (hr i)]
  rw [← Finset.sum_subset (fun i hi ↦ by rw [Finsupp.mem_support_iff] at hi ⊢; simp; omega)
    fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi, monWeight_def, Finsupp.sum]
private lemma sum_baseDigit_succ_p_nsmul_add {p : ℕ} (hp : 0 < p) (α : ℕ) (q r : I →₀ ℕ)
    (hr : ∀ i, r i < p) : ∑ i ∈ (p • q + r).support, baseDigit p (α + 1) ((p • q + r) i) =
      ∑ i ∈ q.support, baseDigit p α (q i) := by
  classical
  simp_rw [show ∀ i, baseDigit p (α + 1) ((p • q + r) i) = baseDigit p α (q i) from fun i ↦ by
    simpa using baseDigit_mul_add_succ hp α (q i) (r i) (hr i)]
  exact (Finset.sum_subset (fun i hi ↦ by
      rw [Finsupp.mem_support_iff] at hi ⊢; simp; have := Nat.mul_pos hp (Nat.pos_of_ne_zero hi)
      omega) fun i _ hi ↦ by rw [Finsupp.notMem_support_iff.mp hi, baseDigit_zero]).symm
private lemma p_nsmul_add_notMem_Hm {p : ℕ} [Fact p.Prime] {q r : I →₀ ℕ}
    (hq : q ∉ Hm I p) (hr : monWeight r < p) : p • q + r ∉ Hm I p := by
  have hp : p.Prime := Fact.out; rw [mem_Hm, not_prime_dvd_multinomialCoeff_iff] at hq ⊢
  have hri i : r i < p := (apply_le_monWeight r i).trans_lt hr
  rintro (_ | α)
  · rw [sum_baseDigit_zero_p_nsmul_add q r hri]; exact hr
  · rw [sum_baseDigit_succ_p_nsmul_add hp.pos α q r hri]; exact hq α
private lemma p_nsmul_mem_Hm_iff {p : ℕ} [Fact p.Prime] (q : I →₀ ℕ) :
    p • q ∈ Hm I p ↔ q ∈ Hm I p := by
  have hp : p.Prime := Fact.out; rw [← not_iff_not]
  refine ⟨fun h ↦ ?_, fun h ↦ by
    simpa using p_nsmul_add_notMem_Hm (r := 0) h (by simpa using hp.pos)⟩
  rw [mem_Hm, not_prime_dvd_multinomialCoeff_iff] at h ⊢; intro α
  have hs := sum_baseDigit_succ_p_nsmul_add hp.pos α q 0 (fun _ ↦ hp.pos)
  simp only [add_zero] at hs; exact hs ▸ h (α + 1)
private def stutter (p : ℕ) (u : List I) : List I := u.flatMap (List.replicate p)
private lemma stutter_cons (p : ℕ) (a : I) (u : List I) :
    stutter p (a :: u) = List.replicate p a ++ stutter p u := rfl
private lemma stutter_append (p : ℕ) (u v : List I) :
    stutter p (u ++ v) = stutter p u ++ stutter p v := List.flatMap_append
private lemma length_stutter (p : ℕ) (u : List I) : (stutter p u).length = p * u.length := by
  induction u with | nil => simp [stutter] | cons _ _ ih =>
    rw [stutter_cons, List.length_append, List.length_replicate, ih, List.length_cons]; ring
private lemma wordCounts_replicate' (n : ℕ) (a : I) :
    wordCounts (List.replicate n a) = n • unitVec a := by
  induction n with | zero => simp | succ _ ih =>
    rw [List.replicate_succ, wordCounts_cons, ih, succ_nsmul, add_comm]
private lemma wordCounts_stutter (p : ℕ) (u : List I) :
    wordCounts (stutter p u) = p • wordCounts u := by
  induction u with | nil => simp [stutter] | cons _ _ ih =>
    rw [stutter_cons, wordCounts_append, wordCounts_replicate', ih, wordCounts_cons, smul_add]
private lemma stutter_injective {p : ℕ} (hp : 0 < p) :
    Function.Injective (stutter p : List I → List I) := by
  intro u₁; induction u₁ with
  | nil => intro u₂ h; have hl := congrArg List.length h
           rw [show stutter p [] = [] from rfl, List.length_nil, length_stutter, eq_comm,
             Nat.mul_eq_zero] at hl
           exact (List.length_eq_zero_iff.mp (hl.resolve_left hp.ne')).symm
  | cons a t₁ ih =>
    rintro (_ | ⟨b, t₂⟩) h
    · have hl := congrArg List.length h
      rw [length_stutter, length_stutter, List.length_cons, List.length_nil, mul_zero] at hl
      exact absurd hl (Nat.mul_pos hp (Nat.succ_pos _)).ne'
    · have h0 : a = b := by
        obtain ⟨_, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
        simpa [stutter_cons, List.replicate_succ] using congrArg List.head? h
      subst h0; have hd := congrArg (List.drop p) h
      simp only [stutter_cons, List.drop_left' List.length_replicate] at hd; rw [ih hd]
private lemma take_stutter_mul (p : ℕ) (u : List I) (k : ℕ) :
    (stutter p u).take (k * p) = stutter p (u.take k) := by
  induction k generalizing u with | zero => simp [stutter] | succ k ih =>
    cases u with | nil => simp [stutter] | cons a t =>
      simp only [List.take_succ_cons, stutter_cons]
      have hl : (List.replicate p a).length = p := List.length_replicate
      rw [Nat.succ_mul, Nat.add_comm (k * p) p, List.take_append, List.take_of_length_le
        (by rw [hl]; exact Nat.le_add_right _ _), hl, Nat.add_sub_cancel_left]
      exact congrArg (List.replicate p a ++ ·) (ih t)
private lemma take_stutter_of_lt {p : ℕ} (hp : 0 < p) (u : List I) {t : ℕ}
    (ht : t < p * u.length) : (stutter p u).take t = stutter p (u.take (t / p)) ++
      List.replicate (t % p) (u[t / p]'(Nat.div_lt_of_lt_mul ht)) := by
  set k := t / p; set s := t % p
  have hk : k < u.length := Nat.div_lt_of_lt_mul ht; have hs : s < p := Nat.mod_lt t hp
  have hl : (stutter p (u.take k)).length = k * p := by
    rw [length_stutter, List.length_take_of_le hk.le, mul_comm]
  conv_lhs => rw [show u = u.take k ++ u[k] :: u.drop (k + 1) by
    conv_lhs => rw [← List.take_append_drop k u, List.drop_eq_getElem_cons hk], stutter_append,
    stutter_cons, show t = k * p + s by rw [mul_comm]; exact (Nat.div_add_mod t p).symm]
  rw [List.take_append, List.take_of_length_le (by rw [hl]; exact Nat.le_add_right _ _), hl,
    Nat.add_sub_cancel_left, List.take_append_of_le_length (by simp [hs.le]),
    List.take_replicate, min_eq_left hs.le]
private lemma eq_replicate_of_wordCounts_ge {b : List I} {a : I} (h : b.length ≤ wordCounts b a) :
    b = List.replicate b.length a := by
  have heq : wordCounts b a = b.length :=
    le_antisymm (by rw [← monWeight_wordCounts b]; exact apply_le_monWeight _ _) h
  clear h
  classical
  induction b with | nil => rfl | cons x t ih =>
    rw [wordCounts_cons, Finsupp.add_apply, unitVec_apply, List.length_cons] at heq
    have ht : wordCounts t a ≤ t.length := by
      rw [← monWeight_wordCounts t]; exact apply_le_monWeight _ _
    rcases eq_or_ne x a with rfl | hxa
    · simp only [↓reduceIte] at heq; rw [List.length_cons, List.replicate_succ]
      exact congrArg (x :: ·) (ih (le_antisymm ht (by omega)))
    · simp only [hxa, ↓reduceIte, zero_add] at heq; omega
private lemma exists_stutter_take_of_avoiding {p : ℕ} [Fact p.Prime] {w : List I} {k : ℕ}
    (hk : k * p ≤ w.length) (havoid : ∀ j < k, wordCounts (w.take ((j + 1) * p)) ∉ Hm I p) :
    ∃ u : List I, u.length = k ∧ stutter p u = w.take (k * p) := by
  have hp : p.Prime := Fact.out; induction k with
  | zero => exact ⟨[], rfl, by simp [stutter]⟩
  | succ k ih =>
    obtain ⟨u, hu_len, hu_eq⟩ := ih (le_trans (Nat.mul_le_mul_right p (Nat.le_succ k)) hk)
      fun j hj ↦ havoid j (Nat.lt_succ_of_lt hj)
    set b : List I := (w.drop (k * p)).take p
    have hb_len : b.length = p := by
      rw [List.length_take_of_le]; rw [List.length_drop]; rw [Nat.succ_mul] at hk; omega
    have htake : w.take ((k + 1) * p) = w.take (k * p) ++ b := by
      have hl : (w.take (k * p)).length = k * p :=
        List.length_take_of_le (le_trans (Nat.mul_le_mul_right p (Nat.le_succ k)) hk)
      conv_lhs => rw [← List.take_append_drop (k * p) w, Nat.succ_mul]
      rw [List.take_append, List.take_of_length_le (by rw [hl]; exact Nat.le_add_right _ _), hl,
        Nat.add_sub_cancel_left]
    have hrep : ∃ a : I, b = List.replicate p a := by
      by_contra hnot
      have hlt i : wordCounts b i < p :=
        lt_of_not_ge fun hge ↦ hnot ⟨i, hb_len ▸ eq_replicate_of_wordCounts_ge (hb_len ▸ hge)⟩
      refine havoid k (Nat.lt_succ_self k) ?_
      rw [htake, wordCounts_append, ← hu_eq, wordCounts_stutter, mem_Hm]
      by_contra hndvd; rw [not_prime_dvd_multinomialCoeff_iff] at hndvd; have h0 := hndvd 0
      rw [sum_baseDigit_zero_p_nsmul_add _ _ hlt, monWeight_wordCounts, hb_len] at h0
      exact h0.false
    obtain ⟨a, ha_eq⟩ := hrep
    exact ⟨u ++ [a], by simp [hu_len], by rw [stutter_append, stutter_cons,
      show stutter p [] = [] from rfl, List.append_nil, hu_eq, htake, ha_eq]⟩

/-- `avoidingCount E 0 = 1` for every stopping set `E`. -/
lemma avoidingCount_zero (E : Set (I →₀ ℕ)) : avoidingCount E (0 : I →₀ ℕ) = 1 := by
  rw [avoidingCount_def]
  let _ : Unique {w : List I // IsAvoidingPath E 0 w} :=
    { default := ⟨[], by simp [isAvoidingPath_def]⟩
      uniq := fun ⟨w, hw⟩ ↦ Subtype.ext (List.eq_nil_of_length_eq_zero (by
        rw [← monWeight_wordCounts w, ((isAvoidingPath_def E 0 w).mp hw).1, monWeight_zero])) }
  exact Nat.card_unique

/-- Scale reduction for prime `p`: `avoidingCount (Hm I p) (p • q) = avoidingCount (Hm I p) q`. -/
theorem avoidingCount_Hm_nsmul {p : ℕ} [Fact p.Prime] (q : I →₀ ℕ) :
    avoidingCount (Hm I p) (p • q) = avoidingCount (Hm I p) q := by
  have hp : p.Prime := Fact.out
  have hst_av {u : List I} (hu : IsAvoidingPath (Hm I p) q u) :
      IsAvoidingPath (Hm I p) (p • q) (stutter p u) := by
    rw [isAvoidingPath_def] at hu ⊢
    refine ⟨by rw [wordCounts_stutter, hu.1], fun t ht ⟨htE, _⟩ ↦ ?_⟩
    rw [length_stutter] at ht
    rw [take_stutter_of_lt hp.pos u ht, wordCounts_append, wordCounts_stutter,
      wordCounts_replicate'] at htE
    exact p_nsmul_add_notMem_Hm (fun hkE ↦ hu.2 (t / p) (Nat.div_lt_of_lt_mul ht)
      ⟨hkE, wordCounts_take_ne hu.1 (Nat.div_lt_of_lt_mul ht)⟩)
      (by rw [monWeight_nsmul, monWeight_unitVec, mul_one]; exact Nat.mod_lt t hp.pos) htE
  have hst_surj {w : List I} (hw : IsAvoidingPath (Hm I p) (p • q) w) :
      ∃ u : List I, IsAvoidingPath (Hm I p) q u ∧ stutter p u = w := by
    have hwc_w := ((isAvoidingPath_def _ _ w).mp hw).1
    have hw_len : w.length = p * monWeight q := by
      rw [← monWeight_wordCounts w, hwc_w, monWeight_nsmul]
    rcases Nat.eq_zero_or_pos (monWeight q) with hq0 | hq_pos
    · obtain rfl : q = 0 := (monWeight_eq_zero_iff q).mp hq0
      exact ⟨[], by simp [isAvoidingPath_def],
        (List.eq_nil_of_length_eq_zero (by simpa using hw_len)).symm⟩
    · set L := monWeight q - 1
      have hw_len' : w.length = (L + 1) * p := by
        rw [hw_len, show monWeight q = L + 1 from (Nat.sub_add_cancel hq_pos).symm, mul_comm]
      have hlt j (hj : j < L) : (j + 1) * p < w.length :=
        hw_len' ▸ Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ hj) hp.pos
      obtain ⟨u₀, _, hu₀_eq⟩ := exists_stutter_take_of_avoiding
        (hw_len' ▸ Nat.mul_le_mul_right p (Nat.le_succ L)) fun j hj hmem ↦
          ((isAvoidingPath_def _ _ w).mp hw).2 ((j + 1) * p) (hlt j hj)
            ⟨hmem, wordCounts_take_ne hwc_w (hlt j hj)⟩
      set b := w.drop (L * p)
      have hb_len : b.length = p := by
        rw [List.length_drop, hw_len', Nat.succ_mul, Nat.add_sub_cancel_left]
      have hwc_add : p • wordCounts u₀ + wordCounts b = p • q := by
        rw [← wordCounts_stutter, hu₀_eq, ← wordCounts_append, List.take_append_drop, hwc_w]
      have hrep : ∃ a : I, b = List.replicate p a := by
        obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.mpr fun hz ↦ hp.ne_zero (by
          have hwt := congrArg monWeight hz
          rw [monWeight_wordCounts, hb_len, monWeight_zero] at hwt
          exact hwt)
        have hc := congrArg (fun f : I →₀ ℕ ↦ f a) hwc_add
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hc
        exact ⟨a, hb_len ▸ eq_replicate_of_wordCounts_ge (hb_len ▸ Nat.le_of_dvd
          (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha))
          ⟨q a - wordCounts u₀ a, by rw [Nat.mul_sub_left_distrib]; omega⟩)⟩
      obtain ⟨a, ha_eq⟩ := hrep; set u := u₀ ++ [a]
      have hst : stutter p u = w := by rw [stutter_append, stutter_cons,
        show stutter p [] = [] from rfl, List.append_nil, hu₀_eq, ← ha_eq, List.take_append_drop]
      have hu_wc : wordCounts u = q := by
        ext i; have hi := congrArg (fun f : I →₀ ℕ ↦ f i)
          (show p • wordCounts u = p • q by rw [← wordCounts_stutter, hst, hwc_w])
        simp only [Finsupp.smul_apply, smul_eq_mul] at hi; exact Nat.eq_of_mul_eq_mul_left hp.pos hi
      refine ⟨u, (isAvoidingPath_def _ _ u).mpr ⟨hu_wc, fun k hk ⟨hkE, _⟩ ↦ ?_⟩, hst⟩
      have hkp : k * p < w.length := by
        rw [← hst, length_stutter, mul_comm p u.length]; exact Nat.mul_lt_mul_of_pos_right hk hp.pos
      exact ((isAvoidingPath_def _ _ w).mp hw).2 (k * p) hkp ⟨by
        rw [← hst, take_stutter_mul, wordCounts_stutter, p_nsmul_mem_Hm_iff]; exact hkE,
        wordCounts_take_ne hwc_w hkp⟩
  let f : {u : List I // IsAvoidingPath (Hm I p) q u} →
      {w : List I // IsAvoidingPath (Hm I p) (p • q) w} := fun ⟨u, hu⟩ ↦ ⟨stutter p u, hst_av hu⟩
  rw [avoidingCount_def, avoidingCount_def]
  exact (Nat.card_congr (Equiv.ofBijective f
    ⟨fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (stutter_injective hp.pos (congrArg Subtype.val h)),
     fun ⟨_, hw⟩ ↦ let ⟨u, hu, hst⟩ := hst_surj hw; ⟨⟨u, hu⟩, Subtype.ext hst⟩⟩)).symm

/-- Digit-slice reduction for prime `p`: when `q ∉ Hm I p` and `monWeight r < p`,
`avoidingCount (Hm I p) (p • q + r) = multinomialCoeff r * avoidingCount (Hm I p) q`. -/
theorem avoidingCount_Hm_nsmul_add {p : ℕ} [Fact p.Prime] {q r : I →₀ ℕ}
    (hq : q ∉ Hm I p) (hr : monWeight r < p) :
    avoidingCount (Hm I p) (p • q + r) = multinomialCoeff r * avoidingCount (Hm I p) q := by
  have hp : p.Prime := Fact.out; have hr_i i : r i < p := (apply_le_monWeight r i).trans_lt hr
  let L := p * monWeight q
  let heqv : {w : List I // IsAvoidingPath (Hm I p) (p • q + r) w} ≃
      {u : List I // IsAvoidingPath (Hm I p) (p • q) u} × {v : List I // wordCounts v = r} :=
    { toFun := fun ⟨w, hw⟩ ↦ by
        have hwc := ((isAvoidingPath_def _ _ w).mp hw).1
        have hlen : w.length = L + monWeight r := by
          rw [← monWeight_wordCounts w, hwc, monWeight_add, monWeight_nsmul]
        have hL_le : L ≤ w.length := hlen ▸ Nat.le_add_right _ _
        set u := w.take L; set v := w.drop L; have huv : u ++ v = w := List.take_append_drop L w
        have hv_len : v.length = monWeight r := by rw [List.length_drop, hlen]; omega
        have hsplit : wordCounts u = p • q ∧ wordCounts v = r := by
          rcases Nat.eq_zero_or_pos (monWeight r) with hr0 | hr_pos
          · obtain rfl : r = 0 := (monWeight_eq_zero_iff r).mp hr0
            have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by simpa using hv_len)
            exact ⟨by simpa [show u = w by rw [← huv, hv0, List.append_nil]] using hwc,
              by simp [hv0]⟩
          · have hlt j (hj : j < monWeight q) : (j + 1) * p < w.length :=
              (show (j + 1) * p ≤ L by
                dsimp [L]; rw [mul_comm]; exact Nat.mul_le_mul_left p hj).trans_lt
                (by rw [hlen]; omega)
            obtain ⟨u₀, _, hu₀_eq⟩ := exists_stutter_take_of_avoiding
              (by rw [mul_comm]; exact hL_le)
              fun j hj hmem ↦ ((isAvoidingPath_def _ _ w).mp hw).2 ((j + 1) * p) (hlt j hj)
                ⟨hmem, wordCounts_take_ne hwc (hlt j hj)⟩
            have hu_wc : wordCounts u = p • wordCounts u₀ := by
              rw [show u = stutter p u₀ by dsimp [u]; rw [hu₀_eq, mul_comm], wordCounts_stutter]
            have hadd : p • wordCounts u₀ + wordCounts v = p • q + r := by
              rw [← hu_wc, ← wordCounts_append, huv, hwc]
            have hy_i i : wordCounts v i < p := by
              have hle := apply_le_monWeight (wordCounts v) i
              rw [monWeight_wordCounts, hv_len] at hle; exact hle.trans_lt hr
            constructor
            · rw [hu_wc]; congr 1; ext i
              have h1 := congrArg (· / p) (congrArg (fun f : I →₀ ℕ ↦ f i) hadd)
              simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h1
              rwa [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (hy_i i), add_zero,
                Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (hr_i i), add_zero] at h1
            · ext i; have h1 := congrArg (· % p) (congrArg (fun f : I →₀ ℕ ↦ f i) hadd)
              simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h1
              rwa [Nat.mul_add_mod, Nat.mod_eq_of_lt (hy_i i), Nat.mul_add_mod,
                Nat.mod_eq_of_lt (hr_i i)] at h1
        refine ⟨⟨u, (isAvoidingPath_def _ _ u).mpr
          ⟨hsplit.1, fun k hk ⟨hkE, _⟩ ↦ ?_⟩⟩, ⟨v, hsplit.2⟩⟩
        rw [List.length_take_of_le hL_le] at hk; have hkw := lt_of_lt_of_le hk hL_le
        rw [show u.take k = w.take k from List.take_take.trans (by simp [hk.le])] at hkE
        exact ((isAvoidingPath_def _ _ w).mp hw).2 k hkw ⟨hkE, wordCounts_take_ne hwc hkw⟩
      invFun := fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ↦ by
        have hu_wc := ((isAvoidingPath_def _ _ u).mp hu).1
        refine ⟨u ++ v, (isAvoidingPath_def _ _ _).mpr ⟨by rw [wordCounts_append, hu_wc, hv], ?_⟩⟩
        intro k hk ⟨hkE, _⟩; rcases lt_or_ge k u.length with hlt | hge
        · rw [List.take_append_of_le_length hlt.le] at hkE
          exact ((isAvoidingPath_def _ _ u).mp hu).2 k hlt ⟨hkE, wordCounts_take_ne hu_wc hlt⟩
        · rw [List.take_append, List.take_of_length_le hge, wordCounts_append, hu_wc] at hkE
          have hwt_sub : monWeight (wordCounts (v.take (k - u.length))) < p := by
            have hlen : (v.take (k - u.length)).length ≤ v.length := by rw [List.length_take]; omega
            rw [monWeight_wordCounts]
            exact hlen.trans_lt (by rw [← monWeight_wordCounts v, hv]; exact hr)
          exact p_nsmul_add_notMem_Hm hq hwt_sub hkE
      left_inv := fun ⟨w, _⟩ ↦ Subtype.ext (List.take_append_drop L w)
      right_inv := fun ⟨⟨u, hu⟩, ⟨_, _⟩⟩ ↦ by
        have hu_len : u.length = L := by
          rw [← monWeight_wordCounts u, ((isAvoidingPath_def _ _ u).mp hu).1, monWeight_nsmul]
        ext <;> dsimp only
        · rw [← hu_len, List.take_left]
        · rw [← hu_len, List.drop_left] }
  rw [avoidingCount_def, Nat.card_congr heqv, Nat.card_prod, ← avoidingCount_def,
    card_wordCounts_eq_multinomialCoeff r, avoidingCount_Hm_nsmul q, mul_comm]

/-- Base-`p` product formula for avoiding-path counts when `x ∉ Hm I p` and `∀ i, x i < p ^ N`. -/
theorem avoidingCount_Hm_eq_prod {p : ℕ} [Fact p.Prime] {x : I →₀ ℕ} (hx : x ∉ Hm I p) :
    ∀ {N : ℕ}, (∀ i : I, x i < p ^ N) →
      avoidingCount (Hm I p) x = ∏ α ∈ Finset.range N, multinomialCoeff (monBaseDigit p α x) := by
  have hp : p.Prime := Fact.out; intro N; induction N generalizing x with
  | zero =>
    intro hN; obtain rfl : x = 0 := by ext i; exact Nat.lt_one_iff.mp (by simpa using hN i)
    simp [avoidingCount_zero]
  | succ N ih =>
    intro hN; set q := x.mapRange (· / p) (Nat.zero_div p); set r := monBaseDigit p 0 x
    have hqa (i : I) : q i = x i / p := Finsupp.mapRange_apply
    have hx_decomp : p • q + r = x := by
      ext i; rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hqa,
        monBaseDigit_apply, baseDigit_def, pow_zero, Nat.div_one]; exact Nat.div_add_mod (x i) p
    have hr_lt : monWeight r < p := by rw [monWeight_monBaseDigit]; exact
      (not_prime_dvd_multinomialCoeff_iff x).mp ((mem_Hm I p x).not.mp hx) 0
    have hq_not : q ∉ Hm I p := by
      rw [mem_Hm, not_prime_dvd_multinomialCoeff_iff]; intro α
      rw [← sum_baseDigit_succ_p_nsmul_add hp.pos α q r
        (fun i ↦ (apply_le_monWeight r i).trans_lt hr_lt), hx_decomp]
      exact (not_prime_dvd_multinomialCoeff_iff x).mp ((mem_Hm I p x).not.mp hx) (α + 1)
    have hq_lt (i : I) : q i < p ^ N := by
      rw [hqa]; exact Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using hN i)
    have hdig (α : ℕ) : monBaseDigit p α q = monBaseDigit p (α + 1) x := by
      ext i; rw [monBaseDigit_apply, monBaseDigit_apply, baseDigit_succ, hqa]
    conv_lhs => rw [← hx_decomp]
    rw [avoidingCount_Hm_nsmul_add hq_not hr_lt, ih hq_not hq_lt]
    simp_rw [hdig]; rw [Finset.prod_range_succ', mul_comm]

end AvoidingFactorization

/-! ### Exact product theorem `thm:ET` -/

section TheoremET

variable {I : Type*}

private lemma ennreal_tsum_pi_fin {α : Type*} :
    ∀ (N : ℕ) (g : Fin N → α → ℝ≥0∞),
      (∑' h : Fin N → α, ∏ k : Fin N, g k (h k)) = ∏ k : Fin N, ∑' a : α, g k a
  | 0, _ => by rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]; simp
  | N + 1, g => by
    let e : α × (Fin N → α) ≃ (Fin (N + 1) → α) :=
      { toFun := fun ⟨a, f⟩ ↦ Fin.cons a f, invFun := fun h ↦ ⟨h 0, Fin.tail h⟩
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by ext i; simp)
        right_inv := fun h ↦ by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i }
    rw [← Equiv.tsum_eq e _, tsum_prod']; simp_rw [show ∀ a f, (∏ k : Fin (N + 1), g k
      (e (a, f) k)) = g 0 a * ∏ k : Fin N, g k.succ (f k) from fun _ _ ↦ by
        rw [Fin.prod_univ_succ]; rfl, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
      ennreal_tsum_pi_fin N _, Fin.prod_univ_succ]
private lemma prod_pow_add (a : I → ℝ≥0∞) (x y : I →₀ ℕ) : (∏ i ∈ (x + y).support, a i ^
    (x + y) i) = (∏ i ∈ x.support, a i ^ x i) * ∏ i ∈ y.support, a i ^ y i := by
  classical
  have h (z : I →₀ ℕ) (hz : z.support ⊆ x.support ∪ y.support) :
      ∏ i ∈ z.support, a i ^ z i = ∏ i ∈ x.support ∪ y.support, a i ^ z i :=
    Finset.prod_subset hz fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi]
  rw [h (x + y) Finsupp.support_add, h x Finset.subset_union_left, h y Finset.subset_union_right,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [Finsupp.add_apply, pow_add]
private lemma tsum_fin_pow_eq_tsum_monWeight {k : ℕ} (a : I → ℝ≥0∞) :
    (∑' i : I, a i) ^ k = ∑' r : {r : I →₀ ℕ // monWeight r = k},
      (multinomialCoeff r.1 : ℝ≥0∞) * ∏ i ∈ r.1.support, (a i) ^ (r.1 i) := by
  let e_list : (Fin k → I) ≃ {w : List I // w.length = k} :=
    { toFun := fun f ↦ ⟨List.ofFn f, List.length_ofFn⟩
      invFun := fun ⟨w, hw⟩ j ↦ w[j.1]'(hw ▸ j.2), left_inv := fun _ ↦ by ext j; simp
      right_inv := fun ⟨w, hw⟩ ↦
        Subtype.ext (List.ext_getElem (by simp [hw]) fun _ _ _ ↦ by simp) }
  have hprod (l : List I) : (∏ j : Fin l.length, a (l[j.1]'j.2)) =
      ∏ i ∈ (wordCounts l).support, (a i) ^ (wordCounts l i) := by
    induction l with | nil => simp | cons c u ih =>
      classical
      rw [show (∏ j : Fin (c :: u).length, a ((c :: u)[j.1]'j.2)) =
        ∏ j : Fin (u.length + 1), a ((c :: u)[j.1]'j.2) from rfl, Fin.prod_univ_succ]
      simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
      rw [ih, wordCounts_cons, prod_pow_add]; simp [unitVec_def]
  let e_fib : {w : List I // w.length = k} ≃
      Σ r : {r : I →₀ ℕ // monWeight r = k}, {w : List I // wordCounts w = r.1} :=
    { toFun := fun ⟨w, hw⟩ ↦ ⟨⟨wordCounts w, by rw [monWeight_wordCounts, hw]⟩, ⟨w, rfl⟩⟩
      invFun := fun ⟨⟨r, hr⟩, ⟨w, hw⟩⟩ ↦ ⟨w, by rw [← monWeight_wordCounts w, hw, hr]⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, ⟨_, hw⟩⟩ ↦
        Sigma.ext (Subtype.ext hw) ((Subtype.heq_iff_coe_eq (fun _ ↦ by simp [hw])).mpr rfl) }
  have hterm_f (f : Fin k → I) : (∏ j : Fin k, a (f j)) =
      ∏ i ∈ (wordCounts (List.ofFn f)).support, (a i) ^ (wordCounts (List.ofFn f) i) :=
    (Fintype.prod_equiv (finCongr List.length_ofFn.symm) _ _ fun j ↦ by simp).trans
      (hprod (List.ofFn f))
  have heq1 : (∑' f : Fin k → I, ∏ i ∈ (wordCounts (List.ofFn f)).support,
      (a i) ^ (wordCounts (List.ofFn f) i)) =
      ∑' w : {w : List I // w.length = k},
        ∏ i ∈ (wordCounts w.1).support, (a i) ^ (wordCounts w.1 i) :=
    e_list.tsum_eq (fun w ↦ ∏ i ∈ (wordCounts w.1).support, (a i) ^ (wordCounts w.1 i))
  rw [show (∑' i : I, a i) ^ k = ∑' f : Fin k → I, ∏ j : Fin k, a (f j) by
      rw [ennreal_tsum_pi_fin k (fun _ i ↦ a i), Finset.prod_const, Finset.card_fin],
    tsum_congr hterm_f, heq1, show (∑' w : {w : List I // w.length = k},
      ∏ i ∈ (wordCounts w.1).support, (a i) ^ (wordCounts w.1 i)) =
      ∑' w : {w : List I // w.length = k}, ∏ i ∈ (e_fib w).1.1.support,
        (a i) ^ ((e_fib w).1.1 i) from rfl,
    e_fib.tsum_eq (fun s ↦ ∏ i ∈ s.1.1.support, (a i) ^ (s.1.1 i)), tsum_sigma']
  refine tsum_congr fun ⟨r, _⟩ ↦ ?_; dsimp only
  have := finite_wordCounts_eq r; let _ := Fintype.ofFinite {w : List I // wordCounts w = r}
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    card_wordCounts_eq_multinomialCoeff r]
private lemma sum_range_mul_pow_lt {p : ℕ} (hp : 1 < p) :
    ∀ (N : ℕ) (d : ℕ → ℕ), (∀ α < N, d α < p) → ∑ α ∈ Finset.range N, d α * p ^ α < p ^ N
  | 0, _, _ => by simp
  | N + 1, d, hd => by
    rw [Finset.sum_range_succ']; have hd0 := hd 0 (Nat.zero_lt_succ N)
    have ih := sum_range_mul_pow_lt hp N (fun α ↦ d (α + 1)) fun α hα ↦ hd (α + 1) (by omega)
    rw [show (∑ α ∈ Finset.range N, d (α + 1) * p ^ (α + 1)) + d 0 * p ^ 0 = p * (∑ α ∈
      Finset.range N, d (α + 1) * p ^ α) + d 0 by
        simp_rw [pow_succ, ← mul_assoc, ← Finset.sum_mul]; ring, pow_succ']; nlinarith
private lemma baseDigit_sum_range_mul_pow {p : ℕ} (hp : 1 < p) :
    ∀ (N : ℕ) (d : ℕ → ℕ), (∀ α < N, d α < p) →
      ∀ α < N, baseDigit p α (∑ β ∈ Finset.range N, d β * p ^ β) = d α
  | 0, _, _, _, hα => by omega
  | N + 1, d, hd, α, hα => by
    have hd0 := hd 0 (Nat.zero_lt_succ N)
    rw [show ∑ β ∈ Finset.range (N + 1), d β * p ^ β = p * (∑ β ∈ Finset.range N, d (β + 1) *
        p ^ β) + d 0 by
      rw [Finset.sum_range_succ']; simp_rw [pow_succ, ← mul_assoc, ← Finset.sum_mul]
      simp [mul_comm]]
    cases α with
    | zero => exact baseDigit_mul_add_zero _ (d 0) hd0
    | succ α =>
      rw [baseDigit_mul_add_succ (zero_lt_one.trans hp) α _ (d 0) hd0]
      exact baseDigit_sum_range_mul_pow hp N (fun β ↦ d (β + 1))
        (fun β hβ ↦ hd (β + 1) (by omega)) α (by omega)
private lemma sum_range_baseDigit_mul_pow {p : ℕ} (hp : 1 < p) :
    ∀ (N n : ℕ), n < p ^ N → ∑ α ∈ Finset.range N, baseDigit p α n * p ^ α = n
  | 0, n, hn => by obtain rfl : n = 0 := Nat.lt_one_iff.mp (by simpa using hn); simp
  | N + 1, n, hn => by
    have ih := sum_range_baseDigit_mul_pow hp N (n / p)
      (Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using hn))
    rw [Finset.sum_range_succ']; simp_rw [baseDigit_succ, pow_succ, ← mul_assoc, ← Finset.sum_mul]
    rw [ih, show baseDigit p 0 n * p ^ 0 = n % p by simp [baseDigit_def], mul_comm _ p]
    exact Nat.div_add_mod n p
private lemma pmfMonomial_nsmul (π : PMF I) (n : ℕ) (x : I →₀ ℕ) :
    pmfMonomial π (n • x) = (pmfMonomial π x) ^ n := by
  induction n with | zero => simp | succ _ ih => rw [succ_nsmul, pmfMonomial_add, ih, pow_succ]
private lemma pmfMonomial_finset_sum {ι : Type*} (π : PMF I) (s : Finset ι) (f : ι → I →₀ ℕ) :
    pmfMonomial π (∑ k ∈ s, f k) = ∏ k ∈ s, pmfMonomial π (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert _ _ ha ih =>
    rw [Finset.sum_insert ha, pmfMonomial_add, ih, Finset.prod_insert ha]
private lemma fin_sum_pow_smul_apply {p N : ℕ} (d : Fin N → I →₀ ℕ) (i : I) :
    (∑ α : Fin N, (p ^ α.1) • d α) i =
      ∑ α ∈ Finset.range N, (if h : α < N then d ⟨α, h⟩ i else 0) * p ^ α := by
  have hsum (s : Finset (Fin N)) (f : Fin N → I →₀ ℕ) : (∑ k ∈ s, f k) i = ∑ k ∈ s, f k i := by
    induction s using Finset.induction_on with
    | empty => simp | insert _ _ ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
  rw [hsum, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun α _ ↦ by simp [Finsupp.smul_apply, smul_eq_mul, mul_comm, α.isLt]
private lemma lintegral_hittingTime_Hm_eq_tsum [Countable I] [MeasurableSpace I]
    [DiscreteMeasurableSpace I] {p : ℕ} [Fact p.Prime] (π : PMF I) :
    (∫⁻ ω, ENat.toENNReal (hittingTime (Hm I p) ω) ∂(sourceMeasure π)) =
      ∑' x : ContSet I p, (avoidingCount (Hm I p) x.1 : ℝ≥0∞) * pmfMonomial π x.1 := by
  have hp : p.Prime := Fact.out
  rw [MeasureTheory.lintegral_toENNReal_eq_tsum_measure_gt _
    (isStoppingTime_hittingTime (I := I) (Hm I p)).measurable']
  have hlevel (t : ℕ) : sourceMeasure π {ω | (t : WithTop ℕ) < hittingTime (Hm I p) ω} =
      ∑' x : {x : I →₀ ℕ // x ∉ Hm I p ∧ monWeight x = t},
        (avoidingCount (Hm I p) x.1 : ℝ≥0∞) * pmfMonomial π x.1 := by
    let S_t : Set (List I) :=
      {w | w.length = t ∧ ∀ r, 1 ≤ r → r ≤ t → wordCounts (w.take r) ∉ Hm I p}
    have htake {r : ℕ} (hrt : r ≤ t) (ω : ℕ → I) : (prefixWord t ω).take r = prefixWord r ω :=
      List.ext_getElem (by simp [hrt]) fun _ _ _ ↦ by simp [prefixWord_def]
    have hunion : {ω : ℕ → I | (t : WithTop ℕ) < hittingTime (Hm I p) ω} =
        ⋃ w : S_t, wordCylinder w.1 := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists, S_t]; constructor
      · intro hlt; have hn := not_le_of_gt hlt; rw [hittingTime_le_coe_iff] at hn; push Not at hn
        exact ⟨prefixWord t ω, ⟨length_prefixWord t ω, fun r hr1 hrt ↦ by
            rw [htake hrt, wordCounts_prefixWord]; exact hn r (Finset.mem_Icc.mpr ⟨hr1, hrt⟩)⟩,
          (mem_wordCylinder_iff_prefixWord_eq (length_prefixWord t ω) ω).mpr rfl⟩
      · rintro ⟨w, ⟨hwlen, hwav⟩, hcyl⟩; rw [← not_le, hittingTime_le_coe_iff]; push Not
        intro r hr; rcases Finset.mem_Icc.mp hr with ⟨hr1, hrt⟩
        rw [← wordCounts_prefixWord, ← htake hrt,
          (mem_wordCylinder_iff_prefixWord_eq hwlen ω).mp hcyl]; exact hwav r hr1 hrt
    have hdisj : Pairwise (Function.onFun Disjoint fun w : S_t ↦ wordCylinder w.1) := by
      rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ hne; rw [Function.onFun, Set.disjoint_left]; intro ω h₁ h₂
      exact hne (Subtype.ext (((mem_wordCylinder_iff_prefixWord_eq hw₁.1 ω).mp h₁).symm.trans
        ((mem_wordCylinder_iff_prefixWord_eq hw₂.1 ω).mp h₂)))
    rw [hunion, measure_iUnion hdisj fun w ↦ measurableSet_wordCylinder w.1]
    simp_rw [sourceMeasure_wordCylinder]
    let e_w : S_t ≃ Σ x : {x : I →₀ ℕ // x ∉ Hm I p ∧ monWeight x = t},
        {w : List I // IsAvoidingPath (Hm I p) x.1 w} :=
      { toFun := fun ⟨w, hwlen, hwav⟩ ↦ by
          have hx_not : wordCounts w ∉ Hm I p := by
            rcases Nat.eq_zero_or_pos t with rfl | ht
            · rw [List.eq_nil_of_length_eq_zero hwlen, wordCounts_nil, mem_Hm,
                multinomialCoeff_zero]; exact Nat.not_dvd_of_pos_of_lt Nat.one_pos hp.one_lt
            · exact (hwlen ▸ List.take_length (l := w)) ▸ hwav t ht le_rfl
          refine ⟨⟨wordCounts w, hx_not, by rw [monWeight_wordCounts, hwlen]⟩, ⟨w, ?_⟩⟩
          rw [isAvoidingPath_def]; refine ⟨rfl, fun k hk ⟨hkE, _⟩ ↦ ?_⟩
          rcases Nat.eq_zero_or_pos k with rfl | hk_pos
          · exact absurd (by simpa [mem_Hm] using hkE)
              (Nat.not_dvd_of_pos_of_lt Nat.one_pos hp.one_lt)
          · exact hwav k hk_pos (hwlen ▸ hk.le) hkE
        invFun := fun ⟨⟨x, hx_not, hx_wt⟩, ⟨w, hw_av⟩⟩ ↦ by
          have hwc := ((isAvoidingPath_def _ _ w).mp hw_av).1
          have hwlen : w.length = t := by rw [← monWeight_wordCounts w, hwc, hx_wt]
          refine ⟨w, hwlen, fun r _ hrt hrE ↦ ?_⟩
          rcases lt_or_eq_of_le (hwlen.symm ▸ hrt) with hlt | heq
          · exact ((isAvoidingPath_def _ _ w).mp hw_av).2 r hlt ⟨hrE, wordCounts_take_ne hwc hlt⟩
          · exact hx_not (by rw [heq, List.take_length, hwc] at hrE; exact hrE)
        left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _, _⟩, ⟨w, hw_av⟩⟩ ↦ by
          have hwc : wordCounts w = _ := ((isAvoidingPath_def _ _ w).mp hw_av).1; subst hwc; rfl }
    rw [← e_w.symm.tsum_eq, tsum_sigma']; refine tsum_congr fun ⟨x, hx_not, hx_wt⟩ ↦ ?_
    simp_rw [show ∀ w : {w : List I // IsAvoidingPath (Hm I p) x w}, pmfMonomial π
      (wordCounts (e_w.symm ⟨⟨x, hx_not, hx_wt⟩, w⟩).1) = pmfMonomial π x from fun ⟨w, hw⟩ ↦ by
        change pmfMonomial π (wordCounts w) = _; rw [((isAvoidingPath_def _ _ w).mp hw).1]]
    have := finite_isAvoidingPath (Hm I p) x
    let _ := Fintype.ofFinite {w : List I // IsAvoidingPath (Hm I p) x w}
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card, ← avoidingCount_def]
  simp_rw [hlevel]
  let e_cont : (Σ t : ℕ, {x : I →₀ ℕ // x ∉ Hm I p ∧ monWeight x = t}) ≃ ContSet I p :=
    { toFun := fun ⟨_, ⟨x, hx, _⟩⟩ ↦ ⟨x, (mem_ContSet I p x).mpr ((mem_Hm I p x).not.mp hx)⟩
      invFun := fun ⟨x, hx⟩ ↦
        ⟨monWeight x, ⟨x, (mem_Hm I p x).not.mpr ((mem_ContSet I p x).mp hx), rfl⟩⟩
      left_inv := fun ⟨_, ⟨_, _, hw⟩⟩ ↦ by subst hw; rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← e_cont.tsum_eq, tsum_sigma']; rfl
private lemma tsum_bounded_digits_eq {p : ℕ} [Fact p.Prime] {π : PMF I} (hπ : IsNonDegenerate π)
    (N : ℕ) :
    (∑' x : {x : I →₀ ℕ // x ∉ Hm I p ∧ ∀ i : I, x i < p ^ (N + 1)},
        (avoidingCount (Hm I p) x.1 : ℝ≥0∞) * pmfMonomial π x.1) =
      ENNReal.ofReal ((p : ℝ) * ∏ n ∈ Finset.range N,
        (1 - (renyiOrderSum π (p : ℝ) (n + 1)) ^ (p : ℝ)) /
          (1 - renyiOrderSum π (p : ℝ) (n + 1))) := by
  have hp : p.Prime := Fact.out; have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  let D : Type _ := {r : I →₀ ℕ // monWeight r < p}
  let S : Type _ := {x : I →₀ ℕ // x ∉ Hm I p ∧ ∀ i : I, x i < p ^ (N + 1)}
  let F : Type _ := Fin (N + 1) → D
  have hd_lt (d : F) (i : I) (β : ℕ) : (if h : β < N + 1 then (d ⟨β, h⟩).1 i else 0) < p := by
    split_ifs with hβ; exacts [(apply_le_monWeight _ i).trans_lt (d ⟨β, hβ⟩).2, hp.pos]
  let Φ : S → F := fun x α ↦ ⟨monBaseDigit p α.1 x.1, by
    rw [monWeight_monBaseDigit]
    exact (not_prime_dvd_multinomialCoeff_iff x.1).mp ((mem_Hm I p x.1).not.mp x.2.1) α.1⟩
  let sumD : F → I →₀ ℕ := fun d ↦ ∑ α : Fin (N + 1), (p ^ α.1) • (d α).1
  have hsumD_lt d (i : I) : sumD d i < p ^ (N + 1) := by
    rw [show sumD d i = _ from fin_sum_pow_smul_apply (fun α ↦ (d α).1) i]
    exact sum_range_mul_pow_lt hp.one_lt (N + 1) _ (fun α _ ↦ hd_lt d i α)
  have hsumD_dig d (α : Fin (N + 1)) : monBaseDigit p α.1 (sumD d) = (d α).1 := by
    rcases α with ⟨α, hα⟩; ext i; rw [monBaseDigit_apply, show sumD d i = _ from
      fin_sum_pow_smul_apply _ i, baseDigit_sum_range_mul_pow hp.one_lt (N + 1) _
        (fun β _ ↦ hd_lt d i β) α hα]; simp [hα]
  have hsumD_not d : sumD d ∉ Hm I p := by
    rw [mem_Hm, not_prime_dvd_multinomialCoeff_iff]; intro α
    by_cases hα : α < N + 1
    · rw [← monWeight_monBaseDigit, hsumD_dig d ⟨α, hα⟩]; exact (d ⟨α, hα⟩).2
    · simp_rw [show ∀ i : I, baseDigit p α (sumD d i) = 0 from fun i ↦ by
        rw [baseDigit_def, Nat.div_eq_of_lt ((hsumD_lt d i).trans_le
          (Nat.pow_le_pow_right hp.pos (not_lt.mp hα))), Nat.zero_mod], Finset.sum_const_zero]
      exact hp.pos
  let Ψ : F → S := fun d ↦ ⟨sumD d, hsumD_not d, hsumD_lt d⟩
  let hbij : S ≃ F :=
    { toFun := Φ, invFun := Ψ
      left_inv := fun ⟨x, hx_not, hx_lt⟩ ↦ by
        ext i; dsimp only [Ψ, sumD]; rw [fin_sum_pow_smul_apply]
        have hcongr : (∑ α ∈ Finset.range (N + 1), (if h : α < N + 1 then
            (Φ ⟨x, hx_not, hx_lt⟩ ⟨α, h⟩).1 i else 0) * p ^ α) =
            ∑ α ∈ Finset.range (N + 1), baseDigit p α (x i) * p ^ α :=
          Finset.sum_congr rfl fun α hα ↦ by
            split_ifs with hlt; · simp only [Φ, monBaseDigit_apply]
            · exact absurd (Finset.mem_range.mp hα) hlt
        rw [hcongr]; exact sum_range_baseDigit_mul_pow hp.one_lt (N + 1) (x i) (hx_lt i)
      right_inv := fun d ↦ by ext ⟨α, hα⟩ i; dsimp only [Φ, Ψ]; rw [hsumD_dig d ⟨α, hα⟩] }
  have hterm_d (d : F) : (avoidingCount (Hm I p) (Ψ d).1 : ℝ≥0∞) * pmfMonomial π (Ψ d).1 =
      ∏ α : Fin (N + 1), (multinomialCoeff (d α).1 : ℝ≥0∞) *
        ∏ i ∈ (d α).1.support, ((π i) ^ (p ^ α.1)) ^ ((d α).1 i) := by
    rw [avoidingCount_Hm_eq_prod (Ψ d).2.1 (Ψ d).2.2, ← Fin.prod_univ_eq_prod_range,
      show pmfMonomial π (Ψ d).1 = ∏ α : Fin (N + 1), ∏ i ∈ (d α).1.support,
          ((π i) ^ (p ^ α.1)) ^ ((d α).1 i) from by
        change pmfMonomial π (sumD d) = _; rw [pmfMonomial_finset_sum]
        exact Finset.prod_congr rfl fun α _ ↦ by
          rw [pmfMonomial_nsmul, pmfMonomial_def, ← Finset.prod_pow]
          exact Finset.prod_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm, pow_mul]]
    push_cast; rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun α _ ↦ by rw [hsumD_dig d α]
  have hsum_eq : (∑' x : S, (avoidingCount (Hm I p) x.1 : ℝ≥0∞) * pmfMonomial π x.1) =
      ∑' d : F, (avoidingCount (Hm I p) (Ψ d).1 : ℝ≥0∞) * pmfMonomial π (Ψ d).1 :=
    (hbij.symm.tsum_eq _).symm
  have hfactor : (∑' x : S, (avoidingCount (Hm I p) x.1 : ℝ≥0∞) * pmfMonomial π x.1) =
      ∏ α : Fin (N + 1), ∑' r : D, (multinomialCoeff r.1 : ℝ≥0∞) *
        ∏ i ∈ r.1.support, ((π i) ^ (p ^ α.1)) ^ (r.1 i) := by
    rw [hsum_eq, tsum_congr hterm_d]; exact ennreal_tsum_pi_fin (N + 1) fun α (r : D) ↦
      (multinomialCoeff r.1 : ℝ≥0∞) * ∏ i ∈ r.1.support, ((π i) ^ (p ^ α.1)) ^ (r.1 i)
  have hslice (α : ℕ) : (∑' r : D, (multinomialCoeff r.1 : ℝ≥0∞) *
      ∏ i ∈ r.1.support, ((π i) ^ (p ^ α)) ^ (r.1 i)) =
      ∑ k ∈ Finset.range p, (∑' i : I, (π i) ^ (p ^ α)) ^ k := by
    let eD : (Σ k : Fin p, {r : I →₀ ℕ // monWeight r = k.1}) ≃ D :=
      { toFun := fun ⟨⟨_, hk⟩, ⟨r, hr⟩⟩ ↦ ⟨r, hr ▸ hk⟩
        invFun := fun ⟨r, hr⟩ ↦ ⟨⟨monWeight r, hr⟩, ⟨r, rfl⟩⟩
        left_inv := fun ⟨⟨_, _⟩, ⟨_, hr⟩⟩ ↦ Sigma.ext (Fin.ext (by simp [hr]))
          ((Subtype.heq_iff_coe_eq (fun _ ↦ by simp [hr])).mpr rfl)
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← eD.tsum_eq, tsum_sigma', tsum_fintype,
      ← Fin.sum_univ_eq_sum_range (fun k ↦ (∑' i : I, (π i) ^ (p ^ α)) ^ k) p]
    exact Finset.sum_congr rfl fun k _ ↦ (tsum_fin_pow_eq_tsum_monWeight _).symm
  have h0 : ∑ k ∈ Finset.range p, (∑' i : I, (π i) ^ (p ^ 0)) ^ k = ENNReal.ofReal (p : ℝ) := by
    simp [π.tsum_coe, ENNReal.ofReal_natCast]
  have hsucc (n : ℕ) : (∑ k ∈ Finset.range p, (∑' i : I, (π i) ^ (p ^ (n + 1))) ^ k) =
      ENNReal.ofReal ((1 - (renyiOrderSum π (p : ℝ) (n + 1)) ^ (p : ℝ)) /
        (1 - renyiOrderSum π (p : ℝ) (n + 1))) := by
    set U := renyiOrderSum π (p : ℝ) (n + 1)
    have hU0 := renyiOrderSum_pos π hp_gt1.le (n + 1)
    have hU1 := renyiOrderSum_lt_one hπ hp_gt1 (Nat.le_add_left 1 n)
    have hts : ∑' i : I, (π i) ^ (p ^ (n + 1)) = ENNReal.ofReal U := by
      simp_rw [show ∀ i : I, (π i) ^ (p ^ (n + 1)) =
          ENNReal.ofReal ((π i).toReal ^ ((p : ℝ) ^ (n + 1))) from fun i ↦ by
        conv_lhs => rw [← ENNReal.ofReal_toReal (π.apply_ne_top i)]
        rw [← ENNReal.ofReal_pow ENNReal.toReal_nonneg, ← Real.rpow_natCast, Nat.cast_pow]]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)
        (summable_rpow_toReal π (one_le_pow₀ hp_gt1.le)), ← powerSum_def, ← renyiOrderSum_def]
    rw [hts, show (∑ k ∈ Finset.range p, (ENNReal.ofReal U) ^ k) =
        ENNReal.ofReal (∑ k ∈ Finset.range p, U ^ k) from by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ pow_nonneg hU0.le _]
          exact Finset.sum_congr rfl fun k _ ↦ (ENNReal.ofReal_pow hU0.le k).symm,
      geom_sum_eq hU1.ne]; congr 1
    have : 1 - U ≠ 0 := sub_ne_zero.mpr hU1.ne'; have : U - 1 ≠ 0 := sub_ne_zero.mpr hU1.ne
    dsimp only [U] at *; rw [← Real.rpow_natCast _ p]; field_simp; ring
  change (∑' x : S, _) = _; rw [hfactor]
  simp_rw [hslice, Fin.prod_univ_succ, Fin.val_zero, Fin.val_succ, hsucc, h0]
  rw [Fin.prod_univ_eq_prod_range (fun n ↦ ENNReal.ofReal
    ((1 - (renyiOrderSum π (p : ℝ) (n + 1)) ^ (p : ℝ)) / (1 - renyiOrderSum π (p : ℝ) (n + 1)))),
    ← ENNReal.ofReal_prod_of_nonneg (fun n _ ↦ div_nonneg
      (sub_nonneg.mpr (renyiOrderSum_pow_le_one hπ hp_gt1 n))
      (sub_nonneg.mpr (renyiOrderSum_lt_one hπ hp_gt1 (Nat.le_add_left 1 n)).le)),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg p)]

/-- **Bernard–Letac Exact Product Theorem** (`\label{thm:ET}`, Corollaire 4 of
Bernard–Letac 1973): for prime `p`, countable alphabet `I`, and non-degenerate `π : PMF I`,
`expectedHittingTime p π = productET π p`. -/
theorem thm_ET [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I]
    {p : ℕ} [Fact p.Prime] {π : PMF I} (hπ : IsNonDegenerate π) :
    expectedHittingTime p π = productET π (p : ℝ) := by
  have hp : p.Prime := Fact.out; have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  let f : ContSet I p → ℝ≥0∞ := fun x ↦ (avoidingCount (Hm I p) x.1 : ℝ≥0∞) * pmfMonomial π x.1
  let sN : ℕ → Set (ContSet I p) := fun N ↦ {x | ∀ i : I, x.1 i < p ^ N}
  let gN : ℕ → ℝ≥0∞ := fun N ↦ ∑' x : sN N, f x.1
  have hsN_mono : Monotone sN :=
    fun _ _ hMN _ hx i ↦ (hx i).trans_le (Nat.pow_le_pow_right hp.pos hMN)
  have hgN_mono : Monotone gN := fun _ _ hMN ↦ by
    dsimp only [gN]; rw [tsum_subtype (sN _), tsum_subtype (sN _)]
    exact tsum_le_tsum fun x ↦
      Set.indicator_le_indicator_of_subset (hsN_mono hMN) (fun _ ↦ zero_le) x
  have hsup_eq : (∑' x : ContSet I p, f x) = ⨆ N : ℕ, gN (N + 1) := by
    refine le_antisymm ?_ (iSup_le fun N ↦ by
      dsimp only [gN]; rw [tsum_subtype (sN (N + 1)) f]
      exact tsum_le_tsum fun x ↦ Set.indicator_apply_le fun _ ↦ le_rfl)
    rw [tsum_eq_iSup_sum]; refine iSup_le fun S ↦ ?_
    let M : ℕ := S.sup (fun x ↦ x.1.support.sup (fun i ↦ x.1 i))
    have hsub : ∀ x ∈ S, x ∈ sN (M + 1) := fun x hxS i ↦ by
      classical
      exact (if hi : i ∈ x.1.support then (Finset.le_sup (f := fun j ↦ x.1 j) hi).trans
          (Finset.le_sup (f := fun y : ContSet I p ↦ y.1.support.sup (fun j ↦ y.1 j)) hxS)
        else by rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _).trans_lt
        ((Nat.lt_succ_self M).trans
          (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le _)))
    refine (Finset.sum_congr rfl fun x hxS ↦ (Set.indicator_of_mem (hsub x hxS) f).symm).trans_le
      ((sum_le_tsum S).trans ((tsum_subtype (sN (M + 1)) f).symm.trans_le
        (le_iSup (fun n ↦ gN (n + 1)) M)))
  have hgN_tendsto : Tendsto (fun N : ℕ ↦ (gN (N + 1)).toReal) atTop
      (𝓝 (expectedHittingTime p π)) := by
    rw [expectedHittingTime_def]
    refine (ENNReal.tendsto_toReal (hittingTime_Hm_lintegral_ne_top hp.one_le hπ)).comp ?_
    rw [lintegral_hittingTime_Hm_eq_tsum π, show (∑' x : ContSet I p,
        (avoidingCount (Hm I p) x.1 : ℝ≥0∞) * pmfMonomial π x.1) = ∑' x : ContSet I p, f x
      from rfl, hsup_eq]
    exact tendsto_atTop_iSup (fun _ _ hMN ↦ hgN_mono (Nat.add_le_add_right hMN 1))
  have hgN_eq (N : ℕ) : (gN (N + 1)).toReal = (p : ℝ) * ∏ n ∈ Finset.range N,
      (1 - (renyiOrderSum π (p : ℝ) (n + 1)) ^ (p : ℝ)) /
        (1 - renyiOrderSum π (p : ℝ) (n + 1)) := by
    let es : sN (N + 1) ≃ {x : I →₀ ℕ // x ∉ Hm I p ∧ ∀ i : I, x i < p ^ (N + 1)} :=
      { toFun := fun ⟨⟨x, hx⟩, hlt⟩ ↦ ⟨x, (mem_Hm I p x).not.mpr ((mem_ContSet I p x).mp hx), hlt⟩
        invFun := fun ⟨x, hx, hlt⟩ ↦
          ⟨⟨x, (mem_ContSet I p x).mpr ((mem_Hm I p x).not.mp hx)⟩, hlt⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    rw [show gN (N + 1) = ∑' x : {x : I →₀ ℕ // x ∉ Hm I p ∧ ∀ i : I, x i < p ^ (N + 1)},
        (avoidingCount (Hm I p) x.1 : ℝ≥0∞) * pmfMonomial π x.1 from
        (es.symm.tsum_eq (fun x ↦ f x.1)).symm, tsum_bounded_digits_eq hπ N,
      ENNReal.toReal_ofReal]
    exact mul_nonneg (Nat.cast_nonneg p) (Finset.prod_nonneg fun n _ ↦ div_nonneg
      (sub_nonneg.mpr (renyiOrderSum_pow_le_one hπ hp_gt1 n))
      (sub_nonneg.mpr (renyiOrderSum_lt_one hπ hp_gt1 (Nat.le_add_left 1 n)).le))
  exact tendsto_nhds_unique hgN_tendsto
    ((tendsto_productET_range hπ hp_gt1).congr fun N ↦ (hgN_eq N).symm)

end TheoremET

/-! ### Uniform source specialization and simple-approximation remark -/

section UniformAndSimpleApprox

variable {I : Type*}

/-- `PMF.uniformFintype I` is non-degenerate whenever `2 ≤ Fintype.card I`. -/
lemma isNonDegenerate_uniformFintype [Fintype I] [Nonempty I] (hcard : 2 ≤ Fintype.card I) :
    IsNonDegenerate (PMF.uniformFintype I) := by
  rw [isNonDegenerate_def]; intro i; rw [PMF.uniformFintype_apply, ENNReal.inv_lt_one]
  exact_mod_cast (by omega : 1 < Fintype.card I)

/-- Under the uniform distribution on finite `I`, `renyiOrderSum` evaluates to `|I|^{1 - p^n}`. -/
lemma renyiOrderSum_uniformFintype [Fintype I] [Nonempty I] (p : ℝ) (n : ℕ) :
    renyiOrderSum (PMF.uniformFintype I) p n = (Fintype.card I : ℝ) ^ (1 - p ^ n) := by
  rw [renyiOrderSum_def, powerSum_def, tsum_fintype]
  have hc : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  simp_rw [show ∀ i : I, (PMF.uniformFintype I i).toReal ^ (p ^ n) =
      (Fintype.card I : ℝ) ^ (-(p ^ n)) from fun _ ↦ by
    rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Real.rpow_neg_one,
      ← Real.rpow_mul hc.le, neg_one_mul], Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  nth_rw 1 [← Real.rpow_one (Fintype.card I : ℝ)]; rw [← Real.rpow_add hc, sub_eq_add_neg]

/-- Specialization of `productET` to the uniform distribution on finite `I`. -/
lemma productET_uniformFintype [Fintype I] [Nonempty I] (p : ℝ) :
    productET (PMF.uniformFintype I) p =
      p * ∏' n : ℕ, (1 - (Fintype.card I : ℝ) ^ (p * (1 - p ^ (n + 1)))) /
        (1 - (Fintype.card I : ℝ) ^ (1 - p ^ (n + 1))) := by
  rw [productET_def]; congr 1; exact tprod_congr fun n ↦ by
    rw [renyiOrderSum_uniformFintype, ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm (1 - _)]

/-- **Expected stopping time for uniform sources**:
for prime `k` and finite `I` with `2 ≤ |I|`,
`E[T(H_k)] = k * ∏_{n ≥ 1} (1 - |I|^{k(1 - k^n)}) / (1 - |I|^{1 - k^n})`. -/
theorem prop_ET_uniform [Fintype I] [Nonempty I] [MeasurableSpace I] [DiscreteMeasurableSpace I]
    {k : ℕ} [Fact k.Prime] (hcard : 2 ≤ Fintype.card I) :
    expectedHittingTime k (PMF.uniformFintype I) =
      (k : ℝ) * ∏' n : ℕ, (1 - (Fintype.card I : ℝ) ^ ((k : ℝ) * (1 - (k : ℝ) ^ (n + 1)))) /
        (1 - (Fintype.card I : ℝ) ^ (1 - (k : ℝ) ^ (n + 1))) := by
  rw [thm_ET (isNonDegenerate_uniformFintype hcard), productET_uniformFintype]

private lemma one_le_prod_of_one_le {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i :=
  Finset.prod_induction f (1 ≤ ·) (fun _ _ ↦ one_le_mul_of_one_le_of_one_le) le_rfl hf
private lemma prod_one_add_le_inv_one_sub {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) : ∀ (M : ℕ),
    (∑ k ∈ Finset.range M, a k) < 1 →
      ∏ k ∈ Finset.range M, (1 + a k) ≤ (1 - ∑ k ∈ Finset.range M, a k)⁻¹
  | 0, _ => by simp
  | M + 1, hlt => by
    rw [Finset.sum_range_succ] at hlt ⊢; rw [Finset.prod_range_succ]
    set S := ∑ k ∈ Finset.range M, a k; have hS : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ ha k
    have haM := ha M; refine (mul_le_mul_of_nonneg_right
      (prod_one_add_le_inv_one_sub ha M (by linarith)) (by linarith)).trans ?_
    rw [inv_mul_le_iff₀ (by linarith), le_mul_inv_iff₀ (by linarith)]; nlinarith
private lemma uniform_factor_le_inv [Fintype I] [Nonempty I] (hcard : 2 ≤ Fintype.card I)
    {p : ℝ} (hp : 1 < p) (hU1_le : (Fintype.card I : ℝ) ^ (1 - p) ≤ 2⁻¹)
    (hB_lt : 2 * (Fintype.card I : ℝ) ^ (1 - p) /
      (1 - ((Fintype.card I : ℝ) ^ (1 - p)) ^ (p - 1)) < 1) :
    (∏' n : ℕ, (1 - (renyiOrderSum (PMF.uniformFintype I) p (n + 1)) ^ p) /
      (1 - renyiOrderSum (PMF.uniformFintype I) p (n + 1))) ≤
      (1 - 2 * (Fintype.card I : ℝ) ^ (1 - p) /
        (1 - ((Fintype.card I : ℝ) ^ (1 - p)) ^ (p - 1)))⁻¹ := by
  let π := PMF.uniformFintype I; have hπ := isNonDegenerate_uniformFintype hcard
  set U1 := renyiOrderSum π p 1; set r := U1 ^ (p - 1)
  have hU1_eq : U1 = (Fintype.card I : ℝ) ^ (1 - p) := by
    simpa [U1] using renyiOrderSum_uniformFintype p 1
  have hU1_pos := renyiOrderSum_pos π hp.le 1; have hU1_lt := renyiOrderSum_lt_one hπ hp le_rfl
  let a : ℕ → ℝ := fun n ↦ (renyiOrderSum π p (n + 1) - (renyiOrderSum π p (n + 1)) ^ p) /
    (1 - renyiOrderSum π p (n + 1))
  have ha_nn n : 0 ≤ a n := div_nonneg (sub_nonneg.mpr (renyiOrderSum_pow_le hπ hp n))
    (sub_nonneg.mpr (renyiOrderSum_lt_one hπ hp (Nat.le_add_left 1 n)).le)
  have h1a n : 1 + a n =
      (1 - (renyiOrderSum π p (n + 1)) ^ p) / (1 - renyiOrderSum π p (n + 1)) := by
    have : 1 - renyiOrderSum π p (n + 1) ≠ 0 :=
      sub_ne_zero.mpr (renyiOrderSum_lt_one hπ hp (Nat.le_add_left 1 n)).ne'
    dsimp only [a]; field_simp; ring
  have hB_bound (N : ℕ) : ∑ n ∈ Finset.range N, a n ≤ 2 * (Fintype.card I : ℝ) ^ (1 - p) /
      (1 - ((Fintype.card I : ℝ) ^ (1 - p)) ^ (p - 1)) := by
    have hr_nn : 0 ≤ r := Real.rpow_nonneg hU1_pos.le _
    have hr_lt : r < 1 := Real.rpow_lt_one hU1_pos.le hU1_lt (sub_pos.mpr hp)
    refine (Finset.sum_le_sum fun n _ ↦ ?_).trans (((summable_geometric_of_lt_one hr_nn
      hr_lt).mul_left (2 * U1)).sum_le_tsum _ (fun _ _ ↦ by positivity) |>.trans_eq (by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt]; dsimp only [r, U1]
        rw [renyiOrderSum_uniformFintype, pow_one, div_eq_mul_inv]))
    have hu := renyiOrderSum_pos π hp.le (n + 1); have := Real.rpow_pos_of_pos hu p
    have h1u : (2⁻¹ : ℝ) ≤ 1 - renyiOrderSum π p (n + 1) := by
      have hle := (renyiOrderSum_le_pow_pow π hp.le n).trans
        (Real.rpow_le_rpow_of_exponent_ge hU1_pos hU1_lt.le (one_le_pow₀ hp.le))
      rw [Real.rpow_one] at hle; linarith [hU1_eq ▸ hU1_le]
    refine (div_le_div₀ hu.le (by linarith) (by norm_num) h1u).trans ?_
    rw [div_eq_mul_inv, inv_inv, mul_comm _ 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (renyiOrderSum_succ_le_geom hπ hp n) (by norm_num)
  refine le_of_tendsto (multipliable_productET hπ hp).tendsto_prod_tprod_nat
    (Eventually.of_forall fun N ↦ ?_)
  rw [Finset.prod_congr rfl fun n _ ↦ (h1a n).symm]
  have hS_lt : ∑ n ∈ Finset.range N, a n < 1 := (hB_bound N).trans_lt hB_lt
  exact (prod_one_add_le_inv_one_sub ha_nn N hS_lt).trans (by
    rw [inv_le_inv₀ (sub_pos.mpr hS_lt) (sub_pos.mpr hB_lt)]; linarith [hB_bound N])
private lemma tendsto_uniform_div_simpleApprox_of {α : Type*} {l : Filter α}
    {J : α → Type*} [∀ a, Fintype (J a)] [∀ a, Nonempty (J a)] {p : α → ℝ}
    (hp : ∀ᶠ a in l, 1 < p a) (hcard : ∀ᶠ a in l, 2 ≤ Fintype.card (J a))
    (hU1 : Tendsto (fun a ↦ (Fintype.card (J a) : ℝ) ^ (1 - p a)) l (𝓝 0))
    (hpow : Tendsto (fun a ↦ ((Fintype.card (J a) : ℝ) ^ (1 - p a)) ^ (p a - 1)) l (𝓝 0)) :
    Tendsto (fun a ↦ productET (PMF.uniformFintype (J a)) (p a) /
      (p a / (1 - (Fintype.card (J a) : ℝ) ^ (1 - p a)))) l (𝓝 1) := by
  let U1 : α → ℝ := fun a ↦ (Fintype.card (J a) : ℝ) ^ (1 - p a)
  let B : α → ℝ := fun a ↦ 2 * U1 a / (1 - (U1 a) ^ (p a - 1))
  let P : α → ℝ := fun a ↦ ∏' n : ℕ,
    (1 - (renyiOrderSum (PMF.uniformFintype (J a)) (p a) (n + 1)) ^ (p a)) /
      (1 - renyiOrderSum (PMF.uniformFintype (J a)) (p a) (n + 1))
  have hB : Tendsto B l (𝓝 0) := by
    have hdiv0 : Tendsto (fun a ↦ 2 * U1 a / (1 - (U1 a) ^ (p a - 1))) l (𝓝 (0 / 1)) :=
      Tendsto.div (by simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hU1)
        (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hpow) one_ne_zero
    simpa [B] using hdiv0
  have hP_ge : ∀ᶠ a in l, 1 ≤ P a := by
    filter_upwards [hp, hcard] with a hpa hca; have hπ := isNonDegenerate_uniformFintype hca
    refine ge_of_tendsto (multipliable_productET hπ hpa).tendsto_prod_tprod_nat
      (Eventually.of_forall fun N ↦ one_le_prod_of_one_le _ fun n _ ↦ ?_)
    have hu := renyiOrderSum_lt_one hπ hpa (Nat.le_add_left 1 n)
    have hle := renyiOrderSum_pow_le hπ hpa n
    rw [le_div_iff₀ (sub_pos.mpr hu), one_mul]; linarith
  have hP_le : ∀ᶠ a in l, P a ≤ (1 - B a)⁻¹ := by
    filter_upwards [hp, hcard, hB.eventually (Iio_mem_nhds (one_pos : (0 : ℝ) < 1)),
      hU1.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 2⁻¹))] with a hpa hca hBa hU1a
    exact uniform_factor_le_inv hca hpa hU1a hBa
  have h1B : Tendsto (fun a ↦ (1 - B a)⁻¹) l (𝓝 1) := by
    simpa using ((by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hB :
      Tendsto (fun a ↦ 1 - B a) l (𝓝 1)).inv₀ one_ne_zero)
  have hP := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1B hP_ge hP_le
  refine (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hU1).mul hP :
    Tendsto (fun a ↦ (1 - U1 a) * P a) l (𝓝 1)).congr' ?_
  filter_upwards [hp] with a hpa; have : p a ≠ 0 := (zero_lt_one.trans hpa).ne'
  rw [productET_def]; dsimp only [P, U1]; field_simp

/-- Asymptotic agreement of `productET` on uniform sources with `p / (1 - |I|^{1 - p})` as
`|I| → ∞`. -/
theorem tendsto_productET_uniform_div_simpleApprox_card {p : ℝ} (hp : 1 < p) :
    Tendsto (fun N : ℕ ↦ productET (PMF.uniformFintype (Fin (N + 2))) p /
      (p / (1 - ((N + 2 : ℕ) : ℝ) ^ (1 - p)))) atTop (𝓝 1) := by
  have hU1 : Tendsto (fun N : ℕ ↦ ((Fintype.card (Fin (N + 2)) : ℝ) ^ (1 - p))) atTop (𝓝 0) := by
    simp_rw [Fintype.card_fin, show 1 - p = -(p - 1) by ring]
    exact (tendsto_rpow_neg_atTop (sub_pos.mpr hp)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  have hpow : Tendsto (fun N : ℕ ↦ ((Fintype.card (Fin (N + 2)) : ℝ) ^ (1 - p)) ^ (p - 1))
      atTop (𝓝 0) := by
    rw [← Real.zero_rpow (sub_pos.mpr hp).ne']
    exact (Real.continuousAt_rpow_const 0 (p - 1) (Or.inr (sub_pos.mpr hp).le)).tendsto.comp hU1
  simpa only [Fintype.card_fin] using tendsto_uniform_div_simpleApprox_of
    (Eventually.of_forall fun _ ↦ hp) (Eventually.of_forall fun _ ↦ by simp) hU1 hpow

/-- Asymptotic agreement of `productET` on uniform sources with `p / (1 - |I|^{1 - p})` as
`p → ∞`. -/
theorem tendsto_productET_uniform_div_simpleApprox_param [Fintype I] [Nonempty I]
    (hcard : 2 ≤ Fintype.card I) :
    Tendsto (fun p : ℝ ↦
      productET (PMF.uniformFintype I) p / (p / (1 - (Fintype.card I : ℝ) ^ (1 - p))))
      atTop (𝓝 1) := by
  have hc1 : (1 : ℝ) < (Fintype.card I : ℝ) := by exact_mod_cast (by omega : 1 < Fintype.card I)
  have hU1 : Tendsto (fun p : ℝ ↦ (Fintype.card I : ℝ) ^ (1 - p)) atTop (𝓝 0) :=
    (tendsto_rpow_atBot_of_base_gt_one _ hc1).comp (Filter.tendsto_atBot.mpr fun b ↦
      (eventually_ge_atTop (1 - b)).mono fun _ _ ↦ by linarith)
  have hpow : Tendsto (fun p : ℝ ↦ ((Fintype.card I : ℝ) ^ (1 - p)) ^ (p - 1)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU1
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (Real.rpow_nonneg (by positivity) _) _) ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ),
      hU1.eventually (Iio_mem_nhds (one_pos : (0 : ℝ) < 1))] with p _ hU1_lt
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (Real.rpow_pos_of_pos (zero_lt_one.trans hc1) (1 - p)) hU1_lt.le (by linarith : 1 ≤ p - 1)
  exact tendsto_uniform_div_simpleApprox_of (eventually_gt_atTop 1)
    (Eventually.of_forall fun _ ↦ hcard) hU1 hpow

/-- Distinction between the `n = 1` product truncation and the naive renewal approximation
`\label{eq:simple-approx}`. -/
lemma truncation_one_lt_simpleApprox {π : PMF I} (hπ : IsNonDegenerate π) {p : ℝ} (hp : 1 < p) :
    p * (1 - (renyiOrderSum π p 1) ^ p) / (1 - renyiOrderSum π p 1) <
      p / (1 - renyiOrderSum π p 1) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have := Real.rpow_pos_of_pos (renyiOrderSum_pos π hp.le 1) p
  refine div_lt_div_of_pos_right ?_ (sub_pos.mpr (renyiOrderSum_lt_one hπ hp le_rfl)); nlinarith

/-- For `p = 2` and the fair binary source, the naive renewal formula equals `4`. -/
lemma fairBinary_simpleApprox_eq_four :
    (2 : ℝ) / (1 - renyiOrderSum (PMF.uniformFintype (Fin 2)) 2 1) = 4 := by
  rw [renyiOrderSum_uniformFintype, Fintype.card_fin]; norm_num

/-- For `p = 2` and the fair binary source, `3.39 < expectedHittingTime 2 π < 3.41`. -/
theorem fairBinary_expectedHittingTime_bounds :
    expectedHittingTime 2 (PMF.uniformFintype (Fin 2)) < 3.41 ∧
      3.39 < expectedHittingTime 2 (PMF.uniformFintype (Fin 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let π := PMF.uniformFintype (Fin 2); have hπ := isNonDegenerate_uniformFintype (I := Fin 2)
    (by simp)
  rw [thm_ET hπ, productET_def]
  let f : ℕ → ℝ := fun n ↦
    (1 - (renyiOrderSum π 2 (n + 1)) ^ (2 : ℝ)) / (1 - renyiOrderSum π 2 (n + 1))
  have hf_eq n : f n = 1 + (2⁻¹ : ℝ) ^ (2 ^ (n + 1) - 1) := by
    set u := (2⁻¹ : ℝ) ^ (2 ^ (n + 1) - 1)
    have hU : renyiOrderSum π 2 (n + 1) = u := by
      rw [renyiOrderSum_uniformFintype, Fintype.card_fin,
        show (1 - (2 : ℝ) ^ (n + 1)) = -((2 ^ (n + 1) - 1 : ℕ) : ℝ) by
          rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]; push_cast; ring,
        Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow]; rfl
    have hu_lt : u < 1 := pow_lt_one₀ (by norm_num) (by norm_num)
      (by have := Nat.one_le_pow (n + 1) 2 (by norm_num); omega)
    dsimp only [f]; rw [hU, show 1 - u ^ (2 : ℝ) = (1 + u) * (1 - u) by rw [Real.rpow_two]; ring,
      mul_div_cancel_right₀ _ (sub_ne_zero.mpr hu_lt.ne')]
  have h3 : (2 : ℝ) * ∏ n ∈ Finset.range 3, f n = 3483 / 1024 := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
    simp_rw [hf_eq]; norm_num
  have hprod_ge (M : ℕ) : (3483 / 1024 : ℝ) ≤ (2 : ℝ) * ∏ n ∈ Finset.range (M + 3), f n := by
    rw [add_comm M 3, Finset.prod_range_add, ← mul_assoc, h3]
    exact le_mul_of_one_le_right (by norm_num) (one_le_prod_of_one_le _ fun k _ ↦ by
      rw [hf_eq]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) (2 ^ (3 + k + 1) - 1)])
  have hexp_ge (k : ℕ) : 15 + k ≤ 2 ^ (k + 4) - 1 := by
    induction k with | zero => norm_num | succ k ih =>
      have : 2 ^ (k + 1 + 4) = 2 * 2 ^ (k + 4) := by ring
      omega
  let a : ℕ → ℝ := fun k ↦ (2⁻¹ : ℝ) ^ (2 ^ (k + 4) - 1)
  have ha_sum_le (M : ℕ) : ∑ k ∈ Finset.range M, a k ≤ 1 / 16384 :=
    (Finset.sum_le_sum (f := a) (g := fun k ↦ (2⁻¹ : ℝ) ^ 15 * (2⁻¹ : ℝ) ^ k) fun k _ ↦ by
      dsimp only [a]; rw [← pow_add]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (hexp_ge k)).trans
      ((((summable_geometric_of_lt_one (by norm_num) (by norm_num : (2⁻¹ : ℝ) < 1)).mul_left
        _).sum_le_tsum _ (fun _ _ ↦ by positivity)).trans_eq
        (by rw [tsum_mul_left, tsum_geometric_inv_two]; norm_num))
  have hprod_le (M : ℕ) :
      (2 : ℝ) * ∏ n ∈ Finset.range (M + 3), f n ≤ (3483 / 1024 : ℝ) * (16384 / 16383) := by
    rw [show ∏ n ∈ Finset.range (M + 3), f n = (∏ n ∈ Finset.range 3, f n) *
        ∏ k ∈ Finset.range M, (1 + a k) by
      rw [add_comm M 3, Finset.prod_range_add]; congr 1
      exact Finset.prod_congr rfl fun k _ ↦ by rw [hf_eq (3 + k), show 3 + k + 1 = k + 4 by ring],
      ← mul_assoc, h3]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hS : ∑ k ∈ Finset.range M, a k < 1 := (ha_sum_le M).trans_lt (by norm_num)
    refine (prod_one_add_le_inv_one_sub (fun k ↦ pow_nonneg (by norm_num) _) M hS).trans ?_
    exact (by rw [inv_le_inv₀ (sub_pos.mpr hS) (by norm_num)]; linarith [ha_sum_le M] :
      (1 - ∑ k ∈ Finset.range M, a k)⁻¹ ≤ (1 - 1 / 16384)⁻¹).trans_eq (by norm_num)
  have htend : Tendsto (fun M : ℕ ↦ (2 : ℝ) * ∏ n ∈ Finset.range (M + 3), f n)
      atTop (𝓝 ((2 : ℝ) * ∏' n : ℕ, f n)) :=
    (tendsto_productET_range hπ (by norm_num : (1 : ℝ) < 2)).comp (tendsto_add_atTop_nat 3)
  exact ⟨by linarith [le_of_tendsto htend (Eventually.of_forall hprod_le)],
    by linarith [ge_of_tendsto htend (Eventually.of_forall hprod_ge)]⟩

end UniformAndSimpleApprox

/-! ### Composite-modulus structural obstructions -/

section CompositeObstructions

variable {I : Type*}

/-- Prime-power intersection decomposition `H_m = ⋂ p ∈ m.primeFactors, H_{p^{v_p(m)}}`
for every `1 ≤ m`. -/
theorem Hm_eq_biInter_primeFactors (I : Type*) {m : ℕ} (hm : 1 ≤ m) :
    Hm I m = ⋂ p ∈ m.primeFactors, Hm I (p ^ m.factorization p) := by
  ext x; simp only [mem_Hm, Set.mem_iInter]
  refine ⟨fun h p _ ↦ (Nat.ordProj_dvd m p).trans h, fun h ↦
    (Nat.factorization_le_iff_dvd (by omega) (multinomialCoeff_pos x).ne').mp fun p ↦ ?_⟩
  by_cases hp : p ∈ m.primeFactors
  · exact ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization
      (multinomialCoeff_pos x).ne').mp (h p hp)
  · rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hp; rw [hp]; positivity

/-- Every axis state `t • ε^i` has multinomial coefficient `c(t • ε^i) = 1`. -/
lemma multinomialCoeff_nsmul_unitVec (I : Type*) (t : ℕ) (i : I) :
    multinomialCoeff (t • unitVec i) = 1 := by
  classical
  rcases eq_or_ne t 0 with rfl | ht; · simp
  have hs : (t • unitVec i).support = {i} := by
    ext j; by_cases h : i = j <;> simp [h, ht, eq_comm]
  have hspec := multinomialCoeff_spec (t • unitVec i)
  rw [hs, Finset.prod_singleton, monWeight_nsmul, monWeight_unitVec, mul_one, Finsupp.smul_apply,
    smul_eq_mul, unitVec_apply, ite_eq_left rfl, mul_one] at hspec
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos t) (by simpa using hspec)

/-- For `2 ≤ m`, every axis state `t • ε^i` lies outside `H_m`. -/
lemma nsmul_unitVec_notMem_Hm (I : Type*) {m : ℕ} (hm : 2 ≤ m) (t : ℕ) (i : I) :
    t • unitVec i ∉ Hm I m := by
  rw [mem_Hm, multinomialCoeff_nsmul_unitVec]
  exact Nat.not_dvd_of_pos_of_lt Nat.one_pos (by omega)

/-- Witness `(4, 2)` at `m = 6`: `c(4, 2) = 15`, so `(4, 2) ∈ H_3`,
`(4, 2) ∉ H_2`, and `(4, 2) ∉ H_6`. -/
lemma composite_witness_four_two :
    let x : Fin 2 →₀ ℕ := 4 • unitVec 0 + 2 • unitVec 1
    multinomialCoeff x = 15 ∧ x ∈ Hm (Fin 2) 3 ∧ x ∉ Hm (Fin 2) 2 ∧ x ∉ Hm (Fin 2) 6 := by
  dsimp only; set x : Fin 2 →₀ ℕ := 4 • unitVec 0 + 2 • unitVec 1
  have hspec := multinomialCoeff_spec x
  rw [show ∏ i ∈ x.support, Nat.factorial (x i) = Nat.factorial 4 * Nat.factorial 2 by
    rw [Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
      rw [Finsupp.notMem_support_iff.mp hi, Nat.factorial_zero], Fin.prod_univ_two]; simp [x],
    show monWeight x = 6 by simp [x]] at hspec; norm_num [Nat.factorial] at hspec
  have hc : multinomialCoeff x = 15 := by omega
  exact ⟨hc, by simp [mem_Hm, hc], by simp [mem_Hm, hc], by simp [mem_Hm, hc]⟩

private noncomputable def vec3 (a b c : ℕ) : Fin 3 →₀ ℕ :=
  a • unitVec 0 + b • unitVec 1 + c • unitVec 2
private lemma vec3_apply (a b c : ℕ) (i : Fin 3) : vec3 a b c i = if i = 0 then a else
    if i = 1 then b else c := by fin_cases i <;> simp [vec3, unitVec_apply]
private def mc3n (a b c : ℕ) : ℕ :=
  Nat.factorial (a + b + c) / (Nat.factorial a * Nat.factorial b * Nat.factorial c)
private lemma mc3 (a b c : ℕ) : multinomialCoeff (vec3 a b c) = mc3n a b c := by
  have hspec := multinomialCoeff_spec (vec3 a b c)
  rw [show ∏ i ∈ (vec3 a b c).support, Nat.factorial (vec3 a b c i) =
      Nat.factorial a * Nat.factorial b * Nat.factorial c by
    rw [Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
      rw [Finsupp.notMem_support_iff.mp hi, Nat.factorial_zero], Fin.prod_univ_three,
      vec3_apply, vec3_apply, vec3_apply]; simp [mul_assoc],
    show monWeight (vec3 a b c) = a + b + c by simp [vec3]] at hspec
  rw [mc3n, ← hspec, Nat.mul_div_cancel_left _ (by positivity)]
private noncomputable def av6 (a b c : ℕ) : ℕ := avoidingCount (Hm (Fin 3) 6) (vec3 a b c)
private def av6n : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | s + 1, a, b, c => (if a ≠ 0 ∧ ¬ 6 ∣ mc3n (a - 1) b c then av6n s (a - 1) b c else 0) +
      (if b ≠ 0 ∧ ¬ 6 ∣ mc3n a (b - 1) c then av6n s a (b - 1) c else 0) +
      (if c ≠ 0 ∧ ¬ 6 ∣ mc3n a b (c - 1) then av6n s a b (c - 1) else 0)
private lemma av6_step {a b c : ℕ} (h : 0 < a + b + c) : av6 a b c =
    (if a ≠ 0 ∧ ¬ 6 ∣ multinomialCoeff (vec3 (a - 1) b c) then av6 (a - 1) b c else 0) +
    (if b ≠ 0 ∧ ¬ 6 ∣ multinomialCoeff (vec3 a (b - 1) c) then av6 a (b - 1) c else 0) +
    (if c ≠ 0 ∧ ¬ 6 ∣ multinomialCoeff (vec3 a b (c - 1)) then av6 a b (c - 1) else 0) := by
  classical
  have hne : vec3 a b c ≠ 0 := fun hz ↦ by
    have hwt := congrArg monWeight hz; simp only [vec3, monWeight_add, monWeight_nsmul,
      monWeight_unitVec, mul_one, monWeight_zero] at hwt; omega
  have hs (k : Fin 3) : vec3 a b c - unitVec k = if k = 0 then vec3 (a - 1) b c else
      if k = 1 then vec3 a (b - 1) c else vec3 a b (c - 1) := by
    fin_cases k <;> ext i <;> fin_cases i <;> simp [vec3_apply, unitVec_apply]
  rw [av6, avoidingCount_eq_sum_sub (Hm (Fin 3) 6) hne, Finset.sum_filter, show ∀ f : Fin 3 → ℕ,
      (∑ i ∈ (vec3 a b c).support, f i) = ∑ i : Fin 3, if i ∈ (vec3 a b c).support then f i
      else 0 from fun _ ↦ by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter], Fin.sum_univ_three]
  simp only [Finsupp.mem_support_iff, ne_eq, vec3_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq,
    hs 0, hs 1, hs 2, mem_Hm, av6, ite_and]
private lemma av6_eq_av6n : ∀ s a b c, a + b + c = s → av6 a b c = av6n s a b c
  | 0, a, b, c, h => by
    obtain ⟨rfl, rfl, rfl⟩ : a = 0 ∧ b = 0 ∧ c = 0 := by omega
    rw [av6, show vec3 0 0 0 = 0 by simp [vec3], avoidingCount_zero]; rfl
  | s + 1, a, b, c, h => by
    rw [av6_step (by omega), av6n]; simp only [mc3]; refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
      ?_ ?_) ?_ <;> (split_ifs with hc; exacts [av6_eq_av6n s _ _ _ (by omega), rfl])

/-- Unreachable stopping-state witness `(2, 2, 1) ∈ H_6` on `Fin 3` (`m_{H_6}(2, 2, 1) = 0`,
Example 2 / `\label{prop:composite}`). -/
lemma composite_witness_fin3_unreachable :
    let x : Fin 3 →₀ ℕ := 2 • unitVec 0 + 2 • unitVec 1 + 1 • unitVec 2
    multinomialCoeff x = 30 ∧ x ∈ Hm (Fin 3) 6 ∧ avoidingCount (Hm (Fin 3) 6) x = 0 := by
  change multinomialCoeff (vec3 2 2 1) = 30 ∧ vec3 2 2 1 ∈ Hm (Fin 3) 6 ∧ av6 2 2 1 = 0
  have hc : multinomialCoeff (vec3 2 2 1) = 30 := by rw [mc3]; decide
  exact ⟨hc, by simp [mem_Hm, hc], by rw [av6_eq_av6n 5 2 2 1 rfl]; decide⟩

/-- Varying group-size witnesses `(3, 2, 1)` and `(4, 1, 1)` in `H_6` on `Fin 3`
(`m_{H_6} = 12` vs `18`, i.e., group sizes `2 ≠ 3`; Example 2 / `\label{prop:composite}`). -/
lemma composite_witness_fin3_group_sizes :
    let x321 : Fin 3 →₀ ℕ := 3 • unitVec 0 + 2 • unitVec 1 + 1 • unitVec 2
    let x411 : Fin 3 →₀ ℕ := 4 • unitVec 0 + 1 • unitVec 1 + 1 • unitVec 2
    (multinomialCoeff x321 = 60 ∧ x321 ∈ Hm (Fin 3) 6 ∧ avoidingCount (Hm (Fin 3) 6) x321 = 12) ∧
    (multinomialCoeff x411 = 30 ∧ x411 ∈ Hm (Fin 3) 6 ∧
      avoidingCount (Hm (Fin 3) 6) x411 = 18) := by
  change (multinomialCoeff (vec3 3 2 1) = 60 ∧ vec3 3 2 1 ∈ Hm (Fin 3) 6 ∧ av6 3 2 1 = 12) ∧
    (multinomialCoeff (vec3 4 1 1) = 30 ∧ vec3 4 1 1 ∈ Hm (Fin 3) 6 ∧ av6 4 1 1 = 18)
  have hc1 : multinomialCoeff (vec3 3 2 1) = 60 := by rw [mc3]; decide
  have hc2 : multinomialCoeff (vec3 4 1 1) = 30 := by rw [mc3]; decide
  exact ⟨⟨hc1, by simp [mem_Hm, hc1], by rw [av6_eq_av6n 6 3 2 1 rfl]; decide⟩,
    ⟨hc2, by simp [mem_Hm, hc2], by rw [av6_eq_av6n 6 4 1 1 rfl]; decide⟩⟩

/-- Non-uniformity of `O(m)`: for every `m ≥ 2`,
`expectedHittingTime m π` cannot be bounded uniformly over non-degenerate distributions `π`. -/
theorem expectedHittingTime_unbounded [Countable I] [Nontrivial I] [MeasurableSpace I]
    [DiscreteMeasurableSpace I] {m : ℕ} (hm : 2 ≤ m) (M : ℝ) :
    ∃ π : PMF I, IsNonDegenerate π ∧ M ≤ expectedHittingTime m π := by
  classical
  obtain ⟨i₀, i₁, hne⟩ := exists_pair_ne I
  set k : ℕ := Nat.ceil (max M 0) * 2 + 2; set ε : ℝ := (2 * (k : ℝ))⁻¹
  have hMk : M ≤ (k : ℝ) / 2 := by
    have := (le_max_left M 0).trans (Nat.le_ceil (max M 0)); dsimp [k]; push_cast; linarith
  have hε_lt : ε < 2⁻¹ := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
    dsimp [ε]; rw [inv_lt_inv₀ (by positivity) (by norm_num)]; linarith
  let a : ℝ≥0 := ⟨1 - ε, by linarith⟩; let b : ℝ≥0 := ⟨ε, by positivity⟩
  let π : PMF I := (PMF.pure i₀).mix
    (NNReal.coe_injective (by change (1 - ε) + ε = 1; ring) : a + b = 1) (PMF.pure i₁)
  have hπ : IsNonDegenerate π := (isNonDegenerate_def π).mpr fun i ↦ by
    dsimp only [π]; rw [PMF.mix_apply, PMF.pure_apply, PMF.pure_apply]
    rcases eq_or_ne i i₀ with rfl | h0
    · simp only [↓reduceIte, hne, mul_one, mul_zero, add_zero, ENNReal.coe_lt_one_iff,
        ← NNReal.coe_lt_coe]; change (1 - ε : ℝ) < 1; linarith [show (0 : ℝ) < ε by positivity]
    · rcases eq_or_ne i i₁ with rfl | h1
      · simp only [h0, ↓reduceIte, mul_zero, zero_add, mul_one, ENNReal.coe_lt_one_iff,
          ← NNReal.coe_lt_coe]; change ε < 1; linarith
      · simp [h0, h1]
  let cyl := wordCylinder (List.replicate k i₀)
  have hsub : cyl ⊆ {ω : ℕ → I | (k : WithTop ℕ) < hittingTime (Hm I m) ω} := fun ω hω ↦ by
    rw [Set.mem_ofPred_eq, ← not_le, hittingTime_le_coe_iff]; push Not; intro r hr
    have hrk := (Finset.mem_Icc.mp hr).2
    have htake : (prefixWord k ω).take r = prefixWord r ω := List.ext_getElem (by simp [hrk])
      fun _ _ _ ↦ by simp only [List.getElem_take, prefixWord_def, List.getElem_ofFn]
    rw [← wordCounts_prefixWord, show prefixWord r ω = List.replicate r i₀ by
      rw [← htake, (mem_wordCylinder_iff_prefixWord_eq List.length_replicate ω).mp hω,
        List.take_replicate, min_eq_left hrk], wordCounts_replicate']
    exact nsmul_unitVec_notMem_Hm I hm r i₀
  have hπ_i₀ : π i₀ = ENNReal.ofReal (1 - ε) := by
    dsimp only [π]; rw [PMF.mix_apply, PMF.pure_apply, PMF.pure_apply]
    simp only [↓reduceIte, hne, mul_one, mul_zero, add_zero]
    exact (ENNReal.ofReal_eq_coe_nnreal (by linarith)).symm
  have hbern : (2⁻¹ : ℝ) ≤ (1 - ε) ^ k := by
    have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -ε) k
    have hke : (k : ℝ) * ε = 2⁻¹ := by
      have : (k : ℝ) ≠ 0 := by positivity
      dsimp [ε]; field_simp
    rw [show 1 + -ε = 1 - ε by ring, show 1 + (k : ℝ) * -ε = 1 - (k : ℝ) * ε by ring, hke] at h
    linarith
  have hlint : (k : ℝ≥0∞) * sourceMeasure π cyl ≤
      ∫⁻ ω, ENat.toENNReal (hittingTime (Hm I m) ω) ∂(sourceMeasure π) :=
    ((setLIntegral_const cyl k).symm.trans_le (setLIntegral_mono' (measurableSet_wordCylinder _)
      fun ω hω ↦ (ENat.toENNReal_coe k).symm.trans_le
        (ENat.toENNReal_mono (hsub hω).le))).trans (setLIntegral_le_lintegral cyl _)
  have hle := ENNReal.toReal_mono (hittingTime_Hm_lintegral_ne_top (by omega) hπ) hlint
  rw [← expectedHittingTime_def, show sourceMeasure π cyl = ENNReal.ofReal ((1 - ε) ^ k) from by
      dsimp only [cyl]; rw [sourceMeasure_wordCylinder, wordCounts_replicate', pmfMonomial_nsmul,
        pmfMonomial_unitVec, hπ_i₀, ENNReal.ofReal_pow (by linarith)],
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k),
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg (by linarith) k))] at hle
  exact ⟨π, hπ, hMk.trans ((show (k : ℝ) / 2 = k * 2⁻¹ by ring).trans_le
    ((mul_le_mul_of_nonneg_left hbern (Nat.cast_nonneg k)).trans hle))⟩

/-- **Composite-modulus structural obstructions**:
1. `H_m = ⋂ p ∈ m.primeFactors, H_{p^{v_p(m)}}` for `1 ≤ m`.
2. `(4, 2) ∈ H_3 \ H_2` lies outside `H_6`, while all axis states `t • ε^i` lie outside `H_m`
   for `2 ≤ m`.
3. On `Fin 3` at `m = 6`, `(2, 2, 1) ∈ H_6` is unreachable (`m_{H_6} = 0`), while `(3, 2, 1)` and
   `(4, 1, 1)` have distinct positive avoiding group sizes (`12 / 6 = 2 ≠ 3 = 18 / 6`).
4. For every `m ≥ 2`, `E[T(H_m)]` is unbounded over non-degenerate distributions `π`. -/
theorem prop_composite [Countable I] [Nontrivial I] [MeasurableSpace I]
    [DiscreteMeasurableSpace I] {m : ℕ} (hm : 2 ≤ m) :
    (Hm I m = ⋂ p ∈ m.primeFactors, Hm I (p ^ m.factorization p)) ∧
    (∀ (t : ℕ) (i : I), t • unitVec i ∉ Hm I m) ∧
    (∃ x : Fin 2 →₀ ℕ, x ∈ Hm (Fin 2) 3 ∧ x ∉ Hm (Fin 2) 2 ∧ x ∉ Hm (Fin 2) 6) ∧
    (∃ u v w : Fin 3 →₀ ℕ,
      u ∈ Hm (Fin 3) 6 ∧ avoidingCount (Hm (Fin 3) 6) u = 0 ∧
      v ∈ Hm (Fin 3) 6 ∧ 0 < avoidingCount (Hm (Fin 3) 6) v ∧
      w ∈ Hm (Fin 3) 6 ∧ 0 < avoidingCount (Hm (Fin 3) 6) w ∧
      avoidingCount (Hm (Fin 3) 6) v / 6 ≠ avoidingCount (Hm (Fin 3) 6) w / 6) ∧
    (∀ M : ℝ, ∃ π : PMF I, IsNonDegenerate π ∧ M ≤ expectedHittingTime m π) := by
  refine ⟨Hm_eq_biInter_primeFactors I (by omega), nsmul_unitVec_notMem_Hm I hm, ?_, ?_,
    expectedHittingTime_unbounded hm⟩
  · obtain ⟨_, h3, h2, h6⟩ := composite_witness_four_two; exact ⟨_, h3, h2, h6⟩
  · obtain ⟨hu_mem, hu_av⟩ := composite_witness_fin3_unreachable.2
    obtain ⟨⟨_, hv_mem, hv_av⟩, ⟨_, hw_mem, hw_av⟩⟩ := composite_witness_fin3_group_sizes
    exact ⟨_, _, _, hu_mem, hu_av, hv_mem, by omega, hw_mem, by omega, by omega⟩

end CompositeObstructions

end Papers.arxiv_2608_20234
