module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phil Howlett, Brendan K Beare, "The natural
   components of an autoregressive time series on Banach space", arXiv:2609.17960,
   https://arxiv.org/abs/2609.17960. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17960.ResolventRepresentation
public import PaperLib.Analysis.Spectral.AlgebraicCore
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Weighted Difference Operators, Propagating Operators, and Cumulation Identities

Subexponential two-sided time series on complex Banach spaces, forward and backward weighted
difference operators $\Delta_\zeta$ and $\nabla_\zeta$ together with their inverse power series
$\Delta_\zeta^{-k}$ and $\nabla_\zeta^{-k}$, one-sided innovation truncations
$\varepsilon_{\zeta, t_0^+}$ and $\varepsilon_{\zeta, t_0^-}$, the propagating operators $G_0$,
$G_\infty$, and $H_\zeta$ with their spectral and subspace-invariance properties, and the
series-rearrangement identities expressing particular cumulation series in terms of inverse
weighted differences (Section 4 and Appendix A of Howlett and Beare, `arXiv:2609.17960`).

## Main declarations

* Subexponential series: `Papers.arxiv_2609_17960.IsSubexponentialSeries`,
  `Papers.arxiv_2609_17960.IsSubexponentialSeries.map_clm`,
  `Papers.arxiv_2609_17960.IsSubexponentialSeries.summable_norm_mul_pow_sub`, and
  `Papers.arxiv_2609_17960.IsSubexponentialSeries.summable_norm_mul_pow_add`.
* Weighted differences and inverse powers: `Papers.arxiv_2609_17960.fwdWeightedDiff`,
  `Papers.arxiv_2609_17960.bwdWeightedDiff`,
  `Papers.arxiv_2609_17960.invBwdWeightedDiff`,
  `Papers.arxiv_2609_17960.invFwdWeightedDiff`,
  `Papers.arxiv_2609_17960.summable_invBwdWeightedDiff`,
  `Papers.arxiv_2609_17960.summable_invFwdWeightedDiff`,
  `Papers.arxiv_2609_17960.bwdWeightedDiff_invBwdWeightedDiff_succ`, and
  `Papers.arxiv_2609_17960.fwdWeightedDiff_invFwdWeightedDiff_succ`.
* Truncated innovations: `Papers.arxiv_2609_17960.truncInnovationPos`,
  `Papers.arxiv_2609_17960.truncInnovationNeg`,
  `Papers.arxiv_2609_17960.invBwdWeightedDiff_truncInnovationPos_eq_zero_of_lt`, and
  `Papers.arxiv_2609_17960.invFwdWeightedDiff_truncInnovationNeg_eq_zero_of_gt`.
* Propagating operators: `Papers.arxiv_2609_17960.propagatorZero`,
  `Papers.arxiv_2609_17960.propagatorInfty`,
  `Papers.arxiv_2609_17960.propagatorFinite`,
  `Papers.arxiv_2609_17960.isUnit_propagatorFinite`,
  `Papers.arxiv_2609_17960.isQuasinilpotent_propagatorZero`,
  `Papers.arxiv_2609_17960.isQuasinilpotent_propagatorInfty`,
  `Papers.arxiv_2609_17960.mapsTo_propagatorZero_range_projX`,
  `Papers.arxiv_2609_17960.mapsTo_propagatorInfty_range_projXInfty`, and
  `Papers.arxiv_2609_17960.mapsTo_propagatorFinite_range_projX`.
* Cumulation series identities:
  `Papers.arxiv_2609_17960.particularCumulation_eq_invBwdWeightedDiff_gt_one`,
  `Papers.arxiv_2609_17960.particularCumulation_eq_invFwdWeightedDiff_lt_one`,
  `Papers.arxiv_2609_17960.particularCumulation_eq_invBwdWeightedDiff_unit_pos`, and
  `Papers.arxiv_2609_17960.particularCumulation_eq_invFwdWeightedDiff_unit_neg`.
-/

@[expose] public section

open Complex Set Metric Filter Topology
open scoped Real NNReal ENNReal Topology

namespace Papers.arxiv_2609_17960

/-! ### 1. Subexponential two-sided time series -/

section Subexponential

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- A two-sided sequence $x : \mathbb{Z} \to E$ is *subexponential* if
$\sum_{t \in \mathbb{Z}} \|x_t\| r^{|t|} < \infty$ for every $r \in (0, 1)$. -/
def IsSubexponentialSeries (x : ℤ → E) : Prop :=
  ∀ r ∈ Set.Ioo (0 : ℝ) 1, Summable (fun t : ℤ => ‖x t‖ * r ^ t.natAbs)

theorem isSubexponentialSeries_def {x : ℤ → E} :
    IsSubexponentialSeries x ↔
      ∀ r ∈ Set.Ioo (0 : ℝ) 1, Summable (fun t : ℤ => ‖x t‖ * r ^ t.natAbs) := Iff.rfl

@[grind =]
theorem isSubexponentialSeries_iff {x : ℤ → E} :
    IsSubexponentialSeries x ↔
      ∀ r ∈ Set.Ioo (0 : ℝ) 1, Summable (fun t : ℤ => ‖x t‖ * r ^ t.natAbs) := Iff.rfl

theorem isSubexponentialSeries_zero : IsSubexponentialSeries (0 : ℤ → E) :=
  fun _ _ => by simp [summable_zero]

theorem IsSubexponentialSeries.add {x y : ℤ → E}
    (hx : IsSubexponentialSeries x) (hy : IsSubexponentialSeries y) :
    IsSubexponentialSeries (fun t => x t + y t) := by
  intro r hr
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr.1.le _))
    (fun t => ?_) ((hx r hr).add (hy r hr))
  calc ‖x t + y t‖ * r ^ t.natAbs ≤ (‖x t‖ + ‖y t‖) * r ^ t.natAbs :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hr.1.le _)
    _ = ‖x t‖ * r ^ t.natAbs + ‖y t‖ * r ^ t.natAbs := add_mul _ _ _

theorem IsSubexponentialSeries.neg {x : ℤ → E} (hx : IsSubexponentialSeries x) :
    IsSubexponentialSeries (fun t => -x t) := fun r hr => by simpa only [norm_neg] using hx r hr

theorem IsSubexponentialSeries.sub {x y : ℤ → E}
    (hx : IsSubexponentialSeries x) (hy : IsSubexponentialSeries y) :
    IsSubexponentialSeries (fun t => x t - y t) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem IsSubexponentialSeries.smul [NormedSpace ℂ E] {x : ℤ → E}
    (hx : IsSubexponentialSeries x) (c : ℂ) :
    IsSubexponentialSeries (fun t => c • x t) := fun r hr =>
  ((hx r hr).mul_left ‖c‖).congr fun t => by rw [norm_smul, mul_assoc]

theorem IsSubexponentialSeries.map_clm [NormedSpace ℂ E] [NormedSpace ℂ F]
    {x : ℤ → E} (hx : IsSubexponentialSeries x) (T : E →L[ℂ] F) :
    IsSubexponentialSeries (fun t => T (x t)) := by
  intro r hr
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr.1.le _))
    (fun t => ?_) ((hx r hr).mul_left ‖T‖)
  calc ‖T (x t)‖ * r ^ t.natAbs ≤ (‖T‖ * ‖x t‖) * r ^ t.natAbs :=
        mul_le_mul_of_nonneg_right (T.le_opNorm _) (pow_nonneg hr.1.le _)
    _ = ‖T‖ * (‖x t‖ * r ^ t.natAbs) := mul_assoc _ _ _

theorem IsSubexponentialSeries.shift_add {x : ℤ → E}
    (hx : IsSubexponentialSeries x) (s : ℤ) :
    IsSubexponentialSeries (fun t => x (t + s)) := by
  intro r hr
  have hcomp : Summable (fun t : ℤ => ‖x (t + s)‖ * r ^ (t + s).natAbs) :=
    (hx r hr).comp_injective (add_left_injective s)
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr.1.le _))
    (fun t => ?_) (hcomp.mul_left (r⁻¹ ^ s.natAbs))
  have hpow : r ^ t.natAbs ≤ r⁻¹ ^ s.natAbs * r ^ (t + s).natAbs := by
    calc r ^ t.natAbs = r⁻¹ ^ s.natAbs * r ^ (t.natAbs + s.natAbs) := by
          rw [pow_add, mul_left_comm (r⁻¹ ^ s.natAbs), ← mul_pow,
            inv_mul_cancel₀ hr.1.ne', one_pow, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hr.1.le hr.2.le (Int.natAbs_add_le t s))
            (pow_nonneg (inv_nonneg.mpr hr.1.le) _)
  calc ‖x (t + s)‖ * r ^ t.natAbs
      ≤ ‖x (t + s)‖ * (r⁻¹ ^ s.natAbs * r ^ (t + s).natAbs) :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = r⁻¹ ^ s.natAbs * (‖x (t + s)‖ * r ^ (t + s).natAbs) := by ring

theorem IsSubexponentialSeries.shift_sub {x : ℤ → E}
    (hx : IsSubexponentialSeries x) (s : ℤ) :
    IsSubexponentialSeries (fun t => x (t - s)) := by
  simpa only [sub_eq_add_neg] using hx.shift_add (-s)

/-- One-sided backward geometric-weighted summability for a subexponential series. -/
theorem IsSubexponentialSeries.summable_norm_mul_pow_sub {x : ℤ → E}
    (hx : IsSubexponentialSeries x) (t : ℤ) {ρ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun l : ℕ => ‖x (t - l)‖ * ρ ^ l) := by
  let r : ℝ := (ρ + 1) / 2
  have hr : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [r]; linarith [hρ.1], by dsimp [r]; linarith [hρ.2]⟩
  have hρr : ρ ≤ r := by dsimp [r]; linarith [hρ.2]
  have hinj : Function.Injective (fun l : ℕ => t - (l : ℤ)) :=
    fun a b hab => by dsimp at hab; exact Nat.cast_injective (sub_right_injective hab)
  have hcomp := (hx r hr).comp_injective hinj
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hρ.1 _))
    (fun l => ?_) (hcomp.mul_left (r⁻¹ ^ t.natAbs))
  have hle_abs : (t - (l : ℤ)).natAbs ≤ l + t.natAbs := by
    rw [add_comm]; exact Int.natAbs_sub_le t l
  have hpow : ρ ^ l ≤ r⁻¹ ^ t.natAbs * r ^ (t - (l : ℤ)).natAbs := by
    calc ρ ^ l ≤ r ^ l := pow_le_pow_left₀ hρ.1 hρr l
      _ = r⁻¹ ^ t.natAbs * r ^ (l + t.natAbs) := by
        rw [pow_add, mul_left_comm (r⁻¹ ^ t.natAbs), ← mul_pow,
          inv_mul_cancel₀ hr.1.ne', one_pow, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hr.1.le hr.2.le hle_abs)
            (pow_nonneg (inv_nonneg.mpr hr.1.le) _)
  calc ‖x (t - l)‖ * ρ ^ l ≤ ‖x (t - l)‖ * (r⁻¹ ^ t.natAbs * r ^ (t - (l : ℤ)).natAbs) :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = r⁻¹ ^ t.natAbs * (‖x (t - l)‖ * r ^ (t - (l : ℤ)).natAbs) := by ring

/-- One-sided forward geometric-weighted summability for a subexponential series. -/
theorem IsSubexponentialSeries.summable_norm_mul_pow_add {x : ℤ → E}
    (hx : IsSubexponentialSeries x) (t : ℤ) {ρ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun l : ℕ => ‖x (t + l)‖ * ρ ^ l) := by
  let r : ℝ := (ρ + 1) / 2
  have hr : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [r]; linarith [hρ.1], by dsimp [r]; linarith [hρ.2]⟩
  have hρr : ρ ≤ r := by dsimp [r]; linarith [hρ.2]
  have hinj : Function.Injective (fun l : ℕ => t + (l : ℤ)) :=
    fun a b hab => by dsimp at hab; exact Nat.cast_injective (add_right_injective t hab)
  have hcomp := (hx r hr).comp_injective hinj
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hρ.1 _))
    (fun l => ?_) (hcomp.mul_left (r⁻¹ ^ t.natAbs))
  have hle_abs : (t + (l : ℤ)).natAbs ≤ l + t.natAbs := by
    simpa [add_comm] using Int.natAbs_add_le t l
  have hpow : ρ ^ l ≤ r⁻¹ ^ t.natAbs * r ^ (t + (l : ℤ)).natAbs := by
    calc ρ ^ l ≤ r ^ l := pow_le_pow_left₀ hρ.1 hρr l
      _ = r⁻¹ ^ t.natAbs * r ^ (l + t.natAbs) := by
        rw [pow_add, mul_left_comm (r⁻¹ ^ t.natAbs), ← mul_pow,
          inv_mul_cancel₀ hr.1.ne', one_pow, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hr.1.le hr.2.le hle_abs)
            (pow_nonneg (inv_nonneg.mpr hr.1.le) _)
  calc ‖x (t + l)‖ * ρ ^ l ≤ ‖x (t + l)‖ * (r⁻¹ ^ t.natAbs * r ^ (t + (l : ℤ)).natAbs) :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = r⁻¹ ^ t.natAbs * (‖x (t + l)‖ * r ^ (t + (l : ℤ)).natAbs) := by ring

/-- A two-sided series is subexponential if its non-negative and negative halves are
geometrically summable for every $r \in (0, 1)$. -/
theorem isSubexponentialSeries_of_summable_nat {x : ℤ → E}
    (hpos : ∀ r ∈ Set.Ioo (0 : ℝ) 1, Summable (fun n : ℕ => ‖x n‖ * r ^ n))
    (hneg : ∀ r ∈ Set.Ioo (0 : ℝ) 1, Summable (fun n : ℕ => ‖x (-((n : ℤ) + 1))‖ * r ^ (n + 1))) :
    IsSubexponentialSeries x := by
  intro r hr
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨by simpa only [Int.natAbs_natCast] using hpos r hr, ?_⟩
  rw [← summable_nat_add_iff 1]
  refine (hneg r hr).congr fun n => ?_
  have habs : (-((n + 1 : ℕ) : ℤ)).natAbs = n + 1 := by omega
  have hcast : (-((n + 1 : ℕ) : ℤ)) = -((n : ℤ) + 1) := by push_cast; ring
  rw [habs, hcast]

end Subexponential

/-! ### 2. Private analytic and combinatorial summation helpers -/

section Helpers

private lemma hasSum_choose_mul_pow_real (a : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ => (Nat.choose (a + n) n : ℝ) * r ^ n) (1 / (1 - r) ^ (a + 1)) := by
  have hfps := Real.one_div_sub_pow_hasFPowerSeriesOnBall_zero a (r := 1) one_ne_zero
  have hr' : r ∈ Metric.eball (0 : ℝ) ‖(1 : ℝ)‖ₑ := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      abs_of_pos zero_lt_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    simpa [abs_of_nonneg hr0] using hr1
  have hsum := hfps.hasSum hr'
  simp only [zero_add] at hsum
  refine hsum.congr_fun fun n => ?_
  simp only [FormalMultilinearSeries.ofScalars, one_pow, inv_one, one_mul,
    smul_apply, ContinuousMultilinearMap.mkPiAlgebraFin_apply,
    List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [Nat.choose_symm_add]

private lemma summable_choose_mul_pow_real (a : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => (Nat.choose (a + n) n : ℝ) * r ^ n) :=
  (hasSum_choose_mul_pow_real a hr0 hr1).summable

private lemma tsum_choose_mul_pow_real_eq (a : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' n : ℕ, (Nat.choose (a + n) n : ℝ) * r ^ n = 1 / (1 - r) ^ (a + 1) :=
  (hasSum_choose_mul_pow_real a hr0 hr1).tsum_eq

private lemma summable_mul_of_nonneg {f g : ℕ → ℝ}
    (hf0 : ∀ n, 0 ≤ f n) (hg0 : ∀ n, 0 ≤ g n) (hf : Summable f) (hg : Summable g) :
    Summable (fun n => f n * g n) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hf0 n) (hg0 n)) (fun n => ?_)
    (hg.mul_left (∑' m, f m))
  exact mul_le_mul_of_nonneg_right (hf.le_tsum n (fun m _ => hf0 m)) (hg0 n)

private lemma tsum_mul_le_tsum_mul_tsum_of_nonneg {f g : ℕ → ℝ}
    (hf0 : ∀ n, 0 ≤ f n) (hg0 : ∀ n, 0 ≤ g n) (hf : Summable f) (hg : Summable g) :
    ∑' n, f n * g n ≤ (∑' n, f n) * (∑' n, g n) := by
  have hprod := summable_mul_of_nonneg hf0 hg0 hf hg
  calc ∑' n, f n * g n ≤ ∑' n, (∑' m, f m) * g n :=
        hprod.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_right
          (hf.le_tsum n (fun m _ => hf0 m)) (hg0 n)) (hg.mul_left (∑' m, f m))
    _ = (∑' m, f m) * (∑' n, g n) := tsum_mul_left

private lemma summable_norm_mul_pow_succ_of_tendsto_rpow_zero {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → E}
    (hf : Tendsto (fun k : ℕ => ‖f k‖ ^ ((1 : ℝ) / ((k : ℝ) + 1))) atTop (𝓝 0))
    {R : ℝ} (hR : 0 ≤ R) :
    Summable (fun k : ℕ => ‖f k‖ * R ^ (k + 1)) := by
  let M : ℝ := max R 1
  have hM : 0 < M := by positivity
  let ε : ℝ := (2 * M)⁻¹
  have hε : 0 < ε := by positivity
  have hev := (Metric.tendsto_atTop.mp hf) ε hε
  obtain ⟨N, hN⟩ := hev
  have hgeom : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (add_left_injective 1)
  rw [← summable_nat_add_iff N] at hgeom ⊢
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hgeom
  have hk := hN (k + N) (Nat.le_add_left N k)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at hk
  have hk_pos : (0 : ℝ) < ((k + N : ℕ) : ℝ) + 1 := by positivity
  have hfk_le : ‖f (k + N)‖ ≤ ε ^ (k + N + 1) := by
    calc ‖f (k + N)‖ = (‖f (k + N)‖ ^ ((1 : ℝ) / (((k + N : ℕ) : ℝ) + 1))) ^
          (((k + N : ℕ) : ℝ) + 1) := by
          rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hk_pos.ne', Real.rpow_one]
      _ ≤ ε ^ (((k + N : ℕ) : ℝ) + 1) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hk.le hk_pos.le
      _ = ε ^ (k + N + 1) := by
        have hcast_exp : ((k + N + 1 : ℕ) : ℝ) = ((k + N : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [← hcast_exp, Real.rpow_natCast]
  calc ‖f (k + N)‖ * R ^ (k + N + 1)
      ≤ ε ^ (k + N + 1) * M ^ (k + N + 1) :=
        mul_le_mul hfk_le (pow_le_pow_left₀ hR (le_max_left R 1) _) (pow_nonneg hR _)
          (pow_nonneg hε.le _)
    _ = (ε * M) ^ (k + N + 1) := (mul_pow ε M _).symm
    _ = (1 / 2 : ℝ) ^ (k + N + 1) := by congr 1; dsimp [ε]; field_simp [hM.ne']

private lemma sum_range_choose_add_left (l n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), Nat.choose (l + j) j = Nat.choose (l + 1 + n) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show l + 1 + (n + 1) = (l + 1 + n) + 1 by omega,
      Nat.choose_succ_succ, show l + (n + 1) = l + 1 + n by omega, add_comm]

end Helpers

/-! ### 3. Weighted difference operators and inverse powers -/

section WeightedDifferences

variable {Y : Type*}

/-- Forward weighted difference operator
$(\Delta_\zeta \varepsilon)_t = \zeta \varepsilon_{t+1} - \varepsilon_t$. -/
def fwdWeightedDiff [AddCommGroup Y] [Module ℂ Y] (ζ : ℂ) (ε : ℤ → Y) (t : ℤ) : Y :=
  ζ • ε (t + 1) - ε t

theorem fwdWeightedDiff_def [AddCommGroup Y] [Module ℂ Y] (ζ : ℂ) (ε : ℤ → Y) (t : ℤ) :
    fwdWeightedDiff ζ ε t = ζ • ε (t + 1) - ε t := rfl

/-- Backward weighted difference operator
$(\nabla_\zeta \varepsilon)_t = \zeta \varepsilon_t - \varepsilon_{t-1}$. -/
def bwdWeightedDiff [AddCommGroup Y] [Module ℂ Y] (ζ : ℂ) (ε : ℤ → Y) (t : ℤ) : Y :=
  ζ • ε t - ε (t - 1)

theorem bwdWeightedDiff_def [AddCommGroup Y] [Module ℂ Y] (ζ : ℂ) (ε : ℤ → Y) (t : ℤ) :
    bwdWeightedDiff ζ ε t = ζ • ε t - ε (t - 1) := rfl

/-- Negative $k$-th power of the backward weighted difference operator
$(\nabla_\zeta^{-k} \varepsilon)_t = \sum_{\ell=0}^\infty \binom{k-1+\ell}{\ell} \zeta^{-k-\ell}
\varepsilon_{t-\ell}$ for $|\zeta| > 1$ (and on right-truncated series when $|\zeta| = 1$). -/
noncomputable def invBwdWeightedDiff [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (ζ : ℂ) (k : ℕ) (ε : ℤ → Y) (t : ℤ) : Y :=
  ∑' l : ℕ, ((Nat.choose (k - 1 + l) l : ℂ) * ζ ^ (-(k : ℤ) - (l : ℤ))) • ε (t - l)

theorem invBwdWeightedDiff_def [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (ζ : ℂ) (k : ℕ) (ε : ℤ → Y) (t : ℤ) :
    invBwdWeightedDiff ζ k ε t =
      ∑' l : ℕ, ((Nat.choose (k - 1 + l) l : ℂ) * ζ ^ (-(k : ℤ) - (l : ℤ))) • ε (t - l) := rfl

/-- Negative $k$-th power of the forward weighted difference operator
$(\Delta_\zeta^{-k} \varepsilon)_t = (-1)^k \sum_{r=0}^\infty \binom{k-1+r}{r} \zeta^r
\varepsilon_{t+r}$ for $0 < |\zeta| < 1$ (and on left-truncated series when $|\zeta| = 1$). -/
noncomputable def invFwdWeightedDiff [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (ζ : ℂ) (k : ℕ) (ε : ℤ → Y) (t : ℤ) : Y :=
  (-1 : ℂ) ^ k • ∑' r : ℕ, ((Nat.choose (k - 1 + r) r : ℂ) * ζ ^ r) • ε (t + r)

theorem invFwdWeightedDiff_def [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (ζ : ℂ) (k : ℕ) (ε : ℤ → Y) (t : ℤ) :
    invFwdWeightedDiff ζ k ε t =
      (-1 : ℂ) ^ k • ∑' r : ℕ, ((Nat.choose (k - 1 + r) r : ℂ) * ζ ^ r) • ε (t + r) := rfl

section SummabilityAndInversion

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- Absolute summability of the defining series for $\nabla_\zeta^{-k} \varepsilon_t$ when
$|\zeta| > 1$ and $\varepsilon$ is subexponential. -/
theorem summable_invBwdWeightedDiff {ζ : ℂ} (hζ : 1 < ‖ζ‖) (k : ℕ)
    {ε : ℤ → Y} (hε : IsSubexponentialSeries ε) (t : ℤ) :
    Summable (fun l : ℕ =>
      ((Nat.choose (k - 1 + l) l : ℂ) * ζ ^ (-(k : ℤ) - (l : ℤ))) • ε (t - l)) := by
  have hζ_pos : 0 < ‖ζ‖ := zero_lt_one.trans hζ
  have hinv_lt : ‖ζ‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hζ
  let s : ℝ := Real.sqrt (‖ζ‖⁻¹)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (inv_pos.mpr hζ_pos)
  have hs1 : s < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (inv_nonneg.mpr hζ_pos.le) hinv_lt
  have hss : s * s = ‖ζ‖⁻¹ := Real.mul_self_sqrt (inv_nonneg.mpr hζ_pos.le)
  have hbin : Summable (fun l : ℕ => (Nat.choose (k - 1 + l) l : ℝ) * s ^ l) :=
    summable_choose_mul_pow_real (k - 1) hs0.le hs1
  have hsub : Summable (fun l : ℕ => ‖ε (t - l)‖ * s ^ l) :=
    hε.summable_norm_mul_pow_sub t ⟨hs0.le, hs1⟩
  have hprod := (summable_mul_of_nonneg (fun _ => by positivity) (fun _ => by positivity)
    hbin hsub).mul_left (‖ζ‖ ^ (-(k : ℤ)))
  refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => ?_) hprod).of_norm
  rw [norm_smul, norm_mul, Complex.norm_natCast, norm_zpow,
    show -(k : ℤ) - (l : ℤ) = -(k : ℤ) + -(l : ℤ) by ring,
    zpow_add₀ hζ_pos.ne', zpow_neg ‖ζ‖ l, zpow_natCast, ← inv_pow ‖ζ‖ l, ← hss, mul_pow]
  calc (Nat.choose (k - 1 + l) l : ℝ) * (‖ζ‖ ^ (-(k : ℤ)) * (s ^ l * s ^ l)) * ‖ε (t - l)‖
        = ‖ζ‖ ^ (-(k : ℤ)) *
            ((Nat.choose (k - 1 + l) l : ℝ) * s ^ l * (‖ε (t - l)‖ * s ^ l)) := by ring
    _ ≤ _ := le_rfl

/-- Absolute summability of the defining series for $\Delta_\zeta^{-k} \varepsilon_t$ when
$|\zeta| < 1$ and $\varepsilon$ is subexponential. -/
theorem summable_invFwdWeightedDiff {ζ : ℂ} (hζ : ‖ζ‖ < 1) (k : ℕ)
    {ε : ℤ → Y} (hε : IsSubexponentialSeries ε) (t : ℤ) :
    Summable (fun r : ℕ => ((Nat.choose (k - 1 + r) r : ℂ) * ζ ^ r) • ε (t + r)) := by
  let s : ℝ := Real.sqrt ‖ζ‖
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (norm_nonneg _) hζ
  have hss : s * s = ‖ζ‖ := Real.mul_self_sqrt (norm_nonneg _)
  have hbin : Summable (fun r : ℕ => (Nat.choose (k - 1 + r) r : ℝ) * s ^ r) :=
    summable_choose_mul_pow_real (k - 1) hs0 hs1
  have hsub : Summable (fun r : ℕ => ‖ε (t + r)‖ * s ^ r) :=
    hε.summable_norm_mul_pow_add t ⟨hs0, hs1⟩
  have hprod := summable_mul_of_nonneg (fun _ => by positivity) (fun _ => by positivity) hbin hsub
  refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_) hprod).of_norm
  rw [norm_smul, norm_mul, Complex.norm_natCast, norm_pow, ← hss, mul_pow]
  calc (Nat.choose (k - 1 + r) r : ℝ) * (s ^ r * s ^ r) * ‖ε (t + r)‖
        = (Nat.choose (k - 1 + r) r : ℝ) * s ^ r * (‖ε (t + r)‖ * s ^ r) := by ring
    _ ≤ _ := le_rfl

/-- First-order left inversion $\nabla_\zeta (\nabla_\zeta^{-1} \varepsilon)_t = \varepsilon_t$
for $|\zeta| > 1$ and subexponential $\varepsilon$. -/
theorem bwdWeightedDiff_invBwdWeightedDiff_one {ζ : ℂ} (hζ : 1 < ‖ζ‖)
    {ε : ℤ → Y} (hε : IsSubexponentialSeries ε) (t : ℤ) :
    bwdWeightedDiff ζ (invBwdWeightedDiff ζ 1 ε) t = ε t := by
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans hζ).ne'
  have hs_t := summable_invBwdWeightedDiff hζ 1 hε t
  have hs_tm1 := summable_invBwdWeightedDiff hζ 1 hε (t - 1)
  rw [bwdWeightedDiff_def, invBwdWeightedDiff_def, invBwdWeightedDiff_def,
    ← hs_t.tsum_const_smul, (hs_t.const_smul ζ).tsum_eq_zero_add]
  have h0 : ζ • (((Nat.choose (1 - 1 + 0) 0 : ℂ) *
      ζ ^ (-((1 : ℕ) : ℤ) - (0 : ℕ))) • ε (t - (0 : ℕ))) = ε t := by
    simp [zpow_neg, smul_smul, mul_inv_cancel₀ hζ_ne]
  rw [h0, add_sub_assoc, add_eq_left, sub_eq_zero]
  congr 1; ext l
  have hsub : t - ((l + 1 : ℕ) : ℤ) = (t - 1) - (l : ℤ) := by push_cast; ring
  have hexp : -(1 : ℤ) - ((l + 1 : ℕ) : ℤ) = -(1 : ℤ) - (l : ℤ) - 1 := by push_cast; ring
  simp only [Nat.sub_self, zero_add, Nat.choose_self, Nat.cast_one, one_mul, hsub, hexp,
    zpow_sub₀ hζ_ne, zpow_one, div_eq_mul_inv, smul_smul]
  congr 1; field_simp [hζ_ne]

/-- Inductive difference reduction
$\nabla_\zeta (\nabla_\zeta^{-(k+1)} \varepsilon)_t = \nabla_\zeta^{-k} \varepsilon_t$ for
$k \ge 1$, $|\zeta| > 1$, and subexponential $\varepsilon$. -/
theorem bwdWeightedDiff_invBwdWeightedDiff_succ {ζ : ℂ} (hζ : 1 < ‖ζ‖)
    {k : ℕ} (hk : 1 ≤ k) {ε : ℤ → Y} (hε : IsSubexponentialSeries ε) (t : ℤ) :
    bwdWeightedDiff ζ (invBwdWeightedDiff ζ (k + 1) ε) t = invBwdWeightedDiff ζ k ε t := by
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans hζ).ne'
  have hs_t := summable_invBwdWeightedDiff hζ (k + 1) hε t
  have hs_tm1 := summable_invBwdWeightedDiff hζ (k + 1) hε (t - 1)
  have hs_k := summable_invBwdWeightedDiff hζ k hε t
  rw [bwdWeightedDiff_def, invBwdWeightedDiff_def, invBwdWeightedDiff_def, invBwdWeightedDiff_def,
    ← hs_t.tsum_const_smul]
  conv_lhs => rw [(hs_t.const_smul ζ).tsum_eq_zero_add]
  conv_rhs => rw [hs_k.tsum_eq_zero_add]
  have h0_lhs : ζ • (((Nat.choose (k + 1 - 1 + 0) 0 : ℂ) *
      ζ ^ (-((k + 1 : ℕ) : ℤ) - (0 : ℕ))) • ε (t - (0 : ℕ))) =
      ((Nat.choose (k - 1 + 0) 0 : ℂ) *
        ζ ^ (-(k : ℤ) - (0 : ℕ))) • ε (t - (0 : ℕ)) := by
    simp only [Nat.add_sub_cancel, add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
      Nat.cast_zero, sub_zero, smul_smul, Nat.cast_add, Nat.cast_one]
    congr 2
    rw [show -((k : ℤ) + 1) = -(k : ℤ) - 1 by ring, zpow_sub₀ hζ_ne, zpow_one,
      mul_div_cancel₀ _ hζ_ne]
  rw [h0_lhs]
  have h1 : HasSum (fun l : ℕ =>
      ζ • (((Nat.choose (k + 1 - 1 + (l + 1)) (l + 1) : ℂ) *
        ζ ^ (-((k + 1 : ℕ) : ℤ) - ((l + 1 : ℕ) : ℤ))) • ε (t - ((l + 1 : ℕ) : ℤ))) -
      ((Nat.choose (k + 1 - 1 + l) l : ℂ) *
        ζ ^ (-((k + 1 : ℕ) : ℤ) - (l : ℤ))) • ε (t - 1 - (l : ℤ)))
      (∑' l : ℕ, ((Nat.choose (k - 1 + (l + 1)) (l + 1) : ℂ) *
        ζ ^ (-(k : ℤ) - ((l + 1 : ℕ) : ℤ))) • ε (t - ((l + 1 : ℕ) : ℤ))) := by
    have hsum_k1 := (hs_k.comp_injective (add_left_injective 1)).hasSum
    refine hsum_k1.congr_fun fun l => ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hsub : t - 1 - (l : ℤ) = t - (((l + 1 : ℕ)) : ℤ) := by push_cast; ring
    have hexp1 : -(((1 + m + 1 : ℕ) : ℤ)) - ((l + 1 : ℕ) : ℤ) =
        (-1 : ℤ) + (-(((1 + m : ℕ) : ℤ)) - ((l + 1 : ℕ) : ℤ)) := by push_cast; ring
    have hexp2 : -(((1 + m + 1 : ℕ) : ℤ)) - (l : ℤ) =
        -(((1 + m : ℕ) : ℤ)) - ((l + 1 : ℕ) : ℤ) := by push_cast; ring
    have hbinom : (Nat.choose (1 + m + 1 - 1 + (l + 1)) (l + 1) : ℂ) -
        (Nat.choose (1 + m + 1 - 1 + l) l : ℂ) =
        (Nat.choose (1 + m - 1 + (l + 1)) (l + 1) : ℂ) := by
      have hnat : Nat.choose (1 + m + 1 - 1 + (l + 1)) (l + 1) =
          Nat.choose (1 + m - 1 + (l + 1)) (l + 1) + Nat.choose (1 + m + 1 - 1 + l) l := by
        have hid : 1 + m + 1 - 1 + (l + 1) = (1 + m - 1 + (l + 1)) + 1 := by omega
        have hid2 : 1 + m + 1 - 1 + l = 1 + m - 1 + (l + 1) := by omega
        rw [hid, Nat.choose_succ_succ, hid2, add_comm]
      exact sub_eq_of_eq_add (by exact_mod_cast hnat)
    dsimp only [Function.comp_def]
    rw [hsub, smul_smul, hexp1, zpow_add₀ hζ_ne, zpow_neg_one, hexp2, ← sub_smul]
    congr 1
    calc ζ * ((Nat.choose (1 + m + 1 - 1 + (l + 1)) (l + 1) : ℂ) *
          (ζ⁻¹ * ζ ^ (-(((1 + m : ℕ) : ℤ)) - ((l + 1 : ℕ) : ℤ)))) -
        (Nat.choose (1 + m + 1 - 1 + l) l : ℂ) *
          ζ ^ (-(((1 + m : ℕ) : ℤ)) - ((l + 1 : ℕ) : ℤ))
        = (ζ * ζ⁻¹) * ((Nat.choose (1 + m + 1 - 1 + (l + 1)) (l + 1) : ℂ) *
            ζ ^ (-(((1 + m : ℕ) : ℤ)) - ((l + 1 : ℕ) : ℤ))) -
          (Nat.choose (1 + m + 1 - 1 + l) l : ℂ) *
            ζ ^ (-(((1 + m : ℕ) : ℤ)) - ((l + 1 : ℕ) : ℤ)) := by ring
      _ = ((Nat.choose (1 + m + 1 - 1 + (l + 1)) (l + 1) : ℂ) -
            (Nat.choose (1 + m + 1 - 1 + l) l : ℂ)) *
            ζ ^ (-(((1 + m : ℕ) : ℤ)) - ((l + 1 : ℕ) : ℤ)) := by
          rw [mul_inv_cancel₀ hζ_ne, one_mul, sub_mul]
      _ = _ := by rw [hbinom]
  have h2 := (((hs_t.const_smul ζ).comp_injective (add_left_injective 1)).hasSum).sub hs_tm1.hasSum
  have h3 := h1.unique h2
  dsimp only [Function.comp_def] at h3
  rw [h3, add_sub_assoc]

/-- First-order right inversion $\Delta_\zeta (\Delta_\zeta^{-1} \varepsilon)_t = \varepsilon_t$
for $|\zeta| < 1$ and subexponential $\varepsilon$. -/
theorem fwdWeightedDiff_invFwdWeightedDiff_one {ζ : ℂ} (hζ : ‖ζ‖ < 1)
    {ε : ℤ → Y} (hε : IsSubexponentialSeries ε) (t : ℤ) :
    fwdWeightedDiff ζ (invFwdWeightedDiff ζ 1 ε) t = ε t := by
  have hs_tp1 := summable_invFwdWeightedDiff hζ 1 hε (t + 1)
  have hs_t := summable_invFwdWeightedDiff hζ 1 hε t
  rw [fwdWeightedDiff_def, invFwdWeightedDiff_def, invFwdWeightedDiff_def,
    ← hs_tp1.tsum_const_smul, ← hs_t.tsum_const_smul,
    (hs_t.const_smul ((-1 : ℂ) ^ 1)).tsum_eq_zero_add]
  have h0 : (-1 : ℂ) ^ 1 • (((Nat.choose (1 - 1 + 0) 0 : ℂ) * ζ ^ 0) • ε (t + (0 : ℕ))) = -ε t := by
    simp
  rw [h0, sub_add_eq_sub_sub, sub_neg_eq_add, add_comm _ (ε t), add_sub_assoc, add_eq_left,
    sub_eq_zero, ← (hs_tp1.const_smul ((-1 : ℂ) ^ 1)).tsum_const_smul]
  congr 1; funext r
  simp [pow_succ', smul_smul, mul_comm ζ]
  congr 2; ring

/-- Inductive difference reduction
$\Delta_\zeta (\Delta_\zeta^{-(k+1)} \varepsilon)_t = \Delta_\zeta^{-k} \varepsilon_t$ for
$k \ge 1$, $|\zeta| < 1$, and subexponential $\varepsilon$. -/
theorem fwdWeightedDiff_invFwdWeightedDiff_succ {ζ : ℂ} (hζ : ‖ζ‖ < 1)
    {k : ℕ} (hk : 1 ≤ k) {ε : ℤ → Y} (hε : IsSubexponentialSeries ε) (t : ℤ) :
    fwdWeightedDiff ζ (invFwdWeightedDiff ζ (k + 1) ε) t = invFwdWeightedDiff ζ k ε t := by
  have hs_tp1 := summable_invFwdWeightedDiff hζ (k + 1) hε (t + 1)
  have hs_t := summable_invFwdWeightedDiff hζ (k + 1) hε t
  have hs_k := summable_invFwdWeightedDiff hζ k hε t
  rw [fwdWeightedDiff_def, invFwdWeightedDiff_def, invFwdWeightedDiff_def, invFwdWeightedDiff_def,
    ← hs_tp1.tsum_const_smul, ← hs_t.tsum_const_smul]
  conv_lhs =>
    rw [← (hs_tp1.const_smul ((-1 : ℂ) ^ (k + 1))).tsum_const_smul,
      (hs_t.const_smul ((-1 : ℂ) ^ (k + 1))).tsum_eq_zero_add]
  conv_rhs => rw [← hs_k.tsum_const_smul, (hs_k.const_smul ((-1 : ℂ) ^ k)).tsum_eq_zero_add]
  have h0_lhs : -((-1 : ℂ) ^ (k + 1) •
      (((Nat.choose (k + 1 - 1 + 0) 0 : ℂ) * ζ ^ 0) • ε (t + (0 : ℕ)))) =
      (-1 : ℂ) ^ k • (((Nat.choose (k - 1 + 0) 0 : ℂ) * ζ ^ 0) • ε (t + (0 : ℕ))) := by
    simp [pow_succ]
  rw [sub_add_eq_sub_sub, sub_right_comm, sub_eq_add_neg _ ((-1 : ℂ) ^ (k + 1) • _), h0_lhs,
    add_comm _ ((-1 : ℂ) ^ k • _)]
  congr 1
  have h1 : HasSum (fun r : ℕ =>
      ζ • ((-1 : ℂ) ^ (k + 1) • (((Nat.choose (k + 1 - 1 + r) r : ℂ) * ζ ^ r) •
        ε (t + 1 + (r : ℤ)))) -
      (-1 : ℂ) ^ (k + 1) • (((Nat.choose (k + 1 - 1 + (r + 1)) (r + 1) : ℂ) * ζ ^ (r + 1)) •
        ε (t + ((r + 1 : ℕ) : ℤ))))
      (∑' r : ℕ, (-1 : ℂ) ^ k • (((Nat.choose (k - 1 + (r + 1)) (r + 1) : ℂ) * ζ ^ (r + 1)) •
        ε (t + ((r + 1 : ℕ) : ℤ)))) := by
    have hsum_k1 := ((hs_k.const_smul ((-1 : ℂ) ^ k)).comp_injective (add_left_injective 1)).hasSum
    refine hsum_k1.congr_fun fun r => ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hidx : t + 1 + (r : ℤ) = t + (((r + 1 : ℕ)) : ℤ) := by push_cast; ring
    have hbinom : (Nat.choose (1 + m + 1 - 1 + (r + 1)) (r + 1) : ℂ) -
        (Nat.choose (1 + m + 1 - 1 + r) r : ℂ) =
        (Nat.choose (1 + m - 1 + (r + 1)) (r + 1) : ℂ) := by
      have hnat : Nat.choose (1 + m + 1 - 1 + (r + 1)) (r + 1) =
          Nat.choose (1 + m - 1 + (r + 1)) (r + 1) + Nat.choose (1 + m + 1 - 1 + r) r := by
        have hid : 1 + m + 1 - 1 + (r + 1) = (1 + m - 1 + (r + 1)) + 1 := by omega
        have hid2 : 1 + m + 1 - 1 + r = 1 + m - 1 + (r + 1) := by omega
        rw [hid, Nat.choose_succ_succ, hid2, add_comm]
      exact sub_eq_of_eq_add (by exact_mod_cast hnat)
    dsimp only [Function.comp_def]
    rw [hidx, pow_succ (-1 : ℂ), mul_neg_one]
    simp only [smul_smul, ← sub_smul]
    congr 1
    calc ζ * (-((-1 : ℂ) ^ (1 + m)) * ((Nat.choose (1 + m + 1 - 1 + r) r : ℂ) * ζ ^ r)) -
          -((-1 : ℂ) ^ (1 + m)) * ((Nat.choose (1 + m + 1 - 1 + (r + 1)) (r + 1) : ℂ) * ζ ^ (r + 1))
          = (-1 : ℂ) ^ (1 + m) *
              (((Nat.choose (1 + m + 1 - 1 + (r + 1)) (r + 1) : ℂ) -
                (Nat.choose (1 + m + 1 - 1 + r) r : ℂ)) * ζ ^ (r + 1)) := by
            rw [pow_succ' ζ r]; ring
      _ = _ := by rw [hbinom]
  have h2 := (((hs_tp1.const_smul ((-1 : ℂ) ^ (k + 1))).const_smul ζ).hasSum).sub
    (((hs_t.const_smul ((-1 : ℂ) ^ (k + 1))).comp_injective (add_left_injective 1)).hasSum)
  have h3 := h1.unique h2
  dsimp only [Function.comp_def] at h3
  exact h3.symm

end SummabilityAndInversion

end WeightedDifferences

/-! ### 4. Truncated innovation series and finite-sum reductions -/

section TruncatedInnovations

variable {Y : Type*}

/-- Forward-truncated innovation series $\varepsilon_{\zeta, t_0^+, t}$, equal to $\varepsilon_t$
for $t > t_0$ and $0$ for $t \le t_0$. -/
def truncInnovationPos [Zero Y] (ε : ℤ → Y) (t₀ t : ℤ) : Y :=
  if t₀ < t then ε t else 0

theorem truncInnovationPos_def [Zero Y] (ε : ℤ → Y) (t₀ t : ℤ) :
    truncInnovationPos ε t₀ t = if t₀ < t then ε t else 0 := rfl

/-- Backward-truncated innovation series $\varepsilon_{\zeta, t_0^-, t}$, equal to $\varepsilon_t$
for $t \le t_0$ and $0$ for $t > t_0$. -/
def truncInnovationNeg [Zero Y] (ε : ℤ → Y) (t₀ t : ℤ) : Y :=
  if t ≤ t₀ then ε t else 0

theorem truncInnovationNeg_def [Zero Y] (ε : ℤ → Y) (t₀ t : ℤ) :
    truncInnovationNeg ε t₀ t = if t ≤ t₀ then ε t else 0 := rfl

section NormedTruncated

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Finite-sum reduction of $\nabla_\zeta^{-k} \varepsilon_{\zeta, t_0^+, t}$ for any
$\zeta \in \mathbb{C}$, $t_0, t \in \mathbb{Z}$. -/
theorem invBwdWeightedDiff_truncInnovationPos_eq_sum (ζ : ℂ) (k : ℕ) (ε : ℤ → Y) (t₀ t : ℤ) :
    invBwdWeightedDiff ζ k (truncInnovationPos ε t₀) t =
      ∑ l ∈ Finset.range (t - t₀).toNat,
        ((Nat.choose (k - 1 + l) l : ℂ) * ζ ^ (-(k : ℤ) - (l : ℤ))) • ε (t - l) := by
  rw [invBwdWeightedDiff_def, tsum_eq_sum (s := Finset.range (t - t₀).toNat) fun l hl => by
    rw [Finset.mem_range, not_lt] at hl
    simp [truncInnovationPos, show ¬ t₀ < t - (l : ℤ) by omega]]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_range] at hl
  simp [truncInnovationPos, show t₀ < t - (l : ℤ) by omega]

theorem summable_invBwdWeightedDiff_truncInnovationPos (ζ : ℂ) (k : ℕ) (ε : ℤ → Y) (t₀ t : ℤ) :
    Summable (fun l : ℕ =>
      ((Nat.choose (k - 1 + l) l : ℂ) * ζ ^ (-(k : ℤ) - (l : ℤ))) •
        truncInnovationPos ε t₀ (t - l)) :=
  summable_of_ne_finset_zero (s := Finset.range (t - t₀).toNat) fun l hl => by
    rw [Finset.mem_range, not_lt] at hl
    simp [truncInnovationPos, show ¬ t₀ < t - (l : ℤ) by omega]

/-- Vanishing $\nabla_\zeta^{-k} \varepsilon_{\zeta, t_0^+, t} = 0$ for $t \le t_0$. -/
theorem invBwdWeightedDiff_truncInnovationPos_eq_zero_of_le (ζ : ℂ) (k : ℕ) (ε : ℤ → Y)
    {t₀ t : ℤ} (ht : t ≤ t₀) :
    invBwdWeightedDiff ζ k (truncInnovationPos ε t₀) t = 0 := by
  rw [invBwdWeightedDiff_truncInnovationPos_eq_sum]; simp [show (t - t₀).toNat = 0 by omega]

/-- Vanishing $\nabla_\zeta^{-k} \varepsilon_{\zeta, t_0^+, t} = 0$ for $t < t_0$. -/
theorem invBwdWeightedDiff_truncInnovationPos_eq_zero_of_lt (ζ : ℂ) (k : ℕ) (ε : ℤ → Y)
    {t₀ t : ℤ} (ht : t < t₀) :
    invBwdWeightedDiff ζ k (truncInnovationPos ε t₀) t = 0 :=
  invBwdWeightedDiff_truncInnovationPos_eq_zero_of_le ζ k ε ht.le

/-- Finite-sum reduction of $\Delta_\zeta^{-k} \varepsilon_{\zeta, t_0^-, t + k}$ for any
$\zeta \in \mathbb{C}$, $t_0, t \in \mathbb{Z}$. -/
theorem invFwdWeightedDiff_truncInnovationNeg_eq_sum (ζ : ℂ) (k : ℕ) (ε : ℤ → Y) (t₀ t : ℤ) :
    invFwdWeightedDiff ζ k (truncInnovationNeg ε t₀) (t + k) =
      (-1 : ℂ) ^ k • ∑ r ∈ Finset.range (t₀ + 1 - (t + k)).toNat,
        ((Nat.choose (k - 1 + r) r : ℂ) * ζ ^ r) • ε (t + k + r) := by
  rw [invFwdWeightedDiff_def]
  congr 1
  rw [tsum_eq_sum (s := Finset.range (t₀ + 1 - (t + k)).toNat) fun r hr => by
    rw [Finset.mem_range, not_lt] at hr
    simp [truncInnovationNeg, show ¬ (t + (k : ℤ) + (r : ℤ) ≤ t₀) by omega]]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_range] at hr
  simp [truncInnovationNeg, show t + (k : ℤ) + (r : ℤ) ≤ t₀ by omega]

theorem summable_invFwdWeightedDiff_truncInnovationNeg (ζ : ℂ) (k : ℕ) (ε : ℤ → Y) (t₀ s : ℤ) :
    Summable (fun r : ℕ =>
      ((Nat.choose (k - 1 + r) r : ℂ) * ζ ^ r) • truncInnovationNeg ε t₀ (s + r)) :=
  summable_of_ne_finset_zero (s := Finset.range (t₀ + 1 - s).toNat) fun r hr => by
    rw [Finset.mem_range, not_lt] at hr
    simp [truncInnovationNeg, show ¬ (s + (r : ℤ) ≤ t₀) by omega]

/-- Vanishing $\Delta_\zeta^{-k} \varepsilon_{\zeta, t_0^-, t + k} = 0$ for $t + k > t_0$. -/
theorem invFwdWeightedDiff_truncInnovationNeg_eq_zero_of_gt (ζ : ℂ) (k : ℕ) (ε : ℤ → Y)
    {t₀ t : ℤ} (ht : t₀ < t + k) :
    invFwdWeightedDiff ζ k (truncInnovationNeg ε t₀) (t + k) = 0 := by
  rw [invFwdWeightedDiff_truncInnovationNeg_eq_sum]
  simp [show (t₀ + 1 - (t + k)).toNat = 0 by omega]

end NormedTruncated

end TruncatedInnovations

/-! ### 5. Propagating operators and integer operator powers -/

section Propagators

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Propagating operator $G_0 = R_{0, -1} A_0 \in \mathcal{B}(X)$ at $\zeta = 0$. -/
noncomputable def propagatorZero (A₀ A₁ : X →L[ℂ] Y) : X →L[ℂ] X :=
  (laurentCoeff A₀ A₁ 0 (-1)).comp A₀

omit [CompleteSpace X] in
theorem propagatorZero_def (A₀ A₁ : X →L[ℂ] Y) :
    propagatorZero A₀ A₁ = (laurentCoeff A₀ A₁ 0 (-1)).comp A₀ := rfl

/-- Propagating operator $G_\infty = R_{\infty, 0} A_1 \in \mathcal{B}(X)$ at $\zeta = \infty$. -/
noncomputable def propagatorInfty (A₀ A₁ : X →L[ℂ] Y) : X →L[ℂ] X :=
  (inftyLaurentCoeff A₀ A₁ 0).comp A₁

omit [CompleteSpace X] in
theorem propagatorInfty_def (A₀ A₁ : X →L[ℂ] Y) :
    propagatorInfty A₀ A₁ = (inftyLaurentCoeff A₀ A₁ 0).comp A₁ := rfl

/-- Propagating operator $H_\zeta = \zeta I_X - R_{\zeta, -1} A_{\zeta, 0} \in \mathcal{B}(X)$
at $\zeta \in \mathbb{C} \setminus \{0\}$. -/
noncomputable def propagatorFinite (A₀ A₁ : X →L[ℂ] Y) (ζ : ℂ) : X →L[ℂ] X :=
  ζ • (1 : X →L[ℂ] X) - (laurentCoeff A₀ A₁ ζ (-1)).comp (shiftedPencil A₀ A₁ ζ)

omit [CompleteSpace X] in
theorem propagatorFinite_def (A₀ A₁ : X →L[ℂ] Y) (ζ : ℂ) :
    propagatorFinite A₀ A₁ ζ =
      ζ • (1 : X →L[ℂ] X) - (laurentCoeff A₀ A₁ ζ (-1)).comp (shiftedPencil A₀ A₁ ζ) := rfl

/-- Invertibility of $H_\zeta = \zeta I_X - R_{\zeta, -1} A_{\zeta, 0}$ for every isolated
spectral point $\zeta \ne 0$. -/
theorem isUnit_propagatorFinite {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) (hζ : ζ ≠ 0) :
    IsUnit (propagatorFinite A₀ A₁ ζ) := by
  have hqn := isQuasinilpotent_laurentCoeff_neg_one_mul_shifted hr hsub
  have hu := hqn.isUnit_smul_sub hζ
  rwa [Algebra.algebraMap_eq_smul_one] at hu

/-- Quasinilpotence of $G_0 = R_{0, -1} A_0$ when $0$ is isolated in $\sigma(A)$. -/
theorem isQuasinilpotent_propagatorZero {A₀ A₁ : X →L[ℂ] Y} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.ball (0 : ℂ) r \ {0} ⊆ (finiteSpectrum A₀ A₁)ᶜ) :
    IsQuasinilpotent (propagatorZero A₀ A₁) := by
  have heq : propagatorZero A₀ A₁ =
      (laurentCoeff A₀ A₁ 0 (-1)).comp (shiftedPencil A₀ A₁ 0) := by
    simp [propagatorZero, shiftedPencil_def]
  rw [heq]
  exact isQuasinilpotent_laurentCoeff_neg_one_mul_shifted hr hsub

/-- Quasinilpotence of $G_\infty = R_{\infty, 0} A_1$ when $\infty$ is isolated in $\sigma(A)$. -/
theorem isQuasinilpotent_propagatorInfty {A₀ A₁ : X →L[ℂ] Y} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.ball (0 : ℂ) r \ {0} ⊆ (finiteSpectrum A₁ A₀)ᶜ) :
    IsQuasinilpotent (propagatorInfty A₀ A₁) :=
  isQuasinilpotent_inftyLaurentCoeff_zero_mul_A₁ hr hsub

/-- Range containment $G_0(X) \subseteq \mathrm{ran}(P_0)$ and invariance of $\mathrm{ran}(P_0)$
under $G_0$. -/
theorem mapsTo_propagatorZero_range_projX {A₀ A₁ : X →L[ℂ] Y} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.ball (0 : ℂ) r \ {0} ⊆ (finiteSpectrum A₀ A₁)ᶜ) :
    Set.MapsTo (propagatorZero A₀ A₁)
      (LinearMap.range (projX A₀ A₁ 0).toLinearMap)
      (LinearMap.range (projX A₀ A₁ 0).toLinearMap) := by
  intro x _
  refine ⟨propagatorZero A₀ A₁ x, ?_⟩
  have hid := laurentCoeff_neg_one_mul_A₁_mul_laurentCoeff hr hsub (-1)
  rw [ite_eq_left (by decide)] at hid
  change (laurentCoeff A₀ A₁ 0 (-1)) (A₁ ((laurentCoeff A₀ A₁ 0 (-1)) (A₀ x))) =
    (laurentCoeff A₀ A₁ 0 (-1)) (A₀ x)
  exact DFunLike.congr_fun hid (A₀ x)

/-- Range containment $G_\infty(X) \subseteq \mathrm{ran}(P_\infty)$ and invariance of
$\mathrm{ran}(P_\infty)$ under $G_\infty$. -/
theorem mapsTo_propagatorInfty_range_projXInfty {A₀ A₁ : X →L[ℂ] Y} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.ball (0 : ℂ) r \ {0} ⊆ (finiteSpectrum A₁ A₀)ᶜ) :
    Set.MapsTo (propagatorInfty A₀ A₁)
      (LinearMap.range (projXInfty A₀ A₁).toLinearMap)
      (LinearMap.range (projXInfty A₀ A₁).toLinearMap) := by
  intro x _
  refine ⟨propagatorInfty A₀ A₁ x, ?_⟩
  have hid := laurentCoeff_neg_one_mul_A₁_mul_laurentCoeff hr hsub (-1)
  rw [ite_eq_left (by decide)] at hid
  change (laurentCoeff A₁ A₀ 0 (-1)) (A₀ ((laurentCoeff A₁ A₀ 0 (-1)) (A₁ x))) =
    (laurentCoeff A₁ A₀ 0 (-1)) (A₁ x)
  exact DFunLike.congr_fun hid (A₁ x)

/-- Commutation $H_\zeta P_\zeta = P_\zeta H_\zeta$ on $X$. -/
theorem propagatorFinite_commute_projX [CompleteSpace Y] {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) :
    propagatorFinite A₀ A₁ ζ * projX A₀ A₁ ζ = projX A₀ A₁ ζ * propagatorFinite A₀ A₁ ζ := by
  have hPR : (projX A₀ A₁ ζ).comp (laurentCoeff A₀ A₁ ζ (-1)) = laurentCoeff A₀ A₁ ζ (-1) := by
    have h := laurentCoeff_neg_one_mul_A₁_mul_laurentCoeff hr hsub (-1)
    rw [ite_eq_left (by decide)] at h; exact h
  have hQ_sh : (projY A₀ A₁ ζ).comp (shiftedPencil A₀ A₁ ζ) =
      (shiftedPencil A₀ A₁ ζ).comp (projX A₀ A₁ ζ) := by
    ext x
    have h0 := DFunLike.congr_fun (projY_mul_A₀ hr hsub) x
    have h1 := DFunLike.congr_fun (projY_mul_A₁ A₀ A₁ ζ) x
    rw [shiftedPencil_def]
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, map_add, map_smul] at h0 h1 ⊢
    rw [h0, h1]
  have hRQ : (laurentCoeff A₀ A₁ ζ (-1)).comp (projY A₀ A₁ ζ) = laurentCoeff A₀ A₁ ζ (-1) := by
    have h := laurentCoeff_mul_A₁_mul_laurentCoeff_neg_one hr hsub (-1)
    rw [ite_eq_left (by decide)] at h; exact h
  ext x
  have h1 := DFunLike.congr_fun hPR (shiftedPencil A₀ A₁ ζ x)
  have h2 := DFunLike.congr_fun hQ_sh x
  have h3 := DFunLike.congr_fun hRQ (shiftedPencil A₀ A₁ ζ x)
  simp only [propagatorFinite, mul_apply_eq_comp, ContinuousLinearMap.comp_apply, sub_apply,
    smul_apply, one_apply_eq_self, map_sub, map_smul] at h1 h2 h3 ⊢
  rw [h1, ← h3, h2]

/-- Invariance of $\mathrm{ran}(P_\zeta)$ under $H_\zeta$. -/
theorem mapsTo_propagatorFinite_range_projX [CompleteSpace Y] {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ}
    {r : ℝ} (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) :
    Set.MapsTo (propagatorFinite A₀ A₁ ζ)
      (LinearMap.range (projX A₀ A₁ ζ).toLinearMap)
      (LinearMap.range (projX A₀ A₁ ζ).toLinearMap) := by
  rintro _ ⟨x, rfl⟩
  refine ⟨propagatorFinite A₀ A₁ ζ x, ?_⟩
  have h := DFunLike.congr_fun (propagatorFinite_commute_projX hr hsub) x
  simpa [mul_apply_eq_comp] using h.symm

/-- Commutation $H_\zeta^{-1} P_\zeta = P_\zeta H_\zeta^{-1}$ on $X$. -/
theorem ringInverse_propagatorFinite_commute_projX [CompleteSpace Y] {A₀ A₁ : X →L[ℂ] Y}
    {ζ : ℂ} {r : ℝ} (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ)
    (hζ : ζ ≠ 0) :
    Ring.inverse (propagatorFinite A₀ A₁ ζ) * projX A₀ A₁ ζ =
      projX A₀ A₁ ζ * Ring.inverse (propagatorFinite A₀ A₁ ζ) := by
  obtain ⟨u, hu⟩ := isUnit_propagatorFinite hr hsub hζ
  rw [← hu, Ring.inverse_unit]
  have hcomm : u.val * projX A₀ A₁ ζ = projX A₀ A₁ ζ * u.val := by
    rw [hu]; exact propagatorFinite_commute_projX hr hsub
  calc (u⁻¹ : (X →L[ℂ] X)ˣ).val * projX A₀ A₁ ζ
        = (u⁻¹ : (X →L[ℂ] X)ˣ).val * (projX A₀ A₁ ζ * (u.val * (u⁻¹ : (X →L[ℂ] X)ˣ).val)) := by simp
    _ = ((u⁻¹ : (X →L[ℂ] X)ˣ).val * u.val) * (projX A₀ A₁ ζ * (u⁻¹ : (X →L[ℂ] X)ˣ).val) := by
          rw [← mul_assoc (projX A₀ A₁ ζ), ← hcomm]; simp [mul_assoc]
    _ = projX A₀ A₁ ζ * (u⁻¹ : (X →L[ℂ] X)ˣ).val := by simp

/-- Integer power $H^n \in \mathcal{B}(X)$ of a bounded operator $H$ via `Ring.inverse` for
negative exponents. -/
noncomputable def clmZpow (H : X →L[ℂ] X) : ℤ → (X →L[ℂ] X)
  | (n : ℕ) => H ^ n
  | -((n + 1 : ℕ) : ℤ) => (Ring.inverse H) ^ (n + 1)

omit [CompleteSpace X] in
@[simp] theorem clmZpow_zero (H : X →L[ℂ] X) : clmZpow H 0 = 1 := rfl

omit [CompleteSpace X] in
@[simp] theorem clmZpow_natCast (H : X →L[ℂ] X) (n : ℕ) : clmZpow H n = H ^ n := rfl

omit [CompleteSpace X] in
theorem clmZpow_neg_succ (H : X →L[ℂ] X) (n : ℕ) :
    clmZpow H (-((n + 1 : ℕ) : ℤ)) = (Ring.inverse H) ^ (n + 1) := rfl

omit [CompleteSpace X] in
theorem clmZpow_neg_one (H : X →L[ℂ] X) : clmZpow H (-1) = Ring.inverse H := by
  rw [show (-1 : ℤ) = -((0 + 1 : ℕ) : ℤ) from rfl, clmZpow_neg_succ, pow_one]

omit [CompleteSpace X] in
theorem clmZpow_add {H : X →L[ℂ] X} (hH : IsUnit H) (a b : ℤ) :
    clmZpow H (a + b) = clmZpow H a * clmZpow H b := by
  obtain ⟨u, rfl⟩ := hH
  have heq : ∀ n : ℤ, clmZpow (u : X →L[ℂ] X) n = ((u ^ n : (X →L[ℂ] X)ˣ) : X →L[ℂ] X) := by
    intro n; cases n with
    | ofNat m => simp
    | negSucc m =>
      change (Ring.inverse (u : X →L[ℂ] X)) ^ (m + 1) = ((u ^ (Int.negSucc m) : (X →L[ℂ] X)ˣ) : _)
      rw [Ring.inverse_unit, zpow_negSucc, ← Units.val_pow_eq_pow_val, inv_pow]
  rw [heq (a + b), heq a, heq b, zpow_add, Units.val_mul]

omit [CompleteSpace X] in
theorem clmZpow_sub {H : X →L[ℂ] X} (hH : IsUnit H) (a b : ℤ) :
    clmZpow H (a - b) = clmZpow H a * clmZpow H (-b) := by
  rw [sub_eq_add_neg, clmZpow_add hH]

omit [CompleteSpace X] in
theorem clmZpow_neg {H : X →L[ℂ] X} (hH : IsUnit H) (a : ℤ) :
    clmZpow H (-a) = clmZpow (Ring.inverse H) a := by
  obtain ⟨u, rfl⟩ := hH
  cases a with
  | ofNat m => cases m with | zero => simp | succ m => rfl
  | negSucc m =>
    rw [Int.neg_negSucc, clmZpow_natCast]
    dsimp [clmZpow]
    rw [Ring.inverse_unit, Ring.inverse_unit, inv_inv]

/-- Invariance of $\mathrm{ran}(P_\zeta)$ under all integer powers $H_\zeta^n$ ($n \in \mathbb{Z}$).
-/
theorem mapsTo_clmZpow_propagatorFinite_range_projX [CompleteSpace Y] {A₀ A₁ : X →L[ℂ] Y}
    {ζ : ℂ} {r : ℝ} (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ)
    (hζ : ζ ≠ 0) (n : ℤ) :
    Set.MapsTo (clmZpow (propagatorFinite A₀ A₁ ζ) n)
      (LinearMap.range (projX A₀ A₁ ζ).toLinearMap)
      (LinearMap.range (projX A₀ A₁ ζ).toLinearMap) := by
  have hcomm_pos : ∀ m : ℕ, (propagatorFinite A₀ A₁ ζ) ^ m * projX A₀ A₁ ζ =
      projX A₀ A₁ ζ * (propagatorFinite A₀ A₁ ζ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, mul_assoc, propagatorFinite_commute_projX hr hsub, ← mul_assoc, ih, mul_assoc]
  have hcomm_neg : ∀ m : ℕ, (Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ m * projX A₀ A₁ ζ =
      projX A₀ A₁ ζ * (Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, mul_assoc, ringInverse_propagatorFinite_commute_projX hr hsub hζ,
        ← mul_assoc, ih, mul_assoc]
  rintro _ ⟨x, rfl⟩
  refine ⟨clmZpow (propagatorFinite A₀ A₁ ζ) n x, ?_⟩
  cases n with
  | ofNat m =>
    simpa [mul_apply_eq_comp] using (DFunLike.congr_fun (hcomm_pos m) x).symm
  | negSucc m =>
    change (projX A₀ A₁ ζ) (((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (m + 1)) x) =
      ((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (m + 1)) ((projX A₀ A₁ ζ) x)
    simpa [mul_apply_eq_comp] using (DFunLike.congr_fun (hcomm_neg (m + 1)) x).symm

/-- Operator binomial power series for $H_\zeta^{-(l+1)}$ ($l \in \mathbb{N}$):
$H_\zeta^{-(l+1)} = \sum_{j=0}^\infty \binom{l + j}{j} \zeta^{-(l + 1 + j)}
(R_{\zeta, -1} A_{\zeta, 0})^j$. -/
theorem hasSum_ringInverse_propagatorFinite_pow {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ)
    (hζ : ζ ≠ 0) (l : ℕ) :
    HasSum (fun j : ℕ =>
      ((Nat.choose (l + j) j : ℂ) * ζ ^ (-((l : ℤ) + 1 + j))) •
        (((laurentCoeff A₀ A₁ ζ (-1)).comp (shiftedPencil A₀ A₁ ζ)) ^ j))
      ((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (l + 1)) := by
  let N : X →L[ℂ] X := (laurentCoeff A₀ A₁ ζ (-1)).comp (shiftedPencil A₀ A₁ ζ)
  let M : X →L[ℂ] X := ζ⁻¹ • N
  have hM_qn : IsQuasinilpotent M :=
    (isQuasinilpotent_laurentCoeff_neg_one_mul_shifted hr hsub).smul ζ⁻¹
  have hM_sum : Summable (fun j : ℕ => M ^ j) := by
    obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt M (r := 1 / 2)
      (by rw [isQuasinilpotent_iff.mp hM_qn]; norm_num)
    exact Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C) hC
  have hH_inv : Ring.inverse (propagatorFinite A₀ A₁ ζ) = ζ⁻¹ • ∑' j : ℕ, M ^ j := by
    obtain ⟨u, hu⟩ := hM_qn.isUnit_one_sub
    have hu_sum : ∑' j : ℕ, M ^ j = (u⁻¹ : (X →L[ℂ] X)ˣ).val := by
      have h1 : u.val * ∑' j : ℕ, M ^ j = 1 := by
        rw [hu]; exact hM_sum.one_sub_mul_tsum_pow
      calc ∑' j : ℕ, M ^ j = ((u⁻¹ : (X →L[ℂ] X)ˣ).val * u.val) * ∑' j : ℕ, M ^ j := by simp
        _ = (u⁻¹ : (X →L[ℂ] X)ˣ).val * (u.val * ∑' j : ℕ, M ^ j) := by rw [mul_assoc]
        _ = (u⁻¹ : (X →L[ℂ] X)ˣ).val := by rw [h1, mul_one]
    have hH_unit : propagatorFinite A₀ A₁ ζ = (Units.mk0 ζ hζ • u : (X →L[ℂ] X)ˣ).val := by
      ext x
      have hux := DFunLike.congr_fun hu x
      simp only [propagatorFinite, Units.val_smul, smul_apply, sub_apply, one_apply_eq_self,
        hux] at hux ⊢
      simp [M, N, smul_sub, smul_smul, mul_inv_cancel₀ hζ]
    rw [hH_unit, Ring.inverse_unit, hu_sum]; ext x; simp [Units.smul_def]
  have hnorm_a : ∀ m : ℕ, Summable (fun j : ℕ =>
      ‖((Nat.choose (m + j) j : ℂ) * ζ ^ (-((m : ℤ) + 1 + j))) • (N ^ j)‖) := by
    intro m
    let R : ℝ := 2 * ‖ζ‖⁻¹
    have hR : 0 < R := by positivity
    have hqn_N := isQuasinilpotent_laurentCoeff_neg_one_mul_shifted hr hsub
    have htend_N : Tendsto (fun j : ℕ => ‖N ^ j‖ ^ ((1 : ℝ) / ((j : ℝ) + 1))) atTop (𝓝 0) := by
      have hhalf : Tendsto (fun j : ℕ => (‖N ^ j‖ ^ (j : ℝ)⁻¹) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
        simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
          (hqn_N.tendsto_norm_pow_rpow.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2)))
      have hev1 : ∀ᶠ j : ℕ in atTop, ‖N ^ j‖ ^ (j : ℝ)⁻¹ ≤ 1 :=
        hqn_N.tendsto_norm_pow_rpow.eventually_le_const zero_lt_one
      refine squeeze_zero' (.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _) ?_ hhalf
      filter_upwards [hev1, eventually_ge_atTop 1] with j hj1 hj_ge
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj_ge
      have hpow_eq : ‖N ^ j‖ ^ ((1 : ℝ) / ((j : ℝ) + 1)) =
          (‖N ^ j‖ ^ (j : ℝ)⁻¹) ^ ((j : ℝ) / ((j : ℝ) + 1)) := by
        rw [← Real.rpow_mul (norm_nonneg _), inv_mul_eq_div]; congr 1; field_simp [hj_pos.ne']
      rw [hpow_eq]
      rcases eq_or_ne ‖N ^ j‖ 0 with h0 | hpos
      · simp [h0, Real.zero_rpow (inv_ne_zero hj_pos.ne'),
          Real.zero_rpow (div_ne_zero hj_pos.ne' (by positivity : ((j : ℝ) + 1) ≠ 0))]
      · refine Real.rpow_le_rpow_of_exponent_ge
          (Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hpos)) _) hj1 ?_
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) + 1)]
        have hj1' : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj_ge
        linarith
    have hN_sum : Summable (fun j : ℕ => ‖N ^ j‖ * R ^ (j + 1)) :=
      summable_norm_mul_pow_succ_of_tendsto_rpow_zero htend_N hR.le
    have hbin : Summable (fun j : ℕ => (Nat.choose (m + j) j : ℝ) * (1 / 2 : ℝ) ^ j) :=
      summable_choose_mul_pow_real m (by norm_num) (by norm_num)
    have hprod := (summable_mul_of_nonneg (fun _ => by positivity) (fun _ => by positivity)
      hbin hN_sum).mul_left (‖ζ‖⁻¹ ^ (m + 1) * R⁻¹)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) hprod
    have hexp_m : -((m : ℤ) + 1 + j) = -((m + 1 : ℕ) : ℤ) + -(j : ℤ) := by push_cast; ring
    simp only [norm_smul, norm_mul, Complex.norm_natCast, hexp_m, zpow_add₀ hζ, zpow_neg,
      zpow_natCast, norm_pow, norm_inv]
    have hbase : ‖ζ‖⁻¹ = (1 / 2 : ℝ) * R := by dsimp [R]; ring
    have hinv_eq : (‖ζ‖⁻¹) ^ j = (1 / 2 : ℝ) ^ j * (R ^ (j + 1) * R⁻¹) := by
      rw [hbase, mul_pow, pow_succ R j, mul_assoc (R ^ j) R R⁻¹, mul_inv_cancel₀ hR.ne', mul_one]
    rw [← inv_pow, ← inv_pow, hinv_eq]
    calc (Nat.choose (m + j) j : ℝ) *
          (‖ζ‖⁻¹ ^ (m + 1) * ((1 / 2 : ℝ) ^ j * (R ^ (j + 1) * R⁻¹))) * ‖N ^ j‖
          = (‖ζ‖⁻¹ ^ (m + 1) * R⁻¹) *
              ((Nat.choose (m + j) j : ℝ) * (1 / 2 : ℝ) ^ j * (‖N ^ j‖ * R ^ (j + 1))) := by ring
      _ ≤ _ := le_rfl
  have hbase_sum : HasSum (fun j : ℕ =>
      ((Nat.choose (0 + j) j : ℂ) * ζ ^ (-(((0 : ℕ) : ℤ) + 1 + j))) • (N ^ j))
      (Ring.inverse (propagatorFinite A₀ A₁ ζ)) := by
    rw [hH_inv]
    refine (hM_sum.hasSum.const_smul ζ⁻¹).congr_fun fun j => ?_
    have hM_pow : M ^ j = (ζ⁻¹ ^ j) • (N ^ j) := smul_pow ζ⁻¹ N j
    simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul, Nat.cast_zero, zpow_add₀ hζ,
      zpow_neg, zpow_one, zpow_natCast, hM_pow, smul_smul]
    rw [mul_inv, inv_pow]
  induction l with
  | zero => rw [zero_add, pow_one]; exact hbase_sum
  | succ l ih =>
    have hcauchy := hasSum_sum_range_mul_of_summable_norm (hnorm_a l) (hnorm_a 0)
    rw [ih.tsum_eq, hbase_sum.tsum_eq, ← pow_succ] at hcauchy
    refine hcauchy.congr_fun fun n => ?_
    have hterm : ∀ j ∈ Finset.range (n + 1),
        (((Nat.choose (l + j) j : ℂ) * ζ ^ (-((l : ℤ) + 1 + j))) • (N ^ j)) *
          (((Nat.choose (0 + (n - j)) (n - j) : ℂ) *
            ζ ^ (-(((0 : ℕ) : ℤ) + 1 + ((n - j : ℕ) : ℤ)))) • (N ^ (n - j))) =
        ((Nat.choose (l + j) j : ℂ) * ζ ^ (-(((l + 1 : ℕ) : ℤ) + 1 + n))) • (N ^ n) := by
      intro j hj
      rw [Finset.mem_range, Nat.lt_succ_iff] at hj
      rw [smul_mul_smul_comm, ← pow_add, Nat.add_sub_of_le hj]
      congr 1
      simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul, Nat.cast_zero]
      rw [mul_assoc, ← zpow_add₀ hζ]
      congr 2
      have hsub_cast : ((n - j : ℕ) : ℤ) = (n : ℤ) - (j : ℤ) := Nat.cast_sub hj
      rw [hsub_cast]; push_cast; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, ← Finset.sum_mul]
    congr 2
    exact_mod_cast (sum_range_choose_add_left l n).symm

/-- Finite binomial expansion
$H_\zeta^m R_{\zeta, -1} = \sum_{k=0}^m \binom{m}{k} \zeta^{m - k} R_{\zeta, -(k + 1)}$
for $m \in \mathbb{N}$ and $\zeta \in \mathbb{C}$. -/
theorem propagatorFinite_pow_comp_laurentCoeff_neg_one {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) (m : ℕ) :
    ((propagatorFinite A₀ A₁ ζ) ^ m).comp (laurentCoeff A₀ A₁ ζ (-1)) =
      ∑ k ∈ Finset.range (m + 1),
        ((Nat.choose m k : ℂ) * ζ ^ (m - k)) • laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ)) := by
  let N : X →L[ℂ] X := (laurentCoeff A₀ A₁ ζ (-1)).comp (shiftedPencil A₀ A₁ ζ)
  have hcomm : Commute (ζ • (1 : X →L[ℂ] X)) (-N) := by
    rw [Commute, SemiconjBy]; ext x; simp
  have hpow : (propagatorFinite A₀ A₁ ζ) ^ m =
      ∑ k ∈ Finset.range (m + 1),
        ((Nat.choose m k : ℂ) * ζ ^ (m - k) * (-1 : ℂ) ^ k) • (N ^ k) := by
    have hsub_eq : propagatorFinite A₀ A₁ ζ = ζ • (1 : X →L[ℂ] X) + (-N) := sub_eq_add_neg _ _
    rw [hsub_eq, add_comm (ζ • (1 : X →L[ℂ] X)) (-N), hcomm.symm.add_pow]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hk
    have h1 : (ζ • (1 : X →L[ℂ] X)) ^ (m - k) = (ζ ^ (m - k)) • (1 : X →L[ℂ] X) := by
      rw [smul_pow, one_pow]
    have h2 : (-N) ^ k = ((-1 : ℂ) ^ k) • (N ^ k) := by
      rw [← neg_one_smul ℂ N, smul_pow]
    have hchoose : ((Nat.choose m k : ℕ) : X →L[ℂ] X) = (Nat.choose m k : ℂ) • (1 : X →L[ℂ] X) := by
      ext x; exact (Nat.cast_smul_eq_nsmul ℂ (Nat.choose m k) x).symm
    rw [h2, h1, hchoose, smul_mul_smul_comm, smul_mul_smul_comm, mul_one, mul_one]
    congr 1; ring
  rw [hpow]
  ext y
  simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hL := DFunLike.congr_fun (laurentCoeff_neg_eq_pow hr hsub k) y
  simp only [smul_apply, ContinuousLinearMap.comp_apply] at hL
  change ((Nat.choose m k : ℂ) * ζ ^ (m - k) * (-1 : ℂ) ^ k) •
      (N ^ k) ((laurentCoeff A₀ A₁ ζ (-1)) y) =
    ((Nat.choose m k : ℂ) * ζ ^ (m - k)) • (laurentCoeff A₀ A₁ ζ (-((k : ℤ) + 1))) y
  rw [hL, smul_smul]

end Propagators

/-! ### 6. Cumulation series identities in terms of inverse weighted differences -/

section CumulationIdentities

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Rewriting the particular cumulation series for $|\zeta| > 1$ as a sum of inverse powers of
weighted backward differences. -/
theorem particularCumulation_eq_invBwdWeightedDiff_gt_one [CompleteSpace Y]
    {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ)
    (hζ : 1 < ‖ζ‖) {εζ : ℤ → Y} (hε : IsSubexponentialSeries εζ) (t : ℤ) :
    -∑' l : ℕ,
      ((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (l + 1))
        (laurentCoeff A₀ A₁ ζ (-1) (εζ (t - l))) =
    ∑' k : ℕ, (-1 : ℂ) ^ (k + 1) •
      laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ)) (invBwdWeightedDiff ζ (k + 1) εζ t) := by
  have hζ_pos : 0 < ‖ζ‖ := zero_lt_one.trans hζ
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp hζ_pos.ne'
  let f : ℕ × ℕ → X := fun p =>
    (-1 : ℂ) ^ (p.1 + 1) •
      (((Nat.choose (p.1 + p.2) p.2 : ℂ) * ζ ^ (-((p.1 + 1 : ℕ) : ℤ) - (p.2 : ℤ))) •
        laurentCoeff A₀ A₁ ζ (-((p.1 + 1 : ℕ) : ℤ)) (εζ (t - p.2)))
  have hcol : ∀ l : ℕ, HasSum (fun k : ℕ => f (k, l))
      (-(((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (l + 1))
        (laurentCoeff A₀ A₁ ζ (-1) (εζ (t - l))))) := by
    intro l
    let eval := -(ContinuousLinearMap.apply ℂ X (laurentCoeff A₀ A₁ ζ (-1) (εζ (t - l))))
    have h1 := (hasSum_ringInverse_propagatorFinite_pow hr hsub hζ_ne l).map eval eval.continuous
    refine h1.congr_fun fun k => ?_
    dsimp [f, eval]
    rw [laurentCoeff_neg_eq_pow hr hsub k]
    simp only [neg_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.comp_apply, smul_apply, pow_succ (-1 : ℂ), mul_neg_one, smul_smul]
    rw [← neg_smul]
    congr 1
    have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num
    rw [Nat.add_comm k l, Nat.choose_symm_add]
    calc -(-1) ^ k * ((Nat.choose (l + k) k : ℂ) * ζ ^ (-((k + 1 : ℕ) : ℤ) - (l : ℤ)) * (-1) ^ k)
          = -((Nat.choose (l + k) k : ℂ) * ζ ^ (-((k + 1 : ℕ) : ℤ) - (l : ℤ)) *
              ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k)) := by ring
      _ = -((Nat.choose (l + k) k : ℂ) * ζ ^ (-((l : ℤ) + 1 + k))) := by
            rw [hsign, mul_one]; congr 1; congr 1; congr 1; push_cast; ring
  have hrow : ∀ k : ℕ, HasSum (fun l : ℕ => f (k, l))
      ((-1 : ℂ) ^ (k + 1) •
        laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ)) (invBwdWeightedDiff ζ (k + 1) εζ t)) := by
    intro k
    let T : Y →L[ℂ] X := (-1 : ℂ) ^ (k + 1) • laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ))
    have h1 := (summable_invBwdWeightedDiff hζ (k + 1) hε t).hasSum.map T T.continuous
    refine h1.congr_fun fun l => ?_
    dsimp [f, T]
    simp only [smul_apply, map_smul]
    rw [smul_comm]
  have h2d : Summable (fun p : ℕ × ℕ => ‖f p‖) := by
    let ρ : ℝ := ‖ζ‖⁻¹
    have hρ0 : 0 < ρ := inv_pos.mpr hζ_pos
    have hρ1 : ρ < 1 := inv_lt_one_of_one_lt₀ hζ
    let α : ℝ := (1 + ρ) / 2
    have hα0 : 0 < α := by dsimp [α]; linarith
    have hα1 : α < 1 := by dsimp [α]; linarith
    have hρα : ρ < α := by dsimp [α]; linarith
    let β : ℝ := ρ / α
    have hβ0 : 0 < β := div_pos hρ0 hα0
    have hβ1 : β < 1 := (div_lt_one hα0).mpr hρα
    have hε_sub : Summable (fun l : ℕ => ‖εζ (t - l)‖ * β ^ l) :=
      hε.summable_norm_mul_pow_sub t ⟨hβ0.le, hβ1⟩
    let M : ℝ := ∑' l : ℕ, ‖εζ (t - l)‖ * β ^ l
    let R : ℝ := ‖ζ‖⁻¹ * (1 - α)⁻¹
    have hR : 0 < R := by positivity
    have houter : Summable (fun k : ℕ =>
        (‖laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ))‖ * R ^ (k + 1)) * M) :=
      (summable_norm_mul_pow_succ_of_tendsto_rpow_zero
        (tendsto_norm_laurentCoeff_neg_rpow hr hsub) hR.le).mul_right M
    have hterm_le : ∀ k l : ℕ, ‖f (k, l)‖ ≤
        ‖laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ))‖ * ‖ζ‖⁻¹ ^ (k + 1) *
          ((Nat.choose (k + l) l : ℝ) * α ^ l * (‖εζ (t - l)‖ * β ^ l)) := by
      intro k l; dsimp [f]
      simp only [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul,
        Complex.norm_natCast, norm_zpow]
      have hexp_l : -((k : ℤ) + 1) - (l : ℤ) = -((k + 1 : ℕ) : ℤ) + -(l : ℤ) := by
        push_cast; ring
      rw [hexp_l, zpow_add₀ hζ_pos.ne', zpow_neg, zpow_natCast, ← inv_pow,
        zpow_neg, zpow_natCast, ← inv_pow]
      have hρ_eq : (‖ζ‖⁻¹) ^ l = α ^ l * β ^ l := by
        rw [← mul_pow]; congr 1; dsimp [β, ρ]; field_simp [hα0.ne']
      rw [hρ_eq]
      calc (Nat.choose (k + l) l : ℝ) * (‖ζ‖⁻¹ ^ (k + 1) * (α ^ l * β ^ l)) *
            ‖laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ)) (εζ (t - l))‖
            ≤ (Nat.choose (k + l) l : ℝ) * (‖ζ‖⁻¹ ^ (k + 1) * (α ^ l * β ^ l)) *
                (‖laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ))‖ * ‖εζ (t - l)‖) := by
              gcongr; exact (laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ))).le_opNorm _
        _ = ‖laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ))‖ * ‖ζ‖⁻¹ ^ (k + 1) *
              ((Nat.choose (k + l) l : ℝ) * α ^ l * (‖εζ (t - l)‖ * β ^ l)) := by ring
    have hprod_l : ∀ k : ℕ, Summable (fun l : ℕ =>
        ‖laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ))‖ * ‖ζ‖⁻¹ ^ (k + 1) *
          ((Nat.choose (k + l) l : ℝ) * α ^ l * (‖εζ (t - l)‖ * β ^ l))) := fun k =>
      (summable_mul_of_nonneg (fun _ => by positivity) (fun _ => by positivity)
        (summable_choose_mul_pow_real k hα0.le hα1) hε_sub).mul_left
        (‖laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ))‖ * ‖ζ‖⁻¹ ^ (k + 1))
    have hrow_norm : ∀ k : ℕ, Summable (fun l : ℕ => ‖f (k, l)‖) := fun k =>
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hterm_le k) (hprod_l k)
    refine (summable_prod_of_nonneg (f := fun p : ℕ × ℕ => ‖f p‖) fun _ => norm_nonneg _).mpr
      ⟨hrow_norm,
        Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) (fun k => ?_) houter⟩
    have hbin : Summable (fun l : ℕ => (Nat.choose (k + l) l : ℝ) * α ^ l) :=
      summable_choose_mul_pow_real k hα0.le hα1
    have hinner_le : ∑' l : ℕ, ‖f (k, l)‖ ≤
        ‖laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ))‖ * ‖ζ‖⁻¹ ^ (k + 1) *
          ((∑' l : ℕ, (Nat.choose (k + l) l : ℝ) * α ^ l) * M) := by
      calc ∑' l : ℕ, ‖f (k, l)‖
            ≤ ∑' l : ℕ, ‖laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ))‖ * ‖ζ‖⁻¹ ^ (k + 1) *
                ((Nat.choose (k + l) l : ℝ) * α ^ l * (‖εζ (t - l)‖ * β ^ l)) :=
              (hrow_norm k).tsum_le_tsum (hterm_le k) (hprod_l k)
        _ = ‖laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ))‖ * ‖ζ‖⁻¹ ^ (k + 1) *
              ∑' l : ℕ, (Nat.choose (k + l) l : ℝ) * α ^ l * (‖εζ (t - l)‖ * β ^ l) :=
            tsum_mul_left
        _ ≤ ‖laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ))‖ * ‖ζ‖⁻¹ ^ (k + 1) *
              ((∑' l : ℕ, (Nat.choose (k + l) l : ℝ) * α ^ l) * M) :=
            mul_le_mul_of_nonneg_left (tsum_mul_le_tsum_mul_tsum_of_nonneg
              (fun _ => by positivity) (fun _ => by positivity) hbin hε_sub)
              (mul_nonneg (norm_nonneg _) (pow_nonneg (inv_nonneg.mpr hζ_pos.le) _))
    rw [tsum_choose_mul_pow_real_eq k hα0.le hα1] at hinner_le
    refine hinner_le.trans_eq ?_
    have hpow_R : R ^ (k + 1) = (‖ζ‖ ^ (k + 1))⁻¹ * ((1 - α) ^ (k + 1))⁻¹ := by
      dsimp [R]; rw [mul_pow, inv_pow, inv_pow]
    rw [hpow_R, one_div]; ring
  have hf_sum : Summable f := h2d.of_norm
  have hcomm := hf_sum.tsum_comm' (fun k => (hrow k).summable) (fun l => (hcol l).summable)
  have h_lhs : -∑' l : ℕ, ((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (l + 1))
      (laurentCoeff A₀ A₁ ζ (-1) (εζ (t - l))) = ∑' l : ℕ, ∑' k : ℕ, f (k, l) := by
    rw [← tsum_neg]; exact tsum_congr fun l => (hcol l).tsum_eq.symm
  have h_rhs : ∑' k : ℕ, (-1 : ℂ) ^ (k + 1) •
      laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ)) (invBwdWeightedDiff ζ (k + 1) εζ t) =
      ∑' k : ℕ, ∑' l : ℕ, f (k, l) := tsum_congr fun k => (hrow k).tsum_eq.symm
  rw [h_lhs, h_rhs, ← hcomm]

/-- Rewriting the particular cumulation series for $0 < |\zeta| < 1$ as a sum of inverse powers
of weighted forward differences. -/
theorem particularCumulation_eq_invFwdWeightedDiff_lt_one [CompleteSpace Y]
    {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ)
    (hζ0 : 0 < ‖ζ‖) (hζ1 : ‖ζ‖ < 1) {εζ : ℤ → Y} (hε : IsSubexponentialSeries εζ) (t : ℤ) :
    ∑' m : ℕ,
      ((propagatorFinite A₀ A₁ ζ) ^ m) (laurentCoeff A₀ A₁ ζ (-1) (εζ (t + (m + 1)))) =
    ∑' k : ℕ, (-1 : ℂ) ^ (k + 1) •
      laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ))
        (invFwdWeightedDiff ζ (k + 1) εζ (t + (k + 1))) := by
  let g : ℕ × ℕ → X := fun p =>
    if p.1 ≤ p.2 then
      ((Nat.choose p.2 p.1 : ℂ) * ζ ^ (p.2 - p.1)) •
        laurentCoeff A₀ A₁ ζ (-((p.1 + 1 : ℕ) : ℤ)) (εζ (t + (p.2 + 1)))
    else 0
  have hcol : ∀ m : ℕ, HasSum (fun k : ℕ => g (k, m))
      (((propagatorFinite A₀ A₁ ζ) ^ m) (laurentCoeff A₀ A₁ ζ (-1) (εζ (t + (m + 1))))) := by
    intro m
    have hfin : HasSum (fun k : ℕ => g (k, m)) (∑ k ∈ Finset.range (m + 1), g (k, m)) :=
      hasSum_sum_of_ne_finset_zero fun k hk => by
        rw [Finset.mem_range, Nat.lt_succ_iff] at hk; dsimp [g]; rw [ite_eq_right hk]
    suffices hsum : ∑ k ∈ Finset.range (m + 1), g (k, m) =
        ((propagatorFinite A₀ A₁ ζ) ^ m) (laurentCoeff A₀ A₁ ζ (-1) (εζ (t + (m + 1)))) by
      rwa [hsum] at hfin
    have hpow := DFunLike.congr_fun
      (propagatorFinite_pow_comp_laurentCoeff_neg_one hr hsub m) (εζ (t + (m + 1)))
    simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply] at hpow
    rw [hpow]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hk; simp [g, hk]
  have hrow : ∀ k : ℕ, HasSum (fun m : ℕ => g (k, m))
      ((-1 : ℂ) ^ (k + 1) •
        laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ))
          (invFwdWeightedDiff ζ (k + 1) εζ (t + (k + 1)))) := by
    intro k
    let T : Y →L[ℂ] X := (-1 : ℂ) ^ (k + 1) • laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ))
    have h1 := ((summable_invFwdWeightedDiff hζ1 (k + 1) hε (t + (k + 1))).hasSum.const_smul
      ((-1 : ℂ) ^ (k + 1))).map T T.continuous
    have hzero_init : ∑ m ∈ Finset.range k, g (k, m) = 0 := Finset.sum_eq_zero fun m hm => by
      dsimp [g]; rw [ite_eq_right (not_le_of_gt (Finset.mem_range.mp hm))]
    have h1' : HasSum (fun r : ℕ => g (k, r + k)) ((-1 : ℂ) ^ (k + 1) •
        laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ))
          (invFwdWeightedDiff ζ (k + 1) εζ (t + (k + 1)))) := by
      rw [invFwdWeightedDiff_def]
      refine h1.congr_fun fun r => ?_
      dsimp [g, T]; rw [Nat.add_comm r k]
      simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left, smul_apply, map_smul]
      have hsign : (-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
      rw [Nat.choose_symm_add, smul_comm ((-1 : ℂ) ^ (k + 1)), smul_smul, smul_smul, mul_assoc,
        hsign, mul_one]
      congr 3; ring
    have h := (hasSum_nat_add_iff k (f := fun m : ℕ => g (k, m))).mp h1'
    rwa [hzero_init, add_zero] at h
  have h2d : Summable (fun p : ℕ × ℕ => ‖g p‖) := by
    let α : ℝ := (1 + ‖ζ‖) / 2
    have hα0 : 0 < α := by dsimp [α]; linarith
    have hα1 : α < 1 := by dsimp [α]; linarith
    have hζα : ‖ζ‖ < α := by dsimp [α]; linarith
    let β : ℝ := ‖ζ‖ / α
    have hβ0 : 0 < β := div_pos hζ0 hα0
    have hβ1 : β < 1 := (div_lt_one hα0).mpr hζα
    let γ : ℝ := (1 + β) / 2
    have hγ0 : 0 < γ := by dsimp [γ]; linarith
    have hγ1 : γ < 1 := by dsimp [γ]; linarith
    have hβγ : β ≤ γ := by dsimp [γ]; linarith
    let C : ℝ := (∑' s : ℤ, ‖εζ s‖ * γ ^ s.natAbs) * γ⁻¹ ^ t.natAbs
    let R : ℝ := (1 - α)⁻¹ * γ⁻¹
    have hR : 0 < R := by positivity
    have houter : Summable (fun k : ℕ =>
        (‖laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ))‖ * R ^ (k + 1)) * C) :=
      (summable_norm_mul_pow_succ_of_tendsto_rpow_zero
        (tendsto_norm_laurentCoeff_neg_rpow hr hsub) hR.le).mul_right C
    have hterm_r : ∀ k r : ℕ, ‖g (k, k + r)‖ ≤
        ‖laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ))‖ *
          ((Nat.choose (k + r) r : ℝ) * α ^ r *
            (‖εζ (t + ((k + 1 : ℕ) : ℤ) + r)‖ * β ^ r)) := by
      intro k r; dsimp [g]
      rw [ite_eq_left (Nat.le_add_right k r), Nat.add_sub_cancel_left, Nat.choose_symm_add,
        norm_smul, norm_mul, Complex.norm_natCast, norm_pow]
      have hζ_eq : ‖ζ‖ ^ r = α ^ r * β ^ r := by
        rw [← mul_pow]; congr 1; dsimp [β]; field_simp [hα0.ne']
      have hidx : t + ((k : ℤ) + (r : ℤ) + 1) = t + ((k + 1 : ℕ) : ℤ) + (r : ℤ) := by
        push_cast; ring
      rw [hζ_eq, hidx]
      calc (Nat.choose (k + r) r : ℝ) * (α ^ r * β ^ r) *
            ‖laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ)) (εζ (t + ((k + 1 : ℕ) : ℤ) + r))‖
            ≤ (Nat.choose (k + r) r : ℝ) * (α ^ r * β ^ r) *
                (‖laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ))‖ *
                  ‖εζ (t + ((k + 1 : ℕ) : ℤ) + r)‖) := by
              gcongr; exact (laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ))).le_opNorm _
        _ = ‖laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ))‖ *
              ((Nat.choose (k + r) r : ℝ) * α ^ r *
                (‖εζ (t + ((k + 1 : ℕ) : ℤ) + r)‖ * β ^ r)) := by ring
    have hprod_r : ∀ k : ℕ, Summable (fun r : ℕ =>
        ‖laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ))‖ *
          ((Nat.choose (k + r) r : ℝ) * α ^ r *
            (‖εζ (t + ((k + 1 : ℕ) : ℤ) + r)‖ * β ^ r))) := fun k =>
      (summable_mul_of_nonneg (fun _ => by positivity) (fun _ => by positivity)
        (summable_choose_mul_pow_real k hα0.le hα1)
        (hε.summable_norm_mul_pow_add (t + ((k + 1 : ℕ) : ℤ)) ⟨hβ0.le, hβ1⟩)).mul_left
        ‖laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ))‖
    have hcol_norm : ∀ k : ℕ, Summable (fun m : ℕ => ‖g (k, m)‖) := fun k =>
      (summable_nat_add_iff k).mp ((Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (hterm_r k) (hprod_r k)).congr fun r => by rw [Nat.add_comm])
    refine (summable_prod_of_nonneg (f := fun p : ℕ × ℕ => ‖g p‖) fun _ => norm_nonneg _).mpr
      ⟨hcol_norm,
        Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) (fun k => ?_) houter⟩
    have hshift_sum : HasSum (fun r : ℕ => ‖g (k, k + r)‖) (∑' m : ℕ, ‖g (k, m)‖) := by
      have hzero_init : ∑ m ∈ Finset.range k, ‖g (k, m)‖ = 0 :=
        Finset.sum_eq_zero fun m hm => by
          dsimp [g]; rw [ite_eq_right (not_le_of_gt (Finset.mem_range.mp hm)), norm_zero]
      exact ((hasSum_nat_add_iff k (f := fun m : ℕ => ‖g (k, m)‖)).mpr
        (by rw [hzero_init, add_zero]; exact (hcol_norm k).hasSum)).congr_fun fun r => by
        rw [Nat.add_comm]
    rw [← hshift_sum.tsum_eq]
    have hbin := summable_choose_mul_pow_real k hα0.le hα1
    have hε_add := hε.summable_norm_mul_pow_add (t + ((k + 1 : ℕ) : ℤ)) ⟨hβ0.le, hβ1⟩
    have hM_le : ∑' r : ℕ, ‖εζ (t + ((k + 1 : ℕ) : ℤ) + r)‖ * β ^ r ≤ C * γ⁻¹ ^ (k + 1) := by
      have hterm_ε : ∀ r : ℕ, ‖εζ (t + ((k + 1 : ℕ) : ℤ) + r)‖ * β ^ r ≤
          (γ⁻¹ ^ t.natAbs * γ⁻¹ ^ (k + 1)) *
            (‖εζ (t + ((k + 1 : ℕ) : ℤ) + r)‖ * γ ^ (t + ((k + 1 : ℕ) : ℤ) + r).natAbs) := by
        intro r
        have habs : (t + ((k + 1 : ℕ) : ℤ) + (r : ℤ)).natAbs ≤ r + t.natAbs + (k + 1) := by
          push_cast; omega
        have hpow : β ^ r ≤ (γ⁻¹ ^ t.natAbs * γ⁻¹ ^ (k + 1)) *
            γ ^ (t + ((k + 1 : ℕ) : ℤ) + (r : ℤ)).natAbs := by
          have hinv1 : γ⁻¹ ^ t.natAbs * γ ^ t.natAbs = 1 := by
            rw [← mul_pow, inv_mul_cancel₀ hγ0.ne', one_pow]
          have hinv2 : γ⁻¹ ^ (k + 1) * γ ^ (k + 1) = 1 := by
            rw [← mul_pow, inv_mul_cancel₀ hγ0.ne', one_pow]
          have hcancel : γ ^ r = (γ⁻¹ ^ t.natAbs * γ⁻¹ ^ (k + 1)) *
              (γ ^ r * γ ^ t.natAbs * γ ^ (k + 1)) := by
            calc γ ^ r = γ ^ r * (γ⁻¹ ^ t.natAbs * γ ^ t.natAbs) *
                  (γ⁻¹ ^ (k + 1) * γ ^ (k + 1)) := by rw [hinv1, hinv2, mul_one, mul_one]
              _ = _ := by ring
          have hpow_add : γ ^ (r + t.natAbs + (k + 1)) = γ ^ r * γ ^ t.natAbs * γ ^ (k + 1) := by
            rw [pow_add γ (r + t.natAbs) (k + 1), pow_add γ r t.natAbs]
          calc β ^ r ≤ γ ^ r := pow_le_pow_left₀ hβ0.le hβγ r
            _ = (γ⁻¹ ^ t.natAbs * γ⁻¹ ^ (k + 1)) * γ ^ (r + t.natAbs + (k + 1)) := by
                  rw [hcancel, hpow_add]
            _ ≤ _ := mul_le_mul_of_nonneg_left
                  (pow_le_pow_of_le_one hγ0.le hγ1.le habs) (by positivity)
        calc ‖εζ (t + ((k + 1 : ℕ) : ℤ) + r)‖ * β ^ r
              ≤ ‖εζ (t + ((k + 1 : ℕ) : ℤ) + r)‖ *
                  ((γ⁻¹ ^ t.natAbs * γ⁻¹ ^ (k + 1)) *
                    γ ^ (t + ((k + 1 : ℕ) : ℤ) + (r : ℤ)).natAbs) :=
                mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
          _ = _ := by ring
      let idx : ℕ → ℤ := fun r => t + ((k + 1 : ℕ) : ℤ) + (r : ℤ)
      have hinj : Function.Injective idx := fun a b hab => by dsimp [idx] at hab; omega
      have hcomp := (hε γ ⟨hγ0, hγ1⟩).comp_injective hinj
      have htsum_le : ∑' r : ℕ, ‖εζ (idx r)‖ * γ ^ (idx r).natAbs ≤
          ∑' s : ℤ, ‖εζ s‖ * γ ^ s.natAbs := by
        refine Real.tsum_le_of_sum_le (fun _ => by positivity) fun u => ?_
        have hsum_img : ∑ s ∈ u.image idx, ‖εζ s‖ * γ ^ s.natAbs =
            ∑ r ∈ u, ‖εζ (idx r)‖ * γ ^ (idx r).natAbs :=
          Finset.sum_image fun _ _ _ _ h => hinj h
        rw [← hsum_img]
        exact (hε γ ⟨hγ0, hγ1⟩).sum_le_tsum (u.image idx) (fun _ _ => by positivity)
      calc ∑' r : ℕ, ‖εζ (t + ((k + 1 : ℕ) : ℤ) + r)‖ * β ^ r
            ≤ ∑' r : ℕ, (γ⁻¹ ^ t.natAbs * γ⁻¹ ^ (k + 1)) *
                (‖εζ (idx r)‖ * γ ^ (idx r).natAbs) :=
              hε_add.tsum_le_tsum hterm_ε (hcomp.mul_left _)
        _ = (γ⁻¹ ^ t.natAbs * γ⁻¹ ^ (k + 1)) *
              ∑' r : ℕ, ‖εζ (idx r)‖ * γ ^ (idx r).natAbs := tsum_mul_left
        _ ≤ (γ⁻¹ ^ t.natAbs * γ⁻¹ ^ (k + 1)) * ∑' s : ℤ, ‖εζ s‖ * γ ^ s.natAbs :=
            mul_le_mul_of_nonneg_left htsum_le (by positivity)
        _ = C * γ⁻¹ ^ (k + 1) := by dsimp [C]; ring
    calc ∑' r : ℕ, ‖g (k, k + r)‖
          ≤ ∑' r : ℕ, ‖laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ))‖ *
              ((Nat.choose (k + r) r : ℝ) * α ^ r *
                (‖εζ (t + ((k + 1 : ℕ) : ℤ) + r)‖ * β ^ r)) :=
            hshift_sum.summable.tsum_le_tsum (hterm_r k) (hprod_r k)
      _ = ‖laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ))‖ *
            ∑' r : ℕ, (Nat.choose (k + r) r : ℝ) * α ^ r *
              (‖εζ (t + ((k + 1 : ℕ) : ℤ) + r)‖ * β ^ r) := tsum_mul_left
      _ ≤ ‖laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ))‖ *
            ((∑' r : ℕ, (Nat.choose (k + r) r : ℝ) * α ^ r) *
              (∑' r : ℕ, ‖εζ (t + ((k + 1 : ℕ) : ℤ) + r)‖ * β ^ r)) :=
          mul_le_mul_of_nonneg_left (tsum_mul_le_tsum_mul_tsum_of_nonneg
            (fun _ => by positivity) (fun _ => by positivity) hbin hε_add) (norm_nonneg _)
      _ ≤ ‖laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ))‖ *
            ((1 / (1 - α) ^ (k + 1)) * (C * γ⁻¹ ^ (k + 1))) := by
          rw [tsum_choose_mul_pow_real_eq k hα0.le hα1]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM_le (by positivity))
            (norm_nonneg _)
      _ = (‖laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ))‖ * R ^ (k + 1)) * C := by
          rw [one_div, ← inv_pow]; dsimp [R]; rw [mul_pow]; ring
  have hg_sum : Summable g := h2d.of_norm
  have hcomm := hg_sum.tsum_comm' (fun k => (hrow k).summable) (fun m => (hcol m).summable)
  have h_lhs : ∑' m : ℕ, ((propagatorFinite A₀ A₁ ζ) ^ m)
      (laurentCoeff A₀ A₁ ζ (-1) (εζ (t + (m + 1)))) = ∑' m : ℕ, ∑' k : ℕ, g (k, m) :=
    tsum_congr fun m => (hcol m).tsum_eq.symm
  have h_rhs : ∑' k : ℕ, (-1 : ℂ) ^ (k + 1) •
      laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ))
        (invFwdWeightedDiff ζ (k + 1) εζ (t + (k + 1))) =
      ∑' k : ℕ, ∑' m : ℕ, g (k, m) := tsum_congr fun k => (hrow k).tsum_eq.symm
  rw [h_lhs, h_rhs, ← hcomm]

/-- Rewriting the forward-branch particular cumulation sum for $|\zeta| = 1$ and $t > t_0$
in terms of truncated inverse weighted backward differences. -/
theorem particularCumulation_eq_invBwdWeightedDiff_unit_pos {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ)
    (hζ : ‖ζ‖ = 1) (εζ : ℤ → Y) (t₀ t : ℤ) :
    -∑ l ∈ Finset.range (t - t₀).toNat,
      ((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (l + 1))
        (laurentCoeff A₀ A₁ ζ (-1) (εζ (t - l))) =
    ∑' k : ℕ, (-1 : ℂ) ^ (k + 1) •
      laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ))
        (invBwdWeightedDiff ζ (k + 1) (truncInnovationPos εζ t₀) t) := by
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ]; exact one_ne_zero)
  let f : ℕ → ℕ → X := fun l k => (-1 : ℂ) ^ (k + 1) •
    (((Nat.choose (k + l) l : ℂ) * ζ ^ (-((k + 1 : ℕ) : ℤ) - (l : ℤ))) •
      laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ)) (εζ (t - l)))
  have hrow : ∀ l : ℕ, HasSum (fun k : ℕ => f l k)
      (-(((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (l + 1))
        (laurentCoeff A₀ A₁ ζ (-1) (εζ (t - l))))) := by
    intro l
    let eval := -(ContinuousLinearMap.apply ℂ X (laurentCoeff A₀ A₁ ζ (-1) (εζ (t - l))))
    refine ((hasSum_ringInverse_propagatorFinite_pow hr hsub hζ_ne l).map eval
      eval.continuous).congr_fun fun k => ?_
    dsimp [f, eval]; rw [laurentCoeff_neg_eq_pow hr hsub k]
    simp only [neg_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.comp_apply, smul_apply, pow_succ (-1 : ℂ), mul_neg_one, smul_smul]
    rw [← neg_smul]; congr 1
    have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num
    rw [Nat.add_comm k l, Nat.choose_symm_add]
    calc -(-1) ^ k * ((Nat.choose (l + k) k : ℂ) * ζ ^ (-((k + 1 : ℕ) : ℤ) - (l : ℤ)) * (-1) ^ k)
          = -((Nat.choose (l + k) k : ℂ) * ζ ^ (-((k + 1 : ℕ) : ℤ) - (l : ℤ)) *
              ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k)) := by ring
      _ = -((Nat.choose (l + k) k : ℂ) * ζ ^ (-((l : ℤ) + 1 + k))) := by
            rw [hsign, mul_one]; congr 1; congr 1; congr 1; push_cast; ring
  have hswap : HasSum (fun k : ℕ => ∑ l ∈ Finset.range (t - t₀).toNat, f l k)
      (-∑ l ∈ Finset.range (t - t₀).toNat,
        ((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (l + 1))
          (laurentCoeff A₀ A₁ ζ (-1) (εζ (t - l)))) := by
    simpa [Finset.sum_neg_distrib] using
      hasSum_sum (s := Finset.range (t - t₀).toNat) (fun l _ => hrow l)
  rw [← hswap.tsum_eq]
  refine tsum_congr fun k => ?_
  rw [invBwdWeightedDiff_truncInnovationPos_eq_sum]
  simp only [Nat.add_sub_cancel, map_sum, map_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => rfl

/-- Rewriting the backward-branch particular cumulation sum for $|\zeta| = 1$ and $t < t_0$
in terms of truncated inverse weighted forward differences. -/
theorem particularCumulation_eq_invFwdWeightedDiff_unit_neg {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ)
    (hζ : ‖ζ‖ = 1) (εζ : ℤ → Y) (t₀ t : ℤ) :
    ∑ m ∈ Finset.range (t₀ - t).toNat,
      ((propagatorFinite A₀ A₁ ζ) ^ m) (laurentCoeff A₀ A₁ ζ (-1) (εζ (t + (m + 1)))) =
    ∑' k : ℕ, (-1 : ℂ) ^ (k + 1) •
      laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ))
        (invFwdWeightedDiff ζ (k + 1) (truncInnovationNeg εζ t₀) (t + (k + 1))) := by
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ]; exact one_ne_zero)
  let N : ℕ := (t₀ - t).toNat
  rw [tsum_eq_sum (s := Finset.range N) fun k hk => by
    rw [Finset.mem_range, not_lt] at hk
    have hgt : t₀ < t + ((k + 1 : ℕ) : ℤ) := by dsimp [N] at hk; omega
    have hidx_k : t + ((k : ℤ) + 1) = t + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hidx_k, invFwdWeightedDiff_truncInnovationNeg_eq_zero_of_gt ζ (k + 1) εζ hgt, map_zero,
      smul_zero]]
  have h_lhs : ∑ m ∈ Finset.range N,
      ((propagatorFinite A₀ A₁ ζ) ^ m) (laurentCoeff A₀ A₁ ζ (-1) (εζ (t + (m + 1)))) =
      ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range (m + 1),
        ((Nat.choose m k : ℂ) * ζ ^ (m - k)) •
          laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ)) (εζ (t + (m + 1))) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    simpa only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply] using
      DFunLike.congr_fun
        (propagatorFinite_pow_comp_laurentCoeff_neg_one hr hsub m) (εζ (t + (m + 1)))
  have h_rhs : ∑ k ∈ Finset.range N, (-1 : ℂ) ^ (k + 1) •
      laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ))
        (invFwdWeightedDiff ζ (k + 1) (truncInnovationNeg εζ t₀) (t + (k + 1))) =
      ∑ k ∈ Finset.range N, ∑ r' ∈ Finset.range (N - k),
        ((Nat.choose (k + r') k : ℂ) * ζ ^ r') •
          laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ)) (εζ (t + (k + r' + 1))) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkN : k < N := Finset.mem_range.mp hk
    rw [show t + ((k : ℤ) + 1) = t + ((k + 1 : ℕ) : ℤ) by push_cast; ring,
      invFwdWeightedDiff_truncInnovationNeg_eq_sum,
      show (t₀ + 1 - (t + ((k + 1 : ℕ) : ℤ))).toNat = N - k by dsimp [N] at hkN ⊢; omega,
      Nat.add_sub_cancel, map_smul, map_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r' _ => ?_
    have hsign : (-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
    rw [Nat.choose_symm_add, map_smul, smul_smul, smul_smul, ← mul_assoc, hsign, one_mul,
      show t + ((k + 1 : ℕ) : ℤ) + (r' : ℤ) = t + ((k : ℤ) + (r' : ℤ) + 1) by push_cast; ring]
  rw [h_lhs, h_rhs]; simp_rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p => ⟨p.2, p.1 - p.2⟩) (fun p => ⟨p.1 + p.2, p.1⟩)
    (fun p hp => by simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega)
    (fun p hp => by simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega)
    (fun p hp => by
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      simp [Nat.add_sub_of_le (Nat.lt_succ_iff.mp hp.2)])
    (fun _ _ => by ext <;> simp)
    (fun p hp => by
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      have hle := Nat.lt_succ_iff.mp hp.2
      dsimp only
      rw [← Nat.add_sub_of_le hle, Nat.add_sub_cancel_left]
      congr 3)

end CumulationIdentities

end Papers.arxiv_2609_17960
