module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinbiao Wang, Yuxuan Du, Dacheng Tao,
   "Learnable yet not simulable: a quantum resource theory of learning models",
   arXiv:2608.02325, https://arxiv.org/abs/2608.02325. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02325.Defs
public import Papers.arxiv_2608_02325.SurrogateBound

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sample Complexity Upper Bound for Low-DSE Learning (`arXiv:2608.02325`)

This module proves the upper bound of Lemma 1 (`mt:thm:general_ML_complexity`, Eq. (6),
`main.tex` L282–289): for any bounded-DSE circuit class $\mathcal{U}_\lambda$ with
$\mathcal{M}^{(1)}[O(\bx; U)] \le \mathcal{M}_\lambda$, an empirical risk minimizer over a
clipped $s$-sparse trigonometric covering net of model dimension
$s = \lfloor 2^{12\nu_f \mathcal{M}_\lambda / \epsilon} \rfloor$ achieves
$\mathsf{R}(\hat{h}) \le \epsilon$ with probability at least $1 - \delta$ using
$$n = \mathcal{O}\!\left(\frac{2^{12\nu_f \mathcal{M}_\lambda / \epsilon}
  (d \ln 3 + 1 + \ln(1 + 2\sqrt{12/\epsilon})) + \ln(2/\delta)}{\epsilon}\right)$$
$m$-shot incoherent training samples.

## Main definitions

* `Papers.arxiv_2608_02325.clipUnit`: clipping map $y \mapsto \max(-1, \min(1, y))$ onto
  $[-1, 1]$.
* `Papers.arxiv_2608_02325.sparseTrigPredictor`: clipped $s$-sparse trigonometric surrogate
  parameterized by mode selections `t : Fin s → Option (FreqVec d)` and normalized Euclidean
  weights `w : EuclideanSpace ℝ (Fin s)`.
* `Papers.arxiv_2608_02325.empSqRisk`: empirical squared risk $\hat{R}_n(h)$ on $n$ training
  samples.

## Main results

* `exists_l2_ball_net`: volume-packing $\gamma$-net of the unit ball in $\mathbb{R}^s$ of size
  $\le (1 + 2 / \gamma)^s$.
* `excess_risk_lower_tail`, `excess_risk_upper_tail`: fast-rate product-space Bernstein tail
  bounds for clipped excess squared loss $\Delta_h$.
* `lemma_sample_complexity_upper_bound`: full upper bound of Lemma 1 with model dimension
  $s \le 2^{12\nu_f \mathcal{M}_\lambda / \epsilon}$ and fast-rate $1/\epsilon$ sample complexity.
-/

public section

namespace Papers.arxiv_2608_02325

open Finset MeasureTheory ProbabilityTheory Metric
open scoped BigOperators ENNReal

/-! ### 1. Volume-packing $\gamma$-net of the Euclidean unit ball -/

/-- Volume-packing covering number of the closed unit Euclidean ball in $\mathbb{R}^s$:
for any $s \in \mathbb{N}$ and $\gamma > 0$, there exists a nonempty finite $\gamma$-net of
size at most $(1 + 2 / \gamma)^s$. -/
theorem exists_l2_ball_net (s : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ net : Finset (EuclideanSpace ℝ (Fin s)),
      net.Nonempty ∧
      (net.card : ℝ) ≤ (1 + 2 / γ) ^ s ∧
      ∀ v : EuclideanSpace ℝ (Fin s), ‖v‖ ≤ 1 → ∃ w ∈ net, ‖v - w‖ ≤ γ := by
  classical
  by_cases hs : s = 0
  · subst hs
    refine ⟨{0}, Finset.singleton_nonempty 0, by simp, fun v _ => ⟨0, Finset.mem_singleton_self 0,
      ?_⟩⟩
    have hv0 : v = 0 := by ext i; exact Fin.elim0 i
    rw [hv0, sub_zero, norm_zero]
    exact hγ.le
  · have hs_pos : 0 < s := Nat.pos_of_ne_zero hs
    have : Nonempty (Fin s) := ⟨⟨0, hs_pos⟩⟩
    have : Nontrivial (EuclideanSpace ℝ (Fin s)) := by
      refine ⟨0, EuclideanSpace.single ⟨0, hs_pos⟩ 1, ?_⟩
      intro h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin s) => v.ofLp ⟨0, hs_pos⟩) h
      simp at h0
    let IsSep (S : Finset (EuclideanSpace ℝ (Fin s))) : Prop :=
      (∀ x ∈ S, ‖x‖ ≤ 1) ∧ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → γ < ‖x - y‖)
    have hcard_le : ∀ S : Finset (EuclideanSpace ℝ (Fin s)), IsSep S →
        (S.card : ℝ) ≤ (1 + 2 / γ) ^ s := by
      intro S ⟨hball, hsep⟩
      have hdisj : Set.PairwiseDisjoint (S : Set (EuclideanSpace ℝ (Fin s)))
          (fun x => Metric.ball x (γ / 2)) := by
        intro x hx y hy hne
        rw [Function.onFun, Set.disjoint_left]
        intro z hzx hzy
        have hlt := hsep x hx y hy hne
        have h1 : ‖x - z‖ < γ / 2 := by simpa [dist_eq_norm, norm_sub_rev] using hzx
        have h2 : ‖z - y‖ < γ / 2 := by simpa [dist_eq_norm] using hzy
        have htri : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := by
          have : x - y = (x - z) + (z - y) := by abel
          rw [this]; exact norm_add_le _ _
        linarith
      have hsub : (⋃ x ∈ S, Metric.ball x (γ / 2)) ⊆
          Metric.ball (0 : EuclideanSpace ℝ (Fin s)) (1 + γ / 2) := by
        intro z hz
        simp only [Set.mem_iUnion, Metric.mem_ball, dist_zero_right] at hz ⊢
        obtain ⟨x, hxS, hzx⟩ := hz
        have hx1 : ‖x‖ ≤ 1 := hball x hxS
        have hzx' : ‖z - x‖ < γ / 2 := by simpa [dist_eq_norm] using hzx
        have htri : ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by
          calc
            ‖z‖ = ‖(z - x) + x‖ := by congr 1; abel
            _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
        linarith
      have hmeas_union :
          ∑ x ∈ S, volume (Metric.ball x (γ / 2)) ≤
            volume (Metric.ball (0 : EuclideanSpace ℝ (Fin s)) (1 + γ / 2)) := by
        rw [← MeasureTheory.measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)]
        exact measure_mono hsub
      have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin s)) = s := finrank_euclideanSpace_fin
      have hvol_small : ∀ x : EuclideanSpace ℝ (Fin s),
          volume (Metric.ball x (γ / 2)) =
            ENNReal.ofReal ((γ / 2) ^ s) *
              volume (Metric.ball (0 : EuclideanSpace ℝ (Fin s)) 1) := fun x => by
        rw [Measure.addHaar_ball (μ := volume) x (by positivity), hfr]
      have hvol_big :
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin s)) (1 + γ / 2)) =
            ENNReal.ofReal ((1 + γ / 2) ^ s) *
              volume (Metric.ball (0 : EuclideanSpace ℝ (Fin s)) 1) := by
        rw [Measure.addHaar_ball (μ := volume) 0 (by positivity), hfr]
      simp_rw [hvol_small, hvol_big, Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hmeas_union
      have hball_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin s)) 1) :=
        Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)
      have hball_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin s)) 1) ≠ ⊤ :=
        measure_ball_lt_top.ne
      have hcoef_le :
          (S.card : ℝ≥0∞) * ENNReal.ofReal ((γ / 2) ^ s) ≤ ENNReal.ofReal ((1 + γ / 2) ^ s) :=
        (ENNReal.mul_le_mul_iff_left hball_pos.ne' hball_top).mp hmeas_union
      have hcast_lhs : (S.card : ℝ≥0∞) * ENNReal.ofReal ((γ / 2) ^ s) =
          ENNReal.ofReal ((S.card : ℝ) * (γ / 2) ^ s) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      rw [hcast_lhs] at hcoef_le
      have hreal : (S.card : ℝ) * (γ / 2) ^ s ≤ (1 + γ / 2) ^ s :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcoef_le
      have hdiv := (le_div_iff₀ (by positivity : 0 < (γ / 2) ^ s)).mpr hreal
      have hrhs : (1 + γ / 2) ^ s / (γ / 2) ^ s = (1 + 2 / γ) ^ s := by
        rw [← div_pow]
        congr 1
        field_simp [hγ.ne']
        ring
      rwa [hrhs] at hdiv
    let M : ℕ := Nat.floor ((1 + 2 / γ) ^ s)
    let P (k : ℕ) : Prop := ∃ S : Finset (EuclideanSpace ℝ (Fin s)), IsSep S ∧ S.card = k
    have hP0 : P 0 := ⟨∅, ⟨fun _ h => absurd h (Finset.notMem_empty _),
      fun _ h => absurd h (Finset.notMem_empty _)⟩, Finset.card_empty⟩
    have hle_M : ∀ S : Finset (EuclideanSpace ℝ (Fin s)), IsSep S → S.card ≤ M := fun S hS =>
      Nat.le_floor (hcard_le S hS)
    let k₀ := Nat.findGreatest P M
    have hk₀ : P k₀ := Nat.findGreatest_spec (Nat.zero_le M) hP0
    obtain ⟨S, hS_sep, hS_card⟩ := hk₀
    have hcov : ∀ v : EuclideanSpace ℝ (Fin s), ‖v‖ ≤ 1 → ∃ w ∈ S, ‖v - w‖ ≤ γ := by
      intro v hv
      by_contra hno
      push Not at hno
      have hv_not : v ∉ S := fun hvS => by
        have := hno v hvS; simp at this; linarith
      have hins_sep : IsSep (insert v S) := by
        refine ⟨fun x hx => ?_, fun x hx y hy hne => ?_⟩
        · rcases Finset.mem_insert.mp hx with rfl | hxS
          · exact hv
          · exact hS_sep.1 x hxS
        · rcases Finset.mem_insert.mp hx with rfl | hxS <;>
            rcases Finset.mem_insert.mp hy with rfl | hyS
          · exact absurd rfl hne
          · exact hno y hyS
          · rw [norm_sub_rev]; exact hno x hxS
          · exact hS_sep.2 x hxS y hyS hne
      have hins_card : (insert v S).card = k₀ + 1 := by
        rw [Finset.card_insert_of_notMem hv_not, hS_card]
      have hk1_le : k₀ + 1 ≤ M := by
        rw [← hins_card]; exact hle_M _ hins_sep
      exact Nat.findGreatest_is_greatest (Nat.lt_succ_self k₀) hk1_le ⟨insert v S, hins_sep,
        hins_card⟩
    have hSne : S.Nonempty := by
      obtain ⟨w, hwS, _⟩ := hcov 0 (by simp)
      exact ⟨w, hwS⟩
    exact ⟨S, hSne, hcard_le S hS_sep, hcov⟩

/-! ### 2. Clipped $s$-sparse trigonometric hypothesis class -/

/-- Clipping map projecting $\mathbb{R}$ onto $[-1, 1]$. -/
def clipUnit (y : ℝ) : ℝ := max (-1) (min 1 y)

theorem abs_clipUnit_le_one (y : ℝ) : |clipUnit y| ≤ 1 := by
  unfold clipUnit
  rw [abs_le]
  constructor
  · exact le_max_left (-1) _
  · exact max_le (by norm_num) (min_le_left 1 y)

theorem clipUnit_sq_sub_le {z : ℝ} (hz : |z| ≤ 1) (y : ℝ) :
    (clipUnit y - z) ^ 2 ≤ (y - z) ^ 2 := by
  unfold clipUnit
  have ⟨hz1, hz2⟩ := abs_le.mp hz
  by_cases h1 : y ≤ 1
  · rw [min_eq_right h1]
    by_cases h2 : -1 ≤ y
    · rw [max_eq_right h2]
    · push Not at h2
      rw [max_eq_left h2.le]
      nlinarith
  · push Not at h1
    rw [min_eq_left h1.le, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
    nlinarith

@[fun_prop]
theorem continuous_clipUnit : Continuous clipUnit := by
  unfold clipUnit; fun_prop

/-- Unclipped $s$-sparse trigonometric linear combination parameterized by mode selection
`t : Fin s → Option (FreqVec d)` and normalized Euclidean weights `w : EuclideanSpace ℝ (Fin s)`. -/
noncomputable def rawSparseTrig {d s : ℕ} (t : Fin s → Option (FreqVec d))
    (w : EuclideanSpace ℝ (Fin s)) (x : Fin d → ℝ) : ℝ :=
  ∑ j : Fin s, match t j with
    | none => 0
    | some ω => (Real.sqrt 2) ^ hammingWeight ω * w.ofLp j * trigBasis ω x

/-- Clipped $s$-sparse trigonometric predictor bounded in $[-1, 1]$ (model dimension at most $s$).
-/
noncomputable def sparseTrigPredictor {d s : ℕ} (t : Fin s → Option (FreqVec d))
    (w : EuclideanSpace ℝ (Fin s)) (x : Fin d → ℝ) : ℝ :=
  clipUnit (rawSparseTrig t w x)

theorem abs_sparseTrigPredictor_le_one {d s : ℕ} (t : Fin s → Option (FreqVec d))
    (w : EuclideanSpace ℝ (Fin s)) (x : Fin d → ℝ) :
    |sparseTrigPredictor t w x| ≤ 1 :=
  abs_clipUnit_le_one _

@[fun_prop]
theorem continuous_rawSparseTrig {d s : ℕ} (t : Fin s → Option (FreqVec d))
    (w : EuclideanSpace ℝ (Fin s)) :
    Continuous (rawSparseTrig t w) := by
  unfold rawSparseTrig
  have hterm : ∀ j : Fin s, Continuous fun x : Fin d → ℝ =>
      match t j with
      | none => 0
      | some ω => (Real.sqrt 2) ^ hammingWeight ω * w.ofLp j * trigBasis ω x := fun j => by
    cases t j with
    | none => exact continuous_const
    | some ω => fun_prop
  fun_prop

@[fun_prop]
theorem continuous_sparseTrigPredictor {d s : ℕ} (t : Fin s → Option (FreqVec d))
    (w : EuclideanSpace ℝ (Fin s)) :
    Continuous (sparseTrigPredictor t w) := by
  unfold sparseTrigPredictor
  fun_prop

/-- Empirical squared risk $\hat{R}_n(h) = \frac{1}{n} \sum_{i=1}^n (h(\bx^{(i)}) - y^{(i)})^2$
on $n$ training samples. -/
noncomputable def empSqRisk {d m n : ℕ} (f : (Fin d → ℝ) → ℝ)
    (h : (Fin d → ℝ) → ℝ) (T : Fin n → SamplePoint d m) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (h (T i).1 - mShotLabel f (T i)) ^ 2

/-! ### 3. Fast-rate product-space Bernstein tail bounds for clipped excess risk -/

private theorem exp_le_one_add_add_sq {u : ℝ} (hu : u ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  by_cases h0 : 0 ≤ u
  · have hb := Real.exp_bound' h0 hu (n := 2) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, zero_add, pow_zero,
      pow_one, div_one, Nat.cast_one, Nat.cast_ofNat] at hb
    nlinarith [sq_nonneg u]
  · push Not at h0
    set v : ℝ := -u
    have hv : 0 ≤ v := by dsimp only [v]; linarith
    have hexp_ge : 1 + v + v ^ 2 / 2 ≤ Real.exp v := by
      have h := Real.sum_le_exp_of_nonneg hv 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, zero_add, pow_zero,
        pow_one, div_one, Nat.cast_one] at h
      linarith
    have hpoly_pos : 0 < 1 - v + v ^ 2 := by nlinarith [sq_nonneg (v - 1 / 2)]
    have hprod : 1 ≤ Real.exp v * (1 - v + v ^ 2) := by
      have h1 : (1 + v + v ^ 2 / 2) * (1 - v + v ^ 2) = 1 + v ^ 2 / 2 + v ^ 3 / 2 + v ^ 4 / 2 := by
        ring
      have hge1 : 1 ≤ (1 + v + v ^ 2 / 2) * (1 - v + v ^ 2) := by
        rw [h1]
        linarith [show 0 ≤ v ^ 2 / 2 + v ^ 3 / 2 + v ^ 4 / 2 by positivity]
      exact hge1.trans (mul_le_mul_of_nonneg_right hexp_ge hpoly_pos.le)
    have hneg : Real.exp u = (Real.exp v)⁻¹ := by
      dsimp only [v]; rw [Real.exp_neg, inv_inv]
    rw [hneg]
    have hdiv := (inv_le_iff_one_le_mul₀' (Real.exp_pos v)).mpr hprod
    have heq : 1 - v + v ^ 2 = 1 + u + u ^ 2 := by dsimp only [v]; ring
    rwa [heq] at hdiv

private theorem excess_loss_moments {d m : ℕ} (hm : 0 < m)
    {f h : (Fin d → ℝ) → ℝ} (hf_meas : Measurable f) (hh_meas : Measurable h)
    (hf_bd : ∀ x, |f x| ≤ 1) (hh_bd : ∀ x, |h x| ≤ 1) :
    let Δ : SamplePoint d m → ℝ := fun s =>
      (h s.1 - mShotLabel f s) ^ 2 - (f s.1 - mShotLabel f s) ^ 2
    (∀ s, |Δ s| ≤ 4) ∧
    Measurable Δ ∧
    Integrable Δ (singleSampleMeasure d m) ∧
    Integrable (fun s => Δ s ^ 2) (singleSampleMeasure d m) ∧
    (∫ s, Δ s ∂(singleSampleMeasure d m) = expectedRisk (unifBoxMeasure d) f h) ∧
    (∫ s, Δ s ^ 2 ∂(singleSampleMeasure d m) ≤ 16 * expectedRisk (unifBoxMeasure d) f h) := by
  intro Δ
  have hΔ_bd : ∀ s, |Δ s| ≤ 4 := fun s => by
    dsimp only [Δ]
    have h1 : |h s.1 - mShotLabel f s| ≤ 2 :=
      (abs_sub _ _).trans (by linarith [hh_bd s.1, abs_mShotLabel_le_one hm f s])
    have h2 : |f s.1 - mShotLabel f s| ≤ 2 :=
      (abs_sub _ _).trans (by linarith [hf_bd s.1, abs_mShotLabel_le_one hm f s])
    have hs1 : (h s.1 - mShotLabel f s) ^ 2 ≤ 4 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (h s.1 - mShotLabel f s)]
    have hs2 : (f s.1 - mShotLabel f s) ^ 2 ≤ 4 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (f s.1 - mShotLabel f s)]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (h s.1 - mShotLabel f s), sq_nonneg (f s.1 -
      mShotLabel f s)]
  have hΔ_meas : Measurable Δ :=
    (((hh_meas.comp measurable_fst).sub (measurable_mShotLabel hf_meas)).pow_const 2).sub
      (((hf_meas.comp measurable_fst).sub (measurable_mShotLabel hf_meas)).pow_const 2)
  have hΔ_int : Integrable Δ (singleSampleMeasure d m) :=
    Integrable.of_bound hΔ_meas.aestronglyMeasurable 4
      (Filter.Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hΔ_bd s)
  have hΔ2_int : Integrable (fun s => Δ s ^ 2) (singleSampleMeasure d m) :=
    Integrable.of_bound (hΔ_meas.pow_const 2).aestronglyMeasurable 16
      (Filter.Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        nlinarith [hΔ_bd s, abs_nonneg (Δ s)])
  refine ⟨hΔ_bd, hΔ_meas, hΔ_int, hΔ2_int, ?_, ?_⟩
  · rw [singleSampleMeasure_eq] at hΔ_int ⊢
    rw [MeasureTheory.integral_prod Δ hΔ_int, expectedRisk_eq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hfactor : ∀ u : Fin m → ℝ,
        Δ (x, u) = (h x - f x) * (h x + f x) - 2 * (h x - f x) * mShotLabel f (x, u) := fun u => by
      dsimp only [Δ]; ring
    simp_rw [hfactor]
    have hml_int : Integrable (fun u => mShotLabel f (x, u)) (shotNoiseMeasure m) :=
      Integrable.of_bound
        ((measurable_mShotLabel hf_meas).comp
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs]; exact abs_mShotLabel_le_one hm f _)
    rw [integral_sub (integrable_const _) (hml_int.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul, integral_mShotLabel_eq hm (hf_bd x)]
    ring
  · have hpt : ∀ s : SamplePoint d m, Δ s ^ 2 ≤ 16 * (h s.1 - f s.1) ^ 2 := fun s => by
      have hfac : Δ s = (h s.1 - f s.1) * (h s.1 + f s.1 - 2 * mShotLabel f s) := by
        dsimp only [Δ]; ring
      have hlin : |h s.1 + f s.1 - 2 * mShotLabel f s| ≤ 4 := by
        have h1 := hh_bd s.1
        have h2 := hf_bd s.1
        have h3 := abs_mShotLabel_le_one hm f s
        rw [abs_le] at h1 h2 h3 ⊢
        constructor <;> linarith
      have hsq : (h s.1 + f s.1 - 2 * mShotLabel f s) ^ 2 ≤ 16 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (h s.1 + f s.1 - 2 * mShotLabel f s)]
      rw [hfac, mul_pow]
      nlinarith [sq_nonneg (h s.1 - f s.1)]
    have hrhs_int : Integrable (fun s : SamplePoint d m => 16 * (h s.1 - f s.1) ^ 2)
        (singleSampleMeasure d m) := by
      refine Integrable.of_bound
        ((measurable_const.mul (((hh_meas.comp measurable_fst).sub
          (hf_meas.comp measurable_fst)).pow_const 2)).aestronglyMeasurable) 64 ?_
      filter_upwards with s
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hsub : |h s.1 - f s.1| ≤ 2 := (abs_sub _ _).trans (by linarith [hh_bd s.1, hf_bd s.1])
      rw [← sq_abs]
      nlinarith [abs_nonneg (h s.1 - f s.1)]
    calc
      ∫ s, Δ s ^ 2 ∂(singleSampleMeasure d m)
        ≤ ∫ s, 16 * (h s.1 - f s.1) ^ 2 ∂(singleSampleMeasure d m) :=
          integral_mono hΔ2_int hrhs_int hpt
      _ = 16 * expectedRisk (unifBoxMeasure d) f h := by
          rw [singleSampleMeasure_eq] at hrhs_int ⊢
          rw [MeasureTheory.integral_prod _ hrhs_int]
          simp_rw [integral_const, probReal_univ, one_smul, integral_const_mul, expectedRisk_eq]

/-- Fast-rate lower tail for clipped excess squared risk:
for any hypothesis $h$ bounded in $[-1, 1]$ with $\mathsf{R}(h) > \epsilon$,
$\Pr_{\mathcal{T}}[\hat{R}_n(h) - \hat{R}_n(f) \le \epsilon / 4] \le \exp(-n \epsilon / 128)$. -/
private theorem excess_risk_lower_tail {d m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {f h : (Fin d → ℝ) → ℝ} (hf_meas : Measurable f) (hh_meas : Measurable h)
    (hf_bd : ∀ x, |f x| ≤ 1) (hh_bd : ∀ x, |h x| ≤ 1)
    {ε : ℝ} (hR : ε < expectedRisk (unifBoxMeasure d) f h) :
    (trainingMeasure d m n {T | empSqRisk f h T - empSqRisk f f T ≤ ε / 4}).toReal ≤
      Real.exp (-(n : ℝ) * ε / 128) := by
  let Δ : SamplePoint d m → ℝ := fun s =>
    (h s.1 - mShotLabel f s) ^ 2 - (f s.1 - mShotLabel f s) ^ 2
  obtain ⟨hΔ_bd, hΔ_meas, hΔ_int, hΔ2_int, hΔ_mean, hΔ_sq⟩ :=
    excess_loss_moments hm hf_meas hh_meas hf_bd hh_bd
  set R := expectedRisk (unifBoxMeasure d) f h
  have hmgf_one : ∫ s, Real.exp (-(1 / 32 : ℝ) * Δ s) ∂(singleSampleMeasure d m) ≤
      Real.exp (-(R / 64)) := by
    have hexp_int : Integrable (fun s => Real.exp (-(1 / 32 : ℝ) * Δ s))
        (singleSampleMeasure d m) := by
      refine Integrable.of_bound (Real.continuous_exp.measurable.comp
        (measurable_const.mul hΔ_meas)).aestronglyMeasurable (Real.exp 1) ?_
      filter_upwards with s
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      have hle : -(1 / 32 : ℝ) * Δ s ≤ 1 := by
        have := (abs_le.mp (hΔ_bd s)).1; linarith
      exact Real.exp_le_exp.mpr hle
    have hpt : ∀ s, Real.exp (-(1 / 32 : ℝ) * Δ s) ≤
        1 - (1 / 32 : ℝ) * Δ s + (1 / 1024 : ℝ) * Δ s ^ 2 := fun s => by
      have hle : -(1 / 32 : ℝ) * Δ s ≤ 1 := by
        have := (abs_le.mp (hΔ_bd s)).1; linarith
      have h := exp_le_one_add_add_sq hle
      linarith [show (-(1 / 32 : ℝ) * Δ s) ^ 2 = (1 / 1024 : ℝ) * Δ s ^ 2 by ring]
    have hrhs_int : Integrable (fun s => 1 - (1 / 32 : ℝ) * Δ s + (1 / 1024 : ℝ) * Δ s ^ 2)
        (singleSampleMeasure d m) :=
      ((integrable_const _).sub (hΔ_int.const_mul _)).add (hΔ2_int.const_mul _)
    calc
      ∫ s, Real.exp (-(1 / 32 : ℝ) * Δ s) ∂(singleSampleMeasure d m)
        ≤ ∫ s, (1 - (1 / 32 : ℝ) * Δ s + (1 / 1024 : ℝ) * Δ s ^ 2) ∂(singleSampleMeasure d m) :=
          integral_mono hexp_int hrhs_int hpt
      _ = 1 - (1 / 32 : ℝ) * (∫ s, Δ s ∂(singleSampleMeasure d m)) +
            (1 / 1024 : ℝ) * (∫ s, Δ s ^ 2 ∂(singleSampleMeasure d m)) := by
          have hsub_int : Integrable (fun s => 1 - (1 / 32 : ℝ) * Δ s) (singleSampleMeasure d m) :=
            (integrable_const _).sub (hΔ_int.const_mul _)
          rw [integral_add hsub_int (hΔ2_int.const_mul _),
            integral_sub (integrable_const _) (hΔ_int.const_mul _),
            integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
      _ ≤ 1 - (1 / 32 : ℝ) * R + (1 / 1024 : ℝ) * (16 * R) := by rw [hΔ_mean]; linarith
      _ = -(R / 64) + 1 := by ring
      _ ≤ Real.exp (-(R / 64)) := Real.add_one_le_exp _
  let Z : (Fin n → SamplePoint d m) → ℝ := fun T =>
    Real.exp (-(1 / 32 : ℝ) * ∑ i : Fin n, Δ (T i))
  have hZ_int : Integrable Z (trainingMeasure d m n) := by
    refine Integrable.of_bound ?_ (Real.exp (n : ℝ)) ?_
    · exact (Real.continuous_exp.measurable.comp (measurable_const.mul
        (Finset.measurable_sum Finset.univ fun i _ =>
          hΔ_meas.comp (measurable_pi_apply i)))).aestronglyMeasurable
    · filter_upwards with T
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      refine Real.exp_le_exp.mpr ?_
      have hsum_le : -(1 / 32 : ℝ) * ∑ i : Fin n, Δ (T i) ≤ (n : ℝ) := by
        rw [Finset.mul_sum]
        calc
          ∑ i : Fin n, -(1 / 32 : ℝ) * Δ (T i)
            ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
              have := (abs_le.mp (hΔ_bd (T i))).1; linarith
          _ = (n : ℝ) := by simp
      exact hsum_le
  have hZ_prod : ∫ T, Z T ∂(trainingMeasure d m n) ≤ Real.exp (-(n : ℝ) * R / 64) := by
    have hfac : ∀ T, Z T = ∏ i : Fin n, Real.exp (-(1 / 32 : ℝ) * Δ (T i)) := fun T => by
      dsimp only [Z]; rw [Finset.mul_sum, Real.exp_sum]
    simp_rw [hfac]
    rw [trainingMeasure_eq]
    rw [MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun (_ : Fin n) (s : SamplePoint d m) => Real.exp (-(1 / 32 : ℝ) * Δ s))]
    rw [Finset.prod_const, Finset.card_fin]
    calc
      (∫ s, Real.exp (-(1 / 32 : ℝ) * Δ s) ∂(singleSampleMeasure d m)) ^ n
        ≤ Real.exp (-(R / 64)) ^ n :=
          pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le) hmgf_one n
      _ = Real.exp (-(n : ℝ) * R / 64) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hsub : {T : Fin n → SamplePoint d m | empSqRisk f h T - empSqRisk f f T ≤ ε / 4} ⊆
      {T : Fin n → SamplePoint d m | Real.exp (-(n : ℝ) * (ε / 4) / 32) ≤ Z T} := by
    intro T hT
    change empSqRisk f h T - empSqRisk f f T ≤ ε / 4 at hT
    have hdiff : empSqRisk f h T - empSqRisk f f T = (n : ℝ)⁻¹ * ∑ i : Fin n, Δ (T i) := by
      unfold empSqRisk; rw [← mul_sub, ← Finset.sum_sub_distrib]
    rw [hdiff] at hT
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsum_le : ∑ i : Fin n, Δ (T i) ≤ (n : ℝ) * (ε / 4) := by
      have := mul_le_mul_of_nonneg_left hT hn_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at this
    change Real.exp (-(n : ℝ) * (ε / 4) / 32) ≤ Real.exp (-(1 / 32 : ℝ) * ∑ i : Fin n, Δ (T i))
    exact Real.exp_le_exp.mpr (by linarith)
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun T => (Real.exp_pos _).le) hZ_int
    (Real.exp (-(n : ℝ) * (ε / 4) / 32))
  simp only [Measure.real_def] at hmarkov
  have hprob_le :
      (trainingMeasure d m n {T | Real.exp (-(n : ℝ) * (ε / 4) / 32) ≤ Z T}).toReal ≤
        Real.exp (-(n : ℝ) * ε / 128) := by
    have h1 : Real.exp (-(n : ℝ) * (ε / 4) / 32) *
        (trainingMeasure d m n {T | Real.exp (-(n : ℝ) * (ε / 4) / 32) ≤ Z T}).toReal ≤
        Real.exp (-(n : ℝ) * R / 64) := hmarkov.trans hZ_prod
    have hdiv := (le_div_iff₀' (Real.exp_pos (-(n : ℝ) * (ε / 4) / 32))).mpr h1
    rw [← Real.exp_sub] at hdiv
    refine hdiv.trans (Real.exp_le_exp.mpr ?_)
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans hprob_le

/-- Fast-rate upper tail for clipped excess squared risk of an approximating net element $h^*$:
if $\mathsf{R}(h^*) \le \epsilon / 6$, then
$\Pr_{\mathcal{T}}[\hat{R}_n(h^*) - \hat{R}_n(f) \ge \epsilon / 4] \le \exp(-n \epsilon / 1536)$. -/
private theorem excess_risk_upper_tail {d m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {f h : (Fin d → ℝ) → ℝ} (hf_meas : Measurable f) (hh_meas : Measurable h)
    (hf_bd : ∀ x, |f x| ≤ 1) (hh_bd : ∀ x, |h x| ≤ 1)
    {ε : ℝ} (hR : expectedRisk (unifBoxMeasure d) f h ≤ ε / 6) :
    (trainingMeasure d m n {T | ε / 4 ≤ empSqRisk f h T - empSqRisk f f T}).toReal ≤
      Real.exp (-(n : ℝ) * ε / 1536) := by
  let Δ : SamplePoint d m → ℝ := fun s =>
    (h s.1 - mShotLabel f s) ^ 2 - (f s.1 - mShotLabel f s) ^ 2
  obtain ⟨hΔ_bd, hΔ_meas, hΔ_int, hΔ2_int, hΔ_mean, hΔ_sq⟩ :=
    excess_loss_moments hm hf_meas hh_meas hf_bd hh_bd
  set R := expectedRisk (unifBoxMeasure d) f h
  have hmgf_one : ∫ s, Real.exp ((1 / 64 : ℝ) * Δ s) ∂(singleSampleMeasure d m) ≤
      Real.exp (5 * R / 256) := by
    have hexp_int : Integrable (fun s => Real.exp ((1 / 64 : ℝ) * Δ s))
        (singleSampleMeasure d m) := by
      refine Integrable.of_bound (Real.continuous_exp.measurable.comp
        (measurable_const.mul hΔ_meas)).aestronglyMeasurable (Real.exp 1) ?_
      filter_upwards with s
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      have hle : (1 / 64 : ℝ) * Δ s ≤ 1 := by
        have := (abs_le.mp (hΔ_bd s)).2; linarith
      exact Real.exp_le_exp.mpr hle
    have hpt : ∀ s, Real.exp ((1 / 64 : ℝ) * Δ s) ≤
        1 + (1 / 64 : ℝ) * Δ s + (1 / 4096 : ℝ) * Δ s ^ 2 := fun s => by
      have hle : (1 / 64 : ℝ) * Δ s ≤ 1 := by
        have := (abs_le.mp (hΔ_bd s)).2; linarith
      have h := exp_le_one_add_add_sq hle
      linarith [show ((1 / 64 : ℝ) * Δ s) ^ 2 = (1 / 4096 : ℝ) * Δ s ^ 2 by ring]
    have hrhs_int : Integrable (fun s => 1 + (1 / 64 : ℝ) * Δ s + (1 / 4096 : ℝ) * Δ s ^ 2)
        (singleSampleMeasure d m) :=
      ((integrable_const _).add (hΔ_int.const_mul _)).add (hΔ2_int.const_mul _)
    calc
      ∫ s, Real.exp ((1 / 64 : ℝ) * Δ s) ∂(singleSampleMeasure d m)
        ≤ ∫ s, (1 + (1 / 64 : ℝ) * Δ s + (1 / 4096 : ℝ) * Δ s ^ 2) ∂(singleSampleMeasure d m) :=
          integral_mono hexp_int hrhs_int hpt
      _ = 1 + (1 / 64 : ℝ) * (∫ s, Δ s ∂(singleSampleMeasure d m)) +
            (1 / 4096 : ℝ) * (∫ s, Δ s ^ 2 ∂(singleSampleMeasure d m)) := by
          have hadd_int : Integrable (fun s => 1 + (1 / 64 : ℝ) * Δ s) (singleSampleMeasure d m) :=
            (integrable_const _).add (hΔ_int.const_mul _)
          rw [integral_add hadd_int (hΔ2_int.const_mul _),
            integral_add (integrable_const _) (hΔ_int.const_mul _),
            integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
      _ ≤ 1 + (1 / 64 : ℝ) * R + (1 / 4096 : ℝ) * (16 * R) := by rw [hΔ_mean]; linarith
      _ = 5 * R / 256 + 1 := by ring
      _ ≤ Real.exp (5 * R / 256) := Real.add_one_le_exp _
  let Z : (Fin n → SamplePoint d m) → ℝ := fun T =>
    Real.exp ((1 / 64 : ℝ) * ∑ i : Fin n, Δ (T i))
  have hZ_int : Integrable Z (trainingMeasure d m n) := by
    refine Integrable.of_bound ?_ (Real.exp (n : ℝ)) ?_
    · exact (Real.continuous_exp.measurable.comp (measurable_const.mul
        (Finset.measurable_sum Finset.univ fun i _ =>
          hΔ_meas.comp (measurable_pi_apply i)))).aestronglyMeasurable
    · filter_upwards with T
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      refine Real.exp_le_exp.mpr ?_
      rw [Finset.mul_sum]
      calc
        ∑ i : Fin n, (1 / 64 : ℝ) * Δ (T i)
          ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
            have := (abs_le.mp (hΔ_bd (T i))).2; linarith
        _ = (n : ℝ) := by simp
  have hZ_prod : ∫ T, Z T ∂(trainingMeasure d m n) ≤ Real.exp ((n : ℝ) * (5 * R / 256)) := by
    have hfac : ∀ T, Z T = ∏ i : Fin n, Real.exp ((1 / 64 : ℝ) * Δ (T i)) := fun T => by
      dsimp only [Z]; rw [Finset.mul_sum, Real.exp_sum]
    simp_rw [hfac]
    rw [trainingMeasure_eq]
    rw [MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun (_ : Fin n) (s : SamplePoint d m) => Real.exp ((1 / 64 : ℝ) * Δ s))]
    rw [Finset.prod_const, Finset.card_fin]
    calc
      (∫ s, Real.exp ((1 / 64 : ℝ) * Δ s) ∂(singleSampleMeasure d m)) ^ n
        ≤ Real.exp (5 * R / 256) ^ n :=
          pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le) hmgf_one n
      _ = Real.exp ((n : ℝ) * (5 * R / 256)) := by rw [← Real.exp_nat_mul]
  have hsub : {T : Fin n → SamplePoint d m | ε / 4 ≤ empSqRisk f h T - empSqRisk f f T} ⊆
      {T : Fin n → SamplePoint d m | Real.exp ((n : ℝ) * (ε / 4) / 64) ≤ Z T} := by
    intro T hT
    change ε / 4 ≤ empSqRisk f h T - empSqRisk f f T at hT
    have hdiff : empSqRisk f h T - empSqRisk f f T = (n : ℝ)⁻¹ * ∑ i : Fin n, Δ (T i) := by
      unfold empSqRisk; rw [← mul_sub, ← Finset.sum_sub_distrib]
    rw [hdiff] at hT
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsum_ge : (n : ℝ) * (ε / 4) ≤ ∑ i : Fin n, Δ (T i) := by
      have := mul_le_mul_of_nonneg_left hT hn_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at this
    change Real.exp ((n : ℝ) * (ε / 4) / 64) ≤ Real.exp ((1 / 64 : ℝ) * ∑ i : Fin n, Δ (T i))
    exact Real.exp_le_exp.mpr (by linarith)
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun T => (Real.exp_pos _).le) hZ_int
    (Real.exp ((n : ℝ) * (ε / 4) / 64))
  simp only [Measure.real_def] at hmarkov
  have hprob_le :
      (trainingMeasure d m n {T | Real.exp ((n : ℝ) * (ε / 4) / 64) ≤ Z T}).toReal ≤
        Real.exp (-(n : ℝ) * ε / 1536) := by
    have h1 : Real.exp ((n : ℝ) * (ε / 4) / 64) *
        (trainingMeasure d m n {T | Real.exp ((n : ℝ) * (ε / 4) / 64) ≤ Z T}).toReal ≤
        Real.exp ((n : ℝ) * (5 * R / 256)) := hmarkov.trans hZ_prod
    have hdiv := (le_div_iff₀' (Real.exp_pos ((n : ℝ) * (ε / 4) / 64))).mpr h1
    rw [← Real.exp_sub] at hdiv
    refine hdiv.trans (Real.exp_le_exp.mpr ?_)
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans hprob_le

/-! ### 4. Headline Lemma 1 Upper Bound (`mt:thm:general_ML_complexity`, Eq. (6)) -/

/-- **Lemma 1 (Upper Bound)** (`mt:thm:general_ML_complexity`, Eq. (6), `main.tex` L282–289):
For any bounded-DSE circuit class $\mathcal{U}_\lambda$ ($\mathcal{M}^{(1)} \le
\mathcal{M}_\lambda$),
model dimension $s = \lfloor 2^{12 \nu_f \mathcal{M}_\lambda / \epsilon} \rfloor$, and any
accuracy/confidence parameters $\epsilon, \delta > 0$, there exists a classical ERM learner over
a clipped $s$-sparse trigonometric covering net such that for every $U \in \mathcal{U}_\lambda$
with $|f(\bx)| \le 1$ and $\mathbb{E}[f(\bx)^2] \le \nu_f$, training-set size
$$n \ge \frac{1536}{\epsilon}\left(s\big(d\ln 3 + 1 + \ln(1 + 2\sqrt{12/\epsilon})\big)
  + \ln(2/\delta)\right)$$
achieves $\mathsf{R}(\hat{h}) \le \epsilon$ with probability at least $1 - \delta$. -/
theorem lemma_sample_complexity_upper_bound {N d m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    {M_lam ν_max ε δ : ℝ} (hM : 0 ≤ M_lam) (hε : 0 < ε) (hδ : 0 < δ)
    (hn_ge :
      let s : ℕ := Nat.floor ((2 : ℝ) ^ (12 * ν_max * M_lam / ε))
      (1536 / ε) * ((s : ℝ) * ((d : ℝ) * Real.log 3 + 1 + Real.log (1 + 2 * Real.sqrt (12 / ε))) +
        Real.log (2 / δ)) ≤ (n : ℝ)) :
    let s : ℕ := Nat.floor ((2 : ℝ) ^ (12 * ν_max * M_lam / ε))
    (s : ℝ) ≤ (2 : ℝ) ^ (12 * ν_max * M_lam / ε) ∧
    ∃ (H : Finset ((Fin d → ℝ) → ℝ)),
      H.Nonempty ∧
      (∀ h ∈ H, ∃ (t : Fin s → Option (FreqVec d)) (w : EuclideanSpace ℝ (Fin s)),
        h = sparseTrigPredictor t w) ∧
      ∃ learner : (Fin n → (Fin d → ℝ)) → (Fin n → ℝ) → ((Fin d → ℝ) → ℝ),
        (∀ xs ys, learner xs ys ∈ H) ∧
        ∀ U ∈ boundedDSEClass (unifBoxMeasure d) ρ₀ O M_lam,
          (∀ x : Fin d → ℝ, |targetFn U ρ₀ O x| ≤ 1) →
          secondMoment (targetFn U ρ₀ O) ≤ ν_max →
          1 - δ ≤
            (trainingMeasure d m n {T |
              expectedRisk (unifBoxMeasure d) (targetFn U ρ₀ O)
                (learner (fun i => (T i).1)
                  (fun i => mShotLabel (targetFn U ρ₀ O) (T i))) ≤ ε}).toReal := by
  classical
  intro s
  have hs_le : (s : ℝ) ≤ (2 : ℝ) ^ (12 * ν_max * M_lam / ε) :=
    Nat.floor_le (Real.rpow_pos_of_pos two_pos _).le
  let γ : ℝ := Real.sqrt (ε / 12)
  have hγ_pos : 0 < γ := Real.sqrt_pos.mpr (by positivity)
  have hγ_inv : 2 / γ = 2 * Real.sqrt (12 / ε) := by
    dsimp only [γ]
    rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ 12), Real.sqrt_div hε.le]
    have h12 : Real.sqrt 12 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hεs : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
    field_simp [h12, hεs]
  obtain ⟨net, hnet_ne, hnet_card, hnet_cov⟩ := exists_l2_ball_net s hγ_pos
  -- Finite index space for the s-sparse trigonometric net
  let Idx := (Fin s → Option (FreqVec d)) × {w : EuclideanSpace ℝ (Fin s) // w ∈ net}
  have : Nonempty Idx := ⟨(fun _ => none, ⟨hnet_ne.choose, hnet_ne.choose_spec⟩)⟩
  let pred : Idx → (Fin d → ℝ) → ℝ := fun p => sparseTrigPredictor p.1 p.2.1
  let H : Finset ((Fin d → ℝ) → ℝ) := Finset.univ.image pred
  have hH_ne : H.Nonempty := (Finset.univ_nonempty : (Finset.univ : Finset Idx).Nonempty).image pred
  -- ERM learner minimizing empirical squared risk over Idx
  let ermIdx : (Fin n → (Fin d → ℝ)) → (Fin n → ℝ) → Idx := fun xs ys =>
    let score (p : Idx) : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, (pred p (xs i) - ys i) ^ 2
    (Finset.exists_min_image (Finset.univ : Finset Idx) score Finset.univ_nonempty).choose
  let learner : (Fin n → (Fin d → ℝ)) → (Fin n → ℝ) → ((Fin d → ℝ) → ℝ) :=
    fun xs ys => pred (ermIdx xs ys)
  have herm_min : ∀ (xs : Fin n → Fin d → ℝ) (ys : Fin n → ℝ) (p : Idx),
      (n : ℝ)⁻¹ * ∑ i : Fin n, (learner xs ys (xs i) - ys i) ^ 2 ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, (pred p (xs i) - ys i) ^ 2 := fun xs ys p =>
    (Finset.exists_min_image (Finset.univ : Finset Idx)
      (fun q : Idx => (n : ℝ)⁻¹ * ∑ i : Fin n, (pred q (xs i) - ys i) ^ 2)
      Finset.univ_nonempty).choose_spec.2 p (Finset.mem_univ p)
  refine ⟨hs_le, H, hH_ne, ?_, learner, ?_, ?_⟩
  · intro h hh
    rcases Finset.mem_image.mp hh with ⟨p, _, rfl⟩
    exact ⟨p.1, p.2.1, rfl⟩
  · intro xs ys; exact Finset.mem_image.mpr ⟨ermIdx xs ys, Finset.mem_univ _, rfl⟩
  · intro U hU_dse hf_bd hν_le
    let f := targetFn U ρ₀ O
    have hf_meas : Measurable f := (continuous_targetFn U ρ₀ O).measurable
    -- Step A: Find `pStar : Idx` with `expectedRisk f (pred pStar) ≤ ε / 6`
    have hex_pStar : ∃ pStar : Idx, expectedRisk (unifBoxMeasure d) f (pred pStar) ≤ ε / 6 := by
      by_cases hν0 : secondMoment f ≤ ε / 6
      · obtain ⟨w0, hw0_mem, hw0_dist⟩ := hnet_cov 0 (by simp)
        -- Use all-none selection `t = fun _ => none`, giving constant zero predictor
        refine ⟨(fun _ => none, ⟨w0, hw0_mem⟩), ?_⟩
        have hzero_pred : pred (fun _ => none, ⟨w0, hw0_mem⟩) = fun _ => 0 := by
          funext x
          simp [pred, sparseTrigPredictor, rawSparseTrig, clipUnit]
        rw [hzero_pred]
        exact trivial_zero_surrogate_risk f hν0
      · push Not at hν0
        have hν_pos' : 0 < secondMoment f := lt_trans (by positivity) hν0
        let η : ℝ := ε / (12 * secondMoment f)
        have hη_pos : 0 < η := by positivity
        let Λh := heavyModes U ρ₀ O M_lam η
        have hΛ_card_real : (Λh.card : ℝ) ≤ (2 : ℝ) ^ (12 * ν_max * M_lam / ε) := by
          have h1 := heavyModes_card_le U ρ₀ O hν_pos' M_lam η
          have hE1 : M_lam / η = 12 * secondMoment f * M_lam / ε := by
            dsimp only [η]; field_simp [hε.ne', hν_pos'.ne']
          rw [hE1] at h1
          refine h1.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) hM) hε.le
        have hΛ_card : Λh.card ≤ s := Nat.le_floor hΛ_card_real
        have htail : ∑ ω ∈ Λhᶜ, modeWeight (unifBoxMeasure d) U ρ₀ O ω ≤ ε / 12 := by
          have h := heavyModes_tail_weight_le U ρ₀ O hν_pos' hM hη_pos
            (mem_boundedDSEClass.mp hU_dse)
          have hprod : secondMoment f * η = ε / 12 := by
            dsimp only [η]; field_simp [hν_pos'.ne']
          linarith
        -- Enumerate `Λh` injectively into `Fin s`
        let eqvΛ : Fin Λh.card ≃ {ω : FreqVec d // ω ∈ Λh} := (Finset.equivFin Λh).symm
        let t : Fin s → Option (FreqVec d) := fun j =>
          if hj : j.1 < Λh.card then some (eqvΛ ⟨j.1, hj⟩).1 else none
        let v : EuclideanSpace ℝ (Fin s) :=
          WithLp.toLp 2 fun j : Fin s =>
            if hj : j.1 < Λh.card then
              (Real.sqrt 2)⁻¹ ^ hammingWeight (eqvΛ ⟨j.1, hj⟩).1 *
                modeCoeff U ρ₀ O (eqvΛ ⟨j.1, hj⟩).1
            else 0
        have hv_norm_sq : ‖v‖ ^ 2 ≤ 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hsum_v :
              ∑ j : Fin s, ‖v.ofLp j‖ ^ 2 =
                ∑ ω ∈ Λh, (2 : ℝ)⁻¹ ^ hammingWeight ω * modeCoeff U ρ₀ O ω ^ 2 := by
            have hterm : ∀ j : Fin s, ‖v.ofLp j‖ ^ 2 =
                if hj : j.1 < Λh.card then
                  (2 : ℝ)⁻¹ ^ hammingWeight (eqvΛ ⟨j.1, hj⟩).1 *
                    modeCoeff U ρ₀ O (eqvΛ ⟨j.1, hj⟩).1 ^ 2
                else 0 := fun j => by
              dsimp only [v]
              by_cases hj : j.1 < Λh.card
              · simp only [hj, ↓reduceDIte, Real.norm_eq_abs, sq_abs, mul_pow]
                congr 1
                rw [← pow_mul, mul_comm _ 2, pow_mul, inv_pow, Real.sq_sqrt (by norm_num)]
              · simp [hj]
            simp_rw [hterm]
            let emb : Fin Λh.card ↪ Fin s :=
              ⟨fun k => ⟨k.1, lt_of_lt_of_le k.2 hΛ_card⟩,
                fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
            let g : Fin s → ℝ := fun j =>
              if hj : j.1 < Λh.card then
                (2 : ℝ)⁻¹ ^ hammingWeight (eqvΛ ⟨j.1, hj⟩).1 *
                  modeCoeff U ρ₀ O (eqvΛ ⟨j.1, hj⟩).1 ^ 2
              else 0
            have hsub : ∑ j : Fin s, g j =
                ∑ k : Fin Λh.card,
                  (2 : ℝ)⁻¹ ^ hammingWeight (eqvΛ k).1 * modeCoeff U ρ₀ O (eqvΛ k).1 ^ 2 := by
              calc
                ∑ j : Fin s, g j = ∑ j ∈ Finset.univ.map emb, g j := by
                  symm
                  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
                  have hnot : ¬j.1 < Λh.card := fun hlt =>
                    hj (Finset.mem_map.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                  simp [g, hnot]
                _ = ∑ k : Fin Λh.card, g (emb k) := Finset.sum_map Finset.univ emb g
                _ = _ := Finset.sum_congr rfl fun k _ => by
                  have hk : emb k = ⟨k.1, lt_of_lt_of_le k.2 hΛ_card⟩ := rfl
                  rw [hk]; simp [g, k.2]
            change ∑ j : Fin s, g j = _
            rw [hsub]
            have heqv := Fintype.sum_equiv eqvΛ
              (fun k : Fin Λh.card =>
                (2 : ℝ)⁻¹ ^ hammingWeight (eqvΛ k).1 * modeCoeff U ρ₀ O (eqvΛ k).1 ^ 2)
              (fun ω : {ω : FreqVec d // ω ∈ Λh} =>
                (2 : ℝ)⁻¹ ^ hammingWeight ω.1 * modeCoeff U ρ₀ O ω.1 ^ 2)
              (fun _ => rfl)
            rw [heqv, Finset.sum_coe_sort Λh
              (fun ω => (2 : ℝ)⁻¹ ^ hammingWeight ω * modeCoeff U ρ₀ O ω ^ 2)]
          rw [hsum_v]
          have hle_sm : ∑ ω ∈ Λh, (2 : ℝ)⁻¹ ^ hammingWeight ω * modeCoeff U ρ₀ O ω ^ 2 ≤
              secondMoment f := by
            rw [secondMoment_targetFn]
            exact Finset.sum_le_univ_sum_of_nonneg fun ω => by positivity
          have hsm_le1 : secondMoment f ≤ 1 := by
            rw [secondMoment_eq]
            calc
              ∫ x, f x ^ 2 ∂(unifBoxMeasure d)
                ≤ ∫ _x, (1 : ℝ) ∂(unifBoxMeasure d) := by
                  refine integral_mono ?_ (integrable_const 1) fun x => ?_
                  · refine Integrable.of_bound
                      ((continuous_targetFn U ρ₀ O).pow 2).measurable.aestronglyMeasurable 1
                      (Filter.Eventually.of_forall fun x => ?_)
                    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
                    nlinarith [hf_bd x, abs_nonneg (f x)]
                  · rw [← sq_abs]; nlinarith [hf_bd x, abs_nonneg (f x)]
              _ = 1 := by rw [integral_const, probReal_univ, one_smul]
          linarith
        have hv_norm : ‖v‖ ≤ 1 := by
          nlinarith [norm_nonneg v, hv_norm_sq]
        obtain ⟨w, hw_mem, hw_dist⟩ := hnet_cov v hv_norm
        refine ⟨(t, ⟨w, hw_mem⟩), ?_⟩
        -- Clipping reduces squared error; unclipped error = tail + ‖w - v‖² ≤ ε/12 + ε/12
        have hclip_le : expectedRisk (unifBoxMeasure d) f (pred (t, ⟨w, hw_mem⟩)) ≤
            expectedRisk (unifBoxMeasure d) f (rawSparseTrig t w) := by
          rw [expectedRisk_eq, expectedRisk_eq]
          refine integral_mono ?_ ?_ fun x => clipUnit_sq_sub_le (hf_bd x) (rawSparseTrig t w x)
          · refine Integrable.of_bound
              ((((continuous_sparseTrigPredictor t w).sub
                (continuous_targetFn U ρ₀ O)).pow 2).measurable.aestronglyMeasurable)
              4 (Filter.Eventually.of_forall fun x => ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            have h1 := abs_sparseTrigPredictor_le_one t w x
            have h2 := hf_bd x
            have hs : |sparseTrigPredictor t w x - f x| ≤ 2 := (abs_sub _ _).trans (by linarith)
            nlinarith [abs_nonneg (sparseTrigPredictor t w x - f x)]
          · let B : ℝ := (∑ j : Fin s, (Real.sqrt 2) ^ d * |w.ofLp j|) + 1
            refine Integrable.of_bound ?_ (B ^ 2) ?_
            · have hcont : Continuous (fun x => (rawSparseTrig t w x - f x) ^ 2) :=
                ((continuous_rawSparseTrig t w).sub (continuous_targetFn U ρ₀ O)).pow 2
              exact hcont.measurable.aestronglyMeasurable
            · filter_upwards with x
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
              have hraw_bd : |rawSparseTrig t w x| ≤
                ∑ j : Fin s, (Real.sqrt 2) ^ d * |w.ofLp j| := by
                unfold rawSparseTrig
                let term (j : Fin s) : ℝ := match t j with
                  | none => 0
                  | some ω => (Real.sqrt 2) ^ hammingWeight ω * w.ofLp j * trigBasis ω x
                calc
                  |∑ j : Fin s, term j|
                    ≤ ∑ j : Fin s, |term j| := Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ j : Fin s, (Real.sqrt 2) ^ d * |w.ofLp j| := by
                      refine Finset.sum_le_sum fun j _ => ?_
                      dsimp only [term]
                      cases ht : t j with
                      | none => simp
                      | some ω =>
                        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
                        have hpow : (Real.sqrt 2) ^ hammingWeight ω ≤ (Real.sqrt 2) ^ d := by
                          have hs1 : 1 ≤ Real.sqrt 2 := by
                            rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
                          exact pow_le_pow_right₀ hs1 (hammingWeight_le ω)
                        have htb := abs_trigBasis_le_one ω x
                        calc
                          (Real.sqrt 2) ^ hammingWeight ω * |w.ofLp j| * |trigBasis ω x|
                            ≤ (Real.sqrt 2) ^ hammingWeight ω * |w.ofLp j| * 1 :=
                              mul_le_mul_of_nonneg_left htb (by positivity)
                          _ = (Real.sqrt 2) ^ hammingWeight ω * |w.ofLp j| := mul_one _
                          _ ≤ (Real.sqrt 2) ^ d * |w.ofLp j| :=
                              mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
              have hdiff_bd : |rawSparseTrig t w x - f x| ≤ B :=
                (abs_sub _ _).trans (by dsimp only [B]; linarith [hf_bd x])
              exact pow_le_pow_left₀ (abs_nonneg _) hdiff_bd 2
        -- Compute unclipped risk via Parseval
        let cHat : FreqVec d → ℝ := fun ω =>
          if hω : ω ∈ Λh then
            let k := eqvΛ.symm ⟨ω, hω⟩
            (Real.sqrt 2) ^ hammingWeight ω * w.ofLp ⟨k.1, lt_of_lt_of_le k.2 hΛ_card⟩
          else 0
        have hraw_eq : rawSparseTrig t w = fun x => ∑ ω : FreqVec d, cHat ω * trigBasis ω x := by
          funext x
          unfold rawSparseTrig
          let emb : Fin Λh.card ↪ Fin s :=
            ⟨fun k => ⟨k.1, lt_of_lt_of_le k.2 hΛ_card⟩,
              fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
          let g : Fin s → ℝ := fun j =>
            match t j with
            | none => 0
            | some ω => (Real.sqrt 2) ^ hammingWeight ω * w.ofLp j * trigBasis ω x
          have hsub :
              ∑ j : Fin s, g j =
              ∑ k : Fin Λh.card,
                (Real.sqrt 2) ^ hammingWeight (eqvΛ k).1 *
                  w.ofLp (emb k) * trigBasis (eqvΛ k).1 x := by
            calc
              ∑ j : Fin s, g j = ∑ j ∈ Finset.univ.map emb, g j := by
                symm
                refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
                have hnot : ¬j.1 < Λh.card := fun hlt =>
                  hj (Finset.mem_map.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                simp [g, t, hnot]
              _ = ∑ k : Fin Λh.card, g (emb k) := Finset.sum_map Finset.univ emb g
              _ = _ := Finset.sum_congr rfl fun k _ => by
                have hk : emb k = ⟨k.1, lt_of_lt_of_le k.2 hΛ_card⟩ := rfl
                rw [hk]; simp [g, t, k.2]
          have hmap_val :
              (∑ k : Fin Λh.card,
                (Real.sqrt 2) ^ hammingWeight (eqvΛ k).1 *
                  w.ofLp (emb k) * trigBasis (eqvΛ k).1 x) =
              ∑ ω ∈ Λh, cHat ω * trigBasis ω x := by
            have heqv := Fintype.sum_equiv eqvΛ
              (fun k : Fin Λh.card =>
                (Real.sqrt 2) ^ hammingWeight (eqvΛ k).1 *
                  w.ofLp (emb k) * trigBasis (eqvΛ k).1 x)
              (fun ω : {ω : FreqVec d // ω ∈ Λh} => cHat ω.1 * trigBasis ω.1 x)
              (fun k => by
                have hk : eqvΛ.symm ⟨(eqvΛ k).1, (eqvΛ k).2⟩ = k := eqvΛ.symm_apply_apply k
                have hemb : emb k = ⟨k.1, lt_of_lt_of_le k.2 hΛ_card⟩ := rfl
                simp only [cHat, (eqvΛ k).2, ↓reduceDIte, hk, hemb])
            rw [heqv, Finset.sum_coe_sort Λh (fun ω => cHat ω * trigBasis ω x)]
          change ∑ j : Fin s, g j = _
          rw [hsub, hmap_val]
          refine Finset.sum_subset (Finset.subset_univ Λh) fun ω _ hω => ?_
          simp [cHat, hω]
        have hraw_risk : expectedRisk (unifBoxMeasure d) f (rawSparseTrig t w) ≤ ε / 6 := by
          have hdiff : ∀ x, rawSparseTrig t w x - f x =
              ∑ ω : FreqVec d, (cHat ω - modeCoeff U ρ₀ O ω) * trigBasis ω x := fun x => by
            rw [hraw_eq]
            dsimp only [f]
            rw [targetFn_eq_sum_modeCoeff, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun ω _ => by ring
          rw [expectedRisk_eq]
          simp_rw [hdiff]
          rw [parseval_trigPoly, ← Finset.sum_add_sum_compl Λh]
          have hcompl_eq :
              ∑ ω ∈ Λhᶜ, (2 : ℝ)⁻¹ ^ hammingWeight ω * (cHat ω - modeCoeff U ρ₀ O ω) ^ 2 =
                ∑ ω ∈ Λhᶜ, modeWeight (unifBoxMeasure d) U ρ₀ O ω := by
            refine Finset.sum_congr rfl fun ω hω => ?_
            have hnot : ω ∉ Λh := Finset.mem_compl.mp hω
            simp [cHat, hnot, modeWeight_unif]
          have hmain_le :
              ∑ ω ∈ Λh, (2 : ℝ)⁻¹ ^ hammingWeight ω * (cHat ω - modeCoeff U ρ₀ O ω) ^ 2 ≤
                ‖v - w‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            have hsum_eq :
                ∑ ω ∈ Λh, (2 : ℝ)⁻¹ ^ hammingWeight ω * (cHat ω - modeCoeff U ρ₀ O ω) ^ 2 =
                ∑ k : Fin Λh.card,
                  ‖v.ofLp ⟨k.1, lt_of_lt_of_le k.2 hΛ_card⟩ -
                    w.ofLp ⟨k.1, lt_of_lt_of_le k.2 hΛ_card⟩‖ ^ 2 := by
              rw [← Finset.sum_coe_sort Λh
                (fun ω => (2 : ℝ)⁻¹ ^ hammingWeight ω * (cHat ω - modeCoeff U ρ₀ O ω) ^ 2)]
              refine (Fintype.sum_equiv eqvΛ _ _ fun k => ?_).symm
              have hk : eqvΛ.symm ⟨(eqvΛ k).1, (eqvΛ k).2⟩ = k := eqvΛ.symm_apply_apply k
              simp only [cHat, (eqvΛ k).2, ↓reduceDIte, hk, v, k.2,
                Real.norm_eq_abs, sq_abs]
              have hinv2 : (2 : ℝ)⁻¹ ^ hammingWeight (eqvΛ k).1 =
                  ((Real.sqrt 2)⁻¹ ^ hammingWeight (eqvΛ k).1) ^ 2 := by
                rw [← pow_mul, mul_comm (hammingWeight _) 2, pow_mul]
                congr 1
                rw [inv_pow, Real.sq_sqrt (by norm_num)]
              rw [hinv2, ← mul_pow, mul_sub]
              have hcancel : (Real.sqrt 2)⁻¹ ^ hammingWeight (eqvΛ k).1 *
                  ((Real.sqrt 2) ^ hammingWeight (eqvΛ k).1 *
                    w.ofLp ⟨k.1, lt_of_lt_of_le k.2 hΛ_card⟩) =
                  w.ofLp ⟨k.1, lt_of_lt_of_le k.2 hΛ_card⟩ := by
                rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne',
                  one_pow, one_mul]
              rw [hcancel]
              ring
            rw [hsum_eq]
            let emb : Fin Λh.card ↪ Fin s :=
              ⟨fun k => ⟨k.1, lt_of_lt_of_le k.2 hΛ_card⟩,
                fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
            have hmap :
                (∑ k : Fin Λh.card,
                  ‖v.ofLp ⟨k.1, lt_of_lt_of_le k.2 hΛ_card⟩ -
                    w.ofLp ⟨k.1, lt_of_lt_of_le k.2 hΛ_card⟩‖ ^ 2) =
                ∑ j ∈ Finset.univ.map emb, ‖v.ofLp j - w.ofLp j‖ ^ 2 :=
              (Finset.sum_map Finset.univ emb (fun j : Fin s => ‖v.ofLp j - w.ofLp j‖ ^ 2)).symm
            rw [hmap]
            exact Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg _
          have hdist_sq : ‖v - w‖ ^ 2 ≤ ε / 12 := by
            have h1 := pow_le_pow_left₀ (norm_nonneg _) hw_dist 2
            rwa [Real.sq_sqrt (by positivity)] at h1
          rw [hcompl_eq]
          linarith
        exact hclip_le.trans hraw_risk
    obtain ⟨pStar, hpStar⟩ := hex_pStar
    -- Step B: Union bound over `pStar` upper tail + all bad `p : Idx` lower tails
    let badIdx : Finset Idx :=
      Finset.univ.filter fun p => ε < expectedRisk (unifBoxMeasure d) f (pred p)
    let evStar : Set (Fin n → SamplePoint d m) :=
      {T | ε / 4 ≤ empSqRisk f (pred pStar) T - empSqRisk f f T}
    let evBad (p : Idx) : Set (Fin n → SamplePoint d m) :=
      {T | empSqRisk f (pred p) T - empSqRisk f f T ≤ ε / 4}
    let failEvent : Set (Fin n → SamplePoint d m) :=
      evStar ∪ (⋃ p ∈ badIdx, evBad p)
    have hgood_sub : failEventᶜ ⊆
        {T | expectedRisk (unifBoxMeasure d) f
          (learner (fun i => (T i).1) (fun i => mShotLabel f (T i))) ≤ ε} := by
      intro T hT
      simp only [failEvent, Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, not_or,
        not_exists] at hT
      rcases hT with ⟨hTstar, hTbad⟩
      change expectedRisk (unifBoxMeasure d) f
        (learner (fun i => (T i).1) (fun i => mShotLabel f (T i))) ≤ ε
      by_contra hgt
      push Not at hgt
      let pHat := ermIdx (fun i => (T i).1) (fun i => mShotLabel f (T i))
      have hpHat_bad : pHat ∈ badIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
      have hnot_bad := hTbad pHat hpHat_bad
      simp only [evStar, evBad, Set.mem_ofPred_eq, not_le] at hTstar hnot_bad
      have hmin := herm_min (fun i => (T i).1) (fun i => mShotLabel f (T i)) pStar
      change empSqRisk f (pred pHat) T ≤ empSqRisk f (pred pStar) T at hmin
      linarith
    have hfail_meas : MeasurableSet failEvent := by
      have hemp_meas : ∀ p : Idx, Measurable fun T : Fin n → SamplePoint d m =>
          empSqRisk f (pred p) T - empSqRisk f f T := fun p => by
        unfold empSqRisk
        have hm1 : Measurable fun T : Fin n → SamplePoint d m =>
            (n : ℝ)⁻¹ * ∑ i : Fin n, (pred p (T i).1 - mShotLabel f (T i)) ^ 2 :=
          measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ =>
            (((continuous_sparseTrigPredictor p.1 p.2.1).measurable.comp
              (measurable_fst.comp (measurable_pi_apply i))).sub
              ((measurable_mShotLabel hf_meas).comp (measurable_pi_apply i))).pow_const 2)
        have hm2 : Measurable fun T : Fin n → SamplePoint d m =>
            (n : ℝ)⁻¹ * ∑ i : Fin n, (f (T i).1 - mShotLabel f (T i)) ^ 2 :=
          measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ =>
            ((hf_meas.comp (measurable_fst.comp (measurable_pi_apply i))).sub
              ((measurable_mShotLabel hf_meas).comp (measurable_pi_apply i))).pow_const 2)
        exact hm1.sub hm2
      exact (measurableSet_le measurable_const (hemp_meas pStar)).union
        (Finset.measurableSet_biUnion badIdx fun p _ =>
          measurableSet_le (hemp_meas p) measurable_const)
    -- Step C: Bound `trainingMeasure failEvent` ≤ δ
    have hcard_Idx : (Fintype.card Idx : ℝ) ≤
        ((3 ^ d + 1 : ℕ) : ℝ) ^ s * (1 + 2 * Real.sqrt (12 / ε)) ^ s := by
      have h1 : Fintype.card Idx = (3 ^ d + 1) ^ s * net.card := by
        dsimp only [Idx]
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, card_freqVec,
          Fintype.card_fin, Fintype.card_coe]
      rw [h1, Nat.cast_mul, Nat.cast_pow, ← hγ_inv]
      exact mul_le_mul_of_nonneg_left hnet_card (by positivity)
    have hlog_card : Real.log (Fintype.card Idx : ℝ) ≤
        (s : ℝ) * ((d : ℝ) * Real.log 3 + 1 + Real.log (1 + 2 * Real.sqrt (12 / ε))) := by
      have hcard_pos : (0 : ℝ) < (Fintype.card Idx : ℝ) := by
        exact_mod_cast Fintype.card_pos (α := Idx)
      have h1 : Real.log (Fintype.card Idx : ℝ) ≤
          Real.log (((3 ^ d + 1 : ℕ) : ℝ) ^ s * (1 + 2 * Real.sqrt (12 / ε)) ^ s) :=
        Real.log_le_log hcard_pos hcard_Idx
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
      have hlog3 : Real.log ((3 ^ d + 1 : ℕ) : ℝ) ≤ (d : ℝ) * Real.log 3 + 1 := by
        have hle_e : ((3 ^ d + 1 : ℕ) : ℝ) ≤ Real.exp 1 * (3 : ℝ) ^ d := by
          have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have h3ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ d := one_le_pow₀ (by norm_num)
          push_cast
          nlinarith
        calc
          Real.log ((3 ^ d + 1 : ℕ) : ℝ)
            ≤ Real.log (Real.exp 1 * (3 : ℝ) ^ d) := Real.log_le_log (by positivity) hle_e
          _ = 1 + (d : ℝ) * Real.log 3 := by
              rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp, Real.log_pow]
          _ = (d : ℝ) * Real.log 3 + 1 := add_comm _ _
      have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      nlinarith
    have hexp_star : Real.exp (-(n : ℝ) * ε / 1536) ≤ δ / 2 := by
      have h1 : Real.log (2 / δ) ≤ (n : ℝ) * ε / 1536 := by
        have hmul := mul_le_mul_of_nonneg_left hn_ge (div_nonneg hε.le (by norm_num : (0 : ℝ) ≤
          1536))
        have hcancel : (ε / 1536) * ((1536 / ε) * ((s : ℝ) * ((d : ℝ) * Real.log 3 + 1 +
            Real.log (1 + 2 * Real.sqrt (12 / ε))) + Real.log (2 / δ))) =
            (s : ℝ) * ((d : ℝ) * Real.log 3 + 1 + Real.log (1 + 2 * Real.sqrt (12 / ε))) +
              Real.log (2 / δ) := by
          field_simp [hε.ne']
        have hnn : 0 ≤
          (s : ℝ) * ((d : ℝ) * Real.log 3 + 1 + Real.log (1 + 2 * Real.sqrt (12 / ε))) := by
          have h1 : 0 ≤ (d : ℝ) * Real.log 3 :=
            mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by norm_num))
          have h2 : 0 ≤ Real.log (1 + 2 * Real.sqrt (12 / ε)) :=
            Real.log_nonneg (by linarith [Real.sqrt_nonneg (12 / ε)])
          positivity
        linarith
      calc
        Real.exp (-(n : ℝ) * ε / 1536)
          ≤ Real.exp (-Real.log (2 / δ)) := Real.exp_le_exp.mpr (by linarith)
        _ = δ / 2 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    have hexp_bad : (Fintype.card Idx : ℝ) * Real.exp (-(n : ℝ) * ε / 128) ≤ δ / 2 := by
      have h1 : Real.log (Fintype.card Idx : ℝ) + Real.log (2 / δ) ≤ (n : ℝ) * ε / 128 := by
        have hmul := mul_le_mul_of_nonneg_left hn_ge (div_nonneg hε.le (by norm_num : (0 : ℝ) ≤
          1536))
        have hcancel : (ε / 1536) * ((1536 / ε) * ((s : ℝ) * ((d : ℝ) * Real.log 3 + 1 +
            Real.log (1 + 2 * Real.sqrt (12 / ε))) + Real.log (2 / δ))) =
            (s : ℝ) * ((d : ℝ) * Real.log 3 + 1 + Real.log (1 + 2 * Real.sqrt (12 / ε))) +
              Real.log (2 / δ) := by
          field_simp [hε.ne']
        have h12 : (n : ℝ) * ε / 1536 ≤ (n : ℝ) * ε / 128 := by
          have hnn : 0 ≤ (n : ℝ) * ε := by positivity
          linarith
        linarith
      have hcard_pos : (0 : ℝ) < (Fintype.card Idx : ℝ) := by
        exact_mod_cast Fintype.card_pos (α := Idx)
      calc
        (Fintype.card Idx : ℝ) * Real.exp (-(n : ℝ) * ε / 128)
          ≤ (Fintype.card Idx : ℝ) * Real.exp (-(Real.log (Fintype.card Idx : ℝ) +
            Real.log (2 / δ))) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hcard_pos.le
        _ = (Fintype.card Idx : ℝ) * (((Fintype.card Idx : ℝ))⁻¹ * (2 / δ)⁻¹) := by
            rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hcard_pos,
              Real.exp_log (by positivity)]
        _ = δ / 2 := by field_simp [hcard_pos.ne', hδ.ne']
    have hfail_le : (trainingMeasure d m n failEvent).toReal ≤ δ := by
      have h1 : trainingMeasure d m n failEvent ≤
          trainingMeasure d m n evStar + ∑ p ∈ badIdx, trainingMeasure d m n (evBad p) :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_finset_le _ _))
      have h1_real : (trainingMeasure d m n failEvent).toReal ≤
          (trainingMeasure d m n evStar).toReal +
            ∑ p ∈ badIdx, (trainingMeasure d m n (evBad p)).toReal := by
        have hfin_star : trainingMeasure d m n evStar ≠ ⊤ := measure_ne_top _ _
        have hfin_sum : (∑ p ∈ badIdx, trainingMeasure d m n (evBad p)) ≠ ⊤ :=
          ne_of_lt (ENNReal.sum_lt_top.mpr fun p _ => measure_lt_top _ _)
        have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_star, hfin_sum⟩) h1
        rw [ENNReal.toReal_add hfin_star hfin_sum,
          ENNReal.toReal_sum (fun p _ => measure_ne_top _ _)] at hto
        exact hto
      have hstar_tail : (trainingMeasure d m n evStar).toReal ≤ Real.exp (-(n : ℝ) * ε / 1536) :=
        excess_risk_upper_tail hm hn hf_meas
          (continuous_sparseTrigPredictor pStar.1 pStar.2.1).measurable hf_bd
          (abs_sparseTrigPredictor_le_one _ _) hpStar
      have hbad_sum : ∑ p ∈ badIdx, (trainingMeasure d m n (evBad p)).toReal ≤
          (Fintype.card Idx : ℝ) * Real.exp (-(n : ℝ) * ε / 128) := by
        calc
          ∑ p ∈ badIdx, (trainingMeasure d m n (evBad p)).toReal
            ≤ ∑ _p ∈ badIdx, Real.exp (-(n : ℝ) * ε / 128) := by
              refine Finset.sum_le_sum fun p hp => ?_
              exact excess_risk_lower_tail hm hn hf_meas
                (continuous_sparseTrigPredictor p.1 p.2.1).measurable hf_bd
                (abs_sparseTrigPredictor_le_one _ _) (Finset.mem_filter.mp hp).2
          _ = (badIdx.card : ℝ) * Real.exp (-(n : ℝ) * ε / 128) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Fintype.card Idx : ℝ) * Real.exp (-(n : ℝ) * ε / 128) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
              exact_mod_cast Finset.card_le_univ badIdx
      linarith
    have hcompl_prob : (trainingMeasure d m n failEventᶜ).toReal =
        1 - (trainingMeasure d m n failEvent).toReal := by
      have h := prob_compl_eq_one_sub (μ := trainingMeasure d m n) hfail_meas
      have hadd : trainingMeasure d m n failEvent + trainingMeasure d m n failEventᶜ = 1 := by
        rw [h, add_comm, tsub_add_cancel_of_le prob_le_one]
      have hto := congrArg ENNReal.toReal hadd
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hto
      linarith
    have hmono := ENNReal.toReal_mono (measure_ne_top (trainingMeasure d m n) _)
      (measure_mono hgood_sub)
    linarith

end Papers.arxiv_2608_02325
