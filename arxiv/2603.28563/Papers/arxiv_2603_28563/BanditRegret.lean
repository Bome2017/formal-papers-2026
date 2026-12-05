module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Han Huang, Argyrios Gerogiannis,
   Subhonmesh Bose, Venugopal V. Veeravalli, "Learning Where to Look: UCB-Driven Controlled
   Sensing for Quickest Change Detection", arXiv:2603.28563 (v1),
   https://arxiv.org/abs/2603.28563. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sequential.Ville
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Martingale.Basic
public import Papers.arxiv_2603_28563.UCBPolicy

import PaperLib.Statistics.Sequential.ConfidenceSequence
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Moments.SubGaussian

/-!
# Sub-Gaussian UCB Regret and Pull-Count Bounds

This module formalizes finite-horizon sub-Gaussian UCB pull-count and regret upper bounds under
standard Lean axioms, supporting both the uniform-variance bound of Lattimore and Szepesvári
(2020, Theorem 7.1) and its two-variance generalization across optimal and suboptimal arms.

## Main declarations

* `Papers.arxiv_2603_28563.ucb_pullCount_subopt_le_two_var`,
  `Papers.arxiv_2603_28563.ucb_pullCount_subopt_le`: expected pull-count upper bounds for any
  suboptimal arm under two-variance and uniform sub-Gaussian assumptions.
* `Papers.arxiv_2603_28563.ucb_regret_le`,
  `Papers.arxiv_2603_28563.ucb_regret_le_two_var`: expected cumulative UCB regret upper bounds.
* `Papers.arxiv_2603_28563.ucb_subopt_pulls_mul_le`,
  `Papers.arxiv_2603_28563.ucb_ne_opt_pulls_mul_le`,
  `Papers.arxiv_2603_28563.ucb_optimal_pulls_ge`,
  `Papers.arxiv_2603_28563.ucb_opt_arm_pulls_ge_of_unique`: expected optimal-arm pull-count
  lower bounds and suboptimal pull-count weighted bounds.

## Source correspondence

From `arxiv.tex`:

* Appendix A and Appendix B,
  invoking Theorem 7.1 of Lattimore & Szepesvári (*Bandit Algorithms*, 2020): expected suboptimal
  arm pull-count bounds `ucb_pullCount_subopt_le` and `ucb_pullCount_subopt_le_two_var`, expected
  window regret bounds `ucb_regret_le` and `ucb_regret_le_two_var`, and optimal/suboptimal pull
  count bounds `ucb_subopt_pulls_mul_le`, `ucb_ne_opt_pulls_mul_le`, `ucb_optimal_pulls_ge`, and
  `ucb_opt_arm_pulls_ge_of_unique`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Set Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2603_28563

/-! ### Sub-Gaussian UCB Regret Bounds -/

section SubgaussianRegret

private lemma exp_le_one_add_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + 2 * u := by
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have h3 : (1 - u) * Real.exp u ≤ 1 := by
    calc (1 - u) * Real.exp u ≤ Real.exp (-u) * Real.exp u :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos u).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  exact le_of_mul_le_mul_left (h3.trans (by nlinarith)) (by linarith)

private lemma integrable_and_integral_eq_zero_of_exp_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hint : ∀ θ : ℝ, Integrable (fun ω ↦ Real.exp (θ * X ω)) P)
    (hmgf : ∀ θ : ℝ, ∫ ω, Real.exp (θ * X ω) ∂P ≤ Real.exp (c / 2 * θ ^ 2)) :
    Integrable X P ∧ ∫ ω, X ω ∂P = 0 := by
  have hsg : HasSubgaussianMGF X ⟨c, hc⟩ P :=
    ⟨hint, fun θ ↦ by
      change ∫ ω, Real.exp (θ * X ω) ∂P ≤ Real.exp (c * θ ^ 2 / 2)
      exact (hmgf θ).trans_eq (congrArg Real.exp (by ring))⟩
  have hX_int : Integrable X P := hsg.integrable
  refine ⟨hX_int, ?_⟩
  set m : ℝ := ∫ ω, X ω ∂P
  have hlin (θ : ℝ) : 1 + θ * m ≤ Real.exp (c / 2 * θ ^ 2) := by
    have hpt : (fun ω ↦ 1 + θ * X ω) ≤ fun ω ↦ Real.exp (θ * X ω) :=
      fun ω ↦ by linarith [Real.add_one_le_exp (θ * X ω)]
    have hle := integral_mono ((integrable_const (1 : ℝ)).add (hX_int.const_mul θ)) (hint θ) hpt
    dsimp only [Pi.add_apply] at hle
    rw [integral_add (f := fun _ : Ω ↦ (1 : ℝ)) (g := fun ω ↦ θ * X ω)
      (integrable_const (1 : ℝ)) (hX_int.const_mul θ),
      integral_const, probReal_univ, one_smul, integral_const_mul] at hle
    exact hle.trans (hmgf θ)
  by_contra hm_ne
  have hm_pos : 0 < |m| := abs_pos.mpr hm_ne
  set ε : ℝ := min (1 / (c + 1)) (|m| / (2 * (c + 1)))
  have hc1 : 0 < c + 1 := by linarith
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_le1 : ε ≤ 1 / (c + 1) := min_le_left _ _
  have hε_le2 : ε ≤ |m| / (2 * (c + 1)) := min_le_right _ _
  have hu_nn : 0 ≤ c / 2 * ε ^ 2 := by positivity
  have hu_le : c / 2 * ε ^ 2 ≤ 1 / 2 := by
    have hsq : ε ^ 2 ≤ (1 / (c + 1)) ^ 2 := pow_le_pow_left₀ hε_pos.le hε_le1 2
    have h1 : c / 2 * ε ^ 2 ≤ (c + 1) / 2 * (1 / (c + 1)) ^ 2 := by nlinarith
    have h2 : (c + 1) / 2 * (1 / (c + 1)) ^ 2 = 1 / (2 * (c + 1)) := by field_simp
    have h3 : 1 / (2 * (c + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
    linarith
  have hpos_m : m ≤ c * ε :=
    le_of_mul_le_mul_left
      (by nlinarith [(hlin ε).trans (exp_le_one_add_two_mul hu_nn hu_le)]) hε_pos
  have hneg_m : -m ≤ c * ε := by
    have hu_neg : c / 2 * (-ε) ^ 2 = c / 2 * ε ^ 2 := by ring
    exact le_of_mul_le_mul_left
      (by nlinarith [(hlin (-ε)).trans (hu_neg ▸ exp_le_one_add_two_mul hu_nn hu_le)]) hε_pos
  have habs : |m| ≤ c * ε := abs_le.mpr ⟨by linarith, hpos_m⟩
  have hlt : c * ε < |m| := by
    calc c * ε ≤ c * (|m| / (2 * (c + 1))) := mul_le_mul_of_nonneg_left hε_le2 hc
      _ < (c + 1) * (|m| / (2 * (c + 1))) :=
        mul_lt_mul_of_pos_right (lt_add_one c) (by positivity)
      _ = |m| / 2 := by field_simp
      _ < |m| := half_lt_self hm_pos
  linarith

private lemma ae_eq_const_of_mgf_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → ℝ} {μ₀ : ℝ}
    (hint : ∀ θ : ℝ, Integrable (fun ω ↦ Real.exp (θ * (X ω - μ₀))) P)
    (hmgf : ∀ θ : ℝ, ∫ ω, Real.exp (θ * (X ω - μ₀)) ∂P ≤ Real.exp (0 / 2 * θ ^ 2)) :
    ∀ᵐ ω ∂P, X ω = μ₀ := by
  have hsg : HasSubgaussianMGF (fun ω ↦ X ω - μ₀) 0 P :=
    ⟨hint, fun θ ↦ by rw [mgf]; exact (hmgf θ).trans_eq (by simp)⟩
  filter_upwards [hsg.ae_eq_zero_of_hasSubgaussianMGF_zero] with ω hω
  exact sub_eq_zero.mp hω

private lemma integrable_sum_indicator_pred {K W : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {A : ℕ → Ω → Fin K} (hA_meas : ∀ t, Measurable[ℱ t] (A t))
    (Q : Fin K → Prop) [DecidablePred Q] :
    Integrable (fun ω ↦ ∑ t ∈ Finset.range W, if Q (A t ω) then (1 : ℝ) else 0) P := by
  have hA_amb (i : ℕ) : Measurable (A i) := (hA_meas i).mono (ℱ.le i) le_rfl
  refine integrable_finsetSum _ fun t _ ↦ ?_
  have hset : MeasurableSet {ω | Q (A t ω)} := by
    have heq : {ω | Q (A t ω)} = ⋃ a ∈ Finset.univ.filter Q, A t ⁻¹' {a} := by
      ext ω; simp
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun a _ ↦ hA_amb t (measurableSet_singleton a)
  exact ((integrable_const (1 : ℝ)).indicator hset).congr
    (ae_of_all _ fun ω ↦ by simp [Set.indicator_apply])

private lemma integrable_pullCount {K W : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {A : ℕ → Ω → Fin K} (hA_meas : ∀ t, Measurable[ℱ t] (A t)) (a : Fin K) :
    Integrable (fun ω ↦ (pullCount (fun i ↦ A i ω) 0 W a : ℝ)) P := by
  have heq : (fun ω ↦ (pullCount (fun i ↦ A i ω) 0 W a : ℝ)) =
      fun ω ↦ ∑ t ∈ Finset.range W, if A t ω = a then (1 : ℝ) else 0 := by
    ext ω; rw [pullCount_eq_sum, Nat.Ico_zero_eq_range, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_; split_ifs <;> simp
  rw [heq]
  exact integrable_sum_indicator_pred (P := P) (W := W) hA_meas (fun b ↦ b = a)

private lemma integral_sum_reward_eq {K W : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {μ v_arm : Fin K → ℝ}
    (hv_arm : ∀ a, 0 ≤ v_arm a) {A : ℕ → Ω → Fin K} (hA_meas : ∀ t, Measurable[ℱ t] (A t))
    {R : Fin K → ℕ → Ω → ℝ} (hR_meas : ∀ a t, Measurable[ℱ (t + 1)] (R a t))
    (hindep : ∀ a t, Indep (ℱ t) (MeasurableSpace.comap (R a t) inferInstance) P)
    (hR_int : ∀ a t (θ : ℝ), Integrable (fun ω ↦ Real.exp (θ * (R a t ω - μ a))) P)
    (hR_mgf : ∀ a t (θ : ℝ),
      ∫ ω, Real.exp (θ * (R a t ω - μ a)) ∂P ≤ Real.exp (v_arm a / 2 * θ ^ 2)) :
    Integrable (fun ω ↦ ∑ t ∈ Finset.range W, R (A t ω) t ω) P ∧
      ∫ ω, (∑ t ∈ Finset.range W, R (A t ω) t ω) ∂P =
        ∑ a : Fin K, (∫ ω, (pullCount (fun i ↦ A i ω) 0 W a : ℝ) ∂P) * μ a := by
  classical
  have hR_props (a : Fin K) (t : ℕ) : Integrable (R a t) P ∧ ∫ ω, R a t ω ∂P = μ a := by
    obtain ⟨hint0, heq0⟩ := integrable_and_integral_eq_zero_of_exp_le (hv_arm a)
      (hR_int a t) (hR_mgf a t)
    have hint : Integrable (R a t) P :=
      (hint0.add (integrable_const (μ a))).congr (ae_of_all _ fun ω ↦ by simp)
    refine ⟨hint, ?_⟩
    rw [integral_sub hint (integrable_const (μ a)), integral_const, probReal_univ, one_smul,
      sub_eq_zero] at heq0
    exact heq0
  have hterm_int (t : ℕ) (a : Fin K) : Integrable ({ω | A t ω = a}.indicator (R a t)) P :=
    (hR_props a t).1.indicator (ℱ.le t _ (hA_meas t (measurableSet_singleton a)))
  have hstep_eq (t : ℕ) : (fun ω ↦ R (A t ω) t ω) =
      fun ω ↦ ∑ a : Fin K, {ω | A t ω = a}.indicator (R a t) ω := by
    ext ω; rw [Finset.sum_eq_single (A t ω)]
    · simp
    · intro b _ hba; rw [Set.indicator_of_notMem (by simp [Ne.symm hba])]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hstep_int (t : ℕ) : Integrable (fun ω ↦ R (A t ω) t ω) P := by
    rw [hstep_eq t]; exact integrable_finsetSum _ fun a _ ↦ hterm_int t a
  refine ⟨integrable_finsetSum _ fun t _ ↦ hstep_int t, ?_⟩
  have hterm_val (t : ℕ) (a : Fin K) :
      ∫ ω, {ω | A t ω = a}.indicator (R a t) ω ∂P =
        (∫ ω, {ω | A t ω = a}.indicator (fun _ ↦ (1 : ℝ)) ω ∂P) * μ a := by
    have hE_ft : MeasurableSet[ℱ t] {ω | A t ω = a} := hA_meas t (measurableSet_singleton a)
    have hE : MeasurableSet {ω | A t ω = a} := ℱ.le t _ hE_ft
    have hR_amb : Measurable (R a t) := (hR_meas a t).mono (ℱ.le (t + 1)) le_rfl
    have hR_sm : StronglyMeasurable[MeasurableSpace.comap (R a t) inferInstance] (R a t) :=
      measurable_id.stronglyMeasurable.comp_measurable (comap_measurable (R a t))
    have hce : P[R a t | ℱ t] =ᵐ[P] fun _ ↦ μ a :=
      (condExp_indep_eq hR_amb.comap_le (ℱ.le t) hR_sm (hindep a t).symm).trans
        (by rw [(hR_props a t).2])
    rw [integral_indicator hE, ← setIntegral_condExp (ℱ.le t) (hR_props a t).1 hE_ft,
      setIntegral_congr_ae hE (hce.mono fun _ hx _ ↦ hx), setIntegral_const, smul_eq_mul,
      integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]
  have hcnt_int (t : ℕ) (a : Fin K) :
      Integrable ({ω | A t ω = a}.indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator (ℱ.le t _ (hA_meas t (measurableSet_singleton a)))
  rw [integral_finsetSum _ fun t _ ↦ hstep_int t]
  simp_rw [hstep_eq]
  have hswap : ∑ t ∈ Finset.range W, ∫ ω, (∑ a : Fin K, {ω | A t ω = a}.indicator (R a t) ω) ∂P =
      ∑ a : Fin K, ∑ t ∈ Finset.range W, ∫ ω, {ω | A t ω = a}.indicator (R a t) ω ∂P := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ ↦ integral_finsetSum _ fun a _ ↦ hterm_int t a
  rw [hswap]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp_rw [hterm_val]
  rw [← Finset.sum_mul, ← integral_finsetSum _ fun t _ ↦ hcnt_int t a]
  congr 2 with ω
  rw [pullCount_eq_sum, Nat.Ico_zero_eq_range, Nat.cast_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hAt : A t ω = a <;> simp [hAt]

private noncomputable def armCenteredSum {K : ℕ} {Ω : Type*} (A : ℕ → Ω → Fin K)
    (R : Fin K → ℕ → Ω → ℝ) (μ : Fin K → ℝ) (b : Fin K) (t : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range t, if A i ω = b then R b i ω - μ b else 0

private lemma armCenteredSum_eq_sub {K : ℕ} {Ω : Type*} (A : ℕ → Ω → Fin K)
    (R : Fin K → ℕ → Ω → ℝ) (μ : Fin K → ℝ) (b : Fin K) (t : ℕ) (ω : Ω) :
    armCenteredSum A R μ b t ω =
      (∑ i ∈ Finset.range t, if A i ω = b then R b i ω else 0) -
        (pullCount (fun i ↦ A i ω) 0 t b : ℝ) * μ b := by
  simp only [armCenteredSum, pullCount_eq_sum, Nat.Ico_zero_eq_range, Nat.cast_sum,
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> ring

private noncomputable def expArmProcess {K : ℕ} {Ω : Type*} (A : ℕ → Ω → Fin K)
    (R : Fin K → ℕ → Ω → ℝ) (μ v_arm : Fin K → ℝ) (b : Fin K) (lam : ℝ) (t : ℕ)
    (ω : Ω) : ℝ :=
  Real.exp (lam * armCenteredSum A R μ b t ω -
    (lam ^ 2 * v_arm b / 2) * (pullCount (fun i ↦ A i ω) 0 t b : ℝ))

private lemma expArmProcess_zero {K : ℕ} {Ω : Type*} (A : ℕ → Ω → Fin K)
    (R : Fin K → ℕ → Ω → ℝ) (μ v_arm : Fin K → ℝ) (b : Fin K) (lam : ℝ) (ω : Ω) :
    expArmProcess A R μ v_arm b lam 0 ω = 1 := by
  simp [expArmProcess, armCenteredSum]

private lemma isTestSupermartingale_expArmProcess {K : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {μ v_arm : Fin K → ℝ}
    {A : ℕ → Ω → Fin K} (hA_meas : ∀ t, Measurable[ℱ t] (A t))
    {R : Fin K → ℕ → Ω → ℝ} (hR_meas : ∀ a t, Measurable[ℱ (t + 1)] (R a t))
    (hindep : ∀ a t, Indep (ℱ t) (MeasurableSpace.comap (R a t) inferInstance) P)
    (hR_int : ∀ a t (θ : ℝ), Integrable (fun ω ↦ Real.exp (θ * (R a t ω - μ a))) P)
    (hR_mgf : ∀ a t (θ : ℝ),
      ∫ ω, Real.exp (θ * (R a t ω - μ a)) ∂P ≤ Real.exp (v_arm a / 2 * θ ^ 2))
    (b : Fin K) (lam : ℝ) :
    IsTestSupermartingale (expArmProcess A R μ v_arm b lam) ℱ P := by
  classical
  let c_lam : ℝ := Real.exp (-lam ^ 2 * v_arm b / 2)
  let Y : ℕ → Ω → ℝ := fun n ω ↦
    if A n ω = b then c_lam * Real.exp (lam * (R b n ω - μ b)) else 1
  have h_eq : expArmProcess A R μ v_arm b lam = bettingWealthProcess Y (fun _ _ ↦ 1) 1 := by
    ext n ω
    induction n with
    | zero => simp [expArmProcess_zero]
    | succ n ih =>
      rw [bettingWealthProcess_succ, ← ih]
      dsimp only [expArmProcess, Y]
      rw [show armCenteredSum A R μ b (n + 1) ω =
          armCenteredSum A R μ b n ω + (if A n ω = b then R b n ω - μ b else 0) from
        Finset.sum_range_succ _ n, pullCount_succ_of_le _ (Nat.zero_le n)]
      by_cases hAn : A n ω = b
      · simp only [hAn, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        have h1 : (1 : ℝ) + 1 * (c_lam * Real.exp (lam * (R b n ω - μ b)) - 1) =
            c_lam * Real.exp (lam * (R b n ω - μ b)) := by ring
        rw [h1]; dsimp only [c_lam]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      · simp only [hAn, ↓reduceIte, Nat.cast_add, Nat.cast_zero]
        ring
  rw [h_eq]
  refine isTestSupermartingale_bettingWealthProcess (μ₀ := 1) ?_ ?_
    (fun _ ↦ stronglyMeasurable_const) ?_ (fun _ ↦ Eventually.of_forall fun _ ↦ zero_le_one) ?_
  · intro n
    let G : Ω → ℝ := fun ω ↦ c_lam * Real.exp (lam * (R b n ω - μ b)) - 1
    have hE : MeasurableSet[ℱ (n + 1)] {ω | A n ω = b} :=
      ℱ.mono n.le_succ _ (hA_meas n (measurableSet_singleton b))
    have hG : StronglyMeasurable[ℱ (n + 1)] G :=
      (((Real.continuous_exp.comp_stronglyMeasurable
        (((hR_meas b n).stronglyMeasurable.sub stronglyMeasurable_const).const_mul lam)).const_mul
        c_lam).sub stronglyMeasurable_const)
    have hY_eq : Y n = fun ω ↦ 1 + {ω | A n ω = b}.indicator G ω := by
      ext ω; by_cases hAn : A n ω = b <;> simp [Y, G, hAn]
    rw [hY_eq]; exact stronglyMeasurable_const.add (hG.indicator hE)
  · intro n
    let G : Ω → ℝ := fun ω ↦ c_lam * Real.exp (lam * (R b n ω - μ b)) - 1
    have hE : MeasurableSet {ω | A n ω = b} := ℱ.le n _ (hA_meas n (measurableSet_singleton b))
    have hG_int : Integrable G P := ((hR_int b n lam).const_mul c_lam).sub (integrable_const 1)
    have hY_eq : Y n = fun ω ↦ 1 + {ω | A n ω = b}.indicator G ω := by
      ext ω; by_cases hAn : A n ω = b <;> simp [Y, G, hAn]
    rw [hY_eq]; exact (integrable_const 1).add (hG_int.indicator hE)
  · intro n; refine Eventually.of_forall fun ω ↦ ?_
    simp only [one_mul, add_sub_cancel, Y]; split_ifs
    · exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    · exact zero_le_one
  · intro n
    let E : Set Ω := {ω | A n ω = b}
    let G : Ω → ℝ := fun ω ↦ c_lam * Real.exp (lam * (R b n ω - μ b)) - 1
    have hE_ft : MeasurableSet[ℱ n] E := hA_meas n (measurableSet_singleton b)
    have hG_int : Integrable G P := ((hR_int b n lam).const_mul c_lam).sub (integrable_const 1)
    have hY_eq : Y n = (fun _ ↦ (1 : ℝ)) + E.indicator G := by
      ext ω; simp only [Pi.add_apply]; by_cases hAn : A n ω = b <;> simp [Y, E, G, hAn]
    have hR_le : MeasurableSpace.comap (R b n) inferInstance ≤ mΩ :=
      ((hR_meas b n).mono (ℱ.le (n + 1)) le_rfl).comap_le
    have hG_sm : StronglyMeasurable[MeasurableSpace.comap (R b n) inferInstance] G := by
      have hg : Measurable (fun x : ℝ ↦ c_lam * Real.exp (lam * (x - μ b)) - 1) := by fun_prop
      exact hg.stronglyMeasurable.comp_measurable (comap_measurable (R b n))
    have hce_G : P[G | ℱ n] =ᵐ[P] fun _ ↦ ∫ ω, G ω ∂P :=
      condExp_indep_eq hR_le (ℱ.le n) hG_sm (hindep b n).symm
    have hint_G_le : ∫ ω, G ω ∂P ≤ 0 := by
      dsimp only [G]
      rw [integral_sub ((hR_int b n lam).const_mul c_lam) (integrable_const 1),
        integral_const_mul, integral_const, probReal_univ, one_smul, sub_nonpos]
      calc c_lam * ∫ ω, Real.exp (lam * (R b n ω - μ b)) ∂P
            ≤ c_lam * Real.exp (v_arm b / 2 * lam ^ 2) :=
          mul_le_mul_of_nonneg_left (hR_mgf b n lam) (Real.exp_pos _).le
        _ = 1 := by dsimp only [c_lam]; rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    rw [hY_eq]
    filter_upwards [condExp_add (integrable_const (1 : ℝ)) (hG_int.indicator (ℱ.le n E hE_ft))
        (ℱ n),
      condExp_indicator hG_int hE_ft, hce_G] with ω hadd hind hce
    rw [hadd, Pi.add_apply, condExp_const (ℱ.le n) (1 : ℝ), hind]
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω, hce]; linarith
    · rw [Set.indicator_of_notMem hω, add_zero]

private lemma measureReal_exists_expArm_le {K W : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {μ v_arm : Fin K → ℝ}
    {A : ℕ → Ω → Fin K} (hA_meas : ∀ t, Measurable[ℱ t] (A t))
    {R : Fin K → ℕ → Ω → ℝ} (hR_meas : ∀ a t, Measurable[ℱ (t + 1)] (R a t))
    (hindep : ∀ a t, Indep (ℱ t) (MeasurableSpace.comap (R a t) inferInstance) P)
    (hR_int : ∀ a t (θ : ℝ), Integrable (fun ω ↦ Real.exp (θ * (R a t ω - μ a))) P)
    (hR_mgf : ∀ a t (θ : ℝ),
      ∫ ω, Real.exp (θ * (R a t ω - μ a)) ∂P ≤ Real.exp (v_arm a / 2 * θ ^ 2))
    (b : Fin K) (lam : ℝ) {c : ℝ} (hc : 0 < c) (E : Set Ω)
    (hsub : ∀ ω ∈ E, ∃ t ≤ W, c ≤ expArmProcess A R μ v_arm b lam t ω) :
    P.real E ≤ 1 / c := by
  have hM := isTestSupermartingale_expArmProcess hA_meas hR_meas hindep hR_int hR_mgf b lam
  have hville := hM.supermartingale.measureReal_exists_ge_le_div hM.ae_nonneg hc
  have h0 : ∫ ω, expArmProcess A R μ v_arm b lam 0 ω ∂P = 1 := by simp [expArmProcess_zero]
  rw [h0] at hville
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)).trans hville
  obtain ⟨t, _, ht⟩ := hsub ω hω
  exact ⟨t, ht⟩

private lemma geom_sum_Ico_exp_le {α : ℝ} (hα : 0 < α) {m : ℕ} (hm : 1 ≤ m) (W : ℕ) :
    ∑ s ∈ Finset.Ico m W, Real.exp (-(α * (s : ℝ))) ≤ 1 / α := by
  by_cases hmW : W ≤ m
  · rw [Finset.Ico_eq_empty_of_le hmW, Finset.sum_empty]; positivity
  · push Not at hmW
    let r : ℝ := Real.exp (-α)
    have hr0 : 0 < r := Real.exp_pos (-α)
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    have htele : ∀ n : ℕ, m ≤ n → (1 - r) * ∑ s ∈ Finset.Ico m n, r ^ s = r ^ m - r ^ n := by
      intro n hn; induction n, hn using Nat.le_induction with
      | base => simp
      | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, mul_add, ih]; ring
    have hpow : ∑ s ∈ Finset.Ico m W, Real.exp (-(α * (s : ℝ))) =
        ∑ s ∈ Finset.Ico m W, r ^ s := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hpow]
    have hmul : (1 - r) * ∑ s ∈ Finset.Ico m W, r ^ s ≤ r := by
      rw [htele W hmW.le]
      exact (sub_le_self _ (pow_nonneg hr0.le W)).trans
        ((pow_le_pow_of_le_one hr0.le hr1.le hm).trans_eq (pow_one r))
    have hdiv1 : ∑ s ∈ Finset.Ico m W, r ^ s ≤ r / (1 - r) :=
      (le_div_iff₀ h1r).mpr (by linarith)
    have hdiv2 : r / (1 - r) ≤ 1 / α := by
      rw [div_le_div_iff₀ h1r hα]
      have hexp : α + 1 ≤ Real.exp α := Real.add_one_le_exp α
      have hrr : r * Real.exp α = 1 := by
        dsimp only [r]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      nlinarith
    exact hdiv1.trans hdiv2

private lemma measurableSet_armEvent {K W : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {A : ℕ → Ω → Fin K} (hA_meas : ∀ t, Measurable[ℱ t] (A t))
    {R : Fin K → ℕ → Ω → ℝ} (hR_meas : ∀ a t, Measurable[ℱ (t + 1)] (R a t))
    (b : Fin K) (P_pred : ℕ → ℝ → Prop) (hP : ∀ n : ℕ, MeasurableSet {x : ℝ | P_pred n x}) :
    MeasurableSet {ω | ∃ t ≤ W, P_pred (pullCount (fun i ↦ A i ω) 0 t b)
      (∑ i ∈ Finset.range t, if A i ω = b then R b i ω else 0)} := by
  classical
  have hA_amb (i : ℕ) : Measurable (A i) := (hA_meas i).mono (ℱ.le i) le_rfl
  have hR_amb (i : ℕ) : Measurable (R b i) := (hR_meas b i).mono (ℱ.le (i + 1)) le_rfl
  have hcnt (t : ℕ) : Measurable (fun ω ↦ pullCount (fun i ↦ A i ω) 0 t b) := by
    simp_rw [pullCount_eq_sum]
    exact Finset.measurable_sum _ fun i _ ↦
      Measurable.ite (hA_amb i (measurableSet_singleton b)) measurable_const measurable_const
  have hsum (t : ℕ) : Measurable (fun ω ↦ ∑ i ∈ Finset.range t, if A i ω = b then R b i ω else 0) :=
    Finset.measurable_sum _ fun i _ ↦
      Measurable.ite (hA_amb i (measurableSet_singleton b)) (hR_amb i) measurable_const
  have heq : {ω | ∃ t ≤ W, P_pred (pullCount (fun i ↦ A i ω) 0 t b)
        (∑ i ∈ Finset.range t, if A i ω = b then R b i ω else 0)} =
      ⋃ t ∈ Finset.range (W + 1),
        (fun ω ↦ (pullCount (fun i ↦ A i ω) 0 t b,
          ∑ i ∈ Finset.range t, if A i ω = b then R b i ω else 0)) ⁻¹'
          {p : ℕ × ℝ | P_pred p.1 p.2} := by
    ext ω; simp
  rw [heq]
  refine Finset.measurableSet_biUnion (Finset.range (W + 1)) fun t _ ↦ ?_
  have hpair : Measurable (fun ω ↦ (pullCount (fun i ↦ A i ω) 0 t b,
      ∑ i ∈ Finset.range t, if A i ω = b then R b i ω else 0)) := (hcnt t).prodMk (hsum t)
  have hm_prod : MeasurableSet {p : ℕ × ℝ | P_pred p.1 p.2} := by
    have hsplit : {p : ℕ × ℝ | P_pred p.1 p.2} =
        ⋃ n : ℕ, ({n} : Set ℕ) ×ˢ {x : ℝ | P_pred n x} := by ext ⟨n, x⟩; simp
    rw [hsplit]; exact MeasurableSet.iUnion fun n ↦ (measurableSet_singleton n).prod (hP n)
  exact hpair hm_prod

private lemma injOn_pullCount_filter {K : ℕ} (act : ℕ → Fin K) (a : Fin K) (F : Finset ℕ)
    (hF : ∀ t ∈ F, act t = a) :
    Set.InjOn (fun t ↦ pullCount act 0 t a) F := by
  intro t₁ ht₁ t₂ ht₂ heq
  dsimp only at heq
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · have h1 : pullCount act 0 t₁ a + 1 = pullCount act 0 (t₁ + 1) a := by
      rw [pullCount_succ_of_le act (Nat.zero_le t₁)]; simp [hF t₁ ht₁]
    have h2 := pullCount_mono act 0 (by omega : t₁ + 1 ≤ t₂) a; omega
  · rfl
  · have h1 : pullCount act 0 t₂ a + 1 = pullCount act 0 (t₂ + 1) a := by
      rw [pullCount_succ_of_le act (Nat.zero_le t₂)]; simp [hF t₂ ht₂]
    have h2 := pullCount_mono act 0 (by omega : t₂ + 1 ≤ t₁) a; omega

private lemma empMean_eq_add_div {K : ℕ} (act : ℕ → Fin K) (rew : Fin K → ℕ → ℝ) (μ : Fin K → ℝ)
    (t : ℕ) (b : Fin K) (hne : pullCount act 0 t b ≠ 0) :
    empMean act rew 0 t b =
      μ b + (∑ i ∈ Finset.range t, if act i = b then rew b i - μ b else 0) /
        (pullCount act 0 t b : ℝ) := by
  rw [empMean_of_pullCount_ne_zero act rew 0 t b hne, Nat.Ico_zero_eq_range]
  have hsum : (∑ i ∈ Finset.range t, if act i = b then rew b i else 0) =
      (pullCount act 0 t b : ℝ) * μ b +
        (∑ i ∈ Finset.range t, if act i = b then rew b i - μ b else 0) := by
    rw [pullCount_eq_sum, Nat.Ico_zero_eq_range, Nat.cast_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> ring
  rw [hsum, add_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hne)]

private lemma pullCount_pointwise_bound {K W : ℕ} [NeZero K] {v : ℝ} (hv : 0 ≤ v)
    (hW : 1 ≤ W) (μ : Fin K → ℝ) (act : ℕ → Fin K) (rew : Fin K → ℕ → ℝ)
    (hucb : ∀ t < W, act t = ucbStep v W (windowHist act (fun i ↦ rew (act i) i) 0 t))
    (a_star a : Fin K) (hΔ : 0 < μ a_star - μ a)
    (hS0 : v = 0 → ∀ t < W,
      (∑ i ∈ Finset.range t, if act i = a_star then rew a_star i - μ a_star else 0) = 0) :
    let Δ := μ a_star - μ a
    let m := max 1 ⌈16 * v * Real.log (W : ℝ) / Δ ^ 2⌉₊
    let S := fun t b ↦ ∑ i ∈ Finset.range t, if act i = b then rew b i - μ b else 0
    (pullCount act 0 W a : ℝ) ≤
      (m : ℝ) +
        (W : ℝ) * (∑ s ∈ Finset.Ico 1 W,
          if (0 < v ∧ ∃ t ≤ W, pullCount act 0 t a_star = s ∧
            Real.sqrt (4 * v * Real.log (W : ℝ) * (s : ℝ)) ≤ -S t a_star) then (1 : ℝ) else 0) +
        (∑ s ∈ Finset.Ico m W,
          if (∃ t ≤ W, pullCount act 0 t a = s ∧ (Δ / 2) * (s : ℝ) ≤ S t a)
            then (1 : ℝ) else 0) := by
  classical
  intro Δ m S
  have hm1 : 1 ≤ m := le_max_left 1 _
  have hlog : 0 ≤ Real.log (W : ℝ) := Real.log_nonneg (by exact_mod_cast hW)
  let F₁ := (Finset.range W).filter (fun t ↦ act t = a ∧ pullCount act 0 t a < m)
  let F₂ := (Finset.range W).filter (fun t ↦ act t = a ∧ m ≤ pullCount act 0 t a)
  have hsplit : pullCount act 0 W a = F₁.card + F₂.card := by
    rw [pullCount_def, Nat.Ico_zero_eq_range]
    dsimp only [F₁, F₂]
    rw [← Finset.filter_filter, ← Finset.filter_filter]
    have hcomp := Finset.sum_filter_add_sum_filter_not
      ((Finset.range W).filter (fun t ↦ act t = a)) (fun t ↦ pullCount act 0 t a < m) (fun _ ↦ 1)
    simpa only [Finset.sum_const, smul_eq_mul, mul_one, not_lt] using hcomp.symm
  have hcard1 : (F₁.card : ℝ) ≤ (m : ℝ) := by
    have hinj := injOn_pullCount_filter act a F₁ fun _ ht ↦ (Finset.mem_filter.mp ht).2.1
    have himg : F₁.image (fun t ↦ pullCount act 0 t a) ⊆ Finset.range m := by
      intro s hs; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_range.mpr (Finset.mem_filter.mp ht).2.2
    exact_mod_cast ((Finset.card_image_of_injOn hinj).symm.trans_le
      ((Finset.card_le_card himg).trans_eq (Finset.card_range m)))
  let B_cond : ℕ → Prop := fun s ↦ 0 < v ∧ ∃ t ≤ W, pullCount act 0 t a_star = s ∧
    Real.sqrt (4 * v * Real.log (W : ℝ) * (s : ℝ)) ≤ -S t a_star
  let C_cond : ℕ → Prop := fun s ↦ ∃ t ≤ W, pullCount act 0 t a = s ∧ (Δ / 2) * (s : ℝ) ≤ S t a
  by_cases hB : ∃ s ∈ Finset.Ico 1 W, B_cond s
  · obtain ⟨s₀, hs₀, hBs₀⟩ := hB
    have hsumB_ge : (1 : ℝ) ≤ ∑ s ∈ Finset.Ico 1 W, (if B_cond s then (1 : ℝ) else 0) := by
      calc (1 : ℝ) = if B_cond s₀ then (1 : ℝ) else 0 := by split_ifs; rfl
        _ ≤ ∑ s ∈ Finset.Ico 1 W, (if B_cond s then (1 : ℝ) else 0) :=
          Finset.single_le_sum (f := fun s ↦ if B_cond s then (1 : ℝ) else 0)
            (fun _ _ ↦ by split_ifs <;> norm_num) hs₀
    have hcard2 : (F₂.card : ℝ) ≤ (W : ℝ) := by
      exact_mod_cast ((Finset.card_filter_le _ _).trans_eq (Finset.card_range W))
    have hsumC_nn : (0 : ℝ) ≤ ∑ s ∈ Finset.Ico m W, (if C_cond s then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    have hW_mul :
        (W : ℝ) ≤ (W : ℝ) * ∑ s ∈ Finset.Ico 1 W, (if B_cond s then (1 : ℝ) else 0) := by
      simpa using mul_le_mul_of_nonneg_left hsumB_ge (Nat.cast_nonneg W)
    rw [hsplit, Nat.cast_add]; linarith
  · push Not at hB
    have hsumB_zero : ∑ s ∈ Finset.Ico 1 W, (if B_cond s then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by
        split_ifs with h
        · exact False.elim (hB s hs h)
        · rfl
    have hinj2 := injOn_pullCount_filter act a F₂ fun _ ht ↦ (Finset.mem_filter.mp ht).2.1
    have himg2 : F₂.image (fun t ↦ pullCount act 0 t a) ⊆ (Finset.Ico m W).filter C_cond := by
      intro s hs; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      rw [Finset.mem_filter, Finset.mem_range] at ht
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨ht.2.2, (pullCount_le_sub act 0 t a).trans_lt (by omega)⟩, t, ht.1.le, rfl, ?_⟩
      have hNa_ne : pullCount act 0 t a ≠ 0 := by omega
      have hNa_pos : (0 : ℝ) < (pullCount act 0 t a : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmax : ucbIndex v W act rew 0 t a_star ≤ ucbIndex v W act rew 0 t a := by
        have harg : act t = ucbArgmax (ucbIndex v W act rew 0 t) := by
          rw [hucb t ht.1]; exact ucbStep_windowHist_eq_ucbArgmax_zero v W act rew t
        rw [← ht.2.1, harg]; exact le_ucbArgmax _ a_star
      rw [ucbIndex_of_pullCount_ne_zero v W act rew 0 t a hNa_ne] at hmax
      have hNstar_ne : pullCount act 0 t a_star ≠ 0 := by
        intro h0; rw [ucbIndex_of_pullCount_eq_zero v W act rew 0 t a_star h0, top_le_iff] at hmax
        exact WithTop.coe_ne_top hmax
      have hNstar_pos : (0 : ℝ) < (pullCount act 0 t a_star : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNstar_ne)
      have hNstar_mem : pullCount act 0 t a_star ∈ Finset.Ico 1 W := by
        rw [Finset.mem_Ico]
        exact ⟨Nat.pos_of_ne_zero hNstar_ne, (pullCount_le_sub act 0 t a_star).trans_lt (by omega)⟩
      rw [ucbIndex_of_pullCount_ne_zero v W act rew 0 t a_star hNstar_ne,
        WithTop.coe_le_coe, empMean_eq_add_div act rew μ t a_star hNstar_ne,
        empMean_eq_add_div act rew μ t a hNa_ne] at hmax
      have hstar_nonneg :
          0 ≤ S t a_star / (pullCount act 0 t a_star : ℝ) +
            Real.sqrt (4 * v * Real.log (W : ℝ) / (pullCount act 0 t a_star : ℝ)) := by
        by_cases hv0 : v = 0
        · dsimp only [S]; rw [hS0 hv0 t ht.1, hv0]; simp
        · have hv_pos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
          have hneg_lt : -S t a_star <
              Real.sqrt (4 * v * Real.log (W : ℝ) * (pullCount act 0 t a_star : ℝ)) := by
            by_contra hge; push Not at hge
            exact hB (pullCount act 0 t a_star) hNstar_mem ⟨hv_pos, t, ht.1.le, rfl, hge⟩
          have hsqrt_div :
              Real.sqrt (4 * v * Real.log (W : ℝ) * (pullCount act 0 t a_star : ℝ)) /
                (pullCount act 0 t a_star : ℝ) =
                Real.sqrt (4 * v * Real.log (W : ℝ) / (pullCount act 0 t a_star : ℝ)) := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
            have hsq := Real.mul_self_sqrt hNstar_pos.le
            have hsqrt_ne : Real.sqrt (pullCount act 0 t a_star : ℝ) ≠ 0 :=
              (Real.sqrt_pos.mpr hNstar_pos).ne'
            rw [div_eq_div_iff hNstar_pos.ne' hsqrt_ne]
            calc Real.sqrt (4 * v * Real.log (W : ℝ)) *
                  Real.sqrt (pullCount act 0 t a_star : ℝ) *
                  Real.sqrt (pullCount act 0 t a_star : ℝ)
                = Real.sqrt (4 * v * Real.log (W : ℝ)) *
                    (Real.sqrt (pullCount act 0 t a_star : ℝ) *
                      Real.sqrt (pullCount act 0 t a_star : ℝ)) := by ring
              _ = Real.sqrt (4 * v * Real.log (W : ℝ)) * (pullCount act 0 t a_star : ℝ) := by
                  rw [hsq]
          have hdiv_lt : -S t a_star / (pullCount act 0 t a_star : ℝ) <
              Real.sqrt (4 * v * Real.log (W : ℝ) / (pullCount act 0 t a_star : ℝ)) := by
            rw [← hsqrt_div]; exact div_lt_div_of_pos_right hneg_lt hNstar_pos
          linarith [show -S t a_star / (pullCount act 0 t a_star : ℝ) =
            -(S t a_star / (pullCount act 0 t a_star : ℝ)) by ring]
      have hbonus_le :
          Real.sqrt (4 * v * Real.log (W : ℝ) / (pullCount act 0 t a : ℝ)) ≤ Δ / 2 := by
        have hu_le : 16 * v * Real.log (W : ℝ) / Δ ^ 2 ≤ (pullCount act 0 t a : ℝ) := by
          calc 16 * v * Real.log (W : ℝ) / Δ ^ 2 ≤ (⌈16 * v * Real.log (W : ℝ) / Δ ^ 2⌉₊ : ℝ) :=
                Nat.le_ceil _
            _ ≤ (m : ℝ) := by exact_mod_cast le_max_right 1 _
            _ ≤ (pullCount act 0 t a : ℝ) := by exact_mod_cast ht.2.2
        have hdiv_le : 4 * v * Real.log (W : ℝ) / (pullCount act 0 t a : ℝ) ≤ (Δ / 2) ^ 2 := by
          rw [div_le_iff₀ hNa_pos]
          linarith [(div_le_iff₀ (sq_pos_of_pos hΔ)).mp hu_le]
        exact (Real.sqrt_le_sqrt hdiv_le).trans_eq (Real.sqrt_sq (by positivity))
      have hdiv_ge : Δ / 2 ≤ S t a / (pullCount act 0 t a : ℝ) := by
        dsimp only [Δ] at hbonus_le ⊢; linarith
      exact (le_div_iff₀ hNa_pos).mp hdiv_ge
    have hcard2 : (F₂.card : ℝ) ≤ ∑ s ∈ Finset.Ico m W, if C_cond s then (1 : ℝ) else 0 := by
      have hcast : (((Finset.Ico m W).filter C_cond).card : ℝ) =
          ∑ s ∈ Finset.Ico m W, if C_cond s then (1 : ℝ) else 0 := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_; split_ifs <;> simp
      exact (Nat.cast_le.mpr ((Finset.card_image_of_injOn hinj2).symm.trans_le
        (Finset.card_le_card himg2))).trans_eq hcast
    rw [hsplit, Nat.cast_add, hsumB_zero, mul_zero, add_zero]; linarith

private lemma integral_pullCount_two_var_aux {K W : ℕ} [NeZero K] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    (hW : 1 ≤ W) {v : ℝ} (hv : 0 ≤ v) {μ v_arm : Fin K → ℝ} (hv_arm : ∀ a, 0 ≤ v_arm a)
    {A : ℕ → Ω → Fin K} (hA_meas : ∀ t, Measurable[ℱ t] (A t))
    {R : Fin K → ℕ → Ω → ℝ} (hR_meas : ∀ a t, Measurable[ℱ (t + 1)] (R a t))
    (hindep : ∀ a t, Indep (ℱ t) (MeasurableSpace.comap (R a t) inferInstance) P)
    (hR_int : ∀ a t (θ : ℝ), Integrable (fun ω ↦ Real.exp (θ * (R a t ω - μ a))) P)
    (hR_mgf : ∀ a t (θ : ℝ),
      ∫ ω, Real.exp (θ * (R a t ω - μ a)) ∂P ≤ Real.exp (v_arm a / 2 * θ ^ 2))
    (hA_ucb : ∀ t < W, ∀ ω,
      A t ω = ucbStep v W (windowHist (fun i ↦ A i ω) (fun i ↦ R (A i ω) i ω) 0 t))
    {a_star a : Fin K} (hv_star : v_arm a_star ≤ v) (hΔ : 0 < μ a_star - μ a) :
    let Δ := μ a_star - μ a
    let m := max 1 ⌈16 * v * Real.log (W : ℝ) / Δ ^ 2⌉₊
    let C_event : ℕ → Set Ω := fun s ↦ {ω | ∃ t ≤ W, pullCount (fun i ↦ A i ω) 0 t a = s ∧
      (Δ / 2) * (s : ℝ) ≤ armCenteredSum A R μ a t ω}
    (∀ s ∈ Finset.Ico m W,
        P.real (C_event s) ≤
          if v_arm a = 0 then 0 else Real.exp (-((Δ ^ 2 / (8 * v_arm a)) * (s : ℝ)))) ∧
      ∫ ω, (pullCount (fun i ↦ A i ω) 0 W a : ℝ) ∂P ≤
        (m : ℝ) + 1 + ∑ s ∈ Finset.Ico m W, P.real (C_event s) := by
  classical
  intro Δ m C_event
  have hlog : 0 ≤ Real.log (W : ℝ) := Real.log_nonneg (by exact_mod_cast hW)
  have hm1 : 1 ≤ m := le_max_left 1 _
  have hC_meas (s : ℕ) : MeasurableSet (C_event s) := by
    have heq : C_event s = {ω | ∃ t ≤ W, pullCount (fun i ↦ A i ω) 0 t a = s ∧
        (Δ / 2) * (s : ℝ) ≤ (∑ i ∈ Finset.range t, if A i ω = a then R a i ω else 0) -
          (pullCount (fun i ↦ A i ω) 0 t a : ℝ) * μ a} := by
      ext ω; simp only [C_event, Set.mem_ofPred_eq, armCenteredSum_eq_sub]
    rw [heq]
    refine measurableSet_armEvent hA_meas hR_meas a
      (fun n x ↦ n = s ∧ (Δ / 2) * (s : ℝ) ≤ x - (n : ℝ) * μ a) fun n ↦ ?_
    by_cases hns : n = s
    · subst hns; simp only [true_and]; exact measurableSet_le measurable_const (by fun_prop)
    · have hemp : {x : ℝ | n = s ∧ (Δ / 2) * (s : ℝ) ≤ x - (n : ℝ) * μ a} = ∅ := by
        ext x; simp [hns]
      rw [hemp]; exact MeasurableSet.empty
  have hC_bound : ∀ s ∈ Finset.Ico m W,
      P.real (C_event s) ≤
        if v_arm a = 0 then 0 else Real.exp (-((Δ ^ 2 / (8 * v_arm a)) * (s : ℝ))) := by
    intro s hs
    have hs1 : 1 ≤ s := hm1.trans (Finset.mem_Ico.mp hs).1
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
    by_cases hva0 : v_arm a = 0
    · simp only [hva0, ↓reduceIte]
      have hae : ∀ᵐ ω ∂P, ∀ t < W, R a t ω = μ a := by
        rw [ae_all_iff]; intro t; by_cases ht : t < W
        · filter_upwards [ae_eq_const_of_mgf_zero (hR_int a t) (hva0 ▸ hR_mgf a t)] with ω hω _
          exact hω
        · exact Eventually.of_forall fun _ h ↦ False.elim (ht h)
      have hle : P (C_event s) ≤ P (∅ : Set Ω) := by
        refine measure_mono_ae ?_
        filter_upwards [hae] with ω hω hmem
        rw [Set.mem_ofPred_eq] at hmem
        obtain ⟨t, htW, _, hge⟩ := hmem
        have hS0 : armCenteredSum A R μ a t ω = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          split_ifs with hAi
          · rw [hω i ((Finset.mem_range.mp hi).trans_le htW), sub_self]
          · rfl
        rw [hS0] at hge; linarith [mul_pos (half_pos hΔ) hs_pos]
      simpa [measureReal_def] using ENNReal.toReal_mono (measure_ne_top P _) hle
    · simp only [hva0, ↓reduceIte]
      have hva_pos : 0 < v_arm a := lt_of_le_of_ne (hv_arm a) (Ne.symm hva0)
      let lam : ℝ := Δ / (2 * v_arm a)
      have hlam_pos : 0 < lam := by positivity
      rw [Real.exp_neg, ← one_div]
      refine measureReal_exists_expArm_le (W := W) hA_meas hR_meas hindep hR_int hR_mgf
        a lam (Real.exp_pos ((Δ ^ 2 / (8 * v_arm a)) * (s : ℝ))) (C_event s) fun ω hω ↦ ?_
      obtain ⟨t, htW, hcnt, hS⟩ := hω
      refine ⟨t, htW, Real.exp_le_exp.mpr ?_⟩
      simp only [hcnt]
      have h1 : lam * ((Δ / 2) * (s : ℝ)) ≤ lam * armCenteredSum A R μ a t ω :=
        mul_le_mul_of_nonneg_left hS hlam_pos.le
      have h2 : lam * ((Δ / 2) * (s : ℝ)) - (lam ^ 2 * v_arm a / 2) * (s : ℝ) =
          (Δ ^ 2 / (8 * v_arm a)) * (s : ℝ) := by dsimp only [lam]; field_simp; ring
      linarith
  have hC_int (s : ℕ) : Integrable ((C_event s).indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator (hC_meas s)
  have hC_integral (s : ℕ) :
      ∫ ω, (C_event s).indicator (fun _ ↦ (1 : ℝ)) ω ∂P = P.real (C_event s) := by
    rw [integral_indicator (hC_meas s), setIntegral_const, smul_eq_mul, mul_one]
  refine ⟨hC_bound, ?_⟩
  by_cases hW1 : W = 1
  · subst hW1
    have hle1 : ∫ ω, (pullCount (fun i ↦ A i ω) 0 1 a : ℝ) ∂P ≤ 1 := by
      calc ∫ ω, (pullCount (fun i ↦ A i ω) 0 1 a : ℝ) ∂P ≤ ∫ _, (1 : ℝ) ∂P := by
            refine integral_mono (integrable_pullCount hA_meas a)
              (integrable_const (1 : ℝ)) fun ω ↦ ?_
            exact_mod_cast (pullCount_le_sub (fun i ↦ A i ω) 0 1 a)
        _ = 1 := by simp
    have hsumC_nn : 0 ≤ ∑ s ∈ Finset.Ico m 1, P.real (C_event s) :=
      Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
    have hm_nn : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    linarith
  · have hW2 : 2 ≤ W := by omega
    have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (W : ℝ) := Real.log_pos (by exact_mod_cast hW2)
    let B_event : ℕ → Set Ω := fun s ↦ {ω | 0 < v ∧ ∃ t ≤ W,
      pullCount (fun i ↦ A i ω) 0 t a_star = s ∧
      Real.sqrt (4 * v * Real.log (W : ℝ) * (s : ℝ)) ≤ -armCenteredSum A R μ a_star t ω}
    have hB_meas (s : ℕ) : MeasurableSet (B_event s) := by
      by_cases hv_pos : 0 < v
      · have heq : B_event s = {ω | ∃ t ≤ W, pullCount (fun i ↦ A i ω) 0 t a_star = s ∧
            Real.sqrt (4 * v * Real.log (W : ℝ) * (s : ℝ)) ≤
              -((∑ i ∈ Finset.range t, if A i ω = a_star then R a_star i ω else 0) -
                (pullCount (fun i ↦ A i ω) 0 t a_star : ℝ) * μ a_star)} := by
          ext ω; simp only [B_event, Set.mem_ofPred_eq, hv_pos, true_and, armCenteredSum_eq_sub]
        rw [heq]
        refine measurableSet_armEvent hA_meas hR_meas a_star
          (fun n x ↦ n = s ∧ Real.sqrt (4 * v * Real.log (W : ℝ) * (s : ℝ)) ≤
            -(x - (n : ℝ) * μ a_star)) fun n ↦ ?_
        by_cases hns : n = s
        · subst hns; simp only [true_and]; exact measurableSet_le measurable_const (by fun_prop)
        · have hemp : {x : ℝ | n = s ∧ Real.sqrt (4 * v * Real.log (W : ℝ) * (s : ℝ)) ≤
              -(x - (n : ℝ) * μ a_star)} = ∅ := by ext x; simp [hns]
          rw [hemp]; exact MeasurableSet.empty
      · have hemp : B_event s = ∅ := by ext ω; simp [B_event, hv_pos]
        rw [hemp]; exact MeasurableSet.empty
    have hB_bound : ∀ s ∈ Finset.Ico 1 W, P.real (B_event s) ≤ 1 / (W : ℝ) ^ 2 := by
      intro s hs
      by_cases hv_pos : 0 < v
      · have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
        have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
        let lam : ℝ := Real.sqrt (4 * Real.log (W : ℝ) / (v * (s : ℝ)))
        have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by positivity)
        have hW2_pos : (0 : ℝ) < (W : ℝ) ^ 2 := by positivity
        have hexp_W2 : Real.exp (2 * Real.log (W : ℝ)) = (W : ℝ) ^ 2 := by
          rw [two_mul, Real.exp_add, Real.exp_log hW_pos, sq]
        rw [← hexp_W2]
        refine measureReal_exists_expArm_le (W := W) hA_meas hR_meas hindep hR_int hR_mgf
          a_star (-lam) (Real.exp_pos _) (B_event s) fun ω hω ↦ ?_
        obtain ⟨_, t, htW, hcnt, hS⟩ := hω
        refine ⟨t, htW, Real.exp_le_exp.mpr ?_⟩
        simp only [hcnt]
        have hquad : (lam ^ 2 * v_arm a_star / 2) * (s : ℝ) ≤ (lam ^ 2 * v / 2) * (s : ℝ) := by
          gcongr
        have hlin : lam * Real.sqrt (4 * v * Real.log (W : ℝ) * (s : ℝ)) ≤
            (-lam) * armCenteredSum A R μ a_star t ω := by
          calc lam * Real.sqrt (4 * v * Real.log (W : ℝ) * (s : ℝ))
                ≤ lam * (-armCenteredSum A R μ a_star t ω) :=
              mul_le_mul_of_nonneg_left hS hlam_pos.le
            _ = (-lam) * armCenteredSum A R μ a_star t ω := by ring
        have hlam_sq : lam ^ 2 = 4 * Real.log (W : ℝ) / (v * (s : ℝ)) :=
          Real.sq_sqrt (by positivity)
        have hprod :
            lam * Real.sqrt (4 * v * Real.log (W : ℝ) * (s : ℝ)) = 4 * Real.log (W : ℝ) := by
          rw [← Real.sqrt_mul (by positivity)]
          have heq : 4 * Real.log (W : ℝ) / (v * (s : ℝ)) * (4 * v * Real.log (W : ℝ) * (s : ℝ)) =
              (4 * Real.log (W : ℝ)) ^ 2 := by field_simp
          rw [heq, Real.sqrt_sq (by positivity)]
        have hsub_eq :
            4 * Real.log (W : ℝ) - (lam ^ 2 * v / 2) * (s : ℝ) = 2 * Real.log (W : ℝ) := by
          rw [hlam_sq]; field_simp; ring
        have hneg_sq : (-lam) ^ 2 = lam ^ 2 := by ring
        rw [hneg_sq]; linarith
      · have hemp : B_event s = ∅ := by ext ω; simp [B_event, hv_pos]
        rw [hemp]; simp
    have hS0_ae : ∀ᵐ ω ∂P, v = 0 → ∀ t < W,
        (∑ i ∈ Finset.range t, if A i ω = a_star then R a_star i ω - μ a_star else 0) = 0 := by
      by_cases hv0 : v = 0
      · have hvstar0 : v_arm a_star = 0 := le_antisymm (hv0 ▸ hv_star) (hv_arm a_star)
        have hae : ∀ᵐ ω ∂P, ∀ t < W, R a_star t ω = μ a_star := by
          rw [ae_all_iff]; intro t; by_cases ht : t < W
          · filter_upwards [ae_eq_const_of_mgf_zero (hR_int a_star t)
              (hvstar0 ▸ hR_mgf a_star t)] with ω hω _
            exact hω
          · exact Eventually.of_forall fun _ h ↦ False.elim (ht h)
        filter_upwards [hae] with ω hω _ t ht
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        split_ifs with hAi
        · rw [hω i ((Finset.mem_range.mp hi).trans ht), sub_self]
        · rfl
      · exact Eventually.of_forall fun _ h ↦ False.elim (hv0 h)
    have hB_int (s : ℕ) : Integrable ((B_event s).indicator (fun _ ↦ (1 : ℝ))) P :=
      (integrable_const (1 : ℝ)).indicator (hB_meas s)
    have hB_integral (s : ℕ) :
        ∫ ω, (B_event s).indicator (fun _ ↦ (1 : ℝ)) ω ∂P = P.real (B_event s) := by
      rw [integral_indicator (hB_meas s), setIntegral_const, smul_eq_mul, mul_one]
    have hpt_ae : (fun ω ↦ (pullCount (fun i ↦ A i ω) 0 W a : ℝ)) ≤ᵐ[P]
        fun ω ↦ (m : ℝ) +
          (W : ℝ) * (∑ s ∈ Finset.Ico 1 W, (B_event s).indicator (fun _ ↦ (1 : ℝ)) ω) +
          (∑ s ∈ Finset.Ico m W, (C_event s).indicator (fun _ ↦ (1 : ℝ)) ω) := by
      filter_upwards [hS0_ae] with ω hS0
      have hpb := pullCount_pointwise_bound hv hW μ (fun i ↦ A i ω) (fun b i ↦ R b i ω)
        (fun t ht ↦ hA_ucb t ht ω) a_star a hΔ hS0
      simpa only [Set.indicator_apply, B_event, C_event, armCenteredSum, Set.mem_ofPred_eq]
        using hpb
    have hB_sum_int : Integrable
        (fun ω ↦ (W : ℝ) * ∑ s ∈ Finset.Ico 1 W, (B_event s).indicator (fun _ ↦ (1 : ℝ)) ω) P :=
      (integrable_finsetSum _ fun s _ ↦ hB_int s).const_mul (W : ℝ)
    have hC_sum_int : Integrable
        (fun ω ↦ ∑ s ∈ Finset.Ico m W, (C_event s).indicator (fun _ ↦ (1 : ℝ)) ω) P :=
      integrable_finsetSum _ fun s _ ↦ hC_int s
    have hint_rhs : Integrable (fun ω ↦ (m : ℝ) +
        (W : ℝ) * (∑ s ∈ Finset.Ico 1 W, (B_event s).indicator (fun _ ↦ (1 : ℝ)) ω) +
        (∑ s ∈ Finset.Ico m W, (C_event s).indicator (fun _ ↦ (1 : ℝ)) ω)) P :=
      ((integrable_const (m : ℝ)).add hB_sum_int).add hC_sum_int
    have hint_le := integral_mono_ae (integrable_pullCount hA_meas a) hint_rhs hpt_ae
    rw [integral_add
        (f := fun ω ↦ (m : ℝ) +
          (W : ℝ) * ∑ s ∈ Finset.Ico 1 W, (B_event s).indicator (fun _ ↦ (1 : ℝ)) ω)
        (g := fun ω ↦ ∑ s ∈ Finset.Ico m W, (C_event s).indicator (fun _ ↦ (1 : ℝ)) ω)
        ((integrable_const (m : ℝ)).add hB_sum_int) hC_sum_int,
      integral_add
        (f := fun _ : Ω ↦ (m : ℝ))
        (g := fun ω ↦ (W : ℝ) * ∑ s ∈ Finset.Ico 1 W, (B_event s).indicator (fun _ ↦ (1 : ℝ)) ω)
        (integrable_const (m : ℝ)) hB_sum_int,
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_finsetSum _ fun s _ ↦ hB_int s,
      integral_finsetSum _ fun s _ ↦ hC_int s] at hint_le
    simp_rw [hB_integral, hC_integral] at hint_le
    have hsumB_le : (W : ℝ) * ∑ s ∈ Finset.Ico 1 W, P.real (B_event s) ≤ 1 := by
      calc (W : ℝ) * ∑ s ∈ Finset.Ico 1 W, P.real (B_event s)
            ≤ (W : ℝ) * ∑ _ ∈ Finset.Ico 1 W, (1 / (W : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hB_bound) (Nat.cast_nonneg W)
        _ = (W : ℝ) * (((Finset.Ico 1 W).card : ℝ) * (1 / (W : ℝ) ^ 2)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (W : ℝ) * ((W : ℝ) * (1 / (W : ℝ) ^ 2)) := by
          have hcard : ((Finset.Ico 1 W).card : ℝ) ≤ (W : ℝ) := by
            rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le W 1
          gcongr
        _ = 1 := by field_simp
    linarith

/-- **Two-variance sub-Gaussian UCB pull-count bound**: if optimal arm `a_star` has variance
proxy `v_arm a_star ≤ v` and suboptimal arm `a` has positive suboptimality gap
`Δ_a = μ a_star - μ a > 0`, then the expected number of pulls of `a` in a `W`-step UCB window is
at most `2 + (8 * v_arm a + 16 * v * log W) / (μ a_star - μ a) ^ 2`. -/
theorem ucb_pullCount_subopt_le_two_var {K : ℕ} [NeZero K] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {W : ℕ} (hW : 1 ≤ W) {v : ℝ} (hv : 0 ≤ v)
    {μ v_arm : Fin K → ℝ} (hv_arm : ∀ a, 0 ≤ v_arm a)
    {A : ℕ → Ω → Fin K} (hA_meas : ∀ t, Measurable[ℱ t] (A t))
    {R : Fin K → ℕ → Ω → ℝ} (hR_meas : ∀ a t, Measurable[ℱ (t + 1)] (R a t))
    (hindep : ∀ a t, Indep (ℱ t) (MeasurableSpace.comap (R a t) inferInstance) P)
    (hR_int : ∀ a t (θ : ℝ), Integrable (fun ω ↦ Real.exp (θ * (R a t ω - μ a))) P)
    (hR_mgf : ∀ a t (θ : ℝ),
      ∫ ω, Real.exp (θ * (R a t ω - μ a)) ∂P ≤ Real.exp (v_arm a / 2 * θ ^ 2))
    (hA_ucb : ∀ t < W, ∀ ω,
      A t ω = ucbStep v W (windowHist (fun i ↦ A i ω) (fun i ↦ R (A i ω) i ω) 0 t))
    {a_star a : Fin K} (hv_star : v_arm a_star ≤ v) (hΔ : 0 < μ a_star - μ a) :
    ∫ ω, (pullCount (fun i ↦ A i ω) 0 W a : ℝ) ∂P ≤
      2 + (8 * v_arm a + 16 * v * Real.log (W : ℝ)) / (μ a_star - μ a) ^ 2 := by
  classical
  set Δ : ℝ := μ a_star - μ a
  have hlog : 0 ≤ Real.log (W : ℝ) := Real.log_nonneg (by exact_mod_cast hW)
  set u : ℝ := 16 * v * Real.log (W : ℝ) / Δ ^ 2
  have hu_nn : 0 ≤ u := by positivity
  set m : ℕ := max 1 ⌈u⌉₊
  have hm1 : 1 ≤ m := le_max_left 1 _
  have hm_le : (m : ℝ) ≤ 1 + u := by
    by_cases hceil : ⌈u⌉₊ = 0
    · have hm_eq : m = 1 := by simp [m, hceil]
      rw [hm_eq, Nat.cast_one]; linarith
    · have hm_eq : m = ⌈u⌉₊ := max_eq_right (Nat.one_le_iff_ne_zero.mpr hceil)
      rw [hm_eq]; linarith [Nat.ceil_lt_add_one hu_nn]
  obtain ⟨hC_bound, hmain⟩ := integral_pullCount_two_var_aux hW hv hv_arm hA_meas hR_meas
    hindep hR_int hR_mgf hA_ucb hv_star hΔ
  dsimp only at hC_bound hmain
  have hsumC : ∑ s ∈ Finset.Ico m W,
      P.real {ω | ∃ t ≤ W, pullCount (fun i ↦ A i ω) 0 t a = s ∧
        (Δ / 2) * (s : ℝ) ≤ armCenteredSum A R μ a t ω} ≤
      8 * v_arm a / Δ ^ 2 := by
    by_cases hva0 : v_arm a = 0
    · calc ∑ s ∈ Finset.Ico m W, _ ≤ ∑ s ∈ Finset.Ico m W, (0 : ℝ) :=
            Finset.sum_le_sum fun s hs ↦ by simpa [hva0] using hC_bound s hs
        _ = 0 := Finset.sum_const_zero
        _ = 8 * v_arm a / Δ ^ 2 := by simp [hva0]
    · have hva_pos : 0 < v_arm a := lt_of_le_of_ne (hv_arm a) (Ne.symm hva0)
      have hα_pos : 0 < Δ ^ 2 / (8 * v_arm a) := by positivity
      calc ∑ s ∈ Finset.Ico m W, _ ≤
            ∑ s ∈ Finset.Ico m W, Real.exp (-((Δ ^ 2 / (8 * v_arm a)) * (s : ℝ))) :=
            Finset.sum_le_sum fun s hs ↦ by simpa [hva0] using hC_bound s hs
        _ ≤ 1 / (Δ ^ 2 / (8 * v_arm a)) := geom_sum_Ico_exp_le hα_pos hm1 W
        _ = 8 * v_arm a / Δ ^ 2 := by field_simp
  have hdiv_add : u + 8 * v_arm a / Δ ^ 2 = (8 * v_arm a + 16 * v * Real.log (W : ℝ)) / Δ ^ 2 := by
    dsimp only [u]; ring
  linarith

/-- **Sub-Gaussian UCB pull-count bound (Lattimore & Szepesvári 2020, Theorem 7.1)**: if all arms
have variance proxy `v_arm b ≤ v`, then for any suboptimal arm `a` with `0 < μ a_star - μ a`, the
expected number of pulls of `a` in a `W`-step UCB window is at most
`3 + 16 * v * log W / (μ a_star - μ a) ^ 2`. -/
theorem ucb_pullCount_subopt_le {K : ℕ} [NeZero K] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {W : ℕ} (hW : 1 ≤ W) {v : ℝ} (hv : 0 ≤ v)
    {μ v_arm : Fin K → ℝ} (hv_arm : ∀ a, 0 ≤ v_arm a) (hv_le : ∀ a, v_arm a ≤ v)
    {A : ℕ → Ω → Fin K} (hA_meas : ∀ t, Measurable[ℱ t] (A t))
    {R : Fin K → ℕ → Ω → ℝ} (hR_meas : ∀ a t, Measurable[ℱ (t + 1)] (R a t))
    (hindep : ∀ a t, Indep (ℱ t) (MeasurableSpace.comap (R a t) inferInstance) P)
    (hR_int : ∀ a t (θ : ℝ), Integrable (fun ω ↦ Real.exp (θ * (R a t ω - μ a))) P)
    (hR_mgf : ∀ a t (θ : ℝ),
      ∫ ω, Real.exp (θ * (R a t ω - μ a)) ∂P ≤ Real.exp (v_arm a / 2 * θ ^ 2))
    (hA_ucb : ∀ t < W, ∀ ω,
      A t ω = ucbStep v W (windowHist (fun i ↦ A i ω) (fun i ↦ R (A i ω) i ω) 0 t))
    {a_star a : Fin K} (hΔ : 0 < μ a_star - μ a) :
    ∫ ω, (pullCount (fun i ↦ A i ω) 0 W a : ℝ) ∂P ≤
      3 + 16 * v * Real.log (W : ℝ) / (μ a_star - μ a) ^ 2 := by
  classical
  set Δ : ℝ := μ a_star - μ a
  have hlog : 0 ≤ Real.log (W : ℝ) := Real.log_nonneg (by exact_mod_cast hW)
  have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (by omega)
  set u : ℝ := 16 * v * Real.log (W : ℝ) / Δ ^ 2
  have hu_nn : 0 ≤ u := by positivity
  set m : ℕ := max 1 ⌈u⌉₊
  have hm_le : (m : ℝ) ≤ 1 + u := by
    by_cases hceil : ⌈u⌉₊ = 0
    · have hm_eq : m = 1 := by simp [m, hceil]
      rw [hm_eq, Nat.cast_one]; linarith
    · have hm_eq : m = ⌈u⌉₊ := max_eq_right (Nat.one_le_iff_ne_zero.mpr hceil)
      rw [hm_eq]; linarith [Nat.ceil_lt_add_one hu_nn]
  obtain ⟨hC_bound, hmain⟩ := integral_pullCount_two_var_aux hW hv hv_arm hA_meas hR_meas
    hindep hR_int hR_mgf hA_ucb (hv_le a_star) hΔ
  dsimp only at hC_bound hmain
  have hsumC : ∑ s ∈ Finset.Ico m W,
      P.real {ω | ∃ t ≤ W, pullCount (fun i ↦ A i ω) 0 t a = s ∧
        (Δ / 2) * (s : ℝ) ≤ armCenteredSum A R μ a t ω} ≤ 1 := by
    by_cases hva0 : v_arm a = 0
    · calc ∑ s ∈ Finset.Ico m W, _ ≤ ∑ s ∈ Finset.Ico m W, (0 : ℝ) :=
            Finset.sum_le_sum fun s hs ↦ by simpa [hva0] using hC_bound s hs
        _ = 0 := Finset.sum_const_zero
        _ ≤ 1 := zero_le_one
    · have hva_pos : 0 < v_arm a := lt_of_le_of_ne (hv_arm a) (Ne.symm hva0)
      have hv_pos : 0 < v := hva_pos.trans_le (hv_le a)
      have hterm_le : ∀ s ∈ Finset.Ico m W,
          P.real {ω | ∃ t ≤ W, pullCount (fun i ↦ A i ω) 0 t a = s ∧
            (Δ / 2) * (s : ℝ) ≤ armCenteredSum A R μ a t ω} ≤ 1 / (W : ℝ) ^ 2 := by
        intro s hs
        have h1 := hC_bound s hs; split_ifs at h1
        have hs_ge_u : u ≤ (s : ℝ) := by
          calc u ≤ (⌈u⌉₊ : ℝ) := Nat.le_ceil u
            _ ≤ (m : ℝ) := by exact_mod_cast le_max_right 1 _
            _ ≤ (s : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hs).1
        have hexp_ge : 2 * Real.log (W : ℝ) ≤ (Δ ^ 2 / (8 * v_arm a)) * (s : ℝ) := by
          have hfrac : Δ ^ 2 / (8 * v) ≤ Δ ^ 2 / (8 * v_arm a) :=
            div_le_div_of_nonneg_left (sq_nonneg Δ) (by positivity) (by linarith [hv_le a])
          have hmul1 : (Δ ^ 2 / (8 * v)) * u ≤ (Δ ^ 2 / (8 * v_arm a)) * (s : ℝ) :=
            mul_le_mul hfrac hs_ge_u hu_nn (by positivity)
          have heq : (Δ ^ 2 / (8 * v)) * u = 2 * Real.log (W : ℝ) := by
            have hΔ_ne : Δ ≠ 0 := hΔ.ne'; have hv_ne : v ≠ 0 := hv_pos.ne'
            dsimp only [u]; field_simp; ring
          linarith
        have hexp_W2 : Real.exp (2 * Real.log (W : ℝ)) = (W : ℝ) ^ 2 := by
          rw [two_mul, Real.exp_add, Real.exp_log hW_pos, sq]
        calc _ ≤ Real.exp (-((Δ ^ 2 / (8 * v_arm a)) * (s : ℝ))) := h1
          _ ≤ Real.exp (-(2 * Real.log (W : ℝ))) := Real.exp_le_exp.mpr (neg_le_neg hexp_ge)
          _ = 1 / Real.exp (2 * Real.log (W : ℝ)) := by rw [Real.exp_neg, inv_eq_one_div]
          _ = 1 / (W : ℝ) ^ 2 := by rw [hexp_W2]
      calc ∑ s ∈ Finset.Ico m W, _ ≤ ∑ _ ∈ Finset.Ico m W, (1 / (W : ℝ) ^ 2) :=
            Finset.sum_le_sum hterm_le
        _ = ((Finset.Ico m W).card : ℝ) * (1 / (W : ℝ) ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (W : ℝ) * (1 / (W : ℝ) ^ 2) := by
          have hcard : ((Finset.Ico m W).card : ℝ) ≤ (W : ℝ) := by
            rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le W m
          gcongr
        _ = 1 / (W : ℝ) := by field_simp
        _ ≤ 1 := (div_le_one hW_pos).mpr (by exact_mod_cast hW)
  linarith

private lemma expected_regret_le_of_pullCount_le {K W : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {μ v_arm : Fin K → ℝ}
    (hv_arm : ∀ a, 0 ≤ v_arm a) {A : ℕ → Ω → Fin K} (hA_meas : ∀ t, Measurable[ℱ t] (A t))
    {R : Fin K → ℕ → Ω → ℝ} (hR_meas : ∀ a t, Measurable[ℱ (t + 1)] (R a t))
    (hindep : ∀ a t, Indep (ℱ t) (MeasurableSpace.comap (R a t) inferInstance) P)
    (hR_int : ∀ a t (θ : ℝ), Integrable (fun ω ↦ Real.exp (θ * (R a t ω - μ a))) P)
    (hR_mgf : ∀ a t (θ : ℝ),
      ∫ ω, Real.exp (θ * (R a t ω - μ a)) ∂P ≤ Real.exp (v_arm a / 2 * θ ^ 2))
    {a_star : Fin K} (hopt : ∀ b, μ b ≤ μ a_star) (B : Fin K → ℝ)
    (hB : ∀ a, 0 < μ a_star - μ a → ∫ ω, (pullCount (fun i ↦ A i ω) 0 W a : ℝ) ∂P ≤ B a) :
    (W : ℝ) * μ a_star - ∫ ω, (∑ t ∈ Finset.range W, R (A t ω) t ω) ∂P ≤
      ∑ a ∈ Finset.univ.filter (fun b ↦ 0 < μ a_star - μ b), B a * (μ a_star - μ a) := by
  classical
  have hsum_cnt : ∑ a : Fin K, ∫ ω, (pullCount (fun i ↦ A i ω) 0 W a : ℝ) ∂P = (W : ℝ) := by
    rw [← integral_finsetSum _ fun a _ ↦ integrable_pullCount (W := W) hA_meas a]
    have hpt : (fun ω ↦ ∑ a : Fin K, (pullCount (fun i ↦ A i ω) 0 W a : ℝ)) = fun _ ↦ (W : ℝ) := by
      ext ω; rw [← Nat.cast_sum, sum_pullCount _ (Nat.zero_le W), Nat.sub_zero]
    rw [hpt, integral_const, probReal_univ, one_smul]
  have hrew_eq := (integral_sum_reward_eq (W := W) hv_arm hA_meas hR_meas hindep hR_int hR_mgf).2
  rw [hrew_eq, ← hsum_cnt, Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  have hsub_eq : ∑ a : Fin K,
      (∫ ω, (pullCount (fun i ↦ A i ω) 0 W a : ℝ) ∂P) * (μ a_star - μ a) =
      ∑ a ∈ Finset.univ.filter (fun b ↦ 0 < μ a_star - μ b),
        (∫ ω, (pullCount (fun i ↦ A i ω) 0 W a : ℝ) ∂P) * (μ a_star - μ a) := by
    symm
    refine Finset.sum_subset
      (f := fun a ↦ (∫ ω, (pullCount (fun i ↦ A i ω) 0 W a : ℝ) ∂P) * (μ a_star - μ a))
      (Finset.filter_subset _ _) fun a _ ha ↦ ?_
    rw [Finset.mem_filter, not_and, not_lt] at ha
    have heq0 : μ a_star - μ a = 0 := le_antisymm (ha (Finset.mem_univ a)) (sub_nonneg.mpr (hopt a))
    rw [heq0, mul_zero]
  rw [hsub_eq]
  refine Finset.sum_le_sum fun a ha ↦ ?_
  have hΔ : 0 < μ a_star - μ a := (Finset.mem_filter.mp ha).2
  exact mul_le_mul_of_nonneg_right (hB a hΔ) hΔ.le

/-- **Sub-Gaussian UCB regret bound (Lattimore & Szepesvári 2020, Theorem 7.1)**: under uniform
sub-Gaussian variance proxy `v_arm b ≤ v` and optimal arm `a_star`, the expected cumulative regret
over a `W`-step UCB window is at most
`∑_{a : Δ_a > 0} (3 * Δ_a + 16 * v * log W / Δ_a)`. -/
theorem ucb_regret_le {K : ℕ} [NeZero K] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {W : ℕ} (hW : 1 ≤ W) {v : ℝ} (hv : 0 ≤ v)
    {μ v_arm : Fin K → ℝ} (hv_arm : ∀ a, 0 ≤ v_arm a) (hv_le : ∀ a, v_arm a ≤ v)
    {A : ℕ → Ω → Fin K} (hA_meas : ∀ t, Measurable[ℱ t] (A t))
    {R : Fin K → ℕ → Ω → ℝ} (hR_meas : ∀ a t, Measurable[ℱ (t + 1)] (R a t))
    (hindep : ∀ a t, Indep (ℱ t) (MeasurableSpace.comap (R a t) inferInstance) P)
    (hR_int : ∀ a t (θ : ℝ), Integrable (fun ω ↦ Real.exp (θ * (R a t ω - μ a))) P)
    (hR_mgf : ∀ a t (θ : ℝ),
      ∫ ω, Real.exp (θ * (R a t ω - μ a)) ∂P ≤ Real.exp (v_arm a / 2 * θ ^ 2))
    (hA_ucb : ∀ t < W, ∀ ω,
      A t ω = ucbStep v W (windowHist (fun i ↦ A i ω) (fun i ↦ R (A i ω) i ω) 0 t))
    {a_star : Fin K} (hopt : ∀ b, μ b ≤ μ a_star) :
    (W : ℝ) * μ a_star - ∫ ω, (∑ t ∈ Finset.range W, R (A t ω) t ω) ∂P ≤
      ∑ a ∈ Finset.univ.filter (fun b ↦ 0 < μ a_star - μ b),
        (3 * (μ a_star - μ a) + 16 * v * Real.log (W : ℝ) / (μ a_star - μ a)) := by
  refine (expected_regret_le_of_pullCount_le hv_arm hA_meas hR_meas hindep hR_int hR_mgf hopt
    (fun a ↦ 3 + 16 * v * Real.log (W : ℝ) / (μ a_star - μ a) ^ 2)
    (fun a hΔ ↦ ucb_pullCount_subopt_le hW hv hv_arm hv_le hA_meas hR_meas hindep hR_int
      hR_mgf hA_ucb hΔ)).trans_eq ?_
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hΔ_ne : μ a_star - μ a ≠ 0 := (Finset.mem_filter.mp ha).2.ne'
  field_simp

/-- **Two-variance sub-Gaussian UCB regret bound**: when optimal arm `a_star` satisfies
`v_arm a_star ≤ v` and each arm `a` has variance proxy `v_arm a`, the expected cumulative regret
over a `W`-step UCB window is at most
`∑_{a : Δ_a > 0} (2 * Δ_a + (8 * v_arm a + 16 * v * log W) / Δ_a)`. -/
theorem ucb_regret_le_two_var {K : ℕ} [NeZero K] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {W : ℕ} (hW : 1 ≤ W) {v : ℝ} (hv : 0 ≤ v)
    {μ v_arm : Fin K → ℝ} (hv_arm : ∀ a, 0 ≤ v_arm a)
    {A : ℕ → Ω → Fin K} (hA_meas : ∀ t, Measurable[ℱ t] (A t))
    {R : Fin K → ℕ → Ω → ℝ} (hR_meas : ∀ a t, Measurable[ℱ (t + 1)] (R a t))
    (hindep : ∀ a t, Indep (ℱ t) (MeasurableSpace.comap (R a t) inferInstance) P)
    (hR_int : ∀ a t (θ : ℝ), Integrable (fun ω ↦ Real.exp (θ * (R a t ω - μ a))) P)
    (hR_mgf : ∀ a t (θ : ℝ),
      ∫ ω, Real.exp (θ * (R a t ω - μ a)) ∂P ≤ Real.exp (v_arm a / 2 * θ ^ 2))
    (hA_ucb : ∀ t < W, ∀ ω,
      A t ω = ucbStep v W (windowHist (fun i ↦ A i ω) (fun i ↦ R (A i ω) i ω) 0 t))
    {a_star : Fin K} (hv_star : v_arm a_star ≤ v) (hopt : ∀ b, μ b ≤ μ a_star) :
    (W : ℝ) * μ a_star - ∫ ω, (∑ t ∈ Finset.range W, R (A t ω) t ω) ∂P ≤
      ∑ a ∈ Finset.univ.filter (fun b ↦ 0 < μ a_star - μ b),
        (2 * (μ a_star - μ a) +
          (8 * v_arm a + 16 * v * Real.log (W : ℝ)) / (μ a_star - μ a)) := by
  refine (expected_regret_le_of_pullCount_le hv_arm hA_meas hR_meas hindep hR_int hR_mgf hopt
    (fun a ↦ 2 + (8 * v_arm a + 16 * v * Real.log (W : ℝ)) / (μ a_star - μ a) ^ 2)
    (fun a hΔ ↦ ucb_pullCount_subopt_le_two_var hW hv hv_arm hA_meas hR_meas hindep hR_int
      hR_mgf hA_ucb hv_star hΔ)).trans_eq ?_
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hΔ_ne : μ a_star - μ a ≠ 0 := (Finset.mem_filter.mp ha).2.ne'
  field_simp

private lemma integral_subopt_pulls_eq_sum {K W : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {μ : Fin K → ℝ}
    {A : ℕ → Ω → Fin K} (hA_meas : ∀ t, Measurable[ℱ t] (A t)) (a_star : Fin K) :
    ∫ ω, (∑ t ∈ Finset.range W, if 0 < μ a_star - μ (A t ω) then (1 : ℝ) else 0) ∂P =
      ∑ a ∈ Finset.univ.filter (fun b ↦ 0 < μ a_star - μ b),
        ∫ ω, (pullCount (fun i ↦ A i ω) 0 W a : ℝ) ∂P := by
  classical
  rw [← integral_finsetSum _ fun a _ ↦ integrable_pullCount (W := W) hA_meas a]
  congr 1 with ω
  have hstep (t : ℕ) : (if 0 < μ a_star - μ (A t ω) then (1 : ℝ) else 0) =
      ∑ a ∈ Finset.univ.filter (fun b ↦ 0 < μ a_star - μ b),
        if A t ω = a then (1 : ℝ) else 0 := by
    by_cases hsub : 0 < μ a_star - μ (A t ω)
    · rw [Finset.sum_eq_single (A t ω)]
      · simp [hsub]
      · intro b _ hba; simp [Ne.symm hba]
      · intro hnot; exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩))
    · simp only [hsub, ↓reduceIte]
      refine (Finset.sum_eq_zero fun b hb ↦ ?_).symm
      have hne : A t ω ≠ b := fun heq ↦ hsub (heq ▸ (Finset.mem_filter.mp hb).2)
      simp [hne]
  simp_rw [hstep, pullCount_eq_sum, Nat.Ico_zero_eq_range, Nat.cast_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs <;> simp

/-- **Scaled expected strictly-suboptimal pull-count bound**: for any `0 ≤ I_A` and optimal arm
`a_star`, `I_A` times the expected number of strictly suboptimal pulls
(`0 < μ a_star - μ (A t ω)`) is bounded by
`I_A * ∑_{a : Δ_a > 0} (3 + 16 * v * log W / Δ_a ^ 2)`. -/
theorem ucb_subopt_pulls_mul_le {K : ℕ} [NeZero K] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {W : ℕ} (hW : 1 ≤ W) {v I_A : ℝ} (hv : 0 ≤ v) (hI : 0 ≤ I_A)
    {μ v_arm : Fin K → ℝ} (hv_arm : ∀ a, 0 ≤ v_arm a) (hv_le : ∀ a, v_arm a ≤ v)
    {A : ℕ → Ω → Fin K} (hA_meas : ∀ t, Measurable[ℱ t] (A t))
    {R : Fin K → ℕ → Ω → ℝ} (hR_meas : ∀ a t, Measurable[ℱ (t + 1)] (R a t))
    (hindep : ∀ a t, Indep (ℱ t) (MeasurableSpace.comap (R a t) inferInstance) P)
    (hR_int : ∀ a t (θ : ℝ), Integrable (fun ω ↦ Real.exp (θ * (R a t ω - μ a))) P)
    (hR_mgf : ∀ a t (θ : ℝ),
      ∫ ω, Real.exp (θ * (R a t ω - μ a)) ∂P ≤ Real.exp (v_arm a / 2 * θ ^ 2))
    (hA_ucb : ∀ t < W, ∀ ω,
      A t ω = ucbStep v W (windowHist (fun i ↦ A i ω) (fun i ↦ R (A i ω) i ω) 0 t))
    (a_star : Fin K) :
    I_A * ∫ ω, (∑ t ∈ Finset.range W, if 0 < μ a_star - μ (A t ω) then (1 : ℝ) else 0) ∂P ≤
      I_A * ∑ a ∈ Finset.univ.filter (fun b ↦ 0 < μ a_star - μ b),
        (3 + 16 * v * Real.log (W : ℝ) / (μ a_star - μ a) ^ 2) := by
  rw [integral_subopt_pulls_eq_sum hA_meas a_star]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha ↦ ?_) hI
  exact ucb_pullCount_subopt_le hW hv hv_arm hv_le hA_meas hR_meas hindep hR_int hR_mgf hA_ucb
    (Finset.mem_filter.mp ha).2

/-- **Scaled expected non-`a_star` pull-count bound under unique optimal arm**: when `a_star` is
the unique optimal arm (`∀ b, b ≠ a_star → μ b < μ a_star`), `I_A` times the expected number of
steps with `A t ω ≠ a_star` is bounded by
`I_A * ∑_{a : Δ_a > 0} (3 + 16 * v * log W / Δ_a ^ 2)`. -/
theorem ucb_ne_opt_pulls_mul_le {K : ℕ} [NeZero K] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {W : ℕ} (hW : 1 ≤ W) {v I_A : ℝ} (hv : 0 ≤ v) (hI : 0 ≤ I_A)
    {μ v_arm : Fin K → ℝ} (hv_arm : ∀ a, 0 ≤ v_arm a) (hv_le : ∀ a, v_arm a ≤ v)
    {A : ℕ → Ω → Fin K} (hA_meas : ∀ t, Measurable[ℱ t] (A t))
    {R : Fin K → ℕ → Ω → ℝ} (hR_meas : ∀ a t, Measurable[ℱ (t + 1)] (R a t))
    (hindep : ∀ a t, Indep (ℱ t) (MeasurableSpace.comap (R a t) inferInstance) P)
    (hR_int : ∀ a t (θ : ℝ), Integrable (fun ω ↦ Real.exp (θ * (R a t ω - μ a))) P)
    (hR_mgf : ∀ a t (θ : ℝ),
      ∫ ω, Real.exp (θ * (R a t ω - μ a)) ∂P ≤ Real.exp (v_arm a / 2 * θ ^ 2))
    (hA_ucb : ∀ t < W, ∀ ω,
      A t ω = ucbStep v W (windowHist (fun i ↦ A i ω) (fun i ↦ R (A i ω) i ω) 0 t))
    {a_star : Fin K} (hunique : ∀ b, b ≠ a_star → μ b < μ a_star) :
    I_A * ∫ ω, (∑ t ∈ Finset.range W, if A t ω ≠ a_star then (1 : ℝ) else 0) ∂P ≤
      I_A * ∑ a ∈ Finset.univ.filter (fun b ↦ 0 < μ a_star - μ b),
        (3 + 16 * v * Real.log (W : ℝ) / (μ a_star - μ a) ^ 2) := by
  have hcongr : (fun ω ↦ ∑ t ∈ Finset.range W, if A t ω ≠ a_star then (1 : ℝ) else 0) =
      (fun ω ↦ ∑ t ∈ Finset.range W, if 0 < μ a_star - μ (A t ω) then (1 : ℝ) else 0) := by
    ext ω; refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hb : A t ω = a_star
    · simp [hb]
    · simp [hb, sub_pos.mpr (hunique (A t ω) hb)]
  rw [hcongr]
  exact ucb_subopt_pulls_mul_le hW hv hI hv_arm hv_le hA_meas hR_meas hindep hR_int hR_mgf
    hA_ucb a_star

/-- **Lower bound on expected optimal-arm pulls**: the expected number of steps in `[0, W)` where
an optimal arm (`μ (A t ω) = μ a_star`) is selected is at least
`W - ∑_{a : Δ_a > 0} (3 + 16 * v * log W / Δ_a ^ 2)`. -/
theorem ucb_optimal_pulls_ge {K : ℕ} [NeZero K] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {W : ℕ} (hW : 1 ≤ W) {v : ℝ} (hv : 0 ≤ v)
    {μ v_arm : Fin K → ℝ} (hv_arm : ∀ a, 0 ≤ v_arm a) (hv_le : ∀ a, v_arm a ≤ v)
    {A : ℕ → Ω → Fin K} (hA_meas : ∀ t, Measurable[ℱ t] (A t))
    {R : Fin K → ℕ → Ω → ℝ} (hR_meas : ∀ a t, Measurable[ℱ (t + 1)] (R a t))
    (hindep : ∀ a t, Indep (ℱ t) (MeasurableSpace.comap (R a t) inferInstance) P)
    (hR_int : ∀ a t (θ : ℝ), Integrable (fun ω ↦ Real.exp (θ * (R a t ω - μ a))) P)
    (hR_mgf : ∀ a t (θ : ℝ),
      ∫ ω, Real.exp (θ * (R a t ω - μ a)) ∂P ≤ Real.exp (v_arm a / 2 * θ ^ 2))
    (hA_ucb : ∀ t < W, ∀ ω,
      A t ω = ucbStep v W (windowHist (fun i ↦ A i ω) (fun i ↦ R (A i ω) i ω) 0 t))
    {a_star : Fin K} (hopt : ∀ b, μ b ≤ μ a_star) :
    (W : ℝ) - ∑ a ∈ Finset.univ.filter (fun b ↦ 0 < μ a_star - μ b),
        (3 + 16 * v * Real.log (W : ℝ) / (μ a_star - μ a) ^ 2) ≤
      ∫ ω, (∑ t ∈ Finset.range W, if μ (A t ω) = μ a_star then (1 : ℝ) else 0) ∂P := by
  classical
  have hsub_int := integrable_sum_indicator_pred (P := P) (W := W) hA_meas
    (fun b ↦ 0 < μ a_star - μ b)
  have hopt_int := integrable_sum_indicator_pred (P := P) (W := W) hA_meas
    (fun b ↦ μ b = μ a_star)
  have hsum_W :
      (∫ ω, (∑ t ∈ Finset.range W, if 0 < μ a_star - μ (A t ω) then (1 : ℝ) else 0) ∂P) +
        (∫ ω, (∑ t ∈ Finset.range W, if μ (A t ω) = μ a_star then (1 : ℝ) else 0) ∂P) =
          (W : ℝ) := by
    rw [← integral_add hsub_int hopt_int]
    have hpt : (fun ω ↦
        (∑ t ∈ Finset.range W, if 0 < μ a_star - μ (A t ω) then (1 : ℝ) else 0) +
          (∑ t ∈ Finset.range W, if μ (A t ω) = μ a_star then (1 : ℝ) else 0)) =
        fun _ ↦ (W : ℝ) := by
      ext ω; rw [← Finset.sum_add_distrib]
      have hterm : ∀ t ∈ Finset.range W,
          (if 0 < μ a_star - μ (A t ω) then (1 : ℝ) else 0) +
            (if μ (A t ω) = μ a_star then (1 : ℝ) else 0) = (1 : ℝ) := by
        intro t _; rcases lt_or_eq_of_le (hopt (A t ω)) with hlt | heq
        · simp [sub_pos.mpr hlt, hlt.ne]
        · simp [heq]
      rw [Finset.sum_congr rfl hterm]; simp
    rw [hpt, integral_const, probReal_univ, one_smul]
  have hsub_le := ucb_subopt_pulls_mul_le hW hv zero_le_one hv_arm hv_le hA_meas hR_meas
    hindep hR_int hR_mgf hA_ucb a_star
  simp only [one_mul] at hsub_le; linarith

/-- **Lower bound on expected pulls of the unique optimal arm**: when `a_star` is the unique
optimal arm (`∀ b, b ≠ a_star → μ b < μ a_star`), its expected pull count in `[0, W)` is at least
`W - ∑_{a : Δ_a > 0} (3 + 16 * v * log W / Δ_a ^ 2)`. -/
theorem ucb_opt_arm_pulls_ge_of_unique {K : ℕ} [NeZero K] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {W : ℕ} (hW : 1 ≤ W) {v : ℝ} (hv : 0 ≤ v)
    {μ v_arm : Fin K → ℝ} (hv_arm : ∀ a, 0 ≤ v_arm a) (hv_le : ∀ a, v_arm a ≤ v)
    {A : ℕ → Ω → Fin K} (hA_meas : ∀ t, Measurable[ℱ t] (A t))
    {R : Fin K → ℕ → Ω → ℝ} (hR_meas : ∀ a t, Measurable[ℱ (t + 1)] (R a t))
    (hindep : ∀ a t, Indep (ℱ t) (MeasurableSpace.comap (R a t) inferInstance) P)
    (hR_int : ∀ a t (θ : ℝ), Integrable (fun ω ↦ Real.exp (θ * (R a t ω - μ a))) P)
    (hR_mgf : ∀ a t (θ : ℝ),
      ∫ ω, Real.exp (θ * (R a t ω - μ a)) ∂P ≤ Real.exp (v_arm a / 2 * θ ^ 2))
    (hA_ucb : ∀ t < W, ∀ ω,
      A t ω = ucbStep v W (windowHist (fun i ↦ A i ω) (fun i ↦ R (A i ω) i ω) 0 t))
    {a_star : Fin K} (hunique : ∀ b, b ≠ a_star → μ b < μ a_star) :
    (W : ℝ) - ∑ a ∈ Finset.univ.filter (fun b ↦ 0 < μ a_star - μ b),
        (3 + 16 * v * Real.log (W : ℝ) / (μ a_star - μ a) ^ 2) ≤
      ∫ ω, (pullCount (fun i ↦ A i ω) 0 W a_star : ℝ) ∂P := by
  have hopt : ∀ b, μ b ≤ μ a_star := fun b ↦ by
    by_cases hb : b = a_star
    · rw [hb]
    · exact (hunique b hb).le
  have hcongr : (fun ω ↦ ∑ t ∈ Finset.range W, if μ (A t ω) = μ a_star then (1 : ℝ) else 0) =
      (fun ω ↦ (pullCount (fun i ↦ A i ω) 0 W a_star : ℝ)) := by
    ext ω; rw [pullCount_eq_sum, Nat.Ico_zero_eq_range, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hb : A t ω = a_star
    · simp [hb]
    · simp [hb, (hunique (A t ω) hb).ne]
  rw [← hcongr]
  exact ucb_optimal_pulls_ge hW hv hv_arm hv_le hA_meas hR_meas hindep hR_int hR_mgf hA_ucb hopt

end SubgaussianRegret

end Papers.arxiv_2603_28563
