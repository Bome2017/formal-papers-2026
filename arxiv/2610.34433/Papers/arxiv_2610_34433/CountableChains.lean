module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunus Alp Biyikoglu, R. Srikant,
   "Non-Ergodic Markovian Mirror Descent with Unbounded Noise", arXiv:2610.34433,
   https://arxiv.org/abs/2610.34433. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34433.Defs
public import PaperLib.Probability.MarkovChain.PoissonEquation
public import PaperLib.Probability.MarkovChain.FosterDrift
public import PaperLib.Probability.MarkovChain.PositiveRecurrence
public import TauCeti.Probability.MarkovChain.Period

import PaperLib.Probability.CoveringHittingTimes.TailBounds
import Mathlib.Analysis.Convex.Integral
import TauCeti.Combinatorics.Enumerative.SuccessorArray
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.MarkovChain.StrongMarkov.Basic
import TauCeti.Probability.Process.SuccessiveVisits

/-!
# Countable-State Markov Chains, Foster–Lyapunov Bounds, and Poisson Solutions

Formalizes Section 6 and Appendix C of `arXiv:2610.34433` under standard Lean axioms:
Assumption 6.1 (`IsFosterLyapunovDrift`, square-root drift `\label{drift sqrt}`, invariant
probability measure), Lemma 6.2, Corollary 6.3 (`succSetReturnTime`), Lemma 6.4, Theorem 6.5,
Assumption 6.6 (`IsSqrtLyapunovSubgradBounded`), Theorem 6.7 (`IsPoissonRegular`), Theorem 6.8
(`HasCrossMomentBounds`), and a countably infinite period-2 witness via `reflectedNatWalk`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2610_34433

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  nlinarith [Real.mul_self_sqrt (add_nonneg ha hb), Real.mul_self_sqrt ha,
    Real.mul_self_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]

private lemma integrable_of_countable_le {X : Type*} [MeasurableSpace X] [Countable X]
    [MeasurableSingletonClass X] {μ : Measure X} {f g : X → ℝ} (hg : Integrable g μ)
    (hnonneg : ∀ x, 0 ≤ f x) (hle : ∀ x, f x ≤ g x) : Integrable f μ :=
  hg.mono' (measurable_of_countable f).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg x)]; exact hle x)

private lemma map_eval_markovChainLaw_dirac {X : Type*} [MeasurableSpace X]
    (κ : Kernel X X) [IsMarkovKernel κ] (x₀ : X) (t : ℕ) :
    (markovChainLaw (Measure.dirac x₀) κ).map (fun ω : ℕ → X ↦ ω t) = (κ ^ t) x₀ := by
  rw [Measure.markovChainLaw_map_eval, Measure.dirac_bind (κ ^ t).measurable]

private lemma integrable_eval_of_integrable_pow {X : Type*} [MeasurableSpace X]
    (κ : Kernel X X) [IsMarkovKernel κ] (x₀ : X) (t : ℕ) {f : X → ℝ}
    (hf : Integrable f ((κ ^ t) x₀)) :
    Integrable (fun ω : ℕ → X ↦ f (ω t)) (markovChainLaw (Measure.dirac x₀) κ) := by
  have hm := map_eval_markovChainLaw_dirac κ x₀ t
  exact (integrable_map_measure (hm ▸ hf.1) (measurable_pi_apply t).aemeasurable).mp (hm ▸ hf)

private lemma integral_eval_eq_pow {X : Type*} [MeasurableSpace X] [Countable X]
    [MeasurableSingletonClass X] (κ : Kernel X X) [IsMarkovKernel κ] (x₀ : X) (t : ℕ)
    (f : X → ℝ) :
    ∫ ω : ℕ → X, f (ω t) ∂markovChainLaw (Measure.dirac x₀) κ = ∫ y, f y ∂((κ ^ t) x₀) := by
  rw [← map_eval_markovChainLaw_dirac κ x₀ t, integral_map (measurable_pi_apply t).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable]

private lemma integrable_and_integral_eval_le_of_geometric_drift {X : Type*} [MeasurableSpace X]
    [Countable X] [MeasurableSingletonClass X] (κ : Kernel X X) [IsMarkovKernel κ]
    {V : X → ℝ} {α β : ℝ} (hV0 : ∀ x, 0 ≤ V x) (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ0 : 0 ≤ β)
    (hVint : ∀ x, Integrable V (κ x)) (hdrift : ∀ x, ∫ y, V y ∂κ x ≤ α * V x + β)
    (x₀ : X) (t : ℕ) :
    Integrable (fun ω : ℕ → X ↦ V (ω t)) (markovChainLaw (Measure.dirac x₀) κ) ∧
      ∫ ω : ℕ → X, V (ω t) ∂markovChainLaw (Measure.dirac x₀) κ ≤
        α ^ t * V x₀ + β * (1 - α ^ t) / (1 - α) ∧
      α ^ t * V x₀ + β * (1 - α ^ t) / (1 - α) ≤ V x₀ + β / (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hpow : ∀ n : ℕ, Integrable V ((κ ^ n) x₀) ∧
      ∫ y, V y ∂((κ ^ n) x₀) ≤ α ^ n * V x₀ + β * (1 - α ^ n) / (1 - α) := by
    intro n; induction n with
    | zero => simp [pow_zero, Kernel.one_def, Kernel.id_apply, integrable_dirac, integral_dirac]
    | succ n ih =>
      have hcomp : ((κ ^ (n + 1)) x₀) = ((κ ^ n) x₀).bind κ := by
        rw [Nat.add_comm n 1, Kernel.pow_add, pow_one, Kernel.comp_apply]
      have hbind_int : Integrable V (((κ ^ n) x₀).bind κ) := by
        refine (Measure.integrable_bind_iff κ.measurable
          (measurable_of_countable V).aestronglyMeasurable).mpr
          ⟨Filter.Eventually.of_forall hVint, ?_⟩
        refine integrable_of_countable_le ((ih.1.const_mul α).add (integrable_const β))
          (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun y ↦ ?_
        have hnv : (fun z ↦ ‖V z‖) = V :=
          funext fun z ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hV0 z)]
        rw [hnv]; exact hdrift y
      refine ⟨hcomp ▸ hbind_int, ?_⟩
      rw [hcomp, Measure.integral_bind κ.aemeasurable hbind_int]
      have hstep := integral_mono (Measure.integrable_integral_bind κ.measurable hbind_int)
        ((ih.1.const_mul α).add (integrable_const β)) hdrift
      simp only [Pi.add_apply] at hstep
      rw [integral_add (ih.1.const_mul α) (integrable_const β), integral_const_mul,
        integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]
        at hstep
      have hid : α * (α ^ n * V x₀ + β * (1 - α ^ n) / (1 - α)) + β =
          α ^ (n + 1) * V x₀ + β * (1 - α ^ (n + 1)) / (1 - α) := by
        field_simp [h1α.ne']; rw [pow_succ]; ring
      linarith [mul_le_mul_of_nonneg_left ih.2 hα0]
  obtain ⟨hint_pow, hle_pow⟩ := hpow t
  refine ⟨integrable_eval_of_integrable_pow κ x₀ t hint_pow,
    (integral_eval_eq_pow κ x₀ t V).symm ▸ hle_pow, ?_⟩
  exact add_le_add (mul_le_of_le_one_left (hV0 x₀) (pow_le_one₀ hα0 hα1.le))
    (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right hβ0 (by linarith [pow_nonneg hα0 t])) h1α.le)

/-! ### Section 6.1: Assumption 6.1, square-root drift, invariant law, and geometric moments -/

section Assumption6_1

/-- Assumption 6.1: Foster–Lyapunov geometric drift condition on a countable
state space `X` with nonempty finite exceptional set `F`, Lyapunov function `W : X → [1, ∞)`,
contraction factor `lam ∈ [0, 1)`, and additive constant `K ∈ [1, ∞)`. -/
structure IsFosterLyapunovDrift {X : Type*} [MeasurableSpace X] [Countable X]
    [MeasurableSingletonClass X] (κ : Kernel X X) [IsMarkovKernel κ]
    (F : Set X) (W : X → ℝ) (lam K : ℝ) : Prop where
  irreducible : κ.IsIrreducible Measure.count
  finite_F : F.Finite
  nonempty_F : F.Nonempty
  one_le_W : ∀ x, 1 ≤ W x
  lam_nonneg : 0 ≤ lam
  lam_lt_one : lam < 1
  one_le_K : 1 ≤ K
  integrable_W : ∀ x, Integrable W (κ x)
  drift : ∀ x, ∫ y, W y ∂κ x ≤ lam * W x + K * F.indicator 1 x

variable {X : Type*} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
  {κ : Kernel X X} [IsMarkovKernel κ] {F : Set X} {W : X → ℝ} {lam K : ℝ}

theorem IsFosterLyapunovDrift.nonneg_W (hd : IsFosterLyapunovDrift κ F W lam K) (x : X) :
    0 ≤ W x := zero_le_one.trans (hd.one_le_W x)

theorem IsFosterLyapunovDrift.one_le_sqrt_W (hd : IsFosterLyapunovDrift κ F W lam K) (x : X) :
    1 ≤ Real.sqrt (W x) := Real.one_le_sqrt.mpr (hd.one_le_W x)

theorem IsFosterLyapunovDrift.sqrt_W_le_W (hd : IsFosterLyapunovDrift κ F W lam K) (x : X) :
    Real.sqrt (W x) ≤ W x := by
  have h1 := hd.one_le_sqrt_W x; nlinarith [Real.mul_self_sqrt (hd.nonneg_W x)]

theorem IsFosterLyapunovDrift.integrable_sqrt_W (hd : IsFosterLyapunovDrift κ F W lam K)
    (x : X) : Integrable (fun y ↦ Real.sqrt (W y)) (κ x) :=
  integrable_of_countable_le (hd.integrable_W x) (fun _ ↦ Real.sqrt_nonneg _) hd.sqrt_W_le_W

theorem IsFosterLyapunovDrift.sqrt_lam_lt_one (hd : IsFosterLyapunovDrift κ F W lam K) :
    Real.sqrt lam < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hd.lam_lt_one)

theorem IsFosterLyapunovDrift.one_sub_sqrt_lam_pos (hd : IsFosterLyapunovDrift κ F W lam K) :
    0 < 1 - Real.sqrt lam := sub_pos.mpr hd.sqrt_lam_lt_one

theorem IsFosterLyapunovDrift.drift_sqrt (hd : IsFosterLyapunovDrift κ F W lam K) (x : X) :
    ∫ y, Real.sqrt (W y) ∂κ x ≤
      Real.sqrt lam * Real.sqrt (W x) + Real.sqrt K * F.indicator 1 x := by
  have hj : (∫ y, Real.sqrt (W y) ∂κ x) ^ 2 ≤ ∫ y, W y ∂κ x :=
    ((even_two.convexOn_pow (𝕜 := ℝ)).map_integral_le (μ := κ x)
      (continuous_pow 2).continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) (hd.integrable_sqrt_W x)
      ((hd.integrable_W x).congr (Filter.Eventually.of_forall fun y ↦
        (Real.sq_sqrt (hd.nonneg_W y)).symm))).trans_eq
      (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ Real.sq_sqrt (hd.nonneg_W y)))
  have h1 : ∫ y, Real.sqrt (W y) ∂κ x ≤ Real.sqrt (∫ y, W y ∂κ x) := by
    rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt hj
  have hF0 : (0 : ℝ) ≤ F.indicator (1 : X → ℝ) x :=
    Set.indicator_nonneg (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) x
  have h3 := sqrt_add_le_sqrt_add_sqrt (mul_nonneg hd.lam_nonneg (hd.nonneg_W x))
    (mul_nonneg (zero_le_one.trans hd.one_le_K) hF0)
  have hind : Real.sqrt (F.indicator (1 : X → ℝ) x) = F.indicator 1 x := by
    classical
    by_cases hx : x ∈ F <;> simp [hx]
  rw [Real.sqrt_mul hd.lam_nonneg, Real.sqrt_mul (zero_le_one.trans hd.one_le_K), hind] at h3
  exact h1.trans ((Real.sqrt_le_sqrt (hd.drift x)).trans h3)

/-- Assumption 6.1 guarantees existence and uniqueness of the invariant probability measure
`π`. -/
theorem IsFosterLyapunovDrift.existsUnique_invariant_probabilityMeasure
    (hd : IsFosterLyapunovDrift κ F W lam K) :
    ∃! π : Measure X, IsProbabilityMeasure π ∧ κ.Invariant π := by
  have := hd.irreducible
  have hsum (a : X) : HasSum (fun y ↦ (κ a).real {y} * W y) (∫ y, W y ∂κ a) := by
    have hi := hd.integrable_W a
    rw [← Measure.sum_smul_dirac (κ a)] at hi
    simpa [integral_smul_measure, integral_dirac, Measure.sum_smul_dirac, measureReal_def,
      smul_eq_mul] using hasSum_integral_measure hi
  refine ProbabilityTheory.Kernel.existsUnique_invariant_probabilityMeasure_of_foster_real κ F
    hd.finite_F hd.nonempty_F (1 - lam) (sub_pos.mpr hd.lam_lt_one) W hd.nonneg_W
    (fun x hx ↦ ⟨(hsum x).summable, by
      rw [(hsum x).tsum_eq]
      have hdr := hd.drift x
      rw [Set.indicator_of_notMem hx, mul_zero, add_zero] at hdr
      nlinarith [hd.one_le_W x, sub_pos.mpr hd.lam_lt_one]⟩)
    (fun a _ ↦ (hsum a).summable)

/-- Under any invariant probability measure `π`, `W` is `π`-integrable with `∫ W dπ ≤ K/(1-λ)`. -/
theorem IsFosterLyapunovDrift.integrable_W_of_invariant
    (hd : IsFosterLyapunovDrift κ F W lam K) {π : Measure X} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) :
    Integrable W π ∧ ∫ x, W x ∂π ≤ K / (1 - lam) := by
  have h1lam : 0 < 1 - lam := sub_pos.mpr hd.lam_lt_one
  have hK0 : 0 ≤ K := zero_le_one.trans hd.one_le_K
  have hlin := κ.lintegral_ofReal_le_of_foster_invariant hπ (f := fun x ↦ (1 - lam) * W x)
    (c := fun x ↦ K * F.indicator 1 x) (V := W)
    (measurable_of_countable _) (measurable_of_countable _) fun x ↦ by
      have hw : 0 ≤ ∫ y, W y ∂κ x := integral_nonneg fun y ↦ hd.nonneg_W y
      have hk : 0 ≤ K * F.indicator 1 x :=
        mul_nonneg hK0 (Set.indicator_nonneg (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) x)
      rw [Kernel.transitionOp_apply, ← ofReal_integral_eq_lintegral_ofReal (hd.integrable_W x)
        (Filter.Eventually.of_forall hd.nonneg_W),
        ← ENNReal.ofReal_add (mul_nonneg h1lam.le (hd.nonneg_W x)) hw,
        ← ENNReal.ofReal_add (hd.nonneg_W x) hk]
      exact ENNReal.ofReal_le_ofReal (by linarith [hd.drift x])
  have hrhs : ∫⁻ x, ENNReal.ofReal (K * F.indicator 1 x) ∂π ≤ ENNReal.ofReal K := by
    calc ∫⁻ x, ENNReal.ofReal (K * F.indicator 1 x) ∂π
        ≤ ∫⁻ _x, ENNReal.ofReal K ∂π := lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal <|
          mul_le_of_le_one_right hK0
            (Set.indicator_le_self' (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) x)
      _ = ENNReal.ofReal K := by simp
  have hl_lt : ∫⁻ x, ENNReal.ofReal (W x) ∂π ≤ ENNReal.ofReal (K / (1 - lam)) := by
    have hmul : ENNReal.ofReal (1 - lam) * ∫⁻ x, ENNReal.ofReal (W x) ∂π =
        ∫⁻ x, ENNReal.ofReal ((1 - lam) * W x) ∂π := by
      rw [← lintegral_const_mul _ (measurable_of_countable _).ennreal_ofReal]
      exact lintegral_congr fun x ↦ (ENNReal.ofReal_mul h1lam.le).symm
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr h1lam.le),
      ENNReal.ofReal_inv_of_pos h1lam, mul_comm (ENNReal.ofReal (1 - lam))⁻¹]
    exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr h1lam).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr
        (by rw [mul_comm]; exact hmul.trans_le (hlin.trans hrhs))
  have hint : Integrable W π := by
    refine ⟨(measurable_of_countable W).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    calc ∫⁻ x, ‖W x‖ₑ ∂π = ∫⁻ x, ENNReal.ofReal (W x) ∂π := lintegral_congr fun x ↦ by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hd.nonneg_W x)]
      _ < ∞ := lt_of_le_of_lt hl_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hd.nonneg_W) hint.1]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hl_lt).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg hK0 h1lam.le))

/-- Geometric moment bound for `W(X_t)`:
`𝔼_{x₀}[W(X_t)] ≤ λ^t W(x₀) + K (1 - λ^t)/(1 - λ) ≤ W(x₀) + K/(1 - λ)`. -/
theorem IsFosterLyapunovDrift.integrable_and_integral_W_eval_le
    (hd : IsFosterLyapunovDrift κ F W lam K) (x₀ : X) (t : ℕ) :
    Integrable (fun ω : ℕ → X ↦ W (ω t)) (markovChainLaw (Measure.dirac x₀) κ) ∧
      ∫ ω : ℕ → X, W (ω t) ∂markovChainLaw (Measure.dirac x₀) κ ≤
        lam ^ t * W x₀ + K * (1 - lam ^ t) / (1 - lam) ∧
      lam ^ t * W x₀ + K * (1 - lam ^ t) / (1 - lam) ≤ W x₀ + K / (1 - lam) := by
  have hind_le (y : X) : F.indicator (1 : X → ℝ) y ≤ 1 :=
    Set.indicator_le_self' (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) y
  exact integrable_and_integral_eval_le_of_geometric_drift κ hd.nonneg_W hd.lam_nonneg
    hd.lam_lt_one (zero_le_one.trans hd.one_le_K) hd.integrable_W (fun y ↦ (hd.drift y).trans
      (add_le_add le_rfl
        (mul_le_of_le_one_right (zero_le_one.trans hd.one_le_K) (hind_le y)))) x₀ t

/-- Uniform geometric moment bound for `√W(X_t)` and `L²(ℙ_{x₀})` membership. -/
theorem IsFosterLyapunovDrift.memLp_and_integral_sqrt_W_eval_le
    (hd : IsFosterLyapunovDrift κ F W lam K) (x₀ : X) (t : ℕ) :
    MemLp (fun ω : ℕ → X ↦ Real.sqrt (W (ω t))) 2 (markovChainLaw (Measure.dirac x₀) κ) ∧
      Integrable (fun ω : ℕ → X ↦ Real.sqrt (W (ω t))) (markovChainLaw (Measure.dirac x₀) κ) ∧
      ∫ ω : ℕ → X, Real.sqrt (W (ω t)) ∂markovChainLaw (Measure.dirac x₀) κ ≤
        Real.sqrt (W x₀) + Real.sqrt K / (1 - Real.sqrt lam) := by
  have hind_le (y : X) : F.indicator (1 : X → ℝ) y ≤ 1 :=
    Set.indicator_le_self' (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) y
  have hsq := integrable_and_integral_eval_le_of_geometric_drift κ
    (fun _ ↦ Real.sqrt_nonneg _) (Real.sqrt_nonneg lam) hd.sqrt_lam_lt_one (Real.sqrt_nonneg K)
    hd.integrable_sqrt_W (fun y ↦ (hd.drift_sqrt y).trans (add_le_add le_rfl
      (mul_le_of_le_one_right (Real.sqrt_nonneg K) (hind_le y)))) x₀ t
  refine ⟨?_, hsq.1, hsq.2.1.trans hsq.2.2⟩
  have hm : AEStronglyMeasurable (fun ω : ℕ → X ↦ Real.sqrt (W (ω t)))
      (markovChainLaw (Measure.dirac x₀) κ) :=
    ((measurable_of_countable (fun y ↦ Real.sqrt (W y))).comp
      (measurable_pi_apply t)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm]
  exact (hd.integrable_and_integral_W_eval_le x₀ t).1.congr
    (Filter.Eventually.of_forall fun ω ↦ (Real.sq_sqrt (hd.nonneg_W _)).symm)

end Assumption6_1

/-! ### Section 6.2 & Appendix C: Lemma 6.2 and Corollary 6.3 -/

section Lemma6_2_Corollary6_3

variable {X : Type*} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
  {κ : Kernel X X} [IsMarkovKernel κ] {F : Set X} {W : X → ℝ} {lam K : ℝ}

private lemma coe_untopD_min_eq {N : ℕ} (t : WithTop ℕ) :
    WithTop.some ((min (N : WithTop ℕ) t).untopD (0 : ℕ)) = min (N : WithTop ℕ) t := by
  cases hm : min (N : WithTop ℕ) t with
  | top => exact absurd hm (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _))
  | coe m => rfl

private lemma untopD_min_le {N : ℕ} (t : WithTop ℕ) :
    (min (N : WithTop ℕ) t).untopD (0 : ℕ) ≤ N :=
  WithTop.coe_le_coe.mp ((coe_untopD_min_eq t).trans_le (min_le_left _ _))

private lemma lt_untopD_min_iff {N : ℕ} {t : WithTop ℕ} {k : ℕ} (hk : k < N) :
    k < (min (N : WithTop ℕ) t).untopD (0 : ℕ) ↔ (k : WithTop ℕ) < t := by
  have hk' : (k : WithTop ℕ) < N := WithTop.coe_lt_coe.mpr hk
  rw [← WithTop.coe_lt_coe, coe_untopD_min_eq, lt_min_iff]
  simp [hk']

private lemma sum_range_untopD_min_eq {N : ℕ} (t : WithTop ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range ((min (N : WithTop ℕ) t).untopD (0 : ℕ)), f k =
      ∑ k ∈ Finset.range N, if (k : WithTop ℕ) < t then f k else 0 := by
  have hle := untopD_min_le (N := N) t
  rw [← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun k ↦ ?_) fun _ _ ↦ rfl
  simp only [Finset.mem_range, Finset.mem_filter]
  exact ⟨fun hk ↦ ⟨hk.trans_le hle, (lt_untopD_min_iff (hk.trans_le hle)).mp hk⟩,
    fun ⟨hkN, hkt⟩ ↦ (lt_untopD_min_iff hkN).mpr hkt⟩

private lemma untopD_coe_real_eq_toReal (t : WithTop ℕ) :
    (((t.untopD (0 : ℕ) : ℕ) : ℝ)) = (ENat.toENNReal t).toReal := by
  cases t with
  | top =>
    have h : (ENat.toENNReal (⊤ : ℕ∞)).toReal = 0 := by rw [ENat.toENNReal_top, ENNReal.toReal_top]
    exact (by simp : (((⊤ : WithTop ℕ).untopD (0 : ℕ) : ℕ) : ℝ) = 0).trans h.symm
  | coe m => change ((m : ℕ) : ℝ) = (ENat.toENNReal (m : ℕ∞)).toReal; simp [ENat.toENNReal_coe]

/-- **Lemma 6.2**: Truncated stopping-time drift bound for any stopping time `τ` taking values
in `ℕ⁺ ∪ {∞}` and any truncation horizon `N ≥ 1`. -/
theorem IsFosterLyapunovDrift.integral_stopped_sqrt_W_le
    (hd : IsFosterLyapunovDrift κ F W lam K) {τ : (ℕ → X) → WithTop ℕ}
    (hτ : IsStoppingTime Filtration.piLE τ) (hτ_ge : ∀ ω, 1 ≤ τ ω) {N : ℕ} (hN : 1 ≤ N)
    (x : X) :
    let P := markovChainLaw (Measure.dirac x) κ
    let T : (ℕ → X) → ℕ := fun ω ↦ (min (N : WithTop ℕ) (τ ω)).untopD (0 : ℕ)
    Integrable (fun ω ↦ (T ω : ℝ)) P ∧
      Integrable (fun ω ↦ ∑ t ∈ Finset.range (T ω), Real.sqrt (W (ω t))) P ∧
      Integrable (fun ω ↦ ∑ t ∈ Finset.range (T ω), F.indicator (1 : X → ℝ) (ω t)) P ∧
      ∫ ω, (T ω : ℝ) ∂P ≤ ∫ ω, ∑ t ∈ Finset.range (T ω), Real.sqrt (W (ω t)) ∂P ∧
      ∫ ω, ∑ t ∈ Finset.range (T ω), Real.sqrt (W (ω t)) ∂P ≤
        (Real.sqrt (W x) - 1 +
          Real.sqrt K * ∫ ω, ∑ t ∈ Finset.range (T ω), F.indicator (1 : X → ℝ) (ω t) ∂P) /
          (1 - Real.sqrt lam) := by
  intro P T
  have hT_int : Integrable (fun ω ↦ (T ω : ℝ)) P :=
    Integrable.of_bound ((measurable_of_countable (fun a : WithTop ℕ ↦
      (((min (N : WithTop ℕ) a).untopD 0 : ℕ) : ℝ))).comp hτ.measurable').aestronglyMeasurable
      (N : ℝ) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast untopD_min_le (τ ω))
  have hEt (t : ℕ) : MeasurableSet[Filtration.piLE t] {ω | (t : WithTop ℕ) < τ ω} :=
    hτ.measurableSet_gt t
  have hEt' (t : ℕ) : MeasurableSet {ω | (t : WithTop ℕ) < τ ω} := Filtration.le _ t _ (hEt t)
  have hW_int (t : ℕ) : Integrable (fun ω ↦ Real.sqrt (W (ω t))) P :=
    (hd.memLp_and_integral_sqrt_W_eval_le x t).2.1
  have hF_int (t : ℕ) : Integrable (fun ω : ℕ → X ↦ F.indicator (1 : X → ℝ) (ω t)) P :=
    Integrable.of_bound ((measurable_of_countable (fun y : X ↦
      F.indicator (1 : X → ℝ) y)).comp (measurable_pi_apply t)).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun ω ↦ by
        classical
        rw [Real.norm_eq_abs, Set.indicator_apply]; split_ifs <;> norm_num)
  have hsum_int {f : ℕ → (ℕ → X) → ℝ} (hf : ∀ t, Integrable (f t) P) :
      Integrable (fun ω ↦ ∑ t ∈ Finset.range (T ω), f t ω) P := by
    have h_eq : (fun ω ↦ ∑ t ∈ Finset.range (T ω), f t ω) =
        fun ω ↦ ∑ t ∈ Finset.range N, {w | (t : WithTop ℕ) < τ w}.indicator (f t) ω := by
      ext ω; dsimp only [T]; rw [sum_range_untopD_min_eq]
      exact Finset.sum_congr rfl fun t _ ↦ by simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    rw [h_eq]; exact integrable_finsetSum (Finset.range N) fun t _ ↦ (hf t).indicator (hEt' t)
  have hsumW := hsum_int hW_int
  have hsumF := hsum_int hF_int
  have hleft : ∫ ω, (T ω : ℝ) ∂P ≤ ∫ ω, ∑ t ∈ Finset.range (T ω), Real.sqrt (W (ω t)) ∂P := by
    refine integral_mono hT_int hsumW fun ω ↦ ?_
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using
      Finset.sum_le_sum fun t (_ : t ∈ Finset.range (T ω)) ↦ hd.one_le_sqrt_W (ω t)
  have hcond (t : ℕ) :
      ∫ ω in {ω | (t : WithTop ℕ) < τ ω}, Real.sqrt (W (ω (t + 1))) ∂P =
        ∫ ω in {ω | (t : WithTop ℕ) < τ ω}, (∫ y, Real.sqrt (W y) ∂κ (ω t)) ∂P := by
    have hpow_int : Integrable (fun η : ℕ → X ↦ Real.sqrt (W (η 1)))
        (markovChainLaw ((κ ^ t : Kernel X X) ∘ₘ Measure.dirac x) κ) := by
      rw [Measure.dirac_bind (κ ^ t : Kernel X X).measurable]
      have hm : (markovChainLaw ((κ ^ t) x) κ).map (fun η : ℕ → X ↦ η 1) = (κ ^ (t + 1)) x := by
        rw [Measure.markovChainLaw_map_eval, ← Kernel.comp_apply, ← Kernel.pow_add, add_comm 1 t]
      have hsq1 : Integrable (fun y ↦ Real.sqrt (W y)) ((κ ^ (t + 1)) x) := by
        rw [← map_eval_markovChainLaw_dirac κ x (t + 1)]
        exact (integrable_map_measure (μ := P) (f := fun ω : ℕ → X ↦ ω (t + 1))
          (g := fun y ↦ Real.sqrt (W y))
          (measurable_of_countable _).aestronglyMeasurable
          (measurable_pi_apply (t + 1)).aemeasurable).mpr (hW_int (t + 1))
      exact (integrable_map_measure (μ := markovChainLaw ((κ ^ t) x) κ)
        (f := fun η : ℕ → X ↦ η 1) (g := fun y ↦ Real.sqrt (W y))
        (measurable_of_countable _).aestronglyMeasurable
        (measurable_pi_apply 1).aemeasurable).mp (hm.symm ▸ hsq1)
    have hce := Measure.condExp_shift_iterate_markovChainLaw (Measure.dirac x) κ t hpow_int
    have hshift : (fun ω : ℕ → X ↦ Real.sqrt (W (((shift X)^[t] ω) 1))) =
        fun ω ↦ Real.sqrt (W (ω (t + 1))) := by ext ω; simp [shift_iterate_apply, Nat.add_comm]
    rw [hshift] at hce
    refine (setIntegral_condExp (Filtration.le _ t) (hW_int (t + 1)) (hEt t)).symm.trans
      (setIntegral_congr_ae (hEt' t) ?_)
    filter_upwards [hce] with ω hω _
    rw [hω, ← integral_map (μ := markovChainLaw (Measure.dirac (ω t)) κ)
        (φ := fun η : ℕ → X ↦ η 1) (measurable_pi_apply 1).aemeasurable
        (measurable_of_countable (fun y ↦ Real.sqrt (W y))).aestronglyMeasurable,
      map_eval_markovChainLaw_dirac κ (ω t) 1, pow_one]
  have hite_int (f : ℕ → (ℕ → X) → ℝ) (hf : ∀ t, Integrable (f t) P) (t : ℕ) :
      Integrable (fun ω ↦ if (t : WithTop ℕ) < τ ω then f t ω else 0) P :=
    ((hf t).indicator (hEt' t)).congr (Filter.Eventually.of_forall fun ω ↦ by
      simp only [Set.indicator_apply, Set.mem_ofPred_eq])
  have hstep_le (t : ℕ) :
      ∫ ω, (if (t : WithTop ℕ) < τ ω then Real.sqrt (W (ω (t + 1))) - Real.sqrt (W (ω t))
        else 0) ∂P ≤
        (Real.sqrt lam - 1) * ∫ ω, (if (t : WithTop ℕ) < τ ω then Real.sqrt (W (ω t)) else 0) ∂P +
          Real.sqrt K * ∫ ω, (if (t : WithTop ℕ) < τ ω then F.indicator (1 : X → ℝ) (ω t)
            else 0) ∂P := by
    have hset_eq (g : (ℕ → X) → ℝ) :
        ∫ ω, (if (t : WithTop ℕ) < τ ω then g ω else 0) ∂P =
          ∫ ω in {ω | (t : WithTop ℕ) < τ ω}, g ω ∂P := by
      rw [← integral_indicator (hEt' t)]
      congr 1; ext ω; by_cases h : (t : WithTop ℕ) < τ ω <;> simp [h]
    rw [hset_eq, hset_eq, hset_eq]
    have hdrift_int : IntegrableOn (fun ω ↦ ∫ y, Real.sqrt (W y) ∂κ (ω t))
        {ω | (t : WithTop ℕ) < τ ω} P := by
      have hind_le (y : X) : F.indicator (1 : X → ℝ) y ≤ 1 :=
        Set.indicator_le_self' (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) y
      exact (((hW_int t).const_mul (Real.sqrt lam)).add (integrable_const (Real.sqrt K))).mono'
        ((measurable_of_countable (fun y ↦ ∫ w, Real.sqrt (W w) ∂κ y)).comp
          (measurable_pi_apply t)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          change |∫ y, Real.sqrt (W y) ∂κ (ω t)| ≤
            Real.sqrt lam * Real.sqrt (W (ω t)) + Real.sqrt K
          rw [abs_of_nonneg (integral_nonneg fun _ ↦ Real.sqrt_nonneg _)]
          exact (hd.drift_sqrt (ω t)).trans (add_le_add le_rfl
            (mul_le_of_le_one_right (Real.sqrt_nonneg K) (hind_le (ω t))))) |>.integrableOn
    rw [integral_sub (hW_int (t + 1)).integrableOn (hW_int t).integrableOn, hcond t,
      ← integral_sub hdrift_int (hW_int t).integrableOn]
    have hmono := setIntegral_mono_on (hdrift_int.sub (hW_int t).integrableOn)
      (((hW_int t).integrableOn.const_mul (Real.sqrt lam - 1)).add
        ((hF_int t).integrableOn.const_mul (Real.sqrt K)))
      (hEt' t) (fun ω _ ↦ by
        change (∫ y, Real.sqrt (W y) ∂κ (ω t)) - Real.sqrt (W (ω t)) ≤
          (Real.sqrt lam - 1) * Real.sqrt (W (ω t)) + Real.sqrt K * F.indicator 1 (ω t)
        linarith [hd.drift_sqrt (ω t)])
    simp only [Pi.sub_apply, Pi.add_apply] at hmono
    rwa [integral_add ((hW_int t).integrableOn.const_mul _) ((hF_int t).integrableOn.const_mul _),
      integral_const_mul, integral_const_mul] at hmono
  have hT_ge : ∀ ω, 1 ≤ T ω := fun ω ↦ WithTop.coe_le_coe.mp
    ((coe_untopD_min_eq (τ ω)).symm ▸ le_min (WithTop.coe_le_coe.mpr hN) (hτ_ge ω))
  have htel : ∀ᵐ ω ∂P, 1 ≤ Real.sqrt (W x) + ∑ t ∈ Finset.range N,
      (if (t : WithTop ℕ) < τ ω then Real.sqrt (W (ω (t + 1))) - Real.sqrt (W (ω t)) else 0) := by
    filter_upwards [markovChainLaw_dirac_ae_apply_zero κ x] with ω hω0
    rw [← sum_range_untopD_min_eq (τ ω), Finset.sum_range_sub (fun t ↦ Real.sqrt (W (ω t))), hω0]
    linarith [hd.one_le_sqrt_W (ω (T ω)), hT_ge ω]
  have hint_diff := integrable_finsetSum (Finset.range N) fun t _ ↦
    hite_int (fun s ω ↦ Real.sqrt (W (ω (s + 1))) - Real.sqrt (W (ω s)))
      (fun s ↦ (hW_int (s + 1)).sub (hW_int s)) t
  have hint_tel : (1 : ℝ) ≤ Real.sqrt (W x) + ∑ t ∈ Finset.range N,
      ∫ ω, (if (t : WithTop ℕ) < τ ω then Real.sqrt (W (ω (t + 1))) - Real.sqrt (W (ω t))
        else 0) ∂P := by
    have h0 := integral_mono_ae (integrable_const (1 : ℝ))
      (((integrable_const (Real.sqrt (W x))).add hint_diff).congr (Filter.Eventually.of_forall
        fun ω ↦ rfl)) htel
    simp only [Pi.add_apply] at h0
    rw [integral_add (integrable_const _) hint_diff, integral_finsetSum (Finset.range N) fun t _ ↦
      hite_int (fun s ω ↦ Real.sqrt (W (ω (s + 1))) - Real.sqrt (W (ω s)))
        (fun s ↦ (hW_int (s + 1)).sub (hW_int s)) t] at h0
    simpa [integral_const, smul_eq_mul, Measure.real_def] using h0
  have hsum_bd := Finset.sum_le_sum fun t (_ : t ∈ Finset.range N) ↦ hstep_le t
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← integral_finsetSum (Finset.range N) (fun t _ ↦ hite_int (fun s ω ↦ Real.sqrt (W (ω s)))
      hW_int t),
    ← integral_finsetSum (Finset.range N) (fun t _ ↦ hite_int (fun s ω ↦ F.indicator 1 (ω s))
      hF_int t)] at hsum_bd
  simp_rw [← sum_range_untopD_min_eq] at hsum_bd
  refine ⟨hT_int, hsumW, hsumF, hleft, ?_⟩
  rw [le_div_iff₀ hd.one_sub_sqrt_lam_pos]; linarith

/-- The `k`-th positive return time `τ_F^{(k)}` to `F` (`τ_F^{(1)} = inf {t > 0 : X_t ∈ F}`,
`τ_F^{(k)} = inf {t > τ_F^{(k-1)} : X_t ∈ F}` for `k > 1`, `τ_F^{(0)} = 0`). -/
@[expose] noncomputable def succSetReturnTime (F : Set X) (k : ℕ) : (ℕ → X) → WithTop ℕ :=
  successiveVisit
    (fun t ω ↦ if t = 0 then true else @decide (ω t ∈ F) (Classical.propDecidable _)) true k

omit [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X] in
theorem succSetReturnTime_def (F : Set X) (k : ℕ) :
    succSetReturnTime F k = successiveVisit
      (fun t ω ↦ if t = 0 then true else @decide (ω t ∈ F) (Classical.propDecidable _)) true k :=
  rfl

omit [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X] in
@[simp]
theorem succSetReturnTime_zero (F : Set X) (ω : ℕ → X) : succSetReturnTime F 0 ω = 0 := by
  classical
  rw [succSetReturnTime_def, successiveVisit_zero, hittingAfter_def]
  dsimp only
  have h0 : 0 ≤ 0 ∧ (if (0 : ℕ) = 0 then true else
      @decide (ω 0 ∈ F) (Classical.propDecidable _)) ∈ ({true} : Set Bool) := ⟨le_rfl, by simp⟩
  split_ifs with h
  · exact congrArg ((↑) : ℕ → WithTop ℕ) (le_antisymm (Nat.sInf_le h0) (Nat.zero_le _))
  · exact absurd ⟨0, h0⟩ h

omit [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X] in
private lemma hittingAfter_visitProc_eq (F : Set X) {m : ℕ} (hm : 1 ≤ m) (ω : ℕ → X) :
    hittingAfter (fun t ω ↦ if t = 0 then true else
        @decide (ω t ∈ F) (Classical.propDecidable _)) {true} m ω =
      hittingAfter (fun t ω ↦ ω t) F m ω := by
  apply WithTop.eq_of_forall_le_coe_iff; intro r
  rw [hittingAfter_le_iff (i := r), hittingAfter_le_iff (i := r)]
  refine ⟨fun ⟨j, ⟨hmj, hjr⟩, hmem⟩ ↦ ⟨j, ⟨hmj, hjr⟩, ?_⟩,
    fun ⟨j, ⟨hmj, hjr⟩, hmem⟩ ↦ ⟨j, ⟨hmj, hjr⟩, ?_⟩⟩ <;>
    · have hj0 : j ≠ 0 := by omega
      simpa [hj0] using hmem

omit [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X] in
theorem succSetReturnTime_one (F : Set X) :
    succSetReturnTime F 1 = hittingAfter (fun k ω ↦ ω k) F 1 := by
  ext ω
  rw [succSetReturnTime_def, successiveVisit_one_eq_hittingAfter_of_zero (by simp),
    hittingAfter_visitProc_eq F le_rfl ω]

omit [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X] in
theorem succSetReturnTime_succ_of_eq (F : Set X) {k n : ℕ} {ω : ℕ → X}
    (h : succSetReturnTime F k ω = n) :
    succSetReturnTime F (k + 1) ω = hittingAfter (fun t ω ↦ ω t) F (n + 1) ω := by
  rw [succSetReturnTime_def, successiveVisit_succ_eq_hittingAfter h,
    hittingAfter_visitProc_eq F (Nat.succ_pos n) ω]

omit [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X] in
theorem succSetReturnTime_monotone (F : Set X) (ω : ℕ → X) :
    Monotone fun k ↦ succSetReturnTime F k ω :=
  successiveVisit_monotone _ true ω

omit [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X] in
theorem one_le_succSetReturnTime (F : Set X) {k : ℕ} (hk : 1 ≤ k) (ω : ℕ → X) :
    1 ≤ succSetReturnTime F k ω :=
  (show (1 : WithTop ℕ) ≤ succSetReturnTime F 1 ω by
    rw [succSetReturnTime_one]; exact le_hittingAfter ω).trans (succSetReturnTime_monotone F ω hk)

theorem isStoppingTime_succSetReturnTime (F : Set X) (k : ℕ) :
    IsStoppingTime Filtration.piLE (succSetReturnTime F k) := by
  refine Adapted.isStoppingTime_successiveVisit ?_ (measurableSet_singleton true) k
  intro t; cases t with
  | zero => exact measurable_const
  | succ s =>
    have hm : Measurable[Filtration.piLE (s + 1)]
        (fun ω : ℕ → X ↦ @decide (ω (s + 1) ∈ F) (Classical.propDecidable _)) :=
      (measurable_of_countable
        (fun x : X ↦ @decide (x ∈ F) (Classical.propDecidable _))).comp
        (Filtration.adapted_piLE (s + 1))
    simpa [Nat.succ_ne_zero] using hm

omit [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X] in
private lemma visitCount_visitProc_eq {F : Set X} {ω : ℕ → X} {m : ℕ} (hm : 1 ≤ m) :
    visitCount (fun i ↦ if i = 0 then true else @decide (ω i ∈ F) (Classical.propDecidable _))
        true m =
      1 + ((Finset.Ico 1 m).filter (fun t ↦ @decide (ω t ∈ F) (Classical.propDecidable _) =
        true)).card := by
  classical
  have hvc (n : ℕ) :
      visitCount (fun i ↦ if i = 0 then true else @decide (ω i ∈ F) (Classical.propDecidable _))
          true (n + 1) =
        1 + ((Finset.Ico 1 (n + 1)).filter (fun t ↦
          @decide (ω t ∈ F) (Classical.propDecidable _) = true)).card := by
    induction n with
    | zero => simp [visitCount_zero]
    | succ n ih =>
      have hico : Finset.Ico 1 (n + 1 + 1) = insert (n + 1) (Finset.Ico 1 (n + 1)) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [visitCount_succ, ih, hico, Finset.filter_insert]
      by_cases hmem : ω (n + 1) ∈ F
      · simp [hmem]; ring
      · simp [hmem]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  exact hvc n

omit [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X] in
private lemma sum_indicator_F_le_of_lt_succSetReturnTime {F : Set X} {k N : ℕ} (hk : 1 ≤ k)
    (hN : 1 ≤ N) (ω : ℕ → X) :
    ∑ t ∈ Finset.range ((min (N : WithTop ℕ) (succSetReturnTime F k ω)).untopD (0 : ℕ)),
        F.indicator (1 : X → ℝ) (ω t) ≤ (k - 1 : ℝ) + F.indicator 1 (ω 0) := by
  classical
  set m := (min (N : WithTop ℕ) (succSetReturnTime F k ω)).untopD (0 : ℕ)
  have hm1 : 1 ≤ m := WithTop.coe_le_coe.mp (by
    dsimp only [m]; rw [coe_untopD_min_eq]
    exact le_min (WithTop.coe_le_coe.mpr hN) (one_le_succSetReturnTime F hk ω))
  have hm_le : (m : WithTop ℕ) ≤ succSetReturnTime F k ω :=
    (coe_untopD_min_eq (succSetReturnTime F k ω)).trans_le (min_le_right _ _)
  have hnot_lt : ¬ succSetReturnTime F k ω < (m : WithTop ℕ) := not_lt.mpr hm_le
  rw [succSetReturnTime_def, successiveVisit_lt_iff, not_lt,
    visitCount_visitProc_eq hm1] at hnot_lt
  have hcard_le : ((Finset.Ico 1 m).filter (fun t ↦
      @decide (ω t ∈ F) (Classical.propDecidable _) = true)).card ≤ k - 1 := by omega
  have hsplit : Finset.range m = insert 0 (Finset.Ico 1 m) := by
    ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp), add_comm (F.indicator 1 (ω 0))]
  have hsum_ico : ∑ t ∈ Finset.Ico 1 m, F.indicator (1 : X → ℝ) (ω t) =
      (((Finset.Ico 1 m).filter (fun t ↦
        @decide (ω t ∈ F) (Classical.propDecidable _) = true)).card : ℝ) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by by_cases ht : ω t ∈ F <;> simp [ht]
  have hcard_real : (((Finset.Ico 1 m).filter (fun t ↦
      @decide (ω t ∈ F) (Classical.propDecidable _) = true)).card : ℝ) ≤ (k : ℝ) - 1 := by
    have := (Nat.cast_le (α := ℝ)).mpr hcard_le; rwa [Nat.cast_sub hk, Nat.cast_one] at this
  linarith

omit [Countable X] [MeasurableSingletonClass X] in
private lemma lintegral_stopped_sum_of_monotone_bound {P : Measure (ℕ → X)}
    {τ : (ℕ → X) → WithTop ℕ} (hτ : Measurable τ)
    {f : ℕ → (ℕ → X) → ℝ} (hf_meas : ∀ t, Measurable (f t)) (hf_nn : ∀ t ω, 0 ≤ f t ω)
    (hf_int : ∀ N : ℕ, Integrable (fun ω ↦
      ∑ t ∈ Finset.range ((min ((N + 1 : ℕ) : WithTop ℕ) (τ ω)).untopD (0 : ℕ)), f t ω) P)
    {C : ℝ} (hbd : ∀ N : ℕ, 1 ≤ N →
      ∫ ω, ∑ t ∈ Finset.range ((min (N : WithTop ℕ) (τ ω)).untopD (0 : ℕ)), f t ω ∂P ≤ C) :
    ∫⁻ ω, ∑' t : ℕ, {w | (t : WithTop ℕ) < τ w}.indicator
        (fun w ↦ ENNReal.ofReal (f t w)) ω ∂P ≤ ENNReal.ofReal C := by
  let g (t : ℕ) (ω : ℕ → X) : ℝ≥0∞ :=
    {w | (t : WithTop ℕ) < τ w}.indicator (fun w ↦ ENNReal.ofReal (f t w)) ω
  have hg_meas (t : ℕ) : Measurable (g t) :=
    (ENNReal.measurable_ofReal.comp (hf_meas t)).indicator
      ((measurableSet_Ioi : MeasurableSet (Set.Ioi (t : WithTop ℕ))).preimage hτ)
  rw [lintegral_tsum fun t ↦ (hg_meas t).aemeasurable, ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N ↦ ?_
  cases N with
  | zero => simp
  | succ N =>
    rw [← lintegral_finsetSum _ fun t _ ↦ hg_meas t]
    have hsum_eq (ω : ℕ → X) : ∑ t ∈ Finset.range (N + 1), g t ω = ENNReal.ofReal
        (∑ t ∈ Finset.range ((min ((N + 1 : ℕ) : WithTop ℕ) (τ ω)).untopD (0 : ℕ)), f t ω) := by
      rw [sum_range_untopD_min_eq, ENNReal.ofReal_sum_of_nonneg (fun t _ ↦ by
        by_cases h : (t : WithTop ℕ) < τ ω <;> simp [h, hf_nn t ω])]
      exact Finset.sum_congr rfl fun t _ ↦ by by_cases h : (t : WithTop ℕ) < τ ω <;> simp [g, h]
    simp_rw [hsum_eq]
    rw [← ofReal_integral_eq_lintegral_ofReal (hf_int N)
      (Filter.Eventually.of_forall fun ω ↦ Finset.sum_nonneg fun t _ ↦ hf_nn t ω)]
    exact ENNReal.ofReal_le_ofReal (hbd (N + 1) (Nat.succ_pos N))

omit [Countable X] [MeasurableSingletonClass X] in
private lemma lintegral_toENNReal_le_of_trunc_bound {P : Measure (ℕ → X)}
    {τ : (ℕ → X) → WithTop ℕ} (hτ : IsStoppingTime Filtration.piLE τ)
    {M : ℝ} (hM : 0 ≤ M)
    (hint : ∀ N : ℕ, 1 ≤ N →
      Integrable (fun ω ↦ (((min (N : WithTop ℕ) (τ ω)).untopD 0 : ℕ) : ℝ)) P)
    (hbd : ∀ N : ℕ, 1 ≤ N →
      ∫ ω, (((min (N : WithTop ℕ) (τ ω)).untopD 0 : ℕ) : ℝ) ∂P ≤ M) :
    ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≤ ENNReal.ofReal M ∧ (∀ᵐ ω ∂P, τ ω ≠ ⊤) ∧
      Integrable (fun ω ↦ (((τ ω).untopD 0 : ℕ) : ℝ)) P ∧
      ∫ ω, (((τ ω).untopD 0 : ℕ) : ℝ) ∂P = (∫⁻ ω, ENat.toENNReal (τ ω) ∂P).toReal ∧
      ∫ ω, (((τ ω).untopD 0 : ℕ) : ℝ) ∂P ≤ M := by
  have hm_lt (t : ℕ) : MeasurableSet {w | (t : WithTop ℕ) < τ w} :=
    (measurableSet_Ioi : MeasurableSet (Set.Ioi (t : WithTop ℕ))).preimage hτ.measurable'
  have hlin : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≤ ENNReal.ofReal M := by
    rw [lintegral_toENNReal_eq_tsum_measure_gt P hτ.measurable', ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N ↦ ?_
    cases N with
    | zero => simp
    | succ N =>
      have hmeas (t : ℕ) : Measurable fun ω ↦
          {w | (t : WithTop ℕ) < τ w}.indicator (fun _ ↦ ENNReal.ofReal 1) ω :=
        measurable_const.indicator (hm_lt t)
      have hsum_eq : ∑ t ∈ Finset.range (N + 1), P {w | (t : WithTop ℕ) < τ w} =
          ∫⁻ ω, ENNReal.ofReal
            (((min ((N + 1 : ℕ) : WithTop ℕ) (τ ω)).untopD 0 : ℕ) : ℝ) ∂P := by
        have h1 (t : ℕ) : P {w | (t : WithTop ℕ) < τ w} =
            ∫⁻ ω, {w | (t : WithTop ℕ) < τ w}.indicator (fun _ ↦ ENNReal.ofReal 1) ω ∂P := by
          simp_rw [ENNReal.ofReal_one]; exact (lintegral_indicator_one (hm_lt t)).symm
        simp_rw [h1, ← lintegral_finsetSum _ fun t _ ↦ hmeas t]
        refine lintegral_congr fun ω ↦ ?_
        have hsum_ind : ∑ t ∈ Finset.range (N + 1),
            {w | (t : WithTop ℕ) < τ w}.indicator (fun _ ↦ (1 : ℝ)) ω =
              (((min ((N + 1 : ℕ) : WithTop ℕ) (τ ω)).untopD 0 : ℕ) : ℝ) := by
          simpa [Set.indicator_apply] using
            (sum_range_untopD_min_eq (N := N + 1) (τ ω) (fun _ ↦ 1)).symm
        rw [← hsum_ind, ENNReal.ofReal_sum_of_nonneg (fun t _ ↦ by
          by_cases h : (t : WithTop ℕ) < τ ω <;> simp [h])]
        exact Finset.sum_congr rfl fun t _ ↦ by by_cases h : (t : WithTop ℕ) < τ ω <;> simp [h]
      rw [hsum_eq, ← ofReal_integral_eq_lintegral_ofReal (hint (N + 1) (Nat.succ_pos N))
        (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hbd (N + 1) (Nat.succ_pos N))
  have hm : Measurable fun ω ↦ ENat.toENNReal (τ ω) :=
    (measurable_of_countable (fun a : WithTop ℕ ↦ ENat.toENNReal a)).comp hτ.measurable'
  have hlt_top := ae_lt_top hm (lt_of_le_of_lt hlin ENNReal.ofReal_lt_top).ne
  have hae : ∀ᵐ ω ∂P, τ ω ≠ ⊤ := hlt_top.mono fun ω hω htop ↦ by
    rw [htop] at hω; exact absurd (by erw [ENat.toENNReal_top] at hω; exact hω) (lt_irrefl ∞)
  have hint_r : Integrable (fun ω ↦ (((τ ω).untopD 0 : ℕ) : ℝ)) P := by
    simp_rw [untopD_coe_real_eq_toReal]
    exact integrable_toReal_of_lintegral_ne_top hm.aemeasurable
      (lt_of_le_of_lt hlin ENNReal.ofReal_lt_top).ne
  have heq_r : ∫ ω, (((τ ω).untopD 0 : ℕ) : ℝ) ∂P = (∫⁻ ω, ENat.toENNReal (τ ω) ∂P).toReal := by
    simp_rw [untopD_coe_real_eq_toReal]; exact integral_toReal hm.aemeasurable hlt_top
  exact ⟨hlin, hae, hint_r, heq_r,
    heq_r ▸ (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin).trans_eq (ENNReal.toReal_ofReal hM)⟩

/-- **Corollary 6.3**: For all `k ≥ 1` and all initial states `x : X`, the `k`-th positive return
time `τ_F^{(k)}` to `F` is almost surely finite with finite expected value bounded explicitly. -/
theorem IsFosterLyapunovDrift.ae_succSetReturnTime_ne_top_and_integral_le
    (hd : IsFosterLyapunovDrift κ F W lam K) {k : ℕ} (hk : 1 ≤ k) (x : X) :
    let P := markovChainLaw (Measure.dirac x) κ
    let τ := succSetReturnTime F k
    (∀ᵐ ω ∂P, τ ω ≠ ⊤) ∧
      Integrable (fun ω ↦ (((τ ω).untopD (0 : ℕ) : ℕ) : ℝ)) P ∧
      ∫ ω, (((τ ω).untopD (0 : ℕ) : ℕ) : ℝ) ∂P ≤
        (Real.sqrt (W x) - 1 + Real.sqrt K * ((k - 1 : ℝ) + F.indicator 1 x)) /
          (1 - Real.sqrt lam) := by
  intro P τ
  let M : ℝ :=
    (Real.sqrt (W x) - 1 + Real.sqrt K * ((k - 1 : ℝ) + F.indicator 1 x)) / (1 - Real.sqrt lam)
  have hM_nn : 0 ≤ M := by
    have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hk)
    have h1 := hd.one_le_sqrt_W x; have hK := Real.sqrt_nonneg K
    have hF : (0 : ℝ) ≤ F.indicator (1 : X → ℝ) x :=
      Set.indicator_nonneg (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) x
    exact div_nonneg (by nlinarith) hd.one_sub_sqrt_lam_pos.le
  have hτ_stop := isStoppingTime_succSetReturnTime F k
  have hτ_ge := one_le_succSetReturnTime F hk
  have hres := lintegral_toENNReal_le_of_trunc_bound hτ_stop hM_nn
    (fun N hN ↦ (hd.integral_stopped_sqrt_W_le hτ_stop hτ_ge hN x).1) fun N hN ↦ by
      have hL62 := hd.integral_stopped_sqrt_W_le hτ_stop hτ_ge hN x
      have hF_bd : ∫ ω, ∑ t ∈ Finset.range ((min (N : WithTop ℕ) (τ ω)).untopD 0),
          F.indicator (1 : X → ℝ) (ω t) ∂P ≤ (k - 1 : ℝ) + F.indicator 1 x := by
        have hae : ∀ᵐ ω ∂P, ∑ t ∈ Finset.range ((min (N : WithTop ℕ) (τ ω)).untopD 0),
            F.indicator (1 : X → ℝ) (ω t) ≤ (k - 1 : ℝ) + F.indicator 1 x := by
          filter_upwards [markovChainLaw_dirac_ae_apply_zero κ x] with ω hω0
          simpa only [hω0] using sum_indicator_F_le_of_lt_succSetReturnTime hk hN ω
        simpa [integral_const, smul_eq_mul, Measure.real_def] using
          integral_mono_ae hL62.2.2.1 (integrable_const _) hae
      exact hL62.2.2.2.1.trans (hL62.2.2.2.2.trans (div_le_div_of_nonneg_right
        (add_le_add_right (mul_le_mul_of_nonneg_left hF_bd (Real.sqrt_nonneg K)) _)
        hd.one_sub_sqrt_lam_pos.le))
  exact ⟨hres.2.1, hres.2.2.1, hres.2.2.2.2⟩

end Lemma6_2_Corollary6_3

/-! ### Section 6.3 & Appendix C: Lemma 6.4 and Theorem 6.5 -/

section Lemma6_4_Theorem6_5

variable {X : Type*} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
  {κ : Kernel X X} [IsMarkovKernel κ] {F : Set X} {W : X → ℝ} {lam K : ℝ}

omit [Countable X] [MeasurableSingletonClass X] in
private lemma measurable_stopped_sum {f : X → ℝ} (hf : Measurable f)
    {τ : (ℕ → X) → WithTop ℕ} (hτ : Measurable τ) :
    Measurable fun ω : ℕ → X ↦ ∑ t ∈ Finset.range ((τ ω).untopD 0), f (ω t) := by
  intro s hs
  have heq : (fun ω : ℕ → X ↦ ∑ t ∈ Finset.range ((τ ω).untopD 0), f (ω t)) ⁻¹' s =
      ⋃ m : ℕ, ({ω | (τ ω).untopD 0 = m} ∩
        (fun ω ↦ ∑ t ∈ Finset.range m, f (ω t)) ⁻¹' s) := by ext ω; simp
  rw [heq]
  exact MeasurableSet.iUnion fun m ↦
    ((measurableSet_singleton m).preimage
      ((measurable_of_countable (fun a : WithTop ℕ ↦ a.untopD 0)).comp hτ)).inter
      ((Finset.measurable_sum _ fun t _ ↦ hf.comp (measurable_pi_apply t)) hs)

omit [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X] in
private lemma tsum_lt_hitting_indicator_ofReal {τ : (ℕ → X) → WithTop ℕ} {ω : ℕ → X}
    (hfin : τ ω ≠ ⊤) {g : X → ℝ} (hg_nn : ∀ y, 0 ≤ g y) :
    ENNReal.ofReal (∑ t ∈ Finset.range ((τ ω).untopD 0), g (ω t)) =
      ∑' t : ℕ, {w | (t : WithTop ℕ) < τ w}.indicator (fun w ↦ ENNReal.ofReal (g (w t))) ω := by
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hum : (τ ω).untopD 0 = m := by rw [← hm]; rfl
  rw [hum, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ hg_nn _)]
  have hts (t : ℕ) : {w | (t : WithTop ℕ) < τ w}.indicator
      (fun w ↦ ENNReal.ofReal (g (w t))) ω =
      if t < m then ENNReal.ofReal (g (ω t)) else 0 := by
    by_cases ht : t < m
    · have hlt : (t : WithTop ℕ) < τ ω := by rw [← hm]; simpa [WithTop.some_eq_coe] using ht
      rw [Set.indicator_of_mem hlt, ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    · have hnot : ¬ (t : WithTop ℕ) < τ ω := by rw [← hm]; simpa [WithTop.some_eq_coe] using ht
      rw [Set.indicator_of_notMem hnot, ite_eq_right_iff.mpr fun h ↦ absurd h ht]
  simp_rw [hts]
  rw [tsum_eq_sum (s := Finset.range m) fun t ht ↦
    ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr h) ht]
  exact Finset.sum_congr rfl fun t ht ↦
    (ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp ht) h).symm

private lemma meanSetReturnTime_lt_top_of_drift
    (hd : IsFosterLyapunovDrift κ F W lam K) (z y : X) :
    κ.meanSetReturnTime {z} y < ∞ := by
  obtain ⟨π, ⟨hπ_prob, hπ_inv⟩, _⟩ := hd.existsUnique_invariant_probabilityMeasure
  have hz_pos : κ.IsPositiveRecurrent z :=
    have := hπ_prob; have := hd.irreducible; hπ_inv.isPositiveRecurrent_of_isIrreducible z
  rcases eq_or_ne y z with rfl | hyz
  · simpa only [Kernel.meanSetReturnTime_singleton] using hz_pos.meanReturnTime_lt_top
  · let Pz := markovChainLaw (Measure.dirac z) κ
    let τz := hittingAfter (fun k (ω : ℕ → X) ↦ ω k) {z} 1
    have hτz_stop : IsStoppingTime Filtration.piLE τz :=
      Filtration.adapted_piLE.isStoppingTime_hittingAfter (measurableSet_singleton z)
    have hpos_exc : 0 < κ.excursionMeasure z {y} :=
      (Kernel.excursionMeasure_singleton_pos_iff_reaches z y).mpr
        ((Kernel.isIrreducible_count_iff_forall_reaches.mp hd.irreducible) z y)
    rw [Kernel.excursionMeasure_apply κ z (measurableSet_singleton y)] at hpos_exc
    obtain ⟨m, hm⟩ : ∃ m : ℕ, 0 < Pz {ω | (m : WithTop ℕ) < τz ω ∧ ω m ∈ ({y} : Set X)} := by
      by_contra h0; push Not at h0
      exact (tsum_eq_zero_iff.mpr fun n ↦ nonpos_iff_eq_zero.mp (h0 n)).not_gt hpos_exc
    let E : Set (ℕ → X) := {ω | (m : WithTop ℕ) < τz ω ∧ ω m = y}
    have hmE : Pz E ≠ 0 := by simpa only [E, Set.mem_singleton_iff] using hm.ne'
    have hE_pi : MeasurableSet[Filtration.piLE m] E :=
      (hτz_stop.measurableSet_gt m).inter
        ((Filtration.adapted_piLE m) (measurableSet_singleton y))
    let τ₀ : (ℕ → X) → WithTop ℕ := fun _ ↦ (m : WithTop ℕ)
    have hτ₀ : IsStoppingTime Filtration.piLE τ₀ := isStoppingTime_const Filtration.piLE m
    have hτ₀_eq : hτ₀.measurableSpace = Filtration.piLE m :=
      IsStoppingTime.measurableSpace_const Filtration.piLE m
    have hE_tau : MeasurableSet[hτ₀.measurableSpace] E := hτ₀_eq.symm ▸ hE_pi
    have hsm := Measure.markovChainLaw_restrict_map_stoppedValue_shift_iterate_eq_smul
      (Measure.dirac z) κ hτ₀ hE_tau (y := y) fun _ hω ↦ hω.1.2
    have hτ_le : ∀ ω ∈ E, τz ((shift X)^[m] ω) ≤ τz ω := fun ω hω ↦ by
      by_cases hfin : τz ω = ⊤
      · simp [hfin]
      · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hfin
        have hmr : m < r := WithTop.coe_lt_coe.mp (hr ▸ hω.1)
        have hmem := hittingAfter_mem_set_of_ne_top hfin
        rw [show (τz ω).untopA = r from by rw [← hr]; rfl] at hmem
        have hmem_s : ((shift X)^[m] ω) (r - m) ∈ ({z} : Set X) := by
          rw [shift_iterate_apply, Nat.sub_add_cancel hmr.le]; exact hmem
        have hle_s : τz ((shift X)^[m] ω) ≤ ((r - m : ℕ) : WithTop ℕ) :=
          hittingAfter_le_of_mem (Nat.sub_pos_of_lt hmr) hmem_s
        exact hle_s.trans
          ((by exact_mod_cast Nat.sub_le r m : ((r - m : ℕ) : WithTop ℕ) ≤ r).trans_eq hr)
    have hmeas_to : Measurable fun ω : ℕ → X ↦ ENat.toENNReal (τz ω) :=
      (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp hτz_stop.measurable'
    have hE_eq : E ∩ {ω | τ₀ ω ≠ ⊤} = E := Set.inter_eq_left.mpr fun _ _ ↦ WithTop.coe_ne_top
    have hmul_le : Pz E * κ.meanSetReturnTime {z} y ≤ κ.meanReturnTime z := by
      calc Pz E * κ.meanSetReturnTime {z} y
          = ∫⁻ η, ENat.toENNReal (τz η) ∂(Pz E • markovChainLaw (Measure.dirac y) κ) := by
              rw [lintegral_smul_measure, smul_eq_mul, Kernel.meanSetReturnTime_def]
        _ = ∫⁻ ω in E, ENat.toENNReal (τz ((shift X)^[m] ω)) ∂Pz := by
              rw [← hE_eq, ← hsm, show stoppedValue (fun k ↦ (shift X)^[k]) τ₀ = (shift X)^[m] from
                rfl, MeasureTheory.lintegral_map hmeas_to (measurable_shift_iterate m), hE_eq]
        _ ≤ ∫⁻ ω in E, ENat.toENNReal (τz ω) ∂Pz :=
              setLIntegral_mono' (Filtration.le _ m _ hE_pi) fun ω hω ↦
                ENat.toENNReal_mono (hτ_le ω hω)
        _ ≤ κ.meanReturnTime z := (setLIntegral_le_lintegral _ _).trans_eq (by
              rw [← Kernel.meanSetReturnTime_singleton, Kernel.meanSetReturnTime_def])
    by_contra htop
    rw [top_unique (not_lt.mp htop), ENNReal.mul_top hmE] at hmul_le
    exact not_lt.mpr hmul_le hz_pos.meanReturnTime_lt_top

private lemma truncated_bound_of_mem_drift
    (hd : IsFosterLyapunovDrift κ F W lam K) (z : X) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ x : X, ∀ N : ℕ, 1 ≤ N →
      ∫ ω, ∑ t ∈ Finset.range ((min (N : WithTop ℕ)
        (hittingAfter (fun k ω ↦ ω k) {z} 1 ω)).untopD (0 : ℕ)),
        F.indicator (1 : X → ℝ) (ω t) ∂markovChainLaw (Measure.dirac x) κ ≤ L := by
  classical
  have hF_meas : MeasurableSet F := hd.finite_F.countable.measurableSet
  let S_sum : ℝ≥0∞ := ∑ y ∈ hd.finite_F.toFinset, κ.meanSetReturnTime {z} y
  have hS_lt : S_sum < ∞ :=
    ENNReal.sum_lt_top.mpr fun y _ ↦ meanSetReturnTime_lt_top_of_drift hd z y
  let T₁ := hittingAfter (fun k (ω : ℕ → X) ↦ ω k) F 1
  let Tz := hittingAfter (fun k (ω : ℕ → X) ↦ ω k) {z} 1
  have hT₁_stop : IsStoppingTime Filtration.piLE T₁ :=
    Filtration.adapted_piLE.isStoppingTime_hittingAfter hF_meas
  have hTz_stop : IsStoppingTime Filtration.piLE Tz :=
    Filtration.adapted_piLE.isStoppingTime_hittingAfter (measurableSet_singleton z)
  have hmeas_to : Measurable fun ω : ℕ → X ↦ ENat.toENNReal (Tz ω) :=
    (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp hTz_stop.measurable'
  refine ⟨1 + S_sum.toReal, le_add_of_nonneg_right ENNReal.toReal_nonneg, fun x N hN ↦ ?_⟩
  let P := markovChainLaw (Measure.dirac x) κ
  have hF_int := (hd.integral_stopped_sqrt_W_le hTz_stop (fun ω ↦ le_hittingAfter ω) hN x).2.2.1
  have hle1 (y : X) : F.indicator (1 : X → ℝ) y ≤ 1 := by by_cases hy : y ∈ F <;> simp [hy]
  have hpt (ω : ℕ → X) : ENNReal.ofReal (∑ t ∈ Finset.range ((min (N : WithTop ℕ)
      (Tz ω)).untopD 0), F.indicator (1 : X → ℝ) (ω t)) ≤
      1 + {w : ℕ → X | T₁ w ≠ ⊤}.indicator (fun w ↦
        ENat.toENNReal (Tz (stoppedValue (fun n ↦ (shift X)^[n]) T₁ w))) ω := by
    let m := (min (N : WithTop ℕ) (Tz ω)).untopD 0
    have hm1 : 1 ≤ m := WithTop.coe_le_coe.mp (by
      dsimp only [m]; rw [coe_untopD_min_eq]
      exact le_min (WithTop.coe_le_coe.mpr hN) (le_hittingAfter ω))
    have hm_le : (m : WithTop ℕ) ≤ Tz ω :=
      (coe_untopD_min_eq (Tz ω)).trans_le (min_le_right _ _)
    have hsplit : Finset.range m = insert 0 (Finset.Ico 1 m) := by
      ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    by_cases hex : ∃ t ∈ Finset.Ico 1 m, ω t ∈ F
    · obtain ⟨t, ht_ico, htF⟩ := hex
      obtain ⟨ht1, htm⟩ := Finset.mem_Ico.mp ht_ico
      have hT₁_le : T₁ ω ≤ (t : WithTop ℕ) := hittingAfter_le_of_mem ht1 htF
      have hfin : T₁ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hT₁_le
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hfin
      have hk' : (k : WithTop ℕ) = hittingAfter (fun k ω ↦ ω k) F 1 ω := hk
      have hk1 : 1 ≤ k := WithTop.coe_le_coe.mp (hk ▸ le_hittingAfter ω)
      have hkm : k < m := WithTop.coe_lt_coe.mp
        (hk ▸ hT₁_le.trans_lt (WithTop.coe_lt_coe.mpr htm))
      have huk : (T₁ ω).untopA = k := by rw [← hk]; rfl
      have hsum_le :
          ∑ s ∈ Finset.range m, F.indicator (1 : X → ℝ) (ω s) ≤ 1 + ((m - k : ℕ) : ℝ) := by
        rw [hsplit, Finset.sum_insert (by simp)]
        have hIco_eq : Finset.Ico 1 m = Finset.Ico 1 k ∪ Finset.Ico k m := by
          ext s; simp only [Finset.mem_Ico, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Ico 1 k) (Finset.Ico k m) :=
          Finset.disjoint_left.mpr fun s h1 h2 ↦ by simp only [Finset.mem_Ico] at h1 h2; omega
        have hzero : ∑ s ∈ Finset.Ico 1 k, F.indicator (1 : X → ℝ) (ω s) = 0 :=
          Finset.sum_eq_zero fun s hs ↦ Set.indicator_of_notMem (by
            simp only [Finset.mem_Ico] at hs
            have hs_lt : (s : WithTop ℕ) < T₁ ω := by
              dsimp only [T₁]; rw [← hk']; simpa [WithTop.some_eq_coe] using hs.2
            exact notMem_of_lt_hittingAfter hs_lt hs.1) _
        have hle_c : ∑ s ∈ Finset.Ico k m, F.indicator (1 : X → ℝ) (ω s) ≤ ((m - k : ℕ) : ℝ) :=
          (Finset.sum_le_sum fun s _ ↦ hle1 (ω s)).trans_eq (by simp [Nat.card_Ico])
        rw [hIco_eq, Finset.sum_union hdisj, hzero, zero_add]
        linarith [hle1 (ω 0)]
      have hmk_le : ((m - k : ℕ) : WithTop ℕ) ≤ Tz ((shift X)^[k] ω) := by
        by_contra hlt
        have hlt' := not_le.mp hlt
        have hfin' : Tz ((shift X)^[k] ω) ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hlt'.le
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hfin'
        have hrm : r < m - k := WithTop.coe_lt_coe.mp (hr ▸ hlt')
        have hmem' := hittingAfter_mem_set_of_ne_top hfin'
        have hur : (Tz ((shift X)^[k] ω)).untopA = r := by rw [← hr]; rfl
        rw [hur, shift_iterate_apply] at hmem'
        have hrk_lt : ((r + k : ℕ) : WithTop ℕ) < (m : WithTop ℕ) := by
          exact_mod_cast (by omega : r + k < m)
        exact not_lt.mpr hm_le
          ((hittingAfter_le_of_mem (le_trans hk1 (Nat.le_add_left k r)) hmem').trans_lt hrk_lt)
      calc ENNReal.ofReal (∑ s ∈ Finset.range m, F.indicator (1 : X → ℝ) (ω s))
          ≤ ENNReal.ofReal (1 + ((m - k : ℕ) : ℝ)) := ENNReal.ofReal_le_ofReal hsum_le
        _ = 1 + ((m - k : ℕ) : ℝ≥0∞) := by
            rw [ENNReal.ofReal_add zero_le_one (Nat.cast_nonneg _), ENNReal.ofReal_one,
              ENNReal.ofReal_natCast]
        _ ≤ 1 + {w : ℕ → X | T₁ w ≠ ⊤}.indicator (fun w ↦
              ENat.toENNReal (Tz (stoppedValue (fun n ↦ (shift X)^[n]) T₁ w))) ω := by
            refine add_le_add le_rfl ?_
            rw [Set.indicator_of_mem hfin, show stoppedValue (fun n ↦ (shift X)^[n]) T₁ ω =
              (shift X)^[k] ω from by simp [stoppedValue, huk]]
            exact (ENat.toENNReal_coe (m - k)).symm.trans_le (ENat.toENNReal_mono hmk_le)
    · push Not at hex
      have hsum_le : ∑ s ∈ Finset.range m, F.indicator (1 : X → ℝ) (ω s) ≤ 1 := by
        rw [hsplit, Finset.sum_insert (by simp),
          Finset.sum_eq_zero fun s hs ↦ Set.indicator_of_notMem (hex s hs) _, add_zero]
        exact hle1 (ω 0)
      exact (ENNReal.ofReal_le_ofReal hsum_le).trans
        (by rw [ENNReal.ofReal_one]; exact le_self_add)
  have hT₁_ne : MeasurableSet {w : ℕ → X | T₁ w ≠ ⊤} :=
    ((measurableSet_singleton (⊤ : WithTop ℕ)).preimage hT₁_stop.measurable').compl
  have hθ_meas : Measurable (stoppedValue (fun n ↦ (shift X)^[n]) T₁) :=
    measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n) hT₁_stop.measurable'
  have hY_meas : Measurable (stoppedValue (fun n (w : ℕ → X) ↦ w n) T₁) :=
    (Filtration.adapted_piLE.measurable_stoppedValue hT₁_stop).mono hT₁_stop.measurableSpace_le
      le_rfl
  let μF : Measure X := (P.restrict {w | T₁ w ≠ ⊤}).map (stoppedValue (fun n w ↦ w n) T₁)
  have hμF_supp : ∀ᵐ y ∂μF, y ∈ F := (ae_map_iff hY_meas.aemeasurable hF_meas).mpr
    (ae_restrict_of_forall_mem hT₁_ne fun _ hw ↦ hittingAfter_mem_set_of_ne_top hw)
  have hμF_univ : μF Set.univ ≤ 1 := by
    rw [Measure.map_apply hY_meas MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ]; exact prob_le_one
  have hsm_int : ∫⁻ ω, {w | T₁ w ≠ ⊤}.indicator (fun w ↦
      ENat.toENNReal (Tz (stoppedValue (fun n ↦ (shift X)^[n]) T₁ w))) ω ∂P ≤ S_sum := by
    rw [lintegral_indicator hT₁_ne, ← MeasureTheory.lintegral_map hmeas_to hθ_meas]
    have hsm := Measure.markovChainLaw_restrict_map_stoppedValue_shift_iterate
      (Measure.dirac x) κ hT₁_stop
      (MeasurableSet.univ : MeasurableSet[hT₁_stop.measurableSpace] _)
    rw [Set.univ_inter] at hsm
    rw [hsm, Measure.markovChainLaw_eq_comp, Measure.lintegral_bind
      (Kernel.aemeasurable _) hmeas_to.aemeasurable]
    calc ∫⁻ y, ∫⁻ η, ENat.toENNReal (Tz η) ∂κ.markovChainKernel y ∂μF
        = ∫⁻ y, κ.meanSetReturnTime {z} y ∂μF := lintegral_congr fun y ↦ by
          rw [Kernel.markovChainKernel_apply, Kernel.meanSetReturnTime_def]
      _ ≤ ∫⁻ _y, S_sum ∂μF := lintegral_mono_ae (hμF_supp.mono fun y hy ↦
          Finset.single_le_sum (f := fun b ↦ κ.meanSetReturnTime {z} b) (fun _ _ ↦ zero_le)
            (hd.finite_F.mem_toFinset.mpr hy))
      _ = S_sum * μF Set.univ := by rw [lintegral_const]
      _ ≤ S_sum * 1 := mul_le_mul_right hμF_univ S_sum
      _ = S_sum := mul_one _
  have hlin : ∫⁻ ω, ENNReal.ofReal (∑ t ∈ Finset.range ((min (N : WithTop ℕ) (Tz ω)).untopD 0),
      F.indicator (1 : X → ℝ) (ω t)) ∂P ≤ ENNReal.ofReal (1 + S_sum.toReal) := by
    rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
      ENNReal.ofReal_toReal hS_lt.ne]
    calc ∫⁻ ω, ENNReal.ofReal (∑ t ∈ Finset.range ((min (N : WithTop ℕ) (Tz ω)).untopD 0),
            F.indicator (1 : X → ℝ) (ω t)) ∂P
        ≤ ∫⁻ ω, (1 + {w | T₁ w ≠ ⊤}.indicator (fun w ↦
            ENat.toENNReal (Tz (stoppedValue (fun n ↦ (shift X)^[n]) T₁ w))) ω) ∂P :=
          lintegral_mono hpt
      _ = 1 + ∫⁻ ω, {w | T₁ w ≠ ⊤}.indicator (fun w ↦
            ENat.toENNReal (Tz (stoppedValue (fun n ↦ (shift X)^[n]) T₁ w))) ω ∂P := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ 1 + S_sum := add_le_add le_rfl hsm_int
  have hF_nn : ∀ᵐ ω ∂P, 0 ≤ ∑ t ∈ Finset.range ((min (N : WithTop ℕ) (Tz ω)).untopD 0),
      F.indicator (1 : X → ℝ) (ω t) := Filter.Eventually.of_forall fun ω ↦
    Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  rw [integral_eq_lintegral_of_nonneg_ae hF_nn hF_int.1]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin).trans_eq
    (ENNReal.toReal_ofReal (add_nonneg zero_le_one ENNReal.toReal_nonneg))

omit [Countable X] [MeasurableSingletonClass X] in
private lemma untopD_min_le_untopD {N : ℕ} {t : WithTop ℕ} (ht : t ≠ ⊤) :
    (min (N : WithTop ℕ) t).untopD 0 ≤ t.untopD 0 := by
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp ht
  have hum : t.untopD 0 = m := by rw [← hm]; rfl
  rw [hum]
  exact WithTop.coe_le_coe.mp
    ((coe_untopD_min_eq t).trans_le (by rw [← hm]; exact min_le_right _ _))

private lemma integral_excursionSetMeasure_sqrt_W_le
    (hd : IsFosterLyapunovDrift κ F W lam K) {z x : X} {M : ℝ} (hM : 0 ≤ M)
    (hW : ∀ N : ℕ, 1 ≤ N →
      ∫ ω, ∑ t ∈ Finset.range ((min (N : WithTop ℕ)
        (hittingAfter (fun k ω ↦ ω k) {z} 1 ω)).untopD 0),
        Real.sqrt (W (ω t)) ∂markovChainLaw (Measure.dirac x) κ ≤ M) :
    ∫⁻ y, ENNReal.ofReal (Real.sqrt (W y)) ∂(κ.excursionSetMeasure {z} x) ≤ ENNReal.ofReal M ∧
      Integrable (fun y ↦ Real.sqrt (W y)) (κ.excursionSetMeasure {z} x) ∧
      ∫ y, Real.sqrt (W y) ∂(κ.excursionSetMeasure {z} x) ≤ M := by
  let τ := hittingAfter (fun k (ω : ℕ → X) ↦ ω k) {z} 1
  have hτ_stop : IsStoppingTime Filtration.piLE τ :=
    Filtration.adapted_piLE.isStoppingTime_hittingAfter (measurableSet_singleton z)
  have hmeas_ofR : Measurable fun y ↦ ENNReal.ofReal (Real.sqrt (W y)) :=
    ENNReal.measurable_ofReal.comp (measurable_of_countable fun y ↦ Real.sqrt (W y))
  have hlin : ∫⁻ y, ENNReal.ofReal (Real.sqrt (W y)) ∂(κ.excursionSetMeasure {z} x) ≤
      ENNReal.ofReal M := by
    rw [Kernel.lintegral_excursionSetMeasure κ (measurableSet_singleton z) x hmeas_ofR]
    exact lintegral_stopped_sum_of_monotone_bound hτ_stop.measurable'
      (fun t ↦ (measurable_of_countable (fun y ↦ Real.sqrt (W y))).comp (measurable_pi_apply t))
      (fun _ _ ↦ Real.sqrt_nonneg _)
      (fun N ↦ (hd.integral_stopped_sqrt_W_le hτ_stop (fun ω ↦ le_hittingAfter ω)
        (Nat.succ_pos N) x).2.1)
      hW
  have hint : Integrable (fun y ↦ Real.sqrt (W y)) (κ.excursionSetMeasure {z} x) := by
    refine ⟨(measurable_of_countable (fun y ↦ Real.sqrt (W y))).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hn : (fun y ↦ ‖Real.sqrt (W y)‖ₑ) = fun y ↦ ENNReal.ofReal (Real.sqrt (W y)) :=
      funext fun y ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [hn]; exact lt_of_le_of_lt hlin ENNReal.ofReal_lt_top
  refine ⟨hlin, hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
    hint.1]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin).trans_eq (ENNReal.toReal_ofReal hM)

/-- **Theorem 6.5 (from any truncated visit bound)**: hitting-time and excursion-sum bounds for
`√W` on `τ_z` and `excursionSetMeasure {z} x`. -/
theorem IsFosterLyapunovDrift.hitting_sqrt_W_bounds
    (hd : IsFosterLyapunovDrift κ F W lam K) {z : X} {L : ℝ}
    (hL_bd : ∀ x : X, ∀ N : ℕ, 1 ≤ N →
      ∫ ω, ∑ t ∈ Finset.range ((min (N : WithTop ℕ)
        (hittingAfter (fun k ω ↦ ω k) {z} 1 ω)).untopD (0 : ℕ)),
        F.indicator (1 : X → ℝ) (ω t) ∂markovChainLaw (Measure.dirac x) κ ≤ L)
    (x : X) :
    let P := markovChainLaw (Measure.dirac x) κ
    let τ := hittingAfter (fun k ω ↦ ω k) {z} 1
    (∀ᵐ ω ∂P, τ ω ≠ ⊤) ∧
      κ.meanSetReturnTime {z} x ≠ ∞ ∧
      1 ≤ (κ.meanSetReturnTime {z} x).toReal ∧
      ∫ ω, (((τ ω).untopD (0 : ℕ) : ℕ) : ℝ) ∂P = (κ.meanSetReturnTime {z} x).toReal ∧
      Integrable (fun y ↦ Real.sqrt (W y)) (κ.excursionSetMeasure {z} x) ∧
      Integrable (fun ω ↦ ∑ t ∈ Finset.range ((τ ω).untopD (0 : ℕ)), Real.sqrt (W (ω t))) P ∧
      ∫ ω, ∑ t ∈ Finset.range ((τ ω).untopD (0 : ℕ)), Real.sqrt (W (ω t)) ∂P =
        ∫ y, Real.sqrt (W y) ∂(κ.excursionSetMeasure {z} x) ∧
      (κ.meanSetReturnTime {z} x).toReal ≤
        ∫ y, Real.sqrt (W y) ∂(κ.excursionSetMeasure {z} x) ∧
      ∫ y, Real.sqrt (W y) ∂(κ.excursionSetMeasure {z} x) ≤
        (Real.sqrt (W x) + Real.sqrt K * L - 1) / (1 - Real.sqrt lam) ∧
      (∫ y, Real.sqrt (W y) ∂(κ.excursionSetMeasure {z} x)) / (κ.meanSetReturnTime {z} x).toReal ≤
        (Real.sqrt (W x) + Real.sqrt K - 1) / (1 - Real.sqrt lam) := by
  intro P τ
  have hτ_stop : IsStoppingTime Filtration.piLE τ :=
    Filtration.adapted_piLE.isStoppingTime_hittingAfter (measurableSet_singleton z)
  have hτ_ge : ∀ ω, 1 ≤ τ ω := fun ω ↦ le_hittingAfter ω
  let B₁ : ℝ := (Real.sqrt (W x) + Real.sqrt K * L - 1) / (1 - Real.sqrt lam)
  have hL0 : 0 ≤ L := (integral_nonneg fun ω ↦ Finset.sum_nonneg fun _ _ ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _).trans (hL_bd x 1 le_rfl)
  have hB₁_nn : 0 ≤ B₁ := by
    have h1 := hd.one_le_sqrt_W x; have hK := Real.sqrt_nonneg K
    exact div_nonneg (by nlinarith) hd.one_sub_sqrt_lam_pos.le
  have hW_trunc_bd (N : ℕ) (hN : 1 ≤ N) :
      ∫ ω, ∑ t ∈ Finset.range ((min (N : WithTop ℕ) (τ ω)).untopD 0),
        Real.sqrt (W (ω t)) ∂P ≤ B₁ := by
    have hL62 := hd.integral_stopped_sqrt_W_le hτ_stop hτ_ge hN x
    have hK_le := mul_le_mul_of_nonneg_left (hL_bd x N hN) (Real.sqrt_nonneg K)
    exact hL62.2.2.2.2.trans (div_le_div_of_nonneg_right (by linarith) hd.one_sub_sqrt_lam_pos.le)
  have hres := lintegral_toENNReal_le_of_trunc_bound hτ_stop hB₁_nn
    (fun N hN ↦ (hd.integral_stopped_sqrt_W_le hτ_stop hτ_ge hN x).1)
    fun N hN ↦ (hd.integral_stopped_sqrt_W_le hτ_stop hτ_ge hN x).2.2.2.1.trans (hW_trunc_bd N hN)
  have hret_ne : κ.meanSetReturnTime {z} x ≠ ∞ := by
    rw [Kernel.meanSetReturnTime_def]; exact (lt_of_le_of_lt hres.1 ENNReal.ofReal_lt_top).ne
  have hae := hres.2.1
  have hint_τ := hres.2.2.1
  have heq_τ : ∫ ω, (((τ ω).untopD 0 : ℕ) : ℝ) ∂P = (κ.meanSetReturnTime {z} x).toReal := by
    rw [hres.2.2.2.1, Kernel.meanSetReturnTime_def]
  have h1_ret : 1 ≤ (κ.meanSetReturnTime {z} x).toReal := by
    simpa using ENNReal.toReal_mono hret_ne (κ.one_le_meanSetReturnTime {z} x)
  obtain ⟨hexc_lin, hexc_int, hexc_le1⟩ :=
    integral_excursionSetMeasure_sqrt_W_le hd hB₁_nn hW_trunc_bd
  have hmeas_ofR : Measurable fun y ↦ ENNReal.ofReal (Real.sqrt (W y)) :=
    ENNReal.measurable_ofReal.comp (measurable_of_countable fun y ↦ Real.sqrt (W y))
  have hsum_τ_lin : ∫⁻ ω, ENNReal.ofReal (∑ t ∈ Finset.range ((τ ω).untopD 0),
      Real.sqrt (W (ω t))) ∂P =
      ∫⁻ y, ENNReal.ofReal (Real.sqrt (W y)) ∂(κ.excursionSetMeasure {z} x) := by
    rw [Kernel.lintegral_excursionSetMeasure κ (measurableSet_singleton z) x hmeas_ofR]
    exact lintegral_congr_ae (hae.mono fun ω hfin ↦
      tsum_lt_hitting_indicator_ofReal hfin fun _ ↦ Real.sqrt_nonneg _)
  have hsum_τ_meas := measurable_stopped_sum
    (measurable_of_countable (fun y ↦ Real.sqrt (W y))) hτ_stop.measurable'
  have hsum_τ_int : Integrable (fun ω ↦ ∑ t ∈ Finset.range ((τ ω).untopD 0),
      Real.sqrt (W (ω t))) P := by
    refine ⟨hsum_τ_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm_eq : (fun ω ↦ ‖∑ t ∈ Finset.range ((τ ω).untopD 0), Real.sqrt (W (ω t))‖ₑ) =
        fun ω ↦ ENNReal.ofReal (∑ t ∈ Finset.range ((τ ω).untopD 0), Real.sqrt (W (ω t))) :=
      funext fun ω ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Finset.sum_nonneg
        fun _ _ ↦ Real.sqrt_nonneg _)]
    rw [hnorm_eq, hsum_τ_lin]; exact lt_of_le_of_lt hexc_lin ENNReal.ofReal_lt_top
  have hsum_τ_eq : ∫ ω, ∑ t ∈ Finset.range ((τ ω).untopD 0), Real.sqrt (W (ω t)) ∂P =
      ∫ y, Real.sqrt (W y) ∂(κ.excursionSetMeasure {z} x) := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω ↦
        Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) hsum_τ_meas.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
        hexc_int.1, hsum_τ_lin]
  have hexc_ge : (κ.meanSetReturnTime {z} x).toReal ≤
      ∫ y, Real.sqrt (W y) ∂(κ.excursionSetMeasure {z} x) := by
    have := Kernel.isFiniteMeasure_excursionSetMeasure_of_meanSetReturnTime_ne_top κ hret_ne
    rw [show (κ.meanSetReturnTime {z} x).toReal = ∫ _y, (1 : ℝ) ∂(κ.excursionSetMeasure {z} x) by
      rw [integral_const, smul_eq_mul, mul_one, Measure.real_def,
        Kernel.excursionSetMeasure_univ κ (measurableSet_singleton z) x]]
    exact integral_mono (integrable_const _) hexc_int hd.one_le_sqrt_W
  have hexc_le2 : (∫ y, Real.sqrt (W y) ∂(κ.excursionSetMeasure {z} x)) /
      (κ.meanSetReturnTime {z} x).toReal ≤ (Real.sqrt (W x) + Real.sqrt K - 1) /
        (1 - Real.sqrt lam) := by
    have hW_trunc_ret (N : ℕ) (hN : 1 ≤ N) :
        ∫ ω, ∑ t ∈ Finset.range ((min (N : WithTop ℕ) (τ ω)).untopD 0),
          Real.sqrt (W (ω t)) ∂P ≤
          (Real.sqrt (W x) - 1 + Real.sqrt K * (κ.meanSetReturnTime {z} x).toReal) /
            (1 - Real.sqrt lam) := by
      have hL62 := hd.integral_stopped_sqrt_W_le hτ_stop hτ_ge hN x
      have hle1 (y : X) : F.indicator (1 : X → ℝ) y ≤ 1 := by
        classical by_cases hy : y ∈ F <;> simp [hy]
      have hF_le_τ : ∫ ω, ∑ t ∈ Finset.range ((min (N : WithTop ℕ) (τ ω)).untopD 0),
          F.indicator (1 : X → ℝ) (ω t) ∂P ≤ (κ.meanSetReturnTime {z} x).toReal :=
        (integral_mono hL62.2.2.1 hL62.1 fun ω ↦
          (Finset.sum_le_sum fun t _ ↦ hle1 (ω t)).trans_eq (by simp)).trans
          (by rw [← heq_τ]; exact integral_mono_ae hL62.1 hint_τ (hae.mono fun ω hfin ↦
            Nat.cast_le.mpr (untopD_min_le_untopD hfin)))
      exact hL62.2.2.2.2.trans (div_le_div_of_nonneg_right (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hF_le_τ (Real.sqrt_nonneg K))) hd.one_sub_sqrt_lam_pos.le)
    have hrhs_nn : 0 ≤ (Real.sqrt (W x) - 1 + Real.sqrt K * (κ.meanSetReturnTime {z} x).toReal) /
        (1 - Real.sqrt lam) :=
      div_nonneg (by nlinarith [hd.one_le_sqrt_W x, Real.sqrt_nonneg K]) hd.one_sub_sqrt_lam_pos.le
    have hexc_le_ret := (integral_excursionSetMeasure_sqrt_W_le hd hrhs_nn hW_trunc_ret).2.2
    have hret_pos : 0 < (κ.meanSetReturnTime {z} x).toReal := by linarith
    have hdiv_le : (∫ y, Real.sqrt (W y) ∂(κ.excursionSetMeasure {z} x)) /
        (κ.meanSetReturnTime {z} x).toReal ≤
        ((Real.sqrt (W x) - 1) / (κ.meanSetReturnTime {z} x).toReal + Real.sqrt K) /
          (1 - Real.sqrt lam) :=
      (div_le_div_of_nonneg_right hexc_le_ret hret_pos.le).trans_eq
        (by field_simp [hret_pos.ne', hd.one_sub_sqrt_lam_pos.ne'])
    have hfr := div_le_self (sub_nonneg.mpr (hd.one_le_sqrt_W x)) h1_ret
    exact hdiv_le.trans (div_le_div_of_nonneg_right (by linarith) hd.one_sub_sqrt_lam_pos.le)
  exact ⟨hae, hret_ne, h1_ret, heq_τ, hexc_int, hsum_τ_int, hsum_τ_eq,
    hexc_ge, hexc_le1, hexc_le2⟩

/-- **Lemma 6.4 (for any target state `z : X`)**: existence of a uniform visit bound `L ≥ 1` on
`∑_{t < τ_z} 1_F(X_t)` (both truncated and untruncated), together with finite mean return time
`κ.meanSetReturnTime {z} x ≠ ∞`. -/
theorem IsFosterLyapunovDrift.exists_bound_sum_indicator_lt_hittingAfter
    (hd : IsFosterLyapunovDrift κ F W lam K) (z : X) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ x : X,
      let P := markovChainLaw (Measure.dirac x) κ
      let τ := hittingAfter (fun k ω ↦ ω k) {z} 1
      κ.meanSetReturnTime {z} x ≠ ∞ ∧
        (∀ N : ℕ, 1 ≤ N →
          ∫ ω, ∑ t ∈ Finset.range ((min (N : WithTop ℕ) (τ ω)).untopD (0 : ℕ)),
            F.indicator (1 : X → ℝ) (ω t) ∂P ≤ L) ∧
        Integrable (fun ω ↦ ∑ t ∈ Finset.range ((τ ω).untopD (0 : ℕ)),
          F.indicator (1 : X → ℝ) (ω t)) P ∧
        ∫ ω, ∑ t ∈ Finset.range ((τ ω).untopD (0 : ℕ)), F.indicator (1 : X → ℝ) (ω t) ∂P ≤ L := by
  obtain ⟨L, hL, hL_bd⟩ := truncated_bound_of_mem_drift hd z
  refine ⟨L, hL, fun x ↦ ?_⟩
  intro P τ
  have ht65 := hd.hitting_sqrt_W_bounds hL_bd x
  have hτ_stop : IsStoppingTime Filtration.piLE τ :=
    Filtration.adapted_piLE.isStoppingTime_hittingAfter (measurableSet_singleton z)
  have hF_meas := measurable_stopped_sum
    (measurable_of_countable (fun y : X ↦ F.indicator (1 : X → ℝ) y)) hτ_stop.measurable'
  have hF_int : Integrable (fun ω ↦ ∑ t ∈ Finset.range ((τ ω).untopD 0),
      F.indicator (1 : X → ℝ) (ω t)) P :=
    ht65.2.2.2.2.2.1.mono' hF_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
        exact Finset.sum_le_sum fun t _ ↦ (Set.indicator_le_self'
          (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) (ω t)).trans (hd.one_le_sqrt_W (ω t)))
  have hlin : ∫⁻ ω, ENNReal.ofReal (∑ t ∈ Finset.range ((τ ω).untopD 0),
      F.indicator (1 : X → ℝ) (ω t)) ∂P ≤ ENNReal.ofReal L := by
    rw [lintegral_congr_ae (ht65.1.mono fun ω hfin ↦ tsum_lt_hitting_indicator_ofReal
      (g := fun y ↦ F.indicator 1 y) hfin fun y ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)]
    exact lintegral_stopped_sum_of_monotone_bound hτ_stop.measurable'
      (fun t ↦ (measurable_of_countable (fun y : X ↦ F.indicator (1 : X → ℝ) y)).comp
        (measurable_pi_apply t))
      (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      (fun N ↦ (hd.integral_stopped_sqrt_W_le hτ_stop (fun ω ↦ le_hittingAfter ω)
        (Nat.succ_pos N) x).2.2.1)
      (hL_bd x)
  refine ⟨ht65.2.1, hL_bd x, hF_int, ?_⟩
  calc ∫ ω, ∑ t ∈ Finset.range ((τ ω).untopD 0), F.indicator (1 : X → ℝ) (ω t) ∂P
      = (∫⁻ ω, ENNReal.ofReal (∑ t ∈ Finset.range ((τ ω).untopD 0),
          F.indicator (1 : X → ℝ) (ω t)) ∂P).toReal :=
        integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω ↦
          Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
          hF_meas.aestronglyMeasurable
    _ ≤ L := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin).trans_eq
        (ENNReal.toReal_ofReal (zero_le_one.trans hL))

/-- **Lemma 6.4**: There exists `z ∈ F` and a uniform constant `L ∈ [1, ∞)` bounding
`𝔼_x[∑_{t=0}^{τ_z - 1} 1_F(X_t)] ≤ L` for all initial states `x : X`. -/
theorem IsFosterLyapunovDrift.exists_mem_bound_sum_indicator_lt_hittingAfter
    (hd : IsFosterLyapunovDrift κ F W lam K) :
    ∃ z ∈ F, ∃ L : ℝ, 1 ≤ L ∧ ∀ x : X,
      let P := markovChainLaw (Measure.dirac x) κ
      let τ := hittingAfter (fun k ω ↦ ω k) {z} 1
      κ.meanSetReturnTime {z} x ≠ ∞ ∧
        (∀ N : ℕ, 1 ≤ N →
          ∫ ω, ∑ t ∈ Finset.range ((min (N : WithTop ℕ) (τ ω)).untopD (0 : ℕ)),
            F.indicator (1 : X → ℝ) (ω t) ∂P ≤ L) ∧
        Integrable (fun ω ↦ ∑ t ∈ Finset.range ((τ ω).untopD (0 : ℕ)),
          F.indicator (1 : X → ℝ) (ω t)) P ∧
        ∫ ω, ∑ t ∈ Finset.range ((τ ω).untopD (0 : ℕ)), F.indicator (1 : X → ℝ) (ω t) ∂P ≤ L :=
  let ⟨z, hz⟩ := hd.nonempty_F
  ⟨z, hz, hd.exists_bound_sum_indicator_lt_hittingAfter z⟩

/-- **Theorem 6.5**: Under Assumption 6.1, there exist `z ∈ F` and `L ∈ [1, ∞)` such that for
every initial state `x : X`, the hitting time `τ_z` and excursion-sum bounds for `√W` hold. -/
theorem IsFosterLyapunovDrift.exists_hitting_sqrt_W_bounds
    (hd : IsFosterLyapunovDrift κ F W lam K) :
    ∃ z ∈ F, ∃ L : ℝ, 1 ≤ L ∧ ∀ x : X,
      let P := markovChainLaw (Measure.dirac x) κ
      let τ := hittingAfter (fun k ω ↦ ω k) {z} 1
      (∀ᵐ ω ∂P, τ ω ≠ ⊤) ∧
        κ.meanSetReturnTime {z} x ≠ ∞ ∧
        1 ≤ (κ.meanSetReturnTime {z} x).toReal ∧
        ∫ ω, (((τ ω).untopD (0 : ℕ) : ℕ) : ℝ) ∂P = (κ.meanSetReturnTime {z} x).toReal ∧
        Integrable (fun y ↦ Real.sqrt (W y)) (κ.excursionSetMeasure {z} x) ∧
        Integrable (fun ω ↦ ∑ t ∈ Finset.range ((τ ω).untopD (0 : ℕ)), Real.sqrt (W (ω t))) P ∧
        ∫ ω, ∑ t ∈ Finset.range ((τ ω).untopD (0 : ℕ)), Real.sqrt (W (ω t)) ∂P =
          ∫ y, Real.sqrt (W y) ∂(κ.excursionSetMeasure {z} x) ∧
        (κ.meanSetReturnTime {z} x).toReal ≤
          ∫ y, Real.sqrt (W y) ∂(κ.excursionSetMeasure {z} x) ∧
        ∫ y, Real.sqrt (W y) ∂(κ.excursionSetMeasure {z} x) ≤
          (Real.sqrt (W x) + Real.sqrt K * L - 1) / (1 - Real.sqrt lam) ∧
        (∫ y, Real.sqrt (W y) ∂(κ.excursionSetMeasure {z} x)) /
            (κ.meanSetReturnTime {z} x).toReal ≤
          (Real.sqrt (W x) + Real.sqrt K - 1) / (1 - Real.sqrt lam) := by
  obtain ⟨z, hz, L, hL, hL_bd⟩ := hd.exists_mem_bound_sum_indicator_lt_hittingAfter
  exact ⟨z, hz, L, hL, fun x ↦ hd.hitting_sqrt_W_bounds (fun y N hN ↦ (hL_bd y).2.1 N hN) x⟩

end Lemma6_4_Theorem6_5

end Papers.arxiv_2610_34433
