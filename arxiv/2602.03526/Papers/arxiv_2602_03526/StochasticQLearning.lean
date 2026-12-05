module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Safi, Rizwana Ahmad, Iman
   Tavakkolnia, Harald Haas, "Q-Learning for 3D Coverage in VCSEL-based Optical Wireless
   Systems", arXiv:2602.03526, https://arxiv.org/abs/2602.03526. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03526.QLearning
public import PaperLib.Probability.Control.NondeterministicMDP.QLearning
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Martingale.BorelCantelli
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Almost-Sure Stochastic Q-Learning Convergence under Epsilon-Greedy Sampling

Formalization under standard Lean axioms of genuine probability-space almost-sure convergence
for Algorithm 1 of Safi, Ahmad, Tavakkolnia, and Haas, *Q-Learning for 3D Coverage in
VCSEL-based Optical Wireless Systems* (`arXiv:2602.03526`), under randomized $\epsilon$-greedy
sampling (`epsGreedyPMF`), together with general stochastic-transition Watkins Q-learning.

## Main sections and declarations

1. **Asynchronous deterministic-environment sample-path Q-learning**: `asyncDetQ` and
   `tendsto_asyncDetQ_of_frequently_visited`.
2. **Finite-horizon episodic Algorithm 1 sample-path convergence**: `finEpisodeEnv`,
   `finEpisodicOptQ`, and `tendsto_alg1Train_finEpisodeEnv_of_frequently_visited`.
3. **Canonical probability space and exact `epsGreedyPMF` law**: `unitUniform`,
   `stepNoiseMeasure`, `map_epsGreedySelect_stepNoiseMeasure`, `alg1SampleMeasure`,
   `alg1StochasticAct`, `ae_tendsto_alg1Train_finEpisodeEnv_stochastic`,
   `continuingStochasticQ`, and `ae_tendsto_continuingStochasticQ`.
4. **General filtered probability-space convergence under conditional `epsGreedyPMF` law**:
   `alg1FinPreQ`, `ae_tendsto_alg1Train_finEpisodeEnv_of_condLaw_epsGreedyPMF`,
   `alg1Filtration`, `alg1StochasticEpAct`, `measurableSet_alg1StochasticEpAct`, and
   `condExp_indicator_alg1StochasticAct_eq_epsGreedyPMF`.
5. **General stochastic-transition asynchronous Q-learning**: `mdpOptQValue_eq_optQValue` and
   `ae_tendsto_watkins_optQValue`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2602_03526

/-! ### 0. Shared Sample-Path Contraction Helper -/

private lemma tendsto_zero_of_antitone_contraction {d : ℕ → ℝ} (ρ : ℝ)
    (hd₀ : ∀ t, 0 ≤ d t) (hanti : Antitone d) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hstep : ∀ t, ∃ t', t ≤ t' ∧ d t' ≤ ρ * d t) : Tendsto d atTop (𝓝 0) := by
  let τ : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ (hstep prev).choose
  have hτ_le : ∀ n, d (τ n) ≤ ρ ^ n * d 0 := fun n ↦ by
    induction n with
    | zero => simp [τ]
    | succ n ih =>
        calc d (τ (n + 1)) ≤ ρ * d (τ n) := (hstep (τ n)).choose_spec.2
          _ ≤ ρ * (ρ ^ n * d 0) := mul_le_mul_of_nonneg_left ih hρ₀
          _ = ρ ^ (n + 1) * d 0 := by rw [pow_succ']; ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpow : Tendsto (fun n : ℕ ↦ ρ ^ n * d 0) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ₁).mul_const (d 0)
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hpow ε hε
  refine ⟨τ n, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd₀ t)]
  have hlt : ρ ^ n * d 0 < ε := by
    have hnn : 0 ≤ ρ ^ n * d 0 := mul_nonneg (pow_nonneg hρ₀ n) (hd₀ 0)
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnn] using hn n le_rfl
  exact lt_of_le_of_lt ((hanti ht).trans (hτ_le n)) hlt

/-! ### 1. Asynchronous Deterministic-Environment Sample-Path Q-Learning -/

section AsyncDetSamplePath

variable {S A : Type*} [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]

/-- Asynchronous deterministic-environment sample-path tabular Q-learning along an arbitrary
state-action trajectory `traj : ℕ → S × A`. -/
def asyncDetQ (nextState : S → S) (R : S → A → ℝ) (α γ : ℝ) (traj : ℕ → S × A)
    (Q₀ : S × A → ℝ) : ℕ → S × A → ℝ
  | 0 => Q₀
  | t + 1 => qUpdate (asyncDetQ nextState R α γ traj Q₀ t) α (R (traj t).1 (traj t).2) γ
      (traj t).1 (traj t).2 (nextState (traj t).1)

/-- At time `0`, `asyncDetQ` equals the initial Q-table `Q₀`. -/
@[simp] lemma asyncDetQ_zero (nextState : S → S) (R : S → A → ℝ) (α γ : ℝ)
    (traj : ℕ → S × A) (Q₀ : S × A → ℝ) :
    asyncDetQ nextState R α γ traj Q₀ 0 = Q₀ := by rfl

/-- One-step recursion for `asyncDetQ`. -/
lemma asyncDetQ_succ (nextState : S → S) (R : S → A → ℝ) (α γ : ℝ) (traj : ℕ → S × A)
    (Q₀ : S × A → ℝ) (t : ℕ) :
    asyncDetQ nextState R α γ traj Q₀ (t + 1) =
      qUpdate (asyncDetQ nextState R α γ traj Q₀ t) α (R (traj t).1 (traj t).2) γ
        (traj t).1 (traj t).2 (nextState (traj t).1) := by rfl

private lemma applyDetSweep_append (nextState : S → S) (R : S → A → ℝ) (α γ : ℝ)
    (seq₁ seq₂ : List (S × A)) (Q : S × A → ℝ) :
    applyDetSweep nextState R α γ (seq₁ ++ seq₂) Q =
      applyDetSweep nextState R α γ seq₂ (applyDetSweep nextState R α γ seq₁ Q) := by
  induction seq₁ generalizing Q with
  | nil => rw [List.nil_append, applyDetSweep_nil]
  | cons sa rest ih => rw [List.cons_append, applyDetSweep_cons, applyDetSweep_cons, ih]

private lemma asyncDetQ_add (nextState : S → S) (R : S → A → ℝ) (α γ : ℝ)
    (traj : ℕ → S × A) (Q₀ : S × A → ℝ) (t k : ℕ) :
    asyncDetQ nextState R α γ traj Q₀ (t + k) =
      applyDetSweep nextState R α γ ((List.range k).map (fun i ↦ traj (t + i)))
        (asyncDetQ nextState R α γ traj Q₀ t) := by
  induction k with
  | zero => rw [add_zero, List.range_zero, List.map_nil, applyDetSweep_nil]
  | succ k ih =>
      rw [← add_assoc, asyncDetQ_succ, ih, List.range_succ, List.map_append,
        applyDetSweep_append, List.map_cons, List.map_nil, applyDetSweep_cons,
        applyDetSweep_nil]

/-- Supremum-norm error of `asyncDetQ` against `optQValue` is antitone in time for
`0 ≤ α ≤ 1` and `0 ≤ γ < 1`. -/
theorem norm_asyncDetQ_sub_optQValue_antitone [Fintype S] (nextState : S → S) (R : S → A → ℝ)
    {α γ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (traj : ℕ → S × A) (Q₀ : S × A → ℝ) :
    Antitone (fun t ↦ ‖asyncDetQ nextState R α γ traj Q₀ t -
      optQValue (fun s _ ↦ PMF.pure (nextState s)) R hγ₀ hγ₁‖) :=
  antitone_nat_of_succ_le fun t ↦ by
    rw [asyncDetQ_succ]
    exact norm_qUpdate_det_sub_optQValue_le nextState R hα₀ hα₁ hγ₀ hγ₁ _ _ _

/-- Sample-path convergence of asynchronous deterministic tabular Q-learning: whenever every
state-action pair `(s, a)` is visited infinitely often along `traj`, `asyncDetQ` converges to
`optQValue`. -/
theorem tendsto_asyncDetQ_of_frequently_visited [Fintype S] (nextState : S → S) (R : S → A → ℝ)
    {α γ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (traj : ℕ → S × A) (Q₀ : S × A → ℝ)
    (hfreq : ∀ sa : S × A, ∃ᶠ t in atTop, traj t = sa) :
    Tendsto (asyncDetQ nextState R α γ traj Q₀) atTop
      (𝓝 (optQValue (fun s _ ↦ PMF.pure (nextState s)) R hγ₀ hγ₁)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_zero_of_antitone_contraction (1 - α * (1 - γ)) (fun _ ↦ norm_nonneg _)
    (norm_asyncDetQ_sub_optQValue_antitone nextState R hα₀.le hα₁ hγ₀ hγ₁ traj Q₀)
    (by nlinarith) (by nlinarith) fun t ↦ ?_
  have hex : ∀ sa : S × A, ∃ m ≥ t, traj m = sa := fun sa ↦
    Filter.frequently_atTop.mp (hfreq sa) t
  let M : ℕ := Finset.univ.sup fun sa : S × A ↦ (hex sa).choose
  refine ⟨t + (M - t + 1), Nat.le_add_right t _, ?_⟩
  rw [asyncDetQ_add]
  refine norm_applyDetSweep_sub_optQValue_le nextState R hα₀.le hα₁ hγ₀ hγ₁ (fun sa ↦ ?_) _
  have hleM : (hex sa).choose ≤ M :=
    Finset.le_sup (f := fun x : S × A ↦ (hex x).choose) (Finset.mem_univ sa)
  refine List.mem_map.mpr ⟨(hex sa).choose - t, List.mem_range.mpr (by omega), ?_⟩
  rw [Nat.add_sub_of_le (hex sa).choose_spec.1]; exact (hex sa).choose_spec.2

end AsyncDetSamplePath

/-! ### 2. Finite-Horizon Episodic Algorithm 1 Sample-Path Convergence -/

section FinEpisodicConvergence

/-- Canonical finite-horizon deterministic episodic environment on `Fin (L + 1)` advancing
`s ↦ s + 1`, emitting reward `R s a`, and signaling termination at `Fin.last L`. -/
@[expose] def finEpisodeEnv {L : ℕ} {A : Type*} (R : Fin (L + 1) → A → ℝ) :
    DetEpisodeEnv (Fin (L + 1)) A where
  initState := 0
  step s a := (s + 1, R s a, decide (s = Fin.last L))

/-- Initial state of `finEpisodeEnv` is `0`. -/
@[simp] lemma finEpisodeEnv_initState {L : ℕ} {A : Type*} (R : Fin (L + 1) → A → ℝ) :
    (finEpisodeEnv R).initState = 0 := rfl

/-- Transition function of `finEpisodeEnv`. -/
@[simp] lemma finEpisodeEnv_step {L : ℕ} {A : Type*} (R : Fin (L + 1) → A → ℝ)
    (s : Fin (L + 1)) (a : A) :
    (finEpisodeEnv R).step s a = (s + 1, R s a, decide (s = Fin.last L)) := rfl

section FinOptQ

variable {L : ℕ} {A : Type*} [Fintype A] [Nonempty A] (R : Fin (L + 1) → A → ℝ)

private def finEpisodicOptVAux (γ : ℝ) : ℕ → ℝ
  | 0 => Finset.univ.sup' Finset.univ_nonempty (R (Fin.last L))
  | d + 1 => Finset.univ.sup' Finset.univ_nonempty (R ⟨L - (d + 1), by omega⟩) +
      γ * finEpisodicOptVAux γ d

/-- Exact backward-induction episodic optimal Q-table for `finEpisodeEnv R` with discount `γ`
and no bootstrapping at the terminal state `Fin.last L`. -/
def finEpisodicOptQ (γ : ℝ) (sa : Fin (L + 1) × A) : ℝ :=
  if sa.1 = Fin.last L then R sa.1 sa.2
  else R sa.1 sa.2 + γ * finEpisodicOptVAux R γ (L - (sa.1.val + 1))

private lemma sup'_add_const {ι : Type*} (t : Finset ι) (ht : t.Nonempty) (f : ι → ℝ) (c : ℝ) :
    t.sup' ht (fun i ↦ f i + c) = t.sup' ht f + c :=
  le_antisymm (Finset.sup'_le ht _ fun i hi ↦ add_le_add_left (Finset.le_sup' f hi) c) <| by
    obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup' ht f
    rw [hmax]; exact Finset.le_sup' (fun j ↦ f j + c) hi

private lemma sup'_finEpisodicOptQ_eq_aux (γ : ℝ) (s : Fin (L + 1)) :
    Finset.univ.sup' Finset.univ_nonempty (fun a ↦ finEpisodicOptQ R γ (s, a)) =
      finEpisodicOptVAux R γ (L - s.val) := by
  by_cases hs : s = Fin.last L
  · subst hs; simp [finEpisodicOptQ, finEpisodicOptVAux]
  · have hlt : s.val < L := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ s.isLt) fun h ↦ hs (Fin.ext h)
    have hsub : L - s.val = (L - (s.val + 1)) + 1 := by omega
    have hidx : (⟨L - ((L - (s.val + 1)) + 1), by omega⟩ : Fin (L + 1)) = s := by
      ext; dsimp; omega
    simp only [finEpisodicOptQ, hs, ↓reduceIte]
    rw [sup'_add_const, hsub, finEpisodicOptVAux, hidx]

private lemma fin_add_one_val_of_ne_last {s : Fin (L + 1)} (hs : s ≠ Fin.last L) :
    (s + 1).val = s.val + 1 := by
  have hlt : s.val < L := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ s.isLt) fun h ↦ hs (Fin.ext h)
  have h1lt : 1 < L + 1 := Nat.succ_lt_succ (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt)
  change (s.val + (1 : Fin (L + 1)).val) % (L + 1) = s.val + 1
  have h1 : (1 : Fin (L + 1)).val = 1 := Nat.mod_eq_of_lt h1lt
  rw [h1, Nat.mod_eq_of_lt (Nat.succ_lt_succ hlt)]

/-- Exact finite-horizon Bellman optimality equation for `finEpisodicOptQ`. -/
theorem finEpisodicOptQ_eq (γ : ℝ) (s : Fin (L + 1)) (a : A) :
    finEpisodicOptQ R γ (s, a) =
      if s = Fin.last L then R s a
      else R s a + γ * Finset.univ.sup' Finset.univ_nonempty
        (fun a' ↦ finEpisodicOptQ R γ (s + 1, a')) := by
  by_cases hs : s = Fin.last L
  · simp [finEpisodicOptQ, hs]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs, sup'_finEpisodicOptQ_eq_aux,
      fin_add_one_val_of_ne_last hs]
    simp [finEpisodicOptQ, hs]

/-- Under `finEpisodicOptQ`, comparing Q-values at the same state implies the same inequality
for immediate rewards. -/
theorem reward_le_of_finEpisodicOptQ_le (γ : ℝ) (s : Fin (L + 1)) (a b : A)
    (h : finEpisodicOptQ R γ (s, a) ≤ finEpisodicOptQ R γ (s, b)) : R s a ≤ R s b := by
  simp only [finEpisodicOptQ] at h; split_ifs at h <;> linarith

end FinOptQ

section FinEpisodeUpdates

variable {L : ℕ} {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A] (R : Fin (L + 1) → A → ℝ)

private lemma abs_sup'_sub_sup'_le' {ι : Type*} (t : Finset ι) (ht : t.Nonempty)
    (f g : ι → ℝ) {C : ℝ} (hC : ∀ i ∈ t, |f i - g i| ≤ C) : |t.sup' ht f - t.sup' ht g| ≤ C :=
  abs_le.mpr ⟨by
    have h2 : t.sup' ht g ≤ t.sup' ht f + C := Finset.sup'_le ht _ fun i hi ↦ by
      linarith [(abs_le.mp (hC i hi)).1, Finset.le_sup' f hi]
    linarith, by
    have h1 : t.sup' ht f ≤ t.sup' ht g + C := Finset.sup'_le ht _ fun i hi ↦ by
      linarith [(abs_le.mp (hC i hi)).2, Finset.le_sup' g hi]
    linarith⟩

private lemma abs_alg1Step_finEpisodeEnv_self {α γ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hγ₀ : 0 ≤ γ) (_hγ₁ : γ < 1) (Q : Fin (L + 1) × A → ℝ) (s : Fin (L + 1)) (a : A) :
    |(alg1Step (finEpisodeEnv R) α γ (s, Q) a).2.1 (s, a) - finEpisodicOptQ R γ (s, a)| ≤
      (1 - α * (1 - γ)) * ‖Q - finEpisodicOptQ R γ‖ := by
  let Qstar := finEpisodicOptQ R γ
  change |(alg1Step (finEpisodeEnv R) α γ (s, Q) a).2.1 (s, a) - Qstar (s, a)| ≤
    (1 - α * (1 - γ)) * ‖Q - Qstar‖
  have hcoord : |Q (s, a) - Qstar (s, a)| ≤ ‖Q - Qstar‖ := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (Q - Qstar) (s, a)
  rw [alg1Step_snd_fst]
  by_cases hs : s = Fin.last L
  · subst hs
    have hQstar : Qstar (Fin.last L, a) = R (Fin.last L) a := by
      rw [show Qstar = finEpisodicOptQ R γ from rfl, finEpisodicOptQ_eq,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    simp only [finEpisodeEnv_step, decide_true, ↓reduceIte, qUpdateTerminal_self]
    have hdiff : Q (Fin.last L, a) + α * (R (Fin.last L) a - Q (Fin.last L, a)) -
        Qstar (Fin.last L, a) = (1 - α) * (Q (Fin.last L, a) - Qstar (Fin.last L, a)) := by
      rw [hQstar]; ring
    rw [hdiff, abs_mul, abs_of_nonneg (sub_nonneg.mpr hα₁)]
    exact (mul_le_mul_of_nonneg_left hcoord (sub_nonneg.mpr hα₁)).trans
      (mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _))
  · have hQstar : Qstar (s, a) =
        R s a + γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Qstar (s + 1, a')) := by
      rw [show Qstar = finEpisodicOptQ R γ from rfl, finEpisodicOptQ_eq,
        ite_eq_right_iff.mpr fun h ↦ absurd h hs]
    simp only [finEpisodeEnv_step, hs, decide_false, Bool.false_eq_true, ↓reduceIte, qUpdate_self]
    have hdiff :
        Q (s, a) + α * (R s a + γ * Finset.univ.sup' Finset.univ_nonempty
            (fun a' ↦ Q (s + 1, a')) - Q (s, a)) - Qstar (s, a) =
          (1 - α) * (Q (s, a) - Qstar (s, a)) +
            α * γ * (Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q (s + 1, a')) -
              Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Qstar (s + 1, a'))) := by
      have hmul := congr_arg (α * ·) hQstar; linarith
    have hsup : |Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q (s + 1, a')) -
        Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Qstar (s + 1, a'))| ≤ ‖Q - Qstar‖ :=
      abs_sup'_sub_sup'_le' Finset.univ Finset.univ_nonempty _ _ fun a' _ ↦ by
        simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (Q - Qstar) (s + 1, a')
    calc |Q (s, a) + α * (R s a + γ * Finset.univ.sup' Finset.univ_nonempty
            (fun a' ↦ Q (s + 1, a')) - Q (s, a)) - Qstar (s, a)|
        ≤ |(1 - α) * (Q (s, a) - Qstar (s, a))| +
            |α * γ * (Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q (s + 1, a')) -
              Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Qstar (s + 1, a')))| := by
            rw [hdiff]; exact abs_add_le _ _
      _ = (1 - α) * |Q (s, a) - Qstar (s, a)| +
            (α * γ) * |Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q (s + 1, a')) -
              Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Qstar (s + 1, a'))| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hα₁),
              abs_of_nonneg (mul_nonneg hα₀ hγ₀)]
      _ ≤ (1 - α) * ‖Q - Qstar‖ + (α * γ) * ‖Q - Qstar‖ := by gcongr
      _ = (1 - α * (1 - γ)) * ‖Q - Qstar‖ := by ring

private lemma alg1Step_finEpisodeEnv_ne (α γ : ℝ) (Q : Fin (L + 1) × A → ℝ)
    (s : Fin (L + 1)) (a : A) {sa : Fin (L + 1) × A} (hsa : sa ≠ (s, a)) :
    (alg1Step (finEpisodeEnv R) α γ (s, Q) a).2.1 sa = Q sa := by
  rw [alg1Step_snd_fst]; split_ifs
  · exact qUpdateTerminal_ne Q α _ s a hsa
  · exact qUpdate_ne Q α _ γ s a _ hsa

private lemma norm_alg1Step_finEpisodeEnv_le {α γ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (Q : Fin (L + 1) × A → ℝ) (s : Fin (L + 1)) (a : A) :
    ‖(alg1Step (finEpisodeEnv R) α γ (s, Q) a).2.1 - finEpisodicOptQ R γ‖ ≤
      ‖Q - finEpisodicOptQ R γ‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun sa ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  by_cases hsa : sa = (s, a)
  · subst hsa
    exact (abs_alg1Step_finEpisodeEnv_self R hα₀ hα₁ hγ₀ hγ₁ Q s a).trans
      (mul_le_of_le_one_left (norm_nonneg _) (by nlinarith))
  · rw [alg1Step_finEpisodeEnv_ne R α γ Q s a hsa]
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (Q - finEpisodicOptQ R γ) sa

private lemma norm_alg1Run_finEpisodeEnv_le {α γ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (act : ℕ → Fin (L + 1) → (Fin (L + 1) × A → ℝ) → A)
    (k rem : ℕ) (s : Fin (L + 1)) (Q : Fin (L + 1) × A → ℝ) (done : Bool) :
    ‖(alg1Run (finEpisodeEnv R) α γ act k rem s Q done).2.1 - finEpisodicOptQ R γ‖ ≤
      ‖Q - finEpisodicOptQ R γ‖ := by
  induction rem generalizing k s Q done with
  | zero => exact le_rfl
  | succ rem ih =>
      cases done with
      | true => exact le_rfl
      | false =>
          rw [alg1Run_succ_false]
          exact (ih _ _ _ _).trans
            (norm_alg1Step_finEpisodeEnv_le R hα₀ hα₁ hγ₀ hγ₁ Q s (act k s Q))

private lemma alg1Run_apply_of_not_mem_trace (α γ : ℝ)
    (act : ℕ → Fin (L + 1) → (Fin (L + 1) × A → ℝ) → A)
    (k rem : ℕ) (s : Fin (L + 1)) (Q : Fin (L + 1) × A → ℝ) (done : Bool)
    {sa : Fin (L + 1) × A}
    (hmem : sa ∉ alg1Trace (finEpisodeEnv R) α γ act k rem s Q done) :
    (alg1Run (finEpisodeEnv R) α γ act k rem s Q done).2.1 sa = Q sa := by
  induction rem generalizing k s Q done with
  | zero => rfl
  | succ rem ih =>
      cases done with
      | true => rfl
      | false =>
          rw [alg1Trace_succ_false, List.mem_cons, not_or] at hmem
          rw [alg1Run_succ_false, ih _ _ _ _ hmem.2,
            alg1Step_finEpisodeEnv_ne R α γ Q s (act k s Q) hmem.1]

private lemma abs_alg1Run_sub_finEpisodicOptQ_of_mem_trace {α γ : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (act : ℕ → Fin (L + 1) → (Fin (L + 1) × A → ℝ) → A)
    (k rem : ℕ) (s : Fin (L + 1)) (Q : Fin (L + 1) × A → ℝ) (done : Bool)
    {sa : Fin (L + 1) × A}
    (hmem : sa ∈ alg1Trace (finEpisodeEnv R) α γ act k rem s Q done) :
    |(alg1Run (finEpisodeEnv R) α γ act k rem s Q done).2.1 sa - finEpisodicOptQ R γ sa| ≤
      (1 - α * (1 - γ)) * ‖Q - finEpisodicOptQ R γ‖ := by
  have hρ₀ : 0 ≤ 1 - α * (1 - γ) := by nlinarith
  induction rem generalizing k s Q done with
  | zero => cases hmem
  | succ rem ih =>
      cases done with
      | true => simp [alg1Trace_done] at hmem
      | false =>
          rw [alg1Trace_succ_false] at hmem; rw [alg1Run_succ_false]
          by_cases htail : sa ∈ alg1Trace (finEpisodeEnv R) α γ act (k + 1) rem
              (alg1Step (finEpisodeEnv R) α γ (s, Q) (act k s Q)).1
              (alg1Step (finEpisodeEnv R) α γ (s, Q) (act k s Q)).2.1
              (alg1Step (finEpisodeEnv R) α γ (s, Q) (act k s Q)).2.2
          · exact (ih _ _ _ _ htail).trans (mul_le_mul_of_nonneg_left
              (norm_alg1Step_finEpisodeEnv_le R hα₀ hα₁ hγ₀ hγ₁ Q s (act k s Q)) hρ₀)
          · have heq : sa = (s, act k s Q) := (List.mem_cons.mp hmem).resolve_right htail
            subst heq
            rw [alg1Run_apply_of_not_mem_trace R α γ act _ _ _ _ _ htail]
            exact abs_alg1Step_finEpisodeEnv_self R hα₀ hα₁ hγ₀ hγ₁ Q s (act k s Q)

/-- Step-indexed pre-action Q-table inside one episode of `finEpisodeEnv R` starting from `Q`. -/
def finEpisodeStepQ (α γ : ℝ) (act : ℕ → Fin (L + 1) → (Fin (L + 1) × A → ℝ) → A) :
    ℕ → (Fin (L + 1) × A → ℝ) → (Fin (L + 1) × A → ℝ)
  | 0, Q => Q
  | k + 1, Q =>
      if hk : k < L + 1 then
        let s : Fin (L + 1) := ⟨k, hk⟩
        let Qk := finEpisodeStepQ α γ act k Q
        (alg1Step (finEpisodeEnv R) α γ (s, Qk) (act k s Qk)).2.1
      else finEpisodeStepQ α γ act k Q

/-- At step `0`, `finEpisodeStepQ` returns the initial Q-table `Q`. -/
@[simp] lemma finEpisodeStepQ_zero (α γ : ℝ)
    (act : ℕ → Fin (L + 1) → (Fin (L + 1) × A → ℝ) → A) (Q : Fin (L + 1) × A → ℝ) :
    finEpisodeStepQ R α γ act 0 Q = Q := by rfl

/-- One-step recursion for `finEpisodeStepQ` within horizon `k < L + 1`. -/
lemma finEpisodeStepQ_succ_of_lt (α γ : ℝ)
    (act : ℕ → Fin (L + 1) → (Fin (L + 1) × A → ℝ) → A) {k : ℕ} (hk : k < L + 1)
    (Q : Fin (L + 1) × A → ℝ) :
    finEpisodeStepQ R α γ act (k + 1) Q =
      (alg1Step (finEpisodeEnv R) α γ (⟨k, hk⟩, finEpisodeStepQ R α γ act k Q)
        (act k ⟨k, hk⟩ (finEpisodeStepQ R α γ act k Q))).2.1 := by simp [finEpisodeStepQ, hk]

private lemma alg1Run_zero {S : Type*} [DecidableEq S] (env : DetEpisodeEnv S A) (α γ : ℝ)
    (act : ℕ → S → (S × A → ℝ) → A) (k : ℕ) (s : S) (Q : S × A → ℝ) (done : Bool) :
    alg1Run env α γ act k 0 s Q done = (s, Q, done) := rfl

private lemma alg1Trace_add {S : Type*} [DecidableEq S] (env : DetEpisodeEnv S A) (α γ : ℝ)
    (act : ℕ → S → (S × A → ℝ) → A) (k m n : ℕ) (s : S) (Q : S × A → ℝ) (done : Bool) :
    alg1Trace env α γ act k (m + n) s Q done =
      alg1Trace env α γ act k m s Q done ++
        let mid := alg1Run env α γ act k m s Q done
        alg1Trace env α γ act (k + m) n mid.1 mid.2.1 mid.2.2 := by
  induction m generalizing k s Q done with
  | zero => rw [zero_add, alg1Trace_zero, alg1Run_zero, add_zero, List.nil_append]
  | succ m ih =>
      cases done with
      | true =>
          rw [alg1Trace_done, alg1Trace_done, alg1Run_done, List.nil_append]
          dsimp only; rw [alg1Trace_done]
      | false =>
          rw [show m + 1 + n = (m + n) + 1 by omega, alg1Trace_succ_false, alg1Trace_succ_false,
            alg1Run_succ_false, List.cons_append, ih (k + 1), add_assoc, add_comm 1 m]

private lemma alg1Run_finEpisodeEnv_prefix (α γ : ℝ)
    (act : ℕ → Fin (L + 1) → (Fin (L + 1) × A → ℝ) → A) (Q : Fin (L + 1) × A → ℝ)
    {k : ℕ} (hk : k ≤ L) :
    alg1Run (finEpisodeEnv R) α γ act 0 k 0 Q false =
      (⟨k, Nat.lt_succ_of_le hk⟩, finEpisodeStepQ R α γ act k Q, false) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hkL : k ≤ L := Nat.le_of_succ_le hk
      have hne : (⟨k, Nat.lt_succ_of_le hkL⟩ : Fin (L + 1)) ≠ Fin.last L := fun h ↦ by
        have := congr_arg Fin.val h; simp at this; omega
      rw [alg1Run_add (finEpisodeEnv R) α γ act 0 k 1 0 Q false, ih hkL]
      dsimp only
      rw [zero_add, alg1Run_succ_false, finEpisodeStepQ_succ_of_lt R α γ act
        (Nat.lt_succ_of_le hkL) Q]
      have hdone : (alg1Step (finEpisodeEnv R) α γ
          (⟨k, Nat.lt_succ_of_le hkL⟩, finEpisodeStepQ R α γ act k Q)
          (act k ⟨k, Nat.lt_succ_of_le hkL⟩ (finEpisodeStepQ R α γ act k Q))).2.2 = false := by
        simp [alg1Step_snd_snd, hne]
      have hfst : (alg1Step (finEpisodeEnv R) α γ
          (⟨k, Nat.lt_succ_of_le hkL⟩, finEpisodeStepQ R α γ act k Q)
          (act k ⟨k, Nat.lt_succ_of_le hkL⟩ (finEpisodeStepQ R α γ act k Q))).1 =
            ⟨k + 1, Nat.lt_succ_of_le hk⟩ := by
        rw [alg1Step_fst, finEpisodeEnv_step]; ext; exact fin_add_one_val_of_ne_last hne
      rw [hdone, hfst]; rfl

/-- Inside `finEpisodeEnv R`, step `k : Fin (L + 1)` visits state `k` with pre-action Q-table
`finEpisodeStepQ R α γ act k.val Q`, placing `(k, act k.val k (finEpisodeStepQ ...))` into
`alg1Trace`. -/
lemma mem_alg1Trace_finEpisodeEnv (α γ : ℝ)
    (act : ℕ → Fin (L + 1) → (Fin (L + 1) × A → ℝ) → A) (Q : Fin (L + 1) × A → ℝ)
    (k : Fin (L + 1)) :
    (k, act k.val k (finEpisodeStepQ R α γ act k.val Q)) ∈
      alg1Trace (finEpisodeEnv R) α γ act 0 (L + 1) 0 Q false := by
  have htr : alg1Trace (finEpisodeEnv R) α γ act 0 (L + 1) 0 Q false =
      alg1Trace (finEpisodeEnv R) α γ act 0 (k.val + ((L - k.val) + 1)) 0 Q false := by
    congr 1; omega
  rw [htr, alg1Trace_add, alg1Run_finEpisodeEnv_prefix R α γ act Q (Nat.le_of_lt_succ k.isLt)]
  dsimp only
  rw [zero_add, alg1Trace_succ_false]
  exact List.mem_append_right _ (List.mem_cons_self ..)

/-- An entire `L + 1`-step episode of `finEpisodeEnv R` produces `finEpisodeStepQ ... (L + 1) Q`. -/
lemma alg1Episode_finEpisodeEnv_eq_stepQ (α γ : ℝ)
    (act : ℕ → Fin (L + 1) → (Fin (L + 1) × A → ℝ) → A) (Q : Fin (L + 1) × A → ℝ) :
    alg1Episode (finEpisodeEnv R) α γ act (L + 1) Q = finEpisodeStepQ R α γ act (L + 1) Q := by
  rw [alg1Episode_def, finEpisodeEnv_initState,
    alg1Run_add (finEpisodeEnv R) α γ act 0 L 1 0 Q false,
    alg1Run_finEpisodeEnv_prefix R α γ act Q le_rfl]
  dsimp only
  rw [zero_add, alg1Run_succ_false, finEpisodeStepQ_succ_of_lt R α γ act (Nat.lt_succ_self L) Q]
  rfl

/-- Supremum-norm error of `alg1Train (finEpisodeEnv R)` against `finEpisodicOptQ R γ` is
antitone in the episode index for `0 ≤ α ≤ 1` and `0 ≤ γ < 1`. -/
theorem norm_alg1Train_finEpisodeEnv_antitone {α γ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (εMin εMax lam : ℝ)
    (act : ℕ → ℝ → ℕ → Fin (L + 1) → (Fin (L + 1) × A → ℝ) → A) :
    Antitone (fun n ↦ ‖alg1Train (finEpisodeEnv R) α γ εMin εMax lam act (L + 1) n -
      finEpisodicOptQ R γ‖) :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [alg1Train_succ, alg1Episode_def]
    exact norm_alg1Run_finEpisodeEnv_le R hα₀ hα₁ hγ₀ hγ₁ _ 0 (L + 1) 0 _ false

private lemma abs_alg1Train_sub_finEpisodicOptQ_of_visited_between {α γ : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (εMin εMax lam : ℝ)
    (act : ℕ → ℝ → ℕ → Fin (L + 1) → (Fin (L + 1) × A → ℝ) → A) {n₁ n₂ : ℕ}
    (sa : Fin (L + 1) × A)
    (hvis : ∃ m, n₁ ≤ m ∧ m < n₂ ∧
      sa ∈ alg1Trace (finEpisodeEnv R) α γ (act (m + 1) (epsSchedule εMin εMax lam (m + 1)))
        0 (L + 1) 0 (alg1Train (finEpisodeEnv R) α γ εMin εMax lam act (L + 1) m) false) :
    |alg1Train (finEpisodeEnv R) α γ εMin εMax lam act (L + 1) n₂ sa -
        finEpisodicOptQ R γ sa| ≤
      (1 - α * (1 - γ)) * ‖alg1Train (finEpisodeEnv R) α γ εMin εMax lam act (L + 1) n₁ -
        finEpisodicOptQ R γ‖ := by
  have hρ₀ : 0 ≤ 1 - α * (1 - γ) := by nlinarith
  have hanti := norm_alg1Train_finEpisodeEnv_antitone R hα₀ hα₁ hγ₀ hγ₁ εMin εMax lam act
  induction n₂ with
  | zero => obtain ⟨m, _, hm, _⟩ := hvis; omega
  | succ k ih =>
      by_cases hk : sa ∈ alg1Trace (finEpisodeEnv R) α γ
          (act (k + 1) (epsSchedule εMin εMax lam (k + 1))) 0 (L + 1) 0
          (alg1Train (finEpisodeEnv R) α γ εMin εMax lam act (L + 1) k) false
      · obtain ⟨m, hm₁, hm₂, _⟩ := hvis
        rw [alg1Train_succ, alg1Episode_def, finEpisodeEnv_initState]
        exact (abs_alg1Run_sub_finEpisodicOptQ_of_mem_trace R hα₀ hα₁ hγ₀ hγ₁ _ 0 (L + 1) 0 _
          false hk).trans (mul_le_mul_of_nonneg_left (hanti (by omega)) hρ₀)
      · obtain ⟨m, hm₁, hm₂, hm_vis⟩ := hvis
        have hmk : m < k := (Nat.lt_succ_iff_lt_or_eq.mp hm₂).resolve_right fun h ↦ by
          subst h; exact hk hm_vis
        rw [alg1Train_succ, alg1Episode_def, finEpisodeEnv_initState,
          alg1Run_apply_of_not_mem_trace R α γ _ 0 (L + 1) 0 _ false hk]
        exact ih ⟨m, hm₁, hmk, hm_vis⟩

/-- Sample-path convergence of episodic Algorithm 1 on `finEpisodeEnv R`: whenever every
state-action pair `(s, a)` is visited in infinitely many episodes, `alg1Train` converges to
`finEpisodicOptQ R γ`, and the greedy policy `alg1Policy` eventually maximizes immediate reward
at every state. -/
theorem tendsto_alg1Train_finEpisodeEnv_of_frequently_visited {α γ : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (εMin εMax lam : ℝ)
    (act : ℕ → ℝ → ℕ → Fin (L + 1) → (Fin (L + 1) × A → ℝ) → A)
    (hfreq : ∀ sa : Fin (L + 1) × A, ∃ᶠ n in atTop,
      sa ∈ alg1Trace (finEpisodeEnv R) α γ (act (n + 1) (epsSchedule εMin εMax lam (n + 1)))
        0 (L + 1) 0 (alg1Train (finEpisodeEnv R) α γ εMin εMax lam act (L + 1) n) false) :
    Tendsto (alg1Train (finEpisodeEnv R) α γ εMin εMax lam act (L + 1)) atTop
        (𝓝 (finEpisodicOptQ R γ)) ∧
      ∀ᶠ nEp in atTop, ∀ s : Fin (L + 1), ∀ a : A,
        R s a ≤ R s (alg1Policy (finEpisodeEnv R) α γ εMin εMax lam act (L + 1) nEp s) := by
  have htend : Tendsto (alg1Train (finEpisodeEnv R) α γ εMin εMax lam act (L + 1)) atTop
      (𝓝 (finEpisodicOptQ R γ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_zero_of_antitone_contraction (1 - α * (1 - γ)) (fun _ ↦ norm_nonneg _)
      (norm_alg1Train_finEpisodeEnv_antitone R hα₀.le hα₁ hγ₀ hγ₁ εMin εMax lam act)
      (by nlinarith) (by nlinarith) fun n₁ ↦ ?_
    have hex : ∀ sa : Fin (L + 1) × A, ∃ m ≥ n₁,
        sa ∈ alg1Trace (finEpisodeEnv R) α γ (act (m + 1) (epsSchedule εMin εMax lam (m + 1)))
          0 (L + 1) 0 (alg1Train (finEpisodeEnv R) α γ εMin εMax lam act (L + 1) m) false :=
      fun sa ↦ Filter.frequently_atTop.mp (hfreq sa) n₁
    let M : ℕ := Finset.univ.sup fun sa : Fin (L + 1) × A ↦ (hex sa).choose
    refine ⟨max n₁ (M + 1), le_max_left _ _,
      (pi_norm_le_iff_of_nonneg (mul_nonneg (by nlinarith) (norm_nonneg _))).mpr fun sa ↦ ?_⟩
    rw [Pi.sub_apply, Real.norm_eq_abs]
    have hleM : (hex sa).choose ≤ M :=
      Finset.le_sup (f := fun x : Fin (L + 1) × A ↦ (hex x).choose) (Finset.mem_univ sa)
    exact abs_alg1Train_sub_finEpisodicOptQ_of_visited_between R hα₀.le hα₁ hγ₀ hγ₁ εMin εMax lam
      act sa ⟨(hex sa).choose, (hex sa).choose_spec.1,
        lt_of_lt_of_le (Nat.lt_succ_of_le hleM) (le_max_right _ _), (hex sa).choose_spec.2⟩
  refine ⟨htend, ?_⟩
  have hall : ∀ᶠ nEp in atTop, ∀ s : Fin (L + 1), ∀ a b : A, R s b < R s a →
      alg1Train (finEpisodeEnv R) α γ εMin εMax lam act (L + 1) nEp (s, b) <
        alg1Train (finEpisodeEnv R) α γ εMin εMax lam act (L + 1) nEp (s, a) := by
    refine eventually_all.mpr fun s ↦ eventually_all.mpr fun a ↦ eventually_all.mpr fun b ↦ ?_
    by_cases hlt : R s b < R s a
    · have hQlt : finEpisodicOptQ R γ (s, b) < finEpisodicOptQ R γ (s, a) :=
        lt_of_not_ge fun hge ↦ not_le_of_gt hlt (reward_le_of_finEpisodicOptQ_le R γ s a b hge)
      exact (((continuous_apply (s, b)).continuousAt.tendsto.comp htend).eventually_lt
        ((continuous_apply (s, a)).continuousAt.tendsto.comp htend) hQlt).mono fun _ h _ ↦ h
    · exact Eventually.of_forall fun _ h ↦ absurd h hlt
  refine hall.mono fun nEp h s a ↦ le_of_not_gt fun hlt ↦ not_le_of_gt
    (h s a (alg1Policy (finEpisodeEnv R) α γ εMin εMax lam act (L + 1) nEp s) hlt)
    (le_greedyFromQ (alg1Train (finEpisodeEnv R) α γ εMin εMax lam act (L + 1) nEp) s a)

end FinEpisodeUpdates
end FinEpisodicConvergence

/-! ### 3. Canonical Probability Space and Exact `epsGreedyPMF` Law -/

section CanonicalProbabilitySpace

/-- Lebesgue measure restricted to `[0, 1]`, modeling a canonical `Uniform([0, 1])` draw. -/
def unitUniform : Measure ℝ := Measure.restrict volume (Set.Icc (0 : ℝ) 1)

/-- Definitional unfolding of `unitUniform`. -/
lemma unitUniform_def : unitUniform = Measure.restrict volume (Set.Icc (0 : ℝ) 1) := by rfl

/-- `unitUniform` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_unitUniform : IsProbabilityMeasure unitUniform :=
  ⟨by simp [unitUniform, Real.volume_Icc]⟩

private lemma unitUniform_Iio {ε : ℝ} (_hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    unitUniform (Set.Iio ε) = ENNReal.ofReal ε := by
  rw [unitUniform, Measure.restrict_apply measurableSet_Iio]
  have hset : Set.Iio ε ∩ Set.Icc (0 : ℝ) 1 = Set.Ico (0 : ℝ) ε := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans hε₁⟩⟩
  rw [hset, Real.volume_Ico, sub_zero]

private lemma unitUniform_Ici {ε : ℝ} (hε₀ : 0 ≤ ε) (_hε₁ : ε ≤ 1) :
    unitUniform (Set.Ici ε) = ENNReal.ofReal (1 - ε) := by
  rw [unitUniform, Measure.restrict_apply measurableSet_Ici]
  have hset : Set.Ici ε ∩ Set.Icc (0 : ℝ) 1 = Set.Icc ε 1 := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
    exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hε₀.trans h1, h2⟩⟩
  rw [hset, Real.volume_Icc]

/-- Single-step product noise measure `Uniform([0, 1]) ⊗ Uniform(A)` on `ℝ × A`. -/
def stepNoiseMeasure (A : Type*) [Fintype A] [MeasurableSpace A] : Measure (ℝ × A) :=
  unitUniform.prod (Measure.uniformOfFinset (Finset.univ : Finset A))

private lemma isProbabilityMeasure_uniformOfFinset_univ (A : Type*) [Fintype A] [Nonempty A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset A)) := by
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply]
  have hcard : (Finset.univ : Finset A).card ≠ 0 := Finset.univ_nonempty.card_ne_zero
  simp only [Set.mem_univ, Finset.filter_true]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr hcard) (ENNReal.natCast_ne_top _)

/-- `stepNoiseMeasure A` is a probability measure on `ℝ × A`. -/
instance isProbabilityMeasure_stepNoiseMeasure (A : Type*) [Fintype A] [Nonempty A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] :
    IsProbabilityMeasure (stepNoiseMeasure A) := by
  have := isProbabilityMeasure_uniformOfFinset_univ A
  unfold stepNoiseMeasure; infer_instance

private lemma measurable_epsGreedySelect {S A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] (ε : ℝ) (Q : S × A → ℝ) (s : S) :
    Measurable (fun p : ℝ × A ↦ epsGreedySelect p.1 p.2 ε Q s) :=
  Measurable.ite (measurableSet_lt measurable_fst measurable_const) measurable_snd measurable_const

/-- Pushforward of `stepNoiseMeasure A` by `epsGreedySelect` equals `(epsGreedyPMF ...).toMeasure`
exactly. -/
theorem map_epsGreedySelect_stepNoiseMeasure {S A : Type*} [Fintype A] [Nonempty A]
    [DecidableEq A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (Q : S × A → ℝ) (s : S) :
    (stepNoiseMeasure A).map (fun p : ℝ × A ↦ epsGreedySelect p.1 p.2 ε Q s) =
      (epsGreedyPMF ε hε₀ hε₁ Q s).toMeasure := by
  have := isProbabilityMeasure_uniformOfFinset_univ A
  refine Measure.ext_of_singleton fun a ↦ ?_
  rw [Measure.map_apply (measurable_epsGreedySelect ε Q s) (measurableSet_singleton a),
    PMF.toMeasure_apply_singleton _ a (measurableSet_singleton a)]
  have hcard_pos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hunif_a : (Measure.uniformOfFinset (Finset.univ : Finset A)) {a} =
      ENNReal.ofReal ((Fintype.card A : ℝ)⁻¹) := by
    rw [Measure.uniformOfFinset_apply_singleton]
    simp [ENNReal.ofReal_inv_of_pos hcard_pos]
  have hprod_expl : stepNoiseMeasure A (Set.Iio ε ×ˢ {a}) =
      ENNReal.ofReal (ε / Fintype.card A) := by
    rw [stepNoiseMeasure, Measure.prod_prod, unitUniform_Iio hε₀ hε₁, hunif_a,
      ← ENNReal.ofReal_mul hε₀, div_eq_mul_inv]
  by_cases ha : a = greedyFromQ Q s
  · have hpre : (fun p : ℝ × A ↦ epsGreedySelect p.1 p.2 ε Q s) ⁻¹' {a} =
        (Set.Iio ε ×ˢ {a}) ∪ (Set.Ici ε ×ˢ Set.univ) := by
      ext ⟨u, b⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_prod,
        Set.mem_Iio, Set.mem_Ici, Set.mem_univ, and_true, epsGreedySelect_def]
      by_cases hu : u < ε
      · simp [hu, not_le.mpr hu]
      · simp [hu, le_of_not_gt hu, ha]
    have hdisj : Disjoint (Set.Iio ε ×ˢ ({a} : Set A)) (Set.Ici ε ×ˢ Set.univ) :=
      Set.disjoint_left.mpr fun p h1 h2 ↦ not_le_of_gt h1.1 h2.1
    rw [hpre, measure_union hdisj (measurableSet_Ici.prod MeasurableSet.univ), hprod_expl]
    have hprod_gr : stepNoiseMeasure A (Set.Ici ε ×ˢ Set.univ) = ENNReal.ofReal (1 - ε) := by
      rw [stepNoiseMeasure, Measure.prod_prod, unitUniform_Ici hε₀ hε₁, measure_univ, mul_one]
    rw [hprod_gr, ← ENNReal.ofReal_add (div_nonneg hε₀ hcard_pos.le) (sub_nonneg.mpr hε₁),
      ← ENNReal.ofReal_toReal (PMF.apply_ne_top (epsGreedyPMF ε hε₀ hε₁ Q s) a),
      epsGreedyPMF_toReal, ite_eq_left_iff.mpr fun h ↦ absurd ha h, mul_one, add_comm]
  · have hpre : (fun p : ℝ × A ↦ epsGreedySelect p.1 p.2 ε Q s) ⁻¹' {a} = Set.Iio ε ×ˢ {a} := by
      ext ⟨u, b⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Set.mem_Iio,
        epsGreedySelect_def]
      by_cases hu : u < ε
      · simp [hu]
      · simp [hu, Ne.symm ha]
    rw [hpre, hprod_expl,
      ← ENNReal.ofReal_toReal (PMF.apply_ne_top (epsGreedyPMF ε hε₀ hε₁ Q s) a),
      epsGreedyPMF_toReal, ite_eq_right_iff.mpr fun h ↦ absurd h ha, mul_zero, zero_add]

/-- Canonical infinite product probability measure of i.i.d. `(Uniform([0, 1]), Uniform(A))`
exploration draws on `ℕ → ℝ × A`. -/
def alg1SampleMeasure (A : Type*) [Fintype A] [MeasurableSpace A] : Measure (ℕ → ℝ × A) :=
  Measure.infinitePi (fun _ : ℕ ↦ stepNoiseMeasure A)

/-- `alg1SampleMeasure A` is a probability measure on `ℕ → ℝ × A`. -/
instance isProbabilityMeasure_alg1SampleMeasure (A : Type*) [Fintype A] [Nonempty A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] :
    IsProbabilityMeasure (alg1SampleMeasure A) := by
  unfold alg1SampleMeasure; infer_instance

/-- Stochastic $\epsilon$-greedy action selector on `ℕ → ℝ × A`, indexing fresh independent
noise draws via `((n - 1) * m + k)` for episode `n` and step `k`. -/
def alg1StochasticAct {S A : Type*} [Fintype A] [Nonempty A] (m : ℕ) (ω : ℕ → ℝ × A)
    (n : ℕ) (eps : ℝ) (k : ℕ) (s : S) (Q : S × A → ℝ) : A :=
  epsGreedySelect (ω ((n - 1) * m + k)).1 (ω ((n - 1) * m + k)).2 eps Q s

private lemma ae_frequently_explore_subseq {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {φ : ℕ → ℕ} (hφ : Function.Injective φ) {eps : ℕ → ℝ} {εMin : ℝ}
    (hεMin : 0 < εMin) (hlo : ∀ n, εMin ≤ eps n) (hhi : ∀ n, eps n ≤ 1) (a : A) :
    ∀ᵐ ω ∂alg1SampleMeasure A,
      ∃ᶠ n in atTop, (ω (φ n)).1 < eps n ∧ (ω (φ n)).2 = a := by
  have := isProbabilityMeasure_uniformOfFinset_univ A
  let B : ℕ → Set (ℝ × A) := fun n ↦ Set.Iio (eps n) ×ˢ {a}
  let E : ℕ → Set (ℕ → ℝ × A) := fun n ↦ (fun ω ↦ ω (φ n)) ⁻¹' B n
  have hBm : ∀ n, MeasurableSet (B n) := fun n ↦
    measurableSet_Iio.prod (measurableSet_singleton a)
  have hEm : ∀ n, MeasurableSet (E n) := fun n ↦ (measurable_pi_apply (φ n)) (hBm n)
  have hindep_coord : iIndepFun (fun n (ω : ℕ → ℝ × A) ↦ ω (φ n)) (alg1SampleMeasure A) :=
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ stepNoiseMeasure A)
      (fun _ ↦ measurable_id)).precomp hφ
  have hE_indep : iIndepSet E (alg1SampleMeasure A) :=
    (iIndepSet_iff_meas_biInter hEm).mpr fun s ↦
      (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hindep_coord) s fun i _ ↦ hBm i
  have hcard_pos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hE_ge : ∀ n, ENNReal.ofReal (εMin / Fintype.card A) ≤ alg1SampleMeasure A (E n) := fun n ↦ by
    have heval : alg1SampleMeasure A (E n) = stepNoiseMeasure A (B n) := by
      rw [← Measure.map_apply (measurable_pi_apply (φ n)) (hBm n),
        alg1SampleMeasure, Measure.infinitePi_map_eval]
    rw [heval, stepNoiseMeasure, Measure.prod_prod,
      unitUniform_Iio (hεMin.le.trans (hlo n)) (hhi n),
      Measure.uniformOfFinset_apply_singleton]
    simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ]
    rw [← ENNReal.ofReal_natCast (Fintype.card A), ← ENNReal.ofReal_inv_of_pos hcard_pos,
      ← ENNReal.ofReal_mul (hεMin.le.trans (hlo n)), ← div_eq_mul_inv]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hlo n) hcard_pos.le)
  have htsum : ∑' n, alg1SampleMeasure A (E n) = ⊤ :=
    top_unique <| (ENNReal.tsum_const_eq_top_of_ne_zero
      (ne_of_gt (ENNReal.ofReal_pos.mpr (div_pos hεMin hcard_pos)))).symm.trans_le
      (tsum_le_tsum hE_ge)
  have hlim_meas : MeasurableSet (limsup E atTop) := by
    rw [limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
      hEm _
  have hcompl : alg1SampleMeasure A (limsup E atTop)ᶜ = 0 := by
    rw [prob_compl_eq_one_sub hlim_meas, measure_limsup_eq_one hEm hE_indep htsum, tsub_self]
  filter_upwards [compl_mem_ae_iff.mpr hcompl] with ω hω
  exact (Filter.mem_limsup_iff_frequently_mem.mp (by simpa using hω)).mono fun _ h ↦ h

/-- Almost-sure convergence of episodic Algorithm 1 on `finEpisodeEnv R` under canonical i.i.d.
$\epsilon$-greedy sampling (`alg1SampleMeasure A`). -/
theorem ae_tendsto_alg1Train_finEpisodeEnv_stochastic {L : ℕ} {A : Type*} [Fintype A]
    [Nonempty A] [DecidableEq A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (R : Fin (L + 1) → A → ℝ) {α γ εMin εMax lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hεMin : 0 < εMin) (hε : εMin ≤ εMax) (hεMax : εMax ≤ 1) (hlam : 0 ≤ lam) :
    ∀ᵐ ω ∂alg1SampleMeasure A,
      Tendsto (alg1Train (finEpisodeEnv R) α γ εMin εMax lam
          (alg1StochasticAct (L + 1) ω) (L + 1)) atTop (𝓝 (finEpisodicOptQ R γ)) ∧
        ∀ᶠ nEp in atTop, ∀ s : Fin (L + 1), ∀ a : A,
          R s a ≤ R s (alg1Policy (finEpisodeEnv R) α γ εMin εMax lam
            (alg1StochasticAct (L + 1) ω) (L + 1) nEp s) := by
  have hfreq_all : ∀ᵐ ω ∂alg1SampleMeasure A, ∀ sa : Fin (L + 1) × A,
      ∃ᶠ n in atTop, (ω (n * (L + 1) + sa.1.val)).1 < epsSchedule εMin εMax lam (n + 1) ∧
        (ω (n * (L + 1) + sa.1.val)).2 = sa.2 :=
    ae_all_iff.mpr fun ⟨k, a⟩ ↦ ae_frequently_explore_subseq (φ := fun n ↦ n * (L + 1) + k.val)
      (fun m n hmn ↦ by nlinarith) hεMin
      (fun n ↦ (epsSchedule_mem_Icc hε hlam (n + 1)).1)
      (fun n ↦ (epsSchedule_mem_Icc hε hlam (n + 1)).2.trans hεMax) a
  filter_upwards [hfreq_all] with ω hω
  refine tendsto_alg1Train_finEpisodeEnv_of_frequently_visited R hα₀ hα₁ hγ₀ hγ₁ εMin εMax lam
    (alg1StochasticAct (L + 1) ω) fun ⟨k, a⟩ ↦ (hω (k, a)).mono fun n hn ↦ ?_
  have hmem := mem_alg1Trace_finEpisodeEnv R α γ
    (alg1StochasticAct (L + 1) ω (n + 1) (epsSchedule εMin εMax lam (n + 1)))
    (alg1Train (finEpisodeEnv R) α γ εMin εMax lam (alg1StochasticAct (L + 1) ω) (L + 1) n) k
  have hact : alg1StochasticAct (L + 1) ω (n + 1) (epsSchedule εMin εMax lam (n + 1)) k.val k
      (finEpisodeStepQ R α γ
        (alg1StochasticAct (L + 1) ω (n + 1) (epsSchedule εMin εMax lam (n + 1))) k.val
        (alg1Train (finEpisodeEnv R) α γ εMin εMax lam (alg1StochasticAct (L + 1) ω) (L + 1) n)) =
      a := by simp only [alg1StochasticAct, Nat.add_sub_cancel, epsGreedySelect_of_lt hn.1, hn.2]
  rwa [hact] at hmem

/-- Step-by-step continuing stochastic $\epsilon$-greedy Q-learning on `ℕ → ℝ × A` along a
deterministic state sequence `sSeq : ℕ → S`. -/
def continuingStochasticQ {S A : Type*} [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    (nextState : S → S) (R : S → A → ℝ) (α γ εMin εMax lam : ℝ) (sSeq : ℕ → S)
    (Q₀ : S × A → ℝ) : ℕ → (ℕ → ℝ × A) → S × A → ℝ
  | 0, _ => Q₀
  | t + 1, ω =>
      let Qt := continuingStochasticQ nextState R α γ εMin εMax lam sSeq Q₀ t ω
      let a := epsGreedySelect (ω t).1 (ω t).2 (epsSchedule εMin εMax lam t) Qt (sSeq t)
      qUpdate Qt α (R (sSeq t) a) γ (sSeq t) a (nextState (sSeq t))

/-- Almost-sure convergence of continuing stochastic $\epsilon$-greedy Q-learning on
`alg1SampleMeasure A` along any periodic state trajectory covering `S`. -/
theorem ae_tendsto_continuingStochasticQ {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [DecidableEq S] [DecidableEq A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (nextState : S → S) (R : S → A → ℝ) {α γ εMin εMax lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hεMin : 0 < εMin) (hε : εMin ≤ εMax) (hεMax : εMax ≤ 1) (hlam : 0 ≤ lam)
    (sSeq : ℕ → S) {m : ℕ} (hm : 1 ≤ m)
    (hper : ∀ s : S, ∃ k < m, ∀ n : ℕ, sSeq (n * m + k) = s) (Q₀ : S × A → ℝ) :
    ∀ᵐ ω ∂alg1SampleMeasure A,
      Tendsto (fun t ↦ continuingStochasticQ nextState R α γ εMin εMax lam sSeq Q₀ t ω) atTop
        (𝓝 (optQValue (fun s _ ↦ PMF.pure (nextState s)) R hγ₀ hγ₁)) := by
  have hfreq_all : ∀ᵐ ω ∂alg1SampleMeasure A, ∀ sa : S × A,
      ∃ᶠ n in atTop,
        (ω (n * m + (hper sa.1).choose)).1 <
          epsSchedule εMin εMax lam (n * m + (hper sa.1).choose) ∧
        (ω (n * m + (hper sa.1).choose)).2 = sa.2 :=
    ae_all_iff.mpr fun ⟨s, a⟩ ↦ ae_frequently_explore_subseq (φ := fun n ↦ n * m + (hper s).choose)
      (fun i j hij ↦ by nlinarith) hεMin
      (fun n ↦ (epsSchedule_mem_Icc hε hlam _).1)
      (fun n ↦ (epsSchedule_mem_Icc hε hlam _).2.trans hεMax) a
  filter_upwards [hfreq_all] with ω hω
  let traj : ℕ → S × A := fun t ↦
    (sSeq t, epsGreedySelect (ω t).1 (ω t).2 (epsSchedule εMin εMax lam t)
      (continuingStochasticQ nextState R α γ εMin εMax lam sSeq Q₀ t ω) (sSeq t))
  have heq : ∀ t, continuingStochasticQ nextState R α γ εMin εMax lam sSeq Q₀ t ω =
      asyncDetQ nextState R α γ traj Q₀ t := fun t ↦ by
    induction t with
    | zero => rfl
    | succ t ih => simp only [continuingStochasticQ, asyncDetQ_succ, traj, ih]
  refine (tendsto_asyncDetQ_of_frequently_visited nextState R hα₀ hα₁ hγ₀ hγ₁ traj Q₀
    fun ⟨s, a⟩ ↦ ?_).congr fun t ↦ (heq t).symm
  rw [Filter.frequently_atTop]; intro T
  obtain ⟨n, hnT, hn⟩ := Filter.frequently_atTop.mp (hω (s, a)) T
  refine ⟨n * m + (hper s).choose, by nlinarith, ?_⟩
  simp only [traj, (hper s).choose_spec.2 n, epsGreedySelect_of_lt hn.1, hn.2]

end CanonicalProbabilitySpace

/-! ### 4. General Filtered Probability-Space Convergence under Conditional `epsGreedyPMF` Law -/

section GeneralFilteredConvergence

private lemma epsGreedyPMF_toReal_ge {S A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (Q : S × A → ℝ) (s : S) (a : A) :
    ε / Fintype.card A ≤ (epsGreedyPMF ε hε₀ hε₁ Q s a).toReal := by
  rw [epsGreedyPMF_toReal]
  have h1 : 0 ≤ (1 - ε) * (if a = greedyFromQ Q s then (1 : ℝ) else 0) :=
    mul_nonneg (sub_nonneg.mpr hε₁) (by split_ifs <;> norm_num)
  linarith

/-- Pre-action Q-table immediately before step `k : Fin (L + 1)` of episode `n + 1` in
`alg1Train (finEpisodeEnv R)`. -/
def alg1FinPreQ {L : ℕ} {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    (R : Fin (L + 1) → A → ℝ) (α γ εMin εMax lam : ℝ)
    (act : ℕ → ℝ → ℕ → Fin (L + 1) → (Fin (L + 1) × A → ℝ) → A)
    (n : ℕ) (k : Fin (L + 1)) : Fin (L + 1) × A → ℝ :=
  finEpisodeStepQ R α γ (act (n + 1) (epsSchedule εMin εMax lam (n + 1))) k.val
    (alg1Train (finEpisodeEnv R) α γ εMin εMax lam act (L + 1) n)

/-- General filtered probability-space convergence of Algorithm 1 on `finEpisodeEnv R`:
on any probability space `(Ω, mΩ, μ)` with step-level filtration `ℱ`, if `A_ep n k` is
`ℱ (n * (L + 1) + k + 1)`-measurable and has conditional law `epsGreedyPMF` given
`ℱ (n * (L + 1) + k)` with pre-action Q-table `alg1FinPreQ`, then `alg1Train` converges
almost surely to `finEpisodicOptQ R γ` and `alg1Policy` eventually maximizes immediate reward. -/
theorem ae_tendsto_alg1Train_finEpisodeEnv_of_condLaw_epsGreedyPMF
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : ℕ} {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    (R : Fin (L + 1) → A → ℝ) {α γ εMin εMax lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hεMin : 0 < εMin) (hε : εMin ≤ εMax) (hεMax : εMax ≤ 1) (hlam : 0 ≤ lam)
    (ℱ : Filtration ℕ mΩ) (A_ep : ℕ → Fin (L + 1) → Ω → A)
    (hmeas : ∀ n (k : Fin (L + 1)) (a : A),
      MeasurableSet[ℱ (n * (L + 1) + k.val + 1)] {ω | A_ep n k ω = a})
    (hcond : ∀ n (k : Fin (L + 1)) (a : A),
      μ[{ω | A_ep n k ω = a}.indicator (1 : Ω → ℝ) | ℱ (n * (L + 1) + k.val)] =ᵐ[μ]
        fun ω ↦ (epsGreedyPMF (epsSchedule εMin εMax lam (n + 1))
          (hεMin.le.trans (epsSchedule_mem_Icc hε hlam (n + 1)).1)
          ((epsSchedule_mem_Icc hε hlam (n + 1)).2.trans hεMax)
          (alg1FinPreQ R α γ εMin εMax lam
            (fun m _ _ s _ ↦ A_ep (m - 1) s ω) n k) k a).toReal) :
    ∀ᵐ ω ∂μ,
      Tendsto (alg1Train (finEpisodeEnv R) α γ εMin εMax lam
          (fun m _ _ s _ ↦ A_ep (m - 1) s ω) (L + 1)) atTop (𝓝 (finEpisodicOptQ R γ)) ∧
        ∀ᶠ nEp in atTop, ∀ s : Fin (L + 1), ∀ a : A,
          R s a ≤ R s (alg1Policy (finEpisodeEnv R) α γ εMin εMax lam
            (fun m _ _ s _ ↦ A_ep (m - 1) s ω) (L + 1) nEp s) := by
  have hcard_pos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hc_pos : 0 < εMin / Fintype.card A := div_pos hεMin hcard_pos
  have hfreq_all : ∀ᵐ ω ∂μ, ∀ sa : Fin (L + 1) × A, ∃ᶠ n in atTop, A_ep n sa.1 ω = sa.2 := by
    rw [ae_all_iff]; intro ⟨k, a⟩
    let 𝒢 : Filtration ℕ mΩ :=
      { seq := fun n ↦ ℱ (n * (L + 1) + k.val + 1)
        mono' := fun _ _ hij ↦ ℱ.mono (by nlinarith)
        le' := fun _ ↦ ℱ.le _ }
    let s : ℕ → Set Ω := fun n ↦ {ω | A_ep n k ω = a}
    have hbc := MeasureTheory.ae_mem_limsup_atTop_iff (ℱ := 𝒢) μ (fun n ↦ hmeas n k a)
    have hlower : ∀ᵐ ω ∂μ, ∀ m : ℕ,
        εMin / Fintype.card A ≤ μ[(s (m + 1)).indicator (1 : Ω → ℝ) | 𝒢 m] ω := by
      refine ae_all_iff.mpr fun m ↦ ?_
      have htower := condExp_condExp_of_le (μ := μ) (f := (s (m + 1)).indicator (1 : Ω → ℝ))
        (ℱ.mono (show m * (L + 1) + k.val + 1 ≤ (m + 1) * (L + 1) + k.val by nlinarith))
        (ℱ.le _)
      have hge_ce : (fun _ : Ω ↦ εMin / Fintype.card A) ≤ᵐ[μ]
          μ[(s (m + 1)).indicator (1 : Ω → ℝ) | ℱ ((m + 1) * (L + 1) + k.val)] := by
        filter_upwards [hcond (m + 1) k a] with ω hω
        rw [hω]
        exact (div_le_div_of_nonneg_right (epsSchedule_mem_Icc hε hlam (m + 2)).1
          hcard_pos.le).trans (epsGreedyPMF_toReal_ge _ _ _ k a)
      have hmono := condExp_mono (m := 𝒢 m) (integrable_const (εMin / Fintype.card A))
        integrable_condExp hge_ce
      rw [condExp_const (𝒢.le m)] at hmono
      exact hmono.trans htower.le
    filter_upwards [hbc, hlower] with ω hω_iff hω_low
    have hdiv : Tendsto (fun n ↦ ∑ m ∈ Finset.range n,
        μ[(s (m + 1)).indicator (1 : Ω → ℝ) | 𝒢 m] ω) atTop atTop :=
      tendsto_atTop_mono (fun n ↦ (by simp : (n : ℝ) * (εMin / Fintype.card A) =
        ∑ _m ∈ Finset.range n, (εMin / Fintype.card A)).trans_le
        (Finset.sum_le_sum fun m _ ↦ hω_low m))
        (tendsto_natCast_atTop_atTop.atTop_mul_const hc_pos)
    exact Filter.mem_limsup_iff_frequently_mem.mp (hω_iff.mpr hdiv)
  filter_upwards [hfreq_all] with ω hω
  refine tendsto_alg1Train_finEpisodeEnv_of_frequently_visited R hα₀ hα₁ hγ₀ hγ₁ εMin εMax lam
    (fun m _ _ s _ ↦ A_ep (m - 1) s ω) fun ⟨k, a⟩ ↦ (hω (k, a)).mono fun n hn ↦ ?_
  have hmem := mem_alg1Trace_finEpisodeEnv R α γ (fun _ s _ ↦ A_ep n s ω)
    (alg1Train (finEpisodeEnv R) α γ εMin εMax lam
      (fun m _ _ s _ ↦ A_ep (m - 1) s ω) (L + 1) n) k
  simpa only [Nat.add_sub_cancel, hn] using hmem

/-- Canonical coordinate filtration on `ℕ → ℝ × A`, generated by the first `t` noise pairs. -/
def alg1Filtration (A : Type*) [MeasurableSpace A] :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ × A)) where
  seq t := MeasurableSpace.comap (fun (ω : ℕ → ℝ × A) (i : Fin t) ↦ ω i) inferInstance
  mono' i j hij := by
    change MeasurableSpace.comap
      ((fun (x : Fin j → ℝ × A) (r : Fin i) ↦ x ⟨r.val, lt_of_lt_of_le r.isLt hij⟩) ∘
        (fun (ω : ℕ → ℝ × A) (r : Fin j) ↦ ω r)) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (Measurable.of_eval fun r ↦ measurable_pi_apply _).comap_le
  le' t := (Measurable.of_eval fun r : Fin t ↦ measurable_pi_apply r.val).comap_le

private lemma indepFun_prefix_coord {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] (t : ℕ) :
    IndepFun (fun (ω : ℕ → ℝ × A) (i : Fin t) ↦ ω i) (fun ω ↦ ω t) (alg1SampleMeasure A) := by
  have hindep : iIndepFun (fun i (ω : ℕ → ℝ × A) ↦ ω i) (alg1SampleMeasure A) :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ stepNoiseMeasure A) (fun _ ↦ measurable_id)
  have hfin := hindep.indepFun_finset (Finset.range t) {t}
    (by simp [Finset.disjoint_singleton_right]) (fun i ↦ measurable_pi_apply i)
  exact hfin.comp
    (Measurable.of_eval fun i : Fin t ↦
      measurable_pi_apply (⟨i.val, Finset.mem_range.mpr i.isLt⟩ : ↥(Finset.range t)))
    (measurable_pi_apply (⟨t, Finset.mem_singleton_self t⟩ : ↥({t} : Finset ℕ)))

section CanonicalCondLaw

variable {L : ℕ} {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
variable (R : Fin (L + 1) → A → ℝ) (α γ εMin εMax lam : ℝ)

/-- Episode- and step-indexed action process generated by `alg1StochasticAct` on
`finEpisodeEnv R`. -/
def alg1StochasticEpAct (n : ℕ) (k : Fin (L + 1)) (ω : ℕ → ℝ × A) : A :=
  alg1StochasticAct (L + 1) ω (n + 1) (epsSchedule εMin εMax lam (n + 1)) k.val k
    (alg1FinPreQ R α γ εMin εMax lam (alg1StochasticAct (L + 1) ω) n k)

private def stepQOfStepList : (t : ℕ) → (Fin t → A) → (Fin (L + 1) × A → ℝ)
  | 0, _ => 0
  | t + 1, h =>
      let prev := stepQOfStepList t (fun i ↦ h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (alg1Step (finEpisodeEnv R) α γ (⟨t % (L + 1), Nat.mod_lt t (Nat.succ_pos L)⟩, prev)
        (h ⟨t, Nat.lt_succ_self t⟩)).2.1

private def stochHist : (t : ℕ) → (ℕ → ℝ × A) → Fin t → A
  | 0, _ => Fin.elim0
  | t + 1, ω =>
      Fin.snoc (stochHist t ω)
        (epsGreedySelect (ω t).1 (ω t).2 (epsSchedule εMin εMax lam (t / (L + 1) + 1))
          (stepQOfStepList R α γ t (stochHist t ω))
          ⟨t % (L + 1), Nat.mod_lt t (Nat.succ_pos L)⟩)

private lemma div_mod_block (n : ℕ) (k : Fin (L + 1)) :
    (n * (L + 1) + k.val) / (L + 1) = n ∧ (n * (L + 1) + k.val) % (L + 1) = k.val := by
  have h1 : (n * (L + 1) + k.val) / (L + 1) = n := by
    rw [add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos L), Nat.div_eq_of_lt k.isLt, zero_add]
  have h2 : (n * (L + 1) + k.val) % (L + 1) = k.val := by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt]
  exact ⟨h1, h2⟩

private lemma stepQOfStepList_stochHist_eq (ω : ℕ → ℝ × A) :
    ∀ t : ℕ, stepQOfStepList R α γ t (stochHist R α γ εMin εMax lam t ω) =
      alg1FinPreQ R α γ εMin εMax lam (alg1StochasticAct (L + 1) ω)
        (t / (L + 1)) ⟨t % (L + 1), Nat.mod_lt t (Nat.succ_pos L)⟩ := by
  intro t
  induction t with
  | zero => simp [stepQOfStepList, alg1FinPreQ]
  | succ t ih =>
      have hsnoc_init : (fun i : Fin t ↦ stochHist R α γ εMin εMax lam (t + 1) ω
          ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = stochHist R α γ εMin εMax lam t ω := by
        ext i; exact Fin.snoc_castSucc _ _ i
      have hsnoc_last : stochHist R α γ εMin εMax lam (t + 1) ω ⟨t, Nat.lt_succ_self t⟩ =
          epsGreedySelect (ω t).1 (ω t).2 (epsSchedule εMin εMax lam (t / (L + 1) + 1))
            (stepQOfStepList R α γ t (stochHist R α γ εMin εMax lam t ω))
            ⟨t % (L + 1), Nat.mod_lt t (Nat.succ_pos L)⟩ := Fin.snoc_last _ _
      let n := t / (L + 1); let r := t % (L + 1)
      have hr_lt : r < L + 1 := Nat.mod_lt t (Nat.succ_pos L)
      have ht_eq : n * (L + 1) + r = t := by
        rw [mul_comm]; exact Nat.div_add_mod t (L + 1)
      have hact_eq : alg1StochasticAct (L + 1) ω (n + 1) (epsSchedule εMin εMax lam (n + 1))
          r ⟨r, hr_lt⟩ (alg1FinPreQ R α γ εMin εMax lam (alg1StochasticAct (L + 1) ω) n
            ⟨r, hr_lt⟩) =
          stochHist R α γ εMin εMax lam (t + 1) ω ⟨t, Nat.lt_succ_self t⟩ := by
        rw [hsnoc_last, ih]; simp only [alg1StochasticAct, Nat.add_sub_cancel, n, r, ht_eq]
      have hstep : stepQOfStepList R α γ (t + 1) (stochHist R α γ εMin εMax lam (t + 1) ω) =
          finEpisodeStepQ R α γ
            (alg1StochasticAct (L + 1) ω (n + 1) (epsSchedule εMin εMax lam (n + 1))) (r + 1)
            (alg1Train (finEpisodeEnv R) α γ εMin εMax lam
              (alg1StochasticAct (L + 1) ω) (L + 1) n) := by
        simp only [stepQOfStepList, hsnoc_init, ih, ← hact_eq,
          finEpisodeStepQ_succ_of_lt R α γ _ hr_lt, alg1FinPreQ, n, r]
      rw [hstep]
      by_cases hrL : r + 1 < L + 1
      · have hdm := div_mod_block (L := L) n ⟨r + 1, hrL⟩
        have ht1 : t + 1 = n * (L + 1) + (r + 1) := by omega
        simp only [alg1FinPreQ, ht1, hdm.1, hdm.2]
      · have hr_eq : r = L := by omega
        have hdm := div_mod_block (L := L) (n + 1) ⟨0, Nat.succ_pos L⟩
        have ht1 : t + 1 = (n + 1) * (L + 1) + 0 := by nlinarith
        simp only [alg1FinPreQ, ht1, hdm.1, hdm.2, finEpisodeStepQ_zero, alg1Train_succ,
          alg1Episode_finEpisodeEnv_eq_stepQ, hr_eq]

private lemma alg1StochasticEpAct_coupling_eq (ω : ℕ → ℝ × A) :
    (∀ n, alg1Train (finEpisodeEnv R) α γ εMin εMax lam
        (fun m _ _ s _ ↦ alg1StochasticEpAct R α γ εMin εMax lam (m - 1) s ω) (L + 1) n =
      alg1Train (finEpisodeEnv R) α γ εMin εMax lam (alg1StochasticAct (L + 1) ω) (L + 1) n) ∧
    (∀ n (k : Fin (L + 1)),
      alg1FinPreQ R α γ εMin εMax lam
          (fun m _ _ s _ ↦ alg1StochasticEpAct R α γ εMin εMax lam (m - 1) s ω) n k =
        alg1FinPreQ R α γ εMin εMax lam (alg1StochasticAct (L + 1) ω) n k) := by
  have hstep_eq : ∀ n (k : ℕ) (hk : k ≤ L + 1),
      alg1Train (finEpisodeEnv R) α γ εMin εMax lam
          (fun m _ _ s _ ↦ alg1StochasticEpAct R α γ εMin εMax lam (m - 1) s ω) (L + 1) n =
        alg1Train (finEpisodeEnv R) α γ εMin εMax lam (alg1StochasticAct (L + 1) ω) (L + 1) n →
      finEpisodeStepQ R α γ (fun _ s _ ↦ alg1StochasticEpAct R α γ εMin εMax lam n s ω) k
          (alg1Train (finEpisodeEnv R) α γ εMin εMax lam
            (fun m _ _ s _ ↦ alg1StochasticEpAct R α γ εMin εMax lam (m - 1) s ω) (L + 1) n) =
        finEpisodeStepQ R α γ
          (alg1StochasticAct (L + 1) ω (n + 1) (epsSchedule εMin εMax lam (n + 1))) k
          (alg1Train (finEpisodeEnv R) α γ εMin εMax lam
            (alg1StochasticAct (L + 1) ω) (L + 1) n) := by
    intro n k hk htr
    induction k with
    | zero => simpa only [finEpisodeStepQ_zero] using htr
    | succ k ih =>
        have hk' : k < L + 1 := Nat.lt_of_succ_le hk
        rw [finEpisodeStepQ_succ_of_lt R α γ _ hk', finEpisodeStepQ_succ_of_lt R α γ _ hk',
          ih (Nat.le_of_lt hk')]; rfl
  have htrain : ∀ n, alg1Train (finEpisodeEnv R) α γ εMin εMax lam
      (fun m _ _ s _ ↦ alg1StochasticEpAct R α γ εMin εMax lam (m - 1) s ω) (L + 1) n =
      alg1Train (finEpisodeEnv R) α γ εMin εMax lam (alg1StochasticAct (L + 1) ω) (L + 1) n :=
    fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih =>
          rw [alg1Train_succ, alg1Train_succ, alg1Episode_finEpisodeEnv_eq_stepQ,
            alg1Episode_finEpisodeEnv_eq_stepQ]
          simpa only [Nat.add_sub_cancel] using hstep_eq n (L + 1) le_rfl ih
  exact ⟨htrain, fun n k ↦ by
    simpa only [alg1FinPreQ, Nat.add_sub_cancel] using
      hstep_eq n k.val (Nat.le_of_lt k.isLt) (htrain n)⟩

private lemma measurable_stochHist [MeasurableSpace A] [DiscreteMeasurableSpace A] :
    ∀ t : ℕ, Measurable[alg1Filtration A t, inferInstance]
      (stochHist R α γ εMin εMax lam t) := by
  intro t
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
      have hih : Measurable[alg1Filtration A (t + 1), inferInstance]
          (stochHist R α γ εMin εMax lam t) :=
        ih.mono ((alg1Filtration A).mono (Nat.le_succ t)) le_rfl
      have hcoord : Measurable[alg1Filtration A (t + 1), inferInstance]
          (fun ω : ℕ → ℝ × A ↦ ω t) :=
        (measurable_pi_apply (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1))).comp
          (Measurable.of_comap_le (f := fun (ω : ℕ → ℝ × A) (i : Fin (t + 1)) ↦ ω i) le_rfl)
      have hF : Measurable (fun p : (ℝ × A) × (Fin t → A) ↦
          epsGreedySelect p.1.1 p.1.2 (epsSchedule εMin εMax lam (t / (L + 1) + 1))
            (stepQOfStepList R α γ t p.2) ⟨t % (L + 1), Nat.mod_lt t (Nat.succ_pos L)⟩) := by
        intro s _
        have hpre : (fun p : (ℝ × A) × (Fin t → A) ↦
            epsGreedySelect p.1.1 p.1.2 (epsSchedule εMin εMax lam (t / (L + 1) + 1))
              (stepQOfStepList R α γ t p.2) ⟨t % (L + 1), Nat.mod_lt t (Nat.succ_pos L)⟩) ⁻¹' s =
            ⋃ h : Fin t → A, ((fun q : ℝ × A ↦ epsGreedySelect q.1 q.2
              (epsSchedule εMin εMax lam (t / (L + 1) + 1))
              (stepQOfStepList R α γ t h) ⟨t % (L + 1), Nat.mod_lt t (Nat.succ_pos L)⟩) ⁻¹' s)
              ×ˢ {h} := by ext ⟨q, h⟩; simp
        rw [hpre]
        exact MeasurableSet.iUnion fun h ↦
          ((measurable_epsGreedySelect _ _ _) MeasurableSet.of_discrete).prod
            MeasurableSet.of_discrete
      refine (@measurable_pi_iff (ℕ → ℝ × A) (Fin (t + 1)) (fun _ ↦ A)
          (alg1Filtration A (t + 1)) (fun _ ↦ inferInstance) _).mpr fun i ↦
          Fin.lastCases ?_ (fun j ↦ ?_) i
      · convert hF.comp (hcoord.prodMk hih) using 1
        ext ω; exact Fin.snoc_last _ _
      · convert (measurable_pi_apply (X := fun _ : Fin t ↦ A) j).comp hih using 1
        ext ω; exact Fin.snoc_castSucc _ _ j

/-- Canonical measurability of `alg1StochasticEpAct` with respect to `alg1Filtration A`. -/
theorem measurableSet_alg1StochasticEpAct [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (n : ℕ) (k : Fin (L + 1)) (a : A) :
    MeasurableSet[alg1Filtration A (n * (L + 1) + k.val + 1)]
      {ω | alg1StochasticEpAct R α γ εMin εMax lam n k ω = a} := by
  let t := n * (L + 1) + k.val
  have hdm := div_mod_block (L := L) n k
  have hk_eq : (⟨t % (L + 1), Nat.mod_lt t (Nat.succ_pos L)⟩ : Fin (L + 1)) = k := Fin.ext hdm.2
  have hset : {ω | alg1StochasticEpAct R α γ εMin εMax lam n k ω = a} =
      (fun ω ↦ stochHist R α γ εMin εMax lam (t + 1) ω ⟨t, Nat.lt_succ_self t⟩) ⁻¹' {a} := by
    ext ω
    have hQ := stepQOfStepList_stochHist_eq R α γ εMin εMax lam ω t
    have hlast : stochHist R α γ εMin εMax lam (t + 1) ω ⟨t, Nat.lt_succ_self t⟩ =
        epsGreedySelect (ω t).1 (ω t).2 (epsSchedule εMin εMax lam (t / (L + 1) + 1))
          (stepQOfStepList R α γ t (stochHist R α γ εMin εMax lam t ω))
          ⟨t % (L + 1), Nat.mod_lt t (Nat.succ_pos L)⟩ := Fin.snoc_last _ _
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, hlast, hQ,
      alg1StochasticEpAct, alg1StochasticAct, Nat.add_sub_cancel, hk_eq]
    rw [show t / (L + 1) = n from hdm.1]
  rw [hset]
  exact ((measurable_pi_apply (X := fun _ : Fin (t + 1) ↦ A) ⟨t, Nat.lt_succ_self t⟩).comp
    (measurable_stochHist R α γ εMin εMax lam (t + 1))) (measurableSet_singleton a)

/-- Non-vacuity and canonical satisfaction theorem: on `(ℕ → ℝ × A, alg1SampleMeasure A)` with
`alg1Filtration A`, `alg1StochasticEpAct` satisfies the exact conditional `epsGreedyPMF` law
required by `ae_tendsto_alg1Train_finEpisodeEnv_of_condLaw_epsGreedyPMF`. -/
theorem condExp_indicator_alg1StochasticAct_eq_epsGreedyPMF [MeasurableSpace A]
    [DiscreteMeasurableSpace A] {α γ εMin εMax lam : ℝ}
    (hεMin : 0 < εMin) (hε : εMin ≤ εMax) (hεMax : εMax ≤ 1) (hlam : 0 ≤ lam)
    (n : ℕ) (k : Fin (L + 1)) (a : A) :
    (alg1SampleMeasure A)[{ω | alg1StochasticEpAct R α γ εMin εMax lam n k ω = a}.indicator
        (1 : (ℕ → ℝ × A) → ℝ) | alg1Filtration A (n * (L + 1) + k.val)] =ᵐ[alg1SampleMeasure A]
      fun ω ↦ (epsGreedyPMF (epsSchedule εMin εMax lam (n + 1))
        (hεMin.le.trans (epsSchedule_mem_Icc hε hlam (n + 1)).1)
        ((epsSchedule_mem_Icc hε hlam (n + 1)).2.trans hεMax)
        (alg1FinPreQ R α γ εMin εMax lam
          (fun m _ _ s _ ↦ alg1StochasticEpAct R α γ εMin εMax lam (m -
            1) s ω) n k) k a).toReal := by
  let μ := alg1SampleMeasure A; let t := n * (L + 1) + k.val
  let eps := epsSchedule εMin εMax lam (n + 1)
  have hε₀ : 0 ≤ eps := hεMin.le.trans (epsSchedule_mem_Icc hε hlam (n + 1)).1
  have hε₁ : eps ≤ 1 := (epsSchedule_mem_Icc hε hlam (n + 1)).2.trans hεMax
  have hdm := div_mod_block (L := L) n k
  have hk_eq : (⟨t % (L + 1), Nat.mod_lt t (Nat.succ_pos L)⟩ : Fin (L + 1)) = k := Fin.ext hdm.2
  let f : (ℕ → ℝ × A) → ℝ :=
    {ω | alg1StochasticEpAct R α γ εMin εMax lam n k ω = a}.indicator 1
  let g : (ℕ → ℝ × A) → ℝ := fun ω ↦
    (epsGreedyPMF eps hε₀ hε₁
      (stepQOfStepList R α γ t (stochHist R α γ εMin εMax lam t ω)) k a).toReal
  have hg_eq : ∀ ω, g ω = (epsGreedyPMF eps hε₀ hε₁ (alg1FinPreQ R α γ εMin εMax lam
      (fun m _ _ s _ ↦ alg1StochasticEpAct R α γ εMin εMax lam (m - 1) s ω) n k) k a).toReal :=
    fun ω ↦ by
      have h1 := stepQOfStepList_stochHist_eq R α γ εMin εMax lam ω t
      have h2 := (alg1StochasticEpAct_coupling_eq R α γ εMin εMax lam ω).2 n k
      simp only [g, h1, h2, hk_eq]; rw [show t / (L + 1) = n from hdm.1]
  suffices h : g =ᵐ[μ] μ[f | alg1Filtration A t] by
    filter_upwards [h] with ω hω; exact hω.symm.trans (hg_eq ω)
  have hf_int : Integrable f μ := (integrable_const (1 : ℝ)).indicator
    ((alg1Filtration A).le (t + 1) _ (measurableSet_alg1StochasticEpAct R α γ εMin εMax lam n k a))
  have hg_sm : StronglyMeasurable[alg1Filtration A t] g :=
    ((measurable_of_finite (fun h : Fin t → A ↦
      (epsGreedyPMF eps hε₀ hε₁ (stepQOfStepList R α γ t h) k a).toReal)).comp
      (measurable_stochHist R α γ εMin εMax lam t)).stronglyMeasurable
  have hg_int : Integrable g μ := Integrable.of_bound
    (hg_sm.mono ((alg1Filtration A).le t)).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ a))
  refine ae_eq_condExp_of_forall_setIntegral_eq ((alg1Filtration A).le t) hf_int
    (fun s _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_) hg_sm.aestronglyMeasurable
  let P : (Fin t → A) → Set (ℕ → ℝ × A) := fun h ↦ s ∩ {ω | stochHist R α γ εMin εMax lam t ω = h}
  have hP_m : ∀ h, MeasurableSet[alg1Filtration A t] (P h) := fun h ↦
    hs.inter ((measurable_stochHist R α γ εMin εMax lam t) (measurableSet_singleton h))
  have hP_m0 : ∀ h, MeasurableSet (P h) := fun h ↦ (alg1Filtration A).le t _ (hP_m h)
  have hP_disj : Pairwise fun h₁ h₂ ↦ Disjoint (P h₁) (P h₂) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun _ hω₁ hω₂ ↦ hne (hω₁.2.symm.trans hω₂.2)
  have hs_eq : s = ⋃ h : Fin t → A, P h := by ext ω; simp [P]
  rw [hs_eq, integral_iUnion_fintype hP_m0 hP_disj (fun _ ↦ hg_int.integrableOn),
    integral_iUnion_fintype hP_m0 hP_disj (fun _ ↦ hf_int.integrableOn)]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  let Qh := stepQOfStepList R α γ t h
  let Th : Set (ℝ × A) := (fun p : ℝ × A ↦ epsGreedySelect p.1 p.2 eps Qh k) ⁻¹' {a}
  have hTh_m : MeasurableSet Th := (measurable_epsGreedySelect eps Qh k) (measurableSet_singleton a)
  obtain ⟨S, hSm, hS_eq⟩ := hP_m h
  have hind : μ (P h ∩ (fun ω : ℕ → ℝ × A ↦ ω t) ⁻¹' Th) =
      μ (P h) * μ ((fun ω : ℕ → ℝ × A ↦ ω t) ⁻¹' Th) := by
    rw [← hS_eq]
    exact (indepFun_prefix_coord (A := A) t).measure_inter_preimage_eq_mul S Th hSm hTh_m
  have hB_meas : μ ((fun ω : ℕ → ℝ × A ↦ ω t) ⁻¹' Th) = epsGreedyPMF eps hε₀ hε₁ Qh k a := by
    change (alg1SampleMeasure A) ((fun ω : ℕ → ℝ × A ↦ ω t) ⁻¹' Th) = _
    rw [← Measure.map_apply (measurable_pi_apply t) hTh_m, alg1SampleMeasure,
      Measure.infinitePi_map_eval, ← Measure.map_apply (measurable_epsGreedySelect eps Qh k)
        (measurableSet_singleton a),
      map_epsGreedySelect_stepNoiseMeasure hε₀ hε₁ Qh k,
      PMF.toMeasure_apply_singleton _ a (measurableSet_singleton a)]
  have hg_piece : ∫ ω in P h, g ω ∂μ =
      (μ (P h)).toReal * (epsGreedyPMF eps hε₀ hε₁ Qh k a).toReal := by
    have hcongr : Set.EqOn g (fun _ ↦ (epsGreedyPMF eps hε₀ hε₁ Qh k a).toReal) (P h) :=
      fun ω hω ↦ by have hwh : stochHist R α γ εMin εMax lam t ω = h := hω.2; simp only [g, Qh, hwh]
    rw [setIntegral_congr_fun (hP_m0 h) hcongr, setIntegral_const, smul_eq_mul]; rfl
  have hf_piece : ∫ ω in P h, f ω ∂μ =
      (μ (P h ∩ (fun ω : ℕ → ℝ × A ↦ ω t) ⁻¹' Th)).toReal := by
    let B : Set (ℕ → ℝ × A) := (fun ω : ℕ → ℝ × A ↦ ω t) ⁻¹' Th
    have hBm : MeasurableSet B := (measurable_pi_apply t) hTh_m
    have hcongr : Set.EqOn f (B.indicator (fun _ ↦ (1 : ℝ))) (P h) := by
      intro ω hω
      have hwh : stochHist R α γ εMin εMax lam t ω = h := hω.2
      have h1 := stepQOfStepList_stochHist_eq R α γ εMin εMax lam ω t
      have hQ : alg1FinPreQ R α γ εMin εMax lam (alg1StochasticAct (L + 1) ω) n k = Qh := by
        have ht_div : t / (L + 1) = n := hdm.1
        have hfin : (⟨t % (L + 1), Nat.mod_lt t (Nat.succ_pos L)⟩ : Fin (L + 1)) = k := hk_eq
        rw [← ht_div, ← hfin]
        exact h1.symm.trans (congrArg (stepQOfStepList R α γ t) hwh)
      have hact : alg1StochasticEpAct R α γ εMin εMax lam n k ω =
          epsGreedySelect (ω t).1 (ω t).2 eps Qh k := by
        simp only [alg1StochasticEpAct, alg1StochasticAct, Nat.add_sub_cancel, eps, hQ, t]
      simp only [f, B, Th, Set.indicator_apply, Set.mem_ofPred_eq, hact, Pi.one_apply]
      split_ifs with hc <;> simp_all
    rw [setIntegral_congr_fun (hP_m0 h) hcongr, setIntegral_indicator hBm,
      setIntegral_const (1 : ℝ), smul_eq_mul, mul_one, Measure.real_def, Set.inter_comm]
  rw [hg_piece, hf_piece, hind, hB_meas, ENNReal.toReal_mul]

end CanonicalCondLaw
end GeneralFilteredConvergence

/-! ### 5. General Stochastic-Transition Asynchronous Q-Learning -/

section GeneralStochasticMDP

open PaperLib

/-- The optimal action-value function `ProbabilityTheory.mdpOptQValue` of a general finite MDP
with stochastic transition kernel `P : S → A → PMF S` and reward `R : S → A → ℝ` coincides with
`optQValue`. -/
theorem mdpOptQValue_eq_optQValue {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (R : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ProbabilityTheory.mdpOptQValue P R hγ₀ hγ₁ = optQValue P R hγ₀ hγ₁ := by
  refine optQValue_unique P R hγ₀ hγ₁ ?_
  ext sa
  rw [qBellmanOp_def,
    ← ProbabilityTheory.mdpQBellmanOp_apply P R γ
      (ProbabilityTheory.mdpOptQValue P R hγ₀ hγ₁) sa,
    ProbabilityTheory.mdpQBellmanOp_mdpOptQValue P R hγ₀ hγ₁]

/-- Almost-sure convergence of asynchronous tabular Watkins Q-learning to `optQValue` on a
general filtered probability space for any discounted finite MDP with stochastic transitions
`P : S → A → PMF S` and rewards `r : S → A → ℝ` under Robbins–Monro learning rates. -/
theorem ae_tendsto_watkins_optQValue
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ}
    {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {Q : ℕ → Ω → S × A → ℝ} {α : ℕ → Ω → S × A → ℝ}
    {nextState : ℕ → S → A → Ω → S} {rewardSample : ℕ → S → A → Ω → ℝ}
    (hQ_meas : StronglyAdapted ℱ Q) (hα_meas : StronglyAdapted ℱ α)
    (hS'_meas : ∀ n s a, Measurable[ℱ (n + 1)] (nextState n s a))
    (hR_meas : ∀ n s a, StronglyMeasurable[ℱ (n + 1)] (rewardSample n s a))
    (hQ_upd : ∀ n ω (sa : S × A),
      Q (n + 1) ω sa = (1 - α n ω sa) * Q n ω sa +
        α n ω sa * (rewardSample n sa.1 sa.2 ω +
          γ * Finset.univ.sup' Finset.univ_nonempty
            (fun a' ↦ Q n ω (nextState n sa.1 sa.2 ω, a'))))
    (hα₀ : ∀ n ω sa, 0 ≤ α n ω sa) (hα₁ : ∀ n ω sa, α n ω sa ≤ 1)
    {Q_max R_max : ℝ} (hQ₀ : ∀ ω sa, |Q 0 ω sa| ≤ Q_max)
    (hR_bdd : ∀ n s a ω, |rewardSample n s a ω| ≤ R_max)
    (hR_mean : ∀ n s a, μ[rewardSample n s a | ℱ n] =ᵐ[μ] fun _ ↦ r s a)
    (hP_law : ∀ n s a s',
      μ[Set.indicator {ω | nextState n s a ω = s'} (fun _ ↦ (1 : ℝ)) | ℱ n] =ᵐ[μ]
        fun _ ↦ (P s a s').toReal)
    (hα_ns : ∀ sa, ∀ᵐ ω ∂μ, ¬ Summable (fun n ↦ α n ω sa))
    (hα_sq : ∀ sa, ∀ᵐ ω ∂μ, Summable (fun n ↦ α n ω sa ^ 2)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Q n ω) atTop (𝓝 (optQValue P r hγ₀ hγ₁)) := by
  filter_upwards [ProbabilityTheory.watkins_qLearning_ae_tendsto P r hγ₀ hγ₁ hQ_meas hα_meas
    hS'_meas hR_meas hQ_upd hα₀ hα₁ hQ₀ hR_bdd hR_mean hP_law hα_ns hα_sq] with ω hω
  rwa [mdpOptQValue_eq_optQValue P r hγ₀ hγ₁] at hω

end GeneralStochasticMDP

end Papers.arxiv_2602_03526
