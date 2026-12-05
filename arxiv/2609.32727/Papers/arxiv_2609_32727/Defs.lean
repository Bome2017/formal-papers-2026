module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenyu Lu, Zijun Chen, Nian Si,
   "Distributionally Robust Average-Reward Reinforcement Learning: Finite-Sample Guarantees
   under Weak Communication", arXiv:2609.32727 (v1), https://arxiv.org/abs/2609.32727v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import PaperLib.Probability.MarkovChain.Unichain
public import PaperLib.Probability.ProbabilityMassFunction.SimplexRounding

/-!
# Core Definitions for Distributionally Robust Average-Reward MDPs

This module formalizes the foundational objects, policies, communication conditions, long-run
robust gain criteria, divergences, distances, and SA- and S-rectangular uncertainty sets from
Sections 2 and 3.1 of Chenyu Lu, Zijun Chen, and Nian Si, *Distributionally Robust Average-Reward
Reinforcement Learning: Finite-Sample Guarantees under Weak Communication* (`arXiv:2609.32727v1`):

- Finite expectations `expect` (`p[f]`) and span seminorm `spanNorm` (`Span(v)`).
- Controlled transition kernels `IsTransitionKernel`, bounded rewards `IsRewardBounded`, and
  minimum positive nominal support `minSupport` (`p_∧`, Definition `\ref{def:minimum-support}`).
- Stationary deterministic (`detPolicy`), stationary randomized (`IsStationaryPolicy`), and
  history-dependent (`IsHistoryPolicy`) policy classes, induced stochastic matrices and Markov
  kernels (`inducedMatrix`), nominal weak communication (`IsWeaklyCommunicating`,
  Definition `\ref{def:weakly-communicating-mdp}`), and adversarial weak communication
  (`IsAdversaryWeaklyCommunicating`, Definition `\ref{def:adversary-weakly-communicating}`).
- History-dependent trajectories `trajProb`, admissible adaptive kernel sequences
  `IsAdmissibleKernelSeq`, finite-horizon average expected rewards `expectedAvgReward`, and
  robust average-reward gains `policyRobustGain` (`g_δ^π`) and `optimalRobustGain` (`g_δ^*`).
- Discrete Kullback–Leibler (`klDivDist`), `f_k`-divergence (`fkGen`, `fkDivDist`), total
  variation (`ProbabilityTheory.finTvDist`), and `ℓ`-Wasserstein (`wassersteinDist`) uncertainty
  measures, together with SA- and S-rectangular uncertainty sets (`klSASet`, `klSSet`, `fkSASet`,
  `fkSSet`, `tvSASet`, `tvSSet`, `wassersteinSASet`, `wassersteinSSet`) and Assumptions 1 and 2
  (`IsDivergenceUncertainty`, `IsMetricUncertainty`).

## Main declarations

- `Papers.arxiv_2609_32727.expect`, `Papers.arxiv_2609_32727.spanNorm`
- `Papers.arxiv_2609_32727.IsTransitionKernel`, `Papers.arxiv_2609_32727.IsRewardBounded`,
  `Papers.arxiv_2609_32727.minSupport`
- `Papers.arxiv_2609_32727.IsStationaryPolicy`, `Papers.arxiv_2609_32727.detPolicy`,
  `Papers.arxiv_2609_32727.inducedMatrix`, `Papers.arxiv_2609_32727.IsWeaklyCommunicating`,
  `Papers.arxiv_2609_32727.IsAdversaryWeaklyCommunicating`
- `Papers.arxiv_2609_32727.History`, `Papers.arxiv_2609_32727.IsHistoryPolicy`,
  `Papers.arxiv_2609_32727.IsAdmissibleKernelSeq`, `Papers.arxiv_2609_32727.trajProb`,
  `Papers.arxiv_2609_32727.expectedAvgReward`, `Papers.arxiv_2609_32727.policyRobustGain`,
  `Papers.arxiv_2609_32727.optimalRobustGain`
- `Papers.arxiv_2609_32727.AbsCont`, `Papers.arxiv_2609_32727.klDivDist`,
  `Papers.arxiv_2609_32727.fkGen`, `Papers.arxiv_2609_32727.fkDivDist`,
  `Papers.arxiv_2609_32727.wassersteinDist`
- `Papers.arxiv_2609_32727.saLift`, `Papers.arxiv_2609_32727.klLocalSet`,
  `Papers.arxiv_2609_32727.fkLocalSet`, `Papers.arxiv_2609_32727.tvLocalSet`,
  `Papers.arxiv_2609_32727.wassersteinLocalSet`, `Papers.arxiv_2609_32727.klSASet`,
  `Papers.arxiv_2609_32727.klSSet`, `Papers.arxiv_2609_32727.fkSASet`,
  `Papers.arxiv_2609_32727.fkSSet`, `Papers.arxiv_2609_32727.tvSASet`,
  `Papers.arxiv_2609_32727.tvSSet`, `Papers.arxiv_2609_32727.wassersteinSASet`,
  `Papers.arxiv_2609_32727.wassersteinSSet`,
  `Papers.arxiv_2609_32727.IsDivergenceUncertainty`,
  `Papers.arxiv_2609_32727.IsMetricUncertainty`

## Source correspondence

- `sections/PreliminariesAndProblemFormulation.tex` (`arXiv:2609.32727v1`):
  - `\label{def:weakly-communicating-mdp}`: `IsWeaklyCommunicating`.
  - SA-rectangularity (lines 68–80) and `\label{defn:s_rectangularity}` (lines 84–95): `saLift`,
    `klSASet`, `klSSet`, `fkSASet`, `fkSSet`, `tvSASet`, `tvSSet`, `wassersteinSASet`,
    `wassersteinSSet`.
  - Long-run robust gain (lines 113–130): `policyRobustGain`, `stationaryRobustGain`,
    `detRobustGain`, `optimalRobustGain`.
- `sections/SRectangularAndSARectangularDR_AMDP.tex` (`arXiv:2609.32727v1`):
  - `\label{def:minimum-support}` (`\eqref{eq:minimum-support}`): `minSupport`.
  - `\label{ass:divergence-uncertainty}`: `IsDivergenceUncertainty`, `kl_radius_iff_log`.
  - `\label{ass:metric-uncertainty}`: `IsMetricUncertainty`.
- `appendices/BasicProperties.tex` (`arXiv:2609.32727v1`, lines 16–21):
  - `\label{def:adversary-weakly-communicating}`: `IsAdversaryWeaklyCommunicating`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2609_32727

/-! ### 1. Finite Expectations and Span Seminorm -/

section ExpectAndSpan

variable {X S : Type*}

/-- Finite linear pairing `p[f] := ∑ x, p(x) f(x)` (`BasicProperties.tex`, line 14). -/
def expect [Fintype X] (p f : X → ℝ) : ℝ :=
  ∑ x : X, p x * f x

lemma expect_def [Fintype X] (p f : X → ℝ) : expect p f = ∑ x : X, p x * f x :=
  rfl

@[simp]
lemma expect_zero_right [Fintype X] (p : X → ℝ) : expect p 0 = 0 := by
  simp [expect]

lemma expect_const [Fintype X] {p : X → ℝ} (hp : IsProbDist p) (c : ℝ) :
    expect p (Function.const X c) = c := by
  simp [expect, ← Finset.sum_mul, hp.sum_eq_one]

lemma expect_add [Fintype X] (p f g : X → ℝ) :
    expect p (f + g) = expect p f + expect p g := by
  simp [expect, mul_add, Finset.sum_add_distrib]

lemma expect_sub [Fintype X] (p f g : X → ℝ) :
    expect p (f - g) = expect p f - expect p g := by
  simp [expect, mul_sub, Finset.sum_sub_distrib]

lemma expect_smul [Fintype X] (p : X → ℝ) (c : ℝ) (f : X → ℝ) :
    expect p (c • f) = c * expect p f := by
  simp only [expect, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

lemma expect_mono [Fintype X] {p f g : X → ℝ} (hp : ∀ x, 0 ≤ p x) (hfg : f ≤ g) :
    expect p f ≤ expect p g :=
  Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hfg x) (hp x)

lemma inf_le_expect_of_isProbDist [Fintype X] [Nonempty X] {p : X → ℝ} (hp : IsProbDist p)
    (f : X → ℝ) : Finset.univ.inf' Finset.univ_nonempty f ≤ expect p f := by
  have hle : Function.const X (Finset.univ.inf' Finset.univ_nonempty f) ≤ f := fun x ↦
    Finset.inf'_le f (Finset.mem_univ x)
  simpa [expect_const hp] using expect_mono hp.nonneg hle

lemma expect_le_sup_of_isProbDist [Fintype X] [Nonempty X] {p : X → ℝ} (hp : IsProbDist p)
    (f : X → ℝ) : expect p f ≤ Finset.univ.sup' Finset.univ_nonempty f := by
  have hle : f ≤ Function.const X (Finset.univ.sup' Finset.univ_nonempty f) := fun x ↦
    Finset.le_sup' f (Finset.mem_univ x)
  simpa [expect_const hp] using expect_mono hp.nonneg hle

lemma abs_expect_le_norm [Fintype X] {p : X → ℝ} (hp : IsProbDist p) (f : X → ℝ) :
    |expect p f| ≤ ‖f‖ := by
  calc
    |expect p f| ≤ ∑ x : X, |p x * f x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : X, p x * |f x| := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (hp.nonneg x)]
    _ ≤ ∑ x : X, p x * ‖f‖ :=
      Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (norm_le_pi_norm f x) (hp.nonneg x)
    _ = ‖f‖ := by rw [← Finset.sum_mul, hp.sum_eq_one, one_mul]

/-- Span seminorm `Span(v) := max_{s ∈ S} v(s) - min_{s ∈ S} v(s)` on a nonempty finite state space
(`PreliminariesAndProblemFormulation.tex`, line 145). -/
def spanNorm [Fintype S] [Nonempty S] (v : S → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty v - Finset.univ.inf' Finset.univ_nonempty v

lemma spanNorm_def [Fintype S] [Nonempty S] (v : S → ℝ) :
    spanNorm v =
      Finset.univ.sup' Finset.univ_nonempty v - Finset.univ.inf' Finset.univ_nonempty v :=
  rfl

lemma sub_le_spanNorm [Fintype S] [Nonempty S] (v : S → ℝ) (s s' : S) :
    v s - v s' ≤ spanNorm v := by
  have hsup : v s ≤ Finset.univ.sup' Finset.univ_nonempty v :=
    Finset.le_sup' v (Finset.mem_univ s)
  have hinf : Finset.univ.inf' Finset.univ_nonempty v ≤ v s' :=
    Finset.inf'_le v (Finset.mem_univ s')
  linarith [spanNorm_def v]

lemma spanNorm_nonneg [Fintype S] [Nonempty S] (v : S → ℝ) : 0 ≤ spanNorm v := by
  obtain ⟨s⟩ := ‹Nonempty S›
  simpa using sub_le_spanNorm v s s

lemma spanNorm_le_iff [Fintype S] [Nonempty S] {v : S → ℝ} {B : ℝ} :
    spanNorm v ≤ B ↔ ∀ s s' : S, v s - v s' ≤ B := by
  refine ⟨fun h s s' ↦ (sub_le_spanNorm v s s').trans h, fun h ↦ ?_⟩
  obtain ⟨s_max, -, hs_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v
  obtain ⟨s_min, -, hs_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty v
  rw [spanNorm_def, hs_max, hs_min]
  exact h s_max s_min

@[simp]
lemma spanNorm_const [Fintype S] [Nonempty S] (c : ℝ) : spanNorm (Function.const S c) = 0 := by
  apply le_antisymm
  · rw [spanNorm_le_iff]
    intro _ _
    simp
  · exact spanNorm_nonneg _

@[simp]
lemma spanNorm_zero [Fintype S] [Nonempty S] : spanNorm (0 : S → ℝ) = 0 := by
  change spanNorm (Function.const S 0) = 0
  exact spanNorm_const 0

@[simp]
lemma spanNorm_add_const [Fintype S] [Nonempty S] (v : S → ℝ) (c : ℝ) :
    spanNorm (v + Function.const S c) = spanNorm v := by
  apply le_antisymm
  · rw [spanNorm_le_iff]
    intro s s'
    simpa using sub_le_spanNorm v s s'
  · rw [spanNorm_le_iff]
    intro s s'
    have := sub_le_spanNorm (v + Function.const S c) s s'
    simpa using this

lemma spanNorm_smul_of_nonneg [Fintype S] [Nonempty S] {c : ℝ} (hc : 0 ≤ c) (v : S → ℝ) :
    spanNorm (c • v) = c * spanNorm v := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simp
  · apply le_antisymm
    · rw [spanNorm_le_iff]
      intro s s'
      calc
        c * v s - c * v s' = c * (v s - v s') := by ring
        _ ≤ c * spanNorm v := mul_le_mul_of_nonneg_left (sub_le_spanNorm v s s') hc
    · have hle : ∀ s s', v s - v s' ≤ spanNorm (c • v) / c := fun s s' ↦ by
        rw [le_div_iff₀ hpos]
        have h1 := sub_le_spanNorm (c • v) s s'
        simp only [Pi.smul_apply, smul_eq_mul] at h1
        linarith
      have h2 := (le_div_iff₀ hpos).mp (spanNorm_le_iff.mpr hle)
      linarith

lemma spanNorm_add_le [Fintype S] [Nonempty S] (u v : S → ℝ) :
    spanNorm (u + v) ≤ spanNorm u + spanNorm v := by
  rw [spanNorm_le_iff]
  intro s s'
  have hu := sub_le_spanNorm u s s'
  have hv := sub_le_spanNorm v s s'
  simp only [Pi.add_apply]
  linarith

lemma spanNorm_le_two_mul_norm [Fintype S] [Nonempty S] (v : S → ℝ) :
    spanNorm v ≤ 2 * ‖v‖ := by
  rw [spanNorm_le_iff]
  intro s s'
  have hs : v s ≤ ‖v‖ := (le_abs_self _).trans (norm_le_pi_norm v s)
  have hs' : -‖v‖ ≤ v s' := neg_le.mp ((neg_le_abs _).trans (norm_le_pi_norm v s'))
  linarith

end ExpectAndSpan

/-! ### 2. Transition Kernels, Bounded Rewards, and Minimum Support `p_∧` -/

section KernelsAndMinSupport

variable {S A : Type*}

/-- A transition kernel `P : S → A → S → ℝ` assigns a probability distribution `P s a ∈ Δ(S)` to
every state-action pair `(s, a)`. -/
def IsTransitionKernel [Fintype S] (P : S → A → S → ℝ) : Prop :=
  ∀ s a, IsProbDist (P s a)

@[simp]
lemma isTransitionKernel_iff [Fintype S] {P : S → A → S → ℝ} :
    IsTransitionKernel P ↔ ∀ s a, IsProbDist (P s a) :=
  Iff.rfl

/-- Reward boundedness `r : S × A × S → [0, 1]` (`PreliminariesAndProblemFormulation.tex`,
line 7). -/
def IsRewardBounded (r : S → A → S → ℝ) : Prop :=
  ∀ s a s', r s a s' ∈ Set.Icc (0 : ℝ) 1

@[simp]
lemma isRewardBounded_iff {r : S → A → S → ℝ} :
    IsRewardBounded r ↔ ∀ s a s', r s a s' ∈ Set.Icc (0 : ℝ) 1 :=
  Iff.rfl

lemma IsRewardBounded.nonneg {r : S → A → S → ℝ} (hr : IsRewardBounded r) (s : S) (a : A)
    (s' : S) : 0 ≤ r s a s' :=
  (hr s a s').1

lemma IsRewardBounded.le_one {r : S → A → S → ℝ} (hr : IsRewardBounded r) (s : S) (a : A)
    (s' : S) : r s a s' ≤ 1 :=
  (hr s a s').2

lemma IsRewardBounded.spanNorm_le_one [Fintype S] [Nonempty S] {r : S → A → S → ℝ}
    (hr : IsRewardBounded r) (s : S) (a : A) : spanNorm (r s a) ≤ 1 := by
  rw [spanNorm_le_iff]
  intro x y
  linarith [hr.le_one s a x, hr.nonneg s a y]

/-- Minimum positive nominal transition probability
`p_∧ := min_{(s,a,s') ∈ S × A × S} {p_{s,a}(s') : p_{s,a}(s') > 0}`
(Definition `\ref{def:minimum-support}`). -/
def minSupport (P : S → A → S → ℝ) : ℝ :=
  sInf {x : ℝ | ∃ s a s', 0 < P s a s' ∧ x = P s a s'}

lemma minSupport_def (P : S → A → S → ℝ) :
    minSupport P = sInf {x : ℝ | ∃ s a s', 0 < P s a s' ∧ x = P s a s'} :=
  rfl

lemma exists_eq_minSupport [Fintype S] [Nonempty S] [Finite A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P) :
    ∃ s a s', 0 < P s a s' ∧ P s a s' = minSupport P := by
  let S_pos : Set ℝ := {x : ℝ | ∃ s a s', 0 < P s a s' ∧ x = P s a s'}
  have hfin : S_pos.Finite := by
    refine ((Set.univ : Set (S × A × S)).image (fun q ↦ P q.1 q.2.1 q.2.2)).toFinite.subset ?_
    rintro _ ⟨s, a, s', -, rfl⟩
    exact ⟨(s, a, s'), Set.mem_univ _, rfl⟩
  have hne : S_pos.Nonempty := by
    obtain ⟨s⟩ := ‹Nonempty S›
    obtain ⟨a⟩ := ‹Nonempty A›
    obtain ⟨s', hs'⟩ := (hP s a).exists_pos
    exact ⟨P s a s', s, a, s', hs', rfl⟩
  have hmem : minSupport P ∈ S_pos := by
    rw [minSupport_def]
    exact hfin.isCompact.sInf_mem hne
  obtain ⟨s, a, s', hpos, heq⟩ := hmem
  exact ⟨s, a, s', hpos, heq.symm⟩

lemma minSupport_pos [Fintype S] [Nonempty S] [Finite A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P) : 0 < minSupport P := by
  obtain ⟨s, a, s', hpos, heq⟩ := exists_eq_minSupport hP
  exact heq ▸ hpos

lemma minSupport_le_one [Fintype S] [Nonempty S] [Finite A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P) : minSupport P ≤ 1 := by
  obtain ⟨s, a, s', -, heq⟩ := exists_eq_minSupport hP
  exact heq ▸ (hP s a).le_one s'

lemma minSupport_le_of_pos {P : S → A → S → ℝ} {s : S} {a : A} {s' : S}
    (hpos : 0 < P s a s') : minSupport P ≤ P s a s' := by
  rw [minSupport_def]
  refine csInf_le ⟨0, ?_⟩ ⟨s, a, s', hpos, rfl⟩
  rintro _ ⟨_, _, _, hp, rfl⟩
  exact hp.le

end KernelsAndMinSupport

/-! ### 3. Policies, Induced Markov Chains, and Weak Communication -/

section PoliciesAndCommunication

variable {S A : Type*}

/-- Stationary randomized policy class `Π_SR := {π : S → Δ(A)}`
(`PreliminariesAndProblemFormulation.tex`, line 10). -/
def IsStationaryPolicy [Fintype A] (π : S → A → ℝ) : Prop :=
  ∀ s, IsProbDist (π s)

@[simp]
lemma isStationaryPolicy_iff [Fintype A] {π : S → A → ℝ} :
    IsStationaryPolicy π ↔ ∀ s, IsProbDist (π s) :=
  Iff.rfl

/-- Point-mass embedding `Π_SD ↪ Π_SR` sending `d : S → A` to `a ↦ 1{a = d(s)}`. -/
def detPolicy (d : S → A) (s : S) (a : A) : ℝ :=
  ({d s} : Set A).indicator 1 a

@[simp]
lemma detPolicy_apply [DecidableEq A] (d : S → A) (s : S) (a : A) :
    detPolicy d s a = if a = d s then 1 else 0 := by
  simp [detPolicy, Set.indicator_apply]

lemma isStationaryPolicy_detPolicy [Fintype A] (d : S → A) :
    IsStationaryPolicy (detPolicy d) := fun s ↦ by
  classical
  have h : detPolicy d s = fun a ↦ if a = d s then 1 else 0 := funext (detPolicy_apply d s)
  rw [h]
  exact isProbDist_ite_eq (d s)

/-- Uniform stationary randomized policy `π_unif(a | s) = 1 / |A|`. -/
def unifPolicy [Fintype A] (S : Type*) : S → A → ℝ :=
  fun _ _ ↦ (Fintype.card A : ℝ)⁻¹

@[simp]
lemma unifPolicy_apply [Fintype A] (s : S) (a : A) :
    unifPolicy (A := A) S s a = (Fintype.card A : ℝ)⁻¹ :=
  rfl

lemma isStationaryPolicy_unifPolicy [Fintype A] [Nonempty A] :
    IsStationaryPolicy (unifPolicy (A := A) S) := fun _ ↦ by
  rw [isProbDist_iff]
  refine ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), ?_⟩
  simp [Finset.sum_const, nsmul_eq_mul]

/-- Induced state-transition matrix `P_π(s' | s) := ∑_{a ∈ A} π(a | s) p_{s,a}(s')`
(`PreliminariesAndProblemFormulation.tex`, line 10). -/
def inducedMatrix [Fintype A] (P : S → A → S → ℝ) (π : S → A → ℝ) : Matrix S S ℝ :=
  Matrix.of fun s s' ↦ ∑ a : A, π s a * P s a s'

@[simp]
lemma inducedMatrix_apply [Fintype A] (P : S → A → S → ℝ) (π : S → A → ℝ) (s s' : S) :
    inducedMatrix P π s s' = ∑ a : A, π s a * P s a s' :=
  rfl

lemma isStochasticMatrix_inducedMatrix [Fintype S] [Fintype A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) :
    IsStochasticMatrix (inducedMatrix P π) := by
  refine ⟨fun s s' ↦ Finset.sum_nonneg fun a _ ↦ mul_nonneg ((hπ s).nonneg a) ((hP s a).nonneg s'),
    fun s ↦ ?_⟩
  simp only [inducedMatrix_apply]
  rw [Finset.sum_comm]
  calc
    ∑ a : A, ∑ s' : S, π s a * P s a s'
      = ∑ a : A, π s a * ∑ s' : S, P s a s' := by
          refine Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ a : A, π s a * 1 := by
          refine Finset.sum_congr rfl fun a _ ↦ by rw [(hP s a).sum_eq_one]
    _ = 1 := by simp [(hπ s).sum_eq_one]

/-- Induced discrete Markov kernel on `(S, ⊤)` associated with a stationary policy `π`. -/
def inducedKernel [Fintype S] [Fintype A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) :
    @ProbabilityTheory.Kernel S S ⊤ ⊤ :=
  @Matrix.rowStochastic.toKernel S _ (Classical.decEq S) ⊤
    (@MeasurableSingletonClass.mk S ⊤ fun _ ↦ trivial)
    (@IsStochasticMatrix.toRowStochastic S _ (Classical.decEq S) _
      (isStochasticMatrix_inducedMatrix hP hπ))

lemma isMarkovKernel_inducedKernel [Fintype S] [Fintype A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) :
    @ProbabilityTheory.IsMarkovKernel S S ⊤ ⊤ (inducedKernel hP hπ) := by
  let ms : MeasurableSpace S := ⊤
  have hms : MeasurableSingletonClass S := @MeasurableSingletonClass.mk S ⊤ fun _ ↦ trivial
  classical
  unfold inducedKernel
  infer_instance

lemma inducedKernel_reaches_iff [Fintype S] [DecidableEq S] [Fintype A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (x y : S) :
    @ProbabilityTheory.Kernel.Reaches S ⊤ (inducedKernel hP hπ) x y ↔
      ∃ m : ℕ, 0 < ((inducedMatrix P π) ^ m) x y := by
  let ms : MeasurableSpace S := ⊤
  have hms : MeasurableSingletonClass S := @MeasurableSingletonClass.mk S ⊤ fun _ ↦ trivial
  have hdec : Classical.decEq S = ‹DecidableEq S› := Subsingleton.elim _ _
  rw [ProbabilityTheory.Kernel.reaches_def]
  refine exists_congr fun m ↦ ?_
  unfold inducedKernel
  rw [hdec, ← Matrix.rowStochastic.toKernel_pow,
    Matrix.rowStochastic.toKernel_apply_singleton,
    SubmonoidClass.coe_pow, ENNReal.coe_pos, ← NNReal.coe_pos,
    IsStochasticMatrix.coe_toRowStochastic_pow_apply (isStochasticMatrix_inducedMatrix hP hπ)]

lemma inducedKernel_communicates_iff [Fintype S] [DecidableEq S] [Fintype A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (x y : S) :
    @ProbabilityTheory.Kernel.Communicates S ⊤ (inducedKernel hP hπ) x y ↔
      (∃ m : ℕ, 0 < ((inducedMatrix P π) ^ m) x y) ∧
        (∃ n : ℕ, 0 < ((inducedMatrix P π) ^ n) y x) := by
  let ms : MeasurableSpace S := ⊤
  rw [ProbabilityTheory.Kernel.communicates_def, inducedKernel_reaches_iff,
    inducedKernel_reaches_iff]

lemma inducedKernel_isRecurrent_iff [Fintype S] [Fintype A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (x : S) :
    @ProbabilityTheory.Kernel.IsRecurrent S ⊤ (inducedKernel hP hπ)
      (isMarkovKernel_inducedKernel hP hπ) x ↔
      ∀ y : S, @ProbabilityTheory.Kernel.Reaches S ⊤ (inducedKernel hP hπ) x y →
        @ProbabilityTheory.Kernel.Reaches S ⊤ (inducedKernel hP hπ) y x := by
  classical
  let ms : MeasurableSpace S := ⊤
  have hms : MeasurableSingletonClass S := @MeasurableSingletonClass.mk S ⊤ fun _ ↦ trivial
  let κ : ProbabilityTheory.Kernel S S := inducedKernel hP hπ
  have hmk : ProbabilityTheory.IsMarkovKernel κ := isMarkovKernel_inducedKernel hP hπ
  change κ.IsRecurrent x ↔ ∀ y : S, κ.Reaches x y → κ.Reaches y x
  refine ⟨fun hx y hxy ↦ hx.reaches_of_reaches hxy, fun h ↦ ?_⟩
  let C : Set S := {y | κ.Reaches x y}
  have hxC : x ∈ C := (inducedKernel_reaches_iff hP hπ x x).mpr ⟨0, by simp⟩
  have hclosed : κ.IsClosedSet C :=
    ProbabilityTheory.Kernel.isClosedSet_iff_forall_reaches_mem.mpr fun _ hy _ hyz ↦ hy.trans hyz
  have hmeas : MeasurableSet C := trivial
  have hsub : ProbabilityTheory.IsMarkovKernel (κ.subtype hmeas) :=
    (ProbabilityTheory.Kernel.isMarkovKernel_subtype_iff_isClosedSet hmeas).mpr hclosed
  have hne : Nonempty C := ⟨⟨x, hxC⟩⟩
  obtain ⟨z, hz⟩ := ProbabilityTheory.Kernel.exists_isRecurrent (κ := κ.subtype hmeas)
  have hz' : κ.IsRecurrent z.val :=
    (ProbabilityTheory.Kernel.isRecurrent_subtype_iff κ hmeas z).mp hz
  exact hz'.of_reaches (h z.val z.property)

lemma inducedKernel_isTransient_iff [Fintype S] [DecidableEq S] [Fintype A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (x : S) :
    @ProbabilityTheory.Kernel.IsTransient S ⊤ (inducedKernel hP hπ)
      (isMarkovKernel_inducedKernel hP hπ) x ↔
      ∃ y : S, (∃ m : ℕ, 0 < ((inducedMatrix P π) ^ m) x y) ∧
        ¬ ∃ n : ℕ, 0 < ((inducedMatrix P π) ^ n) y x := by
  let ms : MeasurableSpace S := ⊤
  have hmk : @ProbabilityTheory.IsMarkovKernel S S ⊤ ⊤ (inducedKernel hP hπ) :=
    isMarkovKernel_inducedKernel hP hπ
  rw [@ProbabilityTheory.Kernel.isTransient_iff S ⊤ (inducedKernel hP hπ) hmk x,
    inducedKernel_isRecurrent_iff, not_forall]
  refine exists_congr fun y ↦ ?_
  rw [Classical.not_imp]
  exact and_congr (inducedKernel_reaches_iff hP hπ x y)
    (not_congr (inducedKernel_reaches_iff hP hπ y x))

/-- Weak communication of a finite MDP (Definition `\ref{def:weakly-communicating-mdp}`):
there exists a partition `S = C ∪ T` such that every pair of states in `C` communicates under some
stationary randomized policy `π ∈ Π_SR`, and every state in `T` is transient under every
`π ∈ Π_SR` (expressed via `TauCeti`'s `ProbabilityTheory.Kernel.Communicates` and
`ProbabilityTheory.Kernel.IsTransient` on the induced Markov kernel). -/
def IsWeaklyCommunicating [Fintype S] [Fintype A]
    (P : S → A → S → ℝ) (hP : IsTransitionKernel P) : Prop :=
  ∃ C T : Set S, Disjoint C T ∧ C ∪ T = Set.univ ∧
    (∀ x ∈ C, ∀ y ∈ C, ∃ π : S → A → ℝ, ∃ hπ : IsStationaryPolicy π,
      @ProbabilityTheory.Kernel.Communicates S ⊤ (inducedKernel hP hπ) x y) ∧
    (∀ w ∈ T, ∀ π : S → A → ℝ, ∀ hπ : IsStationaryPolicy π,
      @ProbabilityTheory.Kernel.IsTransient S ⊤ (inducedKernel hP hπ)
        (isMarkovKernel_inducedKernel hP hπ) w)

lemma isWeaklyCommunicating_iff [Fintype S] [Fintype A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P) :
    IsWeaklyCommunicating P hP ↔
      ∃ C T : Set S, Disjoint C T ∧ C ∪ T = Set.univ ∧
        (∀ x ∈ C, ∀ y ∈ C, ∃ π : S → A → ℝ, ∃ hπ : IsStationaryPolicy π,
          @ProbabilityTheory.Kernel.Communicates S ⊤ (inducedKernel hP hπ) x y) ∧
        (∀ w ∈ T, ∀ π : S → A → ℝ, ∀ hπ : IsStationaryPolicy π,
          @ProbabilityTheory.Kernel.IsTransient S ⊤ (inducedKernel hP hπ)
            (isMarkovKernel_inducedKernel hP hπ) w) :=
  Iff.rfl

/-- Membership `Q ∈ ∏_{s ∈ S} P_s` in a statewise uncertainty set family. -/
def inUncertaintySet (P_set : S → Set (A → S → ℝ)) (Q : S → A → S → ℝ) : Prop :=
  ∀ s, Q s ∈ P_set s

@[simp]
lemma inUncertaintySet_iff {P_set : S → Set (A → S → ℝ)} {Q : S → A → S → ℝ} :
    inUncertaintySet P_set Q ↔ ∀ s, Q s ∈ P_set s :=
  Iff.rfl

/-- Adversarial weak communication (Definition `\ref{def:adversary-weakly-communicating}`):
every transition kernel `Q ∈ P` induces a weakly communicating MDP. -/
def IsAdversaryWeaklyCommunicating [Fintype S] [Fintype A]
    (P_set : S → Set (A → S → ℝ)) : Prop :=
  ∀ Q : S → A → S → ℝ, inUncertaintySet P_set Q →
    ∃ hQ : IsTransitionKernel Q, IsWeaklyCommunicating Q hQ

lemma isAdversaryWeaklyCommunicating_iff [Fintype S] [Fintype A]
    {P_set : S → Set (A → S → ℝ)} :
    IsAdversaryWeaklyCommunicating P_set ↔
      ∀ Q : S → A → S → ℝ, inUncertaintySet P_set Q →
        ∃ hQ : IsTransitionKernel Q, IsWeaklyCommunicating Q hQ :=
  Iff.rfl

end PoliciesAndCommunication

/-! ### 4. History-Dependent Trajectories and Long-Run Robust Average Reward -/

section LongRunGain

variable {S A : Type*}

/-- Observed `t`-step state-action history `h_t = (s_0, (a_0, s_1), ..., (a_{t-1}, s_t))`
(`PreliminariesAndProblemFormulation.tex`, line 10). -/
abbrev History (S A : Type*) (t : ℕ) : Type _ :=
  S × (Fin t → A × S)

/-- Current state `s_t` at the end of a `t`-step history `h_t`. -/
def currState : ∀ {t : ℕ}, History S A t → S
  | 0, h => h.1
  | n + 1, h => (h.2 (Fin.last n)).2

@[simp]
lemma currState_zero (h : History S A 0) : currState h = h.1 :=
  rfl

@[simp]
lemma currState_succ {n : ℕ} (h : History S A (n + 1)) :
    currState h = (h.2 (Fin.last n)).2 :=
  rfl

/-- Appends action `a` and next state `s'` to a `t`-step history `h`, producing a `(t + 1)`-step
history ending at `s'`. -/
def appendStep {t : ℕ} (h : History S A t) (a : A) (s' : S) : History S A (t + 1) :=
  (h.1, Fin.snoc h.2 (a, s'))

lemma appendStep_def {t : ℕ} (h : History S A t) (a : A) (s' : S) :
    appendStep h a s' = (h.1, Fin.snoc h.2 (a, s')) :=
  rfl

lemma currState_appendStep {t : ℕ} (h : History S A t) (a : A) (s' : S) :
    currState (appendStep h a s') = s' := by
  simp [appendStep]

/-- Canonical bijection `History S A t × A × S ≃ History S A (t + 1)` splitting off the final
transition `(a_t, s_{t+1})`. -/
def historyStepEquiv (S A : Type*) (t : ℕ) : (History S A t × A × S) ≃ History S A (t + 1) where
  toFun p := appendStep p.1 p.2.1 p.2.2
  invFun h := ((h.1, Fin.init h.2), (h.2 (Fin.last t)).1, (h.2 (Fin.last t)).2)
  left_inv p := by
    rcases p with ⟨⟨s₀, tr⟩, a, s'⟩
    simp [appendStep]
  right_inv h := by
    rcases h with ⟨s₀, tr⟩
    simp [appendStep]

@[simp]
lemma historyStepEquiv_apply (t : ℕ) (p : History S A t × A × S) :
    historyStepEquiv S A t p = appendStep p.1 p.2.1 p.2.2 :=
  rfl

/-- History-dependent randomized policy class `Π_HD` (`PreliminariesAndProblemFormulation.tex`,
line 10). -/
def IsHistoryPolicy [Fintype A] (π : ∀ t : ℕ, History S A t → A → ℝ) : Prop :=
  ∀ t h, IsProbDist (π t h)

@[simp]
lemma isHistoryPolicy_iff [Fintype A] {π : ∀ t : ℕ, History S A t → A → ℝ} :
    IsHistoryPolicy π ↔ ∀ t h, IsProbDist (π t h) :=
  Iff.rfl

/-- Canonical inclusion `Π_SR ↪ Π_HD` evaluating a stationary policy at `currState h`. -/
def stationaryToHistory (π : S → A → ℝ) (t : ℕ) (h : History S A t) : A → ℝ :=
  π (currState h)

@[simp]
lemma stationaryToHistory_apply (π : S → A → ℝ) (t : ℕ) (h : History S A t) :
    stationaryToHistory π t h = π (currState h) :=
  rfl

lemma isHistoryPolicy_stationaryToHistory [Fintype A] {π : S → A → ℝ}
    (hπ : IsStationaryPolicy π) : IsHistoryPolicy (stationaryToHistory π) :=
  fun _ h ↦ hπ (currState h)

/-- Admissible history-dependent adversarial transition kernel sequence `Q = (Q_t)_{t ≥ 0}` with
`Q_t(h_t) ∈ P` (`PreliminariesAndProblemFormulation.tex`, lines 117–118). -/
def IsAdmissibleKernelSeq (P_set : S → Set (A → S → ℝ))
    (Qseq : ∀ t : ℕ, History S A t → S → A → S → ℝ) : Prop :=
  ∀ t h, inUncertaintySet P_set (Qseq t h)

@[simp]
lemma isAdmissibleKernelSeq_iff {P_set : S → Set (A → S → ℝ)}
    {Qseq : ∀ t : ℕ, History S A t → S → A → S → ℝ} :
    IsAdmissibleKernelSeq P_set Qseq ↔ ∀ t h, inUncertaintySet P_set (Qseq t h) :=
  Iff.rfl

/-- Constant kernel sequence `(Q, Q, ...)` associated to a fixed kernel `Q`. -/
def constKernelSeq (Q : S → A → S → ℝ) (t : ℕ) (_ : History S A t) : S → A → S → ℝ :=
  Q

@[simp]
lemma constKernelSeq_apply (Q : S → A → S → ℝ) (t : ℕ) (h : History S A t) :
    constKernelSeq Q t h = Q :=
  rfl

lemma isAdmissibleKernelSeq_const {P_set : S → Set (A → S → ℝ)} {Q : S → A → S → ℝ}
    (hQ : inUncertaintySet P_set Q) : IsAdmissibleKernelSeq P_set (constKernelSeq Q) :=
  fun _ _ ↦ hQ

/-- Exact `t`-step trajectory distribution on `History S A t` started at `S_0 = s_0` under
history-dependent policy `π` and adaptive kernel sequence `Qseq`. -/
def trajProb (π : ∀ t : ℕ, History S A t → A → ℝ)
    (Qseq : ∀ t : ℕ, History S A t → S → A → S → ℝ) (s₀ : S) :
    ∀ t : ℕ, History S A t → ℝ
  | 0, h => ({s₀} : Set S).indicator 1 h.1
  | t + 1, h =>
    let p := (historyStepEquiv S A t).symm h
    trajProb π Qseq s₀ t p.1 * π t p.1 p.2.1 * Qseq t p.1 (currState p.1) p.2.1 p.2.2

@[simp]
lemma trajProb_zero_apply [DecidableEq S] (π : ∀ t : ℕ, History S A t → A → ℝ)
    (Qseq : ∀ t : ℕ, History S A t → S → A → S → ℝ) (s₀ : S) (h : History S A 0) :
    trajProb π Qseq s₀ 0 h = if h.1 = s₀ then 1 else 0 := by
  simp [trajProb, Set.indicator_apply]

@[simp]
lemma trajProb_succ_appendStep (π : ∀ t : ℕ, History S A t → A → ℝ)
    (Qseq : ∀ t : ℕ, History S A t → S → A → S → ℝ) (s₀ : S) {t : ℕ}
    (h : History S A t) (a : A) (s' : S) :
    trajProb π Qseq s₀ (t + 1) (appendStep h a s') =
      trajProb π Qseq s₀ t h * π t h a * Qseq t h (currState h) a s' := by
  change (let p := (historyStepEquiv S A t).symm ((historyStepEquiv S A t) (h, a, s'));
    trajProb π Qseq s₀ t p.1 * π t p.1 p.2.1 * Qseq t p.1 (currState p.1) p.2.1 p.2.2) = _
  rw [Equiv.symm_apply_apply]

lemma isProbDist_trajProb [Fintype S] [Fintype A]
    {π : ∀ t : ℕ, History S A t → A → ℝ} (hπ : IsHistoryPolicy π)
    {Qseq : ∀ t : ℕ, History S A t → S → A → S → ℝ}
    (hQ : ∀ t h, IsTransitionKernel (Qseq t h)) (s₀ : S) :
    ∀ t : ℕ, IsProbDist (trajProb π Qseq s₀ t)
  | 0 => by
    classical
    rw [isProbDist_iff]
    refine ⟨fun h ↦ by rw [trajProb_zero_apply]; split_ifs <;> norm_num, ?_⟩
    rw [Fintype.sum_prod_type]
    have huniv' : ∀ x : S, (∑ y : Fin 0 → A × S, trajProb π Qseq s₀ 0 (x, y)) =
        if x = s₀ then 1 else 0 := fun x ↦ by
      rw [Finset.univ_unique, Finset.sum_singleton, trajProb_zero_apply]
    rw [Finset.sum_congr rfl fun x _ ↦ huniv' x]
    simp
  | t + 1 => by
    have ih := isProbDist_trajProb hπ hQ s₀ t
    rw [isProbDist_iff]
    refine ⟨fun h ↦ ?_, ?_⟩
    · dsimp only [trajProb]
      exact mul_nonneg (mul_nonneg (ih.nonneg _) ((hπ t _).nonneg _))
        ((hQ t _ (currState _) _).nonneg _)
    · rw [← Equiv.sum_comp (historyStepEquiv S A t)]
      simp only [historyStepEquiv_apply, trajProb_succ_appendStep]
      rw [Fintype.sum_prod_type]
      calc
        ∑ h : History S A t, ∑ as' : A × S,
            trajProb π Qseq s₀ t h * π t h as'.1 * Qseq t h (currState h) as'.1 as'.2
          = ∑ h : History S A t, trajProb π Qseq s₀ t h *
              ∑ a : A, π t h a * ∑ s' : S, Qseq t h (currState h) a s' := by
            refine Finset.sum_congr rfl fun h _ ↦ ?_
            rw [Fintype.sum_prod_type, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            simp [Finset.mul_sum, mul_assoc]
        _ = ∑ h : History S A t, trajProb π Qseq s₀ t h := by
            refine Finset.sum_congr rfl fun h _ ↦ ?_
            have h1 : ∀ a : A, ∑ s' : S, Qseq t h (currState h) a s' = 1 :=
              fun a ↦ (hQ t h (currState h) a).sum_eq_one
            simp [h1, (hπ t h).sum_eq_one]
        _ = 1 := ih.sum_eq_one

/-- Expected reward `E_Q^π[r(S_t, A_t, S_{t+1}) | S_0 = s_0]` at stage `t`. -/
def stepExpectedReward [Fintype S] [Fintype A] (r : S → A → S → ℝ)
    (π : ∀ t : ℕ, History S A t → A → ℝ)
    (Qseq : ∀ t : ℕ, History S A t → S → A → S → ℝ) (t : ℕ) (s₀ : S) : ℝ :=
  ∑ h : History S A t, trajProb π Qseq s₀ t h *
    ∑ a : A, π t h a * ∑ s' : S, Qseq t h (currState h) a s' * r (currState h) a s'

lemma stepExpectedReward_def [Fintype S] [Fintype A] (r : S → A → S → ℝ)
    (π : ∀ t : ℕ, History S A t → A → ℝ)
    (Qseq : ∀ t : ℕ, History S A t → S → A → S → ℝ) (t : ℕ) (s₀ : S) :
    stepExpectedReward r π Qseq t s₀ =
      ∑ h : History S A t, trajProb π Qseq s₀ t h *
        ∑ a : A, π t h a * ∑ s' : S, Qseq t h (currState h) a s' * r (currState h) a s' :=
  rfl

/-- Expected `T`-step average reward `E_Q^π[T⁻¹ ∑_{t=0}^{T-1} r(S_t, A_t, S_{t+1}) | S_0 = s_0]`. -/
def expectedAvgReward [Fintype S] [Fintype A] (r : S → A → S → ℝ)
    (π : ∀ t : ℕ, History S A t → A → ℝ)
    (Qseq : ∀ t : ℕ, History S A t → S → A → S → ℝ) (T : ℕ) (s₀ : S) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, stepExpectedReward r π Qseq t s₀

lemma expectedAvgReward_def [Fintype S] [Fintype A] (r : S → A → S → ℝ)
    (π : ∀ t : ℕ, History S A t → A → ℝ)
    (Qseq : ∀ t : ℕ, History S A t → S → A → S → ℝ) (T : ℕ) (s₀ : S) :
    expectedAvgReward r π Qseq T s₀ =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, stepExpectedReward r π Qseq t s₀ :=
  rfl

/-- Robust long-run average reward of a history-dependent policy `π ∈ Π_HD`:
`g_δ^π(s) := inf_Q limsup_{T → ∞} E_Q^π[T⁻¹ ∑_{t=0}^{T-1} r(S_t, A_t, S_{t+1}) | S_0 = s]`
(`PreliminariesAndProblemFormulation.tex`, lines 120–126). -/
def policyRobustGain [Fintype S] [Fintype A] (P_set : S → Set (A → S → ℝ))
    (r : S → A → S → ℝ) (π : ∀ t : ℕ, History S A t → A → ℝ) (s : S) : ℝ :=
  sInf {x : ℝ | ∃ Qseq, IsAdmissibleKernelSeq P_set Qseq ∧
    x = limsup (fun T : ℕ ↦ expectedAvgReward r π Qseq T s) atTop}

lemma policyRobustGain_def [Fintype S] [Fintype A] (P_set : S → Set (A → S → ℝ))
    (r : S → A → S → ℝ) (π : ∀ t : ℕ, History S A t → A → ℝ) (s : S) :
    policyRobustGain P_set r π s =
      sInf {x : ℝ | ∃ Qseq, IsAdmissibleKernelSeq P_set Qseq ∧
        x = limsup (fun T : ℕ ↦ expectedAvgReward r π Qseq T s) atTop} :=
  rfl

/-- Robust long-run average reward of a stationary randomized policy `π ∈ Π_SR`. -/
def stationaryRobustGain [Fintype S] [Fintype A] (P_set : S → Set (A → S → ℝ))
    (r : S → A → S → ℝ) (π : S → A → ℝ) (s : S) : ℝ :=
  policyRobustGain P_set r (stationaryToHistory π) s

lemma stationaryRobustGain_def [Fintype S] [Fintype A] (P_set : S → Set (A → S → ℝ))
    (r : S → A → S → ℝ) (π : S → A → ℝ) (s : S) :
    stationaryRobustGain P_set r π s = policyRobustGain P_set r (stationaryToHistory π) s :=
  rfl

/-- Robust long-run average reward of a stationary deterministic policy `d ∈ Π_SD`. -/
def detRobustGain [Fintype S] [Fintype A] (P_set : S → Set (A → S → ℝ))
    (r : S → A → S → ℝ) (d : S → A) (s : S) : ℝ :=
  stationaryRobustGain P_set r (detPolicy d) s

lemma detRobustGain_def [Fintype S] [Fintype A] (P_set : S → Set (A → S → ℝ))
    (r : S → A → S → ℝ) (d : S → A) (s : S) :
    detRobustGain P_set r d s = stationaryRobustGain P_set r (detPolicy d) s :=
  rfl

/-- Robust optimal gain `g_δ^*(s) := sup_{π ∈ Π_HD} g_δ^π(s)`
(`PreliminariesAndProblemFormulation.tex`, line 128). -/
def optimalRobustGain [Fintype S] [Fintype A] (P_set : S → Set (A → S → ℝ))
    (r : S → A → S → ℝ) (s : S) : ℝ :=
  sSup {x : ℝ | ∃ π, IsHistoryPolicy π ∧ x = policyRobustGain P_set r π s}

lemma optimalRobustGain_def [Fintype S] [Fintype A] (P_set : S → Set (A → S → ℝ))
    (r : S → A → S → ℝ) (s : S) :
    optimalRobustGain P_set r s =
      sSup {x : ℝ | ∃ π, IsHistoryPolicy π ∧ x = policyRobustGain P_set r π s} :=
  rfl

end LongRunGain

/-! ### 5. Divergences, Distances, Rectangular Uncertainty Sets, and Assumptions 1–2 -/

section UncertaintySets

variable {S A : Type*}

/-- Discrete absolute continuity `q ≪ p` on `S → ℝ`: `p(s) = 0 ⟹ q(s) = 0`. -/
def AbsCont (q p : S → ℝ) : Prop :=
  ∀ s, p s = 0 → q s = 0

@[simp]
lemma absCont_iff {q p : S → ℝ} : AbsCont q p ↔ ∀ s, p s = 0 → q s = 0 :=
  Iff.rfl

lemma absCont_refl (p : S → ℝ) : AbsCont p p :=
  fun _ h ↦ h

/-- Discrete Kullback–Leibler divergence
`D_KL(q ‖ p) := ∑_{s ∈ supp(p)} q(s) log(q(s) / p(s))`
(`PreliminariesAndProblemFormulation.tex`, line 37). -/
def klDivDist [Fintype S] (q p : S → ℝ) : ℝ :=
  ∑ s : S, ({s | 0 < p s} : Set S).indicator (fun s ↦ q s * Real.log (q s / p s)) s

lemma klDivDist_def [Fintype S] (q p : S → ℝ) :
    klDivDist q p =
      ∑ s : S, ({s | 0 < p s} : Set S).indicator (fun s ↦ q s * Real.log (q s / p s)) s :=
  rfl

lemma klDivDist_eq_sum_filter [Fintype S] (q p : S → ℝ) [DecidablePred fun s ↦ 0 < p s] :
    klDivDist q p = ∑ s ∈ Finset.univ.filter (fun s ↦ 0 < p s), q s * Real.log (q s / p s) := by
  rw [klDivDist_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp [Set.indicator_apply]

@[simp]
lemma klDivDist_self [Fintype S] (p : S → ℝ) : klDivDist p p = 0 := by
  classical
  rw [klDivDist_eq_sum_filter]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  have hpos : 0 < p s := (Finset.mem_filter.mp hs).2
  simp [div_self hpos.ne']

/-- Power-divergence generator `f_k(t) := (t^k - k t + k - 1) / (k (k - 1))` for `t ≥ 0` and
`k > 1` (`PreliminariesAndProblemFormulation.tex`, line 46). -/
def fkGen (k t : ℝ) : ℝ :=
  (t ^ k - k * t + k - 1) / (k * (k - 1))

lemma fkGen_def (k t : ℝ) : fkGen k t = (t ^ k - k * t + k - 1) / (k * (k - 1)) :=
  rfl

@[simp]
lemma fkGen_one (k : ℝ) : fkGen k 1 = 0 := by
  rw [fkGen_def, Real.one_rpow]
  have : 1 - k * 1 + k - 1 = 0 := by ring
  rw [this, zero_div]

lemma fkGen_zero {k : ℝ} (hk : 1 < k) : fkGen k 0 = 1 / k := by
  have hk0 : k ≠ 0 := by linarith
  have hk1 : k - 1 ≠ 0 := by linarith
  rw [fkGen_def, Real.zero_rpow hk0]
  field_simp
  ring

lemma fkGen_nonneg {k t : ℝ} (hk : 1 < k) (ht : 0 ≤ t) : 0 ≤ fkGen k t := by
  rw [fkGen_def]
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k - 1 := by linarith
  apply div_nonneg _ (mul_nonneg hk0.le hk1.le)
  have hw1 : 0 ≤ 1 / k := by positivity
  have hw2 : 0 ≤ (k - 1) / k := by positivity
  have hwsum : 1 / k + (k - 1) / k = 1 := by field_simp; ring
  have ham := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 (Real.rpow_nonneg ht k) zero_le_one
    hwsum
  rw [← Real.rpow_mul ht, mul_one_div_cancel hk0.ne', Real.rpow_one, Real.one_rpow, mul_one] at ham
  have hmul := mul_le_mul_of_nonneg_left ham hk0.le
  have hrhs : k * (1 / k * t ^ k + (k - 1) / k * 1) = t ^ k + k - 1 := by field_simp; ring
  linarith

/-- Discrete `f_k`-divergence `D_{f_k}(q ‖ p) := ∑_{s ∈ supp(p)} p(s) f_k(q(s) / p(s))`
(`PreliminariesAndProblemFormulation.tex`, line 41). -/
def fkDivDist [Fintype S] (k : ℝ) (q p : S → ℝ) : ℝ :=
  ∑ s : S, ({s | 0 < p s} : Set S).indicator (fun s ↦ p s * fkGen k (q s / p s)) s

lemma fkDivDist_def [Fintype S] (k : ℝ) (q p : S → ℝ) :
    fkDivDist k q p =
      ∑ s : S, ({s | 0 < p s} : Set S).indicator (fun s ↦ p s * fkGen k (q s / p s)) s :=
  rfl

lemma fkDivDist_eq_sum_filter [Fintype S] (k : ℝ) (q p : S → ℝ) [DecidablePred fun s ↦ 0 < p s] :
    fkDivDist k q p = ∑ s ∈ Finset.univ.filter (fun s ↦ 0 < p s), p s * fkGen k (q s / p s) := by
  rw [fkDivDist_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp [Set.indicator_apply]

@[simp]
lemma fkDivDist_self [Fintype S] (k : ℝ) (p : S → ℝ) : fkDivDist k p p = 0 := by
  classical
  rw [fkDivDist_eq_sum_filter]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  have hpos : 0 < p s := (Finset.mem_filter.mp hs).2
  simp [div_self hpos.ne']

/-- Discrete `ℓ`-Wasserstein distance
`W_ℓ(q, p) := (inf_{ξ ∈ Γ(q, p)} ∑_{x, y ∈ S} ρ(x, y)^ℓ ξ(x, y))^{1/ℓ}`
reusing `MeasureTheory.IsDiscreteCoupling` (`PreliminariesAndProblemFormulation.tex`, line 52). -/
def wassersteinDist [Fintype S] [PseudoMetricSpace S] (ℓ : ℝ) (q p : S → ℝ) : ℝ :=
  (sInf {c : ℝ | ∃ ξ : S → S → ℝ, IsDiscreteCoupling q p ξ ∧
    c = ∑ x : S, ∑ y : S, dist x y ^ ℓ * ξ x y}) ^ (1 / ℓ)

lemma wassersteinDist_def [Fintype S] [PseudoMetricSpace S] (ℓ : ℝ) (q p : S → ℝ) :
    wassersteinDist ℓ q p =
      (sInf {c : ℝ | ∃ ξ : S → S → ℝ, IsDiscreteCoupling q p ξ ∧
        c = ∑ x : S, ∑ y : S, dist x y ^ ℓ * ξ x y}) ^ (1 / ℓ) :=
  rfl

/-- Product lift sending local SA-rectangular sets `P_{s,a} ⊆ Δ(S)` to the statewise set
`∏_{a ∈ A} P_{s,a} ⊆ Δ(S)^A` (`PreliminariesAndProblemFormulation.tex`, line 96). -/
def saLift (P_sa : S → A → Set (S → ℝ)) (s : S) : Set (A → S → ℝ) :=
  {q_s | ∀ a, q_s a ∈ P_sa s a}

@[simp]
lemma mem_saLift_iff {P_sa : S → A → Set (S → ℝ)} {s : S} {q_s : A → S → ℝ} :
    q_s ∈ saLift P_sa s ↔ ∀ a, q_s a ∈ P_sa s a :=
  Iff.rfl

/-- Local KL-divergence ball `P_{s,a}(D_KL, δ)` (`PreliminariesAndProblemFormulation.tex`,
line 73). -/
def klLocalSet [Fintype S] (p : S → ℝ) (δ : ℝ) : Set (S → ℝ) :=
  {q | IsProbDist q ∧ AbsCont q p ∧ klDivDist q p ≤ δ}

@[simp]
lemma mem_klLocalSet_iff [Fintype S] {p : S → ℝ} {δ : ℝ} {q : S → ℝ} :
    q ∈ klLocalSet p δ ↔ IsProbDist q ∧ AbsCont q p ∧ klDivDist q p ≤ δ :=
  Iff.rfl

/-- Local `f_k`-divergence ball `P_{s,a}(D_{f_k}, δ)` (`PreliminariesAndProblemFormulation.tex`,
line 73). -/
def fkLocalSet [Fintype S] (k : ℝ) (p : S → ℝ) (δ : ℝ) : Set (S → ℝ) :=
  {q | IsProbDist q ∧ AbsCont q p ∧ fkDivDist k q p ≤ δ}

@[simp]
lemma mem_fkLocalSet_iff [Fintype S] {k : ℝ} {p : S → ℝ} {δ : ℝ} {q : S → ℝ} :
    q ∈ fkLocalSet k p δ ↔ IsProbDist q ∧ AbsCont q p ∧ fkDivDist k q p ≤ δ :=
  Iff.rfl

/-- Local total-variation ball `P_{s,a}(d_TV, δ)` (`PreliminariesAndProblemFormulation.tex`,
line 78). -/
def tvLocalSet [Fintype S] (p : S → ℝ) (δ : ℝ) : Set (S → ℝ) :=
  {q | IsProbDist q ∧ finTvDist q p ≤ δ}

@[simp]
lemma mem_tvLocalSet_iff [Fintype S] {p : S → ℝ} {δ : ℝ} {q : S → ℝ} :
    q ∈ tvLocalSet p δ ↔ IsProbDist q ∧ finTvDist q p ≤ δ :=
  Iff.rfl

/-- Local `ℓ`-Wasserstein ball `P_{s,a}(W_ℓ, δ)` (`PreliminariesAndProblemFormulation.tex`,
line 78). -/
def wassersteinLocalSet [Fintype S] [PseudoMetricSpace S] (ℓ : ℝ) (p : S → ℝ) (δ : ℝ) :
    Set (S → ℝ) :=
  {q | IsProbDist q ∧ wassersteinDist ℓ q p ≤ δ}

@[simp]
lemma mem_wassersteinLocalSet_iff [Fintype S] [PseudoMetricSpace S] {ℓ : ℝ} {p : S → ℝ}
    {δ : ℝ} {q : S → ℝ} :
    q ∈ wassersteinLocalSet ℓ p δ ↔ IsProbDist q ∧ wassersteinDist ℓ q p ≤ δ :=
  Iff.rfl

/-- SA-rectangular KL uncertainty family. -/
def klSASet [Fintype S] (P : S → A → S → ℝ) (δ : ℝ) : S → Set (A → S → ℝ) :=
  saLift fun s a ↦ klLocalSet (P s a) δ

lemma klSASet_eq_saLift [Fintype S] (P : S → A → S → ℝ) (δ : ℝ) :
    klSASet P δ = saLift fun s a ↦ klLocalSet (P s a) δ :=
  rfl

@[simp]
lemma mem_klSASet_iff [Fintype S] {P : S → A → S → ℝ} {δ : ℝ} {s : S} {q_s : A → S → ℝ} :
    q_s ∈ klSASet P δ s ↔ ∀ a, q_s a ∈ klLocalSet (P s a) δ :=
  Iff.rfl

/-- S-rectangular KL uncertainty family (`PreliminariesAndProblemFormulation.tex`, line 89). -/
def klSSet [Fintype S] [Fintype A] (P : S → A → S → ℝ) (δ : ℝ) (s : S) : Set (A → S → ℝ) :=
  {q_s | (∀ a, IsProbDist (q_s a) ∧ AbsCont (q_s a) (P s a)) ∧
    ∑ a : A, klDivDist (q_s a) (P s a) ≤ (Fintype.card A : ℝ) * δ}

@[simp]
lemma mem_klSSet_iff [Fintype S] [Fintype A] {P : S → A → S → ℝ} {δ : ℝ} {s : S}
    {q_s : A → S → ℝ} :
    q_s ∈ klSSet P δ s ↔ (∀ a, IsProbDist (q_s a) ∧ AbsCont (q_s a) (P s a)) ∧
      ∑ a : A, klDivDist (q_s a) (P s a) ≤ (Fintype.card A : ℝ) * δ :=
  Iff.rfl

/-- SA-rectangular `f_k`-divergence uncertainty family. -/
def fkSASet [Fintype S] (k : ℝ) (P : S → A → S → ℝ) (δ : ℝ) : S → Set (A → S → ℝ) :=
  saLift fun s a ↦ fkLocalSet k (P s a) δ

lemma fkSASet_eq_saLift [Fintype S] (k : ℝ) (P : S → A → S → ℝ) (δ : ℝ) :
    fkSASet k P δ = saLift fun s a ↦ fkLocalSet k (P s a) δ :=
  rfl

@[simp]
lemma mem_fkSASet_iff [Fintype S] {k : ℝ} {P : S → A → S → ℝ} {δ : ℝ} {s : S} {q_s : A → S → ℝ} :
    q_s ∈ fkSASet k P δ s ↔ ∀ a, q_s a ∈ fkLocalSet k (P s a) δ :=
  Iff.rfl

/-- S-rectangular `f_k`-divergence uncertainty family
(`PreliminariesAndProblemFormulation.tex`, line 89). -/
def fkSSet [Fintype S] [Fintype A] (k : ℝ) (P : S → A → S → ℝ) (δ : ℝ) (s : S) :
    Set (A → S → ℝ) :=
  {q_s | (∀ a, IsProbDist (q_s a) ∧ AbsCont (q_s a) (P s a)) ∧
    ∑ a : A, fkDivDist k (q_s a) (P s a) ≤ (Fintype.card A : ℝ) * δ}

@[simp]
lemma mem_fkSSet_iff [Fintype S] [Fintype A] {k : ℝ} {P : S → A → S → ℝ} {δ : ℝ} {s : S}
    {q_s : A → S → ℝ} :
    q_s ∈ fkSSet k P δ s ↔ (∀ a, IsProbDist (q_s a) ∧ AbsCont (q_s a) (P s a)) ∧
      ∑ a : A, fkDivDist k (q_s a) (P s a) ≤ (Fintype.card A : ℝ) * δ :=
  Iff.rfl

/-- SA-rectangular total-variation uncertainty family. -/
def tvSASet [Fintype S] (P : S → A → S → ℝ) (δ : ℝ) : S → Set (A → S → ℝ) :=
  saLift fun s a ↦ tvLocalSet (P s a) δ

lemma tvSASet_eq_saLift [Fintype S] (P : S → A → S → ℝ) (δ : ℝ) :
    tvSASet P δ = saLift fun s a ↦ tvLocalSet (P s a) δ :=
  rfl

@[simp]
lemma mem_tvSASet_iff [Fintype S] {P : S → A → S → ℝ} {δ : ℝ} {s : S} {q_s : A → S → ℝ} :
    q_s ∈ tvSASet P δ s ↔ ∀ a, q_s a ∈ tvLocalSet (P s a) δ :=
  Iff.rfl

/-- S-rectangular total-variation uncertainty family
(`PreliminariesAndProblemFormulation.tex`, line 93). -/
def tvSSet [Fintype S] [Fintype A] (P : S → A → S → ℝ) (δ : ℝ) (s : S) : Set (A → S → ℝ) :=
  {q_s | (∀ a, IsProbDist (q_s a)) ∧
    ∑ a : A, finTvDist (q_s a) (P s a) ≤ (Fintype.card A : ℝ) * δ}

@[simp]
lemma mem_tvSSet_iff [Fintype S] [Fintype A] {P : S → A → S → ℝ} {δ : ℝ} {s : S}
    {q_s : A → S → ℝ} :
    q_s ∈ tvSSet P δ s ↔ (∀ a, IsProbDist (q_s a)) ∧
      ∑ a : A, finTvDist (q_s a) (P s a) ≤ (Fintype.card A : ℝ) * δ :=
  Iff.rfl

/-- SA-rectangular `ℓ`-Wasserstein uncertainty family. -/
def wassersteinSASet [Fintype S] [PseudoMetricSpace S] (ℓ : ℝ) (P : S → A → S → ℝ) (δ : ℝ) :
    S → Set (A → S → ℝ) :=
  saLift fun s a ↦ wassersteinLocalSet ℓ (P s a) δ

lemma wassersteinSASet_eq_saLift [Fintype S] [PseudoMetricSpace S] (ℓ : ℝ)
    (P : S → A → S → ℝ) (δ : ℝ) :
    wassersteinSASet ℓ P δ = saLift fun s a ↦ wassersteinLocalSet ℓ (P s a) δ :=
  rfl

@[simp]
lemma mem_wassersteinSASet_iff [Fintype S] [PseudoMetricSpace S] {ℓ : ℝ} {P : S → A → S → ℝ}
    {δ : ℝ} {s : S} {q_s : A → S → ℝ} :
    q_s ∈ wassersteinSASet ℓ P δ s ↔ ∀ a, q_s a ∈ wassersteinLocalSet ℓ (P s a) δ :=
  Iff.rfl

/-- S-rectangular `ℓ`-Wasserstein uncertainty family
(`PreliminariesAndProblemFormulation.tex`, line 93). -/
def wassersteinSSet [Fintype S] [Fintype A] [PseudoMetricSpace S] (ℓ : ℝ)
    (P : S → A → S → ℝ) (δ : ℝ) (s : S) : Set (A → S → ℝ) :=
  {q_s | (∀ a, IsProbDist (q_s a)) ∧
    ∑ a : A, wassersteinDist ℓ (q_s a) (P s a) ^ ℓ ≤ (Fintype.card A : ℝ) * δ ^ ℓ}

@[simp]
lemma mem_wassersteinSSet_iff [Fintype S] [Fintype A] [PseudoMetricSpace S] {ℓ : ℝ}
    {P : S → A → S → ℝ} {δ : ℝ} {s : S} {q_s : A → S → ℝ} :
    q_s ∈ wassersteinSSet ℓ P δ s ↔ (∀ a, IsProbDist (q_s a)) ∧
      ∑ a : A, wassersteinDist ℓ (q_s a) (P s a) ^ ℓ ≤ (Fintype.card A : ℝ) * δ ^ ℓ :=
  Iff.rfl

/-- Assumption 1: the nominal MDP `P` is weakly
communicating, `δ ≥ 0`, and the center-to-uncertainty map `U_map` is SA- or S-rectangular KL or
`f_k` divergence (`k > 1`) with radius satisfying `1 - p_∧ < exp(-ζ δ)` (equivalently
`δ < ζ⁻¹ log(1 / (1 - p_∧))` whenever `p_∧ < 1`, and `< +∞` at `p_∧ = 1`) for KL, or
`δ < p_∧ / (k ζ)` for `f_k`, where `ζ = 1` (SA) or `ζ = |A|` (S). -/
def IsDivergenceUncertainty [Fintype S] [Fintype A]
    (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (δ : ℝ)
    (U_map : (S → A → S → ℝ) → S → Set (A → S → ℝ)) : Prop :=
  IsWeaklyCommunicating P hP ∧ 0 ≤ δ ∧
    ((U_map = (fun P' ↦ klSASet P' δ) ∧ 1 - minSupport P < Real.exp (-δ)) ∨
      (U_map = (fun P' ↦ klSSet P' δ) ∧
        1 - minSupport P < Real.exp (-(Fintype.card A : ℝ) * δ)) ∨
      (∃ k : ℝ, 1 < k ∧ U_map = (fun P' ↦ fkSASet k P' δ) ∧ δ < minSupport P / k) ∨
      (∃ k : ℝ, 1 < k ∧ U_map = (fun P' ↦ fkSSet k P' δ) ∧
        δ < minSupport P / (k * (Fintype.card A : ℝ))))

lemma isDivergenceUncertainty_iff [Fintype S] [Fintype A]
    {P : S → A → S → ℝ} {hP : IsTransitionKernel P} {δ : ℝ}
    {U_map : (S → A → S → ℝ) → S → Set (A → S → ℝ)} :
    IsDivergenceUncertainty P hP δ U_map ↔
      IsWeaklyCommunicating P hP ∧ 0 ≤ δ ∧
        ((U_map = (fun P' ↦ klSASet P' δ) ∧ 1 - minSupport P < Real.exp (-δ)) ∨
          (U_map = (fun P' ↦ klSSet P' δ) ∧
            1 - minSupport P < Real.exp (-(Fintype.card A : ℝ) * δ)) ∨
          (∃ k : ℝ, 1 < k ∧ U_map = (fun P' ↦ fkSASet k P' δ) ∧ δ < minSupport P / k) ∨
          (∃ k : ℝ, 1 < k ∧ U_map = (fun P' ↦ fkSSet k P' δ) ∧
            δ < minSupport P / (k * (Fintype.card A : ℝ)))) :=
  Iff.rfl

lemma kl_radius_iff_log {p_wedge ζ δ : ℝ} (hp1 : p_wedge < 1) (hζ : 0 < ζ) :
    1 - p_wedge < Real.exp (-ζ * δ) ↔ δ < (1 / ζ) * Real.log (1 / (1 - p_wedge)) := by
  have hsub : 0 < 1 - p_wedge := sub_pos.mpr hp1
  rw [← Real.log_lt_iff_lt_exp hsub, one_div, one_div, Real.log_inv]
  constructor <;> intro h
  · have hmul := mul_lt_mul_of_pos_left (neg_lt_neg h) (inv_pos.mpr hζ)
    have hlhs : ζ⁻¹ * -(-ζ * δ) = δ := by field_simp
    linarith
  · have hmul := mul_lt_mul_of_pos_left h hζ
    have hrhs : ζ * (ζ⁻¹ * -Real.log (1 - p_wedge)) = -Real.log (1 - p_wedge) := by field_simp
    linarith

/-- Assumption 2: `δ > 0` and `U_map` is SA- or S-rectangular
total variation or `ℓ`-Wasserstein (`ℓ ≥ 1` with respect to a metric on `S`). -/
def IsMetricUncertainty [Fintype S] [Fintype A] (δ : ℝ)
    (U_map : (S → A → S → ℝ) → S → Set (A → S → ℝ)) : Prop :=
  0 < δ ∧
    (U_map = (fun P' ↦ tvSASet P' δ) ∨
      U_map = (fun P' ↦ tvSSet P' δ) ∨
      ∃ (ms : MetricSpace S) (ℓ : ℝ), 1 ≤ ℓ ∧
        (U_map = (fun P' ↦ @wassersteinSASet S A _ ms.toPseudoMetricSpace ℓ P' δ) ∨
          U_map = (fun P' ↦ @wassersteinSSet S A _ _ ms.toPseudoMetricSpace ℓ P' δ)))

lemma isMetricUncertainty_iff [Fintype S] [Fintype A] {δ : ℝ}
    {U_map : (S → A → S → ℝ) → S → Set (A → S → ℝ)} :
    IsMetricUncertainty δ U_map ↔
      0 < δ ∧
        (U_map = (fun P' ↦ tvSASet P' δ) ∨
          U_map = (fun P' ↦ tvSSet P' δ) ∨
          ∃ (ms : MetricSpace S) (ℓ : ℝ), 1 ≤ ℓ ∧
            (U_map = (fun P' ↦ @wassersteinSASet S A _ ms.toPseudoMetricSpace ℓ P' δ) ∨
              U_map = (fun P' ↦ @wassersteinSSet S A _ _ ms.toPseudoMetricSpace ℓ P' δ))) :=
  Iff.rfl

lemma isMetricUncertainty_wassersteinSA [Fintype S] [Fintype A] [ms : MetricSpace S]
    {δ ℓ : ℝ} (hδ : 0 < δ) (hℓ : 1 ≤ ℓ) :
    IsMetricUncertainty δ (fun P' : S → A → S → ℝ ↦ wassersteinSASet ℓ P' δ) :=
  ⟨hδ, Or.inr (Or.inr ⟨ms, ℓ, hℓ, Or.inl rfl⟩)⟩

lemma isMetricUncertainty_wassersteinS [Fintype S] [Fintype A] [ms : MetricSpace S]
    {δ ℓ : ℝ} (hδ : 0 < δ) (hℓ : 1 ≤ ℓ) :
    IsMetricUncertainty δ (fun P' : S → A → S → ℝ ↦ wassersteinSSet ℓ P' δ) :=
  ⟨hδ, Or.inr (Or.inr ⟨ms, ℓ, hℓ, Or.inr rfl⟩)⟩

end UncertaintySets

end Papers.arxiv_2609_32727
