module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Fackeldey, Christof Schütte,
   "Closed-Loop Generative Selection: Convergence, Memory, and Noisy Oracles",
   arXiv:2607.22211v1, https://arxiv.org/abs/2607.22211. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22211.WindowMemory

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exit Times Without the Monotone-Learning Condition

Formalization of the literal `\label{def:profile}` within-level theory in Section 5 (`\S 5.1`–
`\S 5.2`, lines 1544–1856) of Konstantin Fackeldey and Christof Schütte, *Closed-Loop Generative
Selection: Convergence, Memory, and Noisy Oracles* (`arXiv:2607.22211v1`), together with the
formal analysis of the `\label{def:profile}` nesting and `NoLevelSkipping` / uniform-positivity
interactions. The repaired strict within-level profile and level-adaptive memory theory live in
`NonMonotoneAdaptive.lean`. Proved under standard Lean axioms.

## Main declarations

- **Literal level-$k$ learning profile**:
  `profileWindowSet`, `strictProfileWindowSet`, `learningProfile`, `learningProfileLift`,
  `windowSingleEscapeProb_le_learningProfile`, `paddedWindow_mem_profileWindowSet`,
  `IsCompositionHomogeneous`.
- **Non-monotone sojourn and exit-time bounds**:
  `nm_sojourn_adaptive`, `nm_sojourn`, `nm_exit`,
  `profileExitTime_learningProfile_le_inv_windowBatchEscapeProb`, `nm_exit_le_windowLayeredBound`,
  `profileExitTime_learningProfile_lt_inv_windowBatchEscapeProb`.
- **Composition-homogeneous exactness**: `NoLevelSkipping`,
  `stepPMF_toMeasure_level_le_eq`, `nm_exact_sojourn`, `nm_exact` (stated under per-level positive
  single-proposal escape so multi-level instances remain jointly satisfiable alongside
  `NoLevelSkipping`).
- **Literal-profile bridges and structural collapse results**:
  `HasSharedProfile`, `isMonotoneLearner_learningProfile_le`, `nm_recover_from_profile_mono`,
  `profileWindowSet_anti`, `learningProfile_mono_in_j`, `not_hasSharedProfile_of_strictAnti`,
  `isCompositionHomogeneous_const`, `not_noLevelSkipping_of_uniformPositivity`,
  `hasSharedProfile_mono_in_j`, `hasSharedProfile_optimal_depth_eventually_const`,
  `not_hasSharedProfile_optimal_depth_of_strictMonoOn`.

## Implementation notes

Corresponds to `paper-FINAL-for-SubmissionArxiv.tex` lines 1544–1856
(`\S 5.1` `\label{def:profile}`–`\label{prop:nm-exact}` and `\S 5.2` `\label{thm:nm-margin}`–
`\label{cor:nm-recover}`), bridging `ProfileAnalysis.lean` to `WindowMemory.lean`.

- **Literal `\label{def:profile}` nesting (ll. 1584–1597)**: Defining $\mathcal{W}_k(j)$ with
  $\ell(Q_i) \le k$ for $i \le m - j$ makes $\mathcal{W}_k(j_2) \subseteq \mathcal{W}_k(j_1)$ for
  $j_1 \le j_2$ (`profileWindowSet_anti`), forcing $j \mapsto \rho_k(j)$ to be non-decreasing
  (`learningProfile_mono_in_j`, `hasSharedProfile_mono_in_j`). Consequently `HasSharedProfile` is
  uninhabited whenever $\rho_k(j + 1) < \rho_k(j)$ (`not_hasSharedProfile_of_strictAnti`), any
  finite minimizer of `profileExitTime (ρ k) M` forces `ρ k` to be eventually constant
  (`hasSharedProfile_optimal_depth_eventually_const`,
  `not_hasSharedProfile_optimal_depth_of_strictMonoOn`), and `IsCompositionHomogeneous` forces
  $\rho_k(j) = \rho_k(1)$ across all $1 \le j \le m$ (`isCompositionHomogeneous_const`).
- **Uniform positivity vs. `NoLevelSkipping`**: On multi-level landscapes
  with $\ell(P_0) + 2 \le K(\varepsilon)$, `HasWindowUniformPositivity` makes jumping directly to
  $\Omega^*$ occur with positive probability at step $0$, refuting `NoLevelSkipping`
  (`not_noLevelSkipping_of_uniformPositivity`). Accordingly, `nm_exact_sojourn` and `nm_exact`
  assume per-level positive single-proposal escape `0 < windowSingleEscapeProb` rather than a
  global uniform floor. The sharp strict-profile formulation and level-adaptive theorems are
  formalized in `NonMonotoneAdaptive.lean`.
-/

public section

open scoped BigOperators ENNReal
open Filter MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2607_22211

/-! ### 1. Level-$k$ learning profile and reachable window compositions -/

section LearningProfile

variable {X : Type*} [Fintype X] [Nonempty X] {N : ℕ} [NeZero N]

/-- Reachable level-$k$ window compositions `\mathcal{W}_k(j)`:
windows $S = (Q_0, \dots, Q_{m-1}) \in \Omega_N^m$ whose $j$ most recent entries have
$\ell(Q_i) = k$ and whose remaining $m - j$ entries have $\ell(Q_i) \le k$. -/
def profileWindowSet {m : ℕ} (φ : X → ℝ) (ε : ℝ) (k : Fin (numLevels φ)) (j : ℕ) :
    Set (Fin m → Population X N) :=
  {S : Fin m → Population X N |
    (∀ i : Fin m, m - j ≤ i.1 → level φ ε (S i) = k) ∧
    (∀ i : Fin m, i.1 < m - j → level φ ε (S i) ≤ k)}

lemma profileWindowSet_def {m : ℕ} (φ : X → ℝ) (ε : ℝ) (k : Fin (numLevels φ)) (j : ℕ) :
    profileWindowSet (X := X) (N := N) (m := m) φ ε k j =
      {S : Fin m → Population X N |
        (∀ i : Fin m, m - j ≤ i.1 → level φ ε (S i) = k) ∧
        (∀ i : Fin m, i.1 < m - j → level φ ε (S i) ≤ k)} := (rfl)

@[simp, grind =] lemma mem_profileWindowSet_iff {m : ℕ} {φ : X → ℝ} {ε : ℝ}
    {k : Fin (numLevels φ)} {j : ℕ} {S : Fin m → Population X N} :
    S ∈ profileWindowSet φ ε k j ↔
      (∀ i : Fin m, m - j ≤ i.1 → level φ ε (S i) = k) ∧
      (∀ i : Fin m, i.1 < m - j → level φ ε (S i) ≤ k) := Iff.rfl

/-- Strictly-stale level-$k$ windows (with `< k` on older entries). -/
@[expose] def strictProfileWindowSet {m : ℕ} (φ : X → ℝ) (ε : ℝ) (k : Fin (numLevels φ))
    (j : ℕ) : Set (Fin m → Population X N) :=
  {S : Fin m → Population X N |
    (∀ i : Fin m, m - j ≤ i.1 → level φ ε (S i) = k) ∧
    (∀ i : Fin m, i.1 < m - j → level φ ε (S i) < k)}

lemma strictProfileWindowSet_subset_profileWindowSet {m : ℕ} (φ : X → ℝ) (ε : ℝ)
    (k : Fin (numLevels φ)) (j : ℕ) :
    strictProfileWindowSet (X := X) (N := N) (m := m) φ ε k j ⊆ profileWindowSet φ ε k j :=
  fun _ ⟨h1, h2⟩ ↦ ⟨h1, fun i hi ↦ (h2 i hi).le⟩

/-- Any constant window `(fun _ ↦ P)` at level `k` lies in `profileWindowSet φ ε k j` for every
`j`. -/
lemma const_mem_profileWindowSet {m : ℕ} (φ : X → ℝ) (ε : ℝ) {k : Fin (numLevels φ)}
    {P : Population X N} (hP : level φ ε P = k) (j : ℕ) :
    (fun _ : Fin m ↦ P) ∈ profileWindowSet φ ε k j :=
  ⟨fun _ _ ↦ hP, fun _ _ ↦ hP.le⟩

/-- Every window in `profileWindowSet φ ε k j` with `1 ≤ m` and `1 ≤ j` satisfies
`level φ ε (lastPool hm S) = k`. -/
lemma level_lastPool_of_mem_profileWindowSet {m : ℕ} (hm : 1 ≤ m) {φ : X → ℝ} {ε : ℝ}
    {k : Fin (numLevels φ)} {j : ℕ} (hj : 1 ≤ j) {S : Fin m → Population X N}
    (hS : S ∈ profileWindowSet φ ε k j) : level φ ε (lastPool hm S) = k := by
  rw [lastPool_apply]; exact hS.1 _ (by dsimp; omega)

/-- Under monotone levels reaching `≥ k` at `t₀` and remaining at `k` at `t₀ + s`, the padded
`m`-step window lies in `profileWindowSet φ ε k (min (s + 1) m)`. -/
theorem paddedWindow_mem_profileWindowSet {m : ℕ} (φ : X → ℝ) (ε : ℝ) (k : Fin (numLevels φ))
    {p : ℕ → Population X N} {t₀ s : ℕ}
    (hmono : ∀ j ≤ t₀ + s, ∀ j' ≤ j, levelNat φ ε (p j') ≤ levelNat φ ε (p j))
    (ht₀ : k.1 ≤ levelNat φ ε (p t₀)) (hs : levelNat φ ε (p (t₀ + s)) = k.1) :
    paddedWindow m (fun i : Fin (t₀ + s + 1) ↦ p i.1) ∈
      profileWindowSet φ ε k (min (s + 1) m) := by
  refine ⟨fun i hi ↦ Fin.ext ?_, fun i _ ↦ ?_⟩
  · have hle_idx : t₀ ≤ (t₀ + s + 1 + i.1) - m := by
      rcases le_total (s + 1) m with hsm | hms
      · rw [min_eq_left hsm] at hi; omega
      · rw [min_eq_right hms] at hi; omega
    have hhi_idx : (t₀ + s + 1 + i.1) - m ≤ t₀ + s := by omega
    have h1 : k.1 ≤ levelNat φ ε (p ((t₀ + s + 1 + i.1) - m)) :=
      ht₀.trans (hmono ((t₀ + s + 1 + i.1) - m) hhi_idx t₀ hle_idx)
    have h2 : levelNat φ ε (p ((t₀ + s + 1 + i.1) - m)) ≤ k.1 :=
      hs ▸ hmono (t₀ + s) le_rfl ((t₀ + s + 1 + i.1) - m) hhi_idx
    rw [paddedWindow_apply]; change levelNat φ ε (p ((t₀ + s + 1 + i.1) - m)) = k.1
    exact le_antisymm h2 h1
  · rw [paddedWindow_apply]
    change levelNat φ ε (p ((t₀ + s + 1 + i.1) - m)) ≤ k.1
    exact hs ▸ hmono (t₀ + s) le_rfl ((t₀ + s + 1 + i.1) - m) (by omega)

/-- Level-$k$ learning profile $\rho_k(j) = \inf_{S \in \mathcal{W}_k(j)} G(S)(A_k^+ \mid Q_m)$. -/
noncomputable def learningProfile {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) (ε : ℝ)
    (G : (Fin m → Population X N) → GenKernelSpace X N) (k : Fin (numLevels φ)) (j : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ S ∈ profileWindowSet (X := X) (N := N) (m := m) φ ε k j,
    r = pmfSetProb (genKernelToPMF (G S) (lastPool hm S)) (escapeSet φ k)}

lemma learningProfile_def {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) (ε : ℝ)
    (G : (Fin m → Population X N) → GenKernelSpace X N) (k : Fin (numLevels φ)) (j : ℕ) :
    learningProfile hm φ ε G k j =
      sInf {r : ℝ | ∃ S ∈ profileWindowSet (X := X) (N := N) (m := m) φ ε k j,
        r = pmfSetProb (genKernelToPMF (G S) (lastPool hm S)) (escapeSet φ k)} := (rfl)

/-- $M$-fold batch escape lift $r_k(j) = 1 - (1 - \rho_k(j))^M$. -/
noncomputable def learningProfileLift {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) (ε : ℝ)
    (G : (Fin m → Population X N) → GenKernelSpace X N) (M : ℕ) (k : Fin (numLevels φ))
    (j : ℕ) : ℝ :=
  profileLift M (learningProfile hm φ ε G k) j

lemma learningProfileLift_def {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) (ε : ℝ)
    (G : (Fin m → Population X N) → GenKernelSpace X N) (M : ℕ) (k : Fin (numLevels φ))
    (j : ℕ) : learningProfileLift hm φ ε G M k j =
      profileLift M (learningProfile hm φ ε G k) j := (rfl)

lemma learningProfile_nonneg {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) (ε : ℝ)
    (G : (Fin m → Population X N) → GenKernelSpace X N) (k : Fin (numLevels φ)) (j : ℕ) :
    0 ≤ learningProfile hm φ ε G k j :=
  Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ pmfSetProb_nonneg _ _

lemma learningProfile_le_pmfSetProb {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) (ε : ℝ)
    (G : (Fin m → Population X N) → GenKernelSpace X N) (k : Fin (numLevels φ)) {j : ℕ}
    {S : Fin m → Population X N} (hS : S ∈ profileWindowSet φ ε k j) :
    learningProfile hm φ ε G k j ≤
      pmfSetProb (genKernelToPMF (G S) (lastPool hm S)) (escapeSet φ k) :=
  csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ pmfSetProb_nonneg _ _⟩ ⟨S, hS, rfl⟩

lemma learningProfile_le_one {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) (ε : ℝ)
    (G : (Fin m → Population X N) → GenKernelSpace X N) (k : Fin (numLevels φ)) (j : ℕ)
    (hk : ∃ P : Population X N, level φ ε P = k) : learningProfile hm φ ε G k j ≤ 1 := by
  obtain ⟨P, hP⟩ := hk
  exact (learningProfile_le_pmfSetProb hm φ ε G k
    (const_mem_profileWindowSet φ ε hP j)).trans (pmfSetProb_le_one _ _)

/-- Under uniform positivity `α`, `α * |A_k^+| ≤ learningProfile hm φ ε G k j`. -/
theorem mul_ncard_le_learningProfile {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) (ε : ℝ)
    (G : (Fin m → Population X N) → GenKernelSpace X N) {α : ℝ}
    (hpos : HasWindowUniformPositivity hm α G) {k : Fin (numLevels φ)}
    (hk : ∃ P : Population X N, level φ ε P = k) (j : ℕ) :
    α * (Set.ncard (escapeSet φ k) : ℝ) ≤ learningProfile hm φ ε G k j := by
  obtain ⟨P₀, hP₀⟩ := hk; rw [learningProfile_def]
  refine le_csInf ⟨pmfSetProb (genKernelToPMF (G (fun _ ↦ P₀)) (lastPool hm (fun _ ↦ P₀)))
    (escapeSet φ k), fun _ ↦ P₀, const_mem_profileWindowSet φ ε hP₀ j, rfl⟩ ?_
  rintro _ ⟨S, -, rfl⟩
  exact mul_ncard_le_pmfSetProb ((hasWindowUniformPositivity_iff hm).mp hpos S) (escapeSet φ k)

/-- Strict positivity `0 < learningProfile hm φ ε G k j` for inhabited transient levels
`k < K(ε)`. -/
theorem learningProfile_pos {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (G : (Fin m → Population X N) → GenKernelSpace X N) {α : ℝ}
    (hpos : HasWindowUniformPositivity hm α G) {k : Fin (numLevels φ)} (hkt : k < targetLevel φ ε)
    (hk : ∃ P : Population X N, level φ ε P = k) (j : ℕ) :
    0 < learningProfile hm φ ε G k j := by
  obtain ⟨x, hx⟩ := targetSet_nonempty φ hε; rw [mem_targetSet_iff] at hx
  have hncard : 0 < Set.ncard (escapeSet φ k) := (Set.ncard_pos (Set.toFinite _)).mpr
    ⟨x, by rw [mem_escapeSet_iff]; exact ((lt_targetLevel_iff φ hε).mp hkt).trans_le hx⟩
  obtain ⟨P₀, hP₀⟩ := hk
  have hfl := (hasWindowUniformPositivity_iff hm).mp hpos (fun _ ↦ P₀)
  exact (mul_pos hfl.pos (Nat.cast_pos.mpr hncard)).trans_le
    (mul_ncard_le_learningProfile hm φ ε G hpos ⟨P₀, hP₀⟩ j)

/-- Relation to worst-case escape probability:
$q_k^m \le \rho_k(j)$ and $p_k^m \le r_k(j)$ for every $1 \le j \le m$ whenever level $k$ is
inhabited. -/
theorem windowSingleEscapeProb_le_learningProfile {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) (ε : ℝ)
    (G : (Fin m → Population X N) → GenKernelSpace X N) {k : Fin (numLevels φ)}
    (hk : ∃ P : Population X N, level φ ε P = k) {j : ℕ} (hj : 1 ≤ j) :
    windowSingleEscapeProb hm φ ε G k ≤ learningProfile hm φ ε G k j := by
  obtain ⟨P₀, hP₀⟩ := hk; rw [learningProfile_def]
  refine le_csInf ⟨pmfSetProb (genKernelToPMF (G (fun _ ↦ P₀)) (lastPool hm (fun _ ↦ P₀)))
    (escapeSet φ k), fun _ ↦ P₀, const_mem_profileWindowSet φ ε hP₀ j, rfl⟩ ?_
  rintro _ ⟨S, hS, rfl⟩
  exact windowSingleEscapeProb_le_pmfSetProb hm φ ε G k
    (level_lastPool_of_mem_profileWindowSet hm hj hS)

theorem windowBatchEscapeProb_le_learningProfileLift {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) (ε : ℝ)
    (G : (Fin m → Population X N) → GenKernelSpace X N) (M : ℕ) {k : Fin (numLevels φ)}
    (hk : ∃ P : Population X N, level φ ε P = k) {j : ℕ} (hj : 1 ≤ j) :
    windowBatchEscapeProb hm φ ε G M k ≤ learningProfileLift hm φ ε G M k j := by
  rw [windowBatchEscapeProb_def, learningProfileLift_def, profileLift_def, ← batchEscapeProb_def]
  exact batchEscapeProb_mono (windowSingleEscapeProb_le_learningProfile hm φ ε G hk hj)
    (learningProfile_le_one hm φ ε G k j hk) M

end LearningProfile

/-! ### 2. Inhomogeneous sojourn domination and non-monotone layered exit time -/

section NonMonotoneExitTime

variable {X : Type*} [Fintype X] [Nonempty X] {N M : ℕ} [NeZero N]

omit [Nonempty X] [NeZero N] in
/-- Almost surely a trajectory under `adaptivePathLaw (Measure.dirac P₀) F M sel` starts at
`P₀`. -/
lemma ae_init_of_adaptivePathLaw (P₀ : Population X N)
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X))
    (sel : Population X N → (Fin M → X) → Population X N) :
    ∀ᵐ ω ∂(adaptivePathLaw (Measure.dirac P₀) F M sel), ω 0 = P₀ := by
  rw [ae_iff, show (adaptivePathLaw (Measure.dirac P₀) F M sel)
      {ω : ℕ → Population X N | ¬ ω 0 = P₀} =
      ((adaptivePathLaw (Measure.dirac P₀) F M sel).map (fun ω ↦ ω 0)) {P₀}ᶜ by
    rw [Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete]; rfl,
    adaptivePathLaw_map_eval_zero, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  simp

/-- Shared filtered prefix-monotonicity helper on `adaptivePathLaw`. -/
theorem prefix_mono_set_measurable {t : ℕ} (φ : X → ℝ) (ε : ℝ) :
    MeasurableSet[Filtration.piLE t]
      {ω : ℕ → Population X N | ∀ j ≤ t, ∀ j' ≤ j, levelNat φ ε (ω j') ≤ levelNat φ ε (ω j)} := by
  have heq : {ω : ℕ → Population X N | ∀ j ≤ t, ∀ j' ≤ j,
      levelNat φ ε (ω j') ≤ levelNat φ ε (ω j)} =
      ⋂ j ∈ Finset.range (t + 1), ⋂ j' ∈ Finset.range (j + 1),
        {ω : ℕ → Population X N | levelNat φ ε (ω j') ≤ levelNat φ ε (ω j)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff]
  rw [heq]
  refine MeasurableSet.biInter (Finset.range (t + 1)).countable_toSet fun j hj ↦ ?_
  refine MeasurableSet.biInter (Finset.range (j + 1)).countable_toSet fun j' hj' ↦ ?_
  have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hj't : j' ≤ t := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj')).trans hjt
  have hm1 : Measurable[Filtration.piLE t] (fun ω : ℕ → Population X N ↦ ω j) :=
    (Filtration.adapted_piLE j).mono (Filtration.piLE.mono hjt) le_rfl
  have hm2 : Measurable[Filtration.piLE t] (fun ω : ℕ → Population X N ↦ ω j') :=
    (Filtration.adapted_piLE j').mono (Filtration.piLE.mono hj't) le_rfl
  exact (hm2.prodMk hm1)
    (MeasurableSet.of_discrete (s := {p : Population X N × Population X N |
      levelNat φ ε p.1 ≤ levelNat φ ε p.2}))

private lemma learningProfile_lift_bounds_and_summable_of_pos {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ)
    (ε : ℝ) {M : ℕ} (hM : 1 ≤ M) (G : (Fin m → Population X N) → GenKernelSpace X N)
    {k : Fin (numLevels φ)} (hk_inh : ∃ P : Population X N, level φ ε P = k)
    (hk_pos : 0 < windowSingleEscapeProb hm φ ε G k) :
    let ρ := learningProfile hm φ ε G k
    (∀ s : ℕ, 0 ≤ profileLift M ρ (min (s + 1) m) ∧ profileLift M ρ (min (s + 1) m) ≤ 1) ∧
      0 < profileLift M ρ m ∧ profileLift M ρ m ≤ 1 ∧
      Summable (fun s : ℕ ↦ ∏ i ∈ Finset.range s, (1 - profileLift M ρ (min (i + 1) m))) := by
  intro ρ
  have hρ_nn : ∀ j : ℕ, 0 ≤ ρ j := fun j ↦ learningProfile_nonneg hm φ ε G k j
  have hρ_le1 : ∀ j : ℕ, ρ j ≤ 1 := fun j ↦ learningProfile_le_one hm φ ε G k j hk_inh
  have hρ_pos_m : 0 < ρ m :=
    hk_pos.trans_le (windowSingleEscapeProb_le_learningProfile hm φ ε G hk_inh hm)
  have hr_bnds : ∀ s : ℕ,
      0 ≤ profileLift M ρ (min (s + 1) m) ∧ profileLift M ρ (min (s + 1) m) ≤ 1 := fun s ↦ by
    rw [profileLift_def]
    have h1 := hρ_le1 (min (s + 1) m)
    have h0 := hρ_nn (min (s + 1) m)
    exact ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr h1) (by linarith)),
      sub_le_self 1 (pow_nonneg (sub_nonneg.mpr h1) M)⟩
  have hrm_pos : 0 < profileLift M ρ m := by
    rw [profileLift_def, sub_pos]
    exact pow_lt_one₀ (sub_nonneg.mpr (hρ_le1 m)) (sub_lt_self 1 hρ_pos_m) (Nat.ne_of_gt hM)
  have hrm_le : profileLift M ρ m ≤ 1 := by
    rw [profileLift_def, sub_le_self_iff]
    exact pow_nonneg (sub_nonneg.mpr (hρ_le1 m)) M
  have hsum : Summable (fun s : ℕ ↦
      ∏ i ∈ Finset.range s, (1 - profileLift M ρ (min (i + 1) m))) := by
    have heq : (fun s : ℕ ↦ ∏ i ∈ Finset.range s, (1 - profileLift M ρ (min (i + 1) m))) =
        fun s ↦ ∏ i ∈ Finset.range s, (1 - profileLift M ρ (min i (m - 1) + 1)) := by
      ext s; exact Finset.prod_congr rfl fun i _ ↦ by congr 2; omega
    rw [heq]
    exact summable_satSojournSeries (p := fun j ↦ profileLift M ρ (j + 1)) (m := m - 1)
      (by simpa [Nat.sub_add_cancel hm] using hrm_pos)
      (by simpa [Nat.sub_add_cancel hm] using hrm_le)
  exact ⟨hr_bnds, hrm_pos, hrm_le, hsum⟩

private lemma learningProfile_lift_bounds_and_summable {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ)
    {ε α : ℝ} (hε : 0 ≤ ε) {M : ℕ} (hM : 1 ≤ M)
    (G : (Fin m → Population X N) → GenKernelSpace X N) (hpos : HasWindowUniformPositivity hm α G)
    {k : Fin (numLevels φ)} (hkt : k < targetLevel φ ε)
    (hk_inh : ∃ P : Population X N, level φ ε P = k) :
    let ρ := learningProfile hm φ ε G k
    (∀ s : ℕ, 0 ≤ profileLift M ρ (min (s + 1) m) ∧ profileLift M ρ (min (s + 1) m) ≤ 1) ∧
      0 < profileLift M ρ m ∧ profileLift M ρ m ≤ 1 ∧
      Summable (fun s : ℕ ↦ ∏ i ∈ Finset.range s, (1 - profileLift M ρ (min (i + 1) m))) :=
  learningProfile_lift_bounds_and_summable_of_pos hm φ ε hM G hk_inh
    (windowSingleEscapeProb_pos hm φ hε G hpos hkt hk_inh)

private def WindowSojournDomination (μ : Measure (ℕ → Population X N)) (φ : X → ℝ) (ε : ℝ)
    (k : ℕ) (ρ : ℕ → ℝ) (M m : ℕ) : Prop :=
  (∀ s : ℕ, μ.real {ω | (s : ℕ∞) < levelSojourn φ ε (fun t ω ↦ ω t) k ω} ≤
      ∏ i ∈ Finset.range s, (1 - profileLift M ρ (min (i + 1) m))) ∧
    (∀ᵐ ω ∂μ, levelSojourn φ ε (fun t ω ↦ ω t) k ω < ⊤) ∧
    Integrable (fun ω ↦ ((levelSojourn φ ε (fun t ω ↦ ω t) k ω).toNat : ℝ)) μ ∧
    (∫ ω, ((levelSojourn φ ε (fun t ω ↦ ω t) k ω).toNat : ℝ) ∂μ ≤ profileExitTime ρ M m)

private theorem adaptivePathLaw_window_sojourn_le_of_pos [DecidableEq X] (φ : X → ℝ) (ε : ℝ)
    (hM : 1 ≤ M) (ν₀ : Measure (Population X N)) [IsProbabilityMeasure ν₀]
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X))
    (sel : Population X N → (Fin M → X) → Population X N) (hsel : ∀ P c, IsTopN φ P c (sel P c))
    {m : ℕ} (hm : 1 ≤ m) (G : (Fin m → Population X N) → GenKernelSpace X N)
    {k : Fin (numLevels φ)} (hkt : k < targetLevel φ ε)
    (hk_inh : ∃ P : Population X N, level φ ε P = k)
    (hk_pos : 0 < windowSingleEscapeProb hm φ ε G k)
    (hF_k : ∀ (t : ℕ) (h : Fin (t + 1) → Population X N), level φ ε (h (Fin.last t)) = k →
      F t h (h (Fin.last t)) = genKernelToPMF (G (paddedWindow m h)) (h (Fin.last t))) :
    WindowSojournDomination (adaptivePathLaw ν₀ F M sel) φ ε k.1
      (learningProfile hm φ ε G k) M m := by
  let μ := adaptivePathLaw ν₀ F M sel
  let ρ := learningProfile hm φ ε G k
  have hae_mono : ∀ᵐ ω ∂μ, Monotone (fun t ↦ levelNat φ ε (ω t)) :=
    (monotone_level_and_absorbing_adaptivePathLaw φ ε ν₀ F sel hsel).mono fun _ h ↦ h.1
  obtain ⟨hr_bnds, hrm_pos, hrm_le, hsum⟩ :=
    learningProfile_lift_bounds_and_summable_of_pos hm φ ε hM G hk_inh hk_pos
  have hstep : ∀ (t₀ s : ℕ) (B : Set (ℕ → Population X N)),
      MeasurableSet[Filtration.piLE (t₀ + s)] B →
      B ⊆ {ω | levelHittingTime φ ε (fun t ω ↦ ω t) k.1 ω = (t₀ : WithTop ℕ) ∧
        levelNat φ ε (ω (t₀ + s)) = k.1} →
      μ.real (B ∩ {ω | levelNat φ ε (ω (t₀ + s + 1)) ≤ k.1}) ≤
        (1 - profileLift M ρ (min (s + 1) m)) * μ.real B := by
    intro t₀ s B hB hBsub
    let Ppre : Set (ℕ → Population X N) :=
      {ω | ∀ j ≤ t₀ + s, ∀ j' ≤ j, levelNat φ ε (ω j') ≤ levelNat φ ε (ω j)}
    let B' := B ∩ Ppre
    have hB' : MeasurableSet[Filtration.piLE (t₀ + s)] B' :=
      hB.inter (prefix_mono_set_measurable (t := t₀ + s) φ ε)
    have hae_pre : ∀ᵐ ω ∂μ, ω ∈ Ppre := by
      filter_upwards [hae_mono] with ω hω; intro j _ j' hj'; exact hω hj'
    have hB_ae : B =ᵐ[μ] B' := by
      filter_upwards [hae_pre] with ω hω; exact ⟨fun h ↦ ⟨h, hω⟩, fun h ↦ h.1⟩
    have hB_inter_ae : (B ∩ {ω | levelNat φ ε (ω (t₀ + s + 1)) ≤ k.1}) =ᵐ[μ]
        (B' ∩ {ω | levelNat φ ε (ω (t₀ + s + 1)) ≤ k.1}) := by
      filter_upwards [hae_pre] with ω hω
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hω⟩, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2⟩⟩
    have hB_eq : μ.real B = μ.real B' := congrArg ENNReal.toReal (measure_congr hB_ae)
    have hinter_eq : μ.real (B ∩ {ω | levelNat φ ε (ω (t₀ + s + 1)) ≤ k.1}) =
        μ.real (B' ∩ (fun ω : ℕ → Population X N ↦ ω (t₀ + s + 1)) ⁻¹'
          {P' : Population X N | levelNat φ ε P' ≤ k.1}) :=
      congrArg ENNReal.toReal (measure_congr hB_inter_ae)
    rw [hinter_eq, hB_eq]
    refine adaptivePathLaw_inter_succ_le_real ν₀ F sel (t₀ + s) hB'
      {P' : Population X N | levelNat φ ε P' ≤ k.1} (sub_nonneg.mpr (hr_bnds s).2) fun ω hω ↦ ?_
    have hBω := hBsub hω.1
    have hlt₀ : k.1 ≤ levelNat φ ε (ω t₀) := by
      have hle : levelHittingTime φ ε (fun t ω ↦ ω t) k.1 ω ≤ WithTop.some t₀ :=
        hBω.1 ▸ (WithTop.coe_natCast t₀).le
      rw [levelHittingTime_apply, MeasureTheory.hittingAfter_le_iff] at hle
      obtain ⟨j, ⟨_, hjt⟩, hj⟩ := hle
      exact (Set.mem_Ici.mp hj).trans (hω.2 t₀ (Nat.le_add_right t₀ s) j hjt)
    have hmemW := paddedWindow_mem_profileWindowSet (m := m) φ ε k
      (p := fun i ↦ ω i) hω.2 hlt₀ hBω.2
    have hρ_le := learningProfile_le_pmfSetProb hm φ ε G k hmemW
    have hlast : lastPool hm (paddedWindow m fun i : Fin (t₀ + s + 1) ↦ ω i.1) = ω (t₀ + s) := by
      simpa [Fin.last] using lastPool_paddedWindow hm (fun i : Fin (t₀ + s + 1) ↦ ω i.1)
    rw [hlast] at hρ_le
    have hF_eq : F (t₀ + s) (fun i ↦ ω i.1) (ω (t₀ + s)) =
        genKernelToPMF (G (paddedWindow m fun i : Fin (t₀ + s + 1) ↦ ω i.1)) (ω (t₀ + s)) := by
      simpa [Fin.last] using hF_k (t₀ + s) (fun i ↦ ω i.1) (Fin.ext hBω.2)
    have hcompl_eq :
        (stepPMF M sel (F (t₀ + s) fun i ↦ ω i.1) (ω (t₀ + s))).toMeasure
          {P' : Population X N | levelNat φ ε P' ≤ k.1} =
        1 - (stepPMF M sel (F (t₀ + s) fun i ↦ ω i.1) (ω (t₀ + s))).toMeasure
          {P' : Population X N | k.1 + 1 ≤ levelNat φ ε P'} := by
      have hc : {P' : Population X N | levelNat φ ε P' ≤ k.1} =
          {P' : Population X N | k.1 + 1 ≤ levelNat φ ε P'}ᶜ := by
        ext P'; simp
      rw [hc, measure_compl MeasurableSet.of_discrete (measure_ne_top _ _), measure_univ]
    have hstep_ge := stepPMF_toMeasure_level_ge_succ φ ε M sel (ω (t₀ + s))
      (hsel (ω (t₀ + s))) (F (t₀ + s) (fun i ↦ ω i.1) (ω (t₀ + s))) hkt
    have hbatch_le : profileLift M ρ (min (s + 1) m) ≤
        batchEscapeProb (pmfSetProb (F (t₀ + s) (fun i ↦ ω i.1) (ω (t₀ + s))) (escapeSet φ k))
          M := by
      rw [profileLift_def, ← batchEscapeProb_def, hF_eq]
      exact batchEscapeProb_mono hρ_le (pmfSetProb_le_one _ _) M
    have hle_enn : ENNReal.ofReal (profileLift M ρ (min (s + 1) m)) ≤
        (stepPMF M sel (F (t₀ + s) fun i ↦ ω i.1) (ω (t₀ + s))).toMeasure
          {P' : Population X N | k.1 + 1 ≤ levelNat φ ε P'} :=
      (ENNReal.ofReal_le_ofReal hbatch_le).trans hstep_ge
    rw [hcompl_eq, ENNReal.ofReal_sub 1 (hr_bnds s).1, ENNReal.ofReal_one]
    exact tsub_le_tsub_left hle_enn 1
  obtain ⟨htail, hae, hint, hint_le⟩ := inhomogeneous_sojourn_le μ Filtration.piLE φ ε
    (fun t ω ↦ ω t) Filtration.adapted_piLE k.1 hae_mono
    (fun s ↦ profileLift M ρ (min (s + 1) m)) hr_bnds hsum hstep
  rw [← profileExitTime_eq_tsum hm hrm_pos hrm_le] at hint_le
  exact ⟨htail, hae, hint, hint_le⟩

private theorem adaptivePathLaw_window_sojourn_le [DecidableEq X] (φ : X → ℝ) {ε α : ℝ}
    (hε : 0 ≤ ε) (hM : 1 ≤ M) (ν₀ : Measure (Population X N)) [IsProbabilityMeasure ν₀]
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X))
    (sel : Population X N → (Fin M → X) → Population X N) (hsel : ∀ P c, IsTopN φ P c (sel P c))
    {m : ℕ} (hm : 1 ≤ m) (G : (Fin m → Population X N) → GenKernelSpace X N)
    (hpos : HasWindowUniformPositivity hm α G) {k : Fin (numLevels φ)} (hkt : k < targetLevel φ ε)
    (hk_inh : ∃ P : Population X N, level φ ε P = k)
    (hF_k : ∀ (t : ℕ) (h : Fin (t + 1) → Population X N), level φ ε (h (Fin.last t)) = k →
      F t h (h (Fin.last t)) = genKernelToPMF (G (paddedWindow m h)) (h (Fin.last t))) :
    WindowSojournDomination (adaptivePathLaw ν₀ F M sel) φ ε k.1
      (learningProfile hm φ ε G k) M m :=
  adaptivePathLaw_window_sojourn_le_of_pos φ ε hM ν₀ F sel hsel hm G hkt hk_inh
    (windowSingleEscapeProb_pos hm φ hε G hpos hkt hk_inh) hF_k

private lemma ae_hittingTime_lt_top_of_pos_escape_window [DecidableEq X] {m : ℕ} (hm : 1 ≤ m)
    (φ : X → ℝ) (ε : ℝ) (hM : 1 ≤ M) (P₀ : Population X N)
    (G : (Fin m → Population X N) → GenKernelSpace X N)
    (sel : Population X N → (Fin M → X) → Population X N) (hsel : ∀ P c, IsTopN φ P c (sel P c))
    (hpos_esc : ∀ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
      0 < windowSingleEscapeProb hm φ ε G k) :
    let μ := windowPathLaw hm (Measure.dirac P₀) G M sel
    (∀ᵐ ω ∂μ, hittingTime φ ε (fun t ω ↦ ω t) ω < ⊤) ∧
      (∀ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        (∀ᵐ ω ∂μ, levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω < ⊤) ∧
          Integrable (fun ω ↦ ((levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω).toNat : ℝ)) μ) := by
  intro μ
  let F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X) :=
    fun _ h ↦ genKernelToPMF (G (paddedWindow m h))
  have hμ_eq : μ = adaptivePathLaw (Measure.dirac P₀) F M sel := windowPathLaw_def ..
  have hsoj : ∀ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
      (∀ᵐ ω ∂μ, levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω < ⊤) ∧
      Integrable (fun ω ↦ ((levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω).toNat : ℝ)) μ := fun k hk ↦ by
    have hk' := Finset.mem_Ico.mp hk
    obtain ⟨_, hae, hint, _⟩ := adaptivePathLaw_window_sojourn_le_of_pos φ ε hM (Measure.dirac P₀)
      F sel hsel hm G hk'.2 (exists_population_at_level_of_le φ ε hk'.1 hk'.2.le)
      (hpos_esc k hk) fun _ _ _ ↦ rfl
    rw [← hμ_eq] at hae hint; exact ⟨hae, hint⟩
  have hae_all : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
      levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω < ⊤ :=
    (ae_ball_iff (Finset.Ico (level φ ε P₀) (targetLevel φ ε)).countable_toSet).mpr
      fun k hk ↦ (hsoj k hk).1
  have hae_init : ∀ᵐ ω ∂μ, ω 0 = P₀ := hμ_eq ▸ ae_init_of_adaptivePathLaw P₀ F sel
  have hae_mono : ∀ᵐ ω ∂μ, Monotone (fun t ↦ levelNat φ ε (ω t)) := by
    rw [hμ_eq]
    exact (monotone_level_and_absorbing_adaptivePathLaw φ ε (Measure.dirac P₀) F sel hsel).mono
      fun _ h ↦ h.1
  refine ⟨?_, hsoj⟩
  filter_upwards [hae_init, hae_mono, hae_all] with ω h0 hmo hsoj_all
  by_contra hnot
  have htop : hittingTime φ ε (fun t ω ↦ ω t) ω = ⊤ := top_unique (not_lt.mp hnot)
  have hcov : (Set.univ : Set ℕ) ⊆
      ⋃ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε), {t : ℕ | levelNat φ ε (ω t) = k.1} :=
    fun t _ ↦ Set.mem_biUnion (Finset.mem_Ico.mpr
      ⟨Fin.le_def.mpr (by rw [← h0]; exact hmo (Nat.zero_le t)),
       (mem_OmegaTrans_iff_level_lt (ω t)).mp (by
         simpa using MeasureTheory.hittingAfter_eq_top_iff.mp htop t (Nat.zero_le t))⟩) rfl
  exact Set.infinite_univ (((Finset.Ico (level φ ε P₀) (targetLevel φ ε)).finite_toSet.biUnion
    fun k hk ↦ Set.encard_lt_top_iff.mp (by simpa [levelSojourn_apply] using hsoj_all k hk)).subset
    hcov)

/-- Expectation of finite `hittingTime` on `adaptivePathLaw (Measure.dirac P₀)` decomposes into
the sum of expected level sojourns over `Finset.Ico (level φ ε P₀) (targetLevel φ ε)`. -/
theorem adaptivePathLaw_hittingTime_integral_eq_sum_sojourn [DecidableEq X] (φ : X → ℝ)
    (ε : ℝ) (P₀ : Population X N)
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X))
    (sel : Population X N → (Fin M → X) → Population X N) (hsel : ∀ P c, IsTopN φ P c (sel P c))
    (hae_fin : ∀ᵐ ω ∂(adaptivePathLaw (Measure.dirac P₀) F M sel),
      hittingTime φ ε (fun t ω ↦ ω t) ω < ⊤)
    (hint : ∀ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
      Integrable (fun ω ↦ ((levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω).toNat : ℝ))
        (adaptivePathLaw (Measure.dirac P₀) F M sel)) :
    ∫ ω, (ENat.toNat (hittingTime φ ε (fun t ω ↦ ω t) ω) : ℝ)
        ∂(adaptivePathLaw (Measure.dirac P₀) F M sel) =
      ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        ∫ ω, ((levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω).toNat : ℝ)
          ∂(adaptivePathLaw (Measure.dirac P₀) F M sel) := by
  let μ := adaptivePathLaw (Measure.dirac P₀) F M sel
  let Pseq : ℕ → (ℕ → Population X N) → Population X N := fun t ω ↦ ω t
  have hae_init : ∀ᵐ ω ∂μ, ω 0 = P₀ := ae_init_of_adaptivePathLaw P₀ F sel
  have hae_mono : ∀ᵐ ω ∂μ, Monotone (fun t ↦ levelNat φ ε (ω t)) :=
    (monotone_level_and_absorbing_adaptivePathLaw φ ε (Measure.dirac P₀) F sel hsel).mono
      fun _ h ↦ h.1
  have hae_sum : (fun ω ↦ (ENat.toNat (hittingTime φ ε Pseq ω) : ℝ)) =ᵐ[μ]
      fun ω ↦ ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        ((levelSojourn φ ε Pseq k.1 ω).toNat : ℝ) := by
    filter_upwards [hae_init, hae_mono, hae_fin] with ω h0 hm_ω hf
    have heq := hittingTime_eq_sum_levelSojourn (Ω := ℕ → Population X N) φ ε Pseq ω hm_ω hf
    rw [show Pseq 0 ω = P₀ from h0] at heq; rw [heq]; symm
    rw [sum_Ico_fin_eq_sum_Ico_nat (level φ ε P₀) (targetLevel φ ε)]
    exact Finset.sum_congr rfl fun k hk ↦ by
      simp [Fin.ofNat, Nat.mod_eq_of_lt ((Finset.mem_Ico.mp hk).2.trans (targetLevel φ ε).isLt)]
  have hint_sum : ∀ s : Finset (Fin (numLevels φ)),
      (∀ k ∈ s, Integrable (fun ω ↦ ((levelSojourn φ ε Pseq k.1 ω).toNat : ℝ)) μ) →
      Integrable (fun ω ↦ ∑ k ∈ s, ((levelSojourn φ ε Pseq k.1 ω).toNat : ℝ)) μ ∧
        ∫ ω, (∑ k ∈ s, ((levelSojourn φ ε Pseq k.1 ω).toNat : ℝ)) ∂μ =
          ∑ k ∈ s, ∫ ω, ((levelSojourn φ ε Pseq k.1 ω).toNat : ℝ) ∂μ := by
    intro s; induction s using Finset.cons_induction with
    | empty => intro _; simp
    | cons a s _ ih =>
      intro hs
      obtain ⟨hint_s, heq_s⟩ := ih fun k hk ↦ hs k (Finset.mem_cons_of_mem hk)
      have ha := hs a (Finset.mem_cons_self a s)
      simp_rw [Finset.sum_cons]
      exact ⟨ha.add hint_s, by rw [integral_add ha hint_s, heq_s]⟩
  rw [integral_congr_ae hae_sum,
    (hint_sum (Finset.Ico (level φ ε P₀) (targetLevel φ ε)) hint).2]

/-- Levelwise inhomogeneous sojourn domination for any `m`-step window law. -/
theorem nm_sojourn_adaptive [DecidableEq X] {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) {ε α : ℝ}
    (hε : 0 ≤ ε) (hM : 1 ≤ M) (ν₀ : Measure (Population X N)) [IsProbabilityMeasure ν₀]
    (G : (Fin m → Population X N) → GenKernelSpace X N)
    (sel : Population X N → (Fin M → X) → Population X N)
    (hsel : ∀ P c, IsTopN φ P c (sel P c)) (hpos : HasWindowUniformPositivity hm α G)
    {k : Fin (numLevels φ)} (hkt : k < targetLevel φ ε)
    (hk_inh : ∃ P : Population X N, level φ ε P = k) :
    let F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X) :=
      fun _ h ↦ genKernelToPMF (G (paddedWindow m h))
    let μ := adaptivePathLaw ν₀ F M sel
    let ρ := learningProfile hm φ ε G k
    (∀ s : ℕ, μ.real {ω | (s : ℕ∞) < levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω} ≤
        ∏ i ∈ Finset.range s, (1 - profileLift M ρ (min (i + 1) m))) ∧
      (∀ᵐ ω ∂μ, levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω < ⊤) ∧
      Integrable (fun ω ↦ ((levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω).toNat : ℝ)) μ ∧
      (∫ ω, ((levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω).toNat : ℝ) ∂μ ≤
        profileExitTime ρ M m) :=
  adaptivePathLaw_window_sojourn_le φ hε hM ν₀ _ sel hsel hm G hpos hkt hk_inh fun _ _ _ ↦ rfl

/-- Inhomogeneous sojourn domination on `windowPathLaw hm ν₀ G M sel`. -/
theorem nm_sojourn [DecidableEq X] {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) {ε α : ℝ} (hε : 0 ≤ ε)
    (hM : 1 ≤ M) (ν₀ : Measure (Population X N)) [IsProbabilityMeasure ν₀]
    (G : (Fin m → Population X N) → GenKernelSpace X N)
    (sel : Population X N → (Fin M → X) → Population X N)
    (hsel : ∀ P c, IsTopN φ P c (sel P c)) (hpos : HasWindowUniformPositivity hm α G)
    {k : Fin (numLevels φ)} (hkt : k < targetLevel φ ε)
    (hk_inh : ∃ P : Population X N, level φ ε P = k) :
    let μ := windowPathLaw hm ν₀ G M sel
    let ρ := learningProfile hm φ ε G k
    (∀ s : ℕ, μ.real {ω | (s : ℕ∞) < levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω} ≤
        ∏ i ∈ Finset.range s, (1 - profileLift M ρ (min (i + 1) m))) ∧
      (∀ᵐ ω ∂μ, levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω < ⊤) ∧
      Integrable (fun ω ↦ ((levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω).toNat : ℝ)) μ ∧
      (∫ ω, ((levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω).toNat : ℝ) ∂μ ≤
        profileExitTime ρ M m) := by
  dsimp only; rw [windowPathLaw_def]
  exact nm_sojourn_adaptive hm φ hε hM ν₀ G sel hsel hpos hkt hk_inh

/-- Non-monotone layered exit-time theorem: without Assumption `ass:mono`,
the $m$-step window algorithm satisfies
$\mathbb{E}[\tau_\varepsilon \mid P_0] \le \sum_{k=\ell(P_0)}^{K(\varepsilon)-1} T_k(m)$. -/
theorem nm_exit [DecidableEq X] {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) {ε α : ℝ} (hε : 0 ≤ ε)
    (hM : 1 ≤ M) (P₀ : Population X N) (G : (Fin m → Population X N) → GenKernelSpace X N)
    (sel : Population X N → (Fin M → X) → Population X N)
    (hsel : ∀ P c, IsTopN φ P c (sel P c)) (hpos : HasWindowUniformPositivity hm α G) :
    let μ := windowPathLaw hm (Measure.dirac P₀) G M sel
    ∫ ω, (ENat.toNat (hittingTime φ ε (fun t ω ↦ ω t) ω) : ℝ) ∂μ ≤
      ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        profileExitTime (learningProfile hm φ ε G k) M m := by
  dsimp only
  have hae_fin : ∀ᵐ ω ∂(windowPathLaw hm (Measure.dirac P₀) G M sel),
      hittingTime φ ε (fun t ω ↦ ω t) ω < ⊤ :=
    (window_conv hm φ hε hM (Measure.dirac P₀) G sel hsel hpos).2.2.2.1
  have hper : ∀ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
      Integrable (fun ω ↦ ((levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω).toNat : ℝ))
        (windowPathLaw hm (Measure.dirac P₀) G M sel) ∧
      (∫ ω, ((levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω).toNat : ℝ)
          ∂(windowPathLaw hm (Measure.dirac P₀) G M sel) ≤
        profileExitTime (learningProfile hm φ ε G k) M m) := fun k hk ↦ by
    rw [Finset.mem_Ico] at hk
    obtain ⟨_, _, hint_k, hle_k⟩ := nm_sojourn hm φ hε hM (Measure.dirac P₀) G sel hsel hpos
      hk.2 (exists_population_at_level_of_le φ ε hk.1 hk.2.le)
    exact ⟨hint_k, hle_k⟩
  rw [windowPathLaw_def, adaptivePathLaw_hittingTime_integral_eq_sum_sojourn φ ε P₀ _ sel hsel
    (by simpa [windowPathLaw_def] using hae_fin) fun k hk ↦ by
      simpa [windowPathLaw_def] using (hper k hk).1]
  exact Finset.sum_le_sum fun k hk ↦ by simpa [windowPathLaw_def] using (hper k hk).2

/-- Comparison of `T_k(m)` with `1 / p_k^m`: for every inhabited
transient level `k < K(ε)`, $T_k(m) \le 1 / p_k^m$. -/
theorem profileExitTime_learningProfile_le_inv_windowBatchEscapeProb {m : ℕ} (hm : 1 ≤ m)
    (φ : X → ℝ) {ε α : ℝ} (hε : 0 ≤ ε) {M : ℕ} (hM : 1 ≤ M)
    (G : (Fin m → Population X N) → GenKernelSpace X N) (hpos : HasWindowUniformPositivity hm α G)
    {k : Fin (numLevels φ)} (hkt : k < targetLevel φ ε)
    (hk_inh : ∃ P : Population X N, level φ ε P = k) :
    profileExitTime (learningProfile hm φ ε G k) M m ≤ 1 / windowBatchEscapeProb hm φ ε G M k := by
  let ρ := learningProfile hm φ ε G k
  let p := windowBatchEscapeProb hm φ ε G M k
  obtain ⟨_, hρm_pos, hρm_le, hsum_L⟩ :=
    learningProfile_lift_bounds_and_summable hm φ hε hM G hpos hkt hk_inh
  have hq_pos := windowSingleEscapeProb_pos hm φ hε G hpos hkt hk_inh
  have hq_le1 := windowSingleEscapeProb_le_one hm φ ε G k
  have hp_pos : 0 < p := by
    rw [show p = batchEscapeProb (windowSingleEscapeProb hm φ ε G k) M from
      windowBatchEscapeProb_def ..]
    exact batchEscapeProb_pos hq_pos hq_le1 hM
  have hp_le1 : p ≤ 1 := by
    rw [show p = batchEscapeProb (windowSingleEscapeProb hm φ ε G k) M from
      windowBatchEscapeProb_def ..]
    exact batchEscapeProb_le_one hq_le1 M
  have hsum_R : Summable (fun s : ℕ ↦ (1 - p) ^ s) :=
    summable_geometric_of_lt_one (sub_nonneg.mpr hp_le1) (by linarith)
  have htsum_R : (∑' s : ℕ, (1 - p) ^ s) = 1 / p := by
    rw [tsum_geometric_of_lt_one (sub_nonneg.mpr hp_le1) (by linarith), one_div]; ring_nf
  rw [profileExitTime_eq_tsum hm hρm_pos hρm_le, ← htsum_R]
  refine hsum_L.tsum_le_tsum (fun s ↦ ?_) hsum_R
  rw [show (1 - p) ^ s = ∏ _i ∈ Finset.range s, (1 - p) by simp]
  refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ ?_
  · rw [profileLift_def, sub_sub_cancel]
    exact pow_nonneg (sub_nonneg.mpr (learningProfile_le_one hm φ ε G k _ hk_inh)) M
  · have hle := windowBatchEscapeProb_le_learningProfileLift hm φ ε G M hk_inh
      (Nat.le_min.mpr ⟨by omega, hm⟩ : 1 ≤ min (i + 1) m)
    rw [learningProfileLift_def] at hle
    exact sub_le_sub_left hle 1

/-- Non-monotone layered exit-time bound is never weaker than the monotone-free worst-case
window bound `thm:m-htb`. -/
theorem nm_exit_le_windowLayeredBound {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) {ε α : ℝ} (hε : 0 ≤ ε)
    {M : ℕ} (hM : 1 ≤ M) (P₀ : Population X N) (G : (Fin m → Population X N) → GenKernelSpace X N)
    (hpos : HasWindowUniformPositivity hm α G) :
    ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        profileExitTime (learningProfile hm φ ε G k) M m ≤
      ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        1 / windowBatchEscapeProb hm φ ε G M k := by
  refine Finset.sum_le_sum fun k hk ↦ ?_; rw [Finset.mem_Ico] at hk
  exact profileExitTime_learningProfile_le_inv_windowBatchEscapeProb hm φ hε hM G hpos hk.2
    (exists_population_at_level_of_le φ ε hk.1 hk.2.le)

/-- Strict tightness: whenever $1 \le M$ and the learning profile at
level $k$ is non-constant on $\{1, \dots, m\}$, we have strict inequality $T_k(m) < 1 / p_k^m$. -/
theorem profileExitTime_learningProfile_lt_inv_windowBatchEscapeProb {m : ℕ} (hm : 1 ≤ m)
    (φ : X → ℝ) {ε α : ℝ} (hε : 0 ≤ ε) {M : ℕ} (hM : 1 ≤ M)
    (G : (Fin m → Population X N) → GenKernelSpace X N) (hpos : HasWindowUniformPositivity hm α G)
    {k : Fin (numLevels φ)} (hkt : k < targetLevel φ ε)
    (hk_inh : ∃ P : Population X N, level φ ε P = k)
    (hnc : ∃ j₁ ∈ Finset.Icc 1 m, ∃ j₂ ∈ Finset.Icc 1 m,
      learningProfile hm φ ε G k j₁ ≠ learningProfile hm φ ε G k j₂) :
    profileExitTime (learningProfile hm φ ε G k) M m < 1 / windowBatchEscapeProb hm φ ε G M k := by
  let ρ := learningProfile hm φ ε G k
  let p := windowBatchEscapeProb hm φ ε G M k
  obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := hnc
  have hq_le₁ := windowSingleEscapeProb_le_learningProfile hm φ ε G hk_inh (Finset.mem_Icc.mp hj₁).1
  have hq_le₂ := windowSingleEscapeProb_le_learningProfile hm φ ε G hk_inh (Finset.mem_Icc.mp hj₂).1
  have hstrict : ∃ j₀ ∈ Finset.Icc 1 m, windowSingleEscapeProb hm φ ε G k < ρ j₀ := by
    rcases eq_or_lt_of_le hq_le₁ with h1 | h1
    · exact ⟨j₂, hj₂, lt_of_le_of_ne hq_le₂ (fun heq ↦ hne (h1.symm.trans heq))⟩
    · exact ⟨j₁, hj₁, h1⟩
  obtain ⟨j₀, hj₀_mem, hj₀_lt⟩ := hstrict
  have hj₀_bnds := Finset.mem_Icc.mp hj₀_mem
  have hq_lt1 : windowSingleEscapeProb hm φ ε G k < 1 :=
    hj₀_lt.trans_le (learningProfile_le_one hm φ ε G k j₀ hk_inh)
  have hq_pos := windowSingleEscapeProb_pos hm φ hε G hpos hkt hk_inh
  have hp_pos : 0 < p := by
    rw [show p = batchEscapeProb (windowSingleEscapeProb hm φ ε G k) M from
      windowBatchEscapeProb_def ..]
    exact batchEscapeProb_pos hq_pos hq_lt1.le hM
  have hp_lt1 : p < 1 := by
    rw [show p = batchEscapeProb (windowSingleEscapeProb hm φ ε G k) M from
      windowBatchEscapeProb_def .., batchEscapeProb_def, sub_lt_self_iff]
    exact pow_pos (sub_pos.mpr hq_lt1) M
  have hp_lift_lt : p < profileLift M ρ j₀ := by
    rw [show p = batchEscapeProb (windowSingleEscapeProb hm φ ε G k) M from
      windowBatchEscapeProb_def .., batchEscapeProb_def, profileLift_def, sub_lt_sub_iff_left]
    exact pow_lt_pow_left₀ (sub_lt_sub_left hj₀_lt 1)
      (sub_nonneg.mpr (learningProfile_le_one hm φ ε G k j₀ hk_inh)) (Nat.ne_of_gt hM)
  obtain ⟨_, hρm_pos, hρm_le, hsum_L⟩ :=
    learningProfile_lift_bounds_and_summable hm φ hε hM G hpos hkt hk_inh
  have hsum_R : Summable (fun s : ℕ ↦ (1 - p) ^ s) :=
    summable_geometric_of_lt_one (sub_nonneg.mpr hp_lt1.le) (by linarith)
  have htsum_R : (∑' s : ℕ, (1 - p) ^ s) = 1 / p := by
    rw [tsum_geometric_of_lt_one (sub_nonneg.mpr hp_lt1.le) (by linarith), one_div]; ring_nf
  have hterm_le : ∀ s : ℕ,
      (∏ i ∈ Finset.range s, (1 - profileLift M ρ (min (i + 1) m))) ≤ (1 - p) ^ s := fun s ↦ by
    rw [show (1 - p) ^ s = ∏ _i ∈ Finset.range s, (1 - p) by simp]
    refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ ?_
    · rw [profileLift_def, sub_sub_cancel]
      exact pow_nonneg (sub_nonneg.mpr (learningProfile_le_one hm φ ε G k _ hk_inh)) M
    · have hle := windowBatchEscapeProb_le_learningProfileLift hm φ ε G M hk_inh
        (Nat.le_min.mpr ⟨by omega, hm⟩ : 1 ≤ min (i + 1) m)
      rw [learningProfileLift_def] at hle
      exact sub_le_sub_left hle 1
  have hterm_strict :
      (∏ i ∈ Finset.range j₀, (1 - profileLift M ρ (min (i + 1) m))) < (1 - p) ^ j₀ := by
    obtain ⟨jpred, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j₀ ≠ 0)
    rw [Finset.prod_range_succ, pow_succ, Nat.min_eq_left hj₀_bnds.2]
    have hfac_lt : 1 - profileLift M ρ (jpred + 1) < 1 - p := sub_lt_sub_left hp_lift_lt 1
    have hfac_nn : 0 ≤ 1 - profileLift M ρ (jpred + 1) := by
      rw [profileLift_def, sub_sub_cancel]
      exact pow_nonneg (sub_nonneg.mpr (learningProfile_le_one hm φ ε G k _ hk_inh)) M
    have hpref_le := hterm_le jpred
    have hp1_pos : 0 < (1 - p) ^ jpred := pow_pos (sub_pos.mpr hp_lt1) jpred
    rcases eq_or_lt_of_le (show 0 ≤ ∏ i ∈ Finset.range jpred,
        (1 - profileLift M ρ (min (i + 1) m)) from Finset.prod_nonneg fun i _ ↦ by
      rw [profileLift_def, sub_sub_cancel]
      exact pow_nonneg (sub_nonneg.mpr (learningProfile_le_one hm φ ε G k _ hk_inh)) M) with
      hzero | hpos_pref
    · rw [← hzero, zero_mul]; exact mul_pos hp1_pos (sub_pos.mpr hp_lt1)
    · calc (∏ i ∈ Finset.range jpred, (1 - profileLift M ρ (min (i + 1) m))) *
            (1 - profileLift M ρ (jpred + 1))
          ≤ (1 - p) ^ jpred * (1 - profileLift M ρ (jpred + 1)) :=
            mul_le_mul_of_nonneg_right hpref_le hfac_nn
        _ < (1 - p) ^ jpred * (1 - p) := mul_lt_mul_of_pos_left hfac_lt hp1_pos
  rw [profileExitTime_eq_tsum hm hρm_pos hρm_le, ← htsum_R]
  exact hsum_L.tsum_lt_tsum hterm_le hterm_strict hsum_R

end NonMonotoneExitTime

/-! ### 3. Exactness under composition-homogeneity -/

section CompositionHomogeneousExactness

variable {X : Type*} [Fintype X] [Nonempty X] {N M : ℕ} [NeZero N]

/-- Composition-homogeneity: for every $1 \le j \le m$, every window in
$\mathcal{W}_k(j)$ has exact single-proposal escape probability equal to $\rho_k(j)$. -/
def IsCompositionHomogeneous {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) (ε : ℝ)
    (G : (Fin m → Population X N) → GenKernelSpace X N) (k : Fin (numLevels φ)) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ m → ∀ S ∈ profileWindowSet (X := X) (N := N) (m := m) φ ε k j,
    pmfSetProb (genKernelToPMF (G S) (lastPool hm S)) (escapeSet φ k) =
      learningProfile hm φ ε G k j

lemma isCompositionHomogeneous_iff {m : ℕ} {hm : 1 ≤ m} {φ : X → ℝ} {ε : ℝ}
    {G : (Fin m → Population X N) → GenKernelSpace X N} {k : Fin (numLevels φ)} :
    IsCompositionHomogeneous hm φ ε G k ↔
      ∀ j : ℕ, 1 ≤ j → j ≤ m → ∀ S ∈ profileWindowSet (X := X) (N := N) (m := m) φ ε k j,
        pmfSetProb (genKernelToPMF (G S) (lastPool hm S)) (escapeSet φ k) =
          learningProfile hm φ ε G k j := (Iff.rfl)

/-- Pathwise no-level-skipping condition: levels increase by at most
$1$ per round while below $K(\varepsilon)$. -/
def NoLevelSkipping (φ : X → ℝ) (ε : ℝ) (Pseq : ℕ → (ℕ → Population X N) → Population X N)
    (μ : Measure (ℕ → Population X N)) : Prop :=
  ∀ t : ℕ, ∀ᵐ ω ∂μ, levelNat φ ε (Pseq (t + 1) ω) ≤ levelNat φ ε (Pseq t ω) + 1

lemma noLevelSkipping_iff {φ : X → ℝ} {ε : ℝ}
    {Pseq : ℕ → (ℕ → Population X N) → Population X N} {μ : Measure (ℕ → Population X N)} :
    NoLevelSkipping φ ε Pseq μ ↔
      ∀ t : ℕ, ∀ᵐ ω ∂μ, levelNat φ ε (Pseq (t + 1) ω) ≤ levelNat φ ε (Pseq t ω) + 1 := (Iff.rfl)

/-- Under elitism `IsTopN`, for `level φ ε P = k < K(ε)`, the probability of staying at level
`≤ k` in one round equals `(1 - pmfSetProb (p P) (escapeSet φ k)) ^ M` with equality. -/
theorem stepPMF_toMeasure_level_le_eq [DecidableEq X] (φ : X → ℝ) (ε : ℝ) (M : ℕ)
    (sel : Population X N → (Fin M → X) → Population X N) {P : Population X N}
    (hsel : ∀ c : Fin M → X, IsTopN φ P c (sel P c)) (p : Population X N → PMF X)
    {k : Fin (numLevels φ)} (hk : k < targetLevel φ ε) (hP : level φ ε P = k) :
    (stepPMF M sel p P).toMeasure
        {P' : Population X N | levelNat φ ε P' ≤ k.1} =
      ENNReal.ofReal ((1 - pmfSetProb (p P) (escapeSet φ k)) ^ M) := by
  have hrk : eliteRank φ P = k := by
    by_contra hne; rw [level_def] at hP
    rcases le_total (targetLevel φ ε) (eliteRank φ P) with hge | hlt
    · rw [min_eq_left hge] at hP; exact hk.ne hP.symm
    · rw [min_eq_right hlt] at hP; exact hne hP
  have hfitP : eliteFitness φ P = levelVal φ k := by rw [← hrk, levelVal_eliteRank]
  have hpre : sel P ⁻¹' {P' : Population X N | levelNat φ ε P' ≤ k.1} =
      {c : Fin M → X | ∀ i : Fin M, c i ∉ escapeSet φ k} := by
    ext c; simp only [Set.mem_preimage, Set.mem_ofPred_eq, mem_escapeSet_iff, not_lt]
    constructor
    · intro hle i
      have hrk' : eliteRank φ (sel P c) < targetLevel φ ε := by
        by_contra! hge; have hle' : (targetLevel φ ε).1 ≤ levelNat φ ε (sel P c) := by
          rw [levelNat_def, level_def, min_eq_left hge]
        exact absurd hk (not_lt.mpr (hle'.trans hle))
      have hsel_eq : eliteFitness φ (sel P c) ≤ levelVal φ k := by
        rw [← levelVal_eliteRank φ (sel P c), levelVal_le_iff]
        have heq : level φ ε (sel P c) = eliteRank φ (sel P c) := by
          rw [level_def, min_eq_right hrk'.le]
        exact heq ▸ hle
      exact (apply_le_eliteFitness_of_isTopN (hsel c) i).trans hsel_eq
    · intro hall
      have hmax_le : eliteFitness φ (sel P c) ≤ levelVal φ k := by
        rw [eliteFitness_eq_max_of_isTopN (hsel c)]
        refine Finset.sup'_le _ _ fun x hx ↦ ?_
        rcases Finset.mem_union.mp hx with hxP | hxC
        · exact (le_eliteFitness φ hxP).trans hfitP.le
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hxC; exact hall i
      exact (level_le_eliteRank φ ε (sel P c)).trans
        (levelVal_le_iff.mp (by rw [levelVal_eliteRank]; exact hmax_le))
  rw [stepPMF_def, PMF.toMeasure_apply_eq_toOuterMeasure, PMF.toOuterMeasure_map_apply,
    hpre, prodPMF_outer_forall_notMem, ← ofReal_pmfSetProb (p P) (escapeSet φ k),
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (pmfSetProb_nonneg (p P) _),
    ← ENNReal.ofReal_pow (sub_nonneg.mpr (pmfSetProb_le_one (p P) _))]

/-- Discrete intermediate-value property: a sequence starting at `k₀` with steps
`L (t + 1) ≤ L t + 1` that eventually reaches `K` visits every intermediate value `k ∈ [k₀, K)`.
-/
lemma visited_level_of_noLevelSkipping {k₀ K : ℕ} {L : ℕ → ℕ} (h0 : L 0 = k₀)
    (hstep : ∀ t : ℕ, L (t + 1) ≤ L t + 1) (hfin : ∃ T : ℕ, K ≤ L T)
    {k : ℕ} (hk_lo : k₀ ≤ k) (hk_hi : k < K) : ∃ t : ℕ, L t = k := by
  obtain ⟨T, hT⟩ := hfin
  induction k, hk_lo using Nat.le_induction with
  | base => exact ⟨0, h0⟩
  | @succ j hj _ =>
    have hnot : ¬ ∀ u : ℕ, L u ≤ j := by
      intro hall; have := hall T; omega
    push Not at hnot; obtain ⟨u, hu⟩ := hnot
    have hex : ∃ m : ℕ, j + 1 ≤ L m := ⟨u, hu⟩
    let t' := Nat.find hex
    have ht' : j + 1 ≤ L t' := Nat.find_spec hex
    have ht'_pos : 0 < t' := by
      by_contra hzero
      have ht0 : t' = 0 := by omega
      have hLt0 : L t' = k₀ := ht0 ▸ h0
      omega
    obtain ⟨p, hp_eq⟩ := Nat.exists_eq_succ_of_ne_zero ht'_pos.ne'
    have hplt : p < t' := by omega
    have hp_not : ¬ j + 1 ≤ L p := Nat.find_min hex hplt
    have hp_ge : j + 1 ≤ L (p + 1) := by simpa [hp_eq] using ht'
    have hp_le : L (p + 1) ≤ L p + 1 := hstep p
    exact ⟨p + 1, by omega⟩

/-- Tail-sum expectation identity for an a.s. finite `ℕ∞`-valued random variable `N`. -/
lemma expectation_enat_sojourn_eq_tsum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (N : Ω → ℕ∞) (hN : ∀ s : ℕ, MeasurableSet {ω | (s : ℕ∞) < N ω})
    (hfin : ∀ᵐ ω ∂μ, N ω < ⊤) (a : ℕ → ℝ) (ha0 : ∀ s, 0 ≤ a s) (ha_sum : Summable a)
    (htail : ∀ s : ℕ, μ.real {ω | (s : ℕ∞) < N ω} = a s) :
    ∫ ω, ((N ω).toNat : ℝ) ∂μ = ∑' s : ℕ, a s := by
  have hlint_eq : ∫⁻ ω, ((N ω).toNat : ℝ≥0∞) ∂μ = ∑' s : ℕ, μ {ω | (s : ℕ∞) < N ω} := by
    have hae_sum : (fun ω ↦ ((N ω).toNat : ℝ≥0∞)) =ᵐ[μ] fun ω ↦
        ∑' s : ℕ, ({ω' : Ω | (s : ℕ∞) < N ω'}).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
      filter_upwards [hfin] with ω hω
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hω.ne
      have hto : (N ω).toNat = n := by rw [← hn]; exact ENat.toNat_natCast n
      have hterm : ∀ s : ℕ, ({ω' : Ω | (s : ℕ∞) < N ω'}).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) ω = if s < n then (1 : ℝ≥0∞) else 0 := fun s ↦ by
        by_cases hsn : s < n <;> simp [Set.indicator, ← hn, hsn]
      simp_rw [hterm, hto]
      rw [tsum_eq_sum (s := Finset.range n) (fun s hs ↦ by simp [Finset.mem_range.not.mp hs]),
        Finset.sum_congr rfl (fun s hs ↦ ite_eq_left_iff.mpr fun h ↦
          absurd (Finset.mem_range.mp hs) h),
        Finset.sum_const, Finset.card_range, nsmul_one]
    rw [lintegral_congr_ae hae_sum,
      lintegral_tsum fun s ↦ (measurable_const.indicator (hN s)).aemeasurable]
    exact tsum_congr fun s ↦ lintegral_indicator_one (hN s)
  have hlint_val : ∫⁻ ω, ((N ω).toNat : ℝ≥0∞) ∂μ = ENNReal.ofReal (∑' s : ℕ, a s) := by
    rw [hlint_eq, ENNReal.ofReal_tsum_of_nonneg ha0 ha_sum]
    exact tsum_congr fun s ↦ by rw [← htail s, MeasureTheory.ofReal_measureReal]
  have hmeas_nat : Measurable (fun ω ↦ (N ω).toNat) := by
    intro S _
    rw [show (fun ω ↦ (N ω).toNat) ⁻¹' S = ⋃ n ∈ S, {ω : Ω | (N ω).toNat = n} by ext ω; simp]
    refine MeasurableSet.biUnion (Set.to_countable S) fun n _ ↦ ?_
    cases n with
    | zero =>
      have heq : {ω : Ω | (N ω).toNat = 0} = {ω : Ω | (0 : ℕ∞) < N ω}ᶜ ∪ {ω : Ω | N ω = ⊤} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, not_lt]
        by_cases h : N ω = ⊤
        · rw [h]; exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ENat.toNat_top⟩
        · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp h
          rw [← hk, ENat.toNat_natCast]
          exact ⟨fun hk0 ↦ Or.inl (by simp [hk0]), fun h' ↦ by
            rcases h' with hle | htop
            · exact Nat.eq_zero_of_le_zero (by exact_mod_cast hle)
            · exact absurd htop (ENat.natCast_ne_top k)⟩
      have htop : {ω : Ω | N ω = ⊤} = ⋂ s : ℕ, {ω : Ω | (s : ℕ∞) < N ω} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        exact ⟨fun h s ↦ h ▸ ENat.natCast_lt_top s, fun h ↦ by
          by_contra hne; obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
          have := h m; rw [← hm, Nat.cast_lt] at this; exact lt_irrefl m this⟩
      rw [heq, htop]; exact (hN 0).compl.union (MeasurableSet.iInter hN)
    | succ m =>
      have heq : {ω : Ω | (N ω).toNat = m + 1} =
          {ω : Ω | (m : ℕ∞) < N ω} \ {ω : Ω | ((m + 1 : ℕ) : ℕ∞) < N ω} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_lt]
        by_cases h : N ω = ⊤
        · rw [h]; simp
        · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp h
          rw [← hk, ENat.toNat_natCast, Nat.cast_lt, Nat.cast_le]; omega
      rw [heq]; exact (hN m).diff (hN (m + 1))
  have hmeas_real : Measurable (fun ω ↦ ((N ω).toNat : ℝ)) :=
    (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp hmeas_nat
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
    hmeas_real.aestronglyMeasurable]
  have heq : (fun ω ↦ ENNReal.ofReal ((N ω).toNat : ℝ)) = fun ω ↦ ((N ω).toNat : ℝ≥0∞) := by
    ext ω; simp
  rw [heq, hlint_val, ENNReal.toReal_ofReal (tsum_nonneg ha0)]

/-- Exact sojourn expectation under composition-homogeneity, no-skipping, and per-level positive
escape. -/
theorem nm_exact_sojourn [DecidableEq X] {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) (ε : ℝ)
    (hM : 1 ≤ M) (P₀ : Population X N) (G : (Fin m → Population X N) → GenKernelSpace X N)
    (sel : Population X N → (Fin M → X) → Population X N) (hsel : ∀ P c, IsTopN φ P c (sel P c))
    (hpos_esc : ∀ j ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
      0 < windowSingleEscapeProb hm φ ε G j)
    {k : Fin (numLevels φ)} (hk0 : level φ ε P₀ ≤ k) (hkt : k < targetLevel φ ε)
    (hcomp : IsCompositionHomogeneous hm φ ε G k)
    (hnonskip : NoLevelSkipping φ ε (fun t ω ↦ ω t) (windowPathLaw hm (Measure.dirac P₀) G M sel)) :
    let μ := windowPathLaw hm (Measure.dirac P₀) G M sel
    let ρ := learningProfile hm φ ε G k
    (∀ s : ℕ, μ.real {ω | (s : ℕ∞) < levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω} =
        ∏ i ∈ Finset.range s, (1 - profileLift M ρ (min (i + 1) m))) ∧
      (∫ ω, ((levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω).toNat : ℝ) ∂μ =
        profileExitTime ρ M m) := by
  intro μ ρ
  let F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X) :=
    fun _ h ↦ genKernelToPMF (G (paddedWindow m h))
  have hk_inh := exists_population_at_level_of_le φ ε hk0 hkt.le
  have hk_mem : k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε) := Finset.mem_Ico.mpr ⟨hk0, hkt⟩
  have hae_init : ∀ᵐ ω ∂μ, ω 0 = P₀ := by
    rw [show μ = adaptivePathLaw (Measure.dirac P₀) F M sel from windowPathLaw_def ..]
    exact ae_init_of_adaptivePathLaw P₀ F sel
  have hae_mono : ∀ᵐ ω ∂μ, Monotone (fun t ↦ levelNat φ ε (ω t)) := by
    rw [show μ = adaptivePathLaw (Measure.dirac P₀) F M sel from windowPathLaw_def ..]
    exact (monotone_level_and_absorbing_adaptivePathLaw φ ε (Measure.dirac P₀) F sel hsel).mono
      fun _ h ↦ h.1
  obtain ⟨hae_fin, hsoj_all⟩ :=
    ae_hittingTime_lt_top_of_pos_escape_window hm φ ε hM P₀ G sel hsel hpos_esc
  let Pseq : ℕ → (ℕ → Population X N) → Population X N := fun t ω ↦ ω t
  let L : ℕ → (ℕ → Population X N) → ℕ := fun t ω ↦ levelNat φ ε (Pseq t ω)
  have hL_adapt : Adapted (Filtration.piLE (X := fun _ : ℕ ↦ Population X N)) L :=
    fun t ↦ (measurable_of_countable (levelNat φ ε)).comp (Filtration.adapted_piLE t)
  have hstop : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ Population X N))
      (levelHittingTime φ ε Pseq k.1) := by
    rw [levelHittingTime_def]; exact hL_adapt.isStoppingTime_hittingAfter MeasurableSet.of_discrete
  let B : ℕ → ℕ → Set (ℕ → Population X N) := fun s t₀ ↦
    {ω | levelHittingTime φ ε Pseq k.1 ω = (t₀ : WithTop ℕ) ∧ L (t₀ + s) ω = k.1}
  have hB_meas : ∀ s t₀ : ℕ, MeasurableSet[Filtration.piLE (t₀ + s)] (B s t₀) := fun s t₀ ↦
    ((Filtration.piLE (X := fun _ : ℕ ↦ Population X N)).mono (Nat.le_add_right t₀ s) _
      (hstop.measurableSet_eq t₀)).inter
      (hL_adapt (t₀ + s) (MeasurableSet.of_discrete (s := {k.1})))
  have hB_disj : ∀ s : ℕ, Pairwise (fun t₁ t₂ ↦ Disjoint (B s t₁) (B s t₂)) := fun s t₁ t₂ hne ↦ by
    dsimp only; rw [Set.disjoint_left]; intro ω h1 h2; apply hne
    exact Nat.cast_injective (R := WithTop ℕ) (h1.1.symm.trans h2.1)
  have hA_ae : ∀ s : ℕ,
      {ω | (s : ℕ∞) < levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω} =ᵐ[μ] ⋃ t₀ : ℕ, B s t₀ := fun s ↦ by
    filter_upwards [hae_mono] with ω hω
    simp only [Set.mem_iUnion, B, Set.mem_ofPred_eq, levelSojourn_apply]
    have hLt₀_ge : ∀ {t₀ : ℕ}, levelHittingTime φ ε (fun t ω ↦ ω t) k.1 ω = (t₀ : WithTop ℕ) →
        k.1 ≤ L t₀ ω := fun {t₀} ht₀ ↦ by
      have hle : levelHittingTime φ ε (fun t ω ↦ ω t) k.1 ω ≤ WithTop.some t₀ :=
        ht₀ ▸ (WithTop.coe_natCast t₀).le
      rw [levelHittingTime_apply, MeasureTheory.hittingAfter_le_iff] at hle
      obtain ⟨j, ⟨_, hjt⟩, hj⟩ := hle; exact (Set.mem_Ici.mp hj).trans (hω hjt)
    constructor
    · intro hs
      obtain ⟨t_hit, ht_hit⟩ := Set.encard_pos.mp (lt_of_le_of_lt zero_le hs)
      have hτ_ne : levelHittingTime φ ε (fun t ω ↦ ω t) k.1 ω ≠ ⊤ := fun htop ↦ by
        have hle : levelHittingTime φ ε (fun t ω ↦ ω t) k.1 ω ≤ WithTop.some t_hit := by
          rw [levelHittingTime_apply]
          exact MeasureTheory.hittingAfter_le_of_mem (Nat.zero_le t_hit)
            (Set.mem_Ici.mpr ht_hit.symm.le)
        rw [htop] at hle; exact not_lt_of_ge hle (WithTop.coe_lt_top t_hit)
      obtain ⟨t₀, ht₀⟩ := WithTop.ne_top_iff_exists.mp hτ_ne
      have ht₀' : levelHittingTime φ ε (fun t ω ↦ ω t) k.1 ω = (t₀ : WithTop ℕ) :=
        ht₀.symm.trans (WithTop.coe_natCast t₀).symm
      refine ⟨t₀, ht₀', ?_⟩
      have hLt₀ := hLt₀_ge ht₀'
      by_contra hne_k
      have hgt_k : k.1 + 1 ≤ L (t₀ + s) ω := by
        have := hω (Nat.le_add_right t₀ s); dsimp [L, Pseq] at *; omega
      have hsub_ico : {t : ℕ | L t ω = k.1} ⊆ Set.Ico t₀ (t₀ + s) := fun t ht ↦ by
        refine ⟨?_, ?_⟩
        · have hle : levelHittingTime φ ε (fun t ω ↦ ω t) k.1 ω ≤ WithTop.some t := by
            rw [levelHittingTime_apply]
            exact MeasureTheory.hittingAfter_le_of_mem (Nat.zero_le t)
              (Set.mem_Ici.mpr (le_of_eq (Set.mem_ofPred_eq.mp ht).symm))
          rw [← ht₀, WithTop.coe_le_coe] at hle; exact hle
        · by_contra! hts; have := hgt_k.trans (hω hts); dsimp [L, Pseq] at *; omega
      have hcard_le : {t : ℕ | L t ω = k.1}.encard ≤ (s : ℕ∞) :=
        (Set.encard_le_encard hsub_ico).trans_eq
          (by rw [← Finset.coe_Ico, Set.encard_coe_eq_coe_finsetCard, Nat.card_Ico]; simp)
      exact (not_le_of_gt hs) hcard_le
    · rintro ⟨t₀, ht₀, hLs⟩
      have hLt₀ := hLt₀_ge ht₀
      have hsub_icc : (Finset.Icc t₀ (t₀ + s) : Set ℕ) ⊆ {t : ℕ | L t ω = k.1} := fun t ht ↦ by
        rw [Finset.mem_coe, Finset.mem_Icc] at ht
        exact le_antisymm (hLs ▸ hω ht.2) (hLt₀.trans (hω ht.1))
      have hcard : (s : ℕ∞) < ((Finset.Icc t₀ (t₀ + s)).card : ℕ∞) := by
        rw [Nat.card_Icc]; norm_cast; omega
      exact hcard.trans_le
        ((Set.encard_coe_eq_coe_finsetCard _).symm ▸ Set.encard_le_encard hsub_icc)
  have hmeas_union : ∀ s : ℕ, μ {ω | (s : ℕ∞) < levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω} =
      ∑' t₀ : ℕ, μ (B s t₀) := fun s ↦ by
    rw [measure_congr (hA_ae s),
      measure_iUnion (hB_disj s) (fun t₀ ↦ Filtration.piLE.le (t₀ + s) _ (hB_meas s t₀))]
  have htail_zero : μ.real {ω | ((0 : ℕ) : ℕ∞) < levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω} = 1 := by
    have hfull : {ω : ℕ → Population X N |
        ((0 : ℕ) : ℕ∞) < levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω} =ᵐ[μ] Set.univ := by
      filter_upwards [hae_init, hae_mono, hae_fin, ae_all_iff.mpr hnonskip] with ω h0 hmo hf hns
      simp only [Set.mem_univ, iff_true, levelSojourn_apply]
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hf.ne
      have hreach : ∃ T : ℕ, (targetLevel φ ε).1 ≤ L T ω := by
        have hle : hittingTime φ ε (fun t ω ↦ ω t) ω ≤ WithTop.some n := le_of_eq hn.symm
        rw [hittingTime_apply, MeasureTheory.hittingAfter_le_iff] at hle
        obtain ⟨j, ⟨_, hjn⟩, hj⟩ := hle
        exact ⟨n, (show (targetLevel φ ε).1 = L j ω by
          rw [mem_OmegaStar_iff] at hj; exact congrArg Fin.val hj.symm).trans_le (hmo hjn)⟩
      obtain ⟨t, ht⟩ := visited_level_of_noLevelSkipping
        (by dsimp [L, Pseq]; rw [h0, levelNat_def]) hns hreach hk0 hkt
      exact Set.encard_pos.mpr ⟨t, ht⟩
    rw [Measure.real, measure_congr hfull, measure_univ, ENNReal.toReal_one]
  have hstep_eq : ∀ (t₀ s : ℕ), μ (B (s + 1) t₀) =
      ENNReal.ofReal (1 - profileLift M ρ (min (s + 1) m)) * μ (B s t₀) := fun t₀ s ↦ by
    let Ppre : Set (ℕ → Population X N) :=
      {ω | ∀ j ≤ t₀ + s, ∀ j' ≤ j, levelNat φ ε (ω j') ≤ levelNat φ ε (ω j)}
    let B' := B s t₀ ∩ Ppre
    have hB' : MeasurableSet[Filtration.piLE (t₀ + s)] B' :=
      (hB_meas s t₀).inter (prefix_mono_set_measurable (t := t₀ + s) φ ε)
    have hae_pre : ∀ᵐ ω ∂μ, ω ∈ Ppre := by
      filter_upwards [hae_mono] with ω hω; intro j _ j' hj'; exact hω hj'
    have hB_ae : B s t₀ =ᵐ[μ] B' := by
      filter_upwards [hae_pre] with ω hω; exact ⟨fun h ↦ ⟨h, hω⟩, fun h ↦ h.1⟩
    have hsucc_ae : B (s + 1) t₀ =ᵐ[μ]
        B' ∩ (fun ω : ℕ → Population X N ↦ ω (t₀ + s + 1)) ⁻¹'
          {P' : Population X N | levelNat φ ε P' ≤ k.1} := by
      filter_upwards [hae_mono, hae_pre] with ω hω hpre
      simp only [B, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, L]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨⟨h1, ?_⟩, hpre⟩, le_of_eq (by simpa [Nat.add_assoc] using h2)⟩,
        fun ⟨⟨⟨h1, h2⟩, _⟩, h3⟩ ↦ ⟨h1, ?_⟩⟩
      · have hlt₀ : k.1 ≤ levelNat φ ε (ω t₀) := by
          have hle : levelHittingTime φ ε (fun t ω ↦ ω t) k.1 ω ≤ WithTop.some t₀ :=
            h1 ▸ (WithTop.coe_natCast t₀).le
          rw [levelHittingTime_apply, MeasureTheory.hittingAfter_le_iff] at hle
          obtain ⟨j, ⟨_, hjt⟩, hj⟩ := hle; exact (Set.mem_Ici.mp hj).trans (hω hjt)
        exact le_antisymm (h2 ▸ hω (by omega)) (hlt₀.trans (hω (Nat.le_add_right t₀ s)))
      · rw [← Nat.add_assoc]
        exact le_antisymm h3 (h2 ▸ hω (Nat.le_succ (t₀ + s)))
    have hinter_eq :
        adaptivePathLaw (Measure.dirac P₀) F M sel
          (B' ∩ (fun ω : ℕ → Population X N ↦ ω (t₀ + s + 1)) ⁻¹'
            {P' : Population X N | levelNat φ ε P' ≤ k.1}) =
        ENNReal.ofReal (1 - profileLift M ρ (min (s + 1) m)) *
          adaptivePathLaw (Measure.dirac P₀) F M sel B' := by
      rw [adaptivePathLaw_inter_succ (Measure.dirac P₀) F sel (t₀ + s) hB'
        {P' : Population X N | levelNat φ ε P' ≤ k.1}]
      have hcongr : ∫⁻ ω in B',
            (stepPMF M sel (F (t₀ + s) fun i ↦ ω i.1) (ω (t₀ + s))).toMeasure
              {P' : Population X N | levelNat φ ε P' ≤ k.1}
            ∂adaptivePathLaw (Measure.dirac P₀) F M sel =
          ∫⁻ _ in B', ENNReal.ofReal (1 - profileLift M ρ (min (s + 1) m))
            ∂adaptivePathLaw (Measure.dirac P₀) F M sel :=
        setLIntegral_congr_fun (Filtration.piLE.le (t₀ + s) _ hB') fun ω hω ↦ by
          have hlt₀ : k.1 ≤ levelNat φ ε (ω t₀) := by
            have hle : levelHittingTime φ ε (fun t ω ↦ ω t) k.1 ω ≤ WithTop.some t₀ :=
              hω.1.1 ▸ (WithTop.coe_natCast t₀).le
            rw [levelHittingTime_apply, MeasureTheory.hittingAfter_le_iff] at hle
            obtain ⟨j, ⟨_, hjt⟩, hj⟩ := hle
            exact (Set.mem_Ici.mp hj).trans (hω.2 t₀ (Nat.le_add_right t₀ s) j hjt)
          have hmemW := paddedWindow_mem_profileWindowSet (m := m) φ ε k
            (p := fun i ↦ ω i) hω.2 hlt₀ hω.1.2
          have hlast : lastPool hm (paddedWindow m fun i : Fin (t₀ + s + 1) ↦ ω i.1) =
              ω (t₀ + s) := by
            simpa [Fin.last] using lastPool_paddedWindow hm (fun i : Fin (t₀ + s + 1) ↦ ω i.1)
          have hcomp_val := hcomp (min (s + 1) m) (by omega) (Nat.min_le_right _ _) _ hmemW
          rw [hlast] at hcomp_val
          have hP_eq : level φ ε (ω (t₀ + s)) = k := Fin.ext hω.1.2
          rw [stepPMF_toMeasure_level_le_eq φ ε M sel (hsel (ω (t₀ + s)))
            (F (t₀ + s) (fun i ↦ ω i.1)) hkt hP_eq]
          change ENNReal.ofReal ((1 - pmfSetProb (genKernelToPMF
            (G (paddedWindow m fun i : Fin (t₀ + s + 1) ↦ ω i.1)) (ω (t₀ + s)))
              (escapeSet φ k)) ^ M) = ENNReal.ofReal (1 - profileLift M ρ (min (s + 1) m))
          rw [hcomp_val, profileLift_def, sub_sub_cancel]
      rw [hcongr, setLIntegral_const]
    have hμ_eq : μ = adaptivePathLaw (Measure.dirac P₀) F M sel := windowPathLaw_def ..
    rw [measure_congr hsucc_ae, measure_congr hB_ae, hμ_eq]; exact hinter_eq
  have htail_eq : ∀ s : ℕ, μ.real {ω | (s : ℕ∞) < levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω} =
      ∏ i ∈ Finset.range s, (1 - profileLift M ρ (min (i + 1) m)) := fun s ↦ by
    induction s with
    | zero => simpa using htail_zero
    | succ s ih =>
      have hρ_le := learningProfile_le_one hm φ ε G k (min (s + 1) m) hk_inh
      have h1sub : 0 ≤ 1 - profileLift M ρ (min (s + 1) m) := by
        rw [profileLift_def, sub_sub_cancel]; exact pow_nonneg (sub_nonneg.mpr hρ_le) M
      have henn : μ {ω | ((s + 1 : ℕ) : ℕ∞) < levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω} =
          ENNReal.ofReal (1 - profileLift M ρ (min (s + 1) m)) *
            μ {ω | (s : ℕ∞) < levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω} := by
        rw [hmeas_union (s + 1), hmeas_union s, ← ENNReal.tsum_mul_left]
        exact tsum_congr (hstep_eq · s)
      rw [Measure.real, henn, ENNReal.toReal_mul, ENNReal.toReal_ofReal h1sub,
        ← Measure.real, ih, Finset.prod_range_succ, mul_comm]
  obtain ⟨_, hρm_pos, hρm_le, hsum⟩ :=
    learningProfile_lift_bounds_and_summable_of_pos hm φ ε hM G hk_inh (hpos_esc k hk_mem)
  have ha0 : ∀ s : ℕ, 0 ≤ ∏ i ∈ Finset.range s, (1 - profileLift M ρ (min (i + 1) m)) :=
    fun s ↦ Finset.prod_nonneg fun i _ ↦ by
      rw [profileLift_def, sub_sub_cancel]
      exact pow_nonneg (sub_nonneg.mpr (learningProfile_le_one hm φ ε G k _ hk_inh)) M
  have hae_soj := (hsoj_all k hk_mem).1
  refine ⟨htail_eq, ?_⟩
  rw [expectation_enat_sojourn_eq_tsum μ _
    (fun s ↦ measurableSet_lt_levelSojourn φ ε Pseq measurable_pi_apply k.1 s)
    hae_soj _ ha0 hsum htail_eq,
    profileExitTime_eq_tsum hm hρm_pos hρm_le]

/-- Exact hitting-time expectation under composition-homogeneity, no-skipping, and per-level
positive escape across all transient levels. -/
theorem nm_exact [DecidableEq X] {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) (ε : ℝ)
    (hM : 1 ≤ M) (P₀ : Population X N) (G : (Fin m → Population X N) → GenKernelSpace X N)
    (sel : Population X N → (Fin M → X) → Population X N) (hsel : ∀ P c, IsTopN φ P c (sel P c))
    (hpos_esc : ∀ j ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
      0 < windowSingleEscapeProb hm φ ε G j)
    (hcomp : ∀ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε), IsCompositionHomogeneous hm φ ε G k)
    (hnonskip : NoLevelSkipping φ ε (fun t ω ↦ ω t) (windowPathLaw hm (Measure.dirac P₀) G M sel)) :
    let μ := windowPathLaw hm (Measure.dirac P₀) G M sel
    ∫ ω, (ENat.toNat (hittingTime φ ε (fun t ω ↦ ω t) ω) : ℝ) ∂μ =
      ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        profileExitTime (learningProfile hm φ ε G k) M m := by
  dsimp only
  obtain ⟨hae_fin, hsoj_all⟩ :=
    ae_hittingTime_lt_top_of_pos_escape_window hm φ ε hM P₀ G sel hsel hpos_esc
  rw [windowPathLaw_def, adaptivePathLaw_hittingTime_integral_eq_sum_sojourn φ ε P₀ _ sel hsel
    (by simpa [windowPathLaw_def] using hae_fin) fun k hk ↦ by
      simpa [windowPathLaw_def] using (hsoj_all k hk).2]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' := Finset.mem_Ico.mp hk
  simpa [windowPathLaw_def] using
    (nm_exact_sojourn hm φ ε hM P₀ G sel hsel hpos_esc hk'.1 hk'.2 (hcomp k hk) hnonskip).2

end CompositionHomogeneousExactness

/-! ### 4. Literal-profile bridges and Erratum 8 refutations -/

section BridgesAndErratum8

variable {X : Type*} [Fintype X] [Nonempty X] {N : ℕ} [NeZero N]

/-- A learner family `Gfam` has a shared learning profile `ρ` if at every depth `m ≥ 1` and
`1 ≤ j ≤ m`, `learningProfile` agrees with `ρ k j` (`\S 5.2`). -/
def HasSharedProfile (φ : X → ℝ) (ε : ℝ)
    (Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N)
    (ρ : Fin (numLevels φ) → ℕ → ℝ) : Prop :=
  ∀ (m : ℕ) (hm : 1 ≤ m) (k : Fin (numLevels φ)) (j : ℕ), 1 ≤ j → j ≤ m →
    learningProfile hm φ ε (Gfam m) k j = ρ k j

lemma hasSharedProfile_iff {φ : X → ℝ} {ε : ℝ}
    {Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N}
    {ρ : Fin (numLevels φ) → ℕ → ℝ} :
    HasSharedProfile φ ε Gfam ρ ↔
      ∀ (m : ℕ) (hm : 1 ≤ m) (k : Fin (numLevels φ)) (j : ℕ), 1 ≤ j → j ≤ m →
        learningProfile hm φ ε (Gfam m) k j = ρ k j := Iff.rfl

/-- Congruence of `profileExitTime` when two profiles agree on `1 ≤ j ≤ m`. -/
lemma profileExitTime_congr {ρ₁ ρ₂ : ℕ → ℝ} {M m : ℕ} (hm : 1 ≤ m)
    (h : ∀ j, 1 ≤ j → j ≤ m → ρ₁ j = ρ₂ j) :
    profileExitTime ρ₁ M m = profileExitTime ρ₂ M m := by
  have hsurv : ∀ s ≤ m - 1, profileSurvProd ρ₁ M s = profileSurvProd ρ₂ M s := fun s hs ↦ by
    rw [profileSurvProd_def, profileSurvProd_def]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjm := Finset.mem_Icc.mp hj
    rw [profileLift_def, profileLift_def, h j hjm.1 (by omega)]
  rw [profileExitTime_def, profileExitTime_def,
    Finset.sum_congr rfl fun s hs ↦ hsurv s (Finset.mem_range.mp hs).le,
    hsurv (m - 1) le_rfl, profileLift_def, profileLift_def, h m hm le_rfl]

/-- Monotone learning (`IsMonotoneLearner`) makes `learningProfile` non-decreasing with respect to
the window depth `m` for every fixed `j ≤ m`. -/
theorem isMonotoneLearner_learningProfile_le {φ : X → ℝ} (ε : ℝ)
    {Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N}
    (hmono : IsMonotoneLearner φ Gfam) {m : ℕ} (hm : 1 ≤ m) (k : Fin (numLevels φ))
    {j : ℕ} (hj : j ≤ m) (hk_inh : ∃ P : Population X N, level φ ε P = k) :
    learningProfile hm φ ε (Gfam m) k j ≤
      learningProfile (Nat.le_succ_of_le hm) φ ε (Gfam (m + 1)) k j := by
  obtain ⟨P₀, hP₀⟩ := hk_inh
  rw [learningProfile_def (Nat.le_succ_of_le hm)]
  refine le_csInf ⟨pmfSetProb (genKernelToPMF (Gfam (m + 1) (fun _ ↦ P₀))
    (lastPool (Nat.le_succ_of_le hm) (fun _ ↦ P₀))) (escapeSet φ k), fun _ ↦ P₀,
    const_mem_profileWindowSet φ ε hP₀ j, rfl⟩ ?_
  rintro _ ⟨S, hS, rfl⟩
  have hdrop : dropOldest S ∈ profileWindowSet φ ε k j := by
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [dropOldest_apply]; exact hS.1 i.succ (by dsimp at hi ⊢; omega)
    · rw [dropOldest_apply]; exact hS.2 i.succ (by dsimp at hi ⊢; omega)
  exact (learningProfile_le_pmfSetProb hm φ ε (Gfam m) k hdrop).trans
    (isMonotoneLearner_iff.mp hmono m hm S k)

/-- Recovery of monotone hierarchy: if a profile `j ↦ ρ j` is
non-decreasing on `1 ≤ j`, then `profileExitTime ρ M` is antitone on `[1, ∞)`. -/
theorem nm_recover_from_profile_mono {M : ℕ} (hM : 1 ≤ M) {ρ : ℕ → ℝ}
    (hρ : ∀ j, 1 ≤ j → 0 < ρ j ∧ ρ j ≤ 1) (hmono : ∀ j, 1 ≤ j → ρ j ≤ ρ (j + 1)) :
    AntitoneOn (profileExitTime ρ M) (Set.Ici 1) :=
  profileExitTime_antitoneOn_of_monotoneOn hM hρ hmono

/-- Erratum 8 refutation (`\label{def:profile}`, ll. 1584–1597): the literal non-strict older-pool
condition $\ell(Q_i) \le k$ makes `profileWindowSet` antitone in $j$, i.e.
$\mathcal{W}_k(j_2) \subseteq \mathcal{W}_k(j_1)$ for $j_1 \le j_2$. -/
theorem profileWindowSet_anti {m : ℕ} (φ : X → ℝ) (ε : ℝ) (k : Fin (numLevels φ))
    {j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂) :
    profileWindowSet (X := X) (N := N) (m := m) φ ε k j₂ ⊆ profileWindowSet φ ε k j₁ := by
  intro S ⟨h1, h2⟩
  refine ⟨fun i hi ↦ h1 i (le_trans (Nat.sub_le_sub_left h12 m) hi), fun i hi ↦ ?_⟩
  by_cases hlt : i.1 < m - j₂
  · exact h2 i hlt
  · exact (h1 i (not_lt.mp hlt)).le

/-- Erratum 8 refutation (`\label{def:profile}`, ll. 1584–1597): at every inhabited level $k$,
nesting of `profileWindowSet` forces the literal `learningProfile` $j \mapsto \rho_k(j)$ to be
monotone non-decreasing in $j$. -/
theorem learningProfile_mono_in_j {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) (ε : ℝ)
    (G : (Fin m → Population X N) → GenKernelSpace X N) {k : Fin (numLevels φ)}
    (hk : ∃ P : Population X N, level φ ε P = k) {j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂) :
    learningProfile hm φ ε G k j₁ ≤ learningProfile hm φ ε G k j₂ := by
  obtain ⟨P, hP⟩ := hk
  rw [learningProfile_def, learningProfile_def]
  refine le_csInf ⟨pmfSetProb (genKernelToPMF (G (fun _ ↦ P)) (lastPool hm (fun _ ↦ P)))
    (escapeSet φ k), fun _ ↦ P, const_mem_profileWindowSet φ ε hP j₂, rfl⟩ ?_
  rintro _ ⟨S, hS, rfl⟩
  exact csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ pmfSetProb_nonneg _ _⟩
    ⟨S, profileWindowSet_anti φ ε k h12 hS, rfl⟩

/-- Erratum 8 refutation: `HasSharedProfile` is uninhabited whenever
`ρ k (j + 1) < ρ k j` for some `1 ≤ j < m` at an inhabited level `k`. -/
theorem not_hasSharedProfile_of_strictAnti {φ : X → ℝ} {ε : ℝ}
    {Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N}
    {ρ : Fin (numLevels φ) → ℕ → ℝ} {k : Fin (numLevels φ)}
    (hk : ∃ P : Population X N, level φ ε P = k) {m j : ℕ} (hm : 1 ≤ m) (hj1 : 1 ≤ j)
    (hjm : j < m) (hanti : ρ k (j + 1) < ρ k j) :
    ¬ HasSharedProfile φ ε Gfam ρ := by
  intro hsh
  have h1 : learningProfile hm φ ε (Gfam m) k j = ρ k j := hsh m hm k j hj1 hjm.le
  have h2 : learningProfile hm φ ε (Gfam m) k (j + 1) = ρ k (j + 1) :=
    hsh m hm k (j + 1) (Nat.le_add_left 1 j) hjm
  have hmono := learningProfile_mono_in_j hm φ ε (Gfam m) hk (Nat.le_succ j)
  linarith

/-- Erratum 8 refutation: literal
`IsCompositionHomogeneous` at an inhabited level $k$ forces `learningProfile` to be constant in
$j \in \{1, \dots, m\}$, because the constant window `(fun _ ↦ P)` lies in every
`profileWindowSet φ ε k j`. -/
theorem isCompositionHomogeneous_const {m : ℕ} (hm : 1 ≤ m) {φ : X → ℝ} {ε : ℝ}
    {G : (Fin m → Population X N) → GenKernelSpace X N} {k : Fin (numLevels φ)}
    (hk : ∃ P : Population X N, level φ ε P = k)
    (hcomp : IsCompositionHomogeneous hm φ ε G k) :
    ∀ j : ℕ, 1 ≤ j → j ≤ m →
      learningProfile hm φ ε G k j = learningProfile hm φ ε G k 1 := by
  obtain ⟨P, hP⟩ := hk
  intro j hj1 hjm
  have h1 := hcomp j hj1 hjm (fun _ ↦ P) (const_mem_profileWindowSet φ ε hP j)
  have h2 := hcomp 1 le_rfl hm (fun _ ↦ P) (const_mem_profileWindowSet φ ε hP 1)
  exact h1.symm.trans h2

/-- Multi-level incompatibility of uniform positivity and `NoLevelSkipping`: whenever $\ell(P_0)
+ 2 \le K(\varepsilon)$ and $M \ge 1$, a uniform
proposal floor $\alpha > 0$ gives positive probability at step $0$ of jumping directly to
$\Omega^*$, refuting `NoLevelSkipping`. -/
theorem not_noLevelSkipping_of_uniformPositivity [DecidableEq X] {m : ℕ} (hm : 1 ≤ m)
    (φ : X → ℝ) {ε α : ℝ} (hε : 0 ≤ ε) {M : ℕ} (hM : 1 ≤ M) (P₀ : Population X N)
    (G : (Fin m → Population X N) → GenKernelSpace X N)
    (sel : Population X N → (Fin M → X) → Population X N)
    (hsel : ∀ P c, IsTopN φ P c (sel P c)) (hpos : HasWindowUniformPositivity hm α G)
    (hmulti : (level φ ε P₀).1 + 2 ≤ (targetLevel φ ε).1) :
    ¬ NoLevelSkipping φ ε (fun t ω ↦ ω t) (windowPathLaw hm (Measure.dirac P₀) G M sel) := by
  intro hnonskip
  let F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X) :=
    fun _ h ↦ genKernelToPMF (G (paddedWindow m h))
  let μ := windowPathLaw hm (Measure.dirac P₀) G M sel
  have hμ_eq : μ = adaptivePathLaw (Measure.dirac P₀) F M sel := windowPathLaw_def ..
  obtain ⟨xstar, hxstar⟩ := targetSet_nonempty φ hε
  rw [mem_targetSet_iff] at hxstar
  let cstar : Fin M → X := fun _ ↦ xstar
  let Q : Population X N := sel P₀ cstar
  have hQ_star : Q ∈ OmegaStar φ ε N := (mem_OmegaStar_iff_eliteFitness hε Q).mpr
    (hxstar.trans (apply_le_eliteFitness_of_isTopN (hsel P₀ cstar) ⟨0, by omega⟩))
  have hQ_lvl : levelNat φ ε Q = (targetLevel φ ε).1 := by
    rw [levelNat_def, mem_OmegaStar_iff.mp hQ_star]
  let C : Set (Population X N) := {P' : Population X N | (level φ ε P₀).1 + 2 ≤ levelNat φ ε P'}
  have hQ_mem : Q ∈ C := by change (level φ ε P₀).1 + 2 ≤ levelNat φ ε Q; rw [hQ_lvl]; exact hmulti
  let B : Set (ℕ → Population X N) := (fun ω : ℕ → Population X N ↦ ω 0) ⁻¹' {P₀}
  have hB_meas : MeasurableSet[Filtration.piLE 0] B :=
    Filtration.adapted_piLE 0 (MeasurableSet.of_discrete (s := {P₀}))
  have hae_init : ∀ᵐ ω ∂μ, ω 0 = P₀ := hμ_eq ▸ ae_init_of_adaptivePathLaw P₀ F sel
  have hμB : μ B = 1 := by
    have hB_univ : B =ᵐ[μ] Set.univ := by
      filter_upwards [hae_init] with ω hω; exact ⟨fun _ ↦ trivial, fun _ ↦ hω⟩
    rw [measure_congr hB_univ, measure_univ]
  have hα_pos : 0 < α := ((hasWindowUniformPositivity_iff hm).mp hpos (fun _ ↦ P₀)).pos
  have hpow_pos : (0 : ℝ≥0∞) < ENNReal.ofReal α ^ M :=
    pos_iff_ne_zero.mpr (pow_ne_zero M (ENNReal.ofReal_pos.mpr hα_pos).ne')
  have hlow : ENNReal.ofReal α ^ M ≤ μ (B ∩ (fun ω : ℕ → Population X N ↦ ω 1) ⁻¹' C) := by
    rw [hμ_eq, adaptivePathLaw_inter_succ (Measure.dirac P₀) F sel 0 hB_meas C]
    have hstep : ∀ ω ∈ B,
        ENNReal.ofReal α ^ M ≤ (stepPMF M sel (F 0 (fun i ↦ ω i.1)) (ω 0)).toMeasure C := by
      intro ω hω
      have h0 : ω 0 = P₀ := hω
      have hlast : lastPool hm (paddedWindow m fun i : Fin 1 ↦ ω i.1) = P₀ := by
        simp [h0]
      have hfl : HasUniformFloor α (F 0 (fun i ↦ ω i.1) P₀) := by
        have h :=
          (hasWindowUniformPositivity_iff hm).mp hpos (paddedWindow m fun i : Fin 1 ↦ ω i.1)
        rwa [hlast] at h
      have hx_ge : ENNReal.ofReal α ≤ F 0 (fun i ↦ ω i.1) P₀ xstar :=
        (ENNReal.ofReal_le_ofReal (hfl.le_toReal xstar)).trans_eq
          (ENNReal.ofReal_toReal ((F 0 (fun i ↦ ω i.1) P₀).apply_ne_top xstar))
      rw [h0]
      calc ENNReal.ofReal α ^ M
            = ∏ _i : Fin M, ENNReal.ofReal α := by simp
          _ ≤ ∏ i : Fin M, F 0 (fun j ↦ ω j.1) P₀ (cstar i) :=
              Finset.prod_le_prod fun _ _ ↦ hx_ge
          _ ≤ ∑ c : Fin M → X,
                if Q = sel P₀ c then ∏ i : Fin M, F 0 (fun j ↦ ω j.1) P₀ (c i) else 0 := by
              simpa [Q] using Finset.single_le_sum
                (f := fun c : Fin M → X ↦
                  if Q = sel P₀ c then ∏ i : Fin M, F 0 (fun j ↦ ω j.1) P₀ (c i) else 0)
                (fun _ _ ↦ zero_le) (Finset.mem_univ cstar)
          _ = stepPMF M sel (F 0 (fun j ↦ ω j.1)) P₀ Q := (stepPMF_apply M sel _ P₀ Q).symm
          _ = (stepPMF M sel (F 0 (fun j ↦ ω j.1)) P₀).toMeasure {Q} := by
              rw [PMF.toMeasure_apply_eq_toOuterMeasure, PMF.toOuterMeasure_apply_singleton]
          _ ≤ (stepPMF M sel (F 0 (fun j ↦ ω j.1)) P₀).toMeasure C :=
              measure_mono (Set.singleton_subset_iff.mpr hQ_mem)
    calc ENNReal.ofReal α ^ M
          = ENNReal.ofReal α ^ M * adaptivePathLaw (Measure.dirac P₀) F M sel B := by
            rw [← hμ_eq, hμB, mul_one]
        _ = ∫⁻ _ in B, ENNReal.ofReal α ^ M ∂adaptivePathLaw (Measure.dirac P₀) F M sel :=
            (setLIntegral_const B _).symm
        _ ≤ ∫⁻ ω in B, (stepPMF M sel (F 0 (fun i ↦ ω i.1)) (ω 0)).toMeasure C
              ∂adaptivePathLaw (Measure.dirac P₀) F M sel :=
            setLIntegral_mono' (Filtration.piLE.le 0 _ hB_meas) hstep
  have hzero : μ (B ∩ (fun ω : ℕ → Population X N ↦ ω 1) ⁻¹' C) = 0 := by
    have hempty :
        B ∩ (fun ω : ℕ → Population X N ↦ ω 1) ⁻¹' C =ᵐ[μ] (∅ : Set (ℕ → Population X N)) := by
      filter_upwards [hae_init, hnonskip 0] with ω h0 hns
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_and,
        B, C, Set.mem_ofPred_eq]
      intro _ hge; rw [h0] at hns; simp only [levelNat_def, zero_add] at hns hge; omega
    rw [measure_congr hempty, measure_empty]
  exact (hpow_pos.trans_le hlow).ne' hzero

/-- Any shared literal profile (`HasSharedProfile`) at an inhabited level $k$ is necessarily
monotone non-decreasing on $j \ge 1$. -/
theorem hasSharedProfile_mono_in_j {φ : X → ℝ} {ε : ℝ}
    {Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N}
    {ρ : Fin (numLevels φ) → ℕ → ℝ} (hsh : HasSharedProfile φ ε Gfam ρ)
    {k : Fin (numLevels φ)} (hk : ∃ P : Population X N, level φ ε P = k)
    {j₁ j₂ : ℕ} (hj₁ : 1 ≤ j₁) (h12 : j₁ ≤ j₂) :
    ρ k j₁ ≤ ρ k j₂ := by
  have hm : 1 ≤ j₂ := hj₁.trans h12
  rw [← hsh j₂ hm k j₁ hj₁ h12, ← hsh j₂ hm k j₂ hm le_rfl]
  exact learningProfile_mono_in_j hm φ ε (Gfam j₂) hk h12

/-- Under `HasSharedProfile`, any finite optimal depth $d \ge 1$ minimizing
`profileExitTime (ρ k) M` forces `ρ k` to be constant for all $m \ge d$. -/
theorem hasSharedProfile_optimal_depth_eventually_const {φ : X → ℝ} {ε : ℝ} {M : ℕ}
    (hM : 1 ≤ M) {Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N}
    {ρ : Fin (numLevels φ) → ℕ → ℝ} (hsh : HasSharedProfile φ ε Gfam ρ)
    {k : Fin (numLevels φ)} (hk : ∃ P : Population X N, level φ ε P = k)
    (hρ : ∀ j : ℕ, 1 ≤ j → 0 < ρ k j ∧ ρ k j ≤ 1)
    {d : ℕ} (hd : 1 ≤ d)
    (hopt : ∀ m : ℕ, 1 ≤ m → profileExitTime (ρ k) M d ≤ profileExitTime (ρ k) M m) :
    ∀ m : ℕ, d ≤ m → ρ k m = ρ k d := by
  have hmono : ∀ j : ℕ, 1 ≤ j → ρ k j ≤ ρ k (j + 1) :=
    fun j hj ↦ hasSharedProfile_mono_in_j hsh hk hj (Nat.le_succ j)
  have hanti : AntitoneOn (profileExitTime (ρ k) M) (Set.Ici 1) :=
    profileExitTime_antitoneOn_of_monotoneOn hM hρ hmono
  have hstep : ∀ j : ℕ, d ≤ j → ρ k (j + 1) = ρ k j := fun j hj ↦ by
    rcases eq_or_lt_of_le (hmono j (hd.trans hj)) with heq | hlt
    · exact heq.symm
    · exfalso
      have hlt1 : ∀ i : ℕ, 1 ≤ i → i ≤ j → ρ k i < 1 := fun i hi hij ↦
        ((hasSharedProfile_mono_in_j hsh hk hi hij).trans_lt hlt).trans_le
          (hρ (j + 1) (by omega)).2
      have hdrop : profileExitTime (ρ k) M (j + 1) < profileExitTime (ρ k) M j :=
        (profileExitTime_succ_lt_iff hM (hd.trans hj) (fun i hi _ ↦ (hρ i hi).1) hlt1
          (hρ (j + 1) (by omega)).2).mpr hlt
      have hjd : profileExitTime (ρ k) M j ≤ profileExitTime (ρ k) M d :=
        hanti hd (hd.trans hj) hj
      exact not_lt_of_ge (hopt (j + 1) (by omega)) (hdrop.trans_le hjd)
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ j hj ih => exact (hstep j hj).trans ih

/-- Under `HasSharedProfile`, a strictly increasing profile on $[1, \infty)$ admits no finite
optimal memory depth minimizing `profileExitTime (ρ k) M`. -/
theorem not_hasSharedProfile_optimal_depth_of_strictMonoOn {φ : X → ℝ} {ε : ℝ} {M : ℕ}
    (hM : 1 ≤ M) {Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N}
    {ρ : Fin (numLevels φ) → ℕ → ℝ} (hsh : HasSharedProfile φ ε Gfam ρ)
    {k : Fin (numLevels φ)} (hk : ∃ P : Population X N, level φ ε P = k)
    (hρ : ∀ j : ℕ, 1 ≤ j → 0 < ρ k j ∧ ρ k j ≤ 1)
    (hstrict : StrictMonoOn (ρ k) (Set.Ici 1))
    {d : ℕ} (hd : 1 ≤ d) :
    ¬ ∀ m : ℕ, 1 ≤ m → profileExitTime (ρ k) M d ≤ profileExitTime (ρ k) M m := by
  intro hopt
  have heq := hasSharedProfile_optimal_depth_eventually_const hM hsh hk hρ hd hopt (d + 1)
    (Nat.le_succ d)
  exact (hstrict hd (show 1 ≤ d + 1 by omega) (Nat.lt_succ_self d)).ne' heq

end BridgesAndErratum8

end Papers.arxiv_2607_22211
