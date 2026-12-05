module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keqin Chen, Jie Bian, Yulian Wu, Vincent Y.
   F. Tan, "Asymptotically Optimal Best Arm Identification with Fixed-Budget under Differential
   Privacy", arXiv:2610.04600 (v1), https://arxiv.org/abs/2610.04600v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.GroupPrivacy
public import PaperLib.Statistics.Sequential.InformationBound
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Foundational Carriers for Fixed-Budget Differentially Private Best Arm Identification

This module develops, under standard Lean axioms, the parameter spaces, causal sequential bandit
policies, reward-table differential privacy semantics, Bernoulli interaction measures, and
privacy-aware divergences for fixed-budget best-arm identification in `arXiv:2610.04600v1`.

## Main declarations

- `Papers.arxiv_2610_04600.paramSpace`, `Papers.arxiv_2610_04600.IsOptimalArm`,
  `Papers.arxiv_2610_04600.HasUniqueBestArm`, `Papers.arxiv_2610_04600.bestArm`,
  `Papers.arxiv_2610_04600.altForArm`, `Papers.arxiv_2610_04600.altSet`,
  `Papers.arxiv_2610_04600.closedAltForArm`, `Papers.arxiv_2610_04600.minGap`,
  `Papers.arxiv_2610_04600.marginXi`, `Papers.arxiv_2610_04600.lipschitzConst`.
- `Papers.arxiv_2610_04600.Transcript`, `Papers.arxiv_2610_04600.armPullCount`,
  `Papers.arxiv_2610_04600.localPullIdx`, `Papers.arxiv_2610_04600.RewardTable`,
  `Papers.arxiv_2610_04600.NeighboringTables`, `Papers.arxiv_2610_04600.Policy`,
  `Papers.arxiv_2610_04600.Policy.tablePMF`, `Papers.arxiv_2610_04600.Policy.IsEpsDP`,
  `Papers.arxiv_2610_04600.Policy.interactionMeasure`,
  `Papers.arxiv_2610_04600.Policy.errorProb`, `Papers.arxiv_2610_04600.IsConsistent`.
- `Papers.arxiv_2610_04600.bernoulliDiv`, `Papers.arxiv_2610_04600.privDiv`,
  `Papers.arxiv_2610_04600.gMinus`, `Papers.arxiv_2610_04600.gPlus`,
  `Papers.arxiv_2610_04600.empExponent`, `Papers.arxiv_2610_04600.optExponent`.

## Source correspondence

From `arXiv:2610.04600v1`:
- `Sections/problem_setting.tex`, lines 2–61: `paramSpace`,
  `IsOptimalArm`, `HasUniqueBestArm`, `bestArm`, `Transcript`, `armPullCount`, `localPullIdx`,
  `RewardTable`, `NeighboringTables`, `Policy`, `Policy.tableTranscriptMeasure`, `Policy.IsEpsDP`,
  `Policy.interactionMeasure`, `Policy.errorProb`, `IsConsistent`.
- `Sections/lower_bound.tex`, lines 2–50: `altForArm`, `altSet`,
  `closedAltForArm`, `privDiv`, `optExponent`.
- `Appendix/proof_of_lipschitz.tex`, lines 5–83: `bernoulliDiv`,
  `gMinus`, `gPlus`, `marginXi`, `lipschitzConst`, `bernoulliDiv_nonneg`, `bernoulliDiv_le_eps`,
  `bernoulliDiv_self`, `abs_bernoulliDiv_sub_le_fst`.
- `Sections/upper_bound.tex` & `Appendix/good_events_proof.tex`: `minGap`, `empExponent`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_04600

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

/-! ### 1. Parameter Space, Optimal Arms, Gaps, and Alternative Sets -/

/-- Open Bernoulli bandit parameter space $\Theta = (0, 1)^K$ on $K$ arms. -/
def paramSpace (K : ℕ) : Set (Fin K → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ioo (0 : ℝ) 1

lemma paramSpace_def (K : ℕ) : paramSpace K = Set.pi Set.univ fun _ ↦ Set.Ioo (0 : ℝ) 1 := rfl

@[simp, grind =]
lemma mem_paramSpace_iff {K : ℕ} {θ : Fin K → ℝ} :
    θ ∈ paramSpace K ↔ ∀ a, θ a ∈ Set.Ioo (0 : ℝ) 1 := by simp [paramSpace]

/-- The open Bernoulli parameter space $(0, 1)^K$ is open in $\mathbb{R}^K$. -/
theorem isOpen_paramSpace (K : ℕ) : IsOpen (paramSpace K) :=
  isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo

/-- Each arm mean of $\theta \in \Theta$ lies in $[0, 1]$. -/
lemma mem_Icc_of_mem_paramSpace {K : ℕ} {θ : Fin K → ℝ} (hθ : θ ∈ paramSpace K) (a : Fin K) :
    θ a ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (mem_paramSpace_iff.mp hθ a)

/-- Arm $a \in [K]$ is optimal for $\theta$ if $\theta_b \le \theta_a$ for all $b \in [K]$. -/
def IsOptimalArm {K : ℕ} (θ : Fin K → ℝ) (a : Fin K) : Prop := ∀ b : Fin K, θ b ≤ θ a
lemma isOptimalArm_def {K : ℕ} (θ : Fin K → ℝ) (a : Fin K) :
    IsOptimalArm θ a = ∀ b : Fin K, θ b ≤ θ a := rfl
@[simp, grind =] lemma isOptimalArm_iff {K : ℕ} {θ : Fin K → ℝ} {a : Fin K} :
    IsOptimalArm θ a ↔ ∀ b : Fin K, θ b ≤ θ a := Iff.rfl

/-- Mean vector $\theta$ has a unique best arm if some arm strictly dominates all others. -/
def HasUniqueBestArm {K : ℕ} (θ : Fin K → ℝ) : Prop :=
  ∃ a : Fin K, ∀ b : Fin K, b ≠ a → θ b < θ a
lemma hasUniqueBestArm_def {K : ℕ} (θ : Fin K → ℝ) :
    HasUniqueBestArm θ = ∃ a : Fin K, ∀ b : Fin K, b ≠ a → θ b < θ a := rfl
@[simp, grind =] lemma hasUniqueBestArm_iff {K : ℕ} {θ : Fin K → ℝ} :
    HasUniqueBestArm θ ↔ ∃ a : Fin K, ∀ b : Fin K, b ≠ a → θ b < θ a := Iff.rfl

/-- For $K \ge 1$, the set of optimal arms of $\theta$ is nonempty. -/
lemma optimalArms_nonempty {K : ℕ} [NeZero K] (θ : Fin K → ℝ) :
    (@Finset.filter (Fin K) (IsOptimalArm θ) (Classical.decPred _) Finset.univ).Nonempty := by
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty θ
  refine ⟨a, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ a, ?_⟩⟩
  exact fun b ↦ ha ▸ Finset.le_sup' θ (Finset.mem_univ b)

/-- Canonical deterministic best-arm selector $\arg\max_{a \in [K]} \theta_a$, breaking ties by
smallest index in $\mathrm{Fin}\,K$. -/
noncomputable def bestArm {K : ℕ} [NeZero K] (θ : Fin K → ℝ) : Fin K :=
  (@Finset.filter (Fin K) (IsOptimalArm θ) (Classical.decPred _) Finset.univ).min'
    (optimalArms_nonempty θ)
lemma bestArm_def {K : ℕ} [NeZero K] (θ : Fin K → ℝ) :
    bestArm θ = (@Finset.filter (Fin K) (IsOptimalArm θ) (Classical.decPred _) Finset.univ).min'
      (optimalArms_nonempty θ) := rfl

/-- For every $\theta \in \mathbb{R}^K$ ($K \ge 1$), `bestArm θ` is an optimal arm. -/
theorem isOptimalArm_bestArm {K : ℕ} [NeZero K] (θ : Fin K → ℝ) :
    IsOptimalArm θ (bestArm θ) :=
  ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp
    (Finset.min'_mem _ (optimalArms_nonempty θ))).2

/-- Every optimal arm has index at least `bestArm θ`. -/
lemma bestArm_le_of_isOptimalArm {K : ℕ} [NeZero K] {θ : Fin K → ℝ} {a : Fin K}
    (ha : IsOptimalArm θ a) : bestArm θ ≤ a :=
  Finset.min'_le _ a
    ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ a, ha⟩)

/-- Characterization of `bestArm θ = a` via optimality and strict dominance over earlier arms. -/
theorem bestArm_eq_iff {K : ℕ} [NeZero K] {θ : Fin K → ℝ} {a : Fin K} :
    bestArm θ = a ↔ IsOptimalArm θ a ∧ ∀ c : Fin K, c < a → θ c < θ a := by
  refine ⟨fun h ↦ ?_, fun ⟨hopt, hlt⟩ ↦ le_antisymm (bestArm_le_of_isOptimalArm hopt) ?_⟩
  · subst h
    refine ⟨isOptimalArm_bestArm θ, fun c hc ↦ lt_of_le_of_ne (isOptimalArm_bestArm θ c) ?_⟩
    exact fun heq ↦ not_le_of_gt hc (bestArm_le_of_isOptimalArm fun b ↦
      (isOptimalArm_bestArm θ b).trans_eq heq.symm)
  · by_contra! hgt
    exact not_lt_of_ge (isOptimalArm_bestArm θ a) (hlt (bestArm θ) hgt)

/-- If arm $a$ strictly dominates every $b \ne a$, then `bestArm θ = a`. -/
theorem HasUniqueBestArm.bestArm_eq {K : ℕ} [NeZero K] {θ : Fin K → ℝ} {a : Fin K}
    (h : ∀ b ≠ a, θ b < θ a) : bestArm θ = a :=
  bestArm_eq_iff.mpr
    ⟨fun b ↦ if hba : b = a then hba ▸ le_rfl else (h b hba).le, fun c hc ↦ h c hc.ne⟩

/-- Under `HasUniqueBestArm θ`, every $b \ne \mathrm{bestArm}(\theta)$ has strictly smaller mean. -/
theorem HasUniqueBestArm.lt_bestArm {K : ℕ} [NeZero K] {θ : Fin K → ℝ} (h : HasUniqueBestArm θ)
    {b : Fin K} (hb : b ≠ bestArm θ) : θ b < θ (bestArm θ) := by
  obtain ⟨a, ha⟩ := h
  have hbest : bestArm θ = a := HasUniqueBestArm.bestArm_eq ha
  rw [hbest] at hb ⊢
  exact ha b hb

/-- The canonical best-arm map `bestArm : (Fin K → ℝ) → Fin K` is Borel measurable. -/
theorem measurable_bestArm {K : ℕ} [NeZero K] : Measurable (bestArm (K := K)) := by
  refine measurable_to_countable' fun a ↦ ?_
  have hpre : bestArm ⁻¹' ({a} : Set (Fin K)) =
      (⋂ b : Fin K, {θ : Fin K → ℝ | θ b ≤ θ a}) ∩
        ⋂ c ∈ Finset.univ.filter (· < a), {θ : Fin K → ℝ | θ c < θ a} := by
    ext θ; simp [bestArm_eq_iff, IsOptimalArm]
  rw [hpre]
  exact (MeasurableSet.iInter fun b ↦
      (isClosed_le (continuous_apply b) (continuous_apply a)).measurableSet).inter
    ((Finset.univ.filter (· < a)).measurableSet_biInter fun c _ ↦
      (isOpen_lt (continuous_apply c) (continuous_apply a)).measurableSet)

private lemma exists_ne_fin {K : ℕ} (hK : 2 ≤ K) (a : Fin K) : ∃ b : Fin K, b ≠ a := by
  refine ⟨if a.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩, fun h ↦ ?_⟩
  have hval := congrArg Fin.val h
  by_cases ha0 : a.val = 0
  · simp [ha0] at hval
  · simp [ha0] at hval; omega

/-- Open alternative set $\{ \theta \in \Theta \mid a_0 \notin \arg\max_b \theta_b \}$ for $a_0$. -/
def altForArm (K : ℕ) (a₀ : Fin K) : Set (Fin K → ℝ) := {θ ∈ paramSpace K | ¬ IsOptimalArm θ a₀}
lemma altForArm_def (K : ℕ) (a₀ : Fin K) :
    altForArm K a₀ = {θ ∈ paramSpace K | ¬ IsOptimalArm θ a₀} := rfl
@[simp, grind =] lemma mem_altForArm_iff {K : ℕ} {a₀ : Fin K} {θ : Fin K → ℝ} :
    θ ∈ altForArm K a₀ ↔ θ ∈ paramSpace K ∧ ∃ b : Fin K, θ a₀ < θ b := by
  simp [altForArm, IsOptimalArm]

/-- Alternative set $\mathrm{Alt}(\theta) = \mathrm{altForArm}(K, \mathrm{bestArm}(\theta))$. -/
noncomputable def altSet {K : ℕ} [NeZero K] (θ : Fin K → ℝ) : Set (Fin K → ℝ) :=
  altForArm K (bestArm θ)
lemma altSet_def {K : ℕ} [NeZero K] (θ : Fin K → ℝ) : altSet θ = altForArm K (bestArm θ) := rfl
@[simp, grind =] lemma mem_altSet_iff {K : ℕ} [NeZero K] {θ θ' : Fin K → ℝ} :
    θ' ∈ altSet θ ↔ θ' ∈ paramSpace K ∧ ∃ b : Fin K, θ' (bestArm θ) < θ' b := mem_altForArm_iff

/-- For $K \ge 2$ and any $a_0 \in [K]$, `altForArm K a₀` is nonempty. -/
theorem altForArm_nonempty {K : ℕ} (hK : 2 ≤ K) (a₀ : Fin K) : (altForArm K a₀).Nonempty := by
  obtain ⟨b₀, hb₀⟩ := exists_ne_fin hK a₀
  refine ⟨fun a ↦ if a = a₀ then 1 / 4 else 3 / 4, mem_altForArm_iff.mpr ⟨?_, b₀, ?_⟩⟩
  · rw [mem_paramSpace_iff]; intro a; split_ifs <;> norm_num
  · simp [hb₀]; norm_num

/-- For $K \ge 2$ and any $\theta \in \mathbb{R}^K$, `altSet θ` is nonempty. -/
theorem altSet_nonempty {K : ℕ} [NeZero K] (hK : 2 ≤ K) (θ : Fin K → ℝ) : (altSet θ).Nonempty :=
  altForArm_nonempty hK (bestArm θ)

/-- Compactified alternative set $\{ \theta \in [0, 1]^K \mid \exists b \ne a_0,\,
\theta_{a_0} \le \theta_b \}$. -/
def closedAltForArm (K : ℕ) (a₀ : Fin K) : Set (Fin K → ℝ) :=
  {θ ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1) | ∃ b ≠ a₀, θ a₀ ≤ θ b}
lemma closedAltForArm_def (K : ℕ) (a₀ : Fin K) :
    closedAltForArm K a₀ =
      {θ ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1) | ∃ b ≠ a₀, θ a₀ ≤ θ b} := rfl
@[simp, grind =] lemma mem_closedAltForArm_iff {K : ℕ} {a₀ : Fin K} {θ : Fin K → ℝ} :
    θ ∈ closedAltForArm K a₀ ↔ (∀ a, θ a ∈ Set.Icc (0 : ℝ) 1) ∧ ∃ b ≠ a₀, θ a₀ ≤ θ b := by
  rw [closedAltForArm, Set.mem_ofPred_eq, Set.mem_univ_pi]

/-- Every open alternative in `altForArm K a₀` belongs to `closedAltForArm K a₀`. -/
theorem altForArm_subset_closedAltForArm (K : ℕ) (a₀ : Fin K) :
    altForArm K a₀ ⊆ closedAltForArm K a₀ := fun _ hθ ↦ by
  obtain ⟨hparam, b, hlt⟩ := mem_altForArm_iff.mp hθ
  exact mem_closedAltForArm_iff.mpr ⟨mem_Icc_of_mem_paramSpace hparam,
    b, fun hba ↦ lt_irrefl _ (hba ▸ hlt), hlt.le⟩

/-- For $K \ge 2$, `closedAltForArm K a₀` is nonempty. -/
theorem closedAltForArm_nonempty {K : ℕ} (hK : 2 ≤ K) (a₀ : Fin K) :
    (closedAltForArm K a₀).Nonempty :=
  (altForArm_nonempty hK a₀).mono (altForArm_subset_closedAltForArm K a₀)

/-- The compactified alternative set `closedAltForArm K a₀` is compact in $\mathbb{R}^K$. -/
theorem isCompact_closedAltForArm (K : ℕ) (a₀ : Fin K) : IsCompact (closedAltForArm K a₀) := by
  change IsCompact ((Set.pi Set.univ fun _ : Fin K ↦ Set.Icc (0 : ℝ) 1) ∩
    {θ : Fin K → ℝ | ∃ b ≠ a₀, θ a₀ ≤ θ b})
  refine (isCompact_univ_pi fun _ : Fin K ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).inter_right ?_
  have heq : {θ : Fin K → ℝ | ∃ b ≠ a₀, θ a₀ ≤ θ b} =
      ⋃ b ∈ Finset.univ.erase a₀, {θ : Fin K → ℝ | θ a₀ ≤ θ b} := by ext θ; simp
  rw [heq]
  exact (Finset.univ.erase a₀).finite_toSet.isClosed_biUnion fun b _ ↦
    isClosed_le (continuous_apply a₀) (continuous_apply b)

/-- Minimum optimality gap $\Delta_{\min}(\theta) = \theta_{a^*} - \max_{b \ne a^*} \theta_b$
($0$ when $K = 1$). -/
noncomputable def minGap {K : ℕ} [NeZero K] (θ : Fin K → ℝ) : ℝ :=
  if h : (Finset.univ.erase (bestArm θ)).Nonempty then
    θ (bestArm θ) - (Finset.univ.erase (bestArm θ)).sup' h θ
  else 0
lemma minGap_def {K : ℕ} [NeZero K] (θ : Fin K → ℝ) :
    minGap θ = if h : (Finset.univ.erase (bestArm θ)).Nonempty then
      θ (bestArm θ) - (Finset.univ.erase (bestArm θ)).sup' h θ else 0 := rfl

/-- For $K \ge 2$ and an instance $\theta$ with a unique best arm, `0 < minGap θ`. -/
theorem minGap_pos {K : ℕ} [NeZero K] (hK : 2 ≤ K) {θ : Fin K → ℝ} (huniq : HasUniqueBestArm θ) :
    0 < minGap θ := by
  obtain ⟨b₀, hb₀⟩ := exists_ne_fin hK (bestArm θ)
  have hne : (Finset.univ.erase (bestArm θ)).Nonempty :=
    ⟨b₀, Finset.mem_erase.mpr ⟨hb₀, Finset.mem_univ b₀⟩⟩
  simp only [minGap_def, hne, ↓reduceDIte]
  exact sub_pos.mpr ((Finset.sup'_lt_iff hne).mpr fun b hb ↦
    huniq.lt_bestArm (Finset.mem_erase.mp hb).1)

/-- Every suboptimal arm $b \ne \mathrm{bestArm}(\theta)$ satisfies
$\theta_b \le \theta_{\mathrm{bestArm}(\theta)} - \mathrm{minGap}(\theta)$. -/
theorem le_bestArm_sub_minGap {K : ℕ} [NeZero K] {θ : Fin K → ℝ} {b : Fin K}
    (hb : b ≠ bestArm θ) : θ b ≤ θ (bestArm θ) - minGap θ := by
  have hmem : b ∈ Finset.univ.erase (bestArm θ) := Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩
  have hne : (Finset.univ.erase (bestArm θ)).Nonempty := ⟨b, hmem⟩
  simp only [minGap_def, hne, ↓reduceDIte]
  linarith [Finset.le_sup' θ hmem]

/-- Boundary margin $\xi_\theta = \frac{1}{4} \min_{a \in [K]} \min(\theta_a, 1 - \theta_a)$. -/
noncomputable def marginXi {K : ℕ} [NeZero K] (θ : Fin K → ℝ) : ℝ :=
  (1 / 4) * Finset.univ.inf' Finset.univ_nonempty (fun a ↦ min (θ a) (1 - θ a))
lemma marginXi_def {K : ℕ} [NeZero K] (θ : Fin K → ℝ) :
    marginXi θ = (1 / 4) * Finset.univ.inf' Finset.univ_nonempty (fun a ↦ min (θ a) (1 - θ a)) :=
  rfl

/-- For $\theta \in \Theta$, the boundary margin satisfies $0 < \xi_\theta$. -/
theorem marginXi_pos {K : ℕ} [NeZero K] {θ : Fin K → ℝ} (hθ : θ ∈ paramSpace K) :
    0 < marginXi θ := by
  rw [marginXi_def]
  refine mul_pos (by norm_num) ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun a _ ↦ ?_)
  exact lt_min (mem_paramSpace_iff.mp hθ a).1 (sub_pos.mpr (mem_paramSpace_iff.mp hθ a).2)

/-- For every $\theta \in \mathbb{R}^K$ ($K \ge 1$), $\xi_\theta \le 1 / 8$. -/
theorem marginXi_le_one_eighth {K : ℕ} [NeZero K] (θ : Fin K → ℝ) : marginXi θ ≤ 1 / 8 := by
  rw [marginXi_def]
  have h0 := Finset.inf'_le (fun a ↦ min (θ a) (1 - θ a)) (Finset.mem_univ (0 : Fin K))
  linarith [min_le_left (θ 0) (1 - θ 0), min_le_right (θ 0) (1 - θ 0)]

/-- For every arm $a \in [K]$, $4 \xi_\theta \le \theta_a$. -/
theorem four_mul_marginXi_le {K : ℕ} [NeZero K] (θ : Fin K → ℝ) (a : Fin K) :
    4 * marginXi θ ≤ θ a := by
  rw [marginXi_def]
  linarith [Finset.inf'_le (fun b ↦ min (θ b) (1 - θ b)) (Finset.mem_univ a),
    min_le_left (θ a) (1 - θ a)]

/-- For every arm $a \in [K]$, $\theta_a \le 1 - 4 \xi_\theta$. -/
theorem le_one_sub_four_mul_marginXi {K : ℕ} [NeZero K] (θ : Fin K → ℝ) (a : Fin K) :
    θ a ≤ 1 - 4 * marginXi θ := by
  rw [marginXi_def]
  linarith [Finset.inf'_le (fun b ↦ min (θ b) (1 - θ b)) (Finset.mem_univ a),
    min_le_right (θ a) (1 - θ a)]

/-- Instance Lipschitz constant $C_\theta = \frac{1}{3 \xi_\theta (1 - 3 \xi_\theta)}$. -/
noncomputable def lipschitzConst {K : ℕ} [NeZero K] (θ : Fin K → ℝ) : ℝ :=
  1 / (3 * marginXi θ * (1 - 3 * marginXi θ))
lemma lipschitzConst_def {K : ℕ} [NeZero K] (θ : Fin K → ℝ) :
    lipschitzConst θ = 1 / (3 * marginXi θ * (1 - 3 * marginXi θ)) := rfl

/-- For $\theta \in \Theta$, the Lipschitz constant satisfies $0 < C_\theta$. -/
theorem lipschitzConst_pos {K : ℕ} [NeZero K] {θ : Fin K → ℝ} (hθ : θ ∈ paramSpace K) :
    0 < lipschitzConst θ := by
  rw [lipschitzConst_def]
  exact div_pos one_pos (mul_pos (by linarith [marginXi_pos hθ])
    (by linarith [marginXi_le_one_eighth θ]))

/-! ### 2. Transcripts, Pull Counts, Reward Tables, Causal Policies, and $\varepsilon$-DP -/

/-- Bandit interaction transcript $(A_0, \dots, A_{T-1}, A_{\mathrm{out}}) \in [K]^T \times [K]$. -/
abbrev Transcript (K T : ℕ) := (Fin T → Fin K) × Fin K

/-- Number of pulls $N_{a, t}$ of arm $a \in [K]$ strictly before index $t \in \mathbb{N}$. -/
def armPullCount {K T : ℕ} (A : Fin T → Fin K) (a : Fin K) (t : ℕ) : ℕ :=
  (Finset.univ.filter (fun s : Fin T ↦ s.val < t ∧ A s = a)).card
lemma armPullCount_def {K T : ℕ} (A : Fin T → Fin K) (a : Fin K) (t : ℕ) :
    armPullCount A a t = (Finset.univ.filter (fun s : Fin T ↦ s.val < t ∧ A s = a)).card := rfl
@[simp, grind =] lemma armPullCount_zero {K T : ℕ} (A : Fin T → Fin K) (a : Fin K) :
    armPullCount A a 0 = 0 := by simp [armPullCount]

/-- One-step recursion for `armPullCount` at round $t \in \mathrm{Fin}\,T$. -/
theorem armPullCount_succ {K T : ℕ} (A : Fin T → Fin K) (a : Fin K) (t : Fin T) :
    armPullCount A a (t.val + 1) = armPullCount A a t.val + if A t = a then 1 else 0 := by
  rw [armPullCount_def, armPullCount_def]
  by_cases hAt : A t = a
  · have hset : Finset.univ.filter (fun s : Fin T ↦ s.val < t.val + 1 ∧ A s = a) =
        insert t (Finset.univ.filter (fun s : Fin T ↦ s.val < t.val ∧ A s = a)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      refine ⟨fun ⟨hlt, hs⟩ ↦ ?_, fun h ↦ ?_⟩
      · exact (Nat.lt_succ_iff_lt_or_eq.mp hlt).elim (fun h' ↦ Or.inr ⟨h', hs⟩)
          (fun heq ↦ Or.inl (Fin.ext heq))
      · exact h.elim (fun hst ↦ ⟨hst ▸ Nat.lt_succ_self t.val, hst ▸ hAt⟩)
          (fun ⟨hlt, hs⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hs⟩)
    have hnotMem : t ∉ Finset.univ.filter (fun s : Fin T ↦ s.val < t.val ∧ A s = a) := by simp
    rw [hset, Finset.card_insert_of_notMem hnotMem]
    simp [hAt]
  · have hset : Finset.univ.filter (fun s : Fin T ↦ s.val < t.val + 1 ∧ A s = a) =
        Finset.univ.filter (fun s : Fin T ↦ s.val < t.val ∧ A s = a) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hlt, hs⟩ ↦ ⟨?_, hs⟩, fun ⟨hlt, hs⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hs⟩⟩
      exact (Nat.lt_succ_iff_lt_or_eq.mp hlt).elim id fun heq ↦ absurd (Fin.ext heq ▸ hs) hAt
    rw [hset]
    simp [hAt]

/-- Across all arms $a \in [K]$, the pull counts up to round $t$ sum to $\min(t, T)$. -/
theorem sum_armPullCount_eq_min {K T : ℕ} (A : Fin T → Fin K) (t : ℕ) :
    ∑ a : Fin K, armPullCount A a t = min t T := by
  let U : Finset (Fin T) := Finset.univ.filter (fun s : Fin T ↦ s.val < t)
  have hfib : ∑ a : Fin K, armPullCount A a t = U.card := by
    have heq : ∀ a : Fin K, armPullCount A a t = (U.filter (fun s ↦ A s = a)).card := fun a ↦ by
      simp [armPullCount, U, Finset.filter_filter, and_comm]
    simp_rw [heq]
    exact (Finset.card_eq_sum_card_fiberwise fun s _ ↦ Finset.mem_univ (A s)).symm
  rw [hfib]
  have hbij : U.card = (Finset.univ : Finset (Fin (min t T))).card :=
    Finset.card_bij (fun (s : Fin T) (hs : s ∈ U) ↦
        (⟨s.val, lt_min (Finset.mem_filter.mp hs).2 s.isLt⟩ : Fin (min t T)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun i _ ↦ ⟨⟨i.val, i.isLt.trans_le (min_le_right t T)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt.trans_le (min_le_left t T)⟩, rfl⟩)
  simpa using hbij

/-- Across all arms $a \in [K]$, the full-budget pull counts at $T$ sum to $T$. -/
@[simp] theorem sum_armPullCount_full {K T : ℕ} (A : Fin T → Fin K) :
    ∑ a : Fin K, armPullCount A a T = T := by
  rw [sum_armPullCount_eq_min, min_self]

/-- For every arm $a$ and time $t$, `armPullCount A a t ≤ min t T`. -/
theorem armPullCount_le {K T : ℕ} (A : Fin T → Fin K) (a : Fin K) (t : ℕ) :
    armPullCount A a t ≤ min t T :=
  (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)).trans_eq
    (sum_armPullCount_eq_min A t)

/-- Monotonicity of `armPullCount` in the time parameter $t$. -/
lemma armPullCount_mono {K T : ℕ} (A : Fin T → Fin K) (a : Fin K) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    armPullCount A a t₁ ≤ armPullCount A a t₂ :=
  Finset.card_le_card fun _ hs ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact ⟨hs.1.trans_le h, hs.2⟩

/-- Zero-indexed occurrence count $N_{A_s, s} \in \mathrm{Fin}\,T$ at round $s$. -/
def localPullIdx {K T : ℕ} (A : Fin T → Fin K) (s : Fin T) : Fin T :=
  ⟨armPullCount A (A s) s.val,
    (armPullCount_le A (A s) s.val).trans_lt ((min_le_left s.val T).trans_lt s.isLt)⟩
lemma localPullIdx_def {K T : ℕ} (A : Fin T → Fin K) (s : Fin T) :
    localPullIdx A s = ⟨armPullCount A (A s) s.val,
      (armPullCount_le A (A s) s.val).trans_lt ((min_le_left s.val T).trans_lt s.isLt)⟩ := rfl
@[simp, grind =] lemma localPullIdx_val {K T : ℕ} (A : Fin T → Fin K) (s : Fin T) :
    (localPullIdx A s).val = armPullCount A (A s) s.val := rfl

/-- Distinct rounds map to distinct `(arm, occurrence)` pairs `(A s, localPullIdx A s)`. -/
theorem injective_arm_localPullIdx {K T : ℕ} (A : Fin T → Fin K) :
    Function.Injective (fun s : Fin T ↦ (A s, localPullIdx A s)) := by
  have hlt_card : ∀ {s₁ s₂ : Fin T}, s₁.val < s₂.val → A s₁ = A s₂ →
      armPullCount A (A s₁) s₁.val < armPullCount A (A s₂) s₂.val := fun {s₁ s₂} hlt hA ↦ by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun u hu ↦ ?_, fun hset ↦ ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact ⟨hu.1.trans hlt, hu.2.trans hA⟩
    · have hs₁ : s₁ ∈ Finset.univ.filter (fun u : Fin T ↦ u.val < s₂.val ∧ A u = A s₂) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ s₁, hlt, hA⟩
      have hs₁' := hset ▸ hs₁
      simp at hs₁'
  intro s₁ s₂ h
  have hA : A s₁ = A s₂ := congrArg Prod.fst h
  have hidx : armPullCount A (A s₁) s₁.val = armPullCount A (A s₂) s₂.val :=
    congrArg (fun p : Fin K × Fin T ↦ p.2.val) h
  rcases lt_trichotomy s₁.val s₂.val with hlt | heq | hgt
  · exact absurd hidx (hlt_card hlt hA).ne
  · exact Fin.ext heq
  · exact absurd hidx.symm (hlt_card hgt hA.symm).ne

/-- Potential-reward table $r \in \{0, 1\}^{K \times T}$ on `Fin (K * T) → Bool`. -/
abbrev RewardTable (K T : ℕ) := Fin (K * T) → Bool

/-- Flat cell index $(a, s) \mapsto \mathrm{finProdFinEquiv}(a, s) \in \mathrm{Fin}(K T)$. -/
def tableCell {K T : ℕ} (a : Fin K) (s : Fin T) : Fin (K * T) := finProdFinEquiv (a, s)
lemma tableCell_def {K T : ℕ} (a : Fin K) (s : Fin T) : tableCell a s = finProdFinEquiv (a, s) :=
  rfl
@[grind =] lemma finProdFinEquiv_symm_tableCell {K T : ℕ} (a : Fin K) (s : Fin T) :
    finProdFinEquiv.symm (tableCell a s) = (a, s) := finProdFinEquiv.symm_apply_apply (a, s)
@[simp, grind =] lemma tableCell_inj {K T : ℕ} {a₁ a₂ : Fin K} {s₁ s₂ : Fin T} :
    tableCell a₁ s₁ = tableCell a₂ s₂ ↔ a₁ = a₂ ∧ s₁ = s₂ := by simp [tableCell]

/-- Reward tables $r, r'$ are neighboring if they agree outside at most one cell $(a_0, s_0)$. -/
def NeighboringTables {K T : ℕ} (r r' : RewardTable K T) : Prop :=
  ∃ a₀ : Fin K, ∃ s₀ : Fin T, ∀ a : Fin K, ∀ s : Fin T,
    (a, s) ≠ (a₀, s₀) → r (tableCell a s) = r' (tableCell a s)
lemma neighboringTables_def {K T : ℕ} (r r' : RewardTable K T) :
    NeighboringTables r r' = ∃ a₀ : Fin K, ∃ s₀ : Fin T, ∀ a : Fin K, ∀ s : Fin T,
      (a, s) ≠ (a₀, s₀) → r (tableCell a s) = r' (tableCell a s) := rfl

lemma NeighboringTables.symm {K T : ℕ} {r r' : RewardTable K T} (h : NeighboringTables r r') :
    NeighboringTables r' r :=
  let ⟨a₀, s₀, hEq⟩ := h; ⟨a₀, s₀, fun a s hne ↦ (hEq a s hne).symm⟩

/-- Equivalence between `NeighboringTables` and `InformationTheory.AdjacentDatasets`. -/
@[simp, grind =]
theorem neighboringTables_iff_adjacentDatasets {K T : ℕ} {r r' : RewardTable K T} :
    NeighboringTables r r' ↔ InformationTheory.AdjacentDatasets r r' := by
  rw [NeighboringTables, InformationTheory.adjacentDatasets_iff]
  refine ⟨fun ⟨a₀, s₀, h⟩ ↦ ⟨tableCell a₀ s₀, fun i hi ↦ ?_⟩, fun ⟨i₀, h⟩ ↦ ?_⟩
  · obtain ⟨⟨a, s⟩, rfl⟩ := finProdFinEquiv.surjective i
    exact h a s fun heq ↦ hi (congrArg finProdFinEquiv heq)
  · exact ⟨(finProdFinEquiv.symm i₀).1, (finProdFinEquiv.symm i₀).2, fun a s hne ↦
      h (tableCell a s) fun heq ↦
        hne (by simpa [tableCell] using congrArg finProdFinEquiv.symm heq)⟩

/-- Sequential rewards $X_s = r_{A_s, N_{A_s, s}}$ extracted along arm sequence $A$ from $r$. -/
def extractSeqRewards {K T : ℕ} (r : RewardTable K T) (A : Fin T → Fin K) : Fin T → Bool :=
  fun s ↦ r (tableCell (A s) (localPullIdx A s))
lemma extractSeqRewards_def {K T : ℕ} (r : RewardTable K T) (A : Fin T → Fin K) :
    extractSeqRewards r A = fun s ↦ r (tableCell (A s) (localPullIdx A s)) := rfl
@[simp, grind =] lemma extractSeqRewards_apply {K T : ℕ} (r : RewardTable K T)
    (A : Fin T → Fin K) (s : Fin T) :
    extractSeqRewards r A s = r (tableCell (A s) (localPullIdx A s)) := rfl

/-- Causal sequential fixed-budget bandit policy $\pi$ on $K$ arms and horizon $T$. -/
@[ext]
structure Policy (K T : ℕ) where
  /-- Transcript distribution given a sequential reward vector $x \in \{0, 1\}^T$. -/
  seqKernel : (Fin T → Bool) → PMF (Transcript K T)
  /-- Non-anticipativity: $(A_0, \dots, A_{t-1})$ depends only on $(X_0, \dots, X_{t-2})$. -/
  causal : ∀ (t : ℕ) (ht : t ≤ T) (aPre : Fin t → Fin K) (x x' : Fin T → Bool),
    (∀ s : Fin T, s.val + 1 < t → x s = x' s) →
    (∑ tr ∈ Finset.univ.filter
        (fun tr : Transcript K T ↦ ∀ i : Fin t, tr.1 ⟨i.val, i.isLt.trans_le ht⟩ = aPre i),
      (seqKernel x tr).toReal) =
    (∑ tr ∈ Finset.univ.filter
        (fun tr : Transcript K T ↦ ∀ i : Fin t, tr.1 ⟨i.val, i.isLt.trans_le ht⟩ = aPre i),
      (seqKernel x' tr).toReal)

/-- Finset of transcripts matching a length-$t$ arm prefix `aPre`. -/
def prefixTranscripts {K T t : ℕ} (ht : t ≤ T) (aPre : Fin t → Fin K) : Finset (Transcript K T) :=
  Finset.univ.filter fun tr : Transcript K T ↦
    ∀ i : Fin t, tr.1 ⟨i.val, i.isLt.trans_le ht⟩ = aPre i

lemma sum_prefixTranscripts_eq_sum_snoc {K T t : ℕ} (ht1 : t + 1 ≤ T) (aPre : Fin t → Fin K)
    (f : Transcript K T → ℝ) :
    ∑ tr ∈ prefixTranscripts (Nat.le_of_succ_le ht1) aPre, f tr =
      ∑ a : Fin K, ∑ tr ∈ prefixTranscripts ht1 (Fin.snoc (α := fun _ ↦ Fin K) aPre a), f tr := by
  let ht := Nat.le_of_succ_le ht1
  have hpart : ∀ a : Fin K, prefixTranscripts ht1 (Fin.snoc (α := fun _ ↦ Fin K) aPre a) =
      (prefixTranscripts ht aPre).filter (fun tr ↦ tr.1 ⟨t, ht1⟩ = a) := fun a ↦ by
    ext tr
    simp only [prefixTranscripts, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last]
    exact ⟨fun ⟨hinit, hlast⟩ ↦ ⟨hinit, hlast⟩, fun ⟨hinit, hlast⟩ ↦ ⟨hinit, hlast⟩⟩
  simp_rw [hpart]
  exact (Finset.sum_fiberwise_of_maps_to (fun tr _ ↦ Finset.mem_univ (tr.1 ⟨t, ht1⟩)) f).symm

lemma sum_prefixTranscripts_full {K T : ℕ} (A : Fin T → Fin K) (f : Transcript K T → ℝ) :
    ∑ tr ∈ prefixTranscripts le_rfl A, f tr = ∑ aOut : Fin K, f (A, aOut) := by
  have hset : prefixTranscripts le_rfl A =
      Finset.univ.map ⟨fun aOut : Fin K ↦ ((A, aOut) : Transcript K T),
        fun _ _ h ↦ congrArg Prod.snd h⟩ := by
    ext ⟨A', aOut⟩
    simp only [prefixTranscripts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      ← funext_iff]
    exact ⟨fun h ↦ ⟨aOut, Prod.ext h.symm rfl⟩, fun ⟨_, h⟩ ↦ (congrArg Prod.fst h).symm⟩
  rw [hset, Finset.sum_map]; rfl

private def prefixRewards {K T t : ℕ} (r : RewardTable K T) (ht : t ≤ T)
    (aPre : Fin t → Fin K) : Fin T → Bool := fun s ↦
  if hs : s.val < t then
    let c := (Finset.univ.filter (fun i : Fin t ↦ i.val < s.val ∧ aPre i = aPre ⟨s.val, hs⟩)).card
    have hc : c < T := by
      have hlt : c < t := (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ _, fun hEq ↦ by
          have hmem : (⟨s.val, hs⟩ : Fin t) ∈ Finset.univ := Finset.mem_univ _
          have hmem' := hEq ▸ hmem; simp at hmem'⟩)).trans_eq (by simp)
      exact hlt.trans_le ht
    r (tableCell (aPre ⟨s.val, hs⟩) ⟨c, hc⟩)
  else false

private lemma prefixRewards_snoc_eq {K T t : ℕ} (r : RewardTable K T) (ht1 : t + 1 ≤ T)
    (aPre : Fin t → Fin K) (a : Fin K) {s : Fin T} (hs : s.val + 1 < t + 1) :
    prefixRewards r ht1 (Fin.snoc (α := fun _ ↦ Fin K) aPre a) s =
      prefixRewards r (Nat.le_of_succ_le ht1) aPre s := by
  have hst : s.val < t := Nat.lt_of_succ_lt_succ hs
  have hst1 : s.val < t + 1 := Nat.lt_succ_of_lt hst
  have hs_snoc : Fin.snoc (α := fun _ ↦ Fin K) aPre a ⟨s.val, hst1⟩ = aPre ⟨s.val, hst⟩ := by
    rw [show (⟨s.val, hst1⟩ : Fin (t + 1)) = (⟨s.val, hst⟩ : Fin t).castSucc from rfl,
      Fin.snoc_castSucc]
  have hcard : (Finset.univ.filter (fun i : Fin (t + 1) ↦ i.val < s.val ∧
        Fin.snoc (α := fun _ ↦ Fin K) aPre a i =
          Fin.snoc (α := fun _ ↦ Fin K) aPre a ⟨s.val, hst1⟩)).card =
      (Finset.univ.filter (fun i : Fin t ↦ i.val < s.val ∧ aPre i = aPre ⟨s.val, hst⟩)).card := by
    refine Finset.card_bij
      (fun (i : Fin (t + 1)) hi ↦ (⟨i.val, (Finset.mem_filter.mp hi).2.1.trans hst⟩ : Fin t))
      (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun j hj ↦ ?_)
    · obtain ⟨-, hlt, heq⟩ := Finset.mem_filter.mp hi
      let j : Fin t := ⟨i.val, hlt.trans hst⟩
      have hi_snoc : Fin.snoc (α := fun _ ↦ Fin K) aPre a i = aPre j := by
        rw [show i = j.castSucc from rfl, Fin.snoc_castSucc]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hi_snoc.symm.trans (heq.trans hs_snoc)⟩
    · obtain ⟨-, hlt, heq⟩ := Finset.mem_filter.mp hj
      exact ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt,
        by rw [Fin.snoc_castSucc, hs_snoc, heq]⟩, rfl⟩
  simp only [prefixRewards, hst1, hst, ↓reduceDIte]
  congr 1
  exact tableCell_inj.mpr ⟨hs_snoc, Fin.ext hcard⟩

/-- Real probability mass assigned by policy $\pi$ to transcript `tr` on reward table $r$. -/
noncomputable def Policy.tableProb {K T : ℕ} (π : Policy K T) (r : RewardTable K T)
    (tr : Transcript K T) : ℝ :=
  (π.seqKernel (extractSeqRewards r tr.1) tr).toReal
lemma Policy.tableProb_def {K T : ℕ} (π : Policy K T) (r : RewardTable K T)
    (tr : Transcript K T) : π.tableProb r tr = (π.seqKernel (extractSeqRewards r tr.1) tr).toReal :=
  rfl

/-- Backward-induction normalization: `∑ tr, π.tableProb r tr = 1` for any causal policy $\pi$. -/
theorem Policy.sum_tableProb_eq_one {K T : ℕ} (π : Policy K T) (r : RewardTable K T) :
    ∑ tr : Transcript K T, π.tableProb r tr = 1 := by
  suffices ∀ (d t : ℕ) (hd : t + d = T) (aPre : Fin t → Fin K),
      ∑ tr ∈ prefixTranscripts (Nat.le.intro hd) aPre, π.tableProb r tr =
        ∑ tr ∈ prefixTranscripts (Nat.le.intro hd) aPre,
          (π.seqKernel (prefixRewards r (Nat.le.intro hd) aPre) tr).toReal by
    have h0 := this T 0 (Nat.zero_add T) Fin.elim0
    have huniv : prefixTranscripts (Nat.le.intro (Nat.zero_add T)) (Fin.elim0 : Fin 0 → Fin K) =
        Finset.univ := by ext tr; simp [prefixTranscripts]
    exact (huniv ▸ h0).trans (π.seqKernel _).sum_toReal_eq_one
  intro d
  induction d with
  | zero =>
    intro t hd aPre; subst hd
    refine Finset.sum_congr rfl fun tr htr ↦ ?_
    have hA : tr.1 = aPre := funext fun i ↦ (Finset.mem_filter.mp htr).2 i
    subst hA
    have hfull : prefixRewards r (Nat.le.intro rfl) tr.1 = extractSeqRewards r tr.1 := by
      ext s; simp [prefixRewards, extractSeqRewards, localPullIdx, armPullCount]
    rw [Policy.tableProb_def, hfull]
  | succ d ih =>
    intro t hd aPre
    have ht1 : t + 1 ≤ T := by omega
    have hd' : (t + 1) + d = T := by omega
    rw [show Nat.le.intro hd = Nat.le_of_succ_le ht1 from rfl,
      sum_prefixTranscripts_eq_sum_snoc ht1 aPre, sum_prefixTranscripts_eq_sum_snoc ht1 aPre]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [show ht1 = Nat.le.intro hd' from rfl, ih (t + 1) hd'
      (Fin.snoc (α := fun _ ↦ Fin K) aPre a)]
    exact π.causal (t + 1) (Nat.le.intro hd') (Fin.snoc (α := fun _ ↦ Fin K) aPre a) _ _
      fun s hs ↦ prefixRewards_snoc_eq r (Nat.le.intro hd') aPre a hs

/-- `π.tableProb r` is a probability distribution on `Transcript K T`. -/
theorem Policy.isProbDist_tableProb {K T : ℕ} (π : Policy K T) (r : RewardTable K T) :
    IsProbDist (π.tableProb r) :=
  isProbDist_iff.mpr ⟨fun _ ↦ ENNReal.toReal_nonneg, π.sum_tableProb_eq_one r⟩

/-- Transcript `PMF` induced by running causal policy $\pi$ on reward table $r$. -/
noncomputable def Policy.tablePMF {K T : ℕ} (π : Policy K T) (r : RewardTable K T) :
    PMF (Transcript K T) := (π.isProbDist_tableProb r).toPMF
lemma Policy.tablePMF_def {K T : ℕ} (π : Policy K T) (r : RewardTable K T) :
    π.tablePMF r = (π.isProbDist_tableProb r).toPMF := rfl
@[grind =] lemma Policy.tablePMF_apply {K T : ℕ} (π : Policy K T) (r : RewardTable K T)
    (tr : Transcript K T) : π.tablePMF r tr = ENNReal.ofReal (π.tableProb r tr) := rfl
@[simp, grind =] lemma Policy.toReal_tablePMF_apply {K T : ℕ} (π : Policy K T) (r : RewardTable K T)
    (tr : Transcript K T) : (π.tablePMF r tr).toReal = π.tableProb r tr :=
  (π.isProbDist_tableProb r).toReal_toPMF_apply tr

/-- Probability measure on `Transcript K T` induced by running policy $\pi$ on reward table $r$. -/
noncomputable def Policy.tableTranscriptMeasure {K T : ℕ} (π : Policy K T) (r : RewardTable K T) :
    Measure (Transcript K T) := (π.tablePMF r).toMeasure
lemma Policy.tableTranscriptMeasure_def {K T : ℕ} (π : Policy K T) (r : RewardTable K T) :
    π.tableTranscriptMeasure r = (π.tablePMF r).toMeasure := rfl

/-- `π.tableTranscriptMeasure r` is a probability measure on `Transcript K T`. -/
instance Policy.instIsProbabilityMeasureTableTranscript {K T : ℕ} (π : Policy K T)
    (r : RewardTable K T) : IsProbabilityMeasure (π.tableTranscriptMeasure r) := by
  rw [Policy.tableTranscriptMeasure_def]; infer_instance

@[simp, grind =] lemma Policy.tableTranscriptMeasure_real_singleton {K T : ℕ} (π : Policy K T)
    (r : RewardTable K T) (tr : Transcript K T) :
    (π.tableTranscriptMeasure r).real {tr} = π.tableProb r tr :=
  (π.isProbDist_tableProb r).measureReal_toMeasure_toPMF_singleton tr

/-- Constructor building a causal `Policy K T` from round-wise sampling rules and a final
recommendation rule. -/
noncomputable def Policy.ofRules {K T : ℕ}
    (sampleRule : (s : Fin T) → (Fin s.val → Fin K × Bool) → PMF (Fin K))
    (recRule : (Fin T → Fin K × Bool) → PMF (Fin K)) : Policy K T := by
  let prob (x : Fin T → Bool) (tr : Transcript K T) : ℝ :=
    (∏ s : Fin T, (sampleRule s (fun i : Fin s.val ↦
      (tr.1 ⟨i.val, i.isLt.trans s.isLt⟩, x ⟨i.val, i.isLt.trans s.isLt⟩)) (tr.1 s)).toReal) *
      (recRule (fun s ↦ (tr.1 s, x s)) tr.2).toReal
  have hprefix : ∀ (x : Fin T → Bool) (d t : ℕ) (hd : t + d = T) (aPre : Fin t → Fin K),
      ∑ tr ∈ prefixTranscripts (Nat.le.intro hd) aPre, prob x tr =
        ∏ s : Fin t, (sampleRule ⟨s.val, s.isLt.trans_le (Nat.le.intro hd)⟩
          (fun i : Fin s.val ↦ (aPre ⟨i.val, i.isLt.trans s.isLt⟩,
            x ⟨i.val, (i.isLt.trans s.isLt).trans_le (Nat.le.intro hd)⟩)) (aPre s)).toReal := by
    intro x d
    induction d with
    | zero =>
      intro t hd aPre
      have htT : T = t := by omega
      subst htT
      rw [show Nat.le.intro hd = le_rfl from rfl, sum_prefixTranscripts_full]
      simp only [prob, ← Finset.mul_sum, (recRule _).sum_toReal_eq_one, mul_one, Fin.eta]
    | succ d ih =>
      intro t hd aPre
      have ht1 : t + 1 ≤ T := by omega
      have hd' : (t + 1) + d = T := by omega
      rw [show Nat.le.intro hd = Nat.le_of_succ_le ht1 from rfl,
        sum_prefixTranscripts_eq_sum_snoc ht1 aPre]
      have hstep : ∀ a : Fin K,
          ∑ tr ∈ prefixTranscripts ht1 (Fin.snoc (α := fun _ ↦ Fin K) aPre a), prob x tr =
            (∏ s : Fin t, (sampleRule ⟨s.val, s.isLt.trans_le (Nat.le.intro hd)⟩
              (fun i : Fin s.val ↦ (aPre ⟨i.val, i.isLt.trans s.isLt⟩,
                x ⟨i.val, (i.isLt.trans s.isLt).trans_le (Nat.le.intro hd)⟩)) (aPre s)).toReal) *
              (sampleRule ⟨t, ht1⟩
                (fun i : Fin t ↦ (aPre i, x ⟨i.val, i.isLt.trans_le (Nat.le_of_succ_le ht1)⟩))
                a).toReal := fun a ↦ by
        rw [show ht1 = Nat.le.intro hd' from rfl,
          ih (t + 1) hd' (Fin.snoc (α := fun _ ↦ Fin K) aPre a), Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun s _ ↦ ?_
          simp only [Fin.val_castSucc, Fin.snoc_castSucc]
          congr 3; ext i : 1; refine Prod.ext ?_ rfl
          rw [show (⟨i.val, i.isLt.trans s.castSucc.isLt⟩ : Fin (t + 1)) =
            (⟨i.val, i.isLt.trans s.isLt⟩ : Fin t).castSucc from rfl, Fin.snoc_castSucc]
        · simp only [Fin.val_last, Fin.snoc_last]
          congr 3; ext i : 1; refine Prod.ext ?_ rfl
          rw [show (⟨i.val, i.isLt.trans (Fin.last t).isLt⟩ : Fin (t + 1)) = i.castSucc from rfl,
            Fin.snoc_castSucc]
      simp_rw [hstep, ← Finset.mul_sum, (sampleRule _ _).sum_toReal_eq_one, mul_one]
  have hprobDist : ∀ x, IsProbDist (prob x) := fun x ↦ by
    refine isProbDist_iff.mpr ⟨fun _ ↦ mul_nonneg
      (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) ENNReal.toReal_nonneg, ?_⟩
    have h0 := hprefix x T 0 (Nat.zero_add T) Fin.elim0
    have huniv : prefixTranscripts (Nat.le.intro (Nat.zero_add T)) (Fin.elim0 : Fin 0 → Fin K) =
        Finset.univ := by ext tr; simp [prefixTranscripts]
    simpa [huniv] using h0
  refine ⟨fun x ↦ (hprobDist x).toPMF, fun t ht aPre x x' hx ↦ ?_⟩
  simp_rw [(hprobDist x).toReal_toPMF_apply, (hprobDist x').toReal_toPMF_apply]
  have hd : t + (T - t) = T := Nat.add_sub_of_le ht
  change ∑ tr ∈ prefixTranscripts (Nat.le.intro hd) aPre, prob x tr =
    ∑ tr ∈ prefixTranscripts (Nat.le.intro hd) aPre, prob x' tr
  rw [hprefix x (T - t) t hd aPre, hprefix x' (T - t) t hd aPre]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  congr 3; ext i : 1
  exact Prod.ext rfl (hx _ ((Nat.succ_le_of_lt i.isLt).trans_lt s.isLt))

/-- Pure $\varepsilon$-differential privacy of a bandit policy $\pi$ on reward tables. -/
def Policy.IsEpsDP {K T : ℕ} (π : Policy K T) (ε : ℝ) : Prop :=
  InformationTheory.IsDifferentiallyPrivate π.tableTranscriptMeasure ε 0
lemma Policy.isEpsDP_def {K T : ℕ} (π : Policy K T) (ε : ℝ) :
    π.IsEpsDP ε = InformationTheory.IsDifferentiallyPrivate π.tableTranscriptMeasure ε 0 := rfl

/-- Equivalence between `Policy.IsEpsDP` and the eventwise reward-table inequality across
neighboring tables $r, r'$ and subsets $S \subseteq [K]^{T + 1}$. -/
theorem Policy.isEpsDP_iff {K T : ℕ} {π : Policy K T} {ε : ℝ} :
    π.IsEpsDP ε ↔
      ∀ r r' : RewardTable K T, NeighboringTables r r' → ∀ S : Set (Transcript K T),
        (π.tableTranscriptMeasure r).real S ≤
          Real.exp ε * (π.tableTranscriptMeasure r').real S := by
  rw [Policy.IsEpsDP, InformationTheory.isDifferentiallyPrivate_iff]
  refine ⟨fun h r r' hAdj S ↦ ?_, fun h r r' hAdj ↦ ?_⟩
  · have hInd := h r r' (neighboringTables_iff_adjacentDatasets.mp hAdj)
    simpa using (hInd.approxIndistinguishableReal S.toFinite.measurableSet).1
  · rw [InformationTheory.isApproxIndistinguishable_iff_forall]
    intro S _
    have hNb := neighboringTables_iff_adjacentDatasets.mpr hAdj
    rw [InformationTheory.approxIndistinguishableReal_iff]
    simpa using ⟨h r r' hNb S, h r' r hNb.symm S⟩

/-- Group privacy along sequential reward vectors for an $\varepsilon$-DP policy $\pi$. -/
theorem Policy.IsEpsDP.seqKernel_toReal_le_exp_mul {K T : ℕ} {π : Policy K T} {ε : ℝ}
    (hDP : π.IsEpsDP ε) (A : Fin T → Fin K) (aOut : Fin K) (x x' : Fin T → Bool) :
    (π.seqKernel x (A, aOut)).toReal ≤
      Real.exp (ε * (hammingDist x x' : ℝ)) * (π.seqKernel x' (A, aOut)).toReal := by
  classical
  let e : Fin T → Fin (K * T) := fun s ↦ tableCell (A s) (localPullIdx A s)
  have he : Function.Injective e := fun _ _ h ↦
    injective_arm_localPullIdx A (finProdFinEquiv.injective h)
  let r : RewardTable K T := Function.extend e x (fun _ ↦ false)
  let r' : RewardTable K T := Function.extend e x' (fun _ ↦ false)
  have hex_r : extractSeqRewards r A = x := funext fun s ↦ he.extend_apply x (fun _ ↦ false) s
  have hex_r' : extractSeqRewards r' A = x' := funext fun s ↦ he.extend_apply x' (fun _ ↦ false) s
  have hham : hammingDist r r' = hammingDist x x' := by
    have hmap : Finset.univ.filter (fun idx : Fin (K * T) ↦ r idx ≠ r' idx) =
        (Finset.univ.filter (fun s : Fin T ↦ x s ≠ x' s)).map ⟨e, he⟩ := by
      ext idx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      by_cases hmem : idx ∈ Set.range e
      · obtain ⟨s, rfl⟩ := hmem
        simp only [r, r', he.extend_apply, he.eq_iff, exists_eq_right]
      · simp only [r, r', Function.extend_apply' _ _ _ hmem, ne_self_iff_false, false_iff]
        rintro ⟨s, -, rfl⟩; exact hmem ⟨s, rfl⟩
    simpa [hammingDist] using congrArg Finset.card hmap
  have hsing := ((hDP.isApproxIndistinguishable_hammingDist_zero r r').approxIndistinguishableReal
    (MeasurableSet.singleton (A, aOut))).1
  simpa [Policy.tableTranscriptMeasure_real_singleton, Policy.tableProb_def, hex_r, hex_r', hham,
    mul_comm] using hsing

/-- Constant policy pulling and recommending `a₀` unconditionally at every round. -/
noncomputable def Policy.const {K T : ℕ} (a₀ : Fin K) : Policy K T where
  seqKernel _ := PMF.pure (fun _ ↦ a₀, a₀)
  causal _ _ _ _ _ _ := rfl

/-- The constant policy `Policy.const a₀` is $\varepsilon$-differentially private for any
$\varepsilon \ge 0$. -/
theorem Policy.isEpsDP_const {K T : ℕ} (a₀ : Fin K) {ε : ℝ} (hε : 0 ≤ ε) :
    (Policy.const (T := T) a₀).IsEpsDP ε := by
  refine Policy.isEpsDP_iff.mpr fun r r' _ S ↦ ?_
  have heq : (Policy.const (T := T) a₀).tablePMF r = (Policy.const (T := T) a₀).tablePMF r' := by
    ext tr; rfl
  simp only [Policy.tableTranscriptMeasure_def, heq]
  exact le_mul_of_one_le_left MeasureTheory.measureReal_nonneg (Real.one_le_exp hε)

/-- Bernoulli single-pull probability mass $p^b (1 - p)^{1 - b}$ on `Bool`. -/
def bernoulliArmProb (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p
lemma bernoulliArmProb_def (p : ℝ) (b : Bool) : bernoulliArmProb p b = if b then p else 1 - p := rfl
@[simp, grind =] lemma bernoulliArmProb_true (p : ℝ) : bernoulliArmProb p true = p := rfl
@[simp, grind =] lemma bernoulliArmProb_false (p : ℝ) : bernoulliArmProb p false = 1 - p := rfl
lemma sum_bernoulliArmProb (p : ℝ) : ∑ b : Bool, bernoulliArmProb p b = 1 := by simp

/-- For $p \in [0, 1]$, `bernoulliArmProb p` is a probability distribution on `Bool`. -/
theorem isProbDist_bernoulliArmProb {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsProbDist (bernoulliArmProb p) :=
  isProbDist_iff.mpr ⟨fun b ↦ by cases b <;> dsimp [bernoulliArmProb] <;> linarith [hp.1, hp.2],
    sum_bernoulliArmProb p⟩

/-- Bridge equating `(isProbDist_bernoulliArmProb hp).toPMF.toMeasure` with
`ProbabilityTheory.bernoulliMeasure true false ⟨p, hp⟩`. -/
theorem toMeasure_bernoulliArmProb_eq_bernoulliMeasure {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (isProbDist_bernoulliArmProb hp).toPMF.toMeasure = bernoulliMeasure true false ⟨p, hp⟩ := by
  refine eq_bernoulliMeasure (fun s _ ht hf ↦ ?_) (fun s _ ht hf ↦ ?_)
    (fun s _ ht hf ↦ ?_) (fun s _ ht hf ↦ ?_)
  · have hs_eq : s = Set.univ := by ext b; cases b <;> simp [ht, hf]
    rw [hs_eq, measure_univ]
  · have hs_eq : s = {true} := by ext b; cases b <;> simp [ht, hf]
    rw [hs_eq, (isProbDist_bernoulliArmProb hp).toMeasure_toPMF_singleton, bernoulliArmProb_true,
      ENNReal.ofReal_eq_coe_nnreal hp.1]; rfl
  · have hs_eq : s = {false} := by ext b; cases b <;> simp [ht, hf]
    rw [hs_eq, (isProbDist_bernoulliArmProb hp).toMeasure_toPMF_singleton, bernoulliArmProb_false,
      ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hp.2)]; rfl
  · have hs_eq : s = ∅ := by ext b; cases b <;> simp [ht, hf]
    simp [hs_eq]

/-- Product probability $\prod_{s=0}^{T-1} \mathrm{Ber}(\theta_{A_s})(x_s)$ along $A$. -/
def seqRewardProb {K T : ℕ} (θ : Fin K → ℝ) (A : Fin T → Fin K) (x : Fin T → Bool) : ℝ :=
  ∏ s : Fin T, bernoulliArmProb (θ (A s)) (x s)
lemma seqRewardProb_def {K T : ℕ} (θ : Fin K → ℝ) (A : Fin T → Fin K) (x : Fin T → Bool) :
    seqRewardProb θ A x = ∏ s : Fin T, bernoulliArmProb (θ (A s)) (x s) := rfl

lemma seqRewardProb_nonneg {K T : ℕ} {θ : Fin K → ℝ} (hθ : ∀ a, θ a ∈ Set.Icc (0 : ℝ) 1)
    (A : Fin T → Fin K) (x : Fin T → Bool) : 0 ≤ seqRewardProb θ A x :=
  Finset.prod_nonneg fun s _ ↦ (isProbDist_bernoulliArmProb (hθ (A s))).nonneg (x s)

/-- Product probability $\prod_{(a, s)} \mathrm{Ber}(\theta_a)(r_{a, s})$ of reward table $r$. -/
def tableRewardProb {K T : ℕ} (θ : Fin K → ℝ) (r : RewardTable K T) : ℝ :=
  ∏ idx : Fin (K * T), bernoulliArmProb (θ (finProdFinEquiv.symm idx).1) (r idx)
lemma tableRewardProb_def {K T : ℕ} (θ : Fin K → ℝ) (r : RewardTable K T) :
    tableRewardProb θ r =
      ∏ idx : Fin (K * T), bernoulliArmProb (θ (finProdFinEquiv.symm idx).1) (r idx) := rfl

lemma sum_tableRewardProb_eq_one {K T : ℕ} (θ : Fin K → ℝ) :
    ∑ r : RewardTable K T, tableRewardProb θ r = 1 := by
  simp_rw [tableRewardProb_def, ← Fintype.prod_sum, sum_bernoulliArmProb, Finset.prod_const_one]

/-- For $\theta \in [0, 1]^K$, `tableRewardProb θ` is a probability distribution on tables. -/
theorem isProbDist_tableRewardProb {K T : ℕ} {θ : Fin K → ℝ}
    (hθ : ∀ a, θ a ∈ Set.Icc (0 : ℝ) 1) : IsProbDist (tableRewardProb (T := T) θ) :=
  isProbDist_iff.mpr ⟨fun r ↦ Finset.prod_nonneg fun idx _ ↦
    (isProbDist_bernoulliArmProb (hθ _)).nonneg (r idx), sum_tableRewardProb_eq_one θ⟩

/-- Product Bernoulli `PMF` on reward tables $r \sim \bigotimes_{(a, s)} \mathrm{Ber}(\theta_a)$. -/
noncomputable def tableRewardPMF {K T : ℕ} (θ : Fin K → ℝ)
    (hθ : ∀ a, θ a ∈ Set.Icc (0 : ℝ) 1) : PMF (RewardTable K T) :=
  (isProbDist_tableRewardProb (T := T) hθ).toPMF

private lemma sum_tableRewardProb_mul_comp_extractSeqRewards {K T : ℕ} (θ : Fin K → ℝ)
    (A : Fin T → Fin K) (g : (Fin T → Bool) → ℝ) :
    ∑ r : RewardTable K T, tableRewardProb θ r * g (extractSeqRewards r A) =
      ∑ x : Fin T → Bool, seqRewardProb θ A x * g x := by
  classical
  let e : Fin T → Fin (K * T) := fun s ↦ tableCell (A s) (localPullIdx A s)
  have he : Function.Injective e := fun _ _ h ↦
    injective_arm_localPullIdx A (finProdFinEquiv.injective h)
  let eRange : Fin T ≃ Set.range e := Equiv.ofInjective e he
  let eSum : Set.range e ⊕ ↥(Set.range e)ᶜ ≃ Fin (K * T) := Equiv.Set.sumCompl (Set.range e)
  let ePi : RewardTable K T ≃ (Fin T → Bool) × (↥(Set.range e)ᶜ → Bool) :=
    (Equiv.arrowCongr eSum (Equiv.refl Bool)).symm.trans
      ((Equiv.sumArrowEquivProdArrow _ _ Bool).trans
        (Equiv.prodCongr (Equiv.arrowCongr eRange.symm (Equiv.refl Bool)) (Equiv.refl _)))
  have hex : ∀ r : RewardTable K T, extractSeqRewards r A = (ePi r).1 := fun r ↦ by
    ext s; change r (e s) = r (eSum (Sum.inl (eRange s))); simp [eSum, eRange]
  have hprod : ∀ r : RewardTable K T, tableRewardProb θ r = seqRewardProb θ A (ePi r).1 *
      ∏ v : ↥(Set.range e)ᶜ, bernoulliArmProb (θ (finProdFinEquiv.symm v.1).1) ((ePi r).2 v) :=
    fun r ↦ by
      rw [tableRewardProb_def, ← Equiv.prod_comp eSum, Fintype.prod_sum_type,
        ← Equiv.prod_comp eRange]
      congr 1
      refine Finset.prod_congr rfl fun s _ ↦ ?_
      change bernoulliArmProb (θ (finProdFinEquiv.symm (e s)).1) (r (e s)) =
        bernoulliArmProb (θ (A s)) ((ePi r).1 s)
      rw [← hex r, extractSeqRewards_apply]
      dsimp only [e]
      rw [finProdFinEquiv_symm_tableCell]
  simp_rw [hprod, hex]
  rw [← Equiv.sum_comp ePi.symm, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hrest : (∑ y : ↥(Set.range e)ᶜ → Bool,
      ∏ v : ↥(Set.range e)ᶜ, bernoulliArmProb (θ (finProdFinEquiv.symm v.1).1) (y v)) = 1 := by
    rw [← Fintype.prod_sum]; simp
  calc (∑ y : ↥(Set.range e)ᶜ → Bool,
        (seqRewardProb θ A x *
          ∏ v : ↥(Set.range e)ᶜ, bernoulliArmProb (θ (finProdFinEquiv.symm v.1).1) (y v)) * g x)
      = seqRewardProb θ A x * g x * ∑ y : ↥(Set.range e)ᶜ → Bool,
          ∏ v : ↥(Set.range e)ᶜ, bernoulliArmProb (θ (finProdFinEquiv.symm v.1).1) (y v) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = seqRewardProb θ A x * g x := by rw [hrest, mul_one]

/-- Interaction probability mass $\mathbb{M}_{\theta, \pi}(A, a_{\mathrm{out}})$ of `tr`. -/
noncomputable def Policy.interactionProb {K T : ℕ} (θ : Fin K → ℝ) (π : Policy K T)
    (tr : Transcript K T) : ℝ :=
  ∑ x : Fin T → Bool, seqRewardProb θ tr.1 x * (π.seqKernel x tr).toReal
lemma Policy.interactionProb_def {K T : ℕ} (θ : Fin K → ℝ) (π : Policy K T)
    (tr : Transcript K T) :
    π.interactionProb θ tr =
      ∑ x : Fin T → Bool, seqRewardProb θ tr.1 x * (π.seqKernel x tr).toReal := rfl

/-- Marginalization identity equating `π.interactionProb θ tr` with running `π.tableProb` on a
product Bernoulli reward table $r \sim \bigotimes_{(a, s)} \mathrm{Ber}(\theta_a)$. -/
theorem Policy.interactionProb_eq_sum_tableRewardProb {K T : ℕ} (θ : Fin K → ℝ) (π : Policy K T)
    (tr : Transcript K T) :
    π.interactionProb θ tr = ∑ r : RewardTable K T, tableRewardProb θ r * π.tableProb r tr :=
  (sum_tableRewardProb_mul_comp_extractSeqRewards θ tr.1 fun x ↦ (π.seqKernel x tr).toReal).symm

/-- For every $\theta \in \mathbb{R}^K$ and policy $\pi$, `π.interactionProb θ` sums to $1$. -/
theorem Policy.sum_interactionProb_eq_one {K T : ℕ} (θ : Fin K → ℝ) (π : Policy K T) :
    ∑ tr : Transcript K T, π.interactionProb θ tr = 1 := by
  simp_rw [π.interactionProb_eq_sum_tableRewardProb θ]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, π.sum_tableProb_eq_one, mul_one]
  exact sum_tableRewardProb_eq_one θ

/-- For $\theta \in [0, 1]^K$, `π.interactionProb θ` is a probability distribution. -/
theorem Policy.isProbDist_interactionProb {K T : ℕ} {θ : Fin K → ℝ}
    (hθ : ∀ a, θ a ∈ Set.Icc (0 : ℝ) 1) (π : Policy K T) : IsProbDist (π.interactionProb θ) :=
  isProbDist_iff.mpr ⟨fun tr ↦ Finset.sum_nonneg fun x _ ↦
    mul_nonneg (seqRewardProb_nonneg hθ tr.1 x) ENNReal.toReal_nonneg,
    π.sum_interactionProb_eq_one θ⟩

/-- Interaction `PMF` $\mathbb{M}_{\theta, \pi}$ on `Transcript K T` for $\theta \in [0, 1]^K$. -/
noncomputable def Policy.interactionPMF {K T : ℕ} (θ : Fin K → ℝ)
    (hθ : ∀ a, θ a ∈ Set.Icc (0 : ℝ) 1) (π : Policy K T) : PMF (Transcript K T) :=
  (π.isProbDist_interactionProb hθ).toPMF
lemma Policy.interactionPMF_def {K T : ℕ} (θ : Fin K → ℝ)
    (hθ : ∀ a, θ a ∈ Set.Icc (0 : ℝ) 1) (π : Policy K T) :
    π.interactionPMF θ hθ = (π.isProbDist_interactionProb hθ).toPMF := rfl
@[simp, grind =] lemma Policy.toReal_interactionPMF_apply {K T : ℕ} (θ : Fin K → ℝ)
    (hθ : ∀ a, θ a ∈ Set.Icc (0 : ℝ) 1) (π : Policy K T) (tr : Transcript K T) :
    (π.interactionPMF θ hθ tr).toReal = π.interactionProb θ tr :=
  (π.isProbDist_interactionProb hθ).toReal_toPMF_apply tr

/-- `π.interactionPMF θ hθ` equals `(tableRewardPMF θ hθ).bind π.tablePMF`. -/
theorem Policy.interactionPMF_eq_bind_tablePMF {K T : ℕ} (θ : Fin K → ℝ)
    (hθ : ∀ a, θ a ∈ Set.Icc (0 : ℝ) 1) (π : Policy K T) :
    π.interactionPMF θ hθ = (tableRewardPMF (T := T) θ hθ).bind π.tablePMF := by
  ext tr
  rw [PMF.bind_apply, tsum_fintype, Policy.interactionPMF, IsProbDist.toPMF_apply,
    π.interactionProb_eq_sum_tableRewardProb,
    ENNReal.ofReal_sum_of_nonneg fun r _ ↦ mul_nonneg
      ((isProbDist_tableRewardProb hθ).nonneg r) ((π.isProbDist_tableProb r).nonneg tr)]
  exact Finset.sum_congr rfl fun r _ ↦ ENNReal.ofReal_mul ((isProbDist_tableRewardProb hθ).nonneg r)

/-- Interaction measure $\mathbb{M}_{\theta, \pi}$ on `Transcript K T` ($0$ outside $[0, 1]^K$). -/
noncomputable def Policy.interactionMeasure {K T : ℕ} (θ : Fin K → ℝ) (π : Policy K T) :
    Measure (Transcript K T) :=
  @dite _ (∀ a, θ a ∈ Set.Icc (0 : ℝ) 1) (Classical.dec _)
    (fun hθ ↦ (π.interactionPMF θ hθ).toMeasure) (fun _ ↦ 0)

lemma Policy.interactionMeasure_of_mem_Icc {K T : ℕ} {θ : Fin K → ℝ}
    (hθ : ∀ a, θ a ∈ Set.Icc (0 : ℝ) 1) (π : Policy K T) :
    π.interactionMeasure θ = (π.interactionPMF θ hθ).toMeasure := by
  simp only [Policy.interactionMeasure]; split_ifs; rfl

/-- Whenever $\theta \in [0, 1]^K$, `π.interactionMeasure θ` is a probability measure. -/
theorem Policy.isProbabilityMeasure_interactionMeasure_of_mem_Icc {K T : ℕ} {θ : Fin K → ℝ}
    (hθ : ∀ a, θ a ∈ Set.Icc (0 : ℝ) 1) (π : Policy K T) :
    IsProbabilityMeasure (π.interactionMeasure θ) := by
  rw [π.interactionMeasure_of_mem_Icc hθ]; infer_instance

/-- Whenever $\theta \in \Theta = (0, 1)^K$, `π.interactionMeasure θ` is a probability measure. -/
theorem Policy.isProbabilityMeasure_interactionMeasure {K T : ℕ} {θ : Fin K → ℝ}
    (hθ : θ ∈ paramSpace K) (π : Policy K T) : IsProbabilityMeasure (π.interactionMeasure θ) :=
  π.isProbabilityMeasure_interactionMeasure_of_mem_Icc (mem_Icc_of_mem_paramSpace hθ)

/-- Reward-table mixture decomposition for event probabilities under `π.interactionMeasure θ`. -/
theorem Policy.interactionMeasure_real_eq_sum_tableTranscriptMeasure {K T : ℕ} {θ : Fin K → ℝ}
    (hθ : ∀ a, θ a ∈ Set.Icc (0 : ℝ) 1) (π : Policy K T) (S : Set (Transcript K T)) :
    (π.interactionMeasure θ).real S =
      ∑ r : RewardTable K T, tableRewardProb θ r * (π.tableTranscriptMeasure r).real S := by
  rw [π.interactionMeasure_of_mem_Icc hθ, Policy.interactionPMF_def,
    (π.isProbDist_interactionProb hθ).measureReal_toMeasure_toPMF_eq_sum]
  simp_rw [Policy.tableTranscriptMeasure_def, Policy.tablePMF_def,
    (π.isProbDist_tableProb _).measureReal_toMeasure_toPMF_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun tr _ ↦ ?_
  by_cases htr : tr ∈ S <;> simp [htr, π.interactionProb_eq_sum_tableRewardProb]

/-- Error probability $\mathbb{M}_{\theta, \pi}(A_{\mathrm{out}} \ne a_\theta)$. -/
noncomputable def Policy.errorProb {K T : ℕ} [NeZero K] (θ : Fin K → ℝ) (π : Policy K T) : ℝ :=
  (π.interactionMeasure θ).real {tr : Transcript K T | tr.2 ≠ bestArm θ}
lemma Policy.errorProb_def {K T : ℕ} [NeZero K] (θ : Fin K → ℝ) (π : Policy K T) :
    π.errorProb θ = (π.interactionMeasure θ).real {tr : Transcript K T | tr.2 ≠ bestArm θ} := rfl

/-- Policy sequence $\{\pi_T\}_T$ is consistent if error probability tends to $0$ on $\Theta$. -/
def IsConsistent {K : ℕ} [NeZero K] (π : (T : ℕ) → Policy K T) : Prop :=
  ∀ θ ∈ paramSpace K, HasUniqueBestArm θ →
    Tendsto (fun T : ℕ ↦ (π T).errorProb θ) atTop (𝓝 0)
lemma isConsistent_def {K : ℕ} [NeZero K] (π : (T : ℕ) → Policy K T) :
    IsConsistent π = ∀ θ ∈ paramSpace K, HasUniqueBestArm θ →
      Tendsto (fun T : ℕ ↦ (π T).errorProb θ) atTop (𝓝 0) := rfl
@[simp, grind =] lemma isConsistent_iff {K : ℕ} [NeZero K] {π : (T : ℕ) → Policy K T} :
    IsConsistent π ↔ ∀ θ ∈ paramSpace K, HasUniqueBestArm θ →
      Tendsto (fun T : ℕ ↦ (π T).errorProb θ) atTop (𝓝 0) := Iff.rfl

/-! ### 3. Privacy-Aware Divergence and Optimal Error Exponents -/

/-- One-dimensional privacy-aware Bernoulli divergence $d_\varepsilon^{\mathrm{Ber}}(p, q)$. -/
noncomputable def bernoulliDiv (ε p q : ℝ) : ℝ :=
  sInf ((fun u : ℝ ↦ ε * |p - u| + InformationTheory.binaryKLDiv u q) '' Set.Ioo 0 1)
lemma bernoulliDiv_def (ε p q : ℝ) :
    bernoulliDiv ε p q =
      sInf ((fun u : ℝ ↦ ε * |p - u| + InformationTheory.binaryKLDiv u q) '' Set.Ioo 0 1) := rfl

/-- Multi-arm privacy-aware transportation divergence $d_\varepsilon(\theta_1, \theta_2, w)$. -/
noncomputable def privDiv {K : ℕ} (ε : ℝ) (θ₁ θ₂ w : Fin K → ℝ) : ℝ :=
  sInf ((fun θ' : Fin K → ℝ ↦
    ∑ a : Fin K, w a * (ε * |θ₁ a - θ' a| + InformationTheory.binaryKLDiv (θ' a) (θ₂ a))) ''
      paramSpace K)
lemma privDiv_def {K : ℕ} (ε : ℝ) (θ₁ θ₂ w : Fin K → ℝ) :
    privDiv ε θ₁ θ₂ w = sInf ((fun θ' : Fin K → ℝ ↦
      ∑ a : Fin K, w a * (ε * |θ₁ a - θ' a| + InformationTheory.binaryKLDiv (θ' a) (θ₂ a))) ''
        paramSpace K) := rfl

/-- Upper threshold map $g_\varepsilon^-(x) = \frac{x e^\varepsilon}{1 + x (e^\varepsilon - 1)}$. -/
noncomputable def gMinus (ε x : ℝ) : ℝ := x * Real.exp ε / (1 + x * (Real.exp ε - 1))
lemma gMinus_def (ε x : ℝ) : gMinus ε x = x * Real.exp ε / (1 + x * (Real.exp ε - 1)) := rfl

/-- Lower threshold map $g_\varepsilon^+(x) = \frac{x}{e^\varepsilon (1 - x) + x}$. -/
noncomputable def gPlus (ε x : ℝ) : ℝ := x / (Real.exp ε * (1 - x) + x)
lemma gPlus_def (ε x : ℝ) : gPlus ε x = x / (Real.exp ε * (1 - x) + x) := rfl

/-- Empirical allocation error exponent
$G^*(w) = \inf_{\theta' \in \mathrm{Alt}(\theta)} \sum_a w_a
d_\varepsilon^{\mathrm{Ber}}(\theta'_a, \theta_a)$. -/
noncomputable def empExponent {K : ℕ} [NeZero K] (ε : ℝ) (θ w : Fin K → ℝ) : ℝ :=
  sInf ((fun θ' : Fin K → ℝ ↦ ∑ a : Fin K, w a * bernoulliDiv ε (θ' a) (θ a)) '' altSet θ)
lemma empExponent_def {K : ℕ} [NeZero K] (ε : ℝ) (θ w : Fin K → ℝ) :
    empExponent ε θ w =
      sInf ((fun θ' : Fin K → ℝ ↦ ∑ a : Fin K, w a * bernoulliDiv ε (θ' a) (θ a)) '' altSet θ) :=
  rfl

/-- Optimal fixed-budget error exponent
$\tau^*(\theta) = \sup_{w \in \Delta_{[K]}} \inf_{\theta' \in \mathrm{Alt}(\theta)}
d_\varepsilon(\theta', \theta, w)$. -/
noncomputable def optExponent {K : ℕ} [NeZero K] (ε : ℝ) (θ : Fin K → ℝ) : ℝ :=
  sSup ((fun w : Fin K → ℝ ↦ sInf ((fun θ' : Fin K → ℝ ↦ privDiv ε θ' θ w) '' altSet θ)) ''
    {w : Fin K → ℝ | ProbabilityTheory.IsProbDist w})
lemma optExponent_def {K : ℕ} [NeZero K] (ε : ℝ) (θ : Fin K → ℝ) :
    optExponent ε θ =
      sSup ((fun w : Fin K → ℝ ↦ sInf ((fun θ' : Fin K → ℝ ↦ privDiv ε θ' θ w) '' altSet θ)) ''
        {w : Fin K → ℝ | ProbabilityTheory.IsProbDist w}) := rfl

/-- Bridge equating `optExponent` with taking the supremum over `Convexity.StdSimplex ℝ (Fin K)`. -/
theorem optExponent_eq_sSup_stdSimplex {K : ℕ} [NeZero K] (ε : ℝ) (θ : Fin K → ℝ) :
    optExponent ε θ =
      sSup ((fun t : Convexity.StdSimplex ℝ (Fin K) ↦
        sInf ((fun θ' : Fin K → ℝ ↦ privDiv ε θ' θ t.weights) '' altSet θ)) '' Set.univ) := by
  have hset : {w : Fin K → ℝ | ProbabilityTheory.IsProbDist w} =
      Set.range (fun t : Convexity.StdSimplex ℝ (Fin K) ↦ (t.weights : Fin K → ℝ)) := by
    ext w; exact ProbabilityTheory.isProbDist_iff_mem_stdSimplex
  rw [optExponent_def, hset, ← Set.image_univ, Set.image_image]

private lemma bddBelow_bernoulliDiv_set {ε q : ℝ} (hε : 0 ≤ ε) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (p : ℝ) :
    BddBelow ((fun u : ℝ ↦ ε * |p - u| + InformationTheory.binaryKLDiv u q) '' Set.Ioo 0 1) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact add_nonneg (mul_nonneg hε (abs_nonneg _))
    (InformationTheory.binaryKLDiv_nonneg (Set.Ioo_subset_Icc_self hu) hq)

/-- Nonnegativity of `bernoulliDiv ε p q` for $\varepsilon \ge 0$ and $q \in (0, 1)$. -/
theorem bernoulliDiv_nonneg {ε q : ℝ} (hε : 0 ≤ ε) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (p : ℝ) :
    0 ≤ bernoulliDiv ε p q := by
  refine le_csInf (Set.Nonempty.image _ ⟨1 / 2, by norm_num⟩) ?_
  rintro _ ⟨u, hu, rfl⟩
  exact add_nonneg (mul_nonneg hε (abs_nonneg _))
    (InformationTheory.binaryKLDiv_nonneg (Set.Ioo_subset_Icc_self hu) hq)

/-- Upper bound `bernoulliDiv ε p q ≤ ε` for $\varepsilon \ge 0$, $p \in [0, 1]$, $q \in (0, 1)$. -/
theorem bernoulliDiv_le_eps {ε p q : ℝ} (hε : 0 ≤ ε) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) : bernoulliDiv ε p q ≤ ε := by
  have hle : bernoulliDiv ε p q ≤ ε * |p - q| + InformationTheory.binaryKLDiv q q :=
    csInf_le (bddBelow_bernoulliDiv_set hε hq p) ⟨q, hq, rfl⟩
  rw [InformationTheory.binaryKLDiv_self, add_zero] at hle
  have habs : |p - q| ≤ 1 :=
    abs_sub_le_iff.mpr ⟨by linarith [hp.1, hp.2, hq.1, hq.2], by linarith [hp.1, hp.2, hq.1, hq.2]⟩
  exact hle.trans ((mul_le_mul_of_nonneg_left habs hε).trans_eq (mul_one ε))

/-- Diagonal vanishing `bernoulliDiv ε q q = 0` for $\varepsilon \ge 0$ and $q \in (0, 1)$. -/
@[simp, grind =]
theorem bernoulliDiv_self {ε q : ℝ} (hε : 0 ≤ ε) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    bernoulliDiv ε q q = 0 := by
  refine le_antisymm ?_ (bernoulliDiv_nonneg hε hq q)
  have hle : bernoulliDiv ε q q ≤ ε * |q - q| + InformationTheory.binaryKLDiv q q :=
    csInf_le (bddBelow_bernoulliDiv_set hε hq q) ⟨q, hq, rfl⟩
  simpa using hle

/-- First-argument $\varepsilon$-Lipschitz bound
$|d_\varepsilon^{\mathrm{Ber}}(p_1, q) - d_\varepsilon^{\mathrm{Ber}}(p_2, q)| \le
\varepsilon |p_1 - p_2|$. -/
theorem abs_bernoulliDiv_sub_le_fst {ε q : ℝ} (hε : 0 ≤ ε) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (p₁ p₂ : ℝ) : |bernoulliDiv ε p₁ q - bernoulliDiv ε p₂ q| ≤ ε * |p₁ - p₂| := by
  have hone : ∀ a b : ℝ, bernoulliDiv ε a q - ε * |a - b| ≤ bernoulliDiv ε b q := fun a b ↦ by
    refine le_csInf (Set.Nonempty.image _ ⟨1 / 2, by norm_num⟩) ?_
    rintro _ ⟨u, hu, rfl⟩
    have ha : bernoulliDiv ε a q ≤ ε * |a - u| + InformationTheory.binaryKLDiv u q :=
      csInf_le (bddBelow_bernoulliDiv_set hε hq a) ⟨u, hu, rfl⟩
    have htri := mul_le_mul_of_nonneg_left (abs_sub_le a b u) hε
    linarith
  exact abs_sub_le_iff.mpr ⟨by linarith [hone p₁ p₂], by rw [abs_sub_comm]; linarith [hone p₂ p₁]⟩

end Papers.arxiv_2610_04600
