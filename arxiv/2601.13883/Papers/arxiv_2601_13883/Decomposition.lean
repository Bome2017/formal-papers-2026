module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cuong Le, Thang X. Vu, Stefano Andrenacci,
   Symeon Chatzinotas, "Constrained MARL for Coexisting TN-NTN Resource Allocation: Scalability
   and Flexibility", arXiv:2601.13883 (v1), https://arxiv.org/abs/2601.13883. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_13883.SystemModel
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Subset Resource Block Decomposition, Exact Action Spaces, Power Allocation, and Claim 1

Formalizes Section III-A, Section III-B (line 228), Section III-C, and Section III-E of Cuong Le,
Thang X. Vu, Stefano Andrenacci, and Symeon Chatzinotas, *"Constrained MARL for Coexisting TN-NTN
Resource Allocation: Scalability and Flexibility"* (`arXiv:2601.13883v1`), under standard Lean
axioms:

1. **SRB Decomposition** (Eq. (7)): `SRBDecomposition`, unique group
   lookup `SRBDecomposition.groupOf`, and agent sets `bsAgentSet` ($\mathcal{M}_n$),
   `groupAgentSet` ($\mathcal{G}_m$).
2. **Exact action spaces and dimensionality reduction** (Section III-B line 228, Section III-C2):
   `LocalSRBAction`, `GroupSRBAction`, `DecomposedSRBAction`, `GlobalAction`, canonical bijection
   `decomposedSRBActionEquivGlobalAction`, exact cardinality formulas, and reduction factor
   $K^{\frac{N(M-1)F}{M}}$ (`card_globalAction_eq_card_groupSRBAction_mul`,
   `actionSpace_reduction_factor`).
3. **Uniform active-subchannel power allocation and automatic feasibility** (Section III-C2):
   `srbAssign`, `activeSubchannels`, `activeCount`, zero-guarded `srbPower`, `inducedAssign`,
   `inducedPower`, automatic satisfaction of constraints (1), (2), (5), and discrete power levels
   $\{p_{\max}/(c M) \mid 1 \le c \le |\mathcal{F}_{n,m}|\}$.
4. **Rewards, Claim 1, observations, QoS cost, and user presence metadata** (Section III-C1,
   III-C3, III-C5, III-E): `globalReward` (Eq. (9)), `groupReward` / `onlyGroupReward` (Eq. (10)),
   Claim 1 (`claim1_reward_invariant`, `claim1_reward_invariant_pmf`,
   `claim1_reward_decomposition`), `accumulatedRateObs` ($\Psi_{n,m,k}$), `qosCost` (Eq. (11)),
   and `userPresenceMetadata` ($\psi_{t,n,k}$).

## Source correspondence

- `Mainfile.tex`, Section III:
  - Eq. (7): `SRBDecomposition`, `SRBDecomposition.groupOf`.
  - Section III-B, line 228: `card_globalAction_eq_card_groupSRBAction_mul`,
    `actionSpace_reduction_factor`.
  - Section III-C1, Eqs. (9)–(10): `globalReward`, `groupReward`, `onlyGroupReward`.
  - Section III-C2: `LocalSRBAction`, `GroupSRBAction`, `DecomposedSRBAction`, `GlobalAction`,
    `decomposedSRBActionEquivGlobalAction`, `srbAssign`, `activeSubchannels`, `activeCount`,
    `srbPower`, `inducedAssign`, `inducedPower`, `satisfiesOrthogonal_inducedAssign`,
    `satisfiesSubchannelPower_inducedPower`, `satisfiesTotalPower_inducedPower`,
    `inducedPower_mem_discreteLevels`.
  - Section III-C2, Claim 1: `groupReward_eq_onlyGroupReward`, `claim1_reward_invariant`,
    `claim1_reward_invariant_pmf`, `claim1_reward_decomposition`.
  - Section III-C3 ($\Psi_{n,m,k}$): `accumulatedRateObs`, `accumulatedRateObs_congr_prefix`,
    `accumulatedRateObs_add_current_eq_sum_le`.
  - Eq. (11): `qosCost`, `qosCost_nonneg`, `qosCost_eq_zero_iff`,
    `isFeasibleP1_induced_iff_qosCost_eq_zero`.
  - Section III-E ($\psi_{t,n,k}$): `userPresenceMetadata`,
    `userPresenceMetadata_eq_zero_or_one`, `sum_userPresenceMetadata_le_card_users`.
-/

public section
noncomputable section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2601_13883

/-! ### 1. Subset Resource Block (SRB) Decomposition -/

/-- Decomposition of the subchannel sets $\mathcal{F}_n$ of a `DownlinkSystem` across an agent-group
index type `Group` ($\{1, \dots, M\}$) into equal-sized Subset Resource Blocks (SRBs)
$\mathcal{F}_{n,m}$ satisfying Eq. (7). -/
@[ext]
structure SRBDecomposition {BS User Subchannel : Type*} [DecidableEq Subchannel]
    (sys : DownlinkSystem BS User Subchannel) (Group : Type*) [Fintype Group] where
  /-- Subset resource block $\mathcal{F}_{n,m}$ managed by agent $A_{n,m}$ of BS $n$. -/
  srb : BS → Group → Finset Subchannel
  /-- Common cardinality $|\mathcal{F}_{n,m}|$ of every SRB. -/
  srbSize : ℕ
  /-- Covering property: $\bigcup_{m=1}^M \mathcal{F}_{n,m} = \mathcal{F}_n$ (Eq. (7)). -/
  biUnion_srb : ∀ n : BS, Finset.univ.biUnion (srb n) = sys.subchannels n
  /-- Cross-BS and intra-BS orthogonality: $\mathcal{F}_{n_1, m_1} \cap \mathcal{F}_{n_2, m_2} =
  \emptyset$ whenever $m_1 \neq m_2$ (Eq. (7)). -/
  disjoint_srb : ∀ (n₁ n₂ : BS) {m₁ m₂ : Group}, m₁ ≠ m₂ → Disjoint (srb n₁ m₁) (srb n₂ m₂)
  /-- Equal SRB cardinality across all BSs and groups. -/
  card_srb : ∀ (n : BS) (m : Group), (srb n m).card = srbSize

/-- Global channel-assignment action space $\mathcal{A} = \prod_{n \in \mathcal{N}}
(\mathcal{K}_n \cup \{0\})^{|\mathcal{F}_n|}$ of the original problem. -/
abbrev GlobalAction {BS User Subchannel : Type*}
    (sys : DownlinkSystem BS User Subchannel) : Type _ :=
  ∀ n : BS, sys.subchannels n → Option (sys.users n)

/-- The global action space is nonempty (witnessed by deactivating every subchannel). -/
theorem nonempty_globalAction {BS User Subchannel : Type*}
    (sys : DownlinkSystem BS User Subchannel) : Nonempty (GlobalAction sys) :=
  ⟨fun _ _ ↦ none⟩

/-- The cardinality of `GlobalAction sys` is
$\prod_{n \in \mathcal{N}} (|\mathcal{K}_n| + 1)^{|\mathcal{F}_n|}$. -/
theorem card_globalAction {BS User Subchannel : Type*} [Fintype BS] [DecidableEq BS]
    [DecidableEq Subchannel] (sys : DownlinkSystem BS User Subchannel) :
    Fintype.card (GlobalAction sys) =
      ∏ n : BS, ((sys.users n).card + 1) ^ (sys.subchannels n).card := by
  classical
  rw [Fintype.card_pi]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  change Fintype.card (sys.subchannels n → Option (sys.users n)) =
    ((sys.users n).card + 1) ^ (sys.subchannels n).card
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_coe, Fintype.card_coe]

section SRBProperties

variable {BS User Subchannel Group : Type*} [DecidableEq Subchannel] [Fintype Group]
variable {sys : DownlinkSystem BS User Subchannel} (decomp : SRBDecomposition sys Group)

/-- Every SRB $\mathcal{F}_{n,m}$ is a subset of BS $n$'s subchannel set $\mathcal{F}_n$. -/
theorem SRBDecomposition.srb_subset_subchannels (n : BS) (m : Group) :
    decomp.srb n m ⊆ sys.subchannels n := by
  rw [← decomp.biUnion_srb n]
  exact Finset.subset_biUnion_of_mem (decomp.srb n) (Finset.mem_univ m)

/-- Distinct SRBs at the same BS $n$ are disjoint. -/
theorem SRBDecomposition.disjoint_srb_same_bs (n : BS) {m₁ m₂ : Group} (hne : m₁ ≠ m₂) :
    Disjoint (decomp.srb n m₁) (decomp.srb n m₂) :=
  decomp.disjoint_srb n n hne

/-- If $f \in \mathcal{F}_{n_1, m}$, then $f \notin \mathcal{F}_{n_2, m'}$ for $m' \neq m$. -/
theorem SRBDecomposition.not_mem_srb_of_mem_of_ne {n₁ : BS} {m m' : Group} {f : Subchannel}
    (hf : f ∈ decomp.srb n₁ m) (n₂ : BS) (hne : m' ≠ m) : f ∉ decomp.srb n₂ m' :=
  Finset.disjoint_left.mp (decomp.disjoint_srb n₁ n₂ hne.symm) hf

/-- Any subchannel $f \in \mathcal{F}_n$ belongs to $\mathcal{F}_{n,m}$ for a unique group $m$. -/
theorem SRBDecomposition.existsUnique_mem_srb {n : BS} {f : Subchannel}
    (hf : f ∈ sys.subchannels n) : ∃! m : Group, f ∈ decomp.srb n m := by
  rw [← decomp.biUnion_srb n, Finset.mem_biUnion] at hf
  rcases hf with ⟨m, _, hfm⟩
  refine ⟨m, hfm, fun m' hfm' ↦ ?_⟩
  by_contra hne
  exact decomp.not_mem_srb_of_mem_of_ne hfm n hne hfm'

/-- The unique agent group $m$ whose SRB $\mathcal{F}_{n,m}$ contains $f \in \mathcal{F}_n$. -/
def SRBDecomposition.groupOf {n : BS} {f : Subchannel} (hf : f ∈ sys.subchannels n) : Group :=
  (decomp.existsUnique_mem_srb hf).choose

lemma SRBDecomposition.groupOf_def {n : BS} {f : Subchannel} (hf : f ∈ sys.subchannels n) :
    decomp.groupOf hf = (decomp.existsUnique_mem_srb hf).choose := by rfl

/-- Any subchannel $f \in \mathcal{F}_n$ belongs to $\mathcal{F}_{n, \mathrm{groupOf}(f)}$. -/
theorem SRBDecomposition.mem_srb_groupOf {n : BS} {f : Subchannel} (hf : f ∈ sys.subchannels n) :
    f ∈ decomp.srb n (decomp.groupOf hf) :=
  (decomp.existsUnique_mem_srb hf).choose_spec.1

/-- If $f \in \mathcal{F}_{n,m}$, then `decomp.groupOf hf = m`. -/
theorem SRBDecomposition.groupOf_eq_of_mem {n : BS} {m : Group} {f : Subchannel}
    (hf : f ∈ sys.subchannels n) (hfm : f ∈ decomp.srb n m) : decomp.groupOf hf = m :=
  ((decomp.existsUnique_mem_srb hf).choose_spec.2 m hfm).symm

/-- The total number of subchannels $|\mathcal{F}_n|$ equals $M \cdot \mathrm{srbSize}$. -/
theorem SRBDecomposition.card_subchannels_eq (n : BS) :
    (sys.subchannels n).card = Fintype.card Group * decomp.srbSize := by
  rw [← decomp.biUnion_srb n,
    Finset.card_biUnion fun _ _ _ _ hne ↦ decomp.disjoint_srb_same_bs n hne]
  simp [decomp.card_srb, Finset.sum_const, Finset.card_univ]

/-- Summing any function over $\mathcal{F}_n$ decomposes into the sum over groups $m$ of the sum
over $\mathcal{F}_{n,m}$. -/
theorem SRBDecomposition.sum_subchannels_eq_sum_srb {α : Type*} [AddCommMonoid α]
    (n : BS) (φ : Subchannel → α) :
    ∑ f ∈ sys.subchannels n, φ f = ∑ m : Group, ∑ f ∈ decomp.srb n m, φ f := by
  rw [← decomp.biUnion_srb n,
    Finset.sum_biUnion fun _ _ _ _ hne ↦ decomp.disjoint_srb_same_bs n hne]

/-- Set $\mathcal{M}_n = \{A_{n,1}, \dots, A_{n,M}\}$ of agents belonging to BS $n$. -/
def bsAgentSet (n : BS) : Finset (BS × Group) :=
  Finset.univ.map ⟨fun m ↦ (n, m), fun _ _ h ↦ by injection h⟩

lemma bsAgentSet_def (n : BS) :
    bsAgentSet (Group := Group) n =
      Finset.univ.map ⟨fun m ↦ (n, m), fun _ _ h ↦ by injection h⟩ := by rfl

@[simp, grind =]
lemma card_bsAgentSet (n : BS) : (bsAgentSet (Group := Group) n).card = Fintype.card Group := by
  simp [bsAgentSet_def]

/-- Set $\mathcal{G}_m = \{A_{1,m}, \dots, A_{N,m}\}$ of agents in interference group $m$. -/
def groupAgentSet [Fintype BS] (m : Group) : Finset (BS × Group) :=
  Finset.univ.map ⟨fun n ↦ (n, m), fun _ _ h ↦ by injection h⟩

omit [Fintype Group] in
lemma groupAgentSet_def [Fintype BS] (m : Group) :
    groupAgentSet (BS := BS) m =
      Finset.univ.map ⟨fun n ↦ (n, m), fun _ _ h ↦ by injection h⟩ := by rfl

omit [Fintype Group] in
@[simp, grind =]
lemma card_groupAgentSet [Fintype BS] (m : Group) :
    (groupAgentSet (BS := BS) m).card = Fintype.card BS := by
  simp [groupAgentSet_def]

/-! ### 2. Exact Action Spaces and Dimensionality Reduction -/

/-- Local SRB action space $\mathcal{A}_{n,m} = (\mathcal{K}_n \cup \{0\})^{|\mathcal{F}_{n,m}|}$
of agent $A_{n,m}$ (Section III-C2, line 246), where `none` represents subchannel deactivation. -/
abbrev LocalSRBAction (n : BS) (m : Group) : Type _ :=
  decomp.srb n m → Option (sys.users n)

/-- Joint action space $\bar{\mathcal{A}}_m = \prod_{n \in \mathcal{N}} \mathcal{A}_{n,m}$ of
agent group $\mathcal{G}_m$. -/
abbrev GroupSRBAction (m : Group) : Type _ :=
  ∀ n : BS, LocalSRBAction decomp n m

/-- Full decomposed joint action space $\bar{\mathcal{A}} = \prod_{m=1}^M \bar{\mathcal{A}}_m$
across all $M$ agent groups. -/
abbrev DecomposedSRBAction : Type _ :=
  ∀ m : Group, GroupSRBAction decomp m

/-- Every local SRB action space is nonempty (witnessed by deactivating every subchannel). -/
theorem nonempty_localSRBAction (n : BS) (m : Group) : Nonempty (LocalSRBAction decomp n m) :=
  ⟨fun _ ↦ none⟩

/-- Every group SRB action space is nonempty (witnessed by deactivating every subchannel). -/
theorem nonempty_groupSRBAction (m : Group) : Nonempty (GroupSRBAction decomp m) :=
  ⟨fun _ _ ↦ none⟩

/-- The full decomposed action space is nonempty (witnessed by deactivating every subchannel). -/
theorem nonempty_decomposedSRBAction : Nonempty (DecomposedSRBAction decomp) :=
  ⟨fun _ _ _ ↦ none⟩

private lemma decomposedSRBAction_apply_congr {m₁ m₂ : Group} (hm : m₁ = m₂)
    (a : DecomposedSRBAction decomp) (n : BS) (f : Subchannel)
    (h₁ : f ∈ decomp.srb n m₁) (h₂ : f ∈ decomp.srb n m₂) :
    a m₁ n ⟨f, h₁⟩ = a m₂ n ⟨f, h₂⟩ := by
  subst hm; rfl

/-- Canonical bijection between `DecomposedSRBAction decomp` and `GlobalAction sys`. -/
def decomposedSRBActionEquivGlobalAction : DecomposedSRBAction decomp ≃ GlobalAction sys where
  toFun a n f := a (decomp.groupOf f.2) n ⟨f.1, decomp.mem_srb_groupOf f.2⟩
  invFun g m n f := g n ⟨f.1, decomp.srb_subset_subchannels n m f.2⟩
  left_inv a := by
    funext m n f
    exact decomposedSRBAction_apply_congr decomp
      (decomp.groupOf_eq_of_mem (decomp.srb_subset_subchannels n m f.2) f.2) a n f.1 _ f.2
  right_inv g := by funext n f; rfl

@[simp]
lemma decomposedSRBActionEquivGlobalAction_apply
    (a : DecomposedSRBAction decomp) (n : BS) (f : sys.subchannels n) :
    decomposedSRBActionEquivGlobalAction decomp a n f =
      a (decomp.groupOf f.2) n ⟨f.1, decomp.mem_srb_groupOf f.2⟩ := by rfl

lemma decomposedSRBActionEquivGlobalAction_apply_of_mem
    (a : DecomposedSRBAction decomp) {n : BS} {m : Group} {f : Subchannel}
    (hf : f ∈ decomp.srb n m) :
    decomposedSRBActionEquivGlobalAction decomp a n ⟨f, decomp.srb_subset_subchannels n m hf⟩ =
      a m n ⟨f, hf⟩ :=
  decomposedSRBAction_apply_congr decomp
    (decomp.groupOf_eq_of_mem (decomp.srb_subset_subchannels n m hf) hf) a n f _ hf

@[simp]
lemma decomposedSRBActionEquivGlobalAction_symm_apply
    (g : GlobalAction sys) (m : Group) (n : BS) (f : decomp.srb n m) :
    (decomposedSRBActionEquivGlobalAction decomp).symm g m n f =
      g n ⟨f.1, decomp.srb_subset_subchannels n m f.2⟩ := by rfl

/-- Assemble a full decomposed action from group $m$'s action `a_m` and a joint action profile
`a_other` for all other groups $m' \neq m$. -/
def combineGroupAction [DecidableEq Group] (m : Group) (a_m : GroupSRBAction decomp m)
    (a_other : ∀ m' : {m' : Group // m' ≠ m}, GroupSRBAction decomp m'.1) :
    DecomposedSRBAction decomp :=
  fun m' ↦ if h : m' = m then h ▸ a_m else a_other ⟨m', h⟩

lemma combineGroupAction_def [DecidableEq Group] (m : Group) (a_m : GroupSRBAction decomp m)
    (a_other : ∀ m' : {m' : Group // m' ≠ m}, GroupSRBAction decomp m'.1) (m' : Group) :
    combineGroupAction decomp m a_m a_other m' =
      if h : m' = m then h ▸ a_m else a_other ⟨m', h⟩ := by rfl

@[simp]
lemma combineGroupAction_self [DecidableEq Group] (m : Group) (a_m : GroupSRBAction decomp m)
    (a_other : ∀ m' : {m' : Group // m' ≠ m}, GroupSRBAction decomp m'.1) :
    combineGroupAction decomp m a_m a_other m = a_m := by
  simp [combineGroupAction_def]

@[simp]
lemma combineGroupAction_of_ne [DecidableEq Group] {m m' : Group} (hne : m' ≠ m)
    (a_m : GroupSRBAction decomp m)
    (a_other : ∀ j : {j : Group // j ≠ m}, GroupSRBAction decomp j.1) :
    combineGroupAction decomp m a_m a_other m' = a_other ⟨m', hne⟩ := by
  simp [combineGroupAction_def, hne]

/-- The cardinality of `LocalSRBAction decomp n m` is $(|\mathcal{K}_n| + 1)^{\mathrm{srbSize}}$. -/
theorem card_localSRBAction (n : BS) (m : Group) :
    Fintype.card (LocalSRBAction decomp n m) = ((sys.users n).card + 1) ^ decomp.srbSize := by
  classical
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_coe, Fintype.card_coe,
    decomp.card_srb n m]

/-- The cardinality of `GroupSRBAction decomp m` is
$\prod_{n \in \mathcal{N}} (|\mathcal{K}_n| + 1)^{\mathrm{srbSize}}$. -/
theorem card_groupSRBAction [Fintype BS] [DecidableEq BS] (m : Group) :
    Fintype.card (GroupSRBAction decomp m) =
      ∏ n : BS, ((sys.users n).card + 1) ^ decomp.srbSize := by
  classical
  rw [Fintype.card_pi]
  exact Finset.prod_congr rfl fun n _ ↦ by simpa using card_localSRBAction decomp n m

/-- Action-space dimensionality reduction identity (Section III-B, line 228):
$K^{N F} = K^{N (F / M)} \cdot K^{\frac{N (M - 1) F}{M}}$. -/
theorem actionSpace_reduction_factor (K N M F : ℕ) (hM : 1 ≤ M) (hdvd : M ∣ F) :
    K ^ (N * F) = K ^ (N * (F / M)) * K ^ ((N * (M - 1) * F) / M) := by
  rcases hdvd with ⟨q, rfl⟩
  have hM0 : 0 < M := Nat.pos_of_ne_zero (by omega)
  have hdiv1 : (M * q) / M = q := Nat.mul_div_right q hM0
  have hdiv2 : (N * (M - 1) * (M * q)) / M = N * (M - 1) * q := by
    have hrew : N * (M - 1) * (M * q) = M * (N * (M - 1) * q) := by ring
    rw [hrew, Nat.mul_div_right _ hM0]
  rw [hdiv1, hdiv2, ← pow_add]; congr 1; zify [hM]; ring

/-- Concrete action-space dimensionality reduction on `GlobalAction` and `GroupSRBAction`
(Section III-B, line 228): $|\mathcal{A}| = |\bar{\mathcal{A}}_m| \cdot
K_a^{\frac{N (M - 1) F}{M}}$. -/
theorem card_globalAction_eq_card_groupSRBAction_mul [Fintype BS] [DecidableEq BS] (m : Group)
    {K_a F : ℕ} (hM : 1 ≤ Fintype.card Group)
    (hK : ∀ n : BS, (sys.users n).card + 1 = K_a)
    (hF : ∀ n : BS, (sys.subchannels n).card = F) :
    Fintype.card (GlobalAction sys) =
      Fintype.card (GroupSRBAction decomp m) *
        K_a ^ ((Fintype.card BS * (Fintype.card Group - 1) * F) / Fintype.card Group) := by
  classical
  rw [card_globalAction, card_groupSRBAction]
  by_cases hBS : Nonempty BS
  · rcases hBS with ⟨n₀⟩
    have hFeq : F = Fintype.card Group * decomp.srbSize := by
      rw [← hF n₀, decomp.card_subchannels_eq n₀]
    have hdvd : Fintype.card Group ∣ F := ⟨decomp.srbSize, hFeq⟩
    have hM0 : 0 < Fintype.card Group := Nat.pos_of_ne_zero (by omega)
    have hdiv : F / Fintype.card Group = decomp.srbSize := by
      rw [hFeq, Nat.mul_div_right _ hM0]
    have hLHS : ∏ n : BS, ((sys.users n).card + 1) ^ (sys.subchannels n).card =
        K_a ^ (Fintype.card BS * F) := by
      simp_rw [hK, hF, Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]
    have hRHS : ∏ n : BS, ((sys.users n).card + 1) ^ decomp.srbSize =
        K_a ^ (Fintype.card BS * (F / Fintype.card Group)) := by
      simp_rw [hK, ← hdiv, Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]
    rw [hLHS, hRHS]
    exact actionSpace_reduction_factor K_a (Fintype.card BS) (Fintype.card Group) F hM hdvd
  · have : IsEmpty BS := not_nonempty_iff.mp hBS
    simp

end SRBProperties

/-! ### 3. Decomposed Subchannel Assignment and Uniform Active-Subchannel Power Allocation -/

section AssignmentAndPower

variable {BS User Subchannel Group : Type*} [DecidableEq Subchannel] [Fintype Group]
variable {sys : DownlinkSystem BS User Subchannel} (decomp : SRBDecomposition sys Group)

/-- Subset of active subchannels in SRB $\mathcal{F}_{n,m}$ under group-$m$ action $a_m$. -/
def activeSubchannels {m : Group} (a_m : GroupSRBAction decomp m) (n : BS) : Finset Subchannel :=
  ((decomp.srb n m).attach.filter fun f ↦ (a_m n f).isSome).map
    ⟨Subtype.val, Subtype.val_injective⟩

lemma activeSubchannels_def {m : Group} (a_m : GroupSRBAction decomp m) (n : BS) :
    activeSubchannels decomp a_m n =
      ((decomp.srb n m).attach.filter fun f ↦ (a_m n f).isSome).map
        ⟨Subtype.val, Subtype.val_injective⟩ := by rfl

@[grind =]
lemma mem_activeSubchannels_iff {m : Group} (a_m : GroupSRBAction decomp m) (n : BS)
    (f : Subchannel) :
    f ∈ activeSubchannels decomp a_m n ↔
      ∃ hf : f ∈ decomp.srb n m, (a_m n ⟨f, hf⟩).isSome := by
  simp only [activeSubchannels_def, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
    Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨⟨_, hf'⟩, hsome, hval⟩ ↦ hval ▸ ⟨hf', hsome⟩,
    fun ⟨hf, hsome⟩ ↦ ⟨⟨f, hf⟩, hsome, rfl⟩⟩

/-- Number of active subchannels in SRB $\mathcal{F}_{n,m}$ under group-$m$ action $a_m$. -/
def activeCount {m : Group} (a_m : GroupSRBAction decomp m) (n : BS) : ℕ :=
  (activeSubchannels decomp a_m n).card

lemma activeCount_def {m : Group} (a_m : GroupSRBAction decomp m) (n : BS) :
    activeCount decomp a_m n = (activeSubchannels decomp a_m n).card := by rfl

/-- The number of active subchannels in $\mathcal{F}_{n,m}$ is at most `srbSize`. -/
theorem activeCount_le_srbSize {m : Group} (a_m : GroupSRBAction decomp m) (n : BS) :
    activeCount decomp a_m n ≤ decomp.srbSize :=
  calc
    activeCount decomp a_m n
      = ((decomp.srb n m).attach.filter fun f ↦ (a_m n f).isSome).card := by
        rw [activeCount_def, activeSubchannels_def, Finset.card_map]
    _ ≤ (decomp.srb n m).attach.card := Finset.card_filter_le _ _
    _ = decomp.srbSize := by rw [Finset.card_attach, decomp.card_srb]

variable [DecidableEq User]

/-- Binary subchannel assignment indicator on SRB $\mathcal{F}_{n,m}$ under $a_m$. -/
def srbAssign {m : Group} (a_m : GroupSRBAction decomp m) (k : User) (n : BS)
    (f : Subchannel) : ℝ :=
  if hf : f ∈ decomp.srb n m then
    if hk : k ∈ sys.users n then if a_m n ⟨f, hf⟩ = some ⟨k, hk⟩ then 1 else 0 else 0
  else 0

lemma srbAssign_def {m : Group} (a_m : GroupSRBAction decomp m) (k : User) (n : BS)
    (f : Subchannel) :
    srbAssign decomp a_m k n f =
      if hf : f ∈ decomp.srb n m then
        if hk : k ∈ sys.users n then if a_m n ⟨f, hf⟩ = some ⟨k, hk⟩ then 1 else 0 else 0
      else 0 := by rfl

lemma srbAssign_nonneg {m : Group} (a_m : GroupSRBAction decomp m) (k : User) (n : BS)
    (f : Subchannel) : 0 ≤ srbAssign decomp a_m k n f := by
  rw [srbAssign_def]; split_ifs <;> norm_num

lemma srbAssign_eq_zero_or_one {m : Group} (a_m : GroupSRBAction decomp m) (k : User) (n : BS)
    (f : Subchannel) : srbAssign decomp a_m k n f = 0 ∨ srbAssign decomp a_m k n f = 1 := by
  rw [srbAssign_def]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl

@[simp, grind =]
lemma srbAssign_eq_zero_of_not_mem_srb {m : Group} (a_m : GroupSRBAction decomp m) (k : User)
    (n : BS) {f : Subchannel} (hf : f ∉ decomp.srb n m) : srbAssign decomp a_m k n f = 0 := by
  simp [srbAssign_def, hf]

@[simp, grind =]
lemma srbAssign_eq_zero_of_not_mem_users {m : Group} (a_m : GroupSRBAction decomp m) {k : User}
    (n : BS) (f : Subchannel) (hk : k ∉ sys.users n) : srbAssign decomp a_m k n f = 0 := by
  rw [srbAssign_def]; split_ifs <;> simp_all

/-- $\sum_{k \in \mathcal{K}_n} \mathrm{srbAssign}(a_m, k, n, f)$ equals $1$ iff $f$ is active. -/
theorem sum_users_srbAssign_eq {m : Group} (a_m : GroupSRBAction decomp m) (n : BS)
    (f : Subchannel) :
    ∑ k ∈ sys.users n, srbAssign decomp a_m k n f =
      if f ∈ activeSubchannels decomp a_m n then 1 else 0 := by
  by_cases hf : f ∈ decomp.srb n m
  · cases ha : a_m n ⟨f, hf⟩ with
    | none =>
      have hnot : f ∉ activeSubchannels decomp a_m n := by
        simp [mem_activeSubchannels_iff, hf, ha]
      simp only [hnot, ↓reduceIte]
      exact Finset.sum_eq_zero fun k hk ↦ by simp [srbAssign_def, hf, hk, ha]
    | some u =>
      have hact : f ∈ activeSubchannels decomp a_m n :=
        (mem_activeSubchannels_iff ..).mpr ⟨hf, by simp [ha]⟩
      simp only [hact, ↓reduceIte]
      rw [Finset.sum_eq_single u.1]
      · simp [srbAssign_def, hf, u.2, ha]
      · intro k hk hne
        have hsub : u ≠ ⟨k, hk⟩ := fun h ↦ hne (congrArg Subtype.val h).symm
        simp [srbAssign_def, hf, hk, ha, hsub]
      · intro habs; exact (habs u.2).elim
  · have hnot : f ∉ activeSubchannels decomp a_m n := by simp [mem_activeSubchannels_iff, hf]
    simp only [hnot, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦ srbAssign_eq_zero_of_not_mem_srb decomp a_m k n hf

/-- At most one user $k \in \mathcal{K}_n$ is assigned to any subchannel $f$ in SRB $(n, m)$. -/
theorem sum_users_srbAssign_le_one {m : Group} (a_m : GroupSRBAction decomp m) (n : BS)
    (f : Subchannel) : ∑ k ∈ sys.users n, srbAssign decomp a_m k n f ≤ 1 := by
  rw [sum_users_srbAssign_eq]; split_ifs <;> norm_num

/-- If `srbAssign decomp a_m k n f = 1`, then $f$ is active and `1 ≤ activeCount decomp a_m n`. -/
theorem one_le_activeCount_of_srbAssign_eq_one {m : Group} {a_m : GroupSRBAction decomp m}
    {k : User} {n : BS} {f : Subchannel} (h : srbAssign decomp a_m k n f = 1) :
    1 ≤ activeCount decomp a_m n := by
  rw [srbAssign_def] at h
  split_ifs at h with hf hk ha
  · exact Finset.card_pos.mpr ⟨f, (mem_activeSubchannels_iff ..).mpr ⟨hf, by simp [ha]⟩⟩
  all_goals norm_num at h

/-- Uniform active-subchannel transmit power allocation on SRB $\mathcal{F}_{n,m}$
(Section III-C2, line 248), explicitly zero-guarded when `activeCount = 0`. -/
def srbPower {m : Group} (a_m : GroupSRBAction decomp m) (k : User) (n : BS)
    (f : Subchannel) : ℝ :=
  if activeCount decomp a_m n = 0 then 0
  else srbAssign decomp a_m k n f *
    (sys.maxPower / ((Fintype.card Group : ℝ) * (activeCount decomp a_m n : ℝ)))

lemma srbPower_def {m : Group} (a_m : GroupSRBAction decomp m) (k : User) (n : BS)
    (f : Subchannel) :
    srbPower decomp a_m k n f =
      if activeCount decomp a_m n = 0 then 0
      else srbAssign decomp a_m k n f *
        (sys.maxPower / ((Fintype.card Group : ℝ) * (activeCount decomp a_m n : ℝ))) := by rfl

lemma srbPower_nonneg {m : Group} (a_m : GroupSRBAction decomp m) (k : User) (n : BS)
    (f : Subchannel) : 0 ≤ srbPower decomp a_m k n f := by
  rw [srbPower_def]
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (srbAssign_nonneg decomp a_m k n f)
      (div_nonneg sys.maxPower_pos.le (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))

@[simp, grind =]
lemma srbPower_eq_zero_of_not_mem_srb {m : Group} (a_m : GroupSRBAction decomp m) (k : User)
    (n : BS) {f : Subchannel} (hf : f ∉ decomp.srb n m) : srbPower decomp a_m k n f = 0 := by
  rw [srbPower_def]; split_ifs <;> simp [hf]

@[simp, grind =]
lemma srbPower_eq_zero_of_not_mem_users {m : Group} (a_m : GroupSRBAction decomp m) {k : User}
    (n : BS) (f : Subchannel) (hk : k ∉ sys.users n) : srbPower decomp a_m k n f = 0 := by
  rw [srbPower_def]; split_ifs <;> simp [hk]

/-- Total allocated power in SRB $\mathcal{F}_{n,m}$ is $p_{\max}/M$ when at least one subchannel
is active, and $0$ otherwise. -/
theorem sum_srbPower_eq [Nonempty Group] {m : Group} (a_m : GroupSRBAction decomp m) (n : BS) :
    ∑ f ∈ decomp.srb n m, ∑ k ∈ sys.users n, srbPower decomp a_m k n f =
      if 0 < activeCount decomp a_m n then sys.maxPower / (Fintype.card Group : ℝ) else 0 := by
  by_cases hc : activeCount decomp a_m n = 0
  · have hnot : ¬ 0 < activeCount decomp a_m n := by omega
    simp only [hnot, ↓reduceIte]
    exact Finset.sum_eq_zero fun f _ ↦ Finset.sum_eq_zero fun k _ ↦ by simp [srbPower_def, hc]
  · have hpos : 0 < activeCount decomp a_m n := Nat.pos_of_ne_zero hc
    simp only [hpos, ↓reduceIte]
    have hsum :
        ∑ f ∈ decomp.srb n m, ∑ k ∈ sys.users n, srbPower decomp a_m k n f =
          (∑ f ∈ decomp.srb n m, ∑ k ∈ sys.users n, srbAssign decomp a_m k n f) *
            (sys.maxPower / ((Fintype.card Group : ℝ) * (activeCount decomp a_m n : ℝ))) := by
      simp only [srbPower_def, hc, ↓reduceIte, ← Finset.sum_mul]
    have hcount :
        ∑ f ∈ decomp.srb n m, ∑ k ∈ sys.users n, srbAssign decomp a_m k n f =
          (activeCount decomp a_m n : ℝ) := by
      simp_rw [sum_users_srbAssign_eq]
      have hflt : (decomp.srb n m).filter (· ∈ activeSubchannels decomp a_m n) =
          activeSubchannels decomp a_m n := by
        ext f; simp only [Finset.mem_filter, mem_activeSubchannels_iff]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩
      rw [Finset.sum_boole, hflt, activeCount]
    rw [hsum, hcount]
    have hM : (Fintype.card Group : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hC : (activeCount decomp a_m n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc
    field_simp [hM, hC]

/-- Total transmit power allocated within each SRB $\mathcal{F}_{n,m}$ is at most $p_{\max}/M$. -/
theorem sum_srbPower_le [Nonempty Group] {m : Group} (a_m : GroupSRBAction decomp m) (n : BS) :
    ∑ f ∈ decomp.srb n m, ∑ k ∈ sys.users n, srbPower decomp a_m k n f ≤
      sys.maxPower / (Fintype.card Group : ℝ) := by
  rw [sum_srbPower_eq]
  split_ifs
  · exact le_rfl
  · exact div_nonneg sys.maxPower_pos.le (Nat.cast_nonneg _)

/-- Global binary subchannel assignment $x_{k,n,f}(\bar{a})$ induced by a decomposed action. -/
def inducedAssign (a : DecomposedSRBAction decomp) (k : User) (n : BS) (f : Subchannel) : ℝ :=
  ∑ m : Group, srbAssign decomp (a m) k n f

lemma inducedAssign_def (a : DecomposedSRBAction decomp) (k : User) (n : BS) (f : Subchannel) :
    inducedAssign decomp a k n f = ∑ m : Group, srbAssign decomp (a m) k n f := by rfl

/-- Global transmit power profile $p_{k,n,f}(\bar{a})$ induced by a decomposed action. -/
def inducedPower (a : DecomposedSRBAction decomp) (k : User) (n : BS) (f : Subchannel) : ℝ :=
  ∑ m : Group, srbPower decomp (a m) k n f

lemma inducedPower_def (a : DecomposedSRBAction decomp) (k : User) (n : BS) (f : Subchannel) :
    inducedPower decomp a k n f = ∑ m : Group, srbPower decomp (a m) k n f := by rfl

/-- Cross-group decoupling of `inducedAssign`: if $f \in \mathcal{F}_{n_1, m}$, then at every BS
$n_2$, `inducedAssign` depends solely on group $m$'s action $a_m$. -/
theorem inducedAssign_eq_srbAssign_of_mem_srb (a : DecomposedSRBAction decomp)
    {n₁ : BS} {m : Group} {f : Subchannel} (hf : f ∈ decomp.srb n₁ m) (k : User) (n₂ : BS) :
    inducedAssign decomp a k n₂ f = srbAssign decomp (a m) k n₂ f := by
  classical
  rw [inducedAssign_def, Finset.sum_eq_single m]
  · intro m' _ hne
    exact srbAssign_eq_zero_of_not_mem_srb decomp (a m') k n₂
      (decomp.not_mem_srb_of_mem_of_ne hf n₂ hne)
  · intro habs; exact (habs (Finset.mem_univ m)).elim

/-- Cross-group decoupling of `inducedPower`: if $f \in \mathcal{F}_{n_1, m}$, then at every BS
$n_2$, `inducedPower` depends solely on group $m$'s action $a_m$. -/
theorem inducedPower_eq_srbPower_of_mem_srb (a : DecomposedSRBAction decomp)
    {n₁ : BS} {m : Group} {f : Subchannel} (hf : f ∈ decomp.srb n₁ m) (k : User) (n₂ : BS) :
    inducedPower decomp a k n₂ f = srbPower decomp (a m) k n₂ f := by
  classical
  rw [inducedPower_def, Finset.sum_eq_single m]
  · intro m' _ hne
    exact srbPower_eq_zero_of_not_mem_srb decomp (a m') k n₂
      (decomp.not_mem_srb_of_mem_of_ne hf n₂ hne)
  · intro habs; exact (habs (Finset.mem_univ m)).elim

/-- The induced assignment $x(\bar{a})$ is binary ($x_{k,n,f} \in \{0, 1\}$). -/
theorem isBinaryAssignment_inducedAssign (a : DecomposedSRBAction decomp) :
    IsBinaryAssignment (inducedAssign decomp a) := by
  rw [isBinaryAssignment_iff]; intro k n f
  by_cases hf : f ∈ sys.subchannels n
  · rcases (decomp.existsUnique_mem_srb hf).exists with ⟨m, hfm⟩
    rw [inducedAssign_eq_srbAssign_of_mem_srb decomp a hfm k n]
    exact srbAssign_eq_zero_or_one decomp (a m) k n f
  · left; rw [inducedAssign_def]
    exact Finset.sum_eq_zero fun m _ ↦ srbAssign_eq_zero_of_not_mem_srb decomp (a m) k n
      (fun h ↦ hf (decomp.srb_subset_subchannels n m h))

/-- Automatic satisfaction of the orthogonal assignment constraint
(Eq. (1)). -/
theorem satisfiesOrthogonal_inducedAssign (a : DecomposedSRBAction decomp) :
    SatisfiesOrthogonal sys (inducedAssign decomp a) := by
  rw [satisfiesOrthogonal_iff]
  refine ⟨isBinaryAssignment_inducedAssign decomp a, fun n f hf ↦ ?_⟩
  rcases (decomp.existsUnique_mem_srb hf).exists with ⟨m, hfm⟩
  rw [Finset.sum_congr rfl fun k _ ↦ inducedAssign_eq_srbAssign_of_mem_srb decomp a hfm k n]
  exact sum_users_srbAssign_le_one decomp (a m) n f

/-- Automatic satisfaction of the per-subchannel transmit power constraint
(Eq. (2)). -/
theorem satisfiesSubchannelPower_inducedPower [Nonempty Group] (a : DecomposedSRBAction decomp) :
    SatisfiesSubchannelPower sys (inducedAssign decomp a) (inducedPower decomp a) := by
  rw [satisfiesSubchannelPower_iff]
  refine ⟨fun k n f ↦ Finset.sum_nonneg fun m _ ↦ srbPower_nonneg decomp (a m) k n f,
    fun n f hf k hk ↦ ?_, fun n f k hnot ↦ ?_⟩
  · rcases (decomp.existsUnique_mem_srb hf).exists with ⟨m, hfm⟩
    rw [inducedPower_eq_srbPower_of_mem_srb decomp a hfm k n,
      inducedAssign_eq_srbAssign_of_mem_srb decomp a hfm k n, srbPower_def]
    rcases srbAssign_eq_zero_or_one decomp (a m) k n f with h0 | h1
    · split_ifs <;> simp [h0]
    · have hC_nat : 1 ≤ activeCount decomp (a m) n :=
        one_le_activeCount_of_srbAssign_eq_one decomp h1
      have hC_ne : activeCount decomp (a m) n ≠ 0 := by omega
      simp only [hC_ne, ↓reduceIte, h1, one_mul]
      exact div_le_self sys.maxPower_pos.le
        (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr Fintype.card_pos)
          (Nat.one_le_cast.mpr hC_nat))
  · rw [inducedPower_def]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rcases hnot with hk | hf
    · exact srbPower_eq_zero_of_not_mem_users decomp (a m) n f hk
    · exact srbPower_eq_zero_of_not_mem_srb decomp (a m) k n
        (fun h ↦ hf (decomp.srb_subset_subchannels n m h))

/-- Automatic satisfaction of the per-BS total transmit power constraint
(Eq. (5)). -/
theorem satisfiesTotalPower_inducedPower [Nonempty Group] (a : DecomposedSRBAction decomp) :
    SatisfiesTotalPower sys (inducedPower decomp a) := by
  rw [satisfiesTotalPower_iff]; intro n
  rw [decomp.sum_subchannels_eq_sum_srb n]
  have hrew :
      ∑ m : Group, ∑ f ∈ decomp.srb n m, ∑ k ∈ sys.users n, inducedPower decomp a k n f =
        ∑ m : Group, ∑ f ∈ decomp.srb n m, ∑ k ∈ sys.users n, srbPower decomp (a m) k n f :=
    Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun f hfm ↦
      Finset.sum_congr rfl fun k _ ↦ inducedPower_eq_srbPower_of_mem_srb decomp a hfm k n
  rw [hrew]
  calc
    ∑ m : Group, ∑ f ∈ decomp.srb n m, ∑ k ∈ sys.users n, srbPower decomp (a m) k n f
      ≤ ∑ _m : Group, sys.maxPower / (Fintype.card Group : ℝ) :=
        Finset.sum_le_sum fun m _ ↦ sum_srbPower_le decomp (a m) n
    _ = sys.maxPower := by
        have hM : (Fintype.card Group : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        simp [Finset.sum_const, Finset.card_univ, mul_div_cancel₀ _ hM]

/-- Discrete transmit power levels characterization (Section III-C2, line 248): on every active
subchannel $f \in \mathcal{F}_{n,m}$ assigned to user $k$, the transmit power belongs to
$\{p_{\max}/(c M) \mid 1 \le c \le |\mathcal{F}_{n,m}|\}$. -/
theorem inducedPower_mem_discreteLevels (a : DecomposedSRBAction decomp) {n : BS} {m : Group}
    {f : Subchannel} (hf : f ∈ decomp.srb n m) {k : User} (hx : inducedAssign decomp a k n f = 1) :
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ decomp.srbSize ∧
      inducedPower decomp a k n f = sys.maxPower / ((Fintype.card Group : ℝ) * (c : ℝ)) := by
  rw [inducedAssign_eq_srbAssign_of_mem_srb decomp a hf k n] at hx
  have hC : 1 ≤ activeCount decomp (a m) n := one_le_activeCount_of_srbAssign_eq_one decomp hx
  have hC_ne : activeCount decomp (a m) n ≠ 0 := by omega
  refine ⟨activeCount decomp (a m) n, hC, activeCount_le_srbSize decomp (a m) n, ?_⟩
  rw [inducedPower_eq_srbPower_of_mem_srb decomp a hf k n, srbPower_def]
  simp only [hC_ne, ↓reduceIte, hx, one_mul]

/-- Dynamic user presence metadata $\psi_{t,n,k} \in \{0, 1\}$ (Section III-E, line 316). -/
def userPresenceMetadata (a : DecomposedSRBAction decomp) (n : BS) (k : User) : ℝ :=
  if ∃ f ∈ sys.subchannels n, inducedAssign decomp a k n f = 1 then 1 else 0

lemma userPresenceMetadata_def (a : DecomposedSRBAction decomp) (n : BS) (k : User) :
    userPresenceMetadata decomp a n k =
      if ∃ f ∈ sys.subchannels n, inducedAssign decomp a k n f = 1 then 1 else 0 := by rfl

lemma userPresenceMetadata_eq_zero_or_one (a : DecomposedSRBAction decomp) (n : BS) (k : User) :
    userPresenceMetadata decomp a n k = 0 ∨ userPresenceMetadata decomp a n k = 1 := by
  rw [userPresenceMetadata_def]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The number of active subchannel-occupying users at BS $n$ is at most $|\mathcal{K}_n|$. -/
theorem sum_userPresenceMetadata_le_card_users (a : DecomposedSRBAction decomp) (n : BS) :
    ∑ k ∈ sys.users n, userPresenceMetadata decomp a n k ≤ ((sys.users n).card : ℝ) :=
  calc
    ∑ k ∈ sys.users n, userPresenceMetadata decomp a n k
      ≤ ∑ _k ∈ sys.users n, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ by
        rw [userPresenceMetadata_def]; split_ifs <;> norm_num
    _ = ((sys.users n).card : ℝ) := by simp

end AssignmentAndPower

/-! ### 4. Reward Functions (Eqs. (9)–(10)), Verification of Claim 1, Observations, and Cost -/

section RewardsAndCost

variable {BS User Subchannel Group : Type*}
variable [Fintype BS] [DecidableEq BS] [DecidableEq User] [DecidableEq Subchannel] [Fintype Group]
variable {sys : DownlinkSystem BS User Subchannel} (decomp : SRBDecomposition sys Group)

/-- Global reward function $r(s_t, a_t)$ (Eq. (9)): average per-user system sum-rate. -/
def globalReward (s : ChannelState BS User Subchannel) (a : DecomposedSRBAction decomp) : ℝ :=
  (1 / (sys.allUsers.card : ℝ)) *
    ∑ n : BS, ∑ f ∈ sys.subchannels n, ∑ k ∈ sys.users n,
      achievableRate sys s (inducedPower decomp a) k n f

lemma globalReward_def (s : ChannelState BS User Subchannel) (a : DecomposedSRBAction decomp) :
    globalReward decomp s a =
      (1 / (sys.allUsers.card : ℝ)) *
        ∑ n : BS, ∑ f ∈ sys.subchannels n, ∑ k ∈ sys.users n,
          achievableRate sys s (inducedPower decomp a) k n f := by rfl

/-- $r(s_t, a_t) = \frac{1}{K} \mathrm{systemSumRate}(s_t, p(a_t))$. -/
theorem globalReward_eq_inv_card_mul_systemSumRate (s : ChannelState BS User Subchannel)
    (a : DecomposedSRBAction decomp) :
    globalReward decomp s a =
      (1 / (sys.allUsers.card : ℝ)) * systemSumRate sys s (inducedPower decomp a) := by
  rw [globalReward_def decomp s a, systemSumRate_eq_sum_subchannels_users sys s]

/-- When $K = |\mathcal{K}| > 0$, multiplying `globalReward` by $K$ recovers `systemSumRate`. -/
theorem card_allUsers_mul_globalReward_eq_systemSumRate (hK : sys.allUsers.Nonempty)
    (s : ChannelState BS User Subchannel) (a : DecomposedSRBAction decomp) :
    (sys.allUsers.card : ℝ) * globalReward decomp s a =
      systemSumRate sys s (inducedPower decomp a) := by
  rw [globalReward_eq_inv_card_mul_systemSumRate]
  have hK0 : (sys.allUsers.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.card_pos.ne'
  field_simp [hK0]

/-- Subproblem reward function $\bar{r}_m(s_t, \bar{a}_t)$ for group $\mathcal{G}_m$ (Eq. (10)). -/
def groupReward (m : Group) (s : ChannelState BS User Subchannel)
    (a : DecomposedSRBAction decomp) : ℝ :=
  (1 / (sys.allUsers.card : ℝ)) *
    ∑ n : BS, ∑ f ∈ decomp.srb n m, ∑ k ∈ sys.users n,
      achievableRate sys s (inducedPower decomp a) k n f

lemma groupReward_def (m : Group) (s : ChannelState BS User Subchannel)
    (a : DecomposedSRBAction decomp) :
    groupReward decomp m s a =
      (1 / (sys.allUsers.card : ℝ)) *
        ∑ n : BS, ∑ f ∈ decomp.srb n m, ∑ k ∈ sys.users n,
          achievableRate sys s (inducedPower decomp a) k n f := by rfl

/-- Pure group-$m$ reward $\bar{r}_m(s_t, \bar{a}_{t,m})$ depending solely on $(s_t, a_m)$. -/
def onlyGroupReward (m : Group) (s : ChannelState BS User Subchannel)
    (a_m : GroupSRBAction decomp m) : ℝ :=
  (1 / (sys.allUsers.card : ℝ)) *
    ∑ n : BS, ∑ f ∈ decomp.srb n m, ∑ k ∈ sys.users n,
      achievableRate sys s (fun k' l f' ↦ srbPower decomp a_m k' l f') k n f

lemma onlyGroupReward_def (m : Group) (s : ChannelState BS User Subchannel)
    (a_m : GroupSRBAction decomp m) :
    onlyGroupReward decomp m s a_m =
      (1 / (sys.allUsers.card : ℝ)) *
        ∑ n : BS, ∑ f ∈ decomp.srb n m, ∑ k ∈ sys.users n,
          achievableRate sys s (fun k' l f' ↦ srbPower decomp a_m k' l f') k n f := by rfl

/-- On any $f \in \mathcal{F}_{n,m}$, $R_{k,n,f}(s, \bar{a})$ depends solely on $a_m$. -/
theorem achievableRate_srb_eq_of_mem_srb (s : ChannelState BS User Subchannel)
    (a : DecomposedSRBAction decomp) {n : BS} {m : Group} {f : Subchannel}
    (hf : f ∈ decomp.srb n m) (k : User) :
    achievableRate sys s (inducedPower decomp a) k n f =
      achievableRate sys s (fun k' l f' ↦ srbPower decomp (a m) k' l f') k n f :=
  achievableRate_congr sys s
    (inducedPower_eq_srbPower_of_mem_srb decomp a hf k n)
    fun l _ k' _ ↦ inducedPower_eq_srbPower_of_mem_srb decomp a hf k' l

/-- **Claim 1 (Structural decoupling)**: $\bar{r}_m(s, \bar{a}) = \mathrm{onlyGroupReward}$. -/
theorem groupReward_eq_onlyGroupReward (m : Group) (s : ChannelState BS User Subchannel)
    (a : DecomposedSRBAction decomp) :
    groupReward decomp m s a = onlyGroupReward decomp m s (a m) := by
  rw [groupReward_def, onlyGroupReward_def]; congr 1
  exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun f hf ↦
    Finset.sum_congr rfl fun k _ ↦ achievableRate_srb_eq_of_mem_srb decomp s a hf k

/-- **Claim 1, Part 1a (Pointwise invariance)**: $a_m = a'_m \Rightarrow \bar{r}_m(s, a) =
\bar{r}_m(s, a')$. -/
theorem claim1_reward_invariant (m : Group) (s : ChannelState BS User Subchannel)
    {a a' : DecomposedSRBAction decomp} (hm : a m = a' m) :
    groupReward decomp m s a = groupReward decomp m s a' := by
  rw [groupReward_eq_onlyGroupReward decomp m s a, groupReward_eq_onlyGroupReward decomp m s a', hm]

/-- **Claim 1, Part 1b (Policy-expectation invariance, Assumption 1)**: for any joint distribution
`q` over the actions of all other groups $m' \neq m$, the expected group-$m$ reward equals
`onlyGroupReward decomp m s a_m`. -/
theorem claim1_reward_invariant_pmf [DecidableEq Group] (m : Group)
    (s : ChannelState BS User Subchannel) (a_m : GroupSRBAction decomp m)
    (q : PMF (∀ m' : {m' : Group // m' ≠ m}, GroupSRBAction decomp m'.1)) :
    ∑ a_other : (∀ m' : {m' : Group // m' ≠ m}, GroupSRBAction decomp m'.1),
        (q a_other).toReal * groupReward decomp m s (combineGroupAction decomp m a_m a_other) =
      onlyGroupReward decomp m s a_m := by
  have hterm :
      ∀ a_other : (∀ m' : {m' : Group // m' ≠ m}, GroupSRBAction decomp m'.1),
        (q a_other).toReal * groupReward decomp m s (combineGroupAction decomp m a_m a_other) =
          (q a_other).toReal * onlyGroupReward decomp m s a_m := fun a_other ↦ by
    rw [groupReward_eq_onlyGroupReward, combineGroupAction_self]
  simp_rw [hterm, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- **Claim 1, Part 2 (Assumption 2)**:
$r(s, \bar{a}) = \sum_{m=1}^M \bar{r}_m(s, \bar{a}_m)$. -/
theorem claim1_reward_decomposition (s : ChannelState BS User Subchannel)
    (a : DecomposedSRBAction decomp) :
    globalReward decomp s a = ∑ m : Group, onlyGroupReward decomp m s (a m) := by
  simp_rw [← groupReward_eq_onlyGroupReward decomp _ s, groupReward_def, ← Finset.mul_sum]
  rw [globalReward_def decomp s a]; congr 1; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun n _ ↦ decomp.sum_subchannels_eq_sum_srb n _

/-- Preceding-agent accumulated data rate $\Psi_{n,m,k}$ (Section III-C3, line 256):
$\sum_{m' < m} \sum_{f \in \mathcal{F}_{n,m'}} R_{k,n,f}(s_t, a_t)$. -/
def accumulatedRateObs [LinearOrder Group] (s : ChannelState BS User Subchannel)
    (a : DecomposedSRBAction decomp) (n : BS) (m : Group) (k : User) : ℝ :=
  ∑ m' ∈ Finset.univ.filter (· < m), ∑ f ∈ decomp.srb n m',
    achievableRate sys s (inducedPower decomp a) k n f

lemma accumulatedRateObs_def [LinearOrder Group] (s : ChannelState BS User Subchannel)
    (a : DecomposedSRBAction decomp) (n : BS) (m : Group) (k : User) :
    accumulatedRateObs decomp s a n m k =
      ∑ m' ∈ Finset.univ.filter (· < m), ∑ f ∈ decomp.srb n m',
        achievableRate sys s (inducedPower decomp a) k n f := by rfl

/-- Causal prefix invariance of $\Psi_{n,m,k}$: depends solely on $a_{m'}$ for $m' < m$. -/
theorem accumulatedRateObs_congr_prefix [LinearOrder Group] (s : ChannelState BS User Subchannel)
    {a a' : DecomposedSRBAction decomp} {n : BS} {m : Group} {k : User}
    (hprefix : ∀ m' : Group, m' < m → a m' = a' m') :
    accumulatedRateObs decomp s a n m k = accumulatedRateObs decomp s a' n m k := by
  rw [accumulatedRateObs_def, accumulatedRateObs_def]
  refine Finset.sum_congr rfl fun m' hm' ↦ Finset.sum_congr rfl fun f hf ↦ ?_
  rw [achievableRate_srb_eq_of_mem_srb decomp s a hf k,
    achievableRate_srb_eq_of_mem_srb decomp s a' hf k, hprefix m' (Finset.mem_filter.mp hm').2]

/-- Adding group $m$'s SRB data rate to $\Psi_{n,m,k}$ gives the cumulative rate over
$m' \le m$. -/
theorem accumulatedRateObs_add_current_eq_sum_le [LinearOrder Group]
    (s : ChannelState BS User Subchannel) (a : DecomposedSRBAction decomp)
    (n : BS) (m : Group) (k : User) :
    accumulatedRateObs decomp s a n m k +
        ∑ f ∈ decomp.srb n m, achievableRate sys s (inducedPower decomp a) k n f =
      ∑ m' ∈ Finset.univ.filter (· ≤ m), ∑ f ∈ decomp.srb n m',
        achievableRate sys s (inducedPower decomp a) k n f := by
  have hnot : m ∉ Finset.univ.filter (· < m) := by simp
  have hins : insert m (Finset.univ.filter (· < m)) = Finset.univ.filter (· ≤ m) := by
    ext m'
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, le_iff_lt_or_eq,
      or_comm, eq_comm]
  rw [← hins,
    Finset.sum_insert
      (f := fun m' ↦ ∑ f ∈ decomp.srb n m', achievableRate sys s (inducedPower decomp a) k n f)
      hnot,
    accumulatedRateObs_def, add_comm]

/-- Truncated QoS violation cost (Eq. (11)):
$c_k(s_t, \bar{a}_t) = \max(\eta_k - \sum_{f \in \mathcal{F}_n} R_{k,n,f}(s_t, \bar{a}_t), 0)$. -/
def qosCost (s : ChannelState BS User Subchannel) (a : DecomposedSRBAction decomp)
    (k : User) (n : BS) : ℝ :=
  max (sys.qosThreshold k - userTotalRate sys s (inducedPower decomp a) k n) 0

lemma qosCost_def (s : ChannelState BS User Subchannel) (a : DecomposedSRBAction decomp)
    (k : User) (n : BS) :
    qosCost decomp s a k n =
      max (sys.qosThreshold k - userTotalRate sys s (inducedPower decomp a) k n) 0 := by rfl

/-- The truncated QoS cost $c_k(s_t, \bar{a}_t)$ is always nonnegative. -/
@[simp]
theorem qosCost_nonneg (s : ChannelState BS User Subchannel) (a : DecomposedSRBAction decomp)
    (k : User) (n : BS) : 0 ≤ qosCost decomp s a k n := by
  rw [qosCost_def decomp s a k n]
  exact le_max_right _ 0

/-- $c_k(s_t, \bar{a}_t) = 0$ iff user $k$'s QoS constraint (Eq. (4)) is satisfied. -/
@[simp, grind =]
theorem qosCost_eq_zero_iff (s : ChannelState BS User Subchannel) (a : DecomposedSRBAction decomp)
    (k : User) (n : BS) :
    qosCost decomp s a k n = 0 ↔
      sys.qosThreshold k ≤ userTotalRate sys s (inducedPower decomp a) k n := by
  rw [qosCost_def decomp s a k n, max_eq_right_iff, sub_nonpos]

/-- A decomposed action $\bar{a}$ induces a feasible solution to (P1) iff $c_k(s, \bar{a}) = 0$
for every BS $n$ and user $k \in \mathcal{K}_n$. -/
theorem isFeasibleP1_induced_iff_qosCost_eq_zero [Nonempty Group]
    (s : ChannelState BS User Subchannel) (a : DecomposedSRBAction decomp) :
    IsFeasibleP1 sys s (inducedAssign decomp a) (inducedPower decomp a) ↔
      ∀ n : BS, ∀ k ∈ sys.users n, qosCost decomp s a k n = 0 := by
  simp only [isFeasibleP1_iff, satisfiesQoS_iff, qosCost_eq_zero_iff decomp s a,
    satisfiesTotalPower_inducedPower decomp a,
    satisfiesOrthogonal_inducedAssign decomp a,
    satisfiesSubchannelPower_inducedPower decomp a, and_true]

end RewardsAndCost

end Papers.arxiv_2601_13883
