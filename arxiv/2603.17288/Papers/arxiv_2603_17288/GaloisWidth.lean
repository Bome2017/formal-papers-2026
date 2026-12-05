module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy Duff, Kisun Lee, "Certifying
   Galois/monodromy Actions via Homotopy Graphs", arXiv:2603.17288,
   https://arxiv.org/abs/2603.17288v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Perm.Subgroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.RelClasses

/-!
# Galois Width and Monotonicity under Homotopy Graph Monodromy

This module formalizes the Galois width $\mathrm{gw}(G)$ of a finite group $G$ and its
monotonicity properties used to bound the structural complexity of the full monodromy group
$\mathrm{Mon}_\pi$ from the certified subgroup $\mathrm{Mon}_{\mathcal{G}, z_0}$
produced by a homotopy graph.

## Main declarations

- `SubgroupChain`: descending subgroup chain $\bot = H_m \le \cdots \le H_0 = \top$ in a group `G`.
- `IsUnrefinableChain` and `UnrefinableSubgroupChain`: subgroup chains where each consecutive
  step $H_{i+1} \lessdot H_i$ is a covering relation (`CovBy`) in `Subgroup G`.
- `chainWidth` and `SubgroupChain.width`: maximum step index $\max_{0 \le i < m} [H_i : H_{i+1}]$
  along a descending chain (taking `0` when $m = 0$).
- `galoisWidth`: the minimum chain width over all unrefinable subgroup chains of `G`.
- `exists_unrefinable_refinement` and `exists_unrefinableSubgroupChain`: every descending chain in a
  finite group admits an unrefinable refinement of no greater width.
- `galoisWidth_le_of_surjective`: quotient monotonicity
  $\mathrm{gw}(Q) \le \mathrm{gw}(G)$ for any surjective homomorphism $G \to^* Q$
  between finite groups.
- `galoisWidth_le_of_le`: subgroup monotonicity $\mathrm{gw}(H) \le \mathrm{gw}(G)$
  for any subgroup $H \le G$ of a finite group $G$.
- `restrictPermHom`, `galoisWidth_restrict_range_le`, and
  `galoisWidth_restrict_le_of_subgroup_invariant`: if $H \le G \le \mathrm{Perm}(\alpha)$
  stabilizes $s \subseteq \alpha$ and $M \le \mathrm{Perm}(s)$ is the restricted action of
  $H$ on $s$, then $\mathrm{gw}(M) \le \mathrm{gw}(H) \le \mathrm{gw}(G)$.
- `galoisWidth_subsingleton`, `galoisWidth_of_isSimpleOrder`,
  `galoisWidth_of_commGroup_isSimpleGroup`, and `galoisWidth_zmod_prime`: exact values for
  trivial groups and groups with no proper nontrivial subgroups (in particular, cyclic groups of
  prime order).

## Source correspondence

- Equation `\label{eq:gw}` (`certified-galois.tex`, line 539):
  definition of $\mathrm{gw}(G)$ via unrefinable subgroup chains (`galoisWidth`).
- Proposition 3.4, `\label{prop:galois-width}`
  (`certified-galois.tex`, lines 543–552): monotonicity
  $\mathrm{gw}(\mathrm{Mon}_{\mathcal{G}, z_0}) \le
  \mathrm{gw}(\mathrm{Mon}_\pi)$ via subgroup monotonicity and quotient monotonicity
  (`galoisWidth_le_of_le`, `galoisWidth_le_of_surjective`,
  `galoisWidth_restrict_le_of_subgroup_invariant`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_17288

section Chains

/-- A descending subgroup chain $\bot = H_m \le \cdots \le H_0 = \top$ in a group `G`. -/
structure SubgroupChain (G : Type*) [Group G] where
  /-- Number of steps in the chain. -/
  length : ℕ
  /-- Subgroups along the chain, ordered from `⊤` at `0` down to `⊥` at `Fin.last length`. -/
  subgroups : Fin (length + 1) → Subgroup G
  /-- The top of the chain is `⊤`. -/
  top_eq : subgroups 0 = ⊤
  /-- The bottom of the chain is `⊥`. -/
  bot_eq : subgroups (Fin.last length) = ⊥
  /-- Each step is weakly descending: $H_{i+1} \le H_i$. -/
  antitone_step : ∀ i : Fin length, subgroups i.succ ≤ subgroups i.castSucc

/-- Predicate characterizing an unrefinable subgroup chain
$\bot = H_m \lessdot \cdots \lessdot H_0 = \top$, where each consecutive inclusion is a
covering relation (`CovBy`) in `Subgroup G`. -/
def IsUnrefinableChain {G : Type*} [Group G] {m : ℕ} (H : Fin (m + 1) → Subgroup G) : Prop :=
  H 0 = ⊤ ∧ H (Fin.last m) = ⊥ ∧ ∀ i : Fin m, H i.succ ⋖ H i.castSucc

@[simp]
theorem isUnrefinableChain_def {G : Type*} [Group G] {m : ℕ} (H : Fin (m + 1) → Subgroup G) :
    IsUnrefinableChain H ↔
      H 0 = ⊤ ∧ H (Fin.last m) = ⊥ ∧ ∀ i : Fin m, H i.succ ⋖ H i.castSucc :=
  Iff.rfl

/-- An unrefinable subgroup chain $\bot = H_m \lessdot \cdots \lessdot H_0 = \top$ in `G`. -/
structure UnrefinableSubgroupChain (G : Type*) [Group G] extends SubgroupChain G where
  /-- Each consecutive step $H_{i+1} \lessdot H_i$ is a covering relation in `Subgroup G`. -/
  covBy_step : ∀ i : Fin length, subgroups i.succ ⋖ subgroups i.castSucc
  antitone_step := fun i => (covBy_step i).le

/-- Every bundled `UnrefinableSubgroupChain` satisfies `IsUnrefinableChain`. -/
theorem UnrefinableSubgroupChain.isUnrefinableChain {G : Type*} [Group G]
    (c : UnrefinableSubgroupChain G) :
    IsUnrefinableChain c.subgroups :=
  ⟨c.top_eq, c.bot_eq, c.covBy_step⟩

/-- Construct an `UnrefinableSubgroupChain` from a sequence satisfying `IsUnrefinableChain`. -/
def UnrefinableSubgroupChain.ofIsUnrefinableChain {G : Type*} [Group G] {m : ℕ}
    {H : Fin (m + 1) → Subgroup G} (h : IsUnrefinableChain H) : UnrefinableSubgroupChain G where
  length := m
  subgroups := H
  top_eq := h.1
  bot_eq := h.2.1
  covBy_step := h.2.2

/-- The width $\max_{0 \le i < m} [H_i : H_{i+1}]$ of a chain of subgroups, taking `0` when
`m = 0`. -/
noncomputable def chainWidth {G : Type*} [Group G] {m : ℕ} (H : Fin (m + 1) → Subgroup G) : ℕ :=
  (Finset.univ : Finset (Fin m)).sup fun i => (H i.succ).relIndex (H i.castSucc)

@[simp]
theorem chainWidth_def {G : Type*} [Group G] {m : ℕ} (H : Fin (m + 1) → Subgroup G) :
    chainWidth H =
      (Finset.univ : Finset (Fin m)).sup fun i => (H i.succ).relIndex (H i.castSucc) :=
  rfl

/-- The width $\max_{0 \le i < m} [H_i : H_{i+1}]$ of a descending subgroup chain `c`. -/
noncomputable def SubgroupChain.width {G : Type*} [Group G] (c : SubgroupChain G) : ℕ :=
  chainWidth c.subgroups

@[simp]
theorem SubgroupChain.width_def {G : Type*} [Group G] (c : SubgroupChain G) :
    c.width = chainWidth c.subgroups :=
  rfl

theorem chainWidth_le_iff {G : Type*} [Group G] {m : ℕ} {H : Fin (m + 1) → Subgroup G} {B : ℕ} :
    chainWidth H ≤ B ↔ ∀ i : Fin m, (H i.succ).relIndex (H i.castSucc) ≤ B := by
  simp [chainWidth, Finset.sup_le_iff]

theorem relIndex_le_chainWidth {G : Type*} [Group G] {m : ℕ} (H : Fin (m + 1) → Subgroup G)
    (i : Fin m) :
    (H i.succ).relIndex (H i.castSucc) ≤ chainWidth H :=
  Finset.le_sup (f := fun j : Fin m => (H j.succ).relIndex (H j.castSucc)) (Finset.mem_univ i)

theorem SubgroupChain.width_le_iff {G : Type*} [Group G] (c : SubgroupChain G) {B : ℕ} :
    c.width ≤ B ↔ ∀ i : Fin c.length, (c.subgroups i.succ).relIndex (c.subgroups i.castSucc) ≤ B :=
  chainWidth_le_iff

theorem SubgroupChain.relIndex_le_width {G : Type*} [Group G] (c : SubgroupChain G)
    (i : Fin c.length) :
    (c.subgroups i.succ).relIndex (c.subgroups i.castSucc) ≤ c.width :=
  relIndex_le_chainWidth c.subgroups i

/-- The one-step descending chain $\bot \le \top$. -/
def SubgroupChain.trivial (G : Type*) [Group G] : SubgroupChain G where
  length := 1
  subgroups i := if i = 0 then ⊤ else ⊥
  top_eq := rfl
  bot_eq := rfl
  antitone_step i := by
    fin_cases i
    exact bot_le

/-- The Galois width $\mathrm{gw}(G)$ of a group `G`, defined as the minimum over all
unrefinable subgroup chains $\bot = H_m \lessdot \cdots \lessdot H_0 = \top$ of the maximum
consecutive subgroup index $\max_{0 \le i < m} [H_i : H_{i+1}]$. -/
noncomputable def galoisWidth (G : Type*) [Group G] : ℕ :=
  sInf { w : ℕ | ∃ c : UnrefinableSubgroupChain G, c.width = w }

@[simp]
theorem galoisWidth_def (G : Type*) [Group G] :
    galoisWidth G = sInf { w : ℕ | ∃ c : UnrefinableSubgroupChain G, c.width = w } :=
  rfl

theorem galoisWidth_le_width {G : Type*} [Group G] (c : UnrefinableSubgroupChain G) :
    galoisWidth G ≤ c.width :=
  Nat.sInf_le ⟨c, rfl⟩

end Chains

section Refinement

variable {G : Type*} [Group G]

/-- Concatenate two finite subgroup sequences `K₁` (from `K₁ 0` to `K₁ (Fin.last r₁)`) and `K₂`
(from `K₂ 0` to `K₂ (Fin.last r₂)`) at a shared endpoint `K₁ (Fin.last r₁) = K₂ 0`. -/
private def appendChain {r₁ r₂ : ℕ} (K₁ : Fin (r₁ + 1) → Subgroup G)
    (K₂ : Fin (r₂ + 1) → Subgroup G) : Fin (r₁ + r₂ + 1) → Subgroup G :=
  fun k => if h : k.1 ≤ r₁ then K₁ ⟨k.1, Nat.lt_succ_of_le h⟩ else K₂ ⟨k.1 - r₁, by omega⟩

private theorem appendChain_castLe {r₁ r₂ : ℕ} (K₁ : Fin (r₁ + 1) → Subgroup G)
    (K₂ : Fin (r₂ + 1) → Subgroup G) (i : Fin (r₁ + 1)) :
    appendChain K₁ K₂ ⟨i.1, by omega⟩ = K₁ i := by
  simp [appendChain, Nat.le_of_lt_succ i.2]

private theorem appendChain_add_right {r₁ r₂ : ℕ} {K₁ : Fin (r₁ + 1) → Subgroup G}
    {K₂ : Fin (r₂ + 1) → Subgroup G} (hjoin : K₁ (Fin.last r₁) = K₂ 0) (j : Fin (r₂ + 1)) :
    appendChain K₁ K₂ ⟨r₁ + j.1, by omega⟩ = K₂ j := by
  by_cases hj : j.1 = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst hj0
    simp only [appendChain]
    split_ifs with h
    · exact hjoin
    · omega
  · simp only [appendChain]
    split_ifs with h
    · omega
    · congr 1
      exact Fin.ext (by dsimp; omega)

private theorem appendChain_zero {r₁ r₂ : ℕ} (K₁ : Fin (r₁ + 1) → Subgroup G)
    (K₂ : Fin (r₂ + 1) → Subgroup G) :
    appendChain K₁ K₂ 0 = K₁ 0 :=
  appendChain_castLe K₁ K₂ 0

private theorem appendChain_last {r₁ r₂ : ℕ} {K₁ : Fin (r₁ + 1) → Subgroup G}
    {K₂ : Fin (r₂ + 1) → Subgroup G} (hjoin : K₁ (Fin.last r₁) = K₂ 0) :
    appendChain K₁ K₂ (Fin.last (r₁ + r₂)) = K₂ (Fin.last r₂) :=
  appendChain_add_right hjoin (Fin.last r₂)

private theorem appendChain_step {r₁ r₂ : ℕ} {K₁ : Fin (r₁ + 1) → Subgroup G}
    {K₂ : Fin (r₂ + 1) → Subgroup G} (hjoin : K₁ (Fin.last r₁) = K₂ 0)
    (i : Fin (r₁ + r₂)) :
    (∃ j : Fin r₁,
      appendChain K₁ K₂ i.succ = K₁ j.succ ∧
      appendChain K₁ K₂ i.castSucc = K₁ j.castSucc) ∨
    (∃ j : Fin r₂,
      appendChain K₁ K₂ i.succ = K₂ j.succ ∧
      appendChain K₁ K₂ i.castSucc = K₂ j.castSucc) := by
  by_cases hi : i.1 < r₁
  · left
    refine ⟨⟨i.1, hi⟩, ?_, ?_⟩
    · exact appendChain_castLe K₁ K₂ ⟨i.1 + 1, Nat.succ_lt_succ hi⟩
    · exact appendChain_castLe K₁ K₂ ⟨i.1, Nat.lt_succ_of_lt hi⟩
  · right
    refine ⟨⟨i.1 - r₁, by omega⟩, ?_, ?_⟩
    · have hidx : (⟨r₁ + (i.1 - r₁ + 1), by omega⟩ : Fin (r₁ + r₂ + 1)) = i.succ :=
        Fin.ext (by dsimp; omega)
      rw [← hidx]
      exact appendChain_add_right hjoin ⟨i.1 - r₁ + 1, by omega⟩
    · have hidx : (⟨r₁ + (i.1 - r₁), by omega⟩ : Fin (r₁ + r₂ + 1)) = i.castSucc :=
        Fin.ext (by dsimp; omega)
      rw [← hidx]
      exact appendChain_add_right hjoin ⟨i.1 - r₁, by omega⟩

/-- Every single weakly descending inclusion `A ≤ B` in a finite group refines into a sequence
of covering steps `CovBy` whose step indices are bounded above by `A.relIndex B`. -/
private theorem exists_covBy_chain_between [Finite G] :
    ∀ (n : ℕ) {A B : Subgroup G}, A ≤ B → A.relIndex B = n →
      ∃ (r : ℕ) (K : Fin (r + 1) → Subgroup G),
        K 0 = B ∧ K (Fin.last r) = A ∧
        (∀ i : Fin r, K i.succ ⋖ K i.castSucc) ∧
        (∀ i : Fin r, (K i.succ).relIndex (K i.castSucc) ≤ A.relIndex B) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A B hAB hn
    by_cases hEq : A = B
    · subst hEq
      exact ⟨0, fun _ => A, rfl, rfl, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    · have hlt : A < B := lt_of_le_of_ne hAB hEq
      by_cases hCov : A ⋖ B
      · refine ⟨1, fun i => if i = 0 then B else A, rfl, rfl, ?_, ?_⟩
        · intro i
          fin_cases i
          exact hCov
        · intro i
          fin_cases i
          exact le_rfl
      · have hnot : ¬ (∀ M : Subgroup G, A < M → ¬ M < B) := by
          intro hall
          exact hCov ⟨hlt, hall⟩
        push Not at hnot
        obtain ⟨M, hAM, hMB⟩ := hnot
        have hmul : A.relIndex M * M.relIndex B = A.relIndex B :=
          Subgroup.relIndex_mul_relIndex A M B hAM.le hMB.le
        have hAM_ne_one : A.relIndex M ≠ 1 := by
          intro h1
          exact not_le_of_gt hAM (Subgroup.relIndex_eq_one.mp h1)
        have hMB_ne_one : M.relIndex B ≠ 1 := by
          intro h1
          exact not_le_of_gt hMB (Subgroup.relIndex_eq_one.mp h1)
        have : A.IsFiniteRelIndex M := Subgroup.isFiniteRelIndex_of_finiteIndex
        have : M.IsFiniteRelIndex B := Subgroup.isFiniteRelIndex_of_finiteIndex
        have hAM_pos : 0 < A.relIndex M := Subgroup.relIndex_ne_zero.bot_lt
        have hMB_pos : 0 < M.relIndex B := Subgroup.relIndex_ne_zero.bot_lt
        have hAM_lt : A.relIndex M < n := by
          have : A.relIndex M * 2 ≤ A.relIndex M * M.relIndex B :=
            Nat.mul_le_mul_left _ (by omega)
          omega
        have hMB_lt : M.relIndex B < n := by
          have : 2 * M.relIndex B ≤ A.relIndex M * M.relIndex B :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        obtain ⟨r₁, K₁, hK₁0, hK₁last, hK₁cov, hK₁le⟩ := ih (M.relIndex B) hMB_lt hMB.le rfl
        obtain ⟨r₂, K₂, hK₂0, hK₂last, hK₂cov, hK₂le⟩ := ih (A.relIndex M) hAM_lt hAM.le rfl
        have hjoin : K₁ (Fin.last r₁) = K₂ 0 := hK₁last.trans hK₂0.symm
        refine ⟨r₁ + r₂, appendChain K₁ K₂, ?_, ?_, ?_, ?_⟩
        · exact (appendChain_zero K₁ K₂).trans hK₁0
        · exact (appendChain_last hjoin).trans hK₂last
        · intro i
          rcases appendChain_step hjoin i with ⟨j, hsucc, hcast⟩ | ⟨j, hsucc, hcast⟩
          · rw [hsucc, hcast]
            exact hK₁cov j
          · rw [hsucc, hcast]
            exact hK₂cov j
        · intro i
          rcases appendChain_step hjoin i with ⟨j, hsucc, hcast⟩ | ⟨j, hsucc, hcast⟩
          · rw [hsucc, hcast]
            exact (hK₁le j).trans (le_of_lt (hn ▸ hMB_lt))
          · rw [hsucc, hcast]
            exact (hK₂le j).trans (le_of_lt (hn ▸ hAM_lt))

private theorem exists_covBy_refinement_seq [Finite G] :
    ∀ {m : ℕ} (H : Fin (m + 1) → Subgroup G),
      (∀ i : Fin m, H i.succ ≤ H i.castSucc) →
      ∃ (r : ℕ) (K : Fin (r + 1) → Subgroup G),
        K 0 = H 0 ∧ K (Fin.last r) = H (Fin.last m) ∧
        (∀ i : Fin r, K i.succ ⋖ K i.castSucc) ∧
        chainWidth K ≤ chainWidth H := by
  intro m
  induction m with
  | zero =>
    intro H _
    exact ⟨0, H, rfl, rfl, fun i => Fin.elim0 i, le_rfl⟩
  | succ m ih =>
    intro H hant
    have hstep0 : H (0 : Fin (m + 1)).succ ≤ H (0 : Fin (m + 1)).castSucc := hant 0
    obtain ⟨r₁, K₁, hK₁0, hK₁last, hK₁cov, hK₁le⟩ :=
      exists_covBy_chain_between (H (0 : Fin (m + 1)).succ |>.relIndex (H 0)) hstep0 rfl
    let Htail : Fin (m + 1) → Subgroup G := fun j => H j.succ
    have htail_ant : ∀ j : Fin m, Htail j.succ ≤ Htail j.castSucc := fun j => hant j.succ
    obtain ⟨r₂, K₂, hK₂0, hK₂last, hK₂cov, hK₂width⟩ := ih Htail htail_ant
    have hjoin : K₁ (Fin.last r₁) = K₂ 0 := hK₁last.trans hK₂0.symm
    refine ⟨r₁ + r₂, appendChain K₁ K₂, ?_, ?_, ?_, ?_⟩
    · exact (appendChain_zero K₁ K₂).trans hK₁0
    · exact (appendChain_last hjoin).trans hK₂last
    · intro i
      rcases appendChain_step hjoin i with ⟨j, hsucc, hcast⟩ | ⟨j, hsucc, hcast⟩
      · rw [hsucc, hcast]
        exact hK₁cov j
      · rw [hsucc, hcast]
        exact hK₂cov j
    · rw [chainWidth_le_iff]
      intro i
      rcases appendChain_step hjoin i with ⟨j, hsucc, hcast⟩ | ⟨j, hsucc, hcast⟩
      · rw [hsucc, hcast]
        exact (hK₁le j).trans (relIndex_le_chainWidth H 0)
      · rw [hsucc, hcast]
        refine (relIndex_le_chainWidth K₂ j).trans (hK₂width.trans ?_)
        rw [chainWidth_le_iff]
        intro k
        exact relIndex_le_chainWidth H k.succ

/-- Every descending subgroup chain `c` in a finite group `G` refines to an unrefinable
subgroup chain `c'` whose width satisfies `c'.width ≤ c.width`. -/
theorem exists_unrefinable_refinement [Finite G] (c : SubgroupChain G) :
    ∃ c' : UnrefinableSubgroupChain G, c'.width ≤ c.width := by
  obtain ⟨r, K, hK0, hKlast, hKcov, hKwidth⟩ :=
    exists_covBy_refinement_seq c.subgroups c.antitone_step
  refine ⟨⟨⟨r, K, hK0.trans c.top_eq, hKlast.trans c.bot_eq, fun i => (hKcov i).le⟩, hKcov⟩, ?_⟩
  exact hKwidth

end Refinement

/-- Every finite group admits at least one unrefinable subgroup chain. -/
theorem exists_unrefinableSubgroupChain (G : Type*) [Group G] [Finite G] :
    Nonempty (UnrefinableSubgroupChain G) := by
  obtain ⟨c', _⟩ := exists_unrefinable_refinement (SubgroupChain.trivial G)
  exact ⟨c'⟩

/-- In a finite group `G`, there exists an unrefinable subgroup chain achieving `galoisWidth G`. -/
theorem exists_optimal_unrefinableSubgroupChain (G : Type*) [Group G] [Finite G] :
    ∃ c : UnrefinableSubgroupChain G, c.width = galoisWidth G := by
  obtain ⟨c₀⟩ := exists_unrefinableSubgroupChain G
  have hne : { w : ℕ | ∃ c : UnrefinableSubgroupChain G, c.width = w }.Nonempty :=
    ⟨c₀.width, c₀, rfl⟩
  exact Nat.sInf_mem hne

section Monotonicity

/-- Image of a descending subgroup chain under a surjective group homomorphism. -/
def SubgroupChain.map {G Q : Type*} [Group G] [Group Q] (c : SubgroupChain G)
    (φ : G →* Q) (hφ : Function.Surjective φ) : SubgroupChain Q where
  length := c.length
  subgroups i := (c.subgroups i).map φ
  top_eq := by
    rw [c.top_eq, Subgroup.map_top, MonoidHom.range_eq_top.mpr hφ]
  bot_eq := by
    rw [c.bot_eq, Subgroup.map_bot]
  antitone_step i := Subgroup.map_mono (c.antitone_step i)

/-- Relative index does not increase under surjective homomorphisms:
`[φ(B) : φ(A)] ≤ [B : A]` for subgroups `A ≤ B` of a finite group `G`. -/
private theorem relIndex_map_le_of_surjective {G Q : Type*} [Group G] [Finite G] [Group Q]
    (φ : G →* Q) (A B : Subgroup G) :
    (A.map φ).relIndex (B.map φ) ≤ A.relIndex B := by
  let f : B ⧸ (A.subgroupOf B) → (B.map φ) ⧸ ((A.map φ).subgroupOf (B.map φ)) :=
    Quotient.map' (fun b : B => (⟨φ b.1, Subgroup.mem_map_of_mem φ b.2⟩ : B.map φ))
      fun b₁ b₂ hrel => by
        rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf] at hrel ⊢
        change (φ b₁.1)⁻¹ * φ b₂.1 ∈ A.map φ
        rw [← map_inv, ← map_mul]
        exact Subgroup.mem_map_of_mem φ hrel
  have hf : Function.Surjective f := by
    refine Quotient.ind' fun q => ?_
    rcases q with ⟨y, b, hb, rfl⟩
    refine ⟨Quotient.mk'' ⟨b, hb⟩, ?_⟩
    rfl
  exact Nat.card_le_card_of_surjective f hf

/-- **Quotient monotonicity** ([Duff 2025, Prop. 3]): if $\varphi : G \to^* Q$ is a surjective
homomorphism between finite groups, then $\mathrm{gw}(Q) \le \mathrm{gw}(G)$. -/
theorem galoisWidth_le_of_surjective {G Q : Type*} [Group G] [Finite G] [Group Q] [Finite Q]
    (φ : G →* Q) (hφ : Function.Surjective φ) :
    galoisWidth Q ≤ galoisWidth G := by
  obtain ⟨c, hc⟩ := exists_optimal_unrefinableSubgroupChain G
  let cmap : SubgroupChain Q := c.toSubgroupChain.map φ hφ
  have hcmap : cmap.width ≤ c.width := by
    rw [SubgroupChain.width_le_iff]
    intro i
    exact (relIndex_map_le_of_surjective φ _ _).trans
      (c.toSubgroupChain.relIndex_le_width i)
  obtain ⟨c', hc'⟩ := exists_unrefinable_refinement cmap
  exact (galoisWidth_le_width c').trans (hc'.trans (hcmap.trans hc.le))

/-- Restriction (intersection) of a descending subgroup chain in `G` to a subgroup `H ≤ G`. -/
def SubgroupChain.subgroupOf {G : Type*} [Group G] (c : SubgroupChain G)
    (H : Subgroup G) : SubgroupChain H where
  length := c.length
  subgroups i := (c.subgroups i).subgroupOf H
  top_eq := by
    ext x
    simp [c.top_eq]
  bot_eq := by
    ext x
    simp [c.bot_eq]
  antitone_step i x hx := c.antitone_step i hx

/-- Relative index does not increase under intersection with a subgroup `H`:
`[B ∩ H : A ∩ H] ≤ [B : A]` for subgroups `A ≤ B` of a finite group `G`. -/
private theorem relIndex_subgroupOf_le {G : Type*} [Group G] [Finite G]
    (H A B : Subgroup G) :
    (A.subgroupOf H).relIndex (B.subgroupOf H) ≤ A.relIndex B := by
  let f : (B.subgroupOf H) ⧸ ((A.subgroupOf H).subgroupOf (B.subgroupOf H)) →
      B ⧸ (A.subgroupOf B) :=
    Quotient.map' (fun x : B.subgroupOf H => (⟨x.1.1, x.2⟩ : B))
      fun x₁ x₂ hrel => by
        rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf] at hrel ⊢
        exact hrel
  have hf : Function.Injective f := by
    refine Quotient.ind' fun x₁ => Quotient.ind' fun x₂ h => ?_
    change Quotient.mk'' _ = Quotient.mk'' _ at h
    rw [Quotient.eq''] at h ⊢
    rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf] at h ⊢
    exact h
  exact Nat.card_le_card_of_injective f hf

/-- **Subgroup monotonicity** ([Duff 2025, Thm. 4]): if $H \le G$ is a subgroup of a finite group
$G$, then $\mathrm{gw}(H) \le \mathrm{gw}(G)$. -/
theorem galoisWidth_le_of_le {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    galoisWidth H ≤ galoisWidth G := by
  obtain ⟨c, hc⟩ := exists_optimal_unrefinableSubgroupChain G
  let cres : SubgroupChain H := c.toSubgroupChain.subgroupOf H
  have hcres : cres.width ≤ c.width := by
    rw [SubgroupChain.width_le_iff]
    intro i
    change ((c.subgroups i.succ).subgroupOf H).relIndex ((c.subgroups i.castSucc).subgroupOf H) ≤
      c.width
    exact (relIndex_subgroupOf_le H _ _).trans
      (c.toSubgroupChain.relIndex_le_width i)
  obtain ⟨c', hc'⟩ := exists_unrefinable_refinement cres
  exact (galoisWidth_le_width c').trans (hc'.trans (hcres.trans hc.le))

/-- Galois width is monotone under injective group homomorphisms between finite groups. -/
theorem galoisWidth_le_of_injective {H G : Type*} [Group H] [Finite H] [Group G] [Finite G]
    (φ : H →* G) (hφ : Function.Injective φ) :
    galoisWidth H ≤ galoisWidth G := by
  have h1 : galoisWidth φ.range ≤ galoisWidth G := galoisWidth_le_of_le φ.range
  let e : H ≃* φ.range := MulEquiv.ofBijective φ.rangeRestrict
    ⟨fun a b h => hφ (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
  have h2 : galoisWidth H ≤ galoisWidth φ.range :=
    galoisWidth_le_of_surjective e.symm.toMonoidHom e.symm.surjective
  exact h2.trans h1

/-- Restriction homomorphism from a subgroup $H \le \mathrm{Perm}(\alpha)$ stabilizing
$s \subseteq \alpha$ to $\mathrm{Perm}(s)$. -/
def restrictPermHom {α : Type*} (H : Subgroup (Equiv.Perm α)) (s : Set α)
    (hs : ∀ h ∈ H, ∀ x ∈ s, h x ∈ s) : H →* Equiv.Perm s where
  toFun h :=
    { toFun := fun x => ⟨(h : Equiv.Perm α) x.1, hs h.1 h.2 x.1 x.2⟩
      invFun := fun x => ⟨((h : Equiv.Perm α)⁻¹) x.1, hs h.1⁻¹ (H.inv_mem h.2) x.1 x.2⟩
      left_inv := fun x => Subtype.ext ((h : Equiv.Perm α).symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext ((h : Equiv.Perm α).apply_symm_apply x.1) }
  map_one' := Equiv.ext fun _ => Subtype.ext rfl
  map_mul' _ _ := Equiv.ext fun _ => Subtype.ext rfl

@[simp]
theorem restrictPermHom_apply {α : Type*} (H : Subgroup (Equiv.Perm α)) (s : Set α)
    (hs : ∀ h ∈ H, ∀ x ∈ s, h x ∈ s) (h : H) (x : s) :
    ((restrictPermHom H s hs h x : s) : α) = (h : Equiv.Perm α) x.1 :=
  rfl

/-- **Proposition 3.4** (`\label{prop:galois-width}`, intermediate bound): the restriction of an
invariant subgroup $H \le \mathrm{Perm}(\alpha)$ to $s \subseteq \alpha$ satisfies
$\mathrm{gw}(H|_s) \le \mathrm{gw}(H)$. -/
theorem galoisWidth_restrict_range_le_subgroup {α : Type*} [Finite α]
    (H : Subgroup (Equiv.Perm α)) (s : Set α) (hs : ∀ h ∈ H, ∀ x ∈ s, h x ∈ s) :
    galoisWidth (restrictPermHom H s hs).range ≤ galoisWidth H :=
  galoisWidth_le_of_surjective (restrictPermHom H s hs).rangeRestrict
    (restrictPermHom H s hs).rangeRestrict_surjective

/-- **Proposition 3.4**: if $H \le G \le \mathrm{Perm}(\alpha)$
stabilizes $s \subseteq \alpha$, then the restricted action $H|_s \le \mathrm{Perm}(s)$
satisfies $\mathrm{gw}(H|_s) \le \mathrm{gw}(G)$. -/
theorem galoisWidth_restrict_range_le {α : Type*} [Finite α]
    {G H : Subgroup (Equiv.Perm α)} (hHG : H ≤ G) (s : Set α)
    (hs : ∀ h ∈ H, ∀ x ∈ s, h x ∈ s) :
    galoisWidth (restrictPermHom H s hs).range ≤ galoisWidth G := by
  have hH_le_G : galoisWidth H ≤ galoisWidth G :=
    galoisWidth_le_of_injective (Subgroup.inclusion hHG) (Subgroup.inclusion_injective hHG)
  exact (galoisWidth_restrict_range_le_subgroup H s hs).trans hH_le_G

/-- **Proposition 3.4**: for any permutation group
$M \le \mathrm{Perm}(s)$ realized as the restriction of a subgroup
$H \le G \le \mathrm{Perm}(\alpha)$ to an $H$-invariant subset $s \subseteq \alpha$,
$\mathrm{gw}(M) \le \mathrm{gw}(H) \le \mathrm{gw}(G)$. -/
theorem galoisWidth_restrict_le_of_subgroup_invariant {α : Type*} [Finite α]
    {G H : Subgroup (Equiv.Perm α)} (hHG : H ≤ G) (s : Set α)
    (hs : ∀ h ∈ H, ∀ x ∈ s, h x ∈ s) {M : Subgroup (Equiv.Perm s)}
    (hM : M = (restrictPermHom H s hs).range) :
    galoisWidth M ≤ galoisWidth H ∧ galoisWidth M ≤ galoisWidth G := by
  subst hM
  exact ⟨galoisWidth_restrict_range_le_subgroup H s hs, galoisWidth_restrict_range_le hHG s hs⟩

end Monotonicity

section ConcreteValues

/-- A subsingleton group has Galois width `0`. -/
theorem galoisWidth_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    galoisWidth G = 0 := by
  let c : UnrefinableSubgroupChain G :=
    { length := 0
      subgroups := fun _ => ⊤
      top_eq := rfl
      bot_eq := Subsingleton.elim _ _
      covBy_step := fun i => Fin.elim0 i }
  have hle : galoisWidth G ≤ c.width := galoisWidth_le_width c
  have hzero : c.width = 0 := rfl
  exact Nat.eq_zero_of_le_zero (hzero ▸ hle)

/-- Any group `G` whose subgroup lattice is simple (`IsSimpleOrder (Subgroup G)`, i.e., `G` has
no proper nontrivial subgroups) has Galois width equal to `Nat.card G`. -/
theorem galoisWidth_of_isSimpleOrder (G : Type*) [Group G] [IsSimpleOrder (Subgroup G)] :
    galoisWidth G = Nat.card G := by
  let c₁ : UnrefinableSubgroupChain G :=
    { length := 1
      subgroups := fun i => if i = 0 then ⊤ else ⊥
      top_eq := rfl
      bot_eq := rfl
      covBy_step := fun i => by
        fin_cases i
        exact bot_covBy_top }
  have hc₁_width : c₁.width = Nat.card G := by
    simp [c₁, SubgroupChain.width, chainWidth]
  have hle : galoisWidth G ≤ Nat.card G :=
    hc₁_width ▸ galoisWidth_le_width c₁
  have hge : Nat.card G ≤ galoisWidth G := by
    refine le_csInf ⟨c₁.width, c₁, rfl⟩ ?_
    rintro w ⟨c, rfl⟩
    have hm_ne : c.length ≠ 0 := by
      intro hm0
      have htop_bot : (⊤ : Subgroup G) = ⊥ := by
        calc
          (⊤ : Subgroup G) = c.subgroups 0 := c.top_eq.symm
          _ = c.subgroups (Fin.last c.length) := by
                congr 1
                exact Fin.ext hm0.symm
          _ = ⊥ := c.bot_eq
      exact top_ne_bot htop_bot
    let i₀ : Fin c.length := ⟨0, Nat.pos_of_ne_zero hm_ne⟩
    have hcov : c.subgroups i₀.succ ⋖ (⊤ : Subgroup G) := by
      have hstep := c.covBy_step i₀
      have h0 : c.subgroups i₀.castSucc = ⊤ := c.top_eq
      rwa [h0] at hstep
    have hsub_bot : c.subgroups i₀.succ = ⊥ := by
      rcases eq_bot_or_eq_top (c.subgroups i₀.succ) with hbot | htop
      · exact hbot
      · exact False.elim (hcov.ne htop)
    have hstep_card : (c.subgroups i₀.succ).relIndex (c.subgroups i₀.castSucc) = Nat.card G := by
      have h0 : c.subgroups i₀.castSucc = ⊤ := c.top_eq
      rw [hsub_bot, h0, Subgroup.relIndex_top_right, Subgroup.index_bot]
    exact hstep_card ▸ c.toSubgroupChain.relIndex_le_width i₀
  exact le_antisymm hle hge

/-- Every commutative simple group `G` has Galois width equal to `Nat.card G`. -/
theorem galoisWidth_of_commGroup_isSimpleGroup (G : Type*) [CommGroup G] [IsSimpleGroup G] :
    galoisWidth G = Nat.card G :=
  galoisWidth_of_isSimpleOrder G

/-- The cyclic group `Multiplicative (ZMod p)` of prime order `p` has Galois width `p`. -/
theorem galoisWidth_zmod_prime (p : ℕ) [Fact p.Prime] :
    galoisWidth (Multiplicative (ZMod p)) = p := by
  have hcard : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]
  have : IsSimpleGroup (Multiplicative (ZMod p)) := isSimpleGroup_of_prime_card hcard
  exact (galoisWidth_of_commGroup_isSimpleGroup (Multiplicative (ZMod p))).trans hcard

end ConcreteValues

end Papers.arxiv_2603_17288
