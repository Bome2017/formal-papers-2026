module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moses Charikar, Prasanna Ramakrishnan,
   Kangning Wang, "Pessimal Elections for Approximately Dominating Sets", arXiv:2608.06872 (v1),
   https://arxiv.org/abs/2608.06872v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BooleanFunction.SpectralCalculus
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.SetTheory.Cardinal.Order

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elections, Approximately Dominating Sets, and Paired-Set Reductions

This module formalizes the foundational definitions and the paired-set reduction lemma from
Sections 1 and 2 of Moses Charikar, Prasanna Ramakrishnan, and Kangning Wang,
*Pessimal Elections for Approximately Dominating Sets* (`arXiv:2608.06872v1`):

1. **Elections and pairwise vote fractions (`Election`, `Election.Prefers`, `Election.prefCount`,
   `Election.voteFraction`)**: An election over finite candidate type `C` and voter type `V`
   assigns to each voter `v : V` a strict linear order `E.pref v` on `C`. For `a, b : C`,
   `E.voteFraction a b` denotes the fraction $\tfrac{1}{n} |a \succ b| = \Pr_{v \in V}[a \succ_v b]$
   of voters who strictly prefer `a` over `b`.
2. **Approximately dominating sets (`Election.IsApproxDominatingSet`,
   `Election.IsDominatingSet`)**: A committee `S : Finset C` is a $(\tfrac{1}{2} - \varepsilon)$-
   dominating set if for every candidate $a \notin S$, there exists $b \in S$ such that
   $\tfrac{1}{n}|b \succ a| \ge \tfrac{1}{2} - \varepsilon$.
3. **Reduction from elections to systems of paired sets (`uniformMeasure`, `pairedSetElection`,
   `pairedSetElection_voteFraction`, `lem_paired_sets`)**: Given a finite universe $\Omega$ with
   uniform probability measure $\mu$ and disjoint subsets $P_a, Q_a \subseteq \Omega$ for each
   candidate $a \in C$, the household construction with $2|\Omega|$ voters $v_x = (x, \text{false})$
   ($\mathcal{P}_x \succ \mathcal{Q}_x \succ \mathcal{R}_x$, ordered by $\sigma$ within blocks) and
   $u_x = (x, \text{true})$ ($\mathcal{R}_x \succ \mathcal{P}_x \succ \mathcal{Q}_x$, ordered by
   the reverse of $\sigma$ within blocks) satisfies
   $$\frac{1}{n}|a \succ b| = \frac{1}{2} + \frac{\mu(P_a \cap Q_b) - \mu(P_b \cap Q_a)}{2}$$
   for all distinct candidates $a \ne b$.

## Main declarations

- `Papers.arxiv_2608_06872.Election`, `Papers.arxiv_2608_06872.Election.Prefers`,
  `Papers.arxiv_2608_06872.Election.prefCount`,
  `Papers.arxiv_2608_06872.Election.voteFraction`,
  `Papers.arxiv_2608_06872.Election.voteFraction_add_voteFraction_of_ne`,
  `Papers.arxiv_2608_06872.Election.voteFraction_swap_of_ne`
- `Papers.arxiv_2608_06872.Election.IsApproxDominatingSet`,
  `Papers.arxiv_2608_06872.Election.IsDominatingSet`,
  `Papers.arxiv_2608_06872.Election.not_isApproxDominatingSet_of_exists_beater`
- `Papers.arxiv_2608_06872.uniformMeasure`,
  `Papers.arxiv_2608_06872.pairedSetBlockP`, `Papers.arxiv_2608_06872.pairedSetBlockQ`,
  `Papers.arxiv_2608_06872.pairedSetBlockR`,
  `Papers.arxiv_2608_06872.pairedSetElection`,
  `Papers.arxiv_2608_06872.pairedSetElection_voteFraction`,
  `Papers.arxiv_2608_06872.lem_paired_sets`

## Source correspondence

- `main.tex` (`arXiv:2608.06872v1`):
  - Section 1, Definition 1 (lines 93–95, "Approximately dominating sets"):
    `Election.IsApproxDominatingSet`, `Election.isApproxDominatingSet_def`,
    `Election.isApproxDominatingSet_iff`.
  - Section 2, paragraph 1 (line 193, election & vote fraction):
    `Election`, `Election.Prefers`, `Election.prefCount`, `Election.voteFraction`.
  - Section 2, Lemma 2.2 (`\label{lem:paired-sets}`, lines 208–227):
    `uniformMeasure`, `pairedSetBlockP`, `pairedSetBlockQ`, `pairedSetBlockR`,
    `pairedSetElection`, `pairedSetElection_voteFraction`, `lem_paired_sets`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_06872

/-! ### 1. Elections and Pairwise Vote Fractions -/

/-- An election over a candidate type `C` and a voter type `V`, assigning to each voter `v : V` a
strict linear preference order `E.pref v` on `C`. -/
@[ext]
structure Election (C V : Type*) where
  /-- The linear preference order of voter `v : V` over candidates `C`, where `b < a` under
  `pref v` means voter `v` strictly prefers candidate `a` over candidate `b` (`a ≻_v b`). -/
  pref : V → LinearOrder C

namespace Election

variable {C V : Type*}

/-- Voter `v` strictly prefers candidate `a` over candidate `b` (`a ≻_v b`). -/
def Prefers (E : Election C V) (v : V) (a b : C) : Prop :=
  @LT.lt C (E.pref v).toLT b a

/-- Definitional unfolding of `Election.Prefers`. -/
theorem prefers_def (E : Election C V) (v : V) (a b : C) :
    E.Prefers v a b = @LT.lt C (E.pref v).toLT b a :=
  rfl

/-- Characterization of `Election.Prefers`. -/
@[simp, grind =]
theorem prefers_iff (E : Election C V) (v : V) (a b : C) :
    E.Prefers v a b ↔ @LT.lt C (E.pref v).toLT b a :=
  Iff.rfl

/-- Strict voter preference `E.Prefers v` is irreflexive. -/
theorem prefers_irrefl (E : Election C V) (v : V) (a : C) : ¬ E.Prefers v a a :=
  @lt_irrefl C (E.pref v).toPreorder a

/-- Strict voter preference `E.Prefers v` is asymmetric. -/
theorem prefers_asymm (E : Election C V) (v : V) {a b : C} (h : E.Prefers v a b) :
    ¬ E.Prefers v b a :=
  @lt_asymm C (E.pref v).toPreorder b a h

/-- Strict voter preference `E.Prefers v` is transitive. -/
theorem prefers_trans (E : Election C V) (v : V) {a b c : C}
    (hab : E.Prefers v a b) (hbc : E.Prefers v b c) : E.Prefers v a c :=
  @lt_trans C (E.pref v).toPreorder c b a hbc hab

/-- For distinct candidates `a ≠ b`, every voter `v` strictly prefers either `a` over `b` or `b`
over `a`. -/
theorem prefers_or_prefers_of_ne (E : Election C V) (v : V) {a b : C} (hne : a ≠ b) :
    E.Prefers v a b ∨ E.Prefers v b a := by
  let _ : LinearOrder C := E.pref v
  exact (lt_or_gt_of_ne hne).symm

/-- For distinct candidates `a ≠ b`, voter `v` does not prefer `b` over `a` iff `v` prefers `a`
over `b`. -/
theorem not_prefers_iff_of_ne (E : Election C V) (v : V) {a b : C} (hne : a ≠ b) :
    ¬ E.Prefers v b a ↔ E.Prefers v a b :=
  ⟨fun h ↦ (E.prefers_or_prefers_of_ne v hne).resolve_right h, E.prefers_asymm v⟩

/-- Canonical decidability of voter `v`'s strict preference `E.Prefers v a b` from the
`LinearOrder C` structure `E.pref v`. -/
instance instDecidablePrefers (E : Election C V) (v : V) (a b : C) :
    Decidable (E.Prefers v a b) :=
  (E.pref v).toDecidableLT b a

section FiniteVoters

variable [Fintype V]

/-- The number of voters `|a ≻ b|` who strictly prefer candidate `a` over candidate `b`. -/
def prefCount (E : Election C V) (a b : C) : ℕ :=
  (Finset.univ.filter fun v : V ↦ E.Prefers v a b).card

/-- Definitional unfolding of `Election.prefCount`. -/
theorem prefCount_def (E : Election C V) (a b : C) :
    E.prefCount a b = (Finset.univ.filter fun v : V ↦ E.Prefers v a b).card :=
  rfl

/-- No voter strictly prefers a candidate `a` over itself. -/
@[simp, grind =]
theorem prefCount_self (E : Election C V) (a : C) : E.prefCount a a = 0 := by
  simp [prefCount_def]

/-- The number of voters preferring `a` over `b` is at most the total number of voters. -/
theorem prefCount_le_card (E : Election C V) (a b : C) :
    E.prefCount a b ≤ Fintype.card V :=
  Finset.card_filter_le _ _

/-- For distinct candidates `a ≠ b`, the counts `|a ≻ b|` and `|b ≻ a|` partition the voter set
`V`. -/
theorem prefCount_add_prefCount_of_ne (E : Election C V) {a b : C} (hne : a ≠ b) :
    E.prefCount a b + E.prefCount b a = Fintype.card V := by
  classical
  rw [prefCount_def, prefCount_def]
  have hcompl :
      (Finset.univ.filter fun v : V ↦ E.Prefers v b a) =
        (Finset.univ.filter fun v : V ↦ ¬ E.Prefers v a b) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (E.not_prefers_iff_of_ne v hne.symm).symm
  rw [hcompl, Finset.card_filter_add_card_filter_not, Finset.card_univ]

/-- The fraction of voters `(1 / n) |a ≻ b| = Pr_{v ∈ V}[a ≻_v b]` who strictly prefer candidate `a`
over candidate `b`. -/
def voteFraction (E : Election C V) (a b : C) : ℝ :=
  (E.prefCount a b : ℝ) / (Fintype.card V : ℝ)

/-- Definitional unfolding of `Election.voteFraction`. -/
theorem voteFraction_def (E : Election C V) (a b : C) :
    E.voteFraction a b = (E.prefCount a b : ℝ) / (Fintype.card V : ℝ) :=
  rfl

/-- The vote fraction `E.voteFraction a b` is always nonnegative. -/
theorem voteFraction_nonneg (E : Election C V) (a b : C) : 0 ≤ E.voteFraction a b := by
  rw [voteFraction_def]
  positivity

/-- The vote fraction of any candidate against itself is `0`. -/
@[simp, grind =]
theorem voteFraction_self (E : Election C V) (a : C) : E.voteFraction a a = 0 := by
  simp [voteFraction_def]

/-- The vote fraction `E.voteFraction a b` is at most `1`. -/
theorem voteFraction_le_one (E : Election C V) (a b : C) : E.voteFraction a b ≤ 1 := by
  rw [voteFraction_def]
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    exact Nat.cast_le.mpr (E.prefCount_le_card a b)

/-- In an election with a nonempty voter set `V`, the pairwise vote fractions between distinct
candidates `a ≠ b` sum to `1`. -/
theorem voteFraction_add_voteFraction_of_ne [Nonempty V] (E : Election C V) {a b : C}
    (hne : a ≠ b) : E.voteFraction a b + E.voteFraction b a = 1 := by
  have hV : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [voteFraction_def, voteFraction_def, ← add_div, ← Nat.cast_add,
    E.prefCount_add_prefCount_of_ne hne, div_self hV]

/-- In an election with a nonempty voter set `V`, `E.voteFraction b a = 1 - E.voteFraction a b`
for any distinct candidates `a ≠ b`. -/
theorem voteFraction_swap_of_ne [Nonempty V] (E : Election C V) {a b : C} (hne : a ≠ b) :
    E.voteFraction b a = 1 - E.voteFraction a b := by
  linarith [E.voteFraction_add_voteFraction_of_ne hne]

/-! ### 2. Approximately Dominating Sets (Section 1, Definition 1) -/

/-- A committee `S : Finset C` is a `(1 / 2 - ε)`-dominating set in an election `E` if for all
candidates `a ∉ S`, there exists `b ∈ S` such that at least `1 / 2 - ε` fraction of voters prefer
`b` over `a` (Definition 1, lines 93–95 of `arXiv:2608.06872v1`). -/
def IsApproxDominatingSet (E : Election C V) (ε : ℝ) (S : Finset C) : Prop :=
  ∀ a : C, a ∉ S → ∃ b ∈ S, 1 / 2 - ε ≤ E.voteFraction b a

/-- Definitional unfolding of `Election.IsApproxDominatingSet`. -/
theorem isApproxDominatingSet_def (E : Election C V) (ε : ℝ) (S : Finset C) :
    E.IsApproxDominatingSet ε S =
      (∀ a : C, a ∉ S → ∃ b ∈ S, 1 / 2 - ε ≤ E.voteFraction b a) :=
  rfl

/-- Characterization of `Election.IsApproxDominatingSet`. -/
@[simp, grind =]
theorem isApproxDominatingSet_iff (E : Election C V) (ε : ℝ) (S : Finset C) :
    E.IsApproxDominatingSet ε S ↔
      ∀ a : C, a ∉ S → ∃ b ∈ S, 1 / 2 - ε ≤ E.voteFraction b a :=
  Iff.rfl

/-- A dominating set is a `(1 / 2 - 0)`-dominating set, i.e., a committee `S` such that every
outside candidate `a ∉ S` loses to or ties with some `b ∈ S` in a majority vote. -/
def IsDominatingSet (E : Election C V) (S : Finset C) : Prop :=
  E.IsApproxDominatingSet 0 S

/-- Definitional unfolding of `Election.IsDominatingSet`. -/
theorem isDominatingSet_def (E : Election C V) (S : Finset C) :
    E.IsDominatingSet S = E.IsApproxDominatingSet 0 S :=
  rfl

/-- Characterization of `Election.IsDominatingSet`. -/
@[simp, grind =]
theorem isDominatingSet_iff (E : Election C V) (S : Finset C) :
    E.IsDominatingSet S ↔ ∀ a : C, a ∉ S → ∃ b ∈ S, 1 / 2 ≤ E.voteFraction b a := by
  simp [IsDominatingSet]

/-- Monotonicity of `IsApproxDominatingSet` in the relaxation parameter `ε`: if `ε₁ ≤ ε₂`, every
`(1 / 2 - ε₁)`-dominating set is a `(1 / 2 - ε₂)`-dominating set. -/
theorem IsApproxDominatingSet.mono_eps {E : Election C V} {ε₁ ε₂ : ℝ} {S : Finset C}
    (hS : E.IsApproxDominatingSet ε₁ S) (hε : ε₁ ≤ ε₂) : E.IsApproxDominatingSet ε₂ S := by
  intro a ha
  obtain ⟨b, hb, hba⟩ := hS a ha
  exact ⟨b, hb, by linarith⟩

/-- Monotonicity of `IsApproxDominatingSet` under committee enlargement `S ⊆ T`. -/
theorem IsApproxDominatingSet.mono_subset {E : Election C V} {ε : ℝ} {S T : Finset C}
    (hS : E.IsApproxDominatingSet ε S) (hST : S ⊆ T) : E.IsApproxDominatingSet ε T := by
  intro a haT
  obtain ⟨b, hbS, hba⟩ := hS a (fun haS ↦ haT (hST haS))
  exact ⟨b, hST hbS, hba⟩

/-- In any election over a finite candidate set `C`, the full candidate set `Finset.univ` is a
`(1 / 2 - ε)`-dominating set for every `ε : ℝ`. -/
theorem isApproxDominatingSet_univ [Fintype C] (E : Election C V) (ε : ℝ) :
    E.IsApproxDominatingSet ε Finset.univ :=
  fun a ha ↦ False.elim (ha (Finset.mem_univ a))

/-- In any election with a nonempty candidate set `C`, the empty committee `∅` is never a
`(1 / 2 - ε)`-dominating set. -/
theorem not_isApproxDominatingSet_empty [Nonempty C] (E : Election C V) (ε : ℝ) :
    ¬ E.IsApproxDominatingSet ε ∅ := by
  intro h
  obtain ⟨a⟩ := ‹Nonempty C›
  obtain ⟨b, hb, _⟩ := h a (Finset.notMem_empty a)
  exact Finset.notMem_empty b hb

/-- Every `(1 / 2 - ε)`-dominating set in an election over a nonempty candidate type `C` is
nonempty. -/
theorem IsApproxDominatingSet.nonempty [Nonempty C] {E : Election C V} {ε : ℝ} {S : Finset C}
    (hS : E.IsApproxDominatingSet ε S) : S.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  exact E.not_isApproxDominatingSet_empty ε hS

/-- Equivalent formulation of `IsApproxDominatingSet` in terms of the loser's vote share
`(1 / n) |a ≻ b| ≤ 1 / 2 + ε` when `V` is nonempty. -/
theorem isApproxDominatingSet_iff_le_one_half_add [Nonempty V] (E : Election C V) (ε : ℝ)
    (S : Finset C) :
    E.IsApproxDominatingSet ε S ↔
      ∀ a : C, a ∉ S → ∃ b ∈ S, E.voteFraction a b ≤ 1 / 2 + ε := by
  refine ⟨fun h a ha ↦ ?_, fun h a ha ↦ ?_⟩
  · obtain ⟨b, hb, hba⟩ := h a ha
    have hne : a ≠ b := fun hEq ↦ ha (hEq ▸ hb)
    refine ⟨b, hb, ?_⟩
    linarith [E.voteFraction_add_voteFraction_of_ne hne]
  · obtain ⟨b, hb, hab⟩ := h a ha
    have hne : a ≠ b := fun hEq ↦ ha (hEq ▸ hb)
    refine ⟨b, hb, ?_⟩
    linarith [E.voteFraction_add_voteFraction_of_ne hne]

/-- If there exists a candidate `a ∉ S` that beats every `b ∈ S` with vote fraction strictly
greater than `1 / 2 + ε`, then `S` is not a `(1 / 2 - ε)`-dominating set. -/
theorem not_isApproxDominatingSet_of_exists_beater [Nonempty V] (E : Election C V) {ε : ℝ}
    {S : Finset C} (h : ∃ a : C, a ∉ S ∧ ∀ b ∈ S, 1 / 2 + ε < E.voteFraction a b) :
    ¬ E.IsApproxDominatingSet ε S := by
  rw [E.isApproxDominatingSet_iff_le_one_half_add]
  rcases h with ⟨a, ha, hbeat⟩
  intro hdom
  obtain ⟨b, hb, hle⟩ := hdom a ha
  linarith [hbeat b hb]

end FiniteVoters

end Election

/-! ### 3. Reduction from Elections to Systems of Paired Sets (Section 2, Lemma 2.2) -/

section PairedSets

variable {Ω C : Type*}

/-- The uniform probability measure $\mu(A) = |A| / |\Omega|$ of a finite subset
$A \subseteq \Omega$. -/
def uniformMeasure [Fintype Ω] (A : Finset Ω) : ℝ :=
  (A.card : ℝ) / (Fintype.card Ω : ℝ)

/-- Definitional unfolding of `uniformMeasure`. -/
theorem uniformMeasure_def [Fintype Ω] (A : Finset Ω) :
    uniformMeasure A = (A.card : ℝ) / (Fintype.card Ω : ℝ) :=
  rfl

/-- The uniform measure of the empty set is `0`. -/
@[simp, grind =]
theorem uniformMeasure_empty [Fintype Ω] : uniformMeasure (∅ : Finset Ω) = 0 := by
  simp [uniformMeasure_def]

/-- The uniform measure of the full universe `Finset.univ` is `1` when `Ω` is nonempty. -/
@[simp, grind =]
theorem uniformMeasure_univ [Fintype Ω] [Nonempty Ω] :
    uniformMeasure (Finset.univ : Finset Ω) = 1 := by
  rw [uniformMeasure_def, Finset.card_univ,
    div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- The uniform measure of any subset is nonnegative. -/
theorem uniformMeasure_nonneg [Fintype Ω] (A : Finset Ω) : 0 ≤ uniformMeasure A := by
  rw [uniformMeasure_def]
  positivity

/-- The uniform measure of any subset is at most `1`. -/
theorem uniformMeasure_le_one [Fintype Ω] (A : Finset Ω) : uniformMeasure A ≤ 1 := by
  rw [uniformMeasure_def]
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    exact Nat.cast_le.mpr (Finset.card_le_univ A)

/-- For each household $x \in \Omega$, the first block
$\mathcal{P}_x = \{a \in C : x \in P_a\}$ in the proof of Lemma 2.2. -/
def pairedSetBlockP [Fintype C] (P : C → Finset Ω) (x : Ω) : Finset C := by
  classical exact Finset.univ.filter fun a : C ↦ x ∈ P a

/-- For each household $x \in \Omega$, the second block $\mathcal{Q}_x = \{a \in C : x \in Q_a\}$ in
the proof of Lemma 2.2. -/
def pairedSetBlockQ [Fintype C] (Q : C → Finset Ω) (x : Ω) : Finset C := by
  classical exact Finset.univ.filter fun a : C ↦ x ∈ Q a

/-- For each household $x \in \Omega$, the third block
$\mathcal{R}_x = C \setminus (\mathcal{P}_x \cup \mathcal{Q}_x)$ in the proof of Lemma 2.2. -/
def pairedSetBlockR [Fintype C] (P Q : C → Finset Ω) (x : Ω) : Finset C := by
  classical exact Finset.univ.filter fun a : C ↦ x ∉ P a ∧ x ∉ Q a

@[simp, grind =]
theorem mem_pairedSetBlockP [Fintype C] (P : C → Finset Ω) (x : Ω) (a : C) :
    a ∈ pairedSetBlockP P x ↔ x ∈ P a := by
  classical
  simp [pairedSetBlockP]

@[simp, grind =]
theorem mem_pairedSetBlockQ [Fintype C] (Q : C → Finset Ω) (x : Ω) (a : C) :
    a ∈ pairedSetBlockQ Q x ↔ x ∈ Q a := by
  classical
  simp [pairedSetBlockQ]

@[simp, grind =]
theorem mem_pairedSetBlockR [Fintype C] (P Q : C → Finset Ω) (x : Ω) (a : C) :
    a ∈ pairedSetBlockR P Q x ↔ x ∉ P a ∧ x ∉ Q a := by
  classical
  simp [pairedSetBlockR]

/-- Block tier for voter $v_x$ in Lemma 2.2, ordering the three blocks as
$\mathcal{P}_x \succ \mathcal{Q}_x \succ \mathcal{R}_x$ (values `2 > 1 > 0`). -/
def pairedSetTierV (P Q : C → Finset Ω) (x : Ω) (a : C) : ℤ := by
  classical exact if x ∈ P a then 2 else if x ∈ Q a then 1 else 0

/-- Block tier for voter $u_x$ in Lemma 2.2, ordering the three blocks as
$\mathcal{R}_x \succ \mathcal{P}_x \succ \mathcal{Q}_x$ (values `2 > 1 > 0`). -/
def pairedSetTierU (P Q : C → Finset Ω) (x : Ω) (a : C) : ℤ := by
  classical exact if x ∉ P a ∧ x ∉ Q a then 2 else if x ∈ P a then 1 else 0

/-- Linear preference order of household voter $v_x$, ordering blocks as
$\mathcal{P}_x \succ \mathcal{Q}_x \succ \mathcal{R}_x$ and ordering candidates within each block
according to the default linear order $\sigma$. -/
@[instance_reducible]
def pairedSetOrderV (σ : LinearOrder C) (P Q : C → Finset Ω) (x : Ω) : LinearOrder C :=
  let _ : LinearOrder C := σ
  LinearOrder.lift' (fun a : C ↦ toLex (pairedSetTierV P Q x a, a))
    (fun _ _ h ↦ (Prod.ext_iff.mp (ofLex_inj.mp h)).2)

/-- Linear preference order of household voter $u_x$, ordering blocks as
$\mathcal{R}_x \succ \mathcal{P}_x \succ \mathcal{Q}_x$ and ordering candidates within each block
according to the reverse of the default linear order $\sigma$. -/
@[instance_reducible]
def pairedSetOrderU (σ : LinearOrder C) (P Q : C → Finset Ω) (x : Ω) : LinearOrder C :=
  let _ : LinearOrder C := σ
  LinearOrder.lift' (fun a : C ↦ toLex (pairedSetTierU P Q x a, OrderDual.toDual a))
    (fun _ _ h ↦ OrderDual.toDual.injective (Prod.ext_iff.mp (ofLex_inj.mp h)).2)

/-- The paired-set election on candidates `C` and household voters `Ω × Bool`
(where `(x, false)` represents $v_x$ and `(x, true)` represents $u_x$) constructed in the proof of
Lemma 2.2 (`\label{lem:paired-sets}`, lines 213–227 of `arXiv:2608.06872v1`). -/
def pairedSetElection (σ : LinearOrder C) (P Q : C → Finset Ω) : Election C (Ω × Bool) where
  pref vf := if vf.2 = false then pairedSetOrderV σ P Q vf.1 else pairedSetOrderU σ P Q vf.1

/-- Definitional unfolding of `pairedSetElection`. -/
theorem pairedSetElection_def (σ : LinearOrder C) (P Q : C → Finset Ω) :
    pairedSetElection σ P Q =
      ⟨fun vf ↦ if vf.2 = false then pairedSetOrderV σ P Q vf.1 else pairedSetOrderU σ P Q vf.1⟩ :=
  rfl

/-- Characterization of $v_x$'s strict preference in `pairedSetElection`. -/
theorem pairedSetElection_prefers_false (σ : LinearOrder C) (P Q : C → Finset Ω) (x : Ω)
    (a b : C) :
    (pairedSetElection σ P Q).Prefers (x, false) a b ↔
      pairedSetTierV P Q x b < pairedSetTierV P Q x a ∨
        (pairedSetTierV P Q x b = pairedSetTierV P Q x a ∧ @LT.lt C σ.toLT b a) := by
  let _ : LinearOrder C := σ
  change toLex (pairedSetTierV P Q x b, b) < toLex (pairedSetTierV P Q x a, a) ↔ _
  exact Prod.Lex.lt_iff

/-- Characterization of $u_x$'s strict preference in `pairedSetElection`. -/
theorem pairedSetElection_prefers_true (σ : LinearOrder C) (P Q : C → Finset Ω) (x : Ω)
    (a b : C) :
    (pairedSetElection σ P Q).Prefers (x, true) a b ↔
      pairedSetTierU P Q x b < pairedSetTierU P Q x a ∨
        (pairedSetTierU P Q x b = pairedSetTierU P Q x a ∧ @LT.lt C σ.toLT a b) := by
  let _ : LinearOrder C := σ
  change toLex (pairedSetTierU P Q x b, OrderDual.toDual b) <
    toLex (pairedSetTierU P Q x a, OrderDual.toDual a) ↔ _
  exact Prod.Lex.lt_iff

/-- Household vote-splitting lemma (lines 225–226 of `arXiv:2608.06872v1`): for distinct candidates
`a ≠ b` and each household `x : Ω`, candidates `a` and `b` split the two votes of household `x`
unless $x \in P_a \cap Q_b$ (in which case `a` wins both votes) or $x \in P_b \cap Q_a$ (in which
case `b` wins both votes). -/
theorem pairedSetElection_household_votes [DecidableEq Ω] (σ : LinearOrder C) (P Q : C → Finset Ω)
    (hdisj : ∀ c : C, Disjoint (P c) (Q c)) {a b : C} (hne : a ≠ b) (x : Ω) :
    ((if (pairedSetElection σ P Q).Prefers (x, false) a b then (1 : ℝ) else 0) +
        (if (pairedSetElection σ P Q).Prefers (x, true) a b then (1 : ℝ) else 0)) =
      1 + (if x ∈ P a ∩ Q b then (1 : ℝ) else 0) - (if x ∈ P b ∩ Q a then (1 : ℝ) else 0) := by
  let _ : LinearOrder C := σ
  have hQa : x ∈ P a → x ∉ Q a := fun h ↦ Finset.disjoint_left.mp (hdisj a) h
  have hQb : x ∈ P b → x ∉ Q b := fun h ↦ Finset.disjoint_left.mp (hdisj b) h
  have hlt_or : b < a ∨ a < b := (lt_or_gt_of_ne hne).symm
  have hnot_both : ∀ {u v : C}, u < v → ¬ v < u := fun h ↦ lt_asymm h
  simp only [pairedSetElection_prefers_false, pairedSetElection_prefers_true,
    pairedSetTierV, pairedSetTierU, Finset.mem_inter]
  by_cases hPa : x ∈ P a
  · have hnQa : x ∉ Q a := hQa hPa
    by_cases hPb : x ∈ P b
    · have hnQb : x ∉ Q b := hQb hPb
      rcases hlt_or with hba | hab
      · have hnab : ¬ a < b := hnot_both hba
        simp [hPa, hnQa, hPb, hnQb, hba, hnab]
      · have hnba : ¬ b < a := hnot_both hab
        simp [hPa, hnQa, hPb, hnQb, hab, hnba]
    · by_cases hQb' : x ∈ Q b
      · simp [hPa, hnQa, hPb, hQb']
      · simp [hPa, hnQa, hPb, hQb']
  · by_cases hQa' : x ∈ Q a
    · by_cases hPb : x ∈ P b
      · have hnQb : x ∉ Q b := hQb hPb
        simp [hPa, hQa', hPb, hnQb]
      · by_cases hQb' : x ∈ Q b
        · rcases hlt_or with hba | hab
          · have hnab : ¬ a < b := hnot_both hba
            simp [hPa, hQa', hPb, hQb', hba, hnab]
          · have hnba : ¬ b < a := hnot_both hab
            simp [hPa, hQa', hPb, hQb', hab, hnba]
        · simp [hPa, hQa', hPb, hQb']
    · by_cases hPb : x ∈ P b
      · have hnQb : x ∉ Q b := hQb hPb
        simp [hPa, hQa', hPb, hnQb]
      · by_cases hQb' : x ∈ Q b
        · simp [hPa, hQa', hPb, hQb']
        · rcases hlt_or with hba | hab
          · have hnab : ¬ a < b := hnot_both hba
            simp [hPa, hQa', hPb, hQb', hba, hnab]
          · have hnba : ¬ b < a := hnot_both hab
            simp [hPa, hQa', hPb, hQb', hab, hnba]

private lemma sum_ite_mem_eq_card [Fintype Ω] [DecidableEq Ω] (S : Finset Ω) :
    (∑ x : Ω, if x ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- **Pairwise vote fraction in `pairedSetElection` (Lemma 2.2)**:
for any finite nonempty set $\Omega$, any default linear order $\sigma$ on $C$, and any family of
disjoint subsets $P_a, Q_a \subseteq \Omega$, the election `pairedSetElection σ P Q` on $2|\Omega|$
voters satisfies
$$\frac{1}{n}|a \succ b| = \frac{1}{2} + \frac{\mu(P_a \cap Q_b) - \mu(P_b \cap Q_a)}{2}$$
for all distinct candidates $a \ne b$. -/
theorem pairedSetElection_voteFraction [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (σ : LinearOrder C) (P Q : C → Finset Ω) (hdisj : ∀ c : C, Disjoint (P c) (Q c))
    {a b : C} (hne : a ≠ b) :
    (pairedSetElection σ P Q).voteFraction a b =
      1 / 2 + (uniformMeasure (P a ∩ Q b) - uniformMeasure (P b ∩ Q a)) / 2 := by
  have hΩ : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcardV : (Fintype.card (Ω × Bool) : ℝ) = 2 * (Fintype.card Ω : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat, mul_comm]
  have hcount :
      ((pairedSetElection σ P Q).prefCount a b : ℝ) =
        ∑ x : Ω,
          ((if (pairedSetElection σ P Q).Prefers (x, false) a b then (1 : ℝ) else 0) +
            (if (pairedSetElection σ P Q).Prefers (x, true) a b then (1 : ℝ) else 0)) := by
    rw [Election.prefCount_def, Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fintype.sum_bool (fun flag : Bool ↦
      ((if (pairedSetElection σ P Q).Prefers (x, flag) a b then 1 else 0 : ℕ) : ℝ)), add_comm]
    congr 1 <;> split_ifs <;> norm_num
  have hsum :
      ((pairedSetElection σ P Q).prefCount a b : ℝ) =
        (Fintype.card Ω : ℝ) + ((P a ∩ Q b).card : ℝ) - ((P b ∩ Q a).card : ℝ) := by
    rw [hcount]
    simp_rw [pairedSetElection_household_votes σ P Q hdisj hne]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, sum_ite_mem_eq_card (P a ∩ Q b), sum_ite_mem_eq_card (P b ∩ Q a)]
  rw [Election.voteFraction_def, hcardV, hsum, uniformMeasure_def, uniformMeasure_def]
  field_simp [hΩ]
  ring

/-- **Lemma 2.2 (`\label{lem:paired-sets}`, lines 208–211 of `arXiv:2608.06872v1`)**:
Let $\Omega$ be a finite nonempty set with uniform measure $\mu$ (`uniformMeasure`). Suppose each
candidate $a \in C$ is associated with two disjoint subsets $P_a, Q_a \subseteq \Omega$. Then there
exists an election with $2|\Omega|$ voters such that for any distinct candidates $a, b \in C$,
$$\frac{1}{n}|a \succ b| = \frac{1}{2} + \frac{\mu(P_a \cap Q_b) - \mu(P_b \cap Q_a)}{2}.$$ -/
theorem lem_paired_sets [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] (P Q : C → Finset Ω)
    (hdisj : ∀ c : C, Disjoint (P c) (Q c)) :
    ∃ E : Election C (Ω × Bool),
      Fintype.card (Ω × Bool) = 2 * Fintype.card Ω ∧
        ∀ ⦃a b : C⦄, a ≠ b →
          E.voteFraction a b =
            1 / 2 + (uniformMeasure (P a ∩ Q b) - uniformMeasure (P b ∩ Q a)) / 2 := by
  let σ : LinearOrder C := IsWellOrder.linearOrder (WellOrderingRel (α := C))
  refine ⟨pairedSetElection σ P Q, ?_, fun a b hne ↦
    pairedSetElection_voteFraction σ P Q hdisj hne⟩
  rw [Fintype.card_prod, Fintype.card_bool, mul_comm]

/-- On the Boolean hypercube $\Omega = (\iota \to \mathrm{Bool})$, the uniform probability measure
`uniformMeasure S` of a subset `S : Finset (ι → Bool)` coincides with the uniform expectation
`BooleanFunction.cubeExpect` of its `{0, 1}`-indicator function. -/
theorem uniformMeasure_boolCube_eq_cubeExpect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset (ι → Bool)) :
    uniformMeasure S = BooleanFunction.cubeExpect (fun x : ι → Bool ↦ if x ∈ S then 1 else 0) := by
  rw [uniformMeasure_def, BooleanFunction.cubeExpect_def]
  have hcard : (Fintype.card (ι → Bool) : ℝ) = (2 : ℝ) ^ Fintype.card ι := by
    rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  have hsum :
      (∑ x ∈ @Finset.univ (ι → Bool) BooleanFunction.instFintypeBoolCube,
          if x ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) := by
    have huniv :
        (@Finset.univ (ι → Bool) BooleanFunction.instFintypeBoolCube) =
          (@Finset.univ (ι → Bool) Pi.instFintype) := by
      ext x
      simp [@Finset.mem_univ _ Pi.instFintype,
        @Finset.mem_univ _ BooleanFunction.instFintypeBoolCube]
    rw [huniv]
    exact sum_ite_mem_eq_card S
  rw [hcard, hsum]

end PairedSets

end Papers.arxiv_2608_06872
