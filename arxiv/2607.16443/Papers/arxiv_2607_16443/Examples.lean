module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ratan Bahadur Thapa, Steffen Staab,
   "Causality and Minimal Supports in Recursive Datalog", arXiv:2607.16443,
   https://arxiv.org/abs/2607.16443. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16443.CompactCut
public import Papers.arxiv_2607_16443.Hardness
public import Papers.arxiv_2607_16443.Invariance
import Mathlib.Tactic.NormNum

/-!
# Verified Paper Examples and Non-Vacuity Witnesses

This module formalizes the concrete worked examples from Thapa and Staab, *Causality and Minimal
Supports in Recursive Datalog* (`arXiv:2607.16443`), together with concrete non-degenerate joint
non-vacuity witnesses for the main definitions and theorems:

* **Example 1 (`example_intro`, `main.tex:105-119`)**: the 5-edge graph database
  `e₁ = Edge(s, a), e₂ = Edge(a, t), e₃ = Edge(s, b), e₄ = Edge(b, t), e₅ = Edge(a, b)` under
  `Π_tc` and `Path(s, t)`, verifying that the minimal supports are
  `S₁ = {e₁, e₂}`, `S₂ = {e₃, e₄}`, `S₃ = {e₁, e₅, e₄}`, every edge is an actual cause, no edge is
  a counterfactual cause, `r = 2`, `R(e₁) = 1/2`, and `R(e₅) = 1/3`.
* **Example 2 (`ex:support-hypergraph-quantities`, `main.tex:426-440`)**: the abstract support
  hypergraph `S₁ = {α, β}`, `S₂ = {β, γ}`, `S₃ = {δ, ε}`, verifying `τ = 2`,
  `hypergraphResponsibility β = 1/2`, and `hypergraphResponsibility α = 1/3`.
* **Non-vacuity witnesses**: concrete valid yes- and no-instances of `Destroy(vcProg, vcGoalAtom)`
  (`witness_destroy_yes`, `witness_destroy_no`), concrete program-invariance instantiation on
  `tcRightProg` (`witness_invariance_intro`), and a concrete non-trivial layered instance
  (`witness_reachability_compact`).
-/

public section

namespace Papers.arxiv_2607_16443

/-! ### Example 1 (`example_intro`, `main.tex:105-119`) -/

/-- Edge fact `e₁ = Edge(s, a)` (`s = 0, a = 1`) of Example `example_intro`. -/
def introE1 : EdbAtom tcSig ℕ := edgeAtom 0 1

/-- Edge fact `e₂ = Edge(a, t)` (`a = 1, t = 3`) of Example `example_intro`. -/
def introE2 : EdbAtom tcSig ℕ := edgeAtom 1 3

/-- Edge fact `e₃ = Edge(s, b)` (`s = 0, b = 2`) of Example `example_intro`. -/
def introE3 : EdbAtom tcSig ℕ := edgeAtom 0 2

/-- Edge fact `e₄ = Edge(b, t)` (`b = 2, t = 3`) of Example `example_intro`. -/
def introE4 : EdbAtom tcSig ℕ := edgeAtom 2 3

/-- Edge fact `e₅ = Edge(a, b)` (`a = 1, b = 2`) of Example `example_intro`. -/
def introE5 : EdbAtom tcSig ℕ := edgeAtom 1 2

/-- All-endogenous 5-edge database of Example `example_intro` (`main.tex:106-108`). -/
def introDb : Database tcSig ℕ :=
  {introE1, introE2, introE3, introE4, introE5}

/-- Partitioned instance `(∅, {e₁, ..., e₅}, Path(s, t))` of Example `example_intro`. -/
def introInstance : PartitionedInstance tcSig ℕ where
  exog := ∅
  endog := introDb
  goal := .inr (pathAtom 0 3)
  disjoint := Finset.disjoint_empty_left _

/-- Minimal support `S₁ = {e₁, e₂}` of Example `example_intro`. -/
def introS1 : Database tcSig ℕ := {introE1, introE2}

/-- Minimal support `S₂ = {e₃, e₄}` of Example `example_intro`. -/
def introS2 : Database tcSig ℕ := {introE3, introE4}

/-- Minimal support `S₃ = {e₁, e₅, e₄}` of Example `example_intro`. -/
def introS3 : Database tcSig ℕ := {introE1, introE5, introE4}

private theorem introE_ne :
    introE1 ≠ introE2 ∧ introE1 ≠ introE3 ∧ introE1 ≠ introE4 ∧ introE1 ≠ introE5 ∧
    introE2 ≠ introE3 ∧ introE2 ≠ introE4 ∧ introE2 ≠ introE5 ∧
    introE3 ≠ introE4 ∧ introE3 ≠ introE5 ∧ introE4 ≠ introE5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro h <;> have ⟨h1, h2⟩ := edgeAtom_eq_iff.mp h <;> omega

private theorem introDb_adj_cases {S : Database tcSig ℕ} (hS : S ⊆ introDb) {u v : ℕ}
    (h : (dbDigraph S).Adj u v) :
    (u = 0 ∧ v = 1 ∧ introE1 ∈ S) ∨
    (u = 1 ∧ v = 3 ∧ introE2 ∈ S) ∨
    (u = 0 ∧ v = 2 ∧ introE3 ∈ S) ∨
    (u = 2 ∧ v = 3 ∧ introE4 ∈ S) ∨
    (u = 1 ∧ v = 2 ∧ introE5 ∈ S) := by
  have heS : edgeAtom u v ∈ S := dbDigraph_adj_iff.mp h
  have heDb : edgeAtom u v ∈ introDb := hS heS
  simp only [introDb, Finset.mem_insert, Finset.mem_singleton] at heDb
  rcases heDb with h1 | h2 | h3 | h4 | h5
  · obtain ⟨rfl, rfl⟩ := edgeAtom_eq_iff.mp h1
    exact Or.inl ⟨rfl, rfl, heS⟩
  · obtain ⟨rfl, rfl⟩ := edgeAtom_eq_iff.mp h2
    exact Or.inr (Or.inl ⟨rfl, rfl, heS⟩)
  · obtain ⟨rfl, rfl⟩ := edgeAtom_eq_iff.mp h3
    exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, heS⟩))
  · obtain ⟨rfl, rfl⟩ := edgeAtom_eq_iff.mp h4
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, heS⟩)))
  · obtain ⟨rfl, rfl⟩ := edgeAtom_eq_iff.mp h5
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, heS⟩)))

private theorem intro_no_walk_from_3 {S : Database tcSig ℕ} (hS : S ⊆ introDb) {v : ℕ} :
    ¬ Relation.TransGen (dbDigraph S).Adj 3 v := by
  intro hw
  cases hw using Relation.TransGen.head_induction_on with
  | single h =>
    rcases introDb_adj_cases hS h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> omega
  | head h _ =>
    rcases introDb_adj_cases hS h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> omega

private theorem intro_walk_2_3 {S : Database tcSig ℕ} (hS : S ⊆ introDb)
    (hw : Relation.TransGen (dbDigraph S).Adj 2 3) : introE4 ∈ S := by
  cases hw using Relation.TransGen.head_induction_on with
  | single h =>
    rcases introDb_adj_cases hS h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, h4⟩ | ⟨h0, _⟩
    · omega
    · omega
    · omega
    · exact h4
    · omega
  | head h hw' =>
    rcases introDb_adj_cases hS h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h3, _⟩ | ⟨h0, _⟩
    · omega
    · omega
    · omega
    · subst h3; exact False.elim (intro_no_walk_from_3 hS hw')
    · omega

private theorem intro_walk_1_3 {S : Database tcSig ℕ} (hS : S ⊆ introDb)
    (hw : Relation.TransGen (dbDigraph S).Adj 1 3) :
    introE2 ∈ S ∨ (introE5 ∈ S ∧ introE4 ∈ S) := by
  cases hw using Relation.TransGen.head_induction_on with
  | single h =>
    rcases introDb_adj_cases hS h with ⟨h0, _⟩ | ⟨_, _, h2⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h2, _⟩
    · omega
    · exact Or.inl h2
    · omega
    · omega
    · omega
  | head h hw' =>
    rcases introDb_adj_cases hS h with ⟨h0, _⟩ | ⟨_, h3, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h2, h5⟩
    · omega
    · subst h3; exact False.elim (intro_no_walk_from_3 hS hw')
    · omega
    · omega
    · subst h2; exact Or.inr ⟨h5, intro_walk_2_3 hS hw'⟩

private theorem intro_entails_iff {S : Database tcSig ℕ} (hS : S ⊆ introDb) :
    Entails (tcProg ℕ) (introInstance.exog ∪ S) introInstance.goal ↔
      introS1 ⊆ S ∨ introS2 ⊆ S ∨ introS3 ⊆ S := by
  change Entails (tcProg ℕ) (∅ ∪ S) (.inr (pathAtom 0 3)) ↔ _
  rw [Finset.empty_union, tcProg_entails_path_iff]
  constructor
  · intro hw
    cases hw using Relation.TransGen.head_induction_on with
    | single h =>
      rcases introDb_adj_cases hS h with ⟨_, h1, _⟩ | ⟨h0, _⟩ | ⟨_, h2, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;>
        omega
    | head h hw' =>
      rcases introDb_adj_cases hS h with ⟨_, h1, hE1⟩ | ⟨h0, _⟩ | ⟨_, h2, hE3⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
      · subst h1
        rcases intro_walk_1_3 hS hw' with hE2 | ⟨hE5, hE4⟩
        · left
          intro x hx
          simp only [introS1, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · right; right
          intro x hx
          simp only [introS3, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
      · omega
      · subst h2
        have hE4 := intro_walk_2_3 hS hw'
        right; left
        intro x hx
        simp only [introS2, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · omega
      · omega
  · rintro (h1 | h2 | h3)
    · exact Relation.TransGen.head (b := 1)
        (dbDigraph_adj_iff.mpr (h1 (by simp [introS1, introE1])))
        (Relation.TransGen.single (dbDigraph_adj_iff.mpr (h1 (by simp [introS1, introE2]))))
    · exact Relation.TransGen.head (b := 2)
        (dbDigraph_adj_iff.mpr (h2 (by simp [introS2, introE3])))
        (Relation.TransGen.single (dbDigraph_adj_iff.mpr (h2 (by simp [introS2, introE4]))))
    · exact Relation.TransGen.head (b := 1)
        (dbDigraph_adj_iff.mpr (h3 (by simp [introS3, introE1])))
        (Relation.TransGen.head (b := 2)
          (dbDigraph_adj_iff.mpr (h3 (by simp [introS3, introE5])))
          (Relation.TransGen.single (dbDigraph_adj_iff.mpr (h3 (by simp [introS3, introE4])))))

private theorem introS_sub_db :
    introS1 ⊆ introDb ∧ introS2 ⊆ introDb ∧ introS3 ⊆ introDb := by
  refine ⟨?_, ?_, ?_⟩ <;> intro x hx
  · simp only [introS1, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [introDb]
  · simp only [introS2, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [introDb]
  · simp only [introS3, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [introDb]

private theorem introS_incomparable :
    ¬ introS2 ⊆ introS1 ∧ ¬ introS3 ⊆ introS1 ∧
    ¬ introS1 ⊆ introS2 ∧ ¬ introS3 ⊆ introS2 ∧
    ¬ introS1 ⊆ introS3 ∧ ¬ introS2 ⊆ introS3 := by
  obtain ⟨h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩ := introE_ne
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have := h (by simp [introS2] : introE3 ∈ introS2)
    simp only [introS1, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h' | h'
    · exact h13 h'.symm
    · exact h23 h'.symm
  · intro h
    have := h (by simp [introS3] : introE5 ∈ introS3)
    simp only [introS1, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h' | h'
    · exact h15 h'.symm
    · exact h25 h'.symm
  · intro h
    have := h (by simp [introS1] : introE1 ∈ introS1)
    simp only [introS2, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h' | h'
    · exact h13 h'
    · exact h14 h'
  · intro h
    have := h (by simp [introS3] : introE1 ∈ introS3)
    simp only [introS2, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h' | h'
    · exact h13 h'
    · exact h14 h'
  · intro h
    have := h (by simp [introS1] : introE2 ∈ introS1)
    simp only [introS3, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h' | h' | h'
    · exact h12 h'.symm
    · exact h25 h'
    · exact h24 h'
  · intro h
    have := h (by simp [introS2] : introE3 ∈ introS2)
    simp only [introS3, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h' | h' | h'
    · exact h13 h'.symm
    · exact h35 h'
    · exact h34 h'

/-- The minimal endogenous supports of Example `example_intro` are exactly
`S₁ = {e₁, e₂}`, `S₂ = {e₃, e₄}`, and `S₃ = {e₁, e₅, e₄}` (`main.tex:109-112`). -/
theorem intro_minimalSupports :
    minimalSupports (tcProg ℕ) introInstance = {introS1, introS2, introS3} := by
  obtain ⟨hS1db, hS2db, hS3db⟩ := introS_sub_db
  obtain ⟨h21, h31, h12, h32, h13, h23⟩ := introS_incomparable
  ext S
  rw [mem_minimalSupports_iff (P := tcProg ℕ) (I := introInstance),
    isMinimalSupport_iff (P := tcProg ℕ) (I := introInstance)]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hSsub, hEnt⟩, hMin⟩
    have hDisj := (intro_entails_iff hSsub).mp hEnt
    rcases hDisj with h1 | h2 | h3
    · left
      by_contra hne
      exact hMin introS1 (Finset.ssubset_iff_subset_ne.mpr ⟨h1, Ne.symm hne⟩)
        ((intro_entails_iff hS1db).mpr (Or.inl (Finset.Subset.refl _)))
    · right; left
      by_contra hne
      exact hMin introS2 (Finset.ssubset_iff_subset_ne.mpr ⟨h2, Ne.symm hne⟩)
        ((intro_entails_iff hS2db).mpr (Or.inr (Or.inl (Finset.Subset.refl _))))
    · right; right
      by_contra hne
      exact hMin introS3 (Finset.ssubset_iff_subset_ne.mpr ⟨h3, Ne.symm hne⟩)
        ((intro_entails_iff hS3db).mpr (Or.inr (Or.inr (Finset.Subset.refl _))))
  · rintro (rfl | rfl | rfl)
    · refine ⟨⟨hS1db, (intro_entails_iff hS1db).mpr (Or.inl (Finset.Subset.refl _))⟩,
        fun S' hss hEnt' => ?_⟩
      rcases (intro_entails_iff (hss.subset.trans hS1db)).mp hEnt' with h1 | h2 | h3
      · exact hss.not_subset h1
      · exact h21 (h2.trans hss.subset)
      · exact h31 (h3.trans hss.subset)
    · refine ⟨⟨hS2db, (intro_entails_iff hS2db).mpr (Or.inr (Or.inl (Finset.Subset.refl _)))⟩,
        fun S' hss hEnt' => ?_⟩
      rcases (intro_entails_iff (hss.subset.trans hS2db)).mp hEnt' with h1 | h2 | h3
      · exact h12 (h1.trans hss.subset)
      · exact hss.not_subset h2
      · exact h32 (h3.trans hss.subset)
    · refine ⟨⟨hS3db, (intro_entails_iff hS3db).mpr (Or.inr (Or.inr (Finset.Subset.refl _)))⟩,
        fun S' hss hEnt' => ?_⟩
      rcases (intro_entails_iff (hss.subset.trans hS3db)).mp hEnt' with h1 | h2 | h3
      · exact h13 (h1.trans hss.subset)
      · exact h23 (h2.trans hss.subset)
      · exact hss.not_subset h3

/-- **Example 1 (`example_intro`, `main.tex:105-119`)**:
1. `minimalSupports (tcProg ℕ) introInstance = {S₁, S₂, S₃}`.
2. Every edge `e ∈ {e₁, ..., e₅}` is an actual cause, and no edge is a counterfactual cause.
3. The robustness radius is `2`.
4. `responsibility e₁ = 1 / 2` and `responsibility e₅ = 1 / 3`. -/
theorem example_intro :
    minimalSupports (tcProg ℕ) introInstance = {introS1, introS2, introS3} ∧
    (∀ e ∈ introDb, IsActualCause (tcProg ℕ) introInstance e) ∧
    (∀ e ∈ introDb, ¬ IsCounterfactualCause (tcProg ℕ) introInstance e) ∧
    robustnessRadius (tcProg ℕ) introInstance = 2 ∧
    responsibility (tcProg ℕ) introInstance introE1 = 1 / 2 ∧
    responsibility (tcProg ℕ) introInstance introE5 = 1 / 3 := by
  obtain ⟨h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩ := introE_ne
  have hAct : ∀ e ∈ introDb, IsActualCause (tcProg ℕ) introInstance e := by
    intro e he
    rw [isActualCause_iff_exists_mem_minimalSupports (show e ∈ introInstance.endog from he),
      intro_minimalSupports]
    simp only [introDb, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact ⟨introS1, by simp, by simp [introS1]⟩
    · exact ⟨introS1, by simp, by simp [introS1]⟩
    · exact ⟨introS2, by simp, by simp [introS2]⟩
    · exact ⟨introS2, by simp, by simp [introS2]⟩
    · exact ⟨introS3, by simp, by simp [introS3]⟩
  have hNoCf : ∀ e ∈ introDb, ¬ IsCounterfactualCause (tcProg ℕ) introInstance e := by
    intro e he hcf
    rw [isCounterfactualCause_iff_forall_mem_minimalSupports (show e ∈ introInstance.endog from he),
      intro_minimalSupports] at hcf
    have h1 := hcf introS1 (by simp)
    have h2 := hcf introS2 (by simp)
    simp only [introS1, introS2, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h
    · exact h13 h
    · exact h14 h
    · exact h23 h
    · exact h24 h
  have hRob : robustnessRadius (tcProg ℕ) introInstance = 2 := by
    apply le_antisymm
    · let Δ : Database tcSig ℕ := {introE1, introE4}
      have hDest : IsDestroyingDeletion (tcProg ℕ) introInstance Δ := by
        rw [isDestroyingDeletion_iff_isTransversal (P := tcProg ℕ) (I := introInstance),
          isTransversal_iff, intro_minimalSupports]
        refine ⟨?_, fun S hS => ?_⟩
        · intro x hx
          simp only [Δ, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [introInstance, introDb]
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hS
          rcases hS with rfl | rfl | rfl
          · exact ⟨introE1, Finset.mem_inter.mpr ⟨by simp [Δ], by simp [introS1]⟩⟩
          · exact ⟨introE4, Finset.mem_inter.mpr ⟨by simp [Δ], by simp [introS2]⟩⟩
          · exact ⟨introE1, Finset.mem_inter.mpr ⟨by simp [Δ], by simp [introS3]⟩⟩
      have hcard : Δ.card = 2 := Finset.card_pair h14
      exact (robustnessRadius_le_card hDest).trans (by rw [hcard]; rfl)
    · rw [le_robustnessRadius_iff (P := tcProg ℕ) (I := introInstance)]
      intro Δ hΔ
      rw [isDestroyingDeletion_iff_isTransversal (P := tcProg ℕ) (I := introInstance),
        isTransversal_iff, intro_minimalSupports] at hΔ
      obtain ⟨a, ha⟩ := hΔ.2 introS1 (by simp)
      obtain ⟨b, hb⟩ := hΔ.2 introS2 (by simp)
      rw [Finset.mem_inter] at ha hb
      have hab : a ≠ b := by
        intro heq
        subst heq
        have ha2 := ha.2
        have hb2 := hb.2
        simp only [introS1, introS2, Finset.mem_insert, Finset.mem_singleton] at ha2 hb2
        rcases ha2 with rfl | rfl <;> rcases hb2 with h | h
        · exact h13 h
        · exact h14 h
        · exact h23 h
        · exact h24 h
      have hpair : ({a, b} : Database tcSig ℕ) ⊆ Δ := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ha.1
        · exact hb.1
      have hle : 2 ≤ Δ.card := by
        calc 2 = ({a, b} : Database tcSig ℕ).card := (Finset.card_pair hab).symm
          _ ≤ Δ.card := Finset.card_le_card hpair
      exact ENat.natCast_le_natCast.mpr hle
  have hResp1 : responsibility (tcProg ℕ) introInstance introE1 = 1 / 2 := by
    have he1 : introE1 ∈ introInstance.endog := by simp [introInstance, introDb]
    have hact1 : IsActualCause (tcProg ℕ) introInstance introE1 := hAct introE1 he1
    have hmin1 : minContingencySizeENat (tcProg ℕ) introInstance introE1 = 1 := by
      apply le_antisymm
      · have hcont : IsContingency (tcProg ℕ) introInstance introE1 {introE3} := by
          rw [isContingency_iff_exists_supportTransversal he1]
          refine ⟨introS1, ?_, isTransversal_iff.mpr ⟨?_, ?_⟩⟩
          · rw [mem_supportsWith_iff (P := tcProg ℕ) (I := introInstance), intro_minimalSupports]
            exact ⟨by simp, by simp [introS1]⟩
          · intro x hx
            rw [Finset.mem_singleton] at hx
            subst hx
            refine Finset.mem_sdiff.mpr ⟨by simp [introInstance, introDb], fun hmem => ?_⟩
            simp only [introS1, Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h
            · exact h13 h.symm
            · exact h23 h.symm
          · intro S hS
            rw [mem_supportsWithout_iff (P := tcProg ℕ) (I := introInstance),
              intro_minimalSupports] at hS
            simp only [Finset.mem_insert, Finset.mem_singleton] at hS
            rcases hS.1 with rfl | rfl | rfl
            · exact False.elim (hS.2 (by simp [introS1]))
            · exact ⟨introE3, Finset.mem_inter.mpr ⟨by simp, by simp [introS2]⟩⟩
            · exact False.elim (hS.2 (by simp [introS3]))
        exact (minContingencySizeENat_le_card hcont).trans (by simp)
      · rw [le_minContingencySizeENat_iff (P := tcProg ℕ) (I := introInstance)]
        intro Γ hΓ
        have hne : Γ ≠ ∅ := by
          intro hempty
          subst hempty
          apply hNoCf introE1 he1
          rw [isCounterfactualCause_iff (P := tcProg ℕ) (I := introInstance)]
          refine ⟨he1, ?_⟩
          simpa using ((isContingency_iff (P := tcProg ℕ) (I := introInstance)).mp hΓ).2.2.2
        exact ENat.natCast_le_natCast.mpr
          (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne))
    have hminNat : minContingencySize (tcProg ℕ) introInstance introE1 = 1 := by
      apply Nat.cast_injective (R := ℕ∞)
      rw [coe_minContingencySize hact1, hmin1]
      rfl
    rw [responsibility_of_isActualCause hact1, hminNat]
    norm_num
  have hResp5 : responsibility (tcProg ℕ) introInstance introE5 = 1 / 3 := by
    have he5 : introE5 ∈ introInstance.endog := by simp [introInstance, introDb]
    have hact5 : IsActualCause (tcProg ℕ) introInstance introE5 := hAct introE5 he5
    have hmin5 : minContingencySizeENat (tcProg ℕ) introInstance introE5 = 2 := by
      apply le_antisymm
      · have hcont : IsContingency (tcProg ℕ) introInstance introE5 {introE2, introE3} := by
          rw [isContingency_iff_exists_supportTransversal he5]
          refine ⟨introS3, ?_, isTransversal_iff.mpr ⟨?_, ?_⟩⟩
          · rw [mem_supportsWith_iff (P := tcProg ℕ) (I := introInstance), intro_minimalSupports]
            exact ⟨by simp, by simp [introS3]⟩
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · refine Finset.mem_sdiff.mpr ⟨by simp [introInstance, introDb], fun hmem => ?_⟩
              simp only [introS3, Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with h | h | h
              · exact h12 h.symm
              · exact h25 h
              · exact h24 h
            · refine Finset.mem_sdiff.mpr ⟨by simp [introInstance, introDb], fun hmem => ?_⟩
              simp only [introS3, Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with h | h | h
              · exact h13 h.symm
              · exact h35 h
              · exact h34 h
          · intro S hS
            rw [mem_supportsWithout_iff (P := tcProg ℕ) (I := introInstance),
              intro_minimalSupports] at hS
            simp only [Finset.mem_insert, Finset.mem_singleton] at hS
            rcases hS.1 with rfl | rfl | rfl
            · exact ⟨introE2, Finset.mem_inter.mpr ⟨by simp, by simp [introS1]⟩⟩
            · exact ⟨introE3, Finset.mem_inter.mpr ⟨by simp, by simp [introS2]⟩⟩
            · exact False.elim (hS.2 (by simp [introS3]))
        have hcard : ({introE2, introE3} : Database tcSig ℕ).card = 2 := Finset.card_pair h23
        exact (minContingencySizeENat_le_card hcont).trans (by rw [hcard]; rfl)
      · rw [le_minContingencySizeENat_iff (P := tcProg ℕ) (I := introInstance)]
        intro Γ hΓ
        obtain ⟨Spos, hSpos, hT⟩ :=
          (isContingency_iff_exists_supportTransversal he5).mp hΓ
        obtain ⟨hΓsub, hHit⟩ := isTransversal_iff.mp hT
        rw [mem_supportsWith_iff (P := tcProg ℕ) (I := introInstance),
          intro_minimalSupports] at hSpos
        have hSpos_eq : Spos = introS3 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hSpos
          rcases hSpos.1 with rfl | rfl | rfl
          · exfalso
            have := hSpos.2
            simp only [introS1, Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with h | h
            · exact h15 h.symm
            · exact h25 h.symm
          · exfalso
            have := hSpos.2
            simp only [introS2, Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with h | h
            · exact h35 h.symm
            · exact h45 h.symm
          · rfl
        subst hSpos_eq
        have hS1neg : introS1 ∈ supportsWithout (tcProg ℕ) introInstance introE5 := by
          rw [mem_supportsWithout_iff (P := tcProg ℕ) (I := introInstance), intro_minimalSupports]
          refine ⟨by simp, fun hmem => ?_⟩
          simp only [introS1, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h
          · exact h15 h.symm
          · exact h25 h.symm
        have hS2neg : introS2 ∈ supportsWithout (tcProg ℕ) introInstance introE5 := by
          rw [mem_supportsWithout_iff (P := tcProg ℕ) (I := introInstance), intro_minimalSupports]
          refine ⟨by simp, fun hmem => ?_⟩
          simp only [introS2, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h
          · exact h35 h.symm
          · exact h45 h.symm
        obtain ⟨a, ha⟩ := hHit introS1 hS1neg
        obtain ⟨b, hb⟩ := hHit introS2 hS2neg
        rw [Finset.mem_inter] at ha hb
        have ha2 : a = introE2 := by
          have haS := ha.2
          simp only [introS1, Finset.mem_insert, Finset.mem_singleton] at haS
          rcases haS with rfl | rfl
          · exact False.elim ((Finset.mem_sdiff.mp (hΓsub ha.1)).2 (by simp [introS3]))
          · rfl
        have hb3 : b = introE3 := by
          have hbS := hb.2
          simp only [introS2, Finset.mem_insert, Finset.mem_singleton] at hbS
          rcases hbS with rfl | rfl
          · rfl
          · exact False.elim ((Finset.mem_sdiff.mp (hΓsub hb.1)).2 (by simp [introS3]))
        subst ha2
        subst hb3
        have hpair : ({introE2, introE3} : Database tcSig ℕ) ⊆ Γ := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact ha.1
          · exact hb.1
        have hle : 2 ≤ Γ.card := by
          calc 2 = ({introE2, introE3} : Database tcSig ℕ).card := (Finset.card_pair h23).symm
            _ ≤ Γ.card := Finset.card_le_card hpair
        exact ENat.natCast_le_natCast.mpr hle
    have hminNat : minContingencySize (tcProg ℕ) introInstance introE5 = 2 := by
      apply Nat.cast_injective (R := ℕ∞)
      rw [coe_minContingencySize hact5, hmin5]
      rfl
    rw [responsibility_of_isActualCause hact5, hminNat]
    norm_num
  exact ⟨intro_minimalSupports, hAct, hNoCf, hRob, hResp1, hResp5⟩

/-! ### Example 2 (`ex:support-hypergraph-quantities`, `main.tex:426-440`) -/

/-- The support family `S₁ = {α, β}`, `S₂ = {β, γ}`, `S₃ = {δ, ε}` of Example
`ex:support-hypergraph-quantities` (`main.tex:426-440`), over `Fin 5` (`0=α, ..., 4=ε`). -/
def ex2Supports : Finset (Finset (Fin 5)) :=
  {{0, 1}, {1, 2}, {3, 4}}

/-- **Example 2 (`ex:support-hypergraph-quantities`, `main.tex:426-440`)**:
for `S₁ = {α, β}`, `S₂ = {β, γ}`, `S₃ = {δ, ε}`, the minimum transversal size is `2`,
`hypergraphResponsibility β = 1 / 2`, and `hypergraphResponsibility α = 1 / 3`. -/
theorem example_support_hypergraph_quantities :
    transversalNumber (Finset.univ : Finset (Fin 5)) ex2Supports = 2 ∧
    hypergraphResponsibility (Finset.univ : Finset (Fin 5)) ex2Supports 1 = 1 / 2 ∧
    hypergraphResponsibility (Finset.univ : Finset (Fin 5)) ex2Supports 0 = 1 / 3 := by
  have hτ : transversalNumber (Finset.univ : Finset (Fin 5)) ex2Supports = 2 := by
    apply le_antisymm
    · have hT : IsTransversal (Finset.univ : Finset (Fin 5)) ex2Supports {1, 3} := by
        rw [isTransversal_iff]
        refine ⟨Finset.subset_univ _, fun S hS => ?_⟩
        simp only [ex2Supports, Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl | rfl
        · exact ⟨1, by decide⟩
        · exact ⟨1, by decide⟩
        · exact ⟨3, by decide⟩
      have hcard : ({1, 3} : Finset (Fin 5)).card = 2 := by decide
      exact (transversalNumber_le_card hT).trans (by rw [hcard]; rfl)
    · rw [le_transversalNumber_iff]
      intro T hT
      rw [isTransversal_iff] at hT
      obtain ⟨a, ha⟩ := hT.2 {0, 1} (by decide)
      obtain ⟨b, hb⟩ := hT.2 {3, 4} (by decide)
      rw [Finset.mem_inter] at ha hb
      have hab : a ≠ b := by
        intro heq
        subst heq
        have ha2 := ha.2
        have hb2 := hb.2
        fin_cases a <;> simp at ha2 hb2
      have hle : 2 ≤ T.card := by
        calc 2 = ({a, b} : Finset (Fin 5)).card := (Finset.card_pair hab).symm
          _ ≤ T.card := Finset.card_le_card (by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact ha.1
            · exact hb.1)
      exact ENat.natCast_le_natCast.mpr hle
  have hβ : hypergraphResponsibility (Finset.univ : Finset (Fin 5)) ex2Supports 1 = 1 / 2 := by
    have hne : (ex2Supports.filter ((1 : Fin 5) ∈ ·)).Nonempty := ⟨{0, 1}, by decide⟩
    have hmin : hypergraphMinContingency (Finset.univ : Finset (Fin 5)) ex2Supports 1 = 1 := by
      apply le_antisymm
      · have hS01 : ({0, 1} : Finset (Fin 5)) ∈ ex2Supports.filter ((1 : Fin 5) ∈ ·) := by decide
        refine (hypergraphMinContingency_le_transversalNumber hS01).trans ?_
        have hT : IsTransversal ((Finset.univ : Finset (Fin 5)) \ {0, 1})
            (ex2Supports.filter ((1 : Fin 5) ∉ ·)) {3} := by
          rw [isTransversal_iff]
          refine ⟨by decide, fun S hS => ?_⟩
          have hS' : S = {3, 4} := by
            simp only [ex2Supports, Finset.mem_filter, Finset.mem_insert,
              Finset.mem_singleton] at hS
            rcases hS.1 with rfl | rfl | rfl
            · exact False.elim (hS.2 (by decide))
            · exact False.elim (hS.2 (by decide))
            · rfl
          subst hS'
          exact ⟨3, by decide⟩
        exact (transversalNumber_le_card hT).trans (by simp)
      · rw [le_hypergraphMinContingency_iff]
        intro Spos _
        rw [le_transversalNumber_iff]
        intro T hT
        rw [isTransversal_iff] at hT
        obtain ⟨x, hx⟩ := hT.2 {3, 4} (by decide)
        rw [Finset.mem_inter] at hx
        exact ENat.natCast_le_natCast.mpr (Finset.card_pos.mpr ⟨x, hx.1⟩)
    rw [hypergraphResponsibility_of_nonempty hne, hmin]
    norm_num
  have hα : hypergraphResponsibility (Finset.univ : Finset (Fin 5)) ex2Supports 0 = 1 / 3 := by
    have hne : (ex2Supports.filter ((0 : Fin 5) ∈ ·)).Nonempty := ⟨{0, 1}, by decide⟩
    have hmin : hypergraphMinContingency (Finset.univ : Finset (Fin 5)) ex2Supports 0 = 2 := by
      apply le_antisymm
      · have hS01 : ({0, 1} : Finset (Fin 5)) ∈ ex2Supports.filter ((0 : Fin 5) ∈ ·) := by decide
        refine (hypergraphMinContingency_le_transversalNumber hS01).trans ?_
        have hT : IsTransversal ((Finset.univ : Finset (Fin 5)) \ {0, 1})
            (ex2Supports.filter ((0 : Fin 5) ∉ ·)) {2, 3} := by
          rw [isTransversal_iff]
          refine ⟨by decide, fun S hS => ?_⟩
          simp only [ex2Supports, Finset.mem_filter, Finset.mem_insert,
            Finset.mem_singleton] at hS
          rcases hS.1 with rfl | rfl | rfl
          · exact False.elim (hS.2 (by decide))
          · exact ⟨2, by decide⟩
          · exact ⟨3, by decide⟩
        have hcard : ({2, 3} : Finset (Fin 5)).card = 2 := by decide
        exact (transversalNumber_le_card hT).trans (by rw [hcard]; rfl)
      · rw [le_hypergraphMinContingency_iff]
        intro Spos hSpos
        have hSpos_eq : Spos = {0, 1} := by
          simp only [ex2Supports, Finset.mem_filter, Finset.mem_insert,
            Finset.mem_singleton] at hSpos
          rcases hSpos.1 with rfl | rfl | rfl
          · rfl
          · exact False.elim (by revert hSpos; decide)
          · exact False.elim (by revert hSpos; decide)
        subst hSpos_eq
        rw [le_transversalNumber_iff]
        intro T hT
        rw [isTransversal_iff] at hT
        obtain ⟨a, ha⟩ := hT.2 {1, 2} (by decide)
        obtain ⟨b, hb⟩ := hT.2 {3, 4} (by decide)
        rw [Finset.mem_inter] at ha hb
        have hab : a ≠ b := by
          intro heq
          subst heq
          have ha2 := ha.2
          have hb2 := hb.2
          fin_cases a <;> simp at ha2 hb2
        have hle : 2 ≤ T.card := by
          calc 2 = ({a, b} : Finset (Fin 5)).card := (Finset.card_pair hab).symm
            _ ≤ T.card := Finset.card_le_card (by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact ha.1
              · exact hb.1)
        exact ENat.natCast_le_natCast.mpr hle
    rw [hypergraphResponsibility_of_nonempty hne, hmin]
    norm_num
  exact ⟨hτ, hβ, hα⟩

/-! ### Concrete Non-Vacuity Witnesses -/

/-- Non-vacuity witness for `Destroy(vcProg, vcGoalAtom)`: a concrete valid yes-instance produced
by `vcToDestroy` on the single-edge graph `K₂` with budget `1`. -/
theorem witness_destroy_yes :
    vcToDestroy ⟨⟨[0, 1], [(0, 1)]⟩, 1⟩ ∈ (destroyPromiseProblem vcProg vcGoalAtom).yes := by
  refine vcToDestroy_mapsTo_yes ?_
  rw [Cslib.Complexity.mem_VertexCover_iff]
  refine ⟨{0}, by simp, fun u hu v hv hadj => ?_, by simp⟩
  rw [Cslib.Complexity.Graph.toSimpleGraph_adj] at hadj
  rcases hadj with ⟨_, h | h⟩ <;> simp at h <;> simp [h]

/-- Non-vacuity witness for `Destroy(vcProg, vcGoalAtom)`: a concrete valid no-instance with
budget `0`. -/
theorem witness_destroy_no :
    ({ exog := [vcRelAtom 0 1], endog := [vcPredAtom 0, vcPredAtom 1], k := 0 } :
      DestroyInput vcSig ℕ) ∈ (destroyPromiseProblem vcProg vcGoalAtom).no := by
  rw [mem_destroyPromiseProblem_no_iff (P := vcProg) (A₀ := vcGoalAtom),
    DestroyInput.isValid_iff (P := vcProg) (A₀ := vcGoalAtom),
    DestroyInput.hasDestroyingDeletion_iff (P := vcProg) (A₀ := vcGoalAtom)]
  refine ⟨⟨Finset.disjoint_left.mpr fun a ha hb => ?_,
    vcProg_entails_goal_iff.mpr ⟨0, 1, ?_, ?_, ?_⟩⟩, ?_⟩
  · simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at ha hb
    subst ha
    rcases hb with h | h
    · exact vcRelAtom_ne_vcPredAtom 0 1 0 h
    · exact vcRelAtom_ne_vcPredAtom 0 1 1 h
  · exact Finset.mem_union_left _ (by simp)
  · exact Finset.mem_union_right _ (by simp)
  · exact Finset.mem_union_right _ (by simp)
  · rintro ⟨Δ, _, hΔcard, hnot⟩
    dsimp only at hΔcard hnot
    have hΔ : Δ = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hΔcard)
    subst hΔ
    apply hnot
    refine vcProg_entails_goal_iff.mpr ⟨0, 1, ?_, ?_, ?_⟩
    · exact Finset.mem_union_left _ (by simp)
    · exact Finset.mem_union_right _ (by simp)
    · exact Finset.mem_union_right _ (by simp)

/-- Non-vacuity witness for Theorem `thm:program-invariance` and Corollary `cor:support-invariance`:
the right-recursive transitive-closure program `tcRightProg` yields the exact same minimal supports
and robustness radius on `introInstance`. -/
theorem witness_invariance_intro :
    minimalSupports (tcRightProg ℕ) introInstance = {introS1, introS2, introS3} ∧
    robustnessRadius (tcRightProg ℕ) introInstance = 2 := by
  have hEq : FixedGoalEquiv (tcProg ℕ) (tcRightProg ℕ) introInstance.goal :=
    tc_left_right_fixedGoalEquiv (Const := ℕ) 0 3
  have hSupp : minimalSupports (tcProg ℕ) introInstance =
      minimalSupports (tcRightProg ℕ) introInstance :=
    (thm_program_invariance (I := introInstance) hEq).1
  have hRob : robustnessRadius (tcProg ℕ) introInstance =
      robustnessRadius (tcRightProg ℕ) introInstance :=
    (cor_support_invariance hSupp).2.2.2
  rw [← hSupp, ← hRob]
  exact ⟨intro_minimalSupports, example_intro.2.2.2.1⟩

/-- Non-vacuity witness for Corollary `cor:compact`: on the `3`-layer diamond graph `G₃`,
`|D₃| = 12`, `|S| = 8`, `layeredReachInstance 3` is valid, and `reachRobustness = 2`. -/
theorem witness_reachability_compact :
    (layeredReachInstance 3).IsValid ∧
    (layeredReachInstance 3).reachRobustness = 2 ∧
    (layeredInstance 3).endog.card = 12 ∧
    (minimalSupports (tcProg ℕ) (layeredInstance 3)).card = 8 ∧
    robustnessRadius (tcProg ℕ) (layeredInstance 3) = 2 := by
  obtain ⟨hD, hS, _, _⟩ := layered_minimalSupports_exact (r := 3) (by omega)
  exact ⟨layeredReachInstance_isValid 3, layeredReachInstance_reachRobustness (by omega),
    by simpa using hD, by simpa using hS, layeredInstance_robustnessRadius (by omega)⟩

end Papers.arxiv_2607_16443
