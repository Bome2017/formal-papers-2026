module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Namachivayam, "Topological
   Semantics for Common Inductive Knowledge", arXiv:2602.06927 (v3),
   https://arxiv.org/abs/2602.06927v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06927.Semantics

import Mathlib.Tactic.FinCases

/-!
# Alice and Bob Inductive Knowledge Example (`Diagram.png`, `arXiv:2602.06927v3`)

This module formalizes the two-agent, three-world `Diagram.png` example and its arbitrary
switching-tolerance generalization from Section 4 (`example.tex:572–582`) of Siddharth
Namachivayam, *Topological Semantics for Common Inductive Knowledge* (`arXiv:2602.06927v3`),
under standard Lean axioms.

It verifies that:
1. At $n_a = n_b = 1$, $P = \{w_1, w_3\}$ is the unique witness giving Bob reason to believe $P$,
   yet $\mathbf{B}_{a@W}(P) = \{w_3\}$, $\mathbf{B}_{b@W}(\mathbf{B}_{a@W}(P)) = \emptyset$, and
   Lewisian common inductive knowledge $\mathbf{L}(P) = \emptyset$.
2. At $n_a = 2, n_b = 1$, $\mathbf{B}_{a@W}(P) = \mathbf{B}_{b@W}(P) = \Omega$,
   $W \cap \mathbf{G}_W(P) = P$, and $\mathbf{L}(P) = P$.
3. For all positive switching tolerances $n_a, n_b > 0$, $\mathbf{C}(P) = P$.
4. On the $(N + 2)$-world tail-basis generalization ($N \ge 1$), Lewisian common inductive
   knowledge shifts from $\emptyset$ for $1 \le n_a \le N$ to $P$ for $n_a \ge N + 1$, whereas
   $\mathbf{C}(P) = P$ for all $n_a, n_b \ge 1$.

## Main declarations

- `Papers.arxiv_2602_06927.aliceBasis`, `Papers.arxiv_2602_06927.bobBasis`: the evidence bases
  from `Diagram.png`.
- `Papers.arxiv_2602_06927.aliceBobFrame`, `Papers.arxiv_2602_06927.aliceBobTarget`:
  two-agent inductive frame and target proposition $P = \{w_1, w_3\}$.
- `Papers.arxiv_2602_06927.aliceBob_diagram_example`,
  `Papers.arxiv_2602_06927.aliceBob_diagram_example_lewisCIKOp`: verification of all claims in
  `example.tex:572–582` including $\mathbf{B}_{b@P}(P) = \Omega$ and $\mathbf{L}(P)$ at
  $(n_a, n_b) \in \{(1, 1), (2, 1)\}$.
- `Papers.arxiv_2602_06927.genAliceBasis`, `Papers.arxiv_2602_06927.genBobBasis`,
  `Papers.arxiv_2602_06927.genAliceBobFrame`, `Papers.arxiv_2602_06927.genAliceBobTarget`,
  `Papers.arxiv_2602_06927.aliceBob_arbitrary_tolerance_shift`: $(N + 2)$-world generalization
  establishing the arbitrary-tolerance Lewisian shift (`example.tex:581`).
-/

public section

namespace Papers.arxiv_2602_06927

open Set TopologicalSpace PaperLib

/-! ### Alice & Bob Example from `Diagram.png` (`example.tex:572–582`) -/

private def aliceSets : Set (Set (Fin 3)) :=
  {({2} : Set (Fin 3)), {1, 2}, Set.univ}

private def bobSets : Set (Set (Fin 3)) :=
  {({1} : Set (Fin 3)), Set.univ}

/-- Alice's information basis from `Diagram.png`: $\{\{w_3\}, \{w_2, w_3\}, \{w_1, w_2, w_3\}\}$
(identifying `0 ↦ w₁`, `1 ↦ w₂`, `2 ↦ w₃`). -/
def aliceBasis : InfoBasis (Fin 3) where
  sets := aliceSets
  nonempty_of_mem E hE := by
    rcases hE with rfl | rfl | rfl
    · exact ⟨2, mem_singleton 2⟩
    · exact ⟨1, by simp⟩
    · exact ⟨0, mem_univ 0⟩
  cover w := ⟨Set.univ, Or.inr (Or.inr rfl), mem_univ w⟩
  inter_subset w E₁ h₁ E₂ h₂ hw₁ hw₂ := by
    rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl
    · exact ⟨{2}, Or.inl rfl, hw₁, subset_inter Subset.rfl Subset.rfl⟩
    · exact ⟨{2}, Or.inl rfl, hw₁, subset_inter Subset.rfl (by intro x hx; simp_all)⟩
    · exact ⟨{2}, Or.inl rfl, hw₁, subset_inter Subset.rfl (subset_univ _)⟩
    · exact ⟨{2}, Or.inl rfl, hw₂, subset_inter (by intro x hx; simp_all) Subset.rfl⟩
    · exact ⟨{1, 2}, Or.inr (Or.inl rfl), hw₁, subset_inter Subset.rfl Subset.rfl⟩
    · exact ⟨{1, 2}, Or.inr (Or.inl rfl), hw₁, subset_inter Subset.rfl (subset_univ _)⟩
    · exact ⟨{2}, Or.inl rfl, hw₂, subset_inter (subset_univ _) Subset.rfl⟩
    · exact ⟨{1, 2}, Or.inr (Or.inl rfl), hw₂, subset_inter (subset_univ _) Subset.rfl⟩
    · exact ⟨Set.univ, Or.inr (Or.inr rfl), hw₁, subset_inter Subset.rfl Subset.rfl⟩

/-- Bob's information basis from `Diagram.png`: $\{\{w_2\}, \{w_1, w_2, w_3\}\}$. -/
def bobBasis : InfoBasis (Fin 3) where
  sets := bobSets
  nonempty_of_mem E hE := by
    rcases hE with rfl | rfl
    · exact ⟨1, mem_singleton 1⟩
    · exact ⟨0, mem_univ 0⟩
  cover w := ⟨Set.univ, Or.inr rfl, mem_univ w⟩
  inter_subset w E₁ h₁ E₂ h₂ hw₁ hw₂ := by
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · exact ⟨{1}, Or.inl rfl, hw₁, subset_inter Subset.rfl Subset.rfl⟩
    · exact ⟨{1}, Or.inl rfl, hw₁, subset_inter Subset.rfl (subset_univ _)⟩
    · exact ⟨{1}, Or.inl rfl, hw₂, subset_inter (subset_univ _) Subset.rfl⟩
    · exact ⟨Set.univ, Or.inr rfl, hw₁, subset_inter Subset.rfl Subset.rfl⟩

/-- Two-agent frame for Alice (`false`) and Bob (`true`) from `Diagram.png` with tolerances
`nA` and `nB`. -/
def aliceBobFrame (nA nB : ℕ) : InductiveFrame (Fin 3) Bool where
  nonempty := ⟨0⟩
  basis := fun b ↦ if b then bobBasis else aliceBasis
  tolerance := fun b ↦ if b then nB else nA

/-- Target proposition $P = \{w_1, w_3\}$ from `example.tex:572`. -/
def aliceBobTarget : Set (Fin 3) := {0, 2}

private lemma aliceBasis_isOpen_iff (S : Set (Fin 3)) :
    @IsOpen (Fin 3) aliceBasis.topology S ↔
      S = ∅ ∨ S = {2} ∨ S = {1, 2} ∨ S = Set.univ := by
  rw [aliceBasis.isOpen_iff]
  constructor
  · intro h
    by_cases h0 : (0 : Fin 3) ∈ S
    · obtain ⟨E, hE0, hES⟩ := h 0 h0
      rcases (aliceBasis.mem_setsAt_iff 0 E).mp hE0 with ⟨rfl | rfl | rfl, h0E⟩
      · exact absurd h0E (by decide)
      · exact absurd h0E (by decide)
      · exact Or.inr (Or.inr (Or.inr (eq_univ_of_univ_subset hES)))
    · by_cases h1 : (1 : Fin 3) ∈ S
      · obtain ⟨E, hE1, hES⟩ := h 1 h1
        rcases (aliceBasis.mem_setsAt_iff 1 E).mp hE1 with ⟨rfl | rfl | rfl, h1E⟩
        · exact absurd h1E (by decide)
        · exact Or.inr (Or.inr (Or.inl (by
            ext x; fin_cases x
            · simp [h0]
            · simp [h1]
            · have : (2 : Fin 3) ∈ S := hES (by simp)
              simp [this])))
        · exact absurd (hES (mem_univ 0)) h0
      · by_cases h2 : (2 : Fin 3) ∈ S
        · exact Or.inr (Or.inl (by ext x; fin_cases x <;> simp [h0, h1, h2]))
        · exact Or.inl (by ext x; fin_cases x <;> simp [h0, h1, h2])
  · rintro (rfl | rfl | rfl | rfl) w hw
    · exact absurd hw (notMem_empty w)
    · exact ⟨{2}, (aliceBasis.mem_setsAt_iff w {2}).mpr ⟨Or.inl rfl, hw⟩, Subset.rfl⟩
    · exact ⟨{1, 2}, (aliceBasis.mem_setsAt_iff w {1, 2}).mpr ⟨Or.inr (Or.inl rfl), hw⟩,
        Subset.rfl⟩
    · exact ⟨Set.univ, (aliceBasis.mem_setsAt_iff w Set.univ).mpr
        ⟨Or.inr (Or.inr rfl), mem_univ w⟩, Subset.rfl⟩

private lemma bobBasis_isOpen_iff (S : Set (Fin 3)) :
    @IsOpen (Fin 3) bobBasis.topology S ↔ S = ∅ ∨ S = {1} ∨ S = Set.univ := by
  rw [bobBasis.isOpen_iff]
  constructor
  · intro h
    by_cases h02 : (0 : Fin 3) ∈ S ∨ (2 : Fin 3) ∈ S
    · rcases h02 with h0 | h2
      · obtain ⟨E, hE, hES⟩ := h 0 h0
        rcases (bobBasis.mem_setsAt_iff 0 E).mp hE with ⟨rfl | rfl, hmem⟩
        · exact absurd hmem (by decide)
        · exact Or.inr (Or.inr (eq_univ_of_univ_subset hES))
      · obtain ⟨E, hE, hES⟩ := h 2 h2
        rcases (bobBasis.mem_setsAt_iff 2 E).mp hE with ⟨rfl | rfl, hmem⟩
        · exact absurd hmem (by decide)
        · exact Or.inr (Or.inr (eq_univ_of_univ_subset hES))
    · push Not at h02
      by_cases h1 : (1 : Fin 3) ∈ S
      · exact Or.inr (Or.inl (by ext x; fin_cases x <;> simp [h02.1, h1, h02.2]))
      · exact Or.inl (by ext x; fin_cases x <;> simp [h02.1, h1, h02.2])
  · rintro (rfl | rfl | rfl) w hw
    · exact absurd hw (notMem_empty w)
    · exact ⟨{1}, (bobBasis.mem_setsAt_iff w {1}).mpr ⟨Or.inl rfl, hw⟩, Subset.rfl⟩
    · exact ⟨Set.univ, (bobBasis.mem_setsAt_iff w Set.univ).mpr ⟨Or.inr rfl, mem_univ w⟩,
        Subset.rfl⟩

private lemma aliceBob_givesReasonYes_bob_univ :
    GivesReasonYes bobBasis 1 aliceBobTarget Set.univ := by
  let t : TopologicalSpace (↥(Set.univ : Set (Fin 3))) :=
    @instTopologicalSpaceSubtype (Fin 3) (· ∈ Set.univ) bobBasis.topology
  rw [givesReasonYes_iff]
  have h1c : @Topology.IsDiffClosed _ t 1
      (((↑) : ↥(Set.univ : Set (Fin 3)) → Fin 3) ⁻¹' aliceBobTarget) := by
    rw [@Topology.isDiffClosed_one_iff _ t, ← @isOpen_compl_iff _ _ t]
    refine (@isOpen_induced_iff (↥(Set.univ : Set (Fin 3))) (Fin 3)
      bobBasis.topology _ Subtype.val).mpr
      ⟨{1}, (bobBasis_isOpen_iff {1}).mpr (Or.inr (Or.inl rfl)), ?_⟩
    ext ⟨x, _⟩
    fin_cases x <;> simp [aliceBobTarget]
  have h0no : ¬ @Topology.IsDiffOpen _ t 0
      (((↑) : ↥(Set.univ : Set (Fin 3)) → Fin 3) ⁻¹' aliceBobTarget) := by
    rw [@Topology.isDiffOpen_zero_iff _ t]
    intro heq
    have hmem : (⟨0, mem_univ 0⟩ : ↥(Set.univ : Set (Fin 3))) ∈
        ((↑) : ↥(Set.univ : Set (Fin 3)) → Fin 3) ⁻¹' aliceBobTarget := by
      simp [aliceBobTarget]
    rw [heq] at hmem
    exact hmem
  exact ⟨1, le_rfl, h1c, Or.inr h0no⟩

private lemma aliceBob_not_isOpen_subtype_alice {E : Set (Fin 3)}
    (h1E : (1 : Fin 3) ∈ E) (h2E : (2 : Fin 3) ∈ E) :
    ¬ @IsOpen (↥E) (@instTopologicalSpaceSubtype (Fin 3) (· ∈ E) aliceBasis.topology)
        (((↑) : E → Fin 3) ⁻¹' ({1} : Set (Fin 3))) := by
  intro hopen
  rcases (@isOpen_induced_iff E (Fin 3) aliceBasis.topology _ Subtype.val).mp hopen with
    ⟨U, hU_open, hU_eq⟩
  have h1U : (1 : Fin 3) ∈ U := by
    have : (⟨1, h1E⟩ : E) ∈ ((↑) : E → Fin 3) ⁻¹' U := hU_eq ▸ rfl
    exact this
  have h2nU : (2 : Fin 3) ∉ U := by
    intro h2U
    have : (⟨2, h2E⟩ : E) ∈ ((↑) : E → Fin 3) ⁻¹' ({1} : Set (Fin 3)) := hU_eq ▸ h2U
    simp at this
  rw [aliceBasis_isOpen_iff] at hU_open
  rcases hU_open with rfl | rfl | rfl | rfl
  · exact h1U
  · simp at h1U
  · exact h2nU (by simp)
  · exact h2nU (mem_univ 2)

private lemma aliceBob_not_givesReasonYes_alice_one (E : Set (Fin 3)) (hE : E ∈ aliceBasis.sets)
    (h1E : (1 : Fin 3) ∈ E) : ¬ GivesReasonYes aliceBasis 1 aliceBobTarget E := by
  let t : TopologicalSpace E := @instTopologicalSpaceSubtype (Fin 3) (· ∈ E) aliceBasis.topology
  rw [givesReasonYes_iff]
  rintro ⟨k, hk, hclosed, _⟩
  have hclosed' : @Topology.IsDiffClosed E t k (((↑) : E → Fin 3) ⁻¹' aliceBobTarget) := hclosed
  have h2E : (2 : Fin 3) ∈ E := by
    rcases hE with rfl | rfl | rfl
    · exact absurd h1E (by decide)
    · simp
    · exact mem_univ 2
  have hk_cases : k = 0 ∨ k = 1 := by omega
  rcases hk_cases with rfl | rfl
  · rw [@Topology.isDiffClosed_zero_iff _ t] at hclosed'
    have hmem : (⟨1, h1E⟩ : E) ∈ ((↑) : E → Fin 3) ⁻¹' aliceBobTarget := hclosed' ▸ mem_univ _
    simp [aliceBobTarget] at hmem
  · rw [@Topology.isDiffClosed_one_iff _ t, ← @isOpen_compl_iff _ _ t] at hclosed'
    have hpre_eq : (((↑) : E → Fin 3) ⁻¹' aliceBobTarget)ᶜ =
        (((↑) : E → Fin 3) ⁻¹' ({1} : Set (Fin 3))) := by
      ext ⟨x, _⟩
      fin_cases x <;> simp [aliceBobTarget]
    rw [hpre_eq] at hclosed'
    exact aliceBob_not_isOpen_subtype_alice h1E h2E hclosed'

private lemma bob_not_isDiffClosed_singleton_zero_or_two (p : Fin 3) (hp : p = 0 ∨ p = 2) :
    ¬ @Topology.IsDiffClosed (↥(Set.univ : Set (Fin 3)))
        (@instTopologicalSpaceSubtype (Fin 3) (· ∈ Set.univ) bobBasis.topology)
        1 (((↑) : ↥(Set.univ : Set (Fin 3)) → Fin 3) ⁻¹' ({p} : Set (Fin 3))) := by
  let t : TopologicalSpace (↥(Set.univ : Set (Fin 3))) :=
    @instTopologicalSpaceSubtype (Fin 3) (· ∈ Set.univ) bobBasis.topology
  intro h1c
  have h1c' : @Topology.IsDiffClosed _ t 1 (((↑) : _ → Fin 3) ⁻¹' ({p} : Set (Fin 3))) := h1c
  rw [@Topology.isDiffClosed_one_iff _ t, ← @isOpen_compl_iff _ _ t] at h1c'
  rcases (@isOpen_induced_iff (↥(Set.univ : Set (Fin 3))) (Fin 3)
      bobBasis.topology _ Subtype.val).mp h1c' with
    ⟨U, hU_open, hU_eq⟩
  have h1U : (1 : Fin 3) ∈ U := by
    have : (⟨1, mem_univ 1⟩ : ↥(Set.univ : Set (Fin 3))) ∈ ((↑) : _ → Fin 3) ⁻¹' U := by
      rw [hU_eq]
      rcases hp with rfl | rfl <;> simp
    exact this
  have hpnU : p ∉ U := by
    intro hpU
    have : (⟨p, mem_univ p⟩ : ↥(Set.univ : Set (Fin 3))) ∈
        (((↑) : _ → Fin 3) ⁻¹' ({p} : Set (Fin 3)))ᶜ := hU_eq ▸ hpU
    simp at this
  have hotherU : (if p = 0 then (2 : Fin 3) else 0) ∈ U := by
    have : (⟨if p = 0 then (2 : Fin 3) else 0, mem_univ _⟩ : ↥(Set.univ : Set (Fin 3))) ∈
        ((↑) : _ → Fin 3) ⁻¹' U := by
      rw [hU_eq]
      rcases hp with rfl | rfl <;> simp
    exact this
  rw [bobBasis_isOpen_iff] at hU_open
  rcases hU_open with rfl | rfl | rfl
  · exact h1U
  · rcases hp with rfl | rfl <;> simp at hotherU
  · exact hpnU (mem_univ p)

/-- Alice/Bob `Diagram.png` separation (`example.tex:572–582`):
1. At $n_a = n_b = 1$, `aliceBobTarget` is the unique witness Bob has as reason to believe
   `aliceBobTarget`, yet $\mathbf{B}_{a@W}(P) = \{w_3\}$, $\mathbf{B}_{b@W}(\mathbf{B}_{a@W}(P)) =
   \emptyset$, and $\mathbf{L}(P) = \emptyset$ under Lewis's account.
2. At $n_a = 2, n_b = 1$, $\mathbf{B}_{a@W}(P) = \mathbf{B}_{b@W}(P) = \Omega$ and
   $W \cap \mathbf{G}_W(P) = P$.
3. For all $n_a, n_b > 0$, $\mathbf{C}(P) = P$. -/
theorem aliceBob_diagram_example :
    (∀ W : Set (Fin 3), ((aliceBobFrame 1 1).hasReasonOp true W aliceBobTarget).Nonempty →
      W = aliceBobTarget) ∧
    (aliceBobFrame 1 1).hasReasonOp false aliceBobTarget aliceBobTarget = {2} ∧
    (aliceBobFrame 1 1).hasReasonOp true aliceBobTarget
      ((aliceBobFrame 1 1).hasReasonOp false aliceBobTarget aliceBobTarget) = ∅ ∧
    (aliceBobFrame 1 1).generatesCIKOp aliceBobTarget aliceBobTarget = ∅ ∧
    (∀ W : Set (Fin 3), W ∩ (aliceBobFrame 1 1).generatesCIKOp W aliceBobTarget = ∅) ∧
    (aliceBobFrame 2 1).hasReasonOp false aliceBobTarget aliceBobTarget = Set.univ ∧
    (aliceBobFrame 2 1).hasReasonOp true aliceBobTarget aliceBobTarget = Set.univ ∧
    (aliceBobFrame 2 1).generatesCIKOp aliceBobTarget aliceBobTarget = Set.univ ∧
    aliceBobTarget ∩ (aliceBobFrame 2 1).generatesCIKOp aliceBobTarget aliceBobTarget =
      aliceBobTarget ∧
    (∀ nA nB : ℕ, 0 < nA → 0 < nB → (aliceBobFrame nA nB).cikOp aliceBobTarget =
      aliceBobTarget) := by
  have hBob_unique : ∀ W : Set (Fin 3),
      ((aliceBobFrame 1 1).hasReasonOp true W aliceBobTarget).Nonempty → W = aliceBobTarget := by
    rintro W ⟨w, hw⟩
    obtain ⟨hwR, hwI⟩ := (InductiveFrame.mem_hasReasonOp_iff _ _ _ _ _).mp hw
    obtain ⟨E, hEw, hYes⟩ := (InductiveFrame.mem_reasonOp_iff _ _ _ _).mp hwR
    have hE_parts := (bobBasis.mem_setsAt_iff w E).mp hEw
    have hW_sub : W ∩ E ⊆ aliceBobTarget :=
      (InductiveFrame.mem_indicatesOp_iff _ _ _ _ _).mp hwI E hEw hYes
    have hne : (W ∩ E).Nonempty := givesReasonYes_inter_nonempty 1 hE_parts.1 hYes
    rcases hE_parts.1 with rfl | rfl
    · obtain ⟨x, hxW, hx1⟩ := hne
      have hx1' : x = 1 := mem_singleton_iff.mp hx1
      subst hx1'
      have : (1 : Fin 3) ∈ aliceBobTarget := hW_sub ⟨hxW, mem_singleton 1⟩
      simp [aliceBobTarget] at this
    · have hWsub : W ⊆ aliceBobTarget := by simpa using hW_sub
      have hW_ne : W.Nonempty := by simpa using hne
      have h1nW : (1 : Fin 3) ∉ W := fun h ↦ by
        have := hWsub h
        simp [aliceBobTarget] at this
      have h02 : W = {0} ∨ W = {2} ∨ W = aliceBobTarget := by
        by_cases h0 : (0 : Fin 3) ∈ W <;> by_cases h2 : (2 : Fin 3) ∈ W
        · refine Or.inr (Or.inr ?_)
          ext x; fin_cases x <;> simp [h0, h1nW, h2, aliceBobTarget]
        · refine Or.inl ?_
          ext x; fin_cases x <;> simp [h0, h1nW, h2]
        · refine Or.inr (Or.inl ?_)
          ext x; fin_cases x <;> simp [h0, h1nW, h2]
        · exfalso
          obtain ⟨x, hx⟩ := hW_ne
          fin_cases x
          · exact h0 hx
          · exact h1nW hx
          · exact h2 hx
      let tB : TopologicalSpace (↥(Set.univ : Set (Fin 3))) :=
        @instTopologicalSpaceSubtype (Fin 3) (· ∈ Set.univ) bobBasis.topology
      rcases h02 with rfl | rfl | rfl
      · exfalso
        rcases (givesReasonYes_iff _ _ _ _).mp hYes with ⟨k, hk, hclosed, _⟩
        exact bob_not_isDiffClosed_singleton_zero_or_two 0 (Or.inl rfl)
          (@Topology.IsDiffClosed.mono _ tB _ _ hk _ hclosed)
      · exfalso
        rcases (givesReasonYes_iff _ _ _ _).mp hYes with ⟨k, hk, hclosed, _⟩
        exact bob_not_isDiffClosed_singleton_zero_or_two 2 (Or.inr rfl)
          (@Topology.IsDiffClosed.mono _ tB _ _ hk _ hclosed)
      · rfl
  have hAlice1 :
      (aliceBobFrame 1 1).hasReasonOp false aliceBobTarget aliceBobTarget = {2} := by
    ext w
    rw [InductiveFrame.mem_hasReasonOp_iff, InductiveFrame.mem_reasonOp_iff,
      InductiveFrame.mem_indicatesOp_iff]
    constructor
    · rintro ⟨⟨E, hEw, hYes⟩, _⟩
      have hE_parts := (aliceBasis.mem_setsAt_iff w E).mp hEw
      rcases hE_parts.1 with rfl | rfl | rfl
      · exact hE_parts.2
      · exact absurd hYes (aliceBob_not_givesReasonYes_alice_one {1, 2} (Or.inr (Or.inl rfl))
          (by simp))
      · exact absurd hYes (aliceBob_not_givesReasonYes_alice_one Set.univ (Or.inr (Or.inr rfl))
          (mem_univ 1))
    · intro hw2
      have hw_eq : w = 2 := mem_singleton_iff.mp hw2
      subst hw_eq
      refine ⟨⟨{2}, (aliceBasis.mem_setsAt_iff 2 {2}).mpr ⟨Or.inl rfl, mem_singleton 2⟩, ?_⟩, ?_⟩
      · exact givesReasonYes_of_subset aliceBasis 1 (by intro x hx; simp [aliceBobTarget, hx])
      · exact fun _ _ _ ↦ inter_subset_left
  have hBob_next :
      (aliceBobFrame 1 1).hasReasonOp true aliceBobTarget
        ((aliceBobFrame 1 1).hasReasonOp false aliceBobTarget aliceBobTarget) = ∅ := by
    rw [hAlice1]
    ext w
    simp only [InductiveFrame.mem_hasReasonOp_iff, InductiveFrame.mem_indicatesOp_iff,
      mem_empty_iff_false, iff_false, not_and, not_forall]
    intro _
    refine ⟨Set.univ, (bobBasis.mem_setsAt_iff w Set.univ).mpr ⟨Or.inr rfl, mem_univ w⟩,
      aliceBob_givesReasonYes_bob_univ, ?_⟩
    intro hsub
    have h0 : (0 : Fin 3) ∈ ({2} : Set (Fin 3)) := hsub ⟨by simp [aliceBobTarget], mem_univ 0⟩
    simp at h0
  have hGen1 : (aliceBobFrame 1 1).generatesCIKOp aliceBobTarget aliceBobTarget = ∅ := by
    ext w
    rw [InductiveFrame.mem_generatesCIKOp_iff]
    simp only [mem_empty_iff_false, iff_false, not_forall]
    refine ⟨1, ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_one,
      InductiveFrame.mem_everyoneHasReasonStep_iff]
    intro hall
    have hb := hall true
    have hstep_sub :
        (aliceBobFrame 1 1).everyoneHasReasonStep aliceBobTarget aliceBobTarget ⊆
          (aliceBobFrame 1 1).hasReasonOp false aliceBobTarget aliceBobTarget := by
      rw [InductiveFrame.everyoneHasReasonStep_def]
      exact iInter_subset _ false
    have hb' := (aliceBobFrame 1 1).hasReasonOp_mono true aliceBobTarget hstep_sub hb
    rw [hBob_next] at hb'
    exact hb'
  have hLewis1 :
      ∀ W : Set (Fin 3), W ∩ (aliceBobFrame 1 1).generatesCIKOp W aliceBobTarget = ∅ := by
    intro W
    by_contra hne
    obtain ⟨w, _, hwG⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hW_step1 : w ∈ (aliceBobFrame 1 1).hasReasonOp true W aliceBobTarget := by
      have h1 := (InductiveFrame.mem_generatesCIKOp_iff _ _ _ _).mp hwG 0
      rw [Function.iterate_one, InductiveFrame.mem_everyoneHasReasonStep_iff] at h1
      exact h1 true
    obtain rfl := hBob_unique W ⟨w, hW_step1⟩
    rw [hGen1] at hwG
    exact hwG
  have hAlice2 :
      (aliceBobFrame 2 1).hasReasonOp false aliceBobTarget aliceBobTarget = Set.univ := by
    ext w
    simp only [InductiveFrame.mem_hasReasonOp_iff, InductiveFrame.mem_reasonOp_iff,
      InductiveFrame.mem_indicatesOp_iff, mem_univ, iff_true]
    refine ⟨⟨Set.univ, (aliceBasis.mem_setsAt_iff w Set.univ).mpr
      ⟨Or.inr (Or.inr rfl), mem_univ w⟩, ?_⟩, fun _ _ _ ↦ inter_subset_left⟩
    let t : TopologicalSpace (↥(Set.univ : Set (Fin 3))) :=
      @instTopologicalSpaceSubtype (Fin 3) (· ∈ Set.univ) aliceBasis.topology
    rw [givesReasonYes_iff]
    have h2c : @Topology.IsDiffClosed _ t 2
        (((↑) : ↥(Set.univ : Set (Fin 3)) → Fin 3) ⁻¹' aliceBobTarget) := by
      rw [@Topology.isDiffClosed_iff _ t, @Topology.isDiffOpen_two_iff_isLocallyClosed _ t]
      refine ⟨((↑) : _ → Fin 3) ⁻¹' {1, 2}, (((↑) : _ → Fin 3) ⁻¹' {2})ᶜ, ?_, ?_, ?_⟩
      · exact (@isOpen_induced_iff (↥(Set.univ : Set (Fin 3))) (Fin 3)
          aliceBasis.topology _ Subtype.val).mpr
          ⟨{1, 2}, (aliceBasis_isOpen_iff {1, 2}).mpr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
      · rw [@isClosed_compl_iff _ t]
        exact (@isOpen_induced_iff (↥(Set.univ : Set (Fin 3))) (Fin 3)
          aliceBasis.topology _ Subtype.val).mpr
          ⟨{2}, (aliceBasis_isOpen_iff {2}).mpr (Or.inr (Or.inl rfl)), rfl⟩
      · ext ⟨x, _⟩
        fin_cases x <;> simp [aliceBobTarget]
    have h1no : ¬ @Topology.IsDiffOpen _ t 1
        (((↑) : ↥(Set.univ : Set (Fin 3)) → Fin 3) ⁻¹' aliceBobTarget) := by
      rw [@Topology.isDiffOpen_one_iff _ t]
      intro hopen
      rcases (@isOpen_induced_iff (↥(Set.univ : Set (Fin 3))) (Fin 3)
          aliceBasis.topology _ Subtype.val).mp hopen with
        ⟨U, hU_open, hU_eq⟩
      have h0U : (0 : Fin 3) ∈ U := by
        have : (⟨0, mem_univ 0⟩ : ↥(Set.univ : Set (Fin 3))) ∈ ((↑) : _ → Fin 3) ⁻¹' U :=
          hU_eq ▸ (by simp [aliceBobTarget])
        exact this
      have h1nU : (1 : Fin 3) ∉ U := by
        intro h1U
        have : (⟨1, mem_univ 1⟩ : ↥(Set.univ : Set (Fin 3))) ∈
            ((↑) : _ → Fin 3) ⁻¹' aliceBobTarget := hU_eq ▸ h1U
        simp [aliceBobTarget] at this
      rw [aliceBasis_isOpen_iff] at hU_open
      rcases hU_open with rfl | rfl | rfl | rfl
      · exact h0U
      · simp at h0U
      · simp at h0U
      · exact h1nU (mem_univ 1)
    exact ⟨2, le_rfl, h2c, Or.inr h1no⟩
  have hBob2 :
      (aliceBobFrame 2 1).hasReasonOp true aliceBobTarget aliceBobTarget = Set.univ := by
    ext w
    simp only [InductiveFrame.mem_hasReasonOp_iff, InductiveFrame.mem_reasonOp_iff,
      InductiveFrame.mem_indicatesOp_iff, mem_univ, iff_true]
    exact ⟨⟨Set.univ, (bobBasis.mem_setsAt_iff w Set.univ).mpr ⟨Or.inr rfl, mem_univ w⟩,
      aliceBob_givesReasonYes_bob_univ⟩, fun _ _ _ ↦ inter_subset_left⟩
  have hGen2 : (aliceBobFrame 2 1).generatesCIKOp aliceBobTarget aliceBobTarget = Set.univ := by
    have huniv : ∀ n : ℕ,
        ((aliceBobFrame 2 1).everyoneHasReasonStep aliceBobTarget)^[n + 1] aliceBobTarget =
          Set.univ := by
      intro n
      induction n with
      | zero =>
        rw [Function.iterate_one, InductiveFrame.everyoneHasReasonStep_def]
        ext x
        simp only [mem_iInter, mem_univ, iff_true]
        intro b
        cases b <;> simp [hAlice2, hBob2]
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, InductiveFrame.everyoneHasReasonStep_def]
        ext x
        simp only [mem_iInter, mem_univ, iff_true]
        intro b
        cases b with
        | false =>
          refine (InductiveFrame.mem_hasReasonOp_iff _ _ _ _ _).mpr ⟨?_, by simp⟩
          have hx : x ∈ (aliceBobFrame 2 1).hasReasonOp false aliceBobTarget aliceBobTarget :=
            hAlice2.symm ▸ mem_univ x
          exact (InductiveFrame.hasReasonOp_subset_reasonOp _ _ _ _) hx
        | true =>
          refine (InductiveFrame.mem_hasReasonOp_iff _ _ _ _ _).mpr ⟨?_, by simp⟩
          have hx : x ∈ (aliceBobFrame 2 1).hasReasonOp true aliceBobTarget aliceBobTarget :=
            hBob2.symm ▸ mem_univ x
          exact (InductiveFrame.hasReasonOp_subset_reasonOp _ _ _ _) hx
    rw [eq_univ_iff_forall]
    intro w
    rw [InductiveFrame.mem_generatesCIKOp_iff]
    intro k
    rw [huniv k]
    exact mem_univ w
  have hCIK : ∀ nA nB : ℕ, 0 < nA → 0 < nB →
      (aliceBobFrame nA nB).cikOp aliceBobTarget = aliceBobTarget := by
    intro nA nB hnA hnB
    refine Subset.antisymm ?_ ?_
    · rw [InductiveFrame.cikOp_eq_interior]
      exact @interior_subset (Fin 3) ((aliceBobFrame nA nB).cikTopology) aliceBobTarget
    · refine (aliceBobFrame nA nB).le_cikOp ?_
      refine subset_inter Subset.rfl (subset_iInter fun b ↦ ?_)
      cases b with
      | false =>
        rw [InductiveFrame.someTrueReasonOp_eq_sUnion_isDiffOpen_two _ false hnA]
        let tA : TopologicalSpace (Fin 3) := aliceBasis.topology
        have hW1 : @Topology.IsDiffOpen (Fin 3) tA 2 ({0} : Set (Fin 3)) := by
          rw [@Topology.isDiffOpen_two_iff_isLocallyClosed _ tA]
          refine ⟨Set.univ, {0}, @isOpen_univ _ tA, ?_, by simp⟩
          rw [← @isOpen_compl_iff _ _ tA]
          exact (aliceBasis_isOpen_iff ({0}ᶜ)).mpr (Or.inr (Or.inr (Or.inl (by
            ext x; fin_cases x <;> simp))))
        have hW2 : @Topology.IsDiffOpen (Fin 3) tA 2 ({2} : Set (Fin 3)) :=
          ((@Topology.isDiffOpen_one_iff _ tA _).mpr
            ((aliceBasis_isOpen_iff {2}).mpr (Or.inr (Or.inl rfl)))).mono (by decide)
        intro w hw
        rcases show w = 0 ∨ w = 2 by fin_cases w <;> simp [aliceBobTarget] at hw ⊢ with
          rfl | rfl
        · exact mem_sUnion.mpr ⟨{0}, ⟨hW1, by intro x hx; subst hx; simp [aliceBobTarget]⟩,
            mem_singleton 0⟩
        · exact mem_sUnion.mpr ⟨{2}, ⟨hW2, by intro x hx; subst hx; simp [aliceBobTarget]⟩,
            mem_singleton 2⟩
      | true =>
        rw [InductiveFrame.someTrueReasonOp_eq_sUnion_isDiffOpen_two _ true hnB]
        let tB : TopologicalSpace (Fin 3) := bobBasis.topology
        have hBob2Open : @Topology.IsDiffOpen (Fin 3) tB 2 aliceBobTarget := by
          rw [@Topology.isDiffOpen_two_iff_isLocallyClosed _ tB]
          refine ⟨Set.univ, aliceBobTarget, @isOpen_univ _ tB, ?_, by simp⟩
          rw [← @isOpen_compl_iff _ _ tB]
          exact (bobBasis_isOpen_iff aliceBobTargetᶜ).mpr (Or.inr (Or.inl (by
            ext x; fin_cases x <;> simp [aliceBobTarget])))
        exact subset_sUnion_of_mem ⟨hBob2Open, Subset.rfl⟩
  refine ⟨hBob_unique, hAlice1, hBob_next, hGen1, hLewis1, hAlice2, hBob2, hGen2, ?_, hCIK⟩
  rw [hGen2, inter_univ]

/-- Lewisian common inductive knowledge $\mathbf{L}(P)$ and $\mathbf{B}_{b@P}(P) = \Omega$ in the
`Diagram.png` example (`example.tex:581`): at $n_a = n_b = 1$, $\mathbf{B}_{b@P}(P) = \Omega$ and
$\mathbf{L}(P) = \emptyset$; at $n_a = 2, n_b = 1$, $\mathbf{L}(P) = P$. -/
theorem aliceBob_diagram_example_lewisCIKOp :
    (aliceBobFrame 1 1).hasReasonOp true aliceBobTarget aliceBobTarget = Set.univ ∧
    {w : Fin 3 | ∃ W : Set (Fin 3),
      w ∈ W ∩ (aliceBobFrame 1 1).generatesCIKOp W aliceBobTarget} = ∅ ∧
    {w : Fin 3 | ∃ W : Set (Fin 3),
      w ∈ W ∩ (aliceBobFrame 2 1).generatesCIKOp W aliceBobTarget} = aliceBobTarget := by
  refine ⟨?_, ?_, ?_⟩
  · ext w
    simp only [InductiveFrame.mem_hasReasonOp_iff, InductiveFrame.mem_reasonOp_iff,
      InductiveFrame.mem_indicatesOp_iff, mem_univ, iff_true]
    exact ⟨⟨Set.univ, (bobBasis.mem_setsAt_iff w Set.univ).mpr ⟨Or.inr rfl, mem_univ w⟩,
      aliceBob_givesReasonYes_bob_univ⟩, fun _ _ _ ↦ inter_subset_left⟩
  · ext w
    simp [aliceBob_diagram_example.2.2.2.2.1]
  · ext w
    simp only [mem_ofPred_eq, mem_inter_iff]
    constructor
    · rintro ⟨W, hwW, hwG⟩
      have h0 := (InductiveFrame.mem_generatesCIKOp_iff _ _ _ _).mp hwG 0
      rw [Function.iterate_one, InductiveFrame.mem_everyoneHasReasonStep_iff] at h0
      refine (aliceBobFrame 2 1).someTrueReasonOp_subset true aliceBobTarget ?_
      rw [InductiveFrame.mem_someTrueReasonOp_iff]
      exact ⟨W, hwW, h0 true⟩
    · intro hwP
      have hG := aliceBob_diagram_example.2.2.2.2.2.2.2.2.1
      have hw : w ∈ aliceBobTarget ∩
          (aliceBobFrame 2 1).generatesCIKOp aliceBobTarget aliceBobTarget := by
        rwa [hG]
      exact ⟨aliceBobTarget, hw⟩

/-! ### Arbitrary-Switching-Tolerance Generalization (`example.tex:581`) -/

private def genAliceTail (N : ℕ) (k : Fin (N + 2)) : Set (Fin (N + 2)) :=
  {j : Fin (N + 2) | k ≤ j}

private def genAliceSets (N : ℕ) : Set (Set (Fin (N + 2))) :=
  Set.range (genAliceTail N)

/-- Generalized Alice information basis on $N + 2$ worlds $\{w_0, \dots, w_{N+1}\}$ consisting of
all upper tails $\{j \mid k \le j\}$ (`example.tex:581`). -/
def genAliceBasis (N : ℕ) : InfoBasis (Fin (N + 2)) where
  sets := genAliceSets N
  nonempty_of_mem := by
    rintro E ⟨k, rfl⟩
    exact ⟨k, show k ≤ k from le_rfl⟩
  cover w := ⟨genAliceTail N 0, ⟨0, rfl⟩, Fin.zero_le w⟩
  inter_subset := by
    rintro w _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hw₁ hw₂
    refine ⟨genAliceTail N (max k₁ k₂), ⟨max k₁ k₂, rfl⟩,
      show max k₁ k₂ ≤ w from max_le hw₁ hw₂, ?_⟩
    intro j hj
    exact ⟨show k₁ ≤ j from le_of_max_le_left hj, show k₂ ≤ j from le_of_max_le_right hj⟩

/-- Definitional characterization of the evidence collection of `genAliceBasis N`. -/
theorem genAliceBasis_sets_def (N : ℕ) :
    (genAliceBasis N).sets = Set.range (fun k : Fin (N + 2) ↦ {j : Fin (N + 2) | k ≤ j}) := by
  rfl

/-- Target proposition $P_N = \{j : \mathrm{Fin}(N + 2) \mid \mathrm{Even}(j)\}$ of alternating
even-indexed worlds (`example.tex:581`). -/
def genAliceBobTarget (N : ℕ) : Set (Fin (N + 2)) :=
  {j : Fin (N + 2) | Even j.val}

/-- Definitional equality for `genAliceBobTarget`. -/
theorem genAliceBobTarget_def (N : ℕ) :
    genAliceBobTarget N = {j : Fin (N + 2) | Even j.val} := by rfl

/-- Membership characterization for `genAliceBobTarget`. -/
@[simp, grind =]
theorem mem_genAliceBobTarget_iff (N : ℕ) (j : Fin (N + 2)) :
    j ∈ genAliceBobTarget N ↔ Even j.val := by rfl

private def genBobSets (N : ℕ) : Set (Set (Fin (N + 2))) :=
  {(genAliceBobTarget N)ᶜ, Set.univ}

/-- Generalized Bob information basis on $N + 2$ worlds consisting of $\{P_N^c, \Omega\}$
(`example.tex:581`). -/
def genBobBasis (N : ℕ) (_hN : 1 ≤ N) : InfoBasis (Fin (N + 2)) where
  sets := genBobSets N
  nonempty_of_mem E hE := by
    rcases hE with rfl | rfl
    · exact ⟨1, by simp [genAliceBobTarget]⟩
    · exact ⟨0, mem_univ 0⟩
  cover w := ⟨Set.univ, Or.inr rfl, mem_univ w⟩
  inter_subset w E₁ h₁ E₂ h₂ hw₁ hw₂ := by
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · exact ⟨(genAliceBobTarget N)ᶜ, Or.inl rfl, hw₁, subset_inter Subset.rfl Subset.rfl⟩
    · exact ⟨(genAliceBobTarget N)ᶜ, Or.inl rfl, hw₁, subset_inter Subset.rfl (subset_univ _)⟩
    · exact ⟨(genAliceBobTarget N)ᶜ, Or.inl rfl, hw₂, subset_inter (subset_univ _) Subset.rfl⟩
    · exact ⟨Set.univ, Or.inr rfl, hw₁, subset_inter Subset.rfl Subset.rfl⟩

/-- Definitional characterization of the evidence collection of `genBobBasis N hN`. -/
theorem genBobBasis_sets_def (N : ℕ) (hN : 1 ≤ N) :
    (genBobBasis N hN).sets = {(genAliceBobTarget N)ᶜ, Set.univ} := by rfl

/-- Generalized two-agent inductive frame on $N + 2$ worlds for Alice (`false`) and Bob (`true`)
with tolerances `nA` and `nB` (`example.tex:581`). -/
def genAliceBobFrame (N : ℕ) (hN : 1 ≤ N) (nA nB : ℕ) :
    InductiveFrame (Fin (N + 2)) Bool where
  nonempty := ⟨0⟩
  basis := fun b ↦ if b then genBobBasis N hN else genAliceBasis N
  tolerance := fun b ↦ if b then nB else nA

/-- Definitional equality for `genAliceBobFrame`. -/
theorem genAliceBobFrame_def (N : ℕ) (hN : 1 ≤ N) (nA nB : ℕ) :
    genAliceBobFrame N hN nA nB =
      ⟨⟨0⟩, fun b ↦ if b then genBobBasis N hN else genAliceBasis N,
        fun b ↦ if b then nB else nA⟩ := by rfl

/-- Alice's basis in `genAliceBobFrame`. -/
@[simp, grind =]
theorem genAliceBobFrame_basis_false (N : ℕ) (hN : 1 ≤ N) (nA nB : ℕ) :
    (genAliceBobFrame N hN nA nB).basis false = genAliceBasis N := by rfl

/-- Bob's basis in `genAliceBobFrame`. -/
@[simp, grind =]
theorem genAliceBobFrame_basis_true (N : ℕ) (hN : 1 ≤ N) (nA nB : ℕ) :
    (genAliceBobFrame N hN nA nB).basis true = genBobBasis N hN := by rfl

/-- Alice's tolerance in `genAliceBobFrame`. -/
@[simp, grind =]
theorem genAliceBobFrame_tolerance_false (N : ℕ) (hN : 1 ≤ N) (nA nB : ℕ) :
    (genAliceBobFrame N hN nA nB).tolerance false = nA := by rfl

/-- Bob's tolerance in `genAliceBobFrame`. -/
@[simp, grind =]
theorem genAliceBobFrame_tolerance_true (N : ℕ) (hN : 1 ≤ N) (nA nB : ℕ) :
    (genAliceBobFrame N hN nA nB).tolerance true = nB := by rfl

private lemma genAliceBasis_isOpen_upward {N : ℕ} {U : Set (Fin (N + 2))}
    (hU : @IsOpen (Fin (N + 2)) (genAliceBasis N).topology U) :
    ∀ a b : Fin (N + 2), a ≤ b → a ∈ U → b ∈ U := by
  intro a b hab haU
  rw [(genAliceBasis N).isOpen_iff] at hU
  obtain ⟨E, hEa, hEU⟩ := hU a haU
  rcases ((genAliceBasis N).mem_setsAt_iff a E).mp hEa with ⟨⟨k, rfl⟩, hka⟩
  exact hEU (le_trans hka hab)

private lemma genAliceTail_isOpen (N : ℕ) (k : Fin (N + 2)) :
    @IsOpen (Fin (N + 2)) (genAliceBasis N).topology (genAliceTail N k) :=
  (genAliceBasis N).isOpen_of_mem ⟨k, rfl⟩

private lemma genAliceBasis_not_nestedDiff_parity (N : ℕ) :
    ∀ (m : ℕ),
      (∀ (offset : ℕ) (_hoff : offset + m ≤ N + 1) (U : Fin m → Set (Fin (N + 2))),
        (∀ r : Fin m, ∀ a b : Fin (N + 2), a ≤ b → a ∈ U r → b ∈ U r) →
        ¬ ∀ j : ℕ, (hj : j ≤ m) →
          ((⟨offset + j, by omega⟩ : Fin (N + 2)) ∈ Topology.nestedDiff m U ↔ Even j)) ∧
      (∀ (offset : ℕ) (_hoff : offset + (m + 1) ≤ N + 1) (U : Fin m → Set (Fin (N + 2))),
        (∀ r : Fin m, ∀ a b : Fin (N + 2), a ≤ b → a ∈ U r → b ∈ U r) →
        ¬ ∀ j : ℕ, (hj : j ≤ m + 1) →
          ((⟨offset + j, by omega⟩ : Fin (N + 2)) ∈ Topology.nestedDiff m U ↔ ¬ Even j)) := by
  intro m
  induction m with
  | zero =>
    refine ⟨fun offset _ U _ h ↦ ?_, fun offset _ U _ h ↦ ?_⟩
    · have h0 := (h 0 le_rfl).mpr (by simp)
      rw [Topology.nestedDiff_zero] at h0
      exact h0
    · have h1 := (h 1 le_rfl).mpr (by decide)
      rw [Topology.nestedDiff_zero] at h1
      exact h1
  | succ m ih =>
    refine ⟨fun offset hoff U hU h ↦ ?_, fun offset hoff U hU h ↦ ?_⟩
    · let U' : Fin m → Set (Fin (N + 2)) := fun r ↦ U r.succ
      have hU' : ∀ r : Fin m, ∀ a b : Fin (N + 2), a ≤ b → a ∈ U' r → b ∈ U' r :=
        fun r ↦ hU r.succ
      have h0 : (⟨offset + 0, by omega⟩ : Fin (N + 2)) ∈ Topology.nestedDiff (m + 1) U :=
        (h 0 (Nat.zero_le _)).mpr (by simp)
      rw [Topology.nestedDiff_succ] at h0
      have hoff_U0 : (⟨offset, by omega⟩ : Fin (N + 2)) ∈ U 0 := by simpa using h0.1
      refine ih.2 offset hoff U' hU' fun j hj ↦ ?_
      have hmem0 : (⟨offset + j, by omega⟩ : Fin (N + 2)) ∈ U 0 :=
        hU 0 ⟨offset, by omega⟩ ⟨offset + j, by omega⟩
          (Fin.mk_le_mk.mpr (Nat.le_add_right offset j)) hoff_U0
      have hj' := h j hj
      rw [Topology.nestedDiff_succ, mem_sdiff] at hj'
      dsimp only [U']
      constructor
      · intro hnd hevj
        exact (hj'.mpr hevj).2 hnd
      · intro hnev
        by_contra hnd
        exact hnev (hj'.mp ⟨hmem0, hnd⟩)
    · let U' : Fin m → Set (Fin (N + 2)) := fun r ↦ U r.succ
      have hU' : ∀ r : Fin m, ∀ a b : Fin (N + 2), a ≤ b → a ∈ U' r → b ∈ U' r :=
        fun r ↦ hU r.succ
      have h1 : (⟨offset + 1, by omega⟩ : Fin (N + 2)) ∈ Topology.nestedDiff (m + 1) U :=
        (h 1 (by omega)).mpr (by decide)
      rw [Topology.nestedDiff_succ] at h1
      have hoff1_U0 : (⟨offset + 1, by omega⟩ : Fin (N + 2)) ∈ U 0 := h1.1
      refine ih.2 (offset + 1) (by omega) U' hU' fun j hj ↦ ?_
      have hmem0 : (⟨(offset + 1) + j, by omega⟩ : Fin (N + 2)) ∈ U 0 :=
        hU 0 ⟨offset + 1, by omega⟩ ⟨(offset + 1) + j, by omega⟩
          (Fin.mk_le_mk.mpr (Nat.le_add_right (offset + 1) j)) hoff1_U0
      have hj' := h (j + 1) (by omega)
      rw [Topology.nestedDiff_succ, mem_sdiff] at hj'
      have hfin : (⟨(offset + 1) + j, by omega⟩ : Fin (N + 2)) =
          ⟨offset + (j + 1), by omega⟩ := by
        ext; dsimp; omega
      rw [hfin] at hmem0 ⊢
      have hev : ¬ Even (j + 1) ↔ Even j := by simp [Nat.even_add_one]
      dsimp only [U']
      constructor
      · intro hnd hevj
        exact (hj'.mpr (hev.mpr hevj)).2 hnd
      · intro hnev
        by_contra hnd
        exact hnev (hev.mp (hj'.mp ⟨hmem0, hnd⟩))

private lemma genAliceBobTarget_not_isDiffOpen_alice (N : ℕ) :
    ¬ @Topology.IsDiffOpen (Fin (N + 2)) (genAliceBasis N).topology (N + 1)
      (genAliceBobTarget N) := by
  let _ := (genAliceBasis N).topology
  rw [Topology.isDiffOpen_iff]
  rintro ⟨U, hU_open, _, hU_eq⟩
  refine (genAliceBasis_not_nestedDiff_parity N (N + 1)).1 0 (by omega) U
    (fun r ↦ genAliceBasis_isOpen_upward (hU_open r)) fun j hj ↦ ?_
  have hmem : (⟨0 + j, by omega⟩ : Fin (N + 2)) ∈ Topology.nestedDiff (N + 1) U ↔
      (⟨0 + j, by omega⟩ : Fin (N + 2)) ∈ genAliceBobTarget N := by
    rw [← hU_eq]
  simpa using hmem

private lemma genAliceBobTarget_isDiffClosed_alice (N : ℕ) :
    @Topology.IsDiffClosed (Fin (N + 2)) (genAliceBasis N).topology (N + 1)
      (genAliceBobTarget N) := by
  let _ := (genAliceBasis N).topology
  rw [Topology.isDiffClosed_iff, Topology.isDiffOpen_iff]
  let O : Fin (N + 1) → Set (Fin (N + 2)) := fun r ↦ genAliceTail N ⟨r.val + 1, by omega⟩
  have hO_anti : Antitone O := by
    intro r₁ r₂ hr j hj
    exact le_trans (Fin.mk_le_mk.mpr (Nat.add_le_add_right (Fin.val_le_of_le hr) 1)) hj
  refine ⟨O, fun r ↦ genAliceTail_isOpen N ⟨r.val + 1, by omega⟩, hO_anti, ?_⟩
  ext j
  rw [Topology.mem_nestedDiff_iff hO_anti]
  simp only [mem_compl_iff, mem_genAliceBobTarget_iff]
  constructor
  · intro hj_odd
    have hj_pos : 1 ≤ j.val := by
      by_contra h0
      have : j.val = 0 := by omega
      exact hj_odd (by simp [this])
    refine ⟨⟨j.val - 1, by omega⟩, ?_, ?_, ?_⟩
    · change (⟨(j.val - 1) + 1, by omega⟩ : Fin (N + 2)) ≤ j
      exact Fin.mk_le_mk.mpr (by omega)
    · intro s hs hjs
      have h1 : (j.val - 1) + 1 ≤ s.val := Fin.lt_def.mp hs
      have h2 : s.val + 1 ≤ j.val := Fin.le_def.mp hjs
      omega
    · have : j.val = (j.val - 1) + 1 := by omega
      rw [this, Nat.even_add_one] at hj_odd
      exact not_not.mp hj_odd
  · rintro ⟨r, hjr, hmax, hr_even⟩
    have hr1 : r.val + 1 ≤ j.val := Fin.mk_le_mk.mp hjr
    have hj_eq : j.val = r.val + 1 := by
      by_cases htop : r.val + 1 < N + 1
      · have hnot := hmax ⟨r.val + 1, htop⟩ (Fin.lt_def.mpr (Nat.lt_succ_self r.val))
        have hnot' : ¬ (r.val + 2 ≤ j.val) := fun h ↦ hnot (Fin.mk_le_mk.mpr h)
        omega
      · omega
    rw [hj_eq, Nat.even_add_one]
    exact not_not.mpr hr_even

private lemma genBobBasis_isOpen_iff (N : ℕ) (hN : 1 ≤ N) (S : Set (Fin (N + 2))) :
    @IsOpen (Fin (N + 2)) (genBobBasis N hN).topology S ↔
      S = ∅ ∨ S = (genAliceBobTarget N)ᶜ ∨ S = Set.univ := by
  rw [(genBobBasis N hN).isOpen_iff]
  constructor
  · intro h
    by_cases hev : ∃ w ∈ genAliceBobTarget N, w ∈ S
    · obtain ⟨w, hwP, hwS⟩ := hev
      obtain ⟨E, hEw, hES⟩ := h w hwS
      rcases ((genBobBasis N hN).mem_setsAt_iff w E).mp hEw with ⟨rfl | rfl, hwE⟩
      · exact absurd hwP hwE
      · exact Or.inr (Or.inr (eq_univ_of_univ_subset hES))
    · push Not at hev
      by_cases hne : S.Nonempty
      · refine Or.inr (Or.inl ?_)
        ext x
        constructor
        · intro hxS hxP
          exact hev x hxP hxS
        · intro hxPc
          obtain ⟨y, hyS⟩ := hne
          obtain ⟨E, hEy, hES⟩ := h y hyS
          rcases ((genBobBasis N hN).mem_setsAt_iff y E).mp hEy with ⟨rfl | rfl, _⟩
          · exact hES hxPc
          · exact False.elim (hev 0 (by simp) (hES (mem_univ 0)))
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact Or.inl hne
  · rintro (rfl | rfl | rfl) w hw
    · exact absurd hw (notMem_empty w)
    · exact ⟨(genAliceBobTarget N)ᶜ,
        ((genBobBasis N hN).mem_setsAt_iff w _).mpr ⟨Or.inl rfl, hw⟩, Subset.rfl⟩
    · exact ⟨Set.univ,
        ((genBobBasis N hN).mem_setsAt_iff w Set.univ).mpr ⟨Or.inr rfl, mem_univ w⟩, Subset.rfl⟩

private lemma genBob_givesReasonYes_univ (N : ℕ) (hN : 1 ≤ N) {nB : ℕ} (hnB : 1 ≤ nB) :
    GivesReasonYes (genBobBasis N hN) nB (genAliceBobTarget N) Set.univ := by
  let t : TopologicalSpace (↥(Set.univ : Set (Fin (N + 2)))) :=
    @instTopologicalSpaceSubtype (Fin (N + 2)) (· ∈ Set.univ) (genBobBasis N hN).topology
  rw [givesReasonYes_iff]
  have h1c : @Topology.IsDiffClosed _ t 1
      (((↑) : ↥(Set.univ : Set (Fin (N + 2))) → Fin (N + 2)) ⁻¹' genAliceBobTarget N) := by
    rw [@Topology.isDiffClosed_one_iff _ t, ← @isOpen_compl_iff _ _ t]
    refine (@isOpen_induced_iff (↥(Set.univ : Set (Fin (N + 2)))) (Fin (N + 2))
      (genBobBasis N hN).topology _ Subtype.val).mpr
      ⟨(genAliceBobTarget N)ᶜ,
        (genBobBasis_isOpen_iff N hN _).mpr (Or.inr (Or.inl rfl)), ?_⟩
    ext ⟨x, _⟩
    simp
  have h0no : ¬ @Topology.IsDiffOpen _ t 0
      (((↑) : ↥(Set.univ : Set (Fin (N + 2))) → Fin (N + 2)) ⁻¹' genAliceBobTarget N) := by
    rw [@Topology.isDiffOpen_zero_iff _ t]
    intro heq
    have hmem : (⟨0, mem_univ 0⟩ : ↥(Set.univ : Set (Fin (N + 2)))) ∈
        ((↑) : _ → Fin (N + 2)) ⁻¹' genAliceBobTarget N := by
      simp
    rw [heq] at hmem
    exact hmem
  exact ⟨1, hnB, h1c, Or.inr h0no⟩

private lemma genBob_witness_eq_target (N : ℕ) (hN : 1 ≤ N) (nA nB : ℕ)
    {W : Set (Fin (N + 2))} {w : Fin (N + 2)}
    (hw : w ∈ (genAliceBobFrame N hN nA nB).hasReasonOp true W (genAliceBobTarget N)) :
    W = genAliceBobTarget N := by
  obtain ⟨hwR, hwI⟩ := (InductiveFrame.mem_hasReasonOp_iff _ _ _ _ _).mp hw
  obtain ⟨E, hEw, hYes⟩ := (InductiveFrame.mem_reasonOp_iff _ _ _ _).mp hwR
  have hE_parts := ((genBobBasis N hN).mem_setsAt_iff w E).mp hEw
  have hW_sub : W ∩ E ⊆ genAliceBobTarget N :=
    (InductiveFrame.mem_indicatesOp_iff _ _ _ _ _).mp hwI E hEw hYes
  have hne : (W ∩ E).Nonempty := givesReasonYes_inter_nonempty nB hE_parts.1 hYes
  rcases hE_parts.1 with rfl | rfl
  · obtain ⟨x, hxW, hxPc⟩ := hne
    exact absurd (hW_sub ⟨hxW, hxPc⟩) hxPc
  · have hWsub : W ⊆ genAliceBobTarget N := by simpa using hW_sub
    have hW_ne : W.Nonempty := by simpa using hne
    have hW_open : @Topology.IsDiffOpen (Fin (N + 2)) (genBobBasis N hN).topology (nB + 1) W := by
      have h := givesReasonYes_isDiffOpen_inter (genBobBasis N hN) nB hE_parts.1 hYes
      simpa using h
    let _ := (genBobBasis N hN).topology
    obtain ⟨U, hU2, hWeq⟩ := Topology.isDiffOpen_eq_biUnion_two hW_open
    obtain ⟨y, hyW⟩ := hW_ne
    rw [hWeq, mem_iUnion₂] at hyW
    rcases hyW with ⟨k, hk, hyUk⟩
    have hUk_sub : U k ⊆ genAliceBobTarget N :=
      (subset_iUnion₂_of_subset k hk Subset.rfl).trans (hWeq ▸ hWsub)
    have hU2k := hU2 k
    rw [Topology.isDiffOpen_two_iff_isLocallyClosed] at hU2k
    rcases hU2k with ⟨O₁, O₂, hO₁, hO₂, hUk_eq⟩
    rw [← isOpen_compl_iff] at hO₂
    rw [genBobBasis_isOpen_iff N hN] at hO₁ hO₂
    have hO₂_cases : O₂ = Set.univ ∨ O₂ = genAliceBobTarget N ∨ O₂ = ∅ := by
      rcases hO₂ with h2 | h2 | h2
      · left; rw [← compl_compl O₂, h2, compl_empty]
      · right; left; rw [← compl_compl O₂, h2, compl_compl]
      · right; right; rw [← compl_compl O₂, h2, compl_univ]
    have hUk_target : U k = genAliceBobTarget N := by
      rcases hO₁ with rfl | rfl | rfl <;> rcases hO₂_cases with rfl | rfl | rfl
      · simp [hUk_eq] at hyUk
      · simp [hUk_eq] at hyUk
      · simp [hUk_eq] at hyUk
      · rw [inter_univ] at hUk_eq
        have h1 : (1 : Fin (N + 2)) ∈ genAliceBobTarget N :=
          hUk_sub (hUk_eq ▸ (by simp))
        simp at h1
      · simp [hUk_eq] at hyUk
      · simp [hUk_eq] at hyUk
      · rw [univ_inter] at hUk_eq
        have h1 : (1 : Fin (N + 2)) ∈ genAliceBobTarget N :=
          hUk_sub (hUk_eq ▸ mem_univ 1)
        simp at h1
      · rw [univ_inter] at hUk_eq
        exact hUk_eq
      · simp [hUk_eq] at hyUk
    refine Subset.antisymm hWsub ?_
    rw [hWeq]
    exact hUk_target ▸ subset_iUnion₂_of_subset k hk Subset.rfl

/-- Arbitrary-switching-tolerance shift for Alice and Bob (`example.tex:581`): on the
$(N + 2)$-world frame (`N ≥ 1`), $P_N = \{j \mid \mathrm{Even}(j)\}$ is a non-trivial contingent
proposition such that Lewisian common inductive knowledge $\mathbf{L}(P_N)$ is empty for all
$1 \le n_a \le N$, jumps to $P_N$ for all $n_a \ge N + 1$ (with $n_b \ge 1$), while
$\mathbf{C}(P_N) = P_N$ invariantly for all $n_a, n_b \ge 1$. -/
theorem aliceBob_arbitrary_tolerance_shift (N : ℕ) (hN : 1 ≤ N) :
    (genAliceBobTarget N).Nonempty ∧ genAliceBobTarget N ⊂ Set.univ ∧
    (∀ nA nB : ℕ, 1 ≤ nA → nA ≤ N → 1 ≤ nB → ∀ W : Set (Fin (N + 2)),
      W ∩ (genAliceBobFrame N hN nA nB).generatesCIKOp W (genAliceBobTarget N) = ∅) ∧
    (∀ nA nB : ℕ, N + 1 ≤ nA → 1 ≤ nB →
      genAliceBobTarget N ∩ (genAliceBobFrame N hN nA nB).generatesCIKOp
        (genAliceBobTarget N) (genAliceBobTarget N) = genAliceBobTarget N) ∧
    (∀ nA nB : ℕ, 1 ≤ nA → 1 ≤ nB →
      (genAliceBobFrame N hN nA nB).cikOp (genAliceBobTarget N) = genAliceBobTarget N) := by
  refine ⟨⟨0, by simp⟩, ssubset_univ_iff.mpr ?_, ?_, ?_, ?_⟩
  · intro huniv
    have h1 : (1 : Fin (N + 2)) ∈ genAliceBobTarget N := huniv ▸ mem_univ 1
    simp at h1
  · intro nA nB _ hnA_le _ W
    let F := genAliceBobFrame N hN nA nB
    let P := genAliceBobTarget N
    by_contra hne
    obtain ⟨w, _, hwG⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hstep0 : w ∈ F.everyoneHasReasonStep W P := by
      have h0 := (F.mem_generatesCIKOp_iff W P w).mp hwG 0
      rwa [Function.iterate_one] at h0
    have hW_eq : W = P :=
      genBob_witness_eq_target N hN nA nB
        ((F.mem_everyoneHasReasonStep_iff W P w).mp hstep0 true)
    subst hW_eq
    have hstep1 : w ∈ F.everyoneHasReasonStep P (F.everyoneHasReasonStep P P) := by
      have h1 := (F.mem_generatesCIKOp_iff P P w).mp hwG 1
      rwa [Function.iterate_succ_apply', Function.iterate_one] at h1
    have hstep_sub : F.everyoneHasReasonStep P P ⊆ F.hasReasonOp false P P := by
      rw [F.everyoneHasReasonStep_def]
      exact iInter_subset _ false
    have hBob_Alice : w ∈ F.hasReasonOp true P (F.hasReasonOp false P P) :=
      F.hasReasonOp_mono true P hstep_sub
        ((F.mem_everyoneHasReasonStep_iff P _ w).mp hstep1 true)
    obtain ⟨hwR_B, hwI_B⟩ := (F.mem_hasReasonOp_iff true P _ w).mp hBob_Alice
    obtain ⟨E_B, hEw_B, hYes_B⟩ := (F.mem_reasonOp_iff true P w).mp hwR_B
    have hEB_parts := ((genBobBasis N hN).mem_setsAt_iff w E_B).mp hEw_B
    have hPE_sub : P ∩ E_B ⊆ F.hasReasonOp false P P :=
      (F.mem_indicatesOp_iff true P _ w).mp hwI_B E_B hEw_B hYes_B
    rcases hEB_parts.1 with rfl | rfl
    · obtain ⟨x, hxP, hxPc⟩ := givesReasonYes_inter_nonempty nB hEB_parts.1 hYes_B
      exact hxPc hxP
    · rw [inter_univ] at hPE_sub
      have h0_Alice : (0 : Fin (N + 2)) ∈ F.hasReasonOp false P P := hPE_sub (by simp [P])
      obtain ⟨hwR_A, _⟩ := (F.mem_hasReasonOp_iff false P P 0).mp h0_Alice
      obtain ⟨E_A, hE0_A, hYes_A⟩ := (F.mem_reasonOp_iff false P 0).mp hwR_A
      have hEA_parts := ((genAliceBasis N).mem_setsAt_iff 0 E_A).mp hE0_A
      rcases hEA_parts.1 with ⟨k, rfl⟩
      have hk0 : k = 0 := Fin.le_zero_iff.mp hEA_parts.2
      subst hk0
      have htail0 : genAliceTail N 0 = Set.univ := by
        ext j; exact ⟨fun _ ↦ mem_univ j, fun _ ↦ Fin.zero_le j⟩
      rw [htail0] at hYes_A
      let _ := (genAliceBasis N).topology
      have hP_open :
          @Topology.IsDiffOpen (Fin (N + 2)) (genAliceBasis N).topology (nA + 1) P := by
        have h := givesReasonYes_isDiffOpen_inter (genAliceBasis N) nA ⟨0, htail0⟩ hYes_A
        simpa [inter_univ] using h
      exact genAliceBobTarget_not_isDiffOpen_alice N (hP_open.mono (Nat.succ_le_succ hnA_le))
  · intro nA nB hnA hnB
    let F := genAliceBobFrame N hN nA nB
    let P := genAliceBobTarget N
    refine inter_eq_left.mpr (F.subset_generatesCIKOp_of_subset ?_ ?_) <;>
    · rw [F.everyoneHasReasonStep_def]
      refine subset_iInter fun b ↦ ?_
      rw [F.hasReasonOp_def, F.indicatesOp_self, inter_univ]
      intro w hwP
      rw [F.mem_reasonOp_iff]
      cases b with
      | false =>
        have htail0 : genAliceTail N 0 = Set.univ := by
          ext j; exact ⟨fun _ ↦ mem_univ j, fun _ ↦ Fin.zero_le j⟩
        refine ⟨Set.univ, ((genAliceBasis N).mem_setsAt_iff w Set.univ).mpr
          ⟨⟨0, htail0⟩, mem_univ w⟩, ?_⟩
        let _ := (genAliceBasis N).topology
        let t : TopologicalSpace (↥(Set.univ : Set (Fin (N + 2)))) :=
          @instTopologicalSpaceSubtype (Fin (N + 2)) (· ∈ Set.univ) (genAliceBasis N).topology
        rw [givesReasonYes_iff]
        have hclosed : @Topology.IsDiffClosed _ t (N + 1)
            (((↑) : ↥(Set.univ : Set (Fin (N + 2))) → Fin (N + 2)) ⁻¹' P) :=
          (genAliceBobTarget_isDiffClosed_alice N).subtype_preimage Set.univ
        have hnot_open : ¬ @Topology.IsDiffOpen _ t N
            (((↑) : ↥(Set.univ : Set (Fin (N + 2))) → Fin (N + 2)) ⁻¹' P) := by
          intro hopen
          have hamb : @Topology.IsDiffOpen (Fin (N + 2)) (genAliceBasis N).topology N
              (((↑) : ↥(Set.univ : Set (Fin (N + 2))) → Fin (N + 2)) ''
                (((↑) : ↥(Set.univ : Set (Fin (N + 2))) → Fin (N + 2)) ⁻¹' P)) :=
            Topology.isDiffOpen_subtype_open_to_ambient
              (@isOpen_univ _ (genAliceBasis N).topology) hopen
          have hsub_eq : (((↑) : ↥(Set.univ : Set (Fin (N + 2))) → Fin (N + 2)) ''
              (((↑) : ↥(Set.univ : Set (Fin (N + 2))) → Fin (N + 2)) ⁻¹' P)) = P := by
            ext x; simp
          rw [hsub_eq] at hamb
          exact genAliceBobTarget_not_isDiffOpen_alice N (hamb.mono (Nat.le_succ N))
        exact ⟨N + 1, hnA, hclosed, Or.inr hnot_open⟩
      | true =>
        exact ⟨Set.univ, ((genBobBasis N hN).mem_setsAt_iff w Set.univ).mpr
          ⟨Or.inr rfl, mem_univ w⟩, genBob_givesReasonYes_univ N hN hnB⟩
  · intro nA nB hnA hnB
    let F := genAliceBobFrame N hN nA nB
    let P := genAliceBobTarget N
    refine Subset.antisymm ?_ ?_
    · rw [F.cikOp_eq_interior]
      exact @interior_subset (Fin (N + 2)) F.cikTopology P
    · refine F.le_cikOp (subset_inter Subset.rfl (subset_iInter fun b ↦ ?_))
      cases b with
      | false =>
        rw [F.someTrueReasonOp_eq_sUnion_isDiffOpen_two false hnA]
        let tA : TopologicalSpace (Fin (N + 2)) := (F.basis false).topology
        intro w hwP
        refine mem_sUnion.mpr ⟨{w}, ⟨?_, singleton_subset_iff.mpr hwP⟩, mem_singleton w⟩
        rw [@Topology.isDiffOpen_two_iff_isLocallyClosed _ tA]
        by_cases htop : w.val + 1 < N + 2
        · refine ⟨genAliceTail N w, (genAliceTail N ⟨w.val + 1, htop⟩)ᶜ,
            genAliceTail_isOpen N w, ?_, ?_⟩
          · rw [@isClosed_compl_iff _ tA]
            exact genAliceTail_isOpen N ⟨w.val + 1, htop⟩
          · ext j
            simp only [mem_inter_iff, mem_compl_iff, genAliceTail, mem_ofPred_eq,
              mem_singleton_iff, Fin.le_def, Fin.ext_iff]
            omega
        · refine ⟨genAliceTail N w, Set.univ, genAliceTail_isOpen N w, @isClosed_univ _ tA, ?_⟩
          ext j
          simp only [mem_inter_iff, mem_univ, and_true, genAliceTail, mem_ofPred_eq,
            mem_singleton_iff, Fin.le_def, Fin.ext_iff]
          omega
      | true =>
        rw [F.someTrueReasonOp_eq_sUnion_isDiffOpen_two true hnB]
        let tB : TopologicalSpace (Fin (N + 2)) := (F.basis true).topology
        have hBob2Open : @Topology.IsDiffOpen (Fin (N + 2)) tB 2 P := by
          rw [@Topology.isDiffOpen_two_iff_isLocallyClosed _ tB]
          refine ⟨Set.univ, P, @isOpen_univ _ tB, ?_, by simp⟩
          rw [← @isOpen_compl_iff _ _ tB]
          exact (genBobBasis_isOpen_iff N hN Pᶜ).mpr (Or.inr (Or.inl rfl))
        exact subset_sUnion_of_mem ⟨hBob2Open, Subset.rfl⟩

end Papers.arxiv_2602_06927
