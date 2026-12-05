module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilge Varol, Tınaz Ekim, Kübra Tanınmış,
   "A Benders Decomposition Approach for the k-Defensive Domination Problem", arXiv:2605.17982,
   https://arxiv.org/abs/2605.17982. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17982.Heuristics.InitialCuts

import Mathlib.Tactic.Linarith

/-!
# Cut-Buffer Management and $G^2$-Connected Attack-Scenario Preprocessing

Formalization of Section 5.1 (Algorithm 3 cut-buffer dominance/capacity update and $G^2$-connected
attack-scenario preprocessing, together with boundary analysis on disconnected graphs)
of Bilge Varol, Tınaz Ekim, and Kübra Tanınmış, *"A Benders Decomposition Approach for the
k-Defensive Domination Problem"* (`arXiv:2605.17982`), verified under standard Lean axioms.

## Main declarations

- **Algorithm 3 (cut-buffer update)**: `Papers.«arxiv-2605.17982».cutDominates`,
  `Papers.«arxiv-2605.17982».cutViolation`, `Papers.«arxiv-2605.17982».NoCutDominated`,
  `Papers.«arxiv-2605.17982».cutBufferUpdate`,
  `Papers.«arxiv-2605.17982».cutDominates_trans`,
  `Papers.«arxiv-2605.17982».cutDominates_stronger_cut`,
  `Papers.«arxiv-2605.17982».card_cutBufferUpdate_le`,
  `Papers.«arxiv-2605.17982».noCutDominated_cutBufferUpdate`,
  `Papers.«arxiv-2605.17982».cutBufferUpdate_preserves_violators_and_valid`.
- **$G^2$-connected preprocessing**: `Papers.«arxiv-2605.17982».squareConnectedKAttacks`,
  `Papers.«arxiv-2605.17982».squareConnectedLeKAttacks`,
  `Papers.«arxiv-2605.17982».isKDefensiveDominatingSet_iff_forall_squareConnectedLeKAttacks`,
  `Papers.«arxiv-2605.17982».isKDefensiveDominatingSet_iff_forall_squareConnectedLeKAttacks_cut`,
  `Papers.«arxiv-2605.17982».isKDefensiveDominatingSet_iff_forall_squareConnectedKAttacks`,
  `isKDefensiveDominatingSet_iff_forall_squareConnectedKAttacks_of_connected`,
  `Papers.«arxiv-2605.17982».squareConnectedKAttacks_k1_sum_k3_separation`.

## Source correspondence

- `arXiv:2605.17982`, Section 5.1 (`\label{section:implementation}`): cut-buffer update
  (`\label{alg:bufferUpdate}`) and $G^2$-connected attack-scenario preprocessing.
- **Component-cardinality hypothesis for exact-`k` $G^2$-connected preprocessing
  (Section 5.1)**: While characterizing `IsKDefensiveDominatingSet` via all $G^2$-connected
  subsets `A` with `|A| ≤ k` (`isKDefensiveDominatingSet_iff_forall_squareConnectedLeKAttacks`)
  holds unconditionally for `k ≤ Fintype.card V`, restricting solely to exact-`k` $G^2$-connected
  subsets fails on disconnected graphs having a component smaller than `k`
  (`squareConnectedKAttacks_k1_sum_k3_separation` on $K_1 \oplus K_3$). Adding `∀ v, k ≤ |(G_v)|`
  repairs the equivalence (`isKDefensiveDominatingSet_iff_forall_squareConnectedKAttacks`).
-/

@[expose] public section

namespace Papers.arxiv_2605_17982

/-! ### 1. Algorithm 3: Cut-Buffer Update (`alg:bufferUpdate`) -/

section CutBufferUpdate

variable {V : Type*}

/-- Cut dominance check: `sNew` dominates `sOld` iff `sOld ⊂ sNew` and
`|N[sNew]| - |N[sOld]| ≤ |sNew| - |sOld|`. -/
noncomputable def cutDominates [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (sNew sOld : Finset V) : Bool := by
  classical
  exact decide (sOld ⊂ sNew ∧
    (G.finsetClosedNeighborFinset sNew).card - (G.finsetClosedNeighborFinset sOld).card ≤
      sNew.card - sOld.card)

lemma cutDominates_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (sNew sOld : Finset V) :
    cutDominates G sNew sOld =
      @decide (sOld ⊂ sNew ∧
        (G.finsetClosedNeighborFinset sNew).card - (G.finsetClosedNeighborFinset sOld).card ≤
          sNew.card - sOld.card)
        (by classical infer_instance) := rfl

@[simp, grind =] lemma cutDominates_eq_true_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (sNew sOld : Finset V) :
    cutDominates G sNew sOld = true ↔
      sOld ⊂ sNew ∧
        (G.finsetClosedNeighborFinset sNew).card - (G.finsetClosedNeighborFinset sOld).card ≤
          sNew.card - sOld.card := by
  classical simp [cutDominates]

@[simp] lemma cutDominates_self [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V) :
    cutDominates G S S = false := by
  rw [Bool.eq_false_iff, ne_eq, cutDominates_eq_true_iff]; exact fun h ↦ (ssubset_irrefl S) h.1

private lemma finsetClosedNeighborFinset_mono [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {A B : Finset V} (hAB : A ⊆ B) :
    G.finsetClosedNeighborFinset A ⊆ G.finsetClosedNeighborFinset B := fun _ hu ↦ by
  rw [SimpleGraph.mem_finsetClosedNeighborFinset] at hu ⊢
  exact hu.elim (fun h ↦ .inl (hAB h)) fun ⟨a, ha, hadj⟩ ↦ .inr ⟨a, hAB ha, hadj⟩

/-- Cut dominance is transitive on finite vertex subsets. -/
theorem cutDominates_trans [Fintype V] [DecidableEq V] (G : SimpleGraph V) {a b c : Finset V}
    (hcb : cutDominates G c b = true) (hba : cutDominates G b a = true) :
    cutDominates G c a = true := by
  rw [cutDominates_eq_true_iff] at hcb hba ⊢
  refine ⟨hba.1.trans hcb.1, ?_⟩
  have h1 := Finset.card_le_card hba.1.subset; have h2 := Finset.card_le_card hcb.1.subset
  have hn1 := Finset.card_le_card (finsetClosedNeighborFinset_mono G hba.1.subset)
  have hn2 := Finset.card_le_card (finsetClosedNeighborFinset_mono G hcb.1.subset)
  omega

/-- Whenever `cutDominates G sNew sOld = true`, the combinatorial cut generated by `sNew` implies
the combinatorial cut generated by `sOld` on every binary `{0, 1}` vector `x`. -/
theorem cutDominates_stronger_cut [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {sNew sOld : Finset V} (hdom : cutDominates G sNew sOld = true) {x : V → ℝ}
    (hx : IsBinaryVec x)
    (hcut : (sNew.card : ℝ) ≤ ∑ i ∈ G.finsetClosedNeighborFinset sNew, x i) :
    (sOld.card : ℝ) ≤ ∑ i ∈ G.finsetClosedNeighborFinset sOld, x i := by
  rw [cutDominates_eq_true_iff] at hdom
  set Ns := G.finsetClosedNeighborFinset sNew; set No := G.finsetClosedNeighborFinset sOld
  have hNsub : No ⊆ Ns := finsetClosedNeighborFinset_mono G hdom.1.subset
  have hsum_split : ∑ i ∈ Ns, x i = (∑ i ∈ No, x i) + ∑ i ∈ Ns \ No, x i := by
    rw [← Finset.sum_sdiff hNsub, add_comm]
  have hsdiff_le : ∑ i ∈ Ns \ No, x i ≤ (Ns.card - No.card : ℕ) := by
    rw [← Finset.card_sdiff_of_subset hNsub]
    calc ∑ i ∈ Ns \ No, x i ≤ ∑ _i ∈ Ns \ No, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ (hx.isUnitBoxVec i).2
      _ = ((Ns \ No).card : ℝ) := by simp
  have hdiff_real : ((Ns.card - No.card : ℕ) : ℝ) ≤ (sNew.card : ℝ) - (sOld.card : ℝ) := by
    have := Nat.cast_le (α := ℝ).mpr hdom.2
    rwa [Nat.cast_sub (Finset.card_le_card hdom.1.subset)] at this
  linarith

/-- Integer violation `|S| - |N[S] ∩ D|` of attack scenario `S` against defender set `D`. -/
noncomputable def cutViolation [Fintype V] [DecidableEq V] (G : SimpleGraph V) (D S : Finset V) :
    ℤ := (S.card : ℤ) - ((G.finsetClosedNeighborFinset S ∩ D).card : ℤ)

lemma cutViolation_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (D S : Finset V) :
    cutViolation G D S = (S.card : ℤ) - ((G.finsetClosedNeighborFinset S ∩ D).card : ℤ) := rfl

lemma cutViolation_pos_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) (D S : Finset V) :
    0 < cutViolation G D S ↔ (G.finsetClosedNeighborFinset S ∩ D).card < S.card := by
  rw [cutViolation_def]; omega

/-- Predicate asserting that no cut in `buf` dominates any other cut in `buf`. -/
def NoCutDominated [Fintype V] [DecidableEq V] (G : SimpleGraph V) (buf : Finset (Finset V)) :
    Prop := ∀ s₁ ∈ buf, ∀ s₂ ∈ buf, cutDominates G s₁ s₂ = false

lemma noCutDominated_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (buf : Finset (Finset V)) :
    NoCutDominated G buf = (∀ s₁ ∈ buf, ∀ s₂ ∈ buf, cutDominates G s₁ s₂ = false) := rfl

lemma noCutDominated_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {buf : Finset (Finset V)} :
    NoCutDominated G buf ↔ ∀ s₁ ∈ buf, ∀ s₂ ∈ buf, cutDominates G s₁ s₂ = false := Iff.rfl

/-- Auxiliary capacity-enforcing step of `cutBufferUpdate` after filtering out dominated cuts. -/
noncomputable def cutBufferUpdateAux [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (D : Finset V) (cmax : ℕ) (buf' : Finset (Finset V)) (sNew : Finset V) :
    Finset (Finset V) := by
  classical
  exact
    if buf'.card < cmax then insert sNew buf'
    else if hne : 0 < cmax ∧ buf'.Nonempty then
      if cutViolation G D
          (Classical.choose (Finset.exists_min_image buf' (cutViolation G D) hne.2))
          < cutViolation G D sNew then
        insert sNew (buf'.erase
          (Classical.choose (Finset.exists_min_image buf' (cutViolation G D) hne.2)))
      else buf'
    else buf'

/-- Bounded-capacity, dominance-pruning cut-buffer update procedure. -/
noncomputable def cutBufferUpdate [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (D : Finset V) (cmax : ℕ) (buf : Finset (Finset V)) (sNew : Finset V) :
    Finset (Finset V) := by
  classical
  exact if ∃ sOld ∈ buf, cutDominates G sOld sNew = true then buf
    else cutBufferUpdateAux G D cmax (buf.filter fun sOld ↦ !cutDominates G sNew sOld) sNew

private lemma cutBufferUpdateAux_subset_insert [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (D : Finset V) (cmax : ℕ) (buf' : Finset (Finset V)) (sNew : Finset V) :
    cutBufferUpdateAux G D cmax buf' sNew ⊆ insert sNew buf' := by
  classical
  unfold cutBufferUpdateAux; split_ifs
  · exact Finset.Subset.rfl
  · exact Finset.insert_subset_insert sNew (Finset.erase_subset _ _)
  all_goals exact Finset.subset_insert sNew buf'

lemma cutBufferUpdate_subset_insert [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (D : Finset V) (cmax : ℕ) (buf : Finset (Finset V)) (sNew : Finset V) :
    cutBufferUpdate G D cmax buf sNew ⊆ insert sNew buf := by
  classical
  unfold cutBufferUpdate; split_ifs
  · exact Finset.subset_insert sNew buf
  · exact (cutBufferUpdateAux_subset_insert G D cmax _ sNew).trans
      (Finset.insert_subset_insert sNew (Finset.filter_subset _ buf))

/-- Inserting a candidate cut `sNew` preserves the buffer capacity upper bound `cmax`. -/
theorem card_cutBufferUpdate_le [Fintype V] [DecidableEq V] (G : SimpleGraph V) (D : Finset V)
    {cmax : ℕ} {buf : Finset (Finset V)} (hcard : buf.card ≤ cmax) (sNew : Finset V) :
    (cutBufferUpdate G D cmax buf sNew).card ≤ cmax := by
  classical
  unfold cutBufferUpdate; split_ifs
  · exact hcard
  · unfold cutBufferUpdateAux
    set buf' := buf.filter fun sOld ↦ !cutDominates G sNew sOld
    have hsub :=
      Finset.card_le_card (Finset.filter_subset (fun sOld ↦ !cutDominates G sNew sOld) buf)
    split_ifs with h2 h3
    · exact (Finset.card_insert_le _ _).trans h2
    · have hsMin_mem :=
        (Classical.choose_spec (Finset.exists_min_image buf' (cutViolation G D) h3.2)).1
      have hpos := Finset.card_pos.mpr h3.2
      calc (insert sNew (buf'.erase _)).card ≤ (buf'.erase _).card + 1 := Finset.card_insert_le _ _
        _ = buf'.card - 1 + 1 := by rw [Finset.card_erase_of_mem hsMin_mem]
        _ = buf'.card := Nat.sub_add_cancel hpos
        _ ≤ buf.card := hsub
        _ ≤ cmax := hcard
    all_goals exact hsub.trans hcard

/-- `cutBufferUpdate` preserves the pairwise non-dominance invariant `NoCutDominated`. -/
theorem noCutDominated_cutBufferUpdate [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (D : Finset V) (cmax : ℕ) {buf : Finset (Finset V)} (hnd : NoCutDominated G buf)
    (sNew : Finset V) : NoCutDominated G (cutBufferUpdate G D cmax buf sNew) := by
  classical
  unfold cutBufferUpdate; split_ifs with h1
  · exact hnd
  · set buf' := buf.filter fun sOld ↦ !cutDominates G sNew sOld
    intro a ha b hb
    have haT := cutBufferUpdateAux_subset_insert G D cmax buf' sNew ha
    have hbT := cutBufferUpdateAux_subset_insert G D cmax buf' sNew hb
    rcases Finset.mem_insert.mp haT with rfl | ha' <;>
      rcases Finset.mem_insert.mp hbT with rfl | hb'
    · exact cutDominates_self G _
    · simpa using (Finset.mem_filter.mp hb').2
    · by_contra ht; exact h1 ⟨a, (Finset.mem_filter.mp ha').1, Bool.eq_true_of_not_eq_false ht⟩
    · exact hnd a (Finset.mem_filter.mp ha').1 b (Finset.mem_filter.mp hb').1

/-- Updating the buffer with a violated cut of size at most `k` preserves both the violatedness
invariant against `D` and Hall validity for every `k`-defensive dominating set `D'`. -/
theorem cutBufferUpdate_preserves_violators_and_valid [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D : Finset V) (cmax k : ℕ) {buf : Finset (Finset V)} (sNew : Finset V)
    (hbuf : ∀ S ∈ buf, S.card ≤ k ∧ 0 < cutViolation G D S)
    (hsNew : sNew.card ≤ k ∧ 0 < cutViolation G D sNew) :
    (∀ S ∈ cutBufferUpdate G D cmax buf sNew, S.card ≤ k ∧ 0 < cutViolation G D S) ∧
      (k ≤ Fintype.card V → ∀ D' : Finset V, G.IsKDefensiveDominatingSet k (D' : Set V) →
        ∀ S ∈ cutBufferUpdate G D cmax buf sNew,
          S.card ≤ (G.finsetClosedNeighborFinset S ∩ D').card ∧
            (S.card : ℝ) ≤ ∑ i ∈ G.finsetClosedNeighborFinset S, defenderIndicator D' i) := by
  have hmem : ∀ S ∈ cutBufferUpdate G D cmax buf sNew, S.card ≤ k ∧ 0 < cutViolation G D S :=
    fun S hS ↦ (Finset.mem_insert.mp (cutBufferUpdate_subset_insert G D cmax buf sNew hS)).elim
      (fun h ↦ h ▸ hsNew) (hbuf S)
  exact ⟨hmem, fun hk D' hD' S hS ↦ hallCut_sound_of_isKDefensiveDominatingSet hk hD' (hmem S hS).1⟩

end CutBufferUpdate

/-! ### 2. Preprocessing via $G^2$-Connected Attack Scenarios -/

section SquareConnectedPreprocessing

variable {V : Type*}

/-- Finset of exact-`k` attack scenarios inducing a connected subgraph in `G.square`. -/
noncomputable def squareConnectedKAttacks [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    Finset (Finset V) := by
  classical exact (allKAttacks V k).filter fun A ↦ (G.square.induce (A : Set V)).Connected

@[simp, grind =] lemma mem_squareConnectedKAttacks_iff [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {A : Finset V} :
    A ∈ squareConnectedKAttacks G k ↔ A.card = k ∧ (G.square.induce (A : Set V)).Connected := by
  classical simp [squareConnectedKAttacks, mem_allKAttacks_iff]

lemma squareConnectedKAttacks_subset_allKAttacks [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    squareConnectedKAttacks G k ⊆ allKAttacks V k := by classical exact Finset.filter_subset _ _

/-- Finset of attack scenarios of size at most `k` inducing a connected subgraph in `G.square`. -/
noncomputable def squareConnectedLeKAttacks [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    Finset (Finset V) := by
  classical exact Finset.univ.filter fun A : Finset V ↦
    A.card ≤ k ∧ (G.square.induce (A : Set V)).Connected

@[simp, grind =] lemma mem_squareConnectedLeKAttacks_iff [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {A : Finset V} :
    A ∈ squareConnectedLeKAttacks G k ↔ A.card ≤ k ∧ (G.square.induce (A : Set V)).Connected := by
  classical simp [squareConnectedLeKAttacks]

lemma squareConnectedKAttacks_subset_le [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    squareConnectedKAttacks G k ⊆ squareConnectedLeKAttacks G k := fun _ hA ↦
  let h := mem_squareConnectedKAttacks_iff.mp hA
  mem_squareConnectedLeKAttacks_iff.mpr ⟨h.1.le, h.2⟩

/-- **Unconditional `≤ k` Hall preprocessing equivalence** for `G^2`-connected attacks. -/
theorem isKDefensiveDominatingSet_iff_forall_squareConnectedLeKAttacks [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {k : ℕ} (hk : k ≤ Fintype.card V) (D : Finset V) :
    G.IsKDefensiveDominatingSet k (D : Set V) ↔
      ∀ A ∈ squareConnectedLeKAttacks G k,
        A.card ≤ (G.finsetClosedNeighborFinset A ∩ D).card := by
  rw [G.isKDefensiveDominatingSet_iff_forall_square_connected_hall hk (D : Set V)]
  refine forall_congr' fun A ↦ ?_
  rw [mem_squareConnectedLeKAttacks_iff, ← G.coe_finsetClosedNeighborFinset A, ← Finset.coe_inter,
    Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]; tauto

/-- Linear-inequality form of the unconditional `≤ k` `G^2`-connected Hall preprocessing
characterization. -/
theorem isKDefensiveDominatingSet_iff_forall_squareConnectedLeKAttacks_cut [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) {k : ℕ} (hk : k ≤ Fintype.card V) (D : Finset V) :
    G.IsKDefensiveDominatingSet k (D : Set V) ↔
      ∀ A ∈ squareConnectedLeKAttacks G k,
        (A.card : ℝ) ≤ ∑ i ∈ G.finsetClosedNeighborFinset A, defenderIndicator D i := by
  rw [isKDefensiveDominatingSet_iff_forall_squareConnectedLeKAttacks G hk D]
  exact forall₂_congr fun A _ ↦ card_le_inter_closedNeighborFinset_iff_cut G D A

/-- **Repaired exact-`k` $G^2$-connected preprocessing reduction** under the component-size
guard `∀ v, k ≤ |(G_v)|`. -/
theorem isKDefensiveDominatingSet_iff_forall_squareConnectedKAttacks [Fintype V]
    (G : SimpleGraph V) {k : ℕ} (hk_pos : 1 ≤ k)
    (hcomp : ∀ v : V, k ≤ Nat.card (G.connectedComponentMk v).supp) (D : Set V) :
    G.IsKDefensiveDominatingSet k D ↔
      ∀ A ∈ squareConnectedKAttacks G k, G.Defends D (A : Set V) := by
  rw [G.isKDefensiveDominatingSet_iff_forall_square_connected_exact hk_pos hcomp D]
  exact forall_congr' fun A ↦ by rw [mem_squareConnectedKAttacks_iff]; tauto

/-- Specialization of the exact-`k` $G^2$-connected preprocessing reduction to connected graphs
with `1 ≤ k ≤ Fintype.card V`. -/
theorem isKDefensiveDominatingSet_iff_forall_squareConnectedKAttacks_of_connected [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) {k : ℕ} (hk_pos : 1 ≤ k) (hk : k ≤ Fintype.card V)
    (D : Set V) :
    G.IsKDefensiveDominatingSet k D ↔
      ∀ A ∈ squareConnectedKAttacks G k, G.Defends D (A : Set V) := by
  rw [G.isKDefensiveDominatingSet_iff_forall_square_connected_exact_of_connected hG hk_pos hk D]
  exact forall_congr' fun A ↦ by rw [mem_squareConnectedKAttacks_iff]; tauto

/-- Separation witness on $K_1 \oplus K_3$ demonstrating that exact-`k` $G^2$-connected attacks do
not characterize `IsKDefensiveDominatingSet` without a minimum component-cardinality guard. -/
theorem squareConnectedKAttacks_k1_sum_k3_separation :
    let G : SimpleGraph (Fin 1 ⊕ Fin 3) := (⊤ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 3))
    let D : Set (Fin 1 ⊕ Fin 3) := Set.range Sum.inr
    (∀ A ∈ squareConnectedKAttacks G 2, G.Defends D (A : Set (Fin 1 ⊕ Fin 3))) ∧
      ¬ G.IsKDefensiveDominatingSet 2 D := by
  intro G D; have hsep := SimpleGraph.exists_square_connected_exact_vs_kDefDom_fin_four
  exact ⟨fun A hA ↦ hsep.1 A ((mem_squareConnectedKAttacks_iff.mp hA).1)
    ((mem_squareConnectedKAttacks_iff.mp hA).2), hsep.2⟩

end SquareConnectedPreprocessing

end Papers.arxiv_2605_17982
