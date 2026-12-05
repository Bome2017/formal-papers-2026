module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Dütting, Federico Fusco, Silvio
   Lattanzi, Ashkan Norouzi-Fard, Ola Svensson, Morteza Zadimoghaddam, "A General Framework for
   Dynamic Consistent Submodular Maximization", arXiv:2606.04946,
   https://arxiv.org/abs/2606.04946. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Matroid.Basic
public import Papers.arxiv_2606_04946.Defs
import Mathlib.Combinatorics.Matroid.Minor.Restrict
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Feasible Matroid Transitions (Appendix A)

Formalization of the feasible matroid transition construction (Appendix A, `main.tex:760-771`)
from *A General Framework for Dynamic Consistent Submodular Maximization* (`arXiv:2606.04946`):
given any two finite independent sets `A` and `B` of a matroid `M`, construct a feasible sequence
of intermediate independent sets from `A` to `B` and spread it uniformly over `L ≥ 1` transition
window steps.

## Main definitions

* `chunkStepIdx`: uniform step index `⌊s * m / L⌋` spreading `m` elementary steps across `L` rounds.
* `chunkedTransition`: feasible matroid interpolation between independent sets `A, B` over `L`
  steps.

## Main results

* `matroid_feasible_step_seq`: existence of an elementary feasible transition sequence of length
  `max |A \ B| |B \ A|` between any two independent sets `A` and `B`.
* `matroid_feasible_partition`: Appendix A paired partition of `A \ B` and `B \ A` when
  `|A| = |B|`.
* `chunkedTransition_indep`, `chunkedTransition_last`, `chunkedTransition_first_symmDiff_le`,
  `chunkedTransition_step_symmDiff_le`: feasibility, endpoint exactness, and per-step consistency
  bounds for `chunkedTransition`.
-/

public section

namespace Papers.arxiv_2606_04946

open scoped symmDiff

section FeasibleMatroidTransition

variable {α : Type*} [DecidableEq α]

/-- Elementary feasible matroid transition sequence between any two finite independent sets `A`
and `B`: reaches `B` from `A` in `m = max |A \ B| |B \ A|` steps while keeping every intermediate
set independent, inside `A ∪ B`, containing `A ∩ B`, and changing at most `2` elements per step
(at most `1` insertion and `1` deletion). -/
theorem matroid_feasible_step_seq (M : Matroid α) {A B : Finset α}
    (hA : M.Indep (A : Set α)) (hB : M.Indep (B : Set α)) :
    ∃ seq : ℕ → Finset α,
      let m := max (A \ B).card (B \ A).card
      seq 0 = A ∧ seq m = B ∧
      (∀ r ≤ m, M.Indep (seq r : Set α)) ∧
      (∀ r ≤ m, A ∩ B ⊆ seq r ∧ seq r ⊆ A ∪ B) ∧
      (∀ r < m, (seq (r + 1) \ seq r).card ≤ 1 ∧ (seq r \ seq (r + 1)).card ≤ 1) := by
  suffices h : ∀ (m : ℕ) (A : Finset α), M.Indep (A : Set α) →
      max (A \ B).card (B \ A).card = m →
      ∃ seq : ℕ → Finset α,
        seq 0 = A ∧ seq m = B ∧
        (∀ r ≤ m, M.Indep (seq r : Set α)) ∧
        (∀ r ≤ m, A ∩ B ⊆ seq r ∧ seq r ⊆ A ∪ B) ∧
        (∀ r < m, (seq (r + 1) \ seq r).card ≤ 1 ∧ (seq r \ seq (r + 1)).card ≤ 1) by
    exact h _ A hA rfl
  intro m
  induction m with
  | zero =>
    intro A hA hm
    have hAB : A = B := by
      have h1 : (A \ B).card = 0 := by omega
      have h2 : (B \ A).card = 0 := by omega
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h1 h2
      exact Finset.Subset.antisymm h1 h2
    subst hAB
    exact ⟨fun _ => A, rfl, rfl, fun _ _ => hA, fun _ _ => by simp, fun _ hr => by omega⟩
  | succ m ih =>
    intro A hA hm
    have hstep : ∃ A' : Finset α,
        M.Indep (A' : Set α) ∧
        A ∩ B ⊆ A' ∧ A' ⊆ A ∪ B ∧
        (A' \ A).card ≤ 1 ∧ (A \ A').card ≤ 1 ∧
        max (A' \ B).card (B \ A').card = m := by
      rcases lt_trichotomy A.card B.card with hlt | heq | hgt
      · obtain ⟨b, hbB, hbA, hind⟩ := hA.augment_finset hB hlt
        refine ⟨insert b A, by simpa using hind, ?_, ?_, ?_, ?_, ?_⟩
        · exact Finset.Subset.trans Finset.inter_subset_left (Finset.subset_insert b A)
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_union] at hx ⊢
          rcases hx with rfl | hxA
          · exact Or.inr hbB
          · exact Or.inl hxA
        · have hsub : insert b A \ A ⊆ {b} := by
            intro x hx
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            tauto
          exact le_trans (Finset.card_le_card hsub) (by simp)
        · simp [Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_insert b A)]
        · have h1 : insert b A \ B = A \ B := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]; constructor
            · rintro ⟨rfl | hx, hxn⟩
              · exact absurd hbB hxn
              · exact ⟨hx, hxn⟩
            · rintro ⟨hx, hxn⟩; exact ⟨Or.inr hx, hxn⟩
          have h2 : B \ insert b A = (B \ A).erase b := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
          have hb_mem : b ∈ B \ A := Finset.mem_sdiff.mpr ⟨hbB, hbA⟩
          have hcard_lt : (A \ B).card < (B \ A).card := by
            have hAeq : A.card = (A \ B).card + (A ∩ B).card :=
              (Finset.card_sdiff_add_card_inter A B).symm
            have hBeq : B.card = (B \ A).card + (B ∩ A).card :=
              (Finset.card_sdiff_add_card_inter B A).symm
            rw [Finset.inter_comm] at hBeq
            omega
          have hmax_eq : (B \ A).card = m + 1 := by
            rw [max_eq_right (le_of_lt hcard_lt)] at hm
            exact hm
          rw [h1, h2, Finset.card_erase_of_mem hb_mem]
          omega
      · have hcards_eq : (A \ B).card = (B \ A).card := by
          have hAeq : A.card = (A \ B).card + (A ∩ B).card :=
            (Finset.card_sdiff_add_card_inter A B).symm
          have hBeq : B.card = (B \ A).card + (B ∩ A).card :=
            (Finset.card_sdiff_add_card_inter B A).symm
          rw [Finset.inter_comm] at hBeq
          omega
        have hneA : (A \ B).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨a, ha⟩ := hneA
        have haA : a ∈ A := (Finset.mem_sdiff.mp ha).1
        have haB : a ∉ B := (Finset.mem_sdiff.mp ha).2
        have hAe_ind : M.Indep ((A.erase a : Finset α) : Set α) :=
          hA.subset (by intro x hx; exact Finset.mem_of_mem_erase hx)
        have hcard_lt : (A.erase a).card < B.card := by
          have hpos : 0 < A.card := Finset.card_pos.mpr ⟨a, haA⟩
          rw [Finset.card_erase_of_mem haA]; omega
        obtain ⟨b, hbB, hbAe, hind⟩ := hAe_ind.augment_finset hB hcard_lt
        have hbA : b ∉ A := by
          intro hmem
          by_cases hba : b = a
          · exact haB (hba ▸ hbB)
          · exact hbAe (Finset.mem_erase.mpr ⟨hba, hmem⟩)
        refine ⟨insert b (A.erase a), by simpa using hind, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx
          have hxA := (Finset.mem_inter.mp hx).1
          have hxB := (Finset.mem_inter.mp hx).2
          have hxa : x ≠ a := fun h => haB (h ▸ hxB)
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxa, hxA⟩)
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_union] at hx ⊢
          rcases hx with rfl | ⟨_, hxA⟩
          · exact Or.inr hbB
          · exact Or.inl hxA
        · have hsub : insert b (A.erase a) \ A ⊆ {b} := by
            intro x hx
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase,
              Finset.mem_singleton] at hx ⊢
            tauto
          exact le_trans (Finset.card_le_card hsub) (by simp)
        · have hsub : A \ insert b (A.erase a) ⊆ {a} := by
            intro x hx
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase,
              Finset.mem_singleton] at hx ⊢
            by_cases hxa : x = a <;> tauto
          exact le_trans (Finset.card_le_card hsub) (by simp)
        · have h1 : insert b (A.erase a) \ B = (A \ B).erase a := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨rfl | ⟨hxa, hxA⟩, hxB⟩
              · exact absurd hbB hxB
              · exact ⟨hxa, hxA, hxB⟩
            · rintro ⟨hxa, hxA, hxB⟩
              exact ⟨Or.inr ⟨hxa, hxA⟩, hxB⟩
          have h2 : B \ insert b (A.erase a) = (B \ A).erase b := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨hxB, hnot⟩
              push Not at hnot
              have hxb : x ≠ b := hnot.1
              have hxA : x ∉ A := fun h => hnot.2 (fun hxa => haB (hxa ▸ hxB)) h
              exact ⟨hxb, hxB, hxA⟩
            · rintro ⟨hxb, hxB, hxA⟩
              refine ⟨hxB, ?_⟩
              rintro (rfl | ⟨_, hxA'⟩)
              · exact hxb rfl
              · exact hxA hxA'
          rw [h1, h2, Finset.card_erase_of_mem ha,
            Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hbB, hbA⟩)]
          omega
      · have hcard_gt : (B \ A).card < (A \ B).card := by
          have hAeq : A.card = (A \ B).card + (A ∩ B).card :=
            (Finset.card_sdiff_add_card_inter A B).symm
          have hBeq : B.card = (B \ A).card + (B ∩ A).card :=
            (Finset.card_sdiff_add_card_inter B A).symm
          rw [Finset.inter_comm] at hBeq
          omega
        have hmax_eq : (A \ B).card = m + 1 := by
          rw [max_eq_left (le_of_lt hcard_gt)] at hm
          exact hm
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (A \ B).card)
        have haA : a ∈ A := (Finset.mem_sdiff.mp ha).1
        have haB : a ∉ B := (Finset.mem_sdiff.mp ha).2
        refine ⟨A.erase a, hA.subset (by intro x hx; exact Finset.mem_of_mem_erase hx), ?_, ?_,
          ?_, ?_, ?_⟩
        · intro x hx
          exact Finset.mem_erase.mpr ⟨fun h => haB (h ▸ (Finset.mem_inter.mp hx).2),
            (Finset.mem_inter.mp hx).1⟩
        · exact Finset.Subset.trans (Finset.erase_subset a A) Finset.subset_union_left
        · simp [Finset.sdiff_eq_empty_iff_subset.mpr (Finset.erase_subset a A)]
        · have hsub : A \ A.erase a ⊆ {a} := by
            intro x hx
            simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton] at hx ⊢
            by_cases hxa : x = a <;> tauto
          exact le_trans (Finset.card_le_card hsub) (by simp)
        · have h1 : A.erase a \ B = (A \ B).erase a := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
          have h2 : B \ A.erase a = B \ A := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]
            constructor
            · rintro ⟨hxB, hnot⟩
              exact ⟨hxB, fun hxA => hnot ⟨fun h => haB (h ▸ hxB), hxA⟩⟩
            · rintro ⟨hxB, hxA⟩
              exact ⟨hxB, fun h => hxA h.2⟩
          rw [h1, h2, Finset.card_erase_of_mem ha]
          omega
    obtain ⟨A', hA', hABsub, hA'sub, hadd, hrem, hm'⟩ := hstep
    obtain ⟨seq', h0, hm_eq, hind', hbounds', hsteps'⟩ := ih A' hA' hm'
    refine ⟨fun r => match r with | 0 => A | r + 1 => seq' r, rfl, hm_eq, ?_, ?_, ?_⟩
    · intro r hr
      cases r with
      | zero => exact hA
      | succ r' => exact hind' r' (by omega)
    · intro r hr
      cases r with
      | zero => exact ⟨Finset.inter_subset_left, Finset.subset_union_left⟩
      | succ r' =>
        have hb := hbounds' r' (by omega)
        constructor
        · have hsub : A ∩ B ⊆ A' ∩ B := Finset.subset_inter hABsub Finset.inter_subset_right
          exact Finset.Subset.trans hsub hb.1
        · have hsub : A' ∪ B ⊆ A ∪ B := Finset.union_subset hA'sub Finset.subset_union_right
          exact Finset.Subset.trans hb.2 hsub
    · intro r hr
      cases r with
      | zero => simpa [h0] using And.intro hadd hrem
      | succ r' => exact hsteps' r' (by omega)

/-- Multi-step symmetric-difference bound along any feasible transition sequence. -/
theorem step_seq_symmDiff_le {seq : ℕ → Finset α} {m : ℕ}
    (hsteps : ∀ r < m, (seq (r + 1) \ seq r).card ≤ 1 ∧ (seq r \ seq (r + 1)).card ≤ 1)
    {r₁ r₂ : ℕ} (h12 : r₁ ≤ r₂) (h2m : r₂ ≤ m) :
    (seq r₂ ∆ seq r₁).card ≤ 2 * (r₂ - r₁) := by
  induction r₂, h12 using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hs := hsteps k (by omega)
    have h1 : (seq (k + 1) ∆ seq k).card ≤ 2 := by
      rw [card_symmDiff_eq_card_sdiff_add]
      omega
    have htri := card_symmDiff_triangle (seq (k + 1)) (seq k) (seq r₁)
    have ih' := ih (by omega)
    omega

/-- Appendix A feasible partition theorem (`main.tex:760-771`): when two independent sets `A, B`
have equal cardinality, `A \ B` and `B \ A` can be paired as `a_0, ..., a_{m-1}` and
`b_0, ..., b_{m-1}` so that every prefix swap `(A ∩ B) ∪ {b_j | j < r} ∪ {a_j | r ≤ j}` is
independent in `M`. -/
theorem matroid_feasible_partition (M : Matroid α) {A B : Finset α}
    (hA : M.Indep (A : Set α)) (hB : M.Indep (B : Set α)) (hcard : A.card = B.card) :
    ∃ (a b : List α),
      a.Nodup ∧ b.Nodup ∧
      a.toFinset = A \ B ∧ b.toFinset = B \ A ∧
      a.length = b.length ∧
      ∀ r ≤ a.length,
        M.Indep (((A ∩ B) ∪ (b.take r).toFinset ∪ (a.drop r).toFinset : Finset α) : Set α) := by
  suffices h : ∀ (m : ℕ) (A : Finset α), M.Indep (A : Set α) → A.card = B.card →
      (A \ B).card = m →
      ∃ (a b : List α),
        a.Nodup ∧ b.Nodup ∧
        a.toFinset = A \ B ∧ b.toFinset = B \ A ∧
        a.length = m ∧ b.length = m ∧
        ∀ r ≤ m,
          M.Indep (((A ∩ B) ∪ (b.take r).toFinset ∪ (a.drop r).toFinset : Finset α) : Set α) by
    obtain ⟨a, b, ha, hb, hfa, hfb, hla, hlb, hind⟩ := h (A \ B).card A hA hcard rfl
    exact ⟨a, b, ha, hb, hfa, hfb, by omega, fun r hr => hind r (by omega)⟩
  intro m
  induction m with
  | zero =>
    intro A hA hcard hm
    have hAB : A = B := by
      have h1 : A ⊆ B := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hm)
      exact Finset.eq_of_subset_of_card_le h1 (by omega)
    subst hAB
    refine ⟨[], [], List.nodup_nil, List.nodup_nil, by simp, by simp, rfl, rfl, ?_⟩
    intro r hr
    have hr0 : r = 0 := by omega
    subst hr0
    simpa using hA
  | succ m ih =>
    intro A hA hcard hm
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < (A \ B).card)
    have haA : a₀ ∈ A := (Finset.mem_sdiff.mp ha₀).1
    have haB : a₀ ∉ B := (Finset.mem_sdiff.mp ha₀).2
    have hAe_ind : M.Indep ((A.erase a₀ : Finset α) : Set α) :=
      hA.subset (by intro x hx; exact Finset.mem_of_mem_erase hx)
    have hlt : (A.erase a₀).card < B.card := by
      have hpos : 0 < A.card := Finset.card_pos.mpr ⟨a₀, haA⟩
      rw [Finset.card_erase_of_mem haA]; omega
    obtain ⟨b₀, hbB, hbAe, hind⟩ := hAe_ind.augment_finset hB hlt
    have hbA : b₀ ∉ A := by
      intro hmem
      by_cases hba : b₀ = a₀
      · exact haB (hba ▸ hbB)
      · exact hbAe (Finset.mem_erase.mpr ⟨hba, hmem⟩)
    let A' := insert b₀ (A.erase a₀)
    have hA'_ind : M.Indep (A' : Set α) := by simpa [A'] using hind
    have hA'_card : A'.card = B.card := by
      rw [Finset.card_insert_of_notMem hbAe, Finset.card_erase_of_mem haA]
      omega
    have hA'_sdiff : A' \ B = (A \ B).erase a₀ := by
      ext x; simp only [A', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hxa, hxA⟩, hxB⟩
        · exact absurd hbB hxB
        · exact ⟨hxa, hxA, hxB⟩
      · rintro ⟨hxa, hxA, hxB⟩; exact ⟨Or.inr ⟨hxa, hxA⟩, hxB⟩
    have hB_sdiff : B \ A' = (B \ A).erase b₀ := by
      ext x; simp only [A', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨hxB, hnot⟩
        push Not at hnot
        exact ⟨hnot.1, hxB, fun hxA => hnot.2 (fun h => haB (h ▸ hxB)) hxA⟩
      · rintro ⟨hxb, hxB, hxA⟩
        refine ⟨hxB, ?_⟩
        rintro (rfl | ⟨_, hxA'⟩)
        · exact hxb rfl
        · exact hxA hxA'
    have hA'_inter : A' ∩ B = insert b₀ (A ∩ B) := by
      ext x; simp only [A', Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | ⟨_, hxA⟩, hxB⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hxA, hxB⟩
      · rintro (rfl | ⟨hxA, hxB⟩)
        · exact ⟨Or.inl rfl, hbB⟩
        · exact ⟨Or.inr ⟨fun h => haB (h ▸ hxB), hxA⟩, hxB⟩
    have hm' : (A' \ B).card = m := by
      rw [hA'_sdiff, Finset.card_erase_of_mem ha₀]; omega
    obtain ⟨as, bs, has, hbs, hfas, hfbs, hlas, hlbs, hinds⟩ := ih A' hA'_ind hA'_card hm'
    have ha_not : a₀ ∉ as := by
      intro hmem
      have : a₀ ∈ as.toFinset := List.mem_toFinset.mpr hmem
      rw [hfas, hA'_sdiff] at this
      exact (Finset.mem_erase.mp this).1 rfl
    have hb_not : b₀ ∉ bs := by
      intro hmem
      have : b₀ ∈ bs.toFinset := List.mem_toFinset.mpr hmem
      rw [hfbs, hB_sdiff] at this
      exact (Finset.mem_erase.mp this).1 rfl
    refine ⟨a₀ :: as, b₀ :: bs, List.nodup_cons.mpr ⟨ha_not, has⟩,
      List.nodup_cons.mpr ⟨hb_not, hbs⟩, ?_, ?_, by simp [hlas], by simp [hlbs], ?_⟩
    · rw [List.toFinset_cons, hfas, hA'_sdiff, Finset.insert_erase ha₀]
    · rw [List.toFinset_cons, hfbs, hB_sdiff,
        Finset.insert_erase (Finset.mem_sdiff.mpr ⟨hbB, hbA⟩)]
    · intro r hr
      cases r with
      | zero =>
        have heq : (A ∩ B) ∪ ([] : List α).toFinset ∪ (a₀ :: as).toFinset = A := by
          rw [List.toFinset_nil, Finset.union_empty, List.toFinset_cons, hfas, hA'_sdiff,
            Finset.insert_erase ha₀]
          ext x
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          by_cases hx : x ∈ B <;> tauto
        rw [List.take_zero, List.drop_zero, heq]
        exact hA
      | succ r' =>
        have hstep := hinds r' (by omega)
        have heq : (A ∩ B) ∪ ((b₀ :: bs).take (r' + 1)).toFinset ∪
              ((a₀ :: as).drop (r' + 1)).toFinset =
            (A' ∩ B) ∪ (bs.take r').toFinset ∪ (as.drop r').toFinset := by
          rw [hA'_inter, List.take_succ_cons, List.toFinset_cons, List.drop_succ_cons]
          ext x
          simp only [Finset.mem_union, Finset.mem_insert]
          tauto
        rw [heq]
        exact hstep

/-- Chunked transition index at step `s ∈ {0, ..., L}`: `chunkStepIdx m L s = (s * m) / L`. -/
@[expose] def chunkStepIdx (m L s : ℕ) : ℕ := (s * m) / L

theorem chunkStepIdx_zero (m L : ℕ) : chunkStepIdx m L 0 = 0 := by
  simp [chunkStepIdx]

theorem chunkStepIdx_self (m : ℕ) {L : ℕ} (hL : 0 < L) : chunkStepIdx m L L = m := by
  simp [chunkStepIdx, Nat.mul_div_cancel_left _ hL]

theorem chunkStepIdx_mono (m L : ℕ) {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    chunkStepIdx m L s₁ ≤ chunkStepIdx m L s₂ :=
  Nat.div_le_div_right (Nat.mul_le_mul_right m h)

theorem chunkStepIdx_le (m : ℕ) {L s : ℕ} (hL : 0 < L) (hs : s ≤ L) :
    chunkStepIdx m L s ≤ m := by
  simpa [chunkStepIdx_self m hL] using chunkStepIdx_mono m L hs

theorem chunkStepIdx_succ_sub_le (m : ℕ) {L : ℕ} (hL : 0 < L) (s : ℕ) :
    chunkStepIdx m L (s + 1) - chunkStepIdx m L s ≤ m / L + 1 := by
  simp only [chunkStepIdx]
  have h1 := Nat.div_add_mod (s * m) L
  have h2 := Nat.div_add_mod m L
  have hm1 := Nat.mod_lt (s * m) hL
  have hm2 := Nat.mod_lt m hL
  have hmul : (s + 1) * m = s * m + m := by ring
  rw [hmul]
  have hlt : s * m + m < ((s * m) / L + m / L + 2) * L := by nlinarith
  have hdiv : (s * m + m) / L < (s * m) / L + m / L + 2 :=
    (Nat.div_lt_iff_lt_mul hL).mpr hlt
  have hle : (s * m + m) / L ≤ (m / L + 1) + (s * m) / L := by
    have := Nat.lt_succ_iff.mp hdiv
    omega
  exact Nat.sub_le_of_le_add hle

/-- Chunked feasible transition from independent set `A` to independent set `B` over `L ≥ 1`
steps: at step `j ∈ {0, ..., L - 1}` outputs `seq (chunkStepIdx m L (j + 1))`, reaching `B`
at `j = L - 1` while keeping every intermediate set independent and changing at most
`2 * (max |A \ B| |B \ A| / L + 1)` elements per step. -/
noncomputable def chunkedTransition (M : Matroid α) {A B : Finset α}
    (hA : M.Indep (A : Set α)) (hB : M.Indep (B : Set α)) (L : ℕ) (j : ℕ) : Finset α :=
  let seq := (matroid_feasible_step_seq M hA hB).choose
  let m := max (A \ B).card (B \ A).card
  seq (chunkStepIdx m L (j + 1))

theorem chunkedTransition_indep (M : Matroid α) {A B : Finset α}
    (hA : M.Indep (A : Set α)) (hB : M.Indep (B : Set α)) {L j : ℕ} (hL : 0 < L) (hj : j < L) :
    M.Indep ((chunkedTransition M hA hB L j : Finset α) : Set α) := by
  unfold chunkedTransition
  dsimp only
  have hspec := (matroid_feasible_step_seq M hA hB).choose_spec
  exact hspec.2.2.1 _ (chunkStepIdx_le _ hL (by omega))

theorem chunkedTransition_subset_union (M : Matroid α) {A B : Finset α}
    (hA : M.Indep (A : Set α)) (hB : M.Indep (B : Set α)) {L j : ℕ} (hL : 0 < L) (hj : j < L) :
    chunkedTransition M hA hB L j ⊆ A ∪ B := by
  unfold chunkedTransition
  dsimp only
  have hspec := (matroid_feasible_step_seq M hA hB).choose_spec
  exact (hspec.2.2.2.1 _ (chunkStepIdx_le _ hL (by omega))).2

theorem chunkedTransition_last (M : Matroid α) {A B : Finset α}
    (hA : M.Indep (A : Set α)) (hB : M.Indep (B : Set α)) {L : ℕ} (hL : 0 < L) :
    chunkedTransition M hA hB L (L - 1) = B := by
  unfold chunkedTransition
  dsimp only
  have hspec := (matroid_feasible_step_seq M hA hB).choose_spec
  have h1 : L - 1 + 1 = L := by omega
  rw [h1, chunkStepIdx_self _ hL]
  exact hspec.2.1

theorem chunkedTransition_first_symmDiff_le (M : Matroid α) {A B : Finset α}
    (hA : M.Indep (A : Set α)) (hB : M.Indep (B : Set α)) {L : ℕ} (hL : 0 < L) :
    (chunkedTransition M hA hB L 0 ∆ A).card ≤ 2 * ((A ∆ B).card / L + 1) := by
  unfold chunkedTransition
  dsimp only
  set seq := (matroid_feasible_step_seq M hA hB).choose
  set m := max (A \ B).card (B \ A).card
  have hspec := (matroid_feasible_step_seq M hA hB).choose_spec
  have hseq0 : seq (chunkStepIdx m L 0) = A := by rw [chunkStepIdx_zero]; exact hspec.1
  have htri : (seq (chunkStepIdx m L (0 + 1)) ∆ seq (chunkStepIdx m L 0)).card ≤
      2 * (chunkStepIdx m L (0 + 1) - chunkStepIdx m L 0) :=
    step_seq_symmDiff_le hspec.2.2.2.2
      (chunkStepIdx_mono m L (Nat.zero_le 1)) (chunkStepIdx_le m hL hL)
  rw [hseq0] at htri
  have hdiff := chunkStepIdx_succ_sub_le m hL 0
  have hmle : m ≤ (A ∆ B).card := by
    rw [card_symmDiff_eq_card_sdiff_add]
    exact max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hdiv : m / L ≤ (A ∆ B).card / L := Nat.div_le_div_right hmle
  omega

theorem chunkedTransition_step_symmDiff_le (M : Matroid α) {A B : Finset α}
    (hA : M.Indep (A : Set α)) (hB : M.Indep (B : Set α)) {L j : ℕ}
    (hL : 0 < L) (hj : j + 1 < L) :
    (chunkedTransition M hA hB L (j + 1) ∆ chunkedTransition M hA hB L j).card ≤
      2 * ((A ∆ B).card / L + 1) := by
  unfold chunkedTransition
  dsimp only
  set seq := (matroid_feasible_step_seq M hA hB).choose
  set m := max (A \ B).card (B \ A).card
  have hspec := (matroid_feasible_step_seq M hA hB).choose_spec
  have htri : (seq (chunkStepIdx m L (j + 1 + 1)) ∆ seq (chunkStepIdx m L (j + 1))).card ≤
      2 * (chunkStepIdx m L (j + 1 + 1) - chunkStepIdx m L (j + 1)) :=
    step_seq_symmDiff_le hspec.2.2.2.2
      (chunkStepIdx_mono m L (Nat.le_succ (j + 1))) (chunkStepIdx_le m hL (by omega))
  have hdiff := chunkStepIdx_succ_sub_le m hL (j + 1)
  have hmle : m ≤ (A ∆ B).card := by
    rw [card_symmDiff_eq_card_sdiff_add]
    exact max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hdiv : m / L ≤ (A ∆ B).card / L := Nat.div_le_div_right hmle
  omega

end FeasibleMatroidTransition

end Papers.arxiv_2606_04946
