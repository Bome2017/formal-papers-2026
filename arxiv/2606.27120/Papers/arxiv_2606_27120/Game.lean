module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Jakovac, Sandi Klavžar, Mirjana
   Mikalački, Andrej Taranenko, "Maker-Breaker Sabotage Game", arXiv:2606.27120,
   https://arxiv.org/abs/2606.27120. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Maker-Breaker Sabotage Game, Sabotage Number, and Subgraph Monotonicity

This module formalizes the Maker-Breaker sabotage game on finite simple graphs, the minimax game
values `sabotageRunnerVal` and `sabotageBlockerVal`, the sabotage number `sabotageNumber`
($\mathrm{sab}(G)$), closed-component and injective-image invariance lemmas, and subgraph
monotonicity from Sections 1 and 2 of Jakovac, Klavžar, Mikalački, and Taranenko,
*Maker-Breaker Sabotage Game* (`arXiv:2606.27120`).

## Main declarations

* `Papers.arxiv_2606_27120.sabotageRunnerVal`,
  `Papers.arxiv_2606_27120.sabotageBlockerVal`: optimal number of visited vertices from Runner's
  turn and Blocker's turn given current vertex `v`, visited vertex finset `vis`, and remaining
  available edge finset `rem`, together with monotonicity in `rem` and `vis`, disjoint-visited
  shift identities, closed-component reduction, and injective map invariance.
* `Papers.arxiv_2606_27120.sabotageNumber`: the sabotage number $\mathrm{sab}(G)$ of a finite
  simple graph `G`.
* `Papers.arxiv_2606_27120.copy_sabotageNumber_le`,
  `Papers.arxiv_2606_27120.sabotageNumber_le_of_copy`,
  `Papers.arxiv_2606_27120.sabotageNumber_le_of_isContained`,
  `Papers.arxiv_2606_27120.sabotageNumber_mono`,
  `Papers.arxiv_2606_27120.iso_sabotageNumber_eq`: subgraph monotonicity and isomorphism
  invariance of $\mathrm{sab}(G)$.

## Source correspondence

* Section 1 (p. 2, game definition): `sabotageRunnerVal`, `sabotageBlockerVal`, `sabotageNumber`.
* `\label{lem:subgraph}`: `copy_sabotageNumber_le`, `sabotageNumber_le_of_copy`,
  `sabotageNumber_le_of_isContained`, `sabotageNumber_mono`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_27120

open SimpleGraph

/-! ### Minimax Game Values -/

section GameValues

mutual

/-- Optimal number of visited vertices in the Maker-Breaker sabotage game from Runner's turn at
current vertex `v`, given already-visited vertex finset `vis` and remaining available edges `rem`.
Runner traverses an available non-loop edge `s(v, w) ∈ rem` (`w ≠ v`) to maximize the resulting
Blocker-turn value, or stops with score `vis.card` if no such edge exists. -/
def sabotageRunnerVal {V : Type*} [Fintype V] [DecidableEq V]
    (v : V) (vis : Finset V) (rem : Finset (Sym2 V)) : ℕ :=
  let moves := Finset.univ.filter fun w : V ↦ w ≠ v ∧ s(v, w) ∈ rem
  if h : moves.Nonempty then
    moves.attach.sup' h.attach fun ⟨w, hw⟩ ↦
      have : (rem.erase s(v, w)).card < rem.card :=
        Finset.card_erase_lt_of_mem (Finset.mem_filter.mp hw).2.2
      sabotageBlockerVal w (insert w vis) (rem.erase s(v, w))
  else
    vis.card
termination_by rem.card

/-- Optimal number of visited vertices in the Maker-Breaker sabotage game from Blocker's turn at
current vertex `v`, given already-visited vertex finset `vis` and remaining available edges `rem`.
Blocker deletes one edge `e ∈ rem` to minimize the resulting Runner-turn value, or the game ends
with score `vis.card` when `rem` is empty. -/
def sabotageBlockerVal {V : Type*} [Fintype V] [DecidableEq V]
    (v : V) (vis : Finset V) (rem : Finset (Sym2 V)) : ℕ :=
  if h : rem.Nonempty then
    rem.attach.inf' h.attach fun ⟨e, he⟩ ↦
      have : (rem.erase e).card < rem.card := Finset.card_erase_lt_of_mem he
      sabotageRunnerVal v vis (rem.erase e)
  else
    vis.card
termination_by rem.card

end

section DecEq

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem sabotageRunnerVal_def (v : V) (vis : Finset V) (rem : Finset (Sym2 V)) :
    sabotageRunnerVal v vis rem =
      if h : (Finset.univ.filter fun w : V ↦ w ≠ v ∧ s(v, w) ∈ rem).Nonempty then
        (Finset.univ.filter fun w : V ↦ w ≠ v ∧ s(v, w) ∈ rem).sup' h
          fun w ↦ sabotageBlockerVal w (insert w vis) (rem.erase s(v, w))
      else vis.card := by
  rw [sabotageRunnerVal]; dsimp only; split_ifs with h
  · exact le_antisymm (Finset.sup'_le _ _ fun ⟨w, hw⟩ _ ↦
        Finset.le_sup' (fun u ↦ sabotageBlockerVal u (insert u vis) (rem.erase s(v, u))) hw)
      (Finset.sup'_le _ _ fun w hw ↦ Finset.le_sup'
        (fun u : {x // x ∈ Finset.univ.filter fun w : V ↦ w ≠ v ∧ s(v, w) ∈ rem} ↦
          sabotageBlockerVal u.1 (insert u.1 vis) (rem.erase s(v, u.1)))
        (Finset.mem_attach _ ⟨w, hw⟩))
  · rfl

theorem sabotageBlockerVal_def (v : V) (vis : Finset V) (rem : Finset (Sym2 V)) :
    sabotageBlockerVal v vis rem =
      if h : rem.Nonempty then rem.inf' h fun e ↦ sabotageRunnerVal v vis (rem.erase e)
      else vis.card := by
  rw [sabotageBlockerVal]; split_ifs with h
  · exact le_antisymm (Finset.le_inf' _ _ fun e he ↦
        Finset.inf'_le (fun u : {x // x ∈ rem} ↦ sabotageRunnerVal v vis (rem.erase u.1))
          (Finset.mem_attach _ ⟨e, he⟩))
      (Finset.le_inf' _ _ fun ⟨e, he⟩ _ ↦
        Finset.inf'_le (fun u ↦ sabotageRunnerVal v vis (rem.erase u)) he)
  · rfl

@[simp, grind =]
theorem sabotageRunnerVal_empty (v : V) (vis : Finset V) :
    sabotageRunnerVal v vis ∅ = vis.card := by simp [sabotageRunnerVal_def]

@[simp, grind =]
theorem sabotageBlockerVal_empty (v : V) (vis : Finset V) :
    sabotageBlockerVal v vis ∅ = vis.card := by simp [sabotageBlockerVal_def]

theorem sabotageRunnerVal_eq_card_of_forall {v : V} {vis : Finset V} {rem : Finset (Sym2 V)}
    (h : ∀ w, w ≠ v → s(v, w) ∉ rem) :
    sabotageRunnerVal v vis rem = vis.card := by
  have hempty : (Finset.univ.filter fun w : V ↦ w ≠ v ∧ s(v, w) ∈ rem) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun w _ hw ↦ h w hw.1 hw.2
  simp [sabotageRunnerVal_def, hempty]

theorem sabotageBlockerVal_eq_card_of_empty {v : V} {vis : Finset V} {rem : Finset (Sym2 V)}
    (h : rem = ∅) : sabotageBlockerVal v vis rem = vis.card := by
  subst h; exact sabotageBlockerVal_empty v vis

theorem sabotageRunnerVal_eq_sup' {v : V} {vis : Finset V} {rem : Finset (Sym2 V)}
    (h : (Finset.univ.filter fun w : V ↦ w ≠ v ∧ s(v, w) ∈ rem).Nonempty) :
    sabotageRunnerVal v vis rem =
      (Finset.univ.filter fun w : V ↦ w ≠ v ∧ s(v, w) ∈ rem).sup' h
        fun w ↦ sabotageBlockerVal w (insert w vis) (rem.erase s(v, w)) := by
  rw [sabotageRunnerVal_def]; simp only [h, ↓reduceDIte]

theorem sabotageBlockerVal_eq_inf' {v : V} {vis : Finset V} {rem : Finset (Sym2 V)}
    (h : rem.Nonempty) :
    sabotageBlockerVal v vis rem = rem.inf' h fun e ↦ sabotageRunnerVal v vis (rem.erase e) := by
  rw [sabotageBlockerVal_def]; simp only [h, ↓reduceDIte]

private lemma sabotageVal_bounds_aux :
    ∀ n : ℕ, ∀ (v : V) (vis : Finset V) (rem : Finset (Sym2 V)), rem.card = n →
      (vis.card ≤ sabotageRunnerVal v vis rem ∧ sabotageRunnerVal v vis rem ≤ Fintype.card V) ∧
        (vis.card ≤ sabotageBlockerVal v vis rem ∧ sabotageBlockerVal v vis rem ≤ Fintype.card V)
  | 0, v, vis, rem, hcard => by
      rw [Finset.card_eq_zero.mp hcard]; simp [Finset.card_le_univ]
  | n + 1, v, vis, rem, hcard => by
      constructor
      · rw [sabotageRunnerVal_def]
        split_ifs with h
        · obtain ⟨w₀, hw₀⟩ := h
          have hlt₀ : (rem.erase s(v, w₀)).card = n := by
            have := Finset.card_erase_of_mem (Finset.mem_filter.mp hw₀).2.2; omega
          refine ⟨(Finset.card_le_card (Finset.subset_insert w₀ vis)).trans
            ((sabotageVal_bounds_aux n w₀ _ _ hlt₀).2.1.trans
              (Finset.le_sup' (fun u ↦ sabotageBlockerVal u (insert u vis) (rem.erase s(v, u)))
                hw₀)), Finset.sup'_le _ _ fun w hw ↦ ?_⟩
          have hlt : (rem.erase s(v, w)).card = n := by
            have := Finset.card_erase_of_mem (Finset.mem_filter.mp hw).2.2; omega
          exact (sabotageVal_bounds_aux n w _ _ hlt).2.2
        · exact ⟨le_rfl, Finset.card_le_univ vis⟩
      · obtain ⟨e₀, he₀⟩ : rem.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact Nat.succ_pos n)
        have hlt₀ : (rem.erase e₀).card = n := by have := Finset.card_erase_of_mem he₀; omega
        rw [sabotageBlockerVal_eq_inf' ⟨e₀, he₀⟩]
        refine ⟨Finset.le_inf' _ _ fun e he ↦ ?_,
          (Finset.inf'_le (fun e' ↦ sabotageRunnerVal v vis (rem.erase e')) he₀).trans
            (sabotageVal_bounds_aux n v vis _ hlt₀).1.2⟩
        have hlt : (rem.erase e).card = n := by have := Finset.card_erase_of_mem he; omega
        exact (sabotageVal_bounds_aux n v vis _ hlt).1.1

/-- From Runner's turn, the final number of visited vertices is at least `vis.card`. -/
theorem card_le_sabotageRunnerVal (v : V) (vis : Finset V) (rem : Finset (Sym2 V)) :
    vis.card ≤ sabotageRunnerVal v vis rem :=
  (sabotageVal_bounds_aux rem.card v vis rem rfl).1.1

/-- From Blocker's turn, the final number of visited vertices is at least `vis.card`. -/
theorem card_le_sabotageBlockerVal (v : V) (vis : Finset V) (rem : Finset (Sym2 V)) :
    vis.card ≤ sabotageBlockerVal v vis rem :=
  (sabotageVal_bounds_aux rem.card v vis rem rfl).2.1

/-- From Runner's turn, the optimal visited count never exceeds `Fintype.card V`. -/
theorem sabotageRunnerVal_le_card_univ (v : V) (vis : Finset V) (rem : Finset (Sym2 V)) :
    sabotageRunnerVal v vis rem ≤ Fintype.card V :=
  (sabotageVal_bounds_aux rem.card v vis rem rfl).1.2

/-- From Blocker's turn, the optimal visited count never exceeds `Fintype.card V`. -/
theorem sabotageBlockerVal_le_card_univ (v : V) (vis : Finset V) (rem : Finset (Sym2 V)) :
    sabotageBlockerVal v vis rem ≤ Fintype.card V :=
  (sabotageVal_bounds_aux rem.card v vis rem rfl).2.2

theorem le_sabotageRunnerVal_of_mem {v w : V} {vis : Finset V} {rem : Finset (Sym2 V)}
    (hw : w ≠ v) (hmem : s(v, w) ∈ rem) :
    sabotageBlockerVal w (insert w vis) (rem.erase s(v, w)) ≤ sabotageRunnerVal v vis rem := by
  have hw_filt : w ∈ Finset.univ.filter fun u : V ↦ u ≠ v ∧ s(v, u) ∈ rem :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw, hmem⟩
  rw [sabotageRunnerVal_eq_sup' ⟨w, hw_filt⟩]
  exact Finset.le_sup' (fun u ↦ sabotageBlockerVal u (insert u vis) (rem.erase s(v, u))) hw_filt

theorem sabotageRunnerVal_le_iff {v : V} {vis : Finset V} {rem : Finset (Sym2 V)} {B : ℕ} :
    sabotageRunnerVal v vis rem ≤ B ↔
      vis.card ≤ B ∧
        ∀ w, w ≠ v → s(v, w) ∈ rem →
          sabotageBlockerVal w (insert w vis) (rem.erase s(v, w)) ≤ B := by
  refine ⟨fun h ↦ ⟨(card_le_sabotageRunnerVal v vis rem).trans h,
    fun w hw hmem ↦ (le_sabotageRunnerVal_of_mem hw hmem).trans h⟩, fun ⟨hvis, hmoves⟩ ↦ ?_⟩
  rw [sabotageRunnerVal_def]
  split_ifs with h
  · exact Finset.sup'_le _ _ fun w hw ↦
      hmoves w (Finset.mem_filter.mp hw).2.1 (Finset.mem_filter.mp hw).2.2
  · exact hvis

theorem le_sabotageRunnerVal_iff {v : V} {vis : Finset V} {rem : Finset (Sym2 V)} {B : ℕ} :
    B ≤ sabotageRunnerVal v vis rem ↔
      B ≤ vis.card ∨
        ∃ w, w ≠ v ∧ s(v, w) ∈ rem ∧
          B ≤ sabotageBlockerVal w (insert w vis) (rem.erase s(v, w)) := by
  constructor
  · intro h
    rw [sabotageRunnerVal_def] at h
    split_ifs at h with hne
    · obtain ⟨w, hw, heq⟩ := Finset.exists_mem_eq_sup' hne
        (fun u ↦ sabotageBlockerVal u (insert u vis) (rem.erase s(v, u)))
      exact Or.inr ⟨w, (Finset.mem_filter.mp hw).2.1, (Finset.mem_filter.mp hw).2.2, heq ▸ h⟩
    · exact Or.inl h
  · rintro (h | ⟨w, hw_ne, hw_mem, hle⟩)
    · exact h.trans (card_le_sabotageRunnerVal v vis rem)
    · exact hle.trans (le_sabotageRunnerVal_of_mem hw_ne hw_mem)

theorem sabotageBlockerVal_le_of_mem {v : V} {vis : Finset V} {rem : Finset (Sym2 V)}
    {e : Sym2 V} (he : e ∈ rem) :
    sabotageBlockerVal v vis rem ≤ sabotageRunnerVal v vis (rem.erase e) := by
  rw [sabotageBlockerVal_eq_inf' ⟨e, he⟩]
  exact Finset.inf'_le (fun e' ↦ sabotageRunnerVal v vis (rem.erase e')) he

theorem le_sabotageBlockerVal_iff {v : V} {vis : Finset V} {rem : Finset (Sym2 V)} {B : ℕ}
    (h : rem.Nonempty) :
    B ≤ sabotageBlockerVal v vis rem ↔
      ∀ e ∈ rem, B ≤ sabotageRunnerVal v vis (rem.erase e) := by
  rw [sabotageBlockerVal_eq_inf' h, Finset.le_inf'_iff]

theorem sabotageBlockerVal_le_iff {v : V} {vis : Finset V} {rem : Finset (Sym2 V)} {B : ℕ}
    (h : rem.Nonempty) :
    sabotageBlockerVal v vis rem ≤ B ↔
      ∃ e ∈ rem, sabotageRunnerVal v vis (rem.erase e) ≤ B := by
  rw [sabotageBlockerVal_eq_inf' h, Finset.inf'_le_iff]

private lemma sabotageVal_mono_rem_aux :
    ∀ n : ℕ, ∀ (v : V) (vis : Finset V) (rem₁ rem₂ : Finset (Sym2 V)),
      rem₂.card ≤ n → rem₁ ⊆ rem₂ →
      sabotageRunnerVal v vis rem₁ ≤ sabotageRunnerVal v vis rem₂ ∧
        sabotageBlockerVal v vis rem₁ ≤ sabotageBlockerVal v vis rem₂
  | 0, v, vis, rem₁, rem₂, hcard, hsub => by
      have h₂ : rem₂ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      subst h₂; rw [Finset.subset_empty.mp hsub]; simp
  | n + 1, v, vis, rem₁, rem₂, hcard, hsub => by
      have hrunner : sabotageRunnerVal v vis rem₁ ≤ sabotageRunnerVal v vis rem₂ := by
        rw [sabotageRunnerVal_le_iff]
        refine ⟨card_le_sabotageRunnerVal v vis rem₂, fun w hw hmem₁ ↦ ?_⟩
        have hmem₂ : s(v, w) ∈ rem₂ := hsub hmem₁
        have hlt : (rem₂.erase s(v, w)).card ≤ n := by
          have := Finset.card_erase_lt_of_mem hmem₂; omega
        exact ((sabotageVal_mono_rem_aux n w (insert w vis) _ _ hlt
          (Finset.erase_subset_erase _ hsub)).2).trans (le_sabotageRunnerVal_of_mem hw hmem₂)
      refine ⟨hrunner, ?_⟩
      rcases rem₁.eq_empty_or_nonempty with rfl | hne₁
      · exact (sabotageBlockerVal_empty v vis).le.trans (card_le_sabotageBlockerVal v vis rem₂)
      · rw [le_sabotageBlockerVal_iff (hne₁.mono hsub)]
        intro e he₂
        have hlt : (rem₂.erase e).card ≤ n := by
          have := Finset.card_erase_lt_of_mem he₂; omega
        by_cases he₁ : e ∈ rem₁
        · exact (sabotageBlockerVal_le_of_mem he₁).trans
            (sabotageVal_mono_rem_aux n v vis _ _ hlt (Finset.erase_subset_erase _ hsub)).1
        · obtain ⟨e', he'⟩ := hne₁
          have hsub' : rem₁.erase e' ⊆ rem₂.erase e := fun x hx ↦
            Finset.mem_erase.mpr ⟨fun hxe ↦ he₁ (hxe ▸ Finset.mem_of_mem_erase hx),
              hsub (Finset.mem_of_mem_erase hx)⟩
          exact (sabotageBlockerVal_le_of_mem he').trans
            (sabotageVal_mono_rem_aux n v vis _ _ hlt hsub').1

/-- Adding available edges can only increase or preserve Runner's optimal visited count. -/
theorem sabotageRunnerVal_mono_rem {v : V} {vis : Finset V} {rem₁ rem₂ : Finset (Sym2 V)}
    (h : rem₁ ⊆ rem₂) :
    sabotageRunnerVal v vis rem₁ ≤ sabotageRunnerVal v vis rem₂ :=
  (sabotageVal_mono_rem_aux rem₂.card v vis rem₁ rem₂ le_rfl h).1

/-- Adding available edges can only increase or preserve the optimal visited count from Blocker's
turn. -/
theorem sabotageBlockerVal_mono_rem {v : V} {vis : Finset V} {rem₁ rem₂ : Finset (Sym2 V)}
    (h : rem₁ ⊆ rem₂) :
    sabotageBlockerVal v vis rem₁ ≤ sabotageBlockerVal v vis rem₂ :=
  (sabotageVal_mono_rem_aux rem₂.card v vis rem₁ rem₂ le_rfl h).2

/-- Giving Blocker a deletion turn before Runner moves cannot increase the visited count. -/
theorem sabotageBlockerVal_le_sabotageRunnerVal (v : V) (vis : Finset V)
    (rem : Finset (Sym2 V)) :
    sabotageBlockerVal v vis rem ≤ sabotageRunnerVal v vis rem := by
  rcases rem.eq_empty_or_nonempty with rfl | ⟨e, he⟩
  · simp
  · exact (sabotageBlockerVal_le_of_mem he).trans
      (sabotageRunnerVal_mono_rem (Finset.erase_subset e rem))

private lemma sabotageVal_sdiff_le_aux :
    ∀ n : ℕ, ∀ (v : V) (vis₁ vis₂ : Finset V) (rem : Finset (Sym2 V)), rem.card = n →
      sabotageRunnerVal v vis₁ rem ≤ sabotageRunnerVal v vis₂ rem + (vis₁ \ vis₂).card ∧
        sabotageBlockerVal v vis₁ rem ≤ sabotageBlockerVal v vis₂ rem + (vis₁ \ vis₂).card
  | 0, v, vis₁, vis₂, rem, hcard => by
      rw [Finset.card_eq_zero.mp hcard]; simp only [sabotageRunnerVal_empty,
        sabotageBlockerVal_empty, and_self]
      have hsub : vis₁ ⊆ vis₂ ∪ (vis₁ \ vis₂) := fun x hx ↦ by
        by_cases hx₂ : x ∈ vis₂
        · exact Finset.mem_union_left _ hx₂
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hx₂⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  | n + 1, v, vis₁, vis₂, rem, hcard => by
      refine ⟨sabotageRunnerVal_le_iff.mpr ⟨?_, fun w hw hmem ↦ ?_⟩, ?_⟩
      · have hsub : vis₁ ⊆ vis₂ ∪ (vis₁ \ vis₂) := fun x hx ↦
          (em (x ∈ vis₂)).elim (Finset.mem_union_left _)
            fun hx₂ ↦ Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hx₂⟩)
        exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
          (Nat.add_le_add_right (card_le_sabotageRunnerVal v vis₂ rem) _)
      · have hlt : (rem.erase s(v, w)).card = n := by have := Finset.card_erase_of_mem hmem; omega
        have hsdiff : (insert w vis₁ \ insert w vis₂).card ≤ (vis₁ \ vis₂).card :=
          Finset.card_le_card fun x hx ↦ by
            obtain ⟨hx₁, hx₂⟩ := Finset.mem_sdiff.mp hx
            exact Finset.mem_sdiff.mpr ⟨(Finset.mem_insert.mp hx₁).resolve_left
              fun hxw ↦ hx₂ (hxw ▸ Finset.mem_insert_self w vis₂),
              fun hm ↦ hx₂ (Finset.mem_insert_of_mem hm)⟩
        exact ((sabotageVal_sdiff_le_aux n w _ _ _ hlt).2).trans
          (Nat.add_le_add (le_sabotageRunnerVal_of_mem hw hmem) hsdiff)
      · obtain ⟨e, he, hmin⟩ := (sabotageBlockerVal_le_iff
          (Finset.card_pos.mp (by rw [hcard]; exact Nat.succ_pos n))).mp le_rfl
        have hlt : (rem.erase e).card = n := by have := Finset.card_erase_of_mem he; omega
        exact (sabotageBlockerVal_le_of_mem he).trans
          (((sabotageVal_sdiff_le_aux n v vis₁ vis₂ _ hlt).1).trans (Nat.add_le_add_right hmin _))

/-- Enlarging the already-visited vertex set can only increase or preserve Runner's value. -/
theorem sabotageRunnerVal_mono_vis {v : V} {vis₁ vis₂ : Finset V} (rem : Finset (Sym2 V))
    (h : vis₁ ⊆ vis₂) :
    sabotageRunnerVal v vis₁ rem ≤ sabotageRunnerVal v vis₂ rem := by
  simpa [Finset.sdiff_eq_empty_iff_subset.mpr h] using
    (sabotageVal_sdiff_le_aux rem.card v vis₁ vis₂ rem rfl).1

/-- Enlarging the already-visited vertex set can only increase or preserve Blocker's value. -/
theorem sabotageBlockerVal_mono_vis {v : V} {vis₁ vis₂ : Finset V} (rem : Finset (Sym2 V))
    (h : vis₁ ⊆ vis₂) :
    sabotageBlockerVal v vis₁ rem ≤ sabotageBlockerVal v vis₂ rem := by
  simpa [Finset.sdiff_eq_empty_iff_subset.mpr h] using
    (sabotageVal_sdiff_le_aux rem.card v vis₁ vis₂ rem rfl).2

/-- Adding `extra` to `vis` increases Runner's value by at most `extra.card`. -/
theorem sabotageRunnerVal_union_le (v : V) (vis extra : Finset V) (rem : Finset (Sym2 V)) :
    sabotageRunnerVal v (vis ∪ extra) rem ≤ sabotageRunnerVal v vis rem + extra.card :=
  ((sabotageVal_sdiff_le_aux rem.card v (vis ∪ extra) vis rem rfl).1).trans
    (Nat.add_le_add_left (Finset.card_le_card fun _ hx ↦
      (Finset.mem_union.mp (Finset.mem_sdiff.mp hx).1).resolve_left (Finset.mem_sdiff.mp hx).2) _)

/-- Adding `extra` to `vis` increases Blocker's value by at most `extra.card`. -/
theorem sabotageBlockerVal_union_le (v : V) (vis extra : Finset V) (rem : Finset (Sym2 V)) :
    sabotageBlockerVal v (vis ∪ extra) rem ≤ sabotageBlockerVal v vis rem + extra.card :=
  ((sabotageVal_sdiff_le_aux rem.card v (vis ∪ extra) vis rem rfl).2).trans
    (Nat.add_le_add_left (Finset.card_le_card fun _ hx ↦
      (Finset.mem_union.mp (Finset.mem_sdiff.mp hx).1).resolve_left (Finset.mem_sdiff.mp hx).2) _)

private lemma sabotageVal_closed_aux :
    ∀ n : ℕ, ∀ (v : V) (vis C : Finset V) (rem : Finset (Sym2 V)),
      rem.card ≤ n → v ∈ C → (∀ x ∈ C, ∀ y ∉ C, s(x, y) ∉ rem) →
      let remC := rem.filter fun e ↦ ∀ z ∈ e, z ∈ C
      sabotageRunnerVal v vis rem =
          sabotageRunnerVal v (vis ∩ C) remC + (vis \ C).card ∧
        sabotageBlockerVal v vis rem =
          sabotageBlockerVal v (vis ∩ C) remC + (vis \ C).card
  | 0, v, vis, C, rem, hcard, _, _ => by
      rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)]
      simp [Finset.card_inter_add_card_sdiff]
  | n + 1, v, vis, C, rem, hcard, hvC, hclosed => by
      intro remC
      have herase_closed : ∀ e : Sym2 V, ∀ x ∈ C, ∀ y ∉ C, s(x, y) ∉ rem.erase e :=
        fun e x hx y hy hmem ↦ hclosed x hx y hy (Finset.mem_of_mem_erase hmem)
      have herase_remC : ∀ e : Sym2 V,
          ((rem.erase e).filter fun e' ↦ ∀ z ∈ e', z ∈ C) = remC.erase e := by
        intro e; ext e'; simp only [Finset.mem_filter, Finset.mem_erase, remC]; tauto
      have hrunner : sabotageRunnerVal v vis rem =
          sabotageRunnerVal v (vis ∩ C) remC + (vis \ C).card := by
        apply le_antisymm
        · rw [sabotageRunnerVal_le_iff]
          refine ⟨?_, fun w hw hmem ↦ ?_⟩
          · rw [← Finset.card_inter_add_card_sdiff vis C]
            exact Nat.add_le_add_right (card_le_sabotageRunnerVal v (vis ∩ C) remC) _
          · have hwC : w ∈ C := by by_contra hwC; exact hclosed v hvC w hwC hmem
            have hw_remC : s(v, w) ∈ remC := Finset.mem_filter.mpr ⟨hmem, fun z hz ↦ by
              rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption⟩
            have hlt : (rem.erase s(v, w)).card ≤ n := by
              have := Finset.card_erase_lt_of_mem hmem; omega
            have hih := (sabotageVal_closed_aux n w (insert w vis) C (rem.erase s(v, w))
              hlt hwC (herase_closed s(v, w))).2
            rw [herase_remC, Finset.insert_inter_of_mem hwC,
              Finset.insert_sdiff_of_mem vis hwC] at hih
            exact hih.le.trans (Nat.add_le_add_right (le_sabotageRunnerVal_of_mem hw hw_remC) _)
        · rcases le_sabotageRunnerVal_iff.mp (le_refl (sabotageRunnerVal v (vis ∩ C) remC)) with
            hcard_le | ⟨w, hw, hw_remC, hle⟩
          · exact (Nat.add_le_add_right hcard_le _).trans
              ((Finset.card_inter_add_card_sdiff vis C).le.trans
                (card_le_sabotageRunnerVal v vis rem))
          · have hw_rem : s(v, w) ∈ rem := (Finset.mem_filter.mp hw_remC).1
            have hwC : w ∈ C := (Finset.mem_filter.mp hw_remC).2 w (Sym2.mem_mk_right v w)
            have hlt : (rem.erase s(v, w)).card ≤ n := by
              have := Finset.card_erase_lt_of_mem hw_rem; omega
            have hih := (sabotageVal_closed_aux n w (insert w vis) C (rem.erase s(v, w))
              hlt hwC (herase_closed s(v, w))).2
            rw [herase_remC, Finset.insert_inter_of_mem hwC,
              Finset.insert_sdiff_of_mem vis hwC] at hih
            exact (Nat.add_le_add_right hle _).trans
              (hih.symm.le.trans (le_sabotageRunnerVal_of_mem hw hw_rem))
      refine ⟨hrunner, le_antisymm ?_ ?_⟩
      · rcases remC.eq_empty_or_nonempty with hCempty | hCne
        · rw [hCempty, sabotageBlockerVal_empty]
          rcases rem.eq_empty_or_nonempty with rfl | ⟨e, he⟩
          · simp [Finset.card_inter_add_card_sdiff]
          · have hlt : (rem.erase e).card ≤ n := by
              have := Finset.card_erase_lt_of_mem he; omega
            have hih := (sabotageVal_closed_aux n v vis C (rem.erase e)
              hlt hvC (herase_closed e)).1
            rw [herase_remC, hCempty, Finset.erase_empty, sabotageRunnerVal_empty] at hih
            exact (sabotageBlockerVal_le_of_mem he).trans hih.le
        · obtain ⟨e, heC, hmin⟩ := (sabotageBlockerVal_le_iff hCne).mp le_rfl
          have he : e ∈ rem := (Finset.mem_filter.mp heC).1
          have hlt : (rem.erase e).card ≤ n := by
            have := Finset.card_erase_lt_of_mem he; omega
          have hih := (sabotageVal_closed_aux n v vis C (rem.erase e)
            hlt hvC (herase_closed e)).1
          rw [herase_remC] at hih
          exact (sabotageBlockerVal_le_of_mem he).trans
            (hih.le.trans (Nat.add_le_add_right hmin _))
      · rcases rem.eq_empty_or_nonempty with rfl | hne
        · simp [remC, Finset.card_inter_add_card_sdiff]
        · rw [le_sabotageBlockerVal_iff hne]; intro e he
          have hlt : (rem.erase e).card ≤ n := by have := Finset.card_erase_lt_of_mem he; omega
          have hih := (sabotageVal_closed_aux n v vis C (rem.erase e)
            hlt hvC (herase_closed e)).1
          rw [herase_remC] at hih; rw [hih]; apply Nat.add_le_add_right
          by_cases heC : e ∈ remC
          · exact sabotageBlockerVal_le_of_mem heC
          · rw [Finset.erase_eq_of_notMem heC]
            exact sabotageBlockerVal_le_sabotageRunnerVal v (vis ∩ C) remC

/-- **Closed-component reduction (Runner's turn)**: if `v ∈ C` and no edge in `rem` crosses
between `C` and `V \ C`, edges outside `C` do not affect play and visited vertices outside `C`
contribute additively. -/
theorem sabotageRunnerVal_closed_eq {v : V} {vis C : Finset V} {rem : Finset (Sym2 V)}
    (hvC : v ∈ C) (hclosed : ∀ x ∈ C, ∀ y ∉ C, s(x, y) ∉ rem) :
    sabotageRunnerVal v vis rem =
      sabotageRunnerVal v (vis ∩ C) (rem.filter fun e ↦ ∀ z ∈ e, z ∈ C) + (vis \ C).card :=
  (sabotageVal_closed_aux rem.card v vis C rem le_rfl hvC hclosed).1

/-- **Closed-component reduction (Blocker's turn)**: if `v ∈ C` and no edge in `rem` crosses
between `C` and `V \ C`, edges outside `C` do not affect play and visited vertices outside `C`
contribute additively. -/
theorem sabotageBlockerVal_closed_eq {v : V} {vis C : Finset V} {rem : Finset (Sym2 V)}
    (hvC : v ∈ C) (hclosed : ∀ x ∈ C, ∀ y ∉ C, s(x, y) ∉ rem) :
    sabotageBlockerVal v vis rem =
      sabotageBlockerVal v (vis ∩ C) (rem.filter fun e ↦ ∀ z ∈ e, z ∈ C) + (vis \ C).card :=
  (sabotageVal_closed_aux rem.card v vis C rem le_rfl hvC hclosed).2

private lemma sabotageVal_filter_of_closed_aux {v : V} {vis C : Finset V} {rem : Finset (Sym2 V)}
    (hvC : v ∈ C) (hclosed : ∀ x ∈ C, ∀ y ∉ C, s(x, y) ∉ rem) :
    let remC := rem.filter fun e ↦ ∀ z ∈ e, z ∈ C
    sabotageRunnerVal v vis remC = sabotageRunnerVal v vis rem ∧
      sabotageBlockerVal v vis remC = sabotageBlockerVal v vis rem := by
  intro remC
  have hclosedC : ∀ x ∈ C, ∀ y ∉ C, s(x, y) ∉ remC :=
    fun x hx y hy hmem ↦ hclosed x hx y hy (Finset.mem_filter.mp hmem).1
  have hidem : (remC.filter fun e ↦ ∀ z ∈ e, z ∈ C) = remC := by
    ext e; simp only [Finset.mem_filter, remC]; tauto
  exact ⟨by rw [sabotageRunnerVal_closed_eq hvC hclosedC, hidem,
      ← sabotageRunnerVal_closed_eq hvC hclosed],
    by rw [sabotageBlockerVal_closed_eq hvC hclosedC, hidem,
      ← sabotageBlockerVal_closed_eq hvC hclosed]⟩

/-- Restricting `rem` to edges inside a closed vertex subset `C` containing `v` leaves Runner's
value unchanged. -/
theorem sabotageRunnerVal_filter_of_closed {v : V} {vis C : Finset V} {rem : Finset (Sym2 V)}
    (hvC : v ∈ C) (hclosed : ∀ x ∈ C, ∀ y ∉ C, s(x, y) ∉ rem) :
    sabotageRunnerVal v vis (rem.filter fun e ↦ ∀ z ∈ e, z ∈ C) =
      sabotageRunnerVal v vis rem :=
  (sabotageVal_filter_of_closed_aux hvC hclosed).1

/-- Restricting `rem` to edges inside a closed vertex subset `C` containing `v` leaves Blocker's
value unchanged. -/
theorem sabotageBlockerVal_filter_of_closed {v : V} {vis C : Finset V} {rem : Finset (Sym2 V)}
    (hvC : v ∈ C) (hclosed : ∀ x ∈ C, ∀ y ∉ C, s(x, y) ∉ rem) :
    sabotageBlockerVal v vis (rem.filter fun e ↦ ∀ z ∈ e, z ∈ C) =
      sabotageBlockerVal v vis rem :=
  (sabotageVal_filter_of_closed_aux hvC hclosed).2

private lemma sabotageVal_union_eq_add_aux {v : V} {vis extra : Finset V} {rem : Finset (Sym2 V)}
    (hdisj : Disjoint vis extra) (hv : v ∉ extra) (hrem : ∀ e ∈ rem, ∀ x ∈ extra, x ∉ e) :
    sabotageRunnerVal v (vis ∪ extra) rem = sabotageRunnerVal v vis rem + extra.card ∧
      sabotageBlockerVal v (vis ∪ extra) rem = sabotageBlockerVal v vis rem + extra.card := by
  let C := Finset.univ \ extra
  have hvC : v ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
  have hclosed : ∀ x ∈ C, ∀ y ∉ C, s(x, y) ∉ rem := fun x _ y hyC hmem ↦
    hrem s(x, y) hmem y (by simpa [C] using hyC) (Sym2.mem_mk_right x y)
  have hinter : (vis ∪ extra) ∩ C = vis := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, C]
    exact ⟨fun ⟨hz, hz'⟩ ↦ hz.resolve_right hz',
      fun hz ↦ ⟨Or.inl hz, Finset.disjoint_left.mp hdisj hz⟩⟩
  have hsdiff : (vis ∪ extra) \ C = extra := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and, not_not, C]
    exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨Or.inr hz, hz⟩⟩
  have hfilt : (rem.filter fun e ↦ ∀ z ∈ e, z ∈ C) = rem :=
    Finset.filter_eq_self.mpr fun e he z hz ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hze ↦ hrem e he z hze hz⟩
  exact ⟨by rw [sabotageRunnerVal_closed_eq hvC hclosed, hinter, hsdiff, hfilt],
    by rw [sabotageBlockerVal_closed_eq hvC hclosed, hinter, hsdiff, hfilt]⟩

/-- Disjoint visited vertices incident to no remaining edge shift Runner's value by `extra.card`. -/
theorem sabotageRunnerVal_union_eq_add {v : V} {vis extra : Finset V} {rem : Finset (Sym2 V)}
    (hdisj : Disjoint vis extra) (hv : v ∉ extra) (hrem : ∀ e ∈ rem, ∀ x ∈ extra, x ∉ e) :
    sabotageRunnerVal v (vis ∪ extra) rem = sabotageRunnerVal v vis rem + extra.card :=
  (sabotageVal_union_eq_add_aux hdisj hv hrem).1

/-- Disjoint visited vertices incident to no remaining edge shift Blocker's value by `extra.card`.
-/
theorem sabotageBlockerVal_union_eq_add {v : V} {vis extra : Finset V} {rem : Finset (Sym2 V)}
    (hdisj : Disjoint vis extra) (hv : v ∉ extra) (hrem : ∀ e ∈ rem, ∀ x ∈ extra, x ∉ e) :
    sabotageBlockerVal v (vis ∪ extra) rem = sabotageBlockerVal v vis rem + extra.card :=
  (sabotageVal_union_eq_add_aux hdisj hv hrem).2

/-- Inserting an isolated visited vertex `u ≠ v` (`u ∉ vis`) increases Runner's value by `1`. -/
theorem sabotageRunnerVal_insert_eq_add_one {u v : V} {vis : Finset V} {rem : Finset (Sym2 V)}
    (hu_vis : u ∉ vis) (huv : u ≠ v) (hrem : ∀ e ∈ rem, u ∉ e) :
    sabotageRunnerVal v (insert u vis) rem = sabotageRunnerVal v vis rem + 1 := by
  simpa [Finset.union_comm] using sabotageRunnerVal_union_eq_add (vis := vis) (extra := {u})
    (v := v) (rem := rem) (Finset.disjoint_singleton_right.mpr hu_vis) (by simp [huv.symm])
    (by simpa using hrem)

/-- Inserting an isolated visited vertex `u ≠ v` (`u ∉ vis`) increases Blocker's value by `1`. -/
theorem sabotageBlockerVal_insert_eq_add_one {u v : V} {vis : Finset V} {rem : Finset (Sym2 V)}
    (hu_vis : u ∉ vis) (huv : u ≠ v) (hrem : ∀ e ∈ rem, u ∉ e) :
    sabotageBlockerVal v (insert u vis) rem = sabotageBlockerVal v vis rem + 1 := by
  simpa [Finset.union_comm] using sabotageBlockerVal_union_eq_add (vis := vis) (extra := {u})
    (v := v) (rem := rem) (Finset.disjoint_singleton_right.mpr hu_vis) (by simp [huv.symm])
    (by simpa using hrem)

end DecEq

section ImageInvariance

variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

private lemma sabotageVal_image_aux {f : W → V} (hf : Function.Injective f) :
    ∀ n : ℕ, ∀ (v : W) (vis : Finset W) (rem : Finset (Sym2 W)), rem.card = n →
      sabotageRunnerVal (f v) (vis.image f) (rem.image (Sym2.map f)) =
          sabotageRunnerVal v vis rem ∧
        sabotageBlockerVal (f v) (vis.image f) (rem.image (Sym2.map f)) =
          sabotageBlockerVal v vis rem
  | 0, v, vis, rem, hcard => by
      rw [Finset.card_eq_zero.mp hcard]; simp [Finset.card_image_of_injective vis hf]
  | n + 1, v, vis, rem, hcard => by
      have hsym_inj : Function.Injective (Sym2.map f) := Sym2.map.injective hf
      have herase_img : ∀ e : Sym2 W,
          (rem.image (Sym2.map f)).erase (Sym2.map f e) = (rem.erase e).image (Sym2.map f) := by
        intro e; ext e'; simp only [Finset.mem_erase, Finset.mem_image]
        constructor
        · rintro ⟨hne, a, ha, rfl⟩; exact ⟨a, ⟨fun hae ↦ hne (congrArg _ hae), ha⟩, rfl⟩
        · rintro ⟨a, ⟨hae, ha⟩, rfl⟩; exact ⟨fun hmap ↦ hae (hsym_inj hmap), a, ha, rfl⟩
      have hmoves_img :
          (Finset.univ.filter fun w' : V ↦ w' ≠ f v ∧ s(f v, w') ∈ rem.image (Sym2.map f)) =
            (Finset.univ.filter fun w : W ↦ w ≠ v ∧ s(v, w) ∈ rem).image f := by
        ext w'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨hw'_ne, e, he, he_eq⟩
          rcases Sym2.mem_map.mp (he_eq ▸ Sym2.mem_mk_right (f v) w') with ⟨w, _, rfl⟩
          have he_vw : Sym2.map f e = Sym2.map f s(v, w) := he_eq
          exact ⟨w, ⟨fun h ↦ hw'_ne (congrArg f h), hsym_inj he_vw ▸ he⟩, rfl⟩
        · rintro ⟨w, ⟨hw_ne, hw_mem⟩, rfl⟩; exact ⟨hf.ne hw_ne, s(v, w), hw_mem, rfl⟩
      have hrunner :
          sabotageRunnerVal (f v) (vis.image f) (rem.image (Sym2.map f)) =
            sabotageRunnerVal v vis rem := by
        rw [sabotageRunnerVal_def, sabotageRunnerVal_def]
        simp_rw [hmoves_img]
        by_cases hne : (Finset.univ.filter fun w : W ↦ w ≠ v ∧ s(v, w) ∈ rem).Nonempty
        · have hne_img := hne.image f
          simp only [hne_img, hne, ↓reduceDIte, Finset.sup'_image]
          refine Finset.sup'_congr hne rfl fun w hw ↦ ?_
          dsimp only [Function.comp_apply]
          have hlt : (rem.erase s(v, w)).card = n := by
            have := Finset.card_erase_of_mem (Finset.mem_filter.mp hw).2.2; omega
          have hih := (sabotageVal_image_aux hf n w (insert w vis) (rem.erase s(v, w)) hlt).2
          have herase_vw :
              (rem.image (Sym2.map f)).erase s(f v, f w) =
                (rem.erase s(v, w)).image (Sym2.map f) := herase_img s(v, w)
          rw [Finset.image_insert] at hih
          rw [herase_vw, hih]
        · have hne_img :
              ¬((Finset.univ.filter fun w : W ↦ w ≠ v ∧ s(v, w) ∈ rem).image f).Nonempty := by
            simpa [Finset.image_nonempty] using hne
          simp only [hne_img, hne, ↓reduceDIte, Finset.card_image_of_injective vis hf]
      refine ⟨hrunner, ?_⟩
      have hne : rem.Nonempty := Finset.card_pos.mp (by omega)
      rw [sabotageBlockerVal_eq_inf' (hne.image (Sym2.map f)), sabotageBlockerVal_eq_inf' hne,
        Finset.inf'_image]
      refine Finset.inf'_congr hne rfl fun e he ↦ ?_
      dsimp only [Function.comp_apply]
      have hlt : (rem.erase e).card = n := by
        have := Finset.card_erase_of_mem he; omega
      rw [herase_img e, (sabotageVal_image_aux hf n v vis (rem.erase e) hlt).1]

/-- Injective vertex maps preserve `sabotageRunnerVal` exactly. -/
theorem sabotageRunnerVal_image {f : W → V} (hf : Function.Injective f)
    (v : W) (vis : Finset W) (rem : Finset (Sym2 W)) :
    sabotageRunnerVal (f v) (vis.image f) (rem.image (Sym2.map f)) =
      sabotageRunnerVal v vis rem :=
  (sabotageVal_image_aux hf rem.card v vis rem rfl).1

/-- Injective vertex maps preserve `sabotageBlockerVal` exactly. -/
theorem sabotageBlockerVal_image {f : W → V} (hf : Function.Injective f)
    (v : W) (vis : Finset W) (rem : Finset (Sym2 W)) :
    sabotageBlockerVal (f v) (vis.image f) (rem.image (Sym2.map f)) =
      sabotageBlockerVal v vis rem :=
  (sabotageVal_image_aux hf rem.card v vis rem rfl).2

end ImageInvariance

end GameValues

/-! ### Sabotage Number and Subgraph Monotonicity -/

section SabotageNumber

/-- The sabotage number `sabotageNumber G` ($\mathrm{sab}(G)$) of a finite simple graph `G`:
when `G` has at least one edge, the optimal number of visited vertices in the Maker-Breaker
sabotage game where Runner starts by traversing a chosen edge and Blocker moves next; on an
edgeless nonempty graph it is `1`, and on an empty vertex type it is `0`. -/
noncomputable def sabotageNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  let darts := (Finset.univ : Finset (V × V)).filter fun p ↦ G.Adj p.1 p.2
  exact if h : darts.Nonempty then
    darts.sup' h fun p ↦ sabotageBlockerVal p.2 {p.1, p.2} (G.edgeFinset.erase s(p.1, p.2))
  else if (Finset.univ : Finset V).Nonempty then 1 else 0

theorem sabotageNumber_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableRel G.Adj] :
    sabotageNumber G =
      if h : ((Finset.univ : Finset (V × V)).filter fun p ↦ G.Adj p.1 p.2).Nonempty then
        ((Finset.univ : Finset (V × V)).filter fun p ↦ G.Adj p.1 p.2).sup' h
          fun p ↦ sabotageBlockerVal p.2 {p.1, p.2} (G.edgeFinset.erase s(p.1, p.2))
      else if (Finset.univ : Finset V).Nonempty then 1 else 0 := by
  unfold sabotageNumber; convert rfl

@[simp]
theorem sabotageNumber_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    sabotageNumber G = 0 := by classical rw [sabotageNumber_def]; simp

@[simp]
theorem sabotageNumber_bot {V : Type*} [Fintype V] [Nonempty V] :
    sabotageNumber (⊥ : SimpleGraph V) = 1 := by classical rw [sabotageNumber_def]; simp

theorem sabotageNumber_eq_one_of_edgeSet_eq_empty {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (h : G.edgeSet = ∅) :
    sabotageNumber G = 1 := by
  have hbot : G = ⊥ := by ext u v; simpa [mem_edgeSet] using Set.ext_iff.mp h s(u, v)
  rw [hbot, sabotageNumber_bot]

/-- Runner can achieve at least `sabotageBlockerVal v {u, v} (G.edgeFinset.erase s(u, v))` by
starting along the directed edge `u → v`. -/
theorem le_sabotageNumber_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {u v : V} (h : G.Adj u v) :
    sabotageBlockerVal v {u, v} (G.edgeFinset.erase s(u, v)) ≤ sabotageNumber G := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  have hp : (u, v) ∈ (Finset.univ : Finset (V × V)).filter fun p ↦ G.Adj p.1 p.2 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  have hdarts : ((Finset.univ : Finset (V × V)).filter fun p ↦ G.Adj p.1 p.2).Nonempty :=
    ⟨(u, v), hp⟩
  rw [sabotageNumber_def]
  simp only [hdarts, ↓reduceDIte]
  exact Finset.le_sup'
    (fun p : V × V ↦ sabotageBlockerVal p.2 {p.1, p.2} (G.edgeFinset.erase s(p.1, p.2))) hp

/-- Any graph with at least one edge `u ~ v` has sabotage number at least `2`. -/
theorem two_le_sabotageNumber_of_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u v : V} (h : G.Adj u v) :
    2 ≤ sabotageNumber G := by
  classical
  exact (Finset.card_pair h.ne ▸ card_le_sabotageBlockerVal v {u, v} _).trans
    (le_sabotageNumber_of_adj h)

/-- When `G` has at least one edge, some initial directed edge `u → v` attains `sabotageNumber G`.
-/
theorem exists_adj_sabotageBlockerVal_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hne : G.edgeSet.Nonempty) :
    ∃ u v : V, G.Adj u v ∧
      sabotageBlockerVal v {u, v} (G.edgeFinset.erase s(u, v)) = sabotageNumber G := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with
  | _ u₀ v₀ =>
    rw [mem_edgeSet] at he
    have hdarts : ((Finset.univ : Finset (V × V)).filter fun p ↦ G.Adj p.1 p.2).Nonempty :=
      ⟨(u₀, v₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
    obtain ⟨⟨u, v⟩, hp, heq⟩ := Finset.exists_mem_eq_sup' hdarts
      (fun p : V × V ↦ sabotageBlockerVal p.2 {p.1, p.2} (G.edgeFinset.erase s(p.1, p.2)))
    refine ⟨u, v, (Finset.mem_filter.mp hp).2, ?_⟩
    rw [sabotageNumber_def]; simp only [hdarts, ↓reduceDIte, heq]

/-- Upper-bound characterization of `sabotageNumber G` when `G` has at least one edge. -/
theorem sabotageNumber_le_iff_of_edgeSet_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hne : G.edgeSet.Nonempty) (B : ℕ) :
    sabotageNumber G ≤ B ↔
      ∀ u v : V, G.Adj u v →
        sabotageBlockerVal v {u, v} (G.edgeFinset.erase s(u, v)) ≤ B := by
  refine ⟨fun h u v hadj ↦ (le_sabotageNumber_of_adj hadj).trans h, fun h ↦ ?_⟩
  obtain ⟨u, v, hadj, heq⟩ := exists_adj_sabotageBlockerVal_eq hne
  exact heq ▸ h u v hadj

/-- On any nonempty vertex set, `1 ≤ sabotageNumber G`. -/
theorem one_le_sabotageNumber {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ sabotageNumber G := by
  rcases G.edgeSet.eq_empty_or_nonempty with hempty | ⟨e, he⟩
  · rw [sabotageNumber_eq_one_of_edgeSet_eq_empty hempty]
  · induction e using Sym2.ind with
    | _ u v => exact Nat.one_le_of_lt (two_le_sabotageNumber_of_adj (G.mem_edgeSet.mp he))

@[simp, grind =]
theorem sabotageNumber_eq_zero_iff {V : Type*} [Fintype V] {G : SimpleGraph V} :
    sabotageNumber G = 0 ↔ IsEmpty V := by
  refine ⟨fun h ↦ ?_, fun _ ↦ sabotageNumber_of_isEmpty G⟩
  by_contra hne; rw [not_isEmpty_iff] at hne; have := one_le_sabotageNumber G; omega

/-- The sabotage number never exceeds the order `Fintype.card V` of the graph. -/
theorem sabotageNumber_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    sabotageNumber G ≤ Fintype.card V := by
  classical
  rcases isEmpty_or_nonempty V with hE | hNE
  · simp
  · rcases G.edgeSet.eq_empty_or_nonempty with hempty | hne
    · rw [sabotageNumber_eq_one_of_edgeSet_eq_empty hempty]; exact Fintype.card_pos
    · obtain ⟨u, v, _, heq⟩ := exists_adj_sabotageBlockerVal_eq hne
      exact heq ▸ sabotageBlockerVal_le_card_univ v {u, v} _

/-- Any graph copy `Copy H G` (injective homomorphism) preserves or increases the sabotage number.
-/
theorem copy_sabotageNumber_le {W V : Type*} [Fintype W] [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V} (f : Copy H G) :
    sabotageNumber H ≤ sabotageNumber G := by
  classical
  rcases isEmpty_or_nonempty W with hEW | hNEW
  · simp
  · have : Nonempty V := ⟨f hNEW.some⟩
    rcases H.edgeSet.eq_empty_or_nonempty with hempty | hne
    · rw [sabotageNumber_eq_one_of_edgeSet_eq_empty hempty]; exact one_le_sabotageNumber G
    · obtain ⟨u, v, hadj, heq⟩ := exists_adj_sabotageBlockerVal_eq hne
      have hf : Function.Injective (f : W → V) := f.injective
      rw [← heq, ← sabotageBlockerVal_image hf v {u, v} (H.edgeFinset.erase s(u, v))]
      have hvis_img : ({u, v} : Finset W).image (f : W → V) = {f u, f v} := by ext z; simp
      have hrem_sub :
          (H.edgeFinset.erase s(u, v)).image (Sym2.map (f : W → V)) ⊆
            G.edgeFinset.erase s(f u, f v) := by
        intro e' he'
        rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
        obtain ⟨he_ne, he_mem⟩ := Finset.mem_erase.mp he
        refine Finset.mem_erase.mpr ⟨fun hmap ↦ he_ne (Sym2.map.injective hf hmap), ?_⟩
        rw [mem_edgeFinset] at he_mem ⊢
        induction e using Sym2.ind with
        | _ a b => exact G.mem_edgeSet.mpr (f.toHom.map_adj (H.mem_edgeSet.mp he_mem))
      rw [hvis_img]
      exact (sabotageBlockerVal_mono_rem hrem_sub).trans
        (le_sabotageNumber_of_adj (f.toHom.map_adj hadj))

/-- If `H` is a connected graph with a copy in `G`, then `sabotageNumber H ≤ sabotageNumber G`. -/
theorem sabotageNumber_le_of_copy {W V : Type*} [Fintype W] [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V} (hH : H.Connected) (f : Copy H G) :
    sabotageNumber H ≤ sabotageNumber G := by
  have : Nonempty W := hH.nonempty
  have : Nonempty V := ⟨f this.some⟩
  rcases H.edgeSet.eq_empty_or_nonempty with hempty | _
  · rw [sabotageNumber_eq_one_of_edgeSet_eq_empty hempty]; exact one_le_sabotageNumber G
  · exact copy_sabotageNumber_le f

/-- If a connected graph `H` is a subgraph of `G` (`H ⊑ G`), then
`sabotageNumber H ≤ sabotageNumber G`. -/
theorem sabotageNumber_le_of_isContained {W V : Type*} [Fintype W] [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V} (hH : H.Connected) (hsub : H ⊑ G) :
    sabotageNumber H ≤ sabotageNumber G :=
  let ⟨f⟩ := hsub; sabotageNumber_le_of_copy hH f

/-- Subgraph monotonicity on the same vertex set: if `G₁ ≤ G₂`, then
`sabotageNumber G₁ ≤ sabotageNumber G₂`. -/
theorem sabotageNumber_mono {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    sabotageNumber G₁ ≤ sabotageNumber G₂ :=
  copy_sabotageNumber_le (Copy.mk (Hom.ofLE h) Function.injective_id)

/-- Graph isomorphisms preserve the sabotage number. -/
theorem iso_sabotageNumber_eq {W V : Type*} [Fintype W] [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V} (e : H ≃g G) :
    sabotageNumber H = sabotageNumber G :=
  le_antisymm (copy_sabotageNumber_le e.toCopy) (copy_sabotageNumber_le e.symm.toCopy)

end SabotageNumber

end Papers.arxiv_2606_27120
