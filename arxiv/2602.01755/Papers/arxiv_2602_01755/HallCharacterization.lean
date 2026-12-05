module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis M. B. Varona, "A polynomial-time
   algorithm for recognizing high-bandwidth graphs", arXiv:2602.01755,
   https://arxiv.org/abs/2602.01755. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_01755.Defs

import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card

/-!
# Hall-Marriage Characterization and `blockedArr` Construction (`arXiv:2602.01755`, Sections 3–4)

Formalizes the main structural theorems from Sections 3 and 4 of Luis M. B. Varona,
*"A polynomial-time algorithm for recognizing high-bandwidth graphs"* (`arXiv:2602.01755`):

* **Lemma 3.1 (`lemma:3.1`, `main.tex:265-277`)**: `layoutBandwidth_le_iff_outer_nonadj`,
  showing that `β_π(G) ≤ k` depends solely on non-adjacency between the left and right outer
  positions `{0, ..., n - k - 2}` and `{k + 1, ..., n - 1}`.
* **Theorem 3.2 (`theorem:3.2`, `main.tex:299-320`)**:
  `exists_feasible_rightPartialLayout_iff_hall`, proving via Mathlib's Hall's marriage theorem
  (`Finset.all_card_le_biUnion_card_iff_exists_injective`) that a left partial layout `L` admits
  a compatible feasible right partial layout `R` iff `|A_j| ≥ n - k - j - 1` for all
  `0 ≤ j < n - k - 1`.
* **Corollary 3.3 (`corollary:3.3`, `main.tex:324-330`)**: `exists_unused_in_candidateSet`,
  `isFeasiblePair_of_backward_greedy`, and `greedyRightPartialLayout_feasible`, formalizing the
  backward greedy construction of a feasible right partial layout `R`.
* **Proposition 4.1 (`proposition:4.1`, `main.tex:373-393`)**:
  `card_candidateSet_eq_sub_blockedMap`, `rightPartialLayoutOfBlockedArr_feasible`, and
  `layoutOfLeftAndBlockedArr_bandwidth_le`, showing that the last `n - k - 1` entries of
  `blockedArr` form a feasible right partial layout and `L ++ blockedArr` directly completes to
  a valid layout `π` with `β_π(G) ≤ k`.
-/

public section

namespace Papers.arxiv_2602_01755

open SimpleGraph

/-! ### Lemma 3.1 and Feasible-Pair Characterizations -/

/-- **Lemma 3.1 (`lemma:3.1`, `main.tex:265-277`)**: A layout `π` of `G` satisfies `β_π(G) ≤ k`
if and only if `{π⁻¹(i), π⁻¹(k + j + 1)} ∉ E(G)` for all `0 ≤ i < n - k - 1` and
`i ≤ j < n - k - 1`. (Holds unconditionally for all `k : ℕ`, strictly generalizing the paper's
range `⌊(n - 1)/2⌋ ≤ k ≤ n - 2`.) -/
theorem layoutBandwidth_le_iff_outer_nonadj {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (π : Layout V) :
    layoutBandwidth G π ≤ k ↔
      ∀ (i j : Fin (Fintype.card V - k - 1)), i ≤ j →
        ¬ G.Adj (π.symm ⟨i.val, by have := i.isLt; omega⟩)
          (π.symm (rightPos j).1) := by
  rw [layoutBandwidth_le_iff]
  constructor
  · intro h i j hij hadj
    have hdist := h _ _ hadj
    simp only [Equiv.apply_symm_apply, rightPos_val, Nat.dist] at hdist
    have : i.val ≤ j.val := hij
    omega
  · intro h u v huv
    by_contra hgt
    rw [Nat.dist] at hgt
    wlog hlt : (π u).val < (π v).val generalizing u v
    · exact this v u huv.symm (by omega) (by
        have hne : u ≠ v := G.ne_of_adj huv
        have hpne : (π u).val ≠ (π v).val := fun heq ↦ hne (π.injective (Fin.ext heq))
        omega)
    have hvu : (π u).val + k + 1 ≤ (π v).val := by omega
    have hvlt : (π v).val < Fintype.card V := (π v).isLt
    let i : Fin (Fintype.card V - k - 1) := ⟨(π u).val, by omega⟩
    let j : Fin (Fintype.card V - k - 1) := ⟨(π v).val - (k + 1), by omega⟩
    have hij : i ≤ j := by
      change i.val ≤ j.val
      dsimp [i, j]
      omega
    have hno := h i j hij
    have hu_eq : π.symm ⟨i.val, by have := i.isLt; omega⟩ = u := by
      have : (⟨i.val, by have := i.isLt; omega⟩ : Fin (Fintype.card V)) = π u := Fin.ext rfl
      rw [this, π.symm_apply_apply]
    have hv_eq : π.symm (rightPos j).1 = v := by
      have : (rightPos j).1 = π v := Fin.ext (by rw [rightPos_val]; dsimp only [j]; omega)
      rw [this, π.symm_apply_apply]
    rw [hu_eq, hv_eq] at hno
    exact hno huv

/-- A compatible pair `(L, R)` is feasible iff no edge connects `L(i)` to `R(k + j + 1)` with
`i ≤ j`. -/
theorem isFeasiblePair_iff_nonadj {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ}
    {L : LeftPartialLayout V k} {R : RightPartialLayout V k} :
    IsFeasiblePair G k L R ↔
      Compatible L R ∧
        ∀ (i j : Fin (Fintype.card V - k - 1)), i ≤ j → ¬ G.Adj (L i) (R (rightPos j)) := by
  rw [isFeasiblePair_iff]
  constructor
  · rintro ⟨hcomp, hfeas⟩
    refine ⟨hcomp, fun i j hij ↦ ?_⟩
    obtain ⟨π, hπ⟩ := compatible_iff.mp hcomp
    obtain ⟨hL, hR⟩ := induces_iff.mp hπ
    have hbw := (layoutBandwidth_le_iff_outer_nonadj π).mp (hfeas π hπ) i j hij
    rw [hL i, hR (rightPos j)] at hbw
    exact hbw
  · rintro ⟨hcomp, hnonadj⟩
    refine ⟨hcomp, fun π hπ ↦ ?_⟩
    obtain ⟨hL, hR⟩ := induces_iff.mp hπ
    rw [layoutBandwidth_le_iff_outer_nonadj π]
    intro i j hij
    rw [hL i, hR (rightPos j)]
    exact hnonadj i j hij

/-- A pair `(L, R)` is feasible iff there exists a layout `π` inducing `L` and `R` with
`β_π(G) ≤ k`. -/
theorem isFeasiblePair_iff_exists_layout {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ}
    {L : LeftPartialLayout V k} {R : RightPartialLayout V k} :
    IsFeasiblePair G k L R ↔ ∃ π : Layout V, Induces π L R ∧ layoutBandwidth G π ≤ k := by
  constructor
  · intro h
    obtain ⟨hcomp, hfeas⟩ := isFeasiblePair_iff.mp h
    obtain ⟨π, hπ⟩ := compatible_iff.mp hcomp
    exact ⟨π, hπ, hfeas π hπ⟩
  · rintro ⟨π, hπ, hbw⟩
    obtain ⟨hL, hR⟩ := induces_iff.mp hπ
    rw [isFeasiblePair_iff_nonadj]
    refine ⟨compatible_iff.mpr ⟨π, hπ⟩, fun i j hij ↦ ?_⟩
    have h := (layoutBandwidth_le_iff_outer_nonadj π).mp hbw i j hij
    rwa [hL i, hR (rightPos j)] at h

/-- When `⌊(n - 1)/2⌋ ≤ k`, `(L, R)` is feasible iff `R(k + j + 1) ∈ A_j` for all
`0 ≤ j < n - k - 1` (`main.tex:307`). -/
theorem isFeasiblePair_iff_mem_candidateSet {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk_lo : (Fintype.card V - 1) / 2 ≤ k)
    {L : LeftPartialLayout V k} {R : RightPartialLayout V k} :
    IsFeasiblePair G k L R ↔
      ∀ j : Fin (Fintype.card V - k - 1), R (rightPos j) ∈ candidateSet G k L j := by
  rw [isFeasiblePair_iff_nonadj, compatible_iff_disjoint_range hk_lo]
  constructor
  · rintro ⟨hdisj, hnonadj⟩ j
    rw [mem_candidateSet]
    refine ⟨fun hmem ↦ Set.disjoint_left.mp hdisj hmem ⟨rightPos j, rfl⟩,
      fun i hij ↦ hnonadj i j hij⟩
  · intro hmem
    refine ⟨Set.disjoint_left.mpr ?_, fun i j hij ↦ (mem_candidateSet.mp (hmem j)).2 i hij⟩
    rintro v hvL ⟨p, rfl⟩
    let j : Fin (Fintype.card V - k - 1) := (rightPosEquiv (Fintype.card V) k).symm p
    have hp : rightPos j = p := (rightPosEquiv (Fintype.card V) k).apply_symm_apply p
    have hv := (mem_candidateSet.mp (hmem j)).1
    rw [hp] at hv
    exact hv hvL

/-! ### Theorem 3.2: Hall's Marriage Criterion -/

/-- The candidate sets are nested: `A_0 ⊇ A_1 ⊇ ⋯ ⊇ A_{n - k - 2}` (`main.tex:311`). -/
theorem candidateSet_antitone {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (L : LeftPartialLayout V k) :
    Antitone (candidateSet G k L) := by
  intro i j hij v hv
  rw [mem_candidateSet] at hv ⊢
  exact ⟨hv.1, fun r hr ↦ hv.2 r (hr.trans hij)⟩

/-- For any nonempty subset `S ⊆ {0, ..., n - k - 2}`, `⋃_{j ∈ S} A_j = A_{min S}`
(`main.tex:312`). -/
theorem biUnion_candidateSet_eq_min' {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (L : LeftPartialLayout V k)
    {S : Finset (Fin (Fintype.card V - k - 1))} (hS : S.Nonempty) :
    S.biUnion (candidateSet G k L) = candidateSet G k L (S.min' hS) := by
  ext v
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨j, hjS, hv⟩
    exact candidateSet_antitone G k L (Finset.min'_le S j hjS) hv
  · intro hv
    exact ⟨S.min' hS, Finset.min'_mem S hS, hv⟩

/-- **Theorem 3.2 (`theorem:3.2`, `main.tex:299-320`)**: For `⌊(n - 1)/2⌋ ≤ k` and any left
partial layout `L` of `G`, there exists a compatible right partial layout `R` such that `(L, R)`
is feasible if and only if `|A_j| ≥ n - k - j - 1` for all `0 ≤ j < n - k - 1`. -/
theorem exists_feasible_rightPartialLayout_iff_hall {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk_lo : (Fintype.card V - 1) / 2 ≤ k)
    (L : LeftPartialLayout V k) :
    (∃ R : RightPartialLayout V k, IsFeasiblePair G k L R) ↔
      ∀ j : Fin (Fintype.card V - k - 1),
        Fintype.card V - k - j.val - 1 ≤ (candidateSet G k L j).card := by
  classical
  set n := Fintype.card V
  set m := n - k - 1
  have hbij : (∃ R : RightPartialLayout V k, IsFeasiblePair G k L R) ↔
      ∃ f : Fin m → V, Function.Injective f ∧ ∀ j : Fin m, f j ∈ candidateSet G k L j := by
    constructor
    · rintro ⟨R, hR⟩
      have hmem := (isFeasiblePair_iff_mem_candidateSet hk_lo).mp hR
      exact ⟨fun j ↦ R (rightPos j),
        R.injective.comp (rightPosEquiv n k).injective, hmem⟩
    · rintro ⟨f, hfinj, hfmem⟩
      let R : RightPartialLayout V k :=
        ⟨fun p ↦ f ((rightPosEquiv n k).symm p),
          hfinj.comp (rightPosEquiv n k).symm.injective⟩
      refine ⟨R, (isFeasiblePair_iff_mem_candidateSet hk_lo).mpr fun j ↦ ?_⟩
      change f ((rightPosEquiv n k).symm (rightPos j)) ∈ candidateSet G k L j
      rw [show rightPos j = rightPosEquiv n k j from rfl, Equiv.symm_apply_apply]
      exact hfmem j
  rw [hbij, ← Finset.all_card_le_biUnion_card_iff_exists_injective]
  have htail_card : ∀ j : Fin m,
      (Finset.univ.filter fun r : Fin m ↦ j ≤ r).card = n - k - j.val - 1 := by
    intro j
    have hbijS : (Finset.univ.filter fun r : Fin m ↦ j ≤ r).card =
        Fintype.card (Fin (m - j.val)) := by
      refine Finset.card_bij (fun r _ ↦ ⟨r.val - j.val, by have := r.isLt; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro r₁ hr₁ r₂ hr₂ heq
        have h1 : j.val ≤ r₁.val := (Finset.mem_filter.mp hr₁).2
        have h2 : j.val ≤ r₂.val := (Finset.mem_filter.mp hr₂).2
        have hv := congrArg Fin.val heq
        dsimp at hv
        exact Fin.ext (by omega)
      · intro t _
        refine ⟨⟨j.val + t.val, by have := t.isLt; omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Fin.le_iff_val_le_val.mpr (by dsimp; omega)⟩
    rw [hbijS, Fintype.card_fin]
    omega
  constructor
  · intro hHall j
    let S : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦ j ≤ r
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_rfl⟩
    have hSne : S.Nonempty := ⟨j, hjS⟩
    have hmin : S.min' hSne = j :=
      le_antisymm (Finset.min'_le S j hjS)
        (Finset.le_min' S hSne j fun r hr ↦ (Finset.mem_filter.mp hr).2)
    have hle := hHall S
    rw [biUnion_candidateSet_eq_min' G k L hSne, hmin, htail_card j] at hle
    exact hle
  · intro hcond S
    by_cases hSne : S.Nonempty
    · let j := S.min' hSne
      have hsub : S ⊆ Finset.univ.filter fun r : Fin m ↦ j ≤ r := fun r hr ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ r, Finset.min'_le S r hr⟩
      rw [biUnion_candidateSet_eq_min' G k L hSne]
      exact (Finset.card_le_card hsub).trans ((htail_card j).le.trans (hcond j))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]
      simp

/-! ### Corollary 3.3: Backward Greedy Construction -/

/-- **Corollary 3.3 availability step (`corollary:3.3`, `main.tex:324-330`)**: When processing
index `j` counting down from `n - k - 2`, at most `n - k - j - 2` nodes have been selected,
so `|A_j| ≥ n - k - j - 1` guarantees at least one unused node remains in `A_j`. -/
theorem exists_unused_in_candidateSet {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} {L : LeftPartialLayout V k}
    {j : Fin (Fintype.card V - k - 1)}
    (hHall : Fintype.card V - k - j.val - 1 ≤ (candidateSet G k L j).card)
    (used : Finset V) (hused : used.card ≤ Fintype.card V - k - j.val - 2) :
    ∃ v ∈ candidateSet G k L j, v ∉ used := by
  classical
  have hpos : 0 < (candidateSet G k L j \ used).card := by
    have hle := Finset.card_sdiff_add_card_inter (candidateSet G k L j) used
    have hinter : (candidateSet G k L j ∩ used).card ≤ used.card :=
      Finset.card_le_card Finset.inter_subset_right
    have hjlt : j.val < Fintype.card V - k - 1 := j.isLt
    omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  exact ⟨v, (Finset.mem_sdiff.mp hv).1, (Finset.mem_sdiff.mp hv).2⟩

/-- **Corollary 3.3 soundness (`corollary:3.3`, `main.tex:324-330`)**: Any sequence
`f : Fin (n - k - 1) → V` choosing `f j ∈ A_j` distinct from all previously selected `f j'`
(`j < j'`) defines a compatible right partial layout forming a feasible pair with `L`. -/
theorem isFeasiblePair_of_backward_greedy {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk_lo : (Fintype.card V - 1) / 2 ≤ k)
    {L : LeftPartialLayout V k} (f : Fin (Fintype.card V - k - 1) → V)
    (hmem : ∀ j, f j ∈ candidateSet G k L j)
    (hdist : ∀ i j, i < j → f i ≠ f j) :
    ∃ R : RightPartialLayout V k,
      (∀ j, R (rightPos j) = f j) ∧ IsFeasiblePair G k L R := by
  have hfinj : Function.Injective f := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij (hdist i j hlt)
    · rfl
    · exact absurd hij.symm (hdist j i hgt)
  let R : RightPartialLayout V k :=
    ⟨fun p ↦ f ((rightPosEquiv (Fintype.card V) k).symm p),
      hfinj.comp (rightPosEquiv (Fintype.card V) k).symm.injective⟩
  have hRapply : ∀ j, R (rightPos j) = f j := fun j ↦ by
    change f ((rightPosEquiv (Fintype.card V) k).symm (rightPosEquiv (Fintype.card V) k j)) = f j
    rw [Equiv.symm_apply_apply]
  refine ⟨R, hRapply, (isFeasiblePair_iff_mem_candidateSet hk_lo).mpr fun j ↦ ?_⟩
  rw [hRapply j]
  exact hmem j

private noncomputable def greedyBackwardStep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (L : LeftPartialLayout V k)
    (hHall : ∀ j : Fin (Fintype.card V - k - 1),
      Fintype.card V - k - j.val - 1 ≤ (candidateSet G k L j).card)
    (pick : ∀ s : Finset V, s.Nonempty → {v : V // v ∈ s})
    (t : ℕ) (ht : t + 1 ≤ Fintype.card V - k - 1)
    (prev : List V) (hlen : prev.length = t) (hnodup : prev.Nodup)
    (hprev : ∀ (i : ℕ) (hi : i < prev.length),
      prev[i] ∈ candidateSet G k L ⟨Fintype.card V - k - 1 - t + i, by omega⟩) :
    { next : List V //
      ∃ (hlen' : next.length = t + 1), next.Nodup ∧
      ∀ (i : ℕ) (hi : i < next.length),
        next[i] ∈ candidateSet G k L ⟨Fintype.card V - k - 1 - (t + 1) + i, by omega⟩ } := by
  let j : Fin (Fintype.card V - k - 1) := ⟨Fintype.card V - k - 1 - (t + 1), by omega⟩
  have hused : prev.toFinset.card ≤ Fintype.card V - k - j.val - 2 := by
    rw [List.toFinset_card_of_nodup hnodup, hlen]
    dsimp [j]
    omega
  have hne : (candidateSet G k L j \ prev.toFinset).Nonempty := by
    obtain ⟨v, hvA, hvu⟩ := exists_unused_in_candidateSet (hHall j) prev.toFinset hused
    exact ⟨v, Finset.mem_sdiff.mpr ⟨hvA, hvu⟩⟩
  let chosen := pick (candidateSet G k L j \ prev.toFinset) hne
  have hchA : chosen.1 ∈ candidateSet G k L j := (Finset.mem_sdiff.mp chosen.2).1
  have hchNot : chosen.1 ∉ prev := by
    intro hmem
    exact (Finset.mem_sdiff.mp chosen.2).2 (List.mem_toFinset.mpr hmem)
  refine ⟨chosen.1 :: prev, by simp [hlen], List.nodup_cons.mpr ⟨hchNot, hnodup⟩, ?_⟩
  intro i hi
  cases i with
  | zero =>
    have hidx : (⟨Fintype.card V - k - 1 - (t + 1) + 0, by omega⟩ :
        Fin (Fintype.card V - k - 1)) = j := Fin.ext (by dsimp [j])
    simpa [hidx] using hchA
  | succ r =>
    have hr : r < prev.length := by simp at hi; omega
    have hidx : (⟨Fintype.card V - k - 1 - (t + 1) + (r + 1), by omega⟩ :
        Fin (Fintype.card V - k - 1)) =
        ⟨Fintype.card V - k - 1 - t + r, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx]
    exact hprev r hr

private noncomputable def greedyBackwardList {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (L : LeftPartialLayout V k)
    (hHall : ∀ j : Fin (Fintype.card V - k - 1),
      Fintype.card V - k - j.val - 1 ≤ (candidateSet G k L j).card)
    (pick : ∀ s : Finset V, s.Nonempty → {v : V // v ∈ s}) :
    (t : ℕ) → (ht : t ≤ Fintype.card V - k - 1) →
      { xs : List V //
        ∃ (hlen : xs.length = t), xs.Nodup ∧
        ∀ (i : ℕ) (hi : i < xs.length),
          xs[i] ∈ candidateSet G k L ⟨Fintype.card V - k - 1 - t + i, by omega⟩ }
  | 0, _ => ⟨[], rfl, List.nodup_nil, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | t + 1, ht =>
    let prev := greedyBackwardList G k L hHall pick t (by omega)
    greedyBackwardStep G k L hHall pick t ht prev.1 prev.2.1 prev.2.2.1 prev.2.2.2

/-- **Corollary 3.3 (`corollary:3.3`, `main.tex:324-330`)**: Given any arbitrary selection rule
`pick` choosing an unused vertex from each nonempty candidate set, iterating `j` in decreasing
order `n - k - 2, ..., 0` produces a compatible right partial layout `R` forming a feasible pair
with `L`. -/
noncomputable def greedyRightPartialLayout {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (L : LeftPartialLayout V k)
    (hHall : ∀ j : Fin (Fintype.card V - k - 1),
      Fintype.card V - k - j.val - 1 ≤ (candidateSet G k L j).card)
    (pick : ∀ s : Finset V, s.Nonempty → {v : V // v ∈ s}) :
    RightPartialLayout V k :=
  let res := greedyBackwardList G k L hHall pick (Fintype.card V - k - 1) le_rfl
  { toFun := fun p ↦
      let j := (rightPosEquiv (Fintype.card V) k).symm p
      res.1[j.val]'(by have := res.2.1; have := j.isLt; omega)
    inj' := by
      intro p₁ p₂ heq
      have hidx := (List.Nodup.getElem_inj_iff res.2.2.1).mp heq
      exact (rightPosEquiv (Fintype.card V) k).symm.injective (Fin.ext hidx) }

/-- **Corollary 3.3 (`corollary:3.3`, `main.tex:324-330`)**: `greedyRightPartialLayout` forms a
feasible pair with `L`. -/
theorem greedyRightPartialLayout_feasible {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (hk_lo : (Fintype.card V - 1) / 2 ≤ k)
    (L : LeftPartialLayout V k)
    (hHall : ∀ j : Fin (Fintype.card V - k - 1),
      Fintype.card V - k - j.val - 1 ≤ (candidateSet G k L j).card)
    (pick : ∀ s : Finset V, s.Nonempty → {v : V // v ∈ s}) :
    IsFeasiblePair G k L (greedyRightPartialLayout G k L hHall pick) := by
  rw [isFeasiblePair_iff_mem_candidateSet hk_lo]
  intro j
  let res := greedyBackwardList G k L hHall pick (Fintype.card V - k - 1) le_rfl
  have hjlt : j.val < res.1.length := by have := res.2.1; have := j.isLt; omega
  have hmem := res.2.2.2 j.val hjlt
  have hidx : (⟨Fintype.card V - k - 1 - (Fintype.card V - k - 1) + j.val, by
      have := j.isLt; omega⟩ : Fin (Fintype.card V - k - 1)) = j := Fin.ext (by dsimp; omega)
  rw [hidx] at hmem
  have hsymm : ((rightPosEquiv (Fintype.card V) k).symm (rightPos j)).val = j.val :=
    congrArg Fin.val ((rightPosEquiv (Fintype.card V) k).symm_apply_apply j)
  change res.1[((rightPosEquiv (Fintype.card V) k).symm (rightPos j)).val]'_ ∈
    candidateSet G k L j
  simpa only [hsymm] using hmem

/-! ### Section 4 and Proposition 4.1: `blockedMap`, `blockedArr`, and Layout Construction -/

/-- `v ∈ A_j` iff `v ∉ im(L)` and `blockedMap[v] > j` (`main.tex:363, 386`). -/
theorem mem_candidateSet_iff_lt_blockedMap {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} {L : LeftPartialLayout V k}
    {j : Fin (Fintype.card V - k - 1)} {v : V} :
    v ∈ candidateSet G k L j ↔ v ∉ Set.range L ∧ (j.val : ℕ∞) < blockedMap G k L v := by
  rw [mem_candidateSet, ← not_le, blockedMap_le_iff]
  constructor
  · rintro ⟨hv, hno⟩
    exact ⟨hv, fun ⟨i, hij, hadj⟩ ↦ hno i hij hadj⟩
  · rintro ⟨hv, hno⟩
    exact ⟨hv, fun i hij hadj ↦ hno ⟨i, hij, hadj⟩⟩

/-- Cardinality of `V \ im(L)` is `k + 1` whenever `k + 1 ≤ n`. -/
theorem card_unplacedFinset_eq {V : Type*} [Fintype V] {k : ℕ} (hk : k + 1 ≤ Fintype.card V)
    (L : LeftPartialLayout V k) :
    (unplacedFinset L).card = k + 1 := by
  classical
  have himg : (Finset.univ.image L).card = Fintype.card V - k - 1 := by
    rw [Finset.card_image_of_injective _ L.injective, Finset.card_univ, Fintype.card_fin]
  have hcompl : unplacedFinset L = (Finset.univ.image L)ᶜ := by
    ext v
    simp [mem_unplacedFinset, Finset.mem_compl, Finset.mem_image, Set.mem_range]
  rw [hcompl, Finset.card_compl, himg]
  omega

/-- Any valid `blockedArr` has length `k + 1` whenever `k + 1 ≤ n`. -/
theorem IsBlockedArr.length_eq {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : k + 1 ≤ Fintype.card V) {L : LeftPartialLayout V k} {arr : List V}
    (harr : IsBlockedArr G k L arr) :
    arr.length = k + 1 := by
  classical
  have hset : arr.toFinset = unplacedFinset L := by
    ext v
    simp [List.mem_toFinset, harr.mem_iff, mem_unplacedFinset]
  rw [← List.toFinset_card_of_nodup harr.nodup, hset, card_unplacedFinset_eq hk L]

/-- **Section 4 identity (`main.tex:364, 387`)**:
`|A_j| = (k + 1) - |{v ∈ V \ im(L) : blockedMap[v] ≤ j}|`. -/
theorem card_candidateSet_eq_sub_blockedMap {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk : k + 1 ≤ Fintype.card V)
    (L : LeftPartialLayout V k) (j : Fin (Fintype.card V - k - 1)) :
    (candidateSet G k L j).card = (k + 1) - (blockedLeFinset G k L j.val).card := by
  classical
  have hdisj : Disjoint (candidateSet G k L j) (blockedLeFinset G k L j.val) := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    have hlt := (mem_candidateSet_iff_lt_blockedMap.mp hvA).2
    have hle := (mem_blockedLeFinset.mp hvB).2
    exact not_lt_of_ge hle hlt
  have hunion : candidateSet G k L j ∪ blockedLeFinset G k L j.val = unplacedFinset L := by
    ext v
    simp only [Finset.mem_union, mem_candidateSet_iff_lt_blockedMap, mem_blockedLeFinset,
      mem_unplacedFinset]
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv
      rcases lt_or_ge (j.val : ℕ∞) (blockedMap G k L v) with hlt | hle
      · exact Or.inl ⟨hv, hlt⟩
      · exact Or.inr ⟨hv, hle⟩
  have hsum : (candidateSet G k L j).card + (blockedLeFinset G k L j.val).card = k + 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_unplacedFinset_eq hk L]
  omega

/-- Counting `{v ∈ V' : blockedMap[v] ≤ j}` via indices of `blockedArr` (`main.tex:437`). -/
theorem card_blockedLeFinset_eq_count_indices {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} {L : LeftPartialLayout V k}
    {arr : List V} (harr : IsBlockedArr G k L arr) (j : ℕ)
    (hdec : DecidablePred fun t : Fin arr.length ↦ blockedMap G k L arr[t.val] ≤ (j : ℕ∞)) :
    (blockedLeFinset G k L j).card =
      (@Finset.filter (Fin arr.length) (fun t ↦ blockedMap G k L arr[t.val] ≤ (j : ℕ∞)) hdec
        Finset.univ).card := by
  let _ := hdec
  refine (Finset.card_bij (fun (t : Fin arr.length) _ ↦ arr[t.val]) ?_ ?_ ?_).symm
  · intro t ht
    have hle := (Finset.mem_filter.mp ht).2
    have hmem : arr[t.val] ∈ arr := List.getElem_mem t.isLt
    exact mem_blockedLeFinset.mpr ⟨(harr.mem_iff _).mp hmem, hle⟩
  · intro t₁ _ t₂ _ heq
    exact Fin.ext ((List.Nodup.getElem_inj_iff harr.nodup).mp heq)
  · intro v hv
    have ⟨hv', hle⟩ := mem_blockedLeFinset.mp hv
    have hmem : v ∈ arr := (harr.mem_iff v).mpr hv'
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hmem
    exact ⟨⟨t, ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, rfl⟩

/-- **Proposition 4.1 right partial layout (`proposition:4.1`, `main.tex:375`)**:
`R(k + j + 1) := blockedArr[2k - n + j + 2]` for `0 ≤ j < n - k - 1`. -/
def rightPartialLayoutOfBlockedArr {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ}
    (hk_lo : (Fintype.card V - 1) / 2 ≤ k) (hk_hi : k + 1 ≤ Fintype.card V)
    {L : LeftPartialLayout V k} {arr : List V} (harr : IsBlockedArr G k L arr) :
    RightPartialLayout V k where
  toFun p :=
    let j := (rightPosEquiv (Fintype.card V) k).symm p
    arr[2 * k + 2 - Fintype.card V + j.val]'(by
      have hlen := harr.length_eq hk_hi
      have hj := j.isLt
      omega)
  inj' := by
    intro p₁ p₂ heq
    have hidx := (List.Nodup.getElem_inj_iff harr.nodup).mp heq
    have hj : (rightPosEquiv (Fintype.card V) k).symm p₁ =
        (rightPosEquiv (Fintype.card V) k).symm p₂ :=
      Fin.ext (by omega)
    exact (rightPosEquiv (Fintype.card V) k).symm.injective hj

/-- Evaluation formula for `rightPartialLayoutOfBlockedArr` at `k + j + 1` (`main.tex:375`). -/
theorem rightPartialLayoutOfBlockedArr_apply {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ}
    (hk_lo : (Fintype.card V - 1) / 2 ≤ k) (hk_hi : k + 1 ≤ Fintype.card V)
    {L : LeftPartialLayout V k} {arr : List V} (harr : IsBlockedArr G k L arr)
    (j : Fin (Fintype.card V - k - 1)) :
    rightPartialLayoutOfBlockedArr hk_lo hk_hi harr (rightPos j) =
      arr[2 * k + 2 - Fintype.card V + j.val]'(by
        have hlen := harr.length_eq hk_hi
        have hj := j.isLt
        omega) := by
  change arr[2 * k + 2 - Fintype.card V +
      ((rightPosEquiv (Fintype.card V) k).symm (rightPos j)).val]'_ = _
  have heq : ((rightPosEquiv (Fintype.card V) k).symm (rightPos j)).val = j.val :=
    congrArg Fin.val ((rightPosEquiv (Fintype.card V) k).symm_apply_apply j)
  congr 1
  omega

/-- **Proposition 4.1 (`proposition:4.1`, `main.tex:373-393`)**: Under the Hall conditions
`|A_j| ≥ n - k - j - 1` for all `0 ≤ j < n - k - 1`, the right partial layout
`R(k + j + 1) := blockedArr[2k - n + j + 2]` forms a feasible pair with `L`. -/
theorem rightPartialLayoutOfBlockedArr_feasible {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ}
    (hk_lo : (Fintype.card V - 1) / 2 ≤ k) (hk_hi : k + 1 ≤ Fintype.card V)
    {L : LeftPartialLayout V k} {arr : List V} (harr : IsBlockedArr G k L arr)
    (hHall : ∀ j : Fin (Fintype.card V - k - 1),
      Fintype.card V - k - j.val - 1 ≤ (candidateSet G k L j).card) :
    IsFeasiblePair G k L (rightPartialLayoutOfBlockedArr hk_lo hk_hi harr) := by
  classical
  rw [isFeasiblePair_iff_mem_candidateSet hk_lo]
  intro j
  rw [rightPartialLayoutOfBlockedArr_apply, mem_candidateSet_iff_lt_blockedMap]
  have hlen := harr.length_eq hk_hi
  have hj := j.isLt
  set idx := 2 * k + 2 - Fintype.card V + j.val
  have hidx_lt : idx < arr.length := by omega
  refine ⟨(harr.mem_iff _).mp (List.getElem_mem hidx_lt), ?_⟩
  by_contra hnot
  have hle : blockedMap G k L arr[idx] ≤ j.val := not_lt.mp hnot
  have hprefix : ∀ t : Fin arr.length, t.val ≤ idx → blockedMap G k L arr[t.val] ≤ j.val := by
    intro t ht
    rcases lt_or_eq_of_le ht with hlt | heq
    · exact ((List.pairwise_iff_getElem.mp harr.pairwise) t.val idx t.isLt hidx_lt hlt).trans hle
    · have : arr[t.val] = arr[idx] := by congr 1
      rw [this]
      exact hle
  have hsub : (Finset.univ.filter fun t : Fin arr.length ↦ t.val ≤ idx) ⊆
      (Finset.univ.filter fun t : Fin arr.length ↦ blockedMap G k L arr[t.val] ≤ j.val) := by
    intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprefix t (Finset.mem_filter.mp ht).2⟩
  have hcard_pre : (Finset.univ.filter fun t : Fin arr.length ↦ t.val ≤ idx).card = idx + 1 := by
    have hbij : (Finset.univ.filter fun t : Fin arr.length ↦ t.val ≤ idx).card =
        Fintype.card (Fin (idx + 1)) := by
      refine Finset.card_bij (fun t ht ↦ ⟨t.val, by have := (Finset.mem_filter.mp ht).2; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ by have h1 := congrArg Fin.val h; exact Fin.ext h1)
        (fun r _ ↦ ⟨⟨r.val, by have := r.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := r.isLt; omega⟩,
          Fin.ext rfl⟩)
    rw [hbij, Fintype.card_fin]
  have hcount : idx + 1 ≤ (blockedLeFinset G k L j.val).card := by
    rw [card_blockedLeFinset_eq_count_indices harr j.val inferInstance, ← hcard_pre]
    exact Finset.card_le_card hsub
  have hA := card_candidateSet_eq_sub_blockedMap (G := G) hk_hi L j
  have hHj := hHall j
  omega

/-- Explicit full layout `π` whose inverse concatenates `L` (positions `0 .. n - k - 2`) and
`blockedArr` (positions `n - k - 1 .. n - 1`), placing the middle `2k - n + 2` unplaced vertices
before the `n - k - 1` right-side vertices (`Algorithm 1`, line 26, `main.tex:457`). -/
noncomputable def layoutOfLeftAndBlockedArr {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk_hi : k + 1 ≤ Fintype.card V)
    (L : LeftPartialLayout V k) {arr : List V} (harr : IsBlockedArr G k L arr) :
    Layout V :=
  let hlen := harr.length_eq hk_hi
  let g : Fin (Fintype.card V) → V := fun p ↦
    if hp : p.val < Fintype.card V - k - 1 then
      L ⟨p.val, hp⟩
    else
      arr[p.val - (Fintype.card V - k - 1)]'(by have := p.isLt; omega)
  have hginj : Function.Injective g := by
    intro p₁ p₂ heq
    dsimp only [g] at heq
    split_ifs at heq with h₁ h₂ h₂
    · have h1 := congrArg Fin.val (L.injective heq)
      exact Fin.ext h1
    · have hmem : arr[p₂.val - (Fintype.card V - k - 1)]'(by have := p₂.isLt; omega) ∈ arr :=
        List.getElem_mem _
      exact False.elim (((harr.mem_iff _).mp hmem) ⟨_, heq⟩)
    · have hmem : arr[p₁.val - (Fintype.card V - k - 1)]'(by have := p₁.isLt; omega) ∈ arr :=
        List.getElem_mem _
      exact False.elim (((harr.mem_iff _).mp hmem) ⟨_, heq.symm⟩)
    · have hidx := (List.Nodup.getElem_inj_iff harr.nodup).mp heq
      exact Fin.ext (by omega)
  have hgbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, Fintype.card_fin _⟩
  (Equiv.ofBijective g hgbij).symm

/-- `layoutOfLeftAndBlockedArr` induces `L` and `rightPartialLayoutOfBlockedArr`. -/
theorem layoutOfLeftAndBlockedArr_induces {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ}
    (hk_lo : (Fintype.card V - 1) / 2 ≤ k) (hk_hi : k + 1 ≤ Fintype.card V)
    (L : LeftPartialLayout V k) {arr : List V} (harr : IsBlockedArr G k L arr) :
    Induces (layoutOfLeftAndBlockedArr hk_hi L harr) L
      (rightPartialLayoutOfBlockedArr hk_lo hk_hi harr) := by
  rw [induces_iff]
  constructor
  · intro i
    change (if hp : i.val < Fintype.card V - k - 1 then L ⟨i.val, hp⟩ else _) = L i
    simp [i.isLt]
  · intro p
    have hp_not : ¬ p.1.val < Fintype.card V - k - 1 := by have := p.2; omega
    have hlen := harr.length_eq hk_hi
    change (if hp : p.1.val < Fintype.card V - k - 1 then L ⟨p.1.val, hp⟩
      else arr[p.1.val - (Fintype.card V - k - 1)]'(by have := p.1.isLt; omega)) =
      rightPartialLayoutOfBlockedArr hk_lo hk_hi harr p
    simp only [hp_not, ↓reduceDIte]
    change arr[p.1.val - (Fintype.card V - k - 1)]'_ =
      arr[2 * k + 2 - Fintype.card V +
        ((rightPosEquiv (Fintype.card V) k).symm p).val]'_
    congr 1
    rw [rightPosEquiv_symm_val]
    have := p.2
    omega

/-- Position assigned by `layoutOfLeftAndBlockedArr` to a left-placed vertex `L j`. -/
theorem layoutOfLeftAndBlockedArr_apply_left {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk_hi : k + 1 ≤ Fintype.card V)
    (L : LeftPartialLayout V k) {arr : List V} (harr : IsBlockedArr G k L arr)
    (j : Fin (Fintype.card V - k - 1)) :
    (layoutOfLeftAndBlockedArr hk_hi L harr (L j)).val = j.val := by
  have h1 :
      (layoutOfLeftAndBlockedArr hk_hi L harr).symm ⟨j.val, by have := j.isLt; omega⟩ = L j := by
    change (if hp : j.val < Fintype.card V - k - 1 then L ⟨j.val, hp⟩ else _) = L j
    simp [j.isLt]
  have h2 := congrArg (fun x ↦ (layoutOfLeftAndBlockedArr hk_hi L harr x).val) h1
  simpa using h2.symm

/-- Position assigned by `layoutOfLeftAndBlockedArr` to an unplaced vertex `arr[s]`. -/
theorem layoutOfLeftAndBlockedArr_apply_right {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk_hi : k + 1 ≤ Fintype.card V)
    (L : LeftPartialLayout V k) {arr : List V} (harr : IsBlockedArr G k L arr)
    {s : ℕ} (hs : s < arr.length) :
    (layoutOfLeftAndBlockedArr hk_hi L harr (arr[s]'hs)).val = (Fintype.card V - k - 1) + s := by
  have hlen := harr.length_eq hk_hi
  have hlt : (Fintype.card V - k - 1) + s < Fintype.card V := by omega
  have h1 : (layoutOfLeftAndBlockedArr hk_hi L harr).symm ⟨(Fintype.card V - k - 1) + s, hlt⟩ =
      arr[s]'hs := by
    change (if hp : (Fintype.card V - k - 1) + s < Fintype.card V - k - 1 then _
      else arr[(Fintype.card V - k - 1) + s - (Fintype.card V - k - 1)]'_) = arr[s]'hs
    simp [show ¬ (Fintype.card V - k - 1) + s < Fintype.card V - k - 1 by omega]
  have h2 := congrArg (fun x ↦ (layoutOfLeftAndBlockedArr hk_hi L harr x).val) h1
  simpa using h2.symm

/-- Under Hall's conditions, `layoutOfLeftAndBlockedArr` is a valid layout with bandwidth at
most `k`. -/
theorem layoutOfLeftAndBlockedArr_bandwidth_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ}
    (hk_lo : (Fintype.card V - 1) / 2 ≤ k) (hk_hi : k + 1 ≤ Fintype.card V)
    (L : LeftPartialLayout V k) {arr : List V} (harr : IsBlockedArr G k L arr)
    (hHall : ∀ j : Fin (Fintype.card V - k - 1),
      Fintype.card V - k - j.val - 1 ≤ (candidateSet G k L j).card) :
    layoutBandwidth G (layoutOfLeftAndBlockedArr hk_hi L harr) ≤ k :=
  (isFeasiblePair_iff.mp (rightPartialLayoutOfBlockedArr_feasible hk_lo hk_hi harr hHall)).2 _
    (layoutOfLeftAndBlockedArr_induces hk_lo hk_hi L harr)

end Papers.arxiv_2602_01755
