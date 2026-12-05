module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Budden, Adam Gregory, "Weakened
   Gallai-Ramsey Numbers for Books", arXiv:2608.12673, https://arxiv.org/abs/2608.12673.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.BookRamsey
public import PaperLib.Combinatorics.Ramsey.WeakenedGallaiRamsey
import Papers.arxiv_2608_12673.StructuralBounds
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith

/-!
# Section 3: Weakened Gallai–Ramsey Numbers for `B_3` and `B_4`

Formalizes Section 3 (`lines 342–384`) of *Weakened Gallai-Ramsey Numbers for Books*
(`arXiv:2608.12673`), together with a direct proof of the `t = 3`, `B_4` base case cited from
Jakhar and Moun (`\cite{JM}`).

## Main declarations

Inside `namespace Papers.arxiv_2608_12673`:
- `weakenedGallaiRamseyNumber_bookGraph_three`:
  for all `3 ≤ t`, `weakenedGallaiRamseyNumber t 2 (bookGraph 3) = 6`.
- `weakenedGallaiRamseyNumber_three_two_bookGraph_four` (Jakhar–Moun case cited in `\label{grB4}`):
  `weakenedGallaiRamseyNumber 3 2 (bookGraph 4) = 7`.
- `weakenedGallaiRamseyNumber_bookGraph_four`:
  for all `3 ≤ t`, `weakenedGallaiRamseyNumber t 2 (bookGraph 4) = if t = 3 then 7 else 8`.

## Source correspondence & errata

Corresponds to Section 3 (`\label{B3andB4}`, `lines 342–384`) and Figure `fig9.pdf` of
`arXiv:2608.12673` (`Weakened_Gallai-Ramsey_Numbers_for_Books_-_arXiv.tex`). Errata: none.
-/

public section

namespace Papers.arxiv_2608_12673

open SimpleGraph

private lemma third_fin_three {a b : Fin 3} (hab : a ≠ b) :
    ∃ c : Fin 3, c ≠ a ∧ c ≠ b ∧ ∀ x : Fin 3, x ≠ a → x ≠ b → x = c := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide

private def copyCompEmb {V V' W : Type*} {H : SimpleGraph W} (emb : V' ↪ V)
    (f : Copy H (⊤ : SimpleGraph V')) : Copy H (⊤ : SimpleGraph V) :=
  ⟨⟨fun x ↦ emb (f x), fun huv ↦ emb.injective.ne (f.toHom.map_adj huv)⟩,
    emb.injective.comp f.injective⟩

private lemma copy_pullback_usesAtMostColors {V V' κ W : Type*} {H : SimpleGraph W}
    {C : TopEdgeLabeling V κ} (emb : V' ↪ V) {s : ℕ}
    (hf : ∃ f : Copy H (⊤ : SimpleGraph V'), (C.pullback emb).UsesAtMostColors f s) :
    ∃ g : Copy H (⊤ : SimpleGraph V), C.UsesAtMostColors g s := by
  obtain ⟨f, hf⟩ := hf
  obtain ⟨S, hScard, hSmem⟩ := TopEdgeLabeling.usesAtMostColors_iff.mp hf
  exact ⟨copyCompEmb emb f,
    TopEdgeLabeling.usesAtMostColors_iff.mpr ⟨S, hScard, fun u v huv ↦ hSmem u v huv⟩⟩

private lemma topPullback_get_eq {V V' κ : Type*} (C : TopEdgeLabeling V κ) (emb : V' ↪ V)
    {u v : V'} {h' : u ≠ v} (h : emb u ≠ emb v) :
    C.get (emb u) (emb v) h = (TopEdgeLabeling.pullback C emb).get u v h' := rfl

private lemma card_compl_singleton_fin {m : ℕ} (x : Fin m) :
    Fintype.card {v : Fin m // v ≠ x} = m - 1 := by
  rw [Fintype.card_subtype, show Finset.univ.filter (fun v : Fin m ↦ v ≠ x) =
    Finset.univ.erase x from by ext v; simp [Finset.mem_erase, ne_comm],
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]

private lemma isGallaiPartition_two_dichotomy {m t n : ℕ} (hn : 1 ≤ n) (hm : 2 * n - 1 ≤ m)
    {C : TopEdgeLabeling (Fin m) (Fin t)} {block : Fin m → Fin 2} {c₀ c₁ : Fin t}
    {B : TopEdgeLabeling (Fin 2) (Fin 2)} (hP : C.IsIndexedGallaiPartition block c₀ c₁ B) :
    (∃ f : Copy (bookGraph n) (⊤ : SimpleGraph (Fin m)), C.UsesAtMostColors f 2) ∨
      ∃ (x : Fin m) (c_star : Fin t), ∀ (y : Fin m) (hy : x ≠ y), C.get x y hy = c_star := by
  have hsum := sum_card_blockFiber_eq block
  rw [Fin.sum_univ_two, Fintype.card_fin] at hsum
  have hpos0 : 1 ≤ (blockFiber block 0).card :=
    Finset.card_pos.mpr (hP.blockFiber_nonempty 0)
  have hpos1 : 1 ≤ (blockFiber block 1).card :=
    Finset.card_pos.mpr (hP.blockFiber_nonempty 1)
  by_cases h01 : n ≤ (blockFiber block 0).card ∧ 2 ≤ (blockFiber block 1).card
  · exact Or.inl (exists_copy_bookGraph_usesAtMostColors_two_of_isGallaiPartition_two hP
      (by decide : (0 : Fin 2) ≠ 1) h01.1 h01.2)
  by_cases h10 : n ≤ (blockFiber block 1).card ∧ 2 ≤ (blockFiber block 0).card
  · exact Or.inl (exists_copy_bookGraph_usesAtMostColors_two_of_isGallaiPartition_two hP
      (by decide : (1 : Fin 2) ≠ 0) h10.1 h10.2)
  right
  let c_star : Fin t := if B.get 0 1 (by decide) = 0 then c₀ else c₁
  have hsing : (blockFiber block 0).card = 1 ∨ (blockFiber block 1).card = 1 := by omega
  rcases hsing with h0 | h1
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h0
    have hbx : block x = 0 := mem_blockFiber.mp (hx ▸ Finset.mem_singleton_self x)
    refine ⟨x, c_star, fun y hy ↦ ?_⟩
    have hby : block y ≠ 0 := fun h ↦ by
      have hym : y ∈ ({x} : Finset (Fin m)) := hx ▸ mem_blockFiber.mpr h
      exact hy (Finset.mem_singleton.mp hym).symm
    exact isGallaiPartition_two_get_eq hP hy (by rw [hbx]; exact hby.symm)
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
    have hbx : block x = 1 := mem_blockFiber.mp (hx ▸ Finset.mem_singleton_self x)
    refine ⟨x, c_star, fun y hy ↦ ?_⟩
    have hby : block y ≠ 1 := fun h ↦ by
      have hym : y ∈ ({x} : Finset (Fin m)) := hx ▸ mem_blockFiber.mpr h
      exact hy (Finset.mem_singleton.mp hym).symm
    exact isGallaiPartition_two_get_eq hP hy (by rw [hbx]; exact hby.symm)

private lemma book_of_gt_on_compl_singleton {m t k' n : ℕ}
    {C : TopEdgeLabeling (Fin m) (Fin t)} {x : Fin m}
    {block' : {v : Fin m // v ≠ x} → Fin k'} {d₀ d₁ : Fin t}
    {B' : TopEdgeLabeling (Fin k') (Fin 2)}
    (hP' : (C.pullback ⟨Subtype.val, Subtype.val_injective⟩).IsIndexedGallaiPartition
      block' d₀ d₁ B')
    (hgt : 2 * (m - 1) < k' * (m - 1 - n + 1)) :
    ∃ f : Copy (bookGraph n) (⊤ : SimpleGraph (Fin m)), C.UsesAtMostColors f 2 := by
  let emb : {v : Fin m // v ≠ x} ↪ Fin m := ⟨Subtype.val, Subtype.val_injective⟩
  let e : Fin (m - 1) ≃ {v : Fin m // v ≠ x} :=
    (Fintype.equivFinOfCardEq (card_compl_singleton_fin x)).symm
  let emb' : Fin (m - 1) ↪ Fin m := e.toEmbedding.trans emb
  have hP'' : (C.pullback emb').IsIndexedGallaiPartition (block' ∘ e) d₀ d₁ B' :=
    TopEdgeLabeling.isIndexedGallaiPartition_iff.mpr
      ⟨hP'.two_le, hP'.surjective.comp e.surjective, fun {u v} huv hb ↦
        hP'.get_eq (e.injective.ne huv) hb⟩
  exact copy_pullback_usesAtMostColors emb' (exists_copy_bookGraph_usesAtMostColors_two_of_gt
    (C.pullback emb') hP'' hgt)

private lemma book_of_star_and_two_block {m t n : ℕ} {C : TopEdgeLabeling (Fin m) (Fin t)}
    {x : Fin m} {c_star : Fin t} (hx : ∀ (y : Fin m) (hy : x ≠ y), C.get x y hy = c_star)
    {block' : {v : Fin m // v ≠ x} → Fin 2} {d₀ d₁ : Fin t}
    {B' : TopEdgeLabeling (Fin 2) (Fin 2)}
    (hP' : (C.pullback ⟨Subtype.val, Subtype.val_injective⟩).IsIndexedGallaiPartition
      block' d₀ d₁ B')
    {i j : Fin 2} (hij : i ≠ j) (hi : n ≤ (blockFiber block' i).card) :
    ∃ f : Copy (bookGraph n) (⊤ : SimpleGraph (Fin m)), C.UsesAtMostColors f 2 := by
  let emb : {v : Fin m // v ≠ x} ↪ Fin m := ⟨Subtype.val, Subtype.val_injective⟩
  obtain ⟨y, hy⟩ := hP'.blockFiber_nonempty j
  have hby := mem_blockFiber.mp hy
  let S : Finset (Fin m) := (blockFiber block' i).map emb
  have hS : n ≤ S.card := by rw [Finset.card_map]; exact hi
  let c_B : Fin t := if B'.get 0 1 (by decide) = 0 then d₀ else d₁
  refine exists_copy_bookGraph_usesAtMostColors_two_of_finset y.2.symm hS
    (c₁ := c_star) (c₂ := c_B) (Or.inl (hx y.1 y.2.symm)) fun w hw ↦ ?_
  obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp hw
  have hbw' := mem_blockFiber.mp hw'
  have hyw' : y ≠ w' := fun h ↦ hij (hbw'.symm.trans (h ▸ hby))
  have hyw : y.1 ≠ emb w' := fun h ↦ hyw' (Subtype.ext h)
  exact ⟨w'.2.symm, hyw, Or.inl (hx w'.1 w'.2.symm),
    Or.inr (isGallaiPartition_two_get_eq hP' hyw' (by rw [hby, hbw']; exact hij.symm))⟩

private lemma sort_four_blocks {V : Type*} [Fintype V] (block : V → Fin 4) :
    ∃ i₁ i₂ i₃ i₄ : Fin 4,
      (i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₁ ≠ i₄ ∧ i₂ ≠ i₃ ∧ i₂ ≠ i₄ ∧ i₃ ≠ i₄) ∧
      (blockFiber block i₄).card ≤ (blockFiber block i₃).card ∧
      (blockFiber block i₃).card ≤ (blockFiber block i₂).card ∧
      (blockFiber block i₂).card ≤ (blockFiber block i₁).card ∧
      (blockFiber block i₁).card + (blockFiber block i₂).card +
        (blockFiber block i₃).card + (blockFiber block i₄).card = Fintype.card V := by
  let τ := Tuple.sort (fun i : Fin 4 ↦ (blockFiber block i).card)
  have hmono := Tuple.monotone_sort (fun i : Fin 4 ↦ (blockFiber block i).card)
  refine ⟨τ 3, τ 2, τ 1, τ 0,
    ⟨τ.injective.ne (by decide), τ.injective.ne (by decide), τ.injective.ne (by decide),
     τ.injective.ne (by decide), τ.injective.ne (by decide), τ.injective.ne (by decide)⟩,
    hmono (by decide : (0 : Fin 4) ≤ 1), hmono (by decide : (1 : Fin 4) ≤ 2),
    hmono (by decide : (2 : Fin 4) ≤ 3), ?_⟩
  have h4 : (∑ a : Fin 4, (blockFiber block (τ a)).card) =
      (blockFiber block (τ 0)).card + (blockFiber block (τ 1)).card +
        (blockFiber block (τ 2)).card + (blockFiber block (τ 3)).card := by
    simp [Fin.sum_univ_four, add_assoc]
  have hperm := Equiv.sum_comp τ (fun i ↦ (blockFiber block i).card)
  have htot := sum_card_blockFiber_eq block
  linarith

private lemma book_of_two_blocks_sum_four {V κ : Type*} [Fintype V] {C : TopEdgeLabeling V κ}
    {block : V → Fin 4} {c₀ c₁ : κ} {B : TopEdgeLabeling (Fin 4) (Fin 2)}
    (hP : C.IsIndexedGallaiPartition block c₀ c₁ B) {i₁ i₂ i₃ i₄ : Fin 4}
    (hdisj : i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₁ ≠ i₄ ∧ i₂ ≠ i₃ ∧ i₂ ≠ i₄ ∧ i₃ ≠ i₄)
    {n : ℕ} (hn : n ≤ (blockFiber block i₁).card + (blockFiber block i₂).card) :
    ∃ f : Copy (bookGraph n) (⊤ : SimpleGraph V), C.UsesAtMostColors f 2 := by
  classical
  rcases hdisj with ⟨hi12, hi13, hi14, hi23, hi24, hi34⟩
  obtain ⟨u, hu⟩ := hP.blockFiber_nonempty i₃; obtain ⟨v, hv⟩ := hP.blockFiber_nonempty i₄
  have hbu := mem_blockFiber.mp hu; have hbv := mem_blockFiber.mp hv
  have huv : u ≠ v := fun h ↦ hi34 (hbu.symm.trans (h ▸ hbv))
  have hS : (blockFiber block i₁ ∪ blockFiber block i₂).card =
      (blockFiber block i₁).card + (blockFiber block i₂).card :=
    Finset.card_union_of_disjoint (disjoint_blockFiber block hi12)
  have hmem_col : ∀ {a b : V} (hab : a ≠ b), block a ≠ block b → C.get a b hab = c₀ ∨
      C.get a b hab = c₁ := fun {a b} hab hba ↦ by
    rw [hP.get_eq hab hba]; split_ifs <;> simp
  refine exists_copy_bookGraph_usesAtMostColors_two_of_finset huv (hS ▸ hn)
    (hmem_col huv (by rw [hbu, hbv]; exact hi34)) fun w hw ↦ ?_
  have hbw : block w = i₁ ∨ block w = i₂ := (Finset.mem_union.mp hw).elim
    (fun h ↦ Or.inl (mem_blockFiber.mp h)) (fun h ↦ Or.inr (mem_blockFiber.mp h))
  have hw3 : block w ≠ i₃ := hbw.elim (fun h ↦ h ▸ hi13) (fun h ↦ h ▸ hi23)
  have hw4 : block w ≠ i₄ := hbw.elim (fun h ↦ h ▸ hi14) (fun h ↦ h ▸ hi24)
  have huw : u ≠ w := fun h ↦ hw3 (h ▸ hbu); have hvw : v ≠ w := fun h ↦ hw4 (h ▸ hbv)
  exact ⟨huw, hvw, hmem_col huw (by rw [hbu]; exact hw3.symm),
    hmem_col hvw (by rw [hbv]; exact hw4.symm)⟩

private lemma weakenedGallaiRamseyNumber_bookGraph_upper_of_even {t n : ℕ} (hn : 2 ≤ n) :
    weakenedGallaiRamseyNumber t 2 (bookGraph n) ≤ 2 * n := by
  rw [weakenedGallaiRamseyNumber_le_iff (by decide : 1 ≤ 2), isWeakenedGallaiRamsey_top_iff]
  intro (C : TopEdgeLabeling (Fin (2 * n)) (Fin t)) hC
  obtain ⟨k, block, c₀, c₁, B, hmin⟩ :=
    TopEdgeLabeling.IsGallaiColoring.exists_isMinimalIndexedGallaiPartition hC
      (by rw [Fintype.card_fin]; omega : 2 ≤ Fintype.card (Fin (2 * n)))
  have hk2 := hmin.isIndexedGallaiPartition.two_le
  have hk3 := hmin.card_ne_three
  rcases (by omega : k = 2 ∨ 4 ≤ k) with rfl | hk4
  · rcases isGallaiPartition_two_dichotomy (n := n) (by omega) (by omega)
      hmin.isIndexedGallaiPartition with h | ⟨x, c_star, hx⟩
    · exact h
    · let emb : {v : Fin (2 * n) // v ≠ x} ↪ Fin (2 * n) := ⟨Subtype.val, Subtype.val_injective⟩
      let C' := TopEdgeLabeling.pullback C emb
      have hC' : C'.IsGallaiColoring := hC.pullback emb
      have hcard' := card_compl_singleton_fin x
      obtain ⟨k', block', d₀, d₁, B', hmin'⟩ :=
        TopEdgeLabeling.IsGallaiColoring.exists_isMinimalIndexedGallaiPartition hC'
          (by rw [hcard']; omega : 2 ≤ Fintype.card {v : Fin (2 * n) // v ≠ x})
      have hk'2 := hmin'.isIndexedGallaiPartition.two_le
      have hk'3 := hmin'.card_ne_three
      rcases (by omega : k' = 2 ∨ 4 ≤ k') with rfl | hk'4
      · have hsum' := sum_card_blockFiber_eq block'
        rw [Fin.sum_univ_two, hcard'] at hsum'
        have hpos0 : 1 ≤ (blockFiber block' 0).card :=
          Finset.card_pos.mpr (hmin'.isIndexedGallaiPartition.blockFiber_nonempty 0)
        have hpos1 : 1 ≤ (blockFiber block' 1).card :=
          Finset.card_pos.mpr (hmin'.isIndexedGallaiPartition.blockFiber_nonempty 1)
        by_cases h01 : n ≤ (blockFiber block' 0).card ∧ 2 ≤ (blockFiber block' 1).card
        · exact copy_pullback_usesAtMostColors emb
            (exists_copy_bookGraph_usesAtMostColors_two_of_isGallaiPartition_two
              hmin'.isIndexedGallaiPartition (by decide : (0 : Fin 2) ≠ 1) h01.1 h01.2)
        by_cases h10 : n ≤ (blockFiber block' 1).card ∧ 2 ≤ (blockFiber block' 0).card
        · exact copy_pullback_usesAtMostColors emb
            (exists_copy_bookGraph_usesAtMostColors_two_of_isGallaiPartition_two
              hmin'.isIndexedGallaiPartition (by decide : (1 : Fin 2) ≠ 0) h10.1 h10.2)
        rcases (by omega : n ≤ (blockFiber block' 0).card ∨ n ≤ (blockFiber block' 1).card)
            with hn' | hn'
        · exact book_of_star_and_two_block hx hmin'.isIndexedGallaiPartition
            (by decide : (0 : Fin 2) ≠ 1) hn'
        · exact book_of_star_and_two_block hx hmin'.isIndexedGallaiPartition
            (by decide : (1 : Fin 2) ≠ 0) hn'
      · refine book_of_gt_on_compl_singleton hmin'.isIndexedGallaiPartition ?_
        have hsub : 2 * n - 1 - n + 1 = n := by omega
        rw [hsub]
        have : 2 * (2 * n - 1) < 4 * n := by omega
        exact lt_of_lt_of_le this (Nat.mul_le_mul_right n hk'4)
  · refine exists_copy_bookGraph_usesAtMostColors_two_of_gt C hmin.isIndexedGallaiPartition ?_
    have hsub : 2 * n - n + 1 = n + 1 := by omega
    rw [hsub]
    have : 2 * (2 * n) < 4 * (n + 1) := by omega
    exact lt_of_lt_of_le this (Nat.mul_le_mul_right (n + 1) hk4)

/-- **Theorem `B3-t`**: for all `t ≥ 3`, `gr^t_2(B_3) = 6`. -/
theorem weakenedGallaiRamseyNumber_bookGraph_three (t : ℕ) (ht : 3 ≤ t) :
    weakenedGallaiRamseyNumber t 2 (bookGraph 3) = 6 := by
  apply le_antisymm
  · exact weakenedGallaiRamseyNumber_bookGraph_upper_of_even (t := t) (n := 3) (by decide)
  · simpa using general_lower_bound_weakenedGallaiRamseyNumber_bookGraph t 3 ht (by decide)

/-- **Jakhar–Moun (`[JM]`) `t = 3` base case for `B_4`**: `gr^3_2(B_4) = 7`. -/
theorem weakenedGallaiRamseyNumber_three_two_bookGraph_four :
    weakenedGallaiRamseyNumber 3 2 (bookGraph 4) = 7 := by
  apply le_antisymm
  · rw [weakenedGallaiRamseyNumber_le_iff (by decide : 1 ≤ 2), isWeakenedGallaiRamsey_top_iff]
    intro (C : TopEdgeLabeling (Fin 7) (Fin 3)) hC
    obtain ⟨k, block, c₀, c₁, B, hmin⟩ :=
      TopEdgeLabeling.IsGallaiColoring.exists_isMinimalIndexedGallaiPartition hC
        (by decide : 2 ≤ Fintype.card (Fin 7))
    have hk2 := hmin.isIndexedGallaiPartition.two_le
    have hk3 := hmin.card_ne_three
    rcases (by omega : k = 2 ∨ 4 ≤ k) with rfl | hk4
    · rcases isGallaiPartition_two_dichotomy (n := 4) (by decide) (by decide)
        hmin.isIndexedGallaiPartition with h | ⟨x, c_star, hx⟩
      · exact h
      · let emb : {v : Fin 7 // v ≠ x} ↪ Fin 7 := ⟨Subtype.val, Subtype.val_injective⟩
        let C' := TopEdgeLabeling.pullback C emb
        have hC' : C'.IsGallaiColoring := hC.pullback emb
        have hcard6 := card_compl_singleton_fin x
        obtain ⟨k', block', d₀, d₁, B', hmin'⟩ :=
          TopEdgeLabeling.IsGallaiColoring.exists_isMinimalIndexedGallaiPartition hC'
            (by rw [hcard6]; decide : 2 ≤ Fintype.card {v : Fin 7 // v ≠ x})
        have hk'2 := hmin'.isIndexedGallaiPartition.two_le
        have hk'3 := hmin'.card_ne_three
        rcases (by omega : k' = 2 ∨ k' = 4 ∨ 5 ≤ k') with rfl | rfl | hk'5
        · have hsum' := sum_card_blockFiber_eq block'
          rw [Fin.sum_univ_two, hcard6] at hsum'
          have hpos0 : 1 ≤ (blockFiber block' 0).card :=
            Finset.card_pos.mpr (hmin'.isIndexedGallaiPartition.blockFiber_nonempty 0)
          have hpos1 : 1 ≤ (blockFiber block' 1).card :=
            Finset.card_pos.mpr (hmin'.isIndexedGallaiPartition.blockFiber_nonempty 1)
          by_cases h01 : 4 ≤ (blockFiber block' 0).card ∧ 2 ≤ (blockFiber block' 1).card
          · exact copy_pullback_usesAtMostColors emb
              (exists_copy_bookGraph_usesAtMostColors_two_of_isGallaiPartition_two
                hmin'.isIndexedGallaiPartition (by decide : (0 : Fin 2) ≠ 1) h01.1 h01.2)
          by_cases h10 : 4 ≤ (blockFiber block' 1).card ∧ 2 ≤ (blockFiber block' 0).card
          · exact copy_pullback_usesAtMostColors emb
              (exists_copy_bookGraph_usesAtMostColors_two_of_isGallaiPartition_two
                hmin'.isIndexedGallaiPartition (by decide : (1 : Fin 2) ≠ 0) h10.1 h10.2)
          by_cases h4 : 4 ≤ (blockFiber block' 0).card ∨ 4 ≤ (blockFiber block' 1).card
          · rcases h4 with h4 | h4
            · exact book_of_star_and_two_block hx hmin'.isIndexedGallaiPartition
                (by decide : (0 : Fin 2) ≠ 1) h4
            · exact book_of_star_and_two_block hx hmin'.isIndexedGallaiPartition
                (by decide : (1 : Fin 2) ≠ 0) h4
          · have hk0 : (blockFiber block' 0).card = 3 := by omega
            have hk1 : (blockFiber block' 1).card = 3 := by omega
            let c_B : Fin 3 := if B'.get 0 1 (by decide) = 0 then d₀ else d₁
            by_cases hsame : c_star = c_B
            · obtain ⟨u, hu, v, hv, huv'⟩ :=
                Finset.one_lt_card.mp (by omega : 1 < (blockFiber block' 0).card)
              have hbu := mem_blockFiber.mp hu; have hbv := mem_blockFiber.mp hv
              have huv : emb u ≠ emb v := fun h ↦ huv' (Subtype.ext h)
              let S : Finset (Fin 7) := insert x ((blockFiber block' 1).map emb)
              have hx_nmem : x ∉ (blockFiber block' 1).map emb := fun hm ↦ by
                obtain ⟨z, _, hz⟩ := Finset.mem_map.mp hm; exact z.2 hz
              have hS : 4 ≤ S.card := by
                rw [Finset.card_insert_of_notMem hx_nmem, Finset.card_map, hk1]
              refine exists_copy_bookGraph_usesAtMostColors_two_of_finset huv hS
                (c₁ := c_star) (c₂ := C.get (emb u) (emb v) huv) (Or.inr rfl) fun w hw ↦ ?_
              rcases Finset.mem_insert.mp hw with rfl | hw'
              · refine ⟨u.2, v.2, Or.inl ?_, Or.inl ?_⟩
                · rw [EdgeLabeling.get_comm]; exact hx u.1 u.2.symm
                · rw [EdgeLabeling.get_comm]; exact hx v.1 v.2.symm
              · obtain ⟨w', hw'', rfl⟩ := Finset.mem_map.mp hw'
                have hbw' := mem_blockFiber.mp hw''
                have huw' : u ≠ w' := fun h ↦
                  (by decide : (0 : Fin 2) ≠ 1) (hbu.symm.trans (h ▸ hbw'))
                have hvw' : v ≠ w' := fun h ↦
                  (by decide : (0 : Fin 2) ≠ 1) (hbv.symm.trans (h ▸ hbw'))
                exact ⟨fun h ↦ huw' (Subtype.ext h), fun h ↦ hvw' (Subtype.ext h),
                  Or.inl (hsame ▸ isGallaiPartition_two_get_eq hmin'.isIndexedGallaiPartition huw'
                    (by rw [hbu, hbw']; decide)),
                  Or.inl (hsame ▸ isGallaiPartition_two_get_eq hmin'.isIndexedGallaiPartition hvw'
                    (by rw [hbv, hbw']; decide))⟩
            · obtain ⟨c₃, hc₃_star, hc₃_B, hc₃_uniq⟩ := third_fin_three hsame
              by_cases hex : ∃ (i : Fin 2) (u v : {v : Fin 7 // v ≠ x}) (huv : u ≠ v),
                  block' u = i ∧ block' v = i ∧
                    (C'.get u v huv = c_star ∨ C'.get u v huv = c_B)
              · obtain ⟨i, u, v, huv', hbu, hbv, hcuv⟩ := hex
                let j : Fin 2 := 1 - i
                have hij : i ≠ j := by fin_cases i <;> decide
                have hkj : (blockFiber block' j).card = 3 := by
                  fin_cases i <;> [exact hk1; exact hk0]
                let S : Finset (Fin 7) := insert x ((blockFiber block' j).map emb)
                have hx_nmem : x ∉ (blockFiber block' j).map emb := fun hm ↦ by
                  obtain ⟨z, _, hz⟩ := Finset.mem_map.mp hm; exact z.2 hz
                have hS : 4 ≤ S.card := by
                  rw [Finset.card_insert_of_notMem hx_nmem, Finset.card_map, hkj]
                have huv : emb u ≠ emb v := fun h ↦ huv' (Subtype.ext h)
                have hcuv' : C.get (emb u) (emb v) huv = c_star ∨
                    C.get (emb u) (emb v) huv = c_B := by
                  rw [topPullback_get_eq C emb huv (h' := huv')]; exact hcuv
                refine exists_copy_bookGraph_usesAtMostColors_two_of_finset huv hS
                  (c₁ := c_star) (c₂ := c_B) hcuv' fun w hw ↦ ?_
                rcases Finset.mem_insert.mp hw with rfl | hw'
                · refine ⟨u.2, v.2, Or.inl ?_, Or.inl ?_⟩
                  · rw [EdgeLabeling.get_comm]; exact hx u.1 u.2.symm
                  · rw [EdgeLabeling.get_comm]; exact hx v.1 v.2.symm
                · obtain ⟨w', hw'', rfl⟩ := Finset.mem_map.mp hw'
                  have hbw' := mem_blockFiber.mp hw''
                  have huw' : u ≠ w' := fun h ↦ hij (hbu.symm.trans (h ▸ hbw'))
                  have hvw' : v ≠ w' := fun h ↦ hij (hbv.symm.trans (h ▸ hbw'))
                  exact ⟨fun h ↦ huw' (Subtype.ext h), fun h ↦ hvw' (Subtype.ext h),
                    Or.inr (isGallaiPartition_two_get_eq hmin'.isIndexedGallaiPartition huw'
                      (by rw [hbu, hbw']; exact hij)),
                    Or.inr (isGallaiPartition_two_get_eq hmin'.isIndexedGallaiPartition hvw'
                      (by rw [hbv, hbw']; exact hij))⟩
              · push Not at hex
                obtain ⟨u, hu⟩ := hmin'.isIndexedGallaiPartition.blockFiber_nonempty 0
                obtain ⟨v, hv⟩ := hmin'.isIndexedGallaiPartition.blockFiber_nonempty 1
                have hbu := mem_blockFiber.mp hu; have hbv := mem_blockFiber.mp hv
                have huv' : u ≠ v := fun h ↦
                  (by decide : (0 : Fin 2) ≠ 1) (hbu.symm.trans (h ▸ hbv))
                have huv : emb u ≠ emb v := fun h ↦ huv' (Subtype.ext h)
                let T' := (blockFiber block' 0).erase u ∪ (blockFiber block' 1).erase v
                let S : Finset (Fin 7) := T'.map emb
                have hdisj : Disjoint ((blockFiber block' 0).erase u)
                    ((blockFiber block' 1).erase v) :=
                  (disjoint_blockFiber block' (by decide)).mono
                    (Finset.erase_subset _ _) (Finset.erase_subset _ _)
                have hS : 4 ≤ S.card := by
                  rw [Finset.card_map, Finset.card_union_of_disjoint hdisj,
                    Finset.card_erase_of_mem hu, Finset.card_erase_of_mem hv, hk0, hk1]
                refine exists_copy_bookGraph_usesAtMostColors_two_of_finset huv hS
                  (c₁ := c_B) (c₂ := c₃)
                  (Or.inl ((topPullback_get_eq C emb huv (h' := huv')).trans
                    (isGallaiPartition_two_get_eq hmin'.isIndexedGallaiPartition huv'
                      (by rw [hbu, hbv]; decide)))) fun w hw ↦ ?_
                obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp hw
                rcases Finset.mem_union.mp hw' with hw0 | hw1
                · have hwu' := (Finset.mem_erase.mp hw0).1
                  have hbw' := mem_blockFiber.mp (Finset.mem_erase.mp hw0).2
                  have hvw' : v ≠ w' := fun h ↦
                    (by decide : (1 : Fin 2) ≠ 0) (hbv.symm.trans (h ▸ hbw'))
                  have hc3 : C'.get u w' hwu'.symm = c₃ :=
                    hc₃_uniq _ (hex 0 u w' hwu'.symm hbu hbw').1
                      (hex 0 u w' hwu'.symm hbu hbw').2
                  exact ⟨fun h ↦ hwu'.symm (Subtype.ext h), fun h ↦ hvw' (Subtype.ext h),
                    Or.inr ((topPullback_get_eq C emb _).trans hc3),
                    Or.inl ((topPullback_get_eq C emb _).trans
                      (isGallaiPartition_two_get_eq hmin'.isIndexedGallaiPartition hvw'
                        (by rw [hbv, hbw']; decide)))⟩
                · have hwv' := (Finset.mem_erase.mp hw1).1
                  have hbw' := mem_blockFiber.mp (Finset.mem_erase.mp hw1).2
                  have huw' : u ≠ w' := fun h ↦
                    (by decide : (0 : Fin 2) ≠ 1) (hbu.symm.trans (h ▸ hbw'))
                  have hc3 : C'.get v w' hwv'.symm = c₃ :=
                    hc₃_uniq _ (hex 1 v w' hwv'.symm hbv hbw').1
                      (hex 1 v w' hwv'.symm hbv hbw').2
                  exact ⟨fun h ↦ huw' (Subtype.ext h), fun h ↦ hwv'.symm (Subtype.ext h),
                    Or.inl ((topPullback_get_eq C emb _).trans
                      (isGallaiPartition_two_get_eq hmin'.isIndexedGallaiPartition huw'
                        (by rw [hbu, hbw']; decide))),
                    Or.inr ((topPullback_get_eq C emb _).trans hc3)⟩
        · obtain ⟨i₁, i₂, i₃, i₄, hdisj, hk43, hk32, hk21, hsum'⟩ := sort_four_blocks block'
          rw [hcard6] at hsum'
          have hpos4 : 1 ≤ (blockFiber block' i₄).card :=
            Finset.card_pos.mpr (hmin'.isIndexedGallaiPartition.blockFiber_nonempty i₄)
          by_cases hc_in : c_star = d₀ ∨ c_star = d₁
          · obtain ⟨y, hy⟩ := hmin'.isIndexedGallaiPartition.blockFiber_nonempty i₄
            have hby := mem_blockFiber.mp hy
            let T' := blockFiber block' i₁ ∪ blockFiber block' i₂ ∪ blockFiber block' i₃
            have hS : 4 ≤ (T'.map emb).card := by
              rw [Finset.card_map, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
                ⟨disjoint_blockFiber block' hdisj.2.1, disjoint_blockFiber block' hdisj.2.2.2.1⟩),
                Finset.card_union_of_disjoint (disjoint_blockFiber block' hdisj.1)]
              omega
            refine exists_copy_bookGraph_usesAtMostColors_two_of_finset y.2.symm hS
              (c₁ := d₀) (c₂ := d₁) (by rw [hx y.1 y.2.symm]; exact hc_in) fun w hw ↦ ?_
            obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp hw
            have hwi4 : block' w' ≠ i₄ := by
              rcases Finset.mem_union.mp hw' with h12 | h3
              · rcases Finset.mem_union.mp h12 with h1 | h2
                · rw [mem_blockFiber.mp h1]; exact hdisj.2.2.1
                · rw [mem_blockFiber.mp h2]; exact hdisj.2.2.2.2.1
              · rw [mem_blockFiber.mp h3]; exact hdisj.2.2.2.2.2
            have hyw : y.1 ≠ emb w' := fun h ↦ hwi4 (by rw [← Subtype.ext h, hby])
            have hyw' : y ≠ w' := fun h ↦ hyw (congrArg Subtype.val h)
            have hcol : C'.get y w' hyw' = d₀ ∨ C'.get y w' hyw' = d₁ := by
              rw [hmin'.isIndexedGallaiPartition.get_eq _ (by rw [hby]; exact hwi4.symm)]
              split_ifs <;> simp
            exact ⟨w'.2.symm, hyw, by dsimp [emb]; rw [hx w'.1 w'.2.symm]; exact hc_in,
              hcol.imp (fun h ↦ (topPullback_get_eq C emb hyw (h' := hyw')).trans h)
                (fun h ↦ (topPullback_get_eq C emb hyw (h' := hyw')).trans h)⟩
          · exact copy_pullback_usesAtMostColors emb (book_of_two_blocks_sum_four (n := 4)
              hmin'.isIndexedGallaiPartition hdisj (by omega))
        · refine book_of_gt_on_compl_singleton hmin'.isIndexedGallaiPartition ?_
          have : 2 * (7 - 1) < 5 * (7 - 1 - 4 + 1) := by decide
          exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ hk'5)
    · refine exists_copy_bookGraph_usesAtMostColors_two_of_gt C hmin.isIndexedGallaiPartition ?_
      have : 2 * 7 < 4 * (7 - 4 + 1) := by decide
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ hk4)
  · simpa using general_lower_bound_weakenedGallaiRamseyNumber_bookGraph 3 4 (by decide) (by decide)

private def fig9Color (u v : Fin 7) : Fin 4 :=
  if u = 0 ∨ v = 0 then 3
  else if (u.1 ≤ 3 ∧ 4 ≤ v.1) ∨ (v.1 ≤ 3 ∧ 4 ≤ u.1) then 0
  else if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
          (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨
          (u = 4 ∧ v = 6) ∨ (u = 6 ∧ v = 4) then 2
  else 1

private def fig9Labeling : TopEdgeLabeling (Fin 7) (Fin 4) :=
  EdgeLabeling.mk (fun u v _ ↦ fig9Color u v) (fun u v _ ↦ by revert u v; decide)

private lemma fig9Labeling_get {u v : Fin 7} (huv : u ≠ v) :
    fig9Labeling.get u v huv = fig9Color u v := rfl

private lemma fig9Labeling_isGallaiColoring : fig9Labeling.IsGallaiColoring := by
  rw [TopEdgeLabeling.isGallaiColoring_iff]
  intro x y z hxy hyz hzx
  change fig9Color x y = fig9Color y z ∨ fig9Color y z = fig9Color z x ∨
    fig9Color z x = fig9Color x y
  revert x y z hxy hyz hzx; decide

private lemma fig9Labeling_avoid_book_four :
    ∀ f : Copy (bookGraph 4) (⊤ : SimpleGraph (Fin 7)), ¬ fig9Labeling.UsesAtMostColors f 2 := by
  intro f hf
  have hex : ∃ f : Copy (bookGraph 4) (⊤ : SimpleGraph (Fin 7)),
      fig9Labeling.UsesAtMostColors f 2 := ⟨f, hf⟩
  rw [exists_copy_bookGraph_usesAtMostColors_two_iff] at hex
  obtain ⟨u, v, huv, c₁, c₂, hc, hcard⟩ := hex
  have hdec : ∀ (a b : Fin 7) (hab : a ≠ b) (d₁ d₂ : Fin 4),
      (fig9Color a b = d₁ ∨ fig9Color a b = d₂) →
      (Finset.univ.filter fun w : Fin 7 ↦
        a ≠ w ∧ b ≠ w ∧ (fig9Color a w = d₁ ∨ fig9Color a w = d₂) ∧
          (fig9Color b w = d₁ ∨ fig9Color b w = d₂)).card < 4 := by decide
  have hc' : fig9Color u v = c₁ ∨ fig9Color u v = c₂ := hc
  have hfilt : (Finset.univ.filter fun w : Fin 7 ↦
      if huw : u ≠ w then if hvw : v ≠ w then
        (fig9Labeling.get u w huw = c₁ ∨ fig9Labeling.get u w huw = c₂) ∧
          (fig9Labeling.get v w hvw = c₁ ∨ fig9Labeling.get v w hvw = c₂)
      else False else False) =
      Finset.univ.filter fun w : Fin 7 ↦
        u ≠ w ∧ v ≠ w ∧ (fig9Color u w = c₁ ∨ fig9Color u w = c₂) ∧
          (fig9Color v w = c₁ ∨ fig9Color v w = c₂) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases huw : u ≠ w <;> by_cases hvw : v ≠ w <;> simp [huw, hvw, fig9Labeling_get]
  rw [hfilt] at hcard
  exact absurd hcard (hdec u v huv c₁ c₂ hc').not_ge

/-- **Theorem `grB4`**: `gr^t_2(B_4) = 7` for `t = 3`, and `gr^t_2(B_4) = 8` for all `t ≥ 4`. -/
theorem weakenedGallaiRamseyNumber_bookGraph_four (t : ℕ) (ht : 3 ≤ t) :
    weakenedGallaiRamseyNumber t 2 (bookGraph 4) = if t = 3 then 7 else 8 := by
  by_cases ht3 : t = 3
  · subst ht3; simp [weakenedGallaiRamseyNumber_three_two_bookGraph_four]
  · simp only [ht3, ↓reduceIte]
    apply le_antisymm
    · exact weakenedGallaiRamseyNumber_bookGraph_upper_of_even (t := t) (n := 4) (by decide)
    · refine le_trans ?_
        (weakenedGallaiRamseyNumber_mono_palette (by decide : 1 ≤ 2) (by omega : 4 ≤ t)
          (bookGraph 4))
      have hlt := lt_weakenedGallaiRamseyNumber_of_avoid (by decide : 1 ≤ 2)
        fig9Labeling fig9Labeling_isGallaiColoring fig9Labeling_avoid_book_four
      exact hlt

end Papers.arxiv_2608_12673
