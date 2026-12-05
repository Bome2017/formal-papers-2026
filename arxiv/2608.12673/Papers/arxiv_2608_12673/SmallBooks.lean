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
import PaperLib.Combinatorics.Ramsey.StarClique
import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
import Papers.arxiv_2608_12673.StructuralBounds
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith

/-!
# Section 4 (Part 1): Weakened Gallai–Ramsey Numbers for `B_5` through `B_8`

Formalizes the first half of Section 4 (`lines 392–562`) of *Weakened Gallai-Ramsey Numbers for
Books* (`arXiv:2608.12673`), establishing `gr^3_2(B_n)` for `n ∈ {5, 6, 7, 8}`.

## Main declarations

Inside `namespace Papers.arxiv_2608_12673`:
- `weakenedGallaiRamseyNumber_bookGraph_five`: `weakenedGallaiRamseyNumber 3 2 (bookGraph 5) = 9`.
- `weakenedGallaiRamseyNumber_bookGraph_six`:
  `weakenedGallaiRamseyNumber 3 2 (bookGraph 6) = 11`.
- `weakenedGallaiRamseyNumber_bookGraph_seven`: `weakenedGallaiRamseyNumber 3 2 (bookGraph 7) = 12`.
- `weakenedGallaiRamseyNumber_bookGraph_eight`: `weakenedGallaiRamseyNumber 3 2 (bookGraph 8) = 13`.

## Source correspondence & errata

Corresponds to Section 4 (`lines 392–562`), Figure `GY1.2` (`fig14.pdf`, `fig15.pdf`), and
Figure `LowerB8` (`fig11.pdf`) of `arXiv:2608.12673`
(`Weakened_Gallai-Ramsey_Numbers_for_Books_-_arXiv.tex`). In the proof of `B_5` (`line 407`),
the source printed `2 * 10 / (10 - 6 + 1) < 4` instead of `2 * 8 / (8 - 5 + 1) = 4`, omitting the
`4`-block subcase on `X_1`; here the `|V(\mathcal{B}')| = 4` case on `8` vertices is proved
directly. Errata: see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2608_12673

open SimpleGraph

private lemma fin_two_eq_of_ne_right {a b c : Fin 2} (hab : a ≠ b) (hcb : c ≠ b) : a = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

private lemma third_fin_three {a b : Fin 3} (hab : a ≠ b) :
    ∃ c : Fin 3, c ≠ a ∧ c ≠ b ∧ ∀ x : Fin 3, x ≠ a → x ≠ b → x = c := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide

private lemma other_two_fin_three (a : Fin 3) :
    ∃ b c : Fin 3, b ≠ a ∧ c ≠ a ∧ b ≠ c ∧ ∀ x : Fin 3, x = a ∨ x = b ∨ x = c := by
  fin_cases a <;> decide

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

private lemma isGallaiPartition_get_mem {V κ : Type*} {C : TopEdgeLabeling V κ} {k : ℕ}
    {block : V → Fin k} {c₀ c₁ : κ} {B : TopEdgeLabeling (Fin k) (Fin 2)}
    (hP : C.IsIndexedGallaiPartition block c₀ c₁ B) {u v : V} (h : u ≠ v)
    (hb : block u ≠ block v) :
    C.get u v h = c₀ ∨ C.get u v h = c₁ := by rw [hP.get_eq h hb]; split_ifs <;> simp

private lemma sort_two_blocks {V : Type*} [Fintype V] (block : V → Fin 2) :
    ∃ i₁ i₂ : Fin 2, i₁ ≠ i₂ ∧ (blockFiber block i₂).card ≤ (blockFiber block i₁).card ∧
      (blockFiber block i₁).card + (blockFiber block i₂).card = Fintype.card V := by
  have hsum := sum_card_blockFiber_eq block
  rw [Fin.sum_univ_two] at hsum
  by_cases h : (blockFiber block 1).card ≤ (blockFiber block 0).card
  · exact ⟨0, 1, by decide, h, hsum⟩
  · exact ⟨1, 0, by decide, by omega, by omega⟩

private lemma sort_four_blocks {V : Type*} [Fintype V] (block : V → Fin 4) :
    ∃ i₁ i₂ i₃ i₄ : Fin 4,
      (i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₁ ≠ i₄ ∧ i₂ ≠ i₃ ∧ i₂ ≠ i₄ ∧ i₃ ≠ i₄) ∧
      (blockFiber block i₄).card ≤ (blockFiber block i₃).card ∧
      (blockFiber block i₃).card ≤ (blockFiber block i₂).card ∧
      (blockFiber block i₂).card ≤ (blockFiber block i₁).card ∧
      (blockFiber block i₁).card + (blockFiber block i₂).card +
        (blockFiber block i₃).card + (blockFiber block i₄).card = Fintype.card V ∧
      (∀ q : Fin 4, q = i₁ ∨ q = i₂ ∨ q = i₃ ∨ q = i₄) := by
  let τ := Tuple.sort (fun i : Fin 4 ↦ (blockFiber block i).card)
  have hmono := Tuple.monotone_sort (fun i : Fin 4 ↦ (blockFiber block i).card)
  refine ⟨τ 3, τ 2, τ 1, τ 0,
    ⟨τ.injective.ne (by decide), τ.injective.ne (by decide), τ.injective.ne (by decide),
     τ.injective.ne (by decide), τ.injective.ne (by decide), τ.injective.ne (by decide)⟩,
    hmono (by decide : (0 : Fin 4) ≤ 1), hmono (by decide : (1 : Fin 4) ≤ 2),
    hmono (by decide : (2 : Fin 4) ≤ 3), ?_, fun q ↦ ?_⟩
  · have h4 : (∑ a : Fin 4, (blockFiber block (τ a)).card) =
        (blockFiber block (τ 0)).card + (blockFiber block (τ 1)).card +
          (blockFiber block (τ 2)).card + (blockFiber block (τ 3)).card := by
      simp [Fin.sum_univ_four, add_assoc]
    have hperm := Equiv.sum_comp τ (fun i ↦ (blockFiber block i).card)
    have htot := sum_card_blockFiber_eq block
    linarith
  · obtain ⟨r, hr⟩ : ∃ r : Fin 4, τ r = q := ⟨τ.symm q, τ.apply_symm_apply q⟩
    rw [← hr]; fin_cases r
    exacts [Or.inr (Or.inr (Or.inr rfl)), Or.inr (Or.inr (Or.inl rfl)),
      Or.inr (Or.inl rfl), Or.inl rfl]

private lemma exists_uniform_pair_fin_three {k : ℕ} (B : TopEdgeLabeling (Fin k) (Fin 2))
    (i j r : Fin k) (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r) :
    ∃ (a b₁ b₂ : Fin k) (hab₁ : a ≠ b₁) (hab₂ : a ≠ b₂) (_ : b₁ ≠ b₂) (d : Fin 2),
      (a = i ∨ a = j ∨ a = r) ∧ (b₁ = i ∨ b₁ = j ∨ b₁ = r) ∧ (b₂ = i ∨ b₂ = j ∨ b₂ = r) ∧
      B.get a b₁ hab₁ = d ∧ B.get a b₂ hab₂ = d := by
  by_cases h1 : B.get i j hij = B.get i r hir
  · exact ⟨i, j, r, hij, hir, hjr, B.get i j hij, Or.inl rfl,
      Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), rfl, h1.symm⟩
  by_cases h2 : B.get j i hij.symm = B.get j r hjr
  · exact ⟨j, i, r, hij.symm, hjr, hir, B.get j i hij.symm, Or.inr (Or.inl rfl),
      Or.inl rfl, Or.inr (Or.inr rfl), rfl, h2.symm⟩
  have h1' : B.get r i hir.symm ≠ B.get i j hij := by
    rw [EdgeLabeling.get_comm i r hir.symm]; exact Ne.symm h1
  have h2' : B.get r j hjr.symm ≠ B.get i j hij := by
    rw [EdgeLabeling.get_comm j r hjr.symm, ← EdgeLabeling.get_comm i j hij.symm]
    exact Ne.symm h2
  have heq : B.get r i hir.symm = B.get r j hjr.symm := fin_two_eq_of_ne_right h1' h2'
  exact ⟨r, i, j, hir.symm, hjr.symm, hij, B.get r i hir.symm,
    Or.inr (Or.inr rfl), Or.inl rfl, Or.inr (Or.inl rfl), rfl, heq.symm⟩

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
  refine exists_copy_bookGraph_usesAtMostColors_two_of_finset huv (hS ▸ hn)
    (isGallaiPartition_get_mem hP huv (by rw [hbu, hbv]; exact hi34)) fun w hw ↦ ?_
  have hbw : block w = i₁ ∨ block w = i₂ := (Finset.mem_union.mp hw).elim
    (fun h ↦ Or.inl (mem_blockFiber.mp h)) (fun h ↦ Or.inr (mem_blockFiber.mp h))
  have hw3 : block w ≠ i₃ := hbw.elim (fun h ↦ h ▸ hi13) (fun h ↦ h ▸ hi23)
  have hw4 : block w ≠ i₄ := hbw.elim (fun h ↦ h ▸ hi14) (fun h ↦ h ▸ hi24)
  have huw : u ≠ w := fun h ↦ hw3 (h ▸ hbu); have hvw : v ≠ w := fun h ↦ hw4 (h ▸ hbv)
  exact ⟨huw, hvw, isGallaiPartition_get_mem hP huw (by rw [hbu]; exact hw3.symm),
    isGallaiPartition_get_mem hP hvw (by rw [hbv]; exact hw4.symm)⟩

private lemma book_of_internal_edge_four {V κ : Type*} [Fintype V] {C : TopEdgeLabeling V κ}
    {block : V → Fin 4} {c₀ c₁ : κ} {B : TopEdgeLabeling (Fin 4) (Fin 2)}
    (hP : C.IsIndexedGallaiPartition block c₀ c₁ B) {i : Fin 4} {u v : V} (huv : u ≠ v)
    (hbu : block u = i) (hbv : block v = i) (hcuv : C.get u v huv = c₀ ∨ C.get u v huv = c₁)
    {n : ℕ} (hn : n ≤ Fintype.card V - (blockFiber block i).card) :
    ∃ f : Copy (bookGraph n) (⊤ : SimpleGraph V), C.UsesAtMostColors f 2 := by
  classical
  let S : Finset V := Finset.univ \ blockFiber block i
  have hS : n ≤ S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; exact hn
  refine exists_copy_bookGraph_usesAtMostColors_two_of_finset huv hS hcuv fun w hw ↦ ?_
  have hbw : block w ≠ i := fun h ↦ (Finset.mem_sdiff.mp hw).2 (mem_blockFiber.mpr h)
  have huw : u ≠ w := fun h ↦ hbw (h ▸ hbu); have hvw : v ≠ w := fun h ↦ hbw (h ▸ hbv)
  exact ⟨huw, hvw, isGallaiPartition_get_mem hP huw (by rw [hbu]; exact hbw.symm),
    isGallaiPartition_get_mem hP hvw (by rw [hbv]; exact hbw.symm)⟩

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

private lemma book_of_star_four_same_color {m n : ℕ} {C : TopEdgeLabeling (Fin m) (Fin 3)}
    {x : Fin m} {c_star : Fin 3} (hx : ∀ (y : Fin m) (hy : x ≠ y), C.get x y hy = c_star)
    {block' : {v : Fin m // v ≠ x} → Fin 4} {d₀ d₁ : Fin 3}
    {B' : TopEdgeLabeling (Fin 4) (Fin 2)}
    (hP' : (C.pullback ⟨Subtype.val, Subtype.val_injective⟩).IsIndexedGallaiPartition
      block' d₀ d₁ B')
    {i₁ i₂ i₃ i₄ : Fin 4} (hdisj : i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₁ ≠ i₄ ∧ i₂ ≠ i₃ ∧ i₂ ≠ i₄ ∧ i₃ ≠ i₄)
    (hc_in : c_star = d₀ ∨ c_star = d₁)
    (hn : n ≤ (blockFiber block' i₁).card + (blockFiber block' i₂).card +
      (blockFiber block' i₃).card) :
    ∃ f : Copy (bookGraph n) (⊤ : SimpleGraph (Fin m)), C.UsesAtMostColors f 2 := by
  let emb : {v : Fin m // v ≠ x} ↪ Fin m := ⟨Subtype.val, Subtype.val_injective⟩
  obtain ⟨y, hy⟩ := hP'.blockFiber_nonempty i₄
  have hby := mem_blockFiber.mp hy
  let T' := blockFiber block' i₁ ∪ blockFiber block' i₂ ∪ blockFiber block' i₃
  have hS : n ≤ (T'.map emb).card := by
    rw [Finset.card_map, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨disjoint_blockFiber block' hdisj.2.1, disjoint_blockFiber block' hdisj.2.2.2.1⟩),
      Finset.card_union_of_disjoint (disjoint_blockFiber block' hdisj.1)]
    exact hn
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
  have hcol : (TopEdgeLabeling.pullback C emb).get y w' hyw' = d₀ ∨
      (TopEdgeLabeling.pullback C emb).get y w' hyw' = d₁ :=
    isGallaiPartition_get_mem hP' _ (by rw [hby]; exact hwi4.symm)
  exact ⟨w'.2.symm, hyw, by dsimp [emb]; rw [hx w'.1 w'.2.symm]; exact hc_in,
    hcol.imp (fun h ↦ (topPullback_get_eq C emb hyw (h' := hyw')).trans h)
      (fun h ↦ (topPullback_get_eq C emb hyw (h' := hyw')).trans h)⟩

private lemma book_of_ramsey_one_one_block {V : Type*} [Fintype V]
    {C : TopEdgeLabeling V (Fin 3)} {block : V → Fin 2} {c₀ c₁ : Fin 3}
    {B : TopEdgeLabeling (Fin 2) (Fin 2)} (hP : C.IsIndexedGallaiPartition block c₀ c₁ B)
    {i j : Fin 2} (hij : i ≠ j) {n : ℕ} (hn : 1 ≤ n)
    (hi : n - 1 ≤ (blockFiber block i).card) (hj : 6 ≤ (blockFiber block j).card) :
    ∃ f : Copy (bookGraph n) (⊤ : SimpleGraph V), C.UsesAtMostColors f 2 := by
  classical
  let c_B : Fin 3 := if B.get 0 1 (by decide) = 0 then c₀ else c₁
  obtain ⟨d₁, d₂, _, _, _, hd_all⟩ := other_two_fin_three c_B
  let eFin : Fin (blockFiber block j).card ≃ {v : V // v ∈ blockFiber block j} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let emb6 : Fin 6 ↪ V :=
    (Fin.castLEEmb hj).trans (eFin.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩)
  have hemb6_mem : ∀ a : Fin 6, emb6 a ∈ blockFiber block j := fun a ↦ (eFin (Fin.castLE hj a)).2
  let C6 : TopEdgeLabeling (Fin 6) (Fin 2) := EdgeLabeling.mk
    (fun a b hab ↦
      if C.get (emb6 a) (emb6 b) (emb6.injective.ne hab) = c_B ∨
         C.get (emb6 a) (emb6 b) (emb6.injective.ne hab) = d₁ then 0 else 1)
    (fun a b hab ↦ by
      have hcomm : C.get (emb6 a) (emb6 b) (emb6.injective.ne hab) =
          C.get (emb6 b) (emb6 a) (emb6.injective.ne hab.symm) :=
        EdgeLabeling.get_comm (emb6 b) (emb6 a) (emb6.injective.ne hab)
      simp only [hcomm])
  have hram : (⊤ : SimpleGraph (Fin 6)).IsEdgeRamsey₂ (bookGraph 1) (bookGraph 1) := by
    rw [← edgeRamseyNumber₂_bookGraph_one_one]
    exact isEdgeRamsey₂_top_edgeRamseyNumber₂ (bookGraph 1) (bookGraph 1)
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hi
  have extend_with_color : ∀ (c₂ : Fin 3) (g : Copy (bookGraph 1) (⊤ : SimpleGraph (Fin 6))),
      (∀ u v : Fin 2 ⊕ Fin 1, ∀ huv : (bookGraph 1).Adj u v,
        C.get (emb6 (g u)) (emb6 (g v)) (emb6.injective.ne (g.toHom.map_adj huv)) = c_B ∨
        C.get (emb6 (g u)) (emb6 (g v)) (emb6.injective.ne (g.toHom.map_adj huv)) = c₂) →
      ∃ f : Copy (bookGraph n) (⊤ : SimpleGraph V), C.UsesAtMostColors f 2 := by
    intro c₂ g hg
    have hbg : ∀ x : Fin 2 ⊕ Fin 1, block ((copyCompEmb emb6 g) x) = j :=
      fun x ↦ mem_blockFiber.mp (hemb6_mem (g x))
    have hdisj : ∀ w ∈ S, ∀ x : Fin 2 ⊕ Fin 1, (copyCompEmb emb6 g) x ≠ w := by
      intro w hw x heq
      have hbw := mem_blockFiber.mp (hSsub hw)
      exact hij (hbw.symm.trans (heq ▸ hbg x))
    have hScol : ∀ w ∈ S, ∃ (h0 : (copyCompEmb emb6 g) (.inl 0) ≠ w)
        (h1 : (copyCompEmb emb6 g) (.inl 1) ≠ w),
        (C.get ((copyCompEmb emb6 g) (.inl 0)) w h0 = c_B ∨
          C.get ((copyCompEmb emb6 g) (.inl 0)) w h0 = c₂) ∧
        (C.get ((copyCompEmb emb6 g) (.inl 1)) w h1 = c_B ∨
          C.get ((copyCompEmb emb6 g) (.inl 1)) w h1 = c₂) := by
      intro w hw
      have hbw := mem_blockFiber.mp (hSsub hw)
      have h0 : (copyCompEmb emb6 g) (.inl 0) ≠ w :=
        fun h ↦ hij (hbw.symm.trans (h ▸ hbg (.inl 0)))
      have h1 : (copyCompEmb emb6 g) (.inl 1) ≠ w :=
        fun h ↦ hij (hbw.symm.trans (h ▸ hbg (.inl 1)))
      refine ⟨h0, h1,
        Or.inl (isGallaiPartition_two_get_eq hP h0 (by rw [hbg (.inl 0), hbw]; exact hij.symm)),
        Or.inl (isGallaiPartition_two_get_eq hP h1 (by rw [hbg (.inl 1), hbw]; exact hij.symm))⟩
    obtain ⟨f, hf⟩ := exists_copy_bookGraph_usesAtMostColors_two_extend (copyCompEmb emb6 g)
      (fun u v huv ↦ hg u v huv) hdisj hScol
    have hcast : ∀ m, m = n → ∀ f' : Copy (bookGraph m) (⊤ : SimpleGraph V),
        C.UsesAtMostColors f' 2 →
        ∃ f'' : Copy (bookGraph n) (⊤ : SimpleGraph V), C.UsesAtMostColors f'' 2 := by
      rintro m rfl f' hf'; exact ⟨f', hf'⟩
    exact hcast (1 + S.card) (by rw [hScard]; omega) f hf
  rcases isEdgeRamsey₂_iff.mp hram C6 with h0 | h1
  · obtain ⟨g⟩ := (h0 : Nonempty ((bookGraph 1).Copy (C6.labelGraph 0)))
    refine extend_with_color d₁ ((Copy.ofLE _ _ le_top).comp g) fun u v huv ↦ ?_
    obtain ⟨_, hc⟩ := (TopEdgeLabeling.labelGraph_adj (g u) (g v)).mp (g.toHom.map_adj huv)
    change (if _ = c_B ∨ _ = d₁ then (0 : Fin 2) else 1) = 0 at hc
    split_ifs at hc with h
    · exact h
    · exact False.elim (by omega)
  · obtain ⟨g⟩ := (h1 : Nonempty ((bookGraph 1).Copy (C6.labelGraph 1)))
    refine extend_with_color d₂ ((Copy.ofLE _ _ le_top).comp g) fun u v huv ↦ ?_
    obtain ⟨_, hc⟩ := (TopEdgeLabeling.labelGraph_adj (g u) (g v)).mp (g.toHom.map_adj huv)
    change (if _ = c_B ∨ _ = d₁ then (0 : Fin 2) else 1) = 1 at hc
    split_ifs at hc with h
    · exact False.elim (by omega)
    · push Not at h
      rcases hd_all (C.get (emb6 (g u)) (emb6 (g v)) _) with ha | hb | hc2
      · exact False.elim (h.1 ha)
      · exact False.elim (h.2 hb)
      · exact Or.inr hc2

private lemma star_two_block_same_color {m n : ℕ} {C : TopEdgeLabeling (Fin m) (Fin 3)}
    {x : Fin m} {c_star : Fin 3} (hx : ∀ (y : Fin m) (hy : x ≠ y), C.get x y hy = c_star)
    {block' : {v : Fin m // v ≠ x} → Fin 2} {d₀ d₁ : Fin 3}
    {B' : TopEdgeLabeling (Fin 2) (Fin 2)}
    (hP' : (C.pullback ⟨Subtype.val, Subtype.val_injective⟩).IsIndexedGallaiPartition
      block' d₀ d₁ B')
    {i₁ i₂ : Fin 2} (hi12 : i₁ ≠ i₂)
    (hsame : c_star = if B'.get 0 1 (by decide) = 0 then d₀ else d₁)
    (hl2 : 4 ≤ (blockFiber block' i₂).card) (hn : n ≤ (blockFiber block' i₁).card + 2) :
    ∃ f : Copy (bookGraph n) (⊤ : SimpleGraph (Fin m)), C.UsesAtMostColors f 2 := by
  classical
  let emb : {v : Fin m // v ≠ x} ↪ Fin m := ⟨Subtype.val, Subtype.val_injective⟩
  let C' := TopEdgeLabeling.pullback C emb
  let c_B : Fin 3 := if B'.get 0 1 (by decide) = 0 then d₀ else d₁
  obtain ⟨c₂, c₃, _, _, _, hc_all⟩ := other_two_fin_three c_B
  obtain ⟨y, hy⟩ := hP'.blockFiber_nonempty i₂
  have hby := mem_blockFiber.mp hy
  let E : Finset {v : Fin m // v ≠ x} := (blockFiber block' i₂).erase y
  have hE : 3 ≤ E.card := by rw [Finset.card_erase_of_mem hy]; omega
  let P₂ : Finset {v : Fin m // v ≠ x} :=
    E.filter (fun w ↦ if h : y ≠ w then C'.get y w h = c₂ else False)
  let P₃ : Finset {v : Fin m // v ≠ x} :=
    E.filter (fun w ↦ ¬ (if h : y ≠ w then C'.get y w h = c₂ else False))
  have hPsum := Finset.card_filter_add_card_filter_not (s := E)
    (p := fun w ↦ if h : y ≠ w then C'.get y w h = c₂ else False)
  change P₂.card + P₃.card = E.card at hPsum
  have build_of_subset : ∀ (P : Finset {v : Fin m // v ≠ x}) (c_p : Fin 3),
      P ⊆ E → 2 ≤ P.card →
      (∀ w ∈ P, ∀ h : y ≠ w, C'.get y w h = c_B ∨ C'.get y w h = c_p) →
      ∃ f : Copy (bookGraph n) (⊤ : SimpleGraph (Fin m)), C.UsesAtMostColors f 2 := by
    intro P c_p hPE hP2 hPcol
    have hdisj : Disjoint (blockFiber block' i₁) P :=
      (disjoint_blockFiber block' hi12).mono_right (hPE.trans (Finset.erase_subset _ _))
    let S : Finset (Fin m) := (blockFiber block' i₁ ∪ P).map emb
    have hS : n ≤ S.card := by
      rw [Finset.card_map, Finset.card_union_of_disjoint hdisj]; omega
    refine exists_copy_bookGraph_usesAtMostColors_two_of_finset y.2.symm hS
      (c₁ := c_B) (c₂ := c_p) (Or.inl ((hx y.1 y.2.symm).trans hsame)) fun w hw ↦ ?_
    obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp hw
    rcases Finset.mem_union.mp hw' with hw1 | hwP
    · have hbw' := mem_blockFiber.mp hw1
      have hyw' : y ≠ w' := fun h ↦ hi12 (hbw'.symm.trans (h ▸ hby))
      have hyw : y.1 ≠ emb w' := fun h ↦ hyw' (Subtype.ext h)
      exact ⟨w'.2.symm, hyw, Or.inl ((hx w'.1 w'.2.symm).trans hsame),
        Or.inl ((topPullback_get_eq C emb hyw (h' := hyw')).trans
          (isGallaiPartition_two_get_eq hP' hyw' (by rw [hby, hbw']; exact hi12.symm)))⟩
    · have hyw' : y ≠ w' := (Finset.mem_erase.mp (hPE hwP)).1.symm
      have hyw : y.1 ≠ emb w' := fun h ↦ hyw' (Subtype.ext h)
      have hcol := hPcol w' hwP hyw'
      exact ⟨w'.2.symm, hyw, Or.inl ((hx w'.1 w'.2.symm).trans hsame),
        hcol.imp (fun h ↦ (topPullback_get_eq C emb hyw (h' := hyw')).trans h)
          (fun h ↦ (topPullback_get_eq C emb hyw (h' := hyw')).trans h)⟩
  by_cases h2 : 2 ≤ P₂.card
  · refine build_of_subset P₂ c₂ (Finset.filter_subset _ _) h2 fun w hw hyw' ↦ ?_
    have hfilt := (Finset.mem_filter.mp hw).2
    split_ifs at hfilt
    exact Or.inr hfilt
  · refine build_of_subset P₃ c₃ (Finset.filter_subset _ _) (by omega) fun w hw hyw' ↦ ?_
    have hfilt := (Finset.mem_filter.mp hw).2
    split_ifs at hfilt
    rcases hc_all (C'.get y w hyw') with h0 | h1 | h2'
    · exact Or.inl h0
    · exact absurd h1 hfilt
    · exact Or.inr h2'

private lemma star_two_block_of_ge_sum {m n : ℕ} {C : TopEdgeLabeling (Fin m) (Fin 3)}
    {x : Fin m} {c_star : Fin 3} (hx : ∀ (y : Fin m) (hy : x ≠ y), C.get x y hy = c_star)
    {block' : {v : Fin m // v ≠ x} → Fin 2} {d₀ d₁ : Fin 3}
    {B' : TopEdgeLabeling (Fin 2) (Fin 2)}
    (hP' : (C.pullback ⟨Subtype.val, Subtype.val_injective⟩).IsIndexedGallaiPartition
      block' d₀ d₁ B')
    {i₁ i₂ : Fin 2} (hi12 : i₁ ≠ i₂)
    (hl1 : n ≤ (blockFiber block' i₁).card + 1) (hl2 : 4 ≤ (blockFiber block' i₂).card)
    (hsum : n ≤ (blockFiber block' i₁).card + ((blockFiber block' i₂).card - 2)) :
    ∃ f : Copy (bookGraph n) (⊤ : SimpleGraph (Fin m)), C.UsesAtMostColors f 2 := by
  let emb : {v : Fin m // v ≠ x} ↪ Fin m := ⟨Subtype.val, Subtype.val_injective⟩
  let C' := TopEdgeLabeling.pullback C emb
  let c_B : Fin 3 := if B'.get 0 1 (by decide) = 0 then d₀ else d₁
  by_cases hsame : c_star = c_B
  · exact star_two_block_same_color hx hP' hi12 hsame hl2 (by omega)
  obtain ⟨c₃, _, _, hc₃_uniq⟩ := third_fin_three hsame
  by_cases hex : ∃ (u v : {v : Fin m // v ≠ x}) (huv : u ≠ v),
      block' u = i₂ ∧ block' v = i₂ ∧ (C'.get u v huv = c_star ∨ C'.get u v huv = c_B)
  · obtain ⟨u, v, huv', hbu, hbv, hcuv⟩ := hex
    let S : Finset (Fin m) := insert x ((blockFiber block' i₁).map emb)
    have hx_nmem : x ∉ (blockFiber block' i₁).map emb := fun hm ↦ by
      obtain ⟨z, _, hz⟩ := Finset.mem_map.mp hm; exact z.2 hz
    have hS : n ≤ S.card := by
      rw [Finset.card_insert_of_notMem hx_nmem, Finset.card_map]; omega
    have huv : emb u ≠ emb v := fun h ↦ huv' (Subtype.ext h)
    refine exists_copy_bookGraph_usesAtMostColors_two_of_finset huv hS (c₁ := c_star) (c₂ := c_B)
      (hcuv.imp (fun h ↦ (topPullback_get_eq C emb huv (h' := huv')).trans h)
        (fun h ↦ (topPullback_get_eq C emb huv (h' := huv')).trans h)) fun w hw ↦ ?_
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact ⟨u.2, v.2, Or.inl (by rw [EdgeLabeling.get_comm]; exact hx u.1 u.2.symm),
        Or.inl (by rw [EdgeLabeling.get_comm]; exact hx v.1 v.2.symm)⟩
    · obtain ⟨w', hw'', rfl⟩ := Finset.mem_map.mp hw'
      have hbw' := mem_blockFiber.mp hw''
      have huw' : u ≠ w' := fun h ↦ hi12.symm (hbu.symm.trans (h ▸ hbw'))
      have hvw' : v ≠ w' := fun h ↦ hi12.symm (hbv.symm.trans (h ▸ hbw'))
      exact ⟨fun h ↦ huw' (Subtype.ext h), fun h ↦ hvw' (Subtype.ext h),
        Or.inr ((topPullback_get_eq C emb _ (h' := huw')).trans
          (isGallaiPartition_two_get_eq hP' huw' (by rw [hbu, hbw']; exact hi12.symm))),
        Or.inr ((topPullback_get_eq C emb _ (h' := hvw')).trans
          (isGallaiPartition_two_get_eq hP' hvw' (by rw [hbv, hbw']; exact hi12.symm)))⟩
  · push Not at hex
    obtain ⟨u, hu, v, hv, huv'⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (blockFiber block' i₂).card)
    have hbu := mem_blockFiber.mp hu; have hbv := mem_blockFiber.mp hv
    have huv : emb u ≠ emb v := fun h ↦ huv' (Subtype.ext h)
    let T' := ((blockFiber block' i₂).erase u).erase v ∪ blockFiber block' i₁
    have hdisj : Disjoint (((blockFiber block' i₂).erase u).erase v) (blockFiber block' i₁) :=
      (disjoint_blockFiber block' hi12.symm).mono_left
        ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    have hS : n ≤ (T'.map emb).card := by
      rw [Finset.card_map, Finset.card_union_of_disjoint hdisj,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv'.symm, hv⟩),
        Finset.card_erase_of_mem hu, Nat.sub_sub]
      omega
    have hc3_uv : C'.get u v huv' = c₃ :=
      hc₃_uniq _ (hex u v huv' hbu hbv).1 (hex u v huv' hbu hbv).2
    refine exists_copy_bookGraph_usesAtMostColors_two_of_finset huv hS (c₁ := c_B) (c₂ := c₃)
      (Or.inr ((topPullback_get_eq C emb huv (h' := huv')).trans hc3_uv)) fun w hw ↦ ?_
    obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp hw
    rcases Finset.mem_union.mp hw' with hw2 | hw1
    · have hvw' := (Finset.mem_erase.mp hw2).1
      have huw' := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw2)).1
      have hbw' := mem_blockFiber.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw2))
      exact ⟨fun h ↦ huw'.symm (Subtype.ext h), fun h ↦ hvw'.symm (Subtype.ext h),
        Or.inr ((topPullback_get_eq C emb _ (h' := huw'.symm)).trans
          (hc₃_uniq _ (hex u w' huw'.symm hbu hbw').1 (hex u w' huw'.symm hbu hbw').2)),
        Or.inr ((topPullback_get_eq C emb _ (h' := hvw'.symm)).trans
          (hc₃_uniq _ (hex v w' hvw'.symm hbv hbw').1 (hex v w' hvw'.symm hbv hbw').2))⟩
    · have hbw' := mem_blockFiber.mp hw1
      have huw' : u ≠ w' := fun h ↦ hi12.symm (hbu.symm.trans (h ▸ hbw'))
      have hvw' : v ≠ w' := fun h ↦ hi12.symm (hbv.symm.trans (h ▸ hbw'))
      exact ⟨fun h ↦ huw' (Subtype.ext h), fun h ↦ hvw' (Subtype.ext h),
        Or.inl ((topPullback_get_eq C emb _ (h' := huw')).trans
          (isGallaiPartition_two_get_eq hP' huw' (by rw [hbu, hbw']; exact hi12.symm))),
        Or.inl ((topPullback_get_eq C emb _ (h' := hvw')).trans
          (isGallaiPartition_two_get_eq hP' hvw' (by rw [hbv, hbw']; exact hi12.symm)))⟩

private lemma star_two_block_six_six {m : ℕ} {C : TopEdgeLabeling (Fin m) (Fin 3)}
    {x : Fin m} {c_star : Fin 3} (hx : ∀ (y : Fin m) (hy : x ≠ y), C.get x y hy = c_star)
    {block' : {v : Fin m // v ≠ x} → Fin 2} {d₀ d₁ : Fin 3}
    {B' : TopEdgeLabeling (Fin 2) (Fin 2)}
    (hP' : (C.pullback ⟨Subtype.val, Subtype.val_injective⟩).IsIndexedGallaiPartition
      block' d₀ d₁ B')
    (hk0 : (blockFiber block' 0).card = 6) (hk1 : (blockFiber block' 1).card = 6) :
    ∃ f : Copy (bookGraph 8) (⊤ : SimpleGraph (Fin m)), C.UsesAtMostColors f 2 := by
  classical
  let emb : {v : Fin m // v ≠ x} ↪ Fin m := ⟨Subtype.val, Subtype.val_injective⟩
  let C' := TopEdgeLabeling.pullback C emb
  let c_B : Fin 3 := if B'.get 0 1 (by decide) = 0 then d₀ else d₁
  by_cases hsame : c_star = c_B
  · exact star_two_block_same_color hx hP' (by decide : (0 : Fin 2) ≠ 1) hsame (by omega)
      (by omega)
  obtain ⟨c₃, _, _, hc₃_uniq⟩ := third_fin_three hsame
  let c3Nbrs (i : Fin 2) (u : {v : Fin m // v ≠ x}) : Finset {v : Fin m // v ≠ x} :=
    ((blockFiber block' i).erase u).filter
      (fun w ↦ if h : u ≠ w then C'.get u w h ≠ c_star ∧ C'.get u w h ≠ c_B else False)
  let otherNbrs (i : Fin 2) (u : {v : Fin m // v ≠ x}) : Finset {v : Fin m // v ≠ x} :=
    ((blockFiber block' i).erase u).filter
      (fun w ↦ ¬ (if h : u ≠ w then C'.get u w h ≠ c_star ∧ C'.get u w h ≠ c_B else False))
  have of_two_other : ∀ {i j : Fin 2} (hij : i ≠ j) {u : {v : Fin m // v ≠ x}}
      (hu : u ∈ blockFiber block' i) (hcardj : (blockFiber block' j).card = 6),
      2 ≤ (otherNbrs i u).card →
      ∃ f : Copy (bookGraph 8) (⊤ : SimpleGraph (Fin m)), C.UsesAtMostColors f 2 := by
    intro i j hij u hu hcardj htwo
    have hbu := mem_blockFiber.mp hu
    have hdisj : Disjoint (otherNbrs i u) (blockFiber block' j) :=
      (disjoint_blockFiber block' hij).mono_left
        ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))
    let S : Finset (Fin m) := (otherNbrs i u ∪ blockFiber block' j).map emb
    have hS : 8 ≤ S.card := by
      rw [Finset.card_map, Finset.card_union_of_disjoint hdisj, hcardj]; omega
    refine exists_copy_bookGraph_usesAtMostColors_two_of_finset u.2.symm hS
      (c₁ := c_star) (c₂ := c_B) (Or.inl (hx u.1 u.2.symm)) fun w hw ↦ ?_
    obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp hw
    rcases Finset.mem_union.mp hw' with hwO | hwJ
    · have hwE := Finset.mem_filter.mp hwO
      have huw' : u ≠ w' := (Finset.mem_erase.mp hwE.1).1.symm
      have hcol : C'.get u w' huw' = c_star ∨ C'.get u w' huw' = c_B := by
        have hnot := hwE.2
        split_ifs at hnot
        push Not at hnot
        by_cases hs : C'.get u w' huw' = c_star
        · exact Or.inl hs
        · exact Or.inr (hnot hs)
      have huw : u.1 ≠ emb w' := fun h ↦ huw' (Subtype.ext h)
      exact ⟨w'.2.symm, huw, Or.inl (hx w'.1 w'.2.symm),
        hcol.imp (fun h ↦ (topPullback_get_eq C emb huw (h' := huw')).trans h)
          (fun h ↦ (topPullback_get_eq C emb huw (h' := huw')).trans h)⟩
    · have hbw' := mem_blockFiber.mp hwJ
      have huw' : u ≠ w' := fun h ↦ hij (hbu.symm.trans (h ▸ hbw'))
      have huw : u.1 ≠ emb w' := fun h ↦ huw' (Subtype.ext h)
      exact ⟨w'.2.symm, huw, Or.inl (hx w'.1 w'.2.symm),
        Or.inr ((topPullback_get_eq C emb huw (h' := huw')).trans
          (isGallaiPartition_two_get_eq hP' huw' (by rw [hbu, hbw']; exact hij)))⟩
  by_cases hex0 : ∃ u ∈ blockFiber block' 0, 2 ≤ (otherNbrs 0 u).card
  · obtain ⟨u, hu, htwo⟩ := hex0; exact of_two_other (by decide) hu hk1 htwo
  by_cases hex1 : ∃ v ∈ blockFiber block' 1, 2 ≤ (otherNbrs 1 v).card
  · obtain ⟨v, hv, htwo⟩ := hex1; exact of_two_other (by decide) hv hk0 htwo
  push Not at hex0 hex1
  obtain ⟨u, hu⟩ := hP'.blockFiber_nonempty 0
  obtain ⟨v, hv⟩ := hP'.blockFiber_nonempty 1
  have hbu := mem_blockFiber.mp hu; have hbv := mem_blockFiber.mp hv
  have hsum0 := Finset.card_filter_add_card_filter_not (s := (blockFiber block' 0).erase u)
    (p := fun w ↦ if h : u ≠ w then C'.get u w h ≠ c_star ∧ C'.get u w h ≠ c_B else False)
  change (c3Nbrs 0 u).card + (otherNbrs 0 u).card = ((blockFiber block' 0).erase u).card at hsum0
  rw [Finset.card_erase_of_mem hu, hk0] at hsum0
  have hsum1 := Finset.card_filter_add_card_filter_not (s := (blockFiber block' 1).erase v)
    (p := fun w ↦ if h : v ≠ w then C'.get v w h ≠ c_star ∧ C'.get v w h ≠ c_B else False)
  change (c3Nbrs 1 v).card + (otherNbrs 1 v).card = ((blockFiber block' 1).erase v).card at hsum1
  rw [Finset.card_erase_of_mem hv, hk1] at hsum1
  have h40 : 4 ≤ (c3Nbrs 0 u).card := by have := hex0 u hu; omega
  have h41 : 4 ≤ (c3Nbrs 1 v).card := by have := hex1 v hv; omega
  have huv' : u ≠ v := fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (hbu.symm.trans (h ▸ hbv))
  have huv : emb u ≠ emb v := fun h ↦ huv' (Subtype.ext h)
  have hdisj : Disjoint (c3Nbrs 0 u) (c3Nbrs 1 v) :=
    (disjoint_blockFiber block' (by decide : (0 : Fin 2) ≠ 1)).mono
      ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))
      ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))
  let S : Finset (Fin m) := (c3Nbrs 0 u ∪ c3Nbrs 1 v).map emb
  have hS : 8 ≤ S.card := by
    rw [Finset.card_map, Finset.card_union_of_disjoint hdisj]; omega
  refine exists_copy_bookGraph_usesAtMostColors_two_of_finset huv hS (c₁ := c_B) (c₂ := c₃)
    (Or.inl ((topPullback_get_eq C emb huv (h' := huv')).trans
      (isGallaiPartition_two_get_eq hP' huv' (by rw [hbu, hbv]; decide)))) fun w hw ↦ ?_
  obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp hw
  rcases Finset.mem_union.mp hw' with hw0 | hw1
  · have hfilt := Finset.mem_filter.mp hw0
    have huw' : u ≠ w' := (Finset.mem_erase.mp hfilt.1).1.symm
    have hbw' := mem_blockFiber.mp (Finset.mem_of_mem_erase hfilt.1)
    have hvw' : v ≠ w' := fun h ↦ (by decide : (1 : Fin 2) ≠ 0) (hbv.symm.trans (h ▸ hbw'))
    have hneq := hfilt.2
    split_ifs at hneq
    exact ⟨fun h ↦ huw' (Subtype.ext h), fun h ↦ hvw' (Subtype.ext h),
      Or.inr ((topPullback_get_eq C emb _ (h' := huw')).trans (hc₃_uniq _ hneq.1 hneq.2)),
      Or.inl ((topPullback_get_eq C emb _ (h' := hvw')).trans
        (isGallaiPartition_two_get_eq hP' hvw' (by rw [hbv, hbw']; decide)))⟩
  · have hfilt := Finset.mem_filter.mp hw1
    have hvw' : v ≠ w' := (Finset.mem_erase.mp hfilt.1).1.symm
    have hbw' := mem_blockFiber.mp (Finset.mem_of_mem_erase hfilt.1)
    have huw' : u ≠ w' := fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (hbu.symm.trans (h ▸ hbw'))
    have hneq := hfilt.2
    split_ifs at hneq
    exact ⟨fun h ↦ huw' (Subtype.ext h), fun h ↦ hvw' (Subtype.ext h),
      Or.inl ((topPullback_get_eq C emb _ (h' := huw')).trans
        (isGallaiPartition_two_get_eq hP' huw' (by rw [hbu, hbw']; decide))),
      Or.inr ((topPullback_get_eq C emb _ (h' := hvw')).trans (hc₃_uniq _ hneq.1 hneq.2))⟩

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

private lemma two_block_star_of_card_one {m : ℕ} {C : TopEdgeLabeling (Fin m) (Fin 3)}
    {block : Fin m → Fin 2} {c₀ c₁ : Fin 3} {B : TopEdgeLabeling (Fin 2) (Fin 2)}
    (hP : C.IsIndexedGallaiPartition block c₀ c₁ B) {i₂ : Fin 2}
    (hk2 : (blockFiber block i₂).card = 1) :
    ∃ (x : Fin m) (c_star : Fin 3), ∀ (y : Fin m) (hy : x ≠ y), C.get x y hy = c_star := by
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hk2
  have hbx : block x = i₂ := mem_blockFiber.mp (hx_eq ▸ Finset.mem_singleton_self x)
  let c_star : Fin 3 := if B.get 0 1 (by decide) = 0 then c₀ else c₁
  refine ⟨x, c_star, fun y hy ↦ ?_⟩
  have hby : block y ≠ i₂ :=
    fun h ↦ hy (Finset.mem_singleton.mp (hx_eq ▸ mem_blockFiber.mpr h)).symm
  exact isGallaiPartition_two_get_eq hP hy (by rw [hbx]; exact hby.symm)

/-- **Theorem (`B_5`)**: `gr^3_2(B_5) = 9`. -/
theorem weakenedGallaiRamseyNumber_bookGraph_five :
    weakenedGallaiRamseyNumber 3 2 (bookGraph 5) = 9 := by
  apply le_antisymm
  · rw [weakenedGallaiRamseyNumber_le_iff (by decide : 1 ≤ 2), isWeakenedGallaiRamsey_top_iff]
    intro (C : TopEdgeLabeling (Fin 9) (Fin 3)) hC
    obtain ⟨k, block, c₀, c₁, B, hmin⟩ :=
      TopEdgeLabeling.IsGallaiColoring.exists_isMinimalIndexedGallaiPartition hC
        (by decide : 2 ≤ Fintype.card (Fin 9))
    have hk2 := hmin.isIndexedGallaiPartition.two_le; have hk3 := hmin.card_ne_three
    rcases (by omega : k = 2 ∨ 4 ≤ k) with rfl | hk4
    · obtain ⟨i₁, i₂, hi12, hk21, hsum⟩ := sort_two_blocks block
      rw [Fintype.card_fin] at hsum
      have hk2_pos : 1 ≤ (blockFiber block i₂).card :=
        Finset.card_pos.mpr (hmin.isIndexedGallaiPartition.blockFiber_nonempty i₂)
      by_cases hk2_ge : 2 ≤ (blockFiber block i₂).card
      · exact exists_copy_bookGraph_usesAtMostColors_two_of_isGallaiPartition_two
          hmin.isIndexedGallaiPartition hi12 (by omega) hk2_ge
      · obtain ⟨x, c_star, hx⟩ :=
          two_block_star_of_card_one (i₂ := i₂) hmin.isIndexedGallaiPartition (by omega)
        let emb : {v : Fin 9 // v ≠ x} ↪ Fin 9 := ⟨Subtype.val, Subtype.val_injective⟩
        let C' := TopEdgeLabeling.pullback C emb
        have hC' : C'.IsGallaiColoring := hC.pullback emb
        have hcard8 := card_compl_singleton_fin x
        obtain ⟨k', block', d₀, d₁, B', hmin'⟩ :=
          TopEdgeLabeling.IsGallaiColoring.exists_isMinimalIndexedGallaiPartition hC'
            (by rw [hcard8]; decide : 2 ≤ Fintype.card {v : Fin 9 // v ≠ x})
        have hk'2 := hmin'.isIndexedGallaiPartition.two_le; have hk'3 := hmin'.card_ne_three
        rcases (by omega : k' = 2 ∨ k' = 4 ∨ 5 ≤ k') with rfl | rfl | hk'5
        · obtain ⟨j₁, j₂, hj12, hl21, hsum'⟩ := sort_two_blocks block'
          rw [hcard8] at hsum'
          have hl2_pos : 1 ≤ (blockFiber block' j₂).card :=
            Finset.card_pos.mpr (hmin'.isIndexedGallaiPartition.blockFiber_nonempty j₂)
          by_cases h1 : 5 ≤ (blockFiber block' j₁).card ∧ 2 ≤ (blockFiber block' j₂).card
          · exact copy_pullback_usesAtMostColors emb
              (exists_copy_bookGraph_usesAtMostColors_two_of_isGallaiPartition_two
                hmin'.isIndexedGallaiPartition hj12 h1.1 h1.2)
          by_cases h2 : 5 ≤ (blockFiber block' j₁).card
          · exact book_of_star_and_two_block hx hmin'.isIndexedGallaiPartition hj12 h2
          exact star_two_block_of_ge_sum hx hmin'.isIndexedGallaiPartition hj12
            (by omega) (by omega) (by omega)
        · obtain ⟨j₁, j₂, j₃, j₄, hdisj, hk43, hk32, hk21', hsum', hblocks⟩ :=
            sort_four_blocks block'
          rw [hcard8] at hsum'
          have hk4_pos : 1 ≤ (blockFiber block' j₄).card :=
            Finset.card_pos.mpr (hmin'.isIndexedGallaiPartition.blockFiber_nonempty j₄)
          by_cases hc_in : c_star = d₀ ∨ c_star = d₁
          · exact book_of_star_four_same_color hx hmin'.isIndexedGallaiPartition hdisj hc_in
              (by omega)
          push Not at hc_in
          by_cases h5 : 5 ≤ (blockFiber block' j₁).card + (blockFiber block' j₂).card
          · exact copy_pullback_usesAtMostColors emb
              (book_of_two_blocks_sum_four hmin'.isIndexedGallaiPartition hdisj h5)
          have hl1 : (blockFiber block' j₁).card = 2 := by omega
          have hl2 : (blockFiber block' j₂).card = 2 := by omega
          have hl3 : (blockFiber block' j₃).card = 2 := by omega
          have hl4 : (blockFiber block' j₄).card = 2 := by omega
          by_cases hex_edge : ∃ (i : Fin 4) (u v : {v : Fin 9 // v ≠ x}) (huv : u ≠ v),
              block' u = i ∧ block' v = i ∧ (C'.get u v huv = d₀ ∨ C'.get u v huv = d₁)
          · obtain ⟨i, u, v, huv', hbu, hbv, hcuv⟩ := hex_edge
            have hi_le : (blockFiber block' i).card ≤ 2 := by
              rcases hblocks i with rfl | rfl | rfl | rfl <;> omega
            exact copy_pullback_usesAtMostColors emb (book_of_internal_edge_four
              hmin'.isIndexedGallaiPartition huv' hbu hbv hcuv (by rw [hcard8]; omega))
          · push Not at hex_edge
            obtain ⟨a, b₁, b₂, hab₁, hab₂, hb12, d, ha_in, hb1_in, hb2_in, hd₁, hd₂⟩ :=
              exists_uniform_pair_fin_three B' j₁ j₂ j₃ hdisj.1 hdisj.2.1 hdisj.2.2.2.1
            have ha_card : (blockFiber block' a).card = 2 := by
              rcases ha_in with rfl | rfl | rfl <;> omega
            have hb1_card : (blockFiber block' b₁).card = 2 := by
              rcases hb1_in with rfl | rfl | rfl <;> omega
            have hb2_card : (blockFiber block' b₂).card = 2 := by
              rcases hb2_in with rfl | rfl | rfl <;> omega
            obtain ⟨y, hy, z, hz, hyz'⟩ :=
              Finset.one_lt_card.mp (by omega : 1 < (blockFiber block' a).card)
            have hby := mem_blockFiber.mp hy; have hbz := mem_blockFiber.mp hz
            let c_d : Fin 3 := if d = 0 then d₀ else d₁
            let T' := insert z (blockFiber block' b₁ ∪ blockFiber block' b₂)
            have hz_nmem : z ∉ blockFiber block' b₁ ∪ blockFiber block' b₂ := fun h ↦
              (Finset.mem_union.mp h).elim
                (fun h1 ↦ hab₁ (hbz.symm.trans (mem_blockFiber.mp h1)))
                (fun h2 ↦ hab₂ (hbz.symm.trans (mem_blockFiber.mp h2)))
            have hS : 5 ≤ (T'.map emb).card := by
              rw [Finset.card_map, Finset.card_insert_of_notMem hz_nmem,
                Finset.card_union_of_disjoint (disjoint_blockFiber block' hb12),
                hb1_card, hb2_card]
            refine exists_copy_bookGraph_usesAtMostColors_two_of_finset y.2.symm hS
              (c₁ := c_star) (c₂ := c_d) (Or.inl (hx y.1 y.2.symm)) fun w hw ↦ ?_
            obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp hw
            rcases Finset.mem_insert.mp hw' with rfl | hw12
            · have hyz : y.1 ≠ emb w' := fun h ↦ hyz' (Subtype.ext h)
              have hcol : C'.get y w' hyz' = c_star := by
                have hne_edge := hex_edge a y w' hyz' hby hbz
                have hne : d₀ ≠ d₁ := (hmin'.exists_adj_both_colors (by decide : 3 ≤ 4)).1
                obtain ⟨c3, _, _, hc3u⟩ := third_fin_three hne
                exact (hc3u _ hne_edge.1 hne_edge.2).trans (hc3u _ hc_in.1 hc_in.2).symm
              exact ⟨w'.2.symm, hyz, Or.inl (hx w'.1 w'.2.symm),
                Or.inl ((topPullback_get_eq C emb hyz (h' := hyz')).trans hcol)⟩
            · have hbw' : block' w' = b₁ ∨ block' w' = b₂ := (Finset.mem_union.mp hw12).elim
                (fun h ↦ Or.inl (mem_blockFiber.mp h)) (fun h ↦ Or.inr (mem_blockFiber.mp h))
              have hwa : block' w' ≠ a := hbw'.elim (fun h ↦ h ▸ hab₁.symm) (fun h ↦ h ▸ hab₂.symm)
              have hyw' : y ≠ w' := fun h ↦ hwa (h ▸ hby)
              have hyw : y.1 ≠ emb w' := fun h ↦ hyw' (Subtype.ext h)
              have hBeq : B'.get (block' y) (block' w') (by rw [hby]; exact hwa.symm) = d := by
                rcases hbw' with h1 | h2
                · subst hby h1; exact hd₁
                · subst hby h2; exact hd₂
              refine ⟨w'.2.symm, hyw, Or.inl (hx w'.1 w'.2.symm), Or.inr ?_⟩
              change C.get (emb y) (emb w') hyw = c_d
              rw [topPullback_get_eq C emb hyw (h' := hyw'),
                hmin'.isIndexedGallaiPartition.get_eq hyw' (by rw [hby]; exact hwa.symm), hBeq]
        · refine book_of_gt_on_compl_singleton hmin'.isIndexedGallaiPartition ?_
          have : 2 * (9 - 1) < 5 * (9 - 1 - 5 + 1) := by decide
          exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ hk'5)
    · refine exists_copy_bookGraph_usesAtMostColors_two_of_gt C hmin.isIndexedGallaiPartition ?_
      have : 2 * 9 < 4 * (9 - 5 + 1) := by decide
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ hk4)
  · simpa using general_lower_bound_weakenedGallaiRamseyNumber_bookGraph 3 5 (by decide) (by decide)

/-- **Theorem `thm:B6`**: `gr^3_2(B_6) = 11`. -/
theorem weakenedGallaiRamseyNumber_bookGraph_six :
    weakenedGallaiRamseyNumber 3 2 (bookGraph 6) = 11 := by
  apply le_antisymm
  · rw [weakenedGallaiRamseyNumber_le_iff (by decide : 1 ≤ 2), isWeakenedGallaiRamsey_top_iff]
    intro (C : TopEdgeLabeling (Fin 11) (Fin 3)) hC
    obtain ⟨k, block, c₀, c₁, B, hmin⟩ :=
      TopEdgeLabeling.IsGallaiColoring.exists_isMinimalIndexedGallaiPartition hC
        (by decide : 2 ≤ Fintype.card (Fin 11))
    have hk2 := hmin.isIndexedGallaiPartition.two_le; have hk3 := hmin.card_ne_three
    rcases (by omega : k = 2 ∨ 4 ≤ k) with rfl | hk4
    · obtain ⟨i₁, i₂, hi12, hk21, hsum⟩ := sort_two_blocks block
      rw [Fintype.card_fin] at hsum
      have hk2_pos : 1 ≤ (blockFiber block i₂).card :=
        Finset.card_pos.mpr (hmin.isIndexedGallaiPartition.blockFiber_nonempty i₂)
      by_cases hk2_ge : 2 ≤ (blockFiber block i₂).card
      · exact exists_copy_bookGraph_usesAtMostColors_two_of_isGallaiPartition_two
          hmin.isIndexedGallaiPartition hi12 (by omega) hk2_ge
      · obtain ⟨x, c_star, hx⟩ :=
          two_block_star_of_card_one (i₂ := i₂) hmin.isIndexedGallaiPartition (by omega)
        let emb : {v : Fin 11 // v ≠ x} ↪ Fin 11 := ⟨Subtype.val, Subtype.val_injective⟩
        let C' := TopEdgeLabeling.pullback C emb
        have hC' : C'.IsGallaiColoring := hC.pullback emb
        have hcard10 := card_compl_singleton_fin x
        obtain ⟨k', block', d₀, d₁, B', hmin'⟩ :=
          TopEdgeLabeling.IsGallaiColoring.exists_isMinimalIndexedGallaiPartition hC'
            (by rw [hcard10]; decide : 2 ≤ Fintype.card {v : Fin 11 // v ≠ x})
        have hk'2 := hmin'.isIndexedGallaiPartition.two_le; have hk'3 := hmin'.card_ne_three
        rcases (by omega : k' = 2 ∨ k' = 4 ∨ 5 ≤ k') with rfl | rfl | hk'5
        · obtain ⟨j₁, j₂, hj12, hl21, hsum'⟩ := sort_two_blocks block'
          rw [hcard10] at hsum'
          have hl2_pos : 1 ≤ (blockFiber block' j₂).card :=
            Finset.card_pos.mpr (hmin'.isIndexedGallaiPartition.blockFiber_nonempty j₂)
          by_cases h1 : 6 ≤ (blockFiber block' j₁).card ∧ 2 ≤ (blockFiber block' j₂).card
          · exact copy_pullback_usesAtMostColors emb
              (exists_copy_bookGraph_usesAtMostColors_two_of_isGallaiPartition_two
                hmin'.isIndexedGallaiPartition hj12 h1.1 h1.2)
          by_cases h2 : 6 ≤ (blockFiber block' j₁).card
          · exact book_of_star_and_two_block hx hmin'.isIndexedGallaiPartition hj12 h2
          exact star_two_block_of_ge_sum hx hmin'.isIndexedGallaiPartition hj12
            (by omega) (by omega) (by omega)
        · by_cases hc_in : c_star = d₀ ∨ c_star = d₁
          · obtain ⟨j₁, j₂, j₃, j₄, hdisj, hk43, hk32, hk21', hsum', _⟩ :=
              sort_four_blocks block'
            rw [hcard10] at hsum'
            have hk4_pos : 1 ≤ (blockFiber block' j₄).card :=
              Finset.card_pos.mpr (hmin'.isIndexedGallaiPartition.blockFiber_nonempty j₄)
            exact book_of_star_four_same_color hx hmin'.isIndexedGallaiPartition hdisj hc_in
              (by omega)
          · exact exists_copy_bookGraph_usesAtMostColors_two_of_monochromatic_star_four
              (by decide : 6 ≤ 6) (by decide : 5 * 6 - 1 ≤ 3 * 11) C x c_star hx hmin'
        · refine book_of_gt_on_compl_singleton hmin'.isIndexedGallaiPartition ?_
          have : 2 * (11 - 1) < 5 * (11 - 1 - 6 + 1) := by decide
          exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ hk'5)
    · refine exists_copy_bookGraph_usesAtMostColors_two_of_gt C hmin.isIndexedGallaiPartition ?_
      have : 2 * 11 < 4 * (11 - 6 + 1) := by decide
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ hk4)
  · have hbook : ∀ i : Fin 2, (bookGraph 1).Free (paleyFive.toTopEdgeLabeling.labelGraph i) := by
      intro i
      rcases (by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl] : i = 0 ∨ i = 1) with
        rfl | rfl
      · simpa [toTopEdgeLabeling_labelGraph_compl] using bookFree_compl_paleyFive
      · simpa [toTopEdgeLabeling_labelGraph] using bookFree_paleyFive
    have hstar : ∀ i : Fin 2,
        (starGraph (0 : Fin ((1 + 5 - 1) / 2 + 2))).Free
          (paleyFive.toTopEdgeLabeling.labelGraph i) := by
      intro i
      change ¬ (starGraph (0 : Fin (3 + 1)) ⊑ paleyFive.toTopEdgeLabeling.labelGraph i)
      rw [starGraph_isContained_iff_exists_le_degree]
      push Not; intro v
      rcases (by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl] : i = 0 ∨ i = 1) with
        rfl | rfl
      · rw [← SimpleGraph.card_neighborFinset_eq_degree,
          show (paleyFive.toTopEdgeLabeling.labelGraph 0).neighborFinset v =
            paleyFiveᶜ.neighborFinset v from by ext w; simp [toTopEdgeLabeling_labelGraph_compl],
          SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.degree_compl, Fintype.card_fin,
          isRegularOfDegree_paleyFive v]
        omega
      · rw [← SimpleGraph.card_neighborFinset_eq_degree,
          show (paleyFive.toTopEdgeLabeling.labelGraph 1).neighborFinset v =
            paleyFive.neighborFinset v from by ext w; simp [toTopEdgeLabeling_labelGraph],
          SimpleGraph.card_neighborFinset_eq_degree, isRegularOfDegree_paleyFive v]
        omega
    exact critlower_weakenedGallaiRamseyNumber_bookGraph (n := 1) (t := 3) (k := 5)
      (by decide) (by decide) paleyFive.toTopEdgeLabeling hbook hstar

/-- **Theorem (`B_7`)**: `gr^3_2(B_7) = 12`. -/
theorem weakenedGallaiRamseyNumber_bookGraph_seven :
    weakenedGallaiRamseyNumber 3 2 (bookGraph 7) = 12 := by
  apply le_antisymm
  · rw [weakenedGallaiRamseyNumber_le_iff (by decide : 1 ≤ 2), isWeakenedGallaiRamsey_top_iff]
    intro (C : TopEdgeLabeling (Fin 12) (Fin 3)) hC
    obtain ⟨k, block, c₀, c₁, B, hmin⟩ :=
      TopEdgeLabeling.IsGallaiColoring.exists_isMinimalIndexedGallaiPartition hC
        (by decide : 2 ≤ Fintype.card (Fin 12))
    have hk2 := hmin.isIndexedGallaiPartition.two_le; have hk3 := hmin.card_ne_three
    rcases (by omega : k = 2 ∨ k = 4 ∨ 5 ≤ k) with rfl | rfl | hk5
    · obtain ⟨i₁, i₂, hi12, hk21, hsum⟩ := sort_two_blocks block
      rw [Fintype.card_fin] at hsum
      have hk2_pos : 1 ≤ (blockFiber block i₂).card :=
        Finset.card_pos.mpr (hmin.isIndexedGallaiPartition.blockFiber_nonempty i₂)
      by_cases hk2_ge : 2 ≤ (blockFiber block i₂).card
      · by_cases hk1_ge : 7 ≤ (blockFiber block i₁).card
        · exact exists_copy_bookGraph_usesAtMostColors_two_of_isGallaiPartition_two
            hmin.isIndexedGallaiPartition hi12 hk1_ge hk2_ge
        · exact book_of_ramsey_one_one_block hmin.isIndexedGallaiPartition hi12 (by decide)
            (by omega) (by omega)
      · obtain ⟨x, c_star, hx⟩ :=
          two_block_star_of_card_one (i₂ := i₂) hmin.isIndexedGallaiPartition (by omega)
        let emb : {v : Fin 12 // v ≠ x} ↪ Fin 12 := ⟨Subtype.val, Subtype.val_injective⟩
        let C' := TopEdgeLabeling.pullback C emb
        have hC' : C'.IsGallaiColoring := hC.pullback emb
        have hcard11 := card_compl_singleton_fin x
        obtain ⟨k', block', d₀, d₁, B', hmin'⟩ :=
          TopEdgeLabeling.IsGallaiColoring.exists_isMinimalIndexedGallaiPartition hC'
            (by rw [hcard11]; decide : 2 ≤ Fintype.card {v : Fin 12 // v ≠ x})
        have hk'2 := hmin'.isIndexedGallaiPartition.two_le; have hk'3 := hmin'.card_ne_three
        rcases (by omega : k' = 2 ∨ k' = 4 ∨ 5 ≤ k') with rfl | rfl | hk'5
        · obtain ⟨j₁, j₂, hj12, hl21, hsum'⟩ := sort_two_blocks block'
          rw [hcard11] at hsum'
          have hl2_pos : 1 ≤ (blockFiber block' j₂).card :=
            Finset.card_pos.mpr (hmin'.isIndexedGallaiPartition.blockFiber_nonempty j₂)
          by_cases h1 : 7 ≤ (blockFiber block' j₁).card ∧ 2 ≤ (blockFiber block' j₂).card
          · exact copy_pullback_usesAtMostColors emb
              (exists_copy_bookGraph_usesAtMostColors_two_of_isGallaiPartition_two
                hmin'.isIndexedGallaiPartition hj12 h1.1 h1.2)
          by_cases h2 : 7 ≤ (blockFiber block' j₁).card
          · exact book_of_star_and_two_block hx hmin'.isIndexedGallaiPartition hj12 h2
          exact star_two_block_of_ge_sum hx hmin'.isIndexedGallaiPartition hj12
            (by omega) (by omega) (by omega)
        · by_cases hc_in : c_star = d₀ ∨ c_star = d₁
          · obtain ⟨j₁, j₂, j₃, j₄, hdisj, hk43, hk32, hk21', hsum', _⟩ :=
              sort_four_blocks block'
            rw [hcard11] at hsum'
            have hk4_pos : 1 ≤ (blockFiber block' j₄).card :=
              Finset.card_pos.mpr (hmin'.isIndexedGallaiPartition.blockFiber_nonempty j₄)
            exact book_of_star_four_same_color hx hmin'.isIndexedGallaiPartition hdisj hc_in
              (by omega)
          · exact exists_copy_bookGraph_usesAtMostColors_two_of_monochromatic_star_four
              (by decide : 6 ≤ 7) (by decide : 5 * 7 - 1 ≤ 3 * 12) C x c_star hx hmin'
        · refine book_of_gt_on_compl_singleton hmin'.isIndexedGallaiPartition ?_
          have : 2 * (12 - 1) < 5 * (12 - 1 - 7 + 1) := by decide
          exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ hk'5)
    · exact exists_copy_bookGraph_usesAtMostColors_two_of_order_four
        (by decide : 5 * 7 ≤ 3 * 12) C hmin.isIndexedGallaiPartition
    · refine exists_copy_bookGraph_usesAtMostColors_two_of_gt C hmin.isIndexedGallaiPartition ?_
      have : 2 * 12 < 5 * (12 - 7 + 1) := by decide
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ hk5)
  · simpa using general_lower_bound_weakenedGallaiRamseyNumber_bookGraph 3 7 (by decide) (by decide)

private def fig11Block (a : Fin 11) : Fin 5 :=
  if a.1 < 3 then 0 else if a.1 < 5 then 1 else if a.1 < 7 then 2 else if a.1 < 9 then 3 else 4

private def fig11Color (u v : Option (Fin 11)) : Fin 3 :=
  match u, v with
  | none, _ | _, none => 2
  | some a, some b =>
    if fig11Block a = fig11Block b then 2
    else if paleyFive.Adj (fig11Block a) (fig11Block b) then 0 else 1

private lemma fig11Color_symm (u v : Option (Fin 11)) : fig11Color u v = fig11Color v u := by
  rcases u with _ | a <;> rcases v with _ | b
  · rfl
  · rfl
  · rfl
  · dsimp [fig11Color]
    by_cases hab : fig11Block a = fig11Block b
    · simp only [hab, ↓reduceIte, eq_self]
    · have hba : fig11Block b ≠ fig11Block a := Ne.symm hab
      simp only [hab, hba, ↓reduceIte, paleyFive.adj_comm]

private def fig11Labeling : TopEdgeLabeling (Option (Fin 11)) (Fin 3) :=
  EdgeLabeling.mk (fun u v _ ↦ fig11Color u v) (fun u v _ ↦ fig11Color_symm v u)

private lemma fig11Labeling_get {u v : Option (Fin 11)} (huv : u ≠ v) :
    fig11Labeling.get u v huv = fig11Color u v := rfl

private lemma fig11Labeling_isGallaiColoring : fig11Labeling.IsGallaiColoring := by
  rw [TopEdgeLabeling.isGallaiColoring_iff]
  intro x y z _ _ _
  simp only [fig11Labeling_get]
  rcases x with _ | a; · exact Or.inr (Or.inr (by cases z <;> rfl))
  rcases y with _ | b; · exact Or.inl rfl
  rcases z with _ | c; · exact Or.inr (Or.inl rfl)
  have congr_some : ∀ {a₁ a₂ b₁ b₂ : Fin 11},
      fig11Block a₁ = fig11Block a₂ → fig11Block b₁ = fig11Block b₂ →
      fig11Color (some a₁) (some b₁) = fig11Color (some a₂) (some b₂) := fun ha hb ↦ by
    dsimp [fig11Color]; simp only [ha, hb]
  by_cases hab : fig11Block a = fig11Block b
  · exact Or.inr (Or.inl (by rw [fig11Color_symm (some c) (some a)]; exact congr_some hab.symm rfl))
  by_cases hac : fig11Block a = fig11Block c
  · exact Or.inl (by rw [fig11Color_symm (some a) (some b)]; exact congr_some rfl hac)
  by_cases hbc : fig11Block b = fig11Block c
  · exact Or.inr (Or.inr (by rw [fig11Color_symm (some c) (some a)]; exact congr_some rfl hbc.symm))
  dsimp [fig11Color]; simp only [hab, hbc, Ne.symm hac, ↓reduceIte]; split_ifs <;> decide

private lemma fig11Block_fiber_card_ge_two (i : Fin 5) : 2 ≤ (blockFiber fig11Block i).card := by
  rw [blockFiber_def]; fin_cases i <;> decide

private lemma fig11Block_fiber_card_le (i : Fin 5) :
    (blockFiber fig11Block i).card ≤ 2 + if i = 0 then 1 else 0 := by
  rw [blockFiber_def]; fin_cases i <;> decide

private lemma fig11_zero_one_adj_iff {u v : Option (Fin 11)} :
    (fig11Labeling.labelGraph 0 ⊔ fig11Labeling.labelGraph 1).Adj u v ↔
      ∃ a b : Fin 11, fig11Block a ≠ fig11Block b ∧ u = some a ∧ v = some b := by
  rw [sup_adj, TopEdgeLabeling.labelGraph_adj, TopEdgeLabeling.labelGraph_adj]
  constructor
  · rintro (⟨_, hc⟩ | ⟨_, hc⟩) <;>
      · rcases u with _ | a <;> rcases v with _ | b <;>
          simp only [fig11Labeling_get, fig11Color] at hc
        all_goals try exact False.elim (by omega)
        split_ifs at hc with hab
        · exact False.elim (by omega)
        · exact ⟨a, b, hab, rfl, rfl⟩
        · exact ⟨a, b, hab, rfl, rfl⟩
  · rintro ⟨a, b, hab, rfl, rfl⟩
    have huv : (some a : Option (Fin 11)) ≠ some b :=
      fun h ↦ hab (congrArg fig11Block (Option.some.inj h))
    by_cases hadj : paleyFive.Adj (fig11Block a) (fig11Block b)
    · exact Or.inl ⟨huv, by simp only [fig11Labeling_get, fig11Color, hab, hadj, ↓reduceIte]⟩
    · exact Or.inr ⟨huv, by simp only [fig11Labeling_get, fig11Color, hab, hadj, ↓reduceIte]⟩

private lemma fig11_zero_two_adj_some_iff (a b : Fin 11) :
    (fig11Labeling.labelGraph 0 ⊔ fig11Labeling.labelGraph 2).Adj (some a) (some b) ↔
      a ≠ b ∧ (fig11Block a = fig11Block b ∨ paleyFive.Adj (fig11Block a) (fig11Block b)) := by
  rw [sup_adj, TopEdgeLabeling.labelGraph_adj, TopEdgeLabeling.labelGraph_adj]
  constructor
  · rintro (⟨huv, hc⟩ | ⟨huv, hc⟩) <;>
      have hne : a ≠ b := fun h ↦ huv (congrArg Option.some h) <;>
      simp only [fig11Labeling_get, fig11Color] at hc <;> split_ifs at hc with hab hadj
    exacts [False.elim (by omega), ⟨hne, Or.inr hadj⟩, False.elim (by omega),
      ⟨hne, Or.inl hab⟩, False.elim (by omega), False.elim (by omega)]
  · rintro ⟨hne, hab | hadj⟩
    · exact Or.inr ⟨fun h ↦ hne (Option.some.inj h),
        by simp only [fig11Labeling_get, fig11Color, hab, ↓reduceIte]⟩
    · exact Or.inl ⟨fun h ↦ hne (Option.some.inj h),
        by simp only [fig11Labeling_get, fig11Color, hadj.ne, hadj, ↓reduceIte]⟩

private lemma fig11_one_two_adj_some_iff (a b : Fin 11) :
    (fig11Labeling.labelGraph 1 ⊔ fig11Labeling.labelGraph 2).Adj (some a) (some b) ↔
      a ≠ b ∧ (fig11Block a = fig11Block b ∨ paleyFiveᶜ.Adj (fig11Block a) (fig11Block b)) := by
  rw [sup_adj, TopEdgeLabeling.labelGraph_adj, TopEdgeLabeling.labelGraph_adj]
  constructor
  · rintro (⟨huv, hc⟩ | ⟨huv, hc⟩) <;>
      have hne : a ≠ b := fun h ↦ huv (congrArg Option.some h) <;>
      simp only [fig11Labeling_get, fig11Color] at hc <;> split_ifs at hc with hab hadj
    · exact False.elim (by omega)
    · exact False.elim (by omega)
    · exact ⟨hne, Or.inr ⟨hab, hadj⟩⟩
    · exact ⟨hne, Or.inl hab⟩
    · exact False.elim (by omega)
    · exact False.elim (by omega)
  · rintro ⟨hne, hab | ⟨hcd, hadj⟩⟩
    · exact Or.inr ⟨fun h ↦ hne (Option.some.inj h),
        by simp only [fig11Labeling_get, fig11Color, hab, ↓reduceIte]⟩
    · exact Or.inl ⟨fun h ↦ hne (Option.some.inj h),
        by simp only [fig11Labeling_get, fig11Color, hcd, hadj, ↓reduceIte]⟩

private lemma fig11_avoid_book_eight :
    ∀ f : Copy (bookGraph 8) (⊤ : SimpleGraph (Option (Fin 11))),
      ¬ fig11Labeling.UsesAtMostColors f 2 := by
  classical
  intro f hf
  obtain ⟨S, hScard, hSmem⟩ := TopEdgeLabeling.usesAtMostColors_iff.mp hf
  obtain ⟨x, -, hx⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_univ S, fun h ↦ by rw [h] at hScard; simp at hScard⟩)
  have hex : ∃ a b : Fin 3, ((a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2)) ∧
      ∀ c ∈ S, c = a ∨ c = b := by
    fin_cases x
    · exact ⟨1, 2, Or.inr (Or.inr ⟨rfl, rfl⟩), fun c hc ↦ by fin_cases c <;> simp_all⟩
    · exact ⟨0, 2, Or.inr (Or.inl ⟨rfl, rfl⟩), fun c hc ↦ by fin_cases c <;> simp_all⟩
    · exact ⟨0, 1, Or.inl ⟨rfl, rfl⟩, fun c hc ↦ by fin_cases c <;> simp_all⟩
  obtain ⟨a, b, hab, hSab⟩ := hex
  have hedge : ∀ {u v : Fin 2 ⊕ Fin 8}, (bookGraph 8).Adj u v →
      (fig11Labeling.labelGraph a ⊔ fig11Labeling.labelGraph b).Adj (f u) (f v) := fun huv ↦ by
    rw [sup_adj, TopEdgeLabeling.labelGraph_adj, TopEdgeLabeling.labelGraph_adj]
    exact (hSab _ (hSmem _ _ huv)).elim
      (fun h ↦ Or.inl ⟨f.toHom.map_adj huv, h⟩) (fun h ↦ Or.inr ⟨f.toHom.map_adj huv, h⟩)
  let P : Finset (Option (Fin 11)) := Finset.univ.image (fun j : Fin 8 ↦ f (.inr j))
  have hP_card : P.card = 8 :=
    (Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inr.inj (f.injective h))).trans
      (Finset.card_fin 8)
  have huv := hedge ((bookGraph_adj_inl (u := 0) (v := 1)).mpr (by decide))
  have hP : ∀ w ∈ P, (fig11Labeling.labelGraph a ⊔ fig11Labeling.labelGraph b).Adj (f (.inl 0)) w ∧
      (fig11Labeling.labelGraph a ⊔ fig11Labeling.labelGraph b).Adj (f (.inl 1)) w := fun w hw ↦ by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hw
    exact ⟨hedge (bookGraph_adj_inl_inr 0 j), hedge (bookGraph_adj_inl_inr 1 j)⟩
  have sum_fibers_le : ∀ T : Finset (Fin 5), T.card ≤ 3 →
      (Finset.univ.filter fun c : Fin 11 ↦ fig11Block c ∈ T).card ≤ 7 := by
    intro T hT
    have hbij : (Finset.univ.filter fun c : Fin 11 ↦ fig11Block c ∈ T) =
        T.biUnion (blockFiber fig11Block) := by
      ext c; simp [mem_blockFiber]
    rw [hbij, Finset.card_biUnion (fun i _ j _ hij ↦ disjoint_blockFiber fig11Block hij)]
    have hle : ∑ i ∈ T, (blockFiber fig11Block i).card ≤
        ∑ i ∈ T, (2 + if i = 0 then 1 else 0) :=
      Finset.sum_le_sum fun i _ ↦ fig11Block_fiber_card_le i
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hle
    have h0 : ∑ i ∈ T, (if i = 0 then (1 : ℕ) else 0) ≤ 1 := by
      by_cases hmem : (0 : Fin 5) ∈ T
      · simp [Finset.sum_ite_eq', hmem]
      · simp [Finset.sum_ite_eq', hmem]
    omega
  have two_color_bound : ∀ (H : SimpleGraph (Fin 5)) [DecidableRel H.Adj],
      (∀ i : Fin 5, H.degree i ≤ 2) →
      (∀ u v : Option (Fin 11), (fig11Labeling.labelGraph a ⊔ fig11Labeling.labelGraph b).Adj u v ↔
        match u, v with
        | none, none => False
        | none, some _ => True
        | some _, none => True
        | some c, some d =>
          c ≠ d ∧ (fig11Block c = fig11Block d ∨ H.Adj (fig11Block c) (fig11Block d))) →
      False := by
    intro H _ hdeg hadj_iff
    have hP_erase : (P.erase none).card ≥ 7 := by
      by_cases hmem : none ∈ P
      · have := Finset.card_erase_add_one hmem; omega
      · rw [Finset.erase_eq_of_notMem hmem]; omega
    have bound_from_some : ∀ c : Fin 11, (∀ w ∈ P.erase none,
        (fig11Labeling.labelGraph a ⊔ fig11Labeling.labelGraph b).Adj (some c) w) → False := by
      intro c hc
      let T : Finset (Fin 5) := insert (fig11Block c) (H.neighborFinset (fig11Block c))
      have hT : T.card ≤ 3 := by
        have := hdeg (fig11Block c); rw [← SimpleGraph.card_neighborFinset_eq_degree] at this
        exact (Finset.card_insert_le _ _).trans (by omega)
      have hsub : P.erase none ⊆
          ((Finset.univ.filter fun d : Fin 11 ↦ fig11Block d ∈ T).erase c).image Option.some := by
        intro w hw
        have hne : w ≠ none := (Finset.mem_erase.mp hw).1
        rcases w with _ | d
        · exact False.elim (hne rfl)
        · obtain ⟨hcd, hd⟩ := (hadj_iff (some c) (some d)).mp (hc _ hw)
          refine Finset.mem_image.mpr ⟨d, Finset.mem_erase.mpr ⟨hcd.symm, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hd.elim (fun h ↦ h ▸ Finset.mem_insert_self _ _)
              (fun hAdj ↦ Finset.mem_insert_of_mem ((H.mem_neighborFinset _ _).mpr hAdj))⟩⟩, rfl⟩
      have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
      have hc_in : c ∈ Finset.univ.filter (fun d : Fin 11 ↦ fig11Block d ∈ T) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩
      rw [Finset.card_erase_of_mem hc_in] at hle
      have h7 := sum_fibers_le T hT
      omega
    rcases hu : f (.inl 0) with _ | c0 <;> rcases hv : f (.inl 1) with _ | c1
    · rw [hu, hv, hadj_iff] at huv; exact huv
    · exact bound_from_some c1 fun w hw ↦ hv ▸ (hP w (Finset.mem_erase.mp hw).2).2
    · exact bound_from_some c0 fun w hw ↦ hu ▸ (hP w (Finset.mem_erase.mp hw).2).1
    · exact bound_from_some c0 fun w hw ↦ hu ▸ (hP w (Finset.mem_erase.mp hw).2).1
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨a₀, b₀, hab₀, ha₀, hb₀⟩ := fig11_zero_one_adj_iff.mp huv
    let T : Finset (Fin 11) := Finset.univ \ (blockFiber fig11Block (fig11Block a₀) ∪
      blockFiber fig11Block (fig11Block b₀))
    have hsub : P ⊆ T.image Option.some := fun w hw ↦ by
      obtain ⟨h1, h2⟩ := hP w hw
      rw [ha₀] at h1; rw [hb₀] at h2
      rw [fig11_zero_one_adj_iff] at h1 h2
      obtain ⟨a₁, c₁, h1', heq1, rfl⟩ := h1
      obtain ⟨b₁, c₂, h2', heq2, heq3⟩ := h2
      have hc : c₁ = c₂ := Option.some.inj heq3
      refine Finset.mem_image.mpr
        ⟨c₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm ↦ ?_⟩, rfl⟩
      rcases Finset.mem_union.mp hm with hm1 | hm2
      · exact h1' ((congrArg fig11Block (Option.some.inj heq1)).symm.trans
          (mem_blockFiber.mp hm1).symm)
      · exact h2' ((congrArg fig11Block (Option.some.inj heq2)).symm.trans
          ((mem_blockFiber.mp hm2).symm.trans (congrArg fig11Block hc)))
    have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint (disjoint_blockFiber fig11Block hab₀)] at hle
    have := fig11Block_fiber_card_ge_two (fig11Block a₀)
    have := fig11Block_fiber_card_ge_two (fig11Block b₀)
    omega
  · refine two_color_bound paleyFive (fun i ↦ (isRegularOfDegree_paleyFive i).le) fun u v ↦ ?_
    rcases u with _ | c <;> rcases v with _ | d
    · simp
    · refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      rw [sup_adj, TopEdgeLabeling.labelGraph_adj, TopEdgeLabeling.labelGraph_adj]
      exact Or.inr ⟨(Option.some_ne_none _).symm, rfl⟩
    · refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      rw [sup_adj, TopEdgeLabeling.labelGraph_adj, TopEdgeLabeling.labelGraph_adj]
      exact Or.inr ⟨Option.some_ne_none _, rfl⟩
    · exact fig11_zero_two_adj_some_iff c d
  · refine two_color_bound paleyFiveᶜ (fun i ↦ by
        rw [SimpleGraph.degree_compl, Fintype.card_fin, isRegularOfDegree_paleyFive i])
      fun u v ↦ ?_
    rcases u with _ | c <;> rcases v with _ | d
    · simp
    · refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      rw [sup_adj, TopEdgeLabeling.labelGraph_adj, TopEdgeLabeling.labelGraph_adj]
      exact Or.inr ⟨(Option.some_ne_none _).symm, rfl⟩
    · refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      rw [sup_adj, TopEdgeLabeling.labelGraph_adj, TopEdgeLabeling.labelGraph_adj]
      exact Or.inr ⟨Option.some_ne_none _, rfl⟩
    · exact fig11_one_two_adj_some_iff c d

/-- **Theorem (`B_8`)**: `gr^3_2(B_8) = 13`. -/
theorem weakenedGallaiRamseyNumber_bookGraph_eight :
    weakenedGallaiRamseyNumber 3 2 (bookGraph 8) = 13 := by
  apply le_antisymm
  · rw [weakenedGallaiRamseyNumber_le_iff (by decide : 1 ≤ 2), isWeakenedGallaiRamsey_top_iff]
    intro (C : TopEdgeLabeling (Fin 13) (Fin 3)) hC
    obtain ⟨k, block, c₀, c₁, B, hmin⟩ :=
      TopEdgeLabeling.IsGallaiColoring.exists_isMinimalIndexedGallaiPartition hC
        (by decide : 2 ≤ Fintype.card (Fin 13))
    have hk2 := hmin.isIndexedGallaiPartition.two_le; have hk3 := hmin.card_ne_three
    rcases (by omega : k = 2 ∨ k = 4 ∨ 5 ≤ k) with rfl | rfl | hk5
    · obtain ⟨i₁, i₂, hi12, hk21, hsum⟩ := sort_two_blocks block
      rw [Fintype.card_fin] at hsum
      have hk2_pos : 1 ≤ (blockFiber block i₂).card :=
        Finset.card_pos.mpr (hmin.isIndexedGallaiPartition.blockFiber_nonempty i₂)
      by_cases hk2_ge : 2 ≤ (blockFiber block i₂).card
      · by_cases hk1_ge : 8 ≤ (blockFiber block i₁).card
        · exact exists_copy_bookGraph_usesAtMostColors_two_of_isGallaiPartition_two
            hmin.isIndexedGallaiPartition hi12 hk1_ge hk2_ge
        · exact book_of_ramsey_one_one_block hmin.isIndexedGallaiPartition hi12 (by decide)
            (by omega) (by omega)
      · obtain ⟨x, c_star, hx⟩ :=
          two_block_star_of_card_one (i₂ := i₂) hmin.isIndexedGallaiPartition (by omega)
        let emb : {v : Fin 13 // v ≠ x} ↪ Fin 13 := ⟨Subtype.val, Subtype.val_injective⟩
        let C' := TopEdgeLabeling.pullback C emb
        have hC' : C'.IsGallaiColoring := hC.pullback emb
        have hcard12 := card_compl_singleton_fin x
        obtain ⟨k', block', d₀, d₁, B', hmin'⟩ :=
          TopEdgeLabeling.IsGallaiColoring.exists_isMinimalIndexedGallaiPartition hC'
            (by rw [hcard12]; decide : 2 ≤ Fintype.card {v : Fin 13 // v ≠ x})
        have hk'2 := hmin'.isIndexedGallaiPartition.two_le; have hk'3 := hmin'.card_ne_three
        rcases (by omega : k' = 2 ∨ k' = 4 ∨ 5 ≤ k') with rfl | rfl | hk'5
        · obtain ⟨j₁, j₂, hj12, hl21, hsum'⟩ := sort_two_blocks block'
          rw [hcard12] at hsum'
          have hl2_pos : 1 ≤ (blockFiber block' j₂).card :=
            Finset.card_pos.mpr (hmin'.isIndexedGallaiPartition.blockFiber_nonempty j₂)
          by_cases h1 : 8 ≤ (blockFiber block' j₁).card ∧ 2 ≤ (blockFiber block' j₂).card
          · exact copy_pullback_usesAtMostColors emb
              (exists_copy_bookGraph_usesAtMostColors_two_of_isGallaiPartition_two
                hmin'.isIndexedGallaiPartition hj12 h1.1 h1.2)
          by_cases h2 : 8 ≤ (blockFiber block' j₁).card
          · exact book_of_star_and_two_block hx hmin'.isIndexedGallaiPartition hj12 h2
          by_cases h75 : (blockFiber block' j₁).card = 7
          · exact star_two_block_of_ge_sum hx hmin'.isIndexedGallaiPartition hj12
              (by omega) (by omega) (by omega)
          · rcases (by fin_cases j₁ <;> fin_cases j₂ <;> first
                | exact absurd rfl hj12
                | exact Or.inl ⟨rfl, rfl⟩
                | exact Or.inr ⟨rfl, rfl⟩ : (j₁ = 0 ∧ j₂ = 1) ∨ (j₁ = 1 ∧ j₂ = 0)) with
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact star_two_block_six_six hx hmin'.isIndexedGallaiPartition (by omega) (by omega)
            · exact star_two_block_six_six hx hmin'.isIndexedGallaiPartition (by omega) (by omega)
        · by_cases hc_in : c_star = d₀ ∨ c_star = d₁
          · obtain ⟨j₁, j₂, j₃, j₄, hdisj, hk43, hk32, hk21', hsum', _⟩ :=
              sort_four_blocks block'
            rw [hcard12] at hsum'
            have hk4_pos : 1 ≤ (blockFiber block' j₄).card :=
              Finset.card_pos.mpr (hmin'.isIndexedGallaiPartition.blockFiber_nonempty j₄)
            exact book_of_star_four_same_color hx hmin'.isIndexedGallaiPartition hdisj hc_in
              (by omega)
          · exact exists_copy_bookGraph_usesAtMostColors_two_of_monochromatic_star_four
              (by decide : 6 ≤ 8) (by decide : 5 * 8 - 1 ≤ 3 * 13) C x c_star hx hmin'
        · refine book_of_gt_on_compl_singleton hmin'.isIndexedGallaiPartition ?_
          have : 2 * (13 - 1) < 5 * (13 - 1 - 8 + 1) := by decide
          exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ hk'5)
    · obtain ⟨i₁, i₂, i₃, i₄, hdisj, hk43, hk32, hk21, hsum, _⟩ := sort_four_blocks block
      rw [Fintype.card_fin] at hsum
      have hk4_pos : 1 ≤ (blockFiber block i₄).card :=
        Finset.card_pos.mpr (hmin.isIndexedGallaiPartition.blockFiber_nonempty i₄)
      by_cases h8 : 8 ≤ (blockFiber block i₁).card + (blockFiber block i₂).card
      · exact book_of_two_blocks_sum_four hmin.isIndexedGallaiPartition hdisj h8
      have hk1_eq : (blockFiber block i₁).card = 4 := by omega
      have hk2_eq : (blockFiber block i₂).card = 3 := by omega
      have hk3_eq : (blockFiber block i₃).card = 3 := by omega
      have hk4_eq : (blockFiber block i₄).card = 3 := by omega
      by_cases hex_edge : ∃ (i : Fin 4) (_ : i = i₁ ∨ i = i₂ ∨ i = i₃) (u v : Fin 13)
          (huv : u ≠ v), block u = i ∧ block v = i ∧ (C.get u v huv = c₀ ∨ C.get u v huv = c₁)
      · obtain ⟨i, hi, u, v, huv, hbu, hbv, hcuv⟩ := hex_edge
        have hi_le : (blockFiber block i).card ≤ 4 := by
          rcases hi with rfl | rfl | rfl <;> omega
        exact book_of_internal_edge_four hmin.isIndexedGallaiPartition huv hbu hbv hcuv
          (by rw [Fintype.card_fin]; omega)
      · push Not at hex_edge
        have hc01 : c₀ ≠ c₁ := (hmin.exists_adj_both_colors (by decide : 3 ≤ 4)).1
        obtain ⟨c₂, _, _, hc2_uniq⟩ := third_fin_three hc01
        obtain ⟨a, b₁, b₂, hab₁, hab₂, hb12, d, ha_in, hb1_in, hb2_in, hd₁, hd₂⟩ :=
          exists_uniform_pair_fin_three B i₁ i₂ i₃ hdisj.1 hdisj.2.1 hdisj.2.2.2.1
        have ha_ge : 3 ≤ (blockFiber block a).card := by
          rcases ha_in with rfl | rfl | rfl <;> omega
        have hsum_set : (blockFiber block a).card + (blockFiber block b₁).card +
            (blockFiber block b₂).card = 10 := by
          rcases ha_in with rfl | rfl | rfl <;> rcases hb1_in with rfl | rfl | rfl <;>
            rcases hb2_in with rfl | rfl | rfl <;>
            first | exact absurd rfl hab₁ | exact absurd rfl hab₂ |
              exact absurd rfl hb12 | omega
        obtain ⟨u, hu, v, hv, huv⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < (blockFiber block a).card)
        have hbu := mem_blockFiber.mp hu; have hbv := mem_blockFiber.mp hv
        let Pa : Finset (Fin 13) := ((blockFiber block a).erase u).erase v
        let S : Finset (Fin 13) := Pa ∪ blockFiber block b₁ ∪ blockFiber block b₂
        have hdisj_ab1 : Disjoint Pa (blockFiber block b₁) :=
          (disjoint_blockFiber block hab₁).mono_left
            ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
        have hdisj_ab2 : Disjoint (Pa ∪ blockFiber block b₁) (blockFiber block b₂) :=
          Finset.disjoint_union_left.mpr
            ⟨(disjoint_blockFiber block hab₂).mono_left
              ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)),
             disjoint_blockFiber block hb12⟩
        have hS : 8 ≤ S.card := by
          rw [Finset.card_union_of_disjoint hdisj_ab2, Finset.card_union_of_disjoint hdisj_ab1,
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv⟩),
            Finset.card_erase_of_mem hu, Nat.sub_sub]
          omega
        have hc2_uv : C.get u v huv = c₂ :=
          hc2_uniq _ (hex_edge a ha_in u v huv hbu hbv).1 (hex_edge a ha_in u v huv hbu hbv).2
        let c_d : Fin 3 := if d = 0 then c₀ else c₁
        refine exists_copy_bookGraph_usesAtMostColors_two_of_finset huv hS (c₁ := c₂) (c₂ := c_d)
          (Or.inl hc2_uv) fun w hw ↦ ?_
        rcases Finset.mem_union.mp hw with hwab1 | hwb2
        · rcases Finset.mem_union.mp hwab1 with hwPa | hwb1
          · have hvw := (Finset.mem_erase.mp hwPa).1
            have huw := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hwPa)).1
            have hbw := mem_blockFiber.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hwPa))
            exact ⟨huw.symm, hvw.symm,
              Or.inl (hc2_uniq _ (hex_edge a ha_in u w huw.symm hbu hbw).1
                (hex_edge a ha_in u w huw.symm hbu hbw).2),
              Or.inl (hc2_uniq _ (hex_edge a ha_in v w hvw.symm hbv hbw).1
                (hex_edge a ha_in v w hvw.symm hbv hbw).2)⟩
          · have hbw := mem_blockFiber.mp hwb1
            have huw : u ≠ w := fun h ↦ hab₁ (hbu.symm.trans (h ▸ hbw))
            have hvw : v ≠ w := fun h ↦ hab₁ (hbv.symm.trans (h ▸ hbw))
            refine ⟨huw, hvw, Or.inr ?_, Or.inr ?_⟩
            · rw [hmin.isIndexedGallaiPartition.get_eq huw (by rw [hbu, hbw]; exact hab₁)]
              subst hbu hbw; rw [hd₁]
            · rw [hmin.isIndexedGallaiPartition.get_eq hvw (by rw [hbv, hbw]; exact hab₁)]
              subst hbv hbw; rw [hd₁]
        · have hbw := mem_blockFiber.mp hwb2
          have huw : u ≠ w := fun h ↦ hab₂ (hbu.symm.trans (h ▸ hbw))
          have hvw : v ≠ w := fun h ↦ hab₂ (hbv.symm.trans (h ▸ hbw))
          refine ⟨huw, hvw, Or.inr ?_, Or.inr ?_⟩
          · rw [hmin.isIndexedGallaiPartition.get_eq huw (by rw [hbu, hbw]; exact hab₂)]
            subst hbu hbw; rw [hd₂]
          · rw [hmin.isIndexedGallaiPartition.get_eq hvw (by rw [hbv, hbw]; exact hab₂)]
            subst hbv hbw; rw [hd₂]
    · refine exists_copy_bookGraph_usesAtMostColors_two_of_gt C hmin.isIndexedGallaiPartition ?_
      have : 2 * 13 < 5 * (13 - 8 + 1) := by decide
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ hk5)
  · have hlt := lt_weakenedGallaiRamseyNumber_of_avoid (by decide : 1 ≤ 2)
      (fig11Labeling.pullback (Fintype.equivFin (Option (Fin 11))).symm.toEmbedding)
      (fig11Labeling_isGallaiColoring.pullback _) fun f hf ↦ by
      obtain ⟨S, hScard, hSmem⟩ := TopEdgeLabeling.usesAtMostColors_iff.mp hf
      exact fig11_avoid_book_eight
        (copyCompEmb (Fintype.equivFin (Option (Fin 11))).symm.toEmbedding f)
        (TopEdgeLabeling.usesAtMostColors_iff.mpr ⟨S, hScard, fun u v huv ↦ hSmem u v huv⟩)
    rw [Fintype.card_option, Fintype.card_fin] at hlt
    exact hlt

end Papers.arxiv_2608_12673
