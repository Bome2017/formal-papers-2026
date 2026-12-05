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

public import Papers.arxiv_2608_12673.StructuralBounds
import PaperLib.Combinatorics.Ramsey.StahlMatching
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weakened Book Gallai–Ramsey Numbers `gr^3_2(B_9)` through `gr^3_2(B_{12})`

Formalizes shared Section 4 Ramsey-extension and blowup lower-bound helpers, together with the
exact weakened `3`-color Gallai–Ramsey numbers for `B_9`, `B_{10}`, `B_{11}`, and `B_{12}` from
Section 4 (`lines 570–745`) of *Weakened Gallai-Ramsey Numbers for Books* (`arXiv:2608.12673`).

## Main declarations

Inside `namespace Papers.arxiv_2608_12673`:
- `copy_pullback_usesAtMostColors`, `card_blockFiber_two_sum`, `card_subtype_ne_fin`,
  `usesAtMostColors_two_fin_three`, `lt_weakenedGallaiRamseyNumber_of_avoid_fintype`:
  finite partition, pullback, and avoidance helpers.
- `exists_copy_bookGraph_usesAtMostColors_two_of_le`: monotonicity in book size.
- `exists_copy_bookGraph_of_two_blocks_ramsey`: two-block Ramsey extension helper.
- `exists_copy_bookGraph_of_star_two_blocks_ramsey`,
  `exists_copy_bookGraph_of_star_two_blocks_cases`,
  `exists_copy_bookGraph_of_upper_two_blocks_cases`: star and upper-bound two-block reductions.
- `exists_twoColoring_induced_of_graph`, `exists_twoColoring_paleyThirteen_sub`,
  `redBlowup_lower_bound`: induced critical `2`-colorings and asymmetric red-`K_2` blowup bound.
- `weakenedGallaiRamseyNumber_bookGraph_nine`, `weakenedGallaiRamseyNumber_bookGraph_ten`,
  `weakenedGallaiRamseyNumber_bookGraph_eleven`, `weakenedGallaiRamseyNumber_bookGraph_twelve`:
  exact values `gr^3_2(B_9) = 15`, `gr^3_2(B_{10}) = 17`, `gr^3_2(B_{11}) = 19`,
  `gr^3_2(B_{12}) = 20`.

## Source correspondence & errata

Section 4 (`lines 570–745`) of `arXiv:2608.12673`
(`Weakened_Gallai-Ramsey_Numbers_for_Books_-_arXiv.tex`). Errata: none for `B_9`–`B_{12}`.
-/

public section

namespace Papers.arxiv_2608_12673

open SimpleGraph

private lemma eq_zero_or_one_fin_two (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

private lemma distinct_fin_three (r : Fin 3) : ∃ b g : Fin 3, r ≠ b ∧ r ≠ g ∧ b ≠ g := by
  fin_cases r <;> decide

private lemma third_fin_three {a b : Fin 3} (hab : a ≠ b) : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide

private lemma mem_fin_three_of_distinct {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (z : Fin 3) : z = a ∨ z = b ∨ z = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases z <;> simp_all

private def copyCompEmb {V V' W : Type*} {H : SimpleGraph W} {G : SimpleGraph V'}
    (emb : V' ↪ V) (f : Copy H G) : Copy H (⊤ : SimpleGraph V) :=
  ⟨⟨fun x ↦ emb (f x), fun huv ↦ emb.injective.ne (G.ne_of_adj (f.toHom.map_adj huv))⟩,
    emb.injective.comp f.injective⟩

/-- Pullback preservation for `UsesAtMostColors` along an embedding `emb : V' ↪ V`. -/
lemma copy_pullback_usesAtMostColors {V V' κ W : Type*} {H : SimpleGraph W}
    {C : TopEdgeLabeling V κ} (emb : V' ↪ V) {s : ℕ}
    (hf : ∃ f : Copy H (⊤ : SimpleGraph V'), (C.pullback emb).UsesAtMostColors f s) :
    ∃ g : Copy H (⊤ : SimpleGraph V), C.UsesAtMostColors g s := by
  obtain ⟨f, hf⟩ := hf
  obtain ⟨S, hScard, hSmem⟩ := TopEdgeLabeling.usesAtMostColors_iff.mp hf
  exact ⟨copyCompEmb emb f,
    TopEdgeLabeling.usesAtMostColors_iff.mpr ⟨S, hScard, fun u v huv ↦ hSmem u v huv⟩⟩

/-- Sum of the two block fiber sizes of any `Fin 2`-valued partition equals `Fintype.card V`. -/
lemma card_blockFiber_two_sum {V : Type*} [Fintype V] (block : V → Fin 2)
    {i j : Fin 2} (hij : i ≠ j) :
    (blockFiber block i).card + (blockFiber block j).card = Fintype.card V := by
  have htot := sum_card_blockFiber_eq block
  rw [Fin.sum_univ_two] at htot
  rcases eq_zero_or_one_fin_two i with rfl | rfl <;>
    rcases eq_zero_or_one_fin_two j with rfl | rfl <;> simp_all; omega

/-- Cardinality of `{v : Fin m // v ≠ x}` equals `m - 1`. -/
lemma card_subtype_ne_fin {m : ℕ} (x : Fin m) :
    Fintype.card {v : Fin m // v ≠ x} = m - 1 := by
  rw [Fintype.card_subtype, show Finset.univ.filter (fun v : Fin m ↦ v ≠ x) =
    Finset.univ.erase x from by ext v; simp [Finset.mem_erase, ne_comm],
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]

/-- Any `2`-color `bookGraph n` in a `3`-coloring lies in `labelGraph a ⊔ labelGraph b` for an
ordered pair `(a, b)` in `Fin 3`. -/
lemma usesAtMostColors_two_fin_three {V : Type*} {C : TopEdgeLabeling V (Fin 3)}
    {n : ℕ} (f : Copy (bookGraph n) (⊤ : SimpleGraph V)) (hf : C.UsesAtMostColors f 2) :
    ∃ a b : Fin 3, ((a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2)) ∧
      (C.labelGraph a ⊔ C.labelGraph b).Adj (f (.inl 0)) (f (.inl 1)) ∧
      ∀ j : Fin n,
        (C.labelGraph a ⊔ C.labelGraph b).Adj (f (.inl 0)) (f (.inr j)) ∧
        (C.labelGraph a ⊔ C.labelGraph b).Adj (f (.inl 1)) (f (.inr j)) := by
  classical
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
  have hedge : ∀ {u v : Fin 2 ⊕ Fin n}, (bookGraph n).Adj u v →
      (C.labelGraph a ⊔ C.labelGraph b).Adj (f u) (f v) := fun huv ↦ by
    rw [sup_adj, TopEdgeLabeling.labelGraph_adj, TopEdgeLabeling.labelGraph_adj]
    exact (hSab _ (hSmem _ _ huv)).elim
      (fun h ↦ Or.inl ⟨f.toHom.map_adj huv, h⟩) (fun h ↦ Or.inr ⟨f.toHom.map_adj huv, h⟩)
  exact ⟨a, b, hab, hedge (bookGraph_adj_inl.mpr (by decide)), fun j ↦
    ⟨hedge (bookGraph_adj_inl_inr 0 j), hedge (bookGraph_adj_inl_inr 1 j)⟩⟩

/-- Finite-type lower bound from an avoiding Gallai `t`-coloring on `V`. -/
lemma lt_weakenedGallaiRamseyNumber_of_avoid_fintype {V : Type*} [Fintype V]
    {t s : ℕ} (hs : 1 ≤ s) {W : Type*} [Finite W] {H : SimpleGraph W}
    (C : TopEdgeLabeling V (Fin t)) (hC : C.IsGallaiColoring)
    (havoid : ∀ f : Copy H (⊤ : SimpleGraph V), ¬ C.UsesAtMostColors f s) :
    Fintype.card V < weakenedGallaiRamseyNumber t s H := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  refine lt_weakenedGallaiRamseyNumber_of_avoid hs (C.pullback e.symm.toEmbedding)
    (hC.pullback _) fun f hf ↦ ?_
  obtain ⟨g, hg⟩ := copy_pullback_usesAtMostColors e.symm.toEmbedding ⟨f, hf⟩
  exact havoid g hg

/-! ### 1. Shared Section 4 Ramsey-Extension and Reduction Helpers -/

/-- Monotonicity of `2`-color `bookGraph n` containment in the page count `n`. -/
theorem exists_copy_bookGraph_usesAtMostColors_two_of_le {V κ : Type*}
    {C : TopEdgeLabeling V κ} {n n' : ℕ} (hn : n ≤ n')
    (h : ∃ f : Copy (bookGraph n') (⊤ : SimpleGraph V), C.UsesAtMostColors f 2) :
    ∃ g : Copy (bookGraph n) (⊤ : SimpleGraph V), C.UsesAtMostColors g 2 := by
  rw [exists_copy_bookGraph_usesAtMostColors_two_iff_isContained_sup] at h ⊢
  obtain ⟨c₁, c₂, ⟨f⟩⟩ := h
  refine ⟨c₁, c₂, ⟨⟨⟨f ∘ Sum.map id (Fin.castLE hn), fun {u v} huv ↦ ?_⟩, ?_⟩⟩⟩
  · refine f.toHom.map_adj ?_
    rcases u with u | u <;> rcases v with v | v
    · simpa [bookGraph_adj_inl] using huv
    · exact bookGraph_adj_inl_inr u (Fin.castLE hn v)
    · exact bookGraph_adj_inr_inl (Fin.castLE hn u) v
    · simp [bookGraph_adj_inr] at huv
  · exact f.injective.comp (Sum.map_injective.mpr ⟨Function.injective_id, Fin.castLE_injective hn⟩)

private lemma nat_card_block_eq {U : Type*} [Fintype U] {k : ℕ} (block : U → Fin k)
    (j : Fin k) : Nat.card {y : U // block y = j} = (blockFiber block j).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact congrArg Finset.card (Finset.ext fun v ↦ by simp [mem_blockFiber])

private lemma compl_labelGraph_edge_colors {V V' : Type*} {C : TopEdgeLabeling V (Fin 3)}
    (emb : V' ↪ V) {r b_col g_col : Fin 3} (hrb : r ≠ b_col) (hrg : r ≠ g_col)
    (hbg : b_col ≠ g_col) {a : ℕ} (f : Copy (bookGraph a) ((C.pullback emb).labelGraph g_col)ᶜ)
    {u v : Fin 2 ⊕ Fin a} (huv : (bookGraph a).Adj u v) :
    C.get (emb (f u)) (emb (f v)) ((copyCompEmb emb f).toHom.map_adj huv) = r ∨
      C.get (emb (f u)) (emb (f v)) ((copyCompEmb emb f).toHom.map_adj huv) = b_col := by
  have hadj := f.toHom.map_adj huv
  rw [compl_adj, TopEdgeLabeling.labelGraph_adj] at hadj
  have hcne : C.get (emb (f u)) (emb (f v)) ((copyCompEmb emb f).toHom.map_adj huv) ≠ g_col :=
    fun h ↦ hadj.2 ⟨hadj.1, h⟩
  rcases mem_fin_three_of_distinct hrb hrg hbg
      (C.get (emb (f u)) (emb (f v)) ((copyCompEmb emb f).toHom.map_adj huv)) with h | h | h
  exacts [Or.inl h, Or.inr h, False.elim (hcne h)]

/-- **Two-block Ramsey extension**: in a `3`-coloring with a `2`-block Gallai partition
`(X_i, X_j)`, if `r(B_a, B_b) ≤ |X_j|` and `n ≤ a + |X_i|` and `n ≤ b + |X_i|`, then the
coloring contains a `2`-color `B_n`. -/
theorem exists_copy_bookGraph_of_two_blocks_ramsey {V : Type*} [Fintype V]
    {n a b : ℕ} {C : TopEdgeLabeling V (Fin 3)} {block : V → Fin 2} {c₀ c₁ : Fin 3}
    {B : TopEdgeLabeling (Fin 2) (Fin 2)} (hP : C.IsIndexedGallaiPartition block c₀ c₁ B)
    {i j : Fin 2} (hij : i ≠ j)
    (hR : edgeRamseyNumber₂ (bookGraph a) (bookGraph b) ≤ (blockFiber block j).card)
    (ha : n ≤ a + (blockFiber block i).card) (hb : n ≤ b + (blockFiber block i).card) :
    ∃ f : Copy (bookGraph n) (⊤ : SimpleGraph V), C.UsesAtMostColors f 2 := by
  classical
  let r : Fin 3 := if B.get 0 1 (by decide) = 0 then c₀ else c₁
  obtain ⟨b_col, g_col, hrb, hrg, hbg⟩ := distinct_fin_three r
  let Vj := {v : V // block v = j}
  let embj : Vj ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hcard : edgeRamseyNumber₂ (bookGraph a) (bookGraph b) ≤ Nat.card Vj :=
    (nat_card_block_eq block j).symm ▸ hR
  have hcross : ∀ (u : Vj) (w : V), w ∈ blockFiber block i →
      ∃ huw : embj u ≠ w, C.get (embj u) w huw = r := fun u w hw ↦ by
    have hbw := mem_blockFiber.mp hw
    have huw : embj u ≠ w := fun h ↦ hij (hbw.symm.trans (h ▸ u.2))
    exact ⟨huw, isGallaiPartition_two_get_eq hP huw
      (by change block u.1 ≠ block w; rw [u.2, hbw]; exact hij.symm)⟩
  rcases isContained_or_compl_of_edgeRamseyNumber₂_le
      (G := ((C.pullback embj).labelGraph g_col)ᶜ) hcard with hf | hf
  · obtain ⟨f⟩ := hf
    refine exists_copy_bookGraph_usesAtMostColors_two_of_le ha
      (exists_copy_bookGraph_usesAtMostColors_two_extend (copyCompEmb embj f) (c₁ := r)
        (c₂ := b_col) (fun u v huv ↦ compl_labelGraph_edge_colors embj hrb hrg hbg f huv)
        (fun w hw x hfx ↦ hij ((mem_blockFiber.mp hw).symm.trans (hfx ▸ (f x).2)))
        fun w hw ↦ ?_)
    obtain ⟨h0, hc0⟩ := hcross (f (.inl 0)) w hw; obtain ⟨h1, hc1⟩ := hcross (f (.inl 1)) w hw
    exact ⟨h0, h1, Or.inl hc0, Or.inl hc1⟩
  · obtain ⟨f⟩ := hf; rw [compl_compl] at f
    refine exists_copy_bookGraph_usesAtMostColors_two_of_le hb
      (exists_copy_bookGraph_usesAtMostColors_two_extend (copyCompEmb embj f) (c₁ := r)
        (c₂ := g_col) (fun u v huv ↦
          Or.inr ((TopEdgeLabeling.labelGraph_adj (f u) (f v)).mp (f.toHom.map_adj huv)).2)
        (fun w hw x hfx ↦ hij ((mem_blockFiber.mp hw).symm.trans (hfx ▸ (f x).2)))
        fun w hw ↦ ?_)
    obtain ⟨h0, hc0⟩ := hcross (f (.inl 0)) w hw; obtain ⟨h1, hc1⟩ := hcross (f (.inl 1)) w hw
    exact ⟨h0, h1, Or.inl hc0, Or.inl hc1⟩

/-- **Star plus two-block Ramsey extension**: if vertex `x` has monochromatic star `r` and
`V \ {x}` has a `2`-block Gallai partition `(Y_i, Y_j)` satisfying
`r(B_a, B_b) ≤ |Y_j|`, `n ≤ a + |Y_i| + 1`, and `n ≤ b + |Y_i|`, then `C` contains a `2`-color
`B_n`. -/
theorem exists_copy_bookGraph_of_star_two_blocks_ramsey
    {m n a b : ℕ} {C : TopEdgeLabeling (Fin m) (Fin 3)}
    {x : Fin m} {r : Fin 3} (hx : ∀ (y : Fin m) (hy : x ≠ y), C.get x y hy = r)
    {block : {v : Fin m // v ≠ x} → Fin 2} {c₀ c₁ : Fin 3}
    {B : TopEdgeLabeling (Fin 2) (Fin 2)}
    (hP : (C.pullback ⟨Subtype.val, Subtype.val_injective⟩).IsIndexedGallaiPartition
      block c₀ c₁ B)
    {i j : Fin 2} (hij : i ≠ j)
    (hR : edgeRamseyNumber₂ (bookGraph a) (bookGraph b) ≤ (blockFiber block j).card)
    (ha : n ≤ a + (blockFiber block i).card + 1)
    (hb : n ≤ b + (blockFiber block i).card) :
    ∃ f : Copy (bookGraph n) (⊤ : SimpleGraph (Fin m)), C.UsesAtMostColors f 2 := by
  classical
  let embx : {v : Fin m // v ≠ x} ↪ Fin m := ⟨Subtype.val, Subtype.val_injective⟩
  let c' : Fin 3 := if B.get 0 1 (by decide) = 0 then c₀ else c₁
  obtain ⟨b_col, g_col, hrb, hrg, hbg, hcr_or_b⟩ :
      ∃ b_col g_col : Fin 3, r ≠ b_col ∧ r ≠ g_col ∧ b_col ≠ g_col ∧ (c' = r ∨ c' = b_col) := by
    by_cases hcr : c' = r
    · obtain ⟨b_col, g_col, h1, h2, h3⟩ := distinct_fin_three r
      exact ⟨b_col, g_col, h1, h2, h3, Or.inl hcr⟩
    · obtain ⟨g_col, hg1, hg2⟩ := third_fin_three (Ne.symm hcr)
      exact ⟨c', g_col, Ne.symm hcr, hg1.symm, hg2.symm, Or.inr rfl⟩
  let Yj := {y : {v : Fin m // v ≠ x} // block y = j}
  let embj : Yj ↪ Fin m := ⟨fun y ↦ y.1.1, fun _ _ h ↦ Subtype.ext (Subtype.ext h)⟩
  have hcard : edgeRamseyNumber₂ (bookGraph a) (bookGraph b) ≤ Nat.card Yj :=
    (nat_card_block_eq block j).symm ▸ hR
  have hcross_i : ∀ (y : Yj) (w : {v : Fin m // v ≠ x}), w ∈ blockFiber block i →
      ∃ hyw : embj y ≠ embx w, C.get (embj y) (embx w) hyw = c' := fun y w hw ↦ by
    have hbw := mem_blockFiber.mp hw
    have hyw' : y.1 ≠ w := fun h ↦ hij (hbw.symm.trans (h ▸ y.2))
    have hyw : embj y ≠ embx w := fun h ↦ hyw' (Subtype.ext h)
    exact ⟨hyw, isGallaiPartition_two_get_eq hP hyw' (by rw [y.2, hbw]; exact hij.symm)⟩
  rcases isContained_or_compl_of_edgeRamseyNumber₂_le
      (G := ((C.pullback embj).labelGraph g_col)ᶜ) hcard with hf | hf
  · obtain ⟨f⟩ := hf
    let S : Finset (Fin m) := insert x ((blockFiber block i).map embx)
    have hS_card : S.card = (blockFiber block i).card + 1 := by
      rw [Finset.card_insert_of_notMem (by simp [embx]), Finset.card_map]
    refine exists_copy_bookGraph_usesAtMostColors_two_of_le (by omega : n ≤ a + S.card)
      (exists_copy_bookGraph_usesAtMostColors_two_extend (copyCompEmb embj f) (c₁ := r)
        (c₂ := b_col) (fun u v huv ↦ compl_labelGraph_edge_colors embj hrb hrg hbg f huv)
        (fun w hw q hfq ↦ ?_) (fun w hw ↦ ?_))
    · rcases Finset.mem_insert.mp hw with hwx | hw'
      · subst hwx; exact (f q).1.2 hfq
      · obtain ⟨w', hw_mem, hweq⟩ := Finset.mem_map.mp hw'
        exact hij ((mem_blockFiber.mp hw_mem).symm.trans
          ((Subtype.ext (hweq.trans hfq.symm)) ▸ (f q).2))
    · rcases Finset.mem_insert.mp hw with hwx | hw'
      · subst hwx
        have h0 : (copyCompEmb embj f) (.inl 0) ≠ w := (f (.inl 0)).1.2
        have h1 : (copyCompEmb embj f) (.inl 1) ≠ w := (f (.inl 1)).1.2
        exact ⟨h0, h1, Or.inl ((EdgeLabeling.get_comm _ _ h0).trans (hx _ h0.symm)),
          Or.inl ((EdgeLabeling.get_comm _ _ h1).trans (hx _ h1.symm))⟩
      · obtain ⟨w', hw_mem, rfl⟩ := Finset.mem_map.mp hw'
        obtain ⟨h0, hc0⟩ := hcross_i (f (.inl 0)) w' hw_mem
        obtain ⟨h1, hc1⟩ := hcross_i (f (.inl 1)) w' hw_mem
        exact ⟨h0, h1, hc0 ▸ hcr_or_b, hc1 ▸ hcr_or_b⟩
  · obtain ⟨f⟩ := hf; rw [compl_compl] at f
    let S : Finset (Fin m) := (blockFiber block i).map embx
    have hS_card : S.card = (blockFiber block i).card := Finset.card_map _
    refine exists_copy_bookGraph_usesAtMostColors_two_of_le (by omega : n ≤ b + S.card)
      (exists_copy_bookGraph_usesAtMostColors_two_extend (copyCompEmb embj f) (c₁ := c')
        (c₂ := g_col) (fun u v huv ↦
          Or.inr ((TopEdgeLabeling.labelGraph_adj (f u) (f v)).mp (f.toHom.map_adj huv)).2)
        (fun w hw q hfq ↦ by
          obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp hw
          exact hij ((mem_blockFiber.mp hw').symm.trans ((Subtype.ext hfq) ▸ (f q).2)))
        fun w hw ↦ by
          obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp hw
          obtain ⟨h0, hc0⟩ := hcross_i (f (.inl 0)) w' hw'
          obtain ⟨h1, hc1⟩ := hcross_i (f (.inl 1)) w' hw'
          exact ⟨h0, h1, Or.inl hc0, Or.inl hc1⟩)

private lemma exists_ordered_two_blocks {V : Type*} [Fintype V] (block : V → Fin 2) :
    ∃ i j : Fin 2, i ≠ j ∧ (blockFiber block j).card ≤ (blockFiber block i).card := by
  by_cases h : (blockFiber block 1).card ≤ (blockFiber block 0).card
  · exact ⟨0, 1, by decide, h⟩
  · exact ⟨1, 0, by decide, by omega⟩

/-- **Star reduction helper**: given a vertex `x` with a monochromatic star in `C`, reduces
finding a `2`-color `bookGraph n` in `C` to `2`-block Gallai partitions `(Y_i, Y_j)` on
`V \ {x}` with `2 ≤ |Y_j| ≤ |Y_i| < n`. -/
theorem exists_copy_bookGraph_of_star_two_blocks_cases
    {m n : ℕ} (hn : 6 ≤ n) (hm5 : 5 * n - 1 ≤ 3 * m)
    (hgt : 2 * (m - 1) < 5 * (m - 1 - n + 1)) (hm2 : n ≤ m - 2)
    (C : TopEdgeLabeling (Fin m) (Fin 3)) (hC : C.IsGallaiColoring)
    (x : Fin m) (r : Fin 3) (hx : ∀ (y : Fin m) (hy : x ≠ y), C.get x y hy = r)
    (hcase : ∀ (block : {v : Fin m // v ≠ x} → Fin 2) (c₀ c₁ : Fin 3)
      (B : TopEdgeLabeling (Fin 2) (Fin 2)),
      (C.pullback ⟨Subtype.val, Subtype.val_injective⟩).IsIndexedGallaiPartition
        block c₀ c₁ B →
      ∀ (i j : Fin 2), i ≠ j →
        (blockFiber block j).card ≤ (blockFiber block i).card →
        (blockFiber block i).card < n → 2 ≤ (blockFiber block j).card →
        (blockFiber block i).card + (blockFiber block j).card = m - 1 →
        ∃ f : Copy (bookGraph n) (⊤ : SimpleGraph (Fin m)), C.UsesAtMostColors f 2) :
    ∃ f : Copy (bookGraph n) (⊤ : SimpleGraph (Fin m)), C.UsesAtMostColors f 2 := by
  classical
  let embx : {v : Fin m // v ≠ x} ↪ Fin m := ⟨Subtype.val, Subtype.val_injective⟩
  let C' : TopEdgeLabeling {v : Fin m // v ≠ x} (Fin 3) := C.pullback embx
  have hcard' : Fintype.card {v : Fin m // v ≠ x} = m - 1 := card_subtype_ne_fin x
  obtain ⟨k', block', d₀, d₁, B', hmin'⟩ :=
    TopEdgeLabeling.IsGallaiColoring.exists_isMinimalIndexedGallaiPartition
      (hC.pullback embx) (by omega)
  have hP' := hmin'.isIndexedGallaiPartition; have hk2 := hP'.two_le
  have hk3 := hmin'.card_ne_three
  rcases (by omega : k' = 2 ∨ k' = 4 ∨ 5 ≤ k') with rfl | rfl | hk5
  · obtain ⟨i, j, hij, hle⟩ := exists_ordered_two_blocks block'
    have hsum : (blockFiber block' i).card + (blockFiber block' j).card = m - 1 :=
      (card_blockFiber_two_sum block' hij).trans hcard'
    by_cases hj1 : (blockFiber block' j).card = 1
    · obtain ⟨y, hy⟩ := hP'.blockFiber_nonempty j; have hby := mem_blockFiber.mp hy
      let c' := if B'.get 0 1 (by decide) = 0 then d₀ else d₁
      refine exists_copy_bookGraph_usesAtMostColors_two_of_finset y.2.symm
        (S := (blockFiber block' i).map embx) (by rw [Finset.card_map]; omega)
        (c₁ := r) (c₂ := c') (Or.inl (hx y.1 y.2.symm)) fun w hw ↦ ?_
      obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp hw
      have hbw' := mem_blockFiber.mp hw'
      have hyw' : y ≠ w' := fun h ↦ hij (hbw'.symm.trans (h ▸ hby))
      exact ⟨w'.2.symm, fun h ↦ hyw' (Subtype.ext h), Or.inl (hx w'.1 w'.2.symm),
        Or.inr (isGallaiPartition_two_get_eq hP' hyw' (by rw [hby, hbw']; exact hij.symm))⟩
    · have hj2 : 2 ≤ (blockFiber block' j).card := by
        have := Finset.card_pos.mpr (hP'.blockFiber_nonempty j); omega
      by_cases hi_ge : n ≤ (blockFiber block' i).card
      · exact copy_pullback_usesAtMostColors embx
          (exists_copy_bookGraph_usesAtMostColors_two_of_isGallaiPartition_two hP' hij hi_ge hj2)
      · exact hcase block' d₀ d₁ B' hP' i j hij hle (by omega) hj2 hsum
  · exact exists_copy_bookGraph_usesAtMostColors_two_of_monochromatic_star_four
      hn hm5 C x r hx hmin'
  · let e : {v : Fin m // v ≠ x} ≃ Fin (m - 1) := (Fintype.equivFin _).trans (finCongr hcard')
    have hP'' : (C'.pullback e.symm.toEmbedding).IsIndexedGallaiPartition
        (block' ∘ e.symm) d₀ d₁ B' :=
      TopEdgeLabeling.isIndexedGallaiPartition_iff.mpr
        ⟨hP'.two_le, hP'.surjective.comp e.symm.surjective,
          fun {u v} huv hb ↦ hP'.get_eq (e.symm.injective.ne huv) hb⟩
    exact copy_pullback_usesAtMostColors embx (copy_pullback_usesAtMostColors e.symm.toEmbedding
      (exists_copy_bookGraph_usesAtMostColors_two_of_gt _ hP''
        (lt_of_lt_of_le hgt (Nat.mul_le_mul_right _ hk5))))

/-- **Top-level upper-bound reduction**: reduces proving `K_m →_2^3 B_n` (when `6 ≤ n`,
`5n ≤ 3m`, `2m < 5(m - n + 1)`, `2(m - 1) < 5(m - n)`, `n ≤ m - 2`) to `2`-block partitions of
`Fin m` with `2 ≤ |X_j| ≤ |X_i| < n` and star-plus-`2`-block partitions of `V \ {x}` with
`2 ≤ |Y_j| ≤ |Y_i| < n`. -/
theorem exists_copy_bookGraph_of_upper_two_blocks_cases
    {m n : ℕ} (hn : 6 ≤ n) (hm3 : 5 * n ≤ 3 * m)
    (hgt1 : 2 * m < 5 * (m - n + 1)) (hgt2 : 2 * (m - 1) < 5 * (m - 1 - n + 1))
    (hm2 : n ≤ m - 2) (C : TopEdgeLabeling (Fin m) (Fin 3)) (hC : C.IsGallaiColoring)
    (h2 : ∀ (block : Fin m → Fin 2) (c₀ c₁ : Fin 3) (B : TopEdgeLabeling (Fin 2) (Fin 2)),
      C.IsIndexedGallaiPartition block c₀ c₁ B → ∀ (i j : Fin 2), i ≠ j →
        (blockFiber block j).card ≤ (blockFiber block i).card →
        (blockFiber block i).card < n → 2 ≤ (blockFiber block j).card →
        (blockFiber block i).card + (blockFiber block j).card = m →
        ∃ f : Copy (bookGraph n) (⊤ : SimpleGraph (Fin m)), C.UsesAtMostColors f 2)
    (hstar2 : ∀ (x : Fin m) (r : Fin 3), (∀ (y : Fin m) (hy : x ≠ y), C.get x y hy = r) →
      ∀ (block : {v : Fin m // v ≠ x} → Fin 2) (c₀ c₁ : Fin 3)
        (B : TopEdgeLabeling (Fin 2) (Fin 2)),
        (C.pullback ⟨Subtype.val, Subtype.val_injective⟩).IsIndexedGallaiPartition
          block c₀ c₁ B →
        ∀ (i j : Fin 2), i ≠ j →
          (blockFiber block j).card ≤ (blockFiber block i).card →
          (blockFiber block i).card < n → 2 ≤ (blockFiber block j).card →
          (blockFiber block i).card + (blockFiber block j).card = m - 1 →
          ∃ f : Copy (bookGraph n) (⊤ : SimpleGraph (Fin m)), C.UsesAtMostColors f 2) :
    ∃ f : Copy (bookGraph n) (⊤ : SimpleGraph (Fin m)), C.UsesAtMostColors f 2 := by
  classical
  have hm_ge : 2 ≤ Fintype.card (Fin m) := by rw [Fintype.card_fin]; omega
  obtain ⟨k, block, c₀, c₁, B, hmin⟩ :=
    TopEdgeLabeling.IsGallaiColoring.exists_isMinimalIndexedGallaiPartition hC hm_ge
  have hP := hmin.isIndexedGallaiPartition; have hk2 := hP.two_le
  have hk3 := hmin.card_ne_three
  rcases (by omega : k = 2 ∨ k = 4 ∨ 5 ≤ k) with rfl | rfl | hk5
  · obtain ⟨i, j, hij, hle⟩ := exists_ordered_two_blocks block
    by_cases hj1 : (blockFiber block j).card = 1
    · obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hj1
      have hbx : block x = j := mem_blockFiber.mp (hx_eq ▸ Finset.mem_singleton_self x)
      let r : Fin 3 := if B.get 0 1 (by decide) = 0 then c₀ else c₁
      have hx_star : ∀ (y : Fin m) (hy : x ≠ y), C.get x y hy = r := fun y hy ↦ by
        have hby : block y ≠ j := fun h ↦
          hy (Finset.mem_singleton.mp (hx_eq ▸ mem_blockFiber.mpr h)).symm
        exact isGallaiPartition_two_get_eq hP hy (by rw [hbx]; exact hby.symm)
      exact exists_copy_bookGraph_of_star_two_blocks_cases hn (by omega) hgt2 hm2 C hC x r
        hx_star (hstar2 x r hx_star)
    · have hj2 : 2 ≤ (blockFiber block j).card := by
        have := Finset.card_pos.mpr (hP.blockFiber_nonempty j); omega
      by_cases hi_ge : n ≤ (blockFiber block i).card
      · exact exists_copy_bookGraph_usesAtMostColors_two_of_isGallaiPartition_two hP hij hi_ge hj2
      · have hsum : (blockFiber block i).card + (blockFiber block j).card = m := by
          simpa [Fintype.card_fin] using card_blockFiber_two_sum block hij
        exact h2 block c₀ c₁ B hP i j hij hle (by omega) hj2 hsum
  · exact exists_copy_bookGraph_usesAtMostColors_two_of_order_four hm3 C hP
  · exact exists_copy_bookGraph_usesAtMostColors_two_of_gt C hP
      (lt_of_lt_of_le hgt1 (Nat.mul_le_mul_right _ hk5))

/-! ### 2. Induced Critical 2-Colorings and Asymmetric Red-`K_2` Blowup Lower Bound -/

/-- Restricting a `2`-coloring represented by a graph `H` along an embedding `emb : Fin k ↪ V`
preserves `bookGraph n`-freeness and upper degree bounds in both colors. -/
theorem exists_twoColoring_induced_of_graph {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {k n d : ℕ} (emb : Fin k ↪ V)
    (hfree : (bookGraph n).Free H) (hfreec : (bookGraph n).Free Hᶜ)
    (hdeg : ∀ v : V, H.degree v ≤ d) (hdegc : ∀ v : V, Hᶜ.degree v ≤ d) :
    ∃ C : TopEdgeLabeling (Fin k) (Fin 2),
      (∀ i : Fin 2, (bookGraph n).Free (C.labelGraph i)) ∧
      (∀ (i : Fin 2) (s : ℕ), d ≤ s → (starGraph (0 : Fin (s + 2))).Free (C.labelGraph i)) := by
  classical
  let G : SimpleGraph (Fin k) := H.comap emb
  let C : TopEdgeLabeling (Fin k) (Fin 2) := G.toTopEdgeLabeling
  have h1 : C.labelGraph 1 = G := toTopEdgeLabeling_labelGraph G
  have h0 : C.labelGraph 0 = Gᶜ := toTopEdgeLabeling_labelGraph_compl G
  have hcompl : Gᶜ = Hᶜ.comap emb := by
    ext u v; simp only [G, compl_adj, comap_adj, ne_eq, emb.injective.ne_iff]
  have hfree_comap : ∀ {H₀ : SimpleGraph V}, (bookGraph n).Free H₀ →
      (bookGraph n).Free (H₀.comap emb) := fun hF ⟨f⟩ ↦
    hF ⟨⟨⟨fun x ↦ emb (f x), fun huv ↦ f.toHom.map_adj huv⟩, emb.injective.comp f.injective⟩⟩
  have hdeg_comap : ∀ {H₀ : SimpleGraph V} [DecidableRel H₀.Adj],
      (∀ v : V, H₀.degree v ≤ d) → ∀ x : Fin k, (H₀.comap emb).degree x ≤ d := by
    intro H₀ _ hd x; rw [← card_neighborFinset_eq_degree]
    have hcard := Finset.card_le_card_of_injOn emb
      (s := (H₀.comap emb).neighborFinset x) (t := H₀.neighborFinset (emb x))
      (fun y hy ↦ by rw [Finset.mem_coe, mem_neighborFinset] at hy ⊢; exact hy)
      (fun _ _ _ _ h ↦ emb.injective h)
    rw [card_neighborFinset_eq_degree] at hcard; exact hcard.trans (hd (emb x))
  refine ⟨C, fun i ↦ ?_, fun i s hs ↦ ?_⟩
  · rcases eq_zero_or_one_fin_two i with rfl | rfl
    · rw [h0, hcompl]; exact hfree_comap hfreec
    · rw [h1]; exact hfree_comap hfree
  · rw [Free, starGraph_isContained_iff_exists_le_degree]; rintro ⟨x, hx⟩
    rw [← card_neighborFinset_eq_degree] at hx
    have hle : ((C.labelGraph i).neighborFinset x).card ≤ d := by
      rcases eq_zero_or_one_fin_two i with rfl | rfl
      · refine (Finset.card_le_card fun y hy ↦ ?_).trans
          ((card_neighborFinset_eq_degree (Hᶜ.comap emb) x).symm ▸ hdeg_comap hdegc x)
        rw [mem_neighborFinset] at hy ⊢; rwa [h0, hcompl] at hy
      · refine (Finset.card_le_card fun y hy ↦ ?_).trans
          ((card_neighborFinset_eq_degree (H.comap emb) x).symm ▸ hdeg_comap hdeg x)
        rw [mem_neighborFinset] at hy ⊢; rwa [h1] at hy
    omega

/-- Any `k ≤ 13` induced subcoloring of `paleyThirteen` avoids monochromatic `B_3` and has
max degree `≤ 6` in both colors. -/
theorem exists_twoColoring_paleyThirteen_sub {k : ℕ} (hk : k ≤ 13) :
    ∃ C : TopEdgeLabeling (Fin k) (Fin 2),
      (∀ i : Fin 2, (bookGraph 3).Free (C.labelGraph i)) ∧
      (∀ (i : Fin 2) (s : ℕ), 6 ≤ s → (starGraph (0 : Fin (s + 2))).Free (C.labelGraph i)) := by
  let emb : Fin k ↪ ZMod 13 := ⟨fun x ↦ (x.1 : ZMod 13), fun x y h ↦ by
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hv
    exact Fin.ext hv⟩
  have hd : ∀ v : ZMod 13, paleyThirteen.degree v ≤ 6 :=
    fun v ↦ (isRegularOfDegree_paleyThirteen v).le
  have hdc : ∀ v : ZMod 13, paleyThirteenᶜ.degree v ≤ 6 := fun v ↦ by
    rw [degree_compl, ZMod.card, isRegularOfDegree_paleyThirteen v]
  exact exists_twoColoring_induced_of_graph emb bookFree_paleyThirteen
    bookFree_compl_paleyThirteen hd hdc

private def redBlowupColoring {k₁ k₂ : ℕ} (C₁ : TopEdgeLabeling (Fin k₁) (Fin 2))
    (C₂ : TopEdgeLabeling (Fin k₂) (Fin 2)) : TopEdgeLabeling (Fin k₁ ⊕ Fin k₂) (Fin 3) :=
  EdgeLabeling.mk
    (fun u v huv ↦ match u, v with
      | .inl a, .inl b => if C₁.get a b (fun h ↦ huv (congrArg Sum.inl h)) = 0 then 1 else 2
      | .inr a, .inr b => if C₂.get a b (fun h ↦ huv (congrArg Sum.inr h)) = 0 then 1 else 2
      | _, _ => 0)
    (fun u v huv ↦ by
      rcases u with a | a <;> rcases v with b | b <;> first
        | rfl
        | exact congrArg (fun x ↦ if x = 0 then (1 : Fin 3) else 2)
            (EdgeLabeling.get_comm _ _ _))

private lemma redBlowupColoring_isGallai {k₁ k₂ : ℕ} (C₁ : TopEdgeLabeling (Fin k₁) (Fin 2))
    (C₂ : TopEdgeLabeling (Fin k₂) (Fin 2)) : (redBlowupColoring C₁ C₂).IsGallaiColoring := by
  rw [TopEdgeLabeling.isGallaiColoring_iff]; intro x y z _ _ _
  rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;>
    simp only [redBlowupColoring, EdgeLabeling.get_mk] <;> split_ifs <;> simp

private lemma redBlowup_adj_same {k₁ k₂ k : ℕ} (C₁ : TopEdgeLabeling (Fin k₁) (Fin 2))
    (C₂ : TopEdgeLabeling (Fin k₂) (Fin 2)) (C₀ : TopEdgeLabeling (Fin k) (Fin 2))
    (emb : Fin k ↪ Fin k₁ ⊕ Fin k₂) (i : Fin 2)
    (hemb : ∀ x y (h : x ≠ y), (redBlowupColoring C₁ C₂).get (emb x) (emb y)
      (emb.injective.ne h) = if C₀.get x y h = 0 then 1 else 2) {x y : Fin k}
    (hadj : ((redBlowupColoring C₁ C₂).labelGraph 0 ⊔
      (redBlowupColoring C₁ C₂).labelGraph (if i = 0 then 1 else 2)).Adj (emb x) (emb y)) :
    (C₀.labelGraph i).Adj x y := by
  have hne : x ≠ y := fun h ↦
    ((redBlowupColoring C₁ C₂).labelGraph 0 ⊔ _).ne_of_adj hadj (congrArg emb h)
  refine (TopEdgeLabeling.labelGraph_adj x y).mpr ⟨hne, ?_⟩
  rcases (sup_adj ..).mp hadj with h | h <;>
    obtain ⟨_, hc⟩ := (TopEdgeLabeling.labelGraph_adj (emb x) (emb y)).mp h <;>
    rw [hemb x y hne] at hc
  · split_ifs at hc <;> cases hc
  · rcases eq_zero_or_one_fin_two i with rfl | rfl <;>
      rcases eq_zero_or_one_fin_two (C₀.get x y hne) with h0 | h0 <;> simp_all

private lemma redBlowup_same_book {k : ℕ} {V' : Type*} {G : SimpleGraph (Fin k)}
    {G' : SimpleGraph V'} (emb : Fin k ↪ V') {a : ℕ} (ha : 1 ≤ a) (hb : (bookGraph a).Free G)
    (hadj : ∀ {x y : Fin k}, G'.Adj (emb x) (emb y) → G.Adj x y)
    {ux vx : Fin k} (huv : G'.Adj (emb ux) (emb vx)) {S : Finset V'}
    (hS : ∀ w ∈ S, ∃ z, w = emb z ∧ G'.Adj (emb ux) (emb z) ∧ G'.Adj (emb vx) (emb z)) :
    S.card ≤ a - 1 := by
  classical
  have hcn : (G.neighborFinset ux ∩ G.neighborFinset vx).card ≤ a - 1 :=
    Nat.le_sub_one_of_lt ((card_inter_neighborFinset_le_bookSize (hadj huv)).trans_lt
      ((free_bookGraph_iff ha).mp hb))
  have hsub : S ⊆ (G.neighborFinset ux ∩ G.neighborFinset vx).image emb := fun w hw ↦ by
    obtain ⟨z, rfl, h1, h2⟩ := hS w hw
    exact Finset.mem_image.mpr ⟨z, Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset ux z).mpr (hadj h1), (G.mem_neighborFinset vx z).mpr (hadj h2)⟩, rfl⟩
  exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans hcn

private lemma card_image_erase_two_le {k : ℕ} {V' : Type*} (emb : Fin k ↪ V')
    {S : Finset V'} {ux vx : Fin k} (huv : ux ≠ vx)
    (hsub : ∀ w ∈ S, ∃ w', w = emb w' ∧ w' ≠ ux ∧ w' ≠ vx) : S.card ≤ k - 2 := by
  classical
  have h : S ⊆ ((Finset.univ.erase ux).erase vx).image emb := fun w hw ↦ by
    obtain ⟨w', rfl, h1, h2⟩ := hsub w hw
    exact Finset.mem_image.mpr ⟨w', Finset.mem_erase.mpr
      ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩⟩, rfl⟩
  refine (Finset.card_le_card h).trans (Finset.card_image_le.trans_eq ?_)
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ vx⟩),
    Finset.card_erase_of_mem (Finset.mem_univ ux), Finset.card_univ, Fintype.card_fin, Nat.sub_sub]

/-- **Asymmetric red-`K_2` blowup lower bound**: replacing the two vertices of a red `K_2` by
`2`-colorings `C₁` (`k₁` vertices, `B_{a₁}`-free, degree `≤ d₁`) and `C₂` (`k₂` vertices,
`B_{a₂}`-free, degree `≤ d₂`) yields `k₁ + k₂ + 1 ≤ gr^t_2(B_m)` whenever `m` strictly exceeds
`d₁ + d₂`, `a₁ - 1 + k₂`, `a₂ - 1 + k₁`, `k₁ - 2`, and `k₂ - 2`. -/
theorem redBlowup_lower_bound {k₁ k₂ a₁ a₂ d₁ d₂ m t : ℕ}
    (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) (ht : 3 ≤ t)
    (C₁ : TopEdgeLabeling (Fin k₁) (Fin 2)) (C₂ : TopEdgeLabeling (Fin k₂) (Fin 2))
    (hb₁ : ∀ i : Fin 2, (bookGraph a₁).Free (C₁.labelGraph i))
    (hb₂ : ∀ i : Fin 2, (bookGraph a₂).Free (C₂.labelGraph i))
    (hs₁ : ∀ i : Fin 2, (starGraph (0 : Fin (d₁ + 2))).Free (C₁.labelGraph i))
    (hs₂ : ∀ i : Fin 2, (starGraph (0 : Fin (d₂ + 2))).Free (C₂.labelGraph i))
    (h12 : d₁ + d₂ < m) (h1k : a₁ - 1 + k₂ < m) (h2k : a₂ - 1 + k₁ < m)
    (hk₁ : k₁ - 2 < m) (hk₂ : k₂ - 2 < m) :
    k₁ + k₂ + 1 ≤ weakenedGallaiRamseyNumber t 2 (bookGraph m) := by
  refine le_trans ?_
    (weakenedGallaiRamseyNumber_mono_palette (by decide : 1 ≤ 2) ht (bookGraph m))
  classical
  let C' := redBlowupColoring C₁ C₂
  have hlt := lt_weakenedGallaiRamseyNumber_of_avoid_fintype (by decide : 1 ≤ 2) C'
    (redBlowupColoring_isGallai C₁ C₂) fun g hg ↦ by
    obtain ⟨a, b, hab, huv, hadj⟩ := usesAtMostColors_two_fin_three g hg
    let S : Finset (Fin k₁ ⊕ Fin k₂) := Finset.univ.image (fun j : Fin m ↦ g (.inr j))
    have hS_card : S.card = m := (Finset.card_image_of_injective _
      (fun _ _ h ↦ Sum.inr.inj (g.injective h))).trans (Finset.card_fin m)
    have hS : ∀ w ∈ S, (C'.labelGraph a ⊔ C'.labelGraph b).Adj (g (.inl 0)) w ∧
        (C'.labelGraph a ⊔ C'.labelGraph b).Adj (g (.inl 1)) w := fun w hw ↦ by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hw; exact hadj j
    have h_one_two : ∀ x y : Fin k₁ ⊕ Fin k₂, (C'.labelGraph 1 ⊔ C'.labelGraph 2).Adj x y →
        (∃ x' y', x = .inl x' ∧ y = .inl y') ∨ (∃ x' y', x = .inr x' ∧ y = .inr y') := by
      intro x y hxy
      rcases (sup_adj ..).mp hxy with h | h <;>
        obtain ⟨_, hc⟩ := (TopEdgeLabeling.labelGraph_adj x y).mp h <;>
        rcases x with x' | x' <;> rcases y with y' | y' <;>
        simp only [C', redBlowupColoring, EdgeLabeling.get_mk] at hc
      all_goals try exact False.elim (by omega)
      exacts [Or.inl ⟨x', y', rfl, rfl⟩, Or.inr ⟨x', y', rfl, rfl⟩,
        Or.inl ⟨x', y', rfl, rfl⟩, Or.inr ⟨x', y', rfl, rfl⟩]
    have case_zero : ∀ (i : Fin 2) (u v : Fin k₁ ⊕ Fin k₂),
        (C'.labelGraph 0 ⊔ C'.labelGraph (if i = 0 then 1 else 2)).Adj u v →
        (∀ w ∈ S, (C'.labelGraph 0 ⊔ C'.labelGraph (if i = 0 then 1 else 2)).Adj u w ∧
          (C'.labelGraph 0 ⊔ C'.labelGraph (if i = 0 then 1 else 2)).Adj v w) → False := by
      intro i u v huv_i hS_i
      have hdeg {k₀ d₀ : ℕ} (C₀ : TopEdgeLabeling (Fin k₀) (Fin 2))
          (hs₀ : (starGraph (0 : Fin (d₀ + 2))).Free (C₀.labelGraph i)) (x : Fin k₀) :
          (C₀.labelGraph i).degree x ≤ d₀ := by
        rw [Free, starGraph_isContained_iff_exists_le_degree] at hs₀
        push Not at hs₀; have := hs₀ x; omega
      let SL := S.filter (fun w : Fin k₁ ⊕ Fin k₂ ↦ w.isLeft)
      let SR := S.filter (fun w : Fin k₁ ⊕ Fin k₂ ↦ ¬ w.isLeft)
      have hsum : SL.card + SR.card = S.card :=
        Finset.card_filter_add_card_filter_not (s := S) (p := fun w : Fin k₁ ⊕ Fin k₂ ↦ w.isLeft)
      have hSL_le : SL.card ≤ k₁ := by
        have h : SL ⊆ Finset.univ.image (Sum.inl : Fin k₁ → _) := fun w hw ↦ by
          rcases w with z | z <;> [exact Finset.mem_image_of_mem _ (Finset.mem_univ z);
            exact absurd (Finset.mem_filter.mp hw).2 (by simp)]
        exact (Finset.card_le_card h).trans (Finset.card_image_le.trans (by simp))
      have hSR_le : SR.card ≤ k₂ := by
        have h : SR ⊆ Finset.univ.image (Sum.inr : Fin k₂ → _) := fun w hw ↦ by
          rcases w with z | z <;> [exact absurd (Finset.mem_filter.mp hw).2 (by simp);
            exact Finset.mem_image_of_mem _ (Finset.mem_univ z)]
        exact (Finset.card_le_card h).trans (Finset.card_image_le.trans (by simp))
      have adjL {x y : Fin k₁} := redBlowup_adj_same C₁ C₂ C₁
        ⟨Sum.inl, Sum.inl_injective⟩ i (fun _ _ _ ↦ rfl) (x := x) (y := y)
      have adjR {x y : Fin k₂} := redBlowup_adj_same C₁ C₂ C₂
        ⟨Sum.inr, Sum.inr_injective⟩ i (fun _ _ _ ↦ rfl) (x := x) (y := y)
      have hmix (ux : Fin k₁) (vx : Fin k₂) (hm : ∀ w ∈ S,
          (C'.labelGraph 0 ⊔ C'.labelGraph (if i = 0 then 1 else 2)).Adj (.inl ux) w ∧
            (C'.labelGraph 0 ⊔ C'.labelGraph (if i = 0 then 1 else 2)).Adj (.inr vx) w) :
          SL.card ≤ (C₁.labelGraph i).degree ux ∧ SR.card ≤ (C₂.labelGraph i).degree vx := by
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
        have hL : SL ⊆ ((C₁.labelGraph i).neighborFinset ux).image Sum.inl := fun w hw ↦ by
          rcases w with z | z
          · exact Finset.mem_image.mpr ⟨z, ((C₁.labelGraph i).mem_neighborFinset ux z).mpr
              (adjL (hm (.inl z) (Finset.mem_filter.mp hw).1).1), rfl⟩
          · exact absurd (Finset.mem_filter.mp hw).2 (by simp)
        have hR : SR ⊆ ((C₂.labelGraph i).neighborFinset vx).image Sum.inr := fun w hw ↦ by
          rcases w with z | z
          · exact absurd (Finset.mem_filter.mp hw).2 (by simp)
          · exact Finset.mem_image.mpr ⟨z, ((C₂.labelGraph i).mem_neighborFinset vx z).mpr
              (adjR (hm (.inr z) (Finset.mem_filter.mp hw).1).2), rfl⟩
        exact ⟨(Finset.card_le_card hL).trans Finset.card_image_le,
          (Finset.card_le_card hR).trans Finset.card_image_le⟩
      rcases u with ux | ux <;> rcases v with vx | vx
      · have hle := redBlowup_same_book ⟨Sum.inl, Sum.inl_injective⟩ ha₁ (hb₁ i)
          (fun h ↦ adjL h) huv_i (S := SL) fun w hw ↦ by
          rcases w with z | z <;> [exact ⟨z, rfl, hS_i (.inl z) (Finset.mem_filter.mp hw).1⟩;
            exact absurd (Finset.mem_filter.mp hw).2 (by simp)]
        omega
      · obtain ⟨_, _⟩ := hmix ux vx hS_i; have := hdeg C₁ (hs₁ i) ux; have := hdeg C₂ (hs₂ i) vx
        omega
      · obtain ⟨_, _⟩ := hmix vx ux (fun w hw ↦ (hS_i w hw).symm)
        have := hdeg C₁ (hs₁ i) vx; have := hdeg C₂ (hs₂ i) ux; omega
      · have hle := redBlowup_same_book ⟨Sum.inr, Sum.inr_injective⟩ ha₂ (hb₂ i)
          (fun h ↦ adjR h) huv_i (S := SR) fun w hw ↦ by
          rcases w with z | z <;> [exact absurd (Finset.mem_filter.mp hw).2 (by simp);
            exact ⟨z, rfl, hS_i (.inr z) (Finset.mem_filter.mp hw).1⟩]
        omega
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact case_zero 0 (g (.inl 0)) (g (.inl 1)) huv hS
    · exact case_zero 1 (g (.inl 0)) (g (.inl 1)) huv hS
    · let G12 := C'.labelGraph 1 ⊔ C'.labelGraph 2
      have case12 {k₀ : ℕ} (emb : Fin k₀ ↪ Fin k₁ ⊕ Fin k₂) (hk₀ : k₀ - 2 < m) (ux vx : Fin k₀)
          (hu : g (.inl 0) = emb ux) (hv : g (.inl 1) = emb vx)
          (hemb : ∀ w, G12.Adj (emb ux) w → ∃ w', w = emb w') : False := by
        have hne : ux ≠ vx := fun h ↦ G12.ne_of_adj huv (hu.trans ((congrArg emb h).trans hv.symm))
        have hle := card_image_erase_two_le emb hne fun w hw ↦ by
          have hw0 : G12.Adj (emb ux) w := hu ▸ (hS w hw).1
          have hw1 : G12.Adj (emb vx) w := hv ▸ (hS w hw).2
          obtain ⟨w', rfl⟩ := hemb w hw0
          exact ⟨w', rfl, fun h ↦ G12.ne_of_adj hw0 (congrArg emb h.symm),
            fun h ↦ G12.ne_of_adj hw1 (congrArg emb h.symm)⟩
        omega
      rcases h_one_two (g (.inl 0)) (g (.inl 1)) huv with ⟨ux, vx, hu, hv⟩ | ⟨ux, vx, hu, hv⟩
      · exact case12 ⟨Sum.inl, Sum.inl_injective⟩ hk₁ ux vx hu hv fun w hw ↦
          (h_one_two (.inl ux) w hw).elim (fun ⟨_, w', _, h⟩ ↦ ⟨w', h⟩)
            fun ⟨_, _, h1, _⟩ ↦ by cases h1
      · exact case12 ⟨Sum.inr, Sum.inr_injective⟩ hk₂ ux vx hu hv fun w hw ↦
          (h_one_two (.inr ux) w hw).elim (fun ⟨_, _, h1, _⟩ ↦ by cases h1)
            fun ⟨_, w', _, h⟩ ↦ ⟨w', h⟩
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hlt; exact hlt

private lemma exists_twoColoring_rooks_sub {k : ℕ} (hk : k ≤ 9) :
    ∃ C : TopEdgeLabeling (Fin k) (Fin 2),
      (∀ i : Fin 2, (bookGraph 2).Free (C.labelGraph i)) ∧
      (∀ (i : Fin 2) (s : ℕ), 4 ≤ s → (starGraph (0 : Fin (s + 2))).Free (C.labelGraph i)) := by
  let emb : Fin k ↪ Fin 3 × Fin 3 :=
    ⟨fun x ↦ (⟨x.1 / 3, by omega⟩, ⟨x.1 % 3, by omega⟩), fun x y h ↦ by
      have h1 := congrArg (fun p : Fin 3 × Fin 3 ↦ p.1.1) h
      have h2 := congrArg (fun p : Fin 3 × Fin 3 ↦ p.2.1) h
      dsimp at h1 h2; exact Fin.ext (by omega)⟩
  have hdc : ∀ v : Fin 3 × Fin 3, rooksGraphThreeᶜ.degree v ≤ 4 := fun v ↦ by
    rw [degree_compl, Fintype.card_prod, Fintype.card_fin, isRegularOfDegree_rooksGraphThree v]
  exact exists_twoColoring_induced_of_graph emb bookFree_rooksGraphThree
    bookFree_compl_rooksGraphThree (fun v ↦ (isRegularOfDegree_rooksGraphThree v).le) hdc

/-! ### 3. Exact Weakened Gallai–Ramsey Numbers `B_9` through `B_{12}` -/

/-- `gr^3_2(B_9) = 15`. -/
theorem weakenedGallaiRamseyNumber_bookGraph_nine :
    weakenedGallaiRamseyNumber 3 2 (bookGraph 9) = 15 := by
  apply le_antisymm
  · rw [weakenedGallaiRamseyNumber_le_iff (by decide), isWeakenedGallaiRamsey_top_iff]
    intro C hC
    refine exists_copy_bookGraph_of_upper_two_blocks_cases (by decide) (by decide) (by decide)
      (by decide) (by decide) C hC
      (fun _ _ _ _ hP _ _ hij _ _ _ hsum ↦ exists_copy_bookGraph_of_two_blocks_ramsey hP hij
        (a := 1) (b := 2) (by rw [edgeRamseyNumber₂_bookGraph_one_two]; omega)
        (by omega) (by omega))
      fun _ _ hx block _ _ _ hP i _ hij _ _ _ hsum ↦ by
        by_cases hi7 : (blockFiber block i).card = 7
        · exact exists_copy_bookGraph_of_star_two_blocks_ramsey hx hP hij (a := 1) (b := 2)
            (by rw [edgeRamseyNumber₂_bookGraph_one_two]; omega) (by omega) (by omega)
        · exact exists_copy_bookGraph_of_star_two_blocks_ramsey hx hP hij (a := 1) (b := 1)
            (by rw [edgeRamseyNumber₂_bookGraph_one_one]; omega) (by omega) (by omega)
  · obtain ⟨C, hbook, hstar⟩ := exists_twoColoring_rooks_sub (k := 7) (by decide)
    exact critlower_weakenedGallaiRamseyNumber_bookGraph (n := 2) (t := 3) (k := 7)
      (by decide) (by decide) C hbook (fun i ↦ hstar i _ le_rfl)

/-- `gr^3_2(B_{10}) = 17`. -/
theorem weakenedGallaiRamseyNumber_bookGraph_ten :
    weakenedGallaiRamseyNumber 3 2 (bookGraph 10) = 17 := by
  apply le_antisymm
  · rw [weakenedGallaiRamseyNumber_le_iff (by decide), isWeakenedGallaiRamsey_top_iff]
    intro C hC
    refine exists_copy_bookGraph_of_upper_two_blocks_cases (by decide) (by decide) (by decide)
      (by decide) (by decide) C hC
      (fun _ _ _ _ hP _ _ hij _ _ _ hsum ↦ exists_copy_bookGraph_of_two_blocks_ramsey hP hij
        (a := 1) (b := 2) (by rw [edgeRamseyNumber₂_bookGraph_one_two]; omega)
        (by omega) (by omega))
      fun _ _ hx _ _ _ _ hP _ _ hij _ _ _ hsum ↦
        exists_copy_bookGraph_of_star_two_blocks_ramsey hx hP hij (a := 1) (b := 2)
          (by rw [edgeRamseyNumber₂_bookGraph_one_two]; omega) (by omega) (by omega)
  · simpa using
      general_lower_bound_weakenedGallaiRamseyNumber_bookGraph 3 10 (by decide) (by decide)

/-- `gr^3_2(B_{11}) = 19`. -/
theorem weakenedGallaiRamseyNumber_bookGraph_eleven :
    weakenedGallaiRamseyNumber 3 2 (bookGraph 11) = 19 := by
  apply le_antisymm
  · rw [weakenedGallaiRamseyNumber_le_iff (by decide), isWeakenedGallaiRamsey_top_iff]
    intro C hC
    refine exists_copy_bookGraph_of_upper_two_blocks_cases (by decide) (by decide) (by decide)
      (by decide) (by decide) C hC
      (fun _ _ _ _ hP _ _ hij _ _ _ hsum ↦ exists_copy_bookGraph_of_two_blocks_ramsey hP hij.symm
        (a := 2) (b := 2) (by rw [edgeRamseyNumber₂_bookGraph_two_two]; omega)
        (by omega) (by omega))
      fun _ _ hx _ _ _ _ hP _ _ hij _ _ _ hsum ↦
        exists_copy_bookGraph_of_star_two_blocks_ramsey hx hP hij (a := 1) (b := 2)
          (by rw [edgeRamseyNumber₂_bookGraph_one_two]; omega) (by omega) (by omega)
  · obtain ⟨C, hbook, hstar⟩ := exists_twoColoring_rooks_sub (k := 9) le_rfl
    exact critlower_weakenedGallaiRamseyNumber_bookGraph (n := 2) (t := 3) (k := 9)
      (by decide) (by decide) C hbook (fun i ↦ hstar i _ (by decide))

/-- `gr^3_2(B_{12}) = 20`. -/
theorem weakenedGallaiRamseyNumber_bookGraph_twelve :
    weakenedGallaiRamseyNumber 3 2 (bookGraph 12) = 20 := by
  apply le_antisymm
  · rw [weakenedGallaiRamseyNumber_le_iff (by decide), isWeakenedGallaiRamsey_top_iff]
    intro C hC
    refine exists_copy_bookGraph_of_upper_two_blocks_cases (by decide) (by decide) (by decide)
      (by decide) (by decide) C hC
      (fun block _ _ _ hP i _ hij _ _ _ hsum ↦ by
        by_cases hi10 : (blockFiber block i).card = 10
        · exact exists_copy_bookGraph_of_two_blocks_ramsey hP hij (a := 2) (b := 2)
            (by rw [edgeRamseyNumber₂_bookGraph_two_two]; omega) (by omega) (by omega)
        · exact exists_copy_bookGraph_of_two_blocks_ramsey hP hij (a := 1) (b := 2)
            (by rw [edgeRamseyNumber₂_bookGraph_one_two]; omega) (by omega) (by omega))
      fun _ _ hx _ _ _ _ hP _ _ hij _ _ _ hsum ↦
        exists_copy_bookGraph_of_star_two_blocks_ramsey hx hP hij (a := 1) (b := 2)
          (by rw [edgeRamseyNumber₂_bookGraph_one_two]; omega) (by omega) (by omega)
  · obtain ⟨C₁, hb₁, hs₁⟩ := exists_twoColoring_rooks_sub (k := 9) le_rfl
    obtain ⟨C₂, hb₂, hs₂⟩ := exists_twoColoring_paleyThirteen_sub (k := 10) (by decide)
    exact redBlowup_lower_bound (k₁ := 9) (k₂ := 10) (a₁ := 2) (a₂ := 3) (d₁ := 4) (d₂ := 6)
      (by decide) (by decide) (by decide) C₁ C₂ hb₁ hb₂
      (fun i ↦ hs₁ i _ le_rfl) (fun i ↦ hs₂ i _ le_rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)

end Papers.arxiv_2608_12673
