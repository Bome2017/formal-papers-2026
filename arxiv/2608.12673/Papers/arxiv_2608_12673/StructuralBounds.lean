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
public import PaperLib.Combinatorics.Ramsey.StarClique
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 2: Structural Upper and General Lower Bounds for Weakened Book Gallai–Ramsey Numbers

Formalizes all Section 2 results (`lines 168–335`) of *Weakened Gallai-Ramsey Numbers for Books*
(`arXiv:2608.12673`), plus two-color book characterizations and two-block Gallai partition helpers.

## Main declarations

Inside `namespace Papers.arxiv_2608_12673`:
- `exists_copy_bookGraph_usesAtMostColors_two_iff_isContained_sup`,
  `exists_copy_bookGraph_usesAtMostColors_two_iff`,
  `exists_copy_bookGraph_usesAtMostColors_two_of_finset`,
  `exists_copy_bookGraph_usesAtMostColors_two_extend`: `2`-color `bookGraph n` helpers.
- `isGallaiPartition_two_get_eq`,
  `exists_copy_bookGraph_usesAtMostColors_two_of_isGallaiPartition_two`,
  `isGallaiPartition_two_merge_of_uniform`: two-block Gallai partition helpers.
- `exists_copy_bookGraph_usesAtMostColors_two_of_gt`:
  GENERALIZES by omitting redundant `3 ≤ n`, `n < m`, `3 ≤ t`, `4 ≤ k`, and `IsGallaiColoring`.
- `exists_copy_bookGraph_usesAtMostColors_two_of_order_four`:
  GENERALIZES by omitting redundant `3 ≤ n` and `IsGallaiColoring`.
- `exists_copy_bookGraph_usesAtMostColors_two_of_monochromatic_star_four`:
  GENERALIZES by omitting separate `IsGallaiColoring` once `hmin` on `V \ {x}` is extracted.
- `general_lower_bound_weakenedGallaiRamseyNumber_bookGraph`.
- `critlower_weakenedGallaiRamseyNumber_bookGraph`:
  GENERALIZES `2 ≤ n` to `1 ≤ n` (needed for `B_6`) and omits redundant `k < r(B_n, B_n)`.

## Source correspondence & errata

Section 2 (`lines 168–335`) of `arXiv:2608.12673`
(`Weakened_Gallai-Ramsey_Numbers_for_Books_-_arXiv.tex`). Errata: none for Section 2.
-/

public section

namespace Papers.arxiv_2608_12673

open SimpleGraph

private lemma eq_zero_or_one_fin_two (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

private lemma fin_two_eq_of_ne_right {a b c : Fin 2} (hab : a ≠ b) (hcb : c ≠ b) : a = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

private lemma top_get_congr {U κ : Type*} (C : TopEdgeLabeling U κ) {a₁ a₂ b₁ b₂ : U}
    (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂) (ha : a₁ = a₂) (hb : b₁ = b₂) :
    C.get a₁ b₁ h₁ = C.get a₂ b₂ h₂ := by subst ha hb; rfl

private lemma top_get_comm {U κ : Type*} (C : TopEdgeLabeling U κ) (u v : U) (h : u ≠ v) :
    C.get u v h = C.get v u h.symm := EdgeLabeling.get_comm _ _ _

private lemma isGallaiPartition_get_mem {V κ : Type*} {C : TopEdgeLabeling V κ} {k : ℕ}
    {block : V → Fin k} {c₀ c₁ : κ} {B : TopEdgeLabeling (Fin k) (Fin 2)}
    (hP : C.IsIndexedGallaiPartition block c₀ c₁ B) {u v : V} (h : u ≠ v)
    (hb : block u ≠ block v) :
    C.get u v h = c₀ ∨ C.get u v h = c₁ := by rw [hP.get_eq h hb]; split_ifs <;> simp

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

private lemma card_snd_le_of_eq {α β : Type*} {S : Finset (α × β)} {T : Finset β}
    (hmem : ∀ w ∈ S, w.2 ∈ T) (hfst : ∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁.1 = w₂.1) : S.card ≤ T.card :=
  Finset.card_le_card_of_injOn Prod.snd (fun _ hw ↦ Finset.mem_coe.mpr (hmem _ hw))
    (fun _ hw₁ _ hw₂ he ↦ Prod.ext (hfst _ hw₁ _ hw₂) he)

/-! ### 1. Two-Color Book Characterizations and Two-Block Partition Helpers -/

/-- A complete-graph edge labeling contains a `bookGraph n` using at most `2` colors if and only
if `bookGraph n` embeds in `C.labelGraph c₁ ⊔ C.labelGraph c₂` for some `c₁, c₂`. -/
theorem exists_copy_bookGraph_usesAtMostColors_two_iff_isContained_sup {V κ : Type*}
    {C : TopEdgeLabeling V κ} {n : ℕ} :
    (∃ f : Copy (bookGraph n) (⊤ : SimpleGraph V), C.UsesAtMostColors f 2) ↔
      ∃ c₁ c₂ : κ, bookGraph n ⊑ C.labelGraph c₁ ⊔ C.labelGraph c₂ := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨S, hScard, hSmem⟩ := TopEdgeLabeling.usesAtMostColors_iff.mp hf
    have hSpos : 0 < S.card := Finset.card_pos.mpr
      ⟨_, hSmem (.inl 0) (.inl 1) (bookGraph_adj_inl.mpr (by decide))⟩
    obtain ⟨c₁, c₂, hSc⟩ : ∃ c₁ c₂ : κ, S ⊆ {c₁, c₂} := by
      rcases (by omega : S.card = 1 ∨ S.card = 2) with h1 | h2
      · obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp h1; exact ⟨c, c, by simp⟩
      · obtain ⟨c₁, c₂, _, rfl⟩ := Finset.card_eq_two.mp h2; exact ⟨c₁, c₂, Finset.Subset.refl _⟩
    refine ⟨c₁, c₂, ⟨⟨⟨f, fun {u v} huv ↦ ?_⟩, f.injective⟩⟩⟩
    have hmem := hSc (hSmem u v huv)
    rw [Finset.mem_insert, Finset.mem_singleton] at hmem
    rw [sup_adj, TopEdgeLabeling.labelGraph_adj, TopEdgeLabeling.labelGraph_adj]
    exact hmem.elim (fun h ↦ Or.inl ⟨f.toHom.map_adj huv, h⟩)
      (fun h ↦ Or.inr ⟨f.toHom.map_adj huv, h⟩)
  · rintro ⟨c₁, c₂, ⟨g⟩⟩
    refine ⟨(Copy.ofLE _ _ le_top).comp g,
      TopEdgeLabeling.usesAtMostColors_iff.mpr ⟨{c₁, c₂}, Finset.card_le_two, fun u v huv ↦ ?_⟩⟩
    have hadj := g.toHom.map_adj huv
    rw [sup_adj, TopEdgeLabeling.labelGraph_adj, TopEdgeLabeling.labelGraph_adj] at hadj
    exact hadj.elim (fun ⟨_, h⟩ ↦ Finset.mem_insert.mpr (Or.inl h))
      (fun ⟨_, h⟩ ↦ Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))

/-- Finite common-neighbor characterization of containing a `2`-color `bookGraph n`. -/
theorem exists_copy_bookGraph_usesAtMostColors_two_iff {V κ : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq κ] {C : TopEdgeLabeling V κ} {n : ℕ} :
    (∃ f : Copy (bookGraph n) (⊤ : SimpleGraph V), C.UsesAtMostColors f 2) ↔
      ∃ (u v : V) (huv : u ≠ v) (c₁ c₂ : κ), (C.get u v huv = c₁ ∨ C.get u v huv = c₂) ∧
        n ≤ (Finset.univ.filter fun w : V ↦
          if huw : u ≠ w then if hvw : v ≠ w then
            (C.get u w huw = c₁ ∨ C.get u w huw = c₂) ∧
              (C.get v w hvw = c₁ ∨ C.get v w hvw = c₂) else False else False).card := by
  classical
  rw [exists_copy_bookGraph_usesAtMostColors_two_iff_isContained_sup]
  have hset (u v : V) (c₁ c₂ : κ) :
      ((C.labelGraph c₁ ⊔ C.labelGraph c₂).neighborFinset u ∩
        (C.labelGraph c₁ ⊔ C.labelGraph c₂).neighborFinset v) =
      Finset.univ.filter fun w : V ↦ if huw : u ≠ w then if hvw : v ≠ w then
        (C.get u w huw = c₁ ∨ C.get u w huw = c₂) ∧
          (C.get v w hvw = c₁ ∨ C.get v w hvw = c₂) else False else False := by
    ext w
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter,
      Finset.mem_univ, true_and, sup_adj, TopEdgeLabeling.labelGraph_adj]
    by_cases huw : u = w; · subst huw; simp
    by_cases hvw : v = w; · subst hvw; simp [huw]
    simp only [huw, hvw, ne_eq, not_false_eq_true, ↓reduceDIte, exists_true_left]
  constructor
  · rintro ⟨c₁, c₂, hcont⟩
    obtain ⟨u, v, huv, hn⟩ := isContained_bookGraph_iff_exists_adj_commonNeighbors.mp hcont
    rcases (sup_adj ..).mp huv with h | h <;>
      obtain ⟨hne, hc⟩ := (TopEdgeLabeling.labelGraph_adj u v).mp h
    · exact ⟨u, v, hne, c₁, c₂, Or.inl hc, hset u v c₁ c₂ ▸ hn⟩
    · exact ⟨u, v, hne, c₁, c₂, Or.inr hc, hset u v c₁ c₂ ▸ hn⟩
  · rintro ⟨u, v, huv, c₁, c₂, hc, hcard⟩
    refine ⟨c₁, c₂, isContained_bookGraph_iff_exists_adj_commonNeighbors.mpr ⟨u, v, ?_, ?_⟩⟩
    · rw [sup_adj, TopEdgeLabeling.labelGraph_adj, TopEdgeLabeling.labelGraph_adj]
      exact hc.elim (fun h ↦ Or.inl ⟨huv, h⟩) (fun h ↦ Or.inr ⟨huv, h⟩)
    · rw [hset u v c₁ c₂]; exact hcard

/-- Construct a `2`-color `bookGraph n` copy from a spine `u ≠ v`, colors `c₁, c₂`, and a
`Finset` `S` of `≥ n` pages avoiding `u, v` joined to `u, v` in `{c₁, c₂}`. -/
theorem exists_copy_bookGraph_usesAtMostColors_two_of_finset {V κ : Type*}
    {C : TopEdgeLabeling V κ} {n : ℕ} {u v : V} (huv : u ≠ v) {S : Finset V} (hn : n ≤ S.card)
    {c₁ c₂ : κ} (huv_col : C.get u v huv = c₁ ∨ C.get u v huv = c₂)
    (hS_col : ∀ w ∈ S, ∃ (huw : u ≠ w) (hvw : v ≠ w),
      (C.get u w huw = c₁ ∨ C.get u w huw = c₂) ∧
        (C.get v w hvw = c₁ ∨ C.get v w hvw = c₂)) :
    ∃ f : Copy (bookGraph n) (⊤ : SimpleGraph V), C.UsesAtMostColors f 2 := by
  rw [exists_copy_bookGraph_usesAtMostColors_two_iff_isContained_sup]
  let G := C.labelGraph c₁ ⊔ C.labelGraph c₂
  have huvG : G.Adj u v := by
    rw [sup_adj, TopEdgeLabeling.labelGraph_adj, TopEdgeLabeling.labelGraph_adj]
    exact huv_col.elim (fun h ↦ Or.inl ⟨huv, h⟩) (fun h ↦ Or.inr ⟨huv, h⟩)
  have hSG : ∀ w ∈ S, G.Adj u w ∧ G.Adj v w := fun w hw ↦ by
    obtain ⟨huw, hvw, h1, h2⟩ := hS_col w hw
    simp only [G, sup_adj, TopEdgeLabeling.labelGraph_adj]
    exact ⟨h1.elim (fun h ↦ Or.inl ⟨huw, h⟩) (fun h ↦ Or.inr ⟨huw, h⟩),
      h2.elim (fun h ↦ Or.inl ⟨hvw, h⟩) (fun h ↦ Or.inr ⟨hvw, h⟩)⟩
  exact ⟨c₁, c₂, ⟨Copy.bookGraphOfCommonNeighbors G huvG hSG hn⟩⟩

/-- Extend a `2`-color `bookGraph a` copy using `{c₁, c₂}` by adding a disjoint finset `S`. -/
theorem exists_copy_bookGraph_usesAtMostColors_two_extend {V κ : Type*}
    {C : TopEdgeLabeling V κ} {a : ℕ} (f : Copy (bookGraph a) (⊤ : SimpleGraph V))
    {c₁ c₂ : κ}
    (hf : ∀ u v : Fin 2 ⊕ Fin a, ∀ huv : (bookGraph a).Adj u v,
      C.get (f u) (f v) (f.toHom.map_adj huv) = c₁ ∨
        C.get (f u) (f v) (f.toHom.map_adj huv) = c₂)
    {S : Finset V} (hdisj : ∀ w ∈ S, ∀ x : Fin 2 ⊕ Fin a, f x ≠ w)
    (hS : ∀ w ∈ S, ∃ (h0 : f (.inl 0) ≠ w) (h1 : f (.inl 1) ≠ w),
      (C.get (f (.inl 0)) w h0 = c₁ ∨ C.get (f (.inl 0)) w h0 = c₂) ∧
        (C.get (f (.inl 1)) w h1 = c₁ ∨ C.get (f (.inl 1)) w h1 = c₂)) :
    ∃ g : Copy (bookGraph (a + S.card)) (⊤ : SimpleGraph V), C.UsesAtMostColors g 2 := by
  classical
  let P₀ : Finset V := Finset.univ.image (fun j : Fin a ↦ f (.inr j))
  have hP₀ : P₀.card = a :=
    (Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inr.inj (f.injective h))).trans
      (Finset.card_fin a)
  have hdisjP : Disjoint P₀ S := Finset.disjoint_left.mpr fun w hwP hwS ↦ by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hwP; exact hdisj _ hwS (.inr j) rfl
  refine exists_copy_bookGraph_usesAtMostColors_two_of_finset (f.injective.ne (by simp))
    (by rw [Finset.card_union_of_disjoint hdisjP, hP₀])
    (hf (.inl 0) (.inl 1) (bookGraph_adj_inl.mpr (by decide))) fun w hw ↦ ?_
  rcases Finset.mem_union.mp hw with hwP | hwS
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hwP
    exact ⟨f.injective.ne (by simp), f.injective.ne (by simp),
      hf (.inl 0) (.inr j) (bookGraph_adj_inl_inr 0 j),
      hf (.inl 1) (.inr j) (bookGraph_adj_inl_inr 1 j)⟩
  · exact hS w hwS

/-- In any `2`-block Gallai partition, every cross-block edge receives `B.get 0 1`. -/
theorem isGallaiPartition_two_get_eq {V κ : Type*} {C : TopEdgeLabeling V κ}
    {block : V → Fin 2} {c₀ c₁ : κ} {B : TopEdgeLabeling (Fin 2) (Fin 2)}
    (hP : C.IsIndexedGallaiPartition block c₀ c₁ B) {u v : V} (h : u ≠ v)
    (hb : block u ≠ block v) :
    C.get u v h = if B.get 0 1 (by decide) = 0 then c₀ else c₁ := by
  rw [hP.get_eq h hb]
  have hB01 : B.get (block u) (block v) hb = B.get 0 1 (by decide) := by
    rcases eq_zero_or_one_fin_two (block u) with hu | hu <;>
      rcases eq_zero_or_one_fin_two (block v) with hv | hv
    · exact absurd (hu.trans hv.symm) hb
    · exact top_get_congr B hb (by decide) hu hv
    · exact (top_get_congr B hb (by decide) hu hv).trans (top_get_comm B 1 0 (by decide))
    · exact absurd (hu.trans hv.symm) hb
  rw [hB01]

/-- A `2`-block Gallai partition with `n ≤ |X_i|` and `2 ≤ |X_j|` contains a `2`-color `B_n`. -/
theorem exists_copy_bookGraph_usesAtMostColors_two_of_isGallaiPartition_two {V κ : Type*}
    [Fintype V] {C : TopEdgeLabeling V κ} {block : V → Fin 2} {c₀ c₁ : κ}
    {B : TopEdgeLabeling (Fin 2) (Fin 2)} (hP : C.IsIndexedGallaiPartition block c₀ c₁ B)
    {i j : Fin 2} (hij : i ≠ j) {n : ℕ} (hi : n ≤ (blockFiber block i).card)
    (hj : 2 ≤ (blockFiber block j).card) :
    ∃ f : Copy (bookGraph n) (⊤ : SimpleGraph V), C.UsesAtMostColors f 2 := by
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by decide : 1 < 2) hj)
  have hbu := mem_blockFiber.mp hu; have hbv := mem_blockFiber.mp hv
  refine exists_copy_bookGraph_usesAtMostColors_two_of_finset huv hi
    (c₁ := if B.get 0 1 (by decide) = 0 then c₀ else c₁) (c₂ := C.get u v huv) (Or.inr rfl)
    fun w hw ↦ ?_
  have hbw := mem_blockFiber.mp hw
  have huw : u ≠ w := fun h ↦ hij (hbw.symm.trans (h ▸ hbu))
  have hvw : v ≠ w := fun h ↦ hij (hbw.symm.trans (h ▸ hbv))
  exact ⟨huw, hvw,
    Or.inl (isGallaiPartition_two_get_eq hP huw (by rw [hbu, hbw]; exact hij.symm)),
    Or.inl (isGallaiPartition_two_get_eq hP hvw (by rw [hbv, hbw]; exact hij.symm))⟩

/-- Collapsing all blocks other than a uniformly colored block `i` gives a `2`-block partition. -/
theorem isGallaiPartition_two_merge_of_uniform {V κ : Type*} {C : TopEdgeLabeling V κ} {k : ℕ}
    {block : V → Fin k} (hsurj : Function.Surjective block) {i j₁ : Fin k} (hji : j₁ ≠ i) (c : κ)
    (huniform : ∀ {u v : V} (h : u ≠ v), block u = i → block v ≠ i → C.get u v h = c) :
    ∃ block' : V → Fin 2, C.IsIndexedGallaiPartition block' c c (fun _ ↦ 0) := by
  let block' : V → Fin 2 := fun v ↦ if block v = i then 0 else 1
  refine ⟨block', TopEdgeLabeling.isIndexedGallaiPartition_iff.mpr
    ⟨le_rfl, fun a ↦ ?_, fun {u v} huv hb ↦ ?_⟩⟩
  · fin_cases a
    · obtain ⟨u, hu⟩ := hsurj i; exact ⟨u, by simp [block', hu]⟩
    · obtain ⟨v, hv⟩ := hsurj j₁; exact ⟨v, by simp [block', hv, hji]⟩
  · by_cases hui : block u = i
    · have hvi : block v ≠ i := fun hv ↦ hb (by simp [block', hui, hv])
      simp [huniform huv hui hvi]
    · have hvi : block v = i := by by_contra hvni; exact hb (by simp [block', hui, hvni])
      simp [top_get_comm C u v huv, huniform huv.symm hvi hui]

/-! ### 2. Structural Upper-Bound Lemmas (Section 2) -/

/-- **Lemma `RemoveLargeBaseGraph`**: any `k`-block Gallai partition on `m` vertices satisfying
`2 * m < k * (m - n + 1)` contains a copy of `bookGraph n` using at most `2` colors.
GENERALIZES: clearing denominators to `2 * m < k * (m - n + 1)` over `ℕ` automatically enforces
`n + 2 ≤ m`, so `3 ≤ n`, `n < m`, `3 ≤ t`, `4 ≤ k`, and `IsGallaiColoring` are omitted. -/
theorem exists_copy_bookGraph_usesAtMostColors_two_of_gt
    {m t k n : ℕ} (C : TopEdgeLabeling (Fin m) (Fin t))
    {block : Fin m → Fin k} {c₀ c₁ : Fin t} {B : TopEdgeLabeling (Fin k) (Fin 2)}
    (hP : C.IsIndexedGallaiPartition block c₀ c₁ B) (hgt : 2 * m < k * (m - n + 1)) :
    ∃ f : Copy (bookGraph n) (⊤ : SimpleGraph (Fin m)), C.UsesAtMostColors f 2 := by
  classical
  have hex_pair : ∃ i j : Fin k, i ≠ j ∧
      (blockFiber block i).card + (blockFiber block j).card ≤ m - n := by
    by_contra hno; push Not at hno
    have hdiag (g : Fin k → ℕ) :
        (∑ i : Fin k, ∑ j : Fin k, if i ≠ j then g i else 0) = (k - 1) * ∑ i, g i := by
      have hin (i : Fin k) : (∑ j : Fin k, if i ≠ j then g i else 0) = (k - 1) * g i := by
        rw [← Finset.sum_filter, show Finset.univ.filter (fun j : Fin k ↦ i ≠ j) =
          Finset.univ.erase i from by ext j; simp [Finset.mem_erase, ne_comm],
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      simp_rw [hin, ← Finset.mul_sum]
    have hlow : k * (k - 1) * (m - n + 1) ≤ ∑ i : Fin k, ∑ j : Fin k,
        if i ≠ j then (blockFiber block i).card + (blockFiber block j).card else 0 :=
      calc k * (k - 1) * (m - n + 1)
          = (k - 1) * ∑ _i : Fin k, (m - n + 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
        _ = ∑ i : Fin k, ∑ j : Fin k, if i ≠ j then m - n + 1 else 0 := (hdiag _).symm
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            split_ifs with hij <;> [exact hno i j hij; exact le_rfl]
    have h1 := hdiag (fun i ↦ (blockFiber block i).card)
    rw [sum_card_blockFiber_eq block, Fintype.card_fin] at h1
    have h2 : (∑ i : Fin k, ∑ j : Fin k, if i ≠ j then (blockFiber block j).card else 0) =
        (k - 1) * m := by rw [Finset.sum_comm]; simpa only [ne_comm] using h1
    have hsplit : ∀ i j : Fin k,
        (if i ≠ j then (blockFiber block i).card + (blockFiber block j).card else 0) =
          (if i ≠ j then (blockFiber block i).card else 0) +
            (if i ≠ j then (blockFiber block j).card else 0) := fun i j ↦ by split_ifs <;> simp
    simp_rw [hsplit, Finset.sum_add_distrib, h1, h2] at hlow
    have hk_pos : 0 < k - 1 := by have := hP.two_le; omega
    have hle : k * (m - n + 1) ≤ 2 * m := Nat.le_of_mul_le_mul_left (by nlinarith) hk_pos
    omega
  obtain ⟨i, j, hij, hcard⟩ := hex_pair
  obtain ⟨u, hu⟩ := hP.blockFiber_nonempty i; obtain ⟨v, hv⟩ := hP.blockFiber_nonempty j
  have hbu := mem_blockFiber.mp hu; have hbv := mem_blockFiber.mp hv
  have huv : u ≠ v := fun h ↦ hij (hbu.symm.trans (h ▸ hbv))
  let S : Finset (Fin m) := Finset.univ \ (blockFiber block i ∪ blockFiber block j)
  have hpos_i : 1 ≤ (blockFiber block i).card := Finset.card_pos.mpr ⟨u, hu⟩
  have hpos_j : 1 ≤ (blockFiber block j).card := Finset.card_pos.mpr ⟨v, hv⟩
  have hn_le : n ≤ S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint (disjoint_blockFiber block hij)]
    omega
  refine exists_copy_bookGraph_usesAtMostColors_two_of_finset huv hn_le
    (isGallaiPartition_get_mem hP huv (by rw [hbu, hbv]; exact hij)) fun w hw ↦ ?_
  have hw' := Finset.mem_sdiff.mp hw
  have hwi : block w ≠ i := fun h ↦ hw'.2 (Finset.mem_union_left _ (mem_blockFiber.mpr h))
  have hwj : block w ≠ j := fun h ↦ hw'.2 (Finset.mem_union_right _ (mem_blockFiber.mpr h))
  have huw : u ≠ w := fun h ↦ hwi (h ▸ hbu); have hvw : v ≠ w := fun h ↦ hwj (h ▸ hbv)
  exact ⟨huw, hvw, isGallaiPartition_get_mem hP huw (by rw [hbu]; exact hwi.symm),
    isGallaiPartition_get_mem hP hvw (by rw [hbv]; exact hwj.symm)⟩

private lemma sort_four_blocks {V : Type*} [Fintype V] (block : V → Fin 4) :
    ∃ i₁ i₂ i₃ i₄ : Fin 4,
      (i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₁ ≠ i₄ ∧ i₂ ≠ i₃ ∧ i₂ ≠ i₄ ∧ i₃ ≠ i₄) ∧
      (blockFiber block i₄).card ≤ (blockFiber block i₃).card ∧
      (blockFiber block i₃).card ≤ (blockFiber block i₂).card ∧
      (blockFiber block i₂).card ≤ (blockFiber block i₁).card ∧
      (blockFiber block i₁).card + (blockFiber block i₂).card +
        (blockFiber block i₃).card + (blockFiber block i₄).card = Fintype.card V ∧
      (∀ q : Fin 4, q = i₁ ∨ q = i₂ ∨ q = i₃ ∨ q = i₄) ∧
      (∀ i : Fin 4, (blockFiber block i).card ≤ (blockFiber block i₁).card) := by
  let τ := Tuple.sort (fun i : Fin 4 ↦ (blockFiber block i).card)
  have hmono := Tuple.monotone_sort (fun i : Fin 4 ↦ (blockFiber block i).card)
  refine ⟨τ 3, τ 2, τ 1, τ 0,
    ⟨τ.injective.ne (by decide), τ.injective.ne (by decide), τ.injective.ne (by decide),
     τ.injective.ne (by decide), τ.injective.ne (by decide), τ.injective.ne (by decide)⟩,
    hmono (by decide : (0 : Fin 4) ≤ 1), hmono (by decide : (1 : Fin 4) ≤ 2),
    hmono (by decide : (2 : Fin 4) ≤ 3), ?_, fun q ↦ ?_, fun i ↦ ?_⟩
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
  · rw [← τ.apply_symm_apply i]; exact hmono (Fin.le_last (τ.symm i))

private lemma exists_uniform_pair_fin_three (B : TopEdgeLabeling (Fin 4) (Fin 2))
    (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ (a b₁ b₂ : Fin 4) (hab₁ : a ≠ b₁) (hab₂ : a ≠ b₂) (_ : b₁ ≠ b₂) (d : Fin 2),
      ({a, b₁, b₂} : Finset (Fin 4)) = {i, j, k} ∧ B.get a b₁ hab₁ = d ∧ B.get a b₂ hab₂ = d := by
  by_cases h1 : B.get i j hij = B.get i k hik
  · exact ⟨i, j, k, hij, hik, hjk, B.get i j hij, rfl, rfl, h1.symm⟩
  by_cases h2 : B.get j i hij.symm = B.get j k hjk
  · exact ⟨j, i, k, hij.symm, hjk, hik, B.get j i hij.symm, by ext; simp; tauto, rfl, h2.symm⟩
  rw [top_get_comm B i j hij] at h1
  have hki : B.get k i hik.symm = B.get k j hjk.symm := by
    rw [top_get_comm B k i hik.symm, top_get_comm B k j hjk.symm]
    exact fin_two_eq_of_ne_right (Ne.symm h1) (Ne.symm h2)
  exact ⟨k, i, j, hik.symm, hjk.symm, hij, B.get k i hik.symm, by ext; simp; tauto, rfl, hki.symm⟩

private lemma book_of_two_blocks_sum {V κ : Type*} [Fintype V]
    {C : TopEdgeLabeling V κ} {block : V → Fin 4} {c₀ c₁ : κ} {B : TopEdgeLabeling (Fin 4) (Fin 2)}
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

private lemma book_of_internal_edge {V κ : Type*} [Fintype V] {C : TopEdgeLabeling V κ}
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

private lemma third_fin_three {a b : Fin 3} (hab : a ≠ b) :
    ∃ c : Fin 3, c ≠ a ∧ c ≠ b ∧ ∀ x : Fin 3, x ≠ a → x ≠ b → x = c := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide

private lemma order_four_arith {m n k₁ k₂ k₃ k₄ : ℕ} (hm : 5 * n ≤ 3 * m)
    (hsum : k₁ + k₂ + k₃ + k₄ = m) (h43 : k₄ ≤ k₃) (h32 : k₃ ≤ k₂) (h21 : k₂ ≤ k₁)
    (hlt : ¬ n ≤ k₁ + k₂) : n + 2 ≤ k₂ + k₃ + k₄ ∧ 2 ≤ k₄ := by omega

private lemma order_four_sub_arith {m n k₁ k₂ k₃ k₄ sa : ℕ} (h : n + 2 ≤ k₂ + k₃ + k₄)
    (hsum : k₁ + k₂ + k₃ + k₄ = m) (hsa : sa ≤ k₁) : n ≤ m - sa := by omega

private lemma order_four_tri_arith {n sb₁ sb₂ sa k₂ k₃ k₄ : ℕ} (h : n + 2 ≤ k₂ + k₃ + k₄)
    (hs : sa + sb₁ + sb₂ = k₂ + k₃ + k₄) (ha : 2 ≤ sa) : n ≤ sb₁ + sb₂ + (sa - 2) := by omega

/-- **Lemma `lem:no-four`**: every `3`-coloring of `K_m` with a `4`-block Gallai partition and
`5 * n ≤ 3 * m` contains a copy of `bookGraph n` using at most `2` colors.
GENERALIZES: omits redundant `3 ≤ n` and `IsGallaiColoring` binders. -/
theorem exists_copy_bookGraph_usesAtMostColors_two_of_order_four
    {m n : ℕ} (hm : 5 * n ≤ 3 * m) (C : TopEdgeLabeling (Fin m) (Fin 3))
    {block : Fin m → Fin 4} {c₀ c₁ : Fin 3} {B : TopEdgeLabeling (Fin 4) (Fin 2)}
    (hP : C.IsIndexedGallaiPartition block c₀ c₁ B) :
    ∃ f : Copy (bookGraph n) (⊤ : SimpleGraph (Fin m)), C.UsesAtMostColors f 2 := by
  obtain ⟨i₁, i₂, i₃, i₄, hdisj, hk43, hk32, hk21, hsum, _, hmax⟩ := sort_four_blocks block
  rw [Fintype.card_fin] at hsum
  by_cases hcase1 : n ≤ (blockFiber block i₁).card + (blockFiber block i₂).card
  · exact book_of_two_blocks_sum hP hdisj hcase1
  obtain ⟨hcase2, hk4_two⟩ := order_four_arith hm hsum hk43 hk32 hk21 hcase1
  by_cases hc01 : c₀ = c₁
  · obtain ⟨u, hu, v, hv, huv⟩ :=
      Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by decide : 1 < 2) hk4_two)
    have hbu := mem_blockFiber.mp hu; have hbv := mem_blockFiber.mp hv
    let S : Finset (Fin m) := Finset.univ \ blockFiber block i₄
    have hS_card : n ≤ S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    refine exists_copy_bookGraph_usesAtMostColors_two_of_finset huv hS_card
      (c₁ := c₀) (c₂ := C.get u v huv) (Or.inr rfl) fun w hw ↦ ?_
    have hbw : block w ≠ i₄ := fun h ↦ (Finset.mem_sdiff.mp hw).2 (mem_blockFiber.mpr h)
    have huw : u ≠ w := fun h ↦ hbw (h ▸ hbu); have hvw : v ≠ w := fun h ↦ hbw (h ▸ hbv)
    exact ⟨huw, hvw,
      Or.inl (by rw [hP.get_eq huw (by rw [hbu]; exact hbw.symm)]; split_ifs <;> simp [hc01]),
      Or.inl (by rw [hP.get_eq hvw (by rw [hbv]; exact hbw.symm)]; split_ifs <;> simp [hc01])⟩
  by_cases hex_edge : ∃ (i : Fin 4) (u v : Fin m) (huv : u ≠ v),
      block u = i ∧ block v = i ∧ (C.get u v huv = c₀ ∨ C.get u v huv = c₁)
  · obtain ⟨i, u, v, huv, hbu, hbv, hcuv⟩ := hex_edge
    exact book_of_internal_edge hP huv hbu hbv hcuv
      (by rw [Fintype.card_fin]; exact order_four_sub_arith hcase2 hsum (hmax i))
  push Not at hex_edge
  obtain ⟨c₂, _, _, hc2_uniq⟩ := third_fin_three hc01
  obtain ⟨a, b₁, b₂, hab₁, hab₂, hb₁₂, d, hset, hd₁, hd₂⟩ :=
    exists_uniform_pair_fin_three B i₂ i₃ i₄ hdisj.2.2.2.1 hdisj.2.2.2.2.1 hdisj.2.2.2.2.2
  have ha_two : 2 ≤ (blockFiber block a).card := by
    have hmem : a ∈ ({i₂, i₃, i₄} : Finset (Fin 4)) := by rw [← hset]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl <;> omega
  have hsum_set : (blockFiber block a).card + (blockFiber block b₁).card +
      (blockFiber block b₂).card =
      (blockFiber block i₂).card + (blockFiber block i₃).card + (blockFiber block i₄).card := by
    have hsub : ∑ q ∈ ({a, b₁, b₂} : Finset (Fin 4)), (blockFiber block q).card =
        ∑ q ∈ ({i₂, i₃, i₄} : Finset (Fin 4)), (blockFiber block q).card := by rw [hset]
    rw [Finset.sum_insert (by simp [hab₁, hab₂]), Finset.sum_pair hb₁₂,
      Finset.sum_insert (by simp [hdisj.2.2.2.1, hdisj.2.2.2.2.1]),
      Finset.sum_pair hdisj.2.2.2.2.2] at hsub
    linarith
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by decide : 1 < 2) ha_two)
  have hbx := mem_blockFiber.mp hx; have hby := mem_blockFiber.mp hy
  let Pa : Finset (Fin m) := ((blockFiber block a).erase x).erase y
  let S : Finset (Fin m) := blockFiber block b₁ ∪ blockFiber block b₂ ∪ Pa
  have hdisj_Pa : Disjoint (blockFiber block b₁ ∪ blockFiber block b₂) Pa :=
    Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by
      have hwa : block w = a :=
        mem_blockFiber.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw2))
      exact (Finset.mem_union.mp hw1).elim
        (fun h ↦ hab₁ (hwa.symm.trans (mem_blockFiber.mp h)))
        (fun h ↦ hab₂ (hwa.symm.trans (mem_blockFiber.mp h)))
  have hS_card : n ≤ S.card := by
    rw [Finset.card_union_of_disjoint hdisj_Pa,
      Finset.card_union_of_disjoint (disjoint_blockFiber block hb₁₂),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩),
      Finset.card_erase_of_mem hx, Nat.sub_sub]
    exact order_four_tri_arith hcase2 hsum_set ha_two
  refine exists_copy_bookGraph_usesAtMostColors_two_of_finset hxy hS_card
    (c₁ := c₂) (c₂ := if d = 0 then c₀ else c₁)
    (Or.inl (hc2_uniq _ (hex_edge a x y hxy hbx hby).1 (hex_edge a x y hxy hbx hby).2))
    fun w hw ↦ ?_
  rcases Finset.mem_union.mp hw with hw12 | hwPa
  · have hbw : block w = b₁ ∨ block w = b₂ := (Finset.mem_union.mp hw12).elim
      (fun h ↦ Or.inl (mem_blockFiber.mp h)) (fun h ↦ Or.inr (mem_blockFiber.mp h))
    have hwa : block w ≠ a := hbw.elim (fun h ↦ h ▸ hab₁.symm) (fun h ↦ h ▸ hab₂.symm)
    have hxw : x ≠ w := fun h ↦ hwa (h ▸ hbx); have hyw : y ≠ w := fun h ↦ hwa (h ▸ hby)
    have hB : ∀ (z : Fin m) (hbz : block z = a), z ≠ w →
        B.get (block z) (block w) (by rw [hbz]; exact hwa.symm) = d := fun z hbz _ ↦
      hbw.elim (fun h1 ↦ (top_get_congr B _ hab₁ hbz h1).trans hd₁)
        (fun h2 ↦ (top_get_congr B _ hab₂ hbz h2).trans hd₂)
    refine ⟨hxw, hyw, Or.inr ?_, Or.inr ?_⟩
    · rw [hP.get_eq hxw (by rw [hbx]; exact hwa.symm), hB x hbx hxw]
    · rw [hP.get_eq hyw (by rw [hby]; exact hwa.symm), hB y hby hyw]
  · have hyw' := (Finset.mem_erase.mp hwPa).1
    have hxw' := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hwPa)).1
    have hbw : block w = a :=
      mem_blockFiber.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hwPa))
    exact ⟨hxw'.symm, hyw'.symm,
      Or.inl (hc2_uniq _ (hex_edge a x w hxw'.symm hbx hbw).1 (hex_edge a x w hxw'.symm hbx hbw).2),
      Or.inl (hc2_uniq _ (hex_edge a y w hyw'.symm hby hbw).1 (hex_edge a y w hyw'.symm hby hbw).2)⟩

private lemma mainlem2_arith_case1 {m n k₁ k₂ k₃ k₄ : ℕ} (hn : 6 ≤ n) (hm : 5 * n - 1 ≤ 3 * m)
    (hsum : k₁ + k₂ + k₃ + k₄ = m - 1) (h43 : k₄ ≤ k₃) (h32 : k₃ ≤ k₂) (h21 : k₂ ≤ k₁) :
    n ≤ k₁ + k₂ + k₃ := by omega

private lemma mainlem2_arith_case2 {m n k₁ k₂ k₃ k₄ : ℕ} (hn : 6 ≤ n) (hm : 5 * n - 1 ≤ 3 * m)
    (hsum : k₁ + k₂ + k₃ + k₄ = m - 1) (h43 : k₄ ≤ k₃) (h32 : k₃ ≤ k₂) (h21 : k₂ ≤ k₁)
    (hlt : ¬ n ≤ k₁ + k₂) : n + 1 ≤ k₁ + k₃ + k₄ ∧ 2 ≤ k₄ := by omega

private lemma mainlem2_sub_arith {m n k₁ k₂ k₃ k₄ sa : ℕ} (h : n + 1 ≤ k₁ + k₃ + k₄)
    (hsum : k₁ + k₂ + k₃ + k₄ = m - 1) (hsa : sa ≤ k₂) : n ≤ m - 1 - sa := by omega

private lemma mainlem2_match_arith {n k₁ sl sa : ℕ} (h : n + 1 ≤ k₁ + sa + sl)
    (hpos : 1 ≤ sa) : n ≤ k₁ + sl + (sa - 1) := by omega

/-- **Lemma `mainlem2`**: if `6 ≤ n`, `5 * n - 1 ≤ 3 * m`, vertex `x` has monochromatic star in
color `c`, and `C` restricted to `V \ {x}` admits a minimal Gallai partition of order `4`, then
`K_m` contains a copy of `bookGraph n` using at most `2` colors.
GENERALIZES: `IsGallaiColoring` is not needed separately once `hmin` on `V \ {x}` is extracted. -/
theorem exists_copy_bookGraph_usesAtMostColors_two_of_monochromatic_star_four
    {m n : ℕ} (hn : 6 ≤ n) (hm : 5 * n - 1 ≤ 3 * m)
    (C : TopEdgeLabeling (Fin m) (Fin 3)) (x : Fin m) (c : Fin 3)
    (hx : ∀ (y : Fin m) (hy : x ≠ y), C.get x y hy = c)
    {block : {v : Fin m // v ≠ x} → Fin 4} {d₀ d₁ : Fin 3}
    {B : TopEdgeLabeling (Fin 4) (Fin 2)}
    (hmin : (C.pullback ⟨Subtype.val, Subtype.val_injective⟩).IsMinimalIndexedGallaiPartition
      block d₀ d₁ B) :
    ∃ f : Copy (bookGraph n) (⊤ : SimpleGraph (Fin m)), C.UsesAtMostColors f 2 := by
  let emb : {v : Fin m // v ≠ x} ↪ Fin m := ⟨Subtype.val, Subtype.val_injective⟩
  let C' : TopEdgeLabeling {v : Fin m // v ≠ x} (Fin 3) := C.pullback emb
  have hP := hmin.isIndexedGallaiPartition
  obtain ⟨i₁, i₂, i₃, i₄, hdisj, hk43, hk32, hk21, hsum, hblocks, _⟩ := sort_four_blocks block
  have hcard' : Fintype.card {v : Fin m // v ≠ x} = m - 1 := by
    rw [Fintype.card_subtype, show Finset.univ.filter (fun v : Fin m ↦ v ≠ x) =
      Finset.univ.erase x from by ext v; simp [Finset.mem_erase, ne_comm],
      Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
  rw [hcard'] at hsum
  by_cases hc_in : c = d₀ ∨ c = d₁
  · have hk123 := mainlem2_arith_case1 hn hm hsum hk43 hk32 hk21
    obtain ⟨y, hy⟩ := hP.blockFiber_nonempty i₄; have hby := mem_blockFiber.mp hy
    let T' : Finset {v : Fin m // v ≠ x} :=
      blockFiber block i₁ ∪ blockFiber block i₂ ∪ blockFiber block i₃
    have hS_card : n ≤ (T'.map emb).card := by
      rw [Finset.card_map, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨disjoint_blockFiber block hdisj.2.1, disjoint_blockFiber block hdisj.2.2.2.1⟩),
        Finset.card_union_of_disjoint (disjoint_blockFiber block hdisj.1)]
      exact hk123
    refine exists_copy_bookGraph_usesAtMostColors_two_of_finset y.2.symm hS_card
      (by rw [hx y.1 y.2.symm]; exact hc_in) fun w hw ↦ ?_
    obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp hw
    have hwi4 : block w' ≠ i₄ := by
      rcases Finset.mem_union.mp hw' with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · rw [mem_blockFiber.mp h1]; exact hdisj.2.2.1
        · rw [mem_blockFiber.mp h2]; exact hdisj.2.2.2.2.1
      · rw [mem_blockFiber.mp h3]; exact hdisj.2.2.2.2.2
    have hyw : y.1 ≠ emb w' := fun h ↦ hwi4 (by rw [← Subtype.ext h, hby])
    exact ⟨w'.2.symm, hyw, by dsimp [emb]; rw [hx w'.1 w'.2.symm]; exact hc_in,
      isGallaiPartition_get_mem hP (fun h ↦ hyw (congrArg Subtype.val h))
        (by rw [hby]; exact hwi4.symm)⟩
  push Not at hc_in
  obtain ⟨c', _, _, hc'_uniq⟩ :=
    third_fin_three (hmin.exists_adj_both_colors (by decide : 3 ≤ 4)).1
  have hc_uniq : ∀ z : Fin 3, z ≠ d₀ → z ≠ d₁ → z = c := fun z hz0 hz1 ↦
    (hc'_uniq z hz0 hz1).trans (hc'_uniq c hc_in.1 hc_in.2).symm
  by_cases hsub1 : n ≤ (blockFiber block i₁).card + (blockFiber block i₂).card
  · exact copy_pullback_usesAtMostColors emb (book_of_two_blocks_sum hP hdisj hsub1)
  obtain ⟨hsub2, _⟩ := mainlem2_arith_case2 hn hm hsum hk43 hk32 hk21 hsub1
  by_cases hex_edge : ∃ (a : Fin 4) (_ : a = i₂ ∨ a = i₃)
      (u v : {v : Fin m // v ≠ x}) (huv : u ≠ v),
      block u = a ∧ block v = a ∧ (C'.get u v huv = d₀ ∨ C'.get u v huv = d₁)
  · obtain ⟨a, ha, u, v, huv', hbu, hbv, hcuv⟩ := hex_edge
    have ha_le : (blockFiber block a).card ≤ (blockFiber block i₂).card :=
      ha.elim (fun h ↦ h ▸ le_rfl) (fun h ↦ h ▸ hk32)
    exact copy_pullback_usesAtMostColors emb (book_of_internal_edge hP huv' hbu hbv hcuv
      (by rw [hcard']; exact mainlem2_sub_arith hsub2 hsum ha_le))
  push Not at hex_edge
  have hinter_c : ∀ a : Fin 4, a = i₂ ∨ a = i₃ → ∀ {u v : {v : Fin m // v ≠ x}} (huv : u ≠ v),
      block u = a → block v = a → C'.get u v huv = c := fun a ha u v huv hbu hbv ↦
    hc_uniq _ (hex_edge a ha u v huv hbu hbv).1 (hex_edge a ha u v huv hbu hbv).2
  have star_of_match : ∀ (a l : Fin 4), a = i₂ ∨ a = i₃ → ∀ (hal : a ≠ l) (ha1 : a ≠ i₁)
      (hl1 : l ≠ i₁), n + 1 ≤ (blockFiber block i₁).card + (blockFiber block a).card +
        (blockFiber block l).card → B.get a i₁ ha1 = B.get a l hal →
      ∃ f : Copy (bookGraph n) (⊤ : SimpleGraph (Fin m)), C.UsesAtMostColors f 2 := by
    intro a l ha23 hal ha1 hl1 hsum_al hBeq
    obtain ⟨y, hy⟩ := hP.blockFiber_nonempty a; have hby := mem_blockFiber.mp hy
    let T' := blockFiber block i₁ ∪ blockFiber block l ∪ (blockFiber block a).erase y
    have hdisj1la : Disjoint (blockFiber block i₁ ∪ blockFiber block l)
        ((blockFiber block a).erase y) := Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by
      have hwa := mem_blockFiber.mp (Finset.mem_of_mem_erase hw2)
      exact (Finset.mem_union.mp hw1).elim (fun h ↦ ha1 (hwa.symm.trans (mem_blockFiber.mp h)))
        (fun h ↦ hal (hwa.symm.trans (mem_blockFiber.mp h)))
    have hS_card : n ≤ (T'.map emb).card := by
      rw [Finset.card_map, Finset.card_union_of_disjoint hdisj1la,
        Finset.card_union_of_disjoint (disjoint_blockFiber block hl1.symm),
        Finset.card_erase_of_mem hy]
      exact mainlem2_match_arith hsum_al (Finset.card_pos.mpr ⟨y, hy⟩)
    refine exists_copy_bookGraph_usesAtMostColors_two_of_finset y.2.symm hS_card
      (c₁ := c) (c₂ := if B.get a i₁ ha1 = 0 then d₀ else d₁)
      (Or.inl (hx y.1 y.2.symm)) fun w hw ↦ ?_
    obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp hw
    have hyw : y.1 ≠ emb w' := fun h ↦ by
      have hweq : w' = y := Subtype.ext h.symm
      rcases Finset.mem_union.mp hw' with h1l | ha'
      · exact (Finset.mem_union.mp h1l).elim
          (fun h1 ↦ ha1 (hby.symm.trans (hweq ▸ mem_blockFiber.mp h1)))
          (fun hl' ↦ hal (hby.symm.trans (hweq ▸ mem_blockFiber.mp hl')))
      · exact (Finset.mem_erase.mp ha').1 hweq
    have hyw' : y ≠ w' := fun h ↦ hyw (congrArg Subtype.val h)
    refine ⟨w'.2.symm, hyw, Or.inl (by dsimp [emb]; exact hx w'.1 w'.2.symm), ?_⟩
    change _ = c ∨ C'.get y w' hyw' = _
    rcases Finset.mem_union.mp hw' with h1l | ha'
    · refine Or.inr ((Finset.mem_union.mp h1l).elim (fun h1 ↦ ?_) (fun hl' ↦ ?_))
      · have hbw' := mem_blockFiber.mp h1
        rw [hP.get_eq hyw' (by rw [hby, hbw']; exact ha1), top_get_congr B _ ha1 hby hbw']
      · have hbw' := mem_blockFiber.mp hl'
        rw [hP.get_eq hyw' (by rw [hby, hbw']; exact hal),
          top_get_congr B _ hal hby hbw', ← hBeq]
    · exact Or.inl (hinter_c a ha23 hyw' hby (mem_blockFiber.mp (Finset.mem_of_mem_erase ha')))
  by_cases h23 : B.get i₂ i₁ hdisj.1.symm = B.get i₂ i₃ hdisj.2.2.2.1
  · exact star_of_match i₂ i₃ (Or.inl rfl) hdisj.2.2.2.1 hdisj.1.symm hdisj.2.1.symm (by omega) h23
  by_cases h24 : B.get i₂ i₁ hdisj.1.symm = B.get i₂ i₄ hdisj.2.2.2.2.1
  · exact star_of_match i₂ i₄ (Or.inl rfl) hdisj.2.2.2.2.1 hdisj.1.symm hdisj.2.2.1.symm
      (by omega) h24
  by_cases h32 : B.get i₃ i₁ hdisj.2.1.symm = B.get i₃ i₂ hdisj.2.2.2.1.symm
  · exact star_of_match i₃ i₂ (Or.inr rfl) hdisj.2.2.2.1.symm hdisj.2.1.symm hdisj.1.symm
      (by omega) h32
  by_cases h34 : B.get i₃ i₁ hdisj.2.1.symm = B.get i₃ i₄ hdisj.2.2.2.2.2
  · exact star_of_match i₃ i₄ (Or.inr rfl) hdisj.2.2.2.2.2 hdisj.2.1.symm hdisj.2.2.1.symm
      (by omega) h34
  exfalso
  let b : Fin 2 := B.get i₂ i₁ hdisj.1.symm
  have hb_31 : B.get i₃ i₁ hdisj.2.1.symm = b := by
    rw [top_get_comm B i₃ i₂ hdisj.2.2.2.1.symm] at h32; exact fin_two_eq_of_ne_right h32 h23
  have h24_eq : B.get i₂ i₄ hdisj.2.2.2.2.1 = B.get i₃ i₄ hdisj.2.2.2.2.2 := by
    rw [hb_31] at h34; exact fin_two_eq_of_ne_right (Ne.symm h24) (Ne.symm h34)
  have merge_contra : ∀ (a j₁ : Fin 4), j₁ ≠ a → ∀ (val : Fin 2),
      (∀ q (hqa : a ≠ q), B.get a q hqa = val) → False := by
    intro a j₁ hja val hval
    let cv : Fin 3 := if val = 0 then d₀ else d₁
    have huniform : ∀ {u v : {v : Fin m // v ≠ x}} (h : u ≠ v),
        block u = a → block v ≠ a → C'.get u v h = cv := fun {u v} huv hua hva ↦ by
      rw [hP.get_eq huv (by rw [hua]; exact hva.symm),
        top_get_congr B _ (by rw [← hua]; exact fun h ↦ hva (hua ▸ h.symm)) hua rfl,
        hval (block v) (fun h ↦ hva (hua ▸ h.symm))]
    obtain ⟨block', hP'⟩ := isGallaiPartition_two_merge_of_uniform hP.surjective hja cv huniform
    exact hmin.not_isIndexedGallaiPartition (by decide) block' cv cv (fun _ ↦ 0) hP'
  by_cases h14 : B.get i₁ i₄ hdisj.2.2.1 = b
  · refine merge_contra i₁ i₂ hdisj.1.symm b fun q hq ↦ ?_
    rcases hblocks q with hq1 | hq2 | hq3 | hq4
    · exact absurd hq1.symm hq
    · rw [top_get_congr B hq hdisj.1 rfl hq2, top_get_comm B i₁ i₂ hdisj.1]
    · rw [top_get_congr B hq hdisj.2.1 rfl hq3, top_get_comm B i₁ i₃ hdisj.2.1, hb_31]
    · rw [top_get_congr B hq hdisj.2.2.1 rfl hq4, h14]
  · let b' : Fin 2 := B.get i₂ i₄ hdisj.2.2.2.2.1
    have h14' : B.get i₁ i₄ hdisj.2.2.1 = b' := fin_two_eq_of_ne_right h14 (Ne.symm h24)
    refine merge_contra i₄ i₁ hdisj.2.2.1 b' fun q hq ↦ ?_
    rcases hblocks q with hq1 | hq2 | hq3 | hq4
    · rw [top_get_congr B hq hdisj.2.2.1.symm rfl hq1, top_get_comm B i₄ i₁ hdisj.2.2.1.symm, h14']
    · rw [top_get_congr B hq hdisj.2.2.2.2.1.symm rfl hq2,
        top_get_comm B i₄ i₂ hdisj.2.2.2.2.1.symm]
    · rw [top_get_congr B hq hdisj.2.2.2.2.2.symm rfl hq3,
        top_get_comm B i₄ i₃ hdisj.2.2.2.2.2.symm, ← h24_eq]
    · exact absurd hq4.symm hq

/-! ### 3. General Lower Bounds (Section 2) -/

private lemma usesAtMostColors_two_fin_three {V : Type*} {C : TopEdgeLabeling V (Fin 3)}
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

private lemma lt_weakenedGallaiRamseyNumber_of_avoid_fintype {V : Type*} [Fintype V]
    {t s : ℕ} (hs : 1 ≤ s) {W : Type*} [Finite W] {H : SimpleGraph W}
    (C : TopEdgeLabeling V (Fin t)) (hC : C.IsGallaiColoring)
    (havoid : ∀ f : Copy H (⊤ : SimpleGraph V), ¬ C.UsesAtMostColors f s) :
    Fintype.card V < weakenedGallaiRamseyNumber t s H := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  refine lt_weakenedGallaiRamseyNumber_of_avoid hs (C.pullback e.symm.toEmbedding)
    (hC.pullback _) fun f hf ↦ ?_
  obtain ⟨g, hg⟩ := copy_pullback_usesAtMostColors e.symm.toEmbedding ⟨f, hf⟩
  exact havoid g hg

private def blowupWithApexFun {k q : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (u v : Option (Fin k × Fin q)) : Fin 3 :=
  match u, v with
  | none, _ | _, none => 2
  | some (i, _), some (j, _) => if i = j then 2 else if H.Adj i j then 0 else 1

private lemma blowupWithApexFun_symm {k q : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (u v : Option (Fin k × Fin q)) : blowupWithApexFun H u v = blowupWithApexFun H v u := by
  rcases u with _ | ⟨i, _⟩ <;> rcases v with _ | ⟨j, _⟩ <;> simp [blowupWithApexFun]
  by_cases hij : i = j <;> simp [hij, ne_comm, H.adj_comm]

private def blowupWithApex {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] (q : ℕ) :
    TopEdgeLabeling (Option (Fin k × Fin q)) (Fin 3) :=
  EdgeLabeling.mk (fun u v _ ↦ blowupWithApexFun H u v)
    (fun u v _ ↦ blowupWithApexFun_symm H v u)

private lemma blowupWithApex_get {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] (q : ℕ)
    {u v : Option (Fin k × Fin q)} (huv : u ≠ v) :
    (blowupWithApex H q).get u v huv = blowupWithApexFun H u v := rfl

private lemma blowupWithApex_isGallaiColoring {k : ℕ} (H : SimpleGraph (Fin k))
    [DecidableRel H.Adj] (q : ℕ) : (blowupWithApex H q).IsGallaiColoring := by
  rw [TopEdgeLabeling.isGallaiColoring_iff]
  intro x y z _ _ _
  simp only [blowupWithApex_get]
  rcases x with _ | ⟨i₁, _⟩; · exact Or.inr (Or.inr (by cases z <;> rfl))
  rcases y with _ | ⟨i₂, _⟩; · exact Or.inl rfl
  rcases z with _ | ⟨i₃, _⟩; · exact Or.inr (Or.inl rfl)
  dsimp [blowupWithApexFun]
  by_cases h12 : i₁ = i₂; · subst h12; exact Or.inr (Or.inl (by simp [H.adj_comm, eq_comm]))
  by_cases h13 : i₁ = i₃; · subst h13; exact Or.inl (by simp [h12, Ne.symm h12, H.adj_comm])
  by_cases h23 : i₂ = i₃
  · subst h23; exact Or.inr (Or.inr (by simp [h12, Ne.symm h12, H.adj_comm]))
  simp only [h12, Ne.symm h13, h23, ↓reduceIte]; split_ifs <;> simp

private lemma blowupWithApex_zero_one_adj_iff {k : ℕ} (H : SimpleGraph (Fin k))
    [DecidableRel H.Adj] (q : ℕ) {u v : Option (Fin k × Fin q)} :
    ((blowupWithApex H q).labelGraph 0 ⊔ (blowupWithApex H q).labelGraph 1).Adj u v ↔
      ∃ (i j : Fin k) (a b : Fin q), i ≠ j ∧ u = some (i, a) ∧ v = some (j, b) := by
  rw [sup_adj, TopEdgeLabeling.labelGraph_adj, TopEdgeLabeling.labelGraph_adj]
  constructor
  · rintro (⟨_, hc⟩ | ⟨_, hc⟩) <;>
      · rcases u with _ | ⟨i, a⟩ <;> rcases v with _ | ⟨j, b⟩ <;>
          simp only [blowupWithApex_get, blowupWithApexFun] at hc
        all_goals try exact False.elim (by omega)
        split_ifs at hc with hij
        · exact False.elim (by omega)
        · exact ⟨i, j, a, b, hij, rfl, rfl⟩
        · exact ⟨i, j, a, b, hij, rfl, rfl⟩
  · rintro ⟨i, j, a, b, hij, rfl, rfl⟩
    have huv : (some (i, a) : Option (Fin k × Fin q)) ≠ some (j, b) :=
      fun h ↦ hij (congrArg Prod.fst (Option.some.inj h))
    by_cases hadj : H.Adj i j
    · exact Or.inl ⟨huv, by simp [blowupWithApex_get, blowupWithApexFun, hij, hadj]⟩
    · exact Or.inr ⟨huv, by simp [blowupWithApex_get, blowupWithApexFun, hij, hadj]⟩

private lemma blowupWithApex_zero_two_adj_some_iff {k : ℕ} (H : SimpleGraph (Fin k))
    [DecidableRel H.Adj] (q : ℕ) (i j : Fin k) (a b : Fin q) :
    ((blowupWithApex H q).labelGraph 0 ⊔ (blowupWithApex H q).labelGraph 2).Adj
      (some (i, a)) (some (j, b)) ↔ (i, a) ≠ (j, b) ∧ (i = j ∨ H.Adj i j) := by
  rw [sup_adj, TopEdgeLabeling.labelGraph_adj, TopEdgeLabeling.labelGraph_adj]
  constructor
  · rintro (⟨huv, hc⟩ | ⟨huv, hc⟩) <;>
      have hne : (i, a) ≠ (j, b) := fun h ↦ huv (congrArg Option.some h) <;>
      simp only [blowupWithApex_get, blowupWithApexFun] at hc <;> split_ifs at hc with hij hadj
    exacts [False.elim (by omega), ⟨hne, Or.inr hadj⟩, False.elim (by omega),
      ⟨hne, Or.inl hij⟩, False.elim (by omega), False.elim (by omega)]
  · rintro ⟨hne, hij | hadj⟩
    · exact Or.inr ⟨fun h ↦ hne (Option.some.inj h),
        by simp [blowupWithApex_get, blowupWithApexFun, hij]⟩
    · exact Or.inl ⟨fun h ↦ hne (Option.some.inj h),
        by simp [blowupWithApex_get, blowupWithApexFun, hadj.ne, hadj]⟩

private lemma blowupWithApex_one_two_eq {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    [DecidableRel Hᶜ.Adj] (q : ℕ) :
    (blowupWithApex H q).labelGraph 1 ⊔ (blowupWithApex H q).labelGraph 2 =
      (blowupWithApex Hᶜ q).labelGraph 0 ⊔ (blowupWithApex Hᶜ q).labelGraph 2 := by
  ext u v
  simp only [sup_adj, TopEdgeLabeling.labelGraph_adj, blowupWithApex_get]
  rcases u with _ | ⟨i, a⟩ <;> rcases v with _ | ⟨j, b⟩ <;> simp only [blowupWithApexFun]
  · simp
  · simp
  · simp
  · by_cases hij : i = j <;> by_cases hab : a = b <;> by_cases hadj : H.Adj i j <;>
      simp [hij, hab, hadj]

private lemma blowupWithApex_zero_one_card_le {k : ℕ} (H : SimpleGraph (Fin k))
    [DecidableRel H.Adj] (q : ℕ) {u v : Option (Fin k × Fin q)}
    (huv : ((blowupWithApex H q).labelGraph 0 ⊔ (blowupWithApex H q).labelGraph 1).Adj u v)
    {S : Finset (Option (Fin k × Fin q))}
    (hS : ∀ w ∈ S,
      ((blowupWithApex H q).labelGraph 0 ⊔ (blowupWithApex H q).labelGraph 1).Adj u w ∧
      ((blowupWithApex H q).labelGraph 0 ⊔ (blowupWithApex H q).labelGraph 1).Adj v w) :
    S.card ≤ (k - 2) * q := by
  classical
  obtain ⟨i, j, _, _, hij, rfl, rfl⟩ := (blowupWithApex_zero_one_adj_iff H q).mp huv
  let T : Finset (Fin k × Fin q) := ((Finset.univ.erase i).erase j) ×ˢ Finset.univ
  have hsub : S ⊆ T.image Option.some := fun w hw ↦ by
    obtain ⟨h1, h2⟩ := hS w hw
    rw [blowupWithApex_zero_one_adj_iff] at h1 h2
    obtain ⟨i', r₁, _, c₁, hir, heq1, rfl⟩ := h1
    obtain ⟨j', r₂, _, _, hjr, heq2, heq3⟩ := h2
    have hr : r₁ = r₂ := congrArg Prod.fst (Option.some.inj heq3)
    have hi' : i' = i := (congrArg Prod.fst (Option.some.inj heq1)).symm
    have hj' : j' = j := (congrArg Prod.fst (Option.some.inj heq2)).symm
    exact Finset.mem_image.mpr ⟨(r₁, c₁), Finset.mem_product.mpr ⟨Finset.mem_erase.mpr
      ⟨fun h ↦ hjr ((hj'.trans h.symm).trans hr),
       Finset.mem_erase.mpr ⟨fun h ↦ hir (hi'.trans h.symm), Finset.mem_univ _⟩⟩,
      Finset.mem_univ _⟩, rfl⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, Nat.sub_sub]

private lemma blowupWithApex_zero_two_card_le {k : ℕ} (H : SimpleGraph (Fin k))
    [DecidableRel H.Adj] (q : ℕ) (hq : 1 ≤ q) (hdeg : ∀ i : Fin k, H.degree i ≤ 2)
    (hfree : (bookGraph 1).Free H) {u v : Option (Fin k × Fin q)}
    (huv : ((blowupWithApex H q).labelGraph 0 ⊔ (blowupWithApex H q).labelGraph 2).Adj u v)
    {S : Finset (Option (Fin k × Fin q))}
    (hS : ∀ w ∈ S,
      ((blowupWithApex H q).labelGraph 0 ⊔ (blowupWithApex H q).labelGraph 2).Adj u w ∧
      ((blowupWithApex H q).labelGraph 0 ⊔ (blowupWithApex H q).labelGraph 2).Adj v w) :
    S.card ≤ 3 * q - 1 ∧ (none ∉ S → u ≠ none → v ≠ none → S.card ≤ 3 * q - 2) := by
  classical
  let G := (blowupWithApex H q).labelGraph 0 ⊔ (blowupWithApex H q).labelGraph 2
  have hT_le : ∀ i : Fin k,
      (insert i (H.neighborFinset i) ×ˢ (Finset.univ : Finset (Fin q))).card ≤ 3 * q := fun i ↦ by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have hR : (insert i (H.neighborFinset i)).card ≤ 3 := by
      have := hdeg i; rw [← SimpleGraph.card_neighborFinset_eq_degree] at this
      exact (Finset.card_insert_le i _).trans (by omega)
    exact Nat.mul_le_mul_right q hR
  have hsub_star : ∀ (i : Fin k) (a : Fin q) {S' : Finset (Option (Fin k × Fin q))},
      (∀ w ∈ S', G.Adj (some (i, a)) w ∧ w ≠ none) →
      S' ⊆ ((insert i (H.neighborFinset i) ×ˢ (Finset.univ : Finset (Fin q))).erase
        (i, a)).image Option.some := by
    intro i a S' hS' w hw
    obtain ⟨hw1, hwn⟩ := hS' w hw
    rcases w with _ | ⟨r, c⟩
    · exact False.elim (hwn rfl)
    · obtain ⟨h1, hr1⟩ := (blowupWithApex_zero_two_adj_some_iff H q i r a c).mp hw1
      exact Finset.mem_image.mpr ⟨(r, c), Finset.mem_erase.mpr ⟨h1.symm, Finset.mem_product.mpr
        ⟨hr1.elim (fun h ↦ h ▸ Finset.mem_insert_self _ _)
          (fun hir ↦ Finset.mem_insert_of_mem ((H.mem_neighborFinset i r).mpr hir)),
         Finset.mem_univ c⟩⟩, rfl⟩
  have hnone_some : ∀ (j : Fin k) (b : Fin q) {S' : Finset (Option (Fin k × Fin q))},
      (∀ w ∈ S', G.Adj none w ∧ G.Adj (some (j, b)) w) → S'.card ≤ 3 * q - 1 := fun j b S' hS' ↦ by
    have hjb : (j, b) ∈ insert j (H.neighborFinset j) ×ˢ (Finset.univ : Finset (Fin q)) :=
      Finset.mem_product.mpr ⟨Finset.mem_insert_self j _, Finset.mem_univ b⟩
    refine (Finset.card_le_card (hsub_star j b fun w hw ↦
      ⟨(hS' w hw).2, fun h ↦ G.loopless.irrefl none (h ▸ (hS' w hw).1)⟩)).trans
      (Finset.card_image_le.trans ?_)
    rw [Finset.card_erase_of_mem hjb]; have := hT_le j; omega
  rcases u with _ | ⟨i, a⟩ <;> rcases v with _ | ⟨j, b⟩
  · exact False.elim (G.loopless.irrefl none huv)
  · exact ⟨hnone_some j b hS, fun _ hu _ ↦ False.elim (hu rfl)⟩
  · exact ⟨hnone_some i a (fun w hw ↦ (hS w hw).symm), fun _ _ hv ↦ False.elim (hv rfl)⟩
  · have h_erase : (S.erase none).card ≤ 3 * q - 2 := by
      obtain ⟨hne, hij | hadj⟩ := (blowupWithApex_zero_two_adj_some_iff H q i j a b).mp huv
      · subst hij
        let T := insert i (H.neighborFinset i) ×ˢ (Finset.univ : Finset (Fin q))
        have hsub : S.erase none ⊆ ((T.erase (i, a)).erase (i, b)).image Option.some := by
          have h1 := hsub_star i a (S' := S.erase none) fun w hw ↦
            ⟨(hS _ (Finset.mem_erase.mp hw).2).1, (Finset.mem_erase.mp hw).1⟩
          intro w hw; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (h1 hw)
          exact Finset.mem_image.mpr ⟨p, Finset.mem_erase.mpr ⟨fun h ↦ by
            have := (hS _ (Finset.mem_erase.mp hw).2).2; rw [h] at this
            exact G.loopless.irrefl _ this, hp⟩, rfl⟩
        have hia : (i, a) ∈ T :=
          Finset.mem_product.mpr ⟨Finset.mem_insert_self i _, Finset.mem_univ a⟩
        have hib : (i, b) ∈ T :=
          Finset.mem_product.mpr ⟨Finset.mem_insert_self i _, Finset.mem_univ b⟩
        refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hib⟩),
          Finset.card_erase_of_mem hia]
        have := hT_le i; dsimp [T]; omega
      · have htri : ∀ r : Fin k, ¬ (H.Adj i r ∧ H.Adj j r) := fun r ⟨hir, hjr⟩ ↦ by
          have h1 := bookFree_iff_forall_commonNeighbors_lt.mp hfree hadj
          have hpos : 0 < (H.neighborFinset i ∩ H.neighborFinset j).card := Finset.card_pos.mpr
            ⟨r, Finset.mem_inter.mpr
              ⟨(H.mem_neighborFinset i r).mpr hir, (H.mem_neighborFinset j r).mpr hjr⟩⟩
          omega
        let T₁ := (Finset.univ.erase a : Finset (Fin q)).image (fun c ↦ some (i, c))
        let T₂ := (Finset.univ.erase b : Finset (Fin q)).image (fun c ↦ some (j, c))
        have hsub : S.erase none ⊆ T₁ ∪ T₂ := fun w hw ↦ by
          have hw_in := (Finset.mem_erase.mp hw).2
          rcases w with _ | ⟨r, c⟩
          · exact False.elim ((Finset.mem_erase.mp hw).1 rfl)
          · obtain ⟨h1, hr1⟩ :=
              (blowupWithApex_zero_two_adj_some_iff H q i r a c).mp (hS _ hw_in).1
            obtain ⟨h2, hr2⟩ :=
              (blowupWithApex_zero_two_adj_some_iff H q j r b c).mp (hS _ hw_in).2
            rcases hr1 with rfl | hir <;> rcases hr2 with hrj | hjr
            · exact False.elim (hadj.ne hrj.symm)
            · exact Finset.mem_union_left _ (Finset.mem_image.mpr
                ⟨c, Finset.mem_erase.mpr
                  ⟨fun h ↦ h1 (Prod.ext rfl h.symm), Finset.mem_univ _⟩, rfl⟩)
            · subst hrj
              exact Finset.mem_union_right _ (Finset.mem_image.mpr
                ⟨c, Finset.mem_erase.mpr
                  ⟨fun h ↦ h2 (Prod.ext rfl h.symm), Finset.mem_univ _⟩, rfl⟩)
            · exact False.elim (htri r ⟨hir, hjr⟩)
        refine (Finset.card_le_card hsub).trans ((Finset.card_union_le T₁ T₂).trans ?_)
        have h1 : T₁.card ≤ q - 1 := Finset.card_image_le.trans (by
          rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin])
        have h2 : T₂.card ≤ q - 1 := Finset.card_image_le.trans (by
          rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin])
        omega
    refine ⟨?_, fun hnS _ _ ↦ by rwa [Finset.erase_eq_of_notMem hnS] at h_erase⟩
    by_cases hns : none ∈ S
    · have := Finset.card_erase_add_one hns; omega
    · rw [Finset.erase_eq_of_notMem hns] at h_erase; omega

private lemma blowupWithApex_avoid {k q n : ℕ} (H : SimpleGraph (Fin k))
    [DecidableRel H.Adj] [DecidableRel Hᶜ.Adj] (hq : 1 ≤ q)
    (hdeg : ∀ i : Fin k, H.degree i ≤ 2) (hdegc : ∀ i : Fin k, Hᶜ.degree i ≤ 2)
    (hfree : (bookGraph 1).Free H) (hfreec : (bookGraph 1).Free Hᶜ)
    (h01 : (k - 2) * q < n) (h02 : 3 * q - 2 < n)
    (f : Copy (bookGraph n) (⊤ : SimpleGraph (Option (Fin k × Fin q))))
    (hf : (blowupWithApex H q).UsesAtMostColors f 2)
    (hapex : (∃ w : Fin 2 ⊕ Fin n, f w = none) → 3 * q - 1 < n) : False := by
  classical
  obtain ⟨a, b, hab, huv, hadj⟩ := usesAtMostColors_two_fin_three f hf
  let S : Finset (Option (Fin k × Fin q)) := Finset.univ.image (fun j : Fin n ↦ f (.inr j))
  have hS_card : S.card = n :=
    (Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inr.inj (f.injective h))).trans
      (Finset.card_fin n)
  have hS : ∀ w ∈ S,
      ((blowupWithApex H q).labelGraph a ⊔ (blowupWithApex H q).labelGraph b).Adj
        (f (.inl 0)) w ∧
      ((blowupWithApex H q).labelGraph a ⊔ (blowupWithApex H q).labelGraph b).Adj
        (f (.inl 1)) w := fun w hw ↦ by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hw; exact hadj j
  have finish_zero_two : ∀ {H' : SimpleGraph (Fin k)} [DecidableRel H'.Adj],
      (∀ i : Fin k, H'.degree i ≤ 2) → (bookGraph 1).Free H' →
      ((blowupWithApex H' q).labelGraph 0 ⊔ (blowupWithApex H' q).labelGraph 2).Adj
        (f (.inl 0)) (f (.inl 1)) →
      (∀ w ∈ S,
        ((blowupWithApex H' q).labelGraph 0 ⊔ (blowupWithApex H' q).labelGraph 2).Adj
          (f (.inl 0)) w ∧
        ((blowupWithApex H' q).labelGraph 0 ⊔ (blowupWithApex H' q).labelGraph 2).Adj
          (f (.inl 1)) w) → False := by
    intro H' _ hd' hf' huv' hS'
    obtain ⟨hle1, hle2⟩ := blowupWithApex_zero_two_card_le H' q hq hd' hf' huv' hS'
    by_cases hnone : ∃ w : Fin 2 ⊕ Fin n, f w = none
    · have := hapex hnone; omega
    · push Not at hnone
      have hnS : none ∉ S := fun h ↦ by
        obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h; exact hnone (.inr j) hj
      have := hle2 hnS (hnone (.inl 0)) (hnone (.inl 1)); omega
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have := blowupWithApex_zero_one_card_le H q huv hS; omega
  · exact finish_zero_two hdeg hfree huv hS
  · rw [blowupWithApex_one_two_eq H q] at huv; simp_rw [blowupWithApex_one_two_eq H q] at hS
    exact finish_zero_two hdegc hfreec huv hS

/-- **Theorem `thm:General-Lower-Bound`**: for every `t ≥ 3` and `n ≥ 3`, the weakened
Gallai–Ramsey number `gr^t_2(B_n)` satisfies the piecewise mod-`3` lower bound
`(4n + 6)/3`, `(5n + 1)/3`, or `(4n + 7)/3`. -/
theorem general_lower_bound_weakenedGallaiRamseyNumber_bookGraph
    (t n : ℕ) (ht : 3 ≤ t) (hn : 3 ≤ n) :
    (if n % 3 = 0 then (4 * n + 6) / 3
     else if n % 3 = 1 then (5 * n + 1) / 3
     else (4 * n + 7) / 3) ≤ weakenedGallaiRamseyNumber t 2 (bookGraph n) := by
  refine le_trans ?_
    (weakenedGallaiRamseyNumber_mono_palette (by decide : 1 ≤ 2) ht (bookGraph n))
  classical
  have hmod : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
  have hmod_lt : n % 3 < 3 := Nat.mod_lt n (by decide)
  have hd : ∀ i : Fin 4, (pathGraph 4).degree i ≤ 2 := fun i ↦ by revert i; decide
  have hdc : ∀ i : Fin 4, (pathGraph 4)ᶜ.degree i ≤ 2 := fun i ↦ by revert i; decide
  have hf : (bookGraph 1).Free (pathGraph 4) :=
    bookFree_iff_forall_commonNeighbors_lt.mpr (by decide)
  have hfc : (bookGraph 1).Free (pathGraph 4)ᶜ :=
    bookFree_iff_forall_commonNeighbors_lt.mpr (by decide)
  have hpc : ∀ i : Fin 5, paleyFiveᶜ.degree i ≤ 2 := fun i ↦ by
    rw [SimpleGraph.degree_compl, Fintype.card_fin, isRegularOfDegree_paleyFive i]
  have h_apex : ∀ {k q : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] [DecidableRel Hᶜ.Adj],
      1 ≤ q → (∀ i : Fin k, H.degree i ≤ 2) → (∀ i : Fin k, Hᶜ.degree i ≤ 2) →
      (bookGraph 1).Free H → (bookGraph 1).Free Hᶜ → (k - 2) * q < n → 3 * q - 1 < n →
      k * q + 2 ≤ weakenedGallaiRamseyNumber 3 2 (bookGraph n) := by
    intro k q H _ _ hq hd' hdc' hf' hfc' h01 h02
    have hlt := lt_weakenedGallaiRamseyNumber_of_avoid_fintype (by decide : 1 ≤ 2)
      (blowupWithApex H q) (blowupWithApex_isGallaiColoring H q) fun f hfC ↦
      blowupWithApex_avoid H hq hd' hdc' hf' hfc' h01 (by omega) f hfC (fun _ ↦ h02)
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hlt
    exact hlt
  rcases Nat.lt_trichotomy (n % 3) 1 with h0 | h1 | h2
  · have hm0 : n % 3 = 0 := by omega
    have hle := h_apex (pathGraph 4) (by omega) hd hdc hf hfc
      (by omega : (4 - 2) * (n / 3) < n) (by omega : 3 * (n / 3) - 1 < n)
    have hlhs : (if n % 3 = 0 then (4 * n + 6) / 3 else if n % 3 = 1 then (5 * n + 1) / 3
        else (4 * n + 7) / 3) = 4 * (n / 3) + 2 := by simp only [hm0, ↓reduceIte]; omega
    rw [hlhs]; exact hle
  · have hle := h_apex paleyFive (by omega) (fun i ↦ (isRegularOfDegree_paleyFive i).le)
      hpc bookFree_paleyFive bookFree_compl_paleyFive
      (by omega : (5 - 2) * (n / 3) < n) (by omega : 3 * (n / 3) - 1 < n)
    have hlhs : (if n % 3 = 0 then (4 * n + 6) / 3 else if n % 3 = 1 then (5 * n + 1) / 3
        else (4 * n + 7) / 3) = 5 * (n / 3) + 2 := by
      simp only [h1, Nat.one_ne_zero, ↓reduceIte]; omega
    rw [hlhs]; exact hle
  · have hm2 : n % 3 = 2 := by omega
    let q := n / 3 + 1
    let emb : Fin 4 × Fin q ↪ Option (Fin 4 × Fin q) := ⟨Option.some, fun _ _ ↦ Option.some.inj⟩
    have hlt := lt_weakenedGallaiRamseyNumber_of_avoid_fintype (by decide : 1 ≤ 2)
      ((blowupWithApex (pathGraph 4) q).pullback emb)
      ((blowupWithApex_isGallaiColoring _ q).pullback emb)
      fun f hfC ↦ by
      obtain ⟨S, hScard, hSmem⟩ := TopEdgeLabeling.usesAtMostColors_iff.mp hfC
      refine blowupWithApex_avoid (pathGraph 4) (by omega) hd hdc hf hfc
        (by omega : (4 - 2) * q < n) (by omega : 3 * q - 2 < n) (copyCompEmb emb f)
        (TopEdgeLabeling.usesAtMostColors_iff.mpr ⟨S, hScard, fun u v huv ↦ hSmem u v huv⟩)
        (fun ⟨w, hw⟩ ↦ False.elim (Option.some_ne_none (f w) hw))
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hlt
    have hlhs : (if n % 3 = 0 then (4 * n + 6) / 3 else if n % 3 = 1 then (5 * n + 1) / 3
        else (4 * n + 7) / 3) = 4 * q + 1 := by simp only [hm2, Nat.reduceEqDiff, ↓reduceIte]; omega
    rw [hlhs]; exact hlt

private def doubleBlockColoring {k : ℕ} (C : TopEdgeLabeling (Fin k) (Fin 2)) :
    TopEdgeLabeling (Fin 2 × Fin k) (Fin 3) :=
  EdgeLabeling.mk
    (fun u v huv ↦
      if h1 : u.1 = v.1 then
        if C.get u.2 v.2 (fun h2 ↦ huv (Prod.ext h1 h2)) = 0 then 1 else 2
      else 0)
    (fun u v huv ↦ by
      by_cases h1 : u.1 = v.1
      · have hne : u.2 ≠ v.2 := fun h2 ↦ huv (Prod.ext h1 h2)
        have hcomm : C.get v.2 u.2 hne.symm = C.get u.2 v.2 hne := top_get_comm C v.2 u.2 _
        split_ifs <;> simp_all
      · split_ifs <;> simp_all [eq_comm])

private lemma doubleBlockColoring_get {k : ℕ} (C : TopEdgeLabeling (Fin k) (Fin 2))
    {u v : Fin 2 × Fin k} (huv : u ≠ v) :
    (doubleBlockColoring C).get u v huv =
      if h1 : u.1 = v.1 then
        if C.get u.2 v.2 (fun h2 ↦ huv (Prod.ext h1 h2)) = 0 then 1 else 2
      else 0 := rfl

private lemma doubleBlockColoring_get_eq {k : ℕ} (C : TopEdgeLabeling (Fin k) (Fin 2))
    {u v : Fin 2 × Fin k} (huv : u ≠ v) (h1 : u.1 = v.1) :
    (doubleBlockColoring C).get u v huv =
      if C.get u.2 v.2 (fun h2 ↦ huv (Prod.ext h1 h2)) = 0 then 1 else 2 := by
  simp only [doubleBlockColoring_get, h1, ↓reduceDIte]

private lemma doubleBlockColoring_isGallaiColoring {k : ℕ} (C : TopEdgeLabeling (Fin k) (Fin 2)) :
    (doubleBlockColoring C).IsGallaiColoring := by
  rw [TopEdgeLabeling.isGallaiColoring_iff]
  intro x y z hxy hyz hzx
  by_cases h1 : x.1 = y.1 ∧ x.1 = z.1
  · have hyz1 : y.1 = z.1 := h1.1.symm.trans h1.2
    have hzx1 : z.1 = x.1 := h1.2.symm
    rw [doubleBlockColoring_get_eq C hxy h1.1, doubleBlockColoring_get_eq C hyz hyz1,
      doubleBlockColoring_get_eq C hzx hzx1]
    split_ifs <;> simp
  · simp only [doubleBlockColoring_get]
    rcases eq_zero_or_one_fin_two x.1 with hx | hx <;>
      rcases eq_zero_or_one_fin_two y.1 with hy | hy <;>
      rcases eq_zero_or_one_fin_two z.1 with hz | hz <;>
      simp [hx, hy, hz] at h1 ⊢

/-- **Theorem `critlower`**: if `1 ≤ n`, `3 ≤ t`, and `C` is a `2`-coloring of `K_k` avoiding
monochromatic `B_n` and `K_{1, ⌊(n + k - 1) / 2⌋ + 1}`, then `2 * k + 1 ≤ gr^t_2(B_{n + k})`.
GENERALIZES: weakens `2 ≤ n` to `1 ≤ n` (needed for `B_6` in Section 4) and omits the redundant
`k < r(B_n, B_n)` hypothesis (implied by `hbook`). -/
theorem critlower_weakenedGallaiRamseyNumber_bookGraph
    {n t k : ℕ} (hn : 1 ≤ n) (ht : 3 ≤ t) (C : TopEdgeLabeling (Fin k) (Fin 2))
    (hbook : ∀ i : Fin 2, (bookGraph n).Free (C.labelGraph i))
    (hstar : ∀ i : Fin 2, (starGraph (0 : Fin ((n + k - 1) / 2 + 2))).Free (C.labelGraph i)) :
    2 * k + 1 ≤ weakenedGallaiRamseyNumber t 2 (bookGraph (n + k)) := by
  refine le_trans ?_
    (weakenedGallaiRamseyNumber_mono_palette (by decide : 1 ≤ 2) ht (bookGraph (n + k)))
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hcard := card_le_weakenedGallaiRamseyNumber (t := 3) (s := 2) (by decide) (by decide)
      (bookGraph (n + 0))
    simp only [Fintype.card_sum, Fintype.card_fin] at hcard; omega
  classical
  let C' := doubleBlockColoring C
  have h_one_two : ∀ x y : Fin 2 × Fin k,
      (C'.labelGraph 1 ⊔ C'.labelGraph 2).Adj x y → x.1 = y.1 := fun x y hxy ↦ by
    rcases (sup_adj ..).mp hxy with h | h <;>
      obtain ⟨_, hc⟩ := (TopEdgeLabeling.labelGraph_adj x y).mp h <;>
      rw [doubleBlockColoring_get] at hc <;> split_ifs at hc with h1 <;> first | exact h1 | omega
  have h_zero_col : ∀ (i : Fin 2) (x y : Fin 2 × Fin k),
      (C'.labelGraph 0 ⊔ C'.labelGraph (if i = 0 then 1 else 2)).Adj x y →
      x.1 = y.1 → (C.labelGraph i).Adj x.2 y.2 := fun i x y hxy h1 ↦ by
    have hne : x.2 ≠ y.2 := fun h2 ↦
      ((C'.labelGraph 0 ⊔ C'.labelGraph (if i = 0 then 1 else 2)).ne_of_adj hxy) (Prod.ext h1 h2)
    rw [TopEdgeLabeling.labelGraph_adj]
    refine ⟨hne, ?_⟩
    rcases (sup_adj ..).mp hxy with h | h
    · obtain ⟨_, hc⟩ := (TopEdgeLabeling.labelGraph_adj x y).mp h
      rw [doubleBlockColoring_get_eq C _ h1] at hc
      split_ifs at hc <;> omega
    · obtain ⟨_, hc⟩ := (TopEdgeLabeling.labelGraph_adj x y).mp h
      rw [doubleBlockColoring_get_eq C _ h1] at hc
      by_cases hc0 : C.get x.2 y.2 hne = 0
      · rcases eq_zero_or_one_fin_two i with rfl | rfl
        · exact hc0
        · simp [hc0] at hc
      · rcases eq_zero_or_one_fin_two i with rfl | rfl
        · simp [hc0] at hc
        · have := Fin.is_lt (C.get x.2 y.2 hne); omega
  have hlt := lt_weakenedGallaiRamseyNumber_of_avoid_fintype (by decide : 1 ≤ 2) C'
    (doubleBlockColoring_isGallaiColoring C) fun f hf ↦ by
    obtain ⟨a, b, hab, huv, hadj⟩ := usesAtMostColors_two_fin_three f hf
    let u := f (.inl 0); let v := f (.inl 1)
    let S : Finset (Fin 2 × Fin k) := Finset.univ.image (fun j : Fin (n + k) ↦ f (.inr j))
    have hS_card : S.card = n + k :=
      (Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inr.inj (f.injective h))).trans
        (Finset.card_fin (n + k))
    have hS : ∀ w ∈ S, (C'.labelGraph a ⊔ C'.labelGraph b).Adj u w ∧
        (C'.labelGraph a ⊔ C'.labelGraph b).Adj v w := fun w hw ↦ by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hw; exact hadj j
    have case_zero : ∀ i : Fin 2,
        (C'.labelGraph 0 ⊔ C'.labelGraph (if i = 0 then 1 else 2)).Adj u v →
        (∀ w ∈ S,
          (C'.labelGraph 0 ⊔ C'.labelGraph (if i = 0 then 1 else 2)).Adj u w ∧
          (C'.labelGraph 0 ⊔ C'.labelGraph (if i = 0 then 1 else 2)).Adj v w) → False := by
      intro i huv_i hS_i
      have hdeg_i : ∀ x : Fin k, (C.labelGraph i).degree x ≤ (n + k - 1) / 2 := fun x ↦ by
        have hns := hstar i; rw [Free, starGraph_isContained_iff_exists_le_degree] at hns
        push Not at hns; have := hns x; omega
      have hbook_i : (C.labelGraph i).bookSize < n := (free_bookGraph_iff hn).mp (hbook i)
      by_cases huv1 : u.1 = v.1
      · have hadjC : (C.labelGraph i).Adj u.2 v.2 := h_zero_col i u v huv_i huv1
        have hcn_le : ((C.labelGraph i).neighborFinset u.2 ∩
            (C.labelGraph i).neighborFinset v.2).card ≤ n - 1 :=
          Nat.le_sub_one_of_lt ((card_inter_neighborFinset_le_bookSize hadjC).trans_lt hbook_i)
        let S0 := S.filter (fun w : Fin 2 × Fin k ↦ w.1 = u.1)
        let S1 := S.filter (fun w : Fin 2 × Fin k ↦ w.1 ≠ u.1)
        have hS0_le : S0.card ≤ ((C.labelGraph i).neighborFinset u.2 ∩
            (C.labelGraph i).neighborFinset v.2).card :=
          card_snd_le_of_eq
            (fun w hw ↦ by
              have hw' := Finset.mem_filter.mp hw
              exact Finset.mem_inter.mpr
                ⟨((C.labelGraph i).mem_neighborFinset u.2 w.2).mpr
                  (h_zero_col i u w (hS_i w hw'.1).1 hw'.2.symm),
                 ((C.labelGraph i).mem_neighborFinset v.2 w.2).mpr
                  (h_zero_col i v w (hS_i w hw'.1).2 (huv1.symm.trans hw'.2.symm))⟩)
            (fun w₁ hw₁ w₂ hw₂ ↦
              (Finset.mem_filter.mp hw₁).2.trans (Finset.mem_filter.mp hw₂).2.symm)
        have hS1_le : S1.card ≤ k := by
          refine (card_snd_le_of_eq (T := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
            (fun w₁ hw₁ w₂ hw₂ ↦ fin_two_eq_of_ne_right
              (Finset.mem_filter.mp hw₁).2 (Finset.mem_filter.mp hw₂).2)).trans_eq ?_
          rw [Finset.card_univ, Fintype.card_fin]
        have hsum := Finset.card_filter_add_card_filter_not
          (s := S) (p := fun w : Fin 2 × Fin k ↦ w.1 = u.1)
        change S0.card + S1.card = S.card at hsum; omega
      · have hdeg_flt : ∀ z : Fin 2 × Fin k, (∀ w ∈ S, w.1 = z.1 →
            (C'.labelGraph 0 ⊔ C'.labelGraph (if i = 0 then 1 else 2)).Adj z w) →
            (S.filter (fun w : Fin 2 × Fin k ↦ w.1 = z.1)).card ≤ (C.labelGraph i).degree z.2 :=
          fun z hz ↦ by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact card_snd_le_of_eq
            (fun w hw ↦ by
              have hw' := Finset.mem_filter.mp hw
              exact ((C.labelGraph i).mem_neighborFinset z.2 w.2).mpr
                (h_zero_col i z w (hz w hw'.1 hw'.2) hw'.2.symm))
            (fun w₁ hw₁ w₂ hw₂ ↦
              (Finset.mem_filter.mp hw₁).2.trans (Finset.mem_filter.mp hw₂).2.symm)
        have hS0_le := hdeg_flt u (fun w hw _ ↦ (hS_i w hw).1)
        have hS1_le := hdeg_flt v (fun w hw _ ↦ (hS_i w hw).2)
        have hsub : S ⊆ S.filter (fun w ↦ w.1 = u.1) ∪ S.filter (fun w ↦ w.1 = v.1) :=
          fun w hw ↦ by
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          by_cases hwu : w.1 = u.1
          · exact Or.inl ⟨hw, hwu⟩
          · exact Or.inr ⟨hw, fin_two_eq_of_ne_right hwu (Ne.symm huv1)⟩
        have hle_sum : S.card ≤ (C.labelGraph i).degree u.2 + (C.labelGraph i).degree v.2 :=
          (Finset.card_le_card hsub).trans
            ((Finset.card_union_le _ _).trans (Nat.add_le_add hS0_le hS1_le))
        have hd_u := hdeg_i u.2; have hd_v := hdeg_i v.2; omega
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact case_zero 0 huv hS
    · exact case_zero 1 huv hS
    · have hle_k : S.card ≤ k := by
        refine (card_snd_le_of_eq (T := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
          (fun w₁ hw₁ w₂ hw₂ ↦
            (h_one_two u w₁ (hS w₁ hw₁).1).symm.trans (h_one_two u w₂ (hS w₂ hw₂).1))).trans_eq ?_
        rw [Finset.card_univ, Fintype.card_fin]
      omega
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hlt; exact hlt

end Papers.arxiv_2608_12673
