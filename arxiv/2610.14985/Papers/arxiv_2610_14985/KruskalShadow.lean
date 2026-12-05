module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Snellman, "Hilbert functions over the
   exterior algebra and f-vectors in higher rank II: Generalizing Linusson's count to sumsets of
   f-vectors", arXiv:2610.14985, https://arxiv.org/abs/2610.14985. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14985.Basic
public import PaperLib.Combinatorics.SetFamily.Cascade
public import Mathlib.Combinatorics.Colex
public import Mathlib.Combinatorics.SetFamily.Shadow
public import Mathlib.Data.Fin.Embedding

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SetFamily.KruskalKatona
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic

/-!
# Kruskal–Katona Colex Shadow Inequalities and Greedy Left-Fill

This module develops the Kruskal–Katona colex-initial-segment toolkit and proves the numerical
shadow inequalities used in the formalization of Jan Snellman's paper *"Hilbert functions over the
exterior algebra and $f$-vectors in higher rank II: Generalizing Linusson's count to sumsets of
$f$-vectors"* (`arXiv:2610.14985`):

- Canonical colex-initial segments `colexInitSeg p l c` on `Fin p`, their uniqueness, stability
  under `Fin.castLEEmb`, and last-vertex splitting at `Fin.last p` (supporting Linusson's
  recursion on compressed complexes).
- Compressed order ideals `IsCompressed` and the unique compressed representative
  `compressedIdeal p s` for every `s ∈ FSet p`, giving bijections onto `FSet p` and
  `FSetGenInt m p`.
- The ground-set-independent numerical Kruskal–Katona shadow function `kkShadow l c`, exact
  splitting formula, and the Kruskal–Katona characterization of `FSet p`.
- The four-step shadow inequality engine: subadditivity (`kkShadow_add_le`), Pascal binomial
  bound (`kkShadow_choose_succ_le`), level monotonicity (`kkShadow_le_succ`,
  `kkShadow_mono_level`), Galois complementation duality (`kkShadow_sub_kkShadow_le`,
  `add_kkShadow_le_choose_of_kkShadow_le`, `le_sub_kkShadow_of_kkShadow_le`), the two-slot
  Kruskal–Katona inequality (`kkShadow_two_slot_le`), and multi-slot greedy left-fill
  (`greedyFill`, `kkShadow_sum_greedy_le`).

## Main declarations

- `colexInitSeg`, `isInitSeg_colexInitSeg`, `card_colexInitSeg`, `eq_colexInitSeg_of_isInitSeg`,
  `colexInitSeg_castLE`, `shadow_colexInitSeg_eq_colexInitSeg`, `colexInitSeg_succ_of_le`,
  `colexInitSeg_succ_of_ge`, `card_shadow_colexInitSeg_succ_of_ge`.
- `IsCompressed`, `compressedIdeal_exists_unique`, `compressedIdeal`,
  `isCompressed_compressedIdeal`, `fVec_compressedIdeal`, `eq_compressedIdeal_of_isCompressed`,
  `fVec_injOn_isCompressed`, `fVec_bijOn_isCompressed`, `fVec_bijOn_isCompressed_FSetGenInt`.
- `kkShadow`, `card_shadow_colexInitSeg`, `kkShadow_mono`, `kkShadow_choose`,
  `kkShadow_le_card_shadow`, `kkShadow_choose_add`, `kkShadow_succ_choose_add`,
  `mem_FSet_iff_kkShadow`.
- `kkShadow_add_le`, `kkShadow_choose_succ_le`, `kkShadow_le_succ`, `kkShadow_mono_level`,
  `kkShadow_sub_kkShadow_le`, `add_kkShadow_le_choose_of_kkShadow_le`,
  `le_sub_kkShadow_of_kkShadow_le`, `kkShadow_two_slot_le`, `greedyFill`,
  `kkShadow_sum_greedy_le`.

## Source correspondence

- Compiled TeX: `exterior-convex_article2_arxiv.tex`
  (`arXiv:2610.14985`).
- Section 3 & Section 4: compressed complexes, last-vertex splitting, Kruskal–Katona
  shadow bounds, and greedy left-fill.
-/

public section

namespace Papers.arxiv_2610_14985

open scoped FinsetFamily

/-! ### Private Combinatorial Helpers -/

private lemma mapEmb_apply {α β : Type*} (f : α ↪ β) (s : Finset α) :
    (Finset.mapEmbedding f).toEmbedding s = s.map f := rfl

private lemma choose_succ_of_pos (p : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    (p + 1).choose l = p.choose (l - 1) + p.choose l := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  exact Nat.choose_succ_succ p k

private lemma exists_map_castLE_eq {p₁ p₂ : ℕ} (hp : p₁ ≤ p₂) {t : Finset (Fin p₂)}
    (ht : ∀ x ∈ t, x.val < p₁) :
    ∃ s : Finset (Fin p₁), s.map (Fin.castLEEmb hp) = t := by
  refine ⟨t.attach.image (fun x ↦ (⟨x.1.val, ht x.1 x.2⟩ : Fin p₁)), ?_⟩
  ext x
  simp only [Finset.mem_map, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Fin.castLEEmb_apply]
  exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, heq⟩ ↦ (show y = x from Fin.ext (congrArg Fin.val heq)) ▸ hy,
    fun hx ↦ ⟨⟨x.val, ht x hx⟩, ⟨x, hx, rfl⟩, Fin.ext rfl⟩⟩

private lemma exists_map_castSucc_eq {p : ℕ} {t : Finset (Fin (p + 1))} (ht : Fin.last p ∉ t) :
    ∃ s : Finset (Fin p), s.map Fin.castSuccEmb = t := by
  have hlt : ∀ x ∈ t, x.val < p := fun x hx ↦
    lt_of_le_of_ne (Nat.lt_succ_iff.mp x.isLt) fun heq ↦
      ht (by rwa [show Fin.last p = x from Fin.ext heq.symm])
  obtain ⟨s, hs⟩ := exists_map_castLE_eq (Nat.le_succ p) hlt
  exact ⟨s, by convert hs; ext i; rfl⟩

private lemma last_notMem_map_castSucc {p : ℕ} (s : Finset (Fin p)) :
    Fin.last p ∉ s.map Fin.castSuccEmb := by
  simp [Fin.castSucc_ne_last]

private lemma insert_last_map_castSucc_injective (p : ℕ) :
    Function.Injective
      (fun s : Finset (Fin p) ↦ insert (Fin.last p) (s.map Fin.castSuccEmb)) := by
  intro s₁ s₂ h
  have herase := congrArg (fun t ↦ t.erase (Fin.last p)) h
  rw [Finset.erase_insert (last_notMem_map_castSucc s₁),
    Finset.erase_insert (last_notMem_map_castSucc s₂)] at herase
  exact Finset.map_injective Fin.castSuccEmb herase

/-! ### Canonical Colex-Initial Segments on `Fin p` -/

/-- The canonical initial segment of `((Finset.univ : Finset (Fin p)).powersetCard l)` in colex
order having cardinality `min c (p.choose l)`. -/
abbrev colexInitSeg (p l c : ℕ) : Finset (Finset (Fin p)) :=
  Finset.colexInitSegCard p l c

/-- Cardinality of `colexInitSeg p l c` equals `min c (p.choose l)`. -/
lemma card_colexInitSeg_eq_min (p l c : ℕ) :
    (colexInitSeg p l c).card = min c (p.choose l) :=
  Finset.card_colexInitSegCard_eq_min p l c

/-- Whenever `c ≤ p.choose l`, `colexInitSeg p l c` has cardinality `c`. -/
lemma card_colexInitSeg {p l c : ℕ} (hc : c ≤ p.choose l) :
    (colexInitSeg p l c).card = c :=
  Finset.card_colexInitSegCard hc

/-- `colexInitSeg p l c` is a colex initial segment of `l`-element subsets of `Fin p`. -/
theorem isInitSeg_colexInitSeg (p l c : ℕ) :
    Finset.Colex.IsInitSeg (colexInitSeg p l c) l :=
  Finset.isInitSeg_colexInitSegCard p l c

lemma colexInitSeg_zero (p l : ℕ) : colexInitSeg p l 0 = ∅ :=
  Finset.colexInitSegCard_zero p l

/-- Taking `p.choose l` elements yields all `l`-element subsets of `Fin p`. -/
lemma colexInitSeg_choose (p l : ℕ) :
    colexInitSeg p l (p.choose l) = (Finset.univ : Finset (Fin p)).powersetCard l :=
  Finset.colexInitSegCard_eq_powersetCard_of_le le_rfl

/-- Monotonicity of `colexInitSeg` in the cardinality parameter. -/
lemma colexInitSeg_mono {p l c₁ c₂ : ℕ} (h : c₁ ≤ c₂) :
    colexInitSeg p l c₁ ⊆ colexInitSeg p l c₂ :=
  Finset.colexInitSegCard_mono h

/-- Uniqueness of colex initial segments: every `IsInitSeg 𝒜 l` equals `colexInitSeg p l 𝒜.card`. -/
theorem eq_colexInitSeg_of_isInitSeg {p l : ℕ} {𝒜 : Finset (Finset (Fin p))}
    (h𝒜 : Finset.Colex.IsInitSeg 𝒜 l) :
    𝒜 = colexInitSeg p l 𝒜.card :=
  Finset.colexInitSegCard_eq_of_isInitSeg h𝒜

/-- Order-preserving embeddings `Fin p₁ ↪ Fin p₂` preserve canonical colex-initial segments. -/
theorem colexInitSeg_castLE {p₁ p₂ l c : ℕ} (hp : p₁ ≤ p₂) (hc : c ≤ p₁.choose l) :
    colexInitSeg p₂ l c =
      (colexInitSeg p₁ l c).map (Finset.mapEmbedding (Fin.castLEEmb hp)).toEmbedding := by
  set emb : Fin p₁ ↪ Fin p₂ := Fin.castLEEmb hp
  set ℬ : Finset (Finset (Fin p₂)) :=
    (colexInitSeg p₁ l c).map (Finset.mapEmbedding emb).toEmbedding
  have hinit : Finset.Colex.IsInitSeg ℬ l := by
    refine ⟨?_, ?_⟩
    · intro t ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ht)
      simpa [mapEmb_apply] using (isInitSeg_colexInitSeg p₁ l c).1 hs
    · intro t₁ t₂ ht₁ ⟨ht₂₁, ht₂card⟩
      obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_map.mp ht₁
      rw [mapEmb_apply] at ht₂₁
      have ht₁_lt : ∀ x ∈ s₁.map emb, x.val < p₁ := fun x hx ↦ by
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx; exact a.isLt
      have ht₂_lt : ∀ y ∈ t₂, y.val < p₁ := fun y hy ↦ by
        by_cases hy₁ : y ∈ s₁.map emb
        · exact ht₁_lt y hy₁
        · obtain ⟨x, hx₁, _, hyx⟩ := Finset.Colex.toColex_le_toColex.mp ht₂₁.le hy hy₁
          exact lt_of_le_of_lt hyx (ht₁_lt x hx₁)
      obtain ⟨s₂, hs₂_map⟩ := exists_map_castLE_eq hp ht₂_lt
      have hs₂_card : s₂.card = l := by rw [← Finset.card_map emb, hs₂_map, ht₂card]
      have hs₂_lt : toColex s₂ < toColex s₁ := by
        have hstrict : StrictMono (Fin.castLE hp) := fun _ _ h ↦ h
        rw [← Finset.Colex.toColex_image_lt_toColex_image hstrict]
        have h1 : s₁.image (Fin.castLE hp) = s₁.map emb := by ext x; simp [emb]
        have h2 : s₂.image (Fin.castLE hp) = t₂ := by rw [← hs₂_map]; ext x; simp
        rwa [h1, h2]
      exact Finset.mem_map.mpr
        ⟨s₂, (isInitSeg_colexInitSeg p₁ l c).2 hs₁ ⟨hs₂_lt, hs₂_card⟩, hs₂_map⟩
  rw [eq_colexInitSeg_of_isInitSeg hinit, Finset.card_map, card_colexInitSeg hc]

/-- The shadow of a canonical colex-initial segment is again a canonical colex-initial segment. -/
theorem shadow_colexInitSeg_eq_colexInitSeg (p l c : ℕ) :
    ∂ (colexInitSeg p l c) =
      colexInitSeg p (l - 1) (∂ (colexInitSeg p l c)).card :=
  eq_colexInitSeg_of_isInitSeg (isInitSeg_colexInitSeg p l c).shadow

/-! ### Last-Vertex Splitting of `colexInitSeg (p + 1) l c` -/

/-- When `c ≤ p.choose l`, `colexInitSeg (p + 1) l c` is simply `colexInitSeg p l c` embedded
via `Fin.castSuccEmb`. -/
theorem colexInitSeg_succ_of_le {p l c : ℕ} (hc : c ≤ p.choose l) :
    colexInitSeg (p + 1) l c =
      (colexInitSeg p l c).map (Finset.mapEmbedding Fin.castSuccEmb).toEmbedding := by
  have heq : (Fin.castSuccEmb : Fin p ↪ Fin (p + 1)) = Fin.castLEEmb (Nat.le_succ p) := by
    ext i; rfl
  rw [heq]
  exact colexInitSeg_castLE (Nat.le_succ p) hc

/-- When `c ≤ p.choose l`, every set in `colexInitSeg (p + 1) l c` avoids the last vertex. -/
lemma last_notMem_of_mem_colexInitSeg_succ {p l c : ℕ} (hc : c ≤ p.choose l)
    {s : Finset (Fin (p + 1))} (hs : s ∈ colexInitSeg (p + 1) l c) :
    Fin.last p ∉ s := by
  rw [colexInitSeg_succ_of_le hc] at hs
  obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hs
  exact last_notMem_map_castSucc u

/-- Last-vertex splitting of `colexInitSeg (p + 1) l c` when `1 ≤ l` and
`p.choose l ≤ c ≤ (p + 1).choose l`: it is the disjoint union of all `l`-subsets of `Fin p`
embedded via `Fin.castSuccEmb` and `{insert (Fin.last p) (s.map Fin.castSuccEmb) | s ∈ ...}`. -/
theorem colexInitSeg_succ_of_ge {p l c : ℕ} (hl : 1 ≤ l) (hlo : p.choose l ≤ c)
    (hhi : c ≤ (p + 1).choose l) :
    colexInitSeg (p + 1) l c =
      (((Finset.univ : Finset (Fin p)).powersetCard l).map
          (Finset.mapEmbedding Fin.castSuccEmb).toEmbedding) ∪
        ((colexInitSeg p (l - 1) (c - p.choose l)).image
          (fun s ↦ insert (Fin.last p) (s.map Fin.castSuccEmb))) := by
  set A : Finset (Finset (Fin (p + 1))) :=
    ((Finset.univ : Finset (Fin p)).powersetCard l).map
      (Finset.mapEmbedding Fin.castSuccEmb).toEmbedding
  set B : Finset (Finset (Fin (p + 1))) :=
    (colexInitSeg p (l - 1) (c - p.choose l)).image
      (fun s ↦ insert (Fin.last p) (s.map Fin.castSuccEmb))
  have hsub_le : c - p.choose l ≤ p.choose (l - 1) := by
    have := choose_succ_of_pos p hl; omega
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun t htA htB ↦ by
    obtain ⟨s₁, _, rfl⟩ := Finset.mem_map.mp htA
    obtain ⟨s₂, _, hs₂⟩ := Finset.mem_image.mp htB
    rw [mapEmb_apply] at hs₂
    exact last_notMem_map_castSucc s₁ (hs₂ ▸ Finset.mem_insert_self _ _)
  have hcard : (A ∪ B).card = c := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ (insert_last_map_castSucc_injective p),
      card_colexInitSeg hsub_le]
    omega
  have hinit : Finset.Colex.IsInitSeg (A ∪ B) l := by
    refine ⟨?_, ?_⟩
    · intro t ht
      rcases Finset.mem_union.mp (Finset.mem_coe.mp ht) with htA | htB
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp htA
        simpa [mapEmb_apply] using (Finset.mem_powersetCard.mp hs).2
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp htB
        have hsc : s.card = l - 1 := (isInitSeg_colexInitSeg p (l - 1) _).1 hs
        rw [Finset.card_insert_of_notMem (last_notMem_map_castSucc s), Finset.card_map, hsc]
        omega
    · intro t₁ t₂ ht₁ ⟨ht₂₁, ht₂card⟩
      rw [Finset.mem_union] at ht₁ ⊢
      by_cases hlast₂ : Fin.last p ∈ t₂
      · right
        have ht₁B : t₁ ∈ B := ht₁.elim (fun ht₁A ↦ False.elim <| by
          obtain ⟨s₁, _, rfl⟩ := Finset.mem_map.mp ht₁A
          rw [mapEmb_apply] at ht₂₁
          have hlt₁ : ∀ x ∈ s₁.map Fin.castSuccEmb, x < Fin.last p := fun x hx ↦ by
            obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx; exact Fin.castSucc_lt_last a
          exact lt_irrefl _ (Finset.Colex.forall_lt_mono ht₂₁.le hlt₁ _ hlast₂)) id
        obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp ht₁B
        obtain ⟨s₂, hs₂_map⟩ := exists_map_castSucc_eq (Finset.notMem_erase (Fin.last p) t₂)
        have ht₂_eq : insert (Fin.last p) (s₂.map Fin.castSuccEmb) = t₂ := by
          rw [hs₂_map, Finset.insert_erase hlast₂]
        have hs₂_card : s₂.card = l - 1 := by
          rw [← Finset.card_map Fin.castSuccEmb, hs₂_map, Finset.card_erase_of_mem hlast₂, ht₂card]
        have hs₂_lt : toColex s₂ < toColex s₁ := by
          have hsdiff := (Finset.Colex.toColex_sdiff_lt_toColex_sdiff
            (Finset.singleton_subset_iff.mpr hlast₂)
            (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))).mpr ht₂₁
          rw [Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase,
            Finset.erase_insert (last_notMem_map_castSucc s₁), ← hs₂_map] at hsdiff
          have hstrict : StrictMono (Fin.castSucc : Fin p → Fin (p + 1)) := fun _ _ h ↦ h
          rw [← Finset.Colex.toColex_image_lt_toColex_image hstrict]
          have h1 : s₁.image Fin.castSucc = s₁.map Fin.castSuccEmb := by ext x; simp
          have h2 : s₂.image Fin.castSucc = s₂.map Fin.castSuccEmb := by ext x; simp
          rwa [h1, h2]
        exact Finset.mem_image.mpr
          ⟨s₂, (isInitSeg_colexInitSeg p (l - 1) _).2 hs₁ ⟨hs₂_lt, hs₂_card⟩, ht₂_eq⟩
      · left
        obtain ⟨s₂, hs₂_map⟩ := exists_map_castSucc_eq hlast₂
        have hs₂_card : s₂.card = l := by rw [← Finset.card_map Fin.castSuccEmb, hs₂_map, ht₂card]
        exact Finset.mem_map.mpr
          ⟨s₂, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s₂, hs₂_card⟩, hs₂_map⟩
  rw [eq_colexInitSeg_of_isInitSeg hinit, hcard]

/-- Shadow cardinality splitting formula at the last vertex: when `1 ≤ l ≤ p` and
`p.choose l ≤ c ≤ (p + 1).choose l`, the shadow of `colexInitSeg (p + 1) l c` has size
`p.choose (l - 1) + (∂ (colexInitSeg p (l - 1) (c - p.choose l))).card`. -/
theorem card_shadow_colexInitSeg_succ_of_ge {p l c : ℕ} (hl : 1 ≤ l) (hlp : l ≤ p)
    (hlo : p.choose l ≤ c) (hhi : c ≤ (p + 1).choose l) :
    (∂ (colexInitSeg (p + 1) l c)).card =
      p.choose (l - 1) + (∂ (colexInitSeg p (l - 1) (c - p.choose l))).card := by
  set S₀ : Finset (Finset (Fin (p + 1))) :=
    ((Finset.univ : Finset (Fin p)).powersetCard (l - 1)).map
      (Finset.mapEmbedding Fin.castSuccEmb).toEmbedding
  set S₁ : Finset (Finset (Fin (p + 1))) :=
    (∂ (colexInitSeg p (l - 1) (c - p.choose l))).image
      (fun s ↦ insert (Fin.last p) (s.map Fin.castSuccEmb))
  have hshadow_eq : ∂ (colexInitSeg (p + 1) l c) = S₀ ∪ S₁ := by
    rw [colexInitSeg_succ_of_ge hl hlo hhi]
    ext t
    rw [Finset.mem_union, Finset.mem_shadow_iff_insert_mem]
    by_cases hlast : Fin.last p ∈ t
    · have htS₀ : t ∉ S₀ := fun ht ↦ by
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp ht
        exact last_notMem_map_castSucc u hlast
      simp only [htS₀, false_or]
      obtain ⟨u, hu_map⟩ := exists_map_castSucc_eq (Finset.notMem_erase (Fin.last p) t)
      have ht_eq : insert (Fin.last p) (u.map Fin.castSuccEmb) = t := by
        rw [hu_map, Finset.insert_erase hlast]
      constructor
      · rintro ⟨a, hat, hmem⟩
        have ha_ne : a ≠ Fin.last p := fun heq ↦ hat (heq ▸ hlast)
        let x : Fin p := ⟨a.val, lt_of_le_of_ne (Nat.lt_succ_iff.mp a.isLt)
          fun heq ↦ ha_ne (Fin.ext heq)⟩
        have hax : Fin.castSuccEmb x = a := Fin.ext rfl
        have hxu : x ∉ u := fun hx ↦ hat <| Finset.mem_of_mem_erase <| by
          rw [← hu_map, ← hax]; exact Finset.mem_map_of_mem _ hx
        rcases Finset.mem_union.mp hmem with hA | hB
        · obtain ⟨s, _, hs⟩ := Finset.mem_map.mp hA
          rw [mapEmb_apply] at hs
          exact absurd (hs ▸ Finset.mem_insert_of_mem hlast) (last_notMem_map_castSucc s)
        · obtain ⟨s, hs, hs_eq⟩ := Finset.mem_image.mp hB
          have hs_eq' : s = insert x u := insert_last_map_castSucc_injective p <| by
            dsimp only; rw [hs_eq, ← ht_eq, Finset.map_insert, hax, Finset.insert_comm]
          exact Finset.mem_image.mpr
            ⟨u, Finset.mem_shadow_iff_insert_mem.mpr ⟨x, hxu, hs_eq' ▸ hs⟩, ht_eq⟩
      · intro htS₁
        obtain ⟨u', hu', hu'_eq⟩ := Finset.mem_image.mp htS₁
        obtain ⟨x, hxu', hxs⟩ := Finset.mem_shadow_iff_insert_mem.mp hu'
        have hx_not : Fin.castSuccEmb x ∉ t := by
          rw [← hu'_eq, Finset.mem_insert, Finset.mem_map]
          rintro (heq | ⟨y, hy, hyx⟩)
          · exact Fin.castSucc_ne_last x heq
          · exact hxu' (Fin.castSuccEmb.injective hyx ▸ hy)
        refine ⟨Fin.castSuccEmb x, hx_not, Finset.mem_union_right _ ?_⟩
        exact Finset.mem_image.mpr
          ⟨insert x u', hxs, by rw [← hu'_eq, Finset.map_insert, Finset.insert_comm]⟩
    · have htS₁ : t ∉ S₁ := fun ht ↦ by
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht
        exact hlast (Finset.mem_insert_self _ _)
      simp only [htS₁, or_false]
      constructor
      · rintro ⟨a, hat, hmem⟩
        have hcard_ins : (insert a t).card = l := by
          rcases Finset.mem_union.mp hmem with hA | hB
          · obtain ⟨s, hs, hs_eq⟩ := Finset.mem_map.mp hA
            rw [mapEmb_apply] at hs_eq
            rw [← hs_eq, Finset.card_map]; exact (Finset.mem_powersetCard.mp hs).2
          · obtain ⟨s, hs, hs_eq⟩ := Finset.mem_image.mp hB
            have hsc : s.card = l - 1 := (isInitSeg_colexInitSeg p (l - 1) _).1 hs
            rw [← hs_eq, Finset.card_insert_of_notMem (last_notMem_map_castSucc s),
              Finset.card_map, hsc]
            omega
        rw [Finset.card_insert_of_notMem hat] at hcard_ins
        obtain ⟨u, hu_map⟩ := exists_map_castSucc_eq hlast
        have hu_card : u.card = l - 1 := by
          rw [← Finset.card_map Fin.castSuccEmb, hu_map]; omega
        exact Finset.mem_map.mpr
          ⟨u, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ u, hu_card⟩, hu_map⟩
      · intro htS₀
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp htS₀
        rw [mapEmb_apply]
        have hu_card : u.card = l - 1 := (Finset.mem_powersetCard.mp hu).2
        have hlt : u.card < (Finset.univ : Finset (Fin p)).card := by
          rw [hu_card, Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨x, _, hxu⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        refine ⟨Fin.castSuccEmb x, by simpa using hxu, Finset.mem_union_left _ ?_⟩
        refine Finset.mem_map.mpr ⟨insert x u, Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, ?_⟩, ?_⟩
        · rw [Finset.card_insert_of_notMem hxu, hu_card]; omega
        · rw [mapEmb_apply, Finset.map_insert]
  have hdisj : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun t ht₀ ht₁ ↦ by
    obtain ⟨u₁, _, rfl⟩ := Finset.mem_map.mp ht₀
    obtain ⟨u₂, _, hu₂⟩ := Finset.mem_image.mp ht₁
    rw [mapEmb_apply] at hu₂
    exact last_notMem_map_castSucc u₁ (hu₂ ▸ Finset.mem_insert_self _ _)
  rw [hshadow_eq, Finset.card_union_of_disjoint hdisj, Finset.card_map,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    Finset.card_image_of_injective _ (insert_last_map_castSucc_injective p)]

/-! ### Compressed Order Ideals and Uniqueness of Representatives -/

/-- An order ideal `Δ : LowerSet (Finset (Fin p))` is compressed if every face-cardinality stratum
`Δ.facesOfCard l` is a colex initial segment. -/
def IsCompressed {p : ℕ} (Δ : LowerSet (Finset (Fin p))) : Prop :=
  ∀ l : ℕ, Finset.Colex.IsInitSeg (Δ.facesOfCard l) l

/-- Definitional formula for `IsCompressed`. -/
lemma isCompressed_def {p : ℕ} (Δ : LowerSet (Finset (Fin p))) :
    IsCompressed Δ ↔ ∀ l : ℕ, Finset.Colex.IsInitSeg (Δ.facesOfCard l) l := by rfl

/-- The empty lower set `⊥` is compressed. -/
lemma isCompressed_bot (p : ℕ) : IsCompressed (⊥ : LowerSet (Finset (Fin p))) := fun l ↦ by
  rw [LowerSet.facesOfCard_bot]
  exact Finset.Colex.isInitSeg_empty

/-- In a compressed order ideal `Δ`, the `l`-face stratum equals `colexInitSeg p l (Δ.faceCount l)`.
-/
lemma facesOfCard_eq_colexInitSeg_of_isCompressed {p : ℕ} {Δ : LowerSet (Finset (Fin p))}
    (hΔ : IsCompressed Δ) (l : ℕ) :
    Δ.facesOfCard l = colexInitSeg p l (Δ.faceCount l) := by
  rw [LowerSet.faceCount_def]
  exact eq_colexInitSeg_of_isInitSeg ((isCompressed_def Δ).mp hΔ l)

/-- Two compressed order ideals with the same $f$-vector are equal. -/
theorem eq_of_isCompressed_of_fVec_eq {p : ℕ} {Δ₁ Δ₂ : LowerSet (Finset (Fin p))}
    (h₁ : IsCompressed Δ₁) (h₂ : IsCompressed Δ₂) (hf : fVec Δ₁ = fVec Δ₂) :
    Δ₁ = Δ₂ := by
  have hfc : ∀ l : ℕ, Δ₁.faceCount l = Δ₂.faceCount l := fun l ↦ by
    have h := congrArg (fun s : ℤ →₀ ℤ ↦ s (l : ℤ)) hf
    rw [fVec_apply_natCast, fVec_apply_natCast] at h
    exact Nat.cast_injective h
  refine SetLike.ext fun σ ↦ ?_
  have hstrat : Δ₁.facesOfCard σ.card = Δ₂.facesOfCard σ.card := by
    rw [facesOfCard_eq_colexInitSeg_of_isCompressed h₁,
      facesOfCard_eq_colexInitSeg_of_isCompressed h₂, hfc]
  simpa only [LowerSet.mem_facesOfCard, and_true] using Finset.ext_iff.mp hstrat σ

private lemma shadow_facesOfCard_subset {p : ℕ} (Δ : LowerSet (Finset (Fin p))) (k : ℕ) :
    ∂ (Δ.facesOfCard (k + 1)) ⊆ Δ.facesOfCard k := by
  intro t ht
  obtain ⟨s, hs, a, ha, rfl⟩ := Finset.mem_shadow_iff.mp ht
  rw [LowerSet.mem_facesOfCard] at hs ⊢
  exact ⟨Δ.lower (Finset.erase_subset a s) hs.1, by rw [Finset.card_erase_of_mem ha, hs.2]; omega⟩

private lemma lowerSet_of_colexInitSeg {p : ℕ} (f : ℕ → ℕ)
    (hstep : ∀ k : ℕ, (∂ (colexInitSeg p (k + 1) (f (k + 1)))).card ≤ f k) :
    ∃ Δ : LowerSet (Finset (Fin p)), ∀ l : ℕ, Δ.facesOfCard l = colexInitSeg p l (f l) := by
  have herase : ∀ (k : ℕ) (σ : Finset (Fin p)) (a : Fin p), a ∈ σ →
      σ ∈ colexInitSeg p (k + 1) (f (k + 1)) → σ.erase a ∈ colexInitSeg p k (f k) := by
    intro k σ a ha hσ
    have hmem := Finset.erase_mem_shadow hσ ha
    rw [shadow_colexInitSeg_eq_colexInitSeg, Nat.add_sub_cancel] at hmem
    exact colexInitSeg_mono (hstep k) hmem
  have hlower : IsLowerSet {σ : Finset (Fin p) | σ ∈ colexInitSeg p σ.card (f σ.card)} := by
    intro σ τ hle hσ
    have hdiff : ∀ d : ℕ, ∀ σ' : Finset (Fin p), τ ⊆ σ' → (σ' \ τ).card = d →
        σ' ∈ colexInitSeg p σ'.card (f σ'.card) → τ ∈ colexInitSeg p τ.card (f τ.card) := by
      intro d
      induction d with
      | zero =>
        intro σ' hsub hd hσ'
        have hEq : σ' = τ := Finset.Subset.antisymm
          (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hd)) hsub
        rwa [← hEq]
      | succ d ih =>
        intro σ' hsub hd hσ'
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < (σ' \ τ).card by omega)
        obtain ⟨haσ', haτ⟩ := Finset.mem_sdiff.mp ha
        have hcard_eq : σ'.card = (σ'.erase a).card + 1 := (Finset.card_erase_add_one haσ').symm
        have hσe : σ'.erase a ∈ colexInitSeg p (σ'.erase a).card (f (σ'.erase a).card) := by
          rw [hcard_eq] at hσ'; exact herase _ σ' a haσ' hσ'
        have hd' : ((σ'.erase a) \ τ).card = d := by
          rw [Finset.erase_sdiff_comm, Finset.card_erase_of_mem ha, hd]; omega
        exact ih (σ'.erase a) (Finset.subset_erase.mpr ⟨hsub, haτ⟩) hd' hσe
    exact hdiff (σ \ τ).card σ hle rfl hσ
  refine ⟨⟨{σ : Finset (Fin p) | σ ∈ colexInitSeg p σ.card (f σ.card)}, hlower⟩, fun l ↦ ?_⟩
  ext σ
  rw [LowerSet.mem_facesOfCard]
  refine ⟨fun ⟨hσ, hcard⟩ ↦ ?_, fun hσ ↦ ?_⟩
  · change σ ∈ colexInitSeg p σ.card (f σ.card) at hσ; rwa [hcard] at hσ
  · have hc : σ.card = l := (isInitSeg_colexInitSeg p l _).1 hσ
    exact ⟨by change σ ∈ colexInitSeg p σ.card (f σ.card); rwa [hc], hc⟩

/-- Kruskal–Katona existence and uniqueness: every $f$-vector in `FSet p` is realized by a unique
compressed order ideal on `Fin p`. -/
theorem compressedIdeal_exists_unique {p : ℕ} {s : ℤ →₀ ℤ} (hs : s ∈ FSet p) :
    ∃! Δ : LowerSet (Finset (Fin p)), IsCompressed Δ ∧ fVec Δ = s := by
  obtain ⟨Δ₀, rfl⟩ := mem_FSet_iff.mp hs
  obtain ⟨Δ, hstrat⟩ := lowerSet_of_colexInitSeg (p := p) Δ₀.faceCount fun k ↦ by
    have hle : Δ₀.faceCount (k + 1) ≤ p.choose (k + 1) := by
      simpa using LowerSet.faceCount_mono (le_top : Δ₀ ≤ ⊤) (k + 1)
    have hkk : (∂ (colexInitSeg p (k + 1) (Δ₀.faceCount (k + 1)))).card ≤
        (∂ (Δ₀.facesOfCard (k + 1))).card :=
      Finset.kruskal_katona (fun _ hσ ↦ (LowerSet.mem_facesOfCard.mp hσ).2)
        (by rw [card_colexInitSeg hle, LowerSet.faceCount_def]) (isInitSeg_colexInitSeg p _ _)
    have hsh : (∂ (Δ₀.facesOfCard (k + 1))).card ≤ Δ₀.faceCount k := by
      rw [LowerSet.faceCount_def]
      exact Finset.card_le_card (shadow_facesOfCard_subset Δ₀ k)
    exact hkk.trans hsh
  have hcomp : IsCompressed Δ := (isCompressed_def Δ).mpr fun l ↦ by
    rw [hstrat l]; exact isInitSeg_colexInitSeg p l _
  have hf : fVec Δ = fVec Δ₀ := by
    ext j
    rw [fVec_apply, fVec_apply]
    split_ifs with h0
    · have hle : Δ₀.faceCount j.toNat ≤ p.choose j.toNat := by
        simpa using LowerSet.faceCount_mono (le_top : Δ₀ ≤ ⊤) j.toNat
      rw [LowerSet.faceCount_def, hstrat, card_colexInitSeg hle]
    · rfl
  exact ⟨Δ, ⟨hcomp, hf⟩, fun Δ' ⟨hcomp', hf'⟩ ↦
    eq_of_isCompressed_of_fVec_eq hcomp' hcomp (hf'.trans hf.symm)⟩

/-- The canonical compressed order ideal realizing `s` when `s ∈ FSet p` (and `⊥` otherwise). -/
noncomputable def compressedIdeal (p : ℕ) (s : ℤ →₀ ℤ) : LowerSet (Finset (Fin p)) :=
  if h : s ∈ FSet p then (compressedIdeal_exists_unique h).choose else ⊥

/-- `compressedIdeal p s` is always compressed. -/
lemma isCompressed_compressedIdeal (p : ℕ) (s : ℤ →₀ ℤ) :
    IsCompressed (compressedIdeal p s) := by
  rw [compressedIdeal]
  split_ifs with h
  · exact (compressedIdeal_exists_unique h).choose_spec.1.1
  · exact isCompressed_bot p

/-- For `s ∈ FSet p`, the $f$-vector of `compressedIdeal p s` recovers `s`. -/
@[simp]
lemma fVec_compressedIdeal {p : ℕ} {s : ℤ →₀ ℤ} (hs : s ∈ FSet p) :
    fVec (compressedIdeal p s) = s := by
  simp only [compressedIdeal, hs, ↓reduceDIte]
  exact (compressedIdeal_exists_unique hs).choose_spec.1.2

/-- Every compressed order ideal equals `compressedIdeal p (fVec Δ)`. -/
lemma eq_compressedIdeal_of_isCompressed {p : ℕ} {Δ : LowerSet (Finset (Fin p))}
    (hΔ : IsCompressed Δ) :
    Δ = compressedIdeal p (fVec Δ) :=
  eq_of_isCompressed_of_fVec_eq hΔ (isCompressed_compressedIdeal p (fVec Δ))
    (fVec_compressedIdeal (mem_FSet_iff.mpr ⟨Δ, rfl⟩)).symm

/-- `fVec` is injective on the set of compressed order ideals on `Fin p`. -/
theorem fVec_injOn_isCompressed (p : ℕ) :
    Set.InjOn (fVec (p := p)) {Δ : LowerSet (Finset (Fin p)) | IsCompressed Δ} :=
  fun _ h₁ _ h₂ hf ↦ eq_of_isCompressed_of_fVec_eq h₁ h₂ hf

/-- `fVec` maps compressed order ideals on `Fin p` bijectively onto `FSet p`. -/
theorem fVec_bijOn_isCompressed (p : ℕ) :
    Set.BijOn (fVec (p := p)) {Δ : LowerSet (Finset (Fin p)) | IsCompressed Δ}
      (FSet p : Set (ℤ →₀ ℤ)) :=
  ⟨fun Δ _ ↦ Finset.mem_coe.mpr (mem_FSet_iff.mpr ⟨Δ, rfl⟩), fVec_injOn_isCompressed p,
    fun s hs ↦ ⟨compressedIdeal p s, isCompressed_compressedIdeal p s,
      fVec_compressedIdeal (Finset.mem_coe.mp hs)⟩⟩

/-- Membership of `fVec Δ` in `FSetGenInt m p` is equivalent to every face of `Δ` having
cardinality at most `m`. -/
lemma mem_FSetGenInt_fVec_iff {m : ℤ} {p : ℕ} {Δ : LowerSet (Finset (Fin p))} :
    fVec Δ ∈ FSetGenInt m p ↔ ∀ σ ∈ Δ, (σ.card : ℤ) ≤ m := by
  rw [mem_FSetGenInt_iff]
  constructor
  · rintro ⟨_, hgt⟩ σ hσ
    by_contra hlt
    have hzero := hgt (σ.card : ℤ) (lt_of_not_ge hlt)
    rw [fVec_apply_natCast, Nat.cast_eq_zero, LowerSet.faceCount_def, Finset.card_eq_zero] at hzero
    exact Finset.notMem_empty σ (hzero ▸ LowerSet.mem_facesOfCard.mpr ⟨hσ, rfl⟩)
  · intro hall
    refine ⟨mem_FSet_iff.mpr ⟨Δ, rfl⟩, fun j hmj ↦ ?_⟩
    by_cases hj : 0 ≤ j
    · rw [← Int.toNat_of_nonneg hj, fVec_apply_natCast, Nat.cast_eq_zero, LowerSet.faceCount_def,
        Finset.card_eq_zero]
      ext σ
      simp only [LowerSet.mem_facesOfCard, Finset.notMem_empty, iff_false, not_and]
      intro hσ hcard; have := hall σ hσ; omega
    · exact fVec_apply_of_neg Δ (by omega)

/-- `fVec` maps compressed order ideals on `Fin p` with faces of size `≤ m` bijectively onto
`FSetGenInt m p`. -/
theorem fVec_bijOn_isCompressed_FSetGenInt (m : ℤ) (p : ℕ) :
    Set.BijOn (fVec (p := p))
      {Δ : LowerSet (Finset (Fin p)) | IsCompressed Δ ∧ ∀ σ ∈ Δ, (σ.card : ℤ) ≤ m}
      (FSetGenInt m p : Set (ℤ →₀ ℤ)) := by
  refine ⟨fun Δ hΔ ↦ Finset.mem_coe.mpr (mem_FSetGenInt_fVec_iff.mpr hΔ.2),
    (fVec_injOn_isCompressed p).mono fun _ h ↦ h.1, fun s hs ↦ ?_⟩
  have hs' := Finset.mem_coe.mp hs
  have hsF := (mem_FSetGenInt_iff.mp hs').1
  exact ⟨compressedIdeal p s, ⟨isCompressed_compressedIdeal p s,
    mem_FSetGenInt_fVec_iff.mp (by rwa [fVec_compressedIdeal hsF])⟩, fVec_compressedIdeal hsF⟩

/-! ### The Numerical Kruskal–Katona Shadow Function `kkShadow` -/

private lemma le_add_choose (c : ℕ) {l : ℕ} (hl : 1 ≤ l) : c ≤ (c + l).choose l := by
  induction l with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [← Nat.add_assoc, Nat.choose_succ_succ]
      exact (ih hk).trans (Nat.le_add_right _ _)

private lemma shadow_map_embedding {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) (𝒜 : Finset (Finset α)) :
    ∂ (𝒜.map (Finset.mapEmbedding f).toEmbedding) =
      (∂ 𝒜).map (Finset.mapEmbedding f).toEmbedding := by
  ext t
  simp only [Finset.mem_shadow_iff, Finset.mem_map]
  constructor
  · rintro ⟨s', ⟨s, hs, rfl⟩, b, hb, rfl⟩
    rw [mapEmb_apply] at hb ⊢
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
    exact ⟨s.erase a, ⟨s, hs, a, ha, rfl⟩, Finset.map_erase f s a⟩
  · rintro ⟨u, ⟨s, hs, a, ha, rfl⟩, rfl⟩
    exact ⟨s.map f, ⟨s, hs, rfl⟩, f a, Finset.mem_map_of_mem f ha, (Finset.map_erase f s a).symm⟩

/-- The ground-set-independent numerical Kruskal–Katona shadow function `∂_l(c)`: the minimum
shadow cardinality of an `l`-uniform family of size `c`, defined via the Macaulay cascade
expansion (`Nat.kruskalKatonaLowerShadow`). -/
abbrev kkShadow (l c : ℕ) : ℕ :=
  Nat.kruskalKatonaLowerShadow l c

/-- Definitional formula for `kkShadow`. -/
lemma kkShadow_def (l c : ℕ) :
    kkShadow l c = Nat.kruskalKatonaLowerShadow l c := by rfl

/-- At level `0`, the shadow of any family of `0`-sets is empty. -/
lemma kkShadow_zero_left (c : ℕ) : kkShadow 0 c = 0 :=
  Nat.kruskalKatonaLowerShadow_zero_left c

/-- The shadow of the empty family has size `0`. -/
lemma kkShadow_zero_right (l : ℕ) : kkShadow l 0 = 0 :=
  Nat.kruskalKatonaLowerShadow_zero_right l

/-- For any ground set `Fin p` large enough to hold `c` subsets of size `l`, the shadow size of
`colexInitSeg p l c` equals `kkShadow l c`. -/
theorem card_shadow_colexInitSeg {p l c : ℕ} (hc : c ≤ p.choose l) :
    (∂ (colexInitSeg p l c)).card = kkShadow l c := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [kkShadow_zero_left, Finset.card_eq_zero]
    ext t
    simp only [Finset.mem_shadow_iff, Finset.notMem_empty, iff_false, not_exists, not_and]
    intro s hs a ha
    rw [Finset.card_eq_zero.mp ((isInitSeg_colexInitSeg p 0 c).1 hs)] at ha
    exact (Finset.notMem_empty a ha).elim
  · exact Finset.card_shadow_colexInitSegCard hl hc

/-- Monotonicity of `kkShadow l` in the family size `c`. -/
lemma kkShadow_mono {l c₁ c₂ : ℕ} (h : c₁ ≤ c₂) : kkShadow l c₁ ≤ kkShadow l c₂ :=
  Nat.kruskalKatonaLowerShadow_mono l h

/-- Shadow size of all `l`-subsets of an `m`-element set:
`kkShadow l (m.choose l) = m.choose (l - 1)` for `1 ≤ l ≤ m`. -/
theorem kkShadow_choose {m l : ℕ} (hl : 1 ≤ l) (hm : l ≤ m) :
    kkShadow l (m.choose l) = m.choose (l - 1) :=
  Nat.kruskalKatonaLowerShadow_choose hl hm

/-- For `1 ≤ l`, the shadow of a single `l`-set has size `l`. -/
lemma kkShadow_one_right {l : ℕ} (hl : 1 ≤ l) : kkShadow l 1 = l := by
  have h := kkShadow_choose hl le_rfl
  rw [Nat.choose_self] at h
  rw [h, ← Nat.choose_symm (Nat.sub_le l 1), show l - (l - 1) = 1 by omega, Nat.choose_one_right]

/-- For `1 ≤ c`, the shadow of any `c` singleton sets has size `1` (the empty set). -/
lemma kkShadow_one_left {c : ℕ} (hc : 1 ≤ c) : kkShadow 1 c = 1 :=
  Nat.kruskalKatonaLowerShadow_one hc

/-- Numerical Kruskal–Katona lower bound: every `l`-uniform family `𝒜` on `Fin p` satisfies
`kkShadow l 𝒜.card ≤ (∂ 𝒜).card`. -/
theorem kkShadow_le_card_shadow {p l : ℕ} {𝒜 : Finset (Finset (Fin p))}
    (h𝒜 : (𝒜 : Set (Finset (Fin p))).Sized l) :
    kkShadow l 𝒜.card ≤ (∂ 𝒜).card := by
  have hle : 𝒜.card ≤ p.choose l := by
    have hsub : 𝒜 ⊆ (Finset.univ : Finset (Fin p)).powersetCard l := fun s hs ↦
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, h𝒜 hs⟩
    simpa [Finset.card_powersetCard] using Finset.card_le_card hsub
  rw [← card_shadow_colexInitSeg hle]
  exact Finset.kruskal_katona h𝒜 (by rw [card_colexInitSeg hle]) (isInitSeg_colexInitSeg p l _)

/-- Exact cascade splitting formula for `kkShadow`: for `1 ≤ l ≤ m` and `r ≤ m.choose (l - 1)`,
`kkShadow l (m.choose l + r) = m.choose (l - 1) + kkShadow (l - 1) r`. -/
theorem kkShadow_choose_add {m l r : ℕ} (hl : 1 ≤ l) (hm : l ≤ m)
    (hr : r ≤ m.choose (l - 1)) :
    kkShadow l (m.choose l + r) = m.choose (l - 1) + kkShadow (l - 1) r := by
  have hhi : m.choose l + r ≤ (m + 1).choose l := by
    have := choose_succ_of_pos m hl; omega
  rw [← card_shadow_colexInitSeg (p := m + 1) hhi,
    card_shadow_colexInitSeg_succ_of_ge hl hm (Nat.le_add_right _ _) hhi,
    Nat.add_sub_cancel_left, card_shadow_colexInitSeg hr]

/-- Exact cascade splitting formula in successor form: for `l + 1 ≤ m` and `r ≤ m.choose l`,
`kkShadow (l + 1) (m.choose (l + 1) + r) = m.choose l + kkShadow l r`. -/
theorem kkShadow_succ_choose_add {m l r : ℕ} (hm : l + 1 ≤ m) (hr : r ≤ m.choose l) :
    kkShadow (l + 1) (m.choose (l + 1) + r) = m.choose l + kkShadow l r :=
  kkShadow_choose_add (Nat.succ_pos l) hm hr

/-- Kruskal–Katona characterization of `FSet p`: a vector `s : ℤ →₀ ℤ` is the $f$-vector of an
order ideal on `Fin p` iff it lies in the binomial box `IsInBinomialBox p s` and satisfies
`kkShadow l (s l).toNat ≤ s (l - 1)` for all `1 ≤ l ≤ p`. -/
theorem mem_FSet_iff_kkShadow {p : ℕ} {s : ℤ →₀ ℤ} :
    s ∈ FSet p ↔
      IsInBinomialBox p s ∧
        ∀ l : ℕ, 1 ≤ l → l ≤ p → (kkShadow l (s (l : ℤ)).toNat : ℤ) ≤ s ((l - 1 : ℕ) : ℤ) := by
  constructor
  · intro hs
    refine ⟨isInBinomialBox_of_mem_FSet hs, fun l hl _ ↦ ?_⟩
    obtain ⟨Δ, rfl⟩ := mem_FSet_iff.mp hs
    have hnat : (fVec Δ (l : ℤ)).toNat = Δ.faceCount l := by
      rw [fVec_apply_natCast]; exact Int.toNat_natCast _
    rw [hnat, fVec_apply_natCast]
    have hkk : kkShadow l (Δ.faceCount l) ≤ (∂ (Δ.facesOfCard l)).card := by
      rw [LowerSet.faceCount_def]
      exact kkShadow_le_card_shadow (fun _ hσ ↦ (LowerSet.mem_facesOfCard.mp hσ).2)
    have hsub : ∂ (Δ.facesOfCard l) ⊆ Δ.facesOfCard (l - 1) := by
      conv_lhs => rw [show l = (l - 1) + 1 by omega]
      exact shadow_facesOfCard_subset Δ (l - 1)
    have hle : kkShadow l (Δ.faceCount l) ≤ Δ.faceCount (l - 1) := by
      conv_rhs => rw [LowerSet.faceCount_def]
      exact hkk.trans (Finset.card_le_card hsub)
    exact_mod_cast hle
  · rintro ⟨hbox, hkk⟩
    have hbox' := (isInBinomialBox_def p s).mp hbox
    obtain ⟨Δ, hstrat⟩ := lowerSet_of_colexInitSeg (p := p) (fun l ↦ (s (l : ℤ)).toNat) fun k ↦ by
      have hle_choose : (s ((k + 1 : ℕ) : ℤ)).toNat ≤ p.choose (k + 1) := by
        have h1 := nonneg_of_isInBinomialBox hbox ((k + 1 : ℕ) : ℤ)
        have h2 := le_choose_of_isInBinomialBox hbox (k + 1)
        omega
      by_cases hkp : k + 1 ≤ p
      · rw [card_shadow_colexInitSeg hle_choose]
        have hkk' := hkk (k + 1) (Nat.succ_pos k) hkp
        rw [Nat.add_sub_cancel] at hkk'
        have hnn := nonneg_of_isInBinomialBox hbox (k : ℤ)
        omega
      · have hzero : s ((k + 1 : ℕ) : ℤ) = 0 := hbox'.1 ((k + 1 : ℕ) : ℤ) (Or.inr (by omega))
        rw [hzero]
        simp
    refine mem_FSet_iff.mpr ⟨Δ, ?_⟩
    ext j
    by_cases hj : 0 ≤ j ∧ j ≤ (p : ℤ)
    · rw [← Int.toNat_of_nonneg hj.1, fVec_apply_natCast, LowerSet.faceCount_def, hstrat]
      have h1 := nonneg_of_isInBinomialBox hbox (j.toNat : ℤ)
      have h2 := le_choose_of_isInBinomialBox hbox j.toNat
      rw [card_colexInitSeg (by omega)]
      exact Int.toNat_of_nonneg h1
    · rcases lt_or_ge j 0 with hneg | hnn
      · rw [fVec_apply_of_neg Δ hneg, hbox'.1 j (Or.inl hneg)]
      · have hgt : (p : ℤ) < j := by omega
        rw [fVec_apply_of_gt Δ hgt, hbox'.1 j (Or.inr hgt)]

/-! ### Four-Step Shadow Inequality Engine and Multi-Slot Greedy Left-Fill -/

/-- Step A (Subadditivity): `kkShadow l (a + b) ≤ kkShadow l a + kkShadow l b`. -/
theorem kkShadow_add_le (l a b : ℕ) : kkShadow l (a + b) ≤ kkShadow l a + kkShadow l b := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  · set p₁ := a + l
    set p₂ := b + l
    let e₁ : Fin p₁ ↪ Fin (p₁ + p₂) := Fin.castAddEmb p₂
    let e₂ : Fin p₂ ↪ Fin (p₁ + p₂) := Fin.natAddEmb p₁
    let 𝒜₁ : Finset (Finset (Fin (p₁ + p₂))) :=
      (colexInitSeg p₁ l a).map (Finset.mapEmbedding e₁).toEmbedding
    let 𝒜₂ : Finset (Finset (Fin (p₁ + p₂))) :=
      (colexInitSeg p₂ l b).map (Finset.mapEmbedding e₂).toEmbedding
    have hdisj : Disjoint 𝒜₁ 𝒜₂ := Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ by
      obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_map.mp hs₁
      obtain ⟨u₂, _, hu₂⟩ := Finset.mem_map.mp hs₂
      rw [mapEmb_apply, mapEmb_apply] at hu₂
      have hcard₁ : u₁.card = l := (isInitSeg_colexInitSeg p₁ l a).1 hu₁
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < u₁.card by omega)
      have hmem : e₁ x ∈ u₂.map e₂ := hu₂ ▸ Finset.mem_map_of_mem e₁ hx
      obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hmem
      have hval := congrArg Fin.val hy
      simp only [e₁, e₂, Fin.castAddEmb_apply, Fin.natAddEmb_apply, Fin.val_castAdd,
        Fin.val_natAdd] at hval
      omega
    have hcard_union : (𝒜₁ ∪ 𝒜₂).card = a + b := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
        card_colexInitSeg (le_add_choose a hl), card_colexInitSeg (le_add_choose b hl)]
    have hsized : ((𝒜₁ ∪ 𝒜₂ : Finset (Finset (Fin (p₁ + p₂)))) :
        Set (Finset (Fin (p₁ + p₂)))).Sized l := fun s hs ↦ by
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hs) with hs₁ | hs₂
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hs₁
        simpa [mapEmb_apply] using (isInitSeg_colexInitSeg p₁ l a).1 hu
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hs₂
        simpa [mapEmb_apply] using (isInitSeg_colexInitSeg p₂ l b).1 hu
    have hsh_union : ∂ (𝒜₁ ∪ 𝒜₂) = ∂ 𝒜₁ ∪ ∂ 𝒜₂ := by
      ext t
      simp only [Finset.mem_shadow_iff, Finset.mem_union]
      exact ⟨fun ⟨s, hs, h⟩ ↦ hs.elim (fun h1 ↦ Or.inl ⟨s, h1, h⟩) (fun h2 ↦ Or.inr ⟨s, h2, h⟩),
        fun h ↦ h.elim (fun ⟨s, h1, h'⟩ ↦ ⟨s, Or.inl h1, h'⟩)
          (fun ⟨s, h2, h'⟩ ↦ ⟨s, Or.inr h2, h'⟩)⟩
    have hsh₁ : (∂ 𝒜₁).card = kkShadow l a := by
      rw [shadow_map_embedding, Finset.card_map, card_shadow_colexInitSeg (le_add_choose a hl)]
    have hsh₂ : (∂ 𝒜₂).card = kkShadow l b := by
      rw [shadow_map_embedding, Finset.card_map, card_shadow_colexInitSeg (le_add_choose b hl)]
    calc
      kkShadow l (a + b) = kkShadow l (𝒜₁ ∪ 𝒜₂).card := by rw [hcard_union]
      _ ≤ (∂ (𝒜₁ ∪ 𝒜₂)).card := kkShadow_le_card_shadow hsized
      _ ≤ (∂ 𝒜₁).card + (∂ 𝒜₂).card := by rw [hsh_union]; exact Finset.card_union_le _ _
      _ = kkShadow l a + kkShadow l b := by rw [hsh₁, hsh₂]

/-- Step B (Pascal binomial bound): for `1 ≤ l ≤ m`, `kkShadow l (m.choose (l + 1)) ≤ m.choose l`.
-/
theorem kkShadow_choose_succ_le {l m : ℕ} (hl : 1 ≤ l) (hm : l ≤ m) :
    kkShadow l (m.choose (l + 1)) ≤ m.choose l := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hm with rfl | hlt
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _), kkShadow_zero_right]
      exact Nat.zero_le _
    · have hlk : l ≤ k := Nat.lt_succ_iff.mp hlt
      rw [Nat.choose_succ_succ k l]
      calc
        kkShadow l (k.choose l + k.choose (l + 1))
            ≤ kkShadow l (k.choose l) + kkShadow l (k.choose (l + 1)) := kkShadow_add_le l _ _
        _ ≤ k.choose (l - 1) + k.choose l :=
            Nat.add_le_add (kkShadow_choose hl hlk).le (ih hlk)
        _ = (k + 1).choose l := (choose_succ_of_pos k hl).symm

/-- Step C (Level monotonicity, single step): for `1 ≤ l`, `kkShadow l c ≤ kkShadow (l + 1) c`. -/
theorem kkShadow_le_succ {l : ℕ} (hl : 1 ≤ l) (c : ℕ) :
    kkShadow l c ≤ kkShadow (l + 1) c := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  · set S : Finset ℕ :=
      (Finset.range (c + l + 3)).filter (fun m ↦ l + 1 ≤ m ∧ m.choose (l + 1) ≤ c)
    have hS : S.Nonempty := ⟨l + 1, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), le_rfl, by rw [Nat.choose_self]; omega⟩⟩
    set m : ℕ := S.max' hS
    have hm_mem := Finset.mem_filter.mp (Finset.max'_mem S hS)
    have hm_ge : l + 1 ≤ m := hm_mem.2.1
    have hm_le : m.choose (l + 1) ≤ c := hm_mem.2.2
    have hm_bound : m + 1 < c + l + 3 := by
      by_contra hge
      have hbig : c + 1 ≤ m.choose (l + 1) :=
        (le_add_choose (c + 1) (show 1 ≤ l + 1 by omega)).trans
          (Nat.choose_le_choose (l + 1) (by omega))
      omega
    have hlt_next : c < (m + 1).choose (l + 1) := by
      by_contra hle
      have hmem' : m + 1 ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hm_bound, by omega, not_lt.mp hle⟩
      have := Finset.le_max' S (m + 1) hmem'
      omega
    set r : ℕ := c - m.choose (l + 1)
    have hc_eq : c = m.choose (l + 1) + r := by omega
    have hpas : (m + 1).choose (l + 1) = m.choose l + m.choose (l + 1) := Nat.choose_succ_succ m l
    have hr : r ≤ m.choose l := by omega
    calc
      kkShadow l c = kkShadow l (m.choose (l + 1) + r) := by rw [hc_eq]
      _ ≤ kkShadow l (m.choose (l + 1)) + kkShadow l r := kkShadow_add_le l _ _
      _ ≤ m.choose l + kkShadow l r :=
          Nat.add_le_add_right (kkShadow_choose_succ_le hl (by omega)) _
      _ = kkShadow (l + 1) (m.choose (l + 1) + r) := (kkShadow_succ_choose_add hm_ge hr).symm
      _ = kkShadow (l + 1) c := by rw [← hc_eq]

/-- Step C (Level monotonicity, general): for `1 ≤ l₁ ≤ l₂`, `kkShadow l₁ c ≤ kkShadow l₂ c`. -/
theorem kkShadow_mono_level {l₁ l₂ : ℕ} (hl₁ : 1 ≤ l₁) (h : l₁ ≤ l₂) (c : ℕ) :
    kkShadow l₁ c ≤ kkShadow l₂ c := by
  induction h with
  | refl => exact le_rfl
  | @step k hk ih => exact ih.trans (kkShadow_le_succ (hl₁.trans hk) c)

/-- Step D (Galois complementation duality, forward direction): for `a < p` and `c ≤ p.choose a`,
`kkShadow (a + 1) (p.choose (a + 1) - kkShadow (p - a) c) ≤ p.choose a - c`. -/
theorem kkShadow_sub_kkShadow_le {p a c : ℕ} (ha : a < p) (hc : c ≤ p.choose a) :
    kkShadow (a + 1) (p.choose (a + 1) - kkShadow (p - a) c) ≤ p.choose a - c := by
  have hc' : c ≤ p.choose (p - a) := by rwa [Nat.choose_symm ha.le]
  set 𝒜 : Finset (Finset (Fin p)) := colexInitSeg p (p - a) c
  have h𝒜_sized : (𝒜 : Set (Finset (Fin p))).Sized (p - a) := (isInitSeg_colexInitSeg p _ c).1
  have hsh_sub : (∂ 𝒜)ᶜˢ ⊆ (Finset.univ : Finset (Fin p)).powersetCard (a + 1) := fun t ht ↦ by
    have hcard : tᶜ.card = p - a - 1 := h𝒜_sized.shadow (Finset.mem_compls.mp ht)
    rw [Finset.card_compl, Fintype.card_fin] at hcard
    have hle : t.card ≤ p := by simpa using Finset.card_le_univ t
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ t, by omega⟩
  set ℬ : Finset (Finset (Fin p)) :=
    (Finset.univ : Finset (Fin p)).powersetCard (a + 1) \ (∂ 𝒜)ᶜˢ
  have hℬ_card : ℬ.card = p.choose (a + 1) - kkShadow (p - a) c := by
    rw [Finset.card_sdiff_of_subset hsh_sub, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, Finset.card_compls, card_shadow_colexInitSeg hc']
  have hℬ_sized : (ℬ : Set (Finset (Fin p))).Sized (a + 1) := fun t ht ↦
    (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp ht).1).2
  have hdisj : Disjoint (∂ ℬ) 𝒜ᶜˢ := Finset.disjoint_left.mpr fun u huB huA ↦ by
    obtain ⟨b, hbu, hmemB⟩ := Finset.mem_shadow_iff_insert_mem.mp huB
    refine (Finset.mem_sdiff.mp hmemB).2 (Finset.mem_compls.mpr ?_)
    have heq : (insert b u)ᶜ = uᶜ.erase b := by
      ext x; simp only [Finset.mem_compl, Finset.mem_insert, not_or, Finset.mem_erase]
    rw [heq]
    exact Finset.erase_mem_shadow (Finset.mem_compls.mp huA) (Finset.mem_compl.mpr hbu)
  have hunion_sub : ∂ ℬ ∪ 𝒜ᶜˢ ⊆ (Finset.univ : Finset (Fin p)).powersetCard a := fun u hu ↦ by
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ u, ?_⟩
    rcases Finset.mem_union.mp hu with huB | huA
    · simpa using hℬ_sized.shadow huB
    · have hcard : uᶜ.card = p - a := h𝒜_sized (Finset.mem_compls.mp huA)
      rw [Finset.card_compl, Fintype.card_fin] at hcard
      have hle : u.card ≤ p := by simpa using Finset.card_le_univ u
      omega
  have hsum_le : (∂ ℬ).card + c ≤ p.choose a := by
    have h1 := Finset.card_le_card hunion_sub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_compls, card_colexInitSeg hc',
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  calc
    kkShadow (a + 1) (p.choose (a + 1) - kkShadow (p - a) c) = kkShadow (a + 1) ℬ.card := by
      rw [hℬ_card]
    _ ≤ (∂ ℬ).card := kkShadow_le_card_shadow hℬ_sized
    _ ≤ p.choose a - c := by omega

/-- Step D (Galois complementation duality, adjoint additive form): for `a < p`,
`c ≤ p.choose a`, `u ≤ p.choose (a + 1)`, if `kkShadow (a + 1) u ≤ p.choose a - c`, then
`u + kkShadow (p - a) c ≤ p.choose (a + 1)`. -/
theorem add_kkShadow_le_choose_of_kkShadow_le {p a c u : ℕ} (ha : a < p) (hc : c ≤ p.choose a)
    (hu : u ≤ p.choose (a + 1)) (h : kkShadow (a + 1) u ≤ p.choose a - c) :
    u + kkShadow (p - a) c ≤ p.choose (a + 1) := by
  set ℬ : Finset (Finset (Fin p)) := colexInitSeg p (a + 1) u
  have hℬ_sized : (ℬ : Set (Finset (Fin p))).Sized (a + 1) := (isInitSeg_colexInitSeg p _ u).1
  have hsh_sub : ∂ ℬ ⊆ (Finset.univ : Finset (Fin p)).powersetCard a := fun t ht ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ t, by simpa using hℬ_sized.shadow ht⟩
  set 𝒜₀ : Finset (Finset (Fin p)) := (Finset.univ : Finset (Fin p)).powersetCard a \ ∂ ℬ
  set 𝒜 : Finset (Finset (Fin p)) := 𝒜₀ᶜˢ
  have h𝒜_card : c ≤ 𝒜.card := by
    rw [Finset.card_compls, Finset.card_sdiff_of_subset hsh_sub, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, card_shadow_colexInitSeg hu]
    omega
  have h𝒜_sized : (𝒜 : Set (Finset (Fin p))).Sized (p - a) := fun s hs ↦ by
    have hcard : sᶜ.card = a :=
      (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp (Finset.mem_compls.mp hs)).1).2
    rw [Finset.card_compl, Fintype.card_fin] at hcard
    have hle : s.card ≤ p := by simpa using Finset.card_le_univ s
    omega
  have hdisj : Disjoint ℬ (∂ 𝒜)ᶜˢ := Finset.disjoint_left.mpr fun t htB htA ↦ by
    obtain ⟨b, hbt, hmemA⟩ := Finset.mem_shadow_iff_insert_mem.mp (Finset.mem_compls.mp htA)
    rw [Finset.mem_compls] at hmemA
    have heq : (insert b tᶜ)ᶜ = t.erase b := by
      ext x; simp only [Finset.mem_compl, Finset.mem_insert, not_or, Finset.mem_erase, not_not]
    rw [heq] at hmemA
    exact (Finset.mem_sdiff.mp hmemA).2 (Finset.erase_mem_shadow htB (by simpa using hbt))
  have hunion_sub : ℬ ∪ (∂ 𝒜)ᶜˢ ⊆ (Finset.univ : Finset (Fin p)).powersetCard (a + 1) :=
    fun t ht ↦ by
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ t, ?_⟩
      rcases Finset.mem_union.mp ht with htB | htA
      · exact hℬ_sized htB
      · have hcard : tᶜ.card = p - a - 1 := h𝒜_sized.shadow (Finset.mem_compls.mp htA)
        rw [Finset.card_compl, Fintype.card_fin] at hcard
        have hle : t.card ≤ p := by simpa using Finset.card_le_univ t
        omega
  have hsum_le : u + (∂ 𝒜).card ≤ p.choose (a + 1) := by
    have h1 := Finset.card_le_card hunion_sub
    rw [Finset.card_union_of_disjoint hdisj, card_colexInitSeg hu, Finset.card_compls,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  have hkk : kkShadow (p - a) c ≤ (∂ 𝒜).card :=
    (kkShadow_mono h𝒜_card).trans (kkShadow_le_card_shadow h𝒜_sized)
  omega

/-- Step D (Galois complementation duality, adjoint subtraction form): for `a < p`,
`c ≤ p.choose a`, `u ≤ p.choose (a + 1)`, if `kkShadow (a + 1) u ≤ p.choose a - c`, then
`u ≤ p.choose (a + 1) - kkShadow (p - a) c`. -/
theorem le_sub_kkShadow_of_kkShadow_le {p a c u : ℕ} (ha : a < p) (hc : c ≤ p.choose a)
    (hu : u ≤ p.choose (a + 1)) (h : kkShadow (a + 1) u ≤ p.choose a - c) :
    u ≤ p.choose (a + 1) - kkShadow (p - a) c := by
  have := add_kkShadow_le_choose_of_kkShadow_le ha hc hu h
  omega

/-- Two-slot Kruskal–Katona inequality (underflow case): for `l₁ ≤ l₂`,
`kkShadow l₁ (c₁ + c₂) ≤ kkShadow l₁ c₁ + kkShadow l₂ c₂`. -/
theorem kkShadow_two_slot_le_of_le {l₁ l₂ c₁ c₂ : ℕ} (h12 : l₁ ≤ l₂) :
    kkShadow l₁ (c₁ + c₂) ≤ kkShadow l₁ c₁ + kkShadow l₂ c₂ := by
  rcases Nat.eq_zero_or_pos l₁ with rfl | hl₁
  · simp
  · exact (kkShadow_add_le l₁ c₁ c₂).trans
      (Nat.add_le_add_left (kkShadow_mono_level hl₁ h12 c₂) _)

/-- Two-slot Kruskal–Katona inequality (overflow case): for `l₁ ≤ l₂ ≤ p`, `c₁ ≤ p.choose l₁`,
`c₂ ≤ p.choose l₂`, and `p.choose l₁ < c₁ + c₂`, pushing weight from slot 2 to saturate slot 1
never increases the total shadow. -/
theorem kkShadow_two_slot_le_of_gt {p l₁ l₂ c₁ c₂ : ℕ} (h12 : l₁ ≤ l₂) (hl₂ : l₂ ≤ p)
    (hc₁ : c₁ ≤ p.choose l₁) (hc₂ : c₂ ≤ p.choose l₂) (hgt : p.choose l₁ < c₁ + c₂) :
    kkShadow l₁ (p.choose l₁) + kkShadow l₂ (c₁ + c₂ - p.choose l₁) ≤
      kkShadow l₁ c₁ + kkShadow l₂ c₂ := by
  rcases Nat.eq_zero_or_pos l₁ with rfl | hl₁
  · simp only [kkShadow_zero_left, zero_add]
    exact kkShadow_mono (by omega)
  · rcases eq_or_lt_of_le hl₂ with hl₂p | hl₂_lt
    · rw [hl₂p, Nat.choose_self] at hc₂
      have hEq : c₁ = p.choose l₁ := by omega
      have hsub : c₁ + c₂ - p.choose l₁ = c₂ := by omega
      rw [hsub, hEq]
    · set a₁ : ℕ := l₁ - 1
      set a₂ : ℕ := l₂ - 1
      have ha₁ : a₁ < p := by omega
      have ha₂ : a₂ < p := by omega
      have ha₁_succ : a₁ + 1 = l₁ := by omega
      have ha₂_succ : a₂ + 1 = l₂ := by omega
      have hs₁_le : kkShadow l₁ c₁ ≤ p.choose a₁ :=
        (kkShadow_mono hc₁).trans_eq (kkShadow_choose hl₁ (by omega))
      have hs₂_le : kkShadow l₂ c₂ ≤ p.choose a₂ :=
        (kkShadow_mono hc₂).trans_eq (kkShadow_choose (by omega) hl₂)
      set m₁ : ℕ := p.choose a₁ - kkShadow l₁ c₁
      set n₂ : ℕ := p.choose a₂ - kkShadow l₂ c₂
      set d : ℕ := p.choose l₁ - c₁
      have hm₁_adj : c₁ + kkShadow (p - a₁) m₁ ≤ p.choose l₁ := by
        have h := add_kkShadow_le_choose_of_kkShadow_le (c := m₁) ha₁ (Nat.sub_le _ _)
          (ha₁_succ.symm ▸ hc₁) (by rw [ha₁_succ]; omega)
        rwa [ha₁_succ] at h
      have hn₂_adj : c₂ + kkShadow (p - a₂) n₂ ≤ p.choose l₂ := by
        have h := add_kkShadow_le_choose_of_kkShadow_le (c := n₂) ha₂ (Nat.sub_le _ _)
          (ha₂_succ.symm ▸ hc₂) (by rw [ha₂_succ]; omega)
        rwa [ha₂_succ] at h
      have hmono_lvl : kkShadow (p - a₂) m₁ ≤ kkShadow (p - a₁) m₁ :=
        kkShadow_mono_level (by omega) (by omega) m₁
      have hsum_adj : kkShadow (p - a₂) (n₂ + m₁) ≤ p.choose l₂ - c₂ + d :=
        (kkShadow_add_le _ _ _).trans (by omega)
      have hnm_le : n₂ + m₁ ≤ p.choose a₂ := by
        by_contra hbig
        have hge : p.choose (p - a₂) + 1 ≤ n₂ + m₁ := by
          rw [Nat.choose_symm ha₂.le]; omega
        have hsplit := kkShadow_choose_add (m := p) (l := p - a₂) (r := 1)
          (by omega) (Nat.sub_le p a₂) (Nat.choose_pos (by omega))
        have hstrict : p.choose l₂ < kkShadow (p - a₂) (p.choose (p - a₂) + 1) := by
          rw [hsplit, kkShadow_one_right (by omega)]
          have hsym : p.choose (p - a₂ - 1) = p.choose l₂ := by
            rw [← Nat.choose_symm hl₂]; congr 1; omega
          rw [hsym]; omega
        have hmono := kkShadow_mono (l := p - a₂) hge
        omega
      have hdual := kkShadow_sub_kkShadow_le ha₂ hnm_le
      rw [ha₂_succ] at hdual
      have hkk_c₂d : kkShadow l₂ (c₁ + c₂ - p.choose l₁) ≤ p.choose a₂ - (n₂ + m₁) :=
        (kkShadow_mono (by omega)).trans hdual
      have hchoose₁ : kkShadow l₁ (p.choose l₁) = p.choose a₁ := kkShadow_choose hl₁ (by omega)
      rw [hchoose₁]
      omega

/-- Unified two-slot Kruskal–Katona inequality: for `l₁ ≤ l₂ ≤ p`, `c₁ ≤ p.choose l₁`, and
`c₂ ≤ p.choose l₂`, moving as much weight as possible into slot 1 never increases the sum of
shadows. -/
theorem kkShadow_two_slot_le {p l₁ l₂ c₁ c₂ : ℕ} (h12 : l₁ ≤ l₂) (hl₂ : l₂ ≤ p)
    (hc₁ : c₁ ≤ p.choose l₁) (hc₂ : c₂ ≤ p.choose l₂) :
    kkShadow l₁ (min (p.choose l₁) (c₁ + c₂)) +
        kkShadow l₂ (c₁ + c₂ - min (p.choose l₁) (c₁ + c₂)) ≤
      kkShadow l₁ c₁ + kkShadow l₂ c₂ := by
  by_cases hle : c₁ + c₂ ≤ p.choose l₁
  · rw [Nat.min_eq_right hle, Nat.sub_self, kkShadow_zero_right, add_zero]
    exact kkShadow_two_slot_le_of_le h12
  · have hgt : p.choose l₁ < c₁ + c₂ := lt_of_not_ge hle
    rw [Nat.min_eq_left hgt.le]
    exact kkShadow_two_slot_le_of_gt h12 hl₂ hc₁ hc₂ hgt

/-- Greedy left-fill across `r` slots with capacities `cap : Fin r → ℕ` and total weight `total`:
fills slot `0` first, then slot `1`, and so on. -/
def greedyFill {r : ℕ} (cap : Fin r → ℕ) (total : ℕ) (i : Fin r) : ℕ :=
  min (cap i) (total - ∑ j ∈ Finset.univ.filter (· < i), cap j)

/-- Definitional formula for `greedyFill`. -/
lemma greedyFill_def {r : ℕ} (cap : Fin r → ℕ) (total : ℕ) (i : Fin r) :
    greedyFill cap total i =
      min (cap i) (total - ∑ j ∈ Finset.univ.filter (· < i), cap j) := by rfl

/-- Each slot of `greedyFill` respects its capacity. -/
lemma greedyFill_le_cap {r : ℕ} (cap : Fin r → ℕ) (total : ℕ) (i : Fin r) :
    greedyFill cap total i ≤ cap i := by
  rw [greedyFill_def]; exact Nat.min_le_left _ _

/-- Value of `greedyFill` at slot `0`. -/
lemma greedyFill_zero {r : ℕ} (cap : Fin (r + 1) → ℕ) (total : ℕ) :
    greedyFill cap total 0 = min (cap 0) total := by
  rw [greedyFill_def]
  have hempty : Finset.univ.filter (fun j : Fin (r + 1) ↦ j < 0) = ∅ := by ext j; simp
  rw [hempty, Finset.sum_empty, Nat.sub_zero]

/-- Recursive tail formula for `greedyFill` at successor indices. -/
lemma greedyFill_succ {r : ℕ} (cap : Fin (r + 1) → ℕ) (total : ℕ) (i : Fin r) :
    greedyFill cap total i.succ =
      greedyFill (fun j ↦ cap j.succ) (total - cap 0) i := by
  rw [greedyFill_def, greedyFill_def]
  have hsplit : Finset.univ.filter (fun j : Fin (r + 1) ↦ j < i.succ) =
      insert 0 ((Finset.univ.filter (fun j : Fin r ↦ j < i)).map (Fin.succEmb r)) := by
    ext x
    refine Fin.cases (by simp) (fun y ↦ ?_) x
    simp [Fin.succ_lt_succ_iff]
  have hsum : ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) ↦ j < i.succ), cap j =
      cap 0 + ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ j < i), cap j.succ := by
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_map]; rfl
  rw [hsum, Nat.sub_add_eq]

/-- Whenever `total ≤ ∑ i, cap i`, the entries of `greedyFill cap total` sum to `total`. -/
lemma sum_greedyFill {r : ℕ} (cap : Fin r → ℕ) {total : ℕ} (ht : total ≤ ∑ i, cap i) :
    ∑ i, greedyFill cap total i = total := by
  induction r generalizing total with
  | zero => simp only [Finset.univ_eq_empty, Finset.sum_empty] at ht ⊢; omega
  | succ r ih =>
    rw [Fin.sum_univ_succ, greedyFill_zero]
    simp_rw [greedyFill_succ]
    rw [Fin.sum_univ_succ] at ht
    rw [ih (fun j ↦ cap j.succ) (by omega)]
    omega

private lemma exists_greedy_head {p r : ℕ} {l c : Fin (r + 1) → ℕ}
    (hl_mono : Monotone l) (hl_le : ∀ i, l i ≤ p) (hc : ∀ i, c i ≤ p.choose (l i)) :
    ∃ c' : Fin (r + 1) → ℕ,
      c' 0 = min (p.choose (l 0)) (∑ i, c i) ∧
      (∀ i, c' i ≤ p.choose (l i)) ∧
      ∑ i, c' i = ∑ i, c i ∧
      ∑ i, kkShadow (l i) (c' i) ≤ ∑ i, kkShadow (l i) (c i) := by
  induction r with
  | zero =>
    refine ⟨c, ?_, hc, rfl, le_rfl⟩
    rw [Fin.sum_univ_one]
    exact (Nat.min_eq_right (hc 0)).symm
  | succ r ih =>
    obtain ⟨c₁, hc₁_0, hc₁_le, hc₁_sum, hc₁_sh⟩ := ih
      (l := fun i ↦ l i.castSucc) (c := fun i ↦ c i.castSucc)
      (fun _ _ h ↦ hl_mono (Fin.castSucc_le_castSucc_iff.mpr h))
      (fun i ↦ hl_le i.castSucc) (fun i ↦ hc i.castSucc)
    rw [Fin.castSucc_zero] at hc₁_0
    have hc₁_le0 : c₁ 0 ≤ p.choose (l 0) := by
      simpa only [Fin.castSucc_zero] using hc₁_le 0
    set new0 : ℕ := min (p.choose (l 0)) (c₁ 0 + c (Fin.last (r + 1)))
    set newLast : ℕ := c₁ 0 + c (Fin.last (r + 1)) - new0
    let c' : Fin (r + 2) → ℕ := Fin.lastCases newLast (Fin.cases new0 (fun j ↦ c₁ j.succ))
    have hc'_0 : c' 0 = new0 := by
      rw [← Fin.castSucc_zero]; dsimp only [c']; rw [Fin.lastCases_castSucc, Fin.cases_zero]
    have hc'_last : c' (Fin.last (r + 1)) = newLast := by
      dsimp only [c']; rw [Fin.lastCases_last]
    have hc'_mid : ∀ j : Fin r, c' j.succ.castSucc = c₁ j.succ := fun j ↦ by
      dsimp only [c']; rw [Fin.lastCases_castSucc, Fin.cases_succ]
    have htwo := kkShadow_two_slot_le (hl_mono (Fin.zero_le (Fin.last (r + 1))))
      (hl_le (Fin.last (r + 1))) hc₁_le0 (hc (Fin.last (r + 1)))
    have hnew0_eq : new0 = min (p.choose (l 0)) (∑ i, c i) := by
      rw [Fin.sum_univ_castSucc]
      change min (p.choose (l 0)) (c₁ 0 + c (Fin.last (r + 1))) =
        min (p.choose (l 0)) ((∑ i : Fin (r + 1), c i.castSucc) + c (Fin.last (r + 1)))
      rw [hc₁_0]; omega
    have hc'_le : ∀ i, c' i ≤ p.choose (l i) := fun i ↦
      Fin.lastCases (by rw [hc'_last]; have := hc (Fin.last (r + 1)); omega)
        (Fin.cases (by rw [Fin.castSucc_zero, hc'_0]; exact Nat.min_le_left _ _)
          (fun k ↦ by rw [hc'_mid k]; exact hc₁_le k.succ)) i
    have hc'_sum : ∑ i, c' i = ∑ i, c i := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ, Fin.castSucc_zero, hc'_0, hc'_last]
      simp_rw [hc'_mid]
      rw [Fin.sum_univ_castSucc, ← hc₁_sum, Fin.sum_univ_succ]
      omega
    have hc'_sh : ∑ i, kkShadow (l i) (c' i) ≤ ∑ i, kkShadow (l i) (c i) := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ, Fin.castSucc_zero, hc'_0, hc'_last]
      simp_rw [hc'_mid]
      rw [Fin.sum_univ_castSucc (f := fun i ↦ kkShadow (l i) (c i))]
      have hsplit₁ : ∑ i : Fin (r + 1), kkShadow (l i.castSucc) (c₁ i) =
          kkShadow (l 0) (c₁ 0) + ∑ j : Fin r, kkShadow (l j.succ.castSucc) (c₁ j.succ) := by
        rw [Fin.sum_univ_succ, Fin.castSucc_zero]
      have h1 : kkShadow (l 0) new0 + kkShadow (l (Fin.last (r + 1))) newLast ≤
          kkShadow (l 0) (c₁ 0) + kkShadow (l (Fin.last (r + 1))) (c (Fin.last (r + 1))) := htwo
      omega
    exact ⟨c', hc'_0.trans hnew0_eq, hc'_le, hc'_sum, hc'_sh⟩

/-- Multi-slot greedy left-fill inequality: for monotone degrees `l : Fin r → ℕ` with `l i ≤ p`
and capacities `p.choose (l i)`, greedy left-fill minimizes the sum of Kruskal–Katona shadows
over all valid allocations of the same total size. -/
theorem kkShadow_sum_greedy_le {p r : ℕ} {l c : Fin r → ℕ}
    (hl_mono : Monotone l) (hl_le : ∀ i, l i ≤ p) (hc : ∀ i, c i ≤ p.choose (l i)) :
    ∑ i : Fin r, kkShadow (l i) (greedyFill (fun i ↦ p.choose (l i)) (∑ i, c i) i) ≤
      ∑ i : Fin r, kkShadow (l i) (c i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨c', hc'_0, hc'_le, hc'_sum, hc'_sh⟩ := exists_greedy_head hl_mono hl_le hc
    have htail_sum : ∑ j : Fin r, c' j.succ = (∑ i, c i) - p.choose (l 0) := by
      have h1 := hc'_sum; rw [Fin.sum_univ_succ, hc'_0] at h1; omega
    have hih := ih (l := fun j ↦ l j.succ) (c := fun j ↦ c' j.succ)
      (fun _ _ h ↦ hl_mono (Fin.succ_le_succ_iff.mpr h))
      (fun j ↦ hl_le j.succ) (fun j ↦ hc'_le j.succ)
    rw [htail_sum] at hih
    calc
      ∑ i : Fin (r + 1),
          kkShadow (l i) (greedyFill (fun i ↦ p.choose (l i)) (∑ i, c i) i)
          = kkShadow (l 0) (min (p.choose (l 0)) (∑ i, c i)) +
              ∑ j : Fin r, kkShadow (l j.succ)
                (greedyFill (fun j ↦ p.choose (l j.succ)) ((∑ i, c i) - p.choose (l 0)) j) := by
            rw [Fin.sum_univ_succ, greedyFill_zero]
            congr 1
            exact Finset.sum_congr rfl fun j _ ↦ by rw [greedyFill_succ]
      _ ≤ kkShadow (l 0) (c' 0) + ∑ j : Fin r, kkShadow (l j.succ) (c' j.succ) := by
            rw [hc'_0]; exact Nat.add_le_add_left hih _
      _ = ∑ i : Fin (r + 1), kkShadow (l i) (c' i) :=
            (Fin.sum_univ_succ (fun i ↦ kkShadow (l i) (c' i))).symm
      _ ≤ ∑ i : Fin (r + 1), kkShadow (l i) (c i) := hc'_sh

end Papers.arxiv_2610_14985
