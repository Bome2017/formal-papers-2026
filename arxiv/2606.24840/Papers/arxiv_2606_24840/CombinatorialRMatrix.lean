module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Azenhas, "The inverse reduction map in
   the quantum Littlewood-Richardson bijection", arXiv:2606.24840,
   https://arxiv.org/abs/2606.24840v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24840.ColumnFinset

/-!
# Combinatorial R-Matrix on Single-Column Bounded Semistandard Tableaux

This module defines the Nakayashiki–Yamada combinatorial $R$-matrix `columnRMatrixFinset` on
`Finset ℕ` and lifts it to `columnRMatrix` and `columnRMatrixEquiv` on single-column bounded
semistandard Young tableaux `TauCeti.BoundedSSYT m (YoungDiagram.vertical k)`. It proves
cardinality and range preservation, order-reversal duality, involutivity, Watanabe's specialized
identities (subset swap, complement-prefix, complement-max, and forward/inverse camel identities),
and a concrete non-swapping witness at `m = 4`, all under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_24840

open Finset
open TauCeti (BoundedSSYT)
open YoungDiagram (vertical)

/-! ### 1. Combinatorial R-matrix on `Finset ℕ` -/

/-- The Nakayashiki–Yamada combinatorial $R$-matrix on pairs of finite subsets of `ℕ`. -/
def columnRMatrixFinset (A B : Finset ℕ) : Finset ℕ × Finset ℕ :=
  if A.card ≤ B.card then
    let b'' := nyRemainMin (A.sort (· ≤ ·)) B
    (A ∪ b'', B \ b'')
  else
    let a'' := nyRemainMax (B.sort (· ≤ ·)) A
    (A \ a'', B ∪ a'')

/-- Definitional formula for `columnRMatrixFinset`. -/
theorem columnRMatrixFinset_def (A B : Finset ℕ) :
    columnRMatrixFinset A B =
      if A.card ≤ B.card then
        let b'' := nyRemainMin (A.sort (· ≤ ·)) B
        (A ∪ b'', B \ b'')
      else
        let a'' := nyRemainMax (B.sort (· ≤ ·)) A
        (A \ a'', B ∪ a'') := by rfl

/-- The first output component of `columnRMatrixFinset A B` is contained in `A ∪ B`. -/
theorem columnRMatrixFinset_fst_subset (A B : Finset ℕ) :
    (columnRMatrixFinset A B).1 ⊆ A ∪ B := by
  rw [columnRMatrixFinset_def]
  split_ifs
  exacts [union_subset subset_union_left ((nyRemainMin_subset _ _).trans subset_union_right),
    sdiff_subset.trans subset_union_left]

/-- The second output component of `columnRMatrixFinset A B` is contained in `A ∪ B`. -/
theorem columnRMatrixFinset_snd_subset (A B : Finset ℕ) :
    (columnRMatrixFinset A B).2 ⊆ A ∪ B := by
  rw [columnRMatrixFinset_def]
  split_ifs
  exacts [sdiff_subset.trans subset_union_right,
    union_subset subset_union_right ((nyRemainMax_subset _ _).trans subset_union_left)]

/-- Range preservation for `columnRMatrixFinset`. -/
theorem subset_range_columnRMatrixFinset {m : ℕ} {A B : Finset ℕ}
    (hA : A ⊆ range m) (hB : B ⊆ range m) :
    (columnRMatrixFinset A B).1 ⊆ range m ∧ (columnRMatrixFinset A B).2 ⊆ range m :=
  ⟨(columnRMatrixFinset_fst_subset A B).trans (union_subset hA hB),
    (columnRMatrixFinset_snd_subset A B).trans (union_subset hA hB)⟩

@[simp, grind =]
theorem columnRMatrixFinset_fst_card (A B : Finset ℕ) :
    (columnRMatrixFinset A B).1.card = B.card := by
  rw [columnRMatrixFinset_def]
  split_ifs
  · rw [card_union_of_disjoint (disjoint_nyRemainMin A B), card_nyRemainMin, length_sort]; omega
  · rw [card_sdiff_of_subset (nyRemainMax_subset _ _), card_nyRemainMax, length_sort]; omega

@[simp, grind =]
theorem columnRMatrixFinset_snd_card (A B : Finset ℕ) :
    (columnRMatrixFinset A B).2.card = A.card := by
  rw [columnRMatrixFinset_def]
  split_ifs
  · rw [card_sdiff_of_subset (nyRemainMin_subset _ _), card_nyRemainMin, length_sort]; omega
  · rw [card_union_of_disjoint (disjoint_nyRemainMax B A), card_nyRemainMax, length_sort]; omega

/-- Cardinality swap for `columnRMatrixFinset`. -/
theorem card_columnRMatrixFinset (A B : Finset ℕ) :
    (columnRMatrixFinset A B).1.card = B.card ∧ (columnRMatrixFinset A B).2.card = A.card :=
  ⟨columnRMatrixFinset_fst_card A B, columnRMatrixFinset_snd_card A B⟩

/-- Equal-cardinality columns are fixed by `columnRMatrixFinset`. -/
theorem columnRMatrixFinset_eq_self_of_card_eq {A B : Finset ℕ} (hc : A.card = B.card) :
    columnRMatrixFinset A B = (A, B) := by
  have he : nyRemainMin (A.sort (· ≤ ·)) B = ∅ :=
    card_eq_zero.mp (by rw [card_nyRemainMin, length_sort, hc, Nat.sub_self])
  simp [columnRMatrixFinset_def, hc.le, he]

private theorem columnRMatrixFinset_of_ge {A B : Finset ℕ} (hle : B.card ≤ A.card) :
    columnRMatrixFinset A B =
      (A \ nyRemainMax (B.sort (· ≤ ·)) A, B ∪ nyRemainMax (B.sort (· ≤ ·)) A) := by
  rcases eq_or_lt_of_le hle with hc | hlt
  · have he : nyRemainMax (B.sort (· ≤ ·)) A = ∅ :=
      card_eq_zero.mp (by rw [card_nyRemainMax, length_sort, hc, Nat.sub_self])
    simp [columnRMatrixFinset_eq_self_of_card_eq hc.symm, he]
  · simp [columnRMatrixFinset_def, not_le.mpr hlt]

@[simp, grind =]
theorem columnRMatrixFinset_self (A : Finset ℕ) : columnRMatrixFinset A A = (A, A) :=
  columnRMatrixFinset_eq_self_of_card_eq rfl

@[simp, grind =]
theorem columnRMatrixFinset_empty_left (B : Finset ℕ) :
    columnRMatrixFinset ∅ B = (B, ∅) := by simp [columnRMatrixFinset_def]

@[simp, grind =]
theorem columnRMatrixFinset_empty_right (A : Finset ℕ) :
    columnRMatrixFinset A ∅ = (∅, A) := by
  rw [columnRMatrixFinset_of_ge (Nat.zero_le _)]; simp

private theorem sort_perm_cons_erase {s : Finset ℕ} {x : ℕ} (hx : x ∈ s) :
    (s.sort (· ≤ ·)).Perm (x :: (s.erase x).sort (· ≤ ·)) :=
  List.perm_of_nodup_nodup_toFinset_eq (s.sort_nodup _)
    (by simp [sort_nodup, mem_sort]) (by ext y; simp [hx])

private theorem sort_revFinset_perm {m : ℕ} {s : Finset ℕ} (hs : s ⊆ range m) :
    ((revFinset m s).sort (· ≤ ·)).Perm ((s.sort (· ≤ ·)).map (m - 1 - ·)) := by
  refine List.perm_of_nodup_nodup_toFinset_eq ((revFinset m s).sort_nodup _)
    ((s.sort_nodup _).map_on fun _ hx _ hy _ ↦ ?_) ?_
  · have := mem_range.mp (hs ((mem_sort _).mp hx))
    have := mem_range.mp (hs ((mem_sort _).mp hy)); omega
  · ext y
    rw [List.mem_toFinset, mem_sort, mem_revFinset hs, List.mem_toFinset, List.mem_map]
    refine ⟨fun ⟨_, h2⟩ ↦ ⟨m - 1 - y, (mem_sort _).mpr h2, by omega⟩, fun ⟨x, hx, hxy⟩ ↦ ?_⟩
    have := mem_range.mp (hs ((mem_sort _).mp hx))
    exact ⟨by omega, by rwa [← hxy, show m - 1 - (m - 1 - x) = x by omega, ← mem_sort (· ≤ ·)]⟩

private theorem columnRMatrixFinset_rev_lt {m : ℕ} {A B : Finset ℕ} (hA : A ⊆ range m)
    (hB : B ⊆ range m) (hlt : A.card < B.card) :
    columnRMatrixFinset (revFinset m B) (revFinset m A) =
      (revFinset m (columnRMatrixFinset A B).2, revFinset m (columnRMatrixFinset A B).1) := by
  have h2 : ¬ (revFinset m B).card ≤ (revFinset m A).card := by
    rw [card_revFinset hB, card_revFinset hA]; omega
  simp only [columnRMatrixFinset_def, hlt.le, h2, ↓reduceIte]
  have hrem : nyRemainMax ((revFinset m A).sort (· ≤ ·)) (revFinset m B) =
      revFinset m (nyRemainMin (A.sort (· ≤ ·)) B) :=
    (nyRemainMax_perm (sort_revFinset_perm hA) _).trans
      (nyRemainMax_revFinset (fun _ hx ↦ mem_range.mp (hA ((mem_sort _).mp hx))) hB)
  have hsdiff : revFinset m (B \ nyRemainMin (A.sort (· ≤ ·)) B) =
      revFinset m B \ revFinset m (nyRemainMin (A.sort (· ≤ ·)) B) := by
    ext y
    simp only [mem_sdiff, mem_revFinset (sdiff_subset.trans hB),
      mem_revFinset hB, mem_revFinset ((nyRemainMin_subset _ _).trans hB)]
    tauto
  rw [hrem, ← hsdiff]; simp only [revFinset_def, image_union]

/-- Order-reversal duality of `columnRMatrixFinset`. -/
theorem columnRMatrixFinset_rev {m : ℕ} {A B : Finset ℕ} (hA : A ⊆ range m) (hB : B ⊆ range m) :
    columnRMatrixFinset (revFinset m B) (revFinset m A) =
      (revFinset m (columnRMatrixFinset A B).2, revFinset m (columnRMatrixFinset A B).1) := by
  rcases lt_trichotomy A.card B.card with hlt | heq | hgt
  · exact columnRMatrixFinset_rev_lt hA hB hlt
  · rw [columnRMatrixFinset_eq_self_of_card_eq heq,
      columnRMatrixFinset_eq_self_of_card_eq (by rw [card_revFinset hB, card_revFinset hA, heq])]
  · have hinv := columnRMatrixFinset_rev_lt (revFinset_subset_range hB) (revFinset_subset_range hA)
      (by rw [card_revFinset hB, card_revFinset hA]; exact hgt)
    rw [revFinset_revFinset hA, revFinset_revFinset hB] at hinv
    have hu := union_subset (revFinset_subset_range hB) (revFinset_subset_range hA)
    have h1 := congrArg (fun p ↦ (revFinset m p.2, revFinset m p.1)) hinv.symm
    dsimp only at h1
    rwa [revFinset_revFinset ((columnRMatrixFinset_fst_subset _ _).trans hu),
      revFinset_revFinset ((columnRMatrixFinset_snd_subset _ _).trans hu)] at h1

private theorem nyRemainMax_nyRemainMin :
    ∀ n (a b : Finset ℕ), a.card = n → a.card ≤ b.card →
      nyRemainMax ((b \ nyRemainMin (a.sort (· ≤ ·)) b).sort (· ≤ ·))
        (a ∪ nyRemainMin (a.sort (· ≤ ·)) b) = nyRemainMin (a.sort (· ≤ ·)) b
  | 0, a, b, ha, _ => by rw [card_eq_zero.mp ha]; simp
  | n + 1, a, b, ha, hle => by
    have hxy : ∃ x ∈ a, ∃ y ∈ b, nyPickMin x b = b.erase y ∧
        ∀ s ⊆ b.erase y, x ∉ s ∧ nyPickMaxVal y (a ∪ s) = x := by
      by_cases hinter : (a ∩ b).Nonempty
      · obtain ⟨x, hx⟩ := hinter
        obtain ⟨hxa, hxb⟩ := mem_inter.mp hx
        exact ⟨x, hxa, x, hxb, by rw [nyPickMin_def, nyPickMinVal_self hxb], fun s hs ↦
          ⟨fun h ↦ (mem_erase.mp (hs h)).1 rfl, nyPickMaxVal_self (mem_union_left _ hxa)⟩⟩
      · have hd : Disjoint a b :=
          disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hinter)
        have hnd : ∀ {u v}, u ∈ a → v ∈ b → u ≠ v :=
          fun hu hv h ↦ disjoint_left.mp hd hu (h ▸ hv)
        by_cases hlt : ∃ x ∈ a, ∃ y ∈ b, x < y
        · let S := b.filter fun y ↦ ∃ x ∈ a, x < y
          let y := S.min' (let ⟨x, hx, y, hy, h⟩ := hlt; ⟨y, mem_filter.mpr ⟨hy, x, hx, h⟩⟩)
          obtain ⟨hyb, x₀, hx₀, h₀⟩ := mem_filter.mp (S.min'_mem _)
          let x := (a.filter (· < y)).max' ⟨x₀, mem_filter.mpr ⟨hx₀, h₀⟩⟩
          obtain ⟨hxa, hxy⟩ := mem_filter.mp ((a.filter (· < y)).max'_mem _)
          refine ⟨x, hxa, y, hyb,
            (nyPickMin_def x b).trans (congrArg (b.erase ·) (nyPickMinVal_ge hyb hxy.le
              fun u hu hxu ↦ S.min'_le _
                (mem_filter.mpr ⟨hu, x, hxa, lt_of_le_of_ne hxu (hnd hxa hu)⟩))),
            fun s hs ↦
            ⟨fun h ↦ disjoint_left.mp hd hxa (erase_subset _ _ (hs h)), nyPickMaxVal_le
              (mem_union_left _ hxa) hxy.le fun u hu huy ↦ (mem_union.mp hu).elim (fun hua ↦
                (a.filter (· < y)).le_max' u (mem_filter.mpr
                  ⟨hua, lt_of_le_of_ne huy (hnd hua hyb)⟩))
                fun hus ↦ by
                  obtain ⟨_, hub⟩ := mem_erase.mp (hs hus)
                  by_contra! hxu
                  exact absurd (S.min'_le u (mem_filter.mpr ⟨hub, x, hxa, hxu⟩)) (by omega)⟩⟩
        · push Not at hlt
          have ha_ne : a.Nonempty := card_pos.mp (by omega)
          have hb_ne : b.Nonempty := card_pos.mp (by omega)
          let x := a.max' ha_ne
          let y := b.min' hb_ne
          have hxa := a.max'_mem ha_ne
          have hyb := b.min'_mem hb_ne
          refine ⟨x, hxa, y, hyb,
            (nyPickMin_def x b).trans (congrArg (b.erase ·) (nyPickMinVal_lt hyb (fun u hu ↦
              lt_of_le_of_ne (hlt x hxa u hu) (hnd hxa hu).symm) (b.min'_le ·))), fun s hs ↦
            ⟨fun h ↦ disjoint_left.mp hd hxa (erase_subset _ _ (hs h)), nyPickMaxVal_gt
              (mem_union_left _ hxa) (fun u hu ↦ (mem_union.mp hu).elim (fun hua ↦
                lt_of_le_of_ne (hlt u hua y hyb) (hnd hua hyb).symm) fun hus ↦ lt_of_le_of_ne
                (b.min'_le _ (erase_subset _ _ (hs hus))) (mem_erase.mp (hs hus)).1.symm)
              fun u hu ↦ (mem_union.mp hu).elim (a.le_max' u) fun hus ↦ hlt x hxa u
                (erase_subset _ _ (hs hus))⟩⟩
    obtain ⟨x, hxa, y, hyb, hmin, hmax⟩ := hxy
    set b'' := nyRemainMin ((a.erase x).sort (· ≤ ·)) (b.erase y)
    have hy : y ∈ b \ b'' := mem_sdiff.mpr ⟨hyb, fun h ↦ (mem_erase.mp
      (nyRemainMin_subset _ _ h)).1 rfl⟩
    obtain ⟨hxb, hpick⟩ := hmax b'' (nyRemainMin_subset _ _)
    have hsdiff : (b \ b'').erase y = b.erase y \ b'' := by ext; simp [mem_sdiff]; tauto
    rw [nyRemainMin_perm (sort_perm_cons_erase hxa), nyRemainMin_cons, hmin, nyRemainMax_perm
      (sort_perm_cons_erase hy), nyRemainMax_cons, nyPickMax_def, hpick, erase_union_distrib,
      erase_eq_of_notMem hxb, hsdiff]
    exact nyRemainMax_nyRemainMin n (a.erase x) (b.erase y)
      (by rw [card_erase_of_mem hxa, ha]; rfl)
      (by rw [card_erase_of_mem hxa, card_erase_of_mem hyb]; omega)

private theorem columnRMatrixFinset_involutive_le {A B : Finset ℕ} (hle : A.card ≤ B.card) :
    columnRMatrixFinset (columnRMatrixFinset A B).1 (columnRMatrixFinset A B).2 = (A, B) := by
  set b'' := nyRemainMin (A.sort (· ≤ ·)) B
  have hcd : columnRMatrixFinset A B = (A ∪ b'', B \ b'') := by
    simp only [columnRMatrixFinset_def, hle, ↓reduceIte]; rfl
  have hge : (B \ b'').card ≤ (A ∪ b'').card := by
    rw [card_union_of_disjoint (disjoint_nyRemainMin A B),
      card_sdiff_of_subset (nyRemainMin_subset _ _), card_nyRemainMin, length_sort]; omega
  rw [hcd]; dsimp only
  rw [columnRMatrixFinset_of_ge hge, nyRemainMax_nyRemainMin A.card A B rfl hle]
  exact Prod.ext (union_sdiff_cancel_right (disjoint_nyRemainMin A B))
    (sdiff_union_of_subset (nyRemainMin_subset _ _))

private theorem subset_range_sup_lt {s : Finset ℕ} {m : ℕ} (h : s.sup id < m) : s ⊆ range m :=
  fun _ hx ↦ mem_range.mpr (lt_of_le_of_lt (le_sup (f := id) hx) h)

/-- Involutivity of `columnRMatrixFinset`. -/
@[simp, grind =]
theorem columnRMatrixFinset_involutive (A B : Finset ℕ) :
    columnRMatrixFinset (columnRMatrixFinset A B).1 (columnRMatrixFinset A B).2 = (A, B) := by
  by_cases hle : A.card ≤ B.card
  · exact columnRMatrixFinset_involutive_le hle
  let m := max (A.sup id) (B.sup id) + 1
  have hA : A ⊆ range m := subset_range_sup_lt (by omega)
  have hB : B ⊆ range m := subset_range_sup_lt (by omega)
  have hC := (columnRMatrixFinset_fst_subset A B).trans (union_subset hA hB)
  have hD := (columnRMatrixFinset_snd_subset A B).trans (union_subset hA hB)
  have hinv := columnRMatrixFinset_involutive_le (A := revFinset m B) (B := revFinset m A)
    (by rw [card_revFinset hB, card_revFinset hA]; omega)
  rw [columnRMatrixFinset_rev hA hB] at hinv
  dsimp only at hinv
  rw [columnRMatrixFinset_rev hC hD] at hinv
  have h1 := congrArg (fun p ↦ (revFinset m p.2, revFinset m p.1)) hinv
  dsimp only at h1
  rwa [revFinset_revFinset ((columnRMatrixFinset_fst_subset _ _).trans (union_subset hC hD)),
    revFinset_revFinset ((columnRMatrixFinset_snd_subset _ _).trans (union_subset hC hD)),
    revFinset_revFinset hA, revFinset_revFinset hB] at h1

/-! ### 2. Watanabe's specialized R-matrix identities on `Finset ℕ` -/

/-- Subset swap identity: if `A ⊆ B`, then `columnRMatrixFinset` swaps `(A, B)` and `(B, A)`. -/
theorem columnRMatrixFinset_eq_swap_of_subset {A B : Finset ℕ} (hAB : A ⊆ B) :
    columnRMatrixFinset A B = (B, A) ∧ columnRMatrixFinset B A = (A, B) := by
  have h1 : columnRMatrixFinset A B = (B, A) := by
    simp only [columnRMatrixFinset_def, card_le_card hAB, ↓reduceIte]
    rw [nyRemainMin_of_sub (A.sort_nodup _) (by simpa [sort_toFinset] using hAB)]
    simp [sort_toFinset, union_sdiff_of_subset hAB, Finset.sdiff_sdiff_eq_self hAB]
  have h2 := columnRMatrixFinset_involutive A B
  rw [h1] at h2
  exact ⟨h1, h2⟩

private theorem nyRemainMax_erase_single {a b : Finset ℕ} {s : ℕ} (hsb : s ∈ b)
    (hsub : b.erase s ⊆ a) :
    nyRemainMax (b.sort (· ≤ ·)) a =
      (a \ b.erase s).erase (nyPickMaxVal s (a \ b.erase s)) := by
  rw [nyRemainMax_perm ((sort_perm_cons_erase hsb).trans (List.perm_append_singleton _ _).symm),
    nyRemainMax_def, List.foldl_append, ← nyRemainMax_def, ← nyRemainMax_def]
  rw [nyRemainMax_of_sub ((b.erase s).sort_nodup _) (by simpa [sort_toFinset] using hsub)]
  simp [sort_toFinset, nyPickMax_def]

/-- Complement-prefix identity on `Finset ℕ`. -/
theorem columnRMatrixFinset_complement_prefix {m t : ℕ} (ht : 0 < t) (htm : t < m) :
    columnRMatrixFinset ((range m).erase (t - 1)) (range t) =
      (insert (m - 1) (range (t - 1)), (range m).erase (m - 1)) := by
  have hc : (range t).card ≤ ((range m).erase (t - 1)).card := by
    rw [card_erase_of_mem (mem_range.mpr (by omega)), card_range, card_range]; omega
  have hsub : (range t).erase (t - 1) ⊆ (range m).erase (t - 1) := fun _ hx ↦ by
    rw [mem_erase, mem_range] at hx
    exact mem_erase.mpr ⟨hx.1, mem_range.mpr (by omega)⟩
  have hpick : nyPickMaxVal (t - 1) ((range m).erase (t - 1) \ (range t).erase (t - 1)) = m - 1 :=
    nyPickMaxVal_gt (mem_sdiff.mpr ⟨mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩, fun h ↦ by
      have := (mem_erase.mp h).2; rw [mem_range] at this; omega⟩)
      (fun u hu ↦ by simp only [mem_sdiff, mem_erase, mem_range] at hu; omega)
      (fun u hu ↦ by simp only [mem_sdiff, mem_erase, mem_range] at hu; omega)
  rw [columnRMatrixFinset_of_ge hc, nyRemainMax_erase_single (mem_range.mpr (by omega)) hsub, hpick]
  refine Prod.ext ?_ ?_ <;> ext y <;> simp [mem_sdiff] <;> omega

/-- Complement-max identity on `Finset ℕ`. -/
theorem columnRMatrixFinset_complement_max {m : ℕ} (hm : 1 ≤ m) :
    columnRMatrixFinset {m - 1} ((range m).erase (m - 1)) = ((range m).erase 0, {0}) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp
  have h := columnRMatrixFinset_involutive ((range m).erase 0) (range 1)
  rw [columnRMatrixFinset_complement_prefix (t := 1) Nat.one_pos hm2] at h
  simpa using h

/-- Camel identity (forward direction) on `Finset ℕ`. -/
theorem columnRMatrixFinset_camel {m r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsm : s < m)
    {A : Finset ℕ} (hA : ∀ x ∈ A, x + 1 < r) :
    columnRMatrixFinset ((range m).erase s) (A ∪ Icc r s) =
      (A ∪ Icc (r - 1) (s - 1), (range m).erase (r - 1)) := by
  have hR : A ∪ Icc r s ⊆ (range m).erase (r - 1) := union_subset
    (fun x hx ↦ have := hA x hx; mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩)
    (fun x hx ↦ have := mem_Icc.mp hx; mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩)
  have hc : (A ∪ Icc r s).card ≤ ((range m).erase s).card := by
    have := card_le_card hR
    rw [card_erase_of_mem (mem_range.mpr (by omega)), card_range] at this
    rw [card_erase_of_mem (mem_range.mpr hsm), card_range]
    exact this
  have hpick : nyPickMaxVal s ((range m).erase s \ (A ∪ Icc r s).erase s) = r - 1 :=
    nyPickMaxVal_le (mem_sdiff.mpr ⟨mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩, fun h ↦
      (mem_union.mp (erase_subset _ _ h)).elim (fun hx ↦ by have := hA _ hx; omega)
        (fun hx ↦ by have := mem_Icc.mp hx; omega)⟩) (by omega) fun u hu hus ↦ by
      simp only [mem_sdiff, mem_erase, mem_range, mem_union, mem_Icc] at hu
      by_contra! hgt
      exact hu.2 ⟨hu.1.1, Or.inr ⟨by omega, hus⟩⟩
  rw [columnRMatrixFinset_of_ge hc, nyRemainMax_erase_single (mem_union_right _ (mem_Icc.mpr
    ⟨hrs, le_rfl⟩)) (fun _ hx ↦ mem_erase.mpr ⟨(mem_erase.mp hx).1, erase_subset _ _ (hR
    (erase_subset _ _ hx))⟩), hpick]
  refine Prod.ext ?_ ?_ <;> ext x <;>
    (simp only [mem_sdiff, mem_union, mem_erase, mem_range, mem_Icc]
     by_cases hxa : x ∈ A <;> [have := hA x hxa; skip] <;> simp [hxa] <;> omega)

/-- Camel identity (inverse direction) on `Finset ℕ`. -/
theorem columnRMatrixFinset_camel_inv {m r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsm : s < m)
    {A : Finset ℕ} (hA : ∀ x ∈ A, x + 1 < r) :
    columnRMatrixFinset (A ∪ Icc (r - 1) (s - 1)) ((range m).erase (r - 1)) =
      ((range m).erase s, A ∪ Icc r s) := by
  have h := columnRMatrixFinset_involutive ((range m).erase s) (A ∪ Icc r s)
  rwa [columnRMatrixFinset_camel hr hrs hsm hA] at h

/-! ### 3. Lifted `columnRMatrix`, `columnRMatrixEquiv`, and witness at `m = 4` -/

/-- The Nakayashiki–Yamada combinatorial $R$-matrix on pairs of single-column bounded tableaux. -/
def columnRMatrix {m k l : ℕ} (p : BoundedSSYT m (vertical k) × BoundedSSYT m (vertical l)) :
    BoundedSSYT m (vertical l) × BoundedSSYT m (vertical k) :=
  let r := columnRMatrixFinset (toColFinset p.1) (toColFinset p.2)
  let hsub := subset_range_columnRMatrixFinset (toColFinset_subset_range p.1)
    (toColFinset_subset_range p.2)
  (ofColFinset r.1 hsub.1 ((columnRMatrixFinset_fst_card _ _).trans (card_toColFinset p.2)),
    ofColFinset r.2 hsub.2 ((columnRMatrixFinset_snd_card _ _).trans (card_toColFinset p.1)))

@[simp, grind =]
theorem toColFinset_columnRMatrix_fst {m k l : ℕ}
    (p : BoundedSSYT m (vertical k) × BoundedSSYT m (vertical l)) :
    toColFinset (columnRMatrix p).1 =
      (columnRMatrixFinset (toColFinset p.1) (toColFinset p.2)).1 := by
  rw [columnRMatrix, toColFinset_ofColFinset]

@[simp, grind =]
theorem toColFinset_columnRMatrix_snd {m k l : ℕ}
    (p : BoundedSSYT m (vertical k) × BoundedSSYT m (vertical l)) :
    toColFinset (columnRMatrix p).2 =
      (columnRMatrixFinset (toColFinset p.1) (toColFinset p.2)).2 := by
  rw [columnRMatrix, toColFinset_ofColFinset]

/-- Involutivity of `columnRMatrix`. -/
@[simp, grind =]
theorem columnRMatrix_involutive {m k l : ℕ}
    (p : BoundedSSYT m (vertical k) × BoundedSSYT m (vertical l)) :
    columnRMatrix (columnRMatrix p) = p := by
  ext1 <;> apply toColFinset_injective <;> simp

/-- The combinatorial $R$-matrix as an equivalence between pairs of single-column tableaux. -/
def columnRMatrixEquiv (m k l : ℕ) :
    BoundedSSYT m (vertical k) × BoundedSSYT m (vertical l) ≃
      BoundedSSYT m (vertical l) × BoundedSSYT m (vertical k) where
  toFun := columnRMatrix
  invFun := columnRMatrix
  left_inv := columnRMatrix_involutive
  right_inv := columnRMatrix_involutive

@[simp, grind =]
theorem columnRMatrixEquiv_apply (m k l : ℕ)
    (p : BoundedSSYT m (vertical k) × BoundedSSYT m (vertical l)) :
    columnRMatrixEquiv m k l p = columnRMatrix p := by rfl

@[simp, grind =]
theorem columnRMatrixEquiv_symm_apply (m k l : ℕ)
    (q : BoundedSSYT m (vertical l) × BoundedSSYT m (vertical k)) :
    (columnRMatrixEquiv m k l).symm q = columnRMatrix q := by rfl

@[simp, grind =]
theorem columnRMatrix_self {m k : ℕ} (T : BoundedSSYT m (vertical k)) :
    columnRMatrix (T, T) = (T, T) := by
  ext1 <;> apply toColFinset_injective <;> simp

/-- Subset swap identity for `columnRMatrix`. -/
theorem columnRMatrix_eq_swap_of_subset {m k l : ℕ} {T₁ : BoundedSSYT m (vertical k)}
    {T₂ : BoundedSSYT m (vertical l)} (h : toColFinset T₁ ⊆ toColFinset T₂) :
    columnRMatrix (T₁, T₂) = (T₂, T₁) ∧ columnRMatrix (T₂, T₁) = (T₁, T₂) := by
  have hs := columnRMatrixFinset_eq_swap_of_subset h
  constructor <;> ext1 <;> apply toColFinset_injective <;> simp [hs.1, hs.2]

/-- Complement-max identity for `columnRMatrix`. -/
theorem columnRMatrix_complement_max {m : ℕ} (hm : 1 ≤ m) :
    columnRMatrix (ofColFinset {m - 1} (by simp [singleton_subset_iff]; omega) (card_singleton _),
      colComplement (m - 1) (by omega)) =
      (colComplement 0 hm,
        ofColFinset {0} (by simp [singleton_subset_iff]; omega) (card_singleton _)) := by
  ext1 <;> apply toColFinset_injective <;> simp [columnRMatrixFinset_complement_max hm]

/-- Complement-prefix identity for `columnRMatrix`. -/
theorem columnRMatrix_complement_prefix {m t : ℕ} (ht : 0 < t) (htm : t < m) :
    columnRMatrix (colComplement (t - 1) (by omega),
      ofColFinset (range t) (range_mono htm.le) (card_range t)) =
      (ofColFinset (insert (m - 1) (range (t - 1)))
        (insert_subset (mem_range.mpr (by omega)) (range_mono (by omega)))
        (by rw [card_insert_of_notMem (by simp; omega), card_range]; omega),
        colComplement (m - 1) (by omega)) := by
  ext1 <;> apply toColFinset_injective <;> simp [columnRMatrixFinset_complement_prefix ht htm]

/-- Shifting a disjoint suffix interval `Icc r s` down by `1` preserves cardinality. -/
theorem card_union_Icc_eq {r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) {A : Finset ℕ}
    (hA : ∀ x ∈ A, x + 1 < r) : (A ∪ Icc (r - 1) (s - 1)).card = (A ∪ Icc r s).card := by
  have hd : ∀ u v, r - 1 ≤ u → Disjoint A (Icc u v) := fun _ _ _ ↦ disjoint_left.mpr
    fun x hx hI ↦ by have := hA x hx; have := mem_Icc.mp hI; omega
  rw [card_union_of_disjoint (hd _ _ le_rfl), card_union_of_disjoint (hd _ _ (by omega)),
    Nat.card_Icc, Nat.card_Icc]; omega

/-- Camel identity (forward direction) for `columnRMatrix`. -/
theorem columnRMatrix_camel {m r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsm : s < m)
    {A : Finset ℕ} (hA : ∀ x ∈ A, x + 1 < r) :
    columnRMatrix (colComplement s hsm, ofColFinset (A ∪ Icc r s)
      (union_subset (fun x hx ↦ mem_range.mpr (by have := hA x hx; omega))
        fun _ h ↦ mem_range.mpr (by have := mem_Icc.mp h; omega)) rfl) =
      (ofColFinset (A ∪ Icc (r - 1) (s - 1))
        (union_subset (fun x hx ↦ mem_range.mpr (by have := hA x hx; omega))
          fun _ h ↦ mem_range.mpr (by have := mem_Icc.mp h; omega)) (card_union_Icc_eq hr hrs hA),
        colComplement (r - 1) (by omega)) := by
  ext1 <;> apply toColFinset_injective <;> simp [columnRMatrixFinset_camel hr hrs hsm hA]

/-- Camel identity (inverse direction) for `columnRMatrix`. -/
theorem columnRMatrix_camel_inv {m r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsm : s < m)
    {A : Finset ℕ} (hA : ∀ x ∈ A, x + 1 < r) :
    columnRMatrix (ofColFinset (A ∪ Icc (r - 1) (s - 1))
      (union_subset (fun x hx ↦ mem_range.mpr (by have := hA x hx; omega))
        fun _ h ↦ mem_range.mpr (by have := mem_Icc.mp h; omega)) rfl,
      colComplement (r - 1) (by omega)) =
      (colComplement s hsm, ofColFinset (A ∪ Icc r s)
        (union_subset (fun x hx ↦ mem_range.mpr (by have := hA x hx; omega))
          fun _ h ↦ mem_range.mpr (by have := mem_Icc.mp h; omega))
        (card_union_Icc_eq hr hrs hA).symm) := by
  ext1 <;> apply toColFinset_injective <;> simp [columnRMatrixFinset_camel_inv hr hrs hsm hA]

/-- Witness left input `{2}` (1-based `[3]`) at `m = 4`. -/
def witnessColA : BoundedSSYT 4 (vertical 1) := ofColFinset {2} (by decide) (by decide)

/-- Witness right input `{0, 1}` (1-based `[1, 2]`) at `m = 4`. -/
def witnessColB : BoundedSSYT 4 (vertical 2) := ofColFinset {0, 1} (by decide) (by decide)

/-- Witness left output `{1, 2}` (1-based `[2, 3]`) at `m = 4`. -/
def witnessColC : BoundedSSYT 4 (vertical 2) := ofColFinset {1, 2} (by decide) (by decide)

/-- Witness right output `{0}` (1-based `[1]`) at `m = 4`. -/
def witnessColD : BoundedSSYT 4 (vertical 1) := ofColFinset {0} (by decide) (by decide)

/-- Concrete non-swapping action of `columnRMatrix` at `m = 4`: `({2}, {0, 1}) ↦ ({1, 2}, {0})`. -/
theorem columnRMatrix_witness :
    columnRMatrix (witnessColA, witnessColB) = (witnessColC, witnessColD) := by
  have hc : ({2} : Finset ℕ).card ≤ ({0, 1} : Finset ℕ).card := by decide
  have hfin : columnRMatrixFinset ({2} : Finset ℕ) {0, 1} = ({1, 2}, {0}) := by
    simp only [columnRMatrixFinset_def, hc, ↓reduceIte, sort_singleton, nyRemainMin_cons,
      nyRemainMin_nil, nyPickMin_def]
    rw [nyPickMinVal_lt (by decide : 0 ∈ ({0, 1} : Finset ℕ)) (by decide) (by decide)]
    refine Prod.ext ?_ ?_ <;> decide
  ext1 <;> apply toColFinset_injective <;>
    simp [witnessColA, witnessColB, witnessColC, witnessColD, hfin]

/-- Inverse concrete action of `columnRMatrix` at `m = 4`. -/
theorem columnRMatrix_witness_inv :
    columnRMatrix (witnessColC, witnessColD) = (witnessColA, witnessColB) := by
  rw [← columnRMatrix_witness, columnRMatrix_involutive]

/-- The witness columns `witnessColA` and `witnessColD` are distinct (confirming non-swap). -/
theorem witnessColA_ne_witnessColD : witnessColA ≠ witnessColD := fun h ↦ by
  have hs := congrArg toColFinset h
  simp only [witnessColA, witnessColD, toColFinset_ofColFinset] at hs
  exact absurd (hs ▸ (by decide : (2 : ℕ) ∈ ({2} : Finset ℕ))) (by decide)

end Papers.arxiv_2606_24840
