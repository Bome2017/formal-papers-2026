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

public import PaperLib.Combinatorics.Young.SymplecticColumnReduction

/-!
# Finset Encoding of Single-Column Tableaux and Greedy Cyclic Pairing

This module provides the 0-based finite-set bridge `toColFinset` / `ofColFinset` / `colComplement`
for single-column bounded semistandard Young tableaux `TauCeti.BoundedSSYT m (vertical k)`,
together with the Nakayashiki–Yamada greedy cyclic pairing operations `nyPickMin`, `nyRemainMin`,
`nyPickMax`, `nyRemainMax` and their order-reversal duality under `revFinset`, all under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2606_24840

open Finset
open TauCeti (BoundedSSYT)
open YoungDiagram (vertical)

/-! ### 1. Finset encoding of single-column `BoundedSSYT` -/

private theorem eq_of_pairwise_lt_mem_iff {xs ys : List ℕ} (hx : xs.Pairwise (· < ·))
    (hy : ys.Pairwise (· < ·)) (hmem : ∀ z, z ∈ xs ↔ z ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact absurd ((hmem y).mpr List.mem_cons_self) (by simp)
  | cons x xs ih =>
    cases ys with
    | nil => exact absurd ((hmem x).mp List.mem_cons_self) (by simp)
    | cons y ys =>
      rcases List.pairwise_cons.mp hx with ⟨hxl, hxs⟩
      rcases List.pairwise_cons.mp hy with ⟨hyl, hys⟩
      have hxy : x = y := by
        rcases List.mem_cons.mp ((hmem x).mp List.mem_cons_self) with rfl | h1
        · rfl
        · rcases List.mem_cons.mp ((hmem y).mpr List.mem_cons_self) with rfl | h2
          · rfl
          · exact absurd ((hxl y h2).trans (hyl x h1)) (lt_irrefl x)
      subst hxy
      congr 1
      refine ih hxs hys fun z ↦ ?_
      have hz := hmem z
      simp only [List.mem_cons] at hz
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases hz.mp (Or.inr h) with rfl | h'
        · exact absurd (hxl z h) (lt_irrefl z)
        · exact h'
      · rcases hz.mpr (Or.inr h) with rfl | h'
        · exact absurd (hyl z h) (lt_irrefl z)
        · exact h'

/-- 0-based entry finset of a single-column bounded semistandard Young tableau. -/
def toColFinset {m k : ℕ} (T : BoundedSSYT m (vertical k)) : Finset ℕ :=
  (Finset.univ : Finset (Fin k)).image fun i : Fin k ↦ T.1 i.1 0

/-- Definitional formula for `toColFinset`. -/
theorem toColFinset_def {m k : ℕ} (T : BoundedSSYT m (vertical k)) :
    toColFinset T = (Finset.univ : Finset (Fin k)).image fun i : Fin k ↦ T.1 i.1 0 := by rfl

/-- Membership criterion for `toColFinset T`. -/
@[simp, grind =]
theorem mem_toColFinset {m k : ℕ} (T : BoundedSSYT m (vertical k)) {x : ℕ} :
    x ∈ toColFinset T ↔ ∃ i < k, T.1 i 0 = x := by
  simp only [toColFinset_def, mem_image, mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, i.isLt, hi⟩, fun ⟨i, hi, heq⟩ ↦ ⟨⟨i, hi⟩, heq⟩⟩

/-- All entries of `toColFinset T` lie in `Finset.range m`. -/
theorem toColFinset_subset_range {m k : ℕ} (T : BoundedSSYT m (vertical k)) :
    toColFinset T ⊆ range m := fun _ hx ↦ by
  obtain ⟨i, hi, rfl⟩ := (mem_toColFinset T).mp hx
  exact mem_range.mpr (T.entry_lt (YoungDiagram.mem_vertical.mpr ⟨hi, rfl⟩))

/-- The cardinality of `toColFinset T` equals the column height `k`. -/
@[simp, grind =]
theorem card_toColFinset {m k : ℕ} (T : BoundedSSYT m (vertical k)) :
    (toColFinset T).card = k := by
  rw [toColFinset_def, card_image_of_injective, card_univ, Fintype.card_fin]
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · exact (ne_of_lt (T.1.col_strict hlt (YoungDiagram.mem_vertical.mpr ⟨j.isLt, rfl⟩))) hij
  · exact (ne_of_gt (T.1.col_strict hlt (YoungDiagram.mem_vertical.mpr ⟨i.isLt, rfl⟩))) hij

/-- Sorting `toColFinset T` in ascending order recovers the column entries `List.ofFn`. -/
theorem sort_toColFinset {m k : ℕ} (T : BoundedSSYT m (vertical k)) :
    (toColFinset T).sort (· ≤ ·) = List.ofFn fun i : Fin k ↦ T.1 i.1 0 := by
  have h1 : ((toColFinset T).sort (· ≤ ·)).Pairwise (· < ·) :=
    ((pairwise_sort _ _).and (sort_nodup _ _)).imp fun h ↦ lt_of_le_of_ne h.1 h.2
  have h2 : (List.ofFn fun i : Fin k ↦ T.1 i.1 0).Pairwise (· < ·) :=
    List.pairwise_ofFn.mpr fun i j hij ↦
      T.1.col_strict (Fin.lt_def.mp hij) (YoungDiagram.mem_vertical.mpr ⟨j.isLt, rfl⟩)
  refine eq_of_pairwise_lt_mem_iff h1 h2 fun z ↦ ?_
  rw [mem_sort, mem_toColFinset, List.mem_ofFn]
  exact ⟨fun ⟨i, hi, he⟩ ↦ ⟨⟨i, hi⟩, he⟩, fun ⟨i, he⟩ ↦ ⟨i.1, i.isLt, he⟩⟩

/-- `toColFinset` is injective on `BoundedSSYT m (vertical k)`. -/
theorem toColFinset_injective {m k : ℕ} :
    Function.Injective (toColFinset (m := m) (k := k)) := by
  intro T₁ T₂ h
  have hsort :
      (List.ofFn fun i : Fin k ↦ T₁.1 i.1 0) = List.ofFn fun i : Fin k ↦ T₂.1 i.1 0 := by
    rw [← sort_toColFinset T₁, ← sort_toColFinset T₂, h]
  refine Subtype.ext (_root_.SemistandardYoungTableau.ext fun i j ↦ ?_)
  by_cases hij : (i, j) ∈ vertical k
  · obtain ⟨hi, rfl⟩ := YoungDiagram.mem_vertical.mp hij
    have hg := congrArg (fun l : List ℕ ↦ l[i]?) hsort
    simpa [hi] using hg
  · rw [T₁.1.zeros hij, T₂.1.zeros hij]

/-- Construct a single-column `BoundedSSYT m (vertical k)` from a `k`-element subset of
`Finset.range m`. -/
def ofColFinset {m k : ℕ} (s : Finset ℕ) (hs : s ⊆ range m) (hc : s.card = k) :
    BoundedSSYT m (vertical k) where
  val :=
    { entry := fun i j ↦
        if h : (i, j) ∈ vertical k then
          (s.sort (· ≤ ·))[i]'(by rw [length_sort, hc]; exact (YoungDiagram.mem_vertical.mp h).1)
        else 0
      row_weak' := fun {i j₁ j₂} hj h₂ ↦ by
        exfalso; have := (YoungDiagram.mem_vertical.mp h₂).2; omega
      col_strict' := fun {i₁ i₂ j} hi h₂ ↦ by
        have h₂' := YoungDiagram.mem_vertical.mp h₂
        have h₁ : (i₁, j) ∈ vertical k := YoungDiagram.mem_vertical.mpr ⟨hi.trans h₂'.1, h₂'.2⟩
        simp only [h₁, h₂, ↓reduceDIte]
        have hpw : (s.sort (· ≤ ·)).Pairwise (· < ·) :=
          ((s.pairwise_sort (· ≤ ·)).and (s.sort_nodup (· ≤ ·))).imp fun h ↦
            lt_of_le_of_ne h.1 h.2
        exact (List.pairwise_iff_getElem.mp hpw) i₁ i₂
          (by rw [length_sort, hc]; exact hi.trans h₂'.1)
          (by rw [length_sort, hc]; exact h₂'.1) hi
      zeros' := fun {i j} h ↦ by simp only [h, ↓reduceDIte] }
  property := fun i j h ↦ by
    change (if hmem : (i, j) ∈ vertical k then
      (s.sort (· ≤ ·))[i]'(by rw [length_sort, hc]; exact (YoungDiagram.mem_vertical.mp hmem).1)
      else 0) < m
    simp only [h, ↓reduceDIte]
    exact mem_range.mp (hs ((mem_sort (· ≤ ·)).mp (List.getElem_mem _)))

/-- Reading the 0-based finset of `ofColFinset s hs hc` recovers `s`. -/
@[simp, grind =]
theorem toColFinset_ofColFinset {m k : ℕ} (s : Finset ℕ) (hs : s ⊆ range m) (hc : s.card = k) :
    toColFinset (ofColFinset s hs hc) = s := by
  ext x
  rw [mem_toColFinset]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hmem : (i, 0) ∈ vertical k := YoungDiagram.mem_vertical.mpr ⟨hi, rfl⟩
    change (if h : (i, 0) ∈ vertical k then
      (s.sort (· ≤ ·))[i]'(by rw [length_sort, hc]; exact (YoungDiagram.mem_vertical.mp h).1)
      else 0) ∈ s
    simp only [hmem, ↓reduceDIte]
    exact (mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  · intro hx
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem ((mem_sort (· ≤ ·)).mpr hx)
    have hik : i < k := by rwa [length_sort, hc] at hi
    refine ⟨i, hik, ?_⟩
    have hmem : (i, 0) ∈ vertical k := YoungDiagram.mem_vertical.mpr ⟨hik, rfl⟩
    change (if h : (i, 0) ∈ vertical k then
      (s.sort (· ≤ ·))[i]'(by rw [length_sort, hc]; exact (YoungDiagram.mem_vertical.mp h).1)
      else 0) = x
    simp only [hmem, ↓reduceDIte, heq]

/-- Reconstructing from `toColFinset T` recovers `T`. -/
@[simp, grind =]
theorem ofColFinset_toColFinset {m k : ℕ} (T : BoundedSSYT m (vertical k)) :
    ofColFinset (toColFinset T) (toColFinset_subset_range T) (card_toColFinset T) = T :=
  toColFinset_injective (toColFinset_ofColFinset _ _ _)

/-- The `(m - 1)`-row single-column tableau omitting a single letter `x < m`. -/
def colComplement {m : ℕ} (x : ℕ) (hx : x < m) : BoundedSSYT m (vertical (m - 1)) :=
  ofColFinset ((range m).erase x) (erase_subset _ _)
    (by rw [card_erase_of_mem (mem_range.mpr hx), card_range])

/-- Entry finset of `colComplement x hx`. -/
@[simp, grind =]
theorem toColFinset_colComplement {m : ℕ} (x : ℕ) (hx : x < m) :
    toColFinset (colComplement x hx) = (range m).erase x := by
  rw [colComplement, toColFinset_ofColFinset]

/-- Cast a single-column bounded tableau across a height equality. -/
def castCol {m a b : ℕ} (h : a = b) (T : BoundedSSYT m (vertical a)) :
    BoundedSSYT m (vertical b) := h ▸ T

/-- `castCol` preserves `toColFinset`. -/
@[simp, grind =]
theorem toColFinset_castCol {m a b : ℕ} (h : a = b) (T : BoundedSSYT m (vertical a)) :
    toColFinset (castCol h T) = toColFinset T := by subst h; rfl

/-- `castCol` along `rfl` is the identity. -/
@[simp]
theorem castCol_rfl {m a : ℕ} (T : BoundedSSYT m (vertical a)) : castCol rfl T = T := by rfl

/-- Composition of `castCol` cancels inverse casts. -/
@[simp]
theorem castCol_castCol {m a b c : ℕ} (h₁ : a = b) (h₂ : b = c)
    (T : BoundedSSYT m (vertical a)) :
    castCol h₂ (castCol h₁ T) = castCol (h₁.trans h₂) T := by subst h₁ h₂; rfl

/-- Bridge between 1-based `T.colList` and 0-based `toColFinset T`. -/
theorem colList_eq_map_sort_toColFinset {n k : ℕ} (T : BoundedSSYT (2 * n) (vertical k)) :
    T.colList = ((toColFinset T).sort (· ≤ ·)).map (· + 1) := by
  rw [TauCeti.BoundedSSYT.colList_def, sort_toColFinset, List.map_ofFn]
  rfl

/-- Membership bridge between `toColFinset T` and `T.colList`. -/
theorem mem_toColFinset_iff_mem_colList {n k : ℕ} (T : BoundedSSYT (2 * n) (vertical k))
    {x : ℕ} : x ∈ toColFinset T ↔ x + 1 ∈ T.colList := by
  rw [colList_eq_map_sort_toColFinset, List.mem_map]
  constructor
  · intro hx; exact ⟨x, (mem_sort (· ≤ ·)).mpr hx, rfl⟩
  · rintro ⟨y, hy, heq⟩
    have hxy : y = x := by omega
    subst hxy
    exact (mem_sort (· ≤ ·)).mp hy

/-! ### 2. Greedy cyclic pairing and order-reversal duality -/

/-- Cyclically picks the smallest element of `pool` at least `x`, wrapping to `pool.min'`, or `0`
if `pool` is empty. -/
def nyPickMinVal (x : ℕ) (pool : Finset ℕ) : ℕ :=
  if h1 : (pool.filter (x ≤ ·)).Nonempty then (pool.filter (x ≤ ·)).min' h1
  else if h2 : pool.Nonempty then pool.min' h2 else 0

/-- Removes `nyPickMinVal x pool` from `pool`. -/
def nyPickMin (x : ℕ) (pool : Finset ℕ) : Finset ℕ :=
  pool.erase (nyPickMinVal x pool)

/-- Definitional formula for `nyPickMin`. -/
theorem nyPickMin_def (x : ℕ) (pool : Finset ℕ) :
    nyPickMin x pool = pool.erase (nyPickMinVal x pool) := by rfl

/-- Iterates `nyPickMin` along `xs`, returning the unpaired remainder of `pool`. -/
def nyRemainMin (xs : List ℕ) (p : Finset ℕ) : Finset ℕ :=
  xs.foldl (fun q x ↦ nyPickMin x q) p

/-- Definitional formula for `nyRemainMin`. -/
theorem nyRemainMin_def (xs : List ℕ) (p : Finset ℕ) :
    nyRemainMin xs p = xs.foldl (fun q x ↦ nyPickMin x q) p := by rfl

@[simp, grind =]
theorem nyRemainMin_nil (p : Finset ℕ) : nyRemainMin [] p = p := by rfl

@[simp, grind =]
theorem nyRemainMin_cons (x : ℕ) (xs : List ℕ) (p : Finset ℕ) :
    nyRemainMin (x :: xs) p = nyRemainMin xs (nyPickMin x p) := by rfl

/-- Cyclically picks the largest element of `pool` at most `y`, wrapping to `pool.max'`, or `0` if
`pool` is empty. -/
def nyPickMaxVal (y : ℕ) (pool : Finset ℕ) : ℕ :=
  if h1 : (pool.filter (· ≤ y)).Nonempty then (pool.filter (· ≤ y)).max' h1
  else if h2 : pool.Nonempty then pool.max' h2 else 0

/-- Removes `nyPickMaxVal y pool` from `pool`. -/
def nyPickMax (y : ℕ) (pool : Finset ℕ) : Finset ℕ :=
  pool.erase (nyPickMaxVal y pool)

/-- Definitional formula for `nyPickMax`. -/
theorem nyPickMax_def (y : ℕ) (pool : Finset ℕ) :
    nyPickMax y pool = pool.erase (nyPickMaxVal y pool) := by rfl

/-- Iterates `nyPickMax` along `ys`, returning the unpaired remainder of `pool`. -/
def nyRemainMax (ys : List ℕ) (p : Finset ℕ) : Finset ℕ :=
  ys.foldl (fun q y ↦ nyPickMax y q) p

/-- Definitional formula for `nyRemainMax`. -/
theorem nyRemainMax_def (ys : List ℕ) (p : Finset ℕ) :
    nyRemainMax ys p = ys.foldl (fun q y ↦ nyPickMax y q) p := by rfl

@[simp, grind =]
theorem nyRemainMax_nil (p : Finset ℕ) : nyRemainMax [] p = p := by rfl

@[simp, grind =]
theorem nyRemainMax_cons (y : ℕ) (ys : List ℕ) (p : Finset ℕ) :
    nyRemainMax (y :: ys) p = nyRemainMax ys (nyPickMax y p) := by rfl

private theorem foldl_erase_sub (k : ℕ → Finset ℕ → ℕ) : ∀ (xs : List ℕ) (p : Finset ℕ),
    xs.foldl (fun q x ↦ q.erase (k x q)) p ⊆ p
  | [], _ => Subset.rfl
  | _ :: xs, _ => (foldl_erase_sub k xs _).trans (erase_subset _ _)

private theorem foldl_erase_card (k : ℕ → Finset ℕ → ℕ)
    (hm : ∀ x {q : Finset ℕ}, q.Nonempty → k x q ∈ q) :
    ∀ (xs : List ℕ) (p : Finset ℕ),
      (xs.foldl (fun q x ↦ q.erase (k x q)) p).card = p.card - xs.length
  | [], _ => by simp
  | x :: xs, p => by
    rw [List.foldl_cons, foldl_erase_card k hm]
    rcases p.eq_empty_or_nonempty with rfl | hp
    · simp
    · rw [card_erase_of_mem (hm x hp), List.length_cons]; omega

private theorem foldl_erase_not_mem (k : ℕ → Finset ℕ → ℕ)
    (hf : ∀ x (q : Finset ℕ), x ∈ q → k x q = x) :
    ∀ {x : ℕ} {xs : List ℕ} {p : Finset ℕ},
      x ∈ xs → x ∉ xs.foldl (fun q y ↦ q.erase (k y q)) p
  | _, [], _, hx => by simp at hx
  | x, _ :: ys, p, hx => by
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hys
    · intro hm
      have hs := foldl_erase_sub k ys _ hm
      by_cases hp : x ∈ p
      · rw [hf x p hp] at hs; exact (mem_erase.mp hs).1 rfl
      · exact hp (erase_subset _ _ hs)
    · exact foldl_erase_not_mem k hf hys

private theorem foldl_erase_of_sub (k : ℕ → Finset ℕ → ℕ)
    (hf : ∀ x (q : Finset ℕ), x ∈ q → k x q = x) :
    ∀ {xs : List ℕ} {p : Finset ℕ},
      xs.Nodup → xs.toFinset ⊆ p → xs.foldl (fun q x ↦ q.erase (k x q)) p = p \ xs.toFinset
  | [], _, _, _ => by simp
  | x :: xs, p, hnd, hsub => by
    rcases List.nodup_cons.mp hnd with ⟨hxns, hnd'⟩
    have hx : x ∈ p := hsub (by simp)
    rw [List.foldl_cons, hf x p hx, foldl_erase_of_sub k hf hnd' fun y hy ↦ mem_erase.mpr
      ⟨fun h ↦ hxns (by rwa [← h, ← List.mem_toFinset]), hsub (by simp [hy])⟩]
    ext y; by_cases hyx : y = x <;> simp [hyx, hx]

private theorem foldl_erase_perm (k : ℕ → Finset ℕ → ℕ)
    (hc : ∀ x y (q : Finset ℕ),
      (q.erase (k y q)).erase (k x (q.erase (k y q))) =
        (q.erase (k x q)).erase (k y (q.erase (k x q))))
    {xs ys : List ℕ} (hp : xs.Perm ys) (p : Finset ℕ) :
    xs.foldl (fun q x ↦ q.erase (k x q)) p = ys.foldl (fun q x ↦ q.erase (k x q)) p := by
  induction hp generalizing p with
  | nil => rfl
  | cons _ _ ih => exact ih _
  | swap _ _ _ => simp only [List.foldl_cons, hc]
  | trans _ _ ih1 ih2 => exact (ih1 p).trans (ih2 p)

private theorem nyPickMinVal_mem (x : ℕ) {p : Finset ℕ} (hp : p.Nonempty) :
    nyPickMinVal x p ∈ p := by
  by_cases h1 : (p.filter (x ≤ ·)).Nonempty
  · simp only [nyPickMinVal, h1, ↓reduceDIte]
    exact filter_subset _ _ ((p.filter _).min'_mem h1)
  · simp only [nyPickMinVal, h1, hp, ↓reduceDIte]; exact p.min'_mem hp

/-- Characterization of `nyPickMinVal` when a pool element `y ≥ x` is minimal above `x`. -/
theorem nyPickMinVal_ge {x y : ℕ} {p : Finset ℕ} (hy : y ∈ p) (hxy : x ≤ y)
    (hm : ∀ u ∈ p, x ≤ u → y ≤ u) : nyPickMinVal x p = y := by
  have h1 : (p.filter (x ≤ ·)).Nonempty := ⟨y, mem_filter.mpr ⟨hy, hxy⟩⟩
  simp only [nyPickMinVal, h1, ↓reduceDIte]
  exact le_antisymm (min'_le _ _ (mem_filter.mpr ⟨hy, hxy⟩))
    (le_min' _ _ _ fun u hu ↦ hm u (mem_filter.mp hu).1 (mem_filter.mp hu).2)

/-- Characterization of `nyPickMinVal` when all pool elements are strictly below `x`. -/
theorem nyPickMinVal_lt {x y : ℕ} {p : Finset ℕ} (hy : y ∈ p) (hlt : ∀ u ∈ p, u < x)
    (hm : ∀ u ∈ p, y ≤ u) : nyPickMinVal x p = y := by
  have h1 : ¬ (p.filter (x ≤ ·)).Nonempty :=
    fun ⟨u, hu⟩ ↦ not_le_of_gt (hlt u (mem_filter.mp hu).1) (mem_filter.mp hu).2
  simp only [nyPickMinVal, h1, show p.Nonempty from ⟨y, hy⟩, ↓reduceDIte]
  exact le_antisymm (min'_le _ _ hy) (le_min' _ _ _ hm)

/-- `nyPickMinVal x p = x` whenever `x ∈ p`. -/
theorem nyPickMinVal_self {x : ℕ} {p : Finset ℕ} (hx : x ∈ p) :
    nyPickMinVal x p = x := nyPickMinVal_ge hx le_rfl fun _ _ h ↦ h

/-- Removing the element selected by `nyPickMin` yields a subset of `p`. -/
theorem nyPickMin_subset (x : ℕ) (p : Finset ℕ) : nyPickMin x p ⊆ p := erase_subset _ _

/-- Iterating `nyPickMin` along `xs` yields a subset of `p`. -/
theorem nyRemainMin_subset (xs : List ℕ) (p : Finset ℕ) : nyRemainMin xs p ⊆ p :=
  foldl_erase_sub nyPickMinVal xs p

/-- Cardinality of the unpaired remainder `nyRemainMin xs p`. -/
theorem card_nyRemainMin (xs : List ℕ) (p : Finset ℕ) :
    (nyRemainMin xs p).card = p.card - xs.length :=
  foldl_erase_card _ nyPickMinVal_mem xs p

/-- Elements of `a` never remain in `nyRemainMin (a.sort (· ≤ ·)) p`. -/
theorem disjoint_nyRemainMin (a p : Finset ℕ) :
    Disjoint a (nyRemainMin (a.sort (· ≤ ·)) p) :=
  disjoint_left.mpr fun _ hx ↦
    foldl_erase_not_mem nyPickMinVal (fun _ _ h ↦ nyPickMinVal_self h) ((mem_sort _).mpr hx)

/-- If every element of a duplicate-free list `xs` lies in `p`, `nyRemainMin xs p = p \ xs`. -/
theorem nyRemainMin_of_sub {xs : List ℕ} {p : Finset ℕ} (hnd : xs.Nodup) (hsub : xs.toFinset ⊆ p) :
    nyRemainMin xs p = p \ xs.toFinset :=
  foldl_erase_of_sub nyPickMinVal (fun _ _ h ↦ nyPickMinVal_self h) hnd hsub

private theorem nyPickMinVal_erase_ne {x y : ℕ} {p : Finset ℕ} (hp : p.Nonempty)
    (hne : nyPickMinVal x p ≠ y) : nyPickMinVal x (p.erase y) = nyPickMinVal x p := by
  by_cases h1 : (p.filter (x ≤ ·)).Nonempty
  · have hm := mem_filter.mp ((p.filter (x ≤ ·)).min'_mem h1)
    simp only [nyPickMinVal, h1, ↓reduceDIte] at hne ⊢
    exact nyPickMinVal_ge (mem_erase.mpr ⟨hne, hm.1⟩) hm.2 fun u hu hxu ↦
      min'_le _ _ (mem_filter.mpr ⟨erase_subset _ _ hu, hxu⟩)
  · simp only [nyPickMinVal, h1, hp, ↓reduceDIte] at hne ⊢
    exact nyPickMinVal_lt (mem_erase.mpr ⟨hne, p.min'_mem hp⟩) (fun u hu ↦ not_le.mp fun h ↦
      h1 ⟨u, mem_filter.mpr ⟨erase_subset _ _ hu, h⟩⟩)
      fun u hu ↦ p.min'_le _ (erase_subset _ _ hu)

private theorem nyPickMin_comm_le {x y : ℕ} (hxy : x ≤ y) (p : Finset ℕ) :
    nyPickMin x (nyPickMin y p) = nyPickMin y (nyPickMin x p) := by
  simp only [nyPickMin]
  rcases p.eq_empty_or_nonempty with rfl | hp
  · simp
  set s := nyPickMinVal x p
  set t := nyPickMinVal y p
  by_cases hst : s = t
  · rw [← hst]
    rcases (p.erase s).eq_empty_or_nonempty with he | he
    · simp [he]
    congr 1
    by_cases h1y : (p.filter (y ≤ ·)).Nonempty
    · have hys : y ≤ s := by
        rw [hst]; simp only [t, nyPickMinVal, h1y, ↓reduceDIte]
        exact (mem_filter.mp ((p.filter _).min'_mem h1y)).2
      have hflt : (p.erase s).filter (x ≤ ·) = (p.erase s).filter (y ≤ ·) := by
        ext u; simp only [mem_filter, mem_erase]
        refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h2⟩, hys.trans ?_⟩,
          fun ⟨h, hy⟩ ↦ ⟨h, hxy.trans hy⟩⟩
        have h1x : (p.filter (x ≤ ·)).Nonempty := ⟨u, mem_filter.mpr ⟨h2, h3⟩⟩
        simpa only [s, nyPickMinVal, h1x, ↓reduceDIte] using
          min'_le _ u (mem_filter.mpr ⟨h2, h3⟩)
      simp only [nyPickMinVal, hflt]
    · rw [nyPickMinVal_lt ((p.erase s).min'_mem he) (fun u hu ↦ not_le.mp fun h ↦
        h1y ⟨u, mem_filter.mpr ⟨erase_subset _ _ hu, h⟩⟩) fun _ hu ↦ min'_le _ _ hu]
      by_cases hfx : ((p.erase s).filter (x ≤ ·)).Nonempty
      · have h1x : (p.filter (x ≤ ·)).Nonempty := let ⟨u, hu⟩ := hfx
          ⟨u, mem_filter.mpr ⟨erase_subset _ _ (mem_filter.mp hu).1, (mem_filter.mp hu).2⟩⟩
        have hm : p.min' hp = s := by
          rw [hst]; simp only [t, nyPickMinVal, h1y, hp, ↓reduceDIte]
        have hx : x ≤ s := by
          simp only [s, nyPickMinVal, h1x, ↓reduceDIte]
          exact (mem_filter.mp ((p.filter _).min'_mem h1x)).2
        exact nyPickMinVal_ge ((p.erase s).min'_mem he) ((hx.trans_eq hm.symm).trans
          (p.min'_le _ (erase_subset _ _ ((p.erase s).min'_mem he))))
          fun _ hu _ ↦ min'_le _ _ hu
      · simp only [nyPickMinVal, hfx, he, ↓reduceDIte]
  · rw [nyPickMinVal_erase_ne hp (Ne.symm hst), nyPickMinVal_erase_ne hp hst, erase_right_comm]

/-- Pairwise commutation of `nyPickMin`. -/
theorem nyPickMin_comm (x y : ℕ) (pool : Finset ℕ) :
    nyPickMin x (nyPickMin y pool) = nyPickMin y (nyPickMin x pool) := by
  rcases le_total x y with h | h
  exacts [nyPickMin_comm_le h pool, (nyPickMin_comm_le h pool).symm]

/-- `nyRemainMin` is invariant under list permutations. -/
theorem nyRemainMin_perm {xs ys : List ℕ} (hp : xs.Perm ys) (pool : Finset ℕ) :
    nyRemainMin xs pool = nyRemainMin ys pool :=
  foldl_erase_perm _ nyPickMin_comm hp pool

/-- Order-reversal involution `x ↦ m - 1 - x` on subsets of `Finset.range m`. -/
def revFinset (m : ℕ) (s : Finset ℕ) : Finset ℕ :=
  s.image (fun x ↦ m - 1 - x)

/-- Definitional formula for `revFinset`. -/
theorem revFinset_def (m : ℕ) (s : Finset ℕ) :
    revFinset m s = s.image (fun x ↦ m - 1 - x) := by rfl

/-- Membership criterion for `revFinset m s`. -/
theorem mem_revFinset {m : ℕ} {s : Finset ℕ} (hs : s ⊆ range m) {y : ℕ} :
    y ∈ revFinset m s ↔ y < m ∧ m - 1 - y ∈ s := by
  rw [revFinset, mem_image]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ have := mem_range.mp (hs hx)
    ⟨by omega, by rwa [← hxy, show m - 1 - (m - 1 - x) = x by omega]⟩,
    fun ⟨_, hm⟩ ↦ ⟨m - 1 - y, hm, by omega⟩⟩

/-- `revFinset m s` stays inside `Finset.range m`. -/
theorem revFinset_subset_range {m : ℕ} {s : Finset ℕ} (hs : s ⊆ range m) :
    revFinset m s ⊆ range m :=
  fun _ hy ↦ mem_range.mpr ((mem_revFinset hs).mp hy).1

@[simp, grind =]
theorem revFinset_revFinset {m : ℕ} {s : Finset ℕ} (hs : s ⊆ range m) :
    revFinset m (revFinset m s) = s := by
  ext y
  simp only [mem_revFinset (revFinset_subset_range hs), mem_revFinset hs]
  refine ⟨fun ⟨_, _, h3⟩ ↦ ?_, fun hy ↦ ?_⟩
  · rwa [show m - 1 - (m - 1 - y) = y by omega] at h3
  · have := mem_range.mp (hs hy)
    exact ⟨this, by omega, by rwa [show m - 1 - (m - 1 - y) = y by omega]⟩

@[simp, grind =]
theorem card_revFinset {m : ℕ} {s : Finset ℕ} (hs : s ⊆ range m) :
    (revFinset m s).card = s.card :=
  card_image_of_injOn fun _ hx _ hy _ ↦ by
    have := mem_range.mp (hs hx); have := mem_range.mp (hs hy); omega

private theorem max'_revFinset {m : ℕ} {A : Finset ℕ} (hs : A ⊆ range m) (hA : A.Nonempty) :
    (revFinset m A).max' (image_nonempty.mpr hA) = m - 1 - A.min' hA := by
  have := mem_range.mp (hs (A.min'_mem hA))
  have hqm := (mem_revFinset hs).mp ((revFinset m A).max'_mem (image_nonempty.mpr hA))
  have := le_max' (revFinset m A) (m - 1 - A.min' hA) (mem_image.mpr ⟨_, A.min'_mem hA, rfl⟩)
  have := A.min'_le _ hqm.2
  omega

private theorem nyPickMaxVal_revFinset {m x : ℕ} (hx : x < m) {p : Finset ℕ} (hs : p ⊆ range m)
    (hp : p.Nonempty) :
    nyPickMaxVal (m - 1 - x) (revFinset m p) = m - 1 - nyPickMinVal x p := by
  have hflt : (revFinset m p).filter (· ≤ m - 1 - x) = revFinset m (p.filter (x ≤ ·)) := by
    ext y
    simp only [mem_filter, mem_revFinset hs, mem_revFinset ((filter_subset _ _).trans hs)]
    exact ⟨fun ⟨⟨h1, h2⟩, _⟩ ↦ ⟨h1, h2, by omega⟩, fun ⟨h1, h2, _⟩ ↦ ⟨⟨h1, h2⟩, by omega⟩⟩
  by_cases h1 : (p.filter (x ≤ ·)).Nonempty
  · have h1' : ((revFinset m p).filter (· ≤ m - 1 - x)).Nonempty :=
      hflt ▸ image_nonempty.mpr h1
    simp only [nyPickMinVal, nyPickMaxVal, h1, h1', ↓reduceDIte]
    convert max'_revFinset ((filter_subset _ _).trans hs) h1 using 1
    simp [hflt]
  · have h1' : ¬ ((revFinset m p).filter (· ≤ m - 1 - x)).Nonempty := by
      rw [hflt, revFinset, image_nonempty]; exact h1
    have hne : (revFinset m p).Nonempty := image_nonempty.mpr hp
    simp only [nyPickMinVal, nyPickMaxVal, h1, h1', hp, hne, ↓reduceDIte]
    exact max'_revFinset hs hp

/-- Order-reversal duality between `nyPickMax` and `nyPickMin`. -/
theorem nyPickMax_revFinset {m x : ℕ} (hx : x < m) {pool : Finset ℕ} (hs : pool ⊆ range m) :
    nyPickMax (m - 1 - x) (revFinset m pool) = revFinset m (nyPickMin x pool) := by
  rcases pool.eq_empty_or_nonempty with rfl | hp
  · simp [nyPickMax, nyPickMin, revFinset]
  rw [nyPickMax, nyPickMaxVal_revFinset hx hs hp, nyPickMin]
  have := mem_range.mp (hs (nyPickMinVal_mem x hp))
  ext y
  simp only [mem_erase, mem_revFinset ((erase_subset _ _).trans hs), mem_revFinset hs]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, fun h ↦ h1 (by omega), h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨fun h ↦ h2 (by omega), h1, h3⟩⟩

/-- Order-reversal duality between `nyRemainMax` and `nyRemainMin`. -/
theorem nyRemainMax_revFinset {m : ℕ} {xs : List ℕ} (hxs : ∀ x ∈ xs, x < m) {pool : Finset ℕ}
    (hs : pool ⊆ range m) :
    nyRemainMax (xs.map (m - 1 - ·)) (revFinset m pool) =
      revFinset m (nyRemainMin xs pool) := by
  induction xs generalizing pool with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, nyRemainMax_cons, nyRemainMin_cons,
      nyPickMax_revFinset (hxs x List.mem_cons_self) hs]
    exact ih (fun y hy ↦ hxs y (List.mem_cons_of_mem _ hy)) ((nyPickMin_subset x pool).trans hs)

private theorem nyPickMaxVal_mem (y : ℕ) {p : Finset ℕ} (hp : p.Nonempty) :
    nyPickMaxVal y p ∈ p := by
  by_cases h1 : (p.filter (· ≤ y)).Nonempty
  · simp only [nyPickMaxVal, h1, ↓reduceDIte]
    exact filter_subset _ _ ((p.filter _).max'_mem h1)
  · simp only [nyPickMaxVal, h1, hp, ↓reduceDIte]; exact p.max'_mem hp

/-- Characterization of `nyPickMaxVal` when a pool element `x ≤ y` is maximal below `y`. -/
theorem nyPickMaxVal_le {x y : ℕ} {p : Finset ℕ} (hx : x ∈ p) (hxy : x ≤ y)
    (hm : ∀ u ∈ p, u ≤ y → u ≤ x) : nyPickMaxVal y p = x := by
  have h1 : (p.filter (· ≤ y)).Nonempty := ⟨x, mem_filter.mpr ⟨hx, hxy⟩⟩
  simp only [nyPickMaxVal, h1, ↓reduceDIte]
  exact le_antisymm (max'_le _ _ _ fun u hu ↦ hm u (mem_filter.mp hu).1 (mem_filter.mp hu).2)
    (le_max' _ _ (mem_filter.mpr ⟨hx, hxy⟩))

/-- Characterization of `nyPickMaxVal` when all pool elements are strictly above `y`. -/
theorem nyPickMaxVal_gt {x y : ℕ} {p : Finset ℕ} (hx : x ∈ p) (hgt : ∀ u ∈ p, y < u)
    (hm : ∀ u ∈ p, u ≤ x) : nyPickMaxVal y p = x := by
  have h1 : ¬ (p.filter (· ≤ y)).Nonempty :=
    fun ⟨u, hu⟩ ↦ not_le_of_gt (hgt u (mem_filter.mp hu).1) (mem_filter.mp hu).2
  simp only [nyPickMaxVal, h1, show p.Nonempty from ⟨x, hx⟩, ↓reduceDIte]
  exact le_antisymm (max'_le _ _ _ hm) (le_max' _ _ hx)

/-- `nyPickMaxVal y p = y` whenever `y ∈ p`. -/
theorem nyPickMaxVal_self {y : ℕ} {p : Finset ℕ} (hy : y ∈ p) :
    nyPickMaxVal y p = y := nyPickMaxVal_le hy le_rfl fun _ _ h ↦ h

/-- Removing the element selected by `nyPickMax` yields a subset of `p`. -/
theorem nyPickMax_subset (y : ℕ) (p : Finset ℕ) : nyPickMax y p ⊆ p := erase_subset _ _

/-- Iterating `nyPickMax` along `ys` yields a subset of `p`. -/
theorem nyRemainMax_subset (ys : List ℕ) (p : Finset ℕ) : nyRemainMax ys p ⊆ p :=
  foldl_erase_sub nyPickMaxVal ys p

/-- Cardinality of the unpaired remainder `nyRemainMax ys p`. -/
theorem card_nyRemainMax (ys : List ℕ) (p : Finset ℕ) :
    (nyRemainMax ys p).card = p.card - ys.length :=
  foldl_erase_card _ nyPickMaxVal_mem ys p

private theorem subset_range_sup {s : Finset ℕ} {m : ℕ} (h : s.sup id < m) : s ⊆ range m :=
  fun _ hx ↦ mem_range.mpr (lt_of_le_of_lt (le_sup (f := id) hx) h)

/-- Pairwise commutation of `nyPickMax`. -/
theorem nyPickMax_comm (x y : ℕ) (pool : Finset ℕ) :
    nyPickMax x (nyPickMax y pool) = nyPickMax y (nyPickMax x pool) := by
  let m := max (max x y) (pool.sup id) + 1
  have hp : pool ⊆ range m := subset_range_sup (by omega)
  have hrev : ∀ z q, z < m → q ⊆ range m →
      nyPickMax z q = revFinset m (nyPickMin (m - 1 - z) (revFinset m q)) := fun z q _ hq ↦ by
    simpa [show m - 1 - (m - 1 - z) = z by omega, revFinset_revFinset hq] using
      nyPickMax_revFinset (by omega : m - 1 - z < m) (revFinset_subset_range hq)
  rw [hrev _ _ (by omega) ((nyPickMax_subset _ _).trans hp), hrev _ _ (by omega) hp,
    hrev _ _ (by omega) ((nyPickMax_subset _ _).trans hp), hrev _ _ (by omega) hp,
    revFinset_revFinset ((nyPickMin_subset _ _).trans (revFinset_subset_range hp)),
    revFinset_revFinset ((nyPickMin_subset _ _).trans (revFinset_subset_range hp)), nyPickMin_comm]

/-- `nyRemainMax` is invariant under list permutations. -/
theorem nyRemainMax_perm {xs ys : List ℕ} (hp : xs.Perm ys) (pool : Finset ℕ) :
    nyRemainMax xs pool = nyRemainMax ys pool :=
  foldl_erase_perm _ nyPickMax_comm hp pool

/-- Elements of `b` never remain in `nyRemainMax (b.sort (· ≤ ·)) p`. -/
theorem disjoint_nyRemainMax (b p : Finset ℕ) :
    Disjoint b (nyRemainMax (b.sort (· ≤ ·)) p) :=
  disjoint_left.mpr fun _ hx ↦
    foldl_erase_not_mem nyPickMaxVal (fun _ _ h ↦ nyPickMaxVal_self h) ((mem_sort _).mpr hx)

/-- If every element of a duplicate-free list `ys` lies in `p`, `nyRemainMax ys p = p \ ys`. -/
theorem nyRemainMax_of_sub {ys : List ℕ} {p : Finset ℕ} (hnd : ys.Nodup) (hsub : ys.toFinset ⊆ p) :
    nyRemainMax ys p = p \ ys.toFinset :=
  foldl_erase_of_sub nyPickMaxVal (fun _ _ h ↦ nyPickMaxVal_self h) hnd hsub

end Papers.arxiv_2606_24840
