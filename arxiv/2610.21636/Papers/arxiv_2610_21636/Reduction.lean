module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anirban Banerjee and Abisek Dewan,
   "An Eventown Result for Multisets", arXiv:2610.21636 (v1),
   https://arxiv.org/abs/2610.21636. Original paper copyright (c) 2026 Anirban Banerjee and
   Abisek Dewan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21636.Defs

import Papers.arxiv_2610_21636.LinearAlgebra

/-!
# Coordinate Reduction, Even-$m$ Eventown Theorems, and Backward-Step Rigidity

This module formalizes the block-encoding upper bound, the coordinate-by-coordinate reduction
procedures for even and odd multiplicity bounds, the exact maximum size and unique extremal family
characterization for even $m = 2q$, and the backward-step helper and rigidity lemmas for odd
$m = 2q + 1$ from Anirban Banerjee and Abisek Dewan, *An Eventown Result for Multisets*
(`arXiv:2610.21636v1`).

## Main declarations

- **Block-encoding upper bound**:
  - `IsMultisetEventown.card_le_two_pow_mul_div_two`, `multisetEventownMax_le_two_pow_mul_div_two`:
    trivial upper bound $E_m(n) \le 2^{\lfloor m n / 2 \rfloor}$ via block subsets of
    $\mathrm{Fin}\,n \times \mathrm{Fin}\,m$.
- **Even-$m$ coordinate reduction, exact bound, and extremal uniqueness**:
  - `evenCoordStep`, `evenCoordIter`, `isMultisetEventown_evenCoordStep`, `card_evenCoordStep`,
    `card_le_mul_card_evenCoordStep`, `isMultisetEventown_evenCoordIter`,
    `card_evenCoordIter_all_le_one`: Case I coordinate replacement and $n$-step reduction to at
    most a singleton.
  - `IsMultisetEventown.card_le_even`, `multisetEventownMax_even`: $E_{2q}(n) = (q + 1)^n$.
  - `eq_evenExtremalFamily_of_card_eq`, `isMultisetEventown_and_card_eq_even_iff`: unique extremal
    family $\{0, 2, \dots, 2q\}^n$ for even $m = 2q$.
- **Odd-$m$ coordinate transformation and backward-step rigidity**:
  - `oddCoordStep`, `oddCoordIter`, `isMultisetEventown_oddCoordStep`, `card_le_card_oddCoordStep`,
    `allowed_coord_oddCoordStep`, `coord_mem_oddCoordStep_of_ne`,
    `isMultisetEventown_oddCoordIter`, `card_oddCoordIter_mono`, `card_le_card_oddCoordIter`,
    `forall_allowed_oddCoordIter_full`: Case II non-shrinking reduction into coordinatewise $Q_e$-
    or $Q_o$-restricted Eventown families.
  - `isMultisetEventown_insert_zero_oddMults`, `isMultisetEventown_union_max_of_sum_eq`,
    `eq_oddCoordStep_of_pairB`, `eq_oddCoordStep_of_pairA`, `oddCoordStep_eq_of_forall_even`:
    backward-induction helper families and single-step rigidity for odd $m = 2q + 1 \ge 3$.

## Source correspondence

- `main.tex`, §1.1 (lines 166–167):
  `IsMultisetEventown.card_le_two_pow_mul_div_two`, `multisetEventownMax_le_two_pow_mul_div_two`.
- `main.tex`, §1.2 Theorem 1 & §2 Case I (lines 173–184, 414–450):
  `evenCoordStep`, `evenCoordIter`, `IsMultisetEventown.card_le_even`, `multisetEventownMax_even`.
- `main.tex`, §3.1 (lines 524–546):
  `eq_evenExtremalFamily_of_card_eq`, `isMultisetEventown_and_card_eq_even_iff`.
- `main.tex`, §2 Case II & §3.2 (lines 452–495, 550–673):
  `oddCoordStep`, `oddCoordIter`, `isMultisetEventown_oddCoordStep`, `card_le_card_oddCoordStep`,
  `forall_allowed_oddCoordIter_full`, `isMultisetEventown_insert_zero_oddMults`,
  `isMultisetEventown_union_max_of_sum_eq`, `eq_oddCoordStep_of_pairB`, `eq_oddCoordStep_of_pairA`,
  `oddCoordStep_eq_of_forall_even`.
-/

public section

namespace Papers.arxiv_2610_21636

open scoped Finset

/-! ### Block-encoding trivial upper bound -/

section BlockBound

private def blockSet (m : ℕ) {n : ℕ} (x : Fin n → ℕ) : Finset (Fin n × Fin m) :=
  Finset.univ.filter fun p ↦ p.2.val < x p.1

private lemma blockSet_injOn {m n : ℕ} {ℱ : Finset (Fin n → ℕ)}
    (hℱ : ∀ x ∈ ℱ, ∀ i, x i ≤ m) : Set.InjOn (blockSet m) (ℱ : Set (Fin n → ℕ)) := by
  intro x hx y hy hxy; ext i
  have hxi := hℱ x hx i; have hyi := hℱ y hy i
  rcases lt_trichotomy (x i) (y i) with hlt | heq | hgt
  · have hp : ((i, ⟨x i, by omega⟩) : Fin n × Fin m) ∈ blockSet m y := by simp [blockSet, hlt]
    rw [← hxy] at hp; simp [blockSet] at hp
  · exact heq
  · have hp : ((i, ⟨y i, by omega⟩) : Fin n × Fin m) ∈ blockSet m x := by simp [blockSet, hgt]
    rw [hxy] at hp; simp [blockSet] at hp

private lemma card_filter_lt_fin {m k : ℕ} (hk : k ≤ m) :
    #((Finset.univ : Finset (Fin m)).filter fun r : Fin m ↦ r.val < k) = k := by
  let emb : Fin k → Fin m := fun j ↦ ⟨j.val, by omega⟩
  have hemb : Function.Injective emb := fun a b h ↦
    Fin.ext (show (emb a).val = (emb b).val from congrArg Fin.val h)
  have heq : ((Finset.univ : Finset (Fin m)).filter fun r : Fin m ↦ r.val < k) =
      (Finset.univ : Finset (Fin k)).image emb := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
    exact ⟨fun hr ↦ ⟨⟨r.val, hr⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [heq, Finset.card_image_of_injective _ hemb, Finset.card_univ, Fintype.card_fin]

private lemma card_blockSet_inter {m n : ℕ} {x y : Fin n → ℕ} (hx : ∀ i, x i ≤ m) :
    #(blockSet m x ∩ blockSet m y) = multisetInterCard x y := by
  let fiber : Fin n → Finset (Fin n × Fin m) := fun i ↦
    (((Finset.univ : Finset (Fin m)).filter fun r ↦ r.val < min (x i) (y i)).image fun r ↦ (i, r))
  have hinter : blockSet m x ∩ blockSet m y = (Finset.univ : Finset (Fin n)).biUnion fiber := by
    ext ⟨i, r⟩; simp [blockSet, fiber, lt_min_iff]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)) fiber := by
    intro i₁ _ i₂ _ hne; refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁; obtain ⟨_, _, hp⟩ := Finset.mem_image.mp hp₂
    exact (Prod.mk.inj hp).1.symm
  rw [hinter, Finset.card_biUnion hdisj, multisetInterCard_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinj : Function.Injective (fun r : Fin m ↦ (i, r)) := fun _ _ h ↦ (Prod.mk.inj h).2
  rw [Finset.card_image_of_injective _ hinj, card_filter_lt_fin ((min_le_left _ _).trans (hx i))]

/-- Every `m`-bounded multiset Eventown family on `Fin n` has cardinality at most
`2 ^ ((m * n) / 2)` via block encoding into `Fin n × Fin m`. -/
theorem IsMultisetEventown.card_le_two_pow_mul_div_two {m n : ℕ} {ℱ : Finset (Fin n → ℕ)}
    (hℱ : IsMultisetEventown m ℱ) : #ℱ ≤ 2 ^ ((m * n) / 2) := by
  obtain ⟨hbnd, hev⟩ := isMultisetEventown_iff.mp hℱ
  have hset : IsSetEventown (ℱ.image (blockSet m)) := by
    rw [isSetEventown_iff]; intro A hA B hB
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hA; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hB
    rw [card_blockSet_inter (hbnd x hx)]; exact hev x hx y hy
  calc
    #ℱ = #(ℱ.image (blockSet m)) := (Finset.card_image_of_injOn (blockSet_injOn hbnd)).symm
    _ ≤ 2 ^ (Fintype.card (Fin n × Fin m) / 2) := hset.card_le_two_pow_div_two
    _ = 2 ^ ((m * n) / 2) := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- Trivial block-encoding upper bound `multisetEventownMax m n ≤ 2 ^ ((m * n) / 2)`. -/
theorem multisetEventownMax_le_two_pow_mul_div_two (m n : ℕ) :
    multisetEventownMax m n ≤ 2 ^ ((m * n) / 2) := by
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isMultisetEventown_card_eq_multisetEventownMax m n
  exact hcard ▸ hℱ.card_le_two_pow_mul_div_two

end BlockBound

/-! ### Shared helpers for coordinate insertion and Eventown unions -/

section Helpers

private lemma insertCoord_injective {n : ℕ} {α : Type*} (j : Fin n) (s : α) :
    Function.Injective (insertCoord j s) := fun _ _ h ↦ (insertCoord_inj.mp h).2

private lemma insertCoord_le_of_le {m n : ℕ} {j : Fin n} {s : ℕ} {u : Fin (n - 1) → ℕ}
    (hs : s ≤ m) (hu : ∀ k, u k ≤ m) (i : Fin n) : insertCoord j s u i ≤ m :=
  mem_boundedMultisetVecs.mp
    (insertCoord_mem_boundedMultisetVecs_iff.mpr ⟨hs, mem_boundedMultisetVecs.mpr hu⟩) i

private lemma removeCoord_le_of_le {m n : ℕ} {j : Fin n} {z : Fin n → ℕ}
    (hz : ∀ i, z i ≤ m) (k : Fin (n - 1)) : removeCoord j z k ≤ m := by
  rw [removeCoord_apply]; split_ifs <;> exact hz _

private lemma isMultisetEventown_image_insertCoord {m n : ℕ} {j : Fin n} {c : ℕ}
    {T : Finset (Fin (n - 1) → ℕ)} (hc : c ≤ m) (hbnd : ∀ u ∈ T, ∀ k, u k ≤ m)
    (hinter : ∀ u ∈ T, ∀ v ∈ T, Even (c + multisetInterCard u v)) :
    IsMultisetEventown m (T.image (insertCoord j c)) := by
  rw [isMultisetEventown_iff]; refine ⟨fun x hx i ↦ ?_, fun x hx y hy ↦ ?_⟩
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx; exact insertCoord_le_of_le hc (hbnd u hu) i
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    rw [multisetInterCard_insertCoord, min_self]; exact hinter u hu v hv

private lemma isMultisetEventown_prod_insertCoord {m n : ℕ} {j : Fin n} {S : Finset ℕ}
    {T : Finset (Fin (n - 1) → ℕ)} (hS : ∀ s ∈ S, s ≤ m) (hT : ∀ u ∈ T, ∀ k, u k ≤ m)
    (hinter : ∀ s₁ ∈ S, ∀ u₁ ∈ T, ∀ s₂ ∈ S, ∀ u₂ ∈ T, Even (min s₁ s₂ + multisetInterCard u₁ u₂)) :
    IsMultisetEventown m ((S ×ˢ T).image fun su ↦ insertCoord j su.1 su.2) := by
  rw [isMultisetEventown_iff]; refine ⟨fun x hx i ↦ ?_, fun x hx y hy ↦ ?_⟩
  · obtain ⟨⟨s, u⟩, hsu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hs, hu⟩ := Finset.mem_product.mp hsu; exact insertCoord_le_of_le (hS s hs) (hT u hu) i
  · obtain ⟨⟨s₁, u₁⟩, hsu₁, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨s₂, u₂⟩, hsu₂, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hs₁, hu₁⟩ := Finset.mem_product.mp hsu₁; obtain ⟨hs₂, hu₂⟩ := Finset.mem_product.mp hsu₂
    rw [multisetInterCard_insertCoord]; exact hinter s₁ hs₁ u₁ hu₁ s₂ hs₂ u₂ hu₂

private lemma isMultisetEventown_union_of_cross {m n : ℕ} {E O : Finset (Fin n → ℕ)}
    (hE : IsMultisetEventown m E) (hO : IsMultisetEventown m O)
    (hcross : ∀ x ∈ E, ∀ y ∈ O, Even (multisetInterCard x y)) :
    IsMultisetEventown m (E ∪ O) := by
  obtain ⟨hbE, heE⟩ := isMultisetEventown_iff.mp hE
  obtain ⟨hbO, heO⟩ := isMultisetEventown_iff.mp hO
  rw [isMultisetEventown_iff]; refine ⟨fun x hx i ↦ ?_, fun x hx y hy ↦ ?_⟩
  · exact (Finset.mem_union.mp hx).elim (fun h ↦ hbE x h i) (fun h ↦ hbO x h i)
  · rcases Finset.mem_union.mp hx with hxE | hxO <;> rcases Finset.mem_union.mp hy with hyE | hyO
    · exact heE x hxE y hyE
    · exact hcross x hxE y hyO
    · rw [multisetInterCard_comm]; exact hcross y hyE x hxO
    · exact heO x hxO y hyO

end Helpers

/-! ### Case I coordinate reduction, even-`m` bound, and unique extremal family -/

section EvenReduction

/-- Single-coordinate reduction step in coordinate `j` for an even multiplicity bound `2 * q`,
replacing `ℱ` by `0`-extensions of `evenBaseTuples (2 * q) j ℱ` when
`#(oddBaseTuples (2 * q) j ℱ) ≤ #(evenBaseTuples (2 * q) j ℱ)` and by `1`-extensions of
`oddBaseTuples (2 * q) j ℱ` otherwise. -/
def evenCoordStep (q : ℕ) {n : ℕ} (j : Fin n) (ℱ : Finset (Fin n → ℕ)) : Finset (Fin n → ℕ) :=
  if #(oddBaseTuples (2 * q) j ℱ) ≤ #(evenBaseTuples (2 * q) j ℱ) then
    (evenBaseTuples (2 * q) j ℱ).image (insertCoord j 0)
  else
    (oddBaseTuples (2 * q) j ℱ).image (insertCoord j 1)

lemma evenCoordStep_def (q : ℕ) {n : ℕ} (j : Fin n) (ℱ : Finset (Fin n → ℕ)) :
    evenCoordStep q j ℱ =
      if #(oddBaseTuples (2 * q) j ℱ) ≤ #(evenBaseTuples (2 * q) j ℱ) then
        (evenBaseTuples (2 * q) j ℱ).image (insertCoord j 0)
      else
        (oddBaseTuples (2 * q) j ℱ).image (insertCoord j 1) := by rfl

/-- Iterated coordinate reduction across the first `k` coordinates for an even multiplicity bound
`2 * q`. -/
def evenCoordIter (q : ℕ) {n : ℕ} : ℕ → Finset (Fin n → ℕ) → Finset (Fin n → ℕ)
  | 0, ℱ => ℱ
  | k + 1, ℱ =>
    if hk : k < n then evenCoordStep q ⟨k, hk⟩ (evenCoordIter q k ℱ) else evenCoordIter q k ℱ

@[simp] lemma evenCoordIter_zero (q : ℕ) {n : ℕ} (ℱ : Finset (Fin n → ℕ)) :
    evenCoordIter q 0 ℱ = ℱ := by rfl

lemma evenCoordIter_succ_of_lt (q : ℕ) {n k : ℕ} (hk : k < n) (ℱ : Finset (Fin n → ℕ)) :
    evenCoordIter q (k + 1) ℱ = evenCoordStep q ⟨k, hk⟩ (evenCoordIter q k ℱ) := by
  simp [evenCoordIter, hk]

lemma evenCoordIter_of_ge (q : ℕ) {n k : ℕ} (hk : n ≤ k) (ℱ : Finset (Fin n → ℕ)) :
    evenCoordIter q k ℱ = evenCoordIter q n ℱ := by
  induction k with
  | zero => obtain rfl : n = 0 := by omega
            rfl
  | succ d ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt; · rfl
    have hnot : ¬ d < n := by omega
    simpa [evenCoordIter, hnot] using ih (by omega)

/-- For any `(2 * q)`-bounded Eventown family `ℱ`, `evenCoordStep q j ℱ` is again a
`(2 * q)`-bounded Eventown family. -/
theorem isMultisetEventown_evenCoordStep {q n : ℕ} {ℱ : Finset (Fin n → ℕ)}
    (hℱ : IsMultisetEventown (2 * q) ℱ) (j : Fin n) :
    IsMultisetEventown (2 * q) (evenCoordStep q j ℱ) := by
  rw [evenCoordStep_def]; split_ifs with hle
  · refine isMultisetEventown_image_insertCoord (Nat.zero_le _)
      (fun _ hu ↦ (mem_evenBaseTuples.mp hu).1) fun u hu v hv ↦ ?_
    rw [zero_add]; exact even_multisetInterCard_of_mem_evenBaseTuples hℱ hu hv
  · obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (show 0 < #(oddBaseTuples (2 * q) j ℱ) by omega)
    obtain ⟨t₀, ht₀⟩ := (mem_oddBaseTuples.mp hv₀).2
    obtain ⟨_, _, _, _⟩ := mem_oddExts.mp ht₀
    refine isMultisetEventown_image_insertCoord (by omega)
      (fun _ hu ↦ (mem_oddBaseTuples.mp hu).1) fun u hu v hv ↦ ?_
    rw [Nat.even_iff]
    have hodd := Nat.odd_iff.mp (odd_multisetInterCard_of_mem_oddBaseTuples hℱ hu hv); omega

/-- The cardinality of `evenCoordStep q j ℱ` is the maximum of the even and odd base-tuple counts
in coordinate `j`. -/
@[simp] theorem card_evenCoordStep (q : ℕ) {n : ℕ} (j : Fin n) (ℱ : Finset (Fin n → ℕ)) :
    #(evenCoordStep q j ℱ) =
      max #(evenBaseTuples (2 * q) j ℱ) #(oddBaseTuples (2 * q) j ℱ) := by
  rw [evenCoordStep_def]; split_ifs with hle
  · rw [Finset.card_image_of_injective _ (insertCoord_injective j 0), max_eq_left hle]
  · rw [Finset.card_image_of_injective _ (insertCoord_injective j 1),
      max_eq_right (le_of_not_ge hle)]

/-- A single coordinate reduction step for `m = 2 * q` decreases the family size by at most a
factor of `q + 1`. -/
theorem card_le_mul_card_evenCoordStep {q n : ℕ} {ℱ : Finset (Fin n → ℕ)}
    (hℱ : IsMultisetEventown (2 * q) ℱ) (j : Fin n) :
    #ℱ ≤ (q + 1) * #(evenCoordStep q j ℱ) := by
  let M := max #(evenBaseTuples (2 * q) j ℱ) #(oddBaseTuples (2 * q) j ℱ)
  calc
    #ℱ ≤ maxEvenExts (2 * q) j ℱ * #(evenBaseTuples (2 * q) j ℱ) +
        maxOddExts (2 * q) j ℱ * #(oddBaseTuples (2 * q) j ℱ) :=
      card_le_maxEvenExts_mul_add_maxOddExts_mul hℱ j
    _ ≤ maxEvenExts (2 * q) j ℱ * M + maxOddExts (2 * q) j ℱ * M :=
      add_le_add (Nat.mul_le_mul_left _ (le_max_left _ _))
        (Nat.mul_le_mul_left _ (le_max_right _ _))
    _ = (maxEvenExts (2 * q) j ℱ + maxOddExts (2 * q) j ℱ) * M := (add_mul _ _ M).symm
    _ ≤ (q + 1) * M := Nat.mul_le_mul_right M (maxEvenExts_add_maxOddExts_le_even hℱ j)
    _ = (q + 1) * #(evenCoordStep q j ℱ) := by rw [card_evenCoordStep]

/-- Iterating `evenCoordStep` preserves the `(2 * q)`-bounded Eventown property at every step `k`.
-/
theorem isMultisetEventown_evenCoordIter {q n : ℕ} {ℱ : Finset (Fin n → ℕ)}
    (hℱ : IsMultisetEventown (2 * q) ℱ) (k : ℕ) :
    IsMultisetEventown (2 * q) (evenCoordIter q k ℱ) := by
  induction k with
  | zero => exact hℱ
  | succ k ih =>
    by_cases hk : k < n
    · rw [evenCoordIter_succ_of_lt q hk]; exact isMultisetEventown_evenCoordStep ih ⟨k, hk⟩
    · simpa [evenCoordIter, hk] using ih

private lemma coord_mem_evenCoordStep_of_ne {q n : ℕ} {ℱ : Finset (Fin n → ℕ)}
    {i j : Fin n} (hij : i ≠ j) {S : Finset ℕ} (hS : ∀ x ∈ ℱ, x i ∈ S) :
    ∀ x ∈ evenCoordStep q j ℱ, x i ∈ S := by
  rw [evenCoordStep_def]; split_ifs
  · intro x hx; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨s, hs⟩ := (mem_evenBaseTuples.mp hu).2
    rw [insertCoord_ne hij, ← insertCoord_ne hij s u]; exact hS _ (mem_evenExts.mp hs).2.1
  · intro x hx; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨t, ht⟩ := (mem_oddBaseTuples.mp hv).2
    rw [insertCoord_ne hij, ← insertCoord_ne hij t v]; exact hS _ (mem_oddExts.mp ht).2.1

private lemma exists_const_coord_evenCoordIter (q : ℕ) {n : ℕ} (ℱ : Finset (Fin n → ℕ)) :
    ∀ (k : ℕ) (i : Fin n), i.val < k → ∃ c : ℕ, ∀ x ∈ evenCoordIter q k ℱ, x i = c := by
  intro k; induction k with
  | zero => intro _ hi; omega
  | succ k ih =>
    intro i hi; by_cases hk : k < n
    · rw [evenCoordIter_succ_of_lt q hk]
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with heq | hlt
      · have hij : i = ⟨k, hk⟩ := Fin.ext heq
        rw [hij, evenCoordStep_def]; split_ifs
        · exact ⟨0, fun x hx ↦ by obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx; simp⟩
        · exact ⟨1, fun x hx ↦ by obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx; simp⟩
      · obtain ⟨c, hc⟩ := ih i hlt
        have hne : i ≠ ⟨k, hk⟩ := fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega
        exact ⟨c, fun x hx ↦ Finset.mem_singleton.mp (coord_mem_evenCoordStep_of_ne hne
          (fun y hy ↦ Finset.mem_singleton.mpr (hc y hy)) x hx)⟩
    · simpa [evenCoordIter, hk] using ih i (by omega)

/-- After reducing all `n` coordinates via `evenCoordIter`, the resulting family has cardinality
at most `1`. -/
theorem card_evenCoordIter_all_le_one (q : ℕ) {n : ℕ} (ℱ : Finset (Fin n → ℕ)) :
    #(evenCoordIter q n ℱ) ≤ 1 := by
  refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_; ext i
  obtain ⟨c, hc⟩ := exists_const_coord_evenCoordIter q ℱ n i i.isLt
  rw [hc x hx, hc y hy]

private lemma pow_mul_card_evenCoordIter_mono {q n : ℕ} {ℱ : Finset (Fin n → ℕ)}
    (hℱ : IsMultisetEventown (2 * q) ℱ) {k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ n) :
    (q + 1) ^ k₁ * #(evenCoordIter q k₁ ℱ) ≤ (q + 1) ^ k₂ * #(evenCoordIter q k₂ ℱ) := by
  induction k₂ with
  | zero => obtain rfl : k₁ = 0 := by omega
            exact le_rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hk₁₂ with rfl | hlt; · exact le_rfl
    have hk : k < n := by omega
    calc
      (q + 1) ^ k₁ * #(evenCoordIter q k₁ ℱ) ≤ (q + 1) ^ k * #(evenCoordIter q k ℱ) :=
        ih (by omega) (by omega)
      _ ≤ (q + 1) ^ k * ((q + 1) * #(evenCoordStep q ⟨k, hk⟩ (evenCoordIter q k ℱ))) :=
        Nat.mul_le_mul_left _
          (card_le_mul_card_evenCoordStep (isMultisetEventown_evenCoordIter hℱ k) ⟨k, hk⟩)
      _ = (q + 1) ^ (k + 1) * #(evenCoordIter q (k + 1) ℱ) := by
        rw [evenCoordIter_succ_of_lt q hk, pow_succ, mul_assoc]

/-- Every `(2 * q)`-bounded multiset Eventown family on `Fin n` has cardinality at most
`(q + 1) ^ n`. -/
theorem IsMultisetEventown.card_le_even {q n : ℕ} {ℱ : Finset (Fin n → ℕ)}
    (hℱ : IsMultisetEventown (2 * q) ℱ) : #ℱ ≤ (q + 1) ^ n := by
  calc
    #ℱ = (q + 1) ^ 0 * #(evenCoordIter q 0 ℱ) := by simp
    _ ≤ (q + 1) ^ n * #(evenCoordIter q n ℱ) :=
      pow_mul_card_evenCoordIter_mono hℱ (Nat.zero_le n) le_rfl
    _ ≤ (q + 1) ^ n * 1 := Nat.mul_le_mul_left _ (card_evenCoordIter_all_le_one q ℱ)
    _ = (q + 1) ^ n := mul_one _

/-- Exact maximum cardinality `multisetEventownMax (2 * q) n = (q + 1) ^ n` of a `(2 * q)`-bounded
multiset Eventown family on `Fin n`. -/
theorem multisetEventownMax_even (q n : ℕ) : multisetEventownMax (2 * q) n = (q + 1) ^ n := by
  refine le_antisymm ?_ (le_multisetEventownMax_even q n)
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isMultisetEventown_card_eq_multisetEventownMax (2 * q) n
  exact hcard ▸ hℱ.card_le_even

private lemma oddBaseTuples_le_evenBaseTuples_of_card_eq {q n : ℕ} {ℱ : Finset (Fin n → ℕ)}
    (hℱ : IsMultisetEventown (2 * q) ℱ) {j : Fin n} (hpos : 0 < #(evenCoordStep q j ℱ))
    (heq : #ℱ = (q + 1) * #(evenCoordStep q j ℱ)) :
    #(oddBaseTuples (2 * q) j ℱ) ≤ #(evenBaseTuples (2 * q) j ℱ) := by
  by_contra hgt
  have hlt : #(evenBaseTuples (2 * q) j ℱ) < #(oddBaseTuples (2 * q) j ℱ) := not_le.mp hgt
  have hstep : #(evenCoordStep q j ℱ) = #(oddBaseTuples (2 * q) j ℱ) := by
    rw [card_evenCoordStep, max_eq_right (le_of_lt hlt)]
  have hTo_pos : 0 < #(oddBaseTuples (2 * q) j ℱ) := hstep ▸ hpos
  have hslice := card_le_maxEvenExts_mul_add_maxOddExts_mul hℱ j
  have hab := maxEvenExts_add_maxOddExts_le_even hℱ j
  have hb := maxOddExts_le_even q j ℱ
  rw [heq, hstep] at hslice
  rcases eq_or_ne (maxEvenExts (2 * q) j ℱ) 0 with ha0 | hane
  · rw [ha0, zero_mul, zero_add] at hslice
    have hle := Nat.mul_le_mul_right #(oddBaseTuples (2 * q) j ℱ) hb
    have hstrict : q * #(oddBaseTuples (2 * q) j ℱ) < (q + 1) * #(oddBaseTuples (2 * q) j ℱ) := by
      rw [add_one_mul]; omega
    omega
  · have hmul_lt := Nat.mul_lt_mul_of_pos_left hlt (Nat.pos_of_ne_zero hane)
    have hsum_le := Nat.mul_le_mul_right #(oddBaseTuples (2 * q) j ℱ) hab
    rw [add_mul] at hsum_le; omega

private lemma coord_zero_of_pow_mul_card_evenCoordIter_eq {q m : ℕ} {𝒢 : Finset (Fin m → ℕ)}
    (h𝒢 : IsMultisetEventown (2 * q) 𝒢) {k : ℕ} (hk : k ≤ m)
    (hpos : 0 < #(evenCoordIter q k 𝒢))
    (heq : #𝒢 = (q + 1) ^ k * #(evenCoordIter q k 𝒢)) :
    ∀ i : Fin m, i.val < k → ∀ x ∈ evenCoordIter q k 𝒢, x i = 0 := by
  induction k with
  | zero => intro _ hi; omega
  | succ k ih =>
    have hkm : k < m := by omega
    have hle1 : #𝒢 ≤ (q + 1) ^ k * #(evenCoordIter q k 𝒢) := by
      simpa using pow_mul_card_evenCoordIter_mono h𝒢 (Nat.zero_le k) (by omega)
    have hle2 := pow_mul_card_evenCoordIter_mono h𝒢 (show k ≤ k + 1 by omega) hk
    have hmid_eq : (q + 1) ^ k * #(evenCoordIter q k 𝒢) =
        (q + 1) ^ (k + 1) * #(evenCoordIter q (k + 1) 𝒢) := by omega
    have hpow_pos : 0 < (q + 1) ^ k := Nat.pos_of_ne_zero (pow_ne_zero k (by omega))
    have hstep_eq : #(evenCoordIter q k 𝒢) = (q + 1) * #(evenCoordIter q (k + 1) 𝒢) :=
      Nat.eq_of_mul_eq_mul_left hpow_pos (by rw [hmid_eq, pow_succ, mul_assoc])
    have hk_pos : 0 < #(evenCoordIter q k 𝒢) := hstep_eq ▸ Nat.mul_pos (by omega) hpos
    have hTe_ge := oddBaseTuples_le_evenBaseTuples_of_card_eq
      (isMultisetEventown_evenCoordIter h𝒢 k) (by rwa [← evenCoordIter_succ_of_lt q hkm])
      (by rwa [← evenCoordIter_succ_of_lt q hkm])
    have ih' := ih (by omega) hk_pos (by omega)
    intro i hi x hx; rw [evenCoordIter_succ_of_lt q hkm] at hx
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with hij | hlt
    · have hij' : i = ⟨k, hkm⟩ := Fin.ext hij
      rw [hij']; rw [evenCoordStep_def] at hx; simp only [hTe_ge, ↓reduceIte] at hx
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx; simp
    · have hne : i ≠ ⟨k, hkm⟩ := fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega
      exact Finset.mem_singleton.mp (coord_mem_evenCoordStep_of_ne hne
        (fun y hy ↦ Finset.mem_singleton.mpr (ih' i hlt y hy)) x hx)

private lemma card_lt_pow_of_odd_inter {q n : ℕ} {ℋ : Finset (Fin n → ℕ)}
    (hbnd : ∀ u ∈ ℋ, ∀ i, u i ≤ 2 * q)
    (hodd : ∀ u ∈ ℋ, ∀ v ∈ ℋ, Odd (multisetInterCard u v)) :
    #ℋ < (q + 1) ^ n := by
  by_contra hge
  have hle_card : (q + 1) ^ n ≤ #ℋ := not_lt.mp hge
  have hpow_pos : 0 < (q + 1) ^ n := Nat.pos_of_ne_zero (pow_ne_zero n (by omega))
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (lt_of_lt_of_le hpow_pos hle_card)
  have h1le : 1 ≤ 2 * q := by
    rcases eq_or_ne q 0 with rfl | _
    · have ho := hodd u₀ hu₀ u₀ hu₀
      have hzero : multisetInterCard u₀ u₀ = 0 := by
        rw [multisetInterCard_self]
        exact Finset.sum_eq_zero fun i _ ↦ by have := hbnd u₀ hu₀ i; omega
      rw [hzero] at ho; exact absurd ho (by simp)
    · omega
  let 𝒦 : Finset (Fin (n + 1) → ℕ) := ℋ.image (insertCoord (Fin.last n) 1)
  have h𝒦 : IsMultisetEventown (2 * q) 𝒦 :=
    isMultisetEventown_image_insertCoord h1le hbnd fun u hu v hv ↦ by
      rw [Nat.even_iff]; have ho := Nat.odd_iff.mp (hodd u hu v hv); omega
  have hcard𝒦 : #𝒦 = #ℋ := Finset.card_image_of_injective _ (insertCoord_injective (Fin.last n) 1)
  have hlast : ∀ k ≤ n, ∀ x ∈ evenCoordIter q k 𝒦, x (Fin.last n) = 1 := by
    intro k; induction k with
    | zero => intro _ x hx; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx; simp
    | succ k ih =>
      intro hk x hx; have hkn : k < n + 1 := by omega
      rw [evenCoordIter_succ_of_lt q hkn] at hx
      have hne : Fin.last n ≠ ⟨k, hkn⟩ := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp at hv; omega
      exact Finset.mem_singleton.mp (coord_mem_evenCoordStep_of_ne hne
        (fun y hy ↦ Finset.mem_singleton.mpr (ih (by omega) y hy)) x hx)
  have hiter_le_one : #(evenCoordIter q n 𝒦) ≤ 1 := by
    refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_; ext i
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp i.isLt) with hilast | hilt
    · have hi_eq : i = Fin.last n := Fin.ext hilast
      rw [hi_eq, hlast n le_rfl x hx, hlast n le_rfl y hy]
    · obtain ⟨c, hc⟩ := exists_const_coord_evenCoordIter q 𝒦 n i hilt; rw [hc x hx, hc y hy]
  have hub : #𝒦 ≤ (q + 1) ^ n * #(evenCoordIter q n 𝒦) := by
    simpa using pow_mul_card_evenCoordIter_mono h𝒦 (Nat.zero_le n) (Nat.le_succ n)
  have hiter_eq_one : #(evenCoordIter q n 𝒦) = 1 := by
    have hmul_le := Nat.mul_le_mul_left ((q + 1) ^ n) hiter_le_one
    rcases eq_or_ne #(evenCoordIter q n 𝒦) 0 with h0 | _
    · rw [h0, mul_zero] at hub; omega
    · omega
  have h𝒦_eq : #𝒦 = (q + 1) ^ n * #(evenCoordIter q n 𝒦) := by
    have : #𝒦 ≤ (q + 1) ^ n := by simpa [hiter_eq_one] using hub
    rw [hiter_eq_one, mul_one]; omega
  have hzero := coord_zero_of_pow_mul_card_evenCoordIter_eq h𝒦 (Nat.le_succ n) (by omega) h𝒦_eq
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < #(evenCoordIter q n 𝒦) by omega)
  have hev := (isMultisetEventown_evenCoordIter h𝒦 n).even_sum hx
  have hsum : ∑ i : Fin (n + 1), x i = 1 := by
    rw [Fin.sum_univ_castSucc, hlast n le_rfl x hx,
      Finset.sum_eq_zero (fun i _ ↦ hzero (Fin.castSucc i) i.isLt x hx), zero_add]
  rw [hsum] at hev; exact absurd hev (by simp)

/-- Any `(2 * q)`-bounded multiset Eventown family on `Fin n` of maximum cardinality `(q + 1) ^ n`
coincides with `evenExtremalFamily q n`. -/
theorem eq_evenExtremalFamily_of_card_eq {q n : ℕ} {ℱ : Finset (Fin n → ℕ)}
    (hℱ : IsMultisetEventown (2 * q) ℱ) (hcard : #ℱ = (q + 1) ^ n) :
    ℱ = evenExtremalFamily q n := by
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [card_evenExtremalFamily, hcard])
  rw [mem_evenExtremalFamily]; intro j
  have hxbnd := (isMultisetEventown_iff.mp hℱ).1 x hx
  rw [mem_evenMults]; refine ⟨hxbnd j, ?_⟩; by_contra hnot_even
  have hu_bnd : removeCoord j x ∈ boundedMultisetVecs (2 * q) (n - 1) :=
    mem_boundedMultisetVecs.mpr (removeCoord_le_of_le hxbnd)
  have hxj_mem : x j ∈ oddExts (2 * q) j ℱ (removeCoord j x) :=
    mem_oddExts.mpr ⟨hxbnd j, by simpa using hx, Nat.not_even_iff_odd.mp hnot_even⟩
  have hb_pos : 1 ≤ maxOddExts (2 * q) j ℱ :=
    le_trans (Finset.card_pos.mpr ⟨x j, hxj_mem⟩) (card_oddExts_le_maxOddExts j ℱ hu_bnd)
  have hTe_le := (isMultisetEventown_evenBaseTuples hℱ j).card_le_even
  have hTo_lt : #(oddBaseTuples (2 * q) j ℱ) < (q + 1) ^ (n - 1) :=
    card_lt_pow_of_odd_inter (fun _ hu ↦ (mem_oddBaseTuples.mp hu).1)
      (fun _ hu _ hv ↦ odd_multisetInterCard_of_mem_oddBaseTuples hℱ hu hv)
  have hslice := card_le_maxEvenExts_mul_add_maxOddExts_mul hℱ j
  have hab := maxEvenExts_add_maxOddExts_le_even hℱ j
  have hn : (n - 1) + 1 = n := by have := j.isLt; omega
  have hpow : (q + 1) ^ n = (q + 1) * (q + 1) ^ (n - 1) := by conv_lhs => rw [← hn, pow_succ']
  have ha_mul := Nat.mul_le_mul_left (maxEvenExts (2 * q) j ℱ) hTe_le
  have hb_mul := Nat.mul_lt_mul_of_pos_left hTo_lt hb_pos
  have hab_mul := Nat.mul_le_mul_right ((q + 1) ^ (n - 1)) hab
  rw [add_mul] at hab_mul; omega

/-- Characterization of extremal `(2 * q)`-bounded multiset Eventown families on `Fin n`: a family
`ℱ` is `(2 * q)`-bounded Eventown of size `(q + 1) ^ n` if and only if
`ℱ = evenExtremalFamily q n`. -/
theorem isMultisetEventown_and_card_eq_even_iff {q n : ℕ} {ℱ : Finset (Fin n → ℕ)} :
    (IsMultisetEventown (2 * q) ℱ ∧ #ℱ = (q + 1) ^ n) ↔ ℱ = evenExtremalFamily q n :=
  ⟨fun ⟨hℱ, hcard⟩ ↦ eq_evenExtremalFamily_of_card_eq hℱ hcard,
   fun h ↦ h ▸ ⟨isMultisetEventown_evenExtremalFamily q n, card_evenExtremalFamily q n⟩⟩

end EvenReduction

/-! ### Case II coordinate transformation and backward-step rigidity for odd `m = 2q + 1` -/

section OddReduction

/-- Single-coordinate transformation in coordinate `j` for an odd multiplicity bound `2 * q + 1`,
producing an Eventown family of at least the same cardinality whose `j`-th coordinates lie in
`allowedEven q` or `allowedOdd q`. -/
def oddCoordStep (q : ℕ) {n : ℕ} (j : Fin n) (ℱ : Finset (Fin n → ℕ)) : Finset (Fin n → ℕ) :=
  if #ℱ ≤ (q + 1) *
      max #(evenBaseTuples (2 * q + 1) j ℱ) #(oddBaseTuples (2 * q + 1) j ℱ) then
    if #(oddBaseTuples (2 * q + 1) j ℱ) ≤ #(evenBaseTuples (2 * q + 1) j ℱ) then
      (evenMults q ×ˢ evenBaseTuples (2 * q + 1) j ℱ).image fun su ↦ insertCoord j su.1 su.2
    else
      (oddMults q ×ˢ oddBaseTuples (2 * q + 1) j ℱ).image fun tv ↦ insertCoord j tv.1 tv.2
  else
    if #(oddBaseTuples (2 * q + 1) j ℱ) ≤ #(evenBaseTuples (2 * q + 1) j ℱ) then
      ((evenMults q ×ˢ evenBaseTuples (2 * q + 1) j ℱ).image fun su ↦ insertCoord j su.1 su.2) ∪
        ((oddBaseTuples (2 * q + 1) j ℱ).image (insertCoord j (2 * q + 1)))
    else
      ((evenBaseTuples (2 * q + 1) j ℱ).image (insertCoord j 0)) ∪
        ((oddMults q ×ˢ oddBaseTuples (2 * q + 1) j ℱ).image fun tv ↦ insertCoord j tv.1 tv.2)

lemma oddCoordStep_def (q : ℕ) {n : ℕ} (j : Fin n) (ℱ : Finset (Fin n → ℕ)) :
    oddCoordStep q j ℱ =
      if #ℱ ≤ (q + 1) *
          max #(evenBaseTuples (2 * q + 1) j ℱ) #(oddBaseTuples (2 * q + 1) j ℱ) then
        if #(oddBaseTuples (2 * q + 1) j ℱ) ≤ #(evenBaseTuples (2 * q + 1) j ℱ) then
          (evenMults q ×ˢ evenBaseTuples (2 * q + 1) j ℱ).image fun su ↦ insertCoord j su.1 su.2
        else
          (oddMults q ×ˢ oddBaseTuples (2 * q + 1) j ℱ).image fun tv ↦ insertCoord j tv.1 tv.2
      else
        if #(oddBaseTuples (2 * q + 1) j ℱ) ≤ #(evenBaseTuples (2 * q + 1) j ℱ) then
          ((evenMults q ×ˢ evenBaseTuples (2 * q + 1) j ℱ).image fun su ↦
              insertCoord j su.1 su.2) ∪
            ((oddBaseTuples (2 * q + 1) j ℱ).image (insertCoord j (2 * q + 1)))
        else
          ((evenBaseTuples (2 * q + 1) j ℱ).image (insertCoord j 0)) ∪
            ((oddMults q ×ˢ oddBaseTuples (2 * q + 1) j ℱ).image fun tv ↦
              insertCoord j tv.1 tv.2) := by rfl

/-- Iterated coordinate transformation across the first `k` coordinates for an odd multiplicity
bound `2 * q + 1`. -/
def oddCoordIter (q : ℕ) {n : ℕ} : ℕ → Finset (Fin n → ℕ) → Finset (Fin n → ℕ)
  | 0, ℱ => ℱ
  | k + 1, ℱ =>
    if hk : k < n then oddCoordStep q ⟨k, hk⟩ (oddCoordIter q k ℱ) else oddCoordIter q k ℱ

@[simp] lemma oddCoordIter_zero (q : ℕ) {n : ℕ} (ℱ : Finset (Fin n → ℕ)) :
    oddCoordIter q 0 ℱ = ℱ := by rfl

lemma oddCoordIter_succ_of_lt (q : ℕ) {n k : ℕ} (hk : k < n) (ℱ : Finset (Fin n → ℕ)) :
    oddCoordIter q (k + 1) ℱ = oddCoordStep q ⟨k, hk⟩ (oddCoordIter q k ℱ) := by
  simp [oddCoordIter, hk]

lemma oddCoordIter_of_ge (q : ℕ) {n k : ℕ} (hk : n ≤ k) (ℱ : Finset (Fin n → ℕ)) :
    oddCoordIter q k ℱ = oddCoordIter q n ℱ := by
  induction k with
  | zero => obtain rfl : n = 0 := by omega
            rfl
  | succ d ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt; · rfl
    have hnot : ¬ d < n := by omega
    simpa [oddCoordIter, hnot] using ih (by omega)

private lemma card_prod_image_insertCoord (S : Finset ℕ) {n : ℕ} (j : Fin n)
    (T : Finset (Fin (n - 1) → ℕ)) :
    #((S ×ˢ T).image fun su ↦ insertCoord j su.1 su.2) = #S * #T := by
  rw [Finset.card_image_of_injective _ (fun a b h ↦
    Prod.ext (insertCoord_inj.mp h).1 (insertCoord_inj.mp h).2), Finset.card_product]

private lemma single_prod_image_insertCoord (c : ℕ) {n : ℕ} (j : Fin n)
    (T : Finset (Fin (n - 1) → ℕ)) :
    (({c} : Finset ℕ) ×ˢ T).image (fun su ↦ insertCoord j su.1 su.2) =
      T.image (insertCoord j c) := by
  ext x; simp

private lemma slice_le_weighted_sum {q a b x y : ℕ} (hsum : a + b = q + 2) (ha : a ≤ q + 1)
    (hle : y ≤ x) : a * x + b * y ≤ (q + 1) * x + y := by
  have hx : x = y + (x - y) := (Nat.add_sub_of_le hle).symm
  calc
    a * x + b * y = a * (y + (x - y)) + b * y := by conv_lhs => rw [hx]
    _ = a * (x - y) + (a + b) * y := by ring
    _ ≤ (q + 1) * (x - y) + (q + 2) * y := by
      rw [hsum]; exact add_le_add (Nat.mul_le_mul_right _ ha) le_rfl
    _ = (q + 1) * (y + (x - y)) + y := by ring
    _ = (q + 1) * x + y := by rw [← hx]

private lemma slice_lt_weighted_sum {q a b x y : ℕ} (hsum : a + b = q + 2) (ha : a ≤ q)
    (hlt : y < x) : a * x + b * y < (q + 1) * x + y := by
  have hx : x = y + (x - y) := (Nat.add_sub_of_le (le_of_lt hlt)).symm
  calc
    a * x + b * y = a * (y + (x - y)) + b * y := by conv_lhs => rw [hx]
    _ = a * (x - y) + (a + b) * y := by ring
    _ < (q + 1) * (x - y) + (q + 2) * y := by
      rw [hsum]; exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right (by omega) (by omega)) _
    _ = (q + 1) * (y + (x - y)) + y := by ring
    _ = (q + 1) * x + y := by rw [← hx]

private lemma isMultisetEventown_evenMults_prod {q n : ℕ} {ℱ : Finset (Fin n → ℕ)}
    (hℱ : IsMultisetEventown (2 * q + 1) ℱ) (j : Fin n) :
    IsMultisetEventown (2 * q + 1)
      ((evenMults q ×ˢ evenBaseTuples (2 * q + 1) j ℱ).image fun su ↦
        insertCoord j su.1 su.2) :=
  isMultisetEventown_prod_insertCoord
    (fun _ hs ↦ (mem_evenMults.mp hs).1.trans (Nat.le_succ _))
    (fun _ hu ↦ (mem_evenBaseTuples.mp hu).1) fun s₁ hs₁ u₁ hu₁ s₂ hs₂ u₂ hu₂ ↦ by
      refine Even.add ?_ (even_multisetInterCard_of_mem_evenBaseTuples hℱ hu₁ hu₂)
      rcases le_total s₁ s₂ with h | h <;>
        [simpa [min_eq_left h] using (mem_evenMults.mp hs₁).2;
         simpa [min_eq_right h] using (mem_evenMults.mp hs₂).2]

private lemma isMultisetEventown_oddMults_prod {q n : ℕ} {ℱ : Finset (Fin n → ℕ)}
    (hℱ : IsMultisetEventown (2 * q + 1) ℱ) (j : Fin n) :
    IsMultisetEventown (2 * q + 1)
      ((oddMults q ×ˢ oddBaseTuples (2 * q + 1) j ℱ).image fun tv ↦
        insertCoord j tv.1 tv.2) :=
  isMultisetEventown_prod_insertCoord (fun _ ht ↦ (mem_oddMults.mp ht).1)
    (fun _ hv ↦ (mem_oddBaseTuples.mp hv).1) fun t₁ ht₁ v₁ hv₁ t₂ ht₂ v₂ hv₂ ↦ by
      rw [Nat.even_iff]
      have hmin : Odd (min t₁ t₂) := by
        rcases le_total t₁ t₂ with h | h <;>
          [simpa [min_eq_left h] using (mem_oddMults.mp ht₁).2;
           simpa [min_eq_right h] using (mem_oddMults.mp ht₂).2]
      have hm := Nat.odd_iff.mp hmin
      have huv := Nat.odd_iff.mp (odd_multisetInterCard_of_mem_oddBaseTuples hℱ hv₁ hv₂); omega

private lemma prod_union_eventown_and_card {q n : ℕ} {ℱ : Finset (Fin n → ℕ)}
    (hℱ : IsMultisetEventown (2 * q + 1) ℱ) (j : Fin n) {Se So : Finset ℕ}
    (hSe : Se ⊆ evenMults q) (hSo : So ⊆ oddMults q) (hord : ∀ s ∈ Se, ∀ t ∈ So, s ≤ t)
    (hsum : maxEvenExts (2 * q + 1) j ℱ + maxOddExts (2 * q + 1) j ℱ = q + 2) :
    let 𝒢 := ((Se ×ˢ evenBaseTuples (2 * q + 1) j ℱ).image fun su ↦ insertCoord j su.1 su.2) ∪
      ((So ×ˢ oddBaseTuples (2 * q + 1) j ℱ).image fun tv ↦ insertCoord j tv.1 tv.2)
    IsMultisetEventown (2 * q + 1) 𝒢 ∧
      #𝒢 = #Se * #(evenBaseTuples (2 * q + 1) j ℱ) + #So * #(oddBaseTuples (2 * q + 1) j ℱ) := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, _, _, hcross⟩ :=
    exists_threshold_of_maxEvenExts_add_maxOddExts_eq hℱ j hsum
  have hE := (isMultisetEventown_evenMults_prod hℱ j).mono le_rfl
    (Finset.image_subset_image (Finset.product_subset_product_left hSe))
  have hO := (isMultisetEventown_oddMults_prod hℱ j).mono le_rfl
    (Finset.image_subset_image (Finset.product_subset_product_left hSo))
  have hdisj : Disjoint
      ((Se ×ˢ evenBaseTuples (2 * q + 1) j ℱ).image fun su ↦ insertCoord j su.1 su.2)
      ((So ×ˢ oddBaseTuples (2 * q + 1) j ℱ).image fun tv ↦ insertCoord j tv.1 tv.2) := by
    refine Finset.disjoint_left.mpr fun _ hxE hxO ↦ ?_
    obtain ⟨⟨_, _⟩, hsu, rfl⟩ := Finset.mem_image.mp hxE
    obtain ⟨⟨_, _⟩, htv, hv⟩ := Finset.mem_image.mp hxO
    have hse := (mem_evenMults.mp (hSe (Finset.mem_product.mp hsu).1)).2
    have hto := (mem_oddMults.mp (hSo (Finset.mem_product.mp htv).1)).2
    rw [(insertCoord_inj.mp hv).1] at hto; exact Nat.not_odd_iff_even.mpr hse hto
  refine ⟨isMultisetEventown_union_of_cross hE hO fun x hxE y hyO ↦ ?_, ?_⟩
  · obtain ⟨⟨s, u⟩, hsu, rfl⟩ := Finset.mem_image.mp hxE
    obtain ⟨⟨t, v⟩, htv, rfl⟩ := Finset.mem_image.mp hyO
    obtain ⟨hs, hu⟩ := Finset.mem_product.mp hsu; obtain ⟨ht, hv⟩ := Finset.mem_product.mp htv
    rw [multisetInterCard_insertCoord, min_eq_left (hord s hs t ht)]
    exact (mem_evenMults.mp (hSe hs)).2.add (hcross u hu v hv)
  · rw [Finset.card_union_of_disjoint hdisj, card_prod_image_insertCoord,
      card_prod_image_insertCoord]

private lemma baseTuples_prod_union (q : ℕ) {n : ℕ} (j : Fin n) (ℱ : Finset (Fin n → ℕ))
    {Se So : Finset ℕ} (hSe : Se ⊆ evenMults q) (hSo : So ⊆ oddMults q)
    (hSe_ne : Se.Nonempty) (hSo_ne : So.Nonempty) :
    let 𝒢 := ((Se ×ˢ evenBaseTuples (2 * q + 1) j ℱ).image fun su ↦ insertCoord j su.1 su.2) ∪
      ((So ×ˢ oddBaseTuples (2 * q + 1) j ℱ).image fun tv ↦ insertCoord j tv.1 tv.2)
    evenBaseTuples (2 * q + 1) j 𝒢 = evenBaseTuples (2 * q + 1) j ℱ ∧
      oddBaseTuples (2 * q + 1) j 𝒢 = oddBaseTuples (2 * q + 1) j ℱ := by
  dsimp only; obtain ⟨s₀, hs₀⟩ := hSe_ne; obtain ⟨t₀, ht₀⟩ := hSo_ne; refine ⟨?_, ?_⟩
  · ext u; rw [mem_evenBaseTuples]
    refine ⟨fun ⟨_, s, hs⟩ ↦ ?_, fun hu ↦ ⟨(mem_evenBaseTuples.mp hu).1, s₀, ?_⟩⟩
    · obtain ⟨_, hmem, hse⟩ := mem_evenExts.mp hs
      rcases Finset.mem_union.mp hmem with hE | hO
      · obtain ⟨⟨_, _⟩, hsu', heq⟩ := Finset.mem_image.mp hE
        exact (insertCoord_inj.mp heq).2 ▸ (Finset.mem_product.mp hsu').2
      · obtain ⟨⟨_, _⟩, htv', heq⟩ := Finset.mem_image.mp hO
        have hto := (mem_oddMults.mp (hSo (Finset.mem_product.mp htv').1)).2
        rw [(insertCoord_inj.mp heq).1] at hto; exact absurd hto (Nat.not_odd_iff_even.mpr hse)
    · obtain ⟨hs₀_le, hs₀_ev⟩ := mem_evenMults.mp (hSe hs₀)
      exact mem_evenExts.mpr ⟨hs₀_le.trans (Nat.le_succ _), Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(s₀, u), Finset.mem_product.mpr ⟨hs₀, hu⟩, rfl⟩), hs₀_ev⟩
  · ext v; rw [mem_oddBaseTuples]
    refine ⟨fun ⟨_, t, ht⟩ ↦ ?_, fun hv ↦ ⟨(mem_oddBaseTuples.mp hv).1, t₀, ?_⟩⟩
    · obtain ⟨_, hmem, hto⟩ := mem_oddExts.mp ht
      rcases Finset.mem_union.mp hmem with hE | hO
      · obtain ⟨⟨_, _⟩, hsu', heq⟩ := Finset.mem_image.mp hE
        have hse := (mem_evenMults.mp (hSe (Finset.mem_product.mp hsu').1)).2
        rw [(insertCoord_inj.mp heq).1] at hse; exact absurd hto (Nat.not_odd_iff_even.mpr hse)
      · obtain ⟨⟨_, _⟩, htv', heq⟩ := Finset.mem_image.mp hO
        exact (insertCoord_inj.mp heq).2 ▸ (Finset.mem_product.mp htv').2
    · obtain ⟨ht₀_le, ht₀_od⟩ := mem_oddMults.mp (hSo ht₀)
      exact mem_oddExts.mpr ⟨ht₀_le, Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(t₀, v), Finset.mem_product.mpr ⟨ht₀, hv⟩, rfl⟩), ht₀_od⟩

/-- Adjoining the zero vector to `oddMults q ×ˢ oddBaseTuples (2 * q + 1) j ℱ` (inserted at
coordinate `j`) yields a `(2 * q + 1)`-bounded Eventown family of cardinality
`(q + 1) * #(oddBaseTuples (2 * q + 1) j ℱ) + 1`. -/
theorem isMultisetEventown_insert_zero_oddMults {q n : ℕ} {ℱ : Finset (Fin n → ℕ)}
    (hℱ : IsMultisetEventown (2 * q + 1) ℱ) (j : Fin n) :
    IsMultisetEventown (2 * q + 1)
      (insert (0 : Fin n → ℕ)
        ((oddMults q ×ˢ oddBaseTuples (2 * q + 1) j ℱ).image fun tv ↦ insertCoord j tv.1 tv.2)) ∧
    #(insert (0 : Fin n → ℕ)
        ((oddMults q ×ˢ oddBaseTuples (2 * q + 1) j ℱ).image fun tv ↦ insertCoord j tv.1 tv.2)) =
      (q + 1) * #(oddBaseTuples (2 * q + 1) j ℱ) + 1 := by
  let O := (oddMults q ×ˢ oddBaseTuples (2 * q + 1) j ℱ).image fun tv ↦ insertCoord j tv.1 tv.2
  have h0_notMem : (0 : Fin n → ℕ) ∉ O := fun h0 ↦ by
    obtain ⟨⟨t, _⟩, htv, heq⟩ := Finset.mem_image.mp h0
    have ht_odd := (mem_oddMults.mp (Finset.mem_product.mp htv).1).2
    have ht0 : t = 0 := by simpa using congrFun heq j
    rw [ht0] at ht_odd; exact absurd ht_odd (by simp)
  have heq_union : insert (0 : Fin n → ℕ) O = {(0 : Fin n → ℕ)} ∪ O := by ext z; simp
  refine ⟨heq_union ▸ isMultisetEventown_union_of_cross
    (isMultisetEventown_singleton_zero (2 * q + 1) n) (isMultisetEventown_oddMults_prod hℱ j)
    (fun x hx _ _ ↦ by rw [Finset.mem_singleton.mp hx]; simp), ?_⟩
  rw [Finset.card_insert_of_notMem h0_notMem, card_prod_image_insertCoord, card_oddMults]

/-- When `maxEvenExts (2 * q + 1) j ℱ + maxOddExts (2 * q + 1) j ℱ = q + 2`, combining all
`evenMults q`-extensions of `evenBaseTuples (2 * q + 1) j ℱ` with the `(2 * q + 1)`-extensions of
`oddBaseTuples (2 * q + 1) j ℱ` yields a `(2 * q + 1)`-bounded Eventown family of cardinality
`(q + 1) * #(evenBaseTuples (2 * q + 1) j ℱ) + #(oddBaseTuples (2 * q + 1) j ℱ)`. -/
theorem isMultisetEventown_union_max_of_sum_eq {q n : ℕ} {ℱ : Finset (Fin n → ℕ)}
    (hℱ : IsMultisetEventown (2 * q + 1) ℱ) (j : Fin n)
    (hsum : maxEvenExts (2 * q + 1) j ℱ + maxOddExts (2 * q + 1) j ℱ = q + 2) :
    IsMultisetEventown (2 * q + 1)
      (((evenMults q ×ˢ evenBaseTuples (2 * q + 1) j ℱ).image fun su ↦ insertCoord j su.1 su.2) ∪
        ((oddBaseTuples (2 * q + 1) j ℱ).image (insertCoord j (2 * q + 1)))) ∧
    #(((evenMults q ×ˢ evenBaseTuples (2 * q + 1) j ℱ).image fun su ↦ insertCoord j su.1 su.2) ∪
        ((oddBaseTuples (2 * q + 1) j ℱ).image (insertCoord j (2 * q + 1)))) =
      (q + 1) * #(evenBaseTuples (2 * q + 1) j ℱ) + #(oddBaseTuples (2 * q + 1) j ℱ) := by
  have h := prod_union_eventown_and_card hℱ j (Finset.Subset.refl _)
    (Finset.singleton_subset_iff.mpr (mem_oddMults.mpr ⟨le_rfl, ⟨q, rfl⟩⟩))
    (fun s hs t ht ↦ by
      rw [Finset.mem_singleton.mp ht]; exact (mem_evenMults.mp hs).1.trans (by omega))
    hsum
  simpa only [single_prod_image_insertCoord, Finset.card_singleton, one_mul, card_evenMults] using h

private lemma isMultisetEventown_union_zero_of_sum_eq {q n : ℕ} {ℱ : Finset (Fin n → ℕ)}
    (hℱ : IsMultisetEventown (2 * q + 1) ℱ) (j : Fin n)
    (hsum : maxEvenExts (2 * q + 1) j ℱ + maxOddExts (2 * q + 1) j ℱ = q + 2) :
    IsMultisetEventown (2 * q + 1)
      (((evenBaseTuples (2 * q + 1) j ℱ).image (insertCoord j 0)) ∪
        ((oddMults q ×ˢ oddBaseTuples (2 * q + 1) j ℱ).image fun tv ↦ insertCoord j tv.1 tv.2)) ∧
    #(((evenBaseTuples (2 * q + 1) j ℱ).image (insertCoord j 0)) ∪
        ((oddMults q ×ˢ oddBaseTuples (2 * q + 1) j ℱ).image fun tv ↦ insertCoord j tv.1 tv.2)) =
      #(evenBaseTuples (2 * q + 1) j ℱ) + (q + 1) * #(oddBaseTuples (2 * q + 1) j ℱ) := by
  have h := prod_union_eventown_and_card hℱ j
    (Finset.singleton_subset_iff.mpr (mem_evenMults.mpr ⟨Nat.zero_le _, Even.zero⟩))
    (Finset.Subset.refl _)
    (fun s hs t _ ↦ by rw [Finset.mem_singleton.mp hs]; exact Nat.zero_le t) hsum
  simpa only [single_prod_image_insertCoord, Finset.card_singleton, one_mul, card_oddMults] using h

private lemma sum_maxExts_eq_of_not_le {q n : ℕ} {ℱ : Finset (Fin n → ℕ)}
    (hℱ : IsMultisetEventown (2 * q + 1) ℱ) {j : Fin n}
    (hgt : ¬ #ℱ ≤ (q + 1) *
      max #(evenBaseTuples (2 * q + 1) j ℱ) #(oddBaseTuples (2 * q + 1) j ℱ)) :
    maxEvenExts (2 * q + 1) j ℱ + maxOddExts (2 * q + 1) j ℱ = q + 2 := by
  let M := max #(evenBaseTuples (2 * q + 1) j ℱ) #(oddBaseTuples (2 * q + 1) j ℱ)
  have hlt : (q + 1) * M <
      (maxEvenExts (2 * q + 1) j ℱ + maxOddExts (2 * q + 1) j ℱ) * M := calc
    (q + 1) * M < #ℱ := not_le.mp hgt
    _ ≤ maxEvenExts (2 * q + 1) j ℱ * #(evenBaseTuples (2 * q + 1) j ℱ) +
        maxOddExts (2 * q + 1) j ℱ * #(oddBaseTuples (2 * q + 1) j ℱ) :=
      card_le_maxEvenExts_mul_add_maxOddExts_mul hℱ j
    _ ≤ maxEvenExts (2 * q + 1) j ℱ * M + maxOddExts (2 * q + 1) j ℱ * M :=
      add_le_add (Nat.mul_le_mul_left _ (le_max_left _ _))
        (Nat.mul_le_mul_left _ (le_max_right _ _))
    _ = (maxEvenExts (2 * q + 1) j ℱ + maxOddExts (2 * q + 1) j ℱ) * M := (add_mul _ _ M).symm
  have hgt_sum : q + 1 < maxEvenExts (2 * q + 1) j ℱ + maxOddExts (2 * q + 1) j ℱ := by
    by_contra hle; exact not_le_of_gt hlt (Nat.mul_le_mul_right M (not_lt.mp hle))
  have hle_sum := maxEvenExts_add_maxOddExts_le_odd hℱ j; omega

/-- For any `(2 * q + 1)`-bounded Eventown family `ℱ`, `oddCoordStep q j ℱ` is again a
`(2 * q + 1)`-bounded Eventown family. -/
theorem isMultisetEventown_oddCoordStep {q n : ℕ} {ℱ : Finset (Fin n → ℕ)}
    (hℱ : IsMultisetEventown (2 * q + 1) ℱ) (j : Fin n) :
    IsMultisetEventown (2 * q + 1) (oddCoordStep q j ℱ) := by
  rw [oddCoordStep_def]; split_ifs with hle
  · exact isMultisetEventown_evenMults_prod hℱ j
  · exact isMultisetEventown_oddMults_prod hℱ j
  · exact (isMultisetEventown_union_max_of_sum_eq hℱ j (sum_maxExts_eq_of_not_le hℱ hle)).1
  · exact (isMultisetEventown_union_zero_of_sum_eq hℱ j (sum_maxExts_eq_of_not_le hℱ hle)).1

/-- A single odd-`m` coordinate transformation step never decreases the cardinality of an Eventown
family. -/
theorem card_le_card_oddCoordStep {q n : ℕ} {ℱ : Finset (Fin n → ℕ)}
    (hℱ : IsMultisetEventown (2 * q + 1) ℱ) (j : Fin n) :
    #ℱ ≤ #(oddCoordStep q j ℱ) := by
  rw [oddCoordStep_def]; split_ifs with hle hTeTo₁ hTeTo₂
  · rw [card_prod_image_insertCoord, card_evenMults]; rwa [max_eq_left hTeTo₁] at hle
  · rw [card_prod_image_insertCoord, card_oddMults]; rwa [max_eq_right (le_of_not_ge hTeTo₁)] at hle
  · have hsum := sum_maxExts_eq_of_not_le hℱ hle
    rw [(isMultisetEventown_union_max_of_sum_eq hℱ j hsum).2]
    obtain ⟨_, hb1, _⟩ := exists_threshold_of_maxEvenExts_add_maxOddExts_eq hℱ j hsum
    exact (card_le_maxEvenExts_mul_add_maxOddExts_mul hℱ j).trans
      (slice_le_weighted_sum hsum (by omega) hTeTo₂)
  · have hsum := sum_maxExts_eq_of_not_le hℱ hle
    rw [(isMultisetEventown_union_zero_of_sum_eq hℱ j hsum).2]
    obtain ⟨ha1, _, _⟩ := exists_threshold_of_maxEvenExts_add_maxOddExts_eq hℱ j hsum
    refine (card_le_maxEvenExts_mul_add_maxOddExts_mul hℱ j).trans ?_
    have hle_sw := slice_le_weighted_sum
      (show maxOddExts (2 * q + 1) j ℱ + maxEvenExts (2 * q + 1) j ℱ = q + 2 by omega)
      (by omega) (le_of_not_ge hTeTo₂)
    omega

/-- After applying `oddCoordStep q j ℱ`, all members take values in `allowedEven q` at coordinate
`j` or all take values in `allowedOdd q` at coordinate `j`. -/
theorem allowed_coord_oddCoordStep (q : ℕ) {n : ℕ} (j : Fin n) (ℱ : Finset (Fin n → ℕ)) :
    (∀ x ∈ oddCoordStep q j ℱ, x j ∈ allowedEven q) ∨
      (∀ x ∈ oddCoordStep q j ℱ, x j ∈ allowedOdd q) := by
  rw [oddCoordStep_def]; split_ifs
  · refine Or.inl fun _ hx ↦ ?_; obtain ⟨⟨_, _⟩, hsu, rfl⟩ := Finset.mem_image.mp hx
    rw [insertCoord_self]; exact mem_allowedEven.mpr (Or.inr (Finset.mem_product.mp hsu).1)
  · refine Or.inr fun _ hx ↦ ?_; obtain ⟨⟨_, _⟩, htv, rfl⟩ := Finset.mem_image.mp hx
    rw [insertCoord_self]; exact mem_allowedOdd.mpr (Or.inr (Finset.mem_product.mp htv).1)
  · refine Or.inl fun x hx ↦ (Finset.mem_union.mp hx).elim (fun hxE ↦ ?_) (fun hxO ↦ ?_)
    · obtain ⟨⟨_, _⟩, hsu, rfl⟩ := Finset.mem_image.mp hxE
      rw [insertCoord_self]; exact mem_allowedEven.mpr (Or.inr (Finset.mem_product.mp hsu).1)
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hxO; simp
  · refine Or.inr fun x hx ↦ (Finset.mem_union.mp hx).elim (fun hxE ↦ ?_) (fun hxO ↦ ?_)
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hxE; simp
    · obtain ⟨⟨_, _⟩, htv, rfl⟩ := Finset.mem_image.mp hxO
      rw [insertCoord_self]; exact mem_allowedOdd.mpr (Or.inr (Finset.mem_product.mp htv).1)

/-- `oddCoordStep q j ℱ` preserves any coordinatewise membership condition in coordinates
`i ≠ j`. -/
theorem coord_mem_oddCoordStep_of_ne {q n : ℕ} {ℱ : Finset (Fin n → ℕ)}
    {i j : Fin n} (hij : i ≠ j) {S : Finset ℕ} (hS : ∀ x ∈ ℱ, x i ∈ S) :
    ∀ x ∈ oddCoordStep q j ℱ, x i ∈ S := by
  have hev : ∀ (c : ℕ) {u : Fin (n - 1) → ℕ}, u ∈ evenBaseTuples (2 * q + 1) j ℱ →
      insertCoord j c u i ∈ S := fun c u hu ↦ by
    obtain ⟨s, hs⟩ := (mem_evenBaseTuples.mp hu).2
    rw [insertCoord_ne hij, ← insertCoord_ne hij s u]; exact hS _ (mem_evenExts.mp hs).2.1
  have hod : ∀ (c : ℕ) {v : Fin (n - 1) → ℕ}, v ∈ oddBaseTuples (2 * q + 1) j ℱ →
      insertCoord j c v i ∈ S := fun c v hv ↦ by
    obtain ⟨t, ht⟩ := (mem_oddBaseTuples.mp hv).2
    rw [insertCoord_ne hij, ← insertCoord_ne hij t v]; exact hS _ (mem_oddExts.mp ht).2.1
  rw [oddCoordStep_def]; split_ifs
  · intro x hx; obtain ⟨⟨s, u⟩, hsu, rfl⟩ := Finset.mem_image.mp hx
    exact hev s (Finset.mem_product.mp hsu).2
  · intro x hx; obtain ⟨⟨t, v⟩, htv, rfl⟩ := Finset.mem_image.mp hx
    exact hod t (Finset.mem_product.mp htv).2
  · intro x hx; rcases Finset.mem_union.mp hx with hxE | hxO
    · obtain ⟨⟨s, u⟩, hsu, rfl⟩ := Finset.mem_image.mp hxE
      exact hev s (Finset.mem_product.mp hsu).2
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hxO; exact hod (2 * q + 1) hv
  · intro x hx; rcases Finset.mem_union.mp hx with hxE | hxO
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hxE; exact hev 0 hu
    · obtain ⟨⟨t, v⟩, htv, rfl⟩ := Finset.mem_image.mp hxO
      exact hod t (Finset.mem_product.mp htv).2

/-- Iterating `oddCoordStep` preserves the `(2 * q + 1)`-bounded Eventown property at every step
`k`. -/
theorem isMultisetEventown_oddCoordIter {q n : ℕ} {ℱ : Finset (Fin n → ℕ)}
    (hℱ : IsMultisetEventown (2 * q + 1) ℱ) (k : ℕ) :
    IsMultisetEventown (2 * q + 1) (oddCoordIter q k ℱ) := by
  induction k with
  | zero => exact hℱ
  | succ k ih =>
    by_cases hk : k < n
    · rw [oddCoordIter_succ_of_lt q hk]; exact isMultisetEventown_oddCoordStep ih ⟨k, hk⟩
    · simpa [oddCoordIter, hk] using ih

/-- Cardinalities along `oddCoordIter q · ℱ` are monotone nondecreasing in the step index. -/
theorem card_oddCoordIter_mono {q n : ℕ} {ℱ : Finset (Fin n → ℕ)}
    (hℱ : IsMultisetEventown (2 * q + 1) ℱ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    #(oddCoordIter q k₁ ℱ) ≤ #(oddCoordIter q k₂ ℱ) := by
  induction k₂ with
  | zero => obtain rfl : k₁ = 0 := by omega
            exact le_rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt; · exact le_rfl
    refine (ih (by omega)).trans ?_; by_cases hkn : k < n
    · rw [oddCoordIter_succ_of_lt q hkn]
      exact card_le_card_oddCoordStep (isMultisetEventown_oddCoordIter hℱ k) ⟨k, hkn⟩
    · simp [oddCoordIter, hkn]

/-- Every iterate `oddCoordIter q k ℱ` of a `(2 * q + 1)`-bounded Eventown family `ℱ` has
cardinality at least `#ℱ`. -/
theorem card_le_card_oddCoordIter {q n : ℕ} {ℱ : Finset (Fin n → ℕ)}
    (hℱ : IsMultisetEventown (2 * q + 1) ℱ) (k : ℕ) :
    #ℱ ≤ #(oddCoordIter q k ℱ) :=
  card_oddCoordIter_mono hℱ (Nat.zero_le k)

private lemma forall_allowed_oddCoordIter_lt (q : ℕ) {n : ℕ} (ℱ : Finset (Fin n → ℕ)) :
    ∀ (k : ℕ) (i : Fin n), i.val < k →
      (∀ x ∈ oddCoordIter q k ℱ, x i ∈ allowedEven q) ∨
        (∀ x ∈ oddCoordIter q k ℱ, x i ∈ allowedOdd q) := by
  intro k; induction k with
  | zero => intro _ hi; omega
  | succ k ih =>
    intro i hi; by_cases hk : k < n
    · rw [oddCoordIter_succ_of_lt q hk]
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with heq | hlt
      · have hij : i = ⟨k, hk⟩ := Fin.ext heq
        rw [hij]; exact allowed_coord_oddCoordStep q ⟨k, hk⟩ (oddCoordIter q k ℱ)
      · have hne : i ≠ ⟨k, hk⟩ := fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega
        exact (ih i hlt).imp (coord_mem_oddCoordStep_of_ne hne) (coord_mem_oddCoordStep_of_ne hne)
    · simpa [oddCoordIter, hk] using ih i (by omega)

/-- After `n` steps of `oddCoordIter`, every coordinate `i : Fin n` takes values exclusively in
`allowedEven q` or exclusively in `allowedOdd q`. -/
theorem forall_allowed_oddCoordIter_full (q : ℕ) {n : ℕ} (ℱ : Finset (Fin n → ℕ)) :
    ∀ i : Fin n,
      (∀ x ∈ oddCoordIter q n ℱ, x i ∈ allowedEven q) ∨
        (∀ x ∈ oddCoordIter q n ℱ, x i ∈ allowedOdd q) :=
  fun i ↦ forall_allowed_oddCoordIter_lt q ℱ n i i.isLt

private lemma not_card_le_of_exists_even_and_odd {q n : ℕ} {ℱ : Finset (Fin n → ℕ)} {j : Fin n}
    (he : ∃ x ∈ oddCoordStep q j ℱ, Even (x j)) (ho : ∃ y ∈ oddCoordStep q j ℱ, Odd (y j)) :
    ¬ #ℱ ≤ (q + 1) *
      max #(evenBaseTuples (2 * q + 1) j ℱ) #(oddBaseTuples (2 * q + 1) j ℱ) := by
  intro hle
  by_cases hTeTo : #(oddBaseTuples (2 * q + 1) j ℱ) ≤ #(evenBaseTuples (2 * q + 1) j ℱ)
  · obtain ⟨y, hy, hy_odd⟩ := ho
    rw [oddCoordStep_def] at hy; simp only [hle, hTeTo, ↓reduceIte] at hy
    obtain ⟨⟨_, _⟩, hsu, rfl⟩ := Finset.mem_image.mp hy; simp only [insertCoord_self] at hy_odd
    exact Nat.not_odd_iff_even.mpr (mem_evenMults.mp (Finset.mem_product.mp hsu).1).2 hy_odd
  · obtain ⟨x, hx, hx_even⟩ := he
    rw [oddCoordStep_def] at hx; simp only [hle, hTeTo, ↓reduceIte] at hx
    obtain ⟨⟨_, _⟩, htv, rfl⟩ := Finset.mem_image.mp hx; simp only [insertCoord_self] at hx_even
    exact Nat.not_odd_iff_even.mpr hx_even (mem_oddMults.mp (Finset.mem_product.mp htv).1).2

/-- Backward-step rigidity when coordinate `j` belongs to a `pairFamilyB`-pair in
`oddCoordStep q j ℱ`: if `1 ≤ q`, `#(oddCoordStep q j ℱ) = #ℱ`, both multiplicity `2` and an odd
multiplicity occur at coordinate `j`, `oddBaseTuples` is nonempty, and
`#evenBaseTuples = (q + 1) * #oddBaseTuples` in `oddCoordStep q j ℱ`, then
`ℱ = oddCoordStep q j ℱ`. -/
theorem eq_oddCoordStep_of_pairB {q n : ℕ} {ℱ : Finset (Fin n → ℕ)} {j : Fin n}
    (hℱ : IsMultisetEventown (2 * q + 1) ℱ) (hq : 1 ≤ q)
    (hcard : #(oddCoordStep q j ℱ) = #ℱ)
    (h2 : ∃ x ∈ oddCoordStep q j ℱ, x j = 2)
    (hodd : ∃ y ∈ oddCoordStep q j ℱ, Odd (y j))
    (hne : (oddBaseTuples (2 * q + 1) j (oddCoordStep q j ℱ)).Nonempty)
    (hratio : #(evenBaseTuples (2 * q + 1) j (oddCoordStep q j ℱ)) =
      (q + 1) * #(oddBaseTuples (2 * q + 1) j (oddCoordStep q j ℱ))) :
    ℱ = oddCoordStep q j ℱ := by
  have hnot_le := not_card_le_of_exists_even_and_odd
    (let ⟨x, hx, hx2⟩ := h2; ⟨x, hx, hx2 ▸ even_two⟩) hodd
  have hTeTo : #(oddBaseTuples (2 * q + 1) j ℱ) ≤ #(evenBaseTuples (2 * q + 1) j ℱ) := by
    by_contra hneg; obtain ⟨x, hx, hx2⟩ := h2
    rw [oddCoordStep_def] at hx; simp only [hnot_le, hneg, ↓reduceIte] at hx
    rcases Finset.mem_union.mp hx with hxE | hxO
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hxE; simp at hx2
    · obtain ⟨⟨_, _⟩, htv, rfl⟩ := Finset.mem_image.mp hxO
      have hto := (mem_oddMults.mp (Finset.mem_product.mp htv).1).2
      simp only [insertCoord_self] at hx2; rw [hx2] at hto; exact absurd hto (by simp)
  have hstep_eq : oddCoordStep q j ℱ =
      ((evenMults q ×ˢ evenBaseTuples (2 * q + 1) j ℱ).image fun su ↦ insertCoord j su.1 su.2) ∪
        ((oddBaseTuples (2 * q + 1) j ℱ).image (insertCoord j (2 * q + 1))) := by
    rw [oddCoordStep_def]; simp only [hnot_le, hTeTo, ↓reduceIte]
  obtain ⟨hbaseE, hbaseO⟩ :
      evenBaseTuples (2 * q + 1) j (oddCoordStep q j ℱ) = evenBaseTuples (2 * q + 1) j ℱ ∧
      oddBaseTuples (2 * q + 1) j (oddCoordStep q j ℱ) = oddBaseTuples (2 * q + 1) j ℱ := by
    have hb := baseTuples_prod_union q j ℱ (Finset.Subset.refl _)
      (Finset.singleton_subset_iff.mpr (mem_oddMults.mpr ⟨le_rfl, ⟨q, rfl⟩⟩))
      ⟨0, mem_evenMults.mpr ⟨Nat.zero_le _, Even.zero⟩⟩ (Finset.singleton_nonempty _)
    simpa only [single_prod_image_insertCoord, ← hstep_eq] using hb
  rw [hbaseO] at hne hratio; rw [hbaseE] at hratio
  have hTe_gt : #(oddBaseTuples (2 * q + 1) j ℱ) < #(evenBaseTuples (2 * q + 1) j ℱ) := by
    rw [hratio]
    simpa only [one_mul] using
      Nat.mul_lt_mul_of_pos_right (show 1 < q + 1 by omega) (Finset.card_pos.mpr hne)
  have hsum := sum_maxExts_eq_of_not_le hℱ hnot_le
  obtain ⟨_, hb1, l, _, ha_eq, _, _, hO_lb, _⟩ :=
    exists_threshold_of_maxEvenExts_add_maxOddExts_eq hℱ j hsum
  have hcard_union : #ℱ =
      (q + 1) * #(evenBaseTuples (2 * q + 1) j ℱ) + #(oddBaseTuples (2 * q + 1) j ℱ) := by
    rw [← hcard, hstep_eq, (isMultisetEventown_union_max_of_sum_eq hℱ j hsum).2]
  have hb_eq_one : maxOddExts (2 * q + 1) j ℱ = 1 := by
    by_contra hb_ne
    exact not_le_of_gt (slice_lt_weighted_sum hsum (by omega) hTe_gt)
      (hcard_union ▸ card_le_maxEvenExts_mul_add_maxOddExts_mul hℱ j)
  have hl_eq : l = q := by omega
  refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) (by rw [hcard])
  rw [hstep_eq]; have hzbnd := (isMultisetEventown_iff.mp hℱ).1 z hz
  have hw_bnd := removeCoord_le_of_le (j := j) hzbnd
  rcases Nat.even_or_odd (z j) with hze | hzo
  · have hzj_ext : z j ∈ evenExts (2 * q + 1) j ℱ (removeCoord j z) :=
      mem_evenExts.mpr ⟨hzbnd j, by simpa using hz, hze⟩
    have hw_Te := mem_evenBaseTuples.mpr ⟨hw_bnd, ⟨z j, hzj_ext⟩⟩
    have hzj_le : z j ≤ 2 * q := by obtain ⟨_, _⟩ := hze; have := hzbnd j; omega
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(z j, removeCoord j z),
      Finset.mem_product.mpr ⟨mem_evenMults.mpr ⟨hzj_le, hze⟩, hw_Te⟩, by simp⟩)
  · have hzj_ext : z j ∈ oddExts (2 * q + 1) j ℱ (removeCoord j z) :=
      mem_oddExts.mpr ⟨hzbnd j, by simpa using hz, hzo⟩
    have hw_To := mem_oddBaseTuples.mpr ⟨hw_bnd, ⟨z j, hzj_ext⟩⟩
    have hzj_ge := hO_lb (removeCoord j z) hw_To (z j) hzj_ext
    have hzj_eq : z j = 2 * q + 1 := by have := hzbnd j; omega
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨removeCoord j z, hw_To, ?_⟩)
    rw [← hzj_eq, insertCoord_removeCoord]

/-- Backward-step rigidity when coordinate `j` belongs to a `pairFamilyA`-pair in
`oddCoordStep q j ℱ`: if `1 ≤ q`, `#(oddCoordStep q j ℱ) = #ℱ`, both an even multiplicity and
multiplicity `1` occur at coordinate `j`, `evenBaseTuples` is nonempty, and
`#oddBaseTuples = (q + 1) * #evenBaseTuples` in `oddCoordStep q j ℱ`, then
`ℱ = oddCoordStep q j ℱ`. -/
theorem eq_oddCoordStep_of_pairA {q n : ℕ} {ℱ : Finset (Fin n → ℕ)} {j : Fin n}
    (hℱ : IsMultisetEventown (2 * q + 1) ℱ) (hq : 1 ≤ q)
    (hcard : #(oddCoordStep q j ℱ) = #ℱ)
    (heven : ∃ x ∈ oddCoordStep q j ℱ, Even (x j))
    (h1 : ∃ y ∈ oddCoordStep q j ℱ, y j = 1)
    (hne : (evenBaseTuples (2 * q + 1) j (oddCoordStep q j ℱ)).Nonempty)
    (hratio : #(oddBaseTuples (2 * q + 1) j (oddCoordStep q j ℱ)) =
      (q + 1) * #(evenBaseTuples (2 * q + 1) j (oddCoordStep q j ℱ))) :
    ℱ = oddCoordStep q j ℱ := by
  have hnot_le := not_card_le_of_exists_even_and_odd heven
    (let ⟨y, hy, hy1⟩ := h1; ⟨y, hy, hy1 ▸ odd_one⟩)
  have hnot_TeTo : ¬ #(oddBaseTuples (2 * q + 1) j ℱ) ≤ #(evenBaseTuples (2 * q + 1) j ℱ) := by
    intro hTeTo; obtain ⟨y, hy, hy1⟩ := h1
    rw [oddCoordStep_def] at hy; simp only [hnot_le, hTeTo, ↓reduceIte] at hy
    rcases Finset.mem_union.mp hy with hyE | hyO
    · obtain ⟨⟨_, _⟩, hsu, rfl⟩ := Finset.mem_image.mp hyE
      have hse := (mem_evenMults.mp (Finset.mem_product.mp hsu).1).2
      simp only [insertCoord_self] at hy1; rw [hy1] at hse; exact absurd hse (by simp)
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hyO; simp only [insertCoord_self] at hy1; omega
  have hstep_eq : oddCoordStep q j ℱ =
      ((evenBaseTuples (2 * q + 1) j ℱ).image (insertCoord j 0)) ∪
        ((oddMults q ×ˢ oddBaseTuples (2 * q + 1) j ℱ).image fun tv ↦
          insertCoord j tv.1 tv.2) := by
    rw [oddCoordStep_def]; simp only [hnot_le, hnot_TeTo, ↓reduceIte]
  obtain ⟨hbaseE, hbaseO⟩ :
      evenBaseTuples (2 * q + 1) j (oddCoordStep q j ℱ) = evenBaseTuples (2 * q + 1) j ℱ ∧
      oddBaseTuples (2 * q + 1) j (oddCoordStep q j ℱ) = oddBaseTuples (2 * q + 1) j ℱ := by
    have hb := baseTuples_prod_union q j ℱ
      (Finset.singleton_subset_iff.mpr (mem_evenMults.mpr ⟨Nat.zero_le _, Even.zero⟩))
      (Finset.Subset.refl _) (Finset.singleton_nonempty _)
      ⟨1, mem_oddMults.mpr ⟨by omega, odd_one⟩⟩
    simpa only [single_prod_image_insertCoord, ← hstep_eq] using hb
  rw [hbaseE] at hne hratio; rw [hbaseO] at hratio
  have hTo_gt : #(evenBaseTuples (2 * q + 1) j ℱ) < #(oddBaseTuples (2 * q + 1) j ℱ) := by
    rw [hratio]
    simpa only [one_mul] using
      Nat.mul_lt_mul_of_pos_right (show 1 < q + 1 by omega) (Finset.card_pos.mpr hne)
  have hsum := sum_maxExts_eq_of_not_le hℱ hnot_le
  obtain ⟨ha1, _, l, _, ha_eq, _, hE_ub, _, _⟩ :=
    exists_threshold_of_maxEvenExts_add_maxOddExts_eq hℱ j hsum
  have hcard_union : #ℱ =
      #(evenBaseTuples (2 * q + 1) j ℱ) + (q + 1) * #(oddBaseTuples (2 * q + 1) j ℱ) := by
    rw [← hcard, hstep_eq, (isMultisetEventown_union_zero_of_sum_eq hℱ j hsum).2]
  have ha_eq_one : maxEvenExts (2 * q + 1) j ℱ = 1 := by
    by_contra ha_ne
    have hlt := slice_lt_weighted_sum
      (show maxOddExts (2 * q + 1) j ℱ + maxEvenExts (2 * q + 1) j ℱ = q + 2 by omega)
      (by omega) hTo_gt
    have hslice := card_le_maxEvenExts_mul_add_maxOddExts_mul hℱ j; omega
  have hl_eq : l = 0 := by omega
  refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) (by rw [hcard])
  rw [hstep_eq]; have hzbnd := (isMultisetEventown_iff.mp hℱ).1 z hz
  have hw_bnd := removeCoord_le_of_le (j := j) hzbnd
  rcases Nat.even_or_odd (z j) with hze | hzo
  · have hzj_ext : z j ∈ evenExts (2 * q + 1) j ℱ (removeCoord j z) :=
      mem_evenExts.mpr ⟨hzbnd j, by simpa using hz, hze⟩
    have hw_Te := mem_evenBaseTuples.mpr ⟨hw_bnd, ⟨z j, hzj_ext⟩⟩
    have hzj_le := hE_ub (removeCoord j z) hw_Te (z j) hzj_ext
    have hzj_eq : z j = 0 := by omega
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨removeCoord j z, hw_Te, ?_⟩)
    rw [← hzj_eq, insertCoord_removeCoord]
  · have hzj_ext : z j ∈ oddExts (2 * q + 1) j ℱ (removeCoord j z) :=
      mem_oddExts.mpr ⟨hzbnd j, by simpa using hz, hzo⟩
    have hw_To := mem_oddBaseTuples.mpr ⟨hw_bnd, ⟨z j, hzj_ext⟩⟩
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(z j, removeCoord j z),
      Finset.mem_product.mpr ⟨mem_oddMults.mpr ⟨hzbnd j, hzo⟩, hw_To⟩, by simp⟩)

/-- If `oddCoordStep q j ℱ` is nonempty and every member has an even multiplicity at coordinate
`j`, then `oddCoordStep q j ℱ` is the product of `evenMults q` with
`evenBaseTuples (2 * q + 1) j ℱ` inserted at coordinate `j`, of cardinality
`(q + 1) * #(evenBaseTuples (2 * q + 1) j ℱ)`. -/
theorem oddCoordStep_eq_of_forall_even {q n : ℕ} {ℱ : Finset (Fin n → ℕ)} {j : Fin n}
    (hne : (oddCoordStep q j ℱ).Nonempty)
    (heven : ∀ x ∈ oddCoordStep q j ℱ, Even (x j)) :
    oddCoordStep q j ℱ =
      ((evenMults q ×ˢ evenBaseTuples (2 * q + 1) j ℱ).image fun su ↦
        insertCoord j su.1 su.2) ∧
    #(oddCoordStep q j ℱ) = (q + 1) * #(evenBaseTuples (2 * q + 1) j ℱ) := by
  suffices heq : oddCoordStep q j ℱ =
      (evenMults q ×ˢ evenBaseTuples (2 * q + 1) j ℱ).image fun su ↦ insertCoord j su.1 su.2 by
    exact ⟨heq, by rw [heq, card_prod_image_insertCoord, card_evenMults]⟩
  rw [oddCoordStep_def] at hne heven ⊢
  split_ifs at hne heven ⊢ with hle hTeTo₁ hTeTo₂
  · rfl
  · obtain ⟨x, hx⟩ := hne; have hxe := heven x hx
    obtain ⟨⟨_, _⟩, htv, rfl⟩ := Finset.mem_image.mp hx; simp only [insertCoord_self] at hxe
    exact (Nat.not_odd_iff_even.mpr hxe (mem_oddMults.mp (Finset.mem_product.mp htv).1).2).elim
  · have hTo_empty : oddBaseTuples (2 * q + 1) j ℱ = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_
      have hmem : insertCoord j (2 * q + 1) v ∈
          ((evenMults q ×ˢ evenBaseTuples (2 * q + 1) j ℱ).image fun su ↦
              insertCoord j su.1 su.2) ∪
            ((oddBaseTuples (2 * q + 1) j ℱ).image (insertCoord j (2 * q + 1))) :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
      have hev := heven _ hmem; simp only [insertCoord_self, Nat.even_iff] at hev; omega
    simp [hTo_empty]
  · obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < #(oddBaseTuples (2 * q + 1) j ℱ) by omega)
    have hmem : insertCoord j 1 v ∈
        ((evenBaseTuples (2 * q + 1) j ℱ).image (insertCoord j 0)) ∪
          ((oddMults q ×ˢ oddBaseTuples (2 * q + 1) j ℱ).image fun tv ↦
            insertCoord j tv.1 tv.2) :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(1, v),
        Finset.mem_product.mpr ⟨mem_oddMults.mpr ⟨by omega, odd_one⟩, hv⟩, rfl⟩)
    have hev := heven _ hmem; simp at hev

end OddReduction

end Papers.arxiv_2610_21636
