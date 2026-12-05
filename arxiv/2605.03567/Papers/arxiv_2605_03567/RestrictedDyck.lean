module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Bernini, Stefano Bilotta, Elisa
   Pergola, "An Identity for Catalan Numbers via Restricted Dyck Paths", arXiv:2605.03567,
   https://arxiv.org/abs/2605.03567. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.DyckWord

import Mathlib.Data.Finset.Max
import Mathlib.Data.List.TakeWhile
import Mathlib.Tactic.Linarith

/-!
# Restricted Dyck Paths of Bounded Height Avoiding Consecutive Valleys

This module formalizes Section 2 and the small-semilength Catalan
specialization in Section 5 (`arXiv:2605.03567`) on top of Mathlib's canonical `DyckWord`
and `catalan` definitions.

## Main definitions

- `Papers.arxiv_2605_03567.heightAt`: ordinate reached after a prefix of a `DyckWord`.
- `Papers.arxiv_2605_03567.height`: maximum ordinate of a `DyckWord`.
- `Papers.arxiv_2605_03567.IsPeakAt`, `Papers.arxiv_2605_03567.IsValleyAt`: peak (`UD`) and
  valley (`DU`) occurrences in a `DyckWord`.
- `Papers.arxiv_2605_03567.HasConsecValleysAt`: occurrence of `m` consecutive valleys at a
  prescribed height `y`.
- `Papers.arxiv_2605_03567.IsRestrictedDyck`: predicate for Dyck paths of height at most `h`
  avoiding `k - 1` consecutive valleys at height `h - 1`.
- `Papers.arxiv_2605_03567.RestrictedDyck`: bundled type of restricted Dyck paths
  `𝒟_n^{(h,k)}` of semilength `n`, together with its cardinality `restrictedDyckCount`.
- `Papers.arxiv_2605_03567.initUpRun`, `Papers.arxiv_2605_03567.initHighValleys`: length of
  the initial run of up steps and number of consecutive `DU` valleys immediately following it.

## Main results

- `Papers.arxiv_2605_03567.isRestrictedDyck_of_semilength_le`: every Dyck path of semilength
  `≤ h` belongs to `𝒟^{(h,k)}` for `k ≥ 2`.
- `Papers.arxiv_2605_03567.restrictedDyckCount_eq_catalan`: `D_n^{(h,k)} = C_n` whenever
  `n ≤ h` and `k ≥ 2` (`main.tex:1020`).
-/

public section

namespace Papers.arxiv_2605_03567

open List DyckStep

/-! ### Prefix heights and path height -/

/-- The ordinate (height) of the lattice path `p` after its first `i` steps. -/
def heightAt (p : DyckWord) (i : ℕ) : ℕ :=
  (p.toList.take i).count .U - (p.toList.take i).count .D

theorem heightAt_eq_count_sub (p : DyckWord) (i : ℕ) :
    heightAt p i = (p.toList.take i).count .U - (p.toList.take i).count .D := by
  rfl

@[simp]
theorem heightAt_zero (p : DyckWord) : heightAt p 0 = 0 := by
  simp [heightAt]

theorem heightAt_of_length_le (p : DyckWord) {i : ℕ} (hi : p.toList.length ≤ i) :
    heightAt p i = 0 := by
  simp [heightAt, take_of_length_le hi, p.count_U_eq_count_D]

@[simp]
theorem heightAt_length (p : DyckWord) : heightAt p p.toList.length = 0 :=
  heightAt_of_length_le p le_rfl

theorem heightAt_add_count_D (p : DyckWord) (i : ℕ) :
    heightAt p i + (p.toList.take i).count .D = (p.toList.take i).count .U :=
  Nat.sub_add_cancel (p.count_D_le_count_U i)

theorem heightAt_succ_of_getElem?_eq_U {p : DyckWord} {i : ℕ} (h : p.toList[i]? = some .U) :
    heightAt p (i + 1) = heightAt p i + 1 := by
  have hi : i < p.toList.length := by
    by_contra hle
    simp [getElem?_eq_none (Nat.le_of_not_lt hle)] at h
  have hget : p.toList[i] = .U := by
    rw [getElem?_eq_getElem hi, Option.some.injEq] at h
    exact h
  have htake : p.toList.take (i + 1) = p.toList.take i ++ [.U] := by
    rw [take_succ_eq_append_getElem hi, hget]
  have hle := p.count_D_le_count_U i
  have hcu : ([.U] : List DyckStep).count .U = 1 := rfl
  have hcd : ([.U] : List DyckStep).count .D = 0 := rfl
  simp only [heightAt, htake, count_append, hcu, hcd, add_zero]
  omega

theorem heightAt_succ_of_getElem?_eq_D {p : DyckWord} {i : ℕ} (h : p.toList[i]? = some .D) :
    heightAt p i = heightAt p (i + 1) + 1 := by
  have hi : i < p.toList.length := by
    by_contra hle
    simp [getElem?_eq_none (Nat.le_of_not_lt hle)] at h
  have hget : p.toList[i] = .D := by
    rw [getElem?_eq_getElem hi, Option.some.injEq] at h
    exact h
  have htake : p.toList.take (i + 1) = p.toList.take i ++ [.D] := by
    rw [take_succ_eq_append_getElem hi, hget]
  have hle1 := p.count_D_le_count_U (i + 1)
  have hle0 := p.count_D_le_count_U i
  have hcu : ([.D] : List DyckStep).count .U = 0 := rfl
  have hcd : ([.D] : List DyckStep).count .D = 1 := rfl
  simp only [htake, count_append, hcu, hcd, add_zero] at hle1
  simp only [heightAt, htake, count_append, hcu, hcd, add_zero]
  omega

theorem heightAt_le_semilength (p : DyckWord) (i : ℕ) : heightAt p i ≤ p.semilength := by
  have hsub : (p.toList.take i).count .U ≤ p.toList.count .U :=
    (take_prefix i p.toList).sublist.count_le .U
  have hle : heightAt p i ≤ (p.toList.take i).count .U := Nat.sub_le _ _
  exact hle.trans hsub

/-- The height of a Dyck path: the maximum ordinate reached at any prefix. -/
def height (p : DyckWord) : ℕ :=
  ((Finset.range (p.toList.length + 1)).image (heightAt p)).max'
    (Finset.image_nonempty.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩)

@[simp]
theorem height_zero : height 0 = 0 := by
  unfold height
  have hlen : (0 : DyckWord).toList.length = 0 := rfl
  simp [hlen]

theorem heightAt_le_height (p : DyckWord) (i : ℕ) : heightAt p i ≤ height p := by
  by_cases hi : i ≤ p.toList.length
  · exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩)
  · rw [heightAt_of_length_le p (by omega)]
    exact Nat.zero_le _

theorem height_le_iff (p : DyckWord) (h : ℕ) :
    height p ≤ h ↔ ∀ i ≤ p.toList.length, heightAt p i ≤ h := by
  constructor
  · intro hh i _
    exact (heightAt_le_height p i).trans hh
  · intro hall
    unfold height
    rw [Finset.max'_le_iff]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
    exact hall i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

theorem height_le_iff_forall (p : DyckWord) (h : ℕ) :
    height p ≤ h ↔ ∀ i, heightAt p i ≤ h := by
  rw [height_le_iff]
  constructor
  · intro hall i
    by_cases hi : i ≤ p.toList.length
    · exact hall i hi
    · rw [heightAt_of_length_le p (by omega)]
      exact Nat.zero_le _
  · intro hall i _
    exact hall i

theorem exists_heightAt_eq_height (p : DyckWord) :
    ∃ i ≤ p.toList.length, heightAt p i = height p := by
  have hmem := Finset.max'_mem ((Finset.range (p.toList.length + 1)).image (heightAt p))
    (Finset.image_nonempty.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩)
  rcases Finset.mem_image.mp hmem with ⟨i, hi, heq⟩
  exact ⟨i, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi), heq⟩

theorem height_le_semilength (p : DyckWord) : height p ≤ p.semilength :=
  (height_le_iff_forall p p.semilength).mpr (heightAt_le_semilength p)

/-! ### Peaks, valleys, and consecutive valleys at fixed height -/

/-- A peak of `p` occurs at index `i` when steps `i` and `i + 1` form the factor `UD`. -/
def IsPeakAt (p : DyckWord) (i : ℕ) : Prop :=
  p.toList[i]? = some .U ∧ p.toList[i + 1]? = some .D

/-- A valley of `p` occurs at index `i` when steps `i` and `i + 1` form the factor `DU`. -/
def IsValleyAt (p : DyckWord) (i : ℕ) : Prop :=
  p.toList[i]? = some .D ∧ p.toList[i + 1]? = some .U

theorem isPeakAt_iff (p : DyckWord) (i : ℕ) :
    IsPeakAt p i ↔ p.toList[i]? = some .U ∧ p.toList[i + 1]? = some .D := by
  rfl

theorem isValleyAt_iff (p : DyckWord) (i : ℕ) :
    IsValleyAt p i ↔ p.toList[i]? = some .D ∧ p.toList[i + 1]? = some .U := by
  rfl

instance instDecidableIsPeakAt (p : DyckWord) (i : ℕ) : Decidable (IsPeakAt p i) :=
  decidable_of_iff _ (isPeakAt_iff p i).symm

instance instDecidableIsValleyAt (p : DyckWord) (i : ℕ) : Decidable (IsValleyAt p i) :=
  decidable_of_iff _ (isValleyAt_iff p i).symm

theorem isValleyAt_lt_length {p : DyckWord} {i : ℕ} (h : IsValleyAt p i) :
    i + 1 < p.toList.length := by
  by_contra hle
  have h2 := (isValleyAt_iff p i).mp h |>.2
  simp [getElem?_eq_none (Nat.le_of_not_lt hle)] at h2

theorem heightAt_of_isValleyAt {p : DyckWord} {i : ℕ} (h : IsValleyAt p i) :
    heightAt p i = heightAt p (i + 1) + 1 ∧ heightAt p (i + 2) = heightAt p (i + 1) + 1 :=
  ⟨heightAt_succ_of_getElem?_eq_D ((isValleyAt_iff p i).mp h).1,
   heightAt_succ_of_getElem?_eq_U ((isValleyAt_iff p i).mp h).2⟩

/-- `HasConsecValleysAt p m y` holds when `p` contains `m` immediately consecutive valleys `DU`
whose `D` steps each reach height `y`. -/
def HasConsecValleysAt (p : DyckWord) (m y : ℕ) : Prop :=
  ∃ i ≤ p.toList.length, ∀ r < m, IsValleyAt p (i + 2 * r) ∧ heightAt p (i + 2 * r + 1) = y

theorem hasConsecValleysAt_iff (p : DyckWord) (m y : ℕ) :
    HasConsecValleysAt p m y ↔
      ∃ i ≤ p.toList.length,
        ∀ r < m, IsValleyAt p (i + 2 * r) ∧ heightAt p (i + 2 * r + 1) = y := by
  rfl

instance instDecidableHasConsecValleysAt (p : DyckWord) (m y : ℕ) :
    Decidable (HasConsecValleysAt p m y) :=
  decidable_of_iff _ (hasConsecValleysAt_iff p m y).symm

/-- Every Dyck path containing a valley at height `y` has semilength at least `y + 2`. -/
theorem add_two_le_semilength_of_isValleyAt {p : DyckWord} {i y : ℕ}
    (hv : IsValleyAt p i) (hy : heightAt p (i + 1) = y) : y + 2 ≤ p.semilength := by
  have hv' := (isValleyAt_iff p i).mp hv
  have hi1 : i + 1 < p.toList.length := isValleyAt_lt_length hv
  have hhi : heightAt p i = y + 1 := by
    have := heightAt_succ_of_getElem?_eq_D hv'.1
    omega
  have hu_take : y + 1 ≤ (p.toList.take i).count .U := by
    have := heightAt_add_count_D p i
    omega
  have hsplit : p.toList = p.toList.take i ++ p.toList.drop i := (take_append_drop i _).symm
  have hget1 : p.toList[i + 1] = .U := by
    have h2 := hv'.2
    rw [getElem?_eq_getElem hi1, Option.some.injEq] at h2
    exact h2
  have hmem : .U ∈ p.toList.drop i := by
    have hlen : 1 < (p.toList.drop i).length := by simp; omega
    have heq : (p.toList.drop i)[1] = .U := by
      simpa [getElem_drop] using hget1
    rw [← heq]
    exact getElem_mem hlen
  have hpos : 1 ≤ (p.toList.drop i).count .U := count_pos_iff.mpr hmem
  have htot : p.semilength = (p.toList.take i).count .U + (p.toList.drop i).count .U := by
    change p.toList.count .U = _
    conv_lhs => rw [hsplit]
    exact count_append
  omega

/-- Every Dyck path containing `m ≥ 1` consecutive valleys at height `h - 1` has semilength
strictly greater than `h`. -/
theorem lt_semilength_of_hasConsecValleysAt {p : DyckWord} {h m : ℕ} (hm : 1 ≤ m)
    (hv : HasConsecValleysAt p m (h - 1)) : h < p.semilength := by
  rcases (hasConsecValleysAt_iff p m (h - 1)).mp hv with ⟨i, _, hall⟩
  rcases hall 0 (by omega) with ⟨hv0, hy0⟩
  simp only [mul_zero, add_zero] at hv0 hy0
  have hle := add_two_le_semilength_of_isValleyAt hv0 hy0
  omega

/-! ### Restricted Dyck paths `𝒟_n^{(h,k)}` and Catalan specialization -/

/-- `IsRestrictedDyck h k p` holds when `p` has height at most `h` and avoids `k - 1` consecutive
valleys at height `h - 1`. -/
def IsRestrictedDyck (h k : ℕ) (p : DyckWord) : Prop :=
  height p ≤ h ∧ ¬ HasConsecValleysAt p (k - 1) (h - 1)

theorem isRestrictedDyck_iff (h k : ℕ) (p : DyckWord) :
    IsRestrictedDyck h k p ↔ height p ≤ h ∧ ¬ HasConsecValleysAt p (k - 1) (h - 1) := by
  rfl

instance instDecidableIsRestrictedDyck (h k : ℕ) (p : DyckWord) :
    Decidable (IsRestrictedDyck h k p) :=
  decidable_of_iff _ (isRestrictedDyck_iff h k p).symm

theorem isRestrictedDyck_zero (h k : ℕ) (hk : 2 ≤ k) : IsRestrictedDyck h k 0 := by
  rw [isRestrictedDyck_iff]
  refine ⟨by simp, ?_⟩
  intro hv
  rcases (hasConsecValleysAt_iff 0 (k - 1) (h - 1)).mp hv with ⟨i, _, hall⟩
  rcases hall 0 (by omega) with ⟨hv0, _⟩
  have hd := ((isValleyAt_iff 0 _).mp hv0).1
  have hnil : (0 : DyckWord).toList = [] := rfl
  simp [hnil] at hd

/-- Every Dyck path of semilength at most `h` belongs to `𝒟^{(h,k)}` whenever `k ≥ 2`. -/
theorem isRestrictedDyck_of_semilength_le {h k : ℕ} (hk : 2 ≤ k) {p : DyckWord}
    (hp : p.semilength ≤ h) : IsRestrictedDyck h k p := by
  rw [isRestrictedDyck_iff]
  refine ⟨(height_le_semilength p).trans hp, ?_⟩
  intro hv
  have hlt := lt_semilength_of_hasConsecValleysAt (h := h) (m := k - 1) (by omega) hv
  omega

/-- The set `𝒟_n^{(h,k)}` of Dyck paths of semilength `n`, height at most `h`, avoiding `k - 1`
consecutive valleys at height `h - 1`. -/
@[ext]
structure RestrictedDyck (h k n : ℕ) where
  /-- The underlying Dyck path. -/
  val : DyckWord
  /-- The semilength equals `n`. -/
  semilength_eq : val.semilength = n
  /-- The height and consecutive-valley constraints hold. -/
  isRestricted : IsRestrictedDyck h k val
  deriving DecidableEq

/-- Equivalence identifying `RestrictedDyck h k n` with a subtype of Mathlib's
`{ p : DyckWord // p.semilength = n }`. -/
def restrictedDyckEquivSubtype (h k n : ℕ) :
    RestrictedDyck h k n ≃
      { p : { q : DyckWord // q.semilength = n } // IsRestrictedDyck h k p.1 } where
  toFun p := ⟨⟨p.val, p.semilength_eq⟩, p.isRestricted⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem restrictedDyckEquivSubtype_apply_val {h k n : ℕ} (p : RestrictedDyck h k n) :
    ((restrictedDyckEquivSubtype h k n p).1 : DyckWord) = p.val := by
  rfl

@[simp]
theorem restrictedDyckEquivSubtype_symm_apply_val {h k n : ℕ}
    (p : { q : { r : DyckWord // r.semilength = n } // IsRestrictedDyck h k q.1 }) :
    ((restrictedDyckEquivSubtype h k n).symm p).val = p.1.1 := by
  rfl

instance instFintypeRestrictedDyck (h k n : ℕ) : Fintype (RestrictedDyck h k n) :=
  Fintype.ofEquiv _ (restrictedDyckEquivSubtype h k n).symm

/-- The cardinality `D_n^{(h,k)} = |𝒟_n^{(h,k)}|` of restricted Dyck paths of semilength `n`. -/
def restrictedDyckCount (h k n : ℕ) : ℕ :=
  Fintype.card (RestrictedDyck h k n)

theorem restrictedDyckCount_eq_card (h k n : ℕ) :
    restrictedDyckCount h k n = Fintype.card (RestrictedDyck h k n) := by
  rfl

/-- For `n ≤ h` and `k ≥ 2`, `𝒟_n^{(h,k)}` coincides with all Dyck paths of semilength `n`
(`main.tex:1020`). -/
def restrictedDyckEquivAll {h k n : ℕ} (hk : 2 ≤ k) (hn : n ≤ h) :
    RestrictedDyck h k n ≃ { p : DyckWord // p.semilength = n } where
  toFun p := ⟨p.val, p.semilength_eq⟩
  invFun p := ⟨p.1, p.2, isRestrictedDyck_of_semilength_le hk (p.2.le.trans hn)⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem restrictedDyckEquivAll_apply_val {h k n : ℕ} (hk : 2 ≤ k) (hn : n ≤ h)
    (p : RestrictedDyck h k n) :
    ((restrictedDyckEquivAll hk hn p) : DyckWord) = p.val := by
  rfl

/-- When `n ≤ h` and `k ≥ 2`, `D_n^{(h,k)} = C_n` (`main.tex:1020`). -/
theorem restrictedDyckCount_eq_catalan {h k n : ℕ} (hk : 2 ≤ k) (hn : n ≤ h) :
    restrictedDyckCount h k n = catalan n := by
  unfold restrictedDyckCount
  rw [Fintype.card_congr (restrictedDyckEquivAll hk hn),
    DyckWord.card_dyckWord_semilength_eq_catalan]

theorem restrictedDyckCount_zero (h k : ℕ) (hk : 2 ≤ k) :
    restrictedDyckCount h k 0 = 1 := by
  rw [restrictedDyckCount_eq_catalan hk (Nat.zero_le h), catalan_zero]

/-! ### Initial up-run and leading high valleys -/

/-- Length of the initial contiguous run of up steps `U` in `p`. -/
def initUpRun (p : DyckWord) : ℕ :=
  (p.toList.takeWhile (· == .U)).length

theorem initUpRun_eq_length_takeWhile (p : DyckWord) :
    initUpRun p = (p.toList.takeWhile (· == .U)).length := by
  rfl

theorem initUpRun_le_length (p : DyckWord) : initUpRun p ≤ p.toList.length :=
  (takeWhile_prefix (p := (· == .U)) (l := p.toList)).length_le

@[simp]
theorem initUpRun_zero : initUpRun 0 = 0 := by
  rfl

private theorem takeWhile_eq_replicate (l : List DyckStep) :
    l.takeWhile (· == .U) = replicate (l.takeWhile (· == .U)).length .U := by
  apply eq_replicate_iff.mpr
  refine ⟨rfl, fun x hx ↦ ?_⟩
  exact beq_iff_eq.mp (List.mem_takeWhile_imp (p := fun s : DyckStep ↦ s == .U) hx)

private theorem head_dropWhile_eq_D :
    ∀ (l : List DyckStep) (x : DyckStep) (xs : List DyckStep),
      l.dropWhile (· == .U) = x :: xs → x = .D
  | [], _, _, h => by simp at h
  | .U :: rest, x, xs, h => by
    simp only [dropWhile_cons, beq_self_eq_true, ite_true] at h
    exact head_dropWhile_eq_D rest x xs h
  | .D :: rest, x, xs, h => by
    have hne : (DyckStep.D == DyckStep.U) = false := rfl
    simp only [dropWhile_cons, hne, Bool.false_eq_true, ite_false, cons.injEq] at h
    exact h.1.symm

theorem take_initUpRun (p : DyckWord) :
    p.toList.take (initUpRun p) = replicate (initUpRun p) .U := by
  unfold initUpRun
  have hsplit : p.toList.takeWhile (· == .U) ++ p.toList.dropWhile (· == .U) = p.toList :=
    takeWhile_append_dropWhile
  have htake : p.toList.take (p.toList.takeWhile (· == .U)).length =
      p.toList.takeWhile (· == .U) := by
    have h := congrArg (List.take (p.toList.takeWhile (· == .U)).length) hsplit
    rw [take_left] at h
    exact h.symm
  rw [htake]
  exact takeWhile_eq_replicate p.toList

theorem getElem?_eq_U_of_lt_initUpRun {p : DyckWord} {i : ℕ} (hi : i < initUpRun p) :
    p.toList[i]? = some .U := by
  have h1 : (p.toList.take (initUpRun p))[i]? = p.toList[i]? := by
    rw [getElem?_take_of_lt hi]
  rw [← h1, take_initUpRun, getElem?_replicate, ite_eq_left (by omega)]

theorem heightAt_of_le_initUpRun {p : DyckWord} {i : ℕ} (hi : i ≤ initUpRun p) :
    heightAt p i = i := by
  have htake : p.toList.take i = replicate i .U := by
    have := congrArg (List.take i) (take_initUpRun p)
    rw [take_take, Nat.min_eq_left hi, take_replicate, Nat.min_eq_left hi] at this
    exact this
  have hcd : (replicate i DyckStep.U).count DyckStep.D = 0 := by
    rw [count_replicate, ite_eq_right (by decide)]
  have hcu : (replicate i DyckStep.U).count DyckStep.U = i := by
    rw [count_replicate, ite_eq_left (by decide)]
  simp [heightAt, htake, hcd, hcu]

theorem initUpRun_le_height (p : DyckWord) : initUpRun p ≤ height p := by
  rw [← heightAt_of_le_initUpRun (p := p) le_rfl]
  exact heightAt_le_height p (initUpRun p)

theorem one_le_initUpRun {p : DyckWord} (hp : p ≠ 0) : 1 ≤ initUpRun p := by
  have hne : p.toList ≠ [] := DyckWord.toList_ne_nil.mpr hp
  cases hlist : p.toList with
  | nil => exact absurd hlist hne
  | cons s rest =>
    have hs : s = .U := by
      have := p.head_eq_U hne
      simpa [hlist] using this
    subst hs
    simp [initUpRun, hlist]

theorem initUpRun_eq_zero_iff {p : DyckWord} : initUpRun p = 0 ↔ p = 0 := by
  constructor
  · intro h
    by_contra hne
    have := one_le_initUpRun hne
    omega
  · rintro rfl
    exact initUpRun_zero

theorem initUpRun_lt_length {p : DyckWord} (hp : p ≠ 0) : initUpRun p < p.toList.length := by
  have hle : initUpRun p ≤ p.toList.length :=
    (takeWhile_prefix (p := (· == .U)) (l := p.toList)).length_le
  refine lt_of_le_of_ne hle ?_
  intro heq
  have htake : p.toList = replicate (initUpRun p) .U := by
    have h1 := take_initUpRun p
    rw [heq, take_length] at h1
    simpa [heq] using h1
  have hcnt := p.count_U_eq_count_D
  rw [htake] at hcnt
  have hcu : (replicate (initUpRun p) DyckStep.U).count DyckStep.U = initUpRun p := by
    rw [count_replicate, ite_eq_left (by decide)]
  have hcd : (replicate (initUpRun p) DyckStep.U).count DyckStep.D = 0 := by
    rw [count_replicate, ite_eq_right (by decide)]
  rw [hcu, hcd] at hcnt
  have := one_le_initUpRun hp
  omega

theorem getElem?_initUpRun_eq_D {p : DyckWord} (hp : p ≠ 0) :
    p.toList[initUpRun p]? = some .D := by
  have hlt := initUpRun_lt_length hp
  have hsplit : p.toList.takeWhile (· == .U) ++ p.toList.dropWhile (· == .U) = p.toList :=
    takeWhile_append_dropWhile
  have hdrop_ne : p.toList.dropWhile (· == .U) ≠ [] := by
    intro hnil
    rw [hnil, append_nil] at hsplit
    have : (p.toList.takeWhile (· == .U)).length = p.toList.length :=
      congrArg List.length hsplit
    change initUpRun p = p.toList.length at this
    omega
  cases hd : p.toList.dropWhile (· == .U) with
  | nil => exact absurd hd hdrop_ne
  | cons x xs =>
    have hxD : x = .D := head_dropWhile_eq_D p.toList x xs hd
    subst hxD
    rw [← hsplit, hd]
    change (p.toList.takeWhile (· == .U) ++ .D :: xs)[(p.toList.takeWhile (· == .U)).length]? =
      some .D
    rw [getElem?_append_right le_rfl, Nat.sub_self, getElem?_cons_zero]

/-- Count the number of leading consecutive `[D, U]` blocks in a list of steps. -/
def countLeadingDU : List DyckStep → ℕ
  | .D :: .U :: rest => countLeadingDU rest + 1
  | _ => 0

@[simp]
theorem countLeadingDU_nil : countLeadingDU [] = 0 := by
  rfl

@[simp]
theorem countLeadingDU_D_U (rest : List DyckStep) :
    countLeadingDU (.D :: .U :: rest) = countLeadingDU rest + 1 := by
  rfl

@[simp]
theorem countLeadingDU_U (rest : List DyckStep) :
    countLeadingDU (.U :: rest) = 0 := by
  rfl

@[simp]
theorem countLeadingDU_D_D (rest : List DyckStep) :
    countLeadingDU (.D :: .D :: rest) = 0 := by
  rfl

theorem two_mul_countLeadingDU_le_length : ∀ l : List DyckStep, 2 * countLeadingDU l ≤ l.length
  | [] => by simp
  | [.D] => by simp [countLeadingDU]
  | .U :: _ => by simp
  | .D :: .D :: _ => by simp
  | .D :: .U :: rest => by
    have ih := two_mul_countLeadingDU_le_length rest
    simp only [countLeadingDU_D_U, length_cons]
    omega

theorem getElem?_of_lt_countLeadingDU :
    ∀ (l : List DyckStep) {r : ℕ}, r < countLeadingDU l →
      l[2 * r]? = some .D ∧ l[2 * r + 1]? = some .U
  | [], _, hr => by simp at hr
  | [.D], _, hr => by simp [countLeadingDU] at hr
  | .U :: _, _, hr => by simp at hr
  | .D :: .D :: _, _, hr => by simp at hr
  | .D :: .U :: rest, 0, _ => by simp
  | .D :: .U :: rest, r + 1, hr => by
    have hr' : r < countLeadingDU rest := by simpa using hr
    have ih := getElem?_of_lt_countLeadingDU rest hr'
    simpa [Nat.mul_succ, Nat.add_assoc] using ih

theorem drop_two_mul_countLeadingDU_not_DU :
    ∀ l : List DyckStep,
      ¬ (l[2 * countLeadingDU l]? = some .D ∧ l[2 * countLeadingDU l + 1]? = some .U)
  | [] => by simp
  | [.D] => by simp [countLeadingDU]
  | .U :: _ => by simp
  | .D :: .D :: _ => by simp
  | .D :: .U :: rest => by
    have ih := drop_two_mul_countLeadingDU_not_DU rest
    simpa [countLeadingDU_D_U, Nat.mul_succ, Nat.add_assoc] using ih

/-- Number of consecutive valleys `DU` immediately following the initial up-run of `p`. -/
def initHighValleys (p : DyckWord) : ℕ :=
  countLeadingDU (p.toList.drop (initUpRun p))

theorem initHighValleys_eq_countLeadingDU (p : DyckWord) :
    initHighValleys p = countLeadingDU (p.toList.drop (initUpRun p)) := by
  rfl

theorem initHighValleys_isValleyAt {p : DyckWord} {r : ℕ} (hr : r < initHighValleys p) :
    IsValleyAt p (initUpRun p + 2 * r) ∧
      heightAt p (initUpRun p + 2 * r + 1) = initUpRun p - 1 := by
  have h1 := getElem?_of_lt_countLeadingDU (p.toList.drop (initUpRun p)) hr
  have hv : IsValleyAt p (initUpRun p + 2 * r) := by
    rw [isValleyAt_iff]
    simpa [getElem?_drop, Nat.add_assoc] using h1
  refine ⟨hv, ?_⟩
  have hheight : ∀ j ≤ r, heightAt p (initUpRun p + 2 * j) = initUpRun p := by
    intro j hj
    induction j with
    | zero => simpa using heightAt_of_le_initUpRun (p := p) le_rfl
    | succ j ih =>
      have hjr : j < initHighValleys p := by omega
      have hprev := getElem?_of_lt_countLeadingDU (p.toList.drop (initUpRun p)) hjr
      have hD : p.toList[initUpRun p + 2 * j]? = some .D := by
        simpa [getElem?_drop] using hprev.1
      have hU : p.toList[initUpRun p + 2 * j + 1]? = some .U := by
        simpa [getElem?_drop, Nat.add_assoc] using hprev.2
      have hstepD := heightAt_succ_of_getElem?_eq_D hD
      have hstepU := heightAt_succ_of_getElem?_eq_U hU
      have hih := ih (by omega)
      have heq : initUpRun p + 2 * (j + 1) = initUpRun p + 2 * j + 1 + 1 := by omega
      rw [heq, hstepU]
      omega
  have hbase := hheight r le_rfl
  have hstepD := heightAt_succ_of_getElem?_eq_D ((isValleyAt_iff _ _).mp hv).1
  omega

/-- If `p ∈ 𝒟^{(h,k)}` has `initUpRun p = h`, then `initHighValleys p < k - 1`. -/
theorem initHighValleys_lt_of_isRestricted {h k : ℕ} {p : DyckWord}
    (hp : IsRestrictedDyck h k p) (ht : initUpRun p = h) :
    initHighValleys p < k - 1 := by
  by_contra hge
  push Not at hge
  apply ((isRestrictedDyck_iff h k p).mp hp).2
  rw [hasConsecValleysAt_iff]
  refine ⟨h, ?_, fun r hr ↦ ?_⟩
  · rw [← ht]
    exact (takeWhile_prefix (p := (· == .U)) (l := p.toList)).length_le
  · have := initHighValleys_isValleyAt (p := p) (lt_of_lt_of_le hr hge)
    rwa [ht] at this

end Papers.arxiv_2605_03567
