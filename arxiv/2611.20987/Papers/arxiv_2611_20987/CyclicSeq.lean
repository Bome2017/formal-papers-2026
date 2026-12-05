module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
P. M. Catarino and P. M. Higgins, "The Monoid of Orientation-preserving Mappings on a Chain",
arXiv:2611.20987 (v1), https://arxiv.org/abs/2611.20987. Original paper copyright (c) 1999, 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Data.Set.Card

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Range

/-!
# Cyclic Sequences, Shifted Orders, and Clockwise Intervals

This module formalizes the preliminary theory of cyclic and anti-cyclic sequences on a linear
order, shifted cyclic orders on `Fin n`, and clockwise cyclic intervals on `Fin n`, from
Section 1 and the interval definitions of Section 2 of P. M. Catarino and P. M. Higgins,
*The Monoid of Orientation-preserving Mappings on a Chain* (`arXiv:2611.20987v1`).

## Main declarations

- `Papers.arxiv_2611_20987.IsCyclicSeq`, `Papers.arxiv_2611_20987.IsAntiCyclicSeq`: cyclic
  (clockwise) and anti-cyclic (anti-clockwise) finite sequences indexed by `Fin t` in a linear
  order.
- `Papers.arxiv_2611_20987.isCyclicSeq_iff_exists_monotone_rotate`,
  `Papers.arxiv_2611_20987.isCyclicSeq_iff_existsUnique_monotone_rotate`, and anti-cyclic duals:
  characterization via monotone/antitone cyclic rotations and uniqueness for non-constant
  sequences.
- `Papers.arxiv_2611_20987.isCyclicSeq_and_isAntiCyclicSeq_iff`,
  `Papers.arxiv_2611_20987.isAntiCyclicSeq_and_isCyclicSeq_iff`: a sequence that is both cyclic
  and anti-cyclic takes at most two distinct values.
- `Papers.arxiv_2611_20987.revSeq`, `Papers.arxiv_2611_20987.isCyclicSeq_revSeq_iff`,
  `Papers.arxiv_2611_20987.isAntiCyclicSeq_revSeq_iff`: sequence reversal exchanges cyclic and
  anti-cyclic sequences.
- `Papers.arxiv_2611_20987.IsCyclicSeq.comp_strictMono`,
  `Papers.arxiv_2611_20987.IsCyclicSeq.rotate`, and duals: closure under order-preserving
  subsequences and invariance under cyclic shifts.
- `Papers.arxiv_2611_20987.shiftedLinearOrder`,
  `Papers.arxiv_2611_20987.isCyclicSeq_shiftedLinearOrder_tfae`,
  `Papers.arxiv_2611_20987.isAntiCyclicSeq_shiftedLinearOrder_tfae`: shifted total orders `≤_k` on
  `Fin n` and equivalence of cyclicity across all shifts.
- `Papers.arxiv_2611_20987.finCyclicInterval`, `Papers.arxiv_2611_20987.IsCyclicConvex`:
  clockwise intervals and cyclic convexity on `Fin n`.

## Source correspondence

- Section 1 (`main.tex`, lines 109–126): `Papers.arxiv_2611_20987.IsCyclicSeq`,
  `Papers.arxiv_2611_20987.IsAntiCyclicSeq`.
- Section 1, Remark (`main.tex`, lines 127–135):
  `Papers.arxiv_2611_20987.isCyclicSeq_iff_exists_monotone_rotate`,
  `Papers.arxiv_2611_20987.isCyclicSeq_iff_existsUnique_monotone_rotate`,
  `Papers.arxiv_2611_20987.isAntiCyclicSeq_iff_exists_antitone_rotate`,
  `Papers.arxiv_2611_20987.isAntiCyclicSeq_iff_existsUnique_antitone_rotate`.
- Section 1, Lemma 1.1 (`main.tex`, lines 139–143):
  `Papers.arxiv_2611_20987.isCyclicSeq_and_isAntiCyclicSeq_iff`,
  `Papers.arxiv_2611_20987.isCyclicSeq_and_isAntiCyclicSeq_iff_subsingleton_or_pair`,
  `Papers.arxiv_2611_20987.isAntiCyclicSeq_and_isCyclicSeq_iff`,
  `Papers.arxiv_2611_20987.isAntiCyclicSeq_and_isCyclicSeq_iff_subsingleton_or_pair`.
- Section 1, Lemma 1.2 (`main.tex`, lines 145–156): `Papers.arxiv_2611_20987.revSeq`,
  `Papers.arxiv_2611_20987.isCyclicSeq_revSeq_iff`,
  `Papers.arxiv_2611_20987.isAntiCyclicSeq_revSeq_iff`.
- Section 1, Lemma 1.3(a)–(b) (`main.tex`, lines 158–167):
  `Papers.arxiv_2611_20987.IsCyclicSeq.comp_strictMono`,
  `Papers.arxiv_2611_20987.IsAntiCyclicSeq.comp_strictMono`,
  `Papers.arxiv_2611_20987.IsCyclicSeq.rotate`,
  `Papers.arxiv_2611_20987.IsAntiCyclicSeq.rotate`.
- Section 1, Lemma 1.4 (`main.tex`, lines 169–212): `Papers.arxiv_2611_20987.shiftedLinearOrder`,
  `Papers.arxiv_2611_20987.isCyclicSeq_shiftedLinearOrder_tfae`,
  `Papers.arxiv_2611_20987.isAntiCyclicSeq_shiftedLinearOrder_tfae`.
- Section 2 (`main.tex`, lines 292–296): `Papers.arxiv_2611_20987.finCyclicInterval`,
  `Papers.arxiv_2611_20987.IsCyclicConvex`.
-/

@[expose] public section

namespace Papers.arxiv_2611_20987

section CyclicSequences

variable {α : Type*} [LinearOrder α] {t : ℕ}

/-- A finite sequence `a : Fin t → α` is cyclic (has clockwise orientation) if there is at most
one index `i : Fin t` (modulo `t`) at which `a (i + 1) < a i`. -/
def IsCyclicSeq (a : Fin t → α) : Prop :=
  Set.Subsingleton {i : Fin t | a ⟨(i.val + 1) % t, Nat.mod_lt _ i.pos⟩ < a i}

/-- Definitional unfolding of `IsCyclicSeq`. -/
theorem isCyclicSeq_def (a : Fin t → α) :
    IsCyclicSeq a ↔
      Set.Subsingleton {i : Fin t | a ⟨(i.val + 1) % t, Nat.mod_lt _ i.pos⟩ < a i} :=
  Iff.rfl

private lemma fin_next_eq_add_one [NeZero t] (i : Fin t) :
    (⟨(i.val + 1) % t, Nat.mod_lt _ i.pos⟩ : Fin t) = i + 1 := by
  ext
  simp [Fin.val_add, Nat.add_mod_mod]

/-- Definitional unfolding of `IsCyclicSeq` in terms of `i + 1` when `[NeZero t]`. -/
theorem isCyclicSeq_def_neZero [NeZero t] (a : Fin t → α) :
    IsCyclicSeq a ↔ Set.Subsingleton {i : Fin t | a (i + 1) < a i} := by
  simp only [isCyclicSeq_def, fin_next_eq_add_one]

@[simp, grind =]
theorem isCyclicSeq_iff [NeZero t] {a : Fin t → α} :
    IsCyclicSeq a ↔ ∀ i j : Fin t, a (i + 1) < a i → a (j + 1) < a j → i = j := by
  rw [isCyclicSeq_def_neZero]
  exact ⟨fun h i j hi hj ↦ h hi hj, fun h i hi j hj ↦ h i j hi hj⟩

@[simp]
theorem isCyclicSeq_zero (a : Fin 0 → α) : IsCyclicSeq a := by
  intro i hi
  exact i.elim0

/-- A finite sequence `a : Fin t → α` is anti-cyclic (has anti-clockwise orientation) if there is
at most one index `i : Fin t` (modulo `t`) at which `a i < a (i + 1)`. -/
def IsAntiCyclicSeq (a : Fin t → α) : Prop :=
  Set.Subsingleton {i : Fin t | a i < a ⟨(i.val + 1) % t, Nat.mod_lt _ i.pos⟩}

/-- Definitional unfolding of `IsAntiCyclicSeq`. -/
theorem isAntiCyclicSeq_def (a : Fin t → α) :
    IsAntiCyclicSeq a ↔
      Set.Subsingleton {i : Fin t | a i < a ⟨(i.val + 1) % t, Nat.mod_lt _ i.pos⟩} :=
  Iff.rfl

/-- Definitional unfolding of `IsAntiCyclicSeq` in terms of `i + 1` when `[NeZero t]`. -/
theorem isAntiCyclicSeq_def_neZero [NeZero t] (a : Fin t → α) :
    IsAntiCyclicSeq a ↔ Set.Subsingleton {i : Fin t | a i < a (i + 1)} := by
  simp only [isAntiCyclicSeq_def, fin_next_eq_add_one]

@[simp, grind =]
theorem isAntiCyclicSeq_iff [NeZero t] {a : Fin t → α} :
    IsAntiCyclicSeq a ↔ ∀ i j : Fin t, a i < a (i + 1) → a j < a (j + 1) → i = j := by
  rw [isAntiCyclicSeq_def_neZero]
  exact ⟨fun h i j hi hj ↦ h hi hj, fun h i hi j hj ↦ h i j hi hj⟩

@[simp]
theorem isAntiCyclicSeq_zero (a : Fin 0 → α) : IsAntiCyclicSeq a := by
  intro i hi
  exact i.elim0

/-- Composing a sequence with `OrderDual.toDual` converts anti-cyclicity into cyclicity. -/
theorem isCyclicSeq_toDual_comp_iff {a : Fin t → α} :
    IsCyclicSeq (OrderDual.toDual ∘ a) ↔ IsAntiCyclicSeq a := by
  simp only [isCyclicSeq_def, isAntiCyclicSeq_def, Function.comp_apply,
    OrderDual.toDual_lt_toDual]

/-- Composing a sequence with `OrderDual.toDual` converts cyclicity into anti-cyclicity. -/
theorem isAntiCyclicSeq_toDual_comp_iff {a : Fin t → α} :
    IsAntiCyclicSeq (OrderDual.toDual ∘ a) ↔ IsCyclicSeq a := by
  simp only [isAntiCyclicSeq_def, isCyclicSeq_def, Function.comp_apply,
    OrderDual.toDual_lt_toDual]

/-- Every constant sequence is cyclic. -/
theorem IsCyclicSeq.const (c : α) : IsCyclicSeq (fun _ : Fin t ↦ c) := by
  intro i hi
  exact absurd hi (lt_irrefl c)

/-- Every constant sequence is anti-cyclic. -/
theorem IsAntiCyclicSeq.const (c : α) : IsAntiCyclicSeq (fun _ : Fin t ↦ c) := by
  intro i hi
  exact absurd hi (lt_irrefl c)

private lemma fin_val_add_one_of_lt {n : ℕ} [NeZero n] {i : Fin n} (h : (i : ℕ) + 1 < n) :
    (i + 1 : Fin n).val = (i : ℕ) + 1 := by
  rw [Fin.val_add, Fin.val_one']
  have hn : 1 ≤ n := NeZero.pos n
  rcases eq_or_lt_of_le hn with rfl | hn1
  · omega
  · simp [Nat.mod_eq_of_lt hn1, Nat.mod_eq_of_lt h]

private lemma fin_val_add_ge {n : ℕ} {a b : Fin n} (h : n ≤ a.val + b.val) :
    (a + b : Fin n).val = a.val + b.val - n := by
  rw [Fin.val_add, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt]
  have := a.isLt
  have := b.isLt
  omega

private lemma fin_val_sub_of_le {n : ℕ} {x j : Fin n} (h : j ≤ x) :
    (x - j : Fin n).val = x.val - j.val := by
  rw [Fin.coe_sub_iff_le.mpr h]

private lemma fin_val_sub_of_lt {n : ℕ} {x j : Fin n} (h : x < j) :
    (x - j : Fin n).val = n - j.val + x.val := by
  rw [Fin.val_sub]
  have hlt : n - j.val + x.val < n := by
    have := Fin.lt_def.mp h
    have := j.isLt
    omega
  exact Nat.mod_eq_of_lt hlt

private lemma fin_neg_one_eq_last (m : ℕ) : (-1 : Fin (m + 1)) = Fin.last m :=
  Fin.ext (by simp [Fin.coe_neg_one])

private lemma fin_add_one_eq_zero_of_lt_self {n : ℕ} [NeZero n] {i : Fin n}
    (h : i + 1 < i) : i + 1 = 0 := by
  by_contra hne
  have hlt : (i : ℕ) + 1 < n := by
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt i.isLt) with h' | h'
    · exact h'
    · exfalso
      apply hne
      ext
      rw [Fin.val_add, Fin.val_one']
      have hn : 1 ≤ n := NeZero.pos n
      rcases eq_or_lt_of_le hn with rfl | hn1
      · omega
      · rw [Nat.mod_eq_of_lt hn1, Fin.val_zero, show (i : ℕ) + 1 = n by omega, Nat.mod_self]
  have hlt' : i < i + 1 := Fin.lt_def.mpr (by rw [fin_val_add_one_of_lt hlt]; omega)
  exact (lt_asymm h hlt').elim

/-- Every monotone sequence on `Fin t` is cyclic. -/
theorem IsCyclicSeq.of_monotone {a : Fin t → α} (ha : Monotone a) : IsCyclicSeq a := by
  cases t with
  | zero => exact isCyclicSeq_zero a
  | succ m =>
    rw [isCyclicSeq_iff]
    intro i j hi hj
    have hi' : ¬ i ≤ i + 1 := fun hle ↦ (not_le_of_gt hi) (ha hle)
    have hj' : ¬ j ≤ j + 1 := fun hle ↦ (not_le_of_gt hj) (ha hle)
    have hi0 : i + 1 = 0 := fin_add_one_eq_zero_of_lt_self (lt_of_not_ge hi')
    have hj0 : j + 1 = 0 := fin_add_one_eq_zero_of_lt_self (lt_of_not_ge hj')
    exact add_right_cancel (hi0.trans hj0.symm)

/-- Every antitone sequence on `Fin t` is anti-cyclic. -/
theorem IsAntiCyclicSeq.of_antitone {a : Fin t → α} (ha : Antitone a) : IsAntiCyclicSeq a := by
  rw [← isCyclicSeq_toDual_comp_iff]
  exact IsCyclicSeq.of_monotone (fun _ _ h ↦ OrderDual.toDual_le_toDual.mpr (ha h))

/-- Cyclicity is invariant under cyclic rotation of the index. -/
theorem IsCyclicSeq.rotate [NeZero t] (a : Fin t → α) (j : Fin t) :
    IsCyclicSeq (fun k : Fin t ↦ a (k + j)) ↔ IsCyclicSeq a := by
  simp only [isCyclicSeq_iff]
  constructor
  · intro h i₁ i₂ h₁ h₂
    have hsub := h (i₁ - j) (i₂ - j)
      (by simpa [sub_add_cancel, add_right_comm] using h₁)
      (by simpa [sub_add_cancel, add_right_comm] using h₂)
    exact sub_left_inj.mp hsub
  · intro h k₁ k₂ h₁ h₂
    have hadd := h (k₁ + j) (k₂ + j)
      (by simpa [add_right_comm] using h₁)
      (by simpa [add_right_comm] using h₂)
    exact add_right_cancel hadd

/-- Anti-cyclicity is invariant under cyclic rotation of the index. -/
theorem IsAntiCyclicSeq.rotate [NeZero t] (a : Fin t → α) (j : Fin t) :
    IsAntiCyclicSeq (fun k : Fin t ↦ a (k + j)) ↔ IsAntiCyclicSeq a := by
  simpa [← isCyclicSeq_toDual_comp_iff, Function.comp_def] using
    IsCyclicSeq.rotate (OrderDual.toDual ∘ a) j

private lemma monotone_of_forall_ne_neg_one_le_add_one {n : ℕ} [NeZero n] {b : Fin n → α}
    (hb : ∀ k : Fin n, k + 1 ≠ 0 → b k ≤ b (k + 1)) : Monotone b := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    refine Fin.monotone_iff_le_succ.mpr fun k ↦ ?_
    have hklt : (k.castSucc : ℕ) + 1 < m + 1 := Nat.succ_lt_succ k.isLt
    have hval : (k.castSucc + 1 : Fin (m + 1)).val = (k.castSucc : ℕ) + 1 :=
      fin_val_add_one_of_lt hklt
    have hne : k.castSucc + 1 ≠ 0 := by
      intro h
      have h0 : (k.castSucc + 1 : Fin (m + 1)).val = 0 := by simp [h]
      rw [hval] at h0
      omega
    have hstep := hb k.castSucc hne
    have heq : k.castSucc + 1 = k.succ := Fin.ext (by rw [hval]; simp)
    simpa [heq] using hstep

/-- A sequence of positive length is cyclic if and only if some cyclic rotation of it is
monotone. -/
theorem isCyclicSeq_iff_exists_monotone_rotate [NeZero t] {a : Fin t → α} :
    IsCyclicSeq a ↔ ∃ j : Fin t, Monotone (fun k : Fin t ↦ a (k + j)) := by
  constructor
  · intro ha
    rw [isCyclicSeq_iff] at ha
    by_cases hex : ∃ i : Fin t, a (i + 1) < a i
    · obtain ⟨i, hi⟩ := hex
      refine ⟨i + 1, monotone_of_forall_ne_neg_one_le_add_one fun k hk ↦ ?_⟩
      by_contra hlt
      rw [not_le] at hlt
      have hne : k + (i + 1) ≠ i := by
        intro heq
        apply hk
        have : k + 1 + i = 0 + i := by
          calc k + 1 + i = k + (i + 1) := by ac_rfl
            _ = i := heq
            _ = 0 + i := (zero_add i).symm
        exact add_right_cancel this
      have hdrop : a ((k + (i + 1)) + 1) < a (k + (i + 1)) := by
        simpa [add_assoc, add_left_comm, add_comm] using hlt
      exact hne (ha _ _ hdrop hi)
    · push Not at hex
      refine ⟨0, monotone_of_forall_ne_neg_one_le_add_one fun k _ ↦ ?_⟩
      simpa using hex k
  · rintro ⟨j, hj⟩
    exact (IsCyclicSeq.rotate a j).mp (IsCyclicSeq.of_monotone hj)

/-- A sequence of positive length is anti-cyclic if and only if some cyclic rotation of it is
antitone. -/
theorem isAntiCyclicSeq_iff_exists_antitone_rotate [NeZero t] {a : Fin t → α} :
    IsAntiCyclicSeq a ↔ ∃ j : Fin t, Antitone (fun k : Fin t ↦ a (k + j)) := by
  rw [← isCyclicSeq_toDual_comp_iff, isCyclicSeq_iff_exists_monotone_rotate]
  refine exists_congr fun j ↦ ?_
  exact ⟨fun h _ _ hxy ↦ OrderDual.toDual_le_toDual.mp (h hxy),
    fun h _ _ hxy ↦ OrderDual.toDual_le_toDual.mpr (h hxy)⟩

/-- If a sequence of positive length is not constant, then at most one cyclic rotation of it is
monotone. -/
theorem eq_of_monotone_rotate [NeZero t] {a : Fin t → α} (hnc : ∃ x y : Fin t, a x ≠ a y)
    {j₁ j₂ : Fin t} (h₁ : Monotone (fun k : Fin t ↦ a (k + j₁)))
    (h₂ : Monotone (fun k : Fin t ↦ a (k + j₂))) : j₁ = j₂ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne t)
  have hcyc : IsCyclicSeq a :=
    (IsCyclicSeq.rotate a j₁).mp (IsCyclicSeq.of_monotone h₁)
  rw [isCyclicSeq_iff] at hcyc
  have drop_of_mono : ∀ {j : Fin (m + 1)}, Monotone (fun k : Fin (m + 1) ↦ a (k + j)) →
      a ((j - 1) + 1) < a (j - 1) := by
    intro j hj
    have hlt : a (0 + j) < a (Fin.last m + j) := by
      rcases lt_or_eq_of_le (hj (Fin.zero_le (Fin.last m))) with hlt' | heq
      · exact hlt'
      · exfalso
        obtain ⟨x, y, hxy⟩ := hnc
        have hconst : ∀ z : Fin (m + 1), a (z + j) = a (0 + j) := fun z ↦
          le_antisymm
            (calc a (z + j) ≤ a (Fin.last m + j) := hj (Fin.le_last z)
              _ = a (0 + j) := heq.symm)
            (hj (Fin.zero_le z))
        have hx := hconst (x - j)
        have hy := hconst (y - j)
        simp only [sub_add_cancel] at hx hy
        exact hxy (hx.trans hy.symm)
    have hlast : Fin.last m + j = j - 1 := by
      simp [← fin_neg_one_eq_last, sub_eq_add_neg, add_comm]
    simpa [hlast] using hlt
  have hd₁ := drop_of_mono h₁
  have hd₂ := drop_of_mono h₂
  have heq : j₁ - 1 = j₂ - 1 := hcyc _ _ hd₁ hd₂
  exact sub_left_inj.mp heq

/-- If a sequence of positive length is not constant, then it is cyclic if and only if there is
a unique cyclic rotation making it monotone. -/
theorem isCyclicSeq_iff_existsUnique_monotone_rotate [NeZero t] {a : Fin t → α}
    (hnc : ∃ x y : Fin t, a x ≠ a y) :
    IsCyclicSeq a ↔ ∃! j : Fin t, Monotone (fun k : Fin t ↦ a (k + j)) := by
  constructor
  · intro ha
    obtain ⟨j, hj⟩ := isCyclicSeq_iff_exists_monotone_rotate.mp ha
    exact ⟨j, hj, fun j' hj' ↦ eq_of_monotone_rotate hnc hj' hj⟩
  · rintro ⟨j, hj, -⟩
    exact isCyclicSeq_iff_exists_monotone_rotate.mpr ⟨j, hj⟩

/-- If a sequence of positive length is not constant, then at most one cyclic rotation of it is
antitone. -/
theorem eq_of_antitone_rotate [NeZero t] {a : Fin t → α} (hnc : ∃ x y : Fin t, a x ≠ a y)
    {j₁ j₂ : Fin t} (h₁ : Antitone (fun k : Fin t ↦ a (k + j₁)))
    (h₂ : Antitone (fun k : Fin t ↦ a (k + j₂))) : j₁ = j₂ :=
  eq_of_monotone_rotate (a := OrderDual.toDual ∘ a)
    (let ⟨x, y, hxy⟩ := hnc; ⟨x, y, fun h ↦ hxy (OrderDual.toDual.injective h)⟩)
    (fun _ _ hxy ↦ OrderDual.toDual_le_toDual.mpr (h₁ hxy))
    (fun _ _ hxy ↦ OrderDual.toDual_le_toDual.mpr (h₂ hxy))

/-- If a sequence of positive length is not constant, then it is anti-cyclic if and only if there
is a unique cyclic rotation making it antitone. -/
theorem isAntiCyclicSeq_iff_existsUnique_antitone_rotate [NeZero t] {a : Fin t → α}
    (hnc : ∃ x y : Fin t, a x ≠ a y) :
    IsAntiCyclicSeq a ↔ ∃! j : Fin t, Antitone (fun k : Fin t ↦ a (k + j)) := by
  constructor
  · intro ha
    obtain ⟨j, hj⟩ := isAntiCyclicSeq_iff_exists_antitone_rotate.mp ha
    exact ⟨j, hj, fun j' hj' ↦ eq_of_antitone_rotate hnc hj' hj⟩
  · rintro ⟨j, hj, -⟩
    exact isAntiCyclicSeq_iff_exists_antitone_rotate.mpr ⟨j, hj⟩

omit [LinearOrder α] in
private lemma range_rotate_eq [NeZero t] (a : Fin t → α) (j : Fin t) :
    Set.range (fun k : Fin t ↦ a (k + j)) = Set.range a := by
  ext y
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k + j, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k - j, by simp⟩

private lemma eq_of_monotone_of_forall_not_lt {m : ℕ} {b : Fin (m + 1) → α} (hb : Monotone b)
    {l k : Fin (m + 1)} (hlk : l ≤ k)
    (hstep : ∀ p : Fin (m + 1), l ≤ p → p < k → ¬ b p < b (p + 1)) : b k = b l := by
  have hmain : ∀ v : ℕ, ∀ k : Fin (m + 1), k.val = v → l ≤ k →
      (∀ p : Fin (m + 1), l ≤ p → p < k → ¬ b p < b (p + 1)) → b k = b l := by
    intro v
    induction v using Nat.strong_induction_on with
    | ind v ih =>
      intro k hkval hlk hstep
      rcases eq_or_lt_of_le hlk with rfl | hlt
      · rfl
      · have hkpos : 0 < k.val := by
          have := Fin.lt_def.mp hlt
          omega
        let p : Fin (m + 1) := ⟨k.val - 1, by omega⟩
        have hp_val : p.val = k.val - 1 := rfl
        have hp_lt_k : p < k := Fin.lt_def.mpr (by rw [hp_val]; omega)
        have hl_le_p : l ≤ p := Fin.le_def.mpr (by
          have := Fin.lt_def.mp hlt
          rw [hp_val]
          omega)
        have hp_add_lt : p.val + 1 < m + 1 := by rw [hp_val]; omega
        have hp_add : p + 1 = k := Fin.ext (by rw [fin_val_add_one_of_lt hp_add_lt, hp_val]; omega)
        have hnot : ¬ b p < b (p + 1) := hstep p hl_le_p hp_lt_k
        have hle : b p ≤ b (p + 1) := hb (by rw [hp_add]; exact hp_lt_k.le)
        have hpk : b p = b k := by
          rw [← hp_add]
          exact le_antisymm hle (not_lt.mp hnot)
        have hp_lt_v : p.val < v := by rw [← hkval, hp_val]; omega
        rw [← hpk]
        exact ih p.val hp_lt_v p rfl hl_le_p
          (fun q hq1 hq2 ↦ hstep q hq1 (lt_trans hq2 hp_lt_k))
  exact hmain k.val k rfl hlk hstep

private lemma isAntiCyclicSeq_of_monotone_iff_ncard_le_two {m : ℕ} {b : Fin (m + 1) → α}
    (hb : Monotone b) : IsAntiCyclicSeq b ↔ (Set.range b).ncard ≤ 2 := by
  have hcast : ∀ {i : Fin (m + 1)}, i ≠ Fin.last m → i.val + 1 < m + 1 := by
    intro i hi
    have := i.isLt
    have hne : i.val ≠ m := fun h ↦ hi (Fin.ext h)
    omega
  have hdrop : ∀ {i : Fin (m + 1)}, b i < b (i + 1) → i ≠ Fin.last m := by
    intro i hi hlast
    rw [hlast] at hi
    have hadd : Fin.last m + 1 = 0 := by
      rw [← fin_neg_one_eq_last, neg_add_cancel]
    rw [hadd] at hi
    exact (not_le_of_gt hi) (hb (Fin.zero_le (Fin.last m)))
  constructor
  · intro hanti
    rw [isAntiCyclicSeq_iff] at hanti
    by_cases hex : ∃ i : Fin (m + 1), b i < b (i + 1)
    · obtain ⟨i₀, hi₀⟩ := hex
      have hi₀_last : i₀ ≠ Fin.last m := hdrop hi₀
      have hsub : Set.range b ⊆ {b 0, b (i₀ + 1)} := by
        rintro _ ⟨k, rfl⟩
        rcases le_or_gt k i₀ with hk | hk
        · left
          exact eq_of_monotone_of_forall_not_lt hb (Fin.zero_le k) fun p _ hp_lt hbp ↦ by
            have := hanti _ _ hbp hi₀
            rw [this] at hp_lt
            exact (not_le_of_gt hp_lt) hk
        · right
          have hi₀_add_val : (i₀ + 1 : Fin (m + 1)).val = i₀.val + 1 :=
            fin_val_add_one_of_lt (hcast hi₀_last)
          have hi₀_le_k : i₀ + 1 ≤ k := Fin.le_def.mpr (by rw [hi₀_add_val]; exact hk)
          exact eq_of_monotone_of_forall_not_lt hb hi₀_le_k fun p hp_ge _ hbp ↦ by
            have hp_ne : p ≠ i₀ := by
              intro heq
              rw [heq] at hp_ge
              have hlt' : i₀ < i₀ + 1 := Fin.lt_def.mpr (by rw [hi₀_add_val]; omega)
              exact (not_le_of_gt hlt') hp_ge
            exact hp_ne (hanti _ _ hbp hi₀)
      calc (Set.range b).ncard ≤ ({b 0, b (i₀ + 1)} : Set α).ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ 2 := (Set.ncard_insert_le (b 0) {b (i₀ + 1)}).trans (by simp)
    · push Not at hex
      have hsub : Set.range b ⊆ {b 0} := by
        rintro _ ⟨k, rfl⟩
        rw [Set.mem_singleton_iff]
        exact eq_of_monotone_of_forall_not_lt hb (Fin.zero_le k) fun p _ _ hbp ↦
          not_lt_of_ge (hex p) hbp
      calc (Set.range b).ncard ≤ ({b 0} : Set α).ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ 2 := by simp
  · intro hcard
    rw [isAntiCyclicSeq_iff]
    intro i j hi hj
    by_contra hne
    wlog hij : i < j generalizing i j
    · exact this j i hj hi (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hij) (Ne.symm hne))
    have hi_last : i ≠ Fin.last m := hdrop hi
    have hi_add : i + 1 ≤ j := Fin.le_def.mpr (by
      rw [fin_val_add_one_of_lt (hcast hi_last)]
      exact Fin.lt_def.mp hij)
    have hlt1 : b i < b (i + 1) := hi
    have hle2 : b (i + 1) ≤ b j := hb hi_add
    have hlt3 : b j < b (j + 1) := hj
    have hsub : {b i, b (i + 1), b (j + 1)} ⊆ Set.range b := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> exact Set.mem_range_self _
    have h3 : ({b i, b (i + 1), b (j + 1)} : Set α).ncard = 3 := by
      have h12 : b i ≠ b (i + 1) := hlt1.ne
      have h13 : b i ≠ b (j + 1) := ((lt_of_lt_of_le hlt1 hle2).trans hlt3).ne
      have h23 : b (i + 1) ≠ b (j + 1) := (lt_of_le_of_lt hle2 hlt3).ne
      rw [Set.ncard_insert_of_notMem (by simp [h12, h13]), Set.ncard_pair h23]
    have hle : 3 ≤ (Set.range b).ncard := by
      rw [← h3]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    omega

/-- A cyclic sequence is anti-cyclic if and only if it takes at most two distinct values. -/
theorem isCyclicSeq_and_isAntiCyclicSeq_iff {a : Fin t → α} (ha : IsCyclicSeq a) :
    IsAntiCyclicSeq a ↔ (Set.range a).ncard ≤ 2 := by
  cases t with
  | zero =>
    simp [Set.range_eq_empty]
  | succ m =>
    obtain ⟨j, hj⟩ := isCyclicSeq_iff_exists_monotone_rotate.mp ha
    rw [← IsAntiCyclicSeq.rotate a j, ← range_rotate_eq a j]
    exact isAntiCyclicSeq_of_monotone_iff_ncard_le_two hj

omit [LinearOrder α] in
private lemma ncard_le_two_iff_subsingleton_or_pair {s : Set α} (hs : s.Finite) :
    s.ncard ≤ 2 ↔ s.Subsingleton ∨ ∃ x y : α, s = {x, y} := by
  constructor
  · intro h
    by_cases hsub : s.Subsingleton
    · exact Or.inl hsub
    · right
      rw [Set.not_subsingleton_iff] at hsub
      obtain ⟨x, hx, y, hy, hxy⟩ := hsub
      refine ⟨x, y, Set.Subset.antisymm ?_ ?_⟩
      · intro z hz
        by_contra hnot
        have h3 : ({x, y, z} : Set α).ncard = 3 := by
          have hzx : x ≠ z := fun heq ↦ hnot (by simp [heq])
          have hzy : y ≠ z := fun heq ↦ hnot (by simp [heq])
          rw [Set.ncard_insert_of_notMem (by simp [hxy, hzx]), Set.ncard_pair hzy]
        have hsub3 : {x, y, z} ⊆ s := by
          intro w hw
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
          rcases hw with rfl | rfl | rfl <;> assumption
        have := Set.ncard_le_ncard hsub3 hs
        omega
      · intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl <;> assumption
  · rintro (hsub | ⟨x, y, rfl⟩)
    · rcases hsub.eq_empty_or_singleton with rfl | ⟨x, rfl⟩ <;> simp
    · exact (Set.ncard_insert_le x {y}).trans (by simp)

/-- A cyclic sequence is anti-cyclic if and only if its range is a subsingleton or a pair. -/
theorem isCyclicSeq_and_isAntiCyclicSeq_iff_subsingleton_or_pair {a : Fin t → α}
    (ha : IsCyclicSeq a) :
    IsAntiCyclicSeq a ↔ (Set.range a).Subsingleton ∨ ∃ x y : α, Set.range a = {x, y} := by
  rw [isCyclicSeq_and_isAntiCyclicSeq_iff ha,
    ncard_le_two_iff_subsingleton_or_pair (Set.finite_range a)]

/-- An anti-cyclic sequence is cyclic if and only if it takes at most two distinct values. -/
theorem isAntiCyclicSeq_and_isCyclicSeq_iff {a : Fin t → α} (ha : IsAntiCyclicSeq a) :
    IsCyclicSeq a ↔ (Set.range a).ncard ≤ 2 := by
  have ha' : IsCyclicSeq (OrderDual.toDual ∘ a) := isCyclicSeq_toDual_comp_iff.mpr ha
  have hr : (Set.range (OrderDual.toDual ∘ a)).ncard = (Set.range a).ncard := by
    rw [Set.range_comp]
    exact Set.ncard_image_of_injective (Set.range a) OrderDual.toDual.injective
  rw [← isAntiCyclicSeq_toDual_comp_iff, isCyclicSeq_and_isAntiCyclicSeq_iff ha', hr]

/-- An anti-cyclic sequence is cyclic if and only if its range is a subsingleton or a pair. -/
theorem isAntiCyclicSeq_and_isCyclicSeq_iff_subsingleton_or_pair {a : Fin t → α}
    (ha : IsAntiCyclicSeq a) :
    IsCyclicSeq a ↔ (Set.range a).Subsingleton ∨ ∃ x y : α, Set.range a = {x, y} := by
  rw [isAntiCyclicSeq_and_isCyclicSeq_iff ha,
    ncard_le_two_iff_subsingleton_or_pair (Set.finite_range a)]

/-- The reversed sequence `(a_{t-1}, ..., a_0)` of `a : Fin t → α`. -/
def revSeq {α : Type*} {t : ℕ} (a : Fin t → α) : Fin t → α :=
  fun i ↦ a i.rev

/-- Definitional unfolding of `revSeq`. -/
theorem revSeq_def {α : Type*} {t : ℕ} (a : Fin t → α) :
    revSeq a = fun i ↦ a i.rev :=
  rfl

@[simp, grind =]
theorem revSeq_apply {α : Type*} {t : ℕ} (a : Fin t → α) (i : Fin t) :
    revSeq a i = a i.rev :=
  rfl

@[simp]
theorem revSeq_revSeq {α : Type*} {t : ℕ} (a : Fin t → α) :
    revSeq (revSeq a) = a := by
  ext i
  simp

/-- The range of `revSeq a` equals the range of `a`. -/
@[simp]
theorem range_revSeq {α : Type*} {t : ℕ} (a : Fin t → α) :
    Set.range (revSeq a) = Set.range a := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i.rev, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i.rev, by simp⟩

/-- The reversed sequence `revSeq a` is cyclic if and only if `a` is anti-cyclic. -/
theorem isCyclicSeq_revSeq_iff {a : Fin t → α} :
    IsCyclicSeq (revSeq a) ↔ IsAntiCyclicSeq a := by
  cases t with
  | zero => simp
  | succ m =>
    have hrev : ∀ i : Fin (m + 1), (i + 1).rev + 1 = i.rev := fun i ↦ by
      rw [Fin.rev_add, sub_add_cancel]
    simp only [isCyclicSeq_iff, isAntiCyclicSeq_iff, revSeq_apply]
    constructor
    · intro h i j hi hj
      have h1 : a ((i.rev - 1 + 1).rev) < a ((i.rev - 1).rev) := by
        simpa [Fin.rev_sub, Fin.rev_rev, sub_add_cancel] using hi
      have h2 : a ((j.rev - 1 + 1).rev) < a ((j.rev - 1).rev) := by
        simpa [Fin.rev_sub, Fin.rev_rev, sub_add_cancel] using hj
      have heq := h (i.rev - 1) (j.rev - 1) h1 h2
      exact Fin.rev_injective (sub_left_inj.mp heq)
    · intro h i j hi hj
      have hi' : a ((i + 1).rev) < a ((i + 1).rev + 1) := by simpa [hrev i] using hi
      have hj' : a ((j + 1).rev) < a ((j + 1).rev + 1) := by simpa [hrev j] using hj
      have heq := h _ _ hi' hj'
      exact add_right_cancel (Fin.rev_injective heq)

/-- The reversed sequence `revSeq a` is anti-cyclic if and only if `a` is cyclic. -/
theorem isAntiCyclicSeq_revSeq_iff {a : Fin t → α} :
    IsAntiCyclicSeq (revSeq a) ↔ IsCyclicSeq a := by
  have := isCyclicSeq_revSeq_iff (a := revSeq a)
  simpa using this.symm

/-- Any monotone subsequence of a cyclic sequence is cyclic. -/
theorem IsCyclicSeq.comp_monotone {r : ℕ} {a : Fin t → α} (ha : IsCyclicSeq a)
    {f : Fin r → Fin t} (hf : Monotone f) : IsCyclicSeq (a ∘ f) := by
  cases r with
  | zero => exact isCyclicSeq_zero (a ∘ f)
  | succ r' =>
    have ht : NeZero t := ⟨(f 0).pos.ne'⟩
    obtain ⟨j, hj⟩ := isCyclicSeq_iff_exists_monotone_rotate.mp ha
    by_cases hex : ∃ k : Fin (r' + 1), j ≤ f k
    · classical
      let S : Finset (Fin (r' + 1)) := Finset.univ.filter (fun k ↦ j ≤ f k)
      have hSne : S.Nonempty := by
        obtain ⟨k, hk⟩ := hex
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
      let k₀ : Fin (r' + 1) := S.min' hSne
      have hk₀_mem : j ≤ f k₀ := (Finset.mem_filter.mp (S.min'_mem hSne)).2
      have hk₀_min : ∀ k : Fin (r' + 1), j ≤ f k → k₀ ≤ k := fun k hk ↦
        S.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
      refine isCyclicSeq_iff_exists_monotone_rotate.mpr ⟨k₀, fun m₁ m₂ hm ↦ ?_⟩
      have hsub_le : f (m₁ + k₀) - j ≤ f (m₂ + k₀) - j := by
        by_cases h1 : (m₁ : ℕ) + (k₀ : ℕ) < r' + 1
        · have hm₁_val : (m₁ + k₀ : Fin (r' + 1)).val = (m₁ : ℕ) + (k₀ : ℕ) := by
            rw [Fin.val_add, Nat.mod_eq_of_lt h1]
          have hge1 : j ≤ f (m₁ + k₀) := by
            have hk0_le : k₀ ≤ m₁ + k₀ := Fin.le_def.mpr (by rw [hm₁_val]; omega)
            exact le_trans hk₀_mem (hf hk0_le)
          by_cases h2 : (m₂ : ℕ) + (k₀ : ℕ) < r' + 1
          · have hm₂_val : (m₂ + k₀ : Fin (r' + 1)).val = (m₂ : ℕ) + (k₀ : ℕ) := by
              rw [Fin.val_add, Nat.mod_eq_of_lt h2]
            have hm_le : m₁ + k₀ ≤ m₂ + k₀ := Fin.le_def.mpr (by
              rw [hm₁_val, hm₂_val]
              have := Fin.le_def.mp hm
              omega)
            have hge2 : j ≤ f (m₂ + k₀) := le_trans hge1 (hf hm_le)
            rw [Fin.le_def, fin_val_sub_of_le hge1, fin_val_sub_of_le hge2]
            exact Nat.sub_le_sub_right (Fin.le_def.mp (hf hm_le)) _
          · have hm₂_val :
                (m₂ + k₀ : Fin (r' + 1)).val = (m₂ : ℕ) + (k₀ : ℕ) - (r' + 1) :=
              fin_val_add_ge (le_of_not_gt h2)
            have hlt2 : f (m₂ + k₀) < j := by
              by_contra hnot
              rw [not_lt] at hnot
              have hle_k0 := hk₀_min _ hnot
              have hm2lt := m₂.isLt
              have hval : (m₂ + k₀ : Fin (r' + 1)).val < k₀.val := by rw [hm₂_val]; omega
              exact (not_le_of_gt (Fin.lt_def.mpr hval)) hle_k0
            rw [Fin.le_def, fin_val_sub_of_le hge1, fin_val_sub_of_lt hlt2]
            have := (f (m₁ + k₀)).isLt
            omega
        · have h2 : ¬ (m₂ : ℕ) + (k₀ : ℕ) < r' + 1 := by
            have := Fin.le_def.mp hm
            omega
          have hm₁_val :
              (m₁ + k₀ : Fin (r' + 1)).val = (m₁ : ℕ) + (k₀ : ℕ) - (r' + 1) :=
            fin_val_add_ge (le_of_not_gt h1)
          have hm₂_val :
              (m₂ + k₀ : Fin (r' + 1)).val = (m₂ : ℕ) + (k₀ : ℕ) - (r' + 1) :=
            fin_val_add_ge (le_of_not_gt h2)
          have hlt1 : f (m₁ + k₀) < j := by
            by_contra hnot
            rw [not_lt] at hnot
            have hle_k0 := hk₀_min _ hnot
            have hm1lt := m₁.isLt
            have hval : (m₁ + k₀ : Fin (r' + 1)).val < k₀.val := by rw [hm₁_val]; omega
            exact (not_le_of_gt (Fin.lt_def.mpr hval)) hle_k0
          have hlt2 : f (m₂ + k₀) < j := by
            by_contra hnot
            rw [not_lt] at hnot
            have hle_k0 := hk₀_min _ hnot
            have hm2lt := m₂.isLt
            have hval : (m₂ + k₀ : Fin (r' + 1)).val < k₀.val := by rw [hm₂_val]; omega
            exact (not_le_of_gt (Fin.lt_def.mpr hval)) hle_k0
          have hm_le : m₁ + k₀ ≤ m₂ + k₀ := by
            rw [Fin.le_def, hm₁_val, hm₂_val]
            have := Fin.le_def.mp hm
            have hge1 : r' + 1 ≤ (m₁ : ℕ) + (k₀ : ℕ) := le_of_not_gt h1
            omega
          have hfle : (f (m₁ + k₀)).val ≤ (f (m₂ + k₀)).val := Fin.le_def.mp (hf hm_le)
          rw [Fin.le_def, fin_val_sub_of_lt hlt1, fin_val_sub_of_lt hlt2]
          omega
      simpa [Function.comp_apply, sub_add_cancel] using hj hsub_le
    · push Not at hex
      refine isCyclicSeq_iff_exists_monotone_rotate.mpr ⟨0, fun m₁ m₂ hm ↦ ?_⟩
      have hfle : (f m₁).val ≤ (f m₂).val := Fin.le_def.mp (hf hm)
      have hsub_le : f m₁ - j ≤ f m₂ - j := by
        rw [Fin.le_def, fin_val_sub_of_lt (hex m₁), fin_val_sub_of_lt (hex m₂)]
        omega
      simpa [Function.comp_apply, sub_add_cancel] using hj hsub_le

/-- Any strictly monotone subsequence of a cyclic sequence is cyclic. -/
theorem IsCyclicSeq.comp_strictMono {r : ℕ} {a : Fin t → α} (ha : IsCyclicSeq a)
    {f : Fin r → Fin t} (hf : StrictMono f) : IsCyclicSeq (a ∘ f) :=
  ha.comp_monotone hf.monotone

/-- Any monotone subsequence of an anti-cyclic sequence is anti-cyclic. -/
theorem IsAntiCyclicSeq.comp_monotone {r : ℕ} {a : Fin t → α} (ha : IsAntiCyclicSeq a)
    {f : Fin r → Fin t} (hf : Monotone f) : IsAntiCyclicSeq (a ∘ f) := by
  rw [← isCyclicSeq_toDual_comp_iff]
  exact (isCyclicSeq_toDual_comp_iff.mpr ha).comp_monotone hf

/-- Any strictly monotone subsequence of an anti-cyclic sequence is anti-cyclic. -/
theorem IsAntiCyclicSeq.comp_strictMono {r : ℕ} {a : Fin t → α} (ha : IsAntiCyclicSeq a)
    {f : Fin r → Fin t} (hf : StrictMono f) : IsAntiCyclicSeq (a ∘ f) :=
  ha.comp_monotone hf.monotone

end CyclicSequences

section ShiftedOrder

/-- The shifted total order `≤_k` on `Fin n` defined by `i ≤_k j ↔ i - k ≤ j - k`. -/
@[instance_reducible]
def shiftedLinearOrder {n : ℕ} [NeZero n] (k : Fin n) : LinearOrder (Fin n) :=
  LinearOrder.lift' (fun i : Fin n ↦ i - k) (fun _ _ h ↦ sub_left_inj.mp h)

@[simp]
theorem shiftedLinearOrder_le_iff {n : ℕ} [NeZero n] (k i j : Fin n) :
    @LE.le (Fin n) (shiftedLinearOrder k).toLE i j ↔ i - k ≤ j - k :=
  Iff.rfl

@[simp]
theorem shiftedLinearOrder_lt_iff {n : ℕ} [NeZero n] (k i j : Fin n) :
    @LT.lt (Fin n) (shiftedLinearOrder k).toLT i j ↔ i - k < j - k :=
  Iff.rfl

/-- A sequence `a : Fin t → Fin n` is cyclic with respect to `shiftedLinearOrder k` if and only
if `fun i ↦ a i - k` is cyclic with respect to the standard order on `Fin n`. -/
theorem isCyclicSeq_shiftedLinearOrder_iff {n t : ℕ} [NeZero n] (k : Fin n)
    (a : Fin t → Fin n) :
    @IsCyclicSeq (Fin n) (shiftedLinearOrder k) t a ↔
      IsCyclicSeq (fun i : Fin t ↦ a i - k) := by
  simp only [isCyclicSeq_def, shiftedLinearOrder_lt_iff]

/-- A sequence `a : Fin t → Fin n` is anti-cyclic with respect to `shiftedLinearOrder k` if and
only if `fun i ↦ a i - k` is anti-cyclic with respect to the standard order on `Fin n`. -/
theorem isAntiCyclicSeq_shiftedLinearOrder_iff {n t : ℕ} [NeZero n] (k : Fin n)
    (a : Fin t → Fin n) :
    @IsAntiCyclicSeq (Fin n) (shiftedLinearOrder k) t a ↔
      IsAntiCyclicSeq (fun i : Fin t ↦ a i - k) := by
  simp only [isAntiCyclicSeq_def, shiftedLinearOrder_lt_iff]

private lemma isCyclicSeq_sub_const_of_isCyclicSeq {n t : ℕ} (k : Fin n)
    {a : Fin t → Fin n} (ha : IsCyclicSeq a) : IsCyclicSeq (fun i : Fin t ↦ a i - k) := by
  cases t with
  | zero => exact isCyclicSeq_zero _
  | succ m =>
    obtain ⟨j, hj⟩ := isCyclicSeq_iff_exists_monotone_rotate.mp ha
    rw [← IsCyclicSeq.rotate (fun i : Fin (m + 1) ↦ a i - k) j]
    let b : Fin (m + 1) → Fin n := fun r ↦ a (r + j)
    have hb : Monotone b := hj
    change IsCyclicSeq (fun r ↦ b r - k)
    rw [isCyclicSeq_iff]
    have hsplit : ∀ {x y : Fin (m + 1)}, x ≤ y →
        (b y - k < b x - k ↔ b x < k ∧ k ≤ b y) := by
      intro x y hxy
      have hle : b x ≤ b y := hb hxy
      have hle_val : (b x).val ≤ (b y).val := Fin.le_def.mp hle
      by_cases hx : k ≤ b x
      · have hy : k ≤ b y := le_trans hx hle
        rw [Fin.lt_def, fin_val_sub_of_le hx, fin_val_sub_of_le hy]
        simp [hx, show ¬ (b y).val - k.val < (b x).val - k.val by omega]
      · have hxlt : b x < k := lt_of_not_ge hx
        by_cases hy : k ≤ b y
        · rw [Fin.lt_def, fin_val_sub_of_le hy, fin_val_sub_of_lt hxlt]
          simp only [hxlt, hy, and_self, iff_true]
          have := (b y).isLt
          omega
        · have hylt : b y < k := lt_of_not_ge hy
          rw [Fin.lt_def, fin_val_sub_of_lt hxlt, fin_val_sub_of_lt hylt]
          simp only [hxlt, hy, and_false, iff_false]
          omega
    intro r₁ r₂ hr₁ hr₂
    by_contra hne
    wlog h12 : r₁ < r₂ generalizing r₁ r₂
    · exact this r₂ r₁ hr₂ hr₁ (Ne.symm hne)
        (lt_of_le_of_ne (le_of_not_gt h12) (Ne.symm hne))
    have hr₁_lt : (r₁ : ℕ) + 1 < m + 1 := by
      have := Fin.lt_def.mp h12
      have := r₂.isLt
      omega
    have hr₁_val : (r₁ + 1 : Fin (m + 1)).val = (r₁ : ℕ) + 1 :=
      fin_val_add_one_of_lt hr₁_lt
    have hr₁_step : r₁ ≤ r₁ + 1 := Fin.le_def.mpr (by rw [hr₁_val]; omega)
    have hr₁_add_le_r₂ : r₁ + 1 ≤ r₂ :=
      Fin.le_def.mpr (by rw [hr₁_val]; exact Fin.lt_def.mp h12)
    have hcross1 := (hsplit hr₁_step).mp hr₁
    rcases eq_or_ne r₂ (Fin.last m) with rfl | hr₂_last
    · have hlast_add : Fin.last m + 1 = 0 := by
        rw [← fin_neg_one_eq_last, neg_add_cancel]
      rw [hlast_add] at hr₂
      have h0_lt_k : b 0 < k := lt_of_le_of_lt (hb (Fin.zero_le r₁)) hcross1.1
      have hk_le_last : k ≤ b (Fin.last m) := le_trans hcross1.2 (hb hr₁_add_le_r₂)
      have hcontra := (hsplit (Fin.zero_le (Fin.last m))).mpr ⟨h0_lt_k, hk_le_last⟩
      exact (lt_asymm hr₂ hcontra).elim
    · have hr₂_lt : (r₂ : ℕ) + 1 < m + 1 := by
        have hne' : r₂.val ≠ m := fun h ↦ hr₂_last (Fin.ext h)
        have := r₂.isLt
        omega
      have hr₂_step : r₂ ≤ r₂ + 1 :=
        Fin.le_def.mpr (by rw [fin_val_add_one_of_lt hr₂_lt]; omega)
      have hcross2 := (hsplit hr₂_step).mp hr₂
      have hle_mid : b (r₁ + 1) ≤ b r₂ := hb hr₁_add_le_r₂
      exact (not_le_of_gt hcross2.1) (le_trans hcross1.2 hle_mid)

/-- A sequence `a : Fin t → Fin n` is cyclic with respect to `shiftedLinearOrder k` if and only
if it is cyclic with respect to the standard order on `Fin n`. -/
theorem isCyclicSeq_shiftedLinearOrder_iff_isCyclicSeq {n t : ℕ} [NeZero n] (k : Fin n)
    (a : Fin t → Fin n) :
    @IsCyclicSeq (Fin n) (shiftedLinearOrder k) t a ↔ IsCyclicSeq a := by
  rw [isCyclicSeq_shiftedLinearOrder_iff]
  constructor
  · intro h
    have h' := isCyclicSeq_sub_const_of_isCyclicSeq (-k) h
    simpa [sub_neg_eq_add, sub_add_cancel] using h'
  · exact isCyclicSeq_sub_const_of_isCyclicSeq k

/-- A sequence `a : Fin t → Fin n` is anti-cyclic with respect to `shiftedLinearOrder k` if and
only if it is anti-cyclic with respect to the standard order on `Fin n`. -/
theorem isAntiCyclicSeq_shiftedLinearOrder_iff_isAntiCyclicSeq {n t : ℕ} [NeZero n] (k : Fin n)
    (a : Fin t → Fin n) :
    @IsAntiCyclicSeq (Fin n) (shiftedLinearOrder k) t a ↔ IsAntiCyclicSeq a := by
  rw [← @isCyclicSeq_revSeq_iff (Fin n) (shiftedLinearOrder k) t a,
    isCyclicSeq_shiftedLinearOrder_iff_isCyclicSeq, isCyclicSeq_revSeq_iff]

/-- Equivalence of cyclicity with respect to the standard order, some shifted order `≤_k`, and
all shifted orders `≤_k` on `Fin n`. -/
theorem isCyclicSeq_shiftedLinearOrder_tfae {n t : ℕ} [NeZero n] (a : Fin t → Fin n) :
    List.TFAE
      [ IsCyclicSeq a,
        ∃ k : Fin n, @IsCyclicSeq (Fin n) (shiftedLinearOrder k) t a,
        ∀ k : Fin n, @IsCyclicSeq (Fin n) (shiftedLinearOrder k) t a ] := by
  tfae_have 1 → 3 := fun h k ↦ (isCyclicSeq_shiftedLinearOrder_iff_isCyclicSeq k a).mpr h
  tfae_have 3 → 2 := fun h ↦ ⟨0, h 0⟩
  tfae_have 2 → 1 :=
    fun ⟨k, hk⟩ ↦ (isCyclicSeq_shiftedLinearOrder_iff_isCyclicSeq k a).mp hk
  tfae_finish

/-- Equivalence of anti-cyclicity with respect to the standard order, some shifted order `≤_k`,
and all shifted orders `≤_k` on `Fin n`. -/
theorem isAntiCyclicSeq_shiftedLinearOrder_tfae {n t : ℕ} [NeZero n] (a : Fin t → Fin n) :
    List.TFAE
      [ IsAntiCyclicSeq a,
        ∃ k : Fin n, @IsAntiCyclicSeq (Fin n) (shiftedLinearOrder k) t a,
        ∀ k : Fin n, @IsAntiCyclicSeq (Fin n) (shiftedLinearOrder k) t a ] := by
  tfae_have 1 → 3 :=
    fun h k ↦ (isAntiCyclicSeq_shiftedLinearOrder_iff_isAntiCyclicSeq k a).mpr h
  tfae_have 3 → 2 := fun h ↦ ⟨0, h 0⟩
  tfae_have 2 → 1 :=
    fun ⟨k, hk⟩ ↦ (isAntiCyclicSeq_shiftedLinearOrder_iff_isAntiCyclicSeq k a).mp hk
  tfae_finish

end ShiftedOrder

section CyclicIntervals

section Basic

variable {n : ℕ}

/-- The clockwise cyclic interval `[i, j]` on `Fin n`, consisting of `{x | x - i ≤ j - i}`. -/
def finCyclicInterval (i j : Fin n) : Set (Fin n) :=
  {x : Fin n | x - i ≤ j - i}

/-- Definitional unfolding of `finCyclicInterval`. -/
theorem finCyclicInterval_def (i j : Fin n) :
    finCyclicInterval i j = {x : Fin n | x - i ≤ j - i} :=
  rfl

@[simp, grind =]
theorem mem_finCyclicInterval_iff {i j x : Fin n} :
    x ∈ finCyclicInterval i j ↔ x - i ≤ j - i :=
  Iff.rfl

/-- The left endpoint `i` belongs to `finCyclicInterval i j`. -/
theorem left_mem_finCyclicInterval (i j : Fin n) : i ∈ finCyclicInterval i j := by
  have : NeZero n := ⟨i.pos.ne'⟩
  simp

/-- The right endpoint `j` belongs to `finCyclicInterval i j`. -/
theorem right_mem_finCyclicInterval (i j : Fin n) : j ∈ finCyclicInterval i j := by
  simp

/-- Every clockwise cyclic interval is nonempty. -/
theorem finCyclicInterval_nonempty (i j : Fin n) : (finCyclicInterval i j).Nonempty :=
  ⟨i, left_mem_finCyclicInterval i j⟩

@[simp]
theorem finCyclicInterval_self (i : Fin n) : finCyclicInterval i i = {i} := by
  have : NeZero n := ⟨i.pos.ne'⟩
  ext x
  simp [sub_eq_zero]

/-- Membership in `finCyclicInterval i j` in terms of an offset `t ≤ j - i`. -/
theorem mem_finCyclicInterval_iff_exists_le {i j x : Fin n} :
    x ∈ finCyclicInterval i j ↔ ∃ t : Fin n, t ≤ j - i ∧ x = i + t := by
  have : NeZero n := ⟨i.pos.ne'⟩
  constructor
  · intro hx
    exact ⟨x - i, hx, (add_sub_cancel i x).symm⟩
  · rintro ⟨t, ht, rfl⟩
    simpa [mem_finCyclicInterval_iff, add_sub_cancel_left] using ht

/-- `finCyclicInterval i j` is the image of `{t : Fin n | t ≤ j - i}` under `i + ·`. -/
theorem finCyclicInterval_eq_image (i j : Fin n) :
    finCyclicInterval i j = (fun t : Fin n ↦ i + t) '' {t : Fin n | t ≤ j - i} := by
  ext x
  rw [mem_finCyclicInterval_iff_exists_le]
  exact ⟨fun ⟨t, ht, hx⟩ ↦ ⟨t, ht, hx.symm⟩,
    fun ⟨t, ht, hx⟩ ↦ ⟨t, ht, hx.symm⟩⟩

/-- A subset `K ⊆ Fin n` is cyclically convex if it is a clockwise cyclic interval `[i, j]`. -/
def IsCyclicConvex (K : Set (Fin n)) : Prop :=
  ∃ i j : Fin n, K = finCyclicInterval i j

/-- Definitional unfolding of `IsCyclicConvex`. -/
theorem isCyclicConvex_def (K : Set (Fin n)) :
    IsCyclicConvex K ↔ ∃ i j : Fin n, K = finCyclicInterval i j :=
  Iff.rfl

@[simp, grind =]
theorem isCyclicConvex_iff {K : Set (Fin n)} :
    IsCyclicConvex K ↔ ∃ i j : Fin n, K = finCyclicInterval i j :=
  Iff.rfl

/-- Every clockwise cyclic interval is cyclically convex. -/
theorem isCyclicConvex_finCyclicInterval (i j : Fin n) :
    IsCyclicConvex (finCyclicInterval i j) :=
  ⟨i, j, rfl⟩

/-- Every singleton subset of `Fin n` is cyclically convex. -/
theorem isCyclicConvex_singleton (i : Fin n) : IsCyclicConvex ({i} : Set (Fin n)) :=
  ⟨i, i, (finCyclicInterval_self i).symm⟩

/-- Every cyclically convex subset of `Fin n` is nonempty. -/
theorem IsCyclicConvex.nonempty {K : Set (Fin n)} (hK : IsCyclicConvex K) : K.Nonempty := by
  obtain ⟨i, j, rfl⟩ := hK
  exact finCyclicInterval_nonempty i j

end Basic

section NeZeroIntervals

variable {n : ℕ} [NeZero n]

@[simp]
theorem finCyclicInterval_sub_one (i : Fin n) :
    finCyclicInterval i (i - 1) = Set.univ := by
  ext x
  simp only [mem_finCyclicInterval_iff, Set.mem_univ, iff_true]
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    have hmax : (i - 1 : Fin (m + 1)) - i = Fin.last m := by
      calc (i - 1 : Fin (m + 1)) - i = -1 := by simp [sub_eq_add_neg, add_comm, add_left_comm]
        _ = Fin.last m := fin_neg_one_eq_last m
    rw [hmax]
    exact Fin.le_last _

/-- The complement of a proper clockwise cyclic interval `finCyclicInterval i j` (`j + 1 ≠ i`) is
the clockwise cyclic interval `finCyclicInterval (j + 1) (i - 1)`. -/
theorem finCyclicInterval_compl {i j : Fin n} (h : j + 1 ≠ i) :
    (finCyclicInterval i j)ᶜ = finCyclicInterval (j + 1) (i - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  ext x
  simp only [Set.mem_compl_iff, mem_finCyclicInterval_iff, not_le]
  let u : Fin (m + 1) := x - i
  let v : Fin (m + 1) := j - i
  have hv : v ≠ Fin.last m := by
    intro hv_last
    apply h
    have h1 : j - i = -1 := by
      simpa [v, fin_neg_one_eq_last] using hv_last
    have h2 := congrArg (· + i + 1) h1
    simpa [sub_add_cancel, add_assoc] using h2
  have hv_lt : v.val < m := by
    have := v.isLt
    have : v.val ≠ m := fun heq ↦ hv (Fin.ext heq)
    omega
  have hx_sub : x - (j + 1) = u - (v + 1) := by
    dsimp only [u, v]
    rw [sub_add_eq_sub_sub, ← sub_sub_sub_cancel_right x j i, ← sub_add_eq_sub_sub]
  have hi_sub : (i - 1) - (j + 1) = Fin.last m - (v + 1) := by
    rw [← fin_neg_one_eq_last]
    dsimp only [v]
    rw [sub_add_eq_sub_sub, sub_add_eq_sub_sub, sub_eq_add_neg (-1 : Fin _) (j - i), neg_sub]
    simp only [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  rw [hx_sub, hi_sub]
  have hv1_val : (v + 1 : Fin (m + 1)).val = v.val + 1 :=
    fin_val_add_one_of_lt (by omega)
  have hlast_ge : v + 1 ≤ Fin.last m := Fin.le_def.mpr (by rw [hv1_val]; simp; omega)
  have hlast_coe : ((Fin.last m - (v + 1) : Fin (m + 1)) : ℕ) = m - (v.val + 1) := by
    rw [fin_val_sub_of_le hlast_ge, Fin.val_last, hv1_val]
  constructor
  · intro hlt
    have hge : v + 1 ≤ u := Fin.le_def.mpr (by rw [hv1_val]; exact Fin.lt_def.mp hlt)
    rw [Fin.le_def, fin_val_sub_of_le hge, hlast_coe]
    have := u.isLt
    omega
  · intro hle
    by_contra hnot
    rw [not_lt] at hnot
    have hlt : u < v + 1 :=
      Fin.lt_def.mpr (by rw [hv1_val]; exact Nat.lt_succ_of_le (Fin.le_def.mp hnot))
    have hcoe : (u - (v + 1) : Fin (m + 1)).val = m + 1 - (v.val + 1) + u.val := by
      rw [fin_val_sub_of_lt hlt, hv1_val]
    rw [Fin.le_def, hcoe, hlast_coe] at hle
    omega

/-- `Set.univ : Set (Fin n)` is cyclically convex. -/
theorem isCyclicConvex_univ : IsCyclicConvex (Set.univ : Set (Fin n)) :=
  ⟨0, 0 - 1, (finCyclicInterval_sub_one 0).symm⟩

/-- A subset `K ⊆ Fin n` is cyclically convex if and only if it has the form
`finCyclicInterval i (i + t)` for some `i, t : Fin n`. -/
theorem isCyclicConvex_iff_exists_add (K : Set (Fin n)) :
    IsCyclicConvex K ↔ ∃ i t : Fin n, K = finCyclicInterval i (i + t) := by
  constructor
  · rintro ⟨i, j, rfl⟩
    exact ⟨i, j - i, by simp⟩
  · rintro ⟨i, t, rfl⟩
    exact ⟨i, i + t, rfl⟩

/-- The complement of a proper cyclically convex subset is cyclically convex. -/
theorem IsCyclicConvex.compl {K : Set (Fin n)} (hK : IsCyclicConvex K)
    (hc : Kᶜ.Nonempty) : IsCyclicConvex Kᶜ := by
  obtain ⟨i, j, rfl⟩ := hK
  have hne : j + 1 ≠ i := by
    intro heq
    have hj : j = i - 1 := by
      have := congrArg (· - 1) heq
      simpa using this
    subst hj
    simp at hc
  rw [finCyclicInterval_compl hne]
  exact isCyclicConvex_finCyclicInterval _ _

end NeZeroIntervals

end CyclicIntervals

section Examples

private example :
    let a : Fin 7 → ℕ := fun i ↦ [1, 1, 2, 5, 1, 1, 1][i]
    IsCyclicSeq a ∧ ¬ IsAntiCyclicSeq a := by
  simp only [isCyclicSeq_iff, isAntiCyclicSeq_iff]
  decide

private example :
    let a : Fin 7 → ℕ := fun i ↦ [1, 1, 1, 5, 2, 1, 1][i]
    IsAntiCyclicSeq a ∧ ¬ IsCyclicSeq a := by
  simp only [isCyclicSeq_iff, isAntiCyclicSeq_iff]
  decide

private example :
    let a : Fin 7 → ℕ := fun i ↦ [1, 1, 1, 5, 1, 1, 1][i]
    IsCyclicSeq a ∧ IsAntiCyclicSeq a := by
  simp only [isCyclicSeq_iff, isAntiCyclicSeq_iff]
  decide

end Examples

end Papers.arxiv_2611_20987
