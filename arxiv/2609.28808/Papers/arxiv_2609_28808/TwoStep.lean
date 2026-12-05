module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madjid Mirzavaziri, Daniel Yaqubi, "Cyclic
   Latin Eulerian Numbers", arXiv:2609.28808, https://arxiv.org/abs/2609.28808. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28808.SingleStep

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring

/-!
# Two-Step Dominant-Plus-Bridge Cyclic Difference Inventories

Exact directed cyclic difference inventory counts $D_n(\mathbf{m})$ at two-step
dominant-plus-bridge profiles `twoStepProfile n a b (n - d) (d - 1)` where
`d = Nat.gcd (a.val + 1) n ≥ 2` (`thm:two-value`), together with the composite-modulus
specialization at `n = 9` (`rem:single-step-and-two-value`).

## Main declarations

- `Papers.arxiv_2609_28808.twoStepProfile`,
  `Papers.arxiv_2609_28808.twoStepProfile_def`,
  `Papers.arxiv_2609_28808.twoStepProfile_left`,
  `Papers.arxiv_2609_28808.twoStepProfile_right`,
  `Papers.arxiv_2609_28808.twoStepProfile_of_ne`,
  `Papers.arxiv_2609_28808.sum_twoStepProfile`,
  `Papers.arxiv_2609_28808.directedInventory_twoStepProfile`,
  `Papers.arxiv_2609_28808.directedInventory_twoStepProfile_nine`.

## Source correspondence

`CLEN.tex`, Section 5 (lines 491–506, working on `0`-indexed
`Fin n` and `Fin (n - 1)` for `1`-indexed $\{1, \dots, n\}$ and $\{1, \dots, n - 1\}$ in the
paper):
- Theorem `\label{thm:two-value}` (lines 491–503):
  `Papers.arxiv_2609_28808.twoStepProfile`,
  `Papers.arxiv_2609_28808.sum_twoStepProfile`,
  `Papers.arxiv_2609_28808.directedInventory_twoStepProfile`.
- Remark `\label{rem:single-step-and-two-value}` (lines 504–506):
  `Papers.arxiv_2609_28808.directedInventory_twoStepProfile_nine`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_28808

open LatinSquare

open scoped Papers.arxiv_2609_28808

/-! ### Two-step dominant-plus-bridge profile enumeration -/

section TwoStep

private lemma eq_of_zmod_eq_of_lt {n a b : ℕ} (ha : a < n) (hb : b < n)
    (h : (a : ZMod n) = (b : ZMod n)) : a = b := by
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv

private lemma eq_of_mul_zmod_eq_of_lt {n d n' a1 a' r₁ r₂ : ℕ} (hd : 0 < d)
    (hn_eq : d * n' = n) (ha_eq : d * a' = a1) (hcop : Nat.Coprime a' n')
    (hr₁ : r₁ < n') (hr₂ : r₂ < n')
    (hmul : (r₁ : ZMod n) * (a1 : ZMod n) = (r₂ : ZMod n) * (a1 : ZMod n)) : r₁ = r₂ := by
  have hstep : ∀ x y : ℕ, x < n' → y ≤ x →
      (x : ZMod n) * (a1 : ZMod n) = (y : ZMod n) * (a1 : ZMod n) → x = y := by
    intro x y hx hle heq
    have hsub : (((x - y) * a1 : ℕ) : ZMod n) = 0 := by
      rw [Nat.cast_mul, Nat.cast_sub hle, sub_mul, heq, sub_self]
    have hdvd_n : n ∣ (x - y) * a1 := (ZMod.natCast_eq_zero_iff _ _).mp hsub
    have hdvd_d : d * n' ∣ d * ((x - y) * a') := by
      rw [hn_eq, show d * ((x - y) * a') = (x - y) * a1 by rw [← ha_eq]; ring]
      exact hdvd_n
    have hdvd_n' : n' ∣ (x - y) * a' := (Nat.mul_dvd_mul_iff_left hd).mp hdvd_d
    have hdvd_diff : n' ∣ x - y := hcop.symm.dvd_of_dvd_mul_right hdvd_n'
    have hzero : x - y = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_diff (by omega)
    omega
  rcases le_total r₂ r₁ with hle | hle
  · exact hstep r₁ r₂ hr₁ hle hmul
  · exact (hstep r₂ r₁ hr₂ hle hmul.symm).symm

/-- The two-step multiplicity profile on `Fin (n - 1)` assigning multiplicity `ma` to `a`,
multiplicity `mb` to `b`, and `0` to all other step sizes (evaluated at `a` first when `a = b`). -/
@[expose] def twoStepProfile (n : ℕ) (a b : Fin (n - 1)) (ma mb : ℕ) : Fin (n - 1) → ℕ :=
  fun i ↦ if i = a then ma else if i = b then mb else 0

/-- Definitional unfolding of `twoStepProfile`. -/
lemma twoStepProfile_def (n : ℕ) (a b : Fin (n - 1)) (ma mb : ℕ) :
    twoStepProfile n a b ma mb =
      fun i ↦ if i = a then ma else if i = b then mb else 0 := by rfl

/-- Evaluating `twoStepProfile n a b ma mb` at `a` yields `ma`. -/
@[simp, grind =]
lemma twoStepProfile_left (n : ℕ) (a b : Fin (n - 1)) (ma mb : ℕ) :
    twoStepProfile n a b ma mb a = ma := by
  simp [twoStepProfile_def]

/-- Evaluating `twoStepProfile n a b ma mb` at `b` when `a ≠ b` yields `mb`. -/
@[simp, grind =]
lemma twoStepProfile_right (n : ℕ) {a b : Fin (n - 1)} (hab : a ≠ b) (ma mb : ℕ) :
    twoStepProfile n a b ma mb b = mb := by
  simp [twoStepProfile_def, hab.symm]

/-- Evaluating `twoStepProfile n a b ma mb` away from both `a` and `b` yields `0`. -/
@[simp, grind =]
lemma twoStepProfile_of_ne (n : ℕ) {a b i : Fin (n - 1)} (hia : i ≠ a) (hib : i ≠ b)
    (ma mb : ℕ) : twoStepProfile n a b ma mb i = 0 := by
  simp [twoStepProfile_def, hia, hib]

/-- For distinct `a ≠ b`, the entries of `twoStepProfile n a b ma mb` sum to `ma + mb`. -/
theorem sum_twoStepProfile (n : ℕ) {a b : Fin (n - 1)} (hab : a ≠ b) (ma mb : ℕ) :
    ∑ i : Fin (n - 1), twoStepProfile n a b ma mb i = ma + mb := by
  classical
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), twoStepProfile_left]
  have hcongr :
      ∑ i ∈ Finset.univ.erase a, twoStepProfile n a b ma mb i =
        ∑ i ∈ Finset.univ.erase a, if i = b then mb else 0 :=
    Finset.sum_congr rfl fun i hi ↦ by
      simp [twoStepProfile_def, (Finset.mem_erase.mp hi).1]
  rw [hcongr, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]

private lemma cyclicDiffProfile_eq_twoStepProfile_iff {n : ℕ} {a b : Fin (n - 1)}
    (hab : a ≠ b) {d : ℕ} (hd2 : 2 ≤ d) (hdn : d < n) (π : Equiv.Perm (Fin n)) :
    cyclicDiffProfile π = twoStepProfile n a b (n - d) (d - 1) ↔
      (∀ j : Fin (n - 1), cyclicDiff π j = a.val + 1 ∨ cyclicDiff π j = b.val + 1) ∧
        (Finset.univ.filter fun j : Fin (n - 1) ↦ cyclicDiff π j = b.val + 1).card = d - 1 := by
  let A := Finset.univ.filter fun j : Fin (n - 1) ↦ cyclicDiff π j = a.val + 1
  let B := Finset.univ.filter fun j : Fin (n - 1) ↦ cyclicDiff π j = b.val + 1
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun j hjA hjB ↦ by
    have ha := (Finset.mem_filter.mp hjA).2
    have hb := (Finset.mem_filter.mp hjB).2
    exact hab (Fin.ext (by omega))
  constructor
  · intro hprof
    have hcA : A.card = n - d := by
      change cyclicDiffProfile π a = n - d
      rw [hprof, twoStepProfile_left]
    have hcB : B.card = d - 1 := by
      change cyclicDiffProfile π b = d - 1
      rw [hprof, twoStepProfile_right n hab]
    have hunion : (A ∪ B).card = (Finset.univ : Finset (Fin (n - 1))).card := by
      rw [Finset.card_union_of_disjoint hdisj, hcA, hcB, Finset.card_univ, Fintype.card_fin]
      omega
    have heq : A ∪ B = Finset.univ := Finset.eq_univ_of_card _ hunion
    refine ⟨fun j ↦ ?_, hcB⟩
    have hj : j ∈ A ∪ B := by rw [heq]; exact Finset.mem_univ j
    rcases Finset.mem_union.mp hj with hjA | hjB
    · exact Or.inl (Finset.mem_filter.mp hjA).2
    · exact Or.inr (Finset.mem_filter.mp hjB).2
  · rintro ⟨hall, hcB⟩
    have huniv : A ∪ B = Finset.univ := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A, B]
      exact hall j
    have hcA : A.card = n - d := by
      have hsum : A.card + B.card = n - 1 := by
        rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ, Fintype.card_fin]
      rw [hcB] at hsum
      omega
    ext i
    rw [cyclicDiffProfile_def]
    by_cases hia : i = a
    · subst hia
      rw [twoStepProfile_left]
      exact hcA
    · by_cases hib : i = b
      · subst hib
        rw [twoStepProfile_right n hab]
        exact hcB
      · rw [twoStepProfile_of_ne n hia hib, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _ hj
        rcases hall j with hja | hjb
        · exact hia (Fin.ext (by omega))
        · exact hib (Fin.ext (by omega))

private def twoStepFun (n n' a1 b1 : ℕ) (hn : 0 < n) (s i : Fin n) : Fin n :=
  ⟨(s.val + (i.val / n') * ((n' - 1) * a1 + b1) + (i.val % n') * a1) % n, Nat.mod_lt _ hn⟩

private lemma twoStepFun_zero {n n' a1 b1 : ℕ} (hn : 0 < n) (s : Fin n) :
    twoStepFun n n' a1 b1 hn s ⟨0, hn⟩ = s := by
  apply Fin.ext
  change (s.val + (0 / n') * ((n' - 1) * a1 + b1) + (0 % n') * a1) % n = s.val
  simpa using Nat.mod_eq_of_lt s.isLt

private lemma twoStepFun_injective {n d n' a1 a' b1 : ℕ} (hn : 0 < n) (hd : 2 ≤ d)
    (hn' : 0 < n') (hn_eq : d * n' = n) (ha_eq : d * a' = a1)
    (hcop_an : Nat.Coprime a' n') (hcop_bd : Nat.Coprime b1 d) (s : Fin n) :
    Function.Injective (twoStepFun n n' a1 b1 hn s) := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero d := ⟨by omega⟩
  intro i₁ i₂ hEq
  let q₁ := i₁.val / n'
  let r₁ := i₁.val % n'
  let q₂ := i₂.val / n'
  let r₂ := i₂.val % n'
  have hr₁ : r₁ < n' := Nat.mod_lt _ hn'
  have hr₂ : r₂ < n' := Nat.mod_lt _ hn'
  have hq₁ : q₁ < d := Nat.div_lt_of_lt_mul (by rw [mul_comm, hn_eq]; exact i₁.isLt)
  have hq₂ : q₂ < d := Nat.div_lt_of_lt_mul (by rw [mul_comm, hn_eq]; exact i₂.isLt)
  have hval : (s.val + q₁ * ((n' - 1) * a1 + b1) + r₁ * a1) % n =
      (s.val + q₂ * ((n' - 1) * a1 + b1) + r₂ * a1) % n := congrArg Fin.val hEq
  have hd_dvd_n : d ∣ n := ⟨n', hn_eq.symm⟩
  have hmod_d :
      ((s.val + q₁ * ((n' - 1) * a1 + b1) + r₁ * a1 : ℕ) : ZMod d) =
        ((s.val + q₂ * ((n' - 1) * a1 + b1) + r₂ * a1 : ℕ) : ZMod d) := by
    rw [← ZMod.natCast_mod, ← Nat.mod_mod_of_dvd _ hd_dvd_n, hval,
      Nat.mod_mod_of_dvd _ hd_dvd_n, ZMod.natCast_mod]
  have ha1_zmod : (a1 : ZMod d) = 0 := by
    rw [← ha_eq, Nat.cast_mul, CharP.cast_eq_zero (ZMod d) d, zero_mul]
  have hmod_d' : (s.val : ZMod d) + (q₁ : ZMod d) * (b1 : ZMod d) =
      (s.val : ZMod d) + (q₂ : ZMod d) * (b1 : ZMod d) := by
    simpa [ha1_zmod] using hmod_d
  have hq_mul : (q₁ : ZMod d) * (b1 : ZMod d) = (q₂ : ZMod d) * (b1 : ZMod d) :=
    add_left_cancel hmod_d'
  have hu : IsUnit (b1 : ZMod d) := (ZMod.isUnit_iff_coprime _ _).mpr hcop_bd
  have hq_eq : q₁ = q₂ := eq_of_zmod_eq_of_lt hq₁ hq₂ (hu.mul_left_inj.mp hq_mul)
  have hval_r : (s.val + q₁ * ((n' - 1) * a1 + b1) + r₁ * a1) % n =
      (s.val + q₁ * ((n' - 1) * a1 + b1) + r₂ * a1) % n := by
    simpa [hq_eq] using hval
  have hmod_n :
      ((s.val + q₁ * ((n' - 1) * a1 + b1) + r₁ * a1 : ℕ) : ZMod n) =
        ((s.val + q₁ * ((n' - 1) * a1 + b1) + r₂ * a1 : ℕ) : ZMod n) := by
    rw [← ZMod.natCast_mod, hval_r, ZMod.natCast_mod]
  simp only [Nat.cast_add, Nat.cast_mul] at hmod_n
  have hr_mul : (r₁ : ZMod n) * (a1 : ZMod n) = (r₂ : ZMod n) * (a1 : ZMod n) :=
    add_left_cancel hmod_n
  have hr_eq : r₁ = r₂ := eq_of_mul_zmod_eq_of_lt (by omega) hn_eq ha_eq hcop_an hr₁ hr₂ hr_mul
  exact Fin.ext (by
    rw [← Nat.div_add_mod i₁.val n', ← Nat.div_add_mod i₂.val n']
    change n' * q₁ + r₁ = n' * q₂ + r₂
    rw [hq_eq, hr_eq])

private noncomputable def twoStepPerm {n d n' a1 a' b1 : ℕ} (hn : 0 < n) (hd : 2 ≤ d)
    (hn' : 0 < n') (hn_eq : d * n' = n) (ha_eq : d * a' = a1)
    (hcop_an : Nat.Coprime a' n') (hcop_bd : Nat.Coprime b1 d) (s : Fin n) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective (twoStepFun n n' a1 b1 hn s)
    (Finite.injective_iff_bijective.mp
      (twoStepFun_injective hn hd hn' hn_eq ha_eq hcop_an hcop_bd s))

private lemma twoStepPerm_zero {n d n' a1 a' b1 : ℕ} (hn : 0 < n) (hd : 2 ≤ d)
    (hn' : 0 < n') (hn_eq : d * n' = n) (ha_eq : d * a' = a1)
    (hcop_an : Nat.Coprime a' n') (hcop_bd : Nat.Coprime b1 d) (s : Fin n) :
    twoStepPerm hn hd hn' hn_eq ha_eq hcop_an hcop_bd s ⟨0, hn⟩ = s :=
  twoStepFun_zero hn s

private lemma div_succ_of_mod_succ_eq_zero {k n' : ℕ} (hn' : 2 ≤ n')
    (hmod : (k + 1) % n' = 0) :
    k % n' = n' - 1 ∧ (k + 1) / n' = k / n' + 1 := by
  have h1 : k + 1 = ((k + 1) / n') * n' := by
    have h := Nat.div_add_mod' (k + 1) n'
    rw [hmod, add_zero] at h
    exact h.symm
  have hq_ne : (k + 1) / n' ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at h1; omega
  have hq : 1 ≤ (k + 1) / n' := Nat.pos_of_ne_zero hq_ne
  have hk : k = (n' - 1) + n' * ((k + 1) / n' - 1) := by
    have hsub : k + 1 = n' + n' * ((k + 1) / n' - 1) := by
      calc
        k + 1 = ((k + 1) / n') * n' := h1
        _ = (1 + ((k + 1) / n' - 1)) * n' := by rw [Nat.add_sub_cancel' hq]
        _ = n' + n' * ((k + 1) / n' - 1) := by ring
    omega
  have hdiv : k / n' = (k + 1) / n' - 1 := by
    conv_lhs => rw [hk]
    rw [Nat.add_mul_div_left _ _ (by omega : 0 < n'),
      Nat.div_eq_of_lt (by omega : n' - 1 < n'), zero_add]
  have hmodk : k % n' = n' - 1 := by
    conv_lhs => rw [hk]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : n' - 1 < n')]
  exact ⟨hmodk, by omega⟩

private lemma div_succ_of_mod_succ_ne_zero {k n' : ℕ} (hn' : 0 < n')
    (hmod : (k + 1) % n' ≠ 0) :
    k % n' + 1 < n' ∧ (k + 1) / n' = k / n' ∧ (k + 1) % n' = k % n' + 1 := by
  have hr : k % n' < n' := Nat.mod_lt _ hn'
  have hr1 : k % n' + 1 < n' := by
    by_contra hge
    have heq : k % n' + 1 = n' := by omega
    have h0 : (k + 1) % n' = 0 := by
      have hk := Nat.div_add_mod' k n'
      have hmul : k + 1 = (k / n' + 1) * n' := by
        rw [show k + 1 = (k / n') * n' + (k % n' + 1) by omega, heq]; ring
      rw [hmul, Nat.mul_mod_left]
    exact hmod h0
  have hk : k + 1 = (k % n' + 1) + n' * (k / n') := by
    have := Nat.div_add_mod k n'; omega
  have hdiv : (k + 1) / n' = k / n' := by
    conv_lhs => rw [hk]
    rw [Nat.add_mul_div_left _ _ hn', Nat.div_eq_of_lt hr1, zero_add]
  have hmod1 : (k + 1) % n' = k % n' + 1 := by
    conv_lhs => rw [hk]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr1]
  exact ⟨hr1, hdiv, hmod1⟩

private lemma cyclicDiff_twoStepPerm {n d n' a1 a' b1 : ℕ} (hn : 0 < n) (hd : 2 ≤ d)
    (hn' : 2 ≤ n') (hn_eq : d * n' = n) (ha_eq : d * a' = a1)
    (hcop_an : Nat.Coprime a' n') (hcop_bd : Nat.Coprime b1 d)
    (ha_lt : a1 < n) (hb_lt : b1 < n) (s : Fin n) (j : Fin (n - 1)) :
    cyclicDiff (twoStepPerm hn hd (by omega) hn_eq ha_eq hcop_an hcop_bd s) j =
      if (j.val + 1) % n' = 0 then b1 else a1 := by
  have : NeZero n := ⟨by omega⟩
  let π := twoStepPerm hn hd (by omega) hn_eq ha_eq hcop_an hcop_bd s
  have hcast := cast_cyclicDiff_zmod π j
  have hv : ∀ i : Fin n,
      ((π i).val : ZMod n) =
        (s.val : ZMod n) + ((i.val / n' : ℕ) : ZMod n) * ((n' - 1 : ℕ) * a1 + b1) +
          ((i.val % n' : ℕ) : ZMod n) * a1 := fun i ↦ by
    change (((s.val + (i.val / n') * ((n' - 1) * a1 + b1) + (i.val % n') * a1) % n : ℕ) :
        ZMod n) = _
    rw [ZMod.natCast_mod]
    push_cast
    rfl
  rw [hv ⟨j.val + 1, by omega⟩, hv ⟨j.val, by omega⟩] at hcast
  dsimp only at hcast
  have hlt_diff : cyclicDiff π j < n := lt_of_le_of_lt (cyclicDiff_le_pred π j) (by omega)
  split_ifs with hmod
  · obtain ⟨hmodj, hdivj⟩ := div_succ_of_mod_succ_eq_zero hn' hmod
    rw [hdivj, hmod, hmodj] at hcast
    have hz : ((cyclicDiff π j : ℕ) : ZMod n) = (b1 : ZMod n) := by
      rw [hcast]; push_cast; ring
    exact eq_of_zmod_eq_of_lt hlt_diff hb_lt hz
  · obtain ⟨_, hdivj, hmod1⟩ := div_succ_of_mod_succ_ne_zero (by omega) hmod
    rw [hdivj, hmod1] at hcast
    have hz : ((cyclicDiff π j : ℕ) : ZMod n) = (a1 : ZMod n) := by
      rw [hcast]; push_cast; ring
    exact eq_of_zmod_eq_of_lt hlt_diff ha_lt hz

private lemma card_filter_succ_mod_eq_zero {n d n' : ℕ} (hn' : 2 ≤ n')
    (hn_eq : d * n' = n) :
    (Finset.univ.filter fun j : Fin (n - 1) ↦ (j.val + 1) % n' = 0).card = d - 1 := by
  refine Finset.card_eq_of_bijective
    (fun k hk ↦ ⟨(k + 1) * n' - 1, by
      have hmul : (k + 1) * n' ≤ (d - 1) * n' := Nat.mul_le_mul_right n' (by omega)
      have hmul2 : (d - 1) * n' = n - n' := by rw [Nat.sub_mul, one_mul, hn_eq]
      have hge : 1 ≤ (k + 1) * n' := Nat.mul_pos (Nat.succ_pos k) (by omega)
      omega⟩) ?_ ?_ ?_
  · intro j hj
    have hmod : (j.val + 1) % n' = 0 := (Finset.mem_filter.mp hj).2
    have hdiv : j.val + 1 = ((j.val + 1) / n') * n' := by
      have h := Nat.div_add_mod' (j.val + 1) n'
      rw [hmod, add_zero] at h
      exact h.symm
    have hq_ne : (j.val + 1) / n' ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hdiv; omega
    have hq_pos : 1 ≤ (j.val + 1) / n' := Nat.pos_of_ne_zero hq_ne
    have hq_lt : (j.val + 1) / n' < d :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm, hn_eq]; have := j.isLt; omega)
    refine ⟨(j.val + 1) / n' - 1, Nat.sub_lt_sub_right hq_pos hq_lt, Fin.ext ?_⟩
    dsimp only
    have hmul : ((j.val + 1) / n' - 1 + 1) * n' = j.val + 1 := by
      rw [Nat.sub_add_cancel hq_pos, ← hdiv]
    omega
  · intro k hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hge : 1 ≤ (k + 1) * n' := Nat.mul_pos (Nat.succ_pos k) (by omega)
    dsimp only
    rw [Nat.sub_add_cancel hge, Nat.mul_mod_left]
  · intro k₁ k₂ _ _ hEq
    have hv := congrArg Fin.val hEq
    dsimp only at hv
    have hge₁ : 1 ≤ (k₁ + 1) * n' := Nat.mul_pos (Nat.succ_pos k₁) (by omega)
    have hge₂ : 1 ≤ (k₂ + 1) * n' := Nat.mul_pos (Nat.succ_pos k₂) (by omega)
    have hmul : (k₁ + 1) * n' = (k₂ + 1) * n' := by omega
    exact Nat.succ.inj ((Nat.mul_left_inj (by omega : n' ≠ 0)).mp hmul)

private def twoStepBlockIdx {n : ℕ} (π : Equiv.Perm (Fin n)) (b1 : ℕ) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin (n - 1) ↦ j.val < i.val ∧ cyclicDiff π j = b1).card

private lemma twoStepBlockIdx_zero {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) (b1 : ℕ) :
    twoStepBlockIdx π b1 ⟨0, hn⟩ = 0 := by
  simp [twoStepBlockIdx]

private lemma twoStepBlockIdx_mono {n : ℕ} (π : Equiv.Perm (Fin n)) (b1 : ℕ) :
    Monotone (twoStepBlockIdx π b1) := fun _ _ hle ↦
  Finset.card_le_card fun _ hj ↦
    Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hj).2.1 hle,
        (Finset.mem_filter.mp hj).2.2⟩

private lemma twoStepBlockIdx_lt {n d : ℕ} (hd : 2 ≤ d) (π : Equiv.Perm (Fin n)) (b1 : ℕ)
    (hcard : (Finset.univ.filter fun j : Fin (n - 1) ↦ cyclicDiff π j = b1).card = d - 1)
    (i : Fin n) : twoStepBlockIdx π b1 i < d := by
  have hle : twoStepBlockIdx π b1 i ≤
      (Finset.univ.filter fun j : Fin (n - 1) ↦ cyclicDiff π j = b1).card :=
    Finset.card_le_card fun _ hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩
  omega

private lemma twoStepBlockIdx_succ_eq_ite {n : ℕ} (π : Equiv.Perm (Fin n)) (b1 : ℕ)
    (j : Fin (n - 1)) :
    twoStepBlockIdx π b1 ⟨j.val + 1, by omega⟩ =
      if cyclicDiff π j = b1 then twoStepBlockIdx π b1 ⟨j.val, by omega⟩ + 1
      else twoStepBlockIdx π b1 ⟨j.val, by omega⟩ := by
  let S₀ := Finset.univ.filter fun k : Fin (n - 1) ↦ k.val < j.val ∧ cyclicDiff π k = b1
  let S₁ := Finset.univ.filter fun k : Fin (n - 1) ↦ k.val < j.val + 1 ∧ cyclicDiff π k = b1
  change S₁.card = if cyclicDiff π j = b1 then S₀.card + 1 else S₀.card
  split_ifs with hjb
  · have hmem : j ∉ S₀ := fun h ↦ by have := (Finset.mem_filter.mp h).2.1; omega
    have heq : S₁ = insert j S₀ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, S₁, S₀]
      constructor
      · rintro ⟨hk1, hkd⟩
        by_cases hkj : k = j
        · exact Or.inl hkj
        · exact Or.inr ⟨lt_of_le_of_ne (Nat.lt_succ_iff.mp hk1) (Fin.ext_iff.not.mp hkj), hkd⟩
      · rintro (rfl | ⟨hk0, hkd⟩)
        · exact ⟨Nat.lt_succ_self _, hjb⟩
        · exact ⟨by omega, hkd⟩
    rw [heq, Finset.card_insert_of_notMem hmem]
  · have heq : S₁ = S₀ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₁, S₀]
      exact ⟨fun ⟨hk1, hkd⟩ ↦ ⟨lt_of_le_of_ne (Nat.lt_succ_iff.mp hk1)
        (fun heq ↦ hjb (Fin.ext heq ▸ hkd)), hkd⟩, fun ⟨hk0, hkd⟩ ↦ ⟨by omega, hkd⟩⟩
    rw [heq]

private lemma zmod_d_eq_twoStepBlockIdx {n d a1 b1 : ℕ} (hn : 0 < n) (hd : 2 ≤ d)
    (hd_dvd_n : d ∣ n) (hd_dvd_a : d ∣ a1) (π : Equiv.Perm (Fin n))
    (hall : ∀ j : Fin (n - 1), cyclicDiff π j = a1 ∨ cyclicDiff π j = b1) (hab : a1 ≠ b1) :
    ∀ i : Fin n,
      ((π i).val : ZMod d) =
        ((π ⟨0, hn⟩).val : ZMod d) +
          (twoStepBlockIdx π b1 i : ZMod d) * (b1 : ZMod d) := by
  have : NeZero d := ⟨by omega⟩
  let f : ZMod n →+* ZMod d := ZMod.castHom hd_dvd_n (ZMod d)
  have ha_zero : (a1 : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff a1 d).mpr hd_dvd_a
  have hnat : ∀ k : ℕ, ∀ hk : k < n,
      ((π ⟨k, hk⟩).val : ZMod d) =
        ((π ⟨0, hn⟩).val : ZMod d) +
          (twoStepBlockIdx π b1 ⟨k, hk⟩ : ZMod d) * (b1 : ZMod d) := by
    intro k
    induction k with
    | zero => intro hk; rw [twoStepBlockIdx_zero hn]; simp
    | succ k ih =>
      intro hk
      have hk' : k < n := by omega
      let j : Fin (n - 1) := ⟨k, by omega⟩
      have hcastd := congrArg f (cast_cyclicDiff_zmod π j)
      simp only [map_natCast, map_sub] at hcastd
      have hblk := twoStepBlockIdx_succ_eq_ite π b1 j
      rcases hall j with hja | hjb
      · have hne : cyclicDiff π j ≠ b1 := fun heq ↦ hab (hja.symm.trans heq)
        have hblk' : twoStepBlockIdx π b1 ⟨k + 1, hk⟩ = twoStepBlockIdx π b1 ⟨k, hk'⟩ := by
          change twoStepBlockIdx π b1 ⟨j.val + 1, by omega⟩ =
            twoStepBlockIdx π b1 ⟨j.val, by omega⟩
          rw [hblk, ite_eq_right_iff.mpr fun hc ↦ absurd hc hne]
        rw [hja, ha_zero] at hcastd
        rw [eq_of_sub_eq_zero hcastd.symm, hblk', ih hk']
      · have hblk' : twoStepBlockIdx π b1 ⟨k + 1, hk⟩ = twoStepBlockIdx π b1 ⟨k, hk'⟩ + 1 := by
          change twoStepBlockIdx π b1 ⟨j.val + 1, by omega⟩ =
            twoStepBlockIdx π b1 ⟨j.val, by omega⟩ + 1
          rw [hblk, ite_eq_left_iff.mpr fun hc ↦ absurd hjb hc]
        rw [hjb] at hcastd
        have hstep : ((π ⟨k + 1, hk⟩).val : ZMod d) =
            ((π ⟨k, hk'⟩).val : ZMod d) + (b1 : ZMod d) := by
          rw [hcastd]; dsimp [j]; ring
        rw [hstep, hblk', ih hk']
        push_cast
        ring
  intro i
  exact hnat i.val i.isLt

private lemma card_fin_filter_lt {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.val < m).card = m := by
  refine Finset.card_eq_of_bijective (fun k hk ↦ ⟨k, by omega⟩) ?_ ?_ ?_
  · intro i hi; exact ⟨i.val, (Finset.mem_filter.mp hi).2, Fin.ext rfl⟩
  · intro k hk; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
  · intro k₁ k₂ _ _ hEq; exact congrArg Fin.val hEq

private lemma twoStep_block_coprime_and_bijective {n d n' a1 b1 : ℕ} (hn : 0 < n) (hd : 2 ≤ d)
    (hd_lt_n : d < n) (hd_dvd_n : d ∣ n) (hd_dvd_a : d ∣ a1) (hn_eq : d * n' = n)
    (π : Equiv.Perm (Fin n)) (hab : a1 ≠ b1)
    (hall : ∀ j : Fin (n - 1), cyclicDiff π j = a1 ∨ cyclicDiff π j = b1)
    (hcard : (Finset.univ.filter fun j : Fin (n - 1) ↦ cyclicDiff π j = b1).card = d - 1) :
    Nat.Coprime b1 d ∧
      ∀ i : Fin n, twoStepBlockIdx π b1 i = i.val / n' := by
  have : NeZero d := ⟨by omega⟩
  have hn' : 0 < n' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hn_eq; omega
  let c₀ : ZMod d := ((π ⟨0, hn⟩).val : ZMod d)
  let φ : Fin d → ZMod d := fun q ↦ c₀ + (q.val : ZMod d) * (b1 : ZMod d)
  have hmod := zmod_d_eq_twoStepBlockIdx hn hd hd_dvd_n hd_dvd_a π hall hab
  have hsurj : Function.Surjective φ := by
    intro z
    let i := π.symm ⟨z.val, lt_trans (ZMod.val_lt z) hd_lt_n⟩
    refine ⟨⟨twoStepBlockIdx π b1 i, twoStepBlockIdx_lt hd π b1 hcard i⟩, ?_⟩
    have hi : ((π i).val : ZMod d) = z := by
      have hv : (π i).val = z.val := by dsimp [i]; rw [Equiv.apply_symm_apply]
      rw [hv, ZMod.natCast_zmod_val]
    dsimp only [φ]
    rw [← hmod i, hi]
  have hcop : Nat.Coprime b1 d := by
    rcases hsurj (c₀ + 1) with ⟨q, hq⟩
    have hmul : (q.val : ZMod d) * (b1 : ZMod d) = 1 := add_left_cancel hq
    exact (ZMod.isUnit_iff_coprime b1 d).mp (isUnit_iff_exists_inv'.mpr ⟨(q.val : ZMod d), hmul⟩)
  refine ⟨hcop, ?_⟩
  let blk : Fin n → Fin d := fun i ↦ ⟨twoStepBlockIdx π b1 i, twoStepBlockIdx_lt hd π b1 hcard i⟩
  have hle_fib : ∀ q : Fin d, (Finset.univ.filter fun i : Fin n ↦ blk i = q).card ≤ n' := by
    intro q
    let S := Finset.univ.filter fun i : Fin n ↦ blk i = q
    have hinj : Set.InjOn (fun i : Fin n ↦ (⟨(π i).val / d,
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (π i).isLt hn_eq.symm)⟩ : Fin n')) S := by
      intro i₁ hi₁ i₂ hi₂ hEq
      have hdiv : (π i₁).val / d = (π i₂).val / d := congrArg Fin.val hEq
      have hz₁ : ((π i₁).val : ZMod d) = φ q := by
        rw [← (Finset.mem_filter.mp hi₁).2]; exact hmod i₁
      have hz₂ : ((π i₂).val : ZMod d) = φ q := by
        rw [← (Finset.mem_filter.mp hi₂).2]; exact hmod i₂
      have hmod_eq : (π i₁).val % d = (π i₂).val % d := by
        simpa [ZMod.val_natCast] using congrArg ZMod.val (hz₁.trans hz₂.symm)
      exact π.injective (Fin.ext (by
        rw [← Nat.div_add_mod (π i₁).val d, ← Nat.div_add_mod (π i₂).val d, hdiv, hmod_eq]))
    exact (Finset.card_le_card_of_injOn _ (fun _ _ ↦ Finset.mem_univ _) hinj).trans_eq (by simp)
  have hsum_fib : ∑ q : Fin d, (Finset.univ.filter fun i : Fin n ↦ blk i = q).card =
      ∑ _q : Fin d, n' := by
    have hpart : (Finset.univ : Finset (Fin d)).biUnion
        (fun q ↦ Finset.univ.filter fun i : Fin n ↦ blk i = q) = Finset.univ := by ext i; simp
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin d))
        (fun q ↦ Finset.univ.filter fun i : Fin n ↦ blk i = q) := fun q₁ _ q₂ _ hne ↦
      Finset.disjoint_left.mpr fun i h₁ h₂ ↦
        hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
    rw [← Finset.card_biUnion hdisj, hpart, Finset.card_univ, Fintype.card_fin,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hn_eq]
  have hcard_fib : ∀ q : Fin d, (Finset.univ.filter fun i : Fin n ↦ blk i = q).card = n' := fun q ↦
    (Finset.sum_eq_sum_iff_of_le (fun q' _ ↦ hle_fib q')).mp hsum_fib q (Finset.mem_univ q)
  have hcard_lt : ∀ m : ℕ, m ≤ d →
      (Finset.univ.filter fun i : Fin n ↦ twoStepBlockIdx π b1 i < m).card = m * n' := by
    intro m hm
    have hbi :
        (Finset.univ.filter fun i : Fin n ↦ twoStepBlockIdx π b1 i < m) =
          (Finset.univ.filter fun q : Fin d ↦ q.val < m).biUnion
            (fun q ↦ Finset.univ.filter fun i : Fin n ↦ blk i = q) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, blk]
      constructor
      · intro hi
        exact ⟨⟨twoStepBlockIdx π b1 i, twoStepBlockIdx_lt hd π b1 hcard i⟩, hi, rfl⟩
      · rintro ⟨q, hqm, hq⟩
        rwa [← hq] at hqm
    have hdisj : Set.PairwiseDisjoint (Finset.univ.filter fun q : Fin d ↦ q.val < m)
        (fun q ↦ Finset.univ.filter fun i : Fin n ↦ blk i = q) := fun q₁ _ q₂ _ hne ↦
      Finset.disjoint_left.mpr fun i h₁ h₂ ↦
        hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
    rw [hbi, Finset.card_biUnion hdisj]
    simp_rw [hcard_fib]
    rw [Finset.sum_const, smul_eq_mul, card_fin_filter_lt hm]
  intro i
  have hi_bd : twoStepBlockIdx π b1 i < d := twoStepBlockIdx_lt hd π b1 hcard i
  have hlo : twoStepBlockIdx π b1 i * n' ≤ i.val := by
    have hsub :
        (Finset.univ.filter fun i' : Fin n ↦ twoStepBlockIdx π b1 i' < twoStepBlockIdx π b1 i) ⊆
          Finset.univ.filter fun i' : Fin n ↦ i'.val < i.val := by
      intro i' hi'
      rw [Finset.mem_filter] at hi' ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hge
      have hmono := twoStepBlockIdx_mono π b1 (Fin.le_def.mpr (not_lt.mp hge))
      omega
    have hc1 := hcard_lt (twoStepBlockIdx π b1 i) hi_bd.le
    have hc2 := card_fin_filter_lt i.isLt.le
    have hle := Finset.card_le_card hsub
    omega
  have hhi : i.val < (twoStepBlockIdx π b1 i + 1) * n' := by
    have hsub :
        (Finset.univ.filter fun i' : Fin n ↦ i'.val < i.val + 1) ⊆
          Finset.univ.filter fun i' : Fin n ↦
            twoStepBlockIdx π b1 i' < twoStepBlockIdx π b1 i + 1 := by
      intro i' hi'
      rw [Finset.mem_filter] at hi' ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hmono := twoStepBlockIdx_mono π b1 (Fin.le_def.mpr (Nat.lt_succ_iff.mp hi'.2))
      omega
    have hc1 := hcard_lt (twoStepBlockIdx π b1 i + 1) hi_bd
    have hc2 := card_fin_filter_lt (by omega : i.val + 1 ≤ n)
    have hle := Finset.card_le_card hsub
    omega
  symm
  have hk_eq : i.val = (i.val - twoStepBlockIdx π b1 i * n') + n' * twoStepBlockIdx π b1 i := by
    rw [mul_comm n']; omega
  have hrem : i.val - twoStepBlockIdx π b1 i * n' < n' := by rw [add_one_mul] at hhi; omega
  rw [hk_eq, Nat.add_mul_div_left _ _ hn', Nat.div_eq_of_lt hrem, zero_add]

/-- Dominant-step plus bridge enumeration: for `a ≠ b : Fin (n - 1)` with
`d := Nat.gcd (a.val + 1) n ≥ 2`, the directed inventory at
`twoStepProfile n a b (n - d) (d - 1)` equals `n` if `Nat.Coprime ((b.val + 1) % d) d`,
and `0` otherwise. -/
theorem directedInventory_twoStepProfile {n : ℕ} {a b : Fin (n - 1)} (hab : a ≠ b)
    (hd : 2 ≤ Nat.gcd (a.val + 1) n) :
    directedInventory n
        (twoStepProfile n a b (n - Nat.gcd (a.val + 1) n) (Nat.gcd (a.val + 1) n - 1)) =
      if Nat.Coprime ((b.val + 1) % Nat.gcd (a.val + 1) n) (Nat.gcd (a.val + 1) n) then n
      else 0 := by
  let d := Nat.gcd (a.val + 1) n
  let n' := n / d
  let a' := (a.val + 1) / d
  have hn2 : 2 ≤ n := by have := a.isLt; omega
  have hn_pos : 0 < n := by omega
  have hd_pos : 0 < d := by omega
  have hd_dvd_a : d ∣ a.val + 1 := Nat.gcd_dvd_left _ _
  have hd_dvd_n : d ∣ n := Nat.gcd_dvd_right _ _
  have ha_lt : a.val + 1 < n := by have := a.isLt; omega
  have hb_lt : b.val + 1 < n := by have := b.isLt; omega
  have hd_le_a : d ≤ a.val + 1 := Nat.le_of_dvd (Nat.succ_pos _) hd_dvd_a
  have hd_lt_n : d < n := lt_of_le_of_lt hd_le_a ha_lt
  have hn_eq : d * n' = n := Nat.mul_div_cancel' hd_dvd_n
  have ha_eq : d * a' = a.val + 1 := Nat.mul_div_cancel' hd_dvd_a
  have hn'_ge : 2 ≤ n' := by
    by_contra hlt
    have hmul : d * n' ≤ d * 1 := Nat.mul_le_mul_left d (by omega)
    rw [hn_eq, mul_one] at hmul
    omega
  have hcop_an : Nat.Coprime a' n' :=
    Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left n (Nat.succ_pos _))
  have hcop_iff : Nat.Coprime ((b.val + 1) % d) d ↔ Nat.Coprime (b.val + 1) d := by
    rw [Nat.Coprime, Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
  have hab1 : a.val + 1 ≠ b.val + 1 := fun hEq ↦ hab (Fin.ext (by omega))
  classical
  have hrhs :
      (if Nat.Coprime ((b.val + 1) % d) d then n else 0) =
        if Nat.Coprime (b.val + 1) d then n else 0 := by
    by_cases h1 : Nat.Coprime (b.val + 1) d <;> simp [hcop_iff, h1]
  change directedInventory n (twoStepProfile n a b (n - d) (d - 1)) =
    if Nat.Coprime ((b.val + 1) % d) d then n else 0
  rw [hrhs]
  split_ifs with hcop
  · rw [directedInventory_def]
    refine Finset.card_eq_of_bijective
      (fun k hk ↦ twoStepPerm hn_pos hd (by omega) hn_eq ha_eq hcop_an hcop ⟨k, hk⟩) ?_ ?_ ?_
    · intro π hπ
      have hprof : cyclicDiffProfile π = twoStepProfile n a b (n - d) (d - 1) :=
        (Finset.mem_filter.mp hπ).2
      obtain ⟨hall, hcard⟩ := (cyclicDiffProfile_eq_twoStepProfile_iff hab hd hd_lt_n π).mp hprof
      obtain ⟨_, hblk⟩ := twoStep_block_coprime_and_bijective hn_pos hd hd_lt_n hd_dvd_n hd_dvd_a
        hn_eq π hab1 hall hcard
      refine ⟨(π ⟨0, hn_pos⟩).val, (π ⟨0, hn_pos⟩).isLt, ?_⟩
      let s : Fin n := ⟨(π ⟨0, hn_pos⟩).val, (π ⟨0, hn_pos⟩).isLt⟩
      refine (perm_eq_of_zero_and_cyclicDiff (by omega) ?_ ?_).symm
      · exact (twoStepPerm_zero hn_pos hd (by omega) hn_eq ha_eq hcop_an hcop s).symm
      · intro j
        rw [cyclicDiff_twoStepPerm hn_pos hd hn'_ge hn_eq ha_eq hcop_an hcop ha_lt hb_lt s j]
        have hsucc := hblk ⟨j.val + 1, by omega⟩
        have hcur := hblk ⟨j.val, by omega⟩
        have hstep := twoStepBlockIdx_succ_eq_ite π (b.val + 1) j
        dsimp only at hsucc hcur
        rw [hsucc, hcur] at hstep
        split_ifs with hmod
        · obtain ⟨_, hdiv⟩ := div_succ_of_mod_succ_eq_zero hn'_ge hmod
          by_cases hjb : cyclicDiff π j = b.val + 1
          · exact hjb
          · have hstep' : (j.val + 1) / n' = j.val / n' := by simpa [hjb] using hstep
            omega
        · obtain ⟨_, hdiv, _⟩ := div_succ_of_mod_succ_ne_zero (by omega) hmod
          by_cases hjb : cyclicDiff π j = b.val + 1
          · have hstep' : (j.val + 1) / n' = j.val / n' + 1 := by simpa [hjb] using hstep
            omega
          · rcases hall j with hja | hjb'
            · exact hja
            · exact absurd hjb' hjb
    · intro k hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      refine (cyclicDiffProfile_eq_twoStepProfile_iff hab hd hd_lt_n _).mpr ⟨fun j ↦ ?_, ?_⟩
      · rw [cyclicDiff_twoStepPerm hn_pos hd hn'_ge hn_eq ha_eq hcop_an hcop ha_lt hb_lt
          ⟨k, hk⟩ j]
        split_ifs
        · exact Or.inr rfl
        · exact Or.inl rfl
      · have hcongr :
            (Finset.univ.filter fun j : Fin (n - 1) ↦
                cyclicDiff (twoStepPerm hn_pos hd (by omega) hn_eq ha_eq hcop_an hcop ⟨k, hk⟩) j =
                  b.val + 1) =
              Finset.univ.filter fun j : Fin (n - 1) ↦ (j.val + 1) % n' = 0 := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [cyclicDiff_twoStepPerm hn_pos hd hn'_ge hn_eq ha_eq hcop_an hcop ha_lt hb_lt
            ⟨k, hk⟩ j]
          split_ifs with hmod
          · simp [hmod]
          · simp only [hmod, iff_false]
            exact hab1
        rw [hcongr]
        exact card_filter_succ_mod_eq_zero hn'_ge hn_eq
    · intro k₁ k₂ hk₁ hk₂ hEq
      have h0 := congrArg (fun π : Equiv.Perm (Fin n) ↦ π ⟨0, hn_pos⟩) hEq
      rw [twoStepPerm_zero, twoStepPerm_zero] at h0
      exact congrArg Fin.val h0
  · rw [directedInventory_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro π _ hprof
    obtain ⟨hall, hcard⟩ := (cyclicDiffProfile_eq_twoStepProfile_iff hab hd hd_lt_n π).mp hprof
    exact hcop (twoStep_block_coprime_and_bijective hn_pos hd hd_lt_n hd_dvd_n hd_dvd_a hn_eq π
      hab1 hall hcard).1

/-- Concrete composite-modulus specialization (`n = 9`, dominant step `3` of multiplicity `6`,
and bridge step `b.val + 1` not divisible by `3` of multiplicity `2`), yielding inventory `9`. -/
theorem directedInventory_twoStepProfile_nine {b : Fin 8} (hb : ¬ 3 ∣ b.val + 1) :
    directedInventory 9 (twoStepProfile 9 ⟨2, by decide⟩ b 6 2) = 9 := by
  have hab : (⟨2, by decide⟩ : Fin 8) ≠ b := by
    intro h; subst h; exact hb (by decide)
  have hd : Nat.gcd ((⟨2, by decide⟩ : Fin 8).val + 1) 9 = 3 := by decide
  have h := directedInventory_twoStepProfile (n := 9) hab
    (by change 2 ≤ Nat.gcd _ 9; rw [hd]; omega)
  rw [hd] at h
  simp only [Nat.reduceSub] at h
  have hcop : Nat.Coprime ((b.val + 1) % 3) 3 := by
    have hiff : Nat.Coprime ((b.val + 1) % 3) 3 ↔ Nat.Coprime (b.val + 1) 3 := by
      rw [Nat.Coprime, Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hiff.mpr (Nat.prime_three.coprime_iff_not_dvd.mpr hb).symm
  rw [h]
  split_ifs
  rfl

end TwoStep

end Papers.arxiv_2609_28808
