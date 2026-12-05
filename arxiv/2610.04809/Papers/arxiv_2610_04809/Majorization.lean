module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sihong Pan, Mark Skandera, Jiayuan Wang,
   "From Unit Interval Orders to Totally Nonnegative Matrices: Permanental Inequalities and
   Bruhat-Increasing Bijections", arXiv:2610.04809, https://arxiv.org/abs/2610.04809. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Analysis.Convex.Slope

/-!
# Majorization, Nearly Equal Partitions, and Factorial Inequalities

Formalizes the majorization, Karamata sum, nearly equal composition, and multinomial / factorial
inequalities from Section 3 (first half) and Section 6 (opening) of Sihong Pan, Mark Skandera, and
Jiayuan Wang, *From Unit Interval Orders to Totally Nonnegative Matrices: Permanental Inequalities
and Bruhat-Increasing Bijections* (`arXiv:2610.04809`), in Lean with standard axioms.

## Main declarations

* `natRobinHood`, `prod_factorial_natRobinHood_le`, `multinomial_le_natRobinHood`, `IsNearlyEqual`,
  `nearlyEqualPart`, `prod_factorial_le_of_nearlyEqual_pred`: unit transfers and nearly equal parts.
* `NatPartition`, `NatMajorizedBy`, `NatPartition.exists_unit_transfer_of_covBy`,
  `NatMajorizedBy.prod_factorial_le`, `factorial_div_two_mul_ceil_le`,
  `majorizedBy_iff_forall_convexOn_sum_le`, `natMajorizedBy_iff_forall_convexOn_sum_le`:
  majorization cover steps, factorial monotonicity, and Karamata's inequality.
* `karamataSumG`, `karamataSumG_succ_sub`, `karamataSumG_succ_sub_ge`, `sortAppend`,
  `nearlyEqualPart_sort_majorizedBy`, `nearlyEqualPart_prod_factorial_le`,
  `nearlyEqualPart_prod_factorial_div_le`, `factorial_halves_mul_le`, `factorial_halves_div_le`,
  `factorial_halves_mul_pred_le`, `factorial_halves_div_pred_le`: Karamata sums and ratio bounds.
* `residueInterval`, `card_residueInterval_nearlyEqual`, `multinomial_eq_sum_sub_one`,
  `prod_factorial_residueInterval_le`, `prod_factorial_residueInterval_div_le`: modulo-`s` bounds.

## Source correspondence

* Section 3: `l:multiincrement` (`multinomial_le_natRobinHood`, `prod_factorial_natRobinHood_le`),
  `c:max central multi` (`prod_factorial_le_of_nearlyEqual_pred`), `l:majorize`
  (`NatPartition.exists_unit_transfer_of_covBy`), `p:majorfracineq`
  (`NatMajorizedBy.prod_factorial_le`), `p:factorial inequality` (`factorial_div_two_mul_ceil_le`),
  `l:Karamata` (`majorizedBy_iff_forall_convexOn_sum_le`,
  `natMajorizedBy_iff_forall_convexOn_sum_le`), `l:G function 1` (`karamataSumG_succ_sub`),
  `l:G function 2` (`karamataSumG_succ_sub_ge`), `p:nearly equal parts maj order`
  (`nearlyEqualPart_sort_majorizedBy`), `c:multi factorial inequality`
  (`nearlyEqualPart_prod_factorial_le`, `nearlyEqualPart_prod_factorial_div_le`,
  `nearlyEqual_prod_factorial_le`), `p:max factorial` (`factorial_halves_mul_le`,
  `factorial_halves_div_le`), `p:max factorial2` (`factorial_halves_mul_pred_le`,
  `factorial_halves_div_pred_le`).
* Section 6: `o:r mod s counting` (`card_residueInterval_nearlyEqual`), `eq:genfracinq`
  (`prod_factorial_residueInterval_le`, `prod_factorial_residueInterval_div_le`).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function
open scoped Nat

namespace Papers.arxiv_2610_04809

private lemma card_filter_val_lt {p m : ℕ} (hm : m ≤ p) :
    #(univ.filter fun i : Fin p ↦ i.val < m) = m := by
  have hbij : (univ.filter fun i : Fin p ↦ i.val < m) = univ.map (Fin.castLEEmb hm) := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hbij, card_map, card_fin]
private lemma sum_comp_decSort {n : ℕ} {α β : Type*} [LinearOrder α] [AddCommMonoid β]
    (z : Fin n → α) (g : α → β) : ∑ i, g (TauCeti.decSort z i) = ∑ i, g (z i) := by
  rw [TauCeti.decSort_eq_comp_sortDesc]; exact Equiv.sum_comp (Tuple.sortDesc z) (g ∘ z)
private lemma prod_comp_decSort {n : ℕ} {α β : Type*} [LinearOrder α] [CommMonoid β]
    (z : Fin n → α) (g : α → β) : ∏ i, g (TauCeti.decSort z i) = ∏ i, g (z i) := by
  rw [TauCeti.decSort_eq_comp_sortDesc]; exact Equiv.prod_comp (Tuple.sortDesc z) (g ∘ z)
private lemma real_div_le_div_of_nat_mul_le {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (h : d * a ≤ c * b) : (a : ℝ) / (b : ℝ) ≤ (c : ℝ) / (d : ℝ) := by
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr hd)]
  have hcast : ((d * a : ℕ) : ℝ) ≤ ((c * b : ℕ) : ℝ) := Nat.cast_le.mpr h
  rw [Nat.cast_mul, Nat.cast_mul] at hcast; linarith

/-! ### 1. Unit transfers on weak compositions and nearly equal parts -/

/-- Unit transfer on `a : Fin k → ℕ` incrementing `h` by `1` and decrementing `l` by `1`. -/
def natRobinHood {k : ℕ} (a : Fin k → ℕ) (h l : Fin k) : Fin k → ℕ :=
  fun i ↦ if i = h then a i + 1 else if i = l then a i - 1 else a i
theorem natRobinHood_def {k : ℕ} (a : Fin k → ℕ) (h l : Fin k) :
    natRobinHood a h l = fun i ↦ if i = h then a i + 1 else if i = l then a i - 1 else a i := rfl
@[simp, grind =] theorem natRobinHood_apply_left {k : ℕ} (a : Fin k → ℕ) (h l : Fin k) :
    natRobinHood a h l h = a h + 1 := by simp [natRobinHood]
@[simp, grind =] theorem natRobinHood_apply_right {k : ℕ} (a : Fin k → ℕ) {h l : Fin k}
    (hhl : h ≠ l) : natRobinHood a h l l = a l - 1 := by simp [natRobinHood, hhl.symm]
@[simp, grind =] theorem natRobinHood_apply_of_ne {k : ℕ} (a : Fin k → ℕ) {h l i : Fin k}
    (hih : i ≠ h) (hil : i ≠ l) : natRobinHood a h l i = a i := by simp [natRobinHood, hih, hil]
private lemma sum_filter_natRobinHood_add {k : ℕ} (a : Fin k → ℕ) {h l : Fin k} (hhl : h ≠ l)
    (hal : 1 ≤ a l) (S : Finset (Fin k)) :
    (∑ i ∈ S, natRobinHood a h l i) + (if l ∈ S then 1 else 0) =
      (∑ i ∈ S, a i) + (if h ∈ S then 1 else 0) := by
  have hpoint (i : Fin k) :
      natRobinHood a h l i + (if i = l then 1 else 0) = a i + (if i = h then 1 else 0) := by
    by_cases hih : i = h
    · subst hih; rw [natRobinHood_apply_left]; simp [hhl]
    · by_cases hil : i = l
      · subst hil; rw [natRobinHood_apply_right a hhl]; simp [hhl.symm]; omega
      · rw [natRobinHood_apply_of_ne a hih hil]; simp [hih, hil]
  simpa [sum_add_distrib] using sum_congr (s₁ := S) rfl fun i _ ↦ hpoint i
theorem sum_natRobinHood {k : ℕ} (a : Fin k → ℕ) {h l : Fin k} (hhl : h ≠ l) (hal : 1 ≤ a l) :
    ∑ i, natRobinHood a h l i = ∑ i, a i := by
  have h := sum_filter_natRobinHood_add a hhl hal univ; simp only [mem_univ, ↓reduceIte] at h; omega
private lemma prefixSum_natRobinHood_add {k : ℕ} (a : Fin k → ℕ) {h l : Fin k} (hhl : h ≠ l)
    (hal : 1 ≤ a l) (m : ℕ) :
    TauCeti.prefixSum m (natRobinHood a h l) + (if l.val < m then 1 else 0) =
      TauCeti.prefixSum m a + (if h.val < m then 1 else 0) := by
  simpa [TauCeti.prefixSum_def] using
    sum_filter_natRobinHood_add a hhl hal (univ.filter fun i : Fin k ↦ i.val < m)
@[to_additive]
private lemma prod_natRobinHood_eq {k : ℕ} {M : Type*} [CommMonoid M] (g : ℕ → M) (a : Fin k → ℕ)
    {h l : Fin k} (hhl : h ≠ l) : (∏ i, g (natRobinHood a h l i)) =
      g (a h + 1) * g (a l - 1) * ∏ i ∈ (univ.erase h).erase l, g (a i) := by
  have hl_mem : l ∈ univ.erase h := mem_erase.mpr ⟨hhl.symm, mem_univ l⟩
  rw [← mul_prod_erase univ _ (mem_univ h), ← mul_prod_erase (univ.erase h) _ hl_mem,
    natRobinHood_apply_left, natRobinHood_apply_right a hhl, ← mul_assoc]
  exact congrArg _ <| prod_congr rfl fun i hi ↦
    congrArg g (natRobinHood_apply_of_ne a (mem_erase.mp (mem_erase.mp hi).2).1 (mem_erase.mp hi).1)

/-- Moving one unit from coordinate `l` to `h` with `a h + 2 ≤ a l` decreases `∏ i, (a i)!`. -/
theorem prod_factorial_natRobinHood_le {k : ℕ} (a : Fin k → ℕ) {h l : Fin k}
    (hgap : a h + 2 ≤ a l) : ∏ i, (natRobinHood a h l i)! ≤ ∏ i, (a i)! := by
  have hhl : h ≠ l := fun heq ↦ by subst heq; omega
  have hl_mem : l ∈ univ.erase h := mem_erase.mpr ⟨hhl.symm, mem_univ l⟩
  rw [prod_natRobinHood_eq Nat.factorial a hhl,
    ← mul_prod_erase univ _ (mem_univ h), ← mul_prod_erase (univ.erase h) _ hl_mem, ← mul_assoc]
  refine Nat.mul_le_mul_right _ ?_
  obtain ⟨m, hm⟩ : ∃ m, a l = m + 1 := ⟨a l - 1, by omega⟩
  rw [hm, Nat.add_sub_cancel, Nat.factorial_succ (a h), Nat.factorial_succ m]
  calc (a h + 1) * (a h)! * m ! = (a h + 1) * ((a h)! * m !) := by ring
    _ ≤ (m + 1) * ((a h)! * m !) := Nat.mul_le_mul_right _ (by omega)
    _ = (a h)! * ((m + 1) * m !) := by ring

/-- Balancing coordinates separated by at least `2` increases the multinomial coefficient. -/
theorem multinomial_le_natRobinHood {k : ℕ} (a : Fin k → ℕ) {h l : Fin k} (hgap : a h + 2 ≤ a l) :
    Nat.multinomial univ a ≤ Nat.multinomial univ (natRobinHood a h l) := by
  have hhl : h ≠ l := fun heq ↦ by subst heq; omega
  have hspec1 := Nat.multinomial_spec univ a
  have hspec2 := Nat.multinomial_spec univ (natRobinHood a h l)
  rw [sum_natRobinHood a hhl (by omega)] at hspec2
  have hle := (Nat.mul_le_mul_right _ (prod_factorial_natRobinHood_le a hgap)).trans
    (hspec1.trans hspec2.symm).le
  exact le_of_mul_le_mul_left hle (prod_pos (s := univ) fun _ _ ↦ Nat.factorial_pos _)

/-- A tuple of natural numbers has *nearly equal parts* if any two entries differ by at most `1`. -/
def IsNearlyEqual {k : ℕ} (a : Fin k → ℕ) : Prop := ∀ i j : Fin k, (a i : ℤ) - (a j : ℤ) ≤ 1
theorem isNearlyEqual_def {k : ℕ} (a : Fin k → ℕ) :
    IsNearlyEqual a ↔ ∀ i j : Fin k, (a i : ℤ) - (a j : ℤ) ≤ 1 := Iff.rfl
@[simp, grind =] theorem isNearlyEqual_iff_le_add_one {k : ℕ} {a : Fin k → ℕ} :
    IsNearlyEqual a ↔ ∀ i j : Fin k, a i ≤ a j + 1 :=
  forall_congr' fun _ ↦ forall_congr' fun _ ↦ by omega
theorem IsNearlyEqual.comp_perm {k : ℕ} {a : Fin k → ℕ} (ha : IsNearlyEqual a)
    (σ : Equiv.Perm (Fin k)) : IsNearlyEqual (a ∘ σ) :=
  isNearlyEqual_iff_le_add_one.mpr fun i j ↦ isNearlyEqual_iff_le_add_one.mp ha (σ i) (σ j)
theorem IsNearlyEqual.decSort {k : ℕ} {a : Fin k → ℕ} (ha : IsNearlyEqual a) :
    IsNearlyEqual (TauCeti.decSort a) := by
  rw [TauCeti.decSort_eq_comp_sortDesc]; exact ha.comp_perm _

private lemma sum_sq_natRobinHood_lt {k : ℕ} (a : Fin k → ℕ) {h l : Fin k}
    (hgap : a h + 2 ≤ a l) : ∑ i, (natRobinHood a h l i) ^ 2 < ∑ i, (a i) ^ 2 := by
  have hhl : h ≠ l := fun heq ↦ by subst heq; omega
  have hl_mem : l ∈ univ.erase h := mem_erase.mpr ⟨hhl.symm, mem_univ l⟩
  rw [sum_natRobinHood_eq (· ^ 2) a hhl,
    ← add_sum_erase univ _ (mem_univ h), ← add_sum_erase (univ.erase h) _ hl_mem, ← add_assoc]
  refine Nat.add_lt_add_right ?_ _
  obtain ⟨m, hm⟩ : ∃ m, a l = m + 1 := ⟨a l - 1, by omega⟩; rw [hm, Nat.add_sub_cancel]; nlinarith

private lemma exists_nearlyEqual_le_prod_factorial :
    ∀ s : ℕ, ∀ {k : ℕ} (a : Fin k → ℕ), ∑ i, (a i) ^ 2 = s →
      ∃ b : Fin k → ℕ, ∑ i, b i = ∑ i, a i ∧ IsNearlyEqual b ∧ ∏ i, (b i)! ≤ ∏ i, (a i)! := by
  intro s; induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro k a hs; by_cases hnear : IsNearlyEqual a
    · exact ⟨a, rfl, hnear, le_rfl⟩
    · rw [isNearlyEqual_iff_le_add_one] at hnear; push Not at hnear; obtain ⟨l, h, hgap⟩ := hnear
      have hhl : h ≠ l := fun heq ↦ by subst heq; omega
      obtain ⟨b, hsum, hbnear, hprod⟩ :=
        ih _ (hs ▸ sum_sq_natRobinHood_lt a hgap) (natRobinHood a h l) rfl
      exact ⟨b, hsum.trans (sum_natRobinHood a hhl (by omega)), hbnear,
        hprod.trans (prod_factorial_natRobinHood_le a hgap)⟩

/-- The canonical partition `ρ(n, p)` of `n` into `p` nearly equal parts in nonincreasing order. -/
def nearlyEqualPart (n p : ℕ) : Fin p → ℕ := fun i ↦ n / p + if i.val < n % p then 1 else 0
theorem nearlyEqualPart_def (n p : ℕ) :
    nearlyEqualPart n p = fun i ↦ n / p + if i.val < n % p then 1 else 0 := rfl
@[simp, grind =] theorem nearlyEqualPart_apply (n p : ℕ) (i : Fin p) :
    nearlyEqualPart n p i = n / p + if i.val < n % p then 1 else 0 := rfl
theorem nearlyEqualPart_antitone (n p : ℕ) : Antitone (nearlyEqualPart n p) := fun i j hij ↦ by
  simp only [nearlyEqualPart_apply]; have := Fin.le_def.mp hij; split_ifs <;> omega
theorem isNearlyEqual_nearlyEqualPart (n p : ℕ) : IsNearlyEqual (nearlyEqualPart n p) :=
  isNearlyEqual_iff_le_add_one.mpr fun _ _ ↦ by
    simp only [nearlyEqualPart_apply]; split_ifs <;> omega
@[grind =] theorem sum_nearlyEqualPart {p : ℕ} (hp : 0 < p) (n : ℕ) :
    ∑ i, nearlyEqualPart n p i = n := by
  simp only [nearlyEqualPart_apply, sum_add_distrib, sum_const, card_fin, smul_eq_mul,
    sum_boole, Nat.cast_id, card_filter_val_lt (Nat.mod_lt n hp).le]
  have := Nat.div_add_mod n p; omega

/-- Any weak composition of `n` into `p` nearly equal parts (`0 < p`) sorts to `nearlyEqualPart`. -/
theorem decSort_eq_nearlyEqualPart_of_isNearlyEqual {p n : ℕ} {a : Fin p → ℕ}
    (hp : 0 < p) (hsum : ∑ i, a i = n) (ha : IsNearlyEqual a) :
    TauCeti.decSort a = nearlyEqualPart n p := by
  set d := TauCeti.decSort a; have hd_anti : Antitone d := TauCeti.decSort_antitone a
  have hd_sum : ∑ i, d i = n := (TauCeti.sum_decSort a).trans hsum
  set lastIdx : Fin p := ⟨p - 1, by omega⟩; set q := d lastIdx
  have hbounds : ∀ i : Fin p, q ≤ d i ∧ d i ≤ q + 1 := fun i ↦
    ⟨hd_anti (Fin.le_def.mpr (by have := i.isLt; simp [lastIdx]; omega)),
      isNearlyEqual_iff_le_add_one.mp ha.decSort i lastIdx⟩
  set S : Finset (Fin p) := univ.filter fun i : Fin p ↦ d i = q + 1
  have hdi : ∀ i : Fin p, d i = q + if i ∈ S then 1 else 0 := fun i ↦ by
    have := hbounds i; simp only [S, mem_filter, mem_univ, true_and]; split_ifs <;> omega
  have hsum_eq : p * q + S.card = n := by
    have h1 : ∑ i : Fin p, (q + if i ∈ S then 1 else 0) = n := by simpa only [← hdi] using hd_sum
    simpa [sum_add_distrib, sum_boole] using h1
  have hlt_p : S.card < p := by
    simpa using card_lt_card ((ssubset_iff_of_subset (subset_univ S)).mpr
      ⟨lastIdx, mem_univ _, by simp [S, q]⟩)
  have hq : q = n / p := by
    have h1 := congrArg (· / p) hsum_eq
    rwa [Nat.mul_add_div hp, Nat.div_eq_zero_iff.mpr (Or.inr hlt_p), add_zero] at h1
  have hScard : S.card = n % p := by have hdiv := Nat.div_add_mod n p; rw [← hq] at hdiv; omega
  have hS_Iio : S = univ.filter fun i : Fin p ↦ i.val < S.card := by
    refine eq_of_subset_of_card_le (fun i hi ↦ ?_) (by rw [card_filter_val_lt hlt_p.le])
    simp only [mem_filter, mem_univ, true_and]; by_contra hge
    have hsub : (univ.filter fun j : Fin p ↦ j.val < i.val + 1) ⊆ S := fun j hj ↦ by
      have hji : j ≤ i := Fin.le_def.mpr (by have := (mem_filter.mp hj).2; omega)
      have := hbounds j; have : d i = q + 1 := (mem_filter.mp hi).2; have := hd_anti hji
      simp only [S, mem_filter, mem_univ, true_and]; omega
    have hle_c := card_le_card hsub; rw [card_filter_val_lt (by omega)] at hle_c; omega
  ext i; rw [hdi i, nearlyEqualPart_apply, hq, hS_Iio, hScard]; simp

theorem prod_factorial_eq_nearlyEqualPart_of_isNearlyEqual {p n : ℕ} {a : Fin p → ℕ}
    (hp : 0 < p) (hsum : ∑ i, a i = n) (ha : IsNearlyEqual a) :
    ∏ i, (a i)! = ∏ i, (nearlyEqualPart n p i)! := by
  rw [← prod_comp_decSort a Nat.factorial, decSort_eq_nearlyEqualPart_of_isNearlyEqual hp hsum ha]

/-- For weak compositions `a : Fin (k - 1) → ℕ` and `b : Fin k → ℕ` of `n` (`1 ≤ k`) both having
nearly equal parts, `∏ i, (b i)! ≤ ∏ i, (a i)!`. -/
theorem prod_factorial_le_of_nearlyEqual_pred {k n : ℕ} (hk : 1 ≤ k)
    {a : Fin (k - 1) → ℕ} {b : Fin k → ℕ} (ha_sum : ∑ i, a i = n) (hb_sum : ∑ i, b i = n)
    (_ha_near : IsNearlyEqual a) (hb_near : IsNearlyEqual b) : ∏ i, (b i)! ≤ ∏ i, (a i)! := by
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
  let aSnoc : Fin (k - 1 + 1) → ℕ := Fin.snoc (α := fun _ ↦ ℕ) a 0
  set aPad : Fin k → ℕ := aSnoc ∘ Fin.cast hk_eq.symm
  have haPad_sum : ∑ i, aPad i = n :=
    (Equiv.sum_comp (Fin.castOrderIso hk_eq.symm).toEquiv aSnoc).trans
      (by simp [aSnoc, Fin.sum_univ_castSucc, ha_sum])
  have haPad_prod : ∏ i, (aPad i)! = ∏ i, (a i)! :=
    (Equiv.prod_comp (Fin.castOrderIso hk_eq.symm).toEquiv (fun t ↦ (aSnoc t)!)).trans
      (by simp [aSnoc, Fin.prod_univ_castSucc])
  obtain ⟨c, hc_sum, hc_near, hc_prod⟩ := exists_nearlyEqual_le_prod_factorial _ aPad rfl
  have hc_eq : ∏ i, (c i)! = ∏ i, (b i)! :=
    (prod_factorial_eq_nearlyEqualPart_of_isNearlyEqual hk (hc_sum.trans haPad_sum) hc_near).trans
      (prod_factorial_eq_nearlyEqualPart_of_isNearlyEqual hk hb_sum hb_near).symm
  exact (hc_eq ▸ hc_prod).trans haPad_prod.le

/-! ### 2. Majorization on natural tuples and partitions, cover steps, and Karamata's inequality -/

/-- Majorization between natural-number tuples (possibly of different lengths `r` and `s`). -/
def NatMajorizedBy {r s : ℕ} (x : Fin r → ℕ) (y : Fin s → ℕ) : Prop :=
  (∀ k : ℕ, TauCeti.prefixSum k (TauCeti.decSort x) ≤ TauCeti.prefixSum k (TauCeti.decSort y)) ∧
    ∑ i, x i = ∑ j, y j
theorem natMajorizedBy_def {r s : ℕ} {x : Fin r → ℕ} {y : Fin s → ℕ} :
    NatMajorizedBy x y ↔ (∀ k : ℕ, TauCeti.prefixSum k (TauCeti.decSort x) ≤
      TauCeti.prefixSum k (TauCeti.decSort y)) ∧ ∑ i, x i = ∑ j, y j := Iff.rfl
private lemma prefixSum_natCast {n : ℕ} (k : ℕ) (z : Fin n → ℕ) :
    TauCeti.prefixSum k (fun i ↦ (z i : ℝ)) = ((TauCeti.prefixSum k z : ℕ) : ℝ) := by
  simp [TauCeti.prefixSum_def]

/-- On equal-length tuples, `NatMajorizedBy` agrees with `TauCeti.MajorizedBy` over `ℝ`. -/
@[simp, grind =] theorem natMajorizedBy_iff_majorizedBy_real {n : ℕ} {x y : Fin n → ℕ} :
    NatMajorizedBy x y ↔ TauCeti.MajorizedBy (fun i ↦ (x i : ℝ)) (fun i ↦ (y i : ℝ)) := by
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, TauCeti.weaklySubmajorizedBy_def,
    NatMajorizedBy]
  have hcast (z : Fin n → ℕ) :
      TauCeti.decSort (fun i ↦ (z i : ℝ)) = fun i ↦ ((TauCeti.decSort z i : ℕ) : ℝ) :=
    TauCeti.decSort_comp_monotone Nat.mono_cast z
  refine ⟨fun ⟨hle, hsum⟩ ↦ ⟨fun k ↦ ?_, by exact_mod_cast hsum⟩,
    fun ⟨hle, hsum⟩ ↦ ⟨fun k ↦ ?_, by exact_mod_cast hsum⟩⟩
  · rw [hcast x, hcast y, prefixSum_natCast, prefixSum_natCast]; exact_mod_cast hle k
  · have hk := hle k
    rw [hcast x, hcast y, prefixSum_natCast, prefixSum_natCast] at hk; exact_mod_cast hk

namespace NatMajorizedBy
theorem refl {r : ℕ} (x : Fin r → ℕ) : NatMajorizedBy x x := ⟨fun _ ↦ le_rfl, rfl⟩
@[trans] theorem trans {r s t : ℕ} {x : Fin r → ℕ} {y : Fin s → ℕ} {z : Fin t → ℕ}
    (hxy : NatMajorizedBy x y) (hyz : NatMajorizedBy y z) : NatMajorizedBy x z :=
  ⟨fun k ↦ (hxy.1 k).trans (hyz.1 k), hxy.2.trans hyz.2⟩
theorem comp_perm_left {r s : ℕ} {x : Fin r → ℕ} {y : Fin s → ℕ}
    (h : NatMajorizedBy x y) (σ : Equiv.Perm (Fin r)) : NatMajorizedBy (x ∘ σ) y :=
  ⟨fun k ↦ by simpa using h.1 k, (Equiv.sum_comp σ x).trans h.2⟩
theorem comp_perm_right {r s : ℕ} {x : Fin r → ℕ} {y : Fin s → ℕ}
    (h : NatMajorizedBy x y) (σ : Equiv.Perm (Fin s)) : NatMajorizedBy x (y ∘ σ) :=
  ⟨fun k ↦ by simpa using h.1 k, h.2.trans (Equiv.sum_comp σ y).symm⟩
theorem comp_cast_left {r s t : ℕ} {x : Fin r → ℕ} {y : Fin s → ℕ}
    (h : NatMajorizedBy x y) (htr : t = r) : NatMajorizedBy (x ∘ Fin.cast htr) y := by
  subst htr; exact h
theorem comp_cast_right {r s t : ℕ} {x : Fin r → ℕ} {y : Fin s → ℕ}
    (h : NatMajorizedBy x y) (hts : t = s) : NatMajorizedBy x (y ∘ Fin.cast hts) := by
  subst hts; exact h
private lemma decSort_append_zero {r : ℕ} (z : Fin r → ℕ) (m : ℕ) :
    TauCeti.decSort (Fin.append z (0 : Fin m → ℕ)) =
      Fin.append (TauCeti.decSort z) (0 : Fin m → ℕ) := by
  obtain ⟨τ, hτ⟩ := TauCeti.exists_perm_decSort z
  let σ : Equiv.Perm (Fin (r + m)) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr τ.symm (Equiv.refl (Fin m))).trans finSumFinEquiv)
  have hperm : Fin.append z (0 : Fin m → ℕ) =
      Fin.append (TauCeti.decSort z) (0 : Fin m → ℕ) ∘ σ := by
    ext i; induction i using Fin.addCases <;> simp [σ, hτ]
  rw [hperm, TauCeti.decSort_comp_perm]
  refine TauCeti.decSort_eq_self_of_antitone fun i j hij ↦ ?_
  induction i using Fin.addCases <;> induction j using Fin.addCases
  · simp only [Fin.le_def, Fin.val_castAdd] at hij
    simpa using TauCeti.decSort_antitone z (Fin.le_def.mpr hij)
  · simp
  · simp only [Fin.le_def, Fin.val_castAdd, Fin.val_natAdd] at hij; omega
  · simp
theorem append_zero_left {r s : ℕ} {x : Fin r → ℕ} {y : Fin s → ℕ}
    (h : NatMajorizedBy x y) (m : ℕ) : NatMajorizedBy (Fin.append x (0 : Fin m → ℕ)) y :=
  ⟨fun k ↦ by rw [decSort_append_zero, TauCeti.prefixSum_append_zero]; exact h.1 k,
    by simp [Fin.sum_univ_add, h.2]⟩
theorem append_zero_right {r s : ℕ} {x : Fin r → ℕ} {y : Fin s → ℕ}
    (h : NatMajorizedBy x y) (m : ℕ) : NatMajorizedBy x (Fin.append y (0 : Fin m → ℕ)) :=
  ⟨fun k ↦ by rw [decSort_append_zero, TauCeti.prefixSum_append_zero]; exact h.1 k,
    by simp [Fin.sum_univ_add, h.2]⟩
end NatMajorizedBy

/-- A partition (nonincreasing weak composition) of `n` of length `k`, ordered by majorization. -/
structure NatPartition (n k : ℕ) where
  /-- The underlying `k`-tuple of nonincreasing natural parts summing to `n`. -/
  parts : Fin k → ℕ
  antitone : Antitone parts := by grind
  sum_eq : ∑ i, parts i = n := by grind
attribute [ext] NatPartition
instance {n k : ℕ} : CoeFun (NatPartition n k) (fun _ ↦ Fin k → ℕ) := ⟨NatPartition.parts⟩
instance {n k : ℕ} : PartialOrder (NatPartition n k) where
  le x y := NatMajorizedBy x.parts y.parts
  le_refl x := NatMajorizedBy.refl x.parts
  le_trans _ _ _ := NatMajorizedBy.trans
  le_antisymm x y hxy hyx := NatPartition.ext <| TauCeti.eq_of_forall_prefixSum_eq fun m ↦ by
    have h1 := hxy.1 m; have h2 := hyx.1 m
    rw [TauCeti.decSort_eq_self_of_antitone x.antitone,
      TauCeti.decSort_eq_self_of_antitone y.antitone] at h1 h2; exact le_antisymm h1 h2
theorem NatPartition.le_iff {n k : ℕ} {x y : NatPartition n k} :
    x ≤ y ↔ ∀ m : ℕ, TauCeti.prefixSum m x.parts ≤ TauCeti.prefixSum m y.parts := by
  change NatMajorizedBy x.parts y.parts ↔ _
  rw [NatMajorizedBy, TauCeti.decSort_eq_self_of_antitone x.antitone,
    TauCeti.decSort_eq_self_of_antitone y.antitone]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, x.sum_eq.trans y.sum_eq.symm⟩⟩
private theorem exists_antitone_unit_robinHood_between {k : ℕ} {x y : Fin k → ℕ}
    (hx : Antitone x) (hy : Antitone y) (hle : ∀ m, TauCeti.prefixSum m x ≤ TauCeti.prefixSum m y)
    (hsum : ∑ idx, x idx = ∑ idx, y idx) (hne : x ≠ y) :
    ∃ i j : Fin k, i < j ∧ y j + 2 ≤ y i ∧ Antitone (natRobinHood y j i) ∧
      (∀ m, TauCeti.prefixSum m x ≤ TauCeti.prefixSum m (natRobinHood y j i)) ∧
      (∀ m, TauCeti.prefixSum m (natRobinHood y j i) ≤ TauCeti.prefixSum m y) ∧
      natRobinHood y j i ≠ y := by
  set P : Finset (Fin k) := univ.filter fun idx : Fin k ↦ y idx < x idx
  have hP : P.Nonempty := by
    by_contra hPe
    have hge : ∀ idx, x idx ≤ y idx := fun idx ↦ by
      by_contra hlt; exact hPe ⟨idx, by simp [P, not_le.mp hlt]⟩
    obtain ⟨idx₀, hidx₀⟩ := Function.ne_iff.mp hne
    have := sum_lt_sum (fun m _ ↦ hge m) ⟨idx₀, mem_univ _, lt_of_le_of_ne (hge idx₀) hidx₀⟩; omega
  set j := P.min' hP; have hj : y j < x j := (mem_filter.mp (P.min'_mem hP)).2
  have hbefore : ∀ idx : Fin k, idx < j → x idx ≤ y idx := fun idx hidx ↦ by
    by_contra hlt; exact not_le.mpr hidx (P.min'_le idx (by simp [P, not_le.mp hlt]))
  set Q : Finset (Fin k) := univ.filter fun idx : Fin k ↦ idx < j ∧ x idx < y idx
  have hQ : Q.Nonempty := by
    by_contra hQe
    have heq : ∀ idx : Fin k, idx < j → y idx = x idx := fun idx hidx ↦
      le_antisymm (by by_contra hlt; exact hQe ⟨idx, by simp [Q, hidx, not_le.mp hlt]⟩)
        (hbefore idx hidx)
    have hj1 := hle (j.val + 1)
    rw [TauCeti.prefixSum_succ j.isLt, TauCeti.prefixSum_succ j.isLt,
      TauCeti.prefixSum_congr fun idx hidx ↦ (heq idx (Fin.lt_def.mpr hidx)).symm] at hj1
    simp only [Fin.eta] at hj1; omega
  set i := Q.max' hQ; have hi_mem : i < j ∧ x i < y i := (mem_filter.mp (Q.max'_mem hQ)).2
  have hij : i < j := hi_mem.1; have hi : x i < y i := hi_mem.2
  have hmid : ∀ idx : Fin k, i < idx → idx < j → y idx = x idx := fun idx hi_idx hidx_j ↦
    le_antisymm (by
        by_contra hlt; exact not_le.mpr hi_idx (Q.le_max' idx (by simp [Q, hidx_j, not_le.mp hlt])))
      (hbefore idx hidx_j)
  have hxj_le_xi : x j ≤ x i := hx hij.le; have hgap : y j + 2 ≤ y i := by omega
  have hji_ne : j ≠ i := hij.ne'
  refine ⟨i, j, hij, hgap, ?_, fun m ↦ ?_, fun m ↦ ?_, fun heq ↦ ?_⟩
  · intro a b hab; rcases hab.eq_or_lt with rfl | hab_lt
    · exact le_rfl
    · by_cases haj : a = j
      · subst a
        rw [natRobinHood_apply_left, natRobinHood_apply_of_ne y hab_lt.ne' (hij.trans hab_lt).ne']
        have := hy hab; omega
      · by_cases hai : a = i
        · subst a; by_cases hbj : b = j
          · subst b; rw [natRobinHood_apply_right y hji_ne, natRobinHood_apply_left]; omega
          · rw [natRobinHood_apply_right y hji_ne, natRobinHood_apply_of_ne y hbj hab_lt.ne']
            rcases lt_or_gt_of_ne hbj with hbj' | hjb
            · have := hmid b hab_lt hbj'; have := hx hab; omega
            · have := hy hjb.le; omega
        · rw [natRobinHood_apply_of_ne y haj hai]; by_cases hbj : b = j
          · subst b; rw [natRobinHood_apply_left]; rcases lt_or_gt_of_ne hai with hai' | hia
            · have := hy hai'.le; omega
            · have := hmid a hia hab_lt; have := hx hab; omega
          · by_cases hbi : b = i
            · subst b; rw [natRobinHood_apply_right y hji_ne]; have := hy hab; omega
            · rw [natRobinHood_apply_of_ne y hbj hbi]; exact hy hab
  · have hps := prefixSum_natRobinHood_add y hji_ne (by omega) m
    have hij_val : i.val < j.val := Fin.lt_def.mp hij
    by_cases hjm : j.val < m
    · simp only [hij_val.trans hjm, hjm, ↓reduceIte] at hps; have := hle m; omega
    · by_cases him : i.val < m
      · simp only [him, hjm, ↓reduceIte, add_zero] at hps
        have hi_in : i ∈ univ.filter (fun idx : Fin k ↦ idx.val < m) := by simp [him]
        have hgap_ps : TauCeti.prefixSum m x + 1 ≤ TauCeti.prefixSum m y := by
          rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def, ← add_sum_erase _ _ hi_in]
          conv_rhs => rw [← add_sum_erase _ _ hi_in]
          have hrest := sum_le_sum (s := (univ.filter fun idx : Fin k ↦ idx.val < m).erase i)
            fun idx hidx ↦ hbefore idx (Fin.lt_def.mpr (by
              have := (mem_filter.mp (mem_erase.mp hidx).2).2; omega))
          omega
        omega
      · simp only [him, hjm, ↓reduceIte, add_zero] at hps; have := hle m; omega
  · have hps := prefixSum_natRobinHood_add y hji_ne (by omega) m
    have := Fin.lt_def.mp hij; split_ifs at hps <;> omega
  · have := congr_fun heq j; rw [natRobinHood_apply_left] at this; omega

/-- **Hardy–Littlewood–Pólya covering lemma:** if `x ⋖ y` in `NatPartition n k`, then `x` arises
from `y` by a single unit transfer from some `i` to some `j > i`. -/
theorem NatPartition.exists_unit_transfer_of_covBy {n k : ℕ} {x y : NatPartition n k}
    (hcov : CovBy x y) :
    ∃ i j : Fin k, i < j ∧ 1 ≤ y.parts i ∧ x.parts i = y.parts i - 1 ∧
      x.parts j = y.parts j + 1 ∧ ∀ idx : Fin k, idx ≠ i → idx ≠ j → x.parts idx = y.parts idx := by
  have hne : x.parts ≠ y.parts := fun h ↦ hcov.ne (NatPartition.ext h)
  obtain ⟨i, j, hij, hgap, hanti, hle_x, hle_y, hne_y⟩ := exists_antitone_unit_robinHood_between
    x.antitone y.antitone (NatPartition.le_iff.mp hcov.le) (x.sum_eq.trans y.sum_eq.symm) hne
  let τ : NatPartition n k := ⟨natRobinHood y.parts j i, hanti,
    (sum_natRobinHood y.parts hij.ne' (by omega)).trans y.sum_eq⟩
  have hxτ : x ≤ τ := NatPartition.le_iff.mpr hle_x
  have hτy : τ < y := lt_of_le_of_ne (NatPartition.le_iff.mpr hle_y)
    (fun h ↦ hne_y (congrArg NatPartition.parts h))
  have hparts : x.parts = natRobinHood y.parts j i :=
    congrArg NatPartition.parts (hxτ.eq_or_lt.resolve_right fun hlt ↦ hcov.2 hlt hτy)
  exact ⟨i, j, hij, by omega, by rw [hparts, natRobinHood_apply_right y.parts hij.ne'],
    by rw [hparts, natRobinHood_apply_left],
    fun idx h1 h2 ↦ by rw [hparts, natRobinHood_apply_of_ne y.parts h2 h1]⟩

private lemma antitone_prod_factorial_le_aux :
    ∀ s : ℕ, ∀ {k : ℕ} {x y : Fin k → ℕ}, ∑ idx, (y idx) ^ 2 = s → Antitone x → Antitone y →
      (∀ m, TauCeti.prefixSum m x ≤ TauCeti.prefixSum m y) →
      ∑ idx, x idx = ∑ idx, y idx → ∏ idx, (x idx)! ≤ ∏ idx, (y idx)! := by
  intro s; induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro k x y hs hx hy hle hsum; rcases eq_or_ne x y with rfl | hne
    · exact le_rfl
    · obtain ⟨i, j, hij, hgap, hanti, hle', _, _⟩ :=
        exists_antitone_unit_robinHood_between hx hy hle hsum hne
      exact (ih _ (hs ▸ sum_sq_natRobinHood_lt y hgap) rfl hx hanti hle'
        (hsum.trans (sum_natRobinHood y hij.ne' (by omega)).symm)).trans
        (prod_factorial_natRobinHood_le y hgap)

/-- **Factorial product inequality under majorization:** `NatMajorizedBy x y` implies
`∏ i, (x i)! ≤ ∏ j, (y j)!`. -/
theorem NatMajorizedBy.prod_factorial_le {r s : ℕ} {x : Fin r → ℕ} {y : Fin s → ℕ}
    (hxy : NatMajorizedBy x y) : ∏ i, (x i)! ≤ ∏ j, (y j)! := by
  set xPad : Fin (r + s) → ℕ := Fin.append x (0 : Fin s → ℕ)
  set yPad : Fin (r + s) → ℕ := (Fin.append y (0 : Fin r → ℕ)) ∘ Fin.cast (Nat.add_comm r s)
  have hpad : NatMajorizedBy xPad yPad :=
    ((hxy.append_zero_left s).append_zero_right r).comp_cast_right (Nat.add_comm r s)
  have hx_prod : ∏ i, (xPad i)! = ∏ i, (x i)! := by simp [xPad, Fin.prod_univ_add]
  have hy_prod : ∏ j, (yPad j)! = ∏ j, (y j)! :=
    (Equiv.prod_comp (Fin.castOrderIso (Nat.add_comm r s)).toEquiv
      (fun t ↦ (Fin.append y (0 : Fin r → ℕ) t)!)).trans (by simp [Fin.prod_univ_add])
  rw [← hx_prod, ← hy_prod, ← prod_comp_decSort xPad Nat.factorial,
    ← prod_comp_decSort yPad Nat.factorial]
  exact antitone_prod_factorial_le_aux _ rfl (TauCeti.decSort_antitone xPad)
    (TauCeti.decSort_antitone yPad) hpad.1
    ((TauCeti.sum_decSort xPad).trans (hpad.2.trans (TauCeti.sum_decSort yPad).symm))

/-- For any `a, b ∈ ℕ` with `a + b = m`, `(m / 2)! * ((m + 1) / 2)! ≤ a! * b!`. -/
theorem factorial_div_two_mul_ceil_le {a b m : ℕ} (hab : a + b = m) :
    (m / 2)! * ((m + 1) / 2)! ≤ a ! * b ! := by
  have hmaj : NatMajorizedBy ![m / 2, (m + 1) / 2] ![a, b] := by
    have h2 (u v : ℕ) : (fun i : Fin 2 ↦ ((![u, v] i : ℕ) : ℝ)) = ![(u : ℝ), (v : ℝ)] := by
      ext i; fin_cases i <;> rfl
    rw [natMajorizedBy_iff_majorizedBy_real, h2, h2, TauCeti.majorizedBy_fin2_iff]
    exact ⟨by exact_mod_cast (show min a b ≤ min (m / 2) ((m + 1) / 2) by omega),
      by exact_mod_cast (show m / 2 + (m + 1) / 2 = m by omega).trans hab.symm⟩
  simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
    hmaj.prod_factorial_le

/-- **Karamata's inequality (both directions) on `Fin n → ℝ`.** -/
theorem majorizedBy_iff_forall_convexOn_sum_le {n : ℕ} {x y : Fin n → ℝ} :
    TauCeti.MajorizedBy y x ↔
      ∀ f : ℝ → ℝ, ConvexOn ℝ Set.univ f → ∑ i, f (y i) ≤ ∑ i, f (x i) := by
  refine ⟨fun hyx f hf ↦ hyx.sum_comp_le_of_convexOn hf fun _ ↦ Set.mem_univ _, fun h ↦ ?_⟩
  have hsum : ∑ i, y i = ∑ i, x i := le_antisymm (h id (convexOn_id convex_univ)) <| by
    simpa only [sum_neg_distrib, neg_le_neg_iff] using h (fun t ↦ -t) (concaveOn_id convex_univ).neg
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, TauCeti.weaklySubmajorizedBy_def]
  refine ⟨fun k ↦ ?_, hsum⟩
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  · rcases le_or_gt n k with hnk | hkn
    · simp [TauCeti.prefixSum_of_le hnk, hsum]
    · set c := TauCeti.decSort x ⟨k, hkn⟩; set f : ℝ → ℝ := fun t ↦ max (t - c) 0
      have hf : ConvexOn ℝ Set.univ f :=
        ((convexOn_id convex_univ).sub (concaveOn_const c convex_univ)).sup
          (convexOn_const 0 convex_univ)
      have hcard := card_filter_val_lt hkn.le
      have hfx : ∑ i, f (x i) = TauCeti.prefixSum k (TauCeti.decSort x) - k * c := by
        rw [← sum_comp_decSort x f,
          ← sum_filter_add_sum_filter_not univ (fun i : Fin n ↦ i.val < k)]
        have hc : ∑ i : Fin n with i.val < k, f (TauCeti.decSort x i) =
            ∑ i : Fin n with i.val < k, (TauCeti.decSort x i - c) :=
          sum_congr rfl fun i hi ↦ max_eq_left <| sub_nonneg.mpr <|
            TauCeti.decSort_antitone x (Fin.le_def.mpr (mem_filter.mp hi).2.le)
        have h2 : ∑ i : Fin n with ¬ i.val < k, f (TauCeti.decSort x i) = 0 :=
          sum_eq_zero fun i hi ↦ max_eq_right <| sub_nonpos.mpr <|
            TauCeti.decSort_antitone x (Fin.le_def.mpr (not_lt.mp (mem_filter.mp hi).2))
        rw [hc, h2, add_zero, sum_sub_distrib, TauCeti.prefixSum_def, sum_const, hcard,
          nsmul_eq_mul]
      have hfy : TauCeti.prefixSum k (TauCeti.decSort y) - k * c ≤ ∑ i, f (y i) := by
        rw [← sum_comp_decSort y f,
          ← sum_filter_add_sum_filter_not univ (fun i : Fin n ↦ i.val < k)]
        have h1 : TauCeti.prefixSum k (TauCeti.decSort y) - k * c ≤
            ∑ i : Fin n with i.val < k, f (TauCeti.decSort y i) := by
          simpa [sum_sub_distrib, TauCeti.prefixSum_def, sum_const, hcard, nsmul_eq_mul] using
            (sum_le_sum fun i (_ : i ∈ univ.filter fun i : Fin n ↦ i.val < k) ↦
              le_max_left (TauCeti.decSort y i - c) 0)
        linarith [sum_nonneg fun i (_ : i ∈ univ.filter fun i : Fin n ↦ ¬ i.val < k) ↦
          le_max_right (TauCeti.decSort y i - c) 0]
      linarith [h f hf]

/-- **Karamata's inequality on natural tuples / partitions.** -/
theorem natMajorizedBy_iff_forall_convexOn_sum_le {n : ℕ} {x y : Fin n → ℕ} :
    NatMajorizedBy y x ↔
      ∀ f : ℝ → ℝ, ConvexOn ℝ Set.univ f → ∑ i, f (y i : ℝ) ≤ ∑ i, f (x i : ℝ) :=
  natMajorizedBy_iff_majorizedBy_real.trans majorizedBy_iff_forall_convexOn_sum_le

/-! ### 3. Karamata sums `G_f(n, p)`, sorted nearly equal partitions, and two-part ratios -/

/-- The Karamata sum `G_f(n, p) = ∑_{i=1}^p f(ρ(n, p)_i)` evaluated on `nearlyEqualPart n p`. -/
def karamataSumG (f : ℝ → ℝ) (n p : ℕ) : ℝ := ∑ i : Fin p, f (nearlyEqualPart n p i)
theorem karamataSumG_def (f : ℝ → ℝ) (n p : ℕ) :
    karamataSumG f n p = ∑ i : Fin p, f (nearlyEqualPart n p i) := rfl
private lemma nearlyEqualPart_succ {p : ℕ} (hp : 0 < p) (n : ℕ) :
    nearlyEqualPart (n + 1) p =
      Function.update (nearlyEqualPart n p) ⟨n % p, Nat.mod_lt n hp⟩ (n / p + 1) := by
  let idx : Fin p := ⟨n % p, Nat.mod_lt n hp⟩
  change nearlyEqualPart (n + 1) p = Function.update (nearlyEqualPart n p) idx (n / p + 1)
  have hr_lt : n % p < p := Nat.mod_lt n hp
  have hdiv : p * (n / p) + n % p = n := Nat.div_add_mod n p
  ext i; rcases Nat.lt_or_eq_of_le (show n % p + 1 ≤ p by omega) with hr1 | hr1
  · have hq1 : (n + 1) / p = n / p := by
      rw [show n + 1 = p * (n / p) + (n % p + 1) by omega, Nat.mul_add_div hp,
        Nat.div_eq_zero_iff.mpr (Or.inr hr1), add_zero]
    have hr1_eq : (n + 1) % p = n % p + 1 := by
      have hdiv1 := Nat.div_add_mod (n + 1) p; rw [hq1] at hdiv1; omega
    by_cases hir : i = idx
    · subst hir; simp [nearlyEqualPart_apply, idx, hq1, hr1_eq]
    · rw [Function.update_of_ne hir]; have : i.val ≠ n % p := fun h ↦ hir (Fin.ext h)
      simp only [nearlyEqualPart_apply, hq1, hr1_eq]; split_ifs <;> omega
  · have hn1 : n + 1 = p * (n / p + 1) := by
      calc n + 1 = p * (n / p) + (n % p + 1) := by omega
      _ = p * (n / p + 1) := by rw [hr1]; ring
    have hq1 : (n + 1) / p = n / p + 1 := by rw [hn1, Nat.mul_div_right _ hp]
    have hr1_eq : (n + 1) % p = 0 := by rw [hn1, Nat.mul_mod_right]
    by_cases hir : i = idx
    · subst hir; simp [nearlyEqualPart_apply, idx, hq1, hr1_eq]
    · rw [Function.update_of_ne hir]
      have hlt_r : i.val < n % p := by
        have := i.isLt; have : i.val ≠ n % p := fun h ↦ hir (Fin.ext h); omega
      simp [nearlyEqualPart_apply, hq1, hr1_eq, hlt_r]

/-- First difference of `G_f(n, p)` with respect to `n` (`0 < p`). -/
theorem karamataSumG_succ_sub {p : ℕ} (hp : 0 < p) (f : ℝ → ℝ) (n : ℕ) :
    karamataSumG f (n + 1) p - karamataSumG f n p =
      f (((n / p : ℕ) : ℝ) + 1) - f ((n / p : ℕ) : ℝ) := by
  set idx : Fin p := ⟨n % p, Nat.mod_lt n hp⟩
  rw [karamataSumG_def, karamataSumG_def, nearlyEqualPart_succ hp n,
    ← add_sum_erase univ _ (mem_univ idx), ← add_sum_erase univ _ (mem_univ idx)]
  have hrest : ∑ i ∈ univ.erase idx, f (Function.update (nearlyEqualPart n p) idx (n / p + 1) i) =
      ∑ i ∈ univ.erase idx, f (nearlyEqualPart n p i) :=
    sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (mem_erase.mp hi).1]
  have hidx : nearlyEqualPart n p idx = n / p := by simp [nearlyEqualPart_apply, idx]
  rw [Function.update_self, hrest, hidx, Nat.cast_add_one]; ring
private lemma convexOn_univ_unit_diff_mono {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {a b : ℝ} (hab : a ≤ b) : f (a + 1) - f a ≤ f (b + 1) - f b := by
  rcases hab.eq_or_lt with rfl | hlt; · exact le_rfl
  have h1 := hf.secant_mono_aux1 (y := a + 1) (Set.mem_univ a) (Set.mem_univ (b + 1))
    (by linarith) (by linarith)
  have h2 := hf.secant_mono_aux1 (y := b) (Set.mem_univ a) (Set.mem_univ (b + 1)) hlt (by linarith)
  nlinarith

/-- Second-difference inequality for `G_f(n, p)` for `0 < p` and convex `f : ℝ → ℝ`. -/
theorem karamataSumG_succ_sub_ge {p : ℕ} (hp : 0 < p) {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (n : ℕ) : karamataSumG f (n + 1) (p + 1) - karamataSumG f n (p + 1) ≤
      karamataSumG f (n + 1) p - karamataSumG f n p := by
  rw [karamataSumG_succ_sub (Nat.succ_pos p), karamataSumG_succ_sub hp]
  exact convexOn_univ_unit_diff_mono hf (by exact_mod_cast Nat.div_le_div_left (Nat.le_succ p) hp)
private lemma karamataSumG_sub_mono {s k m : ℕ} (hs : 0 < s) (hkm : k ≤ m) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) :
    karamataSumG f k s - karamataSumG f k (s + 1) ≤
      karamataSumG f m s - karamataSumG f m (s + 1) := by
  induction hkm with
  | refl => exact le_rfl
  | @step l _ ih => linarith [karamataSumG_succ_sub_ge hs hf l]

/-- Concatenates two finite tuples and sorts their combined entries into nonincreasing order. -/
def sortAppend {r s : ℕ} {α : Type*} [LinearOrder α] (u : Fin r → α) (v : Fin s → α) :
    Fin (r + s) → α := TauCeti.decSort (Fin.append u v)
theorem sortAppend_def {r s : ℕ} {α : Type*} [LinearOrder α] (u : Fin r → α) (v : Fin s → α) :
    sortAppend u v = TauCeti.decSort (Fin.append u v) := rfl
theorem sortAppend_antitone {r s : ℕ} {α : Type*} [LinearOrder α] (u : Fin r → α) (v : Fin s → α) :
    Antitone (sortAppend u v) := TauCeti.decSort_antitone (Fin.append u v)
private lemma sortAppend_comm_natMajorizedBy {r s : ℕ} (u : Fin r → ℕ) (v : Fin s → ℕ) :
    NatMajorizedBy (sortAppend u v) (sortAppend v u) := by
  let e : Fin (r + s) ≃ Fin (s + r) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin r) (Fin s)).trans finSumFinEquiv)
  let σ : Equiv.Perm (Fin (s + r)) := (Fin.castOrderIso (Nat.add_comm s r)).toEquiv.trans e
  have hperm : Fin.append u v ∘ Fin.cast (Nat.add_comm s r) = Fin.append v u ∘ σ := by
    ext idx; have he (j : Fin (r + s)) : Fin.append u v j = Fin.append v u (e j) := by
      induction j using Fin.addCases <;> simp [e]
    simp [σ, he]
  have h1 : NatMajorizedBy (Fin.append u v ∘ Fin.cast (Nat.add_comm s r)) (Fin.append v u) := by
    simpa only [hperm] using (NatMajorizedBy.refl (Fin.append v u)).comp_perm_left σ
  have h2 : NatMajorizedBy (Fin.append u v) (Fin.append v u) := by
    have h := h1.comp_cast_left (Nat.add_comm r s)
    rwa [show (Fin.append u v ∘ Fin.cast (Nat.add_comm s r)) ∘ Fin.cast (Nat.add_comm r s) =
      Fin.append u v by ext; simp] at h
  rw [sortAppend_def, sortAppend_def, TauCeti.decSort_eq_comp_sortDesc,
    TauCeti.decSort_eq_comp_sortDesc]
  exact (h2.comp_perm_left _).comp_perm_right _

/-- **Majorization of sorted pairs of nearly equal partitions (`0 < s`, `k ≤ m`).** -/
theorem nearlyEqualPart_sort_majorizedBy {s k m : ℕ} (hs : 0 < s) (hkm : k ≤ m) :
    NatMajorizedBy (sortAppend (nearlyEqualPart m (s + 1)) (nearlyEqualPart k s))
      (sortAppend (nearlyEqualPart m s) (nearlyEqualPart k (s + 1))) := by
  refine (sortAppend_comm_natMajorizedBy _ _).trans ?_
  rw [natMajorizedBy_iff_forall_convexOn_sum_le]; intro f hf
  have hsum_sort {a b : ℕ} (u : Fin a → ℕ) (v : Fin b → ℕ) :
      ∑ i, f ((sortAppend u v i : ℕ) : ℝ) = (∑ i, f (u i : ℝ)) + ∑ j, f (v j : ℝ) := by
    rw [sortAppend_def, sum_comp_decSort (Fin.append u v) (fun t : ℕ ↦ f (t : ℝ))]
    simp [Fin.sum_univ_add]
  rw [hsum_sort, hsum_sort]
  linarith [karamataSumG_sub_mono hs hkm hf, karamataSumG_def f k s,
    karamataSumG_def f m (s + 1), karamataSumG_def f m s, karamataSumG_def f k (s + 1)]
/-- **Multi-part factorial product inequality for nearly equal partitions (`0 < s`, `k ≤ m`).** -/
theorem nearlyEqualPart_prod_factorial_le {s k m : ℕ} (hs : 0 < s) (hkm : k ≤ m) :
    (∏ i, (nearlyEqualPart k s i)!) * (∏ j, (nearlyEqualPart m (s + 1) j)!) ≤
      (∏ i, (nearlyEqualPart m s i)!) * (∏ j, (nearlyEqualPart k (s + 1) j)!) := by
  have hprod := (nearlyEqualPart_sort_majorizedBy hs hkm).prod_factorial_le
  have hsort_prod {a b : ℕ} (u : Fin a → ℕ) (v : Fin b → ℕ) :
      ∏ idx, (sortAppend u v idx)! = (∏ i, (u i)!) * (∏ j, (v j)!) := by
    rw [sortAppend_def, prod_comp_decSort (Fin.append u v) Nat.factorial]; simp [Fin.prod_univ_add]
  rw [hsort_prod, hsort_prod] at hprod; linarith
/-- Ratio form of `nearlyEqualPart_prod_factorial_le` over `ℝ`. -/
theorem nearlyEqualPart_prod_factorial_div_le {s k m : ℕ} (hs : 0 < s) (hkm : k ≤ m) :
    ((∏ j, (nearlyEqualPart m (s + 1) j)! : ℕ) : ℝ) /
      ((∏ j, (nearlyEqualPart k (s + 1) j)! : ℕ) : ℝ) ≤
      ((∏ i, (nearlyEqualPart m s i)! : ℕ) : ℝ) / ((∏ i, (nearlyEqualPart k s i)! : ℕ) : ℝ) :=
  real_div_le_div_of_nat_mul_le (prod_pos fun _ _ ↦ Nat.factorial_pos _)
    (prod_pos fun _ _ ↦ Nat.factorial_pos _) (nearlyEqualPart_prod_factorial_le hs hkm)
/-- General weak-composition form of the multi-part factorial inequality for nearly equal parts. -/
theorem nearlyEqual_prod_factorial_le {s k m : ℕ} (hs : 0 < s) (hkm : k ≤ m)
    {ks : Fin s → ℕ} {ks' : Fin (s + 1) → ℕ} {ms : Fin s → ℕ} {ms' : Fin (s + 1) → ℕ}
    (hks_sum : ∑ i, ks i = k) (hks'_sum : ∑ j, ks' j = k) (hms_sum : ∑ i, ms i = m)
    (hms'_sum : ∑ j, ms' j = m) (hks : IsNearlyEqual ks) (hks' : IsNearlyEqual ks')
    (hms : IsNearlyEqual ms) (hms' : IsNearlyEqual ms') :
    (∏ i, (ks i)!) * (∏ j, (ms' j)!) ≤ (∏ i, (ms i)!) * (∏ j, (ks' j)!) := by
  rw [prod_factorial_eq_nearlyEqualPart_of_isNearlyEqual hs hks_sum hks,
    prod_factorial_eq_nearlyEqualPart_of_isNearlyEqual (Nat.succ_pos s) hms'_sum hms',
    prod_factorial_eq_nearlyEqualPart_of_isNearlyEqual hs hms_sum hms,
    prod_factorial_eq_nearlyEqualPart_of_isNearlyEqual (Nat.succ_pos s) hks'_sum hks']
  exact nearlyEqualPart_prod_factorial_le hs hkm
/-- For `k ≤ m`, `(m / 2)! * ((m + 1) / 2)! * k! ≤ m! * ((k / 2)! * ((k + 1) / 2)!)`. -/
theorem factorial_halves_mul_le {k m : ℕ} (hkm : k ≤ m) :
    (m / 2)! * ((m + 1) / 2)! * k ! ≤ m ! * ((k / 2)! * ((k + 1) / 2)!) := by
  have h1 := nearlyEqualPart_prod_factorial_le Nat.one_pos hkm
  have hp1 (n : ℕ) : ∏ i, (nearlyEqualPart n 1 i)! = n ! := by
    simp [nearlyEqualPart_apply, Nat.mod_one]
  have hp2 (n : ℕ) : ∏ j, (nearlyEqualPart n 2 j)! = (n / 2)! * ((n + 1) / 2)! := by
    rw [Fin.prod_univ_two]
    have h0 : nearlyEqualPart n 2 0 = (n + 1) / 2 := by
      simp only [nearlyEqualPart_apply, Fin.val_zero]; split_ifs <;> omega
    have h1' : nearlyEqualPart n 2 1 = n / 2 := by
      simp only [nearlyEqualPart_apply, Fin.val_one]; split_ifs <;> omega
    rw [h0, h1', mul_comm]
  rw [hp1, hp1, hp2, hp2] at h1; linarith
/-- Ratio form of `factorial_halves_mul_le`: `(⌊m/2⌋! * ⌈m/2⌉!) / (⌊k/2⌋! * ⌈k/2⌉!) ≤ m! / k!`. -/
theorem factorial_halves_div_le {k m : ℕ} (hkm : k ≤ m) :
    (((m / 2)! * ((m + 1) / 2)! : ℕ) : ℝ) / (((k / 2)! * ((k + 1) / 2)! : ℕ) : ℝ) ≤
      (m ! : ℝ) / (k ! : ℝ) :=
  real_div_le_div_of_nat_mul_le (by positivity) (Nat.factorial_pos k)
    (by linarith [factorial_halves_mul_le hkm])
/-- Strengthened two-part factorial inequality for `1 ≤ k` and `k ≤ m`. -/
theorem factorial_halves_mul_pred_le {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    (m / 2)! * ((m + 1) / 2)! * (k - 1)! ≤ (m - 1)! * ((k / 2)! * ((k + 1) / 2)!) := by
  induction hkm with
  | refl => linarith
  | @step l hkl ih =>
    simp only [Nat.succ_eq_add_one]; have hl1 : 1 ≤ l := hk.trans hkl
    have hfac_l : l * (l - 1)! = l ! := by
      obtain ⟨u, rfl⟩ : ∃ u, l = u + 1 := ⟨l - 1, by omega⟩; simp [Nat.factorial_succ]
    rw [Nat.add_sub_cancel, show (l + 1 + 1) / 2 = l / 2 + 1 by omega, Nat.factorial_succ (l / 2)]
    calc ((l + 1) / 2)! * ((l / 2 + 1) * (l / 2)!) * (k - 1)!
          = (l / 2 + 1) * ((l / 2)! * ((l + 1) / 2)! * (k - 1)!) := by ring
      _ ≤ l * ((l / 2)! * ((l + 1) / 2)! * (k - 1)!) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ l * ((l - 1)! * ((k / 2)! * ((k + 1) / 2)!)) := Nat.mul_le_mul_left _ ih
      _ = l ! * ((k / 2)! * ((k + 1) / 2)!) := by rw [← mul_assoc, hfac_l]
/-- Ratio form of `factorial_halves_mul_pred_le` over `ℝ`. -/
theorem factorial_halves_div_pred_le {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    (((m / 2)! * ((m + 1) / 2)! : ℕ) : ℝ) / (((k / 2)! * ((k + 1) / 2)! : ℕ) : ℝ) ≤
      ((m - 1)! : ℝ) / ((k - 1)! : ℝ) :=
  real_div_le_div_of_nat_mul_le (by positivity) (Nat.factorial_pos _)
    (by linarith [factorial_halves_mul_pred_le hk hkm])

/-! ### 4. Residue-class subintervals `[c, d]_r^s` and modulo-`s` multinomial / factorial bounds -/

/-- Subset `[c, d]_r^s = {x ∈ [c, d] : x ≡ r (mod s)}` of `[c, d]` congruent to `r` mod `s`. -/
def residueInterval (c d r s : ℕ) : Finset ℕ := (Finset.Icc c d).filter fun x ↦ x % s = r % s
theorem residueInterval_def (c d r s : ℕ) :
    residueInterval c d r s = (Finset.Icc c d).filter fun x ↦ x % s = r % s := rfl
@[simp, grind =] theorem mem_residueInterval {c d r s x : ℕ} :
    x ∈ residueInterval c d r s ↔ c ≤ x ∧ x ≤ d ∧ x % s = r % s := by
  simp [residueInterval, and_assoc]
private lemma card_filter_Ico_mod_le_one {a m r s : ℕ} (hms : m ≤ s) :
    #((Finset.Ico a (a + m)).filter fun x ↦ x % s = r % s) ≤ 1 := by
  refine card_le_one.mpr fun x hx y hy ↦ ?_; wlog hxy : x ≤ y generalizing x y
  · exact (this y hy x hx (le_of_not_ge hxy)).symm
  simp only [mem_filter, mem_Ico] at hx hy
  have hmod : x % s = y % s := hx.2.trans hy.2.symm
  have h1 := Nat.div_add_mod x s; have h2 := Nat.div_add_mod y s
  have hdvd : s ∣ y - x := ⟨y / s - x / s, by
    have := Nat.div_le_div_right (c := s) hxy; rw [Nat.mul_sub_left_distrib]; omega⟩
  rcases Nat.eq_zero_or_pos (y - x) with h0 | hpos
  · omega
  · have := Nat.le_of_dvd hpos hdvd; omega
private lemma sum_card_filter_mod {s : ℕ} (hs : 0 < s) (S : Finset ℕ) :
    ∑ r : Fin s, #(S.filter fun x ↦ x % s = r.val % s) = S.card := by
  have hmod (r : Fin s) : r.val % s = r.val := Nat.mod_eq_of_lt r.isLt
  simp_rw [hmod]; let modMap : ℕ → Fin s := fun x ↦ ⟨x % s, Nat.mod_lt x hs⟩
  have hcongr (r : Fin s) : (S.filter fun x ↦ x % s = r.val) = S.filter fun x ↦ modMap x = r := by
    ext x; simp [modMap, Fin.ext_iff]
  simp_rw [hcongr]
  have hsub : ∑ r ∈ S.image modMap, #(S.filter fun x ↦ modMap x = r) =
      ∑ r : Fin s, #(S.filter fun x ↦ modMap x = r) :=
    sum_subset (subset_univ _) fun r _ hr ↦ card_eq_zero.mpr <|
      filter_eq_empty_iff.mpr fun x hx hEq ↦ hr (mem_image.mpr ⟨x, hx, hEq⟩)
  exact hsub.symm.trans (card_eq_sum_card_image modMap S).symm

/-- For `0 < s`, the residue classes `[c, d]_0^s, ..., [c, d]_{s-1}^s` partition `[c, d]`. -/
theorem sum_card_residueInterval {s : ℕ} (hs : 0 < s) (c d : ℕ) :
    ∑ r : Fin s, (residueInterval c d r.val s).card = (Finset.Icc c d).card :=
  sum_card_filter_mod hs (Finset.Icc c d)

private lemma card_filter_Ico_add_period {a r s : ℕ} (hs : 0 < s) :
    #((Finset.Ico a (a + s)).filter fun x ↦ x % s = r % s) = 1 := by
  set rFin : Fin s := ⟨r % s, Nat.mod_lt r hs⟩
  rw [← show rFin.val % s = r % s from Nat.mod_eq_of_lt rFin.isLt]; by_contra hne
  have hle1 := card_filter_Ico_mod_le_one (a := a) (r := rFin.val) (le_rfl : s ≤ s)
  have h0 : #((Finset.Ico a (a + s)).filter fun x ↦ x % s = rFin.val % s) = 0 := by omega
  have hsum := sum_card_filter_mod hs (Finset.Ico a (a + s))
  rw [Nat.card_Ico, Nat.add_sub_cancel_left, ← add_sum_erase univ _ (mem_univ rFin), h0,
    zero_add] at hsum
  have hrest : ∑ j ∈ univ.erase rFin,
      #((Finset.Ico a (a + s)).filter fun x ↦ x % s = j.val % s) ≤ (univ.erase rFin).card := by
    simpa using sum_le_card_nsmul (univ.erase rFin) _ 1 fun j _ ↦
      card_filter_Ico_mod_le_one (le_rfl : s ≤ s)
  have herase : (univ.erase rFin).card = s - 1 := by simp [card_erase_of_mem]
  omega
private lemma card_filter_Ico_mod_bounds :
    ∀ L : ℕ, ∀ {c r s : ℕ}, 0 < s →
      L / s ≤ #((Finset.Ico c (c + L)).filter fun x ↦ x % s = r % s) ∧
        #((Finset.Ico c (c + L)).filter fun x ↦ x % s = r % s) ≤ L / s + 1 := by
  intro L; induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro c r s hs; rcases lt_or_ge L s with hlt | hge
    · rw [Nat.div_eq_zero_iff.mpr (Or.inr hlt)]
      exact ⟨Nat.zero_le _, card_filter_Ico_mod_le_one hlt.le⟩
    · have hsplit : Finset.Ico c (c + L) =
          Finset.Ico c (c + s) ∪ Finset.Ico (c + s) (c + s + (L - s)) := by
        rw [show c + L = c + s + (L - s) by omega]
        exact (Ico_union_Ico_eq_Ico (Nat.le_add_right c s)
          (Nat.le_add_right (c + s) (L - s))).symm
      have hdisj := Ico_disjoint_Ico_consecutive c (c + s) (c + s + (L - s))
      have hdiv : L / s = (L - s) / s + 1 := by
        conv_lhs => rw [show L = L - s + s by omega]
        exact Nat.add_div_right _ hs
      obtain ⟨hlo, hhi⟩ := ih (L - s) (by omega) (c := c + s) (r := r) hs
      rw [hsplit, filter_union, card_union_of_disjoint (disjoint_filter_filter hdisj),
        card_filter_Ico_add_period hs, hdiv]; omega

/-- Exact quotient-remainder bounds on `|[c, d]_r^s|` when `0 < s` and `c ≤ d`. -/
theorem card_residueInterval_bounds {c d r s : ℕ} (hs : 0 < s) (hcd : c ≤ d) :
    (d + 1 - c) / s ≤ (residueInterval c d r s).card ∧
      (residueInterval c d r s).card ≤ (d + 1 - c) / s + 1 := by
  have hIcc : Finset.Icc c d = Finset.Ico c (c + (d + 1 - c)) := by ext x; simp; omega
  rw [residueInterval_def, hIcc]; exact card_filter_Ico_mod_bounds (d + 1 - c) hs

/-- The cardinalities of `[c, d]_0^s, ..., [c, d]_{s-1}^s` differ by at most `1`. -/
theorem card_residueInterval_nearlyEqual {s : ℕ} (hs : 0 < s) (c d : ℕ) :
    IsNearlyEqual (fun r : Fin s ↦ (residueInterval c d r.val s).card) := by
  rw [isNearlyEqual_iff_le_add_one]; intro r₁ r₂; rcases le_or_gt c d with hcd | hdc
  · have := card_residueInterval_bounds (r := r₁.val) hs hcd
    have := card_residueInterval_bounds (r := r₂.val) hs hcd; omega
  · have hemp (r : ℕ) : residueInterval c d r s = ∅ := by
      rw [residueInterval_def, Icc_eq_empty (not_le.mpr hdc), filter_empty]
    simp [hemp]

/-- **Multinomial Pascal identity** on any finite index set `t` when `0 < ∑ i ∈ t, a i`. -/
theorem multinomial_eq_sum_sub_one {ι : Type*} [DecidableEq ι] (t : Finset ι) (a : ι → ℕ)
    (hpos : 0 < ∑ i ∈ t, a i) : Nat.multinomial t a =
      ∑ j ∈ t with 0 < a j, Nat.multinomial t (Function.update a j (a j - 1)) := by
  have hp_pos : 0 < ∏ i ∈ t, (a i)! := prod_pos fun _ _ ↦ Nat.factorial_pos _
  refine Nat.eq_of_mul_eq_mul_left hp_pos ?_; rw [Nat.multinomial_spec, mul_sum]
  have hterm (j : ι) (hj : j ∈ t.filter fun j ↦ 0 < a j) :
      (∏ i ∈ t, (a i)!) * Nat.multinomial t (Function.update a j (a j - 1)) =
        a j * ((∑ i ∈ t, a i) - 1)! := by
    obtain ⟨hjt, haj⟩ := mem_filter.mp hj
    have hprod_upd : ∏ i ∈ t, (a i)! = a j * ∏ i ∈ t, (Function.update a j (a j - 1) i)! := by
      rw [← mul_prod_erase t _ hjt]; conv_rhs => rw [← mul_prod_erase t _ hjt]
      have hrest : ∏ i ∈ t.erase j, (a i)! =
          ∏ i ∈ t.erase j, (Function.update a j (a j - 1) i)! :=
        prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (mem_erase.mp hi).1]
      obtain ⟨u, hu⟩ : ∃ u, a j = u + 1 := ⟨a j - 1, by omega⟩
      rw [Function.update_self, hrest, hu, Nat.add_sub_cancel, Nat.factorial_succ, mul_assoc]
    have hsum_upd : ∑ i ∈ t, Function.update a j (a j - 1) i = (∑ i ∈ t, a i) - 1 := by
      rw [← add_sum_erase t _ hjt, ← add_sum_erase t a hjt, Function.update_self]
      have hrest : ∑ i ∈ t.erase j, Function.update a j (a j - 1) i = ∑ i ∈ t.erase j, a i :=
        sum_congr rfl fun i hi ↦ Function.update_of_ne (mem_erase.mp hi).1 _ _
      rw [hrest]; omega
    rw [hprod_upd, mul_assoc, Nat.multinomial_spec, hsum_upd]
  rw [sum_congr rfl hterm, ← sum_mul]
  have hz : ∑ j ∈ t with ¬ 0 < a j, a j = 0 :=
    sum_eq_zero fun j hj ↦ by have := (mem_filter.mp hj).2; omega
  have hsum_pos_eq : ∑ j ∈ t with 0 < a j, a j = ∑ j ∈ t, a j := by
    conv_rhs => rw [← sum_filter_add_sum_filter_not t (fun j ↦ 0 < a j)]
    rw [hz, add_zero]
  obtain ⟨u, hu⟩ : ∃ u, ∑ j ∈ t, a j = u + 1 := ⟨(∑ j ∈ t, a j) - 1, by omega⟩
  rw [hsum_pos_eq, hu, Nat.add_sub_cancel, Nat.factorial_succ]

/-- Coordinatewise monotonicity of multinomial coefficients on `t`. -/
theorem multinomial_mono {ι : Type*} (t : Finset ι) {b a : ι → ℕ}
    (hba : ∀ i ∈ t, b i ≤ a i) : Nat.multinomial t b ≤ Nat.multinomial t a := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons x s hxs ih =>
    rw [Nat.multinomial_cons, Nat.multinomial_cons]
    have hbx : b x ≤ a x := hba x (mem_cons_self x s)
    have hs : ∑ i ∈ s, b i ≤ ∑ i ∈ s, a i := sum_le_sum fun i hi ↦ hba i (mem_cons_of_mem hi)
    have hch : (b x + ∑ i ∈ s, b i).choose (b x) ≤ (a x + ∑ i ∈ s, a i).choose (a x) :=
      calc (b x + ∑ i ∈ s, b i).choose (b x)
          ≤ (b x + ∑ i ∈ s, a i).choose (b x) := Nat.choose_le_choose _ (Nat.add_le_add_left hs _)
        _ = (b x + ∑ i ∈ s, a i).choose (∑ i ∈ s, a i) := Nat.choose_symm_add
        _ ≤ (a x + ∑ i ∈ s, a i).choose (∑ i ∈ s, a i) :=
            Nat.choose_le_choose _ (Nat.add_le_add_right hbx _)
        _ = (a x + ∑ i ∈ s, a i).choose (a x) := Nat.choose_symm_add.symm
    exact Nat.mul_le_mul hch (ih fun i hi ↦ hba i (mem_cons_of_mem hi))
/-- **Modulo-`s` factorial product inequality:** for `k ≤ m`, setting `k_i = |[1, k]_i^s|` and
`m_i = |[1, m]_i^s|`, we have `k! * (m_0! ⋯ m_{s-1}!) ≤ m! * (k_0! ⋯ k_{s-1}!)`. -/
theorem prod_factorial_residueInterval_le (s : ℕ) {k m : ℕ} (hkm : k ≤ m) :
    k ! * (∏ r : Fin s, (residueInterval 1 m r.val s).card !) ≤
      m ! * (∏ r : Fin s, (residueInterval 1 k r.val s).card !) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [Nat.factorial_le hkm]
  · set ks : Fin s → ℕ := fun r ↦ (residueInterval 1 k r.val s).card
    set ms : Fin s → ℕ := fun r ↦ (residueInterval 1 m r.val s).card
    have hmult := multinomial_mono univ (b := ks) (a := ms) fun r _ ↦
      card_le_card (filter_subset_filter _ (Icc_subset_Icc_right hkm))
    have hspec_k := Nat.multinomial_spec univ ks; have hspec_m := Nat.multinomial_spec univ ms
    rw [show ∑ r : Fin s, ks r = k by rw [sum_card_residueInterval hs, Nat.card_Icc]; omega]
      at hspec_k
    rw [show ∑ r : Fin s, ms r = m by rw [sum_card_residueInterval hs, Nat.card_Icc]; omega]
      at hspec_m
    calc k ! * ∏ r : Fin s, (ms r)!
          = (∏ r : Fin s, (ks r)!) * ((∏ r : Fin s, (ms r)!) * Nat.multinomial univ ks) := by
            rw [← hspec_k]; ring
      _ ≤ (∏ r : Fin s, (ks r)!) * ((∏ r : Fin s, (ms r)!) * Nat.multinomial univ ms) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hmult)
      _ = m ! * ∏ r : Fin s, (ks r)! := by rw [hspec_m, mul_comm]
/-- Ratio form of `prod_factorial_residueInterval_le` over `ℝ`. -/
theorem prod_factorial_residueInterval_div_le (s : ℕ) {k m : ℕ} (hkm : k ≤ m) :
    ((∏ r : Fin s, (residueInterval 1 m r.val s).card ! : ℕ) : ℝ) /
      ((∏ r : Fin s, (residueInterval 1 k r.val s).card ! : ℕ) : ℝ) ≤ (m ! : ℝ) / (k ! : ℝ) :=
  real_div_le_div_of_nat_mul_le (prod_pos fun _ _ ↦ Nat.factorial_pos _) (Nat.factorial_pos k)
    (prod_factorial_residueInterval_le s hkm)
end Papers.arxiv_2610_04809
