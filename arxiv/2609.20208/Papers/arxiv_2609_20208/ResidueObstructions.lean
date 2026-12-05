module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Leonetti, "A characterization of
   Sophie Germain primes - II", arXiv:2609.20208, https://arxiv.org/abs/2609.20208. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_20208/README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Algebra.Squarefree.Basic
public import Papers.arxiv_2609_20208.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Residue and Power-Image Obstructions for Nice Integers

This module establishes the elementary modular-arithmetic obstructions showing when `IsNice n`
fails:

1. No squared prime `q * q` can satisfy `n / q - 1 > n / (q * q)` when `n` is nice, forcing
   odd nice integers `n` and half-even nice integers `n / 2` (for even `n ≥ 6`) to be
   squarefree, and ruling out `4 ∣ n` for even `n ≥ 6`.
2. No two distinct odd primes `p ≠ q` can simultaneously divide a nice integer `n` (via
   counting quadratic nonresidues with Legendre symbols and the Chinese remainder theorem).
3. If `p ≥ 5` is prime and `2 * p` is nice, then `p - 1` is squarefree; if `p ≥ 5` is prime
   and `p` is nice, then `(p - 1) / 2` is squarefree (and `4 ∤ p - 1` for `p ≥ 7`), proved via
   primitive roots modulo `p`.

## Main declarations

* `Papers.arxiv_2609_20208.card_div_le_div_sq_of_isNice`
* `Papers.arxiv_2609_20208.not_four_dvd_of_even_isNice_six_le`
* `Papers.arxiv_2609_20208.squarefree_of_odd_isNice`
* `Papers.arxiv_2609_20208.squarefree_div_two_of_even_isNice`
* `Papers.arxiv_2609_20208.not_mul_dvd_of_isNice`
* `Papers.arxiv_2609_20208.exists_prime_eq_two_mul_of_even_isNice`
* `Papers.arxiv_2609_20208.prime_of_odd_isNice`
* `Papers.arxiv_2609_20208.squarefree_sub_one_of_two_mul_prime_isNice`
* `Papers.arxiv_2609_20208.not_four_dvd_sub_one_of_odd_prime_isNice`
* `Papers.arxiv_2609_20208.squarefree_sub_one_div_two_of_prime_isNice`

## Source correspondence

* Necessary conditions in Theorem 1.1 and Theorem 1.2 of `MR3786640`, cited in
  `main.tex` (Section 1, Theorems `thm:oddold`, `thm:evenold`,
  and `thm:mainneweven`, lines 126--142, `arXiv:2609.20208`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_20208

/-! ### Auxiliary counting and equivalence helpers -/

private lemma card_filter_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (P : α → Prop) (Q : β → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ a, P a ↔ Q (e a)) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
  refine Finset.card_bij (fun a _ ↦ e a) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
  · intro a ha
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨Finset.mem_univ _, (hPQ a).mp ha.2⟩
  · intro b hb
    rw [Finset.mem_filter] at hb
    refine ⟨e.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply b⟩
    exact (hPQ (e.symm b)).mpr (by simpa using hb.2)

private lemma card_filter_equiv_prod {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (e : α ≃ β × γ) (P : α → Prop) (Q : γ → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ a, P a ↔ Q (e a).2) :
    (Finset.univ.filter P).card = Fintype.card β * (Finset.univ.filter Q).card := by
  rw [card_filter_equiv e P (fun p : β × γ ↦ Q p.2) hPQ]
  have hprod : Finset.univ.filter (fun p : β × γ ↦ Q p.2) =
      (Finset.univ : Finset β) ×ˢ Finset.univ.filter Q := by
    ext ⟨b, c⟩
    simp
  rw [hprod, Finset.card_product, Finset.card_univ]

private def iccToZModEquiv (n : ℕ) [NeZero n] :
    {k : ℕ // k ∈ Finset.Icc 1 n} ≃ ZMod n where
  toFun k := (k.1 : ZMod n)
  invFun y := ⟨if y.val = 0 then n else y.val, by
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have hy : y.val < n := y.val_lt
    split_ifs <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  left_inv k := by
    ext
    have hk := Finset.mem_Icc.mp k.2
    have hval : (k.1 : ZMod n).val = k.1 % n := ZMod.val_natCast n k.1
    dsimp only
    rw [hval]
    by_cases hkn : k.1 = n
    · rw [hkn, Nat.mod_self]
      simp
    · have hlt : k.1 < n := lt_of_le_of_ne hk.2 hkn
      rw [Nat.mod_eq_of_lt hlt]
      simp [show k.1 ≠ 0 by omega]
  right_inv y := by
    dsimp only
    split_ifs with hy
    · calc
        (n : ZMod n) = 0 := ZMod.natCast_self n
        _ = (y.val : ZMod n) := by rw [hy, Nat.cast_zero]
        _ = y := ZMod.natCast_zmod_val y
    · exact ZMod.natCast_zmod_val y

private lemma card_icc_dvd (n d : ℕ) (hd : 0 < d) :
    ((Finset.univ : Finset {k : ℕ // k ∈ Finset.Icc 1 n}).filter (fun k ↦ d ∣ k.1)).card =
      n / d := by
  have hbij :
      ((Finset.univ : Finset {k : ℕ // k ∈ Finset.Icc 1 n}).filter (fun k ↦ d ∣ k.1)).card =
        (Finset.Icc 1 (n / d)).card := by
    refine Finset.card_bij (fun k _ ↦ k.1 / d) (fun k hk ↦ ?_) ?_ ?_
    · rw [Finset.mem_filter] at hk
      rcases hk.2 with ⟨j, hj⟩
      have hk_mem := Finset.mem_Icc.mp k.2
      have hj1 : 1 ≤ j := by
        rcases j with _ | j
        · simp at hj; omega
        · omega
      have hjn : j ≤ n / d :=
        (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm, ← hj]; exact hk_mem.2)
      rw [hj, Nat.mul_div_cancel_left j hd]
      exact Finset.mem_Icc.mpr ⟨hj1, hjn⟩
    · intro k₁ hk₁ k₂ hk₂ hdiv
      rw [Finset.mem_filter] at hk₁ hk₂
      ext
      rw [← Nat.mul_div_cancel' hk₁.2, ← Nat.mul_div_cancel' hk₂.2, hdiv]
    · intro j hj
      have hj_mem := Finset.mem_Icc.mp hj
      have hdj_le : d * j ≤ n := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hd).mp hj_mem.2
      have hdj_pos : 1 ≤ d * j := Nat.mul_pos hd hj_mem.1
      refine ⟨⟨d * j, Finset.mem_Icc.mpr ⟨hdj_pos, hdj_le⟩⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, dvd_mul_right d j⟩
      · exact Nat.mul_div_cancel_left j hd
  rw [hbij, Nat.card_Icc, Nat.add_sub_cancel]

private lemma card_icc_not_dvd (n d : ℕ) (hd : 0 < d) :
    ((Finset.univ : Finset {k : ℕ // k ∈ Finset.Icc 1 n}).filter (fun k ↦ ¬ d ∣ k.1)).card =
      n - n / d := by
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset {k : ℕ // k ∈ Finset.Icc 1 n})) (fun k ↦ d ∣ k.1)
  rw [card_icc_dvd n d hd, Finset.card_univ, Fintype.card_coe, Nat.card_Icc] at hsum
  omega

private def zmodProdEquiv (n d : ℕ) [NeZero n] (hd : d ∣ n) :
    ZMod n ≃ Fin (n / d) × ZMod d where
  toFun y :=
    (⟨y.val / d, Nat.div_lt_of_lt_mul (by rw [Nat.mul_div_cancel' hd]; exact y.val_lt)⟩,
      ZMod.castHom hd (ZMod d) y)
  invFun p := ((d * p.1.1 + p.2.val : ℕ) : ZMod n)
  left_inv y := by
    have hd_pos : 0 < d := by
      rcases Nat.eq_zero_or_pos d with rfl | h
      · rw [zero_dvd_iff] at hd; exact absurd hd (NeZero.ne n)
      · exact h
    have hcast : (ZMod.castHom hd (ZMod d) y).val = y.val % d := by
      rw [ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.val_natCast]
    dsimp only
    rw [hcast, Nat.div_add_mod, ZMod.natCast_zmod_val]
  right_inv p := by
    have hd_pos : 0 < d := by
      rcases Nat.eq_zero_or_pos d with rfl | h
      · rw [zero_dvd_iff] at hd; exact absurd hd (NeZero.ne n)
      · exact h
    have : NeZero d := ⟨Nat.ne_of_gt hd_pos⟩
    have hlt : d * p.1.1 + p.2.val < n := by
      have h1 : p.1.1 + 1 ≤ n / d := p.1.2
      have h2 : p.2.val < d := p.2.val_lt
      calc
        d * p.1.1 + p.2.val < d * p.1.1 + d := Nat.add_lt_add_left h2 _
        _ = d * (p.1.1 + 1) := by rw [Nat.mul_add, mul_one]
        _ ≤ d * (n / d) := Nat.mul_le_mul_left d h1
        _ = n := Nat.mul_div_cancel' hd
    have hval : ((d * p.1.1 + p.2.val : ℕ) : ZMod n).val = d * p.1.1 + p.2.val :=
      ZMod.val_natCast_of_lt hlt
    ext
    · dsimp only
      rw [hval, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt p.2.val_lt, add_zero]
    · dsimp only
      rw [ZMod.castHom_apply, ZMod.cast_natCast hd, Nat.cast_add, Nat.cast_mul,
        ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]

private lemma card_zmod_filter_castHom (n d : ℕ) [NeZero n] [NeZero d] (hd : d ∣ n)
    (P : ZMod d → Prop) [DecidablePred P] :
    ((Finset.univ : Finset (ZMod n)).filter (fun y ↦ P (ZMod.castHom hd (ZMod d) y))).card =
      (n / d) * (Finset.univ.filter P).card := by
  simpa [Fintype.card_fin] using
    card_filter_equiv_prod (zmodProdEquiv n d hd)
      (fun y : ZMod n ↦ P (ZMod.castHom hd (ZMod d) y)) P (fun _ ↦ Iff.rfl)

private lemma zmod_castHom_eq_zero_iff_dvd {n d : ℕ} [NeZero n] (hd : d ∣ n) (y : ZMod n) :
    ZMod.castHom hd (ZMod d) y = 0 ↔ d ∣ y.val := by
  rw [ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.natCast_eq_zero_iff]

private lemma card_zmod_dvd_val (n d : ℕ) [NeZero n] (hd : d ∣ n) :
    ((Finset.univ : Finset (ZMod n)).filter (fun y ↦ d ∣ y.val)).card = n / d := by
  have hd_pos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · rw [zero_dvd_iff] at hd; exact absurd hd (NeZero.ne n)
    · exact h
  have : NeZero d := ⟨Nat.ne_of_gt hd_pos⟩
  have hfilt :
      (Finset.univ : Finset (ZMod n)).filter (fun y ↦ d ∣ y.val) =
        (Finset.univ : Finset (ZMod n)).filter (fun y ↦ ZMod.castHom hd (ZMod d) y = 0) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (zmod_castHom_eq_zero_iff_dvd hd y).symm
  rw [hfilt, card_zmod_filter_castHom n d hd (fun x : ZMod d ↦ x = 0)]
  have hzero : ((Finset.univ : Finset (ZMod d)).filter (fun x ↦ x = 0)) = {0} := by
    ext x
    simp
  rw [hzero, Finset.card_singleton, mul_one]

/-! ### Part 1: Prime-square divisor of `n` obstruction -/

/-- If `q` is prime, `q * q ∣ n`, and `n` is nice, then `n / q - 1 ≤ n / (q * q)`. -/
theorem card_div_le_div_sq_of_isNice {n q : ℕ} (hq : q.Prime) (hqn : q * q ∣ n)
    (hnice : IsNice n) : n / q - 1 ≤ n / (q * q) := by
  rcases isNice_iff_Icc_perm.mp hnice with ⟨hn2, σ, hbij⟩
  have : NeZero n := ⟨by omega⟩
  let A : Finset {k : ℕ // k ∈ Finset.Icc 1 n} :=
    (Finset.univ : Finset {k : ℕ // k ∈ Finset.Icc 1 n}).filter (fun k ↦ q ∣ k.1 ∧ (σ k).1 ≠ 1)
  let B : Finset {k : ℕ // k ∈ Finset.Icc 1 n} :=
    (Finset.univ : Finset {k : ℕ // k ∈ Finset.Icc 1 n}).filter (fun k ↦ q ∣ k.1)
  let C : Finset {k : ℕ // k ∈ Finset.Icc 1 n} :=
    (Finset.univ : Finset {k : ℕ // k ∈ Finset.Icc 1 n}).filter (fun k ↦ (σ k).1 = 1)
  have hBC : B ⊆ A ∪ C := by
    intro k hk
    rw [Finset.mem_filter] at hk
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h1 : (σ k).1 = 1
    · exact Or.inr ⟨Finset.mem_univ _, h1⟩
    · exact Or.inl ⟨Finset.mem_univ _, hk.2, h1⟩
  have hB_card : B.card = n / q := card_icc_dvd n q hq.pos
  have hC_card : C.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro k₁ hk₁ k₂ hk₂
    rw [Finset.mem_filter] at hk₁ hk₂
    apply σ.injective
    ext
    exact hk₁.2.trans hk₂.2.symm
  have hA_lb : n / q - 1 ≤ A.card := by
    have hle := (Finset.card_le_card hBC).trans (Finset.card_union_le A C)
    omega
  let T : Finset (ZMod n) := Finset.univ.filter (fun y : ZMod n ↦ q * q ∣ y.val)
  have hAT : A.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun k ↦ ((k.1 ^ (σ k).1 : ℕ) : ZMod n))
      (fun k hk ↦ ?_) (fun k₁ _ k₂ _ h ↦ hbij.injective h)
    rw [Finset.mem_coe, Finset.mem_filter] at hk
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hσ_mem := Finset.mem_Icc.mp (σ k).2
    have hσ_ge2 : 2 ≤ (σ k).1 := by omega
    have hqq_pow : q * q ∣ k.1 ^ (σ k).1 := by
      have hpow : k.1 ^ (σ k).1 = k.1 * k.1 * k.1 ^ ((σ k).1 - 2) := by
        rw [← Nat.pow_two, ← Nat.pow_add, Nat.add_sub_cancel' hσ_ge2]
      rw [hpow]
      exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul hk.2.1 hk.2.1) _
    have hmod_eq : ((k.1 ^ (σ k).1 : ℕ) : ZMod n).val = k.1 ^ (σ k).1 % n :=
      ZMod.val_natCast n _
    rw [hmod_eq]
    have hadd : k.1 ^ (σ k).1 % n + n * (k.1 ^ (σ k).1 / n) = k.1 ^ (σ k).1 :=
      Nat.mod_add_div _ n
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_left hqn _)).mp (hadd.symm ▸ hqq_pow)
  have hT_card : T.card = n / (q * q) := card_zmod_dvd_val n (q * q) hqn
  omega

/-- No nice integer `n ≥ 6` is divisible by `4`. -/
theorem not_four_dvd_of_even_isNice_six_le {n : ℕ} (hn6 : 6 ≤ n) (hnice : IsNice n) :
    ¬ (4 ∣ n) := by
  intro h4
  have hle := card_div_le_div_sq_of_isNice Nat.prime_two (by simpa using h4) hnice
  rcases h4 with ⟨k, rfl⟩
  have hdiv2 : 4 * k / 2 = 2 * k := by omega
  have hdiv4 : 4 * k / (2 * 2) = k := by omega
  rw [hdiv2, hdiv4] at hle
  omega

/-- Every odd nice integer is squarefree. -/
theorem squarefree_of_odd_isNice {n : ℕ} (hodd : Odd n) (hnice : IsNice n) : Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hqp hqn
  have hn2 := hnice.two_le
  have hq2 : q ≠ 2 := by
    rintro rfl
    rcases hqn with ⟨m, rfl⟩
    rcases hodd with ⟨k, hk⟩
    omega
  have hq3 : 3 ≤ q := by have := hqp.two_le; omega
  have hle := card_div_le_div_sq_of_isNice hqp hqn hnice
  rcases hqn with ⟨m, rfl⟩
  have hm1 : 1 ≤ m := by
    rcases m with _ | m
    · simp at hn2
    · omega
  have hdiv1 : q * q * m / q = q * m := by
    rw [mul_assoc, Nat.mul_div_cancel_left _ hqp.pos]
  have hdiv2 : q * q * m / (q * q) = m := Nat.mul_div_cancel_left _ (Nat.mul_pos hqp.pos hqp.pos)
  rw [hdiv1, hdiv2] at hle
  have hmul : 3 * m ≤ q * m := Nat.mul_le_mul_right m hq3
  omega

/-- If `n ≥ 6` is even and nice, then `n / 2` is squarefree. -/
theorem squarefree_div_two_of_even_isNice {n : ℕ} (hn6 : 6 ≤ n) (heven : Even n)
    (hnice : IsNice n) : Squarefree (n / 2) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hqp hqm
  rcases heven with ⟨m, rfl⟩
  have hm_eq : (m + m) / 2 = m := by omega
  rw [hm_eq] at hqm
  have hq2 : q ≠ 2 := by
    rintro rfl
    apply not_four_dvd_of_even_isNice_six_le hn6 hnice
    rcases hqm with ⟨c, rfl⟩
    exact ⟨2 * c, by omega⟩
  have hq3 : 3 ≤ q := by have := hqp.two_le; omega
  have hqn : q * q ∣ m + m := by
    rcases hqm with ⟨c, rfl⟩
    exact ⟨2 * c, by ring⟩
  have hle := card_div_le_div_sq_of_isNice hqp hqn hnice
  rcases hqm with ⟨c, rfl⟩
  have hc1 : 1 ≤ c := by
    rcases c with _ | c
    · simp at hn6
    · omega
  have h_eq2 : q * q * c + q * q * c = (q * q) * (2 * c) := by ring
  have hdiv1 : (q * q * c + q * q * c) / q = 2 * q * c := by
    rw [show q * q * c + q * q * c = q * (2 * q * c) by ring,
      Nat.mul_div_cancel_left _ hqp.pos]
  have hdiv2 : (q * q * c + q * q * c) / (q * q) = 2 * c := by
    rw [h_eq2, Nat.mul_div_cancel_left _ (Nat.mul_pos hqp.pos hqp.pos)]
  rw [hdiv1, hdiv2] at hle
  have hmul : 6 * c ≤ 2 * q * c := by
    have : 2 * 3 ≤ 2 * q := Nat.mul_le_mul_left 2 hq3
    simpa [mul_assoc] using Nat.mul_le_mul_right c this
  omega

/-! ### Part 2: Two distinct odd primes obstruction (Legendre symbol counting) -/

private lemma card_quadraticChar_eq_and_ne_neg_one (r : ℕ) [Fact r.Prime] (hr2 : 2 < r) :
    ((Finset.univ : Finset (ZMod r)).filter (fun x ↦ quadraticChar (ZMod r) x = -1)).card =
      (r - 1) / 2 ∧
    ((Finset.univ : Finset (ZMod r)).filter (fun x ↦ quadraticChar (ZMod r) x ≠ -1)).card =
      (r + 1) / 2 := by
  have hr : r.Prime := Fact.out
  let Sneg : Finset (ZMod r) := Finset.univ.filter (fun x ↦ quadraticChar (ZMod r) x = -1)
  let Spos : Finset (ZMod r) := Finset.univ.filter (fun x ↦ quadraticChar (ZMod r) x = 1)
  let Sne : Finset (ZMod r) := Finset.univ.filter (fun x ↦ quadraticChar (ZMod r) x ≠ -1)
  have h0_not_Spos : (0 : ZMod r) ∉ Spos := by simp [Spos]
  have h0_not_Sneg : (0 : ZMod r) ∉ Sneg := by simp [Sneg]
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    omega
  have h0_not_union : (0 : ZMod r) ∉ Spos ∪ Sneg := by simp [h0_not_Spos, h0_not_Sneg]
  have huniv : insert (0 : ZMod r) (Spos ∪ Sneg) = Finset.univ := by
    ext x
    simp only [Spos, Sneg, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    by_cases hx : x = 0
    · exact Or.inl hx
    · rcases quadraticChar_dichotomy hx with h1 | h2
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
  have hSne_eq : Sne = insert (0 : ZMod r) Spos := by
    ext x
    simp only [Sne, Spos, Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and]
    by_cases hx : x = 0
    · subst hx; simp
    · constructor
      · intro hne
        right
        rcases quadraticChar_dichotomy hx with h1 | h2
        · exact h1
        · exact absurd h2 hne
      · rintro (rfl | h1)
        · exact absurd rfl hx
        · omega
  have hring : ringChar (ZMod r) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hsum := quadraticChar_sum_zero hring
  rw [← huniv, Finset.sum_insert h0_not_union, Finset.sum_union hdisj, quadraticChar_zero,
    zero_add] at hsum
  have hsum_pos : ∑ x ∈ Spos, quadraticChar (ZMod r) x = (Spos.card : ℤ) := by
    trans ∑ _x ∈ Spos, (1 : ℤ)
    · exact Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2
    · simp
  have hsum_neg : ∑ x ∈ Sneg, quadraticChar (ZMod r) x = -(Sneg.card : ℤ) := by
    trans ∑ _x ∈ Sneg, (-1 : ℤ)
    · exact Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2
    · simp
  rw [hsum_pos, hsum_neg] at hsum
  have hpos_eq_neg : Spos.card = Sneg.card := by omega
  have hcard_univ : (Finset.univ : Finset (ZMod r)).card = r := ZMod.card r
  rw [← huniv, Finset.card_insert_of_notMem h0_not_union, Finset.card_union_of_disjoint hdisj,
    hpos_eq_neg] at hcard_univ
  rcases hr.odd_of_ne_two (by omega) with ⟨t, ht⟩
  have hcard_Sne : Sne.card = Spos.card + 1 := by
    rw [hSne_eq, Finset.card_insert_of_notMem h0_not_Spos]
  have hSneg_t : Sneg.card = (r - 1) / 2 := by
    have h1 : (r - 1) / 2 = t := by
      rw [ht, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide)]
    rw [h1]
    omega
  have hSne_t : Sne.card = (r + 1) / 2 := by
    have h2 : (r + 1) / 2 = t + 1 := by
      rw [ht, show 2 * t + 1 + 1 = 2 * (t + 1) by ring, Nat.mul_div_cancel_left _ (by decide)]
    rw [h2]
    omega
  exact ⟨hSneg_t, hSne_t⟩

private lemma legendreSym_natCast_eq_quadraticChar {n r : ℕ} [NeZero n] [Fact r.Prime]
    (hrn : r ∣ n) (y : ZMod n) :
    legendreSym r (y.val : ℤ) = quadraticChar (ZMod r) (ZMod.castHom hrn (ZMod r) y) := by
  have hcast : ((y.val : ℤ) : ZMod r) = ZMod.castHom hrn (ZMod r) y := by
    rw [Int.cast_natCast, ZMod.castHom_apply, ZMod.natCast_val]
  rw [legendreSym, hcast]

private lemma legendreSym_natCast_eq_quadraticChar_nat {r k : ℕ} [Fact r.Prime] :
    legendreSym r (k : ℤ) = quadraticChar (ZMod r) (k : ZMod r) := by
  rw [legendreSym, Int.cast_natCast]

private lemma odd_sigma_of_legendreSym_eq_neg_one {n r : ℕ} [NeZero n] [Fact r.Prime]
    (hrn : r ∣ n) (σ : Equiv.Perm {k : ℕ // k ∈ Finset.Icc 1 n})
    (hbij : Function.Bijective (fun k : {k : ℕ // k ∈ Finset.Icc 1 n} ↦
      ((k.1 ^ (σ k).1 : ℕ) : ZMod n))) :
    ∀ k : {k : ℕ // k ∈ Finset.Icc 1 n}, legendreSym r (k.1 : ℤ) = -1 → Odd (σ k).1 := by
  let f : {k : ℕ // k ∈ Finset.Icc 1 n} ≃ ZMod n := Equiv.ofBijective _ hbij
  let Sr : Finset {k : ℕ // k ∈ Finset.Icc 1 n} :=
    (Finset.univ : Finset {k : ℕ // k ∈ Finset.Icc 1 n}).filter
      (fun k ↦ legendreSym r (k.1 : ℤ) = -1)
  let Tr : Finset (ZMod n) :=
    Finset.univ.filter (fun y : ZMod n ↦ legendreSym r (y.val : ℤ) = -1)
  let Ur : Finset {k : ℕ // k ∈ Finset.Icc 1 n} :=
    (Finset.univ : Finset {k : ℕ // k ∈ Finset.Icc 1 n}).filter (fun k ↦ f k ∈ Tr)
  have hUr_card : Ur.card = Tr.card := by
    dsimp only [Ur]
    rw [card_filter_equiv f (fun k ↦ f k ∈ Tr) (fun y ↦ y ∈ Tr) (fun _ ↦ Iff.rfl)]
    simp
  have hSr_card : Sr.card = Tr.card := by
    refine card_filter_equiv (iccToZModEquiv n) _ _ fun k ↦ ?_
    have heq : ZMod.castHom hrn (ZMod r) (iccToZModEquiv n k) = (k.1 : ZMod r) := by
      change ZMod.castHom hrn (ZMod r) (k.1 : ZMod n) = _
      rw [ZMod.castHom_apply, ZMod.cast_natCast hrn]
    rw [legendreSym_natCast_eq_quadraticChar hrn, heq,
      ← legendreSym_natCast_eq_quadraticChar_nat]
  have hpow_leg : ∀ k : {k : ℕ // k ∈ Finset.Icc 1 n},
      legendreSym r ((f k).val : ℤ) = (legendreSym r (k.1 : ℤ)) ^ (σ k).1 := by
    intro k
    have hcast : ZMod.castHom hrn (ZMod r) (f k) = (k.1 : ZMod r) ^ (σ k).1 := by
      change ZMod.castHom hrn (ZMod r) ((k.1 ^ (σ k).1 : ℕ) : ZMod n) = _
      rw [ZMod.castHom_apply, ZMod.cast_natCast hrn, Nat.cast_pow]
    rw [legendreSym_natCast_eq_quadraticChar hrn, hcast, map_pow,
      ← legendreSym_natCast_eq_quadraticChar_nat]
  have hUr_sub : Ur ⊆ Sr := by
    intro k hk
    rw [Finset.mem_filter] at hk
    have hfk := (Finset.mem_filter.mp hk.2).2
    rw [hpow_leg k] at hfk
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hne
    have hσ_pos : 1 ≤ (σ k).1 := (Finset.mem_Icc.mp (σ k).2).1
    rcases eq_or_ne (k.1 : ZMod r) 0 with hk0 | hk0
    · have h0 : legendreSym r (k.1 : ℤ) = 0 := by
        rw [legendreSym.eq_zero_iff, Int.cast_natCast]; exact hk0
      rw [h0, zero_pow (by omega)] at hfk
      omega
    · have h1 : legendreSym r (k.1 : ℤ) = 1 := by
        rcases legendreSym.eq_one_or_neg_one r (by rw [Int.cast_natCast]; exact hk0) with h | h
        · exact h
        · exact absurd h hne
      rw [h1, one_pow] at hfk
      omega
  have hUr_eq : Ur = Sr := Finset.eq_of_subset_of_card_le hUr_sub (by omega)
  intro k hk_leg
  have hk_Sr : k ∈ Sr := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_leg⟩
  rw [← hUr_eq, Finset.mem_filter] at hk_Sr
  have hfk := (Finset.mem_filter.mp hk_Sr.2).2
  rw [hpow_leg k, hk_leg] at hfk
  by_contra hnot_odd
  have heven : Even (σ k).1 := Nat.not_odd_iff_even.mp hnot_odd
  rw [heven.neg_one_pow] at hfk
  omega

private lemma card_odd_icc (n : ℕ) :
    ((Finset.univ : Finset {k : ℕ // k ∈ Finset.Icc 1 n}).filter (fun k ↦ Odd k.1)).card =
      (n + 1) / 2 := by
  rw [← Finset.card_range ((n + 1) / 2)]
  refine Finset.card_bij (fun (k : {k : ℕ // k ∈ Finset.Icc 1 n}) _ ↦ (k.1 - 1) / 2)
    (fun k hk ↦ ?_) ?_ ?_
  · rw [Finset.mem_filter] at hk
    have hk_mem := Finset.mem_Icc.mp k.2
    rcases hk.2 with ⟨j, hj⟩
    rw [Finset.mem_range]
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_filter] at hk₁ hk₂
    rcases hk₁.2 with ⟨j₁, hj₁⟩
    rcases hk₂.2 with ⟨j₂, hj₂⟩
    ext
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    have hj_lt : 2 * j + 1 ≤ n := by omega
    refine ⟨⟨2 * j + 1, Finset.mem_Icc.mpr ⟨by omega, hj_lt⟩⟩, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, rfl⟩⟩
    · dsimp only
      rw [Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide)]

/-- No nice integer is divisible by the product of two distinct odd primes. -/
theorem not_mul_dvd_of_isNice {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : 2 < p)
    (hq2 : 2 < q) (hpq : p ≠ q) (hdvd : p * q ∣ n) (hnice : IsNice n) : False := by
  rcases isNice_iff_Icc_perm.mp hnice with ⟨hn2, σ, hbij⟩
  have : NeZero n := ⟨by omega⟩
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero (p * q) := ⟨Nat.ne_of_gt (Nat.mul_pos hp.pos hq.pos)⟩
  have hpn : p ∣ n := dvd_trans (dvd_mul_right p q) hdvd
  have hqn : q ∣ n := dvd_trans (dvd_mul_left q p) hdvd
  let Sp : Finset {k : ℕ // k ∈ Finset.Icc 1 n} :=
    (Finset.univ : Finset {k : ℕ // k ∈ Finset.Icc 1 n}).filter
      (fun k ↦ legendreSym p (k.1 : ℤ) = -1)
  let Sq : Finset {k : ℕ // k ∈ Finset.Icc 1 n} :=
    (Finset.univ : Finset {k : ℕ // k ∈ Finset.Icc 1 n}).filter
      (fun k ↦ legendreSym q (k.1 : ℤ) = -1)
  have hodd_Sp := odd_sigma_of_legendreSym_eq_neg_one hpn σ hbij
  have hodd_Sq := odd_sigma_of_legendreSym_eq_neg_one hqn σ hbij
  have hsub_odd :
      Sp ∪ Sq ⊆
        (Finset.univ : Finset {k : ℕ // k ∈ Finset.Icc 1 n}).filter (fun k ↦ Odd (σ k).1) := by
    intro k hk
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hk with hkp | hkq
    · exact hodd_Sp k (Finset.mem_filter.mp hkp).2
    · exact hodd_Sq k (Finset.mem_filter.mp hkq).2
  have h_odd_perm :
      ((Finset.univ : Finset {k : ℕ // k ∈ Finset.Icc 1 n}).filter (fun k ↦ Odd (σ k).1)).card =
        (n + 1) / 2 := by
    rw [card_filter_equiv σ _ (fun k : {k : ℕ // k ∈ Finset.Icc 1 n} ↦ Odd k.1)
      (fun _ ↦ Iff.rfl), card_odd_icc]
  have hSpq_le : (Sp ∪ Sq).card ≤ (n + 1) / 2 :=
    (Finset.card_le_card hsub_odd).trans_eq h_odd_perm
  let C_icc : Finset {k : ℕ // k ∈ Finset.Icc 1 n} :=
    (Finset.univ : Finset {k : ℕ // k ∈ Finset.Icc 1 n}).filter
      (fun k ↦ legendreSym p (k.1 : ℤ) ≠ -1 ∧ legendreSym q (k.1 : ℤ) ≠ -1)
  have h_comp : (Sp ∪ Sq).card + C_icc.card = n := by
    have hcompl :
        (Finset.univ : Finset {k : ℕ // k ∈ Finset.Icc 1 n}).filter (fun k ↦
          ¬ (legendreSym p (k.1 : ℤ) = -1 ∨ legendreSym q (k.1 : ℤ) = -1)) = C_icc := by
      ext k; simp [C_icc, not_or]
    have hdisj : Sp ∪ Sq =
        (Finset.univ : Finset {k : ℕ // k ∈ Finset.Icc 1 n}).filter (fun k ↦
          legendreSym p (k.1 : ℤ) = -1 ∨ legendreSym q (k.1 : ℤ) = -1) := by
      ext k; simp [Sp, Sq]
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset {k : ℕ // k ∈ Finset.Icc 1 n}))
      (fun k ↦ legendreSym p (k.1 : ℤ) = -1 ∨ legendreSym q (k.1 : ℤ) = -1)
    rw [← hdisj, hcompl, Finset.card_univ, Fintype.card_coe, Nat.card_Icc] at hsum
    omega
  have hpq_cop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  let crt := ZMod.chineseRemainder hpq_cop
  let Cp : Finset (ZMod p) := Finset.univ.filter (fun x ↦ quadraticChar (ZMod p) x ≠ -1)
  let Cq : Finset (ZMod q) := Finset.univ.filter (fun x ↦ quadraticChar (ZMod q) x ≠ -1)
  let C_mod : Finset (ZMod (p * q)) := Finset.univ.filter (fun z ↦
    quadraticChar (ZMod p) (crt z).1 ≠ -1 ∧ quadraticChar (ZMod q) (crt z).2 ≠ -1)
  let C_zmod : Finset (ZMod n) := Finset.univ.filter (fun y ↦
    quadraticChar (ZMod p) (crt (ZMod.castHom hdvd (ZMod (p * q)) y)).1 ≠ -1 ∧
    quadraticChar (ZMod q) (crt (ZMod.castHom hdvd (ZMod (p * q)) y)).2 ≠ -1)
  have hcrt1 : ∀ y : ZMod n,
      (crt (ZMod.castHom hdvd (ZMod (p * q)) y)).1 = ZMod.castHom hpn (ZMod p) y := by
    intro y
    let φ₁ : ZMod n →+* ZMod p :=
      (RingHom.fst (ZMod p) (ZMod q)).comp (crt.toRingHom.comp (ZMod.castHom hdvd (ZMod (p * q))))
    exact congrArg (fun f : ZMod n →+* ZMod p ↦ f y)
      (Subsingleton.elim φ₁ (ZMod.castHom hpn (ZMod p)))
  have hcrt2 : ∀ y : ZMod n,
      (crt (ZMod.castHom hdvd (ZMod (p * q)) y)).2 = ZMod.castHom hqn (ZMod q) y := by
    intro y
    let φ₂ : ZMod n →+* ZMod q :=
      (RingHom.snd (ZMod p) (ZMod q)).comp (crt.toRingHom.comp (ZMod.castHom hdvd (ZMod (p * q))))
    exact congrArg (fun f : ZMod n →+* ZMod q ↦ f y)
      (Subsingleton.elim φ₂ (ZMod.castHom hqn (ZMod q)))
  have hC_icc_zmod : C_icc.card = C_zmod.card := by
    refine card_filter_equiv (iccToZModEquiv n) _ _ fun k ↦ ?_
    have hp_eq : (crt (ZMod.castHom hdvd (ZMod (p * q)) (iccToZModEquiv n k))).1 =
        (k.1 : ZMod p) := by
      change (crt (ZMod.castHom hdvd (ZMod (p * q)) (k.1 : ZMod n))).1 = _
      rw [hcrt1, ZMod.castHom_apply, ZMod.cast_natCast hpn]
    have hq_eq : (crt (ZMod.castHom hdvd (ZMod (p * q)) (iccToZModEquiv n k))).2 =
        (k.1 : ZMod q) := by
      change (crt (ZMod.castHom hdvd (ZMod (p * q)) (k.1 : ZMod n))).2 = _
      rw [hcrt2, ZMod.castHom_apply, ZMod.cast_natCast hqn]
    rw [hp_eq, hq_eq, legendreSym_natCast_eq_quadraticChar_nat,
      legendreSym_natCast_eq_quadraticChar_nat]
  have hC_zmod_card : C_zmod.card = (n / (p * q)) * C_mod.card :=
    card_zmod_filter_castHom n (p * q) hdvd
      (fun z ↦ quadraticChar (ZMod p) (crt z).1 ≠ -1 ∧ quadraticChar (ZMod q) (crt z).2 ≠ -1)
  have hC_mod_card : C_mod.card = Cp.card * Cq.card := by
    have hbij_crt : C_mod.card = (Cp ×ˢ Cq).card := by
      dsimp only [C_mod]
      rw [card_filter_equiv crt.toEquiv
        (fun z : ZMod (p * q) ↦
          quadraticChar (ZMod p) (crt z).1 ≠ -1 ∧ quadraticChar (ZMod q) (crt z).2 ≠ -1)
        (fun w : ZMod p × ZMod q ↦
          quadraticChar (ZMod p) w.1 ≠ -1 ∧ quadraticChar (ZMod q) w.2 ≠ -1)
        (fun _ ↦ Iff.rfl)]
      have hprod : Finset.univ.filter (fun w : ZMod p × ZMod q ↦
          quadraticChar (ZMod p) w.1 ≠ -1 ∧ quadraticChar (ZMod q) w.2 ≠ -1) = Cp ×ˢ Cq := by
        ext ⟨w₁, w₂⟩; simp [Cp, Cq]
      rw [hprod]
    rw [hbij_crt, Finset.card_product]
  have hCp_card : Cp.card = (p + 1) / 2 := (card_quadraticChar_eq_and_ne_neg_one p hp2).2
  have hCq_card : Cq.card = (q + 1) / 2 := (card_quadraticChar_eq_and_ne_neg_one q hq2).2
  have hC_icc_card : C_icc.card = (n / (p * q)) * (((p + 1) / 2) * ((q + 1) / 2)) := by
    rw [hC_icc_zmod, hC_zmod_card, hC_mod_card, hCp_card, hCq_card]
  rcases hdvd with ⟨m, rfl⟩
  have hm1 : 1 ≤ m := by
    rcases m with _ | m
    · simp at hn2
    · omega
  have hpq_pos : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  have hdiv : p * q * m / (p * q) = m := Nat.mul_div_cancel_left m hpq_pos
  rw [hdiv] at hC_icc_card
  rcases hp.odd_of_ne_two (by omega) with ⟨a, rfl⟩
  rcases hq.odd_of_ne_two (by omega) with ⟨b, rfl⟩
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hab : a ≠ b := by omega
  have hab2 : 2 ≤ a * b := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact Nat.mul_le_mul ha1 (by omega : 2 ≤ b)
    · exact Nat.mul_le_mul (by omega : 2 ≤ a) hb1
  have hp1 : (2 * a + 1 + 1) / 2 = a + 1 := by omega
  have hq1 : (2 * b + 1 + 1) / 2 = b + 1 := by omega
  rw [hp1, hq1] at hC_icc_card
  set P := (2 * a + 1) * (2 * b + 1)
  set Q := (a + 1) * (b + 1)
  have hprod : P = 4 * (a * b) + 2 * a + 2 * b + 1 := by dsimp [P]; ring
  have hprod2 : 2 * Q = 2 * (a * b) + 2 * a + 2 * b + 2 := by dsimp [Q]; ring
  have hgap : 2 * Q + 3 ≤ P := by omega
  have hgap_m : 2 * (m * Q) + 3 ≤ P * m := by
    have h1 := Nat.mul_le_mul_left m hgap
    have h3 : 3 ≤ m * 3 := by omega
    rw [Nat.mul_add] at h1
    have hcomm1 : m * P = P * m := mul_comm _ _
    have hcomm2 : m * (2 * Q) = 2 * (m * Q) := by ring
    omega
  have hcontra : ∀ x y PM MQ : ℕ,
      x ≤ (PM + 1) / 2 → x + y = PM → y = MQ → 2 * MQ + 3 ≤ PM → False := by
    intros; omega
  exact hcontra _ _ (P * m) (m * Q) hSpq_le h_comp hC_icc_card hgap_m

private lemma exists_two_odd_primes_dvd_of_squarefree {m : ℕ} (hm3 : 3 ≤ m)
    (hm_odd : ¬ 2 ∣ m) (hm_sq : Squarefree m) (hm_np : ¬ m.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ 2 < q ∧ p ≠ q ∧ p * q ∣ m := by
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpm : p ∣ m := Nat.minFac_dvd m
  have hp_lt : p < m := lt_of_le_of_ne (Nat.minFac_le (by omega)) fun h ↦ hm_np (h ▸ hp)
  rcases hpm with ⟨k, hk⟩
  have hk2 : 2 ≤ k := by
    rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk1
    · have hk_z : k = 0 := by omega
      subst hk_z; simp at hk; omega
    · rw [mul_one] at hk; exact absurd hk.symm (ne_of_lt hp_lt)
    · omega
  let q := k.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqk : q ∣ k := Nat.minFac_dvd k
  have hqm : q ∣ m := hk.symm ▸ dvd_mul_of_dvd_right hqk p
  have hpq : p ≠ q := by
    intro heq
    rw [← heq] at hqk
    have hpp : p * p ∣ m := hk.symm ▸ Nat.mul_dvd_mul_left p hqk
    exact (Nat.squarefree_iff_prime_squarefree.mp hm_sq) p hp hpp
  have hp2 : 2 < p := by
    have := hp.two_le
    have hne : p ≠ 2 := fun h ↦ hm_odd (h ▸ (hk.symm ▸ dvd_mul_right p k))
    omega
  have hq2 : 2 < q := by
    have := hq.two_le
    have hne : q ≠ 2 := fun h ↦ hm_odd (h ▸ hqm)
    omega
  have hpq_cop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  exact ⟨p, q, hp, hq, hp2, hq2, hpq,
    hpq_cop.mul_dvd_of_dvd_of_dvd (hk.symm ▸ dvd_mul_right p k) hqm⟩

/-- If `n ≥ 6` is even and nice, then `n = 2 * p` for some prime `p`. -/
theorem exists_prime_eq_two_mul_of_even_isNice {n : ℕ} (hn6 : 6 ≤ n) (heven : Even n)
    (hnice : IsNice n) : ∃ p : ℕ, p.Prime ∧ n = 2 * p := by
  have hsq : Squarefree (n / 2) := squarefree_div_two_of_even_isNice hn6 heven hnice
  have h4 := not_four_dvd_of_even_isNice_six_le hn6 hnice
  rcases heven with ⟨m, rfl⟩
  have hm_eq : (m + m) / 2 = m := by omega
  rw [hm_eq] at hsq
  have hm3 : 3 ≤ m := by omega
  have hm_odd : ¬ 2 ∣ m := by
    intro h2
    apply h4
    rcases h2 with ⟨k, rfl⟩
    exact ⟨k, by omega⟩
  by_cases hm_p : m.Prime
  · exact ⟨m, hm_p, by omega⟩
  · rcases exists_two_odd_primes_dvd_of_squarefree hm3 hm_odd hsq hm_p with
      ⟨p, q, hp, hq, hp2, hq2, hpq, hdvd⟩
    have hdvd_n : p * q ∣ m + m := dvd_trans hdvd ⟨2, by omega⟩
    exact absurd (not_mul_dvd_of_isNice hp hq hp2 hq2 hpq hdvd_n hnice) id

/-- Every odd nice integer `n ≥ 5` is prime. -/
theorem prime_of_odd_isNice {n : ℕ} (hn5 : 5 ≤ n) (hodd : Odd n) (hnice : IsNice n) :
    n.Prime := by
  have hsq : Squarefree n := squarefree_of_odd_isNice hodd hnice
  have hn_odd : ¬ 2 ∣ n := by
    intro h2
    rcases hodd with ⟨k, rfl⟩
    rcases h2 with ⟨m, hm⟩
    omega
  by_contra hn_np
  rcases exists_two_odd_primes_dvd_of_squarefree (by omega) hn_odd hsq hn_np with
    ⟨p, q, hp, hq, hp2, hq2, hpq, hdvd⟩
  exact not_mul_dvd_of_isNice hp hq hp2 hq2 hpq hdvd hnice

/-! ### Part 3: Prime-square divisor of `p - 1` obstruction -/

private lemma card_zmod_not_dvd_val (N d : ℕ) [NeZero N] (hd : d ∣ N) :
    ((Finset.univ : Finset (ZMod N)).filter (fun z ↦ ¬ d ∣ z.val)).card = N - N / d := by
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (ZMod N))) (fun z ↦ d ∣ z.val)
  rw [card_zmod_dvd_val N d hd, Finset.card_univ, ZMod.card] at hsum
  omega

private lemma dvd_mul_val_of_dvd_left {N d : ℕ} [NeZero N] (hd : d ∣ N) (a b : ZMod N)
    (ha : d ∣ a.val) : d ∣ (a * b).val := by
  have hd_pos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · rw [zero_dvd_iff] at hd; exact absurd hd (NeZero.ne N)
    · exact h
  have : NeZero d := ⟨Nat.ne_of_gt hd_pos⟩
  rw [← zmod_castHom_eq_zero_iff_dvd hd] at ha ⊢
  rw [map_mul, ha, zero_mul]

private lemma sq_dvd_mul_val_of_dvd_both {N ℓ : ℕ} [NeZero N] (hℓ2 : ℓ * ℓ ∣ N)
    (a b : ZMod N) (ha : ℓ ∣ a.val) (hb : ℓ ∣ b.val) : ℓ * ℓ ∣ (a * b).val := by
  have hℓ_pos : 0 < ℓ := by
    rcases Nat.eq_zero_or_pos ℓ with rfl | h
    · rw [mul_zero, zero_dvd_iff] at hℓ2; exact absurd hℓ2 (NeZero.ne N)
    · exact h
  have : NeZero (ℓ * ℓ) := ⟨Nat.ne_of_gt (Nat.mul_pos hℓ_pos hℓ_pos)⟩
  rw [← zmod_castHom_eq_zero_iff_dvd hℓ2, map_mul, ZMod.castHom_apply, ZMod.castHom_apply,
    ← ZMod.natCast_val a, ← ZMod.natCast_val b]
  rcases ha with ⟨u, hu⟩
  rcases hb with ⟨v, hv⟩
  rw [hu, hv, Nat.cast_mul, Nat.cast_mul]
  have hzero : ((ℓ * ℓ : ℕ) : ZMod (ℓ * ℓ)) = 0 := ZMod.natCast_self (ℓ * ℓ)
  calc
    (ℓ : ZMod (ℓ * ℓ)) * (u : ZMod (ℓ * ℓ)) * ((ℓ : ZMod (ℓ * ℓ)) * (v : ZMod (ℓ * ℓ)))
      = ((ℓ * ℓ : ℕ) : ZMod (ℓ * ℓ)) * ((u : ZMod (ℓ * ℓ)) * (v : ZMod (ℓ * ℓ))) := by
        rw [Nat.cast_mul]; ring
    _ = 0 := by rw [hzero, zero_mul]

private lemma card_sub_div_sq_le_of_isNice_mul_prime {m p ℓ : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hm0 : 0 < m) (hm_cop : m.Coprime p) (hnice : IsNice (m * p)) (hℓ : ℓ.Prime)
    (hℓp : ℓ * ℓ ∣ p - 1) :
    m * ((p - 1) - (p - 1) / (ℓ * ℓ)) ≤ m * p - (m * p) / ℓ := by
  let n := m * p
  rcases isNice_iff_Icc_perm.mp hnice with ⟨hn2, σ, hbij⟩
  have : NeZero n := ⟨by omega⟩
  have : NeZero m := ⟨Nat.ne_of_gt hm0⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p - 1) := ⟨by omega⟩
  have : Fact p.Prime := ⟨hp⟩
  have hℓ_dvd : ℓ ∣ p - 1 := dvd_trans (dvd_mul_right ℓ ℓ) hℓp
  have : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime hp
  obtain ⟨ξ, hξ⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf ξ = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hξ, Nat.card_eq_fintype_card, ZMod.card_units]
  have hePow_inj : Function.Injective (fun z : ZMod (p - 1) ↦ ξ ^ z.val) := by
    intro a b hab
    dsimp only at hab
    have hmod : a.val ≡ b.val [MOD p - 1] := by
      have hord_mod : a.val ≡ b.val [MOD orderOf ξ] := pow_eq_pow_iff_modEq.mp hab
      rwa [hord] at hord_mod
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hmod
    exact hmod
  have hePow_bij : Function.Bijective (fun z : ZMod (p - 1) ↦ ξ ^ z.val) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hePow_inj, by rw [ZMod.card, ZMod.card_units]⟩
  let ePow : ZMod (p - 1) ≃ (ZMod p)ˣ := Equiv.ofBijective _ hePow_bij
  let log : (ZMod p)ˣ → ZMod (p - 1) := ePow.symm
  have hlog_pow : ∀ (u : (ZMod p)ˣ) (e : ℕ), log (u ^ e) = (e : ZMod (p - 1)) * log u := by
    intro u e
    apply ePow.injective
    rw [ePow.apply_symm_apply]
    have hu : ξ ^ (log u).val = u := ePow.apply_symm_apply u
    change u ^ e = ξ ^ (((e : ZMod (p - 1)) * log u).val)
    conv_lhs => rw [← hu, ← pow_mul]
    rw [eq_comm, pow_eq_pow_iff_modEq, hord, ← ZMod.natCast_eq_natCast_iff,
      ZMod.natCast_zmod_val, Nat.cast_mul, ZMod.natCast_zmod_val, mul_comm]
  have hpn : p ∣ n := dvd_mul_left p m
  let crt := ZMod.chineseRemainder hm_cop
  have hcrt2 : ∀ y : ZMod n, (crt y).2 = ZMod.castHom hpn (ZMod p) y := by
    intro y
    let φ : ZMod n →+* ZMod p := (RingHom.snd (ZMod m) (ZMod p)).comp crt.toRingHom
    exact congrArg (fun g : ZMod n →+* ZMod p ↦ g y)
      (Subsingleton.elim φ (ZMod.castHom hpn (ZMod p)))
  let Ddom := {k : {k : ℕ // k ∈ Finset.Icc 1 n} // ¬ p ∣ k.1}
  let Dcod := {y : ZMod n // ZMod.castHom hpn (ZMod p) y ≠ 0}
  let ι : Dcod → ZMod (p - 1) := fun y ↦ log (Units.mk0 (ZMod.castHom hpn (ZMod p) y.1) y.2)
  let eIcc := iccToZModEquiv n
  have hdom_cod_iff : ∀ k : {k : ℕ // k ∈ Finset.Icc 1 n},
      ¬ p ∣ k.1 ↔ ZMod.castHom hpn (ZMod p) (eIcc k) ≠ 0 := by
    intro k
    have hcast : ZMod.castHom hpn (ZMod p) (eIcc k) = (k.1 : ZMod p) := by
      change ZMod.castHom hpn (ZMod p) (k.1 : ZMod n) = _
      rw [ZMod.castHom_apply, ZMod.cast_natCast hpn]
    rw [hcast, ne_eq, ZMod.natCast_eq_zero_iff]
  let eDomCod : Ddom ≃ Dcod :=
    { toFun := fun k ↦ ⟨eIcc k.1, (hdom_cod_iff k.1).mp k.2⟩
      invFun := fun y ↦ ⟨eIcc.symm y.1, fun hp_dvd ↦ y.2 (by
        have hy := eIcc.apply_symm_apply y.1
        have hcast : ZMod.castHom hpn (ZMod p) (eIcc (eIcc.symm y.1)) =
            ((eIcc.symm y.1).1 : ZMod p) := by
          change ZMod.castHom hpn (ZMod p) ((eIcc.symm y.1).1 : ZMod n) = _
          rw [ZMod.castHom_apply, ZMod.cast_natCast hpn]
        rw [← hy, hcast, ZMod.natCast_eq_zero_iff]
        exact hp_dvd)⟩
      left_inv := fun k ↦ Subtype.ext (eIcc.left_inv k.1)
      right_inv := fun y ↦ Subtype.ext (eIcc.right_inv y.1) }
  let x : Ddom → ZMod (p - 1) := fun k ↦ ι (eDomCod k)
  let eCodProd : Dcod ≃ ZMod m × ZMod (p - 1) :=
    { toFun := fun y ↦ ((crt y.1).1, ι y)
      invFun := fun q ↦
        ⟨crt.symm (q.1, (ePow q.2 : ZMod p)), by
          rw [← hcrt2, crt.apply_symm_apply]
          exact Units.ne_zero (ePow q.2)⟩
      left_inv := fun y ↦ by
        apply Subtype.ext
        have h2 : ((ePow (ι y) : (ZMod p)ˣ) : ZMod p) = ZMod.castHom hpn (ZMod p) y.1 := by
          simp only [ι, log, ePow.apply_symm_apply, Units.val_mk0]
        have hpair : ((crt y.1).1, ((ePow (ι y) : (ZMod p)ˣ) : ZMod p)) = crt y.1 := by
          apply Prod.ext
          · rfl
          · rw [h2, hcrt2]
        dsimp only
        rw [hpair, crt.symm_apply_apply]
      right_inv := fun q ↦ by
        ext
        · dsimp only
          rw [crt.apply_symm_apply]
        · have h2 : ZMod.castHom hpn (ZMod p) (crt.symm (q.1, (ePow q.2 : ZMod p))) =
              (ePow q.2 : ZMod p) := by
            rw [← hcrt2, crt.apply_symm_apply]
          dsimp only [ι, log]
          simp only [h2, Units.mk0_val, ePow.symm_apply_apply] }
  have hcard_cod : ∀ P : ZMod (p - 1) → Prop, [DecidablePred P] →
      (Finset.univ.filter (fun y : Dcod ↦ P (ι y))).card =
        m * (Finset.univ.filter P).card := by
    intro P _
    simpa [ZMod.card] using
      card_filter_equiv_prod eCodProd (fun y : Dcod ↦ P (ι y)) P (fun _ ↦ Iff.rfl)
  have hcard_dom : ∀ P : ZMod (p - 1) → Prop, [DecidablePred P] →
      (Finset.univ.filter (fun k : Ddom ↦ P (x k))).card =
        m * (Finset.univ.filter P).card := by
    intro P _
    rw [card_filter_equiv eDomCod (fun k : Ddom ↦ P (x k)) (fun y : Dcod ↦ P (ι y))
      (fun _ ↦ Iff.rfl), hcard_cod P]
  let f : {k : ℕ // k ∈ Finset.Icc 1 n} ≃ ZMod n := Equiv.ofBijective _ hbij
  have hf_cod : ∀ k : Ddom, ZMod.castHom hpn (ZMod p) (f k.1) ≠ 0 := by
    intro k
    have hcast : ZMod.castHom hpn (ZMod p) (f k.1) = (k.1.1 : ZMod p) ^ (σ k.1).1 := by
      change ZMod.castHom hpn (ZMod p) ((k.1.1 ^ (σ k.1).1 : ℕ) : ZMod n) = _
      rw [ZMod.castHom_apply, ZMod.cast_natCast hpn, Nat.cast_pow]
    rw [hcast]
    apply pow_ne_zero
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact k.2
  have hf_dom : ∀ y : Dcod, ¬ p ∣ (f.symm y.1).1 := by
    intro y hp_dvd
    have hcast : ZMod.castHom hpn (ZMod p) (f (f.symm y.1)) =
        ((f.symm y.1).1 : ZMod p) ^ (σ (f.symm y.1)).1 := by
      change ZMod.castHom hpn (ZMod p)
        (((f.symm y.1).1 ^ (σ (f.symm y.1)).1 : ℕ) : ZMod n) = _
      rw [ZMod.castHom_apply, ZMod.cast_natCast hpn, Nat.cast_pow]
    rw [f.apply_symm_apply] at hcast
    have h0 : ((f.symm y.1).1 : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hp_dvd
    have hσ_pos : 1 ≤ (σ (f.symm y.1)).1 := (Finset.mem_Icc.mp (σ (f.symm y.1)).2).1
    rw [h0, zero_pow (by omega)] at hcast
    exact y.2 hcast
  let fDom : Ddom ≃ Dcod :=
    { toFun := fun k ↦ ⟨f k.1, hf_cod k⟩
      invFun := fun y ↦ ⟨f.symm y.1, hf_dom y⟩
      left_inv := fun k ↦ Subtype.ext (f.left_inv k.1)
      right_inv := fun y ↦ Subtype.ext (f.right_inv y.1) }
  have hlog_eq : ∀ k : Ddom,
      ι (fDom k) = ((σ k.1).1 : ZMod (p - 1)) * x k := by
    intro k
    have hunit :
        Units.mk0 (ZMod.castHom hpn (ZMod p) (fDom k).1) (fDom k).2 =
          (Units.mk0 (ZMod.castHom hpn (ZMod p) (eDomCod k).1) (eDomCod k).2) ^ (σ k.1).1 := by
      ext
      rw [Units.val_mk0, Units.val_pow_eq_pow_val, Units.val_mk0]
      have h1 : ZMod.castHom hpn (ZMod p) (fDom k).1 = (k.1.1 : ZMod p) ^ (σ k.1).1 := by
        change ZMod.castHom hpn (ZMod p) ((k.1.1 ^ (σ k.1).1 : ℕ) : ZMod n) = _
        rw [ZMod.castHom_apply, ZMod.cast_natCast hpn, Nat.cast_pow]
      have h2 : ZMod.castHom hpn (ZMod p) (eDomCod k).1 = (k.1.1 : ZMod p) := by
        change ZMod.castHom hpn (ZMod p) (k.1.1 : ZMod n) = _
        rw [ZMod.castHom_apply, ZMod.cast_natCast hpn]
      rw [h1, h2]
    change log (Units.mk0 (ZMod.castHom hpn (ZMod p) (fDom k).1) (fDom k).2) =
      ((σ k.1).1 : ZMod (p - 1)) * x k
    rw [hunit, hlog_pow]
  let A₀ : Finset Ddom := Finset.univ.filter (fun k ↦ ¬ ℓ ∣ (x k).val)
  let B₀ : Finset Dcod := Finset.univ.filter (fun y ↦ ¬ ℓ ∣ (ι y).val)
  have hB₀_sub : Finset.univ.filter (fun k : Ddom ↦ fDom k ∈ B₀) ⊆ A₀ := by
    intro k hk
    rw [Finset.mem_filter] at hk
    have hnot : ¬ ℓ ∣ (ι (fDom k)).val := (Finset.mem_filter.mp hk.2).2
    rw [hlog_eq k] at hnot
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun hℓx ↦ hnot ?_⟩
    rw [mul_comm ((σ k.1).1 : ZMod (p - 1)) (x k)]
    exact dvd_mul_val_of_dvd_left hℓ_dvd (x k) ((σ k.1).1 : ZMod (p - 1)) hℓx
  have hB₀_card : (Finset.univ.filter (fun k : Ddom ↦ fDom k ∈ B₀)).card = A₀.card := by
    rw [card_filter_equiv fDom _ (fun y : Dcod ↦ y ∈ B₀) (fun _ ↦ Iff.rfl)]
    have hB₀_f : (Finset.univ.filter (fun y : Dcod ↦ y ∈ B₀)).card = B₀.card := by simp
    have hA₀_c : A₀.card = m * (Finset.univ.filter (fun z : ZMod (p - 1) ↦ ¬ ℓ ∣ z.val)).card :=
      hcard_dom (fun z : ZMod (p - 1) ↦ ¬ ℓ ∣ z.val)
    have hB₀_c : B₀.card = m * (Finset.univ.filter (fun z : ZMod (p - 1) ↦ ¬ ℓ ∣ z.val)).card :=
      hcard_cod (fun z : ZMod (p - 1) ↦ ¬ ℓ ∣ z.val)
    omega
  have hB₀_eq : Finset.univ.filter (fun k : Ddom ↦ fDom k ∈ B₀) = A₀ :=
    Finset.eq_of_subset_of_card_le hB₀_sub (le_of_eq hB₀_card.symm)
  have hσ_dvd_iff : ∀ k : Ddom,
      ℓ ∣ (((σ k.1).1 : ZMod (p - 1)).val) ↔ ℓ ∣ (σ k.1).1 := by
    intro k
    have : NeZero ℓ := ⟨hℓ.ne_zero⟩
    rw [← zmod_castHom_eq_zero_iff_dvd hℓ_dvd, ZMod.castHom_apply, ZMod.cast_natCast hℓ_dvd,
      ZMod.natCast_eq_zero_iff]
  have hA₀_not_dvd : ∀ k ∈ A₀, ¬ ℓ ∣ (σ k.1).1 := by
    intro k hk hℓσ
    rw [← hB₀_eq, Finset.mem_filter] at hk
    have hnot : ¬ ℓ ∣ (ι (fDom k)).val := (Finset.mem_filter.mp hk.2).2
    rw [hlog_eq k] at hnot
    exact hnot (dvd_mul_val_of_dvd_left hℓ_dvd _ _ ((hσ_dvd_iff k).mpr hℓσ))
  let A₁ : Finset Ddom := Finset.univ.filter (fun k ↦ ℓ ∣ (x k).val ∧ ¬ ℓ * ℓ ∣ (x k).val)
  let B₁ : Finset Dcod := Finset.univ.filter (fun y ↦ ℓ ∣ (ι y).val ∧ ¬ ℓ * ℓ ∣ (ι y).val)
  have hB₁_sub : Finset.univ.filter (fun k : Ddom ↦ fDom k ∈ B₁) ⊆ A₁ := by
    intro k hk
    rw [Finset.mem_filter] at hk
    have hy := (Finset.mem_filter.mp hk.2).2
    have hℓx : ℓ ∣ (x k).val := by
      by_contra hnot
      have hk_A₀ : k ∈ A₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
      rw [← hB₀_eq, Finset.mem_filter] at hk_A₀
      exact (Finset.mem_filter.mp hk_A₀.2).2 hy.1
    have hnot_ℓ₂ : ¬ ℓ * ℓ ∣ (x k).val := by
      intro hℓ₂
      apply hy.2
      rw [hlog_eq k, mul_comm ((σ k.1).1 : ZMod (p - 1)) (x k)]
      exact dvd_mul_val_of_dvd_left hℓp (x k) ((σ k.1).1 : ZMod (p - 1)) hℓ₂
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓx, hnot_ℓ₂⟩
  have hB₁_card : (Finset.univ.filter (fun k : Ddom ↦ fDom k ∈ B₁)).card = A₁.card := by
    rw [card_filter_equiv fDom _ (fun y : Dcod ↦ y ∈ B₁) (fun _ ↦ Iff.rfl)]
    have hB₁_f : (Finset.univ.filter (fun y : Dcod ↦ y ∈ B₁)).card = B₁.card := by simp
    have hA₁_c : A₁.card =
        m * (Finset.univ.filter (fun z : ZMod (p - 1) ↦ ℓ ∣ z.val ∧ ¬ ℓ * ℓ ∣ z.val)).card :=
      hcard_dom (fun z : ZMod (p - 1) ↦ ℓ ∣ z.val ∧ ¬ ℓ * ℓ ∣ z.val)
    have hB₁_c : B₁.card =
        m * (Finset.univ.filter (fun z : ZMod (p - 1) ↦ ℓ ∣ z.val ∧ ¬ ℓ * ℓ ∣ z.val)).card :=
      hcard_cod (fun z : ZMod (p - 1) ↦ ℓ ∣ z.val ∧ ¬ ℓ * ℓ ∣ z.val)
    omega
  have hB₁_eq : Finset.univ.filter (fun k : Ddom ↦ fDom k ∈ B₁) = A₁ :=
    Finset.eq_of_subset_of_card_le hB₁_sub (le_of_eq hB₁_card.symm)
  have hA₁_not_dvd : ∀ k ∈ A₁, ¬ ℓ ∣ (σ k.1).1 := by
    intro k hk hℓσ
    have hk_A₁ := (Finset.mem_filter.mp hk).2
    rw [← hB₁_eq, Finset.mem_filter] at hk
    have hy := (Finset.mem_filter.mp hk.2).2
    apply hy.2
    rw [hlog_eq k]
    exact sq_dvd_mul_val_of_dvd_both hℓp _ _ ((hσ_dvd_iff k).mpr hℓσ) hk_A₁.1
  let A := Finset.univ.filter (fun k : Ddom ↦ ¬ ℓ * ℓ ∣ (x k).val)
  have hA_not_dvd : ∀ k ∈ A, ¬ ℓ ∣ (σ k.1).1 := by
    intro k hk
    rw [Finset.mem_filter] at hk
    by_cases hℓx : ℓ ∣ (x k).val
    · exact hA₁_not_dvd k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓx, hk.2⟩)
    · exact hA₀_not_dvd k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓx⟩)
  have hA_card : A.card = m * ((p - 1) - (p - 1) / (ℓ * ℓ)) := by
    rw [hcard_dom (fun z : ZMod (p - 1) ↦ ¬ ℓ * ℓ ∣ z.val),
      card_zmod_not_dvd_val (p - 1) (ℓ * ℓ) hℓp]
  have hA_le_rhs :
      A.card ≤
        ((Finset.univ : Finset {k : ℕ // k ∈ Finset.Icc 1 n}).filter
          (fun k ↦ ¬ ℓ ∣ (σ k).1)).card := by
    refine Finset.card_le_card_of_injOn (fun k : Ddom ↦ k.1) (fun k hk ↦ ?_)
      (fun k₁ _ k₂ _ h ↦ Subtype.ext h)
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA_not_dvd k hk⟩)
  have hrhs_card :
      ((Finset.univ : Finset {k : ℕ // k ∈ Finset.Icc 1 n}).filter (fun k ↦ ¬ ℓ ∣ (σ k).1)).card =
        m * p - m * p / ℓ := by
    rw [card_filter_equiv σ _ (fun k : {k : ℕ // k ∈ Finset.Icc 1 n} ↦ ¬ ℓ ∣ k.1)
      (fun _ ↦ Iff.rfl), card_icc_not_dvd n ℓ hℓ.pos]
  omega

/-- If `p ≥ 5` is prime and `2 * p` is nice, then `p - 1` is squarefree. -/
theorem squarefree_sub_one_of_two_mul_prime_isNice {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hnice : IsNice (2 * p)) : Squarefree (p - 1) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro ℓ hℓ hℓp
  have h2cop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have hle := card_sub_div_sq_le_of_isNice_mul_prime hp hp5 (by omega) h2cop hnice hℓ hℓp
  rcases hℓp with ⟨c, hc⟩
  have hc1 : 1 ≤ c := by
    rcases c with _ | c
    · simp at hc; omega
    · omega
  have hp_eq : p = ℓ * ℓ * c + 1 := by omega
  have hdiv_sq : (p - 1) / (ℓ * ℓ) = c := by
    rw [hc, Nat.mul_div_cancel_left c (Nat.mul_pos hℓ.pos hℓ.pos)]
  rw [hdiv_sq, hc] at hle
  by_cases hℓ2 : ℓ = 2
  · subst hℓ2
    have h2p_eq : 2 * p = 8 * c + 2 := by omega
    have hdiv2 : (2 * p) / 2 = 4 * c + 1 := by omega
    rw [hdiv2, h2p_eq] at hle
    omega
  · have hℓ3 : 3 ≤ ℓ := by have := hℓ.two_le; omega
    have h2p_eq : 2 * p = ℓ * (2 * ℓ * c) + 2 := by rw [hp_eq]; ring
    have hdiv_ℓ : (2 * p) / ℓ = 2 * ℓ * c := by
      rw [h2p_eq, Nat.mul_add_div hℓ.pos, Nat.div_eq_of_lt (by omega : 2 < ℓ), add_zero]
    rw [hdiv_ℓ] at hle
    set A := ℓ * ℓ * c
    set B := ℓ * c
    have h3c_B : 3 * c ≤ B := Nat.mul_le_mul_right c hℓ3
    have hB_A : B ≤ A := by
      simpa [A, B, mul_assoc] using Nat.mul_le_mul_right (ℓ * c) (by omega : 1 ≤ ℓ)
    have h2p_val : 2 * p = 2 * A + 2 := by rw [hp_eq]; ring
    rw [h2p_val, show 2 * ℓ * c = 2 * B by rw [mul_assoc]] at hle
    omega

/-- If `p ≥ 7` is prime and `p` is nice, then `4` does not divide `p - 1`. -/
theorem not_four_dvd_sub_one_of_odd_prime_isNice {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (hnice : IsNice p) : ¬ (4 ∣ p - 1) := by
  intro h4
  have hnice' : IsNice (1 * p) := by simpa using hnice
  have hle := card_sub_div_sq_le_of_isNice_mul_prime hp (by omega) (by omega)
    (Nat.coprime_one_left p) hnice' Nat.prime_two (by simpa using h4)
  rcases h4 with ⟨c, hc⟩
  have hc2 : 2 ≤ c := by omega
  have hp_eq : p = 4 * c + 1 := by omega
  have hdiv4 : (p - 1) / (2 * 2) = c := by
    rw [hc, show (2 * 2) = 4 by rfl, Nat.mul_div_cancel_left c (by decide)]
  have hdiv2 : (1 * p) / 2 = 2 * c := by rw [one_mul, hp_eq]; omega
  rw [hdiv4, hdiv2, one_mul, hc] at hle
  omega

/-- If `p ≥ 5` is prime and `p` is nice, then `(p - 1) / 2` is squarefree. -/
theorem squarefree_sub_one_div_two_of_prime_isNice {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hnice : IsNice p) : Squarefree ((p - 1) / 2) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro ℓ hℓ hℓ_div
  rcases hp.odd_of_ne_two (by omega) with ⟨t, rfl⟩
  have ht_eq : (2 * t + 1 - 1) / 2 = t := by omega
  rw [ht_eq] at hℓ_div
  by_cases hℓ2 : ℓ = 2
  · subst hℓ2
    rcases hℓ_div with ⟨c, hc⟩
    have hc1 : 1 ≤ c := by
      rcases c with _ | c
      · simp at hc; omega
      · omega
    have h7 : 7 ≤ 2 * t + 1 := by omega
    have h4 : 4 ∣ 2 * t + 1 - 1 := ⟨2 * c, by omega⟩
    exact not_four_dvd_sub_one_of_odd_prime_isNice hp h7 hnice h4
  · have hℓ3 : 3 ≤ ℓ := by have := hℓ.two_le; omega
    have hℓp : ℓ * ℓ ∣ 2 * t + 1 - 1 := by
      rcases hℓ_div with ⟨c, hc⟩
      exact ⟨2 * c, by rw [show 2 * t + 1 - 1 = 2 * t by omega, hc]; ring⟩
    have hnice' : IsNice (1 * (2 * t + 1)) := by simpa using hnice
    have hle := card_sub_div_sq_le_of_isNice_mul_prime hp hp5 (by omega)
      (Nat.coprime_one_left _) hnice' hℓ hℓp
    rcases hℓp with ⟨c, hc⟩
    have hc1 : 1 ≤ c := by
      rcases c with _ | c
      · simp at hc; omega
      · omega
    have hp_eq : 2 * t + 1 = ℓ * ℓ * c + 1 := by omega
    have hdiv_sq : (2 * t + 1 - 1) / (ℓ * ℓ) = c := by
      rw [hc, Nat.mul_div_cancel_left c (Nat.mul_pos hℓ.pos hℓ.pos)]
    have hdiv_ℓ : (1 * (2 * t + 1)) / ℓ = ℓ * c := by
      rw [one_mul, hp_eq, show ℓ * ℓ * c + 1 = ℓ * (ℓ * c) + 1 by ring,
        Nat.mul_add_div hℓ.pos, Nat.div_eq_of_lt (by omega : 1 < ℓ), add_zero]
    rw [hdiv_sq, hdiv_ℓ, one_mul, hc] at hle
    set A := ℓ * ℓ * c
    set B := ℓ * c
    have h3c_B : 3 * c ≤ B := Nat.mul_le_mul_right c hℓ3
    have hB_A : B ≤ A := by
      simpa [A, B, mul_assoc] using Nat.mul_le_mul_right (ℓ * c) (by omega : 1 ≤ ℓ)
    rw [hp_eq, one_mul] at hle
    omega

end Papers.arxiv_2609_20208
