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

public import Papers.arxiv_2609_20208.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Sufficiency of Safe Primes for Odd Nice Integers

This module proves the sufficiency direction of Theorem 1.1 (, citing
Theorem 1.1 of `MR3786640`) in `arXiv:2609.20208`: every safe prime `p = 2 * q + 1` is nice.

The base case `q = 2` (`p = 5`) follows from `isNice_five`. For an odd prime `q = 2 * t + 1`
with `t ≥ 1`, we construct an explicit permutation of `{1, ..., p}` via the Chinese remainder
decomposition `ZMod (2 * q) ≃+* ZMod 2 × ZMod q` and primitive roots modulo `p` and `q`, proving
the result under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_20208.isNice_of_isSafePrime`: every safe prime is nice.

## Source correspondence

* Sufficiency direction of Theorem 1.1: `main.tex`
  (Section 1, lines 126--129, , citing Theorem 1.1 of `MR3786640`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_20208

open PaperLib

/-! ### Auxiliary shift maps on `Fin (2 * t)` -/

private def fOne (t : ℕ) (k : Fin (2 * t)) : ZMod (2 * t) :=
  if k.1 < t then (k.1 : ZMod (2 * t)) else (k.1 + 1 : ZMod (2 * t))

private def fTwo (t : ℕ) (k : Fin (2 * t)) : ZMod (2 * t) :=
  if k.1 < t then (k.1 + 1 : ZMod (2 * t)) else (k.1 : ZMod (2 * t))

private lemma fOne_ne_t {t : ℕ} (ht : 1 ≤ t) (k : Fin (2 * t)) :
    fOne t k ≠ (t : ZMod (2 * t)) := by
  have : NeZero (2 * t) := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val h
  simp only [fOne] at hv
  split_ifs at hv with hk
  · rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    omega
  · by_cases hk1 : k.1 + 1 < 2 * t
    · have hcast : ((k.1 : ZMod (2 * t)) + 1) = ((k.1 + 1 : ℕ) : ZMod (2 * t)) := by
        push_cast; rfl
      rw [hcast, ZMod.val_natCast_of_lt hk1, ZMod.val_natCast_of_lt (by omega)] at hv
      omega
    · have hk_eq : k.1 + 1 = 2 * t := by omega
      have hcast : ((k.1 : ZMod (2 * t)) + 1) = 0 := by
        calc ((k.1 : ZMod (2 * t)) + 1)
            = ((k.1 + 1 : ℕ) : ZMod (2 * t)) := by push_cast; rfl
          _ = ((2 * t : ℕ) : ZMod (2 * t)) := by rw [hk_eq]
          _ = 0 := ZMod.natCast_self (2 * t)
      rw [hcast, ZMod.val_zero, ZMod.val_natCast_of_lt (by omega)] at hv
      omega

private lemma fOne_last {t : ℕ} (ht : 1 ≤ t) :
    fOne t ⟨2 * t - 1, by omega⟩ = 0 := by
  simp only [fOne, show ¬ (2 * t - 1 < t) by omega, ↓reduceIte]
  calc (((2 * t - 1 : ℕ) : ZMod (2 * t)) + 1)
      = ((2 * t - 1 + 1 : ℕ) : ZMod (2 * t)) := by push_cast; rfl
    _ = ((2 * t : ℕ) : ZMod (2 * t)) := by congr 1; omega
    _ = 0 := ZMod.natCast_self (2 * t)

private lemma fOne_injOn {t : ℕ} (ht : 1 ≤ t) {k₁ k₂ : Fin (2 * t)}
    (h₁ : k₁.1 ≠ 2 * t - 1) (h₂ : k₂.1 ≠ 2 * t - 1)
    (heq : fOne t k₁ = fOne t k₂) : k₁ = k₂ := by
  have : NeZero (2 * t) := ⟨by omega⟩
  have hv := congrArg ZMod.val heq
  have val_lt_eq (k : Fin (2 * t)) (hk_last : k.1 ≠ 2 * t - 1) :
      (fOne t k).val = if k.1 < t then k.1 else k.1 + 1 := by
    simp only [fOne]
    split_ifs with hk
    · exact ZMod.val_natCast_of_lt (by omega)
    · have hcast : ((k.1 : ZMod (2 * t)) + 1) = ((k.1 + 1 : ℕ) : ZMod (2 * t)) := by
        push_cast; rfl
      rw [hcast, ZMod.val_natCast_of_lt (by omega)]
  rw [val_lt_eq k₁ h₁, val_lt_eq k₂ h₂] at hv
  apply Fin.ext
  split_ifs at hv <;> omega

private lemma fTwo_ne_zero {t : ℕ} (ht : 1 ≤ t) (k : Fin (2 * t)) :
    fTwo t k ≠ 0 := by
  have : NeZero (2 * t) := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_zero] at hv
  simp only [fTwo] at hv
  split_ifs at hv with hk
  · have hcast : ((k.1 : ZMod (2 * t)) + 1) = ((k.1 + 1 : ℕ) : ZMod (2 * t)) := by
      push_cast; rfl
    rw [hcast, ZMod.val_natCast_of_lt (by omega)] at hv
    omega
  · rw [ZMod.val_natCast_of_lt (by omega)] at hv
    omega

private lemma fTwo_at_t {t : ℕ} (ht : 1 ≤ t) :
    fTwo t ⟨t, by omega⟩ = (t : ZMod (2 * t)) := by
  simp [fTwo]

private lemma fTwo_injOn {t : ℕ} (ht : 1 ≤ t) {k₁ k₂ : Fin (2 * t)}
    (h₁ : k₁.1 ≠ t) (h₂ : k₂.1 ≠ t)
    (heq : fTwo t k₁ = fTwo t k₂) : k₁ = k₂ := by
  have : NeZero (2 * t) := ⟨by omega⟩
  have hv := congrArg ZMod.val heq
  have val_eq (k : Fin (2 * t)) :
      (fTwo t k).val = if k.1 < t then k.1 + 1 else k.1 := by
    simp only [fTwo]
    split_ifs with hk
    · have hcast : ((k.1 : ZMod (2 * t)) + 1) = ((k.1 + 1 : ℕ) : ZMod (2 * t)) := by
        push_cast; rfl
      rw [hcast, ZMod.val_natCast_of_lt (by omega)]
    · exact ZMod.val_natCast_of_lt (by omega)
  rw [val_eq k₁, val_eq k₂] at hv
  apply Fin.ext
  split_ifs at hv <;> omega

private lemma add_fOne_inj {t : ℕ} (ht : 1 ≤ t) :
    Function.Injective (fun k : Fin (2 * t) ↦ (k.1 : ZMod (2 * t)) + fOne t k) := by
  have : NeZero (2 * t) := ⟨by omega⟩
  have val_eq (k : Fin (2 * t)) :
      ((k.1 : ZMod (2 * t)) + fOne t k).val =
        if k.1 < t then 2 * k.1 else 2 * (k.1 - t) + 1 := by
    simp only [fOne]
    split_ifs with hk
    · have hcast : (k.1 : ZMod (2 * t)) + (k.1 : ZMod (2 * t)) =
          ((2 * k.1 : ℕ) : ZMod (2 * t)) := by
        push_cast; ring
      rw [hcast, ZMod.val_natCast_of_lt (by omega)]
    · have hcast : (k.1 : ZMod (2 * t)) + ((k.1 : ZMod (2 * t)) + 1) =
          ((2 * t + (2 * (k.1 - t) + 1) : ℕ) : ZMod (2 * t)) := by
        have hdecomp : 2 * t + (2 * (k.1 - t) + 1) = k.1 + (k.1 + 1) := by omega
        rw [hdecomp]
        push_cast
        ring
      have hzero : ((2 * t + (2 * (k.1 - t) + 1) : ℕ) : ZMod (2 * t)) =
          ((2 * (k.1 - t) + 1 : ℕ) : ZMod (2 * t)) := by
        push_cast
        rw [show ((2 : ZMod (2 * t)) * t) = ((2 * t : ℕ) : ZMod (2 * t)) by push_cast; rfl,
          ZMod.natCast_self, zero_add]
      rw [hcast, hzero, ZMod.val_natCast_of_lt (by omega)]
  intro k₁ k₂ h
  have hv := congrArg ZMod.val h
  rw [val_eq k₁, val_eq k₂] at hv
  apply Fin.ext
  split_ifs at hv <;> omega

private lemma add_fTwo_inj {t : ℕ} (ht : 1 ≤ t) :
    Function.Injective (fun k : Fin (2 * t) ↦ (k.1 : ZMod (2 * t)) + fTwo t k) := by
  have : NeZero (2 * t) := ⟨by omega⟩
  have val_eq (k : Fin (2 * t)) :
      ((k.1 : ZMod (2 * t)) + fTwo t k).val =
        if k.1 < t then 2 * k.1 + 1 else 2 * (k.1 - t) := by
    simp only [fTwo]
    split_ifs with hk
    · have hcast : (k.1 : ZMod (2 * t)) + ((k.1 : ZMod (2 * t)) + 1) =
          ((2 * k.1 + 1 : ℕ) : ZMod (2 * t)) := by
        push_cast; ring
      rw [hcast, ZMod.val_natCast_of_lt (by omega)]
    · have hcast : (k.1 : ZMod (2 * t)) + (k.1 : ZMod (2 * t)) =
          ((2 * t + 2 * (k.1 - t) : ℕ) : ZMod (2 * t)) := by
        have hdecomp : 2 * t + 2 * (k.1 - t) = k.1 + k.1 := by omega
        rw [hdecomp]
        push_cast
        ring
      have hzero : ((2 * t + 2 * (k.1 - t) : ℕ) : ZMod (2 * t)) =
          ((2 * (k.1 - t) : ℕ) : ZMod (2 * t)) := by
        push_cast
        rw [show ((2 : ZMod (2 * t)) * t) = ((2 * t : ℕ) : ZMod (2 * t)) by push_cast; rfl,
          ZMod.natCast_self, zero_add]
      rw [hcast, hzero, ZMod.val_natCast_of_lt (by omega)]
  intro k₁ k₂ h
  have hv := congrArg ZMod.val h
  rw [val_eq k₁, val_eq k₂] at hv
  apply Fin.ext
  split_ifs at hv <;> omega

/-! ### Generators, CRT lifting, and the safe prime construction -/

private lemma exists_generator_zmod_prime {m : ℕ} (hm : m.Prime) :
    ∃ g : (ZMod m)ˣ, orderOf g = m - 1 := by
  have : Fact m.Prime := ⟨hm⟩
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (ZMod.isCyclic_units_prime hm)
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at hg
  exact ⟨g, hg⟩

private lemma unit_pow_half_eq_neg_one {q t : ℕ} (hq : q.Prime) (ht : 1 ≤ t)
    {γ : (ZMod q)ˣ} (hγ : orderOf γ = 2 * t) :
    ((γ ^ t : (ZMod q)ˣ) : ZMod q) = -1 := by
  have : Fact q.Prime := ⟨hq⟩
  set x : ZMod q := ((γ ^ t : (ZMod q)ˣ) : ZMod q)
  have hx2 : x ^ 2 = 1 := by
    have hpow : (γ ^ t) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, ← hγ, pow_orderOf_eq_one]
    have := congrArg (fun u : (ZMod q)ˣ ↦ (u : ZMod q)) hpow
    simpa [x] using this
  have hfac : (x - 1) * (x + 1) = 0 := by linear_combination hx2
  rcases mul_eq_zero.mp hfac with hx1 | hxneg
  · exfalso
    have hx_eq : x = 1 := sub_eq_zero.mp hx1
    have hgt : γ ^ t = 1 := Units.ext hx_eq
    have hdvd : 2 * t ∣ t := hγ ▸ orderOf_dvd_iff_pow_eq_one.mpr hgt
    have hle : 2 * t ≤ t := Nat.le_of_dvd ht hdvd
    omega
  · exact eq_neg_of_add_eq_zero_left hxneg

private lemma zmod_unit_pow_inj {q n : ℕ} {γ : (ZMod q)ˣ} (hn : 1 ≤ n)
    (hγ : orderOf γ = n) :
    Function.Injective (fun r : ZMod n ↦ ((γ ^ r.val : (ZMod q)ˣ) : ZMod q)) := by
  have : NeZero n := ⟨by omega⟩
  intro r₁ r₂ h
  have hu : γ ^ r₁.val = γ ^ r₂.val := Units.ext h
  rw [pow_inj_mod, hγ, Nat.mod_eq_of_lt (ZMod.val_lt r₁),
    Nat.mod_eq_of_lt (ZMod.val_lt r₂)] at hu
  exact ZMod.val_injective n hu

private lemma zmod_fin_pow_inj {q n : ℕ} {γ : (ZMod q)ˣ} (hγ : orderOf γ = n) :
    Function.Injective (fun k : Fin n ↦ ((γ ^ k.1 : (ZMod q)ˣ) : ZMod q)) := by
  intro k₁ k₂ h
  have hu : γ ^ k₁.1 = γ ^ k₂.1 := Units.ext h
  rw [pow_inj_mod, hγ, Nat.mod_eq_of_lt k₁.2, Nat.mod_eq_of_lt k₂.2] at hu
  exact Fin.ext hu

private lemma zmod_unit_pow_mul {q n : ℕ} {γ : (ZMod q)ˣ} (hn : 1 ≤ n)
    (hγ : orderOf γ = n) (k : Fin n) (r : ZMod n) :
    (γ : ZMod q) ^ k.1 * (γ : ZMod q) ^ r.val =
      (γ : ZMod q) ^ ((k.1 : ZMod n) + r).val := by
  have : NeZero n := ⟨by omega⟩
  have hcast : ((k.1 + r.val : ℕ) : ZMod n) = (k.1 : ZMod n) + r := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  have hmod : (k.1 + r.val) % n = ((k.1 : ZMod n) + r).val := by
    rw [← ZMod.val_natCast, hcast]
  have hpow : γ ^ (k.1 + r.val) = γ ^ ((k.1 : ZMod n) + r).val := by
    rw [pow_inj_mod, hγ, hmod, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
    ← Units.val_mul, ← pow_add, hpow]

private def lift2q (q : ℕ) (x : ZMod (2 * q)) : ℕ :=
  if x = 0 then 2 * q else x.val

private lemma lift2q_pos {q : ℕ} (hq : 1 ≤ q) (x : ZMod (2 * q)) :
    1 ≤ lift2q q x := by
  have : NeZero (2 * q) := ⟨by omega⟩
  dsimp [lift2q]
  split_ifs with hx
  · omega
  · have h0 : x.val ≠ 0 := fun h ↦ hx (by rw [← ZMod.natCast_zmod_val x, h, Nat.cast_zero])
    omega

private lemma lift2q_le {q : ℕ} (hq : 1 ≤ q) (x : ZMod (2 * q)) :
    lift2q q x ≤ 2 * q := by
  have : NeZero (2 * q) := ⟨by omega⟩
  dsimp [lift2q]
  split_ifs with hx
  · exact le_rfl
  · exact (ZMod.val_lt x).le

private lemma lift2q_cast {q : ℕ} (hq : 1 ≤ q) (x : ZMod (2 * q)) :
    (lift2q q x : ZMod (2 * q)) = x := by
  have : NeZero (2 * q) := ⟨by omega⟩
  dsimp [lift2q]
  split_ifs with hx
  · rw [hx, ZMod.natCast_self]
  · exact ZMod.natCast_zmod_val x

private lemma lift2q_inj {q : ℕ} (hq : 1 ≤ q) :
    Function.Injective (lift2q q) := by
  intro x y h
  have := congrArg (fun n : ℕ ↦ (n : ZMod (2 * q))) h
  simpa only [lift2q_cast hq] using this

private lemma crt_lift2q_fst {q : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime 2 q)
    (b : ZMod 2) (u : ZMod q) :
    (lift2q q ((ZMod.chineseRemainder hcop).symm (b, u)) : ZMod 2) = b := by
  let crt := ZMod.chineseRemainder hcop
  set n := lift2q q (crt.symm (b, u))
  have hpair : ((n : ZMod 2), (n : ZMod q)) = (b, u) := by
    have hcast : ((n : ZMod 2), (n : ZMod q)) = (n : ZMod 2 × ZMod q) := rfl
    rw [hcast, ← map_natCast crt n, lift2q_cast hq, crt.apply_symm_apply]
  exact congrArg Prod.fst hpair

private lemma crt_lift2q_snd {q : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime 2 q)
    (b : ZMod 2) (u : ZMod q) :
    (lift2q q ((ZMod.chineseRemainder hcop).symm (b, u)) : ZMod q) = u := by
  let crt := ZMod.chineseRemainder hcop
  set n := lift2q q (crt.symm (b, u))
  have hpair : ((n : ZMod 2), (n : ZMod q)) = (b, u) := by
    have hcast : ((n : ZMod 2), (n : ZMod q)) = (n : ZMod 2 × ZMod q) := rfl
    rw [hcast, ← map_natCast crt n, lift2q_cast hq, crt.apply_symm_apply]
  exact congrArg Prod.snd hpair

private abbrev SafeIdx (t : ℕ) := Option (Fin 2 ⊕ Fin (2 * t) ⊕ Fin (2 * t))

private abbrev IccSet (p : ℕ) := {k : ℕ // k ∈ Finset.Icc 1 p}

private lemma safeIdx_card (t : ℕ) :
    Fintype.card (SafeIdx t) = 2 * (2 * t + 1) + 1 := by
  simp only [SafeIdx, Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
  omega

private lemma icc_card (p : ℕ) (hp : 1 ≤ p) :
    Fintype.card (IccSet p) = p := by
  rw [Fintype.card_coe, Nat.card_Icc]
  omega

private lemma isNice_of_safe_odd {p q t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ht : 1 ≤ t) (hq_eq : q = 2 * t + 1) (hp_eq : p = 2 * q + 1) :
    IsNice p := by
  have : NeZero (2 * t) := ⟨by omega⟩
  have : NeZero q := ⟨by omega⟩
  have : NeZero (2 * q) := ⟨by omega⟩
  have : NeZero p := ⟨by omega⟩
  have : Fact q.Prime := ⟨hq⟩
  have : Fact p.Prime := ⟨hp⟩
  have hcop : Nat.Coprime 2 q := Nat.coprime_two_left.mpr ⟨t, hq_eq⟩
  let crt := ZMod.chineseRemainder hcop
  obtain ⟨ξ, hξ⟩ := exists_generator_zmod_prime hp
  have hξ_ord : orderOf ξ = 2 * q := by rw [hξ, hp_eq]; omega
  obtain ⟨γ, hγ⟩ := exists_generator_zmod_prime hq
  have hγ_ord : orderOf γ = 2 * t := by rw [hγ, hq_eq]; omega
  have hγ_t : ((γ ^ t : (ZMod q)ˣ) : ZMod q) = -1 :=
    unit_pow_half_eq_neg_one hq ht hγ_ord
  let unitPow : ZMod 2 × ZMod q → (ZMod p)ˣ := fun c ↦ ξ ^ (crt.symm c).val
  have unitPow_inj : Function.Injective unitPow := by
    intro c₁ c₂ h
    dsimp [unitPow] at h
    rw [pow_inj_mod, hξ_ord, Nat.mod_eq_of_lt (ZMod.val_lt _),
      Nat.mod_eq_of_lt (ZMod.val_lt _)] at h
    exact crt.symm.injective (ZMod.val_injective (2 * q) h)
  have unitPow_pow : ∀ (c : ZMod 2 × ZMod q) (m : ℕ),
      unitPow c ^ m = unitPow (c.1 * (m : ZMod 2), c.2 * (m : ZMod q)) := by
    intro c m
    dsimp [unitPow]
    rw [← pow_mul, pow_inj_mod, hξ_ord, Nat.mod_eq_of_lt (ZMod.val_lt _)]
    have hprod : ((crt.symm c).val * m : ℕ) % (2 * q) =
        (crt.symm (c.1 * (m : ZMod 2), c.2 * (m : ZMod q))).val := by
      rw [← ZMod.val_natCast]
      congr 1
      apply crt.injective
      have hnat : (((crt.symm c).val * m : ℕ) : ZMod (2 * q)) =
          crt.symm c * (m : ZMod (2 * q)) := by
        push_cast
        rw [ZMod.natCast_zmod_val]
      rw [hnat, map_mul, crt.apply_symm_apply, map_natCast, crt.apply_symm_apply]
      ext <;> rfl
    rw [hprod]
  let J' := Fin 2 ⊕ Fin (2 * t) ⊕ Fin (2 * t)
  let domPair : J' → ZMod 2 × ZMod q := fun x ↦
    match x with
    | Sum.inl 0 => (0, 0)
    | Sum.inl 1 => (1, 0)
    | Sum.inr (Sum.inl k) => (1, ((γ ^ k.1 : (ZMod q)ˣ) : ZMod q))
    | Sum.inr (Sum.inr k) => (0, ((γ ^ k.1 : (ZMod q)ˣ) : ZMod q))
  have domPair_inj : Function.Injective domPair := by
    have hγ_fin_inj : Function.Injective (fun k : Fin (2 * t) ↦
        ((γ ^ k.1 : (ZMod q)ˣ) : ZMod q)) := zmod_fin_pow_inj hγ_ord
    have h01 : (0 : ZMod 2) ≠ (1 : ZMod 2) := by decide
    intro x₁ x₂ h
    rcases x₁ with i₁ | (k₁ | k₁) <;> rcases x₂ with i₂ | (k₂ | k₂)
    · fin_cases i₁ <;> fin_cases i₂ <;> simp only [domPair, Prod.mk.injEq] at h
      · rfl
      · exact absurd h.1 h01
      · exact absurd h.1.symm h01
      · rfl
    · fin_cases i₁ <;> simp only [domPair, Prod.mk.injEq] at h
      · exact absurd h.1 h01
      · exact absurd h.2.symm (Units.ne_zero _)
    · fin_cases i₁ <;> simp only [domPair, Prod.mk.injEq] at h
      · exact absurd h.2.symm (Units.ne_zero _)
      · exact absurd h.1.symm h01
    · fin_cases i₂ <;> simp only [domPair, Prod.mk.injEq] at h
      · exact absurd h.1.symm h01
      · exact absurd h.2 (Units.ne_zero _)
    · simp only [domPair, Prod.mk.injEq] at h
      exact congrArg (Sum.inr ∘ Sum.inl) (hγ_fin_inj h.2)
    · simp only [domPair, Prod.mk.injEq] at h
      exact absurd h.1.symm h01
    · fin_cases i₂ <;> simp only [domPair, Prod.mk.injEq] at h
      · exact absurd h.2 (Units.ne_zero _)
      · exact absurd h.1 h01
    · simp only [domPair, Prod.mk.injEq] at h
      exact absurd h.1 h01
    · simp only [domPair, Prod.mk.injEq] at h
      exact congrArg (Sum.inr ∘ Sum.inr) (hγ_fin_inj h.2)
  let domMap : SafeIdx t → IccSet p := fun j ↦
    match j with
    | none => ⟨p, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
    | some x =>
      let u := (unitPow (domPair x) : ZMod p)
      ⟨u.val, Finset.mem_Icc.mpr ⟨by
        have hne : u ≠ 0 := Units.ne_zero _
        have hv : u.val ≠ 0 := fun h ↦ hne (by rw [← ZMod.natCast_zmod_val u, h, Nat.cast_zero])
        omega, (ZMod.val_lt u).le⟩⟩
  have domMap_inj : Function.Injective domMap := by
    intro j₁ j₂ h
    rcases j₁ with _ | x₁ <;> rcases j₂ with _ | x₂
    · rfl
    · have hv := congrArg Subtype.val h
      have hlt : ((unitPow (domPair x₂) : (ZMod p)ˣ) : ZMod p).val < p := ZMod.val_lt _
      dsimp [domMap] at hv
      omega
    · have hv := congrArg Subtype.val h
      have hlt : ((unitPow (domPair x₁) : (ZMod p)ˣ) : ZMod p).val < p := ZMod.val_lt _
      dsimp [domMap] at hv
      omega
    · have hv := congrArg Subtype.val h
      dsimp [domMap] at hv
      have hu : unitPow (domPair x₁) = unitPow (domPair x₂) :=
        Units.ext (ZMod.val_injective p hv)
      exact congrArg some (domPair_inj (unitPow_inj hu))
  have domMap_bij : Function.Bijective domMap :=
    (Fintype.bijective_iff_injective_and_card domMap).mpr
      ⟨domMap_inj, by rw [safeIdx_card, icc_card p (by omega), hp_eq, hq_eq]⟩
  let domEquiv : SafeIdx t ≃ IccSet p := Equiv.ofBijective domMap domMap_bij
  let codPair : SafeIdx t → Option (ZMod 2 × ZMod q) := fun j ↦
    match j with
    | none => some (0, 1)
    | some (Sum.inl 0) => some (0, 0)
    | some (Sum.inl 1) => some (1, 0)
    | some (Sum.inr (Sum.inl k)) =>
      if k.1 = 2 * t - 1 then none
      else some (1, ((γ ^ (fOne t k).val : (ZMod q)ˣ) : ZMod q))
    | some (Sum.inr (Sum.inr k)) =>
      if k.1 = t then some (1, -1)
      else some (0, ((γ ^ (fTwo t k).val : (ZMod q)ˣ) : ZMod q))
  let liftOpt : Option (ZMod 2 × ZMod q) → IccSet p := fun o ↦
    match o with
    | none => ⟨p, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
    | some c => ⟨lift2q q (crt.symm c), Finset.mem_Icc.mpr
        ⟨lift2q_pos (by omega) _, (lift2q_le (by omega) _).trans (by omega)⟩⟩
  have liftOpt_inj : Function.Injective liftOpt := by
    intro o₁ o₂ h
    rcases o₁ with _ | c₁ <;> rcases o₂ with _ | c₂
    · rfl
    · have hv := congrArg Subtype.val h
      have hle := lift2q_le (by omega : 1 ≤ q) (crt.symm c₂)
      dsimp [liftOpt] at hv
      omega
    · have hv := congrArg Subtype.val h
      have hle := lift2q_le (by omega : 1 ≤ q) (crt.symm c₁)
      dsimp [liftOpt] at hv
      omega
    · have hv := congrArg Subtype.val h
      dsimp [liftOpt] at hv
      exact congrArg some (crt.symm.injective (lift2q_inj (by omega) hv))
  have codPair_inj : Function.Injective codPair := by
    have hγ_pow_inj := zmod_unit_pow_inj (by omega) hγ_ord
    have h01_2 : (0 : ZMod 2) ≠ (1 : ZMod 2) := by decide
    have h01_q : (0 : ZMod q) ≠ 1 := zero_ne_one
    have h0neg1_q : (0 : ZMod q) ≠ -1 := fun h ↦ one_ne_zero (neg_eq_zero.mp h.symm)
    have hpow_t : ((γ ^ (t : ZMod (2 * t)).val : (ZMod q)ˣ) : ZMod q) = -1 := by
      rw [ZMod.val_natCast_of_lt (by omega)]
      exact hγ_t
    have h_f1_mem (j : SafeIdx t) (k : Fin (2 * t))
        (hc : codPair j = some (1, ((γ ^ (fOne t k).val : (ZMod q)ˣ) : ZMod q))) :
        ∃ k' : Fin (2 * t), k'.1 ≠ 2 * t - 1 ∧ j = some (Sum.inr (Sum.inl k')) ∧
          fOne t k' = fOne t k := by
      rcases j with _ | (i | (k' | k'))
      · exact absurd (congrArg (Option.map Prod.fst) hc) (by simp [codPair, h01_2])
      · fin_cases i
        · exact absurd (congrArg (Option.map Prod.fst) hc) (by simp [codPair, h01_2])
        · simp only [codPair, Option.some.injEq, Prod.mk.injEq, true_and] at hc
          exact absurd hc.symm (Units.ne_zero _)
      · by_cases hk' : k'.1 = 2 * t - 1
        · simp [codPair, hk'] at hc
        · simp only [codPair, hk', ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and] at hc
          exact ⟨k', hk', rfl, hγ_pow_inj hc⟩
      · by_cases hk' : k'.1 = t
        · simp only [codPair, hk', ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and] at hc
          rw [← hpow_t] at hc
          exact absurd (hγ_pow_inj hc).symm (fOne_ne_t ht k)
        · exact absurd (congrArg (Option.map Prod.fst) hc) (by simp [codPair, hk', h01_2])
    have h_f2_mem (j : SafeIdx t) (k : Fin (2 * t))
        (hc : codPair j = some (0, ((γ ^ (fTwo t k).val : (ZMod q)ˣ) : ZMod q))) :
        ∃ k' : Fin (2 * t), k'.1 ≠ t ∧ j = some (Sum.inr (Sum.inr k')) ∧
          fTwo t k' = fTwo t k := by
      rcases j with _ | (i | (k' | k'))
      · simp only [codPair, Option.some.injEq, Prod.mk.injEq, true_and] at hc
        have hc' : (1 : ZMod q) = ((γ ^ (fTwo t k).val : (ZMod q)ˣ) : ZMod q) := hc
        rw [show (1 : ZMod q) = ((γ ^ (0 : ZMod (2 * t)).val : (ZMod q)ˣ) : ZMod q) by
          simp] at hc'
        exact absurd (hγ_pow_inj hc').symm (fTwo_ne_zero ht k)
      · fin_cases i
        · simp only [codPair, Option.some.injEq, Prod.mk.injEq, true_and] at hc
          exact absurd hc.symm (Units.ne_zero _)
        · exact absurd (congrArg (Option.map Prod.fst) hc) (by simp [codPair, h01_2.symm])
      · by_cases hk' : k'.1 = 2 * t - 1
        · simp [codPair, hk'] at hc
        · exact absurd (congrArg (Option.map Prod.fst) hc) (by simp [codPair, hk', h01_2.symm])
      · by_cases hk' : k'.1 = t
        · exact absurd (congrArg (Option.map Prod.fst) hc) (by simp [codPair, hk', h01_2.symm])
        · simp only [codPair, hk', ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and] at hc
          exact ⟨k', hk', rfl, hγ_pow_inj hc⟩
    intro j₁ j₂ h
    rcases j₁ with _ | (i₁ | (k₁ | k₁))
    · rcases j₂ with _ | (i₂ | (k₂ | k₂))
      · rfl
      · fin_cases i₂
        · simp only [codPair, Option.some.injEq, Prod.mk.injEq, true_and] at h
          exact absurd h h01_q.symm
        · exact absurd (congrArg (Option.map Prod.fst) h) (by simp [codPair, h01_2])
      · by_cases hk₂ : k₂.1 = 2 * t - 1
        · simp [codPair, hk₂] at h
        · exact absurd (congrArg (Option.map Prod.fst) h) (by simp [codPair, hk₂, h01_2])
      · by_cases hk₂ : k₂.1 = t
        · exact absurd (congrArg (Option.map Prod.fst) h) (by simp [codPair, hk₂, h01_2])
        · simp only [codPair, hk₂, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and] at h
          have h' : ((γ ^ (0 : ZMod (2 * t)).val : (ZMod q)ˣ) : ZMod q) =
              ((γ ^ (fTwo t k₂).val : (ZMod q)ˣ) : ZMod q) := by simpa using h
          exact absurd (hγ_pow_inj h').symm (fTwo_ne_zero ht k₂)
    · fin_cases i₁
      · rcases j₂ with _ | (i₂ | (k₂ | k₂))
        · simp only [codPair, Option.some.injEq, Prod.mk.injEq, true_and] at h
          exact absurd h h01_q
        · fin_cases i₂
          · rfl
          · exact absurd (congrArg (Option.map Prod.fst) h) (by simp [codPair, h01_2])
        · by_cases hk₂ : k₂.1 = 2 * t - 1
          · simp [codPair, hk₂] at h
          · exact absurd (congrArg (Option.map Prod.fst) h) (by simp [codPair, hk₂, h01_2])
        · by_cases hk₂ : k₂.1 = t
          · exact absurd (congrArg (Option.map Prod.fst) h) (by simp [codPair, hk₂, h01_2])
          · simp only [codPair, hk₂, ↓reduceIte, Option.some.injEq, Prod.mk.injEq,
              true_and] at h
            exact absurd h (Units.ne_zero _).symm
      · rcases j₂ with _ | (i₂ | (k₂ | k₂))
        · exact absurd (congrArg (Option.map Prod.fst) h) (by simp [codPair, h01_2.symm])
        · fin_cases i₂
          · exact absurd (congrArg (Option.map Prod.fst) h) (by simp [codPair, h01_2.symm])
          · rfl
        · by_cases hk₂ : k₂.1 = 2 * t - 1
          · simp [codPair, hk₂] at h
          · simp only [codPair, hk₂, ↓reduceIte, Option.some.injEq, Prod.mk.injEq,
              true_and] at h
            exact absurd h (Units.ne_zero _).symm
        · by_cases hk₂ : k₂.1 = t
          · simp only [codPair, hk₂, ↓reduceIte, Option.some.injEq, Prod.mk.injEq,
              true_and] at h
            exact absurd h h0neg1_q
          · exact absurd (congrArg (Option.map Prod.fst) h) (by simp [codPair, hk₂, h01_2.symm])
    · by_cases hk₁ : k₁.1 = 2 * t - 1
      · have hnone : codPair j₂ = none := by
          rw [← h]
          simp [codPair, hk₁]
        rcases j₂ with _ | (i₂ | (k₂ | k₂))
        · simp [codPair] at hnone
        · fin_cases i₂ <;> simp [codPair] at hnone
        · by_cases hk₂ : k₂.1 = 2 * t - 1
          · exact congrArg (some ∘ Sum.inr ∘ Sum.inl) (Fin.ext (by omega))
          · simp [codPair, hk₂] at hnone
        · by_cases hk₂ : k₂.1 = t <;> simp [codPair, hk₂] at hnone
      · have hc₁ : codPair j₂ = some (1, ((γ ^ (fOne t k₁).val : (ZMod q)ˣ) : ZMod q)) := by
          rw [← h]
          simp [codPair, hk₁]
        obtain ⟨k₂, hk₂, rfl, hfeq⟩ := h_f1_mem j₂ k₁ hc₁
        exact congrArg (some ∘ Sum.inr ∘ Sum.inl) (fOne_injOn ht hk₁ hk₂ hfeq.symm)
    · by_cases hk₁ : k₁.1 = t
      · have hc₁ : codPair j₂ = some (1, -1) := by
          rw [← h]
          simp [codPair, hk₁]
        rcases j₂ with _ | (i₂ | (k₂ | k₂))
        · exact absurd (congrArg (Option.map Prod.fst) hc₁) (by simp [codPair, h01_2])
        · fin_cases i₂
          · exact absurd (congrArg (Option.map Prod.fst) hc₁) (by simp [codPair, h01_2])
          · simp only [codPair, Option.some.injEq, Prod.mk.injEq, true_and] at hc₁
            exact absurd hc₁ h0neg1_q
        · by_cases hk₂ : k₂.1 = 2 * t - 1
          · simp [codPair, hk₂] at hc₁
          · simp only [codPair, hk₂, ↓reduceIte, Option.some.injEq, Prod.mk.injEq,
              true_and] at hc₁
            rw [← hpow_t] at hc₁
            exact absurd (hγ_pow_inj hc₁) (fOne_ne_t ht k₂)
        · by_cases hk₂ : k₂.1 = t
          · exact congrArg (some ∘ Sum.inr ∘ Sum.inr) (Fin.ext (by omega))
          · exact absurd (congrArg (Option.map Prod.fst) hc₁) (by simp [codPair, hk₂, h01_2])
      · have hc₁ : codPair j₂ = some (0, ((γ ^ (fTwo t k₁).val : (ZMod q)ˣ) : ZMod q)) := by
          rw [← h]
          simp [codPair, hk₁]
        obtain ⟨k₂, hk₂, rfl, hfeq⟩ := h_f2_mem j₂ k₁ hc₁
        exact congrArg (some ∘ Sum.inr ∘ Sum.inr) (fTwo_injOn ht hk₁ hk₂ hfeq.symm)
  let codMap : SafeIdx t → IccSet p := liftOpt ∘ codPair
  have codMap_inj : Function.Injective codMap := liftOpt_inj.comp codPair_inj
  have codMap_bij : Function.Bijective codMap :=
    (Fintype.bijective_iff_injective_and_card codMap).mpr
      ⟨codMap_inj, by rw [safeIdx_card, icc_card p (by omega), hp_eq, hq_eq]⟩
  let codEquiv : SafeIdx t ≃ IccSet p := Equiv.ofBijective codMap codMap_bij
  let σ : Equiv.Perm (IccSet p) := domEquiv.symm.trans codEquiv
  let resPair : J' → ZMod 2 × ZMod q := fun x ↦
    match x with
    | Sum.inl 0 => (0, 0)
    | Sum.inl 1 => (1, 0)
    | Sum.inr (Sum.inl k) =>
      (1, ((γ ^ ((k.1 : ZMod (2 * t)) + fOne t k).val : (ZMod q)ˣ) : ZMod q))
    | Sum.inr (Sum.inr k) =>
      (0, ((γ ^ ((k.1 : ZMod (2 * t)) + fTwo t k).val : (ZMod q)ˣ) : ZMod q))
  have resPair_inj : Function.Injective resPair := by
    have hγ_pow_inj := zmod_unit_pow_inj (by omega) hγ_ord
    have h_add1 := add_fOne_inj ht
    have h_add2 := add_fTwo_inj ht
    have h01 : (0 : ZMod 2) ≠ (1 : ZMod 2) := by decide
    intro x₁ x₂ h
    rcases x₁ with i₁ | (k₁ | k₁) <;> rcases x₂ with i₂ | (k₂ | k₂)
    · fin_cases i₁ <;> fin_cases i₂ <;> simp only [resPair, Prod.mk.injEq] at h
      · rfl
      · exact absurd h.1 h01
      · exact absurd h.1.symm h01
      · rfl
    · fin_cases i₁ <;> simp only [resPair, Prod.mk.injEq] at h
      · exact absurd h.1 h01
      · exact absurd h.2.symm (Units.ne_zero _)
    · fin_cases i₁ <;> simp only [resPair, Prod.mk.injEq] at h
      · exact absurd h.2.symm (Units.ne_zero _)
      · exact absurd h.1.symm h01
    · fin_cases i₂ <;> simp only [resPair, Prod.mk.injEq] at h
      · exact absurd h.1.symm h01
      · exact absurd h.2 (Units.ne_zero _)
    · simp only [resPair, Prod.mk.injEq] at h
      exact congrArg (Sum.inr ∘ Sum.inl) (h_add1 (hγ_pow_inj h.2))
    · simp only [resPair, Prod.mk.injEq] at h
      exact absurd h.1.symm h01
    · fin_cases i₂ <;> simp only [resPair, Prod.mk.injEq] at h
      · exact absurd h.2 (Units.ne_zero _)
      · exact absurd h.1 h01
    · simp only [resPair, Prod.mk.injEq] at h
      exact absurd h.1 h01
    · simp only [resPair, Prod.mk.injEq] at h
      exact congrArg (Sum.inr ∘ Sum.inr) (h_add2 (hγ_pow_inj h.2))
  let powMap : SafeIdx t → ZMod p := fun j ↦
    (((domMap j).1 ^ (codMap j).1 : ℕ) : ZMod p)
  have powMap_none : powMap none = 0 := by
    dsimp [powMap, domMap, codMap, codPair, liftOpt]
    have hpos : lift2q q (crt.symm (0, 1)) ≠ 0 := by
      have := lift2q_pos (by omega : 1 ≤ q) (crt.symm (0, 1))
      omega
    rw [Nat.cast_pow, ZMod.natCast_self, zero_pow hpos]
  have powMap_some (x : J') :
      powMap (some x) = ((unitPow (resPair x) : (ZMod p)ˣ) : ZMod p) := by
    dsimp [powMap, domMap, codMap]
    rw [Nat.cast_pow, ZMod.natCast_zmod_val, ← Units.val_pow_eq_pow_val, unitPow_pow]
    congr 2
    have h2 : (2 : ZMod 2) = 0 := by decide
    have hp2 : (p : ZMod 2) = 1 := by
      rw [hp_eq, hq_eq]
      push_cast
      simp [h2]
    have hpq : (p : ZMod q) = 1 := by
      rw [hp_eq]
      push_cast
      rw [ZMod.natCast_self, mul_zero, zero_add]
    rcases x with i | (k | k)
    · fin_cases i
      · simp [domPair, resPair]
      · have hm1 : (lift2q q (crt.symm (1, 0)) : ZMod 2) = 1 :=
          crt_lift2q_fst (by omega) hcop 1 0
        have hm2 : (lift2q q (crt.symm (1, 0)) : ZMod q) = 0 :=
          crt_lift2q_snd (by omega) hcop 1 0
        have hcod : (liftOpt (codPair (some (Sum.inl 1)))).1 = lift2q q (crt.symm (1, 0)) := rfl
        dsimp [domPair, resPair]
        rw [hcod, hm1, hm2, mul_one, mul_zero]
    · by_cases hk : k.1 = 2 * t - 1
      · have hcod : (liftOpt (codPair (some (Sum.inr (Sum.inl k))))).1 = p := by
          simp [codPair, hk, liftOpt]
        have hf1 : fOne t k = 0 := by
          have hk_eq : k = ⟨2 * t - 1, by omega⟩ := Fin.ext hk
          rw [hk_eq]
          exact fOne_last ht
        dsimp [domPair, resPair]
        rw [hcod, hp2, hpq, mul_one, mul_one, hf1, add_zero, ZMod.val_natCast_of_lt k.2]
      · have hm1 : (lift2q q (crt.symm (1, ((γ ^ (fOne t k).val : (ZMod q)ˣ) : ZMod q))) :
            ZMod 2) = 1 := crt_lift2q_fst (by omega) hcop 1 _
        have hm2 : (lift2q q (crt.symm (1, ((γ ^ (fOne t k).val : (ZMod q)ˣ) : ZMod q))) :
            ZMod q) = (γ : ZMod q) ^ (fOne t k).val :=
          (crt_lift2q_snd (by omega) hcop 1 _).trans (Units.val_pow_eq_pow_val γ _)
        have hcod : (liftOpt (codPair (some (Sum.inr (Sum.inl k))))).1 =
            lift2q q (crt.symm (1, ((γ ^ (fOne t k).val : (ZMod q)ˣ) : ZMod q))) := by
          simp [codPair, hk, liftOpt]
        dsimp [domPair, resPair]
        rw [hcod, hm1, hm2, mul_one, zmod_unit_pow_mul (by omega) hγ_ord]
    · by_cases hk : k.1 = t
      · have hm2 : (lift2q q (crt.symm (1, -1)) : ZMod q) = -1 :=
          crt_lift2q_snd (by omega) hcop 1 (-1)
        have hcod : (liftOpt (codPair (some (Sum.inr (Sum.inr k))))).1 =
            lift2q q (crt.symm (1, -1)) := by
          simp [codPair, hk, liftOpt]
        have hf2 : fTwo t k = (t : ZMod (2 * t)) := by
          have hk_eq : k = ⟨t, by omega⟩ := Fin.ext hk
          rw [hk_eq]
          exact fTwo_at_t ht
        have hpow_t : (-1 : ZMod q) = (γ : ZMod q) ^ (t : ZMod (2 * t)).val := by
          rw [ZMod.val_natCast_of_lt (by omega), ← Units.val_pow_eq_pow_val]
          exact hγ_t.symm
        dsimp [domPair, resPair]
        rw [hcod, hm2, zero_mul, hpow_t, zmod_unit_pow_mul (by omega) hγ_ord, hf2]
      · have hm2 : (lift2q q (crt.symm (0, ((γ ^ (fTwo t k).val : (ZMod q)ˣ) : ZMod q))) :
            ZMod q) = (γ : ZMod q) ^ (fTwo t k).val :=
          (crt_lift2q_snd (by omega) hcop 0 _).trans (Units.val_pow_eq_pow_val γ _)
        have hcod : (liftOpt (codPair (some (Sum.inr (Sum.inr k))))).1 =
            lift2q q (crt.symm (0, ((γ ^ (fTwo t k).val : (ZMod q)ˣ) : ZMod q))) := by
          simp [codPair, hk, liftOpt]
        dsimp [domPair, resPair]
        rw [hcod, hm2, zero_mul, zmod_unit_pow_mul (by omega) hγ_ord]
  have powMap_inj : Function.Injective powMap := by
    intro j₁ j₂ h
    rcases j₁ with _ | x₁ <;> rcases j₂ with _ | x₂
    · rfl
    · rw [powMap_none, powMap_some] at h
      exact absurd h.symm (Units.ne_zero _)
    · rw [powMap_some, powMap_none] at h
      exact absurd h (Units.ne_zero _)
    · rw [powMap_some, powMap_some] at h
      exact congrArg some (resPair_inj (unitPow_inj (Units.ext h)))
  have powMap_bij : Function.Bijective powMap :=
    (Fintype.bijective_iff_injective_and_card powMap).mpr
      ⟨powMap_inj, by rw [safeIdx_card, ZMod.card p, hp_eq, hq_eq]⟩
  refine isNice_iff_Icc_perm.mpr ⟨by omega, σ, ?_⟩
  have hcomp : (fun a : IccSet p ↦ ((a.1 ^ (σ a).1 : ℕ) : ZMod p)) =
      powMap ∘ domEquiv.symm := by
    ext a
    simp only [Function.comp_apply, powMap, σ, Equiv.trans_apply]
    change ((a.1 ^ (codEquiv (domEquiv.symm a)).1 : ℕ) : ZMod p) =
      (((domEquiv (domEquiv.symm a)).1 ^ (codEquiv (domEquiv.symm a)).1 : ℕ) : ZMod p)
    rw [domEquiv.apply_symm_apply]
  rw [hcomp]
  exact powMap_bij.comp domEquiv.symm.bijective

/-- Every safe prime `p` is nice. -/
theorem isNice_of_isSafePrime {p : ℕ} (hp : Nat.IsSafePrime p) : IsNice p := by
  rw [Nat.isSafePrime_def] at hp
  rcases hp with ⟨hp_prime, q, hq_prime, rfl⟩
  rcases hq_prime.eq_two_or_odd with rfl | hq_odd
  · exact isNice_five
  · have hq2 : 2 ≤ q := hq_prime.two_le
    have ht : 1 ≤ (q - 1) / 2 := by omega
    have hq_eq : q = 2 * ((q - 1) / 2) + 1 := by omega
    exact isNice_of_safe_odd hp_prime hq_prime ht hq_eq rfl

end Papers.arxiv_2609_20208
