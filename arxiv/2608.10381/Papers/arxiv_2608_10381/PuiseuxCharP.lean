module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinyu Lin, Xiaodong Wang, "Reconstruction
   of Torsion-Free Abelian Groups from Rational Group Fields", arXiv:2608.10381v1,
   https://arxiv.org/abs/2608.10381v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharP.Defs
public import Papers.arxiv_2608_10381.PuiseuxQuotient

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Algebraic.Basic

/-!
# Positive-Characteristic Failure of Puiseux Quotient Freeness (Remark 4.6)

This module formalizes Remark 4.6 (`rem:char-p`, "Why characteristic zero matters") of Jinyu Lin
and Xiaodong Wang, *Reconstruction of Torsion-Free Abelian Groups from Rational Group Fields*
(`arXiv:2608.10381`), using only standard Lean axioms:

* `dyadicSubgroup p`: the additive subgroup `ℤ[1/p] ≤ ℚ`.
* `charPPuiseuxHom` and `charPPuiseuxHom_injective`: in characteristic `p > 0`, the map
  `a / p^n ↦ [t^{1/p^n} - 1]^a` embeds `ℤ[1/p]` into `P(F, t) = F(t^ℚ)^× / (F^× t^ℚ)`.
* `not_moduleFree_dyadicSubgroup` and `not_moduleFree_puiseuxQuotient_charP`: since `ℤ[1/p]` is
  not free abelian, `P(F, t)` is not free abelian in positive characteristic `p`.
-/

public section

namespace Papers.arxiv_2608_10381

open Function
open scoped Polynomial

section CharP

/-- The additive subgroup `ℤ[1/p] = {a / p^n : a ∈ ℤ, n ∈ ℕ} ≤ ℚ`. -/
def dyadicSubgroup (p : ℕ) : AddSubgroup ℚ where
  carrier := {q : ℚ | ∃ (a : ℤ) (n : ℕ), q = (a : ℚ) / (p : ℚ) ^ n}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, n, rfl⟩ ⟨b, m, rfl⟩
    by_cases hp : p = 0
    · subst hp
      cases n with
      | zero =>
        cases m with
        | zero => exact ⟨a + b, 0, by push_cast; simp⟩
        | succ m => exact ⟨a, 0, by simp [zero_pow (Nat.succ_ne_zero m)]⟩
      | succ n => exact ⟨b, m, by simp [zero_pow (Nat.succ_ne_zero n)]⟩
    · refine ⟨a * (p : ℤ) ^ m + b * (p : ℤ) ^ n, n + m, ?_⟩
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp
      push_cast; rw [pow_add]; field_simp [hp0]
  neg_mem' := by rintro _ ⟨a, n, rfl⟩; exact ⟨-a, n, by push_cast; ring⟩

/-- Membership characterization for `dyadicSubgroup p`. -/
@[simp]
theorem mem_dyadicSubgroup_iff {p : ℕ} {q : ℚ} :
    q ∈ dyadicSubgroup p ↔ ∃ (a : ℤ) (n : ℕ), q = (a : ℚ) / (p : ℚ) ^ n := by
  rfl

variable (F : Type*) {Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]

private theorem transcendental_root_of_transcendental' (r : Multiplicative ℚ →* Ωˣ)
    (ht : Transcendental F (r (Multiplicative.ofAdd (1 : ℚ)) : Ω)) {N : ℕ} (hN : 0 < N) :
    Transcendental F (r (Multiplicative.ofAdd (1 / (N : ℚ))) : Ω) := fun halg ↦ ht <| by
  have hpow : ((r (Multiplicative.ofAdd (1 / (N : ℚ))) : Ω)) ^ N =
      (r (Multiplicative.ofAdd (1 : ℚ)) : Ω) := by
    have h := congrArg Units.val (map_pow r (Multiplicative.ofAdd (1 / (N : ℚ))) N)
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one_div_cancel (Nat.cast_ne_zero.mpr hN.ne')] at h
    simpa using h.symm
  rw [← hpow]; exact halg.pow N

/-- The element `u_n = t^{1/p^n}` in `puiseuxField F r`. -/
noncomputable def charPPuiseuxElem (r : Multiplicative ℚ →* Ωˣ) (p n : ℕ) : puiseuxField F r :=
  ⟨(r (Multiplicative.ofAdd (1 / (p : ℚ) ^ n)) : Ω),
    mem_puiseuxField_power F r (1 / (p : ℚ) ^ n)⟩

private theorem charPPuiseuxElem_sub_one_ne_zero (r : Multiplicative ℚ →* Ωˣ)
    (ht : Transcendental F (r (Multiplicative.ofAdd (1 : ℚ)) : Ω))
    {p : ℕ} [Fact p.Prime] (n : ℕ) : charPPuiseuxElem F r p n - 1 ≠ 0 := fun h0 ↦ by
  have hu1 : (r (Multiplicative.ofAdd (1 / (p : ℚ) ^ n)) : Ω) = 1 :=
    congrArg (fun x : puiseuxField F r ↦ (x : Ω)) (sub_eq_zero.mp h0)
  have hpow : ((r (Multiplicative.ofAdd (1 / (p : ℚ) ^ n)) : Ω)) ^ (p ^ n) =
      (r (Multiplicative.ofAdd (1 : ℚ)) : Ω) := by
    have h := congrArg Units.val (map_pow r (Multiplicative.ofAdd (1 / (p : ℚ) ^ n)) (p ^ n))
    have hp0 : (p : ℚ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    rw [← ofAdd_nsmul, nsmul_eq_mul, Nat.cast_pow, mul_one_div_cancel hp0] at h
    simpa using h.symm
  rw [hu1, one_pow] at hpow; exact ht (hpow ▸ isAlgebraic_one)

/-- The generator `y_n = [t^{1/p^n} - 1]` in `PuiseuxQuotient F r`. -/
noncomputable def charPPuiseuxGen (r : Multiplicative ℚ →* Ωˣ)
    (ht : Transcendental F (r (Multiplicative.ofAdd (1 : ℚ)) : Ω))
    (p : ℕ) [Fact p.Prime] (n : ℕ) : PuiseuxQuotient F r :=
  QuotientGroup.mk' (puiseuxMonomialSubgroup F r)
    (Units.mk0 (charPPuiseuxElem F r p n - 1) (charPPuiseuxElem_sub_one_ne_zero F r ht n))

private theorem charPPuiseuxGen_pow_add (r : Multiplicative ℚ →* Ωˣ)
    (ht : Transcendental F (r (Multiplicative.ofAdd (1 : ℚ)) : Ω))
    (p : ℕ) [Fact p.Prime] [CharP F p] (n k : ℕ) :
    (charPPuiseuxGen F r ht p (n + k)) ^ (p ^ k) = charPPuiseuxGen F r ht p n := by
  have : CharP (puiseuxField F r) p :=
    charP_of_injective_algebraMap (algebraMap F (puiseuxField F r)).injective p
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_mul, ← add_assoc]
    have hsucc : (charPPuiseuxGen F r ht p (n + k + 1)) ^ p = charPPuiseuxGen F r ht p (n + k) := by
      rw [charPPuiseuxGen, charPPuiseuxGen, ← map_pow]; congr 1; apply Units.ext
      change (charPPuiseuxElem F r p (n + k + 1) - 1) ^ p = charPPuiseuxElem F r p (n + k) - 1
      rw [sub_pow_char, one_pow]; congr 1; apply Subtype.ext
      change ((r (Multiplicative.ofAdd (1 / (p : ℚ) ^ (n + k + 1))) : Ω)) ^ p =
        (r (Multiplicative.ofAdd (1 / (p : ℚ) ^ (n + k))) : Ω)
      have h := congrArg Units.val (map_pow r (Multiplicative.ofAdd (1 / (p : ℚ) ^ (n + k + 1))) p)
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      rw [← ofAdd_nsmul, show p • (1 / (p : ℚ) ^ (n + k + 1)) = 1 / (p : ℚ) ^ (n + k) by
        rw [nsmul_eq_mul, pow_succ]; field_simp [hp0]] at h
      simpa using h.symm
    rw [hsucc, ih]

private theorem charPPuiseuxGen_zpow_eq (r : Multiplicative ℚ →* Ωˣ)
    (ht : Transcendental F (r (Multiplicative.ofAdd (1 : ℚ)) : Ω))
    (p : ℕ) [Fact p.Prime] [CharP F p] {a b : ℤ} {n m : ℕ}
    (h : (a : ℚ) / (p : ℚ) ^ n = (b : ℚ) / (p : ℚ) ^ m) :
    (charPPuiseuxGen F r ht p n) ^ a = (charPPuiseuxGen F r ht p m) ^ b := by
  let l := max n m
  have hnl : n + (l - n) = l := Nat.add_sub_of_le (le_max_left n m)
  have hml : m + (l - m) = l := Nat.add_sub_of_le (le_max_right n m)
  have h1 : (charPPuiseuxGen F r ht p l) ^ (p ^ (l - n)) = charPPuiseuxGen F r ht p n := by
    simpa [hnl] using charPPuiseuxGen_pow_add F r ht p n (l - n)
  have h2 : (charPPuiseuxGen F r ht p l) ^ (p ^ (l - m)) = charPPuiseuxGen F r ht p m := by
    simpa [hml] using charPPuiseuxGen_pow_add F r ht p m (l - m)
  rw [← h1, ← h2, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]; congr 1
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine Int.cast_injective (α := ℚ) ?_
  have hl : (p : ℚ) ^ l = (p : ℚ) ^ n * (p : ℚ) ^ (l - n) := by rw [← pow_add, hnl]
  have hl' : (p : ℚ) ^ l = (p : ℚ) ^ m * (p : ℚ) ^ (l - m) := by rw [← pow_add, hml]
  have hmul : (a : ℚ) / (p : ℚ) ^ n * (p : ℚ) ^ l = (b : ℚ) / (p : ℚ) ^ m * (p : ℚ) ^ l :=
    congrArg (· * (p : ℚ) ^ l) h
  rw [hl, show (a : ℚ) / (p : ℚ) ^ n * ((p : ℚ) ^ n * (p : ℚ) ^ (l - n)) =
    (p : ℚ) ^ (l - n) * (a : ℚ) by field_simp [hp0], ← hl, hl',
    show (b : ℚ) / (p : ℚ) ^ m * ((p : ℚ) ^ m * (p : ℚ) ^ (l - m)) =
    (p : ℚ) ^ (l - m) * (b : ℚ) by field_simp [hp0]] at hmul
  rw [Int.cast_mul, Int.cast_natCast, Int.cast_mul, Int.cast_natCast]; simpa using hmul

/-- **Remark 4.6 (`rem:char-p`)**: In characteristic `p > 0`, the group homomorphism
`η : ℤ[1/p] →+ Additive (PuiseuxQuotient F r)` sending `a / p^n` to `[t^{1/p^n} - 1]^a`. -/
noncomputable def charPPuiseuxHom (r : Multiplicative ℚ →* Ωˣ)
    (ht : Transcendental F (r (Multiplicative.ofAdd (1 : ℚ)) : Ω))
    (p : ℕ) [Fact p.Prime] [CharP F p] :
    dyadicSubgroup p →+ Additive (PuiseuxQuotient F r) where
  toFun q :=
    let a := Classical.choose q.2; let n := Classical.choose (Classical.choose_spec q.2)
    Additive.ofMul ((charPPuiseuxGen F r ht p n) ^ a)
  map_zero' := by
    let q : dyadicSubgroup p := 0
    have hq : (q : ℚ) = _ := Classical.choose_spec (Classical.choose_spec q.2)
    have h0 : (q : ℚ) = (0 : ℤ) / (p : ℚ) ^ 0 := by simp [q]
    change Additive.ofMul ((charPPuiseuxGen F r ht p _) ^ _) = 0
    rw [charPPuiseuxGen_zpow_eq F r ht p (hq.symm.trans h0), zpow_zero]; rfl
  map_add' x y := by
    let ax := Classical.choose x.2; let nx := Classical.choose (Classical.choose_spec x.2)
    have hx : (x : ℚ) = (ax : ℚ) / (p : ℚ) ^ nx := Classical.choose_spec (Classical.choose_spec x.2)
    let ay := Classical.choose y.2; let ny := Classical.choose (Classical.choose_spec y.2)
    have hy : (y : ℚ) = (ay : ℚ) / (p : ℚ) ^ ny := Classical.choose_spec (Classical.choose_spec y.2)
    let az := Classical.choose (x + y).2
    let nz := Classical.choose (Classical.choose_spec (x + y).2)
    have hz : ((x + y : dyadicSubgroup p) : ℚ) = (az : ℚ) / (p : ℚ) ^ nz :=
      Classical.choose_spec (Classical.choose_spec (x + y).2)
    let l := max nx ny; have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    let ax' : ℤ := ax * (p : ℤ) ^ (l - nx); let ay' : ℤ := ay * (p : ℤ) ^ (l - ny)
    have hax : (ax : ℚ) / (p : ℚ) ^ nx = (ax' : ℚ) / (p : ℚ) ^ l := by
      have hl : (p : ℚ) ^ l = (p : ℚ) ^ nx * (p : ℚ) ^ (l - nx) := by
        rw [← pow_add, Nat.add_sub_of_le (le_max_left nx ny)]
      dsimp only [ax']; push_cast; rw [hl]; field_simp [hp0]
    have hay : (ay : ℚ) / (p : ℚ) ^ ny = (ay' : ℚ) / (p : ℚ) ^ l := by
      have hl : (p : ℚ) ^ l = (p : ℚ) ^ ny * (p : ℚ) ^ (l - ny) := by
        rw [← pow_add, Nat.add_sub_of_le (le_max_right nx ny)]
      dsimp only [ay']; push_cast; rw [hl]; field_simp [hp0]
    have hsum : (az : ℚ) / (p : ℚ) ^ nz = ((ax' + ay' : ℤ) : ℚ) / (p : ℚ) ^ l := by
      rw [← hz]; change (x : ℚ) + (y : ℚ) = _; rw [hx, hy, hax, hay, ← add_div]; push_cast; rfl
    change Additive.ofMul ((charPPuiseuxGen F r ht p nz) ^ az) =
      Additive.ofMul ((charPPuiseuxGen F r ht p nx) ^ ax) +
        Additive.ofMul ((charPPuiseuxGen F r ht p ny) ^ ay)
    rw [charPPuiseuxGen_zpow_eq F r ht p hsum, charPPuiseuxGen_zpow_eq F r ht p hax,
      charPPuiseuxGen_zpow_eq F r ht p hay, zpow_add]; rfl

/-- Evaluation of `charPPuiseuxHom` on a dyadic fraction `a / p^n`. -/
theorem charPPuiseuxHom_apply (r : Multiplicative ℚ →* Ωˣ)
    (ht : Transcendental F (r (Multiplicative.ofAdd (1 : ℚ)) : Ω))
    (p : ℕ) [Fact p.Prime] [CharP F p] (a : ℤ) (n : ℕ) :
    charPPuiseuxHom F r ht p ⟨(a : ℚ) / (p : ℚ) ^ n, (mem_dyadicSubgroup_iff).mpr ⟨a, n, rfl⟩⟩ =
      Additive.ofMul ((charPPuiseuxGen F r ht p n) ^ a) := by
  let q : dyadicSubgroup p := ⟨(a : ℚ) / (p : ℚ) ^ n, (mem_dyadicSubgroup_iff).mpr ⟨a, n, rfl⟩⟩
  have hq : (q : ℚ) = _ := Classical.choose_spec (Classical.choose_spec q.2)
  change Additive.ofMul ((charPPuiseuxGen F r ht p _) ^ _) = _
  rw [charPPuiseuxGen_zpow_eq F r ht p hq.symm]

/-- **Remark 4.6 (`rem:char-p`)**: The homomorphism `charPPuiseuxHom : ℤ[1/p] →+ P(F, t)` is
injective. -/
theorem charPPuiseuxHom_injective (r : Multiplicative ℚ →* Ωˣ)
    (ht : Transcendental F (r (Multiplicative.ofAdd (1 : ℚ)) : Ω))
    (p : ℕ) [Fact p.Prime] [CharP F p] :
    Injective (charPPuiseuxHom F r ht p) := by
  rw [injective_iff_map_eq_zero]; rintro ⟨qval, hmem⟩ hq0
  rcases (mem_dyadicSubgroup_iff.mp hmem) with ⟨a, n, rfl⟩
  rw [charPPuiseuxHom_apply] at hq0
  have h1 : (charPPuiseuxGen F r ht p n) ^ a = 1 := hq0
  let k : ℕ := a.natAbs
  have hk1 : (charPPuiseuxGen F r ht p n) ^ k = 1 := by
    rcases Int.natAbs_eq a with ha | ha
    · rw [← zpow_natCast, ← ha]; exact h1
    · rw [← zpow_natCast, show (k : ℤ) = -a by omega, zpow_neg, h1, inv_one]
  by_cases hk0 : k = 0
  · apply Subtype.ext; simp [Int.natAbs_eq_zero.mp hk0]
  · exfalso
    rw [charPPuiseuxGen, ← map_pow] at hk1
    have hmem_mon : (Units.mk0 (charPPuiseuxElem F r p n - 1)
        (charPPuiseuxElem_sub_one_ne_zero F r ht n)) ^ k ∈ puiseuxMonomialSubgroup F r :=
      (QuotientGroup.eq_one_iff _).mp hk1
    rcases (mem_puiseuxMonomialSubgroup_iff (F := F) (r := r)).mp hmem_mon with ⟨c, s, hcs⟩
    change ((charPPuiseuxElem F r p n - 1 : puiseuxField F r) : Ω) ^ k =
      algebraMap F Ω (c : F) * (r (Multiplicative.ofAdd s) : Ω) at hcs
    let N : ℕ := p ^ n * s.den
    have hp_pos : 0 < p := (Fact.out : p.Prime).pos
    have hN_pos : 0 < N := Nat.mul_pos (pow_pos hp_pos n) s.den_pos
    let w : Ω := (r (Multiplicative.ofAdd (1 / (N : ℚ))) : Ω)
    have hw : Transcendental F w := transcendental_root_of_transcendental' F r ht hN_pos
    have hd0 : (s.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr s.den_pos.ne'
    have hp0 : (p : ℚ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp_pos.ne')
    have hu_eq : (r (Multiplicative.ofAdd (1 / (p : ℚ) ^ n)) : Ω) = w ^ s.den := by
      have h := congrArg Units.val (map_pow r (Multiplicative.ofAdd (1 / (N : ℚ))) s.den)
      rw [← ofAdd_nsmul, show s.den • (1 / (N : ℚ)) = 1 / (p : ℚ) ^ n by
        rw [nsmul_eq_mul]; simp only [N, Nat.cast_mul, Nat.cast_pow]; field_simp [hd0, hp0]] at h
      simpa [w] using h
    let m : ℤ := (p ^ n : ℕ) * s.num
    have hs_eq : (r (Multiplicative.ofAdd s) : Ω) = w ^ m := by
      have h := congrArg Units.val (map_zpow r (Multiplicative.ofAdd (1 / (N : ℚ))) m)
      have hq : m • (1 / (N : ℚ)) = s := by
        rw [zsmul_eq_mul]; simp only [m, N, Int.cast_mul, Nat.cast_mul, Nat.cast_pow]
        calc ((p ^ n : ℕ) : ℚ) * (s.num : ℚ) * (1 / ((p : ℚ) ^ n * (s.den : ℚ)))
            = (s.num : ℚ) / (s.den : ℚ) := by push_cast; field_simp [hd0, hp0]
          _ = s := Rat.num_div_den s
      rw [← ofAdd_zsmul, hq] at h; simpa [w] using h
    have heq_w : (w ^ s.den - 1) ^ k = algebraMap F Ω (c : F) * w ^ m := by
      have hcoe : ((charPPuiseuxElem F r p n - 1 : puiseuxField F r) : Ω) =
          (r (Multiplicative.ofAdd (1 / (p : ℚ) ^ n)) : Ω) - 1 := rfl
      rw [hcoe, hu_eq, hs_eq] at hcs; exact hcs
    let P : F[X] := Polynomial.X ^ (-m).toNat * (Polynomial.X ^ s.den - 1) ^ k -
      Polynomial.C (c : F) * Polynomial.X ^ m.toNat
    have hP0 : Polynomial.aeval w P = 0 := by
      simp only [P, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one]
      rw [heq_w]
      have hw_ne : w ≠ 0 := (r (Multiplicative.ofAdd (1 / (N : ℚ)))).ne_zero
      have hexp : (((-m).toNat : ℤ) + m) = (m.toNat : ℤ) := by omega
      have hpow : w ^ (-m).toNat * w ^ m = w ^ m.toNat := by
        rw [show w ^ (-m).toNat = w ^ ((-m).toNat : ℤ) from (zpow_natCast w _).symm,
          ← zpow_add₀ hw_ne, hexp, zpow_natCast]
      calc w ^ (-m).toNat * (algebraMap F Ω (c : F) * w ^ m) - algebraMap F Ω (c : F) * w ^ m.toNat
          = algebraMap F Ω (c : F) * (w ^ (-m).toNat * w ^ m) -
              algebraMap F Ω (c : F) * w ^ m.toNat := by ring
        _ = 0 := by rw [hpow, sub_self]
    have heval1 := congrArg (Polynomial.eval (1 : F)) ((transcendental_iff.mp hw) P hP0)
    simp [P, zero_pow hk0] at heval1

/-- For a prime `p`, the additive group `ℤ[1/p]` is not free over `ℤ` because `1` is divisible
by `p^n` for every `n`. -/
theorem not_moduleFree_dyadicSubgroup (p : ℕ) [Fact p.Prime] :
    ¬ Module.Free ℤ (dyadicSubgroup p) := by
  intro hfree
  let b := Module.Free.chooseBasis ℤ (dyadicSubgroup p)
  let x : dyadicSubgroup p := ⟨1, (mem_dyadicSubgroup_iff).mpr ⟨1, 0, by simp⟩⟩
  have hrepr_ne : b.repr x ≠ 0 := fun h0 ↦
    one_ne_zero (congrArg Subtype.val (b.repr.injective (h0.trans (map_zero _).symm)))
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hrepr_ne
  let c : ℤ := b.repr x i
  have hc_ne : c ≠ 0 := Finsupp.mem_support_iff.mp hi
  have hdvd : ∀ n : ℕ, (p ^ n : ℤ) ∣ c := fun n ↦ by
    let y : dyadicSubgroup p := ⟨1 / (p : ℚ) ^ n, (mem_dyadicSubgroup_iff).mpr ⟨1, n, by simp⟩⟩
    have hxy : x = (p ^ n : ℤ) • y := Subtype.ext (by
      change (1 : ℚ) = (p ^ n : ℤ) • (1 / (p : ℚ) ^ n)
      have hp0 : (p : ℚ) ^ n ≠ 0 :=
        pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      rw [zsmul_eq_mul]; push_cast; exact (mul_one_div_cancel hp0).symm)
    exact ⟨b.repr y i, by dsimp only [c]; rw [hxy, map_zsmul, Finsupp.smul_apply, smul_eq_mul]⟩
  let n := c.natAbs
  have hle : p ^ n ≤ n :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hc_ne) (Int.natCast_dvd.mp (by simpa using hdvd n))
  have h2le : 2 ^ n ≤ p ^ n := Nat.pow_le_pow_left (Fact.out : p.Prime).two_le n
  have hlt : n < 2 ^ n := Nat.lt_two_pow_self
  omega

/-- **Remark 4.6 (`rem:char-p`)**: In positive characteristic `p > 0`, the one-variable Puiseux
quotient `P(F, t) = F(t^ℚ)^× / (F^× t^ℚ)` is not a free abelian group. -/
theorem not_moduleFree_puiseuxQuotient_charP (r : Multiplicative ℚ →* Ωˣ)
    (ht : Transcendental F (r (Multiplicative.ofAdd (1 : ℚ)) : Ω))
    (p : ℕ) [Fact p.Prime] [CharP F p] :
    ¬ Module.Free ℤ (Additive (PuiseuxQuotient F r)) := by
  intro hfree
  let f := charPPuiseuxHom F r ht p
  let e : f.range ≃+ dyadicSubgroup p := (AddEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h ↦ charPPuiseuxHom_injective F r ht p (congrArg Subtype.val h),
      f.rangeRestrict_surjective⟩).symm
  exact not_moduleFree_dyadicSubgroup p
    (Module.Free.of_equiv' (moduleFree_of_addSubgroup f.range) e.toIntLinearEquiv)

/-- **Remark 4.6 (`rem:char-p`, positive `p` form)**: In characteristic `p > 0` (without an
explicit `Fact p.Prime` instance), `P(F, t)` is not a free abelian group. -/
theorem not_moduleFree_puiseuxQuotient_of_charP_pos (r : Multiplicative ℚ →* Ωˣ)
    (ht : Transcendental F (r (Multiplicative.ofAdd (1 : ℚ)) : Ω))
    {p : ℕ} (hp : 0 < p) [CharP F p] :
    ¬ Module.Free ℤ (Additive (PuiseuxQuotient F r)) := by
  have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero F p).resolve_right hp.ne'⟩
  exact not_moduleFree_puiseuxQuotient_charP F r ht p

/-- Specialization of Remark 4.6 to the canonical Puiseux quotient inside
`AlgebraicClosure (RatFunc F)` in characteristic `p > 0`. -/
theorem not_moduleFree_canonicalPuiseuxQuotient_charP {p : ℕ} (hp : 0 < p) [CharP F p] :
    ¬ Module.Free ℤ (Additive (CanonicalPuiseuxQuotient F)) :=
  not_moduleFree_puiseuxQuotient_of_charP_pos F (canonicalPuiseuxPowers F)
    (canonicalPuiseuxPowers_transcendental F) hp

end CharP

end Papers.arxiv_2608_10381
