module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Octavio A. Agustín-Aquino, "The
   Wang--Sun Sum over Affine Derangements", arXiv:2610.02806, https://arxiv.org/abs/2610.02806.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.02806/README.md.
-/

public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Papers.arxiv_2610_02806.Defs

import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Data.ZMod.Divisibility
import TauCeti.RingTheory.ZMod.UnitsTwoPow

/-!
# Permutation Signs and Local Multiplicities for Affine Maps on `ZMod n`

This module formalizes permutation sign evaluations for affine transformations
`x ↦ v * x + u` on `ZMod n` and V. Sita Ramaiah's character/indicator identity for
local unit multiplicities `N_n(σ) = |{v ∈ (ZMod n)ˣ : gcd(1 - v, n) = σ}|`.

## Main declarations

- `sign_affineElem`: sign multiplicativity splitting `affineElem u v` into translation
  and linear parts.
- `sign_affineElem_translation`, `sign_affineElem_translation_units`: translation sign
  `(-1) ^ u.val` for even `n`.
- `sum_neg_one_pow_modEq`, `sum_zmod_neg_one_pow_modEq`: residue class sign sum
  `\sum_{u \equiv -r \pmod \sigma} (-1)^u = (n / \sigma) (-1)^r`.
- `sign_affineElem_mulLeft`, `sign_affineElem_mulLeft_int`: Lerch's sign formula
  `(-1) ^ ((v - 1)(n/2 - 1)/2)` for unit multiplication on `ZMod n`, proven via Chinese
  remainder reduction and `TauCeti.ZMod.unitsTwoPowEquiv`.
- `sign_affineElem_mulLeft_eq_epsSign`: identification of the multiplication sign with
  `epsSign n (sigmaParam n v)`.
- `sitaRamaiah_sum`, `sitaRamaiah_sum_units`: V. Sita Ramaiah's identity
  `\sum_{v \perp n} f(\gcd(v - 1, n)) = \varphi(n) \sum_{d \mid n} (\mu * f)(d) / \varphi(d)`.
- `localCount_mul_of_coprime`, `localCount_prime_pow`, `localCount_eq_prod_primeFactors`,
  `localCount_eq_prod_primeFactors_formula`, `sum_divisors_localCount`: multiplicativity,
  prime-power evaluation, factorization product, and divisor sum of `localCount`.

## Source correspondence

Formalizes Section 3 (lines 206--326) of Octavio A. Agustín-Aquino, *The Wang--Sun Sum over
Affine Derangements* (`arXiv:2610.02806`).
-/

public section

namespace Papers.arxiv_2610_02806

/-! ### Splitting affine permutation signs -/

/-- The permutation sign of `affineElem u v` splits as the sign of the translation
`affineElem u 1` times the sign of the linear scaling `affineElem 0 v`. -/
theorem sign_affineElem {n : ℕ} [NeZero n] (u : ZMod n) (v : (ZMod n)ˣ) :
    Equiv.Perm.sign (MulAction.toPerm (affineElem u v) : Equiv.Perm (ZMod n)) =
      Equiv.Perm.sign (MulAction.toPerm (affineElem u (1 : (ZMod n)ˣ)) : Equiv.Perm (ZMod n)) *
        Equiv.Perm.sign (MulAction.toPerm (affineElem (0 : ZMod n) v) : Equiv.Perm (ZMod n)) := by
  have hmul : affineElem u v = affineElem u (1 : (ZMod n)ˣ) * affineElem (0 : ZMod n) v := by
    rw [affineElem_mul, Units.val_one, mul_zero, add_zero, one_mul]
  have hperm :
      (MulAction.toPerm (affineElem u v) : Equiv.Perm (ZMod n)) =
        (MulAction.toPerm (affineElem u (1 : (ZMod n)ˣ)) : Equiv.Perm (ZMod n)) *
          (MulAction.toPerm (affineElem (0 : ZMod n) v) : Equiv.Perm (ZMod n)) := by
    rw [hmul]
    exact map_mul (MulAction.toPermHom (TauCeti.AffineGroup (ZMod n)) (ZMod n)) _ _
  rw [hperm, Equiv.Perm.sign_mul]

/-- Integer-coerced splitting of the permutation sign of `affineElem u v`. -/
theorem sign_affineElem_int {n : ℕ} [NeZero n] (u : ZMod n) (v : (ZMod n)ˣ) :
    (Equiv.Perm.sign (MulAction.toPerm (affineElem u v) : Equiv.Perm (ZMod n)) : ℤ) =
      (Equiv.Perm.sign
          (MulAction.toPerm (affineElem u (1 : (ZMod n)ˣ)) : Equiv.Perm (ZMod n)) : ℤ) *
        (Equiv.Perm.sign
          (MulAction.toPerm (affineElem (0 : ZMod n) v) : Equiv.Perm (ZMod n)) : ℤ) := by
  rw [sign_affineElem, Units.val_mul]

/-! ### Translation signs and residue class sums -/

private theorem toPerm_affineElem_translation {n : ℕ} (u : ZMod n) :
    (MulAction.toPerm (affineElem u (1 : (ZMod n)ˣ)) : Equiv.Perm (ZMod n)) =
      Equiv.addLeft u := by
  ext x
  simp

private theorem addLeft_one_pow_apply {n : ℕ} (k : ℕ) (x : ZMod n) :
    ((Equiv.addLeft (1 : ZMod n) ^ k) x) = (k : ZMod n) + x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    change (1 : ZMod n) + ((k : ZMod n) + x) = ((k + 1 : ℕ) : ZMod n) + x
    push_cast
    ring

private theorem addLeft_one_pow {n : ℕ} [NeZero n] (u : ZMod n) :
    Equiv.addLeft u = (Equiv.addLeft (1 : ZMod n)) ^ u.val := by
  ext x
  rw [addLeft_one_pow_apply, ZMod.natCast_zmod_val]
  rfl

private theorem isCycle_addLeft_one {n : ℕ} [NeZero n] (hn2 : 2 ≤ n) :
    (Equiv.addLeft (1 : ZMod n)).IsCycle := by
  have h10 : (1 : ZMod n) ≠ 0 := by
    rw [ne_eq, ZMod.one_eq_zero_iff]
    omega
  refine ⟨0, by simpa using h10, fun {y} _ ↦ ?_⟩
  refine ⟨(y.val : ℤ), ?_⟩
  rw [zpow_natCast, addLeft_one_pow_apply, ZMod.natCast_zmod_val, add_zero]

private theorem card_support_addLeft_one {n : ℕ} [NeZero n] (hn2 : 2 ≤ n) :
    (Equiv.addLeft (1 : ZMod n)).support.card = n := by
  have h10 : (1 : ZMod n) ≠ 0 := by
    rw [ne_eq, ZMod.one_eq_zero_iff]
    omega
  have hsupp : (Equiv.addLeft (1 : ZMod n)).support = Finset.univ := by
    ext x
    simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
    intro h
    change (1 : ZMod n) + x = x at h
    apply h10
    exact add_right_cancel (h.trans (zero_add x).symm)
  rw [hsupp, Finset.card_univ, ZMod.card]

/-- For even `n ≠ 0`, the translation `x ↦ x + u` on `ZMod n` has `ℤˣ`-valued sign
`(-1 : ℤˣ) ^ u.val`. -/
theorem sign_affineElem_translation_units {n : ℕ} [NeZero n] (hn : Even n) (u : ZMod n) :
    Equiv.Perm.sign (MulAction.toPerm (affineElem u (1 : (ZMod n)ˣ)) : Equiv.Perm (ZMod n)) =
      (-1 : ℤˣ) ^ u.val := by
  have hn0 : n ≠ 0 := NeZero.ne n
  obtain ⟨m, hm⟩ := hn.two_dvd
  have hm0 : m ≠ 0 := by
    intro h
    apply hn0
    rw [hm, h, mul_zero]
  have hn2 : 2 ≤ n := by omega
  have hcyc : (Equiv.addLeft (1 : ZMod n)).IsCycle := isCycle_addLeft_one hn2
  have hsign1 : Equiv.Perm.sign (Equiv.addLeft (1 : ZMod n)) = -1 := by
    rw [hcyc.sign, card_support_addLeft_one hn2, hn.neg_one_pow]
  rw [toPerm_affineElem_translation, addLeft_one_pow, map_pow, hsign1]

/-- For even `n ≠ 0`, the translation `x ↦ x + u` on `ZMod n` has integer sign `(-1) ^ u.val`. -/
theorem sign_affineElem_translation {n : ℕ} [NeZero n] (hn : Even n) (u : ZMod n) :
    (Equiv.Perm.sign (MulAction.toPerm (affineElem u (1 : (ZMod n)ˣ)) : Equiv.Perm (ZMod n)) : ℤ) =
      (-1 : ℤ) ^ u.val := by
  rw [sign_affineElem_translation_units hn u]
  simp

private theorem neg_one_pow_eq_of_mod_two_eq {a b : ℕ} (h : (2 : ℤ) ∣ (a : ℤ) + b) :
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
  obtain ⟨k, hk⟩ := h
  have heven : Even (a + b) := Nat.even_iff.mpr (by omega)
  rw [Nat.even_add] at heven
  rcases Nat.even_or_odd a with ha | ha
  · rw [ha.neg_one_pow, (heven.mp ha).neg_one_pow]
  · have hb : Odd b := by
      rw [← Nat.not_even_iff_odd]
      intro hb_even
      exact (Nat.not_even_iff_odd.mpr ha) (heven.mpr hb_even)
    rw [ha.neg_one_pow, hb.neg_one_pow]

/-- For even `n ≠ 0` and `σ = sigmaParam n v`, summing `(-1) ^ u` over `0 ≤ u < n` in the
congruence class `u ≡ -r [ZMOD σ]` gives `(n / σ : ℤ) * (-1) ^ r`. -/
theorem sum_neg_one_pow_modEq {n : ℕ} [NeZero n] (hn : Even n) (v : (ZMod n)ˣ)
    {σ : ℕ} (hσ : σ = sigmaParam n v) (r : ℕ) :
    ∑ u ∈ (Finset.range n).filter (fun u : ℕ ↦ (u : ℤ) ≡ -(r : ℤ) [ZMOD σ]), (-1 : ℤ) ^ u =
      (n / σ : ℤ) * (-1 : ℤ) ^ r := by
  have hσ_pos : 0 < σ := hσ ▸ sigmaParam_pos v
  have hσ_ne : σ ≠ 0 := hσ_pos.ne'
  have hσ_dvd : σ ∣ n := hσ ▸ sigmaParam_dvd n v
  have hσ_even : Even σ := hσ ▸ even_sigmaParam v hn
  have : NeZero σ := ⟨hσ_ne⟩
  let m : ℕ := n / σ
  have hσm : σ * m = n := Nat.mul_div_cancel' hσ_dvd
  let r₀ : ℕ := ((-(r : ℤ)) : ZMod σ).val
  have hr₀_lt : r₀ < σ := ZMod.val_lt _
  have hr₀_mod : (r₀ : ℤ) ≡ -(r : ℤ) [ZMOD σ] := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_neg,
      Int.cast_natCast]
  have hr₀_sign : (-1 : ℤ) ^ r₀ = (-1 : ℤ) ^ r := by
    obtain ⟨t, ht⟩ := hr₀_mod.symm.dvd
    have h2σ : (2 : ℤ) ∣ (σ : ℤ) := Int.natCast_dvd_natCast.mpr hσ_even.two_dvd
    have h2sum : (2 : ℤ) ∣ (r₀ : ℤ) + r := by
      refine dvd_trans h2σ ⟨t, ?_⟩
      linarith
    exact neg_one_pow_eq_of_mod_two_eq h2sum
  let φ : ℕ → ℕ := fun j ↦ j * σ + r₀
  have hmaps : ∀ j ∈ Finset.range m,
      φ j ∈ (Finset.range n).filter (fun u : ℕ ↦ (u : ℤ) ≡ -(r : ℤ) [ZMOD σ]) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · calc
        j * σ + r₀ < j * σ + σ := Nat.add_lt_add_left hr₀_lt _
        _ = (j + 1) * σ := by ring
        _ ≤ m * σ := Nat.mul_le_mul_right σ hj
        _ = n := by rw [mul_comm, hσm]
    · have hmod_j : ((j * σ + r₀ : ℕ) : ℤ) ≡ (r₀ : ℤ) [ZMOD σ] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨-(j : ℤ), ?_⟩
        push_cast
        ring
      exact hmod_j.trans hr₀_mod
  have hinj : Set.InjOn φ (Finset.range m : Set ℕ) := by
    intro j₁ _ j₂ _ h
    dsimp [φ] at h
    exact Nat.eq_of_mul_eq_mul_right hσ_pos (Nat.add_right_cancel h)
  have hsurj : Set.SurjOn φ (Finset.range m : Set ℕ)
      ((Finset.range n).filter (fun u : ℕ ↦ (u : ℤ) ≡ -(r : ℤ) [ZMOD σ]) : Set ℕ) := by
    intro u hu
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hu
    have hu_mod : (u : ℤ) ≡ (r₀ : ℤ) [ZMOD σ] := hu.2.trans hr₀_mod.symm
    have hu_mod_nat : u % σ = r₀ := by
      have hcast : (u : ZMod σ) = (r₀ : ZMod σ) := by
        rw [← Int.cast_natCast (R := ZMod σ), ← Int.cast_natCast (R := ZMod σ),
          ZMod.intCast_eq_intCast_iff]
        exact hu_mod
      rw [ZMod.natCast_eq_natCast_iff'] at hcast
      rw [hcast, Nat.mod_eq_of_lt hr₀_lt]
    have hdiv_lt : u / σ < m := by
      have hmul_lt : (u / σ) * σ < m * σ := by
        calc
          (u / σ) * σ ≤ (u / σ) * σ + u % σ := Nat.le_add_right _ _
          _ = u := by rw [mul_comm, Nat.div_add_mod]
          _ < n := hu.1
          _ = m * σ := by rw [mul_comm, hσm]
      exact Nat.lt_of_mul_lt_mul_right hmul_lt
    refine ⟨u / σ, Finset.mem_coe.mpr (Finset.mem_range.mpr hdiv_lt), ?_⟩
    dsimp [φ]
    rw [← hu_mod_nat, mul_comm (u / σ) σ, Nat.div_add_mod]
  have hsum :
      ∑ u ∈ (Finset.range n).filter (fun u : ℕ ↦ (u : ℤ) ≡ -(r : ℤ) [ZMOD σ]), (-1 : ℤ) ^ u =
        ∑ j ∈ Finset.range m, (-1 : ℤ) ^ (φ j) := by
    symm
    exact Finset.sum_nbij φ hmaps hinj hsurj fun _ _ ↦ rfl
  rw [hsum]
  have hterm : ∀ j ∈ Finset.range m, (-1 : ℤ) ^ (φ j) = (-1 : ℤ) ^ r := by
    intro j _
    dsimp [φ]
    rw [pow_add, mul_comm j σ, pow_mul, hσ_even.neg_one_pow, one_pow, one_mul, hr₀_sign]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  congr 1

/-- `ZMod n` version of the residue class sign sum: summing `(-1) ^ u.val` over `u : ZMod n`
satisfying `(u.val : ℤ) ≡ -(r : ℤ) [ZMOD σ]` gives `(n / σ : ℤ) * (-1) ^ r`. -/
theorem sum_zmod_neg_one_pow_modEq {n : ℕ} [NeZero n] (hn : Even n) (v : (ZMod n)ˣ)
    {σ : ℕ} (hσ : σ = sigmaParam n v) (r : ℕ) :
    ∑ u ∈ (Finset.univ : Finset (ZMod n)).filter
        (fun u ↦ (u.val : ℤ) ≡ -(r : ℤ) [ZMOD σ]), (-1 : ℤ) ^ u.val =
      (n / σ : ℤ) * (-1 : ℤ) ^ r := by
  have hbij :
      ∑ u ∈ (Finset.univ : Finset (ZMod n)).filter
          (fun u ↦ (u.val : ℤ) ≡ -(r : ℤ) [ZMOD σ]), (-1 : ℤ) ^ u.val =
        ∑ k ∈ (Finset.range n).filter
          (fun k : ℕ ↦ (k : ℤ) ≡ -(r : ℤ) [ZMOD σ]), (-1 : ℤ) ^ k := by
    refine Finset.sum_nbij (fun u : ZMod n ↦ u.val) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro u hu
      rw [Finset.mem_filter] at hu ⊢
      exact ⟨Finset.mem_range.mpr (ZMod.val_lt u), hu.2⟩
    · intro u₁ _ u₂ _ h
      exact ZMod.val_injective n h
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
      refine ⟨(k : ZMod n), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩),
        ZMod.val_natCast_of_lt hk.1⟩
      rw [ZMod.val_natCast_of_lt hk.1]
      exact hk.2
  rw [hbij]
  exact sum_neg_one_pow_modEq hn v hσ r

/-- Summing the translation signs `sign(e^u.1)` over `u : ZMod n` in the congruence class
`(u.val : ℤ) ≡ -(r : ℤ) [ZMOD σ]` gives `(n / σ : ℤ) * (-1) ^ r`. -/
theorem sum_zmod_translation_sign_modEq {n : ℕ} [NeZero n] (hn : Even n) (v : (ZMod n)ˣ)
    {σ : ℕ} (hσ : σ = sigmaParam n v) (r : ℕ) :
    ∑ u ∈ (Finset.univ : Finset (ZMod n)).filter
        (fun u ↦ (u.val : ℤ) ≡ -(r : ℤ) [ZMOD σ]),
        (Equiv.Perm.sign (MulAction.toPerm (affineElem u (1 : (ZMod n)ˣ)) :
          Equiv.Perm (ZMod n)) : ℤ) =
      (n / σ : ℤ) * (-1 : ℤ) ^ r := by
  have hcongr :
      ∑ u ∈ (Finset.univ : Finset (ZMod n)).filter
          (fun u ↦ (u.val : ℤ) ≡ -(r : ℤ) [ZMOD σ]),
          (Equiv.Perm.sign (MulAction.toPerm (affineElem u (1 : (ZMod n)ˣ)) :
            Equiv.Perm (ZMod n)) : ℤ) =
        ∑ u ∈ (Finset.univ : Finset (ZMod n)).filter
          (fun u ↦ (u.val : ℤ) ≡ -(r : ℤ) [ZMOD σ]), (-1 : ℤ) ^ u.val := by
    refine Finset.sum_congr rfl fun u _ ↦ sign_affineElem_translation hn u
  rw [hcongr]
  exact sum_zmod_neg_one_pow_modEq hn v hσ r

/-! ### Lerch's multiplication sign formula -/

private def mulLeftPermHom (n : ℕ) : (ZMod n)ˣ →* Equiv.Perm (ZMod n) where
  toFun v := MulAction.toPerm (affineElem (0 : ZMod n) v)
  map_one' := by
    ext x
    simp
  map_mul' v₁ v₂ := by
    ext x
    simp [mul_assoc]

private lemma mulLeftPermHom_apply {n : ℕ} (v : (ZMod n)ˣ) (x : ZMod n) :
    mulLeftPermHom n v x = (v : ZMod n) * x := by
  simp [mulLeftPermHom]

private def sgnMulHom (n : ℕ) [NeZero n] : (ZMod n)ˣ →* ℤˣ :=
  Equiv.Perm.sign.comp (mulLeftPermHom n)

private lemma sgnMulHom_apply {n : ℕ} [NeZero n] (v : (ZMod n)ˣ) :
    sgnMulHom n v =
      Equiv.Perm.sign (MulAction.toPerm (affineElem (0 : ZMod n) v) : Equiv.Perm (ZMod n)) :=
  rfl

private theorem sgnMulHom_eq_crt {n m q : ℕ} [NeZero n] [NeZero m] [NeZero q]
    (hmq : m * q = n) (hcop : m.Coprime q) (hm : m ∣ n) (hq : q ∣ n) (v : (ZMod n)ˣ) :
    sgnMulHom n v =
      (sgnMulHom m (ZMod.unitsMap hm v)) ^ q * (sgnMulHom q (ZMod.unitsMap hq v)) ^ m := by
  let e : ZMod n ≃+* ZMod m × ZMod q :=
    (ZMod.ringEquivCongr hmq.symm).trans (ZMod.chineseRemainder hcop)
  let v₁ : (ZMod m)ˣ := ZMod.unitsMap hm v
  let v₂ : (ZMod q)ˣ := ZMod.unitsMap hq v
  let pL : Equiv.Perm (ZMod m × ZMod q) :=
    Equiv.prodCongrLeft (fun _ : ZMod q ↦ mulLeftPermHom m v₁)
  let pR : Equiv.Perm (ZMod m × ZMod q) :=
    Equiv.prodCongrRight (fun _ : ZMod m ↦ mulLeftPermHom q v₂)
  have hf1 : (RingHom.fst (ZMod m) (ZMod q)).comp e.toRingHom = ZMod.castHom hm (ZMod m) :=
    Subsingleton.elim _ _
  have hf2 : (RingHom.snd (ZMod m) (ZMod q)).comp e.toRingHom = ZMod.castHom hq (ZMod q) :=
    Subsingleton.elim _ _
  have he_v1 : (e (v : ZMod n)).1 = (v₁ : ZMod m) := by
    change ((RingHom.fst (ZMod m) (ZMod q)).comp e.toRingHom) (v : ZMod n) = _
    rw [hf1]
    rfl
  have he_v2 : (e (v : ZMod n)).2 = (v₂ : ZMod q) := by
    change ((RingHom.snd (ZMod m) (ZMod q)).comp e.toRingHom) (v : ZMod n) = _
    rw [hf2]
    rfl
  have heq : ∀ x : ZMod n, e (mulLeftPermHom n v x) = (pL * pR) (e x) := by
    intro x
    rw [mulLeftPermHom_apply, map_mul]
    ext
    · simp [pL, pR, Equiv.Perm.mul_apply, mulLeftPermHom_apply, he_v1]
    · simp [pL, pR, Equiv.Perm.mul_apply, mulLeftPermHom_apply, he_v2]
  change Equiv.Perm.sign (mulLeftPermHom n v) =
    (sgnMulHom m v₁) ^ q * (sgnMulHom q v₂) ^ m
  rw [Equiv.Perm.sign_eq_sign_of_equiv (mulLeftPermHom n v) (pL * pR) e.toEquiv heq,
    Equiv.Perm.sign_mul, Equiv.Perm.sign_prodCongrLeft, Equiv.Perm.sign_prodCongrRight]
  simp only [Finset.prod_const, Finset.card_univ, ZMod.card]
  rfl

private theorem sgnMulHom_two_pow_neg_one (e : ℕ) :
    sgnMulHom (2 ^ (e + 2)) (-1) = -1 := by
  let M : ℕ := 2 ^ (e + 2)
  let τ : Equiv.Perm (ZMod M) := mulLeftPermHom M (-1)
  have hτ_apply : ∀ x : ZMod M, τ x = -x := fun x ↦ by
    rw [mulLeftPermHom_apply, Units.val_neg, Units.val_one, neg_one_mul]
  have hτ2 : τ ^ 2 = 1 := by
    ext x
    rw [sq, Equiv.Perm.mul_apply, hτ_apply, hτ_apply, neg_neg, Equiv.Perm.one_apply]
  have hsign := Equiv.Perm.sign_of_pow_two_eq_one hτ2
  have hfixed_iff : ∀ x : ZMod M, x ∈ Function.fixedPoints τ ↔
      x = 0 ∨ x = ((2 ^ (e + 1) : ℕ) : ZMod M) := by
    intro x
    rw [Function.mem_fixedPoints_iff, hτ_apply, ZMod.neg_eq_self_iff]
    constructor
    · rintro (rfl | hx)
      · exact Or.inl rfl
      · right
        have hM : M = 2 * 2 ^ (e + 1) := by dsimp [M]; ring
        have hval : x.val = 2 ^ (e + 1) := by omega
        rw [← ZMod.natCast_zmod_val x, hval]
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · right
        have hlt : 2 ^ (e + 1) < M := by
          dsimp [M]
          exact Nat.pow_lt_pow_right (by omega) (by omega)
        rw [ZMod.val_natCast_of_lt hlt]
        dsimp [M]
        ring
  have hne : (0 : ZMod M) ≠ ((2 ^ (e + 1) : ℕ) : ZMod M) := by
    intro h
    have hlt : 2 ^ (e + 1) < M := by
      dsimp [M]
      exact Nat.pow_lt_pow_right (by omega) (by omega)
    have hval := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_natCast_of_lt hlt] at hval
    exact absurd hval.symm (by positivity)
  have hfixed_card : Fintype.card (Function.fixedPoints τ) = 2 := by
    have hset : (Finset.univ.filter (fun x : ZMod M ↦ x ∈ Function.fixedPoints τ)) =
        {0, ((2 ^ (e + 1) : ℕ) : ZMod M)} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfixed_iff, Finset.mem_insert,
        Finset.mem_singleton]
    have hcard_sub : Fintype.card (Function.fixedPoints τ) =
        (Finset.univ.filter (fun x : ZMod M ↦ x ∈ Function.fixedPoints τ)).card := by
      rw [Fintype.card_subtype]
    rw [hcard_sub, hset, Finset.card_pair hne]
  have hcard : Fintype.card (ZMod M) = 2 ^ (e + 2) := ZMod.card M
  have hhalf : (Fintype.card (ZMod M) - Fintype.card (Function.fixedPoints τ)) / 2 =
      2 ^ (e + 1) - 1 := by
    rw [hcard, hfixed_card]
    have hpow : 2 ^ (e + 2) = 2 * 2 ^ (e + 1) := by ring
    omega
  have hodd : Odd (2 ^ (e + 1) - 1) := by
    have hpow : 2 ^ (e + 1) = 2 * 2 ^ e := by ring
    refine ⟨2 ^ e - 1, ?_⟩
    have hpos : 1 ≤ 2 ^ e := Nat.one_le_pow _ _ (by omega)
    omega
  rw [sgnMulHom_apply]
  change Equiv.Perm.sign τ = -1
  rw [hsign, hhalf, hodd.neg_one_pow]

private theorem sgnMulHom_two_pow_unitFive (e : ℕ) :
    sgnMulHom (2 ^ (e + 2)) ZMod.unitFive = 1 := by
  classical
  let M : ℕ := 2 ^ (e + 2)
  let g : Equiv.Perm (ZMod M) := mulLeftPermHom M ZMod.unitFive
  let k : Equiv.Perm (ZMod M) := mulLeftPermHom M (-1)
  have hg_apply : ∀ x : ZMod M, g x = 5 * x := fun x ↦ by
    rw [mulLeftPermHom_apply, ZMod.coe_unitFive]
  have hk_apply : ∀ x : ZMod M, k x = -x := fun x ↦ by
    rw [mulLeftPermHom_apply, Units.val_neg, Units.val_one, neg_one_mul]
  have hk_sq : k * k = 1 := by
    ext x
    rw [Equiv.Perm.mul_apply, hk_apply, hk_apply, neg_neg, Equiv.Perm.one_apply]
  have hk_inv : k⁻¹ = k := inv_eq_of_mul_eq_one_right hk_sq
  have hkg : k * g * k⁻¹ = g := by
    ext x
    rw [hk_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hk_apply, hg_apply, hk_apply,
      hg_apply, mul_neg, neg_neg]
  have hprod_sign : Equiv.Perm.sign g = ∏ c ∈ g.cycleFactorsFinset, Equiv.Perm.sign c := by
    rw [Equiv.Perm.sign_of_cycleType', Equiv.Perm.cycleType_def]
    have hmap :
        (Multiset.map (fun n ↦ -(-1 : ℤˣ) ^ n)
            (Multiset.map (Finset.card ∘ Equiv.Perm.support) g.cycleFactorsFinset.1)).prod =
          (Multiset.map (fun c : Equiv.Perm (ZMod M) ↦
            -(-1 : ℤˣ) ^ c.support.card) g.cycleFactorsFinset.1).prod := by
      rw [Multiset.map_map]
      rfl
    rw [hmap]
    change _ = (Multiset.map Equiv.Perm.sign g.cycleFactorsFinset.1).prod
    congr 1
    refine Multiset.map_congr rfl fun c hc ↦ ?_
    have hcyc : c.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
    exact hcyc.sign.symm
  rw [sgnMulHom_apply]
  change Equiv.Perm.sign g = 1
  rw [hprod_sign]
  refine Finset.prod_involution (fun c _ ↦ k * c * k⁻¹) ?_ ?_ ?_ ?_
  · intro c _
    have hs : Equiv.Perm.sign (k * c * k⁻¹) = Equiv.Perm.sign c := by
      rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv,
        mul_right_comm, Int.units_mul_self, one_mul]
    rw [hs, Int.units_mul_self]
  · intro c hc _ hconj
    have hcyc : c.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
    have hcf : ∀ a ∈ c.support, c a = g a := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2
    obtain ⟨x, hx⟩ := hcyc.nonempty_support
    have hcx : c x ≠ x := Equiv.Perm.mem_support.mp hx
    have hckx : c (k x) = k (c x) := by
      have hconj_app := congrArg (fun p : Equiv.Perm (ZMod M) ↦ p (k x)) hconj
      have hkk : k (k x) = x := by
        rw [← Equiv.Perm.mul_apply, hk_sq, Equiv.Perm.one_apply]
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hk_inv, hkk, hk_apply,
        ← hk_apply (c x)] at hconj_app
      exact hconj_app.symm
    have hkx_ne : c (k x) ≠ k x := by
      rw [hckx]
      exact fun h ↦ hcx (k.injective h)
    obtain ⟨j, hj⟩ := hcyc.exists_pow_eq hcx hkx_ne
    have hcj : ∀ t : ℕ, (c ^ t) x ∈ c.support ∧ (c ^ t) x = (g ^ t) x := by
      intro t
      induction t with
      | zero => exact ⟨hx, rfl⟩
      | succ t ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
        refine ⟨Equiv.Perm.apply_mem_support.mpr ih.1, ?_⟩
        rw [hcf _ ih.1, ih.2]
    have hgj : (g ^ j) x = k x := by
      rw [← (hcj j).2, hj]
    have hgj_val : (g ^ j) x = (5 : ZMod M) ^ j * x := by
      clear hj hcj hgj
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply, hg_apply, ih, pow_succ', mul_assoc]
    rw [hgj_val, hk_apply] at hgj
    have hmul_zero : (((5 ^ j + 1 : ℕ) : ZMod M)) * x = 0 := by
      push_cast
      rw [add_mul, one_mul, hgj, neg_add_cancel]
    have hmod4 : ((5 ^ j + 1 : ℕ) : ZMod 4) = 2 := by
      push_cast
      have h5 : (5 : ZMod 4) = 1 := by decide
      rw [h5, one_pow]
      decide
    have hdvd2 : 2 ∣ 5 ^ j + 1 := by
      have hmod2 : ((5 ^ j + 1 : ℕ) : ZMod 2) = 0 := by
        push_cast
        have h5 : (5 : ZMod 2) = 1 := by decide
        rw [h5, one_pow]
        decide
      exact (ZMod.natCast_eq_zero_iff (5 ^ j + 1) 2).mp hmod2
    have hnotdvd4 : ¬ 4 ∣ 5 ^ j + 1 := by
      intro h4
      rw [← ZMod.natCast_eq_zero_iff, hmod4] at h4
      revert h4
      decide
    obtain ⟨m, hm⟩ := hdvd2
    have hm_odd : Odd m := by
      rw [Nat.odd_iff]
      by_contra h
      have h2m : 2 ∣ m := by omega
      obtain ⟨t, rfl⟩ := h2m
      apply hnotdvd4
      exact ⟨t, by omega⟩
    have hm_cop : m.Coprime M := by
      dsimp [M]
      exact (Nat.coprime_two_right.mpr hm_odd).pow_right (e + 2)
    have hunit_m : IsUnit (m : ZMod M) := (ZMod.isUnit_iff_coprime m M).mpr hm_cop
    have h2x : (2 : ZMod M) * x = 0 := by
      have h1 : ((2 : ZMod M) * x) * (m : ZMod M) = 0 := by
        calc
          ((2 : ZMod M) * x) * (m : ZMod M) = ((2 * m : ℕ) : ZMod M) * x := by
            push_cast; ring
          _ = ((5 ^ j + 1 : ℕ) : ZMod M) * x := by rw [← hm]
          _ = 0 := hmul_zero
      exact hunit_m.mul_left_eq_zero.mp h1
    have hgx : g x = x := by
      rw [hg_apply]
      calc
        (5 : ZMod M) * x = x + 2 * ((2 : ZMod M) * x) := by ring
        _ = x + 2 * 0 := by rw [h2x]
        _ = x := by ring
    exact hcx ((hcf x hx).trans hgx)
  · intro c hc
    rw [← hkg, Equiv.Perm.mem_cycleFactorsFinset_conj]
    exact hc
  · intro c _
    simp only [hk_inv, mul_assoc, hk_sq, mul_one]
    rw [← mul_assoc k k c, hk_sq, one_mul]

/-- Lerch's sign formula (`ℤˣ` version): for even `n ≠ 0` and `v : (ZMod n)ˣ`,
multiplication by `v` on `ZMod n` has sign `(-1 : ℤˣ) ^ ((v.val - 1) * (n / 2 - 1) / 2)`. -/
theorem sign_affineElem_mulLeft_units {n : ℕ} [NeZero n] (hn : Even n) (v : (ZMod n)ˣ) :
    Equiv.Perm.sign (MulAction.toPerm (affineElem (0 : ZMod n) v) : Equiv.Perm (ZMod n)) =
      (-1 : ℤˣ) ^ (((v : ZMod n).val - 1) * (n / 2 - 1) / 2) := by
  have hn0 : n ≠ 0 := NeZero.ne n
  obtain ⟨m, hm⟩ := hn.two_dvd
  have hm0 : m ≠ 0 := by
    intro h
    apply hn0
    rw [hm, h, mul_zero]
  have hm_half : n / 2 = m := by omega
  have hv_odd : Odd (v : ZMod n).val := by
    have hcop : (v : ZMod n).val.Coprime n := ZMod.val_coe_unit_coprime v
    rw [Nat.odd_iff]
    by_contra h
    have h2v : 2 ∣ (v : ZMod n).val := by omega
    have h2g : 2 ∣ Nat.gcd (v : ZMod n).val n := Nat.dvd_gcd h2v hn.two_dvd
    rw [hcop] at h2g
    omega
  have hv_pos : 1 ≤ (v : ZMod n).val := hv_odd.pos
  rcases Nat.even_or_odd m with hm_even | hm_odd
  · have h4n : 4 ∣ n := by
      obtain ⟨t, ht⟩ := hm_even.two_dvd
      exact ⟨t, by omega⟩
    let a : ℕ := n.factorization 2
    have ha2 : 2 ≤ a :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp (by simpa using h4n)
    let e : ℕ := a - 2
    have ha_eq : a = e + 2 := by omega
    let q : ℕ := ordCompl[2] n
    have h2a_q : 2 ^ (e + 2) * q = n := by
      rw [← ha_eq]
      exact Nat.ordProj_mul_ordCompl_eq_self n 2
    have hq_pos : 0 < q := Nat.ordCompl_pos 2 hn0
    have hq_odd : Odd q := by
      rw [← Nat.not_even_iff_odd]
      intro hq_even
      exact Nat.not_dvd_ordCompl Nat.prime_two hn0 hq_even.two_dvd
    have hcop : (2 ^ (e + 2)).Coprime q :=
      (Nat.coprime_ordCompl Nat.prime_two hn0).pow_left (e + 2)
    have h2e_dvd : 2 ^ (e + 2) ∣ n := ⟨q, h2a_q.symm⟩
    have hq_dvd : q ∣ n := ⟨2 ^ (e + 2), by rw [mul_comm, h2a_q]⟩
    have : NeZero (2 ^ (e + 2)) := ⟨pow_ne_zero _ (by omega)⟩
    have : NeZero q := ⟨hq_pos.ne'⟩
    let v₁ : (ZMod (2 ^ (e + 2)))ˣ := ZMod.unitsMap h2e_dvd v
    have hcrt := sgnMulHom_eq_crt h2a_q hcop h2e_dvd hq_dvd v
    have h2e_even : Even (2 ^ (e + 2)) := ⟨2 ^ (e + 1), by ring⟩
    have hq_part : (sgnMulHom q (ZMod.unitsMap hq_dvd v)) ^ 2 ^ (e + 2) = 1 := by
      obtain ⟨t, ht⟩ := h2e_even.two_dvd
      rw [ht, pow_mul, Int.units_sq, one_pow]
    have h2e_pow : (sgnMulHom (2 ^ (e + 2)) v₁) ^ q = sgnMulHom (2 ^ (e + 2)) v₁ := by
      obtain ⟨t, ht⟩ := hq_odd
      rw [ht, pow_add, pow_mul, Int.units_sq, one_pow, one_mul, pow_one]
    have hsign_v₁ : sgnMulHom n v = sgnMulHom (2 ^ (e + 2)) v₁ := by
      rw [hcrt, h2e_pow, hq_part, mul_one]
    let p := (TauCeti.ZMod.unitsTwoPowEquiv e v₁).toAdd
    let s : ZMod 2 := p.1
    let k : ZMod (2 ^ e) := p.2
    have hv₁_eq : v₁ = (-1) ^ s.val * ZMod.unitFive ^ k.val := by
      have hp : (TauCeti.ZMod.unitsTwoPowEquiv e).symm (Multiplicative.ofAdd (s, k)) = v₁ := by
        dsimp [s, k, p]
        rw [ofAdd_toAdd, MulEquiv.symm_apply_apply]
      rw [← hp, TauCeti.ZMod.unitsTwoPowEquiv_symm_apply]
    have hsgn_v₁ : sgnMulHom (2 ^ (e + 2)) v₁ = (-1 : ℤˣ) ^ s.val := by
      rw [hv₁_eq, map_mul, map_pow, map_pow, sgnMulHom_two_pow_neg_one e,
        sgnMulHom_two_pow_unitFive e, one_pow, mul_one]
    have h4_2e : 4 ∣ 2 ^ (e + 2) := ⟨2 ^ e, by ring⟩
    have hv_mod4 : ((v : ZMod n).val : ZMod 4) = (-1 : ZMod 4) ^ s.val := by
      have hcomp := congrArg (fun φ : (ZMod n)ˣ →* (ZMod 4)ˣ ↦ (φ v : ZMod 4))
        (ZMod.unitsMap_comp h4_2e h2e_dvd)
      dsimp at hcomp
      change (ZMod.unitsMap h4_2e v₁ : ZMod 4) = (ZMod.unitsMap h4n v : ZMod 4) at hcomp
      have hneg1 : ZMod.unitsMap h4_2e (-1) = (-1 : (ZMod 4)ˣ) := Units.ext (by
        rw [ZMod.unitsMap_val, Units.val_neg, Units.val_one, ZMod.cast_neg h4_2e,
          ZMod.cast_one h4_2e, Units.val_neg, Units.val_one])
      have hlhs : (ZMod.unitsMap h4_2e v₁ : ZMod 4) = (-1 : ZMod 4) ^ s.val := by
        rw [hv₁_eq, map_mul, map_pow, map_pow, hneg1,
          TauCeti.ZMod.unitsMap_unitFive_eq_one e h4_2e, one_pow, mul_one,
          Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
      have hrhs : (ZMod.unitsMap h4n v : ZMod 4) = ((v : ZMod n).val : ZMod 4) := by
        rw [ZMod.unitsMap_val]
        change ZMod.castHom h4n (ZMod 4) (v : ZMod n) = _
        nth_rw 1 [← ZMod.natCast_zmod_val (v : ZMod n)]
        rw [map_natCast]
      rw [← hcomp, hlhs] at hrhs
      exact hrhs.symm
    have hval_mod4 : (v : ZMod n).val % 4 = ((-1 : ZMod 4) ^ s.val).val := by
      rw [← hv_mod4, ZMod.val_natCast]
    have hm_sub_odd : Odd (m - 1) := by
      obtain ⟨t, ht⟩ := hm_even.two_dvd
      have hm2 : 2 ≤ m := by omega
      exact ⟨t - 1, by omega⟩
    rw [← sgnMulHom_apply, hsign_v₁, hsgn_v₁, hm_half]
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) s with hs0 | hs1
    · rw [hs0, ZMod.val_zero, pow_zero]
      have hv_mod4' : (v : ZMod n).val % 4 = 1 := by
        rw [hs0, ZMod.val_zero, pow_zero, show (1 : ZMod 4).val = 1 by decide] at hval_mod4
        exact hval_mod4
      have hdiv_even : 2 ∣ (((v : ZMod n).val - 1) * (m - 1) / 2) := by
        have h4_sub : 4 ∣ (v : ZMod n).val - 1 := by omega
        obtain ⟨t, ht⟩ := h4_sub
        rw [ht, show (4 * t) * (m - 1) = 2 * (2 * (t * (m - 1))) by ring,
          Nat.mul_div_right _ (by omega)]
        exact ⟨t * (m - 1), rfl⟩
      obtain ⟨w, hw⟩ := hdiv_even
      rw [hw, pow_mul, Int.units_sq, one_pow]
    · have hs1_val : (1 : ZMod 2).val = 1 := ZMod.val_one'' (by decide)
      rw [hs1, hs1_val, pow_one] at hval_mod4 ⊢
      have hv_mod4' : (v : ZMod n).val % 4 = 3 := by
        have h3 : (-1 : ZMod 4).val = 3 := by decide
        simpa [h3] using hval_mod4
      have hdiv_odd : Odd (((v : ZMod n).val - 1) * (m - 1) / 2) := by
        have hv_sub_mod4 : ((v : ZMod n).val - 1) % 4 = 2 := by omega
        obtain ⟨t, ht⟩ : ∃ t, (v : ZMod n).val - 1 = 4 * t + 2 :=
          ⟨((v : ZMod n).val - 1) / 4, by omega⟩
        obtain ⟨r, hr⟩ := hm_sub_odd
        rw [ht, hr]
        have hmul_eq : (4 * t + 2) * (2 * r + 1) = 2 * ((2 * t + 1) * (2 * r + 1)) := by ring
        rw [hmul_eq, Nat.mul_div_right _ (by omega)]
        have hodd1 : Odd (2 * t + 1) := ⟨t, rfl⟩
        have hodd2 : Odd (2 * r + 1) := ⟨r, rfl⟩
        exact hodd1.mul hodd2
      exact hdiv_odd.neg_one_pow.symm
  · have hcop : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hm_odd
    have hm2 : 2 ∣ n := ⟨m, hm⟩
    have hmm : m ∣ n := ⟨2, by rw [mul_comm, hm]⟩
    have : NeZero m := ⟨hm0⟩
    have hcrt := sgnMulHom_eq_crt hm.symm hcop hm2 hmm v
    have hmod2 : sgnMulHom 2 (ZMod.unitsMap hm2 v) = 1 := by
      have hu : ZMod.unitsMap hm2 v = 1 := Subsingleton.elim _ _
      rw [hu, map_one]
    have hm_sq : (sgnMulHom m (ZMod.unitsMap hmm v)) ^ 2 = 1 := Int.units_sq _
    have hsgn_one : sgnMulHom n v = 1 := by
      rw [hcrt, hmod2, one_pow, hm_sq, one_mul]
    rw [← sgnMulHom_apply, hsgn_one, hm_half]
    have hm_sub_even : Even (m - 1) := by
      obtain ⟨t, ht⟩ := hm_odd
      exact ⟨t, by omega⟩
    have hv_sub_even : Even ((v : ZMod n).val - 1) := by
      obtain ⟨t, ht⟩ := hv_odd
      exact ⟨t, by omega⟩
    obtain ⟨a, ha⟩ := hv_sub_even.two_dvd
    obtain ⟨b, hb⟩ := hm_sub_even.two_dvd
    have hdiv_even : 2 ∣ (((v : ZMod n).val - 1) * (m - 1) / 2) := by
      rw [ha, hb]
      have hmul_eq : (2 * a) * (2 * b) = 2 * (2 * (a * b)) := by ring
      rw [hmul_eq, Nat.mul_div_right _ (by omega)]
      exact ⟨a * b, rfl⟩
    obtain ⟨w, hw⟩ := hdiv_even
    rw [hw, pow_mul, Int.units_sq, one_pow]

/-- Lerch's sign formula: for even `n ≠ 0` and `v : (ZMod n)ˣ`, multiplication by `v` on
`ZMod n` has integer sign `(-1) ^ ((v.val - 1) * (n / 2 - 1) / 2)`. -/
theorem sign_affineElem_mulLeft {n : ℕ} [NeZero n] (hn : Even n) (v : (ZMod n)ˣ) :
    (Equiv.Perm.sign (MulAction.toPerm (affineElem (0 : ZMod n) v) : Equiv.Perm (ZMod n)) : ℤ) =
      (-1 : ℤ) ^ (((v : ZMod n).val - 1) * (n / 2 - 1) / 2) := by
  rw [sign_affineElem_mulLeft_units hn v]
  simp

private lemma int_mul_half_sub_one_mod_two {n : ℕ} [NeZero n] (hn : Even n) (v : (ZMod n)ˣ)
    {k : ℤ} (hk : (k : ZMod n) = v) :
    (2 : ℤ) ∣ (((v : ZMod n).val : ℤ) - 1) * ((n / 2 : ℤ) - 1) / 2 -
      (k - 1) * ((n / 2 : ℤ) - 1) / 2 := by
  have hdvd_n : (n : ℤ) ∣ ((v : ZMod n).val : ℤ) - k := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
      ZMod.natCast_zmod_val, hk, sub_self]
  obtain ⟨q, hq⟩ := hdvd_n
  obtain ⟨m, hm⟩ := hn.two_dvd
  have hmZ : (n / 2 : ℤ) = m := by omega
  have hnZ : (n : ℤ) = 2 * (m : ℤ) := by exact_mod_cast hm
  rw [hnZ] at hq
  have hk_eq : ((v : ZMod n).val : ℤ) = k + (2 * m) * q := by linarith
  have hm_prod : (2 : ℤ) ∣ (m : ℤ) * ((m : ℤ) - 1) := by
    rcases Int.even_or_odd (m : ℤ) with ⟨t, ht⟩ | ⟨t, ht⟩
    · rw [ht]
      exact ⟨t * (t + t - 1), by ring⟩
    · rw [ht]
      exact ⟨(2 * t + 1) * t, by ring⟩
  obtain ⟨s, hs⟩ := hm_prod
  have hnum : (((v : ZMod n).val : ℤ) - 1) * ((n / 2 : ℤ) - 1) =
      (k - 1) * ((n / 2 : ℤ) - 1) + 2 * (2 * s * q) := by
    rw [hk_eq, hmZ]
    calc
      (k + 2 * ↑m * q - 1) * (↑m - 1)
          = (k - 1) * (↑m - 1) + 2 * (↑m * (↑m - 1)) * q := by ring
      _ = (k - 1) * (↑m - 1) + 2 * (2 * s) * q := by rw [hs]
      _ = (k - 1) * (↑m - 1) + 2 * (2 * s * q) := by ring
  rw [hnum, Int.add_mul_ediv_left _ _ (by norm_num)]
  refine ⟨s * q, ?_⟩
  ring

/-- Integer-lift version of Lerch's sign formula (`ℤˣ` version): for any integer `k` lifting
`v : (ZMod n)ˣ`, the multiplication sign is `(-1 : ℤˣ) ^ ((k - 1) * ((n : ℤ) / 2 - 1) / 2)`. -/
theorem sign_affineElem_mulLeft_int_units {n : ℕ} [NeZero n] (hn : Even n) (v : (ZMod n)ˣ)
    {k : ℤ} (hk : (k : ZMod n) = v) :
    Equiv.Perm.sign (MulAction.toPerm (affineElem (0 : ZMod n) v) : Equiv.Perm (ZMod n)) =
      (-1 : ℤˣ) ^ ((k - 1) * ((n / 2 : ℤ) - 1) / 2) := by
  have hn0 : n ≠ 0 := NeZero.ne n
  have hv_pos : 1 ≤ (v : ZMod n).val := by
    have hcop : (v : ZMod n).val.Coprime n := ZMod.val_coe_unit_coprime v
    by_contra hlt
    have hv0 : (v : ZMod n).val = 0 := by omega
    rw [hv0, Nat.coprime_zero_left] at hcop
    have : 2 ≤ n := by
      obtain ⟨m, hm⟩ := hn.two_dvd
      omega
    omega
  have hn2 : 1 ≤ n / 2 := by
    obtain ⟨m, hm⟩ := hn.two_dvd
    omega
  have hcast :
      ((((v : ZMod n).val - 1) * (n / 2 - 1) / 2 : ℕ) : ℤ) =
        (((v : ZMod n).val : ℤ) - 1) * ((n / 2 : ℤ) - 1) / 2 := by
    have h1 : (((v : ZMod n).val - 1 : ℕ) : ℤ) = ((v : ZMod n).val : ℤ) - 1 := by omega
    have h2 : ((n / 2 - 1 : ℕ) : ℤ) = (n / 2 : ℤ) - 1 := by omega
    rw [Int.natCast_ediv, Int.natCast_mul, h1, h2]
    rfl
  rw [sign_affineElem_mulLeft_units hn v, ← zpow_natCast, hcast]
  obtain ⟨d, hd⟩ := int_mul_half_sub_one_mod_two hn v hk
  have heq : (((v : ZMod n).val : ℤ) - 1) * ((n / 2 : ℤ) - 1) / 2 =
      (k - 1) * ((n / 2 : ℤ) - 1) / 2 + 2 * d := by linarith
  rw [heq, zpow_add, zpow_mul, show ((-1 : ℤˣ) ^ (2 : ℤ)) = 1 by decide, one_zpow, mul_one]

/-- Integer-lift version of Lerch's sign formula: for any integer `k` lifting `v : (ZMod n)ˣ`,
the multiplication sign is `((-1 : ℤˣ) ^ ((k - 1) * ((n : ℤ) / 2 - 1) / 2) : ℤ)`. -/
theorem sign_affineElem_mulLeft_int {n : ℕ} [NeZero n] (hn : Even n) (v : (ZMod n)ˣ)
    {k : ℤ} (hk : (k : ZMod n) = v) :
    (Equiv.Perm.sign (MulAction.toPerm (affineElem (0 : ZMod n) v) : Equiv.Perm (ZMod n)) : ℤ) =
      (((-1 : ℤˣ) ^ ((k - 1) * ((n / 2 : ℤ) - 1) / 2) : ℤˣ) : ℤ) := by
  rw [sign_affineElem_mulLeft_int_units hn v hk]

/-- Natural-number lift version of Lerch's sign formula for `1 ≤ m` with `(m : ZMod n) = v`. -/
theorem sign_affineElem_mulLeft_nat {n : ℕ} [NeZero n] (hn : Even n) (v : (ZMod n)ˣ)
    {m : ℕ} (hm1 : 1 ≤ m) (hm : (m : ZMod n) = v) :
    (Equiv.Perm.sign (MulAction.toPerm (affineElem (0 : ZMod n) v) : Equiv.Perm (ZMod n)) : ℤ) =
      (-1 : ℤ) ^ ((m - 1) * (n / 2 - 1) / 2) := by
  have hn2 : 1 ≤ n / 2 := by
    obtain ⟨t, ht⟩ := hn.two_dvd
    have hn0 : n ≠ 0 := NeZero.ne n
    omega
  have hcast :
      (((m - 1) * (n / 2 - 1) / 2 : ℕ) : ℤ) = ((m : ℤ) - 1) * ((n / 2 : ℤ) - 1) / 2 := by
    have h1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    have h2 : ((n / 2 - 1 : ℕ) : ℤ) = (n / 2 : ℤ) - 1 := by omega
    rw [Int.natCast_ediv, Int.natCast_mul, h1, h2]
    rfl
  rw [sign_affineElem_mulLeft_int hn v (k := (m : ℤ)) (by simpa using hm), ← hcast, zpow_natCast]
  simp

private lemma neg_one_pow_mul_half_sub_one_eq {n A B : ℕ} (hn : Even n) (hn0 : n ≠ 0)
    (hA : Even A) (hB : Even B) (h4 : 4 ∣ n → (4 ∣ A ↔ 4 ∣ B)) :
    (-1 : ℤˣ) ^ (A * (n / 2 - 1) / 2) = (-1 : ℤˣ) ^ (B * (n / 2 - 1) / 2) := by
  obtain ⟨m, hm⟩ := hn.two_dvd
  have hm0 : m ≠ 0 := by
    intro h
    apply hn0
    rw [hm, h, mul_zero]
  have hm_half : n / 2 = m := by omega
  rw [hm_half]
  obtain ⟨a, ha⟩ := hA.two_dvd
  obtain ⟨b, hb⟩ := hB.two_dvd
  rcases Nat.even_or_odd m with hm_even | hm_odd
  · have h4n : 4 ∣ n := by
      obtain ⟨t, ht⟩ := hm_even.two_dvd
      exact ⟨t, by omega⟩
    have hm_sub_odd : Odd (m - 1) := by
      obtain ⟨t, ht⟩ := hm_even.two_dvd
      have hm2 : 2 ≤ m := by omega
      exact ⟨t - 1, by omega⟩
    have ha_eq : (2 * a) * (m - 1) / 2 = a * (m - 1) := by
      rw [mul_assoc, Nat.mul_div_right _ (by omega)]
    have hb_eq : (2 * b) * (m - 1) / 2 = b * (m - 1) := by
      rw [mul_assoc, Nat.mul_div_right _ (by omega)]
    rw [ha, hb, ha_eq, hb_eq]
    have hab_mod2 : 2 ∣ a ↔ 2 ∣ b := by
      have h4A : 4 ∣ 2 * a ↔ 2 ∣ a := by omega
      have h4B : 4 ∣ 2 * b ↔ 2 ∣ b := by omega
      rw [← h4A, ← h4B, ← ha, ← hb]
      exact h4 h4n
    rcases Nat.even_or_odd a with ha_even | ha_odd
    · have hb_even : Even b := even_iff_two_dvd.mpr (hab_mod2.mp ha_even.two_dvd)
      rw [(ha_even.mul_right (m - 1)).neg_one_pow, (hb_even.mul_right (m - 1)).neg_one_pow]
    · have hb_odd : Odd b := by
        rw [← Nat.not_even_iff_odd, even_iff_two_dvd, ← hab_mod2, ← even_iff_two_dvd,
          Nat.not_even_iff_odd]
        exact ha_odd
      rw [(ha_odd.mul hm_sub_odd).neg_one_pow, (hb_odd.mul hm_sub_odd).neg_one_pow]
  · obtain ⟨t, ht⟩ := hm_odd
    have hm_sub_even : ∃ s, m - 1 = 2 * s := ⟨t, by omega⟩
    obtain ⟨s, hs⟩ := hm_sub_even
    rw [ha, hb, hs]
    have ha_eq : (2 * a) * (2 * s) / 2 = 2 * (a * s) := by
      have : (2 * a) * (2 * s) = 2 * (2 * (a * s)) := by ring
      rw [this, Nat.mul_div_right _ (by omega)]
    have hb_eq : (2 * b) * (2 * s) / 2 = 2 * (b * s) := by
      have : (2 * b) * (2 * s) = 2 * (2 * (b * s)) := by ring
      rw [this, Nat.mul_div_right _ (by omega)]
    have ha1 : (-1 : ℤˣ) ^ (2 * (a * s)) = 1 := by rw [pow_mul, Int.units_sq, one_pow]
    have hb1 : (-1 : ℤˣ) ^ (2 * (b * s)) = 1 := by rw [pow_mul, Int.units_sq, one_pow]
    rw [ha_eq, hb_eq, ha1, hb1]

/-- Multiplication sign formula (`ℤˣ` version): `sign(e^0.v) = (-1 : ℤˣ) ^ (σ * (n/2 - 1) / 2)`
for `σ = sigmaParam n v`. -/
theorem sign_affineElem_mulLeft_eq_epsSign_units {n : ℕ} [NeZero n] (hn : Even n) (v : (ZMod n)ˣ) :
    Equiv.Perm.sign (MulAction.toPerm (affineElem (0 : ZMod n) v) : Equiv.Perm (ZMod n)) =
      (-1 : ℤˣ) ^ (sigmaParam n v * (n / 2 - 1) / 2) := by
  have hn0 : n ≠ 0 := NeZero.ne n
  obtain ⟨m, hm⟩ := hn.two_dvd
  have hm0 : m ≠ 0 := by
    intro h
    apply hn0
    rw [hm, h, mul_zero]
  have hn2 : 2 ≤ n := by omega
  have hv_odd : Odd (v : ZMod n).val := by
    have hcop : (v : ZMod n).val.Coprime n := ZMod.val_coe_unit_coprime v
    rw [Nat.odd_iff]
    by_contra h
    have h2v : 2 ∣ (v : ZMod n).val := by omega
    have h2g : 2 ∣ Nat.gcd (v : ZMod n).val n := Nat.dvd_gcd h2v hn.two_dvd
    rw [hcop] at h2g
    omega
  have hv_sub_even : Even ((v : ZMod n).val - 1) := by
    obtain ⟨t, ht⟩ := hv_odd
    exact ⟨t, by omega⟩
  have hσ_even : Even (sigmaParam n v) := even_sigmaParam v hn
  have hσ_eq : sigmaParam n v = Nat.gcd ((v : ZMod n).val - 1) n :=
    sigmaParam_eq_gcd_val_sub_one v hn2
  rw [sign_affineElem_mulLeft_units hn v]
  refine neg_one_pow_mul_half_sub_one_eq hn hn0 hv_sub_even hσ_even fun h4n ↦ ?_
  rw [hσ_eq]
  exact ⟨fun h ↦ Nat.dvd_gcd h h4n, fun h ↦ dvd_trans h (Nat.gcd_dvd_left _ _)⟩

/-- For even `n ≠ 0` and `v : (ZMod n)ˣ`, the multiplication permutation `e^0.v` has sign
`epsSign n (sigmaParam n v)`. -/
theorem sign_affineElem_mulLeft_eq_epsSign {n : ℕ} [NeZero n] (hn : Even n) (v : (ZMod n)ˣ) :
    (Equiv.Perm.sign (MulAction.toPerm (affineElem (0 : ZMod n) v) : Equiv.Perm (ZMod n)) : ℤ) =
      epsSign n (sigmaParam n v) := by
  rw [sign_affineElem_mulLeft_eq_epsSign_units hn v, epsSign_def]
  simp

/-! ### V. Sita Ramaiah's theorem -/

private lemma dvd_sigmaParam_iff_unitsMap_eq_one {n d : ℕ} [NeZero n] (hd : d ∣ n)
    (v : (ZMod n)ˣ) :
    d ∣ sigmaParam n v ↔ ZMod.unitsMap hd v = 1 := by
  rw [sigmaParam_def, Nat.dvd_gcd_iff, and_iff_left hd, ← ZMod.natCast_eq_zero_iff]
  have hcast : ((((1 : ZMod n) - v).val : ℕ) : ZMod d) =
      (1 : ZMod d) - (ZMod.unitsMap hd v : ZMod d) := by
    rw [ZMod.unitsMap_val, ZMod.natCast_val]
    have hmap := map_sub (ZMod.castHom hd (ZMod d)) (1 : ZMod n) (v : ZMod n)
    rw [map_one] at hmap
    exact hmap
  rw [hcast, sub_eq_zero, eq_comm, Units.ext_iff, Units.val_one]

/-- V. Sita Ramaiah's identity over `(ZMod n)ˣ`: for `n ≠ 0` and `f : ArithmeticFunction R`,
`\sum_{v ∈ (ZMod n)ˣ} f(sigmaParam n v) = \varphi(n) \sum_{d \mid n} (\mu * f)(d) / \varphi(d)`. -/
theorem sitaRamaiah_sum_units {R : Type*} [Field R] [CharZero R]
    (n : ℕ) [NeZero n] (f : ArithmeticFunction R) :
    ∑ v : (ZMod n)ˣ, f (sigmaParam n v) =
      (n.totient : R) *
        ∑ d ∈ n.divisors, ((ArithmeticFunction.moebius : ArithmeticFunction R) * f) d /
          (d.totient : R) := by
  classical
  let g : ArithmeticFunction R := (ArithmeticFunction.moebius : ArithmeticFunction R) * f
  have hfg : ∀ k : ℕ, f k = ∑ d ∈ k.divisors, g d := by
    intro k
    have hconv : (ArithmeticFunction.zeta : ArithmeticFunction R) * g = f := by
      dsimp [g]
      rw [← mul_assoc, ArithmeticFunction.coe_zeta_mul_coe_moebius, one_mul]
    rw [← hconv, ArithmeticFunction.coe_zeta_mul_apply]
  have hswap :
      ∑ v : (ZMod n)ˣ, f (sigmaParam n v) =
        ∑ d ∈ n.divisors,
          ((Finset.univ.filter fun v : (ZMod n)ˣ ↦ d ∣ sigmaParam n v).card : R) * g d := by
    calc
      ∑ v : (ZMod n)ˣ, f (sigmaParam n v)
          = ∑ v : (ZMod n)ˣ, ∑ d ∈ (sigmaParam n v).divisors, g d := by
            refine Finset.sum_congr rfl fun v _ ↦ hfg _
      _ = ∑ v : (ZMod n)ˣ, ∑ d ∈ n.divisors, if d ∣ sigmaParam n v then g d else 0 := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext d
            simp only [Finset.mem_filter, Nat.mem_divisors, sigmaParam_ne_zero v, ne_eq,
              not_false_eq_true, and_true]
            exact ⟨fun hd ↦ ⟨⟨dvd_trans hd (sigmaParam_dvd n v), NeZero.ne n⟩, hd⟩,
              fun ⟨_, hd⟩ ↦ hd⟩
      _ = ∑ d ∈ n.divisors, ∑ v : (ZMod n)ˣ, if d ∣ sigmaParam n v then g d else 0 :=
            Finset.sum_comm
      _ = ∑ d ∈ n.divisors,
            ((Finset.univ.filter fun v : (ZMod n)ˣ ↦ d ∣ sigmaParam n v).card : R) * g d := by
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have : NeZero d := ⟨hd_pos.ne'⟩
  have hker_card :
      (Finset.univ.filter fun v : (ZMod n)ˣ ↦ d ∣ sigmaParam n v).card * d.totient = n.totient := by
    let φ := ZMod.unitsMap hd_dvd
    have hsurj : Function.Surjective φ := ZMod.unitsMap_surjective hd_dvd
    have hcard_ker : Nat.card φ.ker =
        (Finset.univ.filter fun v : (ZMod n)ˣ ↦ d ∣ sigmaParam n v).card := by
      have hset : (Finset.univ.filter fun v : (ZMod n)ˣ ↦ d ∣ sigmaParam n v) =
          Finset.univ.filter fun v : (ZMod n)ˣ ↦ v ∈ φ.ker := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, MonoidHom.mem_ker]
        exact dvd_sigmaParam_iff_unitsMap_eq_one hd_dvd v
      rw [hset, ← Fintype.card_subtype, Nat.card_eq_fintype_card]
    have hlag : Nat.card φ.ker * φ.ker.index = Nat.card (ZMod n)ˣ := Subgroup.card_mul_index φ.ker
    have hidx : φ.ker.index = Nat.card (ZMod d)ˣ :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv
    rw [hcard_ker, hidx, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, ZMod.card_units_eq_totient] at hlag
    exact hlag
  have hdtot_ne : (d.totient : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hd_pos).ne'
  have hker_eq :
      ((Finset.univ.filter fun v : (ZMod n)ˣ ↦ d ∣ sigmaParam n v).card : R) =
        (n.totient : R) / (d.totient : R) := by
    rw [eq_div_iff hdtot_ne]
    exact_mod_cast hker_card
  rw [hker_eq]
  ring

/-- V. Sita Ramaiah's theorem: for any `n : ℕ`, field `R` of characteristic zero, and arithmetic
function `f : ArithmeticFunction R`,
`\sum_{1 \le v \le n,\, \gcd(v, n) = 1} f(\gcd(v - 1, n))` equals
`\varphi(n) \sum_{d \mid n} (\mu * f)(d) / \varphi(d)`. -/
theorem sitaRamaiah_sum {R : Type*} [Field R] [CharZero R]
    (n : ℕ) (f : ArithmeticFunction R) :
    ∑ v ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n), f (Nat.gcd (v - 1) n) =
      (n.totient : R) *
        ∑ d ∈ n.divisors, ((ArithmeticFunction.moebius : ArithmeticFunction R) * f) d /
          (d.totient : R) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have : NeZero n := ⟨hn0⟩
  have hbij :
      ∑ v ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n), f (Nat.gcd (v - 1) n) =
        ∑ u : (ZMod n)ˣ, f (sigmaParam n u) := by
    rcases eq_or_ne n 1 with rfl | hn1
    · have hset : (Finset.Icc 1 1).filter (Nat.Coprime · 1) = {1} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
        refine ⟨fun ⟨⟨h1, h2⟩, _⟩ ↦ by omega, ?_⟩
        rintro rfl
        exact ⟨⟨le_rfl, le_rfl⟩, Nat.coprime_one_left 1⟩
      rw [hset, Finset.sum_singleton, Fintype.sum_unique]
      have h1 : (default : (ZMod 1)ˣ) = 1 := Subsingleton.elim _ _
      rw [h1, sigmaParam_one]
      simp
    have hn2 : 2 ≤ n := by omega
    refine Finset.sum_bij (fun v hv ↦ ZMod.unitOfCoprime v (Finset.mem_filter.mp hv).2)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro v₁ hv₁ v₂ hv₂ h
      rw [Finset.mem_filter, Finset.mem_Icc] at hv₁ hv₂
      have hv₁_lt : v₁ < n := by
        by_contra hge
        have hEq : v₁ = n := by omega
        rw [hEq] at hv₁
        have hgcd : Nat.gcd n n = 1 := hv₁.2
        rw [Nat.gcd_self] at hgcd
        omega
      have hv₂_lt : v₂ < n := by
        by_contra hge
        have hEq : v₂ = n := by omega
        rw [hEq] at hv₂
        have hgcd : Nat.gcd n n = 1 := hv₂.2
        rw [Nat.gcd_self] at hgcd
        omega
      have hval := congrArg (fun u : (ZMod n)ˣ ↦ (u : ZMod n).val) h
      simpa [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hv₁_lt,
        ZMod.val_natCast_of_lt hv₂_lt] using hval
    · intro u _
      have hu_cop : (u : ZMod n).val.Coprime n := ZMod.val_coe_unit_coprime u
      have hu_lt : (u : ZMod n).val < n := ZMod.val_lt _
      have hu_ne : (u : ZMod n).val ≠ 0 := by
        intro h0
        have hu0 : (u : ZMod n) = 0 := (ZMod.val_eq_zero _).mp h0
        have h01 : (0 : ZMod n) = 1 := isUnit_zero_iff.mp (hu0 ▸ u.isUnit)
        rw [eq_comm, ZMod.one_eq_zero_iff] at h01
        omega
      refine ⟨(u : ZMod n).val, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, hu_lt.le⟩, hu_cop⟩
      · ext
        simp [ZMod.coe_unitOfCoprime]
    · intro v hv
      rw [Finset.mem_filter, Finset.mem_Icc] at hv
      have hv_lt : v < n := by
        by_contra hge
        have hEq : v = n := by omega
        rw [hEq] at hv
        have hgcd : Nat.gcd n n = 1 := hv.2
        rw [Nat.gcd_self] at hgcd
        omega
      congr 1
      rw [sigmaParam_eq_gcd_val_sub_one _ hn2, ZMod.coe_unitOfCoprime,
        ZMod.val_natCast_of_lt hv_lt]
  rw [hbij]
  exact sitaRamaiah_sum_units n f

/-- V. Sita Ramaiah's theorem specialized to `ℚ`. -/
theorem sitaRamaiah_sum_rat (n : ℕ) (f : ArithmeticFunction ℚ) :
    ∑ v ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n), f (Nat.gcd (v - 1) n) =
      (n.totient : ℚ) *
        ∑ d ∈ n.divisors, ((ArithmeticFunction.moebius : ArithmeticFunction ℚ) * f) d /
          (d.totient : ℚ) :=
  sitaRamaiah_sum n f

/-- V. Sita Ramaiah's theorem specialized to `ℂ`. -/
theorem sitaRamaiah_sum_complex (n : ℕ) (f : ArithmeticFunction ℂ) :
    ∑ v ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n), f (Nat.gcd (v - 1) n) =
      (n.totient : ℂ) *
        ∑ d ∈ n.divisors, ((ArithmeticFunction.moebius : ArithmeticFunction ℂ) * f) d /
          (d.totient : ℂ) :=
  sitaRamaiah_sum n f

/-! ### Local multiplicities `localCount` -/

private lemma sigmaParam_crt {m n : ℕ} [NeZero m] [NeZero n] (hcop : m.Coprime n)
    (v : (ZMod (m * n))ˣ) :
    sigmaParam (m * n) v =
      sigmaParam m (ZMod.unitsMap (dvd_mul_right m n) v) *
        sigmaParam n (ZMod.unitsMap (dvd_mul_left n m) v) := by
  let k : ℤ := ((v : ZMod (m * n)).val : ℤ)
  have hk_mn : (k : ZMod (m * n)) = v := by
    dsimp [k]
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hk_m : (k : ZMod m) = ZMod.unitsMap (dvd_mul_right m n) v := by
    dsimp [k]
    rw [Int.cast_natCast, ZMod.unitsMap_val, ZMod.natCast_val]
  have hk_n : (k : ZMod n) = ZMod.unitsMap (dvd_mul_left n m) v := by
    dsimp [k]
    rw [Int.cast_natCast, ZMod.unitsMap_val, ZMod.natCast_val]
  rw [sigmaParam_eq_gcd_int v hk_mn, sigmaParam_eq_gcd_int _ hk_m, sigmaParam_eq_gcd_int _ hk_n]
  change (1 - k).natAbs.gcd (m * n) = (1 - k).natAbs.gcd m * (1 - k).natAbs.gcd n
  exact hcop.gcd_mul (1 - k).natAbs

/-- Multiplicativity of `localCount` on coprime arguments: if `m.Coprime n` with `0 < m`,
`0 < n`, `σ₁ ∣ m`, and `σ₂ ∣ n`, then `N_{m n}(σ₁ σ₂) = N_m(σ₁) N_n(σ₂)`. -/
theorem localCount_mul_of_coprime {m n σ₁ σ₂ : ℕ} (hcop : m.Coprime n)
    (hm : 0 < m) (hn : 0 < n) (hσ₁ : σ₁ ∣ m) (hσ₂ : σ₂ ∣ n) :
    localCount (m * n) (σ₁ * σ₂) = localCount m σ₁ * localCount n σ₂ := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero (m * n) := ⟨(Nat.mul_pos hm hn).ne'⟩
  rw [localCount_eq_card, localCount_eq_card, localCount_eq_card, ← Finset.card_product]
  let e : (ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
    (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans MulEquiv.prodUnits
  have he1 : ∀ v : (ZMod (m * n))ˣ, (e v).1 = ZMod.unitsMap (dvd_mul_right m n) v := by
    intro v
    ext
    have hf : (RingHom.fst (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder hcop).toRingHom =
        ZMod.castHom (dvd_mul_right m n) (ZMod m) := Subsingleton.elim _ _
    change ((RingHom.fst (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder hcop).toRingHom)
      (v : ZMod (m * n)) = ZMod.castHom (dvd_mul_right m n) (ZMod m) (v : ZMod (m * n))
    rw [hf]
  have he2 : ∀ v : (ZMod (m * n))ˣ, (e v).2 = ZMod.unitsMap (dvd_mul_left n m) v := by
    intro v
    ext
    have hf : (RingHom.snd (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder hcop).toRingHom =
        ZMod.castHom (dvd_mul_left n m) (ZMod n) := Subsingleton.elim _ _
    change ((RingHom.snd (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder hcop).toRingHom)
      (v : ZMod (m * n)) = ZMod.castHom (dvd_mul_left n m) (ZMod n) (v : ZMod (m * n))
    rw [hf]
  have hiff : ∀ v : (ZMod (m * n))ˣ,
      sigmaParam (m * n) v = σ₁ * σ₂ ↔
        sigmaParam m (e v).1 = σ₁ ∧ sigmaParam n (e v).2 = σ₂ := by
    intro v
    rw [sigmaParam_crt hcop v, ← he1 v, ← he2 v]
    constructor
    · intro heq
      set a₁ := sigmaParam m (e v).1
      set a₂ := sigmaParam n (e v).2
      have ha₁_dvd : a₁ ∣ m := sigmaParam_dvd m (e v).1
      have ha₂_dvd : a₂ ∣ n := sigmaParam_dvd n (e v).2
      have ha₁_cop : a₁.Coprime σ₂ := (hcop.coprime_dvd_left ha₁_dvd).coprime_dvd_right hσ₂
      have hσ₁_cop : σ₁.Coprime a₂ := (hcop.coprime_dvd_left hσ₁).coprime_dvd_right ha₂_dvd
      have hd₁ : a₁ ∣ σ₁ := ha₁_cop.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right a₁ a₂)
      have hd₂ : σ₁ ∣ a₁ := hσ₁_cop.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right σ₁ σ₂)
      have ha₁_eq : a₁ = σ₁ := Nat.dvd_antisymm hd₁ hd₂
      have ha₁_pos : 0 < a₁ := sigmaParam_pos _
      have ha₂_eq : a₂ = σ₂ :=
        Nat.eq_of_mul_eq_mul_left (ha₁_eq ▸ ha₁_pos) (by rw [← heq, ha₁_eq])
      exact ⟨ha₁_eq, ha₂_eq⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
  refine Finset.card_nbij' (fun v ↦ e v) (fun p ↦ e.symm p) ?_ ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_coe, Finset.mem_filter] at hv
    have hpair := (hiff v).mp hv.2
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hpair
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hiff (e.symm p), MulEquiv.apply_symm_apply]
    exact hp
  · intro v _
    exact e.symm_apply_apply v
  · intro p _
    exact e.apply_symm_apply p

/-- Prime-power evaluation of `localCount`: for prime `p`, `1 ≤ a`, and `e ≤ a`,
`N_{p^a}(p^e)` equals `p^(a-1)(p-2)` when `e = 0`, `p^(a-e-1)(p-1)` when `1 ≤ e < a`,
and `1` when `e = a`. -/
theorem localCount_prime_pow {p a e : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (he : e ≤ a) :
    localCount (p ^ a) (p ^ e) =
      if e = 0 then p ^ (a - 1) * (p - 2)
      else if e < a then p ^ (a - e - 1) * (p - 1)
      else 1 := by
  have hpa_ne : p ^ a ≠ 0 := pow_ne_zero a hp.ne_zero
  have hpe_ne : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
  have : NeZero (p ^ a) := ⟨hpa_ne⟩
  let f : ArithmeticFunction ℚ :=
    ⟨fun x ↦ if x = p ^ e then 1 else 0, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hpe_ne⟩
  have hcnt :
      (localCount (p ^ a) (p ^ e) : ℚ) = ∑ v : (ZMod (p ^ a))ˣ, f (sigmaParam (p ^ a) v) := by
    rw [localCount_eq_card, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp [f]
    split_ifs <;> simp
  have hsita := sitaRamaiah_sum_units (R := ℚ) (p ^ a) f
  rw [← hcnt] at hsita
  have hconv : ∀ j : ℕ,
      ((ArithmeticFunction.moebius : ArithmeticFunction ℚ) * f) (p ^ j) =
        if j = e then 1 else if j = e + 1 then -1 else 0 := by
    intro j
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal'
      (f := fun x y ↦ ((ArithmeticFunction.moebius : ArithmeticFunction ℚ) x) * f y)]
    by_cases hje : e ≤ j
    · have hmem : p ^ e ∈ (p ^ j).divisors :=
        Nat.mem_divisors.mpr ⟨Nat.pow_dvd_pow p hje, pow_ne_zero j hp.ne_zero⟩
      rw [Finset.sum_eq_single (p ^ e)]
      · have hdiv : p ^ j / p ^ e = p ^ (j - e) := Nat.pow_div hje hp.pos
        simp only [f, ArithmeticFunction.coe_mk, ↓reduceIte, mul_one,
          ArithmeticFunction.intCoe_apply, hdiv]
        by_cases hj0 : j = e
        · subst hj0
          simp
        · have hne0 : j - e ≠ 0 := by omega
          rw [ArithmeticFunction.moebius_apply_prime_pow hp hne0]
          by_cases hj1 : j = e + 1
          · subst hj1
            simp
          · have hne1 : j - e ≠ 1 := by omega
            simp [hj0, hj1, hne1]
      · intro t _ hte
        simp [f, hte]
      · intro hnot
        exact (hnot hmem).elim
    · have hzero : ∀ t ∈ (p ^ j).divisors,
          ((ArithmeticFunction.moebius : ArithmeticFunction ℚ) ((p ^ j) / t)) * f t = 0 := by
        intro t ht
        have htdvd : t ∣ p ^ j := Nat.dvd_of_mem_divisors ht
        have hne : t ≠ p ^ e := by
          intro hte
          subst hte
          rw [Nat.pow_dvd_pow_iff_le_right hp.one_lt] at htdvd
          exact hje htdvd
        simp [f, hne]
      rw [Finset.sum_eq_zero hzero]
      have h1 : j ≠ e := by omega
      have h2 : j ≠ e + 1 := by omega
      simp [h1, h2]
  have hsum_div :
      (∑ d ∈ (p ^ a).divisors,
          ((ArithmeticFunction.moebius : ArithmeticFunction ℚ) * f) d / (d.totient : ℚ)) =
        if e < a then 1 / ((p ^ e).totient : ℚ) - 1 / ((p ^ (e + 1)).totient : ℚ)
        else 1 / ((p ^ e).totient : ℚ) := by
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, hconv]
    have he_mem : e ∈ Finset.range (a + 1) := Finset.mem_range.mpr (by omega)
    split_ifs with hlt
    · have he1_mem : e + 1 ∈ Finset.range (a + 1) := Finset.mem_range.mpr (by omega)
      have hsub : {e, e + 1} ⊆ Finset.range (a + 1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      rw [← Finset.sum_sdiff hsub]
      have hsdiff :
          ∑ x ∈ Finset.range (a + 1) \ {e, e + 1},
            (if x = e then (1 : ℚ) else if x = e + 1 then -1 else 0) / ((p ^ x).totient : ℚ) =
          0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        simp [hx.2.1, hx.2.2]
      rw [hsdiff, zero_add, Finset.sum_pair (by omega : e ≠ e + 1)]
      simp only [↓reduceIte, show e + 1 ≠ e by omega]
      ring
    · rw [Finset.sum_eq_single e]
      · simp
      · intro x hx hxe
        have hx_ne : x ≠ e + 1 := by
          rw [Finset.mem_range] at hx
          omega
        simp [hxe, hx_ne]
      · intro hnot
        exact (hnot he_mem).elim
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp1_ne : ((p : ℚ) - 1) ≠ 0 := by
    have : 2 ≤ p := hp.two_le
    have : (2 : ℚ) ≤ p := by exact_mod_cast this
    linarith
  have hpa_tot : ((p ^ a).totient : ℚ) = (p : ℚ) ^ (a - 1) * ((p : ℚ) - 1) := by
    rw [Nat.totient_prime_pow hp (by omega : 0 < a), Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub hp.pos, Nat.cast_one]
  refine Nat.cast_injective (R := ℚ) ?_
  rw [hsita, hsum_div]
  by_cases he0 : e = 0
  · subst he0
    have hlt : 0 < a := by omega
    simp only [↓reduceIte, hlt, pow_zero, Nat.totient_one, Nat.cast_one, zero_add, pow_one,
      Nat.totient_prime hp, Nat.cast_sub hp.pos, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub hp.two_le, hpa_tot]
    field_simp [hp1_ne]
    ring
  · by_cases hlt : e < a
    · have he_pos : 0 < e := by omega
      have hpe_tot : ((p ^ e).totient : ℚ) = (p : ℚ) ^ (e - 1) * ((p : ℚ) - 1) := by
        rw [Nat.totient_prime_pow hp he_pos, Nat.cast_mul, Nat.cast_pow,
          Nat.cast_sub hp.pos, Nat.cast_one]
      have hpe1_tot : ((p ^ (e + 1)).totient : ℚ) = (p : ℚ) ^ e * ((p : ℚ) - 1) := by
        rw [Nat.totient_prime_pow hp (by omega), Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_pow,
          Nat.cast_sub hp.pos, Nat.cast_one]
      simp only [he0, hlt, ↓reduceIte, hpa_tot, hpe_tot, hpe1_tot, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_sub hp.pos, Nat.cast_one]
      have hpow_a : (p : ℚ) ^ (a - 1) = (p : ℚ) ^ (a - e - 1) * (p : ℚ) ^ e := by
        rw [← pow_add, show a - e - 1 + e = a - 1 by omega]
      have hpow_e : (p : ℚ) ^ e = (p : ℚ) ^ (e - 1) * (p : ℚ) := by
        conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
      rw [hpow_a]
      field_simp [hp_ne, hp1_ne]
      rw [hpow_e]
      ring
    · have hea : e = a := by omega
      subst hea
      simp only [he0, lt_irrefl, ↓reduceIte, Nat.cast_one]
      have htot_ne : ((p ^ e).totient : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (pow_pos hp.pos e)).ne'
      field_simp [htot_ne]

private lemma gcd_prime_pow_eq_pow_factorization (A n p : ℕ) (hp : p.Prime) (hn0 : n ≠ 0) :
    A.gcd (p ^ n.factorization p) = p ^ (A.gcd n).factorization p := by
  rcases eq_or_ne A 0 with rfl | hA0
  · simp
  have hg1_ne : A.gcd (p ^ n.factorization p) ≠ 0 := Nat.gcd_ne_zero_left hA0
  have hg2_ne : A.gcd n ≠ 0 := Nat.gcd_ne_zero_left hA0
  refine Nat.eq_of_factorization_eq hg1_ne (pow_ne_zero _ hp.ne_zero) fun q ↦ ?_
  rw [Nat.factorization_gcd hA0 (pow_ne_zero _ hp.ne_zero), Finsupp.inf_apply,
    hp.factorization_pow, hp.factorization_pow]
  rcases eq_or_ne q p with rfl | hqp
  · simp [Nat.factorization_gcd hA0 hn0]
  · simp [hqp.symm]

/-- Prime-power product decomposition of `localCount`: for `0 < n` and `σ ∣ n`,
`N_n(σ) = \prod_{p \mid n} N_{p^{v_p(n)}}(p^{v_p(σ)})`. -/
theorem localCount_eq_prod_primeFactors {n σ : ℕ} (hn : 0 < n) (hσ : σ ∣ n) :
    localCount n σ =
      ∏ p ∈ n.primeFactors, localCount (p ^ n.factorization p) (p ^ σ.factorization p) := by
  have hn0 : n ≠ 0 := hn.ne'
  have : NeZero n := ⟨hn0⟩
  have hσ0 : σ ≠ 0 := fun h ↦ hn0 (zero_dvd_iff.mp (h ▸ hσ))
  have hσ_sub : σ.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono hσ hn0
  let e := ZMod.unitsEquivPi hn0
  have hcomp : ∀ (u : (ZMod n)ˣ) (p : n.primeFactors),
      sigmaParam (p ^ n.factorization p) (e u p) = p ^ (sigmaParam n u).factorization p := by
    intro u p
    have hp : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.2
    have hpdvd : (p : ℕ) ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
    have hu_cast : (((u : ZMod n).val : ℤ) : ZMod n) = u := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hep_cast : (((u : ZMod n).val : ℤ) : ZMod ((p : ℕ) ^ n.factorization p)) = e u p := by
      rw [Int.cast_natCast, ZMod.unitsEquivPi_apply, ZMod.unitsMap_val, ZMod.natCast_val]
    have h1 := sigmaParam_eq_gcd_int u hu_cast
    have h2 := sigmaParam_eq_gcd_int (e u p) hep_cast
    rw [h1, h2]
    exact gcd_prime_pow_eq_pow_factorization (1 - ((u : ZMod n).val : ℤ)).natAbs n p hp hn0
  have hiff : ∀ u : (ZMod n)ˣ,
      sigmaParam n u = σ ↔
        ∀ p : n.primeFactors,
          sigmaParam (p ^ n.factorization p) (e u p) = p ^ σ.factorization p := by
    intro u
    have hsu0 : sigmaParam n u ≠ 0 := sigmaParam_ne_zero u
    have hsu_sub : (sigmaParam n u).primeFactors ⊆ n.primeFactors :=
      Nat.primeFactors_mono (sigmaParam_dvd n u) hn0
    constructor
    · intro h p
      rw [hcomp u p, h]
    · intro h
      refine Nat.eq_of_factorization_eq hsu0 hσ0 fun q ↦ ?_
      by_cases hq : q ∈ n.primeFactors
      · have hqp := Nat.prime_of_mem_primeFactors hq
        have hp_eq := h ⟨q, hq⟩
        rw [hcomp u ⟨q, hq⟩] at hp_eq
        exact Nat.pow_right_injective hqp.one_lt hp_eq
      · have hq1 : (sigmaParam n u).factorization q = 0 :=
          Finsupp.notMem_support_iff.mp fun hmem ↦ hq (hsu_sub hmem)
        have hq2 : σ.factorization q = 0 :=
          Finsupp.notMem_support_iff.mp fun hmem ↦ hq (hσ_sub hmem)
        rw [hq1, hq2]
  rw [localCount_eq_card]
  have hcard_eq :
      (Finset.univ.filter fun u : (ZMod n)ˣ ↦ sigmaParam n u = σ).card =
        Fintype.card {u : (ZMod n)ˣ //
          ∀ p : n.primeFactors,
            sigmaParam (p ^ n.factorization p) (e u p) = p ^ σ.factorization p} := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun u ↦ hiff u)
  let e_sub :
      {u : (ZMod n)ˣ //
        ∀ p : n.primeFactors,
          sigmaParam (p ^ n.factorization p) (e u p) = p ^ σ.factorization p} ≃
      ∀ p : n.primeFactors,
        {x : (ZMod ((p : ℕ) ^ n.factorization p))ˣ //
          sigmaParam (p ^ n.factorization p) x = p ^ σ.factorization p} :=
    { toFun := fun u p ↦ ⟨e u.1 p, u.2 p⟩
      invFun := fun g ↦ ⟨e.symm (fun p ↦ (g p).1), fun p ↦ by
        rw [MulEquiv.apply_symm_apply]
        exact (g p).2⟩
      left_inv := fun u ↦ Subtype.ext (e.symm_apply_apply u.1)
      right_inv := fun g ↦ funext fun p ↦ Subtype.ext (congrFun (e.apply_symm_apply _) p) }
  rw [hcard_eq, ← Nat.card_eq_fintype_card, Nat.card_congr e_sub, Nat.card_pi,
    Finset.prod_coe_sort n.primeFactors fun p ↦
      Nat.card {x : (ZMod (p ^ n.factorization p))ˣ //
        sigmaParam (p ^ n.factorization p) x = p ^ σ.factorization p}]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have : NeZero (p ^ n.factorization p) := ⟨pow_ne_zero _ hpp.ne_zero⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, localCount_eq_card]

/-- Explicit prime-power factorization formula for `localCount`: for `0 < n` and `σ ∣ n`,
`N_n(σ)` equals the product over `p ∈ n.primeFactors` of the piecewise prime-power formula. -/
theorem localCount_eq_prod_primeFactors_formula {n σ : ℕ} (hn : 0 < n) (hσ : σ ∣ n) :
    localCount n σ =
      ∏ p ∈ n.primeFactors,
        if σ.factorization p = 0 then p ^ (n.factorization p - 1) * (p - 2)
        else if σ.factorization p < n.factorization p then
          p ^ (n.factorization p - σ.factorization p - 1) * (p - 1)
        else 1 := by
  have hn0 : n ≠ 0 := hn.ne'
  have hσ0 : σ ≠ 0 := fun h ↦ hn0 (zero_dvd_iff.mp (h ▸ hσ))
  rw [localCount_eq_prod_primeFactors hn hσ]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have ha : 1 ≤ n.factorization p :=
    (hpp.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hp)
  have he : σ.factorization p ≤ n.factorization p :=
    (Nat.factorization_le_iff_dvd hσ0 hn0).mpr hσ p
  exact localCount_prime_pow hpp ha he

/-- Witness value `N_1(1) = 1`. -/
theorem localCount_one_one : localCount 1 1 = 1 := by
  rw [localCount_eq_prod_primeFactors Nat.one_pos (dvd_refl 1), Nat.primeFactors_one,
    Finset.prod_empty]

/-- Witness value `N_{12}(4) = 1`. -/
theorem localCount_twelve_four : localCount 12 4 = 1 := by
  have h := localCount_mul_of_coprime (m := 4) (n := 3) (σ₁ := 4) (σ₂ := 1)
    (by decide) (by omega) (by omega) (dvd_refl 4) (one_dvd 3)
  have h4 : localCount 4 4 = 1 := by
    simpa using localCount_prime_pow (p := 2) (a := 2) (e := 2)
      Nat.prime_two (by omega) (by omega)
  have h3 : localCount 3 1 = 1 := by
    simpa using localCount_prime_pow (p := 3) (a := 1) (e := 0)
      Nat.prime_three (by omega) (by omega)
  rw [show (4 * 3 : ℕ) = 12 by norm_num, show (4 * 1 : ℕ) = 4 by norm_num] at h
  rw [h, h4, h3, mul_one]

/-- Summing `localCount n σ` over all divisors `σ ∣ n` yields `n.totient` whenever `n ≠ 0`. -/
theorem sum_divisors_localCount {n : ℕ} (hn : n ≠ 0) :
    ∑ σ ∈ n.divisors, localCount n σ = n.totient := by
  have : NeZero n := ⟨hn⟩
  have hcard :
      ∑ σ ∈ n.divisors, localCount n σ =
        ∑ σ ∈ n.divisors, (Finset.univ.filter fun v : (ZMod n)ˣ ↦ sigmaParam n v = σ).card :=
    Finset.sum_congr rfl fun σ _ ↦ localCount_eq_card σ
  rw [hcard, ← Finset.card_eq_sum_card_fiberwise (f := fun v : (ZMod n)ˣ ↦ sigmaParam n v)
    (s := Finset.univ) (t := n.divisors) (fun v _ ↦ Nat.mem_divisors.mpr ⟨sigmaParam_dvd n v, hn⟩),
    Finset.card_univ, ZMod.card_units_eq_totient]

end Papers.arxiv_2610_02806
