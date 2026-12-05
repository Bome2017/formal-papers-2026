module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Pedon, "Analytical properties of
   $q$-metallic numbers", arXiv:2604.19898 (v2), https://arxiv.org/abs/2604.19898. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.LaurentSeries
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import TauCeti.RingTheory.HahnSeries.Map

/-!
# Signed `q`-Integers, Laurent Embedding, and Finite `q`-Continued Fractions

This module formalizes the `q`-integer and finite `q`-continued fraction foundations of
Section 2.1 of Emmanuel Pedon, *Analytical properties of `q`-metallic numbers*
(`arXiv:2604.19898v2`), establishing the scoped `DivInvMonoid` structure on `LaurentSeries ℤ`,
the rational-field embedding `laurentToRat : ℤ⸨q⸩ →+* ℚ⸨q⸩`, the formal parameter `qVar` and
unit `qUnit`, nonnegative `q`-integers `qIntNat`, signed `q`-integers `qIntZ`, and finite
`q`-continued fraction tails `qFinTail` and `qAltTail` together with their collapse, shift,
and `q`-adic stabilization properties. All proofs hold under standard Lean axioms.

## Main definitions and results

* `instDivInvMonoidLaurentSeriesInt`, `laurentToRat`: scoped inverse/division on `ℤ⸨q⸩` via
  `Ring.inverse` and the canonical injective ring homomorphism `ℤ⸨q⸩ →+* ℚ⸨q⸩`.
* `qVar`, `qUnit`, `qIntNat`, `qIntZ`: formal parameter `q ∈ ℤ⸨q⸩`, polynomial `q`-integers
  `[n]_q`, signed `q`-integers `[k]_q`, recurrence characterization (`qIntZ_unique`), closed
  rational form `(1 - q^k) / (1 - q)` (`qIntZ_eq_div`), and reciprocal `q⁻¹` identities
  (`signedQInt_qUnit_inv`, `signedQInt_qUnit_inv_natCast`).
* `qFinTail`, `qAltTail`: finite `q`-continued fraction tail in `ℤ⟦q⟧` and alternating Laurent
  continued fraction in `ℤ⸨q⸩`, reciprocal equivalence (`coe_qFinTail_eq_inv_qAltTail`),
  collapse identity (`qFinTail_append_collapse`), first-digit shift (`qFinTail_succ_cons`),
  and `q`-adic stabilization (`coeff_qFinTail_eq_of_even_prefix`).

## Source correspondence

* `q-metallic_AX_2026-09-24.tex` (`arXiv:2604.19898v2`):
  - `\eqref{q-ent}`, `\eqref{rec}`, `\eqref{q-ent-neg}`, and rational form `(1 - q^n) / (1 - q)`
    (L424–440): `qVar`, `qUnit`, `qIntNat`, `qIntZ`, `qIntZ_add_one`, `qIntZ_unique`,
    `qIntZ_of_neg`, `qIntZ_eq_div`, `signedQInt_qUnit_inv`, `signedQInt_qUnit_inv_natCast`.
  - `\eqref{defq}` finite continued-fraction tails and `q`-adic stabilization (L451–459):
    `qFinTail`, `qAltTail`, `coe_qFinTail_eq_inv_qAltTail`, `qFinTail_append_collapse`,
    `qFinTail_succ_cons`, `coeff_qFinTail_eq_of_even_prefix`.
-/

public section

namespace Papers.arxiv_2604_19898

open scoped PowerSeries

/-! ### Scoped `DivInvMonoid` on `LaurentSeries ℤ` and rational-field embedding -/

/-- Scoped `DivInvMonoid` structure on `LaurentSeries ℤ` via `Ring.inverse`, providing `⁻¹`, `/`,
and integer powers `^ (k : ℤ)` for units in `ℤ⸨q⸩`. -/
noncomputable scoped instance instDivInvMonoidLaurentSeriesInt :
    DivInvMonoid (LaurentSeries ℤ) where
  inv := Ring.inverse

private lemma laurent_inv_def (S : LaurentSeries ℤ) : S⁻¹ = Ring.inverse S := by rfl

private lemma laurent_div_def (A B : LaurentSeries ℤ) : A / B = A * B⁻¹ := by rfl

@[simp, grind =]
theorem laurent_inv_zero : (0 : LaurentSeries ℤ)⁻¹ = 0 := by
  rw [laurent_inv_def, Ring.inverse_zero]

@[simp, grind =]
theorem laurent_div_zero (A : LaurentSeries ℤ) : A / (0 : LaurentSeries ℤ) = 0 := by
  rw [laurent_div_def, laurent_inv_zero, mul_zero]

@[simp, grind =]
theorem laurent_inv_one : (1 : LaurentSeries ℤ)⁻¹ = 1 := by
  rw [laurent_inv_def, Ring.inverse_one]

theorem mul_inv_cancel_of_isUnit {S : LaurentSeries ℤ} (hS : IsUnit S) : S * S⁻¹ = 1 := by
  rw [laurent_inv_def]
  exact Ring.mul_inverse_cancel S hS

theorem inv_mul_cancel_of_isUnit {S : LaurentSeries ℤ} (hS : IsUnit S) : S⁻¹ * S = 1 := by
  rw [laurent_inv_def]
  exact Ring.inverse_mul_cancel S hS

theorem isUnit_inv_of_isUnit {S : LaurentSeries ℤ} (hS : IsUnit S) : IsUnit S⁻¹ :=
  .of_mul_eq_one S (inv_mul_cancel_of_isUnit hS)

theorem inv_eq_of_mul_eq_one {S T : LaurentSeries ℤ} (h : S * T = 1) : S⁻¹ = T := by
  have hS : IsUnit S := .of_mul_eq_one T h
  calc S⁻¹ = S⁻¹ * (S * T) := by rw [h, mul_one]
    _ = (S⁻¹ * S) * T := (mul_assoc _ _ _).symm
    _ = T := by rw [inv_mul_cancel_of_isUnit hS, one_mul]

theorem coe_powerSeries_invOfUnit {f : PowerSeries ℤ} {u : ℤˣ}
    (hf : PowerSeries.constantCoeff f = u) :
    ((PowerSeries.invOfUnit f u : PowerSeries ℤ) : LaurentSeries ℤ) =
      (f : LaurentSeries ℤ)⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one
  rw [← PowerSeries.coe_mul, PowerSeries.mul_invOfUnit f u hf, PowerSeries.coe_one]

/-- Canonical injective ring homomorphism `ℤ⸨q⸩ →+* ℚ⸨q⸩`. -/
noncomputable def laurentToRat : LaurentSeries ℤ →+* LaurentSeries ℚ :=
  HahnSeries.mapRingHom (Int.castRingHom ℚ)

theorem laurentToRat_def : laurentToRat = HahnSeries.mapRingHom (Int.castRingHom ℚ) := by rfl

theorem laurentToRat_injective : Function.Injective laurentToRat :=
  HahnSeries.mapRingHom_injective Int.cast_injective

@[simp, grind =]
theorem coeff_laurentToRat (S : LaurentSeries ℤ) (l : ℤ) :
    (laurentToRat S).coeff l = (S.coeff l : ℚ) := by
  rw [laurentToRat_def]
  exact HahnSeries.coeff_mapRingHom (Int.castRingHom ℚ) S l

theorem laurentToRat_coe_powerSeries (f : PowerSeries ℤ) :
    laurentToRat (f : LaurentSeries ℤ) =
      ((f.map (Int.castRingHom ℚ) : PowerSeries ℚ) : LaurentSeries ℚ) := by
  rw [laurentToRat_def, HahnSeries.mapRingHom_apply]
  exact HahnSeries.map_ofPowerSeries (Int.castRingHom ℚ) f

theorem laurentToRat_ne_zero_of_isUnit {S : LaurentSeries ℤ} (hS : IsUnit S) :
    laurentToRat S ≠ 0 :=
  (hS.map laurentToRat).ne_zero

theorem laurentToRat_inv_of_isUnit {S : LaurentSeries ℤ} (hS : IsUnit S) :
    laurentToRat S⁻¹ = (laurentToRat S)⁻¹ := by
  have hmul : laurentToRat S * laurentToRat S⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel_of_isUnit hS, map_one]
  exact eq_inv_of_mul_eq_one_right hmul

theorem laurentToRat_div_of_isUnit (A : LaurentSeries ℤ) {B : LaurentSeries ℤ} (hB : IsUnit B) :
    laurentToRat (A / B) = laurentToRat A / laurentToRat B := by
  rw [laurent_div_def, map_mul, laurentToRat_inv_of_isUnit hB, div_eq_mul_inv]

theorem laurentToRat_zpow_of_isUnit {S : LaurentSeries ℤ} (hS : IsUnit S) (k : ℤ) :
    laurentToRat (S ^ k) = (laurentToRat S) ^ k := by
  cases k with
  | ofNat n => simp
  | negSucc n =>
    change laurentToRat ((S ^ (n + 1))⁻¹) = (laurentToRat S) ^ Int.negSucc n
    rw [laurentToRat_inv_of_isUnit (hS.pow (n + 1)), map_pow, zpow_negSucc]

/-! ### Formal parameter `q` and signed `q`-integers -/

/-- The formal parameter `q = single 1 1` in `LaurentSeries ℤ`. -/
noncomputable def qVar : LaurentSeries ℤ :=
  HahnSeries.single 1 1

theorem qVar_def : qVar = HahnSeries.single 1 1 := by rfl

/-- The unit `q ∈ (LaurentSeries ℤ)ˣ` with inverse `single (-1) 1`. -/
noncomputable def qUnit : (LaurentSeries ℤ)ˣ where
  val := HahnSeries.single 1 1
  inv := HahnSeries.single (-1) 1
  val_inv := by simp
  inv_val := by simp

@[simp, grind =]
theorem val_qUnit : (qUnit : LaurentSeries ℤ) = qVar := by rfl

theorem isUnit_qVar : IsUnit qVar := by
  rw [← val_qUnit]
  exact qUnit.isUnit

theorem qVar_ne_zero : qVar ≠ 0 := isUnit_qVar.ne_zero

theorem coe_X_eq_qVar : ((PowerSeries.X : PowerSeries ℤ) : LaurentSeries ℤ) = qVar := by
  rw [qVar_def]
  exact PowerSeries.coe_X

theorem qVar_inv_eq_single : qVar⁻¹ = HahnSeries.single (-1) 1 := by
  apply inv_eq_of_mul_eq_one
  rw [qVar_def]
  simp

@[simp, grind =]
theorem val_qUnit_inv : ((qUnit⁻¹ : (LaurentSeries ℤ)ˣ) : LaurentSeries ℤ) = qVar⁻¹ := by
  apply (inv_eq_of_mul_eq_one ?_).symm
  rw [← val_qUnit]
  exact qUnit.mul_inv

private lemma qVar_pow_eq_single (n : ℕ) : qVar ^ n = HahnSeries.single (n : ℤ) 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, qVar_def, HahnSeries.single_mul_single, one_mul, Nat.cast_add, Nat.cast_one]

theorem qVar_zpow_eq_single (k : ℤ) : qVar ^ k = HahnSeries.single k 1 := by
  cases k with
  | ofNat n => exact qVar_pow_eq_single n
  | negSucc n =>
    change (qVar ^ (n + 1))⁻¹ = HahnSeries.single (Int.negSucc n) 1
    rw [qVar_pow_eq_single (n + 1)]
    apply inv_eq_of_mul_eq_one
    rw [HahnSeries.single_mul_single, one_mul]
    have hsum : ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 := by omega
    rw [hsum, HahnSeries.single_zero_one]

@[simp, grind =]
theorem val_qUnit_zpow (k : ℤ) :
    ((qUnit ^ k : (LaurentSeries ℤ)ˣ) : LaurentSeries ℤ) = qVar ^ k := by
  cases k with
  | ofNat n => simp
  | negSucc n =>
    rw [zpow_negSucc]
    symm
    change (qVar ^ (n + 1))⁻¹ = ↑(qUnit ^ (n + 1))⁻¹
    apply inv_eq_of_mul_eq_one
    rw [show qVar ^ (n + 1) = (↑(qUnit ^ (n + 1)) : LaurentSeries ℤ) by simp]
    exact Units.mul_inv (qUnit ^ (n + 1))

theorem isUnit_qVar_zpow (k : ℤ) : IsUnit (qVar ^ k) := by
  rw [← val_qUnit_zpow]
  exact (qUnit ^ k).isUnit

theorem qVar_zpow_add (m n : ℤ) : qVar ^ (m + n) = qVar ^ m * qVar ^ n := by
  rw [← val_qUnit_zpow, zpow_add, Units.val_mul, val_qUnit_zpow, val_qUnit_zpow]

theorem qVar_zpow_neg (k : ℤ) : qVar ^ (-k) = (qVar ^ k)⁻¹ := by
  apply (inv_eq_of_mul_eq_one ?_).symm
  rw [← qVar_zpow_add, add_neg_cancel, zpow_zero]

@[simp, grind =]
theorem coeff_qVar_zpow (k l : ℤ) : (qVar ^ k).coeff l = if l = k then 1 else 0 := by
  rw [qVar_zpow_eq_single]
  by_cases h : l = k
  · subst h; simp
  · simp [h]

theorem coeff_qVar_zpow_mul (k : ℤ) (S : LaurentSeries ℤ) (l : ℤ) :
    (qVar ^ k * S).coeff l = S.coeff (l - k) := by
  rw [qVar_zpow_eq_single, show l = (l - k) + k by omega,
    HahnSeries.coeff_single_mul_add, one_mul, add_sub_cancel_right]

/-- Nonnegative `q`-integer `[n]_q = 1 + q + ⋯ + q^{n-1}` in `PowerSeries ℤ`. -/
noncomputable def qIntNat (n : ℕ) : PowerSeries ℤ :=
  QAnalogue.qInt PowerSeries.X n

theorem qIntNat_def (n : ℕ) : qIntNat n = QAnalogue.qInt PowerSeries.X n := by rfl

@[simp, grind =]
theorem qIntNat_zero : qIntNat 0 = 0 := by
  rw [qIntNat_def, QAnalogue.qInt_zero]

@[simp, grind =]
theorem qIntNat_one : qIntNat 1 = 1 := by
  rw [qIntNat_def, QAnalogue.qInt_one_right]

theorem qIntNat_succ (n : ℕ) : qIntNat (n + 1) = qIntNat n + PowerSeries.X ^ n := by
  rw [qIntNat_def, qIntNat_def, QAnalogue.qInt_succ]

theorem qIntNat_succ' (n : ℕ) : qIntNat (n + 1) = 1 + PowerSeries.X * qIntNat n := by
  rw [qIntNat_def, qIntNat_def, QAnalogue.qInt_succ']

theorem coeff_qIntNat (n j : ℕ) :
    PowerSeries.coeff j (qIntNat n) = if j < n then 1 else 0 := by
  rw [qIntNat_def, QAnalogue.qInt_def, map_sum]
  simp_rw [PowerSeries.coeff_X_pow]
  split_ifs with hj
  · refine Finset.sum_eq_single j (fun i _ hij ↦ ?_)
      (fun hmem ↦ False.elim (hmem (Finset.mem_range.mpr hj))) |>.trans (by simp)
    have hne : j ≠ i := Ne.symm hij
    simp [hne]
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hij : j ≠ i := by have := Finset.mem_range.mp hi; omega
    simp [hij]

@[simp, grind =]
theorem constantCoeff_qIntNat_of_pos {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.constantCoeff (qIntNat n) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_qIntNat]
  split_ifs with h
  · rfl
  · omega

/-- Signed `q`-integer `[k]_q` in `LaurentSeries ℤ` for all `k ∈ ℤ`. -/
noncomputable def qIntZ (k : ℤ) : LaurentSeries ℤ :=
  QAnalogue.signedQInt qUnit k

theorem qIntZ_def (k : ℤ) : qIntZ k = QAnalogue.signedQInt qUnit k := by rfl

@[simp, grind =]
theorem qIntZ_zero : qIntZ 0 = 0 := by
  rw [qIntZ_def, QAnalogue.signedQInt_zero]

@[simp, grind =]
theorem qIntZ_one : qIntZ 1 = 1 := by
  rw [qIntZ_def, QAnalogue.signedQInt_one]

theorem qIntZ_add (m n : ℤ) : qIntZ (m + n) = qIntZ m + qVar ^ m * qIntZ n := by
  rw [qIntZ_def, QAnalogue.signedQInt_add, val_qUnit_zpow, ← qIntZ_def, ← qIntZ_def]

theorem qIntZ_neg (k : ℤ) : qIntZ (-k) = -(qVar ^ (-k) * qIntZ k) := by
  rw [qIntZ_def, QAnalogue.signedQInt_neg, val_qUnit_zpow, ← qIntZ_def]

@[simp, grind =]
theorem qIntZ_neg_one : qIntZ (-1) = -qVar⁻¹ := by
  simpa [qVar_zpow_neg] using qIntZ_neg 1

/-- Forward recurrence `[k + 1]_q = q [k]_q + 1`. -/
theorem qIntZ_add_one (k : ℤ) : qIntZ (k + 1) = qVar * qIntZ k + 1 := by
  rw [add_comm k 1, qIntZ_add 1 k, qIntZ_one, zpow_one, add_comm]

/-- Uniqueness of the `q`-integer recurrence `f 0 = 0` and `f (k + 1) = q * f k + 1`. -/
theorem qIntZ_unique {f : ℤ → LaurentSeries ℤ} (h0 : f 0 = 0)
    (hrec : ∀ k : ℤ, f (k + 1) = qVar * f k + 1) : f = qIntZ := by
  funext k
  induction k using Int.induction_on with
  | zero => rw [h0, qIntZ_zero]
  | succ n ih => rw [hrec n, ih, qIntZ_add_one]
  | pred n ih =>
    have h1 := hrec (-(n : ℤ) - 1)
    have h2 := qIntZ_add_one (-(n : ℤ) - 1)
    rw [sub_add_cancel] at h1 h2
    have heq : qVar * f (-(n : ℤ) - 1) = qVar * qIntZ (-(n : ℤ) - 1) := by
      linear_combination ih - h1 + h2
    calc f (-(n : ℤ) - 1) = qVar⁻¹ * (qVar * f (-(n : ℤ) - 1)) := by
          rw [← mul_assoc, inv_mul_cancel_of_isUnit isUnit_qVar, one_mul]
      _ = qVar⁻¹ * (qVar * qIntZ (-(n : ℤ) - 1)) := by rw [heq]
      _ = qIntZ (-(n : ℤ) - 1) := by
          rw [← mul_assoc, inv_mul_cancel_of_isUnit isUnit_qVar, one_mul]

/-- Compatibility of `qIntZ` with polynomial/power-series `q`-integers `[n]_q` for `n : ℕ`. -/
@[simp, grind =]
theorem qIntZ_natCast (n : ℕ) : qIntZ (n : ℤ) = (qIntNat n : LaurentSeries ℤ) := by
  rw [qIntZ_def, QAnalogue.signedQInt_natCast, val_qUnit, qIntNat_def]
  have hmap := QAnalogue.map_qInt (HahnSeries.ofPowerSeries ℤ ℤ) PowerSeries.X n
  change ((QAnalogue.qInt PowerSeries.X n : PowerSeries ℤ) : LaurentSeries ℤ) =
    QAnalogue.qInt ((PowerSeries.X : PowerSeries ℤ) : LaurentSeries ℤ) n at hmap
  rw [coe_X_eq_qVar] at hmap
  exact hmap.symm

/-- Negative `q`-integer expansion `[k]_q = -∑_{i=1}^{-k} q^{-i}` for `k < 0`. -/
theorem qIntZ_of_neg {k : ℤ} (hk : k < 0) :
    qIntZ k = -∑ i ∈ Finset.Icc 1 (-k).toNat, qVar ^ (-(i : ℤ)) := by
  set m : ℕ := (-k).toNat
  have hm : 1 ≤ m := by omega
  have hk_eq : k = -(m : ℤ) := by omega
  rw [hk_eq, qIntZ_neg, qIntZ_natCast, qIntNat_def, QAnalogue.qInt_def]
  change -(qVar ^ (-(m : ℤ)) *
    (HahnSeries.ofPowerSeries ℤ ℤ) (∑ i ∈ Finset.range m, PowerSeries.X ^ i)) = _
  rw [map_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_bij (fun i _ ↦ m - i) ?_ ?_ ?_ ?_
  · intro i hi
    have := Finset.mem_range.mp hi
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    have := Finset.mem_range.mp hi₁
    have := Finset.mem_range.mp hi₂
    omega
  · intro j hj
    obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
    exact ⟨m - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi
    have him := Finset.mem_range.mp hi
    change qVar ^ (-(m : ℤ)) * ((PowerSeries.X ^ i : PowerSeries ℤ) : LaurentSeries ℤ) =
      qVar ^ (-((m - i : ℕ) : ℤ))
    rw [PowerSeries.coe_pow, coe_X_eq_qVar, ← zpow_natCast, ← qVar_zpow_add]
    congr 1
    omega

/-- Geometric-sum identity `(1 - q) [k]_q = 1 - q^k` in `LaurentSeries ℤ`. -/
theorem one_sub_qVar_mul_qIntZ (k : ℤ) : (1 - qVar) * qIntZ k = 1 - qVar ^ k := by
  simpa [qIntZ_def, val_qUnit, val_qUnit_zpow] using QAnalogue.one_sub_mul_signedQInt qUnit k

theorem isUnit_one_sub_qVar : IsUnit (1 - qVar) := by
  have hu : IsUnit (1 - PowerSeries.X : PowerSeries ℤ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  have hmap : IsUnit (((1 - PowerSeries.X : PowerSeries ℤ) : LaurentSeries ℤ)) :=
    hu.map (HahnSeries.ofPowerSeries ℤ ℤ)
  rwa [PowerSeries.coe_sub, PowerSeries.coe_one, coe_X_eq_qVar] at hmap

/-- Closed rational form `[k]_q = (1 - q^k) / (1 - q)` in `LaurentSeries ℤ`. -/
theorem qIntZ_eq_div (k : ℤ) : qIntZ k = (1 - qVar ^ k) / (1 - qVar) := by
  rw [laurent_div_def, ← one_sub_qVar_mul_qIntZ k, mul_comm (1 - qVar), mul_assoc,
    mul_inv_cancel_of_isUnit isUnit_one_sub_qVar, mul_one]

/-- Reciprocal `q`-integer identity `[k]_{q⁻¹} = q^{1 - k} [k]_q` for all `k : ℤ`. -/
theorem signedQInt_qUnit_inv (k : ℤ) :
    QAnalogue.signedQInt qUnit⁻¹ k = qVar ^ (1 - k) * qIntZ k := by
  have h1 := QAnalogue.one_sub_mul_signedQInt qUnit⁻¹ k
  have hpow : ((qUnit⁻¹ ^ k : (LaurentSeries ℤ)ˣ) : LaurentSeries ℤ) = qVar ^ (-k) := by
    rw [inv_zpow, ← zpow_neg, val_qUnit_zpow]
  rw [val_qUnit_inv, hpow] at h1
  have h2 : (1 - qVar⁻¹) * (qVar ^ (1 - k) * qIntZ k) = 1 - qVar ^ (-k) := by
    have hq_inv : qVar⁻¹ * qVar = 1 := inv_mul_cancel_of_isUnit isUnit_qVar
    have h1q : 1 - qVar⁻¹ = -qVar⁻¹ * (1 - qVar) := by
      rw [neg_mul, mul_sub, mul_one, hq_inv, neg_sub]
    have hsplit : qVar ^ (1 - k) = qVar * qVar ^ (-k) := by
      rw [sub_eq_add_neg, qVar_zpow_add, zpow_one]
    have hprod : qVar ^ (-k) * qVar ^ k = 1 := by
      rw [← qVar_zpow_add, neg_add_cancel, zpow_zero]
    calc (1 - qVar⁻¹) * (qVar ^ (1 - k) * qIntZ k)
        = -(qVar⁻¹ * qVar) * qVar ^ (-k) * ((1 - qVar) * qIntZ k) := by
            rw [h1q, hsplit]; ring
      _ = -qVar ^ (-k) * (1 - qVar ^ k) := by
            rw [hq_inv, neg_one_mul, one_sub_qVar_mul_qIntZ]
      _ = 1 - qVar ^ (-k) := by linear_combination hprod
  have hunit_inv : IsUnit (1 - qVar⁻¹) := by
    have h1q : 1 - qVar⁻¹ = -qVar⁻¹ * (1 - qVar) := by
      rw [neg_mul, mul_sub, mul_one, inv_mul_cancel_of_isUnit isUnit_qVar, neg_sub]
    rw [h1q]
    exact ((isUnit_inv_of_isUnit isUnit_qVar).neg).mul isUnit_one_sub_qVar
  exact hunit_inv.mul_left_cancel (h1.trans h2.symm)

/-- Reciprocal `q`-integer identity `[n]_{q⁻¹} = q^{1 - n} [n]_q` for all `n : ℕ`. -/
theorem signedQInt_qUnit_inv_natCast (n : ℕ) :
    QAnalogue.signedQInt qUnit⁻¹ (n : ℤ) = qVar ^ (1 - (n : ℤ)) * qIntZ n :=
  signedQInt_qUnit_inv (n : ℤ)

/-! ### Finite `q`-continued fraction tails, collapse, shift, and stabilization -/

/-- Finite `q`-continued fraction tail in `PowerSeries ℤ`. -/
noncomputable def qFinTail : List ℕ → PowerSeries ℤ
  | [] => 0
  | [c] => PowerSeries.X ^ (c - 1) * PowerSeries.invOfUnit (qIntNat c) 1
  | c :: d :: rest =>
    let u := qIntNat d + PowerSeries.X ^ d * qFinTail rest
    PowerSeries.X ^ c * u * PowerSeries.invOfUnit (1 + PowerSeries.X * qIntNat c * u) 1

theorem qFinTail_def (l : List ℕ) :
    qFinTail l = match l with
      | [] => 0
      | [c] => PowerSeries.X ^ (c - 1) * PowerSeries.invOfUnit (qIntNat c) 1
      | c :: d :: rest =>
        let u := qIntNat d + PowerSeries.X ^ d * qFinTail rest
        PowerSeries.X ^ c * u * PowerSeries.invOfUnit (1 + PowerSeries.X * qIntNat c * u) 1 := by
  cases l with
  | nil => rfl
  | cons c rest => cases rest <;> rfl

@[simp, grind =]
theorem qFinTail_nil : qFinTail [] = 0 := by rfl

@[simp, grind =]
theorem qFinTail_singleton (c : ℕ) :
    qFinTail [c] = PowerSeries.X ^ (c - 1) * PowerSeries.invOfUnit (qIntNat c) 1 := by rfl

@[simp, grind =]
theorem qFinTail_cons_cons (c d : ℕ) (rest : List ℕ) :
    qFinTail (c :: d :: rest) =
      let u := qIntNat d + PowerSeries.X ^ d * qFinTail rest
      PowerSeries.X ^ c * u * PowerSeries.invOfUnit (1 + PowerSeries.X * qIntNat c * u) 1 := by
  rfl

/-- Direct alternating Laurent continued-fraction tail in `LaurentSeries ℤ`:
`true` corresponds to odd steps `[a_k]_{q⁻¹} + q^{-a_k} / next` (terminating at `[a_n]_{q⁻¹}` on
singletons), and `false` corresponds to even steps `[a_k]_q + q^{a_k} / next` (terminating at
`[a_n]_q` on singletons). -/
noncomputable def qAltTail : Bool → List ℕ → LaurentSeries ℤ
  | _, [] => 0
  | true, [c] => QAnalogue.signedQInt qUnit⁻¹ c
  | false, [c] => qIntZ c
  | true, c :: d :: rest =>
    QAnalogue.signedQInt qUnit⁻¹ c + qVar ^ (-(c : ℤ)) / qAltTail false (d :: rest)
  | false, c :: d :: rest =>
    qIntZ c + qVar ^ (c : ℤ) / qAltTail true (d :: rest)

theorem qAltTail_def (b : Bool) (l : List ℕ) :
    qAltTail b l = match b, l with
      | _, [] => 0
      | true, [c] => QAnalogue.signedQInt qUnit⁻¹ c
      | false, [c] => qIntZ c
      | true, c :: d :: rest =>
        QAnalogue.signedQInt qUnit⁻¹ c + qVar ^ (-(c : ℤ)) / qAltTail false (d :: rest)
      | false, c :: d :: rest =>
        qIntZ c + qVar ^ (c : ℤ) / qAltTail true (d :: rest) := by
  cases b <;> cases l with
  | nil => rfl
  | cons c rest => cases rest <;> rfl

@[simp, grind =]
theorem qAltTail_nil (b : Bool) : qAltTail b [] = 0 := by cases b <;> rfl

@[simp, grind =]
theorem qAltTail_true_singleton (c : ℕ) :
    qAltTail true [c] = QAnalogue.signedQInt qUnit⁻¹ c := by rfl

@[simp, grind =]
theorem qAltTail_false_singleton (c : ℕ) :
    qAltTail false [c] = qIntZ c := by rfl

@[simp, grind =]
theorem qAltTail_true_cons_cons (c d : ℕ) (rest : List ℕ) :
    qAltTail true (c :: d :: rest) =
      QAnalogue.signedQInt qUnit⁻¹ c + qVar ^ (-(c : ℤ)) / qAltTail false (d :: rest) := by rfl

@[simp, grind =]
theorem qAltTail_false_cons_cons (c d : ℕ) (rest : List ℕ) :
    qAltTail false (c :: d :: rest) =
      qIntZ c + qVar ^ (c : ℤ) / qAltTail true (d :: rest) := by rfl

private lemma coe_X_pow_eq_qVar_zpow (n : ℕ) :
    ((PowerSeries.X ^ n : PowerSeries ℤ) : LaurentSeries ℤ) = qVar ^ (n : ℤ) := by
  rw [PowerSeries.coe_pow, coe_X_eq_qVar, zpow_natCast]

/-- Equivalence between `qFinTail` in `PowerSeries ℤ` and the reciprocal of `qAltTail true` in
`LaurentSeries ℤ` for all nonempty lists of positive integers. -/
theorem coe_qFinTail_eq_inv_qAltTail :
    ∀ {l : List ℕ}, l ≠ [] → (∀ c ∈ l, 1 ≤ c) →
      (qFinTail l : LaurentSeries ℤ) = (qAltTail true l)⁻¹
  | [], hl_ne, _ => absurd rfl hl_ne
  | [c], _, hl => by
    have hc : 1 ≤ c := hl c List.mem_cons_self
    rw [qFinTail_singleton, qAltTail_true_singleton, signedQInt_qUnit_inv, qIntZ_natCast]
    symm
    apply inv_eq_of_mul_eq_one
    have hinv : PowerSeries.constantCoeff (qIntNat c) = ((1 : ℤˣ) : ℤ) :=
      constantCoeff_qIntNat_of_pos hc
    calc (qVar ^ (1 - (c : ℤ)) * (qIntNat c : LaurentSeries ℤ)) *
          ((PowerSeries.X ^ (c - 1) * PowerSeries.invOfUnit (qIntNat c) 1 : PowerSeries ℤ) :
            LaurentSeries ℤ)
        = (qVar ^ (1 - (c : ℤ)) * qVar ^ ((c - 1 : ℕ) : ℤ)) *
            (((qIntNat c * PowerSeries.invOfUnit (qIntNat c) 1 : PowerSeries ℤ) :
              LaurentSeries ℤ)) := by
            rw [PowerSeries.coe_mul, PowerSeries.coe_mul, coe_X_pow_eq_qVar_zpow]; ring
      _ = 1 := by
            rw [← qVar_zpow_add, show (1 - (c : ℤ)) + ((c - 1 : ℕ) : ℤ) = 0 by omega, zpow_zero,
              PowerSeries.mul_invOfUnit _ 1 hinv, PowerSeries.coe_one, one_mul]
  | c :: d :: rest, _, hl => by
    have hc : 1 ≤ c := hl c List.mem_cons_self
    have hd : 1 ≤ d := hl d (List.mem_cons_of_mem c List.mem_cons_self)
    have hrest : ∀ x ∈ rest, 1 ≤ x :=
      fun x hx ↦ hl x (List.mem_cons_of_mem c (List.mem_cons_of_mem d hx))
    set u : PowerSeries ℤ := qIntNat d + PowerSeries.X ^ d * qFinTail rest
    have hd_ne : d ≠ 0 := by omega
    have hu_const : PowerSeries.constantCoeff u = ((1 : ℤˣ) : ℤ) := by
      simp [u, constantCoeff_qIntNat_of_pos hd, hd_ne]
    have hfalse : qAltTail false (d :: rest) = (u : LaurentSeries ℤ) := by
      rcases rest with _ | ⟨e, rest'⟩
      · simp [u, qAltTail_false_singleton]
      · have ih := coe_qFinTail_eq_inv_qAltTail (List.cons_ne_nil e rest') hrest
        rw [qAltTail_false_cons_cons, laurent_div_def, ← ih, qIntZ_natCast,
          ← coe_X_pow_eq_qVar_zpow, ← PowerSeries.coe_mul, ← PowerSeries.coe_add]
    set D : PowerSeries ℤ := 1 + PowerSeries.X * qIntNat c * u
    have hD_const : PowerSeries.constantCoeff D = ((1 : ℤˣ) : ℤ) := by simp [D]
    have htrue_mul : qAltTail true (c :: d :: rest) *
        ((qFinTail (c :: d :: rest) : PowerSeries ℤ) : LaurentSeries ℤ) = 1 := by
      rw [qAltTail_true_cons_cons, hfalse, laurent_div_def, signedQInt_qUnit_inv, qIntZ_natCast,
        qFinTail_cons_cons]
      change (qVar ^ (1 - (c : ℤ)) * (qIntNat c : LaurentSeries ℤ) +
          qVar ^ (-(c : ℤ)) * (u : LaurentSeries ℤ)⁻¹) *
          ((PowerSeries.X ^ c * u * PowerSeries.invOfUnit D 1 : PowerSeries ℤ) :
            LaurentSeries ℤ) = 1
      have hu_unit : IsUnit (u : LaurentSeries ℤ) := by
        have : IsUnit u := PowerSeries.isUnit_iff_constantCoeff.mpr ⟨1, hu_const.symm⟩
        exact this.map (HahnSeries.ofPowerSeries ℤ ℤ)
      have hterm1 : (qVar ^ (1 - (c : ℤ)) * (qIntNat c : LaurentSeries ℤ) +
            qVar ^ (-(c : ℤ)) * (u : LaurentSeries ℤ)⁻¹) *
            (qVar ^ (c : ℤ) * (u : LaurentSeries ℤ)) =
          (D : LaurentSeries ℤ) := by
        have hq1 : qVar ^ (1 - (c : ℤ)) * qVar ^ (c : ℤ) = qVar := by
          rw [← qVar_zpow_add, show (1 - (c : ℤ)) + (c : ℤ) = 1 by omega, zpow_one]
        have hq2 : qVar ^ (-(c : ℤ)) * qVar ^ (c : ℤ) = 1 := by
          rw [← qVar_zpow_add, neg_add_cancel, zpow_zero]
        have hD_coe : (D : LaurentSeries ℤ) =
            qVar * (qIntNat c : LaurentSeries ℤ) * (u : LaurentSeries ℤ) + 1 := by
          change ((1 + PowerSeries.X * qIntNat c * u : PowerSeries ℤ) : LaurentSeries ℤ) = _
          rw [PowerSeries.coe_add, PowerSeries.coe_one, PowerSeries.coe_mul,
            PowerSeries.coe_mul, coe_X_eq_qVar, add_comm]
        calc (qVar ^ (1 - (c : ℤ)) * (qIntNat c : LaurentSeries ℤ) +
              qVar ^ (-(c : ℤ)) * (u : LaurentSeries ℤ)⁻¹) *
              (qVar ^ (c : ℤ) * (u : LaurentSeries ℤ))
            = (qVar ^ (1 - (c : ℤ)) * qVar ^ (c : ℤ)) * (qIntNat c : LaurentSeries ℤ) *
                (u : LaurentSeries ℤ) +
              (qVar ^ (-(c : ℤ)) * qVar ^ (c : ℤ)) *
                ((u : LaurentSeries ℤ)⁻¹ * (u : LaurentSeries ℤ)) := by ring
          _ = qVar * (qIntNat c : LaurentSeries ℤ) * (u : LaurentSeries ℤ) + 1 := by
                rw [hq1, hq2, inv_mul_cancel_of_isUnit hu_unit, mul_one]
          _ = (D : LaurentSeries ℤ) := hD_coe.symm
      calc (qVar ^ (1 - (c : ℤ)) * (qIntNat c : LaurentSeries ℤ) +
            qVar ^ (-(c : ℤ)) * (u : LaurentSeries ℤ)⁻¹) *
            ((PowerSeries.X ^ c * u * PowerSeries.invOfUnit D 1 : PowerSeries ℤ) :
              LaurentSeries ℤ)
          = ((qVar ^ (1 - (c : ℤ)) * (qIntNat c : LaurentSeries ℤ) +
              qVar ^ (-(c : ℤ)) * (u : LaurentSeries ℤ)⁻¹) *
              (qVar ^ (c : ℤ) * (u : LaurentSeries ℤ))) *
              (PowerSeries.invOfUnit D 1 : LaurentSeries ℤ) := by
                rw [PowerSeries.coe_mul, PowerSeries.coe_mul, coe_X_pow_eq_qVar_zpow]
                ring
        _ = (D : LaurentSeries ℤ) * (PowerSeries.invOfUnit D 1 : LaurentSeries ℤ) := by
                rw [hterm1]
        _ = 1 := by rw [← PowerSeries.coe_mul, PowerSeries.mul_invOfUnit D 1 hD_const,
                PowerSeries.coe_one]
    exact (inv_eq_of_mul_eq_one htrue_mul).symm

/-- Collapse identity `qFinTail (l ++ [c, 1]) = qFinTail (l ++ [c + 1])`. -/
theorem qFinTail_append_collapse :
    ∀ (l : List ℕ) (c : ℕ), qFinTail (l ++ [c, 1]) = qFinTail (l ++ [c + 1])
  | [], c => by
    simp [qFinTail_cons_cons, qFinTail_singleton, qIntNat_succ']
  | [a], c => by
    have h1 : qFinTail [1] = 1 := by
      rw [qFinTail_singleton, Nat.sub_self, pow_zero, one_mul, qIntNat_one]
      simpa using PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
    simp [qFinTail_cons_cons, h1, qIntNat_succ]
  | a :: b :: rest, c => by
    simp only [List.cons_append, qFinTail_cons_cons]
    rw [qFinTail_append_collapse rest c]

/-- First-digit shift identity for `qFinTail`: incrementing the leading partial quotient `c ≥ 1`
corresponds to `t ↦ X * t / (1 + X * t)` in `PowerSeries ℤ`. -/
theorem qFinTail_succ_cons {c : ℕ} (hc : 1 ≤ c) (rest : List ℕ) :
    qFinTail ((c + 1) :: rest) =
      PowerSeries.X * qFinTail (c :: rest) *
        PowerSeries.invOfUnit (1 + PowerSeries.X * qFinTail (c :: rest)) 1 := by
  cases rest with
  | nil =>
    set t := qFinTail [c]
    have hq_const : PowerSeries.constantCoeff (qIntNat c) = ((1 : ℤˣ) : ℤ) :=
      constantCoeff_qIntNat_of_pos hc
    have hq1_const : PowerSeries.constantCoeff (qIntNat (c + 1)) = ((1 : ℤˣ) : ℤ) :=
      constantCoeff_qIntNat_of_pos (by omega)
    have h1t_const : PowerSeries.constantCoeff (1 + PowerSeries.X * t) = ((1 : ℤˣ) : ℤ) := by
      simp
    have hxt : qIntNat c * t = PowerSeries.X ^ (c - 1) := by
      calc qIntNat c * (PowerSeries.X ^ (c - 1) * PowerSeries.invOfUnit (qIntNat c) 1)
          = PowerSeries.X ^ (c - 1) * (qIntNat c * PowerSeries.invOfUnit (qIntNat c) 1) := by ring
        _ = PowerSeries.X ^ (c - 1) := by rw [PowerSeries.mul_invOfUnit _ 1 hq_const, mul_one]
    have hden : qIntNat c * (1 + PowerSeries.X * t) = qIntNat (c + 1) := by
      calc qIntNat c * (1 + PowerSeries.X * t)
          = qIntNat c + PowerSeries.X * (qIntNat c * t) := by ring
        _ = qIntNat c + PowerSeries.X ^ c := by
              rw [hxt, ← pow_succ', show c - 1 + 1 = c by omega]
        _ = qIntNat (c + 1) := (qIntNat_succ c).symm
    have hmul : (PowerSeries.X * t * PowerSeries.invOfUnit (1 + PowerSeries.X * t) 1) *
        qIntNat (c + 1) = PowerSeries.X ^ c := by
      calc (PowerSeries.X * t * PowerSeries.invOfUnit (1 + PowerSeries.X * t) 1) * qIntNat (c + 1)
          = PowerSeries.X * (qIntNat c * t) *
              (PowerSeries.invOfUnit (1 + PowerSeries.X * t) 1 * (1 + PowerSeries.X * t)) := by
                rw [← hden]; ring
        _ = PowerSeries.X ^ c := by
              rw [hxt, PowerSeries.invOfUnit_mul _ 1 h1t_const, mul_one, ← pow_succ',
                show c - 1 + 1 = c by omega]
    calc qFinTail [c + 1]
        = PowerSeries.X ^ c * PowerSeries.invOfUnit (qIntNat (c + 1)) 1 := by
            simp [qFinTail_singleton]
      _ = (PowerSeries.X * t * PowerSeries.invOfUnit (1 + PowerSeries.X * t) 1) *
            (qIntNat (c + 1) * PowerSeries.invOfUnit (qIntNat (c + 1)) 1) := by
            rw [← mul_assoc, hmul]
      _ = PowerSeries.X * t * PowerSeries.invOfUnit (1 + PowerSeries.X * t) 1 := by
            rw [PowerSeries.mul_invOfUnit _ 1 hq1_const, mul_one]
  | cons d rest' =>
    set u := qIntNat d + PowerSeries.X ^ d * qFinTail rest'
    set D := 1 + PowerSeries.X * qIntNat c * u
    set D' := 1 + PowerSeries.X * qIntNat (c + 1) * u
    set t := PowerSeries.X ^ c * u * PowerSeries.invOfUnit D 1
    have hD_const : PowerSeries.constantCoeff D = ((1 : ℤˣ) : ℤ) := by simp [D]
    have hD'_const : PowerSeries.constantCoeff D' = ((1 : ℤˣ) : ℤ) := by simp [D']
    have h1t_const : PowerSeries.constantCoeff (1 + PowerSeries.X * t) = ((1 : ℤˣ) : ℤ) := by
      simp
    have hDt : D * t = PowerSeries.X ^ c * u := by
      calc D * (PowerSeries.X ^ c * u * PowerSeries.invOfUnit D 1)
          = PowerSeries.X ^ c * u * (D * PowerSeries.invOfUnit D 1) := by ring
        _ = PowerSeries.X ^ c * u := by rw [PowerSeries.mul_invOfUnit D 1 hD_const, mul_one]
    have hpow_c : PowerSeries.X * (PowerSeries.X ^ c * u) = PowerSeries.X ^ (c + 1) * u := by
      rw [← mul_assoc, ← pow_succ']
    have hden : D * (1 + PowerSeries.X * t) = D' := by
      calc D * (1 + PowerSeries.X * t)
          = D + PowerSeries.X * (D * t) := by ring
        _ = 1 + PowerSeries.X * qIntNat c * u + PowerSeries.X ^ (c + 1) * u := by
              rw [hDt, hpow_c]
        _ = 1 + PowerSeries.X * (qIntNat c + PowerSeries.X ^ c) * u := by ring
        _ = D' := by rw [← qIntNat_succ c]
    have hmul : (PowerSeries.X * t * PowerSeries.invOfUnit (1 + PowerSeries.X * t) 1) * D' =
        PowerSeries.X ^ (c + 1) * u := by
      calc (PowerSeries.X * t * PowerSeries.invOfUnit (1 + PowerSeries.X * t) 1) * D'
          = PowerSeries.X * (D * t) *
              (PowerSeries.invOfUnit (1 + PowerSeries.X * t) 1 * (1 + PowerSeries.X * t)) := by
                rw [← hden]; ring
        _ = PowerSeries.X ^ (c + 1) * u := by
              rw [hDt, PowerSeries.invOfUnit_mul _ 1 h1t_const, mul_one, hpow_c]
    calc qFinTail ((c + 1) :: d :: rest')
        = PowerSeries.X ^ (c + 1) * u * PowerSeries.invOfUnit D' 1 := by rfl
      _ = (PowerSeries.X * t * PowerSeries.invOfUnit (1 + PowerSeries.X * t) 1) *
            (D' * PowerSeries.invOfUnit D' 1) := by rw [← mul_assoc, hmul]
      _ = PowerSeries.X * t * PowerSeries.invOfUnit (1 + PowerSeries.X * t) 1 := by
            rw [PowerSeries.mul_invOfUnit D' 1 hD'_const, mul_one]

/-- Exact two-step difference identity for `qFinTail`-type Möbius steps in `PowerSeries ℤ`. -/
private lemma twoStep_sub_eq (c d : ℕ) (t₁ t₂ : PowerSeries ℤ) :
    let u₁ := qIntNat d + PowerSeries.X ^ d * t₁
    let u₂ := qIntNat d + PowerSeries.X ^ d * t₂
    let D₁ := 1 + PowerSeries.X * qIntNat c * u₁
    let D₂ := 1 + PowerSeries.X * qIntNat c * u₂
    PowerSeries.X ^ c * u₁ * PowerSeries.invOfUnit D₁ 1 -
        PowerSeries.X ^ c * u₂ * PowerSeries.invOfUnit D₂ 1 =
      PowerSeries.X ^ (c + d) * (t₁ - t₂) *
        PowerSeries.invOfUnit D₁ 1 * PowerSeries.invOfUnit D₂ 1 := by
  intro u₁ u₂ D₁ D₂
  have hD₁ : PowerSeries.constantCoeff D₁ = ((1 : ℤˣ) : ℤ) := by simp [D₁]
  have hD₂ : PowerSeries.constantCoeff D₂ = ((1 : ℤˣ) : ℤ) := by simp [D₂]
  have hu : u₁ - u₂ = PowerSeries.X ^ d * (t₁ - t₂) := by simp [u₁, u₂]; ring
  set diff := PowerSeries.X ^ c * u₁ * PowerSeries.invOfUnit D₁ 1 -
    PowerSeries.X ^ c * u₂ * PowerSeries.invOfUnit D₂ 1
  have hkey : diff * (D₁ * D₂) = PowerSeries.X ^ (c + d) * (t₁ - t₂) := by
    calc diff * (D₁ * D₂)
        = PowerSeries.X ^ c * u₁ * (PowerSeries.invOfUnit D₁ 1 * D₁) * D₂ -
            PowerSeries.X ^ c * u₂ * (PowerSeries.invOfUnit D₂ 1 * D₂) * D₁ := by
              simp only [diff]; ring
      _ = PowerSeries.X ^ c * (u₁ * D₂ - u₂ * D₁) := by
            rw [PowerSeries.invOfUnit_mul D₁ 1 hD₁, PowerSeries.invOfUnit_mul D₂ 1 hD₂]
            ring
      _ = PowerSeries.X ^ c * (u₁ - u₂) := by simp only [D₁, D₂]; ring
      _ = PowerSeries.X ^ (c + d) * (t₁ - t₂) := by rw [hu, ← mul_assoc, ← pow_add]
  have hone : D₁ * D₂ * PowerSeries.invOfUnit D₁ 1 * PowerSeries.invOfUnit D₂ 1 = 1 := by
    calc D₁ * D₂ * PowerSeries.invOfUnit D₁ 1 * PowerSeries.invOfUnit D₂ 1
        = (D₁ * PowerSeries.invOfUnit D₁ 1) * (D₂ * PowerSeries.invOfUnit D₂ 1) := by ring
      _ = 1 := by rw [PowerSeries.mul_invOfUnit D₁ 1 hD₁,
                    PowerSeries.mul_invOfUnit D₂ 1 hD₂, mul_one]
  calc diff = diff * 1 := (mul_one diff).symm
    _ = diff * (D₁ * D₂ * PowerSeries.invOfUnit D₁ 1 * PowerSeries.invOfUnit D₂ 1) := by
          rw [hone]
    _ = (diff * (D₁ * D₂)) * PowerSeries.invOfUnit D₁ 1 * PowerSeries.invOfUnit D₂ 1 := by ring
    _ = PowerSeries.X ^ (c + d) * (t₁ - t₂) *
          PowerSeries.invOfUnit D₁ 1 * PowerSeries.invOfUnit D₂ 1 := by rw [hkey]

private lemma X_pow_dvd_qFinTail_sub_of_even_prefix :
    ∀ (m : ℕ) {l₁ l₂ : List ℕ},
      (∀ x ∈ l₁, 1 ≤ x) → l₁.length = 2 * m → l₁ <+: l₂ →
      PowerSeries.X ^ (2 * m) ∣ (qFinTail l₁ - qFinTail l₂)
  | 0, _, _, _, _, _ => by simp
  | m + 1, l₁, l₂, hl₁, hlen, hpref => by
    obtain ⟨c, l₁', rfl⟩ : ∃ c l₁', l₁ = c :: l₁' := by
      cases l₁ with
      | nil => simp at hlen
      | cons c l₁' => exact ⟨c, l₁', rfl⟩
    obtain ⟨d, rest₁, rfl⟩ : ∃ d rest₁, l₁' = d :: rest₁ := by
      cases l₁' with
      | nil => simp at hlen; omega
      | cons d rest₁ => exact ⟨d, rest₁, rfl⟩
    obtain ⟨t, rfl⟩ := hpref
    simp only [List.cons_append]
    have hc : 1 ≤ c := hl₁ c List.mem_cons_self
    have hd : 1 ≤ d := hl₁ d (List.mem_cons_of_mem c List.mem_cons_self)
    have hrest₁ : ∀ x ∈ rest₁, 1 ≤ x :=
      fun x hx ↦ hl₁ x (List.mem_cons_of_mem c (List.mem_cons_of_mem d hx))
    have hlen' : rest₁.length = 2 * m := by simp at hlen; omega
    have ih := X_pow_dvd_qFinTail_sub_of_even_prefix m hrest₁ hlen' (List.prefix_append rest₁ t)
    rw [qFinTail_cons_cons, qFinTail_cons_cons, twoStep_sub_eq]
    obtain ⟨g, hg⟩ := ih
    rw [hg]
    have hpow : 2 * (m + 1) ≤ c + d + 2 * m := by omega
    refine dvd_trans (pow_dvd_pow PowerSeries.X hpow) ?_
    use g * PowerSeries.invOfUnit
        (1 + PowerSeries.X * qIntNat c * (qIntNat d + PowerSeries.X ^ d * qFinTail rest₁)) 1 *
      PowerSeries.invOfUnit
        (1 + PowerSeries.X * qIntNat c *
          (qIntNat d + PowerSeries.X ^ d * qFinTail (rest₁ ++ t))) 1
    rw [pow_add]
    ring

/-- `q`-adic stabilization of `qFinTail`: any two positive-digit lists sharing a common
even-length prefix `l₁` of length `2 * m` have identical `q`-coefficients below degree `2 * m`. -/
theorem coeff_qFinTail_eq_of_even_prefix {l₁ l₂ : List ℕ} {m : ℕ}
    (hl₁ : ∀ x ∈ l₁, 1 ≤ x) (hlen : l₁.length = 2 * m) (hpref : l₁ <+: l₂)
    {j : ℕ} (hj : j < 2 * m) :
    PowerSeries.coeff j (qFinTail l₁) = PowerSeries.coeff j (qFinTail l₂) := by
  have hdvd := X_pow_dvd_qFinTail_sub_of_even_prefix m hl₁ hlen hpref
  have hzero : PowerSeries.coeff j (qFinTail l₁ - qFinTail l₂) = 0 :=
    (PowerSeries.X_pow_dvd_iff.mp hdvd) j hj
  rwa [map_sub, sub_eq_zero] at hzero

end Papers.arxiv_2604_19898
