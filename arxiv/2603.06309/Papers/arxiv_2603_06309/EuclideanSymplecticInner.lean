module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanat Abdukhalikov, Gyanendra K. Verma,
   "Quasi-twisted codes and their connection with additive constacyclic codes over finite
   fields", arXiv:2603.06309 (v2), https://arxiv.org/abs/2603.06309. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.Hull
public import Mathlib.Algebra.Polynomial.Reverse
public import Papers.arxiv_2603_06309.QuotientRing
public import TauCeti.InformationTheory.Coding.EuclideanDual

/-!
# Euclidean and Symplectic Pairings and Duals of Quasi-Twisted Codes

Formalization of the twisted-reflection, Euclidean inner-product, and symplectic inner-product
foundations (Lemmas 4.1, 4.2, and 4.3, Proposition 4.4, Equation (5.1)) from Sections 4 and 5 of
Abdukhalikov and Verma, *Quasi-twisted codes and their connection with additive constacyclic codes
over finite fields* (`arXiv:2603.06309v2`), in Lean under standard Lean axioms.

## Main declarations

* `polyCirc`, `polyCirc_eq_C_mul_X_pow_mul_reverse`, `toConstacyclicQuot_polyCirc_eq`,
  `reverse_X_pow_sub_C`, `natDegree_reverse_of_dvd_X_pow_sub_C`,
  `reverse_reverse_of_dvd_X_pow_sub_C`, `reverse_dvd_X_pow_sub_C_inv`,
  `reverse_mul_dvd_X_pow_sub_C_inv_mul_reverse`, `isCoprime_X_pow_X_pow_sub_C`.
* `euclideanInnerQuot`, `euclideanInnerPoly`, `euclideanInnerQuot_mul_polyCirc`,
  `euclideanInnerQuot_mul_right`, `euclideanInnerQT`, `euclideanInnerQT2`,
  `euclideanDualQT`, `euclideanDualQT2`, `finrank_add_finrank_euclideanDualQT`,
  `finrank_add_finrank_euclideanDualQT2`.
* `map_interleaved_euclideanDualQT`, `isQuasiTwistedCode_euclideanDual`.
* `symplecticInnerQT2`, `symplecticInnerQT`, `symplecticDualQT2`, `symplecticDualQT`,
  `finrank_add_finrank_symplecticDualQT2`, `finrank_add_finrank_symplecticDualQT`.
* `qt2PhaseEquiv`, `symplecticInnerQT2_eq_symplecticForm`,
  `map_symplecticDualQT2_eq_symplecticDual`, `qtPhaseEquiv`,
  `symplecticInnerQT_eq_symplecticForm`, `map_symplecticDualQT_eq_symplecticDual`,
  `isQuasiTwistedCode_symplecticDualQT2`, `isQuasiTwistedCode_symplecticDualQT`,
  `isQuasiTwistedPhase_symplecticDual`.

## Source correspondence

* Section 4: Lemma 4.1 (nondegeneracy), definitions of reciprocal `t^*` and `t^∘`, Lemma 4.2,
  Lemma 4.3, Proposition 4.4.
* Section 5: Equation (5.1) and symplectic dual codes.
-/

public section

open Finset Polynomial TauCeti

namespace Papers.arxiv_2603_06309

local notation "CQuot" => ConstacyclicQuot
local notation "toCQuot" => toConstacyclicQuot
local notation "QTMod" => QuasiTwistedModule
local notation "QTCode" => QuasiTwistedCode
local notation "QTCode2" => QuasiTwistedCode2

/-! #### Twisted reflection `polyCirc` and reciprocal divisibility -/

/-- The twisted reflection `t^∘(X) = C lam * reflect m t`. -/
noncomputable def polyCirc {F : Type*} [CommRing F] (m : ℕ) (lam : F) (t : F[X]) : F[X] :=
  C lam * Polynomial.reflect m t

/-- Defining equation for `polyCirc`. -/
theorem polyCirc_def {F : Type*} [CommRing F] (m : ℕ) (lam : F) (t : F[X]) :
    polyCirc m lam t = C lam * Polynomial.reflect m t := by
  rfl

/-- `polyCirc m lam 0 = 0`. -/
@[simp, grind =]
theorem polyCirc_zero {F : Type*} [CommRing F] (m : ℕ) (lam : F) :
    polyCirc m lam (0 : F[X]) = 0 := by
  simp [polyCirc]

/-- `polyCirc m lam` is additive. -/
theorem polyCirc_add {F : Type*} [CommRing F] (m : ℕ) (lam : F) (s t : F[X]) :
    polyCirc m lam (s + t) = polyCirc m lam s + polyCirc m lam t := by
  simp [polyCirc, reflect_add, mul_add]

/-- `polyCirc m lam` commutes with multiplication by constant polynomials `C a`. -/
theorem polyCirc_C_mul {F : Type*} [CommRing F] (m : ℕ) (lam a : F) (t : F[X]) :
    polyCirc m lam (C a * t) = C a * polyCirc m lam t := by
  simp [polyCirc, reflect_C_mul, mul_left_comm]

/-- Value of `polyCirc m lam` on a monomial `C a * X ^ i` with `i ≤ m`. -/
theorem polyCirc_C_mul_X_pow {F : Type*} [CommRing F] {m : ℕ} (lam : F) {i : ℕ} (hi : i ≤ m)
    (a : F) : polyCirc m lam (C a * X ^ i) = C a * (C lam * X ^ (m - i)) := by
  rw [polyCirc, reflect_C_mul_X_pow, revAt_le hi, mul_left_comm]

/-- Value of `polyCirc m lam` on `monomial i a` with `i ≤ m`. -/
theorem polyCirc_monomial {F : Type*} [CommRing F] {m : ℕ} (lam : F) {i : ℕ} (hi : i ≤ m)
    (a : F) : polyCirc m lam (Polynomial.monomial i a) = C lam * Polynomial.monomial (m - i) a := by
  rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, polyCirc_C_mul_X_pow lam hi a,
    mul_left_comm]

/-- Value of `polyCirc m lam` on `X ^ i` with `i ≤ m`. -/
theorem polyCirc_X_pow {F : Type*} [CommRing F] {m : ℕ} (lam : F) {i : ℕ} (hi : i ≤ m) :
    polyCirc m lam (X ^ i) = C lam * X ^ (m - i) := by
  simpa only [map_one, one_mul] using polyCirc_C_mul_X_pow lam hi (1 : F)

/-- Relation between `polyCirc m lam t` and `t.reverse` for `t.natDegree ≤ m`. -/
theorem polyCirc_eq_C_mul_X_pow_mul_reverse {F : Type*} [CommRing F] {m : ℕ} (lam : F) {t : F[X]}
    (ht : t.natDegree ≤ m) :
    polyCirc m lam t = C lam * X ^ (m - t.natDegree) * t.reverse := by
  have href : Polynomial.reflect m t = X ^ (m - t.natDegree) * t.reverse := by
    have hmul := reflect_mul (1 : F[X]) t (F := m - t.natDegree) (G := t.natDegree) (by simp)
      le_rfl
    simpa only [Nat.sub_add_cancel ht, one_mul, reflect_one, Polynomial.reverse] using hmul
  rw [polyCirc, href, mul_assoc]

/-- Explicit residue expansion of `polyCirc m lam t` in `ConstacyclicQuot F m lam⁻¹`. -/
theorem toConstacyclicQuot_polyCirc_eq {F : Type*} [Field F] {m : ℕ} [NeZero m] {lam : F}
    (hlam : lam ≠ 0) {t : F[X]} (ht : t.natDegree ≤ m) :
    toCQuot m lam⁻¹ (polyCirc m lam t) = toCQuot m lam⁻¹
      (C (t.coeff 0 + lam * t.coeff m) + C lam * ∑ i ∈ Ico 1 m, C (t.coeff (m - i)) * X ^ i) := by
  rw [toConstacyclicQuot_eq_iff]; refine ⟨C (lam * t.coeff 0), ?_⟩; ext k
  have hsum_coeff : (∑ i ∈ Ico 1 m, C (t.coeff (m - i)) * X ^ i).coeff k =
      if 1 ≤ k ∧ k < m then t.coeff (m - k) else 0 := by
    rw [finsetSum_coeff]; simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    split_ifs with hk
    · refine (sum_eq_single k (fun i _ hik ↦ ?_) (fun hnot ↦ absurd (mem_Ico.mpr hk) hnot)).trans
        ?_
      · split_ifs with h <;> [exact absurd h.symm hik; rfl]
      · simp
    · refine sum_eq_zero fun i hi ↦ ?_
      split_ifs with h <;> [exact absurd (h ▸ mem_Ico.mp hi) hk; rfl]
  rw [coeff_sub, polyCirc, coeff_C_mul, coeff_reflect, coeff_add, coeff_C, coeff_C_mul, hsum_coeff,
    sub_mul, coeff_sub, coeff_mul_C, coeff_X_pow, ← map_mul, coeff_C]
  rcases eq_or_ne k 0 with rfl | hk0
  · have hm0 : (0 : ℕ) ≠ m := (NeZero.ne m).symm
    have hlam_inv : lam * t.coeff 0 * lam⁻¹ = t.coeff 0 := by
      rw [mul_right_comm, mul_inv_cancel₀ hlam, one_mul]
    simp only [revAt_zero, ↓reduceIte, not_le.mpr Nat.one_pos, false_and, mul_zero, add_zero, hm0]
    rw [mul_comm lam⁻¹, hlam_inv]; ring
  · rcases lt_trichotomy k m with hkm | hkm_eq | hmk
    · simp [revAt_le hkm.le, hk0, hkm.ne, Nat.one_le_iff_ne_zero.mpr hk0, hkm]
    · subst hkm_eq; simp [revAt_le le_rfl, NeZero.ne k]
    · simp [revAt_eq_self_of_lt hmk, hk0, hmk.ne', not_lt.mpr hmk.le, coeff_eq_zero_of_natDegree_lt
        (ht.trans_lt hmk)]

/-- When `lam ≠ 0`, `(X ^ m - C lam).reverse = C (-lam) * (X ^ m - C lam⁻¹)`. -/
theorem reverse_X_pow_sub_C {F : Type*} [Field F] {m : ℕ} {lam : F} (hlam : lam ≠ 0) :
    (X ^ m - C lam).reverse = C (-lam) * (X ^ m - C lam⁻¹) := by
  have hsub : (X ^ m - C lam : F[X]) = X ^ m + C (-lam) := by rw [map_neg, sub_eq_add_neg]
  have hrev_pow : (X ^ m : F[X]).reverse = 1 := by
    rw [← one_mul (X ^ m : F[X]), reverse_mul_X_pow, ← C_1, reverse_C, C_1]
  rw [hsub, reverse_add_C, hrev_pow, natDegree_X_pow, mul_sub, ← map_mul, neg_mul, mul_inv_cancel₀
    hlam, map_neg C 1, map_one C]; ring

/-- Any divisor `t ∣ X ^ m - C lam` (`lam ≠ 0`, `m ≠ 0`) has `t.coeff 0 ≠ 0`. -/
theorem coeff_zero_ne_zero_of_dvd_X_pow_sub_C {F : Type*} [Field F] {m : ℕ} [NeZero m] {lam : F}
    (hlam : lam ≠ 0) {t : F[X]} (ht : t ∣ X ^ m - C lam) : t.coeff 0 ≠ 0 := by
  obtain ⟨q, hq⟩ := ht; intro ht0; have hev := congrArg (fun p : F[X] ↦ p.coeff 0) hq
  have hm0 : (0 : ℕ) ≠ m := (NeZero.ne m).symm
  simp only [coeff_sub, coeff_X_pow, hm0, ↓reduceIte, coeff_C_zero, zero_sub, mul_coeff_zero, ht0,
    zero_mul, neg_eq_zero] at hev
  exact hlam hev

/-- Any divisor `t ∣ X ^ m - C lam` (`lam ≠ 0`, `m ≠ 0`) has `t.reverse.natDegree = t.natDegree`. -/
theorem natDegree_reverse_of_dvd_X_pow_sub_C {F : Type*} [Field F] {m : ℕ} [NeZero m] {lam : F}
    (hlam : lam ≠ 0) {t : F[X]} (ht : t ∣ X ^ m - C lam) : t.reverse.natDegree = t.natDegree := by
  rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (Or.inr
    (coeff_zero_ne_zero_of_dvd_X_pow_sub_C hlam ht)), Nat.sub_zero]

/-- Any divisor `t ∣ X ^ m - C lam` (`lam ≠ 0`, `m ≠ 0`) satisfies `t.reverse.reverse = t`. -/
theorem reverse_reverse_of_dvd_X_pow_sub_C {F : Type*} [Field F] {m : ℕ} [NeZero m] {lam : F}
    (hlam : lam ≠ 0) {t : F[X]} (ht : t ∣ X ^ m - C lam) : t.reverse.reverse = t := by
  ext k
  rw [coeff_reverse, coeff_reverse, natDegree_reverse_of_dvd_X_pow_sub_C hlam ht, revAt_invol]

/-- If `t ∣ X ^ m - C lam` (`lam ≠ 0`), then `t.reverse ∣ X ^ m - C lam⁻¹`. -/
theorem reverse_dvd_X_pow_sub_C_inv {F : Type*} [Field F] {m : ℕ} {lam : F}
    (hlam : lam ≠ 0) {t : F[X]} (ht : t ∣ X ^ m - C lam) : t.reverse ∣ (X ^ m - C lam⁻¹) := by
  obtain ⟨q, hq⟩ := ht; have hrev := congrArg Polynomial.reverse hq
  rw [reverse_X_pow_sub_C hlam, reverse_mul_of_domain] at hrev; refine ⟨C (-lam⁻¹) * q.reverse, ?_⟩
  calc
    X ^ m - C lam⁻¹ = C (-lam⁻¹) * (C (-lam) * (X ^ m - C lam⁻¹)) := by
      rw [← mul_assoc, ← map_mul, neg_mul_neg, inv_mul_cancel₀ hlam, map_one, one_mul]
    _ = t.reverse * (C (-lam⁻¹) * q.reverse) := by rw [hrev]; ring

/-- Divisibility of reversed generator polynomials modulo `X ^ m - C lam⁻¹`. -/
theorem reverse_mul_dvd_X_pow_sub_C_inv_mul_reverse {F : Type*} [Field F] {m : ℕ}
    {lam : F} (hlam : lam ≠ 0) {g₁₁ g₁₂ g₂₂ : F[X]} (hdvd : g₁₁ * g₂₂ ∣ (X ^ m - C lam) * g₁₂) :
    g₁₁.reverse * g₂₂.reverse ∣ (X ^ m - C lam⁻¹) * g₁₂.reverse := by
  obtain ⟨q, hq⟩ := hdvd; have hrev := congrArg Polynomial.reverse hq
  rw [reverse_mul_of_domain, reverse_mul_of_domain, reverse_mul_of_domain, reverse_X_pow_sub_C
    hlam] at hrev
  refine ⟨C (-lam⁻¹) * q.reverse, ?_⟩
  calc
    (X ^ m - C lam⁻¹) * g₁₂.reverse = C (-lam⁻¹) * (C (-lam) * (X ^ m - C lam⁻¹) * g₁₂.reverse) :=
      by rw [← mul_assoc, ← mul_assoc, ← map_mul, neg_mul_neg, inv_mul_cancel₀ hlam, map_one,
        one_mul]
    _ = g₁₁.reverse * g₂₂.reverse * (C (-lam⁻¹) * q.reverse) := by rw [hrev]; ring

/-- When `lam ≠ 0` and `m ≠ 0`, `X ^ k` is coprime to `X ^ m - C lam` in `F[X]`. -/
theorem isCoprime_X_pow_X_pow_sub_C {F : Type*} [Field F] {m : ℕ} [NeZero m] {lam : F}
    (hlam : lam ≠ 0) (k : ℕ) : IsCoprime (X ^ k) (X ^ m - C lam) := by
  refine IsCoprime.pow_left ⟨C lam⁻¹ * X ^ (m - 1), -C lam⁻¹, ?_⟩
  have hm : 0 < m := NeZero.pos m
  calc
    (C lam⁻¹ * X ^ (m - 1)) * X + -C lam⁻¹ * (X ^ m - C lam) =
        C lam⁻¹ * (X ^ (m - 1 + 1) - (X ^ m - C lam)) := by rw [pow_succ]; ring
    _ = C lam⁻¹ * C lam := by rw [Nat.sub_add_cancel hm, sub_sub_cancel]
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hlam, map_one]

/-! #### Euclidean inner product and duals -/

/-- Euclidean inner product pairing `ConstacyclicQuot F m lam × ConstacyclicQuot F m lam⁻¹ → F`. -/
noncomputable def euclideanInnerQuot {F : Type*} [Field F] (m : ℕ) [NeZero m] (lam : F)
    (a : CQuot F m lam) (b : CQuot F m lam⁻¹) : F :=
  ∑ i : Fin m, (reprPoly m lam a).coeff i.1 * (reprPoly m lam⁻¹ b).coeff i.1

/-- Explicit coefficient sum formula for `euclideanInnerQuot m lam a b`. -/
theorem euclideanInnerQuot_apply {F : Type*} [Field F] (m : ℕ) [NeZero m] (lam : F)
    (a : CQuot F m lam) (b : CQuot F m lam⁻¹) :
    euclideanInnerQuot m lam a b =
      ∑ i : Fin m, (reprPoly m lam a).coeff i.1 * (reprPoly m lam⁻¹ b).coeff i.1 := by
  rfl

/-- `euclideanInnerQuot m lam a b` equals the dot product of `constacyclicQuotEquivFun` images. -/
theorem euclideanInnerQuot_eq_dotProduct {F : Type*} [Field F] (m : ℕ) [NeZero m] (lam : F)
    (a : CQuot F m lam) (b : CQuot F m lam⁻¹) :
    euclideanInnerQuot m lam a b =
      constacyclicQuotEquivFun F m lam a ⬝ᵥ constacyclicQuotEquivFun F m lam⁻¹ b := by
  rw [euclideanInnerQuot_apply, constacyclicQuotEquivFun_apply, constacyclicQuotEquivFun_apply]
  rfl

@[simp]
theorem euclideanInnerQuot_zero_left {F : Type*} [Field F] (m : ℕ) [NeZero m] (lam : F)
    (b : CQuot F m lam⁻¹) : euclideanInnerQuot m lam 0 b = 0 := by
  simp [euclideanInnerQuot_eq_dotProduct]

@[simp]
theorem euclideanInnerQuot_zero_right {F : Type*} [Field F] (m : ℕ) [NeZero m] (lam : F)
    (a : CQuot F m lam) : euclideanInnerQuot m lam a 0 = 0 := by
  simp [euclideanInnerQuot_eq_dotProduct]

@[simp]
theorem euclideanInnerQuot_add_left {F : Type*} [Field F] (m : ℕ) [NeZero m] (lam : F)
    (a₁ a₂ : CQuot F m lam) (b : CQuot F m lam⁻¹) :
    euclideanInnerQuot m lam (a₁ + a₂) b =
      euclideanInnerQuot m lam a₁ b + euclideanInnerQuot m lam a₂ b := by
  simp [euclideanInnerQuot_eq_dotProduct, add_dotProduct]

@[simp]
theorem euclideanInnerQuot_add_right {F : Type*} [Field F] (m : ℕ) [NeZero m] (lam : F)
    (a : CQuot F m lam) (b₁ b₂ : CQuot F m lam⁻¹) :
    euclideanInnerQuot m lam a (b₁ + b₂) =
      euclideanInnerQuot m lam a b₁ + euclideanInnerQuot m lam a b₂ := by
  simp [euclideanInnerQuot_eq_dotProduct, dotProduct_add]

@[simp]
theorem euclideanInnerQuot_neg_left {F : Type*} [Field F] (m : ℕ) [NeZero m] (lam : F)
    (a : CQuot F m lam) (b : CQuot F m lam⁻¹) :
    euclideanInnerQuot m lam (-a) b = -euclideanInnerQuot m lam a b := by
  simp [euclideanInnerQuot_eq_dotProduct]

@[simp]
theorem euclideanInnerQuot_neg_right {F : Type*} [Field F] (m : ℕ) [NeZero m] (lam : F)
    (a : CQuot F m lam) (b : CQuot F m lam⁻¹) :
    euclideanInnerQuot m lam a (-b) = -euclideanInnerQuot m lam a b := by
  simp [euclideanInnerQuot_eq_dotProduct]

@[simp]
theorem euclideanInnerQuot_smul_left {F : Type*} [Field F] (m : ℕ) [NeZero m] (lam : F) (c : F)
    (a : CQuot F m lam) (b : CQuot F m lam⁻¹) :
    euclideanInnerQuot m lam (c • a) b = c * euclideanInnerQuot m lam a b := by
  simp [euclideanInnerQuot_eq_dotProduct, smul_dotProduct]

@[simp]
theorem euclideanInnerQuot_smul_right {F : Type*} [Field F] (m : ℕ) [NeZero m] (lam : F) (c : F)
    (a : CQuot F m lam) (b : CQuot F m lam⁻¹) :
    euclideanInnerQuot m lam a (c • b) = c * euclideanInnerQuot m lam a b := by
  simp [euclideanInnerQuot_eq_dotProduct, dotProduct_smul]

/-- Polynomial-level Euclidean inner product modulo `X ^ m - C lam` and `X ^ m - C lam⁻¹`. -/
noncomputable def euclideanInnerPoly {F : Type*} [Field F] (m : ℕ) [NeZero m] (lam : F)
    (a b : F[X]) : F :=
  euclideanInnerQuot m lam (toCQuot m lam a) (toCQuot m lam⁻¹ b)

/-- Pointwise evaluation of `euclideanInnerPoly`. -/
@[simp, grind =]
theorem euclideanInnerPoly_apply {F : Type*} [Field F] (m : ℕ) [NeZero m] (lam : F)
    (a b : F[X]) :
    euclideanInnerPoly m lam a b =
      euclideanInnerQuot m lam (toCQuot m lam a) (toCQuot m lam⁻¹ b) := by
  rfl

/-- Right non-degeneracy of `euclideanInnerQuot m lam`. -/
@[simp]
theorem forall_euclideanInnerQuot_eq_zero_iff_right {F : Type*} [Field F] (m : ℕ) [NeZero m]
    (lam : F) (b : CQuot F m lam⁻¹) :
    (∀ a : CQuot F m lam, euclideanInnerQuot m lam a b = 0) ↔ b = 0 := by
  refine ⟨fun h ↦ (constacyclicQuotEquivFun F m lam⁻¹).injective ?_, fun h a ↦ by simp [h]⟩
  ext i; have hi := h ((constacyclicQuotEquivFun F m lam).symm (Pi.single i 1))
  rw [euclideanInnerQuot_eq_dotProduct, LinearEquiv.apply_symm_apply] at hi
  simpa [dotProduct, Pi.single_apply] using hi

/-- Left non-degeneracy of `euclideanInnerQuot m lam`. -/
@[simp]
theorem forall_euclideanInnerQuot_eq_zero_iff_left {F : Type*} [Field F] (m : ℕ) [NeZero m]
    (lam : F) (a : CQuot F m lam) :
    (∀ b : CQuot F m lam⁻¹, euclideanInnerQuot m lam a b = 0) ↔ a = 0 := by
  refine ⟨fun h ↦ (constacyclicQuotEquivFun F m lam).injective ?_, fun h b ↦ by simp [h]⟩
  ext i; have hi := h ((constacyclicQuotEquivFun F m lam⁻¹).symm (Pi.single i 1))
  rw [euclideanInnerQuot_eq_dotProduct, LinearEquiv.apply_symm_apply] at hi
  simpa [dotProduct, Pi.single_apply] using hi

private lemma dotProduct_constacyclicShift_inv {F : Type*} [CommRing F] {m : ℕ}
    (c : Fˣ) (u v : Fin m → F) :
    constacyclicShift F m c u ⬝ᵥ constacyclicShift F m c⁻¹ v = u ⬝ᵥ v := by
  simp only [dotProduct, constacyclicShift_apply]
  have hterm : ∀ i : Fin m, (if (i : ℕ) = 0 then u ((cyclicShiftPerm m).symm i) * (c : F) else u
    ((cyclicShiftPerm m).symm i)) * (if (i : ℕ) = 0 then v ((cyclicShiftPerm m).symm i) * ((c⁻¹ :
    Fˣ) : F) else v ((cyclicShiftPerm m).symm i)) = u ((cyclicShiftPerm m).symm i) * v
    ((cyclicShiftPerm m).symm i) := by
    intro i; split_ifs
    · calc
        _ = (u _ * v _) * ((c : F) * ((c⁻¹ : Fˣ) : F)) := by ring
        _ = u _ * v _ := by rw [Units.mul_inv, mul_one]
    · rfl
  simp_rw [hterm]
  exact Equiv.sum_comp (cyclicShiftPerm m).symm (fun i ↦ u i * v i)

private lemma constacyclicQuotEquivFun_X_mul_of_ne_zero {F : Type*} [Field F] {m : ℕ} [NeZero m]
    {lam : F} (hlam : lam ≠ 0) (a : CQuot F m lam) :
    constacyclicQuotEquivFun F m lam (toCQuot m lam X * a) =
      constacyclicShift F m (Units.mk0 lam hlam) (constacyclicQuotEquivFun F m lam a) :=
  constacyclicQuotEquivFun_X_mul m (Units.mk0 lam hlam) a

private lemma euclideanInnerQuot_mul_X_pow_aux {F : Type*} [Field F] {m : ℕ} [NeZero m]
    {lam μ : F} (h : lam * μ = 1) (i : ℕ) (a : CQuot F m lam) (b : CQuot F m μ) :
    constacyclicQuotEquivFun F m lam (a * (toCQuot m lam X) ^ i) ⬝ᵥ
      constacyclicQuotEquivFun F m μ (b * (toCQuot m μ X) ^ i) =
      constacyclicQuotEquivFun F m lam a ⬝ᵥ constacyclicQuotEquivFun F m μ b := by
  have hlam : lam ≠ 0 := left_ne_zero_of_mul_eq_one h
  have hμ : μ ≠ 0 := right_ne_zero_of_mul_eq_one h
  induction i generalizing a b with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, ← mul_assoc, pow_succ, ← mul_assoc]
    have hstep : ∀ (x : CQuot F m lam) (y : CQuot F m μ),
        constacyclicQuotEquivFun F m lam (x * toCQuot m lam X) ⬝ᵥ
          constacyclicQuotEquivFun F m μ (y * toCQuot m μ X) =
          constacyclicQuotEquivFun F m lam x ⬝ᵥ constacyclicQuotEquivFun F m μ y := fun x y ↦ by
      rw [mul_comm x, mul_comm y, constacyclicQuotEquivFun_X_mul_of_ne_zero hlam,
        constacyclicQuotEquivFun_X_mul_of_ne_zero hμ]
      have hunit : Units.mk0 μ hμ = (Units.mk0 lam hlam)⁻¹ :=
        Units.ext (eq_inv_of_mul_eq_one_right h)
      rw [hunit, dotProduct_constacyclicShift_inv]
    rw [hstep, ih]

private lemma toConstacyclicQuot_polyCirc_X_pow_aux {F : Type*} [Field F] {m : ℕ}
    {lam μ : F} (h : lam * μ = 1) {i : ℕ} (hi : i ≤ m) :
    toCQuot m μ (polyCirc m lam (X ^ i)) * (toCQuot m μ X) ^ i = 1 := by
  rw [polyCirc_X_pow lam hi, ← map_pow, ← map_mul, mul_assoc, ← pow_add, Nat.sub_add_cancel hi,
    map_mul, map_pow, toConstacyclicQuot_X_pow, ← map_mul, ← map_mul C, h, map_one, map_one]

private lemma euclideanInnerQuot_mul_polyCirc_aux {F : Type*} [Field F] {m : ℕ} [NeZero m]
    {lam μ : F} (h : lam * μ = 1) {t : F[X]} (ht : t.natDegree ≤ m) (a : CQuot F m lam)
    (b : CQuot F m μ) :
    constacyclicQuotEquivFun F m lam (a * toCQuot m lam t) ⬝ᵥ constacyclicQuotEquivFun F m μ b =
      constacyclicQuotEquivFun F m lam a ⬝ᵥ
        constacyclicQuotEquivFun F m μ (b * toCQuot m μ (polyCirc m lam t)) := by
  refine induction_with_natDegree_le (fun p ↦ constacyclicQuotEquivFun F m lam (a * toCQuot m lam
    p) ⬝ᵥ constacyclicQuotEquivFun F m μ b = constacyclicQuotEquivFun F m lam a ⬝ᵥ
    constacyclicQuotEquivFun F m μ (b * toCQuot m μ (polyCirc m lam p))) m ?_ ?_ ?_ t ht
  · simp
  · intro i c _ him
    rw [polyCirc_C_mul, map_mul (toCQuot m lam), map_mul (toCQuot m μ), ← mul_assoc a, mul_comm a,
      mul_assoc (toCQuot m lam (C c)), toConstacyclicQuot_C_mul, map_smul, smul_dotProduct,
      ← mul_assoc b, mul_comm b (toCQuot m μ (C c)), mul_assoc, toConstacyclicQuot_C_mul, map_smul,
      dotProduct_smul]
    congr 1
    rw [← euclideanInnerQuot_mul_X_pow_aux h i a (b * toCQuot m μ (polyCirc m lam (X ^ i))),
      mul_assoc b, toConstacyclicQuot_polyCirc_X_pow_aux h him, mul_one, map_pow]
  · intro p q _ _ hp hq
    rw [polyCirc_add, map_add, map_add, mul_add, mul_add, map_add, map_add, add_dotProduct,
      dotProduct_add, hp, hq]

/-- Adjointness of multiplication by `t` and `polyCirc m lam t` for `euclideanInnerQuot`. -/
theorem euclideanInnerQuot_mul_polyCirc {F : Type*} [Field F] {m : ℕ} [NeZero m] {lam : F}
    (hlam : lam ≠ 0) {t : F[X]} (ht : t.natDegree ≤ m) (a : CQuot F m lam)
    (b : CQuot F m lam⁻¹) :
    euclideanInnerQuot m lam (a * toCQuot m lam t) b =
      euclideanInnerQuot m lam a (b * toCQuot m lam⁻¹ (polyCirc m lam t)) := by
  simpa only [euclideanInnerQuot_eq_dotProduct] using
    euclideanInnerQuot_mul_polyCirc_aux (mul_inv_cancel₀ hlam) ht a b

/-- Adjointness of multiplication by `t` and `polyCirc m lam t` for `euclideanInnerPoly`. -/
theorem euclideanInnerPoly_mul_polyCirc {F : Type*} [Field F] {m : ℕ} [NeZero m] {lam : F}
    (hlam : lam ≠ 0) {t : F[X]} (ht : t.natDegree ≤ m) (a b : F[X]) :
    euclideanInnerPoly m lam (a * t) b = euclideanInnerPoly m lam a (b * polyCirc m lam t) := by
  simp only [euclideanInnerPoly_apply, map_mul]; exact euclideanInnerQuot_mul_polyCirc hlam ht _ _

/-- Specialization of `euclideanInnerQuot_mul_polyCirc` to `t.natDegree ≤ m - 1`. -/
theorem euclideanInnerQuot_mul_polyCirc_of_le_sub_one {F : Type*} [Field F] {m : ℕ} [NeZero m]
    {lam : F} (hlam : lam ≠ 0) {t : F[X]} (ht : t.natDegree ≤ m - 1) (a : CQuot F m lam)
    (b : CQuot F m lam⁻¹) :
    euclideanInnerQuot m lam (a * toCQuot m lam t) b =
      euclideanInnerQuot m lam a (b * toCQuot m lam⁻¹ (polyCirc m lam t)) :=
  euclideanInnerQuot_mul_polyCirc hlam (ht.trans (Nat.sub_le m 1)) a b

/-- Symmetric adjointness moving `toConstacyclicQuot m lam⁻¹ t` from right to left. -/
theorem euclideanInnerQuot_mul_right {F : Type*} [Field F] {m : ℕ} [NeZero m] {lam : F}
    (hlam : lam ≠ 0) {t : F[X]} (ht : t.natDegree ≤ m) (a : CQuot F m lam)
    (b : CQuot F m lam⁻¹) :
    euclideanInnerQuot m lam a (b * toCQuot m lam⁻¹ t) =
      euclideanInnerQuot m lam (a * toCQuot m lam (polyCirc m lam⁻¹ t)) b := by
  rw [euclideanInnerQuot_eq_dotProduct, dotProduct_comm, euclideanInnerQuot_mul_polyCirc_aux
    (inv_mul_cancel₀ hlam) ht b a, dotProduct_comm, ← euclideanInnerQuot_eq_dotProduct]

/-- Componentwise Euclidean inner product on index-`l` tuples. -/
noncomputable def euclideanInnerQT {F : Type*} [Field F] (m l : ℕ) [NeZero m] (lam : F)
    (u : QTMod F m l lam) (v : QTMod F m l lam⁻¹) : F :=
  ∑ i : Fin l, euclideanInnerQuot m lam (u i) (v i)

/-- Evaluation of `euclideanInnerQT`. -/
@[simp, grind =]
theorem euclideanInnerQT_apply {F : Type*} [Field F] (m l : ℕ) [NeZero m] (lam : F)
    (u : QTMod F m l lam) (v : QTMod F m l lam⁻¹) :
    euclideanInnerQT m l lam u v = ∑ i : Fin l, euclideanInnerQuot m lam (u i) (v i) := by
  rfl

/-- Componentwise Euclidean inner product on index-`2` pairs. -/
noncomputable def euclideanInnerQT2 {F : Type*} [Field F] (m : ℕ) [NeZero m] (lam : F)
    (x : CQuot F m lam × CQuot F m lam) (y : CQuot F m lam⁻¹ × CQuot F m lam⁻¹) : F :=
  euclideanInnerQuot m lam x.1 y.1 + euclideanInnerQuot m lam x.2 y.2

/-- Evaluation of `euclideanInnerQT2`. -/
@[simp, grind =]
theorem euclideanInnerQT2_apply {F : Type*} [Field F] (m : ℕ) [NeZero m] (lam : F)
    (x : CQuot F m lam × CQuot F m lam) (y : CQuot F m lam⁻¹ × CQuot F m lam⁻¹) :
    euclideanInnerQT2 m lam x y =
      euclideanInnerQuot m lam x.1 y.1 + euclideanInnerQuot m lam x.2 y.2 := by
  rfl

/-- The Euclidean dual `C^{⊥_e}` of an index-`l` `lam`-quasi-twisted code `C`. -/
noncomputable def euclideanDualQT {F : Type*} [Field F] (m l : ℕ) [NeZero m] (lam : F)
    (C : QTCode F m l lam) : QTCode F m l lam⁻¹ where
  carrier := {d | ∀ c ∈ C, ∀ s : CQuot F m lam⁻¹, euclideanInnerQT m l lam c (s • d) = 0}
  zero_mem' _ _ _ := by simp [euclideanInnerQT]
  add_mem' {d₁ d₂} hd₁ hd₂ c hc s := by
    rw [← add_zero 0, ← congrArg₂ (· + ·) (hd₁ c hc s) (hd₂ c hc s)]
    simp only [euclideanInnerQT, smul_add, Pi.add_apply, euclideanInnerQuot_add_right,
      sum_add_distrib]
  smul_mem' r {d} hd c hc s := by rw [← mul_smul]; exact hd c hc (s * r)

/-- Membership in `euclideanDualQT m l lam C` when `lam ≠ 0`. -/
@[simp]
theorem mem_euclideanDualQT_iff {F : Type*} [Field F] {m l : ℕ} [NeZero m] {lam : F}
    (hlam : lam ≠ 0) {C : QTCode F m l lam} {d : QTMod F m l lam⁻¹} :
    d ∈ euclideanDualQT m l lam C ↔ ∀ c ∈ C, euclideanInnerQT m l lam c d = 0 := by
  change (∀ c ∈ C, ∀ s : CQuot F m lam⁻¹, euclideanInnerQT m l lam c (s • d) = 0) ↔ _
  refine ⟨fun hd c hc ↦ by simpa only [one_smul] using hd c hc 1, fun hd c hc s ↦ ?_⟩
  let t := reprPoly m lam⁻¹ s; have ht : t.natDegree ≤ m := (natDegree_reprPoly_lt m lam⁻¹ s).le
  have hs : s = toCQuot m lam⁻¹ t := (toConstacyclicQuot_reprPoly m lam⁻¹ s).symm
  have heq : euclideanInnerQT m l lam c (s • d) =
      euclideanInnerQT m l lam (toCQuot m lam (polyCirc m lam⁻¹ t) • c) d := by
    simp only [euclideanInnerQT_apply, Pi.smul_apply, smul_eq_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [hs, mul_comm (toCQuot m lam⁻¹ t), euclideanInnerQuot_mul_right hlam ht, mul_comm]
  rw [heq]; exact hd _ (C.smul_mem _ hc)

/-- The Euclidean dual `C^{⊥_e}` of an index-`2` `lam`-quasi-twisted code `C`. -/
noncomputable def euclideanDualQT2 {F : Type*} [Field F] (m : ℕ) [NeZero m] (lam : F)
    (C : QTCode2 F m lam) : QTCode2 F m lam⁻¹ where
  carrier := {d | ∀ c ∈ C, ∀ s : CQuot F m lam⁻¹, euclideanInnerQT2 m lam c (s • d) = 0}
  zero_mem' _ _ _ := by simp [euclideanInnerQT2]
  add_mem' {d₁ d₂} hd₁ hd₂ c hc s := by
    rw [← add_zero 0, ← congrArg₂ (· + ·) (hd₁ c hc s) (hd₂ c hc s)]
    simp [euclideanInnerQT2]; ring
  smul_mem' r {d} hd c hc s := by rw [← mul_smul]; exact hd c hc (s * r)

/-- Membership in `euclideanDualQT2 m lam C` when `lam ≠ 0`. -/
@[simp]
theorem mem_euclideanDualQT2_iff {F : Type*} [Field F] {m : ℕ} [NeZero m] {lam : F}
    (hlam : lam ≠ 0) {C : QTCode2 F m lam} {d : CQuot F m lam⁻¹ × CQuot F m lam⁻¹} :
    d ∈ euclideanDualQT2 m lam C ↔ ∀ c ∈ C, euclideanInnerQT2 m lam c d = 0 := by
  change (∀ c ∈ C, ∀ s : CQuot F m lam⁻¹, euclideanInnerQT2 m lam c (s • d) = 0) ↔ _
  refine ⟨fun hd c hc ↦ by simpa only [one_smul] using hd c hc 1, fun hd c hc s ↦ ?_⟩
  let t := reprPoly m lam⁻¹ s; have ht : t.natDegree ≤ m := (natDegree_reprPoly_lt m lam⁻¹ s).le
  have hs : s = toCQuot m lam⁻¹ t := (toConstacyclicQuot_reprPoly m lam⁻¹ s).symm
  have heq : euclideanInnerQT2 m lam c (s • d) =
      euclideanInnerQT2 m lam (toCQuot m lam (polyCirc m lam⁻¹ t) • c) d := by
    simp only [euclideanInnerQT2_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [hs, mul_comm (toCQuot m lam⁻¹ t) d.1, mul_comm (toCQuot m lam⁻¹ t) d.2,
      euclideanInnerQuot_mul_right hlam ht, euclideanInnerQuot_mul_right hlam ht, mul_comm c.1,
      mul_comm c.2]
  rw [heq]; exact hd _ (C.smul_mem _ hc)

/-- Compatibility of `euclideanInnerQT` with `quasiTwistedInterleavedEquiv` dot products. -/
theorem euclideanInnerQT_eq_dotProduct_interleaved {F : Type*} [Field F] (m l : ℕ) [NeZero m]
    [NeZero l] (lam : F) (u : QTMod F m l lam) (v : QTMod F m l lam⁻¹) :
    euclideanInnerQT m l lam u v =
      quasiTwistedInterleavedEquiv F m l lam u ⬝ᵥ quasiTwistedInterleavedEquiv F m l lam⁻¹ v := by
  rw [euclideanInnerQT_apply]
  have h1 : ∀ i : Fin l, euclideanInnerQuot m lam (u i) (v i) =
      ∑ j : Fin m, quasiTwistedModuleEquivFun F m l lam u i j *
        quasiTwistedModuleEquivFun F m l lam⁻¹ v i j := fun i ↦ by
    rw [quasiTwistedModuleEquivFun_apply, quasiTwistedModuleEquivFun_apply,
      euclideanInnerQuot_eq_dotProduct m lam (u i) (v i), dotProduct]
  simp_rw [h1]
  rw [← Fintype.sum_prod_type']
  let e : Fin l × Fin m ≃ Fin (m * l) :=
    { toFun := fun p ↦ ⟨p.2.1 * l + p.1.1, by nlinarith [p.1.2, p.2.2]⟩
      invFun := fun k ↦ (⟨k.1 % l, Nat.mod_lt _ (NeZero.pos l)⟩,
        ⟨k.1 / l, Nat.div_lt_of_lt_mul (by linarith [k.2])⟩)
      left_inv := fun ⟨i, j⟩ ↦ by
        ext
        · simp [Nat.add_mod, Nat.mul_mod_left, Nat.mod_eq_of_lt i.2]
        · simp [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (NeZero.pos l),
            Nat.div_eq_of_lt i.2]
      right_inv := fun k ↦ Fin.ext (by linarith [Nat.div_add_mod k.1 l]) }
  rw [dotProduct]
  refine Fintype.sum_equiv e _ _ fun ⟨i, j⟩ ↦ ?_
  simp [e, quasiTwistedInterleavedEquiv_apply, interleavedEquiv_apply, Nat.add_mod,
    Nat.mod_eq_of_lt i.2, Nat.add_comm, Nat.mul_comm,
    Nat.add_mul_div_left _ _ (NeZero.pos l), Nat.div_eq_of_lt i.2]

/-- Under `quasiTwistedInterleavedEquiv`, `euclideanDualQT` coincides with
`Submodule.euclideanDual`. -/
theorem map_interleaved_euclideanDualQT {F : Type*} [Field F] {m l : ℕ} [NeZero m] [NeZero l]
    {lam : F} (hlam : lam ≠ 0) (C : QTCode F m l lam) :
    ((euclideanDualQT m l lam C).restrictScalars F).map
        (quasiTwistedInterleavedEquiv F m l lam⁻¹).toLinearMap =
      Submodule.euclideanDual
        ((C.restrictScalars F).map (quasiTwistedInterleavedEquiv F m l lam).toLinearMap) := by
  let e := quasiTwistedInterleavedEquiv F m l lam
  let e' := quasiTwistedInterleavedEquiv F m l lam⁻¹
  ext w; rw [Submodule.mem_map, Submodule.mem_euclideanDual]; constructor
  · rintro ⟨d, hd, rfl⟩ z ⟨c, hc, rfl⟩
    change d ∈ euclideanDualQT m l lam C at hd; rw [mem_euclideanDualQT_iff hlam] at hd
    change e c ⬝ᵥ e' d = 0
    rw [← euclideanInnerQT_eq_dotProduct_interleaved]; exact hd c hc
  · intro hw; refine ⟨e'.symm w, ?_, e'.apply_symm_apply w⟩
    change e'.symm w ∈ euclideanDualQT m l lam C; rw [mem_euclideanDualQT_iff hlam]
    intro c hc; rw [euclideanInnerQT_eq_dotProduct_interleaved, e'.apply_symm_apply]
    exact hw (e c) ⟨c, hc, rfl⟩

/-- The Euclidean dual of an index-`l` `c`-quasi-twisted linear code on `Fin (m * l)` is
index-`l` `c⁻¹`-quasi-twisted. -/
theorem isQuasiTwistedCode_euclideanDual {F : Type*} [Field F] {m l : ℕ} [NeZero m] [NeZero l]
    {c : Fˣ} {W : LinearCode F (Fin (m * l))} (hW : IsQuasiTwistedCode c l W) :
    IsQuasiTwistedCode c⁻¹ l (Submodule.euclideanDual W) := by
  obtain ⟨C, rfl⟩ := (exists_quasiTwistedCode_interleaved_eq_iff m l c W).mpr hW
  rw [← exists_quasiTwistedCode_interleaved_eq_iff m l c⁻¹, Units.val_inv_eq_inv_val]
  exact ⟨euclideanDualQT m l (c : F) C, map_interleaved_euclideanDualQT c.ne_zero C⟩

/-- Dimension formula `finrank C + finrank (euclideanDualQT m l lam C) = l * m` (`lam ≠ 0`). -/
theorem finrank_add_finrank_euclideanDualQT {F : Type*} [Field F] {m l : ℕ} [NeZero m] {lam : F}
    (hlam : lam ≠ 0) (C : QTCode F m l lam) :
    Module.finrank F C + Module.finrank F (euclideanDualQT m l lam C) = l * m := by
  let e (μ : F) : QTMod F m l μ ≃ₗ[F] (Fin l × Fin m → F) :=
    (quasiTwistedModuleEquivFun F m l μ).trans (LinearEquiv.curry F F (Fin l) (Fin m)).symm
  have hdot : ∀ (u : QTMod F m l lam) (v : QTMod F m l lam⁻¹),
      euclideanInnerQT m l lam u v = e lam u ⬝ᵥ e lam⁻¹ v := fun u v ↦ by
    rw [euclideanInnerQT_apply]
    have hpt : ∀ i : Fin l, euclideanInnerQuot m lam (u i) (v i) =
        ∑ j : Fin m, quasiTwistedModuleEquivFun F m l lam u i j *
          quasiTwistedModuleEquivFun F m l lam⁻¹ v i j := fun i ↦ by
      rw [quasiTwistedModuleEquivFun_apply, quasiTwistedModuleEquivFun_apply,
        euclideanInnerQuot_eq_dotProduct m lam (u i) (v i), dotProduct]
    simp_rw [hpt]
    exact (Fintype.sum_prod_type' fun i j ↦ e lam u (i, j) * e lam⁻¹ v (i, j)).symm
  let C_fun : Submodule F (Fin l × Fin m → F) := (C.restrictScalars F).map (e lam).toLinearMap
  have hmap : ((euclideanDualQT m l lam C).restrictScalars F).map (e lam⁻¹).toLinearMap =
      Submodule.euclideanDual C_fun := by
    ext w; rw [Submodule.mem_map, Submodule.mem_euclideanDual]; constructor
    · rintro ⟨d, hd, rfl⟩ z ⟨c, hc, rfl⟩
      change d ∈ euclideanDualQT m l lam C at hd; rw [mem_euclideanDualQT_iff hlam] at hd
      change e lam c ⬝ᵥ e lam⁻¹ d = 0; rw [← hdot]; exact hd c hc
    · intro hw; refine ⟨(e lam⁻¹).symm w, ?_, (e lam⁻¹).apply_symm_apply w⟩
      change (e lam⁻¹).symm w ∈ euclideanDualQT m l lam C; rw [mem_euclideanDualQT_iff hlam]
      intro c hc; rw [hdot, (e lam⁻¹).apply_symm_apply]; exact hw (e lam c) ⟨c, hc, rfl⟩
  have hsum := Submodule.finrank_add_finrank_euclideanDual C_fun
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← hmap, LinearEquiv.finrank_map_eq,
    LinearEquiv.finrank_map_eq] at hsum
  exact hsum

/-- Dimension formula `finrank C + finrank (euclideanDualQT2 m lam C) = 2 * m` (`lam ≠ 0`). -/
theorem finrank_add_finrank_euclideanDualQT2 {F : Type*} [Field F] {m : ℕ} [NeZero m] {lam : F}
    (hlam : lam ≠ 0) (C : QTCode2 F m lam) :
    Module.finrank F C + Module.finrank F (euclideanDualQT2 m lam C) = 2 * m := by
  let e₁ := prodEquivFinTwo (CQuot F m lam); let e₂ := prodEquivFinTwo (CQuot F m lam⁻¹)
  have hinner : ∀ x y, euclideanInnerQT m 2 lam (e₁ x) (e₂ y) = euclideanInnerQT2 m lam x y := fun
    x y ↦ by rw [euclideanInnerQT_apply, Fin.sum_univ_two]; simp [e₁, e₂]
  let C₂ : QTCode F m 2 lam := C.map e₁.toLinearMap
  have hdual : (euclideanDualQT2 m lam C).map e₂.toLinearMap = euclideanDualQT m 2 lam C₂ := by
    ext v; rw [Submodule.mem_map, mem_euclideanDualQT_iff hlam]; constructor
    · rintro ⟨d, hd, rfl⟩ u ⟨c, hc, rfl⟩; rw [mem_euclideanDualQT2_iff hlam] at hd
      change euclideanInnerQT m 2 lam (e₁ c) (e₂ d) = 0; rw [hinner]; exact hd c hc
    · intro hv; refine ⟨e₂.symm v, ?_, e₂.apply_symm_apply v⟩
      rw [mem_euclideanDualQT2_iff hlam]; intro c hc
      rw [← hinner, e₂.apply_symm_apply]; exact hv (e₁ c) ⟨c, hc, rfl⟩
  have h1 : Module.finrank F C₂ = Module.finrank F C :=
    (e₁.restrictScalars F).finrank_map_eq (C.restrictScalars F)
  have h2 : Module.finrank F (euclideanDualQT m 2 lam C₂) =
      Module.finrank F (euclideanDualQT2 m lam C) := by
    change Module.finrank F ((euclideanDualQT m 2 lam C₂).restrictScalars F) =
      Module.finrank F ((euclideanDualQT2 m lam C).restrictScalars F)
    have hdual_F : ((euclideanDualQT2 m lam C).restrictScalars F).map (e₂.restrictScalars
      F).toLinearMap = (euclideanDualQT m 2 lam C₂).restrictScalars F := by
      ext v; exact Set.ext_iff.mp (congrArg SetLike.coe hdual) v
    rw [← hdual_F, LinearEquiv.finrank_map_eq]
  rw [← h1, ← h2, finrank_add_finrank_euclideanDualQT hlam C₂]

/-! #### Symplectic inner product and symplectic duals -/

/-- Symplectic inner product on index-`2` pairs `⟨(a, b), (a', b')⟩_s = ⟨a, b'⟩_e - ⟨b, a'⟩_e`. -/
noncomputable def symplecticInnerQT2 {F : Type*} [Field F] (m : ℕ) [NeZero m] (lam : F)
    (x : CQuot F m lam × CQuot F m lam) (y : CQuot F m lam⁻¹ × CQuot F m lam⁻¹) : F :=
  euclideanInnerQuot m lam x.1 y.2 - euclideanInnerQuot m lam x.2 y.1

/-- Evaluation of `symplecticInnerQT2`. -/
@[simp, grind =]
theorem symplecticInnerQT2_apply {F : Type*} [Field F] (m : ℕ) [NeZero m] (lam : F)
    (x : CQuot F m lam × CQuot F m lam) (y : CQuot F m lam⁻¹ × CQuot F m lam⁻¹) :
    symplecticInnerQT2 m lam x y =
      euclideanInnerQuot m lam x.1 y.2 - euclideanInnerQuot m lam x.2 y.1 := by
  rfl

/-- Relation between `symplecticInnerQT2` and `euclideanInnerQT2`. -/
theorem symplecticInnerQT2_eq_euclideanInnerQT2 {F : Type*} [Field F] (m : ℕ) [NeZero m] (lam : F)
    (x : CQuot F m lam × CQuot F m lam) (y : CQuot F m lam⁻¹ × CQuot F m lam⁻¹) :
    symplecticInnerQT2 m lam x y = euclideanInnerQT2 m lam x (y.2, -y.1) := by
  simp [symplecticInnerQT2, euclideanInnerQT2, sub_eq_add_neg]

/-- The symplectic inner product on index-`2r` tuples. -/
noncomputable def symplecticInnerQT {F : Type*} [Field F] (m r : ℕ) [NeZero m] (lam : F)
    (g : QTMod F m (2 * r) lam) (f : QTMod F m (2 * r) lam⁻¹) : F :=
  (∑ i : Fin r, euclideanInnerQuot m lam (g ⟨i.1, by omega⟩) (f ⟨r + i.1, by omega⟩)) -
    (∑ i : Fin r, euclideanInnerQuot m lam (g ⟨r + i.1, by omega⟩) (f ⟨i.1, by omega⟩))

/-- Evaluation of `symplecticInnerQT`. -/
@[simp, grind =]
theorem symplecticInnerQT_apply {F : Type*} [Field F] (m r : ℕ) [NeZero m] (lam : F)
    (g : QTMod F m (2 * r) lam) (f : QTMod F m (2 * r) lam⁻¹) :
    symplecticInnerQT m r lam g f =
      (∑ i : Fin r, euclideanInnerQuot m lam (g ⟨i.1, by omega⟩) (f ⟨r + i.1, by omega⟩)) -
        (∑ i : Fin r, euclideanInnerQuot m lam (g ⟨r + i.1, by omega⟩) (f ⟨i.1, by omega⟩)) := by
  rfl

/-- The symplectic dual `C^{⊥_s}` of an index-`2` `lam`-quasi-twisted code `C`. -/
noncomputable def symplecticDualQT2 {F : Type*} [Field F] (m : ℕ) [NeZero m] (lam : F)
    (C : QTCode2 F m lam) : QTCode2 F m lam⁻¹ where
  carrier := {d | ∀ c ∈ C, ∀ s : CQuot F m lam⁻¹, symplecticInnerQT2 m lam c (s • d) = 0}
  zero_mem' _ _ _ := by simp [symplecticInnerQT2]
  add_mem' {d₁ d₂} hd₁ hd₂ c hc s := by
    rw [← add_zero 0, ← congrArg₂ (· + ·) (hd₁ c hc s) (hd₂ c hc s)]
    simp [symplecticInnerQT2]; ring
  smul_mem' r {d} hd c hc s := by rw [← mul_smul]; exact hd c hc (s * r)

/-- Relation between `symplecticDualQT2` and `euclideanDualQT2`. -/
@[simp, grind =]
theorem mem_symplecticDualQT2_iff_mem_euclideanDualQT2 {F : Type*} [Field F] {m : ℕ} [NeZero m]
    {lam : F} {C : QTCode2 F m lam} {a' b' : CQuot F m lam⁻¹} :
    (a', b') ∈ symplecticDualQT2 m lam C ↔ (b', -a') ∈ euclideanDualQT2 m lam C := by
  change (∀ c ∈ C, ∀ s : CQuot F m lam⁻¹, symplecticInnerQT2 m lam c (s • (a', b')) = 0) ↔
    (∀ c ∈ C, ∀ s : CQuot F m lam⁻¹, euclideanInnerQT2 m lam c (s • (b', -a')) = 0)
  refine forall₂_congr fun c _ ↦ forall_congr' fun s ↦ ?_
  rw [symplecticInnerQT2_eq_euclideanInnerQT2]; simp

/-- Membership in `symplecticDualQT2 m lam C` when `lam ≠ 0`. -/
@[simp]
theorem mem_symplecticDualQT2_iff {F : Type*} [Field F] {m : ℕ} [NeZero m] {lam : F}
    (hlam : lam ≠ 0) {C : QTCode2 F m lam} {d : CQuot F m lam⁻¹ × CQuot F m lam⁻¹} :
    d ∈ symplecticDualQT2 m lam C ↔ ∀ c ∈ C, symplecticInnerQT2 m lam c d = 0 := by
  rcases d with ⟨a', b'⟩
  rw [mem_symplecticDualQT2_iff_mem_euclideanDualQT2, mem_euclideanDualQT2_iff hlam]
  refine forall₂_congr fun c _ ↦ ?_
  rw [symplecticInnerQT2_eq_euclideanInnerQT2]

/-- The symplectic dual `C^{⊥_s}` of an index-`2r` `lam`-quasi-twisted code `C`. -/
noncomputable def symplecticDualQT {F : Type*} [Field F] (m r : ℕ) [NeZero m] (lam : F)
    (C : QTCode F m (2 * r) lam) : QTCode F m (2 * r) lam⁻¹ where
  carrier := {d | ∀ c ∈ C, ∀ s : CQuot F m lam⁻¹, symplecticInnerQT m r lam c (s • d) = 0}
  zero_mem' _ _ _ := by simp [symplecticInnerQT]
  add_mem' {d₁ d₂} hd₁ hd₂ c hc s := by
    rw [← add_zero 0, ← congrArg₂ (· + ·) (hd₁ c hc s) (hd₂ c hc s)]
    simp only [symplecticInnerQT, smul_add, Pi.add_apply, euclideanInnerQuot_add_right,
      sum_add_distrib]
    ring
  smul_mem' u {d} hd c hc s := by rw [← mul_smul]; exact hd c hc (s * u)

private noncomputable def symplecticRot {F : Type*} [Field F] (m r : ℕ) (mu : F) :
    QTMod F m (2 * r) mu ≃ₗ[CQuot F m mu] QTMod F m (2 * r) mu where
  toFun f k := if hk : k.1 < r then f ⟨r + k.1, by omega⟩ else -f ⟨k.1 - r, by omega⟩
  invFun f k := if hk : k.1 < r then -f ⟨r + k.1, by omega⟩ else f ⟨k.1 - r, by omega⟩
  map_add' f g := by ext k; by_cases hk : k.1 < r <;> simp [hk, add_comm]
  map_smul' c f := by ext k; by_cases hk : k.1 < r <;> simp [hk]
  left_inv f := by
    ext k; dsimp only; by_cases hk : k.1 < r
    · have h1 : ¬ (r + k.1 < r) := by omega
      simp only [hk, ↓reduceDIte, h1, neg_neg]
      exact congrArg f (Fin.ext (Nat.add_sub_cancel_left r k.1))
    · have h1 : k.1 - r < r := by omega
      simp only [hk, ↓reduceDIte, h1]
      exact congrArg f (Fin.ext (Nat.add_sub_cancel' (not_lt.mp hk)))
  right_inv f := by
    ext k; dsimp only; by_cases hk : k.1 < r
    · have h1 : ¬ (r + k.1 < r) := by omega
      simp only [hk, ↓reduceDIte, h1]
      exact congrArg f (Fin.ext (Nat.add_sub_cancel_left r k.1))
    · have h1 : k.1 - r < r := by omega
      simp only [hk, ↓reduceDIte, h1, neg_neg]
      exact congrArg f (Fin.ext (Nat.add_sub_cancel' (not_lt.mp hk)))

private lemma symplecticRot_apply {F : Type*} [Field F] (m r : ℕ) (mu : F)
    (f : QTMod F m (2 * r) mu) (k : Fin (2 * r)) :
    symplecticRot m r mu f k =
      if hk : k.1 < r then f ⟨r + k.1, by omega⟩ else -f ⟨k.1 - r, by omega⟩ :=
  rfl

private lemma symplecticInnerQT_eq_euclideanInnerQT_rot {F : Type*} [Field F] (m r : ℕ)
    [NeZero m] (lam : F) (g : QTMod F m (2 * r) lam) (f : QTMod F m (2 * r) lam⁻¹) :
    symplecticInnerQT m r lam g f =
      euclideanInnerQT m (2 * r) lam g (symplecticRot m r lam⁻¹ f) := by
  rw [symplecticInnerQT_apply, euclideanInnerQT_apply]
  have hsum : (∑ k : Fin (2 * r), euclideanInnerQuot m lam (g k) (symplecticRot m r lam⁻¹ f k)) =
      ∑ k : Fin (r + r), euclideanInnerQuot m lam (g ⟨k.1, by omega⟩)
        (symplecticRot m r lam⁻¹ f ⟨k.1, by omega⟩) :=
    Fintype.sum_equiv (finCongr (two_mul r)) _ _ fun _ ↦ rfl
  rw [hsum, Fin.sum_univ_add, sub_eq_add_neg]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [symplecticRot_apply, Fin.val_castAdd, Fin.isLt, ↓reduceDIte]
  · rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : ¬ (r + i.1 < r) := by omega
    simp only [symplecticRot_apply, Fin.val_natAdd, hi, ↓reduceDIte, Nat.add_sub_cancel_left,
      euclideanInnerQuot_neg_right]

/-- Membership in `symplecticDualQT m r lam C` when `lam ≠ 0`. -/
@[simp]
theorem mem_symplecticDualQT_iff {F : Type*} [Field F] {m r : ℕ} [NeZero m] {lam : F}
    (hlam : lam ≠ 0) {C : QTCode F m (2 * r) lam} {d : QTMod F m (2 * r) lam⁻¹} :
    d ∈ symplecticDualQT m r lam C ↔ ∀ c ∈ C, symplecticInnerQT m r lam c d = 0 := by
  change (∀ c ∈ C, ∀ s : CQuot F m lam⁻¹, symplecticInnerQT m r lam c (s • d) = 0) ↔ _
  simp_rw [symplecticInnerQT_eq_euclideanInnerQT_rot, map_smul]
  exact mem_euclideanDualQT_iff hlam (C := C) (d := symplecticRot m r lam⁻¹ d)

/-- Dimension formula `finrank C + finrank (symplecticDualQT2 m lam C) = 2 * m` (`lam ≠ 0`). -/
theorem finrank_add_finrank_symplecticDualQT2 {F : Type*} [Field F] {m : ℕ} [NeZero m] {lam : F}
    (hlam : lam ≠ 0) (C : QTCode2 F m lam) :
    Module.finrank F C + Module.finrank F (symplecticDualQT2 m lam C) = 2 * m := by
  let R' := CQuot F m lam⁻¹
  let rot : (R' × R') ≃ₗ[F] (R' × R') :=
    { toFun := fun y ↦ (y.2, -y.1), invFun := fun y ↦ (-y.2, y.1)
      map_add' := fun y₁ y₂ ↦ by ext <;> simp [add_comm]
      map_smul' := fun c y ↦ by ext <;> simp
      left_inv := fun y ↦ by ext <;> simp, right_inv := fun y ↦ by ext <;> simp }
  have hmap : ((symplecticDualQT2 m lam C).restrictScalars F).map rot.toLinearMap =
      (euclideanDualQT2 m lam C).restrictScalars F := by
    ext ⟨u, v⟩; rw [Submodule.mem_map]; constructor
    · rintro ⟨⟨a', b'⟩, hd, hEq⟩; change (b', -a') = (u, v) at hEq
      rcases Prod.mk.injEq _ _ _ _ |>.mp hEq with ⟨rfl, rfl⟩
      exact (mem_symplecticDualQT2_iff_mem_euclideanDualQT2 (C := C)).mp hd
    · intro hduv; refine ⟨(-v, u), ?_, by ext <;> simp [rot]⟩
      change (-v, u) ∈ symplecticDualQT2 m lam C
      rw [mem_symplecticDualQT2_iff_mem_euclideanDualQT2, neg_neg]; exact hduv
  have hfin : Module.finrank F (symplecticDualQT2 m lam C) =
      Module.finrank F (euclideanDualQT2 m lam C) := by
    change Module.finrank F ((symplecticDualQT2 m lam C).restrictScalars F) =
      Module.finrank F ((euclideanDualQT2 m lam C).restrictScalars F)
    rw [← hmap, LinearEquiv.finrank_map_eq]
  rw [hfin, finrank_add_finrank_euclideanDualQT2 hlam C]

/-- Dimension formula `finrank C + finrank (symplecticDualQT m r lam C) = (2 * r) * m`
(`lam ≠ 0`). -/
theorem finrank_add_finrank_symplecticDualQT {F : Type*} [Field F] {m r : ℕ} [NeZero m] {lam : F}
    (hlam : lam ≠ 0) (C : QTCode F m (2 * r) lam) :
    Module.finrank F C + Module.finrank F (symplecticDualQT m r lam C) = 2 * r * m := by
  let rot := symplecticRot m r lam⁻¹
  have hmap : ((symplecticDualQT m r lam C).restrictScalars F).map
      (rot.restrictScalars F).toLinearMap =
      (euclideanDualQT m (2 * r) lam C).restrictScalars F := by
    ext v; rw [Submodule.mem_map]; constructor
    · rintro ⟨d, hd, rfl⟩
      change rot d ∈ euclideanDualQT m (2 * r) lam C
      rw [mem_euclideanDualQT_iff hlam]; intro c hc
      rw [← symplecticInnerQT_eq_euclideanInnerQT_rot]
      exact (mem_symplecticDualQT_iff hlam).mp hd c hc
    · intro hv; refine ⟨rot.symm v, ?_, rot.apply_symm_apply v⟩
      change rot.symm v ∈ symplecticDualQT m r lam C
      rw [mem_symplecticDualQT_iff hlam]; intro c hc
      rw [symplecticInnerQT_eq_euclideanInnerQT_rot, rot.apply_symm_apply]
      exact (mem_euclideanDualQT_iff hlam).mp hv c hc
  have hfin : Module.finrank F (symplecticDualQT m r lam C) =
      Module.finrank F (euclideanDualQT m (2 * r) lam C) := by
    change Module.finrank F ((symplecticDualQT m r lam C).restrictScalars F) =
      Module.finrank F ((euclideanDualQT m (2 * r) lam C).restrictScalars F)
    rw [← hmap, LinearEquiv.finrank_map_eq]
  rw [hfin, finrank_add_finrank_euclideanDualQT hlam C]

/-! #### Phase-space bridges to `TauCeti.symplecticForm` / `TauCeti.symplecticDual` and closure -/

/-- `F`-linear isomorphism mapping `CQuot F m lam × CQuot F m lam` onto phase space
`(Fin m → F) × (Fin m → F)` via `constacyclicQuotEquivFun`. -/
noncomputable def qt2PhaseEquiv (F : Type*) [CommRing F] (m : ℕ) [NeZero m] (lam : F) :
    (CQuot F m lam × CQuot F m lam) ≃ₗ[F] (Fin m → F) × (Fin m → F) where
  toFun x := (constacyclicQuotEquivFun F m lam x.1, constacyclicQuotEquivFun F m lam x.2)
  invFun u :=
    ((constacyclicQuotEquivFun F m lam).symm u.1, (constacyclicQuotEquivFun F m lam).symm u.2)
  map_add' _ _ := Prod.ext (map_add _ _ _) (map_add _ _ _)
  map_smul' _ _ := Prod.ext (map_smul _ _ _) (map_smul _ _ _)
  left_inv _ := Prod.ext (LinearEquiv.symm_apply_apply _ _) (LinearEquiv.symm_apply_apply _ _)
  right_inv _ := Prod.ext (LinearEquiv.apply_symm_apply _ _) (LinearEquiv.apply_symm_apply _ _)

/-- Evaluation of `qt2PhaseEquiv`. -/
@[simp, grind =]
theorem qt2PhaseEquiv_apply {F : Type*} [CommRing F] (m : ℕ) [NeZero m] (lam : F)
    (x : CQuot F m lam × CQuot F m lam) :
    qt2PhaseEquiv F m lam x =
      (constacyclicQuotEquivFun F m lam x.1, constacyclicQuotEquivFun F m lam x.2) := by
  rfl

/-- Evaluation of `(qt2PhaseEquiv F m lam).symm`. -/
@[simp, grind =]
theorem qt2PhaseEquiv_symm_apply {F : Type*} [CommRing F] (m : ℕ) [NeZero m] (lam : F)
    (u : (Fin m → F) × (Fin m → F)) :
    (qt2PhaseEquiv F m lam).symm u =
      ((constacyclicQuotEquivFun F m lam).symm u.1,
        (constacyclicQuotEquivFun F m lam).symm u.2) := by
  rfl

/-- `symplecticInnerQT2 m lam x y` equals `TauCeti.symplecticForm` on `qt2PhaseEquiv` images. -/
theorem symplecticInnerQT2_eq_symplecticForm {F : Type*} [Field F] (m : ℕ) [NeZero m] (lam : F)
    (x : CQuot F m lam × CQuot F m lam) (y : CQuot F m lam⁻¹ × CQuot F m lam⁻¹) :
    symplecticInnerQT2 m lam x y =
      TauCeti.symplecticForm (qt2PhaseEquiv F m lam x) (qt2PhaseEquiv F m lam⁻¹ y) := by
  simp only [symplecticInnerQT2_apply, euclideanInnerQuot_eq_dotProduct,
    TauCeti.symplecticForm_apply, qt2PhaseEquiv_apply]

/-- Under `qt2PhaseEquiv`, `symplecticDualQT2` coincides with `TauCeti.symplecticDual`. -/
theorem map_symplecticDualQT2_eq_symplecticDual {F : Type*} [Field F] {m : ℕ} [NeZero m]
    {lam : F} (hlam : lam ≠ 0) (C : QTCode2 F m lam) :
    ((symplecticDualQT2 m lam C).restrictScalars F).map
        (qt2PhaseEquiv F m lam⁻¹).toLinearMap =
      TauCeti.symplecticDual ((C.restrictScalars F).map (qt2PhaseEquiv F m lam).toLinearMap) := by
  let e := qt2PhaseEquiv F m lam
  let e' := qt2PhaseEquiv F m lam⁻¹
  ext w; rw [Submodule.mem_map, TauCeti.mem_symplecticDual]; constructor
  · rintro ⟨d, hd, rfl⟩ u ⟨c, hc, rfl⟩
    change d ∈ symplecticDualQT2 m lam C at hd; rw [mem_symplecticDualQT2_iff hlam] at hd
    change TauCeti.symplecticForm (e c) (e' d) = 0
    rw [← symplecticInnerQT2_eq_symplecticForm]; exact hd c hc
  · intro hw; refine ⟨e'.symm w, ?_, e'.apply_symm_apply w⟩
    change e'.symm w ∈ symplecticDualQT2 m lam C; rw [mem_symplecticDualQT2_iff hlam]
    intro c hc; rw [symplecticInnerQT2_eq_symplecticForm, e'.apply_symm_apply]
    exact hw (e c) ⟨c, hc, rfl⟩

/-- `F`-linear isomorphism mapping `QTMod F m (2 * r) lam` onto phase space
`(Fin r × Fin m → F) × (Fin r × Fin m → F)`. -/
noncomputable def qtPhaseEquiv (F : Type*) [CommRing F] (m r : ℕ) [NeZero m] (lam : F) :
    QTMod F m (2 * r) lam ≃ₗ[F] (Fin r × Fin m → F) × (Fin r × Fin m → F) where
  toFun g :=
    (fun p ↦ constacyclicQuotEquivFun F m lam (g ⟨p.1.1, by omega⟩) p.2,
     fun p ↦ constacyclicQuotEquivFun F m lam (g ⟨r + p.1.1, by omega⟩) p.2)
  invFun u k :=
    if hk : k.1 < r then
      (constacyclicQuotEquivFun F m lam).symm (fun j ↦ u.1 (⟨k.1, hk⟩, j))
    else
      (constacyclicQuotEquivFun F m lam).symm (fun j ↦ u.2 (⟨k.1 - r, by omega⟩, j))
  map_add' _ _ := Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)
  map_smul' _ _ := Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)
  left_inv g := by
    ext k; dsimp only; by_cases hk : k.1 < r
    · simp only [hk, ↓reduceDIte]
      change (constacyclicQuotEquivFun F m lam).symm
        (constacyclicQuotEquivFun F m lam (g ⟨k.1, by omega⟩)) = g k
      rw [LinearEquiv.symm_apply_apply]
    · simp only [hk, ↓reduceDIte]
      change (constacyclicQuotEquivFun F m lam).symm
        (constacyclicQuotEquivFun F m lam (g ⟨r + (k.1 - r), by omega⟩)) = g k
      rw [LinearEquiv.symm_apply_apply]
      exact congrArg g (Fin.ext (Nat.add_sub_cancel' (not_lt.mp hk)))
  right_inv u := by
    ext p
    · dsimp only
      have hp : p.1.1 < r := p.1.2
      simp only [hp, ↓reduceDIte]
      change constacyclicQuotEquivFun F m lam
        ((constacyclicQuotEquivFun F m lam).symm (fun j ↦ u.1 (p.1, j))) p.2 = u.1 p
      rw [LinearEquiv.apply_symm_apply]
    · dsimp only
      have hp : ¬ (r + p.1.1 < r) := by omega
      simp only [hp, ↓reduceDIte]
      change constacyclicQuotEquivFun F m lam
        ((constacyclicQuotEquivFun F m lam).symm
          (fun j ↦ u.2 (⟨r + p.1.1 - r, by omega⟩, j))) p.2 = u.2 p
      rw [LinearEquiv.apply_symm_apply]
      exact congrArg (fun i : Fin r ↦ u.2 (i, p.2))
        (Fin.ext (Nat.add_sub_cancel_left r p.1.1))

/-- Evaluation of `qtPhaseEquiv`. -/
@[simp, grind =]
theorem qtPhaseEquiv_apply {F : Type*} [CommRing F] (m r : ℕ) [NeZero m] (lam : F)
    (g : QTMod F m (2 * r) lam) :
    qtPhaseEquiv F m r lam g =
      (fun p ↦ constacyclicQuotEquivFun F m lam (g ⟨p.1.1, by omega⟩) p.2,
       fun p ↦ constacyclicQuotEquivFun F m lam (g ⟨r + p.1.1, by omega⟩) p.2) := by
  rfl

/-- `symplecticInnerQT m r lam g f` equals `TauCeti.symplecticForm` on `qtPhaseEquiv` images. -/
theorem symplecticInnerQT_eq_symplecticForm {F : Type*} [Field F] (m r : ℕ) [NeZero m] (lam : F)
    (g : QTMod F m (2 * r) lam) (f : QTMod F m (2 * r) lam⁻¹) :
    symplecticInnerQT m r lam g f =
      TauCeti.symplecticForm (qtPhaseEquiv F m r lam g) (qtPhaseEquiv F m r lam⁻¹ f) := by
  rw [symplecticInnerQT_apply, TauCeti.symplecticForm_apply, dotProduct, dotProduct,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  congr 1
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [euclideanInnerQuot_eq_dotProduct, dotProduct]; rfl
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [euclideanInnerQuot_eq_dotProduct, dotProduct]; rfl

/-- Under `qtPhaseEquiv`, `symplecticDualQT` coincides with `TauCeti.symplecticDual`. -/
theorem map_symplecticDualQT_eq_symplecticDual {F : Type*} [Field F] {m r : ℕ} [NeZero m]
    {lam : F} (hlam : lam ≠ 0) (C : QTCode F m (2 * r) lam) :
    ((symplecticDualQT m r lam C).restrictScalars F).map
        (qtPhaseEquiv F m r lam⁻¹).toLinearMap =
      TauCeti.symplecticDual ((C.restrictScalars F).map (qtPhaseEquiv F m r lam).toLinearMap) := by
  let e := qtPhaseEquiv F m r lam
  let e' := qtPhaseEquiv F m r lam⁻¹
  ext w; rw [Submodule.mem_map, TauCeti.mem_symplecticDual]; constructor
  · rintro ⟨d, hd, rfl⟩ u ⟨c, hc, rfl⟩
    change d ∈ symplecticDualQT m r lam C at hd; rw [mem_symplecticDualQT_iff hlam] at hd
    change TauCeti.symplecticForm (e c) (e' d) = 0
    rw [← symplecticInnerQT_eq_symplecticForm]; exact hd c hc
  · intro hw; refine ⟨e'.symm w, ?_, e'.apply_symm_apply w⟩
    change e'.symm w ∈ symplecticDualQT m r lam C; rw [mem_symplecticDualQT_iff hlam]
    intro c hc; rw [symplecticInnerQT_eq_symplecticForm, e'.apply_symm_apply]
    exact hw (e c) ⟨c, hc, rfl⟩

/-- The interleaved length-`2m` image of `symplecticDualQT2 m (c : F) C` is an index-`2`
`c⁻¹`-quasi-twisted linear code on `Fin (m * 2)`. -/
theorem isQuasiTwistedCode_symplecticDualQT2 {F : Type*} [Field F] {m : ℕ} [NeZero m] (c : Fˣ)
    (C : QTCode2 F m (c : F)) :
    IsQuasiTwistedCode c⁻¹ 2
      ((((symplecticDualQT2 m (c : F) C).map
        (prodEquivFinTwo (CQuot F m (c : F)⁻¹)).toLinearMap).restrictScalars F).map
        (quasiTwistedInterleavedEquiv F m 2 (c : F)⁻¹).toLinearMap) := by
  rw [← exists_quasiTwistedCode_interleaved_eq_iff m 2 c⁻¹, Units.val_inv_eq_inv_val]
  exact ⟨(symplecticDualQT2 m (c : F) C).map (prodEquivFinTwo (CQuot F m (c : F)⁻¹)).toLinearMap,
    rfl⟩

/-- The interleaved length-`2rm` image of `symplecticDualQT m r (c : F) C` (`r ≠ 0`) is an
index-`2r` `c⁻¹`-quasi-twisted linear code on `Fin (m * (2 * r))`. -/
theorem isQuasiTwistedCode_symplecticDualQT {F : Type*} [Field F] {m r : ℕ} [NeZero m]
    [NeZero r] (c : Fˣ) (C : QTCode F m (2 * r) (c : F)) :
    IsQuasiTwistedCode c⁻¹ (2 * r)
      (((symplecticDualQT m r (c : F) C).restrictScalars F).map
        (quasiTwistedInterleavedEquiv F m (2 * r) (c : F)⁻¹).toLinearMap) := by
  have : NeZero (2 * r) := ⟨mul_ne_zero two_ne_zero (NeZero.ne r)⟩
  rw [← exists_quasiTwistedCode_interleaved_eq_iff m (2 * r) c⁻¹, Units.val_inv_eq_inv_val]
  exact ⟨symplecticDualQT m r (c : F) C, rfl⟩

/-- If a phase-space submodule `S ≤ (Fin m → F) × (Fin m → F)` is closed under blockwise
`constacyclicShift F m c`, then `TauCeti.symplecticDual S` is closed under blockwise
`constacyclicShift F m c⁻¹`. -/
theorem isQuasiTwistedPhase_symplecticDual {F : Type*} [Field F] {m : ℕ} (c : Fˣ)
    {S : Submodule F ((Fin m → F) × (Fin m → F))}
    (hS : ∀ u ∈ S, (constacyclicShift F m c u.1, constacyclicShift F m c u.2) ∈ S) :
    ∀ v ∈ TauCeti.symplecticDual S,
      (constacyclicShift F m c⁻¹ v.1, constacyclicShift F m c⁻¹ v.2) ∈
        TauCeti.symplecticDual S := by
  let T : ((Fin m → F) × (Fin m → F)) ≃ₗ[F] ((Fin m → F) × (Fin m → F)) :=
    { toFun := fun u ↦ (constacyclicShift F m c u.1, constacyclicShift F m c u.2)
      invFun := fun u ↦
        ((constacyclicShiftEquiv F m c).symm u.1, (constacyclicShiftEquiv F m c).symm u.2)
      map_add' := fun u₁ u₂ ↦ Prod.ext (map_add _ _ _) (map_add _ _ _)
      map_smul' := fun r u ↦ Prod.ext (map_smul _ _ _) (map_smul _ _ _)
      left_inv := fun u ↦ Prod.ext ((constacyclicShiftEquiv F m c).symm_apply_apply u.1)
        ((constacyclicShiftEquiv F m c).symm_apply_apply u.2)
      right_inv := fun u ↦ Prod.ext ((constacyclicShiftEquiv F m c).apply_symm_apply u.1)
        ((constacyclicShiftEquiv F m c).apply_symm_apply u.2) }
  have hmap_le : S.map T.toLinearMap ≤ S := by
    rintro _ ⟨u, hu, rfl⟩
    exact hS u hu
  have hmap_eq : S.map T.toLinearMap = S :=
    Submodule.eq_of_le_of_finrank_eq hmap_le (LinearEquiv.finrank_map_eq T S)
  intro v hv
  rw [TauCeti.mem_symplecticDual] at hv ⊢
  intro u hu
  rw [← hmap_eq, Submodule.mem_map] at hu
  obtain ⟨u', hu', rfl⟩ := hu
  change TauCeti.symplecticForm (constacyclicShift F m c u'.1, constacyclicShift F m c u'.2)
      (constacyclicShift F m c⁻¹ v.1, constacyclicShift F m c⁻¹ v.2) = 0
  rw [TauCeti.symplecticForm_apply, dotProduct_constacyclicShift_inv,
    dotProduct_constacyclicShift_inv, ← TauCeti.symplecticForm_apply]
  exact hv u' hu'

end Papers.arxiv_2603_06309
