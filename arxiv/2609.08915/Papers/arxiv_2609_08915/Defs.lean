module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Enkai Zhang, "Sharp order-preserving integer models for short additive equalities",
arXiv:2609.08915, https://arxiv.org/abs/2609.08915. Original paper copyright (c) 2026 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Additive.FreimanHom
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Short Additive Models: Foundational Definitions

Balanced vectors, mass, real/integer pairings, `q`-zero profiles, order-preserving `q`-equivalence
and `q`-models, characterization via Mathlib's `IsAddFreimanIso`, alphabet diameter, primitivity,
and extremal model invariants `M_q(T)`, `H_m(q)` from Section 2 (`M-sec:prelim`) of Enkai Zhang,
*Sharp order-preserving integer models for short additive equalities* (`arXiv:2609.08915`).

## Main declarations

- `IsBalanced`, `balancedMass`, `dotReal`, `dotInt`, `zeroProfile`.
- `IsOrderEquiv`, `IsOrderModel`, `orderMap`, `isAddFreimanIso_iff_forall_le`,
  `isOrderModel_iff_isAddFreimanIso`, `isOrderModel_iff_isAddFreimanIso_orderMap`.
- `alphabetDiam`, `IsPrimitiveAlphabet`, `minModelDiam`, `universalModelDiam`,
  `HasNoShortRel`, `HasNoShortRelInt`.

## Source correspondence

- `M-sec:prelim`, `M-def:model`: `IsBalanced`, `balancedMass`, `dotReal`, `dotInt`, `zeroProfile`,
  `IsOrderEquiv`, `IsOrderModel`, `alphabetDiam`, `IsPrimitiveAlphabet`, `minModelDiam`,
  `universalModelDiam`, `HasNoShortRel`, `HasNoShortRelInt`.
- `M-rem:freiman`: `isAddFreimanIso_iff_forall_le`, `isOrderModel_iff_isAddFreimanIso`,
  `isOrderModel_iff_isAddFreimanIso_orderMap`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_08915

section BalancedAndMass

/-- A vector `δ : Fin m → ℤ` is balanced if the sum of its coordinates is zero. -/
def IsBalanced {m : ℕ} (δ : Fin m → ℤ) : Prop := ∑ i, δ i = 0
/-- Definitional unfolding of `IsBalanced`. -/
theorem isBalanced_def {m : ℕ} (δ : Fin m → ℤ) : IsBalanced δ = (∑ i, δ i = 0) := rfl
@[simp, grind =] theorem isBalanced_iff {m : ℕ} (δ : Fin m → ℤ) :
    IsBalanced δ ↔ ∑ i, δ i = 0 := Iff.rfl
/-- The zero vector is balanced. -/
theorem IsBalanced.zero {m : ℕ} : IsBalanced (0 : Fin m → ℤ) := by simp
/-- The negation of a balanced vector is balanced. -/
theorem IsBalanced.neg {m : ℕ} {δ : Fin m → ℤ} (h : IsBalanced δ) : IsBalanced (-δ) := by
  simp only [isBalanced_iff, Pi.neg_apply, Finset.sum_neg_distrib, neg_eq_zero]
  exact (isBalanced_iff δ).mp h
/-- The sum of two balanced vectors is balanced. -/
theorem IsBalanced.add {m : ℕ} {δ₁ δ₂ : Fin m → ℤ} (h₁ : IsBalanced δ₁) (h₂ : IsBalanced δ₂) :
    IsBalanced (δ₁ + δ₂) := by
  simp only [isBalanced_iff, Pi.add_apply, Finset.sum_add_distrib]
  rw [(isBalanced_iff δ₁).mp h₁, (isBalanced_iff δ₂).mp h₂, add_zero]
/-- The difference of two balanced vectors is balanced. -/
theorem IsBalanced.sub {m : ℕ} {δ₁ δ₂ : Fin m → ℤ} (h₁ : IsBalanced δ₁) (h₂ : IsBalanced δ₂) :
    IsBalanced (δ₁ - δ₂) := by simpa [sub_eq_add_neg] using h₁.add h₂.neg
/-- An integer scalar multiple of a balanced vector is balanced. -/
theorem IsBalanced.smul {m : ℕ} (c : ℤ) {δ : Fin m → ℤ} (h : IsBalanced δ) :
    IsBalanced (c • δ) := by
  simp only [isBalanced_iff, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [(isBalanced_iff δ).mp h, mul_zero]

/-- The mass of `δ : Fin m → ℤ`, defined as `∑ i, (δ i).toNat`. -/
def balancedMass {m : ℕ} (δ : Fin m → ℤ) : ℕ := ∑ i, (δ i).toNat
/-- Definitional unfolding of `balancedMass`. -/
theorem balancedMass_def {m : ℕ} (δ : Fin m → ℤ) : balancedMass δ = ∑ i, (δ i).toNat := rfl
@[simp, grind =] theorem balancedMass_zero {m : ℕ} :
    balancedMass (0 : Fin m → ℤ) = 0 := by simp [balancedMass]
/-- The integer cast of `balancedMass δ` equals `∑ i, max (δ i) 0`. -/
theorem balancedMass_cast_eq {m : ℕ} (δ : Fin m → ℤ) :
    (balancedMass δ : ℤ) = ∑ i, max (δ i) 0 := by simp [balancedMass, Int.ofNat_toNat]
private lemma toNat_sub_neg_toNat (x : ℤ) : (x.toNat : ℤ) - ((-x).toNat : ℤ) = x := by omega
private lemma toNat_add_neg_toNat (x : ℤ) : x.toNat + (-x).toNat = x.natAbs := by omega
/-- For a balanced vector `δ`, `balancedMass (-δ) = balancedMass δ`. -/
theorem IsBalanced.balancedMass_neg_eq {m : ℕ} {δ : Fin m → ℤ} (h : IsBalanced δ) :
    balancedMass (-δ) = balancedMass δ := by
  have hsub : (balancedMass δ : ℤ) - (balancedMass (-δ) : ℤ) = 0 := by
    simp only [balancedMass, Pi.neg_apply, Nat.cast_sum]
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ ↦ toNat_sub_neg_toNat (δ i)]
    exact (isBalanced_iff δ).mp h
  omega
/-- For a balanced vector `δ`, `2 * balancedMass δ = ∑ i, (δ i).natAbs`. -/
theorem IsBalanced.two_mul_balancedMass_eq_sum_natAbs {m : ℕ} {δ : Fin m → ℤ}
    (h : IsBalanced δ) : 2 * balancedMass δ = ∑ i, (δ i).natAbs := by
  calc 2 * balancedMass δ = balancedMass δ + balancedMass (-δ) := by
        rw [h.balancedMass_neg_eq, two_mul]
    _ = ∑ i : Fin m, ((δ i).toNat + (-δ i).toNat) := by
        simp only [balancedMass, Pi.neg_apply, ← Finset.sum_add_distrib]
    _ = ∑ i : Fin m, (δ i).natAbs := Finset.sum_congr rfl fun i _ ↦ toNat_add_neg_toNat (δ i)

/-- Every coordinate of a balanced vector has absolute value at most `balancedMass δ`. -/
theorem IsBalanced.natAbs_le_balancedMass {m : ℕ} {δ : Fin m → ℤ} (h : IsBalanced δ)
    (i : Fin m) : (δ i).natAbs ≤ balancedMass δ := by
  by_cases hnonneg : 0 ≤ δ i
  · rw [show (δ i).natAbs = (δ i).toNat by omega, balancedMass]
    exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le ((δ j).toNat)) (Finset.mem_univ i)
  · rw [show (δ i).natAbs = (-δ i).toNat by omega, ← h.balancedMass_neg_eq, balancedMass]
    exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le (((-δ) j).toNat)) (Finset.mem_univ i)
/-- Subadditivity of `balancedMass`. -/
theorem balancedMass_add_le {m : ℕ} (δ₁ δ₂ : Fin m → ℤ) :
    balancedMass (δ₁ + δ₂) ≤ balancedMass δ₁ + balancedMass δ₂ := by
  simp only [balancedMass, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ by omega
/-- Scaling by a natural number scales `balancedMass` multiplicatively. -/
theorem balancedMass_nsmul {m : ℕ} (c : ℕ) (δ : Fin m → ℤ) :
    balancedMass (c • δ) = c * balancedMass δ := by
  simp only [balancedMass, Pi.smul_apply, nsmul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : 0 ≤ δ i
  · zify; rw [Int.toNat_of_nonneg (mul_nonneg (Int.natCast_nonneg c) h), Int.toNat_of_nonneg h]
  · have hle := le_of_not_ge h
    simp [Int.toNat_of_nonpos hle,
      Int.toNat_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg c) hle)]
/-- Scaling a balanced vector by an integer scales its mass by `c.natAbs`. -/
theorem IsBalanced.balancedMass_zsmul {m : ℕ} {δ : Fin m → ℤ} (h : IsBalanced δ) (c : ℤ) :
    balancedMass (c • δ) = c.natAbs * balancedMass δ := by
  by_cases hc : 0 ≤ c
  · lift c to ℕ using hc; simpa using balancedMass_nsmul c δ
  · have hneg : 0 ≤ -c := by omega
    lift (-c) to ℕ using hneg with k hk
    have hk_eq : k = c.natAbs := by omega
    have hsub : c • δ = k • (-δ) := by
      ext i; simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, hk, Pi.neg_apply]; ring
    rw [hsub, balancedMass_nsmul, hk_eq, h.balancedMass_neg_eq]
/-- A balanced vector has mass zero if and only if it is the zero vector. -/
theorem IsBalanced.balancedMass_eq_zero_iff {m : ℕ} {δ : Fin m → ℤ} (h : IsBalanced δ) :
    balancedMass δ = 0 ↔ δ = 0 := by
  refine ⟨fun h0 ↦ ?_, by rintro rfl; simp⟩
  have hsum : ∑ i : Fin m, (δ i).natAbs = 0 := by
    rw [← h.two_mul_balancedMass_eq_sum_natAbs, h0, mul_zero]
  rw [Finset.sum_eq_zero_iff] at hsum
  ext i; exact Int.natAbs_eq_zero.mp (hsum i (Finset.mem_univ i))
/-- For fixed `m` and `q`, there are only finitely many balanced vectors of mass at most `q`. -/
theorem finite_isBalanced_balancedMass_le (m q : ℕ) :
    {δ : Fin m → ℤ | IsBalanced δ ∧ balancedMass δ ≤ q}.Finite := by
  refine (Set.Finite.pi fun _ : Fin m ↦ Set.finite_Icc (-(q : ℤ)) (q : ℤ)).subset ?_
  intro δ ⟨hbal, hmass⟩ i _
  have hle : (δ i).natAbs ≤ q := (hbal.natAbs_le_balancedMass i).trans hmass
  exact ⟨by omega, by omega⟩
end BalancedAndMass

section Pairings

/-- The real pairing `∑ i, (δ i : ℝ) * T i`. -/
def dotReal {m : ℕ} (T : Fin m → ℝ) (δ : Fin m → ℤ) : ℝ := ∑ i, (δ i : ℝ) * T i
/-- Definitional unfolding of `dotReal`. -/
theorem dotReal_def {m : ℕ} (T : Fin m → ℝ) (δ : Fin m → ℤ) :
    dotReal T δ = ∑ i, (δ i : ℝ) * T i := rfl
/-- The integer pairing `∑ i, δ i * S i`. -/
def dotInt {m : ℕ} (S : Fin m → ℤ) (δ : Fin m → ℤ) : ℤ := ∑ i, δ i * S i
/-- Definitional unfolding of `dotInt`. -/
theorem dotInt_def {m : ℕ} (S : Fin m → ℤ) (δ : Fin m → ℤ) :
    dotInt S δ = ∑ i, δ i * S i := rfl
/-- Real pairing with an integer-cast alphabet equals the cast of `dotInt`. -/
theorem dotReal_intCast_eq {m : ℕ} (S : Fin m → ℤ) (δ : Fin m → ℤ) :
    dotReal (fun i ↦ (S i : ℝ)) δ = (dotInt S δ : ℝ) := by simp [dotReal, dotInt]
@[simp, grind =] theorem dotReal_zero_right {m : ℕ} (T : Fin m → ℝ) :
    dotReal T 0 = 0 := by simp [dotReal]
@[simp, grind =] theorem dotReal_neg_right {m : ℕ} (T : Fin m → ℝ) (δ : Fin m → ℤ) :
    dotReal T (-δ) = -dotReal T δ := by simp [dotReal, Finset.sum_neg_distrib]
@[simp, grind =] theorem dotReal_add_right {m : ℕ} (T : Fin m → ℝ) (δ₁ δ₂ : Fin m → ℤ) :
    dotReal T (δ₁ + δ₂) = dotReal T δ₁ + dotReal T δ₂ := by
  simp [dotReal, add_mul, Finset.sum_add_distrib]
@[simp, grind =] theorem dotReal_sub_right {m : ℕ} (T : Fin m → ℝ) (δ₁ δ₂ : Fin m → ℤ) :
    dotReal T (δ₁ - δ₂) = dotReal T δ₁ - dotReal T δ₂ := by
  simp [dotReal, sub_mul, Finset.sum_sub_distrib]
@[grind =] theorem dotReal_zsmul_right {m : ℕ} (T : Fin m → ℝ) (c : ℤ) (δ : Fin m → ℤ) :
    dotReal T (c • δ) = (c : ℝ) * dotReal T δ := by simp [dotReal, mul_assoc, Finset.mul_sum]
@[grind =] theorem dotReal_nsmul_right {m : ℕ} (T : Fin m → ℝ) (c : ℕ) (δ : Fin m → ℤ) :
    dotReal T (c • δ) = (c : ℝ) * dotReal T δ := by simpa using dotReal_zsmul_right T (c : ℤ) δ
@[simp, grind =] theorem dotReal_zero_left {m : ℕ} (δ : Fin m → ℤ) :
    dotReal 0 δ = 0 := by simp [dotReal]
/-- Negating the real alphabet negates `dotReal`. -/
theorem dotReal_neg_left {m : ℕ} (T : Fin m → ℝ) (δ : Fin m → ℤ) :
    dotReal (-T) δ = -dotReal T δ := by simp [dotReal, Finset.sum_neg_distrib]
/-- `dotReal` is additive in the real alphabet. -/
theorem dotReal_add_left {m : ℕ} (T₁ T₂ : Fin m → ℝ) (δ : Fin m → ℤ) :
    dotReal (T₁ + T₂) δ = dotReal T₁ δ + dotReal T₂ δ := by
  simp [dotReal, mul_add, Finset.sum_add_distrib]
/-- `dotReal` preserves subtraction in the real alphabet. -/
theorem dotReal_sub_left {m : ℕ} (T₁ T₂ : Fin m → ℝ) (δ : Fin m → ℤ) :
    dotReal (T₁ - T₂) δ = dotReal T₁ δ - dotReal T₂ δ := by
  simp [dotReal, mul_sub, Finset.sum_sub_distrib]
/-- Scalar multiplication of `T` factors out of `dotReal`. -/
theorem dotReal_smul_left {m : ℕ} (c : ℝ) (T : Fin m → ℝ) (δ : Fin m → ℤ) :
    dotReal (c • T) δ = c * dotReal T δ := by simp [dotReal, mul_left_comm, Finset.mul_sum]
/-- Pointwise multiplication of `T` by a constant `c` factors out of `dotReal`. -/
theorem dotReal_const_mul {m : ℕ} (c : ℝ) (T : Fin m → ℝ) (δ : Fin m → ℤ) :
    dotReal (fun i ↦ c * T i) δ = c * dotReal T δ := dotReal_smul_left c T δ
/-- Translating `T` on the left by a constant preserves `dotReal` on balanced relations. -/
theorem dotReal_const_add_of_isBalanced {m : ℕ} (c : ℝ) (T : Fin m → ℝ) {δ : Fin m → ℤ}
    (hδ : IsBalanced δ) : dotReal (fun i ↦ c + T i) δ = dotReal T δ := by
  have hs : ∑ i : Fin m, (δ i : ℝ) = 0 := by exact_mod_cast (isBalanced_iff δ).mp hδ
  simp [dotReal, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hs]
/-- Translating `T` on the right by a constant preserves `dotReal` on balanced relations. -/
theorem dotReal_add_const_of_isBalanced {m : ℕ} (T : Fin m → ℝ) (c : ℝ) {δ : Fin m → ℤ}
    (hδ : IsBalanced δ) : dotReal (fun i ↦ T i + c) δ = dotReal T δ := by
  simpa [add_comm] using dotReal_const_add_of_isBalanced c T hδ
@[simp, grind =] theorem dotInt_zero_right {m : ℕ} (S : Fin m → ℤ) :
    dotInt S 0 = 0 := by simp [dotInt]
@[simp, grind =] theorem dotInt_neg_right {m : ℕ} (S : Fin m → ℤ) (δ : Fin m → ℤ) :
    dotInt S (-δ) = -dotInt S δ := by simp [dotInt, Finset.sum_neg_distrib]
@[simp, grind =] theorem dotInt_add_right {m : ℕ} (S : Fin m → ℤ) (δ₁ δ₂ : Fin m → ℤ) :
    dotInt S (δ₁ + δ₂) = dotInt S δ₁ + dotInt S δ₂ := by
  simp [dotInt, add_mul, Finset.sum_add_distrib]
@[simp, grind =] theorem dotInt_sub_right {m : ℕ} (S : Fin m → ℤ) (δ₁ δ₂ : Fin m → ℤ) :
    dotInt S (δ₁ - δ₂) = dotInt S δ₁ - dotInt S δ₂ := by
  simp [dotInt, sub_mul, Finset.sum_sub_distrib]
@[grind =] theorem dotInt_zsmul_right {m : ℕ} (S : Fin m → ℤ) (c : ℤ) (δ : Fin m → ℤ) :
    dotInt S (c • δ) = c * dotInt S δ := by simp [dotInt, mul_assoc, Finset.mul_sum]
@[grind =] theorem dotInt_nsmul_right {m : ℕ} (S : Fin m → ℤ) (c : ℕ) (δ : Fin m → ℤ) :
    dotInt S (c • δ) = (c : ℤ) * dotInt S δ := by simpa using dotInt_zsmul_right S (c : ℤ) δ
@[simp, grind =] theorem dotInt_zero_left {m : ℕ} (δ : Fin m → ℤ) :
    dotInt 0 δ = 0 := by simp [dotInt]
/-- Negating the integer alphabet negates `dotInt`. -/
theorem dotInt_neg_left {m : ℕ} (S : Fin m → ℤ) (δ : Fin m → ℤ) :
    dotInt (-S) δ = -dotInt S δ := by simp [dotInt, Finset.sum_neg_distrib]
/-- `dotInt` is additive in the integer alphabet. -/
theorem dotInt_add_left {m : ℕ} (S₁ S₂ : Fin m → ℤ) (δ : Fin m → ℤ) :
    dotInt (S₁ + S₂) δ = dotInt S₁ δ + dotInt S₂ δ := by
  simp [dotInt, mul_add, Finset.sum_add_distrib]
/-- `dotInt` preserves subtraction in the integer alphabet. -/
theorem dotInt_sub_left {m : ℕ} (S₁ S₂ : Fin m → ℤ) (δ : Fin m → ℤ) :
    dotInt (S₁ - S₂) δ = dotInt S₁ δ - dotInt S₂ δ := by
  simp [dotInt, mul_sub, Finset.sum_sub_distrib]
/-- Scaling an integer alphabet by `c : ℤ` factors out of `dotInt`. -/
theorem dotInt_const_mul {m : ℕ} (c : ℤ) (S : Fin m → ℤ) (δ : Fin m → ℤ) :
    dotInt (fun i ↦ c * S i) δ = c * dotInt S δ := by simp [dotInt, mul_left_comm, Finset.mul_sum]
/-- Translating an integer alphabet by a constant preserves `dotInt` on balanced relations. -/
theorem dotInt_add_const_of_isBalanced {m : ℕ} (S : Fin m → ℤ) (e : ℤ) {δ : Fin m → ℤ}
    (hδ : IsBalanced δ) : dotInt (fun i ↦ S i + e) δ = dotInt S δ := by
  simp [dotInt, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (isBalanced_iff δ).mp hδ]
end Pairings

section ProfilesAndModels

/-- The `q`-zero profile `Z_q(T)` of `T : Fin m → ℝ`. -/
def zeroProfile {m : ℕ} (q : ℕ) (T : Fin m → ℝ) : Set (Fin m → ℤ) :=
  {δ | IsBalanced δ ∧ balancedMass δ ≤ q ∧ dotReal T δ = 0}
/-- Definitional unfolding of `zeroProfile`. -/
theorem zeroProfile_def {m : ℕ} (q : ℕ) (T : Fin m → ℝ) :
    zeroProfile q T = {δ | IsBalanced δ ∧ balancedMass δ ≤ q ∧ dotReal T δ = 0} := rfl
@[simp, grind =] theorem mem_zeroProfile_iff {m q : ℕ} {T : Fin m → ℝ} {δ : Fin m → ℤ} :
    δ ∈ zeroProfile q T ↔ IsBalanced δ ∧ balancedMass δ ≤ q ∧ dotReal T δ = 0 := Iff.rfl
/-- Every `q`-zero profile is finite. -/
theorem finite_zeroProfile (m q : ℕ) (T : Fin m → ℝ) : (zeroProfile q T).Finite :=
  (finite_isBalanced_balancedMass_le m q).subset fun _ h ↦ ⟨h.1, h.2.1⟩
/-- For fixed `m` and `q`, there are only finitely many `q`-zero profiles across all alphabets. -/
theorem finite_range_zeroProfile (m q : ℕ) :
    (Set.range (zeroProfile q : (Fin m → ℝ) → Set (Fin m → ℤ))).Finite := by
  refine (finite_isBalanced_balancedMass_le m q).powerset.subset ?_
  rintro _ ⟨T, rfl⟩ δ hδ; exact ⟨hδ.1, hδ.2.1⟩

/-- Two real alphabets `T₁, T₂ : Fin m → ℝ` are `q`-equivalent (`M-def:model`). -/
def IsOrderEquiv {m : ℕ} (q : ℕ) (T₁ T₂ : Fin m → ℝ) : Prop :=
  StrictMono T₁ ∧ StrictMono T₂ ∧
    ∀ δ, IsBalanced δ → balancedMass δ ≤ q → (dotReal T₁ δ = 0 ↔ dotReal T₂ δ = 0)
/-- Definitional unfolding of `IsOrderEquiv`. -/
theorem isOrderEquiv_def {m : ℕ} (q : ℕ) (T₁ T₂ : Fin m → ℝ) : IsOrderEquiv q T₁ T₂ =
    (StrictMono T₁ ∧ StrictMono T₂ ∧
      ∀ δ, IsBalanced δ → balancedMass δ ≤ q → (dotReal T₁ δ = 0 ↔ dotReal T₂ δ = 0)) := rfl
@[simp, grind =] theorem isOrderEquiv_iff {m q : ℕ} {T₁ T₂ : Fin m → ℝ} : IsOrderEquiv q T₁ T₂ ↔
    StrictMono T₁ ∧ StrictMono T₂ ∧
      ∀ δ, IsBalanced δ → balancedMass δ ≤ q → (dotReal T₁ δ = 0 ↔ dotReal T₂ δ = 0) := Iff.rfl
/-- Reflexivity of `IsOrderEquiv` for strictly increasing alphabets. -/
theorem IsOrderEquiv.refl {m q : ℕ} {T : Fin m → ℝ} (hT : StrictMono T) :
    IsOrderEquiv q T T := ⟨hT, hT, fun _ _ _ ↦ Iff.rfl⟩
/-- Symmetry of `IsOrderEquiv`. -/
theorem IsOrderEquiv.symm {m q : ℕ} {T₁ T₂ : Fin m → ℝ} (h : IsOrderEquiv q T₁ T₂) :
    IsOrderEquiv q T₂ T₁ := ⟨h.2.1, h.1, fun δ hb hm ↦ (h.2.2 δ hb hm).symm⟩
/-- Transitivity of `IsOrderEquiv`. -/
theorem IsOrderEquiv.trans {m q : ℕ} {T₁ T₂ T₃ : Fin m → ℝ}
    (h₁₂ : IsOrderEquiv q T₁ T₂) (h₂₃ : IsOrderEquiv q T₂ T₃) : IsOrderEquiv q T₁ T₃ :=
  ⟨h₁₂.1, h₂₃.2.1, fun δ hb hm ↦ (h₁₂.2.2 δ hb hm).trans (h₂₃.2.2 δ hb hm)⟩
/-- `q`-equivalent alphabets have identical `q`-zero profiles. -/
theorem IsOrderEquiv.zeroProfile_eq {m q : ℕ} {T₁ T₂ : Fin m → ℝ}
    (h : IsOrderEquiv q T₁ T₂) : zeroProfile q T₁ = zeroProfile q T₂ := by
  ext δ; simp only [mem_zeroProfile_iff]
  exact ⟨fun ⟨hb, hm, hd⟩ ↦ ⟨hb, hm, (h.2.2 δ hb hm).mp hd⟩,
    fun ⟨hb, hm, hd⟩ ↦ ⟨hb, hm, (h.2.2 δ hb hm).mpr hd⟩⟩
/-- Two alphabets are `q`-equivalent iff both are strictly increasing and share `zeroProfile`. -/
theorem isOrderEquiv_iff_zeroProfile_eq {m q : ℕ} {T₁ T₂ : Fin m → ℝ} :
    IsOrderEquiv q T₁ T₂ ↔ StrictMono T₁ ∧ StrictMono T₂ ∧ zeroProfile q T₁ = zeroProfile q T₂ := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.zeroProfile_eq⟩, fun ⟨h₁, h₂, hprof⟩ ↦ ⟨h₁, h₂, ?_⟩⟩
  intro δ hbal hmass
  have hmem : δ ∈ zeroProfile q T₁ ↔ δ ∈ zeroProfile q T₂ := by rw [hprof]
  simp only [mem_zeroProfile_iff, hbal, hmass, true_and] at hmem; exact hmem
/-- `q`-equivalence is downward monotone in `q`. -/
theorem IsOrderEquiv.mono_order {m q q' : ℕ} {T₁ T₂ : Fin m → ℝ} (hq : q' ≤ q)
    (h : IsOrderEquiv q T₁ T₂) : IsOrderEquiv q' T₁ T₂ :=
  ⟨h.1, h.2.1, fun δ hb hm ↦ h.2.2 δ hb (hm.trans hq)⟩

/-- `S : Fin m → ℤ` is an order-preserving `q`-model of `T : Fin m → ℝ` (`M-def:model`). -/
def IsOrderModel {m : ℕ} (q : ℕ) (T : Fin m → ℝ) (S : Fin m → ℤ) : Prop :=
  IsOrderEquiv q T fun i ↦ (S i : ℝ)
/-- Definitional unfolding of `IsOrderModel`. -/
theorem isOrderModel_def {m : ℕ} (q : ℕ) (T : Fin m → ℝ) (S : Fin m → ℤ) :
    IsOrderModel q T S = IsOrderEquiv q T fun i ↦ (S i : ℝ) := rfl
@[simp, grind =] theorem isOrderModel_iff_int {m q : ℕ} {T : Fin m → ℝ} {S : Fin m → ℤ} :
    IsOrderModel q T S ↔ StrictMono T ∧ StrictMono S ∧
      ∀ δ, IsBalanced δ → balancedMass δ ≤ q → (dotReal T δ = 0 ↔ dotInt S δ = 0) := by
  have hsm : StrictMono (fun i ↦ (S i : ℝ)) ↔ StrictMono S :=
    ⟨fun h _ _ hij ↦ Int.cast_lt.mp (h hij), fun h _ _ hij ↦ Int.cast_lt.mpr (h hij)⟩
  simp only [IsOrderModel, isOrderEquiv_iff, hsm, dotReal_intCast_eq, Int.cast_eq_zero]
/-- Being an order-preserving `q`-model is downward monotone in `q`. -/
theorem IsOrderModel.mono_order {m q q' : ℕ} {T : Fin m → ℝ} {S : Fin m → ℤ} (hq : q' ≤ q)
    (h : IsOrderModel q T S) : IsOrderModel q' T S := IsOrderEquiv.mono_order hq h
/-- `IsOrderModel` is invariant under `q`-equivalence of the real alphabet. -/
theorem IsOrderModel.of_isOrderEquiv {m q : ℕ} {T₁ T₂ : Fin m → ℝ} {S : Fin m → ℤ}
    (hT : IsOrderEquiv q T₁ T₂) (hS : IsOrderModel q T₂ S) : IsOrderModel q T₁ S := hT.trans hS
/-- An order-preserving `q`-model requires `T` to be strictly increasing. -/
theorem IsOrderModel.strictMono_real {m q : ℕ} {T : Fin m → ℝ} {S : Fin m → ℤ}
    (h : IsOrderModel q T S) : StrictMono T := h.1
/-- An order-preserving `q`-model has strictly increasing integer entries. -/
theorem IsOrderModel.strictMono_int {m q : ℕ} {T : Fin m → ℝ} {S : Fin m → ℤ}
    (h : IsOrderModel q T S) : StrictMono S := (isOrderModel_iff_int.mp h).2.1

end ProfilesAndModels

section FreimanEquivalence

/-- The canonical map `ℝ → ℤ` sending `T i ↦ S i` (and `0` outside `Set.range T`). -/
noncomputable def orderMap {m : ℕ} (T : Fin m → ℝ) (S : Fin m → ℤ) (x : ℝ) : ℤ := by
  classical exact if h : ∃ i, T i = x then S h.choose else 0

/-- Evaluation of `orderMap T S` on `T i` when `T` is injective. -/
theorem orderMap_apply {m : ℕ} {T : Fin m → ℝ} (hT : Function.Injective T)
    (S : Fin m → ℤ) (i : Fin m) : orderMap T S (T i) = S i := by
  classical
  have h : ∃ j, T j = T i := ⟨i, rfl⟩
  change (if h : ∃ j, T j = T i then S h.choose else 0) = S i
  simp only [h, ↓reduceDIte]; exact congrArg S (hT h.choose_spec)

/-- `orderMap T S` is a bijection from `Set.range T` onto `Set.range S`. -/
theorem orderMap_bijOn {m : ℕ} {T : Fin m → ℝ} {S : Fin m → ℤ}
    (hT : Function.Injective T) (hS : Function.Injective S) :
    Set.BijOn (orderMap T S) (Set.range T) (Set.range S) :=
  ⟨by rintro _ ⟨i, rfl⟩; exact ⟨i, (orderMap_apply hT S i).symm⟩,
   by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      rw [orderMap_apply hT S i, orderMap_apply hT S j] at hij; rw [hS hij],
   by rintro _ ⟨i, rfl⟩; exact ⟨T i, ⟨i, rfl⟩, orderMap_apply hT S i⟩⟩

/-- `orderMap T S` is strictly increasing on `Set.range T`. -/
theorem orderMap_strictMonoOn {m : ℕ} {T : Fin m → ℝ} {S : Fin m → ℤ}
    (hT : StrictMono T) (hS : StrictMono S) : StrictMonoOn (orderMap T S) (Set.range T) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
  rw [orderMap_apply hT.injective S i, orderMap_apply hT.injective S j]
  exact hS (hT.lt_iff_lt.mp hij)

private lemma strictMono_fin_eq_id {m : ℕ} {f : Fin m → Fin m} (hf : StrictMono f) : f = id := by
  have hle : ∀ i : Fin m, i ≤ f i := fun ⟨k, hk⟩ ↦ by
    induction k with
    | zero => exact Fin.le_iff_val_le_val.mpr (Nat.zero_le _)
    | succ k ih =>
      exact Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt (lt_of_le_of_lt
        (ih (Nat.lt_of_succ_lt hk)) (hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)))))
  have hge : ∀ k : ℕ, ∀ i : Fin m, m - 1 - i.val ≤ k → f i ≤ i := fun k ↦ by
    induction k with
    | zero => intro i _; exact Fin.le_iff_val_le_val.mpr (by have := (f i).isLt; omega)
    | succ k ih =>
      intro i hi
      by_cases hlast : i.val = m - 1
      · exact Fin.le_iff_val_le_val.mpr (by have := (f i).isLt; omega)
      · have hisucc : i.val + 1 < m := by omega
        have hlt : (f i).val < (f ⟨i.val + 1, hisucc⟩).val :=
          hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
        have hih : (f ⟨i.val + 1, hisucc⟩).val ≤ i.val + 1 := by
          simpa using Fin.le_iff_val_le_val.mp (ih ⟨i.val + 1, hisucc⟩ (by dsimp; omega))
        exact Fin.le_iff_val_le_val.mpr (by omega)
  ext i; exact le_antisymm (hge m i (by omega)) (hle i)

/-- Any strictly increasing bijection from `Set.range T` to `Set.range S` agrees with `orderMap`. -/
theorem eq_orderMap_on {m : ℕ} {T : Fin m → ℝ} {S : Fin m → ℤ} {φ : ℝ → ℤ}
    (hT : StrictMono T) (hS : StrictMono S) (hmono : StrictMonoOn φ (Set.range T))
    (hbij : Set.BijOn φ (Set.range T) (Set.range S)) : Set.EqOn φ (orderMap T S) (Set.range T) := by
  classical
  have hf_ex : ∀ i : Fin m, ∃ j : Fin m, S j = φ (T i) := fun i ↦ hbij.mapsTo ⟨i, rfl⟩
  let f : Fin m → Fin m := fun i ↦ (hf_ex i).choose
  have hf_spec : ∀ i, S (f i) = φ (T i) := fun i ↦ (hf_ex i).choose_spec
  have hf_id : f = id := strictMono_fin_eq_id fun i j hij ↦
    hS.lt_iff_lt.mp (by rw [hf_spec i, hf_spec j]; exact hmono ⟨i, rfl⟩ ⟨j, rfl⟩ (hT hij))
  rintro _ ⟨i, rfl⟩; rw [orderMap_apply hT.injective S i, ← hf_spec i, hf_id, id_eq]

/-- **Padding equivalence (`M-rem:freiman`)**: for `1 ≤ q`, an additive Freiman `q`-isomorphism
is equivalent to being an additive Freiman `h`-isomorphism for all `1 ≤ h ≤ q`. -/
theorem isAddFreimanIso_iff_forall_le {α β : Type*} [AddCancelCommMonoid α]
    [AddCancelCommMonoid β] {q : ℕ} (hq : 1 ≤ q) {A : Set α} {B : Set β} {f : α → β} :
    IsAddFreimanIso q A B f ↔ ∀ h, 1 ≤ h → h ≤ q → IsAddFreimanIso h A B f :=
  ⟨fun hf _ _ hle ↦ hf.mono (hmn := hle), fun H ↦ H q hq le_rfl⟩

private lemma multiset_count_sum {m : ℕ} (u : Multiset (Fin m)) :
    ∑ i : Fin m, u.count i = u.card := by
  induction u using Multiset.induction_on with
  | empty => simp
  | @cons a u ih =>
    simp only [Multiset.count_cons, Multiset.card_cons, Finset.sum_add_distrib, ih]
    rw [show ∑ x : Fin m, (if x = a then 1 else 0) = 1 by simp, add_comm]

private lemma multiset_map_sum_eq {m : ℕ} {M : Type*} [AddCommMonoid M]
    (u : Multiset (Fin m)) (f : Fin m → M) : (u.map f).sum = ∑ i : Fin m, u.count i • f i := by
  induction u using Multiset.induction_on with
  | empty => simp
  | @cons a u ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
    have hsplit : ∑ i : Fin m, (u.count i + if i = a then 1 else 0) • f i =
        ∑ i : Fin m, u.count i • f i + ∑ i : Fin m, (if i = a then 1 else 0) • f i := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ add_nsmul _ _ _
    rw [hsplit, show ∑ i : Fin m, (if i = a then 1 else 0) • f i = f a by
      simp [ite_smul, one_nsmul], add_comm]

private lemma sum_replicate_map_sum {m : ℕ} {M : Type*} [AddCommMonoid M]
    (c : Fin m → ℕ) (f : Fin m → M) :
    ((∑ i : Fin m, Multiset.replicate (c i) i).map f).sum = ∑ i : Fin m, c i • f i := by
  classical
  have haux : ∀ s : Finset (Fin m),
      ((∑ i ∈ s, Multiset.replicate (c i) i).map f).sum = ∑ i ∈ s, c i • f i := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add, ih,
        Multiset.map_replicate, Multiset.sum_replicate, Finset.sum_insert ha]
  exact haux Finset.univ

private lemma lift_multiset_range {m : ℕ} {T : Fin m → ℝ}
    (u : Multiset ℝ) (huA : ∀ x ∈ u, x ∈ Set.range T) : ∃ u₀ : Multiset (Fin m), u₀.map T = u := by
  induction u using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @cons x u ih =>
    obtain ⟨i, rfl⟩ := huA x (Multiset.mem_cons_self x u)
    obtain ⟨u₀, hu₀⟩ := ih fun y hy ↦ huA y (Multiset.mem_cons_of_mem hy)
    exact ⟨i ::ₘ u₀, by simp [hu₀]⟩

/-- **`M-rem:freiman`**: for strictly increasing `T` and `S` and `φ` sending `T i ↦ S i`,
`S` is an order-preserving `q`-model of `T` iff `φ` is an additive Freiman `q`-isomorphism. -/
theorem isOrderModel_iff_isAddFreimanIso {m q : ℕ} {T : Fin m → ℝ} {S : Fin m → ℤ}
    {φ : ℝ → ℤ} (hT : StrictMono T) (hS : StrictMono S) (hφ : ∀ i, φ (T i) = S i) :
    IsOrderModel q T S ↔ IsAddFreimanIso q (Set.range T) (Set.range S) φ := by
  have hbij : Set.BijOn φ (Set.range T) (Set.range S) :=
    ⟨by rintro _ ⟨i, rfl⟩; exact ⟨i, (hφ i).symm⟩,
     by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij; rw [hφ i, hφ j] at hij; rw [hS.injective hij],
     by rintro _ ⟨i, rfl⟩; exact ⟨T i, ⟨i, rfl⟩, hφ i⟩⟩
  have hcomp : φ ∘ T = S := funext hφ
  constructor
  · intro hmodel; refine ⟨hbij, fun s t hsA htA hs ht ↦ ?_⟩
    obtain ⟨s₀, rfl⟩ := lift_multiset_range s hsA; obtain ⟨t₀, rfl⟩ := lift_multiset_range t htA
    simp only [Multiset.card_map] at hs ht
    let δ : Fin m → ℤ := fun i ↦ (s₀.count i : ℤ) - (t₀.count i : ℤ)
    have hbal : IsBalanced δ := by
      rw [isBalanced_iff]; simp only [δ, Finset.sum_sub_distrib]
      have hsc : ∑ i : Fin m, (s₀.count i : ℤ) = s₀.card := by exact_mod_cast multiset_count_sum s₀
      have htc : ∑ i : Fin m, (t₀.count i : ℤ) = t₀.card := by exact_mod_cast multiset_count_sum t₀
      rw [hsc, htc, hs, ht, sub_self]
    have hmass : balancedMass δ ≤ q :=
      (Finset.sum_le_sum fun i _ ↦ by dsimp [δ]; omega).trans_eq ((multiset_count_sum s₀).trans hs)
    have hsumR : dotReal T δ = (s₀.map T).sum - (t₀.map T).sum := by
      rw [multiset_map_sum_eq s₀ T, multiset_map_sum_eq t₀ T, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [δ, nsmul_eq_mul, sub_mul]
    have hsumI : dotInt S δ = ((s₀.map T).map φ).sum - ((t₀.map T).map φ).sum := by
      rw [Multiset.map_map, hcomp, Multiset.map_map, hcomp,
        multiset_map_sum_eq s₀ S, multiset_map_sum_eq t₀ S, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [δ, sub_mul]
    have heqv := (isOrderModel_iff_int.mp hmodel).2.2 δ hbal hmass
    rw [hsumR, hsumI, sub_eq_zero, sub_eq_zero] at heqv; exact heqv.symm
  · intro hiso; refine isOrderModel_iff_int.mpr ⟨hT, hS, fun δ hbal hmass ↦ ?_⟩
    let s₀ : Multiset (Fin m) := ∑ i : Fin m, Multiset.replicate (δ i).toNat i
    let t₀ : Multiset (Fin m) := ∑ i : Fin m, Multiset.replicate (-δ i).toNat i
    have hs_card : (s₀.map T).card = balancedMass δ := by simp [s₀, balancedMass_def]
    have ht_card : (t₀.map T).card = balancedMass δ := by
      rw [← hbal.balancedMass_neg_eq]; simp [t₀, balancedMass_def]
    have heqv := (hiso.mono (hmn := hmass)).map_sum_eq_map_sum
      (by rintro _ hx; obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx; exact ⟨i, rfl⟩)
      (by rintro _ hx; obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx; exact ⟨i, rfl⟩)
      hs_card ht_card
    have hreal : dotReal T δ = (s₀.map T).sum - (t₀.map T).sum := by
      rw [sum_replicate_map_sum _ T, sum_replicate_map_sum _ T, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : ((δ i).toNat : ℝ) - ((-δ i).toNat : ℝ) = (δ i : ℝ) := by
        exact_mod_cast toNat_sub_neg_toNat (δ i)
      simp [nsmul_eq_mul, ← sub_mul, hi]
    have hint : dotInt S δ = ((s₀.map T).map φ).sum - ((t₀.map T).map φ).sum := by
      rw [Multiset.map_map, hcomp, Multiset.map_map, hcomp,
        sum_replicate_map_sum _ S, sum_replicate_map_sum _ S, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [nsmul_eq_mul, nsmul_eq_mul, ← sub_mul, toNat_sub_neg_toNat]
    rw [hreal, hint, sub_eq_zero, sub_eq_zero]; exact heqv.symm

/-- Canonical `orderMap` characterization of `IsOrderModel`. -/
theorem isOrderModel_iff_isAddFreimanIso_orderMap {m q : ℕ} {T : Fin m → ℝ} {S : Fin m → ℤ} :
    IsOrderModel q T S ↔ StrictMono T ∧ StrictMono S ∧
      IsAddFreimanIso q (Set.range T) (Set.range S) (orderMap T S) :=
  ⟨fun h ↦ ⟨h.strictMono_real, h.strictMono_int,
      (isOrderModel_iff_isAddFreimanIso h.strictMono_real h.strictMono_int
        (orderMap_apply h.strictMono_real.injective S)).mp h⟩,
   fun ⟨hT, hS, hiso⟩ ↦ (isOrderModel_iff_isAddFreimanIso hT hS
      (orderMap_apply hT.injective S)).mpr hiso⟩

/-- For `1 ≤ q`, `S` is a `q`-model of `T` iff it is an `h`-model for all `1 ≤ h ≤ q`. -/
theorem isOrderModel_iff_forall_le {m q : ℕ} (hq : 1 ≤ q) {T : Fin m → ℝ} {S : Fin m → ℤ} :
    IsOrderModel q T S ↔ ∀ h, 1 ≤ h → h ≤ q → IsOrderModel h T S :=
  ⟨fun h _ _ hle ↦ h.mono_order hle, fun H ↦ H q hq le_rfl⟩

end FreimanEquivalence

section DiameterAndExtremals

/-- The diameter of `S : Fin m → ℤ`: `S (m - 1) - S 0` (cast to `ℕ`, or `0` when `m = 0`). -/
def alphabetDiam {m : ℕ} (S : Fin m → ℤ) : ℕ :=
  if h : 0 < m then (S ⟨m - 1, Nat.sub_lt h Nat.zero_lt_one⟩ - S ⟨0, h⟩).toNat else 0
/-- Definitional unfolding of `alphabetDiam`. -/
theorem alphabetDiam_def {m : ℕ} (S : Fin m → ℤ) :
    alphabetDiam S =
      if h : 0 < m then (S ⟨m - 1, Nat.sub_lt h Nat.zero_lt_one⟩ - S ⟨0, h⟩).toNat else 0 := rfl
@[simp, grind =] theorem alphabetDiam_zero (S : Fin 0 → ℤ) : alphabetDiam S = 0 := by
  simp [alphabetDiam]
@[simp, grind =] theorem alphabetDiam_one (S : Fin 1 → ℤ) : alphabetDiam S = 0 := by
  simp [alphabetDiam]
/-- Explicit formula for `alphabetDiam S` when `0 < m`. -/
theorem alphabetDiam_of_pos {m : ℕ} (hm : 0 < m) (S : Fin m → ℤ) :
    alphabetDiam S = (S ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ - S ⟨0, hm⟩).toNat := by
  simp [alphabetDiam, hm]
@[simp, grind =] theorem alphabetDiam_succ {n : ℕ} (S : Fin (n + 1) → ℤ) :
    alphabetDiam S = (S (Fin.last n) - S 0).toNat := by
  rw [alphabetDiam_of_pos (Nat.succ_pos n)]; rfl
/-- For monotone `S` with `0 < m`, `(alphabetDiam S : ℤ) = S ⟨m - 1, _⟩ - S ⟨0, _⟩`. -/
theorem intCast_alphabetDiam {m : ℕ} (hm : 0 < m) {S : Fin m → ℤ} (hS : Monotone S) :
    (alphabetDiam S : ℤ) = S ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ - S ⟨0, hm⟩ := by
  rw [alphabetDiam_of_pos hm]
  exact Int.toNat_of_nonneg (sub_nonneg.mpr (hS (by simp [Fin.le_iff_val_le_val])))
/-- For monotone `S : Fin (n + 1) → ℤ`, `(alphabetDiam S : ℤ) = S (Fin.last n) - S 0`. -/
theorem intCast_alphabetDiam_succ {n : ℕ} {S : Fin (n + 1) → ℤ} (hS : Monotone S) :
    (alphabetDiam S : ℤ) = S (Fin.last n) - S 0 := intCast_alphabetDiam (Nat.succ_pos n) hS
/-- A strictly increasing alphabet of length at least `2` has positive diameter. -/
theorem alphabetDiam_pos_of_strictMono {m : ℕ} (hm : 2 ≤ m) {S : Fin m → ℤ} (hS : StrictMono S) :
    0 < alphabetDiam S := by
  have hcast : (0 : ℤ) < (alphabetDiam S : ℤ) := by
    rw [intCast_alphabetDiam (by omega) hS.monotone]
    exact sub_pos.mpr (hS (Fin.lt_def.mpr (by simp; omega)))
  omega
/-- Translating an alphabet by a constant preserves its diameter. -/
@[simp] theorem alphabetDiam_add_const {m : ℕ} (S : Fin m → ℤ) (e : ℤ) :
    alphabetDiam (fun i ↦ S i + e) = alphabetDiam S := by
  rcases m with _ | n <;> simp [alphabetDiam_succ]
/-- Scaling an alphabet by a nonnegative integer `c` multiplies its diameter by `c.toNat`. -/
theorem alphabetDiam_const_mul {m : ℕ} (S : Fin m → ℤ) {c : ℤ} (hc : 0 ≤ c) :
    alphabetDiam (fun i ↦ c * S i) = c.toNat * alphabetDiam S := by
  rcases m with _ | n
  · simp
  · simp only [alphabetDiam_succ, ← mul_sub]; lift c to ℕ using hc
    by_cases hdiff : 0 ≤ S (Fin.last n) - S 0
    · rw [← Int.natCast_inj, Nat.cast_mul, Int.toNat_natCast,
        Int.toNat_of_nonneg (mul_nonneg (Int.natCast_nonneg c) hdiff), Int.toNat_of_nonneg hdiff]
    · have hle := le_of_not_ge hdiff
      rw [Int.toNat_of_nonpos hle,
        Int.toNat_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg c) hle), mul_zero]

/-- An integer alphabet `S : Fin m → ℤ` is primitive if `0 < m`, `S 0 = 0`, and its entry
`natAbs` gcd is `1`. -/
def IsPrimitiveAlphabet {m : ℕ} (S : Fin m → ℤ) : Prop :=
  ∃ hm : 0 < m, S ⟨0, hm⟩ = 0 ∧ (Finset.univ.gcd fun i ↦ (S i).natAbs) = 1
/-- Definitional unfolding of `IsPrimitiveAlphabet`. -/
theorem isPrimitiveAlphabet_def {m : ℕ} (S : Fin m → ℤ) :
    IsPrimitiveAlphabet S =
      (∃ hm : 0 < m, S ⟨0, hm⟩ = 0 ∧ (Finset.univ.gcd fun i ↦ (S i).natAbs) = 1) := rfl
@[simp, grind =] theorem isPrimitiveAlphabet_iff {m : ℕ} [NeZero m] (S : Fin m → ℤ) :
    IsPrimitiveAlphabet S ↔ S 0 = 0 ∧ (Finset.univ.gcd fun i ↦ (S i).natAbs) = 1 :=
  ⟨fun ⟨_, h0, hgcd⟩ ↦ ⟨h0, hgcd⟩, fun ⟨h0, hgcd⟩ ↦ ⟨NeZero.pos m, h0, hgcd⟩⟩
/-- Every primitive alphabet has length at least `2`. -/
theorem IsPrimitiveAlphabet.two_le {m : ℕ} {S : Fin m → ℤ} (hS : IsPrimitiveAlphabet S) :
    2 ≤ m := by
  obtain ⟨hm, h0, hgcd⟩ := hS; by_contra hlt; have hm1 : m = 1 := by omega
  subst hm1
  have hall : (Finset.univ.gcd fun i : Fin 1 ↦ (S i).natAbs) = 0 := by
    rw [Finset.gcd_eq_zero_iff]
    intro i _; rw [show i = ⟨0, hm⟩ from Subsingleton.elim _ _, h0, Int.natAbs_zero]
  omega

/-- The least diameter `M_q(T)` of an order-preserving `q`-model of `T`. -/
noncomputable def minModelDiam {m : ℕ} (q : ℕ) (T : Fin m → ℝ) : ℕ :=
  sInf {d : ℕ | ∃ S : Fin m → ℤ, IsOrderModel q T S ∧ alphabetDiam S = d}
/-- Definitional unfolding of `minModelDiam`. -/
theorem minModelDiam_def {m : ℕ} (q : ℕ) (T : Fin m → ℝ) :
    minModelDiam q T =
      sInf {d : ℕ | ∃ S : Fin m → ℤ, IsOrderModel q T S ∧ alphabetDiam S = d} := rfl
/-- Any order-preserving `q`-model bounds `minModelDiam q T` from above. -/
theorem minModelDiam_le {m q : ℕ} {T : Fin m → ℝ} {S : Fin m → ℤ} (hS : IsOrderModel q T S) :
    minModelDiam q T ≤ alphabetDiam S := Nat.sInf_le ⟨S, hS, rfl⟩
/-- Whenever `T` admits an order-preserving `q`-model, some model attains `minModelDiam q T`. -/
theorem exists_isOrderModel_alphabetDiam_eq_minModelDiam {m q : ℕ} {T : Fin m → ℝ}
    (hex : ∃ S : Fin m → ℤ, IsOrderModel q T S) :
    ∃ S : Fin m → ℤ, IsOrderModel q T S ∧ alphabetDiam S = minModelDiam q T := by
  obtain ⟨S₀, hS₀⟩ := hex
  exact Nat.sInf_mem (⟨alphabetDiam S₀, S₀, hS₀, rfl⟩ : Set.Nonempty
    {d : ℕ | ∃ S : Fin m → ℤ, IsOrderModel q T S ∧ alphabetDiam S = d})
/-- Lower bound criterion for `minModelDiam q T` when `T` admits a model. -/
theorem le_minModelDiam {m q d : ℕ} {T : Fin m → ℝ}
    (hex : ∃ S : Fin m → ℤ, IsOrderModel q T S)
    (hle : ∀ S : Fin m → ℤ, IsOrderModel q T S → d ≤ alphabetDiam S) : d ≤ minModelDiam q T := by
  obtain ⟨S, hS, hdiam⟩ := exists_isOrderModel_alphabetDiam_eq_minModelDiam hex
  exact hdiam ▸ hle S hS
/-- `q`-equivalent alphabets have the same `minModelDiam`. -/
theorem minModelDiam_eq_of_isOrderEquiv {m q : ℕ} {T₁ T₂ : Fin m → ℝ}
    (h : IsOrderEquiv q T₁ T₂) : minModelDiam q T₁ = minModelDiam q T₂ := by
  simp only [minModelDiam_def]; congr 1; ext d
  exact ⟨fun ⟨S, hS, hd⟩ ↦ ⟨S, hS.of_isOrderEquiv h.symm, hd⟩,
    fun ⟨S, hS, hd⟩ ↦ ⟨S, hS.of_isOrderEquiv h, hd⟩⟩
/-- Strictly increasing alphabets with the same `q`-zero profile have the same `minModelDiam`. -/
theorem minModelDiam_eq_of_zeroProfile_eq {m q : ℕ} {T₁ T₂ : Fin m → ℝ}
    (h₁ : StrictMono T₁) (h₂ : StrictMono T₂) (hprof : zeroProfile q T₁ = zeroProfile q T₂) :
    minModelDiam q T₁ = minModelDiam q T₂ :=
  minModelDiam_eq_of_isOrderEquiv (isOrderEquiv_iff_zeroProfile_eq.mpr ⟨h₁, h₂, hprof⟩)
/-- `minModelDiam q T` is nondecreasing in `q` whenever `T` admits a `q`-model. -/
theorem minModelDiam_mono_order {m q q' : ℕ} {T : Fin m → ℝ} (hq : q' ≤ q)
    (hex : ∃ S : Fin m → ℤ, IsOrderModel q T S) : minModelDiam q' T ≤ minModelDiam q T := by
  obtain ⟨S, hS, hdiam⟩ := exists_isOrderModel_alphabetDiam_eq_minModelDiam hex
  exact hdiam ▸ minModelDiam_le (hS.mono_order hq)

/-- The universal model diameter `H_m(q)`. -/
noncomputable def universalModelDiam (m q : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ T : Fin m → ℝ, StrictMono T ∧ minModelDiam q T = d}
/-- Definitional unfolding of `universalModelDiam`. -/
theorem universalModelDiam_def (m q : ℕ) :
    universalModelDiam m q =
      sSup {d : ℕ | ∃ T : Fin m → ℝ, StrictMono T ∧ minModelDiam q T = d} := rfl
/-- Because `minModelDiam q T` depends only on `zeroProfile q T`, the set of minimum model
diameters is finite and bounded above. -/
theorem universalModelDiam_bddAbove (m q : ℕ) :
    BddAbove {d : ℕ | ∃ T : Fin m → ℝ, StrictMono T ∧ minModelDiam q T = d} := by
  classical
  let f : Set (Fin m → ℤ) → ℕ := fun P ↦
    if h : ∃ T : Fin m → ℝ, StrictMono T ∧ zeroProfile q T = P then minModelDiam q h.choose else 0
  refine ((finite_range_zeroProfile m q).image f).bddAbove.mono ?_
  rintro d ⟨T, hT, rfl⟩
  have hex : ∃ T' : Fin m → ℝ, StrictMono T' ∧ zeroProfile q T' = zeroProfile q T := ⟨T, hT, rfl⟩
  refine ⟨zeroProfile q T, ⟨T, rfl⟩, ?_⟩
  simp only [f, hex, ↓reduceDIte]
  exact minModelDiam_eq_of_zeroProfile_eq hex.choose_spec.1 hT hex.choose_spec.2
/-- Every strictly increasing `m`-alphabet satisfies `minModelDiam q T ≤ universalModelDiam m q`. -/
theorem minModelDiam_le_universalModelDiam {m q : ℕ} {T : Fin m → ℝ} (hT : StrictMono T) :
    minModelDiam q T ≤ universalModelDiam m q :=
  le_csSup (universalModelDiam_bddAbove m q) ⟨T, hT, rfl⟩
/-- Upper bound criterion for `universalModelDiam m q`. -/
theorem universalModelDiam_le {m q D : ℕ}
    (hle : ∀ T : Fin m → ℝ, StrictMono T → minModelDiam q T ≤ D) : universalModelDiam m q ≤ D := by
  refine csSup_le ⟨minModelDiam q (fun i : Fin m ↦ (i : ℝ)), _,
    fun i j hij ↦ Nat.cast_lt.mpr hij, rfl⟩ ?_
  rintro d ⟨T, hT, rfl⟩; exact hle T hT
/-- Some strictly increasing real `m`-alphabet attains `universalModelDiam m q`. -/
theorem exists_minModelDiam_eq_universalModelDiam (m q : ℕ) :
    ∃ T : Fin m → ℝ, StrictMono T ∧ minModelDiam q T = universalModelDiam m q := by
  have hne : {d : ℕ | ∃ T : Fin m → ℝ, StrictMono T ∧ minModelDiam q T = d}.Nonempty :=
    ⟨minModelDiam q (fun i : Fin m ↦ (i : ℝ)), _, fun i j hij ↦ Nat.cast_lt.mpr hij, rfl⟩
  exact Nat.sSup_mem hne (universalModelDiam_bddAbove m q)

/-- A strictly increasing real alphabet `T` has no short `q`-relation if only `0` vanishes. -/
def HasNoShortRel {m : ℕ} (q : ℕ) (T : Fin m → ℝ) : Prop :=
  StrictMono T ∧ ∀ δ : Fin m → ℤ, IsBalanced δ → balancedMass δ ≤ q → dotReal T δ = 0 → δ = 0
/-- Definitional unfolding of `HasNoShortRel`. -/
theorem hasNoShortRel_def {m : ℕ} (q : ℕ) (T : Fin m → ℝ) :
    HasNoShortRel q T = (StrictMono T ∧
      ∀ δ : Fin m → ℤ, IsBalanced δ → balancedMass δ ≤ q → dotReal T δ = 0 → δ = 0) := rfl
@[simp, grind =] theorem hasNoShortRel_iff {m : ℕ} {q : ℕ} {T : Fin m → ℝ} :
    HasNoShortRel q T ↔ StrictMono T ∧
      ∀ δ : Fin m → ℤ, IsBalanced δ → balancedMass δ ≤ q → dotReal T δ = 0 → δ = 0 := Iff.rfl
/-- A strictly increasing integer alphabet `S` has no short `q`-relation if only `0` vanishes. -/
def HasNoShortRelInt {m : ℕ} (q : ℕ) (S : Fin m → ℤ) : Prop :=
  StrictMono S ∧ ∀ δ : Fin m → ℤ, IsBalanced δ → balancedMass δ ≤ q → dotInt S δ = 0 → δ = 0
/-- Definitional unfolding of `HasNoShortRelInt`. -/
theorem hasNoShortRelInt_def {m : ℕ} (q : ℕ) (S : Fin m → ℤ) :
    HasNoShortRelInt q S = (StrictMono S ∧
      ∀ δ : Fin m → ℤ, IsBalanced δ → balancedMass δ ≤ q → dotInt S δ = 0 → δ = 0) := rfl
@[simp, grind =] theorem hasNoShortRelInt_iff {m : ℕ} {q : ℕ} {S : Fin m → ℤ} :
    HasNoShortRelInt q S ↔ StrictMono S ∧
      ∀ δ : Fin m → ℤ, IsBalanced δ → balancedMass δ ≤ q → dotInt S δ = 0 → δ = 0 := Iff.rfl
/-- `HasNoShortRelInt` coincides with `HasNoShortRel` on the real-cast alphabet. -/
theorem hasNoShortRelInt_iff_hasNoShortRel {m q : ℕ} (S : Fin m → ℤ) :
    HasNoShortRelInt q S ↔ HasNoShortRel q fun i ↦ (S i : ℝ) := by
  have hsm : StrictMono (fun i ↦ (S i : ℝ)) ↔ StrictMono S :=
    ⟨fun h _ _ hij ↦ Int.cast_lt.mp (h hij), fun h _ _ hij ↦ Int.cast_lt.mpr (h hij)⟩
  simp [hasNoShortRelInt_iff, hasNoShortRel_iff, hsm, dotReal_intCast_eq]
/-- When `T` has no short `q`-relation, `S` is a `q`-model of `T` iff `S` is relation-free. -/
theorem HasNoShortRel.isOrderModel_iff {m q : ℕ} {T : Fin m → ℝ} {S : Fin m → ℤ}
    (hT : HasNoShortRel q T) : IsOrderModel q T S ↔ HasNoShortRelInt q S :=
  ⟨fun hS ↦ ⟨hS.strictMono_int, fun δ hb hm hd ↦
      hT.2 δ hb hm ((isOrderModel_iff_int.mp hS).2.2 δ hb hm |>.mpr hd)⟩,
   fun hS ↦ isOrderModel_iff_int.mpr ⟨hT.1, hS.1, fun δ hb hm ↦
      ⟨fun h ↦ by simp [hT.2 δ hb hm h], fun h ↦ by simp [hS.2 δ hb hm h]⟩⟩⟩

end DiameterAndExtremals

end Papers.arxiv_2609_08915
