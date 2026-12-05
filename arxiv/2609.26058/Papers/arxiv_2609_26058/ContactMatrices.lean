module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht F. Verbeken, Vincent Ginis, "A proof
   of the Karpelevič theorem via invariant polygons", arXiv:2609.26058,
   https://arxiv.org/abs/2609.26058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26058.Defs
public import Papers.arxiv_2609_26058.SideAssignment
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Shift, Contact, Collapse, and Interchange Matrices

This module defines and develops the finite-dimensional matrix operators from Section 2.4 of
*A proof of the Karpelevič theorem via invariant polygons* (`arXiv:2609.26058`):

* `shiftMat`: the cyclic shift matrix `(C x)_r = x_{r + 1}`.
* `contactMat`: the bidiagonal contact matrix `(B(β) x)_i = β_i x_{i - 1} + (1 - β_i) x_i`.
* `collapseMat`: the idempotent vertex collapse matrix `E_i`.
* `interchangeMat`, `interchangeMatInv`: the local vertex-interchange matrix
  `S_i(t) = (1 - t) I + t E_i` and its explicit inverse for `t ≠ 1`, together with the
  commutation relation `interchangeMat_mul_shiftMat_pow` and contact eigenvalue relation
  `shiftMat_mul_contactMat_mulVec`.

All declarations live in `namespace Papers.arxiv_2609_26058` under standard Lean axioms.
-/

public section

open scoped ComplexConjugate Pointwise
open Matrix

namespace Papers.arxiv_2609_26058

private lemma fin_ofNat_succ (N : ℕ) [NeZero N] (k : ℕ) :
    Fin.ofNat N (k + 1) = Fin.ofNat N k + 1 := by
  rw [← finOfInt_natCast, Nat.cast_add, Nat.cast_one, finOfInt_add, finOfInt_natCast,
    finOfInt_one]

private lemma matrix_eq_of_mulVec_eq {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ)
    (h : ∀ x : Fin N → ℝ, A *ᵥ x = B *ᵥ x) : A = B := by
  classical
  ext r s; simpa [Matrix.mulVec_single] using congrFun (h (Pi.single s 1)) r

/-! ### Shift, Contact, Collapse, and Interchange Matrices -/

/-- The cyclic shift matrix `C` with `(C x)_r = x_{r + 1}`. -/
def shiftMat (N : ℕ) [NeZero N] : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun r s ↦ if s = r + 1 then 1 else 0

/-- Definitional unfolding of `shiftMat`. -/
theorem shiftMat_def (N : ℕ) [NeZero N] :
    shiftMat N = Matrix.of fun r s ↦ if s = r + 1 then 1 else 0 := by rfl

/-- Entry formula for `shiftMat`. -/
@[simp, grind =]
theorem shiftMat_apply (N : ℕ) [NeZero N] (r s : Fin N) :
    shiftMat N r s = if s = r + 1 then 1 else 0 := by rfl

/-- `shiftMat N` acts by cyclic index shift `(C x)_r = x_{r + 1}`. -/
@[simp, grind =]
theorem shiftMat_mulVec {N : ℕ} [NeZero N] {R : Type*} [CommSemiring R] [Algebra ℝ R]
    (x : Fin N → R) (r : Fin N) :
    ((shiftMat N).map (algebraMap ℝ R) *ᵥ x) r = x (r + 1) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, shiftMat_apply]
  rw [Finset.sum_eq_single (r + 1) (fun _ _ hs ↦ by simp [hs]) (by simp)]; simp

/-- Real-vector action of `shiftMat N`. -/
@[simp, grind =]
theorem shiftMat_mulVec_real {N : ℕ} [NeZero N] (x : Fin N → ℝ) (r : Fin N) :
    (shiftMat N *ᵥ x) r = x (r + 1) := by simpa using shiftMat_mulVec (R := ℝ) x r

/-- Power action `((C^k) x)_r = x_{r + k}`. -/
@[simp, grind =]
theorem shiftMat_pow_mulVec {N : ℕ} [NeZero N] {R : Type*} [CommSemiring R] [Algebra ℝ R]
    (k : ℕ) (x : Fin N → R) (r : Fin N) :
    (((shiftMat N) ^ k).map (algebraMap ℝ R) *ᵥ x) r = x (r + Fin.ofNat N k) := by
  induction k generalizing r with
  | zero => simp [Matrix.map_one]
  | succ k ih =>
    rw [pow_succ', Matrix.map_mul, ← Matrix.mulVec_mulVec, shiftMat_mulVec, ih (r + 1)]
    congr 1; rw [fin_ofNat_succ]; abel

/-- `shiftMat N` is row-stochastic. -/
theorem shiftMat_mem_rowStochastic (N : ℕ) [NeZero N] :
    shiftMat N ∈ Matrix.rowStochastic ℝ (Fin N) := by
  classical
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun r s ↦ by rw [shiftMat_apply]; split_ifs <;> norm_num, fun r ↦ ?_⟩
  rw [Finset.sum_eq_single (r + 1) (fun _ _ hs ↦ by simp [hs]) (by simp)]; simp

/-- The bidiagonal contact matrix `B(β)` with `(B(β) x)_i = β_i x_{i - 1} + (1 - β_i) x_i`. -/
def contactMat {N : ℕ} [NeZero N] (β : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ (if j = i - 1 then β i else 0) + (if j = i then 1 - β i else 0)

/-- Definitional unfolding of `contactMat`. -/
theorem contactMat_def {N : ℕ} [NeZero N] (β : Fin N → ℝ) :
    contactMat β = Matrix.of fun i j ↦
      (if j = i - 1 then β i else 0) + (if j = i then 1 - β i else 0) := by rfl

/-- Entry formula for `contactMat`. -/
@[simp, grind =]
theorem contactMat_apply {N : ℕ} [NeZero N] (β : Fin N → ℝ) (i j : Fin N) :
    contactMat β i j = (if j = i - 1 then β i else 0) + (if j = i then 1 - β i else 0) := by rfl

/-- Action of `contactMat β` on vectors over any `ℝ`-algebra. -/
@[simp, grind =]
theorem contactMat_mulVec {N : ℕ} [NeZero N] {R : Type*} [CommRing R] [Algebra ℝ R]
    (β : Fin N → ℝ) (x : Fin N → R) (i : Fin N) :
    ((contactMat β).map (algebraMap ℝ R) *ᵥ x) i =
      algebraMap ℝ R (β i) * x (i - 1) + algebraMap ℝ R (1 - β i) * x i := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, contactMat_apply, map_add, add_mul,
    Finset.sum_add_distrib]
  rw [Finset.sum_eq_single (i - 1) (fun _ _ hj ↦ by simp [hj]) (by simp),
    Finset.sum_eq_single i (fun _ _ hj ↦ by simp [hj]) (by simp)]
  simp

/-- Real-vector action of `contactMat β`. -/
@[simp, grind =]
theorem contactMat_mulVec_real {N : ℕ} [NeZero N] (β : Fin N → ℝ) (x : Fin N → ℝ) (i : Fin N) :
    (contactMat β *ᵥ x) i = β i * x (i - 1) + (1 - β i) * x i := by
  simpa using contactMat_mulVec (R := ℝ) β x i

/-- `contactMat β` is row-stochastic whenever `β i ∈ [0, 1]` for all `i`. -/
theorem contactMat_mem_rowStochastic {N : ℕ} [NeZero N] {β : Fin N → ℝ}
    (hβ : ∀ i : Fin N, 0 ≤ β i ∧ β i ≤ 1) :
    contactMat β ∈ Matrix.rowStochastic ℝ (Fin N) := by
  classical
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [contactMat_apply]; have h0 := (hβ i).1; have h1 := (hβ i).2; split_ifs <;> linarith
  · simp only [contactMat_apply, Finset.sum_add_distrib]
    rw [Finset.sum_eq_single (i - 1) (fun _ _ hj ↦ by simp [hj]) (by simp),
      Finset.sum_eq_single i (fun _ _ hj ↦ by simp [hj]) (by simp)]
    simp

/-- The idempotent collapse matrix `E_i` copying coordinate `i - 1` into coordinate `i`. -/
def collapseMat {N : ℕ} [NeZero N] (i : Fin N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun r s ↦
    if r = i then (if s = i - 1 then 1 else 0) else (if s = r then 1 else 0)

/-- Definitional unfolding of `collapseMat`. -/
theorem collapseMat_def {N : ℕ} [NeZero N] (i : Fin N) :
    collapseMat i = Matrix.of fun r s ↦
      if r = i then (if s = i - 1 then 1 else 0) else (if s = r then 1 else 0) := by rfl

/-- Entry formula for `collapseMat`. -/
@[simp, grind =]
theorem collapseMat_apply {N : ℕ} [NeZero N] (i r s : Fin N) :
    collapseMat i r s =
      if r = i then (if s = i - 1 then 1 else 0) else (if s = r then 1 else 0) := by rfl

/-- Vector action of `collapseMat i`. -/
@[simp, grind =]
theorem collapseMat_mulVec {N : ℕ} [NeZero N] {R : Type*} [CommSemiring R] [Algebra ℝ R]
    (i : Fin N) (x : Fin N → R) (r : Fin N) :
    ((collapseMat i).map (algebraMap ℝ R) *ᵥ x) r = if r = i then x (i - 1) else x r := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, collapseMat_apply]
  split_ifs
  · rw [Finset.sum_eq_single (i - 1) (fun _ _ hs ↦ by simp [hs]) (by simp)]; simp
  · rw [Finset.sum_eq_single r (fun _ _ hs ↦ by simp [hs]) (by simp)]; simp

/-- `collapseMat i` is idempotent: `E_i * E_i = E_i`. -/
@[simp, grind =]
theorem collapseMat_mul_self {N : ℕ} [NeZero N] (i : Fin N) :
    collapseMat i * collapseMat i = collapseMat i := by
  classical
  ext r s; rw [Matrix.mul_apply]
  by_cases hr : r = i
  · subst hr; rw [Finset.sum_eq_single (r - 1) (fun _ _ hk ↦ by simp [hk]) (by simp)]
    by_cases h1 : r - 1 = r <;> simp [h1]
  · rw [Finset.sum_eq_single r (fun _ _ hk ↦ by simp [hr, hk]) (by simp)]; simp [hr]

/-- `collapseMat i` is row-stochastic. -/
theorem collapseMat_mem_rowStochastic {N : ℕ} [NeZero N] (i : Fin N) :
    collapseMat i ∈ Matrix.rowStochastic ℝ (Fin N) := by
  classical
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun r s ↦ by rw [collapseMat_apply]; split_ifs <;> norm_num, fun r ↦ ?_⟩
  by_cases hr : r = i
  · subst hr; rw [Finset.sum_eq_single (r - 1) (fun _ _ hs ↦ by simp [hs]) (by simp)]; simp
  · rw [Finset.sum_eq_single r (fun _ _ hs ↦ by simp [hr, hs]) (by simp)]; simp [hr]

/-- The local vertex-interchange matrix `S_i(t) = (1 - t) I + t E_i`. -/
def interchangeMat {N : ℕ} [NeZero N] (i : Fin N) (t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 - t) • (1 : Matrix (Fin N) (Fin N) ℝ) + t • collapseMat i

/-- Definitional unfolding of `interchangeMat`. -/
theorem interchangeMat_def {N : ℕ} [NeZero N] (i : Fin N) (t : ℝ) :
    interchangeMat i t = (1 - t) • (1 : Matrix (Fin N) (Fin N) ℝ) + t • collapseMat i := by rfl

/-- Entry formula for `interchangeMat`. -/
@[simp, grind =]
theorem interchangeMat_apply {N : ℕ} [NeZero N] (i : Fin N) (t : ℝ) (r s : Fin N) :
    interchangeMat i t r s =
      (1 - t) * (if r = s then 1 else 0) + t * collapseMat i r s := by
  simp [interchangeMat_def, Matrix.one_apply]

/-- Vector action of `interchangeMat i t` over any `ℝ`-algebra. -/
@[simp, grind =]
theorem interchangeMat_mulVec {N : ℕ} [NeZero N] {R : Type*} [CommRing R] [Algebra ℝ R]
    (i : Fin N) (t : ℝ) (x : Fin N → R) (r : Fin N) :
    ((interchangeMat i t).map (algebraMap ℝ R) *ᵥ x) r =
      if r = i then algebraMap ℝ R t * x (i - 1) + algebraMap ℝ R (1 - t) * x i else x r := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, interchangeMat_apply, map_add, map_mul,
    add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  have h1 : ∑ s : Fin N, algebraMap ℝ R (if r = s then 1 else 0) * x s = x r := by
    rw [Finset.sum_eq_single r (fun _ _ hs ↦ by simp [hs.symm]) (by simp)]; simp
  have h2 : ∑ s : Fin N, algebraMap ℝ R (collapseMat i r s) * x s =
      if r = i then x (i - 1) else x r := by
    simpa [Matrix.mulVec, dotProduct, Matrix.map_apply] using collapseMat_mulVec (R := R) i x r
  rw [h1, h2]
  split_ifs with hr
  · subst hr; ring
  · rw [← add_mul, ← map_add, sub_add_cancel, map_one, one_mul]

/-- Real-vector action of `interchangeMat i t`. -/
@[simp, grind =]
theorem interchangeMat_mulVec_real {N : ℕ} [NeZero N] (i : Fin N) (t : ℝ)
    (x : Fin N → ℝ) (r : Fin N) :
    (interchangeMat i t *ᵥ x) r = if r = i then t * x (i - 1) + (1 - t) * x i else x r := by
  simpa using interchangeMat_mulVec (R := ℝ) i t x r

/-- `interchangeMat i t` is row-stochastic for `t ∈ [0, 1]`. -/
theorem interchangeMat_mem_rowStochastic {N : ℕ} [NeZero N] (i : Fin N) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    interchangeMat i t ∈ Matrix.rowStochastic ℝ (Fin N) := by
  have h1 := (Matrix.rowStochastic ℝ (Fin N)).one_mem
  have hE := collapseMat_mem_rowStochastic i
  rw [Matrix.mem_rowStochastic_iff_sum] at h1 hE ⊢
  refine ⟨fun r s ↦ ?_, fun r ↦ ?_⟩
  · rw [interchangeMat_def, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
      smul_eq_mul]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (h1.1 r s)) (mul_nonneg ht0 (hE.1 r s))
  · simp only [interchangeMat_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, h1.2 r, hE.2 r]; ring

/-- Explicit inverse `(I - t E_i) / (1 - t)` of `interchangeMat i t` for `t ≠ 1`. -/
noncomputable def interchangeMatInv {N : ℕ} [NeZero N] (i : Fin N) (t : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  (1 - t)⁻¹ • ((1 : Matrix (Fin N) (Fin N) ℝ) - t • collapseMat i)

/-- Definitional unfolding of `interchangeMatInv`. -/
theorem interchangeMatInv_def {N : ℕ} [NeZero N] (i : Fin N) (t : ℝ) :
    interchangeMatInv i t =
      (1 - t)⁻¹ • ((1 : Matrix (Fin N) (Fin N) ℝ) - t • collapseMat i) := by rfl

/-- Right-inverse identity `S_i(t) * S_i(t)⁻¹ = 1` for `t ≠ 1`. -/
theorem interchangeMat_mul_inv {N : ℕ} [NeZero N] (i : Fin N) {t : ℝ} (ht : t ≠ 1) :
    interchangeMat i t * interchangeMatInv i t = 1 := by
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht.symm
  rw [interchangeMat_def, interchangeMatInv_def, Matrix.mul_smul, add_mul, mul_sub, mul_sub,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, collapseMat_mul_self]
  have hcancel : (1 - t) • (1 : Matrix (Fin N) (Fin N) ℝ) - (1 - t) • (t • collapseMat i) +
      (t • collapseMat i - t • (t • collapseMat i)) =
      (1 - t) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    ext r s; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hcancel, smul_smul, inv_mul_cancel₀ h1t, one_smul]

/-- Left-inverse identity `S_i(t)⁻¹ * S_i(t) = 1` for `t ≠ 1`. -/
theorem inv_mul_interchangeMat {N : ℕ} [NeZero N] (i : Fin N) {t : ℝ} (ht : t ≠ 1) :
    interchangeMatInv i t * interchangeMat i t = 1 := by
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht.symm
  rw [interchangeMat_def, interchangeMatInv_def, Matrix.smul_mul, sub_mul, mul_add, mul_add,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, collapseMat_mul_self]
  have hcancel : (1 - t) • (1 : Matrix (Fin N) (Fin N) ℝ) + t • collapseMat i -
      (t • ((1 - t) • collapseMat i) + t • (t • collapseMat i)) =
      (1 - t) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    ext r s; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hcancel, smul_smul, inv_mul_cancel₀ h1t, one_smul]

/-- `interchangeMat i t` is a unit whenever `t ≠ 1`. -/
theorem isUnit_interchangeMat {N : ℕ} [NeZero N] (i : Fin N) {t : ℝ} (ht : t ≠ 1) :
    IsUnit (interchangeMat i t) :=
  ⟨⟨interchangeMat i t, interchangeMatInv i t, interchangeMat_mul_inv i ht,
    inv_mul_interchangeMat i ht⟩, rfl⟩

/-- Commutation relation `S_i(t) * C^κ = C^κ * S_{i + κ}(t)`. -/
theorem interchangeMat_mul_shiftMat_pow {N : ℕ} [NeZero N] (i : Fin N) (t : ℝ) (κ : ℕ) :
    interchangeMat i t * shiftMat N ^ κ =
      shiftMat N ^ κ * interchangeMat (i + Fin.ofNat N κ) t := by
  apply matrix_eq_of_mulVec_eq; intro x; ext r
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, interchangeMat_mulVec_real]
  have hp : ∀ (y : Fin N → ℝ) (m : Fin N), (shiftMat N ^ κ *ᵥ y) m = y (m + Fin.ofNat N κ) :=
    fun y m ↦ by simpa using shiftMat_pow_mulVec (R := ℝ) κ y m
  rw [hp x (i - 1), hp x i, hp x r, hp _ r, interchangeMat_mulVec_real]
  by_cases hr : r = i
  · subst hr; simp only [↓reduceIte]; congr 2; rw [sub_add_eq_add_sub]
  · simp [hr]

/-- Contact identities in matrix form: `(C^κ B(β)) v = ζ' v`. -/
theorem shiftMat_mul_contactMat_mulVec {N : ℕ} [NeZero N] {ζ' : ℂ} {κ : ℕ}
    {poly : Polygon ℂ N} {β : Fin N → ℝ}
    (hcontacts : ∀ i : Fin N,
      ζ' * poly (i - Fin.ofNat N κ) = β i • poly (i - 1) + (1 - β i) • poly i) :
    (((shiftMat N) ^ κ * contactMat β).map Complex.ofReal) *ᵥ poly.vertices =
      ζ' • poly.vertices := by
  ext r
  change ((((shiftMat N) ^ κ * contactMat β).map (algebraMap ℝ ℂ)) *ᵥ poly.vertices) r =
    ζ' * poly r
  rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, shiftMat_pow_mulVec, contactMat_mulVec]
  have hc := hcontacts (r + Fin.ofNat N κ); rw [add_sub_cancel_right] at hc
  simpa [Complex.real_smul] using hc.symm

end Papers.arxiv_2609_26058
