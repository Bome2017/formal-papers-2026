module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Cao, Houshan Fu, "Characteristic
   quasi-polynomials of truncated arrangements", arXiv:2601.02912,
   https://arxiv.org/abs/2601.02912v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_02912.ElementaryDivisors

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.QuotientGroup

/-!
# Modular Linear Systems, Solvability, Solution Counting, and Surjectivity

Develops the theory of linear systems over `ZMod q` for Sections 2.1, 2.2, and 3.2 of Ying Cao
and Houshan Fu, *Characteristic quasi-polynomials of truncated arrangements* (`arXiv:2601.02912v1`,
`Manuscript.tex`, lines 277--305, 386--399, 417--444, and
929--984):
- Modular solution sets `modSolSet q M c` (`V_q(M, c)`), translation bijections, and unimodular
  invariance.
- Modulo-`q` invariant factors `modInvFactor`, proper invariant factor count `modInvFactorCount`,
  existence and uniqueness of the diagonal normal form over `ZMod q` (`\label{eq:invariant factor}`,
  KTT Proposition 2.1), and the KTT solvability criterion (`\label{Solvable}`, Lemma 2.1).
- Exact solution-counting formula for `V_q(M, c)` (`\label{Compute}`, Lemma 2.2).
- Coordinatewise modular projection `modReduceVec p q` (`\pi_q`), restricted map
  `modReduceSolMap p q M c`, and the surjectivity criterion (`\label{lem:surjective modular map}`,
  Lemma 3.11).

All proofs rely solely on standard Lean axioms.

Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2601_02912

open Matrix

/-! ### 1. Modular Solution Sets `V_q(M, c)` (`Manuscript.tex`, lines 277--305, 396--399) -/

section ModSolSet

/-- The solution set `V_q(M, c) = {x ∈ (ZMod q)^n | [M]_q x = [c]_q}` of an integer linear system
modulo `q`. -/
def modSolSet {m n : ℕ} (q : ℕ) (M : Matrix (Fin m) (Fin n) ℤ) (c : Fin m → ℤ) :
    Set (Fin n → ZMod q) :=
  {x | Matrix.modMulVec q M x = Matrix.intCastVecHom (Fin m) q c}

/-- Definitional equation for `modSolSet`. -/
theorem modSolSet_def {m n : ℕ} (q : ℕ) (M : Matrix (Fin m) (Fin n) ℤ) (c : Fin m → ℤ) :
    modSolSet q M c = {x | Matrix.modMulVec q M x = Matrix.intCastVecHom (Fin m) q c} := by
  rfl

/-- Membership characterization for `modSolSet q M c`. -/
@[simp, grind =]
theorem mem_modSolSet_iff {m n q : ℕ} {M : Matrix (Fin m) (Fin n) ℤ} {c : Fin m → ℤ}
    {x : Fin n → ZMod q} :
    x ∈ modSolSet q M c ↔ Matrix.modMulVec q M x = Matrix.intCastVecHom (Fin m) q c := by
  rfl

/-- Membership characterization for the homogeneous modular solution set `modSolSet q M 0`. -/
theorem mem_modSolSet_zero_iff {m n q : ℕ} {M : Matrix (Fin m) (Fin n) ℤ}
    {x : Fin n → ZMod q} : x ∈ modSolSet q M 0 ↔ Matrix.modMulVec q M x = 0 := by
  simp

/-- The zero vector belongs to `modSolSet q M 0`. -/
theorem zero_mem_modSolSet_zero {m n : ℕ} (q : ℕ) (M : Matrix (Fin m) (Fin n) ℤ) :
    (0 : Fin n → ZMod q) ∈ modSolSet q M 0 := by
  simp

/-- `modSolSet q M c` is nonempty if and only if the modulo-`q` reduction of `c` belongs to the
modulo-`q` column subgroup `Matrix.modSubgroup q M`. -/
theorem modSolSet_nonempty_iff {m n : ℕ} (q : ℕ) (M : Matrix (Fin m) (Fin n) ℤ)
    (c : Fin m → ℤ) :
    (modSolSet q M c).Nonempty ↔ Matrix.intCastVecHom (Fin m) q c ∈ Matrix.modSubgroup q M := by
  simp [Set.Nonempty, Matrix.mem_modSubgroup_iff]

/-- `modSolSet q M c` is empty if and only if the modulo-`q` reduction of `c` does not belong to
`Matrix.modSubgroup q M`. -/
theorem modSolSet_eq_empty_iff {m n : ℕ} (q : ℕ) (M : Matrix (Fin m) (Fin n) ℤ)
    (c : Fin m → ℤ) :
    modSolSet q M c = ∅ ↔ Matrix.intCastVecHom (Fin m) q c ∉ Matrix.modSubgroup q M := by
  rw [← Set.not_nonempty_iff_eq_empty, modSolSet_nonempty_iff]

/-- Translation by a particular solution `x₀ ∈ modSolSet q M c` identifies `modSolSet q M c`
with the homogeneous solution set `modSolSet q M 0` via `x ↦ x - x₀`. -/
def modSolSetTranslateEquiv {m n q : ℕ} {M : Matrix (Fin m) (Fin n) ℤ} {c : Fin m → ℤ}
    {x₀ : Fin n → ZMod q} (hx₀ : x₀ ∈ modSolSet q M c) :
    modSolSet q M c ≃ modSolSet q M 0 where
  toFun x := ⟨x.1 - x₀, by
    rw [mem_modSolSet_zero_iff, map_sub, mem_modSolSet_iff.mp x.2,
      mem_modSolSet_iff.mp hx₀, sub_self]⟩
  invFun y := ⟨y.1 + x₀, by
    rw [mem_modSolSet_iff, map_add, mem_modSolSet_zero_iff.mp y.2, zero_add,
      mem_modSolSet_iff.mp hx₀]⟩
  left_inv x := Subtype.ext (sub_add_cancel x.1 x₀)
  right_inv y := Subtype.ext (add_sub_cancel_right y.1 x₀)

/-- Underlying vector of `modSolSetTranslateEquiv hx₀ x`. -/
@[simp, grind =]
theorem coe_modSolSetTranslateEquiv_apply {m n q : ℕ} {M : Matrix (Fin m) (Fin n) ℤ}
    {c : Fin m → ℤ} {x₀ : Fin n → ZMod q} (hx₀ : x₀ ∈ modSolSet q M c)
    (x : modSolSet q M c) :
    (modSolSetTranslateEquiv hx₀ x : Fin n → ZMod q) = x.1 - x₀ := by
  rfl

/-- Underlying vector of `(modSolSetTranslateEquiv hx₀).symm y`. -/
@[simp, grind =]
theorem coe_modSolSetTranslateEquiv_symm_apply {m n q : ℕ} {M : Matrix (Fin m) (Fin n) ℤ}
    {c : Fin m → ℤ} {x₀ : Fin n → ZMod q} (hx₀ : x₀ ∈ modSolSet q M c)
    (y : modSolSet q M 0) :
    ((modSolSetTranslateEquiv hx₀).symm y : Fin n → ZMod q) = y.1 + x₀ := by
  rfl

/-- When `x₀ ∈ modSolSet q M c`, `modSolSet q M c` has the same `Nat.card` as `modSolSet q M 0`.
-/
theorem natCard_modSolSet_eq_zero_of_mem {m n q : ℕ} {M : Matrix (Fin m) (Fin n) ℤ}
    {c : Fin m → ℤ} {x₀ : Fin n → ZMod q} (hx₀ : x₀ ∈ modSolSet q M c) :
    Nat.card (modSolSet q M c) = Nat.card (modSolSet q M 0) :=
  Nat.card_congr (modSolSetTranslateEquiv hx₀)

private lemma modMulVec_unit_injective {k : ℕ} (q : ℕ) (P : GL (Fin k) ℤ) :
    Function.Injective (Matrix.modMulVec q (P : Matrix (Fin k) (Fin k) ℤ)) := by
  intro x y hxy
  have hinv := congrArg (Matrix.modMulVec q (↑P⁻¹ : Matrix (Fin k) (Fin k) ℤ)) hxy
  rwa [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← Matrix.modMulVec_mul,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.modMulVec_one,
    AddMonoidHom.id_apply, AddMonoidHom.id_apply] at hinv

/-- Left multiplication of both `M` and `c` by a unimodular matrix `P : GL (Fin m) ℤ` leaves
`modSolSet` unchanged. -/
theorem modSolSet_unit_mul {m n : ℕ} (q : ℕ) (P : GL (Fin m) ℤ) (M : Matrix (Fin m) (Fin n) ℤ)
    (c : Fin m → ℤ) :
    modSolSet q ((P : Matrix (Fin m) (Fin m) ℤ) * M)
      ((P : Matrix (Fin m) (Fin m) ℤ) *ᵥ c) = modSolSet q M c := by
  ext x
  rw [mem_modSolSet_iff, mem_modSolSet_iff, Matrix.modMulVec_mul, AddMonoidHom.comp_apply,
    ← Matrix.modMulVec_intCastVecHom]
  exact (modMulVec_unit_injective q P).eq_iff

/-- Left multiplication of `M` by `P : GL (Fin m) ℤ` leaves the homogeneous solution set
`modSolSet q M 0` unchanged. -/
@[simp]
theorem modSolSet_unit_mul_zero {m n : ℕ} (q : ℕ) (P : GL (Fin m) ℤ)
    (M : Matrix (Fin m) (Fin n) ℤ) :
    modSolSet q ((P : Matrix (Fin m) (Fin m) ℤ) * M) 0 = modSolSet q M 0 := by
  simpa using modSolSet_unit_mul q P M 0

/-- Right multiplication of `M` by a unimodular matrix `Q : GL (Fin n) ℤ` induces a bijection
`modSolSet q (M * Q) c ≃ modSolSet q M c` via `Matrix.modMulVec q Q`. -/
def modSolSetMulUnitEquiv {m n : ℕ} (q : ℕ) (M : Matrix (Fin m) (Fin n) ℤ)
    (Q : GL (Fin n) ℤ) (c : Fin m → ℤ) :
    modSolSet q (M * (Q : Matrix (Fin n) (Fin n) ℤ)) c ≃ modSolSet q M c where
  toFun x := ⟨Matrix.modMulVec q (Q : Matrix (Fin n) (Fin n) ℤ) x.1, by
    rw [mem_modSolSet_iff]
    have hx := mem_modSolSet_iff.mp x.2
    rwa [Matrix.modMulVec_mul, AddMonoidHom.comp_apply] at hx⟩
  invFun y := ⟨Matrix.modMulVec q (↑Q⁻¹ : Matrix (Fin n) (Fin n) ℤ) y.1, by
    rw [mem_modSolSet_iff, ← AddMonoidHom.comp_apply, ← Matrix.modMulVec_mul, Matrix.mul_assoc,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
    exact mem_modSolSet_iff.mp y.2⟩
  left_inv x := Subtype.ext <| by
    dsimp only
    rw [← AddMonoidHom.comp_apply, ← Matrix.modMulVec_mul, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Matrix.modMulVec_one, AddMonoidHom.id_apply]
  right_inv y := Subtype.ext <| by
    dsimp only
    rw [← AddMonoidHom.comp_apply, ← Matrix.modMulVec_mul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Matrix.modMulVec_one, AddMonoidHom.id_apply]

/-- Underlying vector of `modSolSetMulUnitEquiv q M Q c x`. -/
@[simp, grind =]
theorem coe_modSolSetMulUnitEquiv_apply {m n : ℕ} (q : ℕ) (M : Matrix (Fin m) (Fin n) ℤ)
    (Q : GL (Fin n) ℤ) (c : Fin m → ℤ)
    (x : modSolSet q (M * (Q : Matrix (Fin n) (Fin n) ℤ)) c) :
    (modSolSetMulUnitEquiv q M Q c x : Fin n → ZMod q) =
      Matrix.modMulVec q (Q : Matrix (Fin n) (Fin n) ℤ) x.1 := by
  rfl

/-- Underlying vector of `(modSolSetMulUnitEquiv q M Q c).symm y`. -/
@[simp, grind =]
theorem coe_modSolSetMulUnitEquiv_symm_apply {m n : ℕ} (q : ℕ) (M : Matrix (Fin m) (Fin n) ℤ)
    (Q : GL (Fin n) ℤ) (c : Fin m → ℤ) (y : modSolSet q M c) :
    ((modSolSetMulUnitEquiv q M Q c).symm y : Fin n → ZMod q) =
      Matrix.modMulVec q (↑Q⁻¹ : Matrix (Fin n) (Fin n) ℤ) y.1 := by
  rfl

/-- Right multiplication of `M` by `Q : GL (Fin n) ℤ` preserves `Nat.card (modSolSet q M c)`. -/
theorem natCard_modSolSet_mul_unit {m n : ℕ} (q : ℕ) (M : Matrix (Fin m) (Fin n) ℤ)
    (Q : GL (Fin n) ℤ) (c : Fin m → ℤ) :
    Nat.card (modSolSet q (M * (Q : Matrix (Fin n) (Fin n) ℤ)) c) =
      Nat.card (modSolSet q M c) :=
  Nat.card_congr (modSolSetMulUnitEquiv q M Q c)

end ModSolSet

/-! ### 2. Modulo-`q` Invariant Factors and KTT Solvability (`Manuscript.tex`, lines 386--399) -/

section ModInvariantFactors

/-- The `i`-th (`0`-indexed) modulo-`q` invariant factor `gcd(q, |d_i(M)|)` of an integer matrix
`M` (evaluating to `q` for `intRank M ≤ i`, where `invFactor M i = 0`). -/
noncomputable def modInvFactor {m n : ℕ} (q : ℕ) (M : Matrix (Fin m) (Fin n) ℤ) (i : ℕ) : ℕ :=
  Nat.gcd q (invFactor M i).natAbs

/-- Definitional equation for `modInvFactor`. -/
theorem modInvFactor_def {m n : ℕ} (q : ℕ) (M : Matrix (Fin m) (Fin n) ℤ) (i : ℕ) :
    modInvFactor q M i = Nat.gcd q (invFactor M i).natAbs := by
  rfl

/-- Number of proper (`< q`) modulo-`q` invariant factors of `M`, i.e., indices `i < intRank M`
such that `(q : ℤ)` does not divide `invFactor M i`. -/
noncomputable def modInvFactorCount {m n : ℕ} (q : ℕ) (M : Matrix (Fin m) (Fin n) ℤ) : ℕ :=
  ((Finset.range (intRank M)).filter fun i ↦ ¬ ((q : ℤ) ∣ invFactor M i)).card

/-- Definitional equation for `modInvFactorCount`. -/
theorem modInvFactorCount_def {m n : ℕ} (q : ℕ) (M : Matrix (Fin m) (Fin n) ℤ) :
    modInvFactorCount q M =
      ((Finset.range (intRank M)).filter fun i ↦ ¬ ((q : ℤ) ∣ invFactor M i)).card := by
  rfl

/-- For `0 < q`, every `modInvFactor q M i` is strictly positive. -/
theorem modInvFactor_pos {m n q : ℕ} (hq : 0 < q) (M : Matrix (Fin m) (Fin n) ℤ) (i : ℕ) :
    0 < modInvFactor q M i :=
  Nat.gcd_pos_of_pos_left _ hq

/-- Every `modInvFactor q M i` divides `q`. -/
theorem modInvFactor_dvd_left {m n : ℕ} (q : ℕ) (M : Matrix (Fin m) (Fin n) ℤ) (i : ℕ) :
    modInvFactor q M i ∣ q :=
  Nat.gcd_dvd_left q (invFactor M i).natAbs

/-- The sequence `modInvFactor q M` forms a divisibility chain: `i ≤ j` implies
`modInvFactor q M i ∣ modInvFactor q M j`. -/
theorem modInvFactor_dvd {m n : ℕ} (q : ℕ) (M : Matrix (Fin m) (Fin n) ℤ) {i j : ℕ}
    (hij : i ≤ j) : modInvFactor q M i ∣ modInvFactor q M j :=
  Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    ((Nat.gcd_dvd_right _ _).trans (Int.natAbs_dvd_natAbs.mpr (invFactor_dvd M hij)))

/-- For `intRank M ≤ i`, `modInvFactor q M i = q`. -/
@[simp]
theorem modInvFactor_of_ge_intRank {m n : ℕ} (q : ℕ) (M : Matrix (Fin m) (Fin n) ℤ) {i : ℕ}
    (hi : intRank M ≤ i) : modInvFactor q M i = q := by
  simp [modInvFactor_def, invFactor_eq_zero_of_ge M hi]

/-- `modInvFactorCount q M` is at most `intRank M`. -/
theorem modInvFactorCount_le_intRank {m n : ℕ} (q : ℕ) (M : Matrix (Fin m) (Fin n) ℤ) :
    modInvFactorCount q M ≤ intRank M := by
  simpa [modInvFactorCount_def] using
    Finset.card_filter_le (Finset.range (intRank M)) (fun i ↦ ¬ ((q : ℤ) ∣ invFactor M i))

/-- `modInvFactorCount q M` is at most the row count `m`. -/
theorem modInvFactorCount_le_left {m n : ℕ} (q : ℕ) (M : Matrix (Fin m) (Fin n) ℤ) :
    modInvFactorCount q M ≤ m :=
  (modInvFactorCount_le_intRank q M).trans (intRank_le_left M)

/-- `modInvFactorCount q M` is at most the column count `n`. -/
theorem modInvFactorCount_le_right {m n : ℕ} (q : ℕ) (M : Matrix (Fin m) (Fin n) ℤ) :
    modInvFactorCount q M ≤ n :=
  (modInvFactorCount_le_intRank q M).trans (intRank_le_right M)

private lemma filter_not_dvd_invFactor_eq_range {m n : ℕ} (q : ℕ)
    (M : Matrix (Fin m) (Fin n) ℤ) :
    ((Finset.range (intRank M)).filter fun i ↦ ¬ ((q : ℤ) ∣ invFactor M i)) =
      Finset.range (modInvFactorCount q M) := by
  let S := (Finset.range (intRank M)).filter fun i ↦ ¬ ((q : ℤ) ∣ invFactor M i)
  suffices hsub : ∀ i ∈ S, ∀ j < i, j ∈ S by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      rw [Finset.mem_range]
      by_contra hge
      have hle : Finset.range (i + 1) ⊆ S := fun k hk ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hk) with hlt | rfl
        · exact hsub i hi k hlt
        · exact hi
      have hcard := Finset.card_le_card hle
      rw [Finset.card_range, ← modInvFactorCount_def] at hcard
      omega
    · rw [Finset.card_range, modInvFactorCount_def]
  intro i hi j hji
  rw [Finset.mem_filter, Finset.mem_range] at hi ⊢
  exact ⟨lt_trans hji hi.1, fun hdvd ↦ hi.2 (hdvd.trans (invFactor_dvd M hji.le))⟩

/-- An index `i` is strictly below `modInvFactorCount q M` if and only if `(q : ℤ)` does not
divide `invFactor M i`. -/
theorem lt_modInvFactorCount_iff {m n : ℕ} (q : ℕ) (M : Matrix (Fin m) (Fin n) ℤ) (i : ℕ) :
    i < modInvFactorCount q M ↔ ¬ ((q : ℤ) ∣ invFactor M i) := by
  rw [← Finset.mem_range, ← filter_not_dvd_invFactor_eq_range q M, Finset.mem_filter,
    Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun hndvd ↦ ⟨?_, hndvd⟩⟩
  by_contra hge
  exact hndvd (by rw [invFactor_eq_zero_of_ge M (Nat.le_of_not_lt hge)]; exact dvd_zero _)

/-- `modInvFactor q M i = q` if and only if `(q : ℤ) ∣ invFactor M i`. -/
theorem modInvFactor_eq_self_iff_dvd {m n : ℕ} (q : ℕ) (M : Matrix (Fin m) (Fin n) ℤ) (i : ℕ) :
    modInvFactor q M i = q ↔ (q : ℤ) ∣ invFactor M i := by
  rw [modInvFactor_def, Nat.gcd_eq_left_iff_dvd, ← Int.natCast_dvd]

/-- `modInvFactor q M i = q` if and only if `modInvFactorCount q M ≤ i`. -/
theorem modInvFactor_eq_self_iff {m n : ℕ} (q : ℕ) (M : Matrix (Fin m) (Fin n) ℤ) (i : ℕ) :
    modInvFactor q M i = q ↔ modInvFactorCount q M ≤ i := by
  rw [modInvFactor_eq_self_iff_dvd, ← not_lt, lt_modInvFactorCount_iff, Classical.not_not]

/-- For `0 < q`, `modInvFactor q M i < q` if and only if `i < modInvFactorCount q M`. -/
theorem modInvFactor_lt_iff {m n q : ℕ} (hq : 0 < q) (M : Matrix (Fin m) (Fin n) ℤ) (i : ℕ) :
    modInvFactor q M i < q ↔ i < modInvFactorCount q M := by
  have hle : modInvFactor q M i ≤ q := Nat.le_of_dvd hq (modInvFactor_dvd_left q M i)
  rw [lt_iff_le_and_ne, and_iff_right hle, Ne, modInvFactor_eq_self_iff, not_le]

/-- For `modInvFactorCount q M ≤ i`, `(modInvFactor q M i : ZMod q) = 0`. -/
theorem natCast_modInvFactor_eq_zero_of_ge {m n : ℕ} (q : ℕ) (M : Matrix (Fin m) (Fin n) ℤ)
    {i : ℕ} (hi : modInvFactorCount q M ≤ i) : (modInvFactor q M i : ZMod q) = 0 := by
  rw [(modInvFactor_eq_self_iff q M i).mpr hi, ZMod.natCast_self]

/-- Block-diagonal extension `diag(U, 1) ∈ GL (Fin (n + 1)) ℤ` of `U ∈ GL (Fin n) ℤ`. -/
private def snocGL {n : ℕ} (U : GL (Fin n) ℤ) : GL (Fin (n + 1)) ℤ := by
  let f : GL (Fin n) ℤ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := fun W ↦
    Matrix.of fun i j ↦
      Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0) j)
        (fun i₀ ↦ Fin.lastCases 0 (fun j₀ ↦ (W : Matrix (Fin n) (Fin n) ℤ) i₀ j₀) j) i
  have hmul : ∀ W₁ W₂ : GL (Fin n) ℤ, f W₁ * f W₂ = f (W₁ * W₂) := fun W₁ W₂ ↦ by
    ext i j
    simp only [f, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_castSucc, Units.val_mul]
    refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j <;>
      simp [Fin.lastCases_last, Fin.lastCases_castSucc]
  have hone : f 1 = 1 := by
    ext i j
    refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · simp [f]
    · simp [f, Matrix.one_apply, Fin.ext_iff, j₀.isLt.ne']
    · simp [f, Matrix.one_apply, Fin.ext_iff, i₀.isLt.ne]
    · simp [f, Matrix.one_apply, Fin.ext_iff]
  exact
    { val := f U
      inv := f U⁻¹
      val_inv := by rw [hmul, mul_inv_cancel, hone]
      inv_val := by rw [hmul, inv_mul_cancel, hone] }

private lemma snocCol_mul_snocGL {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (c : Fin m → ℤ)
    (U : GL (Fin n) ℤ) :
    snocCol M c * (snocGL U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) =
      snocCol (M * (U : Matrix (Fin n) (Fin n) ℤ)) c := by
  ext i j
  simp only [snocGL, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_castSucc,
    snocCol_apply_castSucc, snocCol_apply_last, Fin.lastCases_last, Fin.lastCases_castSucc]
  refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j <;>
    simp [Fin.lastCases_last, Fin.lastCases_castSucc, Matrix.mul_apply]

/-- Right multiplication of `M` by `U : GL (Fin n) ℤ` preserves `intRank (snocCol M c)`. -/
@[simp]
theorem intRank_snocCol_mul_unit {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (U : GL (Fin n) ℤ)
    (c : Fin m → ℤ) :
    intRank (snocCol (M * (U : Matrix (Fin n) (Fin n) ℤ)) c) = intRank (snocCol M c) := by
  rw [← snocCol_mul_snocGL]
  simpa using intRank_unit_mul_unit (1 : GL (Fin m) ℤ) (snocCol M c) (snocGL U)

/-- Right multiplication of `M` by `U : GL (Fin n) ℤ` preserves all invariant factors of
`snocCol M c`. -/
@[simp]
theorem invFactor_snocCol_mul_unit {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (U : GL (Fin n) ℤ)
    (c : Fin m → ℤ) (i : ℕ) :
    invFactor (snocCol (M * (U : Matrix (Fin n) (Fin n) ℤ)) c) i = invFactor (snocCol M c) i := by
  rw [← snocCol_mul_snocGL]
  simpa using invFactor_unit_mul_unit (1 : GL (Fin m) ℤ) (snocCol M c) (snocGL U) i

private lemma snocCol_zero_snf {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) :
    ∃ (U : GL (Fin m) ℤ) (W : GL (Fin (n + 1)) ℤ),
      (U : Matrix (Fin m) (Fin m) ℤ) * snocCol M 0 *
        (W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) =
        Matrix.rectDiagonal m (n + 1) (fun i : Fin (intRank M) ↦ invFactor M i) := by
  obtain ⟨U, V, hSNF⟩ := exists_rect_snf_invFactor M
  refine ⟨U, snocGL V, ?_⟩
  have hleft : (U : Matrix (Fin m) (Fin m) ℤ) * snocCol M 0 =
      snocCol ((U : Matrix (Fin m) (Fin m) ℤ) * M) 0 := by
    ext i j
    refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j <;> simp [Matrix.mul_apply]
  rw [hleft, snocCol_mul_snocGL, hSNF]
  ext i j
  refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
  · rw [snocCol_apply_last, Pi.zero_apply]
    by_cases hi : intRank M ≤ (i : ℕ)
    · rw [Matrix.rectDiagonal_apply_of_ge m (n + 1) _ hi]
    · have hin : (i : ℕ) < n := lt_of_lt_of_le (Nat.lt_of_not_ge hi) (intRank_le_right M)
      rw [Matrix.rectDiagonal_apply_ne m (n + 1) _ (by simp [hin.ne])]
  · simp [Matrix.rectDiagonal_def]

/-- Appending a zero column preserves `intRank`. -/
@[simp]
theorem intRank_snocCol_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) :
    intRank (snocCol M 0) = intRank M := by
  obtain ⟨U, W, hSNF⟩ := snocCol_zero_snf M
  exact (invFactor_eq_of_rect_snf (snocCol M 0) (intRank_le_left M)
    ((intRank_le_right M).trans (Nat.le_succ n)) U W
    (fun i ↦ invFactor_pos M i.isLt) (fun _ _ hij ↦ invFactor_dvd M hij) hSNF).1.symm

/-- Appending a zero column preserves every invariant factor. -/
@[simp]
theorem invFactor_snocCol_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (i : ℕ) :
    invFactor (snocCol M 0) i = invFactor M i := by
  obtain ⟨U, W, hSNF⟩ := snocCol_zero_snf M
  have huniq := invFactor_eq_of_rect_snf (snocCol M 0) (intRank_le_left M)
    ((intRank_le_right M).trans (Nat.le_succ n)) U W
    (fun j ↦ invFactor_pos M j.isLt) (fun _ _ hij ↦ invFactor_dvd M hij) hSNF
  by_cases hi : i < intRank M
  · exact (huniq.2 ⟨i, hi⟩).symm
  · rw [invFactor_eq_zero_of_ge _ (huniq.1 ▸ Nat.le_of_not_lt hi),
      invFactor_eq_zero_of_ge _ (Nat.le_of_not_lt hi)]

/-- Appending a zero column preserves every modulo-`q` invariant factor. -/
@[simp]
theorem modInvFactor_snocCol_zero {m n : ℕ} (q : ℕ) (M : Matrix (Fin m) (Fin n) ℤ) (i : ℕ) :
    modInvFactor q (snocCol M 0) i = modInvFactor q M i := by
  simp [modInvFactor_def]

/-- Appending a zero column preserves `modInvFactorCount`. -/
@[simp]
theorem modInvFactorCount_snocCol_zero {m n : ℕ} (q : ℕ) (M : Matrix (Fin m) (Fin n) ℤ) :
    modInvFactorCount q (snocCol M 0) = modInvFactorCount q M := by
  simp [modInvFactorCount_def]

private lemma exists_unit_mul_natCast_eq_gcd {q : ℕ} (hq : 0 < q) (b : ℕ) :
    ∃ u : (ZMod q)ˣ, (u : ZMod q) * (b : ZMod q) = (Nat.gcd q b : ZMod q) := by
  have : NeZero q := ⟨hq.ne'⟩
  by_cases hb : b = 0
  · subst hb
    exact ⟨1, by simp⟩
  · let g := Nat.gcd q b
    have hg : 0 < g := Nat.gcd_pos_of_pos_left b hq
    let q' := q / g
    let b' := b / g
    have hq_eq : g * q' = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q b)
    have hb_eq : g * b' = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right q b)
    have hq'_pos : 0 < q' := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, mul_zero] at hq_eq; exact hq.ne hq_eq
    have : NeZero q' := ⟨hq'_pos.ne'⟩
    have hcop_qb : Nat.Coprime q' b' := Nat.coprime_div_gcd_div_gcd hg
    let w : (ZMod q')ˣ := (ZMod.unitOfCoprime b' hcop_qb.symm)⁻¹
    let u₀ : ℕ := (w : ZMod q').val
    have hu₀_mod : u₀ * b' ≡ 1 [MOD q'] := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_one, ZMod.natCast_zmod_val,
        ← ZMod.coe_unitOfCoprime b' hcop_qb.symm, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hu₀_cop : Nat.Coprime u₀ q' := by
      rw [Nat.coprime_iff_gcd_eq_one]
      apply Nat.eq_one_of_dvd_one
      have hdq : Nat.gcd u₀ q' ∣ q' := Nat.gcd_dvd_right u₀ q'
      have hdu : Nat.gcd u₀ q' ∣ u₀ * b' :=
        (Nat.gcd_dvd_left u₀ q').trans (dvd_mul_right u₀ b')
      exact (Nat.ModEq.dvd_iff (hu₀_mod.of_dvd hdq) dvd_rfl).mp hdu
    let S := q.primeFactors.filter fun p ↦ ¬ p ∣ u₀
    let t := ∏ p ∈ S, p
    let u := u₀ + q' * t
    have hu_cop : Nat.Coprime u q := by
      refine (Nat.coprime_of_dvd fun p hp hpq hpu ↦ ?_).symm
      by_cases hpu₀ : p ∣ u₀
      · have hpqt : p ∣ q' * t := (Nat.dvd_add_right hpu₀).mp hpu
        rcases hp.dvd_mul.mp hpqt with hpq' | hpt
        · exact hp.not_dvd_one (hu₀_cop.gcd_eq_one ▸ Nat.dvd_gcd hpu₀ hpq')
        · obtain ⟨r, hrS, hpr⟩ := Prime.exists_mem_finset_dvd hp.prime hpt
          have hr_prime : r.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hrS).1).1
          have hpeq : p = r := (Nat.dvd_prime hr_prime).mp hpr |>.resolve_left hp.ne_one
          exact (Finset.mem_filter.mp hrS).2 (hpeq ▸ hpu₀)
      · have hpS : p ∈ S :=
          Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpq, hq.ne'⟩, hpu₀⟩
        have hpt : p ∣ t := Finset.dvd_prod_of_mem _ hpS
        exact hpu₀ ((Nat.dvd_add_left (dvd_mul_of_dvd_right hpt q')).mp hpu)
    refine ⟨ZMod.unitOfCoprime u hu_cop, ?_⟩
    have hu_mod_q' : u ≡ u₀ [MOD q'] := by
      have hz : q' * t ≡ 0 [MOD q'] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right q' t)
      have hadd := Nat.ModEq.add_left u₀ hz
      rwa [add_zero] at hadd
    have hub_mod : u * b ≡ g [MOD q] := by
      have hmod1 : u * b' ≡ 1 [MOD q'] := (hu_mod_q'.mul_right b').trans hu₀_mod
      have h1 : g * (u * b') ≡ g * 1 [MOD g * q'] := by
        rw [Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]; exact congrArg (g * ·) hmod1
      rwa [← mul_assoc, mul_comm g u, mul_assoc, hb_eq, mul_one, hq_eq] at h1
    rw [ZMod.coe_unitOfCoprime, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
    exact hub_mod

/-- For `0 < q` and any `a : ℤ`, `(a : ZMod q)` differs from `(Nat.gcd q a.natAbs : ZMod q)` by a
unit in `(ZMod q)ˣ`. -/
theorem exists_unit_mul_intCast_eq_gcd {q : ℕ} (hq : 0 < q) (a : ℤ) :
    ∃ u : (ZMod q)ˣ, (u : ZMod q) * (a : ZMod q) = (Nat.gcd q a.natAbs : ZMod q) := by
  obtain ⟨u, hu⟩ := exists_unit_mul_natCast_eq_gcd hq a.natAbs
  rcases Int.natAbs_eq a with ha | ha
  · refine ⟨u, ?_⟩; conv_lhs => rw [ha]
    rw [Int.cast_natCast, hu]
  · refine ⟨-u, ?_⟩; conv_lhs => rw [ha]
    rw [Units.val_neg, Int.cast_neg, Int.cast_natCast, neg_mul_neg, hu]

/-- For `0 < q`, `(invFactor M i : ZMod q)` is associate in `ZMod q` to
`(modInvFactor q M i : ZMod q)`. -/
theorem exists_unit_mul_invFactor_eq_modInvFactor {m n q : ℕ} (hq : 0 < q)
    (M : Matrix (Fin m) (Fin n) ℤ) (i : ℕ) :
    ∃ u : (ZMod q)ˣ, (u : ZMod q) * (invFactor M i : ZMod q) = (modInvFactor q M i : ZMod q) := by
  rw [modInvFactor_def]; exact exists_unit_mul_intCast_eq_gcd hq (invFactor M i)

/-- **Modulo-`q` diagonal normal form (existence)**: for `0 < q`, `M.map (Int.castRingHom (ZMod q))`
is `GL (Fin m) (ZMod q) × GL (Fin n) (ZMod q)`-equivalent to
`Matrix.rectDiagonal m n (fun i : Fin (modInvFactorCount q M) ↦ (modInvFactor q M i : ZMod q))`.
-/
theorem exists_zmod_rect_snf {m n q : ℕ} (hq : 0 < q) (M : Matrix (Fin m) (Fin n) ℤ) :
    ∃ (U : GL (Fin m) (ZMod q)) (V : GL (Fin n) (ZMod q)),
      (U : Matrix (Fin m) (Fin m) (ZMod q)) * M.map (Int.castRingHom (ZMod q)) *
        (V : Matrix (Fin n) (Fin n) (ZMod q)) =
        Matrix.rectDiagonal m n
          (fun i : Fin (modInvFactorCount q M) ↦ (modInvFactor q M i : ZMod q)) := by
  obtain ⟨U₀, V₀, hSNF⟩ := exists_rect_snf_invFactor M
  choose u hu using fun i : Fin m ↦ exists_unit_mul_invFactor_eq_modInvFactor hq M i
  let W : GL (Fin m) (ZMod q) :=
    { val := Matrix.diagonal fun i ↦ (u i : ZMod q)
      inv := Matrix.diagonal fun i ↦ (↑(u i)⁻¹ : ZMod q)
      val_inv := by simp [Matrix.diagonal_mul_diagonal]
      inv_val := by simp [Matrix.diagonal_mul_diagonal] }
  let φM : Matrix (Fin m) (Fin m) ℤ →+* Matrix (Fin m) (Fin m) (ZMod q) :=
    RingHom.mapMatrix (Int.castRingHom (ZMod q))
  let φN : Matrix (Fin n) (Fin n) ℤ →+* Matrix (Fin n) (Fin n) (ZMod q) :=
    RingHom.mapMatrix (Int.castRingHom (ZMod q))
  let Uq : GL (Fin m) (ZMod q) := Units.map φM.toMonoidHom U₀
  let Vq : GL (Fin n) (ZMod q) := Units.map φN.toMonoidHom V₀
  refine ⟨W * Uq, Vq, ?_⟩
  have hmapSNF : Uq.val * M.map (Int.castRingHom (ZMod q)) * Vq.val =
      (Matrix.rectDiagonal m n (fun i : Fin (intRank M) ↦ invFactor M i)).map
        (Int.castRingHom (ZMod q)) := by
    have h := congrArg (Matrix.map · (Int.castRingHom (ZMod q))) hSNF
    rwa [Matrix.map_mul, Matrix.map_mul] at h
  have hassoc : (W * Uq).val * M.map (Int.castRingHom (ZMod q)) * Vq.val =
      W.val * (Uq.val * M.map (Int.castRingHom (ZMod q)) * Vq.val) := by
    simp only [Units.val_mul, Matrix.mul_assoc]
  rw [hassoc, hmapSNF]
  ext i j
  simp only [W, Matrix.diagonal_mul, Matrix.map_apply, Matrix.rectDiagonal_def, Matrix.of_apply,
    Int.coe_castRingHom]
  by_cases hij : (i : ℕ) = (j : ℕ)
  · by_cases hs : (i : ℕ) < modInvFactorCount q M
    · have hr : (i : ℕ) < intRank M := lt_of_lt_of_le hs (modInvFactorCount_le_intRank q M)
      simp only [← hij, hr, hs, and_self, ↓reduceDIte]
      exact hu i
    · by_cases hr : (i : ℕ) < intRank M
      · simp only [← hij, hr, hs, and_self, and_false, ↓reduceDIte]
        rw [hu i, natCast_modInvFactor_eq_zero_of_ge q M (Nat.le_of_not_lt hs)]
      · simp [← hij, hr, hs]
  · simp [hij]

private lemma eq_of_prod_eq_of_le {ι : Type*} [Fintype ι] {f g : ι → ℕ}
    (hf_pos : ∀ i, 0 < f i) (hle : ∀ i, f i ≤ g i)
    (hprod : ∏ i, f i = ∏ i, g i) : ∀ i, f i = g i := by
  classical
  intro i
  by_contra hne
  have hlt : f i < g i := lt_of_le_of_ne (hle i) hne
  have herase_pos : 0 < ∏ j ∈ Finset.univ.erase i, f j :=
    Finset.prod_pos fun j _ ↦ hf_pos j
  have herase_le : ∏ j ∈ Finset.univ.erase i, f j ≤ ∏ j ∈ Finset.univ.erase i, g j :=
    Finset.prod_le_prod fun j _ ↦ hle j
  have h1 := Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)
  have h2 := Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i)
  have hstrict : f i * ∏ j ∈ Finset.univ.erase i, f j <
      g i * ∏ j ∈ Finset.univ.erase i, g j :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt herase_pos) (Nat.mul_le_mul_left _ herase_le)
  rw [h1, h2, hprod] at hstrict
  exact lt_irrefl _ hstrict

private lemma natCard_mul_eq_zero_zmod {N : ℕ} (hN : 0 < N) (d : ℤ) :
    Nat.card {x : ZMod N // (d : ZMod N) * x = 0} = Nat.gcd N d.natAbs := by
  have : NeZero N := ⟨hN.ne'⟩
  let g := Nat.gcd N d.natAbs
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hN
  let N' := N / g
  have hN_eq : g * N' = N := Nat.mul_div_cancel' (Nat.gcd_dvd_left N d.natAbs)
  have hN'_pos : 0 < N' := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at hN_eq; exact hN.ne hN_eq
  have hdvd_iff : ∀ x : ZMod N, (d : ZMod N) * x = 0 ↔ N' ∣ x.val := fun x ↦ by
    have hsign : (d : ZMod N) * x = 0 ↔ (d.natAbs : ZMod N) * x = 0 := by
      rcases Int.natAbs_eq d with hd | hd
      · conv_lhs => rw [hd]; rw [Int.cast_natCast]
      · conv_lhs => rw [hd]; rw [Int.cast_neg, Int.cast_natCast, neg_mul, neg_eq_zero]
    conv_lhs => rw [hsign, ← ZMod.natCast_zmod_val x, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    have hgcd_step : N ∣ d.natAbs * x.val ↔ N ∣ g * x.val := by
      refine ⟨fun h ↦ ?_, fun h ↦ h.trans (Nat.mul_dvd_mul_right (Nat.gcd_dvd_right N d.natAbs) _)⟩
      have hboth : N ∣ Nat.gcd (N * x.val) (d.natAbs * x.val) :=
        Nat.dvd_gcd (dvd_mul_right N x.val) h
      rwa [Nat.gcd_mul_right] at hboth
    have hcancel : ∀ k : ℕ, N ∣ g * k ↔ N' ∣ k := fun k ↦ by
      rw [← hN_eq, Nat.mul_dvd_mul_iff_left hg_pos]
    exact hgcd_step.trans (hcancel x.val)
  let e : Fin g ≃ {x : ZMod N // (d : ZMod N) * x = 0} :=
    { toFun := fun t ↦ ⟨(N' * t.val : ℕ), (hdvd_iff _).mpr <| by
        have hlt : N' * t.val < N := by
          calc N' * t.val < N' * g := Nat.mul_lt_mul_of_pos_left t.isLt hN'_pos
            _ = N := by rw [mul_comm, hN_eq]
        rw [ZMod.val_natCast_of_lt hlt]
        exact dvd_mul_right N' t.val⟩
      invFun := fun x ↦ ⟨x.1.val / N', Nat.div_lt_of_lt_mul <| by
        rw [mul_comm, hN_eq]; exact x.1.val_lt⟩
      left_inv := fun t ↦ Fin.ext <| by
        dsimp only
        have hlt : N' * t.val < N := by
          calc N' * t.val < N' * g := Nat.mul_lt_mul_of_pos_left t.isLt hN'_pos
            _ = N := by rw [mul_comm, hN_eq]
        rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel_left _ hN'_pos]
      right_inv := fun x ↦ Subtype.ext <| by
        dsimp only
        rw [Nat.mul_div_cancel' ((hdvd_iff x.1).mp x.2), ZMod.natCast_zmod_val] }
  rw [← Nat.card_congr e, Nat.card_fin]

private lemma zmod_castHom_surjective {k q : ℕ} (hkq : k ∣ q) :
    Function.Surjective (ZMod.castHom hkq (ZMod k)) := fun z ↦ by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective z
  exact ⟨(a : ZMod q), by simp⟩

private lemma ker_zmod_castHom_of_dvd {k q : ℕ} (hq : 0 < q) (hkq : k ∣ q) :
    (ZMod.castHom hkq (ZMod k)).toAddMonoidHom.ker =
      (AddMonoidHom.mulLeft (k : ZMod q)).range := by
  have hk : 0 < k := Nat.pos_of_dvd_of_pos hkq hq
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero k := ⟨hk.ne'⟩
  ext x
  rw [AddMonoidHom.mem_ker, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
    ZMod.castHom_apply, AddMonoidHom.mem_range]
  constructor
  · intro hx
    have hkdvd : k ∣ x.val := by
      rw [← ZMod.natCast_eq_zero_iff]
      simpa [ZMod.cast_natCast hkq, ZMod.natCast_zmod_val] using hx
    obtain ⟨y, hy⟩ := hkdvd
    refine ⟨(y : ZMod q), ?_⟩
    change (k : ZMod q) * (y : ZMod q) = x
    rw [← Nat.cast_mul, ← hy, ZMod.natCast_zmod_val]
  · rintro ⟨y, rfl⟩
    change ZMod.castHom hkq (ZMod k) ((k : ZMod q) * y) = 0
    rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]

private lemma quotient_mulVec_range_congr {m n q : ℕ} (U : GL (Fin m) (ZMod q))
    (V : GL (Fin n) (ZMod q)) (A : Matrix (Fin m) (Fin n) (ZMod q)) :
    Nonempty (((Fin m → ZMod q) ⧸ A.mulVecLin.toAddMonoidHom.range) ≃+
      ((Fin m → ZMod q) ⧸
        (U.val * A * V.val).mulVecLin.toAddMonoidHom.range)) := by
  let UM : Matrix (Fin m) (Fin m) (ZMod q) := U.val
  let UMinv : Matrix (Fin m) (Fin m) (ZMod q) := (U⁻¹).val
  let VM : Matrix (Fin n) (Fin n) (ZMod q) := V.val
  let VMinv : Matrix (Fin n) (Fin n) (ZMod q) := (V⁻¹).val
  have hU_inv : UMinv * UM = 1 := Units.inv_mul U
  have hU_mul : UM * UMinv = 1 := Units.mul_inv U
  have hV_mul : VM * VMinv = 1 := Units.mul_inv V
  let ψU : (Fin m → ZMod q) →+ (Fin m → ZMod q) := UM.mulVecLin.toAddMonoidHom
  have hψU_bij : Function.Bijective ψU := Function.bijective_iff_has_inverse.mpr
    ⟨UMinv.mulVecLin.toAddMonoidHom,
      fun x ↦ by
        change UMinv *ᵥ (UM *ᵥ x) = x
        rw [Matrix.mulVec_mulVec, hU_inv, Matrix.one_mulVec],
      fun x ↦ by
        change UM *ᵥ (UMinv *ᵥ x) = x
        rw [Matrix.mulVec_mulVec, hU_mul, Matrix.one_mulVec]⟩
  let eU : (Fin m → ZMod q) ≃+ (Fin m → ZMod q) := AddEquiv.ofBijective ψU hψU_bij
  have hmap : AddSubgroup.map eU.toAddMonoidHom A.mulVecLin.toAddMonoidHom.range =
      (UM * A * VM).mulVecLin.toAddMonoidHom.range := by
    ext y
    simp only [AddSubgroup.mem_map, AddMonoidHom.mem_range, LinearMap.toAddMonoidHom_coe,
      Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨VMinv *ᵥ x, ?_⟩
      change (UM * A * VM) *ᵥ (VMinv *ᵥ x) = UM *ᵥ (A *ᵥ x)
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hV_mul, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    · rintro ⟨x, rfl⟩
      refine ⟨A *ᵥ (VM *ᵥ x), ⟨_, rfl⟩, ?_⟩
      change UM *ᵥ (A *ᵥ (VM *ᵥ x)) = (UM * A * VM) *ᵥ x
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  exact ⟨QuotientAddGroup.congr _ _ eU hmap⟩

private lemma quotient_rectDiagonal_equiv_pi_zmod {m n s q : ℕ} (hq : 0 < q)
    (hsm : s ≤ m) (hsn : s ≤ n) {d : Fin s → ℕ} (hd_dvd_q : ∀ i : Fin s, d i ∣ q) :
    let e : Fin m → ℕ := fun j ↦ if hj : (j : ℕ) < s then d ⟨j, hj⟩ else q
    Nonempty (((Fin m → ZMod q) ⧸
        (Matrix.rectDiagonal m n (fun i : Fin s ↦ (d i : ZMod q))).mulVecLin.toAddMonoidHom.range)
      ≃+ (∀ j : Fin m, ZMod (e j))) := by
  intro e
  have he_dvd : ∀ j : Fin m, e j ∣ q := fun j ↦ by
    dsimp [e]; split_ifs with hj
    · exact hd_dvd_q ⟨j, hj⟩
    · exact dvd_rfl
  let Φ : (Fin m → ZMod q) →+ (∀ j : Fin m, ZMod (e j)) :=
    { toFun := fun y j ↦ ZMod.castHom (he_dvd j) (ZMod (e j)) (y j)
      map_zero' := funext fun j ↦ map_zero (ZMod.castHom (he_dvd j) (ZMod (e j)))
      map_add' := fun x y ↦
        funext fun j ↦ map_add (ZMod.castHom (he_dvd j) (ZMod (e j))) (x j) (y j) }
  have hΦ_surj : Function.Surjective Φ := fun z ↦ by
    choose x hx using fun j : Fin m ↦ zmod_castHom_surjective (he_dvd j) (z j)
    exact ⟨x, funext hx⟩
  have hΦ_ker : Φ.ker =
      (Matrix.rectDiagonal m n (fun i : Fin s ↦ (d i : ZMod q))).mulVecLin.toAddMonoidHom.range :=
    by
    ext y
    rw [AddMonoidHom.mem_ker, funext_iff, AddMonoidHom.mem_range]
    constructor
    · intro hy
      have hcoord : ∀ j : Fin m, ∃ x : ZMod q,
          (if hj : (j : ℕ) < s then (d ⟨j, hj⟩ : ZMod q) * x else 0) = y j := fun j ↦ by
        have hyj : (ZMod.castHom (he_dvd j) (ZMod (e j))).toAddMonoidHom (y j) = 0 := hy j
        rw [← AddMonoidHom.mem_ker, ker_zmod_castHom_of_dvd hq (he_dvd j)] at hyj
        obtain ⟨x, hx⟩ := hyj
        by_cases hj : (j : ℕ) < s
        · refine ⟨x, ?_⟩
          rw [dite_eq_left hj]
          simpa [e, hj] using hx
        · refine ⟨0, ?_⟩
          rw [dite_eq_right hj]
          have heq : e j = q := by simp [e, hj]
          simpa [heq] using hx
      choose x hx using hcoord
      refine ⟨fun k : Fin n ↦
        if hk : (k : ℕ) < s then x ⟨k, lt_of_lt_of_le hk hsm⟩ else 0, funext fun j ↦ ?_⟩
      change (Matrix.rectDiagonal m n (fun i : Fin s ↦ (d i : ZMod q)) *ᵥ _) j = y j
      rw [Matrix.rectDiagonal_mulVec_apply]
      by_cases hj : (j : ℕ) < s
      · have hjn : (j : ℕ) < n := lt_of_lt_of_le hj hsn
        simpa [hj, hjn] using hx j
      · simpa [hj] using hx j
    · rintro ⟨x, rfl⟩ j
      change (ZMod.castHom (he_dvd j) (ZMod (e j))).toAddMonoidHom
        ((Matrix.rectDiagonal m n (fun i : Fin s ↦ (d i : ZMod q)) *ᵥ x) j) = 0
      rw [← AddMonoidHom.mem_ker, ker_zmod_castHom_of_dvd hq (he_dvd j),
        Matrix.rectDiagonal_mulVec_apply]
      by_cases hj : (j : ℕ) < s
      · have hjn : (j : ℕ) < n := lt_of_lt_of_le hj hsn
        rw [dite_eq_left ⟨hj, hjn⟩]
        exact ⟨x ⟨j, hjn⟩, by simp [e, hj]⟩
      · rw [dite_eq_right (fun h ↦ hj h.1)]
        exact ⟨0, mul_zero _⟩
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hΦ_ker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective Φ hΦ_surj)⟩

private lemma divisibility_chain_eq_of_pi_zmod_equiv {m : ℕ} {e₁ e₂ : Fin m → ℕ}
    (he₁_pos : ∀ j, 0 < e₁ j) (he₁_dvd : ∀ ⦃i j : Fin m⦄, i ≤ j → e₁ i ∣ e₁ j)
    (he₂_pos : ∀ j, 0 < e₂ j) (he₂_dvd : ∀ ⦃i j : Fin m⦄, i ≤ j → e₂ i ∣ e₂ j)
    (φ : (∀ j : Fin m, ZMod (e₁ j)) ≃+ (∀ j : Fin m, ZMod (e₂ j))) :
    e₁ = e₂ := by
  have hcard_ker : ∀ k : ℕ,
      ∏ j : Fin m, Nat.gcd (e₁ j) k = ∏ j : Fin m, Nat.gcd (e₂ j) k := fun k ↦ by
    let T (A : Type) [AddCommGroup A] : Type := (nsmulAddMonoidHom k : A →+ A).ker
    have eT : T (∀ j : Fin m, ZMod (e₁ j)) ≃ T (∀ j : Fin m, ZMod (e₂ j)) :=
      { toFun := fun x ↦ ⟨φ x.1, by
          change k • φ x.1 = 0
          rw [← map_nsmul, show k • x.1 = 0 from x.2, map_zero]⟩
        invFun := fun y ↦ ⟨φ.symm y.1, by
          change k • φ.symm y.1 = 0
          rw [← map_nsmul, show k • y.1 = 0 from y.2, map_zero]⟩
        left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.1) }
    have epi (e : Fin m → ℕ) (he : ∀ j, 0 < e j) :
        Nat.card (T (∀ j : Fin m, ZMod (e j))) = ∏ j : Fin m, Nat.gcd (e j) k := by
      let ep : T (∀ j : Fin m, ZMod (e j)) ≃
          (∀ j : Fin m, {x : ZMod (e j) // ((k : ℤ) : ZMod (e j)) * x = 0}) :=
        { toFun := fun x j ↦ ⟨x.1 j, by
            have hxj : k • x.1 j = 0 := congrFun x.2 j
            rwa [Int.cast_natCast, ← nsmul_eq_mul]⟩
          invFun := fun f ↦ ⟨fun j ↦ (f j).1, funext fun j ↦ by
            change k • (f j).1 = 0
            rw [nsmul_eq_mul, ← Int.cast_natCast]
            exact (f j).2⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ funext fun _ ↦ Subtype.ext rfl }
      rw [Nat.card_congr ep, Nat.card_pi]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simpa using natCard_mul_eq_zero_zmod (he j) (k : ℤ)
    rw [← epi e₁ he₁_pos, ← epi e₂ he₂_pos]
    exact Nat.card_congr eT
  have hstep : ∀ (a b : Fin m → ℕ),
      (∀ j, 0 < a j) → (∀ ⦃x y : Fin m⦄, x ≤ y → a x ∣ a y) →
      (∀ i : Fin m, (∀ j : Fin m, (j : ℕ) < (i : ℕ) → a j = b j) →
        (∏ j : Fin m, Nat.gcd (a j) (a i) = ∏ j : Fin m, Nat.gcd (b j) (a i)) →
        a i ∣ b i) := by
    intro a b ha_pos ha_dvd i hprev hprod
    have hle : ∀ j : Fin m, Nat.gcd (b j) (a i) ≤ Nat.gcd (a j) (a i) := fun j ↦ by
      by_cases hji : (j : ℕ) < (i : ℕ)
      · rw [hprev j hji]
      · have hij : i ≤ j := Fin.not_lt.mp hji
        rw [Nat.gcd_eq_right (ha_dvd hij)]
        exact Nat.le_of_dvd (ha_pos i) (Nat.gcd_dvd_right (b j) (a i))
    have heq_all := eq_of_prod_eq_of_le (fun j ↦ Nat.gcd_pos_of_pos_right _ (ha_pos i))
      hle hprod.symm
    have hi := heq_all i
    rw [Nat.gcd_self] at hi
    exact Nat.gcd_eq_right_iff_dvd.mp hi
  suffices hall : ∀ t : ℕ, ∀ i : Fin m, (i : ℕ) < t → e₁ i = e₂ i by
    funext i
    exact hall m i i.isLt
  intro t
  induction t with
  | zero => intro i hi; exact False.elim (Nat.not_lt_zero _ hi)
  | succ t ih =>
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact ih i hlt
    · have hprev1 : ∀ j : Fin m, (j : ℕ) < (i : ℕ) → e₁ j = e₂ j := fun j hj ↦
        ih j (heq ▸ hj)
      have hprev2 : ∀ j : Fin m, (j : ℕ) < (i : ℕ) → e₂ j = e₁ j := fun j hj ↦
        (hprev1 j hj).symm
      exact Nat.dvd_antisymm
        (hstep e₁ e₂ he₁_pos he₁_dvd i hprev1 (hcard_ker (e₁ i)))
        (hstep e₂ e₁ he₂_pos he₂_dvd i hprev2 (hcard_ker (e₂ i)).symm)

/-- **Modulo-`q` diagonal normal form (uniqueness)**: any sequence `d : Fin s → ℕ` satisfying
`0 < d_0 ∣ ... ∣ d_{s-1} ∣ q` and `d_i < q` whose rectangular diagonal matrix over `ZMod q` is
`GL (Fin m) (ZMod q) × GL (Fin n) (ZMod q)`-equivalent to `M.map (Int.castRingHom (ZMod q))`
has `s = modInvFactorCount q M` and `d i = modInvFactor q M i`. -/
theorem modInvFactor_eq_of_zmod_rect_snf {m n s q : ℕ} (hq : 0 < q)
    (M : Matrix (Fin m) (Fin n) ℤ) (hsm : s ≤ m) (hsn : s ≤ n)
    (U : GL (Fin m) (ZMod q)) (V : GL (Fin n) (ZMod q)) {d : Fin s → ℕ}
    (hd_pos : ∀ i : Fin s, 0 < d i)
    (hd_dvd : ∀ ⦃i j : Fin s⦄, i ≤ j → d i ∣ d j)
    (hd_dvd_q : ∀ i : Fin s, d i ∣ q) (hd_lt : ∀ i : Fin s, d i < q)
    (hSNF : (U : Matrix (Fin m) (Fin m) (ZMod q)) * M.map (Int.castRingHom (ZMod q)) *
      (V : Matrix (Fin n) (Fin n) (ZMod q)) =
      Matrix.rectDiagonal m n (fun i : Fin s ↦ (d i : ZMod q))) :
    s = modInvFactorCount q M ∧ ∀ i : Fin s, d i = modInvFactor q M i := by
  let s₀ := modInvFactorCount q M
  obtain ⟨U₀, V₀, hSNF₀⟩ := exists_zmod_rect_snf hq M
  obtain ⟨eA⟩ := quotient_mulVec_range_congr U V (M.map (Int.castRingHom (ZMod q)))
  obtain ⟨eB⟩ := quotient_mulVec_range_congr U₀ V₀ (M.map (Int.castRingHom (ZMod q)))
  obtain ⟨eD₁⟩ := quotient_rectDiagonal_equiv_pi_zmod hq hsm hsn hd_dvd_q
  obtain ⟨eD₂⟩ := quotient_rectDiagonal_equiv_pi_zmod hq (modInvFactorCount_le_left q M)
    (modInvFactorCount_le_right q M) (fun i : Fin s₀ ↦ modInvFactor_dvd_left q M i)
  let e₁ : Fin m → ℕ := fun j ↦ if hj : (j : ℕ) < s then d ⟨j, hj⟩ else q
  let e₂ : Fin m → ℕ := fun j ↦ if (j : ℕ) < s₀ then modInvFactor q M j else q
  have he₂_eq : ∀ j : Fin m, e₂ j = modInvFactor q M j := fun j ↦ by
    dsimp [e₂]; split_ifs with hj
    · rfl
    · exact ((modInvFactor_eq_self_iff q M j).mpr (Nat.le_of_not_lt hj)).symm
  have hEqRange₁ := QuotientAddGroup.quotientAddEquivOfEq
    (congrArg (fun X : Matrix (Fin m) (Fin n) (ZMod q) ↦ X.mulVecLin.toAddMonoidHom.range) hSNF)
  have hEqRange₂ := QuotientAddGroup.quotientAddEquivOfEq
    (congrArg (fun X : Matrix (Fin m) (Fin n) (ZMod q) ↦ X.mulVecLin.toAddMonoidHom.range) hSNF₀)
  let φ : (∀ j : Fin m, ZMod (e₁ j)) ≃+ (∀ j : Fin m, ZMod (e₂ j)) :=
    eD₁.symm.trans (hEqRange₁.symm.trans (eA.symm.trans (eB.trans (hEqRange₂.trans eD₂))))
  have he₁_pos : ∀ j : Fin m, 0 < e₁ j := fun j ↦ by
    dsimp [e₁]; split_ifs with hj
    · exact hd_pos ⟨j, hj⟩
    · exact hq
  have he₁_dvd : ∀ ⦃i j : Fin m⦄, i ≤ j → e₁ i ∣ e₁ j := fun i j hij ↦ by
    dsimp [e₁]
    by_cases hi : (i : ℕ) < s <;> by_cases hj : (j : ℕ) < s
    · simp only [hi, hj, dite_true]; exact hd_dvd hij
    · simp only [hi, hj, dite_true, dite_false]; exact hd_dvd_q ⟨i, hi⟩
    · exact False.elim (hi (lt_of_le_of_lt hij hj))
    · simp only [hi, hj, dite_false]; exact dvd_rfl
  have he₂_pos : ∀ j : Fin m, 0 < e₂ j := fun j ↦ he₂_eq j ▸ modInvFactor_pos hq M j
  have he₂_dvd : ∀ ⦃i j : Fin m⦄, i ≤ j → e₂ i ∣ e₂ j := fun i j hij ↦ by
    rw [he₂_eq i, he₂_eq j]; exact modInvFactor_dvd q M hij
  have he_eq : e₁ = e₂ :=
    divisibility_chain_eq_of_pi_zmod_equiv he₁_pos he₁_dvd he₂_pos he₂_dvd φ
  have hs_eq : s = s₀ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · let j : Fin m := ⟨s, lt_of_lt_of_le hlt (modInvFactorCount_le_left q M)⟩
      have h1 : e₁ j = q := by simp [e₁, j]
      have h2 : e₂ j < q := by
        rw [he₂_eq j]
        exact (modInvFactor_lt_iff hq M s).mpr hlt
      rw [← he_eq, h1] at h2
      exact lt_irrefl _ h2
    · let j : Fin m := ⟨s₀, lt_of_lt_of_le hgt hsm⟩
      have h1 : e₁ j < q := by simpa [e₁, j, hgt] using hd_lt ⟨s₀, hgt⟩
      have h2 : e₂ j = q := by simp [e₂, j]
      rw [he_eq, h2] at h1
      exact lt_irrefl _ h1
  refine ⟨hs_eq, fun i ↦ ?_⟩
  let j : Fin m := Fin.castLE hsm i
  have hj : e₁ j = e₂ j := congrFun he_eq j
  rw [he₂_eq j] at hj
  simpa [e₁, j, i.isLt] using hj

private def zmodAddEquivOfEq {a b : ℕ} (h : a = b) : ZMod a ≃+ ZMod b :=
  h ▸ AddEquiv.refl (ZMod a)

private lemma quotient_modSubgroup_equiv {m k q : ℕ} (hq : 0 < q)
    (A : Matrix (Fin m) (Fin k) ℤ) :
    Nonempty (((Fin m → ZMod q) ⧸ Matrix.modSubgroup q A) ≃+
      (∀ i : Fin m, ZMod (modInvFactor q A i))) := by
  obtain ⟨U, V, hSNF⟩ := exists_zmod_rect_snf hq A
  obtain ⟨eA⟩ := quotient_mulVec_range_congr U V (A.map (Int.castRingHom (ZMod q)))
  obtain ⟨eD⟩ := quotient_rectDiagonal_equiv_pi_zmod hq (modInvFactorCount_le_left q A)
    (modInvFactorCount_le_right q A) (fun i ↦ modInvFactor_dvd_left q A i)
  have hrange : Matrix.modSubgroup q A =
      (A.map (Int.castRingHom (ZMod q))).mulVecLin.toAddMonoidHom.range := by
    rw [Matrix.modSubgroup_def, Matrix.modMulVec_def]
  have hSNF_range := QuotientAddGroup.quotientAddEquivOfEq
    (congrArg (fun X : Matrix (Fin m) (Fin k) (ZMod q) ↦ X.mulVecLin.toAddMonoidHom.range) hSNF)
  let eC : (∀ j : Fin m, ZMod (if (j : ℕ) < modInvFactorCount q A then modInvFactor q A j else q))
      ≃+ (∀ j : Fin m, ZMod (modInvFactor q A j)) :=
    AddEquiv.piCongrRight fun j ↦ zmodAddEquivOfEq <| by
      split_ifs with hj
      · rfl
      · exact ((modInvFactor_eq_self_iff q A j).mpr (Nat.le_of_not_lt hj)).symm
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hrange).trans
    (eA.trans (hSNF_range.trans (eD.trans eC)))⟩

/-- For `0 < q`, the index of `Matrix.modSubgroup q A` in `Fin m → ZMod q` equals
`∏ i : Fin m, modInvFactor q A i`. -/
theorem index_modSubgroup_eq_prod_modInvFactor {m k q : ℕ} (hq : 0 < q)
    (A : Matrix (Fin m) (Fin k) ℤ) :
    (Matrix.modSubgroup q A).index = ∏ i : Fin m, modInvFactor q A i := by
  obtain ⟨e⟩ := quotient_modSubgroup_equiv hq A
  rw [AddSubgroup.index_eq_card, Nat.card_congr e.toEquiv, Nat.card_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have : NeZero (modInvFactor q A i) := ⟨(modInvFactor_pos hq A i).ne'⟩
  exact Nat.card_zmod (modInvFactor q A i)

/-- Appending a column `c` can only enlarge `Matrix.modSubgroup q M`. -/
theorem modSubgroup_le_snocCol {m n : ℕ} (q : ℕ) (M : Matrix (Fin m) (Fin n) ℤ)
    (c : Fin m → ℤ) : Matrix.modSubgroup q M ≤ Matrix.modSubgroup q (snocCol M c) := by
  rintro _ ⟨x, rfl⟩
  refine ⟨Fin.snoc x 0, ?_⟩
  ext i
  simp [Matrix.modMulVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]

/-- `Matrix.intCastVecHom (Fin m) q c ∈ Matrix.modSubgroup q M` holds if and only if
`Matrix.modSubgroup q (snocCol M c) = Matrix.modSubgroup q M`. -/
theorem mem_modSubgroup_iff_modSubgroup_snocCol_eq {m n : ℕ} (q : ℕ)
    (M : Matrix (Fin m) (Fin n) ℤ) (c : Fin m → ℤ) :
    Matrix.intCastVecHom (Fin m) q c ∈ Matrix.modSubgroup q M ↔
      Matrix.modSubgroup q (snocCol M c) = Matrix.modSubgroup q M := by
  constructor
  · rintro ⟨x₀, hx₀⟩
    refine le_antisymm ?_ (modSubgroup_le_snocCol q M c)
    rintro _ ⟨z, rfl⟩
    refine ⟨fun j ↦ z (Fin.castSucc j) + z (Fin.last n) * x₀ j, ?_⟩
    have hc : ∀ i : Fin m,
        ∑ j : Fin n, (M i j : ZMod q) * x₀ j = (c i : ZMod q) := fun i ↦ by
      simpa [Matrix.modMulVec_apply, Matrix.mulVec, dotProduct] using congrFun hx₀ i
    ext i
    simp only [Matrix.modMulVec_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Int.coe_castRingHom, Fin.sum_univ_castSucc, snocCol_apply_castSucc, snocCol_apply_last]
    have hlin : (∑ j : Fin n, (M i j : ZMod q) * (z (Fin.castSucc j) + z (Fin.last n) * x₀ j)) =
        (∑ j : Fin n, (M i j : ZMod q) * z (Fin.castSucc j)) +
          z (Fin.last n) * ∑ j : Fin n, (M i j : ZMod q) * x₀ j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlin, hc i, mul_comm (z (Fin.last n))]
  · intro heq
    rw [← heq]
    refine ⟨Pi.single (Fin.last n) 1, ?_⟩
    ext i
    simp [Matrix.modMulVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]

/-- **KTT Solvability Criterion (sequence form)**: for `0 < q`, `[c]_q ∈ Col_q(M)` if and only if
`modInvFactor q (snocCol M c) i = modInvFactor q M i` for all `i : ℕ`. -/
theorem mem_modSubgroup_iff_modInvFactor_snocCol {m n q : ℕ} (hq : 0 < q)
    (M : Matrix (Fin m) (Fin n) ℤ) (c : Fin m → ℤ) :
    Matrix.intCastVecHom (Fin m) q c ∈ Matrix.modSubgroup q M ↔
      ∀ i : ℕ, modInvFactor q (snocCol M c) i = modInvFactor q M i := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [mem_modSubgroup_iff_modSubgroup_snocCol_eq]
  constructor
  · intro heq i
    have hidx : (Matrix.modSubgroup q (snocCol M c)).index = (Matrix.modSubgroup q M).index :=
      congrArg AddSubgroup.index heq
    rw [index_modSubgroup_eq_prod_modInvFactor hq (snocCol M c),
      index_modSubgroup_eq_prod_modInvFactor hq M] at hidx
    have hle : ∀ j : Fin m, modInvFactor q (snocCol M c) j ≤ modInvFactor q M j := fun j ↦
      Nat.le_of_dvd (modInvFactor_pos hq M j) <|
        Nat.dvd_gcd (Nat.gcd_dvd_left _ _) <|
          (Nat.gcd_dvd_right _ _).trans <|
            Int.natAbs_dvd_natAbs.mpr ((thompson_interlacing_col M c).2 j).1
    have hall := eq_of_prod_eq_of_le
      (fun j : Fin m ↦ modInvFactor_pos hq (snocCol M c) j) hle hidx
    by_cases him : i < m
    · exact hall ⟨i, him⟩
    · rw [modInvFactor_of_ge_intRank q (snocCol M c)
          ((intRank_le_left _).trans (Nat.le_of_not_lt him)),
        modInvFactor_of_ge_intRank q M ((intRank_le_left _).trans (Nat.le_of_not_lt him))]
  · intro hall
    have hidx : (Matrix.modSubgroup q M).index = (Matrix.modSubgroup q (snocCol M c)).index := by
      rw [index_modSubgroup_eq_prod_modInvFactor hq M,
        index_modSubgroup_eq_prod_modInvFactor hq (snocCol M c)]
      exact Finset.prod_congr rfl fun i _ ↦ (hall i).symm
    have hlag₁ := (Matrix.modSubgroup q M).index_mul_card
    have hlag₂ := (Matrix.modSubgroup q (snocCol M c)).index_mul_card
    have hpos_idx : 0 < (Matrix.modSubgroup q M).index := by
      rw [index_modSubgroup_eq_prod_modInvFactor hq M]
      exact Finset.prod_pos fun i _ ↦ modInvFactor_pos hq M i
    have hcard : Nat.card (Matrix.modSubgroup q M) =
        Nat.card (Matrix.modSubgroup q (snocCol M c)) := by
      apply Nat.mul_left_cancel hpos_idx
      rw [hlag₁, ← hlag₂, hidx]
    have hle := modSubgroup_le_snocCol q M c
    classical
    have hfin : ((Matrix.modSubgroup q (snocCol M c) : Set (Fin m → ZMod q)).toFinset) =
        ((Matrix.modSubgroup q M : Set (Fin m → ZMod q)).toFinset) :=
      (Finset.eq_of_subset_of_card_le (Set.toFinset_subset_toFinset.mpr hle) <| by
        simpa [Set.toFinset_card, Nat.card_eq_fintype_card] using hcard.ge).symm
    ext x
    simpa using congrArg (x ∈ ·) hfin

/-- `modSolSet q M c` is nonempty if and only if
`modInvFactor q (snocCol M c) i = modInvFactor q M i` for all `i : ℕ`. -/
theorem modSolSet_nonempty_iff_modInvFactor_snocCol {m n q : ℕ} (hq : 0 < q)
    (M : Matrix (Fin m) (Fin n) ℤ) (c : Fin m → ℤ) :
    (modSolSet q M c).Nonempty ↔
      ∀ i : ℕ, modInvFactor q (snocCol M c) i = modInvFactor q M i := by
  rw [modSolSet_nonempty_iff, mem_modSubgroup_iff_modInvFactor_snocCol hq]

/-- **KTT Solvability Criterion (bounded-rank `gcd` form)**: for `0 < q`, `[c]_q ∈ Col_q(M)` holds
if and only if `gcd(q, |d_i([M, c])|) = gcd(q, |d_i(M)|)` for every `i < intRank (snocCol M c)`.
-/
theorem mem_modSubgroup_iff_gcd_invFactor_snocCol {m n q : ℕ} (hq : 0 < q)
    (M : Matrix (Fin m) (Fin n) ℤ) (c : Fin m → ℤ) :
    Matrix.intCastVecHom (Fin m) q c ∈ Matrix.modSubgroup q M ↔
      ∀ i < intRank (snocCol M c),
        Nat.gcd q (invFactor (snocCol M c) i).natAbs = Nat.gcd q (invFactor M i).natAbs := by
  rw [mem_modSubgroup_iff_modInvFactor_snocCol hq]
  constructor
  · intro h i _
    exact h i
  · intro h i
    by_cases hi : i < intRank (snocCol M c)
    · exact h i hi
    · have hge_c : intRank (snocCol M c) ≤ i := Nat.le_of_not_lt hi
      have hge_M : intRank M ≤ i := ((thompson_interlacing_col M c).1.1).trans hge_c
      rw [modInvFactor_of_ge_intRank q (snocCol M c) hge_c,
        modInvFactor_of_ge_intRank q M hge_M]

/-- **KTT Solvability Criterion (proper invariant factor list form)**: for `0 < q`,
`[c]_q ∈ Col_q(M)` holds if and only if `[M, c]_q` and `[M, 0]_q` have the same proper modulo-`q`
invariant factor count and identical proper modulo-`q` invariant factors. -/
theorem mem_modSubgroup_iff_modInvFactorCount_and_eq {m n q : ℕ} (hq : 0 < q)
    (M : Matrix (Fin m) (Fin n) ℤ) (c : Fin m → ℤ) :
    Matrix.intCastVecHom (Fin m) q c ∈ Matrix.modSubgroup q M ↔
      modInvFactorCount q (snocCol M c) = modInvFactorCount q (snocCol M 0) ∧
        ∀ i < modInvFactorCount q (snocCol M 0),
          modInvFactor q (snocCol M c) i = modInvFactor q (snocCol M 0) i := by
  simp only [modInvFactorCount_snocCol_zero, modInvFactor_snocCol_zero]
  rw [mem_modSubgroup_iff_modInvFactor_snocCol hq]
  constructor
  · intro hall
    refine ⟨?_, fun i _ ↦ hall i⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : modInvFactor q (snocCol M c) (modInvFactorCount q (snocCol M c)) = q :=
        (modInvFactor_eq_self_iff q (snocCol M c) _).mpr le_rfl
      have h2 : modInvFactor q M (modInvFactorCount q (snocCol M c)) < q :=
        (modInvFactor_lt_iff hq M _).mpr hlt
      rw [← hall, h1] at h2
      exact lt_irrefl _ h2
    · have h1 : modInvFactor q (snocCol M c) (modInvFactorCount q M) < q :=
        (modInvFactor_lt_iff hq (snocCol M c) _).mpr hgt
      have h2 : modInvFactor q M (modInvFactorCount q M) = q :=
        (modInvFactor_eq_self_iff q M _).mpr le_rfl
      rw [hall, h2] at h1
      exact lt_irrefl _ h1
  · rintro ⟨hcnt, hall⟩ i
    by_cases hi : i < modInvFactorCount q M
    · exact hall i hi
    · have hge : modInvFactorCount q M ≤ i := Nat.le_of_not_lt hi
      rw [(modInvFactor_eq_self_iff q (snocCol M c) i).mpr (hcnt ▸ hge),
        (modInvFactor_eq_self_iff q M i).mpr hge]

end ModInvariantFactors

/-! ### 3. Counting Solutions Modulo `q`: Lemma 2.2 (`Manuscript.tex`, lines 417--444) -/

section CountingSolutions

private lemma mem_modSolSet_rectDiagonal_zero_iff {m n : ℕ} (q : ℕ)
    (M : Matrix (Fin m) (Fin n) ℤ) (y : Fin n → ZMod q) :
    y ∈ modSolSet q (Matrix.rectDiagonal m n (fun i : Fin (intRank M) ↦ invFactor M i)) 0 ↔
      ∀ j : Fin n, (invFactor M j : ZMod q) * y j = 0 := by
  have hmap : (Matrix.rectDiagonal m n (fun i : Fin (intRank M) ↦ invFactor M i)).map
      (Int.castRingHom (ZMod q)) =
      Matrix.rectDiagonal m n (fun i : Fin (intRank M) ↦ (invFactor M i : ZMod q)) := by
    ext i j; simp only [Matrix.map_apply, Matrix.rectDiagonal_def, Matrix.of_apply]
    split_ifs <;> simp
  rw [mem_modSolSet_zero_iff, Matrix.modMulVec_apply, hmap, funext_iff]
  simp only [Matrix.rectDiagonal_mulVec_apply, Pi.zero_apply]
  constructor
  · intro hy j
    by_cases hj : (j : ℕ) < intRank M
    · have hjm : (j : ℕ) < m := lt_of_lt_of_le hj (intRank_le_left M)
      simpa [hj, j.isLt] using hy ⟨j, hjm⟩
    · rw [invFactor_eq_zero_of_ge M (Nat.le_of_not_lt hj), Int.cast_zero, zero_mul]
  · intro hy i
    by_cases hi : (i : ℕ) < intRank M
    · have hin : (i : ℕ) < n := lt_of_lt_of_le hi (intRank_le_right M)
      simpa [hi, hin] using hy ⟨i, hin⟩
    · rw [dite_eq_right (fun h ↦ hi h.1)]

/-- Homogeneous solution count: for `0 < q`, `Nat.card (modSolSet q M 0)` equals
`q ^ (n - intRank M) * ∏ j : Fin (intRank M), Nat.gcd q (invFactor M j).natAbs`. -/
theorem natCard_modSolSet_zero {m n q : ℕ} (hq : 0 < q) (M : Matrix (Fin m) (Fin n) ℤ) :
    Nat.card (modSolSet q M 0) =
      q ^ (n - intRank M) * ∏ j : Fin (intRank M), Nat.gcd q (invFactor M j).natAbs := by
  obtain ⟨P, Q, hSNF⟩ := exists_rect_snf_invFactor M
  let D := Matrix.rectDiagonal m n (fun i : Fin (intRank M) ↦ invFactor M i)
  have hcardD : Nat.card (modSolSet q M 0) = Nat.card (modSolSet q D 0) := by
    rw [← modSolSet_unit_mul_zero q P M,
      ← natCard_modSolSet_mul_unit q ((P : Matrix (Fin m) (Fin m) ℤ) * M) Q 0, hSNF]
  rw [hcardD]
  let eD : modSolSet q D 0 ≃ ∀ j : Fin n, {z : ZMod q // (invFactor M j : ZMod q) * z = 0} :=
    { toFun := fun y j ↦ ⟨y.1 j, (mem_modSolSet_rectDiagonal_zero_iff q M y.1).mp y.2 j⟩
      invFun := fun f ↦ ⟨fun j ↦ (f j).1,
        (mem_modSolSet_rectDiagonal_zero_iff q M _).mpr fun j ↦ (f j).2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ funext fun _ ↦ Subtype.ext rfl }
  rw [Nat.card_congr eD, Nat.card_pi]
  simp_rw [natCard_mul_eq_zero_zmod hq]
  let f : ℕ → ℕ := fun j ↦ Nat.gcd q (invFactor M j).natAbs
  have hrn : intRank M ≤ n := intRank_le_right M
  have hrange : Finset.range n = Finset.range (intRank M + (n - intRank M)) :=
    congrArg Finset.range (Nat.add_sub_of_le hrn).symm
  change (∏ j : Fin n, f j) = q ^ (n - intRank M) * ∏ j : Fin (intRank M), f j
  rw [Fin.prod_univ_eq_prod_range f n, hrange, Finset.prod_range_add,
    ← Fin.prod_univ_eq_prod_range]
  have htail : (∏ k ∈ Finset.range (n - intRank M), f (intRank M + k)) = q ^ (n - intRank M) := by
    trans (∏ _k ∈ Finset.range (n - intRank M), q)
    · refine Finset.prod_congr rfl fun k _ ↦ ?_
      dsimp [f]
      rw [invFactor_eq_zero_of_ge M (Nat.le_add_right _ _), Int.natAbs_zero, Nat.gcd_zero_right]
    · simp
  rw [htail, mul_comm]

/-- **Modular solution counting formula**: for `0 < q`, `Nat.card (modSolSet q M c)` equals
`q ^ (n - intRank M) * ∏ j : Fin (intRank M), Nat.gcd q (invFactor M j).natAbs` if
`[c]_q ∈ Col_q(M)`, and `0` otherwise. -/
theorem natCard_modSolSet {m n q : ℕ} (hq : 0 < q) (M : Matrix (Fin m) (Fin n) ℤ)
    (c : Fin m → ℤ)
    [Decidable (Matrix.intCastVecHom (Fin m) q c ∈ Matrix.modSubgroup q M)] :
    Nat.card (modSolSet q M c) =
      if Matrix.intCastVecHom (Fin m) q c ∈ Matrix.modSubgroup q M then
        q ^ (n - intRank M) * ∏ j : Fin (intRank M), Nat.gcd q (invFactor M j).natAbs
      else 0 := by
  split_ifs with hc
  · obtain ⟨x₀, hx₀⟩ := (modSolSet_nonempty_iff q M c).mpr hc
    rw [natCard_modSolSet_eq_zero_of_mem hx₀, natCard_modSolSet_zero hq M]
  · simp [(modSolSet_eq_empty_iff q M c).mpr hc]

/-- `Finset.filter` cardinality form of the modular solution counting formula over
`Fin n → ZMod q` (`[NeZero q]`). -/
theorem card_modSolSet {m n q : ℕ} [NeZero q] (M : Matrix (Fin m) (Fin n) ℤ)
    (c : Fin m → ℤ)
    [Decidable (Matrix.intCastVecHom (Fin m) q c ∈ Matrix.modSubgroup q M)] :
    (Finset.univ.filter fun x : Fin n → ZMod q ↦
        Matrix.modMulVec q M x = Matrix.intCastVecHom (Fin m) q c).card =
      if Matrix.intCastVecHom (Fin m) q c ∈ Matrix.modSubgroup q M then
        q ^ (n - intRank M) * ∏ j : Fin (intRank M), Nat.gcd q (invFactor M j).natAbs
      else 0 := by
  let S := Finset.univ.filter fun x : Fin n → ZMod q ↦
    Matrix.modMulVec q M x = Matrix.intCastVecHom (Fin m) q c
  have heq : S ≃ modSolSet q M c :=
    { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
      invFun := fun y ↦ ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_coe S, ← Nat.card_eq_fintype_card, Nat.card_congr heq]
  exact natCard_modSolSet (NeZero.pos q) M c

end CountingSolutions

/-! ### 4. Modular Projection and Surjectivity: Section 3.2 (`Manuscript.tex`, lines 929--984) -/

section ModularProjection

/-- The coordinatewise modular reduction homomorphism
`π_q : (Fin n → ZMod (p * q)) →+ (Fin n → ZMod q)` induced by `q ∣ p * q`. -/
def modReduceVec {n : ℕ} (p q : ℕ) : (Fin n → ZMod (p * q)) →+ (Fin n → ZMod q) where
  toFun x i := ZMod.castHom (dvd_mul_left q p) (ZMod q) (x i)
  map_zero' := funext fun _ ↦ map_zero (ZMod.castHom (dvd_mul_left q p) (ZMod q))
  map_add' x y :=
    funext fun i ↦ map_add (ZMod.castHom (dvd_mul_left q p) (ZMod q)) (x i) (y i)

/-- Definitional equation for `modReduceVec`. -/
theorem modReduceVec_def {n : ℕ} (p q : ℕ) (x : Fin n → ZMod (p * q)) :
    modReduceVec p q x = fun i ↦ ZMod.castHom (dvd_mul_left q p) (ZMod q) (x i) := by
  rfl

/-- Coordinate evaluation of `modReduceVec p q`. -/
@[simp, grind =]
theorem modReduceVec_apply {n : ℕ} (p q : ℕ) (x : Fin n → ZMod (p * q)) (i : Fin n) :
    modReduceVec p q x i = ZMod.castHom (dvd_mul_left q p) (ZMod q) (x i) := by
  rfl

/-- `modReduceVec p q` maps `[x]_{pq}` to `[x]_q` for every integer vector `x : Fin n → ℤ`. -/
@[simp]
theorem modReduceVec_intCastVecHom {n : ℕ} (p q : ℕ) (x : Fin n → ℤ) :
    modReduceVec p q (Matrix.intCastVecHom (Fin n) (p * q) x) =
      Matrix.intCastVecHom (Fin n) q x := by
  ext i; simp

/-- `modReduceVec p q` is surjective onto `Fin n → ZMod q`. -/
theorem modReduceVec_surjective {n : ℕ} (p q : ℕ) :
    Function.Surjective (modReduceVec (n := n) p q) := fun y ↦ by
  obtain ⟨x, rfl⟩ := Matrix.intCastVecHom_surjective (Fin n) q y
  exact ⟨Matrix.intCastVecHom (Fin n) (p * q) x, modReduceVec_intCastVecHom p q x⟩

/-- `modReduceVec p q` intertwines `Matrix.modMulVec (p * q) M` and `Matrix.modMulVec q M`. -/
theorem modReduceVec_modMulVec {m n : ℕ} (p q : ℕ) (M : Matrix (Fin m) (Fin n) ℤ)
    (x : Fin n → ZMod (p * q)) :
    modReduceVec p q (Matrix.modMulVec (p * q) M x) =
      Matrix.modMulVec q M (modReduceVec p q x) := by
  ext i
  simp [Matrix.modMulVec_apply, Matrix.mulVec, dotProduct]

/-- `modReduceVec p q` maps `modSolSet (p * q) M c` into `modSolSet q M c`. -/
theorem modReduceVec_mapsTo_modSolSet {m n : ℕ} (p q : ℕ) (M : Matrix (Fin m) (Fin n) ℤ)
    (c : Fin m → ℤ) :
    Set.MapsTo (modReduceVec p q) (modSolSet (p * q) M c) (modSolSet q M c) := by
  intro x hx
  rw [mem_modSolSet_iff, ← modReduceVec_modMulVec, mem_modSolSet_iff.mp hx,
    modReduceVec_intCastVecHom]

/-- Image inclusion `modReduceVec p q '' modSolSet (p * q) M c ⊆ modSolSet q M c`. -/
theorem image_modReduceVec_modSolSet_subset {m n : ℕ} (p q : ℕ) (M : Matrix (Fin m) (Fin n) ℤ)
    (c : Fin m → ℤ) :
    modReduceVec p q '' modSolSet (p * q) M c ⊆ modSolSet q M c :=
  (modReduceVec_mapsTo_modSolSet p q M c).image_subset

/-- Solvability modulo `p * q` implies solvability modulo `q`. -/
theorem mem_modSubgroup_of_mem_mul {m n p q : ℕ} {M : Matrix (Fin m) (Fin n) ℤ}
    {c : Fin m → ℤ}
    (hc : Matrix.intCastVecHom (Fin m) (p * q) c ∈ Matrix.modSubgroup (p * q) M) :
    Matrix.intCastVecHom (Fin m) q c ∈ Matrix.modSubgroup q M := by
  obtain ⟨x, hx⟩ := (modSolSet_nonempty_iff (p * q) M c).mpr hc
  exact (modSolSet_nonempty_iff q M c).mp
    ⟨modReduceVec p q x, modReduceVec_mapsTo_modSolSet p q M c hx⟩

/-- Restriction `π_q|_{V_{pq}(M, c)} : modSolSet (p * q) M c → modSolSet q M c` of `modReduceVec`.
-/
def modReduceSolMap {m n : ℕ} (p q : ℕ) (M : Matrix (Fin m) (Fin n) ℤ) (c : Fin m → ℤ) :
    modSolSet (p * q) M c → modSolSet q M c :=
  (modReduceVec_mapsTo_modSolSet p q M c).restrict _ _ _

/-- Definitional equation for `modReduceSolMap`. -/
theorem modReduceSolMap_def {m n : ℕ} (p q : ℕ) (M : Matrix (Fin m) (Fin n) ℤ) (c : Fin m → ℤ) :
    modReduceSolMap p q M c = (modReduceVec_mapsTo_modSolSet p q M c).restrict _ _ _ := by
  rfl

/-- Underlying vector of `modReduceSolMap p q M c x`. -/
@[simp, grind =]
theorem coe_modReduceSolMap_apply {m n : ℕ} (p q : ℕ) (M : Matrix (Fin m) (Fin n) ℤ)
    (c : Fin m → ℤ) (x : modSolSet (p * q) M c) :
    (modReduceSolMap p q M c x : Fin n → ZMod q) = modReduceVec p q x.1 := by
  rfl

/-- Equivalence `gcd(p, d) * gcd(q, d) ∣ gcd(p * q, d) ↔ gcd(p, d) * gcd(q, d) ∣ d`. -/
theorem mul_gcd_dvd_gcd_iff {p q d : ℕ} :
    Nat.gcd p d * Nat.gcd q d ∣ Nat.gcd (p * q) d ↔ Nat.gcd p d * Nat.gcd q d ∣ d := by
  rw [Nat.dvd_gcd_iff,
    and_iff_right (Nat.mul_dvd_mul (Nat.gcd_dvd_left p d) (Nat.gcd_dvd_left q d))]

private lemma surjective_zmod_ker_castHom_iff {p q d : ℕ} (hp : 0 < p) (hq : 0 < q) :
    (∀ v : ZMod q, (d : ZMod q) * v = 0 →
      ∃ u : ZMod (p * q), (d : ZMod (p * q)) * u = 0 ∧
        ZMod.castHom (dvd_mul_left q p) (ZMod q) u = v) ↔
      Nat.gcd p d * Nat.gcd q d ∣ d := by
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero (p * q) := ⟨(Nat.mul_pos hp hq).ne'⟩
  have hlift_iff : ∀ v : ZMod q,
      (∃ u : ZMod (p * q), (d : ZMod (p * q)) * u = 0 ∧
        ZMod.castHom (dvd_mul_left q p) (ZMod q) u = v) ↔
        Nat.gcd p d * q ∣ d * v.val := fun v ↦ by
    constructor
    · rintro ⟨u, hu0, hcast⟩
      have hmod : (u.val : ZMod q) = (v.val : ZMod q) := by
        simpa [ZMod.castHom_apply, ZMod.cast_natCast (dvd_mul_left q p),
          ZMod.natCast_zmod_val] using hcast
      have hqdvd : (q : ℤ) ∣ (v.val : ℤ) - (u.val : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
          Int.cast_natCast, hmod, sub_self]
      obtain ⟨k, hk⟩ := hqdvd
      have hu_eq : (u.val : ℤ) = (v.val : ℤ) - (q : ℤ) * k := by linarith
      have hpqdvd : ((p * q : ℕ) : ℤ) ∣ (d : ℤ) * (u.val : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rwa [ZMod.natCast_zmod_val]
      obtain ⟨m, hm⟩ := hpqdvd
      have hlin : ((d * v.val : ℕ) : ℤ) =
          ((d * q : ℕ) : ℤ) * k + ((p * q : ℕ) : ℤ) * m := by
        push_cast at hm ⊢
        calc (d : ℤ) * (v.val : ℤ)
            = (d : ℤ) * ((u.val : ℤ) + (q : ℤ) * k) := by rw [hu_eq]; ring
          _ = (d : ℤ) * (u.val : ℤ) + (d : ℤ) * (q : ℤ) * k := by ring
          _ = (p : ℤ) * (q : ℤ) * m + (d : ℤ) * (q : ℤ) * k := by rw [hm]
          _ = (d : ℤ) * (q : ℤ) * k + (p : ℤ) * (q : ℤ) * m := by ring
      have hgcdZ : ((Nat.gcd (d * q) (p * q) : ℕ) : ℤ) ∣ ((d * v.val : ℕ) : ℤ) := by
        rw [hlin]
        exact dvd_add
          (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) k)
          (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) m)
      have hgcdN : Nat.gcd (d * q) (p * q) ∣ d * v.val := Int.natCast_dvd_natCast.mp hgcdZ
      rwa [Nat.gcd_mul_right, Nat.gcd_comm] at hgcdN
    · intro hdvd
      have hgcdN : Nat.gcd (d * q) (p * q) ∣ d * v.val := by
        rwa [Nat.gcd_mul_right, Nat.gcd_comm]
      obtain ⟨t, ht⟩ := hgcdN
      have hbez := Int.gcd_eq_gcd_ab (d * q : ℕ) (p * q : ℕ)
      rw [Int.gcd_natCast_natCast] at hbez
      let A : ℤ := Int.gcdA (d * q : ℕ) (p * q : ℕ)
      let B : ℤ := Int.gcdB (d * q : ℕ) (p * q : ℕ)
      let k : ℤ := A * (t : ℤ)
      let u : ZMod (p * q) := ((v.val : ℤ) - k * (q : ℤ) : ℤ)
      refine ⟨u, ?_, ?_⟩
      · have hdvd_u : ((p * q : ℕ) : ℤ) ∣ (d : ℤ) * ((v.val : ℤ) - k * (q : ℤ)) := by
          refine ⟨B * (t : ℤ), ?_⟩
          have htZ : (d : ℤ) * (v.val : ℤ) =
              ((Nat.gcd (d * q) (p * q) : ℕ) : ℤ) * (t : ℤ) := by
            exact_mod_cast ht
          change (d : ℤ) * ((v.val : ℤ) - A * (t : ℤ) * (q : ℤ)) =
            ((p * q : ℕ) : ℤ) * (B * (t : ℤ))
          have hbez' : ((Nat.gcd (d * q) (p * q) : ℕ) : ℤ) =
              (d : ℤ) * (q : ℤ) * A + ((p * q : ℕ) : ℤ) * B := by
            simpa [A, B, Nat.cast_mul, mul_assoc] using hbez
          rw [sub_eq_add_neg, mul_add, htZ, hbez']
          ring
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p * q)).mpr hdvd_u
        simpa [u] using h0
      · dsimp only [u]
        rw [map_intCast, Int.cast_sub, Int.cast_natCast, Int.cast_mul, Int.cast_natCast,
          ZMod.natCast_self, mul_zero, sub_zero, ZMod.natCast_zmod_val]
  simp_rw [hlift_iff]
  constructor
  · intro hall
    by_cases hg1 : Nat.gcd q d = 1
    · rw [hg1, mul_one]; exact Nat.gcd_dvd_right p d
    · have hg_pos : 0 < Nat.gcd q d := Nat.gcd_pos_of_pos_left d hq
      have hg_gt : 1 < Nat.gcd q d := lt_of_le_of_ne hg_pos (Ne.symm hg1)
      let v₀ : ℕ := q / Nat.gcd q d
      have hv₀_lt : v₀ < q := Nat.div_lt_self hq hg_gt
      have hv₀_zero : (d : ZMod q) * (v₀ : ZMod q) = 0 := by
        rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
        have heq : d * v₀ = (d / Nat.gcd q d) * q := by
          have h1 : d = (d / Nat.gcd q d) * Nat.gcd q d :=
            (Nat.div_mul_cancel (Nat.gcd_dvd_right q d)).symm
          calc d * v₀ = ((d / Nat.gcd q d) * Nat.gcd q d) * (q / Nat.gcd q d) := by
                conv_lhs => rw [h1]
            _ = (d / Nat.gcd q d) * (Nat.gcd q d * (q / Nat.gcd q d)) := by ring
            _ = (d / Nat.gcd q d) * q := by
                rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left q d)]
        rw [heq]; exact dvd_mul_left q _
      have hdvd₀ := hall (v₀ : ZMod q) hv₀_zero
      rw [ZMod.val_natCast_of_lt hv₀_lt] at hdvd₀
      have hmul := Nat.mul_dvd_mul_right hdvd₀ (Nat.gcd q d)
      have hrhs : d * v₀ * Nat.gcd q d = d * q := by
        rw [mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_left q d)]
      have hlhs : Nat.gcd p d * q * Nat.gcd q d = (Nat.gcd p d * Nat.gcd q d) * q := by ring
      rw [hrhs, hlhs] at hmul
      exact (Nat.mul_dvd_mul_iff_right hq).mp hmul
  · intro hdvd v hv0
    have hqdvd : q ∣ d * v.val := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
      exact hv0
    have hq_gcd : q ∣ Nat.gcd q d * v.val := by
      rw [← Nat.gcd_mul_right]
      exact Nat.dvd_gcd (dvd_mul_right q v.val) hqdvd
    have hmul : Nat.gcd p d * q ∣ (Nat.gcd p d * Nat.gcd q d) * v.val := by
      rw [mul_assoc]
      exact Nat.mul_dvd_mul_left (Nat.gcd p d) hq_gcd
    exact hmul.trans (Nat.mul_dvd_mul_right hdvd v.val)

private lemma surjective_iff_of_equiv_comm {A B C D : Type*} (e₁ : A ≃ B) (e₂ : C ≃ D)
    (f : A → C) (g : B → D) (hcomm : ∀ x, e₂ (f x) = g (e₁ x)) :
    Function.Surjective f ↔ Function.Surjective g := by
  constructor
  · intro hf d
    obtain ⟨b, hb⟩ := hf (e₂.symm d)
    refine ⟨e₁ b, ?_⟩
    rw [← hcomm, hb, e₂.apply_symm_apply]
  · intro hg c
    obtain ⟨b, hb⟩ := hg (e₂ c)
    refine ⟨e₁.symm b, ?_⟩
    apply e₂.injective
    rw [hcomm, e₁.apply_symm_apply, hb]

private lemma surjective_modReduceSolMap_iff_zero {m n p q : ℕ}
    {M : Matrix (Fin m) (Fin n) ℤ} {c : Fin m → ℤ}
    (hc : Matrix.intCastVecHom (Fin m) (p * q) c ∈ Matrix.modSubgroup (p * q) M) :
    Function.Surjective (modReduceSolMap p q M c) ↔
      Function.Surjective (modReduceSolMap p q M 0) := by
  obtain ⟨y₀, hy₀⟩ := hc
  obtain ⟨x₀, rfl⟩ := Matrix.intCastVecHom_surjective (Fin n) (p * q) y₀
  have hx₀_pq : Matrix.intCastVecHom (Fin n) (p * q) x₀ ∈ modSolSet (p * q) M c := hy₀
  have hx₀_q : Matrix.intCastVecHom (Fin n) q x₀ ∈ modSolSet q M c := by
    rw [← modReduceVec_intCastVecHom p q x₀]
    exact modReduceVec_mapsTo_modSolSet p q M c hx₀_pq
  exact surjective_iff_of_equiv_comm (modSolSetTranslateEquiv hx₀_pq)
    (modSolSetTranslateEquiv hx₀_q) (modReduceSolMap p q M c) (modReduceSolMap p q M 0)
    fun x ↦ Subtype.ext (by simp [map_sub])

private def setEqEquiv {α : Type*} {s t : Set α} (h : s = t) : s ≃ t :=
  ⟨fun x ↦ ⟨x.1, h ▸ x.2⟩, fun y ↦ ⟨y.1, h.symm ▸ y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- **Modular projection surjectivity criterion (`ℕ` form)**: for `0 < p`, `0 < q`, and
`[c]_{pq} ∈ Col_{pq}(M)`, `modReduceSolMap p q M c` is surjective onto `modSolSet q M c` if and
only if `gcd(p, |d_i|) * gcd(q, |d_i|) ∣ |d_i|` for every invariant factor `d_i`
(`i : Fin (intRank M)`) of `M`. -/
theorem surjective_modReduceSolMap_iff {m n p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (M : Matrix (Fin m) (Fin n) ℤ) (c : Fin m → ℤ)
    (hc : Matrix.intCastVecHom (Fin m) (p * q) c ∈ Matrix.modSubgroup (p * q) M) :
    Function.Surjective (modReduceSolMap p q M c) ↔
      ∀ i : Fin (intRank M),
        Nat.gcd p (invFactor M i).natAbs * Nat.gcd q (invFactor M i).natAbs ∣
          (invFactor M i).natAbs := by
  rw [surjective_modReduceSolMap_iff_zero hc]
  obtain ⟨P, Q, hSNF⟩ := exists_rect_snf_invFactor M
  let D := Matrix.rectDiagonal m n (fun i : Fin (intRank M) ↦ invFactor M i)
  let ψ (a : ℕ) : modSolSet a M 0 ≃ modSolSet a D 0 :=
    (setEqEquiv (modSolSet_unit_mul_zero a P M).symm).trans
      (((modSolSetMulUnitEquiv a ((P : Matrix (Fin m) (Fin m) ℤ) * M) Q 0).symm).trans
        (setEqEquiv (congrArg (fun X ↦ modSolSet a X 0) hSNF)))
  have hsurjD : Function.Surjective (modReduceSolMap p q M 0) ↔
      Function.Surjective (modReduceSolMap p q D 0) :=
    surjective_iff_of_equiv_comm (ψ (p * q)) (ψ q)
      (modReduceSolMap p q M 0) (modReduceSolMap p q D 0) fun x ↦ Subtype.ext <| by
        change Matrix.modMulVec q (↑Q⁻¹ : Matrix (Fin n) (Fin n) ℤ) (modReduceVec p q x.1) =
          modReduceVec p q (Matrix.modMulVec (p * q) (↑Q⁻¹ : Matrix (Fin n) (Fin n) ℤ) x.1)
        exact (modReduceVec_modMulVec p q (↑Q⁻¹ : Matrix (Fin n) (Fin n) ℤ) x.1).symm
  rw [hsurjD]
  have hcoord_iff : Function.Surjective (modReduceSolMap p q D 0) ↔
      ∀ i : Fin (intRank M), ∀ v : ZMod q, ((invFactor M i).natAbs : ZMod q) * v = 0 →
        ∃ u : ZMod (p * q), ((invFactor M i).natAbs : ZMod (p * q)) * u = 0 ∧
          ZMod.castHom (dvd_mul_left q p) (ZMod q) u = v := by
    have hpos_cast : ∀ (a : ℕ) (i : Fin (intRank M)),
        (invFactor M i : ZMod a) = ((invFactor M i).natAbs : ZMod a) := fun a i ↦ by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (invFactor_pos M i.isLt).le]
    constructor
    · intro hsurj i v hv
      let j₀ : Fin n := ⟨i, lt_of_lt_of_le i.isLt (intRank_le_right M)⟩
      let y : Fin n → ZMod q := Pi.single j₀ v
      have hy : y ∈ modSolSet q D 0 := by
        rw [mem_modSolSet_rectDiagonal_zero_iff]
        intro j
        by_cases hj : j = j₀
        · subst hj
          simpa [y, j₀, hpos_cast q i] using hv
        · simp [y, Pi.single_eq_of_ne hj]
      obtain ⟨x, hx⟩ := hsurj ⟨y, hy⟩
      refine ⟨x.1 j₀, ?_, ?_⟩
      · have hxj := (mem_modSolSet_rectDiagonal_zero_iff (p * q) M x.1).mp x.2 j₀
        simpa [j₀, hpos_cast (p * q) i] using hxj
      · have hcast := congrFun (congrArg Subtype.val hx) j₀
        simpa [y] using hcast
    · intro hall ⟨y, hy⟩
      have hy_coord := (mem_modSolSet_rectDiagonal_zero_iff q M y).mp hy
      have hex : ∀ j : Fin n, ∃ u : ZMod (p * q),
          (invFactor M j : ZMod (p * q)) * u = 0 ∧
            ZMod.castHom (dvd_mul_left q p) (ZMod q) u = y j := fun j ↦ by
        by_cases hj : (j : ℕ) < intRank M
        · have hyj := hy_coord j
          rw [hpos_cast q ⟨j, hj⟩] at hyj
          obtain ⟨u, hu0, hucast⟩ := hall ⟨j, hj⟩ (y j) hyj
          exact ⟨u, by rwa [hpos_cast (p * q) ⟨j, hj⟩], hucast⟩
        · obtain ⟨u, hucast⟩ := zmod_castHom_surjective (dvd_mul_left q p) (y j)
          refine ⟨u, ?_, hucast⟩
          rw [invFactor_eq_zero_of_ge M (Nat.le_of_not_lt hj), Int.cast_zero, zero_mul]
      choose x hx using hex
      exact ⟨⟨x, (mem_modSolSet_rectDiagonal_zero_iff (p * q) M x).mpr fun j ↦ (hx j).1⟩,
        Subtype.ext (funext fun j ↦ (hx j).2)⟩
  rw [hcoord_iff]
  exact forall_congr' fun _ ↦ surjective_zmod_ker_castHom_iff hp hq

/-- **Modular projection surjectivity criterion (`ℤ` form)**: integer divisibility formulation of
`surjective_modReduceSolMap_iff`. -/
theorem surjective_modReduceSolMap_iff_int {m n p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (M : Matrix (Fin m) (Fin n) ℤ) (c : Fin m → ℤ)
    (hc : Matrix.intCastVecHom (Fin m) (p * q) c ∈ Matrix.modSubgroup (p * q) M) :
    Function.Surjective (modReduceSolMap p q M c) ↔
      ∀ i : Fin (intRank M),
        (Int.gcd p (invFactor M i) : ℤ) * (Int.gcd q (invFactor M i) : ℤ) ∣ invFactor M i := by
  rw [surjective_modReduceSolMap_iff hp hq M c hc]
  refine forall_congr' fun i ↦ ?_
  have hi_nn : 0 ≤ invFactor M i := (invFactor_pos M i.isLt).le
  conv_rhs => rw [← Int.natAbs_of_nonneg hi_nn]
  simp only [Int.gcd, Int.natAbs_natCast, ← Int.natCast_mul, Int.natCast_dvd_natCast]

end ModularProjection

end Papers.arxiv_2601_02912
