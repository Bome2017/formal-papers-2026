module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Rondelli, "Z-Sigil: A Public-Key
   Cryptosystem with Chained Selection over a Fiber Bundle of Module-Lattice Keys",
   arXiv:2609.38668 (v1), https://arxiv.org/abs/2609.38668. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SignedPermutation.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2609_38668.NegacyclicAndBundle

import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Transport, Integral Isometries, Norm Gaps, and Chart Transitions

Formalizes Section 13 (`\label{sec:transport}`) and Appendices D.2–D.3 of Andrea Rondelli,
*"Z-Sigil: A Public-Key Cryptosystem with Chained Selection over a Fiber Bundle of Module-Lattice
Keys"* (`arXiv:2609.38668v1`, lines 1037–1097 and 1402–1434) in `Papers.«arxiv-2609.38668»`:

* **Sec 13.2 (`\eqref{eq:transported}`)**: `IsClosedPath`, `pathTransport`, `loopHolonomy`,
  `pathTransport_append_tail`, `pathTransport_reverse`, `pathTransport_eq_of_trivial_holonomy`,
  `iteratedTransport`, `iteratedTransport_commute`, `transported_key_rel_comm`,
  `transported_key_rel_conj`, `transported_secret_recovery`, `transported_public_recovery`.
* **Sec 13.3, Prop 13.1 (`\label{prop:isometry}`)**: `intMat_map_cast_mem_orthogonalGroup_iff`,
  `IntegralOrthogonalGroup`, `signedPermMatrix`, `exists_signedPerm_of_transpose_mul_self`,
  `signedPermToIntegralOrthogonal`, `signedPermToIntegralOrthogonal_bijective`,
  `signedPermEquivIntegralOrthogonal`, `card_integralOrthogonalGroup`.
* **Sec 13.3, Cor 13.2 (`\label{cor:monomial}`)**: `integral_isometry_of_preserves_sq_norm`,
  `integral_isometry_of_preserves_sq_norm_on_box`, `monomialShiftSignedPerm`,
  `intCoeffEquiv_signedMonomial_mul`, `scalarMonomialMatrix`, `scalarMonomialMatrix_commute`,
  `negacyclicIntXUnit`, `orderOf_negacyclicIntXUnit`, `monomialUnitSubgroup`,
  `monomialUnitSubgroup_isCyclic`, `mem_monomialUnitSubgroup_iff`,
  `natCard_monomialUnitSubgroup`, `natCard_monomialUnitSubgroup_256`.
* **Sec 13.3 & App D.3, Prop D.1 (`\label{prop:normgap}`)**: `intMatOpNorm`,
  `sq_norm_mulVec_le_opNorm_sq`, `isSignedPerm_of_det_ne_zero_of_opNorm_lt_sqrt_two`,
  `sqrt_3490_div_2400_lt_sqrt_two`, `isSignedPerm_of_det_ne_zero_of_opNorm_le_budget`.
* **App D.2 (`\eqref{eq:chart}`, `\eqref{eq:dual}`)**: `chart_cocycle_mulVec`,
  `chart_cocycle_conj`, `dual_cocycle_mulVec`, `chart_key_rel`, `dual_key_rel`,
  `vecInner_chart_dual`, `decryption_residual_chart_invariant`.

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2609_38668

open scoped Matrix
open Matrix (GeneralLinearGroup)

/-! ### Discrete connection, holonomy, and iterated algebraic transport -/
section DiscreteTransport

/-- Predicate asserting that `γ : List P` is nonempty and closes at its start vertex. -/
@[expose] def IsClosedPath {P : Type*} (γ : List P) : Prop :=
  ∃ h : γ ≠ [], γ.head h = γ.getLast h
/-- Definitional expansion of `IsClosedPath`. -/
theorem isClosedPath_def {P : Type*} (γ : List P) :
    IsClosedPath γ = (∃ h : γ ≠ [], γ.head h = γ.getLast h) := rfl
/-- Characterization of `IsClosedPath`. -/
@[simp] theorem isClosedPath_iff {P : Type*} (γ : List P) :
    IsClosedPath γ ↔ ∃ h : γ ≠ [], γ.head h = γ.getLast h := Iff.rfl

/-- Parallel transport along `p : List P` multiplying `U_{e_ℓ} ⋯ U_{e_1}` along edges. -/
@[expose] noncomputable def pathTransport {P : Type*} {q n k : ℕ}
    (U : P → P → GeneralLinearGroup (Fin k) (NegacyclicRing q n)) :
    List P → GeneralLinearGroup (Fin k) (NegacyclicRing q n)
  | [] => 1
  | [_] => 1
  | x :: y :: rest => pathTransport U (y :: rest) * U x y
/-- Parallel transport along an empty path is `1`. -/
@[simp] theorem pathTransport_nil {P : Type*} {q n k : ℕ}
    (U : P → P → GeneralLinearGroup (Fin k) (NegacyclicRing q n)) : pathTransport U [] = 1 := rfl
/-- Parallel transport along a single-vertex path is `1`. -/
@[simp] theorem pathTransport_singleton {P : Type*} {q n k : ℕ}
    (U : P → P → GeneralLinearGroup (Fin k) (NegacyclicRing q n)) (x : P) :
    pathTransport U [x] = 1 := rfl
/-- Step-unfolding equation for `pathTransport`. -/
@[simp] theorem pathTransport_cons_cons {P : Type*} {q n k : ℕ}
    (U : P → P → GeneralLinearGroup (Fin k) (NegacyclicRing q n)) (x y : P) (rest : List P) :
    pathTransport U (x :: y :: rest) = pathTransport U (y :: rest) * U x y := rfl

/-- Holonomy `Hol(γ)` of a closed path `γ : List P` under a discrete connection `U`. -/
@[expose] noncomputable def loopHolonomy {P : Type*} {q n k : ℕ}
    (U : P → P → GeneralLinearGroup (Fin k) (NegacyclicRing q n)) (γ : List P) :
    GeneralLinearGroup (Fin k) (NegacyclicRing q n) := pathTransport U γ
/-- Definitional expansion of `loopHolonomy`. -/
theorem loopHolonomy_def {P : Type*} {q n k : ℕ}
    (U : P → P → GeneralLinearGroup (Fin k) (NegacyclicRing q n)) (γ : List P) :
    loopHolonomy U γ = pathTransport U γ := rfl
/-- Evaluation of `loopHolonomy` as `pathTransport`. -/
@[simp] theorem loopHolonomy_apply {P : Type*} {q n k : ℕ}
    (U : P → P → GeneralLinearGroup (Fin k) (NegacyclicRing q n)) (γ : List P) :
    loopHolonomy U γ = pathTransport U γ := rfl

/-- Concatenation law for `pathTransport` when `p.getLast = r.head`. -/
theorem pathTransport_append_tail {P : Type*} {q n k : ℕ}
    (U : P → P → GeneralLinearGroup (Fin k) (NegacyclicRing q n)) :
    ∀ (p r : List P) (hp : p ≠ []) (hr : r ≠ []), p.getLast hp = r.head hr →
      pathTransport U (p ++ r.tail) = pathTransport U r * pathTransport U p
  | [], _, hp, _, _ => absurd rfl hp
  | [x], r, _, hr, hjoin => by
    cases r with
    | nil => exact absurd rfl hr
    | cons y t =>
      obtain rfl : x = y := by simpa using hjoin
      simp
  | x :: y :: rest, r, _, hr, hjoin => by
    have hyr : y :: rest ≠ [] := List.cons_ne_nil y rest
    have ih := pathTransport_append_tail U (y :: rest) r hyr hr
      (by simpa [List.getLast_cons hyr] using hjoin)
    change pathTransport U (x :: y :: (rest ++ r.tail)) =
      pathTransport U r * pathTransport U (x :: y :: rest)
    rw [pathTransport_cons_cons, ← List.cons_append, ih, pathTransport_cons_cons, mul_assoc]

/-- Reversing a path inverts `pathTransport` under `U y x = (U x y)⁻¹`. -/
theorem pathTransport_reverse {P : Type*} {q n k : ℕ}
    (U : P → P → GeneralLinearGroup (Fin k) (NegacyclicRing q n))
    (hrev : ∀ x y : P, U y x = (U x y)⁻¹) :
    ∀ p : List P, pathTransport U p.reverse = (pathTransport U p)⁻¹
  | [] => by simp
  | [x] => by simp
  | x :: y :: rest => by
    have ih := pathTransport_reverse U hrev (y :: rest)
    have hne : (y :: rest).reverse ≠ [] := List.reverse_ne_nil_iff.mpr (List.cons_ne_nil y rest)
    have hcat := pathTransport_append_tail U (y :: rest).reverse [y, x] hne (by simp) (by simp)
    rw [show (x :: y :: rest).reverse = (y :: rest).reverse ++ [y, x].tail by simp, hcat, ih,
      pathTransport_cons_cons, pathTransport_singleton, one_mul, hrev x y,
      pathTransport_cons_cons, mul_inv_rev]

private lemma append_reverse_tail_isClosedPath {P : Type*} {p₁ p₂ : List P}
    (hp₁ : p₁ ≠ []) (hp₂ : p₂ ≠ [])
    (hhead : p₁.head hp₁ = p₂.head hp₂) (hlast : p₁.getLast hp₁ = p₂.getLast hp₂) :
    IsClosedPath (p₁ ++ p₂.reverse.tail) := by
  have hne : p₁ ++ p₂.reverse.tail ≠ [] := List.append_ne_nil_of_left_ne_nil hp₁ _
  refine ⟨hne, ?_⟩; rw [List.head_append_of_ne_nil hp₁]
  by_cases htail : p₂.reverse.tail = []
  · rcases List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hp₂) with ⟨a, l, hrev⟩
    have hl : l = [] := by simpa [hrev] using htail
    have hp₂_eq : p₂ = [a] := by simpa [hl] using congrArg List.reverse hrev
    subst hp₂_eq; simp [hhead, hlast]
  · rw [List.getLast_append_of_ne_nil hne htail, List.getLast_tail htail,
      List.getLast_reverse, hhead]

/-- Trivial holonomy on all closed paths implies path-independent transport (Section 13.2). -/
theorem pathTransport_eq_of_trivial_holonomy {P : Type*} {q n k : ℕ}
    (U : P → P → GeneralLinearGroup (Fin k) (NegacyclicRing q n))
    (hrev : ∀ x y : P, U y x = (U x y)⁻¹)
    (htriv : ∀ γ : List P, IsClosedPath γ → loopHolonomy U γ = 1)
    {p₁ p₂ : List P} (hp₁ : p₁ ≠ []) (hp₂ : p₂ ≠ [])
    (hhead : p₁.head hp₁ = p₂.head hp₂) (hlast : p₁.getLast hp₁ = p₂.getLast hp₂) :
    pathTransport U p₁ = pathTransport U p₂ := by
  have hcat := pathTransport_append_tail U p₁ p₂.reverse hp₁
    (List.reverse_ne_nil_iff.mpr hp₂) (by rw [hlast, List.head_reverse])
  have hhol : pathTransport U (p₁ ++ p₂.reverse.tail) = 1 := by
    simpa [loopHolonomy_def] using htriv _ (append_reverse_tail_isClosedPath hp₁ hp₂ hhead hlast)
  rw [hhol, pathTransport_reverse U hrev p₂] at hcat
  exact (eq_of_inv_mul_eq_one hcat.symm).symm

/-- Iterated transport prefix `V_0 = I_k`, `V_{i+1} = U_i * V_i` (Section 13.2). -/
@[expose] noncomputable def iteratedTransport {q n k : ℕ}
    (U : ℕ → GeneralLinearGroup (Fin k) (NegacyclicRing q n)) :
    ℕ → GeneralLinearGroup (Fin k) (NegacyclicRing q n)
  | 0 => 1
  | i + 1 => U i * iteratedTransport U i
/-- Base step `iteratedTransport U 0 = 1`. -/
@[simp] theorem iteratedTransport_zero {q n k : ℕ}
    (U : ℕ → GeneralLinearGroup (Fin k) (NegacyclicRing q n)) : iteratedTransport U 0 = 1 := rfl
/-- Recursive step `iteratedTransport U (i + 1) = U i * iteratedTransport U i`. -/
@[simp] theorem iteratedTransport_succ {q n k : ℕ}
    (U : ℕ → GeneralLinearGroup (Fin k) (NegacyclicRing q n)) (i : ℕ) :
    iteratedTransport U (i + 1) = U i * iteratedTransport U i := rfl
/-- If every step `U j` (`j < i`) commutes with `A`, then `V_i` commutes with `A`. -/
theorem iteratedTransport_commute {q n k : ℕ}
    (U : ℕ → GeneralLinearGroup (Fin k) (NegacyclicRing q n))
    (A : Matrix (Fin k) (Fin k) (NegacyclicRing q n)) (i : ℕ)
    (hcomm : ∀ j < i, (U j).1 * A = A * (U j).1) :
    (iteratedTransport U i).1 * A = A * (iteratedTransport U i).1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iteratedTransport_succ, Units.val_mul, Matrix.mul_assoc,
      ih (fun j hj ↦ hcomm j (Nat.lt_succ_of_lt hj)), ← Matrix.mul_assoc,
      hcomm i (Nat.lt_succ_self i), Matrix.mul_assoc]
/-- Transported key relation `b^(i) = A s^(i) + e^(i)` under commuting maps
(`\eqref{eq:transported}`). -/
theorem transported_key_rel_comm {q n k : ℕ}
    (U : ℕ → GeneralLinearGroup (Fin k) (NegacyclicRing q n))
    (A : Matrix (Fin k) (Fin k) (NegacyclicRing q n))
    (s_star e_star b_star : Fin k → NegacyclicRing q n) (hb : b_star = A *ᵥ s_star + e_star)
    (i : ℕ) (hcomm : ∀ j < i, (U j).1 * A = A * (U j).1) :
    (iteratedTransport U i).1 *ᵥ b_star =
      A *ᵥ ((iteratedTransport U i).1 *ᵥ s_star) + (iteratedTransport U i).1 *ᵥ e_star := by
  rw [hb, Matrix.mulVec_add, Matrix.mulVec_mulVec, iteratedTransport_commute U A i hcomm,
    ← Matrix.mulVec_mulVec]
/-- Transported key relation `b^(i) = (V_i A V_i⁻¹) s^(i) + e^(i)` without commutation. -/
theorem transported_key_rel_conj {q n k : ℕ}
    (U : ℕ → GeneralLinearGroup (Fin k) (NegacyclicRing q n))
    (A : Matrix (Fin k) (Fin k) (NegacyclicRing q n))
    (s_star e_star b_star : Fin k → NegacyclicRing q n) (hb : b_star = A *ᵥ s_star + e_star)
    (i : ℕ) :
    (iteratedTransport U i).1 *ᵥ b_star =
      ((iteratedTransport U i).1 * A * (iteratedTransport U i)⁻¹.1) *ᵥ
        ((iteratedTransport U i).1 *ᵥ s_star) + (iteratedTransport U i).1 *ᵥ e_star := by
  rw [hb, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; simp [Matrix.mul_assoc]
/-- Invertibility exposure: knowing `V` and `s_i = V s^\star` recovers `s^\star = V⁻¹ s_i`. -/
theorem transported_secret_recovery {q n k : ℕ}
    (V : GeneralLinearGroup (Fin k) (NegacyclicRing q n))
    (s_star s_i : Fin k → NegacyclicRing q n) (hs : s_i = V.1 *ᵥ s_star) :
    V⁻¹.1 *ᵥ s_i = s_star := by
  rw [hs, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
/-- Invertibility exposure for public keys: `V⁻¹ (V b^\star) = b^\star` (Section 13.2). -/
theorem transported_public_recovery {q n k : ℕ}
    (V : GeneralLinearGroup (Fin k) (NegacyclicRing q n))
    (b_star : Fin k → NegacyclicRing q n) : V⁻¹.1 *ᵥ (V.1 *ᵥ b_star) = b_star :=
  transported_secret_recovery V b_star (V.1 *ᵥ b_star) rfl

end DiscreteTransport

/-! ### Proposition 13.1: Integral isometries are signed permutations -/
section IntegralIsometries

/-- Real orthogonal group membership of an integer matrix is equivalent to `Mᵀ * M = 1`. -/
theorem intMat_map_cast_mem_orthogonalGroup_iff {N : ℕ} (M : Matrix (Fin N) (Fin N) ℤ) :
    M.map (Int.cast : ℤ → ℝ) ∈ Matrix.orthogonalGroup (Fin N) ℝ ↔ Mᵀ * M = 1 := by
  rw [Matrix.mem_orthogonalGroup_iff']
  have hcast : (M.map (Int.cast : ℤ → ℝ))ᵀ * M.map (Int.cast : ℤ → ℝ) =
      (Mᵀ * M).map (Int.cast : ℤ → ℝ) := by
    ext i j; simp [Matrix.mul_apply, Matrix.transpose_apply]
  rw [hcast]
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ Int.cast_injective (α := ℝ) ?_,
    fun h ↦ by rw [h]; ext i j; simp [Matrix.one_apply]⟩
  simpa [Matrix.one_apply] using congrArg (fun X : Matrix (Fin N) (Fin N) ℝ ↦ X i j) h

/-- The integral orthogonal group `O(N) ∩ GL(N, ℤ)` (`\label{prop:isometry}`). -/
def IntegralOrthogonalGroup (N : ℕ) : Subgroup (GeneralLinearGroup (Fin N) ℤ) where
  carrier := {U | U.1.map (Int.cast : ℤ → ℝ) ∈ Matrix.orthogonalGroup (Fin N) ℝ}
  one_mem' := by
    change ((1 : Matrix (Fin N) (Fin N) ℤ).map (Int.cast : ℤ → ℝ)) ∈
      Matrix.orthogonalGroup (Fin N) ℝ
    rw [intMat_map_cast_mem_orthogonalGroup_iff]; simp
  mul_mem' {a b} ha hb := by
    have ha' := (intMat_map_cast_mem_orthogonalGroup_iff a.1).mp ha
    have hb' := (intMat_map_cast_mem_orthogonalGroup_iff b.1).mp hb
    change ((a * b).1.map (Int.cast : ℤ → ℝ)) ∈ Matrix.orthogonalGroup (Fin N) ℝ
    rw [intMat_map_cast_mem_orthogonalGroup_iff, Units.val_mul, Matrix.transpose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc a.1ᵀ, ha', Matrix.one_mul, hb']
  inv_mem' {a} ha := by
    have ha' := (intMat_map_cast_mem_orthogonalGroup_iff a.1).mp ha
    change (a⁻¹.1.map (Int.cast : ℤ → ℝ)) ∈ Matrix.orthogonalGroup (Fin N) ℝ
    rw [intMat_map_cast_mem_orthogonalGroup_iff]
    have hinv : a⁻¹.1 = a.1ᵀ := by
      calc a⁻¹.1 = a⁻¹.1 * (a.1 * a.1ᵀ) := by rw [mul_eq_one_comm.mp ha', Matrix.mul_one]
        _ = a.1ᵀ := by rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
            Units.val_one, Matrix.one_mul]
    rw [hinv, Matrix.transpose_transpose, mul_eq_one_comm.mp ha']
/-- Membership characterization for `IntegralOrthogonalGroup N`. -/
@[simp] theorem mem_integralOrthogonalGroup_iff {N : ℕ} (U : GeneralLinearGroup (Fin N) ℤ) :
    U ∈ IntegralOrthogonalGroup N ↔
      U.1.map (Int.cast : ℤ → ℝ) ∈ Matrix.orthogonalGroup (Fin N) ℝ := Iff.rfl
/-- Transpose-product characterization `Uᵀ * U = 1` for `IntegralOrthogonalGroup N`. -/
theorem mem_integralOrthogonalGroup_iff_transpose_mul_self {N : ℕ}
    (U : GeneralLinearGroup (Fin N) ℤ) : U ∈ IntegralOrthogonalGroup N ↔ U.1ᵀ * U.1 = 1 :=
  (mem_integralOrthogonalGroup_iff U).trans (intMat_map_cast_mem_orthogonalGroup_iff U.1)

/-- Signed permutation matrix in `ℤ^{N × N}` attached to `g : SignedPerm N`. -/
@[expose] def signedPermMatrix (N : ℕ) (g : SignedPerm N) : Matrix (Fin N) (Fin N) ℤ :=
  Matrix.of fun i j ↦ if i = g.perm j then (if g.sign j then -1 else 1) else 0
/-- Definitional expansion of `signedPermMatrix`. -/
theorem signedPermMatrix_def (N : ℕ) (g : SignedPerm N) : signedPermMatrix N g =
    Matrix.of fun i j ↦ if i = g.perm j then (if g.sign j then -1 else 1) else 0 := rfl
/-- Entrywise evaluation of `signedPermMatrix`. -/
@[simp] theorem signedPermMatrix_apply (N : ℕ) (g : SignedPerm N) (i j : Fin N) :
    signedPermMatrix N g i j = if i = g.perm j then (if g.sign j then -1 else 1) else 0 := rfl
/-- `signedPermMatrix N 1` is the identity matrix. -/
@[simp] theorem signedPermMatrix_one (N : ℕ) : signedPermMatrix N 1 = 1 := by
  ext i j; simp [signedPermMatrix_apply, Matrix.one_apply]
/-- `signedPermMatrix N` preserves multiplication. -/
@[simp] theorem signedPermMatrix_mul (N : ℕ) (a b : SignedPerm N) :
    signedPermMatrix N (a * b) = signedPermMatrix N a * signedPermMatrix N b := by
  ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single (b.perm j)]
  · simp only [signedPermMatrix_apply, SignedPerm.mul_perm, Equiv.Perm.mul_apply,
      SignedPerm.mul_sign, ↓reduceIte]
    by_cases hp : i = a.perm (b.perm j)
    · simp only [hp, ↓reduceIte]
      by_cases ha : a.sign (b.perm j) = true <;> by_cases hb : b.sign j = true <;> simp [ha, hb]
    · simp [hp]
  · intro k _ hk; simp [signedPermMatrix_apply, hk]
  · intro hj; exact absurd (Finset.mem_univ (b.perm j)) hj
/-- Transpose of `signedPermMatrix N g` is `signedPermMatrix N g⁻¹`. -/
@[simp] theorem signedPermMatrix_transpose (N : ℕ) (g : SignedPerm N) :
    (signedPermMatrix N g)ᵀ = signedPermMatrix N g⁻¹ := by
  ext i j
  simp only [Matrix.transpose_apply, signedPermMatrix_apply, SignedPerm.inv_perm,
    SignedPerm.inv_sign]
  by_cases hij : j = g.perm i
  · have hji : g.perm⁻¹ j = i := by rw [hij]; exact g.perm.symm_apply_apply i
    rw [ite_eq_left hij, ite_eq_left hji.symm]; simp only [hji]
  · have hji : i ≠ g.perm⁻¹ j := fun h ↦ hij (by rw [h]; exact (g.perm.apply_symm_apply j).symm)
    rw [ite_eq_right hij, ite_eq_right hji]
/-- Every `signedPermMatrix N g` satisfies `Mᵀ * M = 1`. -/
theorem signedPermMatrix_transpose_mul_self (N : ℕ) (g : SignedPerm N) :
    (signedPermMatrix N g)ᵀ * signedPermMatrix N g = 1 := by
  rw [signedPermMatrix_transpose, ← signedPermMatrix_mul, inv_mul_cancel, signedPermMatrix_one]
/-- `signedPermMatrix N` is injective. -/
theorem signedPermMatrix_injective (N : ℕ) : Function.Injective (signedPermMatrix N) := by
  intro a b hab
  have hperm : ∀ j : Fin N, a.perm j = b.perm j := fun j ↦ by
    have hcol := congrArg (fun M : Matrix (Fin N) (Fin N) ℤ ↦ M (a.perm j) j) hab
    simp only [signedPermMatrix_apply, ↓reduceIte] at hcol
    by_cases h : a.perm j = b.perm j
    · exact h
    · rw [ite_eq_right h] at hcol; by_cases ha : a.sign j = true <;> simp [ha] at hcol
  refine SignedPerm.ext (Equiv.Perm.ext hperm) (funext fun j ↦ ?_)
  have hcol := congrArg (fun M : Matrix (Fin N) (Fin N) ℤ ↦ M (a.perm j) j) hab
  simp only [signedPermMatrix_apply, ↓reduceIte, hperm j] at hcol
  by_cases ha : a.sign j = true <;> by_cases hb : b.sign j = true <;> simp [ha, hb] at hcol ⊢

private lemma integral_col_sq_sum_eq_one {N : ℕ} (v : Fin N → ℤ)
    (hsum : ∑ i : Fin N, v i ^ 2 = 1) :
    ∃ i₀ : Fin N, (v i₀ = 1 ∨ v i₀ = -1) ∧ ∀ i : Fin N, i ≠ i₀ → v i = 0 := by
  have hne_all : ¬ ∀ i : Fin N, v i = 0 := fun h0 ↦ by simp [h0] at hsum
  obtain ⟨i₀, hi₀⟩ := not_forall.mp hne_all
  have h1 : 1 ≤ v i₀ ^ 2 := by nlinarith [sq_abs (v i₀), Int.one_le_abs hi₀]
  have hsplit : v i₀ ^ 2 + ∑ i ∈ Finset.univ.erase i₀, v i ^ 2 = 1 := by
    rw [← hsum]; exact Finset.add_sum_erase Finset.univ (fun i ↦ v i ^ 2) (Finset.mem_univ i₀)
  have hrest : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, v i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  refine ⟨i₀, sq_eq_one_iff.mp (by omega), fun i hi ↦ ?_⟩
  have hle : v i ^ 2 ≤ ∑ k ∈ Finset.univ.erase i₀, v k ^ 2 :=
    Finset.single_le_sum (fun k _ ↦ sq_nonneg (v k))
      (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
  exact sq_eq_zero_iff.mp (le_antisymm (by omega) (sq_nonneg (v i)))

private lemma signedPerm_of_col_support {N : ℕ} (M : Matrix (Fin N) (Fin N) ℤ) (p : Fin N → Fin N)
    (hp_inj : Function.Injective p) (hp_pm : ∀ j : Fin N, M (p j) j = 1 ∨ M (p j) j = -1)
    (hp_zero : ∀ j i : Fin N, i ≠ p j → M i j = 0) :
    ∃ g : SignedPerm N, M = signedPermMatrix N g := by
  let g : SignedPerm N :=
    ⟨Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card p).mpr ⟨hp_inj, rfl⟩),
      fun j ↦ decide (M (p j) j = -1)⟩
  refine ⟨g, Matrix.ext fun i j ↦ ?_⟩
  simp only [signedPermMatrix_apply, g, Equiv.ofBijective_apply]
  by_cases hi : i = p j
  · subst hi; rcases hp_pm j with h1 | h1 <;> simp [h1]
  · simp [hi, hp_zero j i hi]

/-- Any integer matrix `M` satisfying `Mᵀ * M = 1` equals `signedPermMatrix N g`. -/
theorem exists_signedPerm_of_transpose_mul_self {N : ℕ} (M : Matrix (Fin N) (Fin N) ℤ)
    (hM : Mᵀ * M = 1) : ∃ g : SignedPerm N, M = signedPermMatrix N g := by
  classical
  have hcol : ∀ j : Fin N,
      ∃ i₀ : Fin N, (M i₀ j = 1 ∨ M i₀ j = -1) ∧ ∀ i : Fin N, i ≠ i₀ → M i j = 0 := fun j ↦
    integral_col_sq_sum_eq_one (fun i ↦ M i j) <| by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, sq] using
        congrArg (fun X : Matrix (Fin N) (Fin N) ℤ ↦ X j j) hM
  choose p hp_pm hp_zero using hcol
  have hp_inj : Function.Injective p := by
    intro j₁ j₂ hj; by_contra hne
    have hdot := congrArg (fun X : Matrix (Fin N) (Fin N) ℤ ↦ X j₁ j₂) hM
    rw [Matrix.mul_apply, Matrix.one_apply_ne hne, Finset.sum_eq_single (p j₁)] at hdot
    · simp only [Matrix.transpose_apply] at hdot
      rcases hp_pm j₁ with h1 | h1 <;> rcases hp_pm j₂ with h2 | h2 <;>
        · rw [h1, hj, h2] at hdot; norm_num at hdot
    · intro i _ hi; simp [Matrix.transpose_apply, hp_zero j₁ i hi]
    · intro hm; exact absurd (Finset.mem_univ (p j₁)) hm
  exact signedPerm_of_col_support M p hp_inj hp_pm hp_zero

/-- Group homomorphism embedding `SignedPerm N` into `IntegralOrthogonalGroup N`. -/
@[expose] def signedPermToIntegralOrthogonal (N : ℕ) :
    SignedPerm N →* IntegralOrthogonalGroup N where
  toFun g :=
    ⟨⟨signedPermMatrix N g, signedPermMatrix N g⁻¹,
        by rw [← signedPermMatrix_mul, mul_inv_cancel, signedPermMatrix_one],
        by rw [← signedPermMatrix_mul, inv_mul_cancel, signedPermMatrix_one]⟩,
      by rw [mem_integralOrthogonalGroup_iff_transpose_mul_self,
          signedPermMatrix_transpose_mul_self]⟩
  map_one' := Subtype.ext (Units.ext (signedPermMatrix_one N))
  map_mul' a b := Subtype.ext (Units.ext (signedPermMatrix_mul N a b))
/-- Bijectivity of `signedPermToIntegralOrthogonal N` (Proposition 13.1). -/
theorem signedPermToIntegralOrthogonal_bijective (N : ℕ) :
    Function.Bijective (signedPermToIntegralOrthogonal N) := by
  refine ⟨fun _ _ hab ↦ signedPermMatrix_injective N
      (congrArg (fun u : IntegralOrthogonalGroup N ↦ u.1.1) hab), fun U ↦ ?_⟩
  have hU : U.1.1ᵀ * U.1.1 = 1 := (intMat_map_cast_mem_orthogonalGroup_iff U.1.1).mp U.2
  obtain ⟨g, hg⟩ := exists_signedPerm_of_transpose_mul_self U.1.1 hU
  exact ⟨g, Subtype.ext (Units.ext hg.symm)⟩
/-- Explicit group isomorphism `SignedPerm N ≃* IntegralOrthogonalGroup N` (Prop 13.1). -/
@[expose] noncomputable def signedPermEquivIntegralOrthogonal (N : ℕ) :
    SignedPerm N ≃* IntegralOrthogonalGroup N :=
  MulEquiv.ofBijective (signedPermToIntegralOrthogonal N)
    (signedPermToIntegralOrthogonal_bijective N)
/-- Matrix entry evaluation of `signedPermEquivIntegralOrthogonal`. -/
@[simp] theorem signedPermEquivIntegralOrthogonal_apply (N : ℕ) (g : SignedPerm N) :
    (signedPermEquivIntegralOrthogonal N g).1.1 = signedPermMatrix N g := rfl
/-- Finiteness of `IntegralOrthogonalGroup N` inherited from `SignedPerm N`. -/
noncomputable instance instFintypeIntegralOrthogonalGroup (N : ℕ) :
    Fintype (IntegralOrthogonalGroup N) :=
  Fintype.ofEquiv (SignedPerm N) (signedPermEquivIntegralOrthogonal N).toEquiv
/-- Proposition 13.1 (`\label{prop:isometry}`): `O(N) ∩ GL(N, ℤ)` has order `2 ^ N * N!`. -/
theorem card_integralOrthogonalGroup (N : ℕ) :
    Fintype.card (IntegralOrthogonalGroup N) = 2 ^ N * N.factorial := by
  rw [Fintype.card_congr (signedPermEquivIntegralOrthogonal N).symm.toEquiv, SignedPerm.card_eq]

end IntegralIsometries

/-! ### Corollary 13.2: Polarization and scalar monomial transport -/
section MonomialCorollary

private lemma mulVec_single_one {N : ℕ} (V : Matrix (Fin N) (Fin N) ℤ) (j k : Fin N) :
    (V *ᵥ (Pi.single j 1 : Fin N → ℤ)) k = V k j := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Polarization on integer vectors: preserving squared norm on `e_j` and `e_i + e_j` (`i ≠ j`)
forces `Vᵀ * V = 1`. -/
theorem integral_isometry_of_preserves_sq_norm {N : ℕ} (V : Matrix (Fin N) (Fin N) ℤ)
    (hbasis : ∀ j : Fin N,
      ∑ k : Fin N, (V *ᵥ (Pi.single j 1 : Fin N → ℤ)) k ^ 2 =
        ∑ k : Fin N, (Pi.single j 1 : Fin N → ℤ) k ^ 2)
    (hpair : ∀ i j : Fin N, i ≠ j →
      ∑ k : Fin N, (V *ᵥ (Pi.single i 1 + Pi.single j 1 : Fin N → ℤ)) k ^ 2 =
        ∑ k : Fin N, ((Pi.single i 1 + Pi.single j 1 : Fin N → ℤ) k) ^ 2) :
    Vᵀ * V = 1 := by
  have hdiag : ∀ j : Fin N, (Vᵀ * V) j j = 1 := fun j ↦ by
    have hb := hbasis j
    have hrhs : ∑ k : Fin N, (Pi.single j 1 : Fin N → ℤ) k ^ 2 = 1 := by simp [Pi.single_apply]
    simp only [mulVec_single_one, hrhs] at hb
    simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using hb
  ext i j; by_cases hij : i = j
  · subst hij; simp [hdiag i]
  · have hp := hpair i j hij
    have hlhs : ∑ k : Fin N, (V *ᵥ (Pi.single i 1 + Pi.single j 1 : Fin N → ℤ)) k ^ 2 =
        (Vᵀ * V) i i + 2 * (Vᵀ * V) i j + (Vᵀ * V) j j := by
      simp only [Matrix.mulVec_add, Pi.add_apply, mulVec_single_one, Matrix.mul_apply,
        Matrix.transpose_apply, Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hrhs : ∑ k : Fin N, ((Pi.single i 1 + Pi.single j 1 : Fin N → ℤ) k) ^ 2 = 2 := by
      have hsum : ∀ x : Fin N, ((Pi.single i 1 + Pi.single j 1 : Fin N → ℤ) x) ^ 2 =
          (if x = i then (1 : ℤ) else 0) + (if x = j then 1 else 0) := fun x ↦ by
        by_cases hxi : x = i <;> by_cases hxj : x = j <;> simp [hxi, hxj, hij, Ne.symm hij]
      simp_rw [hsum]; simp [Finset.sum_add_distrib]
    rw [hlhs, hdiag i, hdiag j, hrhs] at hp
    rw [show (Vᵀ * V) i j = 0 by omega, Matrix.one_apply_ne hij]

/-- Corollary 13.2 (`\label{cor:monomial}`), polarization part on the `CBD_η` box `[-η, η]^N`. -/
theorem integral_isometry_of_preserves_sq_norm_on_box {N η : ℕ} (hη : 1 ≤ η)
    (V : Matrix (Fin N) (Fin N) ℤ)
    (hnorm : ∀ x : Fin N → ℤ, (∀ k : Fin N, -(η : ℤ) ≤ x k ∧ x k ≤ (η : ℤ)) →
      ∑ k : Fin N, (V *ᵥ x) k ^ 2 = ∑ k : Fin N, x k ^ 2) :
    Vᵀ * V = 1 ∧ ∃ g : SignedPerm N, V = signedPermMatrix N g := by
  have hsingle : ∀ j k : Fin N,
      -(η : ℤ) ≤ (Pi.single j 1 : Fin N → ℤ) k ∧ (Pi.single j 1 : Fin N → ℤ) k ≤ (η : ℤ) :=
    fun j k ↦ by by_cases hk : k = j <;> simp [hk]; omega
  have hsum : ∀ i j k : Fin N, i ≠ j →
      -(η : ℤ) ≤ (Pi.single i 1 + Pi.single j 1 : Fin N → ℤ) k ∧
        (Pi.single i 1 + Pi.single j 1 : Fin N → ℤ) k ≤ (η : ℤ) := fun i j k hij ↦ by
    by_cases hki : k = i
    · subst hki; simp [hij]; omega
    · by_cases hkj : k = j <;> simp [hki, hkj, Pi.single_apply]; omega
  have hV := integral_isometry_of_preserves_sq_norm V
    (fun j ↦ hnorm _ (hsingle j)) (fun i j hij ↦ hnorm _ (hsum i j · hij))
  exact ⟨hV, exists_signedPerm_of_transpose_mul_self V hV⟩

/-- Signed permutation on `Fin n` induced by negacyclic shift
`(if neg then -1 else 1) * X ^ j`. -/
@[expose] def monomialShiftSignedPerm (n : ℕ) (neg : Bool) (j : Fin n) : SignedPerm n where
  perm :=
    { toFun := fun c ↦
        if h : c.val + j.val < n then ⟨c.val + j.val, h⟩ else ⟨c.val + j.val - n, by omega⟩
      invFun := fun i ↦
        if h : j.val ≤ i.val then ⟨i.val - j.val, by omega⟩ else ⟨i.val + n - j.val, by omega⟩
      left_inv := fun c ↦ by
        dsimp only; split_ifs <;> simp only [Fin.ext_iff] <;> dsimp only at * <;> omega
      right_inv := fun i ↦ by
        dsimp only; split_ifs <;> simp only [Fin.ext_iff] <;> dsimp only at * <;> omega }
  sign c := if c.val + j.val < n then neg else !neg
/-- Definitional characterization of `monomialShiftSignedPerm`. -/
theorem monomialShiftSignedPerm_def (n : ℕ) (neg : Bool) (j : Fin n) :
    monomialShiftSignedPerm n neg j =
      ⟨(monomialShiftSignedPerm n neg j).perm,
        fun c ↦ if c.val + j.val < n then neg else !neg⟩ := rfl
/-- Permutation action of `monomialShiftSignedPerm`. -/
@[simp] theorem monomialShiftSignedPerm_perm_apply (n : ℕ) (neg : Bool) (j c : Fin n) :
    (monomialShiftSignedPerm n neg j).perm c =
      if h : c.val + j.val < n then ⟨c.val + j.val, h⟩ else ⟨c.val + j.val - n, by omega⟩ := rfl
/-- Sign bit of `monomialShiftSignedPerm`. -/
@[simp] theorem monomialShiftSignedPerm_sign_apply (n : ℕ) (neg : Bool) (j c : Fin n) :
    (monomialShiftSignedPerm n neg j).sign c = if c.val + j.val < n then neg else !neg := rfl

private lemma signedPermMatrix_mulVec_apply {N : ℕ} (g : SignedPerm N) (v : Fin N → ℤ)
    (i : Fin N) :
    (signedPermMatrix N g *ᵥ v) i =
      (if g.sign (g.perm.symm i) then -1 else 1) * v (g.perm.symm i) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (g.perm.symm i)]
  · simp [signedPermMatrix_apply]
  · intro c _ hc; have hne : i ≠ g.perm c := fun h ↦ hc (g.perm.injective (by simp [h]))
    rw [signedPermMatrix_apply, ite_eq_right hne, zero_mul]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma intCoeffEquiv_signedMonomial (n : ℕ) (hn : 1 ≤ n) (neg : Bool) (j c : Fin n) :
    intCoeffEquiv n hn
        ((if neg then (-1 : NegacyclicIntRing n) else 1) * (intMk n Polynomial.X) ^ j.val) c =
      if c = j then (if neg then (-1 : ℤ) else 1) else 0 := by
  have hne : ∀ h : c ≠ j, c.val ≠ j.val := fun h hval ↦ h (Fin.ext hval)
  cases neg <;> simp [intCoeffEquiv_neg, intCoeffEquiv_X_pow n hn j.isLt c] <;>
    by_cases h : c = j <;> simp [h, hne]

private lemma sum_filter_eq_single_fst {n : ℕ} (j : Fin n) (c : ℤ) (f : Fin n → ℤ)
    (target : ℕ) :
    (∑ ij ∈ Finset.univ.filter (fun ij : Fin n × Fin n ↦ ij.1.val + ij.2.val = target),
        (if ij.1 = j then c else 0) * f ij.2) =
      if h : j.val ≤ target ∧ target - j.val < n then c * f ⟨target - j.val, h.2⟩ else 0 := by
  classical
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · split_ifs with h
    · rw [Finset.sum_eq_single ⟨target - j.val, h.2⟩]
      · simp [show j.val + (⟨target - j.val, h.2⟩ : Fin n).val = target by dsimp; omega]
      · intro k _ hk
        simp [show j.val + k.val ≠ target from fun heq ↦ hk (Fin.ext (by dsimp; omega))]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · exact Finset.sum_eq_zero fun k _ ↦ by
        simp [show j.val + k.val ≠ target from fun heq ↦ h ⟨by omega, by have := k.isLt; omega⟩]
  · intro k₁ _ hk₁; exact Finset.sum_eq_zero fun k₂ _ ↦ by simp [hk₁]
  · intro hm; exact absurd (Finset.mem_univ j) hm

/-- Negacyclic multiplication by `± X^j` acts on coefficient vectors as `signedPermMatrix`
(`\label{cor:monomial}`). -/
theorem intCoeffEquiv_signedMonomial_mul (n : ℕ) (hn : 1 ≤ n) (neg : Bool) (j : Fin n)
    (a : NegacyclicIntRing n) :
    intCoeffEquiv n hn
        (((if neg then (-1 : NegacyclicIntRing n) else 1) * (intMk n Polynomial.X) ^ j.val) * a) =
      signedPermMatrix n (monomialShiftSignedPerm n neg j) *ᵥ intCoeffEquiv n hn a := by
  ext i; rw [intCoeffEquiv_mul, signedPermMatrix_mulVec_apply]
  simp_rw [intCoeffEquiv_signedMonomial n hn neg j]
  rw [sum_filter_eq_single_fst, sum_filter_eq_single_fst]
  have hsymm : (monomialShiftSignedPerm n neg j).perm.symm i =
      if h : j.val ≤ i.val then ⟨i.val - j.val, by omega⟩ else ⟨i.val + n - j.val, by omega⟩ :=
    rfl
  by_cases hij : j.val ≤ i.val
  · have h1 : j.val ≤ i.val ∧ i.val - j.val < n := ⟨hij, by omega⟩
    have h2 : ¬ (j.val ≤ i.val + n ∧ i.val + n - j.val < n) := by omega
    rw [dite_eq_left h1, dite_eq_right h2, sub_zero, hsymm, dite_eq_left hij]
    simp [show i.val - j.val + j.val < n by omega]
  · have h1 : ¬ (j.val ≤ i.val ∧ i.val - j.val < n) := by omega
    have h2 : j.val ≤ i.val + n ∧ i.val + n - j.val < n := ⟨by omega, by omega⟩
    rw [dite_eq_right h1, dite_eq_left h2, zero_sub, hsymm, dite_eq_right hij]
    have hnlt : ¬ (i.val + n - j.val) + j.val < n := by omega
    simp only [monomialShiftSignedPerm_sign_apply, hnlt, ↓reduceIte]; cases neg <;> simp

/-- Scalar monomial transport matrix `(± X^j) • I_k` over `NegacyclicRing q n`
(`\label{cor:monomial}`). -/
@[expose] noncomputable def scalarMonomialMatrix (q n k : ℕ) (neg : Bool) (j : ℕ) :
    Matrix (Fin k) (Fin k) (NegacyclicRing q n) :=
  ((if neg then (-1 : NegacyclicRing q n) else 1) * (modMk q n Polynomial.X) ^ j) •
    (1 : Matrix (Fin k) (Fin k) (NegacyclicRing q n))
/-- Definitional expansion of `scalarMonomialMatrix`. -/
theorem scalarMonomialMatrix_def (q n k : ℕ) (neg : Bool) (j : ℕ) :
    scalarMonomialMatrix q n k neg j =
      ((if neg then (-1 : NegacyclicRing q n) else 1) * (modMk q n Polynomial.X) ^ j) •
        (1 : Matrix (Fin k) (Fin k) (NegacyclicRing q n)) := rfl
/-- Entrywise evaluation of `scalarMonomialMatrix`. -/
@[simp] theorem scalarMonomialMatrix_apply (q n k : ℕ) (neg : Bool) (j : ℕ) (a b : Fin k) :
    scalarMonomialMatrix q n k neg j a b =
      if a = b then
        (if neg then (-1 : NegacyclicRing q n) else 1) * (modMk q n Polynomial.X) ^ j
      else 0 := by
  rw [scalarMonomialMatrix_def, Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> simp
/-- Every scalar monomial matrix `(± X^j) • I_k` commutes with every `A ∈ R_q^{k × k}`. -/
theorem scalarMonomialMatrix_commute (q n k : ℕ) (neg : Bool) (j : ℕ)
    (A : Matrix (Fin k) (Fin k) (NegacyclicRing q n)) :
    scalarMonomialMatrix q n k neg j * A = A * scalarMonomialMatrix q n k neg j := by
  rw [scalarMonomialMatrix_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

private lemma intMk_X_pow_two_mul (n : ℕ) : (intMk n Polynomial.X) ^ (2 * n) = 1 := by
  rw [mul_comm, pow_mul, ← map_pow, intMk_X_pow_n, neg_one_sq]

/-- The monomial `X` in `NegacyclicIntRing n` as a unit for `1 ≤ n`. -/
@[expose] noncomputable def negacyclicIntXUnit (n : ℕ) (hn : 1 ≤ n) : (NegacyclicIntRing n)ˣ where
  val := intMk n Polynomial.X
  inv := (intMk n Polynomial.X) ^ (2 * n - 1)
  val_inv := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2 * n), intMk_X_pow_two_mul]
  inv_val := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * n), intMk_X_pow_two_mul]
/-- Underlying ring element of `negacyclicIntXUnit n hn` is `intMk n Polynomial.X`. -/
@[simp] theorem negacyclicIntXUnit_val (n : ℕ) (hn : 1 ≤ n) :
    ((negacyclicIntXUnit n hn : (NegacyclicIntRing n)ˣ) : NegacyclicIntRing n) =
      intMk n Polynomial.X := rfl
/-- `X^n = -1` in `(NegacyclicIntRing n)ˣ`. -/
@[simp] theorem negacyclicIntXUnit_pow_n (n : ℕ) (hn : 1 ≤ n) :
    (negacyclicIntXUnit n hn) ^ n = -1 := by ext; simp [← map_pow]
/-- `X^(2*n) = 1` in `(NegacyclicIntRing n)ˣ`. -/
@[simp] theorem negacyclicIntXUnit_pow_two_mul (n : ℕ) (hn : 1 ≤ n) :
    (negacyclicIntXUnit n hn) ^ (2 * n) = 1 := by
  rw [mul_comm, pow_mul, negacyclicIntXUnit_pow_n, neg_one_sq]

/-- Exact multiplicative order `orderOf (X : (ℤ[X]/(X^n+1))ˣ) = 2 * n` for `1 ≤ n`. -/
theorem orderOf_negacyclicIntXUnit (n : ℕ) (hn : 1 ≤ n) :
    orderOf (negacyclicIntXUnit n hn) = 2 * n := by
  rw [orderOf_eq_iff (by omega : 0 < 2 * n)]
  refine ⟨negacyclicIntXUnit_pow_two_mul n hn, fun m hm_lt hm_pos hEq ↦ ?_⟩
  have hval := congrArg (fun u : (NegacyclicIntRing n)ˣ ↦ (u : NegacyclicIntRing n)) hEq
  simp only [Units.val_pow_eq_pow_val, negacyclicIntXUnit_val, Units.val_one] at hval
  rcases lt_trichotomy m n with hmn | heq | hnm
  · have hc := congrArg (fun x ↦ intCoeffEquiv n hn x ⟨m, hmn⟩) hval
    rw [intCoeffEquiv_X_pow n hn hmn ⟨m, hmn⟩, intCoeffEquiv_one n hn ⟨m, hmn⟩] at hc
    simp [Nat.ne_of_gt hm_pos] at hc
  · rw [heq, ← map_pow, intMk_X_pow_n] at hval
    have hc := congrArg (fun x ↦ intCoeffEquiv n hn x ⟨0, hn⟩) hval
    rw [intCoeffEquiv_neg, Pi.neg_apply, intCoeffEquiv_one n hn ⟨0, hn⟩] at hc; simp at hc
  · have hr_lt : m - n < n := by omega
    rw [show m = n + (m - n) by omega, pow_add, ← map_pow, intMk_X_pow_n, neg_one_mul] at hval
    have hc := congrArg (fun x ↦ intCoeffEquiv n hn x ⟨0, hn⟩) hval
    rw [intCoeffEquiv_neg, Pi.neg_apply, intCoeffEquiv_X_pow n hn hr_lt ⟨0, hn⟩,
      intCoeffEquiv_one n hn ⟨0, hn⟩] at hc
    simp [Nat.ne_of_lt (by omega : 0 < m - n)] at hc

/-- Cyclic subgroup of scalar monomials `⟨X⟩ ⊆ (NegacyclicIntRing n)ˣ`
(`\label{cor:monomial}`). -/
@[expose] noncomputable def monomialUnitSubgroup (n : ℕ) (hn : 1 ≤ n) :
    Subgroup (NegacyclicIntRing n)ˣ := Subgroup.zpowers (negacyclicIntXUnit n hn)
/-- The scalar monomial subgroup `monomialUnitSubgroup n hn` is cyclic. -/
theorem monomialUnitSubgroup_isCyclic (n : ℕ) (hn : 1 ≤ n) :
    IsCyclic (monomialUnitSubgroup n hn) := Subgroup.isCyclic_zpowers (negacyclicIntXUnit n hn)
/-- Characterization of `monomialUnitSubgroup n hn` as `{± X^j : 0 ≤ j < n}`. -/
theorem mem_monomialUnitSubgroup_iff (n : ℕ) (hn : 1 ≤ n) (u : (NegacyclicIntRing n)ˣ) :
    u ∈ monomialUnitSubgroup n hn ↔
      ∃ (neg : Bool) (j : Fin n),
        (u : NegacyclicIntRing n) =
          (if neg then (-1 : NegacyclicIntRing n) else 1) * (intMk n Polynomial.X) ^ j.val := by
  classical
  have hfin : IsOfFinOrder (negacyclicIntXUnit n hn) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2 * n, by omega, negacyclicIntXUnit_pow_two_mul n hn⟩
  rw [monomialUnitSubgroup, hfin.mem_zpowers_iff_mem_range_orderOf,
    orderOf_negacyclicIntXUnit n hn, Finset.mem_image]
  constructor
  · rintro ⟨r, hr, rfl⟩; rw [Finset.mem_range] at hr
    by_cases hrn : r < n
    · exact ⟨false, ⟨r, hrn⟩, by simp⟩
    · refine ⟨true, ⟨r - n, by omega⟩, ?_⟩
      simp only [Units.val_pow_eq_pow_val, negacyclicIntXUnit_val, ↓reduceIte, neg_one_mul]
      conv_lhs => rw [show r = n + (r - n) by omega, pow_add, ← map_pow, intMk_X_pow_n,
        neg_one_mul]
  · rintro ⟨neg, j, hval⟩; cases neg
    · exact ⟨j.val, Finset.mem_range.mpr (by omega), Units.ext (by simpa using hval.symm)⟩
    · refine ⟨n + j.val, Finset.mem_range.mpr (by omega), Units.ext ?_⟩
      rw [pow_add, Units.val_mul, negacyclicIntXUnit_pow_n, Units.val_neg, Units.val_one,
        Units.val_pow_eq_pow_val, negacyclicIntXUnit_val, neg_one_mul]; simpa using hval.symm
/-- Order `2 * n` of `monomialUnitSubgroup n hn` (`\label{cor:monomial}`). -/
theorem natCard_monomialUnitSubgroup (n : ℕ) (hn : 1 ≤ n) :
    Nat.card (monomialUnitSubgroup n hn) = 2 * n := by
  rw [monomialUnitSubgroup, Nat.card_zpowers, orderOf_negacyclicIntXUnit n hn]
/-- Specialization at `n = 256`: scalar monomials form a cyclic group of order `512`. -/
theorem natCard_monomialUnitSubgroup_256 :
    Nat.card (monomialUnitSubgroup 256 (by decide)) = 512 := by
  rw [natCard_monomialUnitSubgroup 256 (by decide)]

end MonomialCorollary

/-! ### Operator norm bound and Proposition D.1 (integer norm gap) -/
section NormGap

/-- Euclidean operator norm `‖V‖_op` of an integer matrix `V : Matrix (Fin N) (Fin N) ℤ`. -/
@[expose] noncomputable def intMatOpNorm {N : ℕ} (V : Matrix (Fin N) (Fin N) ℤ) : ℝ :=
  ‖(V.map (Int.cast : ℤ → ℝ)).toEuclideanLin.toContinuousLinearMap‖
/-- Definitional expansion of `intMatOpNorm`. -/
theorem intMatOpNorm_def {N : ℕ} (V : Matrix (Fin N) (Fin N) ℤ) :
    intMatOpNorm V = ‖(V.map (Int.cast : ℤ → ℝ)).toEuclideanLin.toContinuousLinearMap‖ := rfl
/-- Nonnegativity of `intMatOpNorm V`. -/
theorem intMatOpNorm_nonneg {N : ℕ} (V : Matrix (Fin N) (Fin N) ℤ) : 0 ≤ intMatOpNorm V :=
  norm_nonneg _

/-- Operator norm squared bound `‖V x‖_2^2 ≤ ‖V‖_op^2 ‖x‖_2^2` on integer vectors (Sec 13.3). -/
theorem sq_norm_mulVec_le_opNorm_sq {N : ℕ} (V : Matrix (Fin N) (Fin N) ℤ) (x : Fin N → ℤ) :
    ∑ i : Fin N, ((V *ᵥ x) i : ℝ) ^ 2 ≤ (intMatOpNorm V) ^ 2 * ∑ i : Fin N, (x i : ℝ) ^ 2 := by
  let T := (V.map (Int.cast : ℤ → ℝ)).toEuclideanLin.toContinuousLinearMap
  let xE : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i ↦ (x i : ℝ))
  have hTx : T xE = WithLp.toLp 2 (fun i ↦ ((V *ᵥ x) i : ℝ)) := by
    ext i; simp only [T, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, xE,
      Matrix.mulVec, dotProduct, Matrix.map_apply]; push_cast; rfl
  have hsq : ‖T xE‖ ^ 2 ≤ (‖T‖ * ‖xE‖) ^ 2 :=
    sq_le_sq' (by nlinarith [norm_nonneg (T xE), norm_nonneg T, norm_nonneg xE]) (T.le_opNorm xE)
  rw [hTx, EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq] at hsq
  simpa [intMatOpNorm_def, xE] using hsq

/-- Proposition D.1 (`\label{prop:normgap}`): nonsingular `V` with `‖V‖_op < √2` is a signed
permutation matrix. -/
theorem isSignedPerm_of_det_ne_zero_of_opNorm_lt_sqrt_two {N : ℕ}
    (V : Matrix (Fin N) (Fin N) ℤ) (hdet : V.det ≠ 0) (hnorm : intMatOpNorm V < Real.sqrt 2) :
    ∃ g : SignedPerm N, V = signedPermMatrix N g := by
  classical
  have hnorm_sq : (intMatOpNorm V) ^ 2 < 2 := by
    simpa using sq_lt_sq' (by linarith [intMatOpNorm_nonneg V, Real.sqrt_nonneg 2]) hnorm
  have hcol_sum : ∀ j : Fin N, ∑ i : Fin N, (V i j) ^ 2 = 1 := fun j ↦ by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin N, V i₀ j ≠ 0 := by
      by_contra hall; push Not at hall; exact hdet (Matrix.det_eq_zero_of_column_eq_zero j hall)
    have hge : (1 : ℤ) ≤ ∑ i : Fin N, (V i j) ^ 2 :=
      le_trans (by nlinarith [sq_abs (V i₀ j), Int.one_le_abs hi₀])
        (Finset.single_le_sum (fun i _ ↦ sq_nonneg (V i j)) (Finset.mem_univ i₀))
    have hle_real := sq_norm_mulVec_le_opNorm_sq V (Pi.single j 1 : Fin N → ℤ)
    have hrhs : ∑ i : Fin N, (((Pi.single j 1 : Fin N → ℤ) i : ℝ) ^ 2) = 1 := by
      simp [Pi.single_apply]
    have hlhs : ∑ i : Fin N, (((V *ᵥ (Pi.single j 1 : Fin N → ℤ)) i : ℝ) ^ 2) =
        ((∑ i : Fin N, (V i j) ^ 2 : ℤ) : ℝ) := by simp [mulVec_single_one]
    rw [hlhs, hrhs, mul_one] at hle_real
    have hlt_int : ∑ i : Fin N, (V i j) ^ 2 < 2 := by
      exact_mod_cast lt_of_le_of_lt hle_real hnorm_sq
    omega
  choose p hp_pm hp_zero using fun j ↦ integral_col_sq_sum_eq_one (fun i ↦ V i j) (hcol_sum j)
  have hp_inj : Function.Injective p := by
    intro j₁ j₂ hj; by_contra hne
    let i₀ := p j₁
    let w := V i₀ j₂ • (Pi.single j₁ 1 : Fin N → ℤ) - V i₀ j₁ • (Pi.single j₂ 1 : Fin N → ℤ)
    have hVw : V *ᵥ w = 0 := by
      ext i; rw [Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mulVec_single_one,
        mulVec_single_one, Pi.zero_apply]
      by_cases hi : i = i₀
      · subst hi; ring
      · rw [hp_zero j₁ i hi, hp_zero j₂ i (by rw [← hj]; exact hi)]; ring
    have hadj : (V.det • (1 : Matrix (Fin N) (Fin N) ℤ)) *ᵥ w = 0 := by
      rw [← Matrix.adjugate_mul, ← Matrix.mulVec_mulVec, hVw, Matrix.mulVec_zero]
    have hcoord := congrFun hadj j₁
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      w, Pi.sub_apply, Pi.single_apply, ↓reduceIte, mul_one, hne, mul_zero, sub_zero] at hcoord
    have hv₂ : V i₀ j₂ ≠ 0 := by rcases hp_pm j₂ with h | h <;> simp [i₀, hj, h]
    exact hdet ((mul_eq_zero.mp hcoord).resolve_right hv₂)
  exact signedPerm_of_col_support V p hp_inj hp_pm hp_zero

/-- Numerical inequality `√(3490 / 2400) < √2` used in the uniform budget test (line 1431). -/
theorem sqrt_3490_div_2400_lt_sqrt_two : Real.sqrt (3490 / 2400 : ℝ) < Real.sqrt 2 :=
  Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Uniform noise-budget test: `V.det ≠ 0` and `‖V‖_op ≤ √(3490 / 2400)` forces signed perm. -/
theorem isSignedPerm_of_det_ne_zero_of_opNorm_le_budget {N : ℕ}
    (V : Matrix (Fin N) (Fin N) ℤ) (hdet : V.det ≠ 0)
    (hnorm : intMatOpNorm V ≤ Real.sqrt (3490 / 2400 : ℝ)) :
    ∃ g : SignedPerm N, V = signedPermMatrix N g :=
  isSignedPerm_of_det_ne_zero_of_opNorm_lt_sqrt_two V hdet
    (lt_of_le_of_lt hnorm sqrt_3490_div_2400_lt_sqrt_two)

end NormGap

/-! ### Appendix D.2: Chart transitions and dual pairing -/
section ChartTransitions

/-- Cocycle composition of primal chart transitions `G_32 *ᵥ (G_21 *ᵥ x) = G_31 *ᵥ x`. -/
theorem chart_cocycle_mulVec {q n k : ℕ}
    (G₃₁ G₃₂ G₂₁ : GeneralLinearGroup (Fin k) (NegacyclicRing q n))
    (hcocycle : G₃₁ = G₃₂ * G₂₁) (x : Fin k → NegacyclicRing q n) :
    G₃₂.1 *ᵥ (G₂₁.1 *ᵥ x) = G₃₁.1 *ᵥ x := by
  rw [hcocycle, Matrix.mulVec_mulVec, Units.val_mul]
/-- Cocycle conjugation of chart operators when `G_31 = G_32 * G_21`. -/
theorem chart_cocycle_conj {q n k : ℕ}
    (G₃₁ G₃₂ G₂₁ : GeneralLinearGroup (Fin k) (NegacyclicRing q n))
    (hcocycle : G₃₁ = G₃₂ * G₂₁) (A : Matrix (Fin k) (Fin k) (NegacyclicRing q n)) :
    G₃₂.1 * (G₂₁.1 * A * G₂₁⁻¹.1) * G₃₂⁻¹.1 = G₃₁.1 * A * G₃₁⁻¹.1 := by
  rw [hcocycle, mul_inv_rev, Units.val_mul, Units.val_mul]; simp only [Matrix.mul_assoc]
/-- Cocycle composition of dual chart transitions when `G_31 = G_32 * G_21`. -/
theorem dual_cocycle_mulVec {q n k : ℕ}
    (G₃₁ G₃₂ G₂₁ : GeneralLinearGroup (Fin k) (NegacyclicRing q n))
    (hcocycle : G₃₁ = G₃₂ * G₂₁) (u : Fin k → NegacyclicRing q n) :
    (G₃₂⁻¹.1)ᵀ *ᵥ ((G₂₁⁻¹.1)ᵀ *ᵥ u) = (G₃₁⁻¹.1)ᵀ *ᵥ u := by
  rw [hcocycle, mul_inv_rev, Units.val_mul, Matrix.transpose_mul, Matrix.mulVec_mulVec]
/-- Chart transition invariance of the primal Module-LWE key relation (`\eqref{eq:chart}`). -/
theorem chart_key_rel {q n k : ℕ} (G : GeneralLinearGroup (Fin k) (NegacyclicRing q n))
    (A₁ : Matrix (Fin k) (Fin k) (NegacyclicRing q n))
    (s₁ e₁ b₁ : Fin k → NegacyclicRing q n) (hb : b₁ = A₁ *ᵥ s₁ + e₁) :
    G.1 *ᵥ b₁ = (G.1 * A₁ * G⁻¹.1) *ᵥ (G.1 *ᵥ s₁) + G.1 *ᵥ e₁ := by
  rw [hb, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; simp [Matrix.mul_assoc]
/-- Dual chart transition invariance (`\eqref{eq:dual}`): `u_(2) = A_(2)ᵀ r_(2) + f_(2)`. -/
theorem dual_key_rel {q n k : ℕ} (G : GeneralLinearGroup (Fin k) (NegacyclicRing q n))
    (A₁ : Matrix (Fin k) (Fin k) (NegacyclicRing q n))
    (r₁ f₁ u₁ : Fin k → NegacyclicRing q n) (hu : u₁ = A₁ᵀ *ᵥ r₁ + f₁) :
    (G⁻¹.1)ᵀ *ᵥ u₁ = (G.1 * A₁ * G⁻¹.1)ᵀ *ᵥ ((G⁻¹.1)ᵀ *ᵥ r₁) + (G⁻¹.1)ᵀ *ᵥ f₁ := by
  have hgt : G.1ᵀ * (G⁻¹.1)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.transpose_one]
  have hcancel : (G.1 * A₁ * G⁻¹.1)ᵀ * (G⁻¹.1)ᵀ = (G⁻¹.1)ᵀ * A₁ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      hgt, Matrix.mul_one]
  rw [hu, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcancel]
/-- Chart invariance of the bilinear pairing `⟪G x, (G⁻¹)ᵀ y⟫ = ⟪x, y⟫` (Appendix D.2). -/
theorem vecInner_chart_dual {q n k : ℕ} (G : GeneralLinearGroup (Fin k) (NegacyclicRing q n))
    (x y : Fin k → NegacyclicRing q n) : vecInner (G.1 *ᵥ x) ((G⁻¹.1)ᵀ *ᵥ y) = vecInner x y := by
  rw [vecInner_transpose_left, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, Matrix.one_mulVec]
/-- Chart invariance of decryption residual `v - ⟪s, u⟫` under `\eqref{eq:chart}` and
`\eqref{eq:dual}`. -/
theorem decryption_residual_chart_invariant {q n k : ℕ}
    (G : GeneralLinearGroup (Fin k) (NegacyclicRing q n))
    (s₁ u₁ : Fin k → NegacyclicRing q n) (v₁ : NegacyclicRing q n) :
    v₁ - vecInner (G.1 *ᵥ s₁) ((G⁻¹.1)ᵀ *ᵥ u₁) = v₁ - vecInner s₁ u₁ := by
  rw [vecInner_chart_dual]

end ChartTransitions
end Papers.arxiv_2609_38668
