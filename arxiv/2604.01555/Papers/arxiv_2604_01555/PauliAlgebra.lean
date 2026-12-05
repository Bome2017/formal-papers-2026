module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Wang, David Jansen, Irénée Frerot,
   Marc-Olivier Renou, Victor Magron, Antonio Acín, "Scalable Ground-State Certification of
   Quantum Spin Systems via Structured Noncommutative Polynomial Optimization", arXiv:2604.01555
   (v2), https://arxiv.org/abs/2604.01555v2, DOI: https://doi.org/10.21468/SciPostPhys.21.3.074.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Star.HermitianSquares
public import PaperLib.Algebra.Star.SelfAdjointFree
public import PaperLib.Algebra.Star.UniversalQuotient
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# The N-Site Pauli Algebra, Normal Forms, and Matrix Representation

Formalizes Section 2.2 of Wang–Jansen–Frerot–Renou–Magron–Acín (`arXiv:2604.01555v2`) under
standard Lean axioms: single-site Pauli matrices (`pauliMatrix`), the $N$-site Pauli $*$-algebra
`PauliAlgebra N` with replacement rules (2.4a)–(2.4h), normal forms `PauliString N` and
`BoundedPauliString N d`, the matrix $*$-isomorphism `pauliRepEquiv`, and `IsNonneg`.
-/

public section

namespace Papers.arxiv_2604_01555

open Complex Matrix
open scoped ComplexOrder MatrixOrder

/-! ### 1. Pauli Axes and Single-Site Pauli Matrices -/

section SingleSite

/-- The three spatial Pauli axes `x`, `y`, `z`. -/
inductive PauliAxis : Type
  | x | y | z
  deriving DecidableEq, Repr

instance instFintypePauliAxis : Fintype PauliAxis where
  elems := ⟨[PauliAxis.x, PauliAxis.y, PauliAxis.z], by decide⟩
  complete a := by cases a <;> simp

@[simp] theorem card_pauliAxis : Fintype.card PauliAxis = 3 := (rfl)
theorem sum_pauliAxis {M : Type*} [AddCommMonoid M] (f : PauliAxis → M) :
    ∑ a : PauliAxis, f a = f .x + f .y + f .z := by
  have h : (Finset.univ : Finset PauliAxis) = {PauliAxis.x, PauliAxis.y, PauliAxis.z} := (rfl)
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    add_assoc]

/-- The standard basis vector in `ℝ³` corresponding to a Pauli axis. -/
def pauliAxisVec : PauliAxis → (Fin 3 → ℝ)
  | .x => ![1, 0, 0] | .y => ![0, 1, 0] | .z => ![0, 0, 1]
theorem pauliAxisVec_def (a : PauliAxis) :
    pauliAxisVec a = match a with
      | .x => ![1, 0, 0] | .y => ![0, 1, 0] | .z => ![0, 0, 1] := (rfl)
@[simp, grind =] theorem pauliAxisVec_x : pauliAxisVec .x = ![1, 0, 0] := (rfl)
@[simp, grind =] theorem pauliAxisVec_y : pauliAxisVec .y = ![0, 1, 0] := (rfl)
@[simp, grind =] theorem pauliAxisVec_z : pauliAxisVec .z = ![0, 0, 1] := (rfl)
theorem pauliAxisVec_dot (a b : PauliAxis) :
    pauliAxisVec a ⬝ᵥ pauliAxisVec b = if a = b then 1 else 0 := by
  cases a <;> cases b <;> simp [dotProduct, Fin.sum_univ_three]

/-- The $2 \times 2$ single-site Pauli matrix `σᵃ` realized via `TauCeti.pauli`. -/
noncomputable def pauliMatrix (a : PauliAxis) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli (pauliAxisVec a)
theorem pauliMatrix_def (a : PauliAxis) : pauliMatrix a = TauCeti.pauli (pauliAxisVec a) := (rfl)
theorem pauliMatrix_x : pauliMatrix .x = Matrix.of ![![0, 1], ![1, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMatrix_def, TauCeti.pauli_apply]
theorem pauliMatrix_y : pauliMatrix .y = Matrix.of ![![0, -Complex.I], ![Complex.I, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMatrix_def, TauCeti.pauli_apply]
theorem pauliMatrix_z : pauliMatrix .z = Matrix.of ![![1, 0], ![0, -1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMatrix_def, TauCeti.pauli_apply]
theorem isHermitian_pauliMatrix (a : PauliAxis) : (pauliMatrix a).IsHermitian :=
  TauCeti.isHermitian_pauli (pauliAxisVec a)
@[simp, grind =] theorem star_pauliMatrix (a : PauliAxis) :
    star (pauliMatrix a) = pauliMatrix a := isHermitian_pauliMatrix a
theorem isSelfAdjoint_pauliMatrix (a : PauliAxis) : IsSelfAdjoint (pauliMatrix a) :=
  star_pauliMatrix a
@[simp, grind =] theorem pauliMatrix_mul_self (a : PauliAxis) :
    pauliMatrix a * pauliMatrix a = 1 := by
  simp [pauliMatrix_def, TauCeti.pauli_mul_self, pauliAxisVec_dot]
theorem pauliMatrix_x_mul_y : pauliMatrix .x * pauliMatrix .y = Complex.I • pauliMatrix .z := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliMatrix_x, pauliMatrix_y, pauliMatrix_z, Matrix.mul_apply, Fin.sum_univ_two]
theorem pauliMatrix_y_mul_x : pauliMatrix .y * pauliMatrix .x = -Complex.I • pauliMatrix .z := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliMatrix_x, pauliMatrix_y, pauliMatrix_z, Matrix.mul_apply, Fin.sum_univ_two]
theorem pauliMatrix_y_mul_z : pauliMatrix .y * pauliMatrix .z = Complex.I • pauliMatrix .x := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliMatrix_x, pauliMatrix_y, pauliMatrix_z, Matrix.mul_apply, Fin.sum_univ_two]
theorem pauliMatrix_z_mul_y : pauliMatrix .z * pauliMatrix .y = -Complex.I • pauliMatrix .x := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliMatrix_x, pauliMatrix_y, pauliMatrix_z, Matrix.mul_apply, Fin.sum_univ_two]
theorem pauliMatrix_z_mul_x : pauliMatrix .z * pauliMatrix .x = Complex.I • pauliMatrix .y := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliMatrix_x, pauliMatrix_y, pauliMatrix_z, Matrix.mul_apply, Fin.sum_univ_two]
theorem pauliMatrix_x_mul_z : pauliMatrix .x * pauliMatrix .z = -Complex.I • pauliMatrix .y := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliMatrix_x, pauliMatrix_y, pauliMatrix_z, Matrix.mul_apply, Fin.sum_univ_two]
theorem pauliMatrix_anticomm {a b : PauliAxis} (hab : a ≠ b) :
    pauliMatrix a * pauliMatrix b + pauliMatrix b * pauliMatrix a = 0 := by
  cases a <;> cases b <;> first | exact absurd rfl hab |
    simp [pauliMatrix_x_mul_y, pauliMatrix_y_mul_x, pauliMatrix_y_mul_z,
      pauliMatrix_z_mul_y, pauliMatrix_z_mul_x, pauliMatrix_x_mul_z]
@[simp, grind =] theorem trace_pauliMatrix (a : PauliAxis) : (pauliMatrix a).trace = 0 :=
  TauCeti.trace_pauli (pauliAxisVec a)
theorem trace_pauliMatrix_mul (a b : PauliAxis) :
    (pauliMatrix a * pauliMatrix b).trace = if a = b then 2 else 0 := by
  rw [pauliMatrix_def, pauliMatrix_def, TauCeti.trace_pauli_mul_pauli, pauliAxisVec_dot]
  split_ifs <;> norm_num

/-- Extended single-site matrix basis `{I₂, σˣ, σʸ, σᶻ}` indexed by `Option PauliAxis`. -/
noncomputable def pauliOptionMatrix : Option PauliAxis → Matrix (Fin 2) (Fin 2) ℂ
  | none => 1 | some a => pauliMatrix a
theorem pauliOptionMatrix_def (u : Option PauliAxis) :
    pauliOptionMatrix u = match u with | none => 1 | some a => pauliMatrix a := (rfl)
@[simp, grind =] theorem pauliOptionMatrix_none : pauliOptionMatrix none = 1 := (rfl)
@[simp, grind =] theorem pauliOptionMatrix_some (a : PauliAxis) :
    pauliOptionMatrix (some a) = pauliMatrix a := (rfl)
theorem isHermitian_pauliOptionMatrix (u : Option PauliAxis) :
    (pauliOptionMatrix u).IsHermitian := by
  cases u with | none => simp | some a => exact isHermitian_pauliMatrix a
@[simp, grind =] theorem star_pauliOptionMatrix (u : Option PauliAxis) :
    star (pauliOptionMatrix u) = pauliOptionMatrix u := isHermitian_pauliOptionMatrix u
theorem trace_pauliOptionMatrix (u : Option PauliAxis) :
    (pauliOptionMatrix u).trace = if u = none then 2 else 0 := by cases u <;> simp
theorem trace_pauliOptionMatrix_mul (u v : Option PauliAxis) :
    (pauliOptionMatrix u * pauliOptionMatrix v).trace = if u = v then 2 else 0 := by
  cases u <;> cases v <;> simp [trace_pauliMatrix_mul]

end SingleSite

/-! ### 2. The N-Site Pauli Algebra as a Quotient Star-Algebra -/

section QuotientAlgebra

/-- Generator index `(i, a)` for site `i : Fin N` and Pauli axis `a : PauliAxis`. -/
abbrev PauliGen (N : ℕ) : Type := Fin N × PauliAxis
/-- The free unital complex `*`-algebra on self-adjoint generators `{σᵢᵃ}`. -/
abbrev FreePauliPoly (N : ℕ) : Type := StarAlgebra.SelfAdjointFreeAlgebra ℂ (PauliGen N)
/-- The free generator `σᵢᵃ` in `FreePauliPoly N`. -/
noncomputable def freeSigma {N : ℕ} (i : Fin N) (a : PauliAxis) : FreePauliPoly N :=
  StarAlgebra.SelfAdjointFreeAlgebra.X (i, a)
theorem freeSigma_def {N : ℕ} (i : Fin N) (a : PauliAxis) :
    freeSigma i a = StarAlgebra.SelfAdjointFreeAlgebra.X (i, a) := (rfl)
@[simp, grind =] theorem star_freeSigma {N : ℕ} (i : Fin N) (a : PauliAxis) :
    star (freeSigma i a) = freeSigma i a := StarAlgebra.SelfAdjointFreeAlgebra.star_X (i, a)
theorem isSelfAdjoint_freeSigma {N : ℕ} (i : Fin N) (a : PauliAxis) :
    IsSelfAdjoint (freeSigma i a) := star_freeSigma i a

/-- Defining Pauli algebraic relations generating the two-sided ideal `I_N` (eq. (2.3)). -/
inductive PauliRel (N : ℕ) : FreePauliPoly N → FreePauliPoly N → Prop
  | sq (i : Fin N) (a : PauliAxis) : PauliRel N (freeSigma i a * freeSigma i a) 1
  | xy (i : Fin N) : PauliRel N (freeSigma i .x * freeSigma i .y) (Complex.I • freeSigma i .z)
  | yz (i : Fin N) : PauliRel N (freeSigma i .y * freeSigma i .z) (Complex.I • freeSigma i .x)
  | zx (i : Fin N) : PauliRel N (freeSigma i .z * freeSigma i .x) (Complex.I • freeSigma i .y)
  | anticomm (i : Fin N) (a b : PauliAxis) (hab : a ≠ b) :
      PauliRel N (freeSigma i a * freeSigma i b + freeSigma i b * freeSigma i a) 0
  | comm (i j : Fin N) (hij : i ≠ j) (b c : PauliAxis) :
      PauliRel N (freeSigma i b * freeSigma j c) (freeSigma j c * freeSigma i b)

/-- The `N`-site Pauli algebra `P_N` (eq. (2.3)). -/
noncomputable def PauliAlgebra (N : ℕ) : Type := StarQuot ℂ (FreePauliPoly N) (PauliRel N)
noncomputable instance instRingPauliAlgebra (N : ℕ) : Ring (PauliAlgebra N) :=
  inferInstanceAs (Ring (StarQuot ℂ (FreePauliPoly N) (PauliRel N)))
noncomputable instance instAlgebraComplexPauliAlgebra (N : ℕ) : Algebra ℂ (PauliAlgebra N) :=
  inferInstanceAs (Algebra ℂ (StarQuot ℂ (FreePauliPoly N) (PauliRel N)))
noncomputable instance instStarRingPauliAlgebra (N : ℕ) : StarRing (PauliAlgebra N) :=
  inferInstanceAs (StarRing (StarQuot ℂ (FreePauliPoly N) (PauliRel N)))
noncomputable instance instStarModuleComplexPauliAlgebra (N : ℕ) :
    StarModule ℂ (PauliAlgebra N) :=
  inferInstanceAs (StarModule ℂ (StarQuot ℂ (FreePauliPoly N) (PauliRel N)))
noncomputable instance instInhabitedPauliAlgebra (N : ℕ) : Inhabited (PauliAlgebra N) :=
  inferInstanceAs (Inhabited (StarQuot ℂ (FreePauliPoly N) (PauliRel N)))

/-- Canonical quotient `*`-algebra homomorphism `FreePauliPoly N →⋆ₐ[ℂ] PauliAlgebra N`. -/
noncomputable def pauliQuotMk (N : ℕ) : FreePauliPoly N →⋆ₐ[ℂ] PauliAlgebra N :=
  StarQuot.mk ℂ (PauliRel N)
theorem pauliQuotMk_surjective (N : ℕ) : Function.Surjective (pauliQuotMk N) :=
  StarQuot.mk_surjective ℂ (PauliRel N)
theorem pauliQuotMk_rel {N : ℕ} {a b : FreePauliPoly N} (h : PauliRel N a b) :
    pauliQuotMk N a = pauliQuotMk N b := StarQuot.mk_rel ℂ h

/-- The Pauli generator `σᵢᵃ` in `PauliAlgebra N`. -/
noncomputable def sigma {N : ℕ} (i : Fin N) (a : PauliAxis) : PauliAlgebra N :=
  pauliQuotMk N (freeSigma i a)
theorem sigma_def {N : ℕ} (i : Fin N) (a : PauliAxis) :
    sigma i a = pauliQuotMk N (freeSigma i a) := (rfl)
@[simp, grind =] theorem pauliQuotMk_freeSigma {N : ℕ} (i : Fin N) (a : PauliAxis) :
    pauliQuotMk N (freeSigma i a) = sigma i a := (rfl)
@[simp, grind =] theorem star_sigma {N : ℕ} (i : Fin N) (a : PauliAxis) :
    star (sigma i a) = sigma i a := by rw [sigma_def, ← map_star, star_freeSigma]
theorem isSelfAdjoint_sigma {N : ℕ} (i : Fin N) (a : PauliAxis) : IsSelfAdjoint (sigma i a) :=
  star_sigma i a
@[simp, grind =] theorem sigma_sq {N : ℕ} (i : Fin N) (a : PauliAxis) :
    sigma i a * sigma i a = 1 := by
  simpa only [sigma_def, ← map_mul, map_one] using pauliQuotMk_rel (PauliRel.sq i a)
theorem sigma_x_mul_y {N : ℕ} (i : Fin N) : sigma i .x * sigma i .y = Complex.I • sigma i .z := by
  simpa only [sigma_def, ← map_mul, ← map_smul] using pauliQuotMk_rel (PauliRel.xy i)
theorem sigma_y_mul_z {N : ℕ} (i : Fin N) : sigma i .y * sigma i .z = Complex.I • sigma i .x := by
  simpa only [sigma_def, ← map_mul, ← map_smul] using pauliQuotMk_rel (PauliRel.yz i)
theorem sigma_z_mul_x {N : ℕ} (i : Fin N) : sigma i .z * sigma i .x = Complex.I • sigma i .y := by
  simpa only [sigma_def, ← map_mul, ← map_smul] using pauliQuotMk_rel (PauliRel.zx i)
theorem sigma_anticomm {N : ℕ} {i : Fin N} {a b : PauliAxis} (hab : a ≠ b) :
    sigma i a * sigma i b + sigma i b * sigma i a = 0 := by
  simpa only [sigma_def, ← map_mul, ← map_add, map_zero] using
    pauliQuotMk_rel (PauliRel.anticomm i a b hab)
theorem sigma_y_mul_x {N : ℕ} (i : Fin N) :
    sigma i .y * sigma i .x = -Complex.I • sigma i .z := by
  rw [eq_neg_of_add_eq_zero_right (sigma_anticomm (i := i) (by decide : PauliAxis.x ≠ .y)),
    sigma_x_mul_y, neg_smul]
theorem sigma_z_mul_y {N : ℕ} (i : Fin N) :
    sigma i .z * sigma i .y = -Complex.I • sigma i .x := by
  rw [eq_neg_of_add_eq_zero_right (sigma_anticomm (i := i) (by decide : PauliAxis.y ≠ .z)),
    sigma_y_mul_z, neg_smul]
theorem sigma_x_mul_z {N : ℕ} (i : Fin N) :
    sigma i .x * sigma i .z = -Complex.I • sigma i .y := by
  rw [eq_neg_of_add_eq_zero_right (sigma_anticomm (i := i) (by decide : PauliAxis.z ≠ .x)),
    sigma_z_mul_x, neg_smul]
theorem sigma_mul_comm_of_ne {N : ℕ} {i j : Fin N} (hij : i ≠ j) (a b : PauliAxis) :
    sigma i a * sigma j b = sigma j b * sigma i a := by
  simpa only [sigma_def, ← map_mul] using pauliQuotMk_rel (PauliRel.comm i j hij a b)

@[ext] theorem pauliAlgebra_hom_ext {N : ℕ} {B : Type*} [Semiring B] [Algebra ℂ B] [StarRing B]
    {f g : PauliAlgebra N →⋆ₐ[ℂ] B} (h : ∀ i a, f (sigma i a) = g (sigma i a)) : f = g :=
  StarQuot.hom_ext fun p ↦ DFunLike.congr_fun
    (StarAlgebra.SelfAdjointFreeAlgebra.hom_ext fun ⟨i, a⟩ ↦ h i a :
      f.comp (pauliQuotMk N) = g.comp (pauliQuotMk N)) p

private noncomputable def pauliFreeLiftBundle {N : ℕ} {B : Type*} [Ring B] [Algebra ℂ B]
    [StarRing B] [StarModule ℂ B] (f : Fin N → PauliAxis → B) (h_sa : ∀ i a, IsSelfAdjoint (f i a))
    (h_sq : ∀ i a, f i a * f i a = 1) (h_xy : ∀ i, f i .x * f i .y = Complex.I • f i .z)
    (h_yz : ∀ i, f i .y * f i .z = Complex.I • f i .x)
    (h_zx : ∀ i, f i .z * f i .x = Complex.I • f i .y)
    (h_anti : ∀ i a b, a ≠ b → f i a * f i b + f i b * f i a = 0)
    (h_comm : ∀ i j, i ≠ j → ∀ b c, f i b * f j c = f j c * f i b) :
    { φ : FreePauliPoly N →⋆ₐ[ℂ] B // ∀ a b, PauliRel N a b → φ a = φ b } :=
  ⟨StarAlgebra.SelfAdjointFreeAlgebra.lift (fun p ↦ f p.1 p.2) (fun p ↦ h_sa p.1 p.2),
    fun a b hab ↦ by
      induction hab with
      | sq => simp [freeSigma_def, h_sq] | xy => simp [freeSigma_def, h_xy]
      | yz => simp [freeSigma_def, h_yz] | zx => simp [freeSigma_def, h_zx]
      | anticomm i a b hab => simp [freeSigma_def, h_anti i a b hab]
      | comm i j hij b c => simp [freeSigma_def, h_comm i j hij b c]⟩

/-- Universal lifting of a self-adjoint family satisfying the Pauli relations to a unital
`*`-algebra homomorphism `PauliAlgebra N →⋆ₐ[ℂ] B`. -/
noncomputable def pauliAlgebraLift {N : ℕ} {B : Type*} [Ring B] [Algebra ℂ B] [StarRing B]
    [StarModule ℂ B] (f : Fin N → PauliAxis → B) (h_sa : ∀ i a, IsSelfAdjoint (f i a))
    (h_sq : ∀ i a, f i a * f i a = 1) (h_xy : ∀ i, f i .x * f i .y = Complex.I • f i .z)
    (h_yz : ∀ i, f i .y * f i .z = Complex.I • f i .x)
    (h_zx : ∀ i, f i .z * f i .x = Complex.I • f i .y)
    (h_anti : ∀ i a b, a ≠ b → f i a * f i b + f i b * f i a = 0)
    (h_comm : ∀ i j, i ≠ j → ∀ b c, f i b * f j c = f j c * f i b) : PauliAlgebra N →⋆ₐ[ℂ] B :=
  StarQuot.liftEquiv (pauliFreeLiftBundle f h_sa h_sq h_xy h_yz h_zx h_anti h_comm)

@[simp, grind =] theorem pauliAlgebraLift_sigma {N : ℕ} {B : Type*} [Ring B] [Algebra ℂ B]
    [StarRing B] [StarModule ℂ B] (f : Fin N → PauliAxis → B) (h_sa : ∀ i a, IsSelfAdjoint (f i a))
    (h_sq : ∀ i a, f i a * f i a = 1) (h_xy : ∀ i, f i .x * f i .y = Complex.I • f i .z)
    (h_yz : ∀ i, f i .y * f i .z = Complex.I • f i .x)
    (h_zx : ∀ i, f i .z * f i .x = Complex.I • f i .y)
    (h_anti : ∀ i a b, a ≠ b → f i a * f i b + f i b * f i a = 0)
    (h_comm : ∀ i j, i ≠ j → ∀ b c, f i b * f j c = f j c * f i b) (i : Fin N) (a : PauliAxis) :
    pauliAlgebraLift f h_sa h_sq h_xy h_yz h_zx h_anti h_comm (sigma i a) = f i a := by
  change (StarQuot.liftEquiv (pauliFreeLiftBundle f h_sa h_sq h_xy h_yz h_zx h_anti h_comm))
    (StarQuot.mk ℂ (PauliRel N) (freeSigma i a)) = f i a
  rw [StarQuot.liftEquiv_mk]; exact StarAlgebra.SelfAdjointFreeAlgebra.lift_X _ _ (i, a)

end QuotientAlgebra

/-! ### 3. Pauli Strings, Normal Form Reduction, and Bounded-Degree Words -/

section NormalForm

/-- Canonical site-indexed Pauli string assigning `none` (identity) or `some a` (`σᵢᵃ`). -/
abbrev PauliString (N : ℕ) : Type := Fin N → Option PauliAxis
/-- The support of a Pauli string `p`: the set of sites `i` where `p i ≠ none`. -/
def pauliStringSupport {N : ℕ} (p : PauliString N) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ (p i).isSome
theorem pauliStringSupport_def {N : ℕ} (p : PauliString N) :
    pauliStringSupport p = Finset.univ.filter fun i ↦ (p i).isSome := (rfl)
@[simp, grind =] theorem mem_pauliStringSupport {N : ℕ} (p : PauliString N) (i : Fin N) :
    i ∈ pauliStringSupport p ↔ (p i).isSome = true := by simp [pauliStringSupport_def]
/-- The degree (Pauli weight) of a Pauli string `p`. -/
def pauliStringDeg {N : ℕ} (p : PauliString N) : ℕ := (pauliStringSupport p).card
theorem pauliStringDeg_def {N : ℕ} (p : PauliString N) :
    pauliStringDeg p = (pauliStringSupport p).card := (rfl)
theorem pauliStringDeg_le {N : ℕ} (p : PauliString N) : pauliStringDeg p ≤ N := by
  rw [pauliStringDeg_def]; simpa using (pauliStringSupport p).card_le_univ

/-- Single-site Pauli operator extended with identity (`none ↦ 1`). -/
noncomputable def sigmaOption {N : ℕ} (i : Fin N) : Option PauliAxis → PauliAlgebra N
  | none => 1 | some a => sigma i a
theorem sigmaOption_def {N : ℕ} (i : Fin N) (u : Option PauliAxis) :
    sigmaOption i u = match u with | none => 1 | some a => sigma i a := (rfl)
@[simp, grind =] theorem sigmaOption_none {N : ℕ} (i : Fin N) : sigmaOption i none = 1 := (rfl)
@[simp, grind =] theorem sigmaOption_some {N : ℕ} (i : Fin N) (a : PauliAxis) :
    sigmaOption i (some a) = sigma i a := (rfl)
@[simp, grind =] theorem star_sigmaOption {N : ℕ} (i : Fin N) (u : Option PauliAxis) :
    star (sigmaOption i u) = sigmaOption i u := by cases u <;> simp
theorem sigmaOption_mul_comm_of_ne {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    (u v : Option PauliAxis) :
    sigmaOption i u * sigmaOption j v = sigmaOption j v * sigmaOption i u := by
  cases u <;> cases v <;> simp [sigma_mul_comm_of_ne hij]

/-- Canonical normal-form monomial `σ_{i₁}^{a₁} ⋯ σ_{iᵣ}^{aᵣ}` with `i₁ < ⋯ < iᵣ`. -/
noncomputable def pauliMonomial {N : ℕ} (p : PauliString N) : PauliAlgebra N :=
  ((List.finRange N).map fun i ↦ sigmaOption i (p i)).prod
theorem pauliMonomial_def {N : ℕ} (p : PauliString N) :
    pauliMonomial p = ((List.finRange N).map fun i ↦ sigmaOption i (p i)).prod := (rfl)

private lemma commute_sigmaOption_list_prod {N : ℕ} (p : PauliString N)
    {i : Fin N} (u : Option PauliAxis) {L : List (Fin N)} (hi : i ∉ L) :
    Commute (sigmaOption i u) (L.map fun j ↦ sigmaOption j (p j)).prod := by
  induction L with
  | nil => simp [Commute, SemiconjBy]
  | cons j t ih =>
    simpa [Commute, SemiconjBy] using Commute.mul_right
      (sigmaOption_mul_comm_of_ne (fun h ↦ hi (by subst h; simp)) u (p j))
      (ih fun h ↦ hi (List.mem_cons_of_mem j h))

private lemma star_list_prod_sigmaOption {N : ℕ} (p : PauliString N) {L : List (Fin N)}
    (hL : L.Nodup) :
    star (L.map fun j ↦ sigmaOption j (p j)).prod = (L.map fun j ↦ sigmaOption j (p j)).prod := by
  induction L with | nil => simp | cons j t ih =>
    rw [List.nodup_cons] at hL
    simp only [List.map_cons, List.prod_cons, star_mul, star_sigmaOption, ih hL.2]
    exact (commute_sigmaOption_list_prod p (p j) hL.1).symm

@[simp, grind =] theorem star_pauliMonomial {N : ℕ} (p : PauliString N) :
    star (pauliMonomial p) = pauliMonomial p :=
  star_list_prod_sigmaOption p (List.nodup_finRange N)
theorem isSelfAdjoint_pauliMonomial {N : ℕ} (p : PauliString N) :
    IsSelfAdjoint (pauliMonomial p) := star_pauliMonomial p
@[simp] theorem pauliMonomial_none {N : ℕ} :
    pauliMonomial (fun _ : Fin N ↦ (none : Option PauliAxis)) = 1 := by
  rw [pauliMonomial_def, show ((List.finRange N).map fun i ↦ sigmaOption i none) =
    List.replicate N (1 : PauliAlgebra N) from List.ext_getElem (by simp) (by simp),
    List.prod_replicate, one_pow]

private lemma list_prod_update_none {N : ℕ} (i : Fin N) (a : PauliAxis) {L : List (Fin N)}
    (hL : L.Nodup) :
    (L.map fun j ↦ sigmaOption j (Function.update (fun _ ↦ none) i (some a) j)).prod =
      if i ∈ L then sigma i a else 1 := by
  induction L with | nil => simp | cons j t ih =>
    rw [List.nodup_cons] at hL; simp only [List.map_cons, List.prod_cons, ih hL.2]
    by_cases hij : j = i; · subst hij; simp [hL.1]
    · simp [Function.update_of_ne hij, Ne.symm hij]

theorem pauliMonomial_single {N : ℕ} (i : Fin N) (a : PauliAxis) :
    pauliMonomial (Function.update (fun _ ↦ none) i (some a)) = sigma i a := by
  rw [pauliMonomial_def, list_prod_update_none i a (List.nodup_finRange N),
    ite_eq_left_iff.mpr fun h ↦ absurd (List.mem_finRange i) h]

/-- The fourth-root phase group `{1, -1, i, -i}` arising in Pauli normal-form multiplication. -/
inductive PauliPhase : Type
  | one | negOne | i | negI
  deriving DecidableEq, Repr
instance instFintypePauliPhase : Fintype PauliPhase where
  elems := ⟨[PauliPhase.one, PauliPhase.negOne, PauliPhase.i, PauliPhase.negI], by decide⟩
  complete c := by cases c <;> simp

/-- Interpretation of `PauliPhase` in `ℂ`. -/
def PauliPhase.toComplex : PauliPhase → ℂ
  | .one => 1 | .negOne => -1 | .i => Complex.I | .negI => -Complex.I
theorem PauliPhase.toComplex_def (c : PauliPhase) : c.toComplex = match c with
    | .one => 1 | .negOne => -1 | .i => Complex.I | .negI => -Complex.I := (rfl)
@[simp, grind =] theorem PauliPhase.toComplex_one : PauliPhase.one.toComplex = 1 := (rfl)
@[simp, grind =] theorem PauliPhase.toComplex_negOne : PauliPhase.negOne.toComplex = -1 := (rfl)
@[simp, grind =] theorem PauliPhase.toComplex_i : PauliPhase.i.toComplex = Complex.I := (rfl)
@[simp, grind =] theorem PauliPhase.toComplex_negI :
    PauliPhase.negI.toComplex = -Complex.I := (rfl)
/-- Group multiplication in `PauliPhase`. -/
def PauliPhase.mul : PauliPhase → PauliPhase → PauliPhase
  | .one, c => c | c, .one => c
  | .negOne, .negOne => .one | .negOne, .i => .negI | .negOne, .negI => .i
  | .i, .negOne => .negI | .negI, .negOne => .i
  | .i, .i => .negOne | .i, .negI => .one | .negI, .i => .one | .negI, .negI => .negOne
/-- Complex conjugation in `PauliPhase`. -/
def PauliPhase.conj : PauliPhase → PauliPhase
  | .one => .one | .negOne => .negOne | .i => .negI | .negI => .i
/-- Whether a `PauliPhase` is real (`±1`). -/
def PauliPhase.isReal : PauliPhase → Bool | .one | .negOne => true | .i | .negI => false
@[simp, grind =] theorem PauliPhase.toComplex_mul (c₁ c₂ : PauliPhase) :
    (c₁.mul c₂).toComplex = c₁.toComplex * c₂.toComplex := by
  cases c₁ <;> cases c₂ <;> simp [PauliPhase.mul]
@[simp, grind =] theorem PauliPhase.toComplex_conj (c : PauliPhase) :
    c.conj.toComplex = star c.toComplex := by cases c <;> simp [PauliPhase.conj]
theorem PauliPhase.toComplex_ne_zero (c : PauliPhase) : c.toComplex ≠ 0 := by
  cases c <;> simp [Complex.I_ne_zero]
theorem PauliPhase.toComplex_mem (c : PauliPhase) :
    c.toComplex ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ) := by cases c <;> simp
theorem PauliPhase.toComplex_injective : Function.Injective PauliPhase.toComplex := by
  intro c₁ c₂ h; cases c₁ <;> cases c₂ <;> simp_all [Complex.ext_iff] <;> norm_num at h
theorem PauliPhase.mul_one (c : PauliPhase) : c.mul .one = c := by cases c <;> rfl
theorem PauliPhase.one_mul (c : PauliPhase) : PauliPhase.one.mul c = c := by cases c <;> rfl
theorem PauliPhase.mul_assoc (c₁ c₂ c₃ : PauliPhase) :
    (c₁.mul c₂).mul c₃ = c₁.mul (c₂.mul c₃) := by cases c₁ <;> cases c₂ <;> cases c₃ <;> rfl

/-- Single-site product table on `Option PauliAxis`, returning `(phase, axis)`. -/
def mulOptionPauli : Option PauliAxis → Option PauliAxis → PauliPhase × Option PauliAxis
  | none, v => (.one, v) | u, none => (.one, u)
  | some .x, some .x => (.one, none) | some .y, some .y => (.one, none)
  | some .z, some .z => (.one, none)
  | some .x, some .y => (.i, some .z) | some .y, some .x => (.negI, some .z)
  | some .y, some .z => (.i, some .x) | some .z, some .y => (.negI, some .x)
  | some .z, some .x => (.i, some .y) | some .x, some .z => (.negI, some .y)
@[simp] theorem mulOptionPauli_self (u : Option PauliAxis) :
    mulOptionPauli u u = (.one, none) := by rcases u with _ | a <;> [rfl; cases a <;> rfl]
@[simp] theorem mulOptionPauli_snd_eq_none_iff (u v : Option PauliAxis) :
    (mulOptionPauli u v).2 = none ↔ u = v := by
  rcases u with _ | a <;> rcases v with _ | b <;>
    [simp [mulOptionPauli]; (cases b <;> simp [mulOptionPauli]);
      (cases a <;> simp [mulOptionPauli]); (cases a <;> cases b <;> simp [mulOptionPauli])]
theorem pauliOptionMatrix_mul (u v : Option PauliAxis) :
    pauliOptionMatrix u * pauliOptionMatrix v =
      (mulOptionPauli u v).1.toComplex • pauliOptionMatrix (mulOptionPauli u v).2 := by
  rcases u with _ | a <;> rcases v with _ | b <;>
    [simp [mulOptionPauli]; simp [mulOptionPauli]; simp [mulOptionPauli];
      cases a <;> cases b <;> simp [mulOptionPauli, pauliMatrix_x_mul_y, pauliMatrix_y_mul_x,
        pauliMatrix_y_mul_z, pauliMatrix_z_mul_y, pauliMatrix_z_mul_x, pauliMatrix_x_mul_z]]
theorem sigmaOption_mul {N : ℕ} (i : Fin N) (u v : Option PauliAxis) :
    sigmaOption i u * sigmaOption i v =
      (mulOptionPauli u v).1.toComplex • sigmaOption i (mulOptionPauli u v).2 := by
  rcases u with _ | a <;> rcases v with _ | b <;>
    [simp [mulOptionPauli]; simp [mulOptionPauli]; simp [mulOptionPauli];
      cases a <;> cases b <;> simp [mulOptionPauli, sigma_x_mul_y, sigma_y_mul_x,
        sigma_y_mul_z, sigma_z_mul_y, sigma_z_mul_x, sigma_x_mul_z]]

/-- Site-wise product of two Pauli strings, returning `(phase, productString)`. -/
def mulPauliString {N : ℕ} (p q : PauliString N) : PauliPhase × PauliString N :=
  (((List.finRange N).map fun i ↦ (mulOptionPauli (p i) (q i)).1).foldl PauliPhase.mul .one,
    fun i ↦ (mulOptionPauli (p i) (q i)).2)
theorem mulPauliString_def {N : ℕ} (p q : PauliString N) : mulPauliString p q =
    (((List.finRange N).map fun i ↦ (mulOptionPauli (p i) (q i)).1).foldl PauliPhase.mul .one,
      fun i ↦ (mulOptionPauli (p i) (q i)).2) := (rfl)
@[simp, grind =] theorem mulPauliString_snd_apply {N : ℕ} (p q : PauliString N) (i : Fin N) :
    (mulPauliString p q).2 i = (mulOptionPauli (p i) (q i)).2 := (rfl)
/-- Scalar phase coefficient `c` in `pauliMonomial p * pauliMonomial q = c • pauliMonomial r`. -/
def stringProdCoeff {N : ℕ} (p q : PauliString N) : ℂ := (mulPauliString p q).1.toComplex
theorem stringProdCoeff_def {N : ℕ} (p q : PauliString N) :
    stringProdCoeff p q = (mulPauliString p q).1.toComplex := (rfl)
/-- Resulting normal-form Pauli string in `pauliMonomial p * pauliMonomial q`. -/
def stringProdMonomial {N : ℕ} (p q : PauliString N) : PauliString N := (mulPauliString p q).2
theorem stringProdMonomial_def {N : ℕ} (p q : PauliString N) :
    stringProdMonomial p q = (mulPauliString p q).2 := (rfl)
@[simp] theorem stringProdMonomial_eq_none_iff {N : ℕ} (p q : PauliString N) :
    stringProdMonomial p q = (fun _ ↦ none) ↔ p = q := by
  simp [stringProdMonomial_def, funext_iff]
@[simp] theorem stringProdCoeff_self {N : ℕ} (p : PauliString N) : stringProdCoeff p p = 1 := by
  rw [stringProdCoeff_def, mulPauliString_def, show ((List.finRange N).map fun i ↦
    (mulOptionPauli (p i) (p i)).1) = List.replicate N PauliPhase.one from
      List.ext_getElem (by simp) (by simp)]
  have h (n : ℕ) : List.foldl PauliPhase.mul .one (List.replicate n PauliPhase.one) = .one := by
    induction n with | zero => rfl | succ n ih => simpa [List.replicate_succ, PauliPhase.one_mul]
  simp [h]

private lemma foldl_pauliPhase_mul_cons (a : PauliPhase) (l : List PauliPhase) :
    List.foldl PauliPhase.mul .one (a :: l) = a.mul (List.foldl PauliPhase.mul .one l) := by
  have h (acc : PauliPhase) :
      List.foldl PauliPhase.mul acc l = acc.mul (List.foldl PauliPhase.mul .one l) := by
    induction l generalizing acc with
    | nil => simp [PauliPhase.mul_one]
    | cons b t iht =>
      rw [List.foldl_cons, List.foldl_cons, iht, iht (PauliPhase.one.mul b),
        PauliPhase.one_mul, PauliPhase.mul_assoc]
  rw [List.foldl_cons, PauliPhase.one_mul]; exact h a

private lemma prod_sigmaOption_mul {N : ℕ} (p q : PauliString N) {L : List (Fin N)}
    (hL : L.Nodup) :
    (L.map fun i ↦ sigmaOption i (p i)).prod * (L.map fun i ↦ sigmaOption i (q i)).prod =
      ((L.map fun i ↦ (mulOptionPauli (p i) (q i)).1).foldl PauliPhase.mul .one).toComplex •
        (L.map fun i ↦ sigmaOption i (mulOptionPauli (p i) (q i)).2).prod := by
  induction L with | nil => simp | cons i t ih =>
    rw [List.nodup_cons] at hL
    have hcomm := (commute_sigmaOption_list_prod p (q i) hL.1).symm
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, mul_assoc,
      ← mul_assoc _ (sigmaOption i (q i)), hcomm, mul_assoc, ← mul_assoc (sigmaOption i (p i)),
      sigmaOption_mul, ih hL.2, smul_mul_smul_comm, ← PauliPhase.toComplex_mul]
    simp only [List.map_cons, List.prod_cons, foldl_pauliPhase_mul_cons]

/-- Fundamental product identity for normal-form Pauli monomials in `PauliAlgebra N`. -/
theorem pauliMonomial_mul_pauliMonomial {N : ℕ} (p q : PauliString N) :
    pauliMonomial p * pauliMonomial q =
      stringProdCoeff p q • pauliMonomial (stringProdMonomial p q) := by
  simpa [pauliMonomial_def, stringProdCoeff_def, stringProdMonomial_def, mulPauliString_def] using
    prod_sigmaOption_mul p q (List.nodup_finRange N)

/-- Single-site Pauli string `σᵢᵃ`. -/
def singlePauliString {N : ℕ} (i : Fin N) (a : PauliAxis) : PauliString N :=
  Function.update (fun _ ↦ none) i (some a)
theorem singlePauliString_def {N : ℕ} (i : Fin N) (a : PauliAxis) :
    singlePauliString i a = Function.update (fun _ ↦ none) i (some a) := (rfl)
theorem pauliStringDeg_singlePauliString {N : ℕ} (i : Fin N) (a : PauliAxis) :
    pauliStringDeg (singlePauliString i a) = 1 := by
  have hsupp : pauliStringSupport (singlePauliString i a) = {i} := by
    ext j; by_cases hj : j = i <;> simp [singlePauliString, hj]
  rw [pauliStringDeg_def, hsupp, Finset.card_singleton]

/-- Word reduction `NF(w)` sending a generator word `w : List (PauliGen N)` to `(phase, string)`.
-/
def reduceWord {N : ℕ} : List (PauliGen N) → PauliPhase × PauliString N
  | [] => (.one, fun _ ↦ none)
  | (i, a) :: w =>
      let res := reduceWord w; let prod := mulPauliString (singlePauliString i a) res.2
      (res.1.mul prod.1, prod.2)
@[simp] theorem reduceWord_nil {N : ℕ} :
    reduceWord ([] : List (PauliGen N)) = (.one, fun _ ↦ none) := (rfl)
theorem reduceWord_cons {N : ℕ} (i : Fin N) (a : PauliAxis) (w : List (PauliGen N)) :
    reduceWord ((i, a) :: w) =
      let res := reduceWord w; let prod := mulPauliString (singlePauliString i a) res.2
      (res.1.mul prod.1, prod.2) := (rfl)
/-- Normal-form coefficient `C(w) ∈ {1, -1, i, -i}` of a word `w`. -/
def normalCoeff {N : ℕ} (w : List (PauliGen N)) : ℂ := (reduceWord w).1.toComplex
theorem normalCoeff_def {N : ℕ} (w : List (PauliGen N)) :
    normalCoeff w = (reduceWord w).1.toComplex := (rfl)
/-- Normal-form Pauli string underlying `M(w)`. -/
def normalString {N : ℕ} (w : List (PauliGen N)) : PauliString N := (reduceWord w).2
theorem normalString_def {N : ℕ} (w : List (PauliGen N)) :
    normalString w = (reduceWord w).2 := (rfl)
/-- Normal-form monomial `M(w)` in `PauliAlgebra N`. -/
noncomputable def normalMonomial {N : ℕ} (w : List (PauliGen N)) : PauliAlgebra N :=
  pauliMonomial (normalString w)
theorem normalMonomial_def {N : ℕ} (w : List (PauliGen N)) :
    normalMonomial w = pauliMonomial (normalString w) := (rfl)
theorem normalCoeff_mem {N : ℕ} (w : List (PauliGen N)) :
    normalCoeff w ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ) := (reduceWord w).1.toComplex_mem
theorem normalCoeff_ne_zero {N : ℕ} (w : List (PauliGen N)) : normalCoeff w ≠ 0 :=
  (reduceWord w).1.toComplex_ne_zero

theorem pauliQuotMk_monomial {N : ℕ} (w : List (PauliGen N)) :
    pauliQuotMk N (StarAlgebra.SelfAdjointFreeAlgebra.monomial w) =
      normalCoeff w • normalMonomial w := by
  induction w with
  | nil => simp [normalCoeff_def, normalMonomial_def, normalString_def]
  | cons g t ih =>
    rcases g with ⟨i, a⟩
    rw [StarAlgebra.SelfAdjointFreeAlgebra.monomial_cons, map_mul, ← freeSigma_def,
      pauliQuotMk_freeSigma, ih, ← pauliMonomial_single i a, mul_smul_comm, normalMonomial_def,
      pauliMonomial_mul_pauliMonomial, smul_smul]
    simp [normalCoeff_def, normalMonomial_def, normalString_def, reduceWord_cons,
      stringProdCoeff_def, stringProdMonomial_def, ← singlePauliString_def]

theorem pauliStringDeg_mulPauliString_le {N : ℕ} (p q : PauliString N) :
    pauliStringDeg (mulPauliString p q).2 ≤ pauliStringDeg p + pauliStringDeg q := by
  refine (Finset.card_le_card fun i hi ↦ ?_).trans (Finset.card_union_le _ _)
  rw [mem_pauliStringSupport, mulPauliString_snd_apply] at hi
  rw [Finset.mem_union, mem_pauliStringSupport, mem_pauliStringSupport]
  cases hp : p i <;> cases hq : q i <;> simp_all [mulOptionPauli]

theorem pauliStringDeg_normalString_le {N : ℕ} (w : List (PauliGen N)) :
    pauliStringDeg (normalString w) ≤ w.length := by
  induction w with
  | nil => simp [normalString_def, pauliStringDeg_def, pauliStringSupport_def]
  | cons g t ih =>
    have hle := pauliStringDeg_mulPauliString_le (singlePauliString g.1 g.2) (normalString t)
    rw [pauliStringDeg_singlePauliString] at hle
    change pauliStringDeg (mulPauliString (singlePauliString g.1 g.2) (normalString t)).2 ≤
      t.length + 1; omega

/-- The canonical strictly-increasing generator word corresponding to a Pauli string `p`. -/
def pauliStringWord {N : ℕ} (p : PauliString N) : List (PauliGen N) :=
  (List.finRange N).filterMap fun i ↦ (p i).map fun a ↦ (i, a)
theorem pauliStringWord_def {N : ℕ} (p : PauliString N) :
    pauliStringWord p = (List.finRange N).filterMap fun i ↦ (p i).map fun a ↦ (i, a) := (rfl)

private lemma pauliQuotMk_filterMap_list {N : ℕ} (p : PauliString N) (L : List (Fin N)) :
    pauliQuotMk N (StarAlgebra.SelfAdjointFreeAlgebra.monomial
      (L.filterMap fun i ↦ (p i).map fun a ↦ (i, a))) =
      (L.map fun i ↦ sigmaOption i (p i)).prod := by
  induction L with | nil => simp | cons i t ih =>
    cases hpi : p i with | none => simp [hpi, ih] | some a =>
      simp only [List.filterMap_cons, hpi, Option.map_some, List.map_cons, List.prod_cons,
        sigmaOption_some, StarAlgebra.SelfAdjointFreeAlgebra.monomial_cons, map_mul, ih]; rfl

theorem pauliQuotMk_pauliStringWord {N : ℕ} (p : PauliString N) :
    pauliQuotMk N (StarAlgebra.SelfAdjointFreeAlgebra.monomial (pauliStringWord p)) =
      pauliMonomial p := pauliQuotMk_filterMap_list p (List.finRange N)

theorem pauliStringWord_length {N : ℕ} (p : PauliString N) :
    (pauliStringWord p).length = pauliStringDeg p := by
  have hlen (L : List (Fin N)) : (L.filterMap fun i ↦ (p i).map fun a ↦ (i, a)).length =
      (L.filter fun i ↦ (p i).isSome).length := by
    induction L with | nil => simp | cons i t ih => cases hpi : p i <;> simp [hpi, ih]
  rw [pauliStringWord_def, hlen, pauliStringDeg_def, pauliStringSupport_def,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange N).filter _)]
  congr 1; ext i; simp

/-- Bounded-degree Pauli strings `W̃_d` (eq. (2.5)). -/
abbrev BoundedPauliString (N d : ℕ) : Type := { p : PauliString N // pauliStringDeg p ≤ d }
instance instNonemptyBoundedPauliString (N d : ℕ) : Nonempty (BoundedPauliString N d) :=
  ⟨⟨fun _ ↦ none, by simp [pauliStringDeg_def, pauliStringSupport_def]⟩⟩
instance instFintypeBoundedPauliString (N d : ℕ) : Fintype (BoundedPauliString N d) :=
  Subtype.fintype fun p ↦ pauliStringDeg p ≤ d
theorem card_pauliString (N : ℕ) : Fintype.card (PauliString N) = 4 ^ N := by simp [PauliString]

private def pauliStringSupportEquiv {N : ℕ} (s : Finset (Fin N)) :
    { p : PauliString N // pauliStringSupport p = s } ≃ (s → PauliAxis) where
  toFun p i := Option.get (p.1 i.1) ((mem_pauliStringSupport p.1 i.1).mp (p.2.symm ▸ i.2))
  invFun f := ⟨fun i ↦ if hi : i ∈ s then some (f ⟨i, hi⟩) else none,
    by ext i; by_cases hi : i ∈ s <;> simp [hi]⟩
  left_inv p := Subtype.ext (funext fun i ↦ by
    by_cases hi : i ∈ s; · simp [hi]
    · have hnot : i ∉ pauliStringSupport p.1 := p.2.symm ▸ hi
      rw [mem_pauliStringSupport] at hnot; cases h : p.1 i <;> simp_all)
  right_inv f := funext fun ⟨i, hi⟩ ↦ by simp [hi]

/-- Exact cardinality of `W̃_d`: `∑ i ∈ Finset.range (d + 1), N.choose i * 3 ^ i` (Table 2). -/
theorem card_boundedPauliString (N d : ℕ) :
    Fintype.card (BoundedPauliString N d) =
      ∑ i ∈ Finset.range (d + 1), Nat.choose N i * 3 ^ i := by
  rw [Fintype.card_subtype]
  let S := Finset.univ.filter fun s : Finset (Fin N) ↦ s.card ≤ d
  rw [Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter fun p : PauliString N ↦ pauliStringDeg p ≤ d)
    (f := pauliStringSupport) (t := S) fun p hp ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2⟩]
  have hcard : ∀ s ∈ S, (Finset.filter (fun p ↦ pauliStringSupport p = s)
      (Finset.univ.filter fun p : PauliString N ↦ pauliStringDeg p ≤ d)).card = 3 ^ s.card := by
    intro s hs; rw [Finset.filter_filter]
    have hfilt : (Finset.univ.filter fun p ↦ pauliStringDeg p ≤ d ∧ pauliStringSupport p = s) =
        Finset.univ.filter fun p ↦ pauliStringSupport p = s := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hp; rw [pauliStringDeg_def, hp]; exact (Finset.mem_filter.mp hs).2
    rw [hfilt, ← Fintype.card_subtype, Fintype.card_congr (pauliStringSupportEquiv s),
      Fintype.card_fun, card_pauliAxis, Fintype.card_coe]
  rw [Finset.sum_congr rfl hcard, ← Finset.sum_fiberwise_of_maps_to (s := S)
    (t := Finset.range (d + 1)) (g := Finset.card)
    (fun s hs ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hs).2))
    (fun s ↦ 3 ^ s.card)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hp : (S.filter fun s ↦ s.card = i) = Finset.powersetCard i Finset.univ := by
    ext s; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ Nat.le_of_lt_succ (Finset.mem_range.mp hi), h⟩⟩
  rw [hp, Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_powersetCard.mp hs).2],
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Bounded-degree cardinality capped at `min d N + 1`. -/
theorem card_boundedPauliString_min (N d : ℕ) :
    Fintype.card (BoundedPauliString N d) =
      ∑ i ∈ Finset.range (min d N + 1), Nat.choose N i * 3 ^ i := by
  rw [card_boundedPauliString]; by_cases h : d ≤ N; · simp [min_eq_left h]
  · have hNd : N < d := Nat.lt_of_not_le h
    rw [min_eq_right hNd.le,
      ← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hNd.le 1))]
    intro i _ hnot; simp only [Finset.mem_range, not_lt] at hnot
    rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]

end NormalForm

/-! ### 4. Matrix Representation and Trace Orthogonality -/

section MatrixRep

/-- Computational-basis spin configuration `Fin N → Fin 2` for `N` spin-1/2 particles. -/
abbrev SpinConfig (N : ℕ) : Type := Fin N → Fin 2
/-- The $2^N \times 2^N$ complex matrix algebra acting on `N`-qubit configurations. -/
abbrev SpinMatrix (N : ℕ) : Type := Matrix (SpinConfig N) (SpinConfig N) ℂ
theorem card_spinConfig (N : ℕ) : Fintype.card (SpinConfig N) = 2 ^ N := by
  simp [SpinConfig]
theorem finrank_spinMatrix (N : ℕ) : Module.finrank ℂ (SpinMatrix N) = 4 ^ N := by
  rw [Module.finrank_matrix, card_spinConfig, Module.finrank_self, mul_one, ← mul_pow]; norm_num

private def eSingle {N : ℕ} (i : Fin N) : (↥({i} : Finset (Fin N)) → Fin 2) ≃ Fin 2 where
  toFun f := f ⟨i, Finset.mem_singleton_self i⟩; invFun x _ := x
  left_inv f := funext fun ⟨j, hj⟩ ↦ by obtain rfl := Finset.mem_singleton.mp hj; rfl
  right_inv _ := rfl

private def eUniv (N : ℕ) : (↥(Finset.univ : Finset (Fin N)) → Fin 2) ≃ SpinConfig N where
  toFun f j := f ⟨j, Finset.mem_univ j⟩; invFun σ j := σ j.1
  left_inv _ := rfl; right_inv _ := rfl

private noncomputable def submatrixStarAlgEquiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) : Matrix α α ℂ →⋆ₐ[ℂ] Matrix β β ℂ where
  toFun A := A.submatrix e.symm e.symm; map_one' := by simp
  map_mul' _ _ := by rw [Matrix.submatrix_mul_equiv]
  map_zero' := by simp
  map_add' _ _ := by ext; simp
  commutes' _ := by
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.submatrix_smul, Pi.smul_apply,
      Matrix.submatrix_one_equiv]
  map_star' _ := by simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix]

/-- Embedding of a single-site $2 \times 2$ operator on site `i` into `SpinMatrix N`. -/
noncomputable def siteEmbed {N : ℕ} (i : Fin N) : Matrix (Fin 2) (Fin 2) ℂ →⋆ₐ[ℂ] SpinMatrix N :=
  (submatrixStarAlgEquiv (eUniv N)).comp
    ((TauCeti.QuantumSpin.inclusion (Finset.subset_univ ({i} : Finset (Fin N)))).comp
      (submatrixStarAlgEquiv (eSingle i).symm))

theorem siteEmbed_apply {N : ℕ} (i : Fin N) (M : Matrix (Fin 2) (Fin 2) ℂ) (σ τ : SpinConfig N) :
    siteEmbed i M σ τ = if ∀ j : Fin N, j ≠ i → σ j = τ j then M (σ i) (τ i) else 0 := by
  simp only [siteEmbed, StarAlgHom.comp_apply, submatrixStarAlgEquiv, StarAlgHom.coe_mk,
    Matrix.submatrix_apply, TauCeti.QuantumSpin.inclusion_apply, eUniv, eSingle,
    Equiv.coe_fn_symm_mk, Finset.mem_singleton, Finset.restrict₂_def]
  exact if_congr ⟨fun H j hj ↦ H ⟨j, Finset.mem_univ j⟩ hj, fun H j hj ↦ H j.1 hj⟩ rfl rfl

theorem siteEmbed_commute {N : ℕ} {i j : Fin N} (hij : i ≠ j) (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    siteEmbed i M₁ * siteEmbed j M₂ = siteEmbed j M₂ * siteEmbed i M₁ := by
  have hcomm := TauCeti.QuantumSpin.commute_inclusion_inclusion
    (Finset.subset_univ ({i} : Finset (Fin N))) (Finset.subset_univ ({j} : Finset (Fin N)))
    (Finset.disjoint_singleton.mpr hij) (submatrixStarAlgEquiv (eSingle i).symm M₁)
    (submatrixStarAlgEquiv (eSingle j).symm M₂)
  simpa only [siteEmbed, StarAlgHom.comp_apply, ← map_mul] using
    congrArg (submatrixStarAlgEquiv (eUniv N)) hcomm.eq

/-- Elementary tensor product `⊗_{i=1}^N M_i` of single-site $2 \times 2$ matrices. -/
noncomputable def tensorDiagMatrix {N : ℕ} (M : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    SpinMatrix N := Matrix.of fun σ τ ↦ ∏ i : Fin N, M i (σ i) (τ i)
theorem tensorDiagMatrix_def {N : ℕ} (M : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    tensorDiagMatrix M = Matrix.of fun σ τ ↦ ∏ i : Fin N, M i (σ i) (τ i) := (rfl)
@[simp, grind =] theorem tensorDiagMatrix_apply {N : ℕ}
    (M : Fin N → Matrix (Fin 2) (Fin 2) ℂ) (σ τ : SpinConfig N) :
    tensorDiagMatrix M σ τ = ∏ i : Fin N, M i (σ i) (τ i) := (rfl)

@[simp] theorem tensorDiagMatrix_one {N : ℕ} :
    tensorDiagMatrix (fun _ : Fin N ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext σ τ; rw [tensorDiagMatrix_apply]; by_cases h : σ = τ; · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h; rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

theorem tensorDiagMatrix_mul {N : ℕ} (M₁ M₂ : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    tensorDiagMatrix M₁ * tensorDiagMatrix M₂ = tensorDiagMatrix fun i ↦ M₁ i * M₂ i := by
  ext σ τ; rw [Matrix.mul_apply, tensorDiagMatrix_apply]
  simp_rw [tensorDiagMatrix_apply, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i r ↦ M₁ i (σ i) r * M₂ i r (τ i)).symm

theorem trace_tensorDiagMatrix {N : ℕ} (M : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    (tensorDiagMatrix M).trace = ∏ i : Fin N, (M i).trace := by
  simp only [Matrix.trace, Matrix.diag, tensorDiagMatrix_apply]
  exact (Fintype.prod_sum fun i r ↦ M i r r).symm

theorem siteEmbed_eq_tensorDiagMatrix {N : ℕ} (i : Fin N) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    siteEmbed i M = tensorDiagMatrix (Function.update (fun _ ↦ 1) i M) := by
  ext σ τ; rw [siteEmbed_apply, tensorDiagMatrix_apply]; split_ifs with h
  · rw [Finset.prod_eq_single i (fun j _ hji ↦ by simp [hji, h j hji])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp
  · push Not at h; rcases h with ⟨j, hji, hne⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hji, Matrix.one_apply_ne hne])).symm

/-- Canonical matrix $*$-representation `π : P_N →⋆ₐ[ℂ] M_{2^N}(ℂ)` (eq. (2.6)). -/
noncomputable def pauliRep {N : ℕ} : PauliAlgebra N →⋆ₐ[ℂ] SpinMatrix N :=
  pauliAlgebraLift (fun i a ↦ siteEmbed i (pauliMatrix a))
    (fun i a ↦ by rw [IsSelfAdjoint, ← map_star, star_pauliMatrix])
    (fun i a ↦ by rw [← map_mul, pauliMatrix_mul_self, map_one])
    (fun i ↦ by rw [← map_mul, pauliMatrix_x_mul_y, map_smul])
    (fun i ↦ by rw [← map_mul, pauliMatrix_y_mul_z, map_smul])
    (fun i ↦ by rw [← map_mul, pauliMatrix_z_mul_x, map_smul])
    (fun i a b hab ↦ by rw [← map_mul, ← map_mul, ← map_add, pauliMatrix_anticomm hab, map_zero])
    (fun i j hij b c ↦ siteEmbed_commute hij (pauliMatrix b) (pauliMatrix c))

@[simp, grind =] theorem pauliRep_sigma {N : ℕ} (i : Fin N) (a : PauliAxis) :
    pauliRep (sigma i a) = siteEmbed i (pauliMatrix a) :=
  pauliAlgebraLift_sigma _ _ _ _ _ _ _ _ i a
@[simp, grind =] theorem pauliRep_sigmaOption {N : ℕ} (i : Fin N) (u : Option PauliAxis) :
    pauliRep (sigmaOption i u) = siteEmbed i (pauliOptionMatrix u) := by cases u <;> simp

private lemma pauliRep_list_prod_sigmaOption {N : ℕ} (p : PauliString N)
    {L : List (Fin N)} (hL : L.Nodup) :
    pauliRep (L.map fun i ↦ sigmaOption i (p i)).prod =
      tensorDiagMatrix fun i ↦ if i ∈ L then pauliOptionMatrix (p i) else 1 := by
  induction L with | nil => simp | cons i t ih =>
    rw [List.nodup_cons] at hL
    simp only [List.map_cons, List.prod_cons, map_mul, pauliRep_sigmaOption, ih hL.2,
      siteEmbed_eq_tensorDiagMatrix, tensorDiagMatrix_mul]
    congr 1; funext k; by_cases hk : k = i <;> simp [hk, hL.1]

theorem pauliRep_pauliMonomial {N : ℕ} (p : PauliString N) :
    pauliRep (pauliMonomial p) = tensorDiagMatrix fun i ↦ pauliOptionMatrix (p i) := by
  rw [pauliMonomial_def, pauliRep_list_prod_sigmaOption p (List.nodup_finRange N)]
  congr 1; funext i; simp [List.mem_finRange]

private lemma prod_ite_two_zero {N : ℕ} (P : Fin N → Prop) [DecidablePred P] :
    (∏ i : Fin N, if P i then (2 : ℂ) else 0) = if ∀ i, P i then (2 ^ N : ℂ) else 0 := by
  by_cases h : ∀ i, P i; · simp [h]
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.mpr fun h' ↦ absurd h' hi)

theorem trace_pauliRep_pauliMonomial {N : ℕ} (p : PauliString N) :
    (pauliRep (pauliMonomial p)).trace = if p = (fun _ ↦ none) then (2 ^ N : ℂ) else 0 := by
  rw [pauliRep_pauliMonomial, trace_tensorDiagMatrix]; simp_rw [trace_pauliOptionMatrix]
  simpa [funext_iff] using prod_ite_two_zero fun i ↦ p i = none

/-- Trace orthogonality of Pauli string matrices: `tr(π(M_p) π(M_q)) = 2^N δ_{p, q}`. -/
theorem trace_pauliRep_pauliMonomial_mul {N : ℕ} (p q : PauliString N) :
    (pauliRep (pauliMonomial p) * pauliRep (pauliMonomial q)).trace =
      if p = q then (2 ^ N : ℂ) else 0 := by
  rw [pauliRep_pauliMonomial, pauliRep_pauliMonomial, tensorDiagMatrix_mul,
    trace_tensorDiagMatrix]
  simp_rw [trace_pauliOptionMatrix_mul]
  simpa [funext_iff] using prod_ite_two_zero fun i ↦ p i = q i

theorem linearIndependent_pauliRep_pauliMonomial (N : ℕ) :
    LinearIndependent ℂ (fun p : PauliString N ↦ pauliRep (pauliMonomial p)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc q
  have htr : (pauliRep (pauliMonomial q) *
      ∑ p : PauliString N, c p • pauliRep (pauliMonomial p)).trace = 0 := by
    rw [hc, mul_zero, Matrix.trace_zero]
  rw [Finset.mul_sum, trace_sum] at htr
  simp only [Matrix.mul_smul, trace_smul, smul_eq_mul, trace_pauliRep_pauliMonomial_mul,
    mul_ite, mul_zero] at htr
  rw [Finset.sum_eq_single q (fun p _ hpq ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hpq)
    (fun h ↦ absurd (Finset.mem_univ q) h)] at htr
  rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at htr
  exact (mul_eq_zero.mp htr).resolve_right (pow_ne_zero N (by norm_num))

theorem linearIndependent_pauliMonomial (N : ℕ) : LinearIndependent ℂ (pauliMonomial (N := N)) :=
  (linearIndependent_pauliRep_pauliMonomial N).of_comp pauliRep.toLinearMap

theorem span_range_pauliMonomial (N : ℕ) :
    Submodule.span ℂ (Set.range (pauliMonomial (N := N))) = ⊤ := by
  rw [eq_top_iff]; rintro x -; obtain ⟨F, rfl⟩ := pauliQuotMk_surjective N x
  have hF : F ∈ Submodule.span ℂ
      (Set.range (StarAlgebra.SelfAdjointFreeAlgebra.monomial (R := ℂ) (ι := PauliGen N))) := by
    rw [StarAlgebra.SelfAdjointFreeAlgebra.span_range_monomial]; trivial
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
    (fun c _ _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hF
  rintro _ ⟨w, rfl⟩; rw [pauliQuotMk_monomial]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨normalString w, rfl⟩)

theorem span_range_pauliRep_pauliMonomial (N : ℕ) :
    Submodule.span ℂ (Set.range fun p : PauliString N ↦ pauliRep (pauliMonomial p)) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card (linearIndependent_pauliRep_pauliMonomial N), card_pauliString,
    finrank_spinMatrix]

/-- The matrix representation `pauliRep : PauliAlgebra N →⋆ₐ[ℂ] SpinMatrix N` is bijective. -/
theorem pauliRep_bijective (N : ℕ) : Function.Bijective (pauliRep (N := N)) := by
  constructor
  · change Function.Injective pauliRep.toLinearMap; rw [injective_iff_map_eq_zero]; intro x hx
    have hxspan : x ∈ Submodule.span ℂ (Set.range (pauliMonomial (N := N))) := by
      rw [span_range_pauliMonomial]; trivial
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hxspan
    rw [map_sum] at hx; simp only [map_smul] at hx
    simp [(Fintype.linearIndependent_iff.mp (linearIndependent_pauliRep_pauliMonomial N)) c hx]
  · intro M
    have hM : M ∈ Submodule.span ℂ
        (Set.range fun p : PauliString N ↦ pauliRep (pauliMonomial p)) := by
      rw [span_range_pauliRep_pauliMonomial]; trivial
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hM
    exact ⟨∑ p : PauliString N, c p • pauliMonomial p, by simp [map_sum, map_smul]⟩

/-- The `*`-algebra isomorphism `π : P_N ≃⋆ₐ[ℂ] M_{2^N}(ℂ)`. -/
noncomputable def pauliRepEquiv (N : ℕ) : PauliAlgebra N ≃⋆ₐ[ℂ] SpinMatrix N :=
  StarAlgEquiv.ofBijective pauliRep (pauliRep_bijective N)
theorem pauliRepEquiv_def (N : ℕ) :
    pauliRepEquiv N = StarAlgEquiv.ofBijective pauliRep (pauliRep_bijective N) := (rfl)
@[simp, grind =] theorem pauliRepEquiv_apply {N : ℕ} (x : PauliAlgebra N) :
    pauliRepEquiv N x = pauliRep x := (rfl)
@[simp, grind =] theorem pauliRepEquiv_symm_pauliRep {N : ℕ} (x : PauliAlgebra N) :
    (pauliRepEquiv N).symm (pauliRep x) = x := (pauliRepEquiv N).symm_apply_apply x
@[simp, grind =] theorem pauliRep_pauliRepEquiv_symm {N : ℕ} (M : SpinMatrix N) :
    pauliRep ((pauliRepEquiv N).symm M) = M := (pauliRepEquiv N).apply_symm_apply M

/-- The canonical linear basis of `PauliAlgebra N` indexed by `PauliString N`. -/
noncomputable def pauliBasis (N : ℕ) : Module.Basis (PauliString N) ℂ (PauliAlgebra N) :=
  Module.Basis.mk (linearIndependent_pauliMonomial N)
    (le_of_eq (span_range_pauliMonomial N).symm)
@[simp, grind =] theorem pauliBasis_apply (N : ℕ) (p : PauliString N) :
    pauliBasis N p = pauliMonomial p := Module.Basis.mk_apply _ _ p

/-- The canonical linear basis of `SpinMatrix N` formed by the Pauli string matrices. -/
noncomputable def pauliMatrixBasis (N : ℕ) : Module.Basis (PauliString N) ℂ (SpinMatrix N) :=
  Module.Basis.mk (linearIndependent_pauliRep_pauliMonomial N)
    (le_of_eq (span_range_pauliRep_pauliMonomial N).symm)
@[simp, grind =] theorem pauliMatrixBasis_apply (N : ℕ) (p : PauliString N) :
    pauliMatrixBasis N p = pauliRep (pauliMonomial p) := Module.Basis.mk_apply _ _ p

/-- Uniqueness of normal form for nonzero scalar multiples of normal-form Pauli monomials. -/
theorem pauliMonomial_smul_eq_iff {N : ℕ} {c₁ c₂ : ℂ} {p₁ p₂ : PauliString N} (hc₁ : c₁ ≠ 0) :
    c₁ • pauliMonomial p₁ = c₂ • pauliMonomial p₂ ↔ c₁ = c₂ ∧ p₁ = p₂ := by
  constructor
  · intro heq; have h1 := congrArg (fun x ↦ (pauliBasis N).coord p₁ x) heq
    simp only [map_smul, pauliBasis, Module.Basis.mk_coord_apply, smul_eq_mul,
      mul_one, mul_ite, mul_zero] at h1
    by_cases hp : p₂ = p₁; · subst hp; simp only [↓reduceIte] at h1; exact ⟨h1, rfl⟩
    · simp only [hp, ↓reduceIte] at h1; exact absurd h1 hc₁
  · rintro ⟨rfl, rfl⟩; rfl

theorem reduceWord_pauliStringWord {N : ℕ} (p : PauliString N) :
    reduceWord (pauliStringWord p) = (.one, p) := by
  have h := (pauliQuotMk_monomial (pauliStringWord p)).symm.trans (pauliQuotMk_pauliStringWord p)
  rw [← one_smul ℂ (pauliMonomial p)] at h
  have hres := (pauliMonomial_smul_eq_iff (normalCoeff_ne_zero (pauliStringWord p))).mp h
  exact Prod.ext (PauliPhase.toComplex_injective hres.1) hres.2

theorem reduceWord_pauliStringWord_append {N : ℕ} (p q : PauliString N) :
    reduceWord (pauliStringWord p ++ pauliStringWord q) = mulPauliString p q := by
  have h1 := pauliQuotMk_monomial (pauliStringWord p ++ pauliStringWord q)
  have h2 : pauliQuotMk N (StarAlgebra.SelfAdjointFreeAlgebra.monomial
      (pauliStringWord p ++ pauliStringWord q)) = pauliMonomial p * pauliMonomial q := by
    rw [StarAlgebra.SelfAdjointFreeAlgebra.monomial_append, map_mul,
      pauliQuotMk_pauliStringWord, pauliQuotMk_pauliStringWord]
  have hres := (pauliMonomial_smul_eq_iff (normalCoeff_ne_zero _)).mp
    ((h1.symm.trans h2).trans (pauliMonomial_mul_pauliMonomial p q))
  exact Prod.ext (PauliPhase.toComplex_injective hres.1) hres.2

/-- Every element of `PauliAlgebra N` expands over `BoundedPauliString N d` whenever `N ≤ d`. -/
theorem eq_sum_boundedPauliString_of_le (N : ℕ) {d : ℕ} (hd : N ≤ d) (f : PauliAlgebra N) :
    ∃ c : BoundedPauliString N d → ℂ,
      f = ∑ w : BoundedPauliString N d, c w • pauliMonomial w.1 := by
  have hf : f ∈ Submodule.span ℂ (Set.range (pauliMonomial (N := N))) := by
    rw [span_range_pauliMonomial]; trivial
  obtain ⟨c₀, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hf
  refine ⟨fun w ↦ c₀ w.1, ?_⟩
  let e : BoundedPauliString N d ≃ PauliString N :=
    { toFun w := w.1, invFun p := ⟨p, (pauliStringDeg_le p).trans hd⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  exact (Fintype.sum_equiv e _ (fun p ↦ c₀ p • pauliMonomial p) fun _ ↦ rfl).symm

/-- An element `f ∈ P_N` is *nonnegative* (`f ⪰ 0`) if `π(f)` is positive semidefinite. -/
def IsNonneg {N : ℕ} (f : PauliAlgebra N) : Prop := (pauliRep f).PosSemidef
theorem isNonneg_def {N : ℕ} (f : PauliAlgebra N) : IsNonneg f = (pauliRep f).PosSemidef := (rfl)
@[simp, grind =] theorem isNonneg_iff {N : ℕ} (f : PauliAlgebra N) :
    IsNonneg f ↔ (pauliRep f).PosSemidef := Iff.rfl

end MatrixRep

/-! ### 5. Sums of Hermitian Squares, Nonnegativity Equivalence, and Degree Calculus -/

section SOHSAndDegree

/-- **Helton's Gram-Matrix Lemma (Lemma 2.1):** an element `f ∈ ℂ⟨x⟩` of degree `2 * d` is a
sum of Hermitian squares iff `f = gramPoly G` for some `G ⪰ 0`. -/
theorem helton_gram_lmi_of_wordDeg_eq {ι : Type*} [Fintype ι] {d : ℕ}
    {f : StarAlgebra.SelfAdjointFreeAlgebra ℂ ι} (hdeg : f.wordDeg = 2 * d) :
    StarAlgebra.IsSumOfHermitianSquares f ↔
      ∃ G : Matrix (StarAlgebra.SelfAdjointFreeAlgebra.BoundedWord ι d)
        (StarAlgebra.SelfAdjointFreeAlgebra.BoundedWord ι d) ℂ,
        G.PosSemidef ∧ f = StarAlgebra.SelfAdjointFreeAlgebra.gramPoly G :=
  StarAlgebra.SelfAdjointFreeAlgebra.isSumOfHermitianSquares_iff_exists_posSemidef_of_wordDeg_eq
    hdeg

/-- The Pauli Gram polynomial `W̃_d⋆ G W̃_d` indexed by `BoundedPauliString N d`. -/
noncomputable def pauliGramPoly {N d : ℕ}
    (G : Matrix (BoundedPauliString N d) (BoundedPauliString N d) ℂ) : PauliAlgebra N :=
  ∑ u : BoundedPauliString N d, ∑ v : BoundedPauliString N d,
    G u v • (star (pauliMonomial u.1) * pauliMonomial v.1)

theorem pauliGramPoly_def {N d : ℕ}
    (G : Matrix (BoundedPauliString N d) (BoundedPauliString N d) ℂ) :
    pauliGramPoly G = ∑ u : BoundedPauliString N d, ∑ v : BoundedPauliString N d,
      G u v • (star (pauliMonomial u.1) * pauliMonomial v.1) := (rfl)

@[simp, grind =] theorem pauliGramPoly_zero {N d : ℕ} :
    pauliGramPoly (0 : Matrix (BoundedPauliString N d) (BoundedPauliString N d) ℂ) = 0 := by
  simp [pauliGramPoly_def]

@[simp, grind =] theorem pauliGramPoly_add {N d : ℕ}
    (G H : Matrix (BoundedPauliString N d) (BoundedPauliString N d) ℂ) :
    pauliGramPoly (G + H) = pauliGramPoly G + pauliGramPoly H := by
  simp [pauliGramPoly_def, add_smul, Finset.sum_add_distrib]

@[simp, grind =] theorem pauliGramPoly_smul {N d : ℕ} (c : ℂ)
    (G : Matrix (BoundedPauliString N d) (BoundedPauliString N d) ℂ) :
    pauliGramPoly (c • G) = c • pauliGramPoly G := by
  simp [pauliGramPoly_def, Finset.smul_sum, smul_smul]

theorem pauliGramPoly_conjTranspose_mul_self {N d : ℕ} {m : Type*} [Fintype m]
    (A : Matrix m (BoundedPauliString N d) ℂ) :
    pauliGramPoly (Aᴴ * A) =
      ∑ k : m, star (∑ u : BoundedPauliString N d, A k u • pauliMonomial u.1) *
        (∑ v : BoundedPauliString N d, A k v • pauliMonomial v.1) := by
  symm
  have hterm (k : m) :
      star (∑ u : BoundedPauliString N d, A k u • pauliMonomial u.1) *
        (∑ v : BoundedPauliString N d, A k v • pauliMonomial v.1) =
        ∑ u : BoundedPauliString N d, ∑ v : BoundedPauliString N d,
          (star (A k u) * A k v) • (star (pauliMonomial u.1) * pauliMonomial v.1) := by
    rw [star_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
  simp_rw [hterm]; rw [Finset.sum_comm, pauliGramPoly_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_smul]

@[simp] theorem pauliMonomial_mul_self {N : ℕ} (p : PauliString N) :
    pauliMonomial p * pauliMonomial p = 1 := by
  rw [pauliMonomial_mul_pauliMonomial, stringProdCoeff_self,
    (stringProdMonomial_eq_none_iff p p).mpr rfl, pauliMonomial_none, one_smul]

theorem pauliMonomial_star_mul_self {N : ℕ} (p : PauliString N) :
    star (pauliMonomial p) * pauliMonomial p = 1 := by
  rw [star_pauliMonomial, pauliMonomial_mul_self]

@[simp] theorem pauliGramPoly_one {N d : ℕ} :
    pauliGramPoly (1 : Matrix (BoundedPauliString N d) (BoundedPauliString N d) ℂ) =
      (Fintype.card (BoundedPauliString N d) : ℂ) • (1 : PauliAlgebra N) := by
  classical
  rw [pauliGramPoly_def]
  have hrow (u : BoundedPauliString N d) :
      ∑ v : BoundedPauliString N d, (1 : Matrix _ _ ℂ) u v •
        (star (pauliMonomial u.1) * pauliMonomial v.1) = (1 : PauliAlgebra N) := by
    rw [Finset.sum_eq_single u (fun v _ hvu ↦ by simp [Matrix.one_apply_ne hvu.symm])
      (fun h ↦ absurd (Finset.mem_univ u) h), Matrix.one_apply_eq, one_smul,
      pauliMonomial_star_mul_self]
  simp_rw [hrow, Finset.sum_const, Finset.card_univ]
  exact (Nat.cast_smul_eq_nsmul ℂ _ (1 : PauliAlgebra N)).symm

/-- **Proposition 2.2 (Section 2.2):** `f ∈ P_N` is a sum of Hermitian squares iff there exist
`d : ℕ` and a PSD Gram matrix `G ∈ H_+^{|W̃_d|}` such that `f = pauliGramPoly G`. -/
theorem isSumOfHermitianSquares_iff_exists_posSemidef {N : ℕ} (f : PauliAlgebra N) :
    StarAlgebra.IsSumOfHermitianSquares f ↔
      ∃ (d : ℕ) (G : Matrix (BoundedPauliString N d) (BoundedPauliString N d) ℂ),
        G.PosSemidef ∧ f = pauliGramPoly G := by
  constructor
  · intro hf
    obtain ⟨t, g, rfl⟩ := (StarAlgebra.isSumOfHermitianSquares_iff f).mp hf
    choose c hc using fun k : Fin t ↦ eq_sum_boundedPauliString_of_le N le_rfl (g k)
    let A : Matrix (Fin t) (BoundedPauliString N N) ℂ := fun k v ↦ c k v
    refine ⟨N, Aᴴ * A, Matrix.posSemidef_conjTranspose_mul_self A, ?_⟩
    rw [pauliGramPoly_conjTranspose_mul_self]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← hc k]
  · rintro ⟨d, G, hG, rfl⟩
    obtain ⟨A, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hG
    let e := Fintype.equivFin (BoundedPauliString N d)
    refine (StarAlgebra.isSumOfHermitianSquares_iff _).mpr
      ⟨Fintype.card (BoundedPauliString N d),
        fun k ↦ ∑ v : BoundedPauliString N d, A (e.symm k) v • pauliMonomial v.1, ?_⟩
    rw [pauliGramPoly_conjTranspose_mul_self]
    exact (Equiv.sum_comp e.symm fun k ↦
      star (∑ u : BoundedPauliString N d, A k u • pauliMonomial u.1) *
        (∑ v : BoundedPauliString N d, A k v • pauliMonomial v.1)).symm

/-- **Theorem 2.3 (`thm1`):** An element `f ∈ P_N` is nonnegative iff it is a sum of Hermitian
squares. -/
theorem isNonneg_iff_isSumOfHermitianSquares {N : ℕ} (f : PauliAlgebra N) :
    IsNonneg f ↔ StarAlgebra.IsSumOfHermitianSquares f := by
  constructor
  · intro hf
    obtain ⟨A, hA⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hf
    let g : PauliAlgebra N := (pauliRepEquiv N).symm A
    have hrep : pauliRep (star g * g) = pauliRep f := by
      rw [map_mul, map_star, Matrix.star_eq_conjTranspose]
      simp [g, hA]
    have hfg : f = star g * g := ((pauliRepEquiv N).injective hrep).symm
    exact hfg ▸ StarAlgebra.isSumOfHermitianSquares_star_mul_self g
  · intro hf
    obtain ⟨t, g, rfl⟩ := (StarAlgebra.isSumOfHermitianSquares_iff f).mp hf
    rw [isNonneg_iff, map_sum]
    refine Finset.sum_induction (fun k ↦ pauliRep (star (g k) * g k)) Matrix.PosSemidef
      (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun k _ ↦ ?_
    rw [map_mul, map_star, Matrix.star_eq_conjTranspose]
    exact Matrix.posSemidef_conjTranspose_mul_self (pauliRep (g k))

/-- Coefficient extraction in the normal-form Pauli basis `pauliBasis N`. -/
noncomputable def pauliCoeff {N : ℕ} (p : PauliString N) : PauliAlgebra N →ₗ[ℂ] ℂ :=
  (pauliBasis N).coord p

theorem pauliCoeff_def {N : ℕ} (p : PauliString N) : pauliCoeff p = (pauliBasis N).coord p := (rfl)

@[simp, grind =] theorem pauliCoeff_pauliMonomial {N : ℕ} (p q : PauliString N) :
    pauliCoeff p (pauliMonomial q) = if q = p then 1 else 0 := by
  classical
  rw [pauliCoeff_def, ← pauliBasis_apply N q, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply, eq_comm]

theorem eq_sum_pauliCoeff {N : ℕ} (f : PauliAlgebra N) :
    f = ∑ p : PauliString N, pauliCoeff p f • pauliMonomial p := by
  calc f = ∑ p : PauliString N, (pauliBasis N).repr f p • pauliBasis N p :=
      ((pauliBasis N).sum_repr f).symm
    _ = ∑ p : PauliString N, pauliCoeff p f • pauliMonomial p := by
      simp [pauliCoeff_def]

theorem pauliCoeff_star {N : ℕ} (p : PauliString N) (f : PauliAlgebra N) :
    pauliCoeff p (star f) = star (pauliCoeff p f) := by
  conv_lhs => rw [eq_sum_pauliCoeff f, star_sum]
  simp_rw [star_smul, star_pauliMonomial, map_sum, map_smul, pauliCoeff_pauliMonomial,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single p (fun q _ hqp ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hqp)
    (fun h ↦ absurd (Finset.mem_univ p) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

theorem isSelfAdjoint_iff_forall_pauliCoeff_im_zero {N : ℕ} (f : PauliAlgebra N) :
    IsSelfAdjoint f ↔ ∀ p : PauliString N, (pauliCoeff p f).im = 0 := by
  constructor
  · intro hf p
    have h := congrArg (pauliCoeff p) hf.star_eq
    rw [pauliCoeff_star, Complex.star_def] at h
    exact Complex.conj_eq_iff_im.mp h
  · intro h
    rw [IsSelfAdjoint, eq_sum_pauliCoeff f, star_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [star_smul, star_pauliMonomial, Complex.star_def, Complex.conj_eq_iff_im.mpr (h p)]

private lemma two_inv_pow_mul_two_pow (N : ℕ) : (2⁻¹ ^ N : ℂ) * (2 ^ N : ℂ) = 1 := by
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  rw [← mul_pow, inv_mul_cancel₀ h2, one_pow]

theorem pauliCoeff_eq_trace_mul {N : ℕ} (p : PauliString N) (f : PauliAlgebra N) :
    pauliCoeff p f = (2⁻¹ ^ N : ℂ) * (pauliRep (pauliMonomial p) * pauliRep f).trace := by
  conv_rhs => rw [eq_sum_pauliCoeff f, map_sum]
  simp_rw [map_smul, Finset.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul,
    trace_pauliRep_pauliMonomial_mul]
  rw [Finset.sum_eq_single p (fun q _ hqp ↦ by simp [hqp.symm])
    (fun h ↦ absurd (Finset.mem_univ p) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  calc pauliCoeff p f = 1 * pauliCoeff p f := (one_mul _).symm
    _ = ((2⁻¹ ^ N : ℂ) * (2 ^ N : ℂ)) * pauliCoeff p f := by rw [two_inv_pow_mul_two_pow]
    _ = (2⁻¹ ^ N : ℂ) * (pauliCoeff p f * (2 ^ N : ℂ)) := by ring

/-- The degree of `f ∈ P_N` in the normal-form Pauli basis. -/
noncomputable def pauliDeg {N : ℕ} (f : PauliAlgebra N) : ℕ :=
  (Finset.univ.filter fun p : PauliString N ↦ pauliCoeff p f ≠ 0).sup pauliStringDeg

theorem pauliDeg_def {N : ℕ} (f : PauliAlgebra N) :
    pauliDeg f = (Finset.univ.filter fun p : PauliString N ↦ pauliCoeff p f ≠ 0).sup
      pauliStringDeg := (rfl)

theorem pauliDeg_le_iff {N d : ℕ} {f : PauliAlgebra N} :
    pauliDeg f ≤ d ↔ ∀ p : PauliString N, pauliCoeff p f ≠ 0 → pauliStringDeg p ≤ d := by
  rw [pauliDeg_def, Finset.sup_le_iff]
  exact ⟨fun h p hp ↦ h p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩),
    fun h p hp ↦ h p (Finset.mem_filter.mp hp).2⟩

theorem pauliDeg_le_site {N : ℕ} (f : PauliAlgebra N) : pauliDeg f ≤ N :=
  pauliDeg_le_iff.mpr fun p _ ↦ pauliStringDeg_le p

@[simp] theorem pauliDeg_zero {N : ℕ} : pauliDeg (0 : PauliAlgebra N) = 0 := by
  simp [pauliDeg_def]

theorem pauliDeg_pauliMonomial {N : ℕ} (p : PauliString N) :
    pauliDeg (pauliMonomial p) = pauliStringDeg p := by
  classical
  have hf : Finset.univ.filter (fun q : PauliString N ↦ pauliCoeff q (pauliMonomial p) ≠ 0) =
      {p} := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      pauliCoeff_pauliMonomial]
    split_ifs with h <;> simp [eq_comm, h]
  rw [pauliDeg_def, hf, Finset.sup_singleton]

@[simp] theorem pauliDeg_one {N : ℕ} : pauliDeg (1 : PauliAlgebra N) = 0 := by
  rw [← pauliMonomial_none, pauliDeg_pauliMonomial]
  simp [pauliStringDeg_def, pauliStringSupport_def]

theorem pauliDeg_add_le {N : ℕ} (f g : PauliAlgebra N) :
    pauliDeg (f + g) ≤ max (pauliDeg f) (pauliDeg g) := by
  refine pauliDeg_le_iff.mpr fun p hp ↦ ?_
  rw [map_add] at hp
  by_cases hf : pauliCoeff p f = 0
  · rw [hf, zero_add] at hp; exact (pauliDeg_le_iff.mp le_rfl p hp).trans (le_max_right _ _)
  · exact (pauliDeg_le_iff.mp le_rfl p hf).trans (le_max_left _ _)

theorem pauliDeg_sum_le {N : ℕ} {κ : Type*} (s : Finset κ) (f : κ → PauliAlgebra N) :
    pauliDeg (∑ k ∈ s, f k) ≤ s.sup fun k ↦ pauliDeg (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sup_insert]
    exact (pauliDeg_add_le _ _).trans (max_le_max_left _ ih)

theorem pauliDeg_smul_le {N : ℕ} (c : ℂ) (f : PauliAlgebra N) :
    pauliDeg (c • f) ≤ pauliDeg f :=
  pauliDeg_le_iff.mpr fun p hp ↦
    pauliDeg_le_iff.mp le_rfl p (right_ne_zero_of_mul (by simpa using hp))

@[simp] theorem pauliDeg_neg {N : ℕ} (f : PauliAlgebra N) : pauliDeg (-f) = pauliDeg f :=
  le_antisymm (pauliDeg_le_iff.mpr fun p hp ↦ pauliDeg_le_iff.mp le_rfl p (by simpa using hp))
    (pauliDeg_le_iff.mpr fun p hp ↦ pauliDeg_le_iff.mp le_rfl p (by simpa using hp))

theorem pauliDeg_sub_le {N : ℕ} (f g : PauliAlgebra N) :
    pauliDeg (f - g) ≤ max (pauliDeg f) (pauliDeg g) := by
  rw [sub_eq_add_neg]; simpa [pauliDeg_neg] using pauliDeg_add_le f (-g)

@[simp] theorem pauliDeg_star {N : ℕ} (f : PauliAlgebra N) : pauliDeg (star f) = pauliDeg f := by
  simp only [pauliDeg_def, pauliCoeff_star, star_ne_zero]

theorem pauliDeg_mul_le {N : ℕ} (f g : PauliAlgebra N) :
    pauliDeg (f * g) ≤ pauliDeg f + pauliDeg g := by
  have hfg : f * g = ∑ p : PauliString N, ∑ q : PauliString N,
      (pauliCoeff p f * pauliCoeff q g * stringProdCoeff p q) •
        pauliMonomial (stringProdMonomial p q) := by
    conv_lhs => rw [eq_sum_pauliCoeff f, eq_sum_pauliCoeff g, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, pauliMonomial_mul_pauliMonomial, smul_smul, smul_smul]
  rw [hfg]
  refine (pauliDeg_sum_le Finset.univ _).trans (Finset.sup_le fun p _ ↦
    (pauliDeg_sum_le Finset.univ _).trans (Finset.sup_le fun q _ ↦ ?_))
  by_cases hp : pauliCoeff p f = 0; · simp [hp]
  by_cases hq : pauliCoeff q g = 0; · simp [hq]
  refine (pauliDeg_smul_le _ _).trans ?_
  rw [pauliDeg_pauliMonomial]
  exact (pauliStringDeg_mulPauliString_le p q).trans
    (Nat.add_le_add (pauliDeg_le_iff.mp le_rfl p hp) (pauliDeg_le_iff.mp le_rfl q hq))

theorem eq_sum_boundedPauliString_of_pauliDeg_le {N d : ℕ} {f : PauliAlgebra N}
    (hf : pauliDeg f ≤ d) :
    f = ∑ w : BoundedPauliString N d, pauliCoeff w.1 f • pauliMonomial w.1 := by
  have h1 : (∑ w : BoundedPauliString N d, pauliCoeff w.1 f • pauliMonomial w.1) =
      ∑ p : PauliString N, if pauliStringDeg p ≤ d then
        pauliCoeff p f • pauliMonomial p else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij (fun w ↦ w.1) (fun w _ ↦ by simp [w.2])
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl
  rw [h1]; conv_lhs => rw [eq_sum_pauliCoeff f]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs with hp
  · rfl
  · have hc0 : pauliCoeff p f = 0 := by by_contra hc; exact hp (pauliDeg_le_iff.mp hf p hc)
    simp [hc0]

/-- The degree-`d` subspace `[P_N]_d` of `PauliAlgebra N`. -/
noncomputable def pauliSubspace (N d : ℕ) : Submodule ℂ (PauliAlgebra N) :=
  Submodule.span ℂ (Set.range fun w : BoundedPauliString N d ↦ pauliMonomial w.1)

theorem mem_pauliSubspace_iff_pauliDeg_le {N d : ℕ} {f : PauliAlgebra N} :
    f ∈ pauliSubspace N d ↔ pauliDeg f ≤ d := by
  constructor
  · intro hf
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ (pauliDeg_add_le x y).trans (max_le hx hy))
      (fun c x _ hx ↦ (pauliDeg_smul_le c x).trans hx) hf
    rintro _ ⟨w, rfl⟩; rw [pauliDeg_pauliMonomial]; exact w.2
  · intro hf; rw [eq_sum_boundedPauliString_of_pauliDeg_le hf]
    exact Submodule.sum_mem _ fun w _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl⟩)

/-- The maximally mixed tracial state `f ↦ 2⁻ᴺ tr(π(f))` on `PauliAlgebra N`. -/
noncomputable def pauliTraceState (N : ℕ) : PauliAlgebra N →ₗ[ℂ] ℂ where
  toFun f := (2⁻¹ ^ N : ℂ) * (pauliRep f).trace
  map_add' f g := by simp [Matrix.trace_add, mul_add]
  map_smul' c f := by simp [Matrix.trace_smul, smul_eq_mul]; ring

theorem pauliTraceState_apply {N : ℕ} (f : PauliAlgebra N) :
    pauliTraceState N f = (2⁻¹ ^ N : ℂ) * (pauliRep f).trace := (rfl)

theorem pauliTraceState_eq_pauliCoeff_none {N : ℕ} (f : PauliAlgebra N) :
    pauliTraceState N f = pauliCoeff (fun _ ↦ none) f := by
  rw [pauliCoeff_eq_trace_mul, pauliMonomial_none, map_one, one_mul, pauliTraceState_apply]

theorem pauliTraceState_pauliMonomial_mul {N : ℕ} (p q : PauliString N) :
    pauliTraceState N (star (pauliMonomial p) * pauliMonomial q) = if p = q then 1 else 0 := by
  rw [pauliTraceState_apply, star_pauliMonomial, map_mul, trace_pauliRep_pauliMonomial_mul]
  split_ifs
  · exact two_inv_pow_mul_two_pow N
  · simp

theorem isState_pauliTraceState (N : ℕ) : StarAlgebra.IsState (pauliTraceState N) := by
  rw [StarAlgebra.isState_iff]; refine ⟨?_, fun a ↦ ?_⟩
  · simp only [pauliTraceState_apply, map_one, Matrix.trace_one, Fintype.card_fun,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    exact two_inv_pow_mul_two_pow N
  · rw [pauliTraceState_apply, map_mul, map_star, Matrix.star_eq_conjTranspose]
    have hpsd := Matrix.posSemidef_conjTranspose_mul_self (pauliRep a)
    have htr : 0 ≤ ((pauliRep a)ᴴ * pauliRep a).trace := by
      simp only [Matrix.trace, Matrix.diag_apply]
      exact Finset.sum_nonneg fun σ _ ↦ hpsd.diag_nonneg
    have hpow : (0 : ℂ) ≤ (2⁻¹ ^ N : ℂ) := by positivity
    exact mul_nonneg hpow htr

end SOHSAndDegree

end Papers.arxiv_2604_01555
