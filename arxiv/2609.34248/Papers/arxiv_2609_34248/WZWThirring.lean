/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parameshwar R. Pasnoori, "RG Limit Cycles
   in BKT Flows $\equiv$ Periodic Real-Time Dynamics in the Current-Current Perturbed $SU(2)_1$
   WZW Model", arXiv:2609.34248 (v1), https://arxiv.org/abs/2609.34248. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_34248.Defs
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Algebra.Lie.Current.Sugawara
public import TauCeti.Algebra.Lie.GeneralLinear.TraceForm
public import TauCeti.Algebra.Lie.Sl2.Killing
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.LinearAlgebra.CliffordAlgebra.PBW

/-!
# Perturbed $SU(2)_1$ WZW Model, $U(1)$ Thirring Fermions, and Bethe Parameters

Formalizes Pauli / $\mathfrak{su}(2)$ algebra, chiral Dirac fermion CAR currents, affine
$SU(2)_1$ and $U(1)$ Sugawara modes, Bethe parameter relations, and the refutation of
 (`RGcycle.tex`, `arXiv:2609.34248v1`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

open scoped Matrix Kronecker ComplexConjugate TensorProduct
open LieAlgebra Filter

namespace Papers.arxiv_2609_34248

/-! ### 1. Pauli matrices, Casimir tensor, and $\mathfrak{su}(2)$ Lie algebra -/

/-- Indexed Pauli matrix $\sigma^A$ ($A = 0,1,2$ for $x,y,z$) via `TauCeti.pauli`. -/
noncomputable def pauliVec (A : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli (Pi.single A 1)
theorem pauliVec_def (A : Fin 3) : pauliVec A = TauCeti.pauli (Pi.single A 1) := (rfl)
@[simp, grind =] theorem pauliVec_zero : pauliVec 0 = pauliX := by
  rw [pauliVec_def, pauliX_def]; congr 1; ext i; fin_cases i <;> simp
@[simp, grind =] theorem pauliVec_one : pauliVec 1 = pauliY := by
  rw [pauliVec_def, pauliY_def]; congr 1; ext i; fin_cases i <;> simp
@[simp, grind =] theorem pauliVec_two : pauliVec 2 = pauliZ := by
  rw [pauliVec_def, pauliZ_def]; congr 1; ext i; fin_cases i <;> simp
theorem pauliX_eq : pauliX = !![0, 1; 1, 0] := by
  rw [pauliX_def, TauCeti.pauli_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp
theorem pauliY_eq : pauliY = !![0, -Complex.I; Complex.I, 0] := by
  rw [pauliY_def, TauCeti.pauli_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp
theorem pauliZ_eq : pauliZ = !![1, 0; 0, -1] := by
  rw [pauliZ_def, TauCeti.pauli_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp
theorem pauliPlus_eq : pauliPlus = !![0, 2; 0, 0] := by
  rw [pauliPlus_def, pauliX_eq, pauliY_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp; ring
theorem pauliMinus_eq : pauliMinus = !![0, 0; 2, 0] := by
  rw [pauliMinus_def, pauliX_eq, pauliY_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp; ring
theorem pauliVec_isHermitian (A : Fin 3) : (pauliVec A).IsHermitian := TauCeti.isHermitian_pauli _
theorem pauliPlus_conjTranspose : pauliPlusᴴ = pauliMinus := by
  rw [pauliPlus_eq, pauliMinus_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] theorem pauliVec_trace (A : Fin 3) : (pauliVec A).trace = 0 := TauCeti.trace_pauli _
theorem trace_pauliVec_mul_pauliVec (A B : Fin 3) :
    (pauliVec A * pauliVec B).trace = if A = B then 2 else 0 := by
  rw [pauliVec_def, pauliVec_def, TauCeti.trace_pauli_mul_pauli]
  fin_cases A <;> fin_cases B <;> simp [dotProduct, Fin.sum_univ_three]
theorem pauliVec_mul_self (A : Fin 3) : pauliVec A * pauliVec A = 1 := by
  rw [pauliVec_def, TauCeti.pauli_mul_self]; fin_cases A <;> simp [dotProduct, Fin.sum_univ_three]
theorem pauliX_mul_pauliY : pauliX * pauliY = Complex.I • pauliZ := by
  rw [pauliX_eq, pauliY_eq, pauliZ_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp
theorem pauliY_mul_pauliX : pauliY * pauliX = -(Complex.I • pauliZ) := by
  rw [pauliX_eq, pauliY_eq, pauliZ_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp
theorem pauliY_mul_pauliZ : pauliY * pauliZ = Complex.I • pauliX := by
  rw [pauliX_eq, pauliY_eq, pauliZ_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp
theorem pauliZ_mul_pauliY : pauliZ * pauliY = -(Complex.I • pauliX) := by
  rw [pauliX_eq, pauliY_eq, pauliZ_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp
theorem pauliZ_mul_pauliX : pauliZ * pauliX = Complex.I • pauliY := by
  rw [pauliX_eq, pauliY_eq, pauliZ_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp
theorem pauliX_mul_pauliZ : pauliX * pauliZ = -(Complex.I • pauliY) := by
  rw [pauliX_eq, pauliY_eq, pauliZ_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp
theorem pauliPlus_mul_pauliMinus : pauliPlus * pauliMinus = (2 : ℂ) • (1 + pauliZ) := by
  rw [pauliPlus_eq, pauliMinus_eq, pauliZ_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
theorem pauliMinus_mul_pauliPlus : pauliMinus * pauliPlus = (2 : ℂ) • (1 - pauliZ) := by
  rw [pauliPlus_eq, pauliMinus_eq, pauliZ_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
theorem pauliZ_mul_pauliPlus : pauliZ * pauliPlus = pauliPlus := by
  rw [pauliZ_eq, pauliPlus_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp
theorem pauliZ_mul_pauliMinus : pauliZ * pauliMinus = -pauliMinus := by
  rw [pauliZ_eq, pauliMinus_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp
/-- Totally antisymmetric Levi-Civita symbol $\varepsilon^{ABC}$ on `Fin 3`. -/
def leviCivita (A B C : Fin 3) : ℤ := match A, B, C with
  | 0, 1, 2 | 1, 2, 0 | 2, 0, 1 => 1 | 0, 2, 1 | 2, 1, 0 | 1, 0, 2 => -1 | _, _, _ => 0
theorem leviCivita_def (A B C : Fin 3) : leviCivita A B C = match A, B, C with
    | 0, 1, 2 | 1, 2, 0 | 2, 0, 1 => 1 | 0, 2, 1 | 2, 1, 0 | 1, 0, 2 => -1 | _, _, _ => 0 := (rfl)
@[simp] theorem leviCivita_012 : leviCivita 0 1 2 = 1 := (rfl)
theorem leviCivita_antisymm_bc (A B C : Fin 3) : leviCivita A C B = -leviCivita A B C := by
  fin_cases A <;> fin_cases B <;> fin_cases C <;> decide
/-- Pauli commutator $[\sigma^A, \sigma^B] = 2i \sum_C \varepsilon^{ABC} \sigma^C$. -/
theorem pauli_comm_cyclic (A B : Fin 3) : pauliVec A * pauliVec B - pauliVec B * pauliVec A =
    (2 * Complex.I) • ∑ C : Fin 3, (leviCivita A B C : ℂ) • pauliVec C := by
  ext i j; fin_cases A <;> fin_cases B <;> fin_cases i <;> fin_cases j <;>
    simp [pauliVec_def, TauCeti.pauli_apply, Fin.sum_univ_three, leviCivita_def] <;> ring_nf
  all_goals simp [Complex.I_sq]
/-- Casimir identity $\sigma^x\otimes\sigma^x + \sigma^y\otimes\sigma^y =
\frac{1}{2}(\sigma^+\otimes\sigma^- + \sigma^-\otimes\sigma^+)$. -/
theorem pauliX_kron_add_pauliY_kron : pauliX ⊗ₖ pauliX + pauliY ⊗ₖ pauliY =
    (1 / 2 : ℂ) • (pauliPlus ⊗ₖ pauliMinus + pauliMinus ⊗ₖ pauliPlus) := by
  ext ⟨a, c⟩ ⟨b, d⟩; simp [pauliPlus_def, pauliMinus_def]
  linear_combination (pauliY a b * pauliY c d) * Complex.I_sq
/-- Raising/lowering decomposition of `anisoMatrix`. -/
theorem anisoMatrix_eq_pm (gPar gPerp : ℂ) : anisoMatrix gPar gPerp = (gPerp / 2) •
    (pauliPlus ⊗ₖ pauliMinus + pauliMinus ⊗ₖ pauliPlus) + gPar • (pauliZ ⊗ₖ pauliZ) := by
  rw [anisoMatrix_def, pauliX_kron_add_pauliY_kron, smul_smul]; congr 2; ring
/-- Raising/lowering decomposition of `anisoTensor`. -/
theorem anisoTensor_eq_pm (gPar gPerp : ℂ) (a b c d : Fin 2) : anisoTensor gPar gPerp a b c d =
    (gPerp / 2) * (pauliPlus a b * pauliMinus c d + pauliMinus a b * pauliPlus c d) +
      gPar * (pauliZ a b * pauliZ c d) := by
  rw [← anisoMatrix_apply, anisoMatrix_eq_pm]; simp [smul_eq_mul]; ring
/-- Standard $\mathfrak{su}(2)$ spin-$1/2$ generators $T^A = \frac{1}{2}\sigma^A$. -/
noncomputable def su2Gen (A : Fin 3) : SpecialLinear.sl (Fin 2) ℂ :=
  ⟨(1 / 2 : ℂ) • pauliVec A, by simp⟩
theorem su2Gen_val (A : Fin 3) : (su2Gen A).val = (1 / 2 : ℂ) • pauliVec A := (rfl)
private theorem half_pauli_comm (A B : Fin 3) : ((1 / 2 : ℂ) • pauliVec A) * ((1 / 2 : ℂ) •
    pauliVec B) - ((1 / 2 : ℂ) • pauliVec B) * ((1 / 2 : ℂ) • pauliVec A) = Complex.I •
    ∑ C : Fin 3, (leviCivita A B C : ℂ) • ((1 / 2 : ℂ) • pauliVec C) := by
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← smul_sub, pauli_comm_cyclic,
    Finset.smul_sum]; refine Finset.sum_congr rfl fun C _ ↦ ?_; congr 1; ring
/-- Exact $\mathfrak{su}(2)$ Lie bracket $[T^A, T^B] = i \sum_C \varepsilon^{ABC} T^C$. -/
theorem su2Gen_bracket (A B : Fin 3) :
    ⁅su2Gen A, su2Gen B⁆ = Complex.I • ∑ C : Fin 3, (leviCivita A B C : ℂ) • su2Gen C :=
  Subtype.ext <| by rw [SpecialLinear.sl_bracket]; simpa [su2Gen_val] using half_pauli_comm A B
/-- Killing form on $\mathfrak{su}(2)$ generators: $\kappa(T^A, T^B) = 2 \delta^{AB}$. -/
theorem killingForm_su2Gen (A B : Fin 3) : killingForm ℂ (SpecialLinear.sl (Fin 2) ℂ)
    (su2Gen A) (su2Gen B) = if A = B then 2 else 0 := by
  rw [TauCeti.killingForm_slFinTwo_apply, su2Gen_val, su2Gen_val]
  simp [trace_pauliVec_mul_pauliVec]; split_ifs <;> norm_num
private theorem su2Gen_linearIndependent : LinearIndependent ℂ su2Gen := by
  rw [Fintype.linearIndependent_iff]; intro c hc A
  simpa [killingForm_su2Gen] using congrArg (killingForm ℂ _ (su2Gen A)) hc
/-- Orthonormal-up-to-2 $\mathfrak{su}(2)$ basis of $\mathfrak{sl}_2(\mathbb{C})$. -/
noncomputable def su2Basis : Module.Basis (Fin 3) ℂ (SpecialLinear.sl (Fin 2) ℂ) :=
  Module.Basis.mk su2Gen_linearIndependent
    (su2Gen_linearIndependent.span_eq_top_of_card_eq_finrank (by simp [TauCeti.finrank_sl])).ge
@[simp] theorem su2Basis_apply (A : Fin 3) : su2Basis A = su2Gen A := Module.Basis.mk_apply _ _ A
/-- Killing-dual basis of `(T^x, T^y, T^z)` is `(T^x / 2, T^y / 2, T^z / 2)`. -/
theorem killingDualBasis_su2Basis (A : Fin 3) :
    TauCeti.killingDualBasis su2Basis A = (1 / 2 : ℂ) • su2Gen A :=
  smul_right_injective (M := _) (two_ne_zero' ℂ) <| by
    simpa [killingForm_su2Gen, smul_smul] using LinearMap.BilinForm.sum_apply_smul_dualBasis
      (LieAlgebra.IsKilling.killingForm_nondegenerate ℂ _) su2Basis (su2Gen A)

/-! ### 2. Chiral Dirac fermion CAR algebra, currents, $H_{\mathrm{cc}}$, and Erratum 1 -/

/-- Chiral Dirac fermion CAR algebra for $M$ spatial modes, `Bool` chirality, `Fin 2` isospin. -/
abbrev ChiralFermionCAR (M : ℕ) : Type :=
  CliffordAlgebra (TauCeti.traceQuadraticForm ℂ (Bool × Bool × Fin 2 × Fin M))

/-- Chiral fermion annihilation operator $\psi_{r,a,x}$. -/
noncomputable def fermionAnn (M : ℕ) (r : Bool) (a : Fin 2) (x : Fin M) : ChiralFermionCAR M :=
  (Real.sqrt 2 : ℂ)⁻¹ • TauCeti.carGenerator (R := ℂ) (false, r, a, x) (true, r, a, x)
theorem fermionAnn_def (M : ℕ) (r : Bool) (a : Fin 2) (x : Fin M) : fermionAnn M r a x =
    (Real.sqrt 2 : ℂ)⁻¹ • TauCeti.carGenerator (R := ℂ) (false, r, a, x) (true, r, a, x) := (rfl)
/-- Chiral fermion creation operator $\psi^\dagger_{r,a,x}$. -/
noncomputable def fermionCre (M : ℕ) (r : Bool) (a : Fin 2) (x : Fin M) : ChiralFermionCAR M :=
  (Real.sqrt 2 : ℂ)⁻¹ • TauCeti.carGenerator (R := ℂ) (true, r, a, x) (false, r, a, x)
theorem fermionCre_def (M : ℕ) (r : Bool) (a : Fin 2) (x : Fin M) : fermionCre M r a x =
    (Real.sqrt 2 : ℂ)⁻¹ • TauCeti.carGenerator (R := ℂ) (true, r, a, x) (false, r, a, x) := (rfl)
private theorem scaled_car_anticomm {M : ℕ} (a₁ a₂ b₁ b₂ : Bool × Bool × Fin 2 × Fin M) :
    let s : ℂ := (Real.sqrt 2 : ℂ)⁻¹; (s • TauCeti.carGenerator (R := ℂ) a₁ a₂ :
      ChiralFermionCAR M) * (s • TauCeti.carGenerator (R := ℂ) b₁ b₂) + (s •
      TauCeti.carGenerator (R := ℂ) b₁ b₂) * (s • TauCeti.carGenerator (R := ℂ) a₁ a₂) =
      if a₂ = b₁ ∧ b₂ = a₁ then 1 else 0 := by
  intro s; simp only [s, smul_mul_assoc, mul_smul_comm, smul_smul, ← smul_add,
    TauCeti.carGenerator_mul_add_swap, ← mul_inv, show (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 by
      exact_mod_cast Real.mul_self_sqrt two_pos.le]
  split_ifs <;> simp [Algebra.smul_def, ← map_mul]
/-- Canonical anticommutation relation $\{\psi_{r,a,x}, \psi_{s,b,y}\} = 0$. -/
theorem fermionAnn_mul_add_swap (M : ℕ) (r s : Bool) (a b : Fin 2) (x y : Fin M) :
    fermionAnn M r a x * fermionAnn M s b y + fermionAnn M s b y * fermionAnn M r a x = 0 := by
  rw [fermionAnn_def, fermionAnn_def, scaled_car_anticomm]; simp
/-- Canonical anticommutation relation $\{\psi^\dagger_{r,a,x}, \psi^\dagger_{s,b,y}\} = 0$. -/
theorem fermionCre_mul_add_swap (M : ℕ) (r s : Bool) (a b : Fin 2) (x y : Fin M) :
    fermionCre M r a x * fermionCre M s b y + fermionCre M s b y * fermionCre M r a x = 0 := by
  rw [fermionCre_def, fermionCre_def, scaled_car_anticomm]; simp
/-- Canonical anticommutation $\{\psi_{r,a,x}, \psi^\dagger_{s,b,y}\} = \delta_{rsabxy}$. -/
theorem fermionAnn_mul_fermionCre_add_swap (M : ℕ) (r s : Bool) (a b : Fin 2) (x y : Fin M) :
    fermionAnn M r a x * fermionCre M s b y + fermionCre M s b y * fermionAnn M r a x =
      if r = s ∧ a = b ∧ x = y then 1 else 0 := by
  rw [fermionAnn_def, fermionCre_def, scaled_car_anticomm]; split_ifs <;> simp_all
/-- Canonical anticommutation $\{\psi^\dagger_{r,a,x}, \psi_{s,b,y}\} = \delta_{rsabxy}$. -/
theorem fermionCre_mul_fermionAnn_add_swap (M : ℕ) (r s : Bool) (a b : Fin 2) (x y : Fin M) :
    fermionCre M r a x * fermionAnn M s b y + fermionAnn M s b y * fermionCre M r a x =
      if r = s ∧ a = b ∧ x = y then 1 else 0 := by
  rw [add_comm, fermionAnn_mul_fermionCre_add_swap]; exact if_congr (by tauto) rfl rfl
@[simp] theorem fermionAnn_mul_self (M : ℕ) (r : Bool) (a : Fin 2) (x : Fin M) :
    fermionAnn M r a x * fermionAnn M r a x = 0 := by
  rw [fermionAnn_def, smul_mul_assoc, mul_smul_comm, TauCeti.carGenerator_mul_self]; simp
@[simp] theorem fermionCre_mul_self (M : ℕ) (r : Bool) (a : Fin 2) (x : Fin M) :
    fermionCre M r a x * fermionCre M r a x = 0 := by
  rw [fermionCre_def, smul_mul_assoc, mul_smul_comm, TauCeti.carGenerator_mul_self]; simp
theorem fermionAnn_mul_fermionCre_of_ne {M : ℕ} {r s : Bool} {a b : Fin 2} {x y : Fin M}
    (h : (r, a, x) ≠ (s, b, y)) :
    fermionAnn M r a x * fermionCre M s b y = -(fermionCre M s b y * fermionAnn M r a x) := by
  rw [eq_neg_iff_add_eq_zero, fermionAnn_mul_fermionCre_add_swap, ite_eq_right_iff]
  exact fun ⟨h1, h2, h3⟩ ↦ False.elim (h (Prod.ext h1 (Prod.ext h2 h3)))
/-- Right- and left-moving fermion operators anticommute. -/
theorem fermionAnn_right_mul_fermionCre_left (M : ℕ) (b c : Fin 2) (x y : Fin M) :
    fermionAnn M true b x * fermionCre M false c y = -(fermionCre M false c y *
      fermionAnn M true b x) := fermionAnn_mul_fermionCre_of_ne (by simp)
private theorem fermionAnn_mul_comm_swap (M : ℕ) (r s : Bool) (a b : Fin 2) (x y : Fin M) :
    fermionAnn M r a x * fermionAnn M s b y = -(fermionAnn M s b y * fermionAnn M r a x) :=
  eq_neg_iff_add_eq_zero.mpr (fermionAnn_mul_add_swap M r s a b x y)
private theorem fermionCre_mul_comm_swap (M : ℕ) (r s : Bool) (a b : Fin 2) (x y : Fin M) :
    fermionCre M r a x * fermionCre M s b y = -(fermionCre M s b y * fermionCre M r a x) :=
  eq_neg_iff_add_eq_zero.mpr (fermionCre_mul_add_swap M r s a b x y)
/-- Matrix-bilinear fermion density $\sum_{a,b} P_{ab} \psi^\dagger_{r,a,x}\psi_{r,b,x}$. -/
noncomputable def fermionBilinear (M : ℕ) (r : Bool) (x : Fin M) (P : Matrix (Fin 2) (Fin 2) ℂ) :
    ChiralFermionCAR M := ∑ a, ∑ b, P a b • (fermionCre M r a x * fermionAnn M r b x)
theorem fermionBilinear_def (M : ℕ) (r : Bool) (x : Fin M) (P : Matrix (Fin 2) (Fin 2) ℂ) :
    fermionBilinear M r x P = ∑ a, ∑ b, P a b • (fermionCre M r a x * fermionAnn M r b x) := (rfl)
private theorem fermionBilinear_smul {M : ℕ} {r : Bool} {x : Fin M} (c : ℂ)
    (P : Matrix (Fin 2) (Fin 2) ℂ) :
    fermionBilinear M r x (c • P) = c • fermionBilinear M r x P := by
  simp only [fermionBilinear_def, Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
private theorem fermionBilinear_sum {ι : Type*} (s : Finset ι) {M : ℕ} {r : Bool} {x : Fin M}
    (f : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    fermionBilinear M r x (∑ i ∈ s, f i) = ∑ i ∈ s, fermionBilinear M r x (f i) := by
  simp only [fermionBilinear_def, Matrix.sum_apply, Finset.sum_smul]
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
/-- Chiral charge current $\rho_r(x) = \sum_a \psi^\dagger_{r,a,x} \psi_{r,a,x}$. -/
noncomputable def fermionCharge (M : ℕ) (r : Bool) (x : Fin M) : ChiralFermionCAR M :=
  ∑ a : Fin 2, fermionCre M r a x * fermionAnn M r a x
theorem fermionCharge_def (M : ℕ) (r : Bool) (x : Fin M) :
    fermionCharge M r x = ∑ a : Fin 2, fermionCre M r a x * fermionAnn M r a x := (rfl)
theorem fermionCharge_eq_fermionBilinear (M : ℕ) (r : Bool) (x : Fin M) : fermionCharge M r x =
    fermionBilinear M r x 1 := by simp [fermionCharge_def, fermionBilinear_def, Fin.sum_univ_two]
/-- Chiral $\mathfrak{su}(2)$ spin current $J^A_r(x)$. -/
noncomputable def fermionSpinCurrent (M : ℕ) (r : Bool) (A : Fin 3) (x : Fin M) :
    ChiralFermionCAR M := (1 / 2 : ℂ) • ∑ a : Fin 2, ∑ b : Fin 2,
  pauliVec A a b • (fermionCre M r a x * fermionAnn M r b x)
theorem fermionSpinCurrent_def (M : ℕ) (r : Bool) (A : Fin 3) (x : Fin M) :
    fermionSpinCurrent M r A x = (1 / 2 : ℂ) • ∑ a : Fin 2, ∑ b : Fin 2,
      pauliVec A a b • (fermionCre M r a x * fermionAnn M r b x) := (rfl)
theorem fermionSpinCurrent_eq_fermionBilinear (M : ℕ) (r : Bool) (A : Fin 3) (x : Fin M) :
    fermionSpinCurrent M r A x = fermionBilinear M r x ((1 / 2 : ℂ) • pauliVec A) := by
  rw [fermionSpinCurrent_def, fermionBilinear_smul, fermionBilinear_def]
/-- Chiral raising spin current $J^+_r(x) = J^x_r(x) + i J^y_r(x)$. -/
noncomputable def fermionSpinPlus (M : ℕ) (r : Bool) (x : Fin M) : ChiralFermionCAR M :=
  fermionSpinCurrent M r 0 x + Complex.I • fermionSpinCurrent M r 1 x
/-- Chiral lowering spin current $J^-_r(x) = J^x_r(x) - i J^y_r(x)$. -/
noncomputable def fermionSpinMinus (M : ℕ) (r : Bool) (x : Fin M) : ChiralFermionCAR M :=
  fermionSpinCurrent M r 0 x - Complex.I • fermionSpinCurrent M r 1 x
theorem fermionSpinPlus_def (M : ℕ) (r : Bool) (x : Fin M) : fermionSpinPlus M r x =
    fermionSpinCurrent M r 0 x + Complex.I • fermionSpinCurrent M r 1 x := (rfl)
theorem fermionSpinMinus_def (M : ℕ) (r : Bool) (x : Fin M) : fermionSpinMinus M r x =
    fermionSpinCurrent M r 0 x - Complex.I • fermionSpinCurrent M r 1 x := (rfl)
private theorem fermionSpin_pm_aux {M : ℕ} (r : Bool) (x : Fin M) (s : ℂ) :
    fermionSpinCurrent M r 0 x + s • fermionSpinCurrent M r 1 x =
      ((1 / 2 : ℂ) * (1 - s * Complex.I)) • (fermionCre M r 0 x * fermionAnn M r 1 x) +
        ((1 / 2 : ℂ) * (1 + s * Complex.I)) • (fermionCre M r 1 x * fermionAnn M r 0 x) := by
  simp [fermionSpinCurrent_def, pauliX_eq, pauliY_eq, Fin.sum_univ_two]; module
theorem fermionSpinPlus_eq (M : ℕ) (r : Bool) (x : Fin M) :
    fermionSpinPlus M r x = fermionCre M r 0 x * fermionAnn M r 1 x := by
  rw [fermionSpinPlus_def, fermionSpin_pm_aux]; simp [Complex.I_mul_I]; norm_num
theorem fermionSpinMinus_eq (M : ℕ) (r : Bool) (x : Fin M) :
    fermionSpinMinus M r x = fermionCre M r 1 x * fermionAnn M r 0 x := by
  rw [fermionSpinMinus_def, sub_eq_add_neg, ← neg_smul, fermionSpin_pm_aux]
  simp [Complex.I_mul_I]; norm_num
private theorem fermionCre_ann_comm (M : ℕ) (r s : Bool) (x y : Fin M) (a b c d : Fin 2) :
    (fermionCre M r a x * fermionAnn M r b x) * (fermionCre M s c y * fermionAnn M s d y) -
        (fermionCre M s c y * fermionAnn M s d y) * (fermionCre M r a x * fermionAnn M r b x) =
      (if r = s ∧ b = c ∧ x = y then (1 : ℂ) else 0) • (fermionCre M r a x * fermionAnn M s d y) -
        (if r = s ∧ a = d ∧ x = y then (1 : ℂ) else 0) •
          (fermionCre M s c y * fermionAnn M r b x) := by
  conv_lhs => rw [mul_assoc, ← mul_assoc (fermionAnn M r b x),
    eq_sub_iff_add_eq.mpr (fermionAnn_mul_fermionCre_add_swap M r s b c x y), sub_mul, mul_sub,
    mul_assoc (fermionCre M s c y), fermionAnn_mul_comm_swap, mul_neg, mul_neg,
    ← mul_assoc (fermionCre M r a x) (fermionCre M s c y), fermionCre_mul_comm_swap, neg_mul,
    neg_neg, mul_assoc (fermionCre M s c y),
    ← mul_assoc (fermionCre M r a x) (fermionAnn M s d y),
    eq_sub_iff_add_eq.mpr (fermionCre_mul_fermionAnn_add_swap M r s a d x y), sub_mul, mul_sub]
  simp only [mul_assoc, mul_ite, ite_mul, one_mul, mul_zero, zero_mul, ite_smul, one_smul,
    zero_smul]; abel
private theorem sum2_mul_sum2 {R : Type*} [NonUnitalNonAssocRing R] (f g : Fin 2 → Fin 2 → R) :
    (∑ a, ∑ b, f a b) * (∑ c, ∑ d, g c d) = ∑ a, ∑ b, ∑ c, ∑ d, f a b * g c d := by
  rw [Finset.sum_mul]; simp_rw [Finset.sum_mul]; simp only [Finset.mul_sum]
private theorem sum2_mul_sum2_swap {R : Type*} [NonUnitalNonAssocRing R]
    (f g : Fin 2 → Fin 2 → R) :
    (∑ c, ∑ d, g c d) * (∑ a, ∑ b, f a b) = ∑ a, ∑ b, ∑ c, ∑ d, g c d * f a b := by
  rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; simp only [Finset.sum_mul]
private theorem fermionBilinear_comm_of_ne {M : ℕ} {r s : Bool} {x y : Fin M}
    (h : (r, x) ≠ (s, y)) (P Q : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (fermionBilinear M r x P) (fermionBilinear M s y Q) := by
  rw [Commute, SemiconjBy]; simp_rw [fermionBilinear_def]; rw [sum2_mul_sum2, sum2_mul_sum2_swap]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  have hne : ∀ {k₁ k₂ : Fin 2}, ¬(r = s ∧ k₁ = k₂ ∧ x = y) := fun t ↦ h (Prod.ext t.1 t.2.2)
  have hc := sub_eq_zero.mp <| by simpa [hne] using fermionCre_ann_comm M r s x y a b c d
  simp only [smul_mul_assoc, mul_smul_comm, smul_comm (P a b) (Q c d), hc]
private theorem fermionBilinear_comm_same (M : ℕ) (r : Bool) (x : Fin M)
    (P Q : Matrix (Fin 2) (Fin 2) ℂ) :
    fermionBilinear M r x P * fermionBilinear M r x Q -
        fermionBilinear M r x Q * fermionBilinear M r x P =
      fermionBilinear M r x (P * Q - Q * P) := by
  simp_rw [fermionBilinear_def]; rw [sum2_mul_sum2, sum2_mul_sum2_swap]
  simp only [← Finset.sum_sub_distrib, smul_mul_assoc, mul_smul_comm, smul_smul]
  trans ∑ a, ∑ b, ∑ c, ∑ d,
      ((if b = c then (P a b * Q c d) • (fermionCre M r a x * fermionAnn M r d x) else 0) -
        (if a = d then (P a b * Q c d) • (fermionCre M r c x * fermionAnn M r b x) else 0))
  · iterate 4 (refine Finset.sum_congr rfl fun _ _ ↦ ?_)
    rw [mul_comm (Q _ _) (P _ _), ← smul_sub, fermionCre_ann_comm]
    simp only [true_and, and_true, ite_smul, one_smul, zero_smul, smul_sub, smul_ite, smul_zero]
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Matrix.sub_apply, sub_smul, Matrix.mul_apply, Finset.sum_smul]; congr 1
  · exact Finset.sum_congr rfl fun a _ ↦
      (Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm.trans <| by simp).trans Finset.sum_comm
  · exact Finset.sum_comm.trans <| (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans <|
      by simp_rw [mul_comm (Q _ _)]).trans Finset.sum_comm
/-- Equal-time on-site $\mathfrak{su}(2)$ spin current commutator. -/
theorem fermionSpinCurrent_comm_same (M : ℕ) (r : Bool) (A B : Fin 3) (x : Fin M) :
    fermionSpinCurrent M r A x * fermionSpinCurrent M r B x -
        fermionSpinCurrent M r B x * fermionSpinCurrent M r A x =
      Complex.I • ∑ C : Fin 3, (leviCivita A B C : ℂ) • fermionSpinCurrent M r C x := by
  simp_rw [fermionSpinCurrent_eq_fermionBilinear]; rw [fermionBilinear_comm_same, half_pauli_comm,
    fermionBilinear_smul, fermionBilinear_sum]; simp_rw [fermionBilinear_smul]
/-- Right- and left-moving spin currents commute at all sites (including $x = y$). -/
theorem fermionSpinCurrent_right_left_comm (M : ℕ) (A B : Fin 3) (x y : Fin M) :
    Commute (fermionSpinCurrent M true A x) (fermionSpinCurrent M false B y) := by
  simp only [fermionSpinCurrent_eq_fermionBilinear]
  exact fermionBilinear_comm_of_ne (by simp) _ _
/-- Right- and left-moving charge currents commute at all sites (including $x = y$). -/
theorem fermionCharge_right_left_comm (M : ℕ) (x y : Fin M) :
    Commute (fermionCharge M true x) (fermionCharge M false y) := by
  simp only [fermionCharge_eq_fermionBilinear]; exact fermionBilinear_comm_of_ne (by simp) _ _
/-- Charge-spin separation: chiral charge and spin currents commute. -/
theorem fermionCharge_comm_fermionSpinCurrent (M : ℕ) (r s : Bool) (A : Fin 3) (x y : Fin M) :
    Commute (fermionCharge M r x) (fermionSpinCurrent M s A y) := by
  simp only [fermionCharge_eq_fermionBilinear, fermionSpinCurrent_eq_fermionBilinear]
  by_cases h : (r, x) = (s, y)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h; rw [Commute, SemiconjBy, ← sub_eq_zero,
      fermionBilinear_comm_same]; simp [fermionBilinear_def]
  · exact fermionBilinear_comm_of_ne h _ _
/-- Current-current density $-8[g_\perp(J^x_R J^x_L + J^y_R J^y_L) + g_\parallel J^z_R J^z_L]$. -/
noncomputable def ccDensity (M : ℕ) (gPar gPerp : ℂ) (x : Fin M) : ChiralFermionCAR M :=
  (-8 : ℂ) • (gPerp • (fermionSpinCurrent M true 0 x * fermionSpinCurrent M false 0 x +
      fermionSpinCurrent M true 1 x * fermionSpinCurrent M false 1 x) +
    gPar • (fermionSpinCurrent M true 2 x * fermionSpinCurrent M false 2 x))
theorem ccDensity_def (M : ℕ) (gPar gPerp : ℂ) (x : Fin M) : ccDensity M gPar gPerp x =
    (-8 : ℂ) • (gPerp • (fermionSpinCurrent M true 0 x * fermionSpinCurrent M false 0 x +
        fermionSpinCurrent M true 1 x * fermionSpinCurrent M false 1 x) +
      gPar • (fermionSpinCurrent M true 2 x * fermionSpinCurrent M false 2 x)) := (rfl)
/-- Raising/lowering form $-4 g_\perp (J^+_R J^-_L + J^-_R J^+_L) - 8 g_\parallel J^z_R J^z_L$. -/
noncomputable def ccDensityPM (M : ℕ) (gPar gPerp : ℂ) (x : Fin M) : ChiralFermionCAR M :=
  (-4 * gPerp) • (fermionSpinPlus M true x * fermionSpinMinus M false x +
      fermionSpinMinus M true x * fermionSpinPlus M false x) -
    (8 * gPar) • (fermionSpinCurrent M true 2 x * fermionSpinCurrent M false 2 x)
theorem ccDensityPM_def (M : ℕ) (gPar gPerp : ℂ) (x : Fin M) : ccDensityPM M gPar gPerp x =
    (-4 * gPerp) • (fermionSpinPlus M true x * fermionSpinMinus M false x +
        fermionSpinMinus M true x * fermionSpinPlus M false x) -
      (8 * gPar) • (fermionSpinCurrent M true 2 x * fermionSpinCurrent M false 2 x) := (rfl)
/-- Four-fermion Thirring density $2 \sum \mathcal{A}_{ab,cd}\psi^\dagger_{R,a}\cdots$. -/
noncomputable def thirringDensity (M : ℕ) (gPar gPerp : ℂ) (x : Fin M) : ChiralFermionCAR M :=
  (2 : ℂ) • ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
    anisoTensor gPar gPerp a b c d • (fermionCre M true a x * fermionCre M false c x *
      fermionAnn M true b x * fermionAnn M false d x)
theorem thirringDensity_def (M : ℕ) (gPar gPerp : ℂ) (x : Fin M) :
    thirringDensity M gPar gPerp x = (2 : ℂ) • ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
      anisoTensor gPar gPerp a b c d • (fermionCre M true a x * fermionCre M false c x *
        fermionAnn M true b x * fermionAnn M false d x) := (rfl)
/-- Exact identity $J^+_R J^-_L + J^-_R J^+_L = 2(J^x_R J^x_L + J^y_R J^y_L)$. -/
theorem fermionSpinPlus_mul_minus_add_swap (M : ℕ) (x : Fin M) : fermionSpinPlus M true x *
    fermionSpinMinus M false x + fermionSpinMinus M true x * fermionSpinPlus M false x =
    (2 : ℂ) • (fermionSpinCurrent M true 0 x * fermionSpinCurrent M false 0 x +
      fermionSpinCurrent M true 1 x * fermionSpinCurrent M false 1 x) := by
  simp only [fermionSpinPlus_def, fermionSpinMinus_def, add_mul, sub_mul, mul_add, mul_sub,
    smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, Complex.I_mul_I]; module
/-- Equivalence between spin-current and raising/lowering perturbation densities. -/
theorem ccDensity_eq_pm (M : ℕ) (gPar gPerp : ℂ) (x : Fin M) :
    ccDensity M gPar gPerp x = ccDensityPM M gPar gPerp x := by
  rw [ccDensity_def, ccDensityPM_def, fermionSpinPlus_mul_minus_add_swap]; module
private theorem fermionSpinCurrent_mul_left_right (M : ℕ) (A : Fin 3) (x : Fin M) :
    fermionSpinCurrent M true A x * fermionSpinCurrent M false A x = (-(1 / 4 : ℂ)) •
      ∑ a, ∑ b, ∑ c, ∑ d, (pauliVec A a b * pauliVec A c d) • (fermionCre M true a x *
        fermionCre M false c x * fermionAnn M true b x * fermionAnn M false d x) := by
  rw [fermionSpinCurrent_def, fermionSpinCurrent_def, smul_mul_assoc, mul_smul_comm, smul_smul,
    sum2_mul_sum2, show (1 / 2 : ℂ) * (1 / 2 : ℂ) = -(-(1 / 4 : ℂ)) by norm_num, neg_smul,
    ← smul_neg]; congr 1
  iterate 4 (rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_)
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← smul_neg, mul_assoc,
    ← mul_assoc (fermionAnn M true _ x), fermionAnn_right_mul_fermionCre_left, neg_mul, mul_neg,
    neg_neg, ← mul_assoc (fermionCre M true _ x), ← mul_assoc (fermionCre M true _ x)]
/-- Equivalence between current-current and four-fermion Thirring densities. -/
theorem ccDensity_eq_thirring (M : ℕ) (gPar gPerp : ℂ) (x : Fin M) :
    ccDensity M gPar gPerp x = thirringDensity M gPar gPerp x := by
  rw [ccDensity_def, thirringDensity_def]; simp_rw [fermionSpinCurrent_mul_left_right]
  simp only [smul_add, smul_smul, Finset.smul_sum, pauliVec_zero, pauliVec_one, pauliVec_two,
    ← Finset.sum_add_distrib]; iterate 4 (refine Finset.sum_congr rfl fun _ _ ↦ ?_)
  rw [anisoTensor_def, ← add_smul, ← add_smul]; congr 1; ring
private theorem totalSpin_comm_lr (M : ℕ) (A B : Fin 3) (x : Fin M) :
    (fermionSpinCurrent M true A x + fermionSpinCurrent M false A x) *
        (fermionSpinCurrent M true B x * fermionSpinCurrent M false B x) -
      (fermionSpinCurrent M true B x * fermionSpinCurrent M false B x) *
        (fermionSpinCurrent M true A x + fermionSpinCurrent M false A x) =
      Complex.I • ∑ C : Fin 3, (leviCivita A B C : ℂ) •
        (fermionSpinCurrent M true C x * fermionSpinCurrent M false B x +
          fermionSpinCurrent M true B x * fermionSpinCurrent M false C x) := by
  rw [(show ∀ a b c d : ChiralFermionCAR M, a * d = d * a → b * c = c * b → (a + b) * (c * d) -
      (c * d) * (a + b) = (a * c - c * a) * d + c * (b * d - d * b) from fun a b c d hd hc ↦ by
        rw [add_mul, mul_add, ← mul_assoc b, hc, mul_assoc c d a, ← hd]; noncomm_ring) _ _ _ _
    (fermionSpinCurrent_right_left_comm M A B x x).eq
    (fermionSpinCurrent_right_left_comm M B A x x).symm.eq]
  simp only [fermionSpinCurrent_comm_same, smul_mul_assoc, mul_smul_comm, Finset.sum_mul,
    Finset.mul_sum, ← smul_add, ← Finset.sum_add_distrib]
/-- Isotropic $SU(2)$ invariance: $J^A_R + J^A_L$ commutes with $\sum_B J^B_R J^B_L$. -/
theorem isotropic_su2_invariance (M : ℕ) (A : Fin 3) (x : Fin M) :
    Commute (fermionSpinCurrent M true A x + fermionSpinCurrent M false A x)
      (∑ B : Fin 3, fermionSpinCurrent M true B x * fermionSpinCurrent M false B x) := by
  rw [Commute, SemiconjBy, ← sub_eq_zero, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]; simp_rw [totalSpin_comm_lr, ← Finset.smul_sum]
  rw [smul_eq_zero]; right; simp only [smul_add, Finset.sum_add_distrib]
  conv_lhs => arg 1; rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun B _ ↦ Finset.sum_eq_zero fun C _ ↦ by
    rw [leviCivita_antisymm_bc A C B]; simp
/-- At $g_\parallel = g_\perp = g$, $J^A_R(x) + J^A_L(x)$ commutes with `ccDensity`. -/
theorem isotropic_su2_invariance_ccDensity (M : ℕ) (g : ℂ) (A : Fin 3) (x : Fin M) :
    Commute (fermionSpinCurrent M true A x + fermionSpinCurrent M false A x)
      (ccDensity M g g x) := by
  rw [show ccDensity M g g x = (-8 * g) • ∑ B : Fin 3, fermionSpinCurrent M true B x *
    fermionSpinCurrent M false B x by rw [ccDensity_def, Fin.sum_univ_three]; module]
  exact (isotropic_su2_invariance M A x).smul_right (-8 * g)
/-- $U(1)$ isospin $z$-rotation invariance: $J^z_R(x) + J^z_L(x)$ commutes with `ccDensity`. -/
theorem u1_z_invariance_ccDensity (M : ℕ) (gPar gPerp : ℂ) (x : Fin M) :
    Commute (fermionSpinCurrent M true 2 x + fermionSpinCurrent M false 2 x)
      (ccDensity M gPar gPerp x) := by
  rw [Commute, SemiconjBy, ← sub_eq_zero, ccDensity_def, mul_smul_comm, smul_mul_assoc,
    ← smul_sub, mul_add, add_mul _ _ (_ + _), add_sub_add_comm, mul_smul_comm, smul_mul_assoc,
    ← smul_sub, mul_smul_comm, smul_mul_assoc, ← smul_sub, mul_add, add_mul _ _ (_ + _),
    add_sub_add_comm, totalSpin_comm_lr, totalSpin_comm_lr, totalSpin_comm_lr]
  simp [Fin.sum_univ_three, leviCivita_def, smul_add]
/-- Introductory interaction density
$4 g_\perp (J^+_R J^-_L + J^-_R J^+_L) - 4 g_\parallel J^z_R J^z_L$. -/
noncomputable def eq1Density (M : ℕ) (gPar gPerp : ℂ) (x : Fin M) : ChiralFermionCAR M :=
  (4 * gPerp) • (fermionSpinPlus M true x * fermionSpinMinus M false x +
      fermionSpinMinus M true x * fermionSpinPlus M false x) -
    (4 * gPar) • (fermionSpinCurrent M true 2 x * fermionSpinCurrent M false 2 x)
theorem eq1Density_def (M : ℕ) (gPar gPerp : ℂ) (x : Fin M) : eq1Density M gPar gPerp x =
    (4 * gPerp) • (fermionSpinPlus M true x * fermionSpinMinus M false x +
        fermionSpinMinus M true x * fermionSpinPlus M false x) -
      (4 * gPar) • (fermionSpinCurrent M true 2 x * fermionSpinCurrent M false 2 x) := (rfl)
private noncomputable def upUpState {M : ℕ} (x : Fin M) : ChiralFermionCAR M :=
  fermionCre M true 0 x * fermionAnn M true 1 x * fermionCre M false 0 x * fermionAnn M false 1 x
private theorem upUpState_ne_zero {M : ℕ} (x : Fin M) : upUpState x ≠ 0 := by
  let p : Fin 4 → (Bool × Bool × Fin 2 × Fin M) × (Bool × Bool × Fin 2 × Fin M) :=
    ![((true, true, 0, x), (false, true, 0, x)), ((false, true, 1, x), (true, true, 1, x)),
      ((true, false, 0, x), (false, false, 0, x)), ((false, false, 1, x), (true, false, 1, x))]
  rw [show upUpState x = ((Real.sqrt 2 : ℂ)⁻¹ ^ 4) •
      (List.ofFn (CliffordAlgebra.ι _ ∘ (Matrix.stdBasis ℂ _ _ ∘ p))).prod by
    simp [p, Matrix.stdBasis_eq_single, TauCeti.carGenerator_def, upUpState, fermionCre_def,
      fermionAnn_def, smul_smul, mul_assoc]; congr 1; ring, smul_ne_zero_iff]
  exact ⟨pow_ne_zero 4 (inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))),
    CliffordAlgebra.prod_map_ι_ofFn_ne_zero _ _ ((Matrix.stdBasis ℂ _ _).linearIndependent.comp p
      fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp [p] at h <;> rfl)⟩
private theorem eq_zero_of_smul_upUpState {M : ℕ} (x : Fin M) {c : ℂ}
    (h : c • upUpState x = 0) : c = 0 := (smul_eq_zero.mp h).resolve_right (upUpState_ne_zero x)
private theorem fermionAnn_mul_upUpState_one {M : ℕ} (r : Bool) (x : Fin M) :
    fermionAnn M r 1 x * upUpState x = 0 := by
  simp only [upUpState, mul_assoc]; cases r
  · rw [← mul_assoc (fermionAnn M false 1 x), fermionAnn_mul_fermionCre_of_ne (by simp), neg_mul,
      mul_assoc, ← mul_assoc (fermionAnn M false 1 x), fermionAnn_mul_comm_swap, neg_mul, mul_neg,
      neg_neg, mul_assoc, ← mul_assoc (fermionAnn M false 1 x), fermionAnn_mul_fermionCre_of_ne
      (by simp), neg_mul, mul_neg, mul_assoc, fermionAnn_mul_self]; simp
  · rw [← mul_assoc (fermionAnn M true 1 x), fermionAnn_mul_fermionCre_of_ne (by simp), neg_mul,
      mul_assoc, ← mul_assoc (fermionAnn M true 1 x), fermionAnn_mul_self]; simp
private theorem fermionSpinPlus_mul_upUpState {M : ℕ} (r : Bool) (x : Fin M) :
    fermionSpinPlus M r x * upUpState x = 0 := by
  rw [fermionSpinPlus_eq, mul_assoc, fermionAnn_mul_upUpState_one, mul_zero]
private theorem fermionCre_mul_upUpState_zero {M : ℕ} (r : Bool) (x : Fin M) :
    fermionCre M r 0 x * upUpState x = 0 := by
  simp only [upUpState, mul_assoc]; cases r
  · have hc := eq_neg_iff_add_eq_zero.mpr <| by
      simpa using fermionCre_mul_fermionAnn_add_swap M false true 0 1 x x
    rw [← mul_assoc (fermionCre M false 0 x), fermionCre_mul_comm_swap, neg_mul, mul_assoc,
      ← mul_assoc (fermionCre M false 0 x), hc, neg_mul, mul_neg, neg_neg, mul_assoc,
      ← mul_assoc (fermionCre M false 0 x), fermionCre_mul_self]; simp
  · rw [← mul_assoc (fermionCre M true 0 x), fermionCre_mul_self, zero_mul]
private theorem fermionSpinZ_mul_upUpState {M : ℕ} (r : Bool) (x : Fin M) :
    fermionSpinCurrent M r 2 x * upUpState x = (1 / 2 : ℂ) • upUpState x := by
  have hz : fermionSpinCurrent M r 2 x = (1 / 2 : ℂ) • (fermionCre M r 0 x * fermionAnn M r 0 x -
      fermionCre M r 1 x * fermionAnn M r 1 x) := by
    rw [fermionSpinCurrent_def, pauliVec_two, pauliZ_eq]; simp [Fin.sum_univ_two]; module
  have hcar : fermionCre M r 0 x * fermionAnn M r 0 x =
      1 - fermionAnn M r 0 x * fermionCre M r 0 x := eq_sub_iff_add_eq.mpr <| by
    simpa using fermionCre_mul_fermionAnn_add_swap M r r 0 0 x x
  rw [hz, smul_mul_assoc, sub_mul, hcar, sub_mul, one_mul, mul_assoc,
    fermionCre_mul_upUpState_zero, mul_zero, sub_zero, mul_assoc, fermionAnn_mul_upUpState_one]
  simp
private theorem pmCross_mul_upUpState {M : ℕ} (x : Fin M) :
    (fermionSpinPlus M true x * fermionSpinMinus M false x +
        fermionSpinMinus M true x * fermionSpinPlus M false x) * upUpState x = 0 := by
  rw [add_mul, show fermionSpinPlus M true x * fermionSpinMinus M false x =
      fermionSpinMinus M false x * fermionSpinPlus M true x by
    rw [fermionSpinPlus_eq, fermionSpinMinus_eq]
    exact sub_eq_zero.mp (by simpa using fermionCre_ann_comm M true false x x 0 1 1 0),
    mul_assoc, fermionSpinPlus_mul_upUpState, mul_assoc, fermionSpinPlus_mul_upUpState]; simp
private theorem density_mul_upUpState {M : ℕ} (a b : ℂ) (x : Fin M) :
    (a • (fermionSpinPlus M true x * fermionSpinMinus M false x + fermionSpinMinus M true x *
        fermionSpinPlus M false x) - b • (fermionSpinCurrent M true 2 x *
        fermionSpinCurrent M false 2 x)) * upUpState x = (-(b / 4)) • upUpState x := by
  rw [sub_mul, smul_mul_assoc, smul_mul_assoc, pmCross_mul_upUpState, smul_zero, zero_sub,
    mul_assoc, fermionSpinZ_mul_upUpState, mul_smul_comm, fermionSpinZ_mul_upUpState, smul_smul,
    smul_smul, ← neg_smul]; congr 1; ring
/-- The introductory-action density differs from $H_{\mathrm{cc}}$ for $g_\parallel \neq 0$. -/
theorem eq1Density_ne_ccDensity {M : ℕ} (x : Fin M) {gPar : ℂ} (hg : gPar ≠ 0) (gPerp : ℂ) :
    eq1Density M gPar gPerp x ≠ ccDensity M gPar gPerp x := fun h ↦ hg <| by
  have hm := congrArg (· * upUpState x) h; rw [eq1Density_def, ccDensity_eq_pm, ccDensityPM_def,
    density_mul_upUpState, density_mul_upUpState, ← sub_eq_zero, ← sub_smul] at hm
  linear_combination eq_zero_of_smul_upUpState x hm
/-- The introductory-action density differs from $-H_{\mathrm{cc}}$ for $g_\parallel \neq 0$. -/
theorem eq1Density_ne_neg_ccDensity {M : ℕ} (x : Fin M) {gPar : ℂ} (hg : gPar ≠ 0) (gPerp : ℂ) :
    eq1Density M gPar gPerp x ≠ -ccDensity M gPar gPerp x := fun h ↦ hg <| by
  have hm := congrArg (· * upUpState x) h
  rw [eq1Density_def, ccDensity_eq_pm, ccDensityPM_def, neg_mul, density_mul_upUpState,
    density_mul_upUpState, ← neg_smul, ← sub_eq_zero, ← sub_smul] at hm
  have h0 := eq_zero_of_smul_upUpState x hm; linear_combination -((1 / 3 : ℂ) * h0)
/-- At $g_\parallel = g_\perp = g \neq 0$, `eq1Density` breaks $SU(2)$ isotropy. -/
theorem eq1Density_not_su2_invariant {M : ℕ} (x : Fin M) {g : ℂ} (hg : g ≠ 0) :
    (fermionSpinCurrent M true 0 x + fermionSpinCurrent M false 0 x) * eq1Density M g g x -
      eq1Density M g g x *
        (fermionSpinCurrent M true 0 x + fermionSpinCurrent M false 0 x) ≠ 0 := fun hzero ↦ by
  let J0 := fermionSpinCurrent M true 0 x + fermionSpinCurrent M false 0 x
  have hcomm : J0 * eq1Density M g g x - eq1Density M g g x * J0 = (12 * Complex.I * g) •
      (fermionSpinCurrent M true 1 x * fermionSpinCurrent M false 2 x +
        fermionSpinCurrent M true 2 x * fermionSpinCurrent M false 1 x) := by
    rw [(show eq1Density M g g x = -ccDensity M g g x - (12 * g) •
        (fermionSpinCurrent M true 2 x * fermionSpinCurrent M false 2 x) by
      rw [ccDensity_eq_pm, eq1Density_def, ccDensityPM_def]; module), mul_sub, sub_mul,
      mul_smul_comm, smul_mul_assoc, sub_sub_sub_comm, sub_eq_zero.mpr
      (isotropic_su2_invariance_ccDensity M g 0 x).neg_right.eq, zero_sub, ← smul_sub,
      totalSpin_comm_lr]; simp [Fin.sum_univ_three, leviCivita_def, smul_add, smul_smul]; module
  have hact := congrArg (fun T ↦ fermionSpinPlus M true x * (T * upUpState x)) hzero
  have hp1 : fermionSpinPlus M true x * (fermionSpinCurrent M true 1 x * upUpState x) =
      (Complex.I * (1 / 2) : ℂ) • upUpState x := by
    have h01 := sub_eq_iff_eq_add'.mp <| by
      simpa [Fin.sum_univ_three, leviCivita_def] using fermionSpinCurrent_comm_same M true 0 1 x
    rw [← mul_assoc, fermionSpinPlus_def, add_mul, smul_mul_assoc, h01, add_right_comm,
      ← mul_smul_comm, ← mul_add, ← fermionSpinPlus_def, add_mul, mul_assoc,
      fermionSpinPlus_mul_upUpState, mul_zero, zero_add, smul_mul_assoc,
      fermionSpinZ_mul_upUpState, smul_smul]
  have hpl : fermionSpinPlus M true x * fermionSpinCurrent M false 1 x =
      fermionSpinCurrent M false 1 x * fermionSpinPlus M true x :=
    ((fermionSpinCurrent_right_left_comm M 0 1 x x).add_left
      ((fermionSpinCurrent_right_left_comm M 1 1 x x).smul_left _)).eq
  rw [hcomm, zero_mul, mul_zero, smul_mul_assoc, mul_smul_comm, add_mul, mul_add,
    mul_assoc (fermionSpinCurrent M true 1 x), fermionSpinZ_mul_upUpState, mul_smul_comm,
    mul_smul_comm, hp1, (fermionSpinCurrent_right_left_comm M 2 1 x x).eq,
    mul_assoc (fermionSpinCurrent M false 1 x), fermionSpinZ_mul_upUpState, mul_smul_comm,
    mul_smul_comm, ← mul_assoc, hpl, mul_assoc (fermionSpinCurrent M false 1 x),
    fermionSpinPlus_mul_upUpState, mul_zero, smul_zero, add_zero, smul_smul, smul_smul,
    (show (12 * Complex.I * g * (1 / 2)) * (Complex.I * (1 / 2) : ℂ) = -(3 * g) by
      linear_combination 3 * g * Complex.I_sq), neg_smul, neg_eq_zero] at hact
  exact hg ((mul_eq_zero.mp (eq_zero_of_smul_upUpState x hact)).resolve_left (by norm_num))
/-- Standing-hypothesis non-vacuity witness for the refutation of `eq1Density`. -/
theorem erratum1_standing_nonvacuity :
    ∃ (M : ℕ) (x : Fin M) (gPar gPerp : ℂ),
      gPar ≠ 0 ∧ gPar = gPerp ∧ eq1Density M gPar gPerp x ≠ ccDensity M gPar gPerp x ∧
        eq1Density M gPar gPerp x ≠ -ccDensity M gPar gPerp x ∧
        (fermionSpinCurrent M true 0 x + fermionSpinCurrent M false 0 x) *
          eq1Density M gPar gPerp x - eq1Density M gPar gPerp x *
            (fermionSpinCurrent M true 0 x + fermionSpinCurrent M false 0 x) ≠ 0 :=
  ⟨1, 0, 1, 1, one_ne_zero, rfl, eq1Density_ne_ccDensity 0 one_ne_zero 1,
    eq1Density_ne_neg_ccDensity 0 one_ne_zero 1, eq1Density_not_su2_invariant 0 one_ne_zero⟩

/-! ### 3. Affine $SU(2)_1$ & $U(1)$ current algebras and Sugawara modes -/

section
open TauCeti.CurrentAlgebra

private noncomputable abbrev ceMode {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (Φ : LinearMap.BilinForm ℂ L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (x : L) (m : ℤ) :=
  toCompletedEnveloping Φ hΦ hΦs 1 (LieAlgebra.ofTwoCocycle.envelopingι
    (twoCocycleOfBilinear ℂ L Φ hΦ hΦs) 1 (HahnSeries.single m (1 : ℂ) ⊗ₜ[ℂ] x))
private theorem completed_comm {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (Φ : LinearMap.BilinForm ℂ L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (x y : L) (m n : ℤ) :
    ceMode Φ hΦ hΦs x m * ceMode Φ hΦ hΦs y n - ceMode Φ hΦ hΦs y n * ceMode Φ hΦ hΦs x m =
      ceMode Φ hΦ hΦs ⁅x, y⁆ (m + n) + algebraMap ℂ _
        (if m + n = 0 then (n : ℂ) * Φ x y else 0) := by
  simpa only [ceMode, map_sub, map_mul, map_add, AlgHom.commutes, one_mul] using congrArg
    (toCompletedEnveloping Φ hΦ hΦs 1) (envelopingι_single_tmul_mul_sub_mul Φ hΦ hΦs 1 x y m n)
private theorem algebra_smul_commutator {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (c : R) (x y : A) : x * (c • y) - (c • y) * x = c • (x * y - y * x) := by
  rw [Algebra.smul_def, ← mul_assoc x, ← Algebra.commutes, mul_assoc, mul_assoc, ← mul_sub,
    ← Algebra.smul_def]
/-- Level-$k$ invariant form $\Phi_k = -\frac{k}{4}\kappa_{\mathfrak{sl}_2}$. -/
noncomputable def su2LevelForm (k : ℂ) : LinearMap.BilinForm ℂ (SpecialLinear.sl (Fin 2) ℂ) :=
  (-k / 4 : ℂ) • killingForm ℂ (SpecialLinear.sl (Fin 2) ℂ)
theorem su2LevelForm_def (k : ℂ) :
    su2LevelForm k = (-k / 4 : ℂ) • killingForm ℂ (SpecialLinear.sl (Fin 2) ℂ) := (rfl)
theorem su2LevelForm_lieInvariant (k : ℂ) :
    (su2LevelForm k).lieInvariant (SpecialLinear.sl (Fin 2) ℂ) := fun _ _ _ ↦ by
  simp [su2LevelForm_def, LieModule.traceForm_apply_lie_apply']
theorem su2LevelForm_isSymm (k : ℂ) : (su2LevelForm k).IsSymm :=
  ⟨fun _ _ ↦ by simp [su2LevelForm_def, LieModule.traceForm_comm]⟩
/-- Affine $\widehat{\mathfrak{su}}(2)_k$ current generator mode $J^A_m$. -/
noncomputable def su2Mode (k : ℂ) (A : Fin 3) (m : ℤ) : CompletedEnveloping (su2LevelForm k)
    (su2LevelForm_lieInvariant k) (su2LevelForm_isSymm k) 1 :=
  ceMode (su2LevelForm k) (su2LevelForm_lieInvariant k) (su2LevelForm_isSymm k) (su2Gen A) m
theorem su2Mode_def (k : ℂ) (A : Fin 3) (m : ℤ) : su2Mode k A m = toCompletedEnveloping
    (su2LevelForm k) (su2LevelForm_lieInvariant k) (su2LevelForm_isSymm k) 1
    (LieAlgebra.ofTwoCocycle.envelopingι (twoCocycleOfBilinear ℂ (SpecialLinear.sl (Fin 2) ℂ)
      (su2LevelForm k) (su2LevelForm_lieInvariant k) (su2LevelForm_isSymm k))
      1 (HahnSeries.single m (1 : ℂ) ⊗ₜ[ℂ] su2Gen A)) := (rfl)
/-- Affine $\widehat{\mathfrak{su}}(2)_k$ Kac--Moody commutator. -/
theorem su2Mode_comm (k : ℂ) (A B : Fin 3) (m n : ℤ) :
    su2Mode k A m * su2Mode k B n - su2Mode k B n * su2Mode k A m =
      Complex.I • ∑ C : Fin 3, (leviCivita A B C : ℂ) • su2Mode k C (m + n) + algebraMap ℂ _
        (if m + n = 0 then (k * (m : ℂ) / 2) * (if A = B then 1 else 0) else 0) := by
  rw [su2Mode_def, su2Mode_def, completed_comm]; congr 1
  · simp only [su2Gen_bracket, su2Mode_def, ceMode, TensorProduct.tmul_smul,
      TensorProduct.tmul_sum, map_smul, map_sum]
  · congr 1; by_cases hmn : m + n = 0
    · have hn : (n : ℂ) = -(m : ℂ) := by exact_mod_cast eq_neg_of_add_eq_zero_right hmn
      simp [hmn, su2LevelForm_def, killingForm_su2Gen, hn]; split_ifs <;> ring
    · simp [hmn]
/-- Level $k = 1$ Kac--Moody commutator. -/
theorem su2Mode_comm_level_one (A B : Fin 3) (m n : ℤ) :
    su2Mode 1 A m * su2Mode 1 B n - su2Mode 1 B n * su2Mode 1 A m =
      Complex.I • ∑ C : Fin 3, (leviCivita A B C : ℂ) • su2Mode 1 C (m + n) +
        algebraMap ℂ _ (if m + n = 0 then ((m : ℂ) / 2) * (if A = B then 1 else 0) else 0) := by
  simpa using su2Mode_comm 1 A B m n
/-- Normalized Sugawara mode $L_n = \frac{1}{k+2} \sum_A :J^A J^A:_n$. -/
noncomputable def su2VirasoroMode (k : ℂ) (n : ℤ) : CompletedEnveloping (su2LevelForm k)
    (su2LevelForm_lieInvariant k) (su2LevelForm_isSymm k) 1 :=
  (1 / (k + 2) : ℂ) • ∑ A : Fin 3, normalOrderedMode (su2LevelForm k)
    (su2LevelForm_lieInvariant k) (su2LevelForm_isSymm k) 1 n (su2Gen A) (su2Gen A)
theorem su2VirasoroMode_def (k : ℂ) (n : ℤ) :
    su2VirasoroMode k n = (1 / (k + 2) : ℂ) • ∑ A : Fin 3, normalOrderedMode (su2LevelForm k)
      (su2LevelForm_lieInvariant k) (su2LevelForm_isSymm k) 1 n (su2Gen A) (su2Gen A) := (rfl)
theorem su2VirasoroMode_eq_sugawaraMode (k : ℂ) (n : ℤ) :
    su2VirasoroMode k n = (2 / (k + 2) : ℂ) • sugawaraMode (su2LevelForm k)
      (su2LevelForm_lieInvariant k) (su2LevelForm_isSymm k) 1 n := by
  rw [su2VirasoroMode_def, sugawaraMode_eq_sum su2Basis n]
  simp_rw [su2Basis_apply, killingDualBasis_su2Basis, map_smul, ← Finset.smul_sum, smul_smul]
  congr 1; ring
/-- Exact Sugawara Virasoro-current commutator $[J^A_m, L_n] = m J^A_{n+m}$. -/
theorem su2Mode_comm_su2VirasoroMode (k : ℂ) (hk : k + 2 ≠ 0) (A : Fin 3) (m n : ℤ) :
    su2Mode k A m * su2VirasoroMode k n - su2VirasoroMode k n * su2Mode k A m =
      (m : ℂ) • su2Mode k A (n + m) := by
  rw [su2VirasoroMode_eq_sugawaraMode, algebra_smul_commutator, su2Mode_def,
    toCompletedEnveloping_mul_sugawaraMode_sub_mul_of_eq_smul_killingForm
      (hΦ := su2LevelForm_lieInvariant k) (hΦs := su2LevelForm_isSymm k) (a := 1)
      (su2LevelForm_def k) (su2Gen A) m n, smul_smul, ← su2Mode_def]
  congr 1; field_simp [hk]; ring
/-- Scoped associative `LieRing` instance on `ℂ` for the abelian $U(1)$ current algebra. -/
scoped instance instLieRingComplex : LieRing ℂ := LieRing.ofAssociativeRing
/-- Scoped abelian Lie algebra instance on `ℂ` for the $U(1)$ charge current algebra. -/
scoped instance instIsLieAbelianComplex : IsLieAbelian ℂ :=
  ⟨fun x y ↦ by simp [LieRing.of_associative_ring_bracket, mul_comm]⟩
/-- Level form $\Phi_{U(1)} = -2 \cdot \mathrm{mul}$ on $\mathbb{C}$. -/
noncomputable def u1LevelForm : LinearMap.BilinForm ℂ ℂ := (-2 : ℂ) • LinearMap.mul ℂ ℂ
theorem u1LevelForm_def : u1LevelForm = (-2 : ℂ) • LinearMap.mul ℂ ℂ := (rfl)
theorem u1LevelForm_lieInvariant : u1LevelForm.lieInvariant ℂ := fun _ _ _ ↦ by
  simp [trivial_lie_zero]
theorem u1LevelForm_isSymm : u1LevelForm.IsSymm := ⟨fun _ _ ↦ by simp [u1LevelForm_def, mul_comm]⟩
/-- Chiral $U(1)$ charge current mode $\rho_m$ in `CompletedEnveloping`. -/
noncomputable def u1ChargeMode (m : ℤ) :
    CompletedEnveloping u1LevelForm u1LevelForm_lieInvariant u1LevelForm_isSymm 1 :=
  ceMode u1LevelForm u1LevelForm_lieInvariant u1LevelForm_isSymm 1 m
theorem u1ChargeMode_def (m : ℤ) : u1ChargeMode m = toCompletedEnveloping u1LevelForm
    u1LevelForm_lieInvariant u1LevelForm_isSymm 1 (LieAlgebra.ofTwoCocycle.envelopingι
      (twoCocycleOfBilinear ℂ ℂ u1LevelForm u1LevelForm_lieInvariant u1LevelForm_isSymm)
      1 (HahnSeries.single m (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))) := (rfl)
/-- Exact $U(1)$ current commutator $[\rho_m, \rho_n] = 2 m \delta_{m+n,0}$. -/
theorem u1ChargeMode_comm (m n : ℤ) :
    u1ChargeMode m * u1ChargeMode n - u1ChargeMode n * u1ChargeMode m =
      algebraMap ℂ _ (if m + n = 0 then 2 * (m : ℂ) else 0) := by
  rw [u1ChargeMode_def, u1ChargeMode_def, completed_comm, trivial_lie_zero]
  simp only [ceMode, TensorProduct.tmul_zero, map_zero, zero_add]; congr 1; split_ifs with hmn
  · have hn : (n : ℂ) = -(m : ℂ) := by exact_mod_cast eq_neg_of_add_eq_zero_right hmn
    simp [u1LevelForm_def, hn]; ring
  · rfl
/-- Normalized $U(1)$ charge Sugawara mode $L^{U(1)}_n = \frac{1}{4} :\rho \rho:_n$. -/
noncomputable def u1SugawaraMode (n : ℤ) :
    CompletedEnveloping u1LevelForm u1LevelForm_lieInvariant u1LevelForm_isSymm 1 :=
  (1 / 4 : ℂ) • normalOrderedMode u1LevelForm u1LevelForm_lieInvariant u1LevelForm_isSymm 1 n 1 1
theorem u1SugawaraMode_def (n : ℤ) :
    u1SugawaraMode n = (1 / 4 : ℂ) • normalOrderedMode u1LevelForm u1LevelForm_lieInvariant
      u1LevelForm_isSymm 1 n 1 1 := (rfl)
/-- Exact Sugawara commutator $[\rho_m, L^{U(1)}_n] = m \rho_{n+m}$. -/
theorem u1ChargeMode_comm_u1SugawaraMode (m n : ℤ) :
    u1ChargeMode m * u1SugawaraMode n - u1SugawaraMode n * u1ChargeMode m =
      (m : ℂ) • u1ChargeMode (n + m) := by
  rw [u1SugawaraMode_def, algebra_smul_commutator, u1ChargeMode_def,
    toCompletedEnveloping_mul_normalOrderedMode_sub_mul]
  simp [trivial_lie_zero, u1LevelForm_def, ← u1ChargeMode_def]; module
end
/-- $SU(2)_k$ WZW central charge $c_{SU(2)_k} = \frac{3k}{k+2}$. -/
def wzwCentralCharge (k : ℚ) : ℚ := 3 * k / (k + 2)
theorem wzwCentralCharge_def (k : ℚ) : wzwCentralCharge k = 3 * k / (k + 2) := (rfl)
/-- Central charge decomposition $1 + c_{SU(2)_1} = 1 + \frac{3(1)}{1+2} = 2$. -/
theorem freeFermion_centralCharge_decomp : (1 : ℚ) + wzwCentralCharge 1 = 2 := by
  rw [wzwCentralCharge_def]; norm_num

/-! ### 4. Bethe parameter relations, weak-coupling expansion, and mass gap scaling -/

/-- Exact complex Bethe spectral identity for $\coth^2 f$. -/
theorem complex_inv_tanh_sq_of_relations {u f gPar gPerp : ℂ}
    (hc : SatisfiesCrossingRel u gPar gPerp) (hs : SatisfiesSpectralRel u f gPar gPerp)
    (hsf : Complex.sinh f ≠ 0) (hcf : Complex.cosh f ≠ 0)
    (h1 : Complex.sin (gPar - gPerp) ≠ 0) (h2 : Complex.sin (gPar + gPerp) ≠ 0) :
    (Complex.tanh f)⁻¹ ^ 2 =
      Complex.sin gPar ^ 2 / (Complex.sin (gPar - gPerp) * Complex.sin (gPar + gPerp)) := by
  rw [satisfiesCrossingRel_def] at hc; rw [satisfiesSpectralRel_def] at hs
  have htrig : Complex.sin u ^ 2 * Complex.cos gPerp ^ 2 =
      Complex.sin (gPar - gPerp) * Complex.sin (gPar + gPerp) := by
    rw [eq_sub_of_add_eq (Complex.sin_sq_add_cos_sq u), sub_mul, one_mul, ← mul_pow, hc,
      Complex.sin_sub, Complex.sin_add]
    linear_combination Complex.cos gPar ^ 2 * Complex.sin_sq_add_cos_sq gPerp -
      Complex.cos gPerp ^ 2 * Complex.sin_sq_add_cos_sq gPar
  have htanh : Complex.tanh f ≠ 0 := Complex.tanh_eq_sinh_div_cosh f ▸ div_ne_zero hsf hcf
  rw [inv_pow]; field_simp [htanh, h1, h2]
  rw [Complex.tanh_eq_sinh_div_cosh, div_pow]; field_simp [hcf]; rw [← htrig]
  linear_combination (Complex.sin u * Complex.cosh f * Complex.cos gPerp +
    Complex.sin gPar * Complex.sinh f) * hs
/-- Real Bethe spectral identity `(Real.tanh f)⁻¹ ^ 2 = spectralCothSq gPar gPerp`. -/
theorem spectralCothSq_eq_inv_tanh_sq {u f gPar gPerp : ℝ}
    (hc : SatisfiesCrossingRel u gPar gPerp) (hs : SatisfiesSpectralRel u f gPar gPerp)
    (hsf : Real.sinh f ≠ 0) (h1 : Real.sin (gPar - gPerp) ≠ 0)
    (h2 : Real.sin (gPar + gPerp) ≠ 0) : (Real.tanh f)⁻¹ ^ 2 = spectralCothSq gPar gPerp := by
  have hcpx := complex_inv_tanh_sq_of_relations hc hs (by exact_mod_cast hsf)
    (by exact_mod_cast (Real.cosh_pos f).ne') (by simpa using Complex.ofReal_ne_zero.mpr h1)
    (by simpa using Complex.ofReal_ne_zero.mpr h2)
  rw [← Complex.ofReal_tanh] at hcpx; rw [spectralCothSq_def]; exact_mod_cast hcpx
/-- For $f > 0$, `arccothReal ((Real.tanh f)⁻¹) = f`. -/
theorem arccothReal_inv_tanh {f : ℝ} (hf : 0 < f) : arccothReal (Real.tanh f)⁻¹ = f := by
  have hth : Real.tanh f ≠ 0 := (Real.tanh_eq_sinh_div_cosh f ▸
    div_pos (Real.sinh_pos_iff.mpr hf) (Real.cosh_pos f)).ne'
  rw [arccothReal_def, show ((Real.tanh f)⁻¹ + 1) / ((Real.tanh f)⁻¹ - 1) =
      (1 + Real.tanh f) / (1 - Real.tanh f) by field_simp [hth], Real.one_add_tanh,
    Real.one_sub_tanh, div_div_div_cancel_right₀ (Real.cosh_pos f).ne', Real.exp_neg,
    div_inv_eq_mul, ← Real.exp_add, Real.log_exp]; ring
/-- Positive spectral parameter $f = \mathrm{arccoth}\sqrt{\mathrm{spectralCothSq}}$. -/
theorem eq_arccothReal_sqrt_spectralCothSq {u f gPar gPerp : ℝ} (hf : 0 < f)
    (hc : SatisfiesCrossingRel u gPar gPerp) (hs : SatisfiesSpectralRel u f gPar gPerp)
    (h1 : Real.sin (gPar - gPerp) ≠ 0) (h2 : Real.sin (gPar + gPerp) ≠ 0) :
    f = arccothReal (Real.sqrt (spectralCothSq gPar gPerp)) := by
  rw [← spectralCothSq_eq_inv_tanh_sq hc hs (Real.sinh_pos_iff.mpr hf).ne' h1 h2, Real.sqrt_sq
    (inv_nonneg.mpr <| Real.tanh_eq_sinh_div_cosh f ▸ div_nonneg (Real.sinh_pos_iff.mpr hf).le
      (Real.cosh_pos f).le), arccothReal_inv_tanh hf]
/-- Fourth-order remainder bound $|(1 - \cos x) - x^2/2| \le x^4 / 24$. -/
theorem abs_one_sub_cos_sub_sq_div_two_le (x : ℝ) :
    |1 - Real.cos x - x ^ 2 / 2| ≤ x ^ 4 / 24 := by
  have h := Real.sin_sq_eq_half_sub (x / 2); rw [mul_div_cancel₀ _ two_ne_zero] at h
  have hd : |Real.sin (x / 2) - x / 2| ≤ (|x| / 2) ^ 3 / 6 := by
    simpa [abs_sub_comm, abs_div, abs_two] using Real.abs_sub_sin_le (x / 2)
  have hs : |Real.sin (x / 2) + x / 2| ≤ 2 * (|x| / 2) := (abs_add_le _ _).trans <| by
    rw [← abs_two, ← abs_div]; linarith [Real.abs_sin_le_abs (x := x / 2)]
  rw [show 1 - Real.cos x - x ^ 2 / 2 = 2 * ((Real.sin (x / 2) - x / 2) *
    (Real.sin (x / 2) + x / 2)) by linarith, abs_mul, abs_mul, abs_two]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hd hs (abs_nonneg _) (by positivity))
    two_pos.le).trans_eq (by rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, ← sq_abs x]; ring)
private theorem cosh_sub_one_eq_two_sinh_sq (x : ℝ) :
    Real.cosh x - 1 = 2 * Real.sinh (x / 2) ^ 2 := by
  have h := Real.cosh_two_mul (x / 2); rw [mul_div_cancel₀ _ two_ne_zero, Real.cosh_sq] at h
  linarith
private theorem abs_cosh_sub_one_sub_sq_div_two_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.cosh x - 1 - x ^ 2 / 2| ≤ x ^ 4 / 8 := by
  let y := |x| / 2; have hy0 : 0 ≤ y := by positivity
  have hy : y ≤ 1 / 2 := by dsimp [y]; linarith
  have hexp : Real.exp (y ^ 2 / 6) ≤ 1 + y ^ 2 / 3 := by
    have h := (abs_le.mp (Real.abs_exp_sub_one_le (by
      rw [abs_of_nonneg (by positivity)]; nlinarith : |y ^ 2 / 6| ≤ 1))).2
    rw [abs_of_nonneg (by positivity)] at h; linarith
  have hdiff : Real.sinh y - y ≤ y ^ 3 / 3 := by
    nlinarith [Real.sinh_le_mul_exp_sq_div_six hy0, mul_le_mul_of_nonneg_left hexp hy0]
  have hy2 : 2 * y ^ 2 = x ^ 2 / 2 := by dsimp [y]; rw [div_pow, sq_abs]; ring
  rw [show Real.cosh x - 1 - x ^ 2 / 2 = 2 * ((Real.sinh y - y) * (Real.sinh y + y)) by
      rw [cosh_sub_one_eq_two_sinh_sq, ← hy2]
      rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> (simp [y, h, neg_div]; ring),
    abs_of_nonneg (mul_nonneg two_pos.le
      (mul_nonneg (sub_nonneg.mpr (Real.self_le_sinh_iff.mpr hy0)) (by positivity)))]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hdiff (by nlinarith : Real.sinh y + y ≤ 3 * y)
    (by positivity) (by positivity)) two_pos.le).trans_eq
    (by rw [show 2 * (y ^ 3 / 3 * (3 * y)) = (2 * y ^ 2) ^ 2 / 2 by ring, hy2]; ring)
private theorem cos_perp_seven_eighths {g : ℝ} (hg : |g| ≤ 1 / 2) : 7 / 8 ≤ Real.cos g := by
  have := Real.one_sub_sq_div_two_le_cos (x := g); nlinarith [sq_abs g, abs_nonneg g]
private theorem sq_le_add_abs_sq (a b : ℝ) :
    a ^ 2 ≤ (|a| + |b|) ^ 2 ∧ b ^ 2 ≤ (|a| + |b|) ^ 2 :=
  have := abs_nonneg a; have := abs_nonneg b; ⟨by nlinarith [sq_abs a], by nlinarith [sq_abs b]⟩
private theorem one_sub_cos_perp_le {a b : ℝ} : 1 - Real.cos b ≤ (|a| + |b|) ^ 2 / 2 := by
  linarith [Real.one_sub_sq_div_two_le_cos (x := b), (sq_le_add_abs_sq a b).2]
private theorem cos_rem_le_of_sq_le {x b : ℝ} (hx : x ^ 2 ≤ b) :
    |1 - Real.cos x - x ^ 2 / 2| ≤ b ^ 2 / 24 := (abs_one_sub_cos_sub_sq_div_two_le x).trans <| by
  rw [show x ^ 4 / 24 = (x ^ 2) ^ 2 / 24 by ring]; gcongr
private theorem rg_bound_of_decomp {w gPar gPerp t1 t2 c1 c2 : ℝ}
    (hb1 : |t1| ≤ c1 * (|gPar| + |gPerp|) ^ 4) (hb2 : |t2| ≤ c2 * (|gPar| + |gPerp|) ^ 4)
    (hc : c1 + c2 ≤ 29 / 12) (h : (w - rgInvariant gPar gPerp) / 2 = t1 + t2 +
      (1 - Real.cos gPar - gPar ^ 2 / 2) - (1 - Real.cos gPerp - gPerp ^ 2 / 2)) :
    |w - rgInvariant gPar gPerp| ≤ 5 * (|gPar| + |gPerp|) ^ 4 := by
  let r := |gPar| + |gPerp|
  have hpar : |1 - Real.cos gPar - gPar ^ 2 / 2| ≤ r ^ 4 / 24 :=
    (cos_rem_le_of_sq_le (sq_le_add_abs_sq gPar gPerp).1).trans_eq (by dsimp [r]; ring)
  have hperp : |1 - Real.cos gPerp - gPerp ^ 2 / 2| ≤ r ^ 4 / 24 :=
    (cos_rem_le_of_sq_le (sq_le_add_abs_sq gPar gPerp).2).trans_eq (by dsimp [r]; ring)
  have h12 : |t1| + |t2| ≤ 29 / 12 * r ^ 4 := (add_le_add hb1 hb2).trans <|
    (add_mul c1 c2 _).symm.trans_le (mul_le_mul_of_nonneg_right hc (by positivity))
  have hh := ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (abs_add_le t1 t2) hpar)) hperp)).trans (by linarith : _ ≤ 5 / 2 * r ^ 4)
  rw [← h, abs_div, abs_two] at hh; linarith
/-- Weak-coupling expansion $u^2 = g_\parallel^2 - g_\perp^2 + O(r^4)$ ($u \in [0, \pi]$). -/
theorem weakCoupling_rgInvariant_bound_real {u gPar gPerp : ℝ} (hu0 : 0 ≤ u)
    (huπ : u ≤ Real.pi) (hg2 : |gPerp| ≤ 1 / 2) (hc : SatisfiesCrossingRel u gPar gPerp) :
    |u ^ 2 - rgInvariant gPar gPerp| ≤ 5 * (|gPar| + |gPerp|) ^ 4 := by
  have hcr : Real.cos u * Real.cos gPerp = Real.cos gPar := by
    rw [satisfiesCrossingRel_def] at hc; exact_mod_cast hc
  have hu_sq : u ^ 2 ≤ 5 * gPar ^ 2 := by
    have hc1 : 2 / Real.pi ^ 2 * u ^ 2 * (7 / 8) ≤ (1 - Real.cos u) * Real.cos gPerp :=
      mul_le_mul (by linarith [Real.cos_le_one_sub_mul_cos_sq (by rwa [abs_of_nonneg hu0])])
        (cos_perp_seven_eighths hg2) (by norm_num) (sub_nonneg.mpr (Real.cos_le_one u))
    have hc2 : (1 - Real.cos u) * Real.cos gPerp ≤ gPar ^ 2 / 2 := by
      rw [sub_mul, one_mul, hcr]
      linarith [Real.cos_le_one gPerp, Real.one_sub_sq_div_two_le_cos (x := gPar)]
    have h2 := mul_le_mul_of_nonneg_left (hc1.trans hc2) (by positivity : 0 ≤ 4 * Real.pi ^ 2)
    have hpi : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_le_four]
    field_simp [Real.pi_pos.ne'] at h2; nlinarith [sq_nonneg gPar]
  let r := |gPar| + |gPerp|; have hnn := sub_nonneg.mpr (Real.cos_le_one gPerp)
  have hu_r : u ^ 2 ≤ 5 * r ^ 2 := hu_sq.trans (by nlinarith [(sq_le_add_abs_sq gPar gPerp).1])
  have hb1 : |u ^ 2 / 2 - (1 - Real.cos u)| ≤ 25 / 24 * r ^ 4 :=
    abs_sub_comm (1 - Real.cos u) (u ^ 2 / 2) ▸ (cos_rem_le_of_sq_le hu_r).trans_eq (by ring)
  have hb2 : |(1 - Real.cos u) * (1 - Real.cos gPerp)| ≤ 5 / 4 * r ^ 4 := by
    rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) hnn)]
    exact (mul_le_mul (by linarith [Real.one_sub_sq_div_two_le_cos (x := u), hu_r] :
        1 - Real.cos u ≤ 5 / 2 * r ^ 2)
      one_sub_cos_perp_le hnn (by positivity)).trans_eq (by ring)
  exact rg_bound_of_decomp hb1 hb2 (by norm_num) (by rw [rgInvariant_apply, ← hcr]; ring)
/-- Weak-coupling expansion on the imaginary crossover branch $u = i \bar{u}$ ($Q \le 0$). -/
theorem weakCoupling_rgInvariant_bound_imag {uBar gPar gPerp : ℝ} (hg2 : |gPerp| ≤ 1 / 2)
    (hc : SatisfiesCrossingRel (Complex.I * uBar) gPar gPerp) :
    |-uBar ^ 2 - rgInvariant gPar gPerp| ≤ 5 * (|gPar| + |gPerp|) ^ 4 := by
  have hcr : Real.cosh uBar * Real.cos gPerp = Real.cos gPar := by
    rw [satisfiesCrossingRel_def, mul_comm Complex.I, Complex.cos_mul_I] at hc; exact_mod_cast hc
  have hcosh_lb : uBar ^ 2 / 2 ≤ Real.cosh uBar - 1 := by
    rw [cosh_sub_one_eq_two_sinh_sq, ← sq_abs (Real.sinh (uBar / 2)), Real.abs_sinh]
    nlinarith [abs_nonneg (uBar / 2), Real.self_le_sinh_iff.mpr (abs_nonneg (uBar / 2)),
      sq_abs (uBar / 2)]
  have hcosh_ub : Real.cosh uBar - 1 ≤ 4 / 7 * gPerp ^ 2 := by
    nlinarith [cos_perp_seven_eighths hg2, sub_nonneg.mpr (Real.cos_le_one gPar),
      Real.one_sub_sq_div_two_le_cos (x := gPerp)]
  have hu_le_one : |uBar| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_abs gPerp, abs_nonneg gPerp]
  let r := |gPar| + |gPerp|; have hnn := sub_nonneg.mpr (Real.cos_le_one gPerp)
  have hb1 : |Real.cosh uBar - 1 - uBar ^ 2 / 2| ≤ 1 / 4 * r ^ 4 :=
    (abs_cosh_sub_one_sub_sq_div_two_le hu_le_one).trans <| by
      have : uBar ^ 2 ≤ 8 / 7 * r ^ 2 := by nlinarith [(sq_le_add_abs_sq gPar gPerp).2]
      nlinarith [show 0 ≤ 8 / 7 * r ^ 2 + uBar ^ 2 by positivity,
        pow_nonneg (show 0 ≤ r by positivity) 4]
  have hb2 : |-(Real.cosh uBar - 1) * (1 - Real.cos gPerp)| ≤ 2 / 7 * r ^ 4 := by
    rw [neg_mul, abs_neg, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (Real.one_le_cosh _)) hnn)]
    exact (mul_le_mul (by nlinarith [(sq_le_add_abs_sq gPar gPerp).2] :
        Real.cosh uBar - 1 ≤ 4 / 7 * r ^ 2)
      one_sub_cos_perp_le hnn (by positivity)).trans_eq (by ring)
  exact rg_bound_of_decomp hb1 hb2 (by norm_num) (by rw [rgInvariant_apply, ← hcr]; ring)
/-- AF dynamical mass-gap scaling limit $m / (2 \Lambda e^{-\pi f / (2 u)}) \to 1$. -/
theorem massGap_scaling_tendsto {Λ u : ℝ} (hΛ : Λ ≠ 0) (hu : 0 < u) :
    Filter.Tendsto (fun f ↦ massGap Λ u f / (2 * Λ * Real.exp (-(Real.pi * f / (2 * u)))))
      Filter.atTop (nhds 1) := by
  let t := fun f ↦ Real.pi * f / (2 * u); let s := fun f ↦ 1 / Real.sinh (t f)
  have ht : Tendsto t atTop atTop :=
    (tendsto_id.const_mul_atTop Real.pi_pos).atTop_div_const (by positivity)
  have hsinh : Tendsto (fun f ↦ Real.sinh (t f)) atTop atTop := by
    simp_rw [Real.sinh_eq, sub_eq_add_neg]; exact Tendsto.atTop_div_const two_pos
      ((Real.tendsto_exp_atTop.comp ht).atTop_add
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)).neg)
  have hs_pos : ∀ᶠ f in atTop, 0 < s f :=
    (ht.eventually_gt_atTop 0).mono fun f hf ↦ one_div_pos.mpr (Real.sinh_pos_iff.mpr hf)
  have harctan : Tendsto (fun f ↦ Real.arctan (s f) / s f) atTop (nhds 1) := by
    simpa [s, Function.comp_def, smul_eq_mul, inv_mul_eq_div] using
      (Real.hasDerivAt_arctan 0).tendsto_slope_zero.comp (tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_const_nhds.div_atTop hsinh, hs_pos.mono fun _ h ↦ h.ne'⟩)
  have hexp : Tendsto (fun f ↦ s f / (2 * Real.exp (-(t f)))) atTop (nhds 1) :=
    (((tendsto_const_nhds (x := (1 : ℝ))).sub (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (ht.const_mul_atTop two_pos)))).inv₀ (by norm_num)
      |>.congr' (Eventually.of_forall fun f ↦ by
        dsimp [s]; rw [Real.sinh_eq, Real.exp_neg, Real.exp_neg, two_mul, Real.exp_add]
        field_simp [(Real.exp_pos (t f)).ne'])).trans (by simp)
  refine (harctan.mul hexp).congr' ?_ |>.trans (by simp)
  filter_upwards [hs_pos, ht.eventually_gt_atTop 0] with f hsf htf
  rw [massGap_apply]; dsimp [t, s] at hsf htf ⊢
  field_simp [hΛ, hsf.ne', (Real.exp_pos (-(t f))).ne', (Real.sinh_pos_iff.mpr htf).ne']

end Papers.arxiv_2609_34248
