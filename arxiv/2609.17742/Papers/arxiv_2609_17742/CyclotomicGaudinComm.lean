module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Tarasov, Alexander Varchenko,
   "Monodromy Eigenvectors for Difference Equations with Root-of-Unity Step", arXiv:2609.17742
   (v2), https://arxiv.org/abs/2609.17742v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2609_17742.ClassicalGaudinSetup
public import Papers.arxiv_2609_17742.QKZFlatness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import all Papers.arxiv_2609_17742.MultConnection

/-!
# Cyclotomic Gaudin Hamiltonians and Commutativity (Appendix A.2, A.4)

Formalizes the cyclotomic Gaudin Hamiltonians, their coordinate-space semiclassical expansions,
and their pairwise commutativity (Theorem `\ref{thm VY}`, eq. `\eqref{VY c}`, L2203--2211) from
Appendix A of Tarasov--Varchenko (`arXiv:2609.17742v2`) under standard Lean axioms:

1. Classical twist `classicalTwistOp` (`\vartheta^{(\Lambda_m - h^{(m)})/2}`), Cartan shift
   `classicalCartanShiftOp` (`h^{(m)} - \Lambda_m`), trigonometric Gaudin Hamiltonians
   `trigGaudinOp` (`H_m(z)`, L2178--2180), twist action `gaudinTwistOp` (`T_m`, L2190--2193),
   first-order qKZ coefficients `gaudinXOp` (`\eqref{Xm}`, L2317--2322), cyclotomic Gaudin
   Hamiltonians `cyclotomicGaudinOp` (`\eqref{Xmt2}`, L2198--2200), and
   `sum_gaudinTwistOp_gaudinXOp_eq_cyclotomicGaudinOp`.
2. Coordinate-space CLM lifts `qkzOpCLM` and `qkzMonodromyCLM`, their bridges to
   `quantumEndToCLM`, and their `ε → 0` expansions at `κ = ϑ(1 - 4 μ ε)` (`qkzOpCLM_at_zero`,
   `hasDerivAt_qkzOpCLM`, L2310--2322; `qkzMonodromyCLM_at_zero`, `hasDerivAt_qkzMonodromyCLM`,
   L2327).
3. Pairwise commutativity of cyclotomic Gaudin Hamiltonians (`cyclotomicGaudinOp_comm`,
   `cyclotomicGaudinOp_comm_of_isPrimitiveRoot`, Theorem `\ref{thm VY}`), deduced from
   `qkzMonodromyOp_comm` via the `ε → 0` expansion (Appendix A.4, L2271--2332).
-/

namespace Papers.arxiv_2609_17742

public section

open Filter
open scoped BigOperators Topology

/-! ### Part 1: Classical Twist, Trigonometric and Cyclotomic Gaudin Hamiltonians -/

section ClassicalGaudinOps
variable {n : ℕ}

/-- Classical diagonal twist operator acting on basis vector `f^{\vec r}` by `ϑ^{r_m}`,
representing `ϑ^{(Λ_m - h^{(m)}) / 2}` (Appendix A.2, L2193; Appendix A.4, L2314). -/
noncomputable def classicalTwistOp (Λ : Fin n → ℂ) (ϑ : ℂ) (r : ℕ) (m : Fin n) :
    Module.End ℂ (ClassicalWeightSpace Λ r) :=
  (classicalWeightSpaceBasis Λ r).constr ℂ fun idx ↦
    ϑ ^ (idx.1 m) • classicalWeightSpaceBasis Λ r idx

theorem classicalTwistOp_def (Λ : Fin n → ℂ) (ϑ : ℂ) (r : ℕ) (m : Fin n) :
    classicalTwistOp Λ ϑ r m = (classicalWeightSpaceBasis Λ r).constr ℂ fun idx ↦
      ϑ ^ (idx.1 m) • classicalWeightSpaceBasis Λ r idx := by rfl

@[simp] theorem classicalTwistOp_basis_apply (Λ : Fin n → ℂ) (ϑ : ℂ) (r : ℕ) (m : Fin n)
    (idx : WeightIdx n r) :
    classicalTwistOp Λ ϑ r m (classicalWeightSpaceBasis Λ r idx) =
      ϑ ^ (idx.1 m) • classicalWeightSpaceBasis Λ r idx := by
  rw [classicalTwistOp, Module.Basis.constr_basis]

theorem classicalTwistOp_mul (Λ : Fin n → ℂ) (ϑ₁ ϑ₂ : ℂ) (r : ℕ) (m : Fin n) :
    classicalTwistOp Λ ϑ₁ r m * classicalTwistOp Λ ϑ₂ r m = classicalTwistOp Λ (ϑ₁ * ϑ₂) r m := by
  apply (classicalWeightSpaceBasis Λ r).ext; intro idx
  simp [mul_apply_eq_comp, smul_smul, mul_pow, mul_comm]

@[simp] theorem classicalTwistOp_one (Λ : Fin n → ℂ) (r : ℕ) (m : Fin n) :
    classicalTwistOp Λ 1 r m = 1 := by
  apply (classicalWeightSpaceBasis Λ r).ext; intro idx; simp

theorem classicalTwistOp_pow (Λ : Fin n → ℂ) (ϑ : ℂ) (r : ℕ) (m : Fin n) (j : ℕ) :
    classicalTwistOp Λ ϑ r m ^ j = classicalTwistOp Λ (ϑ ^ j) r m := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ih, classicalTwistOp_mul, pow_succ]

theorem classicalTwistOp_comm (Λ : Fin n → ℂ) (ϑ₁ ϑ₂ : ℂ) (r : ℕ) (l m : Fin n) :
    classicalTwistOp Λ ϑ₁ r l * classicalTwistOp Λ ϑ₂ r m =
      classicalTwistOp Λ ϑ₂ r m * classicalTwistOp Λ ϑ₁ r l := by
  apply (classicalWeightSpaceBasis Λ r).ext; intro idx
  simp [mul_apply_eq_comp, smul_smul, mul_comm]

/-- Classical Cartan shift operator `h^{(m)} - Λ_m` acting on basis vector `f^{\vec r}` by
`-2 r_m` (Appendix A.2, L2178; Appendix A.4, L2319). -/
noncomputable def classicalCartanShiftOp (Λ : Fin n → ℂ) (r : ℕ) (m : Fin n) :
    Module.End ℂ (ClassicalWeightSpace Λ r) :=
  (classicalWeightSpaceBasis Λ r).constr ℂ fun idx ↦
    (-(2 * (idx.1 m : ℂ))) • classicalWeightSpaceBasis Λ r idx

theorem classicalCartanShiftOp_def (Λ : Fin n → ℂ) (r : ℕ) (m : Fin n) :
    classicalCartanShiftOp Λ r m = (classicalWeightSpaceBasis Λ r).constr ℂ fun idx ↦
      (-(2 * (idx.1 m : ℂ))) • classicalWeightSpaceBasis Λ r idx := by rfl

@[simp] theorem classicalCartanShiftOp_basis_apply (Λ : Fin n → ℂ) (r : ℕ) (m : Fin n)
    (idx : WeightIdx n r) :
    classicalCartanShiftOp Λ r m (classicalWeightSpaceBasis Λ r idx) =
      (-(2 * (idx.1 m : ℂ))) • classicalWeightSpaceBasis Λ r idx := by
  rw [classicalCartanShiftOp, Module.Basis.constr_basis]

theorem classicalCartanShiftOp_comm_twistOp (Λ : Fin n → ℂ) (ϑ : ℂ) (r : ℕ) (l m : Fin n) :
    classicalCartanShiftOp Λ r l * classicalTwistOp Λ ϑ r m =
      classicalTwistOp Λ ϑ r m * classicalCartanShiftOp Λ r l := by
  apply (classicalWeightSpaceBasis Λ r).ext; intro idx
  simp [mul_apply_eq_comp, smul_smul, mul_comm]

/-- Site-indexed classical `r`-matrix `\Omega_{\Lambda_m, \Lambda_i}^{(m, i)}(x)` extended by
`0` on the diagonal (Appendix A.2, L2172--2179). -/
noncomputable def classicalRMatrixSite (Λ : Fin n → ℂ) (r : ℕ) (m i : Fin n) (x : ℂ) :
    Module.End ℂ (ClassicalWeightSpace Λ r) :=
  if h : m ≠ i then classicalRMatrixOnWeight Λ r m i h x else 0

theorem classicalRMatrixSite_of_ne (Λ : Fin n → ℂ) (r : ℕ) {m i : Fin n} (h : m ≠ i) (x : ℂ) :
    classicalRMatrixSite Λ r m i x = classicalRMatrixOnWeight Λ r m i h x := by
  simp [classicalRMatrixSite, h]

/-- Trigonometric Gaudin Hamiltonian `H_m(z)` on `ClassicalWeightSpace Λ r` with twist
parameter `μ_tw` (Appendix A.2, L2178--2180). -/
noncomputable def trigGaudinOp (Λ : Fin n → ℂ) (μ_tw : ℂ) (r : ℕ) (m : Fin n) (z : Fin n → ℂ) :
    Module.End ℂ (ClassicalWeightSpace Λ r) :=
  μ_tw • classicalCartanShiftOp Λ r m +
    ∑ i ∈ Finset.univ.erase m, classicalRMatrixSite Λ r m i (z m / z i)

theorem trigGaudinOp_def (Λ : Fin n → ℂ) (μ_tw : ℂ) (r : ℕ) (m : Fin n) (z : Fin n → ℂ) :
    trigGaudinOp Λ μ_tw r m z = μ_tw • classicalCartanShiftOp Λ r m +
      ∑ i ∈ Finset.univ.erase m, classicalRMatrixSite Λ r m i (z m / z i) := by rfl

/-- Twist shift operator `T_m` acting on `End (ClassicalWeightSpace Λ r)`-valued functions by
`(T_m * X)(z) = ϑ^{h^{(m)} / 2} X(p z_m) ϑ^{-h^{(m)} / 2} = ϑ^{-r_m} X(p z_m) ϑ^{r_m}`
(Appendix A.2, L2190--2193). -/
noncomputable def gaudinTwistOp (Λ : Fin n → ℂ) (ϑ p : ℂ) (r : ℕ) (m : Fin n)
    (X : (Fin n → ℂ) → Module.End ℂ (ClassicalWeightSpace Λ r)) (z : Fin n → ℂ) :
    Module.End ℂ (ClassicalWeightSpace Λ r) :=
  classicalTwistOp Λ ϑ⁻¹ r m * X (mulShift z m p) * classicalTwistOp Λ ϑ r m

theorem gaudinTwistOp_def (Λ : Fin n → ℂ) (ϑ p : ℂ) (r : ℕ) (m : Fin n)
    (X : (Fin n → ℂ) → Module.End ℂ (ClassicalWeightSpace Λ r)) (z : Fin n → ℂ) :
    gaudinTwistOp Λ ϑ p r m X z =
      classicalTwistOp Λ ϑ⁻¹ r m * X (mulShift z m p) * classicalTwistOp Λ ϑ r m := by rfl

/-- Closed form of the `j`-fold iterate of `gaudinTwistOp`. -/
theorem gaudinTwistOp_iterate (Λ : Fin n → ℂ) (ϑ p : ℂ) (r : ℕ) (m : Fin n)
    (X : (Fin n → ℂ) → Module.End ℂ (ClassicalWeightSpace Λ r)) (j : ℕ) (z : Fin n → ℂ) :
    (gaudinTwistOp Λ ϑ p r m)^[j] X z =
      classicalTwistOp Λ (ϑ⁻¹ ^ j) r m * X (mulShift z m (p ^ j)) *
        classicalTwistOp Λ (ϑ ^ j) r m := by
  induction j generalizing z with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', gaudinTwistOp_def, ih, mulShift_mulShift_same, ← mul_assoc,
      ← mul_assoc, classicalTwistOp_mul, mul_assoc, classicalTwistOp_mul, ← pow_succ',
      ← pow_succ', ← pow_succ]

theorem gaudinTwistOp_iterate_add (Λ : Fin n → ℂ) (ϑ p : ℂ) (r : ℕ) (m : Fin n)
    (X Y : (Fin n → ℂ) → Module.End ℂ (ClassicalWeightSpace Λ r)) (j : ℕ) (z : Fin n → ℂ) :
    (gaudinTwistOp Λ ϑ p r m)^[j] (fun w ↦ X w + Y w) z =
      (gaudinTwistOp Λ ϑ p r m)^[j] X z + (gaudinTwistOp Λ ϑ p r m)^[j] Y z := by
  simp only [gaudinTwistOp_iterate, mul_add, add_mul]

theorem gaudinTwistOp_iterate_sum {ι : Type*} (Λ : Fin n → ℂ) (ϑ p : ℂ) (r : ℕ) (m : Fin n)
    (s : Finset ι) (F : ι → (Fin n → ℂ) → Module.End ℂ (ClassicalWeightSpace Λ r)) (j : ℕ)
    (z : Fin n → ℂ) :
    (gaudinTwistOp Λ ϑ p r m)^[j] (fun w ↦ ∑ i ∈ s, F i w) z =
      ∑ i ∈ s, (gaudinTwistOp Λ ϑ p r m)^[j] (F i) z := by
  simp only [gaudinTwistOp_iterate, Finset.mul_sum, Finset.sum_mul]

theorem gaudinTwistOp_iterate_pow_one (Λ : Fin n → ℂ) {ϑ p : ℂ} {k : ℕ}
    (hp : p ^ k = 1) (hϑ : ϑ ^ k = 1) (r : ℕ) (m : Fin n)
    (X : (Fin n → ℂ) → Module.End ℂ (ClassicalWeightSpace Λ r)) (z : Fin n → ℂ) :
    (gaudinTwistOp Λ ϑ p r m)^[k] X z = X z := by
  rw [gaudinTwistOp_iterate, inv_pow, hϑ, inv_one, hp, mulShift_one, classicalTwistOp_one,
    one_mul, mul_one]

/-- First-order qKZ operator coefficient `X_m(z)` in
`K_m(z) = ϑ^{(Λ_m - h^{(m)}) / 2}(1 + 2 ε X_m(z) + o(ε))`
(Appendix A.4, L2314, eq. `\eqref{Xm}` at L2317--2322). -/
noncomputable def gaudinXOp (Λ : Fin n → ℂ) (ϑ μ_tw p : ℂ) (r : ℕ) (m : Fin n) (z : Fin n → ℂ) :
    Module.End ℂ (ClassicalWeightSpace Λ r) :=
  μ_tw • classicalCartanShiftOp Λ r m +
    (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < m),
      gaudinTwistOp Λ ϑ p r m (fun w ↦ classicalRMatrixSite Λ r m i (w m / w i)) z) +
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ m < j), classicalRMatrixSite Λ r m j (z m / z j)

theorem gaudinXOp_def (Λ : Fin n → ℂ) (ϑ μ_tw p : ℂ) (r : ℕ) (m : Fin n) (z : Fin n → ℂ) :
    gaudinXOp Λ ϑ μ_tw p r m z = μ_tw • classicalCartanShiftOp Λ r m +
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < m),
        gaudinTwistOp Λ ϑ p r m (fun w ↦ classicalRMatrixSite Λ r m i (w m / w i)) z) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ m < j),
        classicalRMatrixSite Λ r m j (z m / z j) := by rfl

/-- Cyclotomic Gaudin Hamiltonian `\tilde X_m(z) = ∑_{j=0}^{k-1} (T_m^j * H_m)(z)` on
`ClassicalWeightSpace Λ r` (Appendix A.2, eq. `\eqref{Xmt2}`, L2198--2200). -/
noncomputable def cyclotomicGaudinOp (Λ : Fin n → ℂ) (ϑ μ_tw p : ℂ) (k r : ℕ)
    (m : Fin n) (z : Fin n → ℂ) : Module.End ℂ (ClassicalWeightSpace Λ r) :=
  ∑ j ∈ Finset.range k, (gaudinTwistOp Λ ϑ p r m)^[j] (trigGaudinOp Λ μ_tw r m) z

theorem cyclotomicGaudinOp_def (Λ : Fin n → ℂ) (ϑ μ_tw p : ℂ) (k r : ℕ) (m : Fin n)
    (z : Fin n → ℂ) :
    cyclotomicGaudinOp Λ ϑ μ_tw p k r m z =
      ∑ j ∈ Finset.range k, (gaudinTwistOp Λ ϑ p r m)^[j] (trigGaudinOp Λ μ_tw r m) z := by rfl

private theorem sum_range_iterate_shift_group {α : Type*} [AddCommGroup α] {f : α → α} {x : α}
    {k : ℕ} (hfk : f^[k] x = x) :
    ∑ j ∈ Finset.range k, f^[j] (f x) = ∑ j ∈ Finset.range k, f^[j] x := by
  have h1 : ∑ j ∈ Finset.range k, f^[j] (f x) = ∑ j ∈ Finset.range k, f^[j + 1] x :=
    Finset.sum_congr rfl fun j _ ↦ (Function.iterate_succ_apply f j x).symm
  rw [h1]
  have hsucc := Finset.sum_range_succ (fun j ↦ f^[j] x) k
  have hsucc' := Finset.sum_range_succ' (fun j ↦ f^[j] x) k
  rw [Function.iterate_zero_apply] at hsucc'; rw [hfk] at hsucc
  exact add_right_cancel (hsucc'.symm.trans hsucc)

/-- When `p ^ k = 1` and `ϑ ^ k = 1`, the `k`-step `T_m`-orbit sum of `gaudinXOp` equals
`cyclotomicGaudinOp`. -/
theorem sum_gaudinTwistOp_gaudinXOp_eq_cyclotomicGaudinOp (Λ : Fin n → ℂ) {ϑ μ_tw p : ℂ} {k : ℕ}
    (hp : p ^ k = 1) (hϑ : ϑ ^ k = 1) (r : ℕ) (m : Fin n) (z : Fin n → ℂ) :
    ∑ j ∈ Finset.range k, (gaudinTwistOp Λ ϑ p r m)^[j] (gaudinXOp Λ ϑ μ_tw p r m) z =
      cyclotomicGaudinOp Λ ϑ μ_tw p k r m z := by
  have hsplit : trigGaudinOp Λ μ_tw r m = fun w ↦
      (μ_tw • classicalCartanShiftOp Λ r m +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < m),
          classicalRMatrixSite Λ r m i (w m / w i)) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ m < j),
          classicalRMatrixSite Λ r m j (w m / w j) := funext fun w ↦ by
    rw [trigGaudinOp_def, add_assoc]; congr 1
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_gt h1 h2)]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext i; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_filter, true_and, ne_iff_lt_or_gt]
  have hX : gaudinXOp Λ ϑ μ_tw p r m = fun w ↦
      (μ_tw • classicalCartanShiftOp Λ r m +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < m),
          gaudinTwistOp Λ ϑ p r m (fun u ↦ classicalRMatrixSite Λ r m i (u m / u i)) w) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ m < j),
          classicalRMatrixSite Λ r m j (w m / w j) := rfl
  rw [cyclotomicGaudinOp_def, hsplit, hX]
  simp only [gaudinTwistOp_iterate_add, gaudinTwistOp_iterate_sum, Finset.sum_add_distrib]
  congr 1; congr 1
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range k)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hper : (gaudinTwistOp Λ ϑ p r m)^[k] (fun w ↦ classicalRMatrixSite Λ r m i (w m / w i)) =
      fun w ↦ classicalRMatrixSite Λ r m i (w m / w i) :=
    funext fun w ↦ gaudinTwistOp_iterate_pow_one Λ hp hϑ r m _ w
  simpa only [Finset.sum_apply] using
    congrFun (sum_range_iterate_shift_group (f := gaudinTwistOp Λ ϑ p r m) hper) z

end ClassicalGaudinOps

/-! ### Part 2: Coordinate-Space qKZ Operators and Monodromy CLMs -/

section QKZCLM
variable {n : ℕ}

/-- Coordinate-space diagonal twist CLM multiplying coordinate `idx` by `κ ^ (idx.1 m)`. -/
noncomputable def twistOpCLM (κ : ℂ) (r : ℕ) (m : Fin n) :
    (WeightIdx n r → ℂ) →L[ℂ] (WeightIdx n r → ℂ) :=
  Module.End.toContinuousLinearMap (WeightIdx n r → ℂ)
    { toFun := fun v idx ↦ κ ^ (idx.1 m) * v idx
      map_add' := fun u v ↦ by ext idx; simp [mul_add]
      map_smul' := fun c v ↦ by ext idx; simp [mul_left_comm] }

theorem twistOpCLM_apply_single (κ : ℂ) (r : ℕ) (m : Fin n) (idx idx' : WeightIdx n r) :
    twistOpCLM κ r m (Pi.single idx (1 : ℂ)) idx' =
      if idx' = idx then κ ^ (idx.1 m) else 0 := by
  change κ ^ (idx'.1 m) * (Pi.single idx (1 : ℂ) : WeightIdx n r → ℂ) idx' = _
  rw [Pi.single_apply]; split_ifs with h
  · subst h; simp
  · simp

private theorem clm_eq_of_apply_single {r : ℕ}
    {A B : (WeightIdx n r → ℂ) →L[ℂ] (WeightIdx n r → ℂ)}
    (h : ∀ idx idx', A (Pi.single idx (1 : ℂ)) idx' = B (Pi.single idx (1 : ℂ)) idx') : A = B := by
  ext v idx'
  have hv : v = ∑ idx : WeightIdx n r, v idx • Pi.single idx (1 : ℂ) := by
    ext j; simp [Pi.single_apply]
  rw [hv, map_sum, map_sum, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h idx idx']

theorem quantumEndToCLM_twistOp {q : ℂ} {μ : Fin n → ℂ} (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0)
    (κ : ℂ) (r : ℕ) (m : Fin n) :
    quantumEndToCLM hq hμ r (twistOp hq hμ κ r m) = twistOpCLM κ r m :=
  clm_eq_of_apply_single fun idx idx' ↦ by
    rw [quantumEndToCLM_apply_single, twistOp_basis_apply, map_smul, Module.Basis.repr_self,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, twistOpCLM_apply_single]
    rcases eq_or_ne idx' idx with rfl | h
    · simp
    · simp [h, h.symm]

theorem classicalEndToCLM_classicalTwistOp (Λ : Fin n → ℂ) (ϑ : ℂ) (r : ℕ) (m : Fin n) :
    classicalEndToCLM Λ r (classicalTwistOp Λ ϑ r m) = twistOpCLM ϑ r m :=
  clm_eq_of_apply_single fun idx idx' ↦ by
    rw [classicalEndToCLM_apply_single, classicalTwistOp_basis_apply, map_smul,
      Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
      twistOpCLM_apply_single]
    rcases eq_or_ne idx' idx with rfl | h
    · simp
    · simp [h, h.symm]

/-- Coordinate-space partial left `R`-matrix product for `qkzOpCLM`. -/
noncomputable def qkzLeftProdCLMUpto (q : ℂ) (μ : Fin n → ℂ) (p : ℂ) (r : ℕ) (m : Fin n)
    (z : Fin n → ℂ) : ℕ → ((WeightIdx n r → ℂ) →L[ℂ] (WeightIdx n r → ℂ))
  | 0 => 1
  | s + 1 => if hs : s < m.1 then
      let j : Fin n := ⟨s, lt_trans hs m.isLt⟩
      rMatrixOnWeightCLM q μ r m j
        (fun h ↦ by have := congrArg Fin.val h; dsimp [j] at this; omega) (p * z m / z j) *
        qkzLeftProdCLMUpto q μ p r m z s
    else qkzLeftProdCLMUpto q μ p r m z s

/-- Coordinate-space left `R`-matrix product for `qkzOpCLM`. -/
noncomputable def qkzLeftProdCLM (q : ℂ) (μ : Fin n → ℂ) (p : ℂ) (r : ℕ) (m : Fin n)
    (z : Fin n → ℂ) : (WeightIdx n r → ℂ) →L[ℂ] (WeightIdx n r → ℂ) :=
  qkzLeftProdCLMUpto q μ p r m z m.1

/-- Coordinate-space partial right `R`-matrix product for `qkzOpCLM`. -/
noncomputable def qkzRightProdCLMUpto (q : ℂ) (μ : Fin n → ℂ) (r : ℕ) (m : Fin n) (z : Fin n → ℂ) :
    ℕ → ((WeightIdx n r → ℂ) →L[ℂ] (WeightIdx n r → ℂ))
  | 0 => 1
  | d + 1 => if hd : m.1 + 1 + d < n then
      let j : Fin n := ⟨m.1 + 1 + d, hd⟩
      rMatrixOnWeightCLM q μ r m j
        (fun h ↦ by have := congrArg Fin.val h; dsimp [j] at this; omega) (z m / z j) *
        qkzRightProdCLMUpto q μ r m z d
    else qkzRightProdCLMUpto q μ r m z d

/-- Coordinate-space right `R`-matrix product for `qkzOpCLM`. -/
noncomputable def qkzRightProdCLM (q : ℂ) (μ : Fin n → ℂ) (r : ℕ) (m : Fin n) (z : Fin n → ℂ) :
    (WeightIdx n r → ℂ) →L[ℂ] (WeightIdx n r → ℂ) :=
  qkzRightProdCLMUpto q μ r m z (n - (m.1 + 1))

/-- Coordinate-space trigonometric qKZ operator `K_m(z)` on `WeightIdx n r → ℂ`. -/
noncomputable def qkzOpCLM (q : ℂ) (μ : Fin n → ℂ) (κ p : ℂ) (r : ℕ) (m : Fin n) (z : Fin n → ℂ) :
    (WeightIdx n r → ℂ) →L[ℂ] (WeightIdx n r → ℂ) :=
  qkzLeftProdCLM q μ p r m z * twistOpCLM κ r m * qkzRightProdCLM q μ r m z

theorem qkzOpCLM_def (q : ℂ) (μ : Fin n → ℂ) (κ p : ℂ) (r : ℕ) (m : Fin n) (z : Fin n → ℂ) :
    qkzOpCLM q μ κ p r m z =
      qkzLeftProdCLM q μ p r m z * twistOpCLM κ r m * qkzRightProdCLM q μ r m z := by rfl

/-- Coordinate-space `k`-step qKZ monodromy operator `\tilde K_m(z)` on `WeightIdx n r → ℂ`. -/
noncomputable def qkzMonodromyCLM (q : ℂ) (μ : Fin n → ℂ) (κ p : ℂ) :
    ℕ → (r : ℕ) → Fin n → (Fin n → ℂ) → ((WeightIdx n r → ℂ) →L[ℂ] (WeightIdx n r → ℂ))
  | 0, _, _, _ => 1
  | k + 1, r, m, z =>
      qkzOpCLM q μ κ p r m (mulShift z m (p ^ k)) * qkzMonodromyCLM q μ κ p k r m z

@[simp] theorem qkzMonodromyCLM_zero (q : ℂ) (μ : Fin n → ℂ) (κ p : ℂ) (r : ℕ) (m : Fin n)
    (z : Fin n → ℂ) : qkzMonodromyCLM q μ κ p 0 r m z = 1 := by rfl

@[simp] theorem qkzMonodromyCLM_succ (q : ℂ) (μ : Fin n → ℂ) (κ p : ℂ) (k r : ℕ) (m : Fin n)
    (z : Fin n → ℂ) : qkzMonodromyCLM q μ κ p (k + 1) r m z =
      qkzOpCLM q μ κ p r m (mulShift z m (p ^ k)) * qkzMonodromyCLM q μ κ p k r m z := by rfl

private theorem quantumEndToCLM_qkzLeftProdUpto {q : ℂ} {μ : Fin n → ℂ} (hq : q ≠ 0)
    (hμ : ∀ j, μ j ≠ 0) (p : ℂ) (r : ℕ) (m : Fin n) (z : Fin n → ℂ) {s : ℕ} (hs : s ≤ m.1) :
    quantumEndToCLM hq hμ r (qkzLeftProdUpto hq hμ p r m z s) =
      qkzLeftProdCLMUpto q μ p r m z s := by
  induction s with
  | zero => simp [qkzLeftProdCLMUpto]
  | succ s ih =>
    have hslt : s < m.1 := Nat.lt_of_succ_le hs
    rw [qkzLeftProdUpto_succ_of_lt hq hμ p r m z hslt, map_mul, quantumEndToCLM_rMatrixOnWeight,
      ih (le_of_lt hslt)]
    simp [qkzLeftProdCLMUpto, hslt]

private theorem quantumEndToCLM_qkzRightProdUpto {q : ℂ} {μ : Fin n → ℂ} (hq : q ≠ 0)
    (hμ : ∀ j, μ j ≠ 0) (r : ℕ) (m : Fin n) (z : Fin n → ℂ) {d : ℕ} (hd : m.1 + 1 + d ≤ n) :
    quantumEndToCLM hq hμ r (qkzRightProdUpto hq hμ r m z d) =
      qkzRightProdCLMUpto q μ r m z d := by
  induction d with
  | zero => simp [qkzRightProdCLMUpto]
  | succ d ih =>
    have hdlt : m.1 + 1 + d < n := by omega
    rw [qkzRightProdUpto_succ_of_lt hq hμ r m z hdlt, map_mul, quantumEndToCLM_rMatrixOnWeight,
      ih (by omega)]
    simp [qkzRightProdCLMUpto, hdlt]

/-- Bridge between `quantumEndToCLM (qkzOp ...)` and `qkzOpCLM`. -/
theorem quantumEndToCLM_qkzOp {q : ℂ} {μ : Fin n → ℂ} (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0)
    (κ p : ℂ) (r : ℕ) (m : Fin n) (z : Fin n → ℂ) :
    quantumEndToCLM hq hμ r (qkzOp hq hμ κ p r m z) = qkzOpCLM q μ κ p r m z := by
  rw [qkzOp_def, qkzOpCLM_def, map_mul, map_mul, qkzLeftProd_def, qkzRightProd_def,
    quantumEndToCLM_qkzLeftProdUpto hq hμ p r m z le_rfl, quantumEndToCLM_twistOp,
    quantumEndToCLM_qkzRightProdUpto hq hμ r m z (by omega)]
  rfl

/-- Bridge between `quantumEndToCLM (qkzMonodromyOp ...)` and `qkzMonodromyCLM`. -/
theorem quantumEndToCLM_qkzMonodromyOp {q : ℂ} {μ : Fin n → ℂ} (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0)
    (κ p : ℂ) (k r : ℕ) (m : Fin n) (z : Fin n → ℂ) :
    quantumEndToCLM hq hμ r (qkzMonodromyOp hq hμ κ p k r m z) =
      qkzMonodromyCLM q μ κ p k r m z := by
  induction k with
  | zero => simp
  | succ k ih => rw [qkzMonodromyOp_succ, qkzMonodromyCLM_succ, map_mul, quantumEndToCLM_qkzOp, ih]

end QKZCLM

/-! ### Part 3: Semiclassical Expansions of `qkzOpCLM` and `qkzMonodromyCLM` -/

section QKZSemiclassical
variable {n : ℕ}

private theorem hasDerivAt_clm_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : ℂ → E →L[ℂ] E} {f' g' : E →L[ℂ] E} {x : ℂ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun ε ↦ f ε * g ε) (f' * g x + f x * g') x := by
  simpa [ContinuousLinearMap.mul_def] using hf.clm_comp hg

private theorem hasDerivAt_twistOpCLM_one_sub (Λ : Fin n → ℂ) (ϑ μ_tw : ℂ) (r : ℕ) (m : Fin n) :
    HasDerivAt (fun ε : ℂ ↦ twistOpCLM (ϑ * (1 - 4 * μ_tw * ε)) r m)
      ((2 : ℂ) • classicalEndToCLM Λ r
        (classicalTwistOp Λ ϑ r m * (μ_tw • classicalCartanShiftOp Λ r m))) 0 := by
  let P (idx : WeightIdx n r) : (WeightIdx n r → ℂ) →L[ℂ] (WeightIdx n r → ℂ) :=
    Module.End.toContinuousLinearMap (WeightIdx n r → ℂ)
      { toFun := fun v ↦ v idx • Pi.single idx (1 : ℂ)
        map_add' := fun u v ↦ by simp [add_smul]
        map_smul' := fun c v ↦ by simp [smul_smul] }
  have hP : ∀ idx u j, P idx (Pi.single u (1 : ℂ)) j = if j = idx ∧ u = idx then 1 else 0 :=
    fun idx u j ↦ by
      change (Pi.single u (1 : ℂ) : WeightIdx n r → ℂ) idx *
        (Pi.single idx (1 : ℂ) : WeightIdx n r → ℂ) j = _
      rw [Pi.single_apply, Pi.single_apply]
      by_cases h1 : j = idx <;> by_cases h2 : u = idx
      · subst h1; subst h2; simp
      · simp [h1, h2, Ne.symm h2]
      · simp [h1, h2]
      · simp [h1, h2]
  have hT_eq : ∀ κ : ℂ, twistOpCLM κ r m = ∑ idx : WeightIdx n r, (κ ^ (idx.1 m)) • P idx :=
    fun κ ↦ clm_eq_of_apply_single fun u j ↦ by
      simp only [twistOpCLM_apply_single, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, hP]
      rw [Finset.sum_eq_single u (fun idx _ hne ↦ by simp [Ne.symm hne])
        (fun h ↦ absurd (Finset.mem_univ u) h)]
      by_cases h : j = u <;> simp [h]
  have hD_eq : (2 : ℂ) • classicalEndToCLM Λ r
      (classicalTwistOp Λ ϑ r m * (μ_tw • classicalCartanShiftOp Λ r m)) =
      ∑ idx : WeightIdx n r, (ϑ ^ (idx.1 m) * (-(4 * (idx.1 m : ℂ) * μ_tw))) • P idx :=
    clm_eq_of_apply_single fun u j ↦ by
      rw [smul_apply, Pi.smul_apply, smul_eq_mul,
        classicalEndToCLM_apply_single, mul_apply_eq_comp, LinearMap.smul_apply,
        classicalCartanShiftOp_basis_apply, smul_smul, map_smul, classicalTwistOp_basis_apply,
        smul_smul, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
        smul_eq_mul]
      simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        hP]
      rw [Finset.sum_eq_single u (fun idx _ hne ↦ by simp [Ne.symm hne])
        (fun h ↦ absurd (Finset.mem_univ u) h)]
      by_cases h : j = u
      · subst h; simp; ring
      · simp [h, Ne.symm h]
  rw [show (fun ε : ℂ ↦ twistOpCLM (ϑ * (1 - 4 * μ_tw * ε)) r m) =
      fun ε ↦ ∑ idx : WeightIdx n r, ((ϑ * (1 - 4 * μ_tw * ε)) ^ (idx.1 m)) • P idx from
      funext fun ε ↦ hT_eq _, hD_eq]
  refine HasDerivAt.fun_sum fun idx _ ↦ HasDerivAt.smul_const ?_ (P idx)
  have hlin : HasDerivAt (fun ε : ℂ ↦ 1 - 4 * μ_tw * ε) (-(4 * μ_tw)) 0 := by
    convert ((hasDerivAt_id (0 : ℂ)).const_mul (4 * μ_tw)).const_sub 1 using 1
    · ext ε; dsimp [id]
    · ring
  have hpow : HasDerivAt (fun ε : ℂ ↦ (1 - 4 * μ_tw * ε) ^ (idx.1 m))
      ((idx.1 m : ℂ) * (-(4 * μ_tw))) 0 := by
    simpa [mul_comm] using hlin.fun_pow (idx.1 m)
  have hmul : HasDerivAt (fun ε : ℂ ↦ ϑ ^ (idx.1 m) * (1 - 4 * μ_tw * ε) ^ (idx.1 m))
      (ϑ ^ (idx.1 m) * (-(4 * (idx.1 m : ℂ) * μ_tw))) 0 := by
    convert hpow.const_mul (ϑ ^ (idx.1 m)) using 1; ring
  exact hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ mul_pow ϑ _ _)

private theorem qkzLeftProdCLMUpto_at_zero (p : ℂ) (r : ℕ) (m : Fin n) (z : Fin n → ℂ) {s : ℕ}
    (hs : s ≤ m.1) (hsep : ∀ i : Fin n, i.1 < s → p * z m / z i ≠ 1) :
    qkzLeftProdCLMUpto 1 (fun _ ↦ 1) p r m z s = 1 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have hslt : s < m.1 := Nat.lt_of_succ_le hs
    simp only [qkzLeftProdCLMUpto, hslt, ↓reduceDIte]
    rw [rMatrixOnWeightCLM_one_one r m ⟨s, lt_trans hslt m.isLt⟩ _ (hsep _ (Nat.lt_succ_self s)),
      ih (le_of_lt hslt) (fun i hi ↦ hsep i (Nat.lt_succ_of_lt hi)), one_mul]

private theorem qkzRightProdCLMUpto_at_zero (r : ℕ) (m : Fin n) (z : Fin n → ℂ) {d : ℕ}
    (hd : m.1 + 1 + d ≤ n) (hsep : ∀ j : Fin n, m.1 < j.1 → j.1 < m.1 + 1 + d → z m / z j ≠ 1) :
    qkzRightProdCLMUpto 1 (fun _ ↦ 1) r m z d = 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hdlt : m.1 + 1 + d < n := by omega
    simp only [qkzRightProdCLMUpto, hdlt, ↓reduceDIte]
    rw [rMatrixOnWeightCLM_one_one r m ⟨m.1 + 1 + d, hdlt⟩ _
        (hsep ⟨m.1 + 1 + d, hdlt⟩ (by dsimp; omega) (by dsimp; omega)),
      ih (by omega) (fun j h1 h2 ↦ hsep j h1 (by omega)), one_mul]

/-- Value of `qkzOpCLM` at `ε = 0` (`q = 1, μ = 1, κ = ϑ`). -/
theorem qkzOpCLM_at_zero (Λ : Fin n → ℂ) (ϑ p : ℂ) (r : ℕ) (m : Fin n) (z : Fin n → ℂ)
    (hL : ∀ i : Fin n, i < m → p * z m / z i ≠ 1)
    (hR : ∀ j : Fin n, m < j → z m / z j ≠ 1) :
    qkzOpCLM 1 (fun _ ↦ 1) ϑ p r m z = classicalEndToCLM Λ r (classicalTwistOp Λ ϑ r m) := by
  rw [qkzOpCLM_def, qkzLeftProdCLM, qkzRightProdCLM,
    qkzLeftProdCLMUpto_at_zero p r m z le_rfl (fun i hi ↦ hL i hi),
    qkzRightProdCLMUpto_at_zero r m z (by omega) (fun j h1 _ ↦ hR j h1),
    one_mul, mul_one, classicalEndToCLM_classicalTwistOp]

private theorem hasDerivAt_qkzLeftProdCLMUpto (Λ : Fin n → ℂ) (p : ℂ) (r : ℕ) (m : Fin n)
    (z : Fin n → ℂ) {s : ℕ} (hs : s ≤ m.1) (hsep : ∀ i : Fin n, i.1 < s → p * z m / z i ≠ 1) :
    HasDerivAt (fun ε : ℂ ↦ qkzLeftProdCLMUpto (1 - ε) (fun j ↦ (1 - ε) ^ Λ j) p r m z s)
      ((2 : ℂ) • classicalEndToCLM Λ r (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < s),
        classicalRMatrixSite Λ r m i (p * z m / z i))) 0 := by
  induction s with
  | zero =>
    have hempty : Finset.univ.filter (fun i : Fin n ↦ i.1 < 0) = ∅ := by ext i; simp
    rw [hempty, Finset.sum_empty, map_zero, smul_zero]
    exact hasDerivAt_const (0 : ℂ) (1 : (WeightIdx n r → ℂ) →L[ℂ] (WeightIdx n r → ℂ))
  | succ s ih =>
    have hslt : s < m.1 := Nat.lt_of_succ_le hs
    let j0 : Fin n := ⟨s, lt_trans hslt m.isLt⟩
    have hmj0 : m ≠ j0 := fun h ↦ by have := congrArg Fin.val h; dsimp [j0] at this; omega
    rw [show (fun ε : ℂ ↦ qkzLeftProdCLMUpto (1 - ε) (fun j ↦ (1 - ε) ^ Λ j) p r m z (s + 1)) =
        fun ε ↦ rMatrixOnWeightCLM (1 - ε) (fun j ↦ (1 - ε) ^ Λ j) r m j0 hmj0 (p * z m / z j0) *
          qkzLeftProdCLMUpto (1 - ε) (fun j ↦ (1 - ε) ^ Λ j) p r m z s from
      funext fun ε ↦ by simp [qkzLeftProdCLMUpto, hslt, j0]]
    have hval1 : rMatrixOnWeightCLM (1 - 0) (fun j ↦ (1 - 0) ^ Λ j) r m j0 hmj0 (p * z m / z j0) =
        1 := by simpa using rMatrixOnWeightCLM_one_one r m j0 hmj0 (hsep j0 (Nat.lt_succ_self s))
    have hval2 : qkzLeftProdCLMUpto (1 - 0) (fun j ↦ (1 - 0) ^ Λ j) p r m z s = 1 := by
      simpa using qkzLeftProdCLMUpto_at_zero p r m z (le_of_lt hslt)
        (fun i hi ↦ hsep i (Nat.lt_succ_of_lt hi))
    convert hasDerivAt_clm_mul
      (hasDerivAt_rMatrixOnWeightCLM_one_sub Λ r m j0 hmj0 (hsep j0 (Nat.lt_succ_self s)))
      (ih (le_of_lt hslt) (fun i hi ↦ hsep i (Nat.lt_succ_of_lt hi))) using 1
    rw [hval1, hval2, mul_one, one_mul, ← smul_add, ← map_add]; congr 2
    have hfilt : Finset.univ.filter (fun i : Fin n ↦ i.1 < s + 1) =
        insert j0 (Finset.univ.filter (fun i : Fin n ↦ i.1 < s)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, j0]; omega
    rw [hfilt, Finset.sum_insert (by simp [j0]), classicalRMatrixSite_of_ne Λ r hmj0]

private theorem hasDerivAt_qkzRightProdCLMUpto (Λ : Fin n → ℂ) (r : ℕ) (m : Fin n)
    (z : Fin n → ℂ) {d : ℕ} (hd : m.1 + 1 + d ≤ n)
    (hsep : ∀ j : Fin n, m.1 < j.1 → j.1 < m.1 + 1 + d → z m / z j ≠ 1) :
    HasDerivAt (fun ε : ℂ ↦ qkzRightProdCLMUpto (1 - ε) (fun j ↦ (1 - ε) ^ Λ j) r m z d)
      ((2 : ℂ) • classicalEndToCLM Λ r
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ m.1 < j.1 ∧ j.1 < m.1 + 1 + d),
          classicalRMatrixSite Λ r m j (z m / z j))) 0 := by
  induction d with
  | zero =>
    have hempty : Finset.univ.filter (fun j : Fin n ↦ m.1 < j.1 ∧ j.1 < m.1 + 1 + 0) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; omega
    rw [hempty, Finset.sum_empty, map_zero, smul_zero]
    exact hasDerivAt_const (0 : ℂ) (1 : (WeightIdx n r → ℂ) →L[ℂ] (WeightIdx n r → ℂ))
  | succ d ih =>
    have hdlt : m.1 + 1 + d < n := by omega
    let j0 : Fin n := ⟨m.1 + 1 + d, hdlt⟩
    have hmj0 : m ≠ j0 := fun h ↦ by have := congrArg Fin.val h; dsimp [j0] at this; omega
    have hsep0 : z m / z j0 ≠ 1 := hsep j0 (by dsimp [j0]; omega) (by dsimp [j0]; omega)
    rw [show (fun ε : ℂ ↦ qkzRightProdCLMUpto (1 - ε) (fun j ↦ (1 - ε) ^ Λ j) r m z (d + 1)) =
        fun ε ↦ rMatrixOnWeightCLM (1 - ε) (fun j ↦ (1 - ε) ^ Λ j) r m j0 hmj0 (z m / z j0) *
          qkzRightProdCLMUpto (1 - ε) (fun j ↦ (1 - ε) ^ Λ j) r m z d from
      funext fun ε ↦ by simp [qkzRightProdCLMUpto, hdlt, j0]]
    have hval1 : rMatrixOnWeightCLM (1 - 0) (fun j ↦ (1 - 0) ^ Λ j) r m j0 hmj0 (z m / z j0) = 1 :=
      by simpa using rMatrixOnWeightCLM_one_one r m j0 hmj0 hsep0
    have hval2 : qkzRightProdCLMUpto (1 - 0) (fun j ↦ (1 - 0) ^ Λ j) r m z d = 1 := by
      simpa using qkzRightProdCLMUpto_at_zero r m z (by omega) (fun j h1 h2 ↦ hsep j h1 (by omega))
    convert hasDerivAt_clm_mul (hasDerivAt_rMatrixOnWeightCLM_one_sub Λ r m j0 hmj0 hsep0)
      (ih (by omega) (fun j h1 h2 ↦ hsep j h1 (by omega))) using 1
    rw [hval1, hval2, mul_one, one_mul, ← smul_add, ← map_add]; congr 2
    have hfilt : Finset.univ.filter (fun j : Fin n ↦ m.1 < j.1 ∧ j.1 < m.1 + 1 + (d + 1)) =
        insert j0 (Finset.univ.filter (fun j : Fin n ↦ m.1 < j.1 ∧ j.1 < m.1 + 1 + d)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, j0]; omega
    rw [hfilt, Finset.sum_insert (by simp [j0]), classicalRMatrixSite_of_ne Λ r hmj0]

/-- First-order semiclassical expansion of `qkzOpCLM` at `ε = 0` for `κ = ϑ(1 - 4 μ_tw ε)`:
`K_m(z) = ϑ^{(Λ_m - h^{(m)}) / 2}(1 + 2 ε X_m(z) + o(ε))` (Appendix A.4, L2310--2322). -/
theorem hasDerivAt_qkzOpCLM (Λ : Fin n → ℂ) {ϑ : ℂ} (hϑ : ϑ ≠ 0) (μ_tw p : ℂ) (r : ℕ)
    (m : Fin n) (z : Fin n → ℂ)
    (hL : ∀ i : Fin n, i < m → p * z m / z i ≠ 1)
    (hR : ∀ j : Fin n, m < j → z m / z j ≠ 1) :
    HasDerivAt
      (fun ε : ℂ ↦
        qkzOpCLM (1 - ε) (fun j ↦ (1 - ε) ^ Λ j) (ϑ * (1 - 4 * μ_tw * ε)) p r m z)
      ((2 : ℂ) • classicalEndToCLM Λ r (classicalTwistOp Λ ϑ r m * gaudinXOp Λ ϑ μ_tw p r m z))
      0 := by
  have hdL := hasDerivAt_qkzLeftProdCLMUpto Λ p r m z le_rfl (fun i hi ↦ hL i hi)
  have hdT := hasDerivAt_twistOpCLM_one_sub Λ ϑ μ_tw r m
  have hdR := hasDerivAt_qkzRightProdCLMUpto Λ r m z (by omega : m.1 + 1 + (n - (m.1 + 1)) ≤ n)
    (fun j h1 _ ↦ hR j h1)
  have hL0 : qkzLeftProdCLMUpto (1 - 0) (fun j ↦ (1 - 0) ^ Λ j) p r m z m.1 = 1 := by
    simpa using qkzLeftProdCLMUpto_at_zero p r m z le_rfl (fun i hi ↦ hL i hi)
  have hT0 : twistOpCLM (ϑ * (1 - 4 * μ_tw * 0)) r m =
      classicalEndToCLM Λ r (classicalTwistOp Λ ϑ r m) := by
    simpa using (classicalEndToCLM_classicalTwistOp Λ ϑ r m).symm
  have hR0 : qkzRightProdCLMUpto (1 - 0) (fun j ↦ (1 - 0) ^ Λ j) r m z (n - (m.1 + 1)) = 1 := by
    simpa using qkzRightProdCLMUpto_at_zero r m z (by omega) (fun j h1 _ ↦ hR j h1)
  simp_rw [qkzOpCLM_def, qkzLeftProdCLM, qkzRightProdCLM]
  convert hasDerivAt_clm_mul (hasDerivAt_clm_mul hdL hdT) hdR using 1
  simp only [hL0, hT0, hR0, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, ← smul_add,
    ← map_mul, ← map_add]
  congr 2; rw [gaudinXOp_def, mul_add, mul_add]
  have hleft_eq : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m.1),
        classicalRMatrixSite Λ r m i (p * z m / z i)) * classicalTwistOp Λ ϑ r m =
      classicalTwistOp Λ ϑ r m * ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < m),
        gaudinTwistOp Λ ϑ p r m (fun w ↦ classicalRMatrixSite Λ r m i (w m / w i)) z := by
    rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i < m := (Finset.mem_filter.mp hi).2
    rw [gaudinTwistOp_def, ← mul_assoc, ← mul_assoc, classicalTwistOp_mul, mul_inv_cancel₀ hϑ,
      classicalTwistOp_one, one_mul, mulShift_same, mulShift_ne z (ne_of_lt him)]
  have hright_eq : Finset.univ.filter (fun j : Fin n ↦ m.1 < j.1 ∧ j.1 < m.1 + 1 + (n - (m.1 + 1)))
      = Finset.univ.filter (fun j : Fin n ↦ m < j) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; have := j.2; omega
  rw [hleft_eq, hright_eq, mul_smul_comm]; abel

private theorem qkzMonodromyCLM_at_zero_aux (Λ : Fin n → ℂ) (ϑ p : ℂ) (r : ℕ) (m : Fin n)
    (z : Fin n → ℂ) (j : ℕ)
    (hL : ∀ c < j, ∀ i : Fin n, i < m → p ^ (c + 1) * z m / z i ≠ 1)
    (hR : ∀ c < j, ∀ i : Fin n, m < i → p ^ c * z m / z i ≠ 1) :
    qkzMonodromyCLM 1 (fun _ ↦ 1) ϑ p j r m z =
      classicalEndToCLM Λ r (classicalTwistOp Λ (ϑ ^ j) r m) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [qkzMonodromyCLM_succ,
      qkzOpCLM_at_zero Λ ϑ p r m (mulShift z m (p ^ j))
        (fun i hi ↦ by
          rw [mulShift_same, mulShift_ne z (ne_of_lt hi), ← mul_assoc, ← pow_succ']
          exact hL j (Nat.lt_succ_self j) i hi)
        (fun i hi ↦ by
          rw [mulShift_same, mulShift_ne z (ne_of_gt hi)]; exact hR j (Nat.lt_succ_self j) i hi),
      ih (fun c hc ↦ hL c (Nat.lt_succ_of_lt hc)) (fun c hc ↦ hR c (Nat.lt_succ_of_lt hc)),
      ← map_mul, classicalTwistOp_mul, pow_succ']

private theorem hasDerivAt_qkzMonodromyCLM_aux (Λ : Fin n → ℂ) {ϑ : ℂ} (hϑ : ϑ ≠ 0)
    (μ_tw p : ℂ) (r : ℕ) (m : Fin n) (z : Fin n → ℂ) (j : ℕ)
    (hL : ∀ c < j, ∀ i : Fin n, i < m → p ^ (c + 1) * z m / z i ≠ 1)
    (hR : ∀ c < j, ∀ i : Fin n, m < i → p ^ c * z m / z i ≠ 1) :
    HasDerivAt
      (fun ε : ℂ ↦
        qkzMonodromyCLM (1 - ε) (fun i ↦ (1 - ε) ^ Λ i) (ϑ * (1 - 4 * μ_tw * ε)) p j r m z)
      ((2 : ℂ) • classicalEndToCLM Λ r (classicalTwistOp Λ (ϑ ^ j) r m *
        ∑ c ∈ Finset.range j, (gaudinTwistOp Λ ϑ p r m)^[c] (gaudinXOp Λ ϑ μ_tw p r m) z)) 0 := by
  induction j with
  | zero =>
    simp only [qkzMonodromyCLM_zero, pow_zero, classicalTwistOp_one, Finset.range_zero,
      Finset.sum_empty, mul_zero, map_zero, smul_zero]
    exact hasDerivAt_const (0 : ℂ) (1 : (WeightIdx n r → ℂ) →L[ℂ] (WeightIdx n r → ℂ))
  | succ j ih =>
    have hL' : ∀ i : Fin n, i < m →
        p * mulShift z m (p ^ j) m / mulShift z m (p ^ j) i ≠ 1 := fun i hi ↦ by
      rw [mulShift_same, mulShift_ne z (ne_of_lt hi), ← mul_assoc, ← pow_succ']
      exact hL j (Nat.lt_succ_self j) i hi
    have hR' : ∀ i : Fin n, m < i →
        mulShift z m (p ^ j) m / mulShift z m (p ^ j) i ≠ 1 := fun i hi ↦ by
      rw [mulShift_same, mulShift_ne z (ne_of_gt hi)]; exact hR j (Nat.lt_succ_self j) i hi
    have hK0 : qkzOpCLM (1 - 0) (fun i ↦ (1 - 0) ^ Λ i) (ϑ * (1 - 4 * μ_tw * 0)) p r m
        (mulShift z m (p ^ j)) = classicalEndToCLM Λ r (classicalTwistOp Λ ϑ r m) := by
      simpa using qkzOpCLM_at_zero Λ ϑ p r m (mulShift z m (p ^ j)) hL' hR'
    have hM0 : qkzMonodromyCLM (1 - 0) (fun i ↦ (1 - 0) ^ Λ i) (ϑ * (1 - 4 * μ_tw * 0)) p j r m z
        = classicalEndToCLM Λ r (classicalTwistOp Λ (ϑ ^ j) r m) := by
      simpa using qkzMonodromyCLM_at_zero_aux Λ ϑ p r m z j
        (fun c hc ↦ hL c (Nat.lt_succ_of_lt hc)) (fun c hc ↦ hR c (Nat.lt_succ_of_lt hc))
    simp_rw [qkzMonodromyCLM_succ]
    convert hasDerivAt_clm_mul
      (hasDerivAt_qkzOpCLM Λ hϑ μ_tw p r m (mulShift z m (p ^ j)) hL' hR')
      (ih (fun c hc ↦ hL c (Nat.lt_succ_of_lt hc)) (fun c hc ↦ hR c (Nat.lt_succ_of_lt hc))) using 1
    rw [hK0, hM0, smul_mul_assoc, mul_smul_comm, ← smul_add, ← map_mul, ← map_mul, ← map_add]
    congr 2
    rw [Finset.sum_range_succ, mul_add, add_comm, gaudinTwistOp_iterate]
    have hcancel : ϑ ^ (j + 1) * ϑ⁻¹ ^ j = ϑ := by
      rw [pow_succ', mul_assoc, ← mul_pow, mul_inv_cancel₀ hϑ, one_pow, mul_one]
    congr 1
    · rw [← mul_assoc, ← mul_assoc, classicalTwistOp_mul, hcancel]
    · rw [← mul_assoc, classicalTwistOp_mul, pow_succ']

private theorem sep_of_pow_one {p : ℂ} {k : ℕ} (hp : p ^ k = 1) {z : Fin n → ℂ}
    (hz0 : ∀ i, z i ≠ 0) {m : Fin n}
    (hsep : ∀ i : Fin n, i ≠ m → ∀ c ∈ Finset.range k, p ^ c * z m ≠ z i) :
    (∀ c < k, ∀ i : Fin n, i < m → p ^ (c + 1) * z m / z i ≠ 1) ∧
    (∀ c < k, ∀ i : Fin n, m < i → p ^ c * z m / z i ≠ 1) := by
  refine ⟨fun c hc i hi hdiv ↦ ?_, fun c hc i hi hdiv ↦
    hsep i (ne_of_gt hi) c (Finset.mem_range.mpr hc) ((div_eq_one_iff_eq (hz0 i)).mp hdiv)⟩
  have heq : p ^ (c + 1) * z m = z i := (div_eq_one_iff_eq (hz0 i)).mp hdiv
  by_cases hck : c + 1 < k
  · exact hsep i (ne_of_lt hi) (c + 1) (Finset.mem_range.mpr hck) heq
  · have hceq : c + 1 = k := by omega
    rw [hceq, hp] at heq
    exact hsep i (ne_of_lt hi) 0 (Finset.mem_range.mpr (by omega)) (by simpa using heq)

/-- At `ε = 0`, the `k`-step qKZ monodromy operator equals the identity when `p ^ k = 1` and
`ϑ ^ k = 1`. -/
theorem qkzMonodromyCLM_at_zero (Λ : Fin n → ℂ) {ϑ p : ℂ} {k : ℕ}
    (hp : p ^ k = 1) (hϑ : ϑ ^ k = 1) (r : ℕ) (m : Fin n) {z : Fin n → ℂ} (hz0 : ∀ i, z i ≠ 0)
    (hsep : ∀ i : Fin n, i ≠ m → ∀ c ∈ Finset.range k, p ^ c * z m ≠ z i) :
    qkzMonodromyCLM 1 (fun _ ↦ 1) ϑ p k r m z = 1 := by
  have ⟨hL, hR⟩ := sep_of_pow_one hp hz0 hsep
  rw [qkzMonodromyCLM_at_zero_aux Λ ϑ p r m z k hL hR, hϑ, classicalTwistOp_one, map_one]

/-- First-order semiclassical expansion of the `k`-step qKZ monodromy operator for
`κ = ϑ(1 - 4 μ_tw ε)`: `\tilde K_m(z) = 1 + 2 ε \tilde X_m(z) + o(ε)`
(Appendix A.4, L2327). -/
theorem hasDerivAt_qkzMonodromyCLM (Λ : Fin n → ℂ) {ϑ : ℂ} (μ_tw : ℂ) {p : ℂ} {k : ℕ}
    (hp : p ^ k = 1) (hϑ : ϑ ^ k = 1) (r : ℕ) (m : Fin n) {z : Fin n → ℂ} (hz0 : ∀ i, z i ≠ 0)
    (hsep : ∀ i : Fin n, i ≠ m → ∀ c ∈ Finset.range k, p ^ c * z m ≠ z i) :
    HasDerivAt
      (fun ε : ℂ ↦
        qkzMonodromyCLM (1 - ε) (fun i ↦ (1 - ε) ^ Λ i) (ϑ * (1 - 4 * μ_tw * ε)) p k r m z)
      ((2 : ℂ) • classicalEndToCLM Λ r (cyclotomicGaudinOp Λ ϑ μ_tw p k r m z)) 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [qkzMonodromyCLM_zero, cyclotomicGaudinOp_def, Finset.range_zero, Finset.sum_empty,
      map_zero, smul_zero]
    exact hasDerivAt_const (0 : ℂ) (1 : (WeightIdx n r → ℂ) →L[ℂ] (WeightIdx n r → ℂ))
  · have hϑ0 : ϑ ≠ 0 := by rintro rfl; simp [zero_pow hk] at hϑ
    have ⟨hL, hR⟩ := sep_of_pow_one hp hz0 hsep
    have h := hasDerivAt_qkzMonodromyCLM_aux Λ hϑ0 μ_tw p r m z k hL hR
    rwa [hϑ, classicalTwistOp_one, one_mul,
      sum_gaudinTwistOp_gaudinXOp_eq_cyclotomicGaudinOp Λ hp hϑ r m z] at h

end QKZSemiclassical

/-! ### Part 4: Commutativity of Cyclotomic Gaudin Hamiltonians -/

section CyclotomicGaudinCommProof
variable {n : ℕ}

private theorem zpow_eq_pow_emod_of_pow_one {p : ℂ} {k : ℕ} (hp : p ^ k = 1) (hk : k ≠ 0)
    (c : ℤ) : p ^ c = p ^ (c % (k : ℤ)).toNat := by
  have hp0 : p ≠ 0 := by rintro rfl; simp [zero_pow hk] at hp
  have hkpos : (0 : ℤ) < (k : ℤ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have hmod_nn : 0 ≤ c % (k : ℤ) := Int.emod_nonneg c (ne_of_gt hkpos)
  conv_lhs => rw [← Int.mul_ediv_add_emod c (k : ℤ)]
  rw [zpow_add₀ hp0, zpow_mul, zpow_natCast, hp, one_zpow, one_mul, ← zpow_natCast,
    Int.toNat_of_nonneg hmod_nn]

private theorem continuousAt_rMatrixDenom_one_sub (Λ₁ Λ₂ x : ℂ) (r : ℕ) :
    ContinuousAt (fun ε : ℂ ↦ rMatrixDenom (1 - ε) ((1 - ε) ^ Λ₁) ((1 - ε) ^ Λ₂) x r) 0 := by
  have hcpow : ∀ Λ : ℂ, ContinuousAt (fun ε : ℂ ↦ (1 - ε) ^ Λ) 0 := fun Λ ↦ by
    have h1 : HasDerivAt (fun ε : ℂ ↦ 1 - ε) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_sub 1
    exact (h1.cpow_const (c := Λ) (by simp [Complex.mem_slitPlane_iff])).continuousAt
  induction r with
  | zero => simp only [rMatrixDenom_zero]; exact continuousAt_const
  | succ r ih =>
    rw [show (fun ε : ℂ ↦ rMatrixDenom (1 - ε) ((1 - ε) ^ Λ₁) ((1 - ε) ^ Λ₂) x (r + 1)) =
        fun ε ↦ rMatrixDenom (1 - ε) ((1 - ε) ^ Λ₁) ((1 - ε) ^ Λ₂) x r *
          ((1 - ε) ^ Λ₁ * (1 - ε) ^ Λ₂ - ((1 - ε) ^ 2) ^ r * x) from
      funext fun ε ↦ rMatrixDenom_succ _ _ _ _ _]
    exact ih.mul (((hcpow Λ₁).mul (hcpow Λ₂)).sub
      ((((continuousAt_const.sub continuousAt_id).pow 2).pow r).mul continuousAt_const))

/-- For `p ^ k = 1` (`k ≠ 0`) and separated nonzero spectral parameters `z`, the point `z` lies in
`qkzDomain (1 - ε) (fun j ↦ (1 - ε) ^ Λ j) p r` for all sufficiently small `ε`. -/
theorem eventually_mem_qkzDomain (Λ : Fin n → ℂ) {p : ℂ} {k : ℕ}
    (hp : p ^ k = 1) (hk : k ≠ 0) (r : ℕ) {z : Fin n → ℂ} (hz0 : ∀ i, z i ≠ 0)
    (hsep : ∀ i j : Fin n, i ≠ j → ∀ c ∈ Finset.range k, p ^ c * z i ≠ z j) :
    ∀ᶠ ε : ℂ in 𝓝 0, (1 - ε ≠ 0) ∧ (∀ j : Fin n, (1 - ε) ^ Λ j ≠ 0) ∧
      z ∈ qkzDomain (1 - ε) (fun j ↦ (1 - ε) ^ Λ j) p r := by
  have h1 : ∀ᶠ ε : ℂ in 𝓝 (0 : ℂ), 1 - ε ≠ 0 :=
    (continuousAt_const.sub continuousAt_id).eventually_ne (by norm_num : (1 - (0 : ℂ)) ≠ 0)
  have hden : ∀ (i j : Fin n), i ≠ j → ∀ c : Fin k, ∀ᶠ ε : ℂ in 𝓝 (0 : ℂ),
      rMatrixDenom (1 - ε) ((1 - ε) ^ Λ i) ((1 - ε) ^ Λ j) (p ^ c.1 * z i / z j) r ≠ 0 :=
    fun i j hij c ↦ by
      refine (continuousAt_rMatrixDenom_one_sub (Λ i) (Λ j) (p ^ c.1 * z i / z j) r).eventually_ne
        ?_
      rw [sub_zero, Complex.one_cpow, Complex.one_cpow, rMatrixDenom_def]
      have hne1 : p ^ c.1 * z i / z j ≠ 1 := fun h ↦
        hsep i j hij c.1 (Finset.mem_range.mpr c.2) ((div_eq_one_iff_eq (hz0 j)).mp h)
      simpa using pow_ne_zero r (sub_ne_zero.mpr hne1.symm)
  have hall : ∀ᶠ ε : ℂ in 𝓝 (0 : ℂ), ∀ (i j : Fin n), ∀ c : Fin k, i ≠ j →
      rMatrixDenom (1 - ε) ((1 - ε) ^ Λ i) ((1 - ε) ^ Λ j) (p ^ c.1 * z i / z j) r ≠ 0 :=
    Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦
      Filter.eventually_all.mpr fun c ↦ by
        by_cases hij : i ≠ j
        · exact (hden i j hij c).mono fun _ h _ ↦ h
        · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hij
  filter_upwards [h1, hall] with ε h1ε hallε
  refine ⟨h1ε, fun j ↦ ?_, hz0, fun i j hij c ↦ ?_⟩
  · rw [Complex.cpow_def_of_ne_zero h1ε]; exact Complex.exp_ne_zero _
  · rw [zpow_eq_pow_emod_of_pow_one hp hk c]
    have hkpos : (0 : ℤ) < (k : ℤ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hlt : (c % (k : ℤ)).toNat < k := by
      have := Int.emod_lt_of_pos c hkpos; have := Int.emod_nonneg c (ne_of_gt hkpos); omega
    exact hallε i j ⟨(c % (k : ℤ)).toNat, hlt⟩ hij

/-- Pairwise commutativity of the cyclotomic Gaudin Hamiltonians
`[\tilde X_l(z), \tilde X_m(z)] = 0` on `ClassicalWeightSpace Λ r` (Theorem `\ref{thm VY}`,
eq. `\eqref{VY c}`, L2203--2211), deduced from qKZ monodromy commutativity via `q = 1 - ε → 1`
(Appendix A.4, L2330--2332). -/
theorem cyclotomicGaudinOp_comm (Λ : Fin n → ℂ) (ϑ μ_tw p : ℂ) (k r : ℕ)
    (hp : p ^ k = 1) (hϑ : ϑ ^ k = 1) {z : Fin n → ℂ} (hz0 : ∀ i, z i ≠ 0)
    (hsep : ∀ i j : Fin n, i ≠ j → ∀ c ∈ Finset.range k, p ^ c * z i ≠ z j) (l m : Fin n) :
    cyclotomicGaudinOp Λ ϑ μ_tw p k r l z * cyclotomicGaudinOp Λ ϑ μ_tw p k r m z =
      cyclotomicGaudinOp Λ ϑ μ_tw p k r m z * cyclotomicGaudinOp Λ ϑ μ_tw p k r l z := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [cyclotomicGaudinOp]
  · have hp0 : p ≠ 0 := by rintro rfl; simp [zero_pow hk] at hp
    have hsep_l : ∀ i : Fin n, i ≠ l → ∀ c ∈ Finset.range k, p ^ c * z l ≠ z i :=
      fun i hi ↦ hsep l i hi.symm
    have hsep_m : ∀ i : Fin n, i ≠ m → ∀ c ∈ Finset.range k, p ^ c * z m ≠ z i :=
      fun i hi ↦ hsep m i hi.symm
    let Ml : ℂ → (WeightIdx n r → ℂ) →L[ℂ] (WeightIdx n r → ℂ) := fun ε ↦
      qkzMonodromyCLM (1 - ε) (fun i ↦ (1 - ε) ^ Λ i) (ϑ * (1 - 4 * μ_tw * ε)) p k r l z
    let Mm : ℂ → (WeightIdx n r → ℂ) →L[ℂ] (WeightIdx n r → ℂ) := fun ε ↦
      qkzMonodromyCLM (1 - ε) (fun i ↦ (1 - ε) ^ Λ i) (ϑ * (1 - 4 * μ_tw * ε)) p k r m z
    let Xl := classicalEndToCLM Λ r (cyclotomicGaudinOp Λ ϑ μ_tw p k r l z)
    let Xm := classicalEndToCLM Λ r (cyclotomicGaudinOp Λ ϑ μ_tw p k r m z)
    have hMl0 := qkzMonodromyCLM_at_zero Λ hp hϑ r l hz0 hsep_l
    have hMm0 := qkzMonodromyCLM_at_zero Λ hp hϑ r m hz0 hsep_m
    have htl : Tendsto (fun ε : ℂ ↦ ε⁻¹ • (Ml ε - 1)) (𝓝[≠] 0) (𝓝 ((2 : ℂ) • Xl)) := by
      have h := (hasDerivAt_qkzMonodromyCLM Λ μ_tw hp hϑ r l hz0 hsep_l).tendsto_slope_zero
      simpa only [Ml, Xl, zero_add, sub_zero, Complex.one_cpow, mul_zero, mul_one, hMl0] using h
    have htm : Tendsto (fun ε : ℂ ↦ ε⁻¹ • (Mm ε - 1)) (𝓝[≠] 0) (𝓝 ((2 : ℂ) • Xm)) := by
      have h := (hasDerivAt_qkzMonodromyCLM Λ μ_tw hp hϑ r m hz0 hsep_m).tendsto_slope_zero
      simpa only [Mm, Xm, zero_add, sub_zero, Complex.one_cpow, mul_zero, mul_one, hMm0] using h
    have hcomm : ∀ᶠ ε : ℂ in 𝓝[≠] 0, Ml ε * Mm ε = Mm ε * Ml ε := by
      filter_upwards [nhdsWithin_le_nhds (eventually_mem_qkzDomain Λ hp hk r hz0 hsep)] with
        ε ⟨hq, hμ, hz⟩
      dsimp only [Ml, Mm]
      rw [← quantumEndToCLM_qkzMonodromyOp hq hμ, ← quantumEndToCLM_qkzMonodromyOp hq hμ,
        ← map_mul, ← map_mul,
        qkzMonodromyOp_comm hq hμ (ϑ * (1 - 4 * μ_tw * ε)) hp0 hp r l m hz]
    have hneBot : (𝓝[≠] (0 : ℂ)).NeBot := by
      rw [nhdsWithin_neBot]; intro s hs; rcases Metric.mem_nhds_iff.mp hs with ⟨δ, hδ, hball⟩
      refine ⟨((δ / 2 : ℝ) : ℂ), hball ?_, by simp [ne_of_gt hδ]⟩
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    have hCLM2 : ((2 : ℂ) • Xl) * ((2 : ℂ) • Xm) = ((2 : ℂ) • Xm) * ((2 : ℂ) • Xl) := by
      refine tendsto_nhds_unique ((htl.mul htm).congr' ?_) (htm.mul htl)
      filter_upwards [hcomm] with ε hε
      rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm]; congr 2
      simp only [sub_mul, mul_sub, one_mul, mul_one, hε]; abel
    have hCLM : Xl * Xm = Xm * Xl := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
        at hCLM2
      exact (smul_right_inj (by norm_num : (2 : ℂ) * 2 ≠ 0)).mp hCLM2
    exact (classicalEndToCLM Λ r).injective (by simpa [Xl, Xm, map_mul] using hCLM)

/-- Specialization of `cyclotomicGaudinOp_comm` to a primitive `k`-th root of unity `p`. -/
theorem cyclotomicGaudinOp_comm_of_isPrimitiveRoot (Λ : Fin n → ℂ) (ϑ μ_tw p : ℂ) (k r : ℕ)
    (hp : IsPrimitiveRoot p k) (hϑ : ϑ ^ k = 1) {z : Fin n → ℂ} (hz0 : ∀ i, z i ≠ 0)
    (hsep : ∀ i j : Fin n, i ≠ j → ∀ c ∈ Finset.range k, p ^ c * z i ≠ z j) (l m : Fin n) :
    cyclotomicGaudinOp Λ ϑ μ_tw p k r l z * cyclotomicGaudinOp Λ ϑ μ_tw p k r m z =
      cyclotomicGaudinOp Λ ϑ μ_tw p k r m z * cyclotomicGaudinOp Λ ϑ μ_tw p k r l z :=
  cyclotomicGaudinOp_comm Λ ϑ μ_tw p k r hp.pow_eq_one hϑ hz0 hsep l m

end CyclotomicGaudinCommProof

end

end Papers.arxiv_2609_17742
