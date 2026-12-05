module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sangjin Lee, Sangkook Choi, "qSHIFT: An
   Adaptive Sampling Protocol for Higher-Order Quantum Simulation", arXiv:2604.26263,
   https://arxiv.org/abs/2604.26263. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Algebra.AlgState
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Algebra.Exponential

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for qSHIFT Quantum Simulation

Defines the core mathematical objects for the qSHIFT protocol from Sangjin Lee and Sangkook Choi,
*"qSHIFT: An Adaptive Sampling Protocol for Higher-Order Quantum Simulation"* (`arXiv:2604.26263`):
decomposed Hamiltonians `H = ∑ i, h_i H_i` with `h_i > 0` and self-adjoint terms `H_i`, unitary
time evolution `exp(-i t H)`, Heisenberg conjugation `U† Q U`, nested commutators `[A, B]_n`,
Hilbert-space expectation values `⟨ψ | U† Q U | ψ⟩` (bridged to `Cslib.Quantum.AlgState.vector`),
the Hadamard/Baker–Campbell–Hausdorff expansion `e^{i t H} Q e^{-i t H} = ∑' (i t)^n / n! [H, Q]_n`,
explicit exponential Taylor remainder bounds, and finite quasi-probability normalization and
variance.

## Main definitions

* `Papers.arxiv_2604_26263.nestedCommutator`: `n`-fold nested commutator `[A, B]_n`.
* `Papers.arxiv_2604_26263.adCLM`: bounded adjoint derivation `B ↦ A B - B A`.
* `Papers.arxiv_2604_26263.heisenbergConj`: Heisenberg conjugation `U† Q U`.
* `Papers.arxiv_2604_26263.expUnitaryOp`: unitary time evolution `exp(-i t H)`.
* `Papers.arxiv_2604_26263.HamiltonianSum`: Hamiltonian decomposition `H = ∑ h_i H_i`.
* `Papers.arxiv_2604_26263.expectVal`: Hilbert-space expectation `⟨ψ | Q | ψ⟩`.
* `Papers.arxiv_2604_26263.quasiProbNorm`, `quasiProbDist`, `quasiProbSign`:
  quasi-probability normalization `Z(p) = ∑ |p_s|`, `q_s = |p_s| / Z(p)`, and `sign(p_s)`.
* `Papers.arxiv_2604_26263.finiteExpect`, `finiteVariance`: finite ensemble expectation and
  variance.

## Main results

* `Papers.arxiv_2604_26263.heisenbergConj_expUnitaryOp_eq_exp_ad`:
  `e^{i t H} Q e^{-i t H} = exp(i t ad_H)(Q)`.
* `Papers.arxiv_2604_26263.heisenbergConj_expUnitaryOp_tsum`:
  Hadamard nested-commutator series expansion (`main.tex:424`).
* `Papers.arxiv_2604_26263.norm_exp_sub_partialSum_le`:
  explicit Taylor remainder bound for `NormedSpace.exp`.
-/

public section

namespace Papers.arxiv_2604_26263

open scoped BigOperators ComplexConjugate

/-! ### Nested commutators and bounded adjoint derivation -/

/-- The `n`-fold nested commutator `[a, b]_n`, with `[a, b]_0 = b` and
`[a, b]_{n+1} = a * [a, b]_n - [a, b]_n * a` (`main.tex:427–428`). -/
def nestedCommutator {A : Type*} [Ring A] (a b : A) : ℕ → A
  | 0 => b
  | n + 1 => a * nestedCommutator a b n - nestedCommutator a b n * a

@[simp]
theorem nestedCommutator_zero {A : Type*} [Ring A] (a b : A) :
    nestedCommutator a b 0 = b := by
  rfl

@[simp]
theorem nestedCommutator_succ {A : Type*} [Ring A] (a b : A) (n : ℕ) :
    nestedCommutator a b (n + 1) = a * nestedCommutator a b n - nestedCommutator a b n * a := by
  rfl

theorem nestedCommutator_one {A : Type*} [Ring A] (a b : A) :
    nestedCommutator a b 1 = a * b - b * a := by
  rfl

theorem nestedCommutator_add_right {A : Type*} [Ring A] (a b c : A) (n : ℕ) :
    nestedCommutator a (b + c) n = nestedCommutator a b n + nestedCommutator a c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [nestedCommutator_succ, ih, mul_add, add_mul]
    abel

theorem nestedCommutator_smul_right {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (r : R) (a b : A) (n : ℕ) :
    nestedCommutator a (r • b) n = r • nestedCommutator a b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [nestedCommutator_succ, ih, mul_smul_comm, smul_mul_assoc, smul_sub]

theorem nestedCommutator_smul_left {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (r : R) (a b : A) (n : ℕ) :
    nestedCommutator (r • a) b n = (r ^ n) • nestedCommutator a b n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [nestedCommutator_succ, ih, smul_mul_assoc, mul_smul_comm, pow_succ', smul_smul]
    rw [mul_comm (r ^ n) r, ← smul_sub]

theorem nestedCommutator_zero_right {A : Type*} [Ring A] (a : A) (n : ℕ) :
    nestedCommutator a 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [nestedCommutator_succ, ih]

theorem nestedCommutator_sum_right {A ι : Type*} [Ring A] (a : A) (s : Finset ι)
    (f : ι → A) (n : ℕ) :
    nestedCommutator a (∑ i ∈ s, f i) n = ∑ i ∈ s, nestedCommutator a (f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nestedCommutator_zero_right]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, nestedCommutator_add_right, ih, Finset.sum_insert hi]

theorem norm_nestedCommutator_le {A : Type*} [NormedRing A] (a b : A) (n : ℕ) :
    ‖nestedCommutator a b n‖ ≤ (2 * ‖a‖) ^ n * ‖b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      ‖a * nestedCommutator a b n - nestedCommutator a b n * a‖
          ≤ ‖a * nestedCommutator a b n‖ + ‖nestedCommutator a b n * a‖ := norm_sub_le _ _
      _ ≤ ‖a‖ * ‖nestedCommutator a b n‖ + ‖nestedCommutator a b n‖ * ‖a‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = 2 * ‖a‖ * ‖nestedCommutator a b n‖ := by ring
      _ ≤ 2 * ‖a‖ * ((2 * ‖a‖) ^ n * ‖b‖) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (2 * ‖a‖) ^ (n + 1) * ‖b‖ := by ring

/-- Left multiplication as a continuous `ℂ`-linear operator on a complex normed ring. -/
noncomputable def mulLeftCLM {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (a : A) :
    A →L[ℂ] A :=
  ContinuousLinearMap.mul ℂ A a

/-- Right multiplication as a continuous `ℂ`-linear operator on a complex normed ring. -/
noncomputable def mulRightCLM {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (a : A) :
    A →L[ℂ] A :=
  (ContinuousLinearMap.mul ℂ A).flip a

@[simp]
theorem mulLeftCLM_apply {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (a b : A) :
    mulLeftCLM a b = a * b := by
  rfl

@[simp]
theorem mulRightCLM_apply {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (a b : A) :
    mulRightCLM a b = b * a := by
  rfl

theorem mulLeftCLM_pow_apply {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (a b : A) (n : ℕ) :
    ((mulLeftCLM a) ^ n) b = a ^ n * b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change mulLeftCLM a (((mulLeftCLM a) ^ n) b) = _
    rw [mulLeftCLM_apply, ih, pow_succ', mul_assoc]

theorem mulRightCLM_pow_apply {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (a b : A) (n : ℕ) :
    ((mulRightCLM a) ^ n) b = b * a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change mulRightCLM a (((mulRightCLM a) ^ n) b) = _
    rw [mulRightCLM_apply, ih, pow_succ, mul_assoc]

theorem commute_mulLeftCLM_mulRightCLM {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (a c : A) : Commute (mulLeftCLM a) (mulRightCLM c) := by
  ext b
  simp [mul_assoc]

/-- The bounded adjoint derivation `ad_a : b ↦ a * b - b * a` on a complex normed ring. -/
noncomputable def adCLM {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (a : A) : A →L[ℂ] A :=
  mulLeftCLM a - mulRightCLM a

@[simp]
theorem adCLM_apply {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (a b : A) :
    adCLM a b = a * b - b * a := by
  rfl

@[simp]
theorem adCLM_zero {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] :
    adCLM (0 : A) = 0 := by
  ext b
  simp [adCLM_apply]

theorem adCLM_add {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (a c : A) :
    adCLM (a + c) = adCLM a + adCLM c := by
  ext b
  simp only [adCLM_apply, add_apply, add_mul, mul_add]
  abel

theorem adCLM_smul {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (c : ℂ) (a : A) :
    adCLM (c • a) = c • adCLM a := by
  ext b
  simp [adCLM_apply, smul_sub]

theorem adCLM_sum {A ι : Type*} [NormedRing A] [NormedAlgebra ℂ A] (s : Finset ι) (f : ι → A) :
    adCLM (∑ i ∈ s, f i) = ∑ i ∈ s, adCLM (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext b
    simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, adCLM_add, ih, Finset.sum_insert hi]

theorem adCLM_pow_apply {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (a b : A) (n : ℕ) :
    ((adCLM a) ^ n) b = nestedCommutator a b n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change adCLM a (((adCLM a) ^ n) b) = _
    rw [adCLM_apply, ih, nestedCommutator_succ]

theorem norm_adCLM_le {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (a : A) :
    ‖adCLM a‖ ≤ 2 * ‖a‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b ↦ ?_
  calc
    ‖adCLM a b‖ = ‖a * b - b * a‖ := rfl
    _ ≤ ‖a * b‖ + ‖b * a‖ := norm_sub_le _ _
    _ ≤ ‖a‖ * ‖b‖ + ‖b‖ * ‖a‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖a‖ * ‖b‖ := by ring

/-! ### Heisenberg conjugation, unitary exponentials, and Hadamard expansion -/

/-- Heisenberg-picture conjugation `U† Q U` (`main.tex:79`). -/
def heisenbergConj {A : Type*} [Monoid A] [Star A] (U Q : A) : A :=
  star U * Q * U

theorem heisenbergConj_eq {A : Type*} [Monoid A] [Star A] (U Q : A) :
    heisenbergConj U Q = star U * Q * U := by
  rfl

@[simp]
theorem heisenbergConj_one {A : Type*} [Monoid A] [StarMul A] (Q : A) :
    heisenbergConj (1 : A) Q = Q := by
  simp [heisenbergConj]

theorem heisenbergConj_mul {A : Type*} [Monoid A] [StarMul A] (U V Q : A) :
    heisenbergConj (U * V) Q = heisenbergConj V (heisenbergConj U Q) := by
  simp [heisenbergConj, mul_assoc]

theorem heisenbergConj_add {A : Type*} [Ring A] [Star A] (U Q₁ Q₂ : A) :
    heisenbergConj U (Q₁ + Q₂) = heisenbergConj U Q₁ + heisenbergConj U Q₂ := by
  simp [heisenbergConj, mul_add, add_mul]

theorem heisenbergConj_sub {A : Type*} [Ring A] [Star A] (U Q₁ Q₂ : A) :
    heisenbergConj U (Q₁ - Q₂) = heisenbergConj U Q₁ - heisenbergConj U Q₂ := by
  simp [heisenbergConj, mul_sub, sub_mul]

theorem heisenbergConj_sum {A ι : Type*} [Ring A] [Star A] (U : A) (s : Finset ι) (f : ι → A) :
    heisenbergConj U (∑ i ∈ s, f i) = ∑ i ∈ s, heisenbergConj U (f i) := by
  simp [heisenbergConj, Finset.mul_sum, Finset.sum_mul]

theorem heisenbergConj_smul {R A : Type*} [CommRing R] [Ring A] [Star A] [Algebra R A]
    (r : R) (U Q : A) :
    heisenbergConj U (r • Q) = r • heisenbergConj U Q := by
  simp [heisenbergConj]

theorem heisenbergConj_isSelfAdjoint {A : Type*} [Monoid A] [StarMul A] {U Q : A}
    (hQ : IsSelfAdjoint Q) : IsSelfAdjoint (heisenbergConj U Q) := by
  rw [IsSelfAdjoint, heisenbergConj, star_mul, star_mul, star_star, hQ.star_eq, mul_assoc]

theorem heisenbergConj_list_prod {A : Type*} [Monoid A] [StarMul A] (l : List A) (Q : A) :
    heisenbergConj l.prod Q = l.foldl (fun acc U ↦ heisenbergConj U acc) Q := by
  induction l generalizing Q with
  | nil => simp
  | cons U l ih =>
    simp only [List.prod_cons, List.foldl_cons, heisenbergConj_mul, ih]

/-- Unitary time-evolution operator `U(t) = exp(-i t H)` (`main.tex:81`). -/
noncomputable def expUnitaryOp {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (H : A) (t : ℝ) :
    A :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)

@[simp]
theorem expUnitaryOp_zero {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (H : A) :
    expUnitaryOp H 0 = 1 := by
  simp [expUnitaryOp]

theorem star_expUnitaryOp {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [StarRing A]
    [ContinuousStar A] [StarModule ℂ A] {H : A} (hH : IsSelfAdjoint H) (t : ℝ) :
    star (expUnitaryOp H t) = NormedSpace.exp ((Complex.I * (t : ℂ)) • H) := by
  rw [expUnitaryOp, NormedSpace.star_exp, star_smul, hH.star_eq]
  congr 1
  simp [mul_comm]

theorem expUnitaryOp_mem_unitary {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [StarRing A]
    [ContinuousStar A] [CompleteSpace A] [StarModule ℂ A] {H : A} (hH : IsSelfAdjoint H)
    (t : ℝ) : expUnitaryOp H t ∈ unitary A := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  refine NormedSpace.exp_mem_unitary_of_mem_skewAdjoint ?_
  rw [skewAdjoint.mem_iff, star_smul, hH.star_eq]
  simp only [star_mul', star_neg, Complex.star_def, Complex.conj_I, Complex.conj_ofReal,
    neg_neg, ← neg_smul]
  congr 1
  ring

theorem expUnitaryOp_mul_star {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [StarRing A]
    [ContinuousStar A] [CompleteSpace A] [StarModule ℂ A] {H : A} (hH : IsSelfAdjoint H)
    (t : ℝ) : expUnitaryOp H t * star (expUnitaryOp H t) = 1 :=
  (Unitary.mem_iff.mp (expUnitaryOp_mem_unitary hH t)).2

theorem star_mul_expUnitaryOp {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [StarRing A]
    [ContinuousStar A] [CompleteSpace A] [StarModule ℂ A] {H : A} (hH : IsSelfAdjoint H)
    (t : ℝ) : star (expUnitaryOp H t) * expUnitaryOp H t = 1 :=
  (Unitary.mem_iff.mp (expUnitaryOp_mem_unitary hH t)).1

theorem expUnitaryOp_add {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (H : A) (t₁ t₂ : ℝ) :
    expUnitaryOp H (t₁ + t₂) = expUnitaryOp H t₁ * expUnitaryOp H t₂ := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have hcomm : Commute ((-Complex.I * (t₁ : ℂ)) • H) ((-Complex.I * (t₂ : ℂ)) • H) :=
    (Commute.refl H).smul_left _ |>.smul_right _
  rw [expUnitaryOp, expUnitaryOp, expUnitaryOp, ← NormedSpace.exp_add_of_commute hcomm,
    ← add_smul]
  congr 2
  push_cast
  ring

theorem exp_mulLeftCLM_apply {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (a b : A) : NormedSpace.exp (mulLeftCLM a) b = NormedSpace.exp a * b := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  let _ : NormedAlgebra ℚ (A →L[ℂ] A) := NormedAlgebra.restrictScalars ℚ ℂ (A →L[ℂ] A)
  have h1 : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • a ^ n) * b)
      (NormedSpace.exp (mulLeftCLM a) b) := by
    have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (mulLeftCLM a)
    have hev : Continuous (fun T : A →L[ℂ] A ↦ T b) :=
      (ContinuousLinearMap.apply ℂ A b).continuous
    have hm := hs.map (ContinuousLinearMap.apply ℂ A b) hev
    convert hm using 1
    · funext n
      simp [mulLeftCLM_pow_apply]
    · rfl
  have h2 : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • a ^ n) * b)
      (NormedSpace.exp a * b) := by
    have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) a
    exact hs.map (mulRightCLM b).toLinearMap (mulRightCLM b).continuous
  exact h1.unique h2

theorem exp_mulRightCLM_apply {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (a b : A) : NormedSpace.exp (mulRightCLM a) b = b * NormedSpace.exp a := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  let _ : NormedAlgebra ℚ (A →L[ℂ] A) := NormedAlgebra.restrictScalars ℚ ℂ (A →L[ℂ] A)
  have h1 : HasSum (fun n : ℕ ↦ b * ((n.factorial : ℂ)⁻¹ • a ^ n))
      (NormedSpace.exp (mulRightCLM a) b) := by
    have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (mulRightCLM a)
    have hev : Continuous (fun T : A →L[ℂ] A ↦ T b) :=
      (ContinuousLinearMap.apply ℂ A b).continuous
    have hm := hs.map (ContinuousLinearMap.apply ℂ A b) hev
    convert hm using 1
    · funext n
      simp [mulRightCLM_pow_apply]
    · rfl
  have h2 : HasSum (fun n : ℕ ↦ b * ((n.factorial : ℂ)⁻¹ • a ^ n))
      (b * NormedSpace.exp a) := by
    have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) a
    exact hs.map (mulLeftCLM b).toLinearMap (mulLeftCLM b).continuous
  exact h1.unique h2

/-- Hadamard / Baker–Campbell–Hausdorff conjugation identity in operator form:
`exp(a) * b * exp(-a) = exp(ad_a)(b)` (`main.tex:424`). -/
theorem exp_mul_mul_exp_neg_eq_exp_adCLM {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (a b : A) :
    NormedSpace.exp a * b * NormedSpace.exp (-a) = NormedSpace.exp (adCLM a) b := by
  let _ : NormedAlgebra ℚ (A →L[ℂ] A) := NormedAlgebra.restrictScalars ℚ ℂ (A →L[ℂ] A)
  have had : adCLM a = mulLeftCLM a + mulRightCLM (-a) := by
    ext x
    simp [adCLM_apply, sub_eq_add_neg]
  rw [had, NormedSpace.exp_add_of_commute (commute_mulLeftCLM_mulRightCLM a (-a))]
  change _ = NormedSpace.exp (mulLeftCLM a) (NormedSpace.exp (mulRightCLM (-a)) b)
  rw [exp_mulRightCLM_apply, exp_mulLeftCLM_apply, mul_assoc]

/-- Hadamard series expansion `exp(a) * b * exp(-a) = ∑' n, (n!)⁻¹ • [a, b]_n`
(`main.tex:424`). -/
theorem exp_mul_mul_exp_neg_eq_tsum {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (a b : A) :
    NormedSpace.exp a * b * NormedSpace.exp (-a) =
      ∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • nestedCommutator a b n := by
  rw [exp_mul_mul_exp_neg_eq_exp_adCLM]
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (adCLM a)
  have hev : Continuous (fun T : A →L[ℂ] A ↦ T b) :=
    (ContinuousLinearMap.apply ℂ A b).continuous
  have h1 : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • nestedCommutator a b n)
      (NormedSpace.exp (adCLM a) b) := by
    convert hs.map (ContinuousLinearMap.apply ℂ A b) hev using 1
    · funext n
      simp [adCLM_pow_apply]
    · rfl
  exact h1.tsum_eq.symm

/-- Heisenberg evolution as the exponential of the adjoint derivation:
`U(t)† Q U(t) = exp(i t ad_H)(Q)` for self-adjoint `H`. -/
theorem heisenbergConj_expUnitaryOp_eq_exp_ad {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [StarRing A] [ContinuousStar A] [CompleteSpace A] [StarModule ℂ A]
    {H : A} (hH : IsSelfAdjoint H) (t : ℝ) (Q : A) :
    heisenbergConj (expUnitaryOp H t) Q =
      NormedSpace.exp ((Complex.I * (t : ℂ)) • adCLM H) Q := by
  rw [heisenbergConj, star_expUnitaryOp hH t, expUnitaryOp]
  have hneg : (-Complex.I * (t : ℂ)) • H = -((Complex.I * (t : ℂ)) • H) := by
    rw [← neg_smul]
    congr 1
    ring
  rw [hneg, exp_mul_mul_exp_neg_eq_exp_adCLM, adCLM_smul]

/-- Hadamard nested-commutator series for Heisenberg time evolution (`main.tex:424, 433`):
`e^{i t H} Q e^{-i t H} = ∑' n, ((i t)^n / n!) • [H, Q]_n`. -/
theorem heisenbergConj_expUnitaryOp_tsum {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [StarRing A] [ContinuousStar A] [CompleteSpace A] [StarModule ℂ A]
    {H : A} (hH : IsSelfAdjoint H) (t : ℝ) (Q : A) :
    heisenbergConj (expUnitaryOp H t) Q =
      ∑' n : ℕ, ((Complex.I * (t : ℂ)) ^ n / (n.factorial : ℂ)) • nestedCommutator H Q n := by
  rw [heisenbergConj, star_expUnitaryOp hH t, expUnitaryOp]
  have hneg : (-Complex.I * (t : ℂ)) • H = -((Complex.I * (t : ℂ)) • H) := by
    rw [← neg_smul]
    congr 1
    ring
  rw [hneg, exp_mul_mul_exp_neg_eq_tsum]
  congr 1
  funext n
  rw [nestedCommutator_smul_left, smul_smul, div_eq_inv_mul]

/-! ### Explicit Taylor remainder bound for `NormedSpace.exp` -/

/-- Elementary factorial tail bound:
`∑' k, u^(m + k) / (m + k)! ≤ (u^m / m!) * Real.exp u` for `u ≥ 0`. -/
theorem tsum_pow_div_factorial_tail_le {u : ℝ} (hu : 0 ≤ u) (m : ℕ) :
    ∑' k : ℕ, u ^ (m + k) / ((m + k).factorial : ℝ) ≤
      u ^ m / (m.factorial : ℝ) * Real.exp u := by
  have hterm : ∀ k : ℕ,
      u ^ (m + k) / ((m + k).factorial : ℝ) ≤
        (u ^ m / (m.factorial : ℝ)) * (u ^ k / (k.factorial : ℝ)) := by
    intro k
    rw [pow_add, div_mul_div_comm]
    have hfac : (m.factorial : ℝ) * (k.factorial : ℝ) ≤ ((m + k).factorial : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
        (Nat.factorial_mul_factorial_dvd_factorial_add m k)
    have hpos : 0 < (m.factorial : ℝ) * (k.factorial : ℝ) := by positivity
    exact div_le_div_of_nonneg_left (by positivity) hpos hfac
  have hs_rhs : Summable fun k : ℕ ↦ (u ^ m / (m.factorial : ℝ)) * (u ^ k / (k.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial u).mul_left _
  have hs_lhs : Summable fun k : ℕ ↦ u ^ (m + k) / ((m + k).factorial : ℝ) :=
    Summable.of_nonneg_of_le (fun k ↦ by positivity) hterm hs_rhs
  calc
    ∑' k : ℕ, u ^ (m + k) / ((m + k).factorial : ℝ)
        ≤ ∑' k : ℕ, (u ^ m / (m.factorial : ℝ)) * (u ^ k / (k.factorial : ℝ)) :=
      hs_lhs.tsum_le_tsum hterm hs_rhs
    _ = (u ^ m / (m.factorial : ℝ)) * ∑' k : ℕ, u ^ k / (k.factorial : ℝ) := tsum_mul_left
    _ = u ^ m / (m.factorial : ℝ) * Real.exp u := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- Explicit Taylor remainder bound for `NormedSpace.exp` in any complex Banach algebra:
for `m ≥ 1`, `‖exp x - ∑_{n < m} (n!)⁻¹ • x^n‖ ≤ (‖x‖^m / m!) * exp ‖x‖`. -/
theorem norm_exp_sub_partialSum_le {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] (x : B) {m : ℕ} (hm : 1 ≤ m) :
    ‖NormedSpace.exp x - ∑ n ∈ Finset.range m, ((n.factorial : ℂ)⁻¹) • x ^ n‖ ≤
      ‖x‖ ^ m / (m.factorial : ℝ) * Real.exp ‖x‖ := by
  let _ : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℂ B
  have hsum : Summable fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • x ^ n :=
    NormedSpace.expSeries_summable' (𝕂 := ℂ) x
  have hnorm_le : ∀ k : ℕ,
      ‖(((m + k).factorial : ℂ)⁻¹) • x ^ (m + k)‖ ≤
        ‖x‖ ^ (m + k) / ((m + k).factorial : ℝ) := by
    intro k
    rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (norm_pow_le' x (by omega)) (by positivity)
  have htail_eq : NormedSpace.exp x - ∑ n ∈ Finset.range m, ((n.factorial : ℂ)⁻¹) • x ^ n =
      ∑' k : ℕ, (((m + k).factorial : ℂ)⁻¹) • x ^ (m + k) := by
    have hexp : NormedSpace.exp x = ∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • x ^ n :=
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) x).tsum_eq.symm
    rw [hexp, ← hsum.sum_add_tsum_nat_add m, add_sub_cancel_left]
    simp only [add_comm]
  rw [htail_eq]
  have hs_maj : Summable fun k : ℕ ↦ ‖x‖ ^ (m + k) / ((m + k).factorial : ℝ) := by
    have h := (Real.summable_pow_div_factorial ‖x‖).comp_injective (add_right_injective m)
    refine h.congr fun k ↦ ?_
    simp
  have hs_shift : Summable fun k : ℕ ↦ ‖(((m + k).factorial : ℂ)⁻¹) • x ^ (m + k)‖ :=
    Summable.of_nonneg_of_le (fun k ↦ norm_nonneg _) hnorm_le hs_maj
  calc
    ‖∑' k : ℕ, (((m + k).factorial : ℂ)⁻¹) • x ^ (m + k)‖
        ≤ ∑' k : ℕ, ‖(((m + k).factorial : ℂ)⁻¹) • x ^ (m + k)‖ := norm_tsum_le_tsum_norm hs_shift
    _ ≤ ∑' k : ℕ, ‖x‖ ^ (m + k) / ((m + k).factorial : ℝ) :=
      hs_shift.tsum_le_tsum hnorm_le hs_maj
    _ ≤ ‖x‖ ^ m / (m.factorial : ℝ) * Real.exp ‖x‖ :=
      tsum_pow_div_factorial_tail_le (norm_nonneg x) m

/-! ### Hamiltonian decomposition `H = ∑ h_i H_i` -/

/-- A decomposed quantum Hamiltonian `H = ∑_{i=1}^L h_i H_i` with strictly positive weights
`h_i > 0` and self-adjoint component operators `H_i` (`main.tex:74, 382`). -/
@[ext]
structure HamiltonianSum (A : Type*) [Ring A] [Star A] (L : ℕ) where
  /-- Positive real coefficients `h_i > 0`. -/
  weights : Fin L → ℝ
  /-- Strict positivity of every coefficient `h_i`. -/
  weights_pos : ∀ i, 0 < weights i
  /-- Component Hermitian operators `H_i`. -/
  terms : Fin L → A
  /-- Hermiticity (`H_i† = H_i`) of every component operator. -/
  terms_selfAdjoint : ∀ i, IsSelfAdjoint (terms i)

namespace HamiltonianSum

section Basic

variable {A : Type*} [Ring A] [Star A] {L : ℕ}

/-- Total 1-norm weight `λ = ∑_i h_i` (`main.tex:113, 395`). -/
def totalWeight (H : HamiltonianSum A L) : ℝ :=
  ∑ i : Fin L, H.weights i

theorem totalWeight_eq (H : HamiltonianSum A L) : H.totalWeight = ∑ i : Fin L, H.weights i := by
  rfl

theorem totalWeight_nonneg (H : HamiltonianSum A L) : 0 ≤ H.totalWeight :=
  Finset.sum_nonneg fun i _ ↦ le_of_lt (H.weights_pos i)

theorem totalWeight_pos [NeZero L] (H : HamiltonianSum A L) : 0 < H.totalWeight :=
  Finset.sum_pos (fun i _ ↦ H.weights_pos i) Finset.univ_nonempty

/-- Normalized qDRIFT sampling probability `p_i = h_i / λ` (`main.tex:113, 398`). -/
noncomputable def probWeight (H : HamiltonianSum A L) (i : Fin L) : ℝ :=
  H.weights i / H.totalWeight

theorem probWeight_eq (H : HamiltonianSum A L) (i : Fin L) :
    H.probWeight i = H.weights i / H.totalWeight := by
  rfl

theorem probWeight_pos [NeZero L] (H : HamiltonianSum A L) (i : Fin L) :
    0 < H.probWeight i :=
  div_pos (H.weights_pos i) H.totalWeight_pos

theorem probWeight_nonneg [NeZero L] (H : HamiltonianSum A L) (i : Fin L) :
    0 ≤ H.probWeight i :=
  le_of_lt (H.probWeight_pos i)

theorem sum_probWeight [NeZero L] (H : HamiltonianSum A L) :
    ∑ i : Fin L, H.probWeight i = 1 := by
  simp only [probWeight, ← Finset.sum_div]
  exact div_self (ne_of_gt H.totalWeight_pos)

/-- The total Hamiltonian `H = ∑_i h_i H_i` (`main.tex:74, 382`). -/
def totalOp [Module ℂ A] (H : HamiltonianSum A L) : A :=
  ∑ i : Fin L, (H.weights i : ℂ) • H.terms i

theorem totalOp_eq [Module ℂ A] (H : HamiltonianSum A L) :
    H.totalOp = ∑ i : Fin L, (H.weights i : ℂ) • H.terms i := by
  rfl

end Basic

section StarAdd

variable {A : Type*} [Ring A] [StarAddMonoid A] [Module ℂ A] [StarModule ℂ A] {L : ℕ}

theorem totalOp_isSelfAdjoint (H : HamiltonianSum A L) : IsSelfAdjoint H.totalOp := by
  rw [IsSelfAdjoint, totalOp, star_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [star_smul, Complex.star_def, Complex.conj_ofReal, (H.terms_selfAdjoint i).star_eq]

end StarAdd

section Normed

variable {B : Type*} [NormedRing B] [Star B] {L : ℕ}

/-- Maximum operator norm `max_i ‖H_i‖` among Hamiltonian components (with `0` when `L = 0`). -/
noncomputable def maxTermNorm (H : HamiltonianSum B L) : ℝ :=
  if h : (Finset.univ : Finset (Fin L)).Nonempty then
    Finset.univ.sup' h (fun i ↦ ‖H.terms i‖)
  else 0

theorem norm_term_le_maxTermNorm (H : HamiltonianSum B L) (i : Fin L) :
    ‖H.terms i‖ ≤ H.maxTermNorm := by
  have hne : (Finset.univ : Finset (Fin L)).Nonempty := ⟨i, Finset.mem_univ i⟩
  simp only [maxTermNorm, hne, ↓reduceDIte]
  exact Finset.le_sup' (fun j ↦ ‖H.terms j‖) (Finset.mem_univ i)

theorem maxTermNorm_nonneg (H : HamiltonianSum B L) : 0 ≤ H.maxTermNorm := by
  by_cases hne : (Finset.univ : Finset (Fin L)).Nonempty
  · obtain ⟨i, _⟩ := hne
    exact le_trans (norm_nonneg (H.terms i)) (H.norm_term_le_maxTermNorm i)
  · simp [maxTermNorm, hne]

/-- Pool unitary operator `V_i(t) = exp(-i (t λ / N) H_i)` (`main.tex:111, 393`). -/
noncomputable def poolOp [NormedAlgebra ℂ B] (H : HamiltonianSum B L) (N : ℕ) (t : ℝ)
    (i : Fin L) : B :=
  expUnitaryOp (H.terms i) (t * H.totalWeight / (N : ℝ))

theorem poolOp_eq [NormedAlgebra ℂ B] (H : HamiltonianSum B L) (N : ℕ) (t : ℝ) (i : Fin L) :
    H.poolOp N t i = expUnitaryOp (H.terms i) (t * H.totalWeight / (N : ℝ)) := by
  rfl

/-- Product of pool unitaries `V_{\vec{s}}(t) = V_{s_1}(t) ⋯ V_{s_m}(t)` (`main.tex:123`). -/
noncomputable def seqOp [NormedAlgebra ℂ B] (H : HamiltonianSum B L) (N : ℕ) (t : ℝ)
    (s : List (Fin L)) : B :=
  (s.map (H.poolOp N t)).prod

theorem seqOp_eq [NormedAlgebra ℂ B] (H : HamiltonianSum B L) (N : ℕ) (t : ℝ) (s : List (Fin L)) :
    H.seqOp N t s = (s.map (H.poolOp N t)).prod := by
  rfl

@[simp]
theorem seqOp_nil [NormedAlgebra ℂ B] (H : HamiltonianSum B L) (N : ℕ) (t : ℝ) :
    H.seqOp N t [] = 1 := by
  rfl

@[simp]
theorem seqOp_cons [NormedAlgebra ℂ B] (H : HamiltonianSum B L) (N : ℕ) (t : ℝ)
    (i : Fin L) (s : List (Fin L)) :
    H.seqOp N t (i :: s) = H.poolOp N t i * H.seqOp N t s := by
  rfl

theorem seqOp_append [NormedAlgebra ℂ B] (H : HamiltonianSum B L) (N : ℕ) (t : ℝ)
    (s₁ s₂ : List (Fin L)) :
    H.seqOp N t (s₁ ++ s₂) = H.seqOp N t s₁ * H.seqOp N t s₂ := by
  simp [seqOp]

end Normed

end HamiltonianSum

/-! ### Hilbert-space expectation values and `Cslib.Quantum.AlgState` bridge -/

/-- Quantum expectation value `⟨ψ | Q | ψ⟩ = inner ℂ ψ (Q ψ)` on a complex Hilbert space
(`main.tex:79`). -/
noncomputable def expectVal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ψ : E) (Q : E →L[ℂ] E) : ℂ :=
  @inner ℂ E _ ψ (Q ψ)

theorem expectVal_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ψ : E) (Q : E →L[ℂ] E) : expectVal ψ Q = @inner ℂ E _ ψ (Q ψ) := by
  rfl

theorem expectVal_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ψ : E) (Q : E →L[ℂ] E) : expectVal ψ (-Q) = -expectVal ψ Q := by
  simp [expectVal]

theorem expectVal_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ψ : E) (Q₁ Q₂ : E →L[ℂ] E) :
    expectVal ψ (Q₁ + Q₂) = expectVal ψ Q₁ + expectVal ψ Q₂ := by
  simp [expectVal, inner_add_right]

theorem expectVal_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ψ : E) (Q₁ Q₂ : E →L[ℂ] E) :
    expectVal ψ (Q₁ - Q₂) = expectVal ψ Q₁ - expectVal ψ Q₂ := by
  simp [expectVal, inner_sub_right]

theorem expectVal_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ψ : E) (c : ℂ) (Q : E →L[ℂ] E) :
    expectVal ψ (c • Q) = c * expectVal ψ Q := by
  simp [expectVal, inner_smul_right]

theorem expectVal_sum {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ψ : E) (s : Finset ι) (f : ι → E →L[ℂ] E) :
    expectVal ψ (∑ i ∈ s, f i) = ∑ i ∈ s, expectVal ψ (f i) := by
  simp [expectVal, inner_sum]

theorem norm_expectVal_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ψ : E) (Q : E →L[ℂ] E) :
    ‖expectVal ψ Q‖ ≤ ‖Q‖ * ‖ψ‖ ^ 2 := by
  calc
    ‖expectVal ψ Q‖ ≤ ‖ψ‖ * ‖Q ψ‖ := norm_inner_le_norm ψ (Q ψ)
    _ ≤ ‖ψ‖ * (‖Q‖ * ‖ψ‖) := mul_le_mul_of_nonneg_left (Q.le_opNorm ψ) (norm_nonneg ψ)
    _ = ‖Q‖ * ‖ψ‖ ^ 2 := by ring

theorem expectVal_of_isSelfAdjoint_conj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (ψ : E) {Q : E →L[ℂ] E}
    (hQ : IsSelfAdjoint Q) :
    star (expectVal ψ Q) = expectVal ψ Q := by
  rw [expectVal, Complex.star_def, inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right]
  have hadj : ContinuousLinearMap.adjoint Q = Q := hQ.star_eq
  rw [hadj]

theorem expectVal_eq_ofReal_re {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (ψ : E) {Q : E →L[ℂ] E}
    (hQ : IsSelfAdjoint Q) :
    expectVal ψ Q = ((expectVal ψ Q).re : ℂ) :=
  (Complex.conj_eq_iff_re.mp (expectVal_of_isSelfAdjoint_conj ψ hQ)).symm

/-- Bridge between `expectVal` on `EuclideanSpace ℂ ι` and `Cslib.Quantum.AlgState.vector`. -/
theorem expectVal_toEuclideanLin_eq_algState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) (M : Matrix ι ι ℂ) :
    expectVal ψ (Matrix.toEuclideanLin M).toContinuousLinearMap =
      Cslib.Quantum.AlgState.vector ψ hψ M := by
  rw [expectVal, Cslib.Quantum.AlgState.vector_apply, PiLp.inner_apply]
  simp only [LinearMap.coe_toContinuousLinearMap', dotProduct, Pi.star_apply, RCLike.inner_apply,
    mul_comm, Complex.star_def]
  rfl

/-! ### Quasi-probability normalization and finite ensemble variance -/

/-- The 1-norm normalization factor `Z(p) = ∑_s |p_s|` of a quasi-probability distribution
(`main.tex:195, 540`). -/
def quasiProbNorm {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ :=
  ∑ i : ι, |p i|

theorem quasiProbNorm_eq {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    quasiProbNorm p = ∑ i : ι, |p i| := by
  rfl

/-- Normalized sampling distribution `q_s = |p_s| / Z(p)` (`main.tex:195, 539`). -/
noncomputable def quasiProbDist {ι : Type*} [Fintype ι] (p : ι → ℝ) (i : ι) : ℝ :=
  |p i| / quasiProbNorm p

theorem quasiProbDist_eq {ι : Type*} [Fintype ι] (p : ι → ℝ) (i : ι) :
    quasiProbDist p i = |p i| / quasiProbNorm p := by
  rfl

/-- Sign function `sign(x) ∈ {-1, 0, 1}` used in quasi-probability sampling (`main.tex:191`). -/
noncomputable def quasiProbSign (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

theorem quasiProbSign_eq (x : ℝ) :
    quasiProbSign x = if 0 < x then 1 else if x < 0 then -1 else 0 := by
  rfl

theorem abs_mul_quasiProbSign (x : ℝ) : |x| * quasiProbSign x = x := by
  unfold quasiProbSign
  rcases lt_trichotomy 0 x with h | rfl | h
  · simp [h, abs_of_pos h]
  · simp
  · have hnot : ¬ (0 < x) := not_lt.mpr (le_of_lt h)
    simp [hnot, h, abs_of_neg h]

theorem quasiProbSign_sq {x : ℝ} (hx : x ≠ 0) : (quasiProbSign x) ^ 2 = 1 := by
  unfold quasiProbSign
  rcases lt_or_gt_of_ne hx with h | h
  · have hnot : ¬ (0 < x) := not_lt.mpr (le_of_lt h)
    simp [hnot, h]
  · simp [h]

theorem quasiProbNorm_nonneg {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    0 ≤ quasiProbNorm p :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem one_le_quasiProbNorm {ι : Type*} [Fintype ι] {p : ι → ℝ} (hsum : ∑ i, p i = 1) :
    1 ≤ quasiProbNorm p := by
  calc
    (1 : ℝ) = |∑ i, p i| := by rw [hsum, abs_one]
    _ ≤ ∑ i, |p i| := Finset.abs_sum_le_sum_abs p Finset.univ

theorem quasiProbNorm_eq_one_iff {ι : Type*} [Fintype ι] {p : ι → ℝ} (hsum : ∑ i, p i = 1) :
    quasiProbNorm p = 1 ↔ ∀ i, 0 ≤ p i := by
  constructor
  · intro hZ i
    have hdiff : ∑ j : ι, (|p j| - p j) = 0 := by
      rw [Finset.sum_sub_distrib, ← quasiProbNorm, hZ, hsum, sub_self]
    have hnonneg : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ |p j| - p j := fun j _ ↦
      sub_nonneg.mpr (le_abs_self (p j))
    have hi : |p i| - p i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff i (Finset.mem_univ i)
    exact abs_eq_self.mp (sub_eq_zero.mp hi)
  · intro hnn
    rw [quasiProbNorm]
    simpa [abs_of_nonneg (hnn _)] using hsum

/-- Finite-ensemble expectation `𝔼_q[f] = ∑_i q_i f_i`. -/
def finiteExpect {ι : Type*} [Fintype ι] (q f : ι → ℝ) : ℝ :=
  ∑ i : ι, q i * f i

theorem finiteExpect_eq {ι : Type*} [Fintype ι] (q f : ι → ℝ) :
    finiteExpect q f = ∑ i : ι, q i * f i := by
  rfl

/-- Finite-ensemble variance `Var_q(f) = ∑_i q_i f_i^2 - (∑_i q_i f_i)^2`
(`main.tex:443, 590`). -/
def finiteVariance {ι : Type*} [Fintype ι] (q f : ι → ℝ) : ℝ :=
  ∑ i : ι, q i * (f i) ^ 2 - (∑ i : ι, q i * f i) ^ 2

theorem finiteVariance_eq {ι : Type*} [Fintype ι] (q f : ι → ℝ) :
    finiteVariance q f = ∑ i : ι, q i * (f i) ^ 2 - (∑ i : ι, q i * f i) ^ 2 := by
  rfl

theorem finiteVariance_eq_expect_sq_sub {ι : Type*} [Fintype ι] {q : ι → ℝ}
    (hsum : ∑ i, q i = 1) (f : ι → ℝ) :
    finiteVariance q f = ∑ i : ι, q i * (f i - finiteExpect q f) ^ 2 := by
  have h1 : ∀ i, q i * (f i - finiteExpect q f) ^ 2 =
      q i * (f i) ^ 2 - 2 * finiteExpect q f * (q i * f i) + (finiteExpect q f) ^ 2 * q i := by
    intro i; ring
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsum, finiteExpect, finiteVariance]
  ring

theorem finiteVariance_nonneg {ι : Type*} [Fintype ι] {q : ι → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hsum : ∑ i, q i = 1) (f : ι → ℝ) :
    0 ≤ finiteVariance q f := by
  rw [finiteVariance_eq_expect_sq_sub hsum]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hq i) (sq_nonneg _)

theorem finiteVariance_add_const {ι : Type*} [Fintype ι] {q : ι → ℝ}
    (hsum : ∑ i, q i = 1) (f : ι → ℝ) (c : ℝ) :
    finiteVariance q (fun i ↦ f i + c) = finiteVariance q f := by
  rw [finiteVariance_eq_expect_sq_sub hsum, finiteVariance_eq_expect_sq_sub hsum]
  have hexp : finiteExpect q (fun i ↦ f i + c) = finiteExpect q f + c := by
    simp only [finiteExpect, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]
  simp_rw [hexp]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

end Papers.arxiv_2604_26263
