module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tathagata Gupta, Ankith Mohan, Shayeef
   Murshid, Vincent Russo, Jamie Sikora, Alice Zheng, "Local strategies are pretty good at
   computing Boolean properties of quantum sequences", arXiv:2603.05452,
   https://arxiv.org/abs/2603.05452. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2603_05452.QuantumEnsemble
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boolean Quantum Ensembles, Greedy Strategy, and Sufficiency for Affine Functions

This module formalizes Section 2 (`sec:main`) and Section 3 (`sec:easy-proofs`) of
`arXiv:2603.05452`:
1. Qubit encodings `IsQubitEncoding ψ s`, canonical encoding states `canonicalQubitState s`,
   unitary equivalence of any two encodings with the same inner product `s ∈ (0, 1)`, and
   `n`-qubit product states and tensor-product operators on `BitString n`.
2. The Boolean ensemble `booleanEnsemble` (`eq:states`, `eq:boolean-ensemble`), the greedy local
   measurement strategy `greedyPOVM` (`eq:local_success`), and the canonical performance quantities
   `globalSuccessProb`, `greedySuccessProb`, and `pgmBooleanSuccessProb` (Definition 1), together
   with proofs that they are invariant under the choice of qubit encoding with overlap `s`.
3. `pgm_eq_greedy_operator` and `pgm_eq_greedy` (`thm:pgm-local`): the PGM for the Boolean
   ensemble decomposes into the local greedy POVM and achieves the same success probability.
4. `globalSuccessProb_sq_le_greedySuccessProb` (`thm:PGM`): universal quadratic performance
   guarantee `P(n, f, s, global)^2 ≤ P(n, f, s, greedy)`.
5. `greedySuccessProb_eq_globalSuccessProb_of_isAffine` (`thm:sufficient`): exact optimality of
   the greedy strategy for every affine Boolean function (`eq:affine`).

## Main definitions

* `Papers.arxiv_2603_05452.IsQubitEncoding`: pair of unit qubit states with real overlap `s`.
* `Papers.arxiv_2603_05452.prodQubitState`, `Papers.arxiv_2603_05452.tensorOp`: `n`-qubit
  product state `|ψ_x⟩` and tensor product operator `⨂_i A_i` on `BitString n`.
* `Papers.arxiv_2603_05452.booleanEnsemble`: the two-state Boolean ensemble
  `{(p₀, σ₀), (p₁, σ₁)}`.
* `Papers.arxiv_2603_05452.globalSuccessProb`, `Papers.arxiv_2603_05452.greedySuccessProb`,
  `Papers.arxiv_2603_05452.pgmBooleanSuccessProb`: `P(n, f, s, global)`, `P(n, f, s, greedy)`,
  and `P(n, f, s, PGM)` (Definition 1).
* `Papers.arxiv_2603_05452.IsAffine`: affine Boolean functions `b₀ ⊕ b₁ x₁ ⊕ ⋯ ⊕ b_n x_n`.

## Main results

* `Papers.arxiv_2603_05452.pgm_eq_greedy`: `thm:pgm-local`.
* `Papers.arxiv_2603_05452.globalSuccessProb_sq_le_greedySuccessProb`: `thm:PGM`.
* `Papers.arxiv_2603_05452.greedySuccessProb_eq_globalSuccessProb_of_isAffine`: `thm:sufficient`.
-/

public section

namespace Papers.arxiv_2603_05452

open Matrix Finset Cslib Cslib.Quantum
open scoped MatrixOrder ComplexOrder

section QubitEncodings

/-- Two qubit states `ψ false` (`|ψ₀⟩`) and `ψ true` (`|ψ₁⟩`) in `ℂ²` form a valid encoding
with inner product `s` if both are unit vectors and `⟨ψ₀ | ψ₁⟩ = s`. -/
structure IsQubitEncoding (ψ : Bool → EuclideanSpace ℂ Bool) (s : ℝ) : Prop where
  /-- Both encoding states have unit norm. -/
  norm_eq_one : ∀ b : Bool, ‖ψ b‖ = 1
  /-- The inner product `⟨ψ₀ | ψ₁⟩` equals `s`. -/
  inner_false_true : inner ℂ (ψ false) (ψ true) = (s : ℂ)

/-- The inner product `⟨ψ_a | ψ_b⟩` equals `1` if `a = b` and `s` otherwise. -/
theorem IsQubitEncoding.inner_eq {ψ : Bool → EuclideanSpace ℂ Bool} {s : ℝ}
    (hψ : IsQubitEncoding ψ s) (a b : Bool) :
    inner ℂ (ψ a) (ψ b) = if a = b then (1 : ℂ) else (s : ℂ) := by
  cases a <;> cases b
  · rw [inner_self_eq_norm_sq_to_K, hψ.norm_eq_one false]; simp
  · simpa using hψ.inner_false_true
  · rw [← inner_conj_symm, hψ.inner_false_true]; simp
  · rw [inner_self_eq_norm_sq_to_K, hψ.norm_eq_one true]; simp

/-- Canonical symmetric qubit states in `ℂ²` with inner product `s`:
`|ψ₀⟩ = (√((1+s)/2), √((1-s)/2))` and `|ψ₁⟩ = (√((1+s)/2), -√((1-s)/2))`. -/
noncomputable def canonicalQubitState (s : ℝ) (b : Bool) : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun j ↦ match j with
    | false => (Real.sqrt ((1 + s) / 2) : ℂ)
    | true => if b then -(Real.sqrt ((1 - s) / 2) : ℂ) else (Real.sqrt ((1 - s) / 2) : ℂ)

/-- For `s ∈ [-1, 1]` (in particular `s ∈ (0, 1)`), `canonicalQubitState s` is a valid qubit
encoding with inner product `s`. -/
theorem isQubitEncoding_canonicalQubitState {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    IsQubitEncoding (canonicalQubitState s) s := by
  have h1 : 0 ≤ (1 + s) / 2 := by linarith [hs.1]
  have h2 : 0 ≤ (1 - s) / 2 := by linarith [hs.2]
  refine ⟨fun b ↦ ?_, ?_⟩
  · have hsq : ‖canonicalQubitState s b‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
      cases b <;>
        simp only [canonicalQubitState, WithLp.ofLp_toLp, Bool.false_eq_true, ↓reduceIte,
          norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          Real.sq_sqrt h1, Real.sq_sqrt h2] <;> ring
    nlinarith [norm_nonneg (canonicalQubitState s b)]
  · rw [PiLp.inner_apply, Fintype.sum_bool]
    simp only [canonicalQubitState, WithLp.ofLp_toLp, Bool.false_eq_true, ↓reduceIte,
      RCLike.inner_apply, Complex.conj_ofReal]
    norm_cast
    rw [neg_mul, Real.mul_self_sqrt h1, Real.mul_self_sqrt h2]
    ring

/-- Any qubit encoding `ψ` with inner product `s ∈ (0, 1)` is unitarily equivalent to
`canonicalQubitState s`. -/
theorem exists_unitary_qubitEncoding {ψ : Bool → EuclideanSpace ℂ Bool} {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hψ : IsQubitEncoding ψ s) :
    ∃ U ∈ unitaryGroup Bool ℂ,
      ∀ b : Bool, WithLp.toLp 2 (U *ᵥ (canonicalQubitState s b).ofLp) = ψ b := by
  have hp : 0 < 2 * (1 + s) := by linarith [hs.1]
  have hm : 0 < 2 * (1 - s) := by linarith [hs.2]
  let c₀ : ℝ := (Real.sqrt (2 * (1 + s)))⁻¹
  let c₁ : ℝ := (Real.sqrt (2 * (1 - s)))⁻¹
  let e₀ : EuclideanSpace ℂ Bool := (c₀ : ℂ) • (ψ false + ψ true)
  let e₁ : EuclideanSpace ℂ Bool := (c₁ : ℂ) • (ψ false - ψ true)
  have h00 : inner ℂ (ψ false) (ψ false) = 1 := by simpa using hψ.inner_eq false false
  have h11 : inner ℂ (ψ true) (ψ true) = 1 := by simpa using hψ.inner_eq true true
  have h01 : inner ℂ (ψ false) (ψ true) = (s : ℂ) := hψ.inner_false_true
  have h10 : inner ℂ (ψ true) (ψ false) = (s : ℂ) := by simpa using hψ.inner_eq true false
  have he00 : inner ℂ e₀ e₀ = 1 := by
    dsimp only [e₀]
    rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
      h00, h01, h10, h11]
    simp only [Complex.conj_ofReal]
    have hsq : ((c₀ : ℂ) * (c₀ : ℂ)) * ((1 : ℂ) + s + (s + 1)) = 1 := by
      have hr : c₀ * c₀ * (2 * (1 + s)) = 1 := by
        dsimp only [c₀]
        rw [← mul_inv, Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']
      have hc : ((c₀ * c₀ * (2 * (1 + s)) : ℝ) : ℂ) = 1 := by exact_mod_cast hr
      push_cast at hc
      linear_combination hc
    linear_combination hsq
  have he11 : inner ℂ e₁ e₁ = 1 := by
    dsimp only [e₁]
    rw [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right,
      h00, h01, h10, h11]
    simp only [Complex.conj_ofReal]
    have hsq : ((c₁ : ℂ) * (c₁ : ℂ)) * ((1 : ℂ) - s - (s - 1)) = 1 := by
      have hr : c₁ * c₁ * (2 * (1 - s)) = 1 := by
        dsimp only [c₁]
        rw [← mul_inv, Real.mul_self_sqrt hm.le, inv_mul_cancel₀ hm.ne']
      have hc : ((c₁ * c₁ * (2 * (1 - s)) : ℝ) : ℂ) = 1 := by exact_mod_cast hr
      push_cast at hc
      linear_combination hc
    linear_combination hsq
  have he01 : inner ℂ e₀ e₁ = 0 := by
    dsimp only [e₀, e₁]
    rw [inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right, inner_sub_right,
      h00, h01, h10, h11]
    ring
  have he10 : inner ℂ e₁ e₀ = 0 := by rw [← inner_conj_symm, he01]; simp
  let U : Matrix Bool Bool ℂ := Matrix.of fun i j ↦ if j then e₁.ofLp i else e₀.ofLp i
  have hU_mem : U ∈ unitaryGroup Bool ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    change Uᴴ * U = 1
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply]
    have hinner_col : ∀ (v w : EuclideanSpace ℂ Bool),
        star (v.ofLp true) * w.ofLp true + star (v.ofLp false) * w.ofLp false = inner ℂ v w := by
      intro v w
      rw [PiLp.inner_apply, Fintype.sum_bool]
      simp [RCLike.inner_apply, mul_comm]
    cases a <;> cases b <;>
      simp only [U, Matrix.conjTranspose_apply, Matrix.of_apply, Bool.false_eq_true, ↓reduceIte,
        Bool.true_eq_false]
    · rw [hinner_col e₀ e₀, he00]
    · rw [hinner_col e₀ e₁, he01]
    · rw [hinner_col e₁ e₀, he10]
    · rw [hinner_col e₁ e₁, he11]
  refine ⟨U, hU_mem, fun b ↦ ?_⟩
  have hmul_pos : Real.sqrt ((1 + s) / 2) * c₀ = 1 / 2 := by
    dsimp only [c₀]
    have h1 : Real.sqrt (2 * (1 + s)) = 2 * Real.sqrt ((1 + s) / 2) := by
      calc
        Real.sqrt (2 * (1 + s)) = Real.sqrt (2 ^ 2 * ((1 + s) / 2)) := by congr 1; ring
        _ = Real.sqrt (2 ^ 2) * Real.sqrt ((1 + s) / 2) := Real.sqrt_mul (by norm_num) _
        _ = 2 * Real.sqrt ((1 + s) / 2) := by rw [Real.sqrt_sq (by norm_num)]
    rw [h1]
    have hpos : Real.sqrt ((1 + s) / 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith [hs.1])).ne'
    field_simp [hpos]
  have hmul_neg : Real.sqrt ((1 - s) / 2) * c₁ = 1 / 2 := by
    dsimp only [c₁]
    have h1 : Real.sqrt (2 * (1 - s)) = 2 * Real.sqrt ((1 - s) / 2) := by
      calc
        Real.sqrt (2 * (1 - s)) = Real.sqrt (2 ^ 2 * ((1 - s) / 2)) := by congr 1; ring
        _ = Real.sqrt (2 ^ 2) * Real.sqrt ((1 - s) / 2) := Real.sqrt_mul (by norm_num) _
        _ = 2 * Real.sqrt ((1 - s) / 2) := by rw [Real.sqrt_sq (by norm_num)]
    rw [h1]
    have hpos : Real.sqrt ((1 - s) / 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith [hs.2])).ne'
    field_simp [hpos]
  have hmul_pos_c : (Real.sqrt ((1 + s) / 2) : ℂ) * (c₀ : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, hmul_pos]; push_cast; rfl
  have hmul_neg_c : (Real.sqrt ((1 - s) / 2) : ℂ) * (c₁ : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, hmul_neg]; push_cast; rfl
  ext i
  rw [WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Fintype.sum_bool]
  cases b <;>
    simp only [U, canonicalQubitState, Matrix.of_apply, WithLp.ofLp_toLp, Bool.false_eq_true,
      ↓reduceIte, e₀, e₁, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
  · linear_combination (ψ false).ofLp i * (hmul_pos_c + hmul_neg_c) +
      (ψ true).ofLp i * (hmul_pos_c - hmul_neg_c)
  · linear_combination (ψ false).ofLp i * (hmul_pos_c - hmul_neg_c) +
      (ψ true).ofLp i * (hmul_pos_c + hmul_neg_c)

end QubitEncodings

section TensorProducts

/-- The `n`-qubit product state `|ψ_x⟩ = |ψ_{x_1}⟩ ⊗ ⋯ ⊗ |ψ_{x_n}⟩` represented on the
computational basis `BitString n`. -/
noncomputable def prodQubitState {n : ℕ} (ψ : Bool → EuclideanSpace ℂ Bool) (x : BitString n) :
    EuclideanSpace ℂ (BitString n) :=
  WithLp.toLp 2 fun z ↦ ∏ i : Fin n, (ψ (x i)).ofLp (z i)

/-- Coordinate evaluation of an `n`-qubit product state. -/
theorem prodQubitState_ofLp {n : ℕ} (ψ : Bool → EuclideanSpace ℂ Bool)
    (x z : BitString n) :
    (prodQubitState ψ x).ofLp z = ∏ i : Fin n, (ψ (x i)).ofLp (z i) := by rfl

/-- The inner product of two `n`-qubit product states factorizes across coordinates. -/
theorem inner_prodQubitState {n : ℕ} (ψ : Bool → EuclideanSpace ℂ Bool) (x y : BitString n) :
    inner ℂ (prodQubitState ψ x) (prodQubitState ψ y) =
      ∏ i : Fin n, inner ℂ (ψ (x i)) (ψ (y i)) := by
  rw [PiLp.inner_apply]
  have hrhs : ∏ i : Fin n, inner ℂ (ψ (x i)) (ψ (y i)) =
      ∑ z : BitString n, ∏ i : Fin n, inner ℂ ((ψ (x i)).ofLp (z i)) ((ψ (y i)).ofLp (z i)) := by
    simp_rw [PiLp.inner_apply]
    exact Fintype.prod_sum fun i b ↦ inner ℂ ((ψ (x i)).ofLp b) ((ψ (y i)).ofLp b)
  rw [hrhs]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [prodQubitState, WithLp.ofLp_toLp, RCLike.inner_apply, map_prod,
    Finset.prod_mul_distrib]

/-- **Equation `eq:inner-product-hamming`**: for a qubit encoding with inner product `s`,
`⟨ψ_x | ψ_y⟩ = s ^ d(x, y)`. -/
theorem inner_prodQubitState_eq_pow {n : ℕ} {ψ : Bool → EuclideanSpace ℂ Bool} {s : ℝ}
    (hψ : IsQubitEncoding ψ s) (x y : BitString n) :
    inner ℂ (prodQubitState ψ x) (prodQubitState ψ y) = (s : ℂ) ^ hammingDist x y := by
  rw [inner_prodQubitState]
  have hterm : ∀ i : Fin n, inner ℂ (ψ (x i)) (ψ (y i)) = if x i ≠ y i then (s : ℂ) else 1 := by
    intro i
    rw [hψ.inner_eq]
    by_cases h : x i = y i <;> simp [h]
  rw [Finset.prod_congr rfl fun i _ ↦ hterm i, Finset.prod_ite, Finset.prod_const,
    Finset.prod_const_one, mul_one]
  rfl

/-- Every `n`-qubit product state of unit vectors has unit norm. -/
theorem norm_prodQubitState {n : ℕ} {ψ : Bool → EuclideanSpace ℂ Bool} {s : ℝ}
    (hψ : IsQubitEncoding ψ s) (x : BitString n) : ‖prodQubitState ψ x‖ = 1 := by
  have hsq : ‖prodQubitState ψ x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [prodQubitState_ofLp, norm_prod, ← Finset.prod_pow]
    rw [← Fintype.prod_sum fun i b ↦ ‖(ψ (x i)).ofLp b‖ ^ 2]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [← EuclideanSpace.norm_sq_eq, hψ.norm_eq_one (x i), one_pow]
  nlinarith [norm_nonneg (prodQubitState ψ x)]

/-- The `n`-fold tensor product operator `⨂_i A_i` acting on `BitString n`. -/
def tensorOp {n : ℕ} (A : Fin n → Matrix Bool Bool ℂ) : Matrix (BitString n) (BitString n) ℂ :=
  Matrix.of fun z w ↦ ∏ i : Fin n, A i (z i) (w i)

/-- Matrix multiplication of `tensorOp` factorizes coordinatewise. -/
theorem tensorOp_mul {n : ℕ} (A B : Fin n → Matrix Bool Bool ℂ) :
    tensorOp A * tensorOp B = tensorOp (fun i ↦ A i * B i) := by
  ext z w
  simp only [tensorOp, Matrix.mul_apply, Matrix.of_apply]
  have h := Fintype.prod_sum fun i b ↦ A i (z i) b * B i b (w i)
  rw [h]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.prod_mul_distrib]

/-- Conjugate transpose commutes with `tensorOp`. -/
theorem tensorOp_conjTranspose {n : ℕ} (A : Fin n → Matrix Bool Bool ℂ) :
    (tensorOp A)ᴴ = tensorOp (fun i ↦ (A i)ᴴ) := by
  ext z w
  simp only [tensorOp, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]

/-- The tensor product of identity matrices is the identity matrix. -/
theorem tensorOp_one (n : ℕ) :
    tensorOp (fun _ : Fin n ↦ (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext z w
  simp only [tensorOp, Matrix.of_apply, Matrix.one_apply]
  by_cases h : z = w
  · subst h; simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ i : Fin n, z i ≠ w i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Trace is multiplicative on `tensorOp`. -/
theorem trace_tensorOp {n : ℕ} (A : Fin n → Matrix Bool Bool ℂ) :
    (tensorOp A).trace = ∏ i : Fin n, (A i).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, tensorOp, Matrix.of_apply]
  exact (Fintype.prod_sum fun i b ↦ A i b b).symm

/-- `pureState (prodQubitState ψ x)` equals `tensorOp (fun i ↦ pureState (ψ (x i)))`. -/
theorem pureState_prodQubitState {n : ℕ} (ψ : Bool → EuclideanSpace ℂ Bool) (x : BitString n) :
    pureState (prodQubitState ψ x) = tensorOp (fun i ↦ pureState (ψ (x i))) := by
  ext z w
  simp only [pureState_apply, prodQubitState, tensorOp, Matrix.of_apply,
    star_prod, Finset.prod_mul_distrib]

/-- Summing `tensorOp (fun i ↦ F i (x i))` over all `x : BitString n` factorizes as
`tensorOp (fun i ↦ F i false + F i true)`. -/
theorem sum_tensorOp_eq_tensorOp_add {n : ℕ} (F : Fin n → Bool → Matrix Bool Bool ℂ) :
    ∑ x : BitString n, tensorOp (fun i ↦ F i (x i)) =
      tensorOp (fun i ↦ F i false + F i true) := by
  ext z w
  simp only [Matrix.sum_apply, tensorOp, Matrix.of_apply]
  rw [← Fintype.prod_sum fun i b ↦ F i b (z i) (w i)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_bool, add_comm]
  rfl

/-- Tensor product of unitaries is unitary. -/
theorem tensorOp_mem_unitaryGroup {n : ℕ} {U : Fin n → Matrix Bool Bool ℂ}
    (hU : ∀ i, U i ∈ unitaryGroup Bool ℂ) :
    tensorOp U ∈ unitaryGroup (BitString n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change tensorOp U * (tensorOp U)ᴴ = 1
  rw [tensorOp_conjTranspose, tensorOp_mul, ← tensorOp_one n]
  congr 1; funext i
  exact Matrix.mem_unitaryGroup_iff.mp (hU i)

/-- Tensor product of positive semidefinite matrices is positive semidefinite. -/
theorem posSemidef_tensorOp {n : ℕ} {A : Fin n → Matrix Bool Bool ℂ}
    (hA : ∀ i, (A i).PosSemidef) : (tensorOp A).PosSemidef := by
  let R : Fin n → Matrix Bool Bool ℂ := fun i ↦ CFC.sqrt (A i)
  have hR_herm : ∀ i, (R i)ᴴ = R i := fun i ↦
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
  have hfac : tensorOp A = (tensorOp R)ᴴ * tensorOp R := by
    rw [tensorOp_conjTranspose, tensorOp_mul]
    congr 1; funext i
    rw [hR_herm i]
    exact (CFC.sqrt_mul_sqrt_self (A i) (hA i).nonneg).symm
  rw [hfac]
  exact posSemidef_conjTranspose_mul_self (tensorOp R)

/-- Tensor product of positive definite matrices is positive definite. -/
theorem posDef_tensorOp {n : ℕ} {A : Fin n → Matrix Bool Bool ℂ}
    (hA : ∀ i, (A i).PosDef) : (tensorOp A).PosDef := by
  rw [(posSemidef_tensorOp fun i ↦ (hA i).posSemidef).posDef_iff_isUnit]
  refine isUnit_iff_exists.mpr ⟨tensorOp fun i ↦ (A i)⁻¹, ?_, ?_⟩
  · rw [tensorOp_mul, ← tensorOp_one n]
    congr 1; funext i
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hA i).isUnit)
  · rw [tensorOp_mul, ← tensorOp_one n]
    congr 1; funext i
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hA i).isUnit)

/-- Square root commutes with `tensorOp` on positive semidefinite matrices. -/
theorem sqrt_tensorOp {n : ℕ} {A : Fin n → Matrix Bool Bool ℂ}
    (hA : ∀ i, (A i).PosSemidef) :
    CFC.sqrt (tensorOp A) = tensorOp fun i ↦ CFC.sqrt (A i) := by
  have hR_psd : (tensorOp fun i ↦ CFC.sqrt (A i)).PosSemidef :=
    posSemidef_tensorOp fun i ↦ Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  refine CFC.sqrt_unique ?_ hR_psd.nonneg
  rw [tensorOp_mul]
  congr 1; funext i
  exact CFC.sqrt_mul_sqrt_self (A i) (hA i).nonneg

/-- `posSemidefInvSqrt` commutes with `tensorOp` on positive definite matrices. -/
theorem posSemidefInvSqrt_tensorOp {n : ℕ} {A : Fin n → Matrix Bool Bool ℂ}
    (hA : ∀ i, (A i).PosDef) :
    posSemidefInvSqrt (tensorOp A) = tensorOp fun i ↦ posSemidefInvSqrt (A i) := by
  refine posSemidefInvSqrt_unique_of_posDef (posDef_tensorOp hA)
    (posSemidef_tensorOp fun _ ↦ posSemidef_posSemidefInvSqrt) ?_
  rw [tensorOp_mul, tensorOp_mul, ← tensorOp_one n]
  congr 1; funext i
  rw [posSemidefInvSqrt_mul_self_mul_invSqrt (hA i).posSemidef, supportProj_eq_one_of_posDef (hA i)]

/-- Trace norm is multiplicative on `tensorOp`: `‖⨂_i A_i‖₁ = ∏_i ‖A_i‖₁`. -/
theorem traceNorm_tensorOp {n : ℕ} (A : Fin n → Matrix Bool Bool ℂ) :
    (tensorOp A).traceNorm = ∏ i : Fin n, (A i).traceNorm := by
  unfold Matrix.traceNorm
  rw [tensorOp_conjTranspose, tensorOp_mul,
    sqrt_tensorOp fun i ↦ posSemidef_conjTranspose_mul_self (A i), trace_tensorOp]
  have hreal : ∀ i : Fin n, (CFC.sqrt ((A i)ᴴ * A i)).trace =
      (((CFC.sqrt ((A i)ᴴ * A i)).trace.re : ℝ) : ℂ) := fun i ↦ by
    have hpsd : (CFC.sqrt ((A i)ᴴ * A i)).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    exact Complex.ext rfl (Complex.nonneg_iff.mp hpsd.trace_nonneg).2.symm
  rw [Finset.prod_congr rfl fun i _ ↦ hreal i, ← Complex.ofReal_prod, Complex.ofReal_re]

/-- Action of a tensor-product operator on a product pure state. -/
theorem tensorOp_conj_pureState_prodQubitState {n : ℕ} (U : Matrix Bool Bool ℂ)
    (ψ : Bool → EuclideanSpace ℂ Bool) (x : BitString n) :
    tensorOp (fun _ : Fin n ↦ U) * pureState (prodQubitState ψ x) *
      (tensorOp (fun _ : Fin n ↦ U))ᴴ =
      pureState (prodQubitState (fun b ↦ WithLp.toLp 2 (U *ᵥ (ψ b).ofLp)) x) := by
  rw [pureState_prodQubitState, pureState_prodQubitState, tensorOp_conjTranspose, tensorOp_mul,
    tensorOp_mul]
  congr 1; funext i
  ext p q
  simp only [pureState_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, Fintype.sum_bool, star_add, star_mul']
  ring

end TensorProducts

section SingleQubit

/-- The single-qubit average state `ρ = ½ |ψ₀⟩⟨ψ₀| + ½ |ψ₁⟩⟨ψ₁|` (`main.tex:353`). -/
noncomputable def singleQubitAvgState (ψ : Bool → EuclideanSpace ℂ Bool) : Matrix Bool Bool ℂ :=
  (2⁻¹ : ℂ) • (pureState (ψ false) + pureState (ψ true))

/-- The equal-prior single-qubit ensemble `{(1/2, |ψ₀⟩⟨ψ₀|), (1/2, |ψ₁⟩⟨ψ₁|)}`. -/
noncomputable def singleQubitEnsemble {s : ℝ} (ψ : Bool → EuclideanSpace ℂ Bool)
    (hψ : IsQubitEncoding ψ s) : QuantumEnsemble Bool Bool where
  prob _ := 1 / 2
  state b := pureState (ψ b)
  prob_nonneg _ := by norm_num
  sum_prob := by rw [Fintype.sum_bool]; norm_num
  isDensityMatrix b := isDensityMatrix_pureState (hψ.norm_eq_one b)

/-- The optimal single-qubit discrimination probability `p = (1 + √(1 - s²)) / 2`. -/
noncomputable def singleQubitOptProb (s : ℝ) : ℝ :=
  (1 + Real.sqrt (1 - s ^ 2)) / 2

/-- Formula for `singleQubitOptProb s`. -/
theorem singleQubitOptProb_eq (s : ℝ) :
    singleQubitOptProb s = (1 + Real.sqrt (1 - s ^ 2)) / 2 := by rfl

/-- For `s ∈ (0, 1)`, the single-qubit optimal probability lies strictly in `(1/2, 1)`. -/
theorem singleQubitOptProb_mem_Ioo {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    singleQubitOptProb s ∈ Set.Ioo (1 / 2 : ℝ) 1 := by
  rw [singleQubitOptProb_eq]
  have hsq : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hlt : 1 - s ^ 2 < 1 := by nlinarith [hs.1]
  have hrt_pos : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr hsq
  have hrt_lt : Real.sqrt (1 - s ^ 2) < 1 := by
    calc
      Real.sqrt (1 - s ^ 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt hsq.le hlt
      _ = 1 := Real.sqrt_one
  exact ⟨by linarith, by linarith⟩

/-- For `canonicalQubitState s`, the single-qubit average state is diagonal with entries
`(1 + s) / 2` and `(1 - s) / 2`. -/
theorem singleQubitAvgState_canonical {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    singleQubitAvgState (canonicalQubitState s) =
      diagonal fun b : Bool ↦ if b then (((1 - s) / 2 : ℝ) : ℂ) else (((1 + s) / 2 : ℝ) : ℂ) := by
  have h1 : 0 ≤ (1 + s) / 2 := by linarith [hs.1]
  have h2 : 0 ≤ (1 - s) / 2 := by linarith [hs.2]
  ext p q
  cases p <;> cases q <;>
    simp only [singleQubitAvgState, Matrix.smul_apply, Matrix.add_apply, pureState_apply,
      canonicalQubitState, Bool.false_eq_true, ↓reduceIte, Matrix.diagonal_apply,
      Bool.true_eq_false, smul_eq_mul, star_neg, Complex.star_def, Complex.conj_ofReal]
  · rw [← Complex.ofReal_mul, Real.mul_self_sqrt h1]; push_cast; ring
  · ring
  · ring
  · rw [neg_mul, mul_neg, neg_neg, ← Complex.ofReal_mul, Real.mul_self_sqrt h2]; push_cast; ring

/-- For `s ∈ (0, 1)`, the single-qubit average state of any encoding with overlap `s` is
positive definite. -/
theorem posDef_singleQubitAvgState {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    {ψ : Bool → EuclideanSpace ℂ Bool} (hψ : IsQubitEncoding ψ s) :
    (singleQubitAvgState ψ).PosDef := by
  obtain ⟨U, hU, hUψ⟩ := exists_unitary_qubitEncoding hs hψ
  have hcanon : (singleQubitAvgState (canonicalQubitState s)).PosDef := by
    rw [singleQubitAvgState_canonical ⟨by linarith [hs.1], hs.2.le⟩]
    rw [Matrix.posDef_diagonal_iff]
    intro b; cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Complex.zero_lt_real.mpr (by linarith [hs.1])
    · simp only [↓reduceIte]
      exact Complex.zero_lt_real.mpr (by linarith [hs.2])
  have hconj : singleQubitAvgState ψ =
      U * singleQubitAvgState (canonicalQubitState s) * Uᴴ := by
    have hpure : ∀ b : Bool,
        pureState (ψ b) = U * pureState (canonicalQubitState s b) * Uᴴ := fun b ↦ by
      rw [← hUψ b]
      ext p q
      simp only [pureState_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.mulVec, dotProduct, Fintype.sum_bool, star_add, star_mul']
      ring
    rw [singleQubitAvgState, singleQubitAvgState, hpure false, hpure true, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
  rw [hconj]
  have hUunit : IsUnit U :=
    isUnit_iff_exists.mpr
      ⟨Uᴴ, Matrix.mem_unitaryGroup_iff.mp hU, Matrix.mem_unitaryGroup_iff'.mp hU⟩
  exact hUunit.posDef_star_right_conjugate_iff.mpr hcanon

/-- `singleQubitEnsemble`'s average state is `singleQubitAvgState`. -/
theorem singleQubitEnsemble_avgState {s : ℝ} (ψ : Bool → EuclideanSpace ℂ Bool)
    (hψ : IsQubitEncoding ψ s) :
    (singleQubitEnsemble ψ hψ).avgState = singleQubitAvgState ψ := by
  rw [QuantumEnsemble.avgState_eq_sum, Fintype.sum_bool, add_comm]
  simp only [singleQubitEnsemble, QuantumEnsemble.weightedState_eq, singleQubitAvgState, one_div,
    Complex.ofReal_inv, Complex.ofReal_ofNat, smul_add]

/-- For `canonicalQubitState s`, the single-qubit PGM effect `M_i` equals `|+⟩⟨+|` for `i = false`
and `|-⟩⟨-|` for `i = true`. -/
theorem singleQubitPGM_effect_canonical {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (b : Bool) :
    (singleQubitEnsemble (canonicalQubitState s)
        (isQubitEncoding_canonicalQubitState ⟨by linarith [hs.1], hs.2.le⟩)).pgmPOVM.effect b =
      Matrix.of fun p q ↦ if b ∧ (p ≠ q) then -(2⁻¹ : ℂ) else (2⁻¹ : ℂ) := by
  have hψ := isQubitEncoding_canonicalQubitState ⟨by linarith [hs.1], hs.2.le⟩
  have hpos : (singleQubitEnsemble (canonicalQubitState s) hψ).avgState.PosDef := by
    rw [singleQubitEnsemble_avgState]; exact posDef_singleQubitAvgState hs hψ
  rw [QuantumEnsemble.pgmPOVM_effect_of_posDef _ hpos, QuantumEnsemble.pgmOperator_eq,
    singleQubitEnsemble_avgState]
  have h1 : 0 < (1 + s) / 2 := by linarith [hs.1]
  have h2 : 0 < (1 - s) / 2 := by linarith [hs.2]
  let Dinv : Matrix Bool Bool ℂ :=
    diagonal fun j : Bool ↦
      if j then ((Real.sqrt ((1 - s) / 2))⁻¹ : ℂ) else ((Real.sqrt ((1 + s) / 2))⁻¹ : ℂ)
  have hDinv_eq : posSemidefInvSqrt (singleQubitAvgState (canonicalQubitState s)) = Dinv := by
    refine posSemidefInvSqrt_unique_of_posDef (posDef_singleQubitAvgState hs hψ) ?_ ?_
    · rw [Matrix.posSemidef_diagonal_iff]
      intro j; cases j
      · simp only [Bool.false_eq_true, ↓reduceIte, ← Complex.ofReal_inv]
        exact Complex.zero_le_real.mpr (inv_nonneg.mpr (Real.sqrt_nonneg _))
      · simp only [↓reduceIte, ← Complex.ofReal_inv]
        exact Complex.zero_le_real.mpr (inv_nonneg.mpr (Real.sqrt_nonneg _))
    · rw [singleQubitAvgState_canonical ⟨by linarith [hs.1], hs.2.le⟩]
      dsimp only [Dinv]
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext j; cases j
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hs1 : (Real.sqrt ((1 + s) / 2) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h1).ne'
        have hsq : (((1 + s) / 2 : ℝ) : ℂ) =
            (Real.sqrt ((1 + s) / 2) : ℂ) * (Real.sqrt ((1 + s) / 2) : ℂ) := by
          norm_cast; exact (Real.mul_self_sqrt h1.le).symm
        rw [hsq]; field_simp [hs1]
      · simp only [↓reduceIte]
        have hs2 : (Real.sqrt ((1 - s) / 2) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h2).ne'
        have hsq : (((1 - s) / 2 : ℝ) : ℂ) =
            (Real.sqrt ((1 - s) / 2) : ℂ) * (Real.sqrt ((1 - s) / 2) : ℂ) := by
          norm_cast; exact (Real.mul_self_sqrt h2.le).symm
        rw [hsq]; field_simp [hs2]
  rw [hDinv_eq]
  have hs1 : (Real.sqrt ((1 + s) / 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h1).ne'
  have hs2 : (Real.sqrt ((1 - s) / 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h2).ne'
  ext p q
  dsimp only [Dinv]
  simp only [singleQubitEnsemble, QuantumEnsemble.weightedState_eq, Matrix.mul_smul,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, pureState_apply,
    canonicalQubitState, Matrix.of_apply, smul_eq_mul, one_div,
    Complex.ofReal_inv, Complex.ofReal_ofNat]
  cases b <;> cases p <;> cases q <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, false_and, true_and, ne_eq,
      not_true_eq_false, not_false_eq_true, star_neg, Complex.star_def, Complex.conj_ofReal] <;>
    field_simp [hs1, hs2]

/-- Single-qubit PGM outcome probabilities for ANY qubit encoding `ψ` with inner product
`s ∈ (0, 1)`: outcome `y` on input `|ψ_x⟩` occurs with probability `p = (1 + √(1 - s²))/2` if
`y = x` and `1 - p` if `y ≠ x`. -/
theorem singleQubitPGM_densityProb {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    {ψ : Bool → EuclideanSpace ℂ Bool} (hψ : IsQubitEncoding ψ s) (x y : Bool) :
    (singleQubitEnsemble ψ hψ).pgmPOVM.densityProb (pureState (ψ x)) y =
      if y = x then singleQubitOptProb s else 1 - singleQubitOptProb s := by
  obtain ⟨U, hU, hUψ⟩ := exists_unitary_qubitEncoding hs hψ
  let ψc := canonicalQubitState s
  have hψc : IsQubitEncoding ψc s :=
    isQubitEncoding_canonicalQubitState ⟨by linarith [hs.1], hs.2.le⟩
  -- Relate `singleQubitEnsemble ψ` to `conjUnitary` of `singleQubitEnsemble ψc`.
  have hU_pure : ∀ b : Bool, pureState (ψ b) = U * pureState (ψc b) * Uᴴ := fun b ↦ by
    rw [← hUψ b]
    ext p q
    simp only [pureState_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.mulVec, dotProduct, Fintype.sum_bool, star_add, star_mul']
    ring
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hUU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have havg : (singleQubitEnsemble ψ hψ).avgState =
      U * (singleQubitEnsemble ψc hψc).avgState * Uᴴ := by
    rw [singleQubitEnsemble_avgState, singleQubitEnsemble_avgState, singleQubitAvgState,
      singleQubitAvgState, hU_pure false, hU_pure true, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_add, Matrix.add_mul]
  have hinv_conj : posSemidefInvSqrt (singleQubitEnsemble ψ hψ).avgState =
      U * posSemidefInvSqrt (singleQubitEnsemble ψc hψc).avgState * Uᴴ := by
    have hpos_ψ : (singleQubitEnsemble ψ hψ).avgState.PosDef := by
      rw [singleQubitEnsemble_avgState]; exact posDef_singleQubitAvgState hs hψ
    have hpos_c : (singleQubitEnsemble ψc hψc).avgState.PosDef := by
      rw [singleQubitEnsemble_avgState]; exact posDef_singleQubitAvgState hs hψc
    refine posSemidefInvSqrt_unique_of_posDef hpos_ψ
      (posSemidef_posSemidefInvSqrt.mul_mul_conjTranspose_same U) ?_
    rw [havg]
    calc
      U * posSemidefInvSqrt (singleQubitEnsemble ψc hψc).avgState * Uᴴ *
          (U * (singleQubitEnsemble ψc hψc).avgState * Uᴴ) *
          (U * posSemidefInvSqrt (singleQubitEnsemble ψc hψc).avgState * Uᴴ)
          = U * (posSemidefInvSqrt (singleQubitEnsemble ψc hψc).avgState * (Uᴴ * U) *
              (singleQubitEnsemble ψc hψc).avgState * (Uᴴ * U) *
              posSemidefInvSqrt (singleQubitEnsemble ψc hψc).avgState) * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (posSemidefInvSqrt (singleQubitEnsemble ψc hψc).avgState *
            (singleQubitEnsemble ψc hψc).avgState *
            posSemidefInvSqrt (singleQubitEnsemble ψc hψc).avgState) * Uᴴ := by
            rw [hUU', Matrix.mul_one, Matrix.mul_one]
      _ = U * 1 * Uᴴ := by
            rw [posSemidefInvSqrt_mul_self_mul_invSqrt hpos_c.posSemidef,
              supportProj_eq_one_of_posDef hpos_c]
      _ = 1 := by rw [Matrix.mul_one, hUU]
  have heff_conj : (singleQubitEnsemble ψ hψ).pgmPOVM.effect y =
      U * (singleQubitEnsemble ψc hψc).pgmPOVM.effect y * Uᴴ := by
    have hpos_ψ : (singleQubitEnsemble ψ hψ).avgState.PosDef := by
      rw [singleQubitEnsemble_avgState]; exact posDef_singleQubitAvgState hs hψ
    have hpos_c : (singleQubitEnsemble ψc hψc).avgState.PosDef := by
      rw [singleQubitEnsemble_avgState]; exact posDef_singleQubitAvgState hs hψc
    rw [QuantumEnsemble.pgmPOVM_effect_of_posDef _ hpos_ψ,
      QuantumEnsemble.pgmPOVM_effect_of_posDef _ hpos_c,
      QuantumEnsemble.pgmOperator_eq, QuantumEnsemble.pgmOperator_eq, hinv_conj]
    have hw : (singleQubitEnsemble ψ hψ).weightedState y =
        U * (singleQubitEnsemble ψc hψc).weightedState y * Uᴴ := by
      simp only [singleQubitEnsemble, QuantumEnsemble.weightedState_eq, hU_pure y, Matrix.mul_smul,
        Matrix.smul_mul]
    rw [hw]
    calc
      U * posSemidefInvSqrt (singleQubitEnsemble ψc hψc).avgState * Uᴴ *
          (U * (singleQubitEnsemble ψc hψc).weightedState y * Uᴴ) *
          (U * posSemidefInvSqrt (singleQubitEnsemble ψc hψc).avgState * Uᴴ)
          = U * (posSemidefInvSqrt (singleQubitEnsemble ψc hψc).avgState * (Uᴴ * U) *
              (singleQubitEnsemble ψc hψc).weightedState y * (Uᴴ * U) *
              posSemidefInvSqrt (singleQubitEnsemble ψc hψc).avgState) * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (posSemidefInvSqrt (singleQubitEnsemble ψc hψc).avgState *
            (singleQubitEnsemble ψc hψc).weightedState y *
            posSemidefInvSqrt (singleQubitEnsemble ψc hψc).avgState) * Uᴴ := by
            rw [hUU', Matrix.mul_one, Matrix.mul_one]
  -- Reduce trace to the canonical encoding.
  have hprob_eq : (singleQubitEnsemble ψ hψ).pgmPOVM.densityProb (pureState (ψ x)) y =
      (singleQubitEnsemble ψc hψc).pgmPOVM.densityProb (pureState (ψc x)) y := by
    rw [POVM.densityProb, POVM.densityProb, heff_conj, hU_pure x]
    have htr : (U * (singleQubitEnsemble ψc hψc).pgmPOVM.effect y * Uᴴ *
        (U * pureState (ψc x) * Uᴴ)).trace =
        ((singleQubitEnsemble ψc hψc).pgmPOVM.effect y * pureState (ψc x)).trace := by
      calc
        (U * (singleQubitEnsemble ψc hψc).pgmPOVM.effect y * Uᴴ *
            (U * pureState (ψc x) * Uᴴ)).trace
            = (U * (singleQubitEnsemble ψc hψc).pgmPOVM.effect y * (Uᴴ * U) *
                pureState (ψc x) * Uᴴ).trace := by simp only [Matrix.mul_assoc]
        _ = (U * (singleQubitEnsemble ψc hψc).pgmPOVM.effect y * pureState (ψc x) * Uᴴ).trace := by
              rw [hUU', Matrix.mul_one]
        _ = (Uᴴ * (U * (singleQubitEnsemble ψc hψc).pgmPOVM.effect y *
              pureState (ψc x))).trace := Matrix.trace_mul_comm _ _
        _ = ((Uᴴ * U) * (singleQubitEnsemble ψc hψc).pgmPOVM.effect y *
              pureState (ψc x)).trace := by simp only [Matrix.mul_assoc]
        _ = ((singleQubitEnsemble ψc hψc).pgmPOVM.effect y * pureState (ψc x)).trace := by
              rw [hUU', Matrix.one_mul]
    rw [htr]
  rw [hprob_eq, POVM.densityProb, singleQubitPGM_effect_canonical hs y]
  have h1 : 0 ≤ (1 + s) / 2 := by linarith [hs.1]
  have h2 : 0 ≤ (1 - s) / 2 := by linarith [hs.2]
  have hprod : Real.sqrt ((1 + s) / 2) * Real.sqrt ((1 - s) / 2) =
      Real.sqrt (1 - s ^ 2) / 2 := by
    rw [← Real.sqrt_mul h1, show (1 + s) / 2 * ((1 - s) / 2) = (1 - s ^ 2) / 4 by ring,
      Real.sqrt_div (by nlinarith [hs.1, hs.2]), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hhalf : (2⁻¹ : ℂ) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [Matrix.trace, Fintype.sum_bool]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_bool, Matrix.of_apply,
    pureState_apply, ψc, canonicalQubitState, singleQubitOptProb, hhalf]
  cases x <;> cases y <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, false_and, true_and, ne_eq,
      not_true_eq_false, not_false_eq_true, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re] <;>
    nlinarith [Real.mul_self_sqrt h1, Real.mul_self_sqrt h2, hprod]

/-- Trace norm of `|ψ₀⟩⟨ψ₀| + |ψ₁⟩⟨ψ₁|` equals `2`. -/
theorem traceNorm_pureState_add {s : ℝ} {ψ : Bool → EuclideanSpace ℂ Bool}
    (hψ : IsQubitEncoding ψ s) :
    (pureState (ψ false) + pureState (ψ true)).traceNorm = 2 := by
  have hpsd : (pureState (ψ false) + pureState (ψ true)).PosSemidef :=
    (posSemidef_pureState _).add (posSemidef_pureState _)
  unfold Matrix.traceNorm
  have hsqrt : CFC.sqrt ((pureState (ψ false) + pureState (ψ true))ᴴ *
      (pureState (ψ false) + pureState (ψ true))) = pureState (ψ false) + pureState (ψ true) := by
    rw [hpsd.isHermitian.eq]
    exact CFC.sqrt_unique rfl hpsd.nonneg
  rw [hsqrt, Matrix.trace_add, trace_pureState, trace_pureState, hψ.norm_eq_one false,
    hψ.norm_eq_one true]
  norm_num

/-- Trace norm of `|ψ₀⟩⟨ψ₀| - |ψ₁⟩⟨ψ₁|` equals `2 √(1 - s²)` for `s ∈ (0, 1)`. -/
theorem traceNorm_pureState_sub {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    {ψ : Bool → EuclideanSpace ℂ Bool} (hψ : IsQubitEncoding ψ s) :
    (pureState (ψ false) - pureState (ψ true)).traceNorm = 2 * Real.sqrt (1 - s ^ 2) := by
  obtain ⟨U, hU, hUψ⟩ := exists_unitary_qubitEncoding hs hψ
  let ψc := canonicalQubitState s
  have hU_pure : ∀ b : Bool, pureState (ψ b) = U * pureState (ψc b) * Uᴴ := fun b ↦ by
    rw [← hUψ b]
    ext p q
    simp only [pureState_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.mulVec, dotProduct, Fintype.sum_bool, star_add, star_mul']
    ring
  rw [hU_pure false, hU_pure true, ← Matrix.sub_mul, ← Matrix.mul_sub,
    Matrix.traceNorm_isometry_conj (Matrix.mem_unitaryGroup_iff'.mp hU)]
  have h1 : 0 ≤ (1 + s) / 2 := by linarith [hs.1]
  have h2 : 0 ≤ (1 - s) / 2 := by linarith [hs.2]
  have hprod : Real.sqrt ((1 + s) / 2) * Real.sqrt ((1 - s) / 2) =
      Real.sqrt (1 - s ^ 2) / 2 := by
    rw [← Real.sqrt_mul h1, show (1 + s) / 2 * ((1 - s) / 2) = (1 - s ^ 2) / 4 by ring,
      Real.sqrt_div (by nlinarith [hs.1, hs.2]), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  -- Explicitly compute `Δᴴ * Δ = (1 - s²) • 1`.
  let Δ := pureState (ψc false) - pureState (ψc true)
  have hΔ_sq : Δᴴ * Δ = (((1 - s ^ 2 : ℝ) : ℂ)) • (1 : Matrix Bool Bool ℂ) := by
    have hΔ_entry :
        Δ = Matrix.of fun p q ↦ if p = q then (0 : ℂ) else (Real.sqrt (1 - s ^ 2) : ℂ) := by
      ext p q
      cases p <;> cases q <;>
        simp only [Δ, Matrix.sub_apply, pureState_apply, ψc, canonicalQubitState,
          Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Matrix.of_apply,
          star_neg, Complex.star_def, Complex.conj_ofReal]
      · ring
      · norm_cast; linarith
      · norm_cast; linarith
      · ring
    rw [hΔ_entry]
    ext p q
    rw [Matrix.mul_apply, Fintype.sum_bool]
    cases p <;> cases q <;>
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
        Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Complex.star_def, Complex.conj_ofReal,
        map_zero, mul_zero, zero_mul, add_zero, zero_add, smul_eq_mul, mul_one]
    · rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by nlinarith [hs.1, hs.2])]
    · rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by nlinarith [hs.1, hs.2])]
  unfold Matrix.traceNorm
  change (CFC.sqrt (Δᴴ * Δ)).trace.re = _
  rw [hΔ_sq]
  have hsqrt : CFC.sqrt ((((1 - s ^ 2 : ℝ) : ℂ)) • (1 : Matrix Bool Bool ℂ)) =
      (Real.sqrt (1 - s ^ 2) : ℂ) • (1 : Matrix Bool Bool ℂ) := by
    have hpsd : ((Real.sqrt (1 - s ^ 2) : ℂ) • (1 : Matrix Bool Bool ℂ)).PosSemidef := by
      have h : (Real.sqrt (1 - s ^ 2) : ℂ) • (1 : Matrix Bool Bool ℂ) =
          Real.sqrt (1 - s ^ 2) • (1 : Matrix Bool Bool ℂ) := by
        ext p q; simp [Complex.real_smul]
      rw [h]
      exact Matrix.PosSemidef.one.smul (Real.sqrt_nonneg _)
    refine CFC.sqrt_unique ?_ hpsd.nonneg
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    congr 1
    norm_cast
    exact Real.mul_self_sqrt (by nlinarith [hs.1, hs.2])
  rw [hsqrt, Matrix.trace_smul, Matrix.trace_one, Fintype.card_bool]
  simp [mul_comm]

/-- Single-qubit PGM is optimal and achieves `singleQubitOptProb s = (1 + √(1 - s²)) / 2`. -/
theorem singleQubitEnsemble_pgm_eq_opt {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    {ψ : Bool → EuclideanSpace ℂ Bool} (hψ : IsQubitEncoding ψ s) :
    (singleQubitEnsemble ψ hψ).pgmSuccessProb = singleQubitOptProb s ∧
      (singleQubitEnsemble ψ hψ).optSuccessProb = singleQubitOptProb s := by
  constructor
  · rw [QuantumEnsemble.pgmSuccessProb_eq, QuantumEnsemble.successProb_eq_sum, Fintype.sum_bool]
    have hst : ∀ b : Bool, (singleQubitEnsemble ψ hψ).state b = pureState (ψ b) := fun _ ↦ rfl
    have hpr : ∀ b : Bool, (singleQubitEnsemble ψ hψ).prob b = 1 / 2 := fun _ ↦ rfl
    rw [hst true, hst false, hpr true, hpr false,
      singleQubitPGM_densityProb hs hψ true true, singleQubitPGM_densityProb hs hψ false false]
    simp only [↓reduceIte]
    ring
  · rw [helstrom_two_state_optSuccessProb]
    have hsub : (singleQubitEnsemble ψ hψ).weightedState false -
        (singleQubitEnsemble ψ hψ).weightedState true =
        (2⁻¹ : ℂ) • (pureState (ψ false) - pureState (ψ true)) := by
      simp only [singleQubitEnsemble, QuantumEnsemble.weightedState_eq, one_div, Complex.ofReal_inv,
        Complex.ofReal_ofNat, smul_sub]
    rw [hsub, Matrix.traceNorm_smul, traceNorm_pureState_sub hs hψ]
    have hnorm : ‖(2⁻¹ : ℂ)‖ = 1 / 2 := by norm_num
    rw [hnorm, singleQubitOptProb]
    ring

end SingleQubit

section BooleanEnsembleAndMainResults

/-- The preimage `S_b = f⁻¹(b) ⊆ {0, 1}^n` of a Boolean value `b : Bool`. -/
def preimageSet {n : ℕ} (f : BooleanFunction n) (b : Bool) : Finset (BitString n) :=
  Finset.univ.filter fun x ↦ f x = b

/-- Membership in `preimageSet f b` is equivalent to `f x = b`. -/
@[simp]
theorem mem_preimageSet {n : ℕ} {f : BooleanFunction n} {b : Bool} {x : BitString n} :
    x ∈ preimageSet f b ↔ f x = b := by
  simp [preimageSet]

private theorem disjoint_preimageSet {n : ℕ} (f : BooleanFunction n) :
    Disjoint (preimageSet f false) (preimageSet f true) := by
  rw [Finset.disjoint_left]
  intro x h0 h1
  simp only [preimageSet, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
  rw [h0] at h1
  exact Bool.false_ne_true h1

private theorem union_preimageSet {n : ℕ} (f : BooleanFunction n) :
    preimageSet f false ∪ preimageSet f true = Finset.univ := by
  ext x
  simp only [preimageSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  cases f x <;> simp

/-- The two preimage sets partition `{0, 1}^n`, so `|S₀| + |S₁| = 2^n`. -/
theorem card_preimageSet_add {n : ℕ} (f : BooleanFunction n) :
    (preimageSet f false).card + (preimageSet f true).card = 2 ^ n := by
  rw [← Finset.card_union_of_disjoint (disjoint_preimageSet f), union_preimageSet f,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- The mixed quantum state `σ_b` (`eq:states`) for `b : Bool`, defaulting to the maximally mixed
state `2⁻ⁿ I` when `S_b = ∅` (where its prior weight `p_b = |S_b| / 2^n` vanishes). -/
noncomputable def booleanState {n : ℕ} (f : BooleanFunction n)
    (ψ : Bool → EuclideanSpace ℂ Bool) (b : Bool) : Matrix (BitString n) (BitString n) ℂ :=
  if (preimageSet f b).Nonempty then
    (((preimageSet f b).card : ℝ)⁻¹ : ℂ) • ∑ x ∈ preimageSet f b, pureState (prodQubitState ψ x)
  else
    (((2 ^ n : ℝ)⁻¹ : ℂ)) • (1 : Matrix (BitString n) (BitString n) ℂ)

/-- When `preimageSet f b` is nonempty, `booleanState f ψ b` is the uniform mixture of the pure
states in `S_b`. -/
theorem booleanState_of_nonempty {n : ℕ} {f : BooleanFunction n}
    (ψ : Bool → EuclideanSpace ℂ Bool) {b : Bool} (hne : (preimageSet f b).Nonempty) :
    booleanState f ψ b =
      (((preimageSet f b).card : ℝ)⁻¹ : ℂ) •
        ∑ x ∈ preimageSet f b, pureState (prodQubitState ψ x) := by
  simp [booleanState, hne]

/-- `booleanState f ψ b` is always a valid density matrix. -/
theorem isDensityMatrix_booleanState {n : ℕ} (f : BooleanFunction n)
    {ψ : Bool → EuclideanSpace ℂ Bool} {s : ℝ} (hψ : IsQubitEncoding ψ s) (b : Bool) :
    IsDensityMatrix (booleanState f ψ b) := by
  unfold booleanState
  split_ifs with hne
  · refine ⟨?_, ?_⟩
    · have hsmul : (((preimageSet f b).card : ℝ)⁻¹ : ℂ) •
          ∑ x ∈ preimageSet f b, pureState (prodQubitState ψ x) =
          ((preimageSet f b).card : ℝ)⁻¹ •
          ∑ x ∈ preimageSet f b, pureState (prodQubitState ψ x) := by
        ext z w; simp [Complex.real_smul]
      rw [hsmul]
      exact (Matrix.posSemidef_sum _ fun x _ ↦ posSemidef_pureState _).smul
        (inv_nonneg.mpr (Nat.cast_nonneg _))
    · rw [Matrix.trace_smul, Matrix.trace_sum]
      have htr : ∀ x ∈ preimageSet f b, (pureState (prodQubitState ψ x)).trace = 1 := fun x _ ↦ by
        rw [trace_pureState, norm_prodQubitState hψ]; norm_num
      rw [Finset.sum_congr rfl htr, Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
      have hpos : ((preimageSet f b).card : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
      exact inv_mul_cancel₀ hpos
  · refine ⟨?_, ?_⟩
    · have hsmul : (((2 ^ n : ℝ)⁻¹ : ℂ)) • (1 : Matrix (BitString n) (BitString n) ℂ) =
          (2 ^ n : ℝ)⁻¹ • (1 : Matrix (BitString n) (BitString n) ℂ) := by
        ext z w; simp [Complex.real_smul]
      rw [hsmul]
      exact Matrix.PosSemidef.one.smul (inv_nonneg.mpr (by positivity))
    · rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, smul_eq_mul]
      push_cast
      have h2n : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
      exact inv_mul_cancel₀ h2n

/-- **Equation `eq:boolean-ensemble`**: the Boolean ensemble `{(p₀, σ₀), (p₁, σ₁)}` associated
with `f : {0,1}^n → {0,1}` and qubit encoding `ψ`. -/
noncomputable def booleanEnsemble {n : ℕ} (f : BooleanFunction n)
    {s : ℝ} (ψ : Bool → EuclideanSpace ℂ Bool) (hψ : IsQubitEncoding ψ s) :
    QuantumEnsemble Bool (BitString n) where
  prob b := ((preimageSet f b).card : ℝ) / (2 ^ n : ℝ)
  state b := booleanState f ψ b
  prob_nonneg _ := div_nonneg (Nat.cast_nonneg _) (by positivity)
  sum_prob := by
    rw [Fintype.sum_bool, add_comm, ← add_div]
    have hcard : ((preimageSet f false).card : ℝ) + ((preimageSet f true).card : ℝ) =
        (2 ^ n : ℝ) := by exact_mod_cast card_preimageSet_add f
    rw [hcard, div_self (by positivity)]
  isDensityMatrix b := isDensityMatrix_booleanState f hψ b

/-- Prior probability of `booleanEnsemble` on outcome `b`. -/
@[simp]
theorem booleanEnsemble_prob {n : ℕ} (f : BooleanFunction n)
    {s : ℝ} (ψ : Bool → EuclideanSpace ℂ Bool) (hψ : IsQubitEncoding ψ s) (b : Bool) :
    (booleanEnsemble f ψ hψ).prob b = ((preimageSet f b).card : ℝ) / (2 ^ n : ℝ) := by rfl

/-- State of `booleanEnsemble` on outcome `b`. -/
@[simp]
theorem booleanEnsemble_state {n : ℕ} (f : BooleanFunction n)
    {s : ℝ} (ψ : Bool → EuclideanSpace ℂ Bool) (hψ : IsQubitEncoding ψ s) (b : Bool) :
    (booleanEnsemble f ψ hψ).state b = booleanState f ψ b := by rfl

/-- The weighted state `p_b σ_b` equals `2⁻ⁿ ∑_{x ∈ S_b} |ψ_x⟩⟨ψ_x|` unconditionally (even when
`S_b = ∅`). -/
theorem booleanEnsemble_weightedState {n : ℕ} (f : BooleanFunction n)
    {s : ℝ} (ψ : Bool → EuclideanSpace ℂ Bool) (hψ : IsQubitEncoding ψ s) (b : Bool) :
    (booleanEnsemble f ψ hψ).weightedState b =
      (((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) • ∑ x ∈ preimageSet f b, pureState (prodQubitState ψ x) := by
  simp only [booleanEnsemble, QuantumEnsemble.weightedState_eq, booleanState]
  split_ifs with hne
  · rw [smul_smul]
    congr 1
    have hne0 : ((preimageSet f b).card : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
    push_cast
    field_simp [hne0]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- The average state of the Boolean ensemble equals `ρ^{⊗ n}` (`main.tex:381`). -/
theorem booleanEnsemble_avgState {n : ℕ} (f : BooleanFunction n)
    {s : ℝ} (ψ : Bool → EuclideanSpace ℂ Bool) (hψ : IsQubitEncoding ψ s) :
    (booleanEnsemble f ψ hψ).avgState = tensorOp fun _ : Fin n ↦ singleQubitAvgState ψ := by
  rw [QuantumEnsemble.avgState_eq_sum, Fintype.sum_bool, add_comm, booleanEnsemble_weightedState,
    booleanEnsemble_weightedState, ← smul_add,
    ← Finset.sum_union (disjoint_preimageSet f), union_preimageSet f]
  have hsum : ∑ x : BitString n, pureState (prodQubitState ψ x) =
      tensorOp fun _ : Fin n ↦ pureState (ψ false) + pureState (ψ true) := by
    rw [Finset.sum_congr rfl fun x _ ↦ pureState_prodQubitState ψ x,
      sum_tensorOp_eq_tensorOp_add (fun _ b ↦ pureState (ψ b))]
  rw [hsum]
  ext z w
  simp only [Matrix.smul_apply, tensorOp, Matrix.of_apply, singleQubitAvgState, smul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  rw [inv_pow]

/-- For `s ∈ (0, 1)`, the average state of the Boolean ensemble is positive definite. -/
theorem posDef_booleanEnsemble_avgState {n : ℕ} (f : BooleanFunction n)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    {ψ : Bool → EuclideanSpace ℂ Bool} (hψ : IsQubitEncoding ψ s) :
    (booleanEnsemble f ψ hψ).avgState.PosDef := by
  rw [booleanEnsemble_avgState]
  exact posDef_tensorOp fun _ ↦ posDef_singleQubitAvgState hs hψ

/-- The product measurement operator `M_y = ⨂_{i=1}^n M_{y_i}` of the greedy strategy. -/
noncomputable def greedyOutcomeOp {n : ℕ} {s : ℝ} (ψ : Bool → EuclideanSpace ℂ Bool)
    (hψ : IsQubitEncoding ψ s) (y : BitString n) : Matrix (BitString n) (BitString n) ℂ :=
  tensorOp fun i ↦ (singleQubitEnsemble ψ hψ).pgmPOVM.effect (y i)

/-- The greedy strategy POVM `M_b^{greedy} = ∑_{y ∈ S_b} M_y` (`main.tex:363-370`). -/
noncomputable def greedyPOVM {n : ℕ} (f : BooleanFunction n) {s : ℝ}
    (ψ : Bool → EuclideanSpace ℂ Bool) (hψ : IsQubitEncoding ψ s) : POVM Bool (BitString n) where
  effect b := ∑ y ∈ preimageSet f b, greedyOutcomeOp ψ hψ y
  posSemidef b :=
    Matrix.posSemidef_sum _ fun y _ ↦
      posSemidef_tensorOp fun i ↦ (singleQubitEnsemble ψ hψ).pgmPOVM.posSemidef (y i)
  sum_effect := by
    rw [Fintype.sum_bool, add_comm]
    have hdisj : Disjoint (preimageSet f false) (preimageSet f true) := by
      rw [Finset.disjoint_left]
      intro x h0 h1
      simp only [preimageSet, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
      rw [h0] at h1; exact Bool.false_ne_true h1
    have hunion : preimageSet f false ∪ preimageSet f true = Finset.univ := by
      ext x; simp only [preimageSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]; cases f x <;> simp
    rw [← Finset.sum_union hdisj, hunion]
    simp only [greedyOutcomeOp]
    rw [sum_tensorOp_eq_tensorOp_add, ← tensorOp_one n]
    congr 1; funext i
    have hsum := (singleQubitEnsemble ψ hψ).pgmPOVM.sum_effect
    rw [Fintype.sum_bool, add_comm] at hsum
    exact hsum

/-- **Operator decomposition of Theorem `thm:pgm-local`** (`main.tex:402-407`): for any encoding
`ψ` with overlap `s ∈ (0, 1)`, the PGM POVM of the Boolean ensemble is literally identical to
the greedy local POVM `greedyPOVM`. -/
theorem pgmPOVM_eq_greedyPOVM {n : ℕ} (f : BooleanFunction n) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    {ψ : Bool → EuclideanSpace ℂ Bool} (hψ : IsQubitEncoding ψ s) :
    (booleanEnsemble f ψ hψ).pgmPOVM = greedyPOVM f ψ hψ := by
  apply POVM.ext
  intro b
  have hpos_avg := posDef_booleanEnsemble_avgState f hs hψ
  have hpos_one := posDef_singleQubitAvgState hs hψ
  rw [QuantumEnsemble.pgmPOVM_effect_of_posDef _ hpos_avg, QuantumEnsemble.pgmOperator_eq,
    booleanEnsemble_avgState, posSemidefInvSqrt_tensorOp (fun _ ↦ hpos_one),
    booleanEnsemble_weightedState, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum,
    Finset.sum_mul, Finset.smul_sum]
  dsimp only [greedyPOVM]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [pureState_prodQubitState, tensorOp_mul, tensorOp_mul]
  dsimp only [greedyOutcomeOp]
  have heff : ∀ i : Fin n, (singleQubitEnsemble ψ hψ).pgmPOVM.effect (y i) =
      (2⁻¹ : ℂ) • (posSemidefInvSqrt (singleQubitAvgState ψ) * pureState (ψ (y i)) *
        posSemidefInvSqrt (singleQubitAvgState ψ)) := fun i ↦ by
    have hpos_s : (singleQubitEnsemble ψ hψ).avgState.PosDef := by
      rw [singleQubitEnsemble_avgState]; exact hpos_one
    rw [QuantumEnsemble.pgmPOVM_effect_of_posDef _ hpos_s, QuantumEnsemble.pgmOperator_eq,
      singleQubitEnsemble_avgState]
    simp only [singleQubitEnsemble, QuantumEnsemble.weightedState_eq, one_div, Complex.ofReal_inv,
      Complex.ofReal_ofNat, Matrix.mul_smul, Matrix.smul_mul]
  ext z w
  simp only [Matrix.smul_apply, tensorOp, Matrix.of_apply, heff, smul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  rw [inv_pow]

/-- Exact local-probability formula for the greedy strategy (`eq:local_success`):
`∑_x 2⁻ⁿ ∑_{y : f y = f x} p^{n - d(x,y)} (1 - p)^{d(x,y)}`. -/
theorem greedyPOVM_successProb_eq_hamming_sum {n : ℕ} (f : BooleanFunction n)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    {ψ : Bool → EuclideanSpace ℂ Bool} (hψ : IsQubitEncoding ψ s) :
    (booleanEnsemble f ψ hψ).successProb (greedyPOVM f ψ hψ) =
      (2 ^ n : ℝ)⁻¹ * ∑ x : BitString n, ∑ y ∈ preimageSet f (f x),
        (singleQubitOptProb s) ^ (n - hammingDist x y) *
          (1 - singleQubitOptProb s) ^ hammingDist x y := by
  have htr_xy : ∀ x y : BitString n,
      (greedyOutcomeOp ψ hψ y * pureState (prodQubitState ψ x)).trace.re =
        (singleQubitOptProb s) ^ (n - hammingDist x y) *
          (1 - singleQubitOptProb s) ^ hammingDist x y := by
    intro x y
    rw [greedyOutcomeOp, pureState_prodQubitState, tensorOp_mul, trace_tensorOp]
    have htr_i : ∀ i : Fin n,
        ((singleQubitEnsemble ψ hψ).pgmPOVM.effect (y i) * pureState (ψ (x i))).trace =
          ((if y i = x i then singleQubitOptProb s else 1 - singleQubitOptProb s : ℝ) : ℂ) := by
      intro i
      have hpsd : (pureState (ψ (x i))).PosSemidef := posSemidef_pureState _
      have hnn := ((singleQubitEnsemble ψ hψ).pgmPOVM.posSemidef (y i)).trace_mul_nonneg hpsd
      have hre := singleQubitPGM_densityProb hs hψ (x i) (y i)
      rw [POVM.densityProb] at hre
      exact Complex.ext (by simpa using hre) (Complex.nonneg_iff.mp hnn).2.symm
    rw [Finset.prod_congr rfl fun i _ ↦ htr_i i, ← Complex.ofReal_prod, Complex.ofReal_re]
    have hprod_eq : ∏ i : Fin n,
          (if y i = x i then singleQubitOptProb s else 1 - singleQubitOptProb s) =
        ∏ i : Fin n,
          (if x i ≠ y i then 1 - singleQubitOptProb s else singleQubitOptProb s) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases h : x i = y i <;> simp [h, eq_comm]
    rw [hprod_eq, Finset.prod_ite, Finset.prod_const, Finset.prod_const, mul_comm]
    congr 2
    have hcard : (Finset.univ.filter fun i : Fin n ↦ ¬x i ≠ y i).card +
        (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i).card = n := by
      simpa [not_not] using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n))) (p := fun i ↦ ¬x i ≠ y i)
    unfold hammingDist
    omega
  rw [QuantumEnsemble.successProb_eq_sum_re_trace]
  have hterm : ∀ b : Bool,
      ((greedyPOVM f ψ hψ).effect b * (booleanEnsemble f ψ hψ).weightedState b).trace.re =
        (2 ^ n : ℝ)⁻¹ * ∑ x ∈ preimageSet f b, ∑ y ∈ preimageSet f b,
          (singleQubitOptProb s) ^ (n - hammingDist x y) *
            (1 - singleQubitOptProb s) ^ hammingDist x y := by
    intro b
    rw [booleanEnsemble_weightedState]
    dsimp only [greedyPOVM]
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun x _ ↦ htr_xy x y
  rw [Finset.sum_congr rfl fun b _ ↦ hterm b, ← Finset.mul_sum]
  congr 1
  rw [Fintype.sum_bool, add_comm]
  have h0 : ∑ x ∈ preimageSet f false, ∑ y ∈ preimageSet f false,
        (singleQubitOptProb s) ^ (n - hammingDist x y) *
          (1 - singleQubitOptProb s) ^ hammingDist x y =
      ∑ x ∈ preimageSet f false, ∑ y ∈ preimageSet f (f x),
        (singleQubitOptProb s) ^ (n - hammingDist x y) *
          (1 - singleQubitOptProb s) ^ hammingDist x y := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [(Finset.mem_filter.mp hx).2]
  have h1 : ∑ x ∈ preimageSet f true, ∑ y ∈ preimageSet f true,
        (singleQubitOptProb s) ^ (n - hammingDist x y) *
          (1 - singleQubitOptProb s) ^ hammingDist x y =
      ∑ x ∈ preimageSet f true, ∑ y ∈ preimageSet f (f x),
        (singleQubitOptProb s) ^ (n - hammingDist x y) *
          (1 - singleQubitOptProb s) ^ hammingDist x y := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [(Finset.mem_filter.mp hx).2]
  rw [h0, h1, ← Finset.sum_union (disjoint_preimageSet f), union_preimageSet f]

/-- **Definition 1 (`P(n, f, s, global)`)**: the globally optimal minimum-error success
probability for computing `f : {0,1}^n → {0,1}` on qubit encodings with inner product `s`. -/
noncomputable def globalSuccessProb (n : ℕ) (f : BooleanFunction n) (s : ℝ) : ℝ :=
  1 / 2 + ((((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) •
    (∑ x ∈ preimageSet f false, pureState (prodQubitState (canonicalQubitState s) x) -
      ∑ x ∈ preimageSet f true,
        pureState (prodQubitState (canonicalQubitState s) x))).traceNorm / 2

/-- **Definition 1 (`P(n, f, s, greedy)`)**: the success probability of the non-adaptive greedy
local measurement strategy for computing `f` on qubit encodings with inner product `s`. -/
noncomputable def greedySuccessProb (n : ℕ) (f : BooleanFunction n) (s : ℝ) : ℝ :=
  (2 ^ n : ℝ)⁻¹ * ∑ x : BitString n, ∑ y ∈ preimageSet f (f x),
    (singleQubitOptProb s) ^ (n - hammingDist x y) *
      (1 - singleQubitOptProb s) ^ hammingDist x y

/-- Formula expressing `greedySuccessProb` as the Hamming-distance local sum
(`eq:local_success`). -/
theorem greedySuccessProb_eq (n : ℕ) (f : BooleanFunction n) (s : ℝ) :
    greedySuccessProb n f s =
      (2 ^ n : ℝ)⁻¹ * ∑ x : BitString n, ∑ y ∈ preimageSet f (f x),
        (singleQubitOptProb s) ^ (n - hammingDist x y) *
          (1 - singleQubitOptProb s) ^ hammingDist x y := by rfl

/-- **Definition 1 (`P(n, f, s, PGM)`)**: the success probability of the pretty good measurement
for discriminating the Boolean ensemble of `f` at overlap `s`. -/
noncomputable def pgmBooleanSuccessProb (n : ℕ) (f : BooleanFunction n) (s : ℝ) : ℝ :=
  if hs : s ∈ Set.Icc (-1 : ℝ) 1 then
    (booleanEnsemble f (canonicalQubitState s)
      (isQubitEncoding_canonicalQubitState hs)).pgmSuccessProb
  else 0

/-- `globalSuccessProb n f s` equals `(booleanEnsemble f ψ hψ).optSuccessProb` for **every**
qubit encoding `ψ` with inner product `s ∈ (0, 1)`. -/
theorem globalSuccessProb_eq_optSuccessProb {n : ℕ} (f : BooleanFunction n)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    {ψ : Bool → EuclideanSpace ℂ Bool} (hψ : IsQubitEncoding ψ s) :
    globalSuccessProb n f s = (booleanEnsemble f ψ hψ).optSuccessProb := by
  obtain ⟨U, hU, hUψ⟩ := exists_unitary_qubitEncoding hs hψ
  let Un : Matrix (BitString n) (BitString n) ℂ := tensorOp fun _ : Fin n ↦ U
  have hUn : Un ∈ unitaryGroup (BitString n) ℂ := tensorOp_mem_unitaryGroup fun _ ↦ hU
  let ψc := canonicalQubitState s
  have hψc : IsQubitEncoding ψc s :=
    isQubitEncoding_canonicalQubitState ⟨by linarith [hs.1], hs.2.le⟩
  have hconj_eq : booleanEnsemble f ψ hψ = (booleanEnsemble f ψc hψc).conjUnitary Un hUn := by
    apply QuantumEnsemble.ext
    · funext b; simp [booleanEnsemble]
    · funext b
      simp only [QuantumEnsemble.conjUnitary_state, booleanEnsemble, booleanState]
      split_ifs with hne
      · rw [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have h1 := tensorOp_conj_pureState_prodQubitState U ψc x
        have h2 : prodQubitState (fun c ↦ WithLp.toLp 2 (U *ᵥ (ψc c).ofLp)) x =
            prodQubitState ψ x := by
          ext z
          simp only [prodQubitState, WithLp.ofLp_toLp]
          exact Finset.prod_congr rfl fun i _ ↦ congrArg (fun v ↦ v.ofLp (z i)) (hUψ (x i))
        exact (h2 ▸ h1).symm
      · have hUn_mul : Un * Unᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hUn
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUn_mul]
  rw [hconj_eq, QuantumEnsemble.optSuccessProb_conjUnitary, helstrom_two_state_optSuccessProb,
    booleanEnsemble_weightedState, booleanEnsemble_weightedState, ← smul_sub]
  rfl

/-- `greedySuccessProb n f s` equals `(booleanEnsemble f ψ hψ).successProb (greedyPOVM f ψ hψ)`
for **every** qubit encoding `ψ` with inner product `s ∈ (0, 1)`. -/
theorem greedySuccessProb_eq_successProb {n : ℕ} (f : BooleanFunction n)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    {ψ : Bool → EuclideanSpace ℂ Bool} (hψ : IsQubitEncoding ψ s) :
    greedySuccessProb n f s = (booleanEnsemble f ψ hψ).successProb (greedyPOVM f ψ hψ) :=
  (greedyPOVM_successProb_eq_hamming_sum f hs hψ).symm

/-- `pgmBooleanSuccessProb n f s` equals `(booleanEnsemble f ψ hψ).pgmSuccessProb` for **every**
qubit encoding `ψ` with inner product `s ∈ (0, 1)`. -/
theorem pgmBooleanSuccessProb_eq_pgmSuccessProb {n : ℕ} (f : BooleanFunction n)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    {ψ : Bool → EuclideanSpace ℂ Bool} (hψ : IsQubitEncoding ψ s) :
    pgmBooleanSuccessProb n f s = (booleanEnsemble f ψ hψ).pgmSuccessProb := by
  have hs_icc : s ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2.le⟩
  simp only [pgmBooleanSuccessProb, hs_icc, ↓reduceDIte]
  rw [QuantumEnsemble.pgmSuccessProb_eq, QuantumEnsemble.pgmSuccessProb_eq,
    pgmPOVM_eq_greedyPOVM f hs (isQubitEncoding_canonicalQubitState hs_icc),
    pgmPOVM_eq_greedyPOVM f hs hψ,
    greedyPOVM_successProb_eq_hamming_sum f hs (isQubitEncoding_canonicalQubitState hs_icc),
    greedyPOVM_successProb_eq_hamming_sum f hs hψ]

/-- **Theorem `thm:pgm-local`** (`main.tex:393-395`): for any Boolean function `f : {0,1}^n → {0,1}`
and any inner product `s ∈ (0, 1)`, the pretty good measurement achieves the same success
probability as the greedy strategy. -/
theorem pgm_eq_greedy {n : ℕ} (f : BooleanFunction n) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    pgmBooleanSuccessProb n f s = greedySuccessProb n f s := by
  have hs_icc : s ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2.le⟩
  have hψ := isQubitEncoding_canonicalQubitState hs_icc
  rw [pgmBooleanSuccessProb_eq_pgmSuccessProb f hs hψ, QuantumEnsemble.pgmSuccessProb_eq,
    pgmPOVM_eq_greedyPOVM f hs hψ, greedySuccessProb_eq_successProb f hs hψ]

/-- `greedySuccessProb n f s ≤ globalSuccessProb n f s` for all `f` and `s ∈ (0, 1)`. -/
theorem greedySuccessProb_le_globalSuccessProb {n : ℕ} (f : BooleanFunction n)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    greedySuccessProb n f s ≤ globalSuccessProb n f s := by
  have hψ := isQubitEncoding_canonicalQubitState ⟨by linarith [hs.1], hs.2.le⟩
  rw [greedySuccessProb_eq_successProb f hs hψ, globalSuccessProb_eq_optSuccessProb f hs hψ]
  exact (booleanEnsemble f _ hψ).successProb_le_optSuccessProb _

/-- **Theorem `thm:PGM`** (`main.tex:267-272`): for all Boolean functions `f : {0,1}^n → {0,1}`
(in particular for all positive integers `n`) and inner products `s ∈ (0, 1)`,
`P(n, f, s, global)^2 ≤ P(n, f, s, greedy)`. -/
theorem globalSuccessProb_sq_le_greedySuccessProb {n : ℕ} (f : BooleanFunction n)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    globalSuccessProb n f s ^ 2 ≤ greedySuccessProb n f s := by
  have hψ := isQubitEncoding_canonicalQubitState ⟨by linarith [hs.1], hs.2.le⟩
  rw [globalSuccessProb_eq_optSuccessProb f hs hψ, ← pgm_eq_greedy f hs,
    pgmBooleanSuccessProb_eq_pgmSuccessProb f hs hψ]
  exact (barnum_knill_inequality (booleanEnsemble f _ hψ)).1

/-! ### Sufficiency for Affine Boolean Functions (`thm:sufficient`) -/

/-- The affine Boolean function `x ↦ b₀ ⊕ b₁ x₁ ⊕ ⋯ ⊕ b_n x_n` (`eq:affine`). -/
def evalAffine {n : ℕ} (b₀ : Bool) (b : Fin n → Bool) (x : BitString n) : Bool :=
  xor b₀ (decide (Odd (Finset.univ.filter fun i : Fin n ↦ b i = true ∧ x i = true).card))

/-- Explicit evaluation formula for `evalAffine`. -/
theorem evalAffine_eq {n : ℕ} (b₀ : Bool) (b : Fin n → Bool) (x : BitString n) :
    evalAffine b₀ b x =
      xor b₀ (decide (Odd (Finset.univ.filter fun i : Fin n ↦ b i = true ∧ x i = true).card)) := by
  rfl

/-- A Boolean function `f : {0,1}^n → {0,1}` is **affine** if it has the form `eq:affine`. -/
def IsAffine {n : ℕ} (f : BooleanFunction n) : Prop :=
  ∃ (b₀ : Bool) (b : Fin n → Bool), ∀ x : BitString n, f x = evalAffine b₀ b x

/-- Characterization of `IsAffine`. -/
theorem isAffine_iff {n : ℕ} {f : BooleanFunction n} :
    IsAffine f ↔ ∃ (b₀ : Bool) (b : Fin n → Bool), ∀ x : BitString n, f x = evalAffine b₀ b x := by
  rfl

/-- Sign character `(-1)^{evalAffine b₀ b x}` factorizes as `(-1)^{b₀} ∏_{i} (-1)^{b_i x_i}`. -/
private theorem sign_evalAffine {R : Type*} [CommRing R] {n : ℕ} (b₀ : Bool) (b x : BitString n) :
    (if evalAffine b₀ b x then (-1 : R) else 1) =
      (if b₀ then (-1 : R) else 1) *
        ∏ i : Fin n, (if b i = true ∧ x i = true then (-1 : R) else 1) := by
  have hprod : ∏ i : Fin n, (if b i = true ∧ x i = true then (-1 : R) else 1) =
      (-1 : R) ^ (Finset.univ.filter fun i : Fin n ↦ b i = true ∧ x i = true).card := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rw [hprod, evalAffine]
  rcases Nat.even_or_odd (Finset.univ.filter fun i : Fin n ↦ b i = true ∧ x i = true).card with
    heven | hodd
  · have hnot : ¬ Odd (Finset.univ.filter fun i : Fin n ↦ b i = true ∧ x i = true).card :=
      Nat.not_odd_iff_even.mpr heven
    rw [heven.neg_one_pow, mul_one]
    cases b₀ <;> simp [hnot]
  · rw [hodd.neg_one_pow]
    cases b₀ <;> simp [hodd]

/-- Closed form of both `greedySuccessProb` and `globalSuccessProb` for an affine Boolean function
`evalAffine b₀ b`: both equal `1/2 + (√(1 - s²))^m / 2` where `m = #{i | b i = true}` (which equals
`1` when `m = 0`, i.e., for constant functions). -/
theorem affine_successProb_eq {n : ℕ} (b₀ : Bool) (b : Fin n → Bool)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    let m := (Finset.univ.filter fun i : Fin n ↦ b i = true).card
    greedySuccessProb n (evalAffine b₀ b) s = 1 / 2 + (Real.sqrt (1 - s ^ 2)) ^ m / 2 ∧
      globalSuccessProb n (evalAffine b₀ b) s = 1 / 2 + (Real.sqrt (1 - s ^ 2)) ^ m / 2 := by
  dsimp only
  let f := evalAffine b₀ b
  let m := (Finset.univ.filter fun i : Fin n ↦ b i = true).card
  let ψ := canonicalQubitState s
  have hψ : IsQubitEncoding ψ s :=
    isQubitEncoding_canonicalQubitState ⟨by linarith [hs.1], hs.2.le⟩
  constructor
  · -- Compute `greedySuccessProb` via `1_{f y = f x} = (1 + sign(f x) sign(f y)) / 2`.
    let p := singleQubitOptProb s
    have h2p : 2 * p - 1 = Real.sqrt (1 - s ^ 2) := by dsimp only [p, singleQubitOptProb]; ring
    have hinner : ∀ x : BitString n,
        ∑ y ∈ preimageSet f (f x), p ^ (n - hammingDist x y) * (1 - p) ^ hammingDist x y =
          1 / 2 + (Real.sqrt (1 - s ^ 2)) ^ m / 2 := by
      intro x
      have hprob_prod : ∀ y : BitString n,
          p ^ (n - hammingDist x y) * (1 - p) ^ hammingDist x y =
            ∏ i : Fin n, if x i = y i then p else 1 - p := by
        intro y
        have h1 : ∏ i : Fin n, (if x i = y i then p else 1 - p) =
            ∏ i : Fin n, (if x i ≠ y i then 1 - p else p) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          by_cases h : x i = y i <;> simp [h]
        rw [h1, Finset.prod_ite, Finset.prod_const, Finset.prod_const, mul_comm]
        congr 2
        have hcard : (Finset.univ.filter fun i : Fin n ↦ ¬x i ≠ y i).card +
            (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i).card = n := by
          simpa [not_not] using Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin n))) (p := fun i ↦ ¬x i ≠ y i)
        unfold hammingDist
        omega
      have hrewrite :
          ∑ y ∈ preimageSet f (f x), p ^ (n - hammingDist x y) * (1 - p) ^ hammingDist x y =
            (∑ y : BitString n, ∏ i : Fin n, (if x i = y i then p else 1 - p)) / 2 +
            (∑ y : BitString n,
              (if f x then (-1 : ℝ) else 1) * (if f y then (-1 : ℝ) else 1) *
                ∏ i : Fin n, (if x i = y i then p else 1 - p)) / 2 := by
        rw [preimageSet, Finset.sum_filter, ← add_div, ← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [hprob_prod y]
        cases f x <;> cases f y <;> simp
      rw [hrewrite]
      have hsum1 : ∑ y : BitString n, ∏ i : Fin n, (if x i = y i then p else 1 - p) = 1 := by
        rw [← Fintype.prod_sum fun i yi ↦ if x i = yi then p else 1 - p]
        refine Finset.prod_eq_one fun i _ ↦ ?_
        rw [Fintype.sum_bool]
        cases x i <;> simp
      have hsum2 : ∑ y : BitString n,
            (if f x then (-1 : ℝ) else 1) * (if f y then (-1 : ℝ) else 1) *
              ∏ i : Fin n, (if x i = y i then p else 1 - p) =
          (Real.sqrt (1 - s ^ 2)) ^ m := by
        have hterm : ∀ y : BitString n,
            (if f x then (-1 : ℝ) else 1) * (if f y then (-1 : ℝ) else 1) *
              ∏ i : Fin n, (if x i = y i then p else 1 - p) =
            ∏ i : Fin n,
              ((if b i = true ∧ x i = true then (-1 : ℝ) else 1) *
                (if b i = true ∧ y i = true then (-1 : ℝ) else 1) *
                (if x i = y i then p else 1 - p)) := by
          intro y
          dsimp only [f]
          rw [sign_evalAffine (R := ℝ) b₀ b x, sign_evalAffine (R := ℝ) b₀ b y]
          have hb0 : (if b₀ then (-1 : ℝ) else 1) * (if b₀ then (-1 : ℝ) else 1) = 1 := by
            cases b₀ <;> norm_num
          calc
            (if b₀ then (-1 : ℝ) else 1) *
                (∏ i : Fin n, if b i = true ∧ x i = true then (-1 : ℝ) else 1) *
                ((if b₀ then (-1 : ℝ) else 1) *
                  ∏ i : Fin n, if b i = true ∧ y i = true then (-1 : ℝ) else 1) *
                ∏ i : Fin n, (if x i = y i then p else 1 - p)
                = ((if b₀ then (-1 : ℝ) else 1) * (if b₀ then (-1 : ℝ) else 1)) *
                  ((∏ i : Fin n, if b i = true ∧ x i = true then (-1 : ℝ) else 1) *
                    (∏ i : Fin n, if b i = true ∧ y i = true then (-1 : ℝ) else 1) *
                    ∏ i : Fin n, (if x i = y i then p else 1 - p)) := by ring
            _ = _ := by rw [hb0, one_mul, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        rw [Finset.sum_congr rfl fun y _ ↦ hterm y,
          ← Fintype.prod_sum fun i yi ↦
            (if b i = true ∧ x i = true then (-1 : ℝ) else 1) *
              (if b i = true ∧ yi = true then (-1 : ℝ) else 1) *
              (if x i = yi then p else 1 - p)]
        have hcoord : ∀ i : Fin n,
            (∑ yi : Bool, (if b i = true ∧ x i = true then (-1 : ℝ) else 1) *
              (if b i = true ∧ yi = true then (-1 : ℝ) else 1) *
              (if x i = yi then p else 1 - p)) =
            if b i = true then Real.sqrt (1 - s ^ 2) else 1 := by
          intro i
          rw [Fintype.sum_bool]
          cases hb : b i <;> cases hx : x i <;> simp <;> linarith
        rw [Finset.prod_congr rfl fun i _ ↦ hcoord i, Finset.prod_ite, Finset.prod_const,
          Finset.prod_const_one, mul_one]
      rw [hsum1, hsum2]
    rw [greedySuccessProb, Finset.sum_congr rfl fun x _ ↦ hinner x, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h2n]
    rfl
  · -- Compute `globalSuccessProb` via factorization of `p₀ σ₀ - p₁ σ₁` and `traceNorm_tensorOp`.
    rw [globalSuccessProb]
    have hsum_diff :
        ∑ x ∈ preimageSet f false, pureState (prodQubitState ψ x) -
          ∑ x ∈ preimageSet f true, pureState (prodQubitState ψ x) =
        (if b₀ then (-1 : ℂ) else 1) •
          tensorOp fun i : Fin n ↦
            if b i = true then pureState (ψ false) - pureState (ψ true)
            else pureState (ψ false) + pureState (ψ true) := by
      have hsplit : ∑ x ∈ preimageSet f false, pureState (prodQubitState ψ x) -
            ∑ x ∈ preimageSet f true, pureState (prodQubitState ψ x) =
          ∑ x : BitString n, (if f x then (-1 : ℂ) else 1) • pureState (prodQubitState ψ x) := by
        rw [← union_preimageSet f, Finset.sum_union (disjoint_preimageSet f)]
        have h0 : ∑ x ∈ preimageSet f false,
              (if f x then (-1 : ℂ) else 1) • pureState (prodQubitState ψ x) =
            ∑ x ∈ preimageSet f false, pureState (prodQubitState ψ x) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [(Finset.mem_filter.mp hx).2]; simp
        have h1 : ∑ x ∈ preimageSet f true,
              (if f x then (-1 : ℂ) else 1) • pureState (prodQubitState ψ x) =
            -∑ x ∈ preimageSet f true, pureState (prodQubitState ψ x) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [(Finset.mem_filter.mp hx).2]; simp
        rw [h0, h1, sub_eq_add_neg]
      rw [hsplit]
      have hterm : ∀ x : BitString n,
          (if f x then (-1 : ℂ) else 1) • pureState (prodQubitState ψ x) =
            (if b₀ then (-1 : ℂ) else 1) •
              tensorOp fun i : Fin n ↦
                (if b i = true ∧ x i = true then (-1 : ℂ) else 1) • pureState (ψ (x i)) := by
        intro x
        dsimp only [f]
        rw [sign_evalAffine (R := ℂ) b₀ b x, pureState_prodQubitState]
        ext z w
        simp only [Matrix.smul_apply, tensorOp, Matrix.of_apply, smul_eq_mul,
          Finset.prod_mul_distrib, mul_assoc]
      rw [Finset.sum_congr rfl fun x _ ↦ hterm x, ← Finset.smul_sum,
        sum_tensorOp_eq_tensorOp_add
          fun i bi ↦ (if b i = true ∧ bi = true then (-1 : ℂ) else 1) • pureState (ψ bi)]
      congr 2; funext i
      cases hb : b i <;> simp [sub_eq_add_neg]
    rw [hsum_diff, Matrix.traceNorm_smul, Matrix.traceNorm_smul, traceNorm_tensorOp]
    have hnorm1 : ‖(((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ)‖ = (2 ^ n : ℝ)⁻¹ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hnorm2 : ‖(if b₀ then (-1 : ℂ) else 1)‖ = 1 := by cases b₀ <;> norm_num
    have hcoord : ∀ i : Fin n,
        (if b i = true then pureState (ψ false) - pureState (ψ true)
          else pureState (ψ false) + pureState (ψ true)).traceNorm =
        if b i = true then 2 * Real.sqrt (1 - s ^ 2) else 2 := by
      intro i
      cases hb : b i
      · simp only [Bool.false_eq_true, ↓reduceIte, traceNorm_pureState_add hψ]
      · simp only [↓reduceIte, traceNorm_pureState_sub hs hψ]
    rw [hnorm1, hnorm2, one_mul, Finset.prod_congr rfl fun i _ ↦ hcoord i, Finset.prod_ite,
      Finset.prod_const, Finset.prod_const, mul_pow]
    have hcard : m + (Finset.univ.filter fun i : Fin n ↦ ¬b i = true).card = n := by
      simpa [m] using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n))) (p := fun i ↦ b i = true)
    have hpow : (2 : ℝ) ^ m * (2 : ℝ) ^ (Finset.univ.filter fun i : Fin n ↦ ¬b i = true).card =
        (2 : ℝ) ^ n := by rw [← pow_add, hcard]
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    calc
      1 / 2 + (2 ^ n : ℝ)⁻¹ *
          ((2 : ℝ) ^ m * (Real.sqrt (1 - s ^ 2)) ^ m *
            (2 : ℝ) ^ (Finset.univ.filter fun i : Fin n ↦ ¬b i = true).card) / 2
          = 1 / 2 + (2 ^ n : ℝ)⁻¹ * ((2 : ℝ) ^ n * (Real.sqrt (1 - s ^ 2)) ^ m) / 2 := by
            linear_combination (2 ^ n : ℝ)⁻¹ * (Real.sqrt (1 - s ^ 2)) ^ m / 2 * hpow
      _ = 1 / 2 + (Real.sqrt (1 - s ^ 2)) ^ m / 2 := by field_simp [h2n]

/-- **Theorem `thm:sufficient` (Sufficiency)** (`main.tex:281-292`): for any affine Boolean
function `f : {0,1}^n → {0,1}` and any `s ∈ (0, 1)`, the greedy strategy is globally optimal:
`P(n, f, s, greedy) = P(n, f, s, global)`. -/
theorem greedySuccessProb_eq_globalSuccessProb_of_isAffine {n : ℕ} {f : BooleanFunction n}
    (hf : IsAffine f) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    greedySuccessProb n f s = globalSuccessProb n f s := by
  obtain ⟨b₀, b, hfb⟩ := hf
  have heq : f = evalAffine b₀ b := funext hfb
  subst heq
  obtain ⟨h1, h2⟩ := affine_successProb_eq b₀ b hs
  rw [h1, h2]

end BooleanEnsembleAndMainResults

end Papers.arxiv_2603_05452
