module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oren Akresh, Jacob Beckey, "Tight Bounds
   for Purity and Product Testing from Partial Transposition", arXiv:2608.27217,
   https://arxiv.org/abs/2608.27217. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_27217.ProductTesting
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Vacuity Witnesses for PPT-BOTH Purity and Product Testing

Provides unconditional, non-degenerate joint-hypothesis witnesses confirming that every main
theorem in `Papers.arxiv_2608_27217` is genuinely non-vacuous on its intended domain:

1. **Concrete nontrivial PPT-BOTH measurements (`d = 2, n = 2`)** witnessing the joint hypotheses
   of Theorem 1, Proposition 3, and Theorem 4 bias bounds with nontrivial effects `0 ≠ M ≠ 1`.
2. **Constructive PPT-BOTH `ε`-purity tester in arbitrary dimension `d ≥ 1`** via single-copy
   state tomography and classical postprocessing (`exists_pptBoth_purityTester`), jointly
   witnessing the hypotheses of Theorem 1 and Proposition 3 sample-complexity lower bounds
   (e.g., at `d = 2, ε = 1 / 4`).
3. **Constructive PPT-BOTH `ε`-product tester in arbitrary dimension `d ≥ 1`** by running the
   tomographic purity tester on subsystem `A` (`exists_pptBoth_productTester`), jointly
   witnessing all hypotheses of Theorem 4's sample-complexity lower bound (e.g., at `d = 10,
   ε = 1 / 4`, where `8 / (1 - ε²)² ≤ d`).

## Main results

* `Papers.arxiv_2608_27217.witness_purity_bias_nonvacuous`
* `Papers.arxiv_2608_27217.witness_product_bias_nonvacuous`
* `Papers.arxiv_2608_27217.exists_pptBoth_purityTester`
* `Papers.arxiv_2608_27217.exists_pptBoth_productTester`
* `Papers.arxiv_2608_27217.witness_purity_tester_nonvacuous`
* `Papers.arxiv_2608_27217.witness_product_tester_nonvacuous`
-/

public section

namespace Papers.arxiv_2608_27217

open Matrix Cslib.Quantum
open scoped ComplexOrder Kronecker MatrixOrder

variable {ι : Type*}

/-! ### Concrete rank-1 computational-basis PPT-BOTH measurement witnesses -/

/-- For any unit vector `v`, the complementary projector `1 - |v⟩⟨v|` is positive semidefinite. -/
private theorem posSemidef_one_sub_pureState [Fintype ι] [DecidableEq ι]
    {v : EuclideanSpace ℂ ι} (hv : ‖v‖ = 1) : (1 - pureState v).PosSemidef := by
  have hP2 : pureState v * pureState v = pureState v := pureState_mul_self_of_norm_eq_one v hv
  have hQh : (1 - pureState v).IsHermitian :=
    isHermitian_one.sub (posSemidef_pureState v).isHermitian
  have hQ2 : (1 - pureState v) * (1 - pureState v) = 1 - pureState v := by
    rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hP2]
    abel
  have heq : 1 - pureState v = (1 - pureState v)ᴴ * (1 - pureState v) := by rw [hQh.eq, hQ2]
  rw [heq]
  exact posSemidef_conjTranspose_mul_self _

/-- Two-outcome computational-basis projection POVM
`{|i₀^{⊗ n}⟩⟨i₀^{⊗ n}|, 1 - |i₀^{⊗ n}⟩⟨i₀^{⊗ n}|}` on `(ℂ^ι)^{⊗ n}`. -/
noncomputable def computationalZeroPOVM [Fintype ι] [DecidableEq ι] (i₀ : ι) (n : ℕ) :
    POVM Bool (Fin n → ι) where
  effect b :=
    match b with
    | true => pureState (ket (fun _ : Fin n => i₀))
    | false => 1 - pureState (ket (fun _ : Fin n => i₀))
  posSemidef b := by
    cases b
    · exact posSemidef_one_sub_pureState (norm_ket _)
    · exact posSemidef_pureState _
  sum_effect := by
    rw [Fintype.sum_bool]
    exact add_sub_cancel _ _

/-- `computationalZeroPOVM` is PPT-BOTH for every `n` and `i₀`. -/
theorem isPPTBothPOVM_computationalZeroPOVM [Fintype ι] [DecidableEq ι] (i₀ : ι) (n : ℕ) :
    IsPPTBothPOVM (computationalZeroPOVM i₀ n) := by
  have htp : pureState (ket (fun _ : Fin n => i₀)) = tensorPower n (pureState (ket i₀)) := by
    ext x y
    rw [pureState_apply, tensorPower_apply]
    by_cases hx : x = fun _ => i₀
    · subst hx
      by_cases hy : y = fun _ => i₀
      · subst hy
        simp [pureState_apply, ket_apply]
      · have hne : ∃ j : Fin n, y j ≠ i₀ := by
          by_contra h
          push Not at h
          exact hy (funext h)
        obtain ⟨j, hj⟩ := hne
        have hprod : (∏ k : Fin n, pureState (ket i₀) i₀ (y k)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by simp [pureState_apply, ket_apply, hj])
        rw [hprod, ket_apply, ket_apply, ite_eq_left rfl, ite_eq_right hy, star_zero, mul_zero]
    · have hne : ∃ j : Fin n, x j ≠ i₀ := by
        by_contra h
        push Not at h
        exact hx (funext h)
      obtain ⟨j, hj⟩ := hne
      have hprod : (∏ k : Fin n, pureState (ket i₀) (x k) (y k)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [pureState_apply, ket_apply, hj])
      rw [hprod, ket_apply, ite_eq_right hx, zero_mul]
  have hT : (pureState (ket i₀))ᵀ = pureState (ket i₀) := by
    ext a b
    simp only [Matrix.transpose_apply, pureState_apply, ket_apply]
    by_cases ha : a = i₀ <;> by_cases hb : b = i₀ <;> simp [ha, hb]
  rw [isPPTBothPOVM_iff, isPPTBothEffect_iff]
  intro S
  change (partialTranspose S (pureState (ket (fun _ : Fin n => i₀)))).PosSemidef ∧
    (1 - partialTranspose S (pureState (ket (fun _ : Fin n => i₀)))).PosSemidef
  have hfix : partialTranspose S (pureState (ket (fun _ : Fin n => i₀))) =
      pureState (ket (fun _ : Fin n => i₀)) := by
    rw [htp, partialTranspose_tensorPower S _ hT]
  rw [hfix]
  exact ⟨(computationalZeroPOVM i₀ n).posSemidef true,
    (computationalZeroPOVM i₀ n).posSemidef false⟩

/-- Non-degenerate joint-hypothesis witness for the Theorem 1 and Proposition 3 bias bounds at
`d = 2, n = 2`: there exists a nontrivial PPT-BOTH POVM `P` with `P.effect true ≠ 0` and
`P.effect true ≠ 1`. -/
theorem witness_purity_bias_nonvacuous :
    ∃ P : POVM Bool (Fin 2 → Fin 2),
      IsPPTBothPOVM P ∧ P.effect true ≠ 0 ∧ P.effect true ≠ 1 := by
  refine ⟨computationalZeroPOVM (0 : Fin 2) 2, isPPTBothPOVM_computationalZeroPOVM 0 2, ?_, ?_⟩
  · intro h0
    have := congrFun (congrFun h0 (fun _ => 0)) (fun _ => 0)
    simp [computationalZeroPOVM, pureState_apply, ket_apply] at this
  · intro h1
    have := congrFun (congrFun h1 (fun _ => 1)) (fun _ => 1)
    have hne : (fun _ : Fin 2 => (1 : Fin 2)) ≠ (fun _ : Fin 2 => (0 : Fin 2)) := by
      intro h; exact absurd (congrFun h 0) (by decide)
    simp [computationalZeroPOVM, pureState_apply, ket_apply, hne] at this

/-- Non-degenerate joint-hypothesis witness for the Theorem 4 bipartite bias bound at
`d = 2, n = 2`: there exists a nontrivial PPT-BOTH effect `M` on `(ℂ² ⊗ ℂ²)^{⊗ 2}` with
`M ≠ 0` and `M ≠ 1`. -/
theorem witness_product_bias_nonvacuous :
    ∃ M : Matrix (Fin 2 → Fin 2 × Fin 2) (Fin 2 → Fin 2 × Fin 2) ℂ,
      IsPPTBothEffect M ∧ M ≠ 0 ∧ M ≠ 1 := by
  refine ⟨(computationalZeroPOVM ((0 : Fin 2), (0 : Fin 2)) 2).effect true,
    (isPPTBothPOVM_iff _).mp (isPPTBothPOVM_computationalZeroPOVM (0, 0) 2), ?_, ?_⟩
  · intro h0
    have := congrFun (congrFun h0 (fun _ => (0, 0))) (fun _ => (0, 0))
    simp [computationalZeroPOVM, pureState_apply, ket_apply] at this
  · intro h1
    have := congrFun (congrFun h1 (fun _ => (1, 1))) (fun _ => (1, 1))
    have hne : (fun _ : Fin 2 => ((1 : Fin 2), (1 : Fin 2))) ≠
        (fun _ : Fin 2 => ((0 : Fin 2), (0 : Fin 2))) := by
      intro h; exact absurd (congrArg Prod.fst (congrFun h 0)) (by decide)
    simp [computationalZeroPOVM, pureState_apply, ket_apply, hne] at this

/-! ### Product-POVM classical postprocessing is PPT-BOTH -/

/-- Heterogeneous `n`-fold tensor product `⨂_{i : Fin n} A i`. -/
def tensorProd {n : ℕ} (A : Fin n → Matrix ι ι ℂ) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  Matrix.of fun x y => ∏ i : Fin n, A i (x i) (y i)

@[simp]
private theorem tensorProd_apply {n : ℕ} (A : Fin n → Matrix ι ι ℂ) (x y : Fin n → ι) :
    tensorProd A x y = ∏ i : Fin n, A i (x i) (y i) := by
  rfl

/-- Transpose preserves positive semidefiniteness for complex matrices. -/
private theorem posSemidef_transpose [Finite ι] {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    Aᵀ.PosSemidef := by
  classical
  have := Fintype.ofFinite ι
  let S := CFC.sqrt A
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hS_herm : Sᴴ = S := hS_psd.isHermitian.eq
  have hS2 : Sᴴ * S = A := by rw [hS_herm]; exact CFC.sqrt_mul_sqrt_self A hA.nonneg
  let T : Matrix ι ι ℂ := Matrix.of fun i j => star (S i j)
  have hEq : Aᵀ = Tᴴ * T := by
    ext i j
    rw [Matrix.transpose_apply, ← hS2, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_star, T]
    ring
  rw [hEq]
  exact posSemidef_conjTranspose_mul_self T

/-- Heterogeneous tensor product preserves positive semidefiniteness. -/
private theorem posSemidef_tensorProd [Finite ι] {n : ℕ} {A : Fin n → Matrix ι ι ℂ}
    (hA : ∀ i, (A i).PosSemidef) : (tensorProd A).PosSemidef := by
  classical
  have := Fintype.ofFinite ι
  let S : Fin n → Matrix ι ι ℂ := fun i => CFC.sqrt (A i)
  have hS2 : ∀ i, (S i)ᴴ * S i = A i := fun i => by
    have hpsd : (S i).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (A i))
    rw [hpsd.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self (A i) (hA i).nonneg
  have hEq : tensorProd A = (tensorProd S)ᴴ * tensorProd S := by
    ext x y
    simp only [tensorProd_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_prod,
      ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (i : Fin n) (a : ι) => star (S i a (x i)) * S i a (y i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← hS2 i, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => rfl
  rw [hEq]
  exact posSemidef_conjTranspose_mul_self (tensorProd S)

/-- Partial transposition acts site-wise on a heterogeneous tensor product. -/
private theorem partialTranspose_tensorProd {n : ℕ} (S : Finset (Fin n))
    (A : Fin n → Matrix ι ι ℂ) :
    partialTranspose S (tensorProd A) =
      tensorProd (fun i => if i ∈ S then (A i)ᵀ else A i) := by
  ext x y
  simp only [partialTranspose_apply, tensorProd_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · simp [hi, Matrix.transpose_apply]
  · simp [hi]

/-- Trace of `tensorProd A * tensorPower n ρ` factors multiplicatively. -/
private theorem trace_tensorProd_mul_tensorPower [Fintype ι] {n : ℕ}
    (A : Fin n → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    (tensorProd A * tensorPower n ρ).trace = ∏ i : Fin n, (A i * ρ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, tensorProd_apply, tensorPower_apply]
  have hinner : ∀ x : Fin n → ι,
      (∑ y : Fin n → ι, (∏ i : Fin n, A i (x i) (y i)) * ∏ i : Fin n, ρ (y i) (x i)) =
        ∏ i : Fin n, ∑ b : ι, A i (x i) b * ρ b (x i) := by
    intro x
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (fun (i : Fin n) (b : ι) => A i (x i) b * ρ b (x i))).symm
  simp_rw [hinner]
  exact (Fintype.prod_sum (fun (i : Fin n) (a : ι) => ∑ b : ι, A i a b * ρ b a)).symm

/-- Nonadaptive single-copy measurement protocol with classical postprocessing `accept`. -/
noncomputable def classicalPostprocessPOVM [Fintype ι] [DecidableEq ι] {n : ℕ}
    (E : Fin n → POVM Bool ι) (accept : (Fin n → Bool) → Bool) :
    POVM Bool (Fin n → ι) where
  effect b :=
    ∑ s : Fin n → Bool, if accept s = b then tensorProd (fun i => (E i).effect (s i)) else 0
  posSemidef b := by
    refine Finset.sum_induction _
      (fun X : Matrix (Fin n → ι) (Fin n → ι) ℂ => X.PosSemidef)
      (fun _ _ => PosSemidef.add) PosSemidef.zero fun s _ => ?_
    by_cases h : accept s = b
    · rw [ite_eq_left h]
      exact posSemidef_tensorProd fun i => (E i).posSemidef (s i)
    · rw [ite_eq_right h]
      exact PosSemidef.zero
  sum_effect := by
    rw [Finset.sum_comm]
    have hinner : ∀ s : Fin n → Bool,
        (∑ b : Bool, if accept s = b then tensorProd (fun i => (E i).effect (s i)) else 0) =
          tensorProd (fun i => (E i).effect (s i)) := fun s => by
      simp
    simp_rw [hinner]
    ext x y
    simp only [Matrix.sum_apply, tensorProd_apply]
    rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) => (E i).effect b (x i) (y i))]
    have hone : ∀ i : Fin n,
        (∑ b : Bool, (E i).effect b (x i) (y i)) = (1 : Matrix ι ι ℂ) (x i) (y i) := fun i => by
      have h := congrFun (congrFun (E i).sum_effect (x i)) (y i)
      simpa [Matrix.sum_apply] using h
    simp_rw [hone]
    rw [Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy
      simp
    · have hne : ∃ i : Fin n, x i ≠ y i := by
        by_contra h
        push Not at h
        exact hxy (funext h)
      obtain ⟨i, hi⟩ := hne
      rw [ite_eq_right hxy]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Every single-copy product POVM with classical postprocessing is PPT-BOTH. -/
theorem isPPTBothPOVM_classicalPostprocessPOVM [Fintype ι] [DecidableEq ι] {n : ℕ}
    (E : Fin n → POVM Bool ι) (accept : (Fin n → Bool) → Bool) :
    IsPPTBothPOVM (classicalPostprocessPOVM E accept) := by
  have hpt_psd : ∀ (S : Finset (Fin n)) (b : Bool),
      (partialTranspose S ((classicalPostprocessPOVM E accept).effect b)).PosSemidef := by
    intro S b
    change (partialTranspose S
        (∑ s : Fin n → Bool,
          if accept s = b then tensorProd (fun i => (E i).effect (s i)) else 0)).PosSemidef
    rw [partialTranspose_sum]
    refine Finset.sum_induction _
      (fun X : Matrix (Fin n → ι) (Fin n → ι) ℂ => X.PosSemidef)
      (fun _ _ => PosSemidef.add) PosSemidef.zero fun s _ => ?_
    by_cases h : accept s = b
    · rw [ite_eq_left h, partialTranspose_tensorProd]
      refine posSemidef_tensorProd fun i => ?_
      by_cases hi : i ∈ S
      · rw [ite_eq_left hi]
        exact posSemidef_transpose ((E i).posSemidef (s i))
      · rw [ite_eq_right hi]
        exact (E i).posSemidef (s i)
    · rw [ite_eq_right h]
      have h0 : partialTranspose S (0 : Matrix (Fin n → ι) (Fin n → ι) ℂ) = 0 := by
        ext x y; simp [partialTranspose_apply]
      rw [h0]
      exact PosSemidef.zero
  rw [isPPTBothPOVM_iff, isPPTBothEffect_iff]
  intro S
  refine ⟨hpt_psd S true, ?_⟩
  have hfalse : (classicalPostprocessPOVM E accept).effect false =
      1 - (classicalPostprocessPOVM E accept).effect true := by
    have hsum := (classicalPostprocessPOVM E accept).sum_effect
    rw [Fintype.sum_bool] at hsum
    exact eq_sub_of_add_eq' hsum
  have hpt := hpt_psd S false
  rwa [hfalse, partialTranspose_sub, partialTranspose_one] at hpt

/-- Acceptance probability of `classicalPostprocessPOVM E accept` on `ρ^{⊗ n}`. -/
private theorem densityProb_classicalPostprocessPOVM_tensorPower [Fintype ι] [DecidableEq ι]
    {n : ℕ} (E : Fin n → POVM Bool ι) (accept : (Fin n → Bool) → Bool)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    (classicalPostprocessPOVM E accept).densityProb (tensorPower n ρ) true =
      ∑ s : Fin n → Bool,
        if accept s = true then ∏ i : Fin n, (E i).densityProb ρ (s i) else 0 := by
  rw [POVM.densityProb]
  change ((∑ s : Fin n → Bool,
      if accept s = true then tensorProd (fun i => (E i).effect (s i)) else 0) *
        tensorPower n ρ).trace.re = _
  rw [Finset.sum_mul, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : accept s = true
  · rw [ite_eq_left h, ite_eq_left h, trace_tensorProd_mul_tensorPower]
    have hreal : ∀ i : Fin n,
        ((E i).effect (s i) * ρ).trace = (((E i).densityProb ρ (s i) : ℝ) : ℂ) := fun i => by
      have him := trace_mul_im_eq_zero_of_isHermitian ((E i).posSemidef (s i)).isHermitian
        hρ.isHermitian
      apply Complex.ext
      · rfl
      · simpa using him
    simp_rw [hreal]
    rw [← Complex.ofReal_prod, Complex.ofReal_re]
  · rw [ite_eq_right h, ite_eq_right h, Matrix.zero_mul, trace_zero, Complex.zero_re]

/-! ### Elementary finite-sum Chebyshev and union-bound inequalities -/

/-- Empirical mean of `m` Boolean outcomes in `[0, 1]`. -/
private noncomputable def empMean {m : ℕ} (s : Fin m → Bool) : ℝ :=
  (∑ i : Fin m, if s i = true then (1 : ℝ) else 0) / (m : ℝ)

/-- `empMean s` lies in `[0, 1]`. -/
private theorem empMean_mem_Icc {m : ℕ} (hm : 1 ≤ m) (s : Fin m → Bool) :
    0 ≤ empMean s ∧ empMean s ≤ 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num) hm_pos.le
  · rw [empMean, div_le_one hm_pos]
    calc
      (∑ i : Fin m, if s i = true then (1 : ℝ) else 0)
          ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num
      _ = (m : ℝ) := by simp

/-- Normalization of product Bernoulli weights over `Fin m → Bool`. -/
private theorem sum_prod_bool_eq_one (m : ℕ) {p : Bool → ℝ} (hp : p true + p false = 1) :
    (∑ s : Fin m → Bool, ∏ i : Fin m, p (s i)) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => p b)]
  simp [hp]

/-- Finite-sum variance bound: `𝔼[(empMean s - p true)²] ≤ 1 / (4 m)`. -/
private theorem sum_prod_bool_empMean_sub_sq {m : ℕ} (hm : 1 ≤ m) {p : Bool → ℝ}
    (hp : p true + p false = 1) :
    (∑ s : Fin m → Bool, (∏ i : Fin m, p (s i)) * (empMean s - p true) ^ 2) ≤
      1 / (4 * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let g : Bool → ℝ := fun b => (if b = true then (1 : ℝ) else 0) - p true
  have hg_mean : ∑ b : Bool, p b * g b = 0 := by
    rw [Fintype.sum_bool]
    simp only [g, ↓reduceIte, Bool.false_eq_true]
    have hpf : p false = 1 - p true := by linarith
    rw [hpf]
    ring
  have hg_var : ∑ b : Bool, p b * (g b) ^ 2 = p true * p false := by
    rw [Fintype.sum_bool]
    simp only [g, ↓reduceIte, Bool.false_eq_true]
    have hpf : p false = 1 - p true := by linarith
    rw [hpf]
    ring
  have hdiff : ∀ s : Fin m → Bool,
      empMean s - p true = (m : ℝ)⁻¹ * ∑ i : Fin m, g (s i) := by
    intro s
    have hsum_g : (∑ i : Fin m, g (s i)) =
        (∑ i : Fin m, if s i = true then (1 : ℝ) else 0) - (m : ℝ) * p true := by
      simp [g, Finset.sum_sub_distrib]
    rw [empMean, hsum_g]
    field_simp [hm_pos.ne']
  have hexp :
      (∑ s : Fin m → Bool, (∏ k : Fin m, p (s k)) * (empMean s - p true) ^ 2) =
        ((m : ℝ)⁻¹) ^ 2 *
          ∑ i : Fin m, ∑ j : Fin m,
            ∑ s : Fin m → Bool, (∏ k : Fin m, p (s k)) * g (s i) * g (s j) := by
    have h1 : ∀ s : Fin m → Bool,
        (∏ k : Fin m, p (s k)) * (empMean s - p true) ^ 2 =
          ((m : ℝ)⁻¹) ^ 2 *
            ∑ i : Fin m, ∑ j : Fin m, (∏ k : Fin m, p (s k)) * g (s i) * g (s j) := by
      intro s
      rw [hdiff s, mul_pow, sq (∑ i : Fin m, g (s i)), Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl fun s _ => h1 s, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have hcross : ∀ i j : Fin m,
      (∑ s : Fin m → Bool, (∏ k : Fin m, p (s k)) * g (s i) * g (s j)) =
        if i = j then p true * p false else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      let f : Fin m → Bool → ℝ := fun k b => if k = i then p b * (g b) ^ 2 else p b
      have hterm : ∀ s : Fin m → Bool,
          (∏ k : Fin m, p (s k)) * g (s i) * g (s i) = ∏ k : Fin m, f k (s k) := by
        intro s
        rw [← Finset.mul_prod_erase Finset.univ (fun k => p (s k)) (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ (fun k => f k (s k)) (Finset.mem_univ i)]
        have hrest :
            (∏ k ∈ Finset.univ.erase i, f k (s k)) = ∏ k ∈ Finset.univ.erase i, p (s k) :=
          Finset.prod_congr rfl fun k hk => by simp [f, (Finset.mem_erase.mp hk).1]
        rw [hrest]
        simp only [f, ↓reduceIte]
        ring
      simp_rw [hterm]
      rw [← Fintype.prod_sum f, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hrest1 : (∏ k ∈ Finset.univ.erase i, ∑ b : Bool, f k b) = 1 := by
        refine Finset.prod_eq_one fun k hk => ?_
        have hne : k ≠ i := (Finset.mem_erase.mp hk).1
        simp only [f, ite_eq_right hne, Fintype.sum_bool]
        exact hp
      rw [hrest1, mul_one]
      simpa [f] using hg_var
    · rw [ite_eq_right hij]
      let f : Fin m → Bool → ℝ :=
        fun k b => if k = i then p b * g b else if k = j then p b * g b else p b
      have hterm : ∀ s : Fin m → Bool,
          (∏ k : Fin m, p (s k)) * g (s i) * g (s j) = ∏ k : Fin m, f k (s k) := by
        intro s
        have hj_mem : j ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
        rw [← Finset.mul_prod_erase Finset.univ (fun k => p (s k)) (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => p (s k)) hj_mem,
          ← Finset.mul_prod_erase Finset.univ (fun k => f k (s k)) (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => f k (s k)) hj_mem]
        have hrest :
            (∏ k ∈ (Finset.univ.erase i).erase j, f k (s k)) =
              ∏ k ∈ (Finset.univ.erase i).erase j, p (s k) :=
          Finset.prod_congr rfl fun k hk => by
            have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
            have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [f, hki, hkj]
        rw [hrest]
        simp only [f, ↓reduceIte, ite_eq_right (Ne.symm hij)]
        ring
      simp_rw [hterm]
      rw [← Fintype.prod_sum f]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simpa [f] using hg_mean
  rw [hexp]
  simp_rw [hcross]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hp_le : p true * p false ≤ 1 / 4 := by nlinarith [sq_nonneg (p true - p false)]
  calc
    ((m : ℝ)⁻¹) ^ 2 * ((m : ℝ) * (p true * p false))
        = (p true * p false) / (m : ℝ) := by field_simp [hm_pos.ne']
    _ ≤ (1 / 4) / (m : ℝ) := div_le_div_of_nonneg_right hp_le hm_pos.le
    _ = 1 / (4 * (m : ℝ)) := by ring

/-- Chebyshev tail bound for a single block of `m` i.i.d. Bernoulli trials. -/
private theorem sum_prod_bool_bad_le {m : ℕ} (hm : 1 ≤ m) {p : Bool → ℝ}
    (hp : p true + p false = 1) (hp0 : 0 ≤ p true) (hp1 : 0 ≤ p false) {δ : ℝ} (hδ : 0 < δ) :
    (∑ s : Fin m → Bool, if δ ≤ |empMean s - p true| then ∏ i : Fin m, p (s i) else 0) ≤
      1 / (4 * (m : ℝ) * δ ^ 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hpw : ∀ s : Fin m → Bool,
      (if δ ≤ |empMean s - p true| then ∏ i : Fin m, p (s i) else 0) * δ ^ 2 ≤
        (∏ i : Fin m, p (s i)) * (empMean s - p true) ^ 2 := by
    intro s
    have hprod_nn : 0 ≤ ∏ i : Fin m, p (s i) :=
      Finset.prod_nonneg fun i _ => by cases s i <;> assumption
    by_cases h : δ ≤ |empMean s - p true|
    · rw [ite_eq_left h]
      have hsq : δ ^ 2 ≤ (empMean s - p true) ^ 2 := by
        rw [← sq_abs (empMean s - p true)]
        exact pow_le_pow_left₀ hδ.le h 2
      exact mul_le_mul_of_nonneg_left hsq hprod_nn
    · rw [ite_eq_right h, zero_mul]
      exact mul_nonneg hprod_nn (sq_nonneg _)
  have hsum :
      (∑ s : Fin m → Bool, if δ ≤ |empMean s - p true| then ∏ i : Fin m, p (s i) else 0) * δ ^ 2 ≤
        1 / (4 * (m : ℝ)) := by
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum fun s _ => hpw s).trans (sum_prod_bool_empMean_sub_sq hm hp)
  rw [le_div_iff₀ (by positivity)]
  have hmul :
      (∑ s : Fin m → Bool, if δ ≤ |empMean s - p true| then ∏ i : Fin m, p (s i) else 0) *
          (4 * (m : ℝ) * δ ^ 2) =
        (4 * (m : ℝ)) *
          ((∑ s : Fin m → Bool, if δ ≤ |empMean s - p true| then ∏ i : Fin m, p (s i) else 0) *
            δ ^ 2) := by
    ring
  rw [hmul]
  have h4m : (0 : ℝ) < 4 * (m : ℝ) := by positivity
  calc
    (4 * (m : ℝ)) *
        ((∑ s : Fin m → Bool, if δ ≤ |empMean s - p true| then ∏ i : Fin m, p (s i) else 0) *
          δ ^ 2)
        ≤ (4 * (m : ℝ)) * (1 / (4 * (m : ℝ))) := mul_le_mul_of_nonneg_left hsum h4m.le
    _ = 1 := by field_simp [hm_pos.ne']

/-- Multi-block union bound over `K` independent blocks of `m` i.i.d. Bernoulli trials. -/
private theorem sum_prod_blocks_bad_le {K : Type*} [Fintype K] [DecidableEq K] {m : ℕ}
    (hm : 1 ≤ m) {p : K → Bool → ℝ} (hp : ∀ a, p a true + p a false = 1)
    (hp0 : ∀ a, 0 ≤ p a true) (hp1 : ∀ a, 0 ≤ p a false) {δ : ℝ} (hδ : 0 < δ) :
    (∑ s : K → Fin m → Bool,
        if ¬(∀ a : K, |empMean (s a) - p a true| < δ) then
          ∏ a : K, ∏ j : Fin m, p a (s a j)
        else 0) ≤
      (Fintype.card K : ℝ) / (4 * (m : ℝ) * δ ^ 2) := by
  have hpw : ∀ s : K → Fin m → Bool,
      (if ¬(∀ a : K, |empMean (s a) - p a true| < δ) then
          ∏ a : K, ∏ j : Fin m, p a (s a j)
        else 0) ≤
        ∑ a : K,
          if δ ≤ |empMean (s a) - p a true| then
            ∏ b : K, ∏ j : Fin m, p b (s b j)
          else 0 := by
    intro s
    have hw_nn : 0 ≤ ∏ b : K, ∏ j : Fin m, p b (s b j) :=
      Finset.prod_nonneg fun b _ =>
        Finset.prod_nonneg fun j _ => by cases s b j <;> [exact hp1 b; exact hp0 b]
    by_cases hbad : ¬(∀ a : K, |empMean (s a) - p a true| < δ)
    · rw [ite_eq_left hbad]
      push Not at hbad
      obtain ⟨a₀, ha₀⟩ := hbad
      have hsingle := Finset.single_le_sum (s := (Finset.univ : Finset K))
        (f := fun a : K =>
          if δ ≤ |empMean (s a) - p a true| then ∏ b : K, ∏ j : Fin m, p b (s b j) else 0)
        (fun a _ => by by_cases h : δ ≤ |empMean (s a) - p a true| <;> simp [h, hw_nn])
        (Finset.mem_univ a₀)
      simpa [ha₀] using hsingle
    · rw [ite_eq_right hbad]
      exact Finset.sum_nonneg fun a _ => by
        by_cases h : δ ≤ |empMean (s a) - p a true| <;> simp [h, hw_nn]
  refine (Finset.sum_le_sum fun s _ => hpw s).trans ?_
  rw [Finset.sum_comm]
  have hblock : ∀ a : K,
      (∑ s : K → Fin m → Bool,
          if δ ≤ |empMean (s a) - p a true| then
            ∏ b : K, ∏ j : Fin m, p b (s b j)
          else 0) ≤
        1 / (4 * (m : ℝ) * δ ^ 2) := by
    intro a
    let e : (K → Fin m → Bool) ≃ (Fin m → Bool) × ({b : K // b ≠ a} → Fin m → Bool) :=
      { toFun := fun s => (s a, fun b => s b.1)
        invFun := fun q b => if h : b = a then q.1 else q.2 ⟨b, h⟩
        left_inv := fun s => by funext b; by_cases h : b = a <;> simp [h]
        right_inv := fun q => by
          ext j
          · simp
          · simp [j.2] }
    have hsplit :
        (∑ s : K → Fin m → Bool,
            if δ ≤ |empMean (s a) - p a true| then
              ∏ b : K, ∏ j : Fin m, p b (s b j)
            else 0) =
          (∑ t : Fin m → Bool, if δ ≤ |empMean t - p a true| then ∏ j : Fin m, p a (t j) else 0) *
            (∑ r : {b : K // b ≠ a} → Fin m → Bool,
              ∏ b : {b : K // b ≠ a}, ∏ j : Fin m, p b.1 (r b j)) := by
      refine (Fintype.sum_equiv e _
          (fun q =>
            (if δ ≤ |empMean q.1 - p a true| then ∏ j : Fin m, p a (q.1 j) else 0) *
              ∏ b : {b : K // b ≠ a}, ∏ j : Fin m, p b.1 (q.2 b j))
          fun s => ?_).trans ?_
      · dsimp only [e, Equiv.coe_fn_mk]
        by_cases h : δ ≤ |empMean (s a) - p a true|
        · rw [ite_eq_left h, ite_eq_left h,
            ← Finset.mul_prod_erase Finset.univ (fun b => ∏ j : Fin m, p b (s b j))
              (Finset.mem_univ a)]
          congr 1
          exact Finset.prod_subtype (Finset.univ.erase a)
            (p := fun b => b ≠ a) (fun b => by simp)
            (fun b => ∏ j : Fin m, p b (s b j))
        · rw [ite_eq_right h, ite_eq_right h, zero_mul]
      · rw [Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
    have hrest1 :
        (∑ r : {b : K // b ≠ a} → Fin m → Bool,
            ∏ b : {b : K // b ≠ a}, ∏ j : Fin m, p b.1 (r b j)) = 1 := by
      rw [← Fintype.prod_sum (fun (b : {b : K // b ≠ a}) (t : Fin m → Bool) =>
        ∏ j : Fin m, p b.1 (t j))]
      refine Finset.prod_eq_one fun b _ => sum_prod_bool_eq_one m (hp b.1)
    rw [hsplit, hrest1, mul_one]
    exact sum_prod_bool_bad_le hm (hp a) (hp0 a) (hp1 a) hδ
  refine (Finset.sum_le_sum fun a _ => hblock a).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring_nf
  rfl

/-! ### Spectral purity bounds for `ε`-far quantum states -/

/-- Spectral decomposition of a Hermitian matrix into pure states of its eigenvectors. -/
private theorem isHermitian_eq_sum_eigenvalues_smul_pureState [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hH : ρ.IsHermitian) :
    ρ = ∑ k : ι, (hH.eigenvalues k : ℂ) • pureState (hH.eigenvectorBasis k) := by
  have hspec := hH.spectral_theorem
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hρ_eq : ρ = U * Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ)) * Uᴴ := by
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hspec
    simpa [U, Function.comp_def] using hspec
  ext i j
  conv_lhs => rw [hρ_eq]
  rw [Matrix.mul_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pureState_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  have h1 : U i k = (hH.eigenvectorBasis k).ofLp i := hH.eigenvectorUnitary_apply i k
  have h2 : U j k = (hH.eigenvectorBasis k).ofLp j := hH.eigenvectorUnitary_apply j k
  rw [h1, h2]
  ring

/-- For any Hermitian matrix `ρ`, `tr(ρ²) = ∑ k, λ_k²`. -/
private theorem re_trace_sq_eq_sum_eigenvalues_sq [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hH : ρ.IsHermitian) :
    ((ρ ^ 2).trace).re = ∑ k : ι, (hH.eigenvalues k) ^ 2 := by
  have hspec := hH.spectral_theorem
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ))
  have hU_mul : Uᴴ * U = 1 := (mem_unitaryGroup_iff').mp hH.eigenvectorUnitary.2
  have hρ_eq : ρ = U * D * Uᴴ := by
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hspec
    simpa [U, D, Function.comp_def] using hspec
  have hρ2 : (ρ ^ 2).trace = (D * D).trace := by
    rw [sq, hρ_eq]
    calc
      (U * D * Uᴴ * (U * D * Uᴴ)).trace
          = (U * (D * (Uᴴ * U) * D * Uᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = (U * (D * D * Uᴴ)).trace := by rw [hU_mul, Matrix.mul_one]
      _ = (Uᴴ * U * (D * D)).trace := by
            rw [← Matrix.mul_assoc U, trace_mul_comm _ Uᴴ, Matrix.mul_assoc]
      _ = (D * D).trace := by rw [hU_mul, Matrix.one_mul]
  rw [hρ2, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← sq, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- For any Hermitian matrix `ρ`, `tr(ρ * ρ).re = ∑ i j, ((ρ i j).re² + (ρ i j).im²)`. -/
private theorem re_trace_mul_self_eq_sum_sq_entries [Fintype ι] {ρ : Matrix ι ι ℂ}
    (hH : ρ.IsHermitian) :
    ((ρ * ρ).trace).re = ∑ i : ι, ∑ j : ι, ((ρ i j).re ^ 2 + (ρ i j).im ^ 2) := by
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hji : ρ j i = star (ρ i j) := by
    have := congrFun (congrFun hH.eq j) i
    simpa [Matrix.conjTranspose_apply] using this.symm
  rw [hji, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_apply]
  ring

/-- For any density matrix `ρ`, every entry satisfies `|(ρ i j).re| ≤ 1` and `|(ρ i j).im| ≤ 1`. -/
private theorem abs_entry_le_one_of_isDensityMatrix [Fintype ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (i j : ι) :
    |(ρ i j).re| ≤ 1 ∧ |(ρ i j).im| ≤ 1 := by
  classical
  have hH := hρ.posSemidef.isHermitian
  have htr1 : (∑ k : ι, hH.eigenvalues k) = 1 := by
    have ht := hH.trace_eq_sum_eigenvalues
    rw [hρ.trace_eq_one] at ht
    have hre := congrArg Complex.re ht
    simpa [Complex.re_sum, Complex.ofReal_re] using hre.symm
  have hlam_nn : ∀ k, 0 ≤ hH.eigenvalues k := hρ.posSemidef.eigenvalues_nonneg
  have hlam_le1 : ∀ k, hH.eigenvalues k ≤ 1 := fun k => by
    have := Finset.single_le_sum (f := hH.eigenvalues) (fun r _ => hlam_nn r) (Finset.mem_univ k)
    linarith
  have hpur_le1 : ((ρ * ρ).trace).re ≤ 1 := by
    rw [← sq, re_trace_sq_eq_sum_eigenvalues_sq hH]
    calc
      ∑ k : ι, (hH.eigenvalues k) ^ 2
          ≤ ∑ k : ι, hH.eigenvalues k :=
            Finset.sum_le_sum fun k _ => by nlinarith [hlam_nn k, hlam_le1 k]
      _ = 1 := htr1
  have hpair_le : (ρ i j).re ^ 2 + (ρ i j).im ^ 2 ≤ ((ρ * ρ).trace).re := by
    rw [re_trace_mul_self_eq_sum_sq_entries hH]
    calc
      (ρ i j).re ^ 2 + (ρ i j).im ^ 2
          ≤ ∑ j' : ι, ((ρ i j').re ^ 2 + (ρ i j').im ^ 2) :=
            Finset.single_le_sum (f := fun j' : ι => (ρ i j').re ^ 2 + (ρ i j').im ^ 2)
              (fun j' _ => by positivity) (Finset.mem_univ j)
      _ ≤ ∑ i' : ι, ∑ j' : ι, ((ρ i' j').re ^ 2 + (ρ i' j').im ^ 2) :=
            Finset.single_le_sum
              (f := fun i' : ι => ∑ j' : ι, ((ρ i' j').re ^ 2 + (ρ i' j').im ^ 2))
              (fun i' _ => Finset.sum_nonneg fun j' _ => by positivity) (Finset.mem_univ i)
  constructor
  · exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  · exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- If a density matrix `ρ` is `ε`-far from all pure states, then `tr(ρ²) ≤ 1 - ε`. -/
private theorem purity_le_one_sub_of_far_from_pure [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) {ε : ℝ}
    (hfar : ∀ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 → ε ≤ traceDistance ρ (pureState ψ)) :
    ((ρ ^ 2).trace).re ≤ 1 - ε := by
  have hH := hρ.posSemidef.isHermitian
  have hlam_nn : ∀ k, 0 ≤ hH.eigenvalues k := hρ.posSemidef.eigenvalues_nonneg
  have htr1 : (∑ k : ι, hH.eigenvalues k) = 1 := by
    have ht := hH.trace_eq_sum_eigenvalues
    rw [hρ.trace_eq_one] at ht
    have hre := congrArg Complex.re ht
    simpa [Complex.re_sum, Complex.ofReal_re] using hre.symm
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_max_image Finset.univ hH.eigenvalues Finset.univ_nonempty
  have hnorm_k₀ : ‖hH.eigenvectorBasis k₀‖ = 1 := hH.eigenvectorBasis.orthonormal.1 k₀
  have hdist_le : traceDistance ρ (pureState (hH.eigenvectorBasis k₀)) ≤ 1 - hH.eigenvalues k₀ := by
    have hsum_c : (∑ k : ι, (hH.eigenvalues k : ℂ)) = 1 := by
      rw [← Complex.ofReal_sum, htr1, Complex.ofReal_one]
    have hdiff :
        ρ - pureState (hH.eigenvectorBasis k₀) =
          ∑ k ∈ Finset.univ.erase k₀,
            (hH.eigenvalues k : ℂ) •
              (pureState (hH.eigenvectorBasis k) - pureState (hH.eigenvectorBasis k₀)) := by
      calc
        ρ - pureState (hH.eigenvectorBasis k₀)
            = (∑ k : ι, (hH.eigenvalues k : ℂ) • pureState (hH.eigenvectorBasis k)) -
                (∑ k : ι, (hH.eigenvalues k : ℂ)) • pureState (hH.eigenvectorBasis k₀) := by
                  rw [hsum_c, one_smul]
                  exact congrArg (· - pureState (hH.eigenvectorBasis k₀))
                    (isHermitian_eq_sum_eigenvalues_smul_pureState hH)
        _ = ∑ k : ι, (hH.eigenvalues k : ℂ) •
              (pureState (hH.eigenvectorBasis k) - pureState (hH.eigenvectorBasis k₀)) := by
              rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun k _ => (smul_sub _ _ _).symm
        _ = ∑ k ∈ Finset.univ.erase k₀, (hH.eigenvalues k : ℂ) •
              (pureState (hH.eigenvectorBasis k) - pureState (hH.eigenvectorBasis k₀)) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), sub_self, smul_zero, zero_add]
    have htn_sum : ∀ (s : Finset ι) (f : ι → Matrix ι ι ℂ),
        (∑ k ∈ s, f k).traceNorm ≤ ∑ k ∈ s, (f k).traceNorm := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp [Matrix.traceNorm_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (Matrix.traceNorm_add_le _ _).trans (add_le_add le_rfl ih)
    unfold traceDistance
    rw [hdiff]
    have hle1 := htn_sum (Finset.univ.erase k₀)
      (fun k => (hH.eigenvalues k : ℂ) •
        (pureState (hH.eigenvectorBasis k) - pureState (hH.eigenvectorBasis k₀)))
    have hterm : ∀ k ∈ Finset.univ.erase k₀,
        ((hH.eigenvalues k : ℂ) •
            (pureState (hH.eigenvectorBasis k) - pureState (hH.eigenvectorBasis k₀))).traceNorm ≤
          2 * hH.eigenvalues k := by
      intro k _
      rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hlam_nn k)]
      have htri :
          (pureState (hH.eigenvectorBasis k) - pureState (hH.eigenvectorBasis k₀)).traceNorm ≤
            (pureState (hH.eigenvectorBasis k)).traceNorm +
              (pureState (hH.eigenvectorBasis k₀)).traceNorm := by
        simpa [sub_eq_add_neg, Matrix.traceNorm_neg] using
          Matrix.traceNorm_add_le (pureState (hH.eigenvectorBasis k))
            (-pureState (hH.eigenvectorBasis k₀))
      have hk_tn : (pureState (hH.eigenvectorBasis k)).traceNorm = 1 := by
        rw [traceNorm_eq_trace_re_of_posSemidef (posSemidef_pureState _), trace_pureState,
          hH.eigenvectorBasis.orthonormal.1 k]
        simp
      have hk0_tn : (pureState (hH.eigenvectorBasis k₀)).traceNorm = 1 := by
        rw [traceNorm_eq_trace_re_of_posSemidef (posSemidef_pureState _), trace_pureState, hnorm_k₀]
        simp
      rw [hk_tn, hk0_tn] at htri
      nlinarith [hlam_nn k]
    have hsum_erase : (∑ k ∈ Finset.univ.erase k₀, hH.eigenvalues k) = 1 - hH.eigenvalues k₀ := by
      have := Finset.add_sum_erase Finset.univ hH.eigenvalues (Finset.mem_univ k₀)
      linarith
    have hbound : (∑ k ∈ Finset.univ.erase k₀,
        ((hH.eigenvalues k : ℂ) •
          (pureState (hH.eigenvectorBasis k) - pureState (hH.eigenvectorBasis k₀))).traceNorm) ≤
        2 * (1 - hH.eigenvalues k₀) := by
      calc
        _ ≤ ∑ k ∈ Finset.univ.erase k₀, 2 * hH.eigenvalues k := Finset.sum_le_sum hterm
        _ = 2 * ∑ k ∈ Finset.univ.erase k₀, hH.eigenvalues k := (Finset.mul_sum ..).symm
        _ = 2 * (1 - hH.eigenvalues k₀) := by rw [hsum_erase]
    linarith [hle1, hbound]
  have hlam_max : hH.eigenvalues k₀ ≤ 1 - ε := by
    have := hfar (hH.eigenvectorBasis k₀) hnorm_k₀
    linarith
  rw [re_trace_sq_eq_sum_eigenvalues_sq hH]
  calc
    ∑ k : ι, (hH.eigenvalues k) ^ 2
        ≤ ∑ k : ι, hH.eigenvalues k₀ * hH.eigenvalues k :=
          Finset.sum_le_sum fun k _ => by
            rw [sq]
            exact mul_le_mul_of_nonneg_right (hk₀ k (Finset.mem_univ k)) (hlam_nn k)
    _ = hH.eigenvalues k₀ * ∑ k : ι, hH.eigenvalues k := (Finset.mul_sum ..).symm
    _ = hH.eigenvalues k₀ := by rw [htr1, mul_one]
    _ ≤ 1 - ε := hlam_max

/-- If a bipartite unit vector `ψ` is `ε`-far from all product states (`0 < ε < 1`), then its
reduced density matrix `ψ_A = partialTraceRight (pureState ψ)` has purity at most `1 - ε²`. -/
private theorem reduced_purity_le_one_sub_sq_of_far_from_product {d : ℕ} (hd : 1 ≤ d)
    {ψ : EuclideanSpace ℂ (Fin d × Fin d)} (hψ : ‖ψ‖ = 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hfar : ∀ u v : EuclideanSpace ℂ (Fin d), ‖u‖ = 1 → ‖v‖ = 1 →
      ε ≤ traceDistance (pureState ψ) (pureState (prodState u v))) :
    ((partialTraceRight (pureState ψ) ^ 2).trace).re ≤ 1 - ε ^ 2 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let ρA : Matrix (Fin d) (Fin d) ℂ := partialTraceRight (pureState ψ)
  have hρA_psd : ρA.PosSemidef := posSemidef_partialTraceRight (posSemidef_pureState ψ)
  have hρA_tr : ρA.trace = 1 := by
    rw [trace_partialTraceRight, trace_pureState, hψ]
    simp
  have hH := hρA_psd.isHermitian
  have hlam_nn : ∀ k, 0 ≤ hH.eigenvalues k := hρA_psd.eigenvalues_nonneg
  have htr1 : (∑ k : Fin d, hH.eigenvalues k) = 1 := by
    have ht := hH.trace_eq_sum_eigenvalues
    rw [hρA_tr] at ht
    have hre := congrArg Complex.re ht
    simpa [Complex.re_sum, Complex.ofReal_re] using hre.symm
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_max_image Finset.univ hH.eigenvalues Finset.univ_nonempty
  let u : EuclideanSpace ℂ (Fin d) := hH.eigenvectorBasis k₀
  have hu : ‖u‖ = 1 := hH.eigenvectorBasis.orthonormal.1 k₀
  let z : EuclideanSpace ℂ (Fin d) :=
    WithLp.toLp 2 fun j : Fin d => ∑ i : Fin d, star (u.ofLp i) * ψ.ofLp (i, j)
  have hz_sq : ‖z‖ ^ 2 = hH.eigenvalues k₀ := by
    have hcx : inner ℂ z z = inner ℂ u (WithLp.toLp 2 (ρA *ᵥ u.ofLp)) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
        mulVec, ρA, partialTraceRight_apply, pureState_apply, z]
      simp_rw [star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ => ?_
      refine Finset.sum_congr rfl fun j _ => by ring
    have heig : WithLp.toLp 2 (ρA *ᵥ u.ofLp) = (hH.eigenvalues k₀ : ℂ) • u := by
      ext i
      have hmv := congrFun (hH.mulVec_eigenvectorBasis k₀) i
      simpa [u, RCLike.real_smul_eq_coe_smul] using hmv
    rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hu] at hcx
    have hre := congrArg Complex.re hcx
    simpa [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re] using hre
  have hlam_max : hH.eigenvalues k₀ ≤ 1 - ε ^ 2 := by
    by_cases h0 : hH.eigenvalues k₀ = 0
    · nlinarith
    · have hpos : 0 < hH.eigenvalues k₀ := lt_of_le_of_ne (hlam_nn k₀) (Ne.symm h0)
      have hz_pos : 0 < ‖z‖ := by
        by_contra hle
        push Not at hle
        have hzeq : ‖z‖ = 0 := le_antisymm hle (norm_nonneg z)
        rw [hzeq, zero_pow (by norm_num)] at hz_sq
        linarith
      let v : EuclideanSpace ℂ (Fin d) := (((‖z‖)⁻¹ : ℝ) : ℂ) • z
      have hv : ‖v‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hz_pos), inv_mul_cancel₀ hz_pos.ne']
      have hov : ‖inner ℂ (prodState u v) ψ‖ = ‖z‖ := by
        have hinner_vz : inner ℂ (prodState u v) ψ = inner ℂ v z := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
            Fintype.sum_prod_type_right, Pi.star_apply, prodState_apply, star_mul, z]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hinner_vz, inner_smul_left, inner_self_eq_norm_sq_to_K]
        simp only [Complex.conj_ofReal, RCLike.ofReal_eq_complex_ofReal]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz_pos),
          norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz_pos, sq,
          ← mul_assoc, inv_mul_cancel₀ hz_pos.ne', one_mul]
      have hdist := hfar u v hu hv
      rw [traceDistance_pureState_pureState hψ (by rw [norm_prodState, hu, hv, mul_one]),
        hov, hz_sq] at hdist
      have hsq := pow_le_pow_left₀ hε0.le hdist 2
      have h1_ge : 0 ≤ 1 - hH.eigenvalues k₀ := by
        have := Finset.single_le_sum (f := hH.eigenvalues) (fun r _ => hlam_nn r)
          (Finset.mem_univ k₀)
        linarith
      rw [Real.sq_sqrt h1_ge] at hsq
      linarith
  rw [re_trace_sq_eq_sum_eigenvalues_sq hH]
  calc
    ∑ k : Fin d, (hH.eigenvalues k) ^ 2
        ≤ ∑ k : Fin d, hH.eigenvalues k₀ * hH.eigenvalues k :=
          Finset.sum_le_sum fun k _ => by
            rw [sq]
            exact mul_le_mul_of_nonneg_right (hk₀ k (Finset.mem_univ k)) (hlam_nn k)
    _ = hH.eigenvalues k₀ * ∑ k : Fin d, hH.eigenvalues k := (Finset.mul_sum ..).symm
    _ = hH.eigenvalues k₀ := by rw [htr1, mul_one]
    _ ≤ 1 - ε ^ 2 := hlam_max

/-! ### Single-copy tomography measurement family in arbitrary dimension `d ≥ 1` -/

/-- The `d²` unit tomography probe vectors on `ℂ^d`:
- `(i, i)`: computational basis vector `|i⟩`,
- `(i, j)` with `i < j`: real superposition `(|i⟩ + |j⟩) / √2`,
- `(j, i)` with `i < j`: imaginary superposition `(|i⟩ - i |j⟩) / √2`. -/
private noncomputable def tomoVec {d : ℕ} (a : Fin d × Fin d) : EuclideanSpace ℂ (Fin d) :=
  if a.1 = a.2 then ket a.1
  else if a.1 < a.2 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket a.1 + ket a.2)
  else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket a.2 - Complex.I • ket a.1)

/-- Every tomography probe vector has unit norm. -/
private theorem norm_tomoVec {d : ℕ} (a : Fin d × Fin d) : ‖tomoVec a‖ = 1 := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hket_orth : ∀ i j : Fin d, i ≠ j → inner ℂ (ket i) (ket j) = 0 := by
    intro i j hij
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, ket_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hki : k = i
    · subst hki; simp [hij]
    · simp [hki]
  unfold tomoVec
  split_ifs with h1 h2
  · exact norm_ket a.1
  · have hne : a.1 ≠ a.2 := ne_of_lt h2
    have hsq : ‖ket a.1 + ket a.2‖ ^ 2 = Real.sqrt 2 ^ 2 := by
      have h := norm_add_sq (𝕜 := ℂ) (ket a.1) (ket a.2)
      rw [norm_ket, norm_ket, hket_orth _ _ hne, RCLike.re_eq_complex_re, Complex.zero_re] at h
      linarith [hs2_sq]
    have hnorm : ‖ket a.1 + ket a.2‖ = Real.sqrt 2 := by
      nlinarith [norm_nonneg (ket a.1 + ket a.2), hs2_pos]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs2_pos),
      hnorm, inv_mul_cancel₀ hs2_pos.ne']
  · have hne : a.2 ≠ a.1 := Ne.symm h1
    have hsq : ‖ket a.2 - Complex.I • ket a.1‖ ^ 2 = Real.sqrt 2 ^ 2 := by
      have h := norm_sub_sq (𝕜 := ℂ) (ket a.2) (Complex.I • ket a.1)
      rw [norm_ket, norm_smul, Complex.norm_I, norm_ket, inner_smul_right,
        hket_orth _ _ hne, mul_zero, RCLike.re_eq_complex_re, Complex.zero_re] at h
      linarith [hs2_sq]
    have hnorm : ‖ket a.2 - Complex.I • ket a.1‖ = Real.sqrt 2 := by
      nlinarith [norm_nonneg (ket a.2 - Complex.I • ket a.1), hs2_pos]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs2_pos),
      hnorm, inv_mul_cancel₀ hs2_pos.ne']

/-- Two-outcome projective POVM `{|v_a⟩⟨v_a|, 1 - |v_a⟩⟨v_a|}` for tomography probe `a`. -/
private noncomputable def tomoPOVM {d : ℕ} (a : Fin d × Fin d) : POVM Bool (Fin d) where
  effect b :=
    match b with
    | true => pureState (tomoVec a)
    | false => 1 - pureState (tomoVec a)
  posSemidef b := by
    cases b
    · exact posSemidef_one_sub_pureState (norm_tomoVec a)
    · exact posSemidef_pureState _
  sum_effect := by
    rw [Fintype.sum_bool]
    exact add_sub_cancel _ _

/-- Exact expectation formulas for `tomoPOVM` on any Hermitian matrix `ρ`. -/
private theorem tomoPOVM_prob_formulas {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ} (hH : ρ.IsHermitian) :
    (∀ i : Fin d, (tomoPOVM (i, i)).densityProb ρ true = (ρ i i).re) ∧
    (∀ i j : Fin d, i < j →
      (tomoPOVM (i, j)).densityProb ρ true =
        ((ρ i i).re + (ρ j j).re) / 2 + (ρ i j).re) ∧
    (∀ i j : Fin d, i < j →
      (tomoPOVM (j, i)).densityProb ρ true =
        ((ρ i i).re + (ρ j j).re) / 2 + (ρ i j).im) := by
  have hs2_inv : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, ← sq, Real.sq_sqrt (by norm_num)]
    norm_num
  have htr_pure : ∀ (v : EuclideanSpace ℂ (Fin d)),
      (pureState v * ρ).trace = ∑ r : Fin d, ∑ c : Fin d, v.ofLp r * star (v.ofLp c) * ρ c r := by
    intro v
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply]
  have hpair_sum : ∀ {i j : Fin d} (f : Fin d → ℂ),
      i ≠ j → (∀ k : Fin d, k ≠ i → k ≠ j → f k = 0) → (∑ k : Fin d, f k) = f i + f j := by
    intro i j f hij h0
    have hsub : (∑ k : Fin d, f k) = ∑ k ∈ ({i, j} : Finset (Fin d)), f k := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact h0 k hk.1 hk.2
    rw [hsub, Finset.sum_pair hij]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [POVM.densityProb]
    change (pureState (tomoVec (i, i)) * ρ).trace.re = (ρ i i).re
    rw [htr_pure]
    have hv : tomoVec (i, i) = ket i := by simp [tomoVec]
    rw [hv]
    rw [Finset.sum_eq_single i (fun r _ hr => by simp [ket_apply, hr])
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single i (fun c _ hc => by simp [ket_apply, hc])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp [ket_apply]
  · intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    have hji : ρ j i = star (ρ i j) := by
      have := congrFun (congrFun hH.eq j) i
      simpa [Matrix.conjTranspose_apply] using this.symm
    rw [POVM.densityProb]
    change (pureState (tomoVec (i, j)) * ρ).trace.re = _
    have hv : tomoVec (i, j) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket i + ket j) := by
      simp [tomoVec, hne, hij]
    rw [hv, pureState_smul, Complex.star_def, Complex.conj_ofReal, hs2_inv,
      Matrix.smul_mul, trace_smul, smul_eq_mul, htr_pure]
    have hsum :
        (∑ r : Fin d, ∑ c : Fin d,
            (ket i + ket j).ofLp r * star ((ket i + ket j).ofLp c) * ρ c r) =
          ρ i i + ρ j j + ρ i j + ρ j i := by
      have hrow : ∀ r : Fin d,
          (∑ c : Fin d, (ket i + ket j).ofLp r * star ((ket i + ket j).ofLp c) * ρ c r) =
            (ket i + ket j).ofLp r * (ρ i r + ρ j r) := by
        intro r
        rw [hpair_sum _ hne (fun c h1 h2 => by simp [ket_apply, h1, h2])]
        simp only [WithLp.ofLp_add, Pi.add_apply, ket_apply, ↓reduceIte,
          ite_eq_right hne, ite_eq_right hne.symm, add_zero, zero_add, star_one, mul_one]
        ring
      simp_rw [hrow]
      rw [hpair_sum _ hne (fun r h1 h2 => by simp [ket_apply, h1, h2])]
      simp only [WithLp.ofLp_add, Pi.add_apply, ket_apply, ↓reduceIte,
        ite_eq_right hne, ite_eq_right hne.symm, add_zero, zero_add, one_mul]
      ring
    rw [hsum, hji, show (2 : ℂ)⁻¹ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
    ring
  · intro i j hij
    have hne : j ≠ i := ne_of_gt hij
    have hnlt : ¬ j < i := not_lt.mpr hij.le
    have hji : ρ j i = star (ρ i j) := by
      have := congrFun (congrFun hH.eq j) i
      simpa [Matrix.conjTranspose_apply] using this.symm
    rw [POVM.densityProb]
    change (pureState (tomoVec (j, i)) * ρ).trace.re = _
    have hv : tomoVec (j, i) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket i - Complex.I • ket j) := by
      simp [tomoVec, hne, hnlt]
    rw [hv, pureState_smul, Complex.star_def, Complex.conj_ofReal, hs2_inv,
      Matrix.smul_mul, trace_smul, smul_eq_mul, htr_pure]
    have hsum :
        (∑ r : Fin d, ∑ c : Fin d,
            (ket i - Complex.I • ket j).ofLp r *
              star ((ket i - Complex.I • ket j).ofLp c) * ρ c r) =
          ρ i i + ρ j j + Complex.I * ρ j i - Complex.I * ρ i j := by
      have hrow : ∀ r : Fin d,
          (∑ c : Fin d,
              (ket i - Complex.I • ket j).ofLp r *
                star ((ket i - Complex.I • ket j).ofLp c) * ρ c r) =
            (ket i - Complex.I • ket j).ofLp r * (ρ i r + Complex.I * ρ j r) := by
        intro r
        rw [hpair_sum _ hne.symm (fun c h1 h2 => by simp [ket_apply, h1, h2])]
        simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          ket_apply, ↓reduceIte, ite_eq_right hne, ite_eq_right hne.symm, mul_zero, sub_zero,
          zero_sub, mul_one, star_one, star_neg, Complex.star_def, Complex.conj_I, neg_neg]
        ring
      simp_rw [hrow]
      rw [hpair_sum _ hne.symm (fun r h1 h2 => by simp [ket_apply, h1, h2])]
      simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        ket_apply, ↓reduceIte, ite_eq_right hne, ite_eq_right hne.symm, mul_zero, sub_zero,
        zero_sub, mul_one, one_mul]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -ρ j j * hI2
    rw [hsum, hji, show (2 : ℂ)⁻¹ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring

/-- Estimated purity `∑_{i, j} (reHat² + imHat²)` from `d²` empirical frequencies `pHat`. -/
private noncomputable def purityHat {d : ℕ} (pHat : Fin d × Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d,
    ((if i = j then pHat (i, i)
      else if i < j then pHat (i, j) - (pHat (i, i) + pHat (j, j)) / 2
      else pHat (j, i) - (pHat (j, j) + pHat (i, i)) / 2) ^ 2 +
     (if i = j then (0 : ℝ)
      else if i < j then pHat (j, i) - (pHat (i, i) + pHat (j, j)) / 2
      else -(pHat (i, j) - (pHat (j, j) + pHat (i, i)) / 2)) ^ 2)

/-- Error bound on `purityHat` when all `d²` empirical frequencies are within `δ` of exact
probabilities. -/
private theorem abs_purityHat_sub_le {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsDensityMatrix ρ) {pHat : Fin d × Fin d → ℝ}
    (hpHat01 : ∀ a, 0 ≤ pHat a ∧ pHat a ≤ 1) {δ : ℝ}
    (hclose : ∀ a : Fin d × Fin d, |pHat a - (tomoPOVM a).densityProb ρ true| ≤ δ) :
    |purityHat pHat - ((ρ ^ 2).trace).re| ≤ 12 * (d : ℝ) ^ 2 * δ := by
  have hH := hρ.posSemidef.isHermitian
  obtain ⟨hdiag, hre_f, him_f⟩ := tomoPOVM_prob_formulas hH
  rw [purityHat, sq, re_trace_mul_self_eq_sum_sq_entries hH, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hrow : ∀ i : Fin d,
      |(∑ j : Fin d,
          ((if i = j then pHat (i, i)
            else if i < j then pHat (i, j) - (pHat (i, i) + pHat (j, j)) / 2
            else pHat (j, i) - (pHat (j, j) + pHat (i, i)) / 2) ^ 2 +
           (if i = j then (0 : ℝ)
            else if i < j then pHat (j, i) - (pHat (i, i) + pHat (j, j)) / 2
            else -(pHat (i, j) - (pHat (j, j) + pHat (i, i)) / 2)) ^ 2)) -
        ∑ j : Fin d, ((ρ i j).re ^ 2 + (ρ i j).im ^ 2)| ≤ 12 * (d : ℝ) * δ := by
    intro i
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hcell : ∀ j : Fin d,
        |((if i = j then pHat (i, i)
            else if i < j then pHat (i, j) - (pHat (i, i) + pHat (j, j)) / 2
            else pHat (j, i) - (pHat (j, j) + pHat (i, i)) / 2) ^ 2 +
           (if i = j then (0 : ℝ)
            else if i < j then pHat (j, i) - (pHat (i, i) + pHat (j, j)) / 2
            else -(pHat (i, j) - (pHat (j, j) + pHat (i, i)) / 2)) ^ 2) -
          ((ρ i j).re ^ 2 + (ρ i j).im ^ 2)| ≤ 12 * δ := by
      intro j
      have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hclose (i, j))
      have habs_e := abs_entry_le_one_of_isDensityMatrix hρ i j
      have hsq_diff : ∀ x y : ℝ, |x| ≤ 2 → |y| ≤ 1 → |x - y| ≤ 2 * δ → |x ^ 2 - y ^ 2| ≤ 6 * δ := by
        intro x y hx hy hxy
        have hsum : |x + y| ≤ 3 := (abs_add_le x y).trans (by linarith)
        rw [show x ^ 2 - y ^ 2 = (x - y) * (x + y) by ring, abs_mul]
        calc
          |x - y| * |x + y| ≤ (2 * δ) * 3 := mul_le_mul hxy hsum (abs_nonneg _) (by linarith)
          _ = 6 * δ := by ring
      have htri : ∀ x₁ y₁ x₂ y₂ : ℝ,
          |(x₁ ^ 2 + x₂ ^ 2) - (y₁ ^ 2 + y₂ ^ 2)| ≤ |x₁ ^ 2 - y₁ ^ 2| + |x₂ ^ 2 - y₂ ^ 2| := by
        intro x₁ y₁ x₂ y₂
        rw [show (x₁ ^ 2 + x₂ ^ 2) - (y₁ ^ 2 + y₂ ^ 2) = (x₁ ^ 2 - y₁ ^ 2) + (x₂ ^ 2 - y₂ ^ 2) by
          ring]
        exact abs_add_le _ _
      refine (htri _ _ _ _).trans ?_
      have hcomb : ∀ (a b c : Fin d × Fin d) (v : ℝ),
          |v| ≤ 1 →
          (tomoPOVM a).densityProb ρ true =
            ((tomoPOVM b).densityProb ρ true + (tomoPOVM c).densityProb ρ true) / 2 + v →
          |(pHat a - (pHat b + pHat c) / 2) ^ 2 - v ^ 2| ≤ 6 * δ := by
        intro a b c v hv hform
        have h1 := hpHat01 a; have h2 := hpHat01 b; have h3 := hpHat01 c
        have hc1 := hclose a; rw [hform] at hc1
        have hc2 := hclose b; have hc3 := hclose c
        refine hsq_diff _ _ (abs_le.mpr ⟨by linarith, by linarith⟩) hv ?_
        rw [abs_le] at hc1 hc2 hc3 ⊢
        constructor <;> linarith
      have hre_err :
          |(if i = j then pHat (i, i)
            else if i < j then pHat (i, j) - (pHat (i, i) + pHat (j, j)) / 2
            else pHat (j, i) - (pHat (j, j) + pHat (i, i)) / 2) ^ 2 - (ρ i j).re ^ 2| ≤ 6 * δ := by
        split_ifs with heq hlt
        · subst heq
          have h01 := hpHat01 (i, i)
          have hc := hclose (i, i); rw [hdiag i] at hc
          exact hsq_diff _ _ (abs_le.mpr ⟨by linarith, by linarith⟩) habs_e.1 (by linarith)
        · exact hcomb (i, j) (i, i) (j, j) _ habs_e.1 (by rw [hre_f i j hlt, hdiag i, hdiag j])
        · have hgt : j < i := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
          have hsym_re : (ρ j i).re = (ρ i j).re := by
            have := congrArg Complex.re (congrFun (congrFun hH.eq j) i)
            simpa [Matrix.conjTranspose_apply] using this.symm
          exact hcomb (j, i) (j, j) (i, i) _ habs_e.1
            (by rw [hre_f j i hgt, hdiag j, hdiag i, hsym_re])
      have him_err :
          |(if i = j then (0 : ℝ)
            else if i < j then pHat (j, i) - (pHat (i, i) + pHat (j, j)) / 2
            else -(pHat (i, j) - (pHat (j, j) + pHat (i, i)) / 2)) ^ 2 - (ρ i j).im ^ 2| ≤
            6 * δ := by
        split_ifs with heq hlt
        · subst heq
          have him0 : (ρ i i).im = 0 := by
            have := congrArg Complex.im (congrFun (congrFun hH.eq i) i)
            simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at this
            linarith
          simp [him0, hδ0]
        · exact hcomb (j, i) (i, i) (j, j) _ habs_e.2 (by rw [him_f i j hlt, hdiag i, hdiag j])
        · have hgt : j < i := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
          have hsym_im : (ρ j i).im = -(ρ i j).im := by
            have := congrArg Complex.im (congrFun (congrFun hH.eq j) i)
            simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at this
            linarith
          rw [neg_sq]
          have := hcomb (i, j) (j, j) (i, i) (-(ρ i j).im) (by simpa using habs_e.2)
            (by rw [him_f j i hgt, hdiag j, hdiag i, hsym_im])
          simpa [neg_sq] using this
      linarith
    refine (Finset.sum_le_sum fun j _ => hcell j).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  refine (Finset.sum_le_sum fun i _ => hrow i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring_nf
  rfl

/-- Shared block-tomography distinguisher: for `d ≥ 1` and margin `γ > 0`, there exists a block
size `m ≥ 1` such that thresholding `purityHat` at `1 - γ / 2` accepts every density matrix of
purity `1` with probability `≥ 2 / 3` and every density matrix of purity `≤ 1 - γ` with
probability `≤ 1 / 3`. -/
private theorem exists_tomo_block_size {d : ℕ} (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 < γ) :
    ∃ m : ℕ, 1 ≤ m ∧
      (∀ {ρ : Matrix (Fin d) (Fin d) ℂ}, IsDensityMatrix ρ → ((ρ ^ 2).trace).re = 1 →
        (2 / 3 : ℝ) ≤
          ∑ t : (Fin d × Fin d) → Fin m → Bool,
            if 1 - γ / 2 ≤ purityHat (fun a => empMean (t a)) then
              ∏ a : Fin d × Fin d, ∏ j : Fin m, (tomoPOVM a).densityProb ρ (t a j)
            else 0) ∧
      (∀ {ρ : Matrix (Fin d) (Fin d) ℂ}, IsDensityMatrix ρ → ((ρ ^ 2).trace).re ≤ 1 - γ →
        (∑ t : (Fin d × Fin d) → Fin m → Bool,
            if 1 - γ / 2 ≤ purityHat (fun a => empMean (t a)) then
              ∏ a : Fin d × Fin d, ∏ j : Fin m, (tomoPOVM a).densityProb ρ (t a j)
            else 0) ≤ (1 / 3 : ℝ)) := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  let δ : ℝ := γ / (25 * (d : ℝ) ^ 2)
  have hδ : 0 < δ := by positivity
  obtain ⟨m, hm⟩ := exists_nat_ge (max 1 (3 * (d : ℝ) ^ 2 / (4 * δ ^ 2)))
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ (m : ℝ) := (le_max_left _ _).trans hm
    exact_mod_cast this
  have hm_bound : (d : ℝ) ^ 2 / (4 * (m : ℝ) * δ ^ 2) ≤ 1 / 3 := by
    have hge : 3 * (d : ℝ) ^ 2 / (4 * δ ^ 2) ≤ (m : ℝ) := (le_max_right _ _).trans hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    rw [div_le_iff₀ (by positivity)] at hge
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h12 : 12 * (d : ℝ) ^ 2 * δ < γ / 2 := by
    have : 12 * (d : ℝ) ^ 2 * δ = (12 / 25 : ℝ) * γ := by
      dsimp only [δ]
      field_simp [hd_pos.ne']
    linarith
  have hp_norm : ∀ {ρ : Matrix (Fin d) (Fin d) ℂ}, IsDensityMatrix ρ →
      ∀ a : Fin d × Fin d,
        (tomoPOVM a).densityProb ρ true + (tomoPOVM a).densityProb ρ false = 1 := by
    intro ρ hρ a
    have hsum := (tomoPOVM a).sum_densityProb ρ
    rw [Fintype.sum_bool, hρ.trace_eq_one, Complex.one_re] at hsum
    exact hsum
  have hp_nn : ∀ {ρ : Matrix (Fin d) (Fin d) ℂ}, IsDensityMatrix ρ →
      ∀ (a : Fin d × Fin d) (b : Bool), 0 ≤ (tomoPOVM a).densityProb ρ b :=
    fun hρ a b => (tomoPOVM a).densityProb_nonneg hρ.posSemidef b
  refine ⟨m, hm1, ?_, ?_⟩
  · intro ρ hρ hpur1
    have htot :
        (∑ t : (Fin d × Fin d) → Fin m → Bool,
            ∏ a : Fin d × Fin d, ∏ j : Fin m, (tomoPOVM a).densityProb ρ (t a j)) = 1 := by
      rw [← Fintype.prod_sum (fun (a : Fin d × Fin d) (r : Fin m → Bool) =>
        ∏ j : Fin m, (tomoPOVM a).densityProb ρ (r j))]
      exact Finset.prod_eq_one fun a _ => sum_prod_bool_eq_one m (hp_norm hρ a)
    have hbad := sum_prod_blocks_bad_le (K := Fin d × Fin d) hm1
      (hp_norm hρ) (fun a => hp_nn hρ a true) (fun a => hp_nn hρ a false) hδ
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← sq] at hbad
    have hgood_le :
        (∑ t : (Fin d × Fin d) → Fin m → Bool,
            if ∀ a : Fin d × Fin d,
                |empMean (t a) - (tomoPOVM a).densityProb ρ true| < δ then
              ∏ a : Fin d × Fin d, ∏ j : Fin m, (tomoPOVM a).densityProb ρ (t a j)
            else 0) ≤
          ∑ t : (Fin d × Fin d) → Fin m → Bool,
            if 1 - γ / 2 ≤ purityHat (fun a => empMean (t a)) then
              ∏ a : Fin d × Fin d, ∏ j : Fin m, (tomoPOVM a).densityProb ρ (t a j)
            else 0 := by
      refine Finset.sum_le_sum fun t _ => ?_
      have hw_nn : 0 ≤ ∏ a : Fin d × Fin d, ∏ j : Fin m, (tomoPOVM a).densityProb ρ (t a j) :=
        Finset.prod_nonneg fun a _ => Finset.prod_nonneg fun j _ => hp_nn hρ a (t a j)
      by_cases hg : ∀ a : Fin d × Fin d, |empMean (t a) - (tomoPOVM a).densityProb ρ true| < δ
      · have herr := abs_purityHat_sub_le hρ (fun a => empMean_mem_Icc hm1 (t a))
          (fun a => (hg a).le)
        rw [hpur1, abs_le] at herr
        have hge : 1 - γ / 2 ≤ purityHat (fun a => empMean (t a)) := by linarith
        rw [ite_eq_left hg, ite_eq_left hge]
      · rw [ite_eq_right hg]
        by_cases hge : 1 - γ / 2 ≤ purityHat (fun a => empMean (t a))
        · rw [ite_eq_left hge]; exact hw_nn
        · rw [ite_eq_right hge]
    have hsplit :
        (∑ t : (Fin d × Fin d) → Fin m → Bool,
            if ∀ a : Fin d × Fin d,
                |empMean (t a) - (tomoPOVM a).densityProb ρ true| < δ then
              ∏ a : Fin d × Fin d, ∏ j : Fin m, (tomoPOVM a).densityProb ρ (t a j)
            else 0) +
          (∑ t : (Fin d × Fin d) → Fin m → Bool,
            if ¬(∀ a : Fin d × Fin d,
                |empMean (t a) - (tomoPOVM a).densityProb ρ true| < δ) then
              ∏ a : Fin d × Fin d, ∏ j : Fin m, (tomoPOVM a).densityProb ρ (t a j)
            else 0) = 1 := by
      rw [← Finset.sum_add_distrib, ← htot]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases hg : ∀ a : Fin d × Fin d, |empMean (t a) - (tomoPOVM a).densityProb ρ true| < δ
      · rw [ite_eq_left hg, ite_eq_right (not_not.mpr hg), add_zero]
      · rw [ite_eq_right hg, ite_eq_left hg, zero_add]
    linarith
  · intro ρ hρ hpur_le
    have hbad := sum_prod_blocks_bad_le (K := Fin d × Fin d) hm1
      (hp_norm hρ) (fun a => hp_nn hρ a true) (fun a => hp_nn hρ a false) hδ
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← sq] at hbad
    have hle_bad :
        (∑ t : (Fin d × Fin d) → Fin m → Bool,
            if 1 - γ / 2 ≤ purityHat (fun a => empMean (t a)) then
              ∏ a : Fin d × Fin d, ∏ j : Fin m, (tomoPOVM a).densityProb ρ (t a j)
            else 0) ≤
          ∑ t : (Fin d × Fin d) → Fin m → Bool,
            if ¬(∀ a : Fin d × Fin d,
                |empMean (t a) - (tomoPOVM a).densityProb ρ true| < δ) then
              ∏ a : Fin d × Fin d, ∏ j : Fin m, (tomoPOVM a).densityProb ρ (t a j)
            else 0 := by
      refine Finset.sum_le_sum fun t _ => ?_
      have hw_nn : 0 ≤ ∏ a : Fin d × Fin d, ∏ j : Fin m, (tomoPOVM a).densityProb ρ (t a j) :=
        Finset.prod_nonneg fun a _ => Finset.prod_nonneg fun j _ => hp_nn hρ a (t a j)
      by_cases hacc : 1 - γ / 2 ≤ purityHat (fun a => empMean (t a))
      · have hnotgood : ¬(∀ a : Fin d × Fin d,
            |empMean (t a) - (tomoPOVM a).densityProb ρ true| < δ) := by
          intro hg
          have herr := abs_purityHat_sub_le hρ (fun a => empMean_mem_Icc hm1 (t a))
            (fun a => (hg a).le)
          rw [abs_le] at herr
          linarith
        rw [ite_eq_left hacc, ite_eq_left hnotgood]
      · rw [ite_eq_right hacc]
        by_cases hng : ¬(∀ a : Fin d × Fin d,
            |empMean (t a) - (tomoPOVM a).densityProb ρ true| < δ)
        · rw [ite_eq_left hng]; exact hw_nn
        · rw [ite_eq_right hng]
    linarith

/-! ### Constructive PPT-BOTH purity and product tester existence theorems -/

/-- **Constructive existence of PPT-BOTH `ε`-purity testers in every dimension `d ≥ 1` and
accuracy `ε > 0`**: single-copy tomography with classical postprocessing yields a valid PPT-BOTH
purity tester. -/
theorem exists_pptBoth_purityTester {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (P : POVM Bool (Fin n → Fin d)), IsPPTBothPOVM P ∧ IsPurityTester d n ε P := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨m, _, hacc_block, hrej_block⟩ := exists_tomo_block_size hd hε
  let n : ℕ := d * d * m
  have hcard : Fintype.card (Fin n) = Fintype.card ((Fin d × Fin d) × Fin m) := by
    simp [n, Fintype.card_prod, Fintype.card_fin]
  let e : Fin n ≃ (Fin d × Fin d) × Fin m := Fintype.equivOfCardEq hcard
  let E : Fin n → POVM Bool (Fin d) := fun k => tomoPOVM (e k).1
  let uncurry : (Fin n → Bool) ≃ ((Fin d × Fin d) → Fin m → Bool) :=
    (Equiv.arrowCongr e (Equiv.refl Bool)).trans (Equiv.curry (Fin d × Fin d) (Fin m) Bool)
  let accept : (Fin n → Bool) → Bool := fun s =>
    decide (1 - ε / 2 ≤ purityHat (fun a => empMean (uncurry s a)))
  let P := classicalPostprocessPOVM E accept
  refine ⟨n, P, isPPTBothPOVM_classicalPostprocessPOVM E accept, ?_⟩
  have hprob_eq : ∀ {ρ : Matrix (Fin d) (Fin d) ℂ}, IsDensityMatrix ρ →
      P.densityProb (tensorPower n ρ) true =
        ∑ t : (Fin d × Fin d) → Fin m → Bool,
          if 1 - ε / 2 ≤ purityHat (fun a => empMean (t a)) then
            ∏ a : Fin d × Fin d, ∏ j : Fin m, (tomoPOVM a).densityProb ρ (t a j)
          else 0 := by
    intro ρ hρ
    rw [densityProb_classicalPostprocessPOVM_tensorPower E accept hρ.posSemidef]
    refine Fintype.sum_equiv uncurry _ _ fun s => ?_
    have hacc_iff :
        (accept s = true) ↔ (1 - ε / 2 ≤ purityHat (fun a => empMean (uncurry s a))) := by
      simp [accept]
    by_cases hcond : 1 - ε / 2 ≤ purityHat (fun a => empMean (uncurry s a))
    · rw [ite_eq_left (hacc_iff.mpr hcond), ite_eq_left hcond]
      refine (Fintype.prod_equiv e _
        (fun q : (Fin d × Fin d) × Fin m =>
          (tomoPOVM q.1).densityProb ρ (uncurry s q.1 q.2))
        fun k => by simp [uncurry, E]).trans ?_
      rw [Fintype.prod_prod_type]
    · rw [ite_eq_right (mt hacc_iff.mp hcond), ite_eq_right hcond]
  constructor
  · intro ψ hψ
    have hρ : IsDensityMatrix (pureState ψ) := isDensityMatrix_pureState hψ
    have hpur1 : ((pureState ψ ^ 2).trace).re = 1 := by
      rw [sq, pureState_mul_self_of_norm_eq_one ψ hψ, trace_pureState, hψ]
      simp
    rw [hprob_eq hρ]
    exact hacc_block hρ hpur1
  · intro ρ hρ hfar
    rw [hprob_eq hρ]
    exact hrej_block hρ (purity_le_one_sub_of_far_from_pure hρ hfar)

/-- Lift a single-copy POVM on `Fin d` to a single-copy POVM on `Fin d × Fin d` acting trivially
on subsystem `B`: `E'_b = E_b ⊗ₖ 1`. -/
private noncomputable def liftLeftPOVM {d : ℕ} (E : POVM Bool (Fin d)) :
    POVM Bool (Fin d × Fin d) where
  effect b := E.effect b ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)
  posSemidef b := (E.posSemidef b).kronecker Matrix.PosSemidef.one
  sum_effect := by
    rw [Fintype.sum_bool, ← Matrix.add_kronecker]
    have hsum := E.sum_effect
    rw [Fintype.sum_bool] at hsum
    rw [hsum, Matrix.one_kronecker_one]

/-- Marginal probability identity:
`(liftLeftPOVM E).densityProb ρ b = E.densityProb (partialTraceRight ρ) b`. -/
private theorem liftLeftPOVM_densityProb {d : ℕ} (E : POVM Bool (Fin d))
    (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (b : Bool) :
    (liftLeftPOVM E).densityProb ρ b = E.densityProb (partialTraceRight ρ) b := by
  rw [POVM.densityProb, POVM.densityProb]
  congr 1
  simp only [liftLeftPOVM, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, partialTraceRight_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j (fun k _ hk => by rw [ite_eq_right (Ne.symm hk), mul_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp

/-- **Constructive existence of PPT-BOTH `ε`-product testers in every dimension `d ≥ 1` and
`0 < ε < 1`**: running the single-copy tomographic purity tester on subsystem `A` yields a valid
PPT-BOTH `ε`-product tester. -/
theorem exists_pptBoth_productTester {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (n : ℕ) (P : POVM Bool (Fin n → Fin d × Fin d)),
      IsPPTBothPOVM P ∧ IsProductTester d n ε P := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hε2 : 0 < ε ^ 2 := by positivity
  obtain ⟨m, _, hacc_block, hrej_block⟩ := exists_tomo_block_size hd hε2
  let n : ℕ := d * d * m
  have hcard : Fintype.card (Fin n) = Fintype.card ((Fin d × Fin d) × Fin m) := by
    simp [n, Fintype.card_prod, Fintype.card_fin]
  let e : Fin n ≃ (Fin d × Fin d) × Fin m := Fintype.equivOfCardEq hcard
  let E : Fin n → POVM Bool (Fin d × Fin d) := fun k => liftLeftPOVM (tomoPOVM (e k).1)
  let uncurry : (Fin n → Bool) ≃ ((Fin d × Fin d) → Fin m → Bool) :=
    (Equiv.arrowCongr e (Equiv.refl Bool)).trans (Equiv.curry (Fin d × Fin d) (Fin m) Bool)
  let accept : (Fin n → Bool) → Bool := fun s =>
    decide (1 - ε ^ 2 / 2 ≤ purityHat (fun a => empMean (uncurry s a)))
  let P := classicalPostprocessPOVM E accept
  refine ⟨n, P, isPPTBothPOVM_classicalPostprocessPOVM E accept, ?_⟩
  have hprob_eq : ∀ {ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}, IsDensityMatrix ρ →
      P.densityProb (tensorPower n ρ) true =
        ∑ t : (Fin d × Fin d) → Fin m → Bool,
          if 1 - ε ^ 2 / 2 ≤ purityHat (fun a => empMean (t a)) then
            ∏ a : Fin d × Fin d,
              ∏ j : Fin m, (tomoPOVM a).densityProb (partialTraceRight ρ) (t a j)
          else 0 := by
    intro ρ hρ
    rw [densityProb_classicalPostprocessPOVM_tensorPower E accept hρ.posSemidef]
    refine Fintype.sum_equiv uncurry _ _ fun s => ?_
    have hacc_iff :
        (accept s = true) ↔ (1 - ε ^ 2 / 2 ≤ purityHat (fun a => empMean (uncurry s a))) := by
      simp [accept]
    by_cases hcond : 1 - ε ^ 2 / 2 ≤ purityHat (fun a => empMean (uncurry s a))
    · rw [ite_eq_left (hacc_iff.mpr hcond), ite_eq_left hcond]
      refine (Fintype.prod_equiv e _
        (fun q : (Fin d × Fin d) × Fin m =>
          (tomoPOVM q.1).densityProb (partialTraceRight ρ) (uncurry s q.1 q.2))
        fun k => by
          have hval : uncurry s (e k).1 (e k).2 = s k := by simp [uncurry]
          rw [hval]
          exact liftLeftPOVM_densityProb (tomoPOVM (e k).1) ρ (s k)).trans ?_
      rw [Fintype.prod_prod_type]
    · rw [ite_eq_right (mt hacc_iff.mp hcond), ite_eq_right hcond]
  constructor
  · intro u v hu hv
    have hρ : IsDensityMatrix (pureState (prodState u v)) :=
      isDensityMatrix_pureState (by rw [norm_prodState, hu, hv, mul_one])
    have hptA : partialTraceRight (pureState (prodState u v)) = pureState u := by
      ext i i'
      simp only [partialTraceRight_apply, pureState_apply, prodState_apply, star_mul]
      have hfac :
          (∑ j : Fin d, u.ofLp i * v.ofLp j * (star (v.ofLp j) * star (u.ofLp i'))) =
            (u.ofLp i * star (u.ofLp i')) * ∑ j : Fin d, star (v.ofLp j) * v.ofLp j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hv1 : (∑ j : Fin d, star (v.ofLp j) * v.ofLp j) = 1 := by
        have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v
        rw [hv, RCLike.ofReal_one, one_pow, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct] at h
        refine (Finset.sum_congr rfl fun j _ => by simp [mul_comm]).trans h
      rw [hfac, hv1, mul_one]
    have hρA : IsDensityMatrix (pureState u) := isDensityMatrix_pureState hu
    have hpur1 : ((pureState u ^ 2).trace).re = 1 := by
      rw [sq, pureState_mul_self_of_norm_eq_one u hu, trace_pureState, hu]
      simp
    rw [hprob_eq hρ, hptA]
    exact hacc_block hρA hpur1
  · intro ψ hψ hfar
    have hρ : IsDensityMatrix (pureState ψ) := isDensityMatrix_pureState hψ
    let ρA := partialTraceRight (pureState ψ)
    have hρA : IsDensityMatrix ρA :=
      ⟨posSemidef_partialTraceRight hρ.posSemidef, by
        rw [trace_partialTraceRight, hρ.trace_eq_one]⟩
    rw [hprob_eq hρ]
    exact hrej_block hρA (reduced_purity_le_one_sub_sq_of_far_from_product hd hψ hε0 hε1 hfar)

/-- Joint-hypothesis non-vacuity witness for Theorem 1 and Proposition 3 sample-complexity lower
bounds (`d = 2`, `ε = 1 / 4`, satisfying `2 ≤ d` and `0 < ε ≤ 1 - 1 / d`). -/
theorem witness_purity_tester_nonvacuous :
    ∃ (n : ℕ) (P : POVM Bool (Fin n → Fin 2)),
      IsPPTBothPOVM P ∧ IsPurityTester 2 n (1 / 4) P ∧
        (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) ≤ 1 - (2 : ℝ)⁻¹ := by
  obtain ⟨n, P, hPPT, hT⟩ :=
    exists_pptBoth_purityTester (d := 2) (by omega) (ε := 1 / 4) (by norm_num)
  exact ⟨n, P, hPPT, hT, by norm_num, by norm_num⟩

/-- Joint-hypothesis non-vacuity witness for Theorem 4 sample-complexity lower bound
(`d = 10`, `ε = 1 / 4`, satisfying `1 ≤ d`, `0 < ε < 1`, and `8 / (1 - ε²)² ≤ d`). -/
theorem witness_product_tester_nonvacuous :
    ∃ (n : ℕ) (P : POVM Bool (Fin n → Fin 10 × Fin 10)),
      IsPPTBothPOVM P ∧ IsProductTester 10 n (1 / 4) P ∧
        (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 ∧ 8 / (1 - (1 / 4 : ℝ) ^ 2) ^ 2 ≤ (10 : ℝ) := by
  obtain ⟨n, P, hPPT, hT⟩ :=
    exists_pptBoth_productTester (d := 10) (by omega) (ε := 1 / 4) (by norm_num) (by norm_num)
  exact ⟨n, P, hPPT, hT, by norm_num, by norm_num, by norm_num⟩

end Papers.arxiv_2608_27217
