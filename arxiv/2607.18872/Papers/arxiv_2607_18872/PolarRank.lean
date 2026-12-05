module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahil Kumar Singh, Abhishek Dhar, Sanjay
   Moudgalya, "Absence of hidden analytic conserved quantities in harmonically confined rods",
   arXiv:2607.18872 (v2), https://arxiv.org/abs/2607.18872v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_18872.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Polar Coordinates and Jacobian Full-Rank Proofs (`arXiv:2607.18872v2`)

Polar-coordinate evaluations, partial-derivative Jacobian verifications, block lower-triangular
rank lower bound, Vandermonde and polynomial-root rank arguments, and full-rank (`2N - 1`)
functional-independence theorems for both the free-motion integrals (`E_i`, `C_{1j}^+`) and the
point-particle integrals (`I_k`, `J_k`). All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2607_18872

open scoped BigOperators Matrix

public section

/-! ### Block lower-triangular rank inequality -/

/-- Block lower-triangular rank lower bound: for any field `K` and matrices `V`, `U`, `W`,
`\mathrm{rank}\begin{pmatrix} V & 0 \\ U & W \end{pmatrix} \ge \mathrm{rank}(V) +
\mathrm{rank}(W)`. -/
theorem matrix_fromBlocks_rank_ge {K m m' n n' : Type*} [Field K]
    [Fintype n] [Fintype n']
    (V : Matrix m n K) (U : Matrix m' n K) (W : Matrix m' n' K) :
    V.rank + W.rank ≤ (Matrix.fromBlocks V 0 U W).rank := by
  classical
  let M : Matrix (m ⊕ m') (n ⊕ n') K := Matrix.fromBlocks V 0 U W
  let R : Submodule K (m ⊕ m' → K) := LinearMap.range M.mulVecLin
  let π₁ : (m ⊕ m' → K) →ₗ[K] (m → K) :=
    { toFun := fun v => v ∘ Sum.inl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let f : R →ₗ[K] (m → K) := π₁.comp R.subtype
  have hrange : LinearMap.range f = LinearMap.range V.mulVecLin := by
    ext w
    constructor
    · rintro ⟨⟨_, ⟨z, rfl⟩⟩, rfl⟩
      refine ⟨z ∘ Sum.inl, ?_⟩
      ext i
      simp [f, π₁, M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · rintro ⟨x, rfl⟩
      refine ⟨⟨M.mulVecLin (Sum.elim x 0), ⟨Sum.elim x 0, rfl⟩⟩, ?_⟩
      ext i
      simp [f, π₁, M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  let ι₂ : LinearMap.range W.mulVecLin →ₗ[K] LinearMap.ker f :=
    { toFun := fun y =>
        ⟨⟨Sum.elim 0 y.1, by
          rcases y.2 with ⟨z, hz⟩
          refine ⟨Sum.elim 0 z, ?_⟩
          ext a
          cases a with
          | inl i =>
            simp [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
          | inr j =>
            simpa [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
              using congrFun hz j⟩, by
          ext i
          simp [f, π₁]⟩
      map_add' := fun y₁ y₂ => by
        ext a
        cases a <;> simp
      map_smul' := fun c y => by
        ext a
        cases a <;> simp }
  have hι₂_inj : Function.Injective ι₂ := by
    intro y₁ y₂ h
    ext j
    have h' := congrArg (fun u => u.1.1 (Sum.inr j)) h
    simpa [ι₂] using h'
  have hker : W.rank ≤ Module.finrank K (LinearMap.ker f) := by
    simpa [Matrix.rank] using LinearMap.finrank_le_finrank_of_injective hι₂_inj
  have hrn : Module.finrank K (LinearMap.range f) + Module.finrank K (LinearMap.ker f) =
      Module.finrank K R := LinearMap.finrank_range_add_finrank_ker f
  have hV : Module.finrank K (LinearMap.range f) = V.rank := by
    rw [hrange, Matrix.rank]
  have hM : Module.finrank K R = (Matrix.fromBlocks V 0 U W).rank := rfl
  omega

/-- Helper: a matrix with injective `vecMul` (linearly independent rows) has full row rank. -/
private theorem rank_eq_card_of_vecMul_injective {K m n : Type*} [Field K]
    [Fintype m] [Fintype n] (A : Matrix m n K)
    (hinj : ∀ c : m → K, (∀ j : n, ∑ i : m, c i * A i j = 0) → c = 0) :
    A.rank = Fintype.card m := by
  classical
  rw [← Matrix.rank_transpose]
  have hlin_inj : Function.Injective Aᵀ.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    apply hinj c
    intro j
    have hj := congrFun hc j
    simpa [Matrix.vecMul, dotProduct] using hj
  rw [Matrix.rank, LinearMap.finrank_range_of_inj hlin_inj, Module.finrank_pi]

/-! ### Part A: Polar evaluation and free-motion superintegrability -/

/-- Polar-coordinate evaluation homomorphism `ℂ[{x_i}, {p_i}] →ₐ[ℂ] ℂ` sending
`x_i ↦ r_i cos θ_i` and `p_i ↦ r_i sin θ_i`. -/
noncomputable def polarEval {N : ℕ} (r θ : Fin N → ℝ) : PhasePoly N →ₐ[ℂ] ℂ :=
  MvPolynomial.aeval fun v => match v with
    | Sum.inl i => (r i * Real.cos (θ i) : ℂ)
    | Sum.inr i => (r i * Real.sin (θ i) : ℂ)

@[simp]
theorem polarEval_xVar {N : ℕ} (r θ : Fin N → ℝ) (i : Fin N) :
    polarEval r θ (xVar i) = (r i * Real.cos (θ i) : ℂ) := by
  rw [xVar_def]
  simp [polarEval]

@[simp]
theorem polarEval_pVar {N : ℕ} (r θ : Fin N → ℝ) (i : Fin N) :
    polarEval r θ (pVar i) = (r i * Real.sin (θ i) : ℂ) := by
  rw [pVar_def]
  simp [polarEval]

/-- Polar evaluation of `z_i = x_i + i p_i`: `z_i ↦ r_i e^{i θ_i}`. -/
@[simp]
theorem polarEval_zVar {N : ℕ} (r θ : Fin N → ℝ) (i : Fin N) :
    polarEval r θ (zVar i) = (r i : ℂ) * Complex.exp (Complex.I * θ i) := by
  rw [zVar_def, map_add, map_smul, polarEval_xVar, polarEval_pVar, smul_eq_mul,
    mul_comm Complex.I (θ i : ℂ), Complex.exp_mul_I]
  push_cast
  ring

/-- Polar evaluation of `\bar{z}_i = x_i - i p_i`: `\bar{z}_i ↦ r_i e^{-i θ_i}`. -/
@[simp]
theorem polarEval_zBarVar {N : ℕ} (r θ : Fin N → ℝ) (i : Fin N) :
    polarEval r θ (zBarVar i) = (r i : ℂ) * Complex.exp (-Complex.I * θ i) := by
  rw [zBarVar_def, map_sub, map_smul, polarEval_xVar, polarEval_pVar, smul_eq_mul]
  have hexp : Complex.exp (-Complex.I * (θ i : ℂ)) =
      Complex.cos (θ i : ℂ) - Complex.sin (θ i : ℂ) * Complex.I := by
    have h1 : (-Complex.I * (θ i : ℂ)) = (-(θ i : ℂ)) * Complex.I := by ring
    rw [h1, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  rw [hexp]
  push_cast
  ring

/-- Polar evaluation of the quadratic free-motion invariant `C_{ij}^+ = x_i x_j + p_i p_j`:
`C_{ij}^+ ↦ r_i r_j cos(θ_j - θ_i)`. -/
theorem polarEval_quadPlus {N : ℕ} (r θ : Fin N → ℝ) (i j : Fin N) :
    polarEval r θ (quadPlus i j) = ((r i * r j * Real.cos (θ j - θ i) : ℝ) : ℂ) := by
  rw [quadPlus_def, map_add, map_mul, map_mul, polarEval_xVar, polarEval_xVar,
    polarEval_pVar, polarEval_pVar, Real.cos_sub]
  push_cast
  ring

/-- Polar evaluation of the single-particle energy `E_i = C_{ii}^+`: `E_i ↦ r_i^2`. -/
theorem polarEval_quadPlus_diag {N : ℕ} (r θ : Fin N → ℝ) (i : Fin N) :
    polarEval r θ (quadPlus i i) = ((r i ^ 2 : ℝ) : ℂ) := by
  rw [polarEval_quadPlus, sub_self, Real.cos_zero]
  push_cast
  ring

/-- Polar evaluation of the cross-angle free-motion invariant `C_{1, j}^+`:
`C_{1, j}^+ ↦ r_1 r_j cos(θ_j - θ_1)`. -/
theorem polarEval_quadPlus_zero {N : ℕ} (hN : 0 < N) (r θ : Fin N → ℝ) (j : Fin N) :
    polarEval r θ (quadPlus ⟨0, hN⟩ j) =
      ((r ⟨0, hN⟩ * r j * Real.cos (θ j - θ ⟨0, hN⟩) : ℝ) : ℂ) :=
  polarEval_quadPlus r θ ⟨0, hN⟩ j

/-- Polar Jacobian matrix of the `2N - 1` free-motion integrals `E_i = r_i^2` (`i : Fin N`) and
`C_{1, j+1}^+ = r_0 r_{j+1} cos(θ_{j+1} - θ_0)` (`j : Fin (N - 1)`) with respect to
`(r_i, θ_i)`. -/
noncomputable def freePolarJacobian {N : ℕ} (hN : 0 < N) (r θ : Fin N → ℝ) :
    Matrix (Fin N ⊕ Fin (N - 1)) (Fin N ⊕ Fin N) ℝ :=
  let i₀ : Fin N := ⟨0, hN⟩
  Matrix.fromBlocks
    (Matrix.diagonal fun i : Fin N => 2 * r i)
    0
    (Matrix.of fun (j : Fin (N - 1)) (l : Fin N) =>
      let j' : Fin N := ⟨j.val + 1, by omega⟩
      if l = i₀ then r j' * Real.cos (θ j' - θ i₀)
      else if l = j' then r i₀ * Real.cos (θ j' - θ i₀)
      else 0)
    (Matrix.of fun (j : Fin (N - 1)) (l : Fin N) =>
      let j' : Fin N := ⟨j.val + 1, by omega⟩
      if l = i₀ then r i₀ * r j' * Real.sin (θ j' - θ i₀)
      else if l = j' then -(r i₀ * r j' * Real.sin (θ j' - θ i₀))
      else 0)

/-- Verification that the top-left block of `freePolarJacobian` is `∂E_i / ∂r_l`. -/
theorem hasDerivAt_freeEnergy_r {N : ℕ} (hN : 0 < N) (r θ : Fin N → ℝ) (i l : Fin N) :
    HasDerivAt (fun t => Function.update r l t i ^ 2)
      (freePolarJacobian hN r θ (Sum.inl i) (Sum.inl l)) (r l) := by
  by_cases h : i = l
  · subst h
    simpa [freePolarJacobian] using (hasDerivAt_pow 2 (r i))
  · have hfn : (fun t => Function.update r l t i ^ 2) = fun _ => r i ^ 2 := by
      ext t
      simp [Function.update_of_ne h]
    rw [hfn]
    simpa [freePolarJacobian, Matrix.diagonal_apply_ne _ h] using hasDerivAt_const (r l) (r i ^ 2)

/-- Verification that the top-right block of `freePolarJacobian` is `∂E_i / ∂θ_l = 0`. -/
theorem hasDerivAt_freeEnergy_theta {N : ℕ} (hN : 0 < N) (r θ : Fin N → ℝ) (i l : Fin N) :
    HasDerivAt (fun _ => r i ^ 2)
      (freePolarJacobian hN r θ (Sum.inl i) (Sum.inr l)) (θ l) := by
  simpa [freePolarJacobian] using hasDerivAt_const (θ l) (r i ^ 2)

/-- Verification that the bottom-left block of `freePolarJacobian` is `∂C_{1, j+1}^+ / ∂r_l`. -/
theorem hasDerivAt_freeQuadPlus_r {N : ℕ} (hN : 0 < N) (r θ : Fin N → ℝ)
    (j : Fin (N - 1)) (l : Fin N) :
    let i₀ : Fin N := ⟨0, hN⟩
    let j' : Fin N := ⟨j.val + 1, by omega⟩
    HasDerivAt (fun t => Function.update r l t i₀ * Function.update r l t j' *
        Real.cos (θ j' - θ i₀))
      (freePolarJacobian hN r θ (Sum.inr j) (Sum.inl l)) (r l) := by
  intro i₀ j'
  have hne : j' ≠ i₀ := by
    intro h
    have hv := congrArg Fin.val h
    simp [i₀, j'] at hv
  by_cases hl0 : l = i₀
  · rw [hl0]
    have hfn : (fun t => Function.update r i₀ t i₀ * Function.update r i₀ t j' *
        Real.cos (θ j' - θ i₀)) = fun t => t * (r j' * Real.cos (θ j' - θ i₀)) := by
      ext t
      simp [Function.update_of_ne hne, mul_assoc]
    rw [hfn]
    simpa [freePolarJacobian, i₀, j'] using
      (hasDerivAt_id (r i₀)).mul_const (r j' * Real.cos (θ j' - θ i₀))
  · by_cases hlj : l = j'
    · rw [hlj]
      have hfn : (fun t => Function.update r j' t i₀ * Function.update r j' t j' *
          Real.cos (θ j' - θ i₀)) = fun t => t * (r i₀ * Real.cos (θ j' - θ i₀)) := by
        ext t
        simp [Function.update_of_ne hne.symm]
        ring
      rw [hfn]
      simpa [freePolarJacobian, i₀, j', hne] using
        (hasDerivAt_id (r j')).mul_const (r i₀ * Real.cos (θ j' - θ i₀))
    · have hfn : (fun t => Function.update r l t i₀ * Function.update r l t j' *
          Real.cos (θ j' - θ i₀)) = fun _ => r i₀ * r j' * Real.cos (θ j' - θ i₀) := by
        ext t
        simp [Function.update_of_ne (Ne.symm hl0), Function.update_of_ne (Ne.symm hlj)]
      rw [hfn]
      simpa [freePolarJacobian, i₀, j', hl0, hlj] using
        hasDerivAt_const (r l) (r i₀ * r j' * Real.cos (θ j' - θ i₀))

/-- Verification that the bottom-right block of `freePolarJacobian` is `∂C_{1, j+1}^+ / ∂θ_l`. -/
theorem hasDerivAt_freeQuadPlus_theta {N : ℕ} (hN : 0 < N) (r θ : Fin N → ℝ)
    (j : Fin (N - 1)) (l : Fin N) :
    let i₀ : Fin N := ⟨0, hN⟩
    let j' : Fin N := ⟨j.val + 1, by omega⟩
    HasDerivAt (fun t => r i₀ * r j' *
        Real.cos (Function.update θ l t j' - Function.update θ l t i₀))
      (freePolarJacobian hN r θ (Sum.inr j) (Sum.inr l)) (θ l) := by
  intro i₀ j'
  have hne : j' ≠ i₀ := by
    intro h
    have hv := congrArg Fin.val h
    simp [i₀, j'] at hv
  by_cases hl0 : l = i₀
  · rw [hl0]
    have hfn : (fun t => r i₀ * r j' *
        Real.cos (Function.update θ i₀ t j' - Function.update θ i₀ t i₀)) =
        fun t => r i₀ * r j' * Real.cos (θ j' - t) := by
      ext t
      simp [Function.update_of_ne hne]
    rw [hfn]
    have hd : HasDerivAt (fun t => Real.cos (θ j' - t)) (Real.sin (θ j' - θ i₀)) (θ i₀) := by
      have hsub : HasDerivAt (fun t => θ j' - t) (-1) (θ i₀) := by
        simpa using (hasDerivAt_id (θ i₀)).const_sub (θ j')
      simpa using hsub.cos
    simpa [freePolarJacobian, i₀, j', mul_assoc] using hd.const_mul (r i₀ * r j')
  · by_cases hlj : l = j'
    · rw [hlj]
      have hfn : (fun t => r i₀ * r j' *
          Real.cos (Function.update θ j' t j' - Function.update θ j' t i₀)) =
          fun t => r i₀ * r j' * Real.cos (t - θ i₀) := by
        ext t
        simp [Function.update_of_ne hne.symm]
      rw [hfn]
      have hd : HasDerivAt (fun t => Real.cos (t - θ i₀)) (-Real.sin (θ j' - θ i₀)) (θ j') := by
        have hsub : HasDerivAt (fun t => t - θ i₀) 1 (θ j') := by
          simpa using (hasDerivAt_id (θ j')).sub_const (θ i₀)
        simpa using hsub.cos
      have hmul := hd.const_mul (r i₀ * r j')
      simpa [freePolarJacobian, i₀, j', hne, mul_neg] using hmul
    · have hfn : (fun t => r i₀ * r j' *
          Real.cos (Function.update θ l t j' - Function.update θ l t i₀)) =
          fun _ => r i₀ * r j' * Real.cos (θ j' - θ i₀) := by
        ext t
        simp [Function.update_of_ne (Ne.symm hl0), Function.update_of_ne (Ne.symm hlj)]
      rw [hfn]
      simpa [freePolarJacobian, i₀, j', hl0, hlj] using
        hasDerivAt_const (θ l) (r i₀ * r j' * Real.cos (θ j' - θ i₀))

/-- Full-rank theorem for the free-motion polar Jacobian: whenever `r_i ≠ 0` for all `i` and
`sin(θ_{j+1} - θ_0) ≠ 0` for all `j`, the Jacobian of `(E_i, C_{1, j+1}^+)` has maximal rank
`2N - 1`. -/
theorem freePolarJacobian_rank {N : ℕ} (hN : 0 < N) (r θ : Fin N → ℝ)
    (hr : ∀ i, r i ≠ 0)
    (hθ : ∀ j : Fin (N - 1), Real.sin (θ ⟨j.val + 1, by omega⟩ - θ ⟨0, hN⟩) ≠ 0) :
    (freePolarJacobian hN r θ).rank = 2 * N - 1 := by
  let i₀ : Fin N := ⟨0, hN⟩
  let A : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal fun i : Fin N => 2 * r i
  let C : Matrix (Fin (N - 1)) (Fin N) ℝ :=
    Matrix.of fun (j : Fin (N - 1)) (l : Fin N) =>
      let j' : Fin N := ⟨j.val + 1, by omega⟩
      if l = i₀ then r i₀ * r j' * Real.sin (θ j' - θ i₀)
      else if l = j' then -(r i₀ * r j' * Real.sin (θ j' - θ i₀))
      else 0
  have hA : A.rank = N := by
    have hA_det : A.det ≠ 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero two_ne_zero (hr i)
    have hA_unit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA_det)
    simpa using Matrix.rank_of_isUnit A hA_unit
  have hC : C.rank = N - 1 := by
    have hinj : ∀ c : Fin (N - 1) → ℝ,
        (∀ l : Fin N, ∑ j : Fin (N - 1), c j * C j l = 0) → c = 0 := by
      intro c hc
      funext k
      let k' : Fin N := ⟨k.val + 1, by omega⟩
      have hk_ne0 : k' ≠ i₀ := by
        intro h
        have hv := congrArg Fin.val h
        simp [i₀, k'] at hv
      have hk := hc k'
      have hsum : ∑ j : Fin (N - 1), c j * C j k' =
          c k * -(r i₀ * r k' * Real.sin (θ k' - θ i₀)) := by
        rw [Finset.sum_eq_single k]
        · simp [C, k', i₀, hk_ne0]
        · intro j _ hjk
          have hne : k' ≠ (⟨j.val + 1, by omega⟩ : Fin N) := by
            intro h
            apply hjk
            ext
            have hv := congrArg Fin.val h
            simp [k'] at hv
            omega
          simp [C, k', i₀, hk_ne0, hne]
        · intro hk_mem
          exact absurd (Finset.mem_univ k) hk_mem
      rw [hsum] at hk
      have hcoeff_ne : -(r i₀ * r k' * Real.sin (θ k' - θ i₀)) ≠ 0 :=
        neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (hr i₀) (hr k')) (hθ k))
      exact (mul_eq_zero.mp hk).resolve_right hcoeff_ne
    simpa using rank_eq_card_of_vecMul_injective C hinj
  have hge : A.rank + C.rank ≤ (freePolarJacobian hN r θ).rank :=
    matrix_fromBlocks_rank_ge A _ C
  have hle : (freePolarJacobian hN r θ).rank ≤ Fintype.card (Fin N ⊕ Fin (N - 1)) :=
    Matrix.rank_le_card_height (freePolarJacobian hN r θ)
  have hcard : Fintype.card (Fin N ⊕ Fin (N - 1)) = 2 * N - 1 := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  omega

/-- Explicit generic non-vacuity witness showing that `freePolarJacobian` achieves full rank
`2N - 1` for every `N > 0`. -/
theorem exists_freePolarJacobian_full_rank {N : ℕ} (hN : 0 < N) :
    ∃ r θ : Fin N → ℝ, (∀ i, 0 < r i) ∧ (freePolarJacobian hN r θ).rank = 2 * N - 1 := by
  refine ⟨fun _ => 1, fun i => if i.val = 0 then 0 else Real.pi / 2, fun _ => zero_lt_one, ?_⟩
  apply freePolarJacobian_rank hN
  · intro _
    exact one_ne_zero
  · intro j
    simp [Real.sin_pi_div_two]

/-! ### Part B: Point-particle superintegrability and polar Jacobian rank -/

/-- Polar evaluation of `Z_{k, k}` gives the radial integral `I_k = ∑_j r_j^{2k}`. -/
theorem polarEval_phasePowerSum_diag {N : ℕ} (r θ : Fin N → ℝ) (k : ℕ) :
    polarEval r θ (phasePowerSum k k) = ((polarI k r : ℝ) : ℂ) := by
  rw [phasePowerSum_def, polarI_def, map_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, map_pow, polarEval_zVar, polarEval_zBarVar, mul_pow, mul_pow]
  have hexp : Complex.exp (Complex.I * (θ j : ℂ)) ^ k *
      Complex.exp (-Complex.I * (θ j : ℂ)) ^ k = 1 := by
    rw [← mul_pow, ← Complex.exp_add]
    have h0 : Complex.I * (θ j : ℂ) + -Complex.I * (θ j : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero, one_pow]
  calc
    (r j : ℂ) ^ k * Complex.exp (Complex.I * (θ j : ℂ)) ^ k *
        ((r j : ℂ) ^ k * Complex.exp (-Complex.I * (θ j : ℂ)) ^ k)
      = ((r j : ℂ) ^ k * (r j : ℂ) ^ k) *
          (Complex.exp (Complex.I * (θ j : ℂ)) ^ k *
            Complex.exp (-Complex.I * (θ j : ℂ)) ^ k) := by ring
    _ = ((r j : ℂ) ^ k * (r j : ℂ) ^ k) * 1 := by rw [hexp]
    _ = ((r j ^ (2 * k) : ℝ) : ℂ) := by
      rw [mul_one, ← pow_add, two_mul, Complex.ofReal_pow]

/-- Polar evaluation of `Z_{k+1, k}`: `Z_{k+1, k} ↦ ∑_j r_j^{2k+1} e^{i θ_j}`. -/
theorem polarEval_phasePowerSum_step {N : ℕ} (r θ : Fin N → ℝ) (k : ℕ) :
    polarEval r θ (phasePowerSum (k + 1) k) =
      ∑ j : Fin N, (r j : ℂ) ^ (2 * k + 1) * Complex.exp (Complex.I * θ j) := by
  rw [phasePowerSum_def, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, map_pow, polarEval_zVar, polarEval_zBarVar, pow_succ, mul_pow, mul_pow]
  have hexp : Complex.exp (Complex.I * (θ j : ℂ)) ^ k *
      Complex.exp (-Complex.I * (θ j : ℂ)) ^ k = 1 := by
    rw [← mul_pow, ← Complex.exp_add]
    have h0 : Complex.I * (θ j : ℂ) + -Complex.I * (θ j : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero, one_pow]
  have hpow : (r j : ℂ) ^ (2 * k + 1) = (r j : ℂ) ^ k * (r j : ℂ) * (r j : ℂ) ^ k := by
    rw [pow_succ, two_mul, pow_add]
    ring
  rw [hpow]
  calc
    (r j : ℂ) ^ k * Complex.exp (Complex.I * (θ j : ℂ)) ^ k *
        ((r j : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))) *
        ((r j : ℂ) ^ k * Complex.exp (-Complex.I * (θ j : ℂ)) ^ k)
      = ((r j : ℂ) ^ k * (r j : ℂ) * (r j : ℂ) ^ k * Complex.exp (Complex.I * (θ j : ℂ))) *
          (Complex.exp (Complex.I * (θ j : ℂ)) ^ k *
            Complex.exp (-Complex.I * (θ j : ℂ)) ^ k) := by ring
    _ = (r j : ℂ) ^ k * (r j : ℂ) * (r j : ℂ) ^ k * Complex.exp (Complex.I * (θ j : ℂ)) := by
      rw [hexp, mul_one]

/-- Polar evaluation of `Z_{0, 1}`: `Z_{0, 1} ↦ ∑_j r_j e^{-i θ_j}`. -/
theorem polarEval_phasePowerSum_zero_one {N : ℕ} (r θ : Fin N → ℝ) :
    polarEval r θ (phasePowerSum 0 1) =
      ∑ j : Fin N, (r j : ℂ) * Complex.exp (-Complex.I * θ j) := by
  rw [phasePowerSum_def, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [polarEval_zBarVar]

/-- Imaginary part of the polar evaluation of `Z_{k+1, k} Z_{0, 1}` gives `J_k`. -/
theorem polarEval_phasePowerSum_im {N : ℕ} (r θ : Fin N → ℝ) (k : ℕ) :
    (polarEval r θ (phasePowerSum (k + 1) k * phasePowerSum 0 1)).im = polarJ k r θ := by
  rw [map_mul, polarEval_phasePowerSum_step, polarEval_phasePowerSum_zero_one,
    Finset.sum_mul_sum, Complex.im_sum, polarJ_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hprod :
      (r i : ℂ) ^ (2 * k + 1) * Complex.exp (Complex.I * (θ i : ℂ)) *
        ((r j : ℂ) * Complex.exp (-Complex.I * (θ j : ℂ))) =
      ((r i ^ (2 * k + 1) * r j : ℝ) : ℂ) * Complex.exp (((θ i - θ j : ℝ) : ℂ) * Complex.I) := by
    have hexp : Complex.exp (Complex.I * (θ i : ℂ)) * Complex.exp (-Complex.I * (θ j : ℂ)) =
        Complex.exp (((θ i - θ j : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      (r i : ℂ) ^ (2 * k + 1) * Complex.exp (Complex.I * (θ i : ℂ)) *
          ((r j : ℂ) * Complex.exp (-Complex.I * (θ j : ℂ)))
        = ((r i : ℂ) ^ (2 * k + 1) * (r j : ℂ)) *
            (Complex.exp (Complex.I * (θ i : ℂ)) * Complex.exp (-Complex.I * (θ j : ℂ))) := by
          ring
      _ = ((r i ^ (2 * k + 1) * r j : ℝ) : ℂ) *
            Complex.exp (((θ i - θ j : ℝ) : ℂ) * Complex.I) := by
          rw [hexp]
          push_cast
          rfl
  rw [hprod, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring

/-! ### Partial-derivative verification for `polarJacobian` -/

/-- Top-left block of `polarJacobian` as a standalone `N × N` matrix `V`. -/
noncomputable def polarV {N : ℕ} (r : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun k j : Fin N =>
    (2 * ((k.val + 1 : ℕ) : ℝ)) * r j ^ (2 * k.val + 1)

/-- Bottom-left block of `polarJacobian` as a standalone `(N - 1) × N` matrix `U`. -/
noncomputable def polarU {N : ℕ} (r θ : Fin N → ℝ) : Matrix (Fin (N - 1)) (Fin N) ℝ :=
  Matrix.of fun (k : Fin (N - 1)) (j : Fin N) =>
    ((2 * (k.val + 1) + 1 : ℕ) : ℝ) * r j ^ (2 * (k.val + 1)) *
      (∑ l : Fin N, r l * Real.sin (θ j - θ l)) +
    (∑ i : Fin N, r i ^ (2 * (k.val + 1) + 1) * Real.sin (θ i - θ j))

/-- Bottom-right block of `polarJacobian` as a standalone `(N - 1) × N` matrix `W`. -/
noncomputable def polarW {N : ℕ} (r θ : Fin N → ℝ) : Matrix (Fin (N - 1)) (Fin N) ℝ :=
  Matrix.of fun (k : Fin (N - 1)) (j : Fin N) =>
    r j * ((∑ l : Fin N, r l * Real.cos (θ l - θ j)) * r j ^ (2 * (k.val + 1)) -
      (∑ l : Fin N, r l ^ (2 * (k.val + 1) + 1) * Real.cos (θ l - θ j)))

private theorem polarJacobian_eq_fromBlocks {N : ℕ} (r θ : Fin N → ℝ) :
    polarJacobian r θ = Matrix.fromBlocks (polarV r) 0 (polarU r θ) (polarW r θ) := by
  rw [polarJacobian_def]
  rfl

/-- Verification that the top-left entry of `polarJacobian` equals `∂I_{k+1} / ∂r_j`. -/
theorem hasDerivAt_polarI_r {N : ℕ} (r θ : Fin N → ℝ) (k j : Fin N) :
    HasDerivAt (fun t => polarI (k.val + 1) (Function.update r j t))
      (polarJacobian r θ (Sum.inl k) (Sum.inl j)) (r j) := by
  have hfun : (fun t => polarI (k.val + 1) (Function.update r j t)) =
      fun t => ∑ l : Fin N, Function.update r j t l ^ (2 * (k.val + 1)) := by
    ext t
    exact polarI_def (k.val + 1) (Function.update r j t)
  rw [hfun]
  have hterm : ∀ l ∈ (Finset.univ : Finset (Fin N)),
      HasDerivAt (fun t => Function.update r j t l ^ (2 * (k.val + 1)))
        (if l = j then (2 * ((k.val + 1 : ℕ) : ℝ)) * r j ^ (2 * k.val + 1) else 0) (r j) := by
    intro l _
    by_cases hlj : l = j
    · subst hlj
      have hd := hasDerivAt_pow (2 * (k.val + 1)) (r l)
      have hexp : 2 * (k.val + 1) - 1 = 2 * k.val + 1 := by omega
      have hcast : ((2 * (k.val + 1) : ℕ) : ℝ) = 2 * ((k.val + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hexp, hcast] at hd
      simpa using hd
    · have hc : (fun t => Function.update r j t l ^ (2 * (k.val + 1))) =
          fun _ => r l ^ (2 * (k.val + 1)) := by
        ext t
        simp [Function.update_of_ne hlj]
      rw [hc]
      simpa [hlj] using hasDerivAt_const (r j) (r l ^ (2 * (k.val + 1)))
  have hsum := HasDerivAt.fun_sum hterm
  convert hsum using 1
  rw [polarJacobian_eq_fromBlocks]
  simp [polarV]

/-- Verification that the top-right entry of `polarJacobian` equals `∂I_{k+1} / ∂θ_j = 0`. -/
theorem hasDerivAt_polarI_theta {N : ℕ} (r θ : Fin N → ℝ) (k j : Fin N) :
    HasDerivAt (fun _ => polarI (k.val + 1) r)
      (polarJacobian r θ (Sum.inl k) (Sum.inr j)) (θ j) := by
  rw [polarJacobian_eq_fromBlocks]
  simpa using hasDerivAt_const (θ j) (polarI (k.val + 1) r)

/-- Verification that the bottom-left entry of `polarJacobian` equals `∂J_{k+1} / ∂r_j`. -/
theorem hasDerivAt_polarJ_r {N : ℕ} (r θ : Fin N → ℝ) (k : Fin (N - 1)) (j : Fin N) :
    HasDerivAt (fun t => polarJ (k.val + 1) (Function.update r j t) θ)
      (polarJacobian r θ (Sum.inr k) (Sum.inl j)) (r j) := by
  let m : ℕ := k.val + 1
  have hfun : (fun t => polarJ m (Function.update r j t) θ) =
      fun t => ∑ i : Fin N, ∑ l : Fin N,
        Function.update r j t i ^ (2 * m + 1) * Function.update r j t l *
          Real.sin (θ i - θ l) := by
    ext t
    exact polarJ_def m (Function.update r j t) θ
  rw [hfun]
  have hpair : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      HasDerivAt
        (fun t => ∑ l : Fin N, Function.update r j t i ^ (2 * m + 1) *
          Function.update r j t l * Real.sin (θ i - θ l))
        (∑ l : Fin N,
          ((if i = j then ((2 * m + 1 : ℕ) : ℝ) * r j ^ (2 * m) * r l * Real.sin (θ j - θ l)
            else 0) +
           (if l = j then r i ^ (2 * m + 1) * Real.sin (θ i - θ j) else 0)))
        (r j) := by
    intro i _
    apply HasDerivAt.fun_sum
    intro l _
    by_cases hij : i = j
    · subst hij
      by_cases hlj : l = i
      · subst hlj
        have hzero : (fun t => Function.update r l t l ^ (2 * m + 1) *
            Function.update r l t l * Real.sin (θ l - θ l)) = fun _ => 0 := by
          ext t
          simp
        rw [hzero]
        simpa using hasDerivAt_const (r l) (0 : ℝ)
      · have hfn : (fun t => Function.update r i t i ^ (2 * m + 1) *
            Function.update r i t l * Real.sin (θ i - θ l)) =
            fun t => t ^ (2 * m + 1) * (r l * Real.sin (θ i - θ l)) := by
          ext t
          simp [Function.update_of_ne hlj, mul_assoc]
        rw [hfn]
        have hd := (hasDerivAt_pow (2 * m + 1) (r i)).mul_const (r l * Real.sin (θ i - θ l))
        simpa [hlj, mul_assoc] using hd
    · by_cases hlj : l = j
      · subst hlj
        have hfn : (fun t => Function.update r l t i ^ (2 * m + 1) *
            Function.update r l t l * Real.sin (θ i - θ l)) =
            fun t => t * (r i ^ (2 * m + 1) * Real.sin (θ i - θ l)) := by
          ext t
          simp [Function.update_of_ne hij]
          ring
        rw [hfn]
        have hd := (hasDerivAt_id (r l)).mul_const (r i ^ (2 * m + 1) * Real.sin (θ i - θ l))
        simpa [hij] using hd
      · have hfn : (fun t => Function.update r j t i ^ (2 * m + 1) *
            Function.update r j t l * Real.sin (θ i - θ l)) =
            fun _ => r i ^ (2 * m + 1) * r l * Real.sin (θ i - θ l) := by
          ext t
          simp [Function.update_of_ne hij, Function.update_of_ne hlj]
        rw [hfn]
        simpa [hij, hlj] using hasDerivAt_const (r j) (r i ^ (2 * m +
          1) * r l * Real.sin (θ i - θ l))
  have hsum := HasDerivAt.fun_sum hpair
  convert hsum using 1
  rw [polarJacobian_eq_fromBlocks]
  simp only [Matrix.fromBlocks_apply₂₁, polarU, Matrix.of_apply, Finset.sum_add_distrib]
  have hfirst :
      (∑ i : Fin N, ∑ l : Fin N,
        if i = j then ((2 * m + 1 : ℕ) : ℝ) * r j ^ (2 * m) * r l * Real.sin (θ j - θ l) else 0) =
      ((2 * (k.val + 1) + 1 : ℕ) : ℝ) * r j ^ (2 * (k.val + 1)) *
        (∑ l : Fin N, r l * Real.sin (θ j - θ l)) := by
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      dsimp [m]
      push_cast
      ring
    · intro i _ hij
      exact Finset.sum_eq_zero fun _ _ => ite_eq_right_iff.mpr fun h => absurd h hij
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hsecond :
      (∑ i : Fin N, ∑ l : Fin N,
        if l = j then r i ^ (2 * m + 1) * Real.sin (θ i - θ j) else 0) =
      ∑ i : Fin N, r i ^ (2 * (k.val + 1) + 1) * Real.sin (θ i - θ j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [m]
  rw [hfirst, hsecond]

/-- Verification that the bottom-right entry of `polarJacobian` equals `∂J_{k+1} / ∂θ_j`. -/
theorem hasDerivAt_polarJ_theta {N : ℕ} (r θ : Fin N → ℝ) (k : Fin (N - 1)) (j : Fin N) :
    HasDerivAt (fun t => polarJ (k.val + 1) r (Function.update θ j t))
      (polarJacobian r θ (Sum.inr k) (Sum.inr j)) (θ j) := by
  let m : ℕ := k.val + 1
  have hfun : (fun t => polarJ m r (Function.update θ j t)) =
      fun t => ∑ i : Fin N, ∑ l : Fin N,
        r i ^ (2 * m + 1) * r l *
          Real.sin (Function.update θ j t i - Function.update θ j t l) := by
    ext t
    exact polarJ_def m r (Function.update θ j t)
  rw [hfun]
  have hpair : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      HasDerivAt
        (fun t => ∑ l : Fin N, r i ^ (2 * m + 1) * r l *
          Real.sin (Function.update θ j t i - Function.update θ j t l))
        (∑ l : Fin N,
          ((if i = j then r j ^ (2 * m + 1) * r l * Real.cos (θ l - θ j) else 0) -
           (if l = j then r i ^ (2 * m + 1) * r j * Real.cos (θ i - θ j) else 0)))
        (θ j) := by
    intro i _
    apply HasDerivAt.fun_sum
    intro l _
    by_cases hij : i = j
    · subst hij
      by_cases hlj : l = i
      · subst hlj
        have hzero : (fun t => r l ^ (2 * m + 1) * r l *
            Real.sin (Function.update θ l t l - Function.update θ l t l)) = fun _ => 0 := by
          ext t
          simp
        rw [hzero]
        simpa using hasDerivAt_const (θ l) (0 : ℝ)
      · have hfn : (fun t => r i ^ (2 * m + 1) * r l *
            Real.sin (Function.update θ i t i - Function.update θ i t l)) =
            fun t => r i ^ (2 * m + 1) * r l * Real.sin (t - θ l) := by
          ext t
          simp [Function.update_of_ne hlj]
        rw [hfn]
        have hd : HasDerivAt (fun t => Real.sin (t - θ l)) (Real.cos (θ l - θ i)) (θ i) := by
          have hsub : HasDerivAt (fun t => t - θ l) 1 (θ i) := by
            simpa using (hasDerivAt_id (θ i)).sub_const (θ l)
          have hsin := hsub.sin
          rw [mul_one, ← Real.cos_neg (θ i - θ l), neg_sub] at hsin
          exact hsin
        simpa [hlj, mul_assoc] using hd.const_mul (r i ^ (2 * m + 1) * r l)
    · by_cases hlj : l = j
      · subst hlj
        have hfn : (fun t => r i ^ (2 * m + 1) * r l *
            Real.sin (Function.update θ l t i - Function.update θ l t l)) =
            fun t => r i ^ (2 * m + 1) * r l * Real.sin (θ i - t) := by
          ext t
          simp [Function.update_of_ne hij]
        rw [hfn]
        have hd : HasDerivAt (fun t => Real.sin (θ i - t)) (-Real.cos (θ i - θ l)) (θ l) := by
          have hsub : HasDerivAt (fun t => θ i - t) (-1) (θ l) := by
            simpa using (hasDerivAt_id (θ l)).const_sub (θ i)
          simpa using hsub.sin
        have hmul := hd.const_mul (r i ^ (2 * m + 1) * r l)
        simpa [hij, mul_neg] using hmul
      · have hfn : (fun t => r i ^ (2 * m + 1) * r l *
            Real.sin (Function.update θ j t i - Function.update θ j t l)) =
            fun _ => r i ^ (2 * m + 1) * r l * Real.sin (θ i - θ l) := by
          ext t
          simp [Function.update_of_ne hij, Function.update_of_ne hlj]
        rw [hfn]
        simpa [hij, hlj] using hasDerivAt_const (θ j) (r i ^ (2 * m +
          1) * r l * Real.sin (θ i - θ l))
  have hsum := HasDerivAt.fun_sum hpair
  convert hsum using 1
  rw [polarJacobian_eq_fromBlocks]
  simp only [Matrix.fromBlocks_apply₂₂, polarW, Matrix.of_apply, Finset.sum_sub_distrib]
  have h1 : ∑ i : Fin N, ∑ l : Fin N,
      (if i = j then r j ^ (2 * m + 1) * r l * Real.cos (θ l - θ j) else 0) =
      r j * ((∑ l : Fin N, r l * Real.cos (θ l - θ j)) * r j ^ (2 * m)) := by
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [pow_succ]
      ring
    · intro i _ hij
      simp [hij]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have h2 : ∑ i : Fin N, ∑ l : Fin N,
      (if l = j then r i ^ (2 * m + 1) * r j * Real.cos (θ i - θ j) else 0) =
      r j * ∑ l : Fin N, r l ^ (2 * m + 1) * Real.cos (θ l - θ j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  rw [h1, h2, mul_sub]

/-! ### Full rank of the Vandermonde block `V` -/

/-- The Vandermonde-type block `V` has nonzero determinant whenever all `r_j ≠ 0` and the
squares `r_j^2` are pairwise distinct. -/
theorem polarV_det_ne_zero {N : ℕ} (r : Fin N → ℝ)
    (hr : ∀ j, r j ≠ 0) (hinj : Function.Injective (fun j => r j ^ 2)) :
    (polarV r).det ≠ 0 := by
  let dRow : Fin N → ℝ := fun k => 2 * ((k.val + 1 : ℕ) : ℝ)
  have hfac : polarV r =
      Matrix.diagonal dRow * (Matrix.vandermonde (fun j => r j ^ 2))ᵀ * Matrix.diagonal r := by
    ext k j
    simp only [polarV, Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply, Matrix.vandermonde_apply, dRow]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte]
        rw [← pow_mul, pow_succ]
        ring
      · intro l _ hlk
        simp [Ne.symm hlk]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    · intro l _ hlj
      simp [hlj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    Matrix.det_transpose]
  have hdRow : ∏ k : Fin N, dRow k ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun k _ => ?_
    dsimp [dRow]
    positivity
  have hvand : (Matrix.vandermonde (fun j => r j ^ 2)).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hinj
  have hrprod : ∏ j : Fin N, r j ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => hr j
  exact mul_ne_zero (mul_ne_zero hdRow hvand) hrprod

/-- Full rank of the Vandermonde block `V`: `\mathrm{rank}(V) = N`. -/
theorem polarV_rank {N : ℕ} (r : Fin N → ℝ)
    (hr : ∀ j, r j ≠ 0) (hinj : Function.Injective (fun j => r j ^ 2)) :
    (polarV r).rank = N := by
  have hunit : IsUnit (polarV r) :=
    (Matrix.isUnit_iff_isUnit_det (polarV r)).mpr
      (isUnit_iff_ne_zero.mpr (polarV_det_ne_zero r hr hinj))
  simpa using Matrix.rank_of_isUnit (polarV r) hunit

/-! ### Full rank of the angular block `W₀` via the polynomial-root argument -/

/-- Full rank of `W₀ = W(r, 0)` whenever `N > 0`, `r_j > 0` for all `j`, and the squares `r_j^2`
are pairwise distinct. Follows the polynomial-degree argument on
`P(X) = A_0 ∑_{k=1}^{N-1} c_k X^k - ∑_{k=1}^{N-1} c_k A_k`. -/
theorem polarW_zero_rank {N : ℕ} (hN : 0 < N) (r : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hinj : Function.Injective (fun j => r j ^ 2)) :
    (polarW r 0).rank = N - 1 := by
  have hinj_rows : ∀ c : Fin (N - 1) → ℝ,
      (∀ j : Fin N, ∑ k : Fin (N - 1), c k * polarW r 0 k j = 0) → c = 0 := by
    intro c hc
    let A₀ : ℝ := ∑ l : Fin N, r l
    let A : Fin (N - 1) → ℝ := fun k => ∑ l : Fin N, r l ^ (2 * (k.val + 1) + 1)
    let P : Polynomial ℝ :=
      Polynomial.C A₀ * (∑ k : Fin (N - 1), Polynomial.C (c k) * Polynomial.X ^ (k.val + 1)) -
        Polynomial.C (∑ k : Fin (N - 1), c k * A k)
    have hPeval : ∀ j : Fin N, P.eval (r j ^ 2) = 0 := by
      intro j
      have hcj := hc j
      have hW : ∀ k : Fin (N - 1),
          polarW r 0 k j = r j * (A₀ * (r j ^ 2) ^ (k.val + 1) - A k) := by
        intro k
        simp only [polarW, Matrix.of_apply, Pi.zero_apply, sub_zero, Real.cos_zero, mul_one,
          A₀, A]
        rw [← pow_mul]
      have hfactor : ∑ k : Fin (N - 1), c k * polarW r 0 k j =
          r j * (A₀ * (∑ k : Fin (N - 1), c k * (r j ^ 2) ^ (k.val + 1)) -
            ∑ k : Fin (N - 1), c k * A k) := by
        simp_rw [hW]
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [hfactor] at hcj
      have hzero : A₀ * (∑ k : Fin (N - 1), c k * (r j ^ 2) ^ (k.val + 1)) -
          ∑ k : Fin (N - 1), c k * A k = 0 :=
        (mul_eq_zero.mp hcj).resolve_left (ne_of_gt (hr j))
      have heval_sum :
          Polynomial.eval (r j ^ 2)
            (∑ k : Fin (N - 1), Polynomial.C (c k) * Polynomial.X ^ (k.val + 1)) =
            ∑ k : Fin (N - 1), c k * (r j ^ 2) ^ (k.val + 1) := by
        rw [← Polynomial.coe_evalRingHom, map_sum]
        simp
      have hevalP :
          P.eval (r j ^ 2) =
            A₀ * (∑ k : Fin (N - 1), c k * (r j ^ 2) ^ (k.val + 1)) -
              ∑ k : Fin (N - 1), c k * A k := by
        dsimp [P]
        rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
          heval_sum]
      rw [hevalP, hzero]
    have hdeg : P.natDegree ≤ N - 1 := by
      have hsum_deg :
          (∑ k : Fin (N - 1), Polynomial.C (c k) * Polynomial.X ^ (k.val + 1)).natDegree ≤
            N - 1 := by
        apply Polynomial.natDegree_sum_le_of_forall_le
        intro k _
        calc
          (Polynomial.C (c k) * Polynomial.X ^ (k.val + 1)).natDegree
            ≤ (Polynomial.C (c k)).natDegree + (Polynomial.X ^ (k.val + 1)).natDegree :=
              Polynomial.natDegree_mul_le
          _ = k.val + 1 := by simp
          _ ≤ N - 1 := by omega
      have hmul_deg :
          (Polynomial.C A₀ *
            ∑ k : Fin (N - 1), Polynomial.C (c k) * Polynomial.X ^ (k.val + 1)).natDegree ≤
            N - 1 := by
        calc
          (Polynomial.C A₀ *
              ∑ k : Fin (N - 1), Polynomial.C (c k) * Polynomial.X ^ (k.val + 1)).natDegree
            ≤ (Polynomial.C A₀).natDegree +
              (∑ k : Fin (N - 1), Polynomial.C (c k) * Polynomial.X ^ (k.val + 1)).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 0 + (N - 1) := by
              rw [Polynomial.natDegree_C]
              exact Nat.add_le_add_left hsum_deg 0
          _ = N - 1 := Nat.zero_add _
      have hC_deg : (Polynomial.C (∑ k : Fin (N - 1), c k * A k)).natDegree ≤ N - 1 := by
        rw [Polynomial.natDegree_C]
        exact Nat.zero_le _
      exact (Polynomial.natDegree_sub_le _ _).trans (max_le hmul_deg hC_deg)
    have hPzero : P = 0 := by
      by_contra hPne
      let S : Finset ℝ := Finset.univ.image (fun j : Fin N => r j ^ 2)
      have hScard : S.card = N := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      have hSsub : S ⊆ P.roots.toFinset := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPne).mpr (hPeval j))
      have hcard_le : N ≤ P.natDegree := by
        calc
          N = S.card := hScard.symm
          _ ≤ P.roots.toFinset.card := Finset.card_le_card hSsub
          _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
          _ ≤ P.natDegree := Polynomial.card_roots' P
      omega
    have hA₀_pos : 0 < A₀ :=
      Finset.sum_pos (fun l _ => hr l) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    funext k
    have hcoeff : P.coeff (k.val + 1) = 0 := by
      rw [hPzero, Polynomial.coeff_zero]
    have hcoeff_calc : P.coeff (k.val + 1) = A₀ * c k := by
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      have hC0 : (Polynomial.C (∑ l : Fin (N - 1), c l * A l)).coeff (k.val + 1) = 0 := by
        rw [Polynomial.coeff_C]
        simp
      rw [hC0, sub_zero, ← Polynomial.lcoeff_apply, map_sum]
      congr 1
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk
        have hne : k.val + 1 ≠ l.val + 1 := fun h => hlk (Fin.ext (by omega))
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
        exact ite_eq_right_iff.mpr fun h => absurd h hne
      · intro hk_mem
        exact absurd (Finset.mem_univ k) hk_mem
    rw [hcoeff_calc] at hcoeff
    exact (mul_eq_zero.mp hcoeff).resolve_left (ne_of_gt hA₀_pos)
  simpa using rank_eq_card_of_vecMul_injective (polarW r 0) hinj_rows

/-! ### Full rank of the point-particle polar Jacobian -/

/-- Full rank (`2N - 1`) of the point-particle polar Jacobian `\mathcal{J}(r, 0)` for `N > 0`,
positive radii `r_j > 0`, and pairwise distinct squared radii `r_j^2`. -/
theorem polarJacobian_rank {N : ℕ} (hN : 0 < N) (r : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hinj : Function.Injective (fun j => r j ^ 2)) :
    (polarJacobian r 0).rank = 2 * N - 1 := by
  have hV : (polarV r).rank = N := polarV_rank r (fun j => ne_of_gt (hr j)) hinj
  have hW : (polarW r 0).rank = N - 1 := polarW_zero_rank hN r hr hinj
  have hge : (polarV r).rank + (polarW r 0).rank ≤ (polarJacobian r 0).rank := by
    rw [polarJacobian_eq_fromBlocks]
    exact matrix_fromBlocks_rank_ge (polarV r) (polarU r 0) (polarW r 0)
  have hle : (polarJacobian r 0).rank ≤ Fintype.card (Fin N ⊕ Fin (N - 1)) :=
    Matrix.rank_le_card_height (polarJacobian r 0)
  have hcard : Fintype.card (Fin N ⊕ Fin (N - 1)) = 2 * N - 1 := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  omega

/-- Explicit non-vacuity witness showing that `polarJacobian` achieves full rank `2N - 1` at
`r_j = j + 1`, `θ_j = 0` for every `N > 0`. -/
theorem exists_polarJacobian_full_rank {N : ℕ} (hN : 0 < N) :
    ∃ r θ : Fin N → ℝ, (∀ j, 0 < r j) ∧ (polarJacobian r θ).rank = 2 * N - 1 := by
  let r : Fin N → ℝ := fun j => (j.val + 1 : ℝ)
  have hr : ∀ j : Fin N, 0 < r j := fun j => by
    dsimp [r]
    positivity
  have hinj : Function.Injective (fun j => r j ^ 2) := by
    intro i j hij
    have hi : 0 < r i := hr i
    have hj : 0 < r j := hr j
    have heq : r i = r j := by nlinarith
    have hval : (i.val : ℝ) = (j.val : ℝ) := by
      dsimp [r] at heq
      linarith
    exact Fin.ext (Nat.cast_injective hval)
  exact ⟨r, 0, hr, polarJacobian_rank hN r hr hinj⟩

end

end Papers.arxiv_2607_18872
