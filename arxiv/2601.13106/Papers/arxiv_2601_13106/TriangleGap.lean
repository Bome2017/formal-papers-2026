module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincenzo Lipardi, David Mestel, Georgios
   Stamoulis, "Product-State Approximation Algorithms for the Transverse Field Ising Model",
   arXiv:2601.13106, https://arxiv.org/abs/2601.13106. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_13106.Interpolation
public import Papers.arxiv_2601_13106.Model
public import Papers.arxiv_2601_13106.SocSdp
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 7: Product-State `169 / 180` Optimality Gap on a 3-Qubit Triangle Instance

This module formalizes Section 7 (`main.tex:912-1039`) of *Product-State Approximation Algorithms
for the Transverse Field Ising Model* (`arXiv:2601.13106`):

* Defines the 3-qubit triangle instance `triangleInstance` (`V = Fin 3`, `E = {{0,1},{1,2},{0,2}}`,
  `w = 1`, `h = 3/5`, `J = +1`).
* Exhibits an explicit 8-vector orthogonal eigenbasis (`triangleEigvec`, `triangleEigval`) of the
  `8 × 8` Hamiltonian `H_t = hamiltonianTFIM' triangleInstance`, proving its full spectrum
  `{18/5, 16/5 (×2), 13/5 (×2), (8 ± √19)/5, 4/5}` and exact optimum `OPT = 18/5`
  (`triangle_opt_eq`).
* Proves Section 7, Lemma 12 `OPT_prod = 169/50` (`triangle_optProd_eq`) with a fully algebraic
  proof (stereographic parameterization + sum-of-squares decomposition, rigorously closing the
  `all z_i ≠ 0` case that the source paper left to numerical optimization), together with the
  optimal pure product state `triangleOptimalProductState` / `triangleOptimalKet`.
* Proves Section 7, Corollary 1 (`triangle_optProd_div_opt`,
  `no_product_state_approx_exceeds_169_180`): `OPT_prod / OPT = 169/180 ≈ 0.938888`, so no
  product-state approximation algorithm can guarantee a worst-case ratio exceeding `169/180`.
* Provides an unconditional joint non-vacuity witness (`nonvacuity_witness_triangle`) on this
  non-degenerate 3-qubit instance.

## Main definitions

* `triangleInstance`: the 3-qubit triangle TFIM instance of Section 7.
* `triangleEigval`, `triangleEigvec`: full 8-element orthogonal eigenbasis of `H_t`.
* `triangleOptimalProductState`, `triangleOptimalKet`: optimal product state achieving `169/50`.

## Main results

* `triangleEigvec_isEigenvector`, `triangle_opt_eq`: exact spectrum and `OPT = 18/5`.
* `triangle_productState_le`, `expectVal_triangleOptimalProductState`,
  `pureState_triangleOptimalKet_eq`, `triangle_optProd_eq`: Section 7, Lemma 12 (`OPT_prod =
  169/50`).
* `triangle_optProd_div_opt`, `no_product_state_approx_exceeds_169_180`: Section 7, Corollary 1
  (`169/180` upper bound on product-state approximation ratios).
* `nonvacuity_witness_triangle`: joint non-vacuity witness for `TFIMInstance`, `SocSdpSolution`,
  `IsProductState`, and `OPT > 0`.
-/

public section

namespace Papers.arxiv_2601_13106

open Matrix Finset Real Set Cslib.Quantum Cslib.BitString
open scoped RealInnerProductSpace

/-! ### The 3-Qubit Triangle Instance and Explicit Action of `H_t` -/

/-- **Section 7 (`main.tex:918-926`)**: 3-qubit triangle TFIM instance with `V = Fin 3`,
`E = {{0,1}, {1,2}, {0,2}}`, unit weights `w = 1`, uniform field `h = 3/5`, and `J = +1`. -/
noncomputable def triangleInstance : TFIMInstance (Fin 3) where
  edges := {s(0, 1), s(1, 2), s(0, 2)}
  loopless := by decide
  w := fun _ ↦ 1
  w_nonneg := fun _ _ ↦ zero_le_one
  J := fun _ ↦ 1
  J_sign := fun _ _ ↦ Or.inl rfl
  h := fun _ ↦ 3 / 5
  h_nonneg := fun _ ↦ by norm_num

private theorem triangle_edges_ne1 :
    s((0 : Fin 3), 1) ∉ ({s(1, 2), s(0, 2)} : Finset (Sym2 (Fin 3))) := by decide

private theorem triangle_edges_ne2 :
    s((1 : Fin 3), 2) ∉ ({s(0, 2)} : Finset (Sym2 (Fin 3))) := by decide

private theorem forall_fin3_bool {P : (Fin 3 → Bool) → Prop}
    (h : ∀ a b c : Bool, P ![a, b, c]) : ∀ y : Fin 3 → Bool, P y := fun y ↦ by
  have hy : y = ![y 0, y 1, y 2] := by ext i; fin_cases i <;> rfl
  rw [hy]; exact h (y 0) (y 1) (y 2)

private theorem sum_fin3_bool {M : Type*} [AddCommMonoid M] (f : (Fin 3 → Bool) → M) :
    ∑ y : Fin 3 → Bool, f y =
      f ![false, false, false] + f ![true, false, false] + f ![false, true, false] +
      f ![false, false, true] + f ![false, true, true] + f ![true, false, true] +
      f ![true, true, false] + f ![true, true, true] := by
  let e : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
    { toFun := fun y ↦ (y 0, y 1, y 2)
      invFun := fun t ↦ ![t.1, t.2.1, t.2.2]
      left_inv := fun y ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [← Equiv.sum_comp e.symm]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, Equiv.coe_fn_symm_mk]
  abel

/-- Classical `Z`-basis energy of `triangleInstance`: `0` on aligned strings `000, 111` and `2`
on all six weight-1 / weight-2 strings. -/
theorem classicalZObj_triangle (y : Fin 3 → Bool) :
    classicalZObj triangleInstance y = if y 0 = y 1 ∧ y 1 = y 2 then 0 else 2 := by
  rw [classicalZObj_eq]
  change ∑ e ∈ ({s(0, 1), s(1, 2), s(0, 2)} : Finset (Sym2 (Fin 3))), _ = _
  rw [Finset.sum_insert triangle_edges_ne1, Finset.sum_insert triangle_edges_ne2,
    Finset.sum_singleton]
  simp only [triangleInstance, Sym2.lift_mk]
  cases y 0 <;> cases y 1 <;> cases y 2 <;> simp [signVal] <;> norm_num

/-- Explicit action of `H_t = hamiltonianTFIM' triangleInstance` on any vector `v`. -/
theorem triangleHam_mulVec (v : (Fin 3 → Bool) → ℂ) (y : Fin 3 → Bool) :
    (hamiltonianTFIM' triangleInstance *ᵥ v) y =
      (classicalZObj triangleInstance y : ℂ) * v y +
        (3 / 10 : ℂ) * (3 * v y +
          v (Function.update y 0 (!(y 0))) +
          v (Function.update y 1 (!(y 1))) +
          v (Function.update y 2 (!(y 2)))) := by
  rw [hamiltonianTFIM'_eq, Matrix.add_mulVec, Pi.add_apply, hamiltonianZ_eq_diagonal,
    Matrix.mulVec_diagonal, hamiltonianX_eq]
  congr 1
  rw [Matrix.sum_mulVec, Finset.sum_apply, Fin.sum_univ_three]
  simp only [triangleInstance, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    pauliXAt_mulVec, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  push_cast
  ring

/-! ### Full 8-Vector Orthogonal Eigenbasis and `OPT = 18 / 5` (`main.tex:929-934`) -/

/-- The 8 eigenvalues of `H_t`: `{18/5, 16/5 (×2), 13/5 (×2), (8 ± √19)/5, 4/5}`. -/
noncomputable def triangleEigval : Fin 8 → ℝ :=
  ![18 / 5, 16 / 5, 16 / 5, 13 / 5, 13 / 5,
    (8 + Real.sqrt 19) / 5, (8 - Real.sqrt 19) / 5, 4 / 5]

/-- Real-valued orthogonal eigenvectors of `H_t` matching `triangleEigval`. -/
noncomputable def triangleEigvecReal : Fin 8 → (Fin 3 → Bool) → ℝ
  | 0 => fun y ↦ if y 0 = y 1 ∧ y 1 = y 2 then 1 else 3
  | 1 => fun y ↦ match y 0, y 1, y 2 with
      | true, false, false => 1
      | false, true, false => -1
      | false, true, true => -1
      | true, false, true => 1
      | _, _, _ => 0
  | 2 => fun y ↦ match y 0, y 1, y 2 with
      | true, false, false => 1
      | false, true, false => 1
      | false, false, true => -2
      | false, true, true => -1
      | true, false, true => -1
      | true, true, false => 2
      | _, _, _ => 0
  | 3 => fun y ↦ match y 0, y 1, y 2 with
      | true, false, false => 1
      | false, true, false => -1
      | false, true, true => 1
      | true, false, true => -1
      | _, _, _ => 0
  | 4 => fun y ↦ match y 0, y 1, y 2 with
      | true, false, false => 1
      | false, true, false => 1
      | false, false, true => -2
      | false, true, true => 1
      | true, false, true => 1
      | true, true, false => -2
      | _, _, _ => 0
  | 5 => fun y ↦ match y 0, y 1, y 2 with
      | false, false, false => 9
      | true, true, true => -9
      | true, false, false => 7 + 2 * Real.sqrt 19
      | false, true, false => 7 + 2 * Real.sqrt 19
      | false, false, true => 7 + 2 * Real.sqrt 19
      | false, true, true => -(7 + 2 * Real.sqrt 19)
      | true, false, true => -(7 + 2 * Real.sqrt 19)
      | true, true, false => -(7 + 2 * Real.sqrt 19)
  | 6 => fun y ↦ match y 0, y 1, y 2 with
      | false, false, false => 9
      | true, true, true => -9
      | true, false, false => 7 - 2 * Real.sqrt 19
      | false, true, false => 7 - 2 * Real.sqrt 19
      | false, false, true => 7 - 2 * Real.sqrt 19
      | false, true, true => -(7 - 2 * Real.sqrt 19)
      | true, false, true => -(7 - 2 * Real.sqrt 19)
      | true, true, false => -(7 - 2 * Real.sqrt 19)
  | 7 => fun y ↦ if y 0 = y 1 ∧ y 1 = y 2 then 9 else -1

/-- Complex orthogonal eigenvectors of `H_t`. -/
noncomputable def triangleEigvec (k : Fin 8) : (Fin 3 → Bool) → ℂ :=
  fun y ↦ (triangleEigvecReal k y : ℂ)

private theorem update_fin3_0 (a b c : Bool) :
    Function.update ![a, b, c] 0 (!a) = ![!a, b, c] := by
  ext i; fin_cases i <;> rfl

private theorem update_fin3_1 (a b c : Bool) :
    Function.update ![a, b, c] 1 (!b) = ![a, !b, c] := by
  ext i; fin_cases i <;> rfl

private theorem update_fin3_2 (a b c : Bool) :
    Function.update ![a, b, c] 2 (!c) = ![a, b, !c] := by
  ext i; fin_cases i <;> rfl

private theorem sq_sqrt_19 : Real.sqrt 19 ^ 2 = 19 :=
  Real.sq_sqrt (by norm_num)

/-- Every `triangleEigvec k` is an exact eigenvector of `H_t` with eigenvalue `triangleEigval k`. -/
theorem triangleEigvec_isEigenvector (k : Fin 8) :
    hamiltonianTFIM' triangleInstance *ᵥ triangleEigvec k =
      (triangleEigval k : ℂ) • triangleEigvec k := by
  refine funext (forall_fin3_bool fun a b c ↦ ?_)
  rw [triangleHam_mulVec, classicalZObj_triangle, Pi.smul_apply, smul_eq_mul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    update_fin3_0, update_fin3_1, update_fin3_2, triangleEigvec]
  have h310 : (3 / 10 : ℂ) = ((3 / 10 : ℝ) : ℂ) := by push_cast; rfl
  have h3 : (3 : ℂ) = ((3 : ℝ) : ℂ) := by push_cast; rfl
  rw [h310, h3]
  norm_cast
  fin_cases k <;> cases a <;> cases b <;> cases c <;>
    simp only [triangleEigval, triangleEigvecReal, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, Fin.reduceFinMk, Bool.not_false, Bool.not_true,
      and_self, and_false, false_and, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;>
    first | (ring; done) | (ring_nf; rw [sq_sqrt_19]; ring)

/-- Pairwise orthogonality of the 8 real eigenvectors `triangleEigvecReal`. -/
theorem triangleEigvecReal_ortho {j k : Fin 8} (hjk : j ≠ k) :
    ∑ y : Fin 3 → Bool, triangleEigvecReal j y * triangleEigvecReal k y = 0 := by
  rw [sum_fin3_bool]
  fin_cases j <;> fin_cases k
  all_goals first
    | exact absurd rfl hjk
    | (simp only [triangleEigvecReal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.isValue, and_self, and_false, false_and, ↓reduceIte, Bool.false_eq_true,
        Bool.true_eq_false]
       first | (ring; done) | (ring_nf; rw [sq_sqrt_19]; ring))

/-- Every eigenvector `triangleEigvecReal k` has strictly positive squared Euclidean norm. -/
theorem triangleEigvecReal_normSq_pos (k : Fin 8) :
    0 < ∑ y : Fin 3 → Bool, triangleEigvecReal k y * triangleEigvecReal k y := by
  rw [sum_fin3_bool]
  fin_cases k <;>
    simp only [triangleEigvecReal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, and_self, and_false, false_and, ↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false]
  all_goals first
    | (norm_num; done)
    | nlinarith [sq_nonneg (7 + 2 * Real.sqrt 19), sq_nonneg (7 - 2 * Real.sqrt 19)]

/-- Complex inner-product orthogonality `star (triangleEigvec j) ⬝ᵥ triangleEigvec k = 0`. -/
theorem triangleEigvec_dot_eq_zero {j k : Fin 8} (hjk : j ≠ k) :
    star (triangleEigvec j) ⬝ᵥ triangleEigvec k = 0 := by
  simp only [dotProduct, Pi.star_apply, triangleEigvec, Complex.star_def, Complex.conj_ofReal]
  exact_mod_cast triangleEigvecReal_ortho hjk

/-- `star (triangleEigvec k) ⬝ᵥ triangleEigvec k` equals the positive real squared norm. -/
theorem triangleEigvec_dot_self (k : Fin 8) :
    star (triangleEigvec k) ⬝ᵥ triangleEigvec k =
      ((∑ y : Fin 3 → Bool, triangleEigvecReal k y * triangleEigvecReal k y : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, triangleEigvec, Complex.star_def, Complex.conj_ofReal,
    Complex.ofReal_sum, Complex.ofReal_mul]

/-- The 8 eigenvectors `triangleEigvec` are linearly independent over `ℂ`. -/
theorem triangleEigvec_linearIndependent : LinearIndependent ℂ triangleEigvec := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h0 : star (triangleEigvec j) ⬝ᵥ (∑ k : Fin 8, c k • triangleEigvec k) = 0 := by
    rw [hc, dotProduct_zero]
  rw [dotProduct_sum] at h0
  simp only [dotProduct_smul, smul_eq_mul] at h0
  rw [Finset.sum_eq_single j] at h0
  · rw [triangleEigvec_dot_self] at h0
    have hne : ((∑ y : Fin 3 → Bool, triangleEigvecReal j y * triangleEigvecReal j y : ℝ) : ℂ) ≠
        0 := Complex.ofReal_ne_zero.mpr (triangleEigvecReal_normSq_pos j).ne'
    exact (mul_eq_zero.mp h0).resolve_right hne
  · intro k _ hkj
    rw [triangleEigvec_dot_eq_zero (Ne.symm hkj), mul_zero]
  · simp

/-- Every eigenvalue in `triangleEigval` is at most `18 / 5`. -/
theorem triangleEigval_le (k : Fin 8) : triangleEigval k ≤ 18 / 5 := by
  have hs : Real.sqrt 19 ≤ 5 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs0 : 0 ≤ Real.sqrt 19 := Real.sqrt_nonneg 19
  fin_cases k <;> simp only [triangleEigval, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue, Fin.reduceFinMk] <;> linarith

/-- **Section 7 (`main.tex:934`)**: the maximum eigenvalue of the 3-qubit triangle Hamiltonian `H_t`
equals `18 / 5`. -/
theorem triangle_opt_eq : tfimOpt triangleInstance = 18 / 5 := by
  apply le_antisymm
  · obtain ⟨ψ, hψ_norm, hψ_eq⟩ := exists_pureState_expectVal_eq_tfimOpt triangleInstance
    rw [← hψ_eq, expectVal_pureState]
    have hcard : Fintype.card (Fin 8) = Module.finrank ℂ ((Fin 3 → Bool) → ℂ) := by
      rw [Module.finrank_pi, Fintype.card_fin]
      decide
    let B : Module.Basis (Fin 8) ℂ ((Fin 3 → Bool) → ℂ) :=
      basisOfLinearIndependentOfCardEqFinrank triangleEigvec_linearIndependent hcard
    set c : Fin 8 → ℂ := fun k ↦ B.repr ψ.ofLp k
    have hψ_exp : ψ.ofLp = ∑ k : Fin 8, c k • triangleEigvec k := by
      have h := (B.sum_repr ψ.ofLp).symm
      simpa only [B, coe_basisOfLinearIndependentOfCardEqFinrank, c] using h
    have hHψ : hamiltonianTFIM' triangleInstance *ᵥ ψ.ofLp =
        ∑ k : Fin 8, (c k * (triangleEigval k : ℂ)) • triangleEigvec k := by
      rw [hψ_exp, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mulVec_smul, triangleEigvec_isEigenvector k, smul_smul]
    set N : Fin 8 → ℝ := fun k ↦ ∑ y : Fin 3 → Bool, triangleEigvecReal k y * triangleEigvecReal k y
    have hdot_gen : ∀ a : Fin 8 → ℂ,
        star ψ.ofLp ⬝ᵥ (∑ k : Fin 8, a k • triangleEigvec k) =
          ∑ k : Fin 8, star (c k) * a k * (N k : ℂ) := fun a ↦ by
      rw [hψ_exp, star_sum, sum_dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [star_smul, smul_dotProduct, dotProduct_sum]
      simp only [dotProduct_smul, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · rw [triangleEigvec_dot_self]; ring
      · intro k _ hkj; rw [triangleEigvec_dot_eq_zero (Ne.symm hkj), mul_zero]
      · simp
    have hnum : (star ψ.ofLp ⬝ᵥ (hamiltonianTFIM' triangleInstance *ᵥ ψ.ofLp)).re =
        ∑ k : Fin 8, triangleEigval k * (Complex.normSq (c k) * N k) := by
      rw [hHψ, hdot_gen, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hmul : star (c k) * (c k * (triangleEigval k : ℂ)) * (N k : ℂ) =
          (((triangleEigval k * (Complex.normSq (c k) * N k)) : ℝ) : ℂ) := by
        have hns : star (c k) * c k = ((Complex.normSq (c k) : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.normSq_eq_norm_sq]
        calc star (c k) * (c k * (triangleEigval k : ℂ)) * (N k : ℂ)
            = (star (c k) * c k) * (triangleEigval k : ℂ) * (N k : ℂ) := by ring
          _ = ((Complex.normSq (c k) : ℝ) : ℂ) * (triangleEigval k : ℂ) * (N k : ℂ) := by rw [hns]
          _ = _ := by push_cast; ring
      rw [hmul, Complex.ofReal_re]
    have hden : (star ψ.ofLp ⬝ᵥ ψ.ofLp).re = ∑ k : Fin 8, Complex.normSq (c k) * N k := by
      nth_rw 2 [hψ_exp]
      rw [hdot_gen, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hns : star (c k) * c k = ((Complex.normSq (c k) : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.normSq_eq_norm_sq]
      have hmul : star (c k) * c k * (N k : ℂ) = (((Complex.normSq (c k) * N k) : ℝ) : ℂ) := by
        rw [hns]; push_cast; ring
      rw [hmul, Complex.ofReal_re]
    have hnorm1 : (star ψ.ofLp ⬝ᵥ ψ.ofLp).re = 1 := by
      have hsq : ‖ψ‖ ^ 2 = 1 := by rw [hψ_norm, one_pow]
      have hinner : (star ψ.ofLp ⬝ᵥ ψ.ofLp).re = ‖ψ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
          Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      linarith
    rw [hnum]
    calc ∑ k : Fin 8, triangleEigval k * (Complex.normSq (c k) * N k)
        ≤ ∑ k : Fin 8, (18 / 5 : ℝ) * (Complex.normSq (c k) * N k) := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (triangleEigval_le k) ?_
          exact mul_nonneg (Complex.normSq_nonneg _) (triangleEigvecReal_normSq_pos k).le
      _ = (18 / 5 : ℝ) * ∑ k : Fin 8, Complex.normSq (c k) * N k := by rw [← Finset.mul_sum]
      _ = 18 / 5 := by rw [← hden, hnorm1, mul_one]
  · have hN0 : ∑ y : Fin 3 → Bool, triangleEigvecReal 0 y * triangleEigvecReal 0 y = 56 := by
      rw [sum_fin3_bool]
      simp only [triangleEigvecReal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.isValue, and_self, and_false, false_and, ↓reduceIte, Bool.false_eq_true,
        Bool.true_eq_false]
      norm_num
    let s56 : ℝ := Real.sqrt 56
    have hs56_pos : 0 < s56 := Real.sqrt_pos.mpr (by norm_num)
    have hs56_sq : s56 ^ 2 = 56 := Real.sq_sqrt (by norm_num)
    let ψ₀ : EuclideanSpace ℂ (Fin 3 → Bool) :=
      WithLp.toLp 2 (((s56⁻¹ : ℝ) : ℂ) • triangleEigvec 0)
    have hψ₀_dot : star ψ₀.ofLp ⬝ᵥ ψ₀.ofLp = 1 := by
      simp only [ψ₀, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        triangleEigvec_dot_self, hN0, Complex.star_def, Complex.conj_ofReal]
      have hreal : s56⁻¹ * (s56⁻¹ * 56) = 1 := by
        have : s56 ^ 2 = 56 := hs56_sq
        field_simp [hs56_pos.ne']
        linarith
      exact_mod_cast hreal
    have hψ₀_norm : ‖ψ₀‖ = 1 := by
      have hsq : ‖ψ₀‖ ^ 2 = 1 := by
        have hinner : (star ψ₀.ofLp ⬝ᵥ ψ₀.ofLp).re = ‖ψ₀‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
            Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        rw [← hinner, hψ₀_dot, Complex.one_re]
      nlinarith [norm_nonneg ψ₀]
    have hval : expectVal (pureState ψ₀) (hamiltonianTFIM' triangleInstance) = 18 / 5 := by
      rw [expectVal_pureState]
      have hmul : hamiltonianTFIM' triangleInstance *ᵥ ψ₀.ofLp =
          ((18 / 5 : ℝ) : ℂ) • ψ₀.ofLp := by
        simp only [ψ₀, Matrix.mulVec_smul, triangleEigvec_isEigenvector 0,
          smul_smul, triangleEigval, Matrix.cons_val_zero]
        congr 1; ring
      rw [hmul, dotProduct_smul, hψ₀_dot, smul_eq_mul, mul_one]
      norm_num
    rw [← hval]
    exact expectVal_le_tfimOpt triangleInstance (isDensityMatrix_pureState hψ₀_norm)

/-! ### Section 7, Lemma 12: Exact Product-State Optimum `OPT_prod = 169 / 50`
(`main.tex:938-1028`) -/

/-- Exact SOS positivity for the stereographic discriminant `D(u, v) = P² - Q² - R² ≥ 0`. -/
private theorem triangle_stereo_discriminant_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let P : ℝ := 19 + 49 * u ^ 2 + 49 * v ^ 2 + 79 * u ^ 2 * v ^ 2 + 100 * u * v
    let Q : ℝ := 50 * (u + v) * (1 + u * v)
    let R : ℝ := 15 * (1 + u ^ 2) * (1 + v ^ 2)
    0 ≤ P ^ 2 - Q ^ 2 - R ^ 2 := by
  intro P Q R
  set T : ℝ := (u - v) ^ 2
  set p : ℝ := u * v
  have hT : 0 ≤ T := sq_nonneg _
  have hp : 0 ≤ p := mul_nonneg hu hv
  have hid : P ^ 2 - Q ^ 2 - R ^ 2 =
      136 * (1 - 4 * T - 211 / 17 * p) ^ 2 +
        p ^ 2 * (-(1616 / 17) + 4792 * T + 20384 * p + 6016 * p ^ 2) := by
    simp only [P, Q, R, T, p]
    ring
  rw [hid]
  by_cases h : (1 / 2 : ℝ) ≤ 4 * T + 211 / 17 * p
  · have hlin : 0 ≤ -(1616 / 17 : ℝ) + 4792 * T + 20384 * p + 6016 * p ^ 2 := by
      have h1 : 1198 * (4 * T + 211 / 17 * p) ≤ 4792 * T + 20384 * p := by nlinarith
      nlinarith [sq_nonneg p]
    nlinarith [sq_nonneg (1 - 4 * T - 211 / 17 * p), sq_nonneg p]
  · push Not at h
    have h1 : (1 / 2 : ℝ) < 1 - 4 * T - 211 / 17 * p := by linarith
    have hfirst : (34 : ℝ) < 136 * (1 - 4 * T - 211 / 17 * p) ^ 2 := by nlinarith
    have hp_lt : p < 1 / 20 := by nlinarith
    have hp2_lt : p ^ 2 < 1 / 400 := by nlinarith
    have hsec : -(1 : ℝ) ≤ p ^ 2 * (-(1616 / 17) + 4792 * T + 20384 * p + 6016 * p ^ 2) := by
      have hsub : -(1616 / 17 : ℝ) ≤ -(1616 / 17) + 4792 * T + 20384 * p + 6016 * p ^ 2 := by
        nlinarith [sq_nonneg p]
      nlinarith [sq_nonneg p]
    linarith

/-- Core 3-qubit Bloch-ball bound when `z₀, z₁ ≥ 0` and `(x₀, z₀), (x₁, z₁)` lie on the
nonnegative unit quarter-circle. -/
private theorem triangle_bloch_bound_pos_pos {x0 z0 x1 z1 x2 z2 : ℝ}
    (hx0 : 0 ≤ x0) (hz0 : 0 ≤ z0) (h0 : x0 ^ 2 + z0 ^ 2 = 1)
    (hx1 : 0 ≤ x1) (hz1 : 0 ≤ z1) (h1 : x1 ^ 2 + z1 ^ 2 = 1)
    (h2 : x2 ^ 2 + z2 ^ 2 ≤ 1) :
    -(z0 * z1 + z1 * z2 + z0 * z2) + 3 / 5 * (x0 + x1 + x2) ≤ 49 / 25 := by
  set u : ℝ := z0 / (1 + x0)
  set v : ℝ := z1 / (1 + x1)
  have hu : 0 ≤ u := div_nonneg hz0 (by linarith)
  have hv : 0 ≤ v := div_nonneg hz1 (by linarith)
  have h1x0 : (1 + x0 : ℝ) ≠ 0 := by linarith
  have h1x1 : (1 + x1 : ℝ) ≠ 0 := by linarith
  have hu_den : 0 < 1 + u ^ 2 := by positivity
  have hv_den : 0 < 1 + v ^ 2 := by positivity
  have hx0_eq : x0 = (1 - u ^ 2) / (1 + u ^ 2) := by
    rw [eq_div_iff hu_den.ne']
    have hsq : u ^ 2 * (1 + x0) ^ 2 = z0 ^ 2 := by
      simp only [u, div_pow]; rw [div_mul_cancel₀ _ (pow_ne_zero 2 h1x0)]
    apply mul_right_cancel₀ (pow_ne_zero 2 h1x0)
    calc x0 * (1 + u ^ 2) * (1 + x0) ^ 2
        = x0 * (1 + x0) ^ 2 + x0 * (u ^ 2 * (1 + x0) ^ 2) := by ring
      _ = x0 * (1 + x0) ^ 2 + x0 * z0 ^ 2 := by rw [hsq]
      _ = (1 + x0) ^ 2 - z0 ^ 2 := by nlinarith
      _ = (1 + x0) ^ 2 - u ^ 2 * (1 + x0) ^ 2 := by rw [hsq]
      _ = (1 - u ^ 2) * (1 + x0) ^ 2 := by ring
  have hz0_eq : z0 = 2 * u / (1 + u ^ 2) := by
    rw [eq_div_iff hu_den.ne']
    have hsq : u ^ 2 * (1 + x0) ^ 2 = z0 ^ 2 := by
      simp only [u, div_pow]; rw [div_mul_cancel₀ _ (pow_ne_zero 2 h1x0)]
    have hu1 : u * (1 + x0) = z0 := div_mul_cancel₀ z0 h1x0
    apply mul_right_cancel₀ (pow_ne_zero 2 h1x0)
    calc z0 * (1 + u ^ 2) * (1 + x0) ^ 2
        = z0 * (1 + x0) ^ 2 + z0 * (u ^ 2 * (1 + x0) ^ 2) := by ring
      _ = z0 * (1 + x0) ^ 2 + z0 * z0 ^ 2 := by rw [hsq]
      _ = 2 * z0 * (1 + x0) := by nlinarith
      _ = 2 * (u * (1 + x0)) * (1 + x0) := by rw [hu1]
      _ = 2 * u * (1 + x0) ^ 2 := by ring
  have hx1_eq : x1 = (1 - v ^ 2) / (1 + v ^ 2) := by
    rw [eq_div_iff hv_den.ne']
    have hsq : v ^ 2 * (1 + x1) ^ 2 = z1 ^ 2 := by
      simp only [v, div_pow]; rw [div_mul_cancel₀ _ (pow_ne_zero 2 h1x1)]
    apply mul_right_cancel₀ (pow_ne_zero 2 h1x1)
    calc x1 * (1 + v ^ 2) * (1 + x1) ^ 2
        = x1 * (1 + x1) ^ 2 + x1 * (v ^ 2 * (1 + x1) ^ 2) := by ring
      _ = x1 * (1 + x1) ^ 2 + x1 * z1 ^ 2 := by rw [hsq]
      _ = (1 + x1) ^ 2 - z1 ^ 2 := by nlinarith
      _ = (1 + x1) ^ 2 - v ^ 2 * (1 + x1) ^ 2 := by rw [hsq]
      _ = (1 - v ^ 2) * (1 + x1) ^ 2 := by ring
  have hz1_eq : z1 = 2 * v / (1 + v ^ 2) := by
    rw [eq_div_iff hv_den.ne']
    have hsq : v ^ 2 * (1 + x1) ^ 2 = z1 ^ 2 := by
      simp only [v, div_pow]; rw [div_mul_cancel₀ _ (pow_ne_zero 2 h1x1)]
    have hv1 : v * (1 + x1) = z1 := div_mul_cancel₀ z1 h1x1
    apply mul_right_cancel₀ (pow_ne_zero 2 h1x1)
    calc z1 * (1 + v ^ 2) * (1 + x1) ^ 2
        = z1 * (1 + x1) ^ 2 + z1 * (v ^ 2 * (1 + x1) ^ 2) := by ring
      _ = z1 * (1 + x1) ^ 2 + z1 * z1 ^ 2 := by rw [hsq]
      _ = 2 * z1 * (1 + x1) := by nlinarith
      _ = 2 * (v * (1 + x1)) * (1 + x1) := by rw [hv1]
      _ = 2 * v * (1 + x1) ^ 2 := by ring
  set M : ℝ := 49 / 25 + z0 * z1 - 3 / 5 * (x0 + x1)
  have hM_pos : 0 < M := by
    have hx0_le : x0 ≤ 1 := by nlinarith
    have hx1_le : x1 ≤ 1 := by nlinarith
    have hz_nn : 0 ≤ z0 * z1 := mul_nonneg hz0 hz1
    simp only [M]; linarith
  have hcs : (-(z0 + z1) * z2 + 3 / 5 * x2) ^ 2 ≤ (z0 + z1) ^ 2 + 9 / 25 := by
    have h1cs : (-(z0 + z1) * z2 + 3 / 5 * x2) ^ 2 ≤
        ((z0 + z1) ^ 2 + 9 / 25) * (z2 ^ 2 + x2 ^ 2) := by
      nlinarith [sq_nonneg ((z0 + z1) * x2 + 3 / 5 * z2)]
    have hpos : 0 ≤ (z0 + z1) ^ 2 + 9 / 25 := by positivity
    nlinarith
  have hM_sq : (z0 + z1) ^ 2 + 9 / 25 ≤ M ^ 2 := by
    set D : ℝ := 25 * (1 + u ^ 2) * (1 + v ^ 2)
    have hD_pos : 0 < D := by positivity
    set P : ℝ := 19 + 49 * u ^ 2 + 49 * v ^ 2 + 79 * u ^ 2 * v ^ 2 + 100 * u * v
    set Q : ℝ := 50 * (u + v) * (1 + u * v)
    set R : ℝ := 15 * (1 + u ^ 2) * (1 + v ^ 2)
    have hMD : M * D = P := by
      simp only [M, D, P, hx0_eq, hz0_eq, hx1_eq, hz1_eq]
      field_simp
      ring
    have hQD : (z0 + z1) * D = Q := by
      simp only [D, Q, hz0_eq, hz1_eq]
      field_simp
      ring
    have hRD : (3 / 5 : ℝ) * D = R := by simp only [D, R]; ring
    have hdisc : 0 ≤ P ^ 2 - Q ^ 2 - R ^ 2 := triangle_stereo_discriminant_nonneg hu hv
    have hmul : ((z0 + z1) ^ 2 + 9 / 25) * D ^ 2 ≤ M ^ 2 * D ^ 2 := by
      have hL : ((z0 + z1) ^ 2 + 9 / 25) * D ^ 2 = Q ^ 2 + R ^ 2 := by
        calc ((z0 + z1) ^ 2 + 9 / 25) * D ^ 2
            = ((z0 + z1) * D) ^ 2 + ((3 / 5 : ℝ) * D) ^ 2 := by ring
          _ = Q ^ 2 + R ^ 2 := by rw [hQD, hRD]
      have hR : M ^ 2 * D ^ 2 = P ^ 2 := by
        calc M ^ 2 * D ^ 2 = (M * D) ^ 2 := by ring
          _ = P ^ 2 := by rw [hMD]
      linarith
    exact le_of_mul_le_mul_right hmul (pow_pos hD_pos 2)
  have hlin : -(z0 + z1) * z2 + 3 / 5 * x2 ≤ M := by
    nlinarith [sq_nonneg (-(z0 + z1) * z2 + 3 / 5 * x2 - M)]
  simp only [M] at hlin
  linarith

/-- Global Bloch-ball inequality for the 3-qubit triangle instance: for all `(x_i, z_i)` in the
unit disk `x_i² + z_i² ≤ 1`, `-(z₀z₁ + z₁z₂ + z₀z₂) + (3/5)(x₀ + x₁ + x₂) ≤ 49/25`. -/
theorem triangle_bloch_bound {x0 z0 x1 z1 x2 z2 : ℝ}
    (h0 : x0 ^ 2 + z0 ^ 2 ≤ 1) (h1 : x1 ^ 2 + z1 ^ 2 ≤ 1) (h2 : x2 ^ 2 + z2 ^ 2 ≤ 1) :
    -(z0 * z1 + z1 * z2 + z0 * z2) + 3 / 5 * (x0 + x1 + x2) ≤ 49 / 25 := by
  set X0 : ℝ := Real.sqrt (1 - z0 ^ 2)
  set X1 : ℝ := Real.sqrt (1 - z1 ^ 2)
  set X2 : ℝ := Real.sqrt (1 - z2 ^ 2)
  have hX0_ge : x0 ≤ X0 := by
    calc x0 ≤ |x0| := le_abs_self _
      _ = Real.sqrt (x0 ^ 2) := (Real.sqrt_sq_eq_abs x0).symm
      _ ≤ Real.sqrt (1 - z0 ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hX1_ge : x1 ≤ X1 := by
    calc x1 ≤ |x1| := le_abs_self _
      _ = Real.sqrt (x1 ^ 2) := (Real.sqrt_sq_eq_abs x1).symm
      _ ≤ Real.sqrt (1 - z1 ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hX2_ge : x2 ≤ X2 := by
    calc x2 ≤ |x2| := le_abs_self _
      _ = Real.sqrt (x2 ^ 2) := (Real.sqrt_sq_eq_abs x2).symm
      _ ≤ Real.sqrt (1 - z2 ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hX0_sq : X0 ^ 2 + z0 ^ 2 = 1 := by
    rw [Real.sq_sqrt (by nlinarith [sq_nonneg x0])]; ring
  have hX1_sq : X1 ^ 2 + z1 ^ 2 = 1 := by
    rw [Real.sq_sqrt (by nlinarith [sq_nonneg x1])]; ring
  have hX2_sq : X2 ^ 2 + z2 ^ 2 = 1 := by
    rw [Real.sq_sqrt (by nlinarith [sq_nonneg x2])]; ring
  have hX0_nn : 0 ≤ X0 := Real.sqrt_nonneg _
  have hX1_nn : 0 ≤ X1 := Real.sqrt_nonneg _
  have hX2_nn : 0 ≤ X2 := Real.sqrt_nonneg _
  have hX0_le1 : X0 ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg z0])
  have hX1_le1 : X1 ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg z1])
  have hX2_le1 : X2 ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg z2])
  suffices hmain : -(z0 * z1 + z1 * z2 + z0 * z2) + 3 / 5 * (X0 + X1 + X2) ≤ 49 / 25 by
    linarith
  rcases le_total 0 z0 with hz0 | hz0 <;> rcases le_total 0 z1 with hz1 | hz1 <;>
      rcases le_total 0 z2 with hz2 | hz2
  · nlinarith [mul_nonneg hz0 hz1, mul_nonneg hz1 hz2, mul_nonneg hz0 hz2]
  · exact triangle_bloch_bound_pos_pos hX0_nn hz0 hX0_sq hX1_nn hz1 hX1_sq hX2_sq.le
  · have hb := triangle_bloch_bound_pos_pos hX0_nn hz0 hX0_sq hX2_nn hz2 hX2_sq hX1_sq.le
    linarith
  · have hb := triangle_bloch_bound_pos_pos hX1_nn (neg_nonneg.mpr hz1) (by nlinarith)
      hX2_nn (neg_nonneg.mpr hz2) (by nlinarith) (by nlinarith : X0 ^ 2 + (-z0) ^ 2 ≤ 1)
    linarith
  · have hb := triangle_bloch_bound_pos_pos hX1_nn hz1 hX1_sq hX2_nn hz2 hX2_sq hX0_sq.le
    linarith
  · have hb := triangle_bloch_bound_pos_pos hX0_nn (neg_nonneg.mpr hz0) (by nlinarith)
      hX2_nn (neg_nonneg.mpr hz2) (by nlinarith) (by nlinarith : X1 ^ 2 + (-z1) ^ 2 ≤ 1)
    linarith
  · have hb := triangle_bloch_bound_pos_pos hX0_nn (neg_nonneg.mpr hz0) (by nlinarith)
      hX1_nn (neg_nonneg.mpr hz1) (by nlinarith) (by nlinarith : X2 ^ 2 + (-z2) ^ 2 ≤ 1)
    linarith
  · nlinarith [mul_nonneg_of_nonpos_of_nonpos hz0 hz1,
      mul_nonneg_of_nonpos_of_nonpos hz1 hz2, mul_nonneg_of_nonpos_of_nonpos hz0 hz2]

/-- Upper bound for every product state on the 3-qubit triangle instance:
`Tr(H_t ρ) ≤ 169 / 50`. -/
theorem triangle_productState_le {ρ : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ}
    (hρ : IsProductState ρ) :
    expectVal ρ (hamiltonianTFIM' triangleInstance) ≤ 169 / 50 := by
  rcases hρ.exists_factors with ⟨σ, hσ, rfl⟩
  let x : Fin 3 → ℝ := fun i ↦ expectVal (σ i) pauliX
  let y : Fin 3 → ℝ := fun i ↦ expectVal (σ i) pauliY
  let z : Fin 3 → ℝ := fun i ↦ expectVal (σ i) pauliZ
  have hball : ∀ i : Fin 3, x i ^ 2 + y i ^ 2 + z i ^ 2 ≤ 1 :=
    fun i ↦ (exists_blochState_of_isDensityMatrix (hσ i)).2
  have hX : ∀ i : Fin 3, expectVal (productState σ) (projX i) = (1 + x i) / 2 := fun i ↦ by
    rw [expectVal_projX (isDensityMatrix_productState hσ),
      expectVal_productState_pauliXAt hσ i]
  have hZ : ∀ {i j : Fin 3}, i ≠ j →
      expectVal (productState σ) (projZ 1 s(i, j)) = (1 - z i * z j) / 2 := fun {i j} hij ↦ by
    rw [expectVal_projZ (isDensityMatrix_productState hσ), pauliZZ_mk,
      expectVal_productState_pauliZAt_mul hσ hij]
    simp only [z]; ring
  rw [expectVal_hamiltonianTFIM', expectVal_hamiltonianZ, expectVal_hamiltonianX]
  change (∑ e ∈ ({s(0, 1), s(1, 2), s(0, 2)} : Finset (Sym2 (Fin 3))), _) + _ ≤ 169 / 50
  rw [Finset.sum_insert triangle_edges_ne1, Finset.sum_insert triangle_edges_ne2,
    Finset.sum_singleton, Fin.sum_univ_three]
  simp only [triangleInstance, one_mul]
  rw [hZ (by decide), hZ (by decide), hZ (by decide), hX 0, hX 1, hX 2]
  have hb := triangle_bloch_bound
    (show x 0 ^ 2 + z 0 ^ 2 ≤ 1 by nlinarith [hball 0, sq_nonneg (y 0)])
    (show x 1 ^ 2 + z 1 ^ 2 ≤ 1 by nlinarith [hball 1, sq_nonneg (y 1)])
    (show x 2 ^ 2 + z 2 ^ 2 ≤ 1 by nlinarith [hball 2, sq_nonneg (y 2)])
  linarith

/-- Optimal product state achieving `169 / 50` on `triangleInstance` (`main.tex:1002-1028`),
with Bloch vectors `(1, 0, 0)`, `(3/5, 0, 4/5)`, and `(3/5, 0, -4/5)`. -/
noncomputable def triangleOptimalProductState : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ :=
  productState ![blochState 1 0 0, blochState (3 / 5) 0 (4 / 5), blochState (3 / 5) 0 (-(4 / 5))]

/-- `triangleOptimalProductState` is a valid product state. -/
theorem isProductState_triangleOptimalProductState :
    IsProductState triangleOptimalProductState := by
  refine isProductState_productState fun i ↦ ?_
  fin_cases i <;>
    exact (isDensityMatrix_blochState_iff _ _ _).mpr (by norm_num)

/-- `triangleOptimalProductState` achieves energy `169 / 50` on `triangleInstance`. -/
theorem expectVal_triangleOptimalProductState :
    expectVal triangleOptimalProductState (hamiltonianTFIM' triangleInstance) = 169 / 50 := by
  let σ : Fin 3 → Matrix Bool Bool ℂ :=
    ![blochState 1 0 0, blochState (3 / 5) 0 (4 / 5), blochState (3 / 5) 0 (-(4 / 5))]
  have hσ : ∀ i, IsDensityMatrix (σ i) := fun i ↦ by
    fin_cases i <;> exact (isDensityMatrix_blochState_iff _ _ _).mpr (by norm_num)
  rw [expectVal_hamiltonianTFIM', expectVal_hamiltonianZ, expectVal_hamiltonianX]
  change (∑ e ∈ ({s(0, 1), s(1, 2), s(0, 2)} : Finset (Sym2 (Fin 3))), _) + _ = 169 / 50
  rw [Finset.sum_insert triangle_edges_ne1, Finset.sum_insert triangle_edges_ne2,
    Finset.sum_singleton, Fin.sum_univ_three]
  simp only [triangleInstance, one_mul, triangleOptimalProductState]
  have hρ := isDensityMatrix_productState hσ
  rw [expectVal_projZ hρ, expectVal_projZ hρ, expectVal_projZ hρ,
    expectVal_projX hρ, expectVal_projX hρ, expectVal_projX hρ,
    pauliZZ_mk, pauliZZ_mk, pauliZZ_mk,
    expectVal_productState_pauliZAt_mul hσ (by decide),
    expectVal_productState_pauliZAt_mul hσ (by decide),
    expectVal_productState_pauliZAt_mul hσ (by decide),
    expectVal_productState_pauliXAt hσ 0,
    expectVal_productState_pauliXAt hσ 1,
    expectVal_productState_pauliXAt hσ 2]
  simp only [σ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    expectVal_blochState_pauliZ, expectVal_blochState_pauliX]
  norm_num

/-- Explicit pure-state ket `|ρ_{OPT_prod}⟩` from `main.tex:1020-1028`:
`(1/√2)(|0⟩+|1⟩) ⊗ (√0.9|0⟩+√0.1|1⟩) ⊗ (√0.1|0⟩+√0.9|1⟩)`. -/
noncomputable def triangleOptimalKet : EuclideanSpace ℂ (Fin 3 → Bool) :=
  WithLp.toLp 2 fun z ↦
    ((Real.sqrt (1 / 2) *
      (if z 1 then Real.sqrt (1 / 10) else Real.sqrt (9 / 10)) *
      (if z 2 then Real.sqrt (9 / 10) else Real.sqrt (1 / 10)) : ℝ) : ℂ)

/-- `triangleOptimalKet` is a unit vector in `ℂ^8`. -/
theorem norm_triangleOptimalKet : ‖triangleOptimalKet‖ = 1 := by
  have hsq : ‖triangleOptimalKet‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, sum_fin3_bool]
    simp only [triangleOptimalKet, WithLp.ofLp_toLp, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
      ↓reduceIte, Bool.false_eq_true, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 10),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 9 / 10)]
    norm_num
  nlinarith [norm_nonneg triangleOptimalKet]

/-- The density matrix `|ρ_{OPT_prod}⟩⟨ρ_{OPT_prod}|` equals `triangleOptimalProductState`. -/
theorem pureState_triangleOptimalKet_eq :
    pureState triangleOptimalKet = triangleOptimalProductState := by
  have hmul : Real.sqrt (1 / 10) * Real.sqrt (9 / 10) = 3 / 10 := by
    rw [← Real.sqrt_mul (by norm_num)]
    have h9 : (1 / 10 * (9 / 10) : ℝ) = (3 / 10) ^ 2 := by norm_num
    rw [h9, Real.sqrt_sq (by norm_num)]
  have hmul' : Real.sqrt (9 / 10) * Real.sqrt (1 / 10) = 3 / 10 := by
    rw [mul_comm]; exact hmul
  have hsq12 : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  have hsq1 : Real.sqrt (1 / 10) * Real.sqrt (1 / 10) = 1 / 10 := Real.mul_self_sqrt (by norm_num)
  have hsq9 : Real.sqrt (9 / 10) * Real.sqrt (9 / 10) = 9 / 10 := Real.mul_self_sqrt (by norm_num)
  have hq0 : ∀ a b : Bool,
      ((Real.sqrt (1 / 2) * Real.sqrt (1 / 2) : ℝ) : ℂ) = blochState 1 0 0 a b := by
    intro a b; rw [hsq12]; cases a <;> cases b <;> simp [blochState_apply]
  have hq1 : ∀ a b : Bool,
      (((if a then Real.sqrt (1 / 10) else Real.sqrt (9 / 10)) *
        (if b then Real.sqrt (1 / 10) else Real.sqrt (9 / 10)) : ℝ) : ℂ) =
        blochState (3 / 5) 0 (4 / 5) a b := by
    intro a b
    cases a <;> cases b <;>
      simp only [↓reduceIte, Bool.false_eq_true, hsq1, hsq9, hmul, hmul', blochState_apply] <;>
      norm_num
  have hq2 : ∀ a b : Bool,
      (((if a then Real.sqrt (9 / 10) else Real.sqrt (1 / 10)) *
        (if b then Real.sqrt (9 / 10) else Real.sqrt (1 / 10)) : ℝ) : ℂ) =
        blochState (3 / 5) 0 (-(4 / 5)) a b := by
    intro a b
    cases a <;> cases b <;>
      simp only [↓reduceIte, Bool.false_eq_true, hsq1, hsq9, hmul, hmul', blochState_apply] <;>
      norm_num
  ext y z
  rw [pureState_apply, triangleOptimalProductState, productState_apply, Fin.prod_univ_three]
  simp only [triangleOptimalKet, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue, Complex.star_def, Complex.conj_ofReal]
  rw [← hq0 (y 0) (z 0), ← hq1 (y 1) (z 1), ← hq2 (y 2) (z 2)]
  push_cast
  ring

/-- **Section 7, Lemma 12 (`main.tex:938-943`)**: the maximum product-state energy on the 3-qubit
triangle instance equals `OPT_prod = 169 / 50`. -/
theorem triangle_optProd_eq : tfimOptProd triangleInstance = 169 / 50 :=
  tfimOptProd_eq_of_isMax triangleInstance
    (fun _ hρ ↦ triangle_productState_le hρ)
    ⟨triangleOptimalProductState, isProductState_triangleOptimalProductState,
      expectVal_triangleOptimalProductState⟩

/-! ### Section 7, Corollary 1: `169 / 180` Product-State Optimality Gap (`main.tex:1029-1039`) -/

/-- **Section 7, Corollary 1 (`main.tex:1029-1036`)**: on the 3-qubit triangle instance,
`OPT_prod / OPT = (169 / 50) / (18 / 5) = 169 / 180`. -/
theorem triangle_optProd_div_opt :
    tfimOptProd triangleInstance / tfimOpt triangleInstance = 169 / 180 := by
  rw [triangle_optProd_eq, triangle_opt_eq]
  norm_num

/-- **Section 7, Corollary 1 (`main.tex:1037-1039`)**: no algorithm restricted to output product
states can guarantee a worst-case approximation ratio exceeding `169 / 180` for TFIM instances. -/
theorem no_product_state_approx_exceeds_169_180 {γ : ℝ}
    (hγ : ∀ (inst : TFIMInstance (Fin 3)),
      ∃ ρ : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ,
        IsProductState ρ ∧ γ * tfimOpt inst ≤ expectVal ρ (hamiltonianTFIM' inst)) :
    γ ≤ 169 / 180 := by
  obtain ⟨ρ, hρ, hbound⟩ := hγ triangleInstance
  have hle : expectVal ρ (hamiltonianTFIM' triangleInstance) ≤ 169 / 50 :=
    triangle_productState_le hρ
  rw [triangle_opt_eq] at hbound
  linarith

/-- Contrast witness for the ferromagnetic (`J = -1`) sign on the Section 7 triangle: when
`J = -1` (with `w = 1`, `h = 3/5`), the product state with uniform Bloch vector `(3/5, 0, 4/5)`
already achieves energy `39 / 10`, so `OPT_prod ≥ 39 / 10 ≠ 169 / 50` and
`OPT ≥ 39 / 10 ≠ 18 / 5` (confirming that the explicit `J = +1` specification at `main.tex:925`
is the intended instance). -/
theorem triangle_ferro_ne_section6 :
    let inst : TFIMInstance (Fin 3) := {
      edges := {s(0, 1), s(1, 2), s(0, 2)}
      loopless := by decide
      w := fun _ ↦ 1
      w_nonneg := fun _ _ ↦ zero_le_one
      J := fun _ ↦ -1
      J_sign := fun _ _ ↦ Or.inr rfl
      h := fun _ ↦ 3 / 5
      h_nonneg := fun _ ↦ by norm_num
    }
    (39 / 10 : ℝ) ≤ tfimOptProd inst ∧ (39 / 10 : ℝ) ≤ tfimOpt inst ∧
      tfimOptProd inst ≠ 169 / 50 ∧ tfimOpt inst ≠ 18 / 5 := by
  intro inst
  let σ : Fin 3 → Matrix Bool Bool ℂ := fun _ ↦ blochState (3 / 5) 0 (4 / 5)
  have hσ : ∀ i, IsDensityMatrix (σ i) := fun _ ↦
    (isDensityMatrix_blochState_iff _ _ _).mpr (by norm_num)
  have hρ_prod : IsProductState (productState σ) := isProductState_productState hσ
  have hρ_dm : IsDensityMatrix (productState σ) := isDensityMatrix_productState hσ
  have hval : expectVal (productState σ) (hamiltonianTFIM' inst) = 39 / 10 := by
    rw [expectVal_hamiltonianTFIM', expectVal_hamiltonianZ, expectVal_hamiltonianX]
    change (∑ e ∈ ({s(0, 1), s(1, 2), s(0, 2)} : Finset (Sym2 (Fin 3))), _) + _ = 39 / 10
    rw [Finset.sum_insert triangle_edges_ne1, Finset.sum_insert triangle_edges_ne2,
      Finset.sum_singleton, Fin.sum_univ_three]
    simp only [inst, one_mul]
    rw [expectVal_projZ hρ_dm, expectVal_projZ hρ_dm, expectVal_projZ hρ_dm,
      expectVal_projX hρ_dm, expectVal_projX hρ_dm, expectVal_projX hρ_dm,
      pauliZZ_mk, pauliZZ_mk, pauliZZ_mk,
      expectVal_productState_pauliZAt_mul hσ (by decide),
      expectVal_productState_pauliZAt_mul hσ (by decide),
      expectVal_productState_pauliZAt_mul hσ (by decide),
      expectVal_productState_pauliXAt hσ 0,
      expectVal_productState_pauliXAt hσ 1,
      expectVal_productState_pauliXAt hσ 2]
    simp only [σ, expectVal_blochState_pauliZ, expectVal_blochState_pauliX]
    norm_num
  have hle_prod : (39 / 10 : ℝ) ≤ tfimOptProd inst := by
    rw [← hval]; exact expectVal_le_tfimOptProd inst hρ_prod
  have hle_opt : (39 / 10 : ℝ) ≤ tfimOpt inst := by
    rw [← hval]; exact expectVal_le_tfimOpt inst hρ_dm
  exact ⟨hle_prod, hle_opt, by linarith, by linarith⟩

/-! ### Unconditional Joint Non-Vacuity Witness on Intended Domain -/

/-- Unconditional joint non-vacuity witness on the non-degenerate 3-qubit triangle instance:
`triangleInstance` has 3 vertices, 3 edges, strictly positive `OPT = 18/5`, a feasible SOC-SDP
solution with `SDP ≥ OPT > 0`, and a product state certified by Theorem 5 (`interp_opt_approx`)
achieving strictly positive energy `≥ β(q*) · OPT`. -/
theorem nonvacuity_witness_triangle :
    triangleInstance.edges.card = 3 ∧
      0 < tfimOpt triangleInstance ∧
      (∃ sol : SocSdpSolution triangleInstance (EuclideanSpace ℝ (Fin 3)),
        tfimOpt triangleInstance ≤ sdpObj triangleInstance sol) ∧
      (∃ ρ : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ,
        IsProductState ρ ∧
          betaParam qStar * tfimOpt triangleInstance ≤
            expectVal ρ (hamiltonianTFIM' triangleInstance)) := by
  refine ⟨by decide, by rw [triangle_opt_eq]; norm_num, ?_, interp_opt_approx triangleInstance⟩
  obtain ⟨sol, hsol⟩ := exists_optimal_socSdpSolution triangleInstance
  exact ⟨sol, hsol ▸ tfimOpt_le_sdpOpt triangleInstance⟩

end Papers.arxiv_2601_13106
