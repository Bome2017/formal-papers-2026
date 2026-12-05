module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehua Lai, Lek-Heng Lim, Junyu Ren,
   "Pierce-Birkhoff conjecture is false", arXiv:2609.10420, https://arxiv.org/abs/2609.10420.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_10420.Section1
public import Papers.arxiv_2609_10420.Section2
public import Papers.arxiv_2609_10420.Section3
import PaperLib.AlgebraicGeometry.ModuliCurveK3.VeroneseLagrange.MatrixRank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Section 4: The Two Perturbations and Counterexample to the Pierce–Birkhoff Conjecture

This module formalizes Section 4 (`Proposition 6` and `Theorem 7`) of Lai, Lim, and Ren
(`arXiv:2609.10420`):
* The two one-parameter perturbation families `(X_+, Y_+)` and `(X_-, Y_-)` approaching an
  orbit point `(U D Uᵀ, U⁻ᵀ E U⁻¹) ∈ 𝒪` as `ε → 0` while satisfying `X_± Y_± = ε² I₅` and
  `det X_+ > 0 > det X_-`.
* Proposition 6 (`exists_same_sign_witness`): every finite family of polynomials of degree at most
  `2` on `𝕍` fails to separate some pair `z_+, z_- ∈ 𝕍` with `f(z_+) > 0` and `f(z_-) = 0`.
* Theorem 7 (`thirty_dim_lattice_obstruction`, `not_pierceBirkhoffConjecture_thirty`,
  `not_fullPierceBirkhoffConjecture`): the 30-dimensional function `f` is a continuous,
  positively homogeneous of degree two, piecewise quadratic semialgebraic spline that admits no
  finite lattice expression in real polynomials of arbitrary degrees, refuting the
  Pierce–Birkhoff conjecture in dimension `30`.

## Main declarations

* `Papers.arxiv_2609_10420.diagX`, `Papers.arxiv_2609_10420.diagY`: the diagonal perturbation
  matrices `D_X^η` and `D_Y^η`.
* `Papers.arxiv_2609_10420.perturbPoint`: the perturbed points `(X_η, Y_η) ∈ SpaceV`.
* `Papers.arxiv_2609_10420.exists_same_sign_witness`: Proposition 6 of `arXiv:2609.10420`.
* `Papers.arxiv_2609_10420.thirty_dim_lattice_obstruction`: Theorem 7 of `arXiv:2609.10420`.
* `Papers.arxiv_2609_10420.not_pierceBirkhoffConjecture_thirty`: refutation of
  `PierceBirkhoffConjecture 30`.
* `Papers.arxiv_2609_10420.not_fullPierceBirkhoffConjecture`: refutation of
  `FullPierceBirkhoffConjecture`.

## Source correspondence

* Section 4 (`eq:perturbations`–`eq:perturbation-values`, `Proposition 6`, `Theorem 7`) in
  `arXiv.tex`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MvPolynomial Set Topology
open scoped Matrix

namespace Papers.arxiv_2609_10420

/-! ### The two perturbations `(X_+, Y_+)` and `(X_-, Y_-)` -/

/-- The diagonal matrix `D_X^η = diag(1, 1, ε², ε², η ε)`
(`η = true` for `+1`, `false` for `-1`). -/
def diagX (η : Bool) (ε : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal ![1, 1, ε ^ 2, ε ^ 2, (if η then (1 : ℝ) else -1) * ε]

/-- The diagonal matrix `D_Y^η = diag(ε², ε², 1, 1, η ε)`
(`η = true` for `+1`, `false` for `-1`). -/
def diagY (η : Bool) (ε : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal ![ε ^ 2, ε ^ 2, 1, 1, (if η then (1 : ℝ) else -1) * ε]

private theorem mem_selfAdjoint_of_transpose_eq' {M : Matrix (Fin 5) (Fin 5) ℝ} (h : Mᵀ = M) :
    M ∈ selfAdjoint (Matrix (Fin 5) (Fin 5) ℝ) := by
  rw [selfAdjoint.mem_iff]
  ext i j
  exact congr_fun (congr_fun h i) j

/-- The perturbed point `(X_η, Y_η) = (U D_X^η Uᵀ, U⁻ᵀ D_Y^η U⁻¹) ∈ SpaceV`. -/
def perturbPoint (U : Matrix.GeneralLinearGroup (Fin 5) ℝ) (η : Bool) (ε : ℝ) : SpaceV :=
  (⟨U.1 * diagX η ε * U.1ᵀ, by
    apply mem_selfAdjoint_of_transpose_eq'
    simp [diagX, Matrix.mul_assoc]⟩,
   ⟨U.1⁻¹ᵀ * diagY η ε * U.1⁻¹, by
    apply mem_selfAdjoint_of_transpose_eq'
    simp [diagY, Matrix.mul_assoc]⟩)

private lemma tendsto_sq_zero : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝 0) (𝓝 0) := by
  have h0 : (0 : ℝ) ^ 2 = 0 := by ring
  simpa [h0] using (continuous_pow 2).tendsto (0 : ℝ)

private lemma tendsto_ite_neg (η : Bool) :
    Tendsto (fun ε : ℝ ↦ if η = true then ε else -ε) (𝓝 0) (𝓝 0) := by
  cases η
  · simp only [Bool.false_eq_true, ↓reduceIte]
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).neg
  · simp only [↓reduceIte]
    exact tendsto_id

private lemma tendsto_diagX (η : Bool) :
    Tendsto (fun ε : ℝ ↦ diagX η ε) (𝓝 0) (𝓝 matD) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [diagX, matD_def, tendsto_sq_zero, tendsto_ite_neg]

private lemma tendsto_diagY (η : Bool) :
    Tendsto (fun ε : ℝ ↦ diagY η ε) (𝓝 0) (𝓝 matE) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [diagY, matE_def, tendsto_sq_zero, tendsto_ite_neg]

/-- As `ε → 0`, `(X_η, Y_η)` converges to `(U D Uᵀ, U⁻ᵀ E U⁻¹) ∈ 𝒪` for both signs `η`. -/
theorem perturbPoint_tendsto_orbitPoint (U : Matrix.GeneralLinearGroup (Fin 5) ℝ) (η : Bool) :
    Tendsto (fun ε : ℝ ↦ perturbPoint U η ε) (𝓝 0) (𝓝 (orbitPoint U)) := by
  refine Tendsto.prodMk_nhds ?_ ?_
  · rw [tendsto_subtype_rng]
    exact (tendsto_const_nhds.mul (tendsto_diagX η)).mul tendsto_const_nhds
  · rw [tendsto_subtype_rng]
    exact (tendsto_const_nhds.mul (tendsto_diagY η)).mul tendsto_const_nhds

private lemma diagX_mul_diagY (η : Bool) (ε : ℝ) :
    diagX η ε * diagY η ε = ε ^ 2 • (1 : Matrix (Fin 5) (Fin 5) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> cases η <;>
    simp [diagX, diagY, Matrix.mul_apply, Fin.sum_univ_five] <;> ring

private lemma diagY_mul_diagX (η : Bool) (ε : ℝ) :
    diagY η ε * diagX η ε = ε ^ 2 • (1 : Matrix (Fin 5) (Fin 5) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> cases η <;>
    simp [diagX, diagY, Matrix.mul_apply, Fin.sum_univ_five] <;> ring

private lemma gl_mul_inv' (U : Matrix.GeneralLinearGroup (Fin 5) ℝ) :
    U.1 * U.1⁻¹ = 1 := by
  rw [← Matrix.coe_units_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one]

private lemma gl_inv_mul' (U : Matrix.GeneralLinearGroup (Fin 5) ℝ) :
    U.1⁻¹ * U.1 = 1 := by
  rw [← Matrix.coe_units_inv, ← Units.val_mul, inv_mul_cancel, Units.val_one]

private lemma gl_transpose_mul_inv_transpose' (U : Matrix.GeneralLinearGroup (Fin 5) ℝ) :
    U.1ᵀ * U.1⁻¹ᵀ = 1 := by
  rw [← Matrix.transpose_mul, gl_inv_mul', Matrix.transpose_one]

private lemma gl_inv_transpose_mul_transpose' (U : Matrix.GeneralLinearGroup (Fin 5) ℝ) :
    U.1⁻¹ᵀ * U.1ᵀ = 1 := by
  rw [← Matrix.transpose_mul, gl_mul_inv', Matrix.transpose_one]

/-- Equation `(11)` (left): `X_η Y_η = ε² I₅` for both signs `η`. -/
theorem perturbPoint_mul_left (U : Matrix.GeneralLinearGroup (Fin 5) ℝ) (η : Bool) (ε : ℝ) :
    prodMat (perturbPoint U η ε) = ε ^ 2 • (1 : Matrix (Fin 5) (Fin 5) ℝ) := by
  simp only [prodMat_def, perturbPoint]
  calc
    U.1 * diagX η ε * U.1ᵀ * (U.1⁻¹ᵀ * diagY η ε * U.1⁻¹)
      = U.1 * (diagX η ε * ((U.1ᵀ * U.1⁻¹ᵀ) * diagY η ε)) * U.1⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = U.1 * (diagX η ε * diagY η ε) * U.1⁻¹ := by
          rw [gl_transpose_mul_inv_transpose', Matrix.one_mul]
    _ = U.1 * (ε ^ 2 • (1 : Matrix (Fin 5) (Fin 5) ℝ)) * U.1⁻¹ := by
          rw [diagX_mul_diagY]
    _ = ε ^ 2 • (U.1 * U.1⁻¹) := by
          simp
    _ = ε ^ 2 • (1 : Matrix (Fin 5) (Fin 5) ℝ) := by
          rw [gl_mul_inv']

/-- Equation `(11)` (right): `Y_η X_η = ε² I₅` for both signs `η`. -/
theorem perturbPoint_mul_right (U : Matrix.GeneralLinearGroup (Fin 5) ℝ) (η : Bool) (ε : ℝ) :
    ((perturbPoint U η ε).2 : Matrix (Fin 5) (Fin 5) ℝ) *
        ((perturbPoint U η ε).1 : Matrix (Fin 5) (Fin 5) ℝ) =
      ε ^ 2 • (1 : Matrix (Fin 5) (Fin 5) ℝ) := by
  simp only [perturbPoint]
  calc
    U.1⁻¹ᵀ * diagY η ε * U.1⁻¹ * (U.1 * diagX η ε * U.1ᵀ)
      = U.1⁻¹ᵀ * (diagY η ε * ((U.1⁻¹ * U.1) * diagX η ε)) * U.1ᵀ := by
          simp only [Matrix.mul_assoc]
    _ = U.1⁻¹ᵀ * (diagY η ε * diagX η ε) * U.1ᵀ := by
          rw [gl_inv_mul', Matrix.one_mul]
    _ = U.1⁻¹ᵀ * (ε ^ 2 • (1 : Matrix (Fin 5) (Fin 5) ℝ)) * U.1ᵀ := by
          rw [diagY_mul_diagX]
    _ = ε ^ 2 • (U.1⁻¹ᵀ * U.1ᵀ) := by
          simp
    _ = ε ^ 2 • (1 : Matrix (Fin 5) (Fin 5) ℝ) := by
          rw [gl_inv_transpose_mul_transpose']

/-- Equation `(12)`: `det X_η = (det U)² η ε⁵`. -/
theorem det_perturbPoint_fst (U : Matrix.GeneralLinearGroup (Fin 5) ℝ) (η : Bool) (ε : ℝ) :
    ((perturbPoint U η ε).1 : Matrix (Fin 5) (Fin 5) ℝ).det =
      U.1.det ^ 2 * (if η then (1 : ℝ) else -1) * ε ^ 5 := by
  have hdiag : (diagX η ε).det = (if η then (1 : ℝ) else -1) * ε ^ 5 := by
    rw [diagX, Matrix.det_diagonal, Fin.prod_univ_five]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
      Fin.isValue]
    ring
  simp only [perturbPoint, Matrix.det_mul, Matrix.det_transpose, hdiag]
  ring

/-- Every defining quadratic form evaluates to `ε²` at `(X_η, Y_η)`. -/
theorem quadForm_perturbPoint (U : Matrix.GeneralLinearGroup (Fin 5) ℝ) (η : Bool) (ε : ℝ)
    (idx : FormIndex) :
    quadForm idx (perturbPoint U η ε) = ε ^ 2 := by
  simp only [quadForm_def, perturbPoint_mul_left, Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne idx.1.2, smul_eq_mul, mul_one, mul_zero, add_zero]

/-- The minimum form `h(X_η, Y_η)` equals `ε²`. -/
theorem minForm_perturbPoint (U : Matrix.GeneralLinearGroup (Fin 5) ℝ) (η : Bool) (ε : ℝ) :
    minForm (perturbPoint U η ε) = ε ^ 2 := by
  simp only [minForm_def, quadForm_perturbPoint, ciInf_const]

/-- Equation `(13)`: for `ε > 0`, `f(X_+, Y_+) = ε²` and `f(X_-, Y_-) = 0`. -/
theorem counterexampleFn_perturbPoint (U : Matrix.GeneralLinearGroup (Fin 5) ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    counterexampleFn (perturbPoint U true ε) = ε ^ 2 ∧
      counterexampleFn (perturbPoint U false ε) = 0 := by
  have hU_det_ne : U.1.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp U.isUnit).ne_zero
  have hU_sq_pos : 0 < U.1.det ^ 2 := sq_pos_of_ne_zero hU_det_ne
  have hε5_pos : 0 < ε ^ 5 := pow_pos hε 5
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
  refine ⟨?_, ?_⟩
  · have hdet_pos : 0 < ((perturbPoint U true ε).1 : Matrix (Fin 5) (Fin 5) ℝ).det := by
      rw [det_perturbPoint_fst]
      simp only [↓reduceIte, mul_one]
      exact mul_pos hU_sq_pos hε5_pos
    rw [counterexampleFn_def, minForm_perturbPoint, ite_eq_left ⟨hε2_pos, hdet_pos⟩]
  · have hdet_neg : ((perturbPoint U false ε).1 : Matrix (Fin 5) (Fin 5) ℝ).det < 0 := by
      rw [det_perturbPoint_fst]
      simp only [Bool.false_eq_true, ↓reduceIte]
      nlinarith
    rw [counterexampleFn_def, minForm_perturbPoint,
      ite_eq_right (fun h ↦ not_lt.mpr hdet_neg.le h.2)]

/-! ### Denominator-cleared pullback on `5 × 5` matrices -/

private def matVar : Matrix (Fin 5) (Fin 5) (MvPolynomial (Fin 5 × Fin 5) ℝ) :=
  Matrix.of fun i j ↦ MvPolynomial.X (i, j)

private def detPoly5 : MvPolynomial (Fin 5 × Fin 5) ℝ :=
  matVar.det

private lemma eval_detPoly5 (M : (Fin 5 × Fin 5) → ℝ) :
    MvPolynomial.eval M detPoly5 = (Matrix.of fun i j ↦ M (i, j)).det := by
  rw [detPoly5, RingHom.map_det]
  congr 1
  ext i j
  simp [matVar]

private def entryPoly (k : Fin 30) : MvPolynomial (Fin 5 × Fin 5) ℝ :=
  match symPairIndexEquiv.symm k with
  | Sum.inl ij =>
      detPoly5 ^ 2 *
        ((matVar * matD.map MvPolynomial.C * matVarᵀ :
          Matrix (Fin 5) (Fin 5) (MvPolynomial (Fin 5 × Fin 5) ℝ)) ij.1.1 ij.1.2)
  | Sum.inr ij =>
      ((matVar.adjugateᵀ * matE.map MvPolynomial.C * matVar.adjugate :
        Matrix (Fin 5) (Fin 5) (MvPolynomial (Fin 5 × Fin 5) ℝ)) ij.1.1 ij.1.2)

private lemma eval_entryPoly (U : Matrix.GeneralLinearGroup (Fin 5) ℝ) (k : Fin 30) :
    MvPolynomial.eval (fun ij : Fin 5 × Fin 5 ↦ U.1 ij.1 ij.2) (entryPoly k) =
      U.1.det ^ 2 * coordEquivV (orbitPoint U) k := by
  have hmatVar :
      matVar.map (MvPolynomial.eval (fun ij : Fin 5 × Fin 5 ↦ U.1 ij.1 ij.2)) = U.1 := by
    ext i j
    simp [matVar]
  have hdet :
      MvPolynomial.eval (fun ij : Fin 5 × Fin 5 ↦ U.1 ij.1 ij.2) detPoly5 = U.1.det := by
    rw [eval_detPoly5]
    congr 1
  rw [entryPoly, coordEquivV_apply]
  cases symPairIndexEquiv.symm k with
  | inl ij =>
      dsimp only
      rw [map_mul, map_pow, hdet]
      have hmat :
          MvPolynomial.eval (fun ij' : Fin 5 × Fin 5 ↦ U.1 ij'.1 ij'.2)
            ((matVar * matD.map MvPolynomial.C * matVarᵀ :
              Matrix (Fin 5) (Fin 5) (MvPolynomial (Fin 5 × Fin 5) ℝ)) ij.1.1 ij.1.2) =
          (U.1 * matD * U.1ᵀ) ij.1.1 ij.1.2 := by
        have h1 :
            (matVar * matD.map MvPolynomial.C * matVarᵀ).map
              (MvPolynomial.eval (fun ij' : Fin 5 × Fin 5 ↦ U.1 ij'.1 ij'.2)) =
            U.1 * matD * U.1ᵀ := by
          rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hmatVar]
          have hD : (matD.map MvPolynomial.C).map
              (MvPolynomial.eval (fun ij' : Fin 5 × Fin 5 ↦ U.1 ij'.1 ij'.2)) = matD := by
            ext a b
            simp
          rw [hD]
        exact congr_fun (congr_fun h1 ij.1.1) ij.1.2
      rw [hmat]
      rfl
  | inr ij =>
      dsimp only
      have hadj_map :
          matVar.adjugate.map (MvPolynomial.eval (fun ij' : Fin 5 × Fin 5 ↦ U.1 ij'.1 ij'.2)) =
            U.1.adjugate := by
        rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply, hmatVar]
      have hadj_eq : U.1.adjugate = U.1.det • U.1⁻¹ := by
        have hmul : U.1 * U.1.adjugate = U.1.det • (1 : Matrix (Fin 5) (Fin 5) ℝ) :=
          Matrix.mul_adjugate U.1
        calc U.1.adjugate = (U.1⁻¹ * U.1) * U.1.adjugate := by rw [gl_inv_mul', Matrix.one_mul]
          _ = U.1⁻¹ * (U.1 * U.1.adjugate) := by rw [Matrix.mul_assoc]
          _ = U.1⁻¹ * (U.1.det • (1 : Matrix (Fin 5) (Fin 5) ℝ)) := by rw [hmul]
          _ = U.1.det • U.1⁻¹ := by simp
      have hmat :
          MvPolynomial.eval (fun ij' : Fin 5 × Fin 5 ↦ U.1 ij'.1 ij'.2)
            ((matVar.adjugateᵀ * matE.map MvPolynomial.C * matVar.adjugate :
              Matrix (Fin 5) (Fin 5) (MvPolynomial (Fin 5 × Fin 5) ℝ)) ij.1.1 ij.1.2) =
          (U.1.det ^ 2 • (U.1⁻¹ᵀ * matE * U.1⁻¹)) ij.1.1 ij.1.2 := by
        have h1 :
            (matVar.adjugateᵀ * matE.map MvPolynomial.C * matVar.adjugate).map
              (MvPolynomial.eval (fun ij' : Fin 5 × Fin 5 ↦ U.1 ij'.1 ij'.2)) =
            U.1.det ^ 2 • (U.1⁻¹ᵀ * matE * U.1⁻¹) := by
          rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hadj_map]
          have hE : (matE.map MvPolynomial.C).map
              (MvPolynomial.eval (fun ij' : Fin 5 × Fin 5 ↦ U.1 ij'.1 ij'.2)) = matE := by
            ext a b
            simp
          rw [hE, hadj_eq, Matrix.transpose_smul]
          ext a b
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
          ring
        exact congr_fun (congr_fun h1 ij.1.1) ij.1.2
      rw [hmat]
      simp [orbitPoint_def, Matrix.smul_apply, smul_eq_mul]

private def clearedPoly (p : MvPolynomial (Fin 30) ℝ) : MvPolynomial (Fin 5 × Fin 5) ℝ :=
  ∑ m ∈ p.support,
    MvPolynomial.C (p.coeff m) *
      detPoly5 ^ (4 - 2 * ∑ k ∈ m.support, m k) *
      ∏ k ∈ m.support, entryPoly k ^ m k

private lemma eval_clearedPoly {p : MvPolynomial (Fin 30) ℝ} (hp : p.totalDegree ≤ 2)
    (U : Matrix.GeneralLinearGroup (Fin 5) ℝ) :
    MvPolynomial.eval (fun ij : Fin 5 × Fin 5 ↦ U.1 ij.1 ij.2) (clearedPoly p) =
      U.1.det ^ 4 * MvPolynomial.eval (coordEquivV (orbitPoint U)) p := by
  have hdet :
      MvPolynomial.eval (fun ij : Fin 5 × Fin 5 ↦ U.1 ij.1 ij.2) detPoly5 = U.1.det := by
    rw [eval_detPoly5]
    congr 1
  rw [clearedPoly, map_sum, MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hdeg_m : ∑ k ∈ m.support, m k ≤ 2 :=
    (Finset.le_sup (f := fun m' : Fin 30 →₀ ℕ ↦ ∑ k ∈ m'.support, m' k) hm).trans hp
  have h4 : (4 - 2 * ∑ k ∈ m.support, m k) + 2 * ∑ k ∈ m.support, m k = 4 := by omega
  simp only [map_mul, map_pow, map_prod, MvPolynomial.eval_C, hdet, eval_entryPoly, mul_pow,
    Finset.prod_mul_distrib]
  have hprod_det :
      (∏ k ∈ m.support, (U.1.det ^ 2) ^ m k) = U.1.det ^ (2 * ∑ k ∈ m.support, m k) := by
    simp only [← pow_mul, Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
  have hprod_orb :
      (∏ k ∈ m.support, coordEquivV (orbitPoint U) k ^ m k) =
        ∏ i : Fin 30, coordEquivV (orbitPoint U) i ^ m i :=
    Finset.prod_subset (Finset.subset_univ m.support) fun k _ hk ↦ by
      simp [Finsupp.notMem_support_iff.mp hk]
  rw [hprod_det, hprod_orb]
  calc
    p.coeff m * U.1.det ^ (4 - 2 * ∑ k ∈ m.support, m k) *
        (U.1.det ^ (2 * ∑ k ∈ m.support, m k) *
          ∏ i : Fin 30, coordEquivV (orbitPoint U) i ^ m i)
      = (U.1.det ^ (4 - 2 * ∑ k ∈ m.support, m k) * U.1.det ^ (2 * ∑ k ∈ m.support, m k)) *
          (p.coeff m * ∏ i : Fin 30, coordEquivV (orbitPoint U) i ^ m i) := by ring
    _ = U.1.det ^ 4 * (p.coeff m * ∏ i : Fin 30, coordEquivV (orbitPoint U) i ^ m i) := by
          rw [← pow_add, h4]

private lemma detPoly5_ne_zero : detPoly5 ≠ 0 := by
  intro h0
  have heval :
      MvPolynomial.eval (fun ij : Fin 5 × Fin 5 ↦ (1 : Matrix (Fin 5) (Fin 5) ℝ) ij.1 ij.2)
        detPoly5 = 0 := by
    rw [h0, map_zero]
  rw [eval_detPoly5] at heval
  have hone : (Matrix.of fun i j : Fin 5 ↦ (1 : Matrix (Fin 5) (Fin 5) ℝ) i j) = 1 := by
    ext i j
    rfl
  rw [hone, Matrix.det_one] at heval
  exact one_ne_zero heval

private lemma continuous_mvEval {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    Continuous (fun x : Fin n → ℝ ↦ MvPolynomial.eval x p) := by
  simp only [MvPolynomial.eval_eq']
  fun_prop

/-! ### Proposition 6 and Theorem 7 -/

/-- **Proposition 6 (`arXiv:2609.10420`)**:
For every finite family `S` of real polynomials of total degree at most `2`, there exist two points
`z_+, z_- ∈ SpaceV` having identical signs for all `p ∈ S`, while `f(z_+) > 0` and `f(z_-) = 0`. -/
theorem exists_same_sign_witness (S : Finset (MvPolynomial (Fin 30) ℝ))
    (hdeg : ∀ p ∈ S, p.totalDegree ≤ 2) :
    ∃ zPos zNeg : SpaceV,
      (∀ p ∈ S,
        SignType.sign (MvPolynomial.eval (coordEquivV zPos) p) =
          SignType.sign (MvPolynomial.eval (coordEquivV zNeg) p)) ∧
      0 < counterexampleFn zPos ∧
      counterexampleFn zNeg = 0 := by
  classical
  let S_nonvanish := S.filter fun p ↦ ¬ ∀ z ∈ boundaryOrbit, MvPolynomial.eval (coordEquivV z) p = 0
  have hcleared_ne : ∀ p ∈ S_nonvanish, clearedPoly p ≠ 0 := by
    intro p hp
    have hp_mem : p ∈ S := (Finset.mem_filter.mp hp).1
    have hp_nv : ¬ ∀ z ∈ boundaryOrbit, MvPolynomial.eval (coordEquivV z) p = 0 :=
      (Finset.mem_filter.mp hp).2
    push Not at hp_nv
    obtain ⟨z₀, ⟨U₀, rfl⟩, hz₀_ne⟩ := hp_nv
    intro h0
    have heval :
        MvPolynomial.eval (fun ij : Fin 5 × Fin 5 ↦ U₀.1 ij.1 ij.2) (clearedPoly p) = 0 := by
      rw [h0, map_zero]
    rw [eval_clearedPoly (hdeg p hp_mem) U₀] at heval
    have hU₀_det_ne : U₀.1.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp U₀.isUnit).ne_zero
    exact mul_ne_zero (pow_ne_zero 4 hU₀_det_ne) hz₀_ne heval
  let bigPoly : MvPolynomial (Fin 5 × Fin 5) ℝ :=
    detPoly5 * ∏ p ∈ S_nonvanish, clearedPoly p
  have hbig_ne : bigPoly ≠ 0 := by
    refine mul_ne_zero detPoly5_ne_zero ?_
    rw [Finset.prod_ne_zero_iff]
    exact hcleared_ne
  obtain ⟨M, hM_ne⟩ := AlgebraicGeometry.exists_eval_ne_zero_of_mvPoly_ne_zero hbig_ne
  let M_mat : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j ↦ M (i, j)
  have hM_prod_ne :
      M_mat.det * ∏ p ∈ S_nonvanish, MvPolynomial.eval M (clearedPoly p) ≠ 0 := by
    simpa [bigPoly, map_mul, map_prod, eval_detPoly5, M_mat] using hM_ne
  have hdet_ne : M_mat.det ≠ 0 := left_ne_zero_of_mul hM_prod_ne
  have hprod_ne : ∏ p ∈ S_nonvanish, MvPolynomial.eval M (clearedPoly p) ≠ 0 :=
    right_ne_zero_of_mul hM_prod_ne
  let U : Matrix.GeneralLinearGroup (Fin 5) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero M_mat hdet_ne
  have horbit_ne : ∀ p ∈ S_nonvanish, MvPolynomial.eval (coordEquivV (orbitPoint U)) p ≠ 0 := by
    intro p hp
    have hp_mem : p ∈ S := (Finset.mem_filter.mp hp).1
    have hcp_ne : MvPolynomial.eval M (clearedPoly p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mp hprod_ne p hp
    have heval := eval_clearedPoly (hdeg p hp_mem) U
    have hM_eq : (fun ij : Fin 5 × Fin 5 ↦ U.1 ij.1 ij.2) = M := by
      ext ⟨i, j⟩
      rfl
    rw [hM_eq] at heval
    intro horb0
    rw [horb0, mul_zero] at heval
    exact hcp_ne heval
  have hev_sign : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ p ∈ S_nonvanish,
      SignType.sign (MvPolynomial.eval (coordEquivV (perturbPoint U true ε)) p) =
        SignType.sign (MvPolynomial.eval (coordEquivV (orbitPoint U)) p) ∧
      SignType.sign (MvPolynomial.eval (coordEquivV (perturbPoint U false ε)) p) =
        SignType.sign (MvPolynomial.eval (coordEquivV (orbitPoint U)) p) := by
    rw [eventually_all_finset]
    intro p hp
    set c := MvPolynomial.eval (coordEquivV (orbitPoint U)) p
    have hc_ne : c ≠ 0 := horbit_ne p hp
    have hcont_eval := continuous_mvEval p
    have ht_pos : Tendsto
        (fun ε : ℝ ↦ MvPolynomial.eval (coordEquivV (perturbPoint U true ε)) p) (𝓝 0) (𝓝 c) :=
      (hcont_eval.continuousAt.tendsto.comp
        ((coordEquivV.toContinuousLinearEquiv.continuous.continuousAt.tendsto).comp
          (perturbPoint_tendsto_orbitPoint U true)))
    have ht_neg : Tendsto
        (fun ε : ℝ ↦ MvPolynomial.eval (coordEquivV (perturbPoint U false ε)) p) (𝓝 0) (𝓝 c) :=
      (hcont_eval.continuousAt.tendsto.comp
        ((coordEquivV.toContinuousLinearEquiv.continuous.continuousAt.tendsto).comp
          (perturbPoint_tendsto_orbitPoint U false)))
    rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
    · have hp_neg : ∀ᶠ ε in 𝓝 (0 : ℝ),
          MvPolynomial.eval (coordEquivV (perturbPoint U true ε)) p < 0 :=
        ht_pos.eventually (Iio_mem_nhds hc_neg)
      have hn_neg : ∀ᶠ ε in 𝓝 (0 : ℝ),
          MvPolynomial.eval (coordEquivV (perturbPoint U false ε)) p < 0 :=
        ht_neg.eventually (Iio_mem_nhds hc_neg)
      filter_upwards [hp_neg, hn_neg] with ε h1 h2
      rw [sign_eq_neg_one_iff.mpr h1, sign_eq_neg_one_iff.mpr h2, sign_eq_neg_one_iff.mpr hc_neg]
      exact ⟨rfl, rfl⟩
    · have hp_pos : ∀ᶠ ε in 𝓝 (0 : ℝ),
          0 < MvPolynomial.eval (coordEquivV (perturbPoint U true ε)) p :=
        ht_pos.eventually (Ioi_mem_nhds hc_pos)
      have hn_pos : ∀ᶠ ε in 𝓝 (0 : ℝ),
          0 < MvPolynomial.eval (coordEquivV (perturbPoint U false ε)) p :=
        ht_neg.eventually (Ioi_mem_nhds hc_pos)
      filter_upwards [hp_pos, hn_pos] with ε h1 h2
      rw [sign_eq_one_iff.mpr h1, sign_eq_one_iff.mpr h2, sign_eq_one_iff.mpr hc_pos]
      exact ⟨rfl, rfl⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hev_sign
  set ε : ℝ := δ / 2
  have hε_pos : 0 < ε := half_pos hδ_pos
  have hε_ball : ε ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hε_pos]
    exact half_lt_self hδ_pos
  have hε_nv := hδ hε_ball
  refine ⟨perturbPoint U true ε, perturbPoint U false ε, ?_, ?_, ?_⟩
  · intro p hp
    by_cases hvan : ∀ z ∈ boundaryOrbit, MvPolynomial.eval (coordEquivV z) p = 0
    · obtain ⟨L, hL⟩ := (quadratic_orbit_lemma (hdeg p hp)).mp hvan
      rw [hL (perturbPoint U true ε), hL (perturbPoint U false ε),
        perturbPoint_mul_left, perturbPoint_mul_left]
    · have hp_nv : p ∈ S_nonvanish := Finset.mem_filter.mpr ⟨hp, hvan⟩
      exact (hε_nv p hp_nv).1.trans (hε_nv p hp_nv).2.symm
  · rw [(counterexampleFn_perturbPoint U hε_pos).1]
    exact sq_pos_of_pos hε_pos
  · exact (counterexampleFn_perturbPoint U hε_pos).2

/-- **Theorem 7 (`arXiv:2609.10420`, The 30-dimensional lattice obstruction)**:
The coordinate realization `counterexampleCoordFn : (Fin 30 → ℝ) → ℝ` of `f(X, Y)` is
continuous, positively homogeneous of degree `2`, and a piecewise quadratic semialgebraic spline,
yet it admits no finite lattice expression in real polynomials of arbitrary degrees. -/
theorem thirty_dim_lattice_obstruction :
    Continuous counterexampleCoordFn ∧
      (∀ {t : ℝ}, 0 < t → ∀ x : Fin 30 → ℝ,
        counterexampleCoordFn (t • x) = t ^ 2 * counterexampleCoordFn x) ∧
      IsPiecewiseQuadraticSpline counterexampleCoordFn ∧
      ¬ IsPolyLatticeCombination counterexampleCoordFn := by
  refine ⟨continuous_counterexampleCoordFn, counterexampleCoordFn_smul,
    isPiecewiseQuadraticSpline_counterexampleCoordFn, ?_⟩
  intro hlat
  obtain ⟨S, hdeg, hdet⟩ :=
    exists_quadratic_family_sign_determined counterexampleCoordFn_smul hlat
  obtain ⟨zPos, zNeg, hsigns, hpos, hneg⟩ := exists_same_sign_witness S hdeg
  have hsign_eq :
      SignType.sign (counterexampleCoordFn (coordEquivV zPos)) =
        SignType.sign (counterexampleCoordFn (coordEquivV zNeg)) :=
    hdet (coordEquivV zPos) (coordEquivV zNeg) fun p hp ↦ by
      simpa only [LinearEquiv.symm_apply_apply] using hsigns p hp
  rw [counterexampleCoordFn_coordEquivV, counterexampleCoordFn_coordEquivV,
    sign_eq_one_iff.mpr hpos, sign_eq_zero_iff.mpr hneg] at hsign_eq
  exact absurd hsign_eq (by decide)

/-- The Pierce–Birkhoff conjecture (`Conjecture 1` of `arXiv:2609.10420`) is false in
dimension `30`. -/
theorem not_pierceBirkhoffConjecture_thirty : ¬ PierceBirkhoffConjecture 30 := by
  intro hpb
  exact thirty_dim_lattice_obstruction.2.2.2
    (hpb counterexampleCoordFn
      thirty_dim_lattice_obstruction.2.2.1.isSemialgebraicSpline)

/-- The full Pierce–Birkhoff conjecture across all finite dimensions is false. -/
theorem not_fullPierceBirkhoffConjecture : ¬ FullPierceBirkhoffConjecture := by
  intro hfull
  exact not_pierceBirkhoffConjecture_thirty (hfull 30)

end Papers.arxiv_2609_10420
