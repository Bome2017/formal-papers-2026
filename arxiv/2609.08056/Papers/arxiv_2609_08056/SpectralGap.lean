module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniruddha Biswas, Jihun Hwang, Hemanta K.
   Maji, Ilya D. Shkredov, Xiuyu Ye, "Energy Estimation of the Hamming Slice and its
   Applications", arXiv:2609.08056 (v1), https://arxiv.org/abs/2609.08056. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08056.Defs
public import PaperLib.LinearAlgebra.Matrix.FrobeniusWielandt
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.Analysis.Polynomial.Order
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-!
# Dominant Eigenvalue Cancellation and Far-Region Spectral Gap

Formalizes Subsections 6.1--6.4 of `arXiv:2609.08056v1` (`energy.tex`): analytic dominant
eigenvalue `\Lambda(u)` of `B(u)` near `(1, 1, 1, 1)`, Rouché separation, fourth-order
cancellation `\Lambda(u) - \Lambda_0(u) = (\prod_j (1 - u_j)) H(u)`, Claim 6.4
(`central_behavior`), and Claim 6.5 (`small_faraway`) via `Matrix.IsIrreducible`
Frobenius--Wielandt rigidity.

## Source correspondence
* `energy.tex` (lines 48--114, 136--383).

## Formalization notes
None.
-/

public section
namespace Papers.arxiv_2609_08056
open Filter Metric
open scoped Matrix NNReal ENNReal Polynomial Topology

/-! ### 1. Four-torus cube, close/far partition, and squared Euclidean norm -/

/-- The fundamental four-torus cube `[-\pi, \pi]^4 \subset \mathbb{R}^4`. -/
def torusCube : Set (Fin 4 → ℝ) := {θ | ∀ j : Fin 4, θ j ∈ Set.Icc (-Real.pi) Real.pi}
theorem torusCube_def :
    torusCube = {θ | ∀ j : Fin 4, θ j ∈ Set.Icc (-Real.pi) Real.pi} := by rfl
@[simp] theorem mem_torusCube_iff {θ : Fin 4 → ℝ} :
    θ ∈ torusCube ↔ ∀ j : Fin 4, θ j ∈ Set.Icc (-Real.pi) Real.pi := Iff.rfl
/-- The central region `\Theta_{\mathrm{close}}(\tau)` where `|\theta_j| \le \tau` for all `j`. -/
def closeRegion (τ : ℝ) : Set (Fin 4 → ℝ) := {θ | θ ∈ torusCube ∧ ∀ j : Fin 4, |θ j| ≤ τ}
theorem closeRegion_def (τ : ℝ) :
    closeRegion τ = {θ | θ ∈ torusCube ∧ ∀ j : Fin 4, |θ j| ≤ τ} := by rfl
@[simp] theorem mem_closeRegion_iff {τ : ℝ} {θ : Fin 4 → ℝ} :
    θ ∈ closeRegion τ ↔ θ ∈ torusCube ∧ ∀ j : Fin 4, |θ j| ≤ τ := Iff.rfl
/-- Inclusion `\Theta_{\mathrm{close}}(\tau) \subseteq [-\pi, \pi]^4`. -/
theorem closeRegion_subset_torusCube (τ : ℝ) : closeRegion τ ⊆ torusCube := fun _ hθ ↦ hθ.1
/-- Complementary region `\Theta_{\mathrm{far}}(\tau) = [-\pi,\pi]^4 \setminus \Theta_{close}`. -/
def farRegion (τ : ℝ) : Set (Fin 4 → ℝ) := torusCube \ closeRegion τ
theorem farRegion_def (τ : ℝ) : farRegion τ = torusCube \ closeRegion τ := by rfl
@[simp] theorem mem_farRegion_iff {τ : ℝ} {θ : Fin 4 → ℝ} :
    θ ∈ farRegion τ ↔ θ ∈ torusCube ∧ θ ∉ closeRegion τ := Iff.rfl
/-- Coordinate characterization of `\Theta_{\mathrm{far}}(\tau)`. -/
theorem mem_farRegion_iff_exists {τ : ℝ} {θ : Fin 4 → ℝ} :
    θ ∈ farRegion τ ↔ θ ∈ torusCube ∧ ∃ j : Fin 4, τ < |θ j| := by
  rw [mem_farRegion_iff, mem_closeRegion_iff, not_and, not_forall]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩, fun ⟨h1, j, hj⟩ ↦ ⟨h1, fun _ ↦ ⟨j, not_le.mpr hj⟩⟩⟩
  obtain ⟨j, hj⟩ := h2 h1; exact ⟨j, not_le.mp hj⟩
/-- Inclusion `\Theta_{\mathrm{far}}(\tau) \subseteq [-\pi, \pi]^4`. -/
theorem farRegion_subset_torusCube (τ : ℝ) : farRegion τ ⊆ torusCube := Set.sdiff_subset
/-- Disjointness of `\Theta_{\mathrm{close}}(\tau)` and `\Theta_{\mathrm{far}}(\tau)`. -/
theorem disjoint_closeRegion_farRegion (τ : ℝ) : Disjoint (closeRegion τ) (farRegion τ) :=
  disjoint_sdiff_self_right
/-- Partition `\Theta_{\mathrm{close}}(\tau) \cup \Theta_{\mathrm{far}}(\tau) = [-\pi, \pi]^4`. -/
theorem closeRegion_union_farRegion (τ : ℝ) : closeRegion τ ∪ farRegion τ = torusCube :=
  Set.union_sdiff_cancel (closeRegion_subset_torusCube τ)
/-- Squared Euclidean norm `\|\theta\|_2^2 = \sum_{j=0}^3 \theta_j^2` on `\mathbb{R}^4`. -/
def thetaNormSq (θ : Fin 4 → ℝ) : ℝ := ∑ j : Fin 4, (θ j) ^ 2
theorem thetaNormSq_def : thetaNormSq = fun θ ↦ ∑ j : Fin 4, (θ j) ^ 2 := by rfl
@[simp] theorem thetaNormSq_apply (θ : Fin 4 → ℝ) :
    thetaNormSq θ = ∑ j : Fin 4, (θ j) ^ 2 := by rfl
/-- Nonnegativity `0 \le \|\theta\|_2^2` for all `\theta \in \mathbb{R}^4`. -/
theorem thetaNormSq_nonneg (θ : Fin 4 → ℝ) : 0 ≤ thetaNormSq θ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-! ### 2. Explicit `4 × 4` form, baseline charpoly, and row-sum identity -/

private def explicitEntry {R : Type*} [CommSemiring R] (u : Fin 4 → R) : Fin 4 → Fin 4 → R
  | 0, 0 => (u 0 + u 1) * (u 2 + u 3) + 1 | 0, 1 => u 2 * u 3
  | 0, 2 => u 0 * u 1 | 0, 3 => (u 0 * u 1) * (u 2 * u 3)
  | 1, 0 => u 0 + u 1 | 1, 1 => (u 0 + u 1) * (u 2 * u 3) + (u 2 + u 3)
  | 1, 2 => 0 | 1, 3 => (u 0 * u 1) * (u 2 + u 3)
  | 2, 0 => u 2 + u 3 | 2, 1 => 0
  | 2, 2 => (u 0 * u 1) * (u 2 + u 3) + (u 0 + u 1) | 2, 3 => (u 0 + u 1) * (u 2 * u 3)
  | 3, 0 => 1 | 3, 1 => u 2 * u 3
  | 3, 2 => u 0 * u 1 | 3, 3 => (u 0 * u 1) * (u 2 * u 3) + (u 0 + u 1) * (u 2 + u 3)
private lemma collisionMatrixFin4_eq_of {R : Type*} [CommSemiring R] (u : Fin 4 → R) :
    collisionMatrixFin4 u = Matrix.of (explicitEntry u) := by
  ext i j; rw [collisionMatrixFin4_apply, collisionGenMatrix_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two]; simp only [Fintype.sum_prod_type, Fin.sum_univ_two, isCarryStep_iff,
      fin2ProdEquivFin4_symm_apply]; fin_cases i <;> fin_cases j <;> simp [explicitEntry] <;> ring
private def oneEntry {R : Type*} [CommSemiring R] : Fin 4 → Fin 4 → R
  | 0, 0 => 5 | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 1 | 1, 0 => 2 | 1, 1 => 4 | 1, 2 => 0 | 1, 3 => 2
  | 2, 0 => 2 | 2, 1 => 0 | 2, 2 => 4 | 2, 3 => 2 | 3, 0 => 1 | 3, 1 => 1 | 3, 2 => 1 | 3, 3 => 5
private lemma collisionMatrixFin4_one_eq_of {R : Type*} [CommSemiring R] :
    collisionMatrixFin4 (fun _ : Fin 4 ↦ (1 : R)) = Matrix.of oneEntry := by
  rw [collisionMatrixFin4_eq_of]; ext i j
  fin_cases i <;> fin_cases j <;> simp [explicitEntry, oneEntry] <;> norm_num
/-- Characteristic polynomial `(X - 8)(X - 4)^2(X - 2)` of `B(1, 1, 1, 1)` over `\mathbb{C}`. -/
theorem charpoly_collisionMatrixFin4_one :
    (collisionMatrixFin4 (fun _ : Fin 4 ↦ (1 : ℂ))).charpoly =
      (Polynomial.X - 8) * (Polynomial.X - 4) ^ 2 * (Polynomial.X - 2) := by
  apply Polynomial.funext; intro z; rw [Matrix.eval_charpoly, collisionMatrixFin4_one_eq_of,
    Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.succAbove, Fin.castSucc_zero, Fin.val_zero, pow_zero, one_mul, Fin.val_one,
    pow_one, neg_one_mul, Fin.val_two, Fin.isValue, Matrix.submatrix_apply, Matrix.det_fin_three,
    Matrix.sub_apply, Matrix.of_apply, oneEntry, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_ofNat]; norm_num; ring
/-- Auxiliary characteristic polynomial evaluation `P(u; z) = \det(z I - B(u))`. -/
noncomputable def auxCharPoly (u : Fin 4 → ℂ) (z : ℂ) : ℂ :=
  ((collisionMatrixFin4 u).charpoly).eval z
theorem auxCharPoly_def (u : Fin 4 → ℂ) (z : ℂ) :
    auxCharPoly u z = ((collisionMatrixFin4 u).charpoly).eval z := by rfl
@[simp] theorem auxCharPoly_apply (u : Fin 4 → ℂ) (z : ℂ) :
    auxCharPoly u z = ((collisionMatrixFin4 u).charpoly).eval z := by rfl
/-- Determinant representation `P(u; z) = \det(\mathrm{diag}(z, z, z, z) - B(u))`. -/
theorem auxCharPoly_eq_det (u : Fin 4 → ℂ) (z : ℂ) :
    auxCharPoly u z = (Matrix.diagonal (fun _ : Fin 4 ↦ z) - collisionMatrixFin4 u).det :=
  Matrix.eval_charpoly (collisionMatrixFin4 u) z
/-- Nonvanishing simple-root derivative `(\partial_z P)(\mathbf{1}, 8) = 96`. -/
theorem deriv_auxCharPoly_one_eight : deriv (auxCharPoly (fun _ : Fin 4 ↦ 1)) 8 = 96 := by
  rw [show auxCharPoly (fun _ : Fin 4 ↦ 1) =
    fun z ↦ ((collisionMatrixFin4 (fun _ : Fin 4 ↦ (1 : ℂ))).charpoly).eval z from rfl,
    ((collisionMatrixFin4 (fun _ : Fin 4 ↦ (1 : ℂ))).charpoly.hasDerivAt 8).deriv,
    charpoly_collisionMatrixFin4_one]; simp; norm_num
/-- At `(u, z) = (\mathbf{1}, 8)`, `(\partial_z P)(\mathbf{1}, 8) \ne 0`. -/
theorem deriv_auxCharPoly_one_eight_ne_zero : deriv (auxCharPoly (fun _ : Fin 4 ↦ 1)) 8 ≠ 0 := by
  rw [deriv_auxCharPoly_one_eight]; norm_num
/-- Row-sum identity `B(u)\mathbf{1} = \Lambda_0(u)\mathbf{1} + \frac{1}{2}(\prod(1-u_j))v`. -/
theorem collisionMatrixFin4_mulVec_one (u : Fin 4 → ℂ) :
    collisionMatrixFin4 u *ᵥ (fun _ : Fin 4 ↦ (1 : ℂ)) =
      baselineEval u • (fun _ : Fin 4 ↦ (1 : ℂ)) +
        ((2 : ℂ)⁻¹ * ∏ j : Fin 4, (1 - u j)) • ![(1 : ℂ), -1, -1, 1] := by
  ext i; rw [collisionMatrixFin4_eq_of, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Pi.add_apply, Pi.smul_apply, Pi.smul_apply, baselineEval_apply, Fin.prod_univ_four,
    Fin.prod_univ_four]; fin_cases i <;> simp [explicitEntry, smul_eq_mul] <;> ring
/-- On every coordinate hyperplane `u_j = 1`, `B(u) \mathbf{1} = \Lambda_0(u) \mathbf{1}`. -/
theorem collisionMatrixFin4_mulVec_one_of_exists_eq_one {u : Fin 4 → ℂ}
    (hu : ∃ j : Fin 4, u j = 1) :
    collisionMatrixFin4 u *ᵥ (fun _ : Fin 4 ↦ (1 : ℂ)) =
      baselineEval u • (fun _ : Fin 4 ↦ (1 : ℂ)) := by
  rcases hu with ⟨j, hj⟩; rw [collisionMatrixFin4_mulVec_one,
    Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), mul_zero, zero_smul, add_zero]

/-! ### 3. Dominant analytic eigenvalue, Rouché separation, and fourth-order cancellation -/

private lemma analyticAt_collisionMatrixFin4_entry (i j : Fin 4) (u₀ : Fin 4 → ℂ) :
    AnalyticAt ℂ (fun u : Fin 4 → ℂ ↦ collisionMatrixFin4 u i j) u₀ := by
  have a := fun k : Fin 4 ↦
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ ℂ) k).analyticAt u₀
  rw [show (fun u ↦ collisionMatrixFin4 u i j) = _ from funext fun u ↦
    (collisionMatrixFin4_apply u i j).trans (collisionGenMatrix_apply u _ _)]
  refine Finset.univ.analyticAt_fun_sum fun t _ ↦ ?_
  by_cases hc : IsCarryStep t.1 t.2.1 (fin2ProdEquivFin4.symm i).1 t.2.2.2.2
      (fin2ProdEquivFin4.symm j).1 ∧ IsCarryStep t.2.2.1 t.2.2.2.1
      (fin2ProdEquivFin4.symm i).2 t.2.2.2.2 (fin2ProdEquivFin4.symm j).2
  · simp only [hc, and_self, ↓reduceIte]
    exact ((((a 0).pow _).mul ((a 1).pow _)).mul ((a 2).pow _)).mul ((a 3).pow _)
  · simp only [hc, ↓reduceIte]; exact analyticAt_const
private lemma analyticAt_baselineEval (u₀ : Fin 4 → ℂ) : AnalyticAt ℂ baselineEval u₀ := by
  rw [baselineEval_def]; exact analyticAt_const.mul (Finset.univ.analyticAt_fun_prod fun j _ ↦
    analyticAt_const.add ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) j).analyticAt u₀))
private lemma analyticAt_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E → Matrix (Fin 4) (Fin 4) ℂ} {x₀ : E}
    (hF : ∀ i j : Fin 4, AnalyticAt ℂ (fun x ↦ F x i j) x₀) :
    AnalyticAt ℂ (fun x ↦ (F x).det) x₀ := by
  rw [show (fun x ↦ (F x).det) = fun x ↦ ∑ σ : Equiv.Perm (Fin 4),
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin 4, F x (σ i) i from
    funext fun x ↦ by simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]]
  exact Finset.univ.analyticAt_fun_sum fun σ _ ↦
    analyticAt_const.mul (Finset.univ.analyticAt_fun_prod fun i _ ↦ hF (σ i) i)
private lemma analyticAt_auxCharPoly_uncurry (p₀ : (Fin 4 → ℂ) × ℂ) :
    AnalyticAt ℂ (fun p : (Fin 4 → ℂ) × ℂ ↦ auxCharPoly p.1 p.2) p₀ := by
  rw [show (fun p : (Fin 4 → ℂ) × ℂ ↦ auxCharPoly p.1 p.2) =
    fun p ↦ (Matrix.diagonal (fun _ : Fin 4 ↦ p.2) - collisionMatrixFin4 p.1).det from
    funext fun p ↦ auxCharPoly_eq_det p.1 p.2]; refine analyticAt_det fun i j ↦ ?_
  have hsnd := (ContinuousLinearMap.snd ℂ (Fin 4 → ℂ) ℂ).analyticAt p₀
  have hij := (analyticAt_collisionMatrixFin4_entry i j p₀.1).comp
    ((ContinuousLinearMap.fst ℂ (Fin 4 → ℂ) ℂ).analyticAt p₀)
  by_cases h : i = j
  · subst h; simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq]; exact hsnd.sub hij
  · simp only [Matrix.sub_apply, Matrix.diagonal_apply_ne _ h, zero_sub]; exact hij.neg
private noncomputable def auxDivDiff (u : Fin 4 → ℂ) (z w : ℂ) : ℂ :=
  let c2 := (auxCharPoly u 1 + auxCharPoly u (-1) - 2 * auxCharPoly u 0 - 2) / 2
  let c3 := (auxCharPoly u 2 - 3 * auxCharPoly u 1 - auxCharPoly u (-1) +
    3 * auxCharPoly u 0 - 12) / 6
  let c1 := (auxCharPoly u 1 - auxCharPoly u (-1)) / 2 - c3
  (z ^ 3 + z ^ 2 * w + z * w ^ 2 + w ^ 3) + c3 * (z ^ 2 + z * w + w ^ 2) + c2 * (z + w) + c1
private lemma auxCharPoly_sub_eq_mul_auxDivDiff (u : Fin 4 → ℂ) (z w : ℂ) :
    auxCharPoly u z - auxCharPoly u w = (z - w) * auxDivDiff u z w := by
  have hq (x : ℂ) : auxCharPoly u x = (collisionMatrixFin4 u).charpoly.coeff 0 +
      (collisionMatrixFin4 u).charpoly.coeff 1 * x + (collisionMatrixFin4 u).charpoly.coeff 2 *
      x ^ 2 + (collisionMatrixFin4 u).charpoly.coeff 3 * x ^ 3 + x ^ 4 := by
    set p := (collisionMatrixFin4 u).charpoly
    have hd : p.natDegree = 4 := by rw [Matrix.charpoly_natDegree_eq_dim]; simp
    have h4 : p.coeff 4 = 1 := by
      rw [← hd, ← Polynomial.leadingCoeff, (Matrix.charpoly_monic _).leadingCoeff]
    rw [auxCharPoly_apply, Polynomial.eval_eq_sum_range, hd]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, p, h4]; ring
  dsimp only [auxDivDiff]; rw [hq 2, hq 1, hq (-1), hq 0, hq z, hq w]; ring
private lemma analyticAt_auxDivDiff_comp {f g : (Fin 4 → ℂ) → ℂ} {u₀ : Fin 4 → ℂ}
    (hf : AnalyticAt ℂ f u₀) (hg : AnalyticAt ℂ g u₀) :
    AnalyticAt ℂ (fun u ↦ auxDivDiff u (f u) (g u)) u₀ := by
  have c (v : ℂ) : AnalyticAt ℂ (fun _ : Fin 4 → ℂ ↦ v) u₀ := analyticAt_const
  have d {h : (Fin 4 → ℂ) → ℂ} (hh : AnalyticAt ℂ h u₀) (v : ℂ) :
      AnalyticAt ℂ (fun u ↦ h u / v) u₀ := hh.mul (c v⁻¹)
  have he (w : ℂ) : AnalyticAt ℂ (fun u ↦ auxCharPoly u w) u₀ :=
    (analyticAt_auxCharPoly_uncurry (u₀, w)).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have hc2 := d ((((he 1).add (he (-1))).sub ((c 2).mul (he 0))).sub (c 2)) 2
  have hc3 := d (((((he 2).sub ((c 3).mul (he 1))).sub (he (-1))).add
    ((c 3).mul (he 0))).sub (c 12)) 6
  have hc1 := (d ((he 1).sub (he (-1))) 2).sub hc3
  exact (((((hf.pow 3).add ((hf.pow 2).mul hg)).add (hf.mul (hg.pow 2))).add (hg.pow 3)).add
    (hc3.mul (((hf.pow 2).add (hf.mul hg)).add (hg.pow 2)))).add (hc2.mul (hf.add hg)) |>.add hc1
private noncomputable def auxNumerator (u : Fin 4 → ℂ) : ℂ :=
  (Matrix.of fun i j ↦ if j = 0 then -(2 : ℂ)⁻¹ * (![(1 : ℂ), -1, -1, 1] i)
    else (Matrix.diagonal (fun _ : Fin 4 ↦ baselineEval u) - collisionMatrixFin4 u) i j).det
private lemma analyticAt_auxNumerator (u₀ : Fin 4 → ℂ) : AnalyticAt ℂ auxNumerator u₀ := by
  refine analyticAt_det fun i j ↦ ?_
  by_cases hj : j = 0
  · simp only [hj, ↓reduceIte, Matrix.of_apply]; exact analyticAt_const
  · simp only [hj, ↓reduceIte, Matrix.of_apply]
    have hij := analyticAt_collisionMatrixFin4_entry i j u₀
    by_cases h : i = j
    · subst h; simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq]
      exact (analyticAt_baselineEval u₀).sub hij
    · simp only [Matrix.sub_apply, Matrix.diagonal_apply_ne _ h, zero_sub]; exact hij.neg
private lemma auxCharPoly_baselineEval_eq_prod_mul (u : Fin 4 → ℂ) :
    auxCharPoly u (baselineEval u) = (∏ j : Fin 4, (1 - u j)) * auxNumerator u := by
  rw [auxCharPoly_eq_det, auxNumerator, collisionMatrixFin4_eq_of, baselineEval_apply,
    Fin.prod_univ_four, Fin.prod_univ_four, Matrix.det_succ_row_zero, Matrix.det_succ_row_zero,
    Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [Fin.succAbove, Fin.castSucc_zero, Fin.val_zero, pow_zero, one_mul, Fin.val_one,
    pow_one, neg_one_mul, Fin.val_two, Fin.isValue, Matrix.submatrix_apply, Matrix.det_fin_three,
    Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply, explicitEntry, ↓reduceIte]
  norm_num; ring
private lemma implicit_dominant_exists :
    ∃ g : (Fin 4 → ℂ) → ℂ, AnalyticAt ℂ g (fun _ : Fin 4 ↦ 1) ∧ g (fun _ : Fin 4 ↦ 1) = 8 ∧
      (∀ᶠ u in 𝓝 (fun _ : Fin 4 ↦ 1), auxCharPoly u (g u) = 0) ∧
      ∀ᶠ v in 𝓝 ((fun _ : Fin 4 ↦ (1 : ℂ)), (8 : ℂ)), auxCharPoly v.1 v.2 = 0 ↔ g v.1 = v.2 :=
  (analyticAt_auxCharPoly_uncurry ((fun _ ↦ 1), 8)).exists_analyticAt_eventually_eq_zero_iff
    (by rw [auxCharPoly_apply, charpoly_collisionMatrixFin4_one]; simp)
    deriv_auxCharPoly_one_eight_ne_zero
/-- Analytic dominant eigenvalue `\Lambda(u)` of `B(u)` near `u = (1, 1, 1, 1)`. -/
noncomputable def dominantEigenvalue : (Fin 4 → ℂ) → ℂ :=
  Classical.choose implicit_dominant_exists
/-- Evaluation `\Lambda(1, 1, 1, 1) = 8` at the all-ones basepoint. -/
@[simp] theorem dominantEigenvalue_one : dominantEigenvalue (fun _ : Fin 4 ↦ 1) = 8 :=
  (Classical.choose_spec implicit_dominant_exists).2.1
private def IsGoodPolydiskPoint (u : Fin 4 → ℂ) : Prop :=
  AnalyticAt ℂ dominantEigenvalue u ∧ auxCharPoly u (dominantEigenvalue u) = 0 ∧
  ‖dominantEigenvalue u - 8‖ < 1 ∧ ‖baselineEval u - 8‖ < 1 ∧
  (∀ z ∈ sphere (8 : ℂ) 1,
    ‖auxCharPoly (fun _ : Fin 4 ↦ 1) z - auxCharPoly u z‖ < ‖auxCharPoly (fun _ : Fin 4 ↦ 1) z‖) ∧
  (∀ z ∈ sphere (0 : ℂ) 5,
    ‖auxCharPoly (fun _ : Fin 4 ↦ 1) z - auxCharPoly u z‖ < ‖auxCharPoly (fun _ : Fin 4 ↦ 1) z‖) ∧
  48 ≤ ‖auxDivDiff u (dominantEigenvalue u) (baselineEval u)‖ ∧
  ‖auxNumerator u‖ ≤ ‖auxNumerator (fun _ : Fin 4 ↦ 1)‖ + 1
private lemma continuous_auxCharPoly_uncurry :
    Continuous (fun p : (Fin 4 → ℂ) × ℂ ↦ auxCharPoly p.1 p.2) :=
  continuous_iff_continuousAt.mpr fun p ↦ (analyticAt_auxCharPoly_uncurry p).continuousAt

private lemma continuous_auxCharPoly_one :
    Continuous (fun z : ℂ ↦ auxCharPoly (fun _ : Fin 4 ↦ 1) z) := by
  rw [show (fun z : ℂ ↦ auxCharPoly (fun _ : Fin 4 ↦ 1) z) =
    fun z ↦ (z - 8) * (z - 4) ^ 2 * (z - 2) from funext fun z ↦ by
      rw [auxCharPoly_apply, charpoly_collisionMatrixFin4_one]; simp]
  fun_prop

private lemma auxCharPoly_rouche (c : ℂ) (r : ℝ) (n8 : ‖(8 : ℂ) - c‖ ≠ r)
    (n4 : ‖(4 : ℂ) - c‖ ≠ r) (n2 : ‖(2 : ℂ) - c‖ ≠ r) :
    ∀ᶠ u in 𝓝 (fun _ : Fin 4 ↦ (1 : ℂ)), ∀ z ∈ sphere c r,
      ‖auxCharPoly (fun _ : Fin 4 ↦ 1) z - auxCharPoly u z‖ <
        ‖auxCharPoly (fun _ : Fin 4 ↦ 1) z‖ := by
  have hc0 : Continuous (fun p : (Fin 4 → ℂ) × ℂ ↦ auxCharPoly (fun _ : Fin 4 ↦ 1) p.2) :=
    continuous_auxCharPoly_one.comp continuous_snd
  have hopen : IsOpen {p : (Fin 4 → ℂ) × ℂ |
      ‖auxCharPoly (fun _ : Fin 4 ↦ 1) p.2 - auxCharPoly p.1 p.2‖ <
        ‖auxCharPoly (fun _ : Fin 4 ↦ 1) p.2‖} :=
    isOpen_lt (hc0.sub continuous_auxCharPoly_uncurry).norm hc0.norm
  refine (isCompact_sphere c r).eventually_forall_of_forall_eventually fun z hz ↦ ?_
  refine hopen.mem_nhds ?_
  have hne (w : ℂ) (hw : ‖w - c‖ ≠ r) : z ≠ w := fun h ↦ hw (h ▸ mem_sphere_iff_norm.mp hz)
  have hp1 : auxCharPoly (fun _ : Fin 4 ↦ 1) z = (z - 8) * (z - 4) ^ 2 * (z - 2) := by
    rw [auxCharPoly_apply, charpoly_collisionMatrixFin4_one]; simp
  change ‖auxCharPoly (fun _ : Fin 4 ↦ 1) z - auxCharPoly (fun _ : Fin 4 ↦ 1) z‖ <
    ‖auxCharPoly (fun _ : Fin 4 ↦ 1) z‖
  rw [sub_self, norm_zero, norm_pos_iff, hp1]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hne 8 n8))
    (pow_ne_zero 2 (sub_ne_zero.mpr (hne 4 n4)))) (sub_ne_zero.mpr (hne 2 n2))

private lemma exists_polydiskRadius :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ u : Fin 4 → ℂ, (∀ j : Fin 4, ‖1 - u j‖ < ρ) → IsGoodPolydiskPoint u := by
  have hdom : AnalyticAt ℂ dominantEigenvalue (fun _ : Fin 4 ↦ 1) :=
    (Classical.choose_spec implicit_dominant_exists).1
  have hb1 : baselineEval (fun _ : Fin 4 ↦ (1 : ℂ)) = 8 := by
    simp [baselineEval_apply]; norm_num
  have h3 : ∀ᶠ u in 𝓝 (fun _ : Fin 4 ↦ (1 : ℂ)), ‖dominantEigenvalue u - 8‖ < 1 :=
    ((hdom.continuousAt.sub continuousAt_const).norm).eventually
      (gt_mem_nhds (by simp [dominantEigenvalue_one]))
  have h4 : ∀ᶠ u in 𝓝 (fun _ : Fin 4 ↦ (1 : ℂ)), ‖baselineEval u - 8‖ < 1 :=
    (((analyticAt_baselineEval _).continuousAt.sub continuousAt_const).norm).eventually
      (gt_mem_nhds (by dsimp; rw [hb1]; norm_num))
  have hp1 (z : ℂ) : auxCharPoly (fun _ : Fin 4 ↦ 1) z = (z - 8) * (z - 4) ^ 2 * (z - 2) := by
    rw [auxCharPoly_apply, charpoly_collisionMatrixFin4_one]; simp
  have hval : ‖auxDivDiff (fun _ : Fin 4 ↦ 1)
      (dominantEigenvalue (fun _ : Fin 4 ↦ 1)) (baselineEval (fun _ : Fin 4 ↦ 1))‖ = 96 := by
    rw [dominantEigenvalue_one, hb1]; simp only [auxDivDiff, hp1]; norm_num
  have h7 : ∀ᶠ u in 𝓝 (fun _ : Fin 4 ↦ (1 : ℂ)),
      (48 : ℝ) < ‖auxDivDiff u (dominantEigenvalue u) (baselineEval u)‖ :=
    (analyticAt_auxDivDiff_comp hdom (analyticAt_baselineEval _)).continuousAt.norm.eventually
      (lt_mem_nhds (by dsimp; rw [hval]; norm_num))
  have h8 : ∀ᶠ u in 𝓝 (fun _ : Fin 4 ↦ (1 : ℂ)),
      ‖auxNumerator u‖ < ‖auxNumerator (fun _ : Fin 4 ↦ 1)‖ + 1 :=
    (analyticAt_auxNumerator _).continuousAt.norm.eventually
      (gt_mem_nhds (lt_add_one ‖auxNumerator (fun _ : Fin 4 ↦ 1)‖))
  have h12 := hdom.eventually_analyticAt.and (Classical.choose_spec implicit_dominant_exists).2.2.1
  have h34 := h3.and h4
  have h56 := (auxCharPoly_rouche 8 1 (by norm_num) (by norm_num) (by norm_num)).and
    (auxCharPoly_rouche 0 5 (by norm_num) (by norm_num) (by norm_num))
  have h78 := h7.and h8
  have hall : ∀ᶠ u in 𝓝 (fun _ : Fin 4 ↦ (1 : ℂ)), IsGoodPolydiskPoint u :=
    ((h12.and h34).and (h56.and h78)).mono fun u ⟨⟨⟨g1, g2⟩, ⟨g3, g4⟩⟩, ⟨⟨g5, g6⟩, ⟨g7, g8⟩⟩⟩ ↦
      ⟨g1, g2, g3, g4, g5, g6, g7.le, g8.le⟩
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.eventually_nhds_iff.mp hall
  refine ⟨ρ, hρ_pos, fun u hu ↦ hρ ((dist_pi_lt_iff hρ_pos).mpr fun j ↦ ?_)⟩
  simpa [dist_eq_norm, norm_sub_rev] using hu j
/-- Positive polydisk radius around `(1, 1, 1, 1)` where `\Lambda(u)` is analytic and isolated. -/
noncomputable def polydiskRadius : ℝ := Classical.choose exists_polydiskRadius
/-- Strict positivity `0 < polydiskRadius`. -/
theorem polydiskRadius_pos : 0 < polydiskRadius := (Classical.choose_spec exists_polydiskRadius).1
/-- Open polydisk neighborhood `\mathcal{N}` of radius `polydiskRadius` around `(1, 1, 1, 1)`. -/
def polydiskNhd : Set (Fin 4 → ℂ) := {u : Fin 4 → ℂ | ∀ j : Fin 4, ‖1 - u j‖ < polydiskRadius}
theorem polydiskNhd_def :
    polydiskNhd = {u : Fin 4 → ℂ | ∀ j : Fin 4, ‖1 - u j‖ < polydiskRadius} := by rfl
@[simp] theorem mem_polydiskNhd_iff {u : Fin 4 → ℂ} :
    u ∈ polydiskNhd ↔ ∀ j : Fin 4, ‖1 - u j‖ < polydiskRadius := Iff.rfl
private lemma goodPt {u : Fin 4 → ℂ} (hu : u ∈ polydiskNhd) : IsGoodPolydiskPoint u :=
  (Classical.choose_spec exists_polydiskRadius).2 u hu
/-- The basepoint `(1, 1, 1, 1)` belongs to `polydiskNhd`. -/
theorem one_mem_polydiskNhd : (fun _ : Fin 4 ↦ (1 : ℂ)) ∈ polydiskNhd :=
  fun _ ↦ by simpa using polydiskRadius_pos
/-- Holomorphic dependence of `\Lambda(u)` on `polydiskNhd`. -/
theorem analyticOnNhd_dominantEigenvalue : AnalyticOnNhd ℂ dominantEigenvalue polydiskNhd :=
  fun _ hu ↦ (goodPt hu).1
/-- Characteristic root identity `P(u; \Lambda(u)) = 0` for all `u \in \mathcal{N}`. -/
theorem auxCharPoly_dominantEigenvalue {u : Fin 4 → ℂ} (hu : u ∈ polydiskNhd) :
    auxCharPoly u (dominantEigenvalue u) = 0 := (goodPt hu).2.1
/-- For every `u \in \mathcal{N}`, `\Lambda(u)` belongs to `spectrum \mathbb{C} (B(u))`. -/
theorem dominantEigenvalue_mem_spectrum {u : Fin 4 → ℂ} (hu : u ∈ polydiskNhd) :
    dominantEigenvalue u ∈ spectrum ℂ (collisionMatrixFin4 u) :=
  Matrix.mem_spectrum_iff_isRoot_charpoly.mpr (auxCharPoly_dominantEigenvalue hu)
/-- Confinement `\|\Lambda(u) - 8\| < 1` inside `\Gamma_{\mathrm{high}}` on `\mathcal{N}`. -/
theorem norm_dominantEigenvalue_sub_eight_lt_one {u : Fin 4 → ℂ} (hu : u ∈ polydiskNhd) :
    ‖dominantEigenvalue u - 8‖ < 1 := (goodPt hu).2.2.1
/-- Lower bound `7 < \|\Lambda(u)\|` for all `u \in \mathcal{N}`. -/
theorem seven_lt_norm_dominantEigenvalue {u : Fin 4 → ℂ} (hu : u ∈ polydiskNhd) :
    7 < ‖dominantEigenvalue u‖ := by
  have h8 : (8 : ℝ) ≤ ‖dominantEigenvalue u‖ + ‖dominantEigenvalue u - 8‖ := by
    simpa only [sub_sub_cancel, Complex.norm_ofNat] using
      norm_sub_le (dominantEigenvalue u) (dominantEigenvalue u - 8)
  linarith [norm_dominantEigenvalue_sub_eight_lt_one hu]
private lemma card_roots_filter_eq {u : Fin 4 → ℂ} (c : ℂ) (r : ℝ)
    (hs : ∀ z ∈ sphere c r, ‖auxCharPoly (fun _ : Fin 4 ↦ 1) z - auxCharPoly u z‖ <
      ‖auxCharPoly (fun _ : Fin 4 ↦ 1) z‖) :
    ((collisionMatrixFin4 u).charpoly.roots.filter fun z ↦ dist z c < r).card =
      ((collisionMatrixFin4 (fun _ : Fin 4 ↦ (1 : ℂ))).charpoly.roots.filter
        fun z ↦ dist z c < r).card := by
  have hf {p : ℂ[X]} (hp : p ≠ 0) : (∑ᶠ z ∈ ball c r, analyticOrderNatAt (fun w ↦ p.eval w) z) =
      (p.roots.filter fun z ↦ dist z c < r).card := by
    set m := p.roots.filter fun z ↦ dist z c < r; classical
    have hord (a : ℂ) : analyticOrderNatAt (fun w ↦ p.eval w) a = p.rootMultiplicity a := by
      rw [analyticOrderNatAt, Polynomial.analyticOrderAt_eval hp a]; rfl
    have hsupp : ∀ z ∈ ball c r ∩
        Function.support (fun z ↦ analyticOrderNatAt (fun w ↦ p.eval w) z), z ∈ m.toFinset := by
      rintro z ⟨hzb, hzs⟩; rw [Function.mem_support, hord z, ← Polynomial.count_roots, ne_eq,
        Multiset.count_eq_zero, not_not] at hzs
      exact Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hzs, mem_ball.mp hzb⟩)
    rw [finsum_mem_eq_sum_of_subset _ hsupp fun z hz ↦
      mem_ball.mpr (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hz)).2,
      ← Multiset.toFinset_sum_count_eq m]
    refine Finset.sum_congr rfl fun z hz ↦ ?_; rw [hord z, ← Polynomial.count_roots]
    exact (Multiset.count_filter_of_pos (p := fun w ↦ dist w c < r) (s := p.roots)
      (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hz)).2).symm
  have hr := TauCeti.rouche
    ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) _).mono (Set.subset_univ _))
    ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) _).mono (Set.subset_univ _)) hs
  rwa [hf (Matrix.charpoly_monic _).ne_zero, hf (Matrix.charpoly_monic _).ne_zero, eq_comm] at hr
private lemma roots_charpoly_collisionMatrixFin4_one :
    (collisionMatrixFin4 (fun _ : Fin 4 ↦ (1 : ℂ))).charpoly.roots =
      (8 : ℂ) ::ₘ (4 : ℂ) ::ₘ (4 : ℂ) ::ₘ {(2 : ℂ)} := by
  have h8 := Polynomial.X_sub_C_ne_zero (8 : ℂ); have h4 := Polynomial.X_sub_C_ne_zero (4 : ℂ)
  have h2 := Polynomial.X_sub_C_ne_zero (2 : ℂ)
  rw [charpoly_collisionMatrixFin4_one, ← map_ofNat Polynomial.C 8, ← map_ofNat Polynomial.C 4,
    ← map_ofNat Polynomial.C 2, Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h8
      (pow_ne_zero 2 h4)) h2), Polynomial.roots_mul (mul_ne_zero h8 (pow_ne_zero 2 h4)), sq,
    Polynomial.roots_mul (mul_ne_zero h4 h4)]
  repeat rw [Polynomial.roots_X_sub_C]
  rfl
private lemma filter_roots_ball_eight_eq_singleton {u : Fin 4 → ℂ} (hu : u ∈ polydiskNhd) :
    ((collisionMatrixFin4 u).charpoly.roots.filter fun z ↦ dist z 8 < 1) =
      {dominantEigenvalue u} := by
  have hcard : ((collisionMatrixFin4 u).charpoly.roots.filter fun z ↦ dist z 8 < 1).card = 1 := by
    rw [card_roots_filter_eq 8 1 (goodPt hu).2.2.2.2.1, roots_charpoly_collisionMatrixFin4_one]
    simp only [Multiset.filter_cons, Multiset.filter_singleton, dist_eq_norm]; norm_num
  obtain ⟨w, hw⟩ := Multiset.card_eq_one.mp hcard
  have hmem : dominantEigenvalue u ∈
      (collisionMatrixFin4 u).charpoly.roots.filter fun z ↦ dist z 8 < 1 :=
    Multiset.mem_filter.mpr ⟨(Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr
      (auxCharPoly_dominantEigenvalue hu),
      by simpa [dist_eq_norm] using norm_dominantEigenvalue_sub_eight_lt_one hu⟩
  rw [hw] at hmem ⊢; rw [Multiset.mem_singleton.mp hmem]
/-- **Rouché eigenvalue separation on `\mathcal{N}`**: the four characteristic roots of `B(u)`
split into `\Lambda(u)` and three remaining roots of modulus `< 5`. -/
theorem exists_roots_charpoly_collisionMatrixFin4_split {u : Fin 4 → ℂ} (hu : u ∈ polydiskNhd) :
    ∃ R_rest : Multiset ℂ,
      (collisionMatrixFin4 u).charpoly.roots = {dominantEigenvalue u} + R_rest ∧
      R_rest.card = 3 ∧ ∀ μ ∈ R_rest, ‖μ‖ < 5 := by
  classical
  set p := (collisionMatrixFin4 u).charpoly; set R_rest := p.roots.filter fun z ↦ dist z 0 < 5
  have hR_card : R_rest.card = 3 := by
    rw [card_roots_filter_eq 0 5 (goodPt hu).2.2.2.2.2.1, roots_charpoly_collisionMatrixFin4_one]
    simp only [Multiset.filter_cons, Multiset.filter_singleton, dist_zero_right]; norm_num
  have htot : p.roots.card = 4 := by
    rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim]; simp
  have hsplit := (Multiset.filter_add_not (fun z : ℂ ↦ dist z 8 < 1) p.roots).symm
  have hf1 := filter_roots_ball_eight_eq_singleton hu
  have hnot_card : (p.roots.filter fun z ↦ ¬ dist z 8 < 1).card = 3 := by
    have hc := congrArg Multiset.card hsplit
    rw [Multiset.card_add, hf1, Multiset.card_singleton, htot] at hc; omega
  have hle : R_rest ≤ p.roots.filter fun z ↦ ¬ dist z 8 < 1 :=
    Multiset.le_iff_count.mpr fun z ↦ by
      by_cases h5 : dist z 0 < 5
      · have hn8 : ¬ dist z 8 < 1 := fun hz8 ↦ by
          have h8 : (8 : ℝ) ≤ ‖z‖ + ‖z - 8‖ := by
            simpa only [sub_sub_cancel, Complex.norm_ofNat] using norm_sub_le z (z - 8)
          rw [dist_zero_right] at h5; rw [dist_eq_norm] at hz8; linarith
        dsimp only [R_rest]; rw [Multiset.count_filter_of_pos (p := fun w ↦ dist w 0 < 5) h5,
          Multiset.count_filter_of_pos (p := fun w ↦ ¬ dist w 8 < 1) hn8]
      · dsimp only [R_rest]; rw [Multiset.count_filter_of_neg (p := fun w ↦ dist w 0 < 5) h5]
        exact Nat.zero_le _
  exact ⟨R_rest, by rw [hsplit, hf1, Multiset.eq_of_le_of_card_le hle (by omega)], hR_card,
    fun μ hμ ↦ by simpa [R_rest, dist_zero_right] using (Multiset.mem_filter.mp hμ).2⟩
private lemma norm_multiset_sum_le_card_mul (s : Multiset ℂ) {B : ℝ} (hB : ∀ z ∈ s, ‖z‖ ≤ B) :
    ‖s.sum‖ ≤ (s.card : ℝ) * B := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    linarith [norm_add_le a s.sum, hB a (Multiset.mem_cons_self a s),
      ih fun z hz ↦ hB z (Multiset.mem_cons_of_mem hz)]
/-- Trace bound `\|\mathrm{tr}(B(u)^n) - \Lambda(u)^n\| \le 3 \cdot 5^n` on `\mathcal{N}`. -/
theorem norm_trace_collisionMatrixFin4_pow_sub_dominantEigenvalue_pow_le {u : Fin 4 → ℂ}
    (hu : u ∈ polydiskNhd) (n : ℕ) :
    ‖((collisionMatrixFin4 u) ^ n).trace - dominantEigenvalue u ^ n‖ ≤ 3 * (5 : ℝ) ^ n := by
  obtain ⟨R_rest, hroots, hcard, hbound⟩ := exists_roots_charpoly_collisionMatrixFin4_split hu
  have htr : ((collisionMatrixFin4 u) ^ n).trace =
      ((collisionMatrixFin4 u).charpoly.roots.map (· ^ n)).sum := by
    simpa using Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits
      (IsAlgClosed.splits (collisionMatrixFin4 u).charpoly) (Polynomial.X ^ n : ℂ[X])
  rw [htr, hroots, Multiset.map_add, Multiset.sum_add, Multiset.map_singleton,
    Multiset.sum_singleton, add_sub_cancel_left]
  simpa [hcard] using norm_multiset_sum_le_card_mul (R_rest.map (· ^ n)) (B := (5 : ℝ) ^ n)
    fun w hw ↦ by
      rcases Multiset.mem_map.mp hw with ⟨μ, hμ, rfl⟩
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg μ) (hbound μ hμ).le n
/-- On every coordinate hyperplane `u_j = 1` inside `\mathcal{N}`, `\Lambda(u) = \Lambda_0(u)`. -/
theorem dominantEigenvalue_eq_baselineEval_of_exists_eq_one {u : Fin 4 → ℂ}
    (hu : u ∈ polydiskNhd) (hj : ∃ j : Fin 4, u j = 1) :
    dominantEigenvalue u = baselineEval u := by
  have heig : baselineEval u ∈ spectrum ℂ (collisionMatrixFin4 u) :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨fun _ ↦ 1, fun h ↦ one_ne_zero
      (congrFun h 0), collisionMatrixFin4_mulVec_one_of_exists_eq_one hj⟩
  have hmem : baselineEval u ∈
      (collisionMatrixFin4 u).charpoly.roots.filter fun z ↦ dist z 8 < 1 :=
    Multiset.mem_filter.mpr ⟨(Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr
      (Matrix.mem_spectrum_iff_isRoot_charpoly.mp heig),
      by simpa [dist_eq_norm] using (goodPt hu).2.2.2.1⟩
  rw [filter_roots_ball_eight_eq_singleton hu, Multiset.mem_singleton] at hmem; exact hmem.symm
/-- Analytic fourth-order error factor `H(u)` on `\mathcal{N}`. -/
noncomputable def dominantErrorFactor (u : Fin 4 → ℂ) : ℂ :=
  -auxNumerator u / auxDivDiff u (dominantEigenvalue u) (baselineEval u)
/-- Analyticity of `dominantErrorFactor` on `polydiskNhd`. -/
theorem analyticOnNhd_dominantErrorFactor : AnalyticOnNhd ℂ dominantErrorFactor polydiskNhd :=
  fun u hu ↦ (analyticAt_auxNumerator u).neg.div
    (analyticAt_auxDivDiff_comp (goodPt hu).1 (analyticAt_baselineEval u))
    (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 48) (goodPt hu).2.2.2.2.2.2.1))
/-- Exact fourth-order factorization `\Lambda(u) - \Lambda_0(u) = (\prod_j (1 - u_j)) H(u)`. -/
theorem dominantEigenvalue_sub_baselineEval_eq_prod_mul {u : Fin 4 → ℂ} (hu : u ∈ polydiskNhd) :
    dominantEigenvalue u - baselineEval u = (∏ j : Fin 4, (1 - u j)) * dominantErrorFactor u := by
  have hg := goodPt hu
  have hne : auxDivDiff u (dominantEigenvalue u) (baselineEval u) ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 48) hg.2.2.2.2.2.2.1)
  have hdiff := auxCharPoly_sub_eq_mul_auxDivDiff u (dominantEigenvalue u) (baselineEval u)
  rw [hg.2.1, auxCharPoly_baselineEval_eq_prod_mul, zero_sub] at hdiff
  rw [dominantErrorFactor, mul_div_assoc', eq_div_iff hne]; linear_combination -hdiff
private noncomputable def errorFactorBound : ℝ := (‖auxNumerator (fun _ : Fin 4 ↦ 1)‖ + 1) / 48
private lemma errorFactorBound_pos : 0 < errorFactorBound := by
  unfold errorFactorBound; positivity
private lemma norm_dominantErrorFactor_le {u : Fin 4 → ℂ} (hu : u ∈ polydiskNhd) :
    ‖dominantErrorFactor u‖ ≤ errorFactorBound := by
  have hg := goodPt hu; rw [dominantErrorFactor, norm_div, norm_neg, errorFactorBound]
  exact (div_le_div_of_nonneg_right hg.2.2.2.2.2.2.2 (norm_nonneg _)).trans
    (div_le_div_of_nonneg_left (by positivity) (by norm_num) hg.2.2.2.2.2.2.1)
/-- Product bound `\|\Lambda(u) - \Lambda_0(u)\| \le C \prod_j \|1 - u_j\|` on `polydiskNhd`. -/
theorem exists_norm_dominantEigenvalue_sub_baselineEval_le_prod :
    ∃ C > 0, ∀ u ∈ polydiskNhd,
      ‖dominantEigenvalue u - baselineEval u‖ ≤ C * ∏ j : Fin 4, ‖1 - u j‖ := by
  refine ⟨errorFactorBound, errorFactorBound_pos, fun u hu ↦ ?_⟩
  rw [dominantEigenvalue_sub_baselineEval_eq_prod_mul hu, norm_mul, norm_prod, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_dominantErrorFactor_le hu)
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

/-! ### 4. Cosine-exponential estimates, close-region threshold, and Claim 6.4 -/

private lemma cos_le_exp_neg_sq_div_two {t : ℝ} (ht : |t| ≤ Real.pi / 2) :
    Real.cos t ≤ Real.exp (-t ^ 2 / 2) := by
  suffices hpos : ∀ u : ℝ, 0 ≤ u → u ≤ Real.pi / 2 → Real.cos u ≤ Real.exp (-u ^ 2 / 2) by
    simpa [Real.cos_abs, sq_abs] using hpos |t| (abs_nonneg t) ht
  intro u hu0 hu; rcases eq_or_lt_of_le hu with rfl | hult
  · rw [Real.cos_pi_div_two]; exact (Real.exp_pos _).le
  · have hc (x : ℝ) (hx : x ∈ Set.Icc 0 u) : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], lt_of_le_of_lt hx.2 hult⟩
    let f (x : ℝ) := Real.log (Real.cos x) + x ^ 2 / 2
    have hdf (x : ℝ) (hx : x ∈ Set.Icc 0 u) : HasDerivAt f (x - Real.tan x) x := by
      rw [Real.tan_eq_sin_div_cos]; convert ((Real.hasDerivAt_cos x).log (hc x hx).ne').add
        ((hasDerivAt_pow 2 x).div_const (2 : ℝ)) using 1; ring
    have hle := antitoneOn_of_deriv_nonpos (convex_Icc 0 u)
      (fun x hx ↦ (hdf x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hdf x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hdf x (interior_subset hx)).deriv]; exact sub_nonpos.mpr
          (Real.le_tan (interior_subset hx).1 ((interior_subset hx).2.trans_lt hult)))
      ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    simp only [f, Real.cos_zero, Real.log_one, sq, mul_zero, zero_div, add_zero] at hle
    rw [← Real.exp_log (hc u ⟨hu0, le_rfl⟩)]; exact Real.exp_le_exp.mpr (by linarith)
private lemma cos_le_exp_neg_four_mul_sq_div_pi_sq {t : ℝ} (ht : |t| ≤ Real.pi / 2) :
    Real.cos t ≤ Real.exp (-4 * t ^ 2 / Real.pi ^ 2) := by
  refine (cos_le_exp_neg_sq_div_two ht).trans (Real.exp_le_exp.mpr ?_)
  have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity)]; nlinarith [sq_nonneg t]
private lemma norm_one_add_exp_I_mul (θ : ℝ) :
    ‖(1 : ℂ) + Complex.exp (Complex.I * (θ : ℂ))‖ = 2 * |Real.cos (θ / 2)| := by
  have heq : (1 : ℂ) + Complex.exp (Complex.I * (θ : ℂ)) =
      -(Complex.exp (Complex.I * ((θ + Real.pi : ℝ) : ℂ)) - 1) := by
    push_cast; rw [mul_add, Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ),
      Complex.exp_pi_mul_I]; ring
  rw [heq, norm_neg, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), add_div, Real.sin_add_pi_div_two]
private lemma norm_one_sub_exp_I_mul_le (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ ≤ |θ| := by
  simpa [norm_sub_rev] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
private lemma norm_baselineEval_torusPoint_le_of_coeff {α : ℝ}
    (hcos : ∀ t : ℝ, |t| ≤ Real.pi / 2 → Real.cos t ≤ Real.exp (-4 * α * t ^ 2))
    {θ : Fin 4 → ℝ} (hθ : θ ∈ torusCube) :
    ‖baselineEval (torusPoint θ)‖ ≤ 8 * Real.exp (-α * thetaNormSq θ) := by
  have hfac (j : Fin 4) : ‖(1 : ℂ) + torusPoint θ j‖ ≤ 2 * Real.exp (-α * (θ j) ^ 2) := by
    obtain ⟨hl, hu⟩ := hθ j; rw [torusPoint_apply, norm_one_add_exp_I_mul,
      abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)]
    have hc := hcos (θ j / 2) (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [show -4 * α * (θ j / 2) ^ 2 = -α * (θ j) ^ 2 by ring] at hc; linarith
  rw [baselineEval_apply, norm_mul, norm_prod, show ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ by norm_num]
  have hprod : (∏ j : Fin 4, ‖(1 : ℂ) + torusPoint θ j‖) ≤
      ∏ j : Fin 4, (2 * Real.exp (-α * (θ j) ^ 2)) := by gcongr with j; exact hfac j
  have hrhs : (2 : ℝ)⁻¹ * (∏ j : Fin 4, (2 * Real.exp (-α * (θ j) ^ 2))) =
      8 * Real.exp (-α * thetaNormSq θ) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, show (∑ i : Fin 4, -α * (θ i) ^ 2) = -α * thetaNormSq θ by
        rw [thetaNormSq_apply, Fin.sum_univ_four, Fin.sum_univ_four]; ring]; ring
  linarith [mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
/-- Gaussian upper bound `\|\Lambda_0(e^{i\theta})\| \le 8 \exp(-\|\theta\|_2^2 / \pi^2)`. -/
theorem norm_baselineEval_torusPoint_le {θ : Fin 4 → ℝ} (hθ : θ ∈ torusCube) :
    ‖baselineEval (torusPoint θ)‖ ≤ 8 * Real.exp (-thetaNormSq θ / Real.pi ^ 2) := by
  simpa [div_eq_inv_mul] using norm_baselineEval_torusPoint_le_of_coeff (α := (Real.pi ^ 2)⁻¹)
    (fun t ht ↦ by simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using
      cos_le_exp_neg_four_mul_sq_div_pi_sq ht) hθ
/-- Far-region baseline decay `\|\Lambda_0(e^{i\theta})\| \le 8 \exp(-\tau^2 / 8)`. -/
theorem norm_baselineEval_torusPoint_le_far {τ : ℝ} (hτ : 0 < τ) {θ : Fin 4 → ℝ}
    (hθ : θ ∈ farRegion τ) :
    ‖baselineEval (torusPoint θ)‖ ≤ 8 * Real.exp (-τ ^ 2 / 8) := by
  obtain ⟨hc, j₀, hj₀⟩ := mem_farRegion_iff_exists.mp hθ
  have hb := norm_baselineEval_torusPoint_le_of_coeff (α := 1 / 8)
    (fun t ht ↦ by convert cos_le_exp_neg_sq_div_two ht using 2; ring) hc
  have h1 : τ ^ 2 ≤ (θ j₀) ^ 2 := by rw [← sq_abs (θ j₀)]; exact pow_le_pow_left₀ hτ.le hj₀.le 2
  have h2 : (θ j₀) ^ 2 ≤ thetaNormSq θ := by
    rw [thetaNormSq_apply]; exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)
  exact hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))
/-- Positive close-region threshold `\tau \in (0, \pi)` for `closeRegion closeThreshold`. -/
noncomputable def closeThreshold : ℝ :=
  min (min 1 (polydiskRadius / 2)) (1 / (2 * Real.pi ^ 2 * errorFactorBound))
/-- Strict positivity `0 < closeThreshold`. -/
theorem closeThreshold_pos : 0 < closeThreshold :=
  lt_min (lt_min one_pos (half_pos polydiskRadius_pos))
    (by have := errorFactorBound_pos; have := Real.pi_pos; positivity)
private lemma closeThreshold_le_one : closeThreshold ≤ 1 :=
  (min_le_left _ _).trans (min_le_left _ _)
/-- Strict upper bound `closeThreshold < \pi` (so `farRegion closeThreshold` is nonempty). -/
theorem closeThreshold_lt_pi : closeThreshold < Real.pi :=
  closeThreshold_le_one.trans_lt (by linarith [Real.pi_gt_three])
/-- Upper bound `closeThreshold \le \pi`. -/
theorem closeThreshold_le_pi : closeThreshold ≤ Real.pi := closeThreshold_lt_pi.le
/-- Every `\theta \in \Theta_{\mathrm{close}}(\text{closeThreshold})` maps into `polydiskNhd`. -/
theorem torusPoint_mem_polydiskNhd_of_mem_closeRegion {θ : Fin 4 → ℝ}
    (hθ : θ ∈ closeRegion closeThreshold) : torusPoint θ ∈ polydiskNhd := fun j ↦
  (by rw [torusPoint_apply]; exact (norm_one_sub_exp_I_mul_le (θ j)).trans (hθ.2 j) :
    ‖1 - torusPoint θ j‖ ≤ closeThreshold).trans_lt
    (((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self polydiskRadius_pos))
/-- Close-region fourth-order torus bound (`\label{eq:close-behav}`, `energy.tex:225-228`). -/
theorem exists_norm_dominantEigenvalue_sub_baselineEval_torusPoint_le_prod :
    ∃ C > 0, ∀ θ ∈ closeRegion closeThreshold,
      ‖dominantEigenvalue (torusPoint θ) - baselineEval (torusPoint θ)‖ ≤
        C * ∏ j : Fin 4, ‖1 - torusPoint θ j‖ :=
  let ⟨C, hC, hb⟩ := exists_norm_dominantEigenvalue_sub_baselineEval_le_prod
  ⟨C, hC, fun θ hθ ↦ hb (torusPoint θ) (torusPoint_mem_polydiskNhd_of_mem_closeRegion hθ)⟩
private lemma norm_pow_sub_pow_le {n : ℕ} (hn : 1 ≤ n) (a b : ℂ) :
    ‖a ^ n - b ^ n‖ ≤ (n : ℝ) * ‖a - b‖ * (‖a‖ ^ (n - 1) + ‖b‖ ^ (n - 1)) := by
  have hterm : ∀ k ∈ Finset.range n,
      ‖a ^ k * b ^ (n - 1 - k)‖ ≤ ‖a‖ ^ (n - 1) + ‖b‖ ^ (n - 1) := fun k hk ↦ by
    have hadd : k + (n - 1 - k) = n - 1 := by have := Finset.mem_range.mp hk; omega
    have hm : ‖a ^ k * b ^ (n - 1 - k)‖ ≤ max ‖a‖ ‖b‖ ^ (n - 1) := by
      rw [norm_mul, norm_pow, norm_pow]
      exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg a) (le_max_left ‖a‖ ‖b‖) k)
        (pow_le_pow_left₀ (norm_nonneg b) (le_max_right ‖a‖ ‖b‖) (n - 1 - k))
        (by positivity) (by positivity)).trans_eq (by rw [← pow_add, hadd])
    rcases max_choice ‖a‖ ‖b‖ with h | h <;> rw [h] at hm
    · exact hm.trans (le_add_of_nonneg_right (by positivity))
    · exact hm.trans (le_add_of_nonneg_left (by positivity))
  rw [← geom_sum₂_mul, norm_mul]
  exact (mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm))
    (norm_nonneg _)).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)
/-- Pointwise close-region decomposition bound on `\|G(\theta)\|` (`energy.tex:83-91`). -/
theorem norm_energyDiffTorus_le_close {n : ℕ} (hn : 1 ≤ n) {θ : Fin 4 → ℝ}
    (hθ : θ ∈ closeRegion closeThreshold) :
    ‖energyDiffTorus n θ‖ ≤
      (n : ℝ) * ‖dominantEigenvalue (torusPoint θ) - baselineEval (torusPoint θ)‖ *
        (‖dominantEigenvalue (torusPoint θ)‖ ^ (n - 1) +
          ‖baselineEval (torusPoint θ)‖ ^ (n - 1)) + 3 * (5 : ℝ) ^ n := by
  rw [show energyDiffTorus n θ =
    (dominantEigenvalue (torusPoint θ) ^ n - baselineEval (torusPoint θ) ^ n) +
      (((collisionMatrixFin4 (torusPoint θ)) ^ n).trace - dominantEigenvalue (torusPoint θ) ^ n)
    by rw [energyDiffTorus_def]; ring]
  exact (norm_add_le _ _).trans (add_le_add (norm_pow_sub_pow_le hn _ _)
    (norm_trace_collisionMatrixFin4_pow_sub_dominantEigenvalue_pow_le
      (torusPoint_mem_polydiskNhd_of_mem_closeRegion hθ) n))
/-- **Claim 6.4 (`\label{clm:cent-behavior}`, `energy.tex:97-114`)**: fourth-order cancellation,
baseline Gaussian decay on `[-\pi, \pi]^4`, and dominant Gaussian decay on `\Theta_{close}`. -/
theorem central_behavior :
    ∃ C > 0, ∃ c > 0,
      (∀ θ ∈ closeRegion closeThreshold,
        ‖dominantEigenvalue (torusPoint θ) - baselineEval (torusPoint θ)‖ ≤
          C * thetaNormSq θ ^ 2) ∧
      (∀ θ ∈ torusCube,
        ‖baselineEval (torusPoint θ)‖ ≤ 8 * Real.exp (-thetaNormSq θ / Real.pi ^ 2)) ∧
      (∀ θ ∈ closeRegion closeThreshold,
        ‖dominantEigenvalue (torusPoint θ)‖ ≤ 8 * Real.exp (-c * thetaNormSq θ)) := by
  have hpart1 : ∀ θ ∈ closeRegion closeThreshold,
      ‖dominantEigenvalue (torusPoint θ) - baselineEval (torusPoint θ)‖ ≤
        errorFactorBound * thetaNormSq θ ^ 2 := fun θ hθ ↦ by
    have hu := torusPoint_mem_polydiskNhd_of_mem_closeRegion hθ
    rw [dominantEigenvalue_sub_baselineEval_eq_prod_mul hu, norm_mul, norm_prod, mul_comm]
    refine mul_le_mul (norm_dominantErrorFactor_le hu) ?_
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) errorFactorBound_pos.le
    refine (?_ : (∏ j : Fin 4, ‖1 - torusPoint θ j‖) ≤ ∏ j : Fin 4, |θ j|).trans (by
      rw [Fin.prod_univ_four, thetaNormSq_apply, Fin.sum_univ_four]
      have h01 : 2 * (|θ 0| * |θ 1|) ≤ θ 0 ^ 2 + θ 1 ^ 2 := by
        nlinarith [sq_nonneg (|θ 0| - |θ 1|), sq_abs (θ 0), sq_abs (θ 1)]
      have h23 : 2 * (|θ 2| * |θ 3|) ≤ θ 2 ^ 2 + θ 3 ^ 2 := by
        nlinarith [sq_nonneg (|θ 2| - |θ 3|), sq_abs (θ 2), sq_abs (θ 3)]
      have := mul_le_mul h01 h23 (by positivity) (by positivity)
      nlinarith [sq_nonneg ((θ 0 ^ 2 + θ 1 ^ 2) - (θ 2 ^ 2 + θ 3 ^ 2)),
        show 0 ≤ |θ 0| * |θ 1| * |θ 2| * |θ 3| by positivity])
    gcongr with j; rw [torusPoint_apply]; exact norm_one_sub_exp_I_mul_le (θ j)
  refine ⟨errorFactorBound, errorFactorBound_pos, 1 / (2 * Real.pi ^ 2),
    by have := Real.pi_pos; positivity, hpart1, fun _ hθ ↦ norm_baselineEval_torusPoint_le hθ, ?_⟩
  intro θ hθ; set S := thetaNormSq θ; have hS_nn : 0 ≤ S := thetaNormSq_nonneg θ
  have hS_le : S ≤ 4 * closeThreshold ^ 2 := by
    calc S = ∑ j : Fin 4, (θ j) ^ 2 := thetaNormSq_apply θ
      _ ≤ ∑ _ : Fin 4, closeThreshold ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [← sq_abs (θ j)]; exact pow_le_pow_left₀ (abs_nonneg _) (hθ.2 j) 2
      _ = 4 * closeThreshold ^ 2 := by simp
  have hτ_sq : closeThreshold ^ 2 ≤ closeThreshold := by
    nlinarith [closeThreshold_pos, closeThreshold_le_one]
  have hτ_eb : closeThreshold ≤ 1 / (2 * Real.pi ^ 2 * errorFactorBound) := min_le_right _ _
  have h1 : S ≤ 2 / (Real.pi ^ 2 * errorFactorBound) := by
    linarith [show 4 * (1 / (2 * Real.pi ^ 2 * errorFactorBound)) =
      2 / (Real.pi ^ 2 * errorFactorBound) by ring]
  have h2 : errorFactorBound * S ≤ 2 / Real.pi ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos Real.pi_pos)]
    linarith [(le_div_iff₀ (mul_pos (sq_pos_of_pos Real.pi_pos) errorFactorBound_pos)).mp h1]
  have hS_eb : errorFactorBound * S ^ 2 ≤ (2 / Real.pi ^ 2) * S := by
    simpa only [mul_assoc, sq] using mul_le_mul_of_nonneg_right h2 hS_nn
  set u := S / (2 * Real.pi ^ 2); have hu_nn : 0 ≤ u := div_nonneg hS_nn (by positivity)
  have h2u_le : 2 * u ≤ 1 / 2 := by
    rw [show 2 * u = S / Real.pi ^ 2 by simp [u]; ring, div_le_iff₀ (sq_pos_of_pos Real.pi_pos)]
    nlinarith [Real.pi_gt_three, hS_le, closeThreshold_pos, closeThreshold_le_one]
  have hexp1 : 1 / 2 ≤ Real.exp (-(2 * u)) :=
    (by linarith : (1 / 2 : ℝ) ≤ -(2 * u) + 1).trans (Real.add_one_le_exp (-(2 * u)))
  have hgap : (2 / Real.pi ^ 2) * S ≤
      8 * Real.exp (-(1 / (2 * Real.pi ^ 2)) * S) - 8 * Real.exp (-S / Real.pi ^ 2) := by
    rw [show -(1 / (2 * Real.pi ^ 2)) * S = -(2 * u) + u by simp [u]; ring,
      show -S / Real.pi ^ 2 = -(2 * u) by simp [u]; ring, Real.exp_add]
    have := mul_le_mul hexp1 (by linarith [Real.add_one_le_exp u] : u ≤ Real.exp u - 1)
      hu_nn (Real.exp_pos _).le
    linarith [show 4 * u = (2 / Real.pi ^ 2) * S by simp [u]; ring]
  have htri : ‖dominantEigenvalue (torusPoint θ)‖ ≤ ‖baselineEval (torusPoint θ)‖ +
      ‖dominantEigenvalue (torusPoint θ) - baselineEval (torusPoint θ)‖ := by
    simpa only [add_sub_cancel] using norm_add_le (baselineEval (torusPoint θ))
      (dominantEigenvalue (torusPoint θ) - baselineEval (torusPoint θ))
  linarith [hpart1 θ hθ, norm_baselineEval_torusPoint_le hθ.1]

/-! ### 5. Irreducibility of `B(1)`, Frobenius--Wielandt rigidity, and Claim 6.5 -/

/-- Strict positivity of every entry of `A^2 = B(1, 1, 1, 1)^2` (`energy.tex:336`). -/
theorem collisionMatrixFin4_one_sq_pos (i j : Fin 4) :
    0 < ((collisionMatrixFin4 (fun _ : Fin 4 ↦ (1 : ℝ))) ^ 2) i j := by
  rw [collisionMatrixFin4_one_eq_of, sq, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [oneEntry] <;> norm_num
/-- Irreducibility of the baseline nonnegative matrix `A = B(1, 1, 1, 1)`. -/
theorem isIrreducible_collisionMatrixFin4_one :
    (collisionMatrixFin4 (fun _ : Fin 4 ↦ (1 : ℝ))).IsIrreducible :=
  (Matrix.isIrreducible_iff_exists_pow_pos fun i j ↦ by
    rw [collisionMatrixFin4_one_eq_of]; fin_cases i <;> fin_cases j <;> simp [oneEntry]).mpr
    fun i j ↦ ⟨2, by omega, collisionMatrixFin4_one_sq_pos i j⟩
/-- The Perron root `\rho(A)` of `A = B(1, 1, 1, 1)` equals `8` (`energy.tex:339`). -/
theorem perronRoot_collisionMatrixFin4_one :
    (collisionMatrixFin4 (fun _ : Fin 4 ↦ (1 : ℝ))).perronRoot = 8 := by
  refine Matrix.perronRoot_eq_of_isIrreducible_mulVec isIrreducible_collisionMatrixFin4_one
    (by norm_num : (0 : ℝ) ≤ 8) (u := fun _ : Fin 4 ↦ (1 : ℝ)) (fun _ ↦ one_pos) ?_
  rw [collisionMatrixFin4_one_eq_of]; ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, oneEntry] <;> norm_num
private lemma norm_collisionMatrixFin4_entry_le_one {u : Fin 4 → ℂ}
    (hu : ∀ k : Fin 4, ‖u k‖ = 1) (i j : Fin 4) :
    ‖collisionMatrixFin4 u i j‖ ≤ collisionMatrixFin4 (fun _ : Fin 4 ↦ (1 : ℝ)) i j := by
  rw [collisionMatrixFin4_apply, collisionGenMatrix_apply, collisionMatrixFin4_apply,
    collisionGenMatrix_apply]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun t _ ↦ ?_))
  split_ifs <;> simp [hu]
/-- Entrywise Frobenius--Wielandt upper bound `\rho(B(u)) \le 8` on `(S^1)^4`. -/
theorem spectralRadius_collisionMatrixFin4_le_eight {u : Fin 4 → ℂ}
    (hu : ∀ j : Fin 4, ‖u j‖ = 1) :
    (spectralRadius ℂ (collisionMatrixFin4 u)).toReal ≤ 8 :=
  (isIrreducible_collisionMatrixFin4_one.toReal_spectralRadius_le_perronRoot
    (norm_collisionMatrixFin4_entry_le_one hu)).trans_eq perronRoot_collisionMatrixFin4_one
private lemma mul_star_unit {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
private lemma eq_of_unit_norm_add_eq_two {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hsum : ‖z + w‖ = 2) : z = w := by
  have hpar : ‖z + w‖ ^ 2 + ‖z - w‖ ^ 2 = 2 * (‖z‖ ^ 2 + ‖w‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im]; ring
  rw [hz, hw, hsum] at hpar
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖z - w‖])))
private lemma eq_one_of_unit_norm_four_mul_add_one {w : ℂ} (hw : ‖w‖ = 1)
    (h5 : ‖4 * w + 1‖ = 5) : w = 1 := by
  have h1 : w.re * w.re + w.im * w.im = 1 := by
    simpa [Complex.normSq_apply] using (Complex.normSq_eq_norm_sq w).trans (by rw [hw]; norm_num)
  have h2 : (4 * w.re + 1) * (4 * w.re + 1) + (4 * w.im) * (4 * w.im) = 25 := by
    simpa [Complex.normSq_apply] using
      (Complex.normSq_eq_norm_sq (4 * w + 1)).trans (by rw [h5]; norm_num)
  exact Complex.ext (by simp [show w.re = 1 by linarith])
    (by simp [mul_self_eq_zero.mp (by nlinarith : w.im * w.im = 0)])
/-- **Pointwise Frobenius--Wielandt rigidity on `(S^1)^4` (`energy.tex:342-371`)**: for every
`u \in (S^1)^4` with `u \ne (1, 1, 1, 1)`, `\rho(B(u)) < 8`. -/
theorem spectralRadius_collisionMatrixFin4_lt_eight_of_ne_one {u : Fin 4 → ℂ}
    (hu : ∀ j : Fin 4, ‖u j‖ = 1) (hne : u ≠ fun _ : Fin 4 ↦ 1) :
    (spectralRadius ℂ (collisionMatrixFin4 u)).toReal < 8 := by
  refine lt_of_le_of_ne (spectralRadius_collisionMatrixFin4_le_eight hu) fun heq ↦ hne ?_
  set A := collisionMatrixFin4 (fun _ : Fin 4 ↦ (1 : ℝ))
  have hA_of : A = Matrix.of oneEntry := collisionMatrixFin4_one_eq_of
  obtain ⟨φ, d, hd, _, hd_inv, hB⟩ :=
    isIrreducible_collisionMatrixFin4_one.exists_diagonal_unitary_of_toReal_spectralRadius_eq
      (norm_collisionMatrixFin4_entry_le_one hu) (heq.trans perronRoot_collisionMatrixFin4_one.symm)
  rw [hd_inv] at hB; set ω := Complex.exp (Complex.I * (φ : ℂ))
  have hω : ‖ω‖ = 1 := Complex.norm_exp_I_mul_ofReal φ
  have hent (i j : Fin 4) : collisionMatrixFin4 u i j = ω * d i * (A i j : ℂ) * star (d j) := by
    have hij := congrFun (congrFun hB i) j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.map_apply, Pi.star_apply] at hij; exact hij.trans (by ring)
  have hnorm_eq (i j : Fin 4) : ‖collisionMatrixFin4 u i j‖ = A i j := by
    have hnn : 0 ≤ A i j := by
      rw [hA_of]; fin_cases i <;> fin_cases j <;> simp [oneEntry]
    rw [hent i j, norm_mul, norm_mul, norm_mul, hω, hd i, norm_star, hd j, Complex.norm_real,
      Real.norm_of_nonneg hnn]; ring
  have hM (i j : Fin 4) :
      explicitEntry u i j = ω * d i * (oneEntry (R := ℝ) i j : ℂ) * star (d j) := by
    have h := hent i j; rw [collisionMatrixFin4_eq_of, hA_of] at h
    simpa only [Matrix.of_apply] using h
  have hN (i j : Fin 4) : ‖explicitEntry u i j‖ = oneEntry (R := ℝ) i j := by
    have h := hnorm_eq i j; rw [collisionMatrixFin4_eq_of, hA_of] at h
    simpa only [Matrix.of_apply] using h
  have hu01 : u 0 = u 1 := eq_of_unit_norm_add_eq_two (hu 0) (hu 1)
    (by simpa [explicitEntry, oneEntry] using hN 1 0)
  have hu23 : u 2 = u 3 := eq_of_unit_norm_add_eq_two (hu 2) (hu 3)
    (by simpa [explicitEntry, oneEntry] using hN 2 0)
  have hu02 : u 0 * u 2 = 1 := eq_one_of_unit_norm_four_mul_add_one
    (by rw [norm_mul, hu 0, hu 2, mul_one]) (by
      have h00 := hN 0 0; simp only [explicitEntry, oneEntry, ← hu01, ← hu23] at h00
      rwa [show (u 0 + u 0) * (u 2 + u 2) + 1 = 4 * (u 0 * u 2) + 1 by ring] at h00)
  have he03 : (1 : ℂ) = ω * d 0 * star (d 3) := by
    have h := hM 0 3; simp only [explicitEntry, oneEntry, ← hu01, ← hu23] at h
    rw [show (u 0 * u 0) * (u 2 * u 2) = (u 0 * u 2) ^ 2 by ring, hu02, one_pow] at h
    push_cast at h; linear_combination h
  have he30 : (1 : ℂ) = ω * d 3 * star (d 0) := by
    have h := hM 3 0; simp only [explicitEntry, oneEntry] at h
    push_cast at h; linear_combination h
  have hω2 : ω ^ 2 = 1 := by
    calc ω ^ 2 = ω ^ 2 * (d 0 * star (d 0)) * (d 3 * star (d 3)) := by
          rw [mul_star_unit (hd 0), mul_star_unit (hd 3), mul_one, mul_one]
      _ = (ω * d 0 * star (d 3)) * (ω * d 3 * star (d 0)) := by ring
      _ = 1 := by rw [← he03, ← he30, mul_one]
  have he01 : u 2 ^ 2 = ω * d 0 * star (d 1) := by
    have h := hM 0 1; simp only [explicitEntry, oneEntry, ← hu23] at h
    rw [← sq] at h; push_cast at h; linear_combination h
  have he10 : 2 * u 0 = 2 * ω * d 1 * star (d 0) := by
    have h := hM 1 0; simp only [explicitEntry, oneEntry, ← hu01] at h
    push_cast at h; linear_combination h
  have hu2 : u 2 = 1 := mul_left_cancel₀ (two_ne_zero' ℂ) <| by
    calc 2 * u 2 = (u 0 * u 2) * (2 * u 2) := by rw [hu02, one_mul]
      _ = u 2 ^ 2 * (2 * u 0) := by ring
      _ = (ω * d 0 * star (d 1)) * (2 * ω * d 1 * star (d 0)) := by rw [he01, he10]
      _ = 2 * ω ^ 2 * (d 0 * star (d 0)) * (d 1 * star (d 1)) := by ring
      _ = 2 * 1 := by rw [hω2, mul_star_unit (hd 0), mul_star_unit (hd 1)]; ring
  have hu0 : u 0 = 1 := by simpa [hu2] using hu02
  ext j; fin_cases j <;> simp [hu01.symm, hu0, hu23.symm, hu2]
private lemma torusPoint_ne_one_of_abs_pos {θ : Fin 4 → ℝ} (hθ : θ ∈ torusCube) {j : Fin 4}
    (hj : 0 < |θ j|) : torusPoint θ ≠ fun _ : Fin 4 ↦ 1 := fun heq ↦ by
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (by simpa [torusPoint_apply] using congrFun heq j)
  have hre : θ j = (m : ℝ) * (2 * Real.pi) := by
    exact_mod_cast (mul_left_cancel₀ Complex.I_ne_zero (by linear_combination hm) :
      (θ j : ℂ) = m * (2 * Real.pi))
  have hm0 : m = 0 := by
    by_contra hne; have habs : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have hb := abs_le.mpr (hθ j)
    rw [hre, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hb; nlinarith [Real.pi_pos]
  simp [hm0] at hre; simp [hre] at hj
/-- **Claim 6.5 (`\label{clm:small-faraway}`, `energy.tex:151-156`, `372-383`)**: for `\tau > 0`,
there is `c > 0` with `\rho(B(e^{i\theta})) \le 8 \exp(-c)` on `\Theta_{\mathrm{far}}(\tau)`. -/
theorem small_faraway {τ : ℝ} (hτ : 0 < τ) :
    ∃ c > 0, ∀ θ ∈ farRegion τ,
      (spectralRadius ℂ (collisionMatrixFin4 (torusPoint θ))).toReal ≤ 8 * Real.exp (-c) := by
  let S : Set (Fin 4 → ℝ) := torusCube ∩ ⋃ j : Fin 4, {θ : Fin 4 → ℝ | τ ≤ |θ j|}
  have hsub : farRegion τ ⊆ S := fun θ hθ ↦
    let ⟨hc, j, hj⟩ := mem_farRegion_iff_exists.mp hθ; ⟨hc, Set.mem_iUnion.mpr ⟨j, hj.le⟩⟩
  rcases S.eq_empty_or_nonempty with hEmpty | hNe
  · exact ⟨1, one_pos, fun θ hθ ↦ False.elim (Set.notMem_empty θ (hEmpty ▸ hsub hθ))⟩
  · have hcomp_cube : IsCompact torusCube := by
      rw [show torusCube = Set.univ.pi (fun _ : Fin 4 ↦ Set.Icc (-Real.pi) Real.pi) by
        ext θ; rw [mem_torusCube_iff, Set.mem_univ_pi]]
      exact isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hcomp : IsCompact S := hcomp_cube.inter_right
      (isClosed_iUnion_of_finite fun j ↦ isClosed_le continuous_const (continuous_apply j).abs)
    let f (θ : Fin 4 → ℝ) := (spectralRadius ℂ (collisionMatrixFin4 (torusPoint θ))).toReal
    have hf_cont : Continuous f := Continuous.toReal_spectralRadius_matrix
      (continuous_pi fun i ↦ continuous_pi fun j ↦
        (continuous_iff_continuousAt.mpr fun u ↦
          (analyticAt_collisionMatrixFin4_entry i j u).continuousAt).comp
          (continuous_pi fun k ↦ by
            rw [show (fun θ : Fin 4 → ℝ ↦ torusPoint θ k) =
              fun θ ↦ Complex.exp (Complex.I * (θ k : ℂ)) from funext (torusPoint_apply · k)]
            fun_prop))
    obtain ⟨θ₀, hθ₀S, hmax⟩ := hcomp.exists_isMaxOn hNe hf_cont.continuousOn
    obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp hθ₀S.2
    have hlt8 : f θ₀ < 8 := spectralRadius_collisionMatrixFin4_lt_eight_of_ne_one
      (fun k ↦ by rw [torusPoint_apply]; exact Complex.norm_exp_I_mul_ofReal (θ₀ k))
      (torusPoint_ne_one_of_abs_pos hθ₀S.1 (lt_of_lt_of_le hτ hj₀))
    let m : ℝ := max (f θ₀) 1; have hm_pos : 0 < m := lt_of_lt_of_le one_pos (le_max_right _ _)
    refine ⟨Real.log (8 / m), Real.log_pos ((one_lt_div hm_pos).mpr (max_lt hlt8 (by norm_num))),
      fun θ hθ ↦ ?_⟩
    rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hm_pos),
      show (8 : ℝ) * (8 / m)⁻¹ = m by field_simp [hm_pos.ne']]
    exact (hmax (hsub hθ)).trans (le_max_left _ _)
/-- Spectral-radius trace bound `\|\mathrm{tr}(M^n)\| \le 4 \rho(M)^n` for `4 \times 4`
matrices (`energy.tex:160-165`). -/
theorem norm_trace_pow_le_four_mul_spectralRadius_pow (M : Matrix (Fin 4) (Fin 4) ℂ) (n : ℕ) :
    ‖(M ^ n).trace‖ ≤ 4 * ((spectralRadius ℂ M).toReal) ^ n := by
  have htr : (M ^ n).trace = (M.charpoly.roots.map (· ^ n)).sum := by
    simpa using Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits M.charpoly)
      (Polynomial.X ^ n : ℂ[X])
  obtain ⟨γ, _, hγ_norm, hρ_eq⟩ := Matrix.exists_mem_spectrum_norm_eq_toReal_spectralRadius M
  have hcard : (M.charpoly.roots.map (· ^ n)).card = 4 := by
    rw [Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim]
    simp
  rw [htr]; simpa [hcard] using norm_multiset_sum_le_card_mul (M.charpoly.roots.map (· ^ n))
    (B := ((spectralRadius ℂ M).toReal) ^ n) fun w hw ↦ by
      rcases Multiset.mem_map.mp hw with ⟨μ, hμ, rfl⟩
      have hspec : μ ∈ spectrum ℂ M := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
        ((Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero).mp hμ)
      have h1 : ENNReal.ofReal ‖μ‖ ≤ spectralRadius ℂ M := by
        rw [spectralRadius_eq_of_unital]
        exact le_iSup₂_of_le μ hspec (by rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm])
      rw [hρ_eq] at h1; rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg μ)
        (((ENNReal.ofReal_le_ofReal_iff (norm_nonneg γ)).mp h1).trans_eq hγ_norm) n

end Papers.arxiv_2609_08056
