module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferhat Sindy, Annalisa Buffa, Marco
   Picasso, "A Recovery-Based Error Indicator for Finite Difference Methods", arXiv:2601.11308,
   https://arxiv.org/abs/2601.11308, DOI: https://doi.org/10.1007/s10915-026-03514-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.GradientRecovery.TensorLagrange
public import PaperLib.NumericalAnalysis.FiniteElement.GradientRecovery.ErrorIndicator
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Taylor
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Statement Clarifications and Sharpness Examples (`arXiv:2601.11308`)

Formalizes concrete mathematical examples and companion repaired estimates on canonical Euclidean
and Hilbert–Sobolev spaces clarifying four statement hypotheses and normalization conventions in
`arXiv:2601.11308`, proved under standard Lean axioms:

1. **Full-grid vs. interior-only nodal accuracy in 2D Poisson interpolation**: bounding nodal
   errors only at interior points `1 ≤ i, j ≤ N` while `u_h` sums over `0 ≤ i, j ≤ N + 1` admits
   boundary perturbations with `|0 - u_h|_{H^1((0, 1)^2)} = √(N + 1) → ∞`, whereas full-grid
   accuracy over `0 ≤ i, j ≤ N + 1` yields the `O(h^r)` discrete `H^1` perturbation bound.
2. **Space-time aspect-ratio coupling in 3D wave interpolation**: on `Ω = (0, 1)^2 × (0, 1)` with
   `h = max(r / (N_x + 1), r T / (N_t + 1))`, sending `N_t → ∞` at fixed `N_x` keeps
   `h = 1 / (N_x + 1)` constant while an alternating temporal perturbation of amplitude
   `(1 / (N_x + 1))^2` gives `|0 - u_h|_{H^1(Ω)} = (N_t + 1) / (N_x + 1)^2 → ∞`, illustrating
   the role of bounded space-time aspect ratio (such as CFL-coupled refinement).
3. **Factor `12` in the fourth-order 2D negative Laplacian stencil**: dividing the five-point
   numerator by `(1 / (N + 1))^2` gives `-24 ≠ -2 = -Δ(x_1^2)` for all `1 < i, j < N` (`N ≥ 4`),
   whereas dividing by `12 * (1 / (N + 1))^2` reproduces `-2` and achieves `O((1 / (N + 1))^4)`
   consistency on `C^6` functions.
4. **Norm-homogeneity in consistency**: scaling `u_λ(x) = λ x_1^{r + 2}` in
   `W^{r + 2, ∞}((0, 1)^2)` shows the consistency constant `C` in
   `‖∇u - G_h I_h^r u‖ ≤ C h^{r + 1}` depends on `u` (alongside `|Ω|^{1/2}`), while on any
   bounded box `openBox a b`, `cartesianMeshSize_le_boxMeshSize` provides the automatic uniform
   mesh bound `h ≤ boxMeshSize a b`.

## Main declarations

* Boundary nodal accuracy: `leftBoundaryPerturbation2D`, `leftBoundaryWkp2D`,
  `gradientErrorNorm_leftBoundaryWkp2D`, `poisson_interior_only_nodal_accuracy_counterexample`,
  `poisson_discrete_perturbation_of_full_grid_accuracy`.
* Space-time aspect ratio: `waveMesh3D`, `waveAlternatingPerturbation`, `waveAlternatingWkp`,
  `cartesianMeshSize_waveMesh3D`, `gradientErrorNorm_waveAlternatingWkp`,
  `wave_inverse_ineq_without_aspect_ratio_counterexample`,
  `wave_uncoupled_refinement_counterexample`.
* Fourth-order 2D stencil: `fdGridPoint2D`, `printedFourthOrderNegLaplacian2D`,
  `correctedFourthOrderNegLaplacian2D`, `quadTestFun2D`,
  `printedFourthOrderNegLaplacian2D_quadTestFun2D`,
  `correctedFourthOrderNegLaplacian2D_quadTestFun2D`,
  `correctedFourthOrderNegLaplacian2D_consistency`.
* Norm-homogeneity & bounded mesh diameter: `nodalRecoveryToLp`, `monomialTestWkpTop`,
  `monomialTestWkpH1`, `consistency_constant_not_uniform_in_u_counterexample`,
  `cartesianMeshSize_le_boxMeshSize`.

## Source correspondence

* `ex_article.tex` (`arXiv:2601.11308`):
  - `\label{thm:convergence_bounds}` (`ex_article.tex:194-233`): Section 1 declarations.
  - `\label{thm:convergence_bounds_wave}` (`ex_article.tex:277-302`): Section 2 declarations.
  - `\label{subsection:Poisson_Problem}` (`ex_article.tex:374-376`): Section 3 declarations.
  - `\label{eq:consistency}` (`ex_article.tex:115-118`): Section 4.

## Formalization Notes

1. `\ref{thm:convergence_bounds}` (`ex_article.tex:197-200`, `225-226`): nodal error maximum is
   written over `1 ≤ i, j ≤ N` rather than the full grid `0 ≤ i, j ≤ N + 1`.
2. `\ref{thm:convergence_bounds_wave}` (`ex_article.tex:277-299`): space-time inverse inequality
   implicitly requires bounded space-time aspect ratio `h ≤ γ min(r/(N_x+1), rT/(N_t+1))`.
3. `\ref{subsection:Poisson_Problem}` (`ex_article.tex:374-376`): fourth-order 2D Laplacian
   display omits the factor `12` in both denominators `12 (1 / (N + 1))^2`.
4. Subsection `2.1` (`ex_article.tex:115-118`): `\eqref{eq:consistency}` leaves implicit the
   `|u|_{W^{r+2, ∞}(Ω)}` (and `|Ω|^{1/2}`) scaling factors.
-/

public section
noncomputable section
namespace Papers.arxiv_2601_11308

open MeasureTheory Set Filter TopologicalSpace FiniteElement InnerProductSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace Laplacian Polynomial

/-! ### 1. Boundary Nodal Accuracy in 2D Poisson Finite Difference Interpolation -/

section BoundaryNodalAccuracy

private def finTwoProdEquiv (α : Type*) : (α × α) ≃ (Fin 2 → α) where
  toFun p k := match k with | 0 => p.1 | 1 => p.2
  invFun f := (f 0, f 1)
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv f := by funext k; fin_cases k <;> rfl

private lemma eval_refLagrangePoly_one_zero (t : ℝ) :
    (refLagrangePoly 1 0).eval t = 1 - t := by
  have hdeg : (1 - Polynomial.X : ℝ[X]) ∈ Polynomial.degreeLE ℝ 1 :=
    Polynomial.mem_degreeLE.mpr ((Polynomial.degree_sub_le 1 Polynomial.X).trans (by simp))
  have hrep := refLagrangePoly_reproduce (r := 1) hdeg t
  rw [Fin.sum_univ_succ, Fin.sum_univ_one] at hrep
  have h1 : Fin.succ (0 : Fin 1) = Fin.last 1 := rfl
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, refNode1D_zero, h1,
    refNode1D_last le_rfl] at hrep
  linarith

private lemma eval_refLagrangePoly_one_last (t : ℝ) :
    (refLagrangePoly 1 (Fin.last 1)).eval t = t := by
  have hsum := sum_eval_refLagrangePoly 1 t
  rw [Fin.sum_univ_succ, Fin.sum_univ_one, eval_refLagrangePoly_one_zero] at hsum
  have h1 : Fin.succ (0 : Fin 1) = Fin.last 1 := rfl
  rw [← h1]; linarith

private lemma gradient_affine_coord {d : ℕ} (k : Fin d) (α β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun z : EuclideanSpace ℝ (Fin d) ↦ α + β * z k) x =
      WithLp.toLp 2 (Pi.single k β) := by
  have hf : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ α + β * z k)
      (β • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) k) x := by
    simpa using ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) k).hasFDerivAt (x := x)).const_mul β
      |>.const_add α
  apply ext_inner_right ℝ; intro y
  rw [hf.hasGradientAt.gradient, InnerProductSpace.toDual_symm_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp [EuclideanSpace.proj, Pi.single_apply, mul_comm]

private lemma sobolevSeminorm_one_affine {d : ℕ} (U : Opens (EuclideanSpace ℝ (Fin d))) {V : ℝ}
    (hV : 0 ≤ V) (hvol : volume (U : Set (EuclideanSpace ℝ (Fin d))) = ENNReal.ofReal V)
    (k : Fin d) (α β : ℝ) (u : TauCeti.Wkp volume U 2 1)
    (hu : (TauCeti.Wkp.value 1 u : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))] fun z ↦ α + β * z k) :
    sobolevSeminorm U 1 1 le_rfl u ^ 2 = β ^ 2 * V := by
  have hcd : ContDiffOn ℝ ((0 : ℕ) + 1) (fun z : EuclideanSpace ℝ (Fin d) ↦ α + β * z k) U :=
    (contDiff_const.add
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) k).contDiff)).contDiffOn
  have hae := TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 u hcd hu
  rw [sobolevSeminorm_succ_order, lowerOrderN_self,
    ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
  have hnorm : ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))),
      ‖TauCeti.Wkp.iteratedGradient 0 u x‖ ^ 2 = β ^ 2 := by
    filter_upwards [hae] with x hx
    rw [hx, TauCeti.iteratedGradientChain_zero, gradient_affine_coord, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_eq_single k]
    · simp [Real.norm_eq_abs, sq_abs]
    · intro i _ hik; simp [Pi.single_eq_of_ne hik]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [integral_congr_ae hnorm, integral_const, measureReal_restrict_apply_univ, measureReal_def,
    hvol, ENNReal.toReal_ofReal hV, smul_eq_mul, mul_comm]

/-- Nodal array on the `(N + 2) × (N + 2)` grid of `(0, 1)^2` equal to `1` on `i = 0` and `0`
elsewhere. -/
def leftBoundaryPerturbation2D (N : ℕ) (ν : CartesianNodeIdx (fun _ : Fin 2 ↦ N + 1) 1) : ℝ :=
  if (ν 0).1 = 0 then 1 else 0

@[simp] theorem leftBoundaryPerturbation2D_apply (N : ℕ)
    (ν : CartesianNodeIdx (fun _ : Fin 2 ↦ N + 1) 1) :
    leftBoundaryPerturbation2D N ν = if (ν 0).1 = 0 then 1 else 0 := by rfl

/-- Bilinear `Q_1` element in `W^{1, 2}((0, 1)^2)` interpolating
`leftBoundaryPerturbation2D N`. -/
def leftBoundaryWkp2D (N : ℕ) :
    TauCeti.Wkp volume (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)) 2 1 :=
  tensorLagrangeToWkp 0 1 (fun _ ↦ N + 1) 1 (fun _ ↦ zero_lt_one) (fun _ ↦ Nat.le_add_left 1 N)
    le_rfl (leftBoundaryPerturbation2D N)

theorem leftBoundaryWkp2D_def (N : ℕ) :
    leftBoundaryWkp2D N = tensorLagrangeToWkp 0 1 (fun _ ↦ N + 1) 1 (fun _ ↦ zero_lt_one)
      (fun _ ↦ Nat.le_add_left 1 N) le_rfl (leftBoundaryPerturbation2D N) := by rfl

private lemma tensorLagrangeFun_leftBoundaryPerturbation2D (N : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    tensorLagrangeFun 0 1 (fun _ : Fin 2 ↦ N + 1) 1 (leftBoundaryPerturbation2D N) x =
      globalLagrange1D 0 1 (N + 1) 1 0 (x 0) := by
  rw [tensorLagrangeFun_apply, ← (finTwoProdEquiv (Fin (1 * (N + 1) + 1))).sum_comp,
    Fintype.sum_prod_type]
  have hsum1 := sum_globalLagrange1D zero_lt_one (Nat.le_add_left 1 N) le_rfl (x 1)
  have hterm : ∀ i j : Fin (1 * (N + 1) + 1),
      leftBoundaryPerturbation2D N (finTwoProdEquiv _ (i, j)) *
        tensorLagrangeBasis 0 1 (fun _ ↦ N + 1) 1 (finTwoProdEquiv _ (i, j)) x =
      (if i = 0 then globalLagrange1D 0 1 (N + 1) 1 0 (x 0) else 0) *
        globalLagrange1D 0 1 (N + 1) 1 j (x 1) := fun i j ↦ by
    rw [leftBoundaryPerturbation2D_apply, tensorLagrangeBasis_apply, Fin.prod_univ_two]
    dsimp [finTwoProdEquiv]
    by_cases hi : i = 0
    · subst hi; simp
    · simp [hi, show i.1 ≠ 0 from fun h ↦ hi (Fin.ext h)]
  simp_rw [hterm, ← Finset.mul_sum, hsum1, mul_one]; simp

/-- Exact `H^1((0, 1)^2)` gradient error `√(N + 1)` of `leftBoundaryWkp2D N` against `0`. -/
theorem gradientErrorNorm_leftBoundaryWkp2D (N : ℕ) :
    gradientErrorNorm (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)) 0 (leftBoundaryWkp2D N) =
      √(N + 1 : ℝ) := by
  let a : Fin 2 → ℝ := 0; let b : Fin 2 → ℝ := 1; let M : Fin 2 → ℕ := fun _ ↦ N + 1
  have hab : ∀ k : Fin 2, a k < b k := fun _ ↦ zero_lt_one
  have hM : ∀ k : Fin 2, 1 ≤ M k := fun _ ↦ Nat.le_add_left 1 N
  have hsq : gradientErrorNorm (openBox a b) 0 (leftBoundaryWkp2D N) ^ 2 = (N + 1 : ℝ) := by
    rw [gradientErrorNorm_comm, gradientErrorNorm_def, sub_zero,
      sobolevSeminorm_sq_eq_sum_meshCell hab hM 1 1 le_rfl (leftBoundaryWkp2D N)]
    have hcell : ∀ α : CartesianCellIdx M,
        sobolevSeminorm (meshCell a b M α) 1 1 le_rfl
          (TauCeti.Wkp.restrictL (meshCell_le hab α) 1 (leftBoundaryWkp2D N)) ^ 2 =
          if α 0 = 0 then 1 else 0 := fun α ↦ by
      have hle : ∀ k : Fin 2, cellLower a b M α k ≤ cellUpper a b M α k := fun k ↦ by
        rw [cellLower_apply, cellUpper_apply]
        exact (strictMono_coarseKnot1D (hab k) (M k) (α k).castSucc_lt_succ).le
      have hvol : volume (meshCell a b M α : Set (EuclideanSpace ℝ (Fin 2))) =
          ENNReal.ofReal ((1 / (N + 1 : ℝ)) ^ 2) := by
        rw [meshCell_def, volume_openBox_of_le hle, Fin.prod_univ_two, cellUpper_sub_cellLower,
          cellUpper_sub_cellLower]; simp [a, b, M, sq]
      have hva : (TauCeti.Wkp.value 1
            (TauCeti.Wkp.restrictL (meshCell_le hab α) 1 (leftBoundaryWkp2D N)) :
            EuclideanSpace ℝ (Fin 2) → ℝ)
          =ᵐ[volume.restrict (meshCell a b M α : Set (EuclideanSpace ℝ (Fin 2)))]
          fun x ↦ if α 0 = 0 then 1 + (-(N + 1 : ℝ)) * x 0 else 0 + 0 * x 0 := by
        filter_upwards [
          TauCeti.Wkp.value_restrictL_ae (meshCell_le hab α) 1 (leftBoundaryWkp2D N),
          ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr (meshCell_le hab α))
            (value_tensorLagrangeToWkp_ae hab hM le_rfl (leftBoundaryPerturbation2D N)),
          ae_restrict_mem (meshCell a b M α).isOpen.measurableSet] with x h1 h2 hx
        rw [h1, leftBoundaryWkp2D_def, h2, tensorLagrangeFun_leftBoundaryPerturbation2D]
        have hm := (mem_meshCell_iff.mp hx) 0; rw [cellLower_apply, cellUpper_apply] at hm
        rw [globalLagrange1D_eq_on_cell zero_lt_one (Nat.le_add_left 1 N) le_rfl (α 0) 0
          ⟨hm.1.le, hm.2.le⟩]
        by_cases hα0 : α 0 = 0
        · have hc : 1 * (α 0).1 ≤ (0 : Fin (1 * (N + 1) + 1)).1 ∧
              (0 : Fin (1 * (N + 1) + 1)).1 ≤ 1 * ((α 0).1 + 1) := by simp [hα0]
          have hidx : ∀ (v : ℕ) (hlt : v < 2), v = 0 → (⟨v, hlt⟩ : Fin 2) = 0 :=
            fun _ _ hv ↦ Fin.ext hv
          rw [dite_eq_left_of_eq_true (eq_true hc), ite_eq_left_iff.mpr fun h ↦ absurd hα0 h,
            hidx _ _ (by simp), eval_refLagrangePoly_one_zero, hα0, Fin.castSucc_zero,
            coarseKnot1D_zero, sub_zero, sub_zero, one_div, div_inv_eq_mul]; push_cast; ring
        · have hv0 : (α 0).1 ≠ 0 := fun hv ↦ hα0 (Fin.ext hv)
          have hnot : ¬ (1 * (α 0).1 ≤ (0 : Fin (1 * (N + 1) + 1)).1 ∧
              (0 : Fin (1 * (N + 1) + 1)).1 ≤ 1 * ((α 0).1 + 1)) := by simp [hv0]
          rw [dite_eq_right_of_eq_false (eq_false hnot),
            ite_eq_right_iff.mpr fun h ↦ absurd h hα0]; ring
      by_cases hα0 : α 0 = 0
      · simp only [hα0, ↓reduceIte] at hva ⊢
        rw [sobolevSeminorm_one_affine (meshCell a b M α) (by positivity) hvol 0 1 (-(N + 1 : ℝ))
          _ hva]
        have hN0 : (N + 1 : ℝ) ≠ 0 := by positivity
        field_simp [hN0]
      · simp only [hα0, ↓reduceIte] at hva ⊢
        rw [sobolevSeminorm_one_affine (meshCell a b M α) (by positivity) hvol 0 0 0 _ hva]; ring
    simp_rw [hcell]
    change (∑ α : Fin 2 → Fin (N + 1), if α 0 = 0 then (1 : ℝ) else 0) = (N : ℝ) + 1
    rw [← (finTwoProdEquiv (Fin (N + 1))).sum_comp, Fintype.sum_prod_type]
    have hfst : ∀ i j : Fin (N + 1),
        (if finTwoProdEquiv (Fin (N + 1)) (i, j) 0 = 0 then (1 : ℝ) else 0) =
          if i = 0 then 1 else 0 := fun _ _ ↦ rfl
    simp [hfst]
  rw [← Real.sqrt_sq (gradientErrorNorm_nonneg _ _ _), hsq]

private lemma cartesianMeshSize_uniform_unitCube {d : ℕ} (hd : 0 < d) (M : ℕ) :
    cartesianMeshSize (0 : Fin d → ℝ) (1 : Fin d → ℝ) (fun _ ↦ M) = 1 / (M : ℝ) := by
  rw [cartesianMeshSize_def, boxMeshSize_def]; split_ifs with h
  · exact le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ by simp) (le_trans (by simp [one_div])
      (Finset.le_sup' (fun k : Fin d ↦ ((1 : Fin d → ℝ) k - (0 : Fin d → ℝ) k) / (M : ℝ) - 0)
        (Finset.mem_univ ⟨0, hd⟩)))
  · exact absurd ⟨⟨0, hd⟩, Finset.mem_univ _⟩ h

/-- Sharpness of full-grid nodal accuracy on `Ω = (0, 1)^2` (`r = 1`): `u = 0` solves `-Δu = 0`
with `u = 0` on `∂Ω` and `leftBoundaryPerturbation2D N` has zero interior error (`1 ≤ i, j ≤ N`),
yet `gradientErrorNorm Ω 0 (leftBoundaryWkp2D N) → ∞` and exceeds `C * h ^ 1` for all `C > 0`. -/
theorem poisson_interior_only_nodal_accuracy_counterexample :
    let Ω := openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)
    let u_exact : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    (∀ x ∈ Ω, -(Δ u_exact x) = 0) ∧
      (∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))), u_exact x = 0) ∧
      (∀ (N : ℕ) (C₁ : ℝ), 0 ≤ C₁ → ∀ ν : CartesianNodeIdx (fun _ : Fin 2 ↦ N + 1) 1,
        (∀ k : Fin 2, 1 ≤ (ν k).1 ∧ (ν k).1 ≤ N) →
          |leftBoundaryPerturbation2D N ν - u_exact (cartesianNode 0 1 (fun _ ↦ N + 1) 1 ν)| ≤
            C₁ * (1 / (N + 1 : ℝ)) ^ (1 + 1)) ∧
      Tendsto (fun N : ℕ ↦ gradientErrorNorm Ω 0 (leftBoundaryWkp2D N)) atTop atTop ∧
      ∀ C > 0, ∃ N : ℕ, 1 ≤ N ∧
        C * (cartesianMeshSize (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) (fun _ ↦ N + 1)) ^ (1 : ℕ) <
          gradientErrorNorm Ω 0 (leftBoundaryWkp2D N) := by
  intro Ω u_exact; refine ⟨fun x _ ↦ ?_, fun _ _ ↦ rfl, ?_, ?_, ?_⟩
  · have h0 : Laplacian.laplacian u_exact = 0 :=
      InnerProductSpace.laplacian_const (E := EuclideanSpace ℝ (Fin 2)) (c := (0 : ℝ))
    change -(Laplacian.laplacian u_exact x) = 0; rw [h0]; simp
  · intro N C₁ hC₁ ν hν; have h0 : (ν 0).1 ≠ 0 := by have := (hν 0).1; omega
    rw [leftBoundaryPerturbation2D_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h0]
    dsimp [u_exact]; rw [sub_zero, abs_zero]; positivity
  · rw [show (fun N ↦ gradientErrorNorm Ω 0 (leftBoundaryWkp2D N)) = fun N : ℕ ↦ √((N : ℝ) + 1)
      from funext gradientErrorNorm_leftBoundaryWkp2D]
    exact Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  · intro C _hC; let N : ℕ := Nat.ceil C + 1; refine ⟨N, by omega, ?_⟩
    rw [cartesianMeshSize_uniform_unitCube (by decide) (N + 1), pow_one,
      gradientErrorNorm_leftBoundaryWkp2D, Nat.cast_add, Nat.cast_one]
    have hN_gt : C < (N : ℝ) + 1 := by dsimp [N]; push_cast; linarith [Nat.le_ceil C]
    have hN1 : (1 : ℝ) < (N : ℝ) + 1 := by
      dsimp [N]; push_cast; linarith [Nat.zero_le (Nat.ceil C)]
    have h1 : C * (1 / ((N : ℝ) + 1)) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]; exact hN_gt
    have hs : 1 < √((N : ℝ) + 1) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by rw [Real.sqrt_one]; exact hN1)
    exact h1.trans hs

/-- Repaired discrete `H^1` perturbation estimate on `(0, 1)^2`: order-`(r + 1)` nodal accuracy
across all Cartesian grid nodes `0 ≤ i, j ≤ r * M` implies `|I_h^r u - u_h|_{H^1(Ω)} ≤ C * h ^ r`
with `C` independent of `M`. -/
theorem poisson_discrete_perturbation_of_full_grid_accuracy {r : ℕ} (hr : 1 ≤ r) {C₁ : ℝ}
    (hC₁ : 0 ≤ C₁) :
    ∃ C > 0, ∀ (M : ℕ) (hM : 1 ≤ M) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
      (u_fd : CartesianNodeIdx (fun _ : Fin 2 ↦ M) r → ℝ),
      (∀ ν, |u_fd ν - u (cartesianNode 0 1 (fun _ ↦ M) r ν)| ≤
        C₁ * (1 / ((r * M : ℕ) : ℝ)) ^ (r + 1)) →
      gradientErrorNorm (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ))
        (tensorLagrangeToWkp 0 1 (fun _ ↦ M) r (fun _ ↦ zero_lt_one) (fun _ ↦ hM) hr
          (fun ν ↦ u (cartesianNode 0 1 (fun _ ↦ M) r ν)))
        (tensorLagrangeToWkp 0 1 (fun _ ↦ M) r (fun _ ↦ zero_lt_one) (fun _ ↦ hM) hr u_fd) ≤
        C * (cartesianMeshSize (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) (fun _ ↦ M)) ^ r := by
  obtain ⟨C_inv, hC_inv, hinv⟩ :=
    exists_tensorLagrange_inverse_ineq_const (d := 2) (by decide) hr (le_rfl : (1 : ℝ) ≤ 1)
  let C : ℝ := C_inv * (refLebesgueConst r) ^ 2 * (C₁ + 1)
  refine ⟨C, by have := refLebesgueConst_pos r; positivity, fun M hM u u_fd hnodal ↦ ?_⟩
  let hab : ∀ k : Fin 2, (0 : Fin 2 → ℝ) k < (1 : Fin 2 → ℝ) k := fun _ ↦ zero_lt_one
  let hMv : ∀ k : Fin 2, 1 ≤ (fun _ : Fin 2 ↦ M) k := fun _ ↦ hM
  have hmesh := cartesianMeshSize_uniform_unitCube (d := 2) (by decide) M
  have hγ : HasBoundedAspectRatio (fun _ : Fin 2 ↦ (0 : ℝ))
      (fun k : Fin 2 ↦ ((1 : Fin 2 → ℝ) k - (0 : Fin 2 → ℝ) k) / (M : ℝ)) 1 := by
    rw [hasBoundedAspectRatio_iff, ← cartesianMeshSize_def, hmesh]
    exact ⟨zero_lt_one, fun _ ↦ by simp only [Pi.one_apply, Pi.zero_apply, sub_zero]; positivity,
      fun _ ↦ by simp⟩
  let dc : CartesianNodeIdx (fun _ : Fin 2 ↦ M) r → ℝ :=
    fun ν ↦ u (cartesianNode 0 1 (fun _ ↦ M) r ν) - u_fd ν
  have hdc : ∀ ν, |dc ν| ≤ (C₁ + 1) * (1 / (M : ℝ)) ^ (r + 1) := fun ν ↦ by
    have h1 : |dc ν| ≤ C₁ * (1 / ((r * M : ℕ) : ℝ)) ^ (r + 1) := by
      simpa only [dc, abs_sub_comm] using hnodal ν
    have hdiv : 1 / ((r * M : ℕ) : ℝ) ≤ 1 / (M : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.le_mul_of_pos_left M hr)
    exact h1.trans (mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) hdiv (r + 1))
      (by positivity) (by positivity))
  rw [gradientErrorNorm_def, ← map_sub]
  have hL2 := sobolevSeminorm_zero_tensorLagrangeToWkp_le hab hMv hr dc hdc
  simp only [Pi.one_apply, Pi.zero_apply, sub_zero, Finset.prod_const_one, Real.one_rpow,
    mul_one] at hL2
  calc sobolevSeminorm (openBox 0 1) 1 1 le_rfl
          (tensorLagrangeToWkp 0 1 (fun _ ↦ M) r hab hMv hr dc)
      ≤ C_inv * (cartesianMeshSize 0 1 (fun _ ↦ M))⁻¹ *
          (refLebesgueConst r ^ 2 * ((C₁ + 1) * (1 / (M : ℝ)) ^ (r + 1))) :=
        (hinv 0 1 (fun _ ↦ M) hab hMv hγ dc).trans
          (mul_le_mul_of_nonneg_left hL2 (by rw [hmesh]; positivity))
    _ = C * (cartesianMeshSize 0 1 (fun _ ↦ M)) ^ r := by
        rw [hmesh, pow_succ (1 / (M : ℝ)) r, one_div, inv_inv]
        have hM0 : (M : ℝ) ≠ 0 := by positivity
        dsimp [C]; field_simp [hM0]

end BoundaryNodalAccuracy

/-! ### 2. Space-Time Aspect-Ratio Coupling in 3D Wave Finite Difference Interpolation -/

section SpaceTimeAspectRatio

/-- Space-time cell-count vector `![N_x + 1, N_x + 1, N_t + 1]` on `(0, 1)^2 × (0, 1)`. -/
def waveMesh3D (N_x N_t : ℕ) : Fin 3 → ℕ := ![N_x + 1, N_x + 1, N_t + 1]

@[simp] theorem waveMesh3D_zero (N_x N_t : ℕ) : waveMesh3D N_x N_t 0 = N_x + 1 := by rfl
@[simp] theorem waveMesh3D_one (N_x N_t : ℕ) : waveMesh3D N_x N_t 1 = N_x + 1 := by rfl
@[simp] theorem waveMesh3D_two (N_x N_t : ℕ) : waveMesh3D N_x N_t 2 = N_t + 1 := by rfl

/-- On `(0, 1)^2 × (0, 1)` with `N_x ≤ N_t`, `cartesianMeshSize` equals `1 / (N_x + 1)`. -/
theorem cartesianMeshSize_waveMesh3D {N_x N_t : ℕ} (hNt : N_x ≤ N_t) :
    cartesianMeshSize (0 : Fin 3 → ℝ) (1 : Fin 3 → ℝ) (waveMesh3D N_x N_t) =
      1 / (N_x + 1 : ℝ) := by
  rw [cartesianMeshSize_def, boxMeshSize_def]; split_ifs with h
  · refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ ?_) (le_trans (by simp [one_div])
      (Finset.le_sup' (fun k : Fin 3 ↦
        ((1 : Fin 3 → ℝ) k - (0 : Fin 3 → ℝ) k) / (waveMesh3D N_x N_t k : ℝ) - 0)
        (Finset.mem_univ 0)))
    fin_cases k
    · simp
    · simp
    · change (1 - 0) / ((N_t + 1 : ℕ) : ℝ) - 0 ≤ 1 / (N_x + 1 : ℝ)
      simp only [sub_zero, Nat.cast_add, Nat.cast_one]
      exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hNt 1)
  · exact absurd ⟨0, Finset.mem_univ _⟩ h

/-- Alternating temporal perturbation equal to `(1 / (N_x + 1))^2` for odd `n` and `0` for even
`n`. -/
def waveAlternatingPerturbation (N_x N_t : ℕ) (ν : CartesianNodeIdx (waveMesh3D N_x N_t) 1) : ℝ :=
  if (ν 2).1 % 2 = 1 then (1 / (N_x + 1 : ℝ)) ^ 2 else 0

@[simp] theorem waveAlternatingPerturbation_apply (N_x N_t : ℕ)
    (ν : CartesianNodeIdx (waveMesh3D N_x N_t) 1) :
    waveAlternatingPerturbation N_x N_t ν =
      if (ν 2).1 % 2 = 1 then (1 / (N_x + 1 : ℝ)) ^ 2 else 0 := by rfl

/-- Trilinear `Q_1` space-time element in `W^{1, 2}((0, 1)^3)` interpolating
`waveAlternatingPerturbation N_x N_t`. -/
def waveAlternatingWkp (N_x N_t : ℕ) :
    TauCeti.Wkp volume (openBox (0 : Fin 3 → ℝ) (1 : Fin 3 → ℝ)) 2 1 :=
  tensorLagrangeToWkp 0 1 (waveMesh3D N_x N_t) 1 (fun _ ↦ zero_lt_one)
    (fun k ↦ by fin_cases k <;> simp) le_rfl (waveAlternatingPerturbation N_x N_t)

theorem waveAlternatingWkp_def (N_x N_t : ℕ) :
    waveAlternatingWkp N_x N_t = tensorLagrangeToWkp 0 1 (waveMesh3D N_x N_t) 1
      (fun _ ↦ zero_lt_one) (fun k ↦ by fin_cases k <;> simp) le_rfl
      (waveAlternatingPerturbation N_x N_t) := by rfl

private lemma waveAlternating_on_cell (N_x N_t : ℕ) (α : CartesianCellIdx (waveMesh3D N_x N_t))
    {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ meshCell (0 : Fin 3 → ℝ) (1 : Fin 3 → ℝ) (waveMesh3D N_x N_t) α) :
    tensorLagrangeFun 0 1 (waveMesh3D N_x N_t) 1 (waveAlternatingPerturbation N_x N_t) x =
      let δ := (1 / (N_x + 1 : ℝ)) ^ 2
      if (α 2).1 % 2 = 0 then -δ * ((α 2).1 : ℝ) + (δ * (N_t + 1 : ℝ)) * x 2
      else δ * (1 + ((α 2).1 : ℝ)) + (-(δ * (N_t + 1 : ℝ))) * x 2 := by
  let M₀ := waveMesh3D N_x N_t 0; let M₁ := waveMesh3D N_x N_t 1; let M₂ := waveMesh3D N_x N_t 2
  have hM₀ : 1 ≤ M₀ := by simp [M₀]
  have hM₁ : 1 ≤ M₁ := by simp [M₁]
  have hM₂ : 1 ≤ M₂ := by simp [M₂]
  have hM₂_cast : (M₂ : ℝ) = (N_t + 1 : ℝ) := by simp [M₂]
  let e : (Fin (1 * M₀ + 1) × Fin (1 * M₁ + 1) × Fin (1 * M₂ + 1)) ≃
      CartesianNodeIdx (waveMesh3D N_x N_t) 1 :=
    { toFun := fun p k ↦ match k with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
      invFun := fun ν ↦ (ν 0, ν 1, ν 2)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ν ↦ by funext k; fin_cases k <;> rfl }
  have h1d :
      tensorLagrangeFun 0 1 (waveMesh3D N_x N_t) 1 (waveAlternatingPerturbation N_x N_t) x =
      ∑ n : Fin (1 * M₂ + 1), (if n.1 % 2 = 1 then (1 / (N_x + 1 : ℝ)) ^ 2 else 0) *
        globalLagrange1D 0 1 M₂ 1 n (x 2) := by
    rw [tensorLagrangeFun_apply, ← e.sum_comp]; simp_rw [Fintype.sum_prod_type]
    have hx0 := sum_globalLagrange1D zero_lt_one hM₀ le_rfl (x 0)
    have hx1 := sum_globalLagrange1D zero_lt_one hM₁ le_rfl (x 1)
    have hterm : ∀ (i : Fin (1 * M₀ + 1)) (j : Fin (1 * M₁ + 1)) (n : Fin (1 * M₂ + 1)),
        waveAlternatingPerturbation N_x N_t (e (i, j, n)) *
          tensorLagrangeBasis 0 1 (waveMesh3D N_x N_t) 1 (e (i, j, n)) x =
        globalLagrange1D 0 1 M₀ 1 i (x 0) * (globalLagrange1D 0 1 M₁ 1 j (x 1) *
          ((if n.1 % 2 = 1 then (1 / (N_x + 1 : ℝ)) ^ 2 else 0) *
            globalLagrange1D 0 1 M₂ 1 n (x 2))) := fun i j n ↦ by
      rw [waveAlternatingPerturbation_apply, tensorLagrangeBasis_apply, Fin.prod_univ_three]
      dsimp [e, M₀, M₁, M₂]; ring
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, hx0, hx1, one_mul]
  rw [h1d]
  have hm := (mem_meshCell_iff.mp hx) 2; rw [cellLower_apply, cellUpper_apply] at hm
  have ht : x 2 ∈ Set.Icc (coarseKnot1D 0 1 M₂ (α 2).castSucc) (coarseKnot1D 0 1 M₂ (α 2).succ) :=
    ⟨hm.1.le, hm.2.le⟩
  let n₀ : Fin (1 * M₂ + 1) := ⟨(α 2).1, by have := (α 2).isLt; omega⟩
  let n₁ : Fin (1 * M₂ + 1) := ⟨(α 2).1 + 1, by have := (α 2).isLt; omega⟩
  have hne : n₀ ≠ n₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [n₀, n₁] at this; omega
  have hsub : ∑ n : Fin (1 * M₂ + 1), (if n.1 % 2 = 1 then (1 / (N_x + 1 : ℝ)) ^ 2 else 0) *
        globalLagrange1D 0 1 M₂ 1 n (x 2) =
      ∑ n ∈ ({n₀, n₁} : Finset (Fin (1 * M₂ + 1))),
        (if n.1 % 2 = 1 then (1 / (N_x + 1 : ℝ)) ^ 2 else 0) *
          globalLagrange1D 0 1 M₂ 1 n (x 2) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun n _ hn ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rw [globalLagrange1D_eq_on_cell zero_lt_one hM₂ le_rfl (α 2) n ht]
    have hnot : ¬ (1 * (α 2).1 ≤ n.1 ∧ n.1 ≤ 1 * ((α 2).1 + 1)) := fun h ↦ by
      rcases (by omega : n.1 = (α 2).1 ∨ n.1 = (α 2).1 + 1) with h0 | h1
      · exact hn.1 (Fin.ext h0)
      · exact hn.2 (Fin.ext h1)
    rw [dite_eq_right_of_eq_false (eq_false hnot), mul_zero]
  rw [hsub, Finset.sum_pair hne]; have hNt0 : (N_t + 1 : ℝ) ≠ 0 := by positivity
  have hg0 : globalLagrange1D 0 1 M₂ 1 n₀ (x 2) = 1 - ((N_t + 1 : ℝ) * x 2 - ((α 2).1 : ℝ)) := by
    rw [globalLagrange1D_eq_on_cell zero_lt_one hM₂ le_rfl (α 2) n₀ ht]
    have hc : 1 * (α 2).1 ≤ n₀.1 ∧ n₀.1 ≤ 1 * ((α 2).1 + 1) := by dsimp [n₀]; omega
    have hidx : ∀ (v : ℕ) (hlt : v < 2), v = 0 → (⟨v, hlt⟩ : Fin 2) = 0 := fun _ _ hv ↦ Fin.ext hv
    rw [dite_eq_left_of_eq_true (eq_true hc), hidx _ _ (by dsimp [n₀]; omega),
      eval_refLagrangePoly_one_zero, coarseKnot1D_apply, Fin.val_castSucc, hM₂_cast]
    field_simp [hNt0]; ring
  have hg1 : globalLagrange1D 0 1 M₂ 1 n₁ (x 2) = (N_t + 1 : ℝ) * x 2 - ((α 2).1 : ℝ) := by
    rw [globalLagrange1D_eq_on_cell zero_lt_one hM₂ le_rfl (α 2) n₁ ht]
    have hc : 1 * (α 2).1 ≤ n₁.1 ∧ n₁.1 ≤ 1 * ((α 2).1 + 1) := by dsimp [n₁]; omega
    have hidx : ∀ (v : ℕ) (hlt : v < 2), v = 1 → (⟨v, hlt⟩ : Fin 2) = Fin.last 1 :=
      fun _ _ hv ↦ Fin.ext hv
    rw [dite_eq_left_of_eq_true (eq_true hc), hidx _ _ (by dsimp [n₁]; omega),
      eval_refLagrangePoly_one_last, coarseKnot1D_apply, Fin.val_castSucc, hM₂_cast]
    field_simp [hNt0]; ring
  rw [hg0, hg1]; dsimp only [n₀, n₁]
  rcases Nat.mod_two_eq_zero_or_one (α 2).1 with he0 | he1
  · have he1' : ((α 2).1 + 1) % 2 = 1 := by omega
    simp only [he0, he1', ↓reduceIte, zero_ne_one]; ring
  · have he1' : ((α 2).1 + 1) % 2 = 0 := by omega
    simp only [he1, he1', ↓reduceIte, zero_ne_one, one_ne_zero]; ring

/-- Exact space-time `H^1((0, 1)^3)` gradient error `(N_t + 1) / (N_x + 1)^2` for
`waveAlternatingWkp N_x N_t`. -/
theorem gradientErrorNorm_waveAlternatingWkp (N_x N_t : ℕ) :
    gradientErrorNorm (openBox (0 : Fin 3 → ℝ) (1 : Fin 3 → ℝ)) 0 (waveAlternatingWkp N_x N_t) =
      (N_t + 1 : ℝ) / (N_x + 1 : ℝ) ^ 2 := by
  let a : Fin 3 → ℝ := 0; let b : Fin 3 → ℝ := 1; let M := waveMesh3D N_x N_t
  let δ : ℝ := (1 / (N_x + 1 : ℝ)) ^ 2
  have hab : ∀ k : Fin 3, a k < b k := fun _ ↦ zero_lt_one
  have hM : ∀ k : Fin 3, 1 ≤ M k := fun k ↦ by fin_cases k <;> simp [M]
  have hsq : gradientErrorNorm (openBox a b) 0 (waveAlternatingWkp N_x N_t) ^ 2 =
      ((N_t + 1 : ℝ) / (N_x + 1 : ℝ) ^ 2) ^ 2 := by
    rw [gradientErrorNorm_comm, gradientErrorNorm_def, sub_zero,
      sobolevSeminorm_sq_eq_sum_meshCell hab hM 1 1 le_rfl (waveAlternatingWkp N_x N_t)]
    have hcell : ∀ α : CartesianCellIdx M,
        sobolevSeminorm (meshCell a b M α) 1 1 le_rfl
          (TauCeti.Wkp.restrictL (meshCell_le hab α) 1 (waveAlternatingWkp N_x N_t)) ^ 2 =
          (δ * (N_t + 1 : ℝ)) ^ 2 *
            ((1 / (N_x + 1 : ℝ)) * (1 / (N_x + 1 : ℝ)) * (1 / (N_t + 1 : ℝ))) := fun α ↦ by
      have hle : ∀ k : Fin 3, cellLower a b M α k ≤ cellUpper a b M α k := fun k ↦ by
        rw [cellLower_apply, cellUpper_apply]
        exact (strictMono_coarseKnot1D (hab k) (M k) (α k).castSucc_lt_succ).le
      have hvol : volume (meshCell a b M α : Set (EuclideanSpace ℝ (Fin 3))) =
          ENNReal.ofReal ((1 / (N_x + 1 : ℝ)) * (1 / (N_x + 1 : ℝ)) * (1 / (N_t + 1 : ℝ))) := by
        rw [meshCell_def, volume_openBox_of_le hle, Fin.prod_univ_three, cellUpper_sub_cellLower,
          cellUpper_sub_cellLower, cellUpper_sub_cellLower]; simp [a, b, M, mul_assoc]
      have hva : (TauCeti.Wkp.value 1
            (TauCeti.Wkp.restrictL (meshCell_le hab α) 1 (waveAlternatingWkp N_x N_t)) :
            EuclideanSpace ℝ (Fin 3) → ℝ)
          =ᵐ[volume.restrict (meshCell a b M α : Set (EuclideanSpace ℝ (Fin 3)))]
          fun x ↦ if (α 2).1 % 2 = 0 then -δ * ((α 2).1 : ℝ) + (δ * (N_t + 1 : ℝ)) * x 2
          else δ * (1 + ((α 2).1 : ℝ)) + (-(δ * (N_t + 1 : ℝ))) * x 2 := by
        filter_upwards [TauCeti.Wkp.value_restrictL_ae (meshCell_le hab α) 1
            (waveAlternatingWkp N_x N_t),
          ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr (meshCell_le hab α))
            (value_tensorLagrangeToWkp_ae hab hM le_rfl (waveAlternatingPerturbation N_x N_t)),
          ae_restrict_mem (meshCell a b M α).isOpen.measurableSet] with x h1 h2 hx
        rw [h1, waveAlternatingWkp_def, h2, waveAlternating_on_cell N_x N_t α hx]
      by_cases hmod : (α 2).1 % 2 = 0
      · simp only [hmod, ↓reduceIte] at hva
        exact sobolevSeminorm_one_affine (meshCell a b M α) (by positivity) hvol 2
          (-δ * ((α 2).1 : ℝ)) (δ * (N_t + 1 : ℝ)) _ hva
      · simp only [hmod, ↓reduceIte] at hva
        rw [sobolevSeminorm_one_affine (meshCell a b M α) (by positivity) hvol 2
          (δ * (1 + ((α 2).1 : ℝ))) (-(δ * (N_t + 1 : ℝ))) _ hva, neg_sq]
    simp_rw [hcell, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fin.prod_univ_three]
    simp only [M, Fin.isValue, waveMesh3D_zero, waveMesh3D_one, waveMesh3D_two, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hNx0 : (N_x + 1 : ℝ) ≠ 0 := by positivity
    have hNt0 : (N_t + 1 : ℝ) ≠ 0 := by positivity
    dsimp [δ]; field_simp [hNx0, hNt0]
  rw [← Real.sqrt_sq (gradientErrorNorm_nonneg _ _ _), hsq, Real.sqrt_sq (by positivity)]

/-- Necessity of bounded space-time aspect ratio for the `H^1`–`L^2` inverse inequality on
`(0, 1)^2 × (0, 1)`: for any `N_x` and `C_inv > 0`, some `N_t ≥ N_x` exceeds
`C_inv * h⁻¹ * ‖v_h‖_{L^2(Ω)}`. -/
theorem wave_inverse_ineq_without_aspect_ratio_counterexample (N_x : ℕ) (C_inv : ℝ)
    (hC_inv : 0 < C_inv) :
    ∃ N_t : ℕ, N_x ≤ N_t ∧
      C_inv * (cartesianMeshSize (0 : Fin 3 → ℝ) (1 : Fin 3 → ℝ) (waveMesh3D N_x N_t))⁻¹ *
        sobolevSeminorm (openBox 0 1) 0 1 (Nat.zero_le 1) (waveAlternatingWkp N_x N_t) <
      sobolevSeminorm (openBox 0 1) 1 1 le_rfl (waveAlternatingWkp N_x N_t) := by
  let B : ℝ := C_inv * (refLebesgueConst 1) ^ 3 * (N_x + 1 : ℝ)
  let N_t : ℕ := max N_x (Nat.ceil B + 1); refine ⟨N_t, le_max_left _ _, ?_⟩
  have hNt_gt : B < (N_t + 1 : ℝ) := by
    have h1n : Nat.ceil B + 1 ≤ N_t := le_max_right _ _
    have h1 : (Nat.ceil B + 1 : ℝ) ≤ (N_t : ℝ) := by exact_mod_cast h1n
    linarith [Nat.le_ceil B]
  have hab : ∀ k : Fin 3, (0 : Fin 3 → ℝ) k < (1 : Fin 3 → ℝ) k := fun _ ↦ zero_lt_one
  have hM : ∀ k : Fin 3, 1 ≤ waveMesh3D N_x N_t k := fun k ↦ by fin_cases k <;> simp
  have hc_le : ∀ ν, |waveAlternatingPerturbation N_x N_t ν| ≤ (1 / (N_x + 1 : ℝ)) ^ 2 :=
    fun ν ↦ by
      rw [waveAlternatingPerturbation_apply]; split_ifs
      · rw [abs_of_pos (by positivity)]
      · rw [abs_zero]; positivity
  have hL2 := sobolevSeminorm_zero_tensorLagrangeToWkp_le hab hM le_rfl
    (waveAlternatingPerturbation N_x N_t) hc_le
  simp only [Pi.one_apply, Pi.zero_apply, sub_zero, Finset.prod_const_one, Real.one_rpow,
    mul_one] at hL2; rw [← waveAlternatingWkp_def] at hL2
  have hH1 : sobolevSeminorm (openBox (0 : Fin 3 → ℝ) (1 : Fin 3 → ℝ)) 1 1 le_rfl
      (waveAlternatingWkp N_x N_t) = (N_t + 1 : ℝ) / (N_x + 1 : ℝ) ^ 2 := by
    have := gradientErrorNorm_waveAlternatingWkp N_x N_t
    rwa [gradientErrorNorm_comm, gradientErrorNorm_def, sub_zero] at this
  rw [cartesianMeshSize_waveMesh3D (le_max_left _ _), one_div, inv_inv, hH1]
  have hNx0 : (N_x + 1 : ℝ) ≠ 0 := by positivity
  calc C_inv * (N_x + 1 : ℝ) * sobolevSeminorm (openBox 0 1) 0 1 (Nat.zero_le 1)
          (waveAlternatingWkp N_x N_t)
      ≤ C_inv * (N_x + 1 : ℝ) * (refLebesgueConst 1 ^ 3 * (1 / (N_x + 1 : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hL2 (by positivity)
    _ = B * (1 / (N_x + 1 : ℝ)) ^ 2 := by dsimp [B]; ring
    _ < (N_t + 1 : ℝ) * (1 / (N_x + 1 : ℝ)) ^ 2 := mul_lt_mul_of_pos_right hNt_gt (by positivity)
    _ = (N_t + 1 : ℝ) / (N_x + 1 : ℝ) ^ 2 := by field_simp [hNx0]

/-- Necessity of space-time aspect-ratio coupling on `Ω = (0, 1)^2 × (0, 1)` (`r = 1`): as
`N_t → ∞` at fixed `N_x`, `h = 1 / (N_x + 1)` is eventually constant and the order-`2` nodal bound
against `u = 0` holds, while `gradientErrorNorm Ω 0 (waveAlternatingWkp N_x N_t) → ∞`. -/
theorem wave_uncoupled_refinement_counterexample (N_x : ℕ) :
    let Ω := openBox (0 : Fin 3 → ℝ) (1 : Fin 3 → ℝ)
    (∀ N_t : ℕ, ∀ ν : CartesianNodeIdx (waveMesh3D N_x N_t) 1,
      |waveAlternatingPerturbation N_x N_t ν - 0| ≤
        1 * (1 / (N_x + 1 : ℝ)) ^ (1 + 1) + 1 * (1 / (N_t + 1 : ℝ)) ^ (1 + 1)) ∧
      (∀ᶠ N_t in atTop, cartesianMeshSize 0 1 (waveMesh3D N_x N_t) = 1 / (N_x + 1 : ℝ)) ∧
      Tendsto (fun N_t : ℕ ↦ gradientErrorNorm Ω 0 (waveAlternatingWkp N_x N_t)) atTop atTop ∧
      ∀ C > 0, ∃ N_t : ℕ, N_x ≤ N_t ∧
        C * (cartesianMeshSize 0 1 (waveMesh3D N_x N_t)) ^ (1 : ℕ) <
          gradientErrorNorm Ω 0 (waveAlternatingWkp N_x N_t) := by
  intro Ω; refine ⟨?_, ?_, ?_, ?_⟩
  · intro N_t ν; rw [sub_zero, waveAlternatingPerturbation_apply]
    have hnn : 0 ≤ (1 / (N_t + 1 : ℝ)) ^ 2 := by positivity
    split_ifs
    · rw [abs_of_pos (by positivity)]; linarith
    · rw [abs_zero]; positivity
  · filter_upwards [eventually_ge_atTop N_x] with N_t hNt; exact cartesianMeshSize_waveMesh3D hNt
  · have hfn : (fun N_t : ℕ ↦ gradientErrorNorm Ω 0 (waveAlternatingWkp N_x N_t)) =
        fun N_t : ℕ ↦ ((N_t : ℝ) + 1) * ((N_x + 1 : ℝ) ^ 2)⁻¹ := by
      ext N_t; rw [gradientErrorNorm_waveAlternatingWkp, div_eq_mul_inv]
    rw [hfn]
    exact (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).atTop_mul_const
      (inv_pos.mpr (by positivity))
  · intro C _hC; let N_t : ℕ := max N_x (Nat.ceil (C * (N_x + 1 : ℝ)) + 1)
    refine ⟨N_t, le_max_left _ _, ?_⟩
    rw [cartesianMeshSize_waveMesh3D (le_max_left _ _), pow_one,
      gradientErrorNorm_waveAlternatingWkp]
    have h1n : Nat.ceil (C * (N_x + 1 : ℝ)) + 1 ≤ N_t := le_max_right _ _
    have h1 : (Nat.ceil (C * (N_x + 1 : ℝ)) + 1 : ℝ) ≤ (N_t : ℝ) := by exact_mod_cast h1n
    have hlt : C * (N_x + 1 : ℝ) < (N_t + 1 : ℝ) := by linarith [Nat.le_ceil (C * (N_x + 1 : ℝ))]
    have hNx0 : 0 < (N_x + 1 : ℝ) := by positivity
    rw [mul_one_div, div_lt_div_iff₀ hNx0 (sq_pos_of_pos hNx0)]; nlinarith

end SpaceTimeAspectRatio

/-! ### 3. Denominator Factor `12` in the Fourth-Order 2D Laplacian Stencil -/

section FourthOrderLaplacianStencil

/-- Uniform 2D finite difference grid point `(i / (N + 1), j / (N + 1)) ∈ ℝ^2`. -/
def fdGridPoint2D (N i j : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(i : ℝ) / (N + 1 : ℝ), (j : ℝ) / (N + 1 : ℝ)]

theorem fdGridPoint2D_def (N i j : ℕ) :
    fdGridPoint2D N i j = WithLp.toLp 2 ![(i : ℝ) / (N + 1 : ℝ), (j : ℝ) / (N + 1 : ℝ)] := by rfl

@[simp] theorem fdGridPoint2D_zero (N i j : ℕ) :
    fdGridPoint2D N i j 0 = (i : ℝ) / (N + 1 : ℝ) := by rfl
@[simp] theorem fdGridPoint2D_one (N i j : ℕ) :
    fdGridPoint2D N i j 1 = (j : ℝ) / (N + 1 : ℝ) := by rfl

/-- Unnormalized five-point difference expression dividing by `(1 / (N + 1))^2`. -/
def printedFourthOrderNegLaplacian2D (N : ℕ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) (i j : ℕ) : ℝ :=
  let g := fun p q : ℕ ↦ u (fdGridPoint2D N p q)
  (g (i - 2) j - 16 * g (i - 1) j + 30 * g i j - 16 * g (i + 1) j + g (i + 2) j) /
      (1 / (N + 1 : ℝ)) ^ 2 +
    (g i (j - 2) - 16 * g i (j - 1) + 30 * g i j - 16 * g i (j + 1) + g i (j + 2)) /
      (1 / (N + 1 : ℝ)) ^ 2

theorem printedFourthOrderNegLaplacian2D_def (N : ℕ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (i j : ℕ) :
    printedFourthOrderNegLaplacian2D N u i j =
      (u (fdGridPoint2D N (i - 2) j) - 16 * u (fdGridPoint2D N (i - 1) j) +
          30 * u (fdGridPoint2D N i j) - 16 * u (fdGridPoint2D N (i + 1) j) +
          u (fdGridPoint2D N (i + 2) j)) / (1 / (N + 1 : ℝ)) ^ 2 +
        (u (fdGridPoint2D N i (j - 2)) - 16 * u (fdGridPoint2D N i (j - 1)) +
          30 * u (fdGridPoint2D N i j) - 16 * u (fdGridPoint2D N i (j + 1)) +
          u (fdGridPoint2D N i (j + 2))) / (1 / (N + 1 : ℝ)) ^ 2 := by rfl

/-- Normalized fourth-order five-point stencil dividing by `12 * (1 / (N + 1))^2`. -/
def correctedFourthOrderNegLaplacian2D (N : ℕ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) (i j : ℕ) : ℝ :=
  let g := fun p q : ℕ ↦ u (fdGridPoint2D N p q)
  (g (i - 2) j - 16 * g (i - 1) j + 30 * g i j - 16 * g (i + 1) j + g (i + 2) j) /
      (12 * (1 / (N + 1 : ℝ)) ^ 2) +
    (g i (j - 2) - 16 * g i (j - 1) + 30 * g i j - 16 * g i (j + 1) + g i (j + 2)) /
      (12 * (1 / (N + 1 : ℝ)) ^ 2)

theorem correctedFourthOrderNegLaplacian2D_def (N : ℕ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (i j : ℕ) :
    correctedFourthOrderNegLaplacian2D N u i j =
      (u (fdGridPoint2D N (i - 2) j) - 16 * u (fdGridPoint2D N (i - 1) j) +
          30 * u (fdGridPoint2D N i j) - 16 * u (fdGridPoint2D N (i + 1) j) +
          u (fdGridPoint2D N (i + 2) j)) / (12 * (1 / (N + 1 : ℝ)) ^ 2) +
        (u (fdGridPoint2D N i (j - 2)) - 16 * u (fdGridPoint2D N i (j - 1)) +
          30 * u (fdGridPoint2D N i j) - 16 * u (fdGridPoint2D N i (j + 1)) +
          u (fdGridPoint2D N i (j + 2))) / (12 * (1 / (N + 1 : ℝ)) ^ 2) := by rfl

/-- Smooth quadratic polynomial `u(x_1, x_2) = x_1^2` on `ℝ^2` satisfying `-Δu = -2`. -/
def quadTestFun2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (x 0) ^ 2

@[simp] theorem quadTestFun2D_apply (x : EuclideanSpace ℝ (Fin 2)) :
    quadTestFun2D x = (x 0) ^ 2 := by rfl

private lemma neg_laplacian_quadTestFun2D (x : EuclideanSpace ℝ (Fin 2)) :
    -(Δ quadTestFun2D x) = -2 := by
  let p₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ y 0
  have hp₀_cd : ContDiff ℝ 2 p₀ := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  have hmul : quadTestFun2D = fun y : EuclideanSpace ℝ (Fin 2) ↦ p₀ y * p₀ y := by
    ext y; simp [quadTestFun2D_apply, p₀, sq]
  have hp_lap : Δ p₀ x = 0 := by
    rw [TauCeti.laplacian_eq_traceL]
    have hf1 : fderiv ℝ p₀ = fun _ ↦ EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 := by
      ext y v; exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).fderiv ▸ rfl
    rw [hf1, (hasFDerivAt_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) x).fderiv, map_zero]
  have hp_grad : gradient p₀ x = WithLp.toLp 2 (Pi.single 0 1) := by
    simpa [p₀] using gradient_affine_coord (d := 2) 0 0 1 x
  rw [hmul, hp₀_cd.contDiffAt.laplacian_fun_mul hp₀_cd.contDiffAt, hp_lap, hp_grad,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp

/-- At every interior stencil point `1 < i, j < N` (`N ≥ 4`), `printedFourthOrderNegLaplacian2D`
evaluates identically to `-24 ≠ -2 = -Δ(x_1^2)`. -/
theorem printedFourthOrderNegLaplacian2D_quadTestFun2D {N i j : ℕ} (_hN : 4 ≤ N) (hi : 1 < i)
    (_hiN : i < N) (_hj : 1 < j) (_hjN : j < N) :
    printedFourthOrderNegLaplacian2D N quadTestFun2D i j = -24 ∧
      -(Δ quadTestFun2D (fdGridPoint2D N i j)) = -2 ∧
      printedFourthOrderNegLaplacian2D N quadTestFun2D i j ≠
        -(Δ quadTestFun2D (fdGridPoint2D N i j)) := by
  have hi2 : 2 ≤ i := by omega
  have hi1 : 1 ≤ i := by omega
  have hN0 : (N + 1 : ℝ) ≠ 0 := by positivity
  have heval : printedFourthOrderNegLaplacian2D N quadTestFun2D i j = -24 := by
    rw [printedFourthOrderNegLaplacian2D_def]
    simp only [quadTestFun2D_apply, fdGridPoint2D_zero, Nat.cast_sub hi2, Nat.cast_sub hi1,
      Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]; field_simp [hN0]; ring
  rw [heval, neg_laplacian_quadTestFun2D]; exact ⟨rfl, rfl, by norm_num⟩

/-- Dividing by `12 * (1 / (N + 1))^2` in `correctedFourthOrderNegLaplacian2D` reproduces
`-Δ(x_1^2) = -2` identically at every interior stencil point `1 < i, j < N`. -/
theorem correctedFourthOrderNegLaplacian2D_quadTestFun2D {N i j : ℕ} (_hN : 4 ≤ N) (hi : 1 < i)
    (_hiN : i < N) (_hj : 1 < j) (_hjN : j < N) :
    correctedFourthOrderNegLaplacian2D N quadTestFun2D i j = -2 ∧
      correctedFourthOrderNegLaplacian2D N quadTestFun2D i j =
        -(Δ quadTestFun2D (fdGridPoint2D N i j)) := by
  have hi2 : 2 ≤ i := by omega
  have hi1 : 1 ≤ i := by omega
  have hN0 : (N + 1 : ℝ) ≠ 0 := by positivity
  have heval : correctedFourthOrderNegLaplacian2D N quadTestFun2D i j = -2 := by
    rw [correctedFourthOrderNegLaplacian2D_def]
    simp only [quadTestFun2D_apply, fdGridPoint2D_zero, Nat.cast_sub hi2, Nat.cast_sub hi1,
      Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]; field_simp [hN0]; ring
  rw [heval, neg_laplacian_quadTestFun2D]; exact ⟨rfl, rfl⟩

private lemma fourthOrder1D_taylor_bound {g : ℝ → ℝ} (hg : ContDiff ℝ 6 g) {s τ M₆ : ℝ}
    (hτ : 0 < τ) (_hM₆ : 0 ≤ M₆)
    (hderiv6 : ∀ t ∈ Set.Icc (s - 2 * τ) (s + 2 * τ), |iteratedDeriv 6 g t| ≤ M₆) :
    |(g (s - 2 * τ) - 16 * g (s - τ) + 30 * g s - 16 * g (s + τ) + g (s + 2 * τ)) /
        (12 * τ ^ 2) - (-iteratedDeriv 2 g s)| ≤ (1 / 54 : ℝ) * M₆ * τ ^ 4 := by
  let P := fun δ : ℝ ↦
    ∑ k ∈ Finset.range 6, ((Nat.factorial k : ℝ)⁻¹ * δ ^ k) * iteratedDeriv k g s
  let R := fun δ : ℝ ↦ g (s + δ) - P δ
  have hpt : ∀ δ : ℝ, δ ≠ 0 → |δ| ≤ 2 * τ → |R δ| ≤ (M₆ / 720) * |δ| ^ 6 := fun δ hδ hδ_le ↦ by
    have hne : s ≠ s + δ := fun h ↦ hδ (by linarith)
    obtain ⟨ξ, hξ, hrem⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (n := 5) hne hg.contDiffOn
    have huIcc : uIcc s (s + δ) ⊆ Set.Icc (s - 2 * τ) (s + 2 * τ) := fun z hz ↦ by
      rw [uIcc] at hz; have h1 := abs_le.mp hδ_le
      exact ⟨(le_min (by linarith) (by linarith)).trans hz.1,
        hz.2.trans (max_le (by linarith) (by linarith))⟩
    have hudo : UniqueDiffOn ℝ (uIcc s (s + δ)) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [uIcc_of_le hlt.le]; exact uniqueDiffOn_Icc hlt
      · rw [uIcc_of_ge hgt.le]; exact uniqueDiffOn_Icc hgt
    have htaylor : taylorWithinEval g 5 (uIcc s (s + δ)) s (s + δ) = P δ := by
      rw [taylor_within_apply]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [iteratedDerivWithin_eq_iteratedDeriv hudo (hg.contDiffAt.of_le (by
        have := Finset.mem_range.mp hk; exact_mod_cast Nat.le_of_lt this)) left_mem_uIcc]
      simp [smul_eq_mul]
    rw [htaylor, add_sub_cancel_left] at hrem
    have hfac : |((5 + 1).factorial : ℝ)| = 720 := by norm_num
    dsimp only [R]; rw [hrem, abs_div, abs_mul, abs_pow, hfac]
    calc |iteratedDeriv (5 + 1) g ξ| * |δ| ^ (5 + 1) / 720
        ≤ M₆ * |δ| ^ 6 / 720 := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hderiv6 ξ (huIcc (Ioo_subset_Icc_self hξ)))
            (pow_nonneg (abs_nonneg _) 6)) (by norm_num)
      _ = (M₆ / 720) * |δ| ^ 6 := by ring
  have hP_comb : P (-2 * τ) - 16 * P (-τ) + 30 * g s - 16 * P τ + P (2 * τ) =
      -12 * τ ^ 2 * iteratedDeriv 2 g s := by
    dsimp only [P]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial]
    norm_num [iteratedDeriv_zero]; ring
  have hR_m2 := hpt (-2 * τ) (by linarith) (by rw [abs_of_neg (by linarith)]; linarith)
  have hR_m1 := hpt (-τ) (by linarith) (by rw [abs_of_neg (by linarith)]; linarith)
  have hR_p1 := hpt τ hτ.ne' (by rw [abs_of_pos hτ]; linarith)
  have hR_p2 := hpt (2 * τ) (by linarith) (by rw [abs_of_pos (by linarith)])
  have hg_eq : ∀ δ : ℝ, g (s + δ) = P δ + R δ := fun δ ↦ (add_sub_cancel _ _).symm
  rw [show s - 2 * τ = s + (-2 * τ) by ring, show s - τ = s + (-τ) by ring,
    hg_eq (-2 * τ), hg_eq (-τ), hg_eq τ, hg_eq (2 * τ)]
  have hnum_eq : P (-2 * τ) + R (-2 * τ) - 16 * (P (-τ) + R (-τ)) + 30 * g s -
      16 * (P τ + R τ) + (P (2 * τ) + R (2 * τ)) = (12 * τ ^ 2) * (-iteratedDeriv 2 g s) +
        (R (-2 * τ) - 16 * R (-τ) - 16 * R τ + R (2 * τ)) := by linarith [hP_comb]
  rw [hnum_eq, add_div, mul_div_cancel_left₀ _ (by positivity : (12 * τ ^ 2 : ℝ) ≠ 0),
    add_sub_cancel_left, abs_div, abs_of_pos (by positivity : 0 < 12 * τ ^ 2)]
  have habs_R : |R (-2 * τ) - 16 * R (-τ) - 16 * R τ + R (2 * τ)| ≤ (2 / 9 : ℝ) * M₆ * τ ^ 6 := by
    have htri1 := abs_add_le (R (-2 * τ) - 16 * R (-τ) - 16 * R τ) (R (2 * τ))
    have htri2 := abs_sub (R (-2 * τ) - 16 * R (-τ)) (16 * R τ)
    have htri3 := abs_sub (R (-2 * τ)) (16 * R (-τ))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)] at htri2 htri3
    rw [show |-2 * τ| = 2 * τ by rw [abs_of_neg (by linarith)]; ring] at hR_m2
    rw [show |-τ| = τ by rw [abs_of_neg (by linarith), neg_neg]] at hR_m1
    rw [abs_of_pos hτ] at hR_p1; rw [abs_of_pos (by linarith : 0 < 2 * τ)] at hR_p2; nlinarith
  calc |R (-2 * τ) - 16 * R (-τ) - 16 * R τ + R (2 * τ)| / (12 * τ ^ 2)
      ≤ ((2 / 9 : ℝ) * M₆ * τ ^ 6) / (12 * τ ^ 2) :=
        div_le_div_of_nonneg_right habs_R (by positivity)
    _ = (1 / 54 : ℝ) * M₆ * τ ^ 4 := by have hτ0 := hτ.ne'; field_simp [hτ0]; ring

private lemma line_slice_iteratedDeriv {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 6 u)
    (x : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) (m : ℕ) (hm : m ≤ 6) (t : ℝ) :
    iteratedDeriv m (fun s : ℝ ↦ u (x + (s - x k) • EuclideanSpace.basisFun (Fin 2) ℝ k)) t =
      iteratedFDeriv ℝ m u (x + (t - x k) • EuclideanSpace.basisFun (Fin 2) ℝ k)
        (fun _ : Fin m ↦ EuclideanSpace.basisFun (Fin 2) ℝ k) := by
  let v := EuclideanSpace.basisFun (Fin 2) ℝ k; let c₀ := x - x k • v
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
  have hpt : ∀ s : ℝ, L s + c₀ = x + (s - x k) • v := fun s ↦ by ext i; simp [L, c₀]; ring
  have hfn : (fun s : ℝ ↦ u (x + (s - x k) • v)) = (fun z ↦ u (z + c₀)) ∘ L := by
    ext s; simp [Function.comp_apply, hpt]
  have htr : ContDiff ℝ 6 (fun z ↦ u (z + c₀)) := hu.comp (contDiff_id.add contDiff_const)
  rw [hfn, iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_right htr t (by exact_mod_cast hm),
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_comp_add_right m c₀ (L t), hpt]
  congr 1; funext _; simp [L, v]

/-- Fourth-order truncation consistency of `correctedFourthOrderNegLaplacian2D` on `C^6` functions
at every interior stencil point `1 < i, j < N` (`N ≥ 4`). -/
theorem correctedFourthOrderNegLaplacian2D_consistency {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ 6 u) :
    ∃ C ≥ 0, ∀ {N i j : ℕ}, 4 ≤ N → 1 < i → i < N → 1 < j → j < N →
      |correctedFourthOrderNegLaplacian2D N u i j - (-(Δ u (fdGridPoint2D N i j)))| ≤
        C * (1 / (N + 1 : ℝ)) ^ 4 := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) :=
    closure (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set (EuclideanSpace ℝ (Fin 2)))
  have hK_ne : K.Nonempty :=
    ⟨WithLp.toLp 2 (fun _ ↦ 1 / 2), subset_closure (mem_openBox_iff.mpr fun _ ↦ by norm_num)⟩
  obtain ⟨y₀, _, hy₀⟩ := (isBounded_openBox 0 1).isCompact_closure.exists_isMaxOn hK_ne
    (hu.continuous_iteratedFDeriv (m := 6) (by norm_num)).norm.continuousOn
  let M₆ : ℝ := ‖iteratedFDeriv ℝ 6 u y₀‖
  refine ⟨(1 / 27 : ℝ) * M₆, by positivity, fun {N i j} _hN hi hiN hj hjN ↦ ?_⟩
  let τ : ℝ := 1 / (N + 1 : ℝ); have hτ : 0 < τ := by positivity
  let z := fdGridPoint2D N i j
  let g : Fin 2 → ℝ → ℝ := fun k s ↦ u (z + (s - z k) • EuclideanSpace.basisFun (Fin 2) ℝ k)
  have hg_cd : ∀ k, ContDiff ℝ 6 (g k) := fun k ↦
    hu.comp (contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const))
  have hslice : ∀ (k : Fin 2) (hlo : 2 ≤ if k = 0 then i else j)
      (hhi : (if k = 0 then i else j) + 2 ≤ N + 1) (t : ℝ),
      t ∈ Set.Icc (z k - 2 * τ) (z k + 2 * τ) → |iteratedDeriv 6 (g k) t| ≤ M₆ :=
    fun k hlo hhi t ht ↦ by
      rw [line_slice_iteratedDeriv hu z k 6 le_rfl t, ← Real.norm_eq_abs]
      let w := z + (t - z k) • EuclideanSpace.basisFun (Fin 2) ℝ k
      have hw : w ∈ K := by
        rw [show K = {y : EuclideanSpace ℝ (Fin 2) | ∀ l, y l ∈ Set.Icc (0 : ℝ) 1} from
          closure_openBox (fun _ ↦ zero_lt_one)]; intro l
        have hzk : z k = ((if k = 0 then i else j : ℕ) : ℝ) * τ := by
          fin_cases k <;> simp [z, τ, div_eq_mul_inv]
        have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := by
          have h1 : (2 : ℝ) ≤ ((if k = 0 then i else j : ℕ) : ℝ) := by exact_mod_cast hlo
          have h2 : ((if k = 0 then i else j : ℕ) : ℝ) + 2 ≤ (N + 1 : ℝ) := by exact_mod_cast hhi
          have hN_mul : (N + 1 : ℝ) * τ = 1 := mul_one_div_cancel (by positivity)
          exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
        by_cases hlk : l = k
        · subst hlk
          have hwl : w l = t := by fin_cases l <;> simp [w, EuclideanSpace.basisFun_apply]
          rwa [hwl]
        · have hwl : w l = z l := by
            fin_cases l <;> fin_cases k <;> simp_all [w, EuclideanSpace.basisFun_apply]
          rw [hwl]; fin_cases l
          · exact ⟨div_nonneg (Nat.cast_nonneg _) (by positivity),
              (div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : i ≤ N + 1))⟩
          · exact ⟨div_nonneg (Nat.cast_nonneg _) (by positivity),
              (div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : j ≤ N + 1))⟩
      have hle_op := (iteratedFDeriv ℝ 6 u w).le_opNorm
        (fun _ : Fin 6 ↦ EuclideanSpace.basisFun (Fin 2) ℝ k)
      have hn1 : (∏ _m : Fin 6, ‖EuclideanSpace.basisFun (Fin 2) ℝ k‖) = 1 := by simp
      rw [hn1, mul_one] at hle_op; exact hle_op.trans (hy₀ hw)
  have hb0 := fourthOrder1D_taylor_bound (hg_cd 0) hτ (norm_nonneg _)
    (hslice 0 (by simp; omega) (by simp; omega))
  have hb1 := fourthOrder1D_taylor_bound (hg_cd 1) hτ (norm_nonneg _)
    (hslice 1 (by simp; omega) (by simp; omega))
  have hi2 : 2 ≤ i := by omega
  have hi1 : 1 ≤ i := by omega
  have hj2 : 2 ≤ j := by omega
  have hj1 : 1 ≤ j := by omega
  have hsh0 : ∀ (p : ℕ) (r : ℝ), (p : ℝ) = (i : ℝ) + r →
      u (fdGridPoint2D N p j) = g 0 (z 0 + r * τ) := fun p r hp ↦ by
    dsimp [g]; congr 1; ext l; fin_cases l
    · simp [z, τ, hp, EuclideanSpace.basisFun_apply]; ring
    · simp [z, EuclideanSpace.basisFun_apply]
  have hsh1 : ∀ (q : ℕ) (r : ℝ), (q : ℝ) = (j : ℝ) + r →
      u (fdGridPoint2D N i q) = g 1 (z 1 + r * τ) := fun q r hq ↦ by
    dsimp [g]; congr 1; ext l; fin_cases l
    · simp [z, EuclideanSpace.basisFun_apply]
    · simp [z, τ, hq, EuclideanSpace.basisFun_apply]; ring
  have hs0 : u (fdGridPoint2D N (i - 2) j) - 16 * u (fdGridPoint2D N (i - 1) j) +
      30 * u (fdGridPoint2D N i j) - 16 * u (fdGridPoint2D N (i + 1) j) +
      u (fdGridPoint2D N (i + 2) j) = g 0 (z 0 - 2 * τ) - 16 * g 0 (z 0 - τ) + 30 * g 0 (z 0) -
        16 * g 0 (z 0 + τ) + g 0 (z 0 + 2 * τ) := by
    rw [hsh0 (i - 2) (-2) (by rw [Nat.cast_sub hi2]; ring),
      hsh0 (i - 1) (-1) (by rw [Nat.cast_sub hi1]; ring), hsh0 i 0 (by ring),
      hsh0 (i + 1) 1 (by push_cast; ring), hsh0 (i + 2) 2 (by push_cast; ring)]; ring_nf
  have hs1 : u (fdGridPoint2D N i (j - 2)) - 16 * u (fdGridPoint2D N i (j - 1)) +
      30 * u (fdGridPoint2D N i j) - 16 * u (fdGridPoint2D N i (j + 1)) +
      u (fdGridPoint2D N i (j + 2)) = g 1 (z 1 - 2 * τ) - 16 * g 1 (z 1 - τ) + 30 * g 1 (z 1) -
        16 * g 1 (z 1 + τ) + g 1 (z 1 + 2 * τ) := by
    rw [hsh1 (j - 2) (-2) (by rw [Nat.cast_sub hj2]; ring),
      hsh1 (j - 1) (-1) (by rw [Nat.cast_sub hj1]; ring), hsh1 j 0 (by ring),
      hsh1 (j + 1) 1 (by push_cast; ring), hsh1 (j + 2) 2 (by push_cast; ring)]; ring_nf
  have hlap : -(Δ u z) = (-iteratedDeriv 2 (g 0) (z 0)) + (-iteratedDeriv 2 (g 1) (z 1)) := by
    have hd0 := line_slice_iteratedDeriv hu z 0 2 (by decide) (z 0)
    have hd1 := line_slice_iteratedDeriv hu z 1 2 (by decide) (z 1)
    simp only [sub_self, zero_smul, add_zero] at hd0 hd1
    rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (f := u) (EuclideanSpace.basisFun (Fin 2) ℝ)) z]; dsimp only; rw [Fin.sum_univ_two]
    have hv : ∀ k : Fin 2,
        (![EuclideanSpace.basisFun (Fin 2) ℝ k, EuclideanSpace.basisFun (Fin 2) ℝ k] :
          Fin 2 → EuclideanSpace ℝ (Fin 2)) = fun _ ↦ EuclideanSpace.basisFun (Fin 2) ℝ k :=
      fun k ↦ by funext l; fin_cases l <;> rfl
    rw [hv 0, hv 1, ← hd0, ← hd1]; ring
  rw [correctedFourthOrderNegLaplacian2D_def, hs0, hs1]
  change |(_ / (12 * τ ^ 2) + _ / (12 * τ ^ 2)) - -(Δ u z)| ≤ _
  rw [hlap, show ∀ a₁ a₂ b₁ b₂ : ℝ, (a₁ + a₂) - (b₁ + b₂) = (a₁ - b₁) + (a₂ - b₂) from
    fun _ _ _ _ ↦ by ring]
  exact (abs_add_le _ _).trans (by linarith [hb0, hb1])

end FourthOrderLaplacianStencil

/-! ### 4. Norm-Homogeneity in Consistency and Bounded Mesh Diameter -/

section ConsistencyScalingAndMeshRegime

private def vecTensorLagrangeFun (M : Fin 2 → ℕ) (r : ℕ)
    (d_nodal : CartesianNodeIdx M r → Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  ∑ k : Fin 2, tensorLagrangeFun 0 1 M r (fun ν ↦ d_nodal ν k) x •
    EuclideanSpace.basisFun (Fin 2) ℝ k

private lemma memLp_vecTensorLagrangeFun (M : Fin 2 → ℕ) (r : ℕ) (hM : ∀ k, 1 ≤ M k) (hr : 1 ≤ r)
    (d_nodal : CartesianNodeIdx M r → Fin 2 → ℝ) :
    MemLp (vecTensorLagrangeFun M r d_nodal) 2
      (volume.restrict (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) :
        Set (EuclideanSpace ℝ (Fin 2)))) := by
  let Ω := openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)
  have hab : ∀ k : Fin 2, (0 : Fin 2 → ℝ) k < (1 : Fin 2 → ℝ) k := fun _ ↦ zero_lt_one
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isBounded_openBox 0 1).measure_lt_top⟩
  have hcont : Continuous (vecTensorLagrangeFun M r d_nodal) := by
    have hfn : vecTensorLagrangeFun M r d_nodal = fun x ↦
        tensorLagrangeFun 0 1 M r (fun ν ↦ d_nodal ν 0) x • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
          tensorLagrangeFun 0 1 M r (fun ν ↦ d_nodal ν 1) x •
            EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
      ext x i; simp [vecTensorLagrangeFun, Fin.sum_univ_two]
    obtain ⟨K₀, hK₀⟩ := exists_lipschitzWith_tensorLagrangeFun hab hM hr (fun ν ↦ d_nodal ν 0)
    obtain ⟨K₁, hK₁⟩ := exists_lipschitzWith_tensorLagrangeFun hab hM hr (fun ν ↦ d_nodal ν 1)
    rw [hfn]
    exact (hK₀.continuous.smul continuous_const).add (hK₁.continuous.smul continuous_const)
  refine MemLp.of_bound hcont.aestronglyMeasurable
    (∑ k : Fin 2, (refLebesgueConst r) ^ 2 * ∑ ν : CartesianNodeIdx M r, |d_nodal ν k|)
    (Filter.Eventually.of_forall fun x ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
  rw [norm_smul, Real.norm_eq_abs, OrthonormalBasis.norm_eq_one, mul_one]
  exact abs_tensorLagrangeFun_le hab hM hr (fun ν ↦ d_nodal ν k)
    (fun ν ↦ Finset.single_le_sum (f := fun μ ↦ |d_nodal μ k|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ ν)) x

/-- Linear embedding of `Q_r` vector nodal recovery maps `G_nodal` into `L^2((0, 1)^2; ℝ^2)`. -/
def nodalRecoveryToLp (M : Fin 2 → ℕ) (r : ℕ) (hM : ∀ k, 1 ≤ M k) (hr : 1 ≤ r)
    (G_nodal : (CartesianNodeIdx M r → ℝ) →ₗ[ℝ] (CartesianNodeIdx M r → Fin 2 → ℝ)) :
    (CartesianNodeIdx M r → ℝ) →ₗ[ℝ] Lp (EuclideanSpace ℝ (Fin 2)) 2
      (volume.restrict (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) :
        Set (EuclideanSpace ℝ (Fin 2)))) where
  toFun c := (memLp_vecTensorLagrangeFun M r hM hr (G_nodal c)).toLp _
  map_add' c₁ c₂ := by
    apply Lp.ext
    filter_upwards [(memLp_vecTensorLagrangeFun M r hM hr (G_nodal (c₁ + c₂))).coeFn_toLp,
      (memLp_vecTensorLagrangeFun M r hM hr (G_nodal c₁)).coeFn_toLp,
      (memLp_vecTensorLagrangeFun M r hM hr (G_nodal c₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_vecTensorLagrangeFun M r hM hr (G_nodal c₁)).toLp _)
        ((memLp_vecTensorLagrangeFun M r hM hr (G_nodal c₂)).toLp _)] with x h12 h1 h2 hadd
    rw [h12, hadd, Pi.add_apply, h1, h2]; dsimp [vecTensorLagrangeFun]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← add_smul]; congr 1; simp [tensorLagrangeFun_apply, add_mul, Finset.sum_add_distrib]
  map_smul' s c := by
    apply Lp.ext
    filter_upwards [(memLp_vecTensorLagrangeFun M r hM hr (G_nodal (s • c))).coeFn_toLp,
      (memLp_vecTensorLagrangeFun M r hM hr (G_nodal c)).coeFn_toLp,
      Lp.coeFn_smul s ((memLp_vecTensorLagrangeFun M r hM hr (G_nodal c)).toLp _)]
      with x hsc hc hsmul
    simp only [RingHom.id_apply]; rw [hsc, hsmul, Pi.smul_apply, hc]; dsimp [vecTensorLagrangeFun]
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul]; congr 1; simp [tensorLagrangeFun_apply, mul_assoc, ← Finset.mul_sum]

private def monomialBaseFun (r : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (x 0) ^ (r + 2)

private lemma contDiff_monomialBaseFun {n : WithTop ℕ∞} (r : ℕ) :
    ContDiff ℝ n (monomialBaseFun r) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff).pow (r + 2)

private def monomialBaseWkpTop (r : ℕ) :
    TauCeti.Wkp volume (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)) ⊤ (r + 2) :=
  (TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)) (p := ⊤) (r + 2)
    isOpen_univ (contDiff_monomialBaseFun r).contDiffOn
    (isBounded_openBox 0 1).isCompact_closure subset_closure (subset_univ _)).choose

private lemma value_monomialBaseWkpTop_ae (r : ℕ) :
    (TauCeti.Wkp.value (r + 2) (monomialBaseWkpTop r) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) :
        Set (EuclideanSpace ℝ (Fin 2)))] monomialBaseFun r :=
  (TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)) (p := ⊤) (r + 2)
    isOpen_univ (contDiff_monomialBaseFun r).contDiffOn
    (isBounded_openBox 0 1).isCompact_closure subset_closure (subset_univ _)).choose_spec

/-- Smooth scaled monomial `x ↦ λ * x_1^{r + 2}` realized in `W^{r + 2, ∞}((0, 1)^2)`. -/
def monomialTestWkpTop (r : ℕ) (lam : ℝ) :
    TauCeti.Wkp volume (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)) ⊤ (r + 2) :=
  lam • monomialBaseWkpTop r

theorem monomialTestWkpTop_smul (r : ℕ) (lam : ℝ) :
    monomialTestWkpTop r lam = lam • monomialTestWkpTop r 1 := by simp [monomialTestWkpTop]

/-- Smooth scaled monomial `x ↦ λ * x_1^{r + 2}` realized in `W^{1, 2}((0, 1)^2)`. -/
def monomialTestWkpH1 (r : ℕ) (lam : ℝ) :
    TauCeti.Wkp volume (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)) 2 1 :=
  lam • smoothToWkp (openBox 0 1) (isBounded_openBox 0 1) 1 (monomialBaseFun r)
    (contDiff_monomialBaseFun r)

theorem monomialTestWkpH1_smul (r : ℕ) (lam : ℝ) :
    monomialTestWkpH1 r lam = lam • monomialTestWkpH1 r 1 := by simp [monomialTestWkpH1]

private lemma gradient_monomialBaseFun (r : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (monomialBaseFun r) x =
      ((r + 2 : ℝ) * (x 0) ^ (r + 1)) • EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (r + 2)) ((r + 2 : ℝ) * (x 0) ^ (r + 1)) (x 0) := by
    simpa using hasDerivAt_pow (r + 2) (x 0)
  have hf : HasFDerivAt (monomialBaseFun r)
      (((r + 2 : ℝ) * (x 0) ^ (r + 1)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) x := by
    exact hpow.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt
  apply ext_inner_right ℝ; intro y
  rw [hf.hasGradientAt.gradient, InnerProductSpace.toDual_symm_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [EuclideanSpace.proj, EuclideanSpace.basisFun_apply, mul_comm]

private lemma recoveredGradientErrorNorm_monomial_one_pos {r : ℕ} (hr : 1 ≤ r)
    {M : Fin 2 → ℕ} (hM : ∀ k, 1 ≤ M k)
    (G_nodal : (CartesianNodeIdx M r → ℝ) →ₗ[ℝ] (CartesianNodeIdx M r → Fin 2 → ℝ)) :
    let Ω := openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)
    let c₁ : CartesianNodeIdx M r → ℝ := fun ν ↦ (cartesianNode 0 1 M r ν 0) ^ (r + 2)
    0 < recoveredGradientErrorNorm Ω (monomialTestWkpH1 r 1)
      (nodalRecoveryToLp M r hM hr G_nodal c₁) := by
  intro Ω c₁
  refine lt_of_le_of_ne (recoveredGradientErrorNorm_nonneg _ _ _) (Ne.symm fun hzero ↦ ?_)
  rw [recoveredGradientErrorNorm_def, norm_eq_zero, sub_eq_zero] at hzero
  have hab : ∀ k : Fin 2, (0 : Fin 2 → ℝ) k < (1 : Fin 2 → ℝ) k := fun _ ↦ zero_lt_one
  have hgrad_ae := TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 (monomialTestWkpH1 r 1)
    (contDiff_monomialBaseFun r).contDiffOn
    (by rw [show monomialTestWkpH1 r 1 = smoothToWkp Ω (isBounded_openBox 0 1) 1
          (monomialBaseFun r) (contDiff_monomialBaseFun r) from one_smul _ _]
        exact value_smoothToWkp_ae Ω (isBounded_openBox 0 1) 1 _ _)
  have hae_Ω : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      (r + 2 : ℝ) * (x 0) ^ (r + 1) = tensorLagrangeFun 0 1 M r (fun ν ↦ G_nodal c₁ ν 0) x := by
    filter_upwards [hgrad_ae, (memLp_vecTensorLagrangeFun M r hM hr (G_nodal c₁)).coeFn_toLp]
      with x hx1 hx2
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
      (by rw [← hx1, hzero]; exact hx2 :
        TauCeti.iteratedGradientChain (monomialBaseFun r) 0 x =
          vecTensorLagrangeFun M r (G_nodal c₁) x)
    rw [TauCeti.iteratedGradientChain_zero, gradient_monomialBaseFun] at h0
    simpa [vecTensorLagrangeFun, Fin.sum_univ_two, EuclideanSpace.basisFun_apply] using h0
  let α₀ : CartesianCellIdx M := fun k ↦ ⟨0, hM k⟩
  let df : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    (r + 2 : ℝ) * (x 0) ^ (r + 1) - (cellCoordPoly 0 1 M r (fun ν ↦ G_nodal c₁ ν 0) α₀).1 x
  have hae_c : ∀ᵐ x ∂volume.restrict (meshCell 0 1 M α₀ : Set (EuclideanSpace ℝ (Fin 2))),
      df x = 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.mpr (meshCell_le hab α₀)) hae_Ω,
      ae_restrict_mem (meshCell 0 1 M α₀).isOpen.measurableSet] with x hx hm
    dsimp only [df]; rw [cellCoordPoly_eq_tensorLagrangeFun hab hM hr _ α₀ hm, hx, sub_self]
  have hcont : Continuous df :=
    (continuous_const.mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous).pow (r + 1))).sub
      (contDiff_of_mem_coordPolySubmodule
        (cellCoordPoly 0 1 M r (fun ν ↦ G_nodal c₁ ν 0) α₀).2).continuous
  have hpt : ∀ x ∈ meshCell 0 1 M α₀, (r + 2 : ℝ) * (x 0) ^ (r + 1) =
      (cellCoordPoly 0 1 M r (fun ν ↦ G_nodal c₁ ν 0) α₀).1 x := fun x hx ↦ by
    by_contra hne
    have hpos := ((meshCell 0 1 M α₀).isOpen.inter
      (isOpen_ne.preimage hcont)).measure_pos volume ⟨x, hx, sub_ne_zero.mpr hne⟩
    have hex : (meshCell 0 1 M α₀ : Set (EuclideanSpace ℝ (Fin 2))) ∩ {y | df y ≠ 0} ⊆
        {y | ¬ (y ∈ meshCell 0 1 M α₀ → df y = 0)} := fun _ ⟨hy1, hy2⟩ hall ↦ hy2 (hall hy1)
    rw [ae_restrict_iff' (meshCell 0 1 M α₀).isOpen.measurableSet, eventually_iff,
      mem_ae_iff] at hae_c
    exact hpos.ne' (measure_mono_null hex hae_c)
  let y₁ : ℝ := 1 / (2 * (M 1 : ℝ))
  let p_lhs : ℝ[X] := Polynomial.C (r + 2 : ℝ) * Polynomial.X ^ (r + 1)
  let p_rhs : ℝ[X] := ∑ ν : CartesianNodeIdx M r,
    Polynomial.C (G_nodal c₁ ν 0 * (cellLagrangePoly1D 0 1 (M 1) r (α₀ 1) (ν 1)).eval y₁) *
      cellLagrangePoly1D 0 1 (M 0) r (α₀ 0) (ν 0)
  have hp_deg : p_rhs ∈ Polynomial.degreeLE ℝ r := Submodule.sum_mem _ fun ν _ ↦ by
    rw [← Polynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (cellLagrangePoly1D_mem_degreeLE 0 1 (M 0) r (α₀ 0) (ν 0))
  have heq : p_lhs = p_rhs := Polynomial.eq_of_infinite_eval_eq p_lhs p_rhs
    ((Set.Ioo_infinite (a := (0 : ℝ)) (b := 1 / (M 0 : ℝ)) (by have := hM 0; positivity)).mono
      fun t ht ↦ by
        let xt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, y₁]
        have hxt : xt ∈ meshCell 0 1 M α₀ := by
          rw [mem_meshCell_iff]; intro k
          rw [cellLower_apply, cellUpper_apply, coarseKnot1D_apply, coarseKnot1D_apply,
            show ((α₀ k).castSucc.1 : ℝ) = 0 by simp [α₀],
            show ((α₀ k).succ.1 : ℝ) = 1 by simp [α₀]]
          simp only [Pi.zero_apply, Pi.one_apply, sub_zero, mul_one, zero_add, zero_div]
          fin_cases k
          · exact ⟨ht.1, ht.2⟩
          · have hM1 : 0 < (M 1 : ℝ) := by have := hM 1; positivity
            refine ⟨by dsimp [xt, y₁]; positivity, ?_⟩
            dsimp [xt, y₁]; rw [one_div_lt_one_div (by positivity) hM1]; linarith
        have h1 := hpt xt hxt; rw [cellCoordPoly_apply] at h1
        change p_lhs.eval t = p_rhs.eval t
        have hrhs : p_rhs.eval t = ∑ ν : CartesianNodeIdx M r, G_nodal c₁ ν 0 *
            ∏ k : Fin 2, (cellLagrangePoly1D 0 1 (M k) r (α₀ k) (ν k)).eval (xt k) := by
          dsimp only [p_rhs]; rw [Polynomial.eval_finsetSum]
          refine Finset.sum_congr rfl fun ν _ ↦ ?_
          rw [Fin.prod_univ_two, Polynomial.eval_mul, Polynomial.eval_C]
          simp only [Fin.isValue, xt, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
        have hlhs : p_lhs.eval t = (r + 2 : ℝ) * (xt 0) ^ (r + 1) := by simp [p_lhs, xt]
        rw [hlhs, hrhs]; exact h1)
  have hc_lhs : p_lhs.coeff (r + 1) = (r + 2 : ℝ) := by
    dsimp [p_lhs]; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
  have hc_rhs : p_rhs.coeff (r + 1) = 0 := Polynomial.coeff_eq_zero_of_degree_lt
    ((Polynomial.mem_degreeLE.mp hp_deg).trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self r)))
  rw [heq, hc_rhs] at hc_lhs; linarith

/-- Scaling dependence of the consistency constant on `u ∈ W^{r + 2, ∞}((0, 1)^2)`: for every
`r ≥ 1`, mesh `M`, linear `Q_r` recovery map `G_nodal`, and `C > 0`, some `λ > 0` makes
`recoveredGradientErrorNorm Ω (monomialTestWkpH1 r λ) (G_h (I_h^r u_λ)) > C * h ^ (r + 1)`. -/
theorem consistency_constant_not_uniform_in_u_counterexample {r : ℕ} (hr : 1 ≤ r)
    {M : Fin 2 → ℕ} (hM : ∀ k, 1 ≤ M k)
    (G_nodal : (CartesianNodeIdx M r → ℝ) →ₗ[ℝ] (CartesianNodeIdx M r → Fin 2 → ℝ))
    (C : ℝ) (hC : 0 < C) :
    let Ω := openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)
    let h := cartesianMeshSize (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) M
    ∃ lam > 0,
      ((TauCeti.Wkp.value (r + 2) (monomialTestWkpTop r lam) : EuclideanSpace ℝ (Fin 2) → ℝ)
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] fun x ↦ lam * (x 0) ^ (r + 2)) ∧
      ((TauCeti.Wkp.value 1 (monomialTestWkpH1 r lam) : EuclideanSpace ℝ (Fin 2) → ℝ)
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] fun x ↦ lam * (x 0) ^ (r + 2)) ∧
      C * h ^ (r + 1) < recoveredGradientErrorNorm Ω (monomialTestWkpH1 r lam)
        (nodalRecoveryToLp M r hM hr G_nodal
          (fun ν ↦ lam * (cartesianNode 0 1 M r ν 0) ^ (r + 2))) := by
  intro Ω h; let c₁ : CartesianNodeIdx M r → ℝ := fun ν ↦ (cartesianNode 0 1 M r ν 0) ^ (r + 2)
  have herr_pos := recoveredGradientErrorNorm_monomial_one_pos hr hM G_nodal
  have hh_pos : 0 < h := cartesianMeshSize_pos (by decide) (fun _ ↦ zero_lt_one) hM
  let lam : ℝ := (C * h ^ (r + 1) + 1) /
    recoveredGradientErrorNorm Ω (monomialTestWkpH1 r 1) (nodalRecoveryToLp M r hM hr G_nodal c₁)
  have hlam_pos : 0 < lam := div_pos (by positivity) herr_pos
  refine ⟨lam, hlam_pos, ?_, ?_, ?_⟩
  · rw [show monomialTestWkpTop r lam = lam • monomialBaseWkpTop r from rfl,
      TauCeti.Wkp.value_smul]
    filter_upwards [Lp.coeFn_smul lam (TauCeti.Wkp.value (r + 2) (monomialBaseWkpTop r)),
      value_monomialBaseWkpTop_ae r] with x hs hb; rw [hs, Pi.smul_apply, smul_eq_mul, hb]; rfl
  · rw [show monomialTestWkpH1 r lam = lam • smoothToWkp Ω (isBounded_openBox 0 1) 1
        (monomialBaseFun r) (contDiff_monomialBaseFun r) from rfl, TauCeti.Wkp.value_smul]
    filter_upwards [Lp.coeFn_smul lam
        (TauCeti.Wkp.value 1 (smoothToWkp Ω (isBounded_openBox 0 1) 1
          (monomialBaseFun r) (contDiff_monomialBaseFun r))),
      value_smoothToWkp_ae Ω (isBounded_openBox 0 1) 1 (monomialBaseFun r)
        (contDiff_monomialBaseFun r)] with x hs hb; rw [hs, Pi.smul_apply, smul_eq_mul, hb]; rfl
  · have hc_smul : (fun ν ↦ lam * (cartesianNode 0 1 M r ν 0) ^ (r + 2)) = lam • c₁ := rfl
    have hscale : recoveredGradientErrorNorm Ω (monomialTestWkpH1 r lam)
        (nodalRecoveryToLp M r hM hr G_nodal (lam • c₁)) =
        lam * recoveredGradientErrorNorm Ω (monomialTestWkpH1 r 1)
          (nodalRecoveryToLp M r hM hr G_nodal c₁) := by
      rw [monomialTestWkpH1_smul, map_smul, recoveredGradientErrorNorm_def,
        recoveredGradientErrorNorm_def, ← TauCeti.Wkp.iteratedGradientL_apply, map_smul,
        TauCeti.Wkp.iteratedGradientL_apply, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos hlam_pos]
    rw [hc_smul, hscale, div_mul_cancel₀ _ herr_pos.ne']; linarith

/-- Every Cartesian partition (`∀ k, 1 ≤ M k`) of a bounded hyperrectangle `openBox a b` satisfies
`cartesianMeshSize a b M ≤ boxMeshSize a b`. -/
theorem cartesianMeshSize_le_boxMeshSize {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ}
    (hab : ∀ k, a k < b k) (hM : ∀ k, 1 ≤ M k) :
    cartesianMeshSize a b M ≤ boxMeshSize a b := by
  rw [cartesianMeshSize_def, boxMeshSize_def, boxMeshSize_def]; split_ifs with h
  · refine Finset.sup'_le _ _ fun k hk ↦
      le_trans ?_ (Finset.le_sup' (fun i : Fin d ↦ b i - a i) hk)
    rw [sub_zero]; exact div_le_self (sub_nonneg.mpr (hab k).le) (by exact_mod_cast hM k)
  · rfl

end ConsistencyScalingAndMeshRegime

end Papers.arxiv_2601_11308
end
