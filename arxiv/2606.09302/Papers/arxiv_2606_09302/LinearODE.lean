module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grégoire Lambrecht and Mathieu Laurière,
   "Inverse Problems for Costs and Controls in LQG MFGs via Mean Field Trajectories",
   arXiv:2606.09302 (v2), https://arxiv.org/abs/2606.09302. Original paper copyright (c) 2026
   Grégoire Lambrecht and Mathieu Laurière, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Analysis.ODE.OperatorRiccati
import PaperLib.Analysis.ODE.Wronskian
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Matrix.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Matrix.Normed

/-!
# Linear Matrix/Vector ODE Engines and Euclidean Operator Bridge

Finite-dimensional ODE infrastructure on `Matrix (Fin n) (Fin n) ℝ` and `Fin n → ℝ` for
`arXiv:2606.09302v2` (`body.tex`, Section 2.1, Section 3.1, and Appendix A): the continuous linear
equivalence `toEuclideanCLM` identifying real matrices with bounded operators on
`EuclideanSpace ℝ (Fin n)`, initial-value and terminal-value existence and uniqueness for
non-autonomous linear vector ODEs, fundamental matrix propagators, and forward covariance Lyapunov
ODE existence, uniqueness, symmetry, positive semidefiniteness, and strict positive definiteness
preservation.

## Main declarations

* `Papers.arxiv_2606_09302.toEuclideanCLM`: continuous `ℝ`-linear equivalence between
  `Matrix (Fin n) (Fin n) ℝ` and `EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2606_09302.exists_vec_linear_ode_Icc`, `eqOn_Icc_of_vec_linear_ode`,
  `exists_vec_linear_ode_Icc_terminal`, `eqOn_Icc_of_vec_linear_ode_terminal`: forward IVP and
  backward TVP existence and uniqueness on `[t₀, T]` for `x'(t) = M(t) *ᵥ x(t) + f(t)`.
* `Papers.arxiv_2606_09302.exists_fundamentalMatrix_Icc`, `eqOn_Icc_of_fundamentalMatrix`:
  existence, uniqueness, invertibility, and transition formula for fundamental matrix solutions.
* `Papers.arxiv_2606_09302.exists_lyapunov_ode_Icc`, `eqOn_Icc_of_lyapunov_ode`,
  `isSymm_of_lyapunov_ode`, `posSemidef_of_lyapunov_ode`, `posDef_of_lyapunov_ode`: covariance
  Lyapunov ODE existence, uniqueness, and preservation of symmetry, PSD, and strict PD.
* `Papers.arxiv_2606_09302.contDiffOn_succ_of_hasDerivWithinAt`: higher-order `ContDiffOn`
  bootstrapping for ODE solutions on non-degenerate compact intervals `[a, b]`.

## Source correspondence

Corresponds to `arXiv:2606.09302v2` (`body.tex`):
* Section 2.1 (`\label{eq:sigma_dyn}`, `\label{eq:barx_dyn}`) and Section 3.1
  (`\label{lemma:barx0_mapsto_barxT}`): `exists_vec_linear_ode_Icc`, `eqOn_Icc_of_vec_linear_ode`,
  `exists_vec_linear_ode_Icc_terminal`, `eqOn_Icc_of_vec_linear_ode_terminal`,
  `exists_fundamentalMatrix_Icc`, `eqOn_Icc_of_fundamentalMatrix`, `exists_lyapunov_ode_Icc`,
  `eqOn_Icc_of_lyapunov_ode`, `isSymm_of_lyapunov_ode`, `posSemidef_of_lyapunov_ode`,
  `posDef_of_lyapunov_ode`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2606_09302

open Filter Matrix MeasureTheory Set
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Operator Topology

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-! ### 1. Calculus, clamping, and bilinear derivative helpers -/

/-- Clamps `s : ℝ` into the closed interval `[a, b]` when `a ≤ b`. -/
private def clampIcc (a b s : ℝ) : ℝ := max a (min s b)

private lemma continuous_clampIcc (a b : ℝ) : Continuous (clampIcc a b) :=
  continuous_const.max (continuous_id.min continuous_const)

private lemma clampIcc_mem {a b : ℝ} (hab : a ≤ b) (s : ℝ) : clampIcc a b s ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩

private lemma clampIcc_eq {a b s : ℝ} (hs : s ∈ Icc a b) : clampIcc a b s = s := by
  simp only [clampIcc, min_eq_left hs.2, max_eq_right hs.1]

private lemma contDiff_one_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g g' : ℝ → E} (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : Continuous g') : ContDiff ℝ 1 g := by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun t ↦ (hg t).differentiableAt, (funext fun t ↦ (hg t).deriv) ▸ hg'⟩

/-- Higher-order `ContDiffOn` bootstrap from `HasDerivWithinAt f (g t) (Icc a b) t` on a
non-degenerate compact interval `[a, b]` (`a < b`). -/
theorem contDiffOn_succ_of_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (hab : a < b) {m : ℕ} {f g : ℝ → E}
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (g t) (Icc a b) t)
    (hg : ContDiffOn ℝ m g (Icc a b)) :
    ContDiffOn ℝ (m + 1 : ℕ) f (Icc a b) := by
  have hu : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  rw [show ((m + 1 : ℕ) : ℕ∞ω) = (m : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_derivWithin hu]
  refine ⟨fun t ht ↦ (hf t ht).differentiableWithinAt, fun hm ↦ absurd hm (by simp), ?_⟩
  exact hg.congr fun t ht ↦ (hf t ht).derivWithin (hu t ht)

private lemma monotoneOn_of_hasDerivWithinAt_nonneg {s : Set ℝ} (hs : Convex ℝ s)
    {g g' : ℝ → ℝ} (hg : ∀ t ∈ s, HasDerivWithinAt g (g' t) s t)
    (hg' : ∀ t ∈ interior s, 0 ≤ g' t) : MonotoneOn g s :=
  monotoneOn_of_deriv_nonneg hs (fun t ht ↦ (hg t ht).continuousWithinAt)
    (fun t ht ↦ ((hg t (interior_subset ht)).mono interior_subset).differentiableWithinAt)
    fun t ht ↦ by
      rw [(((hg t (interior_subset ht)).mono interior_subset).hasDerivAt
        (isOpen_interior.mem_nhds ht)).deriv]
      exact hg' t ht

private def transposeCLM (n : ℕ) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap

private lemma hasDerivWithinAt_transpose {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {A' : Matrix (Fin n) (Fin n) ℝ} {s : Set ℝ} {t : ℝ} (hA : HasDerivWithinAt A A' s t) :
    HasDerivWithinAt (fun u ↦ (A u)ᵀ) A'ᵀ s t :=
  (transposeCLM n).hasFDerivAt.comp_hasDerivWithinAt t hA

private lemma continuousOn_transpose {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {s : Set ℝ}
    (hA : ContinuousOn A s) : ContinuousOn (fun u ↦ (A u)ᵀ) s :=
  (transposeCLM n).continuous.comp_continuousOn hA

private def mulVecBilinCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
      map_add' := fun A B ↦ by ext v i; simp
      map_smul' := fun c A ↦ by ext v i; simp }

/-- Derivative rule for `t ↦ A t *ᵥ x t` within `s`. -/
theorem hasDerivWithinAt_mulVec {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {A' : Matrix (Fin n) (Fin n) ℝ} {x : ℝ → Fin n → ℝ} {x' : Fin n → ℝ} {s : Set ℝ} {t : ℝ}
    (hA : HasDerivWithinAt A A' s t) (hx : HasDerivWithinAt x x' s t) :
    HasDerivWithinAt (fun u ↦ A u *ᵥ x u) (A' *ᵥ x t + A t *ᵥ x') s t :=
  ((mulVecBilinCLM n).hasDerivWithinAt_of_bilinear hA hx).congr_deriv (add_comm _ _)

/-- Continuity of `t ↦ A t *ᵥ x t` on `s`. -/
theorem continuousOn_mulVec {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → Fin n → ℝ} {s : Set ℝ} (hA : ContinuousOn A s) (hx : ContinuousOn x s) :
    ContinuousOn (fun u ↦ A u *ᵥ x u) s :=
  ((mulVecBilinCLM n).continuous.comp_continuousOn hA).clm_apply hx

/-- Smoothness of `t ↦ A t *ᵥ x t` on `s`. -/
theorem contDiffOn_mulVec {n : ℕ} {m : ℕ∞ω} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → Fin n → ℝ} {s : Set ℝ} (hA : ContDiffOn ℝ m A s) (hx : ContDiffOn ℝ m x s) :
    ContDiffOn ℝ m (fun u ↦ A u *ᵥ x u) s :=
  (mulVecBilinCLM n).isBoundedBilinearMap.contDiff.comp_contDiffOn (hA.prodMk hx)

private def dotProductLeftCLM {n : ℕ} (v : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ v ⬝ᵥ w
      map_add' := fun w₁ w₂ ↦ dotProduct_add v w₁ w₂
      map_smul' := fun c w ↦ by simp [dotProduct_smul] }

private lemma hasDerivWithinAt_dotProduct_const_left {n : ℕ} (v : Fin n → ℝ)
    {y : ℝ → Fin n → ℝ} {y' : Fin n → ℝ} {s : Set ℝ} {t : ℝ} (hy : HasDerivWithinAt y y' s t) :
    HasDerivWithinAt (fun u ↦ v ⬝ᵥ y u) (v ⬝ᵥ y') s t :=
  (dotProductLeftCLM v).hasFDerivAt.comp_hasDerivWithinAt t hy

/-! ### 2. Continuous equivalence between matrices and Euclidean operators -/

/-- Continuous `ℝ`-linear equivalence identifying `Matrix (Fin n) (Fin n) ℝ` with continuous
linear endomorphisms of `EuclideanSpace ℝ (Fin n)` via `Matrix.toEuclideanLin`. -/
def toEuclideanCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ ≃L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

/-- Unfolded formula for `toEuclideanCLM`. -/
theorem toEuclideanCLM_def (n : ℕ) : toEuclideanCLM n =
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv := rfl

@[simp, grind =]
theorem ofLp_toEuclideanCLM_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : (toEuclideanCLM n A x).ofLp = A *ᵥ x.ofLp := by
  simp [toEuclideanCLM]

@[simp]
theorem toLinearMap_toEuclideanCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (toEuclideanCLM n A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      A.toEuclideanLin := rfl

@[simp, grind =]
theorem toEuclideanCLM_one (n : ℕ) : toEuclideanCLM n 1 = 1 := by ext x i; simp

@[simp, grind =]
theorem toEuclideanCLM_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    toEuclideanCLM n (A * B) = toEuclideanCLM n A ∘L toEuclideanCLM n B := by
  ext x i; simp [mulVec_mulVec]

@[simp, grind =]
theorem toEuclideanCLM_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    toEuclideanCLM n Aᵀ = (toEuclideanCLM n A).adjoint := by
  rw [ContinuousLinearMap.eq_adjoint_iff]; intro x y
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_mulVec, ← mulVec_transpose]

@[simp, grind =]
theorem toEuclideanCLM_symm_adjoint {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (toEuclideanCLM n).symm T.adjoint = ((toEuclideanCLM n).symm T)ᵀ := by
  apply (toEuclideanCLM n).injective; simp

@[simp, grind =]
theorem nonneg_toEuclideanCLM_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    0 ≤ toEuclideanCLM n A ↔ A.PosSemidef := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive,
    show toEuclideanCLM n A = A.toEuclideanLin.toContinuousLinearMap from rfl,
    LinearMap.isPositive_toContinuousLinearMap_iff, Matrix.isPositive_toEuclideanLin_iff]

@[simp, grind =]
theorem posSemidef_toEuclideanCLM_symm_iff {n : ℕ}
    {T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} :
    ((toEuclideanCLM n).symm T).PosSemidef ↔ 0 ≤ T := by
  rw [← nonneg_toEuclideanCLM_iff, ContinuousLinearEquiv.apply_symm_apply]

/-- Transfer of `ContinuousOn` across `toEuclideanCLM`. -/
theorem continuousOn_toEuclideanCLM_iff {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ} {s : Set ℝ} :
    ContinuousOn (fun t ↦ toEuclideanCLM n (M t)) s ↔ ContinuousOn M s :=
  (toEuclideanCLM n).comp_continuousOn_iff

/-- Transfer of `HasDerivWithinAt` across `toEuclideanCLM`. -/
theorem hasDerivWithinAt_toEuclideanCLM_iff {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {M' : Matrix (Fin n) (Fin n) ℝ} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt (fun u ↦ toEuclideanCLM n (M u)) (toEuclideanCLM n M') s t ↔
      HasDerivWithinAt M M' s t :=
  ⟨fun h ↦ (((toEuclideanCLM n).symm.hasFDerivAt.comp_hasDerivWithinAt t h).congr
      (fun u _ ↦ ((toEuclideanCLM n).symm_apply_apply (M u)).symm)
      ((toEuclideanCLM n).symm_apply_apply (M t)).symm).congr_deriv
      ((toEuclideanCLM n).symm_apply_apply M'),
   fun h ↦ (toEuclideanCLM n).hasFDerivAt.comp_hasDerivWithinAt t h⟩

/-! ### 3. Linear vector ODEs and fundamental matrix propagators -/

/-- Forward existence for the non-autonomous linear vector initial value problem
`x'(t) = M(t) *ᵥ x(t) + f(t)`, `x(t₀) = x₀` on `[t₀, T]`. -/
theorem exists_vec_linear_ode_Icc {n : ℕ} {t₀ T : ℝ} (ht : t₀ ≤ T)
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} (hM : ContinuousOn M (Icc t₀ T))
    {f : ℝ → Fin n → ℝ} (hf : ContinuousOn f (Icc t₀ T)) (x₀ : Fin n → ℝ) :
    ∃ x : ℝ → Fin n → ℝ, x t₀ = x₀ ∧ ContDiffOn ℝ 1 x (Icc t₀ T) ∧
      ∀ t ∈ Icc t₀ T, HasDerivWithinAt x (M t *ᵥ x t + f t) (Icc t₀ T) t := by
  let M_clm : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    fun t ↦ mulVecBilinCLM n (M (clampIcc t₀ T t))
  let f_ext : ℝ → Fin n → ℝ := fun t ↦ f (clampIcc t₀ T t)
  have hM_cont : Continuous M_clm := (mulVecBilinCLM n).continuous.comp
    (hM.comp_continuous (continuous_clampIcc t₀ T) (clampIcc_mem ht))
  have hf_cont : Continuous f_ext := hf.comp_continuous (continuous_clampIcc t₀ T) (clampIcc_mem ht)
  obtain ⟨x, ⟨hx0, hx_deriv⟩, -⟩ := TauCeti.existsUnique_hasDerivAt_clm_add hM_cont hf_cont t₀ x₀
  have hx_c1 : ContDiff ℝ 1 x := contDiff_one_of_hasDerivAt hx_deriv
    ((hM_cont.clm_apply (continuous_iff_continuousAt.mpr fun t ↦ (hx_deriv t).continuousAt)).add
      hf_cont)
  refine ⟨x, hx0, hx_c1.contDiffOn, fun t ht' ↦
    (hx_deriv t).hasDerivWithinAt.congr_deriv <| by simp only [M_clm, f_ext, clampIcc_eq ht']; rfl⟩

/-- Uniqueness on `[t₀, T]` for solutions of `x'(t) = M(t) *ᵥ x(t) + f(t)` with matching initial
condition at `t₀`. -/
theorem eqOn_Icc_of_vec_linear_ode {n : ℕ} {t₀ T : ℝ}
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} (hM : ContinuousOn M (Icc t₀ T)) {f x y : ℝ → Fin n → ℝ}
    (hx : ∀ t ∈ Icc t₀ T, HasDerivWithinAt x (M t *ᵥ x t + f t) (Icc t₀ T) t)
    (hy : ∀ t ∈ Icc t₀ T, HasDerivWithinAt y (M t *ᵥ y t + f t) (Icc t₀ T) t)
    (h0 : x t₀ = y t₀) : EqOn x y (Icc t₀ T) :=
  ODE.eqOn_Icc_of_hasDerivWithinAt_linear (𝕜 := ℝ)
    ((mulVecBilinCLM n).continuous.comp_continuousOn hM) hx hy h0

/-- Backward existence for the non-autonomous linear vector terminal value problem
`x'(t) = M(t) *ᵥ x(t) + f(t)`, `x(T) = x_T` on `[t₀, T]`. -/
theorem exists_vec_linear_ode_Icc_terminal {n : ℕ} {t₀ T : ℝ} (ht : t₀ ≤ T)
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} (hM : ContinuousOn M (Icc t₀ T))
    {f : ℝ → Fin n → ℝ} (hf : ContinuousOn f (Icc t₀ T)) (x_T : Fin n → ℝ) :
    ∃ x : ℝ → Fin n → ℝ,
      x T = x_T ∧ ContDiffOn ℝ 1 x (Icc t₀ T) ∧
      ∀ t ∈ Icc t₀ T, HasDerivWithinAt x (M t *ᵥ x t + f t) (Icc t₀ T) t := by
  let rev : ℝ → ℝ := fun s ↦ T + t₀ - s
  have hrev_maps : MapsTo rev (Icc t₀ T) (Icc t₀ T) := fun s hs ↦
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hrev_cont : Continuous rev := continuous_const.sub continuous_id
  obtain ⟨y, hy0, hy_c1, hy_deriv⟩ := exists_vec_linear_ode_Icc ht
    (M := fun s ↦ -M (rev s)) (f := fun s ↦ -f (rev s))
    (hM.comp hrev_cont.continuousOn hrev_maps).neg
    (hf.comp hrev_cont.continuousOn hrev_maps).neg x_T
  refine ⟨fun t ↦ y (rev t), by simp only [rev, add_sub_cancel_left, hy0],
    hy_c1.comp (contDiff_const.sub contDiff_id).contDiffOn hrev_maps, fun t ht' ↦ ?_⟩
  have hinner : HasDerivWithinAt rev (-1) (Icc t₀ T) t :=
    ((hasDerivAt_id' t).const_sub (T + t₀)).hasDerivWithinAt
  refine ((hy_deriv (rev t) (hrev_maps ht')).scomp t hinner hrev_maps).congr_deriv ?_
  rw [show rev (rev t) = t by simp [rev]]
  simp only [neg_mulVec, neg_smul, one_smul, neg_add_rev, neg_neg, add_comm]

/-- Uniqueness on `[t₀, T]` for solutions of `x'(t) = M(t) *ᵥ x(t) + f(t)` with matching terminal
condition at `T`. -/
theorem eqOn_Icc_of_vec_linear_ode_terminal {n : ℕ} {t₀ T : ℝ}
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} (hM : ContinuousOn M (Icc t₀ T))
    {f x y : ℝ → Fin n → ℝ}
    (hx : ∀ t ∈ Icc t₀ T, HasDerivWithinAt x (M t *ᵥ x t + f t) (Icc t₀ T) t)
    (hy : ∀ t ∈ Icc t₀ T, HasDerivWithinAt y (M t *ᵥ y t + f t) (Icc t₀ T) t)
    (hT : x T = y T) :
    EqOn x y (Icc t₀ T) := by
  let rev : ℝ → ℝ := fun s ↦ T + t₀ - s
  have hrev_maps : MapsTo rev (Icc t₀ T) (Icc t₀ T) := fun s hs ↦
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hrev_deriv {z : ℝ → Fin n → ℝ}
      (hz : ∀ t ∈ Icc t₀ T, HasDerivWithinAt z (M t *ᵥ z t + f t) (Icc t₀ T) t) :
      ∀ s ∈ Icc t₀ T, HasDerivWithinAt (fun u ↦ z (rev u))
        ((-M (rev s)) *ᵥ z (rev s) + (-f (rev s))) (Icc t₀ T) s := fun s hs ↦
    ((hz (rev s) (hrev_maps hs)).scomp s ((hasDerivAt_id' s).const_sub (T + t₀)).hasDerivWithinAt
      hrev_maps).congr_deriv (by simp only [neg_mulVec, neg_smul, one_smul, neg_add_rev, add_comm])
  have hEq := eqOn_Icc_of_vec_linear_ode (M := fun s ↦ -M (rev s)) (f := fun s ↦ -f (rev s))
    (hM.comp (continuous_const.sub continuous_id).continuousOn hrev_maps).neg
    (hrev_deriv hx) (hrev_deriv hy) (by simpa [rev] using hT)
  intro t ht'; simpa [rev] using hEq (hrev_maps ht')

/-- Uniqueness on `[t₀, T]` for matrix solutions of `Φ'(t) = M(t) * Φ(t)` with matching initial
condition at `t₀`. -/
theorem eqOn_Icc_of_fundamentalMatrix {n : ℕ} {t₀ T : ℝ}
    {M Φ₁ Φ₂ : ℝ → Matrix (Fin n) (Fin n) ℝ} (hM : ContinuousOn M (Icc t₀ T))
    (hΦ₁ : ∀ t ∈ Icc t₀ T, HasDerivWithinAt Φ₁ (M t * Φ₁ t) (Icc t₀ T) t)
    (hΦ₂ : ∀ t ∈ Icc t₀ T, HasDerivWithinAt Φ₂ (M t * Φ₂ t) (Icc t₀ T) t)
    (h0 : Φ₁ t₀ = Φ₂ t₀) :
    EqOn Φ₁ Φ₂ (Icc t₀ T) := by
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℝ A)
        map_add' := fun A B ↦ by ext X i j; simp [add_mul]
        map_smul' := fun c A ↦ by ext X i j; simp }
  exact ODE.eqOn_Icc_of_hasDerivWithinAt_linear (𝕜 := ℝ) (L.continuous.comp_continuousOn hM)
    (f := 0) (fun t ht ↦ (hΦ₁ t ht).congr_deriv (by simp [L]))
    (fun t ht ↦ (hΦ₂ t ht).congr_deriv (by simp [L])) h0

/-- Existence, invertibility, and homogeneous transition formula for the fundamental matrix solving
`Φ'(t) = M(t) * Φ(t)`, `Φ(t₀) = 1` on `[t₀, T]`. -/
theorem exists_fundamentalMatrix_Icc {n : ℕ} {t₀ T : ℝ} (ht : t₀ ≤ T)
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} (hM : ContinuousOn M (Icc t₀ T)) :
    ∃ Φ : ℝ → Matrix (Fin n) (Fin n) ℝ,
      Φ t₀ = 1 ∧ ContDiffOn ℝ 1 Φ (Icc t₀ T) ∧
      (∀ t ∈ Icc t₀ T, HasDerivWithinAt Φ (M t * Φ t) (Icc t₀ T) t) ∧
      (∀ t ∈ Icc t₀ T, IsUnit (Φ t)) ∧ (∀ t ∈ Icc t₀ T, (Φ t).det ≠ 0) ∧
      ∀ (x : ℝ → Fin n → ℝ) (x₀ : Fin n → ℝ), x t₀ = x₀ →
        (∀ t ∈ Icc t₀ T, HasDerivWithinAt x (M t *ᵥ x t) (Icc t₀ T) t) →
        ∀ t ∈ Icc t₀ T, x t = Φ t *ᵥ x₀ := by
  let M_ext : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ M (clampIcc t₀ T s)
  have hM_cont : Continuous M_ext :=
    hM.comp_continuous (continuous_clampIcc t₀ T) (clampIcc_mem ht)
  let Φ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ TauCeti.linearPropagator M_ext t t₀
  have hΦ_deriv_all (t : ℝ) : HasDerivAt Φ (M_ext t * Φ t) t :=
    TauCeti.hasDerivAt_linearPropagator_left hM_cont t t₀
  have hΦ_c1 : ContDiff ℝ 1 Φ := contDiff_one_of_hasDerivAt hΦ_deriv_all
    (hM_cont.mul (continuous_iff_continuousAt.mpr fun t ↦ (hΦ_deriv_all t).continuousAt))
  have hΦ0 : Φ t₀ = 1 := TauCeti.linearPropagator_self hM_cont t₀
  have hΦ_deriv : ∀ t ∈ Icc t₀ T, HasDerivWithinAt Φ (M t * Φ t) (Icc t₀ T) t := fun t ht' ↦
    (hΦ_deriv_all t).hasDerivWithinAt.congr_deriv (by simp only [M_ext, clampIcc_eq ht'])
  refine ⟨Φ, hΦ0, hΦ_c1.contDiffOn, hΦ_deriv,
    fun t _ ↦ TauCeti.isUnit_linearPropagator hM_cont t t₀,
    fun t _ ↦ (TauCeti.det_linearPropagator_matrix_pos hM_cont t t₀).ne',
    fun x x₀ hx0 hx t ht' ↦ eqOn_Icc_of_vec_linear_ode hM (f := 0)
      (fun s hs ↦ (hx s hs).congr_deriv (by simp))
      (fun s hs ↦ (hasDerivWithinAt_mulVec (hΦ_deriv s hs)
        (hasDerivWithinAt_const s _ x₀)).congr_deriv (by simp [mulVec_mulVec]))
      (by simp [hx0, hΦ0]) ht'⟩

/-! ### 4. Covariance Lyapunov ODE existence, uniqueness, and positivity -/

private def lyapOpCLM (n : ℕ) : Matrix (Fin n) (Fin n) ℝ →L[ℝ]
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ LinearMap.toContinuousLinearMap
        { toFun := fun X ↦ A * X + X * Aᵀ
          map_add' := fun X Y ↦ by simp only [mul_add, add_mul]; abel
          map_smul' := fun c X ↦ by simp [smul_add] }
      map_add' := fun A B ↦ by
        ext X i j
        simp only [LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.coe_toContinuousLinearMap', add_apply,
          transpose_add, add_mul, mul_add, Matrix.add_apply]
        ring
      map_smul' := fun c A ↦ by
        ext X i j; simp [transpose_smul, mul_add] }

/-- Forward existence for the matrix covariance Lyapunov initial value problem
`Sig'(t) = M(t) * Sig(t) + Sig(t) * M(t)ᵀ + N(t)`, `Sig(0) = Sig₀` on `[0, T]`. -/
theorem exists_lyapunov_ode_Icc {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {M N : ℝ → Matrix (Fin n) (Fin n) ℝ} (hM : ContinuousOn M (Icc 0 T))
    (hN : ContinuousOn N (Icc 0 T)) (Sig₀ : Matrix (Fin n) (Fin n) ℝ) :
    ∃ Sig : ℝ → Matrix (Fin n) (Fin n) ℝ, Sig 0 = Sig₀ ∧ ContDiffOn ℝ 1 Sig (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt Sig (M t * Sig t + Sig t * (M t)ᵀ + N t) (Icc 0 T) t := by
  let L : ℝ → Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    fun t ↦ lyapOpCLM n (M (clampIcc 0 T t))
  let N_ext : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ N (clampIcc 0 T t)
  have hL_cont : Continuous L :=
    (lyapOpCLM n).continuous.comp (hM.comp_continuous (continuous_clampIcc 0 T) (clampIcc_mem hT))
  have hN_cont : Continuous N_ext := hN.comp_continuous (continuous_clampIcc 0 T) (clampIcc_mem hT)
  obtain ⟨Sig, ⟨hSig0, hSig_deriv⟩, -⟩ :=
    TauCeti.existsUnique_hasDerivAt_clm_add hL_cont hN_cont 0 Sig₀
  have hSig_c1 : ContDiff ℝ 1 Sig := contDiff_one_of_hasDerivAt hSig_deriv
    ((hL_cont.clm_apply (continuous_iff_continuousAt.mpr fun t ↦ (hSig_deriv t).continuousAt)).add
      hN_cont)
  refine ⟨Sig, hSig0, hSig_c1.contDiffOn, fun t ht' ↦
    (hSig_deriv t).hasDerivWithinAt.congr_deriv ?_⟩
  change L t (Sig t) + N_ext t = M t * Sig t + Sig t * (M t)ᵀ + N t
  simp only [L, N_ext, clampIcc_eq ht', lyapOpCLM, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk]

/-- Uniqueness on `[0, T]` for solutions of the covariance Lyapunov equation
`Sig'(t) = M(t) * Sig(t) + Sig(t) * M(t)ᵀ + N(t)` with matching initial condition at `0`. -/
theorem eqOn_Icc_of_lyapunov_ode {n : ℕ} {T : ℝ}
    {M N Sig₁ Sig₂ : ℝ → Matrix (Fin n) (Fin n) ℝ} (hM : ContinuousOn M (Icc 0 T))
    (hSig₁ : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt Sig₁ (M t * Sig₁ t + Sig₁ t * (M t)ᵀ + N t) (Icc 0 T) t)
    (hSig₂ : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt Sig₂ (M t * Sig₂ t + Sig₂ t * (M t)ᵀ + N t) (Icc 0 T) t)
    (h0 : Sig₁ 0 = Sig₂ 0) : EqOn Sig₁ Sig₂ (Icc 0 T) :=
  ODE.eqOn_Icc_of_hasDerivWithinAt_linear (𝕜 := ℝ)
    ((lyapOpCLM n).continuous.comp_continuousOn hM) hSig₁ hSig₂ h0

/-- Symmetry preservation for the covariance Lyapunov ODE on `[0, T]`. -/
theorem isSymm_of_lyapunov_ode {n : ℕ} {T : ℝ}
    {M N Sig : ℝ → Matrix (Fin n) (Fin n) ℝ} (hM : ContinuousOn M (Icc 0 T))
    (hN : ∀ t ∈ Icc 0 T, (N t).IsSymm) {Sig₀ : Matrix (Fin n) (Fin n) ℝ}
    (hSig₀ : Sig₀.IsSymm) (h0 : Sig 0 = Sig₀)
    (hSig : ∀ t ∈ Icc 0 T, HasDerivWithinAt Sig (M t * Sig t + Sig t * (M t)ᵀ + N t) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, (Sig t).IsSymm := fun t ht ↦
  eqOn_Icc_of_lyapunov_ode hM (fun s hs ↦ (hasDerivWithinAt_transpose (hSig s hs)).congr_deriv
    (by rw [transpose_add, transpose_add, transpose_mul, transpose_mul, transpose_transpose,
      (hN s hs).eq, add_comm ((Sig s)ᵀ * (M s)ᵀ)])) hSig (by rw [h0, hSig₀.eq]) ht

private lemma quadratic_lower_bound_of_lyapunov_ode {n : ℕ} {T : ℝ}
    {M N Sig : ℝ → Matrix (Fin n) (Fin n) ℝ} (hM : ContinuousOn M (Icc 0 T))
    (hN_psd : ∀ t ∈ Icc 0 T, (N t).PosSemidef)
    {Sig₀ : Matrix (Fin n) (Fin n) ℝ} (h0 : Sig 0 = Sig₀)
    (hSig : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt Sig (M t * Sig t + Sig t * (M t)ᵀ + N t) (Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) (v : Fin n → ℝ) :
    ∃ w : Fin n → ℝ, (v ≠ 0 → w ≠ 0) ∧ w ⬝ᵥ (Sig₀ *ᵥ w) ≤ v ⬝ᵥ (Sig t *ᵥ v) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  let M_ext : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ M (clampIcc 0 T s)
  have hM_cont : Continuous M_ext :=
    hM.comp_continuous (continuous_clampIcc 0 T) (clampIcc_mem hT)
  let Φ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ TauCeti.linearPropagator M_ext s 0
  let Ψ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ TauCeti.linearPropagator M_ext 0 s
  let G : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ Ψ s * Sig s * (Ψ s)ᵀ
  have hG_deriv : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt G (Ψ s * N s * (Ψ s)ᵀ) (Icc 0 T) s := fun s hs ↦ by
    have hΨs : HasDerivWithinAt Ψ (-(Ψ s * M s)) (Icc 0 T) s :=
      (TauCeti.hasDerivAt_linearPropagator_right hM_cont 0 s).hasDerivWithinAt.congr_deriv
        (by dsimp only [Ψ]; rw [show M_ext s = M s from by simp [M_ext, clampIcc_eq hs]])
    have hΨtr : HasDerivWithinAt (fun u ↦ (Ψ u)ᵀ) (-((M s)ᵀ * (Ψ s)ᵀ)) (Icc 0 T) s :=
      (hasDerivWithinAt_transpose hΨs).congr_deriv (by rw [transpose_neg, transpose_mul])
    have h1 : HasDerivWithinAt (fun u ↦ Ψ u * Sig u)
        (-(Ψ s * M s) * Sig s + Ψ s * (M s * Sig s + Sig s * (M s)ᵀ + N s)) (Icc 0 T) s :=
      hΨs.mul (hSig s hs)
    refine (h1.mul hΨtr).congr_deriv ?_
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  set w : Fin n → ℝ := (Φ t)ᵀ *ᵥ v
  have hΨw : (Ψ t)ᵀ *ᵥ w = v := by
    rw [mulVec_mulVec, ← transpose_mul, TauCeti.linearPropagator_mul_swap hM_cont t 0,
      transpose_one, one_mulVec]
  refine ⟨w, fun hv hw ↦ hv (by rw [← hΨw, hw, mulVec_zero]), ?_⟩
  let g : ℝ → ℝ := fun s ↦ w ⬝ᵥ (G s *ᵥ w)
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
    (fun s hs ↦ hasDerivWithinAt_dotProduct_const_left w (y' := (Ψ s * N s * (Ψ s)ᵀ) *ᵥ w)
      ((hasDerivWithinAt_mulVec (hG_deriv s hs) (hasDerivWithinAt_const s _ w)).congr_deriv
        (by simp)))
    (fun s hs ↦ by
      have hquad : w ⬝ᵥ ((Ψ s * N s * (Ψ s)ᵀ) *ᵥ w) =
          ((Ψ s)ᵀ *ᵥ w) ⬝ᵥ (N s *ᵥ ((Ψ s)ᵀ *ᵥ w)) := by
        rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
          ← mulVec_transpose]
      rw [hquad]
      simpa using (hN_psd s (interior_subset hs)).dotProduct_mulVec_nonneg ((Ψ s)ᵀ *ᵥ w))
  have hle := hmono ⟨le_rfl, hT⟩ ht ht.1
  have hg0 : g 0 = w ⬝ᵥ (Sig₀ *ᵥ w) := by
    have hΨ0 : Ψ 0 = 1 := TauCeti.linearPropagator_self hM_cont 0
    simp [g, G, hΨ0, h0]
  have hgt : g t = v ⬝ᵥ (Sig t *ᵥ v) := by
    simp only [g, G]
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose, hΨw]
  linarith

/-- Positive semidefiniteness preservation for the covariance Lyapunov ODE on `[0, T]`. -/
theorem posSemidef_of_lyapunov_ode {n : ℕ} {T : ℝ}
    {M N Sig : ℝ → Matrix (Fin n) (Fin n) ℝ} (hM : ContinuousOn M (Icc 0 T))
    (hN_psd : ∀ t ∈ Icc 0 T, (N t).PosSemidef)
    {Sig₀ : Matrix (Fin n) (Fin n) ℝ} (hSig₀ : Sig₀.PosSemidef) (h0 : Sig 0 = Sig₀)
    (hSig : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt Sig (M t * Sig t + Sig t * (M t)ᵀ + N t) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, (Sig t).PosSemidef := by
  have hsymm := isSymm_of_lyapunov_ode hM
    (fun t ht ↦ (hN_psd t ht).isHermitian.isSymm) hSig₀.isHermitian.isSymm h0 hSig
  intro t ht
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact (hsymm t ht).eq) fun v ↦ ?_
  obtain ⟨w, -, hw⟩ := quadratic_lower_bound_of_lyapunov_ode hM hN_psd h0 hSig ht v
  exact (by simpa using hSig₀.dotProduct_mulVec_nonneg w : 0 ≤ w ⬝ᵥ (Sig₀ *ᵥ w)).trans hw

/-- Strict positive definiteness preservation for the covariance Lyapunov ODE on `[0, T]`: if
`N(t)` is positive semidefinite on `[0, T]` and `Sig₀` is strictly positive definite, then `Sig(t)`
is strictly positive definite for every `t ∈ [0, T]`. -/
theorem posDef_of_lyapunov_ode {n : ℕ} {T : ℝ}
    {M N Sig : ℝ → Matrix (Fin n) (Fin n) ℝ} (hM : ContinuousOn M (Icc 0 T))
    (hN_psd : ∀ t ∈ Icc 0 T, (N t).PosSemidef)
    {Sig₀ : Matrix (Fin n) (Fin n) ℝ} (hSig₀ : Sig₀.PosDef) (h0 : Sig 0 = Sig₀)
    (hSig : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt Sig (M t * Sig t + Sig t * (M t)ᵀ + N t) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, (Sig t).PosDef := by
  have hsymm := isSymm_of_lyapunov_ode hM
    (fun t ht ↦ (hN_psd t ht).isHermitian.isSymm) hSig₀.isHermitian.isSymm h0 hSig
  intro t ht
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact (hsymm t ht).eq,
    fun v hv ↦ ?_⟩
  obtain ⟨w, hw_ne, hw⟩ := quadratic_lower_bound_of_lyapunov_ode hM hN_psd h0 hSig ht v
  exact (by simpa using hSig₀.dotProduct_mulVec_pos (hw_ne hv) : 0 < w ⬝ᵥ (Sig₀ *ᵥ w)).trans_le hw

end Papers.arxiv_2606_09302
