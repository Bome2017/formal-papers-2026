module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gunnar Birke, Christian Engwer, Sandra May,
   Louis Petri, Hendrik Ranocha, "An Energy-Preserving Domain of Dependence Stabilization for
   the Linear Wave Equation on Cut-Cell Meshes", arXiv:2601.19877,
   https://arxiv.org/abs/2601.19877. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2601_19877.CutCellMesh

/-!
# Base Discontinuous Galerkin Discretization and Cellwise Integration by Parts

Formalizes the base spatial discontinuous Galerkin discretization $a_h$, linear diffusive
stabilization $s_h$ (including Lax--Friedrichs dissipation), numerical fluxes $\mathcal{H}_n$,
surface forms $b_\gamma$ and $b_\gamma^E$, the cellwise integration-by-parts identity
(Lemma 1, `eq: surface forms int by parts`), the repaired cellwise surface decomposition of
$a_h$, and skew-symmetry $a_h(w_h, w_h) = 0$ from Section 2 of Birke, Engwer, May, Petri, and
Ranocha (`arXiv:2601.19877`).

## Main declarations

* `Papers.arxiv_2601_19877.polyPartial`, `fluxDotGrad`, `divFlux`,
  `divFlux_eq_sum_physFlux_polyPartial`, `fluxDotGrad_self_eq_half_add_divFlux`
* `Papers.arxiv_2601_19877.leftTrace`, `rightTrace`, `faceAvg`, `faceJump`
* `Papers.arxiv_2601_19877.DiffusiveOp`, `DiffusiveOp.eval`,
  `inner_diffusiveOp_eval_sub_nonneg`, `zeroDiffusiveOp`, `laxFriedrichsOp`
* `Papers.arxiv_2601_19877.CutCellMesh.extCell`, `CutCellMesh.extCell_spec`,
  `baseBilinearForm`, `baseDissipationForm`, `numFlux`, `numBilinearForm`,
  `numBilinearForm_eq_add`, `IsBaseSemiDiscreteSolution`
* `Papers.arxiv_2601_19877.surfaceForm`, `cellSurfaceForm`, `paperLiteralSurfaceDecomp`,
  `baseBilinearForm_eq_sum_cells`, `cellSurfaceForm_sum_eq_int_by_parts`,
  `int_fluxDotGrad_self`, `baseBilinearForm_self_eq_zero`

## Source correspondence

* `main.tex`:
  `eq:base-bilinear-form`, `eq: base scheme dissipative term`, `eq: lax-friedrichs dissipation`,
  `eq: base scheme`, `eq: surface forms`, and Lemma 1 (`eq: surface forms int by parts`).

## Formalization Notes

* `paperLiteralSurfaceDecomp` records the literal sign placement in the unnumbered cellwise
  decomposition of $a_h$ immediately preceding Lemma 1 in `main.tex` (Section 2.2), where the
  leading minus sign distributes over the surface sums; `baseBilinearForm_eq_sum_cells` proves
  the corrected identity with positive cell-outward surface forms $b_\gamma^E$.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2601_19877

/-! ### 1. Spatial Derivatives, Flux-Gradient Product, and Flux Divergence on `PolyVec r` -/

section PolyCalculus

/-- Spatial partial derivative `∂_k w(x)` of a polynomial state vector `w : PolyVec r` along
coordinate direction `k : Fin 2`. -/
def polyPartial {r : ℕ} (w : PolyVec r) (k : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ (evalPolyVec w) x (EuclideanSpace.single k 1)

theorem polyPartial_def {r : ℕ} (w : PolyVec r) (k : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    polyPartial w k x = fderiv ℝ (evalPolyVec w) x (EuclideanSpace.single k 1) := by rfl

/-- Spatial partial derivatives of a polynomial state vector are `C^n` for every `n : ℕ∞`. -/
theorem contDiff_polyPartial {r : ℕ} (w : PolyVec r) (k : Fin 2) (n : ℕ∞) :
    ContDiff ℝ n (polyPartial w k) := by
  have hsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (evalPolyVec w) :=
    contDiff_evalPolyVec w ((⊤ : ℕ∞) : WithTop ℕ∞)
  have hle : ((n : WithTop ℕ∞) + 1) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    cases n <;> simp
  exact ((hsmooth.comp contDiff_snd).fderiv contDiff_id hle).clm_apply contDiff_const

theorem continuous_polyPartial {r : ℕ} (w : PolyVec r) (k : Fin 2) :
    Continuous (polyPartial w k) :=
  (contDiff_polyPartial w k 0).continuous

@[simp, grind =]
theorem polyPartial_zero (r : ℕ) (k : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    polyPartial (0 : PolyVec r) k x = 0 := by
  have heq : evalPolyVec (0 : PolyVec r) = fun _ ↦ (0 : EuclideanSpace ℝ (Fin 3)) := by
    funext y; simp
  simp [polyPartial_def, heq]

@[simp, grind =]
theorem polyPartial_add {r : ℕ} (u v : PolyVec r) (k : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    polyPartial (u + v) k x = polyPartial u k x + polyPartial v k x := by
  have heq : evalPolyVec (u + v) = evalPolyVec u + evalPolyVec v := by
    funext y; simp
  rw [polyPartial_def, heq,
    fderiv_add (differentiable_evalPolyVec u x) (differentiable_evalPolyVec v x)]
  rfl

@[simp, grind =]
theorem polyPartial_sub {r : ℕ} (u v : PolyVec r) (k : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    polyPartial (u - v) k x = polyPartial u k x - polyPartial v k x := by
  have heq : evalPolyVec (u - v) = evalPolyVec u - evalPolyVec v := by
    funext y; simp
  rw [polyPartial_def, heq,
    fderiv_sub (differentiable_evalPolyVec u x) (differentiable_evalPolyVec v x)]
  rfl

@[simp, grind =]
theorem polyPartial_neg {r : ℕ} (u : PolyVec r) (k : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    polyPartial (-u) k x = -polyPartial u k x := by
  have heq : evalPolyVec (-u) = -evalPolyVec u := by
    funext y; simp
  rw [polyPartial_def, heq, fderiv_neg]
  rfl

@[simp, grind =]
theorem polyPartial_smul {r : ℕ} (a : ℝ) (u : PolyVec r) (k : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    polyPartial (a • u) k x = a • polyPartial u k x := by
  have heq : evalPolyVec (a • u) = a • evalPolyVec u := by
    funext y; simp
  rw [polyPartial_def, heq, fderiv_const_smul (differentiable_evalPolyVec u x)]
  rfl

/-- Contraction `f(u) · ∇w = ∑_{k=0}^1 ⟪f_k(u(x)), ∂_k w(x)⟫` at `x ∈ ℝ²`. -/
def fluxDotGrad {r : ℕ} (c : ℝ) (u w : PolyVec r) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ k : Fin 2, ⟪physFlux c k (evalPolyVec u x), polyPartial w k x⟫

theorem fluxDotGrad_def {r : ℕ} (c : ℝ) (u w : PolyVec r) (x : EuclideanSpace ℝ (Fin 2)) :
    fluxDotGrad c u w x = ∑ k : Fin 2, ⟪physFlux c k (evalPolyVec u x), polyPartial w k x⟫ := by
  rfl

theorem continuous_fluxDotGrad {r : ℕ} (c : ℝ) (u w : PolyVec r) :
    Continuous (fluxDotGrad c u w) := by
  have heq : fluxDotGrad c u w =
      fun x ↦ ⟪physFlux c 0 (evalPolyVec u x), polyPartial w 0 x⟫ +
        ⟪physFlux c 1 (evalPolyVec u x), polyPartial w 1 x⟫ := by
    funext x; simp [fluxDotGrad_def, Fin.sum_univ_two]
  rw [heq]
  exact (((physFlux c 0).toContinuousLinearMap.continuous.comp (continuous_evalPolyVec u)).inner
      (continuous_polyPartial w 0)).add
    (((physFlux c 1).toContinuousLinearMap.continuous.comp (continuous_evalPolyVec u)).inner
      (continuous_polyPartial w 1))

/-- Flux divergence `∇ · f(u)(x) = ∑_{k=0}^1 ∂_k(f_k(u))(x)` at `x ∈ ℝ²`. -/
def divFlux {r : ℕ} (c : ℝ) (u : PolyVec r) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  ∑ k : Fin 2, fderiv ℝ (fun y ↦ physFlux c k (evalPolyVec u y)) x (EuclideanSpace.single k 1)

theorem divFlux_def {r : ℕ} (c : ℝ) (u : PolyVec r) (x : EuclideanSpace ℝ (Fin 2)) :
    divFlux c u x =
      ∑ k : Fin 2,
        fderiv ℝ (fun y ↦ physFlux c k (evalPolyVec u y)) x (EuclideanSpace.single k 1) := by
  rfl

/-- Since `f_k` is linear and constant in space, `∇ · f(u) = ∑_k f_k(∂_k u)`. -/
theorem divFlux_eq_sum_physFlux_polyPartial {r : ℕ} (c : ℝ) (u : PolyVec r)
    (x : EuclideanSpace ℝ (Fin 2)) :
    divFlux c u x = ∑ k : Fin 2, physFlux c k (polyPartial u k x) := by
  rw [divFlux_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let L := (physFlux c k).toContinuousLinearMap
  have hcomp : HasFDerivAt (fun y ↦ L (evalPolyVec u y))
      (L.comp (fderiv ℝ (evalPolyVec u) x)) x :=
    L.hasFDerivAt.comp x (differentiable_evalPolyVec u x).hasFDerivAt
  have hfd : fderiv ℝ (fun y ↦ physFlux c k (evalPolyVec u y)) x =
      L.comp (fderiv ℝ (evalPolyVec u) x) := hcomp.fderiv
  rw [hfd]
  rfl

theorem continuous_divFlux {r : ℕ} (c : ℝ) (u : PolyVec r) :
    Continuous (divFlux c u) := by
  have heq : divFlux c u =
      fun x ↦ physFlux c 0 (polyPartial u 0 x) + physFlux c 1 (polyPartial u 1 x) := by
    funext x; simp [divFlux_eq_sum_physFlux_polyPartial c u x, Fin.sum_univ_two]
  rw [heq]
  exact ((physFlux c 0).toContinuousLinearMap.continuous.comp (continuous_polyPartial u 0)).add
    ((physFlux c 1).toContinuousLinearMap.continuous.comp (continuous_polyPartial u 1))

/-- Symmetry identity `f(w) · ∇w = (1/2) f(w) · ∇w + (1/2) ⟪∇ · f(w), w⟫` from the symmetry
of the linear flux operators `f_k`. -/
theorem fluxDotGrad_self_eq_half_add_divFlux {r : ℕ} (c : ℝ) (w : PolyVec r)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fluxDotGrad c w w x =
      (1 / 2 : ℝ) * fluxDotGrad c w w x + (1 / 2 : ℝ) * ⟪divFlux c w x, evalPolyVec w x⟫ := by
  have hsymm : fluxDotGrad c w w x = ⟪divFlux c w x, evalPolyVec w x⟫ := by
    rw [fluxDotGrad_def, divFlux_eq_sum_physFlux_polyPartial, sum_inner]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_physFlux_symm, real_inner_comm]
  linarith

end PolyCalculus

/-! ### 2. Traces, Averages, and Jumps on Faces -/

section FaceTraces

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}

/-- Left trace `w_γ^L = w|_{E_γ^L}` on face `γ`. -/
def leftTrace (M : CutCellMesh Ω) {r : ℕ} (w : DGFunction M r) (γ : M.Face)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  evalPolyVec (w (M.leftCell γ)) x

/-- Right trace `w_γ^R = w|_{E_γ^R}` on face `γ`. -/
def rightTrace (M : CutCellMesh Ω) {r : ℕ} (w : DGFunction M r) (γ : M.Face)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  evalPolyVec (w (M.rightCell γ)) x

/-- Face average `{{w}}_γ = (1/2)(w_γ^L + w_γ^R)`. -/
def faceAvg (M : CutCellMesh Ω) {r : ℕ} (w : DGFunction M r) (γ : M.Face)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  (1 / 2 : ℝ) • (leftTrace M w γ x + rightTrace M w γ x)

/-- Face jump `[[w]]_γ = w_γ^L - w_γ^R`. -/
def faceJump (M : CutCellMesh Ω) {r : ℕ} (w : DGFunction M r) (γ : M.Face)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  leftTrace M w γ x - rightTrace M w γ x

theorem leftTrace_def (M : CutCellMesh Ω) {r : ℕ} (w : DGFunction M r) (γ : M.Face)
    (x : EuclideanSpace ℝ (Fin 2)) :
    leftTrace M w γ x = evalPolyVec (w (M.leftCell γ)) x := by rfl

theorem rightTrace_def (M : CutCellMesh Ω) {r : ℕ} (w : DGFunction M r) (γ : M.Face)
    (x : EuclideanSpace ℝ (Fin 2)) :
    rightTrace M w γ x = evalPolyVec (w (M.rightCell γ)) x := by rfl

theorem faceAvg_def (M : CutCellMesh Ω) {r : ℕ} (w : DGFunction M r) (γ : M.Face)
    (x : EuclideanSpace ℝ (Fin 2)) :
    faceAvg M w γ x = (1 / 2 : ℝ) • (leftTrace M w γ x + rightTrace M w γ x) := by rfl

theorem faceJump_def (M : CutCellMesh Ω) {r : ℕ} (w : DGFunction M r) (γ : M.Face)
    (x : EuclideanSpace ℝ (Fin 2)) :
    faceJump M w γ x = leftTrace M w γ x - rightTrace M w γ x := by rfl

theorem continuous_leftTrace (M : CutCellMesh Ω) {r : ℕ} (w : DGFunction M r) (γ : M.Face) :
    Continuous (leftTrace M w γ) :=
  continuous_evalPolyVec _

theorem continuous_rightTrace (M : CutCellMesh Ω) {r : ℕ} (w : DGFunction M r) (γ : M.Face) :
    Continuous (rightTrace M w γ) :=
  continuous_evalPolyVec _

theorem continuous_faceAvg (M : CutCellMesh Ω) {r : ℕ} (w : DGFunction M r) (γ : M.Face) :
    Continuous (faceAvg M w γ) :=
  ((continuous_leftTrace M w γ).add (continuous_rightTrace M w γ)).const_smul (1 / 2 : ℝ)

theorem continuous_faceJump (M : CutCellMesh Ω) {r : ℕ} (w : DGFunction M r) (γ : M.Face) :
    Continuous (faceJump M w γ) :=
  (continuous_leftTrace M w γ).sub (continuous_rightTrace M w γ)

@[simp, grind =]
theorem faceJump_zero (M : CutCellMesh Ω) (r : ℕ) (γ : M.Face)
    (x : EuclideanSpace ℝ (Fin 2)) :
    faceJump M (0 : DGFunction M r) γ x = 0 := by
  simp [faceJump_def, leftTrace_def, rightTrace_def]

@[simp, grind =]
theorem faceJump_add (M : CutCellMesh Ω) {r : ℕ} (u v : DGFunction M r) (γ : M.Face)
    (x : EuclideanSpace ℝ (Fin 2)) :
    faceJump M (u + v) γ x = faceJump M u γ x + faceJump M v γ x := by
  simp only [faceJump_def, leftTrace_def, rightTrace_def, Pi.add_apply, evalPolyVec_add]
  abel

@[simp, grind =]
theorem faceJump_smul (M : CutCellMesh Ω) {r : ℕ} (a : ℝ) (u : DGFunction M r) (γ : M.Face)
    (x : EuclideanSpace ℝ (Fin 2)) :
    faceJump M (a • u) γ x = a • faceJump M u γ x := by
  simp only [faceJump_def, leftTrace_def, rightTrace_def, Pi.smul_apply, evalPolyVec_smul,
    smul_sub]

/-- Canonical `ℝ`-linear embedding of `DGFunction M r` into `L²(Ω; ℝ³)`. -/
def toLpLinearMap (M : CutCellMesh Ω) (r : ℕ) :
    DGFunction M r →ₗ[ℝ] Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict Ω) where
  toFun u := (memLp_toL2Fun M u).toLp (toL2Fun M u)
  map_add' u v := by
    ext1
    refine (memLp_toL2Fun M (u + v)).coeFn_toLp.trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
    filter_upwards [(memLp_toL2Fun M u).coeFn_toLp,
      (memLp_toL2Fun M v).coeFn_toLp] with x hxu hxv
    rw [toL2Fun_add, Pi.add_apply, hxu, hxv]
  map_smul' c u := by
    ext1
    refine (memLp_toL2Fun M (c • u)).coeFn_toLp.trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm
    filter_upwards [(memLp_toL2Fun M u).coeFn_toLp] with x hxu
    rw [toL2Fun_smul, Pi.smul_apply, hxu]

theorem toLpLinearMap_apply (M : CutCellMesh Ω) {r : ℕ} (u : DGFunction M r) :
    toLpLinearMap M r u = (memLp_toL2Fun M u).toLp (toL2Fun M u) := by rfl

theorem toLpLinearMap_injective (M : CutCellMesh Ω) (r : ℕ) :
    Function.Injective (toLpLinearMap M r) := fun u v h ↦ by
  funext E
  refine eq_of_evalPolyVec_eqOn_open (M.isOpen_cell E) (M.cell_nonempty E) fun x hx ↦ ?_
  have hcongr : toL2Fun M u =ᵐ[volume.restrict Ω] toL2Fun M v := by
    have h1 := (memLp_toL2Fun M u).coeFn_toLp
    have h2 := (memLp_toL2Fun M v).coeFn_toLp
    have h3 : (memLp_toL2Fun M u).toLp (toL2Fun M u) =ᵐ[volume.restrict Ω]
        (memLp_toL2Fun M v).toLp (toL2Fun M v) := by
      change toLpLinearMap M r u =ᵐ[volume.restrict Ω] toLpLinearMap M r v
      rw [h]
    exact h1.symm.trans (h3.trans h2)
  by_contra hne
  have hopen : IsOpen (M.cell E ∩ {y | evalPolyVec (u E) y ≠ evalPolyVec (v E) y}) :=
    (M.isOpen_cell E).inter
      (isOpen_ne_fun (continuous_evalPolyVec (u E)) (continuous_evalPolyVec (v E)))
  have hpos : 0 < volume (M.cell E ∩ {y | evalPolyVec (u E) y ≠ evalPolyVec (v E) y}) :=
    hopen.measure_pos volume ⟨x, hx, hne⟩
  have hsub : M.cell E ∩ {y | evalPolyVec (u E) y ≠ evalPolyVec (v E) y} ⊆
      Ω ∩ {y | toL2Fun M u y ≠ toL2Fun M v y} := by
    rintro y ⟨hyE, hyne⟩
    simp only [mem_inter_iff, mem_ofPred_eq] at hyne ⊢
    refine ⟨M.cell_subset E hyE, ?_⟩
    rw [toL2Fun_of_mem_cell M u hyE, toL2Fun_of_mem_cell M v hyE]
    exact hyne
  have hnull : volume (Ω ∩ {y | toL2Fun M u y ≠ toL2Fun M v y}) = 0 := by
    rw [EventuallyEq, ae_iff,
      Measure.restrict_apply₀' M.omega_isOpen.measurableSet.nullMeasurableSet] at hcongr
    simpa [inter_comm] using hcongr
  exact hpos.ne' (measure_mono_null hsub hnull)

/-- Canonical `L²(Ω)`-induced normed additive group structure on `DGFunction M r`. -/
scoped instance instNormedAddCommGroupDGFunction (M : CutCellMesh Ω) (r : ℕ) :
    NormedAddCommGroup (DGFunction M r) :=
  NormedAddCommGroup.induced (DGFunction M r)
    (Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict Ω))
    (toLpLinearMap M r) (toLpLinearMap_injective M r)

/-- Canonical `L²(Ω)`-induced real normed space structure on `DGFunction M r`. -/
scoped instance instNormedSpaceDGFunction (M : CutCellMesh Ω) (r : ℕ) :
    NormedSpace ℝ (DGFunction M r) :=
  NormedSpace.induced ℝ (DGFunction M r)
    (Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict Ω))
    (toLpLinearMap M r)

end FaceTraces

/-! ### 3. Linear Diffusive Operator `DiffusiveOp` and Lax--Friedrichs Dissipation -/

section DiffusiveOperator

/-- Linear diffusive operator `S_n(u^μ, u^ν) = S_n^M (u^μ - u^ν)` with `S_n^M` positive
semidefinite for every unit normal `n` (`‖n‖ = 1`). -/
structure DiffusiveOp where
  /-- Matrix `S_n^M ∈ ℝ^{3 × 3}` parameterized by `n ∈ ℝ²`. -/
  mat : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 3) (Fin 3) ℝ
  /-- `S_n^M` is positive semidefinite whenever `‖n‖ = 1`. -/
  posSemidef : ∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 → (mat n).PosSemidef

/-- Evaluate `S_n(u^μ, u^ν) = S_n^M (u^μ - u^ν)` in `EuclideanSpace ℝ (Fin 3)`. -/
def DiffusiveOp.eval (S : DiffusiveOp) (n : EuclideanSpace ℝ (Fin 2))
    (uμ uν : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm (S.mat n *ᵥ (uμ - uν).ofLp)

theorem DiffusiveOp.eval_def (S : DiffusiveOp) (n : EuclideanSpace ℝ (Fin 2))
    (uμ uν : EuclideanSpace ℝ (Fin 3)) :
    S.eval n uμ uν = (WithLp.equiv 2 (Fin 3 → ℝ)).symm (S.mat n *ᵥ (uμ - uν).ofLp) := by rfl

@[simp, grind =]
theorem DiffusiveOp.eval_self (S : DiffusiveOp) (n : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 3)) :
    S.eval n u u = 0 := by
  ext a; simp [DiffusiveOp.eval_def]

theorem DiffusiveOp.eval_swap (S : DiffusiveOp) (n : EuclideanSpace ℝ (Fin 2))
    (uμ uν : EuclideanSpace ℝ (Fin 3)) :
    S.eval n uν uμ = -S.eval n uμ uν := by
  ext a
  have hsub : uν.ofLp - uμ.ofLp = -(uμ.ofLp - uν.ofLp) := by
    ext i; simp
  simp only [DiffusiveOp.eval_def, WithLp.ofLp_sub, hsub, Matrix.mulVec_neg,
    WithLp.equiv_symm_apply, Pi.neg_apply, WithLp.ofLp_neg]

theorem DiffusiveOp.eval_add (S : DiffusiveOp) (n : EuclideanSpace ℝ (Fin 2))
    (u₁ u₂ v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    S.eval n (u₁ + u₂) (v₁ + v₂) = S.eval n u₁ v₁ + S.eval n u₂ v₂ := by
  ext a
  have hsub : ((u₁ + u₂) - (v₁ + v₂)).ofLp = (u₁ - v₁).ofLp + (u₂ - v₂).ofLp := by
    ext i; simp; ring
  simp [DiffusiveOp.eval_def, hsub, Matrix.mulVec_add]

theorem DiffusiveOp.eval_smul (S : DiffusiveOp) (n : EuclideanSpace ℝ (Fin 2)) (a : ℝ)
    (uμ uν : EuclideanSpace ℝ (Fin 3)) :
    S.eval n (a • uμ) (a • uν) = a • S.eval n uμ uν := by
  ext i
  have hsub : (a • uμ - a • uν).ofLp = a • (uμ - uν).ofLp := by
    ext j; simp [mul_sub]
  simp [DiffusiveOp.eval_def, hsub, Matrix.mulVec_smul]

theorem continuous_diffusiveOp_eval (S : DiffusiveOp) (n : EuclideanSpace ℝ (Fin 2))
    {f g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x ↦ S.eval n (f x) (g x) := by
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun v ↦ (WithLp.equiv 2 (Fin 3 → ℝ)).symm (S.mat n *ᵥ v.ofLp)
      map_add' := fun u v ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun a u ↦ by ext i; simp [Matrix.mulVec_smul] }
  have heq : (fun x ↦ S.eval n (f x) (g x)) = fun x ↦ L (f x - g x) := by
    funext x; rfl
  rw [heq]
  exact L.toContinuousLinearMap.continuous.comp (hf.sub hg)

/-- Positive semidefiniteness of `S_n^M` for `‖n‖ = 1` implies `0 ≤ ⟪S_n(u^μ, u^ν), u^μ - u^ν⟫`. -/
theorem inner_diffusiveOp_eval_sub_nonneg (S : DiffusiveOp) {n : EuclideanSpace ℝ (Fin 2)}
    (hn : ‖n‖ = 1) (uμ uν : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ ⟪S.eval n uμ uν, uμ - uν⟫ := by
  let v := (uμ - uν).ofLp
  have hpsd := (S.posSemidef n hn).dotProduct_mulVec_nonneg v
  have hinner : ⟪S.eval n uμ uν, uμ - uν⟫ = star v ⬝ᵥ (S.mat n *ᵥ v) := by
    simp [DiffusiveOp.eval_def, PiLp.inner_apply, dotProduct, v]
  rw [hinner]
  exact hpsd

/-- Zero diffusive operator `S_n = 0`. -/
def zeroDiffusiveOp : DiffusiveOp where
  mat _ := 0
  posSemidef _ _ := Matrix.PosSemidef.zero

@[simp, grind =]
theorem zeroDiffusiveOp_eval (n : EuclideanSpace ℝ (Fin 2))
    (uμ uν : EuclideanSpace ℝ (Fin 3)) :
    zeroDiffusiveOp.eval n uμ uν = 0 := by
  ext a; simp [DiffusiveOp.eval_def, zeroDiffusiveOp]

/-- Lax--Friedrichs diffusive operator `S_n(u^μ, u^ν) = (c / 2)(u^μ - u^ν)` for `c ≥ 0`,
matching `ρ(A_n) = c` (`eq: lax-friedrichs dissipation`). -/
def laxFriedrichsOp (c : ℝ) (hc : 0 ≤ c) : DiffusiveOp where
  mat _ := (c / 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  posSemidef _ _ := by
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun x ↦ ?_⟩
    refine Finsupp.sum_nonneg fun i _ ↦ Finsupp.sum_nonneg fun j _ ↦ ?_
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, star_trivial]
    split_ifs with hij
    · subst hij
      have hsq : x i * (c / 2) * x i = (c / 2) * x i ^ 2 := by ring
      rw [hsq]
      exact mul_nonneg (div_nonneg hc zero_le_two) (sq_nonneg (x i))
    · exact le_rfl

@[simp, grind =]
theorem laxFriedrichsOp_eval (c : ℝ) (hc : 0 ≤ c) (n : EuclideanSpace ℝ (Fin 2))
    (uμ uν : EuclideanSpace ℝ (Fin 3)) :
    (laxFriedrichsOp c hc).eval n uμ uν = (c / 2) • (uμ - uν) := by
  ext a
  simp [DiffusiveOp.eval_def, laxFriedrichsOp, Matrix.smul_mulVec]

end DiffusiveOperator

/-! ### 4. Boundary Cell Selection, Base Forms `a_h`, `s_h`, `a_h^{num}`, and Base Scheme -/

section BaseForms

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}

/-- Unique incident cell `E` of a boundary face `γ ∈ M.extFaces` (defaulting to an arbitrary
cell off `M.extFaces`). -/
def CutCellMesh.extCell (M : CutCellMesh Ω) (γ : M.Face) : M.Cell := by
  classical
  exact if h : ∃ E : M.Cell, γ ∈ M.cellFaces E then h.choose else Classical.arbitrary M.Cell

theorem CutCellMesh.extCell_spec (M : CutCellMesh Ω) {γ : M.Face} (hγ : γ ∈ M.extFaces) :
    γ ∈ M.cellFaces (M.extCell γ) ∧ ∀ E : M.Cell, γ ∈ M.cellFaces E → E = M.extCell γ := by
  classical
  obtain ⟨⟨E₀, hE₀, huniq⟩, -⟩ := M.extFaces_spec γ hγ
  have hex : ∃ E : M.Cell, γ ∈ M.cellFaces E := ⟨E₀, hE₀⟩
  have hmem : γ ∈ M.cellFaces (M.extCell γ) := by
    rw [CutCellMesh.extCell, dite_eq_left hex]
    exact hex.choose_spec
  refine ⟨hmem, fun E hE ↦ ?_⟩
  exact (huniq E hE).trans (huniq (M.extCell γ) hmem).symm

/-- On a face `γ`, polynomial mirroring `mirrorPolyVec` agrees with pointwise state mirroring
`mirrorState`. -/
theorem evalPolyVec_mirrorPolyVec_on_face (M : CutCellMesh Ω) {r : ℕ}
    (u : PolyVec r) (γ : M.Face) {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ M.face γ) :
    evalPolyVec (mirrorPolyVec (M.faceNormal γ) (M.faceOffset γ) u) y =
      mirrorState (M.faceNormal γ) (evalPolyVec u y) :=
  evalPolyVec_mirrorPolyVec_on_hyperplane u (M.face_subset_hyperplane γ hy)

private lemma integrableOn_face_of_continuous (M : CutCellMesh Ω) (γ : M.Face)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f) :
    IntegrableOn f (M.face γ) μHE[1] :=
  let ⟨_, hC⟩ := (M.isCompact_face γ).exists_bound_of_continuousOn hf.continuousOn
  Measure.integrableOn_of_bounded (M.euclideanHausdorffMeasure_face_lt_top γ).ne
    hf.aestronglyMeasurable ((ae_restrict_mem (M.measurableSet_face γ)).mono hC)

private lemma integrableOn_cell_of_continuous (M : CutCellMesh Ω) (E : M.Cell)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f) :
    IntegrableOn f (M.cell E) volume :=
  let ⟨_, hC⟩ := (M.isCompact_closure_cell E).exists_bound_of_continuousOn hf.continuousOn
  Measure.integrableOn_of_bounded
    ((M.isCompact_closure_cell E).measure_lt_top.trans_le' (measure_mono subset_closure)).ne
    hf.aestronglyMeasurable ((ae_restrict_mem (M.measurableSet_cell E)).mono
      fun x hx ↦ hC x (subset_closure hx))

/-- Base central DG bilinear form `a_h(u_h, w_h)` (`eq:base-bilinear-form`). -/
def baseBilinearForm (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (u w : DGFunction M r) : ℝ :=
  - (∑ E : M.Cell, ∫ x in M.cell E, fluxDotGrad c (u E) (w E) x)
    + (∑ γ ∈ M.intFaces, ∫ y in M.face γ,
        ⟪(1 / 2 : ℝ) • (dirFlux c (M.faceNormal γ) (leftTrace M u γ y) +
            dirFlux c (M.faceNormal γ) (rightTrace M u γ y)),
          faceJump M w γ y⟫ ∂μHE[1])
    + ∑ γ ∈ M.extFaces, ∫ y in M.face γ,
        ⟪(1 / 2 : ℝ) • (dirFlux c (M.faceNormal γ) (evalPolyVec (u (M.extCell γ)) y) +
            dirFlux c (M.faceNormal γ)
              (mirrorState (M.faceNormal γ) (evalPolyVec (u (M.extCell γ)) y))),
          evalPolyVec (w (M.extCell γ)) y⟫ ∂μHE[1]

theorem baseBilinearForm_def (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (u w : DGFunction M r) :
    baseBilinearForm M c u w =
      - (∑ E : M.Cell, ∫ x in M.cell E, fluxDotGrad c (u E) (w E) x)
        + (∑ γ ∈ M.intFaces, ∫ y in M.face γ,
            ⟪(1 / 2 : ℝ) • (dirFlux c (M.faceNormal γ) (leftTrace M u γ y) +
                dirFlux c (M.faceNormal γ) (rightTrace M u γ y)),
              faceJump M w γ y⟫ ∂μHE[1])
        + ∑ γ ∈ M.extFaces, ∫ y in M.face γ,
            ⟪(1 / 2 : ℝ) • (dirFlux c (M.faceNormal γ) (evalPolyVec (u (M.extCell γ)) y) +
                dirFlux c (M.faceNormal γ)
                  (mirrorState (M.faceNormal γ) (evalPolyVec (u (M.extCell γ)) y))),
              evalPolyVec (w (M.extCell γ)) y⟫ ∂μHE[1] := by rfl

/-- Base dissipative bilinear form `s_h(u_h, w_h)` (`eq: base scheme dissipative term`). -/
def baseDissipationForm (M : CutCellMesh Ω) {r : ℕ} (S : DiffusiveOp)
    (u w : DGFunction M r) : ℝ :=
  (∑ γ ∈ M.intFaces, ∫ y in M.face γ,
      ⟪S.eval (M.faceNormal γ) (leftTrace M u γ y) (rightTrace M u γ y),
        faceJump M w γ y⟫ ∂μHE[1])
    + ∑ γ ∈ M.extFaces, ∫ y in M.face γ,
        ⟪S.eval (M.faceNormal γ) (evalPolyVec (u (M.extCell γ)) y)
            (mirrorState (M.faceNormal γ) (evalPolyVec (u (M.extCell γ)) y)),
          evalPolyVec (w (M.extCell γ)) y⟫ ∂μHE[1]

theorem baseDissipationForm_def (M : CutCellMesh Ω) {r : ℕ} (S : DiffusiveOp)
    (u w : DGFunction M r) :
    baseDissipationForm M S u w =
      (∑ γ ∈ M.intFaces, ∫ y in M.face γ,
          ⟪S.eval (M.faceNormal γ) (leftTrace M u γ y) (rightTrace M u γ y),
            faceJump M w γ y⟫ ∂μHE[1])
        + ∑ γ ∈ M.extFaces, ∫ y in M.face γ,
            ⟪S.eval (M.faceNormal γ) (evalPolyVec (u (M.extCell γ)) y)
                (mirrorState (M.faceNormal γ) (evalPolyVec (u (M.extCell γ)) y)),
              evalPolyVec (w (M.extCell γ)) y⟫ ∂μHE[1] := by rfl

@[simp, grind =]
theorem baseDissipationForm_zeroDiffusiveOp (M : CutCellMesh Ω) {r : ℕ}
    (u w : DGFunction M r) :
    baseDissipationForm M zeroDiffusiveOp u w = 0 := by
  simp [baseDissipationForm_def]

/-- Numerical flux `H_n(u^μ, u^ν) = (1/2)[f_n(u^μ) + f_n(u^ν)] + S_n(u^μ, u^ν)`. -/
def numFlux (c : ℝ) (S : DiffusiveOp) (n : EuclideanSpace ℝ (Fin 2))
    (uμ uν : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (1 / 2 : ℝ) • (dirFlux c n uμ + dirFlux c n uν) + S.eval n uμ uν

theorem numFlux_def (c : ℝ) (S : DiffusiveOp) (n : EuclideanSpace ℝ (Fin 2))
    (uμ uν : EuclideanSpace ℝ (Fin 3)) :
    numFlux c S n uμ uν =
      (1 / 2 : ℝ) • (dirFlux c n uμ + dirFlux c n uν) + S.eval n uμ uν := by rfl

/-- Total base numerical-flux bilinear form `a_h^{num}(u_h, w_h)`. -/
def numBilinearForm (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (S : DiffusiveOp)
    (u w : DGFunction M r) : ℝ :=
  - (∑ E : M.Cell, ∫ x in M.cell E, fluxDotGrad c (u E) (w E) x)
    + (∑ γ ∈ M.intFaces, ∫ y in M.face γ,
        ⟪numFlux c S (M.faceNormal γ) (leftTrace M u γ y) (rightTrace M u γ y),
          faceJump M w γ y⟫ ∂μHE[1])
    + ∑ γ ∈ M.extFaces, ∫ y in M.face γ,
        ⟪numFlux c S (M.faceNormal γ) (evalPolyVec (u (M.extCell γ)) y)
            (mirrorState (M.faceNormal γ) (evalPolyVec (u (M.extCell γ)) y)),
          evalPolyVec (w (M.extCell γ)) y⟫ ∂μHE[1]

theorem numBilinearForm_def (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (S : DiffusiveOp)
    (u w : DGFunction M r) :
    numBilinearForm M c S u w =
      - (∑ E : M.Cell, ∫ x in M.cell E, fluxDotGrad c (u E) (w E) x)
        + (∑ γ ∈ M.intFaces, ∫ y in M.face γ,
            ⟪numFlux c S (M.faceNormal γ) (leftTrace M u γ y) (rightTrace M u γ y),
              faceJump M w γ y⟫ ∂μHE[1])
        + ∑ γ ∈ M.extFaces, ∫ y in M.face γ,
            ⟪numFlux c S (M.faceNormal γ) (evalPolyVec (u (M.extCell γ)) y)
                (mirrorState (M.faceNormal γ) (evalPolyVec (u (M.extCell γ)) y)),
              evalPolyVec (w (M.extCell γ)) y⟫ ∂μHE[1] := by rfl

/-- Splitting `a_h^{num}(u_h, w_h) = a_h(u_h, w_h) + s_h(u_h, w_h)`. -/
theorem numBilinearForm_eq_add (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (S : DiffusiveOp)
    (u w : DGFunction M r) :
    numBilinearForm M c S u w = baseBilinearForm M c u w + baseDissipationForm M S u w := by
  rw [numBilinearForm_def, baseBilinearForm_def, baseDissipationForm_def]
  have hint_int (γ : M.Face) :
      ∫ y in M.face γ,
        ⟪numFlux c S (M.faceNormal γ) (leftTrace M u γ y) (rightTrace M u γ y),
          faceJump M w γ y⟫ ∂μHE[1] =
      (∫ y in M.face γ,
        ⟪(1 / 2 : ℝ) • (dirFlux c (M.faceNormal γ) (leftTrace M u γ y) +
            dirFlux c (M.faceNormal γ) (rightTrace M u γ y)),
          faceJump M w γ y⟫ ∂μHE[1]) +
      ∫ y in M.face γ,
        ⟪S.eval (M.faceNormal γ) (leftTrace M u γ y) (rightTrace M u γ y),
          faceJump M w γ y⟫ ∂μHE[1] := by
    simp_rw [numFlux_def, inner_add_left]
    refine integral_add (integrableOn_face_of_continuous M γ ?_)
      (integrableOn_face_of_continuous M γ ?_)
    · exact (((((dirFlux c (M.faceNormal γ)).toContinuousLinearMap.continuous.comp
          (continuous_leftTrace M u γ)).add
        ((dirFlux c (M.faceNormal γ)).toContinuousLinearMap.continuous.comp
          (continuous_rightTrace M u γ))).const_smul (1 / 2 : ℝ))).inner
        (continuous_faceJump M w γ)
    · exact (continuous_diffusiveOp_eval S (M.faceNormal γ)
        (continuous_leftTrace M u γ) (continuous_rightTrace M u γ)).inner
        (continuous_faceJump M w γ)
  have hint_ext (γ : M.Face) :
      ∫ y in M.face γ,
        ⟪numFlux c S (M.faceNormal γ) (evalPolyVec (u (M.extCell γ)) y)
            (mirrorState (M.faceNormal γ) (evalPolyVec (u (M.extCell γ)) y)),
          evalPolyVec (w (M.extCell γ)) y⟫ ∂μHE[1] =
      (∫ y in M.face γ,
        ⟪(1 / 2 : ℝ) • (dirFlux c (M.faceNormal γ) (evalPolyVec (u (M.extCell γ)) y) +
            dirFlux c (M.faceNormal γ)
              (mirrorState (M.faceNormal γ) (evalPolyVec (u (M.extCell γ)) y))),
          evalPolyVec (w (M.extCell γ)) y⟫ ∂μHE[1]) +
      ∫ y in M.face γ,
        ⟪S.eval (M.faceNormal γ) (evalPolyVec (u (M.extCell γ)) y)
            (mirrorState (M.faceNormal γ) (evalPolyVec (u (M.extCell γ)) y)),
          evalPolyVec (w (M.extCell γ)) y⟫ ∂μHE[1] := by
    simp_rw [numFlux_def, inner_add_left]
    have hu_cont := continuous_evalPolyVec (u (M.extCell γ))
    have hm_cont := (mirrorState (M.faceNormal γ)).toContinuousLinearMap.continuous.comp hu_cont
    have hw_cont := continuous_evalPolyVec (w (M.extCell γ))
    refine integral_add (integrableOn_face_of_continuous M γ ?_)
      (integrableOn_face_of_continuous M γ ?_)
    · exact (((((dirFlux c (M.faceNormal γ)).toContinuousLinearMap.continuous.comp hu_cont).add
        ((dirFlux c (M.faceNormal γ)).toContinuousLinearMap.continuous.comp
          hm_cont)).const_smul (1 / 2 : ℝ))).inner hw_cont
    · exact (continuous_diffusiveOp_eval S (M.faceNormal γ) hu_cont hm_cont).inner hw_cont
  simp_rw [hint_int, hint_ext]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

/-- Base semi-discrete DG scheme (`eq: base scheme`):
`⟨∂_t u_h(t), w_h⟩_{L²(Ω)} + a_h(u_h(t), w_h) + s_h(u_h(t), w_h) = 0` for all `w_h ∈ V_h^r`. -/
def IsBaseSemiDiscreteSolution (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (S : DiffusiveOp)
    (u : ℝ → DGFunction M r) : Prop :=
  Differentiable ℝ u ∧
    ∀ t : ℝ, ∀ w : DGFunction M r,
      l2Inner M (deriv u t) w + baseBilinearForm M c (u t) w +
        baseDissipationForm M S (u t) w = 0

theorem IsBaseSemiDiscreteSolution_def (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (S : DiffusiveOp)
    (u : ℝ → DGFunction M r) :
    IsBaseSemiDiscreteSolution M c S u =
      (Differentiable ℝ u ∧
        ∀ t : ℝ, ∀ w : DGFunction M r,
          l2Inner M (deriv u t) w + baseBilinearForm M c (u t) w +
            baseDissipationForm M S (u t) w = 0) := by rfl

@[simp]
theorem isBaseSemiDiscreteSolution_iff (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (S : DiffusiveOp)
    (u : ℝ → DGFunction M r) :
    IsBaseSemiDiscreteSolution M c S u ↔
      Differentiable ℝ u ∧
        ∀ t : ℝ, ∀ w : DGFunction M r,
          l2Inner M (deriv u t) w + baseBilinearForm M c (u t) w +
            baseDissipationForm M S (u t) w = 0 :=
  Iff.rfl

end BaseForms

/-! ### 5. Surface Forms `b_γ`, `b_γ^E`, Cellwise Decomposition, Lemma 1, and `a_h(w, w) = 0` -/

section SurfaceFormsAndLemma1

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}

/-- Face-oriented central surface form `b_γ(u^μ, u^ν, w)` (`eq: surface forms`). -/
def surfaceForm (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (γ : M.Face) (uμ uν w : PolyVec r) : ℝ :=
  ∫ y in M.face γ,
    ⟪(1 / 2 : ℝ) • (dirFlux c (M.faceNormal γ) (evalPolyVec uμ y) +
        dirFlux c (M.faceNormal γ) (evalPolyVec uν y)),
      evalPolyVec w y⟫ ∂μHE[1]

/-- Cell-oriented central surface form `b_γ^E(u^μ, u^ν, w)` with outward normal `n_E|_γ`. -/
def cellSurfaceForm (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (E : M.Cell) (γ : M.Face)
    (uμ uν w : PolyVec r) : ℝ :=
  ∫ y in M.face γ,
    ⟪(1 / 2 : ℝ) • (dirFlux c (M.outNormal E γ) (evalPolyVec uμ y) +
        dirFlux c (M.outNormal E γ) (evalPolyVec uν y)),
      evalPolyVec w y⟫ ∂μHE[1]

theorem surfaceForm_def (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (γ : M.Face)
    (uμ uν w : PolyVec r) :
    surfaceForm M c γ uμ uν w =
      ∫ y in M.face γ,
        ⟪(1 / 2 : ℝ) • (dirFlux c (M.faceNormal γ) (evalPolyVec uμ y) +
            dirFlux c (M.faceNormal γ) (evalPolyVec uν y)),
          evalPolyVec w y⟫ ∂μHE[1] := by rfl

theorem cellSurfaceForm_def (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (E : M.Cell) (γ : M.Face)
    (uμ uν w : PolyVec r) :
    cellSurfaceForm M c E γ uμ uν w =
      ∫ y in M.face γ,
        ⟪(1 / 2 : ℝ) • (dirFlux c (M.outNormal E γ) (evalPolyVec uμ y) +
            dirFlux c (M.outNormal E γ) (evalPolyVec uν y)),
          evalPolyVec w y⟫ ∂μHE[1] := by rfl

private lemma integrableOn_cellSurface_integrand (M : CutCellMesh Ω) {r : ℕ} (c : ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) (γ : M.Face) (uμ uν w : PolyVec r) :
    IntegrableOn (fun y ↦
      ⟪(1 / 2 : ℝ) • (dirFlux c n (evalPolyVec uμ y) + dirFlux c n (evalPolyVec uν y)),
        evalPolyVec w y⟫) (M.face γ) μHE[1] := by
  refine integrableOn_face_of_continuous M γ ?_
  exact (((((dirFlux c n).toContinuousLinearMap.continuous.comp (continuous_evalPolyVec uμ)).add
      ((dirFlux c n).toContinuousLinearMap.continuous.comp
        (continuous_evalPolyVec uν))).const_smul (1 / 2 : ℝ))).inner (continuous_evalPolyVec w)

theorem cellSurfaceForm_comm (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (E : M.Cell) (γ : M.Face)
    (uμ uν w : PolyVec r) :
    cellSurfaceForm M c E γ uμ uν w = cellSurfaceForm M c E γ uν uμ w := by
  simp only [cellSurfaceForm_def, add_comm]

@[simp, grind =]
theorem cellSurfaceForm_zero_right (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (E : M.Cell)
    (γ : M.Face) (uμ uν : PolyVec r) :
    cellSurfaceForm M c E γ uμ uν (0 : PolyVec r) = 0 := by
  simp [cellSurfaceForm_def]

theorem cellSurfaceForm_add_right (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (E : M.Cell)
    (γ : M.Face) (uμ uν w₁ w₂ : PolyVec r) :
    cellSurfaceForm M c E γ uμ uν (w₁ + w₂) =
      cellSurfaceForm M c E γ uμ uν w₁ + cellSurfaceForm M c E γ uμ uν w₂ := by
  simp only [cellSurfaceForm_def, evalPolyVec_add, inner_add_right]
  exact integral_add
    (integrableOn_cellSurface_integrand M c (M.outNormal E γ) γ uμ uν w₁)
    (integrableOn_cellSurface_integrand M c (M.outNormal E γ) γ uμ uν w₂)

theorem cellSurfaceForm_sub_right (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (E : M.Cell)
    (γ : M.Face) (uμ uν w₁ w₂ : PolyVec r) :
    cellSurfaceForm M c E γ uμ uν (w₁ - w₂) =
      cellSurfaceForm M c E γ uμ uν w₁ - cellSurfaceForm M c E γ uμ uν w₂ := by
  simp only [cellSurfaceForm_def, evalPolyVec_sub, inner_sub_right]
  exact integral_sub
    (integrableOn_cellSurface_integrand M c (M.outNormal E γ) γ uμ uν w₁)
    (integrableOn_cellSurface_integrand M c (M.outNormal E γ) γ uμ uν w₂)

theorem cellSurfaceForm_smul_right (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (E : M.Cell)
    (γ : M.Face) (a : ℝ) (uμ uν w : PolyVec r) :
    cellSurfaceForm M c E γ uμ uν (a • w) = a * cellSurfaceForm M c E γ uμ uν w := by
  simp only [cellSurfaceForm_def, evalPolyVec_smul, real_inner_smul_right, integral_const_mul]

theorem cellSurfaceForm_neg_right (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (E : M.Cell)
    (γ : M.Face) (uμ uν w : PolyVec r) :
    cellSurfaceForm M c E γ uμ uν (-w) = -cellSurfaceForm M c E γ uμ uν w := by
  have hneg : (-w : PolyVec r) = (-1 : ℝ) • w := by ext a : 1; simp
  rw [hneg, cellSurfaceForm_smul_right]
  ring

theorem cellSurfaceForm_neg_normal (M : CutCellMesh Ω) {r : ℕ} (c : ℝ)
    {E₁ E₂ : M.Cell} {γ : M.Face} (hne : E₁ ≠ E₂)
    (hE₁ : γ ∈ M.cellFaces E₁) (hE₂ : γ ∈ M.cellFaces E₂) (uμ uν w : PolyVec r) :
    cellSurfaceForm M c E₂ γ uμ uν w = -cellSurfaceForm M c E₁ γ uμ uν w := by
  simp only [cellSurfaceForm_def, M.outNormal_int_neg hne hE₁ hE₂, dirFlux_neg,
    LinearMap.neg_apply, ← neg_add, smul_neg, inner_neg_left, integral_neg]

theorem cellSurfaceForm_self_split (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (E : M.Cell)
    (γ : M.Face) (uμ uν w : PolyVec r) :
    cellSurfaceForm M c E γ uμ uν w =
      (1 / 2 : ℝ) * cellSurfaceForm M c E γ uμ uμ w +
        (1 / 2 : ℝ) * cellSurfaceForm M c E γ uν uν w := by
  have h1 := integrableOn_cellSurface_integrand M c (M.outNormal E γ) γ uμ uμ w
  have h2 := integrableOn_cellSurface_integrand M c (M.outNormal E γ) γ uν uν w
  simp only [cellSurfaceForm_def]
  have hpt : (fun y ↦
      ⟪(1 / 2 : ℝ) • (dirFlux c (M.outNormal E γ) (evalPolyVec uμ y) +
          dirFlux c (M.outNormal E γ) (evalPolyVec uν y)),
        evalPolyVec w y⟫) =
      fun y ↦
        (1 / 2 : ℝ) * ⟪(1 / 2 : ℝ) • (dirFlux c (M.outNormal E γ) (evalPolyVec uμ y) +
            dirFlux c (M.outNormal E γ) (evalPolyVec uμ y)),
          evalPolyVec w y⟫ +
        (1 / 2 : ℝ) * ⟪(1 / 2 : ℝ) • (dirFlux c (M.outNormal E γ) (evalPolyVec uν y) +
            dirFlux c (M.outNormal E γ) (evalPolyVec uν y)),
          evalPolyVec w y⟫ := by
    funext y
    simp only [smul_add, inner_add_left, real_inner_smul_left]
    ring
  rw [hpt, integral_add (h1.const_mul _) (h2.const_mul _),
    integral_const_mul, integral_const_mul]

theorem cellSurfaceForm_self_symm (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (E : M.Cell)
    (γ : M.Face) (uμ uν : PolyVec r) :
    cellSurfaceForm M c E γ uμ uμ uν = cellSurfaceForm M c E γ uν uν uμ := by
  simp only [cellSurfaceForm_def]
  congr 1 with y
  have h2 : ∀ z : EuclideanSpace ℝ (Fin 3), (1 / 2 : ℝ) • (z + z) = z := fun z ↦ by
    rw [← two_smul ℝ z, smul_smul]; norm_num
  rw [h2, h2, inner_dirFlux_symm, real_inner_comm]

theorem cellSurfaceForm_eq_surfaceForm_of_mem_extFaces (M : CutCellMesh Ω) {r : ℕ} (c : ℝ)
    {γ : M.Face} (hγ : γ ∈ M.extFaces) {E : M.Cell} (hE : γ ∈ M.cellFaces E)
    (uμ uν w : PolyVec r) :
    cellSurfaceForm M c E γ uμ uν w = surfaceForm M c γ uμ uν w := by
  simp only [cellSurfaceForm_def, surfaceForm_def, M.extFace_normal_eq γ hγ E hE]

/-- On an internal face `γ` shared by distinct cells `E` and `E'`, the face-jump flux integral
equals `b_γ^E(u_E, u_{E'}, w_E - w_{E'})` regardless of left/right orientation. -/
theorem intFace_flux_jump_eq_cellSurfaceForm (M : CutCellMesh Ω) {r : ℕ} (c : ℝ)
    {γ : M.Face} (hγ : γ ∈ M.intFaces) {E E' : M.Cell} (hne : E ≠ E')
    (hE : γ ∈ M.cellFaces E) (hE' : γ ∈ M.cellFaces E') (u w : DGFunction M r) :
    ∫ y in M.face γ,
      ⟪(1 / 2 : ℝ) • (dirFlux c (M.faceNormal γ) (leftTrace M u γ y) +
          dirFlux c (M.faceNormal γ) (rightTrace M u γ y)),
        faceJump M w γ y⟫ ∂μHE[1] =
      cellSurfaceForm M c E γ (u E) (u E') (w E - w E') := by
  rcases M.eq_leftCell_or_rightCell hγ hE with rfl | rfl
  · have hE'R : E' = M.rightCell γ :=
      (M.eq_leftCell_or_rightCell hγ hE').resolve_left hne.symm
    subst hE'R
    simp only [cellSurfaceForm_def, ← M.intFace_normal_eq γ hγ, leftTrace_def, rightTrace_def,
      faceJump_def, evalPolyVec_sub]
  · have hE'L : E' = M.leftCell γ :=
      (M.eq_leftCell_or_rightCell hγ hE').resolve_right hne.symm
    subst hE'L
    rw [cellSurfaceForm_neg_normal M c hne.symm hE' hE, cellSurfaceForm_def, ← integral_neg]
    refine setIntegral_congr_fun (M.measurableSet_face γ) fun y _ ↦ ?_
    simp only [← M.intFace_normal_eq γ hγ, leftTrace_def, rightTrace_def, faceJump_def,
      evalPolyVec_sub]
    rw [add_comm (dirFlux c (M.faceNormal γ) (evalPolyVec (u (M.leftCell γ)) y)),
      ← neg_sub (evalPolyVec (w (M.leftCell γ)) y) (evalPolyVec (w (M.rightCell γ)) y),
      inner_neg_right, neg_neg]

/-- Splitting an internal-face jump integral into its two cell-outward surface contributions. -/
theorem intFace_flux_jump_eq_cellSurfaceForm_add (M : CutCellMesh Ω) {r : ℕ} (c : ℝ)
    {γ : M.Face} (hγ : γ ∈ M.intFaces) (u w : DGFunction M r) :
    ∫ y in M.face γ,
      ⟪(1 / 2 : ℝ) • (dirFlux c (M.faceNormal γ) (leftTrace M u γ y) +
          dirFlux c (M.faceNormal γ) (rightTrace M u γ y)),
        faceJump M w γ y⟫ ∂μHE[1] =
      cellSurfaceForm M c (M.leftCell γ) γ (u (M.leftCell γ)) (u (M.rightCell γ))
        (w (M.leftCell γ)) +
      cellSurfaceForm M c (M.rightCell γ) γ (u (M.leftCell γ)) (u (M.rightCell γ))
        (w (M.rightCell γ)) := by
  rw [intFace_flux_jump_eq_cellSurfaceForm M c hγ (M.leftCell_ne_rightCell γ hγ)
      (M.leftCell_mem_cellFaces γ hγ) (M.rightCell_mem_cellFaces γ hγ),
    cellSurfaceForm_sub_right, sub_eq_add_neg,
    cellSurfaceForm_neg_normal M c (M.leftCell_ne_rightCell γ hγ)
      (M.leftCell_mem_cellFaces γ hγ) (M.rightCell_mem_cellFaces γ hγ)]

private lemma sum_cell_intFaces_eq (M : CutCellMesh Ω) [DecidableEq M.Face]
    (f : M.Cell → M.Face → ℝ) :
    ∑ E : M.Cell, ∑ γ ∈ M.cellFaces E ∩ M.intFaces, f E γ =
      ∑ γ ∈ M.intFaces, (f (M.leftCell γ) γ + f (M.rightCell γ) γ) := by
  classical
  have h1 : ∀ E : M.Cell,
      ∑ γ ∈ M.cellFaces E ∩ M.intFaces, f E γ =
        ∑ γ ∈ M.intFaces, if γ ∈ M.cellFaces E then f E γ else 0 := fun E ↦ by
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  have hpair : ∑ E : M.Cell, (if γ ∈ M.cellFaces E then f E γ else 0) =
      ∑ E ∈ ({M.leftCell γ, M.rightCell γ} : Finset M.Cell),
        (if γ ∈ M.cellFaces E then f E γ else 0) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun E _ hnot ↦ ?_).symm
    rw [ite_eq_right_iff]
    intro hmem
    exfalso
    rcases M.eq_leftCell_or_rightCell hγ hmem with rfl | rfl <;> simp at hnot
  rw [hpair, Finset.sum_pair (M.leftCell_ne_rightCell γ hγ),
    ite_eq_left_iff.mpr fun h ↦ absurd (M.leftCell_mem_cellFaces γ hγ) h,
    ite_eq_left_iff.mpr fun h ↦ absurd (M.rightCell_mem_cellFaces γ hγ) h]

private lemma sum_cell_extFaces_eq (M : CutCellMesh Ω) [DecidableEq M.Face]
    (f : M.Cell → M.Face → ℝ) :
    ∑ E : M.Cell, ∑ γ ∈ M.cellFaces E ∩ M.extFaces, f E γ =
      ∑ γ ∈ M.extFaces, f (M.extCell γ) γ := by
  classical
  have h1 : ∀ E : M.Cell,
      ∑ γ ∈ M.cellFaces E ∩ M.extFaces, f E γ =
        ∑ γ ∈ M.extFaces, if γ ∈ M.cellFaces E then f E γ else 0 := fun E ↦ by
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  obtain ⟨hmem, huniq⟩ := M.extCell_spec hγ
  rw [Finset.sum_eq_single (M.extCell γ)
    (fun E _ hne ↦ ite_eq_right_iff.mpr fun hE ↦ absurd (huniq E hE) hne)
    (fun hnot ↦ absurd (Finset.mem_univ _) hnot),
    ite_eq_left_iff.mpr fun h ↦ absurd hmem h]

/-- Repaired cellwise decomposition of the base bilinear form `a_h(u_h, w_h)` using cell-outward
surface forms `b_γ^E`. -/
theorem baseBilinearForm_eq_sum_cells (M : CutCellMesh Ω) [DecidableEq M.Face] {r : ℕ}
    (c : ℝ) (u w : DGFunction M r) :
    baseBilinearForm M c u w =
      ∑ E : M.Cell,
        (- (∫ x in M.cell E, fluxDotGrad c (u E) (w E) x)
         + (∑ γ ∈ M.cellFaces E ∩ M.intFaces,
             cellSurfaceForm M c E γ (u (M.leftCell γ)) (u (M.rightCell γ)) (w E))
         + ∑ γ ∈ M.cellFaces E ∩ M.extFaces,
             cellSurfaceForm M c E γ (u E)
               (mirrorPolyVec (M.faceNormal γ) (M.faceOffset γ) (u E)) (w E)) := by
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [sum_cell_intFaces_eq, sum_cell_extFaces_eq, baseBilinearForm_def]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    exact intFace_flux_jump_eq_cellSurfaceForm_add M c hγ u w
  · refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    obtain ⟨hmem, -⟩ := M.extCell_spec hγ
    rw [cellSurfaceForm_eq_surfaceForm_of_mem_extFaces M c hγ hmem, surfaceForm_def]
    refine setIntegral_congr_fun (M.measurableSet_face γ) fun y hy ↦ ?_
    rw [evalPolyVec_mirrorPolyVec_on_face M (u (M.extCell γ)) γ hy]

/-- Literal cellwise surface decomposition written in `main.tex` (Section 2.2), where the
leading minus sign erroneously distributes over the surface sums instead of applying only to
the volume integral (repaired in `baseBilinearForm_eq_sum_cells`). -/
def paperLiteralSurfaceDecomp (M : CutCellMesh Ω) [DecidableEq M.Face] {r : ℕ}
    (c : ℝ) (u w : DGFunction M r) : ℝ :=
  - ∑ E : M.Cell,
    ((∫ x in M.cell E, fluxDotGrad c (u E) (w E) x)
     + (∑ γ ∈ M.cellFaces E ∩ M.intFaces,
         surfaceForm M c γ (u (M.leftCell γ)) (u (M.rightCell γ)) (w E))
     + ∑ γ ∈ M.cellFaces E ∩ M.extFaces,
         surfaceForm M c γ (u E)
           (mirrorPolyVec (M.faceNormal γ) (M.faceOffset γ) (u E)) (w E))

private lemma cellSurfaceForm_self_sum_eq (M : CutCellMesh Ω) {r : ℕ} (c : ℝ)
    (E : M.Cell) (u w : PolyVec r) :
    ∑ γ ∈ M.cellFaces E, cellSurfaceForm M c E γ u u w =
      (∫ x in M.cell E, fluxDotGrad c u w x) +
        ∫ x in M.cell E, ⟪divFlux c u x, evalPolyVec w x⟫ := by
  have hk_step (k : Fin 2) :
      (∫ x in M.cell E, ⟪physFlux c k (polyPartial u k x), evalPolyVec w x⟫) +
        (∫ x in M.cell E, ⟪physFlux c k (evalPolyVec u x), polyPartial w k x⟫) =
      ∑ γ ∈ M.cellFaces E, M.outNormal E γ k *
        ∫ y in M.face γ, ⟪physFlux c k (evalPolyVec u y), evalPolyVec w y⟫ ∂μHE[1] := by
    let L := (physFlux c k).toContinuousLinearMap
    let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ ⟪L (evalPolyVec u x), evalPolyVec w x⟫
    have hg : ContDiff ℝ 1 g :=
      ContDiff.inner (𝕜 := ℝ) (L.contDiff.comp (contDiff_evalPolyVec u 1))
        (contDiff_evalPolyVec w 1)
    have hfd (x : EuclideanSpace ℝ (Fin 2)) :
        fderiv ℝ g x (EuclideanSpace.single k 1) =
          ⟪physFlux c k (polyPartial u k x), evalPolyVec w x⟫ +
          ⟪physFlux c k (evalPolyVec u x), polyPartial w k x⟫ := by
      have hF : HasFDerivAt (fun y ↦ L (evalPolyVec u y))
          (L.comp (fderiv ℝ (evalPolyVec u) x)) x :=
        L.hasFDerivAt.comp x (differentiable_evalPolyVec u x).hasFDerivAt
      have hG : HasFDerivAt (evalPolyVec w) (fderiv ℝ (evalPolyVec w) x) x :=
        (differentiable_evalPolyVec w x).hasFDerivAt
      have hfg := (HasFDerivAt.inner (𝕜 := ℝ) hF hG).fderiv
      change fderiv ℝ (fun y ↦ ⟪L (evalPolyVec u y), evalPolyVec w y⟫) x
        (EuclideanSpace.single k 1) = _
      rw [hfg]
      simp only [fderivInnerCLM_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply]
      rw [add_comm]
      rfl
    have hgg := M.setIntegral_cell_fderiv_apply E hg (EuclideanSpace.single k 1)
    simp_rw [hfd] at hgg
    have h1 : IntegrableOn (fun x ↦ ⟪physFlux c k (polyPartial u k x), evalPolyVec w x⟫)
        (M.cell E) volume :=
      integrableOn_cell_of_continuous M E
        ((L.continuous.comp (continuous_polyPartial u k)).inner (continuous_evalPolyVec w))
    have h2 : IntegrableOn (fun x ↦ ⟪physFlux c k (evalPolyVec u x), polyPartial w k x⟫)
        (M.cell E) volume :=
      integrableOn_cell_of_continuous M E
        ((L.continuous.comp (continuous_evalPolyVec u)).inner (continuous_polyPartial w k))
    rw [integral_add h1 h2] at hgg
    rw [hgg]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    have hinner : ⟪EuclideanSpace.single (𝕜 := ℝ) k (1 : ℝ), M.outNormal E γ⟫ =
        M.outNormal E γ k := by
      simp [PiLp.inner_apply]
    rw [hinner]
    rfl
  have hsum := Finset.sum_congr rfl fun k (_ : k ∈ (Finset.univ : Finset (Fin 2))) ↦ hk_step k
  rw [Finset.sum_add_distrib, Finset.sum_comm] at hsum
  have hlhs1 : ∑ k : Fin 2, ∫ x in M.cell E, ⟪physFlux c k (polyPartial u k x), evalPolyVec w x⟫ =
      ∫ x in M.cell E, ⟪divFlux c u x, evalPolyVec w x⟫ := by
    simp only [Fin.sum_univ_two]
    have hi0 : IntegrableOn (fun x ↦ ⟪physFlux c 0 (polyPartial u 0 x), evalPolyVec w x⟫)
        (M.cell E) volume :=
      integrableOn_cell_of_continuous M E
        (((physFlux c 0).toContinuousLinearMap.continuous.comp (continuous_polyPartial u 0)).inner
          (continuous_evalPolyVec w))
    have hi1 : IntegrableOn (fun x ↦ ⟪physFlux c 1 (polyPartial u 1 x), evalPolyVec w x⟫)
        (M.cell E) volume :=
      integrableOn_cell_of_continuous M E
        (((physFlux c 1).toContinuousLinearMap.continuous.comp (continuous_polyPartial u 1)).inner
          (continuous_evalPolyVec w))
    rw [← integral_add hi0 hi1]
    refine setIntegral_congr_fun (M.measurableSet_cell E) fun x _ ↦ ?_
    rw [divFlux_eq_sum_physFlux_polyPartial, sum_inner, Fin.sum_univ_two]
  have hlhs2 : ∑ k : Fin 2, ∫ x in M.cell E, ⟪physFlux c k (evalPolyVec u x), polyPartial w k x⟫ =
      ∫ x in M.cell E, fluxDotGrad c u w x := by
    simp only [Fin.sum_univ_two]
    have hi0 : IntegrableOn (fun x ↦ ⟪physFlux c 0 (evalPolyVec u x), polyPartial w 0 x⟫)
        (M.cell E) volume :=
      integrableOn_cell_of_continuous M E
        (((physFlux c 0).toContinuousLinearMap.continuous.comp (continuous_evalPolyVec u)).inner
          (continuous_polyPartial w 0))
    have hi1 : IntegrableOn (fun x ↦ ⟪physFlux c 1 (evalPolyVec u x), polyPartial w 1 x⟫)
        (M.cell E) volume :=
      integrableOn_cell_of_continuous M E
        (((physFlux c 1).toContinuousLinearMap.continuous.comp (continuous_evalPolyVec u)).inner
          (continuous_polyPartial w 1))
    rw [← integral_add hi0 hi1]
    refine setIntegral_congr_fun (M.measurableSet_cell E) fun x _ ↦ ?_
    rw [fluxDotGrad_def, Fin.sum_univ_two]
  have hrhs : ∑ γ ∈ M.cellFaces E, ∑ k : Fin 2, M.outNormal E γ k *
      ∫ y in M.face γ, ⟪physFlux c k (evalPolyVec u y), evalPolyVec w y⟫ ∂μHE[1] =
      ∑ γ ∈ M.cellFaces E, cellSurfaceForm M c E γ u u w := by
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    have hint_k (k : Fin 2) :
        IntegrableOn (fun y ↦
          ⟪(M.outNormal E γ k : ℝ) • physFlux c k (evalPolyVec u y), evalPolyVec w y⟫)
          (M.face γ) μHE[1] :=
      integrableOn_face_of_continuous M γ
        ((((physFlux c k).toContinuousLinearMap.continuous.comp
          (continuous_evalPolyVec u)).const_smul (M.outNormal E γ k : ℝ)).inner
          (continuous_evalPolyVec w))
    simp only [Fin.sum_univ_two, ← integral_const_mul, ← real_inner_smul_left]
    rw [← integral_add (hint_k 0) (hint_k 1), cellSurfaceForm_def]
    refine setIntegral_congr_fun (M.measurableSet_face γ) fun y _ ↦ ?_
    have h2 : ∀ z : EuclideanSpace ℝ (Fin 3), (1 / 2 : ℝ) • (z + z) = z := fun z ↦ by
      rw [← two_smul ℝ z, smul_smul]; norm_num
    rw [h2, dirFlux_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      inner_add_left]
  rw [hlhs1, hlhs2, hrhs, add_comm] at hsum
  exact hsum.symm

/-- Lemma 1 (`eq: surface forms int by parts`): cellwise integration by parts for central
surface forms `b_γ^E`. -/
theorem cellSurfaceForm_sum_eq_int_by_parts (M : CutCellMesh Ω) {r : ℕ} (c : ℝ)
    (E : M.Cell) (uμ uν w : PolyVec r) :
    ∑ γ ∈ M.cellFaces E, cellSurfaceForm M c E γ uμ uν w =
      (∫ x in M.cell E, (1 / 2 : ℝ) * (fluxDotGrad c uμ w x + fluxDotGrad c uν w x)) +
        ∫ x in M.cell E,
          (1 / 2 : ℝ) * ⟪divFlux c uμ x + divFlux c uν x, evalPolyVec w x⟫ := by
  simp_rw [cellSurfaceForm_self_split M c E _ uμ uν w, Finset.sum_add_distrib,
    ← Finset.mul_sum, cellSurfaceForm_self_sum_eq]
  have hf1 := integrableOn_cell_of_continuous M E (continuous_fluxDotGrad c uμ w)
  have hf2 := integrableOn_cell_of_continuous M E (continuous_fluxDotGrad c uν w)
  have hd1 := integrableOn_cell_of_continuous M E
    ((continuous_divFlux c uμ).inner (continuous_evalPolyVec w))
  have hd2 := integrableOn_cell_of_continuous M E
    ((continuous_divFlux c uν).inner (continuous_evalPolyVec w))
  have h1 : (1 / 2 : ℝ) * ((∫ x in M.cell E, fluxDotGrad c uμ w x) +
      ∫ x in M.cell E, fluxDotGrad c uν w x) =
      ∫ x in M.cell E, (1 / 2 : ℝ) * (fluxDotGrad c uμ w x + fluxDotGrad c uν w x) := by
    rw [← integral_add hf1 hf2, ← integral_const_mul]
  have h2 : (1 / 2 : ℝ) * ((∫ x in M.cell E, ⟪divFlux c uμ x, evalPolyVec w x⟫) +
      ∫ x in M.cell E, ⟪divFlux c uν x, evalPolyVec w x⟫) =
      ∫ x in M.cell E, (1 / 2 : ℝ) * ⟪divFlux c uμ x + divFlux c uν x, evalPolyVec w x⟫ := by
    simp_rw [inner_add_left]
    rw [← integral_add hd1 hd2, ← integral_const_mul]
  linarith

/-- Volume flux-gradient identity `∫_E f(w) · ∇w = (1/2) ∑_{γ ∈ Γ_h(E)} b_γ^E(w, w, w)`. -/
theorem int_fluxDotGrad_self (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (E : M.Cell)
    (w : PolyVec r) :
    ∫ x in M.cell E, fluxDotGrad c w w x =
      (1 / 2 : ℝ) * ∑ γ ∈ M.cellFaces E, cellSurfaceForm M c E γ w w w := by
  have h1 := cellSurfaceForm_sum_eq_int_by_parts M c E w w w
  have h2 : (fun x ↦ (1 / 2 : ℝ) * (fluxDotGrad c w w x + fluxDotGrad c w w x)) =
      fluxDotGrad c w w := by funext x; ring
  have h3 : (fun x ↦ (1 / 2 : ℝ) * ⟪divFlux c w x + divFlux c w x, evalPolyVec w x⟫) =
      fun x ↦ ⟪divFlux c w x, evalPolyVec w x⟫ := by
    funext x; rw [inner_add_left]; ring
  rw [h2, h3] at h1
  have hsymm : ∫ x in M.cell E, fluxDotGrad c w w x =
      ∫ x in M.cell E, ⟪divFlux c w x, evalPolyVec w x⟫ := by
    refine setIntegral_congr_fun (M.measurableSet_cell E) fun x _ ↦ ?_
    have hpt := fluxDotGrad_self_eq_half_add_divFlux c w x
    linarith
  linarith

/-- Skew-symmetry of the base central DG bilinear form: `a_h(w_h, w_h) = 0` for all `w_h`. -/
theorem baseBilinearForm_self_eq_zero (M : CutCellMesh Ω) {r : ℕ} (c : ℝ)
    (w : DGFunction M r) :
    baseBilinearForm M c w w = 0 := by
  classical
  rw [baseBilinearForm_eq_sum_cells]
  have hvol : ∑ E : M.Cell, ∫ x in M.cell E, fluxDotGrad c (w E) (w E) x =
      (1 / 2 : ℝ) *
        ((∑ γ ∈ M.intFaces,
          (cellSurfaceForm M c (M.leftCell γ) γ (w (M.leftCell γ)) (w (M.leftCell γ))
              (w (M.leftCell γ)) +
            cellSurfaceForm M c (M.rightCell γ) γ (w (M.rightCell γ)) (w (M.rightCell γ))
              (w (M.rightCell γ)))) +
         ∑ γ ∈ M.extFaces,
          cellSurfaceForm M c (M.extCell γ) γ (w (M.extCell γ)) (w (M.extCell γ))
            (w (M.extCell γ))) := by
    simp_rw [int_fluxDotGrad_self M c]
    rw [← Finset.mul_sum]
    congr 1
    have hpart (E : M.Cell) :
        ∑ γ ∈ M.cellFaces E, cellSurfaceForm M c E γ (w E) (w E) (w E) =
          (∑ γ ∈ M.cellFaces E ∩ M.intFaces,
              cellSurfaceForm M c E γ (w E) (w E) (w E)) +
          ∑ γ ∈ M.cellFaces E ∩ M.extFaces,
              cellSurfaceForm M c E γ (w E) (w E) (w E) := by
      have hdisj : Disjoint (M.cellFaces E ∩ M.intFaces) (M.cellFaces E ∩ M.extFaces) :=
        Finset.disjoint_left.2 fun γ h1 h2 ↦
          M.not_mem_intFaces_of_ext (Finset.mem_inter.1 h2).2 (Finset.mem_inter.1 h1).2
      rw [← Finset.sum_union hdisj]
      congr 1
      ext γ
      simp only [Finset.mem_union, Finset.mem_inter]
      refine ⟨fun h ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      rcases M.mem_intFaces_or_extFaces γ with hi | he
      · exact Or.inl ⟨h, hi⟩
      · exact Or.inr ⟨h, he⟩
    simp_rw [hpart]
    rw [Finset.sum_add_distrib, sum_cell_intFaces_eq, sum_cell_extFaces_eq]
  have hint :
      ∑ E : M.Cell, ∑ γ ∈ M.cellFaces E ∩ M.intFaces,
        cellSurfaceForm M c E γ (w (M.leftCell γ)) (w (M.rightCell γ)) (w E) =
      (1 / 2 : ℝ) * ∑ γ ∈ M.intFaces,
        (cellSurfaceForm M c (M.leftCell γ) γ (w (M.leftCell γ)) (w (M.leftCell γ))
            (w (M.leftCell γ)) +
          cellSurfaceForm M c (M.rightCell γ) γ (w (M.rightCell γ)) (w (M.rightCell γ))
            (w (M.rightCell γ))) := by
    rw [sum_cell_intFaces_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    set uL := w (M.leftCell γ)
    set uR := w (M.rightCell γ)
    have hL := cellSurfaceForm_self_split M c (M.leftCell γ) γ uL uR uL
    have hR := cellSurfaceForm_self_split M c (M.rightCell γ) γ uL uR uR
    have hcancel : cellSurfaceForm M c (M.leftCell γ) γ uR uR uL +
        cellSurfaceForm M c (M.rightCell γ) γ uL uL uR = 0 := by
      rw [cellSurfaceForm_neg_normal M c (M.leftCell_ne_rightCell γ hγ)
          (M.leftCell_mem_cellFaces γ hγ) (M.rightCell_mem_cellFaces γ hγ),
        cellSurfaceForm_self_symm M c (M.leftCell γ) γ uL uR]
      ring
    linarith
  have hext :
      ∑ E : M.Cell, ∑ γ ∈ M.cellFaces E ∩ M.extFaces,
        cellSurfaceForm M c E γ (w E)
          (mirrorPolyVec (M.faceNormal γ) (M.faceOffset γ) (w E)) (w E) =
      (1 / 2 : ℝ) * ∑ γ ∈ M.extFaces,
        cellSurfaceForm M c (M.extCell γ) γ (w (M.extCell γ)) (w (M.extCell γ))
          (w (M.extCell γ)) := by
    rw [sum_cell_extFaces_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    obtain ⟨hmem, -⟩ := M.extCell_spec hγ
    set E := M.extCell γ
    set uM := mirrorPolyVec (M.faceNormal γ) (M.faceOffset γ) (w E)
    rw [cellSurfaceForm_self_split M c E γ (w E) uM (w E)]
    have hm_zero : cellSurfaceForm M c E γ uM uM (w E) = 0 := by
      rw [cellSurfaceForm_eq_surfaceForm_of_mem_extFaces M c hγ hmem, surfaceForm_def]
      trans (∫ y in M.face γ, (0 : ℝ) ∂μHE[1])
      · refine setIntegral_congr_fun (M.measurableSet_face γ) fun y hy ↦ ?_
        have h2 : ∀ z : EuclideanSpace ℝ (Fin 3), (1 / 2 : ℝ) • (z + z) = z := fun z ↦ by
          rw [← two_smul ℝ z, smul_smul]; norm_num
        rw [h2, evalPolyVec_mirrorPolyVec_on_face M (w E) γ hy,
          inner_dirFlux_mirrorState_self c (M.faceNormal_norm γ)]
      · simp
    rw [hm_zero]
    ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, hvol, hint, hext]
  ring

end SurfaceFormsAndLemma1

end Papers.arxiv_2601_19877
