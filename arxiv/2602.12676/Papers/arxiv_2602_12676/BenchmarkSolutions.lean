module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changjian Xie, "Semi-implicit Structure
   Preserving Method for The Landau-Lifshitz Equation", arXiv:2602.12676 (v1),
   https://arxiv.org/abs/2602.12676v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12676.ContinuumEnergy
public import Papers.arxiv_2602_12676.ProposedScheme
public import Papers.arxiv_2602_12676.SpatialConsistency

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section 4 Exact Manufactured Solutions, Initial Conditions, and Trajectory Witnesses

In Lean with standard Lean axioms, this module formalizes the analytical benchmark solutions,
initial conditions, and norm-preservation properties from Section 4 of
Changjian Xie, *"Semi-implicit Structure Preserving Method for The Landau-Lifshitz Equation"*
(`arXiv:2602.12676v1`, `draft1_simulation_v1.tex`).

## Main declarations

* `Papers.arxiv_2602_12676.exactSol1D`, `Papers.arxiv_2602_12676.exactForcing1D`,
  `Papers.arxiv_2602_12676.norm_exactSol1D_eq_one`,
  `Papers.arxiv_2602_12676.contDiff_exactSol1D`,
  `Papers.arxiv_2602_12676.satisfiesBoxNeumannBC_exactSol1D`,
  `Papers.arxiv_2602_12676.satisfiesHypercubeEvenReflection_exactSol1D`,
  `Papers.arxiv_2602_12676.isForcedLLGSolution_exactSol1D`: 1D exact manufactured solution and
  forced-LLG consistency.
* `Papers.arxiv_2602_12676.polyBubble`, `Papers.arxiv_2602_12676.exactSol3D`,
  `Papers.arxiv_2602_12676.exactForcing3D`, `Papers.arxiv_2602_12676.norm_exactSol3D_eq_one`,
  `Papers.arxiv_2602_12676.contDiff_exactSol3D`,
  `Papers.arxiv_2602_12676.satisfiesBoxNeumannBC_exactSol3D`,
  `Papers.arxiv_2602_12676.isForcedLLGSolution_exactSol3D`: 3D polynomial-bubble exact
  manufactured solution and forced-LLG consistency.
* `Papers.arxiv_2602_12676.initCond1DZero`, `Papers.arxiv_2602_12676.initCond1DSmall`,
  `Papers.arxiv_2602_12676.initCond3DSmallX`, `Papers.arxiv_2602_12676.initCond3DOscillatory`,
  `Papers.arxiv_2602_12676.initCond3DBubble`, `Papers.arxiv_2602_12676.initCond3DCosProd`,
  `Papers.arxiv_2602_12676.proposedTrajectory_1d_benchmark_unit_norm`,
  `Papers.arxiv_2602_12676.proposedTrajectory_3d_benchmark_unit_norm`,
  `Papers.arxiv_2602_12676.exists_nontrivial_proposedTrajectory`: Section 4 benchmark initial
  conditions and concrete trajectory invariance witnesses.

## Source correspondence

* Section 4.1 exact 1D and 3D manufactured solutions (`draft1_simulation_v1.tex`, lines 326--342):
  `exactSol1D`, `exactForcing1D`, `isForcedLLGSolution_exactSol1D`, `polyBubble`, `exactSol3D`,
  `exactForcing3D`, `isForcedLLGSolution_exactSol3D`.
* Section 4.2--4.3 benchmark initial conditions and norm-preservation tests
  (`draft1_simulation_v1.tex`, lines 408--487): `initCond1DZero`, `initCond1DSmall`,
  `initCond3DSmallX`, `initCond3DOscillatory`, `initCond3DBubble`, `initCond3DCosProd`,
  `proposedTrajectory_1d_benchmark_unit_norm`, `proposedTrajectory_3d_benchmark_unit_norm`,
  `exists_nontrivial_proposedTrajectory`.
-/

public section

open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_2602_12676

section SectionFourBenchmarks

private lemma norm_sphVec_eq_one (θ φ : ℝ) :
    ‖(WithLp.toLp 2
      ![Real.cos θ * Real.sin φ, Real.sin θ * Real.sin φ, Real.cos φ] :
        EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs, one_pow]
  have h1 : (Real.cos θ * Real.sin φ) ^ 2 + (Real.sin θ * Real.sin φ) ^ 2 =
      (Real.cos θ ^ 2 + Real.sin θ ^ 2) * Real.sin φ ^ 2 := by ring
  rw [h1, Real.cos_sq_add_sin_sq, one_mul, Real.sin_sq_add_cos_sq]

private lemma hasDerivAt_toLp_fin3_const_third {f₀ f₁ : ℝ → ℝ} {c₂ t₀ : ℝ}
    (h₀ : HasDerivAt f₀ 0 t₀) (h₁ : HasDerivAt f₁ 0 t₀) :
    HasDerivAt (fun s ↦ (WithLp.toLp 2 ![f₀ s, f₁ s, c₂] : EuclideanSpace ℝ (Fin 3))) 0 t₀ := by
  have hsum := ((h₀.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
    (h₁.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))).add_const
    (c₂ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  have hsum' : HasDerivAt
      (fun s ↦ (WithLp.toLp 2 ![f₀ s, f₁ s, c₂] : EuclideanSpace ℝ (Fin 3)))
      (0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        0 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) t₀ := by
    convert hsum using 1
    · ext s i
      fin_cases i <;> simp
    · simp
  simpa only [zero_smul, add_zero] using hsum'

/-- Section 4.1 1D exact manufactured magnetization solution
(`draft1_simulation_v1.tex`, line 330):
$\mathbf{m}_e(t, x) = (\cos(\cos(\pi x))\sin t,\; \sin(\cos(\pi x))\sin t,\;
\cos t)^{\mathsf{T}}$. -/
noncomputable def exactSol1D (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![Real.cos (Real.cos (Real.pi * x.ofLp 0)) * Real.sin t,
      Real.sin (Real.cos (Real.pi * x.ofLp 0)) * Real.sin t,
      Real.cos t]

/-- Definitional unfolding of `exactSol1D`. -/
theorem exactSol1D_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    exactSol1D t x =
      WithLp.toLp 2
        ![Real.cos (Real.cos (Real.pi * x.ofLp 0)) * Real.sin t,
          Real.sin (Real.cos (Real.pi * x.ofLp 0)) * Real.sin t,
          Real.cos t] := by
  unfold exactSol1D
  rfl

/-- Pointwise unit Euclidean norm $\|\mathbf{m}_e(t, x)\|_2 = 1$ of `exactSol1D`. -/
@[simp]
theorem norm_exactSol1D_eq_one (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    ‖exactSol1D t x‖ = 1 :=
  norm_sphVec_eq_one (Real.cos (Real.pi * x.ofLp 0)) t

private lemma contDiff_coord_piLp {d : ℕ} (r : Fin d) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp r) := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj r).comp
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  exact L.contDiff

private lemma differentiableAt_coord_piLp {d : ℕ} (r : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp r) x := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj r).comp
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  exact L.differentiableAt

/-- Smoothness $C^\infty$ in $(t, x)$ of `exactSol1D`. -/
theorem contDiff_exactSol1D : ContDiff ℝ ⊤ (Function.uncurry exactSol1D) := by
  have hx : ContDiff ℝ ⊤ (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
      Real.cos (Real.pi * p.2.ofLp 0)) :=
    Real.contDiff_cos.comp (contDiff_const.mul ((contDiff_coord_piLp 0).comp contDiff_snd))
  have ht : ContDiff ℝ ⊤ (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ p.1) := contDiff_fst
  have hc0 := (Real.contDiff_cos.comp hx).mul (Real.contDiff_sin.comp ht)
  have hc1 := (Real.contDiff_sin.comp hx).mul (Real.contDiff_sin.comp ht)
  have hc2 := Real.contDiff_cos.comp ht
  have hpi : ContDiff ℝ ⊤ (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
      ![Real.cos (Real.cos (Real.pi * p.2.ofLp 0)) * Real.sin p.1,
        Real.sin (Real.cos (Real.pi * p.2.ofLp 0)) * Real.sin p.1,
        Real.cos p.1]) :=
    contDiff_pi.mpr fun i ↦ by fin_cases i <;> assumption
  exact ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv.symm.contDiff).comp hpi

/-- Homogeneous Neumann boundary condition for `exactSol1D` on
$[0, 1]$. -/
theorem satisfiesBoxNeumannBC_exactSol1D (t : ℝ) :
    SatisfiesBoxNeumannBC (exactSol1D t) := by
  rw [satisfiesBoxNeumannBC_iff]
  intro x _ r hr
  fin_cases r
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hx0 : x.ofLp 0 = 0 ∨ x.ofLp 0 = 1 := hr
  have hline : HasDerivAt (fun s : ℝ ↦ exactSol1D t (x + s • e0)) 0 0 := by
    have hsin_zero : Real.sin (Real.pi * x.ofLp 0) = 0 := by
      rcases hx0 with h0 | h1
      · simp [h0]
      · simp [h1]
    have hinner : HasDerivAt (fun s : ℝ ↦ Real.cos (Real.pi * (x.ofLp 0 + s))) 0 0 := by
      have h0 : HasDerivAt (fun s : ℝ ↦ Real.pi * (x.ofLp 0 + s)) (Real.pi * 1) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).const_add (x.ofLp 0)).const_mul Real.pi
      simpa [hsin_zero] using h0.cos
    have hcos_d : HasDerivAt (fun s : ℝ ↦
        Real.cos (Real.cos (Real.pi * (x.ofLp 0 + s))) * Real.sin t) 0 0 := by
      simpa using hinner.cos.mul_const (Real.sin t)
    have hsin_d : HasDerivAt (fun s : ℝ ↦
        Real.sin (Real.cos (Real.pi * (x.ofLp 0 + s))) * Real.sin t) 0 0 := by
      simpa using hinner.sin.mul_const (Real.sin t)
    have hfun : (fun s : ℝ ↦ exactSol1D t (x + s • e0)) =
        fun s : ℝ ↦ (WithLp.toLp 2
          ![Real.cos (Real.cos (Real.pi * (x.ofLp 0 + s))) * Real.sin t,
            Real.sin (Real.cos (Real.pi * (x.ofLp 0 + s))) * Real.sin t,
            Real.cos t] : EuclideanSpace ℝ (Fin 3)) := by
      ext s
      simp [exactSol1D, e0]
    rw [hfun]
    exact hasDerivAt_toLp_fin3_const_third hcos_d hsin_d
  have hdiff : DifferentiableAt ℝ (exactSol1D t) x := by
    have hc : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦
        Real.cos (Real.pi * y.ofLp 0)) x :=
      ((differentiableAt_coord_piLp 0 x).const_mul Real.pi).cos
    have h0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦
        Real.cos (Real.cos (Real.pi * y.ofLp 0)) * Real.sin t) x :=
      hc.cos.mul_const (Real.sin t)
    have h1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦
        Real.sin (Real.cos (Real.pi * y.ofLp 0)) * Real.sin t) x :=
      hc.sin.mul_const (Real.sin t)
    have h2 : DifferentiableAt ℝ (fun _ : EuclideanSpace ℝ (Fin 1) ↦ Real.cos t) x :=
      differentiableAt_const _
    have hpi : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦
        ![Real.cos (Real.cos (Real.pi * y.ofLp 0)) * Real.sin t,
          Real.sin (Real.cos (Real.pi * y.ofLp 0)) * Real.sin t,
          Real.cos t]) x :=
      differentiableAt_pi.mpr fun i ↦ by fin_cases i <;> assumption
    exact ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv.symm.differentiableAt).comp
      x hpi
  have h1 : HasDerivAt (fun s : ℝ ↦ x + s • e0) e0 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e0).const_add x
  have hg : HasFDerivAt (exactSol1D t) (fderiv ℝ (exactSol1D t) x)
      ((fun s : ℝ ↦ x + s • e0) 0) := by
    simpa using hdiff.hasFDerivAt
  have hline2 : HasDerivAt (fun s : ℝ ↦ exactSol1D t (x + s • e0))
      (fderiv ℝ (exactSol1D t) x e0) 0 := by
    simpa [Function.comp_def] using (hg.comp (0 : ℝ) h1.hasFDerivAt).hasDerivAt
  exact hline2.unique hline

/-- Even reflection symmetry across $\{0, 1\}$ (`SatisfiesHypercubeEvenReflection`) for
`exactSol1D t`. -/
theorem satisfiesHypercubeEvenReflection_exactSol1D (t : ℝ) :
    SatisfiesHypercubeEvenReflection (exactSol1D t) :=
  satisfiesHypercubeEvenReflection_of_comp_cos_pi fun c ↦
    WithLp.toLp 2 ![Real.cos (c 0) * Real.sin t, Real.sin (c 0) * Real.sin t, Real.cos t]

/-- Manufactured forcing term $\mathbf{f}_e = \partial_t \mathbf{m}_e + \mathbf{m}_e \times
\Delta \mathbf{m}_e + \alpha\, \mathbf{m}_e \times (\mathbf{m}_e \times \Delta \mathbf{m}_e)$
for `exactSol1D` (`draft1_simulation_v1.tex`, line 341). -/
noncomputable def exactForcing1D (α : ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 3) :=
  deriv (fun s ↦ exactSol1D s x) t +
    euclidCross (exactSol1D t x) (Laplacian.laplacian (exactSol1D t) x) +
    α • euclidCross (exactSol1D t x)
      (euclidCross (exactSol1D t x) (Laplacian.laplacian (exactSol1D t) x))

/-- Exact consistency of `exactSol1D` with the forced LLG equation (`IsForcedLLGSolution`) under
`exactForcing1D`. -/
theorem isForcedLLGSolution_exactSol1D (α : ℝ) :
    IsForcedLLGSolution exactSol1D (exactForcing1D α) α := by
  rw [isForcedLLGSolution_iff]
  intro t x
  refine ⟨(contDiff_exactSol1D.comp (contDiff_id.prodMk contDiff_const)).differentiable
    (by simp) t, ?_⟩
  dsimp [exactForcing1D]
  abel

/-- One-dimensional polynomial boundary bubble $X(s) = s^2 (1 - s)^2$ vanishing with zero first
derivative at $s = 0$ and $s = 1$ (`draft1_simulation_v1.tex`, line 339). -/
def polyBubble (s : ℝ) : ℝ :=
  s ^ 2 * (1 - s) ^ 2

/-- Derivative of `polyBubble`: $\frac{\mathrm{d}}{\mathrm{d}s}[s^2(1-s)^2] =
2 s (1 - s)(1 - 2s)$. -/
theorem hasDerivAt_polyBubble (s : ℝ) :
    HasDerivAt polyBubble (2 * s * (1 - s) * (1 - 2 * s)) s := by
  have h1 : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * s ^ 1 * 1) s :=
    (hasDerivAt_id' s).pow 2
  have h2 : HasDerivAt (fun r : ℝ ↦ (1 - r) ^ 2) (2 * (1 - s) ^ 1 * (-1)) s := by
    have hsub : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) s := by
      simpa using (hasDerivAt_id' s).const_sub 1
    exact hsub.pow 2
  have hm := h1.mul h2
  change HasDerivAt polyBubble _ s at hm
  convert hm using 1
  ring

@[simp]
theorem deriv_polyBubble_zero : deriv polyBubble 0 = 0 := by
  rw [(hasDerivAt_polyBubble 0).deriv]
  ring

@[simp]
theorem deriv_polyBubble_one : deriv polyBubble 1 = 0 := by
  rw [(hasDerivAt_polyBubble 1).deriv]
  ring

/-- Section 4.1 3D exact manufactured magnetization solution (`draft1_simulation_v1.tex`, line 336):
$\mathbf{m}_e(t, x, y, z) = (\cos(XYZ)\sin t,\; \sin(XYZ)\sin t,\; \cos t)^{\mathsf{T}}$ with
$X = x^2(1-x)^2$, $Y = y^2(1-y)^2$, $Z = z^2(1-z)^2$. -/
noncomputable def exactSol3D (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  let phase := polyBubble (x.ofLp 0) * polyBubble (x.ofLp 1) * polyBubble (x.ofLp 2)
  WithLp.toLp 2
    ![Real.cos phase * Real.sin t,
      Real.sin phase * Real.sin t,
      Real.cos t]

/-- Pointwise unit Euclidean norm $\|\mathbf{m}_e(t, x)\|_2 = 1$ of `exactSol3D`. -/
@[simp]
theorem norm_exactSol3D_eq_one (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖exactSol3D t x‖ = 1 :=
  norm_sphVec_eq_one
    (polyBubble (x.ofLp 0) * polyBubble (x.ofLp 1) * polyBubble (x.ofLp 2)) t

private lemma contDiff_polyBubble : ContDiff ℝ ⊤ polyBubble :=
  (contDiff_id.pow 2).mul ((contDiff_const.sub contDiff_id).pow 2)

/-- Smoothness $C^\infty$ in $(t, x)$ of `exactSol3D`. -/
theorem contDiff_exactSol3D : ContDiff ℝ ⊤ (Function.uncurry exactSol3D) := by
  have hb : ∀ r : Fin 3, ContDiff ℝ ⊤ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      polyBubble (p.2.ofLp r)) := fun r ↦
    contDiff_polyBubble.comp ((contDiff_coord_piLp r).comp contDiff_snd)
  have hphase : ContDiff ℝ ⊤ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      polyBubble (p.2.ofLp 0) * polyBubble (p.2.ofLp 1) * polyBubble (p.2.ofLp 2)) :=
    ((hb 0).mul (hb 1)).mul (hb 2)
  have ht : ContDiff ℝ ⊤ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ p.1) := contDiff_fst
  have hc0 := (Real.contDiff_cos.comp hphase).mul (Real.contDiff_sin.comp ht)
  have hc1 := (Real.contDiff_sin.comp hphase).mul (Real.contDiff_sin.comp ht)
  have hc2 := Real.contDiff_cos.comp ht
  have hpi : ContDiff ℝ ⊤ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      ![Real.cos (polyBubble (p.2.ofLp 0) * polyBubble (p.2.ofLp 1) * polyBubble (p.2.ofLp 2)) *
          Real.sin p.1,
        Real.sin (polyBubble (p.2.ofLp 0) * polyBubble (p.2.ofLp 1) * polyBubble (p.2.ofLp 2)) *
          Real.sin p.1,
        Real.cos p.1]) :=
    contDiff_pi.mpr fun i ↦ by fin_cases i <;> assumption
  exact ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv.symm.contDiff).comp hpi

/-- Homogeneous Neumann boundary condition for `exactSol3D` on
$[0, 1]^3$. -/
theorem satisfiesBoxNeumannBC_exactSol3D (t : ℝ) :
    SatisfiesBoxNeumannBC (exactSol3D t) := by
  rw [satisfiesBoxNeumannBC_iff]
  intro x _ r hr
  let er : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single r 1
  have hpb_zero : HasDerivAt (fun s : ℝ ↦ polyBubble (x.ofLp r + s)) 0 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ polyBubble (x.ofLp r + s))
        (2 * (x.ofLp r + 0) * (1 - (x.ofLp r + 0)) * (1 - 2 * (x.ofLp r + 0))) 0 := by
      have hc := (hasDerivAt_polyBubble (x.ofLp r + 0)).comp (0 : ℝ)
        ((hasDerivAt_id' (0 : ℝ)).const_add (x.ofLp r))
      simpa only [Function.comp_def, zero_add, mul_one] using hc
    rcases hr with h0 | h1eq
    · simpa [h0] using h1
    · simpa [h1eq] using h1
  have hphase_d : HasDerivAt (fun s : ℝ ↦
      polyBubble ((x + s • er).ofLp 0) * polyBubble ((x + s • er).ofLp 1) *
        polyBubble ((x + s • er).ofLp 2)) 0 0 := by
    fin_cases r
    · have h0 : (fun s : ℝ ↦ polyBubble ((x + s • er).ofLp 0) *
          polyBubble ((x + s • er).ofLp 1) * polyBubble ((x + s • er).ofLp 2)) =
          fun s : ℝ ↦ polyBubble (x.ofLp 0 + s) *
            (polyBubble (x.ofLp 1) * polyBubble (x.ofLp 2)) := by
        ext s; simp [er, mul_assoc]
      rw [h0]
      simpa using hpb_zero.mul_const (polyBubble (x.ofLp 1) * polyBubble (x.ofLp 2))
    · have h1 : (fun s : ℝ ↦ polyBubble ((x + s • er).ofLp 0) *
          polyBubble ((x + s • er).ofLp 1) * polyBubble ((x + s • er).ofLp 2)) =
          fun s : ℝ ↦ (polyBubble (x.ofLp 0) * polyBubble (x.ofLp 2)) *
            polyBubble (x.ofLp 1 + s) := by
        ext s; simp [er]; ring
      rw [h1]
      simpa using hpb_zero.const_mul (polyBubble (x.ofLp 0) * polyBubble (x.ofLp 2))
    · have h2 : (fun s : ℝ ↦ polyBubble ((x + s • er).ofLp 0) *
          polyBubble ((x + s • er).ofLp 1) * polyBubble ((x + s • er).ofLp 2)) =
          fun s : ℝ ↦ (polyBubble (x.ofLp 0) * polyBubble (x.ofLp 1)) *
            polyBubble (x.ofLp 2 + s) := by
        ext s; simp [er]
      rw [h2]
      simpa using hpb_zero.const_mul (polyBubble (x.ofLp 0) * polyBubble (x.ofLp 1))
  have hcos_d : HasDerivAt (fun s : ℝ ↦ Real.cos
      (polyBubble ((x + s • er).ofLp 0) * polyBubble ((x + s • er).ofLp 1) *
        polyBubble ((x + s • er).ofLp 2)) * Real.sin t) 0 0 := by
    simpa using hphase_d.cos.mul_const (Real.sin t)
  have hsin_d : HasDerivAt (fun s : ℝ ↦ Real.sin
      (polyBubble ((x + s • er).ofLp 0) * polyBubble ((x + s • er).ofLp 1) *
        polyBubble ((x + s • er).ofLp 2)) * Real.sin t) 0 0 := by
    simpa using hphase_d.sin.mul_const (Real.sin t)
  have hline : HasDerivAt (fun s : ℝ ↦ exactSol3D t (x + s • er)) 0 0 :=
    hasDerivAt_toLp_fin3_const_third hcos_d hsin_d
  have hdiff : DifferentiableAt ℝ (exactSol3D t) x := by
    have hpb : ∀ i : Fin 3, DifferentiableAt ℝ
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ polyBubble (y.ofLp i)) x := fun i ↦
      DifferentiableAt.comp (g := polyBubble) x
        (hasDerivAt_polyBubble (x.ofLp i)).differentiableAt
        (differentiableAt_coord_piLp i x)
    have hphase : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦
        polyBubble (y.ofLp 0) * polyBubble (y.ofLp 1) * polyBubble (y.ofLp 2)) x :=
      ((hpb 0).mul (hpb 1)).mul (hpb 2)
    have h0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦
        Real.cos (polyBubble (y.ofLp 0) * polyBubble (y.ofLp 1) * polyBubble (y.ofLp 2)) *
          Real.sin t) x :=
      (hphase.cos).mul_const (Real.sin t)
    have h1' : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦
        Real.sin (polyBubble (y.ofLp 0) * polyBubble (y.ofLp 1) * polyBubble (y.ofLp 2)) *
          Real.sin t) x :=
      (hphase.sin).mul_const (Real.sin t)
    have h2 : DifferentiableAt ℝ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ Real.cos t) x :=
      differentiableAt_const _
    have hpi : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦
        ![Real.cos (polyBubble (y.ofLp 0) * polyBubble (y.ofLp 1) * polyBubble (y.ofLp 2)) *
            Real.sin t,
          Real.sin (polyBubble (y.ofLp 0) * polyBubble (y.ofLp 1) * polyBubble (y.ofLp 2)) *
            Real.sin t,
          Real.cos t]) x :=
      differentiableAt_pi.mpr fun i ↦ by fin_cases i <;> assumption
    exact ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv.symm.differentiableAt).comp
      x hpi
  have h1 : HasDerivAt (fun s : ℝ ↦ x + s • er) er 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const er).const_add x
  have hg : HasFDerivAt (exactSol3D t) (fderiv ℝ (exactSol3D t) x)
      ((fun s : ℝ ↦ x + s • er) 0) := by
    simpa using hdiff.hasFDerivAt
  have hline2 : HasDerivAt (fun s : ℝ ↦ exactSol3D t (x + s • er))
      (fderiv ℝ (exactSol3D t) x er) 0 := by
    simpa [Function.comp_def] using (hg.comp (0 : ℝ) h1.hasFDerivAt).hasDerivAt
  exact hline2.unique hline

/-- Manufactured forcing term for `exactSol3D` (`draft1_simulation_v1.tex`, line 341). -/
noncomputable def exactForcing3D (α : ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  deriv (fun s ↦ exactSol3D s x) t +
    euclidCross (exactSol3D t x) (Laplacian.laplacian (exactSol3D t) x) +
    α • euclidCross (exactSol3D t x)
      (euclidCross (exactSol3D t x) (Laplacian.laplacian (exactSol3D t) x))

/-- Exact consistency of `exactSol3D` with the forced LLG equation (`IsForcedLLGSolution`) under
`exactForcing3D`. -/
theorem isForcedLLGSolution_exactSol3D (α : ℝ) :
    IsForcedLLGSolution exactSol3D (exactForcing3D α) α := by
  rw [isForcedLLGSolution_iff]
  intro t x
  refine ⟨(contDiff_exactSol3D.comp (contDiff_id.prodMk contDiff_const)).differentiable
    (by simp) t, ?_⟩
  dsimp [exactForcing3D]
  abel

/-- Section 4.3 1D initial condition with $T_0 = 0$ (`draft1_simulation_v1.tex`, line 464). -/
noncomputable def initCond1DZero (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 3) :=
  exactSol1D 0 x

/-- Section 4.2--4.3 1D initial condition with $T_0 = 0.01$ (`draft1_simulation_v1.tex`, lines 411,
465). -/
noncomputable def initCond1DSmall (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 3) :=
  exactSol1D (1 / 100) x

/-- Section 4.3 3D $x$-modulated initial condition (`draft1_simulation_v1.tex`, line 473,
`\Cref{fig:3}`). -/
noncomputable def initCond3DSmallX (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![Real.cos (Real.cos (Real.pi * x.ofLp 0)) * Real.sin (1 / 100),
      Real.sin (Real.cos (Real.pi * x.ofLp 0)) * Real.sin (1 / 100),
      Real.cos (1 / 100)]

/-- Section 4.3 3D $x$-oscillatory initial condition (`draft1_simulation_v1.tex`, line 474,
`\Cref{fig:6}`): $\mathbf{m}_0(x, y, z) = (\cos(\cos(\cos(\pi x)))\sin(\pi x + t_0),\;
\sin(\cos(\cos(\pi x)))\sin(\pi x + t_0),\; \cos(\pi x + t_0))^{\mathsf{T}}$. -/
noncomputable def initCond3DOscillatory (t₀ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![Real.cos (Real.cos (Real.cos (Real.pi * x.ofLp 0))) * Real.sin (Real.pi * x.ofLp 0 + t₀),
      Real.sin (Real.cos (Real.cos (Real.pi * x.ofLp 0))) * Real.sin (Real.pi * x.ofLp 0 + t₀),
      Real.cos (Real.pi * x.ofLp 0 + t₀)]

/-- Section 4.2--4.3 3D polynomial-bubble initial condition (`draft1_simulation_v1.tex`, lines
417, 482, `\Cref{fig:4}`). -/
noncomputable def initCond3DBubble (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  exactSol3D (1 / 100) x

/-- Section 4.3 3D triple-cosine initial condition (`draft1_simulation_v1.tex`, line 483,
`\Cref{fig:5}`):
$\mathbf{m}_0(x, y, z) = (\cos(\cos(\pi x)\cos(\pi y)\cos(\pi z))\sin(0.01),\;
\sin(\cos(\pi x)\cos(\pi y)\cos(\pi z))\sin(0.01),\; \cos(0.01))^{\mathsf{T}}$. -/
noncomputable def initCond3DCosProd (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let θ := Real.cos (Real.pi * x.ofLp 0) * Real.cos (Real.pi * x.ofLp 1) *
    Real.cos (Real.pi * x.ofLp 2)
  WithLp.toLp 2
    ![Real.cos θ * Real.sin (1 / 100),
      Real.sin θ * Real.sin (1 / 100),
      Real.cos (1 / 100)]

@[simp]
theorem norm_initCond1DZero_eq_one (x : EuclideanSpace ℝ (Fin 1)) :
    ‖initCond1DZero x‖ = 1 :=
  norm_exactSol1D_eq_one 0 x

@[simp]
theorem norm_initCond1DSmall_eq_one (x : EuclideanSpace ℝ (Fin 1)) :
    ‖initCond1DSmall x‖ = 1 :=
  norm_exactSol1D_eq_one (1 / 100) x

@[simp]
theorem norm_initCond3DSmallX_eq_one (x : EuclideanSpace ℝ (Fin 3)) :
    ‖initCond3DSmallX x‖ = 1 :=
  norm_sphVec_eq_one (Real.cos (Real.pi * x.ofLp 0)) (1 / 100)

@[simp]
theorem norm_initCond3DOscillatory_eq_one (t₀ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖initCond3DOscillatory t₀ x‖ = 1 :=
  norm_sphVec_eq_one (Real.cos (Real.cos (Real.pi * x.ofLp 0))) (Real.pi * x.ofLp 0 + t₀)

@[simp]
theorem norm_initCond3DBubble_eq_one (x : EuclideanSpace ℝ (Fin 3)) :
    ‖initCond3DBubble x‖ = 1 :=
  norm_exactSol3D_eq_one (1 / 100) x

@[simp]
theorem norm_initCond3DCosProd_eq_one (x : EuclideanSpace ℝ (Fin 3)) :
    ‖initCond3DCosProd x‖ = 1 :=
  norm_sphVec_eq_one
    (Real.cos (Real.pi * x.ofLp 0) * Real.cos (Real.pi * x.ofLp 1) *
      Real.cos (Real.pi * x.ofLp 2)) (1 / 100)

theorem satisfiesHypercubeEvenReflection_initCond3DCosProd :
    SatisfiesHypercubeEvenReflection initCond3DCosProd :=
  satisfiesHypercubeEvenReflection_of_comp_cos_pi fun c ↦
    let θ := c 0 * c 1 * c 2
    WithLp.toLp 2
      ![Real.cos θ * Real.sin (1 / 100),
        Real.sin θ * Real.sin (1 / 100),
        Real.cos (1 / 100)]

/-- **Exact multi-step unit-sphere invariance on the paper's 1D benchmark configuration**
($N_x = 2000, h = 5 \times 10^{-4}, k = 0.02, \alpha = 0.01$, `\Cref{tab-8}` and
`\Cref{fig:1}`): every discrete state $\mathbf{m}_h^n(\mathrm{idx})$ has exact unit norm $1$ for
all $n \in \mathbb{N}$ and every grid cell $\mathrm{idx}$. -/
theorem proposedTrajectory_1d_benchmark_unit_norm (n : ℕ) (idx : Fin 1 → Fin 2000) :
    ‖proposedTrajectory 1 2000 (2 / 100) (5 / 10000) (1 / 100)
      (by norm_num) (by norm_num) (by norm_num)
      (sampleGrid 1 2000 (5 / 10000) initCond1DSmall) n idx‖ = 1 :=
  norm_proposedTrajectory_eq_one (by norm_num) (by norm_num) (by norm_num)
    (fun idx ↦ by rw [sampleGrid_apply]; exact norm_initCond1DSmall_eq_one _) n idx

/-- **Exact multi-step unit-sphere invariance on the paper's 3D benchmark configuration**
($N_x = N_y = N_z = 20, h = 1/20, k = 1/400, \alpha = 0.01$, `\Cref{tab-9}` and
`\Cref{fig:4}`): every discrete state $\mathbf{m}_h^n(\mathrm{idx})$ has exact unit norm $1$ for
all $n \in \mathbb{N}$ and every grid cell $\mathrm{idx}$. -/
theorem proposedTrajectory_3d_benchmark_unit_norm (n : ℕ) (idx : Fin 3 → Fin 20) :
    ‖proposedTrajectory 3 20 (1 / 400) (1 / 20) (1 / 100)
      (by norm_num) (by norm_num) (by norm_num)
      (sampleGrid 3 20 (1 / 20) initCond3DBubble) n idx‖ = 1 :=
  norm_proposedTrajectory_eq_one (by norm_num) (by norm_num) (by norm_num)
    (fun idx ↦ by rw [sampleGrid_apply]; exact norm_initCond3DBubble_eq_one _) n idx

/-- **Non-trivial intended-domain witness for `proposedTrajectory`**: on the 1D two-cell grid
with $h = 1/2$, $k = 1$, $\alpha = 1/100$, the initial unit-norm state $\mathbf{m}_h^0$ with
$\mathbf{m}_h^0(0) = e_1$ and $\mathbf{m}_h^0(1) = e_2$ evolves to a distinct state
$\mathbf{m}_h^1 \neq \mathbf{m}_h^0$ while preserving $\|\mathbf{m}_h^n(\mathrm{idx})\|_2 = 1$
for all $n \in \mathbb{N}$ and all $\mathrm{idx}$. -/
theorem exists_nontrivial_proposedTrajectory :
    ∃ (m₀ : (Fin 1 → Fin 2) → EuclideanSpace ℝ (Fin 3)),
      (∀ idx, ‖m₀ idx‖ = 1) ∧
      m₀ (fun _ ↦ 0) ≠ m₀ (fun _ ↦ 1) ∧
      proposedTrajectory 1 2 1 (1 / 2) (1 / 100)
          (by norm_num) (by norm_num) (by norm_num) m₀ 1 ≠
        proposedTrajectory 1 2 1 (1 / 2) (1 / 100)
          (by norm_num) (by norm_num) (by norm_num) m₀ 0 ∧
      ∀ n idx,
        ‖proposedTrajectory 1 2 1 (1 / 2) (1 / 100) (by norm_num) (by norm_num) (by norm_num)
          m₀ n idx‖ = 1 := by
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let m₀ : (Fin 1 → Fin 2) → EuclideanSpace ℝ (Fin 3) :=
    fun idx ↦ if idx 0 = 0 then e0 else e1
  let idx0 : Fin 1 → Fin 2 := fun _ ↦ 0
  let idx1 : Fin 1 → Fin 2 := fun _ ↦ 1
  have hm₀_norm : ∀ idx, ‖m₀ idx‖ = 1 := fun idx ↦ by
    dsimp [m₀]; split_ifs <;> simp [e0, e1]
  have hm₀_space : m₀ idx0 ≠ m₀ idx1 := by
    intro heq
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
    simp [m₀, idx0, idx1, e0, e1] at hc
  have hm_time :
      proposedTrajectory 1 2 1 (1 / 2) (1 / 100)
          (by norm_num) (by norm_num) (by norm_num) m₀ 1 ≠
        proposedTrajectory 1 2 1 (1 / 2) (1 / 100)
          (by norm_num) (by norm_num) (by norm_num) m₀ 0 := by
    intro heq
    have hstep := isProposedSchemeStep_updates (d := 1) (N := 2) (k := 1) (h := 1 / 2)
      (α := 1 / 100) (by norm_num) (by norm_num) (by norm_num) m₀
    rw [proposedTrajectory_succ, proposedTrajectory_zero] at heq
    rw [heq, isProposedSchemeStep_iff] at hstep
    obtain ⟨h1, h2⟩ := hstep
    have hm1_eq : proposedStepOneUpdate 1 2 1 (1 / 2) (1 / 100)
        (by norm_num) (by norm_num) (by norm_num) m₀ = m₀ := by
      refine funext fun idx ↦ ?_
      have h1i := (isProposedStepOne_iff 1 2 1 (1 / 2) (1 / 100) m₀ _).mp h1 idx
      have h2i := (isProposedStepTwo_iff 1 2 1 (1 / 2) (1 / 100) m₀ _ m₀).mp h2 idx
      have havg : (2 : ℝ)⁻¹ • (m₀ idx + m₀ idx) = m₀ idx := by module
      rw [havg, sub_self, smul_zero] at h2i
      rw [← h2i, inv_one, one_smul] at h1i
      exact sub_eq_zero.mp h1i
    rw [hm1_eq] at h1
    have h1_0 := (isProposedStepOne_iff 1 2 1 (1 / 2) (1 / 100) m₀ m₀).mp h1 idx0
    rw [sub_self, smul_zero] at h1_0
    have hlap0 : neumannFDLaplacian 1 2 (1 / 2) m₀ idx0 = (4 : ℝ) • (e1 - e0) := by
      rw [neumannFDLaplacian_eq_sum_coordSecondDiff, Fin.sum_univ_one, neumannCoordSecondDiff_apply]
      have hupd1 : (Function.update idx0 0 ⟨1, by norm_num⟩ : Fin 1 → Fin 2) = idx1 := by
        ext r; fin_cases r; rfl
      have h0eq : (idx0 0).1 = 0 := rfl
      simp only [h0eq, lt_self_iff_false, ↓reduceDIte, hupd1]
      norm_num
      have hm0 : m₀ idx0 = e0 := rfl
      have hm1 : m₀ idx1 = e1 := by simp [m₀, idx1]
      rw [hm0, hm1]
      module
    have hm0 : m₀ idx0 = e0 := rfl
    rw [hm0, hlap0, euclidCross_smul_right, euclidCross_sub_right, euclidCross_self, sub_zero,
      euclidCross_smul_right, euclidCross_euclidCross] at h1_0
    have horth : ⟪e0, e1⟫ = 0 := by
      dsimp [e0, e1]
      rw [EuclideanSpace.inner_single_left]
      simp
    have hself0 : ⟪e0, e0⟫ = 1 := by simp [e0]
    rw [horth, hself0, zero_smul, one_smul, zero_sub] at h1_0
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h1_0
    simp only [PiLp.zero_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
      euclidCross_apply_two, e0, e1, PiLp.single_apply] at hcoord
    norm_num at hcoord
  exact ⟨m₀, hm₀_norm, hm₀_space, hm_time,
    norm_proposedTrajectory_eq_one _ _ _ hm₀_norm⟩

end SectionFourBenchmarks

end Papers.arxiv_2602_12676
