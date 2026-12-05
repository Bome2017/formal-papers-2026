module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stepan K. Zhogolev, Mikhail Y. Petrov,
   Aleksandr O. Makarenko, Mikhail Lapine, Alexey A. Shcherbakov, "Efficient calculation of
   inductive coupling for arrays of wire ring resonators", arXiv:2609.14322 (v1),
   https://arxiv.org/abs/2609.14322. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.VectorCalculus
public import PaperLib.Analysis.RadonTransform.BesselZero
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Definitions for Retarded Mutual Inductance of Circular Wire Ring Resonators

Core geometric, electromagnetic, and asymptotic definitions for the non-quasistatic mutual
inductance between parallel and orthogonal thin circular wire loops in `ℝ³`
(`MeasureTheory.Euclid3`) from Zhogolev et al. (`arXiv:2609.14322v1`), Sections 2–3.

## Main declarations

* `Papers.arxiv_2609_14322.euc3`, `Papers.arxiv_2609_14322.cross3`,
  `Papers.arxiv_2609_14322.dotVec3C`: Euclidean 3-vectors, real cross product, and complex
  bilinear dot product on `MeasureTheory.Euclid3` and `MeasureTheory.Vec3C`.
* `Papers.arxiv_2609_14322.helmholtzGreen`, `Papers.arxiv_2609_14322.fluxKernelF`,
  `Papers.arxiv_2609_14322.fluxKernelQuasistatic`: retarded Helmholtz kernel $e^{ikr}/r$,
  magnetic-flux kernel $f(r) = (ikr - 1)e^{ikr}/r^3$, and quasistatic limit $f_{qs}(r) = -r^{-3}$.
* `Papers.arxiv_2609_14322.retardedVectorPotential`,
  `Papers.arxiv_2609_14322.loopMagneticFlux`,
  `Papers.arxiv_2609_14322.mutualInductanceLoops`,
  `Papers.arxiv_2609_14322.mutualInductanceDiskFlux`: retarded vector potential $\mathbf{A}$,
  flux $\Phi_{12}$, double-contour inductance $L_{12}$, and disk surface-flux integral.
* `Papers.arxiv_2609_14322.parallelLoop1`, `Papers.arxiv_2609_14322.parallelLoop2`,
  `Papers.arxiv_2609_14322.orthoLoop1`, `Papers.arxiv_2609_14322.orthoLoop2`,
  `Papers.arxiv_2609_14322.parallelDiskMap`, `Papers.arxiv_2609_14322.orthoDiskMap`,
  `Papers.arxiv_2609_14322.mutualInductanceParallel`,
  `Papers.arxiv_2609_14322.mutualInductanceOrtho`: parallel and orthogonal circular loop
  parametrizations and exact double-angle inductance formulas.
* `Papers.arxiv_2609_14322.sphericalUnitVec`, `Papers.arxiv_2609_14322.sphericalVec`,
  `Papers.arxiv_2609_14322.angularLaplacian`,
  `Papers.arxiv_2609_14322.atkinsonWilcoxRecurrenceStep`,
  `Papers.arxiv_2609_14322.L1Parallel`, `Papers.arxiv_2609_14322.L1Ortho`: spherical
  coordinates, angular Laplacian $\Delta_{\vartheta,\varphi}$, Atkinson–Wilcox recurrence step,
  and closed-form Bessel $J_1$ expressions for $\mathcal{L}_1^{\|}$ and $\mathcal{L}_1^{\perp}$.

## Source correspondence

* `main.tex` (`arXiv:2609.14322v1`):
  * Sec. 2 (`main.tex:62-139`): loop parametrizations, `eq:sol_A`, `eq:flux_A`,
    `eq:inductance_loops`, `eq:funcf`, `eq:f_Taylor`, `eq:inductance_rings_P`,
    `eq:inductance_ABC_P`, `eq:inductance_rings_O`, `eq:inductance_ABC_O`.
  * Sec. 3 (`main.tex:167-241`): `eq:L_ansatz`, `eq:Ln_recurrence`, `eq:L1P`, `eq:L1O`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_14322

open MeasureTheory Complex Real
open scoped InnerProductSpace Matrix

/-! ### Euclidean 3-vectors, cross product, and complex bilinear pairing -/

/-- Construct a vector `(x, y, z)` in `MeasureTheory.Euclid3 = EuclideanSpace ℝ (Fin 3)`. -/
def euc3 (x y z : ℝ) : Euclid3 := WithLp.toLp 2 ![x, y, z]

/-- Definitional unfolding of `euc3`. -/
theorem euc3_def (x y z : ℝ) : euc3 x y z = WithLp.toLp 2 ![x, y, z] := by rw [euc3]

/-- Zeroth coordinate of `euc3 x y z`. -/
@[simp, grind =] theorem euc3_apply_zero (x y z : ℝ) : euc3 x y z 0 = x := by rw [euc3_def]; rfl

/-- First coordinate of `euc3 x y z`. -/
@[simp, grind =] theorem euc3_apply_one (x y z : ℝ) : euc3 x y z 1 = y := by rw [euc3_def]; rfl

/-- Second coordinate of `euc3 x y z`. -/
@[simp, grind =] theorem euc3_apply_two (x y z : ℝ) : euc3 x y z 2 = z := by rw [euc3_def]; rfl

/-- Coordinatewise `euc3` addition. -/
@[simp] theorem euc3_add (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    euc3 x₁ y₁ z₁ + euc3 x₂ y₂ z₂ = euc3 (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) := by
  ext i; fin_cases i <;> simp

/-- Coordinatewise `euc3` subtraction. -/
@[simp] theorem euc3_sub (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    euc3 x₁ y₁ z₁ - euc3 x₂ y₂ z₂ = euc3 (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) := by
  ext i; fin_cases i <;> simp

/-- Coordinatewise `euc3` scalar multiplication. -/
@[simp] theorem smul_euc3 (c x y z : ℝ) :
    c • euc3 x y z = euc3 (c * x) (c * y) (c * z) := by
  ext i; fin_cases i <;> simp

/-- Zero vector as `euc3 0 0 0`. -/
@[simp] theorem euc3_zero : euc3 0 0 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- Squared Euclidean norm of `euc3 x y z`. -/
theorem norm_sq_euc3 (x y z : ℝ) : ‖euc3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

/-- Real inner product of two `euc3` vectors. -/
theorem inner_euc3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪euc3 x₁ y₁ z₁, euc3 x₂ y₂ z₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [RCLike.inner_apply, mul_comm]

/-- Decomposition of `euc3 x y z` into standard basis vectors. -/
theorem euc3_eq_basis_sum (x y z : ℝ) :
    euc3 x y z = x • euc3 1 0 0 + y • euc3 0 1 0 + z • euc3 0 0 1 := by
  ext i; fin_cases i <;> simp

/-- Smoothness of a map into `Euclid3` defined componentwise via `euc3`. -/
theorem contDiff_euc3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
    {fx fy fz : E → ℝ} (hfx : ContDiff ℝ n fx) (hfy : ContDiff ℝ n fy) (hfz : ContDiff ℝ n fz) :
    ContDiff ℝ n (fun t ↦ euc3 (fx t) (fy t) (fz t)) := by
  have h : (fun t ↦ euc3 (fx t) (fy t) (fz t)) =
      fun t ↦ fx t • euc3 1 0 0 + fy t • euc3 0 1 0 + fz t • euc3 0 0 1 :=
    funext fun t ↦ euc3_eq_basis_sum (fx t) (fy t) (fz t)
  rw [h]
  exact ((hfx.smul contDiff_const).add (hfy.smul contDiff_const)).add (hfz.smul contDiff_const)

/-- Derivative of a curve into `Euclid3` defined componentwise via `euc3`. -/
theorem hasDerivAt_euc3 {fx fy fz : ℝ → ℝ} {fx' fy' fz' t : ℝ}
    (hfx : HasDerivAt fx fx' t) (hfy : HasDerivAt fy fy' t) (hfz : HasDerivAt fz fz' t) :
    HasDerivAt (fun s ↦ euc3 (fx s) (fy s) (fz s)) (euc3 fx' fy' fz') t := by
  have h : (fun s ↦ euc3 (fx s) (fy s) (fz s)) =
      fun s ↦ fx s • euc3 1 0 0 + fy s • euc3 0 1 0 + fz s • euc3 0 0 1 :=
    funext fun s ↦ euc3_eq_basis_sum (fx s) (fy s) (fz s)
  rw [h, euc3_eq_basis_sum fx' fy' fz']
  exact ((hfx.smul_const _).add (hfy.smul_const _)).add (hfz.smul_const _)

/-- Standard real cross product $u \times v$ on `MeasureTheory.Euclid3`. -/
def cross3 (u v : Euclid3) : Euclid3 := WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)

/-- Definitional unfolding of `cross3`. -/
theorem cross3_def (u v : Euclid3) : cross3 u v = WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp) := by
  rw [cross3]

/-- Zeroth coordinate of `cross3 u v`. -/
@[simp, grind =] theorem cross3_apply_zero (u v : Euclid3) :
    cross3 u v 0 = u 1 * v 2 - u 2 * v 1 := by rw [cross3_def]; rfl

/-- First coordinate of `cross3 u v`. -/
@[simp, grind =] theorem cross3_apply_one (u v : Euclid3) :
    cross3 u v 1 = u 2 * v 0 - u 0 * v 2 := by rw [cross3_def]; rfl

/-- Second coordinate of `cross3 u v`. -/
@[simp, grind =] theorem cross3_apply_two (u v : Euclid3) :
    cross3 u v 2 = u 0 * v 1 - u 1 * v 0 := by rw [cross3_def]; rfl

/-- Embedding `realToVec3C` intertwines `cross3` and `MeasureTheory.crossVec3C`. -/
theorem realToVec3C_cross3 (u v : Euclid3) :
    realToVec3C (cross3 u v) = crossVec3C (realToVec3C u) (realToVec3C v) := by
  ext i; fin_cases i <;> simp [realToVec3C_apply]

/-- Complex bilinear dot product $\sum_{i=0}^2 u_i v_i$ on `MeasureTheory.Vec3C`. -/
def dotVec3C (u v : Vec3C) : ℂ := ∑ i : Fin 3, u i * v i

/-- Definitional unfolding of `dotVec3C`. -/
theorem dotVec3C_def (u v : Vec3C) : dotVec3C u v = ∑ i : Fin 3, u i * v i := by rw [dotVec3C]

/-- Explicit sum expansion of `dotVec3C`. -/
@[simp, grind =] theorem dotVec3C_apply (u v : Vec3C) :
    dotVec3C u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [dotVec3C_def, Fin.sum_univ_three]

/-- `dotVec3C` agrees with the complexified real inner product on embedded real vectors. -/
theorem dotVec3C_realToVec3C (u v : Euclid3) :
    dotVec3C (realToVec3C u) (realToVec3C v) = (⟪u, v⟫_ℝ : ℂ) := by
  rw [dotVec3C_apply, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [realToVec3C_apply, RCLike.inner_apply, conj_trivial]
  push_cast; ring

/-- Scalar homogeneity in the first slot of `dotVec3C`. -/
theorem dotVec3C_smul_left (c : ℂ) (u v : Vec3C) :
    dotVec3C (c • u) v = c * dotVec3C u v := by
  simp only [dotVec3C_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Additivity in the first slot of `dotVec3C`. -/
theorem dotVec3C_add_left (u₁ u₂ v : Vec3C) :
    dotVec3C (u₁ + u₂) v = dotVec3C u₁ v + dotVec3C u₂ v := by
  simp only [dotVec3C_apply, PiLp.add_apply]; ring

/-- Linearity of `dotVec3C · v` as a real continuous linear map. -/
def dotVec3CRightCLM (v : Vec3C) : Vec3C →L[ℝ] ℂ where
  toFun u := dotVec3C u v
  map_add' u₁ u₂ := dotVec3C_add_left u₁ u₂ v
  map_smul' r u := by
    calc dotVec3C (r • u) v
        = dotVec3C ((r : ℂ) • u) v := by congr 1
      _ = (r : ℂ) * dotVec3C u v := dotVec3C_smul_left (r : ℂ) u v
      _ = r • dotVec3C u v := (Complex.real_smul (x := r)).symm
  cont := by
    have hfun : (fun u : Vec3C ↦ dotVec3C u v) = fun u ↦ u 0 * v 0 + u 1 * v 1 + u 2 * v 2 :=
      funext fun u ↦ dotVec3C_apply u v
    rw [hfun]
    fun_prop

/-- Evaluation of `dotVec3CRightCLM`. -/
@[simp] theorem dotVec3CRightCLM_apply (v u : Vec3C) :
    dotVec3CRightCLM v u = dotVec3C u v := by rw [dotVec3CRightCLM]; rfl

/-! ### Helmholtz Green kernel, flux kernel $f(r)$, and mutual inductance integrals -/

/-- Retarded Helmholtz Green factor $e^{ikr}/r$ (for time dependence $e^{-i\omega t}$). -/
def helmholtzGreen (k r : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) / (r : ℂ)

/-- Definitional unfolding of `helmholtzGreen`. -/
theorem helmholtzGreen_def (k r : ℝ) :
    helmholtzGreen k r = Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) / (r : ℂ) := by
  rw [helmholtzGreen]

/-- At `r = 0`, `helmholtzGreen k 0` evaluates to `0` under division by zero. -/
@[simp] theorem helmholtzGreen_zero_right (k : ℝ) : helmholtzGreen k 0 = 0 := by
  simp [helmholtzGreen_def]

/-- Magnetic-flux differentiation kernel $f(r) = (ikr - 1) e^{ikr} / r^3$ (`eq:funcf`). -/
def fluxKernelF (k r : ℝ) : ℂ :=
  (Complex.I * (k : ℂ) * (r : ℂ) - 1) * Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) /
    (r : ℂ) ^ 3

/-- Definitional unfolding of `fluxKernelF`. -/
theorem fluxKernelF_def (k r : ℝ) :
    fluxKernelF k r =
      (Complex.I * (k : ℂ) * (r : ℂ) - 1) * Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) /
        (r : ℂ) ^ 3 := by rw [fluxKernelF]

/-- Quasistatic limit $f_{qs}(r) = f|_{k=0}(r) = -r^{-3}$ (`eq:f_Taylor`). -/
def fluxKernelQuasistatic (r : ℝ) : ℝ := -(r ^ 3)⁻¹

/-- Definitional unfolding of `fluxKernelQuasistatic`. -/
theorem fluxKernelQuasistatic_def (r : ℝ) : fluxKernelQuasistatic r = -(r ^ 3)⁻¹ := by
  rw [fluxKernelQuasistatic]

/-- Evaluating `fluxKernelF` at `k = 0` yields `fluxKernelQuasistatic`. -/
@[simp] theorem fluxKernelF_zero (r : ℝ) :
    fluxKernelF 0 r = (fluxKernelQuasistatic r : ℂ) := by
  simp only [fluxKernelF_def, fluxKernelQuasistatic_def, Complex.ofReal_zero, mul_zero, zero_mul,
    zero_sub, Complex.exp_zero, mul_one, neg_div, one_div]
  push_cast; ring

/-- Infinite Taylor sum $\sum_{n=1}^\infty \frac{(ik)^{n+1}}{n! R^n} (\mathbf{R} \cdot
\Delta\mathbf{r})^n$ in `eq:f_Taylor`. -/
def fluxKernelTaylorSum (k : ℝ) (Rvec dr : Euclid3) : ℂ :=
  ∑' n : ℕ, ((Complex.I * (k : ℂ)) ^ (n + 2) / ((n + 1).factorial : ℂ) /
    (‖Rvec‖ : ℂ) ^ (n + 1)) * (⟪Rvec, dr⟫_ℝ : ℂ) ^ (n + 1)

/-- Definitional unfolding of `fluxKernelTaylorSum`. -/
theorem fluxKernelTaylorSum_def (k : ℝ) (Rvec dr : Euclid3) :
    fluxKernelTaylorSum k Rvec dr =
      ∑' n : ℕ, ((Complex.I * (k : ℂ)) ^ (n + 2) / ((n + 1).factorial : ℂ) /
        (‖Rvec‖ : ℂ) ^ (n + 1)) * (⟪Rvec, dr⟫_ℝ : ℂ) ^ (n + 1) := by
  rw [fluxKernelTaylorSum]

/-- Retarded vector potential $\mathbf{A}(\mathbf{r})$ of a current loop $\gamma_1$ (`eq:sol_A`). -/
def retardedVectorPotential (μ₀ I₁ k : ℝ) (γ₁ : ℝ → Euclid3) (r : Euclid3) : Vec3C :=
  ((μ₀ * I₁ / (4 * Real.pi) : ℝ) : ℂ) •
    ∫ φ₁ in (0 : ℝ)..(2 * Real.pi), helmholtzGreen k ‖r - γ₁ φ₁‖ • realToVec3C (deriv γ₁ φ₁)

/-- Definitional unfolding of `retardedVectorPotential`. -/
theorem retardedVectorPotential_def (μ₀ I₁ k : ℝ) (γ₁ : ℝ → Euclid3) (r : Euclid3) :
    retardedVectorPotential μ₀ I₁ k γ₁ r =
      ((μ₀ * I₁ / (4 * Real.pi) : ℝ) : ℂ) •
        ∫ φ₁ in (0 : ℝ)..(2 * Real.pi),
          helmholtzGreen k ‖r - γ₁ φ₁‖ • realToVec3C (deriv γ₁ φ₁) := by
  rw [retardedVectorPotential]

/-- Magnetic flux $\Phi_{12} = \oint_{C_2} \mathbf{A} \cdot d\mathbf{l}_2$ (`eq:flux_A`). -/
def loopMagneticFlux (μ₀ I₁ k : ℝ) (γ₁ γ₂ : ℝ → Euclid3) : ℂ :=
  ∫ φ₂ in (0 : ℝ)..(2 * Real.pi),
    dotVec3C (retardedVectorPotential μ₀ I₁ k γ₁ (γ₂ φ₂)) (realToVec3C (deriv γ₂ φ₂))

/-- Definitional unfolding of `loopMagneticFlux`. -/
theorem loopMagneticFlux_def (μ₀ I₁ k : ℝ) (γ₁ γ₂ : ℝ → Euclid3) :
    loopMagneticFlux μ₀ I₁ k γ₁ γ₂ =
      ∫ φ₂ in (0 : ℝ)..(2 * Real.pi),
        dotVec3C (retardedVectorPotential μ₀ I₁ k γ₁ (γ₂ φ₂)) (realToVec3C (deriv γ₂ φ₂)) := by
  rw [loopMagneticFlux]

/-- Non-quasistatic mutual inductance $L_{12}$ via the double loop integral
(`eq:inductance_loops`). -/
def mutualInductanceLoops (μ₀ k : ℝ) (γ₁ γ₂ : ℝ → Euclid3) : ℂ :=
  ((μ₀ / (4 * Real.pi) : ℝ) : ℂ) *
    ∫ φ₂ in (0 : ℝ)..(2 * Real.pi), ∫ φ₁ in (0 : ℝ)..(2 * Real.pi),
      helmholtzGreen k ‖γ₂ φ₂ - γ₁ φ₁‖ * ((⟪deriv γ₁ φ₁, deriv γ₂ φ₂⟫_ℝ : ℝ) : ℂ)

/-- Definitional unfolding of `mutualInductanceLoops`. -/
theorem mutualInductanceLoops_def (μ₀ k : ℝ) (γ₁ γ₂ : ℝ → Euclid3) :
    mutualInductanceLoops μ₀ k γ₁ γ₂ =
      ((μ₀ / (4 * Real.pi) : ℝ) : ℂ) *
        ∫ φ₂ in (0 : ℝ)..(2 * Real.pi), ∫ φ₁ in (0 : ℝ)..(2 * Real.pi),
          helmholtzGreen k ‖γ₂ φ₂ - γ₁ φ₁‖ * ((⟪deriv γ₁ φ₁, deriv γ₂ φ₂⟫_ℝ : ℝ) : ℂ) := by
  rw [mutualInductanceLoops]

/-- Surface-flux mutual inductance integral over a circular flat disk embedded by `ι : ℂ → Euclid3`
with unit normal `nHat` (`eq:inductance_loops`, first equality). -/
def mutualInductanceDiskFlux (μ₀ k a₂ : ℝ) (γ₁ : ℝ → Euclid3) (ι : ℂ → Euclid3)
    (nHat : Euclid3) : ℂ :=
  ((μ₀ / (4 * Real.pi) : ℝ) : ℂ) *
    ∫ z in Metric.ball (0 : ℂ) a₂, ∫ φ₁ in (0 : ℝ)..(2 * Real.pi),
      fluxKernelF k ‖ι z - γ₁ φ₁‖ *
        ((⟪nHat, cross3 (ι z - γ₁ φ₁) (deriv γ₁ φ₁)⟫_ℝ : ℝ) : ℂ)

/-- Definitional unfolding of `mutualInductanceDiskFlux`. -/
theorem mutualInductanceDiskFlux_def (μ₀ k a₂ : ℝ) (γ₁ : ℝ → Euclid3) (ι : ℂ → Euclid3)
    (nHat : Euclid3) :
    mutualInductanceDiskFlux μ₀ k a₂ γ₁ ι nHat =
      ((μ₀ / (4 * Real.pi) : ℝ) : ℂ) *
        ∫ z in Metric.ball (0 : ℂ) a₂, ∫ φ₁ in (0 : ℝ)..(2 * Real.pi),
          fluxKernelF k ‖ι z - γ₁ φ₁‖ *
            ((⟪nHat, cross3 (ι z - γ₁ φ₁) (deriv γ₁ φ₁)⟫_ℝ : ℝ) : ℂ) := by
  rw [mutualInductanceDiskFlux]

/-! ### Parallel and orthogonal circular loop parametrizations and double integrals -/

/-- Parametrization $\mathbf{r}_1(\phi_1) = a_1(\cos\phi_1, \sin\phi_1, 0)^T$ of the first
circular loop in the $xy$-plane centered at the origin (`main.tex:62`). -/
def parallelLoop1 (a₁ φ₁ : ℝ) : Euclid3 :=
  euc3 (a₁ * Real.cos φ₁) (a₁ * Real.sin φ₁) 0

/-- Definitional unfolding of `parallelLoop1`. -/
theorem parallelLoop1_def (a₁ φ₁ : ℝ) :
    parallelLoop1 a₁ φ₁ = euc3 (a₁ * Real.cos φ₁) (a₁ * Real.sin φ₁) 0 := by
  rw [parallelLoop1]

/-- Parametrization $\mathbf{r}_2(\phi_2) = \mathbf{R} + a_2(\cos\phi_2, \sin\phi_2, 0)^T$ of
the parallel second circular loop centered at `R` (`main.tex:62`). -/
def parallelLoop2 (a₂ : ℝ) (R : Euclid3) (φ₂ : ℝ) : Euclid3 :=
  R + parallelLoop1 a₂ φ₂

/-- Definitional unfolding of `parallelLoop2`. -/
theorem parallelLoop2_def (a₂ : ℝ) (R : Euclid3) (φ₂ : ℝ) :
    parallelLoop2 a₂ R φ₂ = R + parallelLoop1 a₂ φ₂ := by rw [parallelLoop2]

/-- Flat disk embedding $z \mapsto \mathbf{R} + (z.\mathrm{re}, z.\mathrm{im}, 0)$ spanning the
parallel loop `parallelLoop2 a₂ R`. -/
def parallelDiskMap (R : Euclid3) (z : ℂ) : Euclid3 :=
  R + euc3 z.re z.im 0

/-- Definitional unfolding of `parallelDiskMap`. -/
theorem parallelDiskMap_def (R : Euclid3) (z : ℂ) :
    parallelDiskMap R z = R + euc3 z.re z.im 0 := by rw [parallelDiskMap]

/-- Boundary of `parallelDiskMap R` along `circleMap 0 a₂` equals `parallelLoop2 a₂ R`. -/
@[simp] theorem parallelDiskMap_circleMap (a₂ : ℝ) (R : Euclid3) (φ₂ : ℝ) :
    parallelDiskMap R (circleMap 0 a₂ φ₂) = parallelLoop2 a₂ R φ₂ := by
  simp [parallelDiskMap_def, parallelLoop2_def, parallelLoop1_def, circleMap]

/-- Reparametrized first loop $\mathbf{r}_1(\phi_1) = (-a_1\cos\phi_1, -a_1\sin\phi_1, 0)^T$
matching the angular sign convention of `eq:inductance_rings_O` and `eq:inductance_ABC_O`. -/
def orthoLoop1 (a₁ φ₁ : ℝ) : Euclid3 :=
  euc3 (-a₁ * Real.cos φ₁) (-a₁ * Real.sin φ₁) 0

/-- Definitional unfolding of `orthoLoop1`. -/
theorem orthoLoop1_def (a₁ φ₁ : ℝ) :
    orthoLoop1 a₁ φ₁ = euc3 (-a₁ * Real.cos φ₁) (-a₁ * Real.sin φ₁) 0 := by rw [orthoLoop1]

/-- `orthoLoop1 a₁ φ₁` is the $\pi$-phase shift of `parallelLoop1 a₁`. -/
theorem orthoLoop1_eq_parallelLoop1_add_pi (a₁ φ₁ : ℝ) :
    orthoLoop1 a₁ φ₁ = parallelLoop1 a₁ (φ₁ + Real.pi) := by
  simp only [orthoLoop1_def, parallelLoop1_def, Real.cos_add_pi, Real.sin_add_pi]
  ring_nf

/-- Parametrization $\mathbf{r}_2^{\perp}(\phi_2) = \mathbf{R} + (0, a_2\sin\phi_2, -a_2\cos\phi_2)$
of the orthogonal second circular loop in a plane parallel to the $yz$-plane. -/
def orthoLoop2 (a₂ : ℝ) (R : Euclid3) (φ₂ : ℝ) : Euclid3 :=
  R + euc3 0 (a₂ * Real.sin φ₂) (-a₂ * Real.cos φ₂)

/-- Definitional unfolding of `orthoLoop2`. -/
theorem orthoLoop2_def (a₂ : ℝ) (R : Euclid3) (φ₂ : ℝ) :
    orthoLoop2 a₂ R φ₂ = R + euc3 0 (a₂ * Real.sin φ₂) (-a₂ * Real.cos φ₂) := by rw [orthoLoop2]

/-- Flat disk embedding $z \mapsto \mathbf{R} + (0, z.\mathrm{re}, z.\mathrm{im})$ spanning the
orthogonal loop `orthoLoop2 a₂ R`. -/
def orthoDiskMap (R : Euclid3) (z : ℂ) : Euclid3 :=
  R + euc3 0 z.re z.im

/-- Definitional unfolding of `orthoDiskMap`. -/
theorem orthoDiskMap_def (R : Euclid3) (z : ℂ) :
    orthoDiskMap R z = R + euc3 0 z.re z.im := by rw [orthoDiskMap]

/-- Boundary of `orthoDiskMap R` along `circleMap 0 a₂ (φ₂ - π/2)` equals `orthoLoop2 a₂ R φ₂`. -/
@[simp] theorem orthoDiskMap_circleMap (a₂ : ℝ) (R : Euclid3) (φ₂ : ℝ) :
    orthoDiskMap R (circleMap 0 a₂ (φ₂ - Real.pi / 2)) = orthoLoop2 a₂ R φ₂ := by
  simp only [orthoDiskMap_def, orthoLoop2_def, circleMap, zero_add, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.mul_im, zero_mul, add_zero,
    Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, mul_neg, neg_mul, neg_zero, sub_zero]

/-- Transverse separation $\Delta b = \sqrt{(\Delta x)^2 + (\Delta y)^2}$ (`main.tex:123`). -/
def deltaB (R : Euclid3) : ℝ := Real.sqrt (R 0 ^ 2 + R 1 ^ 2)

/-- Definitional unfolding of `deltaB`. -/
theorem deltaB_def (R : Euclid3) : deltaB R = Real.sqrt (R 0 ^ 2 + R 1 ^ 2) := by rw [deltaB]

/-- Coefficient $A^{\|}(\phi_2)$ in `eq:inductance_ABC_P`. -/
def coeffAPar (a₁ a₂ : ℝ) (R : Euclid3) (φ₂ : ℝ) : ℝ :=
  R 2 ^ 2 + deltaB R ^ 2 + 2 * a₂ * (R 0 * Real.cos φ₂ + R 1 * Real.sin φ₂) + a₁ ^ 2 + a₂ ^ 2

/-- Definitional unfolding of `coeffAPar`. -/
theorem coeffAPar_def (a₁ a₂ : ℝ) (R : Euclid3) (φ₂ : ℝ) :
    coeffAPar a₁ a₂ R φ₂ =
      R 2 ^ 2 + deltaB R ^ 2 + 2 * a₂ * (R 0 * Real.cos φ₂ + R 1 * Real.sin φ₂) +
        a₁ ^ 2 + a₂ ^ 2 := by rw [coeffAPar]

/-- Coefficient $B^{\|}(\phi_2)$ in `eq:inductance_ABC_P`. -/
def coeffBPar (a₁ a₂ : ℝ) (R : Euclid3) (φ₂ : ℝ) : ℝ :=
  -2 * R 0 * a₁ - 2 * a₁ * a₂ * Real.cos φ₂

/-- Definitional unfolding of `coeffBPar`. -/
theorem coeffBPar_def (a₁ a₂ : ℝ) (R : Euclid3) (φ₂ : ℝ) :
    coeffBPar a₁ a₂ R φ₂ = -2 * R 0 * a₁ - 2 * a₁ * a₂ * Real.cos φ₂ := by rw [coeffBPar]

/-- Coefficient $C^{\|}(\phi_2)$ in `eq:inductance_ABC_P`. -/
def coeffCPar (a₁ a₂ : ℝ) (R : Euclid3) (φ₂ : ℝ) : ℝ :=
  -2 * R 1 * a₁ - 2 * a₁ * a₂ * Real.sin φ₂

/-- Definitional unfolding of `coeffCPar`. -/
theorem coeffCPar_def (a₁ a₂ : ℝ) (R : Euclid3) (φ₂ : ℝ) :
    coeffCPar a₁ a₂ R φ₂ = -2 * R 1 * a₁ - 2 * a₁ * a₂ * Real.sin φ₂ := by rw [coeffCPar]

/-- Parallel mutual inductance $L^{\|}_{12}$ from `eq:inductance_rings_P`. -/
def mutualInductanceParallel (μ₀ k a₁ a₂ : ℝ) (R : Euclid3) : ℂ :=
  ((μ₀ * a₁ * a₂ / (4 * Real.pi) : ℝ) : ℂ) *
    ∫ φ₂ in (0 : ℝ)..(2 * Real.pi), ∫ φ₁ in (0 : ℝ)..(2 * Real.pi),
      ((Real.cos (φ₂ - φ₁) : ℝ) : ℂ) *
        helmholtzGreen k
          (Real.sqrt (coeffAPar a₁ a₂ R φ₂ + coeffBPar a₁ a₂ R φ₂ * Real.cos φ₁ +
            coeffCPar a₁ a₂ R φ₂ * Real.sin φ₁))

/-- Definitional unfolding of `mutualInductanceParallel`. -/
theorem mutualInductanceParallel_def (μ₀ k a₁ a₂ : ℝ) (R : Euclid3) :
    mutualInductanceParallel μ₀ k a₁ a₂ R =
      ((μ₀ * a₁ * a₂ / (4 * Real.pi) : ℝ) : ℂ) *
        ∫ φ₂ in (0 : ℝ)..(2 * Real.pi), ∫ φ₁ in (0 : ℝ)..(2 * Real.pi),
          ((Real.cos (φ₂ - φ₁) : ℝ) : ℂ) *
            helmholtzGreen k
              (Real.sqrt (coeffAPar a₁ a₂ R φ₂ + coeffBPar a₁ a₂ R φ₂ * Real.cos φ₁ +
                coeffCPar a₁ a₂ R φ₂ * Real.sin φ₁)) := by rw [mutualInductanceParallel]

/-- Coefficient $A^{\perp}(\phi_2)$ in `eq:inductance_ABC_O`. -/
def coeffAOrtho (a₁ a₂ : ℝ) (R : Euclid3) (φ₂ : ℝ) : ℝ :=
  R 2 ^ 2 + deltaB R ^ 2 + 2 * a₂ * (R 1 * Real.sin φ₂ - R 2 * Real.cos φ₂) + a₁ ^ 2 + a₂ ^ 2

/-- Definitional unfolding of `coeffAOrtho`. -/
theorem coeffAOrtho_def (a₁ a₂ : ℝ) (R : Euclid3) (φ₂ : ℝ) :
    coeffAOrtho a₁ a₂ R φ₂ =
      R 2 ^ 2 + deltaB R ^ 2 + 2 * a₂ * (R 1 * Real.sin φ₂ - R 2 * Real.cos φ₂) +
        a₁ ^ 2 + a₂ ^ 2 := by rw [coeffAOrtho]

/-- Coefficient $B^{\perp}(\phi_2)$ in `eq:inductance_ABC_O`. -/
def coeffBOrtho (a₁ : ℝ) (R : Euclid3) : ℝ :=
  2 * R 0 * a₁

/-- Definitional unfolding of `coeffBOrtho`. -/
theorem coeffBOrtho_def (a₁ : ℝ) (R : Euclid3) : coeffBOrtho a₁ R = 2 * R 0 * a₁ := by
  rw [coeffBOrtho]

/-- Coefficient $C^{\perp}(\phi_2)$ in `eq:inductance_ABC_O`. -/
def coeffCOrtho (a₁ a₂ : ℝ) (R : Euclid3) (φ₂ : ℝ) : ℝ :=
  2 * R 1 * a₁ + 2 * a₁ * a₂ * Real.sin φ₂

/-- Definitional unfolding of `coeffCOrtho`. -/
theorem coeffCOrtho_def (a₁ a₂ : ℝ) (R : Euclid3) (φ₂ : ℝ) :
    coeffCOrtho a₁ a₂ R φ₂ = 2 * R 1 * a₁ + 2 * a₁ * a₂ * Real.sin φ₂ := by rw [coeffCOrtho]

/-- Orthogonal mutual inductance $L^{\perp}_{12}$ from `eq:inductance_rings_O`. -/
def mutualInductanceOrtho (μ₀ k a₁ a₂ : ℝ) (R : Euclid3) : ℂ :=
  -((μ₀ * a₁ * a₂ / (4 * Real.pi) : ℝ) : ℂ) *
    ∫ φ₂ in (0 : ℝ)..(2 * Real.pi), ∫ φ₁ in (0 : ℝ)..(2 * Real.pi),
      ((Real.cos φ₁ * Real.cos φ₂ : ℝ) : ℂ) *
        helmholtzGreen k
          (Real.sqrt (coeffAOrtho a₁ a₂ R φ₂ + coeffBOrtho a₁ R * Real.cos φ₁ +
            coeffCOrtho a₁ a₂ R φ₂ * Real.sin φ₁))

/-- Definitional unfolding of `mutualInductanceOrtho`. -/
theorem mutualInductanceOrtho_def (μ₀ k a₁ a₂ : ℝ) (R : Euclid3) :
    mutualInductanceOrtho μ₀ k a₁ a₂ R =
      -((μ₀ * a₁ * a₂ / (4 * Real.pi) : ℝ) : ℂ) *
        ∫ φ₂ in (0 : ℝ)..(2 * Real.pi), ∫ φ₁ in (0 : ℝ)..(2 * Real.pi),
          ((Real.cos φ₁ * Real.cos φ₂ : ℝ) : ℂ) *
            helmholtzGreen k
              (Real.sqrt (coeffAOrtho a₁ a₂ R φ₂ + coeffBOrtho a₁ R * Real.cos φ₁ +
                coeffCOrtho a₁ a₂ R φ₂ * Real.sin φ₁)) := by rw [mutualInductanceOrtho]

/-! ### Spherical coordinates, angular Laplacian, and first recurrence terms -/

/-- Unit direction $\hat{\mathbf{R}}(\vartheta, \varphi) =
(\sin\vartheta\cos\varphi, \sin\vartheta\sin\varphi, \cos\vartheta)$ in `Euclid3`. -/
def sphericalUnitVec (ϑ φ : ℝ) : Euclid3 :=
  euc3 (Real.sin ϑ * Real.cos φ) (Real.sin ϑ * Real.sin φ) (Real.cos ϑ)

/-- Definitional unfolding of `sphericalUnitVec`. -/
theorem sphericalUnitVec_def (ϑ φ : ℝ) :
    sphericalUnitVec ϑ φ =
      euc3 (Real.sin ϑ * Real.cos φ) (Real.sin ϑ * Real.sin φ) (Real.cos ϑ) := by
  rw [sphericalUnitVec]

/-- Unit Euclidean norm of `sphericalUnitVec ϑ φ`. -/
@[simp] theorem norm_sphericalUnitVec (ϑ φ : ℝ) : ‖sphericalUnitVec ϑ φ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, sphericalUnitVec_def, norm_sq_euc3]
  have h1 : (Real.sin ϑ * Real.cos φ) ^ 2 + (Real.sin ϑ * Real.sin φ) ^ 2 = Real.sin ϑ ^ 2 := by
    calc (Real.sin ϑ * Real.cos φ) ^ 2 + (Real.sin ϑ * Real.sin φ) ^ 2
        = Real.sin ϑ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = Real.sin ϑ ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = Real.sin ϑ ^ 2 := mul_one _
  rw [h1, Real.sin_sq_add_cos_sq]

/-- Spherical coordinate vector $\mathbf{R}(R, \vartheta, \varphi) = R\,\hat{\mathbf{R}}(\vartheta,
\varphi)$. -/
def sphericalVec (R ϑ φ : ℝ) : Euclid3 := R • sphericalUnitVec ϑ φ

/-- Definitional unfolding of `sphericalVec`. -/
theorem sphericalVec_def (R ϑ φ : ℝ) : sphericalVec R ϑ φ = R • sphericalUnitVec ϑ φ := by
  rw [sphericalVec]

/-- Norm of `sphericalVec R ϑ φ`. -/
@[simp] theorem norm_sphericalVec (R ϑ φ : ℝ) : ‖sphericalVec R ϑ φ‖ = |R| := by
  rw [sphericalVec_def, norm_smul, Real.norm_eq_abs, norm_sphericalUnitVec, mul_one]

/-- Angular part $\Delta_{\vartheta,\varphi} f = \partial_{\vartheta\vartheta} f +
\cot\vartheta\,\partial_\vartheta f + \sin^{-2}\vartheta\,\partial_{\varphi\varphi} f$ of the
three-dimensional Laplacian (`eq:Ln_recurrence`). -/
def angularLaplacian (f : ℝ → ℝ → ℂ) (ϑ φ : ℝ) : ℂ :=
  iteratedDeriv 2 (fun t ↦ f t φ) ϑ +
    ((Real.cos ϑ / Real.sin ϑ : ℝ) : ℂ) * deriv (fun t ↦ f t φ) ϑ +
    (((Real.sin ϑ ^ 2)⁻¹ : ℝ) : ℂ) * iteratedDeriv 2 (fun p ↦ f ϑ p) φ

/-- Definitional unfolding of `angularLaplacian`. -/
theorem angularLaplacian_def (f : ℝ → ℝ → ℂ) (ϑ φ : ℝ) :
    angularLaplacian f ϑ φ =
      iteratedDeriv 2 (fun t ↦ f t φ) ϑ +
        ((Real.cos ϑ / Real.sin ϑ : ℝ) : ℂ) * deriv (fun t ↦ f t φ) ϑ +
        (((Real.sin ϑ ^ 2)⁻¹ : ℝ) : ℂ) * iteratedDeriv 2 (fun p ↦ f ϑ p) φ := by
  rw [angularLaplacian]

/-- Forward Atkinson–Wilcox recurrence step solving
$-2in\,\mathcal{L}_{n+1} + n(n-1)\mathcal{L}_n + \Delta_{\vartheta,\varphi}\mathcal{L}_n = 0$
(`eq:Ln_recurrence`) for $\mathcal{L}_{n+1}$ in terms of $\mathcal{L}_n$. -/
def atkinsonWilcoxRecurrenceStep (Lprev : ℝ → ℝ → ℂ) (n : ℕ) (ϑ φ : ℝ) : ℂ :=
  (((n * (n - 1) : ℕ) : ℂ) * Lprev ϑ φ + angularLaplacian Lprev ϑ φ) /
    (2 * Complex.I * (n : ℂ))

/-- Definitional unfolding of `atkinsonWilcoxRecurrenceStep`. -/
theorem atkinsonWilcoxRecurrenceStep_def (Lprev : ℝ → ℝ → ℂ) (n : ℕ) (ϑ φ : ℝ) :
    atkinsonWilcoxRecurrenceStep Lprev n ϑ φ =
      (((n * (n - 1) : ℕ) : ℂ) * Lprev ϑ φ + angularLaplacian Lprev ϑ φ) /
        (2 * Complex.I * (n : ℂ)) := by rw [atkinsonWilcoxRecurrenceStep]

/-- Closed-form first Atkinson–Wilcox coefficient $\mathcal{L}^{\|}_1(\vartheta)$ for parallel
circular loops (`eq:L1P`). -/
def L1Parallel (μ₀ k a₁ a₂ ϑ : ℝ) : ℂ :=
  ((Real.pi * μ₀ * k * a₁ * a₂ *
    Real.besselJ 1 (k * a₁ * Real.sin ϑ) * Real.besselJ 1 (k * a₂ * Real.sin ϑ) : ℝ) : ℂ)

/-- Definitional unfolding of `L1Parallel`. -/
theorem L1Parallel_def (μ₀ k a₁ a₂ ϑ : ℝ) :
    L1Parallel μ₀ k a₁ a₂ ϑ =
      ((Real.pi * μ₀ * k * a₁ * a₂ *
        Real.besselJ 1 (k * a₁ * Real.sin ϑ) * Real.besselJ 1 (k * a₂ * Real.sin ϑ) : ℝ) : ℂ) := by
  rw [L1Parallel]

/-- Geometric factor $\sqrt{1 - \cos^2\varphi\sin^2\vartheta}$ appearing in `eq:L1O`. -/
def orthoRho (ϑ φ : ℝ) : ℝ := Real.sqrt (1 - Real.cos φ ^ 2 * Real.sin ϑ ^ 2)

/-- Definitional unfolding of `orthoRho`. -/
theorem orthoRho_def (ϑ φ : ℝ) :
    orthoRho ϑ φ = Real.sqrt (1 - Real.cos φ ^ 2 * Real.sin ϑ ^ 2) := by rw [orthoRho]

/-- Nonnegativity of `orthoRho`. -/
theorem orthoRho_nonneg (ϑ φ : ℝ) : 0 ≤ orthoRho ϑ φ := Real.sqrt_nonneg _

/-- Identity $\cos^2\vartheta + \sin^2\vartheta\sin^2\varphi = 1 - \cos^2\varphi\sin^2\vartheta$. -/
theorem cos_sq_add_sin_sq_mul_sin_sq (ϑ φ : ℝ) :
    Real.cos ϑ ^ 2 + Real.sin ϑ ^ 2 * Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 * Real.sin ϑ ^ 2 := by
  have h1 : Real.cos ϑ ^ 2 = 1 - Real.sin ϑ ^ 2 := by linarith [Real.sin_sq_add_cos_sq ϑ]
  have h2 : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
  rw [h1, h2]; ring

/-- Closed-form first Atkinson–Wilcox coefficient $\mathcal{L}^{\perp}_1(\vartheta, \varphi)$ for
orthogonal circular loops (`eq:L1O`). -/
def L1Ortho (μ₀ k a₁ a₂ ϑ φ : ℝ) : ℂ :=
  ((-Real.pi * μ₀ * k * a₁ * a₂ * (Real.cos φ * Real.cos ϑ / orthoRho ϑ φ) *
    Real.besselJ 1 (k * a₁ * Real.sin ϑ) * Real.besselJ 1 (k * a₂ * orthoRho ϑ φ) : ℝ) : ℂ)

/-- Definitional unfolding of `L1Ortho`. -/
theorem L1Ortho_def (μ₀ k a₁ a₂ ϑ φ : ℝ) :
    L1Ortho μ₀ k a₁ a₂ ϑ φ =
      ((-Real.pi * μ₀ * k * a₁ * a₂ * (Real.cos φ * Real.cos ϑ / orthoRho ϑ φ) *
        Real.besselJ 1 (k * a₁ * Real.sin ϑ) * Real.besselJ 1 (k * a₂ * orthoRho ϑ φ) : ℝ) :
        ℂ) := by rw [L1Ortho]

end Papers.arxiv_2609_14322

end
