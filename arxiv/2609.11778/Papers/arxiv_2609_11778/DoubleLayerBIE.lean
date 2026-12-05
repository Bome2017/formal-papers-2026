module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Krantz, Pritpal Matharu, and
Anna-Karin Tornberg, "Tolerance-driven close evaluation of the Stokes double layer potential on
axisymmetric surfaces", arXiv:2609.11778 (v1), https://arxiv.org/abs/2609.11778v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2609_11778.CompletionFlow
public import Papers.arxiv_2609_11778.DoubleLayerPotential
public import Papers.arxiv_2609_11778.LineErrorIndicators

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Completed Stokes Boundary Integral Formulation, QBX Jump Relations, and Upsampled Quadrature

This module formalizes the multi-particle completed Stokes velocity representation, two-sided
normal double-layer jump limits, two-sided QBX on-surface recovery and stability, the Fredholm
second-kind boundary integral equation equivalence, analytical jump limits for arbitrary Lipschitz
surface densities on the sphere, upsampled tensor-product Gauss–Legendre/trapezoidal surface
quadrature, discrete azimuthal rotation equivariance, meridian QBX weight storage reduction, and
shifted check-grid error metrics in Krantz, Matharu, and Tornberg (`arXiv:2609.11778v1`), proved
under standard Lean axioms.

## Main declarations

* `particleDoubleLayerPotential`, `multiParticleDoubleLayer`, `completedVelocity`,
  `completedVelocity_const_density_eq_uBg_add_completionFlow`:
  world-frame and multi-particle completed Stokes velocity fields and exterior constant-density
  nullspace.
* `tendsto_two_sided_qbx_avg`, `norm_two_sided_qbx_approx_sub_le`,
  `tendsto_completedVelocity_exterior_eq_rigidBodyVel_iff`,
  `continuousAt_doubleLayerPotential_sphere_sub_const`,
  `tendsto_doubleLayerPotential_sphere_lipschitz_exterior`,
  `tendsto_doubleLayerPotential_sphere_lipschitz_interior`,
  `tendsto_two_sided_qbx_sphere_lipschitz`,
  `tendsto_completedVelocity_sphere_lipschitz_eq_rigidBodyVel_iff`:
  two-sided QBX limit averaging and error bound, Fredholm second-kind BIE equivalence, and
  analytical two-sided normal jump limits for Lipschitz surface densities on $S^2(a_0)$.
* `polarGaussLegendreNode`, `polarGaussLegendreWeight`, `upsampledSurfaceQuad`,
  `upsampledSurfaceQuad_apply_eq_stressletTensor`, `card_upsampledNodes`, `azimuthalShiftEquiv`,
  `azimuthRot_upsampledSurfaceQuad`, `meridianWeightApply`, `card_meridianWeightTable_mul_nPhi`:
  upsampled tensor-product surface quadrature, $\kappa^2$ node scaling, discrete azimuthal
  rotation equivariance, and meridian QBX weight storage reduction.
* `shiftedAzimuthalCheckNode`, `shiftedAzimuthalCheckNode_ne_periodicTrapezoidalNode`,
  `normalizedNoSlipError`, `normalizedQuadError`,
  `normalizedNoSlipError_le_add_normalizedQuadError`, `checkGridL2Error`, `checkGridLinfError`,
  `checkGridL2Error_le_checkGridLinfError`,
  `checkGridL2Error_le_checkGridLinfError_of_sum_eq_one`:
  azimuthally shifted check-grid non-coincidence, normalized no-slip and quadrature error
  metrics, triangle inequality, and area-normalized $L^2$ vs $L^\infty$ check-grid bounds.

## Source correspondence

* `\label{s:problem_setting}`, `\eqref{eq:no_slip_rigid_body}`, `\eqref{eq:compflow}`,
  `\eqref{eq:u_dlp}`, `\eqref{eq:jump}`, `\eqref{eq:integral_equation}`
  (`manuscript.tex:170-216`).
* `\label{ss:axisymmetric_discretization}`, `\eqref{eq:upsampled_quadrature}`,
  `\eqref{eq:qbx_two_sided}` (`manuscript.tex:217-284`).
* `\label{ss:cluster}`, `\eqref{eq:cluster_noslip_error}`, `\eqref{eq:cluster_quadrature_error}`
  (`manuscript.tex:1558-1614`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_11778

open Filter InnerProductSpace MeasureTheory Set Topology
open scoped ContDiff Matrix RealInnerProductSpace

private lemma vec3_ext {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i <;> assumption

private lemma norm_sq_vec3 (u : EuclideanSpace ℝ (Fin 3)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-! ### Completed Multi-Particle Velocity, Jump Relations, Two-Sided QBX, and Second-Kind BIE -/

/-- World-frame double layer potential contribution from a single rigid axisymmetric particle with
center `xCenter` and orthogonal orientation `orient`. -/
def particleDoubleLayerPotential (a c : ℝ → ℝ) (xCenter : EuclideanSpace ℝ (Fin 3))
    (orient : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  orient (doubleLayerPotential a c (fun ϑ φ ↦ orient.symm (σ ϑ φ)) (orient.symm (x - xCenter)))

theorem particleDoubleLayerPotential_def (a c : ℝ → ℝ) (xCenter : EuclideanSpace ℝ (Fin 3))
    (orient : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    particleDoubleLayerPotential a c xCenter orient σ x =
      orient (doubleLayerPotential a c (fun ϑ φ ↦ orient.symm (σ ϑ φ))
        (orient.symm (x - xCenter))) := rfl

@[simp, grind =] theorem particleDoubleLayerPotential_origin_refl (a c : ℝ → ℝ)
    (σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    particleDoubleLayerPotential a c 0 (LinearIsometryEquiv.refl ℝ _) σ x =
      doubleLayerPotential a c σ x := by
  rw [particleDoubleLayerPotential_def, sub_zero]; rfl

@[simp, grind =] theorem particleDoubleLayerPotential_zero (a c : ℝ → ℝ)
    (xCenter : EuclideanSpace ℝ (Fin 3))
    (orient : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    particleDoubleLayerPotential a c xCenter orient 0 x = 0 := by
  simp [particleDoubleLayerPotential_def]

/-- Multi-particle Stokes double layer potential
$\boldsymbol{\mathcal{D}}[\boldsymbol{\sigma}; \Gamma](\boldsymbol{x}) =
\sum_{q=1}^m \boldsymbol{\mathcal{D}}[\boldsymbol{\sigma}_q; \Gamma_q](\boldsymbol{x})$. -/
def multiParticleDoubleLayer {m : ℕ} (a c : Fin m → ℝ → ℝ)
    (xCenter : Fin m → EuclideanSpace ℝ (Fin 3))
    (orient : Fin m → (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)))
    (σ : Fin m → ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ∑ q : Fin m, particleDoubleLayerPotential (a q) (c q) (xCenter q) (orient q) (σ q) x

theorem multiParticleDoubleLayer_def {m : ℕ} (a c : Fin m → ℝ → ℝ)
    (xCenter : Fin m → EuclideanSpace ℝ (Fin 3))
    (orient : Fin m → (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)))
    (σ : Fin m → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    multiParticleDoubleLayer a c xCenter orient σ x =
      ∑ q : Fin m, particleDoubleLayerPotential (a q) (c q) (xCenter q) (orient q) (σ q) x := rfl

@[simp, grind =] theorem multiParticleDoubleLayer_zero {m : ℕ} (a c : Fin m → ℝ → ℝ)
    (xCenter : Fin m → EuclideanSpace ℝ (Fin 3))
    (orient : Fin m → (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) :
    multiParticleDoubleLayer a c xCenter orient 0 x = 0 := by simp [multiParticleDoubleLayer_def]

/-- Multi-particle completed Stokes velocity representation
$\boldsymbol{u}(\boldsymbol{x}) = \boldsymbol{u}_{\mathrm{bg}}(\boldsymbol{x}) +
\boldsymbol{\mathcal{D}}[\boldsymbol{\sigma}; \Gamma](\boldsymbol{x}) +
\boldsymbol{\mathcal{V}}(\boldsymbol{x})$. -/
def completedVelocity {m Nsrc : ℕ}
    (uBg : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (a c : Fin m → ℝ → ℝ) (xCenter : Fin m → EuclideanSpace ℝ (Fin 3))
    (orient : Fin m → (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)))
    (σ : Fin m → ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
    (ySrc : Fin m → Fin Nsrc → EuclideanSpace ℝ (Fin 3))
    (force torque : Fin m → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  uBg x + multiParticleDoubleLayer a c xCenter orient σ x + completionFlow ySrc force torque x

theorem completedVelocity_def {m Nsrc : ℕ}
    (uBg : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (a c : Fin m → ℝ → ℝ) (xCenter : Fin m → EuclideanSpace ℝ (Fin 3))
    (orient : Fin m → (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)))
    (σ : Fin m → ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
    (ySrc : Fin m → Fin Nsrc → EuclideanSpace ℝ (Fin 3))
    (force torque : Fin m → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    completedVelocity uBg a c xCenter orient σ ySrc force torque x =
      uBg x + multiParticleDoubleLayer a c xCenter orient σ x +
        completionFlow ySrc force torque x := rfl

@[simp, grind =] theorem completedVelocity_apply {m Nsrc : ℕ}
    (uBg : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (a c : Fin m → ℝ → ℝ) (xCenter : Fin m → EuclideanSpace ℝ (Fin 3))
    (orient : Fin m → (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)))
    (σ : Fin m → ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
    (ySrc : Fin m → Fin Nsrc → EuclideanSpace ℝ (Fin 3))
    (force torque : Fin m → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    completedVelocity uBg a c xCenter orient σ ySrc force torque x i =
      uBg x i + multiParticleDoubleLayer a c xCenter orient σ x i +
        completionFlow ySrc force torque x i := rfl

/-- Constant-density nullspace of `multiParticleDoubleLayer` in the exterior fluid domain: if
$\boldsymbol{x}$ lies exterior to every positioned particle solid, then any per-particle constant
densities contribute zero to `completedVelocity`. -/
theorem completedVelocity_const_density_eq_uBg_add_completionFlow {m Nsrc : ℕ}
    (uBg : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {a c : Fin m → ℝ → ℝ} (ha : ∀ q, ContDiff ℝ 2 (a q)) (hc : ∀ q, ContDiff ℝ 2 (c q))
    (xCenter : Fin m → EuclideanSpace ℝ (Fin 3))
    (orient : Fin m → (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)))
    (C : Fin m → EuclideanSpace ℝ (Fin 3))
    (ySrc : Fin m → Fin Nsrc → EuclideanSpace ℝ (Fin 3))
    (force torque : Fin m → EuclideanSpace ℝ (Fin 3))
    {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ∀ q, (orient q).symm (x - xCenter q) ∉ axisymmetricSolidSet (a q) (c q)) :
    completedVelocity uBg a c xCenter orient (fun q _ _ ↦ C q) ySrc force torque x =
      uBg x + completionFlow ySrc force torque x := by
  rw [completedVelocity_def, multiParticleDoubleLayer_def]
  have hzero : ∀ q : Fin m,
      particleDoubleLayerPotential (a q) (c q) (xCenter q) (orient q) (fun _ _ ↦ C q) x = 0 :=
    fun q ↦ by
      rw [particleDoubleLayerPotential_def,
        doubleLayerPotential_const_exterior_eq_zero (ha q) (hc q) _ (hx q), map_zero]
  simp [hzero]

/-- **Two-sided QBX on-surface recovery and jump discontinuity**: when the exterior and interior
normal rays of a potential `pot` converge to `D - 4π • σx` and `D + 4π • σx` as $\varsigma \to 0^+$,
their symmetric average converges to `D` and their difference converges to `8π • σx`. -/
theorem tendsto_two_sided_qbx_avg {pot : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x nHat D σx : EuclideanSpace ℝ (Fin 3)}
    (hplus : Tendsto (fun ς : ℝ ↦ pot (x + ς • nHat)) (𝓝[>] 0) (𝓝 (D - (4 * Real.pi) • σx)))
    (hminus : Tendsto (fun ς : ℝ ↦ pot (x - ς • nHat)) (𝓝[>] 0) (𝓝 (D + (4 * Real.pi) • σx))) :
    Tendsto (fun ς : ℝ ↦ (1 / 2 : ℝ) • (pot (x + ς • nHat) + pot (x - ς • nHat))) (𝓝[>] 0)
        (𝓝 D) ∧
      Tendsto (fun ς : ℝ ↦ pot (x - ς • nHat) - pot (x + ς • nHat)) (𝓝[>] 0)
        (𝓝 ((8 * Real.pi) • σx)) := by
  have havg : (1 / 2 : ℝ) • ((D - (4 * Real.pi) • σx) + (D + (4 * Real.pi) • σx)) = D := by
    ext i; simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]; ring
  have hsub : (D + (4 * Real.pi) • σx) - (D - (4 * Real.pi) • σx) = (8 * Real.pi) • σx := by
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  exact ⟨havg ▸ (hplus.add hminus).const_smul (1 / 2 : ℝ), hsub ▸ hminus.sub hplus⟩

/-- Stability bound for two-sided QBX: if one-sided expansions `Qplus` and `Qminus` approximate
`D - 4π • σx` and `D + 4π • σx` within tolerance $\varepsilon$, their average approximates `D`
within $\varepsilon$. -/
theorem norm_two_sided_qbx_approx_sub_le {D σx Qplus Qminus : EuclideanSpace ℝ (Fin 3)} {ε : ℝ}
    (hplus : ‖Qplus - (D - (4 * Real.pi) • σx)‖ ≤ ε)
    (hminus : ‖Qminus - (D + (4 * Real.pi) • σx)‖ ≤ ε) :
    ‖(1 / 2 : ℝ) • (Qplus + Qminus) - D‖ ≤ ε := by
  have hdiff : (1 / 2 : ℝ) • (Qplus + Qminus) - D =
      (1 / 2 : ℝ) • ((Qplus - (D - (4 * Real.pi) • σx)) +
        (Qminus - (D + (4 * Real.pi) • σx))) := by
    ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  linarith [norm_add_le (Qplus - (D - (4 * Real.pi) • σx)) (Qminus - (D + (4 * Real.pi) • σx))]

/-- **Fredholm Second-Kind Boundary Integral Equation Equivalence.** When the background flow is
continuous at $\boldsymbol{x}$, interior completion point sources are disjoint from
$\boldsymbol{x}$, and `multiParticleDoubleLayer` has exterior normal limit
$\boldsymbol{\mathcal{D}}(\boldsymbol{x}) - 4\pi \boldsymbol{\sigma}(\boldsymbol{x})$, the exterior
normal limit of `completedVelocity` equals `rigidBodyVel uq ωq xq x` if and only if
$\boldsymbol{u}_q + \boldsymbol{\omega}_q \times (\boldsymbol{x} - \boldsymbol{x}_q) =
\boldsymbol{u}_{\mathrm{bg}}(\boldsymbol{x}) + \boldsymbol{\mathcal{D}}(\boldsymbol{x}) -
4\pi \boldsymbol{\sigma}(\boldsymbol{x}) + \boldsymbol{\mathcal{V}}(\boldsymbol{x})$. -/
theorem tendsto_completedVelocity_exterior_eq_rigidBodyVel_iff {m Nsrc : ℕ}
    {uBg : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {a c : Fin m → ℝ → ℝ} {xCenter : Fin m → EuclideanSpace ℝ (Fin 3)}
    {orient : Fin m → (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))}
    {σ : Fin m → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    {ySrc : Fin m → Fin Nsrc → EuclideanSpace ℝ (Fin 3)}
    (force torque : Fin m → EuclideanSpace ℝ (Fin 3))
    {x nHat σx : EuclideanSpace ℝ (Fin 3)} (uq ωq xq : EuclideanSpace ℝ (Fin 3))
    (huBg : ContinuousAt uBg x) (hySrc : ∀ q s, ySrc q s ≠ x)
    (hjump : Tendsto (fun ς : ℝ ↦ multiParticleDoubleLayer a c xCenter orient σ (x + ς • nHat))
      (𝓝[>] 0) (𝓝 (multiParticleDoubleLayer a c xCenter orient σ x - (4 * Real.pi) • σx))) :
    Tendsto (fun ς : ℝ ↦
        completedVelocity uBg a c xCenter orient σ ySrc force torque (x + ς • nHat))
      (𝓝[>] 0) (𝓝 (rigidBodyVel uq ωq xq x)) ↔
      rigidBodyVel uq ωq xq x =
        uBg x + multiParticleDoubleLayer a c xCenter orient σ x - (4 * Real.pi) • σx +
          completionFlow ySrc force torque x := by
  let Ω : Set (EuclideanSpace ℝ (Fin 3)) := ⋂ q : Fin m, ⋂ s : Fin Nsrc, {ySrc q s}ᶜ
  have hΩ_open : IsOpen Ω :=
    isOpen_iInter_of_finite fun q ↦ isOpen_iInter_of_finite fun s ↦ isClosed_singleton.isOpen_compl
  have hx_mem : x ∈ Ω := mem_iInter.mpr fun q ↦ mem_iInter.mpr fun s ↦ (hySrc q s).symm
  have hnotMem : ∀ q s, ySrc q s ∉ Ω := fun q s hm ↦
    (mem_iInter.mp (mem_iInter.mp hm q) s) rfl
  have hV : ContinuousAt (completionFlow ySrc force torque) x :=
    (TauCeti.PDE.isHomogeneousStokesOn_iff.mp
      (isHomogeneousStokesOn_completionFlow ySrc force torque
        hnotMem)).contDiffOn_vel.continuousOn.continuousAt
      (hΩ_open.mem_nhds hx_mem)
  have hline : Tendsto (fun ς : ℝ ↦ x + ς • nHat) (𝓝[>] 0) (𝓝 x) := by
    simpa using ((by fun_prop : Continuous fun ς : ℝ ↦ x + ς • nHat).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hlim : Tendsto (fun ς : ℝ ↦
        completedVelocity uBg a c xCenter orient σ ySrc force torque (x + ς • nHat))
      (𝓝[>] 0) (𝓝 (uBg x + multiParticleDoubleLayer a c xCenter orient σ x -
        (4 * Real.pi) • σx + completionFlow ySrc force torque x)) := by
    have hsum := ((huBg.tendsto.comp hline).add hjump).add (hV.tendsto.comp hline)
    rwa [← add_sub_assoc] at hsum
  exact ⟨fun ht ↦ tendsto_nhds_unique ht hlim, fun heq ↦ heq ▸ hlim⟩

/-! ### Analytical Two-Sided Normal Jump Limits on the Sphere for Lipschitz Densities -/

private lemma sphere_disp_sq (a₀ ς ϑ φ : ℝ) :
    ‖((!₂[0, 0, a₀] : EuclideanSpace ℝ (Fin 3)) + ς • !₂[0, 0, 1]) -
        axisymmetricParam (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ φ‖ ^ 2 =
      4 * a₀ * (a₀ + ς) * Real.sin (ϑ / 2) ^ 2 + ς ^ 2 := by
  have hs2 : Real.sin ϑ = 2 * Real.sin (ϑ / 2) * Real.cos (ϑ / 2) := by
    conv_lhs => rw [show ϑ = 2 * (ϑ / 2) by ring, Real.sin_two_mul]
  have hc2 : 1 - Real.cos ϑ = 2 * Real.sin (ϑ / 2) ^ 2 := by
    conv_lhs => rw [show ϑ = 2 * (ϑ / 2) by ring, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (ϑ / 2)]
  rw [norm_sq_vec3]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    axisymmetricParam_apply_zero, axisymmetricParam_apply_one, axisymmetricParam_apply_two]
  have h1 : (0 + ς * 0 - a₀ * Real.sin ϑ * Real.cos φ) ^ 2 +
      (0 + ς * 0 - a₀ * Real.sin ϑ * Real.sin φ) ^ 2 +
      (a₀ + ς * 1 - a₀ * Real.cos ϑ) ^ 2 =
      a₀ ^ 2 * Real.sin ϑ ^ 2 + (a₀ * (1 - Real.cos ϑ) + ς) ^ 2 := by
    linear_combination a₀ ^ 2 * Real.sin ϑ ^ 2 * Real.cos_sq_add_sin_sq φ
  rw [h1, hs2, hc2]
  linear_combination 4 * a₀ ^ 2 * Real.sin (ϑ / 2) ^ 2 * Real.sin_sq_add_cos_sq (ϑ / 2)

private lemma sphere_normalVec_eq (a₀ ϑ φ : ℝ) :
    axisymmetricNormalVec (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ φ =
      (a₀ * Real.sin ϑ) • axisymmetricParam (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ φ := by
  have hra : deriv (radialProfile fun _ ↦ a₀) ϑ = a₀ * Real.cos ϑ := by
    simpa using deriv_radialProfile (differentiableAt_const a₀)
  have hax : deriv (axialProfile fun _ ↦ a₀) ϑ = -a₀ * Real.sin ϑ := by
    simpa [neg_mul] using deriv_axialProfile (differentiableAt_const a₀)
  exact vec3_ext (by simp [axisymmetricNormalVec_apply_zero, hax]; ring)
    (by simp [axisymmetricNormalVec_apply_one, hax]; ring)
    (by simp [axisymmetricNormalVec_apply_two, hra])

private lemma continuous_sphere_param (a₀ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ axisymmetricParam (fun _ ↦ a₀) (fun _ ↦ a₀) p.1 p.2) := by
  rw [funext fun p : ℝ × ℝ ↦ axisymmetricParam_def _ _ p.1 p.2]
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun k ↦ ?_)
  fin_cases k <;> dsimp <;> fun_prop

private lemma continuous_sphere_param_phi (a₀ ϑ : ℝ) :
    Continuous (fun φ : ℝ ↦ axisymmetricParam (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ φ) := by
  rw [funext fun φ : ℝ ↦ axisymmetricParam_def _ _ ϑ φ]
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun k ↦ ?_)
  fin_cases k <;> dsimp <;> fun_prop

private lemma norm_doubleLayerIntegrand_sphere_sub_le {a₀ : ℝ} (ha₀ : 0 < a₀) {L : NNReal}
    {σ_sp : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hL : LipschitzWith L σ_sp)
    {ς : ℝ} (hς : |ς| ≤ a₀ / 2) {ϑ : ℝ} (hϑ : ϑ ∈ Icc 0 Real.pi) (φ : ℝ) :
    ‖doubleLayerIntegrand (fun _ ↦ a₀) (fun _ ↦ a₀)
      (fun u v ↦ σ_sp (axisymmetricParam (fun _ ↦ a₀) (fun _ ↦ a₀) u v) - σ_sp !₂[0, 0, a₀])
      ((!₂[0, 0, a₀] : EuclideanSpace ℝ (Fin 3)) + ς • !₂[0, 0, 1]) ϑ φ‖ ≤
      12 * (L : ℝ) * a₀ := by
  let x₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, a₀]
  let γ := axisymmetricParam (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ φ
  let r := (x₀ + ς • (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) - γ
  have hs_nn : 0 ≤ Real.sin (ϑ / 2) :=
    Real.sin_nonneg_of_mem_Icc ⟨by linarith [hϑ.1], by linarith [hϑ.2, Real.pi_pos]⟩
  have hs2 : Real.sin ϑ = 2 * Real.sin (ϑ / 2) * Real.cos (ϑ / 2) := by
    conv_lhs => rw [show ϑ = 2 * (ϑ / 2) by ring, Real.sin_two_mul]
  rw [doubleLayerIntegrand_eq_normalVec]
  by_cases hs0 : Real.sin (ϑ / 2) = 0
  · have hsin0 : Real.sin ϑ = 0 := by rw [hs2, hs0]; ring
    rw [sphere_normalVec_eq, hsin0, mul_zero, zero_smul, stressletApply_zero_right, norm_zero]
    positivity
  · have hs_pos : 0 < Real.sin (ϑ / 2) := lt_of_le_of_ne hs_nn (Ne.symm hs0)
    have hς_lo : -(a₀ / 2) ≤ ς := (abs_le.mp hς).1
    have hr_sq_lo : 2 * a₀ ^ 2 * Real.sin (ϑ / 2) ^ 2 ≤ ‖r‖ ^ 2 := by
      rw [sphere_disp_sq]
      have h1 : a₀ / 2 ≤ a₀ + ς := by linarith
      have h2 : 0 ≤ 4 * a₀ * Real.sin (ϑ / 2) ^ 2 := by positivity
      nlinarith [sq_nonneg ς, mul_le_mul_of_nonneg_left h1 h2]
    have hr_sq_pos : 0 < ‖r‖ ^ 2 := lt_of_lt_of_le (by positivity) hr_sq_lo
    have hnorm0 : ‖x₀ - γ‖ = 2 * a₀ * Real.sin (ϑ / 2) := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      have h0 := sphere_disp_sq a₀ 0 ϑ φ
      simp only [zero_smul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h0
      rw [h0]; ring
    have hlip : ‖σ_sp γ - σ_sp x₀‖ ≤ (L : ℝ) * (2 * a₀ * Real.sin (ϑ / 2)) := by
      rw [← dist_eq_norm, ← hnorm0, ← dist_eq_norm, dist_comm x₀ γ]
      exact hL.dist_le_mul γ x₀
    have hN_le : ‖axisymmetricNormalVec (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ φ‖ ≤
        2 * a₀ ^ 2 * Real.sin (ϑ / 2) := by
      rw [← axisymmetricJacobian_def, axisymmetricJacobian_sphere ha₀.le hϑ φ, hs2]
      calc a₀ ^ 2 * (2 * Real.sin (ϑ / 2) * Real.cos (ϑ / 2))
          = (2 * a₀ ^ 2 * Real.sin (ϑ / 2)) * Real.cos (ϑ / 2) := by ring
        _ ≤ 2 * a₀ ^ 2 * Real.sin (ϑ / 2) :=
            mul_le_of_le_one_right (by positivity) (Real.cos_le_one _)
    calc ‖stressletApply r (σ_sp γ - σ_sp x₀)
          (axisymmetricNormalVec (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ φ)‖
        ≤ 6 * ‖σ_sp γ - σ_sp x₀‖ *
            ‖axisymmetricNormalVec (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ φ‖ / ‖r‖ ^ 2 :=
          norm_stressletApply_le _ _ _
      _ ≤ 12 * (L : ℝ) * a₀ := by
          rw [div_le_iff₀ hr_sq_pos]
          calc 6 * ‖σ_sp γ - σ_sp x₀‖ *
                ‖axisymmetricNormalVec (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ φ‖
              ≤ 6 * (((L : ℝ) * (2 * a₀ * Real.sin (ϑ / 2))) *
                  (2 * a₀ ^ 2 * Real.sin (ϑ / 2))) := by
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul hlip hN_le (norm_nonneg _) (by positivity)) (by norm_num)
            _ = (12 * (L : ℝ) * a₀) * (2 * a₀ ^ 2 * Real.sin (ϑ / 2) ^ 2) := by ring
            _ ≤ (12 * (L : ℝ) * a₀) * ‖r‖ ^ 2 :=
                mul_le_mul_of_nonneg_left hr_sq_lo (by positivity)

private lemma norm_doubleLayerIntegrand_sphere_const_northPole_le {a₀ : ℝ} (ha₀ : 0 < a₀)
    (C : EuclideanSpace ℝ (Fin 3)) {ϑ : ℝ} (hϑ : ϑ ∈ Icc 0 Real.pi) (φ : ℝ) :
    ‖doubleLayerIntegrand (fun _ ↦ a₀) (fun _ ↦ a₀) (fun _ _ ↦ C) !₂[0, 0, a₀] ϑ φ‖ ≤ 3 * ‖C‖ := by
  let x₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, a₀]
  let γ := axisymmetricParam (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ φ
  have hs_nn : 0 ≤ Real.sin (ϑ / 2) :=
    Real.sin_nonneg_of_mem_Icc ⟨by linarith [hϑ.1], by linarith [hϑ.2, Real.pi_pos]⟩
  have hs2 : Real.sin ϑ = 2 * Real.sin (ϑ / 2) * Real.cos (ϑ / 2) := by
    conv_lhs => rw [show ϑ = 2 * (ϑ / 2) by ring, Real.sin_two_mul]
  have hc2 : 1 - Real.cos ϑ = 2 * Real.sin (ϑ / 2) ^ 2 := by
    conv_lhs => rw [show ϑ = 2 * (ϑ / 2) by ring, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (ϑ / 2)]
  rw [doubleLayerIntegrand_eq_normalVec]
  by_cases hs0 : Real.sin (ϑ / 2) = 0
  · have hsin0 : Real.sin ϑ = 0 := by rw [hs2, hs0]; ring
    rw [sphere_normalVec_eq, hsin0, mul_zero, zero_smul, stressletApply_zero_right, norm_zero]
    positivity
  · have hs_pos : 0 < Real.sin (ϑ / 2) := lt_of_le_of_ne hs_nn (Ne.symm hs0)
    have hnorm0 : ‖x₀ - γ‖ = 2 * a₀ * Real.sin (ϑ / 2) := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      have h0 := sphere_disp_sq a₀ 0 ϑ φ
      simp only [zero_smul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h0
      rw [h0]; ring
    have hgg : ⟪γ, γ⟫_ℝ = a₀ ^ 2 := by
      rw [real_inner_self_eq_norm_sq, norm_axisymmetricParam_sq, radialProfile_apply,
        axialProfile_apply]
      linear_combination a₀ ^ 2 * Real.sin_sq_add_cos_sq ϑ
    have hrN : ⟪x₀ - γ, axisymmetricNormalVec (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ φ⟫_ℝ =
        -4 * a₀ ^ 3 * Real.sin (ϑ / 2) ^ 3 * Real.cos (ϑ / 2) := by
      rw [sphere_normalVec_eq, real_inner_smul_right, inner_sub_left, hgg,
        PiLp.inner_apply, Fin.sum_univ_three]
      dsimp only [x₀, γ]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, axisymmetricParam_apply_two, RCLike.inner_apply,
        conj_trivial, mul_zero, zero_add]
      rw [show a₀ * Real.sin ϑ * (a₀ * Real.cos ϑ * a₀ - a₀ ^ 2) =
        -a₀ ^ 3 * Real.sin ϑ * (1 - Real.cos ϑ) by ring, hs2, hc2]; ring
    have hc_nn : 0 ≤ Real.cos (ϑ / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hϑ.1, Real.pi_pos], by linarith [hϑ.2]⟩
    have hrN_abs : |⟪x₀ - γ, axisymmetricNormalVec (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ φ⟫_ℝ| ≤
        4 * a₀ ^ 3 * Real.sin (ϑ / 2) ^ 3 := by
      rw [hrN, show -4 * a₀ ^ 3 * Real.sin (ϑ / 2) ^ 3 * Real.cos (ϑ / 2) =
        -((4 * a₀ ^ 3 * Real.sin (ϑ / 2) ^ 3) * Real.cos (ϑ / 2)) by ring,
        abs_neg, abs_of_nonneg (mul_nonneg (by positivity) hc_nn)]
      exact mul_le_of_le_one_right (by positivity) (Real.cos_le_one _)
    have hcs : |⟪x₀ - γ, C⟫_ℝ| ≤ (2 * a₀ * Real.sin (ϑ / 2)) * ‖C‖ := by
      rw [← hnorm0]; exact abs_real_inner_le_norm (x₀ - γ) C
    have hmul : |⟪x₀ - γ, C⟫_ℝ| *
        |⟪x₀ - γ, axisymmetricNormalVec (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ φ⟫_ℝ| ≤
        ((2 * a₀ * Real.sin (ϑ / 2)) * ‖C‖) * (4 * a₀ ^ 3 * Real.sin (ϑ / 2) ^ 3) :=
      mul_le_mul hcs hrN_abs (abs_nonneg _) (by positivity)
    rw [stressletApply_def, norm_smul, Real.norm_eq_abs,
      show -6 * ⟪x₀ - γ, C⟫_ℝ *
          ⟪x₀ - γ, axisymmetricNormalVec (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ φ⟫_ℝ / ‖x₀ - γ‖ ^ 5 =
        -(6 * (⟪x₀ - γ, C⟫_ℝ *
          ⟪x₀ - γ, axisymmetricNormalVec (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ φ⟫_ℝ) /
          (2 * a₀ * Real.sin (ϑ / 2)) ^ 5) by rw [hnorm0]; ring,
      hnorm0, abs_neg, abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 6),
      abs_of_pos (pow_pos (by positivity : 0 < 2 * a₀ * Real.sin (ϑ / 2)) 5),
      div_mul_eq_mul_div, div_le_iff₀ (pow_pos (by positivity) 5)]
    calc 6 * (|⟪x₀ - γ, C⟫_ℝ| *
            |⟪x₀ - γ, axisymmetricNormalVec (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ φ⟫_ℝ|) *
          (2 * a₀ * Real.sin (ϑ / 2))
        ≤ 6 * (((2 * a₀ * Real.sin (ϑ / 2)) * ‖C‖) *
            (4 * a₀ ^ 3 * Real.sin (ϑ / 2) ^ 3)) *
          (2 * a₀ * Real.sin (ϑ / 2)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmul (by positivity)) (by positivity)
      _ = 3 * ‖C‖ * (2 * a₀ * Real.sin (ϑ / 2)) ^ 5 := by ring

private lemma continuousOn_phi_integral_of_compact {K : Set ℝ} (hK : IsCompact K)
    {g : ℝ → ℝ → ℝ} (hg : ContinuousOn g.uncurry (K ×ˢ Icc 0 (2 * Real.pi))) :
    ContinuousOn (fun t ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), g t φ) K := by
  have huc := (hK.prod isCompact_Icc).uniformContinuousOn_of_continuous hg
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  obtain ⟨δ, hδ, hdist⟩ := huc (ε / (2 * Real.pi + 1)) (div_pos hε (by positivity))
  refine ⟨δ, hδ, fun t ht hd ↦ ?_⟩
  have hint : ∀ s ∈ K, IntervalIntegrable (g s) volume 0 (2 * Real.pi) := fun s hs ↦ by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le Real.two_pi_pos.le]
    exact hg.comp (continuousOn_const.prodMk continuousOn_id) fun φ hφ ↦ ⟨hs, hφ⟩
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (hint t ht) (hint t₀ ht₀)]
  have hbnd : ∀ φ ∈ uIoc (0 : ℝ) (2 * Real.pi),
      ‖g t φ - g t₀ φ‖ ≤ ε / (2 * Real.pi + 1) := fun φ hφ ↦ by
    rw [uIoc_of_le Real.two_pi_pos.le] at hφ
    have hφ_cc : φ ∈ Icc (0 : ℝ) (2 * Real.pi) := Ioc_subset_Icc_self hφ
    have hp : dist (t, φ) (t₀, φ) < δ := by rwa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact (hdist (t, φ) ⟨ht, hφ_cc⟩ (t₀, φ) ⟨ht₀, hφ_cc⟩ hp).le
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbnd
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.two_pi_pos] at hint_le
  refine hint_le.trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]

private lemma continuousOn_sphere_northPole_inner {a₀ : ℝ} (ha₀ : 0 < a₀)
    {σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ : ContinuousOn σ.uncurry (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi))) (i : Fin 3) :
    ContinuousOn
      (fun ϑ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi),
        doubleLayerIntegrand (fun _ ↦ a₀) (fun _ ↦ a₀) σ !₂[0, 0, a₀] ϑ φ i)
      (Ioo 0 Real.pi) := by
  refine continuousOn_of_forall_continuousAt fun ϑ₀ hϑ₀ ↦ ?_
  let δ := min (ϑ₀ / 2) ((Real.pi - ϑ₀) / 2)
  have hδ : 0 < δ := lt_min (by linarith [hϑ₀.1]) (by linarith [hϑ₀.2])
  let K := Icc (ϑ₀ - δ) (ϑ₀ + δ)
  have hK_sub : K ⊆ Ioo 0 Real.pi := fun ϑ hϑ ↦
    ⟨by linarith [hϑ.1, min_le_left (ϑ₀ / 2) ((Real.pi - ϑ₀) / 2)],
      by linarith [hϑ.2, min_le_right (ϑ₀ / 2) ((Real.pi - ϑ₀) / 2)]⟩
  have hγ_cont := continuous_sphere_param a₀
  have hN_cont : Continuous (fun p : ℝ × ℝ ↦
      axisymmetricNormalVec (fun _ ↦ a₀) (fun _ ↦ a₀) p.1 p.2) := by
    rw [funext fun p : ℝ × ℝ ↦ sphere_normalVec_eq a₀ p.1 p.2]
    exact ((continuous_const : Continuous fun _ : ℝ × ℝ ↦ a₀).mul
      (Real.continuous_sin.comp continuous_fst)).smul hγ_cont
  let x₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, a₀]
  have hr_cont : Continuous (fun p : ℝ × ℝ ↦ x₀ -
      axisymmetricParam (fun _ ↦ a₀) (fun _ ↦ a₀) p.1 p.2) :=
    (continuous_const : Continuous fun _ : ℝ × ℝ ↦ x₀).sub hγ_cont
  have hr_ne : ∀ p ∈ K ×ˢ Icc 0 (2 * Real.pi),
      ‖x₀ - axisymmetricParam (fun _ ↦ a₀) (fun _ ↦ a₀) p.1 p.2‖ ^ 5 ≠ 0 := fun p hp ↦ by
    have hϑ_ioo := hK_sub hp.1
    have hs : 0 < Real.sin (p.1 / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hϑ_ioo.1]) (by linarith [hϑ_ioo.2, Real.pi_pos])
    have hsq : ‖x₀ - axisymmetricParam (fun _ ↦ a₀) (fun _ ↦ a₀) p.1 p.2‖ ^ 2 =
        4 * a₀ ^ 2 * Real.sin (p.1 / 2) ^ 2 := by
      have h0 := sphere_disp_sq a₀ 0 p.1 p.2
      simp only [zero_smul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h0
      rw [h0]; ring
    exact pow_ne_zero 5 (fun hn ↦ by rw [hn] at hsq; nlinarith [pow_pos ha₀ 2, pow_pos hs 2])
  have hσK : ContinuousOn σ.uncurry (K ×ˢ Icc 0 (2 * Real.pi)) :=
    hσ.mono (prod_mono (hK_sub.trans Ioo_subset_Icc_self) Subset.rfl)
  let S : Set (ℝ × ℝ) := K ×ˢ Icc 0 (2 * Real.pi)
  have hgK : ContinuousOn (fun ϑ φ ↦
      doubleLayerIntegrand (fun _ ↦ a₀) (fun _ ↦ a₀) σ x₀ ϑ φ i).uncurry S := by
    refine (((((continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ ↦ (-6 : ℝ)) S).mul
      (hr_cont.continuousOn.inner hσK)).mul
      (hr_cont.continuousOn.inner hN_cont.continuousOn)).div
        ((hr_cont.norm.pow 5).continuousOn) hr_ne).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp hr_cont).continuousOn).congr
      fun p _ ↦ ?_
    dsimp only [Function.uncurry]
    rw [doubleLayerIntegrand_eq_normalVec, stressletApply_def, PiLp.smul_apply, smul_eq_mul]
    simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply, Function.comp_apply]
  exact (continuousOn_phi_integral_of_compact isCompact_Icc hgK).continuousAt
    (Icc_mem_nhds (by linarith) (by linarith))

private lemma intervalIntegrable_of_continuousOn_Ioo_bounded {g : ℝ → ℝ} {M : ℝ}
    (hg : ContinuousOn g (Ioo 0 Real.pi)) (hbnd : ∀ ϑ ∈ Ioo 0 Real.pi, ‖g ϑ‖ ≤ M) :
    IntervalIntegrable g volume 0 Real.pi := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le]
  exact Integrable.mono'
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).mp intervalIntegrable_const)
    (hg.aestronglyMeasurable measurableSet_Ioo)
    (ae_restrict_of_forall_mem measurableSet_Ioo hbnd)

/-- **Continuity of the Density-Subtracted Sphere Double Layer Potential Across the Boundary**:
for any sphere radius $a_0 > 0$ and spatially Lipschitz vector field `LipschitzWith L σ_sp`, the
density-subtracted potential $\varsigma \mapsto \boldsymbol{\mathcal{D}}[\boldsymbol{\sigma} -
\boldsymbol{\sigma}(\boldsymbol{x}_0); S^2(a_0)](\boldsymbol{x}_0 + \varsigma
\widehat{\boldsymbol{n}})$ is continuous at $\varsigma = 0$. -/
theorem continuousAt_doubleLayerPotential_sphere_sub_const {a₀ : ℝ} (ha₀ : 0 < a₀) {L : NNReal}
    {σ_sp : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hL : LipschitzWith L σ_sp) :
    ContinuousAt (fun ς : ℝ ↦ doubleLayerPotential (fun _ ↦ a₀) (fun _ ↦ a₀)
      (fun ϑ φ ↦ σ_sp (axisymmetricParam (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ φ) - σ_sp !₂[0, 0, a₀])
      ((!₂[0, 0, a₀] : EuclideanSpace ℝ (Fin 3)) + ς • !₂[0, 0, 1])) 0 := by
  let x₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, a₀]
  let nHat : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
  let σSub : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun ϑ φ ↦ σ_sp (axisymmetricParam (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ φ) - σ_sp x₀
  have hγ_cont := continuous_sphere_param a₀
  have hσSub_cont : ContinuousOn σSub.uncurry (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi)) :=
    ((hL.continuous.comp hγ_cont).sub
      (continuous_const : Continuous fun _ : ℝ × ℝ ↦ σ_sp x₀)).continuousOn
  have hcoord : ∀ i : Fin 3, ContinuousAt
      (fun ς : ℝ ↦ ∫ ϑ in (0 : ℝ)..Real.pi,
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          doubleLayerIntegrand (fun _ ↦ a₀) (fun _ ↦ a₀) σSub (x₀ + ς • nHat) ϑ φ i) 0 := by
    intro i
    let F : ℝ → ℝ → ℝ := fun ς ϑ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi),
      doubleLayerIntegrand (fun _ ↦ a₀) (fun _ ↦ a₀) σSub (x₀ + ς • nHat) ϑ φ i
    let B : ℝ := 12 * (L : ℝ) * a₀ * (2 * Real.pi)
    have hU : Ioo (-(a₀ / 2)) (a₀ / 2) ∈ 𝓝 (0 : ℝ) :=
      Ioo_mem_nhds (by linarith) (by linarith)
    refine intervalIntegral.continuousAt_of_dominated_interval (F := F) (bound := fun _ ↦ B)
      ?hmeas ?hbnd intervalIntegrable_const ?hlim
    case hmeas =>
      filter_upwards [hU] with ς hς
      rw [uIoc_of_le Real.pi_pos.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      by_cases hς0 : ς = 0
      · subst hς0
        simpa [F, x₀, nHat] using continuousOn_sphere_northPole_inner ha₀ hσSub_cont i
      · have hoff : x₀ + ς • nHat ∉ axisymmetricSurfaceSet (fun _ ↦ a₀) (fun _ ↦ a₀) := by
          rw [axisymmetricSurfaceSet_sphere ha₀, Metric.mem_sphere, dist_zero_right]
          intro hnorm
          have hsq : ‖x₀ + ς • nHat‖ ^ 2 = (a₀ + ς) ^ 2 := by
            rw [norm_sq_vec3]; simp [x₀, nHat]
          rw [hnorm] at hsq
          have hpos : 0 < a₀ + ς := by linarith [hς.1]
          have heq := (sq_eq_sq₀ ha₀.le hpos.le).mp hsq
          exact hς0 (by linarith)
        have hF_az : ∀ ϑ : ℝ, F ς ϑ =
            azimuthalCloseIntegral (fun _ ↦ a₀) (fun _ ↦ a₀) σSub (x₀ + ς • nHat) ϑ i := fun ϑ ↦ by
          dsimp [F]; rw [azimuthalCloseIntegral_def]
          exact intervalIntegral.integral_congr fun φ _ ↦
            doubleLayerIntegrand_apply_eq_closeEvalNumerator _ _ _ _ _ _ _
        exact ((continuousOn_azimuthalCloseIntegral contDiff_const contDiff_const hσSub_cont
          hoff i).mono Ioo_subset_Icc_self).congr fun ϑ _ ↦ hF_az ϑ
    case hbnd =>
      filter_upwards [hU] with ς hς
      refine Filter.Eventually.of_forall fun ϑ hϑ ↦ ?_
      rw [uIoc_of_le Real.pi_pos.le] at hϑ
      have hς_abs : |ς| ≤ a₀ / 2 := abs_le.mpr ⟨hς.1.le, hς.2.le⟩
      have hφ_le : ∀ φ ∈ uIoc (0 : ℝ) (2 * Real.pi),
          ‖doubleLayerIntegrand (fun _ ↦ a₀) (fun _ ↦ a₀) σSub (x₀ + ς • nHat) ϑ φ i‖ ≤
            12 * (L : ℝ) * a₀ := fun φ _ ↦
        (PiLp.norm_apply_le _ i).trans
          (norm_doubleLayerIntegrand_sphere_sub_le ha₀ hL hς_abs (Ioc_subset_Icc_self hϑ) φ)
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hφ_le
      rwa [sub_zero, abs_of_pos Real.two_pi_pos] at hint_le
    case hlim =>
      have hnot_pi : ∀ᵐ ϑ ∂volume, ϑ ≠ Real.pi := by
        rw [ae_iff]; simp
      filter_upwards [hnot_pi] with ϑ hϑ_ne hϑ_ioc
      rw [uIoc_of_le Real.pi_pos.le] at hϑ_ioc
      have hϑ : ϑ ∈ Ioo 0 Real.pi := ⟨hϑ_ioc.1, lt_of_le_of_ne hϑ_ioc.2 hϑ_ne⟩
      let K := Icc (-(a₀ / 2)) (a₀ / 2)
      let S : Set (ℝ × ℝ) := K ×ˢ Icc 0 (2 * Real.pi)
      have hs : 0 < Real.sin (ϑ / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hϑ.1]) (by linarith [hϑ.2, Real.pi_pos])
      have hγφ : Continuous (fun p : ℝ × ℝ ↦
          axisymmetricParam (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ p.2) :=
        (continuous_sphere_param_phi a₀ ϑ).comp continuous_snd
      have hNφ : Continuous (fun p : ℝ × ℝ ↦
          axisymmetricNormalVec (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ p.2) := by
        rw [funext fun p : ℝ × ℝ ↦ sphere_normalVec_eq a₀ ϑ p.2]
        exact (continuous_const : Continuous fun _ : ℝ × ℝ ↦ a₀ * Real.sin ϑ).smul hγφ
      have hr_c : Continuous (fun p : ℝ × ℝ ↦ (x₀ + p.1 • nHat) -
          axisymmetricParam (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ p.2) :=
        ((continuous_const : Continuous fun _ : ℝ × ℝ ↦ x₀).add
          (continuous_fst.smul (continuous_const : Continuous fun _ : ℝ × ℝ ↦ nHat))).sub hγφ
      have hr_ne : ∀ p ∈ S,
          ‖(x₀ + p.1 • nHat) - axisymmetricParam (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ p.2‖ ^ 5 ≠ 0 :=
        fun p hp ↦ by
          have hsq := sphere_disp_sq a₀ p.1 ϑ p.2
          have ha_pos : a₀ / 2 ≤ a₀ + p.1 := by linarith [hp.1.1]
          have hlo : 2 * a₀ ^ 2 * Real.sin (ϑ / 2) ^ 2 ≤
              4 * a₀ * (a₀ + p.1) * Real.sin (ϑ / 2) ^ 2 + p.1 ^ 2 := by
            have h2 : 0 ≤ 4 * a₀ * Real.sin (ϑ / 2) ^ 2 := by positivity
            nlinarith [sq_nonneg p.1, mul_le_mul_of_nonneg_left ha_pos h2]
          exact pow_ne_zero 5 (fun hn ↦ by
            rw [hn] at hsq; nlinarith [pow_pos ha₀ 2, pow_pos hs 2])
      have hσ_c : Continuous (fun p : ℝ × ℝ ↦ σSub ϑ p.2) :=
        (hL.continuous.comp hγφ).sub (continuous_const : Continuous fun _ : ℝ × ℝ ↦ σ_sp x₀)
      have hgK : ContinuousOn (fun ς φ ↦
          doubleLayerIntegrand (fun _ ↦ a₀) (fun _ ↦ a₀) σSub (x₀ + ς • nHat) ϑ φ i).uncurry S := by
        refine (((((continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ ↦ (-6 : ℝ)) S).mul
          (hr_c.continuousOn.inner hσ_c.continuousOn)).mul
          (hr_c.continuousOn.inner hNφ.continuousOn)).div
            ((hr_c.norm.pow 5).continuousOn) hr_ne).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp hr_c).continuousOn).congr
          fun p _ ↦ ?_
        dsimp only [Function.uncurry]
        rw [doubleLayerIntegrand_eq_normalVec, stressletApply_def, PiLp.smul_apply, smul_eq_mul]
        simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply, Function.comp_apply]
      exact (continuousOn_phi_integral_of_compact isCompact_Icc hgK).continuousAt
        (Icc_mem_nhds (by linarith) (by linarith))
  have hpi : ContinuousAt
      (fun (ς : ℝ) (i : Fin 3) ↦ ∫ ϑ in (0 : ℝ)..Real.pi,
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          doubleLayerIntegrand (fun _ ↦ a₀) (fun _ ↦ a₀) σSub (x₀ + ς • nHat) ϑ φ i) 0 :=
    continuousAt_pi.mpr hcoord
  exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.continuousAt.comp hpi)

private lemma doubleLayerPotential_sphere_lipschitz_northPole_add_const {a₀ : ℝ} (ha₀ : 0 < a₀)
    {L : NNReal} {σ_sp : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hL : LipschitzWith L σ_sp) :
    let x₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, a₀]
    let σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun ϑ φ ↦ σ_sp (axisymmetricParam (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ φ)
    let σSub : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun ϑ φ ↦ σ ϑ φ - σ_sp x₀
    doubleLayerPotential (fun _ ↦ a₀) (fun _ ↦ a₀) σ x₀ =
      doubleLayerPotential (fun _ ↦ a₀) (fun _ ↦ a₀) σSub x₀ + (4 * Real.pi) • σ_sp x₀ := by
  intro x₀ σ σSub
  rw [← doubleLayerPotential_sphere_const_northPole ha₀ (σ_sp x₀)]
  have hγ_cont := continuous_sphere_param a₀
  have hσSub_cont : ContinuousOn σSub.uncurry (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi)) :=
    ((hL.continuous.comp hγ_cont).sub
      (continuous_const : Continuous fun _ : ℝ × ℝ ↦ σ_sp x₀)).continuousOn
  let σConst : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun _ _ ↦ σ_sp x₀
  have hσConst_cont : ContinuousOn σConst.uncurry (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi)) :=
    continuousOn_const
  ext i
  simp only [doubleLayerPotential_apply, PiLp.add_apply]
  have hinner_add : ∀ ϑ ∈ Ioo 0 Real.pi,
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        doubleLayerIntegrand (fun _ ↦ a₀) (fun _ ↦ a₀) σ x₀ ϑ φ i) =
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        doubleLayerIntegrand (fun _ ↦ a₀) (fun _ ↦ a₀) σSub x₀ ϑ φ i) +
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        doubleLayerIntegrand (fun _ ↦ a₀) (fun _ ↦ a₀) σConst x₀ ϑ φ i := by
    intro ϑ hϑ
    have hγϑ := continuous_sphere_param_phi a₀ ϑ
    have hN : Continuous (fun φ : ℝ ↦
        axisymmetricNormalVec (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ φ) := by
      rw [funext fun φ : ℝ ↦ sphere_normalVec_eq a₀ ϑ φ]
      exact (continuous_const : Continuous fun _ : ℝ ↦ a₀ * Real.sin ϑ).smul hγϑ
    have hs : 0 < Real.sin (ϑ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hϑ.1]) (by linarith [hϑ.2, Real.pi_pos])
    have hr_ne : ∀ φ : ℝ,
        ‖x₀ - axisymmetricParam (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ φ‖ ^ 5 ≠ 0 := fun φ ↦ by
      have h0 := sphere_disp_sq a₀ 0 ϑ φ
      simp only [zero_smul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h0
      exact pow_ne_zero 5 (fun hn ↦ by rw [hn] at h0; nlinarith [pow_pos ha₀ 2, pow_pos hs 2])
    have hr_c : Continuous (fun φ : ℝ ↦
        x₀ - axisymmetricParam (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ φ) :=
      (continuous_const : Continuous fun _ : ℝ ↦ x₀).sub hγϑ
    have hint_mk : ∀ {τ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)},
        Continuous (τ ϑ) → IntervalIntegrable
          (fun φ ↦ doubleLayerIntegrand (fun _ ↦ a₀) (fun _ ↦ a₀) τ x₀ ϑ φ i)
          volume 0 (2 * Real.pi) := fun {τ} hτ ↦ by
      have hcont_f :=
        ((((continuous_const : Continuous fun _ : ℝ ↦ (-6 : ℝ)).mul (hr_c.inner hτ)).mul
          (hr_c.inner hN)).div (hr_c.norm.pow 5) hr_ne).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp hr_c)
      refine (hcont_f.congr fun φ ↦ ?_).intervalIntegrable _ _
      simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply, Function.comp_apply,
        doubleLayerIntegrand_eq_normalVec, stressletApply_def, PiLp.smul_apply, smul_eq_mul]
    have hsum_fn : ∀ φ : ℝ, doubleLayerIntegrand (fun _ ↦ a₀) (fun _ ↦ a₀) σ x₀ ϑ φ i =
        doubleLayerIntegrand (fun _ ↦ a₀) (fun _ ↦ a₀) σSub x₀ ϑ φ i +
          doubleLayerIntegrand (fun _ ↦ a₀) (fun _ ↦ a₀) σConst x₀ ϑ φ i := fun φ ↦ by
      have hσ_eq : σ = fun u v ↦ σSub u v + σ_sp x₀ := by ext u v k; simp [σ, σSub]
      rw [hσ_eq, doubleLayerIntegrand_add]; rfl
    simp_rw [hsum_fn]
    exact intervalIntegral.integral_add
      (hint_mk ((hL.continuous.comp hγϑ).sub
        (continuous_const : Continuous fun _ : ℝ ↦ σ_sp x₀)))
      (hint_mk (continuous_const : Continuous fun _ : ℝ ↦ σ_sp x₀))
  have hint_sub : IntervalIntegrable
      (fun ϑ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi),
        doubleLayerIntegrand (fun _ ↦ a₀) (fun _ ↦ a₀) σSub x₀ ϑ φ i) volume 0 Real.pi := by
    refine intervalIntegrable_of_continuousOn_Ioo_bounded (M := 12 * (L : ℝ) * a₀ * (2 * Real.pi))
      (continuousOn_sphere_northPole_inner ha₀ hσSub_cont i) fun ϑ hϑ ↦ ?_
    have h0 : |(0 : ℝ)| ≤ a₀ / 2 := by rw [abs_zero]; positivity
    have hφ_le : ∀ φ ∈ uIoc (0 : ℝ) (2 * Real.pi),
        ‖doubleLayerIntegrand (fun _ ↦ a₀) (fun _ ↦ a₀) σSub x₀ ϑ φ i‖ ≤
          12 * (L : ℝ) * a₀ := fun φ _ ↦
      (PiLp.norm_apply_le _ i).trans
        (by simpa [x₀, σSub] using
          norm_doubleLayerIntegrand_sphere_sub_le ha₀ hL h0 (Ioo_subset_Icc_self hϑ) φ)
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hφ_le
    rwa [sub_zero, abs_of_pos Real.two_pi_pos] at hle
  have hint_const : IntervalIntegrable
      (fun ϑ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi),
        doubleLayerIntegrand (fun _ ↦ a₀) (fun _ ↦ a₀) σConst x₀ ϑ φ i)
      volume 0 Real.pi := by
    refine intervalIntegrable_of_continuousOn_Ioo_bounded (M := 3 * ‖σ_sp x₀‖ * (2 * Real.pi))
      (continuousOn_sphere_northPole_inner ha₀ hσConst_cont i) fun ϑ hϑ ↦ ?_
    have hφ_le : ∀ φ ∈ uIoc (0 : ℝ) (2 * Real.pi),
        ‖doubleLayerIntegrand (fun _ ↦ a₀) (fun _ ↦ a₀) σConst x₀ ϑ φ i‖ ≤
          3 * ‖σ_sp x₀‖ := fun φ _ ↦
      (PiLp.norm_apply_le _ i).trans
        (norm_doubleLayerIntegrand_sphere_const_northPole_le ha₀ (σ_sp x₀)
          (Ioo_subset_Icc_self hϑ) φ)
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hφ_le
    rwa [sub_zero, abs_of_pos Real.two_pi_pos] at hle
  rw [← intervalIntegral.integral_add hint_sub hint_const,
    intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_of_le Real.pi_pos.le,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact setIntegral_congr_fun measurableSet_Ioo fun ϑ hϑ ↦ hinner_add ϑ hϑ

/-- **Analytical Exterior Normal Jump Limit on $S^2(a_0)$ for Lipschitz Densities**: for any
$a_0 > 0$ and `LipschitzWith L σ_sp`,
$\lim_{\varsigma \to 0^+} \boldsymbol{\mathcal{D}}[\boldsymbol{\sigma}; S^2(a_0)]
(\boldsymbol{x}_0 + \varsigma \widehat{\boldsymbol{n}}) =
\boldsymbol{\mathcal{D}}[\boldsymbol{\sigma}; S^2(a_0)](\boldsymbol{x}_0) -
4\pi \boldsymbol{\sigma}(\boldsymbol{x}_0)$. -/
theorem tendsto_doubleLayerPotential_sphere_lipschitz_exterior {a₀ : ℝ} (ha₀ : 0 < a₀) {L : NNReal}
    {σ_sp : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hL : LipschitzWith L σ_sp) :
    let x₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, a₀]
    let nHat : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
    let σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun ϑ φ ↦ σ_sp (axisymmetricParam (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ φ)
    Tendsto (fun ς : ℝ ↦ doubleLayerPotential (fun _ ↦ a₀) (fun _ ↦ a₀) σ (x₀ + ς • nHat))
      (𝓝[>] 0)
      (𝓝 (doubleLayerPotential (fun _ ↦ a₀) (fun _ ↦ a₀) σ x₀ - (4 * Real.pi) • σ_sp x₀)) := by
  intro x₀ nHat σ
  let σSub : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun ϑ φ ↦ σ ϑ φ - σ_sp x₀
  have hσ_cont : ContinuousOn σ.uncurry (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi)) :=
    (hL.continuous.comp (continuous_sphere_param a₀)).continuousOn
  have hlim_sub : Tendsto
      (fun ς : ℝ ↦ doubleLayerPotential (fun _ ↦ a₀) (fun _ ↦ a₀) σSub (x₀ + ς • nHat))
      (𝓝[>] 0) (𝓝 (doubleLayerPotential (fun _ ↦ a₀) (fun _ ↦ a₀) σSub x₀)) := by
    simpa [x₀, nHat, σSub] using
      (continuousAt_doubleLayerPotential_sphere_sub_const ha₀ hL).tendsto.mono_left
        nhdsWithin_le_nhds
  have hval : doubleLayerPotential (fun _ ↦ a₀) (fun _ ↦ a₀) σ x₀ - (4 * Real.pi) • σ_sp x₀ =
      doubleLayerPotential (fun _ ↦ a₀) (fun _ ↦ a₀) σSub x₀ := by
    rw [doubleLayerPotential_sphere_lipschitz_northPole_add_const ha₀ hL, add_sub_cancel_right]
  rw [hval]
  refine hlim_sub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ς (hς : 0 < ς)
  have hext : x₀ + ς • nHat ∉ axisymmetricSolidSet (fun _ ↦ a₀) (fun _ ↦ a₀) := by
    rw [axisymmetricSolidSet_sphere ha₀, Metric.mem_closedBall, dist_zero_right, not_le]
    have hsq : ‖x₀ + ς • nHat‖ ^ 2 = (a₀ + ς) ^ 2 := by rw [norm_sq_vec3]; simp [x₀, nHat]
    linarith [(sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq]
  exact (doubleLayerPotential_sub_const_exterior contDiff_const contDiff_const hσ_cont
    (σ_sp x₀) hext).symm

/-- **Analytical Interior Normal Jump Limit on $S^2(a_0)$ for Lipschitz Densities**: for any
$a_0 > 0$ and `LipschitzWith L σ_sp`,
$\lim_{\varsigma \to 0^+} \boldsymbol{\mathcal{D}}[\boldsymbol{\sigma}; S^2(a_0)]
(\boldsymbol{x}_0 - \varsigma \widehat{\boldsymbol{n}}) =
\boldsymbol{\mathcal{D}}[\boldsymbol{\sigma}; S^2(a_0)](\boldsymbol{x}_0) +
4\pi \boldsymbol{\sigma}(\boldsymbol{x}_0)$. -/
theorem tendsto_doubleLayerPotential_sphere_lipschitz_interior {a₀ : ℝ} (ha₀ : 0 < a₀) {L : NNReal}
    {σ_sp : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hL : LipschitzWith L σ_sp) :
    let x₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, a₀]
    let nHat : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
    let σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun ϑ φ ↦ σ_sp (axisymmetricParam (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ φ)
    Tendsto (fun ς : ℝ ↦ doubleLayerPotential (fun _ ↦ a₀) (fun _ ↦ a₀) σ (x₀ - ς • nHat))
      (𝓝[>] 0)
      (𝓝 (doubleLayerPotential (fun _ ↦ a₀) (fun _ ↦ a₀) σ x₀ + (4 * Real.pi) • σ_sp x₀)) := by
  intro x₀ nHat σ
  let σSub : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun ϑ φ ↦ σ ϑ φ - σ_sp x₀
  let σConst : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun _ _ ↦ σ_sp x₀
  have hσ_cont : ContinuousOn σ.uncurry (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi)) :=
    (hL.continuous.comp (continuous_sphere_param a₀)).continuousOn
  have hσSub_cont : ContinuousOn σSub.uncurry (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi)) :=
    hσ_cont.sub (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ ↦ σ_sp x₀) _)
  have hσConst_cont : ContinuousOn σConst.uncurry (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi)) :=
    continuousOn_const
  have hneg : Tendsto (fun ς : ℝ ↦ -ς) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hlim_sub : Tendsto
      (fun ς : ℝ ↦ doubleLayerPotential (fun _ ↦ a₀) (fun _ ↦ a₀) σSub (x₀ - ς • nHat))
      (𝓝[>] 0) (𝓝 (doubleLayerPotential (fun _ ↦ a₀) (fun _ ↦ a₀) σSub x₀)) := by
    have hc := ((continuousAt_doubleLayerPotential_sphere_sub_const ha₀ hL).tendsto.comp hneg)
    refine (by simpa [x₀, nHat, σSub] using hc : Tendsto _ _ _).congr fun ς ↦ ?_
    dsimp only [Function.comp_apply]
    rw [neg_smul, ← sub_eq_add_neg]
  have hlim_add := hlim_sub.add (tendsto_const_nhds (x := (8 * Real.pi) • σ_sp x₀))
  have hval : doubleLayerPotential (fun _ ↦ a₀) (fun _ ↦ a₀) σSub x₀ + (8 * Real.pi) • σ_sp x₀ =
      doubleLayerPotential (fun _ ↦ a₀) (fun _ ↦ a₀) σ x₀ + (4 * Real.pi) • σ_sp x₀ := by
    rw [doubleLayerPotential_sphere_lipschitz_northPole_add_const ha₀ hL]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hval] at hlim_add
  refine hlim_add.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ha₀] with ς hς
  have hoff : x₀ - ς • nHat ∉ axisymmetricSurfaceSet (fun _ ↦ a₀) (fun _ ↦ a₀) := by
    rw [axisymmetricSurfaceSet_sphere ha₀, Metric.mem_sphere, dist_zero_right]
    intro hnorm
    have hsq : ‖x₀ - ς • nHat‖ ^ 2 = (a₀ - ς) ^ 2 := by rw [norm_sq_vec3]; simp [x₀, nHat]
    rw [hnorm] at hsq
    have heq := (sq_eq_sq₀ ha₀.le (by linarith [hς.2])).mp hsq
    linarith [hς.1]
  have hpt : x₀ - ς • nHat = !₂[0, 0, a₀ - ς] := vec3_ext (by simp [x₀, nHat])
    (by simp [x₀, nHat]) (by simp [x₀, nHat])
  have hsum : doubleLayerPotential (fun _ ↦ a₀) (fun _ ↦ a₀) σ (x₀ - ς • nHat) =
      doubleLayerPotential (fun _ ↦ a₀) (fun _ ↦ a₀) σSub (x₀ - ς • nHat) +
        doubleLayerPotential (fun _ ↦ a₀) (fun _ ↦ a₀) σConst (x₀ - ς • nHat) := by
    have hσ_eq : σ = fun ϑ φ ↦ σSub ϑ φ + σConst ϑ φ := by ext ϑ φ k; simp [σ, σSub, σConst]
    conv_lhs => rw [hσ_eq]
    exact doubleLayerPotential_add contDiff_const contDiff_const hσSub_cont hσConst_cont hoff
  rw [hsum, hpt, doubleLayerPotential_sphere_const_axial_interior ha₀ (σ_sp x₀)
    ⟨by linarith [hς.2, ha₀], by linarith [hς.1]⟩, ← hpt]

/-- **Analytical Two-Sided QBX Recovery on $S^2(a_0)$ for Lipschitz Densities**: the average of
the exterior and interior normal rays converges to the on-surface double layer potential
$\boldsymbol{\mathcal{D}}[\boldsymbol{\sigma}; S^2(a_0)](\boldsymbol{x}_0)$ as $\varsigma \to 0^+$.
-/
theorem tendsto_two_sided_qbx_sphere_lipschitz {a₀ : ℝ} (ha₀ : 0 < a₀) {L : NNReal}
    {σ_sp : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hL : LipschitzWith L σ_sp) :
    let x₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, a₀]
    let nHat : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
    let σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun ϑ φ ↦ σ_sp (axisymmetricParam (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ φ)
    Tendsto (fun ς : ℝ ↦ (1 / 2 : ℝ) •
        (doubleLayerPotential (fun _ ↦ a₀) (fun _ ↦ a₀) σ (x₀ + ς • nHat) +
          doubleLayerPotential (fun _ ↦ a₀) (fun _ ↦ a₀) σ (x₀ - ς • nHat)))
      (𝓝[>] 0) (𝓝 (doubleLayerPotential (fun _ ↦ a₀) (fun _ ↦ a₀) σ x₀)) :=
  (tendsto_two_sided_qbx_avg (tendsto_doubleLayerPotential_sphere_lipschitz_exterior ha₀ hL)
    (tendsto_doubleLayerPotential_sphere_lipschitz_interior ha₀ hL)).1

/-- **Unconditional Fredholm Second-Kind BIE Equivalence on $S^2(a_0)$ for Lipschitz Densities**:
discharges the double-layer jump limit unconditionally from `LipschitzWith L σ_sp`. -/
theorem tendsto_completedVelocity_sphere_lipschitz_eq_rigidBodyVel_iff {Nsrc : ℕ}
    {a₀ : ℝ} (ha₀ : 0 < a₀) {L : NNReal}
    {σ_sp : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hL : LipschitzWith L σ_sp)
    {uBg : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {ySrc : Fin 1 → Fin Nsrc → EuclideanSpace ℝ (Fin 3)}
    (force torque : Fin 1 → EuclideanSpace ℝ (Fin 3))
    (uq ωq : EuclideanSpace ℝ (Fin 3))
    (huBg : ContinuousAt uBg !₂[0, 0, a₀]) (hySrc : ∀ s, ySrc 0 s ≠ !₂[0, 0, a₀]) :
    let x₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, a₀]
    let nHat : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
    let σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun ϑ φ ↦ σ_sp (axisymmetricParam (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ φ)
    Tendsto (fun ς : ℝ ↦ completedVelocity uBg (fun _ _ ↦ a₀) (fun _ _ ↦ a₀) (fun _ ↦ 0)
        (fun _ ↦ LinearIsometryEquiv.refl ℝ _) (fun _ ↦ σ) ySrc force torque (x₀ + ς • nHat))
      (𝓝[>] 0) (𝓝 (rigidBodyVel uq ωq 0 x₀)) ↔
      rigidBodyVel uq ωq 0 x₀ = uBg x₀ + doubleLayerPotential (fun _ ↦ a₀) (fun _ ↦ a₀) σ x₀ -
        (4 * Real.pi) • σ_sp x₀ + completionFlow ySrc force torque x₀ := by
  intro x₀ nHat σ
  have hmdl : ∀ y : EuclideanSpace ℝ (Fin 3),
      multiParticleDoubleLayer (fun _ : Fin 1 ↦ fun _ ↦ a₀) (fun _ : Fin 1 ↦ fun _ ↦ a₀)
        (fun _ ↦ 0) (fun _ ↦ LinearIsometryEquiv.refl ℝ _) (fun _ ↦ σ) y =
      doubleLayerPotential (fun _ ↦ a₀) (fun _ ↦ a₀) σ y := fun y ↦ by
    rw [multiParticleDoubleLayer_def, Fin.sum_univ_one, particleDoubleLayerPotential_origin_refl]
  have hjump : Tendsto (fun ς : ℝ ↦
      multiParticleDoubleLayer (fun _ : Fin 1 ↦ fun _ ↦ a₀) (fun _ : Fin 1 ↦ fun _ ↦ a₀)
        (fun _ ↦ 0) (fun _ ↦ LinearIsometryEquiv.refl ℝ _) (fun _ ↦ σ) (x₀ + ς • nHat))
      (𝓝[>] 0)
      (𝓝 (multiParticleDoubleLayer (fun _ : Fin 1 ↦ fun _ ↦ a₀) (fun _ : Fin 1 ↦ fun _ ↦ a₀)
        (fun _ ↦ 0) (fun _ ↦ LinearIsometryEquiv.refl ℝ _) (fun _ ↦ σ) x₀ -
          (4 * Real.pi) • σ_sp x₀)) := by
    simp_rw [hmdl]; exact tendsto_doubleLayerPotential_sphere_lipschitz_exterior ha₀ hL
  have hiff := tendsto_completedVelocity_exterior_eq_rigidBodyVel_iff force torque uq ωq 0 huBg
    (fun q s ↦ by fin_cases q; exact hySrc s) hjump
  rwa [hmdl x₀] at hiff

/-! ### Upsampled Tensor-Product Surface Quadrature and Meridian QBX Symmetry -/

/-- Polar $n$-point Gauss–Legendre node $\theta_s \in (0, \pi)$ mapped from
`Quadrature.gaussLegendreUnitNodes`. -/
def polarGaussLegendreNode (n : ℕ) (s : Fin n) : ℝ :=
  Real.pi * Quadrature.gaussLegendreUnitNodes (n - 1) ⟨s.1, by omega⟩

theorem polarGaussLegendreNode_def (n : ℕ) (s : Fin n) :
    polarGaussLegendreNode n s =
      Real.pi * Quadrature.gaussLegendreUnitNodes (n - 1) ⟨s.1, by omega⟩ := rfl

/-- Every polar Gauss–Legendre node lies strictly inside $(0, \pi)$. -/
theorem polarGaussLegendreNode_mem_Ioo (n : ℕ) (s : Fin n) :
    polarGaussLegendreNode n s ∈ Ioo 0 Real.pi := by
  rw [polarGaussLegendreNode_def]
  have hu := Quadrature.gaussLegendreUnitNodes_mem_Ioo (n - 1) ⟨s.1, by omega⟩
  exact ⟨mul_pos Real.pi_pos hu.1, by nlinarith [Real.pi_pos, hu.2]⟩

/-- Every polar Gauss–Legendre node lies in $[0, \pi]$. -/
theorem polarGaussLegendreNode_mem_Icc (n : ℕ) (s : Fin n) :
    polarGaussLegendreNode n s ∈ Icc 0 Real.pi :=
  Ioo_subset_Icc_self (polarGaussLegendreNode_mem_Ioo n s)

/-- Polar $n$-point Gauss–Legendre weight $w_s^\theta > 0$ on $[0, \pi]$ scaled from
`Quadrature.gaussLegendreUnitRule`. -/
def polarGaussLegendreWeight (n : ℕ) (s : Fin n) : ℝ :=
  Real.pi * (Quadrature.gaussLegendreUnitRule (n - 1)).weights ⟨s.1, by omega⟩

theorem polarGaussLegendreWeight_def (n : ℕ) (s : Fin n) :
    polarGaussLegendreWeight n s =
      Real.pi * (Quadrature.gaussLegendreUnitRule (n - 1)).weights ⟨s.1, by omega⟩ := rfl

/-- Strict positivity of every polar Gauss–Legendre weight on $[0, \pi]$. -/
theorem polarGaussLegendreWeight_pos (n : ℕ) (s : Fin n) : 0 < polarGaussLegendreWeight n s :=
  mul_pos Real.pi_pos (Quadrature.isPositive_gaussLegendreUnitRule (n - 1) ⟨s.1, by omega⟩)

/-- For $n \ge 1$, the polar Gauss–Legendre weights on $[0, \pi]$ sum to $\pi$. -/
theorem sum_polarGaussLegendreWeight {n : ℕ} (hn : 1 ≤ n) :
    ∑ s : Fin n, polarGaussLegendreWeight n s = Real.pi := by
  let e : Fin n ≃ Fin (n - 1 + 1) := finCongr (by omega)
  have hsum : ∑ s : Fin n, (Quadrature.gaussLegendreUnitRule (n - 1)).weights ⟨s.1, by omega⟩ =
      ∑ j : Fin (n - 1 + 1), (Quadrature.gaussLegendreUnitRule (n - 1)).weights j :=
    Fintype.sum_equiv e _ _ fun _ ↦ rfl
  simp_rw [polarGaussLegendreWeight_def, ← Finset.mul_sum, hsum,
    (Quadrature.isExactOfDegree_gaussLegendreUnitRule (n - 1)).sum_weights, mul_one]

/-- Bridge between `polarGaussLegendreNode (m + 1)` and `gaussLegendreIccNode m`. -/
theorem polarGaussLegendreNode_succ_eq (m : ℕ) (s : Fin (m + 1)) :
    polarGaussLegendreNode (m + 1) s = (Real.pi / 2) * (gaussLegendreIccNode m s + 1) := by
  rw [polarGaussLegendreNode_def, gaussLegendreIccNode_def]; dsimp; ring

/-- Bridge between `polarGaussLegendreWeight (m + 1)` and `gaussLegendreIccWeight m`. -/
theorem polarGaussLegendreWeight_succ_eq (m : ℕ) (s : Fin (m + 1)) :
    polarGaussLegendreWeight (m + 1) s = (Real.pi / 2) * gaussLegendreIccWeight m s := by
  rw [polarGaussLegendreWeight_def, gaussLegendreIccWeight_def]; dsimp; ring

/-- Upsampled tensor-product surface quadrature approximation
$\boldsymbol{Q}^\kappa[\boldsymbol{\sigma}; \Gamma](\boldsymbol{x})$ using $\kappa n_\theta$ polar
Gauss–Legendre nodes on $[0, \pi]$ and $\kappa n_\phi$ equispaced trapezoidal nodes on
$[0, 2\pi)$. -/
def upsampledSurfaceQuad (κ nTheta nPhi : ℕ) (a c : ℝ → ℝ)
    (σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  ∑ s : Fin (κ * nTheta), ∑ t : Fin (κ * nPhi),
    (polarGaussLegendreWeight (κ * nTheta) s * periodicTrapezoidalWeight (κ * nPhi) t) •
      doubleLayerIntegrand a c σ x
        (polarGaussLegendreNode (κ * nTheta) s) (periodicTrapezoidalNode (κ * nPhi) t)

theorem upsampledSurfaceQuad_def (κ nTheta nPhi : ℕ) (a c : ℝ → ℝ)
    (σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    upsampledSurfaceQuad κ nTheta nPhi a c σ x =
      ∑ s : Fin (κ * nTheta), ∑ t : Fin (κ * nPhi),
        (polarGaussLegendreWeight (κ * nTheta) s * periodicTrapezoidalWeight (κ * nPhi) t) •
          doubleLayerIntegrand a c σ x
            (polarGaussLegendreNode (κ * nTheta) s) (periodicTrapezoidalNode (κ * nPhi) t) := rfl

@[simp, grind =] theorem upsampledSurfaceQuad_zero_density (κ nTheta nPhi : ℕ) (a c : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    upsampledSurfaceQuad κ nTheta nPhi a c 0 x = 0 := by simp [upsampledSurfaceQuad_def]

/-- Coordinate expansion of `upsampledSurfaceQuad` matching the stresslet tensor sum over
polar–azimuthal quadrature nodes. -/
theorem upsampledSurfaceQuad_apply_eq_stressletTensor (κ nTheta nPhi : ℕ) (a c : ℝ → ℝ)
    (σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    upsampledSurfaceQuad κ nTheta nPhi a c σ x i =
      ∑ s : Fin (κ * nTheta), ∑ t : Fin (κ * nPhi),
        (∑ j : Fin 3, ∑ k : Fin 3,
          stressletTensor
            (x - axisymmetricParam a c (polarGaussLegendreNode (κ * nTheta) s)
              (periodicTrapezoidalNode (κ * nPhi) t)) i j k *
            σ (polarGaussLegendreNode (κ * nTheta) s) (periodicTrapezoidalNode (κ * nPhi) t) j *
            axisymmetricUnitNormal a c (polarGaussLegendreNode (κ * nTheta) s)
              (periodicTrapezoidalNode (κ * nPhi) t) k) *
          axisymmetricJacobian a c (polarGaussLegendreNode (κ * nTheta) s)
            (periodicTrapezoidalNode (κ * nPhi) t) *
          polarGaussLegendreWeight (κ * nTheta) s * periodicTrapezoidalWeight (κ * nPhi) t := by
  have hproj : ∀ {α : Type} (S : Finset α) (g : α → EuclideanSpace ℝ (Fin 3)),
      (∑ u ∈ S, g u) i = ∑ u ∈ S, g u i := fun S g ↦ map_sum (EuclideanSpace.proj i) g S
  rw [upsampledSurfaceQuad_def, hproj Finset.univ]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [hproj Finset.univ]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [PiLp.smul_apply, smul_eq_mul, doubleLayerIntegrand_apply_eq_sum_stressletTensor]; ring

/-- Quadratic $\kappa^2$ node-count scaling of the upsampled surface quadrature grid. -/
theorem card_upsampledNodes (κ nTheta nPhi : ℕ) :
    Fintype.card (Fin (κ * nTheta) × Fin (κ * nPhi)) = κ ^ 2 * (nTheta * nPhi) := by
  simp only [Fintype.card_prod, Fintype.card_fin]; ring

/-- Cyclic shift permutation $t \mapsto (t + k) \bmod N$ of azimuthal quadrature indices. -/
def azimuthalShiftEquiv {N : ℕ} (hN : 0 < N) (k : ℕ) : Equiv.Perm (Fin N) where
  toFun t := ⟨(t.1 + k) % N, Nat.mod_lt _ hN⟩
  invFun t := ⟨(t.1 + (N - k % N)) % N, Nat.mod_lt _ hN⟩
  left_inv t := by
    ext; dsimp; have hk : k % N + (N - k % N) = N := Nat.add_sub_of_le (Nat.mod_lt k hN).le
    calc ((t.1 + k) % N + (N - k % N)) % N
        = ((t.1 + k % N) % N + (N - k % N)) % N := by
            rw [Nat.add_mod t.1 k N, Nat.mod_eq_of_lt t.isLt]
      _ = (t.1 + (k % N + (N - k % N))) % N := by rw [Nat.mod_add_mod, Nat.add_assoc]
      _ = t.1 := by rw [hk, Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
  right_inv t := by
    ext; dsimp
    have hk : (N - k % N) + k % N = N := by have hlt := (Nat.mod_lt k hN).le; omega
    calc ((t.1 + (N - k % N)) % N + k) % N
        = ((t.1 + (N - k % N)) % N + k % N) % N := by rw [Nat.add_mod, Nat.mod_mod]
      _ = (t.1 + ((N - k % N) + k % N)) % N := by rw [Nat.mod_add_mod, Nat.add_assoc]
      _ = t.1 := by rw [hk, Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]

theorem azimuthalShiftEquiv_def {N : ℕ} (hN : 0 < N) (k : ℕ) (t : Fin N) :
    (azimuthalShiftEquiv hN k t).1 = (t.1 + k) % N := rfl

@[simp, grind =] theorem azimuthalShiftEquiv_val {N : ℕ} (hN : 0 < N) (k : ℕ) (t : Fin N) :
    (azimuthalShiftEquiv hN k t).1 = (t.1 + k) % N := rfl

/-- **Discrete Azimuthal Rotation Equivariance of `upsampledSurfaceQuad`.** Rotating by any
discrete azimuthal step $\alpha_k = 2\pi k / (\kappa n_\phi)$ commutes exactly with
`upsampledSurfaceQuad` via cyclic permutation of the azimuthal nodes. -/
theorem azimuthRot_upsampledSurfaceQuad {κ nTheta nPhi : ℕ} (hNφ : 0 < κ * nPhi)
    (k : ℕ) (a c : ℝ → ℝ) {σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ_per : ∀ ϑ φ : ℝ, σ ϑ (φ + 2 * Real.pi) = σ ϑ φ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    let α := 2 * Real.pi * (k : ℝ) / ((κ * nPhi : ℕ) : ℝ)
    azimuthRot α (upsampledSurfaceQuad κ nTheta nPhi a c σ x) =
      upsampledSurfaceQuad κ nTheta nPhi a c
        (fun ϑ ψ ↦ azimuthRot α (σ ϑ (ψ + α))) (azimuthRot α x) := by
  intro α; let Nφ := κ * nPhi
  have hNφ_ne : (Nφ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNφ.ne'
  rw [upsampledSurfaceQuad_def, upsampledSurfaceQuad_def, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [map_sum]
  have hequiv :
      (∑ x_1 : Fin Nφ, azimuthRot α
        ((polarGaussLegendreWeight (κ * nTheta) s * periodicTrapezoidalWeight Nφ x_1) •
          doubleLayerIntegrand a c σ x (polarGaussLegendreNode (κ * nTheta) s)
            (periodicTrapezoidalNode Nφ x_1))) =
      ∑ t : Fin Nφ, azimuthRot α
        ((polarGaussLegendreWeight (κ * nTheta) s *
            periodicTrapezoidalWeight Nφ (azimuthalShiftEquiv hNφ k t)) •
          doubleLayerIntegrand a c σ x (polarGaussLegendreNode (κ * nTheta) s)
            (periodicTrapezoidalNode Nφ (azimuthalShiftEquiv hNφ k t))) :=
    (Fintype.sum_equiv (azimuthalShiftEquiv hNφ k) _ _ fun _ ↦ rfl).symm
  rw [hequiv]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [map_smul, periodicTrapezoidalWeight_apply, periodicTrapezoidalWeight_apply]; congr 1
  let ϑ := polarGaussLegendreNode (κ * nTheta) s
  let ψ := periodicTrapezoidalNode Nφ t
  have hdiv : t.1 + k = (t.1 + k) / Nφ * Nφ + (t.1 + k) % Nφ := by
    have := Nat.div_add_mod (t.1 + k) Nφ; nlinarith
  let q : ℤ := ((t.1 + k) / Nφ : ℕ)
  have hnode : periodicTrapezoidalNode Nφ (azimuthalShiftEquiv hNφ k t) =
      ψ + α - (q : ℝ) * (2 * Real.pi) := by
    have hcast : (((t.1 + k) % Nφ : ℕ) : ℝ) = (t.1 : ℝ) + (k : ℝ) - (q : ℝ) * (Nφ : ℝ) := by
      have hc : ((t.1 + k : ℕ) : ℝ) =
          (((t.1 + k) / Nφ : ℕ) : ℝ) * (Nφ : ℝ) + (((t.1 + k) % Nφ : ℕ) : ℝ) := by
        exact_mod_cast hdiv
      dsimp only [q]; rw [Int.cast_natCast]; rw [Nat.cast_add] at hc; linarith
    rw [periodicTrapezoidalNode_eq, azimuthalShiftEquiv_val, hcast]
    simp only [ψ, α, periodicTrapezoidalNode_eq, Nφ]; field_simp
  have hdli_per : Function.Periodic (fun φ ↦ doubleLayerIntegrand a c σ x ϑ φ) (2 * Real.pi) :=
    fun φ ↦ by
      dsimp only
      have hN : axisymmetricNormalVec a c ϑ (φ + 2 * Real.pi) = axisymmetricNormalVec a c ϑ φ :=
        vec3_ext (by rw [axisymmetricNormalVec_apply_zero, Real.cos_add_two_pi]; rfl)
          (by rw [axisymmetricNormalVec_apply_one, Real.sin_add_two_pi]; rfl) rfl
      rw [doubleLayerIntegrand_eq_normalVec, doubleLayerIntegrand_eq_normalVec,
        axisymmetricParam_periodic a c ϑ φ, hσ_per ϑ φ, hN]
  have hdli_shift : doubleLayerIntegrand a c σ x ϑ
      (periodicTrapezoidalNode Nφ (azimuthalShiftEquiv hNφ k t)) =
      doubleLayerIntegrand a c σ x ϑ (ψ + α) := by
    rw [hnode]; simpa [zsmul_eq_mul] using hdli_per.sub_zsmul_eq (x := ψ + α) q
  rw [hdli_shift, azimuthRot_doubleLayerIntegrand α a c σ x ϑ ψ]

/-- Meridian-reconstructed target-specific QBX operator at any base-grid node `(s₀, t₀)` from
weights `wMerid s₀` stored solely along the zero-azimuth meridian `t₀ = 0`. -/
def meridianWeightApply {nTheta nPhi : ℕ} (hnPhi : 0 < nPhi)
    (wMerid : Fin nTheta → Fin nTheta → Fin nPhi →
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)))
    (σNodal : Fin nTheta → Fin nPhi → EuclideanSpace ℝ (Fin 3))
    (s₀ : Fin nTheta) (t₀ : Fin nPhi) : EuclideanSpace ℝ (Fin 3) :=
  let α := periodicTrapezoidalNode nPhi t₀
  (azimuthRot (-α)) (∑ s : Fin nTheta, ∑ t : Fin nPhi,
    wMerid s₀ s t (azimuthRot α (σNodal s (azimuthalShiftEquiv hnPhi t₀.1 t))))

theorem meridianWeightApply_def {nTheta nPhi : ℕ} (hnPhi : 0 < nPhi)
    (wMerid : Fin nTheta → Fin nTheta → Fin nPhi →
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)))
    (σNodal : Fin nTheta → Fin nPhi → EuclideanSpace ℝ (Fin 3))
    (s₀ : Fin nTheta) (t₀ : Fin nPhi) :
    meridianWeightApply hnPhi wMerid σNodal s₀ t₀ =
      (azimuthRot (-periodicTrapezoidalNode nPhi t₀))
        (∑ s : Fin nTheta, ∑ t : Fin nPhi,
          wMerid s₀ s t (azimuthRot (periodicTrapezoidalNode nPhi t₀)
            (σNodal s (azimuthalShiftEquiv hnPhi t₀.1 t)))) := rfl

/-- On the reference meridian `t₀ = ⟨0, hnPhi⟩`, `meridianWeightApply` directly evaluates the
stored meridian weights without rotation or index shift. -/
@[simp, grind =] theorem meridianWeightApply_zero {nTheta nPhi : ℕ} (hnPhi : 0 < nPhi)
    (wMerid : Fin nTheta → Fin nTheta → Fin nPhi →
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)))
    (σNodal : Fin nTheta → Fin nPhi → EuclideanSpace ℝ (Fin 3)) (s₀ : Fin nTheta) :
    meridianWeightApply hnPhi wMerid σNodal s₀ ⟨0, hnPhi⟩ =
      ∑ s : Fin nTheta, ∑ t : Fin nPhi, wMerid s₀ s t (σNodal s t) := by
  have h0 : periodicTrapezoidalNode nPhi ⟨0, hnPhi⟩ = 0 := by rw [periodicTrapezoidalNode_eq]; simp
  have hsh : ∀ t : Fin nPhi, azimuthalShiftEquiv hnPhi 0 t = t := fun t ↦ by
    ext; simp [Nat.mod_eq_of_lt t.isLt]
  simp [meridianWeightApply_def, h0, hsh]

/-- Exact $O(n_\theta N)$ vs $O(N^2)$ storage reduction identity ($N = n_\theta n_\phi$): storing
weights only on a single $n_\theta$-point meridian reduces operator entries by a factor of
$n_\phi$. -/
theorem card_meridianWeightTable_mul_nPhi (nTheta nPhi : ℕ) :
    Fintype.card (Fin nTheta × (Fin nTheta × Fin nPhi)) * nPhi = (nTheta * nPhi) ^ 2 := by
  simp only [Fintype.card_prod, Fintype.card_fin]; ring

/-! ### Shifted Check-Grid Error Metrics and Bounds -/

/-- Azimuthally shifted check-grid node $\phi_t^{\mathrm{chk}} = \phi_t + \delta$. -/
def shiftedAzimuthalCheckNode (nPhi : ℕ) (δ : ℝ) (t : Fin nPhi) : ℝ :=
  periodicTrapezoidalNode nPhi t + δ

theorem shiftedAzimuthalCheckNode_def (nPhi : ℕ) (δ : ℝ) (t : Fin nPhi) :
    shiftedAzimuthalCheckNode nPhi δ t = periodicTrapezoidalNode nPhi t + δ := rfl

@[simp, grind =] theorem shiftedAzimuthalCheckNode_apply (nPhi : ℕ) (δ : ℝ) (t : Fin nPhi) :
    shiftedAzimuthalCheckNode nPhi δ t = periodicTrapezoidalNode nPhi t + δ := rfl

/-- For any sub-cell shift $0 < \delta < 2\pi / n_\phi$, no shifted check-grid node coincides with
any base trapezoidal collocation node on $[0, 2\pi)$. -/
theorem shiftedAzimuthalCheckNode_ne_periodicTrapezoidalNode {nPhi : ℕ} (hnPhi : 0 < nPhi)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 2 * Real.pi / (nPhi : ℝ)) (t s : Fin nPhi) :
    shiftedAzimuthalCheckNode nPhi δ t ≠ periodicTrapezoidalNode nPhi s := by
  intro heq
  have hn_pos : (0 : ℝ) < nPhi := Nat.cast_pos.mpr hnPhi
  have hn_ne : (nPhi : ℝ) ≠ 0 := hn_pos.ne'
  rw [shiftedAzimuthalCheckNode_def, periodicTrapezoidalNode_eq, periodicTrapezoidalNode_eq] at heq
  have hdiff : δ = ((s.1 : ℝ) - (t.1 : ℝ)) * (2 * Real.pi / (nPhi : ℝ)) := by
    field_simp at heq ⊢; linarith
  have hstep_pos : 0 < 2 * Real.pi / (nPhi : ℝ) := div_pos Real.two_pi_pos hn_pos
  rcases le_or_gt s.1 t.1 with hle | hgt
  · nlinarith [sub_nonpos.mpr (Nat.cast_le (α := ℝ).mpr hle)]
  · have hcast : (t.1 : ℝ) + 1 ≤ (s.1 : ℝ) := by exact_mod_cast (show t.1 + 1 ≤ s.1 from hgt)
    nlinarith

/-- Normalized pointwise no-slip boundary error
$e_{\mathrm{ns}}(\boldsymbol{x}) = \|\boldsymbol{u}_{\mathrm{ref}}(\boldsymbol{x}) -
\boldsymbol{u}_\Gamma(\boldsymbol{x})\|_2 / \|\boldsymbol{u}_{\mathrm{bg}}\|_2$. -/
def normalizedNoSlipError (uRef uGamma : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (uBg : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖uRef x - uGamma x‖ / ‖uBg‖

theorem normalizedNoSlipError_def
    (uRef uGamma : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (uBg : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    normalizedNoSlipError uRef uGamma uBg x = ‖uRef x - uGamma x‖ / ‖uBg‖ := rfl

@[simp, grind =] theorem normalizedNoSlipError_apply
    (uRef uGamma : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (uBg : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    normalizedNoSlipError uRef uGamma uBg x = ‖uRef x - uGamma x‖ / ‖uBg‖ := rfl

theorem normalizedNoSlipError_nonneg
    (uRef uGamma : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (uBg : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ normalizedNoSlipError uRef uGamma uBg x :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Exact vanishing characterization of `normalizedNoSlipError` when $\boldsymbol{u}_{\mathrm{bg}}
\ne \boldsymbol{0}$. -/
theorem normalizedNoSlipError_eq_zero_iff
    {uRef uGamma : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {uBg : EuclideanSpace ℝ (Fin 3)} (huBg : uBg ≠ 0) (x : EuclideanSpace ℝ (Fin 3)) :
    normalizedNoSlipError uRef uGamma uBg x = 0 ↔ uRef x = uGamma x := by
  rw [normalizedNoSlipError_def, div_eq_zero_iff, norm_eq_zero, sub_eq_zero,
    or_iff_left (norm_ne_zero_iff.mpr huBg)]

/-- Normalized pointwise off-surface quadrature error
$e_{\mathrm{quad}}(\boldsymbol{x}; \epsilon) =
\|\boldsymbol{u}_\epsilon(\boldsymbol{x}) - \boldsymbol{u}_{\mathrm{ref}}(\boldsymbol{x})\|_2 /
\|\boldsymbol{u}_{\mathrm{bg}}\|_2$. -/
def normalizedQuadError (uEps uRef : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (uBg : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖uEps x - uRef x‖ / ‖uBg‖

theorem normalizedQuadError_def
    (uEps uRef : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (uBg : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    normalizedQuadError uEps uRef uBg x = ‖uEps x - uRef x‖ / ‖uBg‖ := rfl

@[simp, grind =] theorem normalizedQuadError_apply
    (uEps uRef : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (uBg : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    normalizedQuadError uEps uRef uBg x = ‖uEps x - uRef x‖ / ‖uBg‖ := rfl

theorem normalizedQuadError_nonneg
    (uEps uRef : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (uBg : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ normalizedQuadError uEps uRef uBg x :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Exact vanishing characterization of `normalizedQuadError` when $\boldsymbol{u}_{\mathrm{bg}}
\ne \boldsymbol{0}$. -/
theorem normalizedQuadError_eq_zero_iff
    {uEps uRef : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {uBg : EuclideanSpace ℝ (Fin 3)} (huBg : uBg ≠ 0) (x : EuclideanSpace ℝ (Fin 3)) :
    normalizedQuadError uEps uRef uBg x = 0 ↔ uEps x = uRef x := by
  rw [normalizedQuadError_def, div_eq_zero_iff, norm_eq_zero, sub_eq_zero,
    or_iff_left (norm_ne_zero_iff.mpr huBg)]

/-- **Pointwise Error Decomposition Bound**: the normalized no-slip error at tolerance $\epsilon$
is bounded above by the reference no-slip error plus `normalizedQuadError`. -/
theorem normalizedNoSlipError_le_add_normalizedQuadError
    (uEps uRef uGamma : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (uBg : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    normalizedNoSlipError uEps uGamma uBg x ≤
      normalizedNoSlipError uRef uGamma uBg x + normalizedQuadError uEps uRef uBg x := by
  rw [normalizedNoSlipError_def, normalizedNoSlipError_def, normalizedQuadError_def, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg uBg)
  calc ‖uEps x - uGamma x‖
      = ‖(uRef x - uGamma x) + (uEps x - uRef x)‖ := by congr 1; abel
    _ ≤ ‖uRef x - uGamma x‖ + ‖uEps x - uRef x‖ := norm_add_le _ _

/-- Discrete area-normalized $L^2$ check-grid error
$\|e\|_2^{\mathrm{chk}} = \sqrt{(\sum_k w_k e_k^2) / (\sum_k w_k)}$. -/
def checkGridL2Error {ι : Type*} [Fintype ι] (w e : ι → ℝ) : ℝ :=
  Real.sqrt ((∑ k : ι, w k * (e k) ^ 2) / (∑ k : ι, w k))

theorem checkGridL2Error_def {ι : Type*} [Fintype ι] (w e : ι → ℝ) :
    checkGridL2Error w e = Real.sqrt ((∑ k : ι, w k * (e k) ^ 2) / (∑ k : ι, w k)) := rfl

/-- Simplification of `checkGridL2Error` when the area weights are pre-normalized to sum to `1`. -/
theorem checkGridL2Error_of_sum_eq_one {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw1 : ∑ k : ι, w k = 1) (e : ι → ℝ) :
    checkGridL2Error w e = Real.sqrt (∑ k : ι, w k * (e k) ^ 2) := by
  rw [checkGridL2Error_def, hw1, div_one]

/-- Discrete maximum pointwise check-grid error
$\|e\|_\infty^{\mathrm{chk}} = \max_k |e_k|$ on a nonempty finite check grid. -/
def checkGridLinfError {ι : Type*} [Fintype ι] [Nonempty ι] (e : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k ↦ |e k|

theorem checkGridLinfError_def {ι : Type*} [Fintype ι] [Nonempty ι] (e : ι → ℝ) :
    checkGridLinfError e = Finset.univ.sup' Finset.univ_nonempty fun k ↦ |e k| := rfl

theorem checkGridLinfError_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] (e : ι → ℝ) :
    0 ≤ checkGridLinfError e := by
  obtain ⟨k₀⟩ := ‹Nonempty ι›
  exact (abs_nonneg (e k₀)).trans (Finset.le_sup' (fun k ↦ |e k|) (Finset.mem_univ k₀))

/-- **Discrete Area-Normalized $L^2$ vs $L^\infty$ Check-Grid Dominance**: for nonnegative area
weights with positive total area $\sum_k w_k > 0$, $\|e\|_2^{\mathrm{chk}} \le
\|e\|_\infty^{\mathrm{chk}}$. -/
theorem checkGridL2Error_le_checkGridLinfError {ι : Type*} [Fintype ι] [Nonempty ι]
    {w : ι → ℝ} (hw_nn : ∀ k : ι, 0 ≤ w k) (hw_pos : 0 < ∑ k : ι, w k) (e : ι → ℝ) :
    checkGridL2Error w e ≤ checkGridLinfError e := by
  have hM_nn : 0 ≤ checkGridLinfError e := checkGridLinfError_nonneg e
  have hsum_le : ∑ k : ι, w k * (e k) ^ 2 ≤ (∑ k : ι, w k) * (checkGridLinfError e) ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (hw_nn k)
    have hle : |e k| ≤ checkGridLinfError e := Finset.le_sup' (fun j ↦ |e j|) hk
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  rw [checkGridL2Error_def, ← Real.sqrt_sq hM_nn]
  exact Real.sqrt_le_sqrt ((div_le_iff₀ hw_pos).mpr (by linarith))

/-- Specialization of `checkGridL2Error_le_checkGridLinfError` when nonnegative area weights sum to
`1`. -/
theorem checkGridL2Error_le_checkGridLinfError_of_sum_eq_one {ι : Type*} [Fintype ι] [Nonempty ι]
    {w : ι → ℝ} (hw_nn : ∀ k : ι, 0 ≤ w k) (hw1 : ∑ k : ι, w k = 1) (e : ι → ℝ) :
    checkGridL2Error w e ≤ checkGridLinfError e :=
  checkGridL2Error_le_checkGridLinfError hw_nn (hw1 ▸ zero_lt_one) e

end Papers.arxiv_2609_11778

end
