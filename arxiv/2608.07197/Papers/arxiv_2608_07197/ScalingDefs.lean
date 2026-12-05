module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Liu, Fabrice Deluzet, Chang Yang, "An
   Asymptotic-Preserving Micro--Macro Scheme for Plasma Simulations in Quasi-Neutral and
   Low-Mach-Number Regimes with Kinetic Upgrades", arXiv:2608.07197,
   https://arxiv.org/abs/2608.07197. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07197.Defs

/-!
# Nondimensional Scaling Parameters and 3D Analytical Auxiliary Predicates

Supporting definitions for the nondimensionalization (`\eqref{2}`, `\eqref{3}`) and 3D
micro--macro equivalence analysis of Section 2 of `arXiv:2608.07197`.

## Main declarations

- `DimlessScalingParams`, `scaleDist3D`, `scaleScalar3D`, `scaleVec3D`,
  `SolvesDimlessGeneral3D`.
- `TimeMomentDiffAt3D`, `SpatialMomentDiffAt3D`, `dimlessKineticResidual3D`.

## Formalization Notes

See `README.md#formalization-notes` for the literal `+` Lorentz sign and missing
`\cdot \nabla_v f_e` in `\eqref{3}`.
-/

public section

namespace Papers.arxiv_2608_07197

open MeasureTheory Real

/-! ### 1. Dimensional Scales and General Dimensionless 3D System -/

section Scaling

/-- Characteristic dimensional scales for `\eqref{2}` and resulting dimensionless parameters. -/
structure DimlessScalingParams where
  /-- Elementary charge `e`. -/
  eChg : ℝ
  /-- Electron mass `m_e`. -/
  mE : ℝ
  /-- Vacuum permittivity `ε_0`. -/
  eps0 : ℝ
  /-- Boltzmann constant `k_B`. -/
  kB : ℝ
  /-- Characteristic electron number density `n_0`. -/
  n0 : ℝ
  /-- Characteristic electron temperature `T_0`. -/
  T0 : ℝ
  /-- Characteristic electric potential `φ_0`. -/
  phi0 : ℝ
  /-- Characteristic magnetic field `B_0`. -/
  B0 : ℝ
  /-- Characteristic length scale `x_0`. -/
  x0 : ℝ
  /-- Characteristic time scale `t_0`. -/
  t0 : ℝ
  /-- Characteristic macroscopic electron speed `u_0`. -/
  u0 : ℝ
  /-- Characteristic collision frequency `ν_{ee,0}`. -/
  nu0 : ℝ
  /-- Electron thermal velocity scale `v_0 = √(k_B T_0 / m_e)`. -/
  v0 : ℝ
  (heChg : 0 < eChg) (hmE : 0 < mE) (heps0 : 0 < eps0) (hkB : 0 < kB)
  (hn0 : 0 < n0) (hT0 : 0 < T0) (hphi0 : phi0 ≠ 0) (hB0 : B0 ≠ 0)
  (hx0 : 0 < x0) (ht0 : 0 < t0) (hu0 : u0 ≠ 0) (hnu0 : 0 < nu0) (hv0 : 0 < v0)
  hv0_sq : v0 ^ 2 = kB * T0 / mE

/-- Observation speed `ϑ_0 = x_0 / t_0`. -/
@[expose] noncomputable def DimlessScalingParams.vartheta0 (p : DimlessScalingParams) : ℝ :=
  p.x0 / p.t0

@[simp] theorem DimlessScalingParams.vartheta0_eq (p : DimlessScalingParams) :
    p.vartheta0 = p.x0 / p.t0 := rfl

/-- Electron Mach number `M = u_0 / v_0`. -/
@[expose] noncomputable def DimlessScalingParams.machNumber (p : DimlessScalingParams) : ℝ :=
  p.u0 / p.v0

@[simp] theorem DimlessScalingParams.machNumber_eq (p : DimlessScalingParams) :
    p.machNumber = p.u0 / p.v0 := rfl

/-- Dimensionless Debye length `λ = λ_D / x_0`. -/
@[expose] noncomputable def DimlessScalingParams.lam (p : DimlessScalingParams) : ℝ :=
  Real.sqrt (p.eps0 * p.kB * p.T0 / (p.eChg ^ 2 * p.n0 * p.x0 ^ 2))

@[simp] theorem DimlessScalingParams.lam_sq (p : DimlessScalingParams) :
    p.lam ^ 2 = p.eps0 * p.kB * p.T0 / (p.eChg ^ 2 * p.n0 * p.x0 ^ 2) :=
  Real.sq_sqrt (div_nonneg (mul_nonneg (mul_nonneg p.heps0.le p.hkB.le) p.hT0.le)
    (mul_nonneg (mul_nonneg (sq_nonneg _) p.hn0.le) (sq_nonneg _)))

/-- Ratio `η = e φ_0 / (k_B T_0)` of electric energy to electron internal energy. -/
@[expose] noncomputable def DimlessScalingParams.eta (p : DimlessScalingParams) : ℝ :=
  p.eChg * p.phi0 / (p.kB * p.T0)

@[simp] theorem DimlessScalingParams.eta_eq (p : DimlessScalingParams) :
    p.eta = p.eChg * p.phi0 / (p.kB * p.T0) := rfl

/-- Cyclotron frequency parameter `Ω_e = e B_0 t_0 / m_e`. -/
@[expose] noncomputable def DimlessScalingParams.omegaE (p : DimlessScalingParams) : ℝ :=
  p.eChg * p.B0 * p.t0 / p.mE

@[simp] theorem DimlessScalingParams.omegaE_eq (p : DimlessScalingParams) :
    p.omegaE = p.eChg * p.B0 * p.t0 / p.mE := rfl

/-- Collision parameter `κ_0 = (ν_0 t_0)⁻¹`. -/
@[expose] noncomputable def DimlessScalingParams.kappa0 (p : DimlessScalingParams) : ℝ :=
  (p.nu0 * p.t0)⁻¹

@[simp] theorem DimlessScalingParams.kappa0_eq (p : DimlessScalingParams) :
    p.kappa0 = (p.nu0 * p.t0)⁻¹ := rfl

/-- Dimensionless distribution `(v_0^3 / n_0) f_e(t_0 t^*, x_0 x^*, v_0 v^*)`. -/
@[expose] noncomputable def scaleDist3D (p : DimlessScalingParams)
    (fE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) (t : ℝ) (x v : Fin 3 → ℝ) : ℝ :=
  (p.v0 ^ 3 / p.n0) * fE (p.t0 * t) (p.x0 • x) (p.v0 • v)

@[simp] theorem scaleDist3D_apply (p : DimlessScalingParams)
    (fE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) (t x v) :
    scaleDist3D p fE t x v = (p.v0 ^ 3 / p.n0) * fE (p.t0 * t) (p.x0 • x) (p.v0 • v) := rfl

/-- Dimensionless scalar field `ψ^*(t^*, x^*) = ψ(t_0 t^*, x_0 x^*) / c`. -/
@[expose] noncomputable def scaleScalar3D (c t0 x0 : ℝ) (ψ : ℝ → (Fin 3 → ℝ) → ℝ)
    (t : ℝ) (x : Fin 3 → ℝ) : ℝ := ψ (t0 * t) (x0 • x) / c

@[simp] theorem scaleScalar3D_apply (c t0 x0 : ℝ) (ψ : ℝ → (Fin 3 → ℝ) → ℝ) (t x) :
    scaleScalar3D c t0 x0 ψ t x = ψ (t0 * t) (x0 • x) / c := rfl

/-- Dimensionless vector field `U^*(t^*, x^*) = U(t_0 t^*, x_0 x^*) / c`. -/
@[expose] noncomputable def scaleVec3D (c t0 x0 : ℝ) (U : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (t : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ := (1 / c) • U (t0 * t) (x0 • x)

@[simp] theorem scaleVec3D_apply (c t0 x0 : ℝ) (U : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) (t x) :
    scaleVec3D c t0 x0 U t x = (1 / c) • U (t0 * t) (x0 • x) := rfl

/-- Repaired general dimensionless 3D Vlasov--BGK--Poisson system `\eqref{3}` with corrected
Lorentz sign `- (ϑ_0 / v_0) Ω_e (v × B) · ∇_v f_e` and explicit `E · ∇_v f_e`. -/
def SolvesDimlessGeneral3D (vartheta0 v0 lam eta OmegaE kappa0 M : ℝ)
    (fE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) (nE TE phi nuEE nI : ℝ → (Fin 3 → ℝ) → ℝ)
    (uE B : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop :=
  (∀ t x v,
    let E := -(spatialGrad phi t x)
    (vartheta0 / v0) * deriv (fun τ ↦ fE τ x v) t +
      dotProduct v (spatialGrad (fun τ y ↦ fE τ y v) t x) -
      eta * dotProduct E (velGrad fE t x v) -
      (vartheta0 / v0) * OmegaE * dotProduct (crossProduct v (B t x)) (velGrad fE t x v) =
      (1 / kappa0) * (vartheta0 / v0) * nuEE t x *
        (dimlessMaxwellian 3 M (TE t x) (nE t x) (uE t x) v - fE t x v)) ∧
  (∀ t x, -(lam ^ 2 * eta * spatialLaplacian phi t x) = nI t x - nE t x)

/-- Unfolding equivalence for `SolvesDimlessGeneral3D`. -/
theorem solvesDimlessGeneral3D_iff (vartheta0 v0 lam eta OmegaE kappa0 M : ℝ)
    (fE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) (nE TE phi nuEE nI : ℝ → (Fin 3 → ℝ) → ℝ)
    (uE B : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) :
    SolvesDimlessGeneral3D vartheta0 v0 lam eta OmegaE kappa0 M fE nE TE phi nuEE nI uE B ↔
      (∀ t x v,
        let E := -(spatialGrad phi t x)
        (vartheta0 / v0) * deriv (fun τ ↦ fE τ x v) t +
          dotProduct v (spatialGrad (fun τ y ↦ fE τ y v) t x) -
          eta * dotProduct E (velGrad fE t x v) -
          (vartheta0 / v0) * OmegaE * dotProduct (crossProduct v (B t x)) (velGrad fE t x v) =
          (1 / kappa0) * (vartheta0 / v0) * nuEE t x *
            (dimlessMaxwellian 3 M (TE t x) (nE t x) (uE t x) v - fE t x v)) ∧
      (∀ t x, -(lam ^ 2 * eta * spatialLaplacian phi t x) = nI t x - nE t x) := Iff.rfl

end Scaling

/-! ### 2. Moment-Differentiation Predicates and 3D Kinetic Residual -/

section MomentRegularity

/-- Dominated differentiability in time for zeroth and first velocity moments of `gE` at `(t, x)`.
-/
def TimeMomentDiffAt3D (gE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (t : ℝ) (x : Fin 3 → ℝ) : Prop :=
  ∃ (s : Set ℝ) (bound0 : (Fin 3 → ℝ) → ℝ) (bound1 : Fin 3 → (Fin 3 → ℝ) → ℝ),
    s ∈ nhds t ∧ (∀ᶠ τ in nhds t, AEStronglyMeasurable (gE τ x) volume) ∧
    Integrable (gE t x) volume ∧
    (∀ᵐ w ∂volume, ∀ τ ∈ s, DifferentiableAt ℝ (fun r ↦ gE r x w) τ) ∧
    AEStronglyMeasurable (fun w ↦ deriv (fun r ↦ gE r x w) t) volume ∧
    (∀ᵐ w ∂volume, ∀ τ ∈ s, ‖deriv (fun r ↦ gE r x w) τ‖ ≤ bound0 w) ∧
    Integrable bound0 volume ∧
    (∀ k : Fin 3, Integrable (fun w ↦ w k * gE t x w) volume) ∧
    (∀ k : Fin 3, ∀ᵐ w ∂volume, ∀ τ ∈ s, ‖w k * deriv (fun r ↦ gE r x w) τ‖ ≤ bound1 k w) ∧
    (∀ k : Fin 3, Integrable (bound1 k) volume)

/-- Unfolding equivalence for `TimeMomentDiffAt3D`. -/
theorem timeMomentDiffAt3D_iff (gE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (t : ℝ) (x : Fin 3 → ℝ) :
    TimeMomentDiffAt3D gE t x ↔
      ∃ (s : Set ℝ) (bound0 : (Fin 3 → ℝ) → ℝ) (bound1 : Fin 3 → (Fin 3 → ℝ) → ℝ),
        s ∈ nhds t ∧ (∀ᶠ τ in nhds t, AEStronglyMeasurable (gE τ x) volume) ∧
        Integrable (gE t x) volume ∧
        (∀ᵐ w ∂volume, ∀ τ ∈ s, DifferentiableAt ℝ (fun r ↦ gE r x w) τ) ∧
        AEStronglyMeasurable (fun w ↦ deriv (fun r ↦ gE r x w) t) volume ∧
        (∀ᵐ w ∂volume, ∀ τ ∈ s, ‖deriv (fun r ↦ gE r x w) τ‖ ≤ bound0 w) ∧
        Integrable bound0 volume ∧
        (∀ k : Fin 3, Integrable (fun w ↦ w k * gE t x w) volume) ∧
        (∀ k : Fin 3, ∀ᵐ w ∂volume, ∀ τ ∈ s, ‖w k * deriv (fun r ↦ gE r x w) τ‖ ≤ bound1 k w) ∧
        (∀ k : Fin 3, Integrable (bound1 k) volume) := Iff.rfl

/-- Dominated spatial differentiability of first and second velocity moments of `gE` at `(t, x)`.
-/
def SpatialMomentDiffAt3D (gE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (t : ℝ) (x : Fin 3 → ℝ) : Prop :=
  ∃ (s : Set (Fin 3 → ℝ)) (bound1 : Fin 3 → (Fin 3 → ℝ) → ℝ)
      (bound2 : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ),
    s ∈ nhds x ∧ (∀ᶠ y in nhds x, AEStronglyMeasurable (gE t y) volume) ∧
    (∀ j : Fin 3, Integrable (fun w ↦ w j * gE t x w) volume) ∧
    (∀ i j : Fin 3, Integrable (fun w ↦ w i * w j * gE t x w) volume) ∧
    (∀ᵐ w ∂volume, ∀ y ∈ s, DifferentiableAt ℝ (fun z ↦ gE t z w) y) ∧
    AEStronglyMeasurable (fun w ↦ fderiv ℝ (fun z ↦ gE t z w) x) volume ∧
    (∀ j : Fin 3, ∀ᵐ w ∂volume, ∀ y ∈ s, ‖w j • fderiv ℝ (fun z ↦ gE t z w) y‖ ≤ bound1 j w) ∧
    (∀ j : Fin 3, Integrable (bound1 j) volume) ∧
    (∀ i j : Fin 3, ∀ᵐ w ∂volume, ∀ y ∈ s,
      ‖(w i * w j) • fderiv ℝ (fun z ↦ gE t z w) y‖ ≤ bound2 i j w) ∧
    (∀ i j : Fin 3, Integrable (bound2 i j) volume)

/-- Unfolding equivalence for `SpatialMomentDiffAt3D`. -/
theorem spatialMomentDiffAt3D_iff (gE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (t : ℝ) (x : Fin 3 → ℝ) :
    SpatialMomentDiffAt3D gE t x ↔
      ∃ (s : Set (Fin 3 → ℝ)) (bound1 : Fin 3 → (Fin 3 → ℝ) → ℝ)
          (bound2 : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ),
        s ∈ nhds x ∧ (∀ᶠ y in nhds x, AEStronglyMeasurable (gE t y) volume) ∧
        (∀ j : Fin 3, Integrable (fun w ↦ w j * gE t x w) volume) ∧
        (∀ i j : Fin 3, Integrable (fun w ↦ w i * w j * gE t x w) volume) ∧
        (∀ᵐ w ∂volume, ∀ y ∈ s, DifferentiableAt ℝ (fun z ↦ gE t z w) y) ∧
        AEStronglyMeasurable (fun w ↦ fderiv ℝ (fun z ↦ gE t z w) x) volume ∧
        (∀ j : Fin 3, ∀ᵐ w ∂volume, ∀ y ∈ s, ‖w j • fderiv ℝ (fun z ↦ gE t z w) y‖ ≤ bound1 j w) ∧
        (∀ j : Fin 3, Integrable (bound1 j) volume) ∧
        (∀ i j : Fin 3, ∀ᵐ w ∂volume, ∀ y ∈ s,
          ‖(w i * w j) • fderiv ℝ (fun z ↦ gE t z w) y‖ ≤ bound2 i j w) ∧
        (∀ i j : Fin 3, Integrable (bound2 i j) volume) := Iff.rfl

/-- Pointwise kinetic residual of the dimensionless 3D Vlasov--BGK equation `\eqref{5}` at
constant temperature `T0`. -/
@[expose] noncomputable def dimlessKineticResidual3D (M eta OmegaE kappa : ℝ)
    (fE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) (nE : ℝ → (Fin 3 → ℝ) → ℝ)
    (uE : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) (T0 : ℝ) (phi : ℝ → (Fin 3 → ℝ) → ℝ)
    (B : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) (nuEE : ℝ → (Fin 3 → ℝ) → ℝ) (t : ℝ) (x w : Fin 3 → ℝ) :
    ℝ :=
  M * deriv (fun τ ↦ fE τ x w) t + dotProduct w (spatialGrad (fun τ y ↦ fE τ y w) t x) -
    eta * dotProduct (-(spatialGrad phi t x)) (velGrad fE t x w) -
    OmegaE * M * dotProduct (crossProduct w (B t x)) (velGrad fE t x w) -
    (M / kappa) * nuEE t x * (dimlessMaxwellian 3 M T0 (nE t x) (uE t x) w - fE t x w)

/-- Unapplied definitional equality for `dimlessKineticResidual3D`. -/
theorem dimlessKineticResidual3D_def (M eta OmegaE kappa : ℝ)
    (fE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) (nE : ℝ → (Fin 3 → ℝ) → ℝ)
    (uE : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) (T0 : ℝ) (phi : ℝ → (Fin 3 → ℝ) → ℝ)
    (B : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) (nuEE : ℝ → (Fin 3 → ℝ) → ℝ) (t : ℝ) (x : Fin 3 → ℝ) :
    dimlessKineticResidual3D M eta OmegaE kappa fE nE uE T0 phi B nuEE t x = fun w ↦
      M * deriv (fun τ ↦ fE τ x w) t + dotProduct w (spatialGrad (fun τ y ↦ fE τ y w) t x) -
        eta * dotProduct (-(spatialGrad phi t x)) (velGrad fE t x w) -
        OmegaE * M * dotProduct (crossProduct w (B t x)) (velGrad fE t x w) -
        (M / kappa) * nuEE t x * (dimlessMaxwellian 3 M T0 (nE t x) (uE t x) w - fE t x w) := rfl

/-- Pointwise evaluation of `dimlessKineticResidual3D`. -/
@[simp, grind =]
theorem dimlessKineticResidual3D_apply (M eta OmegaE kappa : ℝ)
    (fE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) (nE : ℝ → (Fin 3 → ℝ) → ℝ)
    (uE : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) (T0 : ℝ) (phi : ℝ → (Fin 3 → ℝ) → ℝ)
    (B : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) (nuEE : ℝ → (Fin 3 → ℝ) → ℝ) (t : ℝ) (x w : Fin 3 → ℝ) :
    dimlessKineticResidual3D M eta OmegaE kappa fE nE uE T0 phi B nuEE t x w =
      M * deriv (fun τ ↦ fE τ x w) t + dotProduct w (spatialGrad (fun τ y ↦ fE τ y w) t x) -
        eta * dotProduct (-(spatialGrad phi t x)) (velGrad fE t x w) -
        OmegaE * M * dotProduct (crossProduct w (B t x)) (velGrad fE t x w) -
        (M / kappa) * nuEE t x * (dimlessMaxwellian 3 M T0 (nE t x) (uE t x) w - fE t x w) := rfl

end MomentRegularity

end Papers.arxiv_2608_07197
