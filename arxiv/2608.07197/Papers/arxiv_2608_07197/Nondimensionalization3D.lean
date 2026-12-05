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

public import Papers.arxiv_2608_07197.ProjectionIdentities3D

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Nondimensionalization of the 3D Vlasov--BGK--Poisson System

Formalization of Sections 2.1--2.2 (`\eqref{1}`--`\eqref{5}`) of `arXiv:2608.07197`, including
general nondimensionalization, the low-Mach specialization (`ϑ_0 = u_0`), and an explicit smooth
rotating Maxwellian counterexample (with verified moment identities) to the literal `+` Lorentz sign
in `\eqref{3}` under standard Lean axioms.

## Main declarations

- `dimMaxwellian_rescaling`, `nondimensionalization_general`, `nondimensionalization_lowMach`.
- `eq3_literal_sign_counterexample_formula`.

## Formalization Notes

See `README.md#formalization-notes` for the literal `+` Lorentz sign and missing
`\cdot \nabla_v f_e` in `\eqref{3}`.
-/

public section

namespace Papers.arxiv_2608_07197

open KineticTransport MeasureTheory Real
open scoped Matrix

section Nondimensionalization

/-- Maxwellian rescaling identity connecting `\eqref{1}` and `\eqref{5}` under `\eqref{2}`. -/
theorem dimMaxwellian_rescaling {mE kB n0 T0 u0 v0 M nStar TStar : ℝ}
    (hv0 : 0 < v0) (hn0 : n0 ≠ 0) (hv0_sq : v0 ^ 2 = kB * T0 / mE) (hM : M = u0 / v0)
    (uStar vStar : Fin 3 → ℝ) :
    (v0 ^ 3 / n0) *
      dimMaxwellian 3 mE kB (n0 * nStar) (T0 * TStar) (u0 • uStar) (v0 • vStar) =
      dimlessMaxwellian 3 M TStar nStar uStar vStar := by
  rw [dimMaxwellian_apply, dimlessMaxwellian_apply]
  have hfac : ∀ i : Fin 3,
      maxwellian1D 1 ((u0 • uStar) i) (kB * (T0 * TStar) / mE) ((v0 • vStar) i) =
        v0⁻¹ * maxwellian1D 1 (M * uStar i) TStar (vStar i) := fun i ↦ by
    have hk : kB * (T0 * TStar) / mE = v0 ^ 2 * TStar := by
      rw [show kB * (T0 * TStar) / mE = (kB * T0 / mE) * TStar by ring, ← hv0_sq]
    rw [maxwellian1D_apply, maxwellian1D_apply, hk,
      show 2 * Real.pi * (v0 ^ 2 * TStar) = v0 ^ 2 * (2 * Real.pi * TStar) by ring,
      Real.sqrt_mul (sq_nonneg v0), Real.sqrt_sq hv0.le,
      show -(((v0 • vStar) i - (u0 • uStar) i) ^ 2) / (2 * (v0 ^ 2 * TStar)) =
        -((vStar i - M * uStar i) ^ 2) / (2 * TStar) by
        simp only [Pi.smul_apply, smul_eq_mul, hM]; field_simp [hv0.ne']]
    field_simp [hv0.ne']
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  field_simp [hv0.ne', hn0]

private lemma fderiv_mul_comp_smul {d : ℕ} {c a : ℝ} (ha : a ≠ 0) (F : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : fderiv ℝ (fun y ↦ c * F (a • y)) x = (c * a) • fderiv ℝ F (a • x) := by
  by_cases hc : c = 0; · subst hc; simp
  by_cases hF : DifferentiableAt ℝ F (a • x)
  · have hc' := (hF.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul a)).const_mul c
    change HasFDerivAt (fun y ↦ c * F (a • y)) _ x at hc'
    rw [hc'.fderiv]; ext v; simp; ring
  · have hn : ¬DifferentiableAt ℝ (fun y ↦ c * F (a • y)) x := fun hd ↦ hF (by
      have hd' : DifferentiableAt ℝ (fun y ↦ c⁻¹ * (c * F (a • y))) (a⁻¹ • (a • x)) := by
        simpa [smul_smul, inv_mul_cancel₀ ha] using hd.const_mul c⁻¹
      simpa [Function.comp_def, smul_smul, mul_inv_cancel₀ ha, ← mul_assoc, inv_mul_cancel₀ hc]
        using hd'.comp (a • x) (differentiableAt_id.const_smul a⁻¹))
    rw [fderiv_zero_of_not_differentiableAt hn, fderiv_zero_of_not_differentiableAt hF, smul_zero]

private lemma spatialPartial_scale {d : ℕ} {c t0 x0 : ℝ} (hx0 : x0 ≠ 0)
    (F : ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) (x : Fin d → ℝ) (j : Fin d) :
    spatialPartial (fun τ y ↦ c * F (t0 * τ) (x0 • y)) t x j =
      c * x0 * spatialPartial F (t0 * t) (x0 • x) j := by
  rw [spatialPartial_apply, spatialPartial_apply, fderiv_mul_comp_smul hx0,
    _root_.smul_apply, smul_eq_mul]

/-- Nondimensionalization from dimensional `\eqref{1}` via `\eqref{2}` to repaired `\eqref{3}`. -/
theorem nondimensionalization_general (p : DimlessScalingParams)
    {fE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ} {nE TE phi nuEE nI : ℝ → (Fin 3 → ℝ) → ℝ}
    {uE B : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hDim : SolvesDimVlasovBGKPoisson3D p.eChg p.mE p.eps0 p.kB fE nE uE TE phi B nuEE nI) :
    SolvesDimlessGeneral3D p.vartheta0 p.v0 p.lam p.eta p.omegaE p.kappa0 p.machNumber
      (scaleDist3D p fE) (scaleScalar3D p.n0 p.t0 p.x0 nE) (scaleScalar3D p.T0 p.t0 p.x0 TE)
      (scaleScalar3D p.phi0 p.t0 p.x0 phi) (scaleScalar3D p.nu0 p.t0 p.x0 nuEE)
      (scaleScalar3D p.n0 p.t0 p.x0 nI) (scaleVec3D p.u0 p.t0 p.x0 uE)
      (scaleVec3D p.B0 p.t0 p.x0 B) := by
  rcases (solvesDimVlasovBGKPoisson3D_iff _ _ _ _ _ _ _ _ _ _ _ _).mp hDim with ⟨hKin, hPois⟩
  rw [solvesDimlessGeneral3D_iff]
  refine ⟨fun t x v ↦ ?_, fun t x ↦ ?_⟩
  · have hKinSc := congrArg (fun z ↦ (p.v0 ^ 2 * p.x0 / p.n0) * z)
      (hKin (p.t0 * t) (p.x0 • x) (p.v0 • v))
    have ht : deriv (fun τ ↦ scaleDist3D p fE τ x v) t =
        (p.v0 ^ 3 / p.n0) * p.t0 * deriv (fun τ ↦ fE τ (p.x0 • x) (p.v0 • v)) (p.t0 * t) := by
      change deriv (fun τ ↦ (p.v0 ^ 3 / p.n0) * fE (p.t0 * τ) (p.x0 • x) (p.v0 • v)) t = _
      rw [deriv_const_mul_field, deriv_comp_mul_left p.t0 (fun τ ↦ fE τ (p.x0 • x) (p.v0 • v)) t]
      simp only [smul_eq_mul]; ring
    have hx : dotProduct v (spatialGrad (fun τ y ↦ scaleDist3D p fE τ y v) t x) =
        (p.v0 ^ 2 * p.x0 / p.n0) * dotProduct (p.v0 • v)
          (spatialGrad (fun τ y ↦ fE τ y (p.v0 • v)) (p.t0 * t) (p.x0 • x)) := by
      simp only [dotProduct, spatialGrad_apply, scaleDist3D_apply,
        spatialPartial_scale (F := fun τ y ↦ fE τ y (p.v0 • v)) p.hx0.ne',
        Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [p.hn0.ne']
    have hE : -(spatialGrad (scaleScalar3D p.phi0 p.t0 p.x0 phi) t x) =
        (p.x0 / p.phi0) • (-(spatialGrad phi (p.t0 * t) (p.x0 • x))) := by
      ext j; simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, spatialGrad_apply]
      rw [show scaleScalar3D p.phi0 p.t0 p.x0 phi =
        fun τ y ↦ p.phi0⁻¹ * phi (p.t0 * τ) (p.x0 • y) from
        funext fun _ ↦ funext fun _ ↦ div_eq_inv_mul _ _, spatialPartial_scale p.hx0.ne']; ring
    have hv : velGrad (scaleDist3D p fE) t x v =
        (p.v0 ^ 4 / p.n0) • velGrad fE (p.t0 * t) (p.x0 • x) (p.v0 • v) := by
      ext j; simp only [velGrad_apply, velPartial_apply, scaleDist3D_apply, Pi.smul_apply,
        smul_eq_mul, fderiv_mul_comp_smul p.hv0.ne', _root_.smul_apply]; ring
    have hcross : crossProduct v (scaleVec3D p.B0 p.t0 p.x0 B t x) =
        (1 / (p.v0 * p.B0)) • crossProduct (p.v0 • v) (B (p.t0 * t) (p.x0 • x)) := by
      ext i; fin_cases i <;> simp [cross_apply, scaleVec3D_apply, Pi.smul_apply, smul_eq_mul] <;>
        field_simp [p.hv0.ne', p.hB0]
    have hMax : dimlessMaxwellian 3 p.machNumber (scaleScalar3D p.T0 p.t0 p.x0 TE t x)
          (scaleScalar3D p.n0 p.t0 p.x0 nE t x) (scaleVec3D p.u0 p.t0 p.x0 uE t x) v =
        (p.v0 ^ 3 / p.n0) * dimMaxwellian 3 p.mE p.kB (nE (p.t0 * t) (p.x0 • x))
          (TE (p.t0 * t) (p.x0 • x)) (uE (p.t0 * t) (p.x0 • x)) (p.v0 • v) := by
      rw [← dimMaxwellian_rescaling p.hv0 p.hn0.ne' p.hv0_sq p.machNumber_eq,
        show p.n0 * scaleScalar3D p.n0 p.t0 p.x0 nE t x = nE (p.t0 * t) (p.x0 • x) by
          simp [mul_div_cancel₀ _ p.hn0.ne'],
        show p.T0 * scaleScalar3D p.T0 p.t0 p.x0 TE t x = TE (p.t0 * t) (p.x0 • x) by
          simp [mul_div_cancel₀ _ p.hT0.ne'],
        show p.u0 • scaleVec3D p.u0 p.t0 p.x0 uE t x = uE (p.t0 * t) (p.x0 • x) by
          ext j; simp [p.hu0]]
    dsimp only; rw [ht, hx, hE, hv, hcross, hMax]
    simp only [DimlessScalingParams.vartheta0_eq, DimlessScalingParams.eta_eq,
      DimlessScalingParams.omegaE_eq, DimlessScalingParams.kappa0_eq, scaleScalar3D_apply,
      scaleDist3D_apply, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [add_dotProduct] at hKinSc
    have hv0sq : p.mE * p.v0 ^ 2 = p.kB * p.T0 := by rw [p.hv0_sq]; field_simp [p.hmE.ne']
    calc _ = p.v0 ^ 2 * p.x0 / p.n0 * (deriv (fun τ ↦ fE τ (p.x0 • x) (p.v0 • v)) (p.t0 * t) +
            dotProduct (p.v0 • v)
              (spatialGrad (fun τ y ↦ fE τ y (p.v0 • v)) (p.t0 * t) (p.x0 • x)) -
            p.eChg / p.mE * (dotProduct (-(spatialGrad phi (p.t0 * t) (p.x0 • x)))
                (velGrad fE (p.t0 * t) (p.x0 • x) (p.v0 • v)) +
              dotProduct (crossProduct (p.v0 • v) (B (p.t0 * t) (p.x0 • x)))
                (velGrad fE (p.t0 * t) (p.x0 • x) (p.v0 • v)))) := by
          rw [smul_dotProduct, smul_eq_mul, ← hv0sq]
          field_simp [p.ht0.ne', p.hv0.ne', p.hn0.ne', p.hphi0, p.hB0, p.hmE.ne']; ring
      _ = _ := hKinSc
      _ = _ := by field_simp [p.ht0.ne', p.hv0.ne', p.hn0.ne', p.hnu0.ne']
  · have hPoisSc := congrArg (fun z ↦ (p.eps0 / (p.eChg * p.n0)) * z)
      (hPois (p.t0 * t) (p.x0 • x))
    have hlap : spatialLaplacian (scaleScalar3D p.phi0 p.t0 p.x0 phi) t x =
        p.phi0⁻¹ * p.x0 ^ 2 * spatialLaplacian phi (p.t0 * t) (p.x0 • x) := by
      simp only [spatialLaplacian_apply, spatialDiv_apply, spatialGrad_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (fun τ y ↦ spatialPartial (scaleScalar3D p.phi0 p.t0 p.x0 phi) τ y j) =
          fun τ y ↦ (p.phi0⁻¹ * p.x0) * spatialPartial phi (p.t0 * τ) (p.x0 • y) j from
        funext fun τ ↦ funext fun y ↦ by
          rw [show scaleScalar3D p.phi0 p.t0 p.x0 phi =
              fun s z ↦ p.phi0⁻¹ * phi (p.t0 * s) (p.x0 • z) from
            funext fun _ ↦ funext fun _ ↦ div_eq_inv_mul _ _, spatialPartial_scale p.hx0.ne'],
        spatialPartial_scale (F := fun s z ↦ spatialPartial phi s z j) p.hx0.ne']; ring
    rw [hlap]; simp only [DimlessScalingParams.lam_sq, DimlessScalingParams.eta_eq,
      scaleScalar3D_apply]
    calc _ = p.eps0 / (p.eChg * p.n0) * (-(spatialLaplacian phi (p.t0 * t) (p.x0 • x))) := by
          field_simp [p.heChg.ne', p.heps0.ne', p.hkB.ne', p.hT0.ne',
            p.hn0.ne', p.hx0.ne', p.hphi0]
      _ = _ := hPoisSc
      _ = _ := by field_simp [p.heChg.ne', p.heps0.ne', p.hn0.ne']

/-- Low-Mach specialization (`ϑ_0 = u_0`, `M = u_0 / v_0`): dimensional `\eqref{1}` implies
`\eqref{5}` (`SolvesDimlessVlasovBGKPoisson3D`). -/
theorem nondimensionalization_lowMach (p : DimlessScalingParams) (hvU : p.vartheta0 = p.u0)
    {fE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ} {nE TE phi nuEE nI : ℝ → (Fin 3 → ℝ) → ℝ}
    {uE B : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hDim : SolvesDimVlasovBGKPoisson3D p.eChg p.mE p.eps0 p.kB fE nE uE TE phi B nuEE nI) :
    SolvesDimlessVlasovBGKPoisson3D p.machNumber p.lam p.eta p.omegaE p.kappa0
      (scaleDist3D p fE) (scaleScalar3D p.n0 p.t0 p.x0 nE) (scaleVec3D p.u0 p.t0 p.x0 uE)
      (scaleScalar3D p.T0 p.t0 p.x0 TE) (scaleScalar3D p.phi0 p.t0 p.x0 phi)
      (scaleVec3D p.B0 p.t0 p.x0 B) (scaleScalar3D p.nu0 p.t0 p.x0 nuEE)
      (scaleScalar3D p.n0 p.t0 p.x0 nI) := by
  rcases (solvesDimlessGeneral3D_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp
    (nondimensionalization_general p hDim) with ⟨hKin, hPois⟩
  rw [solvesDimlessVlasovBGKPoisson3D_iff]; refine ⟨fun t x v ↦ ?_, hPois⟩
  have h := hKin t x v; rw [hvU, ← DimlessScalingParams.machNumber_eq] at h; dsimp only at h ⊢
  rwa [show p.omegaE * p.machNumber = p.machNumber * p.omegaE by ring,
    show p.machNumber / p.kappa0 = 1 / p.kappa0 * p.machNumber by ring]

/-- Explicit smooth rotating Maxwellian counterexample showing that the literal sign `+` on the
Lorentz term in `\eqref{3}` fails on a true solution of `\eqref{1}` (satisfying all three
dimensional moment relations of lines 206--210) and repaired `\eqref{3}`. -/
theorem eq3_literal_sign_counterexample_formula :
    ∃ p : DimlessScalingParams, ∃ fE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ,
      ∃ nE TE phi nuEE nI : ℝ → (Fin 3 → ℝ) → ℝ, ∃ uE B : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ,
        (∀ t x, (∫ v : Fin 3 → ℝ, fE t x v) = nE t x ∧
          (∀ j : Fin 3, (∫ v : Fin 3 → ℝ, v j * fE t x v) = nE t x * uE t x j) ∧
          (p.mE / 2) * (∫ v : Fin 3 → ℝ, (∑ j : Fin 3, (v j - uE t x j) ^ 2) * fE t x v) =
            (3 : ℝ) / 2 * nE t x * p.kB * TE t x) ∧
        SolvesDimVlasovBGKPoisson3D p.eChg p.mE p.eps0 p.kB fE nE uE TE phi B nuEE nI ∧
        SolvesDimlessGeneral3D p.vartheta0 p.v0 p.lam p.eta p.omegaE p.kappa0 p.machNumber
          (scaleDist3D p fE) (scaleScalar3D p.n0 p.t0 p.x0 nE) (scaleScalar3D p.T0 p.t0 p.x0 TE)
          (scaleScalar3D p.phi0 p.t0 p.x0 phi) (scaleScalar3D p.nu0 p.t0 p.x0 nuEE)
          (scaleScalar3D p.n0 p.t0 p.x0 nI) (scaleVec3D p.u0 p.t0 p.x0 uE)
          (scaleVec3D p.B0 p.t0 p.x0 B) ∧
        ∃ t x v,
          (p.vartheta0 / p.v0) * deriv (fun τ ↦ scaleDist3D p fE τ x v) t +
            dotProduct v (spatialGrad (fun τ y ↦ scaleDist3D p fE τ y v) t x) -
            p.eta * dotProduct (-(spatialGrad (scaleScalar3D p.phi0 p.t0 p.x0 phi) t x))
              (velGrad (scaleDist3D p fE) t x v) +
            (p.vartheta0 / p.v0) * p.omegaE *
              dotProduct (crossProduct v (scaleVec3D p.B0 p.t0 p.x0 B t x))
                (velGrad (scaleDist3D p fE) t x v) ≠
          (1 / p.kappa0) * (p.vartheta0 / p.v0) * scaleScalar3D p.nu0 p.t0 p.x0 nuEE t x *
            (dimlessMaxwellian 3 p.machNumber (scaleScalar3D p.T0 p.t0 p.x0 TE t x)
              (scaleScalar3D p.n0 p.t0 p.x0 nE t x) (scaleVec3D p.u0 p.t0 p.x0 uE t x) v -
              scaleDist3D p fE t x v) := by
  let p : DimlessScalingParams := ⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    one_pos, one_pos, one_pos, one_pos, one_pos, one_pos, one_ne_zero, one_ne_zero,
    one_pos, one_pos, one_ne_zero, one_pos, one_pos, by norm_num⟩
  let B : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ := fun _ _ ↦ ![0, 0, 1]
  let uE : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ := fun t _ ↦ ![Real.cos t, Real.sin t, 0]
  let phi : ℝ → (Fin 3 → ℝ) → ℝ := fun _ _ ↦ 0
  let cst : ℝ → (Fin 3 → ℝ) → ℝ := fun _ _ ↦ 1
  let fE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun t x v ↦ dimMaxwellian 3 1 1 1 1 (uE t x) v
  have hf_eq : ∀ t x v, fE t x v = dimlessMaxwellian 3 1 1 1 (uE t x) v := fun t x v ↦ by
    dsimp only [fE]; rw [dimMaxwellian_eq_dimless]; norm_num
  have hMom : ∀ t x, (∫ v : Fin 3 → ℝ, fE t x v) = cst t x ∧
      (∀ j : Fin 3, (∫ v : Fin 3 → ℝ, v j * fE t x v) = cst t x * uE t x j) ∧
      (p.mE / 2) * (∫ v : Fin 3 → ℝ, (∑ j : Fin 3, (v j - uE t x j) ^ 2) * fE t x v) =
        (3 : ℝ) / 2 * cst t x * p.kB * cst t x := fun t x ↦
    ⟨integral_dimMaxwellian_eq one_pos one_pos 1 one_pos (uE t x),
      fun j ↦ integral_vel_mul_dimMaxwellian_eq one_pos one_pos 1 one_pos (uE t x) j,
      by simpa [p, cst] using integral_energy_dimMaxwellian_eq one_pos one_pos 1 one_pos (uE t x)⟩
  have hhv : ∀ t x v j, velGrad fE t x v j =
      -(v j - uE t x j) * dimlessMaxwellian 3 1 1 1 (uE t x) v := fun t x v j ↦ by
    rw [velGrad_apply, velPartial_apply,
      show (fun w ↦ fE t x w) = dimlessMaxwellian 3 1 1 1 (uE t x) from funext (hf_eq t x),
      ← velPartial_apply (fun τ y w ↦ dimlessMaxwellian 3 1 1 (cst τ y) (uE τ y) w) t x v j,
      velPartial_dimlessMaxwellian 1 one_ne_zero cst uE t x v j]; simp only [cst]; ring
  have hDim :
      SolvesDimVlasovBGKPoisson3D p.eChg p.mE p.eps0 p.kB fE cst uE cst phi B cst cst := by
    rw [solvesDimVlasovBGKPoisson3D_iff]; refine ⟨fun t x v ↦ ?_, fun t x ↦ ?_⟩
    · have hu : ∀ i : Fin 3, HasDerivAt (fun τ ↦ uE τ x i) (![-Real.sin t, Real.cos t, 0] i) t :=
        fun i ↦ by fin_cases i <;> [exact Real.hasDerivAt_cos t; exact Real.hasDerivAt_sin t;
          exact hasDerivAt_const t 0]
      have ht : deriv (fun τ ↦ fE τ x v) t =
          (-Real.sin t * (v 0 - Real.cos t) + Real.cos t * (v 1 - Real.sin t)) *
            dimlessMaxwellian 3 1 1 1 (uE t x) v := by
        rw [show (fun τ ↦ fE τ x v) = fun τ ↦ dimlessMaxwellian 3 1 1 1 (uE τ x) v from
          funext fun τ ↦ hf_eq τ x v,
          (hasDerivAt_dimlessMaxwellian_param 1 one_ne_zero (hasDerivAt_const t 1) hu v).deriv]
        simp [maxwellianBasisComb_apply, Fin.sum_univ_three, uE]; ring
      have hx : spatialGrad (fun τ y ↦ fE τ y v) t x = 0 := by
        ext j; simp [spatialGrad_apply, spatialPartial_apply, fE, uE]
      have hphi : spatialGrad phi t x = 0 := by
        ext j; simp [spatialGrad_apply, spatialPartial_apply, phi]
      have hcross : dotProduct (crossProduct v (B t x)) (velGrad fE t x v) =
          (-Real.sin t * (v 0 - Real.cos t) + Real.cos t * (v 1 - Real.sin t)) *
            dimlessMaxwellian 3 1 1 1 (uE t x) v := by
        simp_rw [dotProduct, Fin.sum_univ_three, hhv]; simp [cross_apply, B, uE]; ring
      dsimp only [p]; rw [ht, hx, hphi, neg_zero, zero_add, dotProduct_zero, add_zero, hcross]
      simp [fE, cst, hf_eq]
    · simp [p, spatialLaplacian_apply, spatialDiv_apply, spatialGrad_apply, spatialPartial_apply,
        fderiv_const_apply, phi, cst]
  have hRep := nondimensionalization_general p hDim
  refine ⟨p, fE, cst, cst, phi, cst, cst, uE, B, hMom, hDim, hRep, 0, 0, ![0, 1, 0],
    fun hFlip ↦ ?_⟩
  have hRep0 :=
    ((solvesDimlessGeneral3D_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hRep).1 0 0 ![0, 1, 0]
  simp only [DimlessScalingParams.vartheta0_eq, DimlessScalingParams.omegaE_eq,
    DimlessScalingParams.eta_eq, DimlessScalingParams.kappa0_eq,
    DimlessScalingParams.machNumber_eq, scaleScalar3D_apply, p, mul_one, one_mul,
    div_one, inv_one] at hRep0 hFlip
  have hzero : dotProduct (crossProduct ![0, 1, 0] (scaleVec3D p.B0 p.t0 p.x0 B 0 0))
      (velGrad (scaleDist3D p fE) 0 0 ![0, 1, 0]) = 0 := by
    linarith
  rw [show scaleDist3D p fE = fE from funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by
      simp [p, scaleDist3D_apply],
    show scaleVec3D p.B0 p.t0 p.x0 B 0 0 = B 0 0 by ext i; simp [p, scaleVec3D_apply],
    show dotProduct (crossProduct ![0, 1, 0] (B 0 0)) (velGrad fE 0 0 ![0, 1, 0]) =
      dimlessMaxwellian 3 1 1 1 (uE 0 0) ![0, 1, 0] by
      simp_rw [dotProduct, Fin.sum_univ_three, hhv]; simp [cross_apply, B, uE]] at hzero
  linarith [show 0 < dimlessMaxwellian 3 1 1 1 (uE 0 0) ![0, 1, 0] by
    rw [dimlessMaxwellian_apply, one_mul]
    exact Finset.prod_pos fun _ _ ↦ maxwellian1D_pos one_pos one_pos _ _]

end Nondimensionalization

end Papers.arxiv_2608_07197
