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

public import Papers.arxiv_2608_07197.AugmentedUniqueness
public import Papers.arxiv_2608_07197.FullyDiscrete
public import Papers.arxiv_2608_07197.MicroMacroEquivalence3D
public import Papers.arxiv_2608_07197.Nondimensionalization3D
public import Papers.arxiv_2608_07197.QuasiNeutralLimit3D
public import Papers.arxiv_2608_07197.SemiDiscrete

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section 4.3 Temperature Diagnostic and Intended-Domain Witnesses

Formalization of the Section 4.3 electron temperature diagnostic (`paper-arxiv.tex:1563-1568`) and
joint intended-domain non-vacuity witnesses across the continuous 3D, 1D-1V, Hilbert limit,
augmented limit, semi-discrete, and fully discrete `ZMod 3` systems of `arXiv:2608.07197` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `electronTemperature1D`, `electronTemperature1D_eq_const_of_zero`,
  `electronTemperature1D_nontrivial_witness`: Section 4.3 electron temperature diagnostic
  `T_e(x, t) = T_{e,0} + ⟨v^2 g_e⟩ / n_e` and non-equilibrium variation witness.
- `continuous3d_nontrivial_witness`, `continuous1d_nontrivial_witness`: non-constant smooth
  intended-domain solutions of the 3D and 1D-1V Vlasov--BGK--Poisson, micro--macro, reformulated
  Poisson, quasi-neutral, and augmented systems for all `M, λ, Ω_e, κ`.
- `hilbertLimit1D_lam_zero_witness`, `hilbertLimit1D_lam_ne_zero_witness`,
  `augmentedLimit1D_nontrivial_witness`: nontrivial limit-model solutions in both `λ = 0` and
  `λ ≠ 0` regimes.
- `semiDiscrete1D_nontrivial_witness`, `semiDiscreteAPLimit1D_nontrivial_witness`,
  `fullyDiscrete_zmod3_M_one_witness`, `fullyDiscrete_zmod3_M_zero_witness`: nontrivial
  semi-discrete and fully discrete `ZMod 3` AP / AP-post / IMEX witnesses.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07197

open KineticTransport NumericalAnalysis MeasureTheory Real
open scoped Matrix

/-! ### 1. Section 4.3 Electron Temperature Diagnostic -/

section TemperatureDiagnostic

/-- Section 4.3 electron temperature diagnostic (`paper-arxiv.tex:1563-1568`):
`T_e(x, t) = T0 + (1 / n_e(x, t)) * ∫ v, v^2 * g_e(t, x, v) dv`. -/
noncomputable def electronTemperature1D (T0 : ℝ) (nE : ℝ → ℝ → ℝ) (gE : ℝ → ℝ → ℝ → ℝ)
    (t x : ℝ) : ℝ :=
  T0 + (∫ v : ℝ, v ^ 2 * gE t x v) / nE t x

theorem electronTemperature1D_def (T0 : ℝ) (nE : ℝ → ℝ → ℝ) (gE : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    electronTemperature1D T0 nE gE t = fun x ↦ T0 + (∫ v : ℝ, v ^ 2 * gE t x v) / nE t x :=
  funext fun _ ↦ by rw [electronTemperature1D]

@[simp, grind =]
theorem electronTemperature1D_apply (T0 : ℝ) (nE : ℝ → ℝ → ℝ) (gE : ℝ → ℝ → ℝ → ℝ) (t x : ℝ) :
    electronTemperature1D T0 nE gE t x = T0 + (∫ v : ℝ, v ^ 2 * gE t x v) / nE t x := by
  rw [electronTemperature1D]

/-- When the microscopic perturbation vanishes, `electronTemperature1D` reduces to the equilibrium
temperature `T0`. -/
theorem electronTemperature1D_eq_const_of_zero {T0 : ℝ} {nE : ℝ → ℝ → ℝ} {gE : ℝ → ℝ → ℝ → ℝ}
    {t x : ℝ} (hg : ∀ v : ℝ, gE t x v = 0) :
    electronTemperature1D T0 nE gE t x = T0 := by
  simp [electronTemperature1D_apply, hg]

/-- Non-equilibrium electron temperature witness: with zero-moment profile
`g_e(t, x, v) = (2 + sin x)((v^2 - 1) M_{1,0,1}(v))` and positive density `n_e(t, x) = 2 + cos x`,
`HasZeroMoments1D g_e` holds and `electronTemperature1D` varies strictly in `x`. -/
theorem electronTemperature1D_nontrivial_witness (T0 : ℝ) :
    let nE : ℝ → ℝ → ℝ := fun _ x ↦ 2 + Real.cos x
    let gE : ℝ → ℝ → ℝ → ℝ := fun _ x v ↦ (2 + Real.sin x) * ((v ^ 2 - 1) * maxwellian1D 1 0 1 v)
    HasZeroMoments1D gE ∧
      (∀ t x, 0 < nE t x ∧
        electronTemperature1D T0 nE gE t x = T0 + 2 * (2 + Real.sin x) / (2 + Real.cos x)) ∧
      electronTemperature1D T0 nE gE 0 0 ≠ electronTemperature1D T0 nE gE 0 (Real.pi / 2) := by
  intro nE gE
  let φ : ℝ → ℝ := fun v ↦ (v ^ 2 - 1) * maxwellian1D 1 0 1 v
  have hφ0 : Integrable φ volume :=
    ((integrable_pow_mul_maxwellian1D 1 0 zero_lt_one 2).sub
      (integrable_maxwellian1D 1 0 zero_lt_one)).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only [φ, Pi.sub_apply]; ring)
  have hφ1 : Integrable (fun w ↦ w * φ w) volume :=
    ((integrable_pow_mul_maxwellian1D 1 0 zero_lt_one 3).sub
      ((integrable_pow_mul_maxwellian1D 1 0 zero_lt_one 1).congr
        (Filter.Eventually.of_forall fun _ ↦ by simp only [pow_one]; rfl))).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only [φ, Pi.sub_apply]; ring)
  have hw := maxwellianProj1D_microProfile_witness zero_lt_one zero_lt_one 0
  simp only [sub_zero, mul_one, one_pow] at hw
  have hmom := (maxwellianProj1D_eq_zero_iff_moments zero_lt_one zero_lt_one 0 hφ0 hφ1).mp hw.1
  have hzm : HasZeroMoments1D gE := (hasZeroMoments1D_iff gE).mpr ⟨fun t x ↦ by
    rw [show (fun v ↦ gE t x v) = fun v ↦ (2 + Real.sin x) * φ v from rfl,
      integral_const_mul, hmom.1, mul_zero], fun t x ↦ by
    rw [show (fun v ↦ v * gE t x v) = fun v ↦ (2 + Real.sin x) * (v * φ v) from
      funext fun _ ↦ by dsimp only [gE, φ]; ring, integral_const_mul, hmom.2, mul_zero]⟩
  have hform : ∀ t x, 0 < nE t x ∧
      electronTemperature1D T0 nE gE t x = T0 + 2 * (2 + Real.sin x) / (2 + Real.cos x) :=
    fun t x ↦ ⟨by dsimp only [nE]; linarith [Real.neg_one_le_cos x], by
      rw [electronTemperature1D_apply,
        show (fun v ↦ v ^ 2 * gE t x v) = fun v ↦ (2 + Real.sin x) * (v ^ 2 * φ v) from
          funext fun _ ↦ by dsimp only [gE, φ]; ring, integral_const_mul, hw.2.2.1]
      dsimp only [nE]; ring⟩
  refine ⟨hzm, hform, fun hEq ↦ ?_⟩
  have h0 := (hform 0 0).2
  have h1 := (hform 0 (Real.pi / 2)).2
  rw [h0, h1, Real.sin_zero, Real.cos_zero, Real.sin_pi_div_two, Real.cos_pi_div_two] at hEq
  linarith

end TemperatureDiagnostic

/-! ### 2. Continuous Calculus Helpers for Nontrivial Trigonometric-Exponential Profiles -/

section ProfileCalculus

private lemma hasDerivAt_exp_cos (x : ℝ) :
    HasDerivAt (fun y ↦ Real.exp (Real.cos y)) (-Real.sin x * Real.exp (Real.cos x)) x := by
  simpa only [mul_comm] using (Real.hasDerivAt_cos x).exp

private lemma hasDerivAt_exp_neg_cos (x : ℝ) :
    HasDerivAt (fun y ↦ Real.exp (-Real.cos y)) (Real.sin x * Real.exp (-Real.cos x)) x := by
  have h := (Real.hasDerivAt_cos x).neg.exp
  convert h using 1; dsimp only [Pi.neg_apply]; ring

private lemma hasDerivAt_exp_neg_two_cos (x : ℝ) :
    HasDerivAt (fun y ↦ Real.exp (-2 * Real.cos y))
      (2 * Real.sin x * Real.exp (-2 * Real.cos x)) x := by
  have h := ((Real.hasDerivAt_cos x).const_mul (-2 : ℝ)).exp
  convert h using 1; ring

private lemma deriv_cos_eq (x : ℝ) : deriv Real.cos x = -Real.sin x :=
  (Real.hasDerivAt_cos x).deriv

private lemma deriv2_cos_eq (x : ℝ) : deriv (deriv Real.cos) x = -Real.cos x := by
  rw [show deriv Real.cos = fun y ↦ -Real.sin y from funext deriv_cos_eq]
  exact (Real.hasDerivAt_sin x).neg.deriv

private lemma deriv_exp_cos_eq (x : ℝ) :
    deriv (fun y ↦ Real.exp (Real.cos y)) x = -Real.sin x * Real.exp (Real.cos x) :=
  (hasDerivAt_exp_cos x).deriv

private lemma deriv_exp_neg_cos_eq (x : ℝ) :
    deriv (fun y ↦ Real.exp (-Real.cos y)) x = Real.sin x * Real.exp (-Real.cos x) :=
  (hasDerivAt_exp_neg_cos x).deriv

private lemma spatialPartial_coord0_of_hasDerivAt {F : ℝ → ℝ} {F' : ℝ → ℝ}
    (hF : ∀ s, HasDerivAt F (F' s) s) (t : ℝ) (x : Fin 3 → ℝ) (j : Fin 3) :
    spatialPartial (fun _ y ↦ F (y 0)) t x j = if j = 0 then F' (x 0) else 0 := by
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0
  have hf : HasFDerivAt (fun y ↦ F (y 0)) (F' (x 0) • p0) x :=
    (hF (x 0)).comp_hasFDerivAt x p0.hasFDerivAt
  rw [spatialPartial_apply, hf.fderiv]
  simp [p0, Pi.single_apply, eq_comm]

private lemma spatialDiv_coord0_of_hasDerivAt {F : ℝ → ℝ} {F' : ℝ → ℝ}
    (hF : ∀ s, HasDerivAt F (F' s) s) (t : ℝ) (x : Fin 3 → ℝ) :
    spatialDiv (fun _ y j ↦ if j = 0 then F (y 0) else 0) t x = F' (x 0) := by
  have h0 : spatialPartial (fun _ y ↦ if (0 : Fin 3) = 0 then F (y 0) else 0) t x 0 =
      F' (x 0) := by
    simpa only [↓reduceIte] using spatialPartial_coord0_of_hasDerivAt hF t x 0
  have h1 : spatialPartial (fun _ y ↦ if (1 : Fin 3) = 0 then F (y 0) else 0) t x 1 = 0 := by
    have hne : (1 : Fin 3) ≠ 0 := by decide
    simp [hne]
  have h2 : spatialPartial (fun _ y ↦ if (2 : Fin 3) = 0 then F (y 0) else 0) t x 2 = 0 := by
    have hne : (2 : Fin 3) ≠ 0 := by decide
    simp [hne]
  rw [spatialDiv_apply, Fin.sum_univ_three]
  rw [h0, h1, h2]; ring

end ProfileCalculus

/-! ### 3. Continuous 3D, 1D-1V, Hilbert Limit, and Augmented Limit Witnesses -/

section ContinuousWitnesses

/-- Joint non-vacuity witness on `ℝ³ × ℝ³`: for all `(M, λ, Ω_e, κ)`, a spatially varying
electron density `n_e = exp(cos(x₀))`, nontrivial potential `φ = cos(x₀)`, nonzero parallel
velocity `u_e = (0, 0, 1)`, nonzero magnetic field `B = (0, 0, 1)`, and stationary ion background
`n_i = exp(cos(x₀)) + λ^2 cos(x₀)` jointly satisfy `HasZeroMoments3D`,
`SolvesDimlessVlasovBGKPoisson3D`, `SolvesMicroMacro3D`, `InitialPoissonCompat3D`,
`ReformulatedPoisson3D`, and `QuasiNeutralElliptic3D` (as well as the regularity predicates of
`microMacro3D_implies_wave_and_reformulatedPoisson`). -/
theorem continuous3d_nontrivial_witness (M lam OmegaE kappa : ℝ) :
    ∃ nE phi nuEE nI : ℝ → (Fin 3 → ℝ) → ℝ, ∃ uE B : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ,
      ∃ gE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ,
      let fE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ :=
        fun τ y v ↦ dimlessMaxwellian 3 M 1 (nE τ y) (uE τ y) v + gE τ y v
      (∀ t x, 0 < nE t x) ∧
      (∃ t x₁ x₂, nE t x₁ ≠ nE t x₂ ∧ phi t x₁ ≠ phi t x₂) ∧
      (∀ t x, uE t x ≠ 0 ∧ B t x ≠ 0) ∧
      HasZeroMoments3D gE ∧
      SolvesDimlessVlasovBGKPoisson3D M lam 1 OmegaE kappa fE nE uE (fun _ _ ↦ 1) phi B nuEE nI ∧
      SolvesMicroMacro3D M lam 1 OmegaE kappa 1 nE uE gE phi B nuEE nI ∧
      InitialPoissonCompat3D lam 1 nI nE phi uE ∧
      ReformulatedPoisson3D M lam 1 OmegaE 1 nE uE gE phi B ∧
      QuasiNeutralElliptic3D M 1 OmegaE 1 nE uE gE phi B := by
  let nE : ℝ → (Fin 3 → ℝ) → ℝ := fun _ x ↦ Real.exp (Real.cos (x 0))
  let u0 : Fin 3 → ℝ := ![0, 0, 1]
  let uE : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ := fun _ _ ↦ u0
  let B : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ := fun _ _ ↦ u0
  let phi : ℝ → (Fin 3 → ℝ) → ℝ := fun _ x ↦ Real.cos (x 0)
  let gE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun _ _ _ ↦ 0
  let nuEE : ℝ → (Fin 3 → ℝ) → ℝ := fun _ _ ↦ 1
  let nI : ℝ → (Fin 3 → ℝ) → ℝ := fun _ x ↦ Real.exp (Real.cos (x 0)) + lam ^ 2 * Real.cos (x 0)
  let me : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ :=
    fun τ y w ↦ dimlessMaxwellian 3 M 1 (nE τ y) (uE τ y) w
  have hdn : ∀ t x j, spatialPartial nE t x j =
      if j = 0 then -Real.sin (x 0) * Real.exp (Real.cos (x 0)) else 0 :=
    spatialPartial_coord0_of_hasDerivAt hasDerivAt_exp_cos
  have hdphi : ∀ t x j, spatialPartial phi t x j = if j = 0 then -Real.sin (x 0) else 0 :=
    spatialPartial_coord0_of_hasDerivAt Real.hasDerivAt_cos
  have hlapPhi : ∀ t x, spatialLaplacian phi t x = -Real.cos (x 0) := fun t x ↦ by
    rw [spatialLaplacian_apply]
    have hsg : spatialGrad phi = fun _ y j ↦ if j = 0 then -Real.sin (y 0) else 0 := by
      ext τ y j; rw [spatialGrad_apply, hdphi]
    rw [hsg]
    exact spatialDiv_coord0_of_hasDerivAt (fun s ↦ (Real.hasDerivAt_sin s).neg) t x
  have hd2 : ∀ s, HasDerivAt (fun y ↦ -Real.sin y * Real.exp (Real.cos y))
      ((-Real.cos s + (Real.sin s) ^ 2) * Real.exp (Real.cos s)) s := fun s ↦ by
    have h := (Real.hasDerivAt_sin s).neg.fun_mul (hasDerivAt_exp_cos s)
    convert h using 1; simp only [Pi.neg_apply]; ring
  have hlapN : ∀ t x, spatialLaplacian nE t x =
      (-Real.cos (x 0) + (Real.sin (x 0)) ^ 2) * Real.exp (Real.cos (x 0)) := fun t x ↦ by
    rw [spatialLaplacian_apply]
    have hsg : spatialGrad nE =
        fun _ y j ↦ if j = 0 then -Real.sin (y 0) * Real.exp (Real.cos (y 0)) else 0 := by
      ext τ y j; rw [spatialGrad_apply, hdn]
    rw [hsg]
    exact spatialDiv_coord0_of_hasDerivAt hd2 t x
  have hPoisson : ∀ t x, -(lam ^ 2 * 1 * spatialLaplacian phi t x) = nI t x - nE t x := fun t x ↦ by
    rw [hlapPhi t x]; dsimp only [nI, nE]; ring
  have hdivFlux : ∀ (c : Fin 3 → ℝ) (t : ℝ) (x : Fin 3 → ℝ),
      spatialDiv (fun τ y j ↦ nE τ y * c j) t x =
        (-Real.sin (x 0) * Real.exp (Real.cos (x 0))) * c 0 := fun c t x ↦ by
    simp only [spatialDiv_apply]
    have hpart : ∀ j : Fin 3, spatialPartial (fun τ y ↦ nE τ y * c j) t x j =
        c j * spatialPartial nE t x j := fun j ↦ by
      rw [spatialPartial_apply, spatialPartial_apply]
      have hdnE : DifferentiableAt ℝ (nE t) x := by
        let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0
        have hd := (hasDerivAt_exp_cos (x 0)).comp_hasFDerivAt x p0.hasFDerivAt
        change HasFDerivAt (nE t) _ x at hd
        exact hd.differentiableAt
      rw [show (fun y ↦ nE t y * c j) = fun y ↦ c j * nE t y from funext fun _ ↦ mul_comm _ _,
        (hdnE.hasFDerivAt.const_mul (c j)).fderiv]
      simp [smul_eq_mul]
    simp_rw [hpart, hdn]; simp [mul_comm]
  have hdivNU : ∀ t x, spatialDiv (fun τ y j ↦ nE τ y * uE τ y j) t x = 0 := fun t x ↦ by
    rw [hdivFlux u0 t x]; simp [u0]
  have htensNU : ∀ t x i,
      tensorDiv (fun τ y a b ↦ nE τ y * uE τ y a * uE τ y b) t x i = 0 := fun t x i ↦ by
    rw [tensorDiv_apply, ← spatialDiv_apply]
    have heq : (fun τ y j ↦ nE τ y * uE τ y i * uE τ y j) =
        fun τ y j ↦ nE τ y * ((u0 i) • u0) j := funext fun τ ↦ funext fun y ↦ funext fun j ↦ by
      simp only [uE, Pi.smul_apply, smul_eq_mul]; ring
    rw [heq, hdivFlux ((u0 i) • u0) t x]
    simp [u0]
  have hdtensNU : ∀ t x,
      doubleTensorDiv (fun τ y a b ↦ nE τ y * uE τ y a * uE τ y b) t x = 0 := fun t x ↦ by
    rw [doubleTensorDiv_apply, spatialDiv_apply]
    simp_rw [show (fun τ y ↦ tensorDiv (fun s z a b ↦ nE s z * uE s z a * uE s z b) τ y) =
        fun _ _ _ ↦ (0 : ℝ) from funext fun τ ↦ funext fun y ↦ funext (htensNU τ y)]
    simp [spatialPartial_apply]
  have hcrossU : ∀ t x, crossProduct (uE t x) (B t x) = 0 := fun t x ↦ by
    ext i; fin_cases i <;> simp [uE, B, u0]
  have hvelM : ∀ t x w j, velPartial me t x w j = -(w j - M * u0 j) * me t x w := fun t x w j ↦ by
    rw [velPartial_dimlessMaxwellian M one_ne_zero nE uE t x w j]
    dsimp only [me, uE]; rw [div_one]
  have hcrossVelM : ∀ t x w,
      dotProduct (crossProduct w (B t x)) (velGrad me t x w) = 0 := fun t x w ↦ by
    simp only [dotProduct, velGrad_apply, Fin.sum_univ_three, hvelM, B, u0, cross_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hmeFactor : ∀ τ y w,
      me τ y w = nE τ y * dimlessMaxwellian 3 M 1 1 u0 w := fun τ y w ↦ by
    simp [me, uE, dimlessMaxwellian_apply]
  have hspM : ∀ t x w j, spatialPartial (fun τ y ↦ me τ y w) t x j =
      if j = 0 then -Real.sin (x 0) * me t x w else 0 := fun t x w j ↦ by
    have heq : (fun y ↦ me t y w) = fun y ↦ Real.exp (Real.cos (y 0)) *
        dimlessMaxwellian 3 M 1 1 u0 w := funext fun y ↦ hmeFactor t y w
    rw [spatialPartial_apply, show (fun y ↦ me t y w) = _ from heq]
    have hsp := spatialPartial_coord0_of_hasDerivAt (fun s ↦ (hasDerivAt_exp_cos s).mul_const
      (dimlessMaxwellian 3 M 1 1 u0 w)) t x j
    rw [spatialPartial_apply] at hsp; rw [hsp]; split_ifs
    · rw [hmeFactor t x w]; dsimp only [nE]; ring
    · rfl
  have htransM : ∀ t x w, dotProduct w (spatialGrad (fun τ y ↦ me τ y w) t x) -
      OmegaE * M * dotProduct (crossProduct w (B t x)) (velGrad me t x w) =
      -Real.sin (x 0) * (w 0 * me t x w) := fun t x w ↦ by
    rw [hcrossVelM, mul_zero, sub_zero, dotProduct, Fin.sum_univ_three,
      spatialGrad_apply, spatialGrad_apply, spatialGrad_apply, hspM, hspM, hspM]
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    simp only [Fin.isValue, ↓reduceIte, h10, h20]
    ring
  have hprojPerpM : ∀ t x v, maxwellianProjPerpMD 3 M 1 (nE t x) (uE t x)
      (fun w ↦ -Real.sin (x 0) * (w 0 * me t x w)) v = 0 := fun t x v ↦ by
    rw [maxwellianProjPerpMD_apply, maxwellianProjMD_apply]
    have h0 : (∫ w : Fin 3 → ℝ, -Real.sin (x 0) * (w 0 * me t x w)) = 0 := by
      rw [integral_const_mul, integral_vel_mul_dimlessMaxwellian_eq M one_pos]
      simp [uE, u0]
    have h1 : ∀ j : Fin 3, (∫ w : Fin 3 → ℝ, (w j - M * uE t x j) *
        (-Real.sin (x 0) * (w 0 * me t x w))) =
        if j = 0 then -Real.sin (x 0) * nE t x else 0 := fun j ↦ by
      have heq : (fun w : Fin 3 → ℝ ↦ (w j - M * uE t x j) *
            (-Real.sin (x 0) * (w 0 * me t x w))) =
          fun w ↦ -Real.sin (x 0) * ((w j - M * u0 j) * (w 0 - M * u0 0) *
            dimlessMaxwellian 3 M 1 (nE t x) u0 w) := funext fun w ↦ by
        simp [me, uE, u0]; ring
      rw [heq, integral_const_mul, integral_sub_mul_sub_dimlessMaxwellian M one_pos]
      split_ifs <;> simp
    simp_rw [h0, h1, dotProduct, Fin.sum_univ_three]
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    simp only [Fin.isValue, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ↓reduceIte, h10, h20,
      mul_zero, add_zero, zero_add, div_one, one_mul]
    have hne : nE t x ≠ 0 := (Real.exp_pos _).ne'
    dsimp only [me, uE]; field_simp [hne]; simp [u0]
  have hdivNGradPhi : ∀ t x, spatialDiv (fun τ y j ↦ 1 * nE τ y * spatialPartial phi τ y j) t x =
      (-Real.cos (x 0) + (Real.sin (x 0)) ^ 2) * Real.exp (Real.cos (x 0)) := fun t x ↦ by
    have h1 : (fun τ y j ↦ 1 * nE τ y * spatialPartial phi τ y j) =
        fun _ y j ↦ if j = 0 then -Real.sin (y 0) * Real.exp (Real.cos (y 0)) else 0 :=
      funext fun _ ↦ funext fun y ↦ funext fun j ↦ by
        rw [hdphi]; split_ifs <;> simp [nE, mul_comm]
    rw [h1]
    exact spatialDiv_coord0_of_hasDerivAt hd2 t x
  have hRef : ReformulatedPoisson3D M lam 1 OmegaE 1 nE uE gE phi B := by
    rw [reformulatedPoisson3D_iff]
    intro t x
    have hdt2 : spatialLaplacian (fun τ y ↦ deriv (deriv (fun s ↦ phi s y)) τ) t x = 0 := by
      simp [phi, deriv_const', spatialLaplacian_apply, spatialDiv_apply, spatialGrad_apply,
        spatialPartial_apply]
    have hg2 : doubleTensorDiv (fun τ y a b ↦ ∫ v : Fin 3 → ℝ, v a * v b * gE τ y v) t x = 0 := by
      simp [gE, doubleTensorDiv_apply, spatialDiv_apply, tensorDiv_apply, spatialPartial_apply]
    have hcr : spatialDiv (fun τ y j ↦ nE τ y * crossProduct (uE τ y) (B τ y) j) t x = 0 := by
      simp_rw [hcrossU]
      simp [spatialDiv_apply, spatialPartial_apply]
    rw [hdivNGradPhi, hdt2, hdtensNU, hlapN, hcr, hg2]; ring
  refine ⟨nE, phi, nuEE, nI, uE, B, gE, ?_, ⟨0, 0, ![Real.pi / 2, 0, 0], ?_, ?_⟩,
    fun t x ↦ ⟨?_, ?_⟩, (hasZeroMoments3D_iff gE).mpr ⟨fun _ _ ↦ by simp [gE], fun _ _ _ ↦ by
      simp [gE]⟩, ?_, ?_, ?_, hRef, ?_⟩
  · intro _ x; exact Real.exp_pos _
  · simp [nE]
  · simp [phi]
  · intro h; have h2 := congrFun h 2; simp [uE, u0] at h2
  · intro h; have h2 := congrFun h 2; simp [B, u0] at h2
  · rw [solvesDimlessVlasovBGKPoisson3D_iff]
    refine ⟨fun t x v ↦ ?_, hPoisson⟩
    dsimp only
    have hdtf : deriv (fun τ ↦ me τ x v + gE τ x v) t = 0 := by simp [me, gE, nE, uE]
    have hdx : (fun τ y ↦ me τ y v + gE τ y v) = fun τ y ↦ me τ y v :=
      funext fun _ ↦ funext fun _ ↦ by simp [gE]
    have hvel : velGrad (fun τ y w ↦ me τ y w + gE τ y w) t x v = velGrad me t x v := by
      ext j; simp [gE]
    rw [hdtf, hdx, hvel, mul_zero, zero_add]
    have h1 : dotProduct v (spatialGrad (fun τ y ↦ me τ y v) t x) =
        -Real.sin (x 0) * (v 0 * me t x v) := by
      rw [dotProduct, Fin.sum_univ_three, spatialGrad_apply, spatialGrad_apply, spatialGrad_apply,
        hspM, hspM, hspM]
      have h10 : (1 : Fin 3) ≠ 0 := by decide
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      simp only [Fin.isValue, ↓reduceIte, h10, h20]
      ring
    have h2 : dotProduct (-(spatialGrad phi t x)) (velGrad me t x v) =
        -Real.sin (x 0) * (v 0 * me t x v) := by
      rw [dotProduct, Fin.sum_univ_three]
      simp only [Pi.neg_apply, spatialGrad_apply, velGrad_apply]
      rw [hdphi, hdphi, hdphi, hvelM, hvelM, hvelM]
      have h10 : (1 : Fin 3) ≠ 0 := by decide
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      simp only [Fin.isValue, ↓reduceIte, h10, h20]
      simp [u0]
    rw [h1, h2, hcrossVelM]
    simp [me, nE, uE, gE]
  · rw [solvesMicroMacro3D_iff]
    refine ⟨fun t x ↦ ?_, fun t x i ↦ ?_, fun t x v ↦ ?_, hPoisson⟩
    · simp only [nE, deriv_const', zero_add, hdivNU]
    · simp only [nE, uE, gE, deriv_const', zero_add, htensNU, mul_zero, hcrossU, Pi.zero_apply,
        integral_zero]
      rw [hdn, hdphi]
      have hgdiv : tensorDiv (fun _ _ _ _ ↦ (0 : ℝ)) t x i = 0 := by
        simp [tensorDiv_apply, spatialPartial_apply]
      rw [hgdiv]; split_ifs <;> ring
    · dsimp only
      have htg : (fun w ↦ dotProduct w (spatialGrad (fun τ y ↦ gE τ y w) t x) -
          OmegaE * M * dotProduct (crossProduct w (B t x)) (velGrad gE t x w)) = 0 :=
        funext fun w ↦ by simp [gE, dotProduct]
      have hp0 : maxwellianProjPerpMD 3 M 1 (nE t x) (uE t x) 0 v = 0 := by
        simp [maxwellianProjPerpMD_apply, maxwellianProjMD_apply]
      have hdg : deriv (fun τ ↦ gE τ x v) t = 0 := by simp [gE]
      have hvg : velGrad gE t x v = 0 := by ext j; simp [gE]
      rw [hdg, htg, hp0, hvg]
      have htr : (fun w ↦ dotProduct w (spatialGrad (fun τ y ↦ me τ y w) t x) -
          OmegaE * M * dotProduct (crossProduct w (B t x)) (velGrad me t x w)) =
          fun w ↦ -Real.sin (x 0) * (w 0 * me t x w) := funext (htransM t x)
      rw [htr, hprojPerpM t x v]; simp [gE]
  · rw [initialPoissonCompat3D_iff]
    refine ⟨fun x ↦ hPoisson 0 x, fun x ↦ ?_⟩
    rw [hdivNU 0 x]; simp [phi, deriv_const', spatialLaplacian_apply, spatialDiv_apply,
      spatialGrad_apply, spatialPartial_apply]
  · rw [quasiNeutralElliptic3D_iff, reformulatedPoisson3D_iff]
    intro t x
    have hdt2 : spatialLaplacian (fun τ y ↦ deriv (deriv (fun s ↦ phi s y)) τ) t x = 0 := by
      simp [phi, deriv_const', spatialLaplacian_apply, spatialDiv_apply, spatialGrad_apply,
        spatialPartial_apply]
    have hg2 : doubleTensorDiv (fun τ y a b ↦ ∫ v : Fin 3 → ℝ, v a * v b * gE τ y v) t x = 0 := by
      simp [gE, doubleTensorDiv_apply, spatialDiv_apply, tensorDiv_apply, spatialPartial_apply]
    have hcr : spatialDiv (fun τ y j ↦ nE τ y * crossProduct (uE τ y) (B τ y) j) t x = 0 := by
      simp_rw [hcrossU]
      simp [spatialDiv_apply, spatialPartial_apply]
    rw [hdivNGradPhi, hdt2, hdtensNU, hlapN, hcr, hg2]; ring

/-- Joint non-vacuity witness on `ℝ × ℝ`: for all `(M, λ, κ)`, a spatially varying positive
density `n_e = exp(cos x)`, potential `φ = cos x`, stationary ion density
`n_i = exp(cos x) + λ^2 cos x`, and `u_e = 0, L = 0, g_e = 0` jointly satisfy `HasZeroMoments1D`,
`SolvesMicroMacro1D`, and `SolvesAugmentedMicroMacro1D`. -/
theorem continuous1d_nontrivial_witness (M lam kappa : ℝ) :
    ∃ nE uE L phi nuEE : ℝ → ℝ → ℝ, ∃ gE : ℝ → ℝ → ℝ → ℝ, ∃ nI : ℝ → ℝ,
      (∀ t x, 0 < nE t x) ∧
      (∃ t x₁ x₂, nE t x₁ ≠ nE t x₂ ∧ phi t x₁ ≠ phi t x₂) ∧
      HasZeroMoments1D gE ∧
      SolvesMicroMacro1D M lam 1 kappa 1 nE uE phi gE nuEE nI ∧
      SolvesAugmentedMicroMacro1D M lam 1 kappa 1 nE uE L phi gE nuEE nI := by
  let nE : ℝ → ℝ → ℝ := fun _ x ↦ Real.exp (Real.cos x)
  let uE : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let L : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let phi : ℝ → ℝ → ℝ := fun _ x ↦ Real.cos x
  let gE : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
  let nuEE : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let nI : ℝ → ℝ := fun x ↦ Real.exp (Real.cos x) + lam ^ 2 * Real.cos x
  have hCounter := eq_aug3_0_literal_sign_counterexample lam
  refine ⟨nE, uE, L, phi, nuEE, gE, nI, fun t x ↦ (hCounter.1 t x).2,
    ⟨0, 0, Real.pi / 2, by simp [nE], by simp [phi]⟩,
    (hasZeroMoments1D_iff gE).mpr ⟨fun _ _ ↦ by simp [gE], fun _ _ ↦ by simp [gE]⟩, ?_,
    hCounter.2.1 M kappa⟩
  rw [solvesMicroMacro1D_iff]
  refine ⟨fun _ _ ↦ by simp [nE, uE], fun t x ↦ ?_, fun t x v ↦ ?_, fun t x ↦ ?_⟩
  · simp [nE, uE, phi, gE]
  · simp only [gE, uE, deriv_const', mul_zero, add_zero]
    have hproj_fn : ∀ w, w * deriv (fun y ↦ maxwellian1D (nE t y) 0 1 w) x =
        (-Real.sin x) * (w * maxwellian1D (nE t x) 0 1 w) := fun w ↦ by
      have hm := hasDerivAt_maxwellian1D_param (hasDerivAt_exp_cos x)
        (hasDerivAt_const x (0 : ℝ)) one_ne_zero w
      rw [hm.deriv]; simp only [zero_mul, add_zero, maxwellian1D_apply]
      dsimp only [nE]; ring
    have h0 : maxwellianProjPerp1D (nE t x) 0 1 (fun w ↦ w * (0 +
        deriv (fun y ↦ maxwellian1D (nE t y) 0 1 w) x)) v = 0 := by
      rw [show (fun w ↦ w * (0 + deriv (fun y ↦ maxwellian1D (nE t y) 0 1 w) x)) =
          fun w ↦ (-Real.sin x) * (w * maxwellian1D (nE t x) 0 1 w) from
        funext fun w ↦ by rw [zero_add, hproj_fn w]]
      rw [maxwellianProjPerp1D_smul, maxwellianProjPerp1D_apply,
        maxwellianProj1D_mul_self (Real.exp_pos (Real.cos x)).ne' 0 one_pos v, sub_self, mul_zero]
    rw [h0]; ring
  · rw [show phi t = Real.cos from rfl, deriv2_cos_eq x]
    dsimp only [nI, nE]; ring

/-- Non-degenerate quasi-neutral (`λ = 0`) witness for `SolvesHilbertLimit1D` with spatially
varying positive density `n_0 = exp(cos x)`, nonzero velocity `u_0 = exp(-cos x)`, potential
`φ_0 = cos x`, `n_1 = 0`, and first-order multiplier potential `φ_1 = (1 / 2) exp(-2 cos x)`. -/
theorem hilbertLimit1D_lam_zero_witness :
    ∃ nI : ℝ → ℝ, ∃ n0 u0 phi0 n1 phi1 : ℝ → ℝ → ℝ, ∃ gE : ℝ → ℝ → ℝ → ℝ,
      (∀ t x, 0 < n0 t x) ∧
      (∃ t x₁ x₂, n0 t x₁ ≠ n0 t x₂ ∧ u0 t x₁ ≠ u0 t x₂ ∧ phi0 t x₁ ≠ phi0 t x₂ ∧
        phi1 t x₁ ≠ phi1 t x₂) ∧
      (∀ t x, u0 t x ≠ 0) ∧
      SolvesHilbertLimit1D 0 1 1 nI n0 u0 phi0 n1 phi1 gE := by
  let nI : ℝ → ℝ := fun x ↦ Real.exp (Real.cos x)
  let n0 : ℝ → ℝ → ℝ := fun _ x ↦ Real.exp (Real.cos x)
  let u0 : ℝ → ℝ → ℝ := fun _ x ↦ Real.exp (-Real.cos x)
  let phi0 : ℝ → ℝ → ℝ := fun _ x ↦ Real.cos x
  let n1 : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let phi1 : ℝ → ℝ → ℝ := fun _ x ↦ (1 / 2 : ℝ) * Real.exp (-2 * Real.cos x)
  let gE : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
  refine ⟨nI, n0, u0, phi0, n1, phi1, gE, fun _ _ ↦ Real.exp_pos _,
    ⟨0, 0, Real.pi / 2, by simp [n0], by simp [u0], by simp [phi0], by simp [phi1]⟩,
    fun _ _ ↦ (Real.exp_pos _).ne', ?_⟩
  rw [solvesHilbertLimit1D_iff]
  refine ⟨fun t x ↦ ?_, fun t x ↦ ?_, fun t x ↦ ?_, fun _ _ _ ↦ rfl, fun _ _ ↦ by simp [nI, n0],
    fun _ _ ↦ by simp [n1]⟩
  · have hprod : (fun y ↦ n0 t y * u0 t y) = fun _ ↦ 1 := funext fun y ↦ by
      dsimp only [n0, u0]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    simp [n0, hprod]
  · simp only [one_mul]
    rw [show n0 t = fun y ↦ Real.exp (Real.cos y) from rfl,
      show phi0 t = Real.cos from rfl, deriv_exp_cos_eq x, deriv_cos_eq x]
    dsimp only [n0]; ring
  · have hflx : (fun y ↦ n0 t y * u0 t y ^ 2) = fun y ↦ Real.exp (-Real.cos y) :=
      funext fun y ↦ by dsimp only [n0, u0]; rw [sq, ← mul_assoc, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, one_mul]
    have hdphi1 : deriv (phi1 t) x = Real.sin x * Real.exp (-2 * Real.cos x) := by
      have h := (hasDerivAt_exp_neg_two_cos x).const_mul (1 / 2 : ℝ)
      convert h.deriv using 1; ring
    simp only [n0, u0, n1, deriv_const', zero_add, mul_zero, zero_mul, sub_zero, one_mul]
    rw [hflx, deriv_exp_neg_cos_eq x, hdphi1]
    rw [show -2 * Real.cos x = -Real.cos x + -Real.cos x by ring, Real.exp_add]
    have hmul : Real.exp (Real.cos x) * Real.exp (-Real.cos x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc Real.sin x * Real.exp (-Real.cos x)
        = Real.sin x * (Real.exp (Real.cos x) * Real.exp (-Real.cos x) * Real.exp (-Real.cos x)) :=
          by rw [hmul, one_mul]
      _ = Real.exp (Real.cos x) * (Real.sin x * (Real.exp (-Real.cos x) * Real.exp (-Real.cos x)))
            + 0 := by ring

/-- Non-degenerate non-quasi-neutral (`λ ≠ 0`) witness for `SolvesHilbertLimit1D` with nonzero
first-order corrections `n_1(t, x) = φ_1(t, x) = exp(x / λ)`. -/
theorem hilbertLimit1D_lam_ne_zero_witness {lam : ℝ} (hlam : lam ≠ 0) :
    ∃ nI : ℝ → ℝ, ∃ n0 u0 phi0 n1 phi1 : ℝ → ℝ → ℝ, ∃ gE : ℝ → ℝ → ℝ → ℝ,
      (∀ t x, 0 < n0 t x ∧ u0 t x ≠ 0 ∧ n1 t x ≠ 0) ∧
      (∃ t x₁ x₂, n1 t x₁ ≠ n1 t x₂ ∧ phi1 t x₁ ≠ phi1 t x₂) ∧
      SolvesHilbertLimit1D lam 1 1 nI n0 u0 phi0 n1 phi1 gE := by
  let nI : ℝ → ℝ := fun _ ↦ 1
  let n0 : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let u0 : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let phi0 : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let n1 : ℝ → ℝ → ℝ := fun _ x ↦ Real.exp (x / lam)
  let phi1 : ℝ → ℝ → ℝ := fun _ x ↦ Real.exp (x / lam)
  let gE : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
  have hd : ∀ y, HasDerivAt (fun z ↦ Real.exp (z / lam)) (Real.exp (y / lam) / lam) y := fun y ↦ by
    have h := ((hasDerivAt_id' y).div_const lam).exp
    convert h using 1; ring
  have hexpNe : (1 : ℝ) ≠ Real.exp 1 := ne_of_lt (by linarith [Real.add_one_lt_exp one_ne_zero])
  refine ⟨nI, n0, u0, phi0, n1, phi1, gE, fun _ _ ↦ ⟨one_pos, one_ne_zero, (Real.exp_pos _).ne'⟩,
    ⟨0, 0, lam, fun h ↦ hexpNe (by simpa [n1, hlam] using h),
      fun h ↦ hexpNe (by simpa [phi1, hlam] using h)⟩, ?_⟩
  rw [solvesHilbertLimit1D_iff]
  refine ⟨fun _ _ ↦ by simp [n0, u0], fun _ _ ↦ by simp [n0, phi0], fun t x ↦ ?_,
    fun _ _ _ ↦ rfl, fun _ _ ↦ by simp [nI, n0, phi0], fun t x ↦ ?_⟩
  · simp [n0, u0, phi0, n1, phi1]
  · have hd1 : deriv (phi1 t) = fun y ↦ Real.exp (y / lam) / lam := funext fun y ↦ (hd y).deriv
    have hd2 : deriv (deriv (phi1 t)) x = Real.exp (x / lam) / lam ^ 2 := by
      rw [hd1]
      have h := (hd x).div_const lam
      convert h.deriv using 1; ring
    rw [hd2]; dsimp only [n1]; field_simp [hlam]

/-- Uniform-in-`λ` (`∀ λ : ℝ`, both quasi-neutral `λ = 0` and non-quasi-neutral `λ ≠ 0`) nontrivial
witness for `SolvesAugmentedLimit1D` with spatially varying `n_e = exp(cos x)`, nonzero
`u_e = exp(-cos x)`, nonzero `L = -exp(-cos x)`, `φ = cos x`, and `g_e = 0`. -/
theorem augmentedLimit1D_nontrivial_witness (lam : ℝ) :
    ∃ nI : ℝ → ℝ, ∃ nE uE L phi : ℝ → ℝ → ℝ, ∃ gE : ℝ → ℝ → ℝ → ℝ,
      (∀ t x, 0 < nE t x ∧ uE t x ≠ 0 ∧ L t x ≠ 0) ∧
      (∃ t x₁ x₂, nE t x₁ ≠ nE t x₂ ∧ uE t x₁ ≠ uE t x₂ ∧ L t x₁ ≠ L t x₂ ∧ phi t x₁ ≠ phi t x₂) ∧
      SolvesAugmentedLimit1D lam 1 1 nI nE uE L phi gE := by
  let nI : ℝ → ℝ := fun x ↦ Real.exp (Real.cos x) + lam ^ 2 * Real.cos x
  let nE : ℝ → ℝ → ℝ := fun _ x ↦ Real.exp (Real.cos x)
  let uE : ℝ → ℝ → ℝ := fun _ x ↦ Real.exp (-Real.cos x)
  let L : ℝ → ℝ → ℝ := fun _ x ↦ -(Real.exp (-Real.cos x))
  let phi : ℝ → ℝ → ℝ := fun _ x ↦ Real.cos x
  let gE : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
  refine ⟨nI, nE, uE, L, phi, gE,
    fun _ _ ↦ ⟨Real.exp_pos _, (Real.exp_pos _).ne', neg_ne_zero.mpr (Real.exp_pos _).ne'⟩,
    ⟨0, 0, Real.pi / 2, by simp [nE], by simp [uE], by simp [L], by simp [phi]⟩, ?_⟩
  rw [solvesAugmentedLimit1D_iff]
  have hflx : ∀ t, (fun y ↦ nE t y * uE t y ^ 2) = fun y ↦ Real.exp (-Real.cos y) := fun t ↦
    funext fun y ↦ by dsimp only [nE, uE]; rw [sq, ← mul_assoc, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, one_mul]
  refine ⟨fun t x ↦ ?_, fun t x ↦ ?_, fun t x ↦ ?_, fun _ _ _ ↦ rfl, fun t x ↦ ?_⟩
  · have hLneg : L t = -(fun y ↦ Real.exp (-Real.cos y)) := rfl
    rw [hflx t, hLneg, show deriv (-(fun y ↦ Real.exp (-Real.cos y))) =
      -(deriv (fun y ↦ Real.exp (-Real.cos y))) from funext fun _ ↦ deriv.neg, deriv.neg]
    simp [nE]
  · have hnu : (fun τ ↦ nE τ x * uE τ x) = fun _ ↦ 1 := funext fun _ ↦ by
      dsimp only [nE, uE]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hsum : (fun y ↦ nE t y * uE t y ^ 2) = fun y ↦ Real.exp (-Real.cos y) := hflx t
    rw [hnu, deriv_const', zero_add, hsum,
      show L t = -(fun y ↦ Real.exp (-Real.cos y)) from rfl, deriv.neg, add_neg_cancel]
  · have hpr : (fun y ↦ nE t y * deriv (phi t) y) = deriv (nE t) := funext fun y ↦ by
      rw [show phi t = Real.cos from rfl, deriv_cos_eq y,
        show nE t = fun z ↦ Real.exp (Real.cos z) from rfl, deriv_exp_cos_eq y]; ring
    rw [one_mul, one_mul, hpr]
  · rw [show phi t = Real.cos from rfl, deriv2_cos_eq x]; dsimp only [nI, nE]; ring

end ContinuousWitnesses

/-! ### 4. Semi-Discrete and Fully Discrete `ZMod 3` Witnesses -/

section DiscreteWitnesses

/-- Joint non-vacuity witness for the semi-discrete AP and IMEX schemes (`SolvesSemiDiscreteAP1D`
and `SolvesSemiDiscreteIMEX1D`) at `M ≠ 0` and arbitrary `Δt, λ : ℝ`, with spatially varying
`n_e^k = n_e^{k+1} = exp(cos x)`, `L^{k+1} = exp(-cos x)`,
`φ^{k+1} = cos x + (M^2 / 2) exp(-2 cos x)`. -/
theorem semiDiscrete1D_nontrivial_witness {M : ℝ} (hM : M ≠ 0) (dt lam : ℝ) :
    ∃ nI nK nuK nNext nuNext LNext phiNext : ℝ → ℝ, ∃ gNext : ℝ → ℝ → ℝ,
      (∀ x, 0 < nK x ∧ nuNext x ≠ 0) ∧
      (∃ x₁ x₂, nK x₁ ≠ nK x₂ ∧ LNext x₁ ≠ LNext x₂ ∧ phiNext x₁ ≠ phiNext x₂) ∧
      SolvesSemiDiscreteAP1D M dt lam 1 1 nI nK nuK gNext nNext nuNext LNext phiNext ∧
      SolvesSemiDiscreteIMEX1D M dt lam 1 1 nI nK nuK gNext nNext nuNext phiNext := by
  let nK : ℝ → ℝ := fun x ↦ Real.exp (Real.cos x)
  let nNext : ℝ → ℝ := fun x ↦ Real.exp (Real.cos x)
  let nuK : ℝ → ℝ := fun _ ↦ 1
  let nuNext : ℝ → ℝ := fun _ ↦ 1
  let LNext : ℝ → ℝ := fun x ↦ Real.exp (-Real.cos x)
  let phiNext : ℝ → ℝ := fun x ↦ Real.cos x + (M ^ 2 / 2) * Real.exp (-2 * Real.cos x)
  let gNext : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let nI : ℝ → ℝ := fun x ↦ nNext x - lam ^ 2 * deriv (deriv phiNext) x
  have hmomFlux : (fun y ↦ if nK y = 0 then 0 else nuK y ^ 2 / nK y) = LNext := funext fun y ↦ by
    have hne : nK y ≠ 0 := (Real.exp_pos _).ne'
    simp only [hne, ↓reduceIte]
    dsimp only [nuK, nK, LNext]; rw [one_pow, one_div, Real.exp_neg]
  have hdphi : ∀ x, deriv phiNext x =
      -Real.sin x + M ^ 2 * Real.sin x * Real.exp (-2 * Real.cos x) := fun x ↦ by
    have h := (Real.hasDerivAt_cos x).add ((hasDerivAt_exp_neg_two_cos x).const_mul (M ^ 2 / 2))
    convert h.deriv using 1; ring
  have hflux : (fun y ↦ nK y * deriv phiNext y) =
      fun y ↦ deriv nK y + M ^ 2 * deriv LNext y := funext fun y ↦ by
    rw [hdphi y, show deriv nK y = -Real.sin y * Real.exp (Real.cos y) from deriv_exp_cos_eq y,
      show deriv LNext y = Real.sin y * Real.exp (-Real.cos y) from deriv_exp_neg_cos_eq y]
    have h2 : Real.exp (-2 * Real.cos y) = Real.exp (-Real.cos y) * Real.exp (-Real.cos y) := by
      rw [← Real.exp_add]; ring_nf
    have h1 : Real.exp (Real.cos y) * Real.exp (-Real.cos y) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    dsimp only [nK]; rw [h2]; linear_combination (M ^ 2 * Real.sin y * Real.exp (-Real.cos y)) * h1
  have hdnEq : deriv nK = fun y ↦ -Real.sin y * Real.exp (Real.cos y) := funext deriv_exp_cos_eq
  have hdLEq : deriv LNext = fun y ↦ Real.sin y * Real.exp (-Real.cos y) :=
    funext deriv_exp_neg_cos_eq
  have hdiff_n : Differentiable ℝ (deriv nK) := fun x ↦ by
    rw [hdnEq]
    exact ((Real.hasDerivAt_sin x).neg.fun_mul (hasDerivAt_exp_cos x)).differentiableAt
  have hdiff_L : Differentiable ℝ (deriv LNext) := fun x ↦ by
    rw [hdLEq]
    exact ((Real.hasDerivAt_sin x).fun_mul (hasDerivAt_exp_neg_cos x)).differentiableAt
  have hddflux : ∀ x, deriv (fun y ↦ nK y * deriv phiNext y) x =
      deriv (deriv nK) x + M ^ 2 * deriv (deriv LNext) x := fun x ↦ by
    rw [hflux]
    exact ((hdiff_n x).hasDerivAt.fun_add ((hdiff_L x).hasDerivAt.const_mul (M ^ 2))).deriv
  have hdphi_bal : ∀ x, nK x * deriv phiNext x = deriv nK x + M ^ 2 * deriv LNext x := fun x ↦
    congrFun hflux x
  have hsep : ∃ x₁ x₂, nK x₁ ≠ nK x₂ ∧ LNext x₁ ≠ LNext x₂ ∧ phiNext x₁ ≠ phiNext x₂ := by
    by_cases h01 : phiNext 0 = phiNext (Real.pi / 2)
    · have hne1 : (1 : ℝ) ≠ Real.exp (-1) := ne_of_gt (Real.exp_lt_one_iff.mpr (by norm_num))
      have hne2 : (1 : ℝ) ≠ Real.exp 1 := ne_of_lt (Real.one_lt_exp_iff.mpr one_pos)
      refine ⟨Real.pi / 2, Real.pi, by simpa [nK] using hne1, by simpa [LNext] using hne2,
        fun h12 ↦ ?_⟩
      dsimp only [phiNext] at h01 h12
      simp only [Real.cos_zero, Real.cos_pi_div_two, Real.cos_pi, mul_one, mul_zero,
        Real.exp_zero, zero_add] at h01 h12
      norm_num at h12
      have hexp2 : Real.exp (-2) * Real.exp 2 = 1 := by
        rw [← Real.exp_add]; norm_num
      have hlt : (1 : ℝ) < Real.exp 2 := by linarith [Real.add_one_lt_exp (two_ne_zero)]
      have hbal : (M ^ 2 / 2) * Real.exp 2 - M ^ 2 / 2 = Real.exp 2 := by
        linear_combination -(Real.exp 2) * h01 + (M ^ 2 / 2) * hexp2
      linarith
    · exact ⟨0, Real.pi / 2, by simp [nK], by simp [LNext], h01⟩
  refine ⟨nI, nK, nuK, nNext, nuNext, LNext, phiNext, gNext, fun _ ↦ ⟨Real.exp_pos _, one_ne_zero⟩,
    hsep, ?_, ?_⟩
  · rw [solvesSemiDiscreteAP1D_iff]
    refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [hmomFlux]
      simp [nK, nNext, nuK]
    · rw [hmomFlux]
      simp [nuK, nuNext]
    · rw [hddflux x]
      have hg0 : (fun y ↦ ∫ v : ℝ, v ^ 2 * gNext y v) = fun _ ↦ 0 := funext fun _ ↦ by
        simp [gNext]
      rw [hg0, deriv_const', deriv_const']
      change M ^ 2 * deriv (deriv LNext) x = -(1 - M ^ 2) * 1 * deriv (deriv nK) x -
        M ^ 2 * 1 * deriv (deriv nK) x +
        1 * (deriv (deriv nK) x + M ^ 2 * deriv (deriv LNext) x) - 0
      ring
    · dsimp only [nI]; ring
  · rw [solvesSemiDiscreteIMEX1D_iff]
    refine ⟨fun x ↦ by simp [nK, nNext, nuNext], fun x ↦ ?_, fun x ↦ by dsimp only [nI]; ring⟩
    rw [hmomFlux, one_mul, hdphi_bal x]
    have hg0 : (fun y ↦ ∫ v : ℝ, v ^ 2 * gNext y v) = fun _ ↦ 0 := funext fun _ ↦ by
      simp [gNext]
    rw [hg0, deriv_const']
    change nuNext x = nuK x - dt * deriv LNext x - dt * 1 * deriv nK x -
      (dt / M ^ 2) * ((1 - M ^ 2) * 1 * deriv nK x - (deriv nK x + M ^ 2 * deriv LNext x)) -
      (dt / M ^ 2) * 0
    dsimp only [nuK, nuNext]; field_simp [hM]; ring

/-- Non-degenerate `M = 0` witness for `SolvesSemiDiscreteAPLimit1D` and `SolvesSemiDiscreteAP1D`
uniformly for all `Δt, λ : ℝ`. -/
theorem semiDiscreteAPLimit1D_nontrivial_witness (dt lam : ℝ) :
    ∃ nI nK nuK nNext nuNext LNext phiNext : ℝ → ℝ, ∃ gNext : ℝ → ℝ → ℝ,
      (∀ x, 0 < nK x ∧ nuNext x ≠ 0) ∧
      (∃ x₁ x₂, nK x₁ ≠ nK x₂ ∧ LNext x₁ ≠ LNext x₂ ∧ phiNext x₁ ≠ phiNext x₂) ∧
      SolvesSemiDiscreteAPLimit1D dt lam 1 1 nI nK nuK nNext nuNext LNext phiNext gNext ∧
      SolvesSemiDiscreteAP1D 0 dt lam 1 1 nI nK nuK gNext nNext nuNext LNext phiNext := by
  let nK : ℝ → ℝ := fun x ↦ Real.exp (Real.cos x)
  let nNext : ℝ → ℝ := fun x ↦ Real.exp (Real.cos x)
  let nuK : ℝ → ℝ := fun _ ↦ 1
  let nuNext : ℝ → ℝ := fun _ ↦ 1
  let LNext : ℝ → ℝ := fun x ↦ Real.exp (-Real.cos x)
  let phiNext : ℝ → ℝ := Real.cos
  let gNext : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let nI : ℝ → ℝ := fun x ↦ Real.exp (Real.cos x) + lam ^ 2 * Real.cos x
  have hmomFlux : (fun y ↦ if nK y = 0 then 0 else nuK y ^ 2 / nK y) = LNext := funext fun y ↦ by
    have hne : nK y ≠ 0 := (Real.exp_pos _).ne'
    simp only [hne, ↓reduceIte]
    dsimp only [nuK, nK, LNext]; rw [one_pow, one_div, Real.exp_neg]
  have hboltz : ∀ x, 1 * deriv (deriv nNext) x = 1 * deriv (fun y ↦ nK y * deriv phiNext y) x :=
    fun x ↦ by
      have hfl : (fun y ↦ nK y * deriv phiNext y) = deriv nNext := funext fun y ↦ by
        rw [show phiNext = Real.cos from rfl, deriv_cos_eq y,
          show nNext = fun z ↦ Real.exp (Real.cos z) from rfl, deriv_exp_cos_eq y]
        dsimp only [nK]; ring
      rw [hfl]
  have hpois : ∀ x, -(lam ^ 2 * 1 * deriv (deriv phiNext) x) = nI x - nNext x := fun x ↦ by
    rw [show phiNext = Real.cos from rfl, deriv2_cos_eq x]; dsimp only [nI, nNext]; ring
  refine ⟨nI, nK, nuK, nNext, nuNext, LNext, phiNext, gNext, fun _ ↦ ⟨Real.exp_pos _, one_ne_zero⟩,
    ⟨0, Real.pi / 2, by simp [nK], by simp [LNext], by simp [phiNext]⟩, ?_, ?_⟩
  · rw [solvesSemiDiscreteAPLimit1D_iff]
    refine ⟨fun x ↦ ?_, fun x ↦ ?_, hboltz, hpois, fun _ _ ↦ rfl⟩
    · rw [hmomFlux]; simp [nK, nNext, nuK]
    · rw [hmomFlux]; simp [nuK, nuNext]
  · rw [solvesSemiDiscreteAP1D_iff]
    refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, hpois⟩
    · rw [hmomFlux]; simp [nK, nNext, nuK]
    · rw [hmomFlux]; simp [nuK, nuNext]
    · have hg0 : (fun y ↦ ∫ v : ℝ, v ^ 2 * gNext y v) = fun _ ↦ 0 := funext fun _ ↦ by
        simp [gNext]
      rw [hg0, deriv_const', deriv_const']
      have hb := hboltz x
      simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero, one_mul, nNext] at hb ⊢
      linarith

private def z3Vec (a b c : ℝ) (i : ZMod 3) : ℝ :=
  if i = 0 then a else if i = 1 then b else c

private lemma z3Vec_zero (a b c : ℝ) : z3Vec a b c 0 = a := by simp [z3Vec]

private lemma z3Vec_one (a b c : ℝ) : z3Vec a b c 1 = b := by
  simp [z3Vec, show (1 : ZMod 3) ≠ 0 by decide]

private lemma z3Vec_two (a b c : ℝ) : z3Vec a b c 2 = c := by
  simp [z3Vec, show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide]

private lemma z3Vec_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (i : ZMod 3) :
    0 < z3Vec a b c i := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  rcases hi with rfl | rfl | rfl
  · simpa only [z3Vec_zero] using ha
  · simpa only [z3Vec_one] using hb
  · simpa only [z3Vec_two] using hc

private lemma z3_varCoeff_eq :
    varCoeffEllipticMatrix 3 1 (z3Vec 1 2 1) *ᵥ z3Vec 0 2 0 =
      (3 : ℝ) • staggeredLaplacian 1 (z3Vec 1 2 1) := by
  have h0p : (0 : ZMod 3) + 1 = 1 := by decide
  have h0m : (0 : ZMod 3) - 1 = 2 := by decide
  have h1p : (1 : ZMod 3) + 1 = 2 := by decide
  have h1m : (1 : ZMod 3) - 1 = 0 := by decide
  have h2p : (2 : ZMod 3) + 1 = 0 := by decide
  have h2m : (2 : ZMod 3) - 1 = 1 := by decide
  rw [varCoeffEllipticMatrix_mulVec]; ext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  rcases hi with rfl | rfl | rfl <;>
    simp only [Pi.smul_apply, smul_eq_mul, varCoeffEllipticOp_apply,
      staggeredDiv1D_apply, staggeredGrad_apply, faceAvg_apply, staggeredLaplacian_apply,
      h0p, h0m, h1p, h1m, h2p, h2m, z3Vec_zero, z3Vec_one, z3Vec_two] <;> norm_num

/-- Joint fully discrete `ZMod 3` witness at `M = 1` (and arbitrary `λ : ℝ`): nontrivial cell
density `n_e = (1, 2, 1)`, nontrivial potential `φ = (0, 2, 0)`, nonzero auxiliary field
`L = (2, 4, 2)`, and `γ = 0` jointly satisfy `SolvesFullyDiscreteAP`,
`SolvesFullyDiscreteAPPost`, `SolvesFullyDiscreteIMEX`, zero discrete circulation, and
`MicroscopicCFL`. -/
theorem fullyDiscrete_zmod3_M_one_witness (lam : ℝ) :
    ∃ nI nK nuK qK gammaNext LNext nNext phiNext nuNext : ZMod 3 → ℝ,
      (∀ i, 0 < nK i) ∧
      (∃ i j, nK i ≠ nK j ∧ phiNext i ≠ phiNext j ∧ LNext i ≠ LNext j) ∧
      (∑ i : ZMod 3, faceAvg nK i * staggeredGrad 1 phiNext i = 0) ∧
      SolvesFullyDiscreteAP (N := 3) 1 1 1 lam 1 1 nI nK nuK qK gammaNext LNext nNext phiNext
        nuNext ∧
      SolvesFullyDiscreteAPPost (N := 3) 1 1 1 lam 1 1 nI nK nuK qK gammaNext LNext nNext phiNext
        nuNext ∧
      SolvesFullyDiscreteIMEX (N := 3) 1 1 1 lam 1 1 nI nK nuK qK gammaNext nNext phiNext nuNext ∧
      MicroscopicCFL 1 1 1 1 1 1 1 1 1 := by
  let nK := z3Vec 1 2 1
  let nuK : ZMod 3 → ℝ := fun _ ↦ 1
  let LNext : ZMod 3 → ℝ := (2 : ℝ) • nK
  let qK : ZMod 3 → ℝ := staggeredGrad 1 LNext
  let gammaNext : ZMod 3 → ℝ := 0
  let nNext := nK
  let phiNext := z3Vec 0 2 0
  let nuNext := nuK
  let nI : ZMod 3 → ℝ := nNext - (lam ^ 2 * 1) • (staggeredLaplacianMatrix 3 1 *ᵥ phiNext)
  have hAphi : varCoeffEllipticMatrix 3 1 nK *ᵥ phiNext = (3 : ℝ) • staggeredLaplacian 1 nK :=
    z3_varCoeff_eq
  have h0p : (0 : ZMod 3) + 1 = 1 := by decide
  have h1p : (1 : ZMod 3) + 1 = 2 := by decide
  have h2p : (2 : ZMod 3) + 1 = 0 := by decide
  have hcirc : ∑ i : ZMod 3, faceAvg nK i * staggeredGrad 1 phiNext i = 0 := by
    have hsum : (∑ i : ZMod 3, faceAvg nK i * staggeredGrad 1 phiNext i) =
        faceAvg nK (0 : ZMod 3) * staggeredGrad 1 phiNext (0 : ZMod 3) +
        faceAvg nK (1 : ZMod 3) * staggeredGrad 1 phiNext (1 : ZMod 3) +
        faceAvg nK (2 : ZMod 3) * staggeredGrad 1 phiNext (2 : ZMod 3) :=
      Fin.sum_univ_three (fun i : Fin 3 ↦ faceAvg nK i * staggeredGrad 1 phiNext i)
    rw [hsum]
    simp only [faceAvg_apply, staggeredGrad_apply, nK, phiNext, h0p, h1p, h2p,
      z3Vec_zero, z3Vec_one, z3Vec_two]
    norm_num
  have hAP : SolvesFullyDiscreteAP (N := 3) 1 1 1 lam 1 1 nI nK nuK qK gammaNext LNext nNext
      phiNext nuNext := by
    rw [solvesFullyDiscreteAP_iff, augmentedBlock3x3_mulVec_iff]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · ext i; simp [staggeredLaplacianMatrix_mulVec, fullyDiscreteRHS1_apply, nNext, qK, nuK]; ring
    · ext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_pow, sub_self,
        zero_mul, zero_smul, one_mul, staggeredLaplacianMatrix_mulVec, hAphi,
        fullyDiscreteRHS2_apply, gammaNext, staggeredLaplacian_zero, Pi.zero_apply, sub_zero,
        LNext, staggeredLaplacian_smul]
      ring
    · ext i; simp [nI]
    · ext i; simp [qK, nuNext]
  have hPost : SolvesFullyDiscreteAPPost (N := 3) 1 1 1 lam 1 1 nI nK nuK qK gammaNext LNext nNext
      phiNext nuNext :=
    (solvesFullyDiscreteAP_iff_APPost (N := 3) 1 1 1 lam 1 1 nI nK nuK qK gammaNext LNext nNext
      phiNext nuNext).mp hAP
  have hIMEX : SolvesFullyDiscreteIMEX (N := 3) 1 1 1 lam 1 1 nI nK nuK qK gammaNext nNext
      phiNext nuNext :=
    (solvesFullyDiscreteAPPost_iff_IMEX_periodic (N := 3) one_ne_zero one_ne_zero one_ne_zero
      one_ne_zero hPost).mpr hcirc
  have hCFL : MicroscopicCFL 1 1 1 1 1 1 1 1 1 := by
    rw [microscopicCFL_iff]; norm_num
  refine ⟨nI, nK, nuK, qK, gammaNext, LNext, nNext, phiNext, nuNext,
    z3Vec_pos one_pos two_pos one_pos, ⟨0, 1, by simp [nK, z3Vec_zero, z3Vec_one],
      by simp [phiNext, z3Vec_zero, z3Vec_one], by simp [LNext, nK, z3Vec_zero, z3Vec_one]⟩,
    hcirc, hAP, hPost, hIMEX, hCFL⟩

/-- Joint fully discrete `ZMod 3` witness at the degenerate limit `M = 0` (and arbitrary `λ : ℝ`):
nontrivial `n_e = (1, 2, 1)`, `φ = (0, 2, 0)`, `L = (1, 2, 1)`, `γ = (2, 4, 2)` jointly solve
`SolvesFullyDiscreteAP` and `SolvesFullyDiscreteAPPost`, including `(M, λ) = (0, 0)`. -/
theorem fullyDiscrete_zmod3_M_zero_witness (lam : ℝ) :
    ∃ nI nK nuK qK gammaNext LNext nNext phiNext nuNext : ZMod 3 → ℝ,
      (∀ i, 0 < nK i) ∧
      (∃ i j, nK i ≠ nK j ∧ phiNext i ≠ phiNext j ∧ LNext i ≠ LNext j ∧
        gammaNext i ≠ gammaNext j) ∧
      SolvesFullyDiscreteAP (N := 3) 0 1 1 lam 1 1 nI nK nuK qK gammaNext LNext nNext phiNext
        nuNext ∧
      SolvesFullyDiscreteAPPost (N := 3) 0 1 1 lam 1 1 nI nK nuK qK gammaNext LNext nNext phiNext
        nuNext := by
  let nK := z3Vec 1 2 1
  let nuK : ZMod 3 → ℝ := fun _ ↦ 1
  let LNext : ZMod 3 → ℝ := nK
  let qK : ZMod 3 → ℝ := staggeredGrad 1 LNext
  let gammaNext : ZMod 3 → ℝ := (2 : ℝ) • nK
  let nNext := nK
  let phiNext := z3Vec 0 2 0
  let nuNext := nuK
  let nI : ZMod 3 → ℝ := nNext - (lam ^ 2 * 1) • (staggeredLaplacianMatrix 3 1 *ᵥ phiNext)
  have hAphi : varCoeffEllipticMatrix 3 1 nK *ᵥ phiNext = (3 : ℝ) • staggeredLaplacian 1 nK :=
    z3_varCoeff_eq
  have hAP : SolvesFullyDiscreteAP (N := 3) 0 1 1 lam 1 1 nI nK nuK qK gammaNext LNext nNext
      phiNext nuNext := by
    rw [solvesFullyDiscreteAP_iff, augmentedBlock3x3_mulVec_iff]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · ext i; simp [staggeredLaplacianMatrix_mulVec, fullyDiscreteRHS1_apply, nNext, qK, nuK]; ring
    · ext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zero_pow two_ne_zero, zero_smul,
        sub_zero, one_mul, zero_add, staggeredLaplacianMatrix_mulVec, hAphi,
        fullyDiscreteRHS2_apply, zero_mul, gammaNext, staggeredLaplacian_smul]
      ring
    · ext i; simp [nI]
    · ext i; simp [qK, nuNext]
  have hPost : SolvesFullyDiscreteAPPost (N := 3) 0 1 1 lam 1 1 nI nK nuK qK gammaNext LNext nNext
      phiNext nuNext :=
    (solvesFullyDiscreteAP_iff_APPost (N := 3) 0 1 1 lam 1 1 nI nK nuK qK gammaNext LNext nNext
      phiNext nuNext).mp hAP
  refine ⟨nI, nK, nuK, qK, gammaNext, LNext, nNext, phiNext, nuNext,
    z3Vec_pos one_pos two_pos one_pos, ⟨0, 1, by simp [nK, z3Vec_zero, z3Vec_one],
      by simp [phiNext, z3Vec_zero, z3Vec_one], by simp [LNext, nK, z3Vec_zero, z3Vec_one],
      by simp [gammaNext, nK, z3Vec_zero, z3Vec_one]⟩, hAP, hPost⟩

end DiscreteWitnesses

end Papers.arxiv_2608_07197
