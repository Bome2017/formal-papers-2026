module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mashrab Akramov, Carsten Trunk, Davron
   Matrasulov, "Discrete Dirac equation on quantum graphs: A model of a Dirac particle in a
   branched lattice", arXiv:2609.07539 (v1), https://arxiv.org/abs/2609.07539v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07539.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous and Discrete Dirac Equations on a Finite Interval

Formalization of Sections 2 and 3 of `arXiv:2609.07539v1` (`\label{section1}` and
`\label{dse_on_aline}`): continuous and discrete interval spinors, momentum and energy
eigenvalues, $H^1((0, L), \mathbb{C})$ and discrete completeness/quantization, continuum limits,
and concrete non-vacuity witnesses.

## Main declarations

- `contIntervalPhi`, `contIntervalChi`, `hasDerivAt_contIntervalPhi`, `hasDerivAt_contIntervalChi`
- `isContDiracSolOn_contInterval`, `hasContDirichletBC_contInterval_of_quantized`
- `isH1DiracEigenpair_contInterval`, `eq_contInterval_of_isContDiracSolOn`
- `quantized_of_isContDiracSolOn`, `eq_contInterval_of_isH1DiracEigenpair`
- `quantized_of_isH1DiracEigenpair`, `discreteIntervalPhi`, `discreteIntervalChi`
- `discreteMomentumEigenval`, `discreteEnergyEigenval`, `isDiscreteDiracEqAt_discreteInterval`
- `hasDiscreteDirichletBC_discreteInterval_of_eigenval`
- `isDiscreteDiracSol_discreteInterval_of_eigenval`, `discreteIntervalPhi_one_ne_zero`
- `eq_discreteInterval_of_isDiscreteDiracSol`, `discrete_quantized_of_isDiscreteDiracSol`
- `tendsto_discreteMomentumEigenval`, `tendsto_discreteEnergyEigenval`
- `tendsto_discreteIntervalPhi_fixed`, `tendsto_discreteIntervalChi_fixed`
- `tendsto_discreteIntervalPhi`, `tendsto_discreteIntervalChi`
- `nonvacuity_contInterval_unit`, `nonvacuity_discreteInterval_unit`

## Source correspondence

- `main.tex` (`arXiv:2609.07539v1`):
  - `\label{section1}`:
    `contIntervalPhi`, `contIntervalChi`, `isContDiracSolOn_contInterval`,
    `hasContDirichletBC_contInterval_of_quantized`, `isH1DiracEigenpair_contInterval`,
    `eq_contInterval_of_isH1DiracEigenpair`, `quantized_of_isH1DiracEigenpair`.
  - `\label{dse_on_aline}`: `discreteIntervalPhi`,
    `discreteIntervalChi`, `discreteMomentumEigenval`, `discreteEnergyEigenval`,
    `isDiscreteDiracSol_discreteInterval_of_eigenval`,
    `hasDiscreteDirichletBC_discreteInterval_of_eigenval`,
    `eq_discreteInterval_of_isDiscreteDiracSol`, `discrete_quantized_of_isDiscreteDiracSol`,
    `tendsto_discreteMomentumEigenval`, `tendsto_discreteEnergyEigenval`,
    `tendsto_discreteIntervalPhi_fixed`, `tendsto_discreteIntervalChi_fixed`,
    `tendsto_discreteIntervalPhi`, `tendsto_discreteIntervalChi`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2609_07539

open Filter Function Set
open scoped Topology

public section

/-! ### 1. Continuous Interval Solution and Eigenvalue Problem -/

private lemma hasDerivAt_sin_mul (k x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Real.sin (k * t) : ℂ)) ((k * Real.cos (k * x) : ℝ) : ℂ) x := by
  simpa only [Function.comp_def, Complex.ofRealCLM_apply] using Complex.ofRealCLM.hasFDerivAt
    |>.comp_hasDerivAt x (((Real.hasDerivAt_sin (k * x)).comp x
      ((hasDerivAt_id' x).const_mul k |>.congr_deriv (mul_one k))).congr_deriv (mul_comm _ k))

private lemma hasDerivAt_cos_mul (k x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Real.cos (k * t) : ℂ)) ((-k * Real.sin (k * x) : ℝ) : ℂ) x := by
  simpa only [Function.comp_def, Complex.ofRealCLM_apply] using Complex.ofRealCLM.hasFDerivAt
    |>.comp_hasDerivAt x (((Real.hasDerivAt_cos (k * x)).comp x
      ((hasDerivAt_id' x).const_mul k |>.congr_deriv (mul_one k))).congr_deriv (by ring))

private lemma contDiff_one_of_hasDeriv {f f' : ℝ → ℂ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hc : Continuous f') : ContDiff ℝ 1 f :=
  contDiff_one_iff_deriv.2 ⟨fun x ↦ (hf x).differentiableAt,
    by rw [show deriv f = f' from funext fun x ↦ (hf x).deriv]; exact hc⟩

/-- Upper spinor component $\phi(x) = A \sin(k x)$ on the continuous interval. -/
noncomputable def contIntervalPhi (A : ℂ) (k x : ℝ) : ℂ := A * Real.sin (k * x)
/-- Definitional unfolding of `contIntervalPhi`. -/
lemma contIntervalPhi_def (A : ℂ) (k x : ℝ) :
    contIntervalPhi A k x = A * Real.sin (k * x) := by rw [contIntervalPhi]
/-- Pointwise evaluation of `contIntervalPhi`. -/
@[simp, grind =] lemma contIntervalPhi_apply (A : ℂ) (k x : ℝ) :
    contIntervalPhi A k x = A * Real.sin (k * x) := by rw [contIntervalPhi_def]

/-- Lower spinor component $\chi(x) = A \gamma \cos(k x)$ on the continuous interval. -/
noncomputable def contIntervalChi (A : ℂ) (m k ε x : ℝ) : ℂ :=
  A * diracGamma m k ε * Real.cos (k * x)
/-- Definitional unfolding of `contIntervalChi`. -/
lemma contIntervalChi_def (A : ℂ) (m k ε x : ℝ) :
    contIntervalChi A m k ε x = A * diracGamma m k ε * Real.cos (k * x) := by rw [contIntervalChi]
/-- Pointwise evaluation of `contIntervalChi`. -/
@[simp, grind =] lemma contIntervalChi_apply (A : ℂ) (m k ε x : ℝ) :
    contIntervalChi A m k ε x = A * diracGamma m k ε * Real.cos (k * x) := by
  rw [contIntervalChi_def]

/-- Classical derivative of `contIntervalPhi A k` at `x`. -/
lemma hasDerivAt_contIntervalPhi (A : ℂ) (k x : ℝ) :
    HasDerivAt (contIntervalPhi A k) (A * (k : ℂ) * Real.cos (k * x)) x := by
  rw [show contIntervalPhi A k = fun t ↦ A * (Real.sin (k * t) : ℂ) from
    funext (contIntervalPhi_apply A k)]
  simpa only [Complex.ofReal_mul, mul_assoc] using (hasDerivAt_sin_mul k x).const_mul A

/-- Classical derivative of `contIntervalChi A m k ε` at `x`. -/
lemma hasDerivAt_contIntervalChi (A : ℂ) (m k ε x : ℝ) :
    HasDerivAt (contIntervalChi A m k ε) (-(A * diracGamma m k ε * k * Real.sin (k * x))) x := by
  rw [show contIntervalChi A m k ε = fun t ↦ A * (diracGamma m k ε : ℂ) * (Real.cos (k * t) : ℂ)
    from funext (contIntervalChi_apply A m k ε)]
  exact ((hasDerivAt_cos_mul k x).const_mul (A * (diracGamma m k ε : ℂ))).congr_deriv
    (by push_cast; ring)

/-- The continuous interval spinor solves the 1D Dirac system on `[0, L]` whenever
`k ≠ 0` and `ε ^ 2 = k ^ 2 + m ^ 2`. -/
theorem isContDiracSolOn_contInterval (A : ℂ) {m k ε : ℝ} (L : ℝ) (hk : k ≠ 0)
    (hε : ε ^ 2 = k ^ 2 + m ^ 2) :
    IsContDiracSolOn m ε L (contIntervalPhi A k) (contIntervalChi A m k ε) := by
  rw [isContDiracSolOn_def]; intro x _
  have hc1 : (m : ℂ) + k * diracGamma m k ε = ε := by exact_mod_cast mass_add_mul_diracGamma m hk
  have hc2 : (k : ℂ) - m * diracGamma m k ε = ε * diracGamma m k ε := by
    exact_mod_cast sub_mass_mul_diracGamma m hk hε
  refine ⟨_, _, (hasDerivAt_contIntervalPhi A k x).hasDerivWithinAt,
    (hasDerivAt_contIntervalChi A m k ε x).hasDerivWithinAt,
    by simp only [contIntervalPhi_apply]; linear_combination A * (Real.sin (k * x) : ℂ) * hc1,
    by simp only [contIntervalChi_apply]; linear_combination A * (Real.cos (k * x) : ℂ) * hc2⟩

/-- Quantized momenta `k = π * ℓ / L` give Dirichlet boundary conditions for `contIntervalPhi`. -/
theorem hasContDirichletBC_contInterval_of_quantized (A : ℂ) {k L : ℝ} {ℓ : ℤ}
    (hL : L ≠ 0) (hk : k = Real.pi * ℓ / L) : HasContDirichletBC L (contIntervalPhi A k) := by
  rw [hasContDirichletBC_iff]
  exact ⟨by simp, by simp [hk, div_mul_cancel₀ _ hL, mul_comm Real.pi (ℓ : ℝ),
    Real.sin_int_mul_pi]⟩

/-- Continuous interval solutions lift to `H¹((0, L), ℂ)` eigenpairs under momentum
quantization `k = π * ℓ / L`. -/
theorem isH1DiracEigenpair_contInterval {L : ℝ} (hL : 0 < L) (A : ℂ) {m k ε : ℝ} {ℓ : ℤ}
    (hk : k ≠ 0) (hε : ε ^ 2 = k ^ 2 + m ^ 2) (hquant : k = Real.pi * ℓ / L) :
    ∃ φ χ : TauCeti.W12Complex MeasureTheory.volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩,
      IsH1DiracEigenpair hL m ε φ χ ∧
      (∀ t : Set.Icc 0 L,
        TauCeti.W12Complex.intervalRepresentative hL φ t = contIntervalPhi A k t.1) ∧
      (∀ t : Set.Icc 0 L,
        TauCeti.W12Complex.intervalRepresentative hL χ t = contIntervalChi A m k ε t.1) := by
  obtain ⟨φ, hφv, hφg, hφr⟩ := TauCeti.W12Complex.exists_of_isInH1Interval hL
    (TauCeti.isInH1Interval_of_contDiff
      (contDiff_one_of_hasDeriv (hasDerivAt_contIntervalPhi A k) (by fun_prop)))
  obtain ⟨χ, hχv, hχg, hχr⟩ := TauCeti.W12Complex.exists_of_isInH1Interval hL
    (TauCeti.isInH1Interval_of_contDiff
      (contDiff_one_of_hasDeriv (hasDerivAt_contIntervalChi A m k ε) (by fun_prop)))
  refine ⟨φ, χ, ?_, hφr, hχr⟩; rw [isH1DiracEigenpair_def]; refine ⟨?_, ?_⟩
  · have hc1 : (m : ℂ) + k * diracGamma m k ε = ε := by
      exact_mod_cast mass_add_mul_diracGamma m hk
    have hc2 : (k : ℂ) - m * diracGamma m k ε = ε * diracGamma m k ε := by
      exact_mod_cast sub_mass_mul_diracGamma m hk hε
    filter_upwards [hφv, hφg, hχv, hχg] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4, (hasDerivAt_contIntervalPhi A k x).deriv,
      (hasDerivAt_contIntervalChi A m k ε x).deriv]
    simp only [contIntervalPhi_apply, contIntervalChi_apply]
    exact ⟨by linear_combination A * (Real.sin (k * x) : ℂ) * hc1,
      by linear_combination A * (Real.cos (k * x) : ℂ) * hc2⟩
  · have hbc := hasContDirichletBC_iff.mp
      (hasContDirichletBC_contInterval_of_quantized A hL.ne' hquant)
    rw [TauCeti.W12Complex.intervalTraceL_apply, hφr, hφr]; exact Prod.ext hbc.1 hbc.2

/-! ### 2. Continuous Quantization and Completeness -/

private lemma constant_on_Icc_of_hasDerivWithinAt_zero {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : ∀ x ∈ Set.Icc 0 L, HasDerivWithinAt f 0 (Set.Icc 0 L) x) :
    ∀ x ∈ Set.Icc 0 L, f x = f 0 :=
  constant_of_derivWithin_zero (fun x hx ↦ (hf x hx).differentiableWithinAt)
    fun x hx ↦ (hf x (mem_Icc_of_Ico hx)).derivWithin (uniqueDiffOn_Icc hL x (mem_Icc_of_Ico hx))

private lemma quantized_of_mul_sin_eq_zero {L m ε : ℝ} (hL : 0 < L) (hε : |m| < |ε|)
    {A : ℂ} (hA : A ≠ 0) (hsin : A * Real.sin (Real.sqrt (ε ^ 2 - m ^ 2) * L) = 0) :
    ∃ ℓ : ℤ, ℓ ≠ 0 ∧ Real.sqrt (ε ^ 2 - m ^ 2) = Real.pi * ℓ / L := by
  set k : ℝ := Real.sqrt (ε ^ 2 - m ^ 2); rw [mul_eq_zero, Complex.ofReal_eq_zero] at hsin
  obtain ⟨ℓ, hℓ⟩ := Real.sin_eq_zero_iff.mp (hsin.resolve_left hA)
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (by nlinarith [sq_lt_sq.mpr hε])
  exact ⟨ℓ, fun h0 ↦ by rw [h0, Int.cast_zero, zero_mul] at hℓ; linarith [mul_pos hk_pos hL],
    by rw [(eq_div_iff hL.ne').2 hℓ.symm]; ring⟩

/-- Any classical `IsContDiracSolOn` solution with Dirichlet boundary conditions and
`|m| < |ε|` equals `(contIntervalPhi A k, contIntervalChi A m k ε)` on `[0, L]` with
`k = √(ε ^ 2 - m ^ 2)`. -/
theorem eq_contInterval_of_isContDiracSolOn {L m ε : ℝ} (hL : 0 < L) {φ χ : ℝ → ℂ}
    (hsol : IsContDiracSolOn m ε L φ χ) (hbc : HasContDirichletBC L φ) (hε : |m| < |ε|) :
    let k : ℝ := Real.sqrt (ε ^ 2 - m ^ 2)
    ∃ A : ℂ, (∀ x ∈ Set.Icc 0 L, φ x = contIntervalPhi A k x) ∧
      (∀ x ∈ Set.Icc 0 L, χ x = contIntervalChi A m k ε x) := by
  intro k; let γ := diracGamma m k ε
  have hk_sq_pos : 0 < ε ^ 2 - m ^ 2 := by linarith [sq_lt_sq.mpr hε]
  have hk_ne : k ≠ 0 := (Real.sqrt_pos.mpr hk_sq_pos).ne'
  have hdisp : ε ^ 2 = k ^ 2 + m ^ 2 := by linarith [Real.sq_sqrt hk_sq_pos.le]
  have hsub_ne : ε - m ≠ 0 := fun h ↦ by rw [sub_eq_zero.mp h] at hk_sq_pos; linarith
  have hγ_ne : γ ≠ 0 := by
    rw [show γ = (ε - m) / k from diracGamma_def m k ε]; exact div_ne_zero hsub_ne hk_ne
  have hc1 : ((ε + m : ℝ) : ℂ) = (k : ℂ) * (γ⁻¹ : ℂ) := by
    have h : γ * (ε + m) = k := diracGamma_mul_add_mass m hk_ne hdisp
    exact_mod_cast (by rw [← h]; field_simp [hγ_ne] : ε + m = k * γ⁻¹)
  have hc2 : (γ⁻¹ : ℂ) * ((ε - m : ℝ) : ℂ) = (k : ℂ) := by
    exact_mod_cast (by rw [show γ = (ε - m) / k from diracGamma_def m k ε]
                       field_simp [hsub_ne] : γ⁻¹ * (ε - m) = k)
  let v : ℝ → ℂ := fun x ↦ (γ⁻¹ : ℂ) * χ x; rw [isContDiracSolOn_def] at hsol
  have hdφ : ∀ x ∈ Set.Icc 0 L, HasDerivWithinAt φ ((k : ℂ) * v x) (Set.Icc 0 L) x := fun x hx ↦
    let ⟨φ', _, hd1, _, _, eq2⟩ := hsol x hx
    (show φ' = (k : ℂ) * v x by
      rw [show φ' = ((ε + m : ℝ) : ℂ) * χ x by push_cast; linear_combination eq2, hc1]
      dsimp [v]; ring) ▸ hd1
  have hdv : ∀ x ∈ Set.Icc 0 L, HasDerivWithinAt v (-(k : ℂ) * φ x) (Set.Icc 0 L) x := fun x hx ↦
    let ⟨_, χ', _, hd2, eq1, _⟩ := hsol x hx
    (((show χ' = -((ε - m : ℝ) : ℂ) * φ x by push_cast; linear_combination -eq1) ▸
      hd2).const_mul (γ⁻¹ : ℂ)).congr_deriv (by linear_combination -φ x * hc2)
  have hC₁ := constant_on_Icc_of_hasDerivWithinAt_zero hL fun x hx ↦
    (((hdφ x hx).mul (hasDerivAt_cos_mul k x).hasDerivWithinAt).sub
      ((hdv x hx).mul (hasDerivAt_sin_mul k x).hasDerivWithinAt)).congr_deriv (by push_cast; ring)
  have hC₂ := constant_on_Icc_of_hasDerivWithinAt_zero hL fun x hx ↦
    (((hdφ x hx).mul (hasDerivAt_sin_mul k x).hasDerivWithinAt).add
      ((hdv x hx).mul (hasDerivAt_cos_mul k x).hasDerivWithinAt)).congr_deriv (by push_cast; ring)
  rw [hasContDirichletBC_iff] at hbc
  refine ⟨v 0, fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;>
    have h1 : φ x * (Real.cos (k * x) : ℂ) - v x * Real.sin (k * x) = 0 := by
      simpa [hbc.1] using hC₁ x hx
  all_goals
    have h2 : φ x * (Real.sin (k * x) : ℂ) + v x * Real.cos (k * x) = v 0 := by
      simpa [hbc.1] using hC₂ x hx
    have ht : (Real.cos (k * x) : ℂ) ^ 2 + Real.sin (k * x) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (k * x)
  · rw [contIntervalPhi_apply]
    linear_combination (Real.cos (k * x) : ℂ) * h1 + (Real.sin (k * x) : ℂ) * h2 - φ x * ht
  · have hmul : (γ : ℂ) * (γ⁻¹ : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ hγ_ne
    rw [contIntervalChi_apply]
    linear_combination -(γ : ℂ) * (Real.sin (k * x) : ℂ) * h1 +
      (γ : ℂ) * (Real.cos (k * x) : ℂ) * h2 - (γ : ℂ) * v x * ht - χ x * hmul

/-- Nontrivial solutions of the continuous Dirichlet Dirac problem satisfy momentum quantization
`k = π * ℓ / L` for some nonzero integer `ℓ`. -/
theorem quantized_of_isContDiracSolOn {L m ε : ℝ} (hL : 0 < L) {φ χ : ℝ → ℂ}
    (hsol : IsContDiracSolOn m ε L φ χ) (hbc : HasContDirichletBC L φ) (hε : |m| < |ε|)
    (hne : ∃ x ∈ Set.Icc 0 L, φ x ≠ 0) :
    ∃ ℓ : ℤ, ℓ ≠ 0 ∧ Real.sqrt (ε ^ 2 - m ^ 2) = Real.pi * ℓ / L := by
  obtain ⟨A, hφ, _⟩ := eq_contInterval_of_isContDiracSolOn hL hsol hbc hε
  have hA : A ≠ 0 := fun h0 ↦ by
    obtain ⟨x, hx, hfx⟩ := hne; exact hfx (by rw [hφ x hx, h0, contIntervalPhi_apply, zero_mul])
  refine quantized_of_mul_sin_eq_zero hL hε hA ?_
  rw [← contIntervalPhi_apply, ← hφ L (right_mem_Icc.2 hL.le), (hasContDirichletBC_iff.mp hbc).2]

private lemma intervalIntegral_eq_of_ae_on_Ioo {L : ℝ} {f g : ℝ → ℂ}
    (hae : f =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 L)] g) {t : ℝ} (ht : t ∈ Set.Icc 0 L) :
    ∫ s in (0 : ℝ)..t, f s = ∫ s in (0 : ℝ)..t, g s := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(MeasureTheory.ae_restrict_iff' measurableSet_Ioo).1 hae,
    MeasureTheory.volume.ae_ne t] with s hs hst hI
  rw [uIoc_of_le ht.1] at hI; exact hs ⟨hI.1, lt_of_lt_of_le (lt_of_le_of_ne hI.2 hst) ht.2⟩

/-- Regularity bridge: the clamped continuous representative `(f, g)` of any
`IsH1DiracEigenpair hL m ε φ χ` solves `IsContDiracSolOn` and `HasContDirichletBC`. -/
theorem isContDiracSolOn_intervalRepresentative_of_isH1DiracEigenpair {L : ℝ} (hL : 0 < L)
    {m ε : ℝ} {φ χ : TauCeti.W12Complex MeasureTheory.volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩}
    (heig : IsH1DiracEigenpair hL m ε φ χ) :
    let f : ℝ → ℂ := fun t ↦ TauCeti.W12Complex.intervalRepresentative hL φ (projIcc 0 L hL.le t)
    let g : ℝ → ℂ := fun t ↦ TauCeti.W12Complex.intervalRepresentative hL χ (projIcc 0 L hL.le t)
    IsContDiracSolOn m ε L f g ∧ HasContDirichletBC L f := by
  intro f g; rw [isH1DiracEigenpair_def] at heig; obtain ⟨hae, htrace⟩ := heig
  have hdf : deriv f =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 L)]
      fun x ↦ ((ε + m : ℝ) : ℂ) * g x := by
    filter_upwards [TauCeti.W12Complex.grad_ae_eq_deriv_intervalRepresentative hL φ,
      TauCeti.W12Complex.value_ae_eq_intervalRepresentative hL χ, hae] with x hgf hvχ hsys
    dsimp only [f, g] at *; rw [← hgf, ← hvχ]; push_cast; linear_combination hsys.2
  have hdg : deriv g =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 L)]
      fun x ↦ -((ε - m : ℝ) : ℂ) * f x := by
    filter_upwards [TauCeti.W12Complex.grad_ae_eq_deriv_intervalRepresentative hL χ,
      TauCeti.W12Complex.value_ae_eq_intervalRepresentative hL φ, hae] with x hgg hvφ hsys
    dsimp only [f, g] at *; rw [← hgg, ← hvφ]; push_cast; linear_combination -hsys.1
  have hGc : Continuous (fun s ↦ ((ε + m : ℝ) : ℂ) * g s) := continuous_const.mul
    ((TauCeti.W12Complex.intervalRepresentative hL χ).continuous.comp continuous_projIcc)
  have hFc : Continuous (fun s ↦ -((ε - m : ℝ) : ℂ) * f s) := continuous_const.mul
    ((TauCeti.W12Complex.intervalRepresentative hL φ).continuous.comp continuous_projIcc)
  have hint (u) {F : ℝ → ℂ} (hFc' : Continuous F)
      (hdu : deriv (fun t ↦ TauCeti.W12Complex.intervalRepresentative hL u
        (projIcc 0 L hL.le t)) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 L)] F)
      {x : ℝ} (hx : x ∈ Set.Icc 0 L) :
      HasDerivWithinAt (fun t ↦ TauCeti.W12Complex.intervalRepresentative hL u
        (projIcc 0 L hL.le t)) (F x) (Set.Icc 0 L) x := by
    have hftc : ∀ t ∈ Set.Icc 0 L, TauCeti.W12Complex.intervalRepresentative hL u
        (projIcc 0 L hL.le t) = TauCeti.W12Complex.intervalRepresentative hL u
        (projIcc 0 L hL.le 0) + ∫ s in (0 : ℝ)..t, F s := fun t ht ↦ by
      have hs := (TauCeti.W12Complex.isInH1Interval_intervalRepresentative hL u)
        |>.integral_deriv_eq_sub (left_mem_Icc.2 hL.le) ht
      rw [intervalIntegral_eq_of_ae_on_Ioo hdu ht] at hs; linear_combination -hs
    exact ((intervalIntegral.integral_hasDerivAt_right (hFc'.intervalIntegrable 0 x)
      hFc'.stronglyMeasurable.stronglyMeasurableAtFilter hFc'.continuousAt).const_add
      _).hasDerivWithinAt.congr hftc (hftc x hx)
  refine ⟨?_, ?_⟩
  · rw [isContDiracSolOn_def]; intro x hx
    exact ⟨_, _, hint φ hGc hdf hx, hint χ hFc hdg hx, by push_cast; ring, by push_cast; ring⟩
  · rw [hasContDirichletBC_iff]
    rw [TauCeti.W12Complex.intervalTraceL_apply, Prod.ext_iff] at htrace
    exact ⟨by simpa only [f, projIcc_of_mem hL.le (left_mem_Icc.2 hL.le)] using htrace.1,
      by simpa only [f, projIcc_of_mem hL.le (right_mem_Icc.2 hL.le)] using htrace.2⟩

/-- Completeness in `H¹((0, L), ℂ)`: any `IsH1DiracEigenpair hL m ε φ χ` with `|m| < |ε|` has its
continuous representatives equal to `(contIntervalPhi A k, contIntervalChi A m k ε)` on
`[0, L]` with `k = √(ε ^ 2 - m ^ 2)`. -/
theorem eq_contInterval_of_isH1DiracEigenpair {L : ℝ} (hL : 0 < L) {m ε : ℝ}
    {φ χ : TauCeti.W12Complex MeasureTheory.volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩}
    (heig : IsH1DiracEigenpair hL m ε φ χ) (hε : |m| < |ε|) :
    let k : ℝ := Real.sqrt (ε ^ 2 - m ^ 2)
    ∃ A : ℂ, (∀ t : Set.Icc 0 L,
        TauCeti.W12Complex.intervalRepresentative hL φ t = contIntervalPhi A k t.1) ∧
      (∀ t : Set.Icc 0 L,
        TauCeti.W12Complex.intervalRepresentative hL χ t = contIntervalChi A m k ε t.1) := by
  intro k
  obtain ⟨hsol, hbc⟩ := isContDiracSolOn_intervalRepresentative_of_isH1DiracEigenpair hL heig
  obtain ⟨A, hφ, hχ⟩ := eq_contInterval_of_isContDiracSolOn hL hsol hbc hε
  exact ⟨A, fun t ↦ by simpa only [projIcc_of_mem hL.le t.property] using hφ t.1 t.property,
    fun t ↦ by simpa only [projIcc_of_mem hL.le t.property] using hχ t.1 t.property⟩

/-- Momentum quantization for nontrivial `H¹((0, L), ℂ)` Dirac eigenpairs with `|m| < |ε|`. -/
theorem quantized_of_isH1DiracEigenpair {L : ℝ} (hL : 0 < L) {m ε : ℝ}
    {φ χ : TauCeti.W12Complex MeasureTheory.volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩}
    (heig : IsH1DiracEigenpair hL m ε φ χ) (hε : |m| < |ε|) (hne : φ ≠ 0 ∨ χ ≠ 0) :
    ∃ ℓ : ℤ, ℓ ≠ 0 ∧ Real.sqrt (ε ^ 2 - m ^ 2) = Real.pi * ℓ / L := by
  obtain ⟨A, hφ, hχ⟩ := eq_contInterval_of_isH1DiracEigenpair hL heig hε
  have hw0 (u : TauCeti.W12Complex MeasureTheory.volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩)
      (hu : ∀ t : Set.Icc 0 L, TauCeti.W12Complex.intervalRepresentative hL u t = 0) : u = 0 :=
    TauCeti.W12Complex.ext_value (MeasureTheory.Lp.ext <| by
      filter_upwards [TauCeti.W12Complex.value_ae_eq_intervalRepresentative hL u,
        MeasureTheory.Lp.coeFn_zero ℂ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 L))] with
        x hx hz
      rw [← TauCeti.W12Complex.valueL_apply 0, map_zero, hz, Pi.zero_apply, hx,
        hu (projIcc 0 L hL.le x)])
  have hA : A ≠ 0 := fun h0 ↦ hne.elim
    (· (hw0 φ fun t ↦ by rw [hφ t, h0, contIntervalPhi_apply, zero_mul]))
    (· (hw0 χ fun t ↦ by rw [hχ t, h0, contIntervalChi_apply, zero_mul, zero_mul]))
  have htr := ((isH1DiracEigenpair_def hL m ε φ χ).mp heig).2
  simp only [TauCeti.W12Complex.intervalTraceL_apply, Prod.ext_iff] at htr
  exact quantized_of_mul_sin_eq_zero hL hε hA (by
    rw [← contIntervalPhi_apply, ← hφ ⟨L, right_mem_Icc.2 hL.le⟩, htr.2])

/-! ### 3. Discrete Finite-Chain Solution and Eigenvalues -/

private lemma sin_sub_sin_symm (θ r : ℝ) :
    Real.sin (θ + r) - Real.sin (θ - r) = 2 * Real.cos θ * Real.sin r := by
  rw [Real.sin_add, Real.sin_sub]; ring

private lemma cos_sub_cos_symm (θ r : ℝ) :
    Real.cos (θ + r) - Real.cos (θ - r) = -2 * Real.sin θ * Real.sin r := by
  rw [Real.cos_add, Real.cos_sub]; ring

/-- Discrete upper spinor component $\phi^{(a)}(x_n^{(a)}) = A \sin(g(a) x_n^{(a)})$. -/
noncomputable def discreteIntervalPhi (A : ℂ) (k a : ℝ) (n : ℕ) : ℂ :=
  A * Real.sin (discreteWaveNumber k a * latticePoint a n)
/-- Definitional unfolding of `discreteIntervalPhi`. -/
lemma discreteIntervalPhi_def (A : ℂ) (k a : ℝ) (n : ℕ) : discreteIntervalPhi A k a n =
    A * Real.sin (discreteWaveNumber k a * latticePoint a n) := by rw [discreteIntervalPhi]
/-- Pointwise evaluation of `discreteIntervalPhi`. -/
@[simp, grind =] lemma discreteIntervalPhi_apply (A : ℂ) (k a : ℝ) (n : ℕ) :
    discreteIntervalPhi A k a n = A * Real.sin (discreteWaveNumber k a * latticePoint a n) := by
  rw [discreteIntervalPhi_def]

/-- Discrete lower spinor $\chi^{(a)}(x_n^{(a)}) = A \gamma \cos(g(a) x_n^{(a)} - r(a))$. -/
noncomputable def discreteIntervalChi (A : ℂ) (m k ε a : ℝ) (n : ℕ) : ℂ :=
  A * diracGamma m k ε * Real.cos (discreteWaveNumber k a * latticePoint a n - discreteShift k a)
/-- Definitional unfolding of `discreteIntervalChi`. -/
lemma discreteIntervalChi_def (A : ℂ) (m k ε a : ℝ) (n : ℕ) :
    discreteIntervalChi A m k ε a n = A * diracGamma m k ε *
      Real.cos (discreteWaveNumber k a * latticePoint a n - discreteShift k a) := by
  rw [discreteIntervalChi]
/-- Pointwise evaluation of `discreteIntervalChi`. -/
@[simp, grind =] lemma discreteIntervalChi_apply (A : ℂ) (m k ε a : ℝ) (n : ℕ) :
    discreteIntervalChi A m k ε a n = A * diracGamma m k ε *
      Real.cos (discreteWaveNumber k a * latticePoint a n - discreteShift k a) := by
  rw [discreteIntervalChi_def]

/-- Discrete momentum eigenvalue $k_\ell = \frac{2}{a}\sin[\pi \ell / (2(N-1))]$. -/
noncomputable def discreteMomentumEigenval (a : ℝ) (N : ℕ) (ℓ : ℤ) : ℝ :=
  (2 / a) * Real.sin (Real.pi * ℓ / (2 * ((N : ℝ) - 1)))
/-- Definitional unfolding of `discreteMomentumEigenval`. -/
lemma discreteMomentumEigenval_def (a : ℝ) (N : ℕ) (ℓ : ℤ) : discreteMomentumEigenval a N ℓ =
    (2 / a) * Real.sin (Real.pi * ℓ / (2 * ((N : ℝ) - 1))) := by rw [discreteMomentumEigenval]
/-- Pointwise evaluation of `discreteMomentumEigenval`. -/
@[simp, grind =] lemma discreteMomentumEigenval_apply (a : ℝ) (N : ℕ) (ℓ : ℤ) :
    discreteMomentumEigenval a N ℓ =
      (2 / a) * Real.sin (Real.pi * ℓ / (2 * ((N : ℝ) - 1))) := by
  rw [discreteMomentumEigenval_def]

/-- Discrete energy eigenvalue $\varepsilon_\ell = \sqrt{k_\ell^2 + m^2}$. -/
noncomputable def discreteEnergyEigenval (m a : ℝ) (N : ℕ) (ℓ : ℤ) : ℝ :=
  diracEnergy m (discreteMomentumEigenval a N ℓ)
/-- Definitional unfolding of `discreteEnergyEigenval`. -/
lemma discreteEnergyEigenval_def (m a : ℝ) (N : ℕ) (ℓ : ℤ) : discreteEnergyEigenval m a N ℓ =
    diracEnergy m (discreteMomentumEigenval a N ℓ) := by rw [discreteEnergyEigenval]
/-- Pointwise evaluation of `discreteEnergyEigenval`. -/
@[simp, grind =] lemma discreteEnergyEigenval_apply (m a : ℝ) (N : ℕ) (ℓ : ℤ) :
    discreteEnergyEigenval m a N ℓ = diracEnergy m (discreteMomentumEigenval a N ℓ) := by
  rw [discreteEnergyEigenval_def]

/-- Phase identity `discreteWaveNumber k a * latticePoint a n = 2 * n * discreteShift k a`. -/
lemma discreteWaveNumber_mul_latticePoint (k : ℝ) {a : ℝ} (ha : a ≠ 0) (n : ℕ) :
    discreteWaveNumber k a * latticePoint a n = 2 * (n : ℝ) * discreteShift k a := by
  rw [latticePoint_def, show discreteWaveNumber k a * ((n : ℝ) * a) =
    (n : ℝ) * (discreteWaveNumber k a * a) by ring, discreteWaveNumber_mul_step ha]; ring

/-- The discrete analytical ansatz satisfies the discrete Dirac difference equations at every
site `n ≥ 1` whenever `a ≠ 0`, `k ≠ 0`, `|k * a| ≤ 2`, and `ε ^ 2 = k ^ 2 + m ^ 2`. -/
theorem isDiscreteDiracEqAt_discreteInterval (A : ℂ) {m k ε a : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (ha : a ≠ 0) (hk : k ≠ 0) (hka : |k * a| ≤ 2)
    (hε : ε ^ 2 = k ^ 2 + m ^ 2) :
    IsDiscreteDiracEqAt m ε a (discreteIntervalPhi A k a) (discreteIntervalChi A m k ε a) n := by
  rw [isDiscreteDiracEqAt_def]
  set g := discreteWaveNumber k a; set r := discreteShift k a; set x := latticePoint a n
  have hstep : g * a = 2 * r := discreteWaveNumber_mul_step ha
  have hsinr : Real.sin r = k * a / 2 := sin_discreteShift hka
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  simp only [discreteIntervalPhi_apply, discreteIntervalChi_apply, ← mul_sub]
  refine ⟨hn, ?_, ?_⟩
  · have hdiff : (Real.cos (g * latticePoint a (n + 1) - r) : ℂ) - Real.cos (g * x - r) =
        -((k : ℂ) * a) * Real.sin (g * x) := by
      have hR := cos_sub_cos_symm (g * x) r
      rw [show g * x + r = g * latticePoint a (n + 1) - r by rw [latticePoint_succ]; linarith,
        hsinr] at hR
      exact_mod_cast (by linarith [hR] :
        Real.cos (g * latticePoint a (n + 1) - r) - Real.cos (g * x - r) =
          -(k * a) * Real.sin (g * x))
    have hc : (m : ℂ) + k * diracGamma m k ε = ε := by exact_mod_cast mass_add_mul_diracGamma m hk
    rw [hdiff]; dsimp only [g, x]; field_simp [haC]
    linear_combination A * (Real.sin (discreteWaveNumber k a * latticePoint a n) : ℂ) * hc
  · have hsucc := latticePoint_succ a (n - 1); rw [Nat.sub_add_cancel hn] at hsucc
    have hdiff : (Real.sin (g * x) : ℂ) - Real.sin (g * latticePoint a (n - 1)) =
        (k : ℂ) * a * Real.cos (g * x - r) := by
      have harg : g * latticePoint a (n - 1) = g * x - r - r := by
        have : g * x = g * latticePoint a (n - 1) + g * a := by
          dsimp only [x]; rw [hsucc, mul_add]
        linarith
      have hR := sin_sub_sin_symm (g * x - r) r; rw [sub_add_cancel, ← harg, hsinr] at hR
      exact_mod_cast (by linarith [hR] :
        Real.sin (g * x) - Real.sin (g * latticePoint a (n - 1)) = k * a * Real.cos (g * x - r))
    have hc : (k : ℂ) - m * diracGamma m k ε = ε * diracGamma m k ε := by
      exact_mod_cast sub_mass_mul_diracGamma m hk hε
    rw [hdiff]; dsimp only [g, r, x]; field_simp [haC]
    linear_combination A *
      (Real.cos (discreteWaveNumber k a * latticePoint a n - discreteShift k a) : ℂ) * hc

/-- Stability bound `|discreteMomentumEigenval a N ℓ * a| ≤ 2` for `a ≠ 0`. -/
lemma discreteMomentumEigenval_mul_step_abs_le (a : ℝ) (N : ℕ) (ℓ : ℤ) (ha : a ≠ 0) :
    |discreteMomentumEigenval a N ℓ * a| ≤ 2 := by
  rw [discreteMomentumEigenval_def,
    show 2 / a * Real.sin (Real.pi * ℓ / (2 * ((N : ℝ) - 1))) * a =
      2 * Real.sin (Real.pi * ℓ / (2 * ((N : ℝ) - 1))) by field_simp,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [Real.abs_sin_le_one (Real.pi * ℓ / (2 * ((N : ℝ) - 1)))]

/-- Non-vanishing of `discreteMomentumEigenval a N ℓ` for `1 ≤ ℓ ≤ N - 2` when `a ≠ 0` and
`N ≥ 2`. -/
lemma discreteMomentumEigenval_ne_zero {a : ℝ} {N : ℕ} {ℓ : ℤ} (ha : a ≠ 0)
    (hN : 2 ≤ N) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ (N : ℤ) - 2) :
    discreteMomentumEigenval a N ℓ ≠ 0 := by
  rw [discreteMomentumEigenval_def, mul_ne_zero_iff]; refine ⟨div_ne_zero two_ne_zero ha, ?_⟩
  have h2N : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : (0 : ℤ) < ℓ)
  have hℓ_lt : (ℓ : ℝ) < (N : ℝ) - 1 := by exact_mod_cast (by omega : ℓ < (N : ℤ) - 1)
  exact (Real.sin_pos_of_mem_Ioo ⟨by positivity,
    (div_lt_iff₀ (by positivity)).2 (by nlinarith [Real.pi_pos])⟩).ne'

/-- The discrete analytical solution with momentum `discreteMomentumEigenval a N ℓ` satisfies
the discrete Dirichlet boundary conditions for all `N ≥ 2` and `ℓ : ℤ`. -/
theorem hasDiscreteDirichletBC_discreteInterval_of_eigenval (A : ℂ) (a : ℝ) {N : ℕ} (ℓ : ℤ)
    (hN : 2 ≤ N) :
    HasDiscreteDirichletBC N (discreteIntervalPhi A (discreteMomentumEigenval a N ℓ) a) := by
  rw [hasDiscreteDirichletBC_iff]; refine ⟨by simp, ?_⟩
  by_cases ha : a = 0
  · subst ha; simp [latticePoint_def]
  · simp only [discreteIntervalPhi_apply, discreteWaveNumber_mul_latticePoint _ ha (N - 1)]
    set θ := Real.pi * ℓ / (2 * ((N : ℝ) - 1))
    set r := discreteShift (discreteMomentumEigenval a N ℓ) a
    have hsin : Real.sin r = Real.sin θ := by
      rw [sin_discreteShift (discreteMomentumEigenval_mul_step_abs_le a N ℓ ha),
        discreteMomentumEigenval_def]; dsimp only [θ]; field_simp [ha]
    have hNm1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    have h2N : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hNm1_ne : (N : ℝ) - 1 ≠ 0 := by linarith
    obtain ⟨m, hm1 | hm2⟩ := Real.sin_eq_sin_iff.mp hsin
    · rw [show 2 * ((N - 1 : ℕ) : ℝ) * r = ((ℓ - 4 * ((N : ℤ) - 1) * m : ℤ) : ℝ) * Real.pi by
        rw [show r = θ - 2 * m * Real.pi by linarith, hNm1]; dsimp only [θ]
        push_cast; field_simp [hNm1_ne]; ring, Real.sin_int_mul_pi, Complex.ofReal_zero, mul_zero]
    · rw [show 2 * ((N - 1 : ℕ) : ℝ) * r =
          ((2 * ((N : ℤ) - 1) * (2 * m + 1) - ℓ : ℤ) : ℝ) * Real.pi by
        rw [show r = (2 * m + 1) * Real.pi - θ by linarith, hNm1]; dsimp only [θ]
        push_cast; field_simp [hNm1_ne], Real.sin_int_mul_pi, Complex.ofReal_zero, mul_zero]

/-- For `a ≠ 0` and `ℓ : ℤ` with `k_ℓ ≠ 0`, the discrete ansatz at `(k_ℓ, ε_ℓ)` solves the
finite-chain discrete Dirac system on `n = 1, ..., N - 1`. -/
theorem isDiscreteDiracSol_discreteInterval_of_eigenval (A : ℂ) {m a : ℝ} {N : ℕ} (ℓ : ℤ)
    (ha : a ≠ 0) (hk : discreteMomentumEigenval a N ℓ ≠ 0) :
    IsDiscreteDiracSol m (discreteEnergyEigenval m a N ℓ) a N
      (discreteIntervalPhi A (discreteMomentumEigenval a N ℓ) a)
      (discreteIntervalChi A m (discreteMomentumEigenval a N ℓ)
        (discreteEnergyEigenval m a N ℓ) a) := by
  rw [isDiscreteDiracSol_def]; intro n hn _
  refine isDiscreteDiracEqAt_discreteInterval A hn ha hk
    (discreteMomentumEigenval_mul_step_abs_le a N ℓ ha) ?_
  rw [discreteEnergyEigenval_def, diracEnergy_sq]

/-- Nontriviality at site `1` when `A ≠ 0`, `a ≠ 0`, `N ≥ 3`, and `1 ≤ ℓ ≤ N - 2`. -/
theorem discreteIntervalPhi_one_ne_zero {A : ℂ} {a : ℝ} {N : ℕ} {ℓ : ℤ}
    (hA : A ≠ 0) (ha : a ≠ 0) (hN : 3 ≤ N) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ (N : ℤ) - 2) :
    discreteIntervalPhi A (discreteMomentumEigenval a N ℓ) a 1 ≠ 0 := by
  rw [discreteIntervalPhi_apply, discreteWaveNumber_mul_latticePoint _ ha 1,
    Nat.cast_one, mul_one]
  set θ := Real.pi * ℓ / (2 * ((N : ℝ) - 1))
  have h3N : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : (0 : ℤ) < ℓ)
  have hℓ_le : (ℓ : ℝ) ≤ N - 2 := by exact_mod_cast hℓ2
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hθ_lt : θ < Real.pi / 2 := by
    dsimp only [θ]; rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith [Real.pi_pos]
  rw [show discreteShift (discreteMomentumEigenval a N ℓ) a = θ by
    rw [discreteShift_def, discreteMomentumEigenval_def,
      show (2 / a) * Real.sin θ * a / 2 = Real.sin θ by field_simp [ha]]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) hθ_lt.le]
  exact mul_ne_zero hA (Complex.ofReal_ne_zero.mpr
    (Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne')

private lemma discrete_second_order_rec {m ε a : ℝ} {N : ℕ} {φ χ : ℕ → ℂ}
    (ha : a ≠ 0) (hsol : IsDiscreteDiracSol m ε a N φ χ) {n : ℕ} (hn1 : n + 2 ≤ N - 1) :
    φ (n + 2) - 2 * φ (n + 1) + φ n =
      -((ε ^ 2 - m ^ 2 : ℝ) : ℂ) * (a : ℂ) ^ 2 * φ (n + 1) := by
  rw [isDiscreteDiracSol_def] at hsol
  obtain ⟨_, eq1_1, eq2_1⟩ :=
    (isDiscreteDiracEqAt_def m ε a φ χ (n + 1)).mp (hsol (n + 1) (by omega) (by omega))
  obtain ⟨_, _, eq2_2⟩ :=
    (isDiscreteDiracEqAt_def m ε a φ χ (n + 2)).mp (hsol (n + 2) (by omega) hn1)
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have h1 := congrArg ((a : ℂ) * ·) eq1_1; have h2 := congrArg ((a : ℂ) * ·) eq2_1
  have h3 := congrArg ((a : ℂ) * ·) eq2_2; field_simp at h1 h2 h3
  rw [show n + 1 + 1 = n + 2 from rfl] at h1; rw [show n + 1 - 1 = n from rfl] at h2
  rw [show n + 2 - 1 = n + 1 from rfl, show n + 1 + 1 = n + 2 from rfl] at h3
  push_cast; linear_combination h3 - h2 + (a : ℂ) * ((ε : ℂ) + (m : ℂ)) * (-h1)

/-- Completeness for the discrete finite-chain Dirac system: any solution of the discrete
system and Dirichlet boundary conditions with `a > 0`, `m ^ 2 < ε ^ 2`, and
`√(ε ^ 2 - m ^ 2) * a < 2` is proportional to the analytical ansatz. -/
theorem eq_discreteInterval_of_isDiscreteDiracSol {m ε a : ℝ} {N : ℕ} {φ χ : ℕ → ℂ}
    (hN : 2 ≤ N) (ha : 0 < a) (hmε : m ^ 2 < ε ^ 2)
    (hkbound : Real.sqrt (ε ^ 2 - m ^ 2) * a < 2)
    (hsol : IsDiscreteDiracSol m ε a N φ χ) (hbc : HasDiscreteDirichletBC N φ) :
    let k : ℝ := Real.sqrt (ε ^ 2 - m ^ 2)
    ∃ A : ℂ, (∀ n ≤ N - 1, φ n = A * Real.sin (2 * (n : ℝ) * discreteShift k a)) ∧
      (∀ n ≤ N - 1, φ n = discreteIntervalPhi A k a n) ∧
      (∀ n, 1 ≤ n → n ≤ N → χ n = discreteIntervalChi A m k ε a n) := by
  intro k; set r := discreteShift k a
  have hk_sq_pos : 0 < ε ^ 2 - m ^ 2 := by linarith
  have hk_pos : 0 < k := Real.sqrt_pos.mpr hk_sq_pos
  have hk_sq : k ^ 2 = ε ^ 2 - m ^ 2 := Real.sq_sqrt hk_sq_pos.le
  have hka : |k * a| ≤ 2 := by rw [abs_of_pos (mul_pos hk_pos ha)]; exact hkbound.le
  have hr_pos : 0 < r := by
    dsimp only [r]; rw [discreteShift_def]; exact Real.arcsin_pos.mpr (by positivity)
  have hr_lt : r < Real.pi / 2 := by
    dsimp only [r]; rw [discreteShift_def]; exact Real.arcsin_lt_pi_div_two.mpr (by linarith)
  have hsin2r_ne : (Real.sin (2 * r) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  let A : ℂ := φ 1 / (Real.sin (2 * r) : ℂ)
  have hsinr : Real.sin r = k * a / 2 := sin_discreteShift hka
  have hcos2r : 2 - (k * a) ^ 2 = 2 * Real.cos (2 * r) := by
    rw [show 2 * r = r + r by ring, Real.cos_add]; nlinarith [Real.cos_sq_add_sin_sq r, hsinr]
  have hφ_rec : ∀ n ≤ N - 1, φ n = A * (Real.sin (2 * (n : ℝ) * r) : ℂ) := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      match n with
      | 0 => rw [(hasDiscreteDirichletBC_iff.mp hbc).1]; simp
      | 1 => simp only [Nat.cast_one, mul_one]; dsimp [A]; rw [div_mul_cancel₀ _ hsin2r_ne]
      | j + 2 =>
        have h2r : (2 : ℂ) - ((ε ^ 2 - m ^ 2 : ℝ) : ℂ) * (a : ℂ) ^ 2 =
            ((2 * Real.cos (2 * r) : ℝ) : ℂ) := by
          exact_mod_cast (by rw [← hk_sq]; nlinarith [hcos2r] :
            2 - (ε ^ 2 - m ^ 2) * a ^ 2 = 2 * Real.cos (2 * r))
        have htrig : ((2 * Real.cos (2 * r) : ℝ) : ℂ) * Real.sin (2 * ((j + 1 : ℕ) : ℝ) * r) -
            Real.sin (2 * (j : ℝ) * r) = Real.sin (2 * ((j + 2 : ℕ) : ℝ) * r) := by
          exact_mod_cast (by
            rw [show 2 * ((j + 2 : ℕ) : ℝ) * r = 2 * ((j + 1 : ℕ) : ℝ) * r + 2 * r by
                push_cast; ring,
              show 2 * (j : ℝ) * r = 2 * ((j + 1 : ℕ) : ℝ) * r - 2 * r by push_cast; ring,
              Real.sin_add, Real.sin_sub]; ring :
            2 * Real.cos (2 * r) * Real.sin (2 * ((j + 1 : ℕ) : ℝ) * r) -
              Real.sin (2 * (j : ℝ) * r) = Real.sin (2 * ((j + 2 : ℕ) : ℝ) * r))
        rw [show φ (j + 2) = ((2 * Real.cos (2 * r) : ℝ) : ℂ) * φ (j + 1) - φ j by
          rw [← h2r]; linear_combination discrete_second_order_rec ha.ne' hsol hn,
          ih (j + 1) (by omega) (by omega), ih j (by omega) (by omega)]
        linear_combination A * htrig
  have hχ_int : ∀ n, 1 ≤ n → n ≤ N - 1 →
      χ n = discreteIntervalChi A m k ε a n := fun n hn1 hn2 ↦ by
    have heq2 := ((isDiscreteDiracEqAt_def m ε a φ χ n).mp
      ((isDiscreteDiracSol_def m ε a N φ χ).mp hsol n hn1 hn2)).2.2
    have hadd_ne : ε + m ≠ 0 := fun h0 ↦ by
      have := eq_neg_of_add_eq_zero_left h0; rw [this, neg_sq] at hmε; exact lt_irrefl _ hmε
    have haddC : ((ε + m : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hadd_ne
    have hdiff : (Real.sin (2 * (n : ℝ) * r) : ℂ) - Real.sin (2 * ((n - 1 : ℕ) : ℝ) * r) =
        (k : ℂ) * a * Real.cos (2 * (n : ℝ) * r - r) := by
      have hR := sin_sub_sin_symm (2 * (n : ℝ) * r - r) r
      rw [show 2 * (n : ℝ) * r - r + r = 2 * (n : ℝ) * r by ring,
        show 2 * (n : ℝ) * r - r - r = 2 * ((n - 1 : ℕ) : ℝ) * r by
          rw [Nat.cast_sub hn1]; push_cast; ring, hsinr] at hR
      exact_mod_cast (by linarith [hR] :
        Real.sin (2 * (n : ℝ) * r) - Real.sin (2 * ((n - 1 : ℕ) : ℝ) * r) =
          k * a * Real.cos (2 * (n : ℝ) * r - r))
    have hγ_eq : (k : ℂ) / ((ε + m : ℝ) : ℂ) = diracGamma m k ε := by
      exact_mod_cast (eq_div_of_mul_eq hadd_ne
        (diracGamma_mul_add_mass m hk_pos.ne' (by linarith))).symm
    have hsolχ : (a : ℂ) * ((ε + m : ℝ) : ℂ) * χ n = φ n - φ (n - 1) := by
      have h := congrArg ((a : ℂ) * ·) heq2; field_simp [ha.ne'] at h; push_cast
      linear_combination -h
    rw [hφ_rec n hn2, hφ_rec (n - 1) (by omega), ← mul_sub, hdiff] at hsolχ
    rw [discreteIntervalChi_apply, discreteWaveNumber_mul_latticePoint k ha.ne' n, ← hγ_eq]
    apply mul_left_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') haddC)
    rw [hsolχ]; dsimp only [r]; field_simp [haddC]
  refine ⟨A, hφ_rec, fun n hn ↦ by
    rw [hφ_rec n hn, discreteIntervalPhi_apply, discreteWaveNumber_mul_latticePoint k ha.ne' n],
    fun n hn1 hnN ↦ ?_⟩
  rcases eq_or_lt_of_le hnN with rfl | hlt
  · have heq1 := ((isDiscreteDiracEqAt_def m ε a φ χ (n - 1)).mp
      ((isDiscreteDiracSol_def m ε a n φ χ).mp hsol (n - 1) (by omega) le_rfl)).2.1
    simp only [Nat.sub_add_cancel (by omega : 1 ≤ n), (hasDiscreteDirichletBC_iff.mp hbc).2,
      mul_zero, zero_sub, neg_eq_zero, one_div, mul_eq_zero, inv_eq_zero,
      Complex.ofReal_eq_zero, ha.ne', false_or, sub_eq_zero] at heq1
    rw [heq1, hχ_int (n - 1) (by omega) le_rfl]
    simp only [discreteIntervalChi_apply, discreteWaveNumber_mul_latticePoint k ha.ne']
    have hsin0 : A * (Real.sin (2 * ((n - 1 : ℕ) : ℝ) * r) : ℂ) = 0 := by
      rw [← hφ_rec (n - 1) le_rfl, (hasDiscreteDirichletBC_iff.mp hbc).2]
    have hdiff : (Real.cos (2 * (n : ℝ) * r - r) : ℂ) -
        Real.cos (2 * ((n - 1 : ℕ) : ℝ) * r - r) =
        -2 * (Real.sin (2 * ((n - 1 : ℕ) : ℝ) * r) : ℂ) * Real.sin r := by
      have hR := cos_sub_cos_symm (2 * ((n - 1 : ℕ) : ℝ) * r) r
      rw [show 2 * ((n - 1 : ℕ) : ℝ) * r + r = 2 * (n : ℝ) * r - r by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring] at hR
      exact_mod_cast hR
    linear_combination -A * (diracGamma m k ε : ℂ) * hdiff +
      2 * (diracGamma m k ε : ℂ) * (Real.sin r : ℂ) * hsin0
  · exact hχ_int n hn1 (by omega)

/-- Discrete quantization converse: any nontrivial solution of the finite-chain discrete Dirac
Dirichlet problem with `a > 0`, `m ^ 2 < ε ^ 2`, and `√(ε ^ 2 - m ^ 2) * a < 2` satisfies
`(discreteMomentumEigenval a N ℓ) ^ 2 = ε ^ 2 - m ^ 2` for some `1 ≤ ℓ ≤ N - 2`. -/
theorem discrete_quantized_of_isDiscreteDiracSol {m ε a : ℝ} {N : ℕ} {φ χ : ℕ → ℂ}
    (hN : 2 ≤ N) (ha : 0 < a) (hmε : m ^ 2 < ε ^ 2)
    (hkbound : Real.sqrt (ε ^ 2 - m ^ 2) * a < 2)
    (hsol : IsDiscreteDiracSol m ε a N φ χ) (hbc : HasDiscreteDirichletBC N φ)
    (hne : ∃ n, 1 ≤ n ∧ n ≤ N - 2 ∧ φ n ≠ 0) :
    ∃ ℓ : ℤ, 1 ≤ ℓ ∧ ℓ ≤ (N : ℤ) - 2 ∧
      discreteMomentumEigenval a N ℓ = Real.sqrt (ε ^ 2 - m ^ 2) ∧
      discreteMomentumEigenval a N ℓ ^ 2 = ε ^ 2 - m ^ 2 := by
  set k := Real.sqrt (ε ^ 2 - m ^ 2); set r := discreteShift k a
  have hk_sq_pos : 0 < ε ^ 2 - m ^ 2 := by linarith
  have hk_pos : 0 < k := Real.sqrt_pos.mpr hk_sq_pos
  obtain ⟨A, hφ_rec, _, _⟩ := eq_discreteInterval_of_isDiscreteDiracSol hN ha hmε hkbound hsol hbc
  have hA : A ≠ 0 := fun h0 ↦ by
    obtain ⟨n, _, _, hfn⟩ := hne; exact hfn (by rw [hφ_rec n (by omega), h0, zero_mul])
  have hsin0 : Real.sin (2 * ((N - 1 : ℕ) : ℝ) * r) = 0 := by
    have h0 := hφ_rec (N - 1) le_rfl; rw [(hasDiscreteDirichletBC_iff.mp hbc).2] at h0
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h0.symm).resolve_left hA)
  obtain ⟨ℓ, hℓ⟩ := Real.sin_eq_zero_iff.mp hsin0
  have hr_pos : 0 < r := by
    dsimp only [r]; rw [discreteShift_def]; exact Real.arcsin_pos.mpr (by positivity)
  have hr_lt : r < Real.pi / 2 := by
    dsimp only [r]; rw [discreteShift_def]; exact Real.arcsin_lt_pi_div_two.mpr (by linarith)
  have hNm1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by rw [← hNm1]; exact_mod_cast (by omega : 0 < N - 1)
  have hℓ_gt : (0 : ℤ) < ℓ := by
    exact_mod_cast (by nlinarith [Real.pi_pos, hr_pos, hNm1_pos, hNm1, hℓ] : (0 : ℝ) < ℓ)
  have hltZ : ℓ < (N : ℤ) - 1 := by
    exact_mod_cast (by
      push_cast; nlinarith [Real.pi_pos, hr_lt, hNm1_pos, hNm1, hℓ] :
      (ℓ : ℝ) < (((N : ℤ) - 1 : ℤ) : ℝ))
  have hk_eig : discreteMomentumEigenval a N ℓ = k := by
    rw [discreteMomentumEigenval_def, ← show r = Real.pi * ℓ / (2 * ((N : ℝ) - 1)) by
        rw [hNm1] at hℓ; exact eq_div_of_mul_eq (by positivity) (by linarith),
      sin_discreteShift (by rw [abs_of_pos (mul_pos hk_pos ha)]; exact hkbound.le)]
    field_simp [ha.ne']
  exact ⟨ℓ, by omega, by omega, hk_eig, by rw [hk_eig]; exact Real.sq_sqrt hk_sq_pos.le⟩

/-! ### 4. Continuum Limits -/

/-- Continuum limit of discrete momentum eigenvalues: `lim_{N → ∞} k_ℓ(L / N) = π * ℓ / L`. -/
theorem tendsto_discreteMomentumEigenval {L : ℝ} (hL : 0 < L) (ℓ : ℤ) :
    Tendsto (fun N : ℕ ↦ discreteMomentumEigenval (L / N) N ℓ) atTop (𝓝 (Real.pi * ℓ / L)) := by
  by_cases hℓ : ℓ = 0
  · subst hℓ; simp only [discreteMomentumEigenval_apply, Int.cast_zero, mul_zero, zero_div,
      Real.sin_zero]; exact tendsto_const_nhds
  · have hslope : Tendsto (fun y : ℝ ↦ Real.sin y / y) (𝓝[≠] 0) (𝓝 1) := by
      simpa [slope, div_eq_inv_mul] using
        (by simpa using Real.hasDerivAt_sin 0 : HasDerivAt Real.sin 1 0).tendsto_slope_zero
    let θ : ℕ → ℝ := fun N ↦ Real.pi * ℓ / (2 * ((N : ℝ) - 1))
    have hθ : Tendsto θ atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop two_pos
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)),
       eventually_ge_atTop 2 |>.mono fun N hN ↦ by
         have h2N : (2 : ℝ) ≤ N := by exact_mod_cast hN
         exact div_ne_zero (mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hℓ)) (by linarith)⟩
    have hinv := ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)).inv₀
      (by norm_num)
    rw [sub_zero, inv_one] at hinv
    have hprod := ((tendsto_const_nhds (x := Real.pi * ℓ / L)).mul
      (hinv.congr' (eventually_ge_atTop 2 |>.mono fun N hN ↦ by
        have h2N : (2 : ℝ) ≤ N := by exact_mod_cast hN
        rw [one_sub_div (by linarith), inv_div]))).mul (hslope.comp hθ)
    rw [mul_one, mul_one] at hprod
    refine hprod.congr' (eventually_ge_atTop 2 |>.mono fun N hN ↦ ?_)
    have h2N : (2 : ℝ) ≤ N := by exact_mod_cast hN
    simp only [Function.comp_def]; rw [discreteMomentumEigenval_def]; dsimp only [θ]
    field_simp [hL.ne', (by linarith : (N : ℝ) ≠ 0), (by linarith : (N : ℝ) - 1 ≠ 0),
      Int.cast_ne_zero.mpr hℓ, Real.pi_ne_zero]

/-- Continuum limit of discrete energy eigenvalues. -/
theorem tendsto_discreteEnergyEigenval (m : ℝ) {L : ℝ} (hL : 0 < L) (ℓ : ℤ) :
    Tendsto (fun N : ℕ ↦ discreteEnergyEigenval m (L / N) N ℓ)
      atTop (𝓝 (diracEnergy m (Real.pi * ℓ / L))) := by
  simp_rw [discreteEnergyEigenval_def, diracEnergy_def]
  exact (by fun_prop : Continuous fun k : ℝ ↦ Real.sqrt (k ^ 2 + m ^ 2)).continuousAt.tendsto.comp
    (tendsto_discreteMomentumEigenval hL ℓ)

/-- Continuum limit of the discrete upper spinor at a fixed spatial coordinate `X`. -/
theorem tendsto_discreteIntervalPhi_fixed (A : ℂ) (k X : ℝ) :
    Tendsto (fun a : ℝ ↦ A * Real.sin (discreteWaveNumber k a * X))
      (𝓝[≠] 0) (𝓝 (contIntervalPhi A k X)) := by
  simpa only [Function.comp_def, contIntervalPhi_apply] using tendsto_const_nhds.mul
    (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_sin.continuousAt.tendsto.comp
        ((tendsto_discreteWaveNumber k).mul (tendsto_const_nhds (x := X)))))

/-- Continuum limit of the discrete lower spinor at a fixed spatial coordinate `X`. -/
theorem tendsto_discreteIntervalChi_fixed (A : ℂ) (m k ε X : ℝ) :
    Tendsto (fun a : ℝ ↦
        A * diracGamma m k ε * Real.cos (discreteWaveNumber k a * X - discreteShift k a))
      (𝓝[≠] 0) (𝓝 (contIntervalChi A m k ε X)) := by
  have harg := ((tendsto_discreteWaveNumber k).mul (tendsto_const_nhds (x := X))).sub
    ((tendsto_discreteShift k).mono_left nhdsWithin_le_nhds)
  rw [sub_zero] at harg
  simpa only [Function.comp_def, contIntervalChi_apply] using tendsto_const_nhds.mul
    (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_cos.continuousAt.tendsto.comp harg))

/-- Continuum limit of `discreteIntervalPhi` along any sequence `(a i, n i)` with `a i → 0`
(`a i ≠ 0`) and `latticePoint (a i) (n i) → X`. -/
theorem tendsto_discreteIntervalPhi {ι : Type*} {l : Filter ι} (A : ℂ) (k X : ℝ)
    {a : ι → ℝ} {n : ι → ℕ} (ha : Tendsto a l (𝓝[≠] 0))
    (hx : Tendsto (fun i ↦ latticePoint (a i) (n i)) l (𝓝 X)) :
    Tendsto (fun i ↦ discreteIntervalPhi A k (a i) (n i)) l (𝓝 (contIntervalPhi A k X)) := by
  simpa only [Function.comp_def, discreteIntervalPhi_apply, contIntervalPhi_apply] using
    tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_sin.continuousAt.tendsto.comp
        (((tendsto_discreteWaveNumber k).comp ha).mul hx)))

/-- Continuum limit of `discreteIntervalChi` along any sequence `(a i, n i)` with `a i → 0`
(`a i ≠ 0`) and `latticePoint (a i) (n i) → X`. -/
theorem tendsto_discreteIntervalChi {ι : Type*} {l : Filter ι} (A : ℂ) (m k ε X : ℝ)
    {a : ι → ℝ} {n : ι → ℕ} (ha : Tendsto a l (𝓝[≠] 0))
    (hx : Tendsto (fun i ↦ latticePoint (a i) (n i)) l (𝓝 X)) :
    Tendsto (fun i ↦ discreteIntervalChi A m k ε (a i) (n i)) l
      (𝓝 (contIntervalChi A m k ε X)) := by
  have harg := (((tendsto_discreteWaveNumber k).comp ha).mul hx).sub
    ((tendsto_discreteShift k).comp (ha.mono_right nhdsWithin_le_nhds))
  rw [sub_zero] at harg
  simpa only [Function.comp_def, discreteIntervalChi_apply, contIntervalChi_apply] using
    tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_cos.continuousAt.tendsto.comp harg))

/-! ### 5. Concrete Non-Vacuity Witnesses -/

/-- Non-vacuity witness on `[0, 1]` (`L = 1`, `m = 1`, `ℓ = 1`) exhibiting a nontrivial
`H¹((0, 1), ℂ)` Dirac eigenpair. -/
theorem nonvacuity_contInterval_unit :
    ∃ φ χ : TauCeti.W12Complex MeasureTheory.volume ⟨Set.Ioo 0 1, isOpen_Ioo⟩,
      IsH1DiracEigenpair zero_lt_one 1 (diracEnergy 1 Real.pi) φ χ ∧ φ ≠ 0 ∧ χ ≠ 0 := by
  obtain ⟨φ, χ, heig, hφ, hχ⟩ := isH1DiracEigenpair_contInterval zero_lt_one (1 : ℂ)
    (m := 1) (k := Real.pi) (ε := diracEnergy 1 Real.pi) (ℓ := 1)
    Real.pi_ne_zero (diracEnergy_sq 1 Real.pi) (by simp)
  refine ⟨φ, χ, heig, fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have hev := hφ ⟨1 / 2, by norm_num, by norm_num⟩
    rw [← TauCeti.W12Complex.intervalRepresentativeL_apply, h0, map_zero,
      ContinuousMap.zero_apply, contIntervalPhi_apply, one_mul, mul_one_div,
      Real.sin_pi_div_two] at hev; norm_num at hev
  · have hev := hχ ⟨0, by norm_num, by norm_num⟩
    rw [← TauCeti.W12Complex.intervalRepresentativeL_apply, h0, map_zero,
      ContinuousMap.zero_apply, contIntervalChi_apply, one_mul, mul_zero, Real.cos_zero,
      Complex.ofReal_one, mul_one, eq_comm, Complex.ofReal_eq_zero] at hev
    exact diracGamma_ne_zero 1 Real.pi_ne_zero hev

/-- Non-vacuity witness for the finite chain (`N = 10`, `a = 1 / 10`, `m = 1`, `ℓ = 1`). -/
theorem nonvacuity_discreteInterval_unit :
    let k : ℝ := discreteMomentumEigenval (1 / 10 : ℝ) 10 1
    let ε : ℝ := discreteEnergyEigenval 1 (1 / 10 : ℝ) 10 1
    IsDiscreteDiracSol 1 ε (1 / 10) 10
        (discreteIntervalPhi 1 k (1 / 10)) (discreteIntervalChi 1 1 k ε (1 / 10)) ∧
      HasDiscreteDirichletBC 10 (discreteIntervalPhi 1 k (1 / 10)) ∧
      discreteIntervalPhi 1 k (1 / 10) 1 ≠ 0 := by
  intro k ε; have ha : (1 / 10 : ℝ) ≠ 0 := by norm_num
  exact ⟨isDiscreteDiracSol_discreteInterval_of_eigenval 1 1 ha
      (discreteMomentumEigenval_ne_zero ha (by norm_num) (by norm_num) (by norm_num)),
    hasDiscreteDirichletBC_discreteInterval_of_eigenval 1 (1 / 10) 1 (by norm_num),
    discreteIntervalPhi_one_ne_zero one_ne_zero ha (by norm_num) (by norm_num) (by norm_num)⟩

end

end Papers.arxiv_2609_07539
