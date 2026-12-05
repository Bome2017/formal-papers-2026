module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Fring, Marta Reboiro, "Bounded
   Dyson maps and cavity-driven transitions in a time-dependent non-Hermitian spin-boson model",
   arXiv:2605.20019 (v2), https://arxiv.org/abs/2605.20019v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20019.Defs
public import Papers.arxiv_2605_20019.NonSqueezeSpectrum
public import Papers.arxiv_2605_20019.DysonMap
public import Papers.arxiv_2605_20019.EnergySpectrum
public import Papers.arxiv_2605_20019.PerturbationTheory
public import Papers.arxiv_2605_20019.TransitionDefs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Representation Independence, Intertwining, and Exact 2x2 Sector Propagators (§6.4)

Formalizes Section 6.4 (first part: `MovingBoundRev.tex:818-863`) under standard Lean axioms:
Dyson-map invariance of transition amplitudes and probabilities, operator-norm and Fock-core
derivatives of the cavity Dyson map, Dyson–Schrödinger intertwining, uniqueness of Hermitian
cavity Schrödinger solutions, full Schrödinger transition-probability invariance,
self-adjointness and eigenvector action of the $2 \times 2$ block operator `sectorMatrixOp`,
exact constant-background $2 \times 2$ sector propagator `constSectorProp`, and exact reduction
of `firstOrderBlockAmp` to `constBgFirstOrderAmp` and `constBgFirstOrderProb`.
-/

public section

namespace Papers.arxiv_2605_20019

open MeasureTheory
open scoped InnerProductSpace TensorProduct Topology Matrix

/-! ## Part B: §6.4 Representation Independence (`MovingBoundRev.tex:818-863`) -/

section RepresentationAndFirstOrder

/-! ### 1. Dyson-Map Invariance & Intertwining (`MovingBoundRev.tex:824-840`) -/

/-- **Dyson-Map Invariance of Transition Amplitudes (`MovingBoundRev.tex:824-836`)**:
when $\psi(T) = \eta_0(T) \Psi(T)$ and $|\Psi_m^\tau(T)\rangle = \eta_0^{-1}(T)
|\psi_m^\tau(T)\rangle$, the metric inner product
$\langle \Psi_m^\tau(T) | \rho(T) | \Psi(T) \rangle$ coincides identically with the Hermitian
transition amplitude $\langle \psi_m^\tau(T) | \psi(T) \rangle$. -/
theorem cavity_transitionAmp_dyson_invariant (δ : ℝ → ℝ) (T : ℝ) (ψ Ψ : ℝ → SpinHalfBoson)
    (hrel : ψ T = cavityDysonMap (δ T) (Ψ T)) (m : ℕ) (τ : Bool) (afT abT : ℝ) (gT : ℂ) :
    let Ψmt := (cavityDysonMap (δ T)).symm (dressedKet m τ afT abT gT)
    ⟪Ψmt, cavityMetric (δ T) (Ψ T)⟫_ℂ = ⟪dressedKet m τ afT abT gT, ψ T⟫_ℂ := by
  intro Ψmt
  rw [cavityMetric_def, ← dysonMetricCLM_inner_eq, ← cavityDysonMap_def, ← hrel,
    show cavityDysonMap (δ T) Ψmt = dressedKet m τ afT abT gT from
      (cavityDysonMap (δ T)).apply_symm_apply _]

/-- **Dyson-Map Invariance of Transition Probabilities (`MovingBoundRev.tex:834-836`)**. -/
theorem cavity_transitionProb_dyson_invariant (δ : ℝ → ℝ) (T : ℝ) (ψ Ψ : ℝ → SpinHalfBoson)
    (hrel : ψ T = cavityDysonMap (δ T) (Ψ T)) (m : ℕ) (τ : Bool) (afT abT : ℝ) (gT : ℂ) :
    let Ψmt := (cavityDysonMap (δ T)).symm (dressedKet m τ afT abT gT)
    ‖⟪Ψmt, cavityMetric (δ T) (Ψ T)⟫_ℂ‖ ^ 2 = ‖⟪dressedKet m τ afT abT gT, ψ T⟫_ℂ‖ ^ 2 := by
  intro Ψmt
  rw [cavity_transitionAmp_dyson_invariant δ T ψ Ψ hrel m τ afT abT gT]

private lemma spinHalfBoson_ext_tensor {A B : SpinHalfBoson →L[ℂ] SpinHalfBoson}
    (h : ∀ s ψ, A (spinHalfTensorEquiv (s ⊗ₜ[ℂ] ψ)) = B (spinHalfTensorEquiv (s ⊗ₜ[ℂ] ψ))) :
    A = B := ContinuousLinearMap.ext fun x ↦ by
  obtain ⟨u, rfl⟩ := spinHalfTensorEquiv.surjective x
  induction u using TensorProduct.inductionOn with
  | tmul s ψ => exact h s ψ | add _ _ hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]

private noncomputable def cavitySpinLiftCLM :
    (SpinHalf →L[ℂ] SpinHalf) →L[ℂ] (SpinHalfBoson →L[ℂ] SpinHalfBoson) :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ spinHalfBosonMap A (.id ℂ BosonSpace),
      map_add' := fun _ _ ↦ spinHalfBoson_ext_tensor fun _ _ ↦ by
        simp [spinHalfBosonMap_tensor, TensorProduct.add_tmul],
      map_smul' := fun _ _ ↦ spinHalfBoson_ext_tensor fun _ _ ↦ by
        simp [spinHalfBosonMap_tensor, TensorProduct.smul_tmul, map_smul] }
    4 fun A ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ ↦ by
      let T := spinHalfBosonMap A (.id ℂ BosonSpace) φ
      have hcoord (i : Fin 2) : T i = A spinUp i • φ 0 + A spinDown i • φ 1 := by
        have hφ : φ = spinHalfTensorEquiv (spinUp ⊗ₜ[ℂ] φ 0 + spinDown ⊗ₜ[ℂ] φ 1) := by
          apply spinHalfTensorEquiv.symm.injective; simp
        rw [show T = spinHalfBosonMap A (.id ℂ BosonSpace) φ from rfl, hφ, map_add, map_add,
          spinHalfBosonMap_tensor, spinHalfBosonMap_tensor, ContinuousLinearMap.id_apply,
          PiLp.add_apply]; simp
      have hpt (s : SpinHalf) (hs : ‖s‖ = 1) (j i : Fin 2) : ‖A s i • φ j‖ ≤ ‖A‖ * ‖φ‖ := by
        rw [norm_smul]; exact mul_le_mul ((PiLp.norm_apply_le (A s) i).trans (by
          simpa [hs] using A.le_opNorm s)) (PiLp.norm_apply_le φ j) (norm_nonneg _)
          (norm_nonneg _)
      have hterm (i : Fin 2) : ‖T i‖ ≤ 2 * ‖A‖ * ‖φ‖ := by
        rw [hcoord i]; exact (norm_add_le _ _).trans (by
          linarith only [hpt spinUp norm_spinUp 0 i, hpt spinDown norm_spinDown 1 i])
      have hsq : ‖T‖ ^ 2 ≤ (4 * ‖A‖ * ‖φ‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        nlinarith only [hterm 0, hterm 1, norm_nonneg (T 0), norm_nonneg (T 1), norm_nonneg A,
          norm_nonneg φ]
      exact le_of_sq_le_sq hsq (by positivity)

private noncomputable def clmRealApplyLift :
    (SpinHalfBoson →L[ℂ] SpinHalfBoson) →L[ℝ] (SpinHalfBoson →L[ℝ] SpinHalfBoson) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ T.restrictScalars ℝ, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun T ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ by
      change ‖T x‖ ≤ 1 * ‖T‖ * ‖x‖; rw [one_mul]; exact T.le_opNorm x

/-- Operator-norm derivative of the time-dependent cavity Dyson map $s \mapsto \eta_0(s)$. -/
theorem hasDerivAt_cavityDysonMap {δ : ℝ → ℝ} {t δ' : ℝ} (hδ : HasDerivAt δ δ' t) :
    HasDerivAt (fun s ↦ (cavityDysonMap (δ s)).toContinuousLinearMap)
      ((δ' : ℂ) • (spinHalfBosonMap (spinScale spinHalfSu2 (δ t : ℂ) ∘L spinHalfSu2.s0)
        (.id ℂ BosonSpace))) t := by
  rw [show (fun s ↦ (cavityDysonMap (δ s)).toContinuousLinearMap) =
      fun s ↦ cavitySpinLiftCLM (spinScale spinHalfSu2 (δ s : ℂ)) from
      funext fun s ↦ cavityDysonMap_toCLM (δ s)]
  exact ((cavitySpinLiftCLM.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_spinScale spinHalfSu2
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hδ))).congr_deriv
    (by change cavitySpinLiftCLM _ = _; rw [map_smul]; rfl)

/-- Fock-core strong $L^2$ derivative for `dysonFockMap spinHalfSu2 0 0 (δ s)` from
`timeDepDysonEquationHalf`. -/
theorem cavityDyson_fock_hasDerivAt {δ : ℝ → ℝ} {t δ' : ℝ} (hδ : HasDerivAt δ δ' t)
    (x₀ : SpinHalf ⊗[ℂ] fockSpanSubmodule) :
    HasDerivAt (fun s ↦ sbToSpinHalfBoson (dysonFockMap spinHalfSu2 0 0 (δ s : ℂ) x₀))
      (sbToSpinHalfBoson (dysonFockDeriv spinHalfSu2 0 0 0 (δ t : ℂ) 0 (δ' : ℂ) x₀)) t := by
  obtain ⟨deriv_η, hder, _⟩ := timeDepDysonEquationHalf 0 0 0 0 (hasDerivAt_const t (0 : ℝ))
    (hasDerivAt_const t (0 : ℂ)) (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hδ) x₀
  simp_rw [dysonFockOnHalf_def] at hder
  have h1 := tendsto_slope_sbToL2_dysonFockMap spinHalfSu2 (hasDerivAt_const t (0 : ℝ))
    (hasDerivAt_const t (0 : ℂ)) (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hδ) x₀
  have h2 : Filter.Tendsto (slope (fun s ↦ sbToSpinHalfBoson (dysonFockMap spinHalfSu2 0 0
      (δ s : ℂ) x₀)) t) (𝓝[≠] t)
      (𝓝 (sbToSpinHalfBoson (dysonFockDeriv spinHalfSu2 0 0 0 (δ t : ℂ) 0 (δ' : ℂ) x₀))) := by
    rw [sbToSpinHalfBoson_def]
    refine ((spinHalfTensorEquiv.continuous.tendsto _).comp h1).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun s _ ↦ ?_)
    simp only [Function.comp_apply, slope_def_module, Complex.ofRealCLM_apply,
      LinearMap.comp_apply]
    rw [← IsScalarTower.algebraMap_smul ℂ, map_smul, map_sub,
      IsScalarTower.algebraMap_smul ℂ]; rfl
  exact hder.congr_deriv (tendsto_nhds_unique (hasDerivAt_iff_tendsto_slope.mp hder) h2)

/-- Schwartz-core strong $L^2$ derivative for
`s ↦ sbOp (spinScale spinHalfSu2 (δ s : ℂ)) (.id ℂ BosonSchwartz) x₀`. -/
theorem cavityDyson_schwartz_hasDerivAt {δ : ℝ → ℝ} {t δ' : ℝ} (hδ : HasDerivAt δ δ' t)
    (x₀ : SpinBosonSchwartz SpinHalf) :
    HasDerivAt
      (fun s ↦ sbToSpinHalfBoson
        (sbOp (spinScale spinHalfSu2 (δ s : ℂ)) (.id ℂ BosonSchwartz) x₀))
      ((δ' : ℂ) • sbToSpinHalfBoson
        (sbOp (spinScale spinHalfSu2 (δ t : ℂ) ∘L spinHalfSu2.s0) (.id ℂ BosonSchwartz) x₀))
      t := by
  have h1_const := ((clmRealApplyLift.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_cavityDysonMap hδ)).clm_apply
      (hasDerivAt_const t (sbToSpinHalfBoson x₀))).congr_of_eventuallyEq
    (.of_forall fun s ↦ show sbToSpinHalfBoson
        (sbOp (spinScale spinHalfSu2 (δ s : ℂ)) (.id ℂ BosonSchwartz) x₀) =
        ((⇑clmRealApplyLift ∘ fun u ↦ (cavityDysonMap (δ u)).toContinuousLinearMap) s)
          (sbToSpinHalfBoson x₀) from by
      change _ = (cavityDysonMap (δ s)).toContinuousLinearMap (sbToSpinHalfBoson x₀)
      rw [cavityDysonMap_toCLM,
        sbToSpinHalfBoson_sbOp _ (.id ℂ BosonSchwartz) (.id ℂ BosonSpace) (fun _ ↦ rfl)])
  refine h1_const.congr_deriv ?_
  dsimp only [Function.comp_apply]
  change (clmRealApplyLift ((δ' : ℂ) • spinHalfBosonMap
      (spinScale spinHalfSu2 (δ t : ℂ) ∘L spinHalfSu2.s0) (.id ℂ BosonSpace)))
      (sbToSpinHalfBoson x₀) +
    (cavityDysonMap (δ t)).toContinuousLinearMap 0 = _
  change ((δ' : ℂ) • spinHalfBosonMap (spinScale spinHalfSu2 (δ t : ℂ) ∘L spinHalfSu2.s0)
      (.id ℂ BosonSpace)) (sbToSpinHalfBoson x₀) +
    (cavityDysonMap (δ t)).toContinuousLinearMap 0 = _
  rw [smul_apply, map_zero, add_zero,
    sbToSpinHalfBoson_sbOp _ (.id ℂ BosonSchwartz) (.id ℂ BosonSpace) (fun _ ↦ rfl)]

/-- **Cavity Dyson–Schrödinger Intertwining**: if $\Psi$ solves
$i \dot{\Psi} = H_{\mathrm{cav}} \Psi$ on the Schwartz core at time $t$ and the cavity Hermiticity
relations hold, then $\psi(s) = \eta_0(s) \Psi(s)$ solves $i \dot{\psi} = h_{\mathrm{cav}} \psi$
at time $t$. -/
theorem cavityDyson_schrodinger_intertwining {ωf ωb α β g : ℂ} {af ab χ : ℝ} {δ : ℝ → ℝ}
    {t δ' : ℝ} (hδ : HasDerivAt δ δ' t) (haf : ωf + Complex.I * (δ' : ℂ) = (af : ℂ))
    (hab : ωb = (ab : ℂ)) (hg : g = α * Complex.exp (δ t : ℂ))
    (hβ : β = star α * Complex.exp (2 * (δ t : ℂ)))
    (Ψ : ℝ → SpinHalfBoson) (x : ℝ → SpinBosonSchwartz SpinHalf)
    (hx : Ψ t = sbToSpinHalfBoson (x t))
    (hΨ : HasDerivAt Ψ (-Complex.I • sbToSpinHalfBoson
      (cavityNonHermHam spinHalfSu2 ωf ωb α β χ (x t))) t) :
    HasDerivAt (fun s ↦ cavityDysonMap (δ s) (Ψ s)) (-Complex.I • sbToSpinHalfBoson
      (cavityHamHalf af ab g χ
        (sbOp (spinScale spinHalfSu2 (δ t : ℂ)) (.id ℂ BosonSchwartz) (x t)))) t := by
  have hder := (clmRealApplyLift.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_cavityDysonMap hδ)).clm_apply hΨ
  refine hder.congr_deriv ?_
  have h1_const := ((clmRealApplyLift.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_cavityDysonMap hδ)).clm_apply (hasDerivAt_const t (Ψ t))).congr_of_eventuallyEq
    (.of_forall fun s ↦ show sbToSpinHalfBoson
        (sbOp (spinScale spinHalfSu2 (δ s : ℂ)) (.id ℂ BosonSchwartz) (x t)) =
        (cavityDysonMap (δ s)) (Ψ t) from by
      rw [hx]
      change _ = (cavityDysonMap (δ s)).toContinuousLinearMap (sbToSpinHalfBoson (x t))
      rw [cavityDysonMap_toCLM,
        sbToSpinHalfBoson_sbOp _ (.id ℂ BosonSchwartz) (.id ℂ BosonSpace) (fun _ ↦ rfl)])
  have h1 : (clmRealApplyLift ((δ' : ℂ) • spinHalfBosonMap
      (spinScale spinHalfSu2 (δ t : ℂ) ∘L spinHalfSu2.s0) (.id ℂ BosonSpace))) (Ψ t) =
      (δ' : ℂ) • sbToSpinHalfBoson (sbOp (spinScale spinHalfSu2 (δ t : ℂ) ∘L spinHalfSu2.s0)
        (.id ℂ BosonSchwartz) (x t)) := by
    simpa only [map_zero, add_zero] using h1_const.unique (cavityDyson_schwartz_hasDerivAt hδ (x t))
  have h2 : (clmRealApplyLift (cavityDysonMap (δ t)).toContinuousLinearMap)
      (-Complex.I • sbToSpinHalfBoson (cavityNonHermHam spinHalfSu2 ωf ωb α β χ (x t))) =
      -Complex.I • sbToSpinHalfBoson (sbOp (spinScale spinHalfSu2 (δ t : ℂ))
        (.id ℂ BosonSchwartz) (cavityNonHermHam spinHalfSu2 ωf ωb α β χ (x t))) := by
    change (cavityDysonMap (δ t)).toContinuousLinearMap (-Complex.I • _) = _
    rw [map_smul, cavityDysonMap_toCLM,
      sbToSpinHalfBoson_sbOp _ (.id ℂ BosonSchwartz) (.id ℂ BosonSpace) (fun _ ↦ rfl)]
  let η0 := sbOp (spinScale spinHalfSu2 (δ t : ℂ)) (.id ℂ BosonSchwartz)
  have hinv : sbOp (spinScale spinHalfSu2 (-(δ t : ℂ))) (.id ℂ BosonSchwartz) (η0 (x t)) = x t := by
    rw [← LinearMap.comp_apply, ← sbOp_comp, ContinuousLinearMap.comp_id, spinScale_neg_comp,
      show (1 : SpinHalf →L[ℂ] SpinHalf) = .id ℂ SpinHalf from rfl, sbOp_id_id, LinearMap.id_apply]
  have hs0 : (sbOp spinHalfSu2.s0 (.id ℂ BosonSchwartz)) (η0 (x t)) =
      sbOp (spinScale spinHalfSu2 (δ t : ℂ) ∘L spinHalfSu2.s0) (.id ℂ BosonSchwartz) (x t) := by
    have hcomm : spinHalfSu2.s0 ∘L spinScale spinHalfSu2 (δ t : ℂ) =
        spinScale spinHalfSu2 (δ t : ℂ) ∘L spinHalfSu2.s0 := by
      have hc := congrArg (· ∘L spinScale spinHalfSu2 (δ t : ℂ))
        (spinScale_conj_s0 spinHalfSu2 (δ t : ℂ))
      simpa only [ContinuousLinearMap.comp_assoc, spinScale_neg_comp,
        show (1 : SpinHalf →L[ℂ] SpinHalf) = .id ℂ SpinHalf from rfl,
        ContinuousLinearMap.comp_id] using hc.symm
    rw [← LinearMap.comp_apply, ← sbOp_comp, ContinuousLinearMap.id_comp, hcomm]
  have hconj := congrArg (fun u ↦ -Complex.I • sbToSpinHalfBoson u)
    (LinearMap.congr_fun (cavityDyson_conj_nonHermHam spinHalfSu2 (χ := χ) haf hab hg hβ)
      (η0 (x t)))
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, hinv, hs0,
    cavityHermHam_spinHalf] at hconj
  rw [map_add, map_smul, smul_add, smul_smul,
    show (-Complex.I : ℂ) * (Complex.I * (δ' : ℂ)) = (δ' : ℂ) by
      rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]] at hconj
  dsimp only [Function.comp_apply] at h1 h2 ⊢
  rw [h1, h2, add_comm, ← hconj]

/-- Uniqueness of Schwartz-core solutions to the Hermitian cavity Schrödinger equation
$i \dot{\psi} = h_{\mathrm{cav}}(t) \psi$ on $[0, T]$. -/
theorem cavity_propagator_unique (af ab χ : ℝ → ℝ) (g : ℝ → ℂ) {T : ℝ} (hT : 0 ≤ T)
    (ψ₁ ψ₂ : ℝ → SpinHalfBoson) (x₁ x₂ : ℝ → SpinBosonSchwartz SpinHalf)
    (hx₁ : ∀ t ∈ Set.Icc (0 : ℝ) T, ψ₁ t = sbToSpinHalfBoson (x₁ t))
    (hx₂ : ∀ t ∈ Set.Icc (0 : ℝ) T, ψ₂ t = sbToSpinHalfBoson (x₂ t))
    (hψ₁ : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt ψ₁ (-Complex.I • sbToSpinHalfBoson
      (cavityHamHalf (af t) (ab t) (g t) (χ t) (x₁ t))) t)
    (hψ₂ : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt ψ₂ (-Complex.I • sbToSpinHalfBoson
      (cavityHamHalf (af t) (ab t) (g t) (χ t) (x₂ t))) t)
    (hinit : ψ₁ 0 = ψ₂ 0) : ∀ t ∈ Set.Icc (0 : ℝ) T, ψ₁ t = ψ₂ t := by
  let d := fun s ↦ ψ₁ s - ψ₂ s
  have hderiv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) : HasDerivAt (fun s ↦ ‖d s‖ ^ 2) 0 t := by
    have hd : HasDerivAt d (-Complex.I • sbToSpinHalfBoson
        (cavityHamHalf (af t) (ab t) (g t) (χ t) (x₁ t - x₂ t))) t := by
      convert (hψ₁ t ht).sub (hψ₂ t ht) using 1; simp only [map_sub, smul_sub]
    have hns : HasDerivAt (fun s ↦ ‖d s‖ ^ 2) (2 * (⟪d t, -Complex.I • sbToSpinHalfBoson
        (cavityHamHalf (af t) (ab t) (g t) (χ t) (x₁ t - x₂ t))⟫_ℂ).re) t := by
      have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd.inner ℂ hd)
      refine hre.congr_of_eventuallyEq (.of_forall fun s ↦ by
        simp only [Function.comp_apply, Complex.reCLM_apply, inner_self_eq_norm_sq_to_K,
          Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re]) |>.congr_deriv ?_
      rw [Complex.reCLM_apply, Complex.add_re, ← inner_conj_symm (d t), Complex.conj_re]; ring
    refine hns.congr_deriv ?_
    rw [show d t = sbToSpinHalfBoson (x₁ t - x₂ t) by
      simp only [d, hx₁ t ht, hx₂ t ht, map_sub]]
    let u := x₁ t - x₂ t
    let z := ⟪sbToSpinHalfBoson u,
      sbToSpinHalfBoson (cavityHamHalf (af t) (ab t) (g t) (χ t) u)⟫_ℂ
    have hsym := (inner_sbToSpinHalfBoson_cavityHamHalf (af t) (ab t) (g t) (χ t) u u).symm
    have hreal : z.im = 0 := by
      have hstar : star z = z := by
        dsimp only [z]; rw [← starRingEnd_apply, inner_conj_symm]; exact hsym
      have him := congrArg Complex.im hstar
      simp only [Complex.star_def, Complex.conj_im] at him; linarith only [him]
    change 2 * (⟪sbToSpinHalfBoson u, -Complex.I • sbToSpinHalfBoson
      (cavityHamHalf (af t) (ab t) (g t) (χ t) u)⟫_ℂ).re = 0
    rw [inner_smul_right, Complex.mul_re]
    change 2 * ((-Complex.I).re * z.re - (-Complex.I).im * z.im) = 0
    simp only [Complex.neg_re, Complex.I_re, neg_zero, zero_mul, Complex.neg_im, Complex.I_im,
      hreal, mul_zero, sub_self]
  intro t ht
  have hle := (Convex.norm_image_sub_le_of_norm_deriv_le (fun s hs ↦ (hderiv s hs).differentiableAt)
    (fun s hs ↦ by rw [(hderiv s hs).deriv, norm_zero]) (convex_Icc 0 T) (Set.left_mem_Icc.mpr hT)
    ht).trans_eq (zero_mul _)
  rw [norm_le_zero_iff, sub_eq_zero] at hle
  rw [show ‖d 0‖ ^ 2 = 0 by simp only [d, hinit, sub_self, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow], sq_eq_zero_iff, norm_eq_zero] at hle
  exact sub_eq_zero.mp hle

/-- **Representation Independence of Schrödinger Transition Probabilities
(`MovingBoundRev.tex:834-840`)**: if `Ψ` solves the non-Hermitian Schrödinger equation on the
Schwartz core and `ψ` solves the intertwined Hermitian Schrödinger equation with
`ψ 0 = η₀(0) Ψ(0)`, then `ψ t = η₀(t) Ψ(t)` for all `t ∈ [0, T]` and all transition probabilities
at time `T` agree between the metric inner product and the Hermitian inner product. -/
theorem cavity_schrodinger_transitionProb_invariant
    (ωf ωb α β g : ℝ → ℂ) (af ab χ δ δ' : ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hδ : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt δ (δ' t) t)
    (haf : ∀ t ∈ Set.Icc (0 : ℝ) T, ωf t + Complex.I * (δ' t : ℂ) = (af t : ℂ))
    (hab : ∀ t ∈ Set.Icc (0 : ℝ) T, ωb t = (ab t : ℂ))
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) T, g t = α t * Complex.exp (δ t : ℂ))
    (hβ : ∀ t ∈ Set.Icc (0 : ℝ) T, β t = star (α t) * Complex.exp (2 * (δ t : ℂ)))
    (Ψ : ℝ → SpinHalfBoson) (x : ℝ → SpinBosonSchwartz SpinHalf)
    (hx : ∀ t ∈ Set.Icc (0 : ℝ) T, Ψ t = sbToSpinHalfBoson (x t))
    (hΨ : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt Ψ (-Complex.I • sbToSpinHalfBoson
      (cavityNonHermHam spinHalfSu2 (ωf t) (ωb t) (α t) (β t) (χ t) (x t))) t)
    (ψ : ℝ → SpinHalfBoson) (y : ℝ → SpinBosonSchwartz SpinHalf)
    (hy : ∀ t ∈ Set.Icc (0 : ℝ) T, ψ t = sbToSpinHalfBoson (y t))
    (hψ : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt ψ (-Complex.I • sbToSpinHalfBoson
      (cavityHamHalf (af t) (ab t) (g t) (χ t) (y t))) t)
    (hinit : ψ 0 = cavityDysonMap (δ 0) (Ψ 0)) :
    (∀ t ∈ Set.Icc (0 : ℝ) T, ψ t = cavityDysonMap (δ t) (Ψ t)) ∧
      ∀ (m : ℕ) (τ : Bool) (afT abT : ℝ) (gT : ℂ),
        let Ψmt := (cavityDysonMap (δ T)).symm (dressedKet m τ afT abT gT)
        ‖⟪Ψmt, cavityMetric (δ T) (Ψ T)⟫_ℂ‖ ^ 2 = ‖⟪dressedKet m τ afT abT gT, ψ T⟫_ℂ‖ ^ 2 := by
  have hrel : ∀ t ∈ Set.Icc (0 : ℝ) T, ψ t = cavityDysonMap (δ t) (Ψ t) :=
    cavity_propagator_unique af ab χ g hT ψ (fun s ↦ cavityDysonMap (δ s) (Ψ s)) y
      (fun t ↦ sbOp (spinScale spinHalfSu2 (δ t : ℂ)) (.id ℂ BosonSchwartz) (x t)) hy
      (fun t ht ↦ by
        rw [hx t ht]
        change (cavityDysonMap (δ t)).toContinuousLinearMap (sbToSpinHalfBoson (x t)) = _
        rw [cavityDysonMap_toCLM,
          sbToSpinHalfBoson_sbOp _ (.id ℂ BosonSchwartz) (.id ℂ BosonSpace) (fun _ ↦ rfl)])
      hψ
      (fun t ht ↦ cavityDyson_schrodinger_intertwining (hδ t ht) (haf t ht) (hab t ht) (hg t ht)
        (hβ t ht) Ψ x (hx t ht) (hΨ t ht))
      hinit
  refine ⟨hrel, fun m τ afT abT gT ↦ ?_⟩
  exact cavity_transitionProb_dyson_invariant δ T ψ Ψ (hrel T (Set.right_mem_Icc.mpr hT))
    m τ afT abT gT

private lemma spinUpBosonCLM_norm (f : BosonSpace) :
    ‖spinHalfTensorEquiv (spinUp ⊗ₜ[ℂ] f)‖ = ‖f‖ := by
  have hsq : ‖spinHalfTensorEquiv (spinUp ⊗ₜ[ℂ] f)‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [spinHalfTensorEquiv_apply_tmul, spinUp_apply]
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq

private noncomputable def spinUpBosonCLM : BosonSpace →L[ℂ] SpinHalfBoson :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ spinHalfTensorEquiv (spinUp ⊗ₜ[ℂ] f),
      map_add' := fun _ _ ↦ by simp only [TensorProduct.tmul_add, map_add],
      map_smul' := fun _ _ ↦ by simp only [TensorProduct.tmul_smul, map_smul, RingHom.id_apply] }
    1 fun f ↦ (spinUpBosonCLM_norm f).le.trans_eq (one_mul _).symm

private lemma spinUpBosonCLM_apply (f : BosonSpace) :
    spinUpBosonCLM f = spinHalfTensorEquiv (spinUp ⊗ₜ[ℂ] f) := rfl

private lemma sbToSpinHalfBoson_spinUp_tmul (f : BosonSchwartz) :
    sbToSpinHalfBoson (spinUp ⊗ₜ[ℂ] f) = spinUpBosonCLM (f.toLp 2 volume) := by
  rw [sbToSpinHalfBoson_def, LinearMap.comp_apply, sbToL2_tmul, spinUpBosonCLM_apply]
  rfl

private lemma sbToSpinHalfBoson_smul_spinUp_tmul (a : ℂ) (f : BosonSchwartz) :
    sbToSpinHalfBoson ((a • spinUp) ⊗ₜ[ℂ] f) = spinUpBosonCLM (a • f.toLp 2 volume) := by
  rw [TensorProduct.smul_tmul, sbToSpinHalfBoson_spinUp_tmul,
    ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (f := a • f), map_smul, SchwartzMap.toLpCLM_apply]

/-- Non-degenerate joint-hypothesis witness for `cavity_schrodinger_transitionProb_invariant`
with driven squeezing (`χ = 1 ≠ 0`), active Dyson scale (`δ = id`, `δ' = 1 ≠ 0`), and
non-vanishing Schwartz-core trajectories `Ψ 1 ≠ 0`, `ψ 1 ≠ 0` on `[0, 1]`. -/
theorem cavity_schrodinger_transitionProb_invariant_witness :
    let T : ℝ := 1
    let ωf : ℝ → ℂ := fun _ ↦ (2 : ℂ) - Complex.I
    let ωb : ℝ → ℂ := fun _ ↦ 0
    let α : ℝ → ℂ := fun _ ↦ 0
    let β : ℝ → ℂ := fun _ ↦ 0
    let g : ℝ → ℂ := fun _ ↦ 0
    let af : ℝ → ℝ := fun _ ↦ 2
    let ab : ℝ → ℝ := fun _ ↦ 0
    let χ : ℝ → ℝ := fun _ ↦ 1
    let δ : ℝ → ℝ := id
    let δ' : ℝ → ℝ := fun _ ↦ 1
    let y : ℝ → SpinBosonSchwartz SpinHalf := fun t ↦
      (Complex.exp (-Complex.I * (t : ℂ)) • spinUp) ⊗ₜ[ℂ]
        bosonSqueezeSchwartz t (hermiteSchwartzComplex 0)
    let x : ℝ → SpinBosonSchwartz SpinHalf := fun t ↦
      sbOp (spinScale spinHalfSu2 (-(t : ℂ))) (.id ℂ BosonSchwartz) (y t)
    let ψ : ℝ → SpinHalfBoson := fun t ↦ sbToSpinHalfBoson (y t)
    let Ψ : ℝ → SpinHalfBoson := fun t ↦ sbToSpinHalfBoson (x t)
    (0 : ℝ) < T ∧ χ 1 ≠ 0 ∧ δ 1 ≠ 0 ∧ Ψ 1 ≠ 0 ∧ ψ 1 ≠ 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt δ (δ' t) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, ωf t + Complex.I * (δ' t : ℂ) = (af t : ℂ)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, ωb t = (ab t : ℂ)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, g t = α t * Complex.exp (δ t : ℂ)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, β t = star (α t) * Complex.exp (2 * (δ t : ℂ))) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt Ψ (-Complex.I • sbToSpinHalfBoson
        (cavityNonHermHam spinHalfSu2 (ωf t) (ωb t) (α t) (β t) (χ t) (x t))) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt ψ (-Complex.I • sbToSpinHalfBoson
        (cavityHamHalf (af t) (ab t) (g t) (χ t) (y t))) t) ∧
      ψ 0 = cavityDysonMap (δ 0) (Ψ 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, ψ t = cavityDysonMap (δ t) (Ψ t)) ∧
      ∀ (m : ℕ) (τ : Bool) (afT abT : ℝ) (gT : ℂ),
        let Ψmt := (cavityDysonMap (δ T)).symm (dressedKet m τ afT abT gT)
        ‖⟪Ψmt, cavityMetric (δ T) (Ψ T)⟫_ℂ‖ ^ 2 = ‖⟪dressedKet m τ afT abT gT, ψ T⟫_ℂ‖ ^ 2 := by
  intro T ωf ωb α β g af ab χ δ δ' y x ψ Ψ
  have hdrv1 : cavityDriveBoson 1 = Complex.I • bosonSqueezeGen := by
    rw [cavityDriveBoson_def, bosonSqueezeGen_def, smul_smul]; congr 1; push_cast; ring
  have hx_eq (s : ℝ) : x s = (Complex.exp ((-(1 / 2 : ℂ) - Complex.I) * (s : ℂ)) • spinUp) ⊗ₜ[ℂ]
      bosonSqueezeSchwartz s (hermiteSchwartzComplex 0) := by
    simp only [x, y, sbOp_tmul, ContinuousLinearMap.id_apply, map_smul, spinHalfScale_spinUp,
      smul_smul, ← Complex.exp_add]
    congr 2; ring
  have hψ_eq : ψ = fun s : ℝ ↦ spinUpBosonCLM (Complex.exp (-Complex.I * (s : ℂ)) •
      bosonSqueezeLp s ((hermiteSchwartzComplex 0).toLp 2 volume)) := funext fun s ↦ by
    dsimp only [ψ, y]
    rw [sbToSpinHalfBoson_smul_spinUp_tmul, bosonSqueezeSchwartz_toLp]
  have hΨ_eq : Ψ = fun s : ℝ ↦ spinUpBosonCLM
      (Complex.exp ((-(1 / 2 : ℂ) - Complex.I) * (s : ℂ)) •
        bosonSqueezeLp s ((hermiteSchwartzComplex 0).toLp 2 volume)) := funext fun s ↦ by
    dsimp only [Ψ]; rw [hx_eq s, sbToSpinHalfBoson_smul_spinUp_tmul, bosonSqueezeSchwartz_toLp]
  have hψ_nz : ψ 1 ≠ 0 := by
    rw [hψ_eq]
    intro h0
    have hnorm := congrArg norm h0
    dsimp only at hnorm
    rw [spinUpBosonCLM_apply, spinUpBosonCLM_norm, norm_zero, norm_smul, Complex.norm_exp,
      show (-Complex.I * ((1 : ℝ) : ℂ)).re = 0 by simp, Real.exp_zero, one_mul,
      LinearIsometryEquiv.norm_map, hermiteSchwartzComplex_toLp,
      TauCeti.norm_hermiteFunctionLp] at hnorm
    exact one_ne_zero hnorm
  have hΨ_nz : Ψ 1 ≠ 0 := by
    rw [hΨ_eq]
    intro h0
    have hnorm := congrArg norm h0
    dsimp only at hnorm
    rw [spinUpBosonCLM_apply, spinUpBosonCLM_norm, norm_zero, norm_smul, Complex.norm_exp,
      LinearIsometryEquiv.norm_map, hermiteSchwartzComplex_toLp,
      TauCeti.norm_hermiteFunctionLp, mul_one] at hnorm
    exact (Real.exp_pos _).ne' hnorm
  have hδ : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt δ (δ' t) t := fun t _ ↦ hasDerivAt_id t
  have haf : ∀ t ∈ Set.Icc (0 : ℝ) T, ωf t + Complex.I * (δ' t : ℂ) = (af t : ℂ) := fun _ _ ↦ by
    simp [ωf, δ', af]
  have hab : ∀ t ∈ Set.Icc (0 : ℝ) T, ωb t = (ab t : ℂ) := fun _ _ ↦ rfl
  have hg : ∀ t ∈ Set.Icc (0 : ℝ) T, g t = α t * Complex.exp (δ t : ℂ) := fun _ _ ↦ by
    simp [g, α]
  have hβ : ∀ t ∈ Set.Icc (0 : ℝ) T, β t = star (α t) * Complex.exp (2 * (δ t : ℂ)) :=
    fun _ _ ↦ by simp [β, α]
  have hΨ : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt Ψ (-Complex.I • sbToSpinHalfBoson
      (cavityNonHermHam spinHalfSu2 (ωf t) (ωb t) (α t) (β t) (χ t) (x t))) t := by
    intro t _
    have hc : HasDerivAt (fun s : ℝ ↦ Complex.exp ((-(1 / 2 : ℂ) - Complex.I) * (s : ℂ)))
        ((-(1 / 2 : ℂ) - Complex.I) *
          Complex.exp ((-(1 / 2 : ℂ) - Complex.I) * (t : ℂ))) t :=
      (((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_id t)).const_mul (-(1 / 2 : ℂ) - Complex.I)).cexp).congr_deriv
        (by simp [mul_comm])
    have hbs := hasDerivAt_bosonSqueezeLp (hasDerivAt_id t) (hermiteSchwartzComplex 0)
    have hder := ((spinUpBosonCLM.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (hc.smul hbs)).congr_of_eventuallyEq (.of_forall fun s ↦
        show Ψ s = _ from by rw [hΨ_eq]; rfl)
    refine hder.congr_deriv ?_
    change spinUpBosonCLM _ = _
    dsimp only [id_eq, ωf, ωb, α, β, χ]
    rw [hx_eq t, cavityNonHermHam_apply, schutteHam_apply]
    simp only [sbOp_tmul, ContinuousLinearMap.id_apply, spinHalfSu2_s0, spinHalfSu2_sp,
      spinHalfSu2_sm, map_smul, spinHalfS0_spinUp, spinHalfSp_spinUp, spinHalfSm_spinUp,
      TensorProduct.zero_tmul, zero_mul, zero_smul, smul_zero, add_zero, hdrv1, smul_apply,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul, smul_smul, map_add]
    rw [smul_add, sbToSpinHalfBoson_spinUp_tmul, sbToSpinHalfBoson_spinUp_tmul,
      smul_smul, smul_smul, bosonSqueezeSchwartz_toLp, add_comm, Complex.ofReal_one, mul_one]
    refine congrArg₂ (· + ·) (congrArg (· • _) ?_) (congrArg (· • _) ?_)
    · linear_combination -(1 / 2 : ℂ) * Complex.exp ((-(1 / 2 : ℂ) - Complex.I) * (t : ℂ)) *
        Complex.I_sq
    · linear_combination Complex.exp ((-(1 / 2 : ℂ) - Complex.I) * (t : ℂ)) * Complex.I_sq
  have hψ : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt ψ (-Complex.I • sbToSpinHalfBoson
      (cavityHamHalf (af t) (ab t) (g t) (χ t) (y t))) t := by
    intro t _
    have hc : HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * (s : ℂ)))
        (-Complex.I * Complex.exp (-Complex.I * (t : ℂ))) t :=
      (((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_id t)).const_mul (-Complex.I)).cexp).congr_deriv (by simp [mul_comm])
    have hbs := hasDerivAt_bosonSqueezeLp (hasDerivAt_id t) (hermiteSchwartzComplex 0)
    have hder := ((spinUpBosonCLM.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (hc.smul hbs)).congr_of_eventuallyEq (.of_forall fun s ↦
        show ψ s = _ from by rw [hψ_eq]; rfl)
    refine hder.congr_deriv ?_
    change spinUpBosonCLM _ = _
    dsimp only [id_eq, af, ab, g, χ, y]
    rw [← cavityHermHam_spinHalf, cavityHermHam_apply, nonSqueezeHam_tmul]
    simp only [spinHalfSu2_s0, spinHalfSu2_sp, spinHalfSu2_sm, map_smul, spinHalfS0_spinUp,
      spinHalfSp_spinUp, spinHalfSm_spinUp, TensorProduct.zero_tmul, Complex.ofReal_zero,
      star_zero, zero_mul, zero_smul, smul_zero, add_zero, sbOp_tmul, ContinuousLinearMap.id_apply,
      hdrv1, smul_apply, TensorProduct.tmul_smul, TensorProduct.smul_tmul, smul_smul, map_add]
    rw [smul_add, sbToSpinHalfBoson_spinUp_tmul, sbToSpinHalfBoson_spinUp_tmul,
      smul_smul, smul_smul, bosonSqueezeSchwartz_toLp, add_comm, Complex.ofReal_one, mul_one]
    refine congrArg₂ (· + ·) (congrArg (· • _) ?_) (congrArg (· • _) ?_)
    · push_cast; ring
    · linear_combination Complex.exp (-Complex.I * (t : ℂ)) * Complex.I_sq
  have hinit : ψ 0 = cavityDysonMap (δ 0) (Ψ 0) := by
    have h0 : x 0 = y 0 := by
      simp only [x, neg_zero, Complex.ofReal_zero, spinScale_zero,
        show (1 : SpinHalf →L[ℂ] SpinHalf) = .id ℂ SpinHalf from rfl, sbOp_id_id,
        LinearMap.id_apply]
    dsimp only [ψ, Ψ, δ, id_eq]
    rw [h0]
    change _ = (cavityDysonMap 0).toContinuousLinearMap _
    rw [cavityDysonMap_toCLM, Complex.ofReal_zero, spinScale_zero,
      show (1 : SpinHalf →L[ℂ] SpinHalf) = .id ℂ SpinHalf from rfl,
      ← sbToSpinHalfBoson_sbOp _ (.id ℂ BosonSchwartz) (.id ℂ BosonSpace) (fun _ ↦ rfl),
      sbOp_id_id, LinearMap.id_apply]
  have hconc := cavity_schrodinger_transitionProb_invariant ωf ωb α β g af ab χ δ δ'
    (by norm_num) hδ haf hab hg hβ Ψ x (fun _ _ ↦ rfl) hΨ ψ y (fun _ _ ↦ rfl) hψ hinit
  exact ⟨by norm_num, by norm_num, by simp [δ], hΨ_nz, hψ_nz, hδ, haf, hab, hg, hβ, hΨ, hψ,
    hinit, hconc.1, hconc.2⟩

/-! ### 2. Exact $2 \times 2$ Sector Propagator & Constant-Background Reduction
(`MovingBoundRev.tex:844-863`) -/

@[simp] theorem sectorVecSchwartz_dressedSectorVec (n : ℕ) (σ : Bool) (af ab : ℝ) (g : ℂ) :
    sectorVecSchwartz n (dressedSectorVec n σ af ab g) = dressedKetSchwartz n σ af ab g := by
  cases σ <;> simp only [sectorVecSchwartz_def, dressedSectorVec_apply_zero,
    dressedSectorVec_apply_one, uCoeff_true, vCoeff_true, uCoeff_false, vCoeff_false,
    Complex.ofReal_neg, dressedKetSchwartz_true, dressedKetSchwartz_false, mul_comm]

@[simp] theorem sectorVecL2_dressedSectorVec (n : ℕ) (σ : Bool) (af ab : ℝ) (g : ℂ) :
    sectorVecL2 n (dressedSectorVec n σ af ab g) = dressedKet n σ af ab g := by
  rw [← sbToSpinHalfBoson_sectorVecSchwartz, sectorVecSchwartz_dressedSectorVec, ← dressedKet_def]

theorem inner_sectorVecL2 (n : ℕ) (u v : EuclideanSpace ℂ (Fin 2)) :
    ⟪sectorVecL2 n u, sectorVecL2 n v⟫_ℂ = ⟪u, v⟫_ℂ := by
  rw [sectorVecL2_def, sectorVecL2_def]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_ketDown_ketDown, inner_ketDown_ketUp, inner_ketUp_ketDown, inner_ketUp_ketUp,
    ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, starRingEnd_apply]

theorem inner_sectorProjVec (m : ℕ) (u : EuclideanSpace ℂ (Fin 2)) (φ : SpinHalfBoson) :
    ⟪u, sectorProjVec m φ⟫_ℂ = ⟪sectorVecL2 m u, φ⟫_ℂ := by
  rw [sectorVecL2_def, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [inner_add_left, inner_smul_left, sectorProjVec_apply_zero, sectorProjVec_apply_one,
    RCLike.inner_apply, starRingEnd_apply]; ring

private lemma sectorProjVec_sectorVecL2 (n : ℕ) (v : EuclideanSpace ℂ (Fin 2)) :
    sectorProjVec n (sectorVecL2 n v) = v := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [sectorProjVec_def, sectorVecL2_def, inner_add_right, inner_smul_right]

private lemma sectorProjVec_smul (n : ℕ) (c : ℂ) (φ : SpinHalfBoson) :
    sectorProjVec n (c • φ) = c • sectorProjVec n φ := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [sectorProjVec_def, inner_smul_right]

private lemma sectorVecSchwartz_smul (n : ℕ) (c : ℂ) (v : EuclideanSpace ℂ (Fin 2)) :
    sectorVecSchwartz n (c • v) = c • sectorVecSchwartz n v := by
  simp only [sectorVecSchwartz_def, PiLp.smul_apply, smul_eq_mul, smul_add, smul_smul]

private lemma sectorProjVec_nonSqueezeHamHalf (n : ℕ) (af ab : ℝ) (g : ℂ)
    (v : EuclideanSpace ℂ (Fin 2)) :
    sectorProjVec n (sbToSpinHalfBoson (nonSqueezeHamHalf af ab g (sectorVecSchwartz n v))) =
      sectorMatrixOp n af ab g v := by
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [sectorProjVec_def, sectorVecSchwartz_def, nonSqueezeHamHalf_ketDownSchwartz,
      nonSqueezeHamHalf_ketUpSchwartz_succ, inner_add_right, inner_smul_right,
      sectorMatrixOp_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, sectorMatrix_zero_zero, sectorMatrix_zero_one, sectorMatrix_one_zero,
      sectorMatrix_one_one] <;> ring

/-- Self-adjointness of the $2 \times 2$ block matrix operator `sectorMatrixOp n af ab g`. -/
theorem sectorMatrixOp_isSelfAdjoint (n : ℕ) (af ab : ℝ) (g : ℂ) :
    IsSelfAdjoint (sectorMatrixOp n af ab g) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change ⟪sectorMatrixOp n af ab g u, v⟫_ℂ = ⟪u, sectorMatrixOp n af ab g v⟫_ℂ
  have hsymm (x w : EuclideanSpace ℂ (Fin 2)) : ⟪x, sectorMatrixOp n af ab g w⟫_ℂ =
      ⟪sectorVecL2 n x,
        sbToSpinHalfBoson (nonSqueezeHamHalf af ab g (sectorVecSchwartz n w))⟫_ℂ := by
    rw [← sectorProjVec_nonSqueezeHamHalf, inner_sectorProjVec]
  have h2 := congrArg (starRingEnd ℂ) (hsymm v u)
  rw [inner_conj_symm, inner_conj_symm] at h2
  rw [hsymm u v, h2, ← sbToSpinHalfBoson_sectorVecSchwartz n u,
    ← sbToSpinHalfBoson_sectorVecSchwartz n v, inner_sbToSpinHalfBoson_nonSqueezeHamHalf]

/-- Exact eigenvector equation for `sectorMatrixOp` on `dressedSectorVec`. -/
theorem sectorMatrixOp_dressedSectorVec (n : ℕ) (σ : Bool) (af ab : ℝ) (g : ℂ) :
    sectorMatrixOp n af ab g (dressedSectorVec n σ af ab g) =
      (instEnergy n σ af ab g : ℂ) • dressedSectorVec n σ af ab g := by
  rw [← sectorProjVec_nonSqueezeHamHalf, sectorVecSchwartz_dressedSectorVec,
    nonSqueezeHamHalf_dressedKetSchwartz, map_smul, ← dressedKet_def, sectorProjVec_smul,
    ← sectorVecL2_dressedSectorVec, sectorProjVec_sectorVecL2]

/-- Orthonormality of `{dressedSectorVec n true, dressedSectorVec n false}`. -/
theorem dressedSectorVec_orthonormal (n : ℕ) (af ab : ℝ) (g : ℂ) :
    Orthonormal ℂ (fun σ : Bool ↦ dressedSectorVec n σ af ab g) := by
  rw [orthonormal_iff_ite]
  intro τ σ
  rw [← inner_sectorVecL2 n, sectorVecL2_dressedSectorVec, sectorVecL2_dressedSectorVec]
  simpa using (orthonormal_iff_ite.mp (dressedOrthonormal af ab g)) (some (n, τ)) (some (n, σ))

/-- Time derivative of the exact constant-background $2 \times 2$ sector propagator
$\mathcal{U}_{0,n}(t, s) = \exp[-i(t - s) h_0^{(n)}]$. -/
theorem hasDerivAt_constSectorProp (n : ℕ) (af ab : ℝ) (g : ℂ) (t s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ constSectorProp n af ab g u s)
      ((-Complex.I) • (sectorMatrixOp n af ab g ∘L constSectorProp n af ab g t s)) t := by
  have harg : HasDerivAt (fun u : ℝ ↦ -Complex.I * ((u - s : ℝ) : ℂ)) (-Complex.I) t := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).sub_const s)).const_mul (-Complex.I)
  have hexp := ((hasDerivAt_exp_smul_const' (sectorMatrixOp n af ab g)
    (-Complex.I * ((t - s : ℝ) : ℂ))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t harg
  refine (hexp.congr_of_eventuallyEq
      (.of_forall fun u ↦ by simp only [Function.comp_apply, constSectorProp_def]))
    |>.congr_deriv ?_
  change ((-Complex.I) • (sectorMatrixOp n af ab g *
    NormedSpace.exp ((-Complex.I * ((t - s : ℝ) : ℂ)) • sectorMatrixOp n af ab g))) = _
  rw [← constSectorProp_def]; rfl

/-- Exact action of `constSectorProp` on the dressed eigenvector `dressedSectorVec`. -/
theorem constSectorProp_dressedSectorVec (n : ℕ) (σ : Bool) (af ab : ℝ) (g : ℂ) (t s : ℝ) :
    constSectorProp n af ab g t s (dressedSectorVec n σ af ab g) =
      Complex.exp (-Complex.I * ((instEnergy n σ af ab g * (t - s) : ℝ) : ℂ)) •
        dressedSectorVec n σ af ab g := by
  let A := sectorMatrixOp n af ab g; let v := dressedSectorVec n σ af ab g
  let z : ℂ := -Complex.I * ((t - s : ℝ) : ℂ); let ev : ℂ := (instEnergy n σ af ab g : ℂ)
  have hpow (k : ℕ) : ((z • A) ^ k) v = (z * ev) ^ k • v := by
    induction k with
    | zero => simp only [pow_zero, one_apply_eq_self, one_smul]
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
        smul_apply, map_smul, sectorMatrixOp_dressedSectorVec, smul_smul,
        smul_smul, pow_succ']; congr 1; ring
  rw [constSectorProp_def, congrFun Complex.exp_eq_exp_ℂ _, NormedSpace.exp_eq_tsum ℂ,
    NormedSpace.exp_eq_tsum ℂ,
    show (-Complex.I * ((instEnergy n σ af ab g * (t - s) : ℝ) : ℂ)) = z * ev by
      dsimp only [z, ev]; push_cast; ring]
  change ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin 2)) v _ =
    (1 : ℂ →L[ℂ] ℂ).smulRight v _
  rw [← ((NormedSpace.expSeries_summable' (𝕂 := ℂ) (z • A)).hasSum.mapL
      (.apply ℂ _ v)).tsum_eq,
    ← ((NormedSpace.expSeries_summable' (𝕂 := ℂ) (z * ev)).hasSum.mapL
      ((1 : ℂ →L[ℂ] ℂ).smulRight v)).tsum_eq]
  congr 1; funext k
  change (((Nat.factorial k : ℂ)⁻¹) • (z • A) ^ k) v =
    (((Nat.factorial k : ℂ)⁻¹) • (z * ev) ^ k) • v
  rw [smul_apply, hpow, smul_smul, smul_eq_mul]

/-- Reduction of the projected $V_\chi$ matrix element on `sectorVecSchwartz` to
`inner_dressedKet_Vchi`. -/
theorem perturbationVchi_sectorVecSchwartz_inner (m n : ℕ) (τ σ : Bool) (af ab χ : ℝ) (g : ℂ) :
    ⟪dressedSectorVec m τ af ab g, sectorProjVec m (sbToSpinHalfBoson
        (perturbationVchi χ (sectorVecSchwartz n (dressedSectorVec n σ af ab g))))⟫_ℂ =
      (if m = n + 2 then (Complex.I * ((χ / 2 : ℝ) : ℂ)) * (coeffB n τ σ af ab g : ℂ) else 0) +
        if 2 ≤ n ∧ m = n - 2 then
          -(Complex.I * ((χ / 2 : ℝ) : ℂ)) * (coeffC n τ σ af ab g : ℂ)
        else 0 := by
  rw [inner_sectorProjVec, sectorVecL2_dressedSectorVec, sectorVecSchwartz_dressedSectorVec]
  by_cases hup : m = n + 2
  · subst hup; rw [inner_dressedKet_Vchi_up, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_right_iff.mpr (fun _ ↦ by omega), add_zero]
  · by_cases hdown : 2 ≤ n ∧ m = n - 2
    · obtain ⟨hn2, rfl⟩ := hdown
      rw [inner_dressedKet_Vchi_down n τ σ af ab χ g hn2,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hup),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hn2, rfl⟩ h), zero_add]
    · have hdown' : n < 2 ∨ m ≠ n - 2 := by
        by_cases h2 : 2 ≤ n
        · right; exact fun h ↦ hdown ⟨h2, h⟩
        · left; omega
      rw [inner_dressedKet_Vchi_eq_zero m n τ σ af ab χ g hup hdown',
        ite_eq_right_iff.mpr (fun h ↦ absurd h hup),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hdown), add_zero]

private lemma inner_dressedSectorVec_constSectorProp (m : ℕ) (τ : Bool) (af ab : ℝ) (g : ℂ)
    (T t : ℝ) (w : EuclideanSpace ℂ (Fin 2)) :
    ⟪dressedSectorVec m τ af ab g, constSectorProp m af ab g T t w⟫_ℂ =
      Complex.exp (-Complex.I * ((instEnergy m τ af ab g * (T - t) : ℝ) : ℂ)) *
        ⟪dressedSectorVec m τ af ab g, w⟫_ℂ := by
  let vp := dressedSectorVec m true af ab g; let vm := dressedSectorVec m false af ab g
  have horth := orthonormal_iff_ite.mp (dressedSectorVec_orthonormal m af ab g)
  have hpp : ⟪vp, vp⟫_ℂ = 1 := by simpa only [↓reduceIte] using horth true true
  have hmm : ⟪vm, vm⟫_ℂ = 1 := by simpa only [↓reduceIte] using horth false false
  have hpm : ⟪vp, vm⟫_ℂ = 0 := by simpa only [Bool.true_eq_false, ↓reduceIte] using horth true false
  have hmp : ⟪vm, vp⟫_ℂ = 0 := by simpa only [Bool.false_eq_true, ↓reduceIte] using horth false true
  let d := w - (⟪vp, w⟫_ℂ • vp + ⟪vm, w⟫_ℂ • vm)
  have hp : ⟪vp, d⟫_ℂ = 0 := by
    simp only [d, inner_sub_right, inner_add_right, inner_smul_right, hpp, hpm]; ring
  have hm : ⟪vm, d⟫_ℂ = 0 := by
    simp only [d, inner_sub_right, inner_add_right, inner_smul_right, hmm, hmp]; ring
  have hd_eq : d = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two] at hp hm
    simp only [vp, vm, dressedSectorVec_apply_zero, dressedSectorVec_apply_one, uCoeff_true,
      vCoeff_true, uCoeff_false, vCoeff_false, Complex.ofReal_neg, RCLike.inner_apply,
      Complex.conj_ofReal, map_mul, map_neg] at hp hm
    have hcs : (Real.cos (mixingAngle m af ab g) : ℂ) ^ 2 +
        (Real.sin (mixingAngle m af ab g) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (mixingAngle m af ab g)
    have h0 : d 0 = 0 := by
      linear_combination (Real.cos (mixingAngle m af ab g) : ℂ) * hp -
        (Real.sin (mixingAngle m af ab g) : ℂ) * hm - d 0 * hcs
    have h1_star : starRingEnd ℂ (phaseFactor g) * d 1 = 0 := by
      linear_combination (Real.sin (mixingAngle m af ab g) : ℂ) * hp +
        (Real.cos (mixingAngle m af ab g) : ℂ) * hm - starRingEnd ℂ (phaseFactor g) * d 1 * hcs
    have h1 : d 1 = 0 := by
      have hmul : phaseFactor g * starRingEnd ℂ (phaseFactor g) = 1 := by
        simp [phaseFactor_mul_star g]
      linear_combination phaseFactor g * h1_star - d 1 * hmul
    ext i; fin_cases i <;> [exact h0; exact h1]
  have hw : w = ⟪vp, w⟫_ℂ • vp + ⟪vm, w⟫_ℂ • vm := sub_eq_zero.mp hd_eq
  conv_lhs => rw [hw, map_add, map_smul, map_smul,
    constSectorProp_dressedSectorVec m true af ab g T t,
    constSectorProp_dressedSectorVec m false af ab g T t, smul_smul, smul_smul,
    inner_add_right, inner_smul_right, inner_smul_right]
  cases τ <;> simp only [vp, vm, hpp, hmm, hpm, hmp, mul_one, mul_zero, add_zero, zero_add] <;> ring

private lemma firstOrderBlockAmp_constBg_integrand (m n : ℕ) (τ σ : Bool) (af ab : ℝ) (g : ℂ)
    (χ : ℝ → ℝ) (T t : ℝ) :
    -Complex.I * ⟪dressedSectorVec m τ af ab g, constSectorProp m af ab g T t
        (sectorProjVec m (sbToSpinHalfBoson (perturbationVchi (χ t) (sectorVecSchwartz n
          (constSectorProp n af ab g t 0 (dressedSectorVec n σ af ab g))))))⟫_ℂ =
      Complex.exp (-Complex.I * ((instEnergy m τ af ab g * T : ℝ) : ℂ)) *
        Complex.exp (Complex.I *
          (((instEnergy m τ af ab g - instEnergy n σ af ab g) * t : ℝ) : ℂ)) *
          ((if m = n + 2 then ((χ t * coeffB n τ σ af ab g / 2 : ℝ) : ℂ) else 0) +
            if 2 ≤ n ∧ m = n - 2 then -((χ t * coeffC n τ σ af ab g / 2 : ℝ) : ℂ) else 0) := by
  rw [constSectorProp_dressedSectorVec, sectorVecSchwartz_smul, LinearMap.map_smul, map_smul,
    sectorProjVec_smul, inner_dressedSectorVec_constSectorProp, inner_smul_right,
    perturbationVchi_sectorVecSchwartz_inner]
  have hexp : Complex.exp (-Complex.I * ((instEnergy m τ af ab g * (T - t) : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((instEnergy n σ af ab g * (t - 0) : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((instEnergy m τ af ab g * T : ℝ) : ℂ)) *
        Complex.exp (Complex.I *
          (((instEnergy m τ af ab g - instEnergy n σ af ab g) * t : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have hI : -Complex.I * (Complex.I * ((χ t / 2 : ℝ) : ℂ)) = ((χ t / 2 : ℝ) : ℂ) := by
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have hI' : -Complex.I * -(Complex.I * ((χ t / 2 : ℝ) : ℂ)) = -((χ t / 2 : ℝ) : ℂ) := by
    rw [neg_mul_neg, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
  calc _ = (Complex.exp (-Complex.I * ((instEnergy m τ af ab g * (T - t) : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((instEnergy n σ af ab g * (t - 0) : ℝ) : ℂ))) *
        (-Complex.I * ((if m = n + 2 then (Complex.I * ((χ t / 2 : ℝ) : ℂ)) *
          (coeffB n τ σ af ab g : ℂ) else 0) +
          if 2 ≤ n ∧ m = n - 2 then -(Complex.I * ((χ t / 2 : ℝ) : ℂ)) *
            (coeffC n τ σ af ab g : ℂ) else 0)) := by ring
    _ = _ := by
      rw [hexp]; congr 1
      split_ifs
      · rw [mul_add, ← mul_assoc, hI, ← mul_assoc, hI']; push_cast; ring
      · simp only [add_zero]; rw [← mul_assoc, hI]; push_cast; ring
      · simp only [zero_add]; rw [← mul_assoc, hI']; push_cast; ring
      · simp only [add_zero, mul_zero]

/-- **Constant-Background Reduction (`MovingBoundRev.tex:854-863`)**: for upward channel
`n → n + 2`, `firstOrderBlockAmp` reduces up to the final phase factor `exp(-i E_{n+2}^τ T)` to
`constBgFirstOrderAmp`. -/
theorem firstOrderBlockAmp_constBg_up (n : ℕ) (τ σ : Bool) (af ab : ℝ) (g : ℂ) (χ : ℝ → ℝ)
    (T : ℝ) :
    firstOrderBlockAmp (n + 2) n (constSectorProp (n + 2) af ab g) (constSectorProp n af ab g)
        (dressedSectorVec (n + 2) τ af ab g) (dressedSectorVec n σ af ab g) χ T =
      Complex.exp (-Complex.I * ((instEnergy (n + 2) τ af ab g * T : ℝ) : ℂ)) *
        constBgFirstOrderAmp n τ σ af ab g χ T := by
  rw [firstOrderBlockAmp_def, ← intervalIntegral.integral_const_mul]
  have hint : (fun t : ℝ ↦ -Complex.I * ⟪dressedSectorVec (n + 2) τ af ab g,
        constSectorProp (n + 2) af ab g T t (sectorProjVec (n + 2) (sbToSpinHalfBoson
          (perturbationVchi (χ t) (sectorVecSchwartz n
            (constSectorProp n af ab g t 0 (dressedSectorVec n σ af ab g))))))⟫_ℂ) =
      fun t : ℝ ↦ (Complex.exp (-Complex.I * ((instEnergy (n + 2) τ af ab g * T : ℝ) : ℂ)) *
          ((coeffB n τ σ af ab g / 2 : ℝ) : ℂ)) *
          ((χ t : ℂ) * Complex.exp (Complex.I * ((energyGapTwo n τ σ af ab g * t : ℝ) : ℂ))) := by
    ext t
    have h1 := firstOrderBlockAmp_constBg_integrand (n + 2) n τ σ af ab g χ T t
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero] at h1
    rw [h1, energyGapTwo_apply]; push_cast; ring
  rw [hint, intervalIntegral.integral_const_mul, constBgFirstOrderAmp_apply]; ring

/-- Phase-adjusted constant-background identity matching `MovingBoundRev.tex:857-859` without the
outer phase factor. -/
theorem firstOrderBlockAmp_constBg_up_phased (n : ℕ) (τ σ : Bool) (af ab : ℝ) (g : ℂ) (χ : ℝ → ℝ)
    (T : ℝ) :
    firstOrderBlockAmp (n + 2) n (constSectorProp (n + 2) af ab g) (constSectorProp n af ab g)
        (Complex.exp (-Complex.I * ((instEnergy (n + 2) τ af ab g * T : ℝ) : ℂ)) •
          dressedSectorVec (n + 2) τ af ab g)
        (dressedSectorVec n σ af ab g) χ T =
      constBgFirstOrderAmp n τ σ af ab g χ T := by
  have h1 : firstOrderBlockAmp (n + 2) n (constSectorProp (n + 2) af ab g)
      (constSectorProp n af ab g)
      (Complex.exp (-Complex.I * ((instEnergy (n + 2) τ af ab g * T : ℝ) : ℂ)) •
        dressedSectorVec (n + 2) τ af ab g)
      (dressedSectorVec n σ af ab g) χ T =
      star (Complex.exp (-Complex.I * ((instEnergy (n + 2) τ af ab g * T : ℝ) : ℂ))) *
        firstOrderBlockAmp (n + 2) n (constSectorProp (n + 2) af ab g) (constSectorProp n af ab g)
          (dressedSectorVec (n + 2) τ af ab g) (dressedSectorVec n σ af ab g) χ T := by
    simp only [firstOrderBlockAmp_def, inner_smul_left, intervalIntegral.integral_const_mul]
    rw [Complex.star_def]; ring
  rw [h1, firstOrderBlockAmp_constBg_up, ← mul_assoc]
  have hzero : starRingEnd ℂ (-Complex.I * ((instEnergy (n + 2) τ af ab g * T : ℝ) : ℂ)) +
      -Complex.I * ((instEnergy (n + 2) τ af ab g * T : ℝ) : ℂ) = 0 := by
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]; ring
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, hzero, Complex.exp_zero, one_mul]

/-- Exact probability equality between `firstOrderBlockAmp` and `constBgFirstOrderProb`. -/
theorem firstOrderBlockAmp_constBg_prob (n : ℕ) (τ σ : Bool) (af ab : ℝ) (g : ℂ) (χ : ℝ → ℝ)
    (T : ℝ) :
    ‖firstOrderBlockAmp (n + 2) n (constSectorProp (n + 2) af ab g) (constSectorProp n af ab g)
        (dressedSectorVec (n + 2) τ af ab g) (dressedSectorVec n σ af ab g) χ T‖ ^ 2 =
      constBgFirstOrderProb n τ σ af ab g χ T := by
  rw [firstOrderBlockAmp_constBg_up, norm_mul, constBgFirstOrderProb_apply,
    show ‖Complex.exp (-Complex.I * ((instEnergy (n + 2) τ af ab g * T : ℝ) : ℂ))‖ = 1 by
      rw [show -Complex.I * ((instEnergy (n + 2) τ af ab g * T : ℝ) : ℂ) =
        ((-(instEnergy (n + 2) τ af ab g * T) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I], one_mul]

/-- General `(m, n)` constant-background case split for `firstOrderBlockAmp`: upward (`m = n + 2`),
downward (`2 ≤ n ∧ m = n - 2`), and vanishing (`0`) for all other channels. -/
theorem firstOrderBlockAmp_constBg_cases (m n : ℕ) (τ σ : Bool) (af ab : ℝ) (g : ℂ) (χ : ℝ → ℝ)
    (T : ℝ) :
    firstOrderBlockAmp m n (constSectorProp m af ab g) (constSectorProp n af ab g)
        (dressedSectorVec m τ af ab g) (dressedSectorVec n σ af ab g) χ T =
      if m = n + 2 then
        Complex.exp (-Complex.I * ((instEnergy m τ af ab g * T : ℝ) : ℂ)) *
          constBgFirstOrderAmp n τ σ af ab g χ T
      else if 2 ≤ n ∧ m = n - 2 then
        -Complex.exp (-Complex.I * ((instEnergy m τ af ab g * T : ℝ) : ℂ)) *
          ((coeffC n τ σ af ab g / 2 : ℝ) : ℂ) * ∫ t in (0 : ℝ)..T,
            (χ t : ℂ) * Complex.exp (Complex.I *
              (((instEnergy m τ af ab g - instEnergy n σ af ab g) * t : ℝ) : ℂ))
      else 0 := by
  by_cases hup : m = n + 2
  · subst hup; simp only [↓reduceIte]; exact firstOrderBlockAmp_constBg_up n τ σ af ab g χ T
  · simp only [hup, ↓reduceIte, firstOrderBlockAmp_def]
    rw [← intervalIntegral.integral_const_mul]
    simp_rw [firstOrderBlockAmp_constBg_integrand, ite_eq_right_iff.mpr (fun h ↦ absurd h hup),
      zero_add]
    by_cases hdown : 2 ≤ n ∧ m = n - 2
    · obtain ⟨hn2, rfl⟩ := hdown
      simp only [hn2, and_self, ↓reduceIte]
      have hsub : (fun t : ℝ ↦ Complex.exp (-Complex.I *
          ((instEnergy (n - 2) τ af ab g * T : ℝ) : ℂ)) *
          Complex.exp (Complex.I *
            (((instEnergy (n - 2) τ af ab g - instEnergy n σ af ab g) * t : ℝ) : ℂ)) *
            -((χ t * coeffC n τ σ af ab g / 2 : ℝ) : ℂ)) =
          fun t : ℝ ↦ (-Complex.exp (-Complex.I * ((instEnergy (n - 2) τ af ab g * T : ℝ) : ℂ)) *
            ((coeffC n τ σ af ab g / 2 : ℝ) : ℂ)) *
            ((χ t : ℂ) * Complex.exp (Complex.I *
              (((instEnergy (n - 2) τ af ab g - instEnergy n σ af ab g) * t : ℝ) : ℂ))) := by
        ext t; push_cast; ring
      rw [hsub, intervalIntegral.integral_const_mul]
    · simp only [hdown, ↓reduceIte, mul_zero, intervalIntegral.integral_zero]

end RepresentationAndFirstOrder

end Papers.arxiv_2605_20019
