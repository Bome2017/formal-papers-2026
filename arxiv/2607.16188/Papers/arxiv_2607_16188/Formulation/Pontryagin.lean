module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pearson W. Miller, "Optimal control of
   symmetry-breaking dynamics near criticality", arXiv:2607.16188,
   https://arxiv.org/abs/2607.16188. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.MaximumPrinciple.Necessity
public import Papers.arxiv_2607_16188.Formulation.Preliminaries

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContinuousMap.Local
import TauCeti.Analysis.ODE.DysonSeries
import TauCeti.Analysis.ODE.Gronwall

/-!
# Optimal Control Near Pitchfork Criticality: Nonlinear Pontryagin Necessary Conditions

Formalization of Section 2.2 (Pontryagin running Hamiltonian and first-order variational necessity)
of Pearson W. Miller, *"Optimal control of symmetry-breaking dynamics near criticality"*
(`arXiv:2607.16188`):

- Pontryagin running Hamiltonian (`pontryaginRunningHam`) and its state/costate/control Fréchet
  derivatives (`hasFDerivAt_pontryaginRunningHam_p`, `hasFDerivAt_pontryaginRunningHam_c`,
  `hasFDerivAt_pontryaginRunningHam_u`).
- Linearized Volterra operator invertibility (`pontryagin_volterra_isInvertible`) via Dyson-series
  resolvent on $C([0, T], \mathbb{R}^n)$ and implicit-function control variation
  (`pontryagin_implicit_variation`).
- First-order Pontryagin necessary conditions for `C¹`-regular local and global minima
  (`pontryagin_necessity_of_local_min`, `pontryagin_necessity_of_global_min`).

## Source correspondence

- `sec2_preliminaries.tex`: Section 2.2 (`pontryaginRunningHam`,
  `pontryagin_necessity_of_local_min`, `pontryagin_necessity_of_global_min`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_2607_16188

/-! ### Section 2.2: Pontryagin Running Hamiltonian and First-Order Optimality Conditions -/

section PontryaginNecessity

variable {n m : ℕ}

/-- Pontryagin running Hamiltonian `H(c, p, u, t) = L(t, c, u) + ⟨p, r(c, u, ε)⟩`. -/
noncomputable def pontryaginRunningHam
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (c_star : ℝ → EuclideanSpace ℝ (Fin n)) (zeta eps t : ℝ)
    (c p : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Dynamics.pontryaginHamiltonian (fun _ x v ↦ r x v eps) (bolzaRunningCost c_star zeta) t c p u

lemma pontryaginRunningHam_def
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (c_star : ℝ → EuclideanSpace ℝ (Fin n)) (zeta eps : ℝ) :
    pontryaginRunningHam r c_star zeta eps =
      fun t c p u ↦ bolzaRunningCost c_star zeta t c u + inner ℝ p (r c u eps) := rfl

@[simp, grind =]
lemma pontryaginRunningHam_apply
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (c_star : ℝ → EuclideanSpace ℝ (Fin n)) (zeta eps t : ℝ)
    (c p : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    pontryaginRunningHam r c_star zeta eps t c p u =
      (1 / 2 : ℝ) * (zeta * ‖c - c_star t‖ ^ 2 + ‖u‖ ^ 2) + inner ℝ p (r c u eps) := rfl

lemma hasFDerivAt_pontryaginRunningHam_costate
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (c_star : ℝ → EuclideanSpace ℝ (Fin n)) (zeta eps t : ℝ)
    (c p : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun q ↦ pontryaginRunningHam r c_star zeta eps t c q u)
      (innerSL ℝ (r c u eps)) p := by
  have heq : (fun q ↦ pontryaginRunningHam r c_star zeta eps t c q u) =
      fun q ↦ bolzaRunningCost c_star zeta t c u + inner ℝ (r c u eps) q := by
    ext q; simp only [pontryaginRunningHam_apply, bolzaRunningCost_apply, real_inner_comm]
  rw [heq]
  exact ((innerSL ℝ (r c u eps)).hasFDerivAt).const_add _

lemma hasFDerivAt_pontryaginRunningHam_state
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    (c_star : ℝ → EuclideanSpace ℝ (Fin n)) (zeta eps t : ℝ)
    {c p : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)}
    (hr : DifferentiableAt ℝ (fun x ↦ r x u eps) c) :
    HasFDerivAt (fun x ↦ pontryaginRunningHam r c_star zeta eps t x p u)
      (innerSL ℝ (zeta • (c - c_star t) + (fderiv ℝ (fun x ↦ r x u eps) c).adjoint p)) c := by
  have heq : (fun x ↦ pontryaginRunningHam r c_star zeta eps t x p u) =
      fun x ↦ (1 / 2 : ℝ) * (zeta * inner ℝ (x - c_star t) (x - c_star t) + ‖u‖ ^ 2) +
        inner ℝ p (r x u eps) := by
    ext x; simp only [pontryaginRunningHam_apply, real_inner_self_eq_norm_sq]
  rw [heq]
  have hsub : HasFDerivAt (fun x ↦ x - c_star t) (ContinuousLinearMap.id ℝ _) c :=
    (hasFDerivAt_id (𝕜 := ℝ) c).sub_const (c_star t)
  have hsq := ((hsub.inner ℝ hsub).const_mul zeta).add_const (‖u‖ ^ 2) |>.const_mul (1 / 2 : ℝ)
  have hpair := (innerSL ℝ p).hasFDerivAt.comp c hr.hasFDerivAt
  refine (hsq.add hpair).congr_fderiv ?_
  ext h
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  change (1 / 2 : ℝ) * (zeta * (inner ℝ (c - c_star t) h + inner ℝ h (c - c_star t))) +
      inner ℝ p ((fderiv ℝ (fun x ↦ r x u eps) c) h) =
    inner ℝ (zeta • (c - c_star t) + (fderiv ℝ (fun x ↦ r x u eps) c).adjoint p) h
  rw [inner_add_left, inner_smul_left, RCLike.conj_to_real,
    ContinuousLinearMap.adjoint_inner_left, real_inner_comm _ h]
  ring

lemma hasFDerivAt_pontryaginRunningHam_control
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    (c_star : ℝ → EuclideanSpace ℝ (Fin n)) (zeta eps t : ℝ)
    {c p : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)}
    (hr : DifferentiableAt ℝ (fun v ↦ r c v eps) u) :
    HasFDerivAt (fun v ↦ pontryaginRunningHam r c_star zeta eps t c p v)
      (innerSL ℝ (u + (fderiv ℝ (fun v ↦ r c v eps) u).adjoint p)) u := by
  have heq : (fun v ↦ pontryaginRunningHam r c_star zeta eps t c p v) =
      fun v ↦ (1 / 2 : ℝ) * (zeta * ‖c - c_star t‖ ^ 2 + inner ℝ v v) +
        inner ℝ p (r c v eps) := by
    ext v; simp only [pontryaginRunningHam_apply, real_inner_self_eq_norm_sq]
  rw [heq]
  have hsq := (((hasFDerivAt_id (𝕜 := ℝ) u).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) u)).const_add
    (zeta * ‖c - c_star t‖ ^ 2)).const_mul (1 / 2 : ℝ)
  have hpair := (innerSL ℝ p).hasFDerivAt.comp u hr.hasFDerivAt
  refine (hsq.add hpair).congr_fderiv ?_
  ext h
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  change (1 / 2 : ℝ) * (inner ℝ u h + inner ℝ h u) +
      inner ℝ p ((fderiv ℝ (fun v ↦ r c v eps) u) h) =
    inner ℝ (u + (fderiv ℝ (fun v ↦ r c v eps) u).adjoint p) h
  rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left, real_inner_comm u h]
  ring

private lemma pontryagin_volterra_isInvertible {T : ℝ} (hT : 0 < T)
    {A : ℝ → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))} (hA_cont : Continuous A) :
    (ContinuousLinearMap.id ℝ C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n)) -
      (ContinuousMap.intervalIntegralOperator (E := EuclideanSpace ℝ (Fin n)) 0 T hT.le).comp
        (ContinuousMap.applyContinuousLinearMap
          ⟨fun t ↦ A t.1, hA_cont.comp continuous_subtype_val⟩)).IsInvertible := by
  let En := EuclideanSpace ℝ (Fin n)
  let K := Icc (0 : ℝ) T
  let CE := C(K, En)
  let A_C : C(K, En →L[ℝ] En) := ⟨fun t ↦ A t.1, hA_cont.comp continuous_subtype_val⟩
  let vol := ContinuousMap.intervalIntegralOperator (E := En) 0 T hT.le
  let DR₂ : CE →L[ℝ] CE := ContinuousLinearMap.id ℝ CE -
    vol.comp (ContinuousMap.applyContinuousLinearMap A_C)
  let extE : CE → ℝ → En := fun f t ↦ f (projIcc 0 T hT.le t)
  have hextE_cont : ∀ f : CE, Continuous (extE f) := fun f ↦ f.continuous.comp continuous_projIcc
  have hDR₂_ker : LinearMap.ker (DR₂ : CE →ₗ[ℝ] CE) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro y hy
    have hy_ext : ∀ t ∈ K, ‖extE y t‖ ≤ ‖A_C‖ * ∫ s in (0 : ℝ)..t, ‖extE y s‖ := by
      intro t ht
      have heq := congrArg (fun f : CE ↦ f ⟨t, ht⟩) hy
      change y ⟨t, ht⟩ - vol (ContinuousMap.applyContinuousLinearMap A_C y) ⟨t, ht⟩ = 0 at heq
      have hy_int : extE y t = ∫ s in (0 : ℝ)..t, A s (extE y s) := by
        have h_sub := sub_eq_zero.mp heq
        dsimp only [extE]; rw [projIcc_of_mem hT.le ht, h_sub]
        dsimp only [vol]
        rw [ContinuousMap.intervalIntegralOperator_apply]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht.1] at hs
        have hsK : s ∈ K := ⟨hs.1, hs.2.trans ht.2⟩
        simp [A_C, projIcc_of_mem hT.le hsK]
      rw [hy_int]
      calc ‖∫ s in (0 : ℝ)..t, A s (extE y s)‖
        _ ≤ ∫ s in (0 : ℝ)..t, ‖A s (extE y s)‖ :=
            intervalIntegral.norm_integral_le_integral_norm ht.1
        _ ≤ ∫ s in (0 : ℝ)..t, ‖A_C‖ * ‖extE y s‖ := by
            have hint1 : IntervalIntegrable (fun s ↦ ‖A s (extE y s)‖) MeasureTheory.volume 0 t :=
              (hA_cont.clm_apply (hextE_cont y)).norm.intervalIntegrable 0 t
            have hint2 : IntervalIntegrable (fun s ↦ ‖A_C‖ * ‖extE y s‖)
                MeasureTheory.volume 0 t :=
              ((continuous_const : Continuous fun _ : ℝ ↦ ‖A_C‖).mul
                (hextE_cont y).norm).intervalIntegrable 0 t
            refine intervalIntegral.integral_mono_on ht.1 hint1 hint2 fun s hs ↦ ?_
            have hsK : s ∈ K := ⟨hs.1, hs.2.trans ht.2⟩
            calc ‖A s (extE y s)‖ ≤ ‖A s‖ * ‖extE y s‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ ‖A_C‖ * ‖extE y s‖ := by
                  gcongr
                  have hAs : A s = A_C ⟨s, hsK⟩ := rfl
                  rw [hAs]
                  exact ContinuousMap.norm_coe_le_norm A_C _
        _ = ‖A_C‖ * ∫ s in (0 : ℝ)..t, ‖extE y s‖ := intervalIntegral.integral_const_mul _ _
    have hy_ext' : ∀ t ∈ K, ‖extE y t‖ ≤ 0 + ‖A_C‖ * ∫ s in (0 : ℝ)..t, ‖extE y s‖ :=
      fun t ht ↦ by rw [zero_add]; exact hy_ext t ht
    have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral (hextE_cont y).norm.continuousOn
      (norm_nonneg A_C) hy_ext'
    refine ContinuousMap.ext fun t ↦ ?_
    have hle := hgr t.1 t.2
    simp only [zero_mul, extE, projIcc_of_mem hT.le t.2, Subtype.coe_eta] at hle
    exact norm_le_zero_iff.mp hle
  have hDR₂_range : LinearMap.range (DR₂ : CE →ₗ[ℝ] CE) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro g
    let g_ext : ℝ → En := extE g
    let u_sol : ℝ → En := fun t ↦ TauCeti.dysonSeriesLeft A t
      (∫ s in (0 : ℝ)..t, TauCeti.dysonSeries (-A) s (A s (g_ext s)))
    have hu_deriv : ∀ t, HasDerivAt u_sol (A t (u_sol t) + A t (g_ext t)) t := fun t ↦ by
      simpa only [zero_add] using TauCeti.hasDerivAt_dysonSeriesLeft_apply_add_integral hA_cont
        (hA_cont.clm_apply (hextE_cont g)) 0 t
    have hu_cont : Continuous u_sol :=
      continuous_iff_continuousAt.mpr fun t ↦ (hu_deriv t).continuousAt
    let y_sol : CE := ⟨fun t ↦ u_sol t.1 + g t,
      (hu_cont.comp continuous_subtype_val).add g.continuous⟩
    refine ⟨y_sol, ContinuousMap.ext fun t ↦ ?_⟩
    have hu0 : u_sol 0 = 0 := by simp [u_sol]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t.1)
      (fun s _ ↦ (hu_deriv s).congr_deriv (map_add (A s) (u_sol s) (g_ext s)).symm)
      ((hA_cont.clm_apply (hu_cont.add (hextE_cont g))).intervalIntegrable 0 t.1)
    rw [hu0, sub_zero] at hftc
    have hint_eq : ∫ s in (0 : ℝ)..t.1, A_C (projIcc 0 T hT.le s)
        (y_sol (projIcc 0 T hT.le s)) =
        ∫ s in (0 : ℝ)..t.1, A s (u_sol s + g_ext s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le t.2.1] at hs
      have hsK : s ∈ K := ⟨hs.1, hs.2.trans t.2.2⟩
      have hys : y_sol ⟨s, hsK⟩ = u_sol s + g ⟨s, hsK⟩ := rfl
      simp only [A_C, g_ext, extE, projIcc_of_mem hT.le hsK, ContinuousMap.coe_mk, hys, map_add]
    change y_sol t - vol (ContinuousMap.applyContinuousLinearMap A_C y_sol) t = g t
    dsimp only [vol]
    rw [ContinuousMap.intervalIntegralOperator_apply]
    have hcongr : ∫ s in (0 : ℝ)..t.1,
        (ContinuousMap.applyContinuousLinearMap A_C y_sol) (projIcc 0 T hT.le s) =
        ∫ s in (0 : ℝ)..t.1, A_C (projIcc 0 T hT.le s) (y_sol (projIcc 0 T hT.le s)) :=
      intervalIntegral.integral_congr fun s _ ↦
        ContinuousMap.applyContinuousLinearMap_apply _ _ _
    rw [hcongr, hint_eq, hftc]
    change u_sol t.1 + g t - u_sol t.1 = g t
    abel
  exact ⟨ContinuousLinearEquiv.ofBijective DR₂ hDR₂_ker hDR₂_range,
    ContinuousLinearEquiv.coe_ofBijective DR₂ hDR₂_ker hDR₂_range⟩

private lemma pontryagin_implicit_variation
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {eps T : ℝ} (hT : 0 < T)
    {c₀ : EuclideanSpace ℝ (Fin n)} {c_opt : ℝ → EuclideanSpace ℝ (Fin n)}
    {u_opt : ℝ → EuclideanSpace ℝ (Fin m)}
    {U_r : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hU_open : IsOpen U_r)
    (hr_smooth : ContDiffOn ℝ 1 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      r z.1 z.2 eps) U_r)
    (htraj : IsStateTrajectory r eps T c₀ c_opt u_opt)
    (hu_opt : ContinuousOn u_opt (Icc 0 T))
    (hmem : ∀ t ∈ Icc 0 T, (c_opt t, u_opt t) ∈ U_r)
    {A : ℝ → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {B : ℝ → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (hA_cont : Continuous A) (hB_cont : Continuous B)
    (hA_full : ∀ t : Icc 0 T, A t.1 =
      (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        r z.1 z.2 eps) (c_opt t.1, u_opt t.1)).comp (.inl ℝ _ _))
    (hB_full : ∀ t : Icc 0 T, B t.1 =
      (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        r z.1 z.2 eps) (c_opt t.1, u_opt t.1)).comp (.inr ℝ _ _))
    (hc_int_eq : ∀ t ∈ Icc 0 T, c_opt t = c₀ +
      ∫ τ in (0 : ℝ)..t, r (c_opt (projIcc 0 T hT.le τ)) (u_opt (projIcc 0 T hT.le τ)) eps)
    (hDR₂_inv : (ContinuousLinearMap.id ℝ C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n)) -
      (ContinuousMap.intervalIntegralOperator (E := EuclideanSpace ℝ (Fin n)) 0 T hT.le).comp
        (ContinuousMap.applyContinuousLinearMap
          ⟨fun t ↦ A t.1, hA_cont.comp continuous_subtype_val⟩)).IsInvertible)
    (δ : ℝ) (hδ : 0 < δ)
    (δu : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin m))) :
    ∃ (φ : ℝ → C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n)))
      (L : ℝ →L[ℝ] C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n)))
      (y : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))),
      φ 0 = ⟨fun t ↦ c_opt t.1, htraj.2.1.domRestrict⟩ ∧
      HasFDerivAt φ L 0 ∧ L 1 = y ∧
      y ⟨0, left_mem_Icc.mpr hT.le⟩ = 0 ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt (fun τ ↦ y (projIcc 0 T hT.le τ))
        (A t (y (projIcc 0 T hT.le t)) + B t (δu (projIcc 0 T hT.le t))) t) ∧
      (∀ᶠ s in 𝓝 (0 : ℝ),
        IsStateTrajectory r eps T c₀
          (fun τ ↦ φ s (projIcc 0 T hT.le τ))
          (fun τ ↦ (⟨fun t ↦ u_opt t.1, hu_opt.domRestrict⟩ + s • δu) (projIcc 0 T hT.le τ)) ∧
        (∀ (t : ℝ) (ht : t ∈ Icc 0 T),
          (φ s ⟨t, ht⟩, (⟨fun t ↦ u_opt t.1, hu_opt.domRestrict⟩ + s • δu) ⟨t, ht⟩) ∈ U_r) ∧
        (∀ (t : ℝ) (ht : t ∈ Icc 0 T),
          ‖φ s ⟨t, ht⟩ - c_opt t‖ < δ ∧ ‖(s • δu) ⟨t, ht⟩‖ < δ)) := by
  let En := EuclideanSpace ℝ (Fin n)
  let Em := EuclideanSpace ℝ (Fin m)
  let K := Icc (0 : ℝ) T
  let CE := C(K, En)
  let CM := C(K, Em)
  let CEM := C(K, En × Em)
  let c_C : CE := ⟨fun t ↦ c_opt t.1, htraj.2.1.domRestrict⟩
  let u_C : CM := ⟨fun t ↦ u_opt t.1, hu_opt.domRestrict⟩
  let extE : CE → ℝ → En := fun f t ↦ f (projIcc 0 T hT.le t)
  let extM : CM → ℝ → Em := fun f t ↦ f (projIcc 0 T hT.le t)
  have hextE_cont : ∀ f : CE, Continuous (extE f) := fun f ↦ f.continuous.comp continuous_projIcc
  have hextM_cont : ∀ f : CM, Continuous (extM f) := fun f ↦ f.continuous.comp continuous_projIcc
  let f_r : En × Em → En := fun z ↦ r z.1 z.2 eps
  have hDf_cont : ContinuousOn (fderiv ℝ f_r) U_r :=
    (hr_smooth.fderiv_of_isOpen hU_open (m := 0) (by simp)).continuousOn
  let A_C : C(K, En →L[ℝ] En) := ⟨fun t ↦ A t.1, hA_cont.comp continuous_subtype_val⟩
  let B_C : C(K, Em →L[ℝ] En) := ⟨fun t ↦ B t.1, hB_cont.comp continuous_subtype_val⟩
  let e_inl : CE →L[ℝ] CEM := LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun t ↦ (f t, 0), f.continuous.prodMk continuous_const⟩
      map_add' := fun _ _ ↦ ContinuousMap.ext fun _ ↦ Prod.ext rfl (add_zero 0).symm
      map_smul' := fun c _ ↦ ContinuousMap.ext fun _ ↦ Prod.ext rfl (smul_zero c).symm } 1
    fun f ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg f)]
      intro t; simpa [Prod.norm_def] using ContinuousMap.norm_coe_le_norm f t
  let e_inr : CM →L[ℝ] CEM := LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun t ↦ (0, f t), continuous_const.prodMk f.continuous⟩
      map_add' := fun _ _ ↦ ContinuousMap.ext fun _ ↦ Prod.ext (add_zero 0).symm rfl
      map_smul' := fun c _ ↦ ContinuousMap.ext fun _ ↦ Prod.ext (smul_zero c).symm rfl } 1
    fun f ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg f)]
      intro t; simpa [Prod.norm_def] using ContinuousMap.norm_coe_le_norm f t
  let vol := ContinuousMap.intervalIntegralOperator (E := En) 0 T hT.le
  let N : CEM → CE := fun h ↦ ContinuousMap.mkD (fun t ↦ f_r (h t)) 0
  let g₀ : CEM := e_inl c_C + e_inr u_C
  have hg₀_eq : ∀ t : K, g₀ t = (c_opt t.1, u_opt t.1) := fun t ↦
    Prod.ext (add_zero (c_opt t.1)) (zero_add (u_opt t.1))
  have hg₀_mem : ∀ t : K, g₀ t ∈ U_r := fun t ↦ by rw [hg₀_eq t]; exact hmem t.1 t.2
  have hN_cd : ContDiffAt ℝ 1 N g₀ :=
    ContinuousMap.contDiffAt_mkD_comp (n := 1) hU_open hr_smooth hg₀_mem 0
  have hN_deriv : HasFDerivAt N (ContinuousMap.applyContinuousLinearMap
      ⟨fun t : K ↦ fderiv ℝ f_r (g₀ t),
        hDf_cont.comp_continuous g₀.continuous hg₀_mem⟩) g₀ := by
    obtain ⟨ρ, hρ, htube⟩ := (isCompact_range g₀.continuous).exists_thickening_subset_open hU_open
      (by rintro _ ⟨t, rfl⟩; exact hg₀_mem t)
    refine ContinuousMap.hasFDerivAt_of_eventually_apply_eq hU_open hr_smooth hg₀_mem ?_
    filter_upwards [Metric.ball_mem_nhds g₀ hρ] with h hh t
    have hmem_h : ∀ τ : K, h τ ∈ U_r := fun τ ↦ htube (Metric.mem_thickening_iff.mpr
      ⟨g₀ τ, ⟨τ, rfl⟩, (ContinuousMap.dist_apply_le_dist τ).trans_lt hh⟩)
    have hcont_h : Continuous fun τ : K ↦ f_r (h τ) :=
      hr_smooth.continuousOn.comp_continuous h.continuous hmem_h
    change ContinuousMap.mkD (fun τ ↦ f_r (h τ)) 0 t = f_r (h t)
    rw [ContinuousMap.mkD_apply_of_continuous hcont_h]
  let DR₂ : CE →L[ℝ] CE := ContinuousLinearMap.id ℝ CE -
    vol.comp (ContinuousMap.applyContinuousLinearMap A_C)
  let c₀_C : CE := ⟨fun _ ↦ c₀, continuous_const⟩
  let pairL : ℝ × CE →L[ℝ] CEM := e_inl.comp (.snd ℝ ℝ CE) +
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (e_inr δu)).comp (.fst ℝ ℝ CE)
  let pair : ℝ × CE → CEM := fun q ↦ pairL q + e_inr u_C
  have hpair_apply : ∀ (s : ℝ) (c : CE) (t : K),
      pair (s, c) t = (c t, u_C t + s • δu t) := fun s c t ↦
    Prod.ext
      (by change c t + s • (0 : En) + (0 : En) = c t; simp)
      (by change (0 : Em) + s • δu t + u_C t = u_C t + s • δu t; abel)
  have hpair0 : pair (0, c_C) = g₀ := ContinuousMap.ext fun t ↦ by
    rw [hpair_apply 0 c_C t, zero_smul, add_zero, hg₀_eq t]; rfl
  have hpair_cd : ContDiff ℝ 1 pair := pairL.contDiff.add contDiff_const
  have hpair_deriv : HasFDerivAt pair pairL (0, c_C) := pairL.hasFDerivAt.add_const (e_inr u_C)
  let R : ℝ × CE → CE := fun q ↦ q.2 - c₀_C - vol (N (pair q))
  have hN_cd' : ContDiffAt ℝ 1 N (pair (0, c_C)) := by rw [hpair0]; exact hN_cd
  have hN_deriv' : HasFDerivAt N (ContinuousMap.applyContinuousLinearMap
      ⟨fun t : K ↦ fderiv ℝ f_r (g₀ t),
        hDf_cont.comp_continuous g₀.continuous hg₀_mem⟩) (pair (0, c_C)) := by
    rw [hpair0]; exact hN_deriv
  have hR_cd : ContDiffAt ℝ 1 R (0, c_C) :=
    ((contDiffAt_snd (n := 1)).sub contDiffAt_const).sub
      ((vol.contDiff.contDiffAt).comp (0, c_C) (hN_cd'.comp (0, c_C) hpair_cd.contDiffAt))
  have hR_deriv : HasFDerivAt R (ContinuousLinearMap.snd ℝ ℝ CE -
      vol.comp ((ContinuousMap.applyContinuousLinearMap
        ⟨fun t : K ↦ fderiv ℝ f_r (g₀ t),
          hDf_cont.comp_continuous g₀.continuous hg₀_mem⟩).comp pairL)) (0, c_C) :=
    (hasFDerivAt_snd.sub_const c₀_C).sub
      (vol.hasFDerivAt.comp (0, c_C) (hN_deriv'.comp (0, c_C) hpair_deriv))
  have hR_fderiv₂ : fderiv ℝ R (0, c_C) ∘L .inr ℝ ℝ CE = DR₂ := by
    rw [hR_deriv.fderiv]
    refine ContinuousLinearMap.ext fun y ↦ ContinuousMap.ext fun t ↦ ?_
    have hp_inr : pairL (0, y) = e_inl y := ContinuousMap.ext fun τ ↦ Prod.ext
      (by change y τ + (0 : ℝ) • (0 : En) = y τ; simp)
      (by change (0 : Em) + (0 : ℝ) • δu τ = 0; simp)
    change y t - vol (ContinuousMap.applyContinuousLinearMap
        ⟨fun τ : K ↦ fderiv ℝ f_r (g₀ τ),
          hDf_cont.comp_continuous g₀.continuous hg₀_mem⟩ (pairL (0, y))) t =
      y t - vol (ContinuousMap.applyContinuousLinearMap A_C y) t
    congr 1
    have hvol : vol (ContinuousMap.applyContinuousLinearMap
          ⟨fun τ : K ↦ fderiv ℝ f_r (g₀ τ),
            hDf_cont.comp_continuous g₀.continuous hg₀_mem⟩ (pairL (0, y))) =
        vol (ContinuousMap.applyContinuousLinearMap A_C y) := by
      refine congrArg vol (ContinuousMap.ext fun τ ↦ ?_)
      rw [ContinuousMap.applyContinuousLinearMap_apply,
        ContinuousMap.applyContinuousLinearMap_apply, hp_inr]
      change (fderiv ℝ f_r (g₀ τ)) (y τ, 0) = A τ.1 (y τ)
      rw [hA_full τ, hg₀_eq τ]; rfl
    rw [hvol]
  have hR_inv : (fderiv ℝ R (0, c_C) ∘L .inr ℝ ℝ CE).IsInvertible := by
    rw [hR_fderiv₂]; exact hDR₂_inv
  have hR0 : R (0, c_C) = 0 := by
    refine ContinuousMap.ext fun t ↦ ?_
    have h1 := hc_int_eq t.1 t.2
    have hcont_g₀ : Continuous fun τ : K ↦ f_r (g₀ τ) :=
      hr_smooth.continuousOn.comp_continuous g₀.continuous hg₀_mem
    have hN0 : N (pair (0, c_C)) = ⟨fun τ ↦ f_r (g₀ τ), hcont_g₀⟩ := by
      rw [hpair0]
      refine ContinuousMap.ext fun τ ↦ ?_
      change ContinuousMap.mkD (fun x ↦ f_r (g₀ x)) 0 τ = f_r (g₀ τ)
      exact ContinuousMap.mkD_apply_of_continuous hcont_g₀
    change c_C t - c₀_C t - vol (N (pair (0, c_C))) t = 0
    rw [hN0, sub_eq_zero]
    dsimp only [vol, c₀_C]
    rw [ContinuousMap.intervalIntegralOperator_apply]
    change c_C t - c₀ = ∫ s in (0 : ℝ)..t.1, f_r (g₀ (projIcc 0 T hT.le s))
    rw [sub_eq_iff_eq_add']
    calc c_C t = c₀ + ∫ τ in (0 : ℝ)..t.1,
          r (c_opt (projIcc 0 T hT.le τ)) (u_opt (projIcc 0 T hT.le τ)) eps := h1
      _ = c₀ + ∫ τ in (0 : ℝ)..t.1, f_r (g₀ (projIcc 0 T hT.le τ)) := by
          congr 1; refine intervalIntegral.integral_congr fun τ _ ↦ ?_
          rw [hg₀_eq]
  let φ := hR_cd.implicitFunction one_ne_zero hR_inv
  have hφ0 : φ 0 = c_C := hR_cd.implicitFunction_apply_self one_ne_zero hR_inv
  have hφ_sol : ∀ᶠ s in 𝓝 (0 : ℝ), R (s, φ s) = 0 := by
    filter_upwards [hR_cd.eventually_apply_implicitFunction one_ne_zero hR_inv] with s hs
    rw [hs, hR0]
  have hφ_deriv := hR_cd.hasStrictFDerivAt_implicitFunction one_ne_zero hR_inv
  let L := -(fderiv ℝ R (0, c_C) ∘L .inr ℝ ℝ CE).inverse ∘L
    (fderiv ℝ R (0, c_C) ∘L .inl ℝ ℝ CE)
  let y : CE := L 1
  have hφ_fd : HasFDerivAt φ L 0 := hφ_deriv.hasFDerivAt
  have hy_eq : DR₂ y = vol (ContinuousMap.applyContinuousLinearMap B_C δu) := by
    rw [← hR_fderiv₂]
    obtain ⟨M_inv, hM_inv⟩ := hR_inv
    have hinv : (fderiv ℝ R (0, c_C) ∘L .inr ℝ ℝ CE)
        ((fderiv ℝ R (0, c_C) ∘L .inr ℝ ℝ CE).inverse
          ((fderiv ℝ R (0, c_C) ∘L .inl ℝ ℝ CE) 1)) =
        (fderiv ℝ R (0, c_C) ∘L .inl ℝ ℝ CE) 1 := by
      rw [← hM_inv, ContinuousLinearMap.inverse_equiv]
      exact M_inv.apply_symm_apply _
    have hDR₁ : (fderiv ℝ R (0, c_C) ∘L .inl ℝ ℝ CE) 1 =
        -vol (ContinuousMap.applyContinuousLinearMap B_C δu) := by
      rw [hR_deriv.fderiv]
      change (ContinuousLinearMap.snd ℝ ℝ CE (1, 0) - vol (ContinuousMap.applyContinuousLinearMap
          ⟨fun τ : K ↦ fderiv ℝ f_r (g₀ τ),
            hDf_cont.comp_continuous g₀.continuous hg₀_mem⟩ (pairL (1, 0)))) =
        -vol (ContinuousMap.applyContinuousLinearMap B_C δu)
      rw [ContinuousLinearMap.coe_snd', zero_sub]
      refine congrArg (fun f : CE ↦ -vol f) (ContinuousMap.ext fun τ ↦ ?_)
      have hp_inl : pairL (1, 0) = e_inr δu := ContinuousMap.ext fun τ₁ ↦ Prod.ext
        (by change (0 : En) + (1 : ℝ) • (0 : En) = 0; simp)
        (by change (0 : Em) + (1 : ℝ) • δu τ₁ = δu τ₁; simp)
      rw [ContinuousMap.applyContinuousLinearMap_apply,
        ContinuousMap.applyContinuousLinearMap_apply, hp_inl]
      change (fderiv ℝ f_r (g₀ τ)) (0, δu τ) = B τ.1 (δu τ)
      rw [hB_full τ, hg₀_eq τ]; rfl
    change (fderiv ℝ R (0, c_C) ∘L .inr ℝ ℝ CE)
        (-((fderiv ℝ R (0, c_C) ∘L .inr ℝ ℝ CE).inverse
          ((fderiv ℝ R (0, c_C) ∘L .inl ℝ ℝ CE) 1))) = _
    rw [map_neg, hinv, hDR₁, neg_neg]
  have hy_init : y ⟨0, left_mem_Icc.mpr hT.le⟩ = 0 := by
    have h0 := congrArg (fun f : CE ↦ f ⟨0, left_mem_Icc.mpr hT.le⟩) hy_eq
    change y ⟨0, left_mem_Icc.mpr hT.le⟩ -
        vol (ContinuousMap.applyContinuousLinearMap A_C y) ⟨0, left_mem_Icc.mpr hT.le⟩ =
      vol (ContinuousMap.applyContinuousLinearMap B_C δu) ⟨0, left_mem_Icc.mpr hT.le⟩ at h0
    dsimp only [vol] at h0
    rw [ContinuousMap.intervalIntegralOperator_apply,
      ContinuousMap.intervalIntegralOperator_apply, intervalIntegral.integral_same,
      intervalIntegral.integral_same, sub_zero] at h0
    exact h0
  have hy_deriv_ode : ∀ t ∈ Ioo 0 T, HasDerivAt (extE y) (A t (extE y t) + B t (extM δu t)) t := by
    have hy_int : ∀ t ∈ K, extE y t = ∫ s in (0 : ℝ)..t, (A s (extE y s) + B s (extM δu s)) := by
      intro t ht
      have heq := congrArg (fun f : CE ↦ f ⟨t, ht⟩) hy_eq
      change y ⟨t, ht⟩ -
          vol (ContinuousMap.applyContinuousLinearMap A_C y) ⟨t, ht⟩ =
        vol (ContinuousMap.applyContinuousLinearMap B_C δu) ⟨t, ht⟩ at heq
      dsimp only [vol] at heq
      rw [ContinuousMap.intervalIntegralOperator_apply,
        ContinuousMap.intervalIntegralOperator_apply] at heq
      have h1_eq : (∫ s in (0 : ℝ)..t,
            (ContinuousMap.applyContinuousLinearMap A_C y) (projIcc 0 T hT.le s)) =
          ∫ s in (0 : ℝ)..t, A s (extE y s) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht.1] at hs
        have hsK : s ∈ K := ⟨hs.1, hs.2.trans ht.2⟩
        rw [ContinuousMap.applyContinuousLinearMap_apply]
        simp [A_C, extE, projIcc_of_mem hT.le hsK]
      have h2_eq : (∫ s in (0 : ℝ)..t,
            (ContinuousMap.applyContinuousLinearMap B_C δu) (projIcc 0 T hT.le s)) =
          ∫ s in (0 : ℝ)..t, B s (extM δu s) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht.1] at hs
        have hsK : s ∈ K := ⟨hs.1, hs.2.trans ht.2⟩
        rw [ContinuousMap.applyContinuousLinearMap_apply]
        simp [B_C, extM, projIcc_of_mem hT.le hsK]
      have h0 := eq_add_of_sub_eq heq
      rw [add_comm, h1_eq, h2_eq, ← intervalIntegral.integral_add
        ((hA_cont.clm_apply (hextE_cont y)).intervalIntegrable 0 t)
        ((hB_cont.clm_apply (hextM_cont δu)).intervalIntegrable 0 t)] at h0
      simpa only [extE, projIcc_of_mem hT.le ht] using h0
    let prim : ℝ → En := fun t ↦ ∫ s in (0 : ℝ)..t, (A s (extE y s) + B s (extM δu s))
    have hprim_deriv : ∀ t, HasDerivAt prim (A t (extE y t) + B t (extM δu t)) t := fun t ↦
      (((hA_cont.clm_apply (hextE_cont y)).add
        (hB_cont.clm_apply (hextM_cont δu))).integral_hasStrictDerivAt 0 t).hasDerivAt
    intro t ht
    refine (hprim_deriv t).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact hy_int s hs
  obtain ⟨ρ_U, hρ_U, htube_U⟩ := (isCompact_range g₀.continuous).exists_thickening_subset_open
    hU_open (by rintro _ ⟨t, rfl⟩; exact hg₀_mem t)
  let rad : ℝ := min δ (ρ_U / 2)
  have hrad : 0 < rad := lt_min hδ (half_pos hρ_U)
  obtain ⟨Cφ, hCφ_pos, hCφ⟩ := hφ_fd.isBigO_sub.exists_pos
  have hφ_ball : ∀ᶠ s in 𝓝 (0 : ℝ), ‖φ s - c_C‖ < rad := by
    have hmem_rad : Metric.ball (0 : ℝ) (rad / Cφ) ∈ 𝓝 (0 : ℝ) :=
      Metric.ball_mem_nhds 0 (div_pos hrad hCφ_pos)
    filter_upwards [hCφ.bound, hmem_rad] with s hs_b hs_r
    rw [hφ0, sub_zero, Real.norm_eq_abs] at hs_b
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs_r
    calc ‖φ s - c_C‖ ≤ Cφ * |s| := hs_b
      _ < Cφ * (rad / Cφ) := mul_lt_mul_of_pos_left hs_r hCφ_pos
      _ = rad := mul_div_cancel₀ rad hCφ_pos.ne'
  have hu_ball : ∀ᶠ s in 𝓝 (0 : ℝ), ‖s • δu‖ < rad := by
    have hpos : 0 < ‖δu‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg δu) one_pos
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hrad hpos)] with s hs_r
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs_r
    calc ‖s • δu‖ = |s| * ‖δu‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |s| * (‖δu‖ + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
          (abs_nonneg s)
      _ < (rad / (‖δu‖ + 1)) * (‖δu‖ + 1) := mul_lt_mul_of_pos_right hs_r hpos
      _ = rad := div_mul_cancel₀ rad hpos.ne'
  refine ⟨φ, L, y, hφ0, hφ_fd, rfl, hy_init, hy_deriv_ode, ?_⟩
  filter_upwards [hφ_sol, hφ_ball, hu_ball] with s hs_R hs_c hs_u
  have h_in_U : ∀ (t : ℝ) (ht : t ∈ K), (φ s ⟨t, ht⟩, (u_C + s • δu) ⟨t, ht⟩) ∈ U_r :=
    fun t ht ↦ by
      refine htube_U (Metric.mem_thickening_iff.mpr ⟨g₀ ⟨t, ht⟩, ⟨⟨t, ht⟩, rfl⟩, ?_⟩)
      have h1 : dist (φ s ⟨t, ht⟩) (c_opt t) < ρ_U := by
        rw [dist_eq_norm]
        have hle : ‖φ s ⟨t, ht⟩ - c_C ⟨t, ht⟩‖ ≤ ‖φ s - c_C‖ :=
          ContinuousMap.norm_coe_le_norm (φ s - c_C) ⟨t, ht⟩
        exact (hle.trans_lt (hs_c.trans_le (min_le_right _ _))).trans (half_lt_self hρ_U)
      have h2 : dist ((u_C + s • δu) ⟨t, ht⟩) (u_opt t) < ρ_U := by
        rw [dist_eq_norm]
        have hle : ‖(s • δu) ⟨t, ht⟩‖ ≤ ‖s • δu‖ :=
          ContinuousMap.norm_coe_le_norm (s • δu) ⟨t, ht⟩
        have heq : (u_C + s • δu) ⟨t, ht⟩ - u_opt t = (s • δu) ⟨t, ht⟩ := by
          change u_opt t + (s • δu) ⟨t, ht⟩ - u_opt t = (s • δu) ⟨t, ht⟩
          abel
        rw [heq]
        exact (hle.trans_lt (hs_u.trans_le (min_le_right _ _))).trans (half_lt_self hρ_U)
      rw [hg₀_eq ⟨t, ht⟩, Prod.dist_eq]
      exact max_lt h1 h2
  have h_in_U_all : ∀ t : ℝ, (extE (φ s) t, extM (u_C + s • δu) t) ∈ U_r := fun t ↦
    h_in_U _ (projIcc 0 T hT.le t).2
  have h_pair_mem : ∀ t : K, pair (s, φ s) t ∈ U_r := fun t ↦ by
    rw [hpair_apply s (φ s) t]
    exact h_in_U t.1 t.2
  have hcont_ps : Continuous fun t : K ↦ f_r (pair (s, φ s) t) :=
    hr_smooth.continuousOn.comp_continuous (pair (s, φ s)).continuous h_pair_mem
  have hN_s : N (pair (s, φ s)) = ⟨fun t : K ↦ f_r (pair (s, φ s) t), hcont_ps⟩ := by
    refine ContinuousMap.ext fun t ↦ ?_
    change ContinuousMap.mkD (fun τ ↦ f_r (pair (s, φ s) τ)) 0 t = f_r (pair (s, φ s) t)
    exact ContinuousMap.mkD_apply_of_continuous hcont_ps
  have htraj_s : IsStateTrajectory r eps T c₀ (extE (φ s)) (extM (u_C + s • δu)) := by
    have heq_t : ∀ t ∈ K, extE (φ s) t =
        c₀ + ∫ τ in (0 : ℝ)..t, r (extE (φ s) τ) (extM (u_C + s • δu) τ) eps := fun t ht ↦ by
      have h0 := congrArg (fun f : CE ↦ f ⟨t, ht⟩) hs_R
      change φ s ⟨t, ht⟩ - c₀ - vol (N (pair (s, φ s))) ⟨t, ht⟩ = 0 at h0
      rw [hN_s] at h0
      dsimp only [vol] at h0
      rw [ContinuousMap.intervalIntegralOperator_apply] at h0
      have h0' := eq_add_of_sub_eq (eq_add_of_sub_eq h0)
      change φ s ⟨t, ht⟩ =
        (0 + ∫ τ in (0 : ℝ)..t, f_r (pair (s, φ s) (projIcc 0 T hT.le τ))) + c₀ at h0'
      rw [zero_add, add_comm] at h0'
      dsimp only [extE]; rw [projIcc_of_mem hT.le ht, h0']
      congr 1; refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [hpair_apply s (φ s) (projIcc 0 T hT.le τ)]
      rfl
    have h_init : extE (φ s) 0 = c₀ := by
      simpa using heq_t 0 (left_mem_Icc.mpr hT.le)
    refine ⟨h_init, (hextE_cont (φ s)).continuousOn, fun t ht ↦ ?_⟩
    let prim_s : ℝ → En := fun τ ↦
      c₀ + ∫ σ in (0 : ℝ)..τ, r (extE (φ s) σ) (extM (u_C + s • δu) σ) eps
    have hf_cont_s : Continuous fun σ ↦ r (extE (φ s) σ) (extM (u_C + s • δu) σ) eps :=
      hr_smooth.continuousOn.comp_continuous
        ((hextE_cont (φ s)).prodMk (hextM_cont (u_C + s • δu))) h_in_U_all
    have hprim_deriv : HasDerivWithinAt prim_s
        (r (extE (φ s) t) (extM (u_C + s • δu) t) eps) K t :=
      ((hf_cont_s.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add c₀).hasDerivWithinAt
    exact hprim_deriv.congr (fun τ hτ ↦ heq_t τ hτ) (heq_t t ht)
  refine ⟨htraj_s, h_in_U, fun t ht ↦ ⟨?_, ?_⟩⟩
  · have hle : ‖φ s ⟨t, ht⟩ - c_C ⟨t, ht⟩‖ ≤ ‖φ s - c_C‖ :=
      ContinuousMap.norm_coe_le_norm (φ s - c_C) ⟨t, ht⟩
    exact hle.trans_lt (hs_c.trans_le (min_le_left _ _))
  · have hle : ‖(s • δu) ⟨t, ht⟩‖ ≤ ‖s • δu‖ :=
      ContinuousMap.norm_coe_le_norm (s • δu) ⟨t, ht⟩
    exact hle.trans_lt (hs_u.trans_le (min_le_left _ _))

private noncomputable def intervalIntCLM (T : ℝ) (hT : 0 < T) :
    C(Icc (0 : ℝ) T, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ t in (0 : ℝ)..T, g (projIcc 0 T hT.le t)
      map_add' := fun f g ↦ intervalIntegral.integral_add
        ((f.continuous.comp continuous_projIcc).intervalIntegrable _ _)
        ((g.continuous.comp continuous_projIcc).intervalIntegrable _ _)
      map_smul' := fun c f ↦ intervalIntegral.integral_smul c _ } T fun g ↦ by
    calc ‖∫ t in (0 : ℝ)..T, g (projIcc 0 T hT.le t)‖
      _ ≤ ‖g‖ * |T - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦
          ContinuousMap.norm_coe_le_norm g _
      _ = T * ‖g‖ := by rw [sub_zero, abs_of_pos hT, mul_comm]

private lemma intervalIntCLM_apply (T : ℝ) (hT : 0 < T) (g : C(Icc (0 : ℝ) T, ℝ)) :
    intervalIntCLM T hT g = ∫ t in (0 : ℝ)..T, g (projIcc 0 T hT.le t) := rfl

private noncomputable def pointwiseInnerCLM {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    C(K, E) →L[ℝ] C(K, E) →L[ℝ] C(K, ℝ) :=
  LinearMap.mkContinuous₂
    { toFun := fun f₁ ↦
        { toFun := fun f₂ ↦ ⟨fun t ↦ inner ℝ (f₁ t) (f₂ t), f₁.continuous.inner f₂.continuous⟩
          map_add' := fun _ _ ↦ by ext t; simp [inner_add_right]
          map_smul' := fun _ _ ↦ by ext t; simp [inner_smul_right] }
      map_add' := fun _ _ ↦ by ext f₂ t; simp [inner_add_left]
      map_smul' := fun _ _ ↦ by ext f₂ t; simp [inner_smul_left] } 1 fun f₁ f₂ ↦ by
    rw [one_mul, ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg f₁) (norm_nonneg f₂))]
    intro t
    exact (norm_inner_le_norm (f₁ t) (f₂ t)).trans
      (mul_le_mul (ContinuousMap.norm_coe_le_norm f₁ t) (ContinuousMap.norm_coe_le_norm f₂ t)
        (norm_nonneg _) (norm_nonneg _))

private lemma pointwiseInnerCLM_apply {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f₁ f₂ : C(K, E)) (t : K) :
    pointwiseInnerCLM f₁ f₂ t = inner ℝ (f₁ t) (f₂ t) := rfl

private noncomputable def evalRightCLM (T : ℝ) (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    C(Icc (0 : ℝ) T, E) →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f ⟨T, right_mem_Icc.mpr hT.le⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl } 1 fun f ↦ by
    rw [one_mul]; exact ContinuousMap.norm_coe_le_norm f _

private lemma evalRightCLM_apply (T : ℝ) (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : C(Icc (0 : ℝ) T, E)) :
    evalRightCLM T hT f = f ⟨T, right_mem_Icc.mpr hT.le⟩ := rfl

private lemma intervalIntegral_pointwiseInner_deriv_zero (T : ℝ) (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : ℝ → C(Icc (0 : ℝ) T, E)} {L : ℝ →L[ℝ] C(Icc (0 : ℝ) T, E)}
    {c_C cs_C y : C(Icc (0 : ℝ) T, E)} (hφ0 : φ 0 = c_C) (hφ_fd : HasFDerivAt φ L 0)
    (hLy : L 1 = y) :
    HasDerivAt
      (fun s ↦ intervalIntCLM T hT
        (pointwiseInnerCLM (φ s - cs_C) (φ s - cs_C)))
      (2 * intervalIntCLM T hT (pointwiseInnerCLM (c_C - cs_C) y)) 0 := by
  have hsub : HasFDerivAt (fun s ↦ φ s - cs_C) L 0 := hφ_fd.sub_const cs_C
  have hbil := (pointwiseInnerCLM (K := Icc (0 : ℝ) T) (E := E)).hasFDerivAt_of_bilinear
    hsub hsub
  have hd := ((intervalIntCLM T hT).hasFDerivAt.comp 0 hbil).hasDerivAt
  refine hd.congr_deriv ?_
  rw [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, hφ0, hLy]
  have h2 : pointwiseInnerCLM (c_C - cs_C) y + pointwiseInnerCLM y (c_C - cs_C) =
      (2 : ℝ) • pointwiseInnerCLM (c_C - cs_C) y := by
    refine ContinuousMap.ext fun t ↦ ?_
    rw [ContinuousMap.coe_add, Pi.add_apply, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
    change inner ℝ ((c_C - cs_C) t) (y t) + inner ℝ (y t) ((c_C - cs_C) t) =
      2 * inner ℝ ((c_C - cs_C) t) (y t)
    rw [real_inner_comm (y t), two_mul]
  rw [h2, map_smul, smul_eq_mul]

private lemma intervalIntegral_state_sq_deriv_zero (T : ℝ) (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : ℝ → C(Icc (0 : ℝ) T, E)} {L : ℝ →L[ℝ] C(Icc (0 : ℝ) T, E)}
    {c_C cs_C y : C(Icc (0 : ℝ) T, E)} (hφ0 : φ 0 = c_C) (hφ_fd : HasFDerivAt φ L 0)
    (hLy : L 1 = y) :
    HasDerivAt
      (fun s ↦ ∫ t in (0 : ℝ)..T,
        ‖φ s (projIcc 0 T hT.le t) - cs_C (projIcc 0 T hT.le t)‖ ^ 2)
      (2 * ∫ t in (0 : ℝ)..T,
        inner ℝ (c_C (projIcc 0 T hT.le t) - cs_C (projIcc 0 T hT.le t))
          (y (projIcc 0 T hT.le t))) 0 := by
  have h_raw := intervalIntegral_pointwiseInner_deriv_zero T hT hφ0 hφ_fd hLy (cs_C := cs_C)
  have h_eq : (fun s ↦ intervalIntCLM T hT (pointwiseInnerCLM (φ s - cs_C) (φ s - cs_C))) =
      (fun s ↦ ∫ t in (0 : ℝ)..T,
        ‖φ s (projIcc 0 T hT.le t) - cs_C (projIcc 0 T hT.le t)‖ ^ 2) := funext fun s ↦ by
    rw [intervalIntCLM_apply]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [pointwiseInnerCLM_apply, ContinuousMap.coe_sub, Pi.sub_apply, real_inner_self_eq_norm_sq]
  rw [h_eq] at h_raw
  exact h_raw

private lemma intervalIntegral_control_line_sq_deriv_zero (T : ℝ) (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u_opt : ℝ → E} (hu_cont : ContinuousOn u_opt (Icc 0 T))
    (δu : C(Icc (0 : ℝ) T, E)) :
    HasDerivAt
      (fun s : ℝ ↦ ∫ t in (0 : ℝ)..T,
        ‖u_opt t + s • δu (projIcc 0 T hT.le t)‖ ^ 2)
      (2 * ∫ t in (0 : ℝ)..T, inner ℝ (u_opt t) (δu (projIcc 0 T hT.le t))) 0 := by
  let extδ : ℝ → E := fun t ↦ δu (projIcc 0 T hT.le t)
  have hextδ : Continuous extδ := δu.continuous.comp continuous_projIcc
  let a₀ : ℝ := ∫ t in (0 : ℝ)..T, ‖u_opt t‖ ^ 2
  let a₁ : ℝ := 2 * ∫ t in (0 : ℝ)..T, inner ℝ (u_opt t) (extδ t)
  let a₂ : ℝ := ∫ t in (0 : ℝ)..T, ‖extδ t‖ ^ 2
  have hi0 : IntervalIntegrable (fun t ↦ ‖u_opt t‖ ^ 2) MeasureTheory.volume 0 T :=
    (hu_cont.norm.pow 2).intervalIntegrable_of_Icc hT.le
  have hi_in : IntervalIntegrable (fun t ↦ inner ℝ (u_opt t) (extδ t))
      MeasureTheory.volume 0 T :=
    (hu_cont.inner hextδ.continuousOn).intervalIntegrable_of_Icc hT.le
  have hi2 : IntervalIntegrable (fun t ↦ ‖extδ t‖ ^ 2) MeasureTheory.volume 0 T :=
    (hextδ.norm.pow 2).intervalIntegrable 0 T
  have h_quad : ∀ s : ℝ, (∫ t in (0 : ℝ)..T, ‖u_opt t + s • extδ t‖ ^ 2) =
      a₀ + a₁ * s + a₂ * s ^ 2 := fun s ↦ by
    have h_pt : ∀ t : ℝ, ‖u_opt t + s • extδ t‖ ^ 2 =
        ‖u_opt t‖ ^ 2 + (2 * s) * inner ℝ (u_opt t) (extδ t) + s ^ 2 * ‖extδ t‖ ^ 2 := fun t ↦ by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq (u_opt t),
        ← real_inner_self_eq_norm_sq (extδ t), inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        real_inner_comm (extδ t) (u_opt t), conj_trivial]
      ring
    calc ∫ t in (0 : ℝ)..T, ‖u_opt t + s • extδ t‖ ^ 2
      _ = ∫ t in (0 : ℝ)..T,
            (‖u_opt t‖ ^ 2 + (2 * s) * inner ℝ (u_opt t) (extδ t) +
              s ^ 2 * ‖extδ t‖ ^ 2) :=
          intervalIntegral.integral_congr fun t _ ↦ h_pt t
      _ = (∫ t in (0 : ℝ)..T, ‖u_opt t‖ ^ 2 + (2 * s) * inner ℝ (u_opt t) (extδ t)) +
            ∫ t in (0 : ℝ)..T, s ^ 2 * ‖extδ t‖ ^ 2 :=
          intervalIntegral.integral_add (hi0.add (hi_in.const_mul (2 * s))) (hi2.const_mul (s ^ 2))
      _ = a₀ + (2 * s) * (∫ t in (0 : ℝ)..T, inner ℝ (u_opt t) (extδ t)) + s ^ 2 * a₂ := by
          rw [intervalIntegral.integral_add hi0 (hi_in.const_mul (2 * s)),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      _ = a₀ + a₁ * s + a₂ * s ^ 2 := by dsimp only [a₁]; ring
  have hd : HasDerivAt (fun s : ℝ ↦ a₀ + a₁ * s + a₂ * s ^ 2)
      (0 + a₁ * 1 + a₂ * (2 * (0 : ℝ) ^ 1)) 0 :=
    ((hasDerivAt_const 0 a₀).add ((hasDerivAt_id 0).const_mul a₁)).add
      (((hasDerivAt_pow 2 (0 : ℝ))).const_mul a₂)
  rw [funext h_quad]
  exact hd.congr_deriv (by ring)

private lemma evalRight_normSq_deriv_zero (T : ℝ) (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : ℝ → C(Icc (0 : ℝ) T, E)} {L : ℝ →L[ℝ] C(Icc (0 : ℝ) T, E)}
    {c_C y : C(Icc (0 : ℝ) T, E)} (hφ0 : φ 0 = c_C) (hφ_fd : HasFDerivAt φ L 0)
    (hLy : L 1 = y) (c_T : E) :
    HasDerivAt
      (fun s ↦ ‖φ s ⟨T, right_mem_Icc.mpr hT.le⟩ - c_T‖ ^ 2)
      (2 * inner ℝ (c_C ⟨T, right_mem_Icc.mpr hT.le⟩ - c_T)
        (y ⟨T, right_mem_Icc.mpr hT.le⟩)) 0 := by
  have hev := ((evalRightCLM T hT (E := E)).hasFDerivAt.comp 0 hφ_fd).hasDerivAt.sub_const c_T
  refine (hev.inner ℝ hev).congr_deriv ?_ |>.congr_of_eventuallyEq ?_
  · change inner ℝ (evalRightCLM T hT (φ 0) - c_T) (evalRightCLM T hT (L 1)) +
      inner ℝ (evalRightCLM T hT (L 1)) (evalRightCLM T hT (φ 0) - c_T) = _
    rw [hφ0, hLy, evalRightCLM_apply, evalRightCLM_apply,
      real_inner_comm (y ⟨T, right_mem_Icc.mpr hT.le⟩), two_mul]
  · exact Filter.Eventually.of_forall fun s ↦ by
      dsimp only [Function.comp_apply]
      rw [evalRightCLM_apply, ← real_inner_self_eq_norm_sq]

private lemma pontryagin_first_variation_zero
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {c_star : ℝ → EuclideanSpace ℝ (Fin n)} {chi zeta eps T : ℝ} (hT : 0 < T)
    {c₀ : EuclideanSpace ℝ (Fin n)} {c_opt : ℝ → EuclideanSpace ℝ (Fin n)}
    {u_opt : ℝ → EuclideanSpace ℝ (Fin m)}
    {U_r : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hU_open : IsOpen U_r)
    (hr_smooth : ContDiffOn ℝ 1 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      r z.1 z.2 eps) U_r)
    (hc_star : ContinuousOn c_star (Icc 0 T))
    (htraj : IsStateTrajectory r eps T c₀ c_opt u_opt)
    (hu_opt : ContinuousOn u_opt (Icc 0 T))
    (hmem : ∀ t ∈ Icc 0 T, (c_opt t, u_opt t) ∈ U_r)
    (hloc : ∃ δ > 0, ∀ (c : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)),
      IsStateTrajectory r eps T c₀ c u → ContinuousOn u (Icc 0 T) →
      (∀ t ∈ Icc 0 T, (c t, u t) ∈ U_r) →
      (∀ t ∈ Icc 0 T, ‖c t - c_opt t‖ < δ ∧ ‖u t - u_opt t‖ < δ) →
      bolzaObjective c_star chi zeta T c_opt u_opt ≤ bolzaObjective c_star chi zeta T c u)
    {p : ℝ → EuclideanSpace ℝ (Fin n)} (hp_cont : Continuous p)
    {A : ℝ → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {B : ℝ → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (hA_cont : Continuous A) (hB_cont : Continuous B)
    (hA_full : ∀ t : Icc 0 T, A t.1 =
      (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        r z.1 z.2 eps) (c_opt t.1, u_opt t.1)).comp (.inl ℝ _ _))
    (hB_full : ∀ t : Icc 0 T, B t.1 =
      (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        r z.1 z.2 eps) (c_opt t.1, u_opt t.1)).comp (.inr ℝ _ _))
    (hp_deriv : ∀ t ∈ Icc 0 T, HasDerivAt p
      (-((A t).adjoint (p t)) - zeta • (c_opt t - c_star t)) t)
    (hp_term : p T = chi • (c_opt T - c_star T))
    (hc_int_eq : ∀ t ∈ Icc 0 T, c_opt t = c₀ +
      ∫ τ in (0 : ℝ)..t, r (c_opt (projIcc 0 T hT.le τ)) (u_opt (projIcc 0 T hT.le τ)) eps)
    (hDR₂_inv : (ContinuousLinearMap.id ℝ C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n)) -
      (ContinuousMap.intervalIntegralOperator (E := EuclideanSpace ℝ (Fin n)) 0 T hT.le).comp
        (ContinuousMap.applyContinuousLinearMap
          ⟨fun t ↦ A t.1, hA_cont.comp continuous_subtype_val⟩)).IsInvertible)
    (δu : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin m))) :
    ∫ t in (0 : ℝ)..T, inner ℝ (u_opt t + (B t).adjoint (p t))
      (δu (projIcc 0 T hT.le t)) = 0 := by
  obtain ⟨δ_loc, hδ_loc, hmin⟩ := hloc
  obtain ⟨φ, L, y, hφ0, hφ_fd, hLy, hy_init, hy_deriv_ode, h_ev_traj⟩ :=
    pontryagin_implicit_variation hT hU_open hr_smooth htraj hu_opt hmem hA_cont hB_cont
      hA_full hB_full hc_int_eq hDR₂_inv δ_loc hδ_loc δu
  let c_C : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n)) :=
    ⟨fun t ↦ c_opt t.1, htraj.2.1.domRestrict⟩
  let u_C : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin m)) :=
    ⟨fun t ↦ u_opt t.1, hu_opt.domRestrict⟩
  let cs_C : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n)) :=
    ⟨fun t ↦ c_star t.1, hc_star.domRestrict⟩
  let extE : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n)) → ℝ → EuclideanSpace ℝ (Fin n) :=
    fun f t ↦ f (projIcc 0 T hT.le t)
  let extM : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin m)) → ℝ → EuclideanSpace ℝ (Fin m) :=
    fun f t ↦ f (projIcc 0 T hT.le t)
  have hextE_cont : ∀ f, Continuous (extE f) := fun f ↦ f.continuous.comp continuous_projIcc
  have hextM_cont : ∀ f, Continuous (extM f) := fun f ↦ f.continuous.comp continuous_projIcc
  let g_x : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ zeta • (extE c_C t - extE cs_C t)
  have hgx_cont : Continuous g_x :=
    (continuous_const : Continuous fun _ : ℝ ↦ zeta).smul ((hextE_cont c_C).sub (hextE_cont cs_C))
  have hp_deriv' : ∀ t ∈ Icc 0 T, HasDerivAt p (-((A t).adjoint (p t)) - g_x t) t := fun t ht ↦ by
    have hgx_eq : g_x t = zeta • (c_opt t - c_star t) := by
      dsimp only [g_x, extE, c_C, cs_C]; rw [projIcc_of_mem hT.le ht]; rfl
    rw [hgx_eq]; exact hp_deriv t ht
  have hy0 : extE y 0 = 0 := by
    dsimp only [extE]; rw [projIcc_of_mem hT.le (left_mem_Icc.mpr hT.le)]; exact hy_init
  have hadj := Dynamics.adjoint_variational_identity_hilbert hT.le hA_cont.continuousOn
    hgx_cont.continuousOn hp_deriv' hp_term hy0 (hextE_cont y).continuousOn
    (u := extM δu) (u_star := fun _ ↦ 0)
    (by simpa only [sub_zero] using (hB_cont.clm_apply (hextM_cont δu)).intervalIntegrable 0 T)
    (F_y := ∅) (fun t ht ↦ by simpa only [sub_zero] using hy_deriv_ode t ht.1)
  simp only [sub_zero] at hadj
  let J_fun : ℝ → ℝ := fun s ↦
    (1 / 2 : ℝ) * (zeta * (∫ t in (0 : ℝ)..T,
        ‖φ s (projIcc 0 T hT.le t) - cs_C (projIcc 0 T hT.le t)‖ ^ 2) +
      (∫ t in (0 : ℝ)..T, ‖u_opt t + s • δu (projIcc 0 T hT.le t)‖ ^ 2)) +
      (chi / 2 : ℝ) * ‖φ s ⟨T, right_mem_Icc.mpr hT.le⟩ - c_star T‖ ^ 2
  have h1_d := intervalIntegral_state_sq_deriv_zero T hT hφ0 hφ_fd hLy (cs_C := cs_C)
  have h2_d := intervalIntegral_control_line_sq_deriv_zero T hT hu_opt δu
  have h3_d := evalRight_normSq_deriv_zero T hT hφ0 hφ_fd hLy (c_star T)
  have hJ_deriv_raw := (((h1_d.const_mul zeta).add h2_d).const_mul (1 / 2 : ℝ)).add
    (h3_d.const_mul (chi / 2))
  have hJ_deriv : HasDerivAt J_fun
      (∫ t in (0 : ℝ)..T, inner ℝ (u_opt t + (B t).adjoint (p t)) (extM δu t)) 0 := by
    refine hJ_deriv_raw.congr_deriv ?_
    have h_gx : zeta * (∫ t in (0 : ℝ)..T,
        inner ℝ (c_C (projIcc 0 T hT.le t) - cs_C (projIcc 0 T hT.le t)) (extE y t)) =
        ∫ t in (0 : ℝ)..T, inner ℝ (g_x t) (extE y t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      change zeta * inner ℝ (extE c_C t - extE cs_C t) (extE y t) =
        inner ℝ (zeta • (extE c_C t - extE cs_C t)) (extE y t)
      rw [inner_smul_left, conj_trivial]
    have h_gf : chi * inner ℝ (c_C ⟨T, right_mem_Icc.mpr hT.le⟩ - c_star T)
          (y ⟨T, right_mem_Icc.mpr hT.le⟩) =
        inner ℝ (chi • (c_opt T - c_star T)) (extE y T) := by
      have h1 : c_C ⟨T, right_mem_Icc.mpr hT.le⟩ = c_opt T := rfl
      have h2 : y ⟨T, right_mem_Icc.mpr hT.le⟩ = extE y T := by
        dsimp only [extE]; rw [projIcc_of_mem hT.le (right_mem_Icc.mpr hT.le)]
      rw [h1, h2, inner_smul_left, conj_trivial]
    have hhalf : ∀ (a b c : ℝ),
        (1 / 2 : ℝ) * (zeta * (2 * a) + 2 * b) + (chi / 2) * (2 * c) = (zeta * a + chi * c) + b :=
      fun a b c ↦ by ring
    change (1 / 2 : ℝ) * (zeta * (2 * ∫ t in (0 : ℝ)..T,
          inner ℝ (c_C (projIcc 0 T hT.le t) - cs_C (projIcc 0 T hT.le t)) (extE y t)) +
          2 * ∫ t in (0 : ℝ)..T, inner ℝ (u_opt t) (extM δu t)) +
        (chi / 2) * (2 * inner ℝ (c_C ⟨T, right_mem_Icc.mpr hT.le⟩ - c_star T)
          (y ⟨T, right_mem_Icc.mpr hT.le⟩)) = _
    rw [hhalf, h_gx, h_gf, hadj, ← intervalIntegral.integral_add
      (((ContinuousLinearMap.adjoint.continuous.comp hB_cont).clm_apply hp_cont).inner
        (hextM_cont δu) |>.intervalIntegrable 0 T)
      ((hu_opt.inner (hextM_cont δu).continuousOn).intervalIntegrable_of_Icc hT.le)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [inner_add_left, add_comm]
  have hJ_min : IsLocalMin J_fun 0 := by
    have hJ_eq_s : ∀ s : ℝ, J_fun s =
        bolzaObjective c_star chi zeta T (extE (φ s)) (extM (u_C + s • δu)) := fun s ↦ by
      have hint1 : (∫ t in (0 : ℝ)..T,
          ‖φ s (projIcc 0 T hT.le t) - cs_C (projIcc 0 T hT.le t)‖ ^ 2) =
          ∫ t in (0 : ℝ)..T, ‖extE (φ s) t - c_star t‖ ^ 2 := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hT.le] at ht
        have hcs : cs_C (projIcc 0 T hT.le t) = c_star t := by
          dsimp only [cs_C]; rw [projIcc_of_mem hT.le ht]; rfl
        rw [hcs]
      have hint2 : (∫ t in (0 : ℝ)..T, ‖u_opt t + s • δu (projIcc 0 T hT.le t)‖ ^ 2) =
          ∫ t in (0 : ℝ)..T, ‖extM (u_C + s • δu) t‖ ^ 2 := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hT.le] at ht
        have hu : extM (u_C + s • δu) t = u_opt t + s • δu (projIcc 0 T hT.le t) := by
          dsimp only [extM]
          rw [ContinuousMap.coe_add, Pi.add_apply, ContinuousMap.coe_smul, Pi.smul_apply]
          have huC : u_C (projIcc 0 T hT.le t) = u_opt t := by
            dsimp only [u_C]; rw [projIcc_of_mem hT.le ht]; rfl
          rw [huC]
        rw [hu]
      have hterm : ‖φ s ⟨T, right_mem_Icc.mpr hT.le⟩ - c_star T‖ ^ 2 =
          ‖extE (φ s) T - c_star T‖ ^ 2 := by
        have h1 : extE (φ s) T = (φ s) ⟨T, right_mem_Icc.mpr hT.le⟩ := by
          dsimp only [extE]; rw [projIcc_of_mem hT.le (right_mem_Icc.mpr hT.le)]
        rw [h1]
      have h_int1 : IntervalIntegrable (fun t ↦ zeta * ‖extE (φ s) t - c_star t‖ ^ 2)
          MeasureTheory.volume 0 T :=
        (continuousOn_const.mul
          (((hextE_cont (φ s)).continuousOn.sub hc_star).norm.pow 2)).intervalIntegrable_of_Icc
            hT.le
      have h_int2 : IntervalIntegrable (fun t ↦ ‖extM (u_C + s • δu) t‖ ^ 2)
          MeasureTheory.volume 0 T :=
        ((hextM_cont (u_C + s • δu)).norm.pow 2).intervalIntegrable 0 T
      rw [bolzaObjective_apply]
      dsimp only [J_fun]
      rw [hint1, hint2, hterm, ← intervalIntegral.integral_const_mul zeta,
        ← intervalIntegral.integral_add h_int1 h_int2, ← intervalIntegral.integral_const_mul]
    have h0_eq : J_fun 0 = bolzaObjective c_star chi zeta T c_opt u_opt := by
      rw [hJ_eq_s 0, hφ0, zero_smul, add_zero, bolzaObjective_apply, bolzaObjective_apply]
      congr 1
      · refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hT.le] at ht
        have hce : extE c_C t = c_opt t := by
          dsimp only [extE, c_C]; rw [projIcc_of_mem hT.le ht]; rfl
        have hue : extM u_C t = u_opt t := by
          dsimp only [extM, u_C]; rw [projIcc_of_mem hT.le ht]; rfl
        rw [hce, hue]
      · have hceT : extE c_C T = c_opt T := by
          dsimp only [extE, c_C]; rw [projIcc_of_mem hT.le (right_mem_Icc.mpr hT.le)]; rfl
        rw [hceT]
    filter_upwards [h_ev_traj] with s hs
    rcases hs with ⟨htraj_s, h_in_U_s, h_bds_s⟩
    have h_in_U : ∀ t ∈ Icc 0 T, (extE (φ s) t, extM (u_C + s • δu) t) ∈ U_r := fun t ht ↦ by
      dsimp only [extE, extM]; rw [projIcc_of_mem hT.le ht]; exact h_in_U_s t ht
    have h_bds : ∀ t ∈ Icc 0 T, ‖extE (φ s) t - c_opt t‖ < δ_loc ∧
        ‖extM (u_C + s • δu) t - u_opt t‖ < δ_loc := fun t ht ↦ by
      dsimp only [extE, extM]; rw [projIcc_of_mem hT.le ht]
      have hb := h_bds_s t ht
      refine ⟨hb.1, ?_⟩
      change ‖u_opt t + (s • δu) ⟨t, ht⟩ - u_opt t‖ < δ_loc
      simpa only [add_sub_cancel_left] using hb.2
    have hle := hmin (extE (φ s)) (extM (u_C + s • δu)) htraj_s
      (hextM_cont (u_C + s • δu)).continuousOn h_in_U h_bds
    rw [hJ_eq_s s, h0_eq]
    exact hle
  have h0 : deriv J_fun 0 = 0 := hJ_min.deriv_eq_zero
  rw [hJ_deriv.deriv] at h0
  exact h0

/-- **Pontryagin first-order necessary conditions for local minima** of the nonlinear Bolza
control problem: any `C¹`-regular local minimizer `(c_opt, u_opt)` admits a costate `p` on `[0, T]`
satisfying the backward adjoint ODE, transversality `p T = χ (c_opt T - c*(T))`, and stationarity
`u_opt t + (∂_u r(c_opt t, u_opt t, ε))† p t = 0` on `[0, T]`. -/
theorem pontryagin_necessity_of_local_min
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {c_star : ℝ → EuclideanSpace ℝ (Fin n)} {chi zeta eps T : ℝ} (hT : 0 < T)
    {c₀ : EuclideanSpace ℝ (Fin n)} {c_opt : ℝ → EuclideanSpace ℝ (Fin n)}
    {u_opt : ℝ → EuclideanSpace ℝ (Fin m)}
    {U_r : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hU_open : IsOpen U_r)
    (hr_smooth : ContDiffOn ℝ 1 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      r z.1 z.2 eps) U_r)
    (hc_star : ContinuousOn c_star (Icc 0 T))
    (htraj : IsStateTrajectory r eps T c₀ c_opt u_opt)
    (hu_opt : ContinuousOn u_opt (Icc 0 T))
    (hmem : ∀ t ∈ Icc 0 T, (c_opt t, u_opt t) ∈ U_r)
    (hloc : ∃ δ > 0, ∀ (c : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)),
      IsStateTrajectory r eps T c₀ c u → ContinuousOn u (Icc 0 T) →
      (∀ t ∈ Icc 0 T, (c t, u t) ∈ U_r) →
      (∀ t ∈ Icc 0 T, ‖c t - c_opt t‖ < δ ∧ ‖u t - u_opt t‖ < δ) →
      bolzaObjective c_star chi zeta T c_opt u_opt ≤ bolzaObjective c_star chi zeta T c u) :
    ∃ p : ℝ → EuclideanSpace ℝ (Fin n),
      ContinuousOn p (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt c_opt (r (c_opt t) (u_opt t) eps) t ∨ t = 0 ∨ t = T) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt p
        (-((fderiv ℝ (fun x ↦ r x (u_opt t) eps) (c_opt t)).adjoint (p t)) -
          zeta • (c_opt t - c_star t)) t) ∧
      p T = chi • (c_opt T - c_star T) ∧
      (∀ t ∈ Icc 0 T,
        u_opt t + (fderiv ℝ (fun v ↦ r (c_opt t) v eps) (u_opt t)).adjoint (p t) = 0) := by
  let En := EuclideanSpace ℝ (Fin n)
  let Em := EuclideanSpace ℝ (Fin m)
  let K := Icc (0 : ℝ) T
  let c_C : C(K, En) := ⟨fun t ↦ c_opt t.1, htraj.2.1.domRestrict⟩
  let u_C : C(K, Em) := ⟨fun t ↦ u_opt t.1, hu_opt.domRestrict⟩
  let cs_C : C(K, En) := ⟨fun t ↦ c_star t.1, hc_star.domRestrict⟩
  let extE : C(K, En) → ℝ → En := fun f t ↦ f (projIcc 0 T hT.le t)
  let extM : C(K, Em) → ℝ → Em := fun f t ↦ f (projIcc 0 T hT.le t)
  have hextE_cont : ∀ f : C(K, En), Continuous (extE f) :=
    fun f ↦ f.continuous.comp continuous_projIcc
  have hextM_cont : ∀ f : C(K, Em), Continuous (extM f) :=
    fun f ↦ f.continuous.comp continuous_projIcc
  have hmem_ext : ∀ t : ℝ, (extE c_C t, extM u_C t) ∈ U_r := fun t ↦
    hmem _ (projIcc 0 T hT.le t).2
  let f_r : En × Em → En := fun z ↦ r z.1 z.2 eps
  have hDf_cont : ContinuousOn (fderiv ℝ f_r) U_r :=
    (hr_smooth.fderiv_of_isOpen hU_open (m := 0) (by simp)).continuousOn
  have hDf_comp : Continuous fun t : ℝ ↦ fderiv ℝ f_r (extE c_C t, extM u_C t) :=
    hDf_cont.comp_continuous ((hextE_cont c_C).prodMk (hextM_cont u_C)) hmem_ext
  let A : ℝ → (En →L[ℝ] En) := fun t ↦
    (fderiv ℝ f_r (extE c_C t, extM u_C t)).comp (.inl ℝ En Em)
  let B : ℝ → (Em →L[ℝ] En) := fun t ↦
    (fderiv ℝ f_r (extE c_C t, extM u_C t)).comp (.inr ℝ En Em)
  have hA_cont : Continuous A :=
    ((ContinuousLinearMap.compL ℝ En (En × Em) En).flip (.inl ℝ En Em)).continuous.comp hDf_comp
  have hB_cont : Continuous B :=
    ((ContinuousLinearMap.compL ℝ Em (En × Em) En).flip (.inr ℝ En Em)).continuous.comp hDf_comp
  have hA_eq : ∀ t : ℝ, A t = fderiv ℝ (fun x ↦ r x (extM u_C t) eps) (extE c_C t) := fun t ↦ by
    have hdiff := (hr_smooth.differentiableOn (by norm_num) _ (hmem_ext t)).differentiableAt
      (hU_open.mem_nhds (hmem_ext t))
    have hc : HasFDerivAt (fun x ↦ r x (extM u_C t) eps) (A t) (extE c_C t) := by
      convert hdiff.hasFDerivAt.comp (extE c_C t)
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) (extE c_C t) (extM u_C t)) using 1
      rfl
    exact hc.fderiv.symm
  have hB_eq : ∀ t : ℝ, B t = fderiv ℝ (fun v ↦ r (extE c_C t) v eps) (extM u_C t) := fun t ↦ by
    have hdiff := (hr_smooth.differentiableOn (by norm_num) _ (hmem_ext t)).differentiableAt
      (hU_open.mem_nhds (hmem_ext t))
    have hc : HasFDerivAt (fun v ↦ r (extE c_C t) v eps) (B t) (extM u_C t) := by
      convert hdiff.hasFDerivAt.comp (extM u_C t)
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) (extE c_C t) (extM u_C t)) using 1
      rfl
    exact hc.fderiv.symm
  have hu_ext_eq : ∀ t ∈ K, extM u_C t = u_opt t := fun t ht ↦ by
    dsimp only [extM, u_C]; rw [projIcc_of_mem hT.le ht]; rfl
  have hc_ext_eq : ∀ t ∈ K, extE c_C t = c_opt t := fun t ht ↦ by
    dsimp only [extE, c_C]; rw [projIcc_of_mem hT.le ht]; rfl
  let g_x : ℝ → En := fun t ↦ zeta • (extE c_C t - extE cs_C t)
  let g_f : En := chi • (c_opt T - c_star T)
  have hgx_cont : Continuous g_x :=
    (continuous_const : Continuous fun _ : ℝ ↦ zeta).smul ((hextE_cont c_C).sub (hextE_cont cs_C))
  let M_rev : ℝ → (En →L[ℝ] En) := fun s ↦ (A (T - s)).adjoint
  let f_rev : ℝ → En := fun s ↦ g_x (T - s)
  have hM_rev : Continuous M_rev :=
    ContinuousLinearMap.adjoint.continuous.comp (hA_cont.comp (continuous_const.sub continuous_id))
  have hf_rev : Continuous f_rev := hgx_cont.comp (continuous_const.sub continuous_id)
  let w : ℝ → En := fun s ↦
    TauCeti.dysonSeriesLeft M_rev s
      (g_f + ∫ τ in (0 : ℝ)..s, TauCeti.dysonSeries (-M_rev) τ (f_rev τ))
  let p : ℝ → En := fun t ↦ w (T - t)
  have hp_cont : Continuous p := by
    have hw_deriv : ∀ s, HasDerivAt w (M_rev s (w s) + f_rev s) s :=
      TauCeti.hasDerivAt_dysonSeriesLeft_apply_add_integral hM_rev hf_rev g_f
    exact (continuous_iff_continuousAt.mpr fun s ↦ (hw_deriv s).continuousAt).comp
      (continuous_const.sub continuous_id)
  have hp_deriv : ∀ t ∈ K, HasDerivAt p
      (-((fderiv ℝ (fun x ↦ r x (u_opt t) eps) (c_opt t)).adjoint (p t)) -
        zeta • (c_opt t - c_star t)) t := fun t ht ↦ by
    have hw := TauCeti.hasDerivAt_dysonSeriesLeft_apply_add_integral hM_rev hf_rev g_f (T - t)
    have ht_sub : HasDerivAt (fun τ : ℝ ↦ T - τ) (-1) t :=
      ((hasDerivAt_const t T).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have hcomp : HasDerivAt (fun τ ↦ w (T - τ))
        (-(M_rev (T - t) (w (T - t)) + f_rev (T - t))) t := by
      have hw' : HasDerivAt (fun s ↦ w s) (M_rev (T - t) (w (T - t)) + f_rev (T - t)) (T - t) := hw
      convert hw'.scomp t ht_sub using 1
      · rfl
      · rw [neg_one_smul]
    refine hcomp.congr_deriv ?_
    dsimp only [M_rev, f_rev, g_x, extE, extM, c_C, cs_C, p]
    rw [sub_sub_cancel, projIcc_of_mem hT.le ht]
    have hAt : A t = fderiv ℝ (fun x ↦ r x (u_opt t) eps) (c_opt t) := by
      rw [hA_eq t, hu_ext_eq t ht, hc_ext_eq t ht]
    rw [hAt]
    change -(ContinuousLinearMap.adjoint (fderiv ℝ (fun x ↦ r x (u_opt t) eps) (c_opt t))
      (w (T - t)) + zeta • (c_opt t - c_star t)) = _
    abel
  have hp_derivA : ∀ t ∈ K, HasDerivAt p (-((A t).adjoint (p t)) - zeta • (c_opt t - c_star t)) t :=
    fun t ht ↦ by
      have hAt : A t = fderiv ℝ (fun x ↦ r x (u_opt t) eps) (c_opt t) := by
        rw [hA_eq t, hu_ext_eq t ht, hc_ext_eq t ht]
      rw [hAt]; exact hp_deriv t ht
  have hp_term : p T = g_f := by
    change TauCeti.dysonSeriesLeft M_rev (T - T)
        (g_f + ∫ τ in (0 : ℝ)..(T - T), TauCeti.dysonSeries (-M_rev) τ (f_rev τ)) = g_f
    rw [sub_self, TauCeti.dysonSeriesLeft_zero, intervalIntegral.integral_same, add_zero,
      one_apply_eq_self]
  have hc_int_eq : ∀ t ∈ K, c_opt t = c₀ +
      ∫ τ in (0 : ℝ)..t, r (c_opt (projIcc 0 T hT.le τ)) (u_opt (projIcc 0 T hT.le τ)) eps := by
    intro t ht
    have hr_cont_all : Continuous fun τ ↦ r (extE c_C τ) (extM u_C τ) eps :=
      hr_smooth.continuousOn.comp_continuous ((hextE_cont c_C).prodMk (hextM_cont u_C)) hmem_ext
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (htraj.2.1.mono (Icc_subset_Icc_right ht.2))
      (fun τ hτ ↦ by
        have hτ_K : τ ∈ K := ⟨hτ.1.le, hτ.2.le.trans ht.2⟩
        have h1 : r (extE c_C τ) (extM u_C τ) eps = r (c_opt τ) (u_opt τ) eps := by
          rw [hc_ext_eq τ hτ_K, hu_ext_eq τ hτ_K]
        rw [h1]
        exact (htraj.2.2 τ hτ_K).hasDerivAt (Icc_mem_nhds hτ.1 (hτ.2.trans_le ht.2)))
      (hr_cont_all.intervalIntegrable 0 t)
    rw [htraj.1] at hftc
    rw [add_comm]
    exact eq_add_of_sub_eq hftc.symm
  have hDR₂_inv := pontryagin_volterra_isInvertible hT hA_cont
  have hA_full : ∀ t : K, A t.1 = (fderiv ℝ f_r (c_opt t.1, u_opt t.1)).comp (.inl ℝ _ _) :=
    fun t ↦ by dsimp only [A]; rw [hc_ext_eq t.1 t.2, hu_ext_eq t.1 t.2]
  have hB_full : ∀ t : K, B t.1 = (fderiv ℝ f_r (c_opt t.1, u_opt t.1)).comp (.inr ℝ _ _) :=
    fun t ↦ by dsimp only [B]; rw [hc_ext_eq t.1 t.2, hu_ext_eq t.1 t.2]
  have hstat_int : ∀ δu : C(K, Em),
      ∫ t in (0 : ℝ)..T, inner ℝ (u_opt t + (B t).adjoint (p t)) (extM δu t) = 0 :=
    fun δu ↦ pontryagin_first_variation_zero hT hU_open hr_smooth hc_star htraj hu_opt hmem hloc
      hp_cont hA_cont hB_cont hA_full hB_full hp_derivA hp_term hc_int_eq hDR₂_inv δu
  let stat_fn : ℝ → Em := fun t ↦ extM u_C t + (B t).adjoint (p t)
  have hstat_cont : Continuous stat_fn :=
    (hextM_cont u_C).add ((ContinuousLinearMap.adjoint.continuous.comp hB_cont).clm_apply hp_cont)
  let δu₀ : C(K, Em) := ⟨fun t ↦ -stat_fn t.1, hstat_cont.neg.comp continuous_subtype_val⟩
  have hstat₀ := hstat_int δu₀
  have hnorm_sq : ∫ t in (0 : ℝ)..T, ‖stat_fn t‖ ^ 2 = 0 := by
    have heq : (∫ t in (0 : ℝ)..T, ‖stat_fn t‖ ^ 2) =
        -(∫ t in (0 : ℝ)..T, inner ℝ (u_opt t + (B t).adjoint (p t)) (extM δu₀ t)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hT.le] at ht
      have hδ : extM δu₀ t = -stat_fn t := by
        dsimp only [extM, δu₀]; rw [projIcc_of_mem hT.le ht]; rfl
      rw [hδ, inner_neg_right, neg_neg]
      have hst : stat_fn t = u_opt t + (B t).adjoint (p t) := by
        dsimp only [stat_fn]; rw [hu_ext_eq t ht]
      rw [hst, real_inner_self_eq_norm_sq]
    rw [heq, hstat₀, neg_zero]
  have hzero := continuousOn_eq_zero_of_intervalIntegral_eq_zero hT
    (hstat_cont.norm.pow 2).continuousOn (fun t _ ↦ sq_nonneg _) hnorm_sq
  refine ⟨p, hp_cont.continuousOn, fun t ht ↦ ?_, hp_deriv, hp_term, fun t ht ↦ ?_⟩
  · rcases eq_or_lt_of_le ht.1 with rfl | hlt1
    · exact Or.inr (Or.inl rfl)
    · rcases eq_or_lt_of_le ht.2 with rfl | hlt2
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl ((htraj.2.2 t ht).hasDerivAt (Icc_mem_nhds hlt1 hlt2))
  · have hsq := hzero t ht
    have h0 : stat_fn t = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    dsimp only [stat_fn] at h0
    rw [hu_ext_eq t ht, hB_eq t, hc_ext_eq t ht, hu_ext_eq t ht] at h0
    exact h0

/-- **Pontryagin first-order necessary conditions for global minima** of the nonlinear Bolza
control problem. -/
theorem pontryagin_necessity_of_global_min
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {c_star : ℝ → EuclideanSpace ℝ (Fin n)} {chi zeta eps T : ℝ} (hT : 0 < T)
    {c₀ : EuclideanSpace ℝ (Fin n)} {c_opt : ℝ → EuclideanSpace ℝ (Fin n)}
    {u_opt : ℝ → EuclideanSpace ℝ (Fin m)}
    {U_r : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hU_open : IsOpen U_r)
    (hr_smooth : ContDiffOn ℝ 1 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      r z.1 z.2 eps) U_r)
    (hc_star : ContinuousOn c_star (Icc 0 T))
    (htraj : IsStateTrajectory r eps T c₀ c_opt u_opt)
    (hu_opt : ContinuousOn u_opt (Icc 0 T))
    (hmem : ∀ t ∈ Icc 0 T, (c_opt t, u_opt t) ∈ U_r)
    (hglob : ∀ (c : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)),
      IsStateTrajectory r eps T c₀ c u → ContinuousOn u (Icc 0 T) →
      (∀ t ∈ Icc 0 T, (c t, u t) ∈ U_r) →
      bolzaObjective c_star chi zeta T c_opt u_opt ≤ bolzaObjective c_star chi zeta T c u) :
    ∃ p : ℝ → EuclideanSpace ℝ (Fin n),
      ContinuousOn p (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt c_opt (r (c_opt t) (u_opt t) eps) t ∨ t = 0 ∨ t = T) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt p
        (-((fderiv ℝ (fun x ↦ r x (u_opt t) eps) (c_opt t)).adjoint (p t)) -
          zeta • (c_opt t - c_star t)) t) ∧
      p T = chi • (c_opt T - c_star T) ∧
      (∀ t ∈ Icc 0 T,
        u_opt t + (fderiv ℝ (fun v ↦ r (c_opt t) v eps) (u_opt t)).adjoint (p t) = 0) :=
  pontryagin_necessity_of_local_min hT hU_open hr_smooth hc_star htraj hu_opt hmem
    ⟨1, one_pos, fun c u htc huc hmc _ ↦ hglob c u htc huc hmc⟩

end PontryaginNecessity

end Papers.arxiv_2607_16188
