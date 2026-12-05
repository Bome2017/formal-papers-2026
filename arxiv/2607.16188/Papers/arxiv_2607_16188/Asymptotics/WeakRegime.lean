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

public import Papers.arxiv_2607_16188.Asymptotics.TaylorExpansion
public import Papers.arxiv_2607_16188.Bifurcations
public import Papers.arxiv_2607_16188.BoundaryLayer
public import Papers.arxiv_2607_16188.Formulation

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Analysis of the Weak-Control Regime: Rescalings and Three-Stage Hierarchy

Formalization of Section 3.3 (`\label{sec:weak_regime}`, Parts 1–3: Eqs. 181–187, 193–195,
201–205, 224–227) of Pearson W. Miller, *"Optimal control of symmetry-breaking dynamics near
criticality"* (`arXiv:2607.16188`), under standard Lean axioms. Eigenbasis projection, center-
manifold ODEs, and 1D Bolza tracking follow in
`Papers.«arxiv-2607.16188».Asymptotics.WeakCenterManifold`, and level-set feedback and the
Freidlin–Wentzell limit follow in `Papers.«arxiv-2607.16188».Asymptotics.WeakFeedback`.

## Main declarations

- **Cross-section potential bridge**: `V0_eq_canonPotentialV0`, `V1_eq_canonPotentialV1`,
  `V_eq_canonPotential` unifying `BoundaryLayer` (`V0`, `V1`, `V`) and `Bifurcations`
  (`canonPotentialV0`, `canonPotentialV1`, `canonPotential`).
- **Weak-control rescaling**: `IsWeakRescaledPMP`, `weak_rescaled_pmp_iff_physical`,
  `isWeakRescaledPMP_eq_scaled_form`, `isWeakRescaledPMP_of_local_min`, and
  `bolzaObjective_physical_eq_weak_rescaled`.
- **Three-stage asymptotic hierarchy**: `weak_three_stage_hierarchy` deriving the
  $O(\varepsilon^{1/2})$, $O(\varepsilon)$, and $O(\varepsilon^{3/2})$ hierarchy from
  `r_asymptotic_expansion_order_three`, `fderiv_state_asymptotic_order_two`, and
  `fderiv_control_asymptotic_order_zero`.

## Source correspondence

- `sec3_asymptotics.tex` Section 3.3 (`\label{sec:weak_regime}`): Eqs. (181)–(187),
  (193)–(195), (201)–(205), and (224)–(227).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Matrix RealInnerProductSpace

namespace Papers.arxiv_2607_16188

/-! ### 1. Cross-Section Potential Bridge (`Bifurcations` ↔ `BoundaryLayer`) -/

section PotentialBridge

/-- The Section 5 untilted double-well potential `V0` agrees identically with Section 4's
`canonPotentialV0`. -/
@[simp]
theorem V0_eq_canonPotentialV0 : V0 = canonPotentialV0 := rfl

/-- The Section 5 tracking tilt potential `V1` agrees identically with Section 4's
`canonPotentialV1`. -/
@[simp]
theorem V1_eq_canonPotentialV1 : V1 = canonPotentialV1 := rfl

/-- The Section 5 split canonical potential `V κ X_c X` equals Section 4's
`canonPotential κ X_c X`. -/
@[simp]
theorem V_eq_canonPotential (κ X_c X : ℝ) : V κ X_c X = canonPotential κ X_c X :=
  (canonPotential_eq_split κ X_c X).symm

end PotentialBridge

/-! ### 2. Weak-Control Rescalings (Eqs. 181–187) -/

section WeakRescaling

variable {n m : ℕ}

/-- Rescaled weak-control Pontryagin optimality conditions (Eqs. 184–186) in slow time
`τ ∈ [0, T_τ]` with terminal transversality `q(T_τ) = χ̃ • (c(T_τ) - c*(T_τ))`. -/
@[expose] def IsWeakRescaledPMP
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (c_star : ℝ → EuclideanSpace ℝ (Fin n)) (chiTilde zetaTilde eps T_tau : ℝ)
    (c₀ : EuclideanSpace ℝ (Fin n)) (c q : ℝ → EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  c 0 = c₀ ∧ ContinuousOn c (Icc 0 T_tau) ∧ ContinuousOn q (Icc 0 T_tau) ∧
    (∀ tau ∈ Icc 0 T_tau,
      HasDerivWithinAt c (eps⁻¹ • r (c tau) (u tau) eps) (Icc 0 T_tau) tau) ∧
    (∀ tau ∈ Icc 0 T_tau,
      HasDerivAt c (eps⁻¹ • r (c tau) (u tau) eps) tau ∨ tau = 0 ∨ tau = T_tau) ∧
    (∀ tau ∈ Icc 0 T_tau,
      HasDerivAt q (-(zetaTilde • (c tau - c_star tau)) -
        eps⁻¹ • (fderiv ℝ (fun x ↦ r x (u tau) eps) (c tau)).adjoint (q tau)) tau) ∧
    q T_tau = chiTilde • (c T_tau - c_star T_tau) ∧
    (∀ tau ∈ Icc 0 T_tau,
      u tau + eps • (fderiv ℝ (fun v ↦ r (c tau) v eps) (u tau)).adjoint (q tau) = 0)

lemma isWeakRescaledPMP_def
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (c_star : ℝ → EuclideanSpace ℝ (Fin n)) (chiTilde zetaTilde eps T_tau : ℝ)
    (c₀ : EuclideanSpace ℝ (Fin n)) (c q : ℝ → EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsWeakRescaledPMP r c_star chiTilde zetaTilde eps T_tau c₀ c q u =
      (c 0 = c₀ ∧ ContinuousOn c (Icc 0 T_tau) ∧ ContinuousOn q (Icc 0 T_tau) ∧
        (∀ tau ∈ Icc 0 T_tau,
          HasDerivWithinAt c (eps⁻¹ • r (c tau) (u tau) eps) (Icc 0 T_tau) tau) ∧
        (∀ tau ∈ Icc 0 T_tau,
          HasDerivAt c (eps⁻¹ • r (c tau) (u tau) eps) tau ∨ tau = 0 ∨ tau = T_tau) ∧
        (∀ tau ∈ Icc 0 T_tau,
          HasDerivAt q (-(zetaTilde • (c tau - c_star tau)) -
            eps⁻¹ • (fderiv ℝ (fun x ↦ r x (u tau) eps) (c tau)).adjoint (q tau)) tau) ∧
        q T_tau = chiTilde • (c T_tau - c_star T_tau) ∧
        (∀ tau ∈ Icc 0 T_tau,
          u tau + eps • (fderiv ℝ (fun v ↦ r (c tau) v eps) (u tau)).adjoint (q tau) = 0)) := rfl

@[simp, grind =]
lemma isWeakRescaledPMP_iff
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {c_star : ℝ → EuclideanSpace ℝ (Fin n)} {chiTilde zetaTilde eps T_tau : ℝ}
    {c₀ : EuclideanSpace ℝ (Fin n)} {c q : ℝ → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} :
    IsWeakRescaledPMP r c_star chiTilde zetaTilde eps T_tau c₀ c q u ↔
      c 0 = c₀ ∧ ContinuousOn c (Icc 0 T_tau) ∧ ContinuousOn q (Icc 0 T_tau) ∧
        (∀ tau ∈ Icc 0 T_tau,
          HasDerivWithinAt c (eps⁻¹ • r (c tau) (u tau) eps) (Icc 0 T_tau) tau) ∧
        (∀ tau ∈ Icc 0 T_tau,
          HasDerivAt c (eps⁻¹ • r (c tau) (u tau) eps) tau ∨ tau = 0 ∨ tau = T_tau) ∧
        (∀ tau ∈ Icc 0 T_tau,
          HasDerivAt q (-(zetaTilde • (c tau - c_star tau)) -
            eps⁻¹ • (fderiv ℝ (fun x ↦ r x (u tau) eps) (c tau)).adjoint (q tau)) tau) ∧
        q T_tau = chiTilde • (c T_tau - c_star T_tau) ∧
        (∀ tau ∈ Icc 0 T_tau,
          u tau + eps • (fderiv ℝ (fun v ↦ r (c tau) v eps) (u tau)).adjoint (q tau) = 0) :=
  Iff.rfl

/-- Exact equivalence between physical-time nonlinear Pontryagin optimality conditions and the
rescaled slow-time weak-regime PMP system Eqs. (184)–(186) under `τ = ε t`, `T_τ = ε T`,
`χ = ε χ̃`, `ζ = ε² ζ̃`, and `p(t) = ε q(ε t)` (`ε > 0`). -/
theorem weak_rescaled_pmp_iff_physical
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {c_star : ℝ → EuclideanSpace ℝ (Fin n)} {chiTilde zetaTilde eps T : ℝ}
    (heps : 0 < eps) {c₀ : EuclideanSpace ℝ (Fin n)}
    {c q : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)} :
    let T_tau : ℝ := eps * T
    let chi : ℝ := eps * chiTilde
    let zeta : ℝ := eps ^ 2 * zetaTilde
    let c_phys : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ c (eps * t)
    let u_phys : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ u (eps * t)
    let c_star_phys : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ c_star (eps * t)
    let p_phys : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ eps • q (eps * t)
    (IsStateTrajectory r eps T c₀ c_phys u_phys ∧
      ContinuousOn p_phys (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T,
        HasDerivAt c_phys (r (c_phys t) (u_phys t) eps) t ∨ t = 0 ∨ t = T) ∧
      (∀ t ∈ Icc 0 T,
        HasDerivAt p_phys
          (-((fderiv ℝ (fun x ↦ r x (u_phys t) eps) (c_phys t)).adjoint (p_phys t)) -
            zeta • (c_phys t - c_star_phys t)) t) ∧
      p_phys T = chi • (c_phys T - c_star_phys T) ∧
      (∀ t ∈ Icc 0 T,
        u_phys t + (fderiv ℝ (fun v ↦ r (c_phys t) v eps) (u_phys t)).adjoint (p_phys t) = 0)) ↔
      IsWeakRescaledPMP r c_star chiTilde zetaTilde eps T_tau c₀ c q u := by
  intro T_tau chi zeta c_phys u_phys c_star_phys p_phys
  have hmaps_to : MapsTo (fun t : ℝ ↦ eps * t) (Icc 0 T) (Icc 0 T_tau) := fun t ht ↦
    ⟨mul_nonneg heps.le ht.1, mul_le_mul_of_nonneg_left ht.2 heps.le⟩
  have hmaps_back : MapsTo (fun tau : ℝ ↦ eps⁻¹ * tau) (Icc 0 T_tau) (Icc 0 T) := fun tau htau ↦
    ⟨mul_nonneg (inv_nonneg.mpr heps.le) htau.1, by
      change eps⁻¹ * tau ≤ T
      rw [← div_eq_inv_mul, div_le_iff₀ heps]
      linarith [htau.2]⟩
  have hφ_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ eps * s) eps t := fun t ↦
    ((hasDerivAt_id' t).const_mul eps).congr_deriv (by ring)
  have hψ_deriv : ∀ tau : ℝ, HasDerivAt (fun s : ℝ ↦ eps⁻¹ * s) eps⁻¹ tau := fun tau ↦
    ((hasDerivAt_id' tau).const_mul eps⁻¹).congr_deriv (by ring)
  have hc_back : ∀ tau : ℝ, c_phys (eps⁻¹ * tau) = c tau := fun tau ↦ by
    simp only [c_phys, mul_inv_cancel_left₀ heps.ne']
  have hq_back : ∀ tau : ℝ, eps⁻¹ • p_phys (eps⁻¹ * tau) = q tau := fun tau ↦ by
    simp only [p_phys, mul_inv_cancel_left₀ heps.ne', inv_smul_smul₀ heps.ne']
  constructor
  · rintro ⟨⟨hc0, hc_cont, hc_derivW⟩, hp_cont, hc_deriv, hp_deriv, hp_term, hstat⟩
    have hc_cont_tau : ContinuousOn c (Icc 0 T_tau) :=
      (hc_cont.comp (continuous_const.mul continuous_id).continuousOn hmaps_back).congr
        fun tau _ ↦ (hc_back tau).symm
    have hq_cont_tau : ContinuousOn q (Icc 0 T_tau) := by
      have h1 : ContinuousOn (fun tau ↦ eps⁻¹ • p_phys (eps⁻¹ * tau)) (Icc 0 T_tau) :=
        (continuousOn_const (c := eps⁻¹)).smul
          (hp_cont.comp (continuous_const.mul continuous_id).continuousOn hmaps_back)
      exact h1.congr fun tau _ ↦ (hq_back tau).symm
    refine ⟨by simpa [c_phys] using hc0, hc_cont_tau, hq_cont_tau, ?_, ?_, ?_, ?_, ?_⟩
    · intro tau htau
      have hc_at : HasDerivWithinAt (fun s ↦ c_phys (eps⁻¹ * s))
          (eps⁻¹ • r (c_phys (eps⁻¹ * tau)) (u_phys (eps⁻¹ * tau)) eps) (Icc 0 T_tau) tau :=
        (hc_derivW (eps⁻¹ * tau) (hmaps_back htau)).scomp tau
          ((hψ_deriv tau).hasDerivWithinAt) hmaps_back
      refine (hc_at.congr (fun s _ ↦ (hc_back s).symm) (hc_back tau).symm).congr_deriv ?_
      simp only [c_phys, u_phys, mul_inv_cancel_left₀ heps.ne']
    · intro tau htau
      rcases hc_deriv (eps⁻¹ * tau) (hmaps_back htau) with hd | ht0 | htT
      · left
        have hcomp := hd.scomp tau (hψ_deriv tau)
        refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s ↦
          (hc_back s).symm)).congr_deriv ?_
        simp only [c_phys, u_phys, mul_inv_cancel_left₀ heps.ne']
      · right; left; calc tau = eps * (eps⁻¹ * tau) := (mul_inv_cancel_left₀ heps.ne' tau).symm
          _ = 0 := by rw [ht0, mul_zero]
      · right; right; calc tau = eps * (eps⁻¹ * tau) := (mul_inv_cancel_left₀ heps.ne' tau).symm
          _ = T_tau := by rw [htT]
    · intro tau htau
      have hd := ((hp_deriv (eps⁻¹ * tau) (hmaps_back htau)).scomp tau
        (hψ_deriv tau)).const_smul eps⁻¹
      refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦
        (hq_back s).symm)).congr_deriv ?_
      simp only [c_phys, u_phys, c_star_phys, p_phys, mul_inv_cancel_left₀ heps.ne',
        map_smul, smul_sub, smul_neg, smul_smul, zeta]
      rw [show eps⁻¹ * (eps⁻¹ * eps) = eps⁻¹ by field_simp [heps.ne'],
        show eps⁻¹ * (eps⁻¹ * (eps ^ 2 * zetaTilde)) = zetaTilde by field_simp [heps.ne'],
        ← smul_sub]
      abel
    · have hT_eq : p_phys T = eps • q T_tau := rfl
      rw [hT_eq] at hp_term
      have hp' := congrArg (eps⁻¹ • ·) hp_term
      simpa only [inv_smul_smul₀ heps.ne', chi, c_phys, c_star_phys, T_tau, smul_smul,
        inv_mul_cancel_left₀ heps.ne'] using hp'
    · intro tau htau
      have hs := hstat (eps⁻¹ * tau) (hmaps_back htau)
      simpa only [c_phys, u_phys, p_phys, mul_inv_cancel_left₀ heps.ne', map_smul] using hs
  · rintro ⟨hc0, hc_cont, hq_cont, hc_derivW, hc_deriv, hq_deriv, hq_term, hstat⟩
    have hc_cont_t : ContinuousOn c_phys (Icc 0 T) :=
      hc_cont.comp (continuous_const.mul continuous_id).continuousOn hmaps_to
    have hp_cont_t : ContinuousOn p_phys (Icc 0 T) :=
      (continuousOn_const (c := eps)).smul
        (hq_cont.comp (continuous_const.mul continuous_id).continuousOn hmaps_to)
    refine ⟨⟨by simpa [c_phys] using hc0, hc_cont_t, ?_⟩, hp_cont_t, ?_, ?_, ?_, ?_⟩
    · intro t ht
      have hsub := (hc_derivW (eps * t) (hmaps_to ht)).scomp t
        ((hφ_deriv t).hasDerivWithinAt) hmaps_to
      refine hsub.congr_deriv ?_
      simp only [c_phys, u_phys, smul_smul, mul_inv_cancel₀ heps.ne', one_smul]
    · intro t ht
      rcases hc_deriv (eps * t) (hmaps_to ht) with hd | ht0 | htT
      · left
        have hcomp := hd.scomp t (hφ_deriv t)
        refine hcomp.congr_deriv ?_
        simp only [c_phys, u_phys, smul_smul, mul_inv_cancel₀ heps.ne', one_smul]
      · right; left; exact (mul_eq_zero.mp ht0).resolve_left heps.ne'
      · right; right; exact mul_left_cancel₀ heps.ne' htT
    · intro t ht
      have hd := ((hq_deriv (eps * t) (hmaps_to ht)).scomp t (hφ_deriv t)).const_smul eps
      refine hd.congr_deriv ?_
      simp only [c_phys, u_phys, c_star_phys, p_phys, zeta, smul_sub, smul_neg, smul_smul,
        map_smul, mul_inv_cancel₀ heps.ne', one_smul]
      rw [show eps * (eps * zetaTilde) = eps ^ 2 * zetaTilde by ring]
      abel
    · change eps • q T_tau = (eps * chiTilde) • (c T_tau - c_star T_tau)
      rw [hq_term, smul_smul]
    · intro t ht
      have hs := hstat (eps * t) (hmaps_to ht)
      simpa only [c_phys, u_phys, p_phys, map_smul] using hs

/-- Un-inverted slow-time form Eqs. (184)–(186) of `IsWeakRescaledPMP` on `(0, T_τ)` and
`[0, T_τ]`. -/
theorem isWeakRescaledPMP_eq_scaled_form
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {c_star : ℝ → EuclideanSpace ℝ (Fin n)} {chiTilde zetaTilde eps T_tau : ℝ} (heps : eps ≠ 0)
    {c₀ : EuclideanSpace ℝ (Fin n)} {c q : ℝ → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hpmp : IsWeakRescaledPMP r c_star chiTilde zetaTilde eps T_tau c₀ c q u) :
    (∀ tau ∈ Ioo 0 T_tau, eps • deriv c tau = r (c tau) (u tau) eps) ∧
      (∀ tau ∈ Icc 0 T_tau, eps • deriv q tau =
        -(eps • zetaTilde • (c tau - c_star tau)) -
          (fderiv ℝ (fun x ↦ r x (u tau) eps) (c tau)).adjoint (q tau)) ∧
      q T_tau = chiTilde • (c T_tau - c_star T_tau) ∧
      (∀ tau ∈ Icc 0 T_tau,
        u tau + eps • (fderiv ℝ (fun v ↦ r (c tau) v eps) (u tau)).adjoint (q tau) = 0) := by
  rcases hpmp with ⟨_, _, _, hc_derivW, _, hq_deriv, hq_term, hstat⟩
  refine ⟨fun tau htau ↦ ?_, fun tau htau ↦ ?_, hq_term, hstat⟩
  · have hc_at := (hc_derivW tau (Ioo_subset_Icc_self htau)).hasDerivAt
      (Icc_mem_nhds htau.1 htau.2)
    rw [hc_at.deriv, smul_inv_smul₀ heps]
  · rw [(hq_deriv tau htau).deriv, smul_sub, smul_neg, smul_inv_smul₀ heps]

/-- Rescaled weak-regime Pontryagin necessity obtained directly from
`pontryagin_necessity_of_local_min` on physical horizon `T = T_τ / ε` (`ε > 0`, `T_τ > 0`). -/
theorem isWeakRescaledPMP_of_local_min
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {c_star : ℝ → EuclideanSpace ℝ (Fin n)} {chiTilde zetaTilde eps T_tau : ℝ}
    (heps : 0 < eps) (hT : 0 < T_tau) {c₀ : EuclideanSpace ℝ (Fin n)}
    {c : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    {U_r : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hU_open : IsOpen U_r)
    (hr_smooth : ContDiffOn ℝ 1 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      r z.1 z.2 eps) U_r)
    (hc_star : ContinuousOn c_star (Icc 0 T_tau))
    (hc_init : c 0 = c₀) (hc_cont : ContinuousOn c (Icc 0 T_tau))
    (hc_derivW : ∀ tau ∈ Icc 0 T_tau,
      HasDerivWithinAt c (eps⁻¹ • r (c tau) (u tau) eps) (Icc 0 T_tau) tau)
    (hu_cont : ContinuousOn u (Icc 0 T_tau))
    (hmem : ∀ tau ∈ Icc 0 T_tau, (c tau, u tau) ∈ U_r)
    (hloc : ∃ δ > 0, ∀ (c' : ℝ → EuclideanSpace ℝ (Fin n)) (u' : ℝ → EuclideanSpace ℝ (Fin m)),
      IsStateTrajectory r eps (T_tau / eps) c₀ c' u' → ContinuousOn u' (Icc 0 (T_tau / eps)) →
      (∀ t ∈ Icc 0 (T_tau / eps), (c' t, u' t) ∈ U_r) →
      (∀ t ∈ Icc 0 (T_tau / eps), ‖c' t - c (eps * t)‖ < δ ∧ ‖u' t - u (eps * t)‖ < δ) →
      bolzaObjective (fun t ↦ c_star (eps * t)) (eps * chiTilde) (eps ^ 2 * zetaTilde)
          (T_tau / eps) (fun t ↦ c (eps * t)) (fun t ↦ u (eps * t)) ≤
        bolzaObjective (fun t ↦ c_star (eps * t)) (eps * chiTilde) (eps ^ 2 * zetaTilde)
          (T_tau / eps) c' u') :
    ∃ q : ℝ → EuclideanSpace ℝ (Fin n),
      IsWeakRescaledPMP r c_star chiTilde zetaTilde eps T_tau c₀ c q u := by
  let T := T_tau / eps
  have hT_phys : 0 < T := div_pos hT heps
  have hT_eq : eps * T = T_tau := mul_div_cancel₀ T_tau heps.ne'
  have hmaps : MapsTo (fun t : ℝ ↦ eps * t) (Icc 0 T) (Icc 0 T_tau) := fun t ht ↦
    ⟨mul_nonneg heps.le ht.1, by rw [← hT_eq]; exact mul_le_mul_of_nonneg_left ht.2 heps.le⟩
  let c_phys : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ c (eps * t)
  let u_phys : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ u (eps * t)
  have htraj : IsStateTrajectory r eps T c₀ c_phys u_phys := by
    refine ⟨by simpa [c_phys] using hc_init,
      hc_cont.comp (continuous_const.mul continuous_id).continuousOn hmaps, fun t ht ↦ ?_⟩
    have hφ : HasDerivWithinAt (fun s : ℝ ↦ eps * s) eps (Icc 0 T) t :=
      (((hasDerivAt_id' t).const_mul eps).congr_deriv (by ring)).hasDerivWithinAt
    refine ((hc_derivW (eps * t) (hmaps ht)).scomp t hφ hmaps).congr_deriv ?_
    simp only [c_phys, u_phys, smul_smul, mul_inv_cancel₀ heps.ne', one_smul]
  obtain ⟨p, hp_cont, hc_deriv, hp_deriv, hp_term, hstat⟩ :=
    pontryagin_necessity_of_local_min hT_phys hU_open hr_smooth
      (hc_star.comp (continuous_const.mul continuous_id).continuousOn hmaps) htraj
      (hu_cont.comp (continuous_const.mul continuous_id).continuousOn hmaps)
      (fun t ht ↦ hmem (eps * t) (hmaps ht)) hloc
  let q : ℝ → EuclideanSpace ℝ (Fin n) := fun tau ↦ eps⁻¹ • p (eps⁻¹ * tau)
  refine ⟨q, ?_⟩
  rw [← hT_eq]
  refine (weak_rescaled_pmp_iff_physical heps (c := c) (q := q) (u := u)
    (c_star := c_star) (chiTilde := chiTilde) (zetaTilde := zetaTilde)).mp ?_
  have hp_eq : ∀ t : ℝ, eps • q (eps * t) = p t := fun t ↦ by
    dsimp only [q]
    rw [inv_mul_cancel_left₀ heps.ne', smul_inv_smul₀ heps.ne']
  have hp_fun : (fun t ↦ eps • q (eps * t)) = p := funext hp_eq
  rw [hp_fun]
  exact ⟨htraj, hp_cont, hc_deriv, hp_deriv, hp_term, hstat⟩

/-- Exact Bolza objective identity under the weak-control rescaling `τ = ε t`, `χ = ε χ̃`,
`ζ = ε² ζ̃`. -/
theorem bolzaObjective_physical_eq_weak_rescaled
    {c_star : ℝ → EuclideanSpace ℝ (Fin n)} {chiTilde zetaTilde eps T : ℝ} (heps : 0 < eps)
    {c : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)} :
    bolzaObjective (fun t ↦ c_star (eps * t)) (eps * chiTilde) (eps ^ 2 * zetaTilde) T
        (fun t ↦ c (eps * t)) (fun t ↦ u (eps * t)) =
      eps⁻¹ * ((1 / 2 : ℝ) * ∫ tau in (0 : ℝ)..(eps * T),
        (eps ^ 2 * zetaTilde * ‖c tau - c_star tau‖ ^ 2 + ‖u tau‖ ^ 2)) +
      eps * ((chiTilde / 2 : ℝ) * ‖c (eps * T) - c_star (eps * T)‖ ^ 2) := by
  rw [bolzaObjective_apply]
  let g : ℝ → ℝ := fun tau ↦ eps ^ 2 * zetaTilde * ‖c tau - c_star tau‖ ^ 2 + ‖u tau‖ ^ 2
  have hcomp : (∫ t in (0 : ℝ)..T, g (eps * t)) = eps⁻¹ • ∫ tau in (0 : ℝ)..(eps * T), g tau := by
    have h := intervalIntegral.integral_comp_mul_left g heps.ne' (a := (0 : ℝ)) (b := T)
    simpa [mul_zero, smul_eq_mul] using h
  rw [intervalIntegral.integral_const_mul]
  change (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, g (eps * t)) + _ = _
  rw [hcomp, smul_eq_mul]
  ring

end WeakRescaling

/-! ### 3. Three-Stage Asymptotic Hierarchy and Center-Manifold Projection -/

section AsymptoticHierarchy

variable {n m : ℕ}

private lemma eventually_mem_Ico_zero_one :
    ∀ᶠ eps : ℝ in 𝓝[≥] (0 : ℝ),
      0 ≤ eps ∧ eps < 1 ∧ 0 ≤ Real.sqrt eps ∧ Real.sqrt eps ≤ 1 := by
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos),
    self_mem_nhdsWithin] with eps heps hge
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hge] at heps
  exact ⟨hge, heps, Real.sqrt_nonneg eps,
    by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt heps.le⟩

private lemma isBigO_sqrt_of_eps_mul_sqrt {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : f =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps * Real.sqrt eps) :
    f =O[𝓝[≥] (0 : ℝ)] Real.sqrt := by
  refine hf.trans (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_mem_Ico_zero_one] with eps ⟨hge, heps, hs, _⟩
  rw [Real.norm_of_nonneg (mul_nonneg hge hs), Real.norm_of_nonneg hs, one_mul]
  exact mul_le_of_le_one_left hs heps.le

private lemma isBigO_sqrt_of_eps_sq {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : f =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2) :
    f =O[𝓝[≥] (0 : ℝ)] Real.sqrt := by
  refine hf.trans (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_mem_Ico_zero_one] with eps ⟨hge, heps, hs, hs1⟩
  rw [Real.norm_of_nonneg (sq_nonneg eps), Real.norm_of_nonneg hs, one_mul]
  calc eps ^ 2 = (eps * Real.sqrt eps) * Real.sqrt eps := by
        rw [mul_assoc, Real.mul_self_sqrt hge, sq]
    _ ≤ (1 * 1) * Real.sqrt eps := mul_le_mul_of_nonneg_right
        (mul_le_mul heps.le hs1 hs zero_le_one) hs
    _ = Real.sqrt eps := by ring

private lemma isBigO_poly_half_order {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v₁ v₂ v₃ : E) :
    (fun eps : ℝ ↦ Real.sqrt eps • v₁ + eps • v₂ + (eps * Real.sqrt eps) • v₃)
      =O[𝓝[≥] (0 : ℝ)] Real.sqrt := by
  have h1 : (fun eps : ℝ ↦ Real.sqrt eps • v₁) =O[𝓝[≥] (0 : ℝ)] Real.sqrt :=
    Asymptotics.IsBigO.of_bound ‖v₁‖ (Eventually.of_forall fun eps ↦ by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg eps), mul_comm])
  have h2 : (fun eps : ℝ ↦ eps • v₂) =O[𝓝[≥] (0 : ℝ)] Real.sqrt :=
    Asymptotics.IsBigO.of_bound ‖v₂‖ (by
      filter_upwards [eventually_mem_Ico_zero_one] with eps ⟨hge, _, hs, hs1⟩
      rw [norm_smul, Real.norm_of_nonneg hge, Real.norm_of_nonneg hs, mul_comm]
      exact mul_le_mul_of_nonneg_left (by
        calc eps = Real.sqrt eps * Real.sqrt eps := (Real.mul_self_sqrt hge).symm
          _ ≤ Real.sqrt eps * 1 := mul_le_mul_of_nonneg_left hs1 hs
          _ = Real.sqrt eps := mul_one _) (norm_nonneg v₂))
  have h3 : (fun eps : ℝ ↦ (eps * Real.sqrt eps) • v₃) =O[𝓝[≥] (0 : ℝ)] Real.sqrt :=
    Asymptotics.IsBigO.of_bound ‖v₃‖ (by
      filter_upwards [eventually_mem_Ico_zero_one] with eps ⟨hge, heps, hs, _⟩
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hge hs), Real.norm_of_nonneg hs, mul_comm]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hs heps.le) (norm_nonneg v₃))
  exact (h1.add h2).add h3

private lemma isBigO_eps_sq_of_ge_four {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {a b : ℕ} (hab : 4 ≤ a + b)
    (hg : g =O[𝓝[≥] (0 : ℝ)] fun eps ↦ (Real.sqrt eps) ^ a * (Real.sqrt eps) ^ b) :
    g =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2 := by
  refine hg.trans (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_mem_Ico_zero_one] with eps ⟨hge, _, hs, hs1⟩
  rw [← pow_add, Real.norm_of_nonneg (pow_nonneg hs _), Real.norm_of_nonneg (sq_nonneg eps),
    one_mul]
  calc (Real.sqrt eps) ^ (a + b) ≤ (Real.sqrt eps) ^ 4 := pow_le_pow_of_le_one hs hs1 hab
    _ = ((Real.sqrt eps) ^ 2) ^ 2 := by ring
    _ = eps ^ 2 := by rw [Real.sq_sqrt hge]

private lemma const_eq_zero_of_tendsto_nhdsGT {E : Type*} [TopologicalSpace E] [Zero E]
    [T2Space E] {v : E} (hv : Tendsto (fun _ : ℝ ↦ v) (𝓝[>] (0 : ℝ)) (𝓝 0)) : v = 0 :=
  tendsto_nhds_unique tendsto_const_nhds hv

private lemma isBigO_half_power_extract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v₁ v₂ v₃ : E}
    (h : (fun eps ↦ Real.sqrt eps • v₁ + eps • v₂ + (eps * Real.sqrt eps) • v₃)
      =O[𝓝[>] (0 : ℝ)] fun eps ↦ eps ^ 2) :
    v₁ = 0 ∧ v₂ = 0 ∧ v₃ = 0 := by
  have h1_eq : v₁ = 0 := by
    have h_div : (fun eps ↦ (Real.sqrt eps)⁻¹ •
        (Real.sqrt eps • v₁ + eps • v₂ + (eps * Real.sqrt eps) • v₃))
        =O[𝓝[>] (0 : ℝ)] fun eps ↦ eps * Real.sqrt eps := by
      have hinv := (Asymptotics.isBigO_refl (fun eps : ℝ ↦ (Real.sqrt eps)⁻¹)
        (𝓝[>] (0 : ℝ))).smul h
      refine hinv.congr' EventuallyEq.rfl ?_
      filter_upwards [self_mem_nhdsWithin] with eps (hpos : 0 < eps)
      have hs : 0 < Real.sqrt eps := Real.sqrt_pos.mpr hpos
      rw [smul_eq_mul]
      calc (Real.sqrt eps)⁻¹ * eps ^ 2
          = (Real.sqrt eps)⁻¹ * (Real.sqrt eps * Real.sqrt eps * eps) := by
              rw [Real.mul_self_sqrt hpos.le, sq]
        _ = eps * Real.sqrt eps := by field_simp [hs.ne']
    have h15_tend : Tendsto (fun eps : ℝ ↦ eps * Real.sqrt eps) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 : (0 : ℝ) * Real.sqrt 0 = 0 := by simp
      conv_rhs => rw [← h0]
      exact (continuous_id.mul Real.continuous_sqrt).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have h_tend0 := h_div.trans_tendsto h15_tend
    have h_diff : Tendsto (fun eps : ℝ ↦ Real.sqrt eps • v₂ + eps • v₃) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 : Real.sqrt 0 • v₂ + (0 : ℝ) • v₃ = 0 := by simp
      conv_rhs => rw [← h0]
      exact ((Real.continuous_sqrt.smul continuous_const).add
        (continuous_id.smul continuous_const)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h_const : Tendsto (fun _ : ℝ ↦ v₁) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hsub := h_tend0.sub h_diff
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with eps (hpos : 0 < eps)
      have hs : Real.sqrt eps ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      simp only [smul_add, smul_smul, inv_mul_cancel₀ hs, one_smul]
      rw [show (Real.sqrt eps)⁻¹ * eps = Real.sqrt eps by
        calc (Real.sqrt eps)⁻¹ * eps
            = (Real.sqrt eps)⁻¹ * (Real.sqrt eps * Real.sqrt eps) := by
                rw [Real.mul_self_sqrt hpos.le]
          _ = Real.sqrt eps := by field_simp [hs]]
      rw [show (Real.sqrt eps)⁻¹ * (eps * Real.sqrt eps) = eps by field_simp [hs]]
      abel
    exact const_eq_zero_of_tendsto_nhdsGT h_const
  subst h1_eq
  have h2_eq : v₂ = 0 := by
    have h_div : (fun eps ↦ eps⁻¹ • (eps • v₂ + (eps * Real.sqrt eps) • v₃))
        =O[𝓝[>] (0 : ℝ)] id := by
      have hinv := (Asymptotics.isBigO_refl (fun eps : ℝ ↦ eps⁻¹) (𝓝[>] (0 : ℝ))).smul h
      refine hinv.congr' ?_ ?_
      · filter_upwards with eps; simp
      · filter_upwards [self_mem_nhdsWithin] with eps (hpos : 0 < eps)
        rw [smul_eq_mul, sq, inv_mul_cancel_left₀ hpos.ne']
        rfl
    have hid_tend : Tendsto (id : ℝ → ℝ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
    have h_tend0 := h_div.trans_tendsto hid_tend
    have h_diff : Tendsto (fun eps : ℝ ↦ Real.sqrt eps • v₃) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 : Real.sqrt 0 • v₃ = 0 := by simp
      conv_rhs => rw [← h0]
      exact (Real.continuous_sqrt.smul continuous_const).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have h_const : Tendsto (fun _ : ℝ ↦ v₂) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hsub := h_tend0.sub h_diff
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with eps (hpos : 0 < eps)
      simp only [smul_add, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
      rw [show eps⁻¹ * (eps * Real.sqrt eps) = Real.sqrt eps by field_simp [hpos.ne']]
      abel
    exact const_eq_zero_of_tendsto_nhdsGT h_const
  subst h2_eq
  have h3_eq : v₃ = 0 := by
    have h_div : (fun eps ↦ (eps * Real.sqrt eps)⁻¹ • ((eps * Real.sqrt eps) • v₃))
        =O[𝓝[>] (0 : ℝ)] Real.sqrt := by
      have hinv := (Asymptotics.isBigO_refl (fun eps : ℝ ↦ (eps * Real.sqrt eps)⁻¹)
        (𝓝[>] (0 : ℝ))).smul h
      refine hinv.congr' ?_ ?_
      · filter_upwards with eps; simp
      · filter_upwards [self_mem_nhdsWithin] with eps (hpos : 0 < eps)
        have hs : 0 < Real.sqrt eps := Real.sqrt_pos.mpr hpos
        rw [smul_eq_mul, sq]
        field_simp [hpos.ne', hs.ne']
        exact (Real.sq_sqrt hpos.le).symm
    have hs_tend : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [Real.sqrt_zero] using
        (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have h_const : Tendsto (fun _ : ℝ ↦ v₃) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine (h_div.trans_tendsto hs_tend).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with eps (hpos : 0 < eps)
      have hs : 0 < Real.sqrt eps := Real.sqrt_pos.mpr hpos
      rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero hpos.ne' hs.ne'), one_smul]
    exact const_eq_zero_of_tendsto_nhdsGT h_const
  exact ⟨rfl, rfl, h3_eq⟩

private lemma isBigO_half_one_extract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v₁ v₂ : E}
    (h : (fun eps ↦ Real.sqrt eps • v₁ + eps • v₂)
      =O[𝓝[>] (0 : ℝ)] fun eps ↦ eps * Real.sqrt eps) :
    v₁ = 0 ∧ v₂ = 0 := by
  have h1_eq : v₁ = 0 := by
    have h_div : (fun eps ↦ (Real.sqrt eps)⁻¹ • (Real.sqrt eps • v₁ + eps • v₂))
        =O[𝓝[>] (0 : ℝ)] id := by
      have hinv := (Asymptotics.isBigO_refl (fun eps : ℝ ↦ (Real.sqrt eps)⁻¹)
        (𝓝[>] (0 : ℝ))).smul h
      refine hinv.congr' EventuallyEq.rfl ?_
      filter_upwards [self_mem_nhdsWithin] with eps (hpos : 0 < eps)
      have hs : 0 < Real.sqrt eps := Real.sqrt_pos.mpr hpos
      rw [smul_eq_mul]
      field_simp [hs.ne']
      rfl
    have hid_tend : Tendsto (id : ℝ → ℝ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
    have h_tend0 := h_div.trans_tendsto hid_tend
    have h_diff : Tendsto (fun eps : ℝ ↦ Real.sqrt eps • v₂) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 : Real.sqrt 0 • v₂ = 0 := by simp
      conv_rhs => rw [← h0]
      exact (Real.continuous_sqrt.smul continuous_const).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have h_const : Tendsto (fun _ : ℝ ↦ v₁) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hsub := h_tend0.sub h_diff
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with eps (hpos : 0 < eps)
      have hs : Real.sqrt eps ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      simp only [smul_add, smul_smul, inv_mul_cancel₀ hs, one_smul]
      rw [show (Real.sqrt eps)⁻¹ * eps = Real.sqrt eps by
        calc (Real.sqrt eps)⁻¹ * eps
            = (Real.sqrt eps)⁻¹ * (Real.sqrt eps * Real.sqrt eps) := by
                rw [Real.mul_self_sqrt hpos.le]
          _ = Real.sqrt eps := by field_simp [hs]]
      abel
    exact const_eq_zero_of_tendsto_nhdsGT h_const
  subst h1_eq
  have h2_eq : v₂ = 0 := by
    have h_div : (fun eps ↦ eps⁻¹ • (eps • v₂)) =O[𝓝[>] (0 : ℝ)] Real.sqrt := by
      have hinv := (Asymptotics.isBigO_refl (fun eps : ℝ ↦ eps⁻¹) (𝓝[>] (0 : ℝ))).smul h
      refine hinv.congr' ?_ ?_
      · filter_upwards with eps; simp
      · filter_upwards [self_mem_nhdsWithin] with eps (hpos : 0 < eps)
        rw [smul_eq_mul, inv_mul_cancel_left₀ hpos.ne']
    have hs_tend : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [Real.sqrt_zero] using
        (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have h_const : Tendsto (fun _ : ℝ ↦ v₂) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine (h_div.trans_tendsto hs_tend).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with eps (hpos : 0 < eps)
      rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
    exact const_eq_zero_of_tendsto_nhdsGT h_const
  exact ⟨rfl, h2_eq⟩

private lemma isBigO_clm_apply_half_expand
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : ℝ → E →L[ℝ] F} {L₀ L₁ L₂ : E →L[ℝ] F}
    {q : ℝ → E} {q₁ q₂ q₃ : E}
    (hL : (fun eps ↦ L eps - (L₀ + Real.sqrt eps • L₁ + eps • L₂))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps * Real.sqrt eps)
    (hq : (fun eps ↦ q eps - (Real.sqrt eps • q₁ + eps • q₂ + (eps * Real.sqrt eps) • q₃))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2) :
    (fun eps ↦ L eps (q eps) -
        (Real.sqrt eps • L₀ q₁ + eps • (L₀ q₂ + L₁ q₁) +
          (eps * Real.sqrt eps) • (L₀ q₃ + L₁ q₂ + L₂ q₁)))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2 := by
  let L_hat : ℝ → E →L[ℝ] F := fun eps ↦ L₀ + Real.sqrt eps • L₁ + eps • L₂
  let q_hat : ℝ → E := fun eps ↦ Real.sqrt eps • q₁ + eps • q₂ + (eps * Real.sqrt eps) • q₃
  have hq_sqrt : q_hat =O[𝓝[≥] (0 : ℝ)] Real.sqrt := isBigO_poly_half_order q₁ q₂ q₃
  have hq_full : q =O[𝓝[≥] (0 : ℝ)] Real.sqrt := by
    have hadd := (isBigO_sqrt_of_eps_sq hq).add hq_sqrt
    refine hadd.congr' (Eventually.of_forall fun eps ↦ ?_) EventuallyEq.rfl
    dsimp only [q_hat]; abel
  have h1 : (fun eps ↦ (L eps - L_hat eps) (q eps)) =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2 := by
    have h0 : (fun eps ↦ (L eps - L_hat eps) (q eps)) =O[𝓝[≥] (0 : ℝ)]
        fun eps ↦ ‖L eps - L_hat eps‖ * ‖q eps‖ :=
      Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun eps ↦ by
        rw [one_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact (L eps - L_hat eps).le_opNorm (q eps))
    refine h0.trans (isBigO_eps_sq_of_ge_four (a := 3) (b := 1) (le_refl 4) ?_)
    have h3 : (fun eps ↦ ‖L eps - L_hat eps‖) =O[𝓝[≥] (0 : ℝ)] fun eps ↦ (Real.sqrt eps) ^ 3 :=
      hL.norm_left.trans (Asymptotics.IsBigO.of_bound 1 (by
        filter_upwards [self_mem_nhdsWithin] with eps hge
        have hs := Real.sqrt_nonneg eps
        rw [Real.norm_of_nonneg (mul_nonneg hge hs), Real.norm_of_nonneg (pow_nonneg hs 3),
          one_mul, show (Real.sqrt eps) ^ 3 = eps * Real.sqrt eps by
            rw [show (Real.sqrt eps) ^ 3 = (Real.sqrt eps) ^ 2 * Real.sqrt eps by ring,
              Real.sq_sqrt hge]]))
    have h1' : (fun eps ↦ ‖q eps‖) =O[𝓝[≥] (0 : ℝ)] fun eps ↦ (Real.sqrt eps) ^ 1 :=
      hq_full.norm_left.trans (Asymptotics.IsBigO.of_bound 1 (by
        filter_upwards [self_mem_nhdsWithin] with eps _
        simp))
    exact h3.mul h1'
  have hL_hat_bdd : L_hat =O[𝓝[≥] (0 : ℝ)] fun _ : ℝ ↦ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (‖L₀‖ + ‖L₁‖ + ‖L₂‖) ?_
    filter_upwards [eventually_mem_Ico_zero_one] with eps ⟨hge, heps, _, hs1⟩
    rw [norm_one, mul_one]
    calc ‖L₀ + Real.sqrt eps • L₁ + eps • L₂‖
        ≤ ‖L₀‖ + ‖Real.sqrt eps • L₁‖ + ‖eps • L₂‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ = ‖L₀‖ + Real.sqrt eps * ‖L₁‖ + eps * ‖L₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg eps),
            Real.norm_of_nonneg hge]
      _ ≤ ‖L₀‖ + 1 * ‖L₁‖ + 1 * ‖L₂‖ := by gcongr
      _ = ‖L₀‖ + ‖L₁‖ + ‖L₂‖ := by ring
  have h2 : (fun eps ↦ L_hat eps (q eps - q_hat eps)) =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2 := by
    have h0 : (fun eps ↦ L_hat eps (q eps - q_hat eps)) =O[𝓝[≥] (0 : ℝ)]
        fun eps ↦ ‖L_hat eps‖ * ‖q eps - q_hat eps‖ :=
      Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun eps ↦ by
        rw [one_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact (L_hat eps).le_opNorm _)
    exact h0.trans (by simpa using hL_hat_bdd.norm_left.mul hq.norm_left)
  have h3_tail : (fun eps ↦
        (eps ^ 2) • (L₁ q₃ + L₂ q₂) + (eps ^ 2 * Real.sqrt eps) • (L₂ q₃))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (‖L₁ q₃ + L₂ q₂‖ + ‖L₂ q₃‖) ?_
    filter_upwards [eventually_mem_Ico_zero_one] with eps ⟨_, _, _, hs1⟩
    rw [Real.norm_of_nonneg (sq_nonneg eps)]
    calc ‖(eps ^ 2) • (L₁ q₃ + L₂ q₂) + (eps ^ 2 * Real.sqrt eps) • (L₂ q₃)‖
        ≤ ‖(eps ^ 2) • (L₁ q₃ + L₂ q₂)‖ + ‖(eps ^ 2 * Real.sqrt eps) • (L₂ q₃)‖ :=
          norm_add_le _ _
      _ = eps ^ 2 * ‖L₁ q₃ + L₂ q₂‖ + (eps ^ 2 * Real.sqrt eps) * ‖L₂ q₃‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg eps),
            Real.norm_of_nonneg (mul_nonneg (sq_nonneg eps) (Real.sqrt_nonneg eps))]
      _ ≤ eps ^ 2 * ‖L₁ q₃ + L₂ q₂‖ + (eps ^ 2 * 1) * ‖L₂ q₃‖ := by gcongr
      _ = (‖L₁ q₃ + L₂ q₂‖ + ‖L₂ q₃‖) * eps ^ 2 := by ring
  refine ((h1.add h2).add h3_tail).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with eps hge
  have hsq : Real.sqrt eps * Real.sqrt eps = eps := Real.mul_self_sqrt hge
  have hexp : L_hat eps (q_hat eps) =
      Real.sqrt eps • L₀ q₁ + eps • (L₀ q₂ + L₁ q₁) +
        (eps * Real.sqrt eps) • (L₀ q₃ + L₁ q₂ + L₂ q₁) +
        ((eps ^ 2) • (L₁ q₃ + L₂ q₂) + (eps ^ 2 * Real.sqrt eps) • (L₂ q₃)) := by
    dsimp only [L_hat, q_hat]
    simp only [add_apply, smul_apply, map_add, map_smul, smul_add, smul_smul]
    rw [hsq]
    have hc1 : Real.sqrt eps * eps = eps * Real.sqrt eps := mul_comm _ _
    have hc2 : eps * eps = eps ^ 2 := (sq eps).symm
    have hc3 : eps * Real.sqrt eps * eps = eps ^ 2 * Real.sqrt eps := by ring
    have hc4 : eps * Real.sqrt eps * Real.sqrt eps = eps ^ 2 := by rw [mul_assoc, hsq, sq]
    rw [hc1, hc2, hc3, hc4]
    abel
  have hdiff : (L eps - L_hat eps) (q eps) + L_hat eps (q eps - q_hat eps) =
      L eps (q eps) - L_hat eps (q_hat eps) := by
    simp only [sub_apply, map_sub]
    abel
  rw [hdiff, hexp]
  abel

private lemma contDiffAt_state_zero_of_joint
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hr4 : ContDiffAt ℝ 4 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
      r z.1 z.2.1 z.2.2) 0) :
    ContDiffAt ℝ 4 (fun c ↦ r c 0 0) 0 := by
  let emb : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ := fun c ↦ (c, 0, 0)
  have hemb : ContDiff ℝ 4 emb :=
    contDiff_id.prodMk (contDiff_const.prodMk contDiff_const)
  exact show ContDiffAt ℝ 4
      ((fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
        r z.1 z.2.1 z.2.2) ∘ emb) 0 from
    hr4.comp (f := emb) 0 hemb.contDiffAt

private lemma secondStateDerivAtOrigin_symm
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hr2 : ContDiffAt ℝ 2 (fun c ↦ r c 0 0) 0) (x y : EuclideanSpace ℝ (Fin n)) :
    secondStateDerivAtOrigin r x y = secondStateDerivAtOrigin r y x :=
  (hr2.isSymmSndFDerivAt (by simp)).eq x y

private lemma thirdStateDerivBilinAtOrigin_eq
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (c₁ c₂ v : EuclideanSpace ℝ (Fin n)) :
    thirdStateDerivBilinAtOrigin r c₁ c₂ v = thirdStateDerivAtOrigin r c₁ c₂ v := by
  rw [thirdStateDerivBilinAtOrigin_apply, thirdStateDerivAtOrigin_def,
    iteratedFDeriv_succ_apply_right, iteratedFDeriv_two_apply]
  rfl

private lemma isBigO_eps_sq_id :
    (fun eps : ℝ ↦ eps ^ 2) =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_mem_Ico_zero_one] with eps ⟨hge, heps, _, _⟩
  rw [Real.norm_of_nonneg (sq_nonneg eps), Real.norm_of_nonneg hge, one_mul, sq]
  exact mul_le_of_le_one_left hge heps.le

private lemma isBigO_eps_mul_sqrt_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) :
    (fun eps : ℝ ↦ (eps * Real.sqrt eps) • v) =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps := by
  refine Asymptotics.IsBigO.of_bound ‖v‖ ?_
  filter_upwards [eventually_mem_Ico_zero_one] with eps ⟨hge, _, hs, hs1⟩
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hge hs), Real.norm_of_nonneg hge, mul_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hge hs1) (norm_nonneg v)

private lemma isBigO_sub_sqrt_smul_of_order_three {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {f₁ f₂ f₃ : E}
    (hf : (fun eps ↦ f eps - (Real.sqrt eps • f₁ + eps • f₂ + (eps * Real.sqrt eps) • f₃))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2) :
    (fun eps ↦ f eps - Real.sqrt eps • f₁) =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps := by
  have hsub : (fun eps ↦ f eps - Real.sqrt eps • f₁) =
      fun eps ↦ (f eps - (Real.sqrt eps • f₁ + eps • f₂ + (eps * Real.sqrt eps) • f₃)) +
        (eps • f₂ + (eps * Real.sqrt eps) • f₃) := by
    ext eps : 1; abel
  rw [hsub]
  have h2 : (fun eps : ℝ ↦ eps • f₂) =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps :=
    Asymptotics.IsBigO.of_bound ‖f₂‖ (Eventually.of_forall fun eps ↦ by
      rw [norm_smul, mul_comm])
  exact (hf.trans isBigO_eps_sq_id).add (h2.add (isBigO_eps_mul_sqrt_id f₃))

private lemma isBigO_sqrt_of_order_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f₁ f₂ f₃ : E}
    (hf : (fun eps ↦ f eps - (Real.sqrt eps • f₁ + eps • f₂ + (eps * Real.sqrt eps) • f₃))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2) :
    f =O[𝓝[≥] (0 : ℝ)] Real.sqrt := by
  have hadd := (isBigO_sqrt_of_eps_sq hf).add (isBigO_poly_half_order f₁ f₂ f₃)
  refine hadd.congr' (Eventually.of_forall fun eps ↦ ?_) EventuallyEq.rfl
  dsimp only; abel

private lemma isBigO_eps_sq_eps_mul_sqrt :
    (fun eps : ℝ ↦ eps ^ 2) =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps * Real.sqrt eps := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_mem_Ico_zero_one] with eps ⟨hge, _, hs, hs1⟩
  rw [Real.norm_of_nonneg (sq_nonneg eps), Real.norm_of_nonneg (mul_nonneg hge hs), one_mul]
  calc eps ^ 2 = eps * (Real.sqrt eps * Real.sqrt eps) := by rw [Real.mul_self_sqrt hge, sq]
    _ = (eps * Real.sqrt eps) * Real.sqrt eps := by ring
    _ ≤ (eps * Real.sqrt eps) * 1 := mul_le_mul_of_nonneg_left hs1 (mul_nonneg hge hs)
    _ = eps * Real.sqrt eps := mul_one _

private lemma weak_control_hierarchy
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hr2 : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
      r z.1 z.2.1 z.2.2) 0)
    {c_eps q_eps : ℝ → EuclideanSpace ℝ (Fin n)} {u_eps : ℝ → EuclideanSpace ℝ (Fin m)}
    (c₁ c₂ c₃ q₁ q₂ q₃ : EuclideanSpace ℝ (Fin n)) (u₁ u₂ u₃ : EuclideanSpace ℝ (Fin m))
    (hc_exp : (fun eps ↦ c_eps eps -
        (Real.sqrt eps • c₁ + eps • c₂ + (eps * Real.sqrt eps) • c₃))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2)
    (hq_exp : (fun eps ↦ q_eps eps -
        (Real.sqrt eps • q₁ + eps • q₂ + (eps * Real.sqrt eps) • q₃))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2)
    (hu_exp : (fun eps ↦ u_eps eps -
        (Real.sqrt eps • u₁ + eps • u₂ + (eps * Real.sqrt eps) • u₃))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2)
    (heq186 : ∀ᶠ eps in 𝓝[>] (0 : ℝ), u_eps eps +
      eps • (fderiv ℝ (fun v ↦ r (c_eps eps) v eps) (u_eps eps)).adjoint (q_eps eps) = 0) :
    u₁ = 0 ∧ u₂ = 0 ∧ u₃ = -(controlJacobianAtOrigin r).adjoint q₁ := by
  have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[≥] (0 : ℝ) := nhdsWithin_mono 0 Ioi_subset_Ici_self
  have hc_sqrt := isBigO_sqrt_of_order_three hc_exp
  have hq_sqrt := isBigO_sqrt_of_order_three hq_exp
  have hu_sqrt := isBigO_sqrt_of_order_three hu_exp
  have hDu := fderiv_control_asymptotic_order_zero hr2 hc_sqrt hu_sqrt
  have hDu_adj : (fun eps ↦
        (fderiv ℝ (fun v ↦ r (c_eps eps) v eps) (u_eps eps)).adjoint -
          (controlJacobianAtOrigin r).adjoint)
      =O[𝓝[≥] (0 : ℝ)] Real.sqrt := by
    have hiso : (fun eps ↦
          (fderiv ℝ (fun v ↦ r (c_eps eps) v eps) (u_eps eps)).adjoint -
            (controlJacobianAtOrigin r).adjoint)
        =O[𝓝[≥] (0 : ℝ)] fun eps ↦
          fderiv ℝ (fun v ↦ r (c_eps eps) v eps) (u_eps eps) - controlJacobianAtOrigin r :=
      Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun eps ↦ by
        rw [one_mul, ← map_sub, ContinuousLinearMap.adjoint.norm_map])
    exact hiso.trans hDu
  have hq_eps1 := isBigO_sub_sqrt_smul_of_order_three hq_exp
  have hDu_q : (fun eps ↦
        (fderiv ℝ (fun v ↦ r (c_eps eps) v eps) (u_eps eps)).adjoint (q_eps eps) -
          Real.sqrt eps • (controlJacobianAtOrigin r).adjoint q₁)
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps := by
    have hterm1 : (fun eps ↦
          ((fderiv ℝ (fun v ↦ r (c_eps eps) v eps) (u_eps eps)).adjoint -
            (controlJacobianAtOrigin r).adjoint) (q_eps eps))
        =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps := by
      have h0 : (fun eps ↦
            ((fderiv ℝ (fun v ↦ r (c_eps eps) v eps) (u_eps eps)).adjoint -
              (controlJacobianAtOrigin r).adjoint) (q_eps eps))
          =O[𝓝[≥] (0 : ℝ)] fun eps ↦
            ‖(fderiv ℝ (fun v ↦ r (c_eps eps) v eps) (u_eps eps)).adjoint -
              (controlJacobianAtOrigin r).adjoint‖ * ‖q_eps eps‖ :=
        Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun eps ↦ by
          rw [one_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact ContinuousLinearMap.le_opNorm _ _)
      exact h0.trans ((hDu_adj.norm_left.mul hq_sqrt.norm_left).trans
        (Asymptotics.IsBigO.of_bound 1 (by
          filter_upwards [self_mem_nhdsWithin] with eps hge
          rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg eps) (Real.sqrt_nonneg eps)),
            Real.norm_of_nonneg hge, Real.mul_self_sqrt hge, one_mul])))
    have hterm2 : (fun eps ↦ (controlJacobianAtOrigin r).adjoint (q_eps eps - Real.sqrt eps • q₁))
        =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps :=
      ((controlJacobianAtOrigin r).adjoint.isBigO_comp _ _).trans hq_eps1
    refine (hterm1.add hterm2).congr' (Eventually.of_forall fun eps ↦ ?_) EventuallyEq.rfl
    dsimp only
    simp only [sub_apply, map_sub, map_smul]
    abel
  have heps_Du : (fun eps ↦ eps •
        ((fderiv ℝ (fun v ↦ r (c_eps eps) v eps) (u_eps eps)).adjoint (q_eps eps) -
          Real.sqrt eps • (controlJacobianAtOrigin r).adjoint q₁))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2 := by
    have hs := (Asymptotics.isBigO_refl (fun eps : ℝ ↦ eps) (𝓝[≥] (0 : ℝ))).smul hDu_q
    refine hs.congr' EventuallyEq.rfl (Eventually.of_forall fun eps ↦ ?_)
    dsimp only; rw [smul_eq_mul, sq]
  have hu_extract : (fun eps ↦ Real.sqrt eps • u₁ + eps • u₂ +
        (eps * Real.sqrt eps) • (u₃ + (controlJacobianAtOrigin r).adjoint q₁))
      =O[𝓝[>] (0 : ℝ)] fun eps ↦ eps ^ 2 := by
    refine ((hu_exp.add heps_Du).mono hmono).neg_left.congr' ?_ EventuallyEq.rfl
    filter_upwards [heq186] with eps heq
    have h1 : u_eps eps - (Real.sqrt eps • u₁ + eps • u₂ + (eps * Real.sqrt eps) • u₃) +
        eps • ((fderiv ℝ (fun v ↦ r (c_eps eps) v eps) (u_eps eps)).adjoint (q_eps eps) -
          Real.sqrt eps • (controlJacobianAtOrigin r).adjoint q₁) =
        (u_eps eps + eps • (fderiv ℝ (fun v ↦ r (c_eps eps) v eps) (u_eps eps)).adjoint
          (q_eps eps)) - (Real.sqrt eps • u₁ + eps • u₂ +
            (eps * Real.sqrt eps) • (u₃ + (controlJacobianAtOrigin r).adjoint q₁)) := by
      rw [smul_sub, smul_add, smul_smul]; abel
    rw [h1, heq, zero_sub, neg_neg]
  obtain ⟨hu₁, hu₂, hu₃_add⟩ := isBigO_half_power_extract hu_extract
  exact ⟨hu₁, hu₂, eq_neg_of_add_eq_zero_left hu₃_add⟩

private lemma weak_state_hierarchy
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hr0 : r 0 0 0 = 0)
    (hr4 : ContDiffAt ℝ 4 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
      r z.1 z.2.1 z.2.2) 0)
    {c_eps dc_eps : ℝ → EuclideanSpace ℝ (Fin n)} {u_eps : ℝ → EuclideanSpace ℝ (Fin m)}
    (c₁ c₂ c₃ dc₁ : EuclideanSpace ℝ (Fin n)) (u₃ : EuclideanSpace ℝ (Fin m))
    (hc_exp : (fun eps ↦ c_eps eps -
        (Real.sqrt eps • c₁ + eps • c₂ + (eps * Real.sqrt eps) • c₃))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2)
    (hu_exp : (fun eps ↦ u_eps eps -
        (Real.sqrt eps • (0 : EuclideanSpace ℝ (Fin m)) +
          eps • (0 : EuclideanSpace ℝ (Fin m)) + (eps * Real.sqrt eps) • u₃))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2)
    (hdc_exp : (fun eps ↦ dc_eps eps - Real.sqrt eps • dc₁) =O[𝓝[≥] (0 : ℝ)] id)
    (heq184 : ∀ᶠ eps in 𝓝[>] (0 : ℝ), eps • dc_eps eps = r (c_eps eps) (u_eps eps) eps) :
    jacobianAtOrigin r *ᵥ WithLp.ofLp c₁ = 0 ∧
      (WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp c₂) +
        (1 / 2 : ℝ) • secondStateDerivAtOrigin r c₁ c₁ + paramDerivAtOrigin r = 0) ∧
      (dc₁ = WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp c₃) +
        secondStateDerivAtOrigin r c₁ c₂ + (1 / 6 : ℝ) • thirdStateDerivAtOrigin r c₁ c₁ c₁ +
        paramStateDerivAtOrigin r c₁ + controlJacobianAtOrigin r u₃) := by
  have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[≥] (0 : ℝ) := nhdsWithin_mono 0 Ioi_subset_Ici_self
  have hr_exp := r_asymptotic_expansion_order_three hr0 hr4 c₁ c₂ c₃ 0 0 u₃ hc_exp hu_exp
  have hdc_eps_mul : (fun eps ↦ eps • dc_eps eps - (eps * Real.sqrt eps) • dc₁)
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2 := by
    have hs := (Asymptotics.isBigO_refl (fun eps : ℝ ↦ eps) (𝓝[≥] (0 : ℝ))).smul hdc_exp
    refine hs.congr' (Eventually.of_forall fun eps ↦ ?_) (Eventually.of_forall fun eps ↦ ?_)
    · dsimp only; rw [smul_sub, smul_smul]
    · dsimp only [id_eq]; rw [smul_eq_mul, sq]
  have hr_o1_simp : fderiv ℝ (fun x ↦ r x 0 0) 0 c₁ + controlJacobianAtOrigin r 0 =
      WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp c₁) := by
    ext i; rw [map_zero, add_zero, WithLp.ofLp_toLp, jacobianAtOrigin_def, jacobianAt_mulVec]
  have hr_o2_simp : fderiv ℝ (fun x ↦ r x 0 0) 0 c₂ + controlJacobianAtOrigin r 0 +
      (1 / 2 : ℝ) • secondStateDerivAtOrigin r c₁ c₁ + paramDerivAtOrigin r +
      secondControlStateDerivAtOrigin r 0 c₁ + (1 / 2 : ℝ) • secondControlDerivAtOrigin r 0 0 =
      WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp c₂) +
        (1 / 2 : ℝ) • secondStateDerivAtOrigin r c₁ c₁ + paramDerivAtOrigin r := by
    have hA : fderiv ℝ (fun x ↦ r x 0 0) 0 c₂ =
        WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp c₂) := by
      ext i; rw [WithLp.ofLp_toLp, jacobianAtOrigin_def, jacobianAt_mulVec]
    rw [hA]
    simp only [map_zero, zero_apply, smul_zero, add_zero]
  have hr_o3_simp : fderiv ℝ (fun x ↦ r x 0 0) 0 c₃ + secondStateDerivAtOrigin r c₁ c₂ +
      (1 / 6 : ℝ) • thirdStateDerivAtOrigin r c₁ c₁ c₁ + paramStateDerivAtOrigin r c₁ +
      controlJacobianAtOrigin r u₃ + secondControlStateDerivAtOrigin r 0 c₁ +
      secondControlStateDerivAtOrigin r 0 c₂ + secondControlDerivAtOrigin r 0 0 +
      paramControlDerivAtOrigin r 0 + (1 / 6 : ℝ) • thirdControlDerivAtOrigin r 0 0 0 +
      (1 / 2 : ℝ) • thirdControlControlStateDerivAtOrigin r 0 0 c₁ +
      (1 / 2 : ℝ) • thirdStateStateControlDerivAtOrigin r c₁ c₁ 0 =
      WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp c₃) +
        secondStateDerivAtOrigin r c₁ c₂ + (1 / 6 : ℝ) • thirdStateDerivAtOrigin r c₁ c₁ c₁ +
        paramStateDerivAtOrigin r c₁ + controlJacobianAtOrigin r u₃ := by
    have hA : fderiv ℝ (fun x ↦ r x 0 0) 0 c₃ =
        WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp c₃) := by
      ext i; rw [WithLp.ofLp_toLp, jacobianAtOrigin_def, jacobianAt_mulVec]
    have hT0 : thirdControlDerivAtOrigin r 0 0 0 = 0 := by
      rw [thirdControlDerivAtOrigin_def]
      have hz : (![(0 : EuclideanSpace ℝ (Fin m)), 0, 0] :
          Fin 3 → EuclideanSpace ℝ (Fin m)) = 0 := by ext i j; fin_cases i <;> simp
      rw [hz, ContinuousMultilinearMap.map_zero]
    have hT1 : thirdControlControlStateDerivAtOrigin r 0 0 c₁ = 0 := by
      rw [thirdControlControlStateDerivAtOrigin_def]; simp
    have hT2 : thirdStateStateControlDerivAtOrigin r c₁ c₁ 0 = 0 := by
      rw [thirdStateStateControlDerivAtOrigin_def]; simp
    rw [hA, hT0, hT1, hT2]
    simp only [map_zero, zero_apply, smul_zero, add_zero]
  have hc_extract : (fun eps ↦
        Real.sqrt eps • (WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp c₁)) +
        eps • (WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp c₂) +
          (1 / 2 : ℝ) • secondStateDerivAtOrigin r c₁ c₁ + paramDerivAtOrigin r) +
        (eps * Real.sqrt eps) • (WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp c₃) +
          secondStateDerivAtOrigin r c₁ c₂ + (1 / 6 : ℝ) • thirdStateDerivAtOrigin r c₁ c₁ c₁ +
          paramStateDerivAtOrigin r c₁ + controlJacobianAtOrigin r u₃ - dc₁))
      =O[𝓝[>] (0 : ℝ)] fun eps ↦ eps ^ 2 := by
    refine ((hdc_eps_mul.sub hr_exp).mono hmono).congr' ?_ EventuallyEq.rfl
    filter_upwards [heq184] with eps heq
    rw [heq, hr_o1_simp, hr_o2_simp, hr_o3_simp, smul_sub]
    abel
  obtain ⟨hc1_Lp, hc2_eq, hc3_sub⟩ := isBigO_half_power_extract hc_extract
  have hc1_eq : jacobianAtOrigin r *ᵥ WithLp.ofLp c₁ = 0 := by
    ext i; exact congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hc1_Lp
  exact ⟨hc1_eq, hc2_eq, (sub_eq_zero.mp hc3_sub).symm⟩

private lemma weak_costate_hierarchy
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hr4 : ContDiffAt ℝ 4 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
      r z.1 z.2.1 z.2.2) 0)
    {zetaTilde : ℝ}
    {c_eps q_eps c_star_eps dq_eps : ℝ → EuclideanSpace ℝ (Fin n)}
    {u_eps : ℝ → EuclideanSpace ℝ (Fin m)}
    (c₁ c₂ c₃ q₁ q₂ q₃ c_star₁ dq₁ : EuclideanSpace ℝ (Fin n)) (u₃ : EuclideanSpace ℝ (Fin m))
    (hc_exp : (fun eps ↦ c_eps eps -
        (Real.sqrt eps • c₁ + eps • c₂ + (eps * Real.sqrt eps) • c₃))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2)
    (hq_exp : (fun eps ↦ q_eps eps -
        (Real.sqrt eps • q₁ + eps • q₂ + (eps * Real.sqrt eps) • q₃))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2)
    (hu_exp : (fun eps ↦ u_eps eps -
        (Real.sqrt eps • (0 : EuclideanSpace ℝ (Fin m)) +
          eps • (0 : EuclideanSpace ℝ (Fin m)) + (eps * Real.sqrt eps) • u₃))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2)
    (hcs_exp : (fun eps ↦ c_star_eps eps - Real.sqrt eps • c_star₁) =O[𝓝[≥] (0 : ℝ)] id)
    (hdq_exp : (fun eps ↦ dq_eps eps - Real.sqrt eps • dq₁) =O[𝓝[≥] (0 : ℝ)] id)
    (heq185 : ∀ᶠ eps in 𝓝[>] (0 : ℝ), eps • dq_eps eps =
      -(eps * zetaTilde) • (c_eps eps - c_star_eps eps) -
        (fderiv ℝ (fun x ↦ r x (u_eps eps) eps) (c_eps eps)).adjoint (q_eps eps)) :
    WithLp.ofLp q₁ ᵥ* jacobianAtOrigin r = 0 ∧
      (WithLp.toLp 2 (WithLp.ofLp q₂ ᵥ* jacobianAtOrigin r) +
        (secondStateDerivAtOrigin r c₁).adjoint q₁ = 0) ∧
      (dq₁ = zetaTilde • (c_star₁ - c₁) -
        WithLp.toLp 2 (WithLp.ofLp q₃ ᵥ* jacobianAtOrigin r) -
        (secondStateDerivAtOrigin r c₁).adjoint q₂ -
        (secondStateDerivAtOrigin r c₂).adjoint q₁ -
        (1 / 2 : ℝ) • (thirdStateDerivBilinAtOrigin r c₁ c₁).adjoint q₁ -
        (stateParamDerivAtOrigin r).adjoint q₁) := by
  have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[≥] (0 : ℝ) := nhdsWithin_mono 0 Ioi_subset_Ici_self
  have hc_o2 : (fun eps ↦ c_eps eps - (Real.sqrt eps • c₁ + eps • c₂))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps * Real.sqrt eps := by
    have hsplit : (fun eps ↦ c_eps eps - (Real.sqrt eps • c₁ + eps • c₂)) =
        fun eps ↦ (c_eps eps - (Real.sqrt eps • c₁ + eps • c₂ + (eps * Real.sqrt eps) • c₃)) +
          (eps * Real.sqrt eps) • c₃ := by ext eps : 1; abel
    rw [hsplit]
    have h3 : (fun eps : ℝ ↦ (eps * Real.sqrt eps) • c₃) =O[𝓝[≥] (0 : ℝ)]
        fun eps ↦ eps * Real.sqrt eps :=
      Asymptotics.IsBigO.of_bound ‖c₃‖ (Eventually.of_forall fun eps ↦ by
        rw [norm_smul, mul_comm])
    exact (hc_exp.trans isBigO_eps_sq_eps_mul_sqrt).add h3
  have hu_o15 : u_eps =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps * Real.sqrt eps := by
    have hsplit : u_eps = fun eps ↦
        (u_eps eps - (Real.sqrt eps • (0 : EuclideanSpace ℝ (Fin m)) +
          eps • (0 : EuclideanSpace ℝ (Fin m)) + (eps * Real.sqrt eps) • u₃)) +
          (eps * Real.sqrt eps) • u₃ := by ext eps : 1; simp
    rw [hsplit]
    have h3 : (fun eps : ℝ ↦ (eps * Real.sqrt eps) • u₃) =O[𝓝[≥] (0 : ℝ)]
        fun eps ↦ eps * Real.sqrt eps :=
      Asymptotics.IsBigO.of_bound ‖u₃‖ (Eventually.of_forall fun eps ↦ by
        rw [norm_smul, mul_comm])
    exact (hu_exp.trans isBigO_eps_sq_eps_mul_sqrt).add h3
  have hDc := fderiv_state_asymptotic_order_two hr4 c₁ c₂ hc_o2 hu_o15
  have hDc_adj : (fun eps ↦
        (fderiv ℝ (fun x ↦ r x (u_eps eps) eps) (c_eps eps)).adjoint -
          ((fderiv ℝ (fun x ↦ r x 0 0) 0).adjoint +
            Real.sqrt eps • (secondStateDerivAtOrigin r c₁).adjoint +
            eps • ((secondStateDerivAtOrigin r c₂).adjoint + (stateParamDerivAtOrigin r).adjoint +
              (1 / 2 : ℝ) • (thirdStateDerivBilinAtOrigin r c₁ c₁).adjoint)))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps * Real.sqrt eps := by
    have hiso : (fun eps ↦
          (fderiv ℝ (fun x ↦ r x (u_eps eps) eps) (c_eps eps)).adjoint -
            ((fderiv ℝ (fun x ↦ r x 0 0) 0).adjoint +
              Real.sqrt eps • (secondStateDerivAtOrigin r c₁).adjoint +
              eps • ((secondStateDerivAtOrigin r c₂).adjoint + (stateParamDerivAtOrigin r).adjoint +
                (1 / 2 : ℝ) • (thirdStateDerivBilinAtOrigin r c₁ c₁).adjoint)))
        =O[𝓝[≥] (0 : ℝ)] fun eps ↦
          fderiv ℝ (fun x ↦ r x (u_eps eps) eps) (c_eps eps) -
            (fderiv ℝ (fun x ↦ r x 0 0) 0 +
              Real.sqrt eps • secondStateDerivAtOrigin r c₁ +
              eps • (secondStateDerivAtOrigin r c₂ + stateParamDerivAtOrigin r +
                (1 / 2 : ℝ) • thirdStateDerivBilinAtOrigin r c₁ c₁)) :=
      Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun eps ↦ by
        rw [one_mul]
        have hlin : (fderiv ℝ (fun x ↦ r x (u_eps eps) eps) (c_eps eps) -
              (fderiv ℝ (fun x ↦ r x 0 0) 0 +
                Real.sqrt eps • secondStateDerivAtOrigin r c₁ +
                eps • (secondStateDerivAtOrigin r c₂ + stateParamDerivAtOrigin r +
                  (1 / 2 : ℝ) • thirdStateDerivBilinAtOrigin r c₁ c₁))).adjoint =
            (fderiv ℝ (fun x ↦ r x (u_eps eps) eps) (c_eps eps)).adjoint -
              ((fderiv ℝ (fun x ↦ r x 0 0) 0).adjoint +
                Real.sqrt eps • (secondStateDerivAtOrigin r c₁).adjoint +
                eps • ((secondStateDerivAtOrigin r c₂).adjoint +
                  (stateParamDerivAtOrigin r).adjoint +
                  (1 / 2 : ℝ) • (thirdStateDerivBilinAtOrigin r c₁ c₁).adjoint)) := by
          simp only [map_sub, map_add, map_smulₛₗ, starRingEnd_apply, star_trivial]
        rw [← hlin, ContinuousLinearMap.adjoint.norm_map])
    exact hiso.trans hDc
  have hDc_q := isBigO_clm_apply_half_expand hDc_adj hq_exp
  have hdq_eps_mul : (fun eps ↦ eps • dq_eps eps - (eps * Real.sqrt eps) • dq₁)
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2 := by
    have hs := (Asymptotics.isBigO_refl (fun eps : ℝ ↦ eps) (𝓝[≥] (0 : ℝ))).smul hdq_exp
    refine hs.congr' (Eventually.of_forall fun eps ↦ ?_) (Eventually.of_forall fun eps ↦ ?_)
    · dsimp only; rw [smul_sub, smul_smul]
    · dsimp only [id_eq]; rw [smul_eq_mul, sq]
  have h_track_rem : (fun eps ↦ -(eps * zetaTilde) • (c_eps eps - c_star_eps eps) -
        (eps * Real.sqrt eps) • (zetaTilde • (c_star₁ - c₁)))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2 := by
    have hc_o1 := isBigO_sub_sqrt_smul_of_order_three hc_exp
    have hdiff_id : (fun eps ↦ (c_eps eps - c_star_eps eps) - Real.sqrt eps • (c₁ - c_star₁))
        =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps := by
      refine (hc_o1.sub hcs_exp).congr' (Eventually.of_forall fun eps ↦ ?_)
        (Eventually.of_forall fun _ ↦ rfl)
      dsimp only; rw [smul_sub]; abel
    have hmul : (fun eps ↦ -(eps * zetaTilde) • (c_eps eps - c_star_eps eps -
          Real.sqrt eps • (c₁ - c_star₁)))
        =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2 := by
      have hs := (Asymptotics.isBigO_refl (fun eps : ℝ ↦ -(eps * zetaTilde))
        (𝓝[≥] (0 : ℝ))).smul hdiff_id
      refine hs.trans (Asymptotics.IsBigO.of_bound |zetaTilde| (Eventually.of_forall fun eps ↦ ?_))
      rw [smul_eq_mul, Real.norm_of_nonneg (sq_nonneg eps), norm_mul, norm_neg, norm_mul,
        Real.norm_eq_abs, Real.norm_eq_abs]
      exact le_of_eq (by
        calc |eps| * |zetaTilde| * |eps| = |zetaTilde| * (|eps| * |eps|) := by ring
          _ = |zetaTilde| * eps ^ 2 := by rw [← abs_mul, ← sq, abs_sq])
    refine hmul.congr' (Eventually.of_forall fun eps ↦ ?_) EventuallyEq.rfl
    ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hA0_adj₁ : (fderiv ℝ (fun x ↦ r x 0 0) 0).adjoint q₁ =
      WithLp.toLp 2 (WithLp.ofLp q₁ ᵥ* jacobianAtOrigin r) :=
    adjoint_fderiv_state_eq_vecMul r 0 0 0 q₁
  have hA0_adj₂ : (fderiv ℝ (fun x ↦ r x 0 0) 0).adjoint q₂ =
      WithLp.toLp 2 (WithLp.ofLp q₂ ᵥ* jacobianAtOrigin r) :=
    adjoint_fderiv_state_eq_vecMul r 0 0 0 q₂
  have hA0_adj₃ : (fderiv ℝ (fun x ↦ r x 0 0) 0).adjoint q₃ =
      WithLp.toLp 2 (WithLp.ofLp q₃ ᵥ* jacobianAtOrigin r) :=
    adjoint_fderiv_state_eq_vecMul r 0 0 0 q₃
  have hq_extract : (fun eps ↦
        Real.sqrt eps • (-(WithLp.toLp 2 (WithLp.ofLp q₁ ᵥ* jacobianAtOrigin r))) +
        eps • (-(WithLp.toLp 2 (WithLp.ofLp q₂ ᵥ* jacobianAtOrigin r) +
          (secondStateDerivAtOrigin r c₁).adjoint q₁)) +
        (eps * Real.sqrt eps) • (zetaTilde • (c_star₁ - c₁) -
          WithLp.toLp 2 (WithLp.ofLp q₃ ᵥ* jacobianAtOrigin r) -
          (secondStateDerivAtOrigin r c₁).adjoint q₂ -
          (secondStateDerivAtOrigin r c₂).adjoint q₁ -
          (1 / 2 : ℝ) • (thirdStateDerivBilinAtOrigin r c₁ c₁).adjoint q₁ -
          (stateParamDerivAtOrigin r).adjoint q₁ - dq₁))
      =O[𝓝[>] (0 : ℝ)] fun eps ↦ eps ^ 2 := by
    refine (((hdq_eps_mul.sub h_track_rem).add hDc_q).mono hmono).congr' ?_
      EventuallyEq.rfl
    filter_upwards [heq185] with eps heq
    ext i
    have h0i := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) heq
    simp only [hA0_adj₁, hA0_adj₂, hA0_adj₃, add_apply, smul_apply, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul] at h0i ⊢
    linear_combination h0i
  obtain ⟨hq1_Lp, hq2_neg, hq3_sub⟩ := isBigO_half_power_extract hq_extract
  have hq1_eq : WithLp.ofLp q₁ ᵥ* jacobianAtOrigin r = 0 := by
    have h0 : WithLp.toLp 2 (WithLp.ofLp q₁ ᵥ* jacobianAtOrigin r) = 0 := neg_eq_zero.mp hq1_Lp
    ext i; exact congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) h0
  exact ⟨hq1_eq, neg_eq_zero.mp hq2_neg, (sub_eq_zero.mp hq3_sub).symm⟩

/-- **Three-stage weak-regime asymptotic hierarchy** at orders `O(ε^{1/2})` (Eqs. 193–195),
`O(ε)` (Eqs. 201–205), and `O(ε^{3/2})` (Eqs. 224–227), derived from
`r_asymptotic_expansion_order_three`, `fderiv_state_asymptotic_order_two`, and
`fderiv_control_asymptotic_order_zero`. -/
theorem weak_three_stage_hierarchy
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hr0 : r 0 0 0 = 0)
    (hr4 : ContDiffAt ℝ 4 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
      r z.1 z.2.1 z.2.2) 0)
    {zetaTilde : ℝ}
    {c_eps q_eps c_star_eps dc_eps dq_eps : ℝ → EuclideanSpace ℝ (Fin n)}
    {u_eps : ℝ → EuclideanSpace ℝ (Fin m)}
    (c₁ c₂ c₃ q₁ q₂ q₃ c_star₁ dc₁ dq₁ : EuclideanSpace ℝ (Fin n))
    (u₁ u₂ u₃ : EuclideanSpace ℝ (Fin m))
    (hc_exp : (fun eps ↦ c_eps eps -
        (Real.sqrt eps • c₁ + eps • c₂ + (eps * Real.sqrt eps) • c₃))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2)
    (hq_exp : (fun eps ↦ q_eps eps -
        (Real.sqrt eps • q₁ + eps • q₂ + (eps * Real.sqrt eps) • q₃))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2)
    (hu_exp : (fun eps ↦ u_eps eps -
        (Real.sqrt eps • u₁ + eps • u₂ + (eps * Real.sqrt eps) • u₃))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2)
    (hcs_exp : (fun eps ↦ c_star_eps eps - Real.sqrt eps • c_star₁) =O[𝓝[≥] (0 : ℝ)] id)
    (hdc_exp : (fun eps ↦ dc_eps eps - Real.sqrt eps • dc₁) =O[𝓝[≥] (0 : ℝ)] id)
    (hdq_exp : (fun eps ↦ dq_eps eps - Real.sqrt eps • dq₁) =O[𝓝[≥] (0 : ℝ)] id)
    (heq184 : ∀ᶠ eps in 𝓝[>] (0 : ℝ), eps • dc_eps eps = r (c_eps eps) (u_eps eps) eps)
    (heq185 : ∀ᶠ eps in 𝓝[>] (0 : ℝ), eps • dq_eps eps =
      -(eps * zetaTilde) • (c_eps eps - c_star_eps eps) -
        (fderiv ℝ (fun x ↦ r x (u_eps eps) eps) (c_eps eps)).adjoint (q_eps eps))
    (heq186 : ∀ᶠ eps in 𝓝[>] (0 : ℝ), u_eps eps +
      eps • (fderiv ℝ (fun v ↦ r (c_eps eps) v eps) (u_eps eps)).adjoint (q_eps eps) = 0) :
    (jacobianAtOrigin r *ᵥ WithLp.ofLp c₁ = 0 ∧
      WithLp.ofLp q₁ ᵥ* jacobianAtOrigin r = 0 ∧ u₁ = 0) ∧
    (WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp c₂) +
        (1 / 2 : ℝ) • secondStateDerivAtOrigin r c₁ c₁ + paramDerivAtOrigin r = 0 ∧
      WithLp.toLp 2 (WithLp.ofLp q₂ ᵥ* jacobianAtOrigin r) +
        (secondStateDerivAtOrigin r c₁).adjoint q₁ = 0 ∧ u₂ = 0) ∧
    (dc₁ = WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp c₃) +
        secondStateDerivAtOrigin r c₁ c₂ + (1 / 6 : ℝ) • thirdStateDerivAtOrigin r c₁ c₁ c₁ +
        paramStateDerivAtOrigin r c₁ + controlJacobianAtOrigin r u₃ ∧
      dq₁ = zetaTilde • (c_star₁ - c₁) -
        WithLp.toLp 2 (WithLp.ofLp q₃ ᵥ* jacobianAtOrigin r) -
        (secondStateDerivAtOrigin r c₁).adjoint q₂ -
        (secondStateDerivAtOrigin r c₂).adjoint q₁ -
        (1 / 2 : ℝ) • (thirdStateDerivBilinAtOrigin r c₁ c₁).adjoint q₁ -
        (stateParamDerivAtOrigin r).adjoint q₁ ∧
      u₃ = -(controlJacobianAtOrigin r).adjoint q₁) := by
  have hr2 : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
      r z.1 z.2.1 z.2.2) 0 := hr4.of_le (by norm_num)
  obtain ⟨hu₁, hu₂, hu₃⟩ := weak_control_hierarchy hr2 c₁ c₂ c₃ q₁ q₂ q₃ u₁ u₂ u₃ hc_exp hq_exp
    hu_exp heq186
  subst hu₁ hu₂
  obtain ⟨hc1_eq, hc2_eq, hdc1_eq⟩ := weak_state_hierarchy hr0 hr4 c₁ c₂ c₃ dc₁ u₃ hc_exp hu_exp
    hdc_exp heq184
  obtain ⟨hq1_eq, hq2_eq, hdq1_eq⟩ := weak_costate_hierarchy hr4 c₁ c₂ c₃ q₁ q₂ q₃ c_star₁ dq₁ u₃
    hc_exp hq_exp hu_exp hcs_exp hdq_exp heq185
  exact ⟨⟨hc1_eq, hq1_eq, rfl⟩, ⟨hc2_eq, hq2_eq, rfl⟩, ⟨hdc1_eq, hdq1_eq, hu₃⟩⟩

end AsymptoticHierarchy

end Papers.arxiv_2607_16188
