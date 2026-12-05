module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia L. Celora, Marjorie Watts, Carles
   Falcó, Mohit P. Dalwadi, "A nonlinear theory for chemotactic fronts of mixed populations",
   arXiv:2606.17891 (v2), https://arxiv.org/abs/2606.17891. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_17891.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Leading-Order Diffusive Fronts and Sublimits A and B

This module formalizes the leading-order diffusive-front reduction (`D_ρ ≫ 1`) for the
travelling-wave chemotaxis system in *A nonlinear theory for chemotactic fronts of mixed
populations* (`arXiv:2606.17891v2`), including global existence and uniqueness of the implicit
solution, its far-field monotonicity and limits, and convergence to Sublimits A (`χ_ρ → 0⁺`)
and B (`χ_ρ → ∞`).

## Main declarations

- `travellingWave_rescaled_iff`: spatial rescaling `Z = z / D_ρ` of the `(ρ, S)` system.
- `diffusiveLeadingODE_iff_rho_eq`: equivalence between the leading-order consumer ODE and
  `DiffusiveLeadingODE`.
- `diffusiveImplicitLHS`, `diffusiveLeadingODE_iff_implicit`: separated-variables implicit
  relation for the leading-order signal front.
- `existsUnique_diffusiveLeading_solution`, `diffusiveLeading_rho_limits`: global existence,
  uniqueness, differentiability, strict anti-monotonicity, and far-field limits of `(S₀, ρ₀)`.
- `signalSublimitB`, `sensorSublimitB`, `signalSublimitB_ode`, `sensorSublimitB_ode`,
  `tendsto_diffusiveLeading_atTop_chiRho`: explicit Sublimit B (`χ_ρ → ∞`) profiles, ODEs,
  and pointwise convergence of the implicit diffusive front.
- `signalSublimitA`, `consumerSublimitA`, `sensorSublimitA`, `signalSublimitA_ode`,
  `consumerSublimitA_ode`, `sensorSublimitA_ode`, `sensorSublimitA_eq_betaKernel`,
  `tendsto_diffusiveLeading_zero_chiRho`: explicit Sublimit A (`χ_ρ → 0⁺`) profiles, ODEs,
  Beta-kernel representation, and pointwise convergence of the implicit diffusive front.

## Source correspondence

- Compiled source `apssamp.tex` (`arXiv:2606.17891v2`):
  - Section 2 (`eq:S explicit`, `eq:rho explicit`), Section 3.1 (`limitB:S&rho`),
    Appendix C.1 (`sys: asymptotic smooth`, `reduced ODE TW problem limitA`, `limitI:dS`,
    `limitI:S`, `explicit solution large chi limit`, `explicit solution small chi limit`),
    Appendix D.1 (`sensor` Beta-kernel form).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_17891

open Filter Set Topology

/-! ### Spatial rescaling `Z = z / D_ρ` -/

private lemma deriv_comp_mul_left (f : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0) (Z : ℝ) :
    deriv (fun t ↦ f (c * t)) Z = c * deriv f (c * Z) := by
  by_cases hf : DifferentiableAt ℝ f (c * Z)
  · have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c Z := by
      simpa using (hasDerivAt_id Z).const_mul c
    have hcomp : HasDerivAt (fun t ↦ f (c * t)) (deriv f (c * Z) * c) Z :=
      (hf.hasDerivAt).comp Z hlin
    rw [hcomp.deriv, mul_comm]
  · have hnd : ¬ DifferentiableAt ℝ (fun t ↦ f (c * t)) Z := by
      intro hd
      have hlin : DifferentiableAt ℝ (fun z : ℝ ↦ c⁻¹ * z) (c * Z) :=
        (differentiableAt_id).const_mul c⁻¹
      have hd' : DifferentiableAt ℝ (fun t ↦ f (c * t)) (c⁻¹ * (c * Z)) := by
        rwa [inv_mul_cancel_left₀ hc]
      have hcomp : DifferentiableAt ℝ (fun z : ℝ ↦ f (c * (c⁻¹ * z))) (c * Z) :=
        hd'.comp (c * Z) hlin
      have hfun : (fun z : ℝ ↦ f (c * (c⁻¹ * z))) = f := by
        funext z
        rw [mul_inv_cancel_left₀ hc]
      rw [hfun] at hcomp
      exact hf hcomp
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hnd,
      mul_zero]

/-- Spatial rescaling `Z = z / D_ρ` puts the two-component travelling-wave ODE system into
diffusive-scale coordinates `(ρ_Z, S_Z)` for any `0 < D_ρ`. -/
theorem travellingWave_rescaled_iff {chiRho dRho : ℝ} (hdRho : 0 < dRho) (ρ S : ℝ → ℝ) :
    (∀ z : ℝ, dRho * deriv ρ z = ρ z * (S z - 1) ∧
        chiRho * deriv S z = (1 + chiRho) * ρ z - S z * (S z + chiRho)) ↔
      ∀ Z : ℝ, deriv (fun t ↦ ρ (dRho * t)) Z = ρ (dRho * Z) * (S (dRho * Z) - 1) ∧
        (chiRho / dRho) * deriv (fun t ↦ S (dRho * t)) Z =
          ρ (dRho * Z) * (chiRho + 1) - S (dRho * Z) * (S (dRho * Z) + chiRho) := by
  have hd0 : dRho ≠ 0 := hdRho.ne'
  constructor
  · intro h z
    rcases h (dRho * z) with ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [deriv_comp_mul_left ρ hd0 z, h1]
    · rw [deriv_comp_mul_left S hd0 z]
      calc
        chiRho / dRho * (dRho * deriv S (dRho * z))
            = chiRho * deriv S (dRho * z) := by field_simp [hd0]
        _ = (1 + chiRho) * ρ (dRho * z) - S (dRho * z) * (S (dRho * z) + chiRho) := h2
        _ = ρ (dRho * z) * (chiRho + 1) - S (dRho * z) * (S (dRho * z) + chiRho) := by ring
  · intro h z
    rcases h (z / dRho) with ⟨h1, h2⟩
    have hz : dRho * (z / dRho) = z := mul_div_cancel₀ z hd0
    rw [deriv_comp_mul_left ρ hd0 (z / dRho), hz] at h1
    rw [deriv_comp_mul_left S hd0 (z / dRho), hz] at h2
    refine ⟨h1, ?_⟩
    calc
      chiRho * deriv S z = chiRho / dRho * (dRho * deriv S z) := by field_simp [hd0]
      _ = ρ z * (chiRho + 1) - S z * (S z + chiRho) := h2
      _ = (1 + chiRho) * ρ z - S z * (S z + chiRho) := by ring

/-! ### Leading-order diffusive reduction and implicit solution -/

/-- Equivalence between the leading-order consumer ODE `ρ₀' = ρ₀ (S₀ - 1)` under the
algebraic relation `ρ₀ = S₀ (χ_ρ + S₀) / (1 + χ_ρ)` and `DiffusiveLeadingODE`. -/
theorem diffusiveLeadingODE_iff_rho_eq {chiRho : ℝ} (hchi : 0 < chiRho) {S₀ : ℝ → ℝ}
    (hS : Differentiable ℝ S₀) (hS_mem : ∀ Z : ℝ, S₀ Z ∈ Ioo 0 1) :
    (∀ Z : ℝ,
        deriv (fun t ↦ S₀ t * (chiRho + S₀ t) / (1 + chiRho)) Z =
          (S₀ Z * (chiRho + S₀ Z) / (1 + chiRho)) * (S₀ Z - 1)) ↔
      DiffusiveLeadingODE chiRho S₀ := by
  rw [diffusiveLeadingODE_iff]
  refine forall_congr' fun Z ↦ ?_
  have hSd : HasDerivAt S₀ (deriv S₀ Z) Z := (hS Z).hasDerivAt
  have hρ : HasDerivAt (fun t ↦ S₀ t * (chiRho + S₀ t) / (1 + chiRho))
      ((deriv S₀ Z * (chiRho + S₀ Z) + S₀ Z * deriv S₀ Z) / (1 + chiRho)) Z :=
    (hSd.mul (hSd.const_add chiRho)).div_const (1 + chiRho)
  rw [hρ.deriv]
  have h1c : 0 < 1 + chiRho := by linarith
  have h2s : 0 < chiRho + 2 * S₀ Z := by linarith [(hS_mem Z).1]
  have h1c_ne : 1 + chiRho ≠ 0 := h1c.ne'
  have h2s_ne : chiRho + 2 * S₀ Z ≠ 0 := h2s.ne'
  constructor
  · intro h
    have h' : deriv S₀ Z * (chiRho + 2 * S₀ Z) =
        S₀ Z * (chiRho + S₀ Z) * (S₀ Z - 1) := by
      calc
        deriv S₀ Z * (chiRho + 2 * S₀ Z)
            = (deriv S₀ Z * (chiRho + S₀ Z) + S₀ Z * deriv S₀ Z) /
                (1 + chiRho) * (1 + chiRho) := by
              rw [div_mul_cancel₀ _ h1c_ne]
              ring
        _ = S₀ Z * (chiRho + S₀ Z) / (1 + chiRho) * (S₀ Z - 1) * (1 + chiRho) := by rw [h]
        _ = S₀ Z * (chiRho + S₀ Z) / (1 + chiRho) * (1 + chiRho) * (S₀ Z - 1) := by ring
        _ = S₀ Z * (chiRho + S₀ Z) * (S₀ Z - 1) := by rw [div_mul_cancel₀ _ h1c_ne]
    exact (eq_div_iff h2s_ne).2 h'
  · intro h
    have h' : deriv S₀ Z * (chiRho + 2 * S₀ Z) =
        S₀ Z * (chiRho + S₀ Z) * (S₀ Z - 1) := (eq_div_iff h2s_ne).1 h
    calc
      (deriv S₀ Z * (chiRho + S₀ Z) + S₀ Z * deriv S₀ Z) / (1 + chiRho)
          = (deriv S₀ Z * (chiRho + 2 * S₀ Z)) / (1 + chiRho) := by ring
      _ = (S₀ Z * (chiRho + S₀ Z) * (S₀ Z - 1)) / (1 + chiRho) := by rw [h']
      _ = S₀ Z * (chiRho + S₀ Z) / (1 + chiRho) * (S₀ Z - 1) := by ring

/-- Left-hand side `(1 - s)^(χ_ρ + 2) / (s^(χ_ρ + 1) * (χ_ρ + s))` of the implicit
leading-order diffusive-front equation. -/
def diffusiveImplicitLHS (chiRho s : ℝ) : ℝ :=
  (1 - s) ^ (chiRho + 2) / (s ^ (chiRho + 1) * (chiRho + s))

@[simp]
theorem diffusiveImplicitLHS_apply (chiRho s : ℝ) :
    diffusiveImplicitLHS chiRho s =
      (1 - s) ^ (chiRho + 2) / (s ^ (chiRho + 1) * (chiRho + s)) := by rfl

theorem diffusiveImplicitLHS_def :
    diffusiveImplicitLHS = fun chiRho s ↦
      (1 - s) ^ (chiRho + 2) / (s ^ (chiRho + 1) * (chiRho + s)) := by rfl

/-- Positivity of `diffusiveImplicitLHS` for `0 < χ_ρ` and `s ∈ (0, 1)`. -/
theorem diffusiveImplicitLHS_pos {chiRho s : ℝ} (hchi : 0 < chiRho) (hs : s ∈ Ioo 0 1) :
    0 < diffusiveImplicitLHS chiRho s := by
  rw [diffusiveImplicitLHS_apply]
  have h1s : 0 < 1 - s := sub_pos.2 hs.2
  have hcs : 0 < chiRho + s := add_pos hchi hs.1
  exact div_pos (Real.rpow_pos_of_pos h1s _)
    (mul_pos (Real.rpow_pos_of_pos hs.1 _) hcs)

private def logImplicitLHS (chiRho s : ℝ) : ℝ :=
  (chiRho + 2) * Real.log (1 - s) - (chiRho + 1) * Real.log s - Real.log (chiRho + s)

private lemma exp_logImplicitLHS {chiRho s : ℝ} (hchi : 0 < chiRho) (hs : s ∈ Ioo 0 1) :
    Real.exp (logImplicitLHS chiRho s) = diffusiveImplicitLHS chiRho s := by
  have h1s : 0 < 1 - s := sub_pos.2 hs.2
  have hcs : 0 < chiRho + s := add_pos hchi hs.1
  rw [logImplicitLHS, diffusiveImplicitLHS_apply, Real.exp_sub, Real.exp_sub,
    mul_comm (chiRho + 2), mul_comm (chiRho + 1),
    ← Real.rpow_def_of_pos h1s, ← Real.rpow_def_of_pos hs.1, Real.exp_log hcs, div_div]

private lemma log_diffusiveImplicitLHS {chiRho s : ℝ} (hchi : 0 < chiRho)
    (hs : s ∈ Ioo 0 1) :
    Real.log (diffusiveImplicitLHS chiRho s) = logImplicitLHS chiRho s := by
  rw [← exp_logImplicitLHS hchi hs, Real.log_exp]

private lemma hasDerivAt_logImplicitLHS {chiRho s : ℝ} (hchi : 0 < chiRho)
    (hs : s ∈ Ioo 0 1) :
    HasDerivAt (logImplicitLHS chiRho)
      ((chiRho + 1) * (chiRho + 2 * s) / (s * (chiRho + s) * (s - 1))) s := by
  have h1s : 1 - s ≠ 0 := (sub_pos.2 hs.2).ne'
  have hs0 : s ≠ 0 := hs.1.ne'
  have hcs : chiRho + s ≠ 0 := (add_pos hchi hs.1).ne'
  have hd1 : HasDerivAt (fun t ↦ Real.log (1 - t)) ((-1) / (1 - s)) s := by
    have := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).log h1s
    simpa using this
  have hd2 : HasDerivAt (fun t ↦ Real.log t) (s⁻¹) s := by
    simpa using (hasDerivAt_id s).log hs0
  have hd3 : HasDerivAt (fun t ↦ Real.log (chiRho + t)) (1 / (chiRho + s)) s := by
    have := ((hasDerivAt_const s chiRho).add (hasDerivAt_id s)).log hcs
    simpa using this
  have hsum : HasDerivAt (logImplicitLHS chiRho)
      ((chiRho + 2) * (-1 / (1 - s)) - (chiRho + 1) * s⁻¹ - 1 / (chiRho + s)) s :=
    ((hd1.const_mul (chiRho + 2)).sub (hd2.const_mul (chiRho + 1))).sub hd3
  have halg : (chiRho + 2) * (-1 / (1 - s)) - (chiRho + 1) * s⁻¹ - 1 / (chiRho + s) =
      (chiRho + 1) * (chiRho + 2 * s) / (s * (chiRho + s) * (s - 1)) := by
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 hs.2.ne
    field_simp [h1s, hs0, hcs, hs1]
    ring
  rwa [halg] at hsum

private lemma deriv_logImplicitLHS_neg {chiRho s : ℝ} (hchi : 0 < chiRho)
    (hs : s ∈ Ioo 0 1) :
    (chiRho + 1) * (chiRho + 2 * s) / (s * (chiRho + s) * (s - 1)) < 0 := by
  have hnum : 0 < (chiRho + 1) * (chiRho + 2 * s) :=
    mul_pos (by linarith) (by linarith [hs.1])
  have hden : s * (chiRho + s) * (s - 1) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hs.1 (add_pos hchi hs.1)) (sub_neg.2 hs.2)
  exact div_neg_of_pos_of_neg hnum hden

private lemma continuousOn_logImplicitLHS {chiRho : ℝ} (hchi : 0 < chiRho) :
    ContinuousOn (logImplicitLHS chiRho) (Ioo 0 1) := by
  intro s hs
  exact (hasDerivAt_logImplicitLHS hchi hs).continuousAt.continuousWithinAt

private lemma strictAntiOn_logImplicitLHS {chiRho : ℝ} (hchi : 0 < chiRho) :
    StrictAntiOn (logImplicitLHS chiRho) (Ioo 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) (continuousOn_logImplicitLHS hchi) ?_
  intro s hs
  rw [interior_Ioo] at hs
  rw [(hasDerivAt_logImplicitLHS hchi hs).deriv]
  exact deriv_logImplicitLHS_neg hchi hs

/-- Strict anti-monotonicity of `diffusiveImplicitLHS χ_ρ` on `(0, 1)` for `0 < χ_ρ`. -/
theorem diffusiveImplicitLHS_strictAntiOn {chiRho : ℝ} (hchi : 0 < chiRho) :
    StrictAntiOn (diffusiveImplicitLHS chiRho) (Ioo 0 1) := by
  intro a ha b hb hab
  rw [← exp_logImplicitLHS hchi ha, ← exp_logImplicitLHS hchi hb, Real.exp_lt_exp]
  exact strictAntiOn_logImplicitLHS hchi ha hb hab

/-- Equivalence between `DiffusiveLeadingODE` and the separated-variables implicit identity
`diffusiveImplicitLHS χ_ρ (S₀ Z) = K_s * exp ((χ_ρ + 1) * Z)` with `0 < K_s`. -/
theorem diffusiveLeadingODE_iff_implicit {chiRho : ℝ} (hchi : 0 < chiRho) {S₀ : ℝ → ℝ}
    (hS : Differentiable ℝ S₀) (hS_mem : ∀ Z : ℝ, S₀ Z ∈ Ioo 0 1) :
    DiffusiveLeadingODE chiRho S₀ ↔
      ∃ K_s > 0, ∀ Z : ℝ,
        diffusiveImplicitLHS chiRho (S₀ Z) = K_s * Real.exp ((chiRho + 1) * Z) := by
  let g : ℝ → ℝ := fun Z ↦ logImplicitLHS chiRho (S₀ Z) - (chiRho + 1) * Z
  have hg_deriv : ∀ Z : ℝ, HasDerivAt g
      (((chiRho + 1) * (chiRho + 2 * S₀ Z) /
          (S₀ Z * (chiRho + S₀ Z) * (S₀ Z - 1))) * deriv S₀ Z - (chiRho + 1)) Z := by
    intro Z
    have hdΦ := (hasDerivAt_logImplicitLHS hchi (hS_mem Z)).comp Z (hS Z).hasDerivAt
    have hdlin : HasDerivAt (fun t : ℝ ↦ (chiRho + 1) * t) (chiRho + 1) Z := by
      simpa using (hasDerivAt_id Z).const_mul (chiRho + 1)
    exact hdΦ.sub hdlin
  have hg_diff : Differentiable ℝ g := fun Z ↦ (hg_deriv Z).differentiableAt
  rw [diffusiveLeadingODE_iff]
  constructor
  · intro hODE
    have hg_zero : ∀ Z : ℝ, deriv g Z = 0 := by
      intro Z
      rw [(hg_deriv Z).deriv, hODE Z]
      have hs0 : S₀ Z ≠ 0 := (hS_mem Z).1.ne'
      have hcs : chiRho + S₀ Z ≠ 0 := (add_pos hchi (hS_mem Z).1).ne'
      have hs1 : S₀ Z - 1 ≠ 0 := sub_ne_zero.2 (hS_mem Z).2.ne
      have h2s : chiRho + 2 * S₀ Z ≠ 0 := by linarith [(hS_mem Z).1]
      field_simp [hs0, hcs, hs1, h2s]
      ring
    refine ⟨Real.exp (logImplicitLHS chiRho (S₀ 0)), Real.exp_pos _, fun Z ↦ ?_⟩
    have hconst : g Z = g 0 := is_const_of_deriv_eq_zero hg_diff hg_zero Z 0
    have hlog : logImplicitLHS chiRho (S₀ Z) =
        logImplicitLHS chiRho (S₀ 0) + (chiRho + 1) * Z := by
      dsimp only [g] at hconst
      linarith
    rw [← exp_logImplicitLHS hchi (hS_mem Z), hlog, Real.exp_add]
  · rintro ⟨K_s, hK, himp⟩ Z
    have hg_const : g = fun _ ↦ Real.log K_s := by
      funext t
      have hlog := congrArg Real.log (himp t)
      rw [log_diffusiveImplicitLHS hchi (hS_mem t),
        Real.log_mul hK.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
      dsimp only [g]
      linarith
    have h0 : deriv g Z = 0 := by rw [hg_const]; simp
    rw [(hg_deriv Z).deriv] at h0
    have hcp : chiRho + 1 ≠ 0 := by linarith
    have hs0 : S₀ Z ≠ 0 := (hS_mem Z).1.ne'
    have hcs : chiRho + S₀ Z ≠ 0 := (add_pos hchi (hS_mem Z).1).ne'
    have hs1 : S₀ Z - 1 ≠ 0 := sub_ne_zero.2 (hS_mem Z).2.ne
    have h2s : chiRho + 2 * S₀ Z ≠ 0 := by linarith [(hS_mem Z).1]
    have hd0 : S₀ Z * (chiRho + S₀ Z) * (S₀ Z - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hs0 hcs) hs1
    have h1 : (chiRho + 1) * (chiRho + 2 * S₀ Z) /
        (S₀ Z * (chiRho + S₀ Z) * (S₀ Z - 1)) * deriv S₀ Z = chiRho + 1 :=
      sub_eq_zero.1 h0
    have h2 : (chiRho + 1) * ((chiRho + 2 * S₀ Z) * deriv S₀ Z) =
        (chiRho + 1) * (S₀ Z * (chiRho + S₀ Z) * (S₀ Z - 1)) := by
      calc
        (chiRho + 1) * ((chiRho + 2 * S₀ Z) * deriv S₀ Z)
            = ((chiRho + 1) * (chiRho + 2 * S₀ Z) /
                (S₀ Z * (chiRho + S₀ Z) * (S₀ Z - 1)) * deriv S₀ Z) *
                (S₀ Z * (chiRho + S₀ Z) * (S₀ Z - 1)) := by
              rw [mul_right_comm, div_mul_cancel₀ _ hd0]
              ring
        _ = (chiRho + 1) * (S₀ Z * (chiRho + S₀ Z) * (S₀ Z - 1)) := by rw [h1]
    have h3 : (chiRho + 2 * S₀ Z) * deriv S₀ Z = S₀ Z * (chiRho + S₀ Z) * (S₀ Z - 1) :=
      mul_left_cancel₀ hcp h2
    rw [eq_div_iff h2s, mul_comm]
    exact h3

/-! ### Global existence, uniqueness, monotonicity, and far-field limits -/

private lemma tendsto_logImplicitLHS_zero {chiRho : ℝ} (hchi : 0 < chiRho) :
    Tendsto (logImplicitLHS chiRho) (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun s : ℝ ↦ (chiRho + 2) * Real.log (1 - s)) (𝓝[>] 0)
      (𝓝 ((chiRho + 2) * Real.log (1 - 0))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact tendsto_const_nhds.mul ((Real.continuousAt_log (by norm_num)).comp
      (continuous_const.sub continuous_id).continuousAt)
  have h3 : Tendsto (fun s : ℝ ↦ Real.log (chiRho + s)) (𝓝[>] 0)
      (𝓝 (Real.log (chiRho + 0))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact (Real.continuousAt_log (by linarith)).comp
      (continuous_const.add continuous_id).continuousAt
  have hneg : Tendsto (fun s : ℝ ↦ -Real.log s) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have h2 : Tendsto (fun s : ℝ ↦ -((chiRho + 1) * Real.log s)) (𝓝[>] 0) atTop := by
    simpa only [mul_neg] using hneg.const_mul_atTop (by linarith : 0 < chiRho + 1)
  exact ((h1.add_atTop h2).atTop_add h3.neg).congr fun s ↦ by
    simp only [logImplicitLHS, sub_eq_add_neg]

private lemma tendsto_logImplicitLHS_one {chiRho : ℝ} (hchi : 0 < chiRho) :
    Tendsto (logImplicitLHS chiRho) (𝓝[<] 1) atBot := by
  have hsub : Tendsto (fun s : ℝ ↦ 1 - s) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have ht : Tendsto (fun s : ℝ ↦ 1 - s) (𝓝 1) (𝓝 (1 - 1)) :=
        (continuous_const.sub continuous_id).continuousAt.tendsto
      simpa using ht.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_pos.2 hs
  have h1 : Tendsto (fun s : ℝ ↦ (chiRho + 2) * Real.log (1 - s)) (𝓝[<] 1) atBot :=
    (Real.tendsto_log_nhdsGT_zero.comp hsub).const_mul_atBot (by linarith : 0 < chiRho + 2)
  have h2 : Tendsto (fun s : ℝ ↦ (chiRho + 1) * Real.log s) (𝓝[<] 1)
      (𝓝 ((chiRho + 1) * Real.log 1)) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact tendsto_const_nhds.mul (Real.continuousAt_log one_ne_zero).tendsto
  have h3 : Tendsto (fun s : ℝ ↦ Real.log (chiRho + s)) (𝓝[<] 1)
      (𝓝 (Real.log (chiRho + 1))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact (Real.continuousAt_log (by linarith)).comp
      (continuous_const.add continuous_id).continuousAt
  exact ((h1.atBot_add h2.neg).atBot_add h3.neg).congr fun s ↦ by
    simp only [logImplicitLHS, sub_eq_add_neg]

private lemma exists_logImplicitLHS_eq {chiRho : ℝ} (hchi : 0 < chiRho) (y : ℝ) :
    ∃ s ∈ Ioo 0 1, logImplicitLHS chiRho s = y := by
  have hlt_a : ∀ᶠ s in 𝓝[>] 0, y < logImplicitLHS chiRho s ∧ s ∈ Ioo (0 : ℝ) (1 / 2) := by
    refine ((tendsto_logImplicitLHS_zero hchi).eventually (eventually_gt_atTop y)).and ?_
    have hlt : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < 1 / 2 :=
      nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num))
    filter_upwards [self_mem_nhdsWithin, hlt] with s hs0 hs1
    exact ⟨hs0, hs1⟩
  rcases hlt_a.exists with ⟨a, ha_gt, ha_mem⟩
  have hlt_b : ∀ᶠ s in 𝓝[<] 1, logImplicitLHS chiRho s < y ∧ s ∈ Ioo (1 / 2 : ℝ) 1 := by
    refine ((tendsto_logImplicitLHS_one hchi).eventually (eventually_lt_atBot y)).and ?_
    have hgt : ∀ᶠ s in 𝓝[<] (1 : ℝ), 1 / 2 < s :=
      nhdsWithin_le_nhds (eventually_gt_nhds (by norm_num))
    filter_upwards [self_mem_nhdsWithin, hgt] with s hs1 hs0
    exact ⟨hs0, hs1⟩
  rcases hlt_b.exists with ⟨b, hb_lt, hb_mem⟩
  have hab : a ≤ b := (ha_mem.2.trans hb_mem.1).le
  have hsub : Icc a b ⊆ Ioo 0 1 := fun s hs ↦
    ⟨ha_mem.1.trans_le hs.1, hs.2.trans_lt hb_mem.2⟩
  have hy_mem : y ∈ Icc (logImplicitLHS chiRho b) (logImplicitLHS chiRho a) :=
    ⟨hb_lt.le, ha_gt.le⟩
  have hivt := intermediate_value_Icc' hab
    ((continuousOn_logImplicitLHS hchi).mono hsub) hy_mem
  rcases hivt with ⟨s, hs_mem, hs_eq⟩
  exact ⟨s, hsub hs_mem, hs_eq⟩

/-- Uniqueness of solutions taking values in `(0, 1)` to the implicit diffusive-front
equation. -/
theorem diffusiveLeading_unique {chiRho K_s : ℝ} (hchi : 0 < chiRho)
    {S₀ S₁ : ℝ → ℝ} (h₀ : ∀ Z : ℝ, S₀ Z ∈ Ioo 0 1) (h₁ : ∀ Z : ℝ, S₁ Z ∈ Ioo 0 1)
    (heq₀ : ∀ Z : ℝ, diffusiveImplicitLHS chiRho (S₀ Z) = K_s * Real.exp ((chiRho + 1) * Z))
    (heq₁ : ∀ Z : ℝ, diffusiveImplicitLHS chiRho (S₁ Z) = K_s * Real.exp ((chiRho + 1) * Z)) :
    S₀ = S₁ := by
  funext Z
  exact (diffusiveImplicitLHS_strictAntiOn hchi).injOn (h₀ Z) (h₁ Z)
    ((heq₀ Z).trans (heq₁ Z).symm)

/-- Global existence and uniqueness of a differentiable solution `S₀ : ℝ → (0, 1)` to the
leading-order diffusive-front implicit equation for every `0 < χ_ρ` and `0 < K_s`, together
with its ODE, strict anti-monotonicity, and far-field limits `1` at `-∞` and `0` at `+∞`. -/
theorem existsUnique_diffusiveLeading_solution {chiRho K_s : ℝ}
    (hchi : 0 < chiRho) (hK : 0 < K_s) :
    ∃! S₀ : ℝ → ℝ,
      Differentiable ℝ S₀ ∧
      (∀ Z : ℝ, S₀ Z ∈ Ioo 0 1) ∧
      (∀ Z : ℝ, diffusiveImplicitLHS chiRho (S₀ Z) = K_s * Real.exp ((chiRho + 1) * Z)) ∧
      DiffusiveLeadingODE chiRho S₀ ∧
      StrictAnti S₀ ∧
      Tendsto S₀ atBot (𝓝 1) ∧
      Tendsto S₀ atTop (𝓝 0) := by
  let S₀ : ℝ → ℝ :=
    fun Z ↦ (exists_logImplicitLHS_eq hchi (Real.log K_s + (chiRho + 1) * Z)).choose
  have hS_mem : ∀ Z : ℝ, S₀ Z ∈ Ioo 0 1 := fun Z ↦
    (exists_logImplicitLHS_eq hchi (Real.log K_s + (chiRho + 1) * Z)).choose_spec.1
  have hS_log : ∀ Z : ℝ, logImplicitLHS chiRho (S₀ Z) = Real.log K_s + (chiRho + 1) * Z :=
    fun Z ↦
      (exists_logImplicitLHS_eq hchi (Real.log K_s + (chiRho + 1) * Z)).choose_spec.2
  have hS_eq : ∀ Z : ℝ,
      diffusiveImplicitLHS chiRho (S₀ Z) = K_s * Real.exp ((chiRho + 1) * Z) := by
    intro Z
    rw [← exp_logImplicitLHS hchi (hS_mem Z), hS_log Z, Real.exp_add, Real.exp_log hK]
  have hS_anti : StrictAnti S₀ := by
    intro Z₁ Z₂ hZ
    have hlt : logImplicitLHS chiRho (S₀ Z₁) < logImplicitLHS chiRho (S₀ Z₂) := by
      rw [hS_log Z₁, hS_log Z₂]
      nlinarith
    by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hltS
    · rw [heq] at hlt; exact lt_irrefl _ hlt
    · exact (strictAntiOn_logImplicitLHS hchi (hS_mem Z₁) (hS_mem Z₂) hltS).not_gt hlt
  have hS_top : Tendsto S₀ atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδ_lt1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hδ_mem : δ ∈ Ioo 0 1 := ⟨hδ_pos, hδ_lt1⟩
    let Z₀ : ℝ := (logImplicitLHS chiRho δ - Real.log K_s) / (chiRho + 1) + 1
    refine ⟨Z₀, fun Z hZ ↦ ?_⟩
    have hcp : 0 < chiRho + 1 := by linarith
    have hlog_lt : logImplicitLHS chiRho δ < logImplicitLHS chiRho (S₀ Z) := by
      rw [hS_log Z]
      have hZ1 : (logImplicitLHS chiRho δ - Real.log K_s) / (chiRho + 1) < Z := by
        dsimp only [Z₀] at hZ; linarith
      have := (div_lt_iff₀ hcp).1 hZ1
      linarith
    have hS_lt_δ : S₀ Z < δ := by
      by_contra! hle
      rcases eq_or_lt_of_le hle with heq | hltδ
      · rw [heq] at hlog_lt; exact lt_irrefl _ hlog_lt
      · exact (strictAntiOn_logImplicitLHS hchi hδ_mem (hS_mem Z) hltδ).not_gt hlog_lt
    rw [Real.dist_eq, sub_zero, abs_of_pos (hS_mem Z).1]
    exact hS_lt_δ.trans_le ((min_le_left _ _).trans (by linarith))
  have hS_bot : Tendsto S₀ atBot (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [eventually_atBot]
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδ_lt1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have h1δ_mem : 1 - δ ∈ Ioo 0 1 := ⟨by linarith, by linarith⟩
    let Z₀ : ℝ := (logImplicitLHS chiRho (1 - δ) - Real.log K_s) / (chiRho + 1) - 1
    refine ⟨Z₀, fun Z hZ ↦ ?_⟩
    have hcp : 0 < chiRho + 1 := by linarith
    have hlog_lt : logImplicitLHS chiRho (S₀ Z) < logImplicitLHS chiRho (1 - δ) := by
      rw [hS_log Z]
      have hZ1 : Z < (logImplicitLHS chiRho (1 - δ) - Real.log K_s) / (chiRho + 1) := by
        dsimp only [Z₀] at hZ; linarith
      have := (lt_div_iff₀ hcp).1 hZ1
      linarith
    have hδ_lt_S : 1 - δ < S₀ Z := by
      by_contra! hle
      rcases eq_or_lt_of_le hle with heq | hltS
      · rw [heq] at hlog_lt; exact lt_irrefl _ hlog_lt
      · exact (strictAntiOn_logImplicitLHS hchi (hS_mem Z) h1δ_mem hltS).not_gt hlog_lt
    rw [Real.dist_eq, abs_sub_lt_iff]
    refine ⟨by linarith [(hS_mem Z).2], ?_⟩
    have hδ_le : δ ≤ ε / 2 := min_le_left _ _
    linarith
  have hS_cont : Continuous S₀ := by
    rw [continuous_iff_continuousAt]
    intro Z
    rw [Metric.continuousAt_iff]
    intro ε hε
    let s := S₀ Z
    have hs : s ∈ Ioo 0 1 := hS_mem Z
    let δ : ℝ := min (ε / 2) (min (s / 2) ((1 - s) / 2))
    have hδ_pos : 0 < δ :=
      lt_min (half_pos hε) (lt_min (half_pos hs.1) (half_pos (sub_pos.2 hs.2)))
    have hsm_mem : s - δ ∈ Ioo 0 1 := by
      have h1 : δ ≤ s / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : δ ≤ (1 - s) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsp_mem : s + δ ∈ Ioo 0 1 := by
      have h1 : δ ≤ s / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : δ ≤ (1 - s) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hΦ_lo : logImplicitLHS chiRho (s + δ) < logImplicitLHS chiRho s :=
      strictAntiOn_logImplicitLHS hchi hs hsp_mem (by linarith)
    have hΦ_hi : logImplicitLHS chiRho s < logImplicitLHS chiRho (s - δ) :=
      strictAntiOn_logImplicitLHS hchi hsm_mem hs (by linarith)
    let η : ℝ := min (logImplicitLHS chiRho s - logImplicitLHS chiRho (s + δ))
      (logImplicitLHS chiRho (s - δ) - logImplicitLHS chiRho s)
    have hη_pos : 0 < η := lt_min (sub_pos.2 hΦ_lo) (sub_pos.2 hΦ_hi)
    have hcp : 0 < chiRho + 1 := by linarith
    refine ⟨η / (chiRho + 1), div_pos hη_pos hcp, fun {w} hw ↦ ?_⟩
    have hdiff : |logImplicitLHS chiRho (S₀ w) - logImplicitLHS chiRho s| < η := by
      rw [hS_log w, hS_log Z]
      have hmul : (chiRho + 1) * |w - Z| < η := by
        rw [← lt_div_iff₀' hcp]
        simpa [Real.dist_eq] using hw
      have halg : Real.log K_s + (chiRho + 1) * w - (Real.log K_s + (chiRho + 1) * Z) =
          (chiRho + 1) * (w - Z) := by ring
      rw [halg, abs_mul, abs_of_pos hcp]
      exact hmul
    have hlo : logImplicitLHS chiRho (s + δ) < logImplicitLHS chiRho (S₀ w) := by
      have := min_le_left (logImplicitLHS chiRho s - logImplicitLHS chiRho (s + δ))
        (logImplicitLHS chiRho (s - δ) - logImplicitLHS chiRho s)
      linarith [(abs_lt.1 hdiff).1]
    have hhi : logImplicitLHS chiRho (S₀ w) < logImplicitLHS chiRho (s - δ) := by
      have := min_le_right (logImplicitLHS chiRho s - logImplicitLHS chiRho (s + δ))
        (logImplicitLHS chiRho (s - δ) - logImplicitLHS chiRho s)
      linarith [(abs_lt.1 hdiff).2]
    have hS_lo : s - δ < S₀ w := by
      by_contra! hle
      rcases eq_or_lt_of_le hle with heq | hltS
      · rw [heq] at hhi; exact lt_irrefl _ hhi
      · exact (strictAntiOn_logImplicitLHS hchi (hS_mem w) hsm_mem hltS).not_gt hhi
    have hS_hi : S₀ w < s + δ := by
      by_contra! hle
      rcases eq_or_lt_of_le hle with heq | hltS
      · rw [heq] at hlo; exact lt_irrefl _ hlo
      · exact (strictAntiOn_logImplicitLHS hchi hsp_mem (hS_mem w) hltS).not_gt hlo
    rw [Real.dist_eq]
    have hδ_lt : |S₀ w - S₀ Z| < δ := abs_lt.2 ⟨by linarith, by linarith⟩
    have hδε : δ ≤ ε / 2 := min_le_left _ _
    linarith
  have hS_hasDeriv : ∀ Z : ℝ, HasDerivAt S₀
      (S₀ Z * (chiRho + S₀ Z) * (S₀ Z - 1) / (chiRho + 2 * S₀ Z)) Z := by
    intro Z
    let g₁ : ℝ → ℝ := fun y ↦ S₀ ((y - Real.log K_s) / (chiRho + 1))
    let a₁ : ℝ := Real.log K_s + (chiRho + 1) * Z
    have hcp : chiRho + 1 ≠ 0 := by linarith
    have hga : g₁ a₁ = S₀ Z := by
      dsimp only [g₁, a₁]
      congr 1
      field_simp [hcp]
      ring
    have hg₁_cont : ContinuousAt g₁ a₁ :=
      (hS_cont.continuousAt.comp
        (((continuous_id.sub continuous_const).div_const (chiRho + 1)).continuousAt))
    let f' : ℝ := (chiRho + 1) * (chiRho + 2 * S₀ Z) / (S₀ Z * (chiRho + S₀ Z) * (S₀ Z - 1))
    have hf' : HasDerivAt (logImplicitLHS chiRho) f' (g₁ a₁) := by
      rw [hga]
      exact hasDerivAt_logImplicitLHS hchi (hS_mem Z)
    have hf'_ne : f' ≠ 0 := (deriv_logImplicitLHS_neg hchi (hS_mem Z)).ne
    have hfg : ∀ᶠ y in 𝓝 a₁, logImplicitLHS chiRho (g₁ y) = y := by
      refine Filter.Eventually.of_forall fun y ↦ ?_
      dsimp only [g₁]
      rw [hS_log]
      field_simp [hcp]
      ring
    have hg₁_deriv : HasDerivAt g₁ f'⁻¹ a₁ :=
      HasDerivAt.of_local_left_inverse hg₁_cont hf' hf'_ne hfg
    have hlin : HasDerivAt (fun t : ℝ ↦ Real.log K_s + (chiRho + 1) * t) (chiRho + 1) Z := by
      simpa only [id_eq, mul_one] using
        ((hasDerivAt_id Z).const_mul (chiRho + 1)).const_add (Real.log K_s)
    have hcomp : HasDerivAt (fun t ↦ g₁ (Real.log K_s + (chiRho + 1) * t))
        (f'⁻¹ * (chiRho + 1)) Z := by
      simpa only [Function.comp_def] using hg₁_deriv.comp Z hlin
    have hfun : (fun t ↦ g₁ (Real.log K_s + (chiRho + 1) * t)) = S₀ := by
      funext t
      dsimp only [g₁]
      congr 1
      field_simp [hcp]
      ring
    have hval : f'⁻¹ * (chiRho + 1) =
        S₀ Z * (chiRho + S₀ Z) * (S₀ Z - 1) / (chiRho + 2 * S₀ Z) := by
      dsimp only [f']
      have hs0 : S₀ Z ≠ 0 := (hS_mem Z).1.ne'
      have hcs : chiRho + S₀ Z ≠ 0 := (add_pos hchi (hS_mem Z).1).ne'
      have hs1 : S₀ Z - 1 ≠ 0 := sub_ne_zero.2 (hS_mem Z).2.ne
      have h2s : chiRho + 2 * S₀ Z ≠ 0 := by linarith [(hS_mem Z).1]
      field_simp [hcp, hs0, hcs, hs1, h2s]
    rw [hfun, hval] at hcomp
    exact hcomp
  have hS_diff : Differentiable ℝ S₀ := fun Z ↦ (hS_hasDeriv Z).differentiableAt
  have hS_ODE : DiffusiveLeadingODE chiRho S₀ := by
    rw [diffusiveLeadingODE_iff]
    intro Z
    exact (hS_hasDeriv Z).deriv
  refine ⟨S₀, ⟨hS_diff, hS_mem, hS_eq, hS_ODE, hS_anti, hS_bot, hS_top⟩, ?_⟩
  rintro S₁ ⟨_, h₁_mem, h₁_eq, _, _, _, _⟩
  exact diffusiveLeading_unique hchi h₁_mem hS_mem h₁_eq hS_eq

/-- Under `ρ₀ = S₀ (χ_ρ + S₀) / (1 + χ_ρ)`, any strictly decreasing front `S₀ : ℝ → [0, ∞)`
with limits `1` at `-∞` and `0` at `+∞` induces a strictly decreasing consumer density `ρ₀`
with limits `1` at `-∞` and `0` at `+∞`. -/
theorem diffusiveLeading_rho_limits {chiRho : ℝ} (hchi : 0 < chiRho) {S₀ : ℝ → ℝ}
    (hS_nonneg : ∀ Z : ℝ, 0 ≤ S₀ Z) (hanti : StrictAnti S₀)
    (hbot : Tendsto S₀ atBot (𝓝 1)) (htop : Tendsto S₀ atTop (𝓝 0)) :
    let ρ₀ : ℝ → ℝ := fun Z ↦ S₀ Z * (chiRho + S₀ Z) / (1 + chiRho)
    StrictAnti ρ₀ ∧ Tendsto ρ₀ atBot (𝓝 1) ∧ Tendsto ρ₀ atTop (𝓝 0) := by
  have h1c : 0 < 1 + chiRho := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro Z₁ Z₂ hZ
    have hlt : S₀ Z₂ < S₀ Z₁ := hanti hZ
    have hmul : S₀ Z₂ * (chiRho + S₀ Z₂) < S₀ Z₁ * (chiRho + S₀ Z₁) := by
      have h1 : 0 ≤ S₀ Z₂ := hS_nonneg Z₂
      have h2 : 0 < chiRho + S₀ Z₁ := by linarith [hS_nonneg Z₁]
      nlinarith
    exact div_lt_div_of_pos_right hmul h1c
  · have hlim : Tendsto (fun Z ↦ S₀ Z * (chiRho + S₀ Z) / (1 + chiRho)) atBot
        (𝓝 (1 * (chiRho + 1) / (1 + chiRho))) :=
      (hbot.mul (tendsto_const_nhds.add hbot)).div_const (1 + chiRho)
    have h1 : 1 * (chiRho + 1) / (1 + chiRho) = 1 := by
      field_simp [h1c.ne']
      ring
    rwa [h1] at hlim
  · have hlim : Tendsto (fun Z ↦ S₀ Z * (chiRho + S₀ Z) / (1 + chiRho)) atTop
        (𝓝 (0 * (chiRho + 0) / (1 + chiRho))) :=
      (htop.mul (tendsto_const_nhds.add htop)).div_const (1 + chiRho)
    simpa using hlim

/-! ### Shared squeeze lemma for Sublimits A and B -/

private lemma squeeze_implicit_tendsto {l : Filter ℝ}
    (hl_pos : ∀ᶠ chiRho in l, 0 < chiRho)
    {Φ_lim : ℝ → ℝ} (hΦ_anti : StrictAntiOn Φ_lim (Ioo 0 1))
    {transform : ℝ → ℝ → ℝ}
    (htrans_lt : ∀ chiRho > 0, ∀ {a b : ℝ}, 0 < a → 0 < b →
      transform chiRho a < transform chiRho b → a < b)
    (hlim : ∀ u ∈ Ioo 0 1, Tendsto
      (fun chiRho ↦ transform chiRho (diffusiveImplicitLHS chiRho u)) l (𝓝 (Φ_lim u)))
    {s₀ L : ℝ} (hL : L ∈ Ioo 0 1) (Z : ℝ)
    (hRHS : Tendsto (fun chiRho ↦ transform chiRho
      (diffusiveImplicitLHS chiRho s₀ * Real.exp ((chiRho + 1) * Z))) l (𝓝 (Φ_lim L)))
    (S₀ : ℝ → ℝ → ℝ) (hS_mem : ∀ chiRho > 0, S₀ chiRho Z ∈ Ioo 0 1)
    (hS_eq : ∀ chiRho > 0,
      diffusiveImplicitLHS chiRho (S₀ chiRho Z) =
        diffusiveImplicitLHS chiRho s₀ * Real.exp ((chiRho + 1) * Z)) :
    Tendsto (fun chiRho ↦ S₀ chiRho Z) l (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let L₁ : ℝ := (max 0 (L - ε / 2) + L) / 2
  let L₂ : ℝ := (L + min 1 (L + ε / 2)) / 2
  have hmax_lt : max 0 (L - ε / 2) < L := max_lt hL.1 (by linarith)
  have hlt_min : L < min 1 (L + ε / 2) := lt_min hL.2 (by linarith)
  have hL₁_mem : L₁ ∈ Ioo 0 1 := by
    dsimp only [L₁]
    exact ⟨by linarith [le_max_left (0 : ℝ) (L - ε / 2), hL.1], by linarith [hmax_lt, hL.2]⟩
  have hL₂_mem : L₂ ∈ Ioo 0 1 := by
    dsimp only [L₂]
    exact ⟨by linarith [hlt_min, hL.1], by linarith [min_le_left (1 : ℝ) (L + ε / 2), hL.2]⟩
  have hL₁_lt : L₁ < L := by dsimp only [L₁]; linarith
  have hL₂_gt : L < L₂ := by dsimp only [L₂]; linarith
  have hL₁_eps : L - ε < L₁ := by
    dsimp only [L₁]
    linarith [le_max_right (0 : ℝ) (L - ε / 2)]
  have hL₂_eps : L₂ < L + ε := by
    dsimp only [L₂]
    linarith [min_le_right (1 : ℝ) (L + ε / 2)]
  have hΦ_lo : Φ_lim L₂ < Φ_lim L := hΦ_anti hL hL₂_mem hL₂_gt
  have hΦ_hi : Φ_lim L < Φ_lim L₁ := hΦ_anti hL₁_mem hL hL₁_lt
  have hev_lo : ∀ᶠ chiRho in l,
      transform chiRho (diffusiveImplicitLHS chiRho L₂) <
        transform chiRho (diffusiveImplicitLHS chiRho s₀ * Real.exp ((chiRho + 1) * Z)) := by
    let m : ℝ := (Φ_lim L₂ + Φ_lim L) / 2
    have hm1 : Φ_lim L₂ < m := by dsimp only [m]; linarith
    have hm2 : m < Φ_lim L := by dsimp only [m]; linarith
    have h1 := (hlim L₂ hL₂_mem).eventually (eventually_lt_nhds hm1)
    have h2 := hRHS.eventually (eventually_gt_nhds hm2)
    filter_upwards [h1, h2] with chiRho h1c h2c
    exact h1c.trans h2c
  have hev_hi : ∀ᶠ chiRho in l,
      transform chiRho (diffusiveImplicitLHS chiRho s₀ * Real.exp ((chiRho + 1) * Z)) <
        transform chiRho (diffusiveImplicitLHS chiRho L₁) := by
    let m : ℝ := (Φ_lim L + Φ_lim L₁) / 2
    have hm1 : Φ_lim L < m := by dsimp only [m]; linarith
    have hm2 : m < Φ_lim L₁ := by dsimp only [m]; linarith
    have h1 := hRHS.eventually (eventually_lt_nhds hm1)
    have h2 := (hlim L₁ hL₁_mem).eventually (eventually_gt_nhds hm2)
    filter_upwards [h1, h2] with chiRho h1c h2c
    exact h1c.trans h2c
  filter_upwards [hl_pos, hev_lo, hev_hi] with chiRho hchi hlo hhi
  rw [← hS_eq chiRho hchi] at hlo hhi
  have hlhs_lo : diffusiveImplicitLHS chiRho L₂ < diffusiveImplicitLHS chiRho (S₀ chiRho Z) :=
    htrans_lt chiRho hchi (diffusiveImplicitLHS_pos hchi hL₂_mem)
      (diffusiveImplicitLHS_pos hchi (hS_mem chiRho hchi)) hlo
  have hlhs_hi : diffusiveImplicitLHS chiRho (S₀ chiRho Z) < diffusiveImplicitLHS chiRho L₁ :=
    htrans_lt chiRho hchi (diffusiveImplicitLHS_pos hchi (hS_mem chiRho hchi))
      (diffusiveImplicitLHS_pos hchi hL₁_mem) hhi
  have hS_gt : L₁ < S₀ chiRho Z := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hlhs_hi; exact lt_irrefl _ hlhs_hi
    · exact (diffusiveImplicitLHS_strictAntiOn hchi (hS_mem chiRho hchi) hL₁_mem hlt).not_gt
        hlhs_hi
  have hS_lt : S₀ chiRho Z < L₂ := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hlhs_lo; exact lt_irrefl _ hlhs_lo
    · exact (diffusiveImplicitLHS_strictAntiOn hchi hL₂_mem (hS_mem chiRho hchi) hlt).not_gt
        hlhs_lo
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-! ### Sublimit B (`χ_ρ → ∞`) -/

/-- Leading-order chemotactic signal profile in Sublimit B (`χ_ρ → ∞`). -/
def signalSublimitB (dRho K_s z : ℝ) : ℝ :=
  (K_s * Real.exp (z / dRho) + 1)⁻¹

@[simp]
theorem signalSublimitB_apply (dRho K_s z : ℝ) :
    signalSublimitB dRho K_s z = (K_s * Real.exp (z / dRho) + 1)⁻¹ := by rfl

theorem signalSublimitB_def :
    signalSublimitB = fun dRho K_s z ↦ (K_s * Real.exp (z / dRho) + 1)⁻¹ := by rfl

/-- The Sublimit B signal profile takes values in `(0, 1)` when `0 < K_s`. -/
theorem signalSublimitB_mem_Ioo {dRho K_s : ℝ} (hK : 0 < K_s) (z : ℝ) :
    signalSublimitB dRho K_s z ∈ Ioo 0 1 := by
  rw [signalSublimitB_apply]
  have hp : 0 < K_s * Real.exp (z / dRho) := mul_pos hK (Real.exp_pos _)
  refine ⟨inv_pos.2 (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩

/-- Leading-order sensor density profile in Sublimit B (`χ_ρ → ∞`). -/
def sensorSublimitB (dRho dEta kappa K_s K_eta z : ℝ) : ℝ :=
  K_eta * (Real.exp (z * (kappa - 1) / dRho) /
    (K_s * Real.exp (z / dRho) + 1) ^ kappa) ^ (1 / (dEta / dRho))

@[simp]
theorem sensorSublimitB_apply (dRho dEta kappa K_s K_eta z : ℝ) :
    sensorSublimitB dRho dEta kappa K_s K_eta z =
      K_eta * (Real.exp (z * (kappa - 1) / dRho) /
        (K_s * Real.exp (z / dRho) + 1) ^ kappa) ^ (1 / (dEta / dRho)) := by rfl

theorem sensorSublimitB_def :
    sensorSublimitB = fun dRho dEta kappa K_s K_eta z ↦
      K_eta * (Real.exp (z * (kappa - 1) / dRho) /
        (K_s * Real.exp (z / dRho) + 1) ^ kappa) ^ (1 / (dEta / dRho)) := by rfl

private lemma hasDerivAt_signalSublimitB {dRho K_s : ℝ} (hK : 0 ≤ K_s) (z : ℝ) :
    HasDerivAt (signalSublimitB dRho K_s)
      (-(K_s * (Real.exp (z / dRho) * (1 / dRho))) /
        (K_s * Real.exp (z / dRho) + 1) ^ 2) z := by
  let u : ℝ → ℝ := fun t ↦ K_s * Real.exp (t / dRho) + 1
  have hu_pos : ∀ t : ℝ, 0 < u t := fun t ↦ by
    dsimp only [u]
    linarith [mul_nonneg hK (Real.exp_pos (t / dRho)).le]
  have hexp_deriv : HasDerivAt (fun t ↦ Real.exp (t / dRho))
      (Real.exp (z / dRho) * (1 / dRho)) z := by
    have hlin : HasDerivAt (fun t : ℝ ↦ t / dRho) (1 / dRho) z := by
      simpa using (hasDerivAt_id z).div_const dRho
    exact (Real.hasDerivAt_exp (z / dRho)).comp z hlin
  have hu_deriv : HasDerivAt u (K_s * (Real.exp (z / dRho) * (1 / dRho))) z := by
    simpa [u] using (hexp_deriv.const_mul K_s).add_const (1 : ℝ)
  have hfun : signalSublimitB dRho K_s = fun t ↦ (u t)⁻¹ := by
    funext t; rw [signalSublimitB_apply]
  rw [hfun]
  exact hu_deriv.inv (hu_pos z).ne'

/-- The Sublimit B signal profile solves `D_ρ S' = S (S - 1)` for `D_ρ ≠ 0` and `0 ≤ K_s`. -/
theorem signalSublimitB_ode {dRho K_s : ℝ} (hdRho : dRho ≠ 0) (hK : 0 ≤ K_s) (z : ℝ) :
    dRho * deriv (signalSublimitB dRho K_s) z =
      signalSublimitB dRho K_s z * (signalSublimitB dRho K_s z - 1) := by
  rw [(hasDerivAt_signalSublimitB hK z).deriv, signalSublimitB_apply]
  have hu_ne : K_s * Real.exp (z / dRho) + 1 ≠ 0 :=
    (by linarith [mul_nonneg hK (Real.exp_pos (z / dRho)).le] :
      0 < K_s * Real.exp (z / dRho) + 1).ne'
  field_simp [hdRho, hu_ne]
  ring

/-- In rescaled coordinate `Z = z / D_ρ`, the Sublimit B signal solves `S' = S (S - 1)`. -/
theorem signalSublimitB_unit_ode {K_s : ℝ} (hK : 0 ≤ K_s) (Z : ℝ) :
    deriv (signalSublimitB 1 K_s) Z =
      signalSublimitB 1 K_s Z * (signalSublimitB 1 K_s Z - 1) := by
  simpa using signalSublimitB_ode one_ne_zero hK Z

/-- The Sublimit B sensor profile solves `D_η η' = η (κ S - 1)` for positive
`D_ρ, D_η, K_s`. -/
theorem sensorSublimitB_ode {dRho dEta kappa K_s K_eta : ℝ}
    (hdRho : 0 < dRho) (hdEta : 0 < dEta) (hK : 0 < K_s) (z : ℝ) :
    dEta * deriv (sensorSublimitB dRho dEta kappa K_s K_eta) z =
      sensorSublimitB dRho dEta kappa K_s K_eta z *
        (kappa * signalSublimitB dRho K_s z - 1) := by
  let u : ℝ → ℝ := fun t ↦ K_s * Real.exp (t / dRho) + 1
  have hu_pos : ∀ t : ℝ, 0 < u t := fun t ↦ by
    dsimp only [u]; linarith [mul_pos hK (Real.exp_pos (t / dRho))]
  let E : ℝ → ℝ := fun t ↦
    (dRho / dEta) * (t * (kappa - 1) / dRho - kappa * Real.log (u t))
  have hfun : sensorSublimitB dRho dEta kappa K_s K_eta = fun t ↦ K_eta * Real.exp (E t) := by
    funext t
    rw [sensorSublimitB_apply]
    have hden_pos : 0 < u t ^ kappa := Real.rpow_pos_of_pos (hu_pos t) kappa
    have hfrac_pos : 0 < Real.exp (t * (kappa - 1) / dRho) / u t ^ kappa :=
      div_pos (Real.exp_pos _) hden_pos
    have hpow : 1 / (dEta / dRho) = dRho / dEta := by field_simp [hdRho.ne', hdEta.ne']
    have hlog_frac : Real.log (Real.exp (t * (kappa - 1) / dRho) / u t ^ kappa) =
        t * (kappa - 1) / dRho - kappa * Real.log (u t) := by
      rw [Real.log_div (Real.exp_pos _).ne' hden_pos.ne', Real.log_exp,
        Real.log_rpow (hu_pos t)]
    change K_eta * (Real.exp (t * (kappa - 1) / dRho) / u t ^ kappa) ^ (1 / (dEta / dRho)) =
      K_eta * Real.exp (E t)
    rw [hpow, Real.rpow_def_of_pos hfrac_pos, hlog_frac, mul_comm (_ - _) (dRho / dEta)]
  have hexp_deriv : HasDerivAt (fun t ↦ Real.exp (t / dRho))
      (Real.exp (z / dRho) * (1 / dRho)) z := by
    have hlin : HasDerivAt (fun t : ℝ ↦ t / dRho) (1 / dRho) z := by
      simpa using (hasDerivAt_id z).div_const dRho
    exact (Real.hasDerivAt_exp (z / dRho)).comp z hlin
  have hu_deriv : HasDerivAt u (K_s * (Real.exp (z / dRho) * (1 / dRho))) z := by
    simpa [u] using (hexp_deriv.const_mul K_s).add_const (1 : ℝ)
  have hlog_deriv : HasDerivAt (fun t ↦ Real.log (u t))
      (K_s * (Real.exp (z / dRho) * (1 / dRho)) / u z) z :=
    hu_deriv.log (hu_pos z).ne'
  have hlin_deriv : HasDerivAt (fun t : ℝ ↦ t * (kappa - 1) / dRho) ((kappa - 1) / dRho) z := by
    simpa [mul_div_assoc] using ((hasDerivAt_id z).mul_const (kappa - 1)).div_const dRho
  have hE_deriv : HasDerivAt E
      ((dRho / dEta) * ((kappa - 1) / dRho -
        kappa * (K_s * (Real.exp (z / dRho) * (1 / dRho)) / u z))) z :=
    (hlin_deriv.sub (hlog_deriv.const_mul kappa)).const_mul (dRho / dEta)
  have hη_deriv : HasDerivAt (sensorSublimitB dRho dEta kappa K_s K_eta)
      (K_eta * (Real.exp (E z) *
        ((dRho / dEta) * ((kappa - 1) / dRho -
          kappa * (K_s * (Real.exp (z / dRho) * (1 / dRho)) / u z))))) z := by
    rw [hfun]
    exact ((Real.hasDerivAt_exp (E z)).comp z hE_deriv).const_mul K_eta
  rw [hη_deriv.deriv, hfun, signalSublimitB_apply]
  have hu_ne : K_s * Real.exp (z / dRho) + 1 ≠ 0 := (hu_pos z).ne'
  change dEta * (K_eta * (Real.exp (E z) *
      ((dRho / dEta) * ((kappa - 1) / dRho -
        kappa * (K_s * (Real.exp (z / dRho) * (1 / dRho)) /
          (K_s * Real.exp (z / dRho) + 1)))))) =
      K_eta * Real.exp (E z) * (kappa * (K_s * Real.exp (z / dRho) + 1)⁻¹ - 1)
  field_simp [hdRho.ne', hdEta.ne', hu_ne]
  ring

/-- Pointwise convergence of the implicit leading-order diffusive front `S₀(χ_ρ, Z)` with
`S₀(0) = s₀` to the Sublimit B profile `signalSublimitB 1 ((1 - s₀) / s₀) Z` as `χ_ρ → ∞`. -/
theorem tendsto_diffusiveLeading_atTop_chiRho {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo 0 1) (Z : ℝ)
    (S₀ : ℝ → ℝ → ℝ) (hS_mem : ∀ chiRho > 0, S₀ chiRho Z ∈ Ioo 0 1)
    (hS_eq : ∀ chiRho > 0,
      diffusiveImplicitLHS chiRho (S₀ chiRho Z) =
        diffusiveImplicitLHS chiRho s₀ * Real.exp ((chiRho + 1) * Z)) :
    Tendsto (fun chiRho ↦ S₀ chiRho Z) atTop
      (𝓝 (signalSublimitB 1 ((1 - s₀) / s₀) Z)) := by
  let L : ℝ := signalSublimitB 1 ((1 - s₀) / s₀) Z
  have hK₀ : 0 < (1 - s₀) / s₀ := div_pos (sub_pos.2 hs₀.2) hs₀.1
  have hL_mem : L ∈ Ioo 0 1 := signalSublimitB_mem_Ioo hK₀ Z
  let Φ_lim : ℝ → ℝ := fun u ↦ Real.log (1 - u) - Real.log u
  have hΦ_anti : StrictAntiOn Φ_lim (Ioo 0 1) := by
    intro a ha b hb hab
    have h1 : Real.log (1 - b) < Real.log (1 - a) :=
      Real.log_lt_log (sub_pos.2 hb.2) (by linarith)
    have h2 : Real.log a < Real.log b := Real.log_lt_log ha.1 hab
    dsimp only [Φ_lim]
    linarith
  have hΦ_L : Φ_lim L = Real.log (1 - s₀) - Real.log s₀ + Z := by
    have hL_eq : L = ((1 - s₀) / s₀ * Real.exp Z + 1)⁻¹ := by
      dsimp only [L]
      rw [signalSublimitB_apply, div_one]
    have hL_inv : L⁻¹ = (1 - s₀) / s₀ * Real.exp Z + 1 := by rw [hL_eq, inv_inv]
    have hratio : (1 - L) / L = (1 - s₀) / s₀ * Real.exp Z := by
      calc
        (1 - L) / L = L⁻¹ - 1 := by field_simp [hL_mem.1.ne']
        _ = (1 - s₀) / s₀ * Real.exp Z := by rw [hL_inv]; ring
    have h1L : 0 < 1 - L := sub_pos.2 hL_mem.2
    calc
      Φ_lim L = Real.log ((1 - L) / L) := (Real.log_div h1L.ne' hL_mem.1.ne').symm
      _ = Real.log ((1 - s₀) / s₀ * Real.exp Z) := by rw [hratio]
      _ = Real.log (1 - s₀) - Real.log s₀ + Z := by
        rw [Real.log_mul hK₀.ne' (Real.exp_pos Z).ne',
          Real.log_div (sub_pos.2 hs₀.2).ne' hs₀.1.ne', Real.log_exp]
  have hlog_div_add : ∀ u : ℝ,
      Tendsto (fun chiRho : ℝ ↦ Real.log (chiRho + u) / (chiRho + 1)) atTop (𝓝 0) := by
    intro u
    have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have hadd : Tendsto (fun chiRho : ℝ ↦ chiRho + u) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    have h1' : Tendsto (fun chiRho : ℝ ↦ Real.log (chiRho + u) / (chiRho + u)) atTop (𝓝 0) :=
      h1.comp hadd
    have hinv : Tendsto (fun chiRho : ℝ ↦ chiRho⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hnum : Tendsto (fun chiRho : ℝ ↦ 1 + u * chiRho⁻¹) atTop (𝓝 (1 + u * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
    have hden : Tendsto (fun chiRho : ℝ ↦ 1 + chiRho⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hinv
    have hfrac : Tendsto (fun chiRho : ℝ ↦ (1 + u * chiRho⁻¹) / (1 + chiRho⁻¹)) atTop
        (𝓝 ((1 + u * 0) / (1 + 0))) :=
      hnum.div hden (by norm_num)
    have hfrac1 : Tendsto (fun chiRho : ℝ ↦ (1 + u * chiRho⁻¹) / (1 + chiRho⁻¹)) atTop (𝓝 1) := by
      simpa using hfrac
    have heq2 : ∀ᶠ chiRho : ℝ in atTop,
        (1 + u * chiRho⁻¹) / (1 + chiRho⁻¹) = (chiRho + u) / (chiRho + 1) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with chiRho hchi
      have hc1 : chiRho + 1 ≠ 0 := by linarith
      field_simp [hchi.ne', hc1]
    have h2 : Tendsto (fun chiRho : ℝ ↦ (chiRho + u) / (chiRho + 1)) atTop (𝓝 1) :=
      hfrac1.congr' heq2
    have hmul : Tendsto (fun chiRho : ℝ ↦
        (Real.log (chiRho + u) / (chiRho + u)) * ((chiRho + u) / (chiRho + 1))) atTop (𝓝 0) := by
      simpa using h1'.mul h2
    have heq_mul : ∀ᶠ chiRho : ℝ in atTop,
        (Real.log (chiRho + u) / (chiRho + u)) * ((chiRho + u) / (chiRho + 1)) =
          Real.log (chiRho + u) / (chiRho + 1) := by
      filter_upwards [eventually_gt_atTop (max 0 (-u))] with chiRho hchi
      have hcu : chiRho + u ≠ 0 := by linarith [le_max_right (0 : ℝ) (-u)]
      have hc1 : chiRho + 1 ≠ 0 := by linarith [le_max_left (0 : ℝ) (-u)]
      field_simp [hcu, hc1]
    exact hmul.congr' heq_mul
  let transform : ℝ → ℝ → ℝ := fun chiRho y ↦ Real.log y / (chiRho + 1)
  have htrans_lt : ∀ chiRho > 0, ∀ {a b : ℝ}, 0 < a → 0 < b →
      transform chiRho a < transform chiRho b → a < b := by
    intro chiRho hchi a b ha hb hlt
    have hcp : 0 < chiRho + 1 := by linarith
    have hlog_lt : Real.log a < Real.log b := (div_lt_div_iff_of_pos_right hcp).1 hlt
    exact (Real.log_lt_log_iff ha hb).1 hlog_lt
  have hlim : ∀ u ∈ Ioo 0 1, Tendsto
      (fun chiRho ↦ transform chiRho (diffusiveImplicitLHS chiRho u)) atTop (𝓝 (Φ_lim u)) := by
    intro u hu
    have hinv1 : Tendsto (fun chiRho : ℝ ↦ (chiRho + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)
    have ht1 : Tendsto (fun chiRho : ℝ ↦
        (1 + (chiRho + 1)⁻¹) * Real.log (1 - u) - Real.log u -
          Real.log (chiRho + u) / (chiRho + 1))
        atTop (𝓝 ((1 + 0) * Real.log (1 - u) - Real.log u - 0)) :=
      (((tendsto_const_nhds.add hinv1).mul tendsto_const_nhds).sub tendsto_const_nhds).sub
        (hlog_div_add u)
    have ht1' : Tendsto (fun chiRho : ℝ ↦
        (1 + (chiRho + 1)⁻¹) * Real.log (1 - u) - Real.log u -
          Real.log (chiRho + u) / (chiRho + 1))
        atTop (𝓝 (Φ_lim u)) := by
      simpa [Φ_lim] using ht1
    refine ht1'.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with chiRho hchi
    have hc1 : chiRho + 1 ≠ 0 := by linarith
    dsimp only [transform]
    rw [log_diffusiveImplicitLHS hchi hu, logImplicitLHS]
    field_simp [hc1]
    ring
  have hRHS : Tendsto (fun chiRho ↦ transform chiRho
      (diffusiveImplicitLHS chiRho s₀ * Real.exp ((chiRho + 1) * Z))) atTop (𝓝 (Φ_lim L)) := by
    have hsum : Tendsto
        (fun chiRho ↦ transform chiRho (diffusiveImplicitLHS chiRho s₀) + Z)
        atTop (𝓝 (Φ_lim s₀ + Z)) := (hlim s₀ hs₀).add tendsto_const_nhds
    have hΦ_eq : Φ_lim s₀ + Z = Φ_lim L := by
      dsimp only [Φ_lim]
      linarith [hΦ_L]
    rw [hΦ_eq] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with chiRho hchi
    have hc1 : chiRho + 1 ≠ 0 := by linarith
    have hlhs_pos : 0 < diffusiveImplicitLHS chiRho s₀ := diffusiveImplicitLHS_pos hchi hs₀
    dsimp only [transform]
    rw [Real.log_mul hlhs_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    field_simp [hc1]
  exact squeeze_implicit_tendsto (eventually_gt_atTop (0 : ℝ)) hΦ_anti htrans_lt hlim
    hL_mem Z hRHS S₀ hS_mem hS_eq

/-- Pointwise convergence of the leading-order consumer density `ρ₀ = S₀ (χ_ρ + S₀) / (1 + χ_ρ)`
to the Sublimit B profile `signalSublimitB 1 ((1 - s₀) / s₀) Z` as `χ_ρ → ∞`. -/
theorem tendsto_diffusiveLeading_rho_atTop_chiRho {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo 0 1) (Z : ℝ)
    (S₀ : ℝ → ℝ → ℝ) (hS_mem : ∀ chiRho > 0, S₀ chiRho Z ∈ Ioo 0 1)
    (hS_eq : ∀ chiRho > 0,
      diffusiveImplicitLHS chiRho (S₀ chiRho Z) =
        diffusiveImplicitLHS chiRho s₀ * Real.exp ((chiRho + 1) * Z)) :
    Tendsto (fun chiRho ↦ S₀ chiRho Z * (chiRho + S₀ chiRho Z) / (1 + chiRho)) atTop
      (𝓝 (signalSublimitB 1 ((1 - s₀) / s₀) Z)) := by
  have hS_lim := tendsto_diffusiveLeading_atTop_chiRho hs₀ Z S₀ hS_mem hS_eq
  let L : ℝ := signalSublimitB 1 ((1 - s₀) / s₀) Z
  have hinv1 : Tendsto (fun chiRho : ℝ ↦ (1 + chiRho)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop tendsto_id)
  have hfac : Tendsto (fun chiRho : ℝ ↦ 1 + (S₀ chiRho Z - 1) * (1 + chiRho)⁻¹) atTop
      (𝓝 (1 + (L - 1) * 0)) :=
    tendsto_const_nhds.add ((hS_lim.sub tendsto_const_nhds).mul hinv1)
  have hprod : Tendsto
      (fun chiRho ↦ S₀ chiRho Z * (1 + (S₀ chiRho Z - 1) * (1 + chiRho)⁻¹))
      atTop (𝓝 (L * (1 + (L - 1) * 0))) := hS_lim.mul hfac
  have hL1 : L * (1 + (L - 1) * 0) = L := by ring
  rw [hL1] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with chiRho hchi
  have hc1 : 1 + chiRho ≠ 0 := by linarith
  field_simp [hc1]
  ring

/-! ### Sublimit A (`χ_ρ → 0⁺`) -/

/-- Leading-order chemotactic signal profile in Sublimit A (`χ_ρ → 0⁺`). -/
def signalSublimitA (dRho K_s z : ℝ) : ℝ :=
  (K_s * Real.exp (z / (2 * dRho)) + 1)⁻¹

@[simp]
theorem signalSublimitA_apply (dRho K_s z : ℝ) :
    signalSublimitA dRho K_s z = (K_s * Real.exp (z / (2 * dRho)) + 1)⁻¹ := by rfl

theorem signalSublimitA_def :
    signalSublimitA = fun dRho K_s z ↦ (K_s * Real.exp (z / (2 * dRho)) + 1)⁻¹ := by rfl

/-- The Sublimit A signal profile takes values in `(0, 1)` when `0 < K_s`. -/
theorem signalSublimitA_mem_Ioo {dRho K_s : ℝ} (hK : 0 < K_s) (z : ℝ) :
    signalSublimitA dRho K_s z ∈ Ioo 0 1 := by
  rw [signalSublimitA_apply]
  have hp : 0 < K_s * Real.exp (z / (2 * dRho)) := mul_pos hK (Real.exp_pos _)
  refine ⟨inv_pos.2 (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩

/-- Leading-order consumer density profile `ρ = S²` in Sublimit A (`χ_ρ → 0⁺`). -/
def consumerSublimitA (dRho K_s z : ℝ) : ℝ :=
  signalSublimitA dRho K_s z ^ 2

@[simp]
theorem consumerSublimitA_apply (dRho K_s z : ℝ) :
    consumerSublimitA dRho K_s z = signalSublimitA dRho K_s z ^ 2 := by rfl

theorem consumerSublimitA_def :
    consumerSublimitA = fun dRho K_s z ↦ signalSublimitA dRho K_s z ^ 2 := by rfl

/-- The Sublimit A consumer profile takes values in `(0, 1)` when `0 < K_s`. -/
theorem consumerSublimitA_mem_Ioo {dRho K_s : ℝ} (hK : 0 < K_s) (z : ℝ) :
    consumerSublimitA dRho K_s z ∈ Ioo 0 1 := by
  have hS := signalSublimitA_mem_Ioo (dRho := dRho) hK z
  rw [consumerSublimitA_apply]
  exact ⟨sq_pos_of_pos hS.1, (sq_lt_one_iff₀ hS.1.le).2 hS.2⟩

/-- Leading-order sensor density profile in Sublimit A (`χ_ρ → 0⁺`). -/
def sensorSublimitA (dRho dEta kappa K_s K_eta z : ℝ) : ℝ :=
  K_eta * (Real.exp (z * (kappa - 1) / dRho) /
    (K_s * Real.exp (z / (2 * dRho)) + 1) ^ (2 * kappa)) ^ (1 / (dEta / dRho))

@[simp]
theorem sensorSublimitA_apply (dRho dEta kappa K_s K_eta z : ℝ) :
    sensorSublimitA dRho dEta kappa K_s K_eta z =
      K_eta * (Real.exp (z * (kappa - 1) / dRho) /
        (K_s * Real.exp (z / (2 * dRho)) + 1) ^ (2 * kappa)) ^ (1 / (dEta / dRho)) := by rfl

theorem sensorSublimitA_def :
    sensorSublimitA = fun dRho dEta kappa K_s K_eta z ↦
      K_eta * (Real.exp (z * (kappa - 1) / dRho) /
        (K_s * Real.exp (z / (2 * dRho)) + 1) ^ (2 * kappa)) ^ (1 / (dEta / dRho)) := by rfl

/-- The Sublimit A signal profile solves `2 D_ρ S' = S (S - 1)` for `D_ρ ≠ 0` and `0 ≤ K_s`. -/
theorem signalSublimitA_ode {dRho K_s : ℝ} (hdRho : dRho ≠ 0) (hK : 0 ≤ K_s) (z : ℝ) :
    2 * dRho * deriv (signalSublimitA dRho K_s) z =
      signalSublimitA dRho K_s z * (signalSublimitA dRho K_s z - 1) := by
  have hfun : signalSublimitA dRho K_s = signalSublimitB (2 * dRho) K_s := by
    funext t
    rw [signalSublimitA_apply, signalSublimitB_apply]
  rw [hfun]
  exact signalSublimitB_ode (mul_ne_zero two_ne_zero hdRho) hK z

/-- In rescaled coordinate `Z = z / D_ρ`, the Sublimit A signal solves `2 S' = S (S - 1)`. -/
theorem signalSublimitA_unit_ode {K_s : ℝ} (hK : 0 ≤ K_s) (Z : ℝ) :
    2 * deriv (signalSublimitA 1 K_s) Z =
      signalSublimitA 1 K_s Z * (signalSublimitA 1 K_s Z - 1) := by
  simpa using signalSublimitA_ode one_ne_zero hK Z

/-- The Sublimit A consumer profile solves `D_ρ ρ' = ρ (S - 1)` for `D_ρ ≠ 0` and `0 ≤ K_s`. -/
theorem consumerSublimitA_ode {dRho K_s : ℝ} (hdRho : dRho ≠ 0) (hK : 0 ≤ K_s) (z : ℝ) :
    dRho * deriv (consumerSublimitA dRho K_s) z =
      consumerSublimitA dRho K_s z * (signalSublimitA dRho K_s z - 1) := by
  have hfunS : signalSublimitA dRho K_s = signalSublimitB (2 * dRho) K_s := by
    funext t
    rw [signalSublimitA_apply, signalSublimitB_apply]
  have hdS : DifferentiableAt ℝ (signalSublimitA dRho K_s) z := by
    rw [hfunS]
    exact (hasDerivAt_signalSublimitB hK z).differentiableAt
  have hpow : consumerSublimitA dRho K_s =
      fun t ↦ signalSublimitA dRho K_s t * signalSublimitA dRho K_s t := by
    funext t
    rw [consumerSublimitA_apply, sq]
  have hc_deriv : HasDerivAt (consumerSublimitA dRho K_s)
      (deriv (signalSublimitA dRho K_s) z * signalSublimitA dRho K_s z +
        signalSublimitA dRho K_s z * deriv (signalSublimitA dRho K_s) z) z := by
    rw [hpow]
    exact hdS.hasDerivAt.mul hdS.hasDerivAt
  rw [hc_deriv.deriv, consumerSublimitA_apply]
  have hode := signalSublimitA_ode hdRho hK z
  calc
    dRho * (deriv (signalSublimitA dRho K_s) z * signalSublimitA dRho K_s z +
        signalSublimitA dRho K_s z * deriv (signalSublimitA dRho K_s) z)
        = signalSublimitA dRho K_s z * (2 * dRho * deriv (signalSublimitA dRho K_s) z) := by
          ring
    _ = signalSublimitA dRho K_s z *
          (signalSublimitA dRho K_s z * (signalSublimitA dRho K_s z - 1)) := by
        rw [hode]
    _ = signalSublimitA dRho K_s z ^ 2 * (signalSublimitA dRho K_s z - 1) := by ring

/-- The Sublimit A sensor profile solves `D_η η' = η (κ S - 1)` for positive
`D_ρ, D_η, K_s`. -/
theorem sensorSublimitA_ode {dRho dEta kappa K_s K_eta : ℝ}
    (hdRho : 0 < dRho) (hdEta : 0 < dEta) (hK : 0 < K_s) (z : ℝ) :
    dEta * deriv (sensorSublimitA dRho dEta kappa K_s K_eta) z =
      sensorSublimitA dRho dEta kappa K_s K_eta z *
        (kappa * signalSublimitA dRho K_s z - 1) := by
  let u : ℝ → ℝ := fun t ↦ K_s * Real.exp (t / (2 * dRho)) + 1
  have hu_pos : ∀ t : ℝ, 0 < u t := fun t ↦ by
    dsimp only [u]; linarith [mul_pos hK (Real.exp_pos (t / (2 * dRho)))]
  let E : ℝ → ℝ := fun t ↦
    (dRho / dEta) * (t * (kappa - 1) / dRho - (2 * kappa) * Real.log (u t))
  have hfun : sensorSublimitA dRho dEta kappa K_s K_eta = fun t ↦ K_eta * Real.exp (E t) := by
    funext t
    rw [sensorSublimitA_apply]
    have hden_pos : 0 < u t ^ (2 * kappa) := Real.rpow_pos_of_pos (hu_pos t) (2 * kappa)
    have hfrac_pos : 0 < Real.exp (t * (kappa - 1) / dRho) / u t ^ (2 * kappa) :=
      div_pos (Real.exp_pos _) hden_pos
    have hpow : 1 / (dEta / dRho) = dRho / dEta := by field_simp [hdRho.ne', hdEta.ne']
    have hlog_frac : Real.log (Real.exp (t * (kappa - 1) / dRho) / u t ^ (2 * kappa)) =
        t * (kappa - 1) / dRho - (2 * kappa) * Real.log (u t) := by
      rw [Real.log_div (Real.exp_pos _).ne' hden_pos.ne', Real.log_exp,
        Real.log_rpow (hu_pos t)]
    change K_eta * (Real.exp (t * (kappa - 1) / dRho) /
        u t ^ (2 * kappa)) ^ (1 / (dEta / dRho)) =
      K_eta * Real.exp (E t)
    rw [hpow, Real.rpow_def_of_pos hfrac_pos, hlog_frac, mul_comm (_ - _) (dRho / dEta)]
  have hexp_deriv : HasDerivAt (fun t ↦ Real.exp (t / (2 * dRho)))
      (Real.exp (z / (2 * dRho)) * (1 / (2 * dRho))) z := by
    have hlin : HasDerivAt (fun t : ℝ ↦ t / (2 * dRho)) (1 / (2 * dRho)) z := by
      simpa using (hasDerivAt_id z).div_const (2 * dRho)
    exact (Real.hasDerivAt_exp (z / (2 * dRho))).comp z hlin
  have hu_deriv : HasDerivAt u (K_s * (Real.exp (z / (2 * dRho)) * (1 / (2 * dRho)))) z := by
    simpa [u] using (hexp_deriv.const_mul K_s).add_const (1 : ℝ)
  have hlog_deriv : HasDerivAt (fun t ↦ Real.log (u t))
      (K_s * (Real.exp (z / (2 * dRho)) * (1 / (2 * dRho))) / u z) z :=
    hu_deriv.log (hu_pos z).ne'
  have hlin_deriv : HasDerivAt (fun t : ℝ ↦ t * (kappa - 1) / dRho) ((kappa - 1) / dRho) z := by
    simpa [mul_div_assoc] using ((hasDerivAt_id z).mul_const (kappa - 1)).div_const dRho
  have hE_deriv : HasDerivAt E
      ((dRho / dEta) * ((kappa - 1) / dRho -
        (2 * kappa) * (K_s * (Real.exp (z / (2 * dRho)) * (1 / (2 * dRho))) / u z))) z :=
    (hlin_deriv.sub (hlog_deriv.const_mul (2 * kappa))).const_mul (dRho / dEta)
  have hη_deriv : HasDerivAt (sensorSublimitA dRho dEta kappa K_s K_eta)
      (K_eta * (Real.exp (E z) *
        ((dRho / dEta) * ((kappa - 1) / dRho -
          (2 * kappa) *
            (K_s * (Real.exp (z / (2 * dRho)) * (1 / (2 * dRho))) / u z))))) z := by
    rw [hfun]
    exact ((Real.hasDerivAt_exp (E z)).comp z hE_deriv).const_mul K_eta
  rw [hη_deriv.deriv, hfun, signalSublimitA_apply]
  have hu_ne : K_s * Real.exp (z / (2 * dRho)) + 1 ≠ 0 := (hu_pos z).ne'
  change dEta * (K_eta * (Real.exp (E z) *
      ((dRho / dEta) * ((kappa - 1) / dRho -
        (2 * kappa) * (K_s * (Real.exp (z / (2 * dRho)) * (1 / (2 * dRho))) /
          (K_s * Real.exp (z / (2 * dRho)) + 1)))))) =
      K_eta * Real.exp (E z) * (kappa * (K_s * Real.exp (z / (2 * dRho)) + 1)⁻¹ - 1)
  field_simp [hdRho.ne', hdEta.ne', hu_ne]
  ring

/-- Beta-kernel representation of the Sublimit A sensor profile in terms of `S` and
`ν = D_η / D_ρ`. -/
theorem sensorSublimitA_eq_betaKernel {dRho dEta kappa K_s K_eta : ℝ}
    (hdRho : 0 < dRho) (hdEta : 0 < dEta) (hK : 0 < K_s) (z : ℝ) :
    let S := signalSublimitA dRho K_s z
    let ν := dEta / dRho
    sensorSublimitA dRho dEta kappa K_s K_eta z =
      K_eta * K_s ^ (-(2 * (kappa - 1) / ν)) *
        (S ^ (2 / ν) * (1 - S) ^ (2 * (kappa - 1) / ν)) := by
  dsimp only
  set S : ℝ := signalSublimitA dRho K_s z
  set ν : ℝ := dEta / dRho
  have hS_mem : S ∈ Ioo 0 1 := signalSublimitA_mem_Ioo hK z
  have hS_pos : 0 < S := hS_mem.1
  have h1S_pos : 0 < 1 - S := sub_pos.2 hS_mem.2
  let u : ℝ := K_s * Real.exp (z / (2 * dRho)) + 1
  have hu_pos : 0 < u := by dsimp only [u]; linarith [mul_pos hK (Real.exp_pos (z / (2 * dRho)))]
  have hSu : S = u⁻¹ := by dsimp only [S, u]; rw [signalSublimitA_apply]
  have hu_inv : u = S⁻¹ := by rw [hSu, inv_inv]
  have hexp_eq : Real.exp (z / (2 * dRho)) = (1 - S) / (K_s * S) := by
    have hu_eq : K_s * Real.exp (z / (2 * dRho)) + 1 = S⁻¹ := hu_inv
    field_simp [hK.ne', hS_pos.ne']
    have hmul := congrArg (· * S) hu_eq
    rw [inv_mul_cancel₀ hS_pos.ne'] at hmul
    linarith
  have hz_log : z / (2 * dRho) = Real.log (1 - S) - (Real.log K_s + Real.log S) := by
    have hlog := congrArg Real.log hexp_eq
    rw [Real.log_exp, Real.log_div h1S_pos.ne' (mul_pos hK hS_pos).ne',
      Real.log_mul hK.ne' hS_pos.ne'] at hlog
    exact hlog
  have hden_pos : 0 < u ^ (2 * kappa) := Real.rpow_pos_of_pos hu_pos (2 * kappa)
  have hB_pos : 0 < Real.exp (z * (kappa - 1) / dRho) / u ^ (2 * kappa) :=
    div_pos (Real.exp_pos _) hden_pos
  have hlog_B : Real.log (Real.exp (z * (kappa - 1) / dRho) / u ^ (2 * kappa)) =
      2 * Real.log S + 2 * (kappa - 1) * Real.log (1 - S) -
        2 * (kappa - 1) * Real.log K_s := by
    rw [Real.log_div (Real.exp_pos _).ne' hden_pos.ne', Real.log_exp,
      Real.log_rpow hu_pos, hu_inv, Real.log_inv]
    have hz_split : z * (kappa - 1) / dRho = 2 * (kappa - 1) * (z / (2 * dRho)) := by
      field_simp [hdRho.ne']
    rw [hz_split, hz_log]
    ring
  rw [sensorSublimitA_apply]
  change K_eta * (Real.exp (z * (kappa - 1) / dRho) / u ^ (2 * kappa)) ^ (1 / ν) =
    K_eta * K_s ^ (-(2 * (kappa - 1) / ν)) *
      (S ^ (2 / ν) * (1 - S) ^ (2 * (kappa - 1) / ν))
  rw [Real.rpow_def_of_pos hB_pos, hlog_B,
    Real.rpow_def_of_pos hK, Real.rpow_def_of_pos hS_pos, Real.rpow_def_of_pos h1S_pos,
    mul_assoc K_eta, ← Real.exp_add, ← Real.exp_add]
  congr 2
  dsimp only [ν]
  field_simp [hdRho.ne', hdEta.ne']
  ring

/-- Expression of the Sublimit A sensor profile in terms of `sensorDensityRhoA` at `r = S²`. -/
theorem sensorSublimitA_eq_sensorDensityRhoA {dRho dEta kappa K_s K_eta : ℝ}
    (hdRho : 0 < dRho) (hdEta : 0 < dEta) (hK : 0 < K_s) (z : ℝ) :
    let S := signalSublimitA dRho K_s z
    let ν := dEta / dRho
    sensorSublimitA dRho dEta kappa K_s K_eta z =
      K_eta * K_s ^ (-(2 * (kappa - 1) / ν)) * sensorDensityRhoA ν kappa (S ^ 2) := by
  dsimp only
  set S : ℝ := signalSublimitA dRho K_s z
  set ν : ℝ := dEta / dRho
  have hS_pos : 0 < S := (signalSublimitA_mem_Ioo hK z).1
  rw [sensorSublimitA_eq_betaKernel hdRho hdEta hK z, sensorDensityRhoA_apply,
    Real.sqrt_sq hS_pos.le]
  have hpow : (S ^ 2) ^ (1 / ν) = S ^ (2 / ν) := by
    rw [Real.rpow_def_of_pos (sq_pos_of_pos hS_pos), Real.rpow_def_of_pos hS_pos, Real.log_pow]
    congr 1
    ring
  rw [hpow]

/-- Pointwise convergence of the implicit leading-order diffusive front `S₀(χ_ρ, Z)` with
`S₀(0) = s₀` to the Sublimit A profile `signalSublimitA 1 ((1 - s₀) / s₀) Z` as `χ_ρ → 0⁺`. -/
theorem tendsto_diffusiveLeading_zero_chiRho {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo 0 1) (Z : ℝ)
    (S₀ : ℝ → ℝ → ℝ) (hS_mem : ∀ chiRho > 0, S₀ chiRho Z ∈ Ioo 0 1)
    (hS_eq : ∀ chiRho > 0,
      diffusiveImplicitLHS chiRho (S₀ chiRho Z) =
        diffusiveImplicitLHS chiRho s₀ * Real.exp ((chiRho + 1) * Z)) :
    Tendsto (fun chiRho ↦ S₀ chiRho Z) (𝓝[>] 0)
      (𝓝 (signalSublimitA 1 ((1 - s₀) / s₀) Z)) := by
  let L : ℝ := signalSublimitA 1 ((1 - s₀) / s₀) Z
  have hK₀ : 0 < (1 - s₀) / s₀ := div_pos (sub_pos.2 hs₀.2) hs₀.1
  have hL_mem : L ∈ Ioo 0 1 := signalSublimitA_mem_Ioo hK₀ Z
  let Φ_lim : ℝ → ℝ := fun u ↦ (1 - u) ^ 2 / u ^ 2
  have hΦ_anti : StrictAntiOn Φ_lim (Ioo 0 1) := by
    intro a ha b hb hab
    have h1 : (1 - b) / b < (1 - a) / a := by
      have hsub : 1 / b - 1 < 1 / a - 1 :=
        sub_lt_sub_right (one_div_lt_one_div_of_lt ha.1 hab) 1
      have hba : (1 - b) / b = 1 / b - 1 := by field_simp [hb.1.ne']
      have haa : (1 - a) / a = 1 / a - 1 := by field_simp [ha.1.ne']
      linarith
    have hpos : 0 ≤ (1 - b) / b := div_nonneg (sub_nonneg.2 hb.2.le) hb.1.le
    have hsq : ((1 - b) / b) ^ 2 < ((1 - a) / a) ^ 2 := sq_lt_sq' (by linarith) h1
    simpa only [Φ_lim, div_pow] using hsq
  have hΦ_L : Φ_lim L = (1 - s₀) ^ 2 / s₀ ^ 2 * Real.exp Z := by
    have hL_eq : L = ((1 - s₀) / s₀ * Real.exp (Z / 2) + 1)⁻¹ := by
      dsimp only [L]
      rw [signalSublimitA_apply, mul_one]
    have hL_inv : L⁻¹ = (1 - s₀) / s₀ * Real.exp (Z / 2) + 1 := by rw [hL_eq, inv_inv]
    have hratio : (1 - L) / L = (1 - s₀) / s₀ * Real.exp (Z / 2) := by
      calc
        (1 - L) / L = L⁻¹ - 1 := by field_simp [hL_mem.1.ne']
        _ = (1 - s₀) / s₀ * Real.exp (Z / 2) := by rw [hL_inv]; ring
    calc
      Φ_lim L = ((1 - L) / L) ^ 2 := by dsimp only [Φ_lim]; rw [div_pow]
      _ = ((1 - s₀) / s₀ * Real.exp (Z / 2)) ^ 2 := by rw [hratio]
      _ = (1 - s₀) ^ 2 / s₀ ^ 2 * (Real.exp (Z / 2)) ^ 2 := by ring
      _ = (1 - s₀) ^ 2 / s₀ ^ 2 * Real.exp Z := by
        rw [sq (Real.exp (Z / 2)), ← Real.exp_add, add_halves]
  have hlim : ∀ u ∈ Ioo 0 1, Tendsto
      (fun chiRho ↦ diffusiveImplicitLHS chiRho u) (𝓝[>] 0) (𝓝 (Φ_lim u)) := by
    intro u hu
    have h1u : 0 < 1 - u := sub_pos.2 hu.2
    have hu0 : 0 < u := hu.1
    have hfun : (fun chiRho ↦ diffusiveImplicitLHS chiRho u) =
        fun chiRho ↦ Real.exp (Real.log (1 - u) * (chiRho + 2)) /
          (Real.exp (Real.log u * (chiRho + 1)) * (chiRho + u)) := by
      funext chiRho
      rw [diffusiveImplicitLHS_apply, Real.rpow_def_of_pos h1u, Real.rpow_def_of_pos hu0]
    rw [hfun]
    have hnum : ContinuousAt (fun chiRho ↦ Real.exp (Real.log (1 - u) * (chiRho + 2))) 0 :=
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.add continuous_const))).continuousAt
    have hden : ContinuousAt
        (fun chiRho ↦ Real.exp (Real.log u * (chiRho + 1)) * (chiRho + u)) 0 :=
      ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.add continuous_const))).mul
        (continuous_id.add continuous_const)).continuousAt
    have hden0 : Real.exp (Real.log u * (0 + 1)) * (0 + u) ≠ 0 :=
      mul_ne_zero (Real.exp_pos _).ne' (by linarith)
    have hcont : Tendsto (fun chiRho ↦ Real.exp (Real.log (1 - u) * (chiRho + 2)) /
          (Real.exp (Real.log u * (chiRho + 1)) * (chiRho + u)))
        (𝓝[>] 0) (𝓝 (Real.exp (Real.log (1 - u) * (0 + 2)) /
          (Real.exp (Real.log u * (0 + 1)) * (0 + u)))) :=
      (hnum.div hden hden0).tendsto.mono_left nhdsWithin_le_nhds
    have hval : Real.exp (Real.log (1 - u) * (0 + 2)) /
        (Real.exp (Real.log u * (0 + 1)) * (0 + u)) = Φ_lim u := by
      rw [zero_add, zero_add, ← Real.rpow_def_of_pos h1u, ← Real.rpow_def_of_pos hu0,
        Real.rpow_two, Real.rpow_one]
      dsimp only [Φ_lim]
      ring
    rwa [hval] at hcont
  have hRHS : Tendsto (fun chiRho ↦
      diffusiveImplicitLHS chiRho s₀ * Real.exp ((chiRho + 1) * Z)) (𝓝[>] 0) (𝓝 (Φ_lim L)) := by
    have hexp : Tendsto (fun chiRho : ℝ ↦ Real.exp ((chiRho + 1) * Z)) (𝓝[>] 0)
        (𝓝 (Real.exp ((0 + 1) * Z))) := by
      have hc : Continuous (fun chiRho : ℝ ↦ Real.exp ((chiRho + 1) * Z)) :=
        Real.continuous_exp.comp ((continuous_id.add continuous_const).mul continuous_const)
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hprod := (hlim s₀ hs₀).mul hexp
    have hval : Φ_lim s₀ * Real.exp ((0 + 1) * Z) = Φ_lim L := by
      rw [zero_add, one_mul, hΦ_L]
    rwa [hval] at hprod
  exact squeeze_implicit_tendsto self_mem_nhdsWithin hΦ_anti (fun _ _ _ _ _ _ h ↦ h) hlim
    hL_mem Z hRHS S₀ hS_mem hS_eq

/-- Pointwise convergence of the leading-order consumer density `ρ₀ = S₀ (χ_ρ + S₀) / (1 + χ_ρ)`
to the Sublimit A profile `consumerSublimitA 1 ((1 - s₀) / s₀) Z` as `χ_ρ → 0⁺`. -/
theorem tendsto_diffusiveLeading_rho_zero_chiRho {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo 0 1) (Z : ℝ)
    (S₀ : ℝ → ℝ → ℝ) (hS_mem : ∀ chiRho > 0, S₀ chiRho Z ∈ Ioo 0 1)
    (hS_eq : ∀ chiRho > 0,
      diffusiveImplicitLHS chiRho (S₀ chiRho Z) =
        diffusiveImplicitLHS chiRho s₀ * Real.exp ((chiRho + 1) * Z)) :
    Tendsto (fun chiRho ↦ S₀ chiRho Z * (chiRho + S₀ chiRho Z) / (1 + chiRho)) (𝓝[>] 0)
      (𝓝 (consumerSublimitA 1 ((1 - s₀) / s₀) Z)) := by
  have hS_lim := tendsto_diffusiveLeading_zero_chiRho hs₀ Z S₀ hS_mem hS_eq
  have hid : Tendsto (fun chiRho : ℝ ↦ chiRho) (𝓝[>] 0) (𝓝 0) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto
      (fun chiRho : ℝ ↦ S₀ chiRho Z * (chiRho + S₀ chiRho Z) / (1 + chiRho))
      (𝓝[>] 0)
      (𝓝 (signalSublimitA 1 ((1 - s₀) / s₀) Z *
        (0 + signalSublimitA 1 ((1 - s₀) / s₀) Z) / (1 + 0))) :=
    (hS_lim.mul (hid.add hS_lim)).div (tendsto_const_nhds.add hid) (by norm_num)
  have hval : signalSublimitA 1 ((1 - s₀) / s₀) Z *
      (0 + signalSublimitA 1 ((1 - s₀) / s₀) Z) / (1 + 0) =
      consumerSublimitA 1 ((1 - s₀) / s₀) Z := by
    rw [consumerSublimitA_apply, zero_add, add_zero, div_one, sq]
  rwa [hval] at hlim

end Papers.arxiv_2606_17891
