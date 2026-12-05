module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Abbas Jaber Al Furaiji, Ghorbanali
   Haghighatdoost, Mustafa Bazghandi, "Similarity Solutions for the Flux limited Keller Segel
   System with Time Varying Chemical Decay Rate", arXiv:2605.21394 (arXiv:2605.21394v2),
   https://arxiv.org/abs/2605.21394. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21394.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lie Symmetry Determining Equations for the Flux-Limited Keller--Segel System

Complete jet-space derivation of the Lie point symmetry determining equations and classifying
relation for the `(1+1)`-dimensional flux-limited Keller--Segel system with logistic cell growth
and time-varying chemical degradation rate `κ(t)`, formalizing Section 3 of Al-Furaiji,
Haghighatdoost, and Bazghandi (`arXiv:2605.21394v2`) under standard Lean axioms:

- Exact second-prolongation action formulas `prolong2Action_flksJet2_zero` and
  `prolong2Action_flksJet2_one` on `Manifold.SystemJet2 2 2`, together with the explicit symmetric
  solution 2-jet constructor `mkSolutionSymmJet2` eliminating leading time derivatives `u_t, v_t`;
- Projectability of every smooth point symmetry (`ξ = ξ(t)` independent of `x, u, v` and
  `ζ = ζ(x, t)` independent of `u, v`), uncoupling (`η_v = 0`, `φ_u = 0`), and affine fiber
  dependence `η = A(x, t) u + B(x, t)`, `φ = C(x, t) v + E(x, t)`;
- Exact corrected determining equations for `(ζ, ξ, A, B, C, E)`, chemotactic flux restrictions
  `C = ζ_x` and `ξ_t = ζ_x`, the classifying relation `c₁ κ'(t) = 0`, the homogeneous linear ODE
  `τ g'(t) + κ(t) g(t) = 0`, and sufficiency of the reduced generator ansatz;
- Genuine vector-field counterexamples on `Manifold.SmoothSystemPdeVectorField 2 2` refuting the
  typographical formulas in the unsimplified intermediate list of Section 3.4 while confirming all
  downstream simplified equations.

## Main declarations

- `Papers.arxiv_2605_21394.prolong2Action_flksJet2_zero`,
  `Papers.arxiv_2605_21394.prolong2Action_flksJet2_one`,
  `Papers.arxiv_2605_21394.mkSolutionSymmJet2`,
  `Papers.arxiv_2605_21394.prolong2Action_mkSolutionSymmJet2_eq_zero`.
- `Papers.arxiv_2605_21394.xi_one_only_t_of_flks_symmetry`,
  `Papers.arxiv_2605_21394.isProjectable_of_flks_symmetry`,
  `Papers.arxiv_2605_21394.exists_affine_eta_of_flks_symmetry`.
- `Papers.arxiv_2605_21394.affine_determining_system_of_flks_symmetry`,
  `Papers.arxiv_2605_21394.determining_equations_solution`,
  `Papers.arxiv_2605_21394.isSystemPde2SymmetryOn_of_determining`.
- `Papers.arxiv_2605_21394.errataRemainingCounterexampleVF`,
  `Papers.arxiv_2605_21394.errata_det_remaining_counterexample`,
  `Papers.arxiv_2605_21394.errataPosDecayCounterexampleVF`,
  `Papers.arxiv_2605_21394.errata_det_remaining_pos_decay_counterexample`.

## Source correspondence

`Flux-limited_KS_3.tex` (`arXiv:2605.21394v2`):
Section 3.1--3.2 (`\eqref{eq:first-invariance-equation}`, `\eqref{eq:second-invariance-equation}`),
Section 3.3 (elimination of `u_t, v_t` on `{Δ = 0}`),
Section 3.4 (`\eqref{eq:eta-affine}`, `\eqref{eq:phi-affine}`, `\eqref{eq:det-remaining}`,
`\eqref{eq:flux-restrictions}`),
Section 3.5 (`\eqref{eq:general-classifying-relation}`).

## Formalization Notes

In Section 3.4, the unsimplified intermediate display `\eqref{eq:det-remaining}` contains sign/term
misprints in four intermediate lines: line 2 prints `ζ_t - 2 D A_x = 0` instead of
`ζ_t + 2 D A_x - D ζ_{xx} = 0` (`ζ_t + 2 D A_x = 0` once `ζ_{xx} = 0`); line 4 prints
`A_t - r ξ_t + r A = 0` instead of `A_t - D A_{xx} - r ξ_t + E_{xx} = 0`; line 7 prints
`C_{xx} - τ C_t - ξ κ_t = 0` (missing `-κ(t) ξ_t`); and line 8 prints
`A - C + τ C_t + κ(t) ξ_t = 0` instead of `A - C + ξ_t = 0`. None of these misprints affect
Section 3.5 or Section 4 because `\eqref{eq:flux-restrictions}` and `2 ζ_x - ξ_t = 0` independently
force `ζ_x = ξ_t = C = 0` and `A = B = 0`. Both `errata_det_remaining_counterexample` (on
`X = t ∂_t + (1/2) x ∂_x - u ∂_u` for `κ = 0`) and `errata_det_remaining_pos_decay_counterexample`
(on `X = t ∂_t + (1/2) x ∂_x - (t + 1) u ∂_u - t v ∂_v` for `κ = 1 > 0`) exhibit smooth point
vector fields satisfying `\eqref{eq:second-invariance-equation}` identically on `{Δ = 0}` while
violating the printed lines of `\eqref{eq:det-remaining}`.
-/

public section

open Filter Topology Manifold
open scoped ContDiff

namespace Papers.arxiv_2605_21394

/-! ### Private polynomial, calculus, and jet-projection helpers -/

private lemma eq_zero_of_linear_all {a b : ℝ} (h : ∀ s : ℝ, a * s + b = 0) : a = 0 ∧ b = 0 := by
  have h0 := h 0; have h1 := h 1; exact ⟨by linarith, by linarith⟩

private lemma eq_zero_of_quadratic_all {a b c : ℝ} (h : ∀ s : ℝ, a * s ^ 2 + b * s + c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h0 := h 0; have h1 := h 1; have hm1 := h (-1); exact ⟨by linarith, by linarith, by linarith⟩

private lemma eq_zero_of_ne_zero_continuous {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ s : ℝ, s ≠ 0 → g s = 0) : g 0 = 0 := by
  have ht : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr'
    (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦ (h s (ne_of_gt hs)).symm)))

private lemma fluxLimiterDeriv_three_fourths_ne_one : fluxLimiterDeriv (3 / 4 : ℝ) ≠ 1 := by
  have hs : √(1 + (3 / 4 : ℝ) ^ 2) = 5 / 4 := by
    rw [show (1 : ℝ) + (3 / 4) ^ 2 = (5 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [fluxLimiterDeriv_def, hs]; norm_num

@[simp] private lemma spatialPartial_const_fn (i : Fin 2) (c : ℝ) :
    spatialPartial i (fun _ : Fin 2 → ℝ ↦ c) = 0 :=
  funext fun z ↦ spatialPartial_const i c z

@[simp] private lemma spatialPartial_zero_fn (i : Fin 2) :
    spatialPartial i (0 : (Fin 2 → ℝ) → ℝ) = 0 :=
  funext fun z ↦ spatialPartial_zero i z

private lemma deriv_const_add_mul (a b : ℝ) : deriv (fun s : ℝ ↦ a + s * b) 0 = b := by
  have h := ((hasDerivAt_const (0 : ℝ) a).add ((hasDerivAt_id (0 : ℝ)).mul_const b)).deriv
  dsimp at h; rwa [zero_add, one_mul] at h

private lemma deriv_const_sub_mul (a b : ℝ) : deriv (fun s : ℝ ↦ a - s * b) 0 = -b := by
  have h := ((hasDerivAt_const (0 : ℝ) a).sub ((hasDerivAt_id (0 : ℝ)).mul_const b)).deriv
  dsimp at h; rwa [one_mul, zero_sub] at h

private lemma eq_of_fderiv_line_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : Differentiable ℝ f) (x v : E)
    (h : ∀ s : ℝ, fderiv ℝ f (x + s • v) v = 0) : f (x + v) = f x := by
  have hd : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ f (x + t • v)) 0 s := fun s ↦ by
    have hl : HasDerivAt (fun t : ℝ ↦ x + t • v) v s := by
      simpa using ((hasDerivAt_id s).smul_const v).const_add x
    have hc : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (fderiv ℝ f (x + s • v) v) s :=
      (hf (x + s • v)).hasFDerivAt.comp_hasDerivAt s hl
    simpa [h s] using hc
  simpa using is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) 1 0

private lemma eq_of_sysDepPartial_eq_zero {F : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ}
    (hF : ContDiff ℝ ∞ F) (h : ∀ z w α, sysDepPartial α F z w = 0)
    (z w : Fin 2 → ℝ) : F (z, w) = F (z, 0) := by
  have hd := hF.differentiable (by simp)
  simpa using eq_of_fderiv_line_eq_zero hd (z, (0 : Fin 2 → ℝ)) (0, w) fun s ↦ by
    rw [fderiv_eq_sysIndep_sysDep_sum (hd _)]; simp [h]

private lemma eq_of_sysDepPartial_coord_eq_zero (α : Fin 2) {F : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ}
    (hF : ContDiff ℝ ∞ F) (h : ∀ z w, sysDepPartial α F z w = 0)
    (z w : Fin 2 → ℝ) : F (z, w) = F (z, w - w α • Pi.single α 1) := by
  have hd := hF.differentiable (by simp)
  have hstep := eq_of_fderiv_line_eq_zero hd (z, w - w α • Pi.single α 1)
      (0, w α • Pi.single α 1) fun s ↦ by
    rw [fderiv_eq_sysIndep_sysDep_sum (hd _)]
    fin_cases α <;> (dsimp at h ⊢; simp [Fin.sum_univ_two, h])
  have hw : w - w α • Pi.single α (1 : ℝ) + w α • Pi.single α 1 = w := sub_add_cancel _ _
  simpa [hw] using hstep

private lemma eq_of_spatialPartial_zero_eq_zero {g : (Fin 2 → ℝ) → ℝ}
    (hg : ContDiff ℝ ∞ g) (h : ∀ z, spatialPartial 0 g z = 0)
    (z : Fin 2 → ℝ) : g z = g ![0, z 1] := by
  have hd := hg.differentiable (by simp)
  have hstep := eq_of_fderiv_line_eq_zero hd ![0, z 1] ![z 0, 0] fun s ↦ by
    rw [fderiv_eq_spatialPartial_sum (hd _)]; simp [Fin.sum_univ_two, h]
  have hz : (![0, z 1] : Fin 2 → ℝ) + ![z 0, 0] = z := by ext i; fin_cases i <;> simp
  simpa [hz] using hstep

private lemma eq_of_spatialPartial_one_eq_zero {g : (Fin 2 → ℝ) → ℝ}
    (hg : ContDiff ℝ ∞ g) (h : ∀ z, spatialPartial 1 g z = 0)
    (z : Fin 2 → ℝ) : g z = g ![z 0, 0] := by
  have hd := hg.differentiable (by simp)
  have hstep := eq_of_fderiv_line_eq_zero hd ![z 0, 0] ![0, z 1] fun s ↦ by
    rw [fderiv_eq_spatialPartial_sum (hd _)]; simp [Fin.sum_univ_two, h]
  have hz : (![z 0, 0] : Fin 2 → ℝ) + ![0, z 1] = z := by ext i; fin_cases i <;> simp
  simpa [hz] using hstep

private lemma affine_of_dep_coord (α β : Fin 2) (hne : α ≠ β) {F : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ}
    (hF : ContDiff ℝ ∞ F)
    (hβ : ∀ z w, sysDepPartial β F z w = 0)
    (hαα : ∀ z w, sysDepPartial α (fun q ↦ sysDepPartial α F q.1 q.2) z w = 0)
    (z w : Fin 2 → ℝ) : F (z, w) = sysDepPartial α F z 0 * w α + F (z, 0) := by
  let eα : Fin 2 → ℝ := Pi.single α 1
  have hG := contDiff_sysDepPartial α hF
  have hGc : ∀ s : ℝ, sysDepPartial α F z (s • eα) = sysDepPartial α F z 0 := fun s ↦ by
    have hs := eq_of_sysDepPartial_coord_eq_zero α hG hαα z (s • eα)
    have h0 : s • eα - (s • eα) α • eα = 0 := by ext i; simp [eα]
    simpa [eα, h0] using hs
  have hd := hF.differentiable (by simp)
  let H : ℝ → ℝ := (fun s ↦ F (z, s • eα)) - fun s ↦ sysDepPartial α F z 0 * s
  have hHd : ∀ s : ℝ, HasDerivAt H 0 s := fun s ↦ by
    have hl : HasDerivAt (fun t : ℝ ↦ (z, t • eα)) (0, eα) s :=
      (hasDerivAt_const s z).prodMk (by simpa using (hasDerivAt_id s).smul_const eα)
    have hf1 : HasDerivAt (fun t : ℝ ↦ F (z, t • eα)) (sysDepPartial α F z (s • eα)) s := by
      rw [sysDepPartial_eq_fderiv α (hd _)]
      exact (hd (z, s • eα)).hasFDerivAt.comp_hasDerivAt s hl
    have hf2 : HasDerivAt (fun t : ℝ ↦ sysDepPartial α F z 0 * t) (sysDepPartial α F z 0) s := by
      simpa using (hasDerivAt_id s).const_mul (sysDepPartial α F z 0)
    simpa [hGc s] using hf1.sub hf2
  have h0 := is_const_of_deriv_eq_zero (fun s ↦ (hHd s).differentiableAt)
    (fun s ↦ (hHd s).deriv) (w α) 0
  have hw_proj : w - w β • Pi.single β 1 = w α • eα := by
    ext i; fin_cases α <;> fin_cases β
    · exact (hne rfl).elim
    · fin_cases i <;> simp [eα]
    · fin_cases i <;> simp [eα]
    · exact (hne rfl).elim
  simp only [H, Pi.sub_apply, zero_smul, mul_zero, sub_zero] at h0
  rw [eq_of_sysDepPartial_coord_eq_zero β hF hβ z w, hw_proj]
  linarith

private lemma spatialPartial_one_time_fn {g : ℝ → ℝ} (z : Fin 2 → ℝ) :
    spatialPartial 1 (fun y : Fin 2 → ℝ ↦ g (y 1)) z = deriv g (z 1) := by
  rw [spatialPartial_def]
  have he : (fun s : ℝ ↦ (fun y : Fin 2 → ℝ ↦ g (y 1)) (z + s • Pi.single 1 (1 : ℝ))) =
      fun s ↦ g (z 1 + s) := by funext s; simp
  rw [he, deriv_comp_const_add g (z 1) 0, add_zero]

section JetProjections
open ContinuousLinearMap (fst snd proj)

private noncomputable def πZ (i : Fin 2) : SystemJet2 2 2 →L[ℝ] ℝ :=
  (proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp (fst ℝ (Fin 2 → ℝ) _)

private noncomputable def πW (α : Fin 2) : SystemJet2 2 2 →L[ℝ] ℝ :=
  (proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) α).comp
    ((fst ℝ (Fin 2 → ℝ) _).comp (snd ℝ (Fin 2 → ℝ) _))

private noncomputable def πW1 (α i : Fin 2) : SystemJet2 2 2 →L[ℝ] ℝ :=
  (proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
    ((proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin 2 → ℝ) α).comp
      ((fst ℝ (Fin 2 → Fin 2 → ℝ) _).comp ((snd ℝ (Fin 2 → ℝ) _).comp (snd ℝ (Fin 2 → ℝ) _))))

private noncomputable def πW2 (α i j : Fin 2) : SystemJet2 2 2 →L[ℝ] ℝ :=
  (proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).comp
    ((proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin 2 → ℝ) i).comp
      ((proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin 2 → Fin 2 → ℝ) α).comp
        (((snd ℝ (Fin 2 → Fin 2 → ℝ) _).comp (snd ℝ (Fin 2 → ℝ) _)).comp (snd ℝ (Fin 2 → ℝ) _))))

end JetProjections

/-! ### 1. Infinitesimal invariance equations and elimination of leading time derivatives -/

/-- Exact formula for the second-prolongation action of `X` on the cell-density component of
`flksJet2 D τ r K κ`. -/
theorem prolong2Action_flksJet2_zero (X : SystemPdeVectorField 2 2)
    (D τ r K : ℝ) (κ : ℝ → ℝ) (J : SystemJet2 2 2) :
    X.prolong2Action (fun J' ↦ flksJet2 D τ r K κ J' 0) J =
      X.prolong1 J.1 J.2.1 J.2.2.1 0 1 - D * X.prolong2 J.1 J.2.1 J.2.2.1 J.2.2.2 0 0 0 +
        fluxLimiter (J.2.2.1 1 0) * X.prolong1 J.1 J.2.1 J.2.2.1 0 0 +
        fluxLimiterDeriv (J.2.2.1 1 0) * J.2.2.1 0 0 * X.prolong1 J.1 J.2.1 J.2.2.1 1 0 +
        fluxLimiterDeriv (J.2.2.1 1 0) * J.2.2.2 1 0 0 * X.eta J.1 J.2.1 0 +
        J.2.1 0 * fluxLimiterDeriv2 (J.2.2.1 1 0) * J.2.2.2 1 0 0 *
          X.prolong1 J.1 J.2.1 J.2.2.1 1 0 +
        J.2.1 0 * fluxLimiterDeriv (J.2.2.1 1 0) * X.prolong2 J.1 J.2.1 J.2.2.1 J.2.2.2 1 0 0 -
        r * X.eta J.1 J.2.1 0 + 2 * r / K * J.2.1 0 * X.eta J.1 J.2.1 0 := by
  have hF := (hasDerivAt_fluxLimiter (J.2.2.1 1 0)).comp_hasFDerivAt J (πW1 1 0).hasFDerivAt
  have hFd := (hasDerivAt_fluxLimiterDeriv (J.2.2.1 1 0)).comp_hasFDerivAt J (πW1 1 0).hasFDerivAt
  have ht1 := (πW1 0 1).hasFDerivAt (x := J) |>.sub ((πW2 0 0 0).hasFDerivAt.const_mul D)
  have ht2 := hF.mul (πW1 0 0).hasFDerivAt
  have ht3 := ((πW 0).hasFDerivAt.mul hFd).mul (πW2 1 0 0).hasFDerivAt
  have hlog : HasDerivAt (fun u : ℝ ↦ r * u * (1 - u / K)) (r - 2 * r / K * J.2.1 0) (J.2.1 0) := by
    convert ((hasDerivAt_id (J.2.1 0)).const_mul r).mul
      ((hasDerivAt_const (J.2.1 0) (1 : ℝ)).sub ((hasDerivAt_id (J.2.1 0)).div_const K)) using 1
    · funext u; simp
    · dsimp; ring
  have hall : HasFDerivAt (fun J' ↦ flksJet2 D τ r K κ J' 0) _ J :=
    (((ht1.add ht2).add ht3).sub
      (hlog.comp_hasFDerivAt J (πW 0).hasFDerivAt)).congr_of_eventuallyEq
      (Eventually.of_forall fun J' ↦ by simp [flksJet2_zero_apply, πW, πW1, πW2])
  rw [SystemPdeVectorField.prolong2Action_def, hall.fderiv]
  simp only [FunLike.coe_sub, FunLike.coe_add, Pi.sub_apply, Pi.add_apply, Function.comp_apply,
    Pi.mul_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, πW, πW1, πW2,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd']
  ring

/-- Exact formula for the second-prolongation action of `X` on the chemoattractant component of
`flksJet2 D τ r K κ` when `κ` is differentiable at `t = J.1 1`. -/
theorem prolong2Action_flksJet2_one (X : SystemPdeVectorField 2 2)
    (D τ r K : ℝ) {κ : ℝ → ℝ} (J : SystemJet2 2 2) (hκ : DifferentiableAt ℝ κ (J.1 1)) :
    X.prolong2Action (fun J' ↦ flksJet2 D τ r K κ J' 1) J =
      τ * X.prolong1 J.1 J.2.1 J.2.2.1 1 1 - X.prolong2 J.1 J.2.1 J.2.2.1 J.2.2.2 1 0 0 +
        κ (J.1 1) * X.eta J.1 J.2.1 1 + X.xi J.1 J.2.1 1 * deriv κ (J.1 1) * J.2.1 1 -
        X.eta J.1 J.2.1 0 := by
  have hall : HasFDerivAt (fun J' ↦ flksJet2 D τ r K κ J' 1) _ J :=
    (((((πW1 1 1).hasFDerivAt (x := J)).const_mul τ).sub (πW2 1 0 0).hasFDerivAt).add
      ((hκ.hasDerivAt.comp_hasFDerivAt J (πZ 1).hasFDerivAt).mul (πW 1).hasFDerivAt) |>.sub
      (πW 0).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun J' ↦ by simp [flksJet2_one_apply, πZ, πW, πW1, πW2])
  rw [SystemPdeVectorField.prolong2Action_def, hall.fderiv]
  simp only [FunLike.coe_sub, FunLike.coe_add, Pi.sub_apply, Pi.add_apply, Function.comp_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, πZ, πW, πW1, πW2,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd']
  ring

/-- Eliminated leading cell-density time derivative `u_t` on the FLKS solution locus. -/
noncomputable def flksSolUt (D r K : ℝ) (w : Fin 2 → ℝ) (ux vx uxx vxx : ℝ) : ℝ :=
  D * uxx - fluxLimiter vx * ux - w 0 * fluxLimiterDeriv vx * vxx + r * w 0 * (1 - w 0 / K)

/-- Eliminated leading chemoattractant time derivative `v_t` on the FLKS solution locus. -/
noncomputable def flksSolVt (τ : ℝ) (κ : ℝ → ℝ) (z w : Fin 2 → ℝ) (vxx : ℝ) : ℝ :=
  (vxx - κ (z 1) * w 1 + w 0) / τ

/-- First-order jet array assigning `u_x, v_x` freely and eliminating `u_t, v_t` on `{Δ = 0}`. -/
noncomputable def mkSolW1 (D τ r K : ℝ) (κ : ℝ → ℝ) (z w : Fin 2 → ℝ)
    (ux vx uxx vxx : ℝ) : Fin 2 → Fin 2 → ℝ :=
  fun α i ↦ if α = 0 then (if i = 0 then ux else flksSolUt D r K w ux vx uxx vxx)
    else (if i = 0 then vx else flksSolVt τ κ z w vxx)

/-- Symmetric second-order jet array constructed from `(u_{xx}, v_{xx}, u_{xt}, v_{xt}, u_{tt},
v_{tt})`. -/
def mkSymmW2 (uxx vxx uxt vxt utt vtt : ℝ) : Fin 2 → Fin 2 → Fin 2 → ℝ :=
  fun α i j ↦
    if α = 0 then (if i = 0 then (if j = 0 then uxx else uxt) else (if j = 0 then uxt else utt))
    else (if i = 0 then (if j = 0 then vxx else vxt) else (if j = 0 then vxt else vtt))

/-- Explicit symmetric 2-jet on `{flksJet2 = 0}` parameterized by `(z, w)` and unconstrained
spatial/mixed derivatives `(u_x, v_x, u_{xx}, v_{xx}, u_{xt}, v_{xt}, u_{tt}, v_{tt})`. -/
noncomputable def mkSolutionSymmJet2 (D τ r K : ℝ) (κ : ℝ → ℝ)
    (z w : Fin 2 → ℝ) (ux vx uxx vxx uxt vxt utt vtt : ℝ) : SystemJet2 2 2 :=
  (z, w, mkSolW1 D τ r K κ z w ux vx uxx vxx, mkSymmW2 uxx vxx uxt vxt utt vtt)

/-- Every `mkSymmW2` second-order jet array satisfies Hessian symmetry `IsSymmSysJet2`. -/
lemma isSymmSysJet2_mkSymmW2 (uxx vxx uxt vxt utt vtt : ℝ) :
    IsSymmSysJet2 (mkSymmW2 uxx vxx uxt vxt utt vtt) := by
  rw [isSymmSysJet2_iff]; intro α i j; fin_cases α <;> fin_cases i <;> fin_cases j <;> rfl

/-- `mkSolutionSymmJet2` has a symmetric second-order jet component. -/
lemma isSymmSysJet2_mkSolutionSymmJet2 (D τ r K : ℝ) (κ : ℝ → ℝ)
    (z w : Fin 2 → ℝ) (ux vx uxx vxx uxt vxt utt vtt : ℝ) :
    IsSymmSysJet2 (mkSolutionSymmJet2 D τ r K κ z w ux vx uxx vxx uxt vxt utt vtt).2.2.2 :=
  isSymmSysJet2_mkSymmW2 uxx vxx uxt vxt utt vtt

/-- When `τ ≠ 0`, `mkSolutionSymmJet2` lies on the FLKS solution locus `{flksJet2 = 0}`. -/
theorem flksJet2_mkSolutionSymmJet2 {D τ r K : ℝ} (hτ : τ ≠ 0) (κ : ℝ → ℝ)
    (z w : Fin 2 → ℝ) (ux vx uxx vxx uxt vxt utt vtt : ℝ) :
    flksJet2 D τ r K κ (mkSolutionSymmJet2 D τ r K κ z w ux vx uxx vxx uxt vxt utt vtt) = 0 := by
  rw [flksJet2_eq_zero_iff]
  refine ⟨?_, ?_⟩
  · simp only [flksJet2_zero_apply, mkSolutionSymmJet2, mkSolW1, mkSymmW2, flksSolUt,
      Fin.isValue, ↓reduceIte, one_ne_zero]; ring
  · simp only [flksJet2_one_apply, mkSolutionSymmJet2, mkSolW1, mkSymmW2, flksSolVt,
      Fin.isValue, one_ne_zero, ↓reduceIte]; field_simp [hτ]; ring

/-- Master algebraic determining identity: if `X` is an on-shell Lie point symmetry of
`flksJet2 D τ r K κ` on `Set.univ` and `τ ≠ 0`, then `X.prolong2Action` annihilates both PDE
components at `mkSolutionSymmJet2` for all unconstrained jet coordinates. -/
theorem prolong2Action_mkSolutionSymmJet2_eq_zero {X : SystemPdeVectorField 2 2}
    {D τ r K : ℝ} (hτ : τ ≠ 0) {κ : ℝ → ℝ}
    (hsym : IsSystemPde2SymmetryOn Set.univ X (flksJet2 D τ r K κ))
    (z w : Fin 2 → ℝ) (ux vx uxx vxx uxt vxt utt vtt : ℝ) (a : Fin 2) :
    X.prolong2Action (fun J ↦ flksJet2 D τ r K κ J a)
      (mkSolutionSymmJet2 D τ r K κ z w ux vx uxx vxx uxt vxt utt vtt) = 0 := by
  rw [isSystemPde2SymmetryOn_iff_symmSysJet2] at hsym
  exact hsym z w (mkSolW1 D τ r K κ z w ux vx uxx vxx) (mkSymmW2 uxx vxx uxt vxt utt vtt)
    (Set.mem_univ _) (isSymmSysJet2_mkSymmW2 ..) (flksJet2_mkSolutionSymmJet2 hτ ..) a

/-! ### 2. Projectability of smooth point symmetries -/

private lemma fderiv_sj1_dirs {z w : Fin 2 → ℝ} {w₁ : Fin 2 → Fin 2 → ℝ}
    {B : SystemJet1 2 2 → ℝ} (hB : DifferentiableAt ℝ B (z, w, w₁)) :
    (∀ i : Fin 2, fderiv ℝ B (z, w, w₁) (Pi.single i 1, 0, 0) =
      deriv (fun s : ℝ ↦ B (z + s • Pi.single i 1, w, w₁)) 0) ∧
    (∀ β : Fin 2, fderiv ℝ B (z, w, w₁) (0, Pi.single β 1, 0) =
      deriv (fun s : ℝ ↦ B (z, w + s • Pi.single β 1, w₁)) 0) ∧
    (∀ δw₁ : Fin 2 → Fin 2 → ℝ, fderiv ℝ B (z, w, w₁) (0, 0, δw₁) =
      deriv (fun s : ℝ ↦ B (z, w, w₁ + s • δw₁)) 0) := by
  refine ⟨fun i ↦ ?_, fun β ↦ ?_, fun δw₁ ↦ ?_⟩
  · have hl := (hasDerivAt_spatialLine i z).prodMk
      ((hasDerivAt_const (0 : ℝ) w).prodMk (hasDerivAt_const (0 : ℝ) w₁))
    exact (hB.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)).deriv.symm
  · have hl := (hasDerivAt_const (0 : ℝ) z).prodMk
      ((hasDerivAt_spatialLine β w).prodMk (hasDerivAt_const (0 : ℝ) w₁))
    exact (hB.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)).deriv.symm
  · have hw1 : HasDerivAt (fun s : ℝ ↦ w₁ + s • δw₁) δw₁ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const δw₁).const_add w₁
    have hl := (hasDerivAt_const (0 : ℝ) z).prodMk ((hasDerivAt_const (0 : ℝ) w).prodMk hw1)
    exact (hB.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)).deriv.symm

private lemma prolong2_uxt_diff (X : SmoothSystemPdeVectorField 2 2)
    (z w : Fin 2 → ℝ) (w₁ : Fin 2 → Fin 2 → ℝ) :
    X.toVectorField.prolong2 z w w₁ (mkSymmW2 0 0 1 0 0 0) 0 0 0 -
        X.toVectorField.prolong2 z w w₁ (mkSymmW2 0 0 0 0 0 0) 0 0 0 =
      -2 * sysTotalDeriv1 0 (fun q ↦ X.toVectorField.xi q.1 q.2 1) z w w₁ ∧
    X.toVectorField.prolong2 z w w₁ (mkSymmW2 0 0 1 0 0 0) 1 0 0 -
        X.toVectorField.prolong2 z w w₁ (mkSymmW2 0 0 0 0 0 0) 1 0 0 = 0 := by
  have hB0 := (X.isSmooth.contDiff_prolong1 0 0).differentiable (by simp) (z, w, w₁)
  have hB1 := (X.isSmooth.contDiff_prolong1 1 0).differentiable (by simp) (z, w, w₁)
  let δ01 : Fin 2 → Fin 2 → ℝ := Pi.single (0 : Fin 2) (Pi.single (1 : Fin 2) (1 : ℝ))
  have hD0_inv : ∀ F : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ, ∀ s : ℝ,
      sysTotalDeriv1 0 F z w (w₁ + s • δ01) = sysTotalDeriv1 0 F z w w₁ := by
    intro F s; simp only [sysTotalDeriv1_def]; congr 2; funext γ; fin_cases γ <;> simp [δ01]
  refine ⟨?_, ?_⟩
  · rw [SystemPdeVectorField.prolong2_def, SystemPdeVectorField.prolong2_def,
      sysTotalDeriv2_eq_coord 0, sysTotalDeriv2_eq_coord 0]
    simp only [Fin.sum_univ_two, Fin.isValue, mkSymmW2, ↓reduceIte, one_ne_zero, zero_mul,
      one_mul, add_zero, zero_add]
    rw [(fderiv_sj1_dirs hB0).2.2 δ01]
    have hlin : (fun s : ℝ ↦ X.toVectorField.prolong1 z w (w₁ + s • δ01) 0 0) =
        fun s ↦ X.toVectorField.prolong1 z w w₁ 0 0 -
          s * sysTotalDeriv1 0 (fun q ↦ X.toVectorField.xi q.1 q.2 1) z w w₁ := by
      funext s; simp [SystemPdeVectorField.prolong1_def, hD0_inv, Fin.sum_univ_two, δ01]; ring
    rw [hlin, deriv_const_sub_mul]; ring
  · rw [SystemPdeVectorField.prolong2_def, SystemPdeVectorField.prolong2_def,
      sysTotalDeriv2_eq_coord 0, sysTotalDeriv2_eq_coord 0]
    simp only [Fin.sum_univ_two, Fin.isValue, mkSymmW2, one_ne_zero, ↓reduceIte, zero_mul,
      one_mul, add_zero, zero_add]
    rw [(fderiv_sj1_dirs hB1).2.2 δ01]
    have hconst : (fun s : ℝ ↦ X.toVectorField.prolong1 z w (w₁ + s • δ01) 1 0) =
        fun _ ↦ X.toVectorField.prolong1 z w w₁ 1 0 := by
      funext s; simp [SystemPdeVectorField.prolong1_def, hD0_inv, Fin.sum_univ_two, δ01]
    rw [hconst, deriv_const]; ring

/-- For any smooth point symmetry `X` of `flksJet2 D τ r K κ` with `0 < D` and `0 < τ`, the
time-component `ξ = X.xi · · 1` satisfies `ξ_x = 0`, `ξ_u = 0`, and `ξ_v = 0`. -/
theorem xi_one_partials_eq_zero_of_flks_symmetry {X : SmoothSystemPdeVectorField 2 2}
    {D τ r K : ℝ} (hD : 0 < D) (hτ : 0 < τ) {κ : ℝ → ℝ}
    (hsym : IsSystemPde2SymmetryOn Set.univ X.toVectorField (flksJet2 D τ r K κ))
    (z w : Fin 2 → ℝ) :
    sysIndepPartial 0 (fun q ↦ X.toVectorField.xi q.1 q.2 1) z w = 0 ∧
      sysDepPartial 0 (fun q ↦ X.toVectorField.xi q.1 q.2 1) z w = 0 ∧
      sysDepPartial 1 (fun q ↦ X.toVectorField.xi q.1 q.2 1) z w = 0 := by
  have hD0 : ∀ ux vx : ℝ, sysTotalDeriv1 0 (fun q ↦ X.toVectorField.xi q.1 q.2 1) z w
      (mkSolW1 D τ r K κ z w ux vx 0 0) = 0 := fun ux vx ↦ by
    have h1 := prolong2Action_mkSolutionSymmJet2_eq_zero hτ.ne' hsym z w ux vx 0 0 1 0 0 0 0
    have h0 := prolong2Action_mkSolutionSymmJet2_eq_zero hτ.ne' hsym z w ux vx 0 0 0 0 0 0 0
    rw [prolong2Action_flksJet2_zero] at h1 h0
    simp only [mkSolutionSymmJet2] at h1 h0
    have hmk : ∀ uxt : ℝ, mkSymmW2 0 0 uxt 0 0 0 1 0 0 = 0 := fun _ ↦ rfl
    simp only [hmk] at h1 h0
    rcases prolong2_uxt_diff X z w (mkSolW1 D τ r K κ z w ux vx 0 0) with ⟨hp0, hp1⟩
    have hdiff : D * (X.toVectorField.prolong2 z w (mkSolW1 D τ r K κ z w ux vx 0 0)
        (mkSymmW2 0 0 1 0 0 0) 0 0 0 -
        X.toVectorField.prolong2 z w (mkSolW1 D τ r K κ z w ux vx 0 0)
        (mkSymmW2 0 0 0 0 0 0) 0 0 0) -
        w 0 * fluxLimiterDeriv ((mkSolW1 D τ r K κ z w ux vx 0 0) 1 0) *
        (X.toVectorField.prolong2 z w (mkSolW1 D τ r K κ z w ux vx 0 0)
        (mkSymmW2 0 0 1 0 0 0) 1 0 0 -
        X.toVectorField.prolong2 z w (mkSolW1 D τ r K κ z w ux vx 0 0)
        (mkSymmW2 0 0 0 0 0 0) 1 0 0) = 0 := by linarith
    rw [hp0, hp1, mul_zero, sub_zero] at hdiff; nlinarith [hD]
  have hexp : ∀ ux vx : ℝ,
      sysIndepPartial 0 (fun q ↦ X.toVectorField.xi q.1 q.2 1) z w +
        ux * sysDepPartial 0 (fun q ↦ X.toVectorField.xi q.1 q.2 1) z w +
        vx * sysDepPartial 1 (fun q ↦ X.toVectorField.xi q.1 q.2 1) z w = 0 := fun ux vx ↦ by
    have h := hD0 ux vx
    rw [sysTotalDeriv1_eq_coord 0
      ((X.isSmooth.contDiff_xi_coord 1).differentiable (by simp) (z, w))] at h
    simpa [Fin.sum_univ_two, mkSolW1, add_assoc] using h
  have h00 := hexp 0 0; have h10 := hexp 1 0; have h01 := hexp 0 1
  exact ⟨by linarith, by linarith, by linarith⟩

/-- For any smooth point symmetry `X` of `flksJet2 D τ r K κ` (`0 < D`, `0 < τ`), `ξ` depends only
on the time coordinate `t = z 1`. -/
theorem xi_one_only_t_of_flks_symmetry {X : SmoothSystemPdeVectorField 2 2}
    {D τ r K : ℝ} (hD : 0 < D) (hτ : 0 < τ) {κ : ℝ → ℝ}
    (hsym : IsSystemPde2SymmetryOn Set.univ X.toVectorField (flksJet2 D τ r K κ))
    (z w : Fin 2 → ℝ) :
    X.toVectorField.xi z w 1 = X.toVectorField.xi ![0, z 1] 0 1 := by
  have hsm := X.isSmooth.contDiff_xi_coord 1
  have hw0 := eq_of_sysDepPartial_eq_zero hsm (fun z' w' α ↦ by
    rcases xi_one_partials_eq_zero_of_flks_symmetry hD hτ hsym z' w' with ⟨_, hu, hv⟩
    fin_cases α <;> assumption) z w
  dsimp at hw0; rw [hw0]
  exact eq_of_spatialPartial_zero_eq_zero (hsm.comp (contDiff_id.prodMk contDiff_const))
    (fun y ↦ by simpa [sysIndepPartial_def, spatialPartial_def] using
      (xi_one_partials_eq_zero_of_flks_symmetry hD hτ hsym y 0).1) z

private lemma prolong2_one_vxx_diff_of_xi_one_t (X : SmoothSystemPdeVectorField 2 2)
    {ξ₀ : ℝ → ℝ} (hξ : ∀ z w, X.toVectorField.xi z w 1 = ξ₀ (z 1))
    (z w : Fin 2 → ℝ) (w₁a w₁b : Fin 2 → Fin 2 → ℝ) (ux vx : ℝ)
    (ha0 : w₁a 0 0 = ux) (ha1 : w₁a 1 0 = vx) (hb0 : w₁b 0 0 = ux) (hb1 : w₁b 1 0 = vx) :
    X.toVectorField.prolong2 z w w₁a (mkSymmW2 0 1 0 0 0 0) 1 0 0 -
        X.toVectorField.prolong2 z w w₁b (mkSymmW2 0 0 0 0 0 0) 1 0 0 =
      sysDepPartial 1 (fun q ↦ X.toVectorField.eta q.1 q.2 1) z w -
        2 * sysIndepPartial 0 (fun q ↦ X.toVectorField.xi q.1 q.2 0) z w -
        2 * ux * sysDepPartial 0 (fun q ↦ X.toVectorField.xi q.1 q.2 0) z w -
        3 * vx * sysDepPartial 1 (fun q ↦ X.toVectorField.xi q.1 q.2 0) z w := by
  have hD0_xi1 : ∀ z' w' w₁', sysTotalDeriv1 0 (fun q ↦ X.toVectorField.xi q.1 q.2 1) z' w' w₁' =
      0 := fun z' w' w₁' ↦ by
    rw [sysTotalDeriv1_eq_coord 0
      ((X.isSmooth.contDiff_xi_coord 1).differentiable (by simp) (z', w')),
      show (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ X.toVectorField.xi q.1 q.2 1) =
        fun q ↦ ξ₀ (q.1 1) from funext fun q ↦ hξ q.1 q.2]
    simp [sysIndepPartial_def, sysDepPartial_def]
  let B : SystemJet1 2 2 → ℝ := fun r ↦ X.toVectorField.prolong1 r.1 r.2.1 r.2.2 1 0
  have hB_form : ∀ z' w' (w₁' : Fin 2 → Fin 2 → ℝ), X.toVectorField.prolong1 z' w' w₁' 1 0 =
      sysIndepPartial 0 (fun q ↦ X.toVectorField.eta q.1 q.2 1) z' w' +
        w₁' 0 0 * sysDepPartial 0 (fun q ↦ X.toVectorField.eta q.1 q.2 1) z' w' +
        w₁' 1 0 * sysDepPartial 1 (fun q ↦ X.toVectorField.eta q.1 q.2 1) z' w' -
        w₁' 1 0 * (sysIndepPartial 0 (fun q ↦ X.toVectorField.xi q.1 q.2 0) z' w' +
          w₁' 0 0 * sysDepPartial 0 (fun q ↦ X.toVectorField.xi q.1 q.2 0) z' w' +
          w₁' 1 0 * sysDepPartial 1 (fun q ↦ X.toVectorField.xi q.1 q.2 0) z' w') := by
    intro z' w' w₁'
    rw [SystemPdeVectorField.prolong1_def, sysTotalDeriv1_eq_coord 0
      ((X.isSmooth.contDiff_eta_coord 1).differentiable (by simp) (z', w'))]
    simp only [Fin.sum_univ_two, Fin.isValue, hD0_xi1, mul_zero, add_zero,
      sysTotalDeriv1_eq_coord 0
        ((X.isSmooth.contDiff_xi_coord 0).differentiable (by simp) (z', w'))]; ring
  have hBa := (X.isSmooth.contDiff_prolong1 1 0).differentiable (by simp) (z, w, w₁a)
  have hBb := (X.isSmooth.contDiff_prolong1 1 0).differentiable (by simp) (z, w, w₁b)
  have hz_eq : fderiv ℝ B (z, w, w₁a) (Pi.single 0 1, 0, 0) =
      fderiv ℝ B (z, w, w₁b) (Pi.single 0 1, 0, 0) := by
    rw [(fderiv_sj1_dirs hBa).1 0, (fderiv_sj1_dirs hBb).1 0]
    congr 1; funext s; dsimp [B]; simp only [hB_form, ha0, ha1, hb0, hb1]
  have hw_eq : ∀ β : Fin 2, fderiv ℝ B (z, w, w₁a) (0, Pi.single β 1, 0) =
      fderiv ℝ B (z, w, w₁b) (0, Pi.single β 1, 0) := fun β ↦ by
    rw [(fderiv_sj1_dirs hBa).2.1 β, (fderiv_sj1_dirs hBb).2.1 β]
    congr 1; funext s; dsimp [B]; simp only [hB_form, ha0, ha1, hb0, hb1]
  let δ10 : Fin 2 → Fin 2 → ℝ := Pi.single (1 : Fin 2) (Pi.single (0 : Fin 2) (1 : ℝ))
  rw [SystemPdeVectorField.prolong2_def, SystemPdeVectorField.prolong2_def]
  change (sysTotalDeriv2 0 B z w w₁a _ - _) - (sysTotalDeriv2 0 B z w w₁b _ - _) = _
  rw [sysTotalDeriv2_eq_coord 0, sysTotalDeriv2_eq_coord 0]
  simp only [Fin.sum_univ_two, Fin.isValue, hz_eq, hw_eq, ha0, hb0, ha1, hb1, mkSymmW2,
    one_ne_zero, ↓reduceIte, zero_mul, one_mul, add_zero, zero_add, hD0_xi1]
  rw [(fderiv_sj1_dirs hBa).2.2 δ10,
    sysTotalDeriv1_eq_coord 0 ((X.isSmooth.contDiff_xi_coord 0).differentiable (by simp) (z, w))]
  simp only [Fin.sum_univ_two, ha0, ha1]
  have hcurve : (fun s : ℝ ↦ B (z, w, w₁a + s • δ10)) =
      fun s ↦ (sysIndepPartial 0 (fun q ↦ X.toVectorField.eta q.1 q.2 1) z w +
        ux * sysDepPartial 0 (fun q ↦ X.toVectorField.eta q.1 q.2 1) z w +
        (vx + s) * sysDepPartial 1 (fun q ↦ X.toVectorField.eta q.1 q.2 1) z w) -
        (vx + s) * ((sysIndepPartial 0 (fun q ↦ X.toVectorField.xi q.1 q.2 0) z w +
          ux * sysDepPartial 0 (fun q ↦ X.toVectorField.xi q.1 q.2 0) z w) +
          (vx + s) * sysDepPartial 1 (fun q ↦ X.toVectorField.xi q.1 q.2 0) z w) := by
    funext s; dsimp [B]; simp [hB_form, δ10, ha0, ha1]
  have hvxs : HasDerivAt (fun s : ℝ ↦ vx + s) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add vx
  have hd : deriv (fun s : ℝ ↦ (sysIndepPartial 0 (fun q ↦ X.toVectorField.eta q.1 q.2 1) z w +
        ux * sysDepPartial 0 (fun q ↦ X.toVectorField.eta q.1 q.2 1) z w +
        (vx + s) * sysDepPartial 1 (fun q ↦ X.toVectorField.eta q.1 q.2 1) z w) -
        (vx + s) * ((sysIndepPartial 0 (fun q ↦ X.toVectorField.xi q.1 q.2 0) z w +
          ux * sysDepPartial 0 (fun q ↦ X.toVectorField.xi q.1 q.2 0) z w) +
          (vx + s) * sysDepPartial 1 (fun q ↦ X.toVectorField.xi q.1 q.2 0) z w)) 0 = _ :=
    (((hasDerivAt_const (0 : ℝ) _).add (hvxs.mul_const _)).sub
      (hvxs.mul ((hasDerivAt_const (0 : ℝ) _).add (hvxs.mul_const _)))).deriv
  dsimp at hd; rw [hcurve, hd]; ring

private lemma delta1_vxx_coeff_eq_zero {X : SmoothSystemPdeVectorField 2 2}
    {D τ r K : ℝ} (hD : 0 < D) (hτ : 0 < τ) {κ : ℝ → ℝ} (hκ : Differentiable ℝ κ)
    (hsym : IsSystemPde2SymmetryOn Set.univ X.toVectorField (flksJet2 D τ r K κ))
    (z w : Fin 2 → ℝ) (ux vx : ℝ) :
    -τ * w 0 * fluxLimiterDeriv vx *
        (sysDepPartial 0 (fun q ↦ X.toVectorField.eta q.1 q.2 1) z w -
          vx * sysDepPartial 0 (fun q ↦ X.toVectorField.xi q.1 q.2 0) z w) +
      (2 * sysIndepPartial 0 (fun q ↦ X.toVectorField.xi q.1 q.2 0) z w -
        sysIndepPartial 1 (fun q ↦ X.toVectorField.xi q.1 q.2 1) z w) +
      2 * ux * sysDepPartial 0 (fun q ↦ X.toVectorField.xi q.1 q.2 0) z w +
      2 * vx * sysDepPartial 1 (fun q ↦ X.toVectorField.xi q.1 q.2 0) z w = 0 := by
  have h1 := prolong2Action_mkSolutionSymmJet2_eq_zero hτ.ne' hsym z w ux vx 0 1 0 0 0 0 1
  have h0 := prolong2Action_mkSolutionSymmJet2_eq_zero hτ.ne' hsym z w ux vx 0 0 0 0 0 0 1
  rw [prolong2Action_flksJet2_one _ _ _ _ _ _ (hκ (z 1))] at h1 h0
  simp only [mkSolutionSymmJet2] at h1 h0
  let w₁a := mkSolW1 D τ r K κ z w ux vx 0 1
  let w₁b := mkSolW1 D τ r K κ z w ux vx 0 0
  have hp2 := prolong2_one_vxx_diff_of_xi_one_t X (ξ₀ := fun t ↦ X.toVectorField.xi ![0, t] 0 1)
    (fun z' w' ↦ xi_one_only_t_of_flks_symmetry hD hτ hsym z' w') z w w₁a w₁b ux vx
    rfl rfl rfl rfl
  rcases xi_one_partials_eq_zero_of_flks_symmetry hD hτ hsym z w with ⟨_, hξu, hξv⟩
  have hp1_eq : ∀ w₁' : Fin 2 → Fin 2 → ℝ, w₁' 1 0 = vx →
      X.toVectorField.prolong1 z w w₁' 1 1 =
        (sysIndepPartial 1 (fun q ↦ X.toVectorField.eta q.1 q.2 1) z w -
          vx * sysIndepPartial 1 (fun q ↦ X.toVectorField.xi q.1 q.2 0) z w) +
        w₁' 0 1 * (sysDepPartial 0 (fun q ↦ X.toVectorField.eta q.1 q.2 1) z w -
          vx * sysDepPartial 0 (fun q ↦ X.toVectorField.xi q.1 q.2 0) z w) +
        w₁' 1 1 * (sysDepPartial 1 (fun q ↦ X.toVectorField.eta q.1 q.2 1) z w -
          vx * sysDepPartial 1 (fun q ↦ X.toVectorField.xi q.1 q.2 0) z w -
          sysIndepPartial 1 (fun q ↦ X.toVectorField.xi q.1 q.2 1) z w) := fun w₁' hvx' ↦ by
    rw [SystemPdeVectorField.prolong1_eq_coord _ 1 1 w₁'
      ((X.isSmooth.contDiff_eta_coord 1).differentiable (by simp) (z, w))
      fun m ↦ (X.isSmooth.contDiff_xi_coord m).differentiable (by simp) (z, w)]
    simp only [Fin.sum_univ_two, Fin.isValue, hvx', hξu, hξv, mul_zero, add_zero]; ring
  have hut_diff : w₁a 0 1 - w₁b 0 1 = -(w 0 * fluxLimiterDeriv vx) := by
    simp only [w₁a, w₁b, mkSolW1, flksSolUt, Fin.isValue, ↓reduceIte, one_ne_zero]; ring
  have hvt_diff : τ * (w₁a 1 1 - w₁b 1 1) = 1 := by
    simp only [w₁a, w₁b, mkSolW1, flksSolVt, Fin.isValue, one_ne_zero, ↓reduceIte]
    field_simp [hτ.ne']; ring
  have hcomb : τ * (X.toVectorField.prolong1 z w w₁a 1 1 -
      X.toVectorField.prolong1 z w w₁b 1 1) -
      (X.toVectorField.prolong2 z w w₁a (mkSymmW2 0 1 0 0 0 0) 1 0 0 -
      X.toVectorField.prolong2 z w w₁b (mkSymmW2 0 0 0 0 0 0) 1 0 0) = 0 := by linarith
  rw [hp2, hp1_eq w₁a rfl, hp1_eq w₁b rfl] at hcomb
  linear_combination hcomb +
    (sysDepPartial 0 (fun q ↦ X.toVectorField.eta q.1 q.2 1) z w -
      vx * sysDepPartial 0 (fun q ↦ X.toVectorField.xi q.1 q.2 0) z w) * (-τ * hut_diff) -
    (sysDepPartial 1 (fun q ↦ X.toVectorField.eta q.1 q.2 1) z w -
      vx * sysDepPartial 1 (fun q ↦ X.toVectorField.xi q.1 q.2 0) z w -
      sysIndepPartial 1 (fun q ↦ X.toVectorField.xi q.1 q.2 1) z w) * hvt_diff

/-- For any smooth point symmetry `X` of `flksJet2 D τ r K κ` (`0 < D`, `0 < τ`, differentiable
`κ`), the spatial component `ζ = X.xi · · 0` is independent of `u` and `v` (`ζ_u = 0`, `ζ_v = 0`).
-/
theorem xi_zero_dep_partials_eq_zero_of_flks_symmetry {X : SmoothSystemPdeVectorField 2 2}
    {D τ r K : ℝ} (hD : 0 < D) (hτ : 0 < τ) {κ : ℝ → ℝ} (hκ : Differentiable ℝ κ)
    (hsym : IsSystemPde2SymmetryOn Set.univ X.toVectorField (flksJet2 D τ r K κ))
    (z w : Fin 2 → ℝ) :
    sysDepPartial 0 (fun q ↦ X.toVectorField.xi q.1 q.2 0) z w = 0 ∧
      sysDepPartial 1 (fun q ↦ X.toVectorField.xi q.1 q.2 0) z w = 0 := by
  have hu : sysDepPartial 0 (fun q ↦ X.toVectorField.xi q.1 q.2 0) z w = 0 := by
    have h1 := delta1_vxx_coeff_eq_zero hD hτ hκ hsym z w 1 0
    have h0 := delta1_vxx_coeff_eq_zero hD hτ hκ hsym z w 0 0
    linarith
  refine ⟨hu, ?_⟩
  have hp1 := delta1_vxx_coeff_eq_zero hD hτ hκ hsym z w 0 1
  have hm1 := delta1_vxx_coeff_eq_zero hD hτ hκ hsym z w 0 (-1)
  simp only [hu, mul_zero, add_zero, fluxLimiterDeriv_neg] at hp1 hm1
  linarith

/-- Projectability theorem: every smooth point symmetry `X` of `flksJet2 D τ r K κ` (`0 < D`,
`0 < τ`, differentiable `κ`) has `ζ = ζ(x, t)` and `ξ = ξ(t)` independent of `(u, v)`. -/
theorem isProjectable_of_flks_symmetry {X : SmoothSystemPdeVectorField 2 2}
    {D τ r K : ℝ} (hD : 0 < D) (hτ : 0 < τ) {κ : ℝ → ℝ} (hκ : Differentiable ℝ κ)
    (hsym : IsSystemPde2SymmetryOn Set.univ X.toVectorField (flksJet2 D τ r K κ))
    (z w : Fin 2 → ℝ) :
    X.toVectorField.xi z w = ![X.toVectorField.xi z 0 0, X.toVectorField.xi ![0, z 1] 0 1] := by
  ext m; fin_cases m
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    exact eq_of_sysDepPartial_eq_zero (X.isSmooth.contDiff_xi_coord 0) (fun z' w' α ↦ by
      rcases xi_zero_dep_partials_eq_zero_of_flks_symmetry hD hτ hκ hsym z' w' with ⟨h0, h1⟩
      fin_cases α <;> assumption) z w
  · exact xi_one_only_t_of_flks_symmetry hD hτ hsym z w

/-! ### 3. Uncoupling (`η_v = 0`, `φ_u = 0`), diffusion balance, and affine fiber structure -/

/-- Uncoupling of `φ` from `u` (`φ_u = 0`) and diffusion balance `2 ζ_x - ξ_t = 0`. -/
theorem eta_one_indep_u_and_diffusion_balance {X : SmoothSystemPdeVectorField 2 2}
    {D τ r K : ℝ} (hD : 0 < D) (hτ : 0 < τ) {κ : ℝ → ℝ} (hκ : Differentiable ℝ κ)
    (hsym : IsSystemPde2SymmetryOn Set.univ X.toVectorField (flksJet2 D τ r K κ))
    (z w : Fin 2 → ℝ) :
    sysDepPartial 0 (fun q ↦ X.toVectorField.eta q.1 q.2 1) z w = 0 ∧
      2 * sysIndepPartial 0 (fun q ↦ X.toVectorField.xi q.1 q.2 0) z w -
        sysIndepPartial 1 (fun q ↦ X.toVectorField.xi q.1 q.2 1) z w = 0 := by
  have hphi_ne : ∀ w' : Fin 2 → ℝ, w' 0 ≠ 0 →
      sysDepPartial 0 (fun q ↦ X.toVectorField.eta q.1 q.2 1) z w' = 0 := fun w' hw' ↦ by
    rcases xi_zero_dep_partials_eq_zero_of_flks_symmetry hD hτ hκ hsym z w' with ⟨hζu, hζv⟩
    have ha := delta1_vxx_coeff_eq_zero hD hτ hκ hsym z w' 0 0
    have hb := delta1_vxx_coeff_eq_zero hD hτ hκ hsym z w' 0 (3 / 4)
    simp only [hζu, hζv, mul_zero, sub_zero, add_zero, fluxLimiterDeriv_zero] at ha hb
    have hdiff : τ * w' 0 * (1 - fluxLimiterDeriv (3 / 4)) *
        sysDepPartial 0 (fun q ↦ X.toVectorField.eta q.1 q.2 1) z w' = 0 := by linarith
    exact (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero (mul_ne_zero hτ.ne' hw')
      (sub_ne_zero.mpr fluxLimiterDeriv_three_fourths_ne_one.symm))
  have hphi : sysDepPartial 0 (fun q ↦ X.toVectorField.eta q.1 q.2 1) z w = 0 := by
    by_cases hw0 : w 0 = 0
    · have hc : Continuous (fun s : ℝ ↦
          sysDepPartial 0 (fun q ↦ X.toVectorField.eta q.1 q.2 1) z ![s, w 1]) := by
        refine (contDiff_sysDepPartial 0 (X.isSmooth.contDiff_eta_coord 1)).continuous.comp
          (continuous_const.prodMk (continuous_pi fun i ↦ ?_))
        fin_cases i
        · exact continuous_id
        · exact continuous_const
      have h0 := eq_zero_of_ne_zero_continuous hc fun s hs ↦ hphi_ne ![s, w 1] hs
      have hweq : (![0, w 1] : Fin 2 → ℝ) = w := by ext i; fin_cases i <;> simp [hw0]
      simpa [hweq] using h0
    · exact hphi_ne w hw0
  refine ⟨hphi, ?_⟩
  rcases xi_zero_dep_partials_eq_zero_of_flks_symmetry hD hτ hκ hsym z w with ⟨hζu, hζv⟩
  have ha := delta1_vxx_coeff_eq_zero hD hτ hκ hsym z w 0 0
  simp only [hphi, hζu, hζv, mul_zero, sub_zero, add_zero] at ha; linarith

private lemma sysTotalDeriv2_zero_sysTotalDeriv1_zero
    {F : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (z w : Fin 2 → ℝ) (w₁ : Fin 2 → Fin 2 → ℝ) (w₂ : Fin 2 → Fin 2 → Fin 2 → ℝ) :
    sysTotalDeriv2 0 (fun r ↦ sysTotalDeriv1 0 F r.1 r.2.1 r.2.2) z w w₁ w₂ =
      sysIndepPartial 0 (fun q ↦ sysIndepPartial 0 F q.1 q.2) z w +
        2 * w₁ 0 0 * sysIndepPartial 0 (fun q ↦ sysDepPartial 0 F q.1 q.2) z w +
        2 * w₁ 1 0 * sysIndepPartial 0 (fun q ↦ sysDepPartial 1 F q.1 q.2) z w +
        w₁ 0 0 ^ 2 * sysDepPartial 0 (fun q ↦ sysDepPartial 0 F q.1 q.2) z w +
        2 * w₁ 0 0 * w₁ 1 0 * sysDepPartial 0 (fun q ↦ sysDepPartial 1 F q.1 q.2) z w +
        w₁ 1 0 ^ 2 * sysDepPartial 1 (fun q ↦ sysDepPartial 1 F q.1 q.2) z w +
        w₂ 0 0 0 * sysDepPartial 0 F z w + w₂ 1 0 0 * sysDepPartial 1 F z w := by
  let Fx : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ := fun q ↦ sysIndepPartial 0 F q.1 q.2
  let Fu : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ := fun q ↦ sysDepPartial 0 F q.1 q.2
  let Fv : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ := fun q ↦ sysDepPartial 1 F q.1 q.2
  have hFx := (contDiff_sysIndepPartial 0 hF).differentiable (by simp) (z, w)
  have hFu := (contDiff_sysDepPartial 0 hF).differentiable (by simp) (z, w)
  have hFv := (contDiff_sysDepPartial 1 hF).differentiable (by simp) (z, w)
  let B : SystemJet1 2 2 → ℝ := fun r ↦
    Fx (r.1, r.2.1) + r.2.2 0 0 * Fu (r.1, r.2.1) + r.2.2 1 0 * Fv (r.1, r.2.1)
  have hBeq : (fun r : SystemJet1 2 2 ↦ sysTotalDeriv1 0 F r.1 r.2.1 r.2.2) = B := funext fun r ↦ by
    rw [sysTotalDeriv1_eq_coord 0 (hF.differentiable (by simp) (r.1, r.2.1))]
    simp [B, Fx, Fu, Fv, Fin.sum_univ_two, add_assoc]
  have hBdiff : DifferentiableAt ℝ B (z, w, w₁) :=
    hBeq ▸ (contDiff_sysTotalDeriv1 0 hF).differentiable (by simp) (z, w, w₁)
  let G : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ := fun q ↦ Fx q + w₁ 0 0 * Fu q + w₁ 1 0 * Fv q
  have hd_z : fderiv ℝ B (z, w, w₁) (Pi.single 0 1, 0, 0) =
      sysIndepPartial 0 Fx z w + w₁ 0 0 * sysIndepPartial 0 Fu z w +
        w₁ 1 0 * sysIndepPartial 0 Fv z w := by
    rw [(fderiv_sj1_dirs hBdiff).1 0]
    dsimp only [B]; rw [← sysIndepPartial_def 0 G z w]
    rw [sysIndepPartial_add 0 (hFx.fun_add (hFu.const_mul _)) (hFv.const_mul _),
      sysIndepPartial_add 0 hFx (hFu.const_mul _), sysIndepPartial_smul, sysIndepPartial_smul]
  have hd_w : ∀ β : Fin 2, fderiv ℝ B (z, w, w₁) (0, Pi.single β 1, 0) =
      sysDepPartial β Fx z w + w₁ 0 0 * sysDepPartial β Fu z w +
        w₁ 1 0 * sysDepPartial β Fv z w := fun β ↦ by
    rw [(fderiv_sj1_dirs hBdiff).2.1 β]
    dsimp only [B]; rw [← sysDepPartial_def β G z w]
    rw [sysDepPartial_add β (hFx.fun_add (hFu.const_mul _)) (hFv.const_mul _),
      sysDepPartial_add β hFx (hFu.const_mul _), sysDepPartial_smul, sysDepPartial_smul]
  have hd_w1 : ∀ β m : Fin 2, fderiv ℝ B (z, w, w₁) (0, 0, Pi.single β (Pi.single m 1)) =
      if m = 0 then (if β = 0 then Fu (z, w) else Fv (z, w)) else 0 := fun β m ↦ by
    let δbm : Fin 2 → Fin 2 → ℝ := Pi.single β (Pi.single m 1)
    rw [(fderiv_sj1_dirs hBdiff).2.2 δbm]
    fin_cases m <;> fin_cases β
    · have he : (fun s : ℝ ↦ B (z, w, w₁ + s • δbm)) = fun s ↦ B (z, w, w₁) + s * Fu (z, w) := by
        funext s; simp [B, δbm]; ring
      rw [he, deriv_const_add_mul]; simp
    · have he : (fun s : ℝ ↦ B (z, w, w₁ + s • δbm)) = fun s ↦ B (z, w, w₁) + s * Fv (z, w) := by
        funext s; simp [B, δbm]; ring
      rw [he, deriv_const_add_mul]; simp
    · have he : (fun s : ℝ ↦ B (z, w, w₁ + s • δbm)) = fun _ ↦ B (z, w, w₁) := by
        funext s; simp [B, δbm]
      rw [he, deriv_const]; simp
    · have he : (fun s : ℝ ↦ B (z, w, w₁ + s • δbm)) = fun _ ↦ B (z, w, w₁) := by
        funext s; simp [B, δbm]
      rw [he, deriv_const]; simp
  rw [hBeq, sysTotalDeriv2_eq_coord 0, hd_z]
  simp only [Fin.sum_univ_two, Fin.isValue, hd_w, hd_w1, ↓reduceIte, one_ne_zero, mul_zero,
    add_zero]
  have hc2F : ContDiffAt ℝ 2 F (z, w) := (hF.of_le (by simp)).contDiffAt
  have h1 := (sysIndepPartial_sysDepPartial_comm 0 0 hc2F).symm
  have h2 := (sysIndepPartial_sysDepPartial_comm 0 1 hc2F).symm
  have h3 := sysDepPartial_comm 1 0 hc2F
  dsimp [Fx, Fu, Fv] at h1 h2 h3 ⊢; rw [h1, h2, h3]; ring

private lemma prolong2_xx_of_flks_proj (X : SmoothSystemPdeVectorField 2 2)
    {ζ₀ : (Fin 2 → ℝ) → ℝ} {ξ₀ : ℝ → ℝ}
    (hproj : ∀ z w, X.toVectorField.xi z w = ![ζ₀ z, ξ₀ (z 1)])
    (z w : Fin 2 → ℝ) (w₁ : Fin 2 → Fin 2 → ℝ) (w₂ : Fin 2 → Fin 2 → Fin 2 → ℝ) (α : Fin 2) :
    X.toVectorField.prolong2 z w w₁ w₂ α 0 0 =
      sysIndepPartial 0
          (fun q ↦ sysIndepPartial 0 (fun s ↦ X.toVectorField.eta s.1 s.2 α) q.1 q.2) z w +
        2 * w₁ 0 0 * sysIndepPartial 0
          (fun q ↦ sysDepPartial 0 (fun s ↦ X.toVectorField.eta s.1 s.2 α) q.1 q.2) z w +
        2 * w₁ 1 0 * sysIndepPartial 0
          (fun q ↦ sysDepPartial 1 (fun s ↦ X.toVectorField.eta s.1 s.2 α) q.1 q.2) z w +
        w₁ 0 0 ^ 2 * sysDepPartial 0
          (fun q ↦ sysDepPartial 0 (fun s ↦ X.toVectorField.eta s.1 s.2 α) q.1 q.2) z w +
        2 * w₁ 0 0 * w₁ 1 0 * sysDepPartial 0
          (fun q ↦ sysDepPartial 1 (fun s ↦ X.toVectorField.eta s.1 s.2 α) q.1 q.2) z w +
        w₁ 1 0 ^ 2 * sysDepPartial 1
          (fun q ↦ sysDepPartial 1 (fun s ↦ X.toVectorField.eta s.1 s.2 α) q.1 q.2) z w +
        w₂ 0 0 0 * sysDepPartial 0 (fun s ↦ X.toVectorField.eta s.1 s.2 α) z w +
        w₂ 1 0 0 * sysDepPartial 1 (fun s ↦ X.toVectorField.eta s.1 s.2 α) z w -
        2 * w₂ α 0 0 * spatialPartial 0 ζ₀ z -
        w₁ α 0 * spatialPartial 0 (spatialPartial 0 ζ₀) z := by
  rw [SystemPdeVectorField.prolong2_of_projectable X.isSmooth hproj,
    sysTotalDeriv2_zero_sysTotalDeriv1_zero (X.isSmooth.contDiff_eta_coord α)]
  have hsp1 : spatialPartial 0 (fun v : Fin 2 → ℝ ↦ (![ζ₀ v, ξ₀ (v 1)] : Fin 2 → ℝ) 1) = 0 :=
    funext fun y ↦ by simp [spatialPartial_def]
  simp only [Fin.sum_univ_two, Fin.isValue, hsp1, Pi.zero_apply, spatialPartial_const_fn, mul_zero,
    add_zero, Matrix.cons_val_zero]; ring

/-- Uncoupling `η_v = 0`, `φ_u = 0` and second-derivative vanishing `η_{uu} = 0`, `φ_{vv} = 0` for
any smooth point symmetry `X` of `flksJet2 D τ r K κ` (`0 < D`, `0 < τ`, differentiable `κ`). -/
theorem uncoupling_and_second_dep_partials_of_flks_symmetry
    {X : SmoothSystemPdeVectorField 2 2}
    {D τ r K : ℝ} (hD : 0 < D) (hτ : 0 < τ) {κ : ℝ → ℝ} (hκ : Differentiable ℝ κ)
    (hsym : IsSystemPde2SymmetryOn Set.univ X.toVectorField (flksJet2 D τ r K κ))
    (z w : Fin 2 → ℝ) :
    sysDepPartial 1 (fun q ↦ X.toVectorField.eta q.1 q.2 0) z w = 0 ∧
      sysDepPartial 0 (fun q ↦ X.toVectorField.eta q.1 q.2 1) z w = 0 ∧
      sysDepPartial 0
        (fun q ↦ sysDepPartial 0 (fun s ↦ X.toVectorField.eta s.1 s.2 0) q.1 q.2) z w = 0 ∧
      sysDepPartial 1
        (fun q ↦ sysDepPartial 1 (fun s ↦ X.toVectorField.eta s.1 s.2 1) q.1 q.2) z w = 0 := by
  let ζ₀ : (Fin 2 → ℝ) → ℝ := fun y ↦ X.toVectorField.xi y 0 0
  let ξ₀ : ℝ → ℝ := fun t ↦ X.toVectorField.xi ![0, t] 0 1
  let η0 : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ := fun s ↦ X.toVectorField.eta s.1 s.2 0
  let η1 : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ := fun s ↦ X.toVectorField.eta s.1 s.2 1
  have hproj : ∀ z' w', X.toVectorField.xi z' w' = ![ζ₀ z', ξ₀ (z' 1)] :=
    fun z' w' ↦ isProjectable_of_flks_symmetry hD hτ hκ hsym z' w'
  have hφu : ∀ z' w', sysDepPartial 0 η1 z' w' = 0 :=
    fun z' w' ↦ (eta_one_indep_u_and_diffusion_balance hD hτ hκ hsym z' w').1
  have hsp_xi1 : ∀ z',
      spatialPartial 1 (fun y : Fin 2 → ℝ ↦ (![ζ₀ y, ξ₀ (y 1)] : Fin 2 → ℝ) 1) z' =
        sysIndepPartial 1 (fun q ↦ X.toVectorField.xi q.1 q.2 1) z' 0 := fun z' ↦ by
    rw [show (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ X.toVectorField.xi q.1 q.2 1) =
      fun q ↦ ξ₀ (q.1 1) from funext fun q ↦ congrFun (hproj q.1 q.2) 1]
    simp [sysIndepPartial_def, spatialPartial_def]
  have hsp_xi0 : ∀ i z', spatialPartial i
      (fun y : Fin 2 → ℝ ↦ (![ζ₀ y, ξ₀ (y 1)] : Fin 2 → ℝ) 0) z' = spatialPartial i ζ₀ z' :=
    fun _ _ ↦ rfl
  have hsp0_xi1 : spatialPartial 0 (fun y : Fin 2 → ℝ ↦ (![ζ₀ y, ξ₀ (y 1)] : Fin 2 → ℝ) 1) z = 0 :=
    by simp [spatialPartial_def]
  have hΔ0_poly : ∀ w' : Fin 2 → ℝ, ∀ p ux : ℝ,
      (-D * sysDepPartial 0 (fun q ↦ sysDepPartial 0 η0 q.1 q.2) z w') * ux ^ 2 +
        ((-spatialPartial 1 ζ₀ z -
            2 * D * sysIndepPartial 0 (fun q ↦ sysDepPartial 0 η0 q.1 q.2) z w' +
            D * spatialPartial 0 (spatialPartial 0 ζ₀) z +
            fluxLimiterDeriv p * sysIndepPartial 0 η1 z w') +
          (-2 * D * sysDepPartial 0 (fun q ↦ sysDepPartial 1 η0 q.1 q.2) z w') * p +
          (sysIndepPartial 1 (fun q ↦ X.toVectorField.xi q.1 q.2 1) z 0 - spatialPartial 0 ζ₀ z) *
            fluxLimiter p +
          (sysDepPartial 1 η1 z w' - spatialPartial 0 ζ₀ z) * (p * fluxLimiterDeriv p)) * ux +
        (sysIndepPartial 1 η0 z w' +
          r * w' 0 * (1 - w' 0 / K) * (sysDepPartial 0 η0 z w' -
            sysIndepPartial 1 (fun q ↦ X.toVectorField.xi q.1 q.2 1) z 0) +
          flksSolVt τ κ z w' 0 * sysDepPartial 1 η0 z w' -
          D * (sysIndepPartial 0 (fun q ↦ sysIndepPartial 0 η0 q.1 q.2) z w' +
            2 * p * sysIndepPartial 0 (fun q ↦ sysDepPartial 1 η0 q.1 q.2) z w' +
            p ^ 2 * sysDepPartial 1 (fun q ↦ sysDepPartial 1 η0 q.1 q.2) z w') +
          fluxLimiter p * (sysIndepPartial 0 η0 z w' + p * sysDepPartial 1 η0 z w') +
          w' 0 * fluxLimiterDeriv p * X.toVectorField.prolong2 z w'
            (mkSolW1 D τ r K κ z w' 0 p 0 0) (mkSymmW2 0 0 0 0 0 0) 1 0 0 -
          r * η0 (z, w') + 2 * r / K * w' 0 * η0 (z, w')) = 0 := fun w' p ux ↦ by
    have h0 := prolong2Action_mkSolutionSymmJet2_eq_zero hτ.ne' hsym z w' ux p 0 0 0 0 0 0 0
    rw [prolong2Action_flksJet2_zero] at h0
    simp only [mkSolutionSymmJet2] at h0
    have hp2_1_indep : X.toVectorField.prolong2 z w'
        (mkSolW1 D τ r K κ z w' ux p 0 0) (mkSymmW2 0 0 0 0 0 0) 1 0 0 =
        X.toVectorField.prolong2 z w'
        (mkSolW1 D τ r K κ z w' 0 p 0 0) (mkSymmW2 0 0 0 0 0 0) 1 0 0 := by
      rw [prolong2_xx_of_flks_proj X hproj, prolong2_xx_of_flks_proj X hproj]
      have hφuv : sysDepPartial 0 (fun q ↦ sysDepPartial 1 η1 q.1 q.2) z w' = 0 := by
        rw [sysDepPartial_comm 0 1
          ((X.isSmooth.contDiff_eta_coord 1).of_le (by simp) |>.contDiffAt)]
        simp [η1, hφu]
      have hφux : sysIndepPartial 0 (fun q ↦ sysDepPartial 0 η1 q.1 q.2) z w' = 0 := by
        simp [η1, hφu]
      have hφuu : sysDepPartial 0 (fun q ↦ sysDepPartial 0 η1 q.1 q.2) z w' = 0 := by
        simp [η1, hφu]
      dsimp [η1] at hφux hφuu hφuv
      simp [mkSolW1, mkSymmW2, hφux, hφuu, hφuv]
    rw [SystemPdeVectorField.prolong1_of_projectable X.isSmooth hproj _ _ _ 0 1,
      SystemPdeVectorField.prolong1_of_projectable X.isSmooth hproj _ _ _ 0 0,
      SystemPdeVectorField.prolong1_of_projectable X.isSmooth hproj _ _ _ 1 0,
      prolong2_xx_of_flks_proj X hproj _ _ _ _ 0, hp2_1_indep] at h0
    dsimp [η0, η1]
    simp only [Fin.sum_univ_two, Fin.isValue, hsp_xi1, hsp_xi0, hsp0_xi1, hφu, η1, mkSolW1,
      mkSymmW2, flksSolUt, ↓reduceIte, one_ne_zero, mul_zero, zero_mul, add_zero, sub_zero] at h0
    linarith
  have hηuu : sysDepPartial 0 (fun q ↦ sysDepPartial 0 η0 q.1 q.2) z w = 0 := by
    have hq := (eq_zero_of_quadratic_all (hΔ0_poly w 0)).1; nlinarith [hD]
  have hηuv : ∀ w' : Fin 2 → ℝ, sysDepPartial 0 (fun q ↦ sysDepPartial 1 η0 q.1 q.2) z w' = 0 :=
    fun w' ↦ by
      have hlin : ∀ p : ℝ,
          (-2 * D * sysDepPartial 0 (fun q ↦ sysDepPartial 1 η0 q.1 q.2) z w') * p +
            (sysIndepPartial 1 (fun q ↦ X.toVectorField.xi q.1 q.2 1) z 0 - spatialPartial 0 ζ₀ z) *
              fluxLimiter p +
            (sysDepPartial 1 η1 z w' - spatialPartial 0 ζ₀ z) * (p * fluxLimiterDeriv p) = 0 := by
        intro p
        have hp := (eq_zero_of_quadratic_all (hΔ0_poly w' p)).2.1
        have hmp := (eq_zero_of_quadratic_all (hΔ0_poly w' (-p))).2.1
        simp only [fluxLimiterDeriv_neg, fluxLimiter_neg] at hmp; linarith
      have ha := (flux_three_term_indep hlin).1; nlinarith [hD]
  have hηv : sysDepPartial 1 η0 z w = 0 := by
    let w0 : Fin 2 → ℝ := ![0, w 1]
    have heven : ∀ p : ℝ,
        (sysIndepPartial 1 η0 z w0 + flksSolVt τ κ z w0 0 * sysDepPartial 1 η0 z w0 -
          D * sysIndepPartial 0 (fun q ↦ sysIndepPartial 0 η0 q.1 q.2) z w0 - r * η0 (z, w0)) +
        (-D * sysDepPartial 1 (fun q ↦ sysDepPartial 1 η0 q.1 q.2) z w0) * p ^ 2 +
        sysDepPartial 1 η0 z w0 * (p * fluxLimiter p) = 0 := fun p ↦ by
      have hp := (eq_zero_of_quadratic_all (hΔ0_poly w0 p)).2.2
      have hmp := (eq_zero_of_quadratic_all (hΔ0_poly w0 (-p))).2.2
      have hw0_zero : w0 0 = 0 := rfl
      simp only [hw0_zero, zero_mul, mul_zero, add_zero, fluxLimiter_neg,
        even_two.neg_pow] at hp hmp; linarith
    let G : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ := fun q ↦ sysDepPartial 1 η0 q.1 q.2
    have hGd :=
      (contDiff_sysDepPartial 1 (X.isSmooth.contDiff_eta_coord 0)).differentiable (by simp)
    have hline := eq_of_fderiv_line_eq_zero hGd (z, w0) (0, ![w 0, 0]) fun s ↦ by
      have hpt : (z, w0) + s • ((0 : Fin 2 → ℝ), (![w 0, 0] : Fin 2 → ℝ)) = (z, ![s * w 0, w 1]) :=
        by ext i <;> fin_cases i <;> simp [w0]
      have h0 := hηuv ![s * w 0, w 1]; dsimp [η0] at h0
      rw [hpt, fderiv_eq_sysIndep_sysDep_sum (hGd _)]; simp [Fin.sum_univ_two, h0]
    have hw_sum : w0 + ![w 0, 0] = w := by ext i; fin_cases i <;> simp [w0]
    exact (by simpa [hw_sum] using hline : G (z, w) = G (z, w0)).trans
      (flux_even_three_term_indep heven).2.2
  have hφvv : sysDepPartial 1 (fun q ↦ sysDepPartial 1 η1 q.1 q.2) z w = 0 := by
    have hΔ1_poly : ∀ p : ℝ,
        (-sysDepPartial 1 (fun q ↦ sysDepPartial 1 η1 q.1 q.2) z w) * p ^ 2 +
          (-τ * spatialPartial 1 ζ₀ z -
            2 * sysIndepPartial 0 (fun q ↦ sysDepPartial 1 η1 q.1 q.2) z w +
            spatialPartial 0 (spatialPartial 0 ζ₀) z) * p +
          (τ * sysIndepPartial 1 η1 z w + τ * flksSolVt τ κ z w 0 *
            (sysDepPartial 1 η1 z w -
              sysIndepPartial 1 (fun q ↦ X.toVectorField.xi q.1 q.2 1) z 0) -
            sysIndepPartial 0 (fun q ↦ sysIndepPartial 0 η1 q.1 q.2) z w +
            κ (z 1) * η1 (z, w) + ξ₀ (z 1) * deriv κ (z 1) * w 1 - η0 (z, w)) = 0 := fun p ↦ by
      have h1 := prolong2Action_mkSolutionSymmJet2_eq_zero hτ.ne' hsym z w 0 p 0 0 0 0 0 0 1
      rw [prolong2Action_flksJet2_one _ _ _ _ _ _ (hκ (z 1))] at h1
      simp only [mkSolutionSymmJet2] at h1
      rw [SystemPdeVectorField.prolong1_of_projectable X.isSmooth hproj _ _ _ 1 1,
        prolong2_xx_of_flks_proj X hproj _ _ _ _ 1,
        show X.toVectorField.xi z w 1 = ξ₀ (z 1) from congrFun (hproj z w) 1] at h1
      dsimp [η0, η1]
      simp only [Fin.sum_univ_two, Fin.isValue, hsp_xi1, hsp_xi0, hφu, η1, mkSolW1, mkSymmW2,
        ↓reduceIte, one_ne_zero, mul_zero, zero_mul, add_zero, sub_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h1
      linarith
    linarith [(eq_zero_of_quadratic_all hΔ1_poly).1]
  exact ⟨hηv, hφu z w, hηuu, hφvv⟩

/-- Affine fiber representation of any smooth point symmetry `X` of `flksJet2 D τ r K κ`:
`ξ = ξ₀(t)`, `ζ = ζ₀(x, t)`, `η = A(x, t) u + B(x, t)`, and `φ = C(x, t) v + E(x, t)` with smooth
coefficient functions. -/
theorem exists_affine_eta_of_flks_symmetry {X : SmoothSystemPdeVectorField 2 2}
    {D τ r K : ℝ} (hD : 0 < D) (hτ : 0 < τ) {κ : ℝ → ℝ} (hκ : Differentiable ℝ κ)
    (hsym : IsSystemPde2SymmetryOn Set.univ X.toVectorField (flksJet2 D τ r K κ)) :
    ∃ (ζ₀ : (Fin 2 → ℝ) → ℝ) (ξ₀ : ℝ → ℝ) (A B C E : (Fin 2 → ℝ) → ℝ),
      ContDiff ℝ ∞ ζ₀ ∧ ContDiff ℝ ∞ ξ₀ ∧
      ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ B ∧ ContDiff ℝ ∞ C ∧ ContDiff ℝ ∞ E ∧
      (∀ z w, X.toVectorField.xi z w = ![ζ₀ z, ξ₀ (z 1)]) ∧
      (∀ z w, X.toVectorField.eta z w 0 = A z * w 0 + B z) ∧
      (∀ z w, X.toVectorField.eta z w 1 = C z * w 1 + E z) := by
  have hξ₀ : ContDiff ℝ ∞ (fun t : ℝ ↦ X.toVectorField.xi ![0, t] 0 1) := by
    refine (X.isSmooth.contDiff_xi_coord 1).comp
      ((contDiff_pi.mpr fun i ↦ ?_).prodMk contDiff_const)
    fin_cases i
    · exact contDiff_const
    · exact contDiff_id
  have hunc := uncoupling_and_second_dep_partials_of_flks_symmetry hD hτ hκ hsym
  have hc0 : ContDiff ℝ ∞ (fun z : Fin 2 → ℝ ↦ (z, (0 : Fin 2 → ℝ))) :=
    contDiff_id.prodMk contDiff_const
  refine ⟨fun z ↦ X.toVectorField.xi z 0 0, fun t ↦ X.toVectorField.xi ![0, t] 0 1,
    fun z ↦ sysDepPartial 0 (fun q ↦ X.toVectorField.eta q.1 q.2 0) z 0,
    fun z ↦ X.toVectorField.eta z 0 0,
    fun z ↦ sysDepPartial 1 (fun q ↦ X.toVectorField.eta q.1 q.2 1) z 0,
    fun z ↦ X.toVectorField.eta z 0 1,
    (X.isSmooth.contDiff_xi_coord 0).comp hc0, hξ₀,
    (contDiff_sysDepPartial 0 (X.isSmooth.contDiff_eta_coord 0)).comp hc0,
    (X.isSmooth.contDiff_eta_coord 0).comp hc0,
    (contDiff_sysDepPartial 1 (X.isSmooth.contDiff_eta_coord 1)).comp hc0,
    (X.isSmooth.contDiff_eta_coord 1).comp hc0,
    fun z w ↦ isProjectable_of_flks_symmetry hD hτ hκ hsym z w,
    fun z w ↦ affine_of_dep_coord 0 1 (by decide) (X.isSmooth.contDiff_eta_coord 0)
      (fun z' w' ↦ (hunc z' w').1) (fun z' w' ↦ (hunc z' w').2.2.1) z w,
    fun z w ↦ affine_of_dep_coord 1 0 (by decide) (X.isSmooth.contDiff_eta_coord 1)
      (fun z' w' ↦ (hunc z' w').2.1) (fun z' w' ↦ (hunc z' w').2.2.2) z w⟩

/-! ### 4. Corrected determining equations and Errata Item 1 counterexamples -/

private lemma affine_partials_coord (α : Fin 2) {P Q : (Fin 2 → ℝ) → ℝ}
    (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q) (z w : Fin 2 → ℝ) :
    (∀ β : Fin 2,
      sysDepPartial β (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ P q.1 * q.2 α + Q q.1) z w =
        if β = α then P z else 0) ∧
    (∀ i : Fin 2,
      sysIndepPartial i (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ P q.1 * q.2 α + Q q.1) z w =
        spatialPartial i P z * w α + spatialPartial i Q z) := by
  have hdP : DifferentiableAt ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ P q.1) (z, w) :=
    (hP.comp contDiff_fst).differentiable (by simp) (z, w)
  have hdQ : DifferentiableAt ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ Q q.1) (z, w) :=
    (hQ.comp contDiff_fst).differentiable (by simp) (z, w)
  have hdw : DifferentiableAt ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ q.2 α) (z, w) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) α).comp
      (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))).differentiableAt (x := (z, w))
  refine ⟨fun β ↦ ?_, fun i ↦ ?_⟩
  · rw [sysDepPartial_add β (hdP.fun_mul hdw) hdQ, sysDepPartial_mul β hdP hdw]
    fin_cases β <;> fin_cases α <;> simp
  · rw [sysIndepPartial_add i (hdP.fun_mul hdw) hdQ, sysIndepPartial_mul i hdP hdw]; simp

private lemma prolong_affine_proj (X : SmoothSystemPdeVectorField 2 2)
    {ζ₀ : (Fin 2 → ℝ) → ℝ} {ξ₀ : ℝ → ℝ} {A B C E : (Fin 2 → ℝ) → ℝ}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (hC : ContDiff ℝ ∞ C) (hE : ContDiff ℝ ∞ E)
    (hxi : ∀ z w, X.toVectorField.xi z w = ![ζ₀ z, ξ₀ (z 1)])
    (hη0 : ∀ z w, X.toVectorField.eta z w 0 = A z * w 0 + B z)
    (hη1 : ∀ z w, X.toVectorField.eta z w 1 = C z * w 1 + E z)
    (z w : Fin 2 → ℝ) (w₁ : Fin 2 → Fin 2 → ℝ) (w₂ : Fin 2 → Fin 2 → Fin 2 → ℝ) :
    X.toVectorField.prolong1 z w w₁ 0 0 =
        spatialPartial 0 A z * w 0 + spatialPartial 0 B z + w₁ 0 0 * (A z - spatialPartial 0 ζ₀ z) ∧
      X.toVectorField.prolong1 z w w₁ 0 1 =
        spatialPartial 1 A z * w 0 + spatialPartial 1 B z +
          w₁ 0 1 * (A z - deriv ξ₀ (z 1)) - w₁ 0 0 * spatialPartial 1 ζ₀ z ∧
      X.toVectorField.prolong1 z w w₁ 1 0 =
        spatialPartial 0 C z * w 1 + spatialPartial 0 E z + w₁ 1 0 * (C z - spatialPartial 0 ζ₀ z) ∧
      X.toVectorField.prolong1 z w w₁ 1 1 =
        spatialPartial 1 C z * w 1 + spatialPartial 1 E z +
          w₁ 1 1 * (C z - deriv ξ₀ (z 1)) - w₁ 1 0 * spatialPartial 1 ζ₀ z ∧
      X.toVectorField.prolong2 z w w₁ w₂ 0 0 0 =
        spatialPartial 0 (spatialPartial 0 A) z * w 0 + spatialPartial 0 (spatialPartial 0 B) z +
          w₁ 0 0 * (2 * spatialPartial 0 A z - spatialPartial 0 (spatialPartial 0 ζ₀) z) +
          w₂ 0 0 0 * (A z - 2 * spatialPartial 0 ζ₀ z) ∧
      X.toVectorField.prolong2 z w w₁ w₂ 1 0 0 =
        spatialPartial 0 (spatialPartial 0 C) z * w 1 + spatialPartial 0 (spatialPartial 0 E) z +
          w₁ 1 0 * (2 * spatialPartial 0 C z - spatialPartial 0 (spatialPartial 0 ζ₀) z) +
          w₂ 1 0 0 * (C z - 2 * spatialPartial 0 ζ₀ z) := by
  have he0 : (fun s : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ X.toVectorField.eta s.1 s.2 0) =
      fun s ↦ A s.1 * s.2 0 + B s.1 := funext fun s ↦ hη0 s.1 s.2
  have he1 : (fun s : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ X.toVectorField.eta s.1 s.2 1) =
      fun s ↦ C s.1 * s.2 1 + E s.1 := funext fun s ↦ hη1 s.1 s.2
  have hpAB := fun z' w' ↦ affine_partials_coord 0 hA hB z' w'
  have hpCE := fun z' w' ↦ affine_partials_coord 1 hC hE z' w'
  have hsp_xi00 : spatialPartial 0 (fun y : Fin 2 → ℝ ↦ (![ζ₀ y, ξ₀ (y 1)] : Fin 2 → ℝ) 1) z = 0 :=
    by simp [spatialPartial_def]
  have hsp_xi11 : spatialPartial 1 (fun y : Fin 2 → ℝ ↦ (![ζ₀ y, ξ₀ (y 1)] : Fin 2 → ℝ) 1) z =
      deriv ξ₀ (z 1) := spatialPartial_one_time_fn z
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SystemPdeVectorField.prolong1_of_projectable X.isSmooth hxi, he0]
    simp only [Fin.sum_univ_two, Fin.isValue, (hpAB z w).1, (hpAB z w).2, ↓reduceIte, one_ne_zero,
      mul_zero, add_zero, hsp_xi00, Matrix.cons_val_zero]; ring
  · rw [SystemPdeVectorField.prolong1_of_projectable X.isSmooth hxi, he0]
    simp only [Fin.sum_univ_two, Fin.isValue, (hpAB z w).1, (hpAB z w).2, ↓reduceIte, one_ne_zero,
      mul_zero, add_zero, hsp_xi11, Matrix.cons_val_zero]; ring
  · rw [SystemPdeVectorField.prolong1_of_projectable X.isSmooth hxi, he1]
    simp only [Fin.sum_univ_two, Fin.isValue, (hpCE z w).1, (hpCE z w).2, zero_ne_one, ↓reduceIte,
      mul_zero, zero_add, add_zero, hsp_xi00, Matrix.cons_val_zero]; ring
  · rw [SystemPdeVectorField.prolong1_of_projectable X.isSmooth hxi, he1]
    simp only [Fin.sum_univ_two, Fin.isValue, (hpCE z w).1, (hpCE z w).2, zero_ne_one, ↓reduceIte,
      mul_zero, zero_add, hsp_xi11, Matrix.cons_val_zero]; ring
  · rw [prolong2_xx_of_flks_proj X hxi, he0]
    have hd0 : (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        sysDepPartial 0 (fun s ↦ A s.1 * s.2 0 + B s.1) q.1 q.2) = fun q ↦ A q.1 :=
      funext fun q ↦ by simpa using (hpAB q.1 q.2).1 0
    have hd1 : (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        sysDepPartial 1 (fun s ↦ A s.1 * s.2 0 + B s.1) q.1 q.2) = 0 :=
      funext fun q ↦ by simpa using (hpAB q.1 q.2).1 1
    have hi0 : (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        sysIndepPartial 0 (fun s ↦ A s.1 * s.2 0 + B s.1) q.1 q.2) =
        fun q ↦ spatialPartial 0 A q.1 * q.2 0 + spatialPartial 0 B q.1 :=
      funext fun q ↦ (hpAB q.1 q.2).2 0
    rw [hd0, hd1, hi0]
    simp only [(affine_partials_coord 0 (contDiff_spatialPartial 0 hA)
      (contDiff_spatialPartial 0 hB) z w).2 0, sysIndepPartial_fst_only, sysDepPartial_fst_only,
      sysIndepPartial_zero, sysDepPartial_zero, (hpAB z w).1, Fin.isValue, ↓reduceIte, one_ne_zero,
      mul_zero, add_zero]; ring
  · rw [prolong2_xx_of_flks_proj X hxi, he1]
    have hd0 : (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        sysDepPartial 0 (fun s ↦ C s.1 * s.2 1 + E s.1) q.1 q.2) = 0 :=
      funext fun q ↦ by simpa using (hpCE q.1 q.2).1 0
    have hd1 : (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        sysDepPartial 1 (fun s ↦ C s.1 * s.2 1 + E s.1) q.1 q.2) = fun q ↦ C q.1 :=
      funext fun q ↦ by simpa using (hpCE q.1 q.2).1 1
    have hi0 : (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        sysIndepPartial 0 (fun s ↦ C s.1 * s.2 1 + E s.1) q.1 q.2) =
        fun q ↦ spatialPartial 0 C q.1 * q.2 1 + spatialPartial 0 E q.1 :=
      funext fun q ↦ (hpCE q.1 q.2).2 0
    rw [hd0, hd1, hi0]
    simp only [(affine_partials_coord 1 (contDiff_spatialPartial 0 hC)
      (contDiff_spatialPartial 0 hE) z w).2 0, sysIndepPartial_fst_only, sysDepPartial_fst_only,
      sysIndepPartial_zero, sysDepPartial_zero, (hpCE z w).1, Fin.isValue, zero_ne_one, ↓reduceIte,
      mul_zero, add_zero]; ring

/-- On-shell expansion of the second invariance equation for any smooth projectable vector field
with affine dependent components `η = A u + B`, `φ = C v + E`. -/
theorem prolong2Action_flksJet2_one_of_affine_proj (X : SmoothSystemPdeVectorField 2 2)
    {ζ₀ : (Fin 2 → ℝ) → ℝ} {ξ₀ : ℝ → ℝ} {A B C E : (Fin 2 → ℝ) → ℝ}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (hC : ContDiff ℝ ∞ C) (hE : ContDiff ℝ ∞ E)
    (hxi : ∀ z w, X.toVectorField.xi z w = ![ζ₀ z, ξ₀ (z 1)])
    (hη0 : ∀ z w, X.toVectorField.eta z w 0 = A z * w 0 + B z)
    (hη1 : ∀ z w, X.toVectorField.eta z w 1 = C z * w 1 + E z)
    (D τ r K : ℝ) {κ : ℝ → ℝ} (J : SystemJet2 2 2)
    (hκ : DifferentiableAt ℝ κ (J.1 1)) (hsol1 : flksJet2 D τ r K κ J 1 = 0) :
    X.toVectorField.prolong2Action (fun J' ↦ flksJet2 D τ r K κ J' 1) J =
      (2 * spatialPartial 0 ζ₀ J.1 - deriv ξ₀ (J.1 1)) * J.2.2.2 1 0 0 +
        (-τ * spatialPartial 1 ζ₀ J.1 - 2 * spatialPartial 0 C J.1 +
          spatialPartial 0 (spatialPartial 0 ζ₀) J.1) * J.2.2.1 1 0 -
        (A J.1 - C J.1 + deriv ξ₀ (J.1 1)) * J.2.1 0 -
        (spatialPartial 0 (spatialPartial 0 C) J.1 - τ * spatialPartial 1 C J.1 -
          κ (J.1 1) * deriv ξ₀ (J.1 1) - ξ₀ (J.1 1) * deriv κ (J.1 1)) * J.2.1 1 +
        (τ * spatialPartial 1 E J.1 - spatialPartial 0 (spatialPartial 0 E) J.1 +
          κ (J.1 1) * E J.1 - B J.1) := by
  rcases prolong_affine_proj X hA hB hC hE hxi hη0 hη1 J.1 J.2.1 J.2.2.1 J.2.2.2 with
    ⟨_, _, _, hp1_11, _, hp2_1⟩
  rw [prolong2Action_flksJet2_one _ _ _ _ _ _ hκ, hp1_11, hp2_1, hη0, hη1,
    show X.toVectorField.xi J.1 J.2.1 1 = ξ₀ (J.1 1) from congrFun (hxi J.1 J.2.1) 1]
  rw [flksJet2_one_apply] at hsol1
  linear_combination (C J.1 - deriv ξ₀ (J.1 1)) * hsol1

/-- Exact corrected system of determining equations for the affine coefficient functions
`(ζ₀, ξ₀, A, B, C, E)` of any smooth projectable point symmetry `X` of `flksJet2 D τ r K κ`
(`0 < τ`, `0 < r`, `0 < K`, differentiable `κ`). -/
theorem affine_determining_system_of_flks_symmetry {X : SmoothSystemPdeVectorField 2 2}
    {D τ r K : ℝ} (hτ : 0 < τ) (hr : 0 < r) (hK : 0 < K)
    {κ : ℝ → ℝ} (hκ : Differentiable ℝ κ)
    (hsym : IsSystemPde2SymmetryOn Set.univ X.toVectorField (flksJet2 D τ r K κ))
    {ζ₀ : (Fin 2 → ℝ) → ℝ} {ξ₀ : ℝ → ℝ} {A B C E : (Fin 2 → ℝ) → ℝ}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (hC : ContDiff ℝ ∞ C) (hE : ContDiff ℝ ∞ E)
    (hxi : ∀ z w, X.toVectorField.xi z w = ![ζ₀ z, ξ₀ (z 1)])
    (hη0 : ∀ z w, X.toVectorField.eta z w 0 = A z * w 0 + B z)
    (hη1 : ∀ z w, X.toVectorField.eta z w 1 = C z * w 1 + E z) (z : Fin 2 → ℝ) :
    (2 * spatialPartial 0 ζ₀ z - deriv ξ₀ (z 1) = 0) ∧
      (∀ p : ℝ, (C z - spatialPartial 0 ζ₀ z) * (p * fluxLimiterDeriv p) +
        (deriv ξ₀ (z 1) - spatialPartial 0 ζ₀ z) * fluxLimiter p = 0) ∧
      (C z - spatialPartial 0 ζ₀ z = 0 ∧ deriv ξ₀ (z 1) - spatialPartial 0 ζ₀ z = 0) ∧
      (B z = 0 ∧ A z + deriv ξ₀ (z 1) = 0) ∧
      (spatialPartial 1 ζ₀ z + 2 * D * spatialPartial 0 A z -
          D * spatialPartial 0 (spatialPartial 0 ζ₀) z = 0 ∧
        spatialPartial 0 C z = 0 ∧ spatialPartial 0 E z = 0 ∧
        spatialPartial 1 A z - D * spatialPartial 0 (spatialPartial 0 A) z -
          r * deriv ξ₀ (z 1) + spatialPartial 0 (spatialPartial 0 E) z = 0) ∧
      (A z - C z + deriv ξ₀ (z 1) = 0 ∧
        spatialPartial 0 (spatialPartial 0 C) z - τ * spatialPartial 1 C z -
          κ (z 1) * deriv ξ₀ (z 1) - ξ₀ (z 1) * deriv κ (z 1) = 0 ∧
        spatialPartial 0 (spatialPartial 0 E) z - τ * spatialPartial 1 E z -
          κ (z 1) * E z + B z = 0) := by
  have hΔ1_eval : ∀ w : Fin 2 → ℝ, ∀ vx vxx : ℝ,
      (2 * spatialPartial 0 ζ₀ z - deriv ξ₀ (z 1)) * vxx +
        (-τ * spatialPartial 1 ζ₀ z - 2 * spatialPartial 0 C z +
          spatialPartial 0 (spatialPartial 0 ζ₀) z) * vx -
        (A z - C z + deriv ξ₀ (z 1)) * w 0 -
        (spatialPartial 0 (spatialPartial 0 C) z - τ * spatialPartial 1 C z -
          κ (z 1) * deriv ξ₀ (z 1) - ξ₀ (z 1) * deriv κ (z 1)) * w 1 +
        (τ * spatialPartial 1 E z - spatialPartial 0 (spatialPartial 0 E) z +
          κ (z 1) * E z - B z) = 0 := fun w vx vxx ↦ by
    let J := mkSolutionSymmJet2 D τ r K κ z w 0 vx 0 vxx 0 0 0 0
    have hact := prolong2Action_mkSolutionSymmJet2_eq_zero hτ.ne' hsym z w 0 vx 0 vxx 0 0 0 0 1
    have hsol1 := (flksJet2_eq_zero_iff D τ r K κ J).mp (flksJet2_mkSolutionSymmJet2 hτ.ne' ..) |>.2
    rw [prolong2Action_flksJet2_one_of_affine_proj X hA hB hC hE hxi hη0 hη1 D τ r K J
      (hκ (z 1)) hsol1] at hact
    simpa [J, mkSolutionSymmJet2, mkSolW1, mkSymmW2] using hact
  have h1_0 := hΔ1_eval 0 0 0; have h1_vxx := hΔ1_eval 0 0 1
  have h1_u := hΔ1_eval ![1, 0] 0 0; have h1_v := hΔ1_eval ![0, 1] 0 0
  simp only [Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mul_zero, mul_one, add_zero, sub_zero, zero_add] at h1_0 h1_vxx h1_u h1_v
  have hΔ0_eval : ∀ w : Fin 2 → ℝ, ∀ ux p vxx : ℝ,
      spatialPartial 1 A z * w 0 + spatialPartial 1 B z +
        flksSolUt D r K w ux p 0 vxx * (A z - deriv ξ₀ (z 1)) - ux * spatialPartial 1 ζ₀ z -
        D * (spatialPartial 0 (spatialPartial 0 A) z * w 0 +
          spatialPartial 0 (spatialPartial 0 B) z +
          ux * (2 * spatialPartial 0 A z - spatialPartial 0 (spatialPartial 0 ζ₀) z)) +
        fluxLimiter p * (spatialPartial 0 A z * w 0 + spatialPartial 0 B z +
          ux * (A z - spatialPartial 0 ζ₀ z)) +
        fluxLimiterDeriv p * ux *
          (spatialPartial 0 C z * w 1 + spatialPartial 0 E z + p * (C z - spatialPartial 0 ζ₀ z)) +
        fluxLimiterDeriv p * vxx * (A z * w 0 + B z) +
        w 0 * fluxLimiterDeriv2 p * vxx *
          (spatialPartial 0 C z * w 1 + spatialPartial 0 E z + p * (C z - spatialPartial 0 ζ₀ z)) +
        w 0 * fluxLimiterDeriv p *
          (spatialPartial 0 (spatialPartial 0 C) z * w 1 +
            spatialPartial 0 (spatialPartial 0 E) z +
            p * (2 * spatialPartial 0 C z - spatialPartial 0 (spatialPartial 0 ζ₀) z) +
            vxx * (C z - 2 * spatialPartial 0 ζ₀ z)) -
        r * (A z * w 0 + B z) + 2 * r / K * w 0 * (A z * w 0 + B z) = 0 := fun w ux p vxx ↦ by
    have h0 := prolong2Action_mkSolutionSymmJet2_eq_zero hτ.ne' hsym z w ux p 0 vxx 0 0 0 0 0
    rcases prolong_affine_proj X hA hB hC hE hxi hη0 hη1 z w
      (mkSolW1 D τ r K κ z w ux p 0 vxx) (mkSymmW2 0 vxx 0 0 0 0) with
      ⟨hp1_00, hp1_01, hp1_10, _, hp2_0, hp2_1⟩
    rw [prolong2Action_flksJet2_zero] at h0; simp only [mkSolutionSymmJet2] at h0
    rw [hp1_01, hp2_0, hp1_00, hp1_10, hp2_1, hη0] at h0
    simpa [mkSolW1, mkSymmW2] using h0
  have hB_zero : B z = 0 := by
    have hv1 := hΔ0_eval 0 0 0 1; have hv0 := hΔ0_eval 0 0 0 0
    simp only [flksSolUt, Pi.zero_apply, fluxLimiter_zero, fluxLimiterDeriv_zero,
      fluxLimiterDeriv2_zero, mul_zero, zero_mul, sub_zero, add_zero, one_mul] at hv1 hv0
    linarith
  have hux_coeff : ∀ v p : ℝ,
      (-spatialPartial 1 ζ₀ z - 2 * D * spatialPartial 0 A z +
          D * spatialPartial 0 (spatialPartial 0 ζ₀) z) +
        (deriv ξ₀ (z 1) - spatialPartial 0 ζ₀ z) * fluxLimiter p +
        (spatialPartial 0 C z * v + spatialPartial 0 E z) * fluxLimiterDeriv p +
        (C z - spatialPartial 0 ζ₀ z) * (p * fluxLimiterDeriv p) = 0 := fun v p ↦ by
    refine (eq_zero_of_linear_all (b := spatialPartial 1 B z -
      D * spatialPartial 0 (spatialPartial 0 B) z +
      fluxLimiter p * spatialPartial 0 B z - r * B z) fun ux ↦ ?_).1
    have h := hΔ0_eval ![0, v] ux p 0
    simp only [flksSolUt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero, zero_mul, sub_zero, add_zero] at h; linarith
  have hflux_id : ∀ p : ℝ, (C z - spatialPartial 0 ζ₀ z) * (p * fluxLimiterDeriv p) +
      (deriv ξ₀ (z 1) - spatialPartial 0 ζ₀ z) * fluxLimiter p = 0 := fun p ↦ by
    have hp := hux_coeff 0 p; have hmp := hux_coeff 0 (-p)
    simp only [fluxLimiter_neg, fluxLimiterDeriv_neg] at hmp; linarith
  have heven_ux : ∀ v p : ℝ, (-spatialPartial 1 ζ₀ z - 2 * D * spatialPartial 0 A z +
      D * spatialPartial 0 (spatialPartial 0 ζ₀) z) +
      (spatialPartial 0 C z * v + spatialPartial 0 E z) * fluxLimiterDeriv p = 0 :=
    fun v p ↦ by linear_combination hux_coeff v p - hflux_id p
  have hCE_x : ∀ v : ℝ, spatialPartial 0 C z * v + spatialPartial 0 E z = 0 := fun v ↦ by
    have h0 := heven_ux v 0; have h34 := heven_ux v (3 / 4); rw [fluxLimiterDeriv_zero] at h0
    have hsub : (spatialPartial 0 C z * v + spatialPartial 0 E z) *
        (1 - fluxLimiterDeriv (3 / 4)) = 0 := by linarith
    exact (mul_eq_zero.mp hsub).resolve_right
      (sub_ne_zero.mpr fluxLimiterDeriv_three_fourths_ne_one.symm)
  rcases eq_zero_of_linear_all hCE_x with ⟨hCx, hEx⟩
  have hζt : spatialPartial 1 ζ₀ z + 2 * D * spatialPartial 0 A z -
      D * spatialPartial 0 (spatialPartial 0 ζ₀) z = 0 := by
    have h0 := heven_ux 0 0; simp only [hCx, hEx, mul_zero, add_zero, zero_mul] at h0; linarith
  have hu_quad : ∀ u : ℝ, (r / K * (A z + deriv ξ₀ (z 1))) * u ^ 2 +
      (spatialPartial 1 A z - D * spatialPartial 0 (spatialPartial 0 A) z -
        r * deriv ξ₀ (z 1) + spatialPartial 0 (spatialPartial 0 E) z) * u +
      (spatialPartial 1 B z - D * spatialPartial 0 (spatialPartial 0 B) z) = 0 := fun u ↦ by
    have h := hΔ0_eval ![u, 0] 0 0 0
    simp only [flksSolUt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      fluxLimiter_zero, fluxLimiterDeriv_zero, hB_zero, mul_zero, zero_mul, sub_zero, add_zero] at h
    linear_combination h
  rcases eq_zero_of_quadratic_all hu_quad with ⟨hu2, hu1, _⟩
  exact ⟨by linarith, hflux_id, flux_linear_indep hflux_id,
    ⟨hB_zero, (mul_eq_zero.mp hu2).resolve_left (div_pos hr hK).ne'⟩, ⟨hζt, hCx, hEx, hu1⟩,
    ⟨by linarith, by linarith, by linarith⟩⟩

private lemma isSmooth_errataRemainingVF :
    (⟨fun z _ ↦ ![z 0 / 2, z 1], fun _ w ↦ ![-w 0, 0]⟩ : SystemPdeVectorField 2 2).IsSmooth := by
  rw [SystemPdeVectorField.isSmooth_iff]
  refine ⟨contDiff_pi.mpr fun i ↦ ?_, contDiff_pi.mpr fun i ↦ ?_⟩
  · fin_cases i
    · exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
        (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))).contDiff).div_const 2
    · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
        (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))).contDiff
  · fin_cases i
    · exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
        (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))).contDiff).neg
    · exact contDiff_const

/-- Smooth point vector field `X = t ∂_t + (1/2) x ∂_x - u ∂_u` (`ξ = t`, `ζ = x / 2`, `A = -1`,
`B = C = E = 0`) witnessing the misprint in the eighth unsimplified determining equation. -/
noncomputable def errataRemainingCounterexampleVF : SmoothSystemPdeVectorField 2 2 :=
  ⟨⟨fun z _ ↦ ![z 0 / 2, z 1], fun _ w ↦ ![-w 0, 0]⟩, isSmooth_errataRemainingVF⟩

/-- Counterexample for the zero-decay chemoattractant invariance equation (`D = τ = r = K = 1`,
`κ ≡ 0`): `errataRemainingCounterexampleVF` satisfies the second invariance equation identically on
every solution 2-jet (`flksJet2 1 1 1 1 0 J = 0`) and satisfies the true relation
`A - C + ξ_t = 0`, whereas the printed expression `A - C + τ C_t + κ(t) ξ_t` evaluates to `-1`. -/
theorem errata_det_remaining_counterexample :
    (∀ J : SystemJet2 2 2, flksJet2 1 1 1 1 (fun _ ↦ 0) J = 0 →
      errataRemainingCounterexampleVF.toVectorField.prolong2Action
        (fun J' ↦ flksJet2 1 1 1 1 (fun _ ↦ 0) J' 1) J = 0) ∧
    (∀ z : Fin 2 → ℝ,
      (-1 : ℝ) - (0 : ℝ) + 1 * spatialPartial 1 (fun _ : Fin 2 → ℝ ↦ (0 : ℝ)) z +
        (0 : ℝ) * deriv (fun t : ℝ ↦ t) (z 1) = -1 ∧
      (-1 : ℝ) ≠ 0 ∧
      (-1 : ℝ) - (0 : ℝ) + deriv (fun t : ℝ ↦ t) (z 1) = 0) := by
  have hζx : spatialPartial 0 (fun q : Fin 2 → ℝ ↦ q 0 / 2) = fun _ ↦ 1 / 2 := funext fun y ↦ by
    rw [show (fun q : Fin 2 → ℝ ↦ q 0 / 2) = fun q ↦ (1 / 2 : ℝ) * q 0 from funext fun _ ↦ by ring,
      spatialPartial_smul, spatialPartial_coord_self]; ring
  refine ⟨fun J hJ ↦ ?_, fun z ↦ by simp⟩
  have hsol1 := (flksJet2_eq_zero_iff 1 1 1 1 (fun _ ↦ 0) J).mp hJ |>.2
  rw [prolong2Action_flksJet2_one_of_affine_proj errataRemainingCounterexampleVF
    (ζ₀ := fun y ↦ y 0 / 2) (ξ₀ := fun t ↦ t) (A := fun _ ↦ -1) (B := fun _ ↦ 0)
    (C := fun _ ↦ 0) (E := fun _ ↦ 0) contDiff_const contDiff_const contDiff_const contDiff_const
    (fun _ _ ↦ rfl) (fun _ _ ↦ by simp [errataRemainingCounterexampleVF])
    (fun _ _ ↦ by simp [errataRemainingCounterexampleVF]) 1 1 1 1 J
    (differentiableAt_const 0) hsol1]
  have hζt : spatialPartial 1 (fun q : Fin 2 → ℝ ↦ q 0 / 2) J.1 = 0 := by simp [spatialPartial_def]
  simp only [hζx, hζt, spatialPartial_zero_fn, spatialPartial_const_fn, Pi.zero_apply, deriv_id'',
    deriv_const']
  ring

private lemma isSmooth_errataPosDecayVF :
    (⟨fun z _ ↦ ![z 0 / 2, z 1], fun z w ↦ ![-(z 1 + 1) * w 0, -z 1 * w 1]⟩ :
      SystemPdeVectorField 2 2).IsSmooth := by
  rw [SystemPdeVectorField.isSmooth_iff]
  have ht : ContDiff ℝ ∞ (fun r : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ r.1 1) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))).contDiff
  refine ⟨contDiff_pi.mpr fun i ↦ ?_, contDiff_pi.mpr fun i ↦ ?_⟩
  · fin_cases i
    · exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
        (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))).contDiff).div_const 2
    · exact ht
  · fin_cases i
    · exact (ht.add contDiff_const).neg.mul
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
          (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))).contDiff)
    · exact ht.neg.mul
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
          (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))).contDiff)

/-- Smooth point vector field `X = t ∂_t + (1/2) x ∂_x - (t + 1) u ∂_u - t v ∂_v` witnessing both
chemoattractant-equation misprints under strictly positive decay `κ ≡ 1 > 0`. -/
noncomputable def errataPosDecayCounterexampleVF : SmoothSystemPdeVectorField 2 2 :=
  ⟨⟨fun z _ ↦ ![z 0 / 2, z 1], fun z w ↦ ![-(z 1 + 1) * w 0, -z 1 * w 1]⟩,
    isSmooth_errataPosDecayVF⟩

/-- Under strictly positive constant decay `κ ≡ 1` (`D = τ = r = K = 1`),
`errataPosDecayCounterexampleVF` satisfies the second invariance equation identically on every
solution 2-jet (`flksJet2 1 1 1 1 1 J = 0`), while the printed seventh and eighth expressions
`C_{xx} - τ C_t - ξ κ_t` and `A - C + τ C_t + κ(t) ξ_t` evaluate to `1 ≠ 0` and `-1 ≠ 0`. -/
theorem errata_det_remaining_pos_decay_counterexample :
    (∀ J : SystemJet2 2 2, flksJet2 1 1 1 1 (fun _ ↦ 1) J = 0 →
      errataPosDecayCounterexampleVF.toVectorField.prolong2Action
        (fun J' ↦ flksJet2 1 1 1 1 (fun _ ↦ 1) J' 1) J = 0) ∧
    (∀ z : Fin 2 → ℝ,
      spatialPartial 0 (spatialPartial 0 (fun y : Fin 2 → ℝ ↦ -y 1)) z -
        1 * spatialPartial 1 (fun y : Fin 2 → ℝ ↦ -y 1) z -
        z 1 * deriv (fun _ : ℝ ↦ (1 : ℝ)) (z 1) = 1 ∧
      (-(z 1 + 1)) - (-z 1) + 1 * spatialPartial 1 (fun y : Fin 2 → ℝ ↦ -y 1) z +
        1 * deriv (fun t : ℝ ↦ t) (z 1) = -1) := by
  have hA : ContDiff ℝ ∞ (fun y : Fin 2 → ℝ ↦ -(y 1 + 1)) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.add contDiff_const).neg
  have hC : ContDiff ℝ ∞ (fun y : Fin 2 → ℝ ↦ -y 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.neg
  have hCx : spatialPartial 0 (fun q : Fin 2 → ℝ ↦ -q 1) = 0 :=
    funext fun y ↦ by simp [spatialPartial_def]
  have hCt : ∀ y : Fin 2 → ℝ, spatialPartial 1 (fun q : Fin 2 → ℝ ↦ -q 1) y = -1 := fun y ↦ by
    rw [spatialPartial_neg, spatialPartial_coord_self]
  have hζx : spatialPartial 0 (fun q : Fin 2 → ℝ ↦ q 0 / 2) = fun _ ↦ 1 / 2 := funext fun y ↦ by
    rw [show (fun q : Fin 2 → ℝ ↦ q 0 / 2) = fun q ↦ (1 / 2 : ℝ) * q 0 from funext fun _ ↦ by ring,
      spatialPartial_smul, spatialPartial_coord_self]; ring
  refine ⟨fun J hJ ↦ ?_, fun z ↦ ?_⟩
  · have hsol1 := (flksJet2_eq_zero_iff 1 1 1 1 (fun _ ↦ 1) J).mp hJ |>.2
    rw [prolong2Action_flksJet2_one_of_affine_proj errataPosDecayCounterexampleVF
      (ζ₀ := fun y ↦ y 0 / 2) (ξ₀ := fun t ↦ t) (A := fun y ↦ -(y 1 + 1)) (B := fun _ ↦ 0)
      (C := fun y ↦ -y 1) (E := fun _ ↦ 0) hA contDiff_const hC contDiff_const (fun _ _ ↦ rfl)
      (fun _ _ ↦ by simp [errataPosDecayCounterexampleVF])
      (fun _ _ ↦ by simp [errataPosDecayCounterexampleVF]) 1 1 1 1 J
      (differentiableAt_const 1) hsol1]
    have hζt : spatialPartial 1 (fun q : Fin 2 → ℝ ↦ q 0 / 2) J.1 = 0 := by
      simp [spatialPartial_def]
    simp only [hζx, hζt, hCx, hCt, spatialPartial_zero_fn, spatialPartial_const_fn, Pi.zero_apply,
      deriv_id'', deriv_const']
    ring
  · simp only [hCx, hCt, spatialPartial_zero_fn, Pi.zero_apply, deriv_const', deriv_id'']
    exact ⟨by ring, by ring⟩

/-! ### 5. Classifying relation and reduced form of smooth point symmetries -/

/-- Complete reduction of the FLKS determining equations: for positive parameters `D, τ, r, K > 0`
and smooth `κ`, every smooth point symmetry `X` of `flksJet2 D τ r K κ` has constant `ζ ≡ c₂`,
constant `ξ ≡ c₁`, vanishing `η ≡ 0`, and smooth time-only `φ(x, t, u, v) = g(t)` satisfying the
classifying relation `c₁ κ'(t) = 0` and the homogeneous ODE `τ g'(t) + κ(t) g(t) = 0`. -/
theorem determining_equations_solution {X : SmoothSystemPdeVectorField 2 2}
    {D τ r K : ℝ} (hD : 0 < D) (hτ : 0 < τ) (hr : 0 < r) (hK : 0 < K)
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hsym : IsSystemPde2SymmetryOn Set.univ X.toVectorField (flksJet2 D τ r K κ)) :
    ∃ (c₁ c₂ : ℝ) (g : ℝ → ℝ),
      ContDiff ℝ ∞ g ∧
      (∀ z w, X.toVectorField.xi z w 0 = c₂) ∧
      (∀ z w, X.toVectorField.xi z w 1 = c₁) ∧
      (∀ z w, X.toVectorField.eta z w 0 = 0) ∧
      (∀ z w, X.toVectorField.eta z w 1 = g (z 1)) ∧
      (∀ t : ℝ, c₁ * deriv κ t = 0) ∧
      (∀ t : ℝ, τ * deriv g t + κ t * g t = 0) := by
  have hκd : Differentiable ℝ κ := hκ.differentiable (by simp)
  rcases exists_affine_eta_of_flks_symmetry hD hτ hκd hsym with
    ⟨ζ₀, ξ₀, A, B, C, E, hζ₀, hξ₀, hA, hB, hC, hE, hxi, hη0, hη1⟩
  have hdet := fun z ↦
    affine_determining_system_of_flks_symmetry hτ hr hK hκd hsym hA hB hC hE hxi hη0 hη1 z
  have hζx : ∀ z, spatialPartial 0 ζ₀ z = 0 := fun z ↦ by
    rcases hdet z with ⟨h1, _, ⟨_, hξ_ζ⟩, _, _, _⟩; linarith
  have hξt : ∀ t : ℝ, deriv ξ₀ t = 0 := fun t ↦ by
    rcases hdet ![0, t] with ⟨_, _, ⟨_, hξ_ζ⟩, _, _, _⟩
    have hx := hζx ![0, t]; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hξ_ζ
    linarith
  have hC0 : ∀ z, C z = 0 := fun z ↦ by
    rcases hdet z with ⟨_, _, ⟨hC_ζ, _⟩, _, _, _⟩; have hx := hζx z; linarith
  have hB0 : ∀ z, B z = 0 := fun z ↦ (hdet z).2.2.2.1.1
  have hA0 : ∀ z, A z = 0 := fun z ↦ by
    have h := (hdet z).2.2.2.1.2; rw [hξt (z 1), add_zero] at h; exact h
  have hζt : ∀ z, spatialPartial 1 ζ₀ z = 0 := fun z ↦ by
    rcases hdet z with ⟨_, _, _, _, ⟨hζt_eq, _, _, _⟩, _⟩
    rw [show A = 0 from funext hA0, show spatialPartial 0 ζ₀ = 0 from funext hζx] at hζt_eq
    simp only [spatialPartial_zero_fn, Pi.zero_apply, mul_zero, add_zero, sub_zero] at hζt_eq
    exact hζt_eq
  have hEx : ∀ z, spatialPartial 0 E z = 0 := fun z ↦ (hdet z).2.2.2.2.1.2.2.1
  let c₁ : ℝ := ξ₀ 0
  let c₂ : ℝ := ζ₀ 0
  let g : ℝ → ℝ := fun t ↦ E ![0, t]
  have hg_cd : ContDiff ℝ ∞ g := by
    refine hE.comp (contDiff_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact contDiff_const
    · exact contDiff_id
  have hξ_const : ∀ t, ξ₀ t = c₁ :=
    fun t ↦ is_const_of_deriv_eq_zero (hξ₀.differentiable (by simp)) hξt t 0
  have hζ_const : ∀ z, ζ₀ z = c₂ := fun z ↦ by
    rw [eq_of_spatialPartial_zero_eq_zero hζ₀ hζx z,
      eq_of_spatialPartial_one_eq_zero hζ₀ hζt ![0, z 1]]
    congr 1; ext i; fin_cases i <;> rfl
  have hE_eq : ∀ z, E z = g (z 1) := fun z ↦ eq_of_spatialPartial_zero_eq_zero hE hEx z
  refine ⟨c₁, c₂, g, hg_cd, fun z w ↦ (congrFun (hxi z w) 0).trans (hζ_const z),
    fun z w ↦ (congrFun (hxi z w) 1).trans (hξ_const (z 1)),
    fun z w ↦ by rw [hη0 z w, hA0 z, hB0 z]; ring,
    fun z w ↦ by rw [hη1 z w, hC0 z, hE_eq z]; ring, fun t ↦ ?_, fun t ↦ ?_⟩
  · rcases hdet ![0, t] with ⟨_, _, _, _, _, ⟨_, hc, _⟩⟩
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc
    rw [show C = 0 from funext hC0, hξt t, hξ_const t] at hc
    simp only [spatialPartial_zero_fn, Pi.zero_apply, mul_zero, sub_zero, zero_sub,
      neg_eq_zero] at hc
    exact hc
  · rcases hdet ![0, t] with ⟨_, _, _, _, _, ⟨_, _, he⟩⟩
    have hExx : spatialPartial 0 (spatialPartial 0 E) ![0, t] = 0 := by
      rw [show spatialPartial 0 E = 0 from funext hEx]; simp
    have hEt : spatialPartial 1 E ![0, t] = deriv g t := by
      rw [show E = fun y : Fin 2 → ℝ ↦ g (y 1) from funext hE_eq]
      simpa using spatialPartial_one_time_fn (g := g) ![0, t]
    rw [hExx, hEt, hE_eq ![0, t], hB0 ![0, t]] at he
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at he
    linarith

/-- Sufficiency of the reduced generator ansatz: if `X` has constant `ζ ≡ c₂`, constant `ξ ≡ c₁`,
`η ≡ 0`, and smooth `φ(z, w) = g(z 1)` satisfying `c₁ κ'(t) = 0` and `τ g'(t) + κ(t) g(t) = 0`,
then `X` is an on-shell Lie point symmetry of `flksJet2 D τ r K κ` on `Set.univ`. -/
theorem isSystemPde2SymmetryOn_of_determining (X : SmoothSystemPdeVectorField 2 2)
    (D τ r K c₁ c₂ : ℝ) {κ g : ℝ → ℝ} (hκ : Differentiable ℝ κ) (hg : ContDiff ℝ ∞ g)
    (hxi0 : ∀ z w, X.toVectorField.xi z w 0 = c₂)
    (hxi1 : ∀ z w, X.toVectorField.xi z w 1 = c₁)
    (hη0 : ∀ z w, X.toVectorField.eta z w 0 = 0)
    (hη1 : ∀ z w, X.toVectorField.eta z w 1 = g (z 1))
    (hclass : ∀ t : ℝ, c₁ * deriv κ t = 0)
    (hode : ∀ t : ℝ, τ * deriv g t + κ t * g t = 0) :
    IsSystemPde2SymmetryOn Set.univ X.toVectorField (flksJet2 D τ r K κ) := by
  rw [isSystemPde2SymmetryOn_iff_symmSysJet2]
  intro z w₀ w₁ w₂ _ _ hΔ a
  have hxi : ∀ z' w', X.toVectorField.xi z' w' = ![(fun _ ↦ c₂) z', (fun _ ↦ c₁) (z' 1)] :=
    fun z' w' ↦ by ext m; fin_cases m; exacts [hxi0 z' w', hxi1 z' w']
  have hE : ContDiff ℝ ∞ (fun y : Fin 2 → ℝ ↦ g (y 1)) :=
    hg.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff
  have hEx : spatialPartial 0 (fun q : Fin 2 → ℝ ↦ g (q 1)) = 0 :=
    funext fun y ↦ by simp [spatialPartial_def]
  rcases prolong_affine_proj X (ζ₀ := fun _ ↦ c₂) (ξ₀ := fun _ ↦ c₁)
    (A := fun _ ↦ 0) (B := fun _ ↦ 0) (C := fun _ ↦ 0) (E := fun y ↦ g (y 1))
    contDiff_const contDiff_const contDiff_const hE hxi
    (fun z' w' ↦ by simp [hη0 z' w']) (fun z' w' ↦ by simp [hη1 z' w']) z w₀ w₁ w₂ with
    ⟨hp1_00, hp1_01, hp1_10, _, hp2_0, hp2_1⟩
  match a with
  | 0 =>
    rw [prolong2Action_flksJet2_zero]
    simp only [hp1_01, hp2_0, hp1_00, hp1_10, hp2_1, hη0, hEx, spatialPartial_zero_fn,
      spatialPartial_const_fn, Pi.zero_apply, deriv_const']
    ring
  | 1 =>
    have hsol1 := (flksJet2_eq_zero_iff D τ r K κ (z, w₀, w₁, w₂)).mp hΔ |>.2
    rw [prolong2Action_flksJet2_one_of_affine_proj X (ζ₀ := fun _ ↦ c₂) (ξ₀ := fun _ ↦ c₁)
      (A := fun _ ↦ 0) (B := fun _ ↦ 0) (C := fun _ ↦ 0) (E := fun y ↦ g (y 1))
      contDiff_const contDiff_const contDiff_const hE hxi
      (fun z' w' ↦ by simp [hη0 z' w']) (fun z' w' ↦ by simp [hη1 z' w']) D τ r K
      (z, w₀, w₁, w₂) (hκ (z 1)) hsol1]
    simp only [hEx, spatialPartial_zero_fn, spatialPartial_const_fn, Pi.zero_apply, deriv_const',
      spatialPartial_one_time_fn]
    linear_combination hode (z 1) + w₀ 1 * hclass (z 1)

end Papers.arxiv_2605_21394
