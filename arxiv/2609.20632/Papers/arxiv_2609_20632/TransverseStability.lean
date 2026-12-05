module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Muolo, Hiroya Nakao, Christian
   Bick, "Physical and emergent nonpairwise interactions in oscillator networks: from
   higher-order phase reduction to coupling design", arXiv:2609.20632,
   https://arxiv.org/abs/2609.20632. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20632.StabilityAndPhaseDiagram

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Mixed-Order ("1.5") Bistability & Engineered Bistability Suppression

Exact transverse Jacobian trace and determinant formulas for the mixed-order ("1.5") phase
reduction (`slMixedAsymPhase`) and the engineered mixed-order phase reduction
(`slEngineeredMixedPhase`) on three all-to-all coupled Stuart–Landau oscillators, proving:
1. Complete elimination of bistability (`engineered_no_bistability`) in the engineered system via
   the exact trace mirror identity $\mathrm{tr}(J_\perp^{\mathrm{twist}}) =
   -\frac{1}{2}\mathrm{tr}(J_\perp^{\mathrm{sync}})$.
2. Emergence of bistability at $\varrho = \pi / 2$ (`mixedAsym_bistable_at_pi_div_two`), the exact
   twisted stability threshold at $\varrho = 0$ (`mixedAsym_twisted_trace_zero_threshold`), and
   disappearance of the synchronized-only region for large $\eta$
   (`mixedAsym_twisted_stable_all_rho_of_eta_gt_eps`) in the mixed-order ("1.5") model.

## Main declarations

- `engineered_transverseTrace_sync_and_twisted`, `engineered_no_bistability`:
  exact transverse Jacobian traces of the engineered mixed-order phase reduction at `syncPhase 0`
  and `twistedPhase 0`, proving
  $\mathrm{tr}(J_\perp^{\mathrm{twist}}) = -\frac{1}{2}\mathrm{tr}(J_\perp^{\mathrm{sync}})$
  and zero bistability on $(\varrho, \varepsilon)$.
- `mixedAsym_bistable_at_pi_div_two`, `mixedAsym_twisted_trace_zero_threshold`,
  `mixedAsym_twisted_stable_all_rho_of_eta_gt_eps`:
  exact transverse stability thresholds and bistability analysis of the mixed-order ("1.5")
  phase reduction (`\label{fig:mixed_rho_eta}`, Results line 460, Methods lines 1450–1451).

## Source correspondence

- `main.tex` Results lines 451–461, 520–528 and Methods
  `"Details on the numerical methods"` (lines 1439–1452):
  `engineered_transverseTrace_sync_and_twisted`, `engineered_no_bistability`,
  `mixedAsym_bistable_at_pi_div_two`, `mixedAsym_twisted_trace_zero_threshold`,
  `mixedAsym_twisted_stable_all_rho_of_eta_gt_eps`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_20632

open scoped BigOperators
open Dynamics Filter Topology

section MixedAndEngineeredStability

private lemma sin_two_pi_div_three_val' : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_three]

private lemma cos_two_pi_div_three_val' : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]

private lemma sin_four_pi_div_three_val' : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
    Real.sin_pi_div_three]

private lemma cos_four_pi_div_three_val' : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
    Real.cos_pi_div_three]

private lemma cos_shift_thirds' (α : ℝ) :
    Real.cos (2 * Real.pi / 3 + α) + Real.cos (4 * Real.pi / 3 + α) = -Real.cos α := by
  rw [Real.cos_add, Real.cos_add, sin_two_pi_div_three_val', cos_two_pi_div_three_val',
    sin_four_pi_div_three_val', cos_four_pi_div_three_val']; ring

private lemma cos_shift_two_thirds' (α : ℝ) :
    Real.cos (4 * Real.pi / 3 + α) + Real.cos (8 * Real.pi / 3 + α) = -Real.cos α := by
  have h8 : Real.cos (8 * Real.pi / 3 + α) = Real.cos (2 * Real.pi / 3 + α) := by
    rw [show 8 * Real.pi / 3 + α = (2 * Real.pi / 3 + α) + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  rw [h8, add_comm]; exact cos_shift_thirds' α

private lemma hasDerivAt_coord_line' {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hf : ∀ θ, DifferentiableAt ℝ f θ) (θ v : Fin 3 → ℝ) (j : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ f (θ + s • v) j) ((fderiv ℝ f θ v) j) 0 := by
  have hline : HasDerivAt (fun s : ℝ ↦ θ + s • v) v 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add θ
  have hF0 : HasFDerivAt f (fderiv ℝ f θ) (θ + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using (hf θ).hasFDerivAt
  have hj : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) (f (θ + (0 : ℝ) • v)) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).hasFDerivAt
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
    (hj.comp (0 : ℝ) (hF0.comp (0 : ℝ) hline)).hasDerivAt

private lemma fderiv_coord_eq_of_hasDerivAt' {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {θ v : Fin 3 → ℝ}
    {j : Fin 3} {d : ℝ} (hf : DifferentiableAt ℝ f θ)
    (hd : HasDerivAt (fun s : ℝ ↦ f (θ + s • v) j) d 0) :
    (fderiv ℝ f θ v) j = d := by
  have hline : HasDerivAt (fun s : ℝ ↦ θ + s • v) v 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add θ
  have hF0 : HasFDerivAt f (fderiv ℝ f θ) (θ + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hf.hasFDerivAt
  have hj : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) (f (θ + (0 : ℝ) • v)) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).hasFDerivAt
  have hcomp : HasDerivAt (fun s : ℝ ↦ f (θ + s • v) j) ((fderiv ℝ f θ v) j) 0 := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      (hj.comp (0 : ℝ) (hF0.comp (0 : ℝ) hline)).hasDerivAt
  exact hcomp.unique hd

private lemma differentiableAt_slLinearPhase1' (p : StuartLandauOscillator)
    (w : Fin 3 → Fin 3 → ℝ) (ρ : ℝ) (θ : Fin 3 → ℝ) :
    DifferentiableAt ℝ (slLinearPhase1 p w ρ) θ := by
  refine differentiableAt_pi.mpr fun j ↦ ?_
  have hp (m : Fin 3) : DifferentiableAt ℝ (fun ϑ : Fin 3 → ℝ ↦ ϑ m) θ :=
    differentiableAt_pi.mp differentiableAt_id m
  have h1 : DifferentiableAt ℝ (fun ϑ : Fin 3 → ℝ ↦
      ∑ k : Fin 3, w j k * Real.sin (ρ + ϑ k - ϑ j)) θ := by
    refine DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.const_mul ?_ _
    exact (Real.differentiable_sin.differentiableAt).comp θ
      (((differentiableAt_const (ρ : ℝ)).fun_add (hp k)).fun_sub (hp j))
  have h2 : DifferentiableAt ℝ (fun ϑ : Fin 3 → ℝ ↦
      ∑ k : Fin 3, w j k * Real.cos (ρ + ϑ k - ϑ j)) θ := by
    refine DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.const_mul ?_ _
    exact (Real.differentiable_cos.differentiableAt).comp θ
      (((differentiableAt_const (ρ : ℝ)).fun_add (hp k)).fun_sub (hp j))
  simpa only [slLinearPhase1_apply] using h1.fun_sub (h2.const_mul (p.d / p.c))

private lemma differentiableAt_slLinearPhase2' (p : StuartLandauOscillator)
    (w : Fin 3 → Fin 3 → ℝ) (ρ : ℝ) (θ : Fin 3 → ℝ) :
    DifferentiableAt ℝ (slLinearPhase2 p w ρ) θ := by
  refine differentiableAt_pi.mpr fun j ↦ DifferentiableAt.const_mul ?_ _
  have hp (m : Fin 3) : DifferentiableAt ℝ (fun ϑ : Fin 3 → ℝ ↦ ϑ m) θ :=
    differentiableAt_pi.mp differentiableAt_id m
  refine (((DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.const_mul
    ((differentiableAt_const (Real.sin (2 * ρ))).fun_add
      ((Real.differentiable_sin.differentiableAt).comp θ
        (((hp k).fun_sub (hp j)).const_mul 2))) _).fun_add
    (DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.fun_sum fun l _ ↦
      DifferentiableAt.const_mul
        (((Real.differentiable_sin.differentiableAt).comp θ
          (((hp l).fun_sub (hp j)).fun_add (differentiableAt_const (2 * ρ)))).fun_add
          ((Real.differentiable_sin.differentiableAt).comp θ
            ((((hp k).const_mul 2).fun_sub (hp l)).fun_sub (hp j)))) _)).fun_sub
    (DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.const_mul
      ((Real.differentiable_sin.differentiableAt).comp θ
        ((((hp k).fun_sub (hp j)).const_mul 2).fun_add
          (differentiableAt_const (2 * ρ)))) _)).fun_sub
    (DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.fun_sum fun l _ ↦
      DifferentiableAt.const_mul
        ((Real.differentiable_sin.differentiableAt).comp θ
          ((((hp k).fun_add (hp l)).fun_sub ((hp j).const_mul 2)).fun_add
            (differentiableAt_const (2 * ρ)))) _)

private lemma differentiableAt_slEngineeredResidualPhase2' (p : StuartLandauOscillator)
    (w : Fin 3 → Fin 3 → ℝ) (ρ : ℝ) (θ : Fin 3 → ℝ) :
    DifferentiableAt ℝ (slEngineeredResidualPhase2 p w ρ) θ := by
  refine differentiableAt_pi.mpr fun j ↦ DifferentiableAt.const_mul ?_ _
  have hp (m : Fin 3) : DifferentiableAt ℝ (fun ϑ : Fin 3 → ℝ ↦ ϑ m) θ :=
    differentiableAt_pi.mp differentiableAt_id m
  refine ((DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.const_mul
    ((differentiableAt_const (Real.sin (2 * ρ))).fun_add
      ((Real.differentiable_sin.differentiableAt).comp θ
        (((hp k).fun_sub (hp j)).const_mul 2))) _).fun_sub
    (DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.const_mul
      ((Real.differentiable_sin.differentiableAt).comp θ
        ((((hp k).fun_sub (hp j)).const_mul 2).fun_add
          (differentiableAt_const (2 * ρ)))) _)).fun_add
    (DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.fun_sum fun l _ ↦
      DifferentiableAt.const_mul
        ((Real.differentiable_sin.differentiableAt).comp θ
          (((hp l).fun_sub (hp j)).fun_add (differentiableAt_const (2 * ρ)))) _)

private lemma differentiableAt_slAsymmetricCubicPhase1' (p : StuartLandauOscillator)
    (wAsym : Fin 3 → Fin 3 → Fin 3 → ℝ) (ξ : ℝ) (θ : Fin 3 → ℝ) :
    DifferentiableAt ℝ (slAsymmetricCubicPhase1 p wAsym ξ) θ := by
  refine differentiableAt_pi.mpr fun j ↦ DifferentiableAt.const_mul ?_ _
  have hp (m : Fin 3) : DifferentiableAt ℝ (fun ϑ : Fin 3 → ℝ ↦ ϑ m) θ :=
    differentiableAt_pi.mp differentiableAt_id m
  refine DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.fun_sum fun l _ ↦
    DifferentiableAt.const_mul ((Real.differentiable_sin.differentiableAt).comp θ
      (((((hp k).const_mul 2).fun_sub (hp l)).fun_sub (hp j)).fun_add
        (differentiableAt_const (p.phaseShift ξ)))) _

/-- Exact transverse Jacobian trace of the engineered mixed-order phase reduction
(`slEngineeredMixedPhase` at $d = 0$, $a = -c$, $\eta = \varepsilon^2 / (4a)$,
$w = \mathrm{allToAllUnitWeights}$) at `syncPhase 0` and `twistedPhase 0`, proving the exact
identity $\mathrm{tr}(J_\perp^{\mathrm{twist}}) = -\frac{1}{2} \mathrm{tr}(J_\perp^{\mathrm{sync}})$
and complete elimination of bistability across the $(\varrho, \varepsilon)$ plane
(`\label{fig:phase_diagram}`, Results line 527). -/
theorem engineered_transverseTrace_sync_and_twisted {p : StuartLandauOscillator} (hd : p.d = 0)
    (hR : p.a = -p.c) (ρ ε : ℝ) :
    let fEng := slEngineeredMixedPhase p allToAllUnitWeights ρ ε (ε ^ 2 / (4 * p.a))
    transverseTrace fEng (syncPhase 0) =
        -6 * (ε * Real.cos ρ + (ε ^ 2 / (4 * p.a)) * (2 - Real.cos (2 * ρ))) ∧
      transverseTrace fEng (twistedPhase 0) =
        3 * (ε * Real.cos ρ + (ε ^ 2 / (4 * p.a)) * (2 - Real.cos (2 * ρ))) ∧
      transverseTrace fEng (twistedPhase 0) =
        -(1 / 2 : ℝ) * transverseTrace fEng (syncPhase 0) := by
  intro fEng
  have hf_eq : fEng = fun θ j ↦ p.limitCycleFreq +
      ε * slLinearPhase1 p allToAllUnitWeights ρ θ j +
      ε ^ 2 * slEngineeredResidualPhase2 p allToAllUnitWeights ρ θ j := by
    ext θ j; exact congrFun (slEngineeredMixedPhase_eq_pairwise_residual hd hR _ ρ ε θ) j
  have hdiff (θ : Fin 3 → ℝ) : DifferentiableAt ℝ fEng θ := by
    rw [hf_eq]
    exact differentiableAt_pi.mpr fun j ↦
      ((differentiableAt_const (p.limitCycleFreq : ℝ)).fun_add
        ((differentiableAt_pi.mp (differentiableAt_slLinearPhase1' p _ ρ θ) j).const_mul ε)).fun_add
        ((differentiableAt_pi.mp (differentiableAt_slEngineeredResidualPhase2' p _ ρ θ) j).const_mul
          (ε ^ 2))
  have hres_deriv (θ v : Fin 3 → ℝ) (j : Fin 3) :
      (fderiv ℝ (slEngineeredResidualPhase2 p allToAllUnitWeights ρ) θ v) j =
        (1 / (4 * p.a)) * ∑ k ∈ Finset.univ.erase j,
          (2 * Real.cos (2 * (θ k - θ j)) - 2 * Real.cos (2 * (θ k - θ j) + 2 * ρ) +
            Real.cos (θ k - θ j + 2 * ρ)) * (v k - v j) := by
    refine fderiv_coord_eq_of_hasDerivAt'
      (differentiableAt_slEngineeredResidualPhase2' p allToAllUnitWeights ρ θ) ?_
    have heq : (fun s : ℝ ↦ slEngineeredResidualPhase2 p allToAllUnitWeights ρ (θ + s • v) j) =
        fun s : ℝ ↦ (1 / (4 * p.a)) * ∑ k ∈ Finset.univ.erase j,
          (Real.sin (2 * ρ) + Real.sin (2 * ((θ k + s * v k) - (θ j + s * v j))) -
            Real.sin (2 * ((θ k + s * v k) - (θ j + s * v j)) + 2 * ρ) +
            Real.sin ((θ k + s * v k) - (θ j + s * v j) + 2 * ρ)) := by
      ext s; simp only [slEngineeredResidualPhase2_apply, slMotifDiagC_def, slMotifDiagD_def,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      congr 1
      have h1 : (∑ k ∈ Finset.univ.erase j,
          allToAllUnitWeights j k * allToAllUnitWeights k j *
            (Real.sin (2 * ρ) + Real.sin (2 * (θ k + s * v k - (θ j + s * v j))))) =
          ∑ k ∈ Finset.univ.erase j,
            (Real.sin (2 * ρ) + Real.sin (2 * (θ k + s * v k - (θ j + s * v j)))) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hne : j ≠ k := (Finset.mem_erase.mp hk).1.symm
        simp [allToAllUnitWeights_apply, hne, hne.symm]
      have h2 : (∑ k ∈ Finset.univ.erase j,
          allToAllUnitWeights j k ^ 2 *
            Real.sin (2 * (θ k + s * v k - (θ j + s * v j)) + 2 * ρ)) =
          ∑ k ∈ Finset.univ.erase j,
            Real.sin (2 * (θ k + s * v k - (θ j + s * v j)) + 2 * ρ) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hne : j ≠ k := (Finset.mem_erase.mp hk).1.symm
        simp [allToAllUnitWeights_apply, hne]
      have h3 : (∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k,
          allToAllUnitWeights j k * allToAllUnitWeights k l *
            Real.sin (θ l + s * v l - (θ j + s * v j) + 2 * ρ)) =
          ∑ k ∈ Finset.univ.erase j,
            Real.sin (θ k + s * v k - (θ j + s * v j) + 2 * ρ) := by
        fin_cases j
        · simp only [Fin.zero_eta]
          have he0 : (Finset.univ.erase (0 : Fin 3) : Finset (Fin 3)) = {1, 2} := by decide
          have he01 : ({1, 2} : Finset (Fin 3)).erase 1 = {2} := by decide
          have he02 : ({1, 2} : Finset (Fin 3)).erase 2 = {1} := by decide
          rw [he0, Finset.sum_pair (by decide), Finset.sum_pair (by decide), he01, he02,
            Finset.sum_singleton, Finset.sum_singleton]
          simp [allToAllUnitWeights_apply, add_comm]
        · simp only [Fin.mk_one]
          have he1 : (Finset.univ.erase (1 : Fin 3) : Finset (Fin 3)) = {0, 2} := by decide
          have he10 : ({0, 2} : Finset (Fin 3)).erase 0 = {2} := by decide
          have he12 : ({0, 2} : Finset (Fin 3)).erase 2 = {0} := by decide
          rw [he1, Finset.sum_pair (by decide), Finset.sum_pair (by decide), he10, he12,
            Finset.sum_singleton, Finset.sum_singleton]
          simp [allToAllUnitWeights_apply, add_comm]
        · simp only [Fin.reduceFinMk]
          have he2 : (Finset.univ.erase (2 : Fin 3) : Finset (Fin 3)) = {0, 1} := by decide
          have he20 : ({0, 1} : Finset (Fin 3)).erase 0 = {1} := by decide
          have he21 : ({0, 1} : Finset (Fin 3)).erase 1 = {0} := by decide
          rw [he2, Finset.sum_pair (by decide), Finset.sum_pair (by decide), he20, he21,
            Finset.sum_singleton, Finset.sum_singleton]
          simp [allToAllUnitWeights_apply, add_comm]
      rw [h1, h2, h3, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    rw [heq]
    refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun k _ ↦ ?_)
    have hdiff_arg :
        HasDerivAt (fun s : ℝ ↦ (θ k + s * v k) - (θ j + s * v j)) (v k - v j) 0 := by
      have hk : HasDerivAt (fun s : ℝ ↦ θ k + s * v k) (v k) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (v k)).const_add (θ k)
      have hj : HasDerivAt (fun s : ℝ ↦ θ j + s * v j) (v j) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (v j)).const_add (θ j)
      exact hk.fun_sub hj
    have hd1 : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * ((θ k + s * v k) - (θ j + s * v j))))
        (Real.cos (2 * (θ k - θ j)) * (2 * (v k - v j))) 0 := by
      simpa [show 2 * ((θ k + 0 * v k) - (θ j + 0 * v j)) = 2 * (θ k - θ j) by ring] using
        (hdiff_arg.const_mul 2).sin
    have hd2 :
        HasDerivAt (fun s : ℝ ↦ Real.sin (2 * ((θ k + s * v k) - (θ j + s * v j)) + 2 * ρ))
          (Real.cos (2 * (θ k - θ j) + 2 * ρ) * (2 * (v k - v j))) 0 := by
      simpa [show 2 * ((θ k + 0 * v k) - (θ j + 0 * v j)) + 2 * ρ =
        2 * (θ k - θ j) + 2 * ρ by ring] using ((hdiff_arg.const_mul 2).add_const (2 * ρ)).sin
    have hd3 : HasDerivAt (fun s : ℝ ↦ Real.sin ((θ k + s * v k) - (θ j + s * v j) + 2 * ρ))
        (Real.cos (θ k - θ j + 2 * ρ) * (v k - v j)) 0 := by
      simpa [show (θ k + 0 * v k) - (θ j + 0 * v j) + 2 * ρ = θ k - θ j + 2 * ρ by ring] using
        (hdiff_arg.add_const (2 * ρ)).sin
    have hc : HasDerivAt (fun _ : ℝ ↦ Real.sin (2 * ρ)) 0 0 := hasDerivAt_const 0 _
    simpa [sub_eq_add_neg, add_mul, sub_mul, mul_assoc, mul_left_comm] using
      ((hc.fun_add hd1).fun_sub hd2).fun_add hd3
  have hfderiv_eng (θ v : Fin 3 → ℝ) (j : Fin 3) :
      (fderiv ℝ fEng θ v) j =
        ε * (fderiv ℝ (slLinearPhase1 p allToAllUnitWeights ρ) θ v) j +
          ε ^ 2 * (fderiv ℝ (slEngineeredResidualPhase2 p allToAllUnitWeights ρ) θ v) j := by
    refine fderiv_coord_eq_of_hasDerivAt' (hdiff θ) ?_
    have hj1 := hasDerivAt_coord_line'
      (differentiableAt_slLinearPhase1' p allToAllUnitWeights ρ) θ v j
    have hj2 := hasDerivAt_coord_line'
      (differentiableAt_slEngineeredResidualPhase2' p allToAllUnitWeights ρ) θ v j
    have hfun : (fun s : ℝ ↦ fEng (θ + s • v) j) = fun s : ℝ ↦
        p.limitCycleFreq + ε * slLinearPhase1 p allToAllUnitWeights ρ (θ + s • v) j +
          ε ^ 2 * slEngineeredResidualPhase2 p allToAllUnitWeights ρ (θ + s • v) j := by
      ext s; exact congrFun (congrFun hf_eq (θ + s • v)) j
    rw [hfun]
    exact ((hj1.const_mul ε).const_add p.limitCycleFreq).fun_add (hj2.const_mul (ε ^ 2))
  have hs_e1 : (fderiv ℝ fEng (syncPhase 0) transverseBasis1) 0 =
      -3 * (ε * Real.cos ρ + (ε ^ 2 / (4 * p.a)) * (2 - Real.cos (2 * ρ))) := by
    rw [hfderiv_eng, fderiv_slLinearPhase1_allToAll hd, hres_deriv]
    have he0 : (Finset.univ.erase (0 : Fin 3) : Finset (Fin 3)) = {1, 2} := by decide
    rw [he0, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    simp [syncPhase_apply, transverseBasis1_def]
    ring
  have hs_e2 : (fderiv ℝ fEng (syncPhase 0) transverseBasis2) 2 =
      3 * (ε * Real.cos ρ + (ε ^ 2 / (4 * p.a)) * (2 - Real.cos (2 * ρ))) := by
    rw [hfderiv_eng, fderiv_slLinearPhase1_allToAll hd, hres_deriv]
    have he2 : (Finset.univ.erase (2 : Fin 3) : Finset (Fin 3)) = {0, 1} := by decide
    rw [he2, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    simp [syncPhase_apply, transverseBasis2_def]
    ring
  have h1 : transverseTrace fEng (syncPhase 0) =
      -6 * (ε * Real.cos ρ + (ε ^ 2 / (4 * p.a)) * (2 - Real.cos (2 * ρ))) := by
    simp only [transverseTrace_def, hs_e1, hs_e2]; ring
  have ht_e1 : (fderiv ℝ fEng (twistedPhase 0) transverseBasis1) 0 =
      ε * (-2 * Real.cos (2 * Real.pi / 3 + ρ) - Real.cos (4 * Real.pi / 3 + ρ)) +
        (ε ^ 2 / (4 * p.a)) *
          ((2 * Real.cos (4 * Real.pi / 3) - 2 * Real.cos (4 * Real.pi / 3 + 2 * ρ) +
              Real.cos (2 * Real.pi / 3 + 2 * ρ)) * (-2) +
            (2 * Real.cos (8 * Real.pi / 3) - 2 * Real.cos (8 * Real.pi / 3 + 2 * ρ) +
              Real.cos (4 * Real.pi / 3 + 2 * ρ)) * (-1)) := by
    rw [hfderiv_eng, fderiv_slLinearPhase1_allToAll hd, hres_deriv]
    have he0 : (Finset.univ.erase (0 : Fin 3) : Finset (Fin 3)) = {1, 2} := by decide
    rw [he0, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    have hb0 : transverseBasis1 0 = 1 := rfl
    have hb1 : transverseBasis1 1 = -1 := rfl
    have hb2 : transverseBasis1 2 = 0 := rfl
    simp only [twistedPhase_zero, twistedPhase_one, twistedPhase_two, hb0, hb1, hb2,
      zero_add, sub_zero]
    have ha1 : 2 * (2 * Real.pi / 3) = 4 * Real.pi / 3 := by ring
    have ha3 : 2 * (4 * Real.pi / 3) = 8 * Real.pi / 3 := by ring
    rw [ha1, ha3]; ring
  have ht_e2 : (fderiv ℝ fEng (twistedPhase 0) transverseBasis2) 2 =
      ε * (Real.cos (2 * Real.pi / 3 + ρ) + 2 * Real.cos (4 * Real.pi / 3 + ρ)) +
        (ε ^ 2 / (4 * p.a)) *
          ((2 * Real.cos (4 * Real.pi / 3) - 2 * Real.cos (4 * Real.pi / 3 + 2 * ρ) +
              Real.cos (2 * Real.pi / 3 + 2 * ρ)) * 1 +
            (2 * Real.cos (8 * Real.pi / 3) - 2 * Real.cos (8 * Real.pi / 3 + 2 * ρ) +
              Real.cos (4 * Real.pi / 3 + 2 * ρ)) * 2) := by
    rw [hfderiv_eng, fderiv_slLinearPhase1_allToAll hd, hres_deriv]
    have he2 : (Finset.univ.erase (2 : Fin 3) : Finset (Fin 3)) = {0, 1} := by decide
    rw [he2, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    have hb0 : transverseBasis2 0 = 0 := rfl
    have hb1 : transverseBasis2 1 = 1 := rfl
    have hb2 : transverseBasis2 2 = -1 := rfl
    simp only [twistedPhase_zero, twistedPhase_one, twistedPhase_two, hb0, hb1, hb2, zero_add]
    have ha1 : 0 - 4 * Real.pi / 3 + ρ = (2 * Real.pi / 3 + ρ) - 2 * Real.pi := by ring
    have ha2 : 2 * Real.pi / 3 - 4 * Real.pi / 3 + ρ =
        (4 * Real.pi / 3 + ρ) - 2 * Real.pi := by ring
    have ha3 : 2 * (0 - 4 * Real.pi / 3) = 4 * Real.pi / 3 - 4 * Real.pi := by ring
    have ha5 : 2 * (2 * Real.pi / 3 - 4 * Real.pi / 3) = 8 * Real.pi / 3 - 4 * Real.pi := by ring
    have h4pi (x : ℝ) : Real.cos (x - 4 * Real.pi) = Real.cos x := by
      rw [show x - 4 * Real.pi = (x - 2 * Real.pi) - 2 * Real.pi by ring,
        Real.cos_sub_two_pi, Real.cos_sub_two_pi]
    have h4pi1 : Real.cos (4 * Real.pi / 3 - 4 * Real.pi + 2 * ρ) =
        Real.cos (4 * Real.pi / 3 + 2 * ρ) := by
      rw [show 4 * Real.pi / 3 - 4 * Real.pi + 2 * ρ =
        (4 * Real.pi / 3 + 2 * ρ - 2 * Real.pi) - 2 * Real.pi by ring,
        Real.cos_sub_two_pi, Real.cos_sub_two_pi]
    have h4pi2 : Real.cos (8 * Real.pi / 3 - 4 * Real.pi + 2 * ρ) =
        Real.cos (8 * Real.pi / 3 + 2 * ρ) := by
      rw [show 8 * Real.pi / 3 - 4 * Real.pi + 2 * ρ =
        (8 * Real.pi / 3 + 2 * ρ - 2 * Real.pi) - 2 * Real.pi by ring,
        Real.cos_sub_two_pi, Real.cos_sub_two_pi]
    have ha7 : 0 - 4 * Real.pi / 3 + 2 * ρ = (2 * Real.pi / 3 + 2 * ρ) - 2 * Real.pi := by ring
    have ha8 : 2 * Real.pi / 3 - 4 * Real.pi / 3 + 2 * ρ =
        (4 * Real.pi / 3 + 2 * ρ) - 2 * Real.pi := by ring
    rw [ha1, ha2, ha3, ha5, ha7, ha8, Real.cos_sub_two_pi, Real.cos_sub_two_pi,
      Real.cos_sub_two_pi, Real.cos_sub_two_pi, h4pi, h4pi, h4pi1, h4pi2]
    ring
  have hc1 := cos_shift_thirds' ρ
  have hc2 := cos_shift_thirds' (2 * ρ)
  have hc3 := cos_shift_two_thirds' (2 * ρ)
  have hc4 : Real.cos (4 * Real.pi / 3) + Real.cos (8 * Real.pi / 3) = -1 := by
    simpa using cos_shift_two_thirds' 0
  have h2 : transverseTrace fEng (twistedPhase 0) =
      3 * (ε * Real.cos ρ + (ε ^ 2 / (4 * p.a)) * (2 - Real.cos (2 * ρ))) := by
    simp only [transverseTrace_def, ht_e1, ht_e2]
    linear_combination -3 * ε * hc1 - 6 * (ε ^ 2 / (4 * p.a)) * hc4 +
      6 * (ε ^ 2 / (4 * p.a)) * hc3 - 3 * (ε ^ 2 / (4 * p.a)) * hc2
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]; ring

/-- Complete suppression of bistability in the engineered mixed-order phase reduction
(`\label{fig:phase_diagram}`, Results line 527): across the entire $(\varrho, \varepsilon)$ plane,
`syncPhase 0` and `twistedPhase 0` can never be simultaneously linearly stable. -/
theorem engineered_no_bistability {p : StuartLandauOscillator} (hd : p.d = 0)
    (hR : p.a = -p.c) (ρ ε : ℝ) :
    let fEng := slEngineeredMixedPhase p allToAllUnitWeights ρ ε (ε ^ 2 / (4 * p.a))
    ¬(IsTransverseLinearlyStable fEng (syncPhase 0) ∧
      IsTransverseLinearlyStable fEng (twistedPhase 0)) := by
  intro fEng ⟨⟨hs, _⟩, ⟨ht, _⟩⟩
  obtain ⟨_, _, hrel⟩ := engineered_transverseTrace_sync_and_twisted hd hR ρ ε
  linarith

private lemma fin3_sum_erase' (j : Fin 3) (g : Fin 3 → ℝ) :
    ∑ k ∈ Finset.univ.erase j, g k =
      match j with
      | 0 => g 1 + g 2
      | 1 => g 0 + g 2
      | 2 => g 0 + g 1 := by
  fin_cases j
  · have h : (Finset.univ.erase (0 : Fin 3) : Finset (Fin 3)) = {1, 2} := by decide
    simp only [Fin.zero_eta]; rw [h, Finset.sum_pair (by decide)]
  · have h : (Finset.univ.erase (1 : Fin 3) : Finset (Fin 3)) = {0, 2} := by decide
    simp only [Fin.mk_one]; rw [h, Finset.sum_pair (by decide)]
  · have h : (Finset.univ.erase (2 : Fin 3) : Finset (Fin 3)) = {0, 1} := by decide
    simp only [Fin.reduceFinMk]; rw [h, Finset.sum_pair (by decide)]

private lemma fin3_sum_erase_erase' (j : Fin 3) (g : Fin 3 → Fin 3 → ℝ) :
    ∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k, g k l =
      match j with
      | 0 => g 1 2 + g 2 1
      | 1 => g 0 2 + g 2 0
      | 2 => g 0 1 + g 1 0 := by
  fin_cases j
  · have h : (Finset.univ.erase (0 : Fin 3) : Finset (Fin 3)) = {1, 2} := by decide
    have h1 : ({1, 2} : Finset (Fin 3)).erase 1 = {2} := by decide
    have h2 : ({1, 2} : Finset (Fin 3)).erase 2 = {1} := by decide
    simp only [Fin.zero_eta]
    rw [h, Finset.sum_pair (by decide), h1, h2, Finset.sum_singleton, Finset.sum_singleton]
  · have h : (Finset.univ.erase (1 : Fin 3) : Finset (Fin 3)) = {0, 2} := by decide
    have h0 : ({0, 2} : Finset (Fin 3)).erase 0 = {2} := by decide
    have h2 : ({0, 2} : Finset (Fin 3)).erase 2 = {0} := by decide
    simp only [Fin.mk_one]
    rw [h, Finset.sum_pair (by decide), h0, h2, Finset.sum_singleton, Finset.sum_singleton]
  · have h : (Finset.univ.erase (2 : Fin 3) : Finset (Fin 3)) = {0, 1} := by decide
    have h0 : ({0, 1} : Finset (Fin 3)).erase 0 = {1} := by decide
    have h1 : ({0, 1} : Finset (Fin 3)).erase 1 = {0} := by decide
    simp only [Fin.reduceFinMk]
    rw [h, Finset.sum_pair (by decide), h0, h1, Finset.sum_singleton, Finset.sum_singleton]

private lemma slMixedAsymPhase_allToAll_stability_formulas {p : StuartLandauOscillator}
    (hd : p.d = 0) (hR : p.a = -p.c) (ρ ε η : ℝ) :
    let fMix := slMixedAsymPhase p allToAllUnitWeights (fun _ _ _ ↦ 1) ρ 0 ε η
    let A := (3 / 2 : ℝ) * ε * Real.cos ρ + (9 * ε ^ 2 / (8 * p.a)) * Real.cos (2 * ρ) - 3 * η
    let B := (Real.sqrt 3 / 2 : ℝ) * ε * Real.sin ρ +
      (3 * Real.sqrt 3 * ε ^ 2 / (8 * p.a)) * Real.sin (2 * ρ)
    transverseTrace fMix (syncPhase 0) =
        -6 * (ε * Real.cos ρ + (3 * ε ^ 2 / (4 * p.a)) * (1 - Real.cos (2 * ρ)) + η) ∧
      transverseDet fMix (syncPhase 0) =
        9 * (ε * Real.cos ρ + (3 * ε ^ 2 / (4 * p.a)) * (1 - Real.cos (2 * ρ)) + η) ^ 2 ∧
      transverseTrace fMix (twistedPhase 0) =
        3 * ε * Real.cos ρ + (9 * ε ^ 2 / (4 * p.a)) * Real.cos (2 * ρ) - 6 * η ∧
      transverseDet fMix (twistedPhase 0) = A ^ 2 + 3 * B ^ 2 := by
  intro fMix A B
  have hunit : p.limitCycleRadius ^ 2 * p.phaseGain = 1 := by
    rw [sq_limitCycleRadius, phaseGain_of_d_eq_zero hd, hR, neg_neg, div_self p.c_ne_zero, mul_one]
  have hdiff (θ : Fin 3 → ℝ) : DifferentiableAt ℝ fMix θ :=
    differentiableAt_pi.mpr fun j ↦
      (((differentiableAt_const (p.limitCycleFreq : ℝ)).fun_add
        ((differentiableAt_pi.mp (differentiableAt_slLinearPhase1' p _ ρ θ) j).const_mul ε)).fun_add
        ((differentiableAt_pi.mp (differentiableAt_slLinearPhase2' p _ ρ θ) j).const_mul
          (ε ^ 2))).fun_add
        ((differentiableAt_pi.mp
          (differentiableAt_slAsymmetricCubicPhase1' p _ 0 θ) j).const_mul η)
  have hasym_deriv (θ v : Fin 3 → ℝ) (j : Fin 3) :
      (fderiv ℝ (slAsymmetricCubicPhase1 p (fun _ _ _ ↦ 1) 0) θ v) j =
        ∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k,
          Real.cos (2 * θ k - θ l - θ j) * (2 * v k - v l - v j) := by
    refine fderiv_coord_eq_of_hasDerivAt'
      (differentiableAt_slAsymmetricCubicPhase1' p _ 0 θ) ?_
    have heq : (fun s : ℝ ↦ slAsymmetricCubicPhase1 p (fun _ _ _ ↦ 1) 0 (θ + s • v) j) =
        fun s : ℝ ↦ ∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k,
          Real.sin (2 * (θ k + s * v k) - (θ l + s * v l) - (θ j + s * v j)) := by
      ext s; simp only [slAsymmetricCubicPhase1_apply, hunit, phaseShift_of_d_eq_zero hd,
        one_mul, add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [heq]
    refine HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun l _ ↦ ?_
    have hdarg :
        HasDerivAt (fun s : ℝ ↦ 2 * (θ k + s * v k) - (θ l + s * v l) - (θ j + s * v j))
          (2 * v k - v l - v j) 0 := by
      have hk : HasDerivAt (fun s : ℝ ↦ θ k + s * v k) (v k) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (v k)).const_add (θ k)
      have hl : HasDerivAt (fun s : ℝ ↦ θ l + s * v l) (v l) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (v l)).const_add (θ l)
      have hj : HasDerivAt (fun s : ℝ ↦ θ j + s * v j) (v j) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (v j)).const_add (θ j)
      exact ((hk.const_mul 2).fun_sub hl).fun_sub hj
    simpa [show 2 * (θ k + 0 * v k) - (θ l + 0 * v l) - (θ j + 0 * v j) =
      2 * θ k - θ l - θ j by ring] using hdarg.sin
  have hlin2_deriv (θ v : Fin 3 → ℝ) (j : Fin 3) :
      (fderiv ℝ (slLinearPhase2 p allToAllUnitWeights ρ) θ v) j =
        (1 / (4 * p.a)) *
          ((∑ k ∈ Finset.univ.erase j,
              2 * Real.cos (2 * (θ k - θ j)) * (v k - v j)) +
            (∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k,
              (Real.cos (θ l - θ j + 2 * ρ) * (v l - v j) +
                Real.cos (2 * θ k - θ l - θ j) * (2 * v k - v l - v j))) -
            (∑ k ∈ Finset.univ.erase j,
              2 * Real.cos (2 * (θ k - θ j) + 2 * ρ) * (v k - v j)) -
            (∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k,
              Real.cos (θ k + θ l - 2 * θ j + 2 * ρ) * (v k + v l - 2 * v j))) := by
    refine fderiv_coord_eq_of_hasDerivAt' (differentiableAt_slLinearPhase2' p _ ρ θ) ?_
    have heq : (fun s : ℝ ↦ slLinearPhase2 p allToAllUnitWeights ρ (θ + s • v) j) =
        fun s : ℝ ↦ (1 / (4 * p.a)) *
          ((∑ k ∈ Finset.univ.erase j,
              (Real.sin (2 * ρ) + Real.sin (2 * ((θ k + s * v k) - (θ j + s * v j))))) +
            (∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k,
              (Real.sin ((θ l + s * v l) - (θ j + s * v j) + 2 * ρ) +
                Real.sin (2 * (θ k + s * v k) - (θ l + s * v l) - (θ j + s * v j)))) -
            (∑ k ∈ Finset.univ.erase j,
              Real.sin (2 * ((θ k + s * v k) - (θ j + s * v j)) + 2 * ρ)) -
            (∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k,
              Real.sin ((θ k + s * v k) + (θ l + s * v l) -
                2 * (θ j + s * v j) + 2 * ρ))) := by
      ext s
      simp only [slLinearPhase2_apply, slMotifDiagC_def, slMotifPathC_def, slMotifDiagD_def,
        slMotifSymD_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      congr 1
      have hw1 : ∀ k ∈ Finset.univ.erase j,
          allToAllUnitWeights j k * allToAllUnitWeights k j = 1 := fun k hk ↦ by
        have hne : j ≠ k := (Finset.mem_erase.mp hk).1.symm
        simp [allToAllUnitWeights_apply, hne, hne.symm]
      have hw2 : ∀ k ∈ Finset.univ.erase j, allToAllUnitWeights j k ^ 2 = 1 := fun k hk ↦ by
        have hne : j ≠ k := (Finset.mem_erase.mp hk).1.symm
        simp [allToAllUnitWeights_apply, hne]
      have hw3 : ∀ k ∈ Finset.univ.erase j, ∀ l ∈ (Finset.univ.erase j).erase k,
          allToAllUnitWeights j k * allToAllUnitWeights k l = 1 := fun k hk l hl ↦ by
        have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
        have hkl : k ≠ l := (Finset.mem_erase.mp hl).1.symm
        simp [allToAllUnitWeights_apply, hjk, hkl]
      have hw4 : ∀ k ∈ Finset.univ.erase j, ∀ l ∈ (Finset.univ.erase j).erase k,
          allToAllUnitWeights j k * allToAllUnitWeights j l = 1 := fun k hk l hl ↦ by
        have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
        have hjl : j ≠ l := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1.symm
        simp [allToAllUnitWeights_apply, hjk, hjl]
      refine congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
      · exact Finset.sum_congr rfl fun k hk ↦ by rw [hw1 k hk, one_mul]
      · exact Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun l hl ↦ by
          rw [hw3 k hk l hl, one_mul]
      · exact Finset.sum_congr rfl fun k hk ↦ by rw [hw2 k hk, one_mul]
      · exact Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun l hl ↦ by
          rw [hw4 k hk l hl, one_mul]
    rw [heq]
    have hpt (m : Fin 3) : HasDerivAt (fun s : ℝ ↦ θ m + s * v m) (v m) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (v m)).const_add (θ m)
    refine HasDerivAt.const_mul _ ((((HasDerivAt.fun_sum fun k _ ↦ ?_).fun_add
      (HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun l _ ↦ ?_)).fun_sub
      (HasDerivAt.fun_sum fun k _ ↦ ?_)).fun_sub
      (HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun l _ ↦ ?_))
    · simpa [show 2 * ((θ k + 0 * v k) - (θ j + 0 * v j)) = 2 * (θ k - θ j) by ring,
        mul_left_comm, mul_assoc] using
        (hasDerivAt_const 0 (Real.sin (2 * ρ))).fun_add
          ((((hpt k).fun_sub (hpt j)).const_mul 2).sin)
    · simpa [show (θ l + 0 * v l) - (θ j + 0 * v j) + 2 * ρ = θ l - θ j + 2 * ρ by ring,
        show 2 * (θ k + 0 * v k) - (θ l + 0 * v l) - (θ j + 0 * v j) = 2 * θ k - θ l - θ j by ring]
        using (((hpt l).fun_sub (hpt j)).add_const (2 * ρ)).sin.fun_add
          ((((hpt k).const_mul 2).fun_sub (hpt l)).fun_sub (hpt j)).sin
    · simpa [show 2 * ((θ k + 0 * v k) - (θ j + 0 * v j)) + 2 * ρ =
        2 * (θ k - θ j) + 2 * ρ by ring, mul_left_comm, mul_assoc] using
        ((((hpt k).fun_sub (hpt j)).const_mul 2).add_const (2 * ρ)).sin
    · simpa [show (θ k + 0 * v k) + (θ l + 0 * v l) - 2 * (θ j + 0 * v j) + 2 * ρ =
        θ k + θ l - 2 * θ j + 2 * ρ by ring] using
        ((((hpt k).fun_add (hpt l)).fun_sub ((hpt j).const_mul 2)).add_const (2 * ρ)).sin
  have hfderiv_mix (θ v : Fin 3 → ℝ) (j : Fin 3) :
      (fderiv ℝ fMix θ v) j =
        ε * (fderiv ℝ (slLinearPhase1 p allToAllUnitWeights ρ) θ v) j +
          ε ^ 2 * (fderiv ℝ (slLinearPhase2 p allToAllUnitWeights ρ) θ v) j +
          η * (fderiv ℝ (slAsymmetricCubicPhase1 p (fun _ _ _ ↦ 1) 0) θ v) j := by
    refine fderiv_coord_eq_of_hasDerivAt' (hdiff θ) ?_
    have hj1 := hasDerivAt_coord_line'
      (differentiableAt_slLinearPhase1' p allToAllUnitWeights ρ) θ v j
    have hj2 := hasDerivAt_coord_line'
      (differentiableAt_slLinearPhase2' p allToAllUnitWeights ρ) θ v j
    have hj3 := hasDerivAt_coord_line'
      (differentiableAt_slAsymmetricCubicPhase1' p (fun _ _ _ ↦ 1) 0) θ v j
    exact (((hj1.const_mul ε).const_add p.limitCycleFreq).fun_add
      (hj2.const_mul (ε ^ 2))).fun_add (hj3.const_mul η)
  have hs_e1_0 : (fderiv ℝ fMix (syncPhase 0) transverseBasis1) 0 =
      -3 * (ε * Real.cos ρ + (3 * ε ^ 2 / (4 * p.a)) * (1 - Real.cos (2 * ρ)) + η) := by
    rw [hfderiv_mix, fderiv_slLinearPhase1_allToAll hd, hlin2_deriv, hasym_deriv]
    simp only [fin3_sum_erase_erase']
    simp only [fin3_sum_erase', syncPhase_apply, sub_self, mul_zero,
      zero_add, Real.cos_zero, transverseBasis1_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  have hs_e1_2 : (fderiv ℝ fMix (syncPhase 0) transverseBasis1) 2 = 0 := by
    rw [hfderiv_mix, fderiv_slLinearPhase1_allToAll hd, hlin2_deriv, hasym_deriv]
    simp only [fin3_sum_erase_erase']
    simp only [fin3_sum_erase', syncPhase_apply, sub_self, mul_zero,
      zero_add, Real.cos_zero, transverseBasis1_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  have hs_e2_0 : (fderiv ℝ fMix (syncPhase 0) transverseBasis2) 0 = 0 := by
    rw [hfderiv_mix, fderiv_slLinearPhase1_allToAll hd, hlin2_deriv, hasym_deriv]
    simp only [fin3_sum_erase_erase']
    simp only [fin3_sum_erase', syncPhase_apply, sub_self, mul_zero,
      zero_add, Real.cos_zero, transverseBasis2_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  have hs_e2_2 : (fderiv ℝ fMix (syncPhase 0) transverseBasis2) 2 =
      3 * (ε * Real.cos ρ + (3 * ε ^ 2 / (4 * p.a)) * (1 - Real.cos (2 * ρ)) + η) := by
    rw [hfderiv_mix, fderiv_slLinearPhase1_allToAll hd, hlin2_deriv, hasym_deriv]
    simp only [fin3_sum_erase_erase']
    simp only [fin3_sum_erase', syncPhase_apply, sub_self, mul_zero,
      zero_add, Real.cos_zero, transverseBasis2_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  have hcos_2pi (x : ℝ) : Real.cos (x + 2 * Real.pi) = Real.cos x := Real.cos_add_two_pi x
  have hcos_sub_2pi (x : ℝ) : Real.cos (x - 2 * Real.pi) = Real.cos x := Real.cos_sub_two_pi x
  have hcos_sub_4pi (x : ℝ) : Real.cos (x - 4 * Real.pi) = Real.cos x := by
    rw [show x - 4 * Real.pi = (x - 2 * Real.pi) - 2 * Real.pi by ring,
      Real.cos_sub_two_pi, Real.cos_sub_two_pi]
  have hc_2p_r : Real.cos (2 * Real.pi / 3 + ρ) =
      -(1 / 2) * Real.cos ρ - (Real.sqrt 3 / 2) * Real.sin ρ := by
    rw [Real.cos_add, cos_two_pi_div_three_val', sin_two_pi_div_three_val']
  have hc_4p_r : Real.cos (4 * Real.pi / 3 + ρ) =
      -(1 / 2) * Real.cos ρ + (Real.sqrt 3 / 2) * Real.sin ρ := by
    rw [Real.cos_add, cos_four_pi_div_three_val', sin_four_pi_div_three_val']; ring
  have hc_2p_2r : Real.cos (2 * Real.pi / 3 + 2 * ρ) =
      -(1 / 2) * Real.cos (2 * ρ) - (Real.sqrt 3 / 2) * Real.sin (2 * ρ) := by
    rw [Real.cos_add, cos_two_pi_div_three_val', sin_two_pi_div_three_val']
  have hc_4p_2r : Real.cos (4 * Real.pi / 3 + 2 * ρ) =
      -(1 / 2) * Real.cos (2 * ρ) + (Real.sqrt 3 / 2) * Real.sin (2 * ρ) := by
    rw [Real.cos_add, cos_four_pi_div_three_val', sin_four_pi_div_three_val']; ring
  have hc_4p0 : Real.cos (4 * Real.pi / 3) = -(1 / 2) := cos_four_pi_div_three_val'
  have hc_8p0 : Real.cos (8 * Real.pi / 3) = -(1 / 2) := by
    rw [show 8 * Real.pi / 3 = 2 * Real.pi / 3 + 2 * Real.pi by ring, hcos_2pi,
      cos_two_pi_div_three_val']
  have ht_e1_0 : (fderiv ℝ fMix (twistedPhase 0) transverseBasis1) 0 = A + B := by
    rw [hfderiv_mix, fderiv_slLinearPhase1_allToAll hd, hlin2_deriv, hasym_deriv]
    simp only [fin3_sum_erase_erase']
    simp only [fin3_sum_erase', twistedPhase_zero, twistedPhase_one, twistedPhase_two,
      transverseBasis1_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have ha1 : 2 * (0 + 2 * Real.pi / 3) - (0 + 4 * Real.pi / 3) - 0 = 0 := by ring
    have ha2 : 2 * (0 + 4 * Real.pi / 3) - (0 + 2 * Real.pi / 3) - 0 = 2 * Real.pi := by ring
    have ha3 : 2 * (0 + 2 * Real.pi / 3 - 0) = 4 * Real.pi / 3 := by ring
    have ha4 : 2 * (0 + 4 * Real.pi / 3 - 0) = 8 * Real.pi / 3 := by ring
    have ha5 : 0 + 4 * Real.pi / 3 - 0 + 2 * ρ = 4 * Real.pi / 3 + 2 * ρ := by ring
    have ha6 : 0 + 2 * Real.pi / 3 - 0 + 2 * ρ = 2 * Real.pi / 3 + 2 * ρ := by ring
    have ha7 : 2 * (0 + 2 * Real.pi / 3 - 0) + 2 * ρ = 4 * Real.pi / 3 + 2 * ρ := by ring
    have ha8 : 2 * (0 + 4 * Real.pi / 3 - 0) + 2 * ρ =
        (2 * Real.pi / 3 + 2 * ρ) + 2 * Real.pi := by ring
    have ha9 : 0 + 2 * Real.pi / 3 + (0 + 4 * Real.pi / 3) - 2 * 0 + 2 * ρ =
        2 * ρ + 2 * Real.pi := by ring
    have ha10 : 0 + 4 * Real.pi / 3 + (0 + 2 * Real.pi / 3) - 2 * 0 + 2 * ρ =
        2 * ρ + 2 * Real.pi := by ring
    have ha11 : 0 + 2 * Real.pi / 3 - 0 + ρ = 2 * Real.pi / 3 + ρ := by ring
    have ha12 : 0 + 4 * Real.pi / 3 - 0 + ρ = 4 * Real.pi / 3 + ρ := by ring
    rw [ha1, ha2, ha7, ha8, ha3, ha4, ha5, ha6, ha9, ha10, ha11, ha12]
    simp only [Real.cos_zero, Real.cos_two_pi, hcos_2pi, hc_4p0, hc_8p0,
      hc_2p_r, hc_4p_r, hc_2p_2r, hc_4p_2r]
    dsimp [A, B]; ring
  have ht_e2_2 : (fderiv ℝ fMix (twistedPhase 0) transverseBasis2) 2 = -A + B := by
    rw [hfderiv_mix, fderiv_slLinearPhase1_allToAll hd, hlin2_deriv, hasym_deriv]
    simp only [fin3_sum_erase_erase']
    simp only [fin3_sum_erase', twistedPhase_zero, twistedPhase_one, twistedPhase_two,
      transverseBasis2_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have ha1 : 2 * 0 - (0 + 2 * Real.pi / 3) - (0 + 4 * Real.pi / 3) = -2 * Real.pi := by ring
    have ha2 : 2 * (0 + 2 * Real.pi / 3) - 0 - (0 + 4 * Real.pi / 3) = 0 := by ring
    have ha3 : 2 * (0 - (0 + 4 * Real.pi / 3)) = 4 * Real.pi / 3 - 4 * Real.pi := by ring
    have ha4 : 2 * (0 + 2 * Real.pi / 3 - (0 + 4 * Real.pi / 3)) =
        8 * Real.pi / 3 - 4 * Real.pi := by ring
    have ha5 : 0 + 2 * Real.pi / 3 - (0 + 4 * Real.pi / 3) + 2 * ρ =
        (4 * Real.pi / 3 + 2 * ρ) - 2 * Real.pi := by ring
    have ha6 : 0 - (0 + 4 * Real.pi / 3) + 2 * ρ =
        (2 * Real.pi / 3 + 2 * ρ) - 2 * Real.pi := by ring
    have ha7 : 2 * (0 - (0 + 4 * Real.pi / 3)) + 2 * ρ =
        (4 * Real.pi / 3 + 2 * ρ) - 4 * Real.pi := by ring
    have ha8 : 2 * (0 + 2 * Real.pi / 3 - (0 + 4 * Real.pi / 3)) + 2 * ρ =
        (2 * Real.pi / 3 + 2 * ρ) - 2 * Real.pi := by ring
    have ha9 : 0 + (0 + 2 * Real.pi / 3) - 2 * (0 + 4 * Real.pi / 3) + 2 * ρ =
        2 * ρ - 2 * Real.pi := by ring
    have ha10 : 0 + 2 * Real.pi / 3 + 0 - 2 * (0 + 4 * Real.pi / 3) + 2 * ρ =
        2 * ρ - 2 * Real.pi := by ring
    have ha11 : 0 - (0 + 4 * Real.pi / 3) + ρ = (2 * Real.pi / 3 + ρ) - 2 * Real.pi := by ring
    have ha12 : 0 + 2 * Real.pi / 3 - (0 + 4 * Real.pi / 3) + ρ =
        (4 * Real.pi / 3 + ρ) - 2 * Real.pi := by ring
    have hneg2pi : Real.cos (-2 * Real.pi) = 1 := by
      rw [show -2 * Real.pi = -(2 * Real.pi) by ring, Real.cos_neg, Real.cos_two_pi]
    rw [ha1, ha2, ha7, ha8, ha3, ha4, ha5, ha6, ha9, ha10, ha11, ha12]
    simp only [hneg2pi, Real.cos_zero, hcos_sub_4pi, hcos_sub_2pi, hc_4p0, hc_8p0,
      hc_2p_r, hc_4p_r, hc_2p_2r, hc_4p_2r]
    dsimp [A, B]; ring
  have ht_e2_0 : (fderiv ℝ fMix (twistedPhase 0) transverseBasis2) 0 = -2 * B := by
    rw [hfderiv_mix, fderiv_slLinearPhase1_allToAll hd, hlin2_deriv, hasym_deriv]
    simp only [fin3_sum_erase_erase']
    simp only [fin3_sum_erase', twistedPhase_zero, twistedPhase_one, twistedPhase_two,
      transverseBasis2_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have ha1 : 2 * (0 + 2 * Real.pi / 3) - (0 + 4 * Real.pi / 3) - 0 = 0 := by ring
    have ha2 : 2 * (0 + 4 * Real.pi / 3) - (0 + 2 * Real.pi / 3) - 0 = 2 * Real.pi := by ring
    have ha3 : 2 * (0 + 2 * Real.pi / 3 - 0) = 4 * Real.pi / 3 := by ring
    have ha4 : 2 * (0 + 4 * Real.pi / 3 - 0) = 8 * Real.pi / 3 := by ring
    have ha5 : 0 + 4 * Real.pi / 3 - 0 + 2 * ρ = 4 * Real.pi / 3 + 2 * ρ := by ring
    have ha6 : 0 + 2 * Real.pi / 3 - 0 + 2 * ρ = 2 * Real.pi / 3 + 2 * ρ := by ring
    have ha7 : 2 * (0 + 2 * Real.pi / 3 - 0) + 2 * ρ = 4 * Real.pi / 3 + 2 * ρ := by ring
    have ha8 : 2 * (0 + 4 * Real.pi / 3 - 0) + 2 * ρ =
        (2 * Real.pi / 3 + 2 * ρ) + 2 * Real.pi := by ring
    have ha9 : 0 + 2 * Real.pi / 3 + (0 + 4 * Real.pi / 3) - 2 * 0 + 2 * ρ =
        2 * ρ + 2 * Real.pi := by ring
    have ha10 : 0 + 4 * Real.pi / 3 + (0 + 2 * Real.pi / 3) - 2 * 0 + 2 * ρ =
        2 * ρ + 2 * Real.pi := by ring
    have ha11 : 0 + 2 * Real.pi / 3 - 0 + ρ = 2 * Real.pi / 3 + ρ := by ring
    have ha12 : 0 + 4 * Real.pi / 3 - 0 + ρ = 4 * Real.pi / 3 + ρ := by ring
    rw [ha1, ha2, ha7, ha8, ha3, ha4, ha5, ha6, ha9, ha10, ha11, ha12]
    simp only [Real.cos_zero, Real.cos_two_pi, hcos_2pi, hc_4p0, hc_8p0,
      hc_2p_r, hc_4p_r, hc_2p_2r, hc_4p_2r]
    dsimp [B]; ring
  have ht_e1_2 : (fderiv ℝ fMix (twistedPhase 0) transverseBasis1) 2 = -2 * B := by
    rw [hfderiv_mix, fderiv_slLinearPhase1_allToAll hd, hlin2_deriv, hasym_deriv]
    simp only [fin3_sum_erase_erase']
    simp only [fin3_sum_erase', twistedPhase_zero, twistedPhase_one, twistedPhase_two,
      transverseBasis1_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have ha1 : 2 * 0 - (0 + 2 * Real.pi / 3) - (0 + 4 * Real.pi / 3) = -2 * Real.pi := by ring
    have ha2 : 2 * (0 + 2 * Real.pi / 3) - 0 - (0 + 4 * Real.pi / 3) = 0 := by ring
    have ha3 : 2 * (0 - (0 + 4 * Real.pi / 3)) = 4 * Real.pi / 3 - 4 * Real.pi := by ring
    have ha4 : 2 * (0 + 2 * Real.pi / 3 - (0 + 4 * Real.pi / 3)) =
        8 * Real.pi / 3 - 4 * Real.pi := by ring
    have ha5 : 0 + 2 * Real.pi / 3 - (0 + 4 * Real.pi / 3) + 2 * ρ =
        (4 * Real.pi / 3 + 2 * ρ) - 2 * Real.pi := by ring
    have ha6 : 0 - (0 + 4 * Real.pi / 3) + 2 * ρ =
        (2 * Real.pi / 3 + 2 * ρ) - 2 * Real.pi := by ring
    have ha7 : 2 * (0 - (0 + 4 * Real.pi / 3)) + 2 * ρ =
        (4 * Real.pi / 3 + 2 * ρ) - 4 * Real.pi := by ring
    have ha8 : 2 * (0 + 2 * Real.pi / 3 - (0 + 4 * Real.pi / 3)) + 2 * ρ =
        (2 * Real.pi / 3 + 2 * ρ) - 2 * Real.pi := by ring
    have ha9 : 0 + (0 + 2 * Real.pi / 3) - 2 * (0 + 4 * Real.pi / 3) + 2 * ρ =
        2 * ρ - 2 * Real.pi := by ring
    have ha10 : 0 + 2 * Real.pi / 3 + 0 - 2 * (0 + 4 * Real.pi / 3) + 2 * ρ =
        2 * ρ - 2 * Real.pi := by ring
    have ha11 : 0 - (0 + 4 * Real.pi / 3) + ρ = (2 * Real.pi / 3 + ρ) - 2 * Real.pi := by ring
    have ha12 : 0 + 2 * Real.pi / 3 - (0 + 4 * Real.pi / 3) + ρ =
        (4 * Real.pi / 3 + ρ) - 2 * Real.pi := by ring
    have hneg2pi : Real.cos (-2 * Real.pi) = 1 := by
      rw [show -2 * Real.pi = -(2 * Real.pi) by ring, Real.cos_neg, Real.cos_two_pi]
    rw [ha1, ha2, ha7, ha8, ha3, ha4, ha5, ha6, ha9, ha10, ha11, ha12]
    simp only [hneg2pi, Real.cos_zero, hcos_sub_4pi, hcos_sub_2pi, hc_4p0, hc_8p0,
      hc_2p_r, hc_4p_r, hc_2p_2r, hc_4p_2r]
    dsimp [B]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [transverseTrace_def, hs_e1_0, hs_e2_2]; ring
  · simp only [transverseDet_def, hs_e1_0, hs_e1_2, hs_e2_0, hs_e2_2]; ring
  · simp only [transverseTrace_def, ht_e1_0, ht_e2_2]; dsimp [A, B]; ring
  · simp only [transverseDet_def, ht_e1_0, ht_e1_2, ht_e2_0, ht_e2_2]; ring

/-- Emergence of bistability in the mixed-order ("1.5") phase reduction (Results line 460):
at $\varrho = \pi / 2, \xi = 0$, unlike the first-order model where $\varrho = \pi / 2$ is a
degenerate neutral boundary, both `syncPhase 0` and `twistedPhase 0` are simultaneously
transversely linearly stable for all $\varepsilon \neq 0$ and $\eta > -3\varepsilon^2 / (8a)$
(in particular for all $\eta \ge 0$). -/
theorem mixedAsym_bistable_at_pi_div_two {p : StuartLandauOscillator} (hd : p.d = 0)
    (hR : p.a = -p.c) {ε η : ℝ} (hε : ε ≠ 0) (hη : -(3 * ε ^ 2 / (8 * p.a)) < η) :
    let fMix := slMixedAsymPhase p allToAllUnitWeights (fun _ _ _ ↦ 1) (Real.pi / 2) 0 ε η
    IsTransverseLinearlyStable fMix (syncPhase 0) ∧
      IsTransverseLinearlyStable fMix (twistedPhase 0) := by
  intro fMix
  obtain ⟨hts, hds, htt, hdt⟩ :=
    slMixedAsymPhase_allToAll_stability_formulas hd hR (Real.pi / 2) ε η
  have h2pi : 2 * (Real.pi / 2) = Real.pi := by ring
  simp only [h2pi, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi]
    at hts hds htt hdt
  have ha : 0 < p.a := p.a_pos
  have hε2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  have hq : 0 < ε ^ 2 / p.a := div_pos hε2 ha
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have hη' : -(3 / 8 : ℝ) * (ε ^ 2 / p.a) < η := by
    have : -(3 * ε ^ 2 / (8 * p.a)) = -(3 / 8 : ℝ) * (ε ^ 2 / p.a) := by ring
    linarith
  have hterm_s : 0 < ε * 0 + (3 * ε ^ 2 / (4 * p.a)) * (1 - -1) + η := by
    have : (3 * ε ^ 2 / (4 * p.a)) * (1 - -1) = (3 / 2 : ℝ) * (ε ^ 2 / p.a) := by ring
    linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hts]; linarith
  · rw [hds]; positivity
  · rw [htt]
    have : 3 * ε * 0 + (9 * ε ^ 2 / (4 * p.a)) * -1 - 6 * η =
        -(9 / 4 : ℝ) * (ε ^ 2 / p.a) - 6 * η := by ring
    linarith
  · rw [hdt]
    have hid :
        ((3 / 2 : ℝ) * ε * 0 + (9 * ε ^ 2 / (8 * p.a)) * -1 - 3 * η) ^ 2 +
          3 * ((Real.sqrt 3 / 2 : ℝ) * ε * 1 +
            (3 * Real.sqrt 3 * ε ^ 2 / (8 * p.a)) * 0) ^ 2 =
        (9 * ε ^ 2 / (8 * p.a) + 3 * η) ^ 2 + (3 / 4 : ℝ) * Real.sqrt 3 ^ 2 * ε ^ 2 := by ring
    rw [hid, hsq3]; positivity

/-- Exact stability threshold of the twisted state at $\varrho = 0, \xi = 0$ in the mixed-order
("1.5") phase reduction (Results line 460, Methods line 1451): the transverse Jacobian trace at
`twistedPhase 0` vanishes if and only if $\eta = \varepsilon / 2 + 3\varepsilon^2 / (8a)$. -/
theorem mixedAsym_twisted_trace_zero_threshold {p : StuartLandauOscillator} (hd : p.d = 0)
    (hR : p.a = -p.c) (ε η : ℝ) :
    let fMix := slMixedAsymPhase p allToAllUnitWeights (fun _ _ _ ↦ 1) 0 0 ε η
    transverseTrace fMix (twistedPhase 0) = 0 ↔ η = ε / 2 + 3 * ε ^ 2 / (8 * p.a) := by
  intro fMix
  obtain ⟨_, _, htt, _⟩ := slMixedAsymPhase_allToAll_stability_formulas hd hR 0 ε η
  simp only [mul_zero, Real.cos_zero, mul_one] at htt
  have h94 : 9 * ε ^ 2 / (4 * p.a) = 6 * (3 * ε ^ 2 / (8 * p.a)) := by ring
  rw [htt, h94]
  constructor <;> intro h <;> linarith

/-- Disappearance of the synchronized-only region for large nonlinear coupling $\eta$ in the
mixed-order ("1.5") phase reduction (Results line 460, Methods line 1450): once
$\eta > \varepsilon / 2 + 3\varepsilon^2 / (8a)$ (with $\varepsilon \ge 0$), `twistedPhase 0`
is transversely linearly stable for every phase lag $\varrho \in \mathbb{R}$. -/
theorem mixedAsym_twisted_stable_all_rho_of_eta_gt_eps {p : StuartLandauOscillator}
    (hd : p.d = 0) (hR : p.a = -p.c) {ε η : ℝ} (hε : 0 ≤ ε)
    (hη : ε / 2 + 3 * ε ^ 2 / (8 * p.a) < η) (ρ : ℝ) :
    IsTransverseLinearlyStable
      (slMixedAsymPhase p allToAllUnitWeights (fun _ _ _ ↦ 1) ρ 0 ε η) (twistedPhase 0) := by
  obtain ⟨_, _, htt, hdt⟩ := slMixedAsymPhase_allToAll_stability_formulas hd hR ρ ε η
  have ha : 0 < p.a := p.a_pos
  have hq : 0 ≤ ε ^ 2 / p.a := div_nonneg (sq_nonneg ε) ha.le
  have hc1 : ε * Real.cos ρ ≤ ε := mul_le_of_le_one_right hε (Real.cos_le_one ρ)
  have hc2 : (ε ^ 2 / p.a) * Real.cos (2 * ρ) ≤ ε ^ 2 / p.a :=
    mul_le_of_le_one_right hq (Real.cos_le_one (2 * ρ))
  have hA_neg :
      (3 / 2 : ℝ) * ε * Real.cos ρ + (9 * ε ^ 2 / (8 * p.a)) * Real.cos (2 * ρ) - 3 * η < 0 := by
    have heq : (3 / 2 : ℝ) * ε * Real.cos ρ + (9 * ε ^ 2 / (8 * p.a)) * Real.cos (2 * ρ) - 3 * η =
        (3 / 2 : ℝ) * (ε * Real.cos ρ) + (9 / 8 : ℝ) * ((ε ^ 2 / p.a) * Real.cos (2 * ρ)) -
          3 * η := by ring
    have hη3 : (3 / 2 : ℝ) * ε + (9 / 8 : ℝ) * (ε ^ 2 / p.a) < 3 * η := by
      have : ε / 2 + 3 * ε ^ 2 / (8 * p.a) =
          (1 / 2 : ℝ) * ε + (3 / 8 : ℝ) * (ε ^ 2 / p.a) := by ring
      linarith
    rw [heq]; linarith
  refine ⟨?_, ?_⟩
  · rw [htt]
    have htt2 : 3 * ε * Real.cos ρ + 9 * ε ^ 2 / (4 * p.a) * Real.cos (2 * ρ) - 6 * η =
        2 * ((3 / 2 : ℝ) * ε * Real.cos ρ + (9 * ε ^ 2 / (8 * p.a)) * Real.cos (2 * ρ) -
          3 * η) := by ring
    rw [htt2]; linarith
  · rw [hdt]
    have hA_sq : 0 <
        ((3 / 2 : ℝ) * ε * Real.cos ρ + (9 * ε ^ 2 / (8 * p.a)) * Real.cos (2 * ρ) -
          3 * η) ^ 2 :=
      sq_pos_of_neg hA_neg
    positivity

end MixedAndEngineeredStability

end Papers.arxiv_2609_20632
