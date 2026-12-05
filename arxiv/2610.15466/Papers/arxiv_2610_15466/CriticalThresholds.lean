module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Buescu, Henrique M. Oliveira,
   "Temporal invariance of evolutionary entropy and comparative demographic analysis",
   arXiv:2610.15466 (v1), https://arxiv.org/abs/2610.15466. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Papers.arxiv_2610_15466.ConstantHazard

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Continuous and Discrete Critical Entropy Thresholds and Greenland Shark Specialization

Entropy-maximizing decay rates, exact finite-mesh threshold transport, conventional discrete
thresholds, continuous mesh-refinement asymptotics, and the Greenland shark demographic comparison
for `arXiv:2610.15466v1` under standard Lean axioms: closed-form continuous critical decay rate
`W_0(A) / A` via `Real.lambertW` (and `W_0(A / τ) / A` at general reference duration `τ`) uniquely
maximizing continuous evolutionary entropy; exact mesh-invariant transport of the critical decay
rate and reproductive potential minimum; existence, uniqueness, and global maximization for the
corrected discrete critical parameter solving `1 - q = h * q ^ (A / h)`; strict ordering
inequalities `q_{c,h}^disc < q_{c,h}^exact` and `β_c < β_{c,h}^disc`; continuous limit and `O(h^2)`
expansion as `h → 0⁺`; and exact invariance versus raw discrete mesh discrepancy for the Greenland
shark (`A = 156`, `h = 1` vs `h = 20`).

## Main declarations

- `Papers.arxiv_2610_15466.criticalDecayRate`, `Papers.arxiv_2610_15466.criticalDecayRateRef`,
  `Papers.arxiv_2610_15466.criticalDecayRate_eq_exp`,
  `Papers.arxiv_2610_15466.log_add_mul_eq_zero_iff`,
  `Papers.arxiv_2610_15466.evolutionaryEntropy_shiftedExpDensity_criticalDecayRate`,
  `Papers.arxiv_2610_15466.continuous_critical_entropy_threshold`,
  `Papers.arxiv_2610_15466.continuous_critical_entropy_threshold_ref`.
- `Papers.arxiv_2610_15466.exactCriticalGeomParam`,
  `Papers.arxiv_2610_15466.exactGeomEvolutionaryEntropy_exactCriticalGeomParam`,
  `Papers.arxiv_2610_15466.exact_mesh_critical_entropy_threshold`,
  `Papers.arxiv_2610_15466.neg_log_exactCriticalGeomParam`,
  `Papers.arxiv_2610_15466.potential_minimum`.
- `Papers.arxiv_2610_15466.correctedDiscEntropyRate`,
  `Papers.arxiv_2610_15466.hasDerivAt_correctedDiscEntropyRate`,
  `Papers.arxiv_2610_15466.existsUnique_discCriticalGeomParam`,
  `Papers.arxiv_2610_15466.discCriticalGeomParam`,
  `Papers.arxiv_2610_15466.renormalized_discrete_threshold`,
  `Papers.arxiv_2610_15466.discCriticalDecayRate`,
  `Papers.arxiv_2610_15466.discCriticalGeomParam_lt_exactCriticalGeomParam`,
  `Papers.arxiv_2610_15466.criticalDecayRate_lt_discCriticalDecayRate`,
  `Papers.arxiv_2610_15466.tendsto_discCriticalDecayRate`,
  `Papers.arxiv_2610_15466.isBigO_discCriticalDecayRate_sub`,
  `Papers.arxiv_2610_15466.discrete_critical_threshold_limit`.
- `Papers.arxiv_2610_15466.greenlandSharkMaturity`,
  `Papers.arxiv_2610_15466.greenlandSharkScenario1`,
  `Papers.arxiv_2610_15466.greenlandSharkScenario2`,
  `Papers.arxiv_2610_15466.greenlandSharkScenario3`,
  `Papers.arxiv_2610_15466.greenlandShark_exact_correspondence`,
  `Papers.arxiv_2610_15466.greenlandShark_raw_discrete_discrepancy`,
  `Papers.arxiv_2610_15466.greenlandShark_scenarios_invariance_and_discrepancy`,
  `Papers.arxiv_2610_15466.greenlandShark_critical_thresholds`.

## Source correspondence

In `temporal_invariance_theory_REV_SUBMISSION_CLEAN.tex`
(`arXiv:2610.15466v1`): `\label{sec:critical_entropy_thresholds}`,
`\label{tab:greenland_critical_threshold_meshes}`.

## Formalization Notes

None. -/

public section

namespace Papers.arxiv_2610_15466

open Asymptotics Filter MeasureTheory Set
open scoped Asymptotics Topology

/-! ### Continuous critical decay rate -/

/-- Continuous critical decay rate `β_c(A) = W_0(A) / A` maximizing evolutionary entropy of the
constant-hazard model at unit reference duration. -/
noncomputable def criticalDecayRate (A : ℝ) : ℝ := Real.lambertW A / A
theorem criticalDecayRate_def : criticalDecayRate = fun A ↦ Real.lambertW A / A := by rfl
@[simp, grind =] theorem criticalDecayRate_apply (A : ℝ) :
    criticalDecayRate A = Real.lambertW A / A := by rfl

/-- Continuous critical decay rate `β_c(A; τ) = W_0(A / τ) / A` at reference duration `τ`. -/
noncomputable def criticalDecayRateRef (τ A : ℝ) : ℝ := Real.lambertW (A / τ) / A
theorem criticalDecayRateRef_def (τ : ℝ) :
    criticalDecayRateRef τ = fun A ↦ Real.lambertW (A / τ) / A := by rfl
theorem criticalDecayRateRef_apply (τ A : ℝ) :
    criticalDecayRateRef τ A = Real.lambertW (A / τ) / A := by rfl
@[simp] theorem criticalDecayRateRef_one (A : ℝ) :
    criticalDecayRateRef 1 A = criticalDecayRate A := by
  simp [criticalDecayRateRef_apply, criticalDecayRate_apply]

/-- Positivity `0 < criticalDecayRate A` for `0 < A`. -/
theorem criticalDecayRate_pos {A : ℝ} (hA : 0 < A) : 0 < criticalDecayRate A :=
  div_pos (Real.lambertW_pos hA) hA

/-- Positivity `0 < criticalDecayRateRef τ A` for `0 < τ` and `0 < A`. -/
theorem criticalDecayRateRef_pos {τ A : ℝ} (hτ : 0 < τ) (hA : 0 < A) :
    0 < criticalDecayRateRef τ A := div_pos (Real.lambertW_pos (div_pos hA hτ)) hA

/-- Defining Lambert-`W` identity `criticalDecayRate A * exp (A * criticalDecayRate A) = 1`. -/
theorem criticalDecayRate_mul_exp {A : ℝ} (hA : 0 < A) :
    criticalDecayRate A * Real.exp (A * criticalDecayRate A) = 1 := by
  have hx : -Real.exp (-1) ≤ A := (neg_lt_zero.mpr (Real.exp_pos (-1))).le.trans hA.le
  rw [show A * criticalDecayRate A = Real.lambertW A by
      rw [criticalDecayRate_apply, mul_div_cancel₀ _ hA.ne'],
    criticalDecayRate_apply, div_mul_eq_mul_div, Real.lambertW_mul_exp hx, div_self hA.ne']

/-- Fixed-point equation `criticalDecayRate A = exp (-A * criticalDecayRate A)` for `0 < A`. -/
theorem criticalDecayRate_eq_exp {A : ℝ} (hA : 0 < A) :
    criticalDecayRate A = Real.exp (-A * criticalDecayRate A) := by
  rw [show -A * criticalDecayRate A = -(A * criticalDecayRate A) by ring, Real.exp_neg]
  exact eq_inv_of_mul_eq_one_left (criticalDecayRate_mul_exp hA)

/-- Critical log-linear identity `log (criticalDecayRate A) + A * criticalDecayRate A = 0`. -/
theorem log_criticalDecayRate_add_mul {A : ℝ} (hA : 0 < A) :
    Real.log (criticalDecayRate A) + A * criticalDecayRate A = 0 := by
  have hexp := congrArg Real.log (criticalDecayRate_eq_exp hA)
  rw [Real.log_exp] at hexp; linarith

/-- Unique positive root `log β + A * β = 0 ↔ β = criticalDecayRate A` (`0 < A`, `0 < β`). -/
theorem log_add_mul_eq_zero_iff {A β : ℝ} (hA : 0 < A) (hβ : 0 < β) :
    Real.log β + A * β = 0 ↔ β = criticalDecayRate A := by
  rw [show Real.log β + A * β = 0 ↔ A * β + 1 * Real.log β = 0 from
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    Real.lambertW_exp_mul_eq_iff hA zero_lt_one hβ]
  simp [criticalDecayRate_apply, div_eq_mul_inv, mul_comm]

/-- Fixed-point root characterization `β = exp (-A * β) ↔ β = criticalDecayRate A` for `0 < A`. -/
theorem eq_exp_neg_mul_iff {A β : ℝ} (hA : 0 < A) :
    β = Real.exp (-A * β) ↔ β = criticalDecayRate A := by
  refine ⟨fun h ↦ (log_add_mul_eq_zero_iff hA (h.symm ▸ Real.exp_pos _)).mp ?_,
    fun h ↦ h ▸ criticalDecayRate_eq_exp hA⟩
  have hlog := congrArg Real.log h; rw [Real.log_exp] at hlog; linarith

/-- Unique positive root `log (τ * β) + A * β = 0 ↔ β = criticalDecayRateRef τ A` (`0 < τ, A, β`).
-/
theorem log_mul_add_mul_eq_zero_iff {τ A β : ℝ} (hτ : 0 < τ) (hA : 0 < A) (hβ : 0 < β) :
    Real.log (τ * β) + A * β = 0 ↔ β = criticalDecayRateRef τ A := by
  have hrew : Real.log (τ * β) + A * β = 0 ↔ A * β + 1 * Real.log β = -Real.log τ := by
    rw [Real.log_mul hτ.ne' hβ.ne']; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hrew, Real.lambertW_exp_mul_eq_iff hA zero_lt_one hβ]
  simp only [one_div, div_one, Real.exp_neg, Real.exp_log hτ, criticalDecayRateRef_apply]
  rw [← div_eq_mul_inv, inv_mul_eq_div]

private lemma strictMonoOn_log_add_mul {A : ℝ} (hA : 0 < A) :
    StrictMonoOn (fun β ↦ Real.log β + A * β) (Ioi 0) :=
  fun _ hx _ _ hxy ↦ add_lt_add (Real.log_lt_log hx hxy) (mul_lt_mul_of_pos_left hxy hA)

/-- Strict monotonicity of `expEvolutionaryEntropy A` on `(0, criticalDecayRate A]` (`0 < A`). -/
theorem strictMonoOn_expEvolutionaryEntropy {A : ℝ} (hA : 0 < A) :
    StrictMonoOn (expEvolutionaryEntropy A) (Ioc 0 (criticalDecayRate A)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 _)
    (fun β hβ ↦ (hasDerivAt_expEvolutionaryEntropy hA hβ.1).continuousAt.continuousWithinAt)
    fun β hβ ↦ ?_
  rw [interior_Ioc] at hβ; have hβ0 : 0 < β := hβ.1; rw [deriv_expEvolutionaryEntropy hA hβ0]
  have hlt : Real.log β + A * β < 0 := by
    rw [← log_criticalDecayRate_add_mul hA]
    exact strictMonoOn_log_add_mul hA hβ0 (criticalDecayRate_pos hA) hβ.2
  exact div_pos (neg_pos.mpr hlt) (pow_pos (by positivity : 0 < 1 + A * β) 2)

/-- Strict antitonicity of `expEvolutionaryEntropy A` on `[criticalDecayRate A, ∞)` (`0 < A`). -/
theorem strictAntiOn_expEvolutionaryEntropy {A : ℝ} (hA : 0 < A) :
    StrictAntiOn (expEvolutionaryEntropy A) (Ici (criticalDecayRate A)) := by
  have hβc : 0 < criticalDecayRate A := criticalDecayRate_pos hA
  refine strictAntiOn_of_deriv_neg (convex_Ici _)
    (fun β hβ ↦ (hasDerivAt_expEvolutionaryEntropy hA
      (hβc.trans_le hβ)).continuousAt.continuousWithinAt) fun β hβ ↦ ?_
  rw [interior_Ici] at hβ; have hβ0 : 0 < β := hβc.trans hβ
  rw [deriv_expEvolutionaryEntropy hA hβ0]
  have hgt : 0 < Real.log β + A * β := by
    rw [← log_criticalDecayRate_add_mul hA]; exact strictMonoOn_log_add_mul hA hβc hβ0 hβ
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hgt) (pow_pos (by positivity : 0 < 1 + A * β) 2)

/-- Maximum value `expEvolutionaryEntropy A (criticalDecayRate A) = criticalDecayRate A` (`0 < A`).
-/
theorem expEvolutionaryEntropy_criticalDecayRate {A : ℝ} (hA : 0 < A) :
    expEvolutionaryEntropy A (criticalDecayRate A) = criticalDecayRate A := by
  have hβc : 0 < criticalDecayRate A := criticalDecayRate_pos hA
  rw [expEvolutionaryEntropy_apply, show 1 - Real.log (criticalDecayRate A) =
      1 + A * criticalDecayRate A by linarith [log_criticalDecayRate_add_mul hA],
    mul_div_cancel_right₀ _ (by positivity : 0 < 1 + A * criticalDecayRate A).ne']

/-- Maximum value `evolutionaryEntropy 1 (shiftedExpDensity A (criticalDecayRate A))` equals
`criticalDecayRate A` for `0 < A`. -/
theorem evolutionaryEntropy_shiftedExpDensity_criticalDecayRate {A : ℝ} (hA : 0 < A) :
    evolutionaryEntropy 1 (shiftedExpDensity A (criticalDecayRate A)) = criticalDecayRate A := by
  rw [evolutionaryEntropy_shiftedExpDensity hA.le (criticalDecayRate_pos hA),
    expEvolutionaryEntropy_criticalDecayRate hA]

private lemma expEvolutionaryEntropy_lt_criticalDecayRate {A β : ℝ} (hA : 0 < A) (hβ : 0 < β)
    (hne : β ≠ criticalDecayRate A) :
    expEvolutionaryEntropy A β < expEvolutionaryEntropy A (criticalDecayRate A) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictMonoOn_expEvolutionaryEntropy hA ⟨hβ, hlt.le⟩ ⟨criticalDecayRate_pos hA, le_rfl⟩ hlt
  · exact strictAntiOn_expEvolutionaryEntropy hA le_rfl hgt.le hgt

/-- Continuous critical entropy threshold: for `0 < A`, `β ↦ evolutionaryEntropy 1
(shiftedExpDensity A β)` is strictly increasing on `(0, criticalDecayRate A]`, strictly decreasing
on `[criticalDecayRate A, ∞)`, and attains its unique strict global maximum on `(0, ∞)` at
`criticalDecayRate A` with value `criticalDecayRate A`. -/
theorem continuous_critical_entropy_threshold {A : ℝ} (hA : 0 < A) :
    StrictMonoOn (fun β ↦ evolutionaryEntropy 1 (shiftedExpDensity A β))
        (Ioc 0 (criticalDecayRate A)) ∧
      StrictAntiOn (fun β ↦ evolutionaryEntropy 1 (shiftedExpDensity A β))
        (Ici (criticalDecayRate A)) ∧
      IsMaxOn (fun β ↦ evolutionaryEntropy 1 (shiftedExpDensity A β)) (Ioi 0)
        (criticalDecayRate A) ∧
      (∀ β ∈ Ioi (0 : ℝ), β ≠ criticalDecayRate A → evolutionaryEntropy 1 (shiftedExpDensity A β) <
        evolutionaryEntropy 1 (shiftedExpDensity A (criticalDecayRate A))) ∧
      evolutionaryEntropy 1 (shiftedExpDensity A (criticalDecayRate A)) = criticalDecayRate A := by
  have hβc : 0 < criticalDecayRate A := criticalDecayRate_pos hA
  have heq : EqOn (expEvolutionaryEntropy A)
      (fun β ↦ evolutionaryEntropy 1 (shiftedExpDensity A β)) (Ioi 0) :=
    fun β hβ ↦ (evolutionaryEntropy_shiftedExpDensity hA.le hβ).symm
  have hstrict : ∀ β ∈ Ioi (0 : ℝ), β ≠ criticalDecayRate A →
      evolutionaryEntropy 1 (shiftedExpDensity A β) <
        evolutionaryEntropy 1 (shiftedExpDensity A (criticalDecayRate A)) := fun β hβ hne ↦ by
    rw [evolutionaryEntropy_shiftedExpDensity hA.le hβ,
      evolutionaryEntropy_shiftedExpDensity hA.le hβc]
    exact expEvolutionaryEntropy_lt_criticalDecayRate hA hβ hne
  refine ⟨(strictMonoOn_expEvolutionaryEntropy hA).congr (heq.mono fun _ h ↦ h.1),
    (strictAntiOn_expEvolutionaryEntropy hA).congr (heq.mono fun _ h ↦ hβc.trans_le h),
    fun β hβ ↦ if hne : β = criticalDecayRate A then hne ▸ le_rfl else (hstrict β hβ hne).le,
    hstrict, evolutionaryEntropy_shiftedExpDensity_criticalDecayRate hA⟩

/-- General-reference continuous critical entropy threshold (`0 < A`, `0 < τ`):
`criticalDecayRateRef τ A` uniquely maximizes `β ↦ evolutionaryEntropy τ (shiftedExpDensity A β)`
on `(0, ∞)` with value `criticalDecayRateRef τ A`. -/
theorem continuous_critical_entropy_threshold_ref {A τ : ℝ} (hA : 0 < A) (hτ : 0 < τ) :
    IsMaxOn (fun β ↦ evolutionaryEntropy τ (shiftedExpDensity A β)) (Ioi 0)
        (criticalDecayRateRef τ A) ∧
      (∀ β ∈ Ioi (0 : ℝ), β ≠ criticalDecayRateRef τ A →
        evolutionaryEntropy τ (shiftedExpDensity A β) <
          evolutionaryEntropy τ (shiftedExpDensity A (criticalDecayRateRef τ A))) ∧
      evolutionaryEntropy τ (shiftedExpDensity A (criticalDecayRateRef τ A)) =
        criticalDecayRateRef τ A := by
  have hAτ : 0 < A / τ := div_pos hA hτ; have hτ0 := hτ.ne'
  have hscale : ∀ {β : ℝ}, 0 < β → evolutionaryEntropy τ (shiftedExpDensity A β) =
      (1 / τ) * expEvolutionaryEntropy (A / τ) (τ * β) := fun {β} hβ ↦ by
    rw [evolutionaryEntropy_shiftedExpDensity_ref hA.le hβ hτ, expEvolutionaryEntropy_apply]
    field_simp [hτ0]
  have hmul_c : τ * criticalDecayRateRef τ A = criticalDecayRate (A / τ) := by
    rw [criticalDecayRateRef_apply, criticalDecayRate_apply]; field_simp [hτ0]
  have hval : evolutionaryEntropy τ (shiftedExpDensity A (criticalDecayRateRef τ A)) =
      criticalDecayRateRef τ A := by
    rw [hscale (criticalDecayRateRef_pos hτ hA), hmul_c,
      expEvolutionaryEntropy_criticalDecayRate hAτ, criticalDecayRate_apply,
      criticalDecayRateRef_apply]; field_simp [hτ0]
  have hstrict : ∀ β ∈ Ioi (0 : ℝ), β ≠ criticalDecayRateRef τ A →
      evolutionaryEntropy τ (shiftedExpDensity A β) <
        evolutionaryEntropy τ (shiftedExpDensity A (criticalDecayRateRef τ A)) := fun β hβ hne ↦ by
    rw [hscale hβ, hscale (criticalDecayRateRef_pos hτ hA), hmul_c]
    exact mul_lt_mul_of_pos_left (expEvolutionaryEntropy_lt_criticalDecayRate hAτ (mul_pos hτ hβ)
      fun heq ↦ hne (mul_left_cancel₀ hτ0 (heq.trans hmul_c.symm))) (one_div_pos.mpr hτ)
  exact ⟨fun β hβ ↦
    if hne : β = criticalDecayRateRef τ A then hne ▸ le_rfl else (hstrict β hβ hne).le,
    hstrict, hval⟩

/-! ### Exact transport of the critical point to a temporal mesh -/

/-- Exact geometric critical parameter `q_{c,h}^exact = geomParam (criticalDecayRate A) h`. -/
noncomputable def exactCriticalGeomParam (A h : ℝ) : ℝ := geomParam (criticalDecayRate A) h
theorem exactCriticalGeomParam_def :
    exactCriticalGeomParam = fun A h ↦ geomParam (criticalDecayRate A) h := by rfl
@[simp, grind =] theorem exactCriticalGeomParam_apply (A h : ℝ) :
    exactCriticalGeomParam A h = geomParam (criticalDecayRate A) h := by rfl

/-- Exponential representation `exactCriticalGeomParam A h = exp (-criticalDecayRate A * h)`. -/
theorem exactCriticalGeomParam_eq_exp (A h : ℝ) :
    exactCriticalGeomParam A h = Real.exp (-criticalDecayRate A * h) := by simp

/-- Membership `exactCriticalGeomParam A h ∈ (0, 1)` for `0 < A` and `0 < h`. -/
theorem exactCriticalGeomParam_mem_Ioo {A h : ℝ} (hA : 0 < A) (hh : 0 < h) :
    exactCriticalGeomParam A h ∈ Ioo (0 : ℝ) 1 := geomParam_mem_Ioo (criticalDecayRate_pos hA) hh

/-- Mesh-independence `-log (exactCriticalGeomParam A h) / h = criticalDecayRate A` for `h ≠ 0`. -/
theorem neg_log_exactCriticalGeomParam_div (A : ℝ) {h : ℝ} (hh : h ≠ 0) :
    -Real.log (exactCriticalGeomParam A h) / h = criticalDecayRate A :=
  neg_log_geomParam_div (criticalDecayRate A) hh

/-- Geometric critical equation `-log (exactCriticalGeomParam A h) =
h * (exactCriticalGeomParam A h) ^ (A / h)` for `0 < A` and `0 < h`. -/
theorem neg_log_exactCriticalGeomParam {A h : ℝ} (hA : 0 < A) (hh : 0 < h) :
    -Real.log (exactCriticalGeomParam A h) = h * (exactCriticalGeomParam A h) ^ (A / h) := by
  have hh0 := hh.ne'
  rw [exactCriticalGeomParam_eq_exp, Real.log_exp, ← Real.exp_mul,
    show (-criticalDecayRate A * h) * (A / h) = -A * criticalDecayRate A by field_simp [hh0],
    ← criticalDecayRate_eq_exp hA]; ring

/-- Exact finite-mesh evolutionary entropy at `exactCriticalGeomParam A h` equals
`criticalDecayRate A` (`0 < A`, `0 < h`). -/
theorem exactGeomEvolutionaryEntropy_exactCriticalGeomParam {A h : ℝ} (hA : 0 < A) (hh : 0 < h) :
    exactGeomEvolutionaryEntropy A h (exactCriticalGeomParam A h) = criticalDecayRate A := by
  rw [exactCriticalGeomParam_apply,
    exactGeomEvolutionaryEntropy_geomParam hA.le (criticalDecayRate_pos hA) hh,
    evolutionaryEntropy_shiftedExpDensity_criticalDecayRate hA]

private lemma neg_log_div_ne_criticalDecayRate {A h q : ℝ} (hh : 0 < h) (hq : q ∈ Ioo (0 : ℝ) 1)
    (hne : q ≠ exactCriticalGeomParam A h) : -Real.log q / h ≠ criticalDecayRate A := by
  intro heq; apply hne; rw [← geomParam_neg_log_div hq.1 hh.ne', heq, exactCriticalGeomParam_apply]

/-- Exact finite-mesh critical threshold (`0 < A`, `0 < h`): `exactCriticalGeomParam A h` uniquely
maximizes `exactGeomEvolutionaryEntropy A h` on `(0, 1)` with value `criticalDecayRate A`. -/
theorem exact_mesh_critical_entropy_threshold {A h : ℝ} (hA : 0 < A) (hh : 0 < h) :
    IsMaxOn (exactGeomEvolutionaryEntropy A h) (Ioo 0 1) (exactCriticalGeomParam A h) ∧
      (∀ q ∈ Ioo (0 : ℝ) 1, q ≠ exactCriticalGeomParam A h →
        exactGeomEvolutionaryEntropy A h q <
          exactGeomEvolutionaryEntropy A h (exactCriticalGeomParam A h)) ∧
      exactGeomEvolutionaryEntropy A h (exactCriticalGeomParam A h) = criticalDecayRate A := by
  have hval := exactGeomEvolutionaryEntropy_exactCriticalGeomParam hA hh
  have hstrict : ∀ q ∈ Ioo (0 : ℝ) 1, q ≠ exactCriticalGeomParam A h →
      exactGeomEvolutionaryEntropy A h q <
        exactGeomEvolutionaryEntropy A h (exactCriticalGeomParam A h) := fun q hq hne ↦ by
    rw [exactGeomEvolutionaryEntropy_eq_comp A hh hq, hval,
      ← expEvolutionaryEntropy_criticalDecayRate hA]
    exact expEvolutionaryEntropy_lt_criticalDecayRate hA
      (div_pos (neg_pos.mpr (Real.log_neg hq.1 hq.2)) hh)
      (neg_log_div_ne_criticalDecayRate hh hq hne)
  exact ⟨fun q hq ↦
    if hne : q = exactCriticalGeomParam A h then hne ▸ le_rfl else (hstrict q hq hne).le,
    hstrict, hval⟩

/-- Realization of `r - criticalDecayRate A` via `reproductivePotential 1` when
`lA * m₀ * exp (-r * A) = criticalDecayRate A`. -/
theorem reproductivePotential_constantHazard_criticalDecayRate {A lA m₀ r : ℝ} (hA : 0 < A)
    (hlm : lA * m₀ * Real.exp (-r * A) = criticalDecayRate A) :
    reproductivePotential 1 (constantHazardNetReproductive A lA m₀ (criticalDecayRate A - r))
        (shiftedExpDensity A (criticalDecayRate A)) = r - criticalDecayRate A := by
  rw [reproductivePotential_constantHazard hA.le (criticalDecayRate_pos hA) hlm,
    expPotential_apply, expEvolutionaryEntropy_criticalDecayRate hA]

/-- Exact transport of the reproductive potential minimum (`0 < A`, `r < criticalDecayRate A`,
`0 < h`): `criticalDecayRate A` uniquely minimizes `expPotential A r` on `{β | max 0 r < β}` with
value `r - criticalDecayRate A`, and `exactCriticalGeomParam A h` uniquely minimizes
`exactGeomPotential A r h` on `{q | q ∈ Ioo 0 1 ∧ r < -log q / h}` with the same value. -/
theorem potential_minimum {A r h : ℝ} (hA : 0 < A) (hr : r < criticalDecayRate A) (hh : 0 < h) :
    max 0 r < criticalDecayRate A ∧
      IsMinOn (expPotential A r) (Ioi (max 0 r)) (criticalDecayRate A) ∧
      (∀ β ∈ Ioi (max 0 r), β ≠ criticalDecayRate A →
        expPotential A r (criticalDecayRate A) < expPotential A r β) ∧
      expPotential A r (criticalDecayRate A) = r - criticalDecayRate A ∧
      (exactCriticalGeomParam A h ∈ {q : ℝ | q ∈ Ioo (0 : ℝ) 1 ∧ r < -Real.log q / h}) ∧
      IsMinOn (exactGeomPotential A r h) {q : ℝ | q ∈ Ioo (0 : ℝ) 1 ∧ r < -Real.log q / h}
        (exactCriticalGeomParam A h) ∧
      (∀ q ∈ {q : ℝ | q ∈ Ioo (0 : ℝ) 1 ∧ r < -Real.log q / h},
        q ≠ exactCriticalGeomParam A h →
          exactGeomPotential A r h (exactCriticalGeomParam A h) < exactGeomPotential A r h q) ∧
      exactGeomPotential A r h (exactCriticalGeomParam A h) = r - criticalDecayRate A := by
  have hβc : 0 < criticalDecayRate A := criticalDecayRate_pos hA
  have hval_c : expPotential A r (criticalDecayRate A) = r - criticalDecayRate A := by
    rw [expPotential_apply, expEvolutionaryEntropy_criticalDecayRate hA]
  have hstrict_c : ∀ β ∈ Ioi (max 0 r), β ≠ criticalDecayRate A →
      expPotential A r (criticalDecayRate A) < expPotential A r β := fun β hβ hne ↦ by
    rw [expPotential_apply, expPotential_apply]
    exact sub_lt_sub_left (expEvolutionaryEntropy_lt_criticalDecayRate hA
      (lt_of_le_of_lt (le_max_left 0 r) hβ) hne) r
  have hmin_c : IsMinOn (expPotential A r) (Ioi (max 0 r)) (criticalDecayRate A) := fun β hβ ↦
    if hne : β = criticalDecayRate A then hne ▸ le_rfl else (hstrict_c β hβ hne).le
  have hmem_q : exactCriticalGeomParam A h ∈ {q : ℝ | q ∈ Ioo (0 : ℝ) 1 ∧ r < -Real.log q / h} :=
    ⟨exactCriticalGeomParam_mem_Ioo hA hh, by rwa [neg_log_exactCriticalGeomParam_div A hh.ne']⟩
  have hval_q :
      exactGeomPotential A r h (exactCriticalGeomParam A h) = r - criticalDecayRate A := by
    rw [exactCriticalGeomParam_apply, exactGeomPotential_geomParam hA.le hβc hh r, hval_c]
  have hstrict_q : ∀ q ∈ {q : ℝ | q ∈ Ioo (0 : ℝ) 1 ∧ r < -Real.log q / h},
      q ≠ exactCriticalGeomParam A h →
        exactGeomPotential A r h (exactCriticalGeomParam A h) < exactGeomPotential A r h q := by
    intro q hq hne; rw [exactGeomPotential_eq_comp A r hh hq.1, hval_q, ← hval_c]
    exact hstrict_c (-Real.log q / h)
      (max_lt (div_pos (neg_pos.mpr (Real.log_neg hq.1.1 hq.1.2)) hh) hq.2)
      (neg_log_div_ne_criticalDecayRate hh hq.1 hne)
  exact ⟨max_lt hβc hr, hmin_c, hstrict_c, hval_c, hmem_q, fun q hq ↦
    if hne : q = exactCriticalGeomParam A h then hne ▸ le_rfl else (hstrict_q q hq hne).le,
    hstrict_q, hval_q⟩

/-! ### Conventional discrete threshold and mesh-refinement asymptotics -/

/-- Corrected conventional discrete entropy rate `(S_h(q) + log h) / (A + h * q / (1 - q))`. -/
noncomputable def correctedDiscEntropyRate (A h q : ℝ) : ℝ :=
  (geomShannonEntropy q + Real.log h) / discGeomGenerationTime A h q
theorem correctedDiscEntropyRate_def (A h : ℝ) : correctedDiscEntropyRate A h =
    fun q ↦ (geomShannonEntropy q + Real.log h) / discGeomGenerationTime A h q := by rfl
@[simp, grind =] theorem correctedDiscEntropyRate_apply (A h q : ℝ) :
    correctedDiscEntropyRate A h q =
      (geomShannonEntropy q + Real.log h) / discGeomGenerationTime A h q := by rfl

private lemma hasDerivAt_geomShannonEntropy {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt geomShannonEntropy (-Real.log q / (1 - q) ^ 2) q := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  have hsub : HasDerivAt (fun x ↦ 1 - x) (-1) q :=
    ((hasDerivAt_const q (1 : ℝ)).sub (hasDerivAt_id' q)).congr_deriv (by ring)
  have h₁ : HasDerivAt (fun x ↦ -Real.log (1 - x)) (1 / (1 - q)) q :=
    (((Real.hasDerivAt_log h1q.ne').comp q hsub).neg).congr_deriv (by ring)
  have hquot : HasDerivAt (fun x ↦ x / (1 - x)) (1 / (1 - q) ^ 2) q :=
    ((hasDerivAt_id' q).div hsub h1q.ne').congr_deriv (by ring)
  have h₂ : HasDerivAt (fun x ↦ (x / (1 - x)) * Real.log x)
      (Real.log q / (1 - q) ^ 2 + 1 / (1 - q)) q :=
    (hquot.mul (Real.hasDerivAt_log hq.1.ne')).congr_deriv
      (by have hq0 := hq.1.ne'; have h1q0 := h1q.ne'; field_simp [hq0, h1q0])
  rw [geomShannonEntropy_def]; exact (h₁.sub h₂).congr_deriv (by ring)

private lemma hasDerivAt_discGeomGenerationTime (A h : ℝ) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (discGeomGenerationTime A h) (h / (1 - q) ^ 2) q := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  have hsub : HasDerivAt (fun x ↦ 1 - x) (-1) q :=
    ((hasDerivAt_const q (1 : ℝ)).sub (hasDerivAt_id' q)).congr_deriv (by ring)
  rw [discGeomGenerationTime_def]
  exact ((hasDerivAt_const q A).add
    (((hasDerivAt_id' q).div hsub h1q.ne').const_mul h)).congr_deriv (by ring)

/-- Derivative of `correctedDiscEntropyRate A h` on `(0, 1)` for `0 < A` and `0 < h`. -/
theorem hasDerivAt_correctedDiscEntropyRate {A h q : ℝ} (hA : 0 < A) (hh : 0 < h)
    (hq : q ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (correctedDiscEntropyRate A h)
      (h / ((1 - q) ^ 2 * (A + h * (q / (1 - q))) ^ 2) *
        Real.log ((1 - q) / (h * q ^ (A / h)))) q := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  have hT_pos : 0 < discGeomGenerationTime A h q := by
    rw [discGeomGenerationTime_apply]; linarith [mul_pos hh (div_pos hq.1 h1q)]
  rw [correctedDiscEntropyRate_def]
  refine (((hasDerivAt_geomShannonEntropy hq).add_const (Real.log h)).div
    (hasDerivAt_discGeomGenerationTime A h hq) hT_pos.ne').congr_deriv ?_
  have hrpow_pos : 0 < q ^ (A / h) := Real.rpow_pos_of_pos hq.1 _
  rw [Real.log_div h1q.ne' (mul_pos hh hrpow_pos).ne', Real.log_mul hh.ne' hrpow_pos.ne',
    Real.log_rpow hq.1, geomShannonEntropy_apply, discGeomGenerationTime_apply]
  have h1q0 := h1q.ne'; have hh0 := hh.ne'
  have hT0 : A + h * (q / (1 - q)) ≠ 0 := by rw [← discGeomGenerationTime_apply]; exact hT_pos.ne'
  field_simp [h1q0, hh0, hT0]; ring

private noncomputable def discThresholdGap (A h q : ℝ) : ℝ := (1 - q) - h * q ^ (A / h)

private lemma continuousOn_discThresholdGap {A h : ℝ} (hA : 0 < A) (hh : 0 < h) :
    ContinuousOn (discThresholdGap A h) (Icc 0 1) :=
  (continuousOn_const.sub continuousOn_id).sub (continuousOn_const.mul fun x _ ↦
    (Real.continuousAt_rpow_const x (A / h) (Or.inr (div_pos hA hh).le)).continuousWithinAt)

private lemma strictAntiOn_discThresholdGap {A h : ℝ} (hA : 0 < A) (hh : 0 < h) :
    StrictAntiOn (discThresholdGap A h) (Icc 0 1) := fun x hx y _ hxy ↦ by
  dsimp [discThresholdGap]
  linarith [mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx.1 hxy (div_pos hA hh)) hh]

/-- Existence and uniqueness of `q ∈ (0, 1)` solving `1 - q = h * q ^ (A / h)` (`0 < A, h`). -/
theorem existsUnique_discCriticalGeomParam {A h : ℝ} (hA : 0 < A) (hh : 0 < h) :
    ∃! q : ℝ, q ∈ Ioo (0 : ℝ) 1 ∧ 1 - q = h * q ^ (A / h) := by
  have h0 : discThresholdGap A h 0 = 1 := by
    simp [discThresholdGap, Real.zero_rpow (div_pos hA hh).ne']
  have h1 : discThresholdGap A h 1 = -h := by simp [discThresholdGap]
  obtain ⟨q, hqIcc, hq0⟩ := intermediate_value_Icc' zero_le_one
    (continuousOn_discThresholdGap hA hh) (by rw [h0, h1]; exact ⟨by linarith, zero_le_one⟩)
  have hqIoo : q ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hqIcc.1 (by rintro rfl; linarith [h0, hq0]),
      lt_of_le_of_ne hqIcc.2 (by rintro rfl; linarith [h1, hq0])⟩
  exact ⟨q, ⟨hqIoo, sub_eq_zero.mp hq0⟩, fun y ⟨hyIoo, hy_eq⟩ ↦
    (strictAntiOn_discThresholdGap hA hh).injOn (Ioo_subset_Icc_self hyIoo) hqIcc
      ((sub_eq_zero.mpr hy_eq).trans hq0.symm)⟩

/-- The unique critical geometric parameter `q_{c,h}^disc ∈ (0, 1)` solving
`1 - q = h * q ^ (A / h)` for `0 < A` and `0 < h` (and `0` outside that domain). -/
noncomputable def discCriticalGeomParam (A h : ℝ) : ℝ :=
  if hAh : 0 < A ∧ 0 < h then (existsUnique_discCriticalGeomParam hAh.1 hAh.2).choose else 0
theorem discCriticalGeomParam_def (A h : ℝ) : discCriticalGeomParam A h =
    if hAh : 0 < A ∧ 0 < h then (existsUnique_discCriticalGeomParam hAh.1 hAh.2).choose
    else 0 := by rfl

/-- Membership `discCriticalGeomParam A h ∈ (0, 1)` for `0 < A` and `0 < h`. -/
theorem discCriticalGeomParam_mem_Ioo {A h : ℝ} (hA : 0 < A) (hh : 0 < h) :
    discCriticalGeomParam A h ∈ Ioo (0 : ℝ) 1 := by
  simp only [discCriticalGeomParam_def, hA, hh, and_self, ↓reduceDIte]
  exact (existsUnique_discCriticalGeomParam hA hh).choose_spec.1.1

/-- Defining equation `1 - discCriticalGeomParam A h = h * (discCriticalGeomParam A h) ^ (A / h)`
(`0 < A`, `0 < h`). -/
theorem discCriticalGeomParam_spec {A h : ℝ} (hA : 0 < A) (hh : 0 < h) :
    1 - discCriticalGeomParam A h = h * (discCriticalGeomParam A h) ^ (A / h) := by
  simp only [discCriticalGeomParam_def, hA, hh, and_self, ↓reduceDIte]
  exact (existsUnique_discCriticalGeomParam hA hh).choose_spec.1.2

/-- Uniqueness of `discCriticalGeomParam A h` on `(0, 1)` (`0 < A`, `0 < h`). -/
theorem discCriticalGeomParam_unique {A h q : ℝ} (hA : 0 < A) (hh : 0 < h)
    (hq : q ∈ Ioo (0 : ℝ) 1) (heq : 1 - q = h * q ^ (A / h)) :
    q = discCriticalGeomParam A h := by
  simp only [discCriticalGeomParam_def, hA, hh, and_self, ↓reduceDIte]
  exact (existsUnique_discCriticalGeomParam hA hh).choose_spec.2 q ⟨hq, heq⟩

/-- Maximum value `correctedDiscEntropyRate A h (discCriticalGeomParam A h) =
-log (discCriticalGeomParam A h) / h` (`0 < A`, `0 < h`). -/
theorem correctedDiscEntropyRate_discCriticalGeomParam {A h : ℝ} (hA : 0 < A) (hh : 0 < h) :
    correctedDiscEntropyRate A h (discCriticalGeomParam A h) =
      -Real.log (discCriticalGeomParam A h) / h := by
  set q := discCriticalGeomParam A h; have hq := discCriticalGeomParam_mem_Ioo hA hh
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  have hlog : Real.log (1 - q) = Real.log h + (A / h) * Real.log q := by
    rw [discCriticalGeomParam_spec hA hh, Real.log_mul hh.ne' (Real.rpow_pos_of_pos hq.1 _).ne',
      Real.log_rpow hq.1]
  have hnum : geomShannonEntropy q + Real.log h =
      (-Real.log q / h) * discGeomGenerationTime A h q := by
    rw [geomShannonEntropy_apply, discGeomGenerationTime_apply, hlog]
    have hh0 := hh.ne'; have h1q0 := h1q.ne'; field_simp [hh0, h1q0]; ring
  have hT_pos : 0 < discGeomGenerationTime A h q := by
    rw [discGeomGenerationTime_apply]; linarith [mul_pos hh (div_pos hq.1 h1q)]
  rw [correctedDiscEntropyRate_apply, hnum, mul_div_cancel_right₀ _ hT_pos.ne']

/-- Corrected discrete critical threshold (`0 < A`, `0 < h`): `discCriticalGeomParam A h` uniquely
maximizes `correctedDiscEntropyRate A h` on `(0, 1)` with maximum value
`-log (discCriticalGeomParam A h) / h`. -/
theorem renormalized_discrete_threshold {A h : ℝ} (hA : 0 < A) (hh : 0 < h) :
    IsMaxOn (correctedDiscEntropyRate A h) (Ioo 0 1) (discCriticalGeomParam A h) ∧
      (∀ q ∈ Ioo (0 : ℝ) 1, q ≠ discCriticalGeomParam A h →
        correctedDiscEntropyRate A h q <
          correctedDiscEntropyRate A h (discCriticalGeomParam A h)) ∧
      correctedDiscEntropyRate A h (discCriticalGeomParam A h) =
        -Real.log (discCriticalGeomParam A h) / h := by
  set qd := discCriticalGeomParam A h; have hqd := discCriticalGeomParam_mem_Ioo hA hh
  have hgap_qd : discThresholdGap A h qd = 0 := sub_eq_zero.mpr (discCriticalGeomParam_spec hA hh)
  have hcont : ContinuousOn (correctedDiscEntropyRate A h) (Ioo 0 1) :=
    fun q hq ↦ (hasDerivAt_correctedDiscEntropyRate hA hh hq).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn (correctedDiscEntropyRate A h) (Ioc 0 qd) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 qd)
      (hcont.mono fun q hq ↦ ⟨hq.1, hq.2.trans_lt hqd.2⟩) fun q hq ↦ ?_
    rw [interior_Ioc] at hq; have hqIoo : q ∈ Ioo (0 : ℝ) 1 := ⟨hq.1, hq.2.trans hqd.2⟩
    rw [(hasDerivAt_correctedDiscEntropyRate hA hh hqIoo).deriv]
    have hgap_pos := hgap_qd ▸ strictAntiOn_discThresholdGap hA hh (Ioo_subset_Icc_self hqIoo)
      (Ioo_subset_Icc_self hqd) hq.2
    have hden_pos : 0 < h * q ^ (A / h) := mul_pos hh (Real.rpow_pos_of_pos hq.1 _)
    have h1q : 0 < 1 - q := sub_pos.mpr hqIoo.2
    have hT_pos : 0 < A + h * (q / (1 - q)) := by linarith [mul_pos hh (div_pos hq.1 h1q)]
    exact mul_pos (div_pos hh (mul_pos (pow_pos h1q 2) (pow_pos hT_pos 2)))
      (Real.log_pos ((one_lt_div hden_pos).mpr (sub_pos.mp hgap_pos)))
  have hanti : StrictAntiOn (correctedDiscEntropyRate A h) (Ico qd 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico qd 1)
      (hcont.mono fun q hq ↦ ⟨hqd.1.trans_le hq.1, hq.2⟩) fun q hq ↦ ?_
    rw [interior_Ico] at hq; have hqIoo : q ∈ Ioo (0 : ℝ) 1 := ⟨hqd.1.trans hq.1, hq.2⟩
    rw [(hasDerivAt_correctedDiscEntropyRate hA hh hqIoo).deriv]
    have hgap_neg := hgap_qd ▸ strictAntiOn_discThresholdGap hA hh (Ioo_subset_Icc_self hqd)
      (Ioo_subset_Icc_self hqIoo) hq.1
    have hden_pos : 0 < h * q ^ (A / h) := mul_pos hh (Real.rpow_pos_of_pos hqIoo.1 _)
    have h1q : 0 < 1 - q := sub_pos.mpr hqIoo.2
    have hT_pos : 0 < A + h * (q / (1 - q)) := by linarith [mul_pos hh (div_pos hqIoo.1 h1q)]
    exact mul_neg_of_pos_of_neg (div_pos hh (mul_pos (pow_pos h1q 2) (pow_pos hT_pos 2)))
      (Real.log_neg (div_pos h1q hden_pos) ((div_lt_one hden_pos).mpr (sub_neg.mp hgap_neg)))
  have hstrict : ∀ q ∈ Ioo (0 : ℝ) 1, q ≠ qd →
      correctedDiscEntropyRate A h q < correctedDiscEntropyRate A h qd := fun q hq hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmono ⟨hq.1, hlt.le⟩ ⟨hqd.1, le_rfl⟩ hlt
    · exact hanti ⟨le_rfl, hqd.2⟩ ⟨hgt.le, hq.2⟩ hgt
  exact ⟨fun q hq ↦ if hne : q = qd then hne ▸ le_rfl else (hstrict q hq hne).le,
    hstrict, correctedDiscEntropyRate_discCriticalGeomParam hA hh⟩

/-- Implied decay rate `β_{c,h}^disc = -log (discCriticalGeomParam A h) / h`. -/
noncomputable def discCriticalDecayRate (A h : ℝ) : ℝ := -Real.log (discCriticalGeomParam A h) / h
theorem discCriticalDecayRate_def :
    discCriticalDecayRate = fun A h ↦ -Real.log (discCriticalGeomParam A h) / h := by rfl
@[simp, grind =] theorem discCriticalDecayRate_apply (A h : ℝ) :
    discCriticalDecayRate A h = -Real.log (discCriticalGeomParam A h) / h := by rfl

/-- Positivity `0 < discCriticalDecayRate A h` for `0 < A` and `0 < h`. -/
theorem discCriticalDecayRate_pos {A h : ℝ} (hA : 0 < A) (hh : 0 < h) :
    0 < discCriticalDecayRate A h := by
  have hq := discCriticalGeomParam_mem_Ioo hA hh
  exact div_pos (neg_pos.mpr (Real.log_neg hq.1 hq.2)) hh

/-- Finite-difference equation `(1 - exp (-discCriticalDecayRate A h * h)) / h =
exp (-A * discCriticalDecayRate A h)` (`0 < A`, `0 < h`). -/
theorem discCriticalDecayRate_finiteDiff_eq {A h : ℝ} (hA : 0 < A) (hh : 0 < h) :
    (1 - Real.exp (-discCriticalDecayRate A h * h)) / h =
      Real.exp (-A * discCriticalDecayRate A h) := by
  have hqd := discCriticalGeomParam_mem_Ioo hA hh
  have hexp : Real.exp (-discCriticalDecayRate A h * h) = discCriticalGeomParam A h := by
    rw [← geomParam_apply, discCriticalDecayRate_apply, geomParam_neg_log_div hqd.1 hh.ne']
  rw [hexp, discCriticalGeomParam_spec hA hh, mul_div_cancel_left₀ _ hh.ne', ← hexp, ← Real.exp_mul]
  congr 1; have hh0 := hh.ne'; field_simp [hh0]

/-- Strict ordering `discCriticalGeomParam A h < exactCriticalGeomParam A h` (`0 < A`, `0 < h`). -/
theorem discCriticalGeomParam_lt_exactCriticalGeomParam {A h : ℝ} (hA : 0 < A) (hh : 0 < h) :
    discCriticalGeomParam A h < exactCriticalGeomParam A h := by
  set qd := discCriticalGeomParam A h; set qe := exactCriticalGeomParam A h
  have hqd := discCriticalGeomParam_mem_Ioo hA hh; have hqe := exactCriticalGeomParam_mem_Ioo hA hh
  have hlt_log : 1 - qe < -Real.log qe := by
    have h := Real.add_one_lt_exp (Real.log_neg hqe.1 hqe.2).ne
    rw [Real.exp_log hqe.1] at h; linarith
  have hgap_qe : discThresholdGap A h qe < 0 := by
    dsimp [discThresholdGap]; linarith [neg_log_exactCriticalGeomParam hA hh]
  have hgap_qd : discThresholdGap A h qd = 0 := sub_eq_zero.mpr (discCriticalGeomParam_spec hA hh)
  by_contra hle; push Not at hle
  linarith [(strictAntiOn_discThresholdGap hA hh).antitoneOn
    (Ioo_subset_Icc_self hqe) (Ioo_subset_Icc_self hqd) hle]

/-- Strict ordering `criticalDecayRate A < discCriticalDecayRate A h` (`0 < A`, `0 < h`). -/
theorem criticalDecayRate_lt_discCriticalDecayRate {A h : ℝ} (hA : 0 < A) (hh : 0 < h) :
    criticalDecayRate A < discCriticalDecayRate A h := by
  have hqd := discCriticalGeomParam_mem_Ioo hA hh
  rw [← neg_log_exactCriticalGeomParam_div A hh.ne', discCriticalDecayRate_apply]
  exact div_lt_div_of_pos_right
    (neg_lt_neg (Real.log_lt_log hqd.1 (discCriticalGeomParam_lt_exactCriticalGeomParam hA hh))) hh

private lemma one_sub_le_exp_neg (t : ℝ) : 1 - t ≤ Real.exp (-t) := by
  linarith [Real.add_one_le_exp (-t)]

private lemma hasDerivAt_exp_neg (x : ℝ) : HasDerivAt (fun u ↦ Real.exp (-u)) (-Real.exp (-x)) x :=
  ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)

private lemma exp_neg_le_quad {t : ℝ} (ht : 0 ≤ t) : Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  let f : ℝ → ℝ := fun x ↦ 1 - x + x ^ 2 / 2 - Real.exp (-x)
  have hderiv : ∀ x : ℝ, HasDerivAt f (-1 + x + Real.exp (-x)) x := fun x ↦
    ((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).add
      ((hasDerivAt_pow 2 x).div_const 2)).sub (hasDerivAt_exp_neg x)).congr_deriv (by ring)
  have h0 : f 0 ≤ f t := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
    (fun x _ ↦ by rw [(hderiv x).deriv]; linarith [one_sub_le_exp_neg x]) self_mem_Ici ht ht
  dsimp [f] at h0; norm_num at h0; linarith

private lemma sub_quad_le_one_sub_exp_neg {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 2 / 2 ≤ 1 - Real.exp (-t) := by linarith [exp_neg_le_quad ht]

private lemma one_sub_exp_neg_le_cubic {t : ℝ} (ht : 0 ≤ t) :
    1 - Real.exp (-t) ≤ t - t ^ 2 / 2 + t ^ 3 / 6 := by
  let f : ℝ → ℝ := fun x ↦ x - x ^ 2 / 2 + x ^ 3 / 6 - (1 - Real.exp (-x))
  have hderiv : ∀ x : ℝ, HasDerivAt f (1 - x + x ^ 2 / 2 - Real.exp (-x)) x := fun x ↦
    ((((hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).div_const 2)).add
      ((hasDerivAt_pow 3 x).div_const 6)).sub
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_exp_neg x))).congr_deriv (by ring)
  have h0 : f 0 ≤ f t := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [interior_Ici] at hx; rw [(hderiv x).deriv]; linarith [exp_neg_le_quad hx.le])
    self_mem_Ici ht ht
  dsimp [f] at h0; norm_num at h0; linarith

private lemma discCriticalDecayRate_lt_two_mul {A h : ℝ} (hA : 0 < A) (hh : 0 < h)
    (hh_le : h ≤ 1 / (2 * criticalDecayRate A)) :
    discCriticalDecayRate A h < 2 * criticalDecayRate A := by
  set βc := criticalDecayRate A; set β := discCriticalDecayRate A h
  have hβc : 0 < βc := criticalDecayRate_pos hA; have hβ : 0 < β := discCriticalDecayRate_pos hA hh
  have hx : 0 < β * h := mul_pos hβ hh
  have hexp_inv : Real.exp (-(β * h)) ≤ 1 / (1 + β * h) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (β * h)])
  have hlow : β / (1 + β * h) ≤ (1 - Real.exp (-β * h)) / h := by
    have h1 : β * h / (1 + β * h) ≤ 1 - Real.exp (-β * h) := by
      have hid : 1 - 1 / (1 + β * h) = β * h / (1 + β * h) := by
        have hpos : (1 + β * h) ≠ 0 := by positivity
        field_simp [hpos]; ring
      rw [show -β * h = -(β * h) by ring]; linarith
    have h2 := div_le_div_of_nonneg_right h1 hh.le
    rwa [div_right_comm, mul_div_cancel_right₀ _ hh.ne'] at h2
  have hup : (1 - Real.exp (-β * h)) / h < βc := by
    rw [discCriticalDecayRate_finiteDiff_eq hA hh,
      show βc = Real.exp (-A * βc) from criticalDecayRate_eq_exp hA]
    exact Real.exp_lt_exp.mpr (by nlinarith [criticalDecayRate_lt_discCriticalDecayRate hA hh])
  have hlt := (div_lt_iff₀ (by positivity : 0 < 1 + β * h)).mp (hlow.trans_lt hup)
  have hh_mul : βc * h ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hh_le hβc.le).trans_eq
    (by have hne := hβc.ne'; field_simp [hne])
  linarith [mul_le_mul_of_nonneg_right hh_mul hβ.le]

private lemma discCriticalDecayRate_sub_le_linear {A h : ℝ} (hA : 0 < A) (hh : 0 < h)
    (hh_le : h ≤ 1 / (2 * criticalDecayRate A)) :
    discCriticalDecayRate A h - criticalDecayRate A ≤ 2 * criticalDecayRate A ^ 2 * h := by
  set βc := criticalDecayRate A; set β := discCriticalDecayRate A h
  have hβc : 0 < βc := criticalDecayRate_pos hA; have hβ : 0 < β := discCriticalDecayRate_pos hA hh
  have hdiv : β - (β ^ 2 / 2) * h ≤ (1 - Real.exp (-β * h)) / h := by
    have h1 := div_le_div_of_nonneg_right (sub_quad_le_one_sub_exp_neg (mul_nonneg hβ.le hh.le))
      hh.le
    have hh0 := hh.ne'
    rwa [show (β * h - (β * h) ^ 2 / 2) / h = β - (β ^ 2 / 2) * h by field_simp [hh0],
      show -(β * h) = -β * h by ring] at h1
  have hup : (1 - Real.exp (-β * h)) / h < βc := by
    rw [discCriticalDecayRate_finiteDiff_eq hA hh,
      show βc = Real.exp (-A * βc) from criticalDecayRate_eq_exp hA]
    exact Real.exp_lt_exp.mpr (by nlinarith [criticalDecayRate_lt_discCriticalDecayRate hA hh])
  have hβ_lt : β < 2 * βc := discCriticalDecayRate_lt_two_mul hA hh hh_le
  linarith [mul_le_mul_of_nonneg_right (show β ^ 2 / 2 ≤ 2 * βc ^ 2 by nlinarith) hh.le]

/-- Continuous limit `discCriticalDecayRate A h → criticalDecayRate A` as `h → 0⁺` (`0 < A`). -/
theorem tendsto_discCriticalDecayRate {A : ℝ} (hA : 0 < A) :
    Tendsto (discCriticalDecayRate A) (𝓝[>] 0) (𝓝 (criticalDecayRate A)) := by
  set βc := criticalDecayRate A; have hβc : 0 < βc := criticalDecayRate_pos hA
  have hc : Continuous fun h : ℝ ↦ βc + 2 * βc ^ 2 * h := by fun_prop
  have hup_lim : Tendsto (fun h : ℝ ↦ βc + 2 * βc ^ 2 * h) (𝓝[>] 0) (𝓝 βc) := by
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_lim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact (criticalDecayRate_lt_discCriticalDecayRate hA hh).le
  · filter_upwards [Ioc_mem_nhdsGT (by positivity : 0 < 1 / (2 * βc))] with h hh
    linarith [discCriticalDecayRate_sub_le_linear hA hh.1 hh.2]

/-- Second-order asymptotic expansion `discCriticalDecayRate A h -
(criticalDecayRate A + criticalDecayRate A ^ 2 / (2 * (1 + A * criticalDecayRate A)) * h) =
O(h ^ 2)` as `h → 0⁺` (`0 < A`). -/
theorem isBigO_discCriticalDecayRate_sub {A : ℝ} (hA : 0 < A) :
    (fun h : ℝ ↦ discCriticalDecayRate A h - (criticalDecayRate A +
      criticalDecayRate A ^ 2 / (2 * (1 + A * criticalDecayRate A)) * h)) =O[𝓝[>] 0]
      (fun h : ℝ ↦ h ^ 2) := by
  set βc := criticalDecayRate A; have hβc : 0 < βc := criticalDecayRate_pos hA
  have hβc3 : 0 ≤ βc ^ 3 := by positivity
  set M : ℝ := 3 * βc ^ 3 + 2 * A ^ 2 * βc ^ 5; have h1A : 0 < 1 + A * βc := by positivity
  refine IsBigO.of_bound (M / (1 + A * βc)) ?_
  filter_upwards [Ioc_mem_nhdsGT (by positivity : 0 < 1 / (2 * βc))] with h hh
  have hh_pos : 0 < h := hh.1; have hh0 : h ≠ 0 := hh_pos.ne'
  set β := discCriticalDecayRate A h; set δ := β - βc
  have hδ_pos : 0 < δ := sub_pos.mpr (criticalDecayRate_lt_discCriticalDecayRate hA hh_pos)
  have hδ_le : δ ≤ 2 * βc ^ 2 * h := discCriticalDecayRate_sub_le_linear hA hh_pos hh.2
  have hβ_lt : β < 2 * βc := discCriticalDecayRate_lt_two_mul hA hh_pos hh.2
  have hβ_pos : 0 < β := discCriticalDecayRate_pos hA hh_pos
  have hexp_split : Real.exp (-A * β) = βc * Real.exp (-(A * δ)) := by
    rw [show -A * β = -A * βc + -(A * δ) by dsimp [δ]; ring, Real.exp_add,
      ← criticalDecayRate_eq_exp hA]
  have he1 : βc - A * βc * δ ≤ Real.exp (-A * β) := by
    rw [hexp_split]; linarith [mul_le_mul_of_nonneg_left (one_sub_le_exp_neg (A * δ)) hβc.le]
  have he2 : Real.exp (-A * β) ≤ βc - A * βc * δ + (A ^ 2 * βc / 2) * δ ^ 2 := by
    rw [hexp_split]
    have hq := mul_le_mul_of_nonneg_left (exp_neg_le_quad (mul_nonneg hA.le hδ_pos.le)) hβc.le
    linarith [show βc * (1 - A * δ + (A * δ) ^ 2 / 2) =
      βc - A * βc * δ + (A ^ 2 * βc / 2) * δ ^ 2 by ring]
  have hf_eq := discCriticalDecayRate_finiteDiff_eq hA hh_pos
  have hf1 : βc + δ - (β ^ 2 / 2) * h ≤ Real.exp (-A * β) := by
    rw [← hf_eq]
    have h1 := div_le_div_of_nonneg_right
      (sub_quad_le_one_sub_exp_neg (mul_nonneg hβ_pos.le hh_pos.le)) hh_pos.le
    rwa [show (β * h - (β * h) ^ 2 / 2) / h = βc + δ - (β ^ 2 / 2) * h by
      dsimp [δ]; field_simp [hh0]; ring, show -(β * h) = -β * h by ring] at h1
  have hf2 : Real.exp (-A * β) ≤ βc + δ - (β ^ 2 / 2) * h + (β ^ 3 / 6) * h ^ 2 := by
    rw [← hf_eq]
    have h1 := div_le_div_of_nonneg_right
      (one_sub_exp_neg_le_cubic (mul_nonneg hβ_pos.le hh_pos.le)) hh_pos.le
    rwa [show (β * h - (β * h) ^ 2 / 2 + (β * h) ^ 3 / 6) / h =
      βc + δ - (β ^ 2 / 2) * h + (β ^ 3 / 6) * h ^ 2 by dsimp [δ]; field_simp [hh0]; ring,
      show -(β * h) = -β * h by ring] at h1
  have hsq_diff_nonneg : 0 ≤ ((β ^ 2 - βc ^ 2) / 2) * h := mul_nonneg (by nlinarith) hh_pos.le
  have hsq_diff_le : ((β ^ 2 - βc ^ 2) / 2) * h ≤ 3 * βc ^ 3 * h ^ 2 := by
    have hprod : δ * (β + βc) ≤ (2 * βc ^ 2 * h) * (3 * βc) :=
      mul_le_mul hδ_le (by linarith) (by positivity) (by positivity)
    have hhalf : (β ^ 2 - βc ^ 2) / 2 ≤ 3 * βc ^ 3 * h := by
      linarith [show β ^ 2 - βc ^ 2 = δ * (β + βc) by dsimp [δ]; ring]
    exact (mul_le_mul_of_nonneg_right hhalf hh_pos.le).trans_eq (by ring)
  have hδ_sq : (A ^ 2 * βc / 2) * δ ^ 2 ≤ 2 * A ^ 2 * βc ^ 5 * h ^ 2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ_pos.le hδ_le 2) (by positivity)).trans_eq
      (by ring)
  have hcub : (β ^ 3 / 6) * h ^ 2 ≤ 2 * βc ^ 3 * h ^ 2 := by
    have h1 : β ^ 3 ≤ 8 * βc ^ 3 := (pow_le_pow_left₀ hβ_pos.le hβ_lt.le 3).trans_eq (by ring)
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg h)
  have hM_ge : 2 * βc ^ 3 * h ^ 2 ≤ M * h ^ 2 := mul_le_mul_of_nonneg_right
    (by dsimp [M]; linarith [show 0 ≤ 2 * A ^ 2 * βc ^ 5 by positivity]) (sq_nonneg h)
  have habs : |(1 + A * βc) * δ - (βc ^ 2 / 2) * h| ≤ M * h ^ 2 :=
    abs_le.mpr ⟨by linarith, by dsimp [M]; linarith⟩
  have hrew_target : β - (βc + βc ^ 2 / (2 * (1 + A * βc)) * h) =
      ((1 + A * βc) * δ - (βc ^ 2 / 2) * h) / (1 + A * βc) := by
    dsimp [δ]; have h1A0 := h1A.ne'; field_simp [h1A0]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h), hrew_target, abs_div,
    abs_of_pos h1A, div_mul_eq_mul_div M (1 + A * βc) (h ^ 2)]
  exact div_le_div_of_nonneg_right habs h1A.le

/-- Continuous limit and two-term asymptotic expansion of `discCriticalDecayRate A` as `h → 0⁺`
for fixed `0 < A`. -/
theorem discrete_critical_threshold_limit {A : ℝ} (hA : 0 < A) :
    Tendsto (discCriticalDecayRate A) (𝓝[>] 0) (𝓝 (criticalDecayRate A)) ∧
      (fun h : ℝ ↦ discCriticalDecayRate A h - (criticalDecayRate A +
        criticalDecayRate A ^ 2 / (2 * (1 + A * criticalDecayRate A)) * h)) =O[𝓝[>] 0]
        (fun h : ℝ ↦ h ^ 2) :=
  ⟨tendsto_discCriticalDecayRate hA, isBigO_discCriticalDecayRate_sub hA⟩

/-! ### Greenland shark across temporal representations -/

/-- Female Greenland shark maturity age `A = 156` years. -/
def greenlandSharkMaturity : ℝ := 156
theorem greenlandSharkMaturity_def : greenlandSharkMaturity = 156 := by rfl

/-- First longevity-calibrated Greenland shark annual persistence parameter `q₁ = 0.974613`. -/
noncomputable def greenlandSharkScenario1 : ℝ := 974613 / 1000000
theorem greenlandSharkScenario1_def : greenlandSharkScenario1 = 974613 / 1000000 := by rfl

/-- Second longevity-calibrated Greenland shark annual persistence parameter `q₁ = 0.987413`. -/
noncomputable def greenlandSharkScenario2 : ℝ := 987413 / 1000000
theorem greenlandSharkScenario2_def : greenlandSharkScenario2 = 987413 / 1000000 := by rfl

/-- Third longevity-calibrated Greenland shark annual persistence parameter `q₁ = 0.991632`. -/
noncomputable def greenlandSharkScenario3 : ℝ := 991632 / 1000000
theorem greenlandSharkScenario3_def : greenlandSharkScenario3 = 991632 / 1000000 := by rfl

private lemma strictMonoOn_geomShannonEntropy : StrictMonoOn geomShannonEntropy (Ioo 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
    (fun q hq ↦ (hasDerivAt_geomShannonEntropy hq).continuousAt.continuousWithinAt) fun q hq ↦ ?_
  rw [interior_Ioo] at hq; rw [(hasDerivAt_geomShannonEntropy hq).deriv]
  exact div_pos (neg_pos.mpr (Real.log_neg hq.1 hq.2)) (pow_pos (sub_pos.mpr hq.2) 2)

private lemma discGeomGenerationTime_pow_lt (A : ℝ) {q : ℝ} {m : ℕ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (hm : 1 < m) :
    discGeomGenerationTime A (m : ℝ) (q ^ m) < discGeomGenerationTime A 1 q := by
  have hm0 : 0 < m := zero_lt_one.trans hm
  have hqm : q ^ m ∈ Ioo (0 : ℝ) 1 := ⟨pow_pos hq.1 m, pow_lt_one₀ hq.1.le hq.2 hm0.ne'⟩
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2; have h1qm : 0 < 1 - q ^ m := sub_pos.mpr hqm.2
  set S : ℝ := ∑ k ∈ Finset.range m, q ^ k
  have hS_eq : 1 - q ^ m = (1 - q) * S := by
    have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq.2.ne
    dsimp [S]; rw [geom_sum_eq hq.2.ne m]; field_simp [hq1]; ring
  have hsum_lt : (m : ℝ) * q ^ m < q * S := by
    have hrhs : q * S = ∑ k ∈ Finset.range m, q ^ (k + 1) := by
      dsimp [S]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (pow_succ' _ _).symm
    rw [show (m : ℝ) * q ^ m = ∑ _ ∈ Finset.range m, q ^ m by simp, hrhs]
    refine Finset.sum_lt_sum (fun k hk ↦ pow_le_pow_of_le_one hq.1.le hq.2.le
      (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
      ⟨0, Finset.mem_range.mpr hm0, by simpa using pow_lt_pow_right_of_lt_one₀ hq.1 hq.2 hm⟩
  have hdiv_lt : (m : ℝ) * (q ^ m / (1 - q ^ m)) < q / (1 - q) := by
    rw [← mul_div_assoc, div_lt_div_iff₀ h1qm h1q, hS_eq]
    exact (mul_lt_mul_of_pos_right hsum_lt h1q).trans_eq (by ring)
  rw [discGeomGenerationTime_apply, discGeomGenerationTime_apply, one_mul]; linarith

/-- Exact invariance of reconstructed cycle entropy, physical generation time, and evolutionary
entropy for the Greenland shark (`A = 156`) between the annual mesh (`h = 1`, `q₁`) and the
twenty-year mesh (`h = 20`, `q₁ ^ 20`), matching `shiftedExpDensity 156 (-log q₁)`. -/
theorem greenlandShark_exact_correspondence {q₁ : ℝ} (hq₁ : q₁ ∈ Ioo (0 : ℝ) 1) :
    geomParam (-Real.log q₁) 1 = q₁ ∧ geomParam (-Real.log q₁) 20 = q₁ ^ 20 ∧
      exactGeomCycleEntropy 20 (q₁ ^ 20) = exactGeomCycleEntropy 1 q₁ ∧
      exactGeomCycleEntropy 1 q₁ =
        cycleEntropy 1 (shiftedExpDensity greenlandSharkMaturity (-Real.log q₁)) ∧
      exactGeomGenerationTime greenlandSharkMaturity 20 (q₁ ^ 20) =
        exactGeomGenerationTime greenlandSharkMaturity 1 q₁ ∧
      exactGeomGenerationTime greenlandSharkMaturity 1 q₁ =
        generationTime (shiftedExpDensity greenlandSharkMaturity (-Real.log q₁)) ∧
      exactGeomEvolutionaryEntropy greenlandSharkMaturity 20 (q₁ ^ 20) =
        exactGeomEvolutionaryEntropy greenlandSharkMaturity 1 q₁ ∧
      exactGeomEvolutionaryEntropy greenlandSharkMaturity 1 q₁ =
        evolutionaryEntropy 1 (shiftedExpDensity greenlandSharkMaturity (-Real.log q₁)) := by
  have hA : 0 ≤ greenlandSharkMaturity := by norm_num [greenlandSharkMaturity_def]
  have hβ : 0 < -Real.log q₁ := neg_pos.mpr (Real.log_neg hq₁.1 hq₁.2)
  have hg1 : geomParam (-Real.log q₁) 1 = q₁ := by
    rw [geomParam_apply, mul_one, neg_neg, Real.exp_log hq₁.1]
  have hg20 : geomParam (-Real.log q₁) 20 = q₁ ^ 20 := by
    rw [geomParam_apply, show -(-Real.log q₁) * (20 : ℝ) = (20 : ℕ) * Real.log q₁ by
      push_cast; ring, Real.exp_nat_mul, Real.exp_log hq₁.1]
  have hS1 := exactGeomCycleEntropy_geomParam hA hβ zero_lt_one; rw [hg1] at hS1
  have hS20 := exactGeomCycleEntropy_geomParam hA hβ (by norm_num : (0 : ℝ) < 20); rw [hg20] at hS20
  have hT1 := exactGeomGenerationTime_geomParam hA hβ zero_lt_one; rw [hg1] at hT1
  have hT20 := exactGeomGenerationTime_geomParam hA hβ (by norm_num : (0 : ℝ) < 20)
  rw [hg20] at hT20
  have hH1 := exactGeomEvolutionaryEntropy_geomParam hA hβ zero_lt_one; rw [hg1] at hH1
  have hH20 := exactGeomEvolutionaryEntropy_geomParam hA hβ (by norm_num : (0 : ℝ) < 20)
  rw [hg20] at hH20
  exact ⟨hg1, hg20, hS20.trans hS1.symm, hS1, hT20.trans hT1.symm, hT1, hH20.trans hH1.symm, hH1⟩

/-- Strict mesh discrepancy of raw discrete Shannon entropy and left-endpoint discrete generation
time between `h = 20` (`q₁ ^ 20`) and `h = 1` (`q₁`) for any `q₁ ∈ (0, 1)`. -/
theorem greenlandShark_raw_discrete_discrepancy {q₁ : ℝ} (hq₁ : q₁ ∈ Ioo (0 : ℝ) 1) :
    geomShannonEntropy (q₁ ^ 20) < geomShannonEntropy q₁ ∧
      discGeomGenerationTime greenlandSharkMaturity 20 (q₁ ^ 20) <
        discGeomGenerationTime greenlandSharkMaturity 1 q₁ := by
  have hq20 : q₁ ^ 20 ∈ Ioo (0 : ℝ) 1 := ⟨pow_pos hq₁.1 20, pow_lt_one₀ hq₁.1.le hq₁.2 (by decide)⟩
  have hlt_q : q₁ ^ 20 < q₁ := by
    simpa using pow_lt_pow_right_of_lt_one₀ hq₁.1 hq₁.2 (by norm_num : 1 < 20)
  exact ⟨strictMonoOn_geomShannonEntropy hq20 hq₁ hlt_q,
    by simpa using discGeomGenerationTime_pow_lt greenlandSharkMaturity hq₁ (by norm_num : 1 < 20)⟩

/-- Concrete verification on all three Greenland shark scenarios (`0.974613`, `0.987413`,
`0.991632`) of exact mesh invariance versus raw discrete discrepancy between `h = 1` and `h = 20`.
-/
theorem greenlandShark_scenarios_invariance_and_discrepancy :
    ∀ q₁ ∈ ({greenlandSharkScenario1, greenlandSharkScenario2, greenlandSharkScenario3} : Set ℝ),
      q₁ ∈ Ioo (0 : ℝ) 1 ∧ exactGeomCycleEntropy 20 (q₁ ^ 20) = exactGeomCycleEntropy 1 q₁ ∧
        exactGeomGenerationTime greenlandSharkMaturity 20 (q₁ ^ 20) =
          exactGeomGenerationTime greenlandSharkMaturity 1 q₁ ∧
        exactGeomEvolutionaryEntropy greenlandSharkMaturity 20 (q₁ ^ 20) =
          exactGeomEvolutionaryEntropy greenlandSharkMaturity 1 q₁ ∧
        geomShannonEntropy (q₁ ^ 20) < geomShannonEntropy q₁ ∧
        discGeomGenerationTime greenlandSharkMaturity 20 (q₁ ^ 20) <
          discGeomGenerationTime greenlandSharkMaturity 1 q₁ := fun q₁ hmem ↦ by
  have hq₁ : q₁ ∈ Ioo (0 : ℝ) 1 := by
    rcases hmem with rfl | rfl | rfl <;>
      norm_num [greenlandSharkScenario1_def, greenlandSharkScenario2_def,
        greenlandSharkScenario3_def]
  obtain ⟨_, _, hS, _, hT, _, hH, _⟩ := greenlandShark_exact_correspondence hq₁
  obtain ⟨hS_lt, hT_lt⟩ := greenlandShark_raw_discrete_discrepancy hq₁
  exact ⟨hq₁, hS, hT, hH, hS_lt, hT_lt⟩

/-- Exact mesh invariance versus conventional discrete shift of the Greenland shark critical
thresholds at `A = 156` across `h = 1` and `h = 20`. -/
theorem greenlandShark_critical_thresholds :
    criticalDecayRate greenlandSharkMaturity = Real.lambertW 156 / 156 ∧
      -Real.log (exactCriticalGeomParam greenlandSharkMaturity 1) / 1 =
        criticalDecayRate greenlandSharkMaturity ∧
      -Real.log (exactCriticalGeomParam greenlandSharkMaturity 20) / 20 =
        criticalDecayRate greenlandSharkMaturity ∧
      discCriticalGeomParam greenlandSharkMaturity 1 <
        exactCriticalGeomParam greenlandSharkMaturity 1 ∧
      discCriticalGeomParam greenlandSharkMaturity 20 <
        exactCriticalGeomParam greenlandSharkMaturity 20 ∧
      criticalDecayRate greenlandSharkMaturity <
        discCriticalDecayRate greenlandSharkMaturity 1 ∧
      criticalDecayRate greenlandSharkMaturity <
        discCriticalDecayRate greenlandSharkMaturity 20 := by
  have hA : 0 < greenlandSharkMaturity := by norm_num [greenlandSharkMaturity_def]
  exact ⟨by rw [criticalDecayRate_apply, greenlandSharkMaturity_def],
    neg_log_exactCriticalGeomParam_div greenlandSharkMaturity one_ne_zero,
    neg_log_exactCriticalGeomParam_div greenlandSharkMaturity (by norm_num),
    discCriticalGeomParam_lt_exactCriticalGeomParam hA zero_lt_one,
    discCriticalGeomParam_lt_exactCriticalGeomParam hA (by norm_num),
    criticalDecayRate_lt_discCriticalDecayRate hA zero_lt_one,
    criticalDecayRate_lt_discCriticalDecayRate hA (by norm_num)⟩

end Papers.arxiv_2610_15466
