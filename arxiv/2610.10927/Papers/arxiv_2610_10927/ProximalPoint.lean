module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abbas Khademi, Felipe Lara, "Weakly
   Quasar-Convex Optimization", arXiv:2610.10927, https://arxiv.org/abs/2610.10927v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abbas Khademi and Felipe Lara,
"Weakly Quasar-Convex Optimization", arXiv:2610.10927 (v1),
https://arxiv.org/abs/2610.10927v1. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2610_10927/README.md.
-/

public import Papers.arxiv_2610_10927.Examples
public import Papers.arxiv_2610_10927.MoreauProximal

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Proximal Point Method, Linear Convergence, Complexity, and Application

Convergence theory and complexity analysis of the proximal point method (PPM) for extended-real
weakly quasar-convex functionals under local quadratic growth, proximal-PL residual bounds,
quadratic perturbation preservation, and an end-to-end application to `ppmApplicationExample`.

## Main declarations

- `NonsmoothOptimization.IsPPMTrajectory`, `NonsmoothOptimization.isPPMTrajectory_def`,
  `NonsmoothOptimization.isPPMTrajectory_iff`, `NonsmoothOptimization.exists_isPPMTrajectory`,
  `NonsmoothOptimization.IsPPMTrajectory.{step_descent_ereal,step_descent_toReal}`,
  `NonsmoothOptimization.IsPPMTrajectory.{antitone_ereal,antitone_toReal}`: PPM trajectories,
  existence in proper normed spaces, sufficient descent, and value monotonicity.
- `NonsmoothOptimization.ppmContractionFactor`, `NonsmoothOptimization.ppmContractionFactor_def`,
  `NonsmoothOptimization.ppmContractionFactor_mem_Ioo`,
  `NonsmoothOptimization.ppm_mem_erealZetaSublevel`,
  `NonsmoothOptimization.ppm_finite_of_mem_erealZetaSublevel`,
  `NonsmoothOptimization.ppm_norm_sub_sq_{step_le,le_pow}`,
  `NonsmoothOptimization.ppm_tendsto_{iterates,toReal,ereal}`,
  `NonsmoothOptimization.ppm_linear_convergence`,
  `NonsmoothOptimization.exists_isPPMTrajectory_linear_convergence`: sublevel invariance, linear
  squared-distance contraction, iterate/value convergence, and existence-and-convergence.
- `NonsmoothOptimization.ppmRateConst`, `NonsmoothOptimization.ppmRateConst_def`,
  `NonsmoothOptimization.ppmRateConst_nonneg`, `NonsmoothOptimization.ppm_norm_sub_le_sqrt`,
  `NonsmoothOptimization.ppm_convergesQLinearlyTo`,
  `NonsmoothOptimization.ppm_value_sub_le_rLinear`,
  `NonsmoothOptimization.ppm_values_convergesRLinearlyTo`: `Q`-linear and `R`-linear rates.
- `NonsmoothOptimization.ppmIterComplexity`, `NonsmoothOptimization.ppmIterComplexity_def`,
  `NonsmoothOptimization.ppm_norm_sub_le_of_{ge_ppmIterComplexity,intCeil_le}`,
  `NonsmoothOptimization.coe_ppmIterComplexity_eq_intCeil`,
  `NonsmoothOptimization.ppmFuncComplexity`, `NonsmoothOptimization.ppmFuncComplexity_def`,
  `NonsmoothOptimization.ppm_value_sub_le_of_{ge_ppmFuncComplexity,le_ppmRateConst}`,
  `NonsmoothOptimization.exists_ppm_func_complexity_zero_step_counterexample`: complexity bounds
  and the zero-step boundary counterexample.
- `NonsmoothOptimization.proximal_pl_inequality`,
  `NonsmoothOptimization.ppm_proximalResidual_norm_le`,
  `NonsmoothOptimization.ppmResidualComplexity`, `NonsmoothOptimization.ppmResidualComplexity_def`,
  `NonsmoothOptimization.ppm_proximalResidual_norm_le_of_{ge_ppmResidualComplexity,intCeil_le}`,
  `NonsmoothOptimization.ppm_next_value_sub_le_of_proximalResidual_norm_le`: proximal-PL
  inequality, residual linear convergence, and residual-based complexity bounds.
- `NonsmoothOptimization.erealQuadraticPerturbation`,
  `NonsmoothOptimization.erealQuadraticPerturbation_{def,apply}`,
  `NonsmoothOptimization.quadraticPerturbationModulus`,
  `NonsmoothOptimization.quadraticPerturbationModulus_{def,nonneg}`,
  `NonsmoothOptimization.IsERealWeaklyQuasarConvex.erealQuadraticPerturbation`,
  `NonsmoothOptimization.HasERealLocalQuadraticGrowth.erealQuadraticPerturbation`,
  `NonsmoothOptimization.quadratic_perturbation_preserves_wqc_and_lqg`,
  `NonsmoothOptimization.IsWeaklyQuasarConvex.quadraticPerturbation`,
  `NonsmoothOptimization.HasLocalQuadraticGrowth.quadraticPerturbation`,
  `NonsmoothOptimization.quadratic_perturbation_preserves_wqc_and_lqg_real`: preservation of weak
  quasar-convexity and local quadratic growth under quadratic perturbations.
- `NonsmoothOptimization.ppm_convergence_ppmApplicationExample`,
  `NonsmoothOptimization.exists_nontrivial_ppm_convergence_ppmApplicationExample`: end-to-end
  application of PPM convergence to `ppmApplicationExample` and nontrivial joint witness.

## Source correspondence

Read against `arXiv:2610.10927v1`:
- `\label{Alg: PPM}` (lines 1148–1168): `NonsmoothOptimization.IsPPMTrajectory`,
  `NonsmoothOptimization.exists_isPPMTrajectory`
- `\label{prop:ppm-descent}` (lines 1177–1188):
  `NonsmoothOptimization.IsPPMTrajectory.{step_descent_ereal,step_descent_toReal}`,
  `NonsmoothOptimization.IsPPMTrajectory.{antitone_ereal,antitone_toReal}`
- `\label{thm:ppm-linear}` (lines 1213–1279): `NonsmoothOptimization.ppmContractionFactor`,
  `NonsmoothOptimization.ppm_mem_erealZetaSublevel`,
  `NonsmoothOptimization.ppm_norm_sub_sq_{step_le,le_pow}`,
  `NonsmoothOptimization.ppm_tendsto_{iterates,toReal,ereal}`,
  `NonsmoothOptimization.ppm_linear_convergence`,
  `NonsmoothOptimization.exists_isPPMTrajectory_linear_convergence`
- `\label{cor:ppm-rates}` (lines 1287–1335): `NonsmoothOptimization.ppmRateConst`,
  `NonsmoothOptimization.ppm_norm_sub_le_sqrt`,
  `NonsmoothOptimization.ppm_convergesQLinearlyTo`,
  `NonsmoothOptimization.ppm_value_sub_le_rLinear`,
  `NonsmoothOptimization.ppm_values_convergesRLinearlyTo`
- `\label{cor:ppm-complexity}` (lines 1342–1358): `NonsmoothOptimization.ppmIterComplexity`,
  `NonsmoothOptimization.ppm_norm_sub_le_of_ge_ppmIterComplexity`,
  `NonsmoothOptimization.ppmFuncComplexity`,
  `NonsmoothOptimization.ppm_value_sub_le_of_{ge_ppmFuncComplexity,le_ppmRateConst}`
- `\label{prop:prox-PL}` (lines 1391–1425): `NonsmoothOptimization.proximal_pl_inequality`
- `\label{cor:ppm-residual-rate}` (lines 1433–1447):
  `NonsmoothOptimization.ppm_proximalResidual_norm_le`
- `\label{cor:ppm-residual-complexity}` (lines 1453–1467):
  `NonsmoothOptimization.ppmResidualComplexity`,
  `NonsmoothOptimization.ppm_proximalResidual_norm_le_of_ge_ppmResidualComplexity`,
  `NonsmoothOptimization.ppm_next_value_sub_le_of_proximalResidual_norm_le`
- `\label{lem:quadratic-perturbation}` (lines 1478–1521):
  `NonsmoothOptimization.erealQuadraticPerturbation`,
  `NonsmoothOptimization.quadraticPerturbationModulus`,
  `NonsmoothOptimization.IsERealWeaklyQuasarConvex.erealQuadraticPerturbation`,
  `NonsmoothOptimization.HasERealLocalQuadraticGrowth.erealQuadraticPerturbation`,
  `NonsmoothOptimization.quadratic_perturbation_preserves_wqc_and_lqg`
- `\label{exam:qg-application}` (lines 1616–1622):
  `NonsmoothOptimization.ppm_convergence_ppmApplicationExample`,
  `NonsmoothOptimization.exists_nontrivial_ppm_convergence_ppmApplicationExample`

## Formalization Notes

Read against `arXiv:2610.10927v1`: `\label{cor:ppm-complexity}`(b) states
`K_{\mathrm{func}}(\varepsilon) = \lceil 1 + (2 / -\ln(\tau)) \ln(C / \varepsilon) \rceil`
for every `\varepsilon > 0`, derived from the `k \ge 1` bound in `\label{cor:ppm-rates}`(b).
When `\varepsilon \ge C / \sqrt{\tau}` (so `1 + (2 / -\ln(\tau)) \ln(C / \varepsilon) \le 0`),
the unguarded ceiling yields `K \le 0` (`K = 0`), where the `k \ge 1` function-value bound need not
hold and `h(x^0) - h(\overline{x}) \le \varepsilon` can fail
(`NonsmoothOptimization.exists_ppm_func_complexity_zero_step_counterexample`). The sharp repaired
statement holds either for `0 < \varepsilon \le C`
(`NonsmoothOptimization.ppm_value_sub_le_of_le_ppmRateConst`, where `1 \le K`) or for all
`\varepsilon > 0` with `max 1 ⌈...⌉₊` (`NonsmoothOptimization.ppmFuncComplexity`).
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace NonsmoothOptimization

/-! ### Proximal Point Method Algorithm and Descent Property -/

section PPMAlgorithm
variable {E : Type*} [NormedAddCommGroup E]

/-- A sequence `x : ℕ → E` is a Proximal Point Method (PPM) trajectory for `h : E → EReal` with
step-size sequence `β : ℕ → ℝ` if `x (k + 1) ∈ proximalSet (β k) h (x k)` for every `k : ℕ`. -/
def IsPPMTrajectory (h : E → EReal) (β : ℕ → ℝ) (x : ℕ → E) : Prop :=
  ∀ k : ℕ, x (k + 1) ∈ proximalSet (β k) h (x k)

theorem isPPMTrajectory_def (h : E → EReal) (β : ℕ → ℝ) (x : ℕ → E) :
    IsPPMTrajectory h β x ↔ ∀ k : ℕ, x (k + 1) ∈ proximalSet (β k) h (x k) := Iff.rfl

@[simp, grind =] theorem isPPMTrajectory_iff {h : E → EReal} {β : ℕ → ℝ} {x : ℕ → E} :
    IsPPMTrajectory h β x ↔ ∀ k : ℕ, x (k + 1) ∈ proximalSet (β k) h (x k) := Iff.rfl

/-- Existence of a PPM trajectory starting from any initial point `x₀` in a proper normed space
for a proper lower semicontinuous functional `h` attaining a global minimum and positive step sizes
`β k > 0`. -/
theorem exists_isPPMTrajectory [ProperSpace E] {h : E → EReal} (hp : TauCeti.IsProper h)
    (hlsc : LowerSemicontinuous h) {xBar : E} (hxBar : xBar ∈ argminUniv h) {β : ℕ → ℝ}
    (hβ : ∀ k : ℕ, 0 < β k) (x₀ : E) : ∃ x : ℕ → E, x 0 = x₀ ∧ IsPPMTrajectory h β x := by
  let step : ℕ → E → E := fun k z ↦
    (nonempty_and_isCompact_proximalSet hp hlsc hxBar (hβ k) z).1.some
  let x : ℕ → E := Nat.rec x₀ step
  refine ⟨x, rfl, isPPMTrajectory_iff.2 fun k ↦ ?_⟩
  exact (nonempty_and_isCompact_proximalSet hp hlsc hxBar (hβ k) (x k)).1.some_mem

/-- Sufficient descent inequality (extended-real form) along any PPM trajectory:
`h (x (k + 1)) + ‖x (k + 1) - x k‖ ^ 2 / (2 * β k) ≤ h (x k)`. -/
theorem IsPPMTrajectory.step_descent_ereal {h : E → EReal} {β : ℕ → ℝ} {x : ℕ → E}
    (htraj : IsPPMTrajectory h β x) (k : ℕ) :
    h (x (k + 1)) + ((‖x (k + 1) - x k‖ ^ 2 / (2 * β k) : ℝ) : EReal) ≤ h (x k) := by
  have hmem : x (k + 1) ∈ proximalSetOn Set.univ (β k) h (x k) := by
    rw [← proximalSet_def]
    exact isPPMTrajectory_iff.1 htraj k
  exact prox_descent_ereal (Set.mem_univ (x k)) hmem

/-- Sufficient descent inequality (real-valued form) along a PPM trajectory for proper `h` at any
iterate `x k ∈ effectiveDom h`. -/
theorem IsPPMTrajectory.step_descent_toReal {h : E → EReal} {β : ℕ → ℝ} {x : ℕ → E}
    (htraj : IsPPMTrajectory h β x) (hp : TauCeti.IsProper h) {k : ℕ}
    (hxk : x k ∈ effectiveDom h) :
    (h (x (k + 1))).toReal + ‖x (k + 1) - x k‖ ^ 2 / (2 * β k) ≤ (h (x k)).toReal := by
  have hmem : x (k + 1) ∈ proximalSetOn Set.univ (β k) h (x k) := by
    rw [← proximalSet_def]
    exact isPPMTrajectory_iff.1 htraj k
  exact prox_descent_toReal hp (Set.mem_univ (x k)) hxk hmem

/-- Extended-real function values are non-increasing along any PPM trajectory with positive step
sizes `β k > 0`. -/
theorem IsPPMTrajectory.antitone_ereal {h : E → EReal} {β : ℕ → ℝ} {x : ℕ → E}
    (htraj : IsPPMTrajectory h β x) (hβ : ∀ k : ℕ, 0 < β k) :
    Antitone (fun k ↦ h (x k)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hmem : x (k + 1) ∈ proximalSetOn Set.univ (β k) h (x k) := by
    rw [← proximalSet_def]
    exact isPPMTrajectory_iff.1 htraj k
  exact apply_le_of_mem_proximalSetOn (Set.mem_univ (x k)) (hβ k) hmem

/-- Real-valued function values `(h (x k)).toReal` are non-increasing along a PPM trajectory of a
proper functional whenever `x 0 ∈ effectiveDom h` and `β k > 0` for all `k`. -/
theorem IsPPMTrajectory.antitone_toReal {h : E → EReal} {β : ℕ → ℝ} {x : ℕ → E}
    (htraj : IsPPMTrajectory h β x) (hp : TauCeti.IsProper h) (hβ : ∀ k : ℕ, 0 < β k)
    (hx0 : x 0 ∈ effectiveDom h) : Antitone (fun k ↦ (h (x k)).toReal) := by
  have hdom : ∀ k : ℕ, x k ∈ effectiveDom h := fun k ↦
    mem_effectiveDom_iff.2 <| ne_top_of_le_ne_top (mem_effectiveDom_iff.1 hx0)
      (htraj.antitone_ereal hβ (Nat.zero_le k))
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hstep := htraj.step_descent_toReal hp (hdom k)
  have hpen : 0 ≤ ‖x (k + 1) - x k‖ ^ 2 / (2 * β k) :=
    div_nonneg (sq_nonneg _) (mul_nonneg two_pos.le (hβ k).le)
  linarith

end PPMAlgorithm

/-! ### Linear Convergence of the Proximal Point Method -/

section PPMContractionFactor

/-- Linear contraction factor `τ := 1 / (1 + (μ - ρ) * γ * β')` for PPM under `(ρ, γ)`-weak
quasar-convexity and `μ`-local quadratic growth with lower step-size bound `β'`. -/
noncomputable def ppmContractionFactor (μ ρ γ β' : ℝ) : ℝ := 1 / (1 + (μ - ρ) * γ * β')

theorem ppmContractionFactor_def (μ ρ γ β' : ℝ) :
    ppmContractionFactor μ ρ γ β' = 1 / (1 + (μ - ρ) * γ * β') := rfl

/-- Under `ρ < μ`, `0 < γ`, and `0 < β'`, the contraction factor `ppmContractionFactor μ ρ γ β'`
lies strictly in `(0, 1)`. -/
theorem ppmContractionFactor_mem_Ioo {μ ρ γ β' : ℝ} (hμρ : ρ < μ) (hγ : 0 < γ) (hβ' : 0 < β') :
    ppmContractionFactor μ ρ γ β' ∈ Set.Ioo (0 : ℝ) 1 := by
  have hprod : 0 < (μ - ρ) * γ * β' := mul_pos (mul_pos (sub_pos.2 hμρ) hγ) hβ'
  rw [Set.mem_Ioo, ppmContractionFactor_def]
  exact ⟨one_div_pos.2 (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

private lemma sqrt_ppmContractionFactor_mem_Ioo {μ ρ γ β' : ℝ} (hμρ : ρ < μ) (hγ : 0 < γ)
    (hβ' : 0 < β') : Real.sqrt (ppmContractionFactor μ ρ γ β') ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := ppmContractionFactor_mem_Ioo hμρ hγ hβ'
  exact ⟨Real.sqrt_pos.2 h0, (Real.sqrt_lt' one_pos).2 (by simpa using h1)⟩

private lemma sqrt_ppmContractionFactor_eq_one_div {μ ρ γ β' : ℝ} :
    Real.sqrt (ppmContractionFactor μ ρ γ β') = 1 / Real.sqrt (1 + (μ - ρ) * γ * β') := by
  rw [ppmContractionFactor_def, Real.sqrt_div zero_le_one, Real.sqrt_one]

end PPMContractionFactor

section PPMSublevel
variable {E : Type*} [NormedAddCommGroup E]

/-- **Sublevel invariance of PPM iterates.** If `x 0 ∈ erealZetaSublevel ζ h xBar` and `β k > 0`
for all `k`, then every iterate `x k` remains in `erealZetaSublevel ζ h xBar`. -/
theorem ppm_mem_erealZetaSublevel {ζ : ℝ} {h : E → EReal} {xBar : E} {β : ℕ → ℝ} {x : ℕ → E}
    (hβ : ∀ k : ℕ, 0 < β k) (htraj : IsPPMTrajectory h β x)
    (hx0 : x 0 ∈ erealZetaSublevel ζ h xBar) : ∀ k : ℕ, x k ∈ erealZetaSublevel ζ h xBar := by
  intro k
  rw [mem_erealZetaSublevel_iff] at hx0 ⊢
  exact (htraj.antitone_ereal hβ (Nat.zero_le k)).trans hx0

/-- **Finiteness of PPM iterates in a sublevel.** Under `TauCeti.IsProper h`, `h xBar ≠ ⊤`,
`β k > 0`, and `x 0 ∈ erealZetaSublevel ζ h xBar`, every iterate has `h (x k) ≠ ⊤ ∧ h (x k) ≠ ⊥`.
-/
theorem ppm_finite_of_mem_erealZetaSublevel {ζ : ℝ} {h : E → EReal} {xBar : E} {β : ℕ → ℝ}
    {x : ℕ → E} (hp : TauCeti.IsProper h) (hxBar_top : h xBar ≠ ⊤) (hβ : ∀ k : ℕ, 0 < β k)
    (htraj : IsPPMTrajectory h β x) (hx0 : x 0 ∈ erealZetaSublevel ζ h xBar) :
    ∀ k : ℕ, h (x k) ≠ ⊤ ∧ h (x k) ≠ ⊥ := fun k ↦ by
  have hx_sub : x k ∈ erealZetaSublevelOn ζ h Set.univ xBar := by
    rw [erealZetaSublevelOn_univ]
    exact ppm_mem_erealZetaSublevel hβ htraj hx0 k
  exact ⟨apply_ne_top_of_mem_erealZetaSublevelOn hxBar_top hx_sub, hp.ne_bot (x k)⟩

end PPMSublevel

section PPMLinearConvergence
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **One-step squared-distance contraction for PPM** under `(ρ, γ)`-weak quasar-convexity and
`μ`-local quadratic growth with `ρ < μ` and step sizes `β k ≥ β' > 0`. -/
theorem ppm_norm_sub_sq_step_le {ρ γ μ ζ β' : ℝ} {h : E → EReal} {xBar : E} {β : ℕ → ℝ}
    {x : ℕ → E} (hwqc : IsERealWeaklyQuasarConvex ρ γ h xBar)
    (hqg : HasERealLocalQuadraticGrowth μ ζ h xBar) (hμρ : ρ < μ) (hβ' : 0 < β')
    (hβ : ∀ k : ℕ, β' ≤ β k) (htraj : IsPPMTrajectory h β x)
    (hx0 : x 0 ∈ erealZetaSublevel ζ h xBar) :
    ∀ k : ℕ, ‖x (k + 1) - xBar‖ ^ 2 ≤ ppmContractionFactor μ ρ γ β' * ‖x k - xBar‖ ^ 2 := by
  intro k
  rcases isERealWeaklyQuasarConvex_iff.1 hwqc with ⟨_, hγ, _, _, _⟩
  rcases hasERealLocalQuadraticGrowth_iff.1 hqg with ⟨_, _, _, hqg_for⟩
  have hβpos : ∀ n : ℕ, 0 < β n := fun n ↦ lt_of_lt_of_le hβ' (hβ n)
  have hmem_succ := ppm_mem_erealZetaSublevel hβpos htraj hx0 (k + 1)
  have hqg_succ := hqg_for (x (k + 1)) hmem_succ
  have hchar :=
    sub_le_inner_add_sq_of_mem_proximalSet hwqc (hβpos k) (isPPMTrajectory_iff.1 htraj k)
  have h3pt := inner_sub_sub_eq_half_norm_sq (x (k + 1)) xBar (x k)
  rw [norm_sub_rev xBar (x (k + 1))] at h3pt
  have hγ_pos : 0 < γ := hγ.1
  have hβk_pos : 0 < β k := hβpos k
  have h2γβk_pos : 0 < 2 * γ * β k := by positivity
  have hγ_ne : γ ≠ 0 := hγ_pos.ne'
  have hβk_ne : β k ≠ 0 := hβk_pos.ne'
  have hcomb :
      (μ / 2) * ‖x (k + 1) - xBar‖ ^ 2 ≤
        (1 / (2 * γ * β k)) *
            (‖x k - xBar‖ ^ 2 - ‖x (k + 1) - x k‖ ^ 2 - ‖x (k + 1) - xBar‖ ^ 2) +
          (ρ / 2) * ‖x (k + 1) - xBar‖ ^ 2 := by
    have h_inner_eq :
        (1 / (γ * β k)) * ⟪x (k + 1) - x k, xBar - x (k + 1)⟫_ℝ =
          (1 / (2 * γ * β k)) *
            (‖x k - xBar‖ ^ 2 - ‖x (k + 1) - x k‖ ^ 2 - ‖x (k + 1) - xBar‖ ^ 2) := by
      rw [h3pt]; ring
    linarith [hqg_succ, hchar, h_inner_eq]
  have hmul := mul_le_mul_of_nonneg_left hcomb h2γβk_pos.le
  have hcalc_lhs :
      2 * γ * β k * ((μ / 2) * ‖x (k + 1) - xBar‖ ^ 2) =
        μ * γ * β k * ‖x (k + 1) - xBar‖ ^ 2 := by ring
  have hcalc_rhs :
      2 * γ * β k *
          ((1 / (2 * γ * β k)) *
              (‖x k - xBar‖ ^ 2 - ‖x (k + 1) - x k‖ ^ 2 - ‖x (k + 1) - xBar‖ ^ 2) +
            (ρ / 2) * ‖x (k + 1) - xBar‖ ^ 2) =
        (‖x k - xBar‖ ^ 2 - ‖x (k + 1) - x k‖ ^ 2 - ‖x (k + 1) - xBar‖ ^ 2) +
          ρ * γ * β k * ‖x (k + 1) - xBar‖ ^ 2 := by field_simp
  rw [hcalc_lhs, hcalc_rhs] at hmul
  have hstep_sq :
      (1 + (μ - ρ) * γ * β k) * ‖x (k + 1) - xBar‖ ^ 2 ≤ ‖x k - xBar‖ ^ 2 := by
    linarith [sq_nonneg ‖x (k + 1) - x k‖]
  have hdenom' : 0 < 1 + (μ - ρ) * γ * β' := by
    have hprod : 0 < (μ - ρ) * γ * β' := mul_pos (mul_pos (sub_pos.2 hμρ) hγ_pos) hβ'
    linarith
  have hdenom_le : 1 + (μ - ρ) * γ * β' ≤ 1 + (μ - ρ) * γ * β k := by
    have hcoeff : 0 ≤ (μ - ρ) * γ := mul_nonneg (sub_pos.2 hμρ).le hγ_pos.le
    linarith [mul_le_mul_of_nonneg_left (hβ k) hcoeff]
  have hdenomk : 0 < 1 + (μ - ρ) * γ * β k := lt_of_lt_of_le hdenom' hdenom_le
  calc ‖x (k + 1) - xBar‖ ^ 2
      ≤ ‖x k - xBar‖ ^ 2 / (1 + (μ - ρ) * γ * β k) := (le_div_iff₀ hdenomk).2 (by linarith)
    _ ≤ ‖x k - xBar‖ ^ 2 / (1 + (μ - ρ) * γ * β') :=
        div_le_div_of_nonneg_left (sq_nonneg _) hdenom' hdenom_le
    _ = ppmContractionFactor μ ρ γ β' * ‖x k - xBar‖ ^ 2 := by
        rw [ppmContractionFactor_def, one_div, div_eq_mul_inv, mul_comm]

/-- **Multi-step squared-distance contraction for PPM**:
`‖x k - xBar‖ ^ 2 ≤ (ppmContractionFactor μ ρ γ β') ^ k * ‖x 0 - xBar‖ ^ 2` for all `k`. -/
theorem ppm_norm_sub_sq_le_pow {ρ γ μ ζ β' : ℝ} {h : E → EReal} {xBar : E} {β : ℕ → ℝ}
    {x : ℕ → E} (hwqc : IsERealWeaklyQuasarConvex ρ γ h xBar)
    (hqg : HasERealLocalQuadraticGrowth μ ζ h xBar) (hμρ : ρ < μ) (hβ' : 0 < β')
    (hβ : ∀ k : ℕ, β' ≤ β k) (htraj : IsPPMTrajectory h β x)
    (hx0 : x 0 ∈ erealZetaSublevel ζ h xBar) :
    ∀ k : ℕ, ‖x k - xBar‖ ^ 2 ≤ (ppmContractionFactor μ ρ γ β') ^ k * ‖x 0 - xBar‖ ^ 2 := by
  rcases isERealWeaklyQuasarConvex_iff.1 hwqc with ⟨_, hγ, _, _, _⟩
  have hτ_pos : 0 ≤ ppmContractionFactor μ ρ γ β' :=
    (ppmContractionFactor_mem_Ioo hμρ hγ.1 hβ').1.le
  have hstep := ppm_norm_sub_sq_step_le hwqc hqg hμρ hβ' hβ htraj hx0
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    calc ‖x (k + 1) - xBar‖ ^ 2
        ≤ ppmContractionFactor μ ρ γ β' * ‖x k - xBar‖ ^ 2 := hstep k
      _ ≤ ppmContractionFactor μ ρ γ β' *
            ((ppmContractionFactor μ ρ γ β') ^ k * ‖x 0 - xBar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ih hτ_pos
      _ = (ppmContractionFactor μ ρ γ β') ^ (k + 1) * ‖x 0 - xBar‖ ^ 2 := by
          rw [pow_succ']; ring

private lemma ppm_norm_sub_le_pow_sqrt {ρ γ μ ζ β' : ℝ} {h : E → EReal} {xBar : E} {β : ℕ → ℝ}
    {x : ℕ → E} (hwqc : IsERealWeaklyQuasarConvex ρ γ h xBar)
    (hqg : HasERealLocalQuadraticGrowth μ ζ h xBar) (hμρ : ρ < μ) (hβ' : 0 < β')
    (hβ : ∀ k : ℕ, β' ≤ β k) (htraj : IsPPMTrajectory h β x)
    (hx0 : x 0 ∈ erealZetaSublevel ζ h xBar) (k : ℕ) :
    ‖x k - xBar‖ ≤
      (Real.sqrt (ppmContractionFactor μ ρ γ β')) ^ k * ‖x 0 - xBar‖ := by
  rcases isERealWeaklyQuasarConvex_iff.1 hwqc with ⟨_, hγ, _, _, _⟩
  have hτ0 : 0 ≤ ppmContractionFactor μ ρ γ β' :=
    (ppmContractionFactor_mem_Ioo hμρ hγ.1 hβ').1.le
  have hsq := ppm_norm_sub_sq_le_pow hwqc hqg hμρ hβ' hβ htraj hx0 k
  have hrhs_eq :
      (ppmContractionFactor μ ρ γ β') ^ k * ‖x 0 - xBar‖ ^ 2 =
        ((Real.sqrt (ppmContractionFactor μ ρ γ β')) ^ k * ‖x 0 - xBar‖) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt hτ0]
  rw [hrhs_eq] at hsq
  have hsqrt := Real.sqrt_le_sqrt hsq
  have hrhs_nn : 0 ≤ (Real.sqrt (ppmContractionFactor μ ρ γ β')) ^ k * ‖x 0 - xBar‖ := by
    positivity
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hrhs_nn] at hsqrt

private lemma ppm_value_sub_le_inner_bound {ρ γ β' : ℝ} {h : E → EReal} {xBar : E} {β : ℕ → ℝ}
    {x : ℕ → E} (hwqc : IsERealWeaklyQuasarConvex ρ γ h xBar) (hβ' : 0 < β')
    (hβ : ∀ k : ℕ, β' ≤ β k) (htraj : IsPPMTrajectory h β x) (k : ℕ) :
    0 ≤ (h (x (k + 1))).toReal - (h xBar).toReal ∧
      (h (x (k + 1))).toReal - (h xBar).toReal ≤
        (ρ / 2) * ‖x (k + 1) - xBar‖ ^ 2 +
          (1 / (γ * β')) * ‖x (k + 1) - x k‖ * ‖x (k + 1) - xBar‖ := by
  rcases isERealWeaklyQuasarConvex_iff.1 hwqc with ⟨_, hγ, hp, hxBar, _⟩
  have hγ_pos : 0 < γ := hγ.1
  have hβk_pos : 0 < β k := lt_of_lt_of_le hβ' (hβ k)
  have hxBar_top : h xBar ≠ ⊤ := apply_ne_top_of_mem_argminUniv hp hxBar
  have hx_dom : x (k + 1) ∈ effectiveDom h :=
    mem_effectiveDom_of_mem_proximalSet hp (isPPMTrajectory_iff.1 htraj k)
  have hmin : h xBar ≤ h (x (k + 1)) := (mem_argminUniv_iff.1 hxBar) (x (k + 1))
  rw [← EReal.coe_toReal hxBar_top (hp.ne_bot xBar),
    ← EReal.coe_toReal (mem_effectiveDom_iff.1 hx_dom) (hp.ne_bot (x (k + 1))),
    EReal.coe_le_coe_iff] at hmin
  refine ⟨by linarith, ?_⟩
  have hchar := sub_le_inner_add_sq_of_mem_proximalSet hwqc hβk_pos (isPPMTrajectory_iff.1 htraj k)
  have hcs :
      ⟪x (k + 1) - x k, xBar - x (k + 1)⟫_ℝ ≤ ‖x (k + 1) - x k‖ * ‖x (k + 1) - xBar‖ := by
    simpa [norm_sub_rev] using real_inner_le_norm (x (k + 1) - x k) (xBar - x (k + 1))
  have hcoef_le : 1 / (γ * β k) ≤ 1 / (γ * β') :=
    div_le_div_of_nonneg_left zero_le_one (mul_pos hγ_pos hβ')
      (mul_le_mul_of_nonneg_left (hβ k) hγ_pos.le)
  have h1 : (1 / (γ * β k)) * ⟪x (k + 1) - x k, xBar - x (k + 1)⟫_ℝ ≤
      (1 / (γ * β k)) * (‖x (k + 1) - x k‖ * ‖x (k + 1) - xBar‖) :=
    mul_le_mul_of_nonneg_left hcs (by positivity)
  have h2 : (1 / (γ * β k)) * (‖x (k + 1) - x k‖ * ‖x (k + 1) - xBar‖) ≤
      (1 / (γ * β')) * (‖x (k + 1) - x k‖ * ‖x (k + 1) - xBar‖) :=
    mul_le_mul_of_nonneg_right hcoef_le (by positivity)
  linarith

/-- **Iterate convergence of PPM**: `x` converges to `xBar` in norm. -/
theorem ppm_tendsto_iterates {ρ γ μ ζ β' : ℝ} {h : E → EReal} {xBar : E} {β : ℕ → ℝ} {x : ℕ → E}
    (hwqc : IsERealWeaklyQuasarConvex ρ γ h xBar)
    (hqg : HasERealLocalQuadraticGrowth μ ζ h xBar) (hμρ : ρ < μ) (hβ' : 0 < β')
    (hβ : ∀ k : ℕ, β' ≤ β k) (htraj : IsPPMTrajectory h β x)
    (hx0 : x 0 ∈ erealZetaSublevel ζ h xBar) : Tendsto x atTop (𝓝 xBar) := by
  rcases isERealWeaklyQuasarConvex_iff.1 hwqc with ⟨_, hγ, _, _, _⟩
  obtain ⟨hτ0, hτ1⟩ := ppmContractionFactor_mem_Ioo hμρ hγ.1 hβ'
  have hpow : Tendsto (fun k : ℕ ↦ (ppmContractionFactor μ ρ γ β') ^ k * ‖x 0 - xBar‖ ^ 2)
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hτ0.le hτ1).mul_const (‖x 0 - xBar‖ ^ 2)
  have hsq : Tendsto (fun k : ℕ ↦ ‖x k - xBar‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ sq_nonneg _)
      (ppm_norm_sub_sq_le_pow hwqc hqg hμρ hβ' hβ htraj hx0) hpow
  have hnorm : Tendsto (fun k : ℕ ↦ ‖x k - xBar‖) atTop (𝓝 0) := by
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
  exact tendsto_iff_norm_sub_tendsto_zero.2 hnorm

/-- **Real-valued objective convergence of PPM**: `(h (x k)).toReal → (h xBar).toReal`. -/
theorem ppm_tendsto_toReal {ρ γ μ ζ β' : ℝ} {h : E → EReal} {xBar : E} {β : ℕ → ℝ} {x : ℕ → E}
    (hwqc : IsERealWeaklyQuasarConvex ρ γ h xBar)
    (hqg : HasERealLocalQuadraticGrowth μ ζ h xBar) (hμρ : ρ < μ) (hβ' : 0 < β')
    (hβ : ∀ k : ℕ, β' ≤ β k) (htraj : IsPPMTrajectory h β x)
    (hx0 : x 0 ∈ erealZetaSublevel ζ h xBar) :
    Tendsto (fun k ↦ (h (x k)).toReal) atTop (𝓝 (h xBar).toReal) := by
  rcases isERealWeaklyQuasarConvex_iff.1 hwqc with ⟨_, hγ, _, _, _⟩
  have hx_tend := ppm_tendsto_iterates hwqc hqg hμρ hβ' hβ htraj hx0
  have hnorm : Tendsto (fun k ↦ ‖x k - xBar‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hx_tend
  have hnorm_succ : Tendsto (fun k ↦ ‖x (k + 1) - xBar‖) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).2 hnorm
  have hdiff_succ : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
    have hsum : Tendsto (fun k ↦ ‖x (k + 1) - xBar‖ + ‖x k - xBar‖) atTop (𝓝 0) := by
      simpa using hnorm_succ.add hnorm
    exact squeeze_zero (fun k ↦ norm_nonneg _)
      (fun k ↦ by
        simpa [norm_sub_rev] using norm_sub_le_norm_sub_add_norm_sub (x (k + 1)) xBar (x k))
      hsum
  have hrhs : Tendsto (fun k : ℕ ↦
      (ρ / 2) * ‖x (k + 1) - xBar‖ ^ 2 +
        (1 / (γ * β')) * ‖x (k + 1) - x k‖ * ‖x (k + 1) - xBar‖) atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := ρ / 2)).mul (hnorm_succ.pow 2)
    have h2 := ((tendsto_const_nhds (x := 1 / (γ * β'))).mul hdiff_succ).mul hnorm_succ
    simpa using h1.add h2
  have hsub_succ : Tendsto (fun k ↦ (h (x (k + 1))).toReal - (h xBar).toReal) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (ppm_value_sub_le_inner_bound hwqc hβ' hβ htraj k).1)
      (fun k ↦ (ppm_value_sub_le_inner_bound hwqc hβ' hβ htraj k).2) hrhs
  have hval_succ : Tendsto (fun k ↦ (h (x (k + 1))).toReal) atTop (𝓝 (h xBar).toReal) := by
    simpa using hsub_succ.add (tendsto_const_nhds (x := (h xBar).toReal))
  exact (tendsto_add_atTop_iff_nat 1).1 hval_succ

/-- **Extended-real objective convergence of PPM**: `h (x k) → h xBar` in `EReal`. -/
theorem ppm_tendsto_ereal {ρ γ μ ζ β' : ℝ} {h : E → EReal} {xBar : E} {β : ℕ → ℝ} {x : ℕ → E}
    (hwqc : IsERealWeaklyQuasarConvex ρ γ h xBar)
    (hqg : HasERealLocalQuadraticGrowth μ ζ h xBar) (hμρ : ρ < μ) (hβ' : 0 < β')
    (hβ : ∀ k : ℕ, β' ≤ β k) (htraj : IsPPMTrajectory h β x)
    (hx0 : x 0 ∈ erealZetaSublevel ζ h xBar) : Tendsto (fun k ↦ h (x k)) atTop (𝓝 (h xBar)) := by
  rcases isERealWeaklyQuasarConvex_iff.1 hwqc with ⟨_, _, hp, hxBar, _⟩
  rcases hasERealLocalQuadraticGrowth_iff.1 hqg with ⟨_, hxBar_bot, hxBar_top, _⟩
  have hβpos : ∀ k : ℕ, 0 < β k := fun k ↦ lt_of_lt_of_le hβ' (hβ k)
  have hfin := ppm_finite_of_mem_erealZetaSublevel hp hxBar_top hβpos htraj hx0
  have htend_coe :
      Tendsto (fun k ↦ ((h (x k)).toReal : EReal)) atTop (𝓝 ((h xBar).toReal : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp
      (ppm_tendsto_toReal hwqc hqg hμρ hβ' hβ htraj hx0)
  have hfun : (fun k ↦ ((h (x k)).toReal : EReal)) = fun k ↦ h (x k) :=
    funext fun k ↦ EReal.coe_toReal (hfin k).1 (hfin k).2
  rwa [hfun, EReal.coe_toReal hxBar_top hxBar_bot] at htend_coe

/-- **Convergence of PPM under local quadratic growth**: combines sublevel invariance, finiteness,
one-step and multi-step squared-distance contraction, iterate convergence, and objective value
convergence in both `ℝ` and `EReal`. -/
theorem ppm_linear_convergence {ρ γ μ ζ β' : ℝ} {h : E → EReal} {xBar : E} {β : ℕ → ℝ}
    {x : ℕ → E} (hwqc : IsERealWeaklyQuasarConvex ρ γ h xBar)
    (hqg : HasERealLocalQuadraticGrowth μ ζ h xBar) (hμρ : ρ < μ) (hβ' : 0 < β')
    (hβ : ∀ k : ℕ, β' ≤ β k) (htraj : IsPPMTrajectory h β x)
    (hx0 : x 0 ∈ erealZetaSublevel ζ h xBar) :
    let τ := ppmContractionFactor μ ρ γ β'
    τ ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ k : ℕ, x k ∈ erealZetaSublevel ζ h xBar ∧ h (x k) ≠ ⊤ ∧ h (x k) ≠ ⊥) ∧
      (∀ k : ℕ, ‖x (k + 1) - xBar‖ ^ 2 ≤ τ * ‖x k - xBar‖ ^ 2 ∧
        τ * ‖x k - xBar‖ ^ 2 ≤ τ ^ (k + 1) * ‖x 0 - xBar‖ ^ 2) ∧
      Tendsto x atTop (𝓝 xBar) ∧
      Tendsto (fun k ↦ (h (x k)).toReal) atTop (𝓝 (h xBar).toReal) ∧
      Tendsto (fun k ↦ h (x k)) atTop (𝓝 (h xBar)) := by
  rcases isERealWeaklyQuasarConvex_iff.1 hwqc with ⟨_, hγ, hp, _, _⟩
  rcases hasERealLocalQuadraticGrowth_iff.1 hqg with ⟨_, _, hxBar_top, _⟩
  have hβpos : ∀ k : ℕ, 0 < β k := fun k ↦ lt_of_lt_of_le hβ' (hβ k)
  have hτ_mem := ppmContractionFactor_mem_Ioo hμρ hγ.1 hβ'
  have hsub := ppm_mem_erealZetaSublevel hβpos htraj hx0
  have hfin := ppm_finite_of_mem_erealZetaSublevel hp hxBar_top hβpos htraj hx0
  have hstep := ppm_norm_sub_sq_step_le hwqc hqg hμρ hβ' hβ htraj hx0
  have hpow := ppm_norm_sub_sq_le_pow hwqc hqg hμρ hβ' hβ htraj hx0
  refine ⟨hτ_mem, fun k ↦ ⟨hsub k, hfin k⟩, fun k ↦ ⟨hstep k, ?_⟩,
    ppm_tendsto_iterates hwqc hqg hμρ hβ' hβ htraj hx0,
    ppm_tendsto_toReal hwqc hqg hμρ hβ' hβ htraj hx0,
    ppm_tendsto_ereal hwqc hqg hμρ hβ' hβ htraj hx0⟩
  calc ppmContractionFactor μ ρ γ β' * ‖x k - xBar‖ ^ 2
      ≤ ppmContractionFactor μ ρ γ β' *
          ((ppmContractionFactor μ ρ γ β') ^ k * ‖x 0 - xBar‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hpow k) hτ_mem.1.le
    _ = (ppmContractionFactor μ ρ γ β') ^ (k + 1) * ‖x 0 - xBar‖ ^ 2 := by
        rw [pow_succ']; ring

/-- **Existence and linear convergence of PPM** in a proper inner product space for lower
semicontinuous `(ρ, γ)`-weakly quasar-convex functionals satisfying `μ`-local quadratic growth with
`ρ < μ`, starting from any `x₀ ∈ erealZetaSublevel ζ h xBar`. -/
theorem exists_isPPMTrajectory_linear_convergence [ProperSpace E] {ρ γ μ ζ β' : ℝ} {h : E → EReal}
    {xBar : E} (hwqc : IsERealWeaklyQuasarConvex ρ γ h xBar) (hlsc : LowerSemicontinuous h)
    (hqg : HasERealLocalQuadraticGrowth μ ζ h xBar) (hμρ : ρ < μ) (hβ' : 0 < β') {β : ℕ → ℝ}
    (hβ : ∀ k : ℕ, β' ≤ β k) {x₀ : E} (hx0 : x₀ ∈ erealZetaSublevel ζ h xBar) :
    let τ := ppmContractionFactor μ ρ γ β'
    ∃ x : ℕ → E, x 0 = x₀ ∧ IsPPMTrajectory h β x ∧
      τ ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ k : ℕ, x k ∈ erealZetaSublevel ζ h xBar ∧ h (x k) ≠ ⊤ ∧ h (x k) ≠ ⊥) ∧
      (∀ k : ℕ, ‖x (k + 1) - xBar‖ ^ 2 ≤ τ * ‖x k - xBar‖ ^ 2 ∧
        τ * ‖x k - xBar‖ ^ 2 ≤ τ ^ (k + 1) * ‖x 0 - xBar‖ ^ 2) ∧
      Tendsto x atTop (𝓝 xBar) ∧
      Tendsto (fun k ↦ (h (x k)).toReal) atTop (𝓝 (h xBar).toReal) ∧
      Tendsto (fun k ↦ h (x k)) atTop (𝓝 (h xBar)) := by
  rcases isERealWeaklyQuasarConvex_iff.1 hwqc with ⟨_, _, hp, hxBar, _⟩
  have hβpos : ∀ k : ℕ, 0 < β k := fun k ↦ lt_of_lt_of_le hβ' (hβ k)
  obtain ⟨x, hx0_eq, htraj⟩ := exists_isPPMTrajectory hp hlsc hxBar hβpos x₀
  exact ⟨x, hx0_eq, htraj,
    ppm_linear_convergence hwqc hqg hμρ hβ' hβ htraj (hx0_eq ▸ hx0)⟩

end PPMLinearConvergence

/-! ### Quantitative Convergence Rates and Iteration Complexity -/

section PPMRates
variable {E : Type*} [NormedAddCommGroup E]

/-- Function-value R-linear convergence prefactor
`C := (ρ / 2 + (1 / (γ * β')) * (1 + Real.sqrt τ)) * ‖x₀ - xBar‖ ^ 2`. -/
noncomputable def ppmRateConst (ρ γ β' τ : ℝ) (x₀ xBar : E) : ℝ :=
  (ρ / 2 + (1 / (γ * β')) * (1 + Real.sqrt τ)) * ‖x₀ - xBar‖ ^ 2

theorem ppmRateConst_def (ρ γ β' τ : ℝ) (x₀ xBar : E) :
    ppmRateConst ρ γ β' τ x₀ xBar =
      (ρ / 2 + (1 / (γ * β')) * (1 + Real.sqrt τ)) * ‖x₀ - xBar‖ ^ 2 := rfl

/-- Nonnegativity of `ppmRateConst ρ γ β' τ x₀ xBar` when `0 ≤ ρ`, `0 < γ`, and `0 < β'`. -/
theorem ppmRateConst_nonneg {ρ γ β' τ : ℝ} (hρ : 0 ≤ ρ) (hγ : 0 < γ) (hβ' : 0 < β')
    (x₀ xBar : E) : 0 ≤ ppmRateConst ρ γ β' τ x₀ xBar := by
  rw [ppmRateConst_def]
  have hsq : 0 ≤ Real.sqrt τ := Real.sqrt_nonneg τ
  positivity

end PPMRates

section PPMRatesConvergence
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Quantitative Q-linear step bound for PPM iterates**:
`‖x (k + 1) - xBar‖ ≤ (1 / Real.sqrt (1 + (μ - ρ) * γ * β')) * ‖x k - xBar‖`. -/
theorem ppm_norm_sub_le_sqrt {ρ γ μ ζ β' : ℝ} {h : E → EReal} {xBar : E} {β : ℕ → ℝ}
    {x : ℕ → E} (hwqc : IsERealWeaklyQuasarConvex ρ γ h xBar)
    (hqg : HasERealLocalQuadraticGrowth μ ζ h xBar) (hμρ : ρ < μ) (hβ' : 0 < β')
    (hβ : ∀ k : ℕ, β' ≤ β k) (htraj : IsPPMTrajectory h β x)
    (hx0 : x 0 ∈ erealZetaSublevel ζ h xBar) :
    ∀ k : ℕ, ‖x (k + 1) - xBar‖ ≤ (1 / Real.sqrt (1 + (μ - ρ) * γ * β')) * ‖x k - xBar‖ := by
  rcases isERealWeaklyQuasarConvex_iff.1 hwqc with ⟨_, hγ, _, _, _⟩
  have hdenom : 0 < 1 + (μ - ρ) * γ * β' := by
    have hprod : 0 < (μ - ρ) * γ * β' := mul_pos (mul_pos (sub_pos.2 hμρ) hγ.1) hβ'
    linarith
  have hstep := ppm_norm_sub_sq_step_le hwqc hqg hμρ hβ' hβ htraj hx0
  intro k
  have hsq : ‖x (k + 1) - xBar‖ ^ 2 ≤
      ((1 / Real.sqrt (1 + (μ - ρ) * γ * β')) * ‖x k - xBar‖) ^ 2 := by
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hdenom.le, ← ppmContractionFactor_def]
    exact hstep k
  have hsqrt := Real.sqrt_le_sqrt hsq
  have hrhs_nn : 0 ≤ (1 / Real.sqrt (1 + (μ - ρ) * γ * β')) * ‖x k - xBar‖ := by positivity
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hrhs_nn] at hsqrt

/-- **Q-linear convergence of PPM iterates** to `xBar`. -/
theorem ppm_convergesQLinearlyTo {ρ γ μ ζ β' : ℝ} {h : E → EReal} {xBar : E} {β : ℕ → ℝ}
    {x : ℕ → E} (hwqc : IsERealWeaklyQuasarConvex ρ γ h xBar)
    (hqg : HasERealLocalQuadraticGrowth μ ζ h xBar) (hμρ : ρ < μ) (hβ' : 0 < β')
    (hβ : ∀ k : ℕ, β' ≤ β k) (htraj : IsPPMTrajectory h β x)
    (hx0 : x 0 ∈ erealZetaSublevel ζ h xBar) : ConvergesQLinearlyTo x xBar := by
  rcases isERealWeaklyQuasarConvex_iff.1 hwqc with ⟨_, hγ, _, _, _⟩
  refine convergesQLinearlyTo_iff.2 ⟨ppm_tendsto_iterates hwqc hqg hμρ hβ' hβ htraj hx0,
    Real.sqrt (ppmContractionFactor μ ρ γ β'),
    sqrt_ppmContractionFactor_mem_Ioo hμρ hγ.1 hβ', eventually_atTop.2 ⟨0, fun k _ ↦ ?_⟩⟩
  rw [sqrt_ppmContractionFactor_eq_one_div]
  exact ppm_norm_sub_le_sqrt hwqc hqg hμρ hβ' hβ htraj hx0 k

/-- **Quantitative R-linear convergence bound for PPM function values**: for all `k ≥ 1`,
`(h (x k)).toReal - (h xBar).toReal ≤ ppmRateConst ρ γ β' τ (x 0) xBar * (Real.sqrt τ) ^ (k - 1)`.
-/
theorem ppm_value_sub_le_rLinear {ρ γ μ ζ β' : ℝ} {h : E → EReal} {xBar : E} {β : ℕ → ℝ}
    {x : ℕ → E} (hwqc : IsERealWeaklyQuasarConvex ρ γ h xBar)
    (hqg : HasERealLocalQuadraticGrowth μ ζ h xBar) (hμρ : ρ < μ) (hβ' : 0 < β')
    (hβ : ∀ k : ℕ, β' ≤ β k) (htraj : IsPPMTrajectory h β x)
    (hx0 : x 0 ∈ erealZetaSublevel ζ h xBar) :
    ∀ k ≥ 1, (h (x k)).toReal - (h xBar).toReal ≤
      ppmRateConst ρ γ β' (ppmContractionFactor μ ρ γ β') (x 0) xBar *
        (Real.sqrt (ppmContractionFactor μ ρ γ β')) ^ (k - 1) := by
  rcases isERealWeaklyQuasarConvex_iff.1 hwqc with ⟨hρ, hγ, _, _, _⟩
  set τ := ppmContractionFactor μ ρ γ β'
  set s := Real.sqrt τ
  obtain ⟨hs0, hs1⟩ := sqrt_ppmContractionFactor_mem_Ioo hμρ hγ.1 hβ'
  have hτ0 : 0 ≤ τ := (ppmContractionFactor_mem_Ioo hμρ hγ.1 hβ').1.le
  intro n hn
  obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  subst hk_eq
  rw [Nat.succ_sub_one]
  have hinner := (ppm_value_sub_le_inner_bound hwqc hβ' hβ htraj k).2
  have hk0 := ppm_norm_sub_le_pow_sqrt hwqc hqg hμρ hβ' hβ htraj hx0 k
  have hk1 := ppm_norm_sub_le_pow_sqrt hwqc hqg hμρ hβ' hβ htraj hx0 (k + 1)
  have hsq1 := ppm_norm_sub_sq_le_pow hwqc hqg hμρ hβ' hβ htraj hx0 (k + 1)
  have hdiff : ‖x (k + 1) - x k‖ ≤ s ^ k * (1 + s) * ‖x 0 - xBar‖ := by
    calc ‖x (k + 1) - x k‖
        ≤ ‖x (k + 1) - xBar‖ + ‖x k - xBar‖ := by
          simpa [norm_sub_rev] using norm_sub_le_norm_sub_add_norm_sub (x (k + 1)) xBar (x k)
      _ ≤ s ^ (k + 1) * ‖x 0 - xBar‖ + s ^ k * ‖x 0 - xBar‖ := add_le_add hk1 hk0
      _ = s ^ k * (1 + s) * ‖x 0 - xBar‖ := by rw [pow_succ]; ring
  have hτ_pow_le : τ ^ (k + 1) ≤ s ^ k := by
    have hpow_eq : τ ^ (k + 1) = s ^ (2 * k + 2) := by
      rw [show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul, Real.sq_sqrt hτ0]
    rw [hpow_eq]
    exact pow_le_pow_of_le_one hs0.le hs1.le (by omega)
  have hs_le_one : s ^ (k + 1) ≤ 1 := pow_le_one₀ hs0.le hs1.le
  have hterm1 : (ρ / 2) * ‖x (k + 1) - xBar‖ ^ 2 ≤ (ρ / 2) * ‖x 0 - xBar‖ ^ 2 * s ^ k := by
    calc (ρ / 2) * ‖x (k + 1) - xBar‖ ^ 2
        ≤ (ρ / 2) * (τ ^ (k + 1) * ‖x 0 - xBar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq1 (by positivity)
      _ ≤ (ρ / 2) * (s ^ k * ‖x 0 - xBar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hτ_pow_le (sq_nonneg _))
            (by positivity)
      _ = (ρ / 2) * ‖x 0 - xBar‖ ^ 2 * s ^ k := by ring
  have hterm2 : (1 / (γ * β')) * ‖x (k + 1) - x k‖ * ‖x (k + 1) - xBar‖ ≤
      (1 / (γ * β')) * (1 + s) * ‖x 0 - xBar‖ ^ 2 * s ^ k := by
    have hcoef_nn : 0 ≤ 1 / (γ * β') := div_nonneg zero_le_one (mul_pos hγ.1 hβ').le
    have hmul := mul_le_mul hdiff hk1 (norm_nonneg _) (by positivity)
    calc (1 / (γ * β')) * ‖x (k + 1) - x k‖ * ‖x (k + 1) - xBar‖
        = (1 / (γ * β')) * (‖x (k + 1) - x k‖ * ‖x (k + 1) - xBar‖) := by ring
      _ ≤ (1 / (γ * β')) * ((s ^ k * (1 + s) * ‖x 0 - xBar‖) * (s ^ (k + 1) * ‖x 0 - xBar‖)) :=
          mul_le_mul_of_nonneg_left hmul hcoef_nn
      _ = (1 / (γ * β')) * (1 + s) * ‖x 0 - xBar‖ ^ 2 * s ^ k * s ^ (k + 1) := by ring
      _ ≤ (1 / (γ * β')) * (1 + s) * ‖x 0 - xBar‖ ^ 2 * s ^ k * 1 :=
          mul_le_mul_of_nonneg_left hs_le_one (by positivity)
      _ = (1 / (γ * β')) * (1 + s) * ‖x 0 - xBar‖ ^ 2 * s ^ k := by ring
  rw [ppmRateConst_def]
  linarith

/-- **R-linear convergence of PPM function values** `(h (x k)).toReal` to `(h xBar).toReal`. -/
theorem ppm_values_convergesRLinearlyTo {ρ γ μ ζ β' : ℝ} {h : E → EReal} {xBar : E}
    {β : ℕ → ℝ} {x : ℕ → E} (hwqc : IsERealWeaklyQuasarConvex ρ γ h xBar)
    (hqg : HasERealLocalQuadraticGrowth μ ζ h xBar) (hμρ : ρ < μ) (hβ' : 0 < β')
    (hβ : ∀ k : ℕ, β' ≤ β k) (htraj : IsPPMTrajectory h β x)
    (hx0 : x 0 ∈ erealZetaSublevel ζ h xBar) :
    ConvergesRLinearlyTo (fun k ↦ (h (x k)).toReal) (h xBar).toReal := by
  rcases isERealWeaklyQuasarConvex_iff.1 hwqc with ⟨hρ, hγ, _, _, _⟩
  set τ := ppmContractionFactor μ ρ γ β'
  set s := Real.sqrt τ
  obtain ⟨hs0, hs1⟩ := sqrt_ppmContractionFactor_mem_Ioo hμρ hγ.1 hβ'
  set C := (ppmRateConst ρ γ β' τ (x 0) xBar + 1) / s
  have hC_pos : 0 < C := by
    have hnn := ppmRateConst_nonneg (τ := τ) hρ hγ.1 hβ' (x 0) xBar
    positivity
  refine convergesRLinearlyTo_iff.2 ⟨ppm_tendsto_toReal hwqc hqg hμρ hβ' hβ htraj hx0,
    s, ⟨hs0, hs1⟩, C, hC_pos, eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hnn := (ppm_value_sub_le_inner_bound hwqc hβ' hβ htraj m).1
  have hr := ppm_value_sub_le_rLinear hwqc hqg hμρ hβ' hβ htraj hx0 m.succ (by omega)
  rw [Nat.succ_sub_one] at hr
  rw [Real.norm_of_nonneg hnn]
  have hs_ne : s ≠ 0 := hs0.ne'
  calc (h (x m.succ)).toReal - (h xBar).toReal
      ≤ ppmRateConst ρ γ β' τ (x 0) xBar * s ^ m := hr
    _ ≤ (ppmRateConst ρ γ β' τ (x 0) xBar + 1) * s ^ m := by
        linarith [pow_nonneg hs0.le m]
    _ = C * s ^ m.succ := by
        dsimp [C]; rw [pow_succ]; field_simp [hs_ne]

end PPMRatesConvergence

/-! ### Iteration Complexity Bounds and Boundary Counterexample -/

section PPMComplexityDefs

/-- Iteration complexity bound `⌈(2 / -Real.log τ) * Real.log (‖x₀ - xBar‖ / ε)⌉₊` for
achieving `‖x K - xBar‖ ≤ ε`. -/
noncomputable def ppmIterComplexity {E : Type*} [NormedAddCommGroup E] (τ : ℝ) (x₀ xBar : E)
    (ε : ℝ) : ℕ :=
  ⌈(2 / -Real.log τ) * Real.log (‖x₀ - xBar‖ / ε)⌉₊

theorem ppmIterComplexity_def {E : Type*} [NormedAddCommGroup E] (τ : ℝ) (x₀ xBar : E)
    (ε : ℝ) :
    ppmIterComplexity τ x₀ xBar ε = ⌈(2 / -Real.log τ) * Real.log (‖x₀ - xBar‖ / ε)⌉₊ := rfl

/-- When `τ ∈ (0, 1)`, `0 < ε`, and `ε ≤ ‖x₀ - xBar‖`, the natural-number iterate complexity
casts to the integer ceiling `⌈(2 / -Real.log τ) * Real.log (‖x₀ - xBar‖ / ε)⌉`. -/
theorem coe_ppmIterComplexity_eq_intCeil {E : Type*} [NormedAddCommGroup E] {τ ε : ℝ}
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) {x₀ xBar : E} (hε_le : ε ≤ ‖x₀ - xBar‖) :
    (ppmIterComplexity τ x₀ xBar ε : ℤ) =
      ⌈(2 / -Real.log τ) * Real.log (‖x₀ - xBar‖ / ε)⌉ := by
  have hlog_neg : Real.log τ < 0 := Real.log_neg hτ.1 hτ.2
  have hdiv_ge : 1 ≤ ‖x₀ - xBar‖ / ε := (one_le_div hε).2 hε_le
  have hnn : 0 ≤ (2 / -Real.log τ) * Real.log (‖x₀ - xBar‖ / ε) :=
    mul_nonneg (div_nonneg two_pos.le (neg_pos.2 hlog_neg).le) (Real.log_nonneg hdiv_ge)
  rw [ppmIterComplexity_def]
  exact Int.natCast_ceil_eq_ceil hnn

/-- Function-value complexity bound `max 1 ⌈1 + (2 / -Real.log τ) * Real.log (C / ε)⌉₊` for
achieving `(h (x K)).toReal - (h xBar).toReal ≤ ε`. -/
noncomputable def ppmFuncComplexity (τ C ε : ℝ) : ℕ :=
  max 1 ⌈1 + (2 / -Real.log τ) * Real.log (C / ε)⌉₊

theorem ppmFuncComplexity_def (τ C ε : ℝ) :
    ppmFuncComplexity τ C ε = max 1 ⌈1 + (2 / -Real.log τ) * Real.log (C / ε)⌉₊ := rfl

/-- Residual complexity bound `⌈(2 / -Real.log τ) * Real.log (((1 + Real.sqrt τ) * ‖x₀ - xBar‖) /
(β' * ε))⌉₊` for achieving `‖proximalResidual β' (x K) (x (K + 1))‖ ≤ ε`. -/
noncomputable def ppmResidualComplexity {E : Type*} [NormedAddCommGroup E] (τ β' : ℝ) (x₀ xBar : E)
    (ε : ℝ) : ℕ :=
  ⌈(2 / -Real.log τ) * Real.log (((1 + Real.sqrt τ) * ‖x₀ - xBar‖) / (β' * ε))⌉₊

theorem ppmResidualComplexity_def {E : Type*} [NormedAddCommGroup E] (τ β' : ℝ) (x₀ xBar : E)
    (ε : ℝ) :
    ppmResidualComplexity τ β' x₀ xBar ε =
      ⌈(2 / -Real.log τ) * Real.log (((1 + Real.sqrt τ) * ‖x₀ - xBar‖) / (β' * ε))⌉₊ := rfl

end PPMComplexityDefs

section PPMComplexityProofs
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma sq_mul_pow_le_sq_of_log_le {τ A ε : ℝ} {m : ℕ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hA : 0 ≤ A) (hε : 0 < ε) (hm : (2 / -Real.log τ) * Real.log (A / ε) ≤ m) :
    A ^ 2 * τ ^ m ≤ ε ^ 2 := by
  rcases eq_or_lt_of_le hA with rfl | hA_pos
  · rw [sq, zero_mul, zero_mul]; exact sq_nonneg ε
  have hlog_neg : Real.log τ < 0 := Real.log_neg hτ0 hτ1
  have hneg_pos : 0 < -Real.log τ := neg_pos.2 hlog_neg
  have hmul : 2 * Real.log (A / ε) ≤ (m : ℝ) * (-Real.log τ) := by
    have h0 := mul_le_mul_of_nonneg_right hm hneg_pos.le
    have hcalc : (2 / -Real.log τ) * Real.log (A / ε) * -Real.log τ = 2 * Real.log (A / ε) := by
      field_simp [hlog_neg.ne]
    linarith
  have hlog_pow : Real.log ((A / ε) ^ 2) = 2 * Real.log (A / ε) := by
    rw [Real.log_pow]; ring
  have hlog_inv : Real.log ((τ ^ m)⁻¹) = (m : ℝ) * (-Real.log τ) := by
    rw [Real.log_inv, Real.log_pow]; ring
  have hlog_le : Real.log ((A / ε) ^ 2) ≤ Real.log ((τ ^ m)⁻¹) := by linarith
  have hexp : (A / ε) ^ 2 ≤ (τ ^ m)⁻¹ := by
    have h := Real.exp_le_exp.2 hlog_le
    rwa [Real.exp_log (by positivity), Real.exp_log (inv_pos.2 (pow_pos hτ0 m))] at h
  have hdiv : A ^ 2 / ε ^ 2 ≤ (τ ^ m)⁻¹ := by rwa [div_pow] at hexp
  have hτm_pos : 0 < τ ^ m := pow_pos hτ0 m
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
  rw [div_le_iff₀ hε2_pos] at hdiv
  have hfinal := mul_le_mul_of_nonneg_left hdiv hτm_pos.le
  have hcancel : τ ^ m * ((τ ^ m)⁻¹ * ε ^ 2) = ε ^ 2 := by field_simp [hτm_pos.ne']
  linarith

private lemma real_le_of_sq_le_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsq : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq ha, Real.sqrt_sq hb] at h

private lemma mul_pow_sqrt_le_of_log_le {τ A ε : ℝ} {m : ℕ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hA : 0 ≤ A) (hε : 0 < ε) (hm : (2 / -Real.log τ) * Real.log (A / ε) ≤ m) :
    A * (Real.sqrt τ) ^ m ≤ ε := by
  have hpow := sq_mul_pow_le_sq_of_log_le hτ0 hτ1 hA hε hm
  have hsq : (A * (Real.sqrt τ) ^ m) ^ 2 ≤ ε ^ 2 := by
    rwa [mul_pow, ← pow_mul, mul_comm m 2, pow_mul, Real.sq_sqrt hτ0.le]
  exact real_le_of_sq_le_sq_of_nonneg (by positivity) hε.le hsq

/-- **Iterate complexity bound (integer ceiling form)**: if
`⌈(2 / -Real.log τ) * Real.log (‖x 0 - xBar‖ / ε)⌉ ≤ (K : ℤ)` for `ε > 0`, then
`‖x K - xBar‖ ≤ ε`. -/
theorem ppm_norm_sub_le_of_intCeil_le {ρ γ μ ζ β' ε : ℝ} {h : E → EReal} {xBar : E}
    {β : ℕ → ℝ} {x : ℕ → E} (hwqc : IsERealWeaklyQuasarConvex ρ γ h xBar)
    (hqg : HasERealLocalQuadraticGrowth μ ζ h xBar) (hμρ : ρ < μ) (hβ' : 0 < β')
    (hβ : ∀ k : ℕ, β' ≤ β k) (htraj : IsPPMTrajectory h β x)
    (hx0 : x 0 ∈ erealZetaSublevel ζ h xBar) (hε : 0 < ε) :
    ∀ K : ℕ, ⌈(2 / -Real.log (ppmContractionFactor μ ρ γ β')) *
      Real.log (‖x 0 - xBar‖ / ε)⌉ ≤ (K : ℤ) → ‖x K - xBar‖ ≤ ε := by
  rcases isERealWeaklyQuasarConvex_iff.1 hwqc with ⟨_, hγ, _, _, _⟩
  obtain ⟨hτ0, hτ1⟩ := ppmContractionFactor_mem_Ioo hμρ hγ.1 hβ'
  intro K hK
  have hceil : (2 / -Real.log (ppmContractionFactor μ ρ γ β')) *
      Real.log (‖x 0 - xBar‖ / ε) ≤ (K : ℝ) := by
    have hK' : ((⌈(2 / -Real.log (ppmContractionFactor μ ρ γ β')) *
        Real.log (‖x 0 - xBar‖ / ε)⌉ : ℤ) : ℝ) ≤ (K : ℝ) := Int.cast_le.2 hK
    exact (Int.le_ceil _).trans (by simpa using hK')
  have hpow := sq_mul_pow_le_sq_of_log_le hτ0 hτ1 (norm_nonneg _) hε hceil
  have hsq : ‖x K - xBar‖ ^ 2 ≤ ε ^ 2 :=
    (ppm_norm_sub_sq_le_pow hwqc hqg hμρ hβ' hβ htraj hx0 K).trans (by linarith)
  exact real_le_of_sq_le_sq_of_nonneg (norm_nonneg _) hε.le hsq

/-- **Iterate complexity bound**: for every `ε > 0` and every
`K ≥ ppmIterComplexity τ (x 0) xBar ε`, `‖x K - xBar‖ ≤ ε`. -/
theorem ppm_norm_sub_le_of_ge_ppmIterComplexity {ρ γ μ ζ β' ε : ℝ} {h : E → EReal} {xBar : E}
    {β : ℕ → ℝ} {x : ℕ → E} (hwqc : IsERealWeaklyQuasarConvex ρ γ h xBar)
    (hqg : HasERealLocalQuadraticGrowth μ ζ h xBar) (hμρ : ρ < μ) (hβ' : 0 < β')
    (hβ : ∀ k : ℕ, β' ≤ β k) (htraj : IsPPMTrajectory h β x)
    (hx0 : x 0 ∈ erealZetaSublevel ζ h xBar) (hε : 0 < ε) :
    ∀ K ≥ ppmIterComplexity (ppmContractionFactor μ ρ γ β') (x 0) xBar ε,
      ‖x K - xBar‖ ≤ ε := by
  intro K hK
  rw [ppmIterComplexity_def] at hK
  have hK' : (2 / -Real.log (ppmContractionFactor μ ρ γ β')) * Real.log (‖x 0 - xBar‖ / ε) ≤
      (K : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2 hK)
  exact ppm_norm_sub_le_of_intCeil_le hwqc hqg hμρ hβ' hβ htraj hx0 hε K
    (Int.ceil_le.2 (by simpa using hK'))

/-- **Function-value complexity bound** for all `ε > 0`: for every
`K ≥ ppmFuncComplexity τ C ε`, `(h (x K)).toReal - (h xBar).toReal ≤ ε`. -/
theorem ppm_value_sub_le_of_ge_ppmFuncComplexity {ρ γ μ ζ β' ε : ℝ} {h : E → EReal} {xBar : E}
    {β : ℕ → ℝ} {x : ℕ → E} (hwqc : IsERealWeaklyQuasarConvex ρ γ h xBar)
    (hqg : HasERealLocalQuadraticGrowth μ ζ h xBar) (hμρ : ρ < μ) (hβ' : 0 < β')
    (hβ : ∀ k : ℕ, β' ≤ β k) (htraj : IsPPMTrajectory h β x)
    (hx0 : x 0 ∈ erealZetaSublevel ζ h xBar) (hε : 0 < ε) :
    ∀ K ≥ ppmFuncComplexity (ppmContractionFactor μ ρ γ β')
        (ppmRateConst ρ γ β' (ppmContractionFactor μ ρ γ β') (x 0) xBar) ε,
      (h (x K)).toReal - (h xBar).toReal ≤ ε := by
  rcases isERealWeaklyQuasarConvex_iff.1 hwqc with ⟨hρ, hγ, _, _, _⟩
  set τ := ppmContractionFactor μ ρ γ β'
  set C := ppmRateConst ρ γ β' τ (x 0) xBar
  obtain ⟨hτ0, hτ1⟩ := ppmContractionFactor_mem_Ioo hμρ hγ.1 hβ'
  have hC_nn : 0 ≤ C := ppmRateConst_nonneg hρ hγ.1 hβ' (x 0) xBar
  intro K hK
  rw [ppmFuncComplexity_def] at hK
  have hK1 : 1 ≤ K := (le_max_left _ _).trans hK
  have hlog_le : (2 / -Real.log τ) * Real.log (C / ε) ≤ ((K - 1 : ℕ) : ℝ) := by
    have h1 : 1 + (2 / -Real.log τ) * Real.log (C / ε) ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_right _ _).trans hK))
    rw [Nat.cast_sub hK1, Nat.cast_one]; linarith
  exact (ppm_value_sub_le_rLinear hwqc hqg hμρ hβ' hβ htraj hx0 K hK1).trans
    (mul_pow_sqrt_le_of_log_le hτ0 hτ1 hC_nn hε hlog_le)

/-- **Sharp function-value complexity bound when `0 < ε ≤ C`**: setting
`K := ⌈1 + (2 / -Real.log τ) * Real.log (C / ε)⌉₊`, we have
`(K : ℤ) = ⌈1 + (2 / -Real.log τ) * Real.log (C / ε)⌉`, `1 ≤ K`, and
`(h (x K)).toReal - (h xBar).toReal ≤ ε`. -/
theorem ppm_value_sub_le_of_le_ppmRateConst {ρ γ μ ζ β' ε : ℝ} {h : E → EReal} {xBar : E}
    {β : ℕ → ℝ} {x : ℕ → E} (hwqc : IsERealWeaklyQuasarConvex ρ γ h xBar)
    (hqg : HasERealLocalQuadraticGrowth μ ζ h xBar) (hμρ : ρ < μ) (hβ' : 0 < β')
    (hβ : ∀ k : ℕ, β' ≤ β k) (htraj : IsPPMTrajectory h β x)
    (hx0 : x 0 ∈ erealZetaSublevel ζ h xBar) (hε : 0 < ε)
    (hεC : ε ≤ ppmRateConst ρ γ β' (ppmContractionFactor μ ρ γ β') (x 0) xBar) :
    let τ := ppmContractionFactor μ ρ γ β'
    let C := ppmRateConst ρ γ β' τ (x 0) xBar
    let K := ⌈1 + (2 / -Real.log τ) * Real.log (C / ε)⌉₊
    (K : ℤ) = ⌈1 + (2 / -Real.log τ) * Real.log (C / ε)⌉ ∧
      1 ≤ K ∧ (h (x K)).toReal - (h xBar).toReal ≤ ε := by
  rcases isERealWeaklyQuasarConvex_iff.1 hwqc with ⟨_, hγ, _, _, _⟩
  set τ := ppmContractionFactor μ ρ γ β'
  set C := ppmRateConst ρ γ β' τ (x 0) xBar
  set a : ℝ := 1 + (2 / -Real.log τ) * Real.log (C / ε)
  obtain ⟨hτ0, hτ1⟩ := ppmContractionFactor_mem_Ioo hμρ hγ.1 hβ'
  have hlog_neg : Real.log τ < 0 := Real.log_neg hτ0 hτ1
  have hdiv_ge : 1 ≤ C / ε := (one_le_div hε).2 hεC
  have ha_ge : 1 ≤ a := by
    have hnn : 0 ≤ (2 / -Real.log τ) * Real.log (C / ε) :=
      mul_nonneg (div_nonneg two_pos.le (neg_pos.2 hlog_neg).le) (Real.log_nonneg hdiv_ge)
    dsimp [a]; linarith
  have ha_nn : 0 ≤ a := by linarith
  have h1_le : 1 ≤ ⌈a⌉₊ := Nat.ceil_pos.2 (by linarith)
  refine ⟨Int.natCast_ceil_eq_ceil ha_nn, h1_le, ?_⟩
  have hK_eq : ppmFuncComplexity τ C ε = ⌈a⌉₊ := by
    rw [ppmFuncComplexity_def]; exact max_eq_right h1_le
  rw [← hK_eq]
  exact ppm_value_sub_le_of_ge_ppmFuncComplexity hwqc hqg hμρ hβ' hβ htraj hx0 hε
    (ppmFuncComplexity τ C ε) le_rfl

private lemma norm_sq_add_prox24_eq (z w : EuclideanSpace ℝ (Fin 1)) :
    ‖w‖ ^ 2 + ‖z - w‖ ^ 2 / (2 * 12) =
      (25 / 24 : ℝ) * ‖w - (1 / 25 : ℝ) • z‖ ^ 2 + (1 / 25 : ℝ) * ‖z‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow,
    real_inner_smul_right, real_inner_comm z w]
  ring

/-- **Zero-step boundary counterexample for the unguarded function-value complexity formula**:
for `h z = (‖z‖ ^ 2 : EReal)` on `EuclideanSpace ℝ (Fin 1)`, `xBar = 0`, `x₀ = single 0 1`,
`ρ = 0`, `γ = 1`, `μ = 2`, `ζ = 2`, `β' = 12`, `β = fun _ ↦ 12`, `ε = 1 / 2`, and
`x k = (1 / 25) ^ k • x₀`, all standing hypotheses hold and `0 < C / ε`, yet
`⌈1 + (2 / -Real.log τ) * Real.log (C / ε)⌉ = 0` and `(h (x K)).toReal - (h xBar).toReal > ε`
for every `K : ℕ` with `(K : ℤ) ≤ 0`. -/
theorem exists_ppm_func_complexity_zero_step_counterexample :
    ∃ (h : EuclideanSpace ℝ (Fin 1) → EReal) (xBar x₀ : EuclideanSpace ℝ (Fin 1))
      (ρ γ μ ζ β' ε : ℝ) (β : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin 1)),
      x₀ ≠ 0 ∧ x 0 = x₀ ∧ LowerSemicontinuous h ∧ IsERealWeaklyQuasarConvex ρ γ h xBar ∧
        HasERealLocalQuadraticGrowth μ ζ h xBar ∧ ρ < μ ∧ 0 < β' ∧ (∀ k : ℕ, β' ≤ β k) ∧
        IsPPMTrajectory h β x ∧ x 0 ∈ erealZetaSublevel ζ h xBar ∧ 0 < ε ∧
        ppmContractionFactor μ ρ γ β' = 1 / 25 ∧
        ppmRateConst ρ γ β' (ppmContractionFactor μ ρ γ β') (x 0) xBar = 1 / 10 ∧
        0 < ppmRateConst ρ γ β' (ppmContractionFactor μ ρ γ β') (x 0) xBar / ε ∧
        1 + (2 / -Real.log (ppmContractionFactor μ ρ γ β')) *
          Real.log (ppmRateConst ρ γ β' (ppmContractionFactor μ ρ γ β') (x 0) xBar / ε) = 0 ∧
        ⌈1 + (2 / -Real.log (ppmContractionFactor μ ρ γ β')) *
          Real.log (ppmRateConst ρ γ β' (ppmContractionFactor μ ρ γ β') (x 0) xBar / ε)⌉ =
          (0 : ℤ) ∧
        ∀ K : ℕ, (K : ℤ) ≤
          ⌈1 + (2 / -Real.log (ppmContractionFactor μ ρ γ β')) *
            Real.log (ppmRateConst ρ γ β' (ppmContractionFactor μ ρ γ β') (x 0) xBar / ε)⌉ →
          ¬ ((h (x K)).toReal - (h xBar).toReal ≤ ε) := by
  let h0 : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ ‖z‖ ^ 2
  let h : EuclideanSpace ℝ (Fin 1) → EReal := fun z ↦ (h0 z : EReal)
  let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ ((1 / 25 : ℝ) ^ k) • x₀
  have hx0_norm : ‖x₀‖ = 1 := by simp [x₀]
  have hx0_ne : x₀ ≠ 0 := by intro heq; rw [heq, norm_zero] at hx0_norm; norm_num at hx0_norm
  have hlsc : LowerSemicontinuous h :=
    (continuous_coe_real_ereal.comp (continuous_norm.pow 2)).lowerSemicontinuous
  have hwqc_real : IsWeaklyQuasarConvex 0 1 h0 0 := by
    refine isWeaklyQuasarConvex_iff.2 ⟨le_rfl, ⟨zero_lt_one, le_rfl⟩, ?_, fun z lam hlam ↦ ?_⟩
    · rw [mem_argminUniv_iff]; intro y; dsimp [h0]; simp
    · simp only [smul_zero, zero_add, h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, one_mul, sub_zero, show (2 : ℝ) - 1 = 1 by norm_num, div_one,
        norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hlam.2), mul_pow]
      have hsq_le : (1 - lam) ^ 2 ≤ 1 - lam := by nlinarith [hlam.1, hlam.2]
      have hmul := mul_le_mul_of_nonneg_right hsq_le (sq_nonneg ‖z‖)
      linarith
  have hwqc : IsERealWeaklyQuasarConvex 0 1 h 0 := isERealWeaklyQuasarConvex_coe_iff.2 hwqc_real
  have hqg_real : HasLocalQuadraticGrowth 2 2 h0 0 := by
    refine hasLocalQuadraticGrowth_iff.2 ⟨by norm_num, fun z _ ↦ ?_⟩
    dsimp [h0]; norm_num
  have hqg : HasERealLocalQuadraticGrowth 2 2 h 0 := hasERealLocalQuadraticGrowth_coe_iff.2 hqg_real
  have htraj : IsPPMTrajectory h (fun _ ↦ 12) x := by
    rw [isPPMTrajectory_iff]
    intro k
    rw [mem_proximalSet_iff]
    intro y
    have hsucc : x (k + 1) = (1 / 25 : ℝ) • x k := by
      dsimp [x]; rw [pow_succ', mul_smul]
    have hle : ‖x (k + 1)‖ ^ 2 + ‖x k - x (k + 1)‖ ^ 2 / (2 * 12) ≤
        ‖y‖ ^ 2 + ‖x k - y‖ ^ 2 / (2 * 12) := by
      rw [norm_sq_add_prox24_eq (x k) (x (k + 1)), norm_sq_add_prox24_eq (x k) y, hsucc,
        sub_self, norm_zero]
      have hnn : 0 ≤ (25 / 24 : ℝ) * ‖y - (1 / 25 : ℝ) • x k‖ ^ 2 := by positivity
      linarith
    change (h0 (x (k + 1)) : EReal) + ((‖x k - x (k + 1)‖ ^ 2 / (2 * 12) : ℝ) : EReal) ≤
      (h0 y : EReal) + ((‖x k - y‖ ^ 2 / (2 * 12) : ℝ) : EReal)
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact hle
  have hx0_sub : x 0 ∈ erealZetaSublevel 2 h 0 := by
    rw [mem_erealZetaSublevel_iff]
    change (h0 (x 0) : EReal) ≤ (h0 0 : EReal) + ((2 : ℝ) : EReal)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    simp [x, h0, hx0_norm]
  have hτ_eq : ppmContractionFactor 2 0 1 12 = 1 / 25 := by
    rw [ppmContractionFactor_def]; norm_num
  have hC_eq : ppmRateConst 0 1 12 (ppmContractionFactor 2 0 1 12) (x 0) 0 = 1 / 10 := by
    rw [hτ_eq, ppmRateConst_def]
    have hx_init : x 0 = x₀ := by simp [x]
    rw [hx_init, sub_zero, hx0_norm, show (1 / 25 : ℝ) = (1 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hlog_fifth_neg : Real.log (1 / 5 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hlog_eq : 1 + (2 / -Real.log (ppmContractionFactor 2 0 1 12)) *
      Real.log (ppmRateConst 0 1 12 (ppmContractionFactor 2 0 1 12) (x 0) 0 / (1 / 2)) = 0 := by
    rw [hC_eq, hτ_eq, show (1 / 10 : ℝ) / (1 / 2) = 1 / 5 by norm_num,
      show (1 / 25 : ℝ) = (1 / 5) ^ 2 by norm_num, Real.log_pow]
    have hne : Real.log (1 / 5 : ℝ) ≠ 0 := hlog_fifth_neg.ne
    field_simp; ring
  have hceil_eq : ⌈1 + (2 / -Real.log (ppmContractionFactor 2 0 1 12)) *
      Real.log (ppmRateConst 0 1 12 (ppmContractionFactor 2 0 1 12) (x 0) 0 / (1 / 2))⌉ =
      (0 : ℤ) := by
    rw [hlog_eq]; norm_num
  refine ⟨h, 0, x₀, 0, 1, 2, 2, 12, 1 / 2, fun _ ↦ 12, x, hx0_ne, ?_, hlsc, hwqc, hqg,
    by norm_num, by norm_num, fun _ ↦ le_rfl, htraj, hx0_sub, by norm_num, hτ_eq, hC_eq,
    by rw [hC_eq]; norm_num, hlog_eq, hceil_eq, fun K hK hle ↦ ?_⟩
  · simp [x]
  · rw [hceil_eq] at hK
    have hK0 : K = 0 := by omega
    subst hK0
    have hval0 : (h (x 0)).toReal - (h 0).toReal = 1 := by
      simp [h, h0, x, hx0_norm]
    linarith

end PPMComplexityProofs

/-! ### Proximal-PL Inequality and Proximal Residual Complexity -/

section ProximalResidualAnalysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Proximal-PL inequality**: under `(ρ, γ)`-weak quasar-convexity and global `μ`-quadratic
growth at `xBar` with `ρ < μ`, any `xStar ∈ proximalSet β h x` (`0 < β`) satisfies
`(h xStar).toReal - (h xBar).toReal ≤ (2 * μ / (γ ^ 2 * (μ - ρ) ^ 2)) * ‖r‖ ^ 2` where
`r = proximalResidual β x xStar`. -/
theorem proximal_pl_inequality {ρ γ μ β : ℝ} {h : E → EReal} {xBar x xStar : E}
    (hwqc : IsERealWeaklyQuasarConvex ρ γ h xBar)
    (hqg : HasERealGlobalQuadraticGrowth μ h xBar) (hμρ : ρ < μ) (hβ : 0 < β)
    (hxStar : xStar ∈ proximalSet β h x) :
    (h xStar).toReal - (h xBar).toReal ≤
      (2 * μ / (γ ^ 2 * (μ - ρ) ^ 2)) * ‖proximalResidual β x xStar‖ ^ 2 := by
  rcases isERealWeaklyQuasarConvex_iff.1 hwqc with ⟨hρ, hγ, hp, _, _⟩
  have hγ_pos : 0 < γ := hγ.1
  have hμ_pos : 0 < μ := lt_of_le_of_lt hρ hμρ
  have hxStar_dom : xStar ∈ effectiveDom h := mem_effectiveDom_of_mem_proximalSet hp hxStar
  have hglob := (hasERealGlobalQuadraticGrowth_iff_effectiveDom hp).1 hqg
  have hqg_lb : (μ / 2) * ‖xStar - xBar‖ ^ 2 ≤ (h xStar).toReal - (h xBar).toReal :=
    hglob.2 xStar hxStar_dom
  by_cases hxeq : xStar = xBar
  · subst hxeq; rw [sub_self]; positivity
  · have hnorm_pos : 0 < ‖xStar - xBar‖ := norm_pos_iff.2 (sub_ne_zero.2 hxeq)
    have hchar := sub_le_inner_add_sq_of_mem_proximalSet hwqc hβ hxStar
    have hr_def : xStar - x = -(β • proximalResidual β x xStar) := by
      rw [proximalResidual_def, smul_smul, mul_inv_cancel₀ hβ.ne', one_smul, neg_sub]
    have hinner_eq : (1 / (γ * β)) * ⟪xStar - x, xBar - xStar⟫_ℝ =
        -(1 / γ) * ⟪proximalResidual β x xStar, xBar - xStar⟫_ℝ := by
      rw [hr_def, inner_neg_left, real_inner_smul_left]
      field_simp [hγ_pos.ne', hβ.ne']
    have hinner_le : (1 / (γ * β)) * ⟪xStar - x, xBar - xStar⟫_ℝ ≤
        (1 / γ) * ‖proximalResidual β x xStar‖ * ‖xStar - xBar‖ := by
      rw [hinner_eq]
      have hcs : -⟪proximalResidual β x xStar, xBar - xStar⟫_ℝ ≤
          ‖proximalResidual β x xStar‖ * ‖xStar - xBar‖ := by
        simpa [norm_sub_rev] using
          real_inner_le_norm (-proximalResidual β x xStar) (xBar - xStar)
      have h1 : -(1 / γ) * ⟪proximalResidual β x xStar, xBar - xStar⟫_ℝ =
          (1 / γ) * (-⟪proximalResidual β x xStar, xBar - xStar⟫_ℝ) := by ring
      rw [h1]
      exact (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq (by ring)
    have hstep1 : (h xStar).toReal - (h xBar).toReal ≤
        (1 / γ) * ‖proximalResidual β x xStar‖ * ‖xStar - xBar‖ +
          (ρ / 2) * ‖xStar - xBar‖ ^ 2 := by
      linarith [hchar, hinner_le]
    have hquad : ((μ - ρ) / 2) * ‖xStar - xBar‖ ^ 2 ≤
        (1 / γ) * ‖proximalResidual β x xStar‖ * ‖xStar - xBar‖ := by linarith
    have hcancel : ((μ - ρ) / 2) * ‖xStar - xBar‖ ≤ (1 / γ) * ‖proximalResidual β x xStar‖ := by
      refine le_of_mul_le_mul_right ?_ hnorm_pos
      linarith [show ((μ - ρ) / 2) * ‖xStar - xBar‖ * ‖xStar - xBar‖ =
          ((μ - ρ) / 2) * ‖xStar - xBar‖ ^ 2 by ring,
        show (1 / γ) * ‖proximalResidual β x xStar‖ * ‖xStar - xBar‖ =
          (1 / γ) * ‖proximalResidual β x xStar‖ * ‖xStar - xBar‖ by rfl]
    have hdist : ‖xStar - xBar‖ ≤ (2 / (γ * (μ - ρ))) * ‖proximalResidual β x xStar‖ := by
      have h2mr : 0 < (μ - ρ) / 2 := div_pos (sub_pos.2 hμρ) two_pos
      calc ‖xStar - xBar‖
          ≤ ((1 / γ) * ‖proximalResidual β x xStar‖) / ((μ - ρ) / 2) :=
            (le_div_iff₀' h2mr).2 hcancel
        _ = (2 / (γ * (μ - ρ))) * ‖proximalResidual β x xStar‖ := by
            field_simp [hγ_pos.ne', (sub_pos.2 hμρ).ne']
    have hdist_sq : ‖xStar - xBar‖ ^ 2 ≤
        ((2 / (γ * (μ - ρ))) * ‖proximalResidual β x xStar‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hdist 2
    calc (h xStar).toReal - (h xBar).toReal
        ≤ (1 / γ) * ‖proximalResidual β x xStar‖ * ‖xStar - xBar‖ +
            (ρ / 2) * ‖xStar - xBar‖ ^ 2 := hstep1
      _ ≤ (1 / γ) * ‖proximalResidual β x xStar‖ *
            ((2 / (γ * (μ - ρ))) * ‖proximalResidual β x xStar‖) +
            (ρ / 2) * ((2 / (γ * (μ - ρ))) * ‖proximalResidual β x xStar‖) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hdist (by positivity))
            (mul_le_mul_of_nonneg_left hdist_sq (by positivity))
      _ = (2 * μ / (γ ^ 2 * (μ - ρ) ^ 2)) * ‖proximalResidual β x xStar‖ ^ 2 := by
          field_simp [hγ_pos.ne', (sub_pos.2 hμρ).ne']; ring

/-- **Linear convergence rate of the proximal residual** along a constant-step-size PPM trajectory
`IsPPMTrajectory h (fun _ ↦ β') x`. -/
theorem ppm_proximalResidual_norm_le {ρ γ μ ζ β' : ℝ} {h : E → EReal} {xBar : E} {x : ℕ → E}
    (hwqc : IsERealWeaklyQuasarConvex ρ γ h xBar)
    (hqg : HasERealLocalQuadraticGrowth μ ζ h xBar) (hμρ : ρ < μ) (hβ' : 0 < β')
    (htraj : IsPPMTrajectory h (fun _ ↦ β') x) (hx0 : x 0 ∈ erealZetaSublevel ζ h xBar) :
    ∀ k : ℕ, ‖proximalResidual β' (x k) (x (k + 1))‖ ≤
      ((1 + Real.sqrt (ppmContractionFactor μ ρ γ β')) / β') *
        (Real.sqrt (ppmContractionFactor μ ρ γ β')) ^ k * ‖x 0 - xBar‖ := by
  intro k
  have hk0 := ppm_norm_sub_le_pow_sqrt hwqc hqg hμρ hβ' (fun _ ↦ le_rfl) htraj hx0 k
  have hk1 := ppm_norm_sub_le_pow_sqrt hwqc hqg hμρ hβ' (fun _ ↦ le_rfl) htraj hx0 (k + 1)
  have htri : ‖x k - x (k + 1)‖ ≤
      (1 + Real.sqrt (ppmContractionFactor μ ρ γ β')) *
        (Real.sqrt (ppmContractionFactor μ ρ γ β')) ^ k * ‖x 0 - xBar‖ := by
    calc ‖x k - x (k + 1)‖
        ≤ ‖x k - xBar‖ + ‖x (k + 1) - xBar‖ := by
          simpa [norm_sub_rev] using norm_sub_le_norm_sub_add_norm_sub (x k) xBar (x (k + 1))
      _ ≤ (Real.sqrt (ppmContractionFactor μ ρ γ β')) ^ k * ‖x 0 - xBar‖ +
            (Real.sqrt (ppmContractionFactor μ ρ γ β')) ^ (k + 1) * ‖x 0 - xBar‖ :=
          add_le_add hk0 hk1
      _ = (1 + Real.sqrt (ppmContractionFactor μ ρ γ β')) *
            (Real.sqrt (ppmContractionFactor μ ρ γ β')) ^ k * ‖x 0 - xBar‖ := by
          rw [pow_succ]; ring
  rw [norm_proximalResidual_of_pos hβ']
  calc ‖x k - x (k + 1)‖ / β'
      ≤ ((1 + Real.sqrt (ppmContractionFactor μ ρ γ β')) *
            (Real.sqrt (ppmContractionFactor μ ρ γ β')) ^ k * ‖x 0 - xBar‖) / β' :=
        div_le_div_of_nonneg_right htri hβ'.le
    _ = ((1 + Real.sqrt (ppmContractionFactor μ ρ γ β')) / β') *
          (Real.sqrt (ppmContractionFactor μ ρ γ β')) ^ k * ‖x 0 - xBar‖ := by ring

/-- **Residual-based iteration complexity (integer ceiling form)**: if `0 < ε` and
`⌈(2 / -Real.log τ) * Real.log (((1 + Real.sqrt τ) * ‖x 0 - xBar‖) / (β' * ε))⌉ ≤ (K : ℤ)`,
then `‖proximalResidual β' (x K) (x (K + 1))‖ ≤ ε`. -/
theorem ppm_proximalResidual_norm_le_of_intCeil_le {ρ γ μ ζ β' ε : ℝ} {h : E → EReal}
    {xBar : E} {x : ℕ → E} (hwqc : IsERealWeaklyQuasarConvex ρ γ h xBar)
    (hqg : HasERealLocalQuadraticGrowth μ ζ h xBar) (hμρ : ρ < μ) (hβ' : 0 < β')
    (htraj : IsPPMTrajectory h (fun _ ↦ β') x) (hx0 : x 0 ∈ erealZetaSublevel ζ h xBar)
    (hε : 0 < ε) :
    ∀ K : ℕ, ⌈(2 / -Real.log (ppmContractionFactor μ ρ γ β')) *
      Real.log (((1 + Real.sqrt (ppmContractionFactor μ ρ γ β')) * ‖x 0 - xBar‖) /
        (β' * ε))⌉ ≤ (K : ℤ) →
      ‖proximalResidual β' (x K) (x (K + 1))‖ ≤ ε := by
  rcases isERealWeaklyQuasarConvex_iff.1 hwqc with ⟨_, hγ, _, _, _⟩
  set τ := ppmContractionFactor μ ρ γ β'
  set A : ℝ := (1 + Real.sqrt τ) * ‖x 0 - xBar‖ / β'
  obtain ⟨hτ0, hτ1⟩ := ppmContractionFactor_mem_Ioo hμρ hγ.1 hβ'
  have hA_nn : 0 ≤ A := by positivity
  have hA_div : A / ε = ((1 + Real.sqrt τ) * ‖x 0 - xBar‖) / (β' * ε) := by
    dsimp [A]; rw [div_div]
  intro K hK
  have hceil : (2 / -Real.log τ) * Real.log (A / ε) ≤ (K : ℝ) := by
    rw [hA_div]
    have hK' : ((⌈(2 / -Real.log τ) *
        Real.log (((1 + Real.sqrt τ) * ‖x 0 - xBar‖) / (β' * ε))⌉ : ℤ) : ℝ) ≤ (K : ℝ) :=
      Int.cast_le.2 hK
    exact (Int.le_ceil _).trans (by simpa using hK')
  have hpow := mul_pow_sqrt_le_of_log_le hτ0 hτ1 hA_nn hε hceil
  have hr := ppm_proximalResidual_norm_le hwqc hqg hμρ hβ' htraj hx0 K
  exact hr.trans (by
    calc ((1 + Real.sqrt τ) / β') * (Real.sqrt τ) ^ K * ‖x 0 - xBar‖
        = A * (Real.sqrt τ) ^ K := by dsimp [A]; ring
      _ ≤ ε := hpow)

/-- **Residual-based iteration complexity**: for every `ε > 0` and every
`K ≥ ppmResidualComplexity τ β' (x 0) xBar ε`, `‖proximalResidual β' (x K) (x (K + 1))‖ ≤ ε`. -/
theorem ppm_proximalResidual_norm_le_of_ge_ppmResidualComplexity {ρ γ μ ζ β' ε : ℝ}
    {h : E → EReal} {xBar : E} {x : ℕ → E} (hwqc : IsERealWeaklyQuasarConvex ρ γ h xBar)
    (hqg : HasERealLocalQuadraticGrowth μ ζ h xBar) (hμρ : ρ < μ) (hβ' : 0 < β')
    (htraj : IsPPMTrajectory h (fun _ ↦ β') x) (hx0 : x 0 ∈ erealZetaSublevel ζ h xBar)
    (hε : 0 < ε) :
    ∀ K ≥ ppmResidualComplexity (ppmContractionFactor μ ρ γ β') β' (x 0) xBar ε,
      ‖proximalResidual β' (x K) (x (K + 1))‖ ≤ ε := by
  intro K hK
  rw [ppmResidualComplexity_def] at hK
  have hK' : (2 / -Real.log (ppmContractionFactor μ ρ γ β')) *
      Real.log (((1 + Real.sqrt (ppmContractionFactor μ ρ γ β')) * ‖x 0 - xBar‖) /
        (β' * ε)) ≤ (K : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2 hK)
  have hint : ⌈(2 / -Real.log (ppmContractionFactor μ ρ γ β')) *
      Real.log (((1 + Real.sqrt (ppmContractionFactor μ ρ γ β')) * ‖x 0 - xBar‖) /
        (β' * ε))⌉ ≤ (K : ℤ) := Int.ceil_le.2 (by simpa using hK')
  exact ppm_proximalResidual_norm_le_of_intCeil_le hwqc hqg hμρ hβ' htraj hx0 hε K hint

/-- **Sub-optimality bound from the proximal residual stopping rule**: under global `μ`-quadratic
growth, `‖proximalResidual β' (x K) (x (K + 1))‖ ≤ ε` implies
`(h (x (K + 1))).toReal - (h xBar).toReal ≤ (2 * μ / (γ ^ 2 * (μ - ρ) ^ 2)) * ε ^ 2`. -/
theorem ppm_next_value_sub_le_of_proximalResidual_norm_le {ρ γ μ β' : ℝ} {h : E → EReal}
    {xBar : E} {x : ℕ → E} (hwqc : IsERealWeaklyQuasarConvex ρ γ h xBar)
    (hqg : HasERealGlobalQuadraticGrowth μ h xBar) (hμρ : ρ < μ) (hβ' : 0 < β')
    (htraj : IsPPMTrajectory h (fun _ ↦ β') x) {K : ℕ} {ε : ℝ}
    (hres : ‖proximalResidual β' (x K) (x (K + 1))‖ ≤ ε) :
    (h (x (K + 1))).toReal - (h xBar).toReal ≤ (2 * μ / (γ ^ 2 * (μ - ρ) ^ 2)) * ε ^ 2 := by
  rcases isERealWeaklyQuasarConvex_iff.1 hwqc with ⟨hρ, _, _, _, _⟩
  have hμ_pos : 0 < μ := lt_of_le_of_lt hρ hμρ
  have hpl := proximal_pl_inequality hwqc hqg hμρ hβ' (isPPMTrajectory_iff.1 htraj K)
  have hsq : ‖proximalResidual β' (x K) (x (K + 1))‖ ^ 2 ≤ ε ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hres 2
  have hcoef : 0 ≤ 2 * μ / (γ ^ 2 * (μ - ρ) ^ 2) := by positivity
  exact hpl.trans (mul_le_mul_of_nonneg_left hsq hcoef)

end ProximalResidualAnalysis

/-! ### Quadratic Perturbation Preservation -/

section QuadraticPerturbation
variable {E : Type*} [NormedAddCommGroup E]

/-- Quadratic perturbation `x ↦ φ x + ((L * ‖x - xBar‖ ^ 2 : ℝ) : EReal)` of an extended-real
functional `φ : E → EReal` anchored at `xBar`. -/
noncomputable def erealQuadraticPerturbation (L : ℝ) (φ : E → EReal) (xBar x : E) : EReal :=
  φ x + ((L * ‖x - xBar‖ ^ 2 : ℝ) : EReal)

theorem erealQuadraticPerturbation_def (L : ℝ) (φ : E → EReal) (xBar x : E) :
    erealQuadraticPerturbation L φ xBar x = φ x + ((L * ‖x - xBar‖ ^ 2 : ℝ) : EReal) := rfl

@[simp] theorem erealQuadraticPerturbation_apply (L : ℝ) (φ : E → EReal) (xBar x : E) :
    erealQuadraticPerturbation L φ xBar x = φ x + ((L * ‖x - xBar‖ ^ 2 : ℝ) : EReal) := rfl

/-- Updated weak quasar-convexity modulus `max 0 (ρ - 2 * L * (2 / γ - 1))` under quadratic
perturbation `L ≥ 0`. -/
noncomputable def quadraticPerturbationModulus (ρ γ L : ℝ) : ℝ :=
  max 0 (ρ - 2 * L * (2 / γ - 1))

theorem quadraticPerturbationModulus_def (ρ γ L : ℝ) :
    quadraticPerturbationModulus ρ γ L = max 0 (ρ - 2 * L * (2 / γ - 1)) := rfl

/-- Nonnegativity of `quadraticPerturbationModulus ρ γ L`. -/
theorem quadraticPerturbationModulus_nonneg (ρ γ L : ℝ) :
    0 ≤ quadraticPerturbationModulus ρ γ L := le_max_left _ _

/-- **Preservation of `μ`-local quadratic growth under quadratic perturbation**: if `φ` is proper
and satisfies `HasERealLocalQuadraticGrowth μ ζ φ xBar`, then for any `L ≥ 0`,
`erealQuadraticPerturbation L φ xBar` satisfies
`HasERealLocalQuadraticGrowth (μ + 2 * L) ζ _ xBar`. -/
theorem HasERealLocalQuadraticGrowth.erealQuadraticPerturbation {μ ζ L : ℝ} {φ : E → EReal}
    {xBar : E} (hqg : HasERealLocalQuadraticGrowth μ ζ φ xBar) (hp : TauCeti.IsProper φ)
    (hL : 0 ≤ L) :
    HasERealLocalQuadraticGrowth (μ + 2 * L) ζ
      (NonsmoothOptimization.erealQuadraticPerturbation L φ xBar) xBar := by
  rcases hasERealLocalQuadraticGrowth_iff.1 hqg with ⟨hζ, hxBar_bot, hxBar_top, hqg_for⟩
  have hbar_eq : NonsmoothOptimization.erealQuadraticPerturbation L φ xBar xBar = φ xBar := by
    simp [erealQuadraticPerturbation_apply]
  refine hasERealLocalQuadraticGrowth_iff.2 ⟨hζ, ?_, ?_, fun x hx ↦ ?_⟩
  · rwa [hbar_eq]
  · rwa [hbar_eq]
  · rw [mem_erealZetaSublevel_iff, hbar_eq, erealQuadraticPerturbation_apply] at hx
    have hpen_nn : (0 : EReal) ≤ ((L * ‖x - xBar‖ ^ 2 : ℝ) : EReal) :=
      EReal.coe_nonneg.2 (mul_nonneg hL (sq_nonneg _))
    have hx_φ : x ∈ erealZetaSublevel ζ φ xBar :=
      mem_erealZetaSublevel_iff.2 ((le_add_of_nonneg_right hpen_nn).trans hx)
    have hx_φ_top : φ x ≠ ⊤ := by
      have hx' : x ∈ erealZetaSublevelOn ζ φ Set.univ xBar := by
        simpa only [erealZetaSublevel_def] using hx_φ
      exact apply_ne_top_of_mem_erealZetaSublevelOn hxBar_top hx'
    have htoReal : (NonsmoothOptimization.erealQuadraticPerturbation L φ xBar x).toReal =
        (φ x).toReal + L * ‖x - xBar‖ ^ 2 := by
      rw [erealQuadraticPerturbation_apply,
        EReal.toReal_add hx_φ_top (hp.ne_bot x) (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
        EReal.toReal_coe]
    have hbar_toReal :
        (NonsmoothOptimization.erealQuadraticPerturbation L φ xBar xBar).toReal =
          (φ xBar).toReal := by
      rw [hbar_eq]
    have hqg_x := hqg_for x hx_φ
    rw [htoReal, hbar_toReal]
    linarith

/-- Real-valued preservation of local quadratic growth under quadratic perturbation. -/
theorem HasLocalQuadraticGrowth.quadraticPerturbation {μ ζ L : ℝ} {φ : E → ℝ} {xBar : E}
    (hqg : HasLocalQuadraticGrowth μ ζ φ xBar) (hL : 0 ≤ L) :
    HasLocalQuadraticGrowth (μ + 2 * L) ζ (fun x ↦ φ x + L * ‖x - xBar‖ ^ 2) xBar := by
  have he := (hasERealLocalQuadraticGrowth_coe_iff.2 hqg).erealQuadraticPerturbation
    (TauCeti.isProper_coe φ) hL
  have hfun : erealQuadraticPerturbation L (fun x ↦ (φ x : EReal)) xBar =
      fun x ↦ ((φ x + L * ‖x - xBar‖ ^ 2 : ℝ) : EReal) :=
    funext fun x ↦ by rw [erealQuadraticPerturbation_apply, ← EReal.coe_add]
  rwa [hfun, hasERealLocalQuadraticGrowth_coe_iff] at he

section PerturbationWQC
variable [NormedSpace ℝ E]

/-- **Preservation of extended-real weak quasar-convexity under quadratic perturbation**:
if `φ` is `(ρ, γ)`-weakly quasar-convex at `xBar` and `L ≥ 0`, then
`erealQuadraticPerturbation L φ xBar` is `(quadraticPerturbationModulus ρ γ L, γ)`-weakly
quasar-convex at `xBar`. -/
theorem IsERealWeaklyQuasarConvex.erealQuadraticPerturbation {ρ γ L : ℝ} {φ : E → EReal}
    {xBar : E} (hwqc : IsERealWeaklyQuasarConvex ρ γ φ xBar) (hL : 0 ≤ L) :
    IsERealWeaklyQuasarConvex (quadraticPerturbationModulus ρ γ L) γ
      (NonsmoothOptimization.erealQuadraticPerturbation L φ xBar) xBar := by
  rcases isERealWeaklyQuasarConvex_iff.1 hwqc with ⟨_, hγ, hp, hxBar, hfor⟩
  set ψ := NonsmoothOptimization.erealQuadraticPerturbation L φ xBar
  have hψ_apply : ∀ y : E, ψ y = φ y + ((L * ‖y - xBar‖ ^ 2 : ℝ) : EReal) := fun y ↦ rfl
  have hγ_pos : 0 < γ := hγ.1
  have h2γ_pos : 0 < 2 - γ := by linarith [hγ.2]
  have hxBar_top : φ xBar ≠ ⊤ := apply_ne_top_of_mem_argminUniv hp hxBar
  have hbar_eq : ψ xBar = φ xBar := by simp [hψ_apply]
  have hpψ : TauCeti.IsProper ψ := by
    refine TauCeti.isProper_iff.2 ⟨fun x ↦ ?_, ⟨xBar, ?_⟩⟩
    · rw [hψ_apply]
      exact EReal.add_ne_bot_iff.2 ⟨hp.ne_bot x, EReal.coe_ne_bot _⟩
    · rwa [hbar_eq]
  have hxBarψ : xBar ∈ argminUniv ψ := by
    rw [mem_argminUniv_iff]
    intro y
    rw [hbar_eq, hψ_apply]
    have hpen : (0 : EReal) ≤ ((L * ‖y - xBar‖ ^ 2 : ℝ) : EReal) :=
      EReal.coe_nonneg.2 (mul_nonneg hL (sq_nonneg _))
    simpa using add_le_add ((mem_argminUniv_iff.1 hxBar) y) hpen
  refine isERealWeaklyQuasarConvex_iff.2
    ⟨quadraticPerturbationModulus_nonneg ρ γ L, hγ, hpψ, hxBarψ, fun x hx lam hlam ↦ ?_⟩
  have hx_φ : x ∈ effectiveDom φ := by
    rw [mem_effectiveDom_iff] at hx ⊢
    intro htop
    apply hx
    rw [hψ_apply, htop, EReal.top_add_coe]
  obtain ⟨hxLam_dom, hxLam_le⟩ := hfor x hx_φ lam hlam
  set xLam : E := lam • xBar + (1 - lam) • x
  have hxLam_top : φ xLam ≠ ⊤ := mem_effectiveDom_iff.1 hxLam_dom
  have hx_top : φ x ≠ ⊤ := mem_effectiveDom_iff.1 hx_φ
  have hxLam_ψ_dom : xLam ∈ effectiveDom ψ := by
    rw [mem_effectiveDom_iff, hψ_apply]
    exact EReal.add_ne_top hxLam_top (EReal.coe_ne_top _)
  refine ⟨hxLam_ψ_dom, ?_⟩
  have hnorm_xLam : ‖xLam - xBar‖ ^ 2 = (1 - lam) ^ 2 * ‖x - xBar‖ ^ 2 := by
    have hdiff : xLam - xBar = (1 - lam) • (x - xBar) := by dsimp [xLam]; module
    rw [hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hlam.2), mul_pow]
  have hψLam_eq : (ψ xLam).toReal = (φ xLam).toReal + L * (1 - lam) ^ 2 * ‖x - xBar‖ ^ 2 := by
    rw [hψ_apply,
      EReal.toReal_add hxLam_top (hp.ne_bot xLam) (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
      EReal.toReal_coe, hnorm_xLam]
    ring
  have hψ_eq : (ψ x).toReal = (φ x).toReal + L * ‖x - xBar‖ ^ 2 := by
    rw [hψ_apply,
      EReal.toReal_add hx_top (hp.ne_bot x) (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
      EReal.toReal_coe]
  have hψBar_eq : (ψ xBar).toReal = (φ xBar).toReal := by rw [hbar_eq]
  have hcomb : (ψ xLam).toReal ≤ γ * lam * (ψ xBar).toReal + (1 - γ * lam) * (ψ x).toReal +
      ((γ * ρ / 2) * lam * (1 - lam / (2 - γ)) +
        L * ((1 - lam) ^ 2 - (1 - γ * lam))) * ‖x - xBar‖ ^ 2 := by
    rw [hψLam_eq, hψBar_eq, hψ_eq]
    nlinarith [hxLam_le]
  have hB_eq : (γ * ρ / 2) * lam * (1 - lam / (2 - γ)) +
        L * ((1 - lam) ^ 2 - (1 - γ * lam)) =
      (γ * (ρ - 2 * L * (2 / γ - 1)) / 2) * lam * (1 - lam / (2 - γ)) := by
    have hγ_ne : γ ≠ 0 := hγ_pos.ne'
    have h2γ_ne : 2 - γ ≠ 0 := h2γ_pos.ne'
    field_simp; ring
  have hfac_nn : 0 ≤ lam * (1 - lam / (2 - γ)) * ‖x - xBar‖ ^ 2 := by
    have h1 : 0 ≤ 1 - lam / (2 - γ) := by
      have hdiv_le : lam / (2 - γ) ≤ 1 := (div_le_one h2γ_pos).2 (by linarith [hγ.2, hlam.2])
      linarith
    have hlam0 : 0 ≤ lam := hlam.1
    positivity
  have hmod_le : ρ - 2 * L * (2 / γ - 1) ≤ quadraticPerturbationModulus ρ γ L := le_max_right _ _
  have hB_le : ((γ * ρ / 2) * lam * (1 - lam / (2 - γ)) +
        L * ((1 - lam) ^ 2 - (1 - γ * lam))) * ‖x - xBar‖ ^ 2 ≤
      (γ * quadraticPerturbationModulus ρ γ L / 2) * lam *
        (1 - lam / (2 - γ)) * ‖x - xBar‖ ^ 2 := by
    rw [hB_eq]
    have h1 : (γ * (ρ - 2 * L * (2 / γ - 1)) / 2) * lam * (1 - lam / (2 - γ)) * ‖x - xBar‖ ^ 2 =
        (γ / 2) * (ρ - 2 * L * (2 / γ - 1)) * (lam * (1 - lam / (2 - γ)) * ‖x - xBar‖ ^ 2) := by
      ring
    have h2 : (γ * quadraticPerturbationModulus ρ γ L / 2) * lam * (1 - lam / (2 - γ)) *
          ‖x - xBar‖ ^ 2 =
        (γ / 2) * quadraticPerturbationModulus ρ γ L *
          (lam * (1 - lam / (2 - γ)) * ‖x - xBar‖ ^ 2) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmod_le (by positivity)) hfac_nn
  linarith

/-- **Simultaneous preservation of extended-real weak quasar-convexity and local quadratic growth**
under quadratic perturbation `x ↦ φ x + ((L * ‖x - xBar‖ ^ 2 : ℝ) : EReal)` for `L ≥ 0`. -/
theorem quadratic_perturbation_preserves_wqc_and_lqg {ρ γ μ ζ L : ℝ} {φ : E → EReal} {xBar : E}
    (hwqc : IsERealWeaklyQuasarConvex ρ γ φ xBar) (hqg : HasERealLocalQuadraticGrowth μ ζ φ xBar)
    (hL : 0 ≤ L) :
    IsERealWeaklyQuasarConvex (quadraticPerturbationModulus ρ γ L) γ
        (erealQuadraticPerturbation L φ xBar) xBar ∧
      HasERealLocalQuadraticGrowth (μ + 2 * L) ζ (erealQuadraticPerturbation L φ xBar) xBar := by
  rcases isERealWeaklyQuasarConvex_iff.1 hwqc with ⟨_, _, hp, _, _⟩
  exact ⟨hwqc.erealQuadraticPerturbation hL, hqg.erealQuadraticPerturbation hp hL⟩

/-- Real-valued preservation of weak quasar-convexity under quadratic perturbation. -/
theorem IsWeaklyQuasarConvex.quadraticPerturbation {ρ γ L : ℝ} {φ : E → ℝ} {xBar : E}
    (hwqc : IsWeaklyQuasarConvex ρ γ φ xBar) (hL : 0 ≤ L) :
    IsWeaklyQuasarConvex (quadraticPerturbationModulus ρ γ L) γ
      (fun x ↦ φ x + L * ‖x - xBar‖ ^ 2) xBar := by
  have he := (isERealWeaklyQuasarConvex_coe_iff.2 hwqc).erealQuadraticPerturbation hL
  have hfun : erealQuadraticPerturbation L (fun x ↦ (φ x : EReal)) xBar =
      fun x ↦ ((φ x + L * ‖x - xBar‖ ^ 2 : ℝ) : EReal) :=
    funext fun x ↦ by rw [erealQuadraticPerturbation_apply, ← EReal.coe_add]
  rwa [hfun, isERealWeaklyQuasarConvex_coe_iff] at he

/-- Real-valued simultaneous preservation of weak quasar-convexity and local quadratic growth
under quadratic perturbation `x ↦ φ x + L * ‖x - xBar‖ ^ 2` for `L ≥ 0`. -/
theorem quadratic_perturbation_preserves_wqc_and_lqg_real {ρ γ μ ζ L : ℝ} {φ : E → ℝ}
    {xBar : E} (hwqc : IsWeaklyQuasarConvex ρ γ φ xBar) (hqg : HasLocalQuadraticGrowth μ ζ φ xBar)
    (hL : 0 ≤ L) :
    IsWeaklyQuasarConvex (quadraticPerturbationModulus ρ γ L) γ
        (fun x ↦ φ x + L * ‖x - xBar‖ ^ 2) xBar ∧
      HasLocalQuadraticGrowth (μ + 2 * L) ζ (fun x ↦ φ x + L * ‖x - xBar‖ ^ 2) xBar :=
  ⟨hwqc.quadraticPerturbation hL, hqg.quadraticPerturbation hL⟩

end PerturbationWQC
end QuadraticPerturbation

/-! ### End-to-End Application to `ppmApplicationExample` -/

section PPMApplication

/-- **End-to-end PPM convergence for `ppmApplicationExample`**: for every initial point
`x₀ : EuclideanSpace ℝ (Fin 2)` with `ppmApplicationExample x₀ < 1`, every `β' > 0`, and every
step-size sequence `β : ℕ → ℝ` with `β' ≤ β k` for all `k`:
1. there exists a PPM trajectory starting at `x₀`; and
2. every PPM trajectory starting at `x₀` remains below `1`, satisfies the squared-norm contraction
   `‖x (k + 1)‖ ^ 2 ≤ (1 / (1 + β' / 2)) * ‖x k‖ ^ 2`, converges `Q`-linearly to `0`, and drives
   `ppmApplicationExample (x k)` `R`-linearly to `0`. -/
theorem ppm_convergence_ppmApplicationExample {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : ppmApplicationExample x₀ < 1) {β' : ℝ} (hβ' : 0 < β') {β : ℕ → ℝ}
    (hβ : ∀ k : ℕ, β' ≤ β k) :
    (∃ x : ℕ → EuclideanSpace ℝ (Fin 2),
      x 0 = x₀ ∧ IsPPMTrajectory (fun z ↦ (ppmApplicationExample z : EReal)) β x) ∧
    ∀ x : ℕ → EuclideanSpace ℝ (Fin 2), x 0 = x₀ →
      IsPPMTrajectory (fun z ↦ (ppmApplicationExample z : EReal)) β x →
        (∀ k : ℕ, ppmApplicationExample (x k) < 1) ∧
        (∀ k : ℕ, ‖x (k + 1)‖ ^ 2 ≤ (1 / (1 + β' / 2)) * ‖x k‖ ^ 2) ∧
        ConvergesQLinearlyTo x 0 ∧
        Tendsto (fun k ↦ ppmApplicationExample (x k)) atTop (𝓝 0) ∧
        ConvergesRLinearlyTo (fun k ↦ ppmApplicationExample (x k)) 0 := by
  let h : EuclideanSpace ℝ (Fin 2) → EReal := fun z ↦ (ppmApplicationExample z : EReal)
  have hmin_real : (0 : EuclideanSpace ℝ (Fin 2)) ∈ argminUniv ppmApplicationExample := by
    rw [argminUniv_ppmApplicationExample]; rfl
  have hmin : (0 : EuclideanSpace ℝ (Fin 2)) ∈ argminUniv h := by
    simpa [h, argminUniv_coe] using hmin_real
  have hβpos : ∀ k : ℕ, 0 < β k := fun k ↦ lt_of_lt_of_le hβ' (hβ k)
  refine ⟨exists_isPPMTrajectory isProper_coe_ppmApplicationExample
      lowerSemicontinuous_coe_ppmApplicationExample hmin hβpos x₀, fun x hx0_eq htraj ↦ ?_⟩
  have hx₀_nn : 0 ≤ ppmApplicationExample x₀ := by
    simpa [ppmApplicationExample_zero] using (mem_argminUniv_iff.1 hmin_real) x₀
  set ζ : ℝ := (1 + ppmApplicationExample x₀) / 2
  have hζ_mem : ζ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [ζ]; linarith, by dsimp [ζ]; linarith⟩
  have hwqc : IsERealWeaklyQuasarConvex (1 / 2) 1 h 0 :=
    isERealWeaklyQuasarConvex_coe_iff.2 isWeaklyQuasarConvex_ppmApplicationExample
  have hqg : HasERealLocalQuadraticGrowth 1 ζ h 0 :=
    hasERealLocalQuadraticGrowth_coe_iff.2 (hasLocalQuadraticGrowth_ppmApplicationExample ζ hζ_mem)
  have hx0_sub : x 0 ∈ erealZetaSublevel ζ h 0 := by
    rw [hx0_eq, erealZetaSublevel_coe, mem_zetaSublevel_iff, ppmApplicationExample_zero, zero_add]
    dsimp [ζ]; linarith
  have hconv := ppm_linear_convergence hwqc hqg (by norm_num : (1 / 2 : ℝ) < 1) hβ' hβ htraj hx0_sub
  have hτ_eq : ppmContractionFactor 1 (1 / 2) 1 β' = 1 / (1 + β' / 2) := by
    rw [ppmContractionFactor_def]; ring
  refine ⟨fun k ↦ ?_, fun k ↦ ?_,
    ppm_convergesQLinearlyTo hwqc hqg (by norm_num : (1 / 2 : ℝ) < 1) hβ' hβ htraj hx0_sub,
    ?_, ?_⟩
  · have hk := (hconv.2.1 k).1
    rw [erealZetaSublevel_coe, mem_zetaSublevel_iff, ppmApplicationExample_zero, zero_add] at hk
    exact lt_of_le_of_lt hk hζ_mem.2
  · have hstep := (hconv.2.2.1 k).1
    rw [hτ_eq] at hstep
    simpa [sub_zero] using hstep
  · simpa [h, ppmApplicationExample_zero] using hconv.2.2.2.2.1
  · simpa [h, ppmApplicationExample_zero] using
      ppm_values_convergesRLinearlyTo hwqc hqg (by norm_num : (1 / 2 : ℝ) < 1) hβ' hβ htraj hx0_sub

/-- **Non-degenerate joint witness on `ppmApplicationExample`**: exhibits an explicit nonzero
initial point `x₀ = !₂[1 / 2, 1 / 4]` with `ppmApplicationExample x₀ < 1` and a concrete PPM
trajectory with constant step size `β ≡ 1` that converges `Q`-linearly (with contraction factor
`2 / 3`) and drives objective values `R`-linearly to `0`, while `ppmApplicationExample` fails to
be weakly convex, quasiconvex, star quasiconvex, or quasar-convex for any parameters. -/
theorem exists_nontrivial_ppm_convergence_ppmApplicationExample :
    ∃ (x₀ : EuclideanSpace ℝ (Fin 2)) (x : ℕ → EuclideanSpace ℝ (Fin 2)),
      x₀ ≠ 0 ∧ ppmApplicationExample x₀ < 1 ∧
      LowerSemicontinuous (fun z ↦ (ppmApplicationExample z : EReal)) ∧
      IsWeaklyQuasarConvex (1 / 2) 1 ppmApplicationExample 0 ∧
      (∀ ζ ∈ Set.Ioo (0 : ℝ) 1, HasLocalQuadraticGrowth 1 ζ ppmApplicationExample 0) ∧
      (∀ ρ ≥ 0, ¬ IsWeaklyConvex ρ ppmApplicationExample) ∧
      ¬ QuasiconvexOn ℝ Set.univ ppmApplicationExample ∧
      ¬ IsStarQuasiconvex ppmApplicationExample 0 ∧
      (∀ γ ∈ Set.Ioc (0 : ℝ) 1, ¬ IsQuasarConvex γ ppmApplicationExample 0) ∧
      x 0 = x₀ ∧
      IsPPMTrajectory (fun z ↦ (ppmApplicationExample z : EReal)) (fun _ ↦ 1) x ∧
      (∀ k : ℕ, ppmApplicationExample (x k) < 1) ∧
      (∀ k : ℕ, ‖x (k + 1)‖ ^ 2 ≤ (2 / 3 : ℝ) * ‖x k‖ ^ 2) ∧
      ConvergesQLinearlyTo x 0 ∧
      Tendsto (fun k ↦ ppmApplicationExample (x k)) atTop (𝓝 0) ∧
      ConvergesRLinearlyTo (fun k ↦ ppmApplicationExample (x k)) 0 := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 1 / 4]
  have hx₀_ne : x₀ ≠ 0 := by
    intro h
    have h0 : x₀ 0 = 0 := by simp [h]
    dsimp [x₀] at h0
    norm_num at h0
  have hx₀_mem : x₀ ∈ strictlyLargeCone := by
    rw [mem_strictlyLargeCone_iff]
    change 0 ≤ (1 / 2 : ℝ) ∧ -(1 / 2 : ℝ) ≤ 1 / 4 ∧ (1 / 4 : ℝ) ≤ 1 / 2
    norm_num
  have hx₀_lt : ppmApplicationExample x₀ < 1 := by
    rw [ppmApplicationExample_of_mem_strictlyLargeCone hx₀_mem hx₀_ne]
    change radialQGExample (1 / 2) * cuspAngularProfile ((1 / 4) / (1 / 2)) < 1
    rw [radialQGExample_of_abs_le_one (by norm_num)]
    have hle2 := cuspAngularProfile_le_two ((1 / 4) / (1 / 2))
    nlinarith
  obtain ⟨⟨x, hx0_eq, htraj⟩, hforall⟩ :=
    ppm_convergence_ppmApplicationExample hx₀_lt one_pos (fun _ ↦ le_rfl)
  obtain ⟨hlt1, hstep, hQ, htend, hR⟩ := hforall x hx0_eq htraj
  refine ⟨x₀, x, hx₀_ne, hx₀_lt, lowerSemicontinuous_coe_ppmApplicationExample,
    isWeaklyQuasarConvex_ppmApplicationExample, hasLocalQuadraticGrowth_ppmApplicationExample,
    not_isWeaklyConvex_ppmApplicationExample, not_quasiconvexOn_ppmApplicationExample,
    not_isStarQuasiconvex_ppmApplicationExample, not_isQuasarConvex_ppmApplicationExample,
    hx0_eq, htraj, hlt1, fun k ↦ ?_, hQ, htend, hR⟩
  have h23 : (1 : ℝ) / (1 + 1 / 2) = 2 / 3 := by norm_num
  have hsk := hstep k
  rw [h23] at hsk
  exact hsk

end PPMApplication

end NonsmoothOptimization
