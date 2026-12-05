module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mine Yurtoğlu, Dilara Yapışkan, Ebenezer
   Bonyah, Beyza Billur İskender Eroğlu, Derya Avcı, Delfim F. M. Torres, "Dynamic Analysis and
   Optimal Prevention Strategies for Monkeypox Spread Modeled via the Mittag--Leffler Kernel",
   arXiv:2602.13208 (v1), https://arxiv.org/abs/2602.13208, DOI:
   https://doi.org/10.3390/fractalfract10010044. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13208.FeasibilityVolterra
import Papers.arxiv_2602_13208.ExistenceUniqueness
import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import PaperLib.Probability.Distributions.MittagLeffler
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fractional Population Balance Laws, Mittag-Leffler Bounds, and Bounded Invariance

Formalizes Theorem 2 (`\label{eq15}`–`\label{eq16}`) of Yurtoğlu et al. (`arXiv:2602.13208v1`)
for both classical Atangana–Baleanu–Caputo (ABC) differential solutions and continuous
Atangana–Baleanu (AB) Volterra integral solutions under standard Lean axioms, without smuggled
nonnegativity or composed-drift continuity assumptions on Volterra bounds:

1. **Exact total-population balance laws**: proves the ABC differential and AB Volterra
   total-population integral equations (`abVolterra_totalHuman_of_solution` and
   `abVolterra_totalRodent_of_solution`) from control continuity and positive populations.
2. **Mittag-Leffler upper comparison bounds and invariant region**: establishes the recurrence
   identity `mittagLeffler_twoParam_population_bound_eq`, explicit upper bounds for both ABC and
   AB Volterra trajectories (deriving nonnegativity internally via
   `nonnegRegion_invariant_of_abVolterraSolution`), and forward invariance of
   `feasibleBoundedRegion p α`.
3. **Asymptotic boundedness**: proves pointwise Mittag-Leffler decay (`tendsto_humanExcess_atTop`,
   `tendsto_rodentExcess_atTop`) as well as trajectory-level $\varepsilon$-$\,T_0$ asymptotic
   boundedness into `feasibleBoundedRegion` up to arbitrary $\varepsilon > 0$ for global
   nonnegative `IsGlobalABVolterraSolution` trajectories.

## Main declarations

- `Papers.«arxiv-2602.13208».abcDeriv_totalHuman_of_solution`,
  `Papers.«arxiv-2602.13208».abcDeriv_totalRodent_of_solution`,
  `Papers.«arxiv-2602.13208».abVolterra_totalHuman_of_solution`,
  `Papers.«arxiv-2602.13208».abVolterra_totalRodent_of_solution`:
  fractional balance laws for total human and rodent populations.
- `Papers.«arxiv-2602.13208».totalHuman_le_mittagLeffler_of_abcSolution`,
  `Papers.«arxiv-2602.13208».totalRodent_le_mittagLeffler_of_abcSolution`,
  `Papers.«arxiv-2602.13208».totalHuman_le_mittagLeffler_of_abVolterraSolution`,
  `Papers.«arxiv-2602.13208».totalRodent_le_mittagLeffler_of_abVolterraSolution`:
  explicit Mittag-Leffler comparison upper bounds for ABC and AB Volterra trajectories.
- `Papers.«arxiv-2602.13208».feasibleBoundedRegion_invariant_of_abcSolution`,
  `Papers.«arxiv-2602.13208».feasibleBoundedRegion_invariant_of_abVolterraSolution`,
  `Papers.«arxiv-2602.13208».asymptotic_totalHuman_le_of_abVolterra_family`,
  `Papers.«arxiv-2602.13208».asymptotic_totalRodent_le_of_abVolterra_family`,
  `Papers.«arxiv-2602.13208».asymptotic_feasibleBounded_of_globalABVolterraSolution`:
  bounded invariant region and trajectory-level asymptotic carrying-capacity bounds.

## Source correspondence

* `Monkeypox-Spread-Control-preprint.tex`:
  - Section 4.1 (`\label{sec:4}`, Theorem 2, lines 433–535).

## Formalization notes

See `Papers/arxiv-2602.13208/README.md` (`## Formalization Notes`) and
`FeasibilityCounterexamples.lean` for the four Theorem 2 display/hypothesis discrepancies on
lines 451, 477, 511–512, and `\eqref{eq16}` (lines 515–525, where the
$N_h(0) \le \theta_h^\alpha / \mu_h^\alpha$ assumption is omitted).
-/

public section

namespace Papers.arxiv_2602_13208

open Filter MeasureTheory Set
open scoped Topology

/-- Global $C^1$ scalar extension of `L ∘ x` outside $[0, T]$ by clamping `deriv x`. -/
private lemma exists_c1_extension_of_clm_bounds (L : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ) {T : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 8)} (hT : 0 ≤ T)
    (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_diff : ∀ s ∈ Ioo 0 T, DifferentiableAt ℝ x s)
    (hx_deriv : ContinuousOn (deriv x) (Icc 0 T)) :
    ∃ g : ℝ → ℝ, (∀ t ∈ Icc 0 T, g t = L (x t)) ∧ Differentiable ℝ g ∧
      Continuous (deriv g) ∧
      ∀ α B : ℝ, ∀ t ∈ Icc 0 T,
        MeasureTheory.abcDeriv α B 0 g t =
          MeasureTheory.abcDeriv α B 0 (fun s ↦ L (x s)) t := by
  let clamp : ℝ → ℝ := fun u ↦ max 0 (min T u)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ u, clamp u ∈ Icc 0 T := fun u ↦ by
    dsimp only [clamp]
    exact ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hclamp_id : ∀ u ∈ Icc 0 T, clamp u = u := fun u hu ↦ by
    dsimp only [clamp]
    rw [min_eq_right hu.2, max_eq_right hu.1]
  let d : ℝ → ℝ := fun u ↦ L (deriv x (clamp u))
  have hd_cont : Continuous d :=
    L.continuous.comp (hx_deriv.comp_continuous hclamp_cont hclamp_mem)
  let g : ℝ → ℝ := fun t ↦ L (x 0) + ∫ u in (0 : ℝ)..t, d u
  have hg_hasDeriv : ∀ t : ℝ, HasDerivAt g (d t) t := fun t ↦ by
    simpa only [zero_add] using
      (hd_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (L (x 0))
  have hg_diff : Differentiable ℝ g := fun t ↦ (hg_hasDeriv t).differentiableAt
  have hg_deriv : Continuous (deriv g) := by
    have heq : deriv g = d := funext fun t ↦ (hg_hasDeriv t).deriv
    rwa [heq]
  have hg_eq : ∀ t ∈ Icc 0 T, g t = L (x t) := fun t ht ↦ by
    dsimp only [g]
    have hint_eq : (∫ u in (0 : ℝ)..t, d u) = ∫ u in (0 : ℝ)..t, L (deriv x u) :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [uIcc_of_le ht.1] at hu
        dsimp only [d]
        rw [hclamp_id u ⟨hu.1, hu.2.trans ht.2⟩]
    rw [hint_eq]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (L.continuous.comp_continuousOn (hx_cont.mono (Icc_subset_Icc_right ht.2)))
      (fun s hs ↦ L.hasFDerivAt.comp_hasDerivAt s
        (hx_diff s ⟨hs.1, hs.2.trans_le ht.2⟩).hasDerivAt)
      ((L.continuous.comp_continuousOn
        (hx_deriv.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1)
    simp only [Function.comp_apply] at hftc
    linarith
  refine ⟨g, hg_eq, hg_diff, hg_deriv, fun α B t ht ↦ ?_⟩
  exact MeasureTheory.abcDeriv_congr fun s hs ↦ hg_eq s ⟨hs.1.le, hs.2.le.trans ht.2⟩

/-- Exact ABC fractional differential balance law for the total human population along any
`IsControlledABCSolution`. -/
theorem abcDeriv_totalHuman_of_solution {p : MonkeypoxRates} {α B T : ℝ}
    {u : ℝ → Fin 3 → ℝ} {x₀ : EuclideanSpace ℝ (Fin 8)} {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hα0 : 0 < α) (hsol : IsControlledABCSolution p α B T u x₀ x) :
    ∀ t ∈ Icc 0 T,
      MeasureTheory.abcDeriv α B 0 (totalHuman ∘ x) t =
        p.θh ^ α - p.μh ^ α * totalHuman (x t) - p.δh ^ α * (ih (x t) + qh (x t)) := by
  rw [isControlledABCSolution_iff] at hsol
  rcases hsol with ⟨-, -, hx_diff, hx_deriv, heq⟩
  intro t ht
  change MeasureTheory.abcDeriv α B 0 (fun s ↦ totalHuman (x s)) t = _
  rw [abcDeriv_totalHuman hα0 (fun s hs ↦ hx_diff s ⟨hs.1, hs.2.trans_le ht.2⟩)
    (hx_deriv.mono (Icc_subset_Icc_right ht.2)), heq t ht, totalHuman_controlledDrift]

/-- Exact ABC fractional differential balance law for the total rodent population along any
`IsControlledABCSolution`. -/
theorem abcDeriv_totalRodent_of_solution {p : MonkeypoxRates} {α B T : ℝ}
    {u : ℝ → Fin 3 → ℝ} {x₀ : EuclideanSpace ℝ (Fin 8)} {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hα0 : 0 < α) (hsol : IsControlledABCSolution p α B T u x₀ x) :
    ∀ t ∈ Icc 0 T,
      MeasureTheory.abcDeriv α B 0 (totalRodent ∘ x) t =
        p.θr ^ α - p.μr ^ α * totalRodent (x t) - p.δr ^ α * ir (x t) := by
  rw [isControlledABCSolution_iff] at hsol
  rcases hsol with ⟨-, -, hx_diff, hx_deriv, heq⟩
  intro t ht
  change MeasureTheory.abcDeriv α B 0 (fun s ↦ totalRodent (x s)) t = _
  rw [abcDeriv_totalRodent hα0 (fun s hs ↦ hx_diff s ⟨hs.1, hs.2.trans_le ht.2⟩)
    (hx_deriv.mono (Icc_subset_Icc_right ht.2)), heq t ht, totalRodent_controlledDrift]

/-- Linear ABC differential upper inequality for `totalHuman` on `nonnegRegion`. -/
theorem abcDeriv_totalHuman_le_of_solution {p : MonkeypoxRates} {α B T : ℝ}
    {u : ℝ → Fin 3 → ℝ} {x₀ : EuclideanSpace ℝ (Fin 8)} {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hp : p.IsNonneg) (hα0 : 0 < α) (hsol : IsControlledABCSolution p α B T u x₀ x)
    (hx_nn : ∀ t ∈ Icc 0 T, x t ∈ nonnegRegion) :
    ∀ t ∈ Icc 0 T,
      MeasureTheory.abcDeriv α B 0 (totalHuman ∘ x) t ≤
        p.θh ^ α - p.μh ^ α * totalHuman (x t) := fun t ht ↦ by
  rw [MonkeypoxRates.isNonneg_iff] at hp
  have hδh : 0 ≤ p.δh ^ α := Real.rpow_nonneg hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1 α
  have hh := mem_humanNonnegRegion_iff.mp (mem_nonnegRegion_iff.mp (hx_nn t ht)).1
  have hih : 0 ≤ ih (x t) := hh.2.2.1
  have hqh : 0 ≤ qh (x t) := hh.2.2.2.1
  rw [abcDeriv_totalHuman_of_solution hα0 hsol t ht]
  nlinarith [mul_nonneg hδh (add_nonneg hih hqh)]

/-- Linear ABC differential upper inequality for `totalRodent` on `nonnegRegion`. -/
theorem abcDeriv_totalRodent_le_of_solution {p : MonkeypoxRates} {α B T : ℝ}
    {u : ℝ → Fin 3 → ℝ} {x₀ : EuclideanSpace ℝ (Fin 8)} {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hp : p.IsNonneg) (hα0 : 0 < α) (hsol : IsControlledABCSolution p α B T u x₀ x)
    (hx_nn : ∀ t ∈ Icc 0 T, x t ∈ nonnegRegion) :
    ∀ t ∈ Icc 0 T,
      MeasureTheory.abcDeriv α B 0 (totalRodent ∘ x) t ≤
        p.θr ^ α - p.μr ^ α * totalRodent (x t) := fun t ht ↦ by
  rw [MonkeypoxRates.isNonneg_iff] at hp
  have hδr : 0 ≤ p.δr ^ α := Real.rpow_nonneg hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2 α
  have hir : 0 ≤ ir (x t) :=
    (mem_rodentNonnegRegion_iff.mp (mem_nonnegRegion_iff.mp (hx_nn t ht)).2).2.2
  rw [abcDeriv_totalRodent_of_solution hα0 hsol t ht]
  nlinarith [mul_nonneg hδr hir]

/-- Exact Atangana–Baleanu Volterra integral balance law for the total human population along any
`IsControlledABVolterraSolution` with continuous control `u` and nonzero population totals. -/
theorem abVolterra_totalHuman_of_solution {p : MonkeypoxRates} {α B T : ℝ}
    {u : ℝ → Fin 3 → ℝ} {x₀ : EuclideanSpace ℝ (Fin 8)} {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hα0 : 0 < α) (hu_cont : ContinuousOn u (Icc 0 T))
    (hNh : ∀ t ∈ Icc 0 T, totalHuman (x t) ≠ 0) (hNr : ∀ t ∈ Icc 0 T, totalRodent (x t) ≠ 0)
    (hsol : IsControlledABVolterraSolution p α B T u x₀ x) :
    ∀ t ∈ Icc 0 T,
      totalHuman (x t) = totalHuman x₀ +
        MeasureTheory.abIntegral α B 0
          (fun s ↦ p.θh ^ α - p.μh ^ α * totalHuman (x s) - p.δh ^ α * (ih (x s) + qh (x s))) t :=
  fun t ht ↦ by
  rw [isControlledABVolterraSolution_iff] at hsol
  have hg_cont : ContinuousOn (fun s ↦ controlledDrift p α (u s) (x s)) (Icc 0 T) :=
    continuousOn_controlledDrift_comp hu_cont hsol.1 hNh hNr
  have heq := congrArg totalHuman (hsol.2 t ht)
  rw [totalHuman_add, ← abIntegral_totalHuman hα0 (hg_cont.mono (Icc_subset_Icc_right ht.2))]
    at heq
  simpa only [totalHuman_controlledDrift] using heq

/-- Exact Atangana–Baleanu Volterra integral balance law for the total rodent population along any
`IsControlledABVolterraSolution` with continuous control `u` and nonzero population totals. -/
theorem abVolterra_totalRodent_of_solution {p : MonkeypoxRates} {α B T : ℝ}
    {u : ℝ → Fin 3 → ℝ} {x₀ : EuclideanSpace ℝ (Fin 8)} {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hα0 : 0 < α) (hu_cont : ContinuousOn u (Icc 0 T))
    (hNh : ∀ t ∈ Icc 0 T, totalHuman (x t) ≠ 0) (hNr : ∀ t ∈ Icc 0 T, totalRodent (x t) ≠ 0)
    (hsol : IsControlledABVolterraSolution p α B T u x₀ x) :
    ∀ t ∈ Icc 0 T,
      totalRodent (x t) = totalRodent x₀ +
        MeasureTheory.abIntegral α B 0
          (fun s ↦ p.θr ^ α - p.μr ^ α * totalRodent (x s) - p.δr ^ α * ir (x s)) t :=
  fun t ht ↦ by
  rw [isControlledABVolterraSolution_iff] at hsol
  have hg_cont : ContinuousOn (fun s ↦ controlledDrift p α (u s) (x s)) (Icc 0 T) :=
    continuousOn_controlledDrift_comp hu_cont hsol.1 hNh hNr
  have heq := congrArg totalRodent (hsol.2 t ht)
  rw [totalRodent_add, ← abIntegral_totalRodent hα0 (hg_cont.mono (Icc_subset_Icc_right ht.2))]
    at heq
  simpa only [totalRodent_controlledDrift] using heq

/-- Exact Mittag-Leffler recurrence identity equating the two-parameter Mittag-Leffler inverse
Laplace transform combination $(E_{\alpha, \alpha + 1}, E_{\alpha, 1})$ with the single-parameter
excess decomposition around $\theta^\alpha / \mu^\alpha$. -/
theorem mittagLeffler_twoParam_population_bound_eq {α B θ μ N₀ t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B) (hμ : 0 < μ) :
    let D := (1 - α) * μ + B
    let z := -(α * μ * t ^ α / D)
    (θ * α * t ^ α / D) * Real.mittagLeffler α (α + 1) z +
        ((θ * (1 - α) + B * N₀) / D) * Real.mittagLeffler α 1 z =
      θ / μ + (B / D) * (N₀ - θ / μ) * Real.mittagLefflerOne α z := by
  intro D z
  have hD : 0 < D := add_pos (mul_pos (sub_pos.mpr hα1) hμ) hB
  have hrec := Real.mul_mittagLeffler_add_left hα0 1 z
  rw [Real.Gamma_one, inv_one, ← Real.mittagLefflerOne_def] at hrec
  have hz : θ * α * t ^ α / D * Real.mittagLeffler α (α + 1) z =
      -(θ / μ) * (z * Real.mittagLeffler α (α + 1) z) := by
    dsimp only [z]
    field_simp [hμ.ne', hD.ne']
  rw [hz, hrec, ← Real.mittagLefflerOne_def]
  generalize Real.mittagLefflerOne α z = E
  have hD_eq : D = (1 - α) * μ + B := rfl
  rw [hD_eq] at hD ⊢
  field_simp [hμ.ne', hD.ne']
  ring

/-- Explicit Mittag-Leffler comparison upper bound on `totalHuman (x t)` along any nonnegative
`IsControlledABCSolution`. -/
theorem totalHuman_le_mittagLeffler_of_abcSolution {p : MonkeypoxRates} {α B T : ℝ}
    {u : ℝ → Fin 3 → ℝ} {x₀ : EuclideanSpace ℝ (Fin 8)} {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hp : p.IsPositive) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B)
    (hsol : IsControlledABCSolution p α B T u x₀ x)
    (hx_nn : ∀ t ∈ Icc 0 T, x t ∈ nonnegRegion) :
    ∀ t ∈ Icc 0 T,
      totalHuman (x t) ≤ p.θh ^ α / p.μh ^ α +
        (B / ((1 - α) * p.μh ^ α + B)) * (totalHuman x₀ - p.θh ^ α / p.μh ^ α) *
          Real.mittagLefflerOne α
            (-(α * p.μh ^ α / ((1 - α) * p.μh ^ α + B)) * t ^ α) := fun t ht ↦ by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hsol' := hsol
  rw [isControlledABCSolution_iff] at hsol'
  rcases hsol' with ⟨hx0_eq, hx_cont, hx_diff, hx_deriv, -⟩
  obtain ⟨g, hg_eq, hg_diff, hg_deriv, hg_abc⟩ :=
    exists_c1_extension_of_clm_bounds totalHumanCLM hT hx_cont hx_diff hx_deriv
  have hg_le : ∀ s ∈ Icc 0 T, MeasureTheory.abcDeriv α B 0 g s ≤ p.θh ^ α - p.μh ^ α * g s :=
    fun s hs ↦ by
    rw [hg_abc α B s hs, hg_eq s hs]
    simpa only [Function.comp_def, totalHumanCLM_apply] using
      abcDeriv_totalHuman_le_of_solution hp.isNonneg hα0 hsol hx_nn s hs
  have hbound := Real.abc_linear_le_const hα0 hα1 hB (hp.μh_rpow_pos α)
    hg_diff.continuous.continuousOn (fun s _ ↦ hg_diff s) hg_deriv.continuousOn hg_le t ht
  rw [hg_eq t ht, hg_eq 0 ⟨le_rfl, hT⟩, totalHumanCLM_apply, totalHumanCLM_apply, hx0_eq,
    sub_zero] at hbound
  exact hbound

/-- Explicit Mittag-Leffler comparison upper bound on `totalRodent (x t)` along any nonnegative
`IsControlledABCSolution`. -/
theorem totalRodent_le_mittagLeffler_of_abcSolution {p : MonkeypoxRates} {α B T : ℝ}
    {u : ℝ → Fin 3 → ℝ} {x₀ : EuclideanSpace ℝ (Fin 8)} {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hp : p.IsPositive) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B)
    (hsol : IsControlledABCSolution p α B T u x₀ x)
    (hx_nn : ∀ t ∈ Icc 0 T, x t ∈ nonnegRegion) :
    ∀ t ∈ Icc 0 T,
      totalRodent (x t) ≤ p.θr ^ α / p.μr ^ α +
        (B / ((1 - α) * p.μr ^ α + B)) * (totalRodent x₀ - p.θr ^ α / p.μr ^ α) *
          Real.mittagLefflerOne α
            (-(α * p.μr ^ α / ((1 - α) * p.μr ^ α + B)) * t ^ α) := fun t ht ↦ by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hsol' := hsol
  rw [isControlledABCSolution_iff] at hsol'
  rcases hsol' with ⟨hx0_eq, hx_cont, hx_diff, hx_deriv, -⟩
  obtain ⟨g, hg_eq, hg_diff, hg_deriv, hg_abc⟩ :=
    exists_c1_extension_of_clm_bounds totalRodentCLM hT hx_cont hx_diff hx_deriv
  have hg_le : ∀ s ∈ Icc 0 T, MeasureTheory.abcDeriv α B 0 g s ≤ p.θr ^ α - p.μr ^ α * g s :=
    fun s hs ↦ by
    rw [hg_abc α B s hs, hg_eq s hs]
    simpa only [Function.comp_def, totalRodentCLM_apply] using
      abcDeriv_totalRodent_le_of_solution hp.isNonneg hα0 hsol hx_nn s hs
  have hbound := Real.abc_linear_le_const hα0 hα1 hB (hp.μr_rpow_pos α)
    hg_diff.continuous.continuousOn (fun s _ ↦ hg_diff s) hg_deriv.continuousOn hg_le t ht
  rw [hg_eq t ht, hg_eq 0 ⟨le_rfl, hT⟩, totalRodentCLM_apply, totalRodentCLM_apply, hx0_eq,
    sub_zero] at hbound
  exact hbound

/-- Internal helper deriving the human Mittag-Leffler upper bound from already established
nonnegativity and nonzero population totals. -/
private lemma totalHuman_le_mittagLeffler_of_nonneg {p : MonkeypoxRates} {α B T : ℝ}
    {u : ℝ → Fin 3 → ℝ} {x₀ : EuclideanSpace ℝ (Fin 8)} {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hp : p.IsPositive) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B)
    (hu_cont : ContinuousOn u (Icc 0 T))
    (hx_nn : ∀ t ∈ Icc 0 T, x t ∈ nonnegRegion)
    (hNh : ∀ t ∈ Icc 0 T, totalHuman (x t) ≠ 0) (hNr : ∀ t ∈ Icc 0 T, totalRodent (x t) ≠ 0)
    (hsol : IsControlledABVolterraSolution p α B T u x₀ x) :
    ∀ t ∈ Icc 0 T,
      totalHuman (x t) ≤ p.θh ^ α / p.μh ^ α +
        (B / ((1 - α) * p.μh ^ α + B)) * (totalHuman x₀ - p.θh ^ α / p.μh ^ α) *
          Real.mittagLefflerOne α
            (-(α * p.μh ^ α / ((1 - α) * p.μh ^ α + B)) * t ^ α) := fun t ht ↦ by
  have hx_cont : ContinuousOn x (Icc 0 T) := (isControlledABVolterraSolution_iff.mp hsol).1
  have hih_c : ContinuousOn (fun s ↦ ih (x s)) (Icc 0 T) := by
    simpa only [Function.comp_def, ihCLM_apply] using ihCLM.continuous.comp_continuousOn hx_cont
  have hqh_c : ContinuousOn (fun s ↦ qh (x s)) (Icc 0 T) := by
    simpa only [Function.comp_def, qhCLM_apply] using qhCLM.continuous.comp_continuousOn hx_cont
  let f : ℝ → ℝ := fun s ↦ p.θh ^ α - p.δh ^ α * (ih (x s) + qh (x s))
  have hf_cont : ContinuousOn f (Icc 0 T) :=
    continuousOn_const.sub (continuousOn_const.mul (hih_c.add hqh_c))
  have hNh_cont : ContinuousOn (fun s ↦ totalHuman (x s)) (Icc 0 T) := by
    simpa only [Function.comp_def, totalHumanCLM_apply] using
      totalHumanCLM.continuous.comp_continuousOn hx_cont
  have heq : ∀ s ∈ Icc 0 T, totalHuman (x s) = totalHuman x₀ +
      MeasureTheory.abIntegral α B 0 (fun y ↦ f y - p.μh ^ α * totalHuman (x y)) s :=
    fun s hs ↦ by
    rw [abVolterra_totalHuman_of_solution hα0 hu_cont hNh hNr hsol s hs]
    congr 1; refine MeasureTheory.abIntegral_congr (by dsimp only [f]; ring) fun y _ ↦ ?_
    dsimp only [f]; ring
  have hf_le : ∀ s ∈ Icc 0 T, f s ≤ p.θh ^ α := fun s hs ↦ by
    dsimp only [f]
    have hδh : 0 ≤ p.δh ^ α := (hp.δh_rpow_pos α).le
    have hh := mem_humanNonnegRegion_iff.mp (mem_nonnegRegion_iff.mp (hx_nn s hs)).1
    have hih : 0 ≤ ih (x s) := hh.2.2.1
    have hqh : 0 ≤ qh (x s) := hh.2.2.2.1
    nlinarith [mul_nonneg hδh (add_nonneg hih hqh)]
  have hbound := Real.abVolterra_linear_le_const hα0 hα1 hB (hp.μh_rpow_pos α) hNh_cont hf_cont
    heq hf_le t ht
  simpa only [sub_zero] using hbound

/-- Internal helper deriving the rodent Mittag-Leffler upper bound from already established
nonnegativity and nonzero population totals. -/
private lemma totalRodent_le_mittagLeffler_of_nonneg {p : MonkeypoxRates} {α B T : ℝ}
    {u : ℝ → Fin 3 → ℝ} {x₀ : EuclideanSpace ℝ (Fin 8)} {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hp : p.IsPositive) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B)
    (hu_cont : ContinuousOn u (Icc 0 T))
    (hx_nn : ∀ t ∈ Icc 0 T, x t ∈ nonnegRegion)
    (hNh : ∀ t ∈ Icc 0 T, totalHuman (x t) ≠ 0) (hNr : ∀ t ∈ Icc 0 T, totalRodent (x t) ≠ 0)
    (hsol : IsControlledABVolterraSolution p α B T u x₀ x) :
    ∀ t ∈ Icc 0 T,
      totalRodent (x t) ≤ p.θr ^ α / p.μr ^ α +
        (B / ((1 - α) * p.μr ^ α + B)) * (totalRodent x₀ - p.θr ^ α / p.μr ^ α) *
          Real.mittagLefflerOne α
            (-(α * p.μr ^ α / ((1 - α) * p.μr ^ α + B)) * t ^ α) := fun t ht ↦ by
  have hx_cont : ContinuousOn x (Icc 0 T) := (isControlledABVolterraSolution_iff.mp hsol).1
  have hir_c : ContinuousOn (fun s ↦ ir (x s)) (Icc 0 T) := by
    simpa only [Function.comp_def, irCLM_apply] using irCLM.continuous.comp_continuousOn hx_cont
  let f : ℝ → ℝ := fun s ↦ p.θr ^ α - p.δr ^ α * ir (x s)
  have hf_cont : ContinuousOn f (Icc 0 T) :=
    continuousOn_const.sub (continuousOn_const.mul hir_c)
  have hNr_cont : ContinuousOn (fun s ↦ totalRodent (x s)) (Icc 0 T) := by
    simpa only [Function.comp_def, totalRodentCLM_apply] using
      totalRodentCLM.continuous.comp_continuousOn hx_cont
  have heq : ∀ s ∈ Icc 0 T, totalRodent (x s) = totalRodent x₀ +
      MeasureTheory.abIntegral α B 0 (fun y ↦ f y - p.μr ^ α * totalRodent (x y)) s :=
    fun s hs ↦ by
    rw [abVolterra_totalRodent_of_solution hα0 hu_cont hNh hNr hsol s hs]
    congr 1; refine MeasureTheory.abIntegral_congr (by dsimp only [f]; ring) fun y _ ↦ ?_
    dsimp only [f]; ring
  have hf_le : ∀ s ∈ Icc 0 T, f s ≤ p.θr ^ α := fun s hs ↦ by
    dsimp only [f]
    have hδr : 0 ≤ p.δr ^ α := (hp.δr_rpow_pos α).le
    have hir : 0 ≤ ir (x s) :=
      (mem_rodentNonnegRegion_iff.mp (mem_nonnegRegion_iff.mp (hx_nn s hs)).2).2.2
    nlinarith [mul_nonneg hδr hir]
  have hbound := Real.abVolterra_linear_le_const hα0 hα1 hB (hp.μr_rpow_pos α) hNr_cont hf_cont
    heq hf_le t ht
  simpa only [sub_zero] using hbound

/-- Explicit Mittag-Leffler comparison upper bound on `totalHuman (x t)` along any
`IsControlledABVolterraSolution` starting in `nonnegRegion` on the physical nonnegative initial
branch under the contractive loop-gain hypotheses (deriving forward nonnegativity via
`nonnegRegion_invariant_of_abVolterraSolution`). -/
theorem totalHuman_le_mittagLeffler_of_abVolterraSolution {p : MonkeypoxRates} {α B T : ℝ}
    {u : ℝ → Fin 3 → ℝ} {x₀ : EuclideanSpace ℝ (Fin 8)} {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hp : p.IsPositive) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B)
    (hu : u ∈ admissibleControls T) (hu_cont : ContinuousOn u (Icc 0 T))
    (hx₀ : x₀ ∈ nonnegRegion) (hinit : x 0 ∈ nonnegRegion)
    (hloop_h : ((1 - α) / B) ^ 2 * p.α1 ^ α * p.β2 ^ α <
      (1 + ((1 - α) / B) * k1 p α) *
        (1 + ((1 - α) / B) * (p.μh ^ α + p.δh ^ α + p.γ ^ α)))
    (hloop_r : ((1 - α) / B) ^ 2 * p.α3 ^ α * p.β3 ^ α <
      (1 + ((1 - α) / B) * k4 p α) * (1 + ((1 - α) / B) * k5 p α))
    (hsol : IsControlledABVolterraSolution p α B T u x₀ x) :
    ∀ t ∈ Icc 0 T,
      totalHuman (x t) ≤ p.θh ^ α / p.μh ^ α +
        (B / ((1 - α) * p.μh ^ α + B)) * (totalHuman x₀ - p.θh ^ α / p.μh ^ α) *
          Real.mittagLefflerOne α
            (-(α * p.μh ^ α / ((1 - α) * p.μh ^ α + B)) * t ^ α) := by
  have hinv := nonnegRegion_invariant_of_abVolterraSolution hp hα0 hα1 hB hu hu_cont hx₀ hinit
    hloop_h hloop_r hsol
  exact totalHuman_le_mittagLeffler_of_nonneg hp hα0 hα1 hB hu_cont
    (fun s hs ↦ (hinv s hs).1) (fun s hs ↦ (hinv s hs).2.2.2.1.ne')
    (fun s hs ↦ (hinv s hs).2.2.2.2.ne') hsol

/-- Explicit Mittag-Leffler comparison upper bound on `totalRodent (x t)` along any
`IsControlledABVolterraSolution` starting in `nonnegRegion` on the physical nonnegative initial
branch under the contractive loop-gain hypotheses (deriving forward nonnegativity via
`nonnegRegion_invariant_of_abVolterraSolution`). -/
theorem totalRodent_le_mittagLeffler_of_abVolterraSolution {p : MonkeypoxRates} {α B T : ℝ}
    {u : ℝ → Fin 3 → ℝ} {x₀ : EuclideanSpace ℝ (Fin 8)} {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hp : p.IsPositive) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B)
    (hu : u ∈ admissibleControls T) (hu_cont : ContinuousOn u (Icc 0 T))
    (hx₀ : x₀ ∈ nonnegRegion) (hinit : x 0 ∈ nonnegRegion)
    (hloop_h : ((1 - α) / B) ^ 2 * p.α1 ^ α * p.β2 ^ α <
      (1 + ((1 - α) / B) * k1 p α) *
        (1 + ((1 - α) / B) * (p.μh ^ α + p.δh ^ α + p.γ ^ α)))
    (hloop_r : ((1 - α) / B) ^ 2 * p.α3 ^ α * p.β3 ^ α <
      (1 + ((1 - α) / B) * k4 p α) * (1 + ((1 - α) / B) * k5 p α))
    (hsol : IsControlledABVolterraSolution p α B T u x₀ x) :
    ∀ t ∈ Icc 0 T,
      totalRodent (x t) ≤ p.θr ^ α / p.μr ^ α +
        (B / ((1 - α) * p.μr ^ α + B)) * (totalRodent x₀ - p.θr ^ α / p.μr ^ α) *
          Real.mittagLefflerOne α
            (-(α * p.μr ^ α / ((1 - α) * p.μr ^ α + B)) * t ^ α) := by
  have hinv := nonnegRegion_invariant_of_abVolterraSolution hp hα0 hα1 hB hu hu_cont hx₀ hinit
    hloop_h hloop_r hsol
  exact totalRodent_le_mittagLeffler_of_nonneg hp hα0 hα1 hB hu_cont
    (fun s hs ↦ (hinv s hs).1) (fun s hs ↦ (hinv s hs).2.2.2.1.ne')
    (fun s hs ↦ (hinv s hs).2.2.2.2.ne') hsol

private lemma excess_nonpos_of_le {α B θ μ N₀ t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B)
    (hμ : 0 < μ) (ht : 0 ≤ t) (hN₀ : N₀ ≤ θ / μ) :
    (B / ((1 - α) * μ + B)) * (N₀ - θ / μ) *
      Real.mittagLefflerOne α (-(α * μ / ((1 - α) * μ + B)) * t ^ α) ≤ 0 := by
  have hD : 0 < (1 - α) * μ + B := add_pos (mul_pos (sub_pos.mpr hα1) hμ) hB
  have hE : 0 ≤ Real.mittagLefflerOne α (-(α * μ / ((1 - α) * μ + B)) * t ^ α) := by
    rw [Real.mittagLefflerOne_def, neg_mul]
    exact (Real.mittagLeffler_neg_pos (β := 1) hα0 hα1.le hα1.le
      (mul_nonneg (div_nonneg (mul_nonneg hα0.le hμ.le) hD.le) (Real.rpow_nonneg ht α))).le
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (div_nonneg hB.le hD.le) (sub_nonpos.mpr hN₀)) hE

private lemma tendsto_excess_atTop_aux {α B θ μ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hB : 0 < B)
    (hμ : 0 < μ) (N₀ : ℝ) :
    Tendsto
      (fun t : ℝ ↦ (B / ((1 - α) * μ + B)) * (N₀ - θ / μ) *
        Real.mittagLefflerOne α (-(α * μ / ((1 - α) * μ + B)) * t ^ α))
      atTop (𝓝 0) := by
  have hD : 0 < (1 - α) * μ + B :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hα1) hμ.le) hB
  have hlam : 0 < α * μ / ((1 - α) * μ + B) := div_pos (mul_pos hα0 hμ) hD
  have hml : Tendsto
      (fun t : ℝ ↦ Real.mittagLefflerOne α (-(α * μ / ((1 - α) * μ + B)) * t ^ α))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using
      (ProbabilityTheory.tendsto_mittagLefflerOne_neg_atTop ⟨hα0, hα1⟩).comp
        (Tendsto.const_mul_atTop hlam (tendsto_rpow_atTop hα0))
  simpa only [mul_zero] using hml.const_mul ((B / ((1 - α) * μ + B)) * (N₀ - θ / μ))

/-- Bounded feasible-region invariance for any nonnegative `IsControlledABCSolution` whose initial
total populations satisfy $N_h(x_0) \le \theta_h^\alpha / \mu_h^\alpha$ and
$N_r(x_0) \le \theta_r^\alpha / \mu_r^\alpha$. -/
theorem feasibleBoundedRegion_of_abcSolution_of_nonneg {p : MonkeypoxRates} {α B T : ℝ}
    {u : ℝ → Fin 3 → ℝ} {x₀ : EuclideanSpace ℝ (Fin 8)} {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hp : p.IsPositive) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B)
    (hNh0 : totalHuman x₀ ≤ p.θh ^ α / p.μh ^ α)
    (hNr0 : totalRodent x₀ ≤ p.θr ^ α / p.μr ^ α)
    (hsol : IsControlledABCSolution p α B T u x₀ x)
    (hx_nn : ∀ t ∈ Icc 0 T, x t ∈ nonnegRegion) :
    ∀ t ∈ Icc 0 T, x t ∈ feasibleBoundedRegion p α := fun t ht ↦ by
  have hNh_le : totalHuman (x t) ≤ p.θh ^ α / p.μh ^ α := by
    linarith [totalHuman_le_mittagLeffler_of_abcSolution hp hα0 hα1 hB hsol hx_nn t ht,
      excess_nonpos_of_le hα0 hα1 hB (hp.μh_rpow_pos α) ht.1 hNh0]
  have hNr_le : totalRodent (x t) ≤ p.θr ^ α / p.μr ^ α := by
    linarith [totalRodent_le_mittagLeffler_of_abcSolution hp hα0 hα1 hB hsol hx_nn t ht,
      excess_nonpos_of_le hα0 hα1 hB (hp.μr_rpow_pos α) ht.1 hNr0]
  have hnn := mem_nonnegRegion_iff.mp (hx_nn t ht)
  exact mem_feasibleBoundedRegion_iff.mpr
    ⟨mem_humanBoundedRegion_iff.mpr ⟨hnn.1, hNh_le⟩,
      mem_rodentBoundedRegion_iff.mpr ⟨hnn.2, hNr_le⟩⟩

/-- Forward invariance of `feasibleBoundedRegion p α` for classical `IsControlledABCSolution`
trajectories starting in `positiveInteriorRegion` with initial populations bounded by
$\theta_h^\alpha / \mu_h^\alpha$ and $\theta_r^\alpha / \mu_r^\alpha$. -/
theorem feasibleBoundedRegion_invariant_of_abcSolution {p : MonkeypoxRates} {α B T : ℝ}
    {u : ℝ → Fin 3 → ℝ} {x₀ : EuclideanSpace ℝ (Fin 8)} {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hp : p.IsPositive) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B)
    (hu : u ∈ admissibleControls T) (hx₀ : x₀ ∈ positiveInteriorRegion)
    (hNh0 : totalHuman x₀ ≤ p.θh ^ α / p.μh ^ α)
    (hNr0 : totalRodent x₀ ≤ p.θr ^ α / p.μr ^ α)
    (hsol : IsControlledABCSolution p α B T u x₀ x) :
    ∀ t ∈ Icc 0 T, x t ∈ feasibleBoundedRegion p α :=
  feasibleBoundedRegion_of_abcSolution_of_nonneg hp hα0 hα1 hB hNh0 hNr0 hsol fun t ht ↦
    positiveInteriorRegion_subset_nonnegRegion
      (positiveInteriorRegion_invariant_of_abcSolution hp hα0 hα1 hB hu hx₀ hsol t ht)

/-- Forward invariance of `feasibleBoundedRegion p α` for `IsControlledABVolterraSolution`
trajectories starting in `feasibleBoundedRegion p α` on the physical nonnegative initial branch
under the contractive loop-gain hypotheses (deriving nonnegativity via Theorem 1 Volterra
invariance). -/
theorem feasibleBoundedRegion_invariant_of_abVolterraSolution {p : MonkeypoxRates} {α B T : ℝ}
    {u : ℝ → Fin 3 → ℝ} {x₀ : EuclideanSpace ℝ (Fin 8)} {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hp : p.IsPositive) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B)
    (hu : u ∈ admissibleControls T) (hu_cont : ContinuousOn u (Icc 0 T))
    (hx₀ : x₀ ∈ feasibleBoundedRegion p α) (hinit : x 0 ∈ nonnegRegion)
    (hloop_h : ((1 - α) / B) ^ 2 * p.α1 ^ α * p.β2 ^ α <
      (1 + ((1 - α) / B) * k1 p α) *
        (1 + ((1 - α) / B) * (p.μh ^ α + p.δh ^ α + p.γ ^ α)))
    (hloop_r : ((1 - α) / B) ^ 2 * p.α3 ^ α * p.β3 ^ α <
      (1 + ((1 - α) / B) * k4 p α) * (1 + ((1 - α) / B) * k5 p α))
    (hsol : IsControlledABVolterraSolution p α B T u x₀ x) :
    ∀ t ∈ Icc 0 T, x t ∈ feasibleBoundedRegion p α := fun t ht ↦ by
  have hx₀' := mem_feasibleBoundedRegion_iff.mp hx₀
  have hx₀_nn : x₀ ∈ nonnegRegion := feasibleBoundedRegion_subset_nonnegRegion p α hx₀
  have hinv := nonnegRegion_invariant_of_abVolterraSolution hp hα0 hα1 hB hu hu_cont hx₀_nn hinit
    hloop_h hloop_r hsol
  have hNh_le : totalHuman (x t) ≤ p.θh ^ α / p.μh ^ α := by
    linarith [totalHuman_le_mittagLeffler_of_abVolterraSolution hp hα0 hα1 hB hu hu_cont hx₀_nn
        hinit hloop_h hloop_r hsol t ht,
      excess_nonpos_of_le hα0 hα1 hB (hp.μh_rpow_pos α) ht.1
        (mem_humanBoundedRegion_iff.mp hx₀'.1).2]
  have hNr_le : totalRodent (x t) ≤ p.θr ^ α / p.μr ^ α := by
    linarith [totalRodent_le_mittagLeffler_of_abVolterraSolution hp hα0 hα1 hB hu hu_cont hx₀_nn
        hinit hloop_h hloop_r hsol t ht,
      excess_nonpos_of_le hα0 hα1 hB (hp.μr_rpow_pos α) ht.1
        (mem_rodentBoundedRegion_iff.mp hx₀'.2).2]
  have hnn := mem_nonnegRegion_iff.mp (hinv t ht).1
  exact mem_feasibleBoundedRegion_iff.mpr
    ⟨mem_humanBoundedRegion_iff.mpr ⟨hnn.1, hNh_le⟩,
      mem_rodentBoundedRegion_iff.mpr ⟨hnn.2, hNr_le⟩⟩

/-- Asymptotic decay to zero as $t \to \infty$ of the Mittag-Leffler excess human population term
above $\theta_h^\alpha / \mu_h^\alpha$. -/
theorem tendsto_humanExcess_atTop {p : MonkeypoxRates} {α B : ℝ}
    (hp : p.IsPositive) (hα0 : 0 < α) (hα1 : α ≤ 1) (hB : 0 < B) (N₀ : ℝ) :
    Tendsto
      (fun t : ℝ ↦
        (B / ((1 - α) * p.μh ^ α + B)) * (N₀ - p.θh ^ α / p.μh ^ α) *
          Real.mittagLefflerOne α
            (-(α * p.μh ^ α / ((1 - α) * p.μh ^ α + B)) * t ^ α))
      atTop (𝓝 0) :=
  tendsto_excess_atTop_aux hα0 hα1 hB (hp.μh_rpow_pos α) N₀

/-- Asymptotic decay to zero as $t \to \infty$ of the Mittag-Leffler excess rodent population term
above $\theta_r^\alpha / \mu_r^\alpha$. -/
theorem tendsto_rodentExcess_atTop {p : MonkeypoxRates} {α B : ℝ}
    (hp : p.IsPositive) (hα0 : 0 < α) (hα1 : α ≤ 1) (hB : 0 < B) (N₀ : ℝ) :
    Tendsto
      (fun t : ℝ ↦
        (B / ((1 - α) * p.μr ^ α + B)) * (N₀ - p.θr ^ α / p.μr ^ α) *
          Real.mittagLefflerOne α
            (-(α * p.μr ^ α / ((1 - α) * p.μr ^ α + B)) * t ^ α))
      atTop (𝓝 0) :=
  tendsto_excess_atTop_aux hα0 hα1 hB (hp.μr_rpow_pos α) N₀

/-- Convergence of the Mittag-Leffler human population comparison upper bound to the carrying
bound $\theta_h^\alpha / \mu_h^\alpha$ as $t \to \infty$. -/
theorem tendsto_humanMittagLefflerBound_atTop {p : MonkeypoxRates} {α B : ℝ}
    (hp : p.IsPositive) (hα0 : 0 < α) (hα1 : α ≤ 1) (hB : 0 < B) (N₀ : ℝ) :
    Tendsto
      (fun t : ℝ ↦ p.θh ^ α / p.μh ^ α +
        (B / ((1 - α) * p.μh ^ α + B)) * (N₀ - p.θh ^ α / p.μh ^ α) *
          Real.mittagLefflerOne α
            (-(α * p.μh ^ α / ((1 - α) * p.μh ^ α + B)) * t ^ α))
      atTop (𝓝 (p.θh ^ α / p.μh ^ α)) := by
  simpa only [add_zero] using
    tendsto_const_nhds.add (tendsto_humanExcess_atTop hp hα0 hα1 hB N₀)

/-- Convergence of the Mittag-Leffler rodent population comparison upper bound to the carrying
bound $\theta_r^\alpha / \mu_r^\alpha$ as $t \to \infty$. -/
theorem tendsto_rodentMittagLefflerBound_atTop {p : MonkeypoxRates} {α B : ℝ}
    (hp : p.IsPositive) (hα0 : 0 < α) (hα1 : α ≤ 1) (hB : 0 < B) (N₀ : ℝ) :
    Tendsto
      (fun t : ℝ ↦ p.θr ^ α / p.μr ^ α +
        (B / ((1 - α) * p.μr ^ α + B)) * (N₀ - p.θr ^ α / p.μr ^ α) *
          Real.mittagLefflerOne α
            (-(α * p.μr ^ α / ((1 - α) * p.μr ^ α + B)) * t ^ α))
      atTop (𝓝 (p.θr ^ α / p.μr ^ α)) := by
  simpa only [add_zero] using
    tendsto_const_nhds.add (tendsto_rodentExcess_atTop hp hα0 hα1 hB N₀)

/-- Trajectory-level asymptotic human carrying-capacity bound: any global curve $x : [0, \infty) \to
\mathbb{R}^8$ solving the controlled AB Volterra system on every finite horizon $[0, T]$ with
$x_0 \in \Omega$, $x(0) \in \Omega$, and contractive loop-gain bounds enters
$N_h(x(t)) \le \theta_h^\alpha / \mu_h^\alpha + \varepsilon$ for all sufficiently large $t$. -/
theorem asymptotic_totalHuman_le_of_abVolterra_family {p : MonkeypoxRates} {α B : ℝ}
    {u : ℝ → Fin 3 → ℝ} {x₀ : EuclideanSpace ℝ (Fin 8)} {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hp : p.IsPositive) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B)
    (hu : ∀ T ≥ 0, u ∈ admissibleControls T)
    (hu_cont : ContinuousOn u (Ici 0))
    (hx₀ : x₀ ∈ nonnegRegion) (hinit : x 0 ∈ nonnegRegion)
    (hloop_h : ((1 - α) / B) ^ 2 * p.α1 ^ α * p.β2 ^ α <
      (1 + ((1 - α) / B) * k1 p α) *
        (1 + ((1 - α) / B) * (p.μh ^ α + p.δh ^ α + p.γ ^ α)))
    (hloop_r : ((1 - α) / B) ^ 2 * p.α3 ^ α * p.β3 ^ α <
      (1 + ((1 - α) / B) * k4 p α) * (1 + ((1 - α) / B) * k5 p α))
    (hsol : ∀ T ≥ 0, IsControlledABVolterraSolution p α B T u x₀ x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ ≥ 0, ∀ t ≥ T₀,
      x t ∈ nonnegRegion ∧ totalHuman (x t) ≤ p.θh ^ α / p.μh ^ α + ε := by
  have htend := tendsto_humanExcess_atTop hp hα0 hα1.le hB (totalHuman x₀)
  rw [Metric.tendsto_atTop] at htend
  rcases htend ε hε with ⟨M, hM⟩
  refine ⟨max M 0, le_max_right _ _, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_right M 0).trans ht
  have htM : M ≤ t := (le_max_left M 0).trans ht
  have hinv := nonnegRegion_invariant_of_abVolterraSolution hp hα0 hα1 hB (hu t ht0)
    (hu_cont.mono Icc_subset_Ici_self) hx₀ hinit hloop_h hloop_r (hsol t ht0) t ⟨ht0, le_rfl⟩
  have hml := totalHuman_le_mittagLeffler_of_abVolterraSolution hp hα0 hα1 hB (hu t ht0)
    (hu_cont.mono Icc_subset_Ici_self) hx₀ hinit hloop_h hloop_r (hsol t ht0) t ⟨ht0, le_rfl⟩
  have hdist := (hM t htM).le
  rw [Real.dist_eq, sub_zero] at hdist
  exact ⟨hinv.1, hml.trans (by linarith [(abs_le.mp hdist).2])⟩

/-- Trajectory-level asymptotic rodent carrying-capacity bound: any global curve $x : [0, \infty)
\to \mathbb{R}^8$ solving the controlled AB Volterra system on every finite horizon $[0, T]$ with
$x_0 \in \Omega$, $x(0) \in \Omega$, and contractive loop-gain bounds enters
$N_r(x(t)) \le \theta_r^\alpha / \mu_r^\alpha + \varepsilon$ for all sufficiently large $t$. -/
theorem asymptotic_totalRodent_le_of_abVolterra_family {p : MonkeypoxRates} {α B : ℝ}
    {u : ℝ → Fin 3 → ℝ} {x₀ : EuclideanSpace ℝ (Fin 8)} {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hp : p.IsPositive) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B)
    (hu : ∀ T ≥ 0, u ∈ admissibleControls T)
    (hu_cont : ContinuousOn u (Ici 0))
    (hx₀ : x₀ ∈ nonnegRegion) (hinit : x 0 ∈ nonnegRegion)
    (hloop_h : ((1 - α) / B) ^ 2 * p.α1 ^ α * p.β2 ^ α <
      (1 + ((1 - α) / B) * k1 p α) *
        (1 + ((1 - α) / B) * (p.μh ^ α + p.δh ^ α + p.γ ^ α)))
    (hloop_r : ((1 - α) / B) ^ 2 * p.α3 ^ α * p.β3 ^ α <
      (1 + ((1 - α) / B) * k4 p α) * (1 + ((1 - α) / B) * k5 p α))
    (hsol : ∀ T ≥ 0, IsControlledABVolterraSolution p α B T u x₀ x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ ≥ 0, ∀ t ≥ T₀,
      x t ∈ nonnegRegion ∧ totalRodent (x t) ≤ p.θr ^ α / p.μr ^ α + ε := by
  have htend := tendsto_rodentExcess_atTop hp hα0 hα1.le hB (totalRodent x₀)
  rw [Metric.tendsto_atTop] at htend
  rcases htend ε hε with ⟨M, hM⟩
  refine ⟨max M 0, le_max_right _ _, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_right M 0).trans ht
  have htM : M ≤ t := (le_max_left M 0).trans ht
  have hinv := nonnegRegion_invariant_of_abVolterraSolution hp hα0 hα1 hB (hu t ht0)
    (hu_cont.mono Icc_subset_Ici_self) hx₀ hinit hloop_h hloop_r (hsol t ht0) t ⟨ht0, le_rfl⟩
  have hml := totalRodent_le_mittagLeffler_of_abVolterraSolution hp hα0 hα1 hB (hu t ht0)
    (hu_cont.mono Icc_subset_Ici_self) hx₀ hinit hloop_h hloop_r (hsol t ht0) t ⟨ht0, le_rfl⟩
  have hdist := (hM t htM).le
  rw [Real.dist_eq, sub_zero] at hdist
  exact ⟨hinv.1, hml.trans (by linarith [(abs_le.mp hdist).2])⟩

/-- Specialization of asymptotic carrying-capacity boundedness to `IsGlobalABVolterraSolution`
under a constant admissible control $u \in [0, 9/10]^3$: every global trajectory starting in
$\Omega$ on its physical nonnegative initial branch enters the $\varepsilon$-neighborhood of
`feasibleBoundedRegion p α` for all sufficiently large times $t \ge T_0$. -/
theorem asymptotic_feasibleBounded_of_globalABVolterraSolution {p : MonkeypoxRates} {α B : ℝ}
    {u : Fin 3 → ℝ} {x₀ : EuclideanSpace ℝ (Fin 8)} {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hp : p.IsPositive) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B)
    (hu : ∀ k : Fin 3, u k ∈ Icc 0 (9 / 10))
    (hx₀ : x₀ ∈ nonnegRegion) (hinit : x 0 ∈ nonnegRegion)
    (hloop_h : ((1 - α) / B) ^ 2 * p.α1 ^ α * p.β2 ^ α <
      (1 + ((1 - α) / B) * k1 p α) *
        (1 + ((1 - α) / B) * (p.μh ^ α + p.δh ^ α + p.γ ^ α)))
    (hloop_r : ((1 - α) / B) ^ 2 * p.α3 ^ α * p.β3 ^ α <
      (1 + ((1 - α) / B) * k4 p α) * (1 + ((1 - α) / B) * k5 p α))
    (hsol : IsGlobalABVolterraSolution α B (controlledDrift p α u) x₀ x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ ≥ 0, ∀ t ≥ T₀,
      x t ∈ nonnegRegion ∧
        totalHuman (x t) ≤ p.θh ^ α / p.μh ^ α + ε ∧
        totalRodent (x t) ≤ p.θr ^ α / p.μr ^ α + ε := by
  rw [isGlobalABVolterraSolution_iff] at hsol
  have hu_ad : ∀ T ≥ 0, (fun _ : ℝ ↦ u) ∈ admissibleControls T := fun _ _ ↦
    mem_admissibleControls_iff.mpr fun _ _ k ↦ hu k
  have hsol_T : ∀ T ≥ 0, IsControlledABVolterraSolution p α B T (fun _ ↦ u) x₀ x :=
    fun _ _ ↦ isControlledABVolterraSolution_iff.mpr
      ⟨hsol.1.mono Icc_subset_Ici_self, fun t ht ↦ hsol.2 t ht.1⟩
  obtain ⟨T₁, hT₁, hH⟩ := asymptotic_totalHuman_le_of_abVolterra_family hp hα0 hα1 hB hu_ad
    continuousOn_const hx₀ hinit hloop_h hloop_r hsol_T hε
  obtain ⟨T₂, hT₂, hR⟩ := asymptotic_totalRodent_le_of_abVolterra_family hp hα0 hα1 hB hu_ad
    continuousOn_const hx₀ hinit hloop_h hloop_r hsol_T hε
  refine ⟨max T₁ T₂, le_trans hT₁ (le_max_left _ _), fun t ht ↦ ?_⟩
  have h1 := hH t ((le_max_left T₁ T₂).trans ht)
  have h2 := hR t ((le_max_right T₁ T₂).trans ht)
  exact ⟨h1.1, h1.2, h2.2⟩


/-! ### Part 2: Boundary Initial Data Compatibility and Theorem 2 Errata -/

private lemma one_le_gamma_half_fb : (1 : ℝ) ≤ Real.Gamma (1 / 2) := by
  rw [Real.Gamma_one_half_eq]
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  nlinarith [Real.sqrt_nonneg Real.pi, Real.sq_sqrt (by positivity : 0 ≤ Real.pi)]

/-- `section7InitialPoint` lies on the boundary `nonnegRegion \ positiveInteriorRegion` (since
$Q_h(0) = R_h(0) = 0$), so ABC interior-orthant invariance does not apply directly, whereas
`section7_volterra_nonneg_invariant` covers it for continuous AB Volterra solutions. -/
theorem section7InitialPoint_mem_boundary :
    section7InitialPoint ∈ nonnegRegion ∧ section7InitialPoint ∉ positiveInteriorRegion := by
  refine ⟨section7InitialPoint_mem_nonnegRegion, fun hpos ↦ ?_⟩
  rw [mem_positiveInteriorRegion_iff, section7InitialPoint_def, qh_mkCompartments] at hpos
  linarith [hpos.2.2.2.1]

/-- **Theorem 2 overshoot counterexample (`\eqref{eq16}` `.tex:515–525`)**: on `section7Rates`
at $\alpha = 1/2$, $B = 2000$, and $T = 1$, an interior initial point $x_0$ with
$N_h(x_0) > \theta_h^\alpha / \mu_h^\alpha$ admits a continuous `IsControlledABVolterraSolution`
staying in `positiveInteriorRegion` whose trajectory violates `feasibleBoundedRegion` everywhere on
$[0, 1]$. -/
theorem theorem2_overshoot_counterexample :
    ∃ x₀ : EuclideanSpace ℝ (Fin 8), ∃ x : ℝ → EuclideanSpace ℝ (Fin 8),
      x₀ ∈ nonnegRegion ∧
      section7Rates.θh ^ (1 / 2 : ℝ) / section7Rates.μh ^ (1 / 2 : ℝ) < totalHuman x₀ ∧
      IsControlledABVolterraSolution section7Rates (1 / 2) 2000 1 0 x₀ x ∧
      (∀ t ∈ Icc (0 : ℝ) 1, x t ∈ nonnegRegion) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, x t ∉ feasibleBoundedRegion section7Rates (1 / 2) := by
  let x₀ := mkCompartments 10 1 1 1 1 1 1 1
  let m : Fin 8 → ℝ := ![12, 3, 3, 3, 3, 3, 3, 3]
  have hx₀_nn : x₀ ∈ nonnegRegion := by
    rw [mem_nonnegRegion_iff, mem_humanNonnegRegion_iff, mem_rodentNonnegRegion_iff]
    dsimp [x₀]; norm_num
  have hNh₀ : totalHuman x₀ = 14 := by dsimp [x₀]; rw [totalHuman_mkCompartments]; norm_num
  have hcap_le_10 :
      section7Rates.θh ^ (1 / 2 : ℝ) / section7Rates.μh ^ (1 / 2 : ℝ) ≤ 10 := by
    have hp := section7Rates_isPositive
    have hθ : section7Rates.θh ^ (1 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one hp.θh_pos.le (by rw [section7Rates_θh]; norm_num) (by norm_num)
    have hμ : (1 / 10 : ℝ) ≤ section7Rates.μh ^ (1 / 2 : ℝ) := by
      have hsq : (1 / 10 : ℝ) ^ (2 : ℕ) ≤ 2 / 100 := by norm_num
      have hrp := Real.rpow_le_rpow (by positivity) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hlhs : ((1 / 10 : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = 1 / 10 := by norm_num
      rw [hlhs] at hrp; simpa only [section7Rates_μh] using hrp
    calc _ ≤ 1 / (1 / 10) := div_le_div₀ zero_le_one hθ (by norm_num) hμ
      _ = 10 := by norm_num
  have hcap_lt :
      section7Rates.θh ^ (1 / 2 : ℝ) / section7Rates.μh ^ (1 / 2 : ℝ) < totalHuman x₀ := by
    linarith
  have hx₀_eq : ∀ i : Fin 8, x₀ i = if i = 0 then 10 else 1 := fun i ↦ by
    fin_cases i <;> simp [x₀, mkCompartments_def]
  have hx₀_r : ∀ i : Fin 8, (1 / 2 : ℝ) ≤ x₀ i := fun i ↦ by
    rw [hx₀_eq i]; split_ifs <;> norm_num
  have hm_r : ∀ i : Fin 8, x₀ i + (1 / 2 : ℝ) ≤ m i := fun i ↦ by
    rw [hx₀_eq i]; fin_cases i <;> (dsimp [m]; norm_num)
  have hball : ∀ X ∈ Metric.closedBall (TrajectorySpace.const 1 x₀) (1 / 2),
      ∀ t ∈ Icc (0 : ℝ) 1, TrajectorySpace.toStatePath 1 X t ∈ CylinderSet m 12 2 :=
    fun X hX t ht ↦ closedBall_const_subset_cylinderSet hx₀_r
      (by rw [hNh₀]; norm_num) (by dsimp [x₀]; rw [totalRodent_mkCompartments]; norm_num) hm_r hX ht
  have hp_pos := section7Rates_isPositive
  have hK_le : (1 - (1 / 2 : ℝ)) / 2000 + (1 : ℝ) ^ (1 / 2 : ℝ) / (2000 * Real.Gamma (1 / 2)) ≤
      3 / 4000 := by
    rw [Real.one_rpow]
    have hd : (1 : ℝ) / (2000 * Real.Gamma (1 / 2)) ≤ 1 / 2000 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith [one_le_gamma_half_fb])
    linarith
  have hdrift_bd : ∀ x ∈ CylinderSet m 12 2, ∀ i : Fin 8,
      |controlledDrift section7Rates (1 / 2) 0 x i| ≤ 80 := fun x hx i ↦ by
    rcases mem_cylinderSet_iff.mp hx with ⟨hnn_x, hNh, hNr, hmc⟩
    have h0 := mem_nonnegRegion_iff_forall.mp hnn_x
    have hrp :
        section7Rates.θh ^ (1 / 2 : ℝ) ≤ 1 ∧ section7Rates.θr ^ (1 / 2 : ℝ) ≤ 1 ∧
        section7Rates.β1 ^ (1 / 2 : ℝ) ≤ 1 ∧ section7Rates.β2 ^ (1 / 2 : ℝ) ≤ 3 ∧
        section7Rates.β3 ^ (1 / 2 : ℝ) ≤ 3 ∧ section7Rates.α1 ^ (1 / 2 : ℝ) ≤ 1 ∧
        section7Rates.α2 ^ (1 / 2 : ℝ) ≤ 3 ∧ section7Rates.α3 ^ (1 / 2 : ℝ) ≤ 1 ∧
        section7Rates.φ ^ (1 / 2 : ℝ) ≤ 3 ∧ section7Rates.τ ^ (1 / 2 : ℝ) ≤ 1 ∧
        section7Rates.γ ^ (1 / 2 : ℝ) ≤ 1 ∧ section7Rates.μh ^ (1 / 2 : ℝ) ≤ 1 ∧
        section7Rates.μr ^ (1 / 2 : ℝ) ≤ 3 ∧ section7Rates.δh ^ (1 / 2 : ℝ) ≤ 1 ∧
        section7Rates.δr ^ (1 / 2 : ℝ) ≤ 1 := by
      have rp1 : ∀ {c : ℝ}, 0 ≤ c → c ≤ 1 → c ^ (1 / 2 : ℝ) ≤ 1 := fun hc0 hc1 ↦
        Real.rpow_le_one hc0 hc1 (by norm_num)
      have rp3 : ∀ {c : ℝ}, 0 ≤ c → c ≤ 9 → c ^ (1 / 2 : ℝ) ≤ 3 := fun hc0 hc9 ↦
        (Real.rpow_le_rpow hc0 hc9 (by norm_num)).trans_eq
          (by rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast 3 2,
            ← Real.rpow_mul (by norm_num)]; norm_num)
      exact ⟨rp1 hp_pos.θh_pos.le (by rw [section7Rates_θh]; norm_num),
        rp1 hp_pos.θr_pos.le (by rw [section7Rates_θr]; norm_num),
        rp1 hp_pos.β1_pos.le (by rw [section7Rates_β1]; norm_num),
        rp3 hp_pos.β2_pos.le (by rw [section7Rates_β2]),
        rp3 hp_pos.β3_pos.le (by rw [section7Rates_β3]; norm_num),
        rp1 hp_pos.α1_pos.le (by rw [section7Rates_α1]; norm_num),
        rp3 hp_pos.α2_pos.le (by rw [section7Rates_α2]; norm_num),
        rp1 hp_pos.α3_pos.le (by rw [section7Rates_α3]; norm_num),
        rp3 hp_pos.φ_pos.le (by rw [section7Rates_φ]; norm_num),
        rp1 hp_pos.τ_pos.le (by rw [section7Rates_τ]; norm_num),
        rp1 hp_pos.γ_pos.le (by rw [section7Rates_γ]; norm_num),
        rp1 hp_pos.μh_pos.le (by rw [section7Rates_μh]; norm_num),
        rp3 hp_pos.μr_pos.le (by rw [section7Rates_μr]; norm_num),
        rp1 hp_pos.δh_pos.le (by rw [section7Rates_δh]; norm_num),
        rp1 hp_pos.δr_pos.le (by rw [section7Rates_δr]; norm_num)⟩
    rcases hrp with ⟨hθh, hθr, hβ1, hβ2, hβ3, hα1, hα2, hα3, hφ, hτ, hγ, hμh, hμr, hδh, hδr⟩
    have hm2 : m 2 = 3 := rfl; have hm7 : m 7 = 3 := rfl
    have hm0 : m 0 = 12 := rfl; have hm1 : m 1 = 3 := rfl; have hm3 : m 3 = 3 := rfl
    have hm4 : m 4 = 3 := rfl; have hm5 : m 5 = 3 := rfl; have hm6 : m 6 = 3 := rfl
    have hx0 := hmc 0; rw [hm0] at hx0; have hx1 := hmc 1; rw [hm1] at hx1
    have hx2 := hmc 2; rw [hm2] at hx2; have hx3 := hmc 3; rw [hm3] at hx3
    have hx4 := hmc 4; rw [hm4] at hx4; have hx5 := hmc 5; rw [hm5] at hx5
    have hx6 := hmc 6; rw [hm6] at hx6; have hx7 := hmc 7; rw [hm7] at hx7
    have hb1x : 0 ≤ section7Rates.β1 ^ (1 / 2 : ℝ) * x 7 ∧
        section7Rates.β1 ^ (1 / 2 : ℝ) * x 7 ≤ 1 * 3 :=
      ⟨mul_nonneg (hp_pos.β1_rpow_pos _).le (h0 7),
        mul_le_mul hβ1 hx7 (h0 7) (by norm_num)⟩
    have hb2x : 0 ≤ section7Rates.β2 ^ (1 / 2 : ℝ) * x 2 ∧
        section7Rates.β2 ^ (1 / 2 : ℝ) * x 2 ≤ 3 * 3 :=
      ⟨mul_nonneg (hp_pos.β2_rpow_pos _).le (h0 2),
        mul_le_mul hβ2 hx2 (h0 2) (by norm_num)⟩
    have hΛh : 0 ≤ (section7Rates.β1 ^ (1 / 2 : ℝ) * x 7 +
        section7Rates.β2 ^ (1 / 2 : ℝ) * x 2) * x 0 / totalHuman x ∧
        (section7Rates.β1 ^ (1 / 2 : ℝ) * x 7 +
          section7Rates.β2 ^ (1 / 2 : ℝ) * x 2) * x 0 / totalHuman x ≤ 12 := by
      refine ⟨div_nonneg (mul_nonneg (by linarith [hb1x.1, hb2x.1]) (h0 0)) (by linarith), ?_⟩
      have hq : x 0 / totalHuman x ≤ 1 := (div_le_one (by linarith)).mpr
        (by have c1 := h0 1; have c2 := h0 2; have c3 := h0 3; have c4 := h0 4
            rw [totalHuman_apply, sh_apply, eh_apply, ih_apply, qh_apply, rh_apply]; linarith)
      rw [mul_div_assoc]
      exact (mul_le_mul (by linarith [hb1x.2, hb2x.2] : _ ≤ (12 : ℝ)) hq
        (div_nonneg (h0 0) (by linarith)) (by norm_num)).trans_eq (mul_one _)
    have hb3x : 0 ≤ section7Rates.β3 ^ (1 / 2 : ℝ) * x 7 ∧
        section7Rates.β3 ^ (1 / 2 : ℝ) * x 7 ≤ 3 * 3 :=
      ⟨mul_nonneg (hp_pos.β3_rpow_pos _).le (h0 7),
        mul_le_mul hβ3 hx7 (h0 7) (by norm_num)⟩
    have hΛr : 0 ≤ section7Rates.β3 ^ (1 / 2 : ℝ) * x 5 * x 7 / totalRodent x ∧
        section7Rates.β3 ^ (1 / 2 : ℝ) * x 5 * x 7 / totalRodent x ≤ 9 := by
      refine ⟨div_nonneg (mul_nonneg (mul_nonneg (hp_pos.β3_rpow_pos _).le (h0 5)) (h0 7))
        (by linarith), ?_⟩
      have hq : x 5 / totalRodent x ≤ 1 := (div_le_one (by linarith)).mpr
        (by have c6 := h0 6; have c7 := h0 7
            rw [totalRodent_apply, sr_apply, er_apply, ir_apply]; linarith)
      rw [show section7Rates.β3 ^ (1 / 2 : ℝ) * x 5 * x 7 / totalRodent x =
          (section7Rates.β3 ^ (1 / 2 : ℝ) * x 7) * (x 5 / totalRodent x) by ring]
      exact ((mul_le_mul hb3x.2 hq (div_nonneg (h0 5) (by linarith)) (by norm_num)).trans
        (by norm_num : (3 : ℝ) * 3 * 1 ≤ 9))
    have hu0 : (0 : Fin 3 → ℝ) 0 = 0 := rfl; have hu1 : (0 : Fin 3 → ℝ) 1 = 0 := rfl
    have hu2 : (0 : Fin 3 → ℝ) 2 = 0 := rfl
    have mcb : ∀ {a b A : ℝ}, 0 ≤ a → a ≤ A → 0 ≤ b → b ≤ 3 → 0 ≤ a * b ∧ a * b ≤ A * 3 :=
      fun ha0 ha hb0 hb ↦ ⟨mul_nonneg ha0 hb0, mul_le_mul ha hb hb0 (ha0.trans ha)⟩
    have fin8_m : ∀ {P : Fin 8 → Prop},
        P 0 → P 1 → P 2 → P 3 → P 4 → P 5 → P 6 → P 7 → ∀ j : Fin 8, P j :=
      fun h0 h1 h2 h3 h4 h5 h6 h7 j ↦ match j with
        | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3 | 4 => h4 | 5 => h5 | 6 => h6 | 7 => h7
    revert i; refine fin8_m ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have b := mcb (hp_pos.φ_rpow_pos _).le hφ (h0 3) hx3
      have c := hp_pos.θh_rpow_pos (1 / 2)
      rw [← sh_apply, sh_controlledDrift, sh_apply, qh_apply, ih_apply, ir_apply, hu0, zero_mul,
        sub_zero, abs_le]
      have hμh0 : 0 ≤ section7Rates.μh ^ (1 / 2 : ℝ) * x 0 :=
        mul_nonneg (hp_pos.μh_rpow_pos _).le (h0 0)
      have hμh12 : section7Rates.μh ^ (1 / 2 : ℝ) * x 0 ≤ 12 :=
        (mul_le_mul hμh hx0 (h0 0) (by norm_num)).trans (by norm_num)
      constructor <;> linarith only [c, hθh, hΛh.1, hΛh.2, hμh0, hμh12, b.1, b.2]
    · have s0 : 0 ≤ section7Rates.α1 ^ (1 / 2 : ℝ) + section7Rates.α2 ^ (1 / 2 : ℝ) +
          section7Rates.μh ^ (1 / 2 : ℝ) := by
        have x1 := (hp_pos.α1_rpow_pos (1 / 2)).le; have x2 := (hp_pos.α2_rpow_pos (1 / 2)).le
        have x3 := (hp_pos.μh_rpow_pos (1 / 2)).le; linarith only [x1, x2, x3]
      have a := mcb (A := 5) s0 (by linarith only [hα1, hα2, hμh]) (h0 1) hx1
      rw [← eh_apply, eh_controlledDrift, sh_apply, eh_apply, ih_apply, ir_apply, abs_le]
      constructor <;> linarith only [hΛh.1, hΛh.2, a.1, a.2]
    · have a := mcb (hp_pos.α1_rpow_pos _).le hα1 (h0 1) hx1
      have s0 : 0 ≤ section7Rates.μh ^ (1 / 2 : ℝ) + section7Rates.δh ^ (1 / 2 : ℝ) +
          section7Rates.γ ^ (1 / 2 : ℝ) := by
        have x1 := (hp_pos.μh_rpow_pos (1 / 2)).le; have x2 := (hp_pos.δh_rpow_pos (1 / 2)).le
        have x3 := (hp_pos.γ_rpow_pos (1 / 2)).le; linarith only [x1, x2, x3]
      have b := mcb (A := 3) s0 (by linarith only [hμh, hδh, hγ]) (h0 2) hx2
      rw [← ih_apply, ih_controlledDrift, eh_apply, ih_apply, hu1, hu2, zero_mul, sub_zero,
        sub_zero, abs_le]
      constructor <;> linarith only [a.1, a.2, b.1, b.2]
    · have a := mcb (hp_pos.α2_rpow_pos _).le hα2 (h0 1) hx1
      have s0 : 0 ≤ section7Rates.φ ^ (1 / 2 : ℝ) + section7Rates.τ ^ (1 / 2 : ℝ) +
          section7Rates.μh ^ (1 / 2 : ℝ) + section7Rates.δh ^ (1 / 2 : ℝ) := by
        have x1 := (hp_pos.φ_rpow_pos (1 / 2)).le; have x2 := (hp_pos.τ_rpow_pos (1 / 2)).le
        have x3 := (hp_pos.μh_rpow_pos (1 / 2)).le; have x4 := (hp_pos.δh_rpow_pos (1 / 2)).le
        linarith only [x1, x2, x3, x4]
      have b := mcb (A := 6) s0 (by linarith only [hφ, hτ, hμh, hδh]) (h0 3) hx3
      rw [← qh_apply, qh_controlledDrift, eh_apply, qh_apply, hu2, zero_mul, add_zero, abs_le]
      constructor <;> linarith only [a.1, a.2, b.1, b.2]
    · have a := mcb (hp_pos.γ_rpow_pos _).le hγ (h0 2) hx2
      have b := mcb (hp_pos.τ_rpow_pos _).le hτ (h0 3) hx3
      have c := mcb (hp_pos.μh_rpow_pos _).le hμh (h0 4) hx4
      rw [← rh_apply, rh_controlledDrift, ih_apply, qh_apply, rh_apply, hu0, hu1, zero_mul,
        zero_mul, add_zero, add_zero, abs_le]
      constructor <;> linarith only [a.1, a.2, b.1, b.2, c.1, c.2]
    · have a := mcb (hp_pos.μr_rpow_pos _).le hμr (h0 5) hx5
      have c := hp_pos.θr_rpow_pos (1 / 2)
      rw [← sr_apply, sr_controlledDrift, sr_apply, ir_apply, abs_le]
      constructor <;> linarith only [c, hθr, hΛr.1, hΛr.2, a.1, a.2]
    · have s0 : 0 ≤ section7Rates.μr ^ (1 / 2 : ℝ) + section7Rates.α3 ^ (1 / 2 : ℝ) := by
        have x1 := (hp_pos.μr_rpow_pos (1 / 2)).le; have x2 := (hp_pos.α3_rpow_pos (1 / 2)).le
        linarith only [x1, x2]
      have a := mcb (A := 4) s0 (by linarith only [hμr, hα3]) (h0 6) hx6
      rw [← er_apply, er_controlledDrift, sr_apply, er_apply, ir_apply, abs_le]
      constructor <;> linarith only [hΛr.1, hΛr.2, a.1, a.2]
    · have a := mcb (hp_pos.α3_rpow_pos _).le hα3 (h0 6) hx6
      have s0 : 0 ≤ section7Rates.μr ^ (1 / 2 : ℝ) + section7Rates.δr ^ (1 / 2 : ℝ) := by
        have x1 := (hp_pos.μr_rpow_pos (1 / 2)).le; have x2 := (hp_pos.δr_rpow_pos (1 / 2)).le
        linarith only [x1, x2]
      have b := mcb (A := 4) s0 (by linarith only [hμr, hδr]) (h0 7) hx7
      rw [← ir_apply, ir_controlledDrift, er_apply, ir_apply, abs_le]
      constructor <;> linarith only [a.1, a.2, b.1, b.2]
  have hcoup_le : ∀ j : Fin 8, coupledLipschitzConst section7Rates (1 / 2) m 12 2 0 j ≤ 40 :=
    fun j ↦ by
    have rp1 : ∀ {c : ℝ}, 0 ≤ c → c ≤ 1 → c ^ (1 / 2 : ℝ) ≤ 1 := fun hc0 hc1 ↦
      Real.rpow_le_one hc0 hc1 (by norm_num)
    have rp3 : ∀ {c : ℝ}, 0 ≤ c → c ≤ 9 → c ^ (1 / 2 : ℝ) ≤ 3 := fun hc0 hc9 ↦
      (Real.rpow_le_rpow hc0 hc9 (by norm_num)).trans_eq
        (by rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast 3 2,
          ← Real.rpow_mul (by norm_num)]; norm_num)
    have hβ1 := rp1 hp_pos.β1_pos.le (by rw [section7Rates_β1]; norm_num)
    have hβ2 := rp3 hp_pos.β2_pos.le (by rw [section7Rates_β2])
    have hβ3 := rp3 hp_pos.β3_pos.le (by rw [section7Rates_β3]; norm_num)
    have hα1 := rp1 hp_pos.α1_pos.le (by rw [section7Rates_α1]; norm_num)
    have hα2 := rp3 hp_pos.α2_pos.le (by rw [section7Rates_α2]; norm_num)
    have hα3 := rp1 hp_pos.α3_pos.le (by rw [section7Rates_α3]; norm_num)
    have hφ := rp3 hp_pos.φ_pos.le (by rw [section7Rates_φ]; norm_num)
    have hτ := rp1 hp_pos.τ_pos.le (by rw [section7Rates_τ]; norm_num)
    have hγ := rp1 hp_pos.γ_pos.le (by rw [section7Rates_γ]; norm_num)
    have hμh := rp1 hp_pos.μh_pos.le (by rw [section7Rates_μh]; norm_num)
    have hμr := rp3 hp_pos.μr_pos.le (by rw [section7Rates_μr]; norm_num)
    have hδh := rp1 hp_pos.δh_pos.le (by rw [section7Rates_δh]; norm_num)
    have hδr := rp1 hp_pos.δr_pos.le (by rw [section7Rates_δr]; norm_num)
    have hHm_le : (section7Rates.β1 ^ (1 / 2 : ℝ) * m 7 +
        section7Rates.β2 ^ (1 / 2 : ℝ) * m 2) / 12 ≤ 1 := by
      have hm2 : m 2 = 3 := rfl; have hm7 : m 7 = 3 := rfl; rw [hm2, hm7]
      linarith [hp_pos.β1_rpow_pos (1 / 2), hp_pos.β2_rpow_pos (1 / 2)]
    have hRm_le : section7Rates.β3 ^ (1 / 2 : ℝ) * m 7 / 2 ≤ 9 / 2 := by
      have hm7 : m 7 = 3 := rfl; rw [hm7]; linarith [hp_pos.β3_rpow_pos (1 / 2)]
    have hu0 : (0 : Fin 3 → ℝ) 0 = 0 := rfl; have hu1 : (0 : Fin 3 → ℝ) 1 = 0 := rfl
    have hu2 : (0 : Fin 3 → ℝ) 2 = 0 := rfl
    have fin8_m : ∀ {P : Fin 8 → Prop},
        P 0 → P 1 → P 2 → P 3 → P 4 → P 5 → P 6 → P 7 → ∀ j : Fin 8, P j :=
      fun h0 h1 h2 h3 h4 h5 h6 h7 j ↦ match j with
        | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3 | 4 => h4 | 5 => h5 | 6 => h6 | 7 => h7
    revert j; refine fin8_m ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      rw [coupledLipschitzConst_def]
    · linarith only [hHm_le, hμh, hu0]
    · linarith only [hHm_le, hα1, hα2, hμh]
    · linarith only [hHm_le, hβ2, hμh, hδh, hγ, hu1, hu2]
    · linarith only [hHm_le, hφ, hτ, hμh, hδh]
    · linarith only [hHm_le, hμh]
    · linarith only [hRm_le, hμr]
    · linarith only [hRm_le, hμr, hα3]
    · linarith only [hβ1, hRm_le, hβ3, hμr, hδr]
  have hsum80 : (∑ _ : Fin 8, (80 : ℝ)) = 640 := by norm_num
  obtain ⟨Xstar, _, hx_sol, hx_cyl, -, -, -, -⟩ :=
    exists_controlledABVolterraSolution_on_ball (B := 2000) (gMax := fun _ ↦ 80) (Lmax := 40)
      (uMax := 0) hp_pos.isNonneg (by norm_num) (by norm_num) (by norm_num) zero_le_one
      (by norm_num) (by norm_num) (by norm_num) continuousOn_const (fun _ _ _ ↦ ⟨le_rfl, le_rfl⟩)
      hball (fun _ ↦ by norm_num) (fun _ _ x hx i ↦ hdrift_bd x hx i)
      (by rw [hsum80]; linarith only [hK_le])
      (by norm_num) hcoup_le (by linarith only [hK_le])
  refine ⟨x₀, TrajectorySpace.toStatePath 1 Xstar, hx₀_nn, hcap_lt, hx_sol,
    fun t ht ↦ (mem_cylinderSet_iff.mp (hx_cyl t ht)).1, fun t ht hfb ↦ ?_⟩
  have hNh_ge : 12 ≤ totalHuman (TrajectorySpace.toStatePath 1 Xstar t) :=
    (mem_cylinderSet_iff.mp (hx_cyl t ht)).2.1
  have hNh_le : totalHuman (TrajectorySpace.toStatePath 1 Xstar t) ≤
      section7Rates.θh ^ (1 / 2 : ℝ) / section7Rates.μh ^ (1 / 2 : ℝ) :=
    (mem_humanBoundedRegion_iff.mp (mem_feasibleBoundedRegion_iff.mp hfb).1).2
  linarith [hcap_le_10]

/-- **Theorem 2 literal `.tex:511–512` misplaced `(1 - α)` factor counterexample**: factoring
`(1 - α)` outside `B * N₀` yields `((1 - α) * (θ + B * N₀)) / ((1 - α) * μ + B)`, which at
$t = 0$ is strictly less than $N_0$ even at the carrying equilibrium
$\alpha = 1/2, B = 1, \theta = 1, \mu = 1, N_0 = 1$. -/
theorem literalTheorem2_initial_bound_counterexample :
    let α : ℝ := 1 / 2
    let θ : ℝ := 1
    let μ : ℝ := 1
    let B : ℝ := 1
    let N₀ : ℝ := θ ^ α / μ ^ α
    ((1 - α) * (θ ^ α + B * N₀)) / ((1 - α) * μ ^ α + B) < N₀ := by
  intro α θ μ B N₀
  dsimp [N₀, α, θ, μ, B]
  norm_num


end Papers.arxiv_2602_13208
