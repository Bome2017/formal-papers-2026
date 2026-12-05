module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Hofgard, Asaf Cohen, Mathieu
   Laurière, "Operator Learning for Families of Finite-State Mean-Field Games",
   arXiv:2602.13169 (v1), https://arxiv.org/abs/2602.13169v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13169.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Finite-State MFG A Priori Bounds, Standing Regularity, and Envelope Identity

This module continues `Papers.arxiv_2602_13169.Defs`, establishing the universal a priori value
and discrete-gradient bounds, Lasry–Lions monotonicity and standing regularity predicates, the
Gomes–Mohr–Souza envelope identity and concavity Taylor bound, parametrized terminal-cost MFG
families, and the time grid definitions continued in `Papers.arxiv_2602_13169.DiscretePicard`.

## Main declarations

- `Papers.arxiv_2602_13169.FiniteStateMFG.aprioriBoundAt`,
  `Papers.arxiv_2602_13169.FiniteStateMFG.abs_val_le_aprioriBoundAt`,
  `Papers.arxiv_2602_13169.FiniteStateMFG.oscBoundAt`:
  explicit universal a priori value and discrete-gradient supremum/oscillation bounds.
- `Papers.arxiv_2602_13169.IsLasryLionsMonotone`, `Papers.arxiv_2602_13169.openGradBox`,
  `Papers.arxiv_2602_13169.closedGradBox`, `Papers.arxiv_2602_13169.IsRegularMFG`,
  `Papers.arxiv_2602_13169.FiniteStateMFG.isRegularMFG_of_global_hamiltonian`,
  `Papers.arxiv_2602_13169.ParametricMFGFamily`, `Papers.arxiv_2602_13169.IsParametricRegular`:
  standing regularity and Lasry–Lions monotonicity predicates, proof of the Gomes–Mohr–Souza
  envelope identity `fderiv ℝ (M.hamiltonian x) p v = ⟪M.rateSelector x p, v⟫`, Lipschitz
  regularity of `M.rateSelector`, strong-concavity Taylor bound, and parametrized terminal-cost
  MFG families.
- `Papers.arxiv_2602_13169.discreteTimeGrid`, `Papers.arxiv_2602_13169.discreteStepSize`:
  uniform time discretization grid and step size on `[0, T]`.

## Source correspondence

- Section 2.1 & Appendix B:
  - Equation (2.5), Assumption 2.1,
    and Assumptions B.2–B.3:
    `IsLasryLionsMonotone`, `IsRegularMFG`,
    `FiniteStateMFG.isRegularMFG_of_global_hamiltonian`,
    `FiniteStateMFG.abs_val_le_aprioriBoundAt`.
  - Envelope identity and concavity bound:
    `FiniteStateMFG.fderiv_hamiltonian_apply_eq_inner`,
    `FiniteStateMFG.lipschitzOnWith_rateSelector_of_isRegular`,
    `FiniteStateMFG.hamiltonian_sub_inner_rateSelector_le`.
- Section 2.2, Assumption 2.2:
  `ParametricMFGFamily`, `IsParametricRegular`.
- Section 3 & Appendix D:
  `discreteTimeGrid`, `discreteStepSize`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for global scope notes.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Real Set
open scoped NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2602_13169

/-- Explicit universal a priori supremum bound `M_u(r₀)` on value functions of
`IsMFGSystemSolutionOn` using the comparison constant rate vector `constRateVec x r₀` for any
`r₀ ∈ M.rateSet`. -/
noncomputable def FiniteStateMFG.aprioriBoundAt {d : ℕ} (M : FiniteStateMFG d) (r₀ : ℝ) : ℝ :=
  let gAbsMax := ⨆ x : Fin d, ⨆ η : ProbSimplex d,
    |M.terminalCost x (η : EuclideanSpace ℝ (Fin d))|
  let fConstAbsMax := ⨆ x : Fin d, |M.runningActionCost x (constRateVec x r₀)|
  let fMax := ⨆ x : Fin d,
    sSup ((fun a ↦ |M.runningActionCost x a|) '' AdmissibleRateVec M.rateSet x)
  let FAbsMax := ⨆ x : Fin d, ⨆ η : ProbSimplex d,
    |M.runningMeanFieldCost x (η : EuclideanSpace ℝ (Fin d))|
  gAbsMax + max M.horizon 0 * (max fConstAbsMax fMax + FAbsMax)

private theorem exists_lt_of_right_slope_neg {t₀ T τstar : ℝ} {φ : ℝ → ℝ} {dφ : ℝ}
    (hτ : τstar ∈ Icc t₀ T) (hlt : τstar < T)
    (hd : HasDerivWithinAt φ dφ (Icc t₀ T) τstar) (hd_neg : dφ < 0) :
    ∃ τ₁ ∈ Icc t₀ T, φ τ₁ < φ τstar := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hd
  have hslope := hd.eventually (gt_mem_nhds hd_neg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hslope
  obtain ⟨r, hr, hball⟩ := hslope
  let τ₁ := min T (τstar + r / 2)
  have hτ₁_gt : τstar < τ₁ := lt_min hlt (by linarith)
  have hτ₁_mem : τ₁ ∈ Icc t₀ T := ⟨hτ.1.trans hτ₁_gt.le, min_le_left _ _⟩
  have hdist : dist τ₁ τstar < r := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hτ₁_gt)]
    linarith [min_le_right T (τstar + r / 2)]
  have hval := hball hdist ⟨hτ₁_mem, hτ₁_gt.ne'⟩
  rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hτ₁_gt), zero_mul, sub_lt_zero] at hval
  exact ⟨τ₁, hτ₁_mem, hval⟩

private theorem continuousOn_grid_prod {d : ℕ} {t₀ T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : ContinuousOn u (Icc t₀ T)) (ψ : ℝ → ℝ) (hψ : Continuous ψ) :
    Continuous (fun p : (Icc t₀ T) × Fin d ↦ (u p.1.1).ofLp p.2 - ψ p.1.1) := by
  have h1 : Continuous (fun p : (Icc t₀ T) × Fin d ↦ (u p.1.1).ofLp p.2) := by
    rw [continuous_iff_continuousAt]
    intro ⟨⟨τ, hτ⟩, y⟩
    have hcomp : ContinuousOn (fun t : ℝ ↦ (u t).ofLp y) (Icc t₀ T) :=
      (EuclideanSpace.proj y).continuous.comp_continuousOn hu
    have hsub : Continuous (fun q : Icc t₀ T ↦ (u q.1).ofLp y) :=
      continuousOn_iff_continuous_domRestrict.mp hcomp
    have hprod : ContinuousAt (fun p : (Icc t₀ T) × Fin d ↦ (u p.1.1).ofLp y) (⟨τ, hτ⟩, y) :=
      hsub.continuousAt.comp continuousAt_fst
    refine hprod.congr ?_
    have hev : ∀ᶠ p : (Icc t₀ T) × Fin d in 𝓝 (⟨τ, hτ⟩, y), p.2 = y := by
      rw [nhds_prod_eq]
      have hy_ev : ∀ᶠ z : Fin d in 𝓝 y, z = y :=
        mem_nhds_iff.mpr ⟨{y}, fun _ h ↦ h, isOpen_discrete _, mem_singleton y⟩
      exact hy_ev.prod_inr (𝓝 (⟨τ, hτ⟩ : Icc t₀ T))
    filter_upwards [hev] with p hp
    rw [hp]
  exact h1.sub (hψ.comp (continuous_subtype_val.comp continuous_fst))

/-- Universal a priori value bound `|(u t).ofLp x| ≤ M.aprioriBoundAt r₀` for any solution
`(u, μ)` of `IsMFGSystemSolutionOn M t₀ η u μ` with `0 ≤ t₀`, `r₀ ∈ M.rateSet`, `M.rateSet ⊆ Ici 0`,
compact `M.rateSet`, and continuous costs. -/
theorem FiniteStateMFG.abs_val_le_aprioriBoundAt {d : ℕ} (M : FiniteStateMFG d) [NeZero d]
    {r₀ : ℝ} (hr₀ : r₀ ∈ M.rateSet) (hA_comp : IsCompact M.rateSet)
    (hA_nonneg : M.rateSet ⊆ Ici 0)
    (hf_cont : ∀ x : Fin d, ContinuousOn (M.runningActionCost x) (AdmissibleRateVec M.rateSet x))
    (hF_cont : ∀ x : Fin d, ContinuousOn (M.runningMeanFieldCost x) (probSimplexSet d))
    (hg_cont : ∀ x : Fin d, ContinuousOn (M.terminalCost x) (probSimplexSet d))
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {η : ProbSimplex d} {u μ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsMFGSystemSolutionOn M t₀ η u μ) {t : ℝ} (ht : t ∈ Icc t₀ M.horizon) (x : Fin d) :
    |(u t).ofLp x| ≤ M.aprioriBoundAt r₀ := by
  obtain ⟨hT, hu_cont, _, hμ_simp, _, hu_T, hu_deriv, _⟩ := hsol
  have hT_nonneg : 0 ≤ M.horizon := ht₀.trans hT
  have hA_ne : M.rateSet.Nonempty := ⟨r₀, hr₀⟩
  let gAbsMax := ⨆ y : Fin d, ⨆ ν : ProbSimplex d,
    |M.terminalCost y (ν : EuclideanSpace ℝ (Fin d))|
  let fConstAbsMax := ⨆ y : Fin d, |M.runningActionCost y (constRateVec y r₀)|
  let fMax := ⨆ y : Fin d,
    sSup ((fun a ↦ |M.runningActionCost y a|) '' AdmissibleRateVec M.rateSet y)
  let FAbsMax := ⨆ y : Fin d, ⨆ ν : ProbSimplex d,
    |M.runningMeanFieldCost y (ν : EuclideanSpace ℝ (Fin d))|
  have hbdd_g_inner : ∀ y : Fin d, BddAbove
      (range fun ν : ProbSimplex d ↦ |M.terminalCost y (ν : EuclideanSpace ℝ (Fin d))|) := fun y ↦
    (isCompact_univ.image (((hg_cont y).comp_continuous continuous_subtype_val
      (fun ν ↦ ν.2)).abs)).bddAbove.mono (by rintro _ ⟨ν, rfl⟩; exact ⟨ν, mem_univ ν, rfl⟩)
  have hg_le : ∀ y : Fin d, ∀ ν : ProbSimplex d,
      |M.terminalCost y (ν : EuclideanSpace ℝ (Fin d))| ≤ gAbsMax := fun y ν ↦
    (le_ciSup (hbdd_g_inner y) ν).trans (le_ciSup (Finite.bddAbove_range (fun y : Fin d ↦
      ⨆ ν : ProbSimplex d, |M.terminalCost y (ν : EuclideanSpace ℝ (Fin d))|)) y)
  have hbdd_F_inner : ∀ y : Fin d, BddAbove (range fun ν : ProbSimplex d ↦
      |M.runningMeanFieldCost y (ν : EuclideanSpace ℝ (Fin d))|) := fun y ↦
    (isCompact_univ.image (((hF_cont y).comp_continuous continuous_subtype_val
      (fun ν ↦ ν.2)).abs)).bddAbove.mono (by rintro _ ⟨ν, rfl⟩; exact ⟨ν, mem_univ ν, rfl⟩)
  have hF_le : ∀ y : Fin d, ∀ ν : ProbSimplex d,
      |M.runningMeanFieldCost y (ν : EuclideanSpace ℝ (Fin d))| ≤ FAbsMax := fun y ν ↦
    (le_ciSup (hbdd_F_inner y) ν).trans (le_ciSup (Finite.bddAbove_range (fun y : Fin d ↦
      ⨆ ν : ProbSimplex d, |M.runningMeanFieldCost y (ν : EuclideanSpace ℝ (Fin d))|)) y)
  have hfConst_le : ∀ y : Fin d, |M.runningActionCost y (constRateVec y r₀)| ≤ fConstAbsMax :=
    fun y ↦ le_ciSup (Finite.bddAbove_range (fun y : Fin d ↦
      |M.runningActionCost y (constRateVec y r₀)|)) y
  have hf_le : ∀ y : Fin d, ∀ a ∈ AdmissibleRateVec M.rateSet y,
      |M.runningActionCost y a| ≤ fMax := fun y a ha ↦ by
    have hbdd_y :
        BddAbove ((fun b ↦ |M.runningActionCost y b|) '' AdmissibleRateVec M.rateSet y) :=
      ((isCompact_admissibleRateVec hA_comp y).image_of_continuousOn (hf_cont y).abs).bddAbove
    exact (le_csSup hbdd_y ⟨a, ha, rfl⟩).trans (le_ciSup (Finite.bddAbove_range (fun y : Fin d ↦
      sSup ((fun a ↦ |M.runningActionCost y a|) '' AdmissibleRateVec M.rateSet y))) y)
  let B : ℝ := max fConstAbsMax fMax + FAbsMax
  have hcompact_Icc : CompactSpace (Icc t₀ M.horizon) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hne_prod : Nonempty (Icc t₀ M.horizon × Fin d) := ⟨(⟨t₀, ⟨le_rfl, hT⟩⟩, x)⟩
  have hlower : ∀ s ∈ Icc t₀ M.horizon, -gAbsMax - (M.horizon - s) * B ≤ (u s).ofLp x := by
    intro s hs; by_contra hlt; push Not at hlt
    set δ : ℝ := (-gAbsMax - (M.horizon - s) * B) - (u s).ofLp x
    have hδ : 0 < δ := sub_pos.mpr hlt
    let ε : ℝ := δ / (2 * (M.horizon - t₀ + 1))
    have hε : 0 < ε := by positivity
    let ψ : ℝ → ℝ := fun τ ↦ -gAbsMax - (M.horizon - τ) * B - ε * (M.horizon - τ + 1)
    let diff := fun p : (Icc t₀ M.horizon) × Fin d ↦ (u p.1.1).ofLp p.2 - ψ p.1.1
    obtain ⟨⟨⟨τstar, hτstar⟩, ystar⟩, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      (continuousOn_grid_prod hu_cont ψ (by fun_prop)).continuousOn
    have hneg_at_s : diff (⟨s, hs⟩, x) < 0 := by
      dsimp only [diff, ψ]
      have h4 : (M.horizon - s + 1) / (2 * (M.horizon - t₀ + 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [hs.1]
      have h3 : ε * (M.horizon - s + 1) ≤ δ / 2 := by
        dsimp only [ε]; rw [div_mul_eq_mul_div, mul_div_assoc]; nlinarith
      linarith [show δ = (-gAbsMax - (M.horizon - s) * B) - (u s).ofLp x from rfl]
    have hmin_neg : diff (⟨τstar, hτstar⟩, ystar) < 0 :=
      lt_of_le_of_lt (hmin (mem_univ (⟨s, hs⟩, x))) hneg_at_s
    have hτ_lt_T : τstar < M.horizon := by
      rcases eq_or_lt_of_le hτstar.2 with rfl | hlt_T
      · exfalso
        have hT_nonneg' : 0 ≤ diff (⟨M.horizon, hτstar⟩, ystar) := by
          dsimp only [diff, ψ]; rw [sub_self, zero_mul, zero_add, mul_one, hu_T ystar]
          linarith [(neg_le_abs _).trans
            (hg_le ystar ⟨μ M.horizon, hμ_simp M.horizon ⟨hT, le_rfl⟩⟩)]
        linarith
      · exact hlt_T
    have hgrad_nonneg : ∀ z : Fin d, 0 ≤ (discreteGrad (u τstar) ystar).ofLp z := fun z ↦ by
      have hz := hmin (mem_univ (⟨τstar, hτstar⟩, z))
      change (u τstar).ofLp ystar - ψ τstar ≤ (u τstar).ofLp z - ψ τstar at hz
      rw [discreteGrad_ofLp]; linarith
    have hH_ge : -fMax ≤ M.hamiltonian ystar (discreteGrad (u τstar) ystar) := by
      obtain ⟨a, ha_mem, ha_eq, _⟩ := M.exists_mem_admissibleRateVec_hamiltonian_eq
        hA_ne hA_comp ystar (hf_cont ystar) (discreteGrad (u τstar) ystar)
      have ha_sum : 0 ≤ ∑ z ∈ Finset.univ.erase ystar,
          a.ofLp z * (discreteGrad (u τstar) ystar).ofLp z :=
        Finset.sum_nonneg fun z hz ↦ mul_nonneg
          (hA_nonneg (ha_mem.1 z (Finset.ne_of_mem_erase hz))) (hgrad_nonneg z)
      linarith [(neg_le_abs _).trans (hf_le ystar a ha_mem)]
    have hF_ge : -FAbsMax ≤ M.runningMeanFieldCost ystar (μ τstar) := by
      have h1 : |M.runningMeanFieldCost ystar (μ τstar)| ≤ FAbsMax :=
        hF_le ystar ⟨μ τstar, hμ_simp τstar hτstar⟩
      linarith [(neg_le_abs (M.runningMeanFieldCost ystar (μ τstar))).trans h1]
    have hderiv_ψ : HasDerivWithinAt ψ (B + ε) (Icc t₀ M.horizon) τstar := by
      have hd : HasDerivAt ψ (B + ε) τstar := by
        have hfun : ψ = fun τ ↦ -gAbsMax - M.horizon * B - ε * (M.horizon + 1) + (B + ε) * τ :=
          by ext τ; ring
        rw [hfun]
        have h1 : HasDerivAt (fun _ : ℝ ↦ -gAbsMax - M.horizon * B - ε * (M.horizon + 1)) 0
            τstar := hasDerivAt_const τstar _
        have h2 : HasDerivAt (fun τ : ℝ ↦ (B + ε) * τ) (B + ε) τstar := by
          simpa using (hasDerivAt_id' τstar).const_mul (B + ε)
        have h12 := h1.add h2
        convert h12 using 1
        simp
      exact hd.hasDerivWithinAt
    have hderiv_neg : -M.extHamiltonian ystar (μ τstar) (discreteGrad (u τstar) ystar) - (B + ε) <
        0 := by
      rw [FiniteStateMFG.extHamiltonian_def]; linarith [le_max_right fConstAbsMax fMax]
    obtain ⟨τ₁, hτ₁_mem, hτ₁_lt⟩ := exists_lt_of_right_slope_neg hτstar hτ_lt_T
      ((hu_deriv τstar hτstar ystar).sub hderiv_ψ) hderiv_neg
    exact not_lt_of_ge (hmin (mem_univ (⟨τ₁, hτ₁_mem⟩, ystar))) hτ₁_lt
  have hupper : ∀ s ∈ Icc t₀ M.horizon, (u s).ofLp x ≤ gAbsMax + (M.horizon - s) * B := by
    intro s hs; by_contra hgt; push Not at hgt
    set δ : ℝ := (u s).ofLp x - (gAbsMax + (M.horizon - s) * B)
    have hδ : 0 < δ := sub_pos.mpr hgt
    let ε : ℝ := δ / (2 * (M.horizon - t₀ + 1))
    have hε : 0 < ε := by positivity
    let ψ : ℝ → ℝ := fun τ ↦ gAbsMax + (M.horizon - τ) * B + ε * (M.horizon - τ + 1)
    let diff : (Icc t₀ M.horizon) × Fin d → ℝ := fun p ↦ (u p.1.1).ofLp p.2 - ψ p.1.1
    obtain ⟨⟨⟨τstar, hτstar⟩, ystar⟩, _, hmax⟩ :=
      (isCompact_univ : IsCompact (univ : Set ((Icc t₀ M.horizon) × Fin d))).exists_isMaxOn
        Set.univ_nonempty (continuousOn_grid_prod hu_cont ψ (by fun_prop)).continuousOn
    have hpos_at_s : 0 < diff (⟨s, hs⟩, x) := by
      dsimp only [diff, ψ]
      have h4 : (M.horizon - s + 1) / (2 * (M.horizon - t₀ + 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [hs.1]
      have h3 : ε * (M.horizon - s + 1) ≤ δ / 2 := by
        dsimp only [ε]; rw [div_mul_eq_mul_div, mul_div_assoc]; nlinarith
      linarith [show δ = (u s).ofLp x - (gAbsMax + (M.horizon - s) * B) from rfl]
    have hmax_pos : 0 < diff (⟨τstar, hτstar⟩, ystar) :=
      lt_of_lt_of_le hpos_at_s (hmax (mem_univ ((⟨s, hs⟩ : Icc t₀ M.horizon), x)))
    have hτ_lt_T : τstar < M.horizon := by
      rcases eq_or_lt_of_le hτstar.2 with rfl | hlt_T
      · exfalso
        have hT_nonpos : diff (⟨M.horizon, hτstar⟩, ystar) ≤ 0 := by
          dsimp only [diff, ψ]
          rw [sub_self, zero_mul, add_zero, zero_add, mul_one, hu_T ystar]
          let ν_T : ProbSimplex d := ⟨μ M.horizon, hμ_simp M.horizon ⟨hT, le_rfl⟩⟩
          have hgg : |M.terminalCost ystar ν_T| ≤ gAbsMax := hg_le ystar ν_T
          linarith [(le_abs_self (M.terminalCost ystar (μ M.horizon))).trans hgg]
        linarith
      · exact hlt_T
    have hgrad_nonpos : ∀ z : Fin d, (discreteGrad (u τstar) ystar).ofLp z ≤ 0 := fun z ↦ by
      have hz := hmax (mem_univ (⟨τstar, hτstar⟩, z))
      change (u τstar).ofLp z - ψ τstar ≤ (u τstar).ofLp ystar - ψ τstar at hz
      rw [discreteGrad_ofLp]; linarith
    have hH_le : M.hamiltonian ystar (discreteGrad (u τstar) ystar) ≤ fConstAbsMax := by
      have ha_mem := constRateVec_mem_admissibleRateVec ystar hr₀
      have hle := M.hamiltonian_le hA_comp ystar (hf_cont ystar)
        (discreteGrad (u τstar) ystar) ha_mem
      have hsum_nonpos : ∑ z ∈ Finset.univ.erase ystar,
          (constRateVec ystar r₀).ofLp z * (discreteGrad (u τstar) ystar).ofLp z ≤ 0 :=
        Finset.sum_nonpos fun z hz ↦ mul_nonpos_of_nonneg_of_nonpos
          (by simpa [constRateVec_ofLp, Finset.ne_of_mem_erase hz] using hA_nonneg hr₀)
          (hgrad_nonpos z)
      linarith [(le_abs_self _).trans (hfConst_le ystar)]
    have hF_le' : M.runningMeanFieldCost ystar (μ τstar) ≤ FAbsMax :=
      (le_abs_self _).trans (hF_le ystar ⟨μ τstar, hμ_simp τstar hτstar⟩)
    have hderiv_ψ : HasDerivWithinAt ψ (-B - ε) (Icc t₀ M.horizon) τstar := by
      have hd : HasDerivAt ψ (-B - ε) τstar := by
        have hfun : ψ = fun τ ↦ gAbsMax + M.horizon * B + ε * (M.horizon + 1) + (-B - ε) * τ :=
          by ext τ; ring
        rw [hfun]
        have h1 : HasDerivAt (fun _ : ℝ ↦ gAbsMax + M.horizon * B + ε * (M.horizon + 1)) 0
            τstar := hasDerivAt_const τstar _
        have h2 : HasDerivAt (fun τ : ℝ ↦ (-B - ε) * τ) (-B - ε) τstar := by
          simpa using (hasDerivAt_id' τstar).const_mul (-B - ε)
        have h12 := h1.add h2
        convert h12 using 1
        simp
      exact hd.hasDerivWithinAt
    have hderiv_pos : 0 < -M.extHamiltonian ystar (μ τstar) (discreteGrad (u τstar) ystar) -
        (-B - ε) := by
      rw [FiniteStateMFG.extHamiltonian_def]; linarith [le_max_left fConstAbsMax fMax]
    obtain ⟨τ₁, hτ₁_mem, hτ₁_lt⟩ := exists_lt_of_right_slope_neg hτstar hτ_lt_T
      (((hu_deriv τstar hτstar ystar).sub hderiv_ψ).neg) (by linarith)
    have hτ₁_gt : (u τstar).ofLp ystar - ψ τstar < (u τ₁).ofLp ystar - ψ τ₁ := by
      change -((u τ₁).ofLp ystar - ψ τ₁) < -((u τstar).ofLp ystar - ψ τstar) at hτ₁_lt
      linarith
    exact not_lt_of_ge (hmax (mem_univ ((⟨τ₁, hτ₁_mem⟩ : Icc t₀ M.horizon), ystar))) hτ₁_gt
  have hB_nonneg : 0 ≤ B := by
    have hf0 : 0 ≤ fConstAbsMax := (abs_nonneg _).trans (hfConst_le 0)
    have hF0 : 0 ≤ FAbsMax := (abs_nonneg _).trans (hF_le 0 (basisSimplex 0))
    dsimp only [B]; linarith [le_max_left fConstAbsMax fMax]
  have hMt_le : (M.horizon - t) * B ≤ max M.horizon 0 * B := by
    refine mul_le_mul_of_nonneg_right ?_ hB_nonneg
    have ht0 : 0 ≤ t := ht₀.trans ht.1
    rw [max_eq_left hT_nonneg]; linarith
  have hlo := hlower t ht
  have hhi := hupper t ht
  rw [FiniteStateMFG.aprioriBoundAt]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A priori discrete-gradient coordinate bound
`|(discreteGrad (u t) x).ofLp y| ≤ 2 * M.aprioriBoundAt r₀` for every solution `(u, μ)` of
`IsMFGSystemSolutionOn M t₀ η u μ`. -/
theorem FiniteStateMFG.abs_discreteGrad_le_two_mul_aprioriBoundAt {d : ℕ} (M : FiniteStateMFG d)
    [NeZero d] {r₀ : ℝ} (hr₀ : r₀ ∈ M.rateSet) (hA_comp : IsCompact M.rateSet)
    (hA_nonneg : M.rateSet ⊆ Ici 0)
    (hf_cont : ∀ x : Fin d, ContinuousOn (M.runningActionCost x) (AdmissibleRateVec M.rateSet x))
    (hF_cont : ∀ x : Fin d, ContinuousOn (M.runningMeanFieldCost x) (probSimplexSet d))
    (hg_cont : ∀ x : Fin d, ContinuousOn (M.terminalCost x) (probSimplexSet d))
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {η : ProbSimplex d} {u μ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsMFGSystemSolutionOn M t₀ η u μ) {t : ℝ} (ht : t ∈ Icc t₀ M.horizon) (x y : Fin d) :
    |(discreteGrad (u t) x).ofLp y| ≤ 2 * M.aprioriBoundAt r₀ := by
  rw [discreteGrad_ofLp]
  calc |((u t).ofLp y - (u t).ofLp x)|
    _ ≤ |(u t).ofLp y| + |(u t).ofLp x| := abs_sub _ _
    _ ≤ M.aprioriBoundAt r₀ + M.aprioriBoundAt r₀ :=
        add_le_add
          (M.abs_val_le_aprioriBoundAt hr₀ hA_comp hA_nonneg hf_cont hF_cont hg_cont ht₀ hsol ht y)
          (M.abs_val_le_aprioriBoundAt hr₀ hA_comp hA_nonneg hf_cont hF_cont hg_cont ht₀ hsol ht x)
    _ = 2 * M.aprioriBoundAt r₀ := by ring

/-- Explicit universal oscillation bound on value functions of `IsMFGSystemSolutionOn` using
the comparison constant rate vector `constRateVec x r₀` for any `r₀ ∈ M.rateSet`.
Unlike `2 * M.aprioriBoundAt r₀`, `oscBoundAt` separates lower and upper drift and terminal
bounds, so nonnegative action costs vanishing at `constRateVec x r₀` give dimension-independent
oscillation bounds. -/
noncomputable def FiniteStateMFG.oscBoundAt {d : ℕ} (M : FiniteStateMFG d) (r₀ : ℝ) : ℝ :=
  let gMin := ⨅ x : Fin d, ⨅ η : ProbSimplex d, M.terminalCost x (η : EuclideanSpace ℝ (Fin d))
  let gMax := ⨆ x : Fin d, ⨆ η : ProbSimplex d, M.terminalCost x (η : EuclideanSpace ℝ (Fin d))
  let fMin := ⨅ x : Fin d,
    sInf ((fun a ↦ M.runningActionCost x a) '' AdmissibleRateVec M.rateSet x)
  let fConstMax := ⨆ x : Fin d, M.runningActionCost x (constRateVec x r₀)
  let FMin := ⨅ x : Fin d, ⨅ η : ProbSimplex d,
    M.runningMeanFieldCost x (η : EuclideanSpace ℝ (Fin d))
  let FMax := ⨆ x : Fin d, ⨆ η : ProbSimplex d,
    M.runningMeanFieldCost x (η : EuclideanSpace ℝ (Fin d))
  (gMax - gMin) + max M.horizon 0 * (max (fConstMax + FMax) 0 + max (-(fMin + FMin)) 0)

/-- Defining equality for `FiniteStateMFG.oscBoundAt`. -/
theorem FiniteStateMFG.oscBoundAt_def {d : ℕ} (M : FiniteStateMFG d) (r₀ : ℝ) :
    M.oscBoundAt r₀ =
      ((⨆ x : Fin d, ⨆ η : ProbSimplex d, M.terminalCost x (η : EuclideanSpace ℝ (Fin d))) -
        ⨅ x : Fin d, ⨅ η : ProbSimplex d, M.terminalCost x (η : EuclideanSpace ℝ (Fin d))) +
        max M.horizon 0 * (max ((⨆ x : Fin d, M.runningActionCost x (constRateVec x r₀)) +
          ⨆ x : Fin d, ⨆ η : ProbSimplex d,
            M.runningMeanFieldCost x (η : EuclideanSpace ℝ (Fin d))) 0 +
          max (-((⨅ x : Fin d,
            sInf ((fun a ↦ M.runningActionCost x a) '' AdmissibleRateVec M.rateSet x)) +
            ⨅ x : Fin d, ⨅ η : ProbSimplex d,
              M.runningMeanFieldCost x (η : EuclideanSpace ℝ (Fin d)))) 0) :=
  rfl

/-- Sharp a priori discrete-gradient coordinate bound
`|(discreteGrad (u t) x).ofLp y| ≤ M.oscBoundAt r₀` for every solution `(u, μ)` of
`IsMFGSystemSolutionOn M t₀ η u μ`. -/
theorem FiniteStateMFG.abs_discreteGrad_le_oscBoundAt {d : ℕ} (M : FiniteStateMFG d)
    {r₀ : ℝ} (hr₀ : r₀ ∈ M.rateSet) (hA_comp : IsCompact M.rateSet)
    (hA_nonneg : M.rateSet ⊆ Ici 0)
    (hf_cont : ∀ x : Fin d, ContinuousOn (M.runningActionCost x) (AdmissibleRateVec M.rateSet x))
    (hF_cont : ∀ x : Fin d, ContinuousOn (M.runningMeanFieldCost x) (probSimplexSet d))
    (hg_cont : ∀ x : Fin d, ContinuousOn (M.terminalCost x) (probSimplexSet d))
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {η : ProbSimplex d} {u μ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsMFGSystemSolutionOn M t₀ η u μ) {t : ℝ} (ht : t ∈ Icc t₀ M.horizon) (x y : Fin d) :
    |(discreteGrad (u t) x).ofLp y| ≤ M.oscBoundAt r₀ := by
  obtain ⟨hT, hu_cont, _, hμ_simp, _, hu_T, hu_deriv, _⟩ := hsol
  have hT_nonneg : 0 ≤ M.horizon := ht₀.trans hT
  have hA_ne : M.rateSet.Nonempty := ⟨r₀, hr₀⟩
  let gMin := ⨅ z : Fin d, ⨅ ν : ProbSimplex d, M.terminalCost z (ν : EuclideanSpace ℝ (Fin d))
  let gMax := ⨆ z : Fin d, ⨆ ν : ProbSimplex d, M.terminalCost z (ν : EuclideanSpace ℝ (Fin d))
  let fMin := ⨅ z : Fin d,
    sInf ((fun a ↦ M.runningActionCost z a) '' AdmissibleRateVec M.rateSet z)
  let fConstMax := ⨆ z : Fin d, M.runningActionCost z (constRateVec z r₀)
  let FMin := ⨅ z : Fin d, ⨅ ν : ProbSimplex d,
    M.runningMeanFieldCost z (ν : EuclideanSpace ℝ (Fin d))
  let FMax := ⨆ z : Fin d, ⨆ ν : ProbSimplex d,
    M.runningMeanFieldCost z (ν : EuclideanSpace ℝ (Fin d))
  have hbdd_g_lo : ∀ z : Fin d, BddBelow
      (range fun ν : ProbSimplex d ↦ M.terminalCost z (ν : EuclideanSpace ℝ (Fin d))) := fun z ↦
    (isCompact_univ.image ((hg_cont z).comp_continuous continuous_subtype_val
      (fun ν ↦ ν.2))).bddBelow.mono (by rintro _ ⟨ν, rfl⟩; exact ⟨ν, mem_univ ν, rfl⟩)
  have hbdd_g_hi : ∀ z : Fin d, BddAbove
      (range fun ν : ProbSimplex d ↦ M.terminalCost z (ν : EuclideanSpace ℝ (Fin d))) := fun z ↦
    (isCompact_univ.image ((hg_cont z).comp_continuous continuous_subtype_val
      (fun ν ↦ ν.2))).bddAbove.mono (by rintro _ ⟨ν, rfl⟩; exact ⟨ν, mem_univ ν, rfl⟩)
  have hg_lo : ∀ z : Fin d, ∀ ν : ProbSimplex d,
      gMin ≤ M.terminalCost z (ν : EuclideanSpace ℝ (Fin d)) := fun z ν ↦
    (ciInf_le (Finite.bddBelow_range (fun z : Fin d ↦ ⨅ ν : ProbSimplex d,
      M.terminalCost z (ν : EuclideanSpace ℝ (Fin d)))) z).trans (ciInf_le (hbdd_g_lo z) ν)
  have hg_hi : ∀ z : Fin d, ∀ ν : ProbSimplex d,
      M.terminalCost z (ν : EuclideanSpace ℝ (Fin d)) ≤ gMax := fun z ν ↦
    (le_ciSup (hbdd_g_hi z) ν).trans (le_ciSup (Finite.bddAbove_range (fun z : Fin d ↦
      ⨆ ν : ProbSimplex d, M.terminalCost z (ν : EuclideanSpace ℝ (Fin d)))) z)
  have hbdd_F_lo : ∀ z : Fin d, BddBelow
      (range fun ν : ProbSimplex d ↦ M.runningMeanFieldCost z (ν : EuclideanSpace ℝ (Fin d))) :=
    fun z ↦ (isCompact_univ.image ((hF_cont z).comp_continuous continuous_subtype_val
      (fun ν ↦ ν.2))).bddBelow.mono (by rintro _ ⟨ν, rfl⟩; exact ⟨ν, mem_univ ν, rfl⟩)
  have hbdd_F_hi : ∀ z : Fin d, BddAbove
      (range fun ν : ProbSimplex d ↦ M.runningMeanFieldCost z (ν : EuclideanSpace ℝ (Fin d))) :=
    fun z ↦ (isCompact_univ.image ((hF_cont z).comp_continuous continuous_subtype_val
      (fun ν ↦ ν.2))).bddAbove.mono (by rintro _ ⟨ν, rfl⟩; exact ⟨ν, mem_univ ν, rfl⟩)
  have hF_lo : ∀ z : Fin d, ∀ ν : ProbSimplex d,
      FMin ≤ M.runningMeanFieldCost z (ν : EuclideanSpace ℝ (Fin d)) := fun z ν ↦
    (ciInf_le (Finite.bddBelow_range (fun z : Fin d ↦ ⨅ ν : ProbSimplex d,
      M.runningMeanFieldCost z (ν : EuclideanSpace ℝ (Fin d)))) z).trans
      (ciInf_le (hbdd_F_lo z) ν)
  have hF_hi : ∀ z : Fin d, ∀ ν : ProbSimplex d,
      M.runningMeanFieldCost z (ν : EuclideanSpace ℝ (Fin d)) ≤ FMax := fun z ν ↦
    (le_ciSup (hbdd_F_hi z) ν).trans (le_ciSup (Finite.bddAbove_range (fun z : Fin d ↦
      ⨆ ν : ProbSimplex d, M.runningMeanFieldCost z (ν : EuclideanSpace ℝ (Fin d)))) z)
  have hfConst_hi : ∀ z : Fin d, M.runningActionCost z (constRateVec z r₀) ≤ fConstMax :=
    fun z ↦ le_ciSup (Finite.bddAbove_range (fun z : Fin d ↦
      M.runningActionCost z (constRateVec z r₀))) z
  have hf_lo : ∀ z : Fin d, ∀ a ∈ AdmissibleRateVec M.rateSet z,
      fMin ≤ M.runningActionCost z a := fun z a ha ↦ by
    have hbdd_z :
        BddBelow ((fun b ↦ M.runningActionCost z b) '' AdmissibleRateVec M.rateSet z) :=
      ((isCompact_admissibleRateVec hA_comp z).image_of_continuousOn (hf_cont z)).bddBelow
    exact (ciInf_le (Finite.bddBelow_range (fun z : Fin d ↦
      sInf ((fun b ↦ M.runningActionCost z b) '' AdmissibleRateVec M.rateSet z))) z).trans
      (csInf_le hbdd_z ⟨a, ha, rfl⟩)
  let B_lo : ℝ := max (-(fMin + FMin)) 0
  let B_hi : ℝ := max (fConstMax + FMax) 0
  have hBlo_nn : 0 ≤ B_lo := le_max_right _ 0
  have hBhi_nn : 0 ≤ B_hi := le_max_right _ 0
  have hcompact_Icc : CompactSpace (Icc t₀ M.horizon) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hne_prod : Nonempty (Icc t₀ M.horizon × Fin d) := ⟨(⟨t₀, ⟨le_rfl, hT⟩⟩, x)⟩
  have hlower : ∀ z : Fin d, ∀ s ∈ Icc t₀ M.horizon,
      gMin - (M.horizon - s) * B_lo ≤ (u s).ofLp z := by
    intro z s hs; by_contra hlt; push Not at hlt
    set δ : ℝ := (gMin - (M.horizon - s) * B_lo) - (u s).ofLp z
    have hδ : 0 < δ := sub_pos.mpr hlt
    let ε : ℝ := δ / (2 * (M.horizon - t₀ + 1))
    have hε : 0 < ε := by positivity
    let ψ : ℝ → ℝ := fun τ ↦ gMin - (M.horizon - τ) * B_lo - ε * (M.horizon - τ + 1)
    let diff := fun p : (Icc t₀ M.horizon) × Fin d ↦ (u p.1.1).ofLp p.2 - ψ p.1.1
    obtain ⟨⟨⟨τstar, hτstar⟩, ystar⟩, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      (continuousOn_grid_prod hu_cont ψ (by fun_prop)).continuousOn
    have hneg_at_s : diff (⟨s, hs⟩, z) < 0 := by
      dsimp only [diff, ψ]
      have h4 : (M.horizon - s + 1) / (2 * (M.horizon - t₀ + 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [hs.1]
      have h3 : ε * (M.horizon - s + 1) ≤ δ / 2 := by
        dsimp only [ε]; rw [div_mul_eq_mul_div, mul_div_assoc]; nlinarith
      linarith [show δ = (gMin - (M.horizon - s) * B_lo) - (u s).ofLp z from rfl]
    have hmin_neg : diff (⟨τstar, hτstar⟩, ystar) < 0 :=
      lt_of_le_of_lt (hmin (mem_univ (⟨s, hs⟩, z))) hneg_at_s
    have hτ_lt_T : τstar < M.horizon := by
      rcases eq_or_lt_of_le hτstar.2 with rfl | hlt_T
      · exfalso
        have hT_nonneg' : 0 ≤ diff (⟨M.horizon, hτstar⟩, ystar) := by
          dsimp only [diff, ψ]; rw [sub_self, zero_mul, zero_add, mul_one, hu_T ystar]
          linarith [hg_lo ystar ⟨μ M.horizon, hμ_simp M.horizon ⟨hT, le_rfl⟩⟩]
        linarith
      · exact hlt_T
    have hgrad_nonneg : ∀ w : Fin d, 0 ≤ (discreteGrad (u τstar) ystar).ofLp w := fun w ↦ by
      have hw := hmin (mem_univ (⟨τstar, hτstar⟩, w))
      change (u τstar).ofLp ystar - ψ τstar ≤ (u τstar).ofLp w - ψ τstar at hw
      rw [discreteGrad_ofLp]; linarith
    have hH_ge : fMin ≤ M.hamiltonian ystar (discreteGrad (u τstar) ystar) := by
      obtain ⟨a, ha_mem, ha_eq, _⟩ := M.exists_mem_admissibleRateVec_hamiltonian_eq
        hA_ne hA_comp ystar (hf_cont ystar) (discreteGrad (u τstar) ystar)
      have ha_sum : 0 ≤ ∑ w ∈ Finset.univ.erase ystar,
          a.ofLp w * (discreteGrad (u τstar) ystar).ofLp w :=
        Finset.sum_nonneg fun w hw ↦ mul_nonneg
          (hA_nonneg (ha_mem.1 w (Finset.ne_of_mem_erase hw))) (hgrad_nonneg w)
      linarith [hf_lo ystar a ha_mem]
    have hF_ge : FMin ≤ M.runningMeanFieldCost ystar (μ τstar) :=
      hF_lo ystar ⟨μ τstar, hμ_simp τstar hτstar⟩
    have hderiv_ψ : HasDerivWithinAt ψ (B_lo + ε) (Icc t₀ M.horizon) τstar := by
      have hd : HasDerivAt ψ (B_lo + ε) τstar := by
        have hfun : ψ = fun τ ↦ gMin - M.horizon * B_lo - ε * (M.horizon + 1) + (B_lo + ε) * τ :=
          by ext τ; ring
        rw [hfun]
        have h1 : HasDerivAt (fun _ : ℝ ↦ gMin - M.horizon * B_lo - ε * (M.horizon + 1)) 0
            τstar := hasDerivAt_const τstar _
        have h2 : HasDerivAt (fun τ : ℝ ↦ (B_lo + ε) * τ) (B_lo + ε) τstar := by
          simpa using (hasDerivAt_id' τstar).const_mul (B_lo + ε)
        convert h1.add h2 using 1
        simp
      exact hd.hasDerivWithinAt
    have hderiv_neg : -M.extHamiltonian ystar (μ τstar) (discreteGrad (u τstar) ystar) -
        (B_lo + ε) < 0 := by
      rw [FiniteStateMFG.extHamiltonian_def]; linarith [le_max_left (-(fMin + FMin)) 0]
    obtain ⟨τ₁, hτ₁_mem, hτ₁_lt⟩ := exists_lt_of_right_slope_neg hτstar hτ_lt_T
      ((hu_deriv τstar hτstar ystar).sub hderiv_ψ) hderiv_neg
    exact not_lt_of_ge (hmin (mem_univ (⟨τ₁, hτ₁_mem⟩, ystar))) hτ₁_lt
  have hupper : ∀ z : Fin d, ∀ s ∈ Icc t₀ M.horizon,
      (u s).ofLp z ≤ gMax + (M.horizon - s) * B_hi := by
    intro z s hs; by_contra hgt; push Not at hgt
    set δ : ℝ := (u s).ofLp z - (gMax + (M.horizon - s) * B_hi)
    have hδ : 0 < δ := sub_pos.mpr hgt
    let ε : ℝ := δ / (2 * (M.horizon - t₀ + 1))
    have hε : 0 < ε := by positivity
    let ψ : ℝ → ℝ := fun τ ↦ gMax + (M.horizon - τ) * B_hi + ε * (M.horizon - τ + 1)
    let diff : (Icc t₀ M.horizon) × Fin d → ℝ := fun p ↦ (u p.1.1).ofLp p.2 - ψ p.1.1
    obtain ⟨⟨⟨τstar, hτstar⟩, ystar⟩, _, hmax⟩ :=
      (isCompact_univ : IsCompact (univ : Set ((Icc t₀ M.horizon) × Fin d))).exists_isMaxOn
        Set.univ_nonempty (continuousOn_grid_prod hu_cont ψ (by fun_prop)).continuousOn
    have hpos_at_s : 0 < diff (⟨s, hs⟩, z) := by
      dsimp only [diff, ψ]
      have h4 : (M.horizon - s + 1) / (2 * (M.horizon - t₀ + 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [hs.1]
      have h3 : ε * (M.horizon - s + 1) ≤ δ / 2 := by
        dsimp only [ε]; rw [div_mul_eq_mul_div, mul_div_assoc]; nlinarith
      linarith [show δ = (u s).ofLp z - (gMax + (M.horizon - s) * B_hi) from rfl]
    have hmax_pos : 0 < diff (⟨τstar, hτstar⟩, ystar) :=
      lt_of_lt_of_le hpos_at_s (hmax (mem_univ ((⟨s, hs⟩ : Icc t₀ M.horizon), z)))
    have hτ_lt_T : τstar < M.horizon := by
      rcases eq_or_lt_of_le hτstar.2 with rfl | hlt_T
      · exfalso
        have hT_nonpos : diff (⟨M.horizon, hτstar⟩, ystar) ≤ 0 := by
          dsimp only [diff, ψ]
          rw [sub_self, zero_mul, add_zero, zero_add, mul_one, hu_T ystar]
          linarith [hg_hi ystar ⟨μ M.horizon, hμ_simp M.horizon ⟨hT, le_rfl⟩⟩]
        linarith
      · exact hlt_T
    have hgrad_nonpos : ∀ w : Fin d, (discreteGrad (u τstar) ystar).ofLp w ≤ 0 := fun w ↦ by
      have hw := hmax (mem_univ (⟨τstar, hτstar⟩, w))
      change (u τstar).ofLp w - ψ τstar ≤ (u τstar).ofLp ystar - ψ τstar at hw
      rw [discreteGrad_ofLp]; linarith
    have hH_le : M.hamiltonian ystar (discreteGrad (u τstar) ystar) ≤ fConstMax := by
      have ha_mem := constRateVec_mem_admissibleRateVec ystar hr₀
      have hle := M.hamiltonian_le hA_comp ystar (hf_cont ystar)
        (discreteGrad (u τstar) ystar) ha_mem
      have hsum_nonpos : ∑ w ∈ Finset.univ.erase ystar,
          (constRateVec ystar r₀).ofLp w * (discreteGrad (u τstar) ystar).ofLp w ≤ 0 :=
        Finset.sum_nonpos fun w hw ↦ mul_nonpos_of_nonneg_of_nonpos
          (by simpa [constRateVec_ofLp, Finset.ne_of_mem_erase hw] using hA_nonneg hr₀)
          (hgrad_nonpos w)
      linarith [hfConst_hi ystar]
    have hF_le' : M.runningMeanFieldCost ystar (μ τstar) ≤ FMax :=
      hF_hi ystar ⟨μ τstar, hμ_simp τstar hτstar⟩
    have hderiv_ψ : HasDerivWithinAt ψ (-B_hi - ε) (Icc t₀ M.horizon) τstar := by
      have hd : HasDerivAt ψ (-B_hi - ε) τstar := by
        have hfun : ψ = fun τ ↦ gMax + M.horizon * B_hi + ε * (M.horizon + 1) +
            (-B_hi - ε) * τ := by ext τ; ring
        rw [hfun]
        have h1 : HasDerivAt (fun _ : ℝ ↦ gMax + M.horizon * B_hi + ε * (M.horizon + 1)) 0
            τstar := hasDerivAt_const τstar _
        have h2 : HasDerivAt (fun τ : ℝ ↦ (-B_hi - ε) * τ) (-B_hi - ε) τstar := by
          simpa using (hasDerivAt_id' τstar).const_mul (-B_hi - ε)
        convert h1.add h2 using 1
        simp
      exact hd.hasDerivWithinAt
    have hderiv_pos : 0 < -M.extHamiltonian ystar (μ τstar) (discreteGrad (u τstar) ystar) -
        (-B_hi - ε) := by
      rw [FiniteStateMFG.extHamiltonian_def]; linarith [le_max_left (fConstMax + FMax) 0]
    obtain ⟨τ₁, hτ₁_mem, hτ₁_lt⟩ := exists_lt_of_right_slope_neg hτstar hτ_lt_T
      (((hu_deriv τstar hτstar ystar).sub hderiv_ψ).neg) (by linarith)
    have hτ₁_gt : (u τstar).ofLp ystar - ψ τstar < (u τ₁).ofLp ystar - ψ τ₁ := by
      change -((u τ₁).ofLp ystar - ψ τ₁) < -((u τstar).ofLp ystar - ψ τstar) at hτ₁_lt
      linarith
    exact not_lt_of_ge (hmax (mem_univ ((⟨τ₁, hτ₁_mem⟩ : Icc t₀ M.horizon), ystar))) hτ₁_gt
  have ht0 : 0 ≤ t := ht₀.trans ht.1
  have hMt_lo : (M.horizon - t) * B_lo ≤ max M.horizon 0 * B_lo := by
    refine mul_le_mul_of_nonneg_right ?_ hBlo_nn
    rw [max_eq_left hT_nonneg]; linarith
  have hMt_hi : (M.horizon - t) * B_hi ≤ max M.horizon 0 * B_hi := by
    refine mul_le_mul_of_nonneg_right ?_ hBhi_nn
    rw [max_eq_left hT_nonneg]; linarith
  have hlo_x := hlower x t ht
  have hhi_x := hupper x t ht
  have hlo_y := hlower y t ht
  have hhi_y := hupper y t ht
  rw [discreteGrad_ofLp, FiniteStateMFG.oscBoundAt]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The separated oscillation bound `M.oscBoundAt r₀` is always at most `2 * M.aprioriBoundAt r₀`
when `M.rateSet` is nonempty and compact and the costs are continuous. -/
theorem FiniteStateMFG.oscBoundAt_le_two_mul_aprioriBoundAt {d : ℕ} (M : FiniteStateMFG d)
    [NeZero d] (r₀ : ℝ) (hA_ne : M.rateSet.Nonempty) (hA_comp : IsCompact M.rateSet)
    (hf_cont : ∀ x : Fin d, ContinuousOn (M.runningActionCost x) (AdmissibleRateVec M.rateSet x))
    (hF_cont : ∀ x : Fin d, ContinuousOn (M.runningMeanFieldCost x) (probSimplexSet d))
    (hg_cont : ∀ x : Fin d, ContinuousOn (M.terminalCost x) (probSimplexSet d)) :
    M.oscBoundAt r₀ ≤ 2 * M.aprioriBoundAt r₀ := by
  let gAbsMax := ⨆ x : Fin d, ⨆ η : ProbSimplex d,
    |M.terminalCost x (η : EuclideanSpace ℝ (Fin d))|
  let fConstAbsMax := ⨆ x : Fin d, |M.runningActionCost x (constRateVec x r₀)|
  let fMax := ⨆ x : Fin d,
    sSup ((fun a ↦ |M.runningActionCost x a|) '' AdmissibleRateVec M.rateSet x)
  let FAbsMax := ⨆ x : Fin d, ⨆ η : ProbSimplex d,
    |M.runningMeanFieldCost x (η : EuclideanSpace ℝ (Fin d))|
  have hg_abs : ∀ x : Fin d, ∀ η : ProbSimplex d,
      |M.terminalCost x (η : EuclideanSpace ℝ (Fin d))| ≤ gAbsMax := fun x η ↦
    (le_ciSup ((isCompact_univ.image (((hg_cont x).comp_continuous continuous_subtype_val
      (fun ν ↦ ν.2)).abs)).bddAbove.mono (by rintro _ ⟨ν, rfl⟩; exact ⟨ν, mem_univ ν, rfl⟩))
      η).trans (le_ciSup (Finite.bddAbove_range (fun x : Fin d ↦ ⨆ ν : ProbSimplex d,
        |M.terminalCost x (ν : EuclideanSpace ℝ (Fin d))|)) x)
  have hF_abs : ∀ x : Fin d, ∀ η : ProbSimplex d,
      |M.runningMeanFieldCost x (η : EuclideanSpace ℝ (Fin d))| ≤ FAbsMax := fun x η ↦
    (le_ciSup ((isCompact_univ.image (((hF_cont x).comp_continuous continuous_subtype_val
      (fun ν ↦ ν.2)).abs)).bddAbove.mono (by rintro _ ⟨ν, rfl⟩; exact ⟨ν, mem_univ ν, rfl⟩))
      η).trans (le_ciSup (Finite.bddAbove_range (fun x : Fin d ↦ ⨆ ν : ProbSimplex d,
        |M.runningMeanFieldCost x (ν : EuclideanSpace ℝ (Fin d))|)) x)
  have hfConst_abs : ∀ x : Fin d, |M.runningActionCost x (constRateVec x r₀)| ≤ fConstAbsMax :=
    fun x ↦ le_ciSup (Finite.bddAbove_range (fun x : Fin d ↦
      |M.runningActionCost x (constRateVec x r₀)|)) x
  have hf_abs : ∀ x : Fin d, ∀ a ∈ AdmissibleRateVec M.rateSet x,
      |M.runningActionCost x a| ≤ fMax := fun x a ha ↦
    (le_csSup ((isCompact_admissibleRateVec hA_comp x).image_of_continuousOn
      (hf_cont x).abs).bddAbove ⟨a, ha, rfl⟩).trans (le_ciSup (Finite.bddAbove_range
        (fun x : Fin d ↦ sSup ((fun b ↦ |M.runningActionCost x b|) ''
          AdmissibleRateVec M.rateSet x))) x)
  have hgMax_le : (⨆ x : Fin d, ⨆ η : ProbSimplex d,
      M.terminalCost x (η : EuclideanSpace ℝ (Fin d))) ≤ gAbsMax :=
    ciSup_le fun x ↦ ciSup_le fun η ↦ (le_abs_self _).trans (hg_abs x η)
  have hgMin_ge : -gAbsMax ≤ ⨅ x : Fin d, ⨅ η : ProbSimplex d,
      M.terminalCost x (η : EuclideanSpace ℝ (Fin d)) :=
    le_ciInf fun x ↦ le_ciInf fun η ↦ neg_le.mp ((neg_le_abs _).trans (hg_abs x η))
  have hfMin_ge : -fMax ≤ ⨅ x : Fin d,
      sInf ((fun a ↦ M.runningActionCost x a) '' AdmissibleRateVec M.rateSet x) :=
    le_ciInf fun x ↦ le_csInf ((admissibleRateVec_nonempty hA_ne x).image _)
      (by rintro _ ⟨a, ha, rfl⟩; exact neg_le.mp ((neg_le_abs _).trans (hf_abs x a ha)))
  have hfConstMax_le : (⨆ x : Fin d, M.runningActionCost x (constRateVec x r₀)) ≤ fConstAbsMax :=
    ciSup_le fun x ↦ (le_abs_self _).trans (hfConst_abs x)
  have hFMax_le : (⨆ x : Fin d, ⨆ η : ProbSimplex d,
      M.runningMeanFieldCost x (η : EuclideanSpace ℝ (Fin d))) ≤ FAbsMax :=
    ciSup_le fun x ↦ ciSup_le fun η ↦ (le_abs_self _).trans (hF_abs x η)
  have hFMin_ge : -FAbsMax ≤ ⨅ x : Fin d, ⨅ η : ProbSimplex d,
      M.runningMeanFieldCost x (η : EuclideanSpace ℝ (Fin d)) :=
    le_ciInf fun x ↦ le_ciInf fun η ↦ neg_le.mp ((neg_le_abs _).trans (hF_abs x η))
  have hfConst0 : 0 ≤ fConstAbsMax := (abs_nonneg _).trans (hfConst_abs 0)
  have hF0 : 0 ≤ FAbsMax := (abs_nonneg _).trans (hF_abs 0 (basisSimplex 0))
  obtain ⟨a₀, ha₀⟩ := admissibleRateVec_nonempty hA_ne (0 : Fin d)
  have hf0 : 0 ≤ fMax := (abs_nonneg _).trans (hf_abs 0 a₀ ha₀)
  have hhi_le : max ((⨆ x : Fin d, M.runningActionCost x (constRateVec x r₀)) +
        (⨆ x : Fin d, ⨆ η : ProbSimplex d, M.runningMeanFieldCost x (η : EuclideanSpace ℝ (Fin d))))
        0 ≤
      max fConstAbsMax fMax + FAbsMax :=
    max_le (by linarith [le_max_left fConstAbsMax fMax])
      (add_nonneg (le_max_of_le_left hfConst0) hF0)
  have hlo_le : max (-((⨅ x : Fin d,
        sInf ((fun a ↦ M.runningActionCost x a) '' AdmissibleRateVec M.rateSet x)) +
        (⨅ x : Fin d, ⨅ η : ProbSimplex d,
          M.runningMeanFieldCost x (η : EuclideanSpace ℝ (Fin d))))) 0 ≤
      max fConstAbsMax fMax + FAbsMax :=
    max_le (by linarith [le_max_right fConstAbsMax fMax])
      (add_nonneg (le_max_of_le_right hf0) hF0)
  rw [FiniteStateMFG.oscBoundAt, FiniteStateMFG.aprioriBoundAt]
  nlinarith [le_max_right M.horizon 0]

/-- Upper bound on `M.oscBoundAt r₀` from uniform one-sided bounds on terminal, action,
comparison-action, and mean-field costs. -/
theorem FiniteStateMFG.oscBoundAt_le {d : ℕ} (M : FiniteStateMFG d) [NeZero d]
    {r₀ : ℝ} (hr₀ : r₀ ∈ M.rateSet) (hT : 0 ≤ M.horizon)
    {gLo gHi fLo fConstHi FLo FHi : ℝ}
    (hg_lo : ∀ x : Fin d, ∀ η : ProbSimplex d, gLo ≤ M.terminalCost x η)
    (hg_hi : ∀ x : Fin d, ∀ η : ProbSimplex d, M.terminalCost x η ≤ gHi)
    (hf_lo : ∀ x : Fin d, ∀ a ∈ AdmissibleRateVec M.rateSet x, fLo ≤ M.runningActionCost x a)
    (hf_const : ∀ x : Fin d, M.runningActionCost x (constRateVec x r₀) ≤ fConstHi)
    (hF_lo : ∀ x : Fin d, ∀ η : ProbSimplex d, FLo ≤ M.runningMeanFieldCost x η)
    (hF_hi : ∀ x : Fin d, ∀ η : ProbSimplex d, M.runningMeanFieldCost x η ≤ FHi) :
    M.oscBoundAt r₀ ≤
      (gHi - gLo) + M.horizon * (max (fConstHi + FHi) 0 + max (-(fLo + FLo)) 0) := by
  have hgMin : gLo ≤ ⨅ x : Fin d, ⨅ η : ProbSimplex d,
      M.terminalCost x (η : EuclideanSpace ℝ (Fin d)) :=
    le_ciInf fun x ↦ le_ciInf fun η ↦ hg_lo x η
  have hgMax : (⨆ x : Fin d, ⨆ η : ProbSimplex d,
      M.terminalCost x (η : EuclideanSpace ℝ (Fin d))) ≤ gHi :=
    ciSup_le fun x ↦ ciSup_le fun η ↦ hg_hi x η
  have hfMin : fLo ≤ ⨅ x : Fin d,
      sInf ((fun a ↦ M.runningActionCost x a) '' AdmissibleRateVec M.rateSet x) :=
    le_ciInf fun x ↦ le_csInf
      ⟨_, ⟨constRateVec x r₀, constRateVec_mem_admissibleRateVec x hr₀, rfl⟩⟩
      (by rintro _ ⟨a, ha, rfl⟩; exact hf_lo x a ha)
  have hfConstMax : (⨆ x : Fin d, M.runningActionCost x (constRateVec x r₀)) ≤ fConstHi :=
    ciSup_le hf_const
  have hFMin : FLo ≤ ⨅ x : Fin d, ⨅ η : ProbSimplex d,
      M.runningMeanFieldCost x (η : EuclideanSpace ℝ (Fin d)) :=
    le_ciInf fun x ↦ le_ciInf fun η ↦ hF_lo x η
  have hFMax : (⨆ x : Fin d, ⨆ η : ProbSimplex d,
      M.runningMeanFieldCost x (η : EuclideanSpace ℝ (Fin d))) ≤ FHi :=
    ciSup_le fun x ↦ ciSup_le fun η ↦ hF_hi x η
  rw [FiniteStateMFG.oscBoundAt, max_eq_left hT]
  have h1 : max ((⨆ x : Fin d, M.runningActionCost x (constRateVec x r₀)) +
        ⨆ x : Fin d, ⨆ η : ProbSimplex d, M.runningMeanFieldCost x (η : EuclideanSpace ℝ (Fin d)))
        0 ≤ max (fConstHi + FHi) 0 :=
    max_le ((add_le_add hfConstMax hFMax).trans (le_max_left _ _)) (le_max_right _ _)
  have h2 : max (-((⨅ x : Fin d, sInf ((fun a ↦ M.runningActionCost x a) ''
        AdmissibleRateVec M.rateSet x)) + ⨅ x : Fin d, ⨅ η : ProbSimplex d,
        M.runningMeanFieldCost x (η : EuclideanSpace ℝ (Fin d)))) 0 ≤ max (-(fLo + FLo)) 0 :=
    max_le ((neg_le_neg (add_le_add hfMin hFMin)).trans (le_max_left _ _)) (le_max_right _ _)
  nlinarith

/-! ## 4. Standing Regularity, Lasry–Lions Monotonicity, and Gomes–Mohr–Souza Envelope Lemma -/

/-- Lasry–Lions monotonicity for a state-dependent cost `φ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ`
on the probability simplex `ProbSimplex d`. -/
def IsLasryLionsMonotone {d : ℕ} (φ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ η₁ η₂ : ProbSimplex d,
    0 ≤ ∑ x : Fin d, (φ x (η₁ : EuclideanSpace ℝ (Fin d)) -
        φ x (η₂ : EuclideanSpace ℝ (Fin d))) *
      ((η₁ : EuclideanSpace ℝ (Fin d)).ofLp x - (η₂ : EuclideanSpace ℝ (Fin d)).ofLp x)

/-- Defining equality for `IsLasryLionsMonotone`. -/
theorem isLasryLionsMonotone_def {d : ℕ} (φ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsLasryLionsMonotone φ =
      (∀ η₁ η₂ : ProbSimplex d,
        0 ≤ ∑ x : Fin d, (φ x (η₁ : EuclideanSpace ℝ (Fin d)) -
            φ x (η₂ : EuclideanSpace ℝ (Fin d))) *
          ((η₁ : EuclideanSpace ℝ (Fin d)).ofLp x - (η₂ : EuclideanSpace ℝ (Fin d)).ofLp x)) :=
  rfl

/-- Characterization of `IsLasryLionsMonotone`. -/
@[simp, grind =]
theorem isLasryLionsMonotone_iff {d : ℕ} {φ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsLasryLionsMonotone φ ↔
      ∀ η₁ η₂ : ProbSimplex d,
        0 ≤ ∑ x : Fin d, (φ x (η₁ : EuclideanSpace ℝ (Fin d)) -
            φ x (η₂ : EuclideanSpace ℝ (Fin d))) *
          ((η₁ : EuclideanSpace ℝ (Fin d)).ofLp x - (η₂ : EuclideanSpace ℝ (Fin d)).ofLp x) :=
  Iff.rfl

/-- Open off-diagonal gradient box `{p | ∀ y ≠ x, |p.ofLp y| < W}` around `0` in
`EuclideanSpace ℝ (Fin d)`. -/
def openGradBox (d : ℕ) (W : ℝ) (x : Fin d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {p | ∀ y : Fin d, y ≠ x → |p.ofLp y| < W}

/-- Closed off-diagonal gradient box `{p | ∀ y ≠ x, |p.ofLp y| ≤ W}` around `0` in
`EuclideanSpace ℝ (Fin d)`. -/
def closedGradBox (d : ℕ) (W : ℝ) (x : Fin d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {p | ∀ y : Fin d, y ≠ x → |p.ofLp y| ≤ W}

/-- Membership characterization for `openGradBox`. -/
@[simp, grind =]
theorem mem_openGradBox_iff {d : ℕ} {W : ℝ} {x : Fin d} {p : EuclideanSpace ℝ (Fin d)} :
    p ∈ openGradBox d W x ↔ ∀ y : Fin d, y ≠ x → |p.ofLp y| < W := Iff.rfl

/-- Membership characterization for `closedGradBox`. -/
@[simp, grind =]
theorem mem_closedGradBox_iff {d : ℕ} {W : ℝ} {x : Fin d} {p : EuclideanSpace ℝ (Fin d)} :
    p ∈ closedGradBox d W x ↔ ∀ y : Fin d, y ≠ x → |p.ofLp y| ≤ W := Iff.rfl

/-- `openGradBox d W x` is open in `EuclideanSpace ℝ (Fin d)`. -/
theorem isOpen_openGradBox (d : ℕ) (W : ℝ) (x : Fin d) : IsOpen (openGradBox d W x) := by
  have heq : openGradBox d W x =
      ⋂ y ∈ Finset.univ.erase x, (fun p : EuclideanSpace ℝ (Fin d) ↦ |p.ofLp y|) ⁻¹' Iio W := by
    ext p; simp [Finset.mem_erase]
  rw [heq]
  exact isOpen_biInter_finset fun y _ ↦
    isOpen_Iio.preimage ((EuclideanSpace.proj y).continuous.abs)

/-- For `W < W'`, `closedGradBox d W x` is contained in `openGradBox d W' x`. -/
theorem closedGradBox_subset_openGradBox {d : ℕ} {W W' : ℝ} (hWW' : W < W') (x : Fin d) :
    closedGradBox d W x ⊆ openGradBox d W' x := fun _ hp y hy ↦ (hp y hy).trans_lt hWW'

/-- `closedGradBox d W x` is convex. -/
theorem convex_closedGradBox (d : ℕ) (W : ℝ) (x : Fin d) : Convex ℝ (closedGradBox d W x) := by
  intro p hp q hq a b ha hb hab y hy
  change |a * p.ofLp y + b * q.ofLp y| ≤ W
  calc |a * p.ofLp y + b * q.ofLp y|
    _ ≤ |a * p.ofLp y| + |b * q.ofLp y| := abs_add_le _ _
    _ = a * |p.ofLp y| + b * |q.ofLp y| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * W + b * W := add_le_add (mul_le_mul_of_nonneg_left (hp y hy) ha)
        (mul_le_mul_of_nonneg_left (hq y hy) hb)
    _ = W := by rw [← add_mul, hab, one_mul]

/-- If `∀ y, |u.ofLp y| ≤ M` and `2 * M ≤ W`, then `discreteGrad u x ∈ closedGradBox d W x`. -/
theorem discreteGrad_mem_closedGradBox {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} {M W : ℝ}
    (hu : ∀ y : Fin d, |u.ofLp y| ≤ M) (hMW : 2 * M ≤ W) (x : Fin d) :
    discreteGrad u x ∈ closedGradBox d W x := fun y _ ↦ by
  rw [discreteGrad_ofLp]
  exact (abs_sub _ _).trans (by linarith [hu y, hu x])

/-- If `∀ y, |u.ofLp y - u.ofLp x| ≤ W`, then `discreteGrad u x ∈ closedGradBox d W x`. -/
theorem discreteGrad_mem_closedGradBox_of_osc {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} {W : ℝ}
    (x : Fin d) (hu : ∀ y : Fin d, |u.ofLp y - u.ofLp x| ≤ W) :
    discreteGrad u x ∈ closedGradBox d W x := fun y _ ↦ by
  simpa [discreteGrad_ofLp] using hu y

/-- Standing MFG regularity and monotonicity hypotheses combining Assumptions 2.1 and B.1–B.3
from the paper on `FiniteStateMFG d`. -/
def IsRegularMFG {d : ℕ} (M : FiniteStateMFG d) : Prop :=
  0 < M.horizon ∧
    M.rateSet.Nonempty ∧
    IsCompact M.rateSet ∧
    M.rateSet ⊆ Ici 0 ∧
    (∀ x : Fin d, ContinuousOn (M.runningActionCost x) (AdmissibleRateVec M.rateSet x)) ∧
    (∀ x : Fin d, ∀ p : EuclideanSpace ℝ (Fin d),
      IsOptimalRateSelector M.rateSet M.runningActionCost M.rateSelector x p) ∧
    (∀ x : Fin d, ∀ η ∈ probSimplexSet d, DifferentiableAt ℝ (M.runningMeanFieldCost x) η) ∧
    (∀ x : Fin d, ∀ η ∈ probSimplexSet d, DifferentiableAt ℝ (M.terminalCost x) η) ∧
    (∃ L_F : ℝ≥0, ∀ x : Fin d,
      LipschitzOnWith L_F (fderiv ℝ (M.runningMeanFieldCost x)) (probSimplexSet d)) ∧
    (∃ L_g : ℝ≥0, ∀ x : Fin d,
      LipschitzOnWith L_g (fderiv ℝ (M.terminalCost x)) (probSimplexSet d)) ∧
    IsLasryLionsMonotone M.runningMeanFieldCost ∧
    IsLasryLionsMonotone M.terminalCost ∧
    ∃ W W' C2H : ℝ, ∃ L_H2 : ℝ≥0,
      0 < C2H ∧
      W < W' ∧
      (∃ r₀ ∈ M.rateSet, M.oscBoundAt r₀ ≤ W) ∧
      ∀ x : Fin d,
        ContDiffOn ℝ 2 (M.hamiltonian x) (openGradBox d W' x) ∧
        LipschitzOnWith L_H2 (fderiv ℝ (fderiv ℝ (M.hamiltonian x))) (closedGradBox d W x) ∧
        ∀ p ∈ closedGradBox d W x, ∀ v ∈ gradSubspace x,
          fderiv ℝ (fderiv ℝ (M.hamiltonian x)) p v v ≤ -2 * C2H * ‖v‖ ^ 2

/-- Main-text **Assumption 2.1** (`\label{asmp:mfg-uniqueness}`, global `C^2` Hamiltonian with
globally Lipschitz Hessian and uniform strong concavity on `gradSubspace x`) implies
`IsRegularMFG M` by selecting `W := M.oscBoundAt r₀` and `W' := M.oscBoundAt r₀ + 1`. -/
theorem FiniteStateMFG.isRegularMFG_of_global_hamiltonian {d : ℕ} {M : FiniteStateMFG d}
    (hT : 0 < M.horizon) (hA_ne : M.rateSet.Nonempty) (hA_comp : IsCompact M.rateSet)
    (hA_nn : M.rateSet ⊆ Ici 0)
    (hf_cont : ∀ x : Fin d, ContinuousOn (M.runningActionCost x) (AdmissibleRateVec M.rateSet x))
    (hγ : ∀ x : Fin d, ∀ p : EuclideanSpace ℝ (Fin d),
      IsOptimalRateSelector M.rateSet M.runningActionCost M.rateSelector x p)
    (hF_diff : ∀ x : Fin d, ∀ η ∈ probSimplexSet d, DifferentiableAt ℝ (M.runningMeanFieldCost x) η)
    (hg_diff : ∀ x : Fin d, ∀ η ∈ probSimplexSet d, DifferentiableAt ℝ (M.terminalCost x) η)
    (hF_lip : ∃ L_F : ℝ≥0, ∀ x : Fin d,
      LipschitzOnWith L_F (fderiv ℝ (M.runningMeanFieldCost x)) (probSimplexSet d))
    (hg_lip : ∃ L_g : ℝ≥0, ∀ x : Fin d,
      LipschitzOnWith L_g (fderiv ℝ (M.terminalCost x)) (probSimplexSet d))
    (hF_mono : IsLasryLionsMonotone M.runningMeanFieldCost)
    (hg_mono : IsLasryLionsMonotone M.terminalCost)
    (hH_c2 : ∀ x : Fin d, ContDiff ℝ 2 (M.hamiltonian x))
    (hH2_lip : ∃ L_H2 : ℝ≥0, ∀ x : Fin d,
      LipschitzWith L_H2 (fderiv ℝ (fderiv ℝ (M.hamiltonian x))))
    (hH_conc : ∃ C2H : ℝ, 0 < C2H ∧ ∀ x : Fin d, ∀ p : EuclideanSpace ℝ (Fin d),
      ∀ v ∈ gradSubspace x, fderiv ℝ (fderiv ℝ (M.hamiltonian x)) p v v ≤ -C2H * ‖v‖ ^ 2) :
    IsRegularMFG M := by
  obtain ⟨r₀, hr₀⟩ := id hA_ne
  obtain ⟨L_H2, hL_H2⟩ := hH2_lip
  obtain ⟨C2H, hC2H, hconc⟩ := hH_conc
  refine ⟨hT, hA_ne, hA_comp, hA_nn, hf_cont, hγ, hF_diff, hg_diff, hF_lip, hg_lip, hF_mono,
    hg_mono, M.oscBoundAt r₀, M.oscBoundAt r₀ + 1, C2H / 2, L_H2, half_pos hC2H, by linarith,
    ⟨r₀, hr₀, le_rfl⟩, fun x ↦ ⟨(hH_c2 x).contDiffOn, (hL_H2 x).lipschitzOnWith,
      fun p _ v hv ↦ by have hc := hconc x p v hv; linarith⟩⟩

/-- **Gomes–Mohr–Souza Envelope Identity**: whenever `M.hamiltonian x` is differentiable at
`p ∈ gradSubspace x` (for instance `p ∈ openGradBox d W' x ∩ gradSubspace x`),
`fderiv ℝ (M.hamiltonian x) p v = ⟪M.rateSelector x p, v⟫` for every `v ∈ gradSubspace x`. -/
theorem FiniteStateMFG.fderiv_hamiltonian_apply_eq_inner {d : ℕ} (M : FiniteStateMFG d)
    (hA_comp : IsCompact M.rateSet)
    (hf_cont : ∀ x : Fin d, ContinuousOn (M.runningActionCost x) (AdmissibleRateVec M.rateSet x))
    {x : Fin d} {p v : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ gradSubspace x) (hv : v ∈ gradSubspace x)
    (hγ : IsOptimalRateSelector M.rateSet M.runningActionCost M.rateSelector x p)
    (hdiff : DifferentiableAt ℝ (M.hamiltonian x) p) :
    fderiv ℝ (M.hamiltonian x) p v = ⟪M.rateSelector x p, v⟫ := by
  have hline : HasDerivAt (fun h : ℝ ↦ M.hamiltonian x (p + h • v))
      (fderiv ℝ (M.hamiltonian x) p v) 0 := by
    have harg : HasDerivAt (fun h : ℝ ↦ p + h • v) v 0 := by
      have h1 : HasDerivAt (fun h : ℝ ↦ p + h • v) (0 + (1 : ℝ) • v) 0 :=
        (hasDerivAt_const 0 p).add ((hasDerivAt_id' 0).smul_const v)
      simpa using h1
    have hdiff0 : HasFDerivAt (M.hamiltonian x) (fderiv ℝ (M.hamiltonian x) p) (p + (0 : ℝ) • v) :=
      by simpa using hdiff.hasFDerivAt
    have hcomp := hdiff0.comp_hasDerivAt 0 harg
    simpa [Function.comp_def] using hcomp
  have h_le : ∀ h : ℝ,
      M.hamiltonian x (p + h • v) ≤ M.hamiltonian x p + h * ⟪M.rateSelector x p, v⟫ := by
    intro h
    have hmem : p + h • v ∈ gradSubspace x :=
      (gradSubspace x).add_mem hp ((gradSubspace x).smul_mem h hv)
    have hup := M.hamiltonian_le hA_comp x (hf_cont x) (p + h • v) hγ.1
    rw [sum_erase_mul_eq_inner (M.rateSelector x p) hmem, inner_add_right, inner_smul_right] at hup
    rw [M.hamiltonian_eq_of_isOptimalRateSelector hp hγ]
    linarith
  have h_pos : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (M.hamiltonian x (p + h • v) - M.hamiltonian x p) / h ≤ ⟪M.rateSelector x p, v⟫ := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [div_le_iff₀ hh]
    linarith [h_le h]
  have h_neg : ∀ᶠ h in 𝓝[<] (0 : ℝ),
      ⟪M.rateSelector x p, v⟫ ≤ (M.hamiltonian x (p + h • v) - M.hamiltonian x p) / h := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : h < 0)
    rw [le_div_iff_of_neg hh]
    linarith [h_le h]
  have hslope_right :
      Tendsto (fun h : ℝ ↦ (M.hamiltonian x (p + h • v) - M.hamiltonian x p) / h)
        (𝓝[>] 0) (𝓝 (fderiv ℝ (M.hamiltonian x) p v)) := by
    have hs := hline.tendsto_slope_zero_right
    refine hs.congr fun h ↦ ?_
    simp [div_eq_inv_mul]
  have hslope_left :
      Tendsto (fun h : ℝ ↦ (M.hamiltonian x (p + h • v) - M.hamiltonian x p) / h)
        (𝓝[<] 0) (𝓝 (fderiv ℝ (M.hamiltonian x) p v)) := by
    have hs := hline.tendsto_slope_zero_left
    refine hs.congr fun h ↦ ?_
    simp [div_eq_inv_mul]
  exact le_antisymm (le_of_tendsto hslope_right h_pos) (ge_of_tendsto hslope_left h_neg)

/-- On `openGradBox d W' x ∩ gradSubspace x`, `M.rateSelector x` is locally Lipschitz (and globally
Lipschitz on `closedGradBox d W x ∩ gradSubspace x`) under `IsRegularMFG M`. -/
theorem FiniteStateMFG.lipschitzOnWith_rateSelector_of_isRegular {d : ℕ} {M : FiniteStateMFG d}
    (hreg : IsRegularMFG M) :
    ∃ W : ℝ, ∃ L_γ : ℝ≥0,
      (∃ r₀ ∈ M.rateSet, M.oscBoundAt r₀ ≤ W) ∧
      ∀ x : Fin d,
        LipschitzOnWith L_γ (M.rateSelector x) (closedGradBox d W x ∩ gradSubspace x) := by
  obtain ⟨_, _, hA_comp, _, hf_cont, hγ, _, _, _, _, _, _,
    W, W', C2H, L_H2, _, hWW', hr₀, hH_reg⟩ := hreg
  have hcompact_box : ∀ x : Fin d, IsCompact (closedGradBox d W x ∩ gradSubspace x) := by
    intro x
    have hclosed : IsClosed (closedGradBox d W x ∩ gradSubspace x) := by
      refine IsClosed.inter ?_ (gradSubspace x).isClosed_of_finiteDimensional
      have heq : closedGradBox d W x =
          ⋂ y ∈ (Finset.univ.erase x : Finset (Fin d)),
            (fun p : EuclideanSpace ℝ (Fin d) ↦ |p.ofLp y|) ⁻¹' Iic W := by
        ext p; simp [Finset.mem_erase]
      rw [heq]
      exact isClosed_biInter fun y _ ↦
        isClosed_Iic.preimage ((EuclideanSpace.proj y).continuous.abs)
    refine isCompact_of_isClosed_isBounded hclosed ?_
    rw [isBounded_iff_forall_norm_le]
    refine ⟨Real.sqrt (d : ℝ) * max W 0, fun p hp ↦ ?_⟩
    have hW0 : 0 ≤ max W 0 := le_max_right W 0
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq,
      mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ y : Fin d, (p.ofLp y) ^ 2
      _ ≤ ∑ _y : Fin d, (max W 0) ^ 2 := Finset.sum_le_sum fun y _ ↦ by
          by_cases hy : y = x
          · subst hy
            have hp0 : p.ofLp y = 0 := hp.2
            rw [hp0, zero_pow two_ne_zero]
            exact sq_nonneg _
          · rw [← sq_abs]
            exact sq_le_sq₀ (abs_nonneg _) hW0 |>.mpr ((hp.1 y hy).trans (le_max_left W 0))
      _ = (d : ℝ) * (max W 0) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hbound_x : ∀ x : Fin d, ∃ L_x : ℝ≥0,
      LipschitzOnWith L_x (M.rateSelector x) (closedGradBox d W x ∩ gradSubspace x) := by
    intro x
    obtain ⟨hH_c2, _, _⟩ := hH_reg x
    have hK_sub : closedGradBox d W x ∩ gradSubspace x ⊆ openGradBox d W' x :=
      inter_subset_left.trans (closedGradBox_subset_openGradBox hWW' x)
    have hK_conv : Convex ℝ (closedGradBox d W x ∩ gradSubspace x) :=
      (convex_closedGradBox d W x).inter (gradSubspace x).convex
    have hfderiv_c1 : ContDiffOn ℝ 1 (fderiv ℝ (M.hamiltonian x)) (openGradBox d W' x) :=
      hH_c2.fderiv_of_isOpen (isOpen_openGradBox d W' x) (by norm_num)
    have h2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ (M.hamiltonian x)))
        (closedGradBox d W x ∩ gradSubspace x) :=
      (hfderiv_c1.continuousOn_fderiv_of_isOpen (isOpen_openGradBox d W' x) (by norm_num)).mono
        hK_sub
    obtain ⟨C, hC⟩ := (hcompact_box x).exists_bound_of_continuousOn h2_cont
    have hdiff_on : ∀ p ∈ closedGradBox d W x ∩ gradSubspace x,
        HasFDerivWithinAt (fderiv ℝ (M.hamiltonian x))
          (fderiv ℝ (fderiv ℝ (M.hamiltonian x)) p) (closedGradBox d W x ∩ gradSubspace x) p :=
      fun p hp ↦ ((hfderiv_c1.differentiableOn one_ne_zero) p (hK_sub hp)).differentiableAt
        ((isOpen_openGradBox d W' x).mem_nhds (hK_sub hp)) |>.hasFDerivAt.hasFDerivWithinAt
    have hlip_df : LipschitzOnWith (max C 0).toNNReal (fderiv ℝ (M.hamiltonian x))
        (closedGradBox d W x ∩ gradSubspace x) :=
      hK_conv.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
        (f' := fderiv ℝ (fderiv ℝ (M.hamiltonian x)))
        (fun p hp ↦ hdiff_on p hp) (fun p hp ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right C 0)]
          exact (hC p hp).trans (le_max_left C 0))
    refine ⟨(2 * ((d : ℝ) + 1) * max C 0).toNNReal,
      LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    let dγ : EuclideanSpace ℝ (Fin d) := M.rateSelector x p - M.rateSelector x q
    have hdγ_sum : ∑ y : Fin d, dγ.ofLp y = 0 := by
      simp only [dγ, PiLp.sub_apply, Finset.sum_sub_distrib,
        sum_ofLp_eq_zero_of_mem_admissibleRateVec (hγ x p).1,
        sum_ofLp_eq_zero_of_mem_admissibleRateVec (hγ x q).1, sub_self]
    let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun y : Fin d ↦ dγ.ofLp y - dγ.ofLp x)
    have hv_mem : v ∈ gradSubspace x := by simp [v]
    have hv_inner : ⟪dγ, v⟫ = ‖dγ‖ ^ 2 := by
      rw [PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq]
      calc ∑ y : Fin d, ⟪dγ.ofLp y, v.ofLp y⟫
        _ = ∑ y : Fin d, dγ.ofLp y * (dγ.ofLp y - dγ.ofLp x) :=
            Finset.sum_congr rfl fun y _ ↦ by
              rw [RCLike.inner_apply, conj_trivial, mul_comm]
        _ = ∑ y : Fin d, ((dγ.ofLp y) ^ 2 - dγ.ofLp x * dγ.ofLp y) :=
            Finset.sum_congr rfl fun y _ ↦ by ring
        _ = ∑ y : Fin d, (dγ.ofLp y) ^ 2 - dγ.ofLp x * ∑ y : Fin d, dγ.ofLp y := by
            rw [Finset.sum_sub_distrib, Finset.mul_sum]
        _ = ∑ y : Fin d, (dγ.ofLp y) ^ 2 := by rw [hdγ_sum, mul_zero, sub_zero]
    have hv_norm : ‖v‖ ≤ 2 * ((d : ℝ) + 1) * ‖dγ‖ := by
      have hcoord : ∀ y : Fin d, |dγ.ofLp y| ≤ ‖dγ‖ := fun y ↦ by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le dγ y
      have hsq : ‖v‖ ^ 2 ≤ (2 * ((d : ℝ) + 1) * ‖dγ‖) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        calc ∑ y : Fin d, (v.ofLp y) ^ 2
          _ ≤ ∑ _y : Fin d, (2 * ‖dγ‖) ^ 2 := Finset.sum_le_sum fun y _ ↦ by
              have hsq' : (dγ.ofLp y - dγ.ofLp x) ^ 2 ≤ (2 * ‖dγ‖) ^ 2 := by
                rw [← sq_abs]
                exact sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr
                  ((abs_sub _ _).trans (by linarith [hcoord y, hcoord x]))
              exact hsq'
          _ = 4 * (d : ℝ) * ‖dγ‖ ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          _ ≤ (2 * ((d : ℝ) + 1) * ‖dγ‖) ^ 2 := by
              have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
              nlinarith [sq_nonneg ‖dγ‖]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have hdiff_p : DifferentiableAt ℝ (M.hamiltonian x) p :=
      ((hH_c2.differentiableOn (by norm_num) p (hK_sub hp)).differentiableAt
        ((isOpen_openGradBox d W' x).mem_nhds (hK_sub hp)))
    have hdiff_q : DifferentiableAt ℝ (M.hamiltonian x) q :=
      ((hH_c2.differentiableOn (by norm_num) q (hK_sub hq)).differentiableAt
        ((isOpen_openGradBox d W' x).mem_nhds (hK_sub hq)))
    have hinner_diff : ⟪dγ, v⟫ =
        (fderiv ℝ (M.hamiltonian x) p - fderiv ℝ (M.hamiltonian x) q) v := by
      simp only [dγ, inner_sub_left, sub_apply]
      rw [M.fderiv_hamiltonian_apply_eq_inner hA_comp hf_cont hp.2 hv_mem (hγ x p) hdiff_p,
        M.fderiv_hamiltonian_apply_eq_inner hA_comp hf_cont hq.2 hv_mem (hγ x q) hdiff_q]
    have hbound_sq : ‖dγ‖ ^ 2 ≤ max C 0 * ‖p - q‖ * (2 * ((d : ℝ) + 1) * ‖dγ‖) := by
      calc ‖dγ‖ ^ 2
        _ = (fderiv ℝ (M.hamiltonian x) p - fderiv ℝ (M.hamiltonian x) q) v := by
            rw [← hinner_diff, hv_inner]
        _ ≤ ‖(fderiv ℝ (M.hamiltonian x) p - fderiv ℝ (M.hamiltonian x) q) v‖ := le_abs_self _
        _ ≤ ‖fderiv ℝ (M.hamiltonian x) p - fderiv ℝ (M.hamiltonian x) q‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (max C 0 * ‖p - q‖) * (2 * ((d : ℝ) + 1) * ‖dγ‖) := by
            refine mul_le_mul ?_ hv_norm (norm_nonneg _)
              (mul_nonneg (le_max_right C 0) (norm_nonneg _))
            have hdist := hlip_df.dist_le_mul p hp q hq
            simpa only [dist_eq_norm, Real.coe_toNNReal _ (le_max_right C 0)] using hdist
    by_cases hdγ0 : ‖dγ‖ = 0
    · rw [hdγ0]; positivity
    · have hpos : 0 < ‖dγ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hdγ0)
      nlinarith
  choose L_x hL_x using hbound_x
  refine ⟨W, Finset.univ.sup L_x, hr₀, fun x ↦ ?_⟩
  exact (hL_x x).weaken (Finset.le_sup (Finset.mem_univ x))

/-- Concavity Taylor inequality used in uniqueness and stability proofs:
for `p, q ∈ closedGradBox d W x ∩ gradSubspace x` under `IsRegularMFG M`,
`M.hamiltonian x q - M.hamiltonian x p - ⟪M.rateSelector x p, q - p⟫ ≤ -C2H * ‖q - p‖ ^ 2`. -/
theorem FiniteStateMFG.hamiltonian_sub_inner_rateSelector_le {d : ℕ} {M : FiniteStateMFG d}
    (hA_comp : IsCompact M.rateSet)
    (hf_cont : ∀ x : Fin d, ContinuousOn (M.runningActionCost x) (AdmissibleRateVec M.rateSet x))
    (hγ : ∀ x p, IsOptimalRateSelector M.rateSet M.runningActionCost M.rateSelector x p)
    {x : Fin d} {W W' C2H : ℝ} (hWW' : W < W')
    (hH_c2 : ContDiffOn ℝ 2 (M.hamiltonian x) (openGradBox d W' x))
    (hH_conc : ∀ z ∈ closedGradBox d W x, ∀ v ∈ gradSubspace x,
      fderiv ℝ (fderiv ℝ (M.hamiltonian x)) z v v ≤ -2 * C2H * ‖v‖ ^ 2)
    {p q : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ closedGradBox d W x ∩ gradSubspace x)
    (hq : q ∈ closedGradBox d W x ∩ gradSubspace x) :
    M.hamiltonian x q - M.hamiltonian x p - ⟪M.rateSelector x p, q - p⟫ ≤ -C2H * ‖q - p‖ ^ 2 := by
  let v : EuclideanSpace ℝ (Fin d) := q - p
  have hv_mem : v ∈ gradSubspace x := (gradSubspace x).sub_mem hq.2 hp.2
  have hK_conv : Convex ℝ (closedGradBox d W x ∩ gradSubspace x) :=
    (convex_closedGradBox d W x).inter (gradSubspace x).convex
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, p + t • v ∈ closedGradBox d W x ∩ gradSubspace x := by
    intro t ht
    have hcomb : (1 - t) • p + t • q = p + t • v := by simp only [v]; module
    rw [← hcomb]
    exact hK_conv hp hq (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hseg_open : ∀ t ∈ Icc (0 : ℝ) 1, p + t • v ∈ openGradBox d W' x :=
    fun t ht ↦ closedGradBox_subset_openGradBox hWW' x (hseg t ht).1
  let φ : ℝ → ℝ := fun t ↦ M.hamiltonian x (p + t • v)
  let φ' : ℝ → ℝ := fun t ↦ fderiv ℝ (M.hamiltonian x) (p + t • v) v
  let φ'' : ℝ → ℝ := fun t ↦ fderiv ℝ (fderiv ℝ (M.hamiltonian x)) (p + t • v) v v
  have harg_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ p + s • v) v t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ p + s • v) (0 + (1 : ℝ) • v) t :=
      (hasDerivAt_const t p).add ((hasDerivAt_id' t).smul_const v)
    simpa using h1
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hdiff : DifferentiableAt ℝ (M.hamiltonian x) (p + t • v) :=
      (hH_c2.differentiableOn (by norm_num) (p + t • v) (hseg_open t ht)).differentiableAt
        ((isOpen_openGradBox d W' x).mem_nhds (hseg_open t ht))
    exact hdiff.hasFDerivAt.comp_hasDerivAt t (harg_deriv t)
  have hφ'_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t := fun t ht ↦ by
    have hc1 : ContDiffOn ℝ 1 (fderiv ℝ (M.hamiltonian x)) (openGradBox d W' x) :=
      hH_c2.fderiv_of_isOpen (isOpen_openGradBox d W' x) (by norm_num)
    have hdiff1 : DifferentiableAt ℝ (fderiv ℝ (M.hamiltonian x)) (p + t • v) :=
      (hc1.differentiableOn one_ne_zero (p + t • v) (hseg_open t ht)).differentiableAt
        ((isOpen_openGradBox d W' x).mem_nhds (hseg_open t ht))
    have hcomp := hdiff1.hasFDerivAt.comp_hasDerivAt t (harg_deriv t)
    have hconst : HasDerivAt (fun _ : ℝ ↦ v) 0 t := hasDerivAt_const t v
    have hclm := hcomp.clm_apply hconst
    convert hclm using 1
    · rfl
    · simp; rfl
  let ψ : ℝ → ℝ := fun t ↦ φ t - φ 0 - φ' 0 * t + C2H * ‖v‖ ^ 2 * t ^ 2
  have hψ_0 : ψ 0 = 0 := by simp [ψ]
  let ψ' : ℝ → ℝ := fun t ↦ φ' t - φ' 0 + 2 * C2H * ‖v‖ ^ 2 * t
  have hψ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ φ s - φ 0 - φ' 0 * s) (φ' t - φ' 0) t := by
      have ha := ((hφ_deriv t ht).sub_const (φ 0)).sub ((hasDerivAt_id' t).const_mul (φ' 0))
      convert ha using 1; simp
    have h2 : HasDerivAt (fun s : ℝ ↦ C2H * ‖v‖ ^ 2 * s ^ 2) (2 * C2H * ‖v‖ ^ 2 * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul (C2H * ‖v‖ ^ 2) using 1
      ring
    convert h1.add h2 using 1
  have hψ'_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ' (φ'' t + 2 * C2H * ‖v‖ ^ 2) t :=
    fun t ht ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ φ' s - φ' 0) (φ'' t) t := (hφ'_deriv t ht).sub_const (φ' 0)
      have h2 : HasDerivAt (fun s : ℝ ↦ 2 * C2H * ‖v‖ ^ 2 * s) (2 * C2H * ‖v‖ ^ 2) t := by
        simpa using (hasDerivAt_id' t).const_mul (2 * C2H * ‖v‖ ^ 2)
      convert h1.add h2 using 1
  have hψ'_nonpos : ∀ t ∈ Icc (0 : ℝ) 1, ψ' t ≤ 0 := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [ψ']
    have hd_nonpos : ∀ s ∈ interior (Icc (0 : ℝ) t), φ'' s + 2 * C2H * ‖v‖ ^ 2 ≤ 0 := fun s hs ↦ by
      rw [interior_Icc] at hs
      have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      linarith [hH_conc (p + s • v) (hseg s hs_mem).1 v hv_mem]
    have hcont : ContinuousOn ψ' (Icc (0 : ℝ) t) := fun s hs ↦
      (hψ'_deriv s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt
    have hanti : AntitoneOn ψ' (Icc (0 : ℝ) t) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hcont
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact (hψ'_deriv s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivWithinAt)
        hd_nonpos
    have h0 : ψ' 0 = 0 := by simp [ψ']
    exact h0 ▸ hanti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
  have hψ_nonpos : ψ 1 ≤ 0 := by
    have hcont : ContinuousOn ψ (Icc (0 : ℝ) 1) := fun s hs ↦
      (hψ_deriv s hs).continuousAt.continuousWithinAt
    have hanti : AntitoneOn ψ (Icc (0 : ℝ) 1) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) hcont
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact (hψ_deriv s (Ioo_subset_Icc_self hs)).hasDerivWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact hψ'_nonpos s (Ioo_subset_Icc_self hs))
    exact hψ_0 ▸ hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hp_open : p ∈ openGradBox d W' x :=
    closedGradBox_subset_openGradBox hWW' x hp.1
  have hdiff_p : DifferentiableAt ℝ (M.hamiltonian x) p :=
    (hH_c2.differentiableOn (by norm_num) p hp_open).differentiableAt
      ((isOpen_openGradBox d W' x).mem_nhds hp_open)
  have hφ'0 : φ' 0 = ⟪M.rateSelector x p, v⟫ := by
    simpa [φ'] using
      M.fderiv_hamiltonian_apply_eq_inner hA_comp hf_cont hp.2 hv_mem (hγ x p) hdiff_p
  dsimp only [ψ, φ] at hψ_nonpos
  simp only [zero_smul, add_zero, one_smul, mul_one, one_pow] at hψ_nonpos
  have hpv : p + v = q := by simp [v]
  rw [hpv, hφ'0] at hψ_nonpos
  linarith

/-- Pure data structure for a terminal-cost-parametrized family of finite-state MFGs with
parameters `κ ∈ paramSet ⊆ EuclideanSpace ℝ (Fin k)`. -/
@[ext]
structure ParametricMFGFamily (d k : ℕ) where
  /-- Terminal time horizon `T`. -/
  horizon : ℝ
  /-- Set of admissible off-diagonal transition rates. -/
  rateSet : Set ℝ
  /-- Running action cost `f(x, a)`. -/
  runningActionCost : Fin d → EuclideanSpace ℝ (Fin d) → ℝ
  /-- Running mean-field cost `F(x, η)`. -/
  runningMeanFieldCost : Fin d → EuclideanSpace ℝ (Fin d) → ℝ
  /-- Parameter domain `𝒦 ⊆ EuclideanSpace ℝ (Fin k)`. -/
  paramSet : Set (EuclideanSpace ℝ (Fin k))
  /-- Parametrized terminal cost `g_κ(x, η)`. -/
  paramTerminalCost : EuclideanSpace ℝ (Fin k) → Fin d → EuclideanSpace ℝ (Fin d) → ℝ
  /-- Optimal rate selector `γ*(x, p)`. -/
  rateSelector : Fin d → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)

/-- Instantiate a `ParametricMFGFamily d k` at parameter `κ` as a `FiniteStateMFG d`. -/
def ParametricMFGFamily.toMFG {d k : ℕ} (family : ParametricMFGFamily d k)
    (κ : EuclideanSpace ℝ (Fin k)) : FiniteStateMFG d where
  horizon := family.horizon
  rateSet := family.rateSet
  runningActionCost := family.runningActionCost
  runningMeanFieldCost := family.runningMeanFieldCost
  terminalCost := family.paramTerminalCost κ
  rateSelector := family.rateSelector

/-- Horizon projection of `ParametricMFGFamily.toMFG`. -/
@[simp, grind =]
theorem ParametricMFGFamily.toMFG_horizon {d k : ℕ} (family : ParametricMFGFamily d k)
    (κ : EuclideanSpace ℝ (Fin k)) : (family.toMFG κ).horizon = family.horizon := rfl

/-- Rate-set projection of `ParametricMFGFamily.toMFG`. -/
@[simp, grind =]
theorem ParametricMFGFamily.toMFG_rateSet {d k : ℕ} (family : ParametricMFGFamily d k)
    (κ : EuclideanSpace ℝ (Fin k)) : (family.toMFG κ).rateSet = family.rateSet := rfl

/-- Running action-cost projection of `ParametricMFGFamily.toMFG`. -/
@[simp, grind =]
theorem ParametricMFGFamily.toMFG_runningActionCost {d k : ℕ} (family : ParametricMFGFamily d k)
    (κ : EuclideanSpace ℝ (Fin k)) :
    (family.toMFG κ).runningActionCost = family.runningActionCost := rfl

/-- Running mean-field cost projection of `ParametricMFGFamily.toMFG`. -/
@[simp, grind =]
theorem ParametricMFGFamily.toMFG_runningMeanFieldCost {d k : ℕ} (family : ParametricMFGFamily d k)
    (κ : EuclideanSpace ℝ (Fin k)) :
    (family.toMFG κ).runningMeanFieldCost = family.runningMeanFieldCost := rfl

/-- Terminal cost projection of `ParametricMFGFamily.toMFG`. -/
@[simp, grind =]
theorem ParametricMFGFamily.toMFG_terminalCost {d k : ℕ} (family : ParametricMFGFamily d k)
    (κ : EuclideanSpace ℝ (Fin k)) :
    (family.toMFG κ).terminalCost = family.paramTerminalCost κ := rfl

/-- Optimal rate-selector projection of `ParametricMFGFamily.toMFG`. -/
@[simp, grind =]
theorem ParametricMFGFamily.toMFG_rateSelector {d k : ℕ} (family : ParametricMFGFamily d k)
    (κ : EuclideanSpace ℝ (Fin k)) :
    (family.toMFG κ).rateSelector = family.rateSelector := rfl

/-- Standing Assumption 2.2 for a parametrized terminal-cost family `ParametricMFGFamily d k`:
compact parameter set `family.paramSet`, uniform `IsRegularMFG (family.toMFG κ)` across
`κ ∈ family.paramSet` (with uniform bounds `W, W', C2H, L_H2, L_g` independent of `κ`), and
uniform Lipschitz continuity of `κ ↦ family.paramTerminalCost κ x η` on `family.paramSet`. -/
def IsParametricRegular {d k : ℕ} (family : ParametricMFGFamily d k) : Prop :=
  IsCompact family.paramSet ∧
    0 < family.horizon ∧
    family.rateSet.Nonempty ∧
    IsCompact family.rateSet ∧
    family.rateSet ⊆ Ici 0 ∧
    (∀ x : Fin d,
      ContinuousOn (family.runningActionCost x) (AdmissibleRateVec family.rateSet x)) ∧
    (∀ x : Fin d, ∀ p : EuclideanSpace ℝ (Fin d),
      IsOptimalRateSelector family.rateSet family.runningActionCost family.rateSelector x p) ∧
    (∀ x : Fin d, ∀ η ∈ probSimplexSet d,
      DifferentiableAt ℝ (family.runningMeanFieldCost x) η) ∧
    (∃ L_F : ℝ≥0, ∀ x : Fin d,
      LipschitzOnWith L_F (fderiv ℝ (family.runningMeanFieldCost x)) (probSimplexSet d)) ∧
    IsLasryLionsMonotone family.runningMeanFieldCost ∧
    (∃ L_g : ℝ≥0, ∀ κ ∈ family.paramSet, ∀ x : Fin d,
      (∀ η ∈ probSimplexSet d, DifferentiableAt ℝ (family.paramTerminalCost κ x) η) ∧
      LipschitzOnWith L_g (fderiv ℝ (family.paramTerminalCost κ x)) (probSimplexSet d)) ∧
    (∀ κ ∈ family.paramSet, IsLasryLionsMonotone (family.paramTerminalCost κ)) ∧
    (∃ W W' C2H : ℝ, ∃ L_H2 : ℝ≥0,
      0 < C2H ∧
      W < W' ∧
      (∃ r₀ ∈ family.rateSet, ∀ κ ∈ family.paramSet, (family.toMFG κ).oscBoundAt r₀ ≤ W) ∧
      ∀ κ ∈ family.paramSet, ∀ x : Fin d,
        ContDiffOn ℝ 2 ((family.toMFG κ).hamiltonian x) (openGradBox d W' x) ∧
        LipschitzOnWith L_H2 (fderiv ℝ (fderiv ℝ ((family.toMFG κ).hamiltonian x)))
          (closedGradBox d W x) ∧
        ∀ p ∈ closedGradBox d W x, ∀ v ∈ gradSubspace x,
          fderiv ℝ (fderiv ℝ ((family.toMFG κ).hamiltonian x)) p v v ≤ -2 * C2H * ‖v‖ ^ 2) ∧
    ∃ C_κ : ℝ, 0 < C_κ ∧
      ∀ κ₁ ∈ family.paramSet, ∀ κ₂ ∈ family.paramSet, ∀ x : Fin d, ∀ η ∈ probSimplexSet d,
        |family.paramTerminalCost κ₁ x η - family.paramTerminalCost κ₂ x η| ≤ C_κ * ‖κ₁ - κ₂‖

/-- Every parameter `κ ∈ family.paramSet` in a regular parametrized family satisfies
`IsRegularMFG (family.toMFG κ)`. -/
theorem IsParametricRegular.isRegularMFG {d k : ℕ} {family : ParametricMFGFamily d k}
    (hreg : IsParametricRegular family) {κ : EuclideanSpace ℝ (Fin k)} (hκ : κ ∈ family.paramSet) :
    IsRegularMFG (family.toMFG κ) := by
  obtain ⟨_, hT, hA_ne, hA_comp, hA_nonneg, hf_cont, hγ, hF_diff, hF_lip, hF_mono,
    ⟨L_g, hg⟩, hg_mono, ⟨W, W', C2H, L_H2, hC2H, hWW', ⟨r₀, hr₀, hr₀_bound⟩, hH⟩, _⟩ := hreg
  refine ⟨hT, hA_ne, hA_comp, hA_nonneg, hf_cont, hγ, hF_diff, fun x ↦ (hg κ hκ x).1,
    hF_lip, ⟨L_g, fun x ↦ (hg κ hκ x).2⟩, hF_mono, hg_mono κ hκ,
    W, W', C2H, L_H2, hC2H, hWW', ⟨r₀, hr₀, hr₀_bound κ hκ⟩, fun x ↦ hH κ hκ x⟩

/-! ## 5. Time Discretization Grid -/

/-- Time grid `t_i = i * (T / N)` for `i : Fin (N + 1)` on `[0, T]`. -/
noncomputable def discreteTimeGrid (T : ℝ) (N : ℕ) (i : Fin (N + 1)) : ℝ :=
  (i : ℝ) * (T / (N : ℝ))

/-- Defining equality for `discreteTimeGrid`. -/
theorem discreteTimeGrid_def (T : ℝ) (N : ℕ) (i : Fin (N + 1)) :
    discreteTimeGrid T N i = (i : ℝ) * (T / (N : ℝ)) := rfl

/-- Step size `Δt = T / N` for an `N`-step discretization on `[0, T]`. -/
noncomputable def discreteStepSize (T : ℝ) (N : ℕ) : ℝ :=
  T / (N : ℝ)

/-- Defining equality for `discreteStepSize`. -/
theorem discreteStepSize_def (T : ℝ) (N : ℕ) :
    discreteStepSize T N = T / (N : ℝ) := rfl

end Papers.arxiv_2602_13169

