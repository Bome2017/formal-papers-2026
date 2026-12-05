module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Leung, "Shifted Lévy's Dragon
   Curve and Directed Graph", arXiv:2605.02988 (v1), https://arxiv.org/abs/2605.02988. Original
   paper copyright (c) 2026 Jonathan Leung, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2605_02988.BinaryAndGraphs
public import Papers.arxiv_2605_02988.SelfSimilarDeRham

import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Revolving Power-Series Representation of Lévy's Dragon Curve

This module formalizes Kawamura's explicit binary power-series formula for the continuous de Rham
parameterization of Lévy's dragon curve, its quarter-turn revolving power-series forms, and the
characterizations of Lévy's dragon curve $L$ via the 8-vertex directed graph $\mathcal{G}_1$ and
the Generalized Revolving Condition $\mathrm{GRC}(\pi / 2)$ from Section 3 of Jonathan Leung,
*Shifted Lévy's Dragon Curve and Directed Graph* (`arXiv:2605.02988v1`), proved in Lean with
standard axioms:

1. **Kawamura's explicit binary series**: for any complex contraction parameters $\|\alpha\| < 1$
   and $\|1 - \alpha\| < 1$, the binary series with general term
   $\omega_{m+1}(x)\,\alpha^{m + 1 - q(x, m)}(1 - \alpha)^{q(x, m)}$ converges absolutely and
   uniformly to the unique continuous (and unique bounded) solution of the parametric de Rham
   functional equation $f(x) = \alpha f(2x)$ ($0 \le x < 1/2$),
   $f(x) = (1 - \alpha) f(2x - 1) + \alpha$ ($1/2 \le x \le 1$). Specializing to
   $\alpha = (1 - i)/2$ yields Kawamura's series representation of `levyCurve`.
2. **Revolving power-series identities**: using $i \alpha = 1 - \alpha$ and $\alpha^{-1} = 1 + i$,
   `kawamuraTerm` is rewritten in terms of $\alpha^{m+1} i^{q(x, m)}$,
   $(1 + i)^{-(m+1)} i^{q(x, m)}$, and the revolving digit sequence `levyDigitSeq₁`.
3. **Directed-graph $\mathcal{G}_1$ and $\mathrm{GRC}(\pi / 2)$ characterizations of $L$**:
   every sequence following $\mathcal{G}_1$ or satisfying $\mathrm{GRC}(\pi / 2)$ defines a
   convergent power series in `levyAlpha`, the symbolic series map `revolvingSeriesMap₁` on
   $\mathbb{N} \to \mathrm{Fin}\,2$ is continuous, `seqCons`-equivariant, equal to
   `ifsCodingLimit`, and has range equal to `levyDragon`, yielding the exact characterizations of
   $L$ by sequences following $\mathcal{G}_1$ and by sequences satisfying $\mathrm{GRC}(\pi / 2)$.

## Main declarations

- `Papers.arxiv_2605_02988.paramKawamuraTerm`,
  `Papers.arxiv_2605_02988.summable_paramKawamuraTerm`,
  `Papers.arxiv_2605_02988.isBounded_range_tsum_paramKawamuraTerm`,
  `Papers.arxiv_2605_02988.isDeRhamSolution_tsum_paramKawamuraTerm`,
  `Papers.arxiv_2605_02988.existsUnique_continuous_paramDeRham`,
  `Papers.arxiv_2605_02988.eq_tsum_paramKawamuraTerm_of_isDeRhamSolution`: general complex
  parametric Kawamura series and bounded/continuous de Rham uniqueness.
- `Papers.arxiv_2605_02988.kawamuraTerm`,
  `Papers.arxiv_2605_02988.summable_kawamuraTerm`,
  `Papers.arxiv_2605_02988.hasSum_kawamuraTerm`,
  `Papers.arxiv_2605_02988.levyCurve_eq_tsum_kawamura`: Kawamura's explicit binary series for
  `levyCurve`.
- `Papers.arxiv_2605_02988.kawamuraTerm_eq_revolving`,
  `Papers.arxiv_2605_02988.kawamuraTerm_eq_one_add_I_zpow`,
  `Papers.arxiv_2605_02988.kawamuraTerm_eq_levyDigitSeq₁`,
  `Papers.arxiv_2605_02988.levyCurve_eq_tsum_revolving`,
  `Papers.arxiv_2605_02988.levyCurve_eq_tsum_one_add_I_zpow`,
  `Papers.arxiv_2605_02988.hasSum_levyDigitSeq₁`,
  `Papers.arxiv_2605_02988.levyCurve_eq_tsum_levyDigitSeq₁`: revolving power-series forms of
  `levyCurve`.
- `Papers.arxiv_2605_02988.summable_of_followsGraphG₁`,
  `Papers.arxiv_2605_02988.summable_of_satisfiesGRC_pi_div_two`,
  `Papers.arxiv_2605_02988.revolvingSeriesMap₁`,
  `Papers.arxiv_2605_02988.continuous_revolvingSeriesMap₁`,
  `Papers.arxiv_2605_02988.revolvingSeriesMap₁_seqCons_zero`,
  `Papers.arxiv_2605_02988.revolvingSeriesMap₁_seqCons_one`,
  `Papers.arxiv_2605_02988.range_revolvingSeriesMap₁_eq_levyDragon`,
  `Papers.arxiv_2605_02988.levyDragon_eq_setOf_followsGraphG₁`,
  `Papers.arxiv_2605_02988.levyDragon_eq_setOf_hasSum_followsGraphG₁`,
  `Papers.arxiv_2605_02988.levyDragon_eq_setOf_satisfiesGRC_pi_div_two`: $\mathcal{G}_1$ and
  $\mathrm{GRC}(\pi / 2)$ power-series characterizations of `levyDragon`.

## Source correspondence

Corresponds to `main.tex`:
- Section 3, parametric remark and `\label{kiko-levy}` (lines 332–340): `paramKawamuraTerm`,
  `paramKawamuraTerm_def`, `paramKawamuraTerm_apply`, `summable_paramKawamuraTerm`,
  `isBounded_range_tsum_paramKawamuraTerm`, `isDeRhamSolution_tsum_paramKawamuraTerm`,
  `existsUnique_continuous_paramDeRham`, `eq_tsum_paramKawamuraTerm_of_isDeRhamSolution`,
  `continuous_tsum_paramKawamuraTerm`, `kawamuraTerm`, `kawamuraTerm_def`, `kawamuraTerm_apply`,
  `summable_kawamuraTerm`, `hasSum_kawamuraTerm`, `levyCurve_eq_tsum_kawamura`.
- Section 3, `\label{kiko-levy-2}` (lines 342–350): `kawamuraTerm_eq_revolving`,
  `kawamuraTerm_eq_one_add_I_zpow`, `kawamuraTerm_eq_levyDigitSeq₁`,
  `levyCurve_eq_tsum_revolving`, `levyCurve_eq_tsum_one_add_I_zpow`, `hasSum_levyDigitSeq₁`,
  `levyCurve_eq_tsum_levyDigitSeq₁`.
- Section 1 (lines 190–194) and Section 3, `\label{L-revolving}` (lines 381–388):
  `summable_of_followsGraphG₁`, `summable_of_satisfiesGRC_pi_div_two`, `revolvingSeriesMap₁`,
  `revolvingSeriesMap₁_def`, `continuous_revolvingSeriesMap₁`,
  `revolvingSeriesMap₁_seqCons_zero`, `revolvingSeriesMap₁_seqCons_one`,
  `revolvingSeriesMap₁_eq_ifsCodingLimit`, `range_revolvingSeriesMap₁_eq_levyDragon`,
  `levyDragon_eq_setOf_followsGraphG₁`, `levyDragon_eq_setOf_hasSum_followsGraphG₁`,
  `levyDragon_eq_setOf_satisfiesGRC_pi_div_two`,
  `levyDragon_eq_setOf_satisfiesGRC_pi_div_two_one_add_I_zpow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_02988

open Filter Set TopologicalSpace
open scoped NNReal Topology

/-! ### 1. Kawamura's Explicit Binary Power Series -/

/-- General complex-parameter Kawamura series term
$\omega_{m+1}(x)\,\alpha^{m + 1 - q(x, m)}(1 - \alpha)^{q(x, m)}$ for $x \in [0, 1]$ and
$m \in \mathbb{N}$. -/
noncomputable def paramKawamuraTerm (α : ℂ) (x : unitInterval) (m : ℕ) : ℂ :=
  (binaryDigit x (m + 1) : ℂ) * α ^ (m + 1 - onesCount x m) * (1 - α) ^ onesCount x m

/-- Definitional equality for `paramKawamuraTerm`. -/
lemma paramKawamuraTerm_def :
    paramKawamuraTerm = fun (α : ℂ) (x : unitInterval) (m : ℕ) ↦
      (binaryDigit x (m + 1) : ℂ) * α ^ (m + 1 - onesCount x m) * (1 - α) ^ onesCount x m := by
  rfl

/-- Pointwise evaluation of `paramKawamuraTerm`. -/
@[simp, grind =]
lemma paramKawamuraTerm_apply (α : ℂ) (x : unitInterval) (m : ℕ) :
    paramKawamuraTerm α x m =
      (binaryDigit x (m + 1) : ℂ) * α ^ (m + 1 - onesCount x m) * (1 - α) ^ onesCount x m := by
  rfl

/-- Norm bound
$\|\text{`paramKawamuraTerm`}\ \alpha\ x\ m\| \le \max(\|\alpha\|, \|1 - \alpha\|)^{m+1}$. -/
lemma norm_paramKawamuraTerm_le (α : ℂ) (x : unitInterval) (m : ℕ) :
    ‖paramKawamuraTerm α x m‖ ≤ (max ‖α‖ ‖1 - α‖) ^ (m + 1) := by
  let r : ℝ := max ‖α‖ ‖1 - α‖
  have hdigit : ‖(binaryDigit x (m + 1) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_natCast]
    exact_mod_cast binaryDigit_le_one x (m + 1)
  have hpow₁ : ‖α ^ (m + 1 - onesCount x m)‖ ≤ r ^ (m + 1 - onesCount x m) := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg α) (le_max_left _ _) _
  have hpow₂ : ‖(1 - α) ^ onesCount x m‖ ≤ r ^ onesCount x m := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg (1 - α)) (le_max_right _ _) _
  have hexp : m + 1 - onesCount x m + onesCount x m = m + 1 :=
    Nat.sub_add_cancel (Nat.le_succ_of_le (onesCount_le x m))
  rw [paramKawamuraTerm_apply, norm_mul, norm_mul]
  calc ‖(binaryDigit x (m + 1) : ℂ)‖ * ‖α ^ (m + 1 - onesCount x m)‖ * ‖(1 - α) ^ onesCount x m‖
      ≤ 1 * r ^ (m + 1 - onesCount x m) * r ^ (onesCount x m) := by
        gcongr
    _ = r ^ (m + 1 - onesCount x m + onesCount x m) := by rw [one_mul, ← pow_add]
    _ = r ^ (m + 1) := by rw [hexp]

private lemma summable_pow_succ_of_lt_one {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Summable (fun m : ℕ ↦ r ^ (m + 1)) := by
  simpa only [pow_succ'] using (summable_geometric_of_lt_one hr₀ hr₁).mul_left r

/-- For $\|\alpha\| < 1$ and $\|1 - \alpha\| < 1$, `paramKawamuraTerm α x` is summable for every
$x \in [0, 1]$. -/
theorem summable_paramKawamuraTerm {α : ℂ} (hα : ‖α‖ < 1) (h1α : ‖1 - α‖ < 1)
    (x : unitInterval) : Summable (paramKawamuraTerm α x) := by
  have hr₀ : 0 ≤ max ‖α‖ ‖1 - α‖ := le_trans (norm_nonneg α) (le_max_left _ _)
  have hr₁ : max ‖α‖ ‖1 - α‖ < 1 := max_lt hα h1α
  exact Summable.of_norm_bounded (summable_pow_succ_of_lt_one hr₀ hr₁)
    (norm_paramKawamuraTerm_le α x)

/-- Uniform boundedness on $[0, 1]$ of the parametric Kawamura series
$x \mapsto \sum_{m=0}^\infty \text{`paramKawamuraTerm`}\ \alpha\ x\ m$. -/
theorem isBounded_range_tsum_paramKawamuraTerm {α : ℂ} (hα : ‖α‖ < 1) (h1α : ‖1 - α‖ < 1) :
    Bornology.IsBounded (Set.range fun x : unitInterval ↦ ∑' m : ℕ, paramKawamuraTerm α x m) := by
  let r : ℝ := max ‖α‖ ‖1 - α‖
  have hsum_r : Summable (fun m : ℕ ↦ r ^ (m + 1)) :=
    summable_pow_succ_of_lt_one (le_trans (norm_nonneg α) (le_max_left _ _)) (max_lt hα h1α)
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
  refine ⟨∑' m : ℕ, r ^ (m + 1), ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖∑' m : ℕ, paramKawamuraTerm α x m‖
      ≤ ∑' m : ℕ, ‖paramKawamuraTerm α x m‖ :=
        norm_tsum_le_tsum_norm (summable_paramKawamuraTerm hα h1α x).norm
    _ ≤ ∑' m : ℕ, r ^ (m + 1) :=
        (summable_paramKawamuraTerm hα h1α x).norm.tsum_le_tsum (norm_paramKawamuraTerm_le α x)
          hsum_r

private lemma paramKawamuraTerm_zero_of_lt_half (α : ℂ) {x : unitInterval}
    (hx : (x : ℝ) < 1 / 2) : paramKawamuraTerm α x 0 = 0 := by
  rw [paramKawamuraTerm_apply, zero_add, binaryDigit_one_of_lt_half hx, Nat.cast_zero, zero_mul,
    zero_mul]

private lemma paramKawamuraTerm_succ_of_lt_half (α : ℂ) {x : unitInterval}
    (hx : (x : ℝ) < 1 / 2) (m : ℕ) :
    paramKawamuraTerm α x (m + 1) = α * paramKawamuraTerm α (deRhamLeft hx.le) m := by
  let y : unitInterval := deRhamLeft hx.le
  have hdig : binaryDigit x (m + 2) = binaryDigit y (m + 1) :=
    binaryDigit_succ_of_lt_half hx (coe_deRhamLeft hx.le) (Nat.le_add_left 1 m)
  have hones : onesCount x (m + 1) = onesCount y m :=
    onesCount_succ_of_lt_half hx (coe_deRhamLeft hx.le) m
  have hexp : m + 2 - onesCount y m = m + 1 - onesCount y m + 1 := by
    have := onesCount_le y m; omega
  rw [paramKawamuraTerm_apply, paramKawamuraTerm_apply]
  change (binaryDigit x (m + 2) : ℂ) * α ^ (m + 2 - onesCount x (m + 1)) *
      (1 - α) ^ onesCount x (m + 1) =
    α * ((binaryDigit y (m + 1) : ℂ) * α ^ (m + 1 - onesCount y m) * (1 - α) ^ onesCount y m)
  rw [hdig, hones, hexp, pow_succ']
  ring

private lemma paramKawamuraTerm_zero_of_half_le (α : ℂ) {x : unitInterval}
    (hx : 1 / 2 ≤ (x : ℝ)) : paramKawamuraTerm α x 0 = α := by
  rw [paramKawamuraTerm_apply, zero_add, binaryDigit_one_of_half_le hx, onesCount_zero]
  simp

private lemma paramKawamuraTerm_succ_of_half_le (α : ℂ) {x : unitInterval}
    (hx : 1 / 2 ≤ (x : ℝ)) (m : ℕ) :
    paramKawamuraTerm α x (m + 1) = (1 - α) * paramKawamuraTerm α (deRhamRight hx) m := by
  let y : unitInterval := deRhamRight hx
  have hdig : binaryDigit x (m + 2) = binaryDigit y (m + 1) :=
    binaryDigit_succ_of_half_le hx (coe_deRhamRight hx) (Nat.le_add_left 1 m)
  have hones : onesCount x (m + 1) = onesCount y m + 1 :=
    onesCount_succ_of_half_le hx (coe_deRhamRight hx) m
  have hexp : m + 2 - (onesCount y m + 1) = m + 1 - onesCount y m := by omega
  rw [paramKawamuraTerm_apply, paramKawamuraTerm_apply]
  change (binaryDigit x (m + 2) : ℂ) * α ^ (m + 2 - onesCount x (m + 1)) *
      (1 - α) ^ onesCount x (m + 1) =
    (1 - α) * ((binaryDigit y (m + 1) : ℂ) * α ^ (m + 1 - onesCount y m) *
      (1 - α) ^ onesCount y m)
  rw [hdig, hones, hexp, pow_succ']
  ring

/-- The parametric Kawamura series
$x \mapsto \sum_{m=0}^\infty \text{`paramKawamuraTerm`}\ \alpha\ x\ m$ satisfies de Rham's
functional equation for $z \mapsto \alpha z$ and $z \mapsto (1 - \alpha) z + \alpha$. -/
theorem isDeRhamSolution_tsum_paramKawamuraTerm {α : ℂ} (hα : ‖α‖ < 1) (h1α : ‖1 - α‖ < 1) :
    IsDeRhamSolution (fun z : ℂ ↦ α * z) (fun z : ℂ ↦ (1 - α) * z + α)
      (fun x : unitInterval ↦ ∑' m : ℕ, paramKawamuraTerm α x m) := by
  rw [isDeRhamSolution_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [(summable_paramKawamuraTerm hα h1α x).tsum_eq_zero_add,
      paramKawamuraTerm_zero_of_lt_half α hx, zero_add]
    simp_rw [paramKawamuraTerm_succ_of_lt_half α hx, tsum_mul_left]
  · rw [(summable_paramKawamuraTerm hα h1α x).tsum_eq_zero_add,
      paramKawamuraTerm_zero_of_half_le α hx]
    simp_rw [paramKawamuraTerm_succ_of_half_le α hx, tsum_mul_left]
    ring

private lemma contractingWith_paramLeft {α : ℂ} (hα : ‖α‖ < 1) :
    ContractingWith ⟨‖α‖, norm_nonneg α⟩ (fun z : ℂ ↦ α * z) := by
  refine ⟨NNReal.coe_lt_one.mp hα, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  simp only [dist_eq_norm, ← mul_sub, norm_mul]
  exact le_rfl

private lemma contractingWith_paramRight {α : ℂ} (h1α : ‖1 - α‖ < 1) :
    ContractingWith ⟨‖1 - α‖, norm_nonneg (1 - α)⟩ (fun z : ℂ ↦ (1 - α) * z + α) := by
  refine ⟨NNReal.coe_lt_one.mp h1α, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  simp only [dist_eq_norm, add_sub_add_right_eq_sub, ← mul_sub, norm_mul]
  exact le_rfl

/-- For $\|\alpha\| < 1$ and $\|1 - \alpha\| < 1$, there exists a unique continuous solution
$f : [0, 1] \to \mathbb{C}$ to `IsDeRhamSolution (fun z ↦ α * z) (fun z ↦ (1 - α) * z + α)`. -/
theorem existsUnique_continuous_paramDeRham {α : ℂ} (hα : ‖α‖ < 1) (h1α : ‖1 - α‖ < 1) :
    ∃! f : unitInterval → ℂ,
      Continuous f ∧ IsDeRhamSolution (fun z ↦ α * z) (fun z ↦ (1 - α) * z + α) f := by
  have hφ₀ := contractingWith_paramLeft hα
  have hφ₁ := contractingWith_paramRight h1α
  rw [existsUnique_continuous_deRham_iff hφ₀ hφ₁]
  have hfix₀ : hφ₀.fixedPoint (fun z : ℂ ↦ α * z) = 0 :=
    (hφ₀.fixedPoint_unique (by simp [Function.IsFixedPt])).symm
  have hfix₁ : hφ₁.fixedPoint (fun z : ℂ ↦ (1 - α) * z + α) = 1 :=
    (hφ₁.fixedPoint_unique (by simp [Function.IsFixedPt])).symm
  rw [hfix₀, hfix₁]
  ring

/-- Any bounded solution $f : [0, 1] \to \mathbb{C}$ of the parametric de Rham equation with
$\|\alpha\| < 1$ and $\|1 - \alpha\| < 1$ equals Kawamura's explicit binary series. -/
theorem eq_tsum_paramKawamuraTerm_of_isDeRhamSolution {α : ℂ} (hα : ‖α‖ < 1)
    (h1α : ‖1 - α‖ < 1) {f : unitInterval → ℂ}
    (hf : IsDeRhamSolution (fun z ↦ α * z) (fun z ↦ (1 - α) * z + α) f)
    (hbdd : Bornology.IsBounded (Set.range f)) :
    f = fun x : unitInterval ↦ ∑' m : ℕ, paramKawamuraTerm α x m :=
  eq_of_isDeRhamSolution_of_isBounded (contractingWith_paramLeft hα)
    (contractingWith_paramRight h1α) hf (isDeRhamSolution_tsum_paramKawamuraTerm hα h1α) hbdd
    (isBounded_range_tsum_paramKawamuraTerm hα h1α)

/-- Continuity on $[0, 1]$ of the parametric Kawamura series
$x \mapsto \sum_{m=0}^\infty \text{`paramKawamuraTerm`}\ \alpha\ x\ m$ when $\|\alpha\| < 1$ and
$\|1 - \alpha\| < 1$. -/
theorem continuous_tsum_paramKawamuraTerm {α : ℂ} (hα : ‖α‖ < 1) (h1α : ‖1 - α‖ < 1) :
    Continuous (fun x : unitInterval ↦ ∑' m : ℕ, paramKawamuraTerm α x m) := by
  obtain ⟨f, ⟨hf_cont, hf_sol⟩, _⟩ := existsUnique_continuous_paramDeRham hα h1α
  have hfeq := eq_tsum_paramKawamuraTerm_of_isDeRhamSolution hα h1α hf_sol
    (isCompact_range hf_cont).isBounded
  exact hfeq ▸ hf_cont

/-- Any continuous solution $f : [0, 1] \to \mathbb{C}$ of the parametric de Rham equation with
$\|\alpha\| < 1$ and $\|1 - \alpha\| < 1$ equals Kawamura's explicit binary series. -/
theorem eq_tsum_paramKawamuraTerm_of_continuous_isDeRhamSolution {α : ℂ} (hα : ‖α‖ < 1)
    (h1α : ‖1 - α‖ < 1) {f : unitInterval → ℂ} (hf_cont : Continuous f)
    (hf : IsDeRhamSolution (fun z ↦ α * z) (fun z ↦ (1 - α) * z + α) f) :
    f = fun x : unitInterval ↦ ∑' m : ℕ, paramKawamuraTerm α x m :=
  eq_tsum_paramKawamuraTerm_of_isDeRhamSolution hα h1α hf (isCompact_range hf_cont).isBounded

/-- Specialization of Kawamura's series term to Lévy's parameter $\alpha = (1 - i)/2$. -/
noncomputable def kawamuraTerm (x : unitInterval) (m : ℕ) : ℂ :=
  paramKawamuraTerm levyAlpha x m

/-- Definitional equality for `kawamuraTerm`. -/
lemma kawamuraTerm_def : kawamuraTerm = paramKawamuraTerm levyAlpha := by rfl

/-- Pointwise evaluation of `kawamuraTerm`. -/
@[simp, grind =]
lemma kawamuraTerm_apply (x : unitInterval) (m : ℕ) :
    kawamuraTerm x m =
      (binaryDigit x (m + 1) : ℂ) * levyAlpha ^ (m + 1 - onesCount x m) *
        (1 - levyAlpha) ^ onesCount x m := by
  rfl

/-- Summability of `kawamuraTerm x` for every $x \in [0, 1]$. -/
theorem summable_kawamuraTerm (x : unitInterval) : Summable (kawamuraTerm x) := by
  rw [kawamuraTerm_def]
  exact summable_paramKawamuraTerm norm_levyAlpha_lt_one norm_one_sub_levyAlpha_lt_one x

/-- `levyCurve x` equals the topological sum of `kawamuraTerm x`. -/
theorem levyCurve_eq_tsum_kawamuraTerm (x : unitInterval) :
    levyCurve x = ∑' m : ℕ, kawamuraTerm x m := by
  have hsol : IsDeRhamSolution (fun z ↦ levyAlpha * z)
      (fun z ↦ (1 - levyAlpha) * z + levyAlpha) levyCurve := by
    have h := isLevyDeRhamSolution_levyCurve
    rwa [isLevyDeRhamSolution_iff, levyPsi₀_def, levyPsi₁_def] at h
  have hfeq := eq_tsum_paramKawamuraTerm_of_continuous_isDeRhamSolution norm_levyAlpha_lt_one
    norm_one_sub_levyAlpha_lt_one continuous_levyCurve hsol
  rw [kawamuraTerm_def]
  exact congr_fun hfeq x

/-- Kawamura's explicit binary series converges to `levyCurve x` in the `HasSum` sense for every
$x \in [0, 1]$. -/
theorem hasSum_kawamuraTerm (x : unitInterval) :
    HasSum (fun m : ℕ ↦ (binaryDigit x (m + 1) : ℂ) * levyAlpha ^ (m + 1 - onesCount x m) *
      (1 - levyAlpha) ^ onesCount x m) (levyCurve x) := by
  have hfun :
      (fun m : ℕ ↦ (binaryDigit x (m + 1) : ℂ) * levyAlpha ^ (m + 1 - onesCount x m) *
        (1 - levyAlpha) ^ onesCount x m) = kawamuraTerm x :=
    funext fun m ↦ (kawamuraTerm_apply x m).symm
  rw [hfun, levyCurve_eq_tsum_kawamuraTerm x]
  exact (summable_kawamuraTerm x).hasSum

/-- Kawamura's explicit binary power-series representation of `levyCurve`:
$f(x) = \sum_{m=0}^\infty \omega_{m+1}(x)\,\alpha^{m + 1 - q(x, m)}(1 - \alpha)^{q(x, m)}$. -/
theorem levyCurve_eq_tsum_kawamura (x : unitInterval) :
    levyCurve x =
      ∑' m : ℕ, (binaryDigit x (m + 1) : ℂ) * levyAlpha ^ (m + 1 - onesCount x m) *
        (1 - levyAlpha) ^ onesCount x m :=
  (hasSum_kawamuraTerm x).tsum_eq.symm

/-! ### 2. Revolving Power-Series Forms of `levyCurve` -/

/-- Inverse integer-power identity $(1 + i)^{-n} = \alpha^n$ for $\alpha = (1 - i)/2$. -/
lemma one_add_I_zpow_neg_natCast (n : ℕ) : (1 + Complex.I) ^ (-(n : ℤ)) = levyAlpha ^ n := by
  rw [← levyAlpha_inv, zpow_neg, zpow_natCast, inv_pow, inv_inv]

private lemma one_add_I_zpow_neg_succ (m : ℕ) :
    (1 + Complex.I) ^ (-(m + 1 : ℤ)) = levyAlpha ^ (m + 1) := by
  have hcast : -(m + 1 : ℤ) = -((m + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hcast, one_add_I_zpow_neg_natCast]

/-- Quarter-turn factoring of `kawamuraTerm`:
$\text{`kawamuraTerm`}\ x\ m = \omega_{m+1}(x)\,\alpha^{m+1}\,i^{q(x, m)}$. -/
theorem kawamuraTerm_eq_revolving (x : unitInterval) (m : ℕ) :
    kawamuraTerm x m =
      (binaryDigit x (m + 1) : ℂ) * levyAlpha ^ (m + 1) * Complex.I ^ onesCount x m := by
  have hexp : m + 1 - onesCount x m + onesCount x m = m + 1 :=
    Nat.sub_add_cancel (Nat.le_succ_of_le (onesCount_le x m))
  rw [kawamuraTerm_apply, ← mul_I_levyAlpha, mul_pow]
  calc (binaryDigit x (m + 1) : ℂ) * levyAlpha ^ (m + 1 - onesCount x m) *
          (Complex.I ^ onesCount x m * levyAlpha ^ onesCount x m)
      = (binaryDigit x (m + 1) : ℂ) *
          (levyAlpha ^ (m + 1 - onesCount x m) * levyAlpha ^ onesCount x m) *
          Complex.I ^ onesCount x m := by ring
    _ = (binaryDigit x (m + 1) : ℂ) * levyAlpha ^ (m + 1) * Complex.I ^ onesCount x m := by
          rw [← pow_add, hexp]

/-- Reciprocal-base rewriting of `kawamuraTerm` via $(1 + i)^{-(m+1)} = \alpha^{m+1}$. -/
theorem kawamuraTerm_eq_one_add_I_zpow (x : unitInterval) (m : ℕ) :
    kawamuraTerm x m =
      (binaryDigit x (m + 1) : ℂ) * (1 + Complex.I) ^ (-(m + 1 : ℤ)) *
        Complex.I ^ onesCount x m := by
  rw [one_add_I_zpow_neg_succ, kawamuraTerm_eq_revolving]

/-- Rewriting `kawamuraTerm` in terms of the revolving digit sequence `levyDigitSeq₁`:
$\text{`kawamuraTerm`}\ x\ m = \xi_{m+1}(x)\,\alpha^{m+1}$. -/
theorem kawamuraTerm_eq_levyDigitSeq₁ (x : unitInterval) (m : ℕ) :
    kawamuraTerm x m = levyDigitSeq₁ x m * levyAlpha ^ (m + 1) := by
  rw [kawamuraTerm_eq_revolving, levyDigitSeq₁_def]
  ring

/-- Rewriting `kawamuraTerm` in terms of `levyDigitSeq₁` and $(1 + i)^{-(m+1)}$. -/
theorem kawamuraTerm_eq_levyDigitSeq₁_one_add_I_zpow (x : unitInterval) (m : ℕ) :
    kawamuraTerm x m = levyDigitSeq₁ x m * (1 + Complex.I) ^ (-(m + 1 : ℤ)) := by
  rw [one_add_I_zpow_neg_succ, kawamuraTerm_eq_levyDigitSeq₁]

/-- Revolving power-series representation
$f(x) = \sum_{m=0}^\infty \omega_{m+1}(x)\,\alpha^{m+1}\,i^{q(x, m)}$ of `levyCurve`. -/
theorem levyCurve_eq_tsum_revolving (x : unitInterval) :
    levyCurve x =
      ∑' m : ℕ, (binaryDigit x (m + 1) : ℂ) * levyAlpha ^ (m + 1) * Complex.I ^ onesCount x m := by
  rw [levyCurve_eq_tsum_kawamuraTerm]
  exact tsum_congr (kawamuraTerm_eq_revolving x)

/-- Reciprocal-base revolving power-series representation
$f(x) = \sum_{m=0}^\infty \omega_{m+1}(x)\,(1 + i)^{-(m+1)}\,i^{q(x, m)}$ of `levyCurve`. -/
theorem levyCurve_eq_tsum_one_add_I_zpow (x : unitInterval) :
    levyCurve x =
      ∑' m : ℕ, (binaryDigit x (m + 1) : ℂ) * (1 + Complex.I) ^ (-(m + 1 : ℤ)) *
        Complex.I ^ onesCount x m := by
  rw [levyCurve_eq_tsum_kawamuraTerm]
  exact tsum_congr (kawamuraTerm_eq_one_add_I_zpow x)

/-- The revolving power series $\sum_{m=0}^\infty \xi_{m+1}(x)\,\alpha^{m+1}$ converges to
`levyCurve x` in the `HasSum` sense. -/
theorem hasSum_levyDigitSeq₁ (x : unitInterval) :
    HasSum (fun m : ℕ ↦ levyDigitSeq₁ x m * levyAlpha ^ (m + 1)) (levyCurve x) := by
  have hfun : (fun m : ℕ ↦ levyDigitSeq₁ x m * levyAlpha ^ (m + 1)) = kawamuraTerm x :=
    funext fun m ↦ (kawamuraTerm_eq_levyDigitSeq₁ x m).symm
  rw [hfun, levyCurve_eq_tsum_kawamuraTerm x]
  exact (summable_kawamuraTerm x).hasSum

/-- Revolving digit power-series representation
$f(x) = \sum_{m=0}^\infty \xi_{m+1}(x)\,\alpha^{m+1}$ of `levyCurve`. -/
theorem levyCurve_eq_tsum_levyDigitSeq₁ (x : unitInterval) :
    levyCurve x = ∑' m : ℕ, levyDigitSeq₁ x m * levyAlpha ^ (m + 1) :=
  (hasSum_levyDigitSeq₁ x).tsum_eq.symm

/-- Reciprocal-base `HasSum` convergence
$\sum_{m=0}^\infty \xi_{m+1}(x)\,(1 + i)^{-(m+1)} = f(x)$. -/
theorem hasSum_levyDigitSeq₁_one_add_I_zpow (x : unitInterval) :
    HasSum (fun m : ℕ ↦ levyDigitSeq₁ x m * (1 + Complex.I) ^ (-(m + 1 : ℤ))) (levyCurve x) := by
  simp_rw [one_add_I_zpow_neg_succ]
  exact hasSum_levyDigitSeq₁ x

/-- Reciprocal-base revolving digit series representation
$f(x) = \sum_{m=0}^\infty \xi_{m+1}(x)\,(1 + i)^{-(m+1)}$ of `levyCurve`. -/
theorem levyCurve_eq_tsum_levyDigitSeq₁_one_add_I_zpow (x : unitInterval) :
    levyCurve x = ∑' m : ℕ, levyDigitSeq₁ x m * (1 + Complex.I) ^ (-(m + 1 : ℤ)) :=
  (hasSum_levyDigitSeq₁_one_add_I_zpow x).tsum_eq.symm

/-- When all binary digits of $x \in [0, 1]$ beyond index $k$ vanish, `levyCurve x` truncates to
the finite sum $\sum_{m < k} \xi_{m+1}(x)\,\alpha^{m+1}$. -/
theorem levyCurve_eq_sum_range_of_binaryDigit_eq_zero {x : unitInterval} {k : ℕ}
    (hgt : ∀ n : ℕ, k < n → binaryDigit x n = 0) :
    levyCurve x = ∑ m ∈ Finset.range k, levyDigitSeq₁ x m * levyAlpha ^ (m + 1) := by
  have hfin : HasSum (fun m : ℕ ↦ levyDigitSeq₁ x m * levyAlpha ^ (m + 1))
      (∑ m ∈ Finset.range k, levyDigitSeq₁ x m * levyAlpha ^ (m + 1)) :=
    hasSum_sum_of_ne_finset_zero fun m hm ↦ by
      have hmge : k ≤ m := not_lt.mp (mt Finset.mem_range.mpr hm)
      rw [levyDigitSeq₁_def, hgt (m + 1) (by omega), Nat.cast_zero, zero_mul, zero_mul]
  exact (hasSum_levyDigitSeq₁ x).unique hfin

/-! ### 3. Directed-Graph $\mathcal{G}_1$ and $\mathrm{GRC}(\pi / 2)$ Characterizations of $L$ -/

/-- Every entry of a sequence following $\mathcal{G}_1$ belongs to $\{0, 1, -1, i, -i\}$. -/
theorem FollowsGraphG₁.mem_alphabet {ξ : ℕ → ℂ} (hξ : FollowsGraphG₁ ξ) (m : ℕ) :
    ξ m ∈ ({0, 1, -1, Complex.I, -Complex.I} : Set ℂ) := by
  obtain ⟨π, _, hπ⟩ := followsGraphG₁_iff.mp hξ
  rw [hπ m]
  exact levyGraphLabel₁_mem (π.vertex m)

/-- Every entry of a sequence following $\mathcal{G}_1$ has complex norm at most $1$. -/
theorem FollowsGraphG₁.norm_le_one {ξ : ℕ → ℂ} (hξ : FollowsGraphG₁ ξ) (m : ℕ) : ‖ξ m‖ ≤ 1 := by
  obtain ⟨π, _, hπ⟩ := followsGraphG₁_iff.mp hξ
  rw [hπ m]
  exact norm_levyGraphLabel₁_le_one (π.vertex m)

private lemma summable_norm_levyAlpha_pow_succ :
    Summable (fun m : ℕ ↦ (Real.sqrt 2 / 2) ^ (m + 1)) := by
  have hlt : Real.sqrt 2 / 2 < 1 := by
    rw [← norm_levyAlpha]
    exact norm_levyAlpha_lt_one
  exact summable_pow_succ_of_lt_one (by positivity) hlt

/-- For every sequence $\xi : \mathbb{N} \to \mathbb{C}$ following $\mathcal{G}_1$, the power
series $\sum_{m=0}^\infty \xi_m \alpha^{m+1}$ is summable. -/
theorem summable_of_followsGraphG₁ {ξ : ℕ → ℂ} (hξ : FollowsGraphG₁ ξ) :
    Summable (fun m : ℕ ↦ ξ m * levyAlpha ^ (m + 1)) := by
  refine Summable.of_norm_bounded summable_norm_levyAlpha_pow_succ fun m ↦ ?_
  rw [norm_mul, norm_pow, norm_levyAlpha]
  calc ‖ξ m‖ * (Real.sqrt 2 / 2) ^ (m + 1)
      ≤ 1 * (Real.sqrt 2 / 2) ^ (m + 1) := by gcongr; exact hξ.norm_le_one m
    _ = (Real.sqrt 2 / 2) ^ (m + 1) := one_mul _

/-- For every sequence $\xi : \mathbb{N} \to \mathbb{C}$ satisfying $\mathrm{GRC}(\pi / 2)$, the
power series $\sum_{m=0}^\infty \xi_m \alpha^{m+1}$ is summable. -/
theorem summable_of_satisfiesGRC_pi_div_two {ξ : ℕ → ℂ} (hξ : SatisfiesGRC (Real.pi / 2) ξ) :
    Summable (fun m : ℕ ↦ ξ m * levyAlpha ^ (m + 1)) :=
  summable_of_followsGraphG₁ (followsGraphG₁_iff_satisfiesGRC_pi_div_two.mpr hξ)

/-- Symbolic revolving power-series map on $\mathbb{N} \to \mathrm{Fin}\,2$ sending $\omega$ to
$\sum_{m=0}^\infty \omega_m\,i^{\sum_{k < m} \omega_k}\,\alpha^{m+1}$. -/
noncomputable def revolvingSeriesMap₁ (ω : ℕ → Fin 2) : ℂ :=
  ∑' m : ℕ, ((ω m).val : ℂ) * Complex.I ^ (∑ k ∈ Finset.range m, (ω k).val) * levyAlpha ^ (m + 1)

/-- Definitional equality for `revolvingSeriesMap₁`. -/
lemma revolvingSeriesMap₁_def (ω : ℕ → Fin 2) :
    revolvingSeriesMap₁ ω =
      ∑' m : ℕ,
        ((ω m).val : ℂ) * Complex.I ^ (∑ k ∈ Finset.range m, (ω k).val) * levyAlpha ^ (m + 1) := by
  rfl

private lemma norm_revolvingSeriesMap₁_term_le (ω : ℕ → Fin 2) (m : ℕ) :
    ‖((ω m).val : ℂ) * Complex.I ^ (∑ k ∈ Finset.range m, (ω k).val) * levyAlpha ^ (m + 1)‖ ≤
      (Real.sqrt 2 / 2) ^ (m + 1) := by
  have hbit : ‖((ω m).val : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_natCast]
    have := (ω m).isLt
    exact_mod_cast (by omega : (ω m).val ≤ 1)
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one, norm_pow, norm_levyAlpha]
  calc ‖((ω m).val : ℂ)‖ * (Real.sqrt 2 / 2) ^ (m + 1)
      ≤ 1 * (Real.sqrt 2 / 2) ^ (m + 1) := by gcongr
    _ = (Real.sqrt 2 / 2) ^ (m + 1) := one_mul _

private lemma summable_revolvingSeriesMap₁_term (ω : ℕ → Fin 2) :
    Summable (fun m : ℕ ↦
      ((ω m).val : ℂ) * Complex.I ^ (∑ k ∈ Finset.range m, (ω k).val) * levyAlpha ^ (m + 1)) :=
  Summable.of_norm_bounded summable_norm_levyAlpha_pow_succ (norm_revolvingSeriesMap₁_term_le ω)

private lemma continuous_revolvingSeriesMap₁_term (m : ℕ) :
    Continuous (fun ω : ℕ → Fin 2 ↦
      ((ω m).val : ℂ) * Complex.I ^ (∑ k ∈ Finset.range m, (ω k).val) * levyAlpha ^ (m + 1)) := by
  have hphase : Continuous (fun ω : ℕ → Fin 2 ↦
      Complex.I ^ (∑ k ∈ Finset.range m, (ω k).val)) := by
    induction m with
    | zero => simpa using continuous_const
    | succ m ih =>
      have hstep : (fun ω : ℕ → Fin 2 ↦ Complex.I ^ (∑ k ∈ Finset.range (m + 1), (ω k).val)) =
          fun ω : ℕ → Fin 2 ↦
            Complex.I ^ (∑ k ∈ Finset.range m, (ω k).val) * Complex.I ^ (ω m).val := by
        ext ω; rw [Finset.sum_range_succ, pow_add]
      rw [hstep]
      exact ih.mul ((continuous_of_discreteTopology (f := fun b : Fin 2 ↦ Complex.I ^ b.val)).comp
        (continuous_apply m))
  have hbit : Continuous (fun ω : ℕ → Fin 2 ↦ ((ω m).val : ℂ)) :=
    (continuous_of_discreteTopology (f := fun b : Fin 2 ↦ (b.val : ℂ))).comp (continuous_apply m)
  exact (hbit.mul hphase).mul continuous_const

/-- Continuity of `revolvingSeriesMap₁` with respect to the product topology on
$\mathbb{N} \to \mathrm{Fin}\,2$. -/
theorem continuous_revolvingSeriesMap₁ : Continuous revolvingSeriesMap₁ := by
  have hfun : revolvingSeriesMap₁ = fun ω : ℕ → Fin 2 ↦ ∑' m : ℕ,
      ((ω m).val : ℂ) * Complex.I ^ (∑ k ∈ Finset.range m, (ω k).val) * levyAlpha ^ (m + 1) :=
    funext revolvingSeriesMap₁_def
  rw [hfun]
  exact continuous_tsum continuous_revolvingSeriesMap₁_term summable_norm_levyAlpha_pow_succ
    fun m ω ↦ norm_revolvingSeriesMap₁_term_le ω m

private lemma sum_range_succ_seqCons (i : Fin 2) (ω : ℕ → Fin 2) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), (seqCons i ω k).val) =
      (∑ k ∈ Finset.range m, (ω k).val) + i.val := by
  rw [Finset.sum_range_succ']
  simp

/-- Prepending `0` via `seqCons` applies the left similarity `levyPsi₀` to
`revolvingSeriesMap₁`. -/
@[simp, grind =]
theorem revolvingSeriesMap₁_seqCons_zero (ω : ℕ → Fin 2) :
    revolvingSeriesMap₁ (seqCons 0 ω) = levyPsi₀ (revolvingSeriesMap₁ ω) := by
  rw [revolvingSeriesMap₁_def, (summable_revolvingSeriesMap₁_term (seqCons 0 ω)).tsum_eq_zero_add]
  have hzero :
      ((seqCons 0 ω 0).val : ℂ) *
          Complex.I ^ (∑ k ∈ Finset.range 0, (seqCons 0 ω k).val) * levyAlpha ^ (0 + 1) = 0 := by
    simp
  have hsucc : ∀ m : ℕ,
      ((seqCons 0 ω (m + 1)).val : ℂ) *
          Complex.I ^ (∑ k ∈ Finset.range (m + 1), (seqCons 0 ω k).val) *
          levyAlpha ^ (m + 1 + 1) =
        levyAlpha *
          (((ω m).val : ℂ) * Complex.I ^ (∑ k ∈ Finset.range m, (ω k).val) *
            levyAlpha ^ (m + 1)) := fun m ↦ by
    rw [seqCons_succ, sum_range_succ_seqCons, Fin.val_zero, add_zero, pow_succ' levyAlpha (m + 1)]
    ring
  rw [hzero, zero_add]
  simp_rw [hsucc, tsum_mul_left, ← revolvingSeriesMap₁_def, levyPsi₀_apply]

/-- Prepending `1` via `seqCons` applies the right similarity `levyPsi₁` to
`revolvingSeriesMap₁`. -/
@[simp, grind =]
theorem revolvingSeriesMap₁_seqCons_one (ω : ℕ → Fin 2) :
    revolvingSeriesMap₁ (seqCons 1 ω) = levyPsi₁ (revolvingSeriesMap₁ ω) := by
  rw [revolvingSeriesMap₁_def, (summable_revolvingSeriesMap₁_term (seqCons 1 ω)).tsum_eq_zero_add]
  have hzero :
      ((seqCons 1 ω 0).val : ℂ) *
          Complex.I ^ (∑ k ∈ Finset.range 0, (seqCons 1 ω k).val) * levyAlpha ^ (0 + 1) =
        levyAlpha := by
    simp
  have hsucc : ∀ m : ℕ,
      ((seqCons 1 ω (m + 1)).val : ℂ) *
          Complex.I ^ (∑ k ∈ Finset.range (m + 1), (seqCons 1 ω k).val) *
          levyAlpha ^ (m + 1 + 1) =
        (1 - levyAlpha) *
          (((ω m).val : ℂ) * Complex.I ^ (∑ k ∈ Finset.range m, (ω k).val) *
            levyAlpha ^ (m + 1)) := fun m ↦ by
    rw [seqCons_succ, sum_range_succ_seqCons, Fin.val_one, pow_add Complex.I _ 1, pow_one,
      pow_succ' levyAlpha (m + 1)]
    linear_combination
      (((ω m).val : ℂ) * Complex.I ^ (∑ k ∈ Finset.range m, (ω k).val) * levyAlpha ^ (m + 1)) *
        mul_I_levyAlpha
  rw [hzero]
  simp_rw [hsucc, tsum_mul_left, ← revolvingSeriesMap₁_def, levyPsi₁_apply]
  ring

/-- Prepending any symbol `i : Fin 2` via `seqCons` applies `levyIFS i` to `revolvingSeriesMap₁`. -/
theorem revolvingSeriesMap₁_seqCons (i : Fin 2) (ω : ℕ → Fin 2) :
    revolvingSeriesMap₁ (seqCons i ω) = levyIFS i (revolvingSeriesMap₁ ω) := by
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · rw [revolvingSeriesMap₁_seqCons_zero, levyIFS_zero]
  · rw [revolvingSeriesMap₁_seqCons_one, levyIFS_one]

/-- `revolvingSeriesMap₁` coincides pointwise on $\mathbb{N} \to \mathrm{Fin}\,2$ with the symbolic
IFS coding limit `ifsCodingLimit isHyperbolicIFS_levyIFS 0`. -/
theorem revolvingSeriesMap₁_eq_ifsCodingLimit (ω : ℕ → Fin 2) :
    revolvingSeriesMap₁ ω = ifsCodingLimit isHyperbolicIFS_levyIFS 0 ω := by
  have hiter : ∀ (k : ℕ) (ω' : ℕ → Fin 2),
      revolvingSeriesMap₁ ω' =
        ifsWordMap levyIFS ω' k (revolvingSeriesMap₁ (fun n ↦ ω' (n + k))) := by
    intro k
    induction k with
    | zero => intro ω'; simp
    | succ k ih =>
      intro ω'
      conv_lhs => rw [← seqCons_head_tail ω']
      rw [revolvingSeriesMap₁_seqCons, ih (fun n ↦ ω' (n + 1))]
      have hshift : (fun n : ℕ ↦ ω' (n + k + 1)) = fun n : ℕ ↦ ω' (n + (k + 1)) :=
        funext fun n ↦ congr_arg ω' (Nat.add_assoc n k 1)
      rw [hshift, ← ifsWordMap_cons levyIFS (ω' 0), seqCons_head_tail]
  obtain ⟨r, hr⟩ := id isHyperbolicIFS_levyIFS
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp
    (isCompact_range continuous_revolvingSeriesMap₁).isBounded
  have hdist : ∀ k : ℕ,
      dist (ifsWordMap levyIFS ω k 0) (revolvingSeriesMap₁ ω) ≤ (r : ℝ) ^ k * C := fun k ↦ by
    rw [dist_comm, hiter k ω]
    calc dist (ifsWordMap levyIFS ω k (revolvingSeriesMap₁ (fun n ↦ ω (n + k))))
            (ifsWordMap levyIFS ω k 0)
        ≤ (r : ℝ) ^ k * dist (revolvingSeriesMap₁ (fun n ↦ ω (n + k))) 0 :=
          dist_ifsWordMap_le hr ω k _ _
      _ ≤ (r : ℝ) ^ k * C := by
          gcongr
          exact Metric.mem_closedBall.mp (hC (mem_range_self _))
  have hzero : Tendsto (fun k : ℕ ↦ (r : ℝ) ^ k * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg r)
        (NNReal.coe_lt_one.mpr hr.lt_one)).mul_const C
  have htend : Tendsto (fun k : ℕ ↦ ifsWordMap levyIFS ω k 0) atTop (𝓝 (revolvingSeriesMap₁ ω)) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ dist_nonneg) hdist hzero)
  exact tendsto_nhds_unique htend (tendsto_ifsCodingLimit isHyperbolicIFS_levyIFS 0 ω)

/-- Evaluating `revolvingSeriesMap₁` along the canonical binary digits of $x \in [0, 1]$ recovers
`levyCurve x`. -/
theorem levyCurve_eq_revolvingSeriesMap₁ (x : unitInterval) :
    levyCurve x =
      revolvingSeriesMap₁ (fun m ↦ ⟨binaryDigit x (m + 1), binaryDigit_lt_two x (m + 1)⟩) := by
  rw [levyCurve_eq_tsum_levyDigitSeq₁, revolvingSeriesMap₁_def]
  refine tsum_congr fun m ↦ ?_
  rw [levyDigitSeq₁_def, onesCount_eq_sum_range]

/-- The range of `revolvingSeriesMap₁` over all binary sequences
$\omega : \mathbb{N} \to \mathrm{Fin}\,2$ equals Lévy's dragon curve `levyDragon`. -/
theorem range_revolvingSeriesMap₁_eq_levyDragon :
    Set.range revolvingSeriesMap₁ = levyDragon := by
  have hself : Set.range revolvingSeriesMap₁ =
      levyPsi₀ '' Set.range revolvingSeriesMap₁ ∪ levyPsi₁ '' Set.range revolvingSeriesMap₁ := by
    ext z
    simp only [mem_range, mem_union, mem_image]
    constructor
    · rintro ⟨ω, rfl⟩
      have hdecomp := seqCons_head_tail ω
      rcases Fin.exists_fin_two.mp ⟨ω 0, rfl⟩ with h0 | h1
      · left
        refine ⟨revolvingSeriesMap₁ (fun n ↦ ω (n + 1)), ⟨fun n ↦ ω (n + 1), rfl⟩, ?_⟩
        rw [← revolvingSeriesMap₁_seqCons_zero, ← h0, hdecomp]
      · right
        refine ⟨revolvingSeriesMap₁ (fun n ↦ ω (n + 1)), ⟨fun n ↦ ω (n + 1), rfl⟩, ?_⟩
        rw [← revolvingSeriesMap₁_seqCons_one, ← h1, hdecomp]
    · rintro (⟨_, ⟨ω, rfl⟩, rfl⟩ | ⟨_, ⟨ω, rfl⟩, rfl⟩)
      · exact ⟨seqCons 0 ω, revolvingSeriesMap₁_seqCons_zero ω⟩
      · exact ⟨seqCons 1 ω, revolvingSeriesMap₁_seqCons_one ω⟩
  exact existsUnique_levyDragon.unique
    ⟨Set.range_nonempty revolvingSeriesMap₁, isCompact_range continuous_revolvingSeriesMap₁, hself⟩
    ⟨levyDragon_nonempty, isCompact_levyDragon, levyDragon_eq_union⟩

/-- Directed-graph $\mathcal{G}_1$ power-series characterization of Lévy's dragon curve:
$L = \left\{\sum_{m=0}^\infty \xi_m \alpha^{m+1} : \xi \text{ follows } \mathcal{G}_1\right\}$. -/
theorem levyDragon_eq_setOf_followsGraphG₁ :
    levyDragon =
      {z : ℂ | ∃ ξ : ℕ → ℂ, FollowsGraphG₁ ξ ∧ z = ∑' m : ℕ, ξ m * levyAlpha ^ (m + 1)} := by
  rw [← range_revolvingSeriesMap₁_eq_levyDragon]
  ext z
  simp only [mem_range, mem_ofPred_eq]
  constructor
  · rintro ⟨ω, rfl⟩
    refine ⟨fun m ↦ ((ω m).val : ℂ) * Complex.I ^ (∑ k ∈ Finset.range m, (ω k).val),
      followsGraphG₁_iff_exists_binarySeq.mpr ⟨ω, fun _ ↦ rfl⟩, ?_⟩
    rw [revolvingSeriesMap₁_def]
  · rintro ⟨ξ, hξ, rfl⟩
    obtain ⟨ω, hω⟩ := followsGraphG₁_iff_exists_binarySeq.mp hξ
    refine ⟨ω, ?_⟩
    rw [revolvingSeriesMap₁_def]
    exact tsum_congr fun m ↦ by rw [hω m]

/-- `HasSum` formulation of the directed-graph $\mathcal{G}_1$ characterization of `levyDragon`. -/
theorem levyDragon_eq_setOf_hasSum_followsGraphG₁ :
    levyDragon = {z : ℂ | ∃ ξ : ℕ → ℂ,
      FollowsGraphG₁ ξ ∧ HasSum (fun m : ℕ ↦ ξ m * levyAlpha ^ (m + 1)) z} := by
  rw [levyDragon_eq_setOf_followsGraphG₁]
  ext z
  simp only [mem_ofPred_eq]
  refine ⟨fun ⟨ξ, hξ, hz⟩ ↦ ⟨ξ, hξ, hz ▸ (summable_of_followsGraphG₁ hξ).hasSum⟩,
    fun ⟨ξ, hξ, hsum⟩ ↦ ⟨ξ, hξ, hsum.tsum_eq.symm⟩⟩

/-- Generalized Revolving Condition $\mathrm{GRC}(\pi / 2)$ power-series characterization of
Lévy's dragon curve `levyDragon`. -/
theorem levyDragon_eq_setOf_satisfiesGRC_pi_div_two :
    levyDragon =
      {z : ℂ | ∃ ξ : ℕ → ℂ,
        SatisfiesGRC (Real.pi / 2) ξ ∧ z = ∑' m : ℕ, ξ m * levyAlpha ^ (m + 1)} := by
  rw [levyDragon_eq_setOf_followsGraphG₁]
  ext z
  simp only [mem_ofPred_eq, followsGraphG₁_iff_satisfiesGRC_pi_div_two]

/-- `HasSum` formulation of the $\mathrm{GRC}(\pi / 2)$ characterization of `levyDragon`. -/
theorem levyDragon_eq_setOf_hasSum_satisfiesGRC_pi_div_two :
    levyDragon =
      {z : ℂ | ∃ ξ : ℕ → ℂ,
        SatisfiesGRC (Real.pi / 2) ξ ∧ HasSum (fun m : ℕ ↦ ξ m * levyAlpha ^ (m + 1)) z} := by
  rw [levyDragon_eq_setOf_hasSum_followsGraphG₁]
  ext z
  simp only [mem_ofPred_eq, followsGraphG₁_iff_satisfiesGRC_pi_div_two]

/-- Reciprocal-base $(1 + i)^{-(m+1)}$ revolving characterization of `levyDragon` via
$\mathrm{GRC}(\pi / 2)$. -/
theorem levyDragon_eq_setOf_satisfiesGRC_pi_div_two_one_add_I_zpow :
    levyDragon =
      {z : ℂ | ∃ ξ : ℕ → ℂ, SatisfiesGRC (Real.pi / 2) ξ ∧
        z = ∑' m : ℕ, ξ m * (1 + Complex.I) ^ (-(m + 1 : ℤ))} := by
  rw [levyDragon_eq_setOf_satisfiesGRC_pi_div_two]
  simp_rw [one_add_I_zpow_neg_succ]

end Papers.arxiv_2605_02988
