/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serena Dipierro, Edoardo Proietti Lippi,
   Caterina Sportelli, Enrico Valdinoci, "A free boundary analysis of tumor invasion driven by
   angiogenesis", arXiv:2607.05610, https://arxiv.org/abs/2607.05610, DOI:
   https://doi.org/10.1016/j.nonrwa.2026.104782. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05610.Survival
public import Papers.arxiv_2607_05610.Dichotomy
public import Papers.arxiv_2607_05610.ThreeDimDichotomy

/-!
# Growth-or-Contraction Dichotomy with Uniform Survival Threshold

Connects the uniform compact-parameter survival bound `C_K := compactSurvivalBound P K (s 0)`
from Section 4 to the volume-dissipation dichotomy of Section 5, establishing the headline
subcritical dichotomy theorem with only the source paper's explicit parameter, boundary, and
outer-layer initial-density assumptions for both radial and three-dimensional classical solutions.

## Main declarations

* `Papers.arxiv_2607_05610.hasInitialBounds_of_dichotomy_hyp`,
  `Papers.arxiv_2607_05610.hasInitialBounds_of_dichotomy_hyp_3D`: derives the full two-sided
  initial density bounds `\Gamma u_B / \lambda \le u_0 \le \overline u` on `[\varepsilon, s(0)]`
  from the outer upper bound `u_0 \le \overline u`, the inner-layer lower bound
  `u_0 \ge \underline u` on `[\varepsilon, s(0) - C_K]`, and the outer-layer Lipschitz bound on
  `[s(0) - C_K, s(0)]`.
* `Papers.arxiv_2607_05610.theorem_1_3_of_hasInitialBounds`,
  `Papers.arxiv_2607_05610.theorem_1_3`,
  `Papers.arxiv_2607_05610.theorem_1_3_of_hasInitialBounds_3D`,
  `Papers.arxiv_2607_05610.theorem_1_3_3D`: exclusive dichotomy between
  `\inf_{t > 0} \dot s(t) = -\infty` and uniform boundedness `\sup_{t > 0} s(t) \le C` for
  classical radial and three-dimensional solutions in the subcritical diffusion regime
  `\kappa \in K \subset (0, \lambda / (\mu (\overline u - \widetilde u)))`.

## Source correspondence

* **Section 1.3 (`JULY_31.tex`, `arXiv:2607.05610v2`)**: Theorem `\label{main3}` (Theorem 1.3),
  together with `\eqref{mainfinal1:DUE}`, `\eqref{relationutilde2}`,
  `\eqref{kolmjopjnhbgyugfcdrtesxzwea}`, `\eqref{okpijhugyftdruyjmlò,.àxqBHJKNGVCUhbjnaekfml}`,
  `\eqref{either1}`, `\eqref{s(t)bounded}`, and rotational symmetry reduction `line 334`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology ContDiff

namespace Papers.arxiv_2607_05610

/-- Automatic deduction of the two-sided invariant-region initial bounds
`\Gamma u_B / \lambda \le u_0(r) \le \overline u` on `[\varepsilon, s(0)]` from the upper bound
`u_0 \le \overline u`, the inner-layer lower bound `u_0 \ge \underline u` on
`[\varepsilon, s(0) - C_K]`, and the outer-layer `L^\infty` derivative bound on
`[s(0) - C_K, s(0)]`. -/
theorem hasInitialBounds_of_dichotomy_hyp {P : AngiogenesisParams} {κ C_K : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hsurv : P.HasSurvivalRegime)
    (hsol : IsClassicalRadialSolution P κ u₀ u s)
    (hu₀_upper : ∀ r ∈ Icc P.ε (s 0), u₀ r ≤ P.uOver)
    (hCK_pos : 0 < C_K) (hCK_le : C_K ≤ s 0 - P.ε)
    (hu₀_inner : ∀ r ∈ Icc P.ε (s 0 - C_K), P.uUnder ≤ u₀ r)
    (hu₀_lip : eLpNorm (derivWithin u₀ (Icc (s 0 - C_K) (s 0))) ∞
      (volume.restrict (Icc (s 0 - C_K) (s 0))) <
        ENNReal.ofReal ((P.lam * P.uOver - P.Γ * P.uB) / (P.lam * C_K))) :
    P.HasInitialBounds (s 0) u₀ := by
  have hgt :=
    equilDensity_lt_u₀_of_outerLayer_lip hsurv hsol hCK_pos hCK_le hu₀_inner hu₀_lip
  exact fun r hr ↦ ⟨(hgt r hr).le, hu₀_upper r hr⟩

/-- Exclusive dichotomy between unbounded negative radial boundary velocity
`\inf_{t > 0} \dot s(t) = -\infty` and uniform outer-radius boundedness `\sup_{t > 0} s(t) \le C`
assuming explicit two-sided initial density bounds `P.HasInitialBounds (s 0) u₀`. -/
theorem theorem_1_3_of_hasInitialBounds {P : AngiogenesisParams} {K : Set ℝ} {κ : ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsurv : P.HasSurvivalRegime) (hinit : P.HasInitialBounds (s 0) u₀)
    (hK_compact : IsCompact K)
    (hK_sub : K ⊆ Ioo 0 (P.lam / (P.μ * (P.uOver - P.uTilde))))
    (hκ_mem : κ ∈ K)
    (hu₀_inner : ∀ r ∈ Icc P.ε (s 0 - compactSurvivalBound P K (s 0)), P.uUnder ≤ u₀ r)
    (hu₀_lip : eLpNorm
        (derivWithin u₀ (Icc (s 0 - compactSurvivalBound P K (s 0)) (s 0))) ∞
        (volume.restrict (Icc (s 0 - compactSurvivalBound P K (s 0)) (s 0))) <
      ENNReal.ofReal
        ((P.lam * P.uOver - P.Γ * P.uB) / (P.lam * compactSurvivalBound P K (s 0))))
    (hsol : IsClassicalRadialSolution P κ u₀ u s) :
    Xor ((⨅ t ∈ Ioi (0 : ℝ), ((deriv s t : ℝ) : EReal)) = ⊥)
      (∃ C > 0, (∀ t > 0, s t ≤ C) ∧ BddAbove (s '' Ioi 0) ∧ sSup (s '' Ioi 0) ≤ C) := by
  have hK_pos : K ⊆ Ioi 0 := fun x hx ↦ (hK_sub hx).1
  exact theorem_1_3_of_lower_bound hsurv hinit hK_compact hK_sub hκ_mem
    (compactSurvivalBound_pos hsurv hsol.ε_lt_s_zero hK_compact hK_pos)
    (compactSurvivalBound_le_sub_eps hsurv hinit hK_compact hK_pos hκ_mem hsol)
    hu₀_inner hu₀_lip hsol

/-- Exclusive dichotomy between unbounded negative radial boundary velocity
`\inf_{t > 0} \dot s(t) = -\infty` and uniform outer-radius boundedness `\sup_{t > 0} s(t) \le C`
for classical radial solutions in the subcritical regime
`\kappa \in K \subset (0, \lambda / (\mu (\overline u - \widetilde u)))`, using the uniform
compact survival bound `compactSurvivalBound P K (s 0)`. -/
theorem theorem_1_3 {P : AngiogenesisParams} {K : Set ℝ} {κ : ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsurv : P.HasSurvivalRegime)
    (hu₀_upper : ∀ r ∈ Icc P.ε (s 0), u₀ r ≤ P.uOver)
    (hK_compact : IsCompact K)
    (hK_sub : K ⊆ Ioo 0 (P.lam / (P.μ * (P.uOver - P.uTilde))))
    (hκ_mem : κ ∈ K)
    (hu₀_inner : ∀ r ∈ Icc P.ε (s 0 - compactSurvivalBound P K (s 0)), P.uUnder ≤ u₀ r)
    (hu₀_lip : eLpNorm
        (derivWithin u₀ (Icc (s 0 - compactSurvivalBound P K (s 0)) (s 0))) ∞
        (volume.restrict (Icc (s 0 - compactSurvivalBound P K (s 0)) (s 0))) <
      ENNReal.ofReal
        ((P.lam * P.uOver - P.Γ * P.uB) / (P.lam * compactSurvivalBound P K (s 0))))
    (hsol : IsClassicalRadialSolution P κ u₀ u s) :
    Xor ((⨅ t ∈ Ioi (0 : ℝ), ((deriv s t : ℝ) : EReal)) = ⊥)
      (∃ C > 0, (∀ t > 0, s t ≤ C) ∧ BddAbove (s '' Ioi 0) ∧ sSup (s '' Ioi 0) ≤ C) := by
  have hK_pos : K ⊆ Ioi 0 := fun x hx ↦ (hK_sub hx).1
  have hCK_pos := compactSurvivalBound_pos hsurv hsol.ε_lt_s_zero hK_compact hK_pos
  have hCK_le : compactSurvivalBound P K (s 0) ≤ s 0 - P.ε :=
    (compactSurvivalBound_le_half_sub hsurv K hsol.ε_lt_s_zero).trans
      (by linarith [hsol.ε_lt_s_zero])
  have hinit := hasInitialBounds_of_dichotomy_hyp hsurv hsol hu₀_upper hCK_pos hCK_le
    hu₀_inner hu₀_lip
  exact theorem_1_3_of_hasInitialBounds hsurv hinit hK_compact hK_sub hκ_mem hu₀_inner hu₀_lip hsol

/-- Automatic deduction of the two-sided invariant-region initial bounds
`\Gamma u_B / \lambda \le u_0(r) \le \overline u` on `[\varepsilon, s(0)]` for classical 3D
solutions from the upper bound `u_0 \le \overline u`, inner-layer lower bound
`u_0 \ge \underline u` on `[\varepsilon, s(0) - C_K]`, and outer-layer `L^\infty` derivative
bound on `[s(0) - C_K, s(0)]`. -/
theorem hasInitialBounds_of_dichotomy_hyp_3D {P : AngiogenesisParams} {κ C_K : ℝ} {u₀ : ℝ → ℝ}
    {U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {s : ℝ → ℝ} (hsurv : P.HasSurvivalRegime)
    (hsol : IsClassical3DSolution P κ u₀ U s)
    (hu₀_upper : ∀ r ∈ Icc P.ε (s 0), u₀ r ≤ P.uOver)
    (hCK_pos : 0 < C_K) (hCK_le : C_K ≤ s 0 - P.ε)
    (hu₀_inner : ∀ r ∈ Icc P.ε (s 0 - C_K), P.uUnder ≤ u₀ r)
    (hu₀_lip : eLpNorm (derivWithin u₀ (Icc (s 0 - C_K) (s 0))) ∞
      (volume.restrict (Icc (s 0 - C_K) (s 0))) <
        ENNReal.ofReal ((P.lam * P.uOver - P.Γ * P.uB) / (P.lam * C_K))) :
    P.HasInitialBounds (s 0) u₀ := by
  have hgt :=
    equilDensity_lt_u₀_of_outerLayer_lip_3D hsurv hsol hCK_pos hCK_le hu₀_inner hu₀_lip
  exact fun r hr ↦ ⟨(hgt r hr).le, hu₀_upper r hr⟩

/-- Exclusive dichotomy between unbounded negative radial boundary velocity
`\inf_{t > 0} \dot s(t) = -\infty` and uniform outer-radius boundedness `\sup_{t > 0} s(t) \le C`
for classical 3D solutions assuming explicit two-sided initial bounds
`P.HasInitialBounds (s 0) u₀`. -/
theorem theorem_1_3_of_hasInitialBounds_3D {P : AngiogenesisParams} {K : Set ℝ} {κ : ℝ}
    {u₀ : ℝ → ℝ} {U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {s : ℝ → ℝ}
    (hsurv : P.HasSurvivalRegime) (hinit : P.HasInitialBounds (s 0) u₀)
    (hK_compact : IsCompact K)
    (hK_sub : K ⊆ Ioo 0 (P.lam / (P.μ * (P.uOver - P.uTilde))))
    (hκ_mem : κ ∈ K)
    (hu₀_inner : ∀ r ∈ Icc P.ε (s 0 - compactSurvivalBound P K (s 0)), P.uUnder ≤ u₀ r)
    (hu₀_lip : eLpNorm
        (derivWithin u₀ (Icc (s 0 - compactSurvivalBound P K (s 0)) (s 0))) ∞
        (volume.restrict (Icc (s 0 - compactSurvivalBound P K (s 0)) (s 0))) <
      ENNReal.ofReal
        ((P.lam * P.uOver - P.Γ * P.uB) / (P.lam * compactSurvivalBound P K (s 0))))
    (hsol : IsClassical3DSolution P κ u₀ U s) :
    Xor ((⨅ t ∈ Ioi (0 : ℝ), ((deriv s t : ℝ) : EReal)) = ⊥)
      (∃ C > 0, (∀ t > 0, s t ≤ C) ∧ BddAbove (s '' Ioi 0) ∧ sSup (s '' Ioi 0) ≤ C) := by
  have hK_pos : K ⊆ Ioi 0 := fun x hx ↦ (hK_sub hx).1
  exact theorem_1_3_of_lower_bound_3D hsurv hinit hK_compact hK_sub hκ_mem
    (compactSurvivalBound_pos hsurv hsol.ε_lt_s_zero hK_compact hK_pos)
    (fun t ht ↦ (compactSurvivalBound_le_deltaStar hsurv hsol.ε_lt_s_zero hK_compact hK_pos
      hκ_mem).trans (theorem_1_1_explicit_3D hsurv hinit hsol t ht))
    hu₀_inner hu₀_lip hsol

/-- Exclusive dichotomy between unbounded negative radial boundary velocity
`\inf_{t > 0} \dot s(t) = -\infty` and uniform outer-radius boundedness `\sup_{t > 0} s(t) \le C`
for classical three-dimensional solutions on `EuclideanSpace ℝ (Fin 3)` in the subcritical regime
`\kappa \in K \subset (0, \lambda / (\mu (\overline u - \widetilde u)))`, using the uniform
compact survival bound `compactSurvivalBound P K (s 0)`. -/
theorem theorem_1_3_3D {P : AngiogenesisParams} {K : Set ℝ} {κ : ℝ}
    {u₀ : ℝ → ℝ} {U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {s : ℝ → ℝ}
    (hsurv : P.HasSurvivalRegime)
    (hu₀_upper : ∀ r ∈ Icc P.ε (s 0), u₀ r ≤ P.uOver)
    (hK_compact : IsCompact K)
    (hK_sub : K ⊆ Ioo 0 (P.lam / (P.μ * (P.uOver - P.uTilde))))
    (hκ_mem : κ ∈ K)
    (hu₀_inner : ∀ r ∈ Icc P.ε (s 0 - compactSurvivalBound P K (s 0)), P.uUnder ≤ u₀ r)
    (hu₀_lip : eLpNorm
        (derivWithin u₀ (Icc (s 0 - compactSurvivalBound P K (s 0)) (s 0))) ∞
        (volume.restrict (Icc (s 0 - compactSurvivalBound P K (s 0)) (s 0))) <
      ENNReal.ofReal
        ((P.lam * P.uOver - P.Γ * P.uB) / (P.lam * compactSurvivalBound P K (s 0))))
    (hsol : IsClassical3DSolution P κ u₀ U s) :
    Xor ((⨅ t ∈ Ioi (0 : ℝ), ((deriv s t : ℝ) : EReal)) = ⊥)
      (∃ C > 0, (∀ t > 0, s t ≤ C) ∧ BddAbove (s '' Ioi 0) ∧ sSup (s '' Ioi 0) ≤ C) := by
  have hK_pos : K ⊆ Ioi 0 := fun x hx ↦ (hK_sub hx).1
  have hCK_pos := compactSurvivalBound_pos hsurv hsol.ε_lt_s_zero hK_compact hK_pos
  have hCK_le : compactSurvivalBound P K (s 0) ≤ s 0 - P.ε :=
    (compactSurvivalBound_le_half_sub hsurv K hsol.ε_lt_s_zero).trans
      (by linarith [hsol.ε_lt_s_zero])
  have hinit := hasInitialBounds_of_dichotomy_hyp_3D hsurv hsol hu₀_upper hCK_pos hCK_le
    hu₀_inner hu₀_lip
  exact theorem_1_3_of_hasInitialBounds_3D hsurv hinit hK_compact hK_sub hκ_mem hu₀_inner
    hu₀_lip hsol

end Papers.arxiv_2607_05610
