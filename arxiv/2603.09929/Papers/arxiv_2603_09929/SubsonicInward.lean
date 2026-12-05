module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Abreu, Geng Chen, Faris El-Katri,
   Erivaldo Lima, "Complex Dynamics of Wave-Character Transitions in Radially Symmetric
   Isentropic Euler Flows: Theory and Numerics", arXiv:2603.09929 (v1),
   https://arxiv.org/abs/2603.09929. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09929.Characteristics

/-!
# Subsonic and Inward Supersonic Regimes (Sections 3.2 & 3.3: Theorems 3.5, 3.6, and 3.7)

Formalizes all analytical results for the subsonic ($c_1 < 0 < c_2$) and inward supersonic
($c_1 < c_2 < 0$) regimes ($\gamma = 3$) from Sections 3.2 and 3.3 of Abreu, Chen, El-Katri,
and Lima (`arXiv:2603.09929v1`):

1. **Theorem 3.5** (`\label{Theorem:subsonic}`, lines 533–593): asymmetric wave-character
   transition rules when `c₁ < 0 < c₂`:
   - 1-wave $R$ ⇒ 2-wave changes $C \to R$; 1-wave $C$ ⇒ 2-wave changes $R \to C$;
   - 2-wave $R$ ⇒ 1-wave changes $R \to C$; 2-wave $C$ ⇒ 1-wave changes $C \to R$.
2. **Theorem 3.6** (`\label{Theorem:inward_wave}`, lines 600–657): symmetric opposite-sign
   wave-character transition rules when `c₁ < c₂ < 0`:
   - 1-wave (2-wave) $R$ ⇒ 2-wave (1-wave) changes $R \to C$;
   - 1-wave (2-wave) $C$ ⇒ 2-wave (1-wave) changes $C \to R$.
3. **Theorem 3.7** (lines 661–741): invariant mixed-character domains on `D([a, b], T)` when
   `c₁ < c₂ < 0` on `D([a, b], T)`:
   - Case 1: `α > 0, β < 0` (2-rarefaction, 1-compression) is invariant;
   - Case 2: `α < 0, β > 0` (2-compression, 1-rarefaction) is invariant.

## Main declarations

* `subsonic_twoWave_CToR_of_oneRarefaction`,
  `subsonic_twoWave_RToC_of_oneCompression`,
  `subsonic_oneWave_RToC_of_twoRarefaction`,
  `subsonic_oneWave_CToR_of_twoCompression`,
  `subsonic_wave_character_transitions`: Theorem 3.5.
* `inward_supersonic_twoWave_RToC_of_oneRarefaction`,
  `inward_supersonic_twoWave_CToR_of_oneCompression`,
  `inward_supersonic_oneWave_RToC_of_twoRarefaction`,
  `inward_supersonic_oneWave_CToR_of_twoCompression`,
  `inward_supersonic_wave_character_transitions`: Theorem 3.6.
* `inward_supersonic_invariant_twoRarefaction_oneCompression`,
  `inward_supersonic_invariant_twoCompression_oneRarefaction`: Theorem 3.7 (Cases 1 and 2).

## Source correspondence

Source: `msVersion02Mar26.tex` (`arXiv:2603.09929v1`).
- Theorem 3.5 (`\label{Theorem:subsonic}`, lines 533–593): `subsonic_wave_character_transitions`.
- Theorem 3.6 (`\label{Theorem:inward_wave}`, lines 600–657):
  `inward_supersonic_wave_character_transitions`.
- Theorem 3.7 (lines 661–741): `inward_supersonic_invariant_twoRarefaction_oneCompression`,
  `inward_supersonic_invariant_twoCompression_oneRarefaction`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2603_09929

open Set

/-! ### 1. Section 3.2, Theorem 3.5: Subsonic Wave-Character Transitions (`c₁ < 0 < c₂`) -/

section Theorem35

/-- Subsonic wave-character transition (`c₁ < 0 < c₂`, 1-rarefaction driving 2-wave):
if the 1-wave is rarefactive (`β > 0`) at a zero of `α` along a 2-characteristic, then the
2-wave transitions strictly from compression to rarefaction (`C → R`) and cannot transition
from `R` to `C`. -/
theorem subsonic_twoWave_CToR_of_oneRarefaction {m K : ℝ} {U : Set (ℝ × ℝ)}
    {ρ u : ℝ × ℝ → ℝ} {γ : ℝ → ℝ} {tStar : ℝ}
    (hU : IsOpen U) (hm : 0 < m) (hK : 0 < K)
    (hsol : IsRadialEulerSolution m K 3 U ρ u)
    (hρ : ContDiffOn ℝ 2 ρ U) (hu : ContDiffOn ℝ 2 u U)
    (hmem : (γ tStar, tStar) ∈ U)
    (hγ : HasDerivAt γ (charSpeed2 K 3 ρ u (γ tStar, tStar)) tStar)
    (hc1_neg : charSpeed1 K 3 ρ u (γ tStar, tStar) < 0)
    (hc2_pos : 0 < charSpeed2 K 3 ρ u (γ tStar, tStar))
    (h1R : IsOneRarefaction m K 3 ρ u (γ tStar, tStar))
    (hα0 : gradAlpha m K 3 ρ u (γ tStar, tStar) = 0) :
    ChangesCToR (fun t ↦ gradAlpha m K 3 ρ u (γ t, t)) tStar ∧
      ¬ ChangesRToC (fun t ↦ gradAlpha m K 3 ρ u (γ t, t)) tStar := by
  have hr_pos : 0 < γ tStar := (hsol _ hmem).1
  have hd := hasDerivAt_gradAlpha_along_flow hU hK hsol hρ hu hmem hc1_neg.ne hc2_pos.ne' hγ
  refine changesCToR_of_hasDerivAt_pos hd hα0 ?_
  rw [hα0]
  have hβ_pos : 0 < gradBeta m K 3 ρ u (γ tStar, tStar) := h1R
  have hcoeff : 0 < m * (charSpeed1 K 3 ρ u (γ tStar, tStar)) ^ 2 /
      (2 * γ tStar * charSpeed2 K 3 ρ u (γ tStar, tStar)) :=
    div_pos (mul_pos hm (sq_pos_of_neg hc1_neg)) (by positivity)
  nlinarith

/-- Subsonic wave-character transition (`c₁ < 0 < c₂`, 1-compression driving 2-wave):
if the 1-wave is compressive (`β < 0`) at a zero of `α` along a 2-characteristic, then the
2-wave transitions strictly from rarefaction to compression (`R → C`) and cannot transition
from `C` to `R`. -/
theorem subsonic_twoWave_RToC_of_oneCompression {m K : ℝ} {U : Set (ℝ × ℝ)}
    {ρ u : ℝ × ℝ → ℝ} {γ : ℝ → ℝ} {tStar : ℝ}
    (hU : IsOpen U) (hm : 0 < m) (hK : 0 < K)
    (hsol : IsRadialEulerSolution m K 3 U ρ u)
    (hρ : ContDiffOn ℝ 2 ρ U) (hu : ContDiffOn ℝ 2 u U)
    (hmem : (γ tStar, tStar) ∈ U)
    (hγ : HasDerivAt γ (charSpeed2 K 3 ρ u (γ tStar, tStar)) tStar)
    (hc1_neg : charSpeed1 K 3 ρ u (γ tStar, tStar) < 0)
    (hc2_pos : 0 < charSpeed2 K 3 ρ u (γ tStar, tStar))
    (h1C : IsOneCompression m K 3 ρ u (γ tStar, tStar))
    (hα0 : gradAlpha m K 3 ρ u (γ tStar, tStar) = 0) :
    ChangesRToC (fun t ↦ gradAlpha m K 3 ρ u (γ t, t)) tStar ∧
      ¬ ChangesCToR (fun t ↦ gradAlpha m K 3 ρ u (γ t, t)) tStar := by
  have hr_pos : 0 < γ tStar := (hsol _ hmem).1
  have hd := hasDerivAt_gradAlpha_along_flow hU hK hsol hρ hu hmem hc1_neg.ne hc2_pos.ne' hγ
  refine changesRToC_of_hasDerivAt_neg hd hα0 ?_
  rw [hα0]
  have hβ_neg : gradBeta m K 3 ρ u (γ tStar, tStar) < 0 := h1C
  have hcoeff : 0 < m * (charSpeed1 K 3 ρ u (γ tStar, tStar)) ^ 2 /
      (2 * γ tStar * charSpeed2 K 3 ρ u (γ tStar, tStar)) :=
    div_pos (mul_pos hm (sq_pos_of_neg hc1_neg)) (by positivity)
  nlinarith

/-- Subsonic wave-character transition (`c₁ < 0 < c₂`, 2-rarefaction driving 1-wave):
if the 2-wave is rarefactive (`α > 0`) at a zero of `β` along a 1-characteristic, then the
1-wave transitions strictly from rarefaction to compression (`R → C`) and cannot transition
from `C` to `R`. -/
theorem subsonic_oneWave_RToC_of_twoRarefaction {m K : ℝ} {U : Set (ℝ × ℝ)}
    {ρ u : ℝ × ℝ → ℝ} {γ : ℝ → ℝ} {tStar : ℝ}
    (hU : IsOpen U) (hm : 0 < m) (hK : 0 < K)
    (hsol : IsRadialEulerSolution m K 3 U ρ u)
    (hρ : ContDiffOn ℝ 2 ρ U) (hu : ContDiffOn ℝ 2 u U)
    (hmem : (γ tStar, tStar) ∈ U)
    (hγ : HasDerivAt γ (charSpeed1 K 3 ρ u (γ tStar, tStar)) tStar)
    (hc1_neg : charSpeed1 K 3 ρ u (γ tStar, tStar) < 0)
    (hc2_pos : 0 < charSpeed2 K 3 ρ u (γ tStar, tStar))
    (h2R : IsTwoRarefaction m K 3 ρ u (γ tStar, tStar))
    (hβ0 : gradBeta m K 3 ρ u (γ tStar, tStar) = 0) :
    ChangesRToC (fun t ↦ gradBeta m K 3 ρ u (γ t, t)) tStar ∧
      ¬ ChangesCToR (fun t ↦ gradBeta m K 3 ρ u (γ t, t)) tStar := by
  have hr_pos : 0 < γ tStar := (hsol _ hmem).1
  have hd := hasDerivAt_gradBeta_along_flow hU hK hsol hρ hu hmem hc1_neg.ne hc2_pos.ne' hγ
  refine changesRToC_of_hasDerivAt_neg hd hβ0 ?_
  rw [hβ0]
  have hα_pos : 0 < gradAlpha m K 3 ρ u (γ tStar, tStar) := h2R
  have hcoeff : m * (charSpeed2 K 3 ρ u (γ tStar, tStar)) ^ 2 /
      (2 * γ tStar * charSpeed1 K 3 ρ u (γ tStar, tStar)) < 0 :=
    div_neg_of_pos_of_neg (mul_pos hm (sq_pos_of_pos hc2_pos)) (by nlinarith)
  nlinarith

/-- Subsonic wave-character transition (`c₁ < 0 < c₂`, 2-compression driving 1-wave):
if the 2-wave is compressive (`α < 0`) at a zero of `β` along a 1-characteristic, then the
1-wave transitions strictly from compression to rarefaction (`C → R`) and cannot transition
from `R` to `C`. -/
theorem subsonic_oneWave_CToR_of_twoCompression {m K : ℝ} {U : Set (ℝ × ℝ)}
    {ρ u : ℝ × ℝ → ℝ} {γ : ℝ → ℝ} {tStar : ℝ}
    (hU : IsOpen U) (hm : 0 < m) (hK : 0 < K)
    (hsol : IsRadialEulerSolution m K 3 U ρ u)
    (hρ : ContDiffOn ℝ 2 ρ U) (hu : ContDiffOn ℝ 2 u U)
    (hmem : (γ tStar, tStar) ∈ U)
    (hγ : HasDerivAt γ (charSpeed1 K 3 ρ u (γ tStar, tStar)) tStar)
    (hc1_neg : charSpeed1 K 3 ρ u (γ tStar, tStar) < 0)
    (hc2_pos : 0 < charSpeed2 K 3 ρ u (γ tStar, tStar))
    (h2C : IsTwoCompression m K 3 ρ u (γ tStar, tStar))
    (hβ0 : gradBeta m K 3 ρ u (γ tStar, tStar) = 0) :
    ChangesCToR (fun t ↦ gradBeta m K 3 ρ u (γ t, t)) tStar ∧
      ¬ ChangesRToC (fun t ↦ gradBeta m K 3 ρ u (γ t, t)) tStar := by
  have hr_pos : 0 < γ tStar := (hsol _ hmem).1
  have hd := hasDerivAt_gradBeta_along_flow hU hK hsol hρ hu hmem hc1_neg.ne hc2_pos.ne' hγ
  refine changesCToR_of_hasDerivAt_pos hd hβ0 ?_
  rw [hβ0]
  have hα_neg : gradAlpha m K 3 ρ u (γ tStar, tStar) < 0 := h2C
  have hcoeff : m * (charSpeed2 K 3 ρ u (γ tStar, tStar)) ^ 2 /
      (2 * γ tStar * charSpeed1 K 3 ρ u (γ tStar, tStar)) < 0 :=
    div_neg_of_pos_of_neg (mul_pos hm (sq_pos_of_pos hc2_pos)) (by nlinarith)
  nlinarith

/-- Complete asymmetric wave-character transition classification for subsonic `C²` radially
symmetric `γ = 3` Euler flows (`c₁ < 0 < c₂`, `m > 0`). -/
theorem subsonic_wave_character_transitions {m K : ℝ} {U : Set (ℝ × ℝ)}
    {ρ u : ℝ × ℝ → ℝ} (hU : IsOpen U) (hm : 0 < m) (hK : 0 < K)
    (hsol : IsRadialEulerSolution m K 3 U ρ u)
    (hρ : ContDiffOn ℝ 2 ρ U) (hu : ContDiffOn ℝ 2 u U) :
    (∀ (γ : ℝ → ℝ) (tStar : ℝ), (γ tStar, tStar) ∈ U →
      HasDerivAt γ (charSpeed2 K 3 ρ u (γ tStar, tStar)) tStar →
      charSpeed1 K 3 ρ u (γ tStar, tStar) < 0 →
      0 < charSpeed2 K 3 ρ u (γ tStar, tStar) →
      IsOneRarefaction m K 3 ρ u (γ tStar, tStar) →
      gradAlpha m K 3 ρ u (γ tStar, tStar) = 0 →
      ChangesCToR (fun t ↦ gradAlpha m K 3 ρ u (γ t, t)) tStar ∧
        ¬ ChangesRToC (fun t ↦ gradAlpha m K 3 ρ u (γ t, t)) tStar) ∧
    (∀ (γ : ℝ → ℝ) (tStar : ℝ), (γ tStar, tStar) ∈ U →
      HasDerivAt γ (charSpeed2 K 3 ρ u (γ tStar, tStar)) tStar →
      charSpeed1 K 3 ρ u (γ tStar, tStar) < 0 →
      0 < charSpeed2 K 3 ρ u (γ tStar, tStar) →
      IsOneCompression m K 3 ρ u (γ tStar, tStar) →
      gradAlpha m K 3 ρ u (γ tStar, tStar) = 0 →
      ChangesRToC (fun t ↦ gradAlpha m K 3 ρ u (γ t, t)) tStar ∧
        ¬ ChangesCToR (fun t ↦ gradAlpha m K 3 ρ u (γ t, t)) tStar) ∧
    (∀ (γ : ℝ → ℝ) (tStar : ℝ), (γ tStar, tStar) ∈ U →
      HasDerivAt γ (charSpeed1 K 3 ρ u (γ tStar, tStar)) tStar →
      charSpeed1 K 3 ρ u (γ tStar, tStar) < 0 →
      0 < charSpeed2 K 3 ρ u (γ tStar, tStar) →
      IsTwoRarefaction m K 3 ρ u (γ tStar, tStar) →
      gradBeta m K 3 ρ u (γ tStar, tStar) = 0 →
      ChangesRToC (fun t ↦ gradBeta m K 3 ρ u (γ t, t)) tStar ∧
        ¬ ChangesCToR (fun t ↦ gradBeta m K 3 ρ u (γ t, t)) tStar) ∧
    (∀ (γ : ℝ → ℝ) (tStar : ℝ), (γ tStar, tStar) ∈ U →
      HasDerivAt γ (charSpeed1 K 3 ρ u (γ tStar, tStar)) tStar →
      charSpeed1 K 3 ρ u (γ tStar, tStar) < 0 →
      0 < charSpeed2 K 3 ρ u (γ tStar, tStar) →
      IsTwoCompression m K 3 ρ u (γ tStar, tStar) →
      gradBeta m K 3 ρ u (γ tStar, tStar) = 0 →
      ChangesCToR (fun t ↦ gradBeta m K 3 ρ u (γ t, t)) tStar ∧
        ¬ ChangesRToC (fun t ↦ gradBeta m K 3 ρ u (γ t, t)) tStar) :=
  ⟨fun _ _ hmem hγ hc1 hc2 h1R hα0 ↦
      subsonic_twoWave_CToR_of_oneRarefaction hU hm hK hsol hρ hu hmem hγ hc1 hc2 h1R hα0,
   fun _ _ hmem hγ hc1 hc2 h1C hα0 ↦
      subsonic_twoWave_RToC_of_oneCompression hU hm hK hsol hρ hu hmem hγ hc1 hc2 h1C hα0,
   fun _ _ hmem hγ hc1 hc2 h2R hβ0 ↦
      subsonic_oneWave_RToC_of_twoRarefaction hU hm hK hsol hρ hu hmem hγ hc1 hc2 h2R hβ0,
   fun _ _ hmem hγ hc1 hc2 h2C hβ0 ↦
      subsonic_oneWave_CToR_of_twoCompression hU hm hK hsol hρ hu hmem hγ hc1 hc2 h2C hβ0⟩

end Theorem35

/-! ### 2. Section 3.3, Theorem 3.6: Inward Supersonic Wave-Character Transitions -/

section Theorem36

/-- Inward supersonic wave-character transition (`c₁ < c₂ < 0`, 1-rarefaction driving 2-wave):
if the 1-wave is rarefactive (`β > 0`) at a zero of `α` along a 2-characteristic, then the
2-wave transitions strictly from rarefaction to compression (`R → C`) and cannot transition
from `C` to `R`. -/
theorem inward_supersonic_twoWave_RToC_of_oneRarefaction {m K : ℝ} {U : Set (ℝ × ℝ)}
    {ρ u : ℝ × ℝ → ℝ} {γ : ℝ → ℝ} {tStar : ℝ}
    (hU : IsOpen U) (hm : 0 < m) (hK : 0 < K)
    (hsol : IsRadialEulerSolution m K 3 U ρ u)
    (hρ : ContDiffOn ℝ 2 ρ U) (hu : ContDiffOn ℝ 2 u U)
    (hmem : (γ tStar, tStar) ∈ U)
    (hγ : HasDerivAt γ (charSpeed2 K 3 ρ u (γ tStar, tStar)) tStar)
    (hc2_neg : charSpeed2 K 3 ρ u (γ tStar, tStar) < 0)
    (h1R : IsOneRarefaction m K 3 ρ u (γ tStar, tStar))
    (hα0 : gradAlpha m K 3 ρ u (γ tStar, tStar) = 0) :
    ChangesRToC (fun t ↦ gradAlpha m K 3 ρ u (γ t, t)) tStar ∧
      ¬ ChangesCToR (fun t ↦ gradAlpha m K 3 ρ u (γ t, t)) tStar := by
  have hc1_neg : charSpeed1 K 3 ρ u (γ tStar, tStar) < 0 :=
    (charSpeed1_lt_charSpeed2 hK (by norm_num) (hsol _ hmem).2.1).trans hc2_neg
  have hr_pos : 0 < γ tStar := (hsol _ hmem).1
  have hd := hasDerivAt_gradAlpha_along_flow hU hK hsol hρ hu hmem hc1_neg.ne hc2_neg.ne hγ
  refine changesRToC_of_hasDerivAt_neg hd hα0 ?_
  rw [hα0]
  have hβ_pos : 0 < gradBeta m K 3 ρ u (γ tStar, tStar) := h1R
  have hcoeff : m * (charSpeed1 K 3 ρ u (γ tStar, tStar)) ^ 2 /
      (2 * γ tStar * charSpeed2 K 3 ρ u (γ tStar, tStar)) < 0 :=
    div_neg_of_pos_of_neg (mul_pos hm (sq_pos_of_neg hc1_neg)) (by nlinarith)
  nlinarith

/-- Inward supersonic wave-character transition (`c₁ < c₂ < 0`, 1-compression driving 2-wave):
if the 1-wave is compressive (`β < 0`) at a zero of `α` along a 2-characteristic, then the
2-wave transitions strictly from compression to rarefaction (`C → R`) and cannot transition
from `R` to `C`. -/
theorem inward_supersonic_twoWave_CToR_of_oneCompression {m K : ℝ} {U : Set (ℝ × ℝ)}
    {ρ u : ℝ × ℝ → ℝ} {γ : ℝ → ℝ} {tStar : ℝ}
    (hU : IsOpen U) (hm : 0 < m) (hK : 0 < K)
    (hsol : IsRadialEulerSolution m K 3 U ρ u)
    (hρ : ContDiffOn ℝ 2 ρ U) (hu : ContDiffOn ℝ 2 u U)
    (hmem : (γ tStar, tStar) ∈ U)
    (hγ : HasDerivAt γ (charSpeed2 K 3 ρ u (γ tStar, tStar)) tStar)
    (hc2_neg : charSpeed2 K 3 ρ u (γ tStar, tStar) < 0)
    (h1C : IsOneCompression m K 3 ρ u (γ tStar, tStar))
    (hα0 : gradAlpha m K 3 ρ u (γ tStar, tStar) = 0) :
    ChangesCToR (fun t ↦ gradAlpha m K 3 ρ u (γ t, t)) tStar ∧
      ¬ ChangesRToC (fun t ↦ gradAlpha m K 3 ρ u (γ t, t)) tStar := by
  have hc1_neg : charSpeed1 K 3 ρ u (γ tStar, tStar) < 0 :=
    (charSpeed1_lt_charSpeed2 hK (by norm_num) (hsol _ hmem).2.1).trans hc2_neg
  have hr_pos : 0 < γ tStar := (hsol _ hmem).1
  have hd := hasDerivAt_gradAlpha_along_flow hU hK hsol hρ hu hmem hc1_neg.ne hc2_neg.ne hγ
  refine changesCToR_of_hasDerivAt_pos hd hα0 ?_
  rw [hα0]
  have hβ_neg : gradBeta m K 3 ρ u (γ tStar, tStar) < 0 := h1C
  have hcoeff : m * (charSpeed1 K 3 ρ u (γ tStar, tStar)) ^ 2 /
      (2 * γ tStar * charSpeed2 K 3 ρ u (γ tStar, tStar)) < 0 :=
    div_neg_of_pos_of_neg (mul_pos hm (sq_pos_of_neg hc1_neg)) (by nlinarith)
  nlinarith

/-- Inward supersonic wave-character transition (`c₁ < c₂ < 0`, 2-rarefaction driving 1-wave):
if the 2-wave is rarefactive (`α > 0`) at a zero of `β` along a 1-characteristic, then the
1-wave transitions strictly from rarefaction to compression (`R → C`) and cannot transition
from `C` to `R`. -/
theorem inward_supersonic_oneWave_RToC_of_twoRarefaction {m K : ℝ} {U : Set (ℝ × ℝ)}
    {ρ u : ℝ × ℝ → ℝ} {γ : ℝ → ℝ} {tStar : ℝ}
    (hU : IsOpen U) (hm : 0 < m) (hK : 0 < K)
    (hsol : IsRadialEulerSolution m K 3 U ρ u)
    (hρ : ContDiffOn ℝ 2 ρ U) (hu : ContDiffOn ℝ 2 u U)
    (hmem : (γ tStar, tStar) ∈ U)
    (hγ : HasDerivAt γ (charSpeed1 K 3 ρ u (γ tStar, tStar)) tStar)
    (hc2_neg : charSpeed2 K 3 ρ u (γ tStar, tStar) < 0)
    (h2R : IsTwoRarefaction m K 3 ρ u (γ tStar, tStar))
    (hβ0 : gradBeta m K 3 ρ u (γ tStar, tStar) = 0) :
    ChangesRToC (fun t ↦ gradBeta m K 3 ρ u (γ t, t)) tStar ∧
      ¬ ChangesCToR (fun t ↦ gradBeta m K 3 ρ u (γ t, t)) tStar := by
  have hc1_neg : charSpeed1 K 3 ρ u (γ tStar, tStar) < 0 :=
    (charSpeed1_lt_charSpeed2 hK (by norm_num) (hsol _ hmem).2.1).trans hc2_neg
  have hr_pos : 0 < γ tStar := (hsol _ hmem).1
  have hd := hasDerivAt_gradBeta_along_flow hU hK hsol hρ hu hmem hc1_neg.ne hc2_neg.ne hγ
  refine changesRToC_of_hasDerivAt_neg hd hβ0 ?_
  rw [hβ0]
  have hα_pos : 0 < gradAlpha m K 3 ρ u (γ tStar, tStar) := h2R
  have hcoeff : m * (charSpeed2 K 3 ρ u (γ tStar, tStar)) ^ 2 /
      (2 * γ tStar * charSpeed1 K 3 ρ u (γ tStar, tStar)) < 0 :=
    div_neg_of_pos_of_neg (mul_pos hm (sq_pos_of_neg hc2_neg)) (by nlinarith)
  nlinarith

/-- Inward supersonic wave-character transition (`c₁ < c₂ < 0`, 2-compression driving 1-wave):
if the 2-wave is compressive (`α < 0`) at a zero of `β` along a 1-characteristic, then the
1-wave transitions strictly from compression to rarefaction (`C → R`) and cannot transition
from `R` to `C`. -/
theorem inward_supersonic_oneWave_CToR_of_twoCompression {m K : ℝ} {U : Set (ℝ × ℝ)}
    {ρ u : ℝ × ℝ → ℝ} {γ : ℝ → ℝ} {tStar : ℝ}
    (hU : IsOpen U) (hm : 0 < m) (hK : 0 < K)
    (hsol : IsRadialEulerSolution m K 3 U ρ u)
    (hρ : ContDiffOn ℝ 2 ρ U) (hu : ContDiffOn ℝ 2 u U)
    (hmem : (γ tStar, tStar) ∈ U)
    (hγ : HasDerivAt γ (charSpeed1 K 3 ρ u (γ tStar, tStar)) tStar)
    (hc2_neg : charSpeed2 K 3 ρ u (γ tStar, tStar) < 0)
    (h2C : IsTwoCompression m K 3 ρ u (γ tStar, tStar))
    (hβ0 : gradBeta m K 3 ρ u (γ tStar, tStar) = 0) :
    ChangesCToR (fun t ↦ gradBeta m K 3 ρ u (γ t, t)) tStar ∧
      ¬ ChangesRToC (fun t ↦ gradBeta m K 3 ρ u (γ t, t)) tStar := by
  have hc1_neg : charSpeed1 K 3 ρ u (γ tStar, tStar) < 0 :=
    (charSpeed1_lt_charSpeed2 hK (by norm_num) (hsol _ hmem).2.1).trans hc2_neg
  have hr_pos : 0 < γ tStar := (hsol _ hmem).1
  have hd := hasDerivAt_gradBeta_along_flow hU hK hsol hρ hu hmem hc1_neg.ne hc2_neg.ne hγ
  refine changesCToR_of_hasDerivAt_pos hd hβ0 ?_
  rw [hβ0]
  have hα_neg : gradAlpha m K 3 ρ u (γ tStar, tStar) < 0 := h2C
  have hcoeff : m * (charSpeed2 K 3 ρ u (γ tStar, tStar)) ^ 2 /
      (2 * γ tStar * charSpeed1 K 3 ρ u (γ tStar, tStar)) < 0 :=
    div_neg_of_pos_of_neg (mul_pos hm (sq_pos_of_neg hc2_neg)) (by nlinarith)
  nlinarith

/-- Complete wave-character transition classification for inward supersonic `C²` radially
symmetric `γ = 3` Euler flows (`c₁ < c₂ < 0`, `m > 0`). -/
theorem inward_supersonic_wave_character_transitions {m K : ℝ} {U : Set (ℝ × ℝ)}
    {ρ u : ℝ × ℝ → ℝ} (hU : IsOpen U) (hm : 0 < m) (hK : 0 < K)
    (hsol : IsRadialEulerSolution m K 3 U ρ u)
    (hρ : ContDiffOn ℝ 2 ρ U) (hu : ContDiffOn ℝ 2 u U) :
    (∀ (γ : ℝ → ℝ) (tStar : ℝ), (γ tStar, tStar) ∈ U →
      HasDerivAt γ (charSpeed2 K 3 ρ u (γ tStar, tStar)) tStar →
      charSpeed2 K 3 ρ u (γ tStar, tStar) < 0 →
      IsOneRarefaction m K 3 ρ u (γ tStar, tStar) →
      gradAlpha m K 3 ρ u (γ tStar, tStar) = 0 →
      ChangesRToC (fun t ↦ gradAlpha m K 3 ρ u (γ t, t)) tStar ∧
        ¬ ChangesCToR (fun t ↦ gradAlpha m K 3 ρ u (γ t, t)) tStar) ∧
    (∀ (γ : ℝ → ℝ) (tStar : ℝ), (γ tStar, tStar) ∈ U →
      HasDerivAt γ (charSpeed2 K 3 ρ u (γ tStar, tStar)) tStar →
      charSpeed2 K 3 ρ u (γ tStar, tStar) < 0 →
      IsOneCompression m K 3 ρ u (γ tStar, tStar) →
      gradAlpha m K 3 ρ u (γ tStar, tStar) = 0 →
      ChangesCToR (fun t ↦ gradAlpha m K 3 ρ u (γ t, t)) tStar ∧
        ¬ ChangesRToC (fun t ↦ gradAlpha m K 3 ρ u (γ t, t)) tStar) ∧
    (∀ (γ : ℝ → ℝ) (tStar : ℝ), (γ tStar, tStar) ∈ U →
      HasDerivAt γ (charSpeed1 K 3 ρ u (γ tStar, tStar)) tStar →
      charSpeed2 K 3 ρ u (γ tStar, tStar) < 0 →
      IsTwoRarefaction m K 3 ρ u (γ tStar, tStar) →
      gradBeta m K 3 ρ u (γ tStar, tStar) = 0 →
      ChangesRToC (fun t ↦ gradBeta m K 3 ρ u (γ t, t)) tStar ∧
        ¬ ChangesCToR (fun t ↦ gradBeta m K 3 ρ u (γ t, t)) tStar) ∧
    (∀ (γ : ℝ → ℝ) (tStar : ℝ), (γ tStar, tStar) ∈ U →
      HasDerivAt γ (charSpeed1 K 3 ρ u (γ tStar, tStar)) tStar →
      charSpeed2 K 3 ρ u (γ tStar, tStar) < 0 →
      IsTwoCompression m K 3 ρ u (γ tStar, tStar) →
      gradBeta m K 3 ρ u (γ tStar, tStar) = 0 →
      ChangesCToR (fun t ↦ gradBeta m K 3 ρ u (γ t, t)) tStar ∧
        ¬ ChangesRToC (fun t ↦ gradBeta m K 3 ρ u (γ t, t)) tStar) :=
  ⟨fun _ _ hmem hγ hc2 h1R hα0 ↦
      inward_supersonic_twoWave_RToC_of_oneRarefaction hU hm hK hsol hρ hu hmem hγ hc2 h1R hα0,
   fun _ _ hmem hγ hc2 h1C hα0 ↦
      inward_supersonic_twoWave_CToR_of_oneCompression hU hm hK hsol hρ hu hmem hγ hc2 h1C hα0,
   fun _ _ hmem hγ hc2 h2R hβ0 ↦
      inward_supersonic_oneWave_RToC_of_twoRarefaction hU hm hK hsol hρ hu hmem hγ hc2 h2R hβ0,
   fun _ _ hmem hγ hc2 h2C hβ0 ↦
      inward_supersonic_oneWave_CToR_of_twoCompression hU hm hK hsol hρ hu hmem hγ hc2 h2C hβ0⟩

end Theorem36

/-! ### 3. Section 3.3, Theorem 3.7: Invariant Mixed-Character Domains (Case 3) -/

section Theorem37

/-- Invariant mixed-character domain `{α > 0, β < 0}` (2-rarefaction, 1-compression) on
`D([a, b], T)` for `C²` radially symmetric `γ = 3` Euler solutions (`0 ≤ m`, `0 < K`) remaining
inward supersonic (`c₂ < 0`, hence `c₁ < c₂ < 0`) on `D([a, b], T)`. -/
theorem inward_supersonic_invariant_twoRarefaction_oneCompression {m K a b T : ℝ}
    {U : Set (ℝ × ℝ)} {ρ u ξ ψ : ℝ × ℝ → ℝ}
    (hab : a ≤ b) (hT : 0 ≤ T) (hU : IsOpen U) (hm : 0 ≤ m) (hK : 0 < K)
    (hsol : IsRadialEulerSolution m K 3 U ρ u)
    (hρ : ContDiffOn ℝ 2 ρ U) (hu : ContDiffOn ℝ 2 u U)
    (hξ : IsCharFlow (charSpeed1 K 3 ρ u) (Icc a b) T U ξ)
    (hψ : IsCharFlow (charSpeed2 K 3 ρ u) (Icc a b) T U ψ)
    (hinward : ∀ p ∈ domainOfInfluence ξ ψ (Icc a b) T, charSpeed2 K 3 ρ u p < 0)
    (hα_init : ∀ r ∈ Icc a b, 0 < gradAlpha m K 3 ρ u (r, 0))
    (hβ_init : ∀ r ∈ Icc a b, gradBeta m K 3 ρ u (r, 0) < 0) :
    ∀ p ∈ domainOfInfluence ξ ψ (Icc a b) T,
      0 < gradAlpha m K 3 ρ u p ∧ gradBeta m K 3 ρ u p < 0 := by
  have hneg : ∀ p ∈ domainOfInfluence ξ ψ (Icc a b) T,
      charSpeed1 K 3 ρ u p < 0 ∧ charSpeed2 K 3 ρ u p < 0 := fun p hp ↦ by
    have hc2 := hinward p hp
    have hlt := charSpeed1_lt_charSpeed2 (u := u) hK (by norm_num : (0 : ℝ) < 3)
      (hsol p (domainOfInfluence_subset_of_isCharFlow hξ hp)).2.1
    exact ⟨hlt.trans hc2, hc2⟩
  have hres := coupled_riccati_sign_invariance (sα := 1) (sβ := -1) hab hT hU hK hsol hρ hu hξ hψ
    (fun p hp ↦ ⟨(hneg p hp).1.ne, (hneg p hp).2.ne⟩)
    (fun p hp ↦ by
      have hr : 0 < p.1 := (hsol p (domainOfInfluence_subset_of_isCharFlow hξ hp)).1
      have hc1 := (hneg p hp).1
      have hc2 := (hneg p hp).2
      constructor
      · have hd : m * (charSpeed1 K 3 ρ u p) ^ 2 / (2 * p.1 * charSpeed2 K 3 ρ u p) ≤ 0 :=
          div_nonpos_of_nonneg_of_nonpos (mul_nonneg hm (sq_nonneg _)) (by nlinarith)
        linarith
      · have hd : m * (charSpeed2 K 3 ρ u p) ^ 2 / (2 * p.1 * charSpeed1 K 3 ρ u p) ≤ 0 :=
          div_nonpos_of_nonneg_of_nonpos (mul_nonneg hm (sq_nonneg _)) (by nlinarith)
        linarith)
    (by norm_num) (by norm_num)
    (fun r hr ↦ ⟨by linarith [hα_init r hr], by linarith [hβ_init r hr]⟩)
  intro p hp
  have h := hres p hp
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Invariant mixed-character domain `{α < 0, β > 0}` (2-compression, 1-rarefaction) on
`D([a, b], T)` for `C²` radially symmetric `γ = 3` Euler solutions (`0 ≤ m`, `0 < K`) remaining
inward supersonic (`c₂ < 0`, hence `c₁ < c₂ < 0`) on `D([a, b], T)`. -/
theorem inward_supersonic_invariant_twoCompression_oneRarefaction {m K a b T : ℝ}
    {U : Set (ℝ × ℝ)} {ρ u ξ ψ : ℝ × ℝ → ℝ}
    (hab : a ≤ b) (hT : 0 ≤ T) (hU : IsOpen U) (hm : 0 ≤ m) (hK : 0 < K)
    (hsol : IsRadialEulerSolution m K 3 U ρ u)
    (hρ : ContDiffOn ℝ 2 ρ U) (hu : ContDiffOn ℝ 2 u U)
    (hξ : IsCharFlow (charSpeed1 K 3 ρ u) (Icc a b) T U ξ)
    (hψ : IsCharFlow (charSpeed2 K 3 ρ u) (Icc a b) T U ψ)
    (hinward : ∀ p ∈ domainOfInfluence ξ ψ (Icc a b) T, charSpeed2 K 3 ρ u p < 0)
    (hα_init : ∀ r ∈ Icc a b, gradAlpha m K 3 ρ u (r, 0) < 0)
    (hβ_init : ∀ r ∈ Icc a b, 0 < gradBeta m K 3 ρ u (r, 0)) :
    ∀ p ∈ domainOfInfluence ξ ψ (Icc a b) T,
      gradAlpha m K 3 ρ u p < 0 ∧ 0 < gradBeta m K 3 ρ u p := by
  have hneg : ∀ p ∈ domainOfInfluence ξ ψ (Icc a b) T,
      charSpeed1 K 3 ρ u p < 0 ∧ charSpeed2 K 3 ρ u p < 0 := fun p hp ↦ by
    have hc2 := hinward p hp
    have hlt := charSpeed1_lt_charSpeed2 (u := u) hK (by norm_num : (0 : ℝ) < 3)
      (hsol p (domainOfInfluence_subset_of_isCharFlow hξ hp)).2.1
    exact ⟨hlt.trans hc2, hc2⟩
  have hres := coupled_riccati_sign_invariance (sα := -1) (sβ := 1) hab hT hU hK hsol hρ hu hξ hψ
    (fun p hp ↦ ⟨(hneg p hp).1.ne, (hneg p hp).2.ne⟩)
    (fun p hp ↦ by
      have hr : 0 < p.1 := (hsol p (domainOfInfluence_subset_of_isCharFlow hξ hp)).1
      have hc1 := (hneg p hp).1
      have hc2 := (hneg p hp).2
      constructor
      · have hd : m * (charSpeed1 K 3 ρ u p) ^ 2 / (2 * p.1 * charSpeed2 K 3 ρ u p) ≤ 0 :=
          div_nonpos_of_nonneg_of_nonpos (mul_nonneg hm (sq_nonneg _)) (by nlinarith)
        linarith
      · have hd : m * (charSpeed2 K 3 ρ u p) ^ 2 / (2 * p.1 * charSpeed1 K 3 ρ u p) ≤ 0 :=
          div_nonpos_of_nonneg_of_nonpos (mul_nonneg hm (sq_nonneg _)) (by nlinarith)
        linarith)
    (by norm_num) (by norm_num)
    (fun r hr ↦ ⟨by linarith [hα_init r hr], by linarith [hβ_init r hr]⟩)
  intro p hp
  have h := hres p hp
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

end Theorem37

end Papers.arxiv_2603_09929
