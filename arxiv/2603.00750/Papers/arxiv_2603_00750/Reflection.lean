module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander R. Pruss, "A simple integral
   representation of single-event scoring rules", arXiv:2603.00750 (v1),
   https://arxiv.org/abs/2603.00750. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00750.Converse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Dual Integral Representation and Reflection Symmetry

This module establishes the dual integral representation of the first component $T$ in terms of
the second component $F$ (corresponding to reflection symmetry $x \mapsto 1 - x$)
from Alexander R. Pruss, "A simple integral representation of single-event scoring rules"
(`arXiv:2603.00750v1`), under standard Lean axioms.

## Main declarations

- `reprFirst`: the dual representation of $T$ in terms of $F$, shift constant $C \in \mathbb{R}$,
  and endpoint jump $c \in [0, \infty]$, satisfying
  `reprFirst F C c = dualRule (reprSecond (dualRule F) C c)`.
- `tendsto_reprFirst_nhdsWithin_zero`: existence of the right-hand limit
  $\lim_{y \to 0^+} \mathrm{reprFirst}\,F\,C\,c\,(y) \in [-\infty, \infty)$ under
  `IsIntegrableRule F`.
- `isProperScoringRule_reprFirst`, `isProperScoringRule_reprFirst_real`: forward sufficiency
  theorems for `(reprFirst F C c, F)`.
- `eq_reprFirst_of_isProperScoringRule_of_continuousAt_one`,
  `eq_reprFirst_of_isProperScoringRule_of_second_one_ne_bot`,
  `eq_reprFirst_real_of_isProperScoringRule`,
  `exists_reprFirst_jump_of_isProperScoringRule`: converse representation theorems for $T$ in
  terms of $F$.
- `negInvOneSubRule`, `not_exists_isProperScoringRule_negInvOneSubRule`: dual integrability
  counterexample $F(x) = -1 / (1 - x)$ on $[0, 1)$.

## Source correspondence

- Reflection symmetry (`representation.tex`, lines 179–180) and dual integral representation
  (`\label{cor:F}`, `representation.tex`, lines 182–193): `reprFirst`,
  `reprFirst_eq_dualRule_reprSecond`, `tendsto_reprFirst_nhdsWithin_zero`,
  `isProperScoringRule_reprFirst`, `isProperScoringRule_reprFirst_real`,
  `isProperScoringRule_reprFirst_of_second_one_ne_bot`,
  `eq_reprFirst_of_isProperScoringRule_of_continuousAt_one`,
  `eq_reprFirst_of_isProperScoringRule_of_second_one_ne_bot`,
  `eq_reprFirst_real_of_isProperScoringRule`, `exists_reprFirst_jump_of_isProperScoringRule`.
- Dual integrability sharpness counterexample (`\label{cor:F}`, lines 182–193):
  `negInvOneSubRule`, `not_exists_isProperScoringRule_negInvOneSubRule`.

## Formalization Notes

- In `\label{cor:F}` (`representation.tex`, lines 182–193, `arXiv:2603.00750v1`), symmetrically
  to `\label{thm:repr}`, Lebesgue integrability of $F$ on $(0, 1)$ (`IsIntegrableRule F`) is
  required for the forward direction (`not_exists_isProperScoringRule_negInvOneSubRule`) and for
  existence of the right-hand limit $\lim_{x \to 0^+} T(x)$ (`tendsto_reprFirst_nhdsWithin_zero`).
- By reflection symmetry $x \mapsto 1 - x$, the continuity condition in line 189 and potential
  $-\infty$ value in line 191 occur at $x = 0$ (symmetric to $x = 1$ in `\label{thm:repr}`),
  while $T(1)$ may have an upward jump $c_1 \ge 0$ when $F(1) = -\infty$
  (`exists_reprFirst_jump_of_isProperScoringRule`) and $c = +\infty$ can occur at $x = 0$.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2603_00750

private lemma map_symm_nhdsLT_one :
    Filter.map unitInterval.symm (𝓝[<] (1 : unitInterval)) = 𝓝[>] (0 : unitInterval) := by
  have h1 : unitInterval.symm (1 : unitInterval) = 0 := unitInterval.symm_one
  have h0 : unitInterval.symm (0 : unitInterval) = 1 := unitInterval.symm_zero
  have ht1 : Tendsto unitInterval.symm (𝓝 (1 : unitInterval)) (𝓝 0) :=
    h1 ▸ (unitInterval.continuous_symm.continuousAt (x := (1 : unitInterval))).tendsto
  have ht0 : Tendsto unitInterval.symm (𝓝 (0 : unitInterval)) (𝓝 1) :=
    h0 ▸ (unitInterval.continuous_symm.continuousAt (x := (0 : unitInterval))).tendsto
  have hlt : Tendsto unitInterval.symm (𝓝[<] (1 : unitInterval)) (𝓝[>] (0 : unitInterval)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (ht1.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with y hy
          simpa only [mem_Ioi, ← h1] using unitInterval.strictAnti_symm hy)
  have hgt : Tendsto unitInterval.symm (𝓝[>] (0 : unitInterval)) (𝓝[<] (1 : unitInterval)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (ht0.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with y hy
          simpa only [mem_Iio, ← h0] using unitInterval.strictAnti_symm hy)
  apply le_antisymm hlt
  calc 𝓝[>] (0 : unitInterval)
      = Filter.map (unitInterval.symm ∘ unitInterval.symm) (𝓝[>] (0 : unitInterval)) := by
          simp [Function.comp_def, unitInterval.symm_symm]
    _ = Filter.map unitInterval.symm (Filter.map unitInterval.symm (𝓝[>] (0 : unitInterval))) :=
        (Filter.map_map).symm
    _ ≤ Filter.map unitInterval.symm (𝓝[<] (1 : unitInterval)) := Filter.map_mono hgt

private lemma map_symm_nhdsGT_zero :
    Filter.map unitInterval.symm (𝓝[>] (0 : unitInterval)) = 𝓝[<] (1 : unitInterval) := by
  calc Filter.map unitInterval.symm (𝓝[>] (0 : unitInterval))
      = Filter.map unitInterval.symm (Filter.map unitInterval.symm (𝓝[<] (1 : unitInterval))) := by
          rw [map_symm_nhdsLT_one]
    _ = Filter.map (unitInterval.symm ∘ unitInterval.symm) (𝓝[<] (1 : unitInterval)) :=
        Filter.map_map
    _ = 𝓝[<] (1 : unitInterval) := by simp [Function.comp_def, unitInterval.symm_symm]

private lemma limUnder_dualRule_nhdsLT_one (g : unitInterval → EReal) :
    limUnder (𝓝[<] (1 : unitInterval)) (dualRule g) =
      limUnder (𝓝[>] (0 : unitInterval)) g := by
  have hcomp : dualRule g = g ∘ unitInterval.symm := funext fun x ↦ dualRule_apply g x
  rw [limUnder, hcomp, ← Filter.map_map, map_symm_nhdsLT_one]
  rfl

/-- Dual integral representation of the first component $T$ in terms of the second component $F$,
a real shift constant $C \in \mathbb{R}$, and an endpoint drop $c \in [0, \infty]$:
for $x > 0$, $T(x) = C - \frac{(1 - x) F(x)}{x} + \int_x^{1/2} \frac{F(u)}{u^2}\,du$;
at $x = 0$, $T(0) = -c + \lim_{y \to 0^+} T(y)$ when $F$ is continuous at $0$, and $T(0) = -\infty$
otherwise. -/
def reprFirst (F : unitInterval → EReal) (C : ℝ) (c : EReal) (x : unitInterval) : EReal := by
  classical
  exact if 0 < x then
    (C : EReal) - ((((1 - (x : ℝ)) / (x : ℝ)) : ℝ) : EReal) * F x + dualKernelIntegral F x
  else if ContinuousAt F 0 then
    -c + limUnder (𝓝[>] (0 : unitInterval)) (fun y : unitInterval ↦
      (C : EReal) - ((((1 - (y : ℝ)) / (y : ℝ)) : ℝ) : EReal) * F y + dualKernelIntegral F y)
  else
    ⊥

theorem reprFirst_def (F : unitInterval → EReal) (C : ℝ) (c : EReal) (x : unitInterval) :
    reprFirst F C c x = by
      classical
      exact if 0 < x then
        (C : EReal) - ((((1 - (x : ℝ)) / (x : ℝ)) : ℝ) : EReal) * F x + dualKernelIntegral F x
      else if ContinuousAt F 0 then
        -c + limUnder (𝓝[>] (0 : unitInterval)) (fun y : unitInterval ↦
          (C : EReal) - ((((1 - (y : ℝ)) / (y : ℝ)) : ℝ) : EReal) * F y + dualKernelIntegral F y)
      else
        ⊥ := by
  rfl

/-- Exact reflection identity relating the dual integral representation `reprFirst F C c` to
the forward integral representation `reprSecond (dualRule F) C c`. -/
theorem reprFirst_eq_dualRule_reprSecond (F : unitInterval → EReal) (C : ℝ) (c : EReal) :
    reprFirst F C c = dualRule (reprSecond (dualRule F) C c) := by
  classical
  ext x
  rw [reprFirst_def, dualRule_apply, reprSecond_def]
  have hpos_iff : 0 < x ↔ unitInterval.symm x < 1 := by
    rw [← unitInterval.symm_zero, unitInterval.strictAnti_symm.lt_iff_gt]
  by_cases hx : 0 < x
  · have hsx : unitInterval.symm x < 1 := hpos_iff.mp hx
    rw [ite_eq_left hx, ite_eq_left hsx, dualRule_apply, unitInterval.symm_symm,
      dualKernelIntegral_eq_orientedKernelIntegral_dualRule]
    congr 2
    simp only [unitInterval.coe_symm_eq, sub_sub_cancel]
  · have hsx : ¬ unitInterval.symm x < 1 := mt hpos_iff.mpr hx
    rw [ite_eq_right hx, ite_eq_right hsx]
    by_cases hF0 : ContinuousAt F 0
    · have hFd1 : ContinuousAt (dualRule F) 1 := continuousAt_dualRule_one_iff.mpr hF0
      rw [ite_eq_left hF0, ite_eq_left hFd1]
      congr 1
      have hfun : (fun y : unitInterval ↦
          (C : EReal) - (((y : ℝ) / (1 - (y : ℝ)) : ℝ) : EReal) * dualRule F y +
            orientedKernelIntegral (dualRule F) y) ∘ unitInterval.symm =
          fun y : unitInterval ↦
            (C : EReal) - ((((1 - (y : ℝ)) / (y : ℝ)) : ℝ) : EReal) * F y +
              dualKernelIntegral F y := by
        ext y
        simp only [Function.comp_def, dualRule_apply, unitInterval.symm_symm,
          unitInterval.coe_symm_eq, sub_sub_cancel,
          dualKernelIntegral_eq_orientedKernelIntegral_dualRule]
      rw [limUnder, ← hfun, ← Filter.map_map, map_symm_nhdsGT_zero]
      rfl
    · have hFd1 : ¬ ContinuousAt (dualRule F) 1 := mt continuousAt_dualRule_one_iff.mp hF0
      rw [ite_eq_right hF0, ite_eq_right hFd1]

/-- Evaluation of `reprFirst F C c x` on the half-open interval $(0, 1]$. -/
theorem reprFirst_of_pos {F : unitInterval → EReal} {C : ℝ} {c : EReal} {x : unitInterval}
    (hx : 0 < x) :
    reprFirst F C c x =
      (C : EReal) - ((((1 - (x : ℝ)) / (x : ℝ)) : ℝ) : EReal) * F x + dualKernelIntegral F x := by
  classical
  rw [reprFirst_def, ite_eq_left hx]

/-- Evaluation of `reprFirst F C c 0` when $F$ is continuous at $0$: equals
$-c + \lim_{y \to 0^+} \mathrm{reprFirst}\,F\,C\,c\,(y)$. -/
theorem reprFirst_zero_of_continuousAt {F : unitInterval → EReal} (C : ℝ) (c : EReal)
    (hF0 : ContinuousAt F 0) :
    reprFirst F C c 0 = -c + limUnder (𝓝[>] (0 : unitInterval)) (reprFirst F C c) := by
  have heq : dualRule (reprFirst F C c) = reprSecond (dualRule F) C c := by
    rw [reprFirst_eq_dualRule_reprSecond, dualRule_dualRule]
  rw [← limUnder_dualRule_nhdsLT_one, heq, reprFirst_eq_dualRule_reprSecond, dualRule_apply,
    unitInterval.symm_zero,
    reprSecond_one_of_continuousAt C c (continuousAt_dualRule_one_iff.mpr hF0)]

/-- Evaluation of `reprFirst F C c 0` when $F$ is not continuous at $0$: equals $-\infty$ (`⊥`). -/
theorem reprFirst_zero_of_not_continuousAt {F : unitInterval → EReal} (C : ℝ) (c : EReal)
    (hF0 : ¬ ContinuousAt F 0) :
    reprFirst F C c 0 = ⊥ := by
  classical
  rw [reprFirst_def, ite_eq_right (lt_irrefl _), ite_eq_right hF0]

private lemma dualRule_repr_hypotheses {F : unitInterval → EReal}
    (hanti : Antitone F) (htop : ∀ x, F x ≠ ⊤)
    (hbot : ∀ x : unitInterval, 0 < x → x < 1 → F x ≠ ⊥) (hint : IsIntegrableRule F) :
    Monotone (dualRule F) ∧ (∀ x, dualRule F x ≠ ⊤) ∧
      (∀ x : unitInterval, 0 < x → x < 1 → dualRule F x ≠ ⊥) ∧ IsIntegrableRule (dualRule F) := by
  refine ⟨monotone_dualRule_iff.mpr hanti, fun x ↦ ?_, fun x hx0 hx1 ↦ ?_,
    isIntegrableRule_dualRule_iff.mpr hint⟩
  · rw [dualRule_apply]; exact htop (unitInterval.symm x)
  · rw [dualRule_apply]
    have hsx0 : 0 < unitInterval.symm x := by
      rw [← unitInterval.symm_one]; exact unitInterval.strictAnti_symm hx1
    have hsx1 : unitInterval.symm x < 1 := by
      rw [← unitInterval.symm_zero]; exact unitInterval.strictAnti_symm hx0
    exact hbot (unitInterval.symm x) hsx0 hsx1

/-- Existence of the right-hand limit $\lim_{y \to 0^+} \mathrm{reprFirst}\,F\,C\,c\,(y) \in
[-\infty, \infty)$ under antitonicity, interior finiteness, and `IsIntegrableRule F`. -/
theorem tendsto_reprFirst_nhdsWithin_zero {F : unitInterval → EReal}
    (hanti : Antitone F) (htop : ∀ x, F x ≠ ⊤)
    (hbot : ∀ x : unitInterval, 0 < x → x < 1 → F x ≠ ⊥) (hint : IsIntegrableRule F)
    (C : ℝ) (c : EReal) :
    ∃ L : EReal, L ≠ ⊤ ∧ Tendsto (reprFirst F C c) (𝓝[>] (0 : unitInterval)) (𝓝 L) := by
  obtain ⟨hmono_d, htop_d, hbot_d, hint_d⟩ := dualRule_repr_hypotheses hanti htop hbot hint
  obtain ⟨L, hL_top, hL_tend⟩ :=
    tendsto_reprSecond_nhdsWithin_one hmono_d htop_d hbot_d hint_d C c
  have hcomp : reprFirst F C c = reprSecond (dualRule F) C c ∘ unitInterval.symm := by
    ext x; rw [reprFirst_eq_dualRule_reprSecond, dualRule_apply]; rfl
  refine ⟨L, hL_top, ?_⟩
  rw [hcomp, ← tendsto_map'_iff, map_symm_nhdsGT_zero]
  exact hL_tend

/-- Dual forward integral representation: for any antitone $F : [0, 1] \to [-\infty, \infty)$ that
is finite on $(0, 1)$ and integrable over $(0, 1)$, and any $C \in \mathbb{R}$ and
$c \in [0, \infty]$, `(reprFirst F C c, F)` is a proper single-event scoring rule. -/
theorem isProperScoringRule_reprFirst {F : unitInterval → EReal}
    (hanti : Antitone F) (htop : ∀ x, F x ≠ ⊤)
    (hbot : ∀ x : unitInterval, 0 < x → x < 1 → F x ≠ ⊥) (hint : IsIntegrableRule F)
    (C : ℝ) {c : EReal} (hc : 0 ≤ c) :
    IsProperScoringRule (reprFirst F C c) F := by
  rw [reprFirst_eq_dualRule_reprSecond]
  obtain ⟨hmono_d, htop_d, hbot_d, hint_d⟩ := dualRule_repr_hypotheses hanti htop hbot hint
  have hrepr := isProperScoringRule_reprSecond hmono_d htop_d hbot_d hint_d C hc
  rw [← isProperScoringRule_dualRule_iff, dualRule_dualRule] at hrepr
  exact hrepr

/-- Specialization of `isProperScoringRule_reprFirst` to a nonnegative real jump $c \ge 0$. -/
theorem isProperScoringRule_reprFirst_real {F : unitInterval → EReal}
    (hanti : Antitone F) (htop : ∀ x, F x ≠ ⊤)
    (hbot : ∀ x : unitInterval, 0 < x → x < 1 → F x ≠ ⊥) (hint : IsIntegrableRule F)
    (C : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    IsProperScoringRule (reprFirst F C (c : EReal)) F := by
  exact isProperScoringRule_reprFirst hanti htop hbot hint C (EReal.coe_nonneg.mpr hc)

/-- Bounded-below dual forward integral representation: if $F : [0, 1] \to [-\infty, \infty)$ is
antitone with $F(1) \neq -\infty$, then `IsIntegrableRule F` holds automatically and
`(reprFirst F C c, F)` is proper for all $C \in \mathbb{R}$ and $c \ge 0$. -/
theorem isProperScoringRule_reprFirst_of_second_one_ne_bot {F : unitInterval → EReal}
    (hanti : Antitone F) (htop : ∀ x, F x ≠ ⊤) (h1 : F 1 ≠ ⊥)
    (C : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    IsProperScoringRule (reprFirst F C (c : EReal)) F := by
  have hbot : ∀ x : unitInterval, 0 < x → x < 1 → F x ≠ ⊥ := fun x _ _ ↦
    ne_bot_of_le_ne_bot h1 (hanti x.2.2)
  have h1d : dualRule F 0 ≠ ⊥ := by simpa [dualRule_apply] using h1
  have htop_d : ∀ x, dualRule F x ≠ ⊤ := fun x ↦ by
    rw [dualRule_apply]; exact htop (unitInterval.symm x)
  have hint : IsIntegrableRule F :=
    isIntegrableRule_dualRule_iff.mp
      (isIntegrableRule_of_monotone_of_zero_ne_bot (monotone_dualRule_iff.mpr hanti)
        htop_d h1d)
  exact isProperScoringRule_reprFirst_real hanti htop hbot hint C hc

/-- Sharp dual converse integral representation: if $(T, F)$ is a proper single-event scoring
rule and $T$ is continuous at $1$ (including whenever $F(1) \neq -\infty$), then
$T = \mathrm{reprFirst}\,F\,C\,c$ for some real constant $C \in \mathbb{R}$ and
$c \in [0, \infty]$. -/
theorem eq_reprFirst_of_isProperScoringRule_of_continuousAt_one {T F : unitInterval → EReal}
    (h : IsProperScoringRule T F) (hT1 : ContinuousAt T 1) :
    ∃ C : ℝ, ∃ c : EReal, 0 ≤ c ∧ T = reprFirst F C c := by
  have hd : IsProperScoringRule (dualRule F) (dualRule T) :=
    isProperScoringRule_dualRule_iff.mpr h
  have hT0 : ContinuousAt (dualRule T) 0 := continuousAt_dualRule_zero_iff.mpr hT1
  obtain ⟨C, c, hc, hEq⟩ := eq_reprSecond_of_isProperScoringRule_of_continuousAt_zero hd hT0
  refine ⟨C, c, hc, ?_⟩
  rw [reprFirst_eq_dualRule_reprSecond, ← hEq, dualRule_dualRule]

/-- Dual converse integral representation when $F(1) \neq -\infty$. -/
theorem eq_reprFirst_of_isProperScoringRule_of_second_one_ne_bot {T F : unitInterval → EReal}
    (h : IsProperScoringRule T F) (hF1 : F 1 ≠ ⊥) :
    ∃ C : ℝ, ∃ c : EReal, 0 ≤ c ∧ T = reprFirst F C c := by
  have hd : IsProperScoringRule (dualRule F) (dualRule T) :=
    isProperScoringRule_dualRule_iff.mpr h
  have hFd0 : dualRule F 0 ≠ ⊥ := by simpa [dualRule_apply] using hF1
  obtain ⟨C, c, hc, hEq⟩ := eq_reprSecond_of_isProperScoringRule_of_first_zero_ne_bot hd hFd0
  refine ⟨C, c, hc, ?_⟩
  rw [reprFirst_eq_dualRule_reprSecond, ← hEq, dualRule_dualRule]

/-- Finite-codomain / real-$c$ dual converse representation: if $(T, F)$ is proper, $T$ is
continuous at $1$, and $T(0) \neq -\infty$ whenever $F$ is continuous at $0$ and
$\lim_{x \to 0^+} T(x) \neq -\infty$, then $T = \mathrm{reprFirst}\,F\,C\,(c : EReal)$ for
real constants $C \in \mathbb{R}$ and $c \ge 0$. -/
theorem eq_reprFirst_real_of_isProperScoringRule {T F : unitInterval → EReal}
    (h : IsProperScoringRule T F) (hT1 : ContinuousAt T 1)
    (hfin0 : T 0 = ⊥ → ¬ ContinuousAt F 0 ∨
      limUnder (𝓝[>] (0 : unitInterval)) T = ⊥) :
    ∃ C c : ℝ, 0 ≤ c ∧ T = reprFirst F C (c : EReal) := by
  have hd : IsProperScoringRule (dualRule F) (dualRule T) :=
    isProperScoringRule_dualRule_iff.mpr h
  have hT0 : ContinuousAt (dualRule T) 0 := continuousAt_dualRule_zero_iff.mpr hT1
  have hfin1 : dualRule T 1 = ⊥ → ¬ ContinuousAt (dualRule F) 1 ∨
      limUnder (𝓝[<] (1 : unitInterval)) (dualRule T) = ⊥ := by
    intro hdt1
    have hT0_bot : T 0 = ⊥ := by simpa [dualRule_apply] using hdt1
    rcases hfin0 hT0_bot with hnc | hlim
    · exact Or.inl (mt continuousAt_dualRule_one_iff.mp hnc)
    · exact Or.inr (by rwa [limUnder_dualRule_nhdsLT_one])
  obtain ⟨C, c, hc, hEq⟩ := eq_reprSecond_real_of_isProperScoringRule hd hT0 hfin1
  refine ⟨C, c, hc, ?_⟩
  rw [reprFirst_eq_dualRule_reprSecond, ← hEq, dualRule_dualRule]

/-- Complete unconditional dual converse for all proper single-event scoring rules `(T, F)`:
`T` equals `reprFirst F C c` everywhere on `[0, 1)`, and at `x = 1` equals
`reprFirst F C c 1 + c₁` for some jump `c₁ ≥ 0`, with `c₁ = 0` whenever $F(1) \neq -\infty$. -/
theorem exists_reprFirst_jump_of_isProperScoringRule {T F : unitInterval → EReal}
    (h : IsProperScoringRule T F) :
    ∃ C c₁ : ℝ, ∃ c : EReal, 0 ≤ c₁ ∧ 0 ≤ c ∧ (F 1 ≠ ⊥ → c₁ = 0) ∧
      (∀ x : unitInterval, x ≠ 1 → T x = reprFirst F C c x) ∧
      T 1 = reprFirst F C c 1 + (c₁ : EReal) := by
  have hd : IsProperScoringRule (dualRule F) (dualRule T) :=
    isProperScoringRule_dualRule_iff.mpr h
  obtain ⟨C, c₁, c, hc₁, hc, himp, hne0, h0⟩ :=
    exists_reprSecond_jump_of_isProperScoringRule hd
  refine ⟨C, c₁, c, hc₁, hc, ?_, fun x hx1 ↦ ?_, ?_⟩
  · intro hF1; apply himp; simpa [dualRule_apply] using hF1
  · have hsx0 : unitInterval.symm x ≠ 0 := by
      intro hsx; apply hx1; rw [← unitInterval.symm_symm x, hsx, unitInterval.symm_zero]
    have hx := hne0 (unitInterval.symm x) hsx0
    rw [dualRule_apply, unitInterval.symm_symm] at hx
    rw [hx, reprFirst_eq_dualRule_reprSecond, dualRule_apply]
  · have h1 : dualRule T 0 = T 1 := by simp [dualRule_apply]
    rw [← h1, h0, reprFirst_eq_dualRule_reprSecond, dualRule_apply, unitInterval.symm_one]

/-- Dual non-integrable antitone rule $F(x) = -1/(1 - x)$ on $[0, 1)$ with $F(1) = -\infty$. -/
def negInvOneSubRule (x : unitInterval) : EReal :=
  dualRule negInvRule x

theorem negInvOneSubRule_def : negInvOneSubRule = dualRule negInvRule := by rfl

@[simp, grind =]
theorem negInvOneSubRule_apply (x : unitInterval) :
    negInvOneSubRule x = if x = 1 then ⊥ else -((((1 - (x : ℝ))⁻¹ : ℝ) : EReal)) := by
  simp [negInvOneSubRule_def]

/-- `negInvOneSubRule` is antitone on `[0, 1]`. -/
theorem antitone_negInvOneSubRule : Antitone negInvOneSubRule :=
  antitone_dualRule_iff.mpr monotone_negInvRule

/-- `negInvOneSubRule` takes strictly negative values everywhere on `[0, 1]`. -/
theorem negInvOneSubRule_lt_zero (x : unitInterval) : negInvOneSubRule x < 0 := by
  rw [negInvOneSubRule_def, dualRule_apply]
  exact negInvRule_lt_zero (unitInterval.symm x)

/-- Counterexample: `negInvOneSubRule` is antitone, strictly negative, and finite on `[0, 1)`,
yet is not integrable over `(0, 1)` and hence admits no `T` making `(T, negInvOneSubRule)` a
proper scoring rule. -/
theorem not_exists_isProperScoringRule_negInvOneSubRule :
    ¬ ∃ T, IsProperScoringRule T negInvOneSubRule := by
  rintro ⟨T, hT⟩
  apply not_exists_isProperScoringRule_negInvRule
  refine ⟨dualRule T, ?_⟩
  rw [negInvOneSubRule_def, ← isProperScoringRule_dualRule_iff, dualRule_dualRule] at hT
  exact hT

end Papers.arxiv_2603_00750
