module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oswin So, Eric Yang Yu, Songyuan Zhang,
   Matthew Cleaveland, Mitchell Black, Chuchu Fan, "Solving Parameter-Robust Avoid Problems with
   Unknown Feasibility using Reinforcement Learning", arXiv:2602.15817 (v1),
   https://arxiv.org/abs/2602.15817. Original paper copyright (c) 2026 the author(s) and
   (c) 2025 Massachusetts Institute of Technology (see camera.tex),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Feasibility Classifier, Variational KL Optimality, and False-Negative Bounds

Formalization under standard Lean axioms of Section 4.1 (`camera.tex:241-301`), Appendices
A.3 and A.6 (`subtex/proofs.tex:53-84, 199-215`), and Figure `f/pmix.pdf` of
`arXiv:2602.15817v1`. The coupled rejection-sampling fixed-point theory (Appendix A.4) and
joint `Fin 2` witness live in `Papers.«arxiv-2602.15817».RejectionSampling`.

## Main declarations

- `trueFeasProb`, `pMixMarginal`, `pMixJoint`, `pMixCond`, `classifierJointDensity`,
  `mixJointMeasure`, `classifierJointMeasure`: mixture distribution `p_mix`, its conditional
  `p_mix(f = 1 | θ)`, and joint finite measures on `Bool × Θ`.
- `klDiv_mixJoint_classifierJoint_pMixCond`, `isMinOn_klDiv_mixJoint_classifierJoint`,
  `klDiv_mixJoint_classifierJoint_eq_zero_iff`: global KL minimization at `pMixCond` and
  `μ`-almost-everywhere uniqueness on `{θ | 0 < pMixMarginal pDf ρ α θ}`.
- `feasClassifier`, `pMixCond_eq_zero_of_notMem`,
  `feasClassifier_pMixCond_eq_false_of_infeasible`: threshold classifier and zero false positives.
- `mixAttenuation`, `zetaRatio`, `pMixCond_eq_one_sub_mul_attenuation`,
  `pMixCond_eq_one_of_rho_eq_zero`, `thm_ci_clsfy_probs`, `thm_ci_clsfy_probs_of_klDiv_eq_zero`:
  attenuation identity and false-negative threshold characterizations.
- `exists_camera_zeta_formula_mismatch`: source erratum counterexample for
  `eq:ci_clsfy:mixture_error_pos`.

## Source correspondence

In `camera.tex` and `subtex/proofs.tex` (`arXiv:2602.15817v1`):
- `eq:ci_clsfy:vi`, `eq:ci_clsfy:mixture_cond` (`camera.tex:268-291`, `f/pmix.pdf`):
  `trueFeasProb`, `pMixJoint`, `pMixMarginal`, `pMixCond`, `mixJointMeasure`,
  `classifierJointMeasure`, `klDiv_mixJoint_classifierJoint_pMixCond`,
  `klDiv_mixJoint_classifierJoint_eq_zero_iff`.
- `\label{app:proof:mixture_error_pos}` (`camera.tex:293-297`, `subtex/proofs.tex:199-215`):
  `mixAttenuation`, `pMixCond_eq_one_sub_mul_attenuation`.
- `\label{thm:ci_clsfy_probs}` (`subtex/proofs.tex:53-84`): `zetaRatio`, `feasClassifier`,
  `thm_ci_clsfy_probs`, `thm_ci_clsfy_probs_of_klDiv_eq_zero`.

## Formalization notes

In `arXiv:2602.15817v1`:
1. `camera.tex:295` (`eq:ci_clsfy:mixture_error_pos`) defines
   $\zeta \coloneqq \frac{1-\alpha}{\alpha} \frac{\rho(\theta)}{p_{\mathcal{D}_f}(\theta)}$ and
   writes $p_{\mathrm{mix}}(\mathfrak{f}=1 \mid \theta) =
   1 - (1 - p^\pi(\mathfrak{f}=1 \mid \theta))\zeta$, omitting the attenuation transform
   $(1 + \zeta^{-1})^{-1} =
   (1 + \frac{\alpha}{1-\alpha} \frac{p_{\mathcal{D}_f}(\theta)}{\rho(\theta)})^{-1}$
   used in Appendix A.6 (`subtex/proofs.tex:202`) (`exists_camera_zeta_formula_mismatch`).
-/

@[expose] public section

open MeasureTheory InformationTheory

open scoped ENNReal

namespace Papers.arxiv_2602_15817

/-! ### Section 1: Mixture Distribution and Variational KL Optimality -/

section MixtureAlgebra

variable {Θ : Type*}

/-- True binary feasibility probability `1{θ ∈ ΘStar}` on parameter space `Θ`. -/
noncomputable def trueFeasProb (ΘStar : Set Θ) (θ : Θ) : ℝ :=
  Set.indicator ΘStar (fun _ ↦ 1) θ

theorem trueFeasProb_def (ΘStar : Set Θ) (θ : Θ) :
    trueFeasProb ΘStar θ = Set.indicator ΘStar (fun _ ↦ 1) θ := rfl

/-- Decision-procedure form of `trueFeasProb ΘStar θ` as an `if-then-else` indicator. -/
theorem trueFeasProb_eq_ite (ΘStar : Set Θ) [DecidablePred (· ∈ ΘStar)] (θ : Θ) :
    trueFeasProb ΘStar θ = if θ ∈ ΘStar then 1 else 0 := by
  dsimp only [trueFeasProb]; split_ifs with hθ <;> simp [hθ]

@[simp, grind =] lemma trueFeasProb_of_mem {ΘStar : Set Θ} {θ : Θ} (hθ : θ ∈ ΘStar) :
    trueFeasProb ΘStar θ = 1 := Set.indicator_of_mem hθ _

@[simp, grind =] lemma trueFeasProb_of_notMem {ΘStar : Set Θ} {θ : Θ} (hθ : θ ∉ ΘStar) :
    trueFeasProb ΘStar θ = 0 := Set.indicator_of_notMem hθ _

/-- Nonnegativity of `trueFeasProb ΘStar θ`. -/
theorem trueFeasProb_nonneg (ΘStar : Set Θ) (θ : Θ) : 0 ≤ trueFeasProb ΘStar θ := by
  by_cases hθ : θ ∈ ΘStar <;> simp [hθ]

/-- Unit upper bound `trueFeasProb ΘStar θ ≤ 1`. -/
theorem trueFeasProb_le_one (ΘStar : Set Θ) (θ : Θ) : trueFeasProb ΘStar θ ≤ 1 := by
  by_cases hθ : θ ∈ ΘStar <;> simp [hθ]

/-- Range containment `trueFeasProb ΘStar θ ∈ [0, 1]`. -/
theorem trueFeasProb_mem_Icc (ΘStar : Set Θ) (θ : Θ) :
    trueFeasProb ΘStar θ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨trueFeasProb_nonneg ΘStar θ, trueFeasProb_le_one ΘStar θ⟩

/-- Marginal mixture density `p_mix(θ) = α * p_Df(θ) + (1 - α) * ρ(θ)`. -/
noncomputable def pMixMarginal (pDf ρ : Θ → ℝ) (α : ℝ) (θ : Θ) : ℝ :=
  α * pDf θ + (1 - α) * ρ θ

theorem pMixMarginal_def (pDf ρ : Θ → ℝ) (α : ℝ) :
    pMixMarginal pDf ρ α = fun θ ↦ α * pDf θ + (1 - α) * ρ θ := rfl

@[simp, grind =] lemma pMixMarginal_apply (pDf ρ : Θ → ℝ) (α : ℝ) (θ : Θ) :
    pMixMarginal pDf ρ α θ = α * pDf θ + (1 - α) * ρ θ := rfl

/-- Nonnegativity of `pMixMarginal pDf ρ α θ` when `α ∈ [0, 1]` and both densities are
nonnegative at `θ`. -/
theorem pMixMarginal_nonneg {pDf ρ : Θ → ℝ} {α : ℝ} {θ : Θ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hpDf : 0 ≤ pDf θ) (hρ : 0 ≤ ρ θ) :
    0 ≤ pMixMarginal pDf ρ α θ := by
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  exact add_nonneg (mul_nonneg hα.1 hpDf) (mul_nonneg h1α hρ)

/-- Positivity of `pMixMarginal pDf ρ α θ` when `α ∈ (0, 1)`, `pDf θ > 0`, and `ρ θ ≥ 0`. -/
theorem pMixMarginal_pos_of_pos_left {pDf ρ : Θ → ℝ} {α : ℝ} {θ : Θ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hpDf : 0 < pDf θ) (hρ : 0 ≤ ρ θ) :
    0 < pMixMarginal pDf ρ α θ := by
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2.le
  rw [pMixMarginal_apply]; linarith [mul_pos hα.1 hpDf, mul_nonneg h1α hρ]

/-- Positivity of `pMixMarginal pDf ρ α θ` when `α ∈ (0, 1)`, `pDf θ ≥ 0`, and `ρ θ > 0`. -/
theorem pMixMarginal_pos_of_pos_right {pDf ρ : Θ → ℝ} {α : ℝ} {θ : Θ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hpDf : 0 ≤ pDf θ) (hρ : 0 < ρ θ) :
    0 < pMixMarginal pDf ρ α θ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  rw [pMixMarginal_apply]; linarith [mul_nonneg hα.1.le hpDf, mul_pos h1α hρ]

/-- Joint mixture density `p_mix(f, θ)` on `(θ, b)` where `b = true` represents `f = 1` (safe) and
`b = false` represents `f = 0` (unsafe). -/
noncomputable def pMixJoint (ΘStar : Set Θ) (pDf ρ pPi : Θ → ℝ) (α : ℝ)
    (θ : Θ) (b : Bool) : ℝ :=
  α * (if b then trueFeasProb ΘStar θ else 1 - trueFeasProb ΘStar θ) * pDf θ +
    (1 - α) * (if b then pPi θ else 1 - pPi θ) * ρ θ

theorem pMixJoint_def (ΘStar : Set Θ) (pDf ρ pPi : Θ → ℝ) (α : ℝ) (θ : Θ) (b : Bool) :
    pMixJoint ΘStar pDf ρ pPi α θ b =
      α * (if b then trueFeasProb ΘStar θ else 1 - trueFeasProb ΘStar θ) * pDf θ +
        (1 - α) * (if b then pPi θ else 1 - pPi θ) * ρ θ := rfl

/-- Explicit `if-then-else` expansion of `pMixJoint ΘStar pDf ρ pPi α θ b`. -/
theorem pMixJoint_eq_ite (ΘStar : Set Θ) [DecidablePred (· ∈ ΘStar)]
    (pDf ρ pPi : Θ → ℝ) (α : ℝ) (θ : Θ) (b : Bool) :
    pMixJoint ΘStar pDf ρ pPi α θ b =
      α * (if θ ∈ ΘStar then if b then 1 else 0 else if b then 0 else 1) * pDf θ +
        (1 - α) * (if b then pPi θ else 1 - pPi θ) * ρ θ := by
  dsimp only [pMixJoint]; rw [trueFeasProb_eq_ite]
  cases b <;> by_cases hθ : θ ∈ ΘStar <;> simp [hθ]

@[simp, grind =] lemma pMixJoint_true (ΘStar : Set Θ) (pDf ρ pPi : Θ → ℝ) (α : ℝ) (θ : Θ) :
    pMixJoint ΘStar pDf ρ pPi α θ true =
      α * trueFeasProb ΘStar θ * pDf θ + (1 - α) * pPi θ * ρ θ := rfl

@[simp, grind =] lemma pMixJoint_false (ΘStar : Set Θ) (pDf ρ pPi : Θ → ℝ) (α : ℝ) (θ : Θ) :
    pMixJoint ΘStar pDf ρ pPi α θ false =
      α * (1 - trueFeasProb ΘStar θ) * pDf θ + (1 - α) * (1 - pPi θ) * ρ θ := rfl

/-- Marginalization identity summing `pMixJoint` over `Bool` to `pMixMarginal`. -/
theorem pMixJoint_add_bool (ΘStar : Set Θ) (pDf ρ pPi : Θ → ℝ) (α : ℝ) (θ : Θ) :
    pMixJoint ΘStar pDf ρ pPi α θ true + pMixJoint ΘStar pDf ρ pPi α θ false =
      pMixMarginal pDf ρ α θ := by
  simp only [pMixJoint_true, pMixJoint_false, pMixMarginal_apply]; ring

/-- Nonnegativity of `pMixJoint` under `α ∈ [0, 1]`, nonnegative densities, and
`pPi θ ∈ [0, 1]`. -/
theorem pMixJoint_nonneg {ΘStar : Set Θ} {pDf ρ pPi : Θ → ℝ} {α : ℝ} {θ : Θ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hpDf : 0 ≤ pDf θ) (hρ : 0 ≤ ρ θ)
    (hpPi : pPi θ ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    0 ≤ pMixJoint ΘStar pDf ρ pPi α θ b := by
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have ht := trueFeasProb_mem_Icc ΘStar θ
  cases b
  · exact add_nonneg (mul_nonneg (mul_nonneg hα.1 (sub_nonneg.mpr ht.2)) hpDf)
      (mul_nonneg (mul_nonneg h1α (sub_nonneg.mpr hpPi.2)) hρ)
  · exact add_nonneg (mul_nonneg (mul_nonneg hα.1 ht.1) hpDf)
      (mul_nonneg (mul_nonneg h1α hpPi.1) hρ)

/-- Pointwise domination `pMixJoint ≤ pMixMarginal` under `α ∈ [0, 1]`, nonnegative densities,
and `pPi θ ∈ [0, 1]`. -/
theorem pMixJoint_le_pMixMarginal {ΘStar : Set Θ} {pDf ρ pPi : Θ → ℝ} {α : ℝ} {θ : Θ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hpDf : 0 ≤ pDf θ) (hρ : 0 ≤ ρ θ)
    (hpPi : pPi θ ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    pMixJoint ΘStar pDf ρ pPi α θ b ≤ pMixMarginal pDf ρ α θ := by
  have hsum := pMixJoint_add_bool ΘStar pDf ρ pPi α θ
  cases b
  · linarith [pMixJoint_nonneg (ΘStar := ΘStar) hα hpDf hρ hpPi true]
  · linarith [pMixJoint_nonneg (ΘStar := ΘStar) hα hpDf hρ hpPi false]

/-- Vanishing of `pMixJoint` whenever the marginal `pMixMarginal` vanishes at `θ`. -/
theorem pMixJoint_eq_zero_of_pMixMarginal_eq_zero {ΘStar : Set Θ} {pDf ρ pPi : Θ → ℝ} {α : ℝ}
    {θ : Θ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hpDf : 0 ≤ pDf θ) (hρ : 0 ≤ ρ θ)
    (hpPi : pPi θ ∈ Set.Icc (0 : ℝ) 1) (hm : pMixMarginal pDf ρ α θ = 0) (b : Bool) :
    pMixJoint ΘStar pDf ρ pPi α θ b = 0 :=
  le_antisymm (hm ▸ pMixJoint_le_pMixMarginal hα hpDf hρ hpPi b)
    (pMixJoint_nonneg hα hpDf hρ hpPi b)

/-- Conditional mixture feasibility probability `p_mix(f = 1 | θ)`. -/
noncomputable def pMixCond (ΘStar : Set Θ) (pDf ρ pPi : Θ → ℝ) (α : ℝ) (θ : Θ) : ℝ :=
  pMixJoint ΘStar pDf ρ pPi α θ true / pMixMarginal pDf ρ α θ

theorem pMixCond_def (ΘStar : Set Θ) (pDf ρ pPi : Θ → ℝ) (α : ℝ) :
    pMixCond ΘStar pDf ρ pPi α =
      fun θ ↦ pMixJoint ΘStar pDf ρ pPi α θ true / pMixMarginal pDf ρ α θ := rfl

@[simp, grind =] lemma pMixCond_apply (ΘStar : Set Θ) (pDf ρ pPi : Θ → ℝ) (α : ℝ) (θ : Θ) :
    pMixCond ΘStar pDf ρ pPi α θ =
      pMixJoint ΘStar pDf ρ pPi α θ true / pMixMarginal pDf ρ α θ := rfl

/-- Nonnegativity of `pMixCond` under `α ∈ [0, 1]`, nonnegative densities, and `pPi θ ∈ [0, 1]`.
-/
theorem pMixCond_nonneg {ΘStar : Set Θ} {pDf ρ pPi : Θ → ℝ} {α : ℝ} {θ : Θ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hpDf : 0 ≤ pDf θ) (hρ : 0 ≤ ρ θ)
    (hpPi : pPi θ ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ pMixCond ΘStar pDf ρ pPi α θ :=
  div_nonneg (pMixJoint_nonneg hα hpDf hρ hpPi true) (pMixMarginal_nonneg hα hpDf hρ)

/-- Unit upper bound `pMixCond ≤ 1` under `α ∈ [0, 1]`, nonnegative densities, and
`pPi θ ∈ [0, 1]`. -/
theorem pMixCond_le_one {ΘStar : Set Θ} {pDf ρ pPi : Θ → ℝ} {α : ℝ} {θ : Θ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hpDf : 0 ≤ pDf θ) (hρ : 0 ≤ ρ θ)
    (hpPi : pPi θ ∈ Set.Icc (0 : ℝ) 1) : pMixCond ΘStar pDf ρ pPi α θ ≤ 1 :=
  div_le_one_of_le₀ (pMixJoint_le_pMixMarginal hα hpDf hρ hpPi true)
    (pMixMarginal_nonneg hα hpDf hρ)

/-- Range containment `pMixCond ΘStar pDf ρ pPi α θ ∈ [0, 1]`. -/
theorem pMixCond_mem_Icc {ΘStar : Set Θ} {pDf ρ pPi : Θ → ℝ} {α : ℝ} {θ : Θ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hpDf : 0 ≤ pDf θ) (hρ : 0 ≤ ρ θ)
    (hpPi : pPi θ ∈ Set.Icc (0 : ℝ) 1) : pMixCond ΘStar pDf ρ pPi α θ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨pMixCond_nonneg hα hpDf hρ hpPi, pMixCond_le_one hα hpDf hρ hpPi⟩

/-- Complement conditional identity `1 - pMixCond = pMixJoint false / pMixMarginal` where
`pMixMarginal ≠ 0`. -/
theorem one_sub_pMixCond {ΘStar : Set Θ} {pDf ρ pPi : Θ → ℝ} {α : ℝ} {θ : Θ}
    (hm : pMixMarginal pDf ρ α θ ≠ 0) :
    1 - pMixCond ΘStar pDf ρ pPi α θ =
      pMixJoint ΘStar pDf ρ pPi α θ false / pMixMarginal pDf ρ α θ := by
  rw [pMixCond_apply, one_sub_div hm, ← pMixJoint_add_bool ΘStar pDf ρ pPi α θ]; ring

/-- Joint density `(b, θ) ↦ (if b then q θ else 1 - q θ) * pMixMarginal pDf ρ α θ` induced by a
conditional classifier `q : Θ → ℝ`. -/
noncomputable def classifierJointDensity (pDf ρ q : Θ → ℝ) (α : ℝ) (z : Bool × Θ) : ℝ :=
  (if z.1 then q z.2 else 1 - q z.2) * pMixMarginal pDf ρ α z.2

theorem classifierJointDensity_def (pDf ρ q : Θ → ℝ) (α : ℝ) :
    classifierJointDensity pDf ρ q α =
      fun z : Bool × Θ ↦ (if z.1 then q z.2 else 1 - q z.2) * pMixMarginal pDf ρ α z.2 := rfl

@[simp, grind =] lemma classifierJointDensity_true (pDf ρ q : Θ → ℝ) (α : ℝ) (θ : Θ) :
    classifierJointDensity pDf ρ q α (true, θ) = q θ * pMixMarginal pDf ρ α θ := rfl

@[simp, grind =] lemma classifierJointDensity_false (pDf ρ q : Θ → ℝ) (α : ℝ) (θ : Θ) :
    classifierJointDensity pDf ρ q α (false, θ) = (1 - q θ) * pMixMarginal pDf ρ α θ := rfl

/-- Nonnegativity of `classifierJointDensity` when `α ∈ [0, 1]`, both densities are nonnegative,
and `q θ ∈ [0, 1]`. -/
theorem classifierJointDensity_nonneg {pDf ρ q : Θ → ℝ} {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) {θ : Θ} (hpDf : 0 ≤ pDf θ) (hρ : 0 ≤ ρ θ)
    (hq : q θ ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    0 ≤ classifierJointDensity pDf ρ q α (b, θ) := by
  have hm := pMixMarginal_nonneg hα hpDf hρ
  cases b
  · exact mul_nonneg (sub_nonneg.mpr hq.2) hm
  · exact mul_nonneg hq.1 hm

/-- Agreement between `classifierJointDensity` at `pMixCond` and `pMixJoint`. -/
theorem classifierJointDensity_pMixCond_eq_pMixJoint {ΘStar : Set Θ} {pDf ρ pPi : Θ → ℝ}
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {θ : Θ} (hpDf : 0 ≤ pDf θ) (hρ : 0 ≤ ρ θ)
    (hpPi : pPi θ ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    classifierJointDensity pDf ρ (pMixCond ΘStar pDf ρ pPi α) α (b, θ) =
      pMixJoint ΘStar pDf ρ pPi α θ b := by
  by_cases hm : pMixMarginal pDf ρ α θ = 0
  · rw [classifierJointDensity, hm, mul_zero]
    exact (pMixJoint_eq_zero_of_pMixMarginal_eq_zero hα hpDf hρ hpPi hm b).symm
  · cases b
    · rw [classifierJointDensity_false, one_sub_pMixCond hm, div_mul_cancel₀ _ hm]
    · rw [classifierJointDensity_true, pMixCond_apply, div_mul_cancel₀ _ hm]

end MixtureAlgebra

section MixtureMeasuresAndKL

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Measurability of `trueFeasProb ΘStar` for a measurable set `ΘStar`. -/
theorem measurable_trueFeasProb {ΘStar : Set Θ} (hΘ : MeasurableSet ΘStar) :
    Measurable (trueFeasProb ΘStar) :=
  measurable_const.indicator hΘ

/-- Integrability of `pMixMarginal pDf ρ α` when `pDf` and `ρ` are `μ`-integrable. -/
theorem integrable_pMixMarginal {μ : Measure Θ} {pDf ρ : Θ → ℝ} (α : ℝ)
    (hpDf : Integrable pDf μ) (hρ : Integrable ρ μ) :
    Integrable (pMixMarginal pDf ρ α) μ :=
  (hpDf.const_mul α).add (hρ.const_mul (1 - α))

/-- Almost-everywhere measurability of `pMixCond` for measurable `ΘStar` and `μ`-a.e. measurable
`pDf`, `ρ`, and `pPi`. -/
theorem aemeasurable_pMixCond {μ : Measure Θ} {ΘStar : Set Θ} {pDf ρ pPi : Θ → ℝ} {α : ℝ}
    (hΘ : MeasurableSet ΘStar) (hpDf : AEMeasurable pDf μ) (hρ : AEMeasurable ρ μ)
    (hpPi : AEMeasurable pPi μ) : AEMeasurable (pMixCond ΘStar pDf ρ pPi α) μ := by
  have ht : AEMeasurable (trueFeasProb ΘStar) μ := (measurable_trueFeasProb hΘ).aemeasurable
  have hnum : AEMeasurable (fun θ ↦ pMixJoint ΘStar pDf ρ pPi α θ true) μ :=
    ((aemeasurable_const.mul ht).mul hpDf).add ((aemeasurable_const.mul hpPi).mul hρ)
  have hden : AEMeasurable (pMixMarginal pDf ρ α) μ :=
    (aemeasurable_const.mul hpDf).add (aemeasurable_const.mul hρ)
  exact hnum.div hden

/-- Canonical finite joint mixture measure `p_mix(f, θ)` on `Bool × Θ`. -/
noncomputable def mixJointMeasure (μ : Measure Θ) (ΘStar : Set Θ) (pDf ρ pPi : Θ → ℝ)
    (α : ℝ) : Measure (Bool × Θ) :=
  ((Measure.count : Measure Bool).prod μ).withDensity
    fun z ↦ ENNReal.ofReal (pMixJoint ΘStar pDf ρ pPi α z.2 z.1)

/-- Canonical joint measure on `Bool × Θ` induced by classifier `q` and marginal `p_mix(θ)`. -/
noncomputable def classifierJointMeasure (μ : Measure Θ) (pDf ρ q : Θ → ℝ)
    (α : ℝ) : Measure (Bool × Θ) :=
  ((Measure.count : Measure Bool).prod μ).withDensity
    fun z ↦ ENNReal.ofReal (classifierJointDensity pDf ρ q α z)

theorem mixJointMeasure_def (μ : Measure Θ) (ΘStar : Set Θ) (pDf ρ pPi : Θ → ℝ) (α : ℝ) :
    mixJointMeasure μ ΘStar pDf ρ pPi α = ((Measure.count : Measure Bool).prod μ).withDensity
      fun z ↦ ENNReal.ofReal (pMixJoint ΘStar pDf ρ pPi α z.2 z.1) := rfl

theorem classifierJointMeasure_def (μ : Measure Θ) (pDf ρ q : Θ → ℝ) (α : ℝ) :
    classifierJointMeasure μ pDf ρ q α = ((Measure.count : Measure Bool).prod μ).withDensity
      fun z ↦ ENNReal.ofReal (classifierJointDensity pDf ρ q α z) := rfl

private lemma boolProd_aemeasurable {μ : Measure Θ} [SFinite μ] {f : Bool × Θ → ℝ≥0∞}
    (hT : AEMeasurable (fun θ ↦ f (true, θ)) μ)
    (hF : AEMeasurable (fun θ ↦ f (false, θ)) μ) :
    AEMeasurable f ((Measure.count : Measure Bool).prod μ) := by
  let gT := hT.mk (fun θ ↦ f (true, θ))
  let gF := hF.mk (fun θ ↦ f (false, θ))
  let g : Bool × Θ → ℝ≥0∞ := fun z ↦ if z.1 = true then gT z.2 else gF z.2
  have hg_m : Measurable g :=
    Measurable.ite (measurable_fst (measurableSet_singleton true))
      (hT.measurable_mk.comp measurable_snd) (hF.measurable_mk.comp measurable_snd)
  refine ⟨g, hg_m, ?_⟩
  obtain ⟨sT, hsubT, hsT_m, hsT_null⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hT.ae_eq_mk)
  obtain ⟨sF, hsubF, hsF_m, hsF_null⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hF.ae_eq_mk)
  let N : Set (Bool × Θ) := ({true} ×ˢ sT) ∪ ({false} ×ˢ sF)
  have hN_sub : {z : Bool × Θ | f z ≠ g z} ⊆ N := by
    rintro ⟨b, θ⟩ hne
    cases b
    · right; refine ⟨rfl, hsubF ?_⟩
      simpa [g, gF] using hne
    · left; refine ⟨rfl, hsubT ?_⟩
      simpa [g, gT] using hne
  have hN_null : ((Measure.count : Measure Bool).prod μ) N = 0 := by
    refine le_antisymm ((measure_union_le _ _).trans ?_) bot_le
    rw [Measure.prod_prod, Measure.prod_prod, hsT_null, hsF_null, mul_zero, mul_zero, add_zero]
  exact ae_iff.mpr (measure_mono_null hN_sub hN_null)

private lemma ae_bool_count_iff {P : Bool → Prop} :
    (∀ᵐ b ∂(Measure.count : Measure Bool), P b) ↔ ∀ b : Bool, P b := by
  refine ⟨fun h b ↦ ?_, Filter.Eventually.of_forall⟩
  by_contra hnb
  have hle : (Measure.count : Measure Bool) {b} ≤ (Measure.count : Measure Bool) {x | ¬ P x} :=
    measure_mono (Set.singleton_subset_iff.mpr hnb)
  rw [ae_iff.mp h, Measure.count_singleton] at hle
  exact one_ne_zero (le_antisymm hle bot_le)

private lemma boolProd_ae_eq_iff {μ : Measure Θ} [SFinite μ] {f g : Bool × Θ → ℝ≥0∞}
    (hf : AEMeasurable f ((Measure.count : Measure Bool).prod μ))
    (hg : AEMeasurable g ((Measure.count : Measure Bool).prod μ)) :
    f =ᵐ[(Measure.count : Measure Bool).prod μ] g ↔
      ∀ b : Bool, (fun θ ↦ f (b, θ)) =ᵐ[μ] (fun θ ↦ g (b, θ)) := by
  constructor
  · intro h b
    exact (ae_bool_count_iff.mp (Measure.ae_ae_of_ae_prod h)) b
  · intro h
    let f' := hf.mk f
    let g' := hg.mk g
    have hf'_ae : ∀ b : Bool, (fun θ ↦ f' (b, θ)) =ᵐ[μ] (fun θ ↦ g' (b, θ)) := fun b ↦ by
      have hf1 : (fun θ ↦ f (b, θ)) =ᵐ[μ] (fun θ ↦ f' (b, θ)) :=
        (ae_bool_count_iff.mp (Measure.ae_ae_of_ae_prod hf.ae_eq_mk)) b
      have hg1 : (fun θ ↦ g (b, θ)) =ᵐ[μ] (fun θ ↦ g' (b, θ)) :=
        (ae_bool_count_iff.mp (Measure.ae_ae_of_ae_prod hg.ae_eq_mk)) b
      exact (hf1.symm.trans (h b)).trans hg1
    have hmeas : MeasurableSet {z : Bool × Θ | f' z = g' z} :=
      measurableSet_eq_fun hf.measurable_mk hg.measurable_mk
    have hfg' : f' =ᵐ[(Measure.count : Measure Bool).prod μ] g' :=
      (Measure.ae_prod_iff_ae_ae hmeas).mpr (ae_bool_count_iff.mpr hf'_ae)
    exact (hf.ae_eq_mk.trans hfg').trans hg.ae_eq_mk.symm

private lemma boolProd_lintegral_ne_top {μ : Measure Θ} [SFinite μ]
    {f : Bool × Θ → ℝ} {g : Θ → ℝ}
    (hf : AEMeasurable (fun z ↦ ENNReal.ofReal (f z)) ((Measure.count : Measure Bool).prod μ))
    (hg : Integrable g μ) (hle : ∀ z : Bool × Θ, f z ≤ g z.2) :
    ∫⁻ z, ENNReal.ofReal (f z) ∂((Measure.count : Measure Bool).prod μ) ≠ ∞ := by
  rw [lintegral_prod _ hf, lintegral_count, tsum_fintype, Fintype.sum_bool]
  have hslice : ∀ b : Bool, ∫⁻ θ, ENNReal.ofReal (f (b, θ)) ∂μ < ∞ := fun b ↦ by
    refine lt_of_le_of_lt (lintegral_mono fun θ ↦ ?_) hg.hasFiniteIntegral
    calc ENNReal.ofReal (f (b, θ)) ≤ ENNReal.ofReal |g θ| :=
          ENNReal.ofReal_le_ofReal ((hle (b, θ)).trans (le_abs_self (g θ)))
      _ = ‖g θ‖ₑ := (Real.eNorm_eq_ofReal_abs (g θ)).symm
  exact (ENNReal.add_lt_top.mpr ⟨hslice true, hslice false⟩).ne

private lemma aemeasurable_pMixJoint_ennreal {μ : Measure Θ} [SFinite μ]
    {ΘStar : Set Θ} {pDf ρ pPi : Θ → ℝ} {α : ℝ}
    (hΘ : MeasurableSet ΘStar) (hpDf : AEMeasurable pDf μ) (hρ : AEMeasurable ρ μ)
    (hpPi : AEMeasurable pPi μ) :
    AEMeasurable (fun z : Bool × Θ ↦ ENNReal.ofReal (pMixJoint ΘStar pDf ρ pPi α z.2 z.1))
      ((Measure.count : Measure Bool).prod μ) := by
  have ht : AEMeasurable (trueFeasProb ΘStar) μ := (measurable_trueFeasProb hΘ).aemeasurable
  refine boolProd_aemeasurable ?_ ?_
  · exact (((aemeasurable_const.mul ht).mul hpDf).add
      ((aemeasurable_const.mul hpPi).mul hρ)).ennreal_ofReal
  · exact (((aemeasurable_const.mul (aemeasurable_const.sub ht)).mul hpDf).add
      ((aemeasurable_const.mul (aemeasurable_const.sub hpPi)).mul hρ)).ennreal_ofReal

private lemma aemeasurable_classifierJointDensity_ennreal {μ : Measure Θ} [SFinite μ]
    {pDf ρ q : Θ → ℝ} {α : ℝ}
    (hpDf : AEMeasurable pDf μ) (hρ : AEMeasurable ρ μ) (hq : AEMeasurable q μ) :
    AEMeasurable (fun z : Bool × Θ ↦ ENNReal.ofReal (classifierJointDensity pDf ρ q α z))
      ((Measure.count : Measure Bool).prod μ) := by
  have hm : AEMeasurable (pMixMarginal pDf ρ α) μ :=
    (aemeasurable_const.mul hpDf).add (aemeasurable_const.mul hρ)
  refine boolProd_aemeasurable ?_ ?_
  · exact (hq.mul hm).ennreal_ofReal
  · exact ((aemeasurable_const.sub hq).mul hm).ennreal_ofReal

/-- Finiteness of `mixJointMeasure` when `pDf` and `ρ` are `μ`-integrable, nonnegative, and
`pPi` maps into `[0, 1]` a.e.-measurably. -/
theorem isFiniteMeasure_mixJointMeasure {μ : Measure Θ} [SFinite μ]
    {ΘStar : Set Θ} {pDf ρ pPi : Θ → ℝ} {α : ℝ}
    (hΘ : MeasurableSet ΘStar) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hpDf_nn : ∀ θ, 0 ≤ pDf θ) (hρ_nn : ∀ θ, 0 ≤ ρ θ) (hpPi_range : ∀ θ, pPi θ ∈ Set.Icc 0 1)
    (hpDf_int : Integrable pDf μ) (hρ_int : Integrable ρ μ) (hpPi_m : AEMeasurable pPi μ) :
    IsFiniteMeasure (mixJointMeasure μ ΘStar pDf ρ pPi α) := by
  refine isFiniteMeasure_withDensity (boolProd_lintegral_ne_top
    (aemeasurable_pMixJoint_ennreal hΘ hpDf_int.aemeasurable hρ_int.aemeasurable hpPi_m)
    (integrable_pMixMarginal α hpDf_int hρ_int) fun z ↦ ?_)
  exact pMixJoint_le_pMixMarginal hα (hpDf_nn z.2) (hρ_nn z.2) (hpPi_range z.2) z.1

/-- Finiteness of `classifierJointMeasure` when `pDf` and `ρ` are `μ`-integrable, nonnegative,
and `q` maps into `[0, 1]` a.e.-measurably. -/
theorem isFiniteMeasure_classifierJointMeasure {μ : Measure Θ} [SFinite μ]
    {pDf ρ q : Θ → ℝ} {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hpDf_nn : ∀ θ, 0 ≤ pDf θ) (hρ_nn : ∀ θ, 0 ≤ ρ θ)
    (hpDf_int : Integrable pDf μ) (hρ_int : Integrable ρ μ)
    (hq_m : AEMeasurable q μ) (hq_range : ∀ θ, q θ ∈ Set.Icc 0 1) :
    IsFiniteMeasure (classifierJointMeasure μ pDf ρ q α) := by
  refine isFiniteMeasure_withDensity (boolProd_lintegral_ne_top
    (aemeasurable_classifierJointDensity_ennreal hpDf_int.aemeasurable hρ_int.aemeasurable hq_m)
    (integrable_pMixMarginal α hpDf_int hρ_int) fun z ↦ ?_)
  rcases z with ⟨b, θ⟩
  have hm := pMixMarginal_nonneg hα (hpDf_nn θ) (hρ_nn θ)
  cases b
  · rw [classifierJointDensity_false]
    exact mul_le_of_le_one_left hm (sub_le_self 1 (hq_range θ).1)
  · rw [classifierJointDensity_true]
    exact mul_le_of_le_one_left hm (hq_range θ).2

/-- Equality of `mixJointMeasure` and `classifierJointMeasure` whenever `q` agrees `μ`-a.e. with
`pMixCond` on `{θ | 0 < pMixMarginal pDf ρ α θ}`. -/
theorem mixJointMeasure_eq_classifierJointMeasure_of_ae {μ : Measure Θ} [SFinite μ]
    {ΘStar : Set Θ} {pDf ρ pPi q : Θ → ℝ} {α : ℝ}
    (hΘ : MeasurableSet ΘStar) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hpDf_nn : ∀ θ, 0 ≤ pDf θ) (hρ_nn : ∀ θ, 0 ≤ ρ θ) (hpPi_range : ∀ θ, pPi θ ∈ Set.Icc 0 1)
    (hpDf_m : AEMeasurable pDf μ) (hρ_m : AEMeasurable ρ μ) (hpPi_m : AEMeasurable pPi μ)
    (hq_m : AEMeasurable q μ)
    (h_ae : ∀ᵐ θ ∂μ, 0 < pMixMarginal pDf ρ α θ → q θ = pMixCond ΘStar pDf ρ pPi α θ) :
    mixJointMeasure μ ΘStar pDf ρ pPi α = classifierJointMeasure μ pDf ρ q α := by
  refine withDensity_congr_ae ?_
  rw [boolProd_ae_eq_iff (aemeasurable_pMixJoint_ennreal hΘ hpDf_m hρ_m hpPi_m)
    (aemeasurable_classifierJointDensity_ennreal hpDf_m hρ_m hq_m)]
  intro b
  filter_upwards [h_ae] with θ hθ
  by_cases hm : pMixMarginal pDf ρ α θ = 0
  · rw [pMixJoint_eq_zero_of_pMixMarginal_eq_zero hα (hpDf_nn θ) (hρ_nn θ) (hpPi_range θ) hm b]
    simp only [classifierJointDensity, hm, mul_zero]
  · have hpos : 0 < pMixMarginal pDf ρ α θ :=
      lt_of_le_of_ne (pMixMarginal_nonneg hα (hpDf_nn θ) (hρ_nn θ)) (Ne.symm hm)
    have heq := classifierJointDensity_pMixCond_eq_pMixJoint (ΘStar := ΘStar)
      hα (hpDf_nn θ) (hρ_nn θ) (hpPi_range θ) b
    dsimp only [classifierJointDensity] at heq ⊢
    rw [hθ hpos, heq]

/-- Exact equality `mixJointMeasure = classifierJointMeasure ... (pMixCond ...)`. -/
theorem mixJointMeasure_eq_classifierJointMeasure_pMixCond (μ : Measure Θ)
    (ΘStar : Set Θ) (pDf ρ pPi : Θ → ℝ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hpDf_nn : ∀ θ, 0 ≤ pDf θ) (hρ_nn : ∀ θ, 0 ≤ ρ θ) (hpPi_range : ∀ θ, pPi θ ∈ Set.Icc 0 1) :
    mixJointMeasure μ ΘStar pDf ρ pPi α =
      classifierJointMeasure μ pDf ρ (pMixCond ΘStar pDf ρ pPi α) α := by
  refine withDensity_congr_ae (ae_of_all _ fun ⟨b, θ⟩ ↦ ?_)
  dsimp only
  rw [classifierJointDensity_pMixCond_eq_pMixJoint hα (hpDf_nn θ) (hρ_nn θ) (hpPi_range θ) b]

/-- Variational KL optimality: the conditional `pMixCond` achieves zero KL divergence to
`mixJointMeasure`. -/
theorem klDiv_mixJoint_classifierJoint_pMixCond {μ : Measure Θ} [SFinite μ]
    {ΘStar : Set Θ} {pDf ρ pPi : Θ → ℝ} {α : ℝ}
    (hΘ : MeasurableSet ΘStar) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hpDf_nn : ∀ θ, 0 ≤ pDf θ) (hρ_nn : ∀ θ, 0 ≤ ρ θ) (hpPi_range : ∀ θ, pPi θ ∈ Set.Icc 0 1)
    (hpDf_int : Integrable pDf μ) (hρ_int : Integrable ρ μ) (hpPi_m : AEMeasurable pPi μ) :
    klDiv (mixJointMeasure μ ΘStar pDf ρ pPi α)
      (classifierJointMeasure μ pDf ρ (pMixCond ΘStar pDf ρ pPi α) α) = 0 := by
  have hfin : IsFiniteMeasure (mixJointMeasure μ ΘStar pDf ρ pPi α) :=
    isFiniteMeasure_mixJointMeasure hΘ hα hpDf_nn hρ_nn hpPi_range hpDf_int hρ_int hpPi_m
  rw [← mixJointMeasure_eq_classifierJointMeasure_pMixCond μ ΘStar pDf ρ pPi hα hpDf_nn hρ_nn
    hpPi_range]
  exact klDiv_self _

/-- Global minimization of the variational KL objective over candidate classifiers `q : Θ → ℝ`. -/
theorem isMinOn_klDiv_mixJoint_classifierJoint {μ : Measure Θ} [SFinite μ]
    {ΘStar : Set Θ} {pDf ρ pPi : Θ → ℝ} {α : ℝ}
    (hΘ : MeasurableSet ΘStar) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hpDf_nn : ∀ θ, 0 ≤ pDf θ) (hρ_nn : ∀ θ, 0 ≤ ρ θ) (hpPi_range : ∀ θ, pPi θ ∈ Set.Icc 0 1)
    (hpDf_int : Integrable pDf μ) (hρ_int : Integrable ρ μ) (hpPi_m : AEMeasurable pPi μ) :
    IsMinOn (fun q ↦ klDiv (mixJointMeasure μ ΘStar pDf ρ pPi α)
      (classifierJointMeasure μ pDf ρ q α)) Set.univ (pMixCond ΘStar pDf ρ pPi α) := by
  intro q _
  change klDiv (mixJointMeasure μ ΘStar pDf ρ pPi α)
    (classifierJointMeasure μ pDf ρ (pMixCond ΘStar pDf ρ pPi α) α) ≤
    klDiv (mixJointMeasure μ ΘStar pDf ρ pPi α) (classifierJointMeasure μ pDf ρ q α)
  rw [klDiv_mixJoint_classifierJoint_pMixCond hΘ hα hpDf_nn hρ_nn hpPi_range hpDf_int hρ_int hpPi_m]
  exact bot_le

/-- Uniqueness of the KL-optimal conditional classifier on `{θ | 0 < pMixMarginal pDf ρ α θ}`
under finite `classifierJointMeasure`. -/
theorem klDiv_mixJoint_classifierJoint_eq_zero_iff_of_isFinite {μ : Measure Θ} [SFinite μ]
    {ΘStar : Set Θ} {pDf ρ pPi q : Θ → ℝ} {α : ℝ}
    (hΘ : MeasurableSet ΘStar) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hpDf_nn : ∀ θ, 0 ≤ pDf θ) (hρ_nn : ∀ θ, 0 ≤ ρ θ) (hpPi_range : ∀ θ, pPi θ ∈ Set.Icc 0 1)
    (hpDf_int : Integrable pDf μ) (hρ_int : Integrable ρ μ) (hpPi_m : AEMeasurable pPi μ)
    (hq_m : AEMeasurable q μ) [IsFiniteMeasure (classifierJointMeasure μ pDf ρ q α)] :
    klDiv (mixJointMeasure μ ΘStar pDf ρ pPi α) (classifierJointMeasure μ pDf ρ q α) = 0 ↔
      ∀ᵐ θ ∂μ, 0 < pMixMarginal pDf ρ α θ → q θ = pMixCond ΘStar pDf ρ pPi α θ := by
  have hfin_mix : IsFiniteMeasure (mixJointMeasure μ ΘStar pDf ρ pPi α) :=
    isFiniteMeasure_mixJointMeasure hΘ hα hpDf_nn hρ_nn hpPi_range hpDf_int hρ_int hpPi_m
  constructor
  · intro hkl
    have hmeas : mixJointMeasure μ ΘStar pDf ρ pPi α = classifierJointMeasure μ pDf ρ q α :=
      klDiv_eq_zero_iff.mp hkl
    have h_ae_prod := (withDensity_eq_iff
      (aemeasurable_pMixJoint_ennreal hΘ hpDf_int.aemeasurable hρ_int.aemeasurable hpPi_m)
      (aemeasurable_classifierJointDensity_ennreal hpDf_int.aemeasurable hρ_int.aemeasurable hq_m)
      (boolProd_lintegral_ne_top
        (aemeasurable_pMixJoint_ennreal hΘ hpDf_int.aemeasurable hρ_int.aemeasurable hpPi_m)
        (integrable_pMixMarginal α hpDf_int hρ_int) fun z ↦
          pMixJoint_le_pMixMarginal hα (hpDf_nn z.2) (hρ_nn z.2) (hpPi_range z.2) z.1)).mp hmeas
    have h_bool := (boolProd_ae_eq_iff
      (aemeasurable_pMixJoint_ennreal hΘ hpDf_int.aemeasurable hρ_int.aemeasurable hpPi_m)
      (aemeasurable_classifierJointDensity_ennreal hpDf_int.aemeasurable hρ_int.aemeasurable
        hq_m)).mp h_ae_prod
    filter_upwards [h_bool true, h_bool false] with θ hT hF hm
    rw [classifierJointDensity_true] at hT
    rw [classifierJointDensity_false] at hF
    have hjT_nn : 0 ≤ pMixJoint ΘStar pDf ρ pPi α θ true :=
      pMixJoint_nonneg hα (hpDf_nn θ) (hρ_nn θ) (hpPi_range θ) true
    have hjF_nn : 0 ≤ pMixJoint ΘStar pDf ρ pPi α θ false :=
      pMixJoint_nonneg hα (hpDf_nn θ) (hρ_nn θ) (hpPi_range θ) false
    have hsum : pMixJoint ΘStar pDf ρ pPi α θ true + pMixJoint ΘStar pDf ρ pPi α θ false =
        pMixMarginal pDf ρ α θ := pMixJoint_add_bool ΘStar pDf ρ pPi α θ
    rcases lt_or_eq_of_le hjT_nn with hjT_pos | hjT_zero
    · have hpos_lhs : (0 : ℝ≥0∞) < ENNReal.ofReal (q θ * pMixMarginal pDf ρ α θ) := by
        rw [← hT]; exact ENNReal.ofReal_pos.mpr hjT_pos
      have hqm_pos : 0 < q θ * pMixMarginal pDf ρ α θ := ENNReal.ofReal_pos.mp hpos_lhs
      have heq : pMixJoint ΘStar pDf ρ pPi α θ true = q θ * pMixMarginal pDf ρ α θ :=
        (ENNReal.ofReal_eq_ofReal_iff hjT_nn hqm_pos.le).mp hT
      rw [pMixCond_apply, heq, mul_div_cancel_right₀ _ hm.ne']
    · have hjF_pos : 0 < pMixJoint ΘStar pDf ρ pPi α θ false := by linarith
      have hpos_lhs : (0 : ℝ≥0∞) < ENNReal.ofReal ((1 - q θ) * pMixMarginal pDf ρ α θ) := by
        rw [← hF]; exact ENNReal.ofReal_pos.mpr hjF_pos
      have h1qm_pos : 0 < (1 - q θ) * pMixMarginal pDf ρ α θ := ENNReal.ofReal_pos.mp hpos_lhs
      have heq : pMixJoint ΘStar pDf ρ pPi α θ false = (1 - q θ) * pMixMarginal pDf ρ α θ :=
        (ENNReal.ofReal_eq_ofReal_iff hjF_nn h1qm_pos.le).mp hF
      have h1q : (1 - q θ) * pMixMarginal pDf ρ α θ = pMixMarginal pDf ρ α θ := by linarith
      have h1q' : 1 - q θ = 1 := mul_right_cancel₀ hm.ne' (by linarith)
      rw [pMixCond_apply, ← hjT_zero, zero_div]
      linarith
  · intro h_ae
    rw [← mixJointMeasure_eq_classifierJointMeasure_of_ae hΘ hα hpDf_nn hρ_nn hpPi_range
      hpDf_int.aemeasurable hρ_int.aemeasurable hpPi_m hq_m h_ae]
    exact klDiv_self _

/-- Uniqueness of the KL-optimal `[0, 1]`-valued conditional classifier. -/
theorem klDiv_mixJoint_classifierJoint_eq_zero_iff {μ : Measure Θ} [SFinite μ]
    {ΘStar : Set Θ} {pDf ρ pPi q : Θ → ℝ} {α : ℝ}
    (hΘ : MeasurableSet ΘStar) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hpDf_nn : ∀ θ, 0 ≤ pDf θ) (hρ_nn : ∀ θ, 0 ≤ ρ θ) (hpPi_range : ∀ θ, pPi θ ∈ Set.Icc 0 1)
    (hpDf_int : Integrable pDf μ) (hρ_int : Integrable ρ μ) (hpPi_m : AEMeasurable pPi μ)
    (hq_m : AEMeasurable q μ) (hq_range : ∀ θ, q θ ∈ Set.Icc (0 : ℝ) 1) :
    klDiv (mixJointMeasure μ ΘStar pDf ρ pPi α) (classifierJointMeasure μ pDf ρ q α) = 0 ↔
      ∀ᵐ θ ∂μ, 0 < pMixMarginal pDf ρ α θ → q θ = pMixCond ΘStar pDf ρ pPi α θ := by
  have hfin : IsFiniteMeasure (classifierJointMeasure μ pDf ρ q α) :=
    isFiniteMeasure_classifierJointMeasure hα hpDf_nn hρ_nn hpDf_int hρ_int hq_m hq_range
  exact klDiv_mixJoint_classifierJoint_eq_zero_iff_of_isFinite hΘ hα hpDf_nn hρ_nn hpPi_range
    hpDf_int hρ_int hpPi_m hq_m

end MixtureMeasuresAndKL

/-! ### Section 2: Zero False Positives, Attenuation Identity, and False-Negative Bound -/

section FalseNegativesAndErratum

variable {Θ : Type*}

/-- Threshold feasibility classifier `φ(θ) = 1{q(θ) ≥ β}` as a `Bool`-valued decision. -/
noncomputable def feasClassifier (q : Θ → ℝ) (β : ℝ) (θ : Θ) : Bool := by
  classical exact decide (β ≤ q θ)

theorem feasClassifier_def (q : Θ → ℝ) (β : ℝ) (θ : Θ) :
    feasClassifier q β θ = by classical exact decide (β ≤ q θ) := rfl

@[simp, grind =] lemma feasClassifier_eq_true (q : Θ → ℝ) (β : ℝ) (θ : Θ) :
    feasClassifier q β θ = true ↔ β ≤ q θ := by
  classical simp [feasClassifier]

@[simp, grind =] lemma feasClassifier_eq_false (q : Θ → ℝ) (β : ℝ) (θ : Θ) :
    feasClassifier q β θ = false ↔ q θ < β := by
  classical simp [feasClassifier]

/-- Zero false positives on `(ΘStar)ᶜ`: `p_mix(f = 1 | θ) = 0` when `θ ∉ ΘStar` and `pPi θ = 0`. -/
theorem pMixCond_eq_zero_of_notMem {ΘStar : Set Θ} {pDf ρ pPi : Θ → ℝ} {α : ℝ} {θ : Θ}
    (hθ : θ ∉ ΘStar) (hpPi : pPi θ = 0) : pMixCond ΘStar pDf ρ pPi α θ = 0 := by
  simp [pMixCond_apply, pMixJoint_true, trueFeasProb_of_notMem hθ, hpPi]

/-- The threshold classifier never marks an infeasible `θ ∉ ΘStar` feasible for `β > 0`. -/
theorem feasClassifier_pMixCond_eq_false_of_infeasible {ΘStar : Set Θ} {pDf ρ pPi : Θ → ℝ}
    {α β : ℝ} {θ : Θ} (hθ : θ ∉ ΘStar) (hpPi : pPi θ = 0) (hβ : 0 < β) :
    feasClassifier (pMixCond ΘStar pDf ρ pPi α) β θ = false := by
  rw [feasClassifier_eq_false, pMixCond_eq_zero_of_notMem hθ hpPi]; exact hβ

/-- Attenuation factor `(1 + (α / (1 - α)) * (p_Df(θ) / ρ(θ)))⁻¹`. -/
noncomputable def mixAttenuation (ρ pDf : Θ → ℝ) (α : ℝ) (θ : Θ) : ℝ :=
  (1 + (α / (1 - α)) * (pDf θ / ρ θ))⁻¹

theorem mixAttenuation_def (ρ pDf : Θ → ℝ) (α : ℝ) :
    mixAttenuation ρ pDf α = fun θ ↦ (1 + (α / (1 - α)) * (pDf θ / ρ θ))⁻¹ := rfl

@[simp, grind =] lemma mixAttenuation_apply (ρ pDf : Θ → ℝ) (α : ℝ) (θ : Θ) :
    mixAttenuation ρ pDf α θ = (1 + (α / (1 - α)) * (pDf θ / ρ θ))⁻¹ := rfl

/-- Density ratio `ζ(θ) = ((1 - α) / α) * (ρ(θ) / p_Df(θ))`. -/
noncomputable def zetaRatio (ρ pDf : Θ → ℝ) (α : ℝ) (θ : Θ) : ℝ :=
  ((1 - α) / α) * (ρ θ / pDf θ)

theorem zetaRatio_def (ρ pDf : Θ → ℝ) (α : ℝ) :
    zetaRatio ρ pDf α = fun θ ↦ ((1 - α) / α) * (ρ θ / pDf θ) := rfl

@[simp, grind =] lemma zetaRatio_apply (ρ pDf : Θ → ℝ) (α : ℝ) (θ : Θ) :
    zetaRatio ρ pDf α θ = ((1 - α) / α) * (ρ θ / pDf θ) := rfl

/-- Algebraic identity rewriting `mixAttenuation` in terms of `(zetaRatio)⁻¹`. -/
theorem mixAttenuation_eq_inv_one_add_inv_zetaRatio {ρ pDf : Θ → ℝ} {α : ℝ} {θ : Θ} :
    mixAttenuation ρ pDf α θ = (1 + (zetaRatio ρ pDf α θ)⁻¹)⁻¹ := by
  simp only [mixAttenuation_apply, zetaRatio_apply, mul_inv, inv_div]

/-- Exact attenuation identity on `ΘStar`. -/
theorem pMixCond_eq_one_sub_mul_attenuation {ΘStar : Set Θ} {pDf ρ pPi : Θ → ℝ} {α : ℝ}
    {θ : Θ} (hθ : θ ∈ ΘStar) (hα0 : 0 < α) (hα1 : α < 1) (hρ : 0 < ρ θ) (hpDf : 0 ≤ pDf θ) :
    pMixCond ΘStar pDf ρ pPi α θ = 1 - (1 - pPi θ) * mixAttenuation ρ pDf α θ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hm : 0 < pMixMarginal pDf ρ α θ :=
    pMixMarginal_pos_of_pos_right ⟨hα0, hα1⟩ hpDf hρ
  have hden : 0 < 1 + (α / (1 - α)) * (pDf θ / ρ θ) := by positivity
  rw [pMixCond_apply, pMixJoint_true, trueFeasProb_of_mem hθ, mul_one, pMixMarginal_apply,
    mixAttenuation_apply]
  field_simp [h1α.ne', hρ.ne', hm.ne', hden.ne']
  ring

/-- Boundary case `ρ θ = 0` with `pDf θ > 0` on `ΘStar`: `p_mix(f = 1 | θ) = 1`. -/
theorem pMixCond_eq_one_of_rho_eq_zero {ΘStar : Set Θ} {pDf ρ pPi : Θ → ℝ} {α : ℝ} {θ : Θ}
    (hθ : θ ∈ ΘStar) (hα0 : 0 < α) (hρ : ρ θ = 0) (hpDf : 0 < pDf θ) :
    pMixCond ΘStar pDf ρ pPi α θ = 1 := by
  have hm : α * pDf θ ≠ 0 := (mul_pos hα0 hpDf).ne'
  simp [pMixCond_apply, pMixJoint_true, pMixMarginal_apply, trueFeasProb_of_mem hθ, hρ, hm]

/-- Erratum witness for the mixture attenuation formula: identifying the attenuation factor
with `ζ = ((1 - α) / α) * (ρ / p_Df)` rather than `(1 + ζ⁻¹)⁻¹` yields `-1 / 2 ≠ 2 / 5` on a
normalized probability space over `Fin 2` with `p_Df` uniform on `ΘStar = {0}`. -/
theorem exists_camera_zeta_formula_mismatch :
    ∃ (μ : Measure (Fin 2)) (ΘStar : Set (Fin 2)) (pDf ρ pPi : Fin 2 → ℝ) (α : ℝ)
      (θ : Fin 2),
      IsProbabilityMeasure μ ∧
      (∀ t, 0 ≤ pDf t) ∧ (∀ t ∉ ΘStar, pDf t = 0) ∧ (∀ t, 0 < ρ t) ∧
      (∫ t, pDf t ∂μ = 1) ∧ (∫ t, ρ t ∂μ = 1) ∧
      α ∈ Set.Ioo (0 : ℝ) 1 ∧ θ ∈ ΘStar ∧ pPi θ ∈ Set.Icc (0 : ℝ) 1 ∧
      pMixCond ΘStar pDf ρ pPi α θ = 2 / 5 ∧
      1 - (1 - pPi θ) * mixAttenuation ρ pDf α θ = 2 / 5 ∧
      1 - (1 - pPi θ) * zetaRatio ρ pDf α θ = -1 / 2 ∧
      1 - (1 - pPi θ) * zetaRatio ρ pDf α θ ≠ pMixCond ΘStar pDf ρ pPi α θ := by
  let μ : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.count
  let ΘStar : Set (Fin 2) := {0}
  let pDf : Fin 2 → ℝ := ![2, 0]
  let ρ : Fin 2 → ℝ := ![3 / 2, 1 / 2]
  let pPi : Fin 2 → ℝ := ![0, 0]
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [smul_apply, Measure.count_univ]
    simp only [one_div, ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat,
      ENat.toENNReal_ofNat, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hint_eq : ∀ f : Fin 2 → ℝ, ∫ t, f t ∂μ = (f 0 + f 1) / 2 := fun f ↦ by
    rw [integral_smul_measure, integral_count, Fin.sum_univ_two, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
    ring
  refine ⟨μ, ΘStar, pDf, ρ, pPi, 1 / 3, 0, hprob,
    fun t ↦ by fin_cases t <;> norm_num [pDf],
    fun t ht ↦ by fin_cases t <;> simp_all [ΘStar, pDf],
    fun t ↦ by fin_cases t <;> norm_num [ρ],
    by rw [hint_eq]; norm_num [pDf], by rw [hint_eq]; norm_num [ρ],
    ⟨by norm_num, by norm_num⟩, Set.mem_singleton 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [pMixCond_apply, pMixJoint_true, pMixMarginal_apply, ΘStar, pDf, ρ, pPi]; norm_num
  · simp [mixAttenuation_apply, pDf, ρ, pPi]; norm_num
  · simp [zetaRatio_apply, pDf, ρ, pPi]; norm_num
  · simp [pMixCond_apply, pMixJoint_true, pMixMarginal_apply, zetaRatio_apply, ΘStar, pDf, ρ,
      pPi]
    norm_num

/-- Exact threshold characterization on `ΘStar`. -/
theorem pMixCond_ge_iff {ΘStar : Set Θ} {pDf ρ pPi : Θ → ℝ} {α β : ℝ} {θ : Θ}
    (hθ : θ ∈ ΘStar) (hα0 : 0 < α) (hα1 : α < 1) (hρ : 0 < ρ θ) (hpDf : 0 < pDf θ) :
    β ≤ pMixCond ΘStar pDf ρ pPi α θ ↔
      β - (1 - β) * (zetaRatio ρ pDf α θ)⁻¹ ≤ pPi θ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hm : 0 < pMixMarginal pDf ρ α θ :=
    pMixMarginal_pos_of_pos_right ⟨hα0, hα1⟩ hpDf.le hρ
  have hc : 0 < (1 - α) * ρ θ := mul_pos h1α hρ
  rw [pMixCond_apply, pMixJoint_true, trueFeasProb_of_mem hθ, mul_one, le_div_iff₀ hm]
  rw [zetaRatio_apply, mul_inv, inv_div, inv_div]
  have hrhs : (β - (1 - β) * (α / (1 - α) * (pDf θ / ρ θ))) * ((1 - α) * ρ θ) =
      β * (α * pDf θ + (1 - α) * ρ θ) - α * pDf θ := by
    field_simp [h1α.ne', hρ.ne', hα0.ne', hpDf.ne']; ring
  constructor
  · intro h
    have hmul : β * (α * pDf θ + (1 - α) * ρ θ) - α * pDf θ ≤ pPi θ * ((1 - α) * ρ θ) := by
      rw [pMixMarginal_apply] at h; linarith
    rw [← hrhs] at hmul
    exact (mul_le_mul_iff_left₀ hc).mp hmul
  · intro h
    have hmul := (mul_le_mul_iff_left₀ hc).mpr h
    rw [hrhs] at hmul
    rw [pMixMarginal_apply]; linarith

/-- False-negative and zero-false-positive theorem for the conditional mixture classifier. -/
theorem thm_ci_clsfy_probs {ΘStar : Set Θ} {pDf ρ pPi : Θ → ℝ} {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) :
    (∀ θ ∈ ΘStar, 0 < ρ θ → 0 < pDf θ →
      (β ≤ pMixCond ΘStar pDf ρ pPi α θ ↔
        β - (1 - β) * (zetaRatio ρ pDf α θ)⁻¹ ≤ pPi θ) ∧
      (feasClassifier (pMixCond ΘStar pDf ρ pPi α) β θ = true ↔
        β - (1 - β) * (zetaRatio ρ pDf α θ)⁻¹ ≤ pPi θ)) ∧
    (∀ θ ∉ ΘStar, pPi θ = 0 →
      pMixCond ΘStar pDf ρ pPi α θ = 0 ∧
      feasClassifier (pMixCond ΘStar pDf ρ pPi α) β θ = false) := by
  refine ⟨fun θ hθ hρ hpDf ↦ ?_, fun θ hθ hpPi ↦
    ⟨pMixCond_eq_zero_of_notMem hθ hpPi,
      feasClassifier_pMixCond_eq_false_of_infeasible hθ hpPi hβ0⟩⟩
  have hiff := pMixCond_ge_iff (pPi := pPi) (β := β) hθ hα0 hα1 hρ hpDf
  exact ⟨hiff, by rw [feasClassifier_eq_true]; exact hiff⟩

/-- Almost-everywhere false-negative and zero-false-positive theorem for any KL-optimal
conditional classifier `q`. -/
theorem thm_ci_clsfy_probs_of_klDiv_eq_zero [MeasurableSpace Θ] {μ : Measure Θ} [SFinite μ]
    {ΘStar : Set Θ} {pDf ρ pPi q : Θ → ℝ} {α β : ℝ}
    (hΘ : MeasurableSet ΘStar) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hpDf_nn : ∀ θ, 0 ≤ pDf θ) (hρ_nn : ∀ θ, 0 ≤ ρ θ) (hpPi_range : ∀ θ, pPi θ ∈ Set.Icc 0 1)
    (hpDf_int : Integrable pDf μ) (hρ_int : Integrable ρ μ) (hpPi_m : AEMeasurable pPi μ)
    (hq_m : AEMeasurable q μ) (hq_range : ∀ θ, q θ ∈ Set.Icc (0 : ℝ) 1)
    (hkl : klDiv (mixJointMeasure μ ΘStar pDf ρ pPi α)
      (classifierJointMeasure μ pDf ρ q α) = 0) :
    ∀ᵐ θ ∂μ,
      (θ ∈ ΘStar → 0 < ρ θ → 0 < pDf θ →
        (feasClassifier q β θ = true ↔
          β - (1 - β) * (zetaRatio ρ pDf α θ)⁻¹ ≤ pPi θ)) ∧
      (θ ∉ ΘStar → pPi θ = 0 → 0 < pMixMarginal pDf ρ α θ →
        q θ = 0 ∧ feasClassifier q β θ = false) := by
  have hα : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα0.le, hα1.le⟩
  have hae := (klDiv_mixJoint_classifierJoint_eq_zero_iff hΘ hα hpDf_nn hρ_nn hpPi_range
    hpDf_int hρ_int hpPi_m hq_m hq_range).mp hkl
  filter_upwards [hae] with θ hθ
  refine ⟨fun hmem hρ hpDf ↦ ?_, fun hnmem hpPi hm ↦ ?_⟩
  · have hm : 0 < pMixMarginal pDf ρ α θ :=
      pMixMarginal_pos_of_pos_right ⟨hα0, hα1⟩ hpDf.le hρ
    rw [feasClassifier_eq_true, hθ hm]
    exact pMixCond_ge_iff hmem hα0 hα1 hρ hpDf
  · have hq0 : q θ = 0 := by rw [hθ hm, pMixCond_eq_zero_of_notMem hnmem hpPi]
    exact ⟨hq0, (feasClassifier_eq_false q β θ).mpr (hq0.symm ▸ hβ0)⟩

end FalseNegativesAndErratum

end Papers.arxiv_2602_15817
