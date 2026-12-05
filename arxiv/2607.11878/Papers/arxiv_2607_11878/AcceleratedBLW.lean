module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liwei Jiang, Ke Tang, Zhe Zhang, "Optimal
   Parameter-Free First-Order Methods for Convex Optimization with Unknown Growth and
   Smoothness", arXiv:2607.11878, https://arxiv.org/abs/2607.11878. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11878.AffineCertificate
public import Papers.arxiv_2607_11878.AuxiliaryBounds

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Accelerated Bundle-Level Certify-or-Improve (`A-BLCI`)

This module formalizes the accelerated bundle-level certify-or-improve (`A-BLCI`) subroutine
(Section 4.1 of `arXiv:2607.11878`), including its inner Nesterov-style projection-and-aggregation
recurrence, three-point projection estimates, Hölder-smooth descent-slowness progress, finite
termination, oracle-complexity bound, small-gap and W-certificate soundness, and the two-pass
accelerated safety check under standard Lean axioms.

## Main declarations

- **Inner accelerated certify-or-improve subroutine (`A-BLCI`)**:
  - `Papers.«arxiv-2607.11878».AblciIter`, `Papers.«arxiv-2607.11878».AblciCutIdx`,
    `Papers.«arxiv-2607.11878».ablciSeq`, `Papers.«arxiv-2607.11878».ablciX`,
    `Papers.«arxiv-2607.11878».ablciAgg`, `Papers.«arxiv-2607.11878».ablciYbar`,
    `Papers.«arxiv-2607.11878».ablciY`, `Papers.«arxiv-2607.11878».ablciCuts`,
    `Papers.«arxiv-2607.11878».ablciMaxModel`, `Papers.«arxiv-2607.11878».AblciOutput`,
    `Papers.«arxiv-2607.11878».ablci`
- **Inner projection geometry, progress, certification, and two-pass safety check**:
  - `Papers.«arxiv-2607.11878».ablci_ybar_sub_y_pred`,
    `Papers.«arxiv-2607.11878».ablci_three_point`,
    `Papers.«arxiv-2607.11878».ablci_three_point_step`
  - `Papers.«arxiv-2607.11878».ablci_slowness_progress`,
    `Papers.«arxiv-2607.11878».ablci_false_exit_progress`,
    `Papers.«arxiv-2607.11878».ablci_pre_exit_progress`,
    `Papers.«arxiv-2607.11878».ablci_terminates`,
    `Papers.«arxiv-2607.11878».ablci_oracleCalls_le`,
    `Papers.«arxiv-2607.11878».ablci_isCertifiedGap_of_isCert`,
    `Papers.«arxiv-2607.11878».ablci_isCert_of_small_gap`,
    `Papers.«arxiv-2607.11878».ablci_spec_of_isHolderSmoothOn`,
    `Papers.«arxiv-2607.11878».ablci_safe_two_pass`,
    `Papers.«arxiv-2607.11878».ablci_safe_two_pass_of_isHolderSmoothOn`

## Source correspondence

- Section 4.1 (`alg:ablw`, lines 902–946): `ablciSeq`, `ablciCuts`, `ablciMaxModel`, `AblciOutput`,
  and `ablci`.
- Section 4.1 (`lem:ablw-threepoint`, lines 960–969): `ablci_three_point` and
  `ablci_three_point_step`.
- Section 4.1 (`prop:ablw`, lines 973–1076): `ablci_slowness_progress`, `ablci_false_exit_progress`,
  `ablci_pre_exit_progress`, `ablci_terminates`, `ablci_oracleCalls_le`,
  `ablci_isCertifiedGap_of_isCert`, and `ablci_isCert_of_small_gap`.
- Section 4.1 (`lem:accelerated-safe-two-pass`, lines 1078–1103): `ablci_safe_two_pass`.
-/

public section

noncomputable section

open Set Metric
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2607_11878

/-! ### Section 1 — Inner `A-BLCI` Recurrence and Deterministic Subroutine -/

/-- Inner iterate state `(x_t, a^{(t)}, \bar y_t, y_t)` of the `A-BLCI` subroutine. -/
structure AblciIter (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- Projection point `x_t`. -/
  x : E
  /-- Aggregated affine minorant `a^{(t)}`. -/
  a : E →ᴬ[ℝ] ℝ
  /-- Estimate-sequence point `\bar y_t`. -/
  ybar : E
  /-- Search point `y_t` at which linearizations are queried. -/
  y : E

/-- Output bundle of the `A-BLCI` subroutine: returned affine minorant `aPlus`, candidate point
`xPlus`, certification flag `isCert`, first-order oracle evaluation count `oracleCalls`, and
terminal inner iteration index `termIter`. -/
structure AblciOutput (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- Returned affine minorant `a^+`. -/
  aPlus : E →ᴬ[ℝ] ℝ
  /-- Returned point `x^+` (either `xbar` or an improved estimate point `\bar y_t`). -/
  xPlus : E
  /-- Certificate flag (`true` if `(xbar, μ, Δ)` is certified, `false` on improvement). -/
  isCert : Bool
  /-- Total first-order oracle calls used by this `A-BLCI` invocation. -/
  oracleCalls : ℕ
  /-- Terminal iteration index `N_{\mathrm{ter}}` (`0` if exiting before the loop). -/
  termIter : ℕ

section InnerAlgorithm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Finite index type for the active affine cuts at inner step `t` with memory length `m`: `none`
indexes the previous aggregate `a^{(t - 1)}`, and `some j` indexes `y_{j.1}` for
`t - m ≤ j.1 ≤ t - 1`. -/
abbrev AblciCutIdx (m t : ℕ) : Type :=
  Option {i : ℕ // i ∈ Finset.Icc (t - m) (t - 1)}

/-- Strongly recursive inner sequence `(x_t, a^{(t)}, \bar y_t, y_t)` generated by `A-BLCI` from
`(X, f, f', xbar, Δ, m, a₀)`. -/
def ablciSeq (X : Set E) (f : E → ℝ) (f' : E → E) (xbar : E) (Δ : ℝ) (m : ℕ)
    (a₀ : E →ᴬ[ℝ] ℝ) : ℕ → AblciIter E
  | 0 =>
    let x₀ := Optimization.metricProj {x ∈ X | a₀ x ≤ f xbar - Δ} xbar
    { x := x₀, a := a₀, ybar := x₀, y := x₀ }
  | s + 1 =>
    let ℓ := f xbar - Δ
    let prev := ablciSeq X f f' xbar Δ m a₀ s
    let H : AblciCutIdx m (s + 1) → (E →ᴬ[ℝ] ℝ) := fun idx ↦
      match idx with
      | none => prev.a
      | some j => linearModel f f' (ablciSeq X f f' xbar Δ m a₀ j.1).y
    let xNext := Optimization.metricProj {x ∈ X | ∀ idx, H idx x ≤ ℓ} xbar
    let aNext := slaterAggregate X xbar ℓ H prev.a
    let α₁ := ablciAlpha (s + 1)
    let ybarNext := α₁ • xNext + (1 - α₁) • prev.ybar
    let α₂ := ablciAlpha (s + 2)
    { x := xNext, a := aNext, ybar := ybarNext, y := α₂ • xNext + (1 - α₂) • ybarNext }
termination_by t => t
decreasing_by
  · omega
  · exact Nat.lt_succ_of_le (Finset.mem_Icc.mp j.2).2

/-- Projection iterate `x_t` of `A-BLCI`. -/
def ablciX (X : Set E) (f : E → ℝ) (f' : E → E) (xbar : E) (Δ : ℝ) (m : ℕ)
    (a₀ : E →ᴬ[ℝ] ℝ) (t : ℕ) : E := (ablciSeq X f f' xbar Δ m a₀ t).x

/-- Definitional unfolding of `ablciX`. -/
theorem ablciX_def (X : Set E) (f : E → ℝ) (f' : E → E) (xbar : E) (Δ : ℝ) (m : ℕ)
    (a₀ : E →ᴬ[ℝ] ℝ) (t : ℕ) :
    ablciX X f f' xbar Δ m a₀ t = (ablciSeq X f f' xbar Δ m a₀ t).x := by rfl

/-- Aggregate affine model `a^{(t)}` of `A-BLCI`. -/
def ablciAgg (X : Set E) (f : E → ℝ) (f' : E → E) (xbar : E) (Δ : ℝ) (m : ℕ)
    (a₀ : E →ᴬ[ℝ] ℝ) (t : ℕ) : E →ᴬ[ℝ] ℝ := (ablciSeq X f f' xbar Δ m a₀ t).a

/-- Definitional unfolding of `ablciAgg`. -/
theorem ablciAgg_def (X : Set E) (f : E → ℝ) (f' : E → E) (xbar : E) (Δ : ℝ) (m : ℕ)
    (a₀ : E →ᴬ[ℝ] ℝ) (t : ℕ) :
    ablciAgg X f f' xbar Δ m a₀ t = (ablciSeq X f f' xbar Δ m a₀ t).a := by rfl

/-- Estimate-sequence iterate `\bar y_t` of `A-BLCI`. -/
def ablciYbar (X : Set E) (f : E → ℝ) (f' : E → E) (xbar : E) (Δ : ℝ) (m : ℕ)
    (a₀ : E →ᴬ[ℝ] ℝ) (t : ℕ) : E := (ablciSeq X f f' xbar Δ m a₀ t).ybar

/-- Definitional unfolding of `ablciYbar`. -/
theorem ablciYbar_def (X : Set E) (f : E → ℝ) (f' : E → E) (xbar : E) (Δ : ℝ) (m : ℕ)
    (a₀ : E →ᴬ[ℝ] ℝ) (t : ℕ) :
    ablciYbar X f f' xbar Δ m a₀ t = (ablciSeq X f f' xbar Δ m a₀ t).ybar := by rfl

/-- Search iterate `y_t` of `A-BLCI`. -/
def ablciY (X : Set E) (f : E → ℝ) (f' : E → E) (xbar : E) (Δ : ℝ) (m : ℕ)
    (a₀ : E →ᴬ[ℝ] ℝ) (t : ℕ) : E := (ablciSeq X f f' xbar Δ m a₀ t).y

/-- Definitional unfolding of `ablciY`. -/
theorem ablciY_def (X : Set E) (f : E → ℝ) (f' : E → E) (xbar : E) (Δ : ℝ) (m : ℕ)
    (a₀ : E →ᴬ[ℝ] ℝ) (t : ℕ) :
    ablciY X f f' xbar Δ m a₀ t = (ablciSeq X f f' xbar Δ m a₀ t).y := by rfl

/-- Active affine cut family `H_t` at step `t` of `A-BLCI`, consisting of `a^{(t - 1)}` and
`linearModel f f' y_i` for `t - m ≤ i ≤ t - 1`. -/
def ablciCuts (X : Set E) (f : E → ℝ) (f' : E → E) (xbar : E) (Δ : ℝ) (m : ℕ)
    (a₀ : E →ᴬ[ℝ] ℝ) (t : ℕ) : AblciCutIdx m t → (E →ᴬ[ℝ] ℝ)
  | none => ablciAgg X f f' xbar Δ m a₀ (t - 1)
  | some j => linearModel f f' (ablciY X f f' xbar Δ m a₀ j.1)

/-- Definitional unfolding of `ablciCuts` on `none`. -/
@[simp, grind =]
theorem ablciCuts_none (X : Set E) (f : E → ℝ) (f' : E → E) (xbar : E) (Δ : ℝ) (m : ℕ)
    (a₀ : E →ᴬ[ℝ] ℝ) (t : ℕ) :
    ablciCuts X f f' xbar Δ m a₀ t none = ablciAgg X f f' xbar Δ m a₀ (t - 1) := by rfl

/-- Definitional unfolding of `ablciCuts` on `some j`. -/
@[simp, grind =]
theorem ablciCuts_some (X : Set E) (f : E → ℝ) (f' : E → E) (xbar : E) (Δ : ℝ) (m : ℕ)
    (a₀ : E →ᴬ[ℝ] ℝ) (t : ℕ) (j : {i : ℕ // i ∈ Finset.Icc (t - m) (t - 1)}) :
    ablciCuts X f f' xbar Δ m a₀ t (some j) =
      linearModel f f' (ablciY X f f' xbar Δ m a₀ j.1) := by rfl

/-- Initial projection point `x_0 = Optimization.metricProj {x ∈ X | a₀ x ≤ f xbar - Δ} xbar`. -/
@[simp, grind =]
theorem ablciX_zero (X : Set E) (f : E → ℝ) (f' : E → E) (xbar : E) (Δ : ℝ) (m : ℕ)
    (a₀ : E →ᴬ[ℝ] ℝ) :
    ablciX X f f' xbar Δ m a₀ 0 = Optimization.metricProj {x ∈ X | a₀ x ≤ f xbar - Δ} xbar := by
  simp [ablciX, ablciSeq]

/-- Initial aggregate minorant `a^{(0)} = a₀`. -/
@[simp, grind =]
theorem ablciAgg_zero (X : Set E) (f : E → ℝ) (f' : E → E) (xbar : E) (Δ : ℝ) (m : ℕ)
    (a₀ : E →ᴬ[ℝ] ℝ) : ablciAgg X f f' xbar Δ m a₀ 0 = a₀ := by simp [ablciAgg, ablciSeq]

/-- Initial estimate-sequence point `\bar y_0 = x_0`. -/
@[simp, grind =]
theorem ablciYbar_zero (X : Set E) (f : E → ℝ) (f' : E → E) (xbar : E) (Δ : ℝ) (m : ℕ)
    (a₀ : E →ᴬ[ℝ] ℝ) :
    ablciYbar X f f' xbar Δ m a₀ 0 = ablciX X f f' xbar Δ m a₀ 0 := by
  simp [ablciYbar, ablciX, ablciSeq]

/-- Initial search point `y_0 = x_0`. -/
@[simp, grind =]
theorem ablciY_zero (X : Set E) (f : E → ℝ) (f' : E → E) (xbar : E) (Δ : ℝ) (m : ℕ)
    (a₀ : E →ᴬ[ℝ] ℝ) :
    ablciY X f f' xbar Δ m a₀ 0 = ablciX X f f' xbar Δ m a₀ 0 := by simp [ablciY, ablciX, ablciSeq]

/-- Step equation for `x_{s + 1}`. -/
theorem ablciX_succ (X : Set E) (f : E → ℝ) (f' : E → E) (xbar : E) (Δ : ℝ) (m : ℕ)
    (a₀ : E →ᴬ[ℝ] ℝ) (s : ℕ) :
    ablciX X f f' xbar Δ m a₀ (s + 1) =
      Optimization.metricProj
        {x ∈ X | ∀ idx, ablciCuts X f f' xbar Δ m a₀ (s + 1) idx x ≤ f xbar - Δ} xbar := by
  rw [ablciX, ablciSeq.eq_2]
  refine congrArg (fun S ↦ Optimization.metricProj S xbar) ?_
  ext x; refine and_congr_right fun _ ↦ forall_congr' fun idx ↦ ?_
  cases idx <;> rfl

/-- Step equation for `a^{(s + 1)}`. -/
theorem ablciAgg_succ (X : Set E) (f : E → ℝ) (f' : E → E) (xbar : E) (Δ : ℝ) (m : ℕ)
    (a₀ : E →ᴬ[ℝ] ℝ) (s : ℕ) :
    ablciAgg X f f' xbar Δ m a₀ (s + 1) =
      slaterAggregate X xbar (f xbar - Δ) (ablciCuts X f f' xbar Δ m a₀ (s + 1))
        (ablciAgg X f f' xbar Δ m a₀ s) := by
  rw [ablciAgg, ablciSeq.eq_2]; dsimp only; congr 1; ext idx; cases idx <;> rfl

/-- Step equation for `\bar y_{s + 1}`. -/
theorem ablciYbar_succ (X : Set E) (f : E → ℝ) (f' : E → E) (xbar : E) (Δ : ℝ) (m : ℕ)
    (a₀ : E →ᴬ[ℝ] ℝ) (s : ℕ) :
    ablciYbar X f f' xbar Δ m a₀ (s + 1) =
      ablciAlpha (s + 1) • ablciX X f f' xbar Δ m a₀ (s + 1) +
        (1 - ablciAlpha (s + 1)) • ablciYbar X f f' xbar Δ m a₀ s := by
  simp only [ablciYbar, ablciX]; rw [ablciSeq.eq_2]

/-- Step equation for `y_{s + 1}`. -/
theorem ablciY_succ (X : Set E) (f : E → ℝ) (f' : E → E) (xbar : E) (Δ : ℝ) (m : ℕ)
    (a₀ : E →ᴬ[ℝ] ℝ) (s : ℕ) :
    ablciY X f f' xbar Δ m a₀ (s + 1) =
      ablciAlpha (s + 2) • ablciX X f f' xbar Δ m a₀ (s + 1) +
        (1 - ablciAlpha (s + 2)) • ablciYbar X f f' xbar Δ m a₀ (s + 1) := by
  simp only [ablciY, ablciX, ablciYbar]; rw [ablciSeq.eq_2]

/-- Estimate-sequence difference identity `\bar y_j - y_{j - 1} = \alpha_j • (x_j - x_{j - 1})`
for every `1 ≤ j`. -/
theorem ablci_ybar_sub_y_pred (X : Set E) (f : E → ℝ) (f' : E → E) (xbar : E) (Δ : ℝ) (m : ℕ)
    (a₀ : E →ᴬ[ℝ] ℝ) {j : ℕ} (hj : 1 ≤ j) :
    ablciYbar X f f' xbar Δ m a₀ j - ablciY X f f' xbar Δ m a₀ (j - 1) =
      ablciAlpha j • (ablciX X f f' xbar Δ m a₀ j - ablciX X f f' xbar Δ m a₀ (j - 1)) := by
  rcases j with _ | s
  · omega
  · rcases s with _ | u
    · simp [ablciYbar_succ, ablciAlpha_one]
    · simp only [Nat.add_sub_cancel]; rw [ablciYbar_succ, ablciY_succ]; module

/-- Pointwise max-model `\psi_t(x) = \max_{idx} H_t(idx)(x)` at inner step `t`. -/
def ablciMaxModel (X : Set E) (f : E → ℝ) (f' : E → E) (xbar : E) (Δ : ℝ) (m : ℕ)
    (a₀ : E →ᴬ[ℝ] ℝ) (t : ℕ) (x : E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun idx : AblciCutIdx m t ↦
    ablciCuts X f f' xbar Δ m a₀ t idx x)

/-- Definitional unfolding of `ablciMaxModel`. -/
theorem ablciMaxModel_def (X : Set E) (f : E → ℝ) (f' : E → E) (xbar : E) (Δ : ℝ) (m : ℕ)
    (a₀ : E →ᴬ[ℝ] ℝ) (t : ℕ) (x : E) :
    ablciMaxModel X f f' xbar Δ m a₀ t x =
      Finset.univ.sup' Finset.univ_nonempty (fun idx : AblciCutIdx m t ↦
        ablciCuts X f f' xbar Δ m a₀ t idx x) := by rfl

private lemma ablciMaxModel_le_iff (X : Set E) (f : E → ℝ) (f' : E → E) (xbar : E) (Δ : ℝ) (m : ℕ)
    (a₀ : E →ᴬ[ℝ] ℝ) (t : ℕ) (x : E) (r : ℝ) :
    ablciMaxModel X f f' xbar Δ m a₀ t x ≤ r ↔
      ∀ idx : AblciCutIdx m t, ablciCuts X f f' xbar Δ m a₀ t idx x ≤ r := by
  rw [ablciMaxModel_def, Finset.sup'_le_iff]; simp

private lemma ablciMaxModel_lt_iff (X : Set E) (f : E → ℝ) (f' : E → E) (xbar : E) (Δ : ℝ) (m : ℕ)
    (a₀ : E →ᴬ[ℝ] ℝ) (t : ℕ) (x : E) (r : ℝ) :
    ablciMaxModel X f f' xbar Δ m a₀ t x < r ↔
      ∀ idx : AblciCutIdx m t, ablciCuts X f f' xbar Δ m a₀ t idx x < r := by
  rw [ablciMaxModel_def, Finset.sup'_lt_iff]; simp

/-- Predicate characterizing whether `A-BLCI` satisfies an exit condition at step `t`. -/
def ablciExitsAt (X : Set E) (f : E → ℝ) (f' : E → E) (xbar : E) (μ Δ : ℝ) (m : ℕ)
    (a₀ : E →ᴬ[ℝ] ℝ) : ℕ → Prop
  | 0 => {x ∈ X | a₀ x ≤ f xbar - Δ} = ∅
  | s + 1 =>
    (∀ x ∈ X, f xbar - Δ ≤ ablciMaxModel X f f' xbar Δ m a₀ (s + 1) x) ∨
      (2 / (μ * Δ) ≤ ‖ablciX X f f' xbar Δ m a₀ (s + 1) - xbar‖ ^ 2 / Δ ^ 2) ∨
      (f (ablciYbar X f f' xbar Δ m a₀ (s + 1)) < f xbar - 4 * Δ / 5)

/-- Definitional unfolding of `ablciExitsAt` at `0`. -/
@[simp, grind =]
theorem ablciExitsAt_zero (X : Set E) (f : E → ℝ) (f' : E → E) (xbar : E) (μ Δ : ℝ) (m : ℕ)
    (a₀ : E →ᴬ[ℝ] ℝ) :
    ablciExitsAt X f f' xbar μ Δ m a₀ 0 ↔ {x ∈ X | a₀ x ≤ f xbar - Δ} = ∅ := by rfl

/-- Definitional unfolding of `ablciExitsAt` at `s + 1`. -/
@[simp, grind =]
theorem ablciExitsAt_succ (X : Set E) (f : E → ℝ) (f' : E → E) (xbar : E) (μ Δ : ℝ) (m : ℕ)
    (a₀ : E →ᴬ[ℝ] ℝ) (s : ℕ) :
    ablciExitsAt X f f' xbar μ Δ m a₀ (s + 1) ↔
      (∀ x ∈ X, f xbar - Δ ≤ ablciMaxModel X f f' xbar Δ m a₀ (s + 1) x) ∨
        (2 / (μ * Δ) ≤ ‖ablciX X f f' xbar Δ m a₀ (s + 1) - xbar‖ ^ 2 / Δ ^ 2) ∨
        (f (ablciYbar X f f' xbar Δ m a₀ (s + 1)) < f xbar - 4 * Δ / 5) := by rfl

/-- Output constructed when `A-BLCI` terminates at iteration `t`. -/
def ablciAtIter (X : Set E) (f : E → ℝ) (f' : E → E) (xbar : E) (μ Δ : ℝ) (m : ℕ)
    (a₀ : E →ᴬ[ℝ] ℝ) : ℕ → AblciOutput E
  | 0 => { aPlus := a₀, xPlus := xbar, isCert := true, oracleCalls := 0, termIter := 0 }
  | s + 1 =>
    let ℓ := f xbar - Δ
    let ψ := ablciMaxModel X f f' xbar Δ m a₀ (s + 1)
    let x_t := ablciX X f f' xbar Δ m a₀ (s + 1)
    let a_t := ablciAgg X f f' xbar Δ m a₀ (s + 1)
    let ybar_t := ablciYbar X f f' xbar Δ m a₀ (s + 1)
    @ite (AblciOutput E) (∀ x ∈ X, ℓ ≤ ψ x) (Classical.propDecidable _)
      { aPlus := ContinuousAffineMap.const ℝ E (sInf (ψ '' X)),
        xPlus := xbar, isCert := true, oracleCalls := 2 * (s + 1) - 1, termIter := s + 1 }
      (@ite (AblciOutput E) (2 / (μ * Δ) ≤ ‖x_t - xbar‖ ^ 2 / Δ ^ 2) (Classical.propDecidable _)
        { aPlus := a_t, xPlus := xbar, isCert := true,
          oracleCalls := 2 * (s + 1) - 1, termIter := s + 1 }
        { aPlus := a_t, xPlus := ybar_t, isCert := false,
          oracleCalls := 2 * (s + 1), termIter := s + 1 })

/-- Deterministic `A-BLCI` subroutine taking only the algorithmic inputs
`(X, f, f', xbar, μ, Δ, m, a₀)` without any smoothness, growth, or accuracy parameters. -/
def ablci (X : Set E) (f : E → ℝ) (f' : E → E) (xbar : E) (μ Δ : ℝ) (m : ℕ)
    (a₀ : E →ᴬ[ℝ] ℝ) : AblciOutput E :=
  @dite (AblciOutput E) (∃ t, ablciExitsAt X f f' xbar μ Δ m a₀ t) (Classical.propDecidable _)
    (fun hex ↦ ablciAtIter X f f' xbar μ Δ m a₀
      (@Nat.find (ablciExitsAt X f f' xbar μ Δ m a₀) (Classical.decPred _) hex))
    (fun _ ↦ { aPlus := a₀, xPlus := xbar, isCert := true, oracleCalls := 0, termIter := 0 })

/-- Definitional unfolding of `ablci`. -/
theorem ablci_def (X : Set E) (f : E → ℝ) (f' : E → E) (xbar : E) (μ Δ : ℝ) (m : ℕ)
    (a₀ : E →ᴬ[ℝ] ℝ) :
    ablci X f f' xbar μ Δ m a₀ =
      @dite (AblciOutput E) (∃ t, ablciExitsAt X f f' xbar μ Δ m a₀ t) (Classical.propDecidable _)
        (fun hex ↦ ablciAtIter X f f' xbar μ Δ m a₀
          (@Nat.find (ablciExitsAt X f f' xbar μ Δ m a₀) (Classical.decPred _) hex))
        (fun _ ↦ { aPlus := a₀, xPlus := xbar, isCert := true,
                   oracleCalls := 0, termIter := 0 }) := by rfl

/-- Warm-start oracle-evaluation bound in terms of completed pre-terminal inner steps:
`oracleCalls ≤ 2 * (termIter - 1) + 2`. -/
theorem ablci_oracleCalls_le_two_mul_pred_add_two (X : Set E) (f : E → ℝ) (f' : E → E)
    (xbar : E) (μ Δ : ℝ) (m : ℕ) (a₀ : E →ᴬ[ℝ] ℝ) :
    (ablci X f f' xbar μ Δ m a₀).oracleCalls ≤
      2 * ((ablci X f f' xbar μ Δ m a₀).termIter - 1) + 2 := by
  classical
  rw [ablci_def]; split_ifs with hex
  · generalize @Nat.find (ablciExitsAt X f f' xbar μ Δ m a₀) (Classical.decPred _) hex = t
    rcases t with _ | s
    · simp [ablciAtIter]
    · dsimp only [ablciAtIter]; split_ifs <;> simp <;> omega
  · simp

end InnerAlgorithm

/-! ### Section 2 — Inner Projection Geometry, Slowness Progress, and Two-Pass Safety Check -/

section InnerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Predicate expressing that the projection iterate `x_t` and aggregate model `a^{(t)}` are
generated at step `t` without exiting earlier at the initial or max-model lower-bound check. -/
def ablciGenerated (X : Set E) (f : E → ℝ) (f' : E → E) (xbar : E) (μ Δ : ℝ) (m : ℕ)
    (a₀ : E →ᴬ[ℝ] ℝ) : ℕ → Prop
  | 0 => {x ∈ X | a₀ x ≤ f xbar - Δ}.Nonempty
  | s + 1 =>
    (∀ r ≤ s, ¬ ablciExitsAt X f f' xbar μ Δ m a₀ r) ∧
      ¬ (∀ x ∈ X, f xbar - Δ ≤ ablciMaxModel X f f' xbar Δ m a₀ (s + 1) x)

/-- Definitional unfolding of `ablciGenerated` at `0`. -/
@[simp, grind =]
theorem ablciGenerated_zero (X : Set E) (f : E → ℝ) (f' : E → E) (xbar : E) (μ Δ : ℝ) (m : ℕ)
    (a₀ : E →ᴬ[ℝ] ℝ) :
    ablciGenerated X f f' xbar μ Δ m a₀ 0 ↔ {x ∈ X | a₀ x ≤ f xbar - Δ}.Nonempty := by rfl

/-- Definitional unfolding of `ablciGenerated` at `s + 1`. -/
@[simp, grind =]
theorem ablciGenerated_succ (X : Set E) (f : E → ℝ) (f' : E → E) (xbar : E) (μ Δ : ℝ) (m : ℕ)
    (a₀ : E →ᴬ[ℝ] ℝ) (s : ℕ) :
    ablciGenerated X f f' xbar μ Δ m a₀ (s + 1) ↔
      (∀ r ≤ s, ¬ ablciExitsAt X f f' xbar μ Δ m a₀ r) ∧
        ¬ (∀ x ∈ X, f xbar - Δ ≤ ablciMaxModel X f f' xbar Δ m a₀ (s + 1) x) := by rfl

private lemma ablciGenerated_of_forall_not_exits {X : Set E} {f : E → ℝ} {f' : E → E}
    {xbar : E} {μ Δ : ℝ} {m : ℕ} {a₀ : E →ᴬ[ℝ] ℝ} {t : ℕ}
    (hnot : ∀ r ≤ t, ¬ ablciExitsAt X f f' xbar μ Δ m a₀ r) :
    ablciGenerated X f f' xbar μ Δ m a₀ t := by
  rcases t with _ | s
  · have h0 := hnot 0 le_rfl; rw [ablciExitsAt_zero] at h0
    exact Set.nonempty_iff_ne_empty.mpr h0
  · refine ⟨fun r hr ↦ hnot r (Nat.le_succ_of_le hr), ?_⟩
    have hs := hnot (s + 1) le_rfl; rw [ablciExitsAt_succ] at hs; exact fun h ↦ hs (Or.inl h)

private lemma ablciGenerated_mono {X : Set E} {f : E → ℝ} {f' : E → E}
    {xbar : E} {μ Δ : ℝ} {m : ℕ} {a₀ : E →ᴬ[ℝ] ℝ} {j t : ℕ} (hjt : j ≤ t)
    (hgen : ablciGenerated X f f' xbar μ Δ m a₀ t) :
    ablciGenerated X f f' xbar μ Δ m a₀ j := by
  rcases eq_or_lt_of_le hjt with rfl | hlt
  · exact hgen
  · rcases t with _ | s
    · omega
    · exact ablciGenerated_of_forall_not_exits fun r hr ↦ hgen.1 r (by omega)

private lemma ablci_iter_core {X : Set E} {f : E → ℝ} {f' : E → E} {xbar : E} {μ Δ : ℝ} {m : ℕ}
    {a₀ : E →ᴬ[ℝ] ℝ} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hf' : IsSubgradOracleOn X f f') (hxbar : xbar ∈ X) (hΔ : 0 < Δ) (hm : 1 ≤ m)
    (ha₀ : IsAffineMinorantOn X f a₀) :
    ∀ t, ablciGenerated X f f' xbar μ Δ m a₀ t →
      IsAffineMinorantOn X f (ablciAgg X f f' xbar Δ m a₀ t) ∧
      ablciX X f f' xbar Δ m a₀ t ∈ X ∧ ablciYbar X f f' xbar Δ m a₀ t ∈ X ∧
      ablciY X f f' xbar Δ m a₀ t ∈ X ∧
      (1 ≤ t → f xbar - Δ < ablciAgg X f f' xbar Δ m a₀ t xbar) ∧
      (∀ xhat ∈ {x ∈ X | ablciAgg X f f' xbar Δ m a₀ t x ≤ f xbar - Δ},
        ‖xbar - ablciX X f f' xbar Δ m a₀ t‖ ^ 2 +
          ‖ablciX X f f' xbar Δ m a₀ t - xhat‖ ^ 2 ≤ ‖xhat - xbar‖ ^ 2) ∧
      descentSlowness X f (ablciAgg X f f' xbar Δ m a₀ t) xbar Δ ^ 2 =
        ENNReal.ofReal (‖ablciX X f f' xbar Δ m a₀ t - xbar‖ ^ 2 / Δ ^ 2) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro hgen
    rcases t with _ | s
    · rw [ablciGenerated_zero] at hgen
      have hx0_X : ablciX X f f' xbar Δ m a₀ 0 ∈ X := by
        rw [ablciX_zero]
        exact (Optimization.metricProj_mem hgen (isClosed_affineSublevel hX_closed a₀ _)
          (convex_affineSublevel hX_conv a₀ _) xbar).1
      refine ⟨by simpa using ha₀, hx0_X, by simpa using hx0_X, by simpa using hx0_X,
        fun h ↦ by omega, fun xhat hxhat ↦ ?_, ?_⟩
      · rw [ablciAgg_zero] at hxhat; rw [ablciX_zero, norm_sub_rev xhat xbar]
        exact norm_sub_metricProj_sq_add_le hgen (isClosed_affineSublevel hX_closed a₀ _)
          (convex_affineSublevel hX_conv a₀ _) xbar hxhat
      · rw [ablciAgg_zero, ablciX_zero, descentSlowness_sq_eq_ofReal_div hX_closed hX_conv hgen hΔ,
          norm_sub_rev]
    · have hSlater : ∃ z ∈ X, ∀ idx,
          ablciCuts X f f' xbar Δ m a₀ (s + 1) idx z < f xbar - Δ := by
        have hnot := hgen.2; push Not at hnot; obtain ⟨z, hzX, hzlt⟩ := hnot
        exact ⟨z, hzX, (ablciMaxModel_lt_iff X f f' xbar Δ m a₀ (s + 1) z (f xbar - Δ)).mp hzlt⟩
      have hViol : ∃ idx, f xbar - Δ < ablciCuts X f f' xbar Δ m a₀ (s + 1) idx xbar := by
        rcases s with _ | u
        · by_cases ha0_gt : f xbar - Δ < a₀ xbar
          · refine ⟨none, ?_⟩; rw [ablciCuts_none]; simpa using ha0_gt
          · push Not at ha0_gt
            have hy0_eq : ablciY X f f' xbar Δ m a₀ 0 = xbar := by
              rw [ablciY_zero, ablciX_zero]
              exact Optimization.metricProj_eq_self ⟨hxbar, ha0_gt⟩
            refine ⟨some ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_⟩
            rw [ablciCuts_some, hy0_eq, linearModel_self]; linarith
        · have hprev := ih (u + 1) (Nat.lt_succ_self _)
            (ablciGenerated_mono (Nat.le_succ _) hgen)
          refine ⟨none, ?_⟩; rw [ablciCuts_none, Nat.add_sub_cancel]
          exact hprev.2.2.2.2.1 (by omega)
      have hcuts_min : ∀ idx, IsAffineMinorantOn X f
          (ablciCuts X f f' xbar Δ m a₀ (s + 1) idx) := fun idx ↦ by
        cases idx with
        | none =>
          rw [ablciCuts_none, Nat.add_sub_cancel]
          exact (ih s (Nat.lt_succ_self s) (ablciGenerated_mono (Nat.le_succ s) hgen)).1
        | some j =>
          rw [ablciCuts_some]; have hj_le : j.1 ≤ s := (Finset.mem_Icc.mp j.2).2
          exact isAffineMinorantOn_linearModel hf'
            (ih j.1 (Nat.lt_succ_of_le hj_le)
              (ablciGenerated_mono (hj_le.trans (Nat.le_succ s)) hgen)).2.2.2.1
      have hspec := slaterAggregate_spec hX_closed hX_conv hxbar (f xbar - Δ)
        (ablciCuts X f f' xbar Δ m a₀ (s + 1)) (ablciAgg X f f' xbar Δ m a₀ s) hSlater hViol
      have hds := descentSlowness_slaterAggregate_sq hX_closed hX_conv hxbar hΔ
        (ablciCuts X f f' xbar Δ m a₀ (s + 1)) (ablciAgg X f f' xbar Δ m a₀ s) hSlater hViol
      have hx_X : ablciX X f f' xbar Δ m a₀ (s + 1) ∈ X := by
        rw [ablciX_succ]; exact hspec.2.2.2.1.1
      have hybar_prev_X : ablciYbar X f f' xbar Δ m a₀ s ∈ X :=
        (ih s (Nat.lt_succ_self s) (ablciGenerated_mono (Nat.le_succ s) hgen)).2.2.1
      have hybar_X : ablciYbar X f f' xbar Δ m a₀ (s + 1) ∈ X := by
        rw [ablciYbar_succ]
        exact hX_conv hx_X hybar_prev_X (ablciAlpha_nonneg _)
          (sub_nonneg.mpr (ablciAlpha_le_one (by omega))) (by ring)
      have hy_X : ablciY X f f' xbar Δ m a₀ (s + 1) ∈ X := by
        rw [ablciY_succ]
        exact hX_conv hx_X hybar_X (ablciAlpha_nonneg _)
          (sub_nonneg.mpr (ablciAlpha_le_one (by omega))) (by ring)
      refine ⟨?_, hx_X, hybar_X, hy_X, fun _ ↦ ?_, fun xhat hxhat ↦ ?_, ?_⟩
      · rw [ablciAgg_succ]; exact hspec.2.2.2.2.2.2.2.2.2.2 f hcuts_min
      · rw [ablciAgg_succ]; exact hspec.2.2.2.2.2.2.2.1
      · rw [ablciAgg_succ] at hxhat; rw [ablciX_succ, norm_sub_rev xhat xbar]
        exact hspec.2.2.2.2.2.2.2.2.2.1 xhat hxhat
      · rw [ablciAgg_succ, ablciX_succ, norm_sub_rev]; exact hds

/-- Feasibility and affine-minorant invariance of every generated `A-BLCI` iterate. -/
theorem ablci_generated_invariants {X : Set E} {f : E → ℝ} {f' : E → E} {xbar : E} {μ Δ : ℝ}
    {m : ℕ} {a₀ : E →ᴬ[ℝ] ℝ} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hf' : IsSubgradOracleOn X f f') (hxbar : xbar ∈ X) (hΔ : 0 < Δ) (hm : 1 ≤ m)
    (ha₀ : IsAffineMinorantOn X f a₀) {t : ℕ}
    (hgen : ablciGenerated X f f' xbar μ Δ m a₀ t) :
    IsAffineMinorantOn X f (ablciAgg X f f' xbar Δ m a₀ t) ∧
      ablciX X f f' xbar Δ m a₀ t ∈ X ∧
      ablciYbar X f f' xbar Δ m a₀ t ∈ X ∧
      ablciY X f f' xbar Δ m a₀ t ∈ X := by
  have hc := ablci_iter_core hX_closed hX_conv hf' hxbar hΔ hm ha₀ t hgen
  exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩

/-- Projection three-point inequality for every generated `A-BLCI` aggregate `a^{(t)}`:
for all `xhat ∈ {x ∈ X | a^{(t)} x ≤ f xbar - Δ}`,
`‖xbar - x_t‖ ^ 2 + ‖x_t - xhat‖ ^ 2 ≤ ‖xhat - xbar‖ ^ 2`. -/
theorem ablci_three_point {X : Set E} {f : E → ℝ} {f' : E → E} {xbar : E} {μ Δ : ℝ} {m : ℕ}
    {a₀ : E →ᴬ[ℝ] ℝ} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hf' : IsSubgradOracleOn X f f') (hxbar : xbar ∈ X) (hΔ : 0 < Δ) (hm : 1 ≤ m)
    (ha₀ : IsAffineMinorantOn X f a₀) {t : ℕ}
    (hgen : ablciGenerated X f f' xbar μ Δ m a₀ t)
    {xhat : E} (hxhat : xhat ∈ {x ∈ X | ablciAgg X f f' xbar Δ m a₀ t x ≤ f xbar - Δ}) :
    ‖xbar - ablciX X f f' xbar Δ m a₀ t‖ ^ 2 +
      ‖ablciX X f f' xbar Δ m a₀ t - xhat‖ ^ 2 ≤ ‖xhat - xbar‖ ^ 2 :=
  (ablci_iter_core hX_closed hX_conv hf' hxbar hΔ hm ha₀ t hgen).2.2.2.2.2.1 xhat hxhat

private lemma ablciX_succ_mem_cuts {X : Set E} {f : E → ℝ} {f' : E → E} {xbar : E} {μ Δ : ℝ}
    {m : ℕ} {a₀ : E →ᴬ[ℝ] ℝ} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) {s : ℕ}
    (hgen : ablciGenerated X f f' xbar μ Δ m a₀ (s + 1)) :
    ablciX X f f' xbar Δ m a₀ (s + 1) ∈
      {x ∈ X | ∀ idx, ablciCuts X f f' xbar Δ m a₀ (s + 1) idx x ≤ f xbar - Δ} := by
  have hnot := hgen.2; push Not at hnot; obtain ⟨z, hzX, hzlt⟩ := hnot
  have hF_ne : {x ∈ X | ∀ idx,
      ablciCuts X f f' xbar Δ m a₀ (s + 1) idx x ≤ f xbar - Δ}.Nonempty :=
    ⟨z, hzX, fun idx ↦ ((ablciMaxModel_lt_iff X f f' xbar Δ m a₀ (s + 1) z _).mp hzlt idx).le⟩
  have hF_closed : IsClosed
      {x ∈ X | ∀ idx, ablciCuts X f f' xbar Δ m a₀ (s + 1) idx x ≤ f xbar - Δ} := by
    rw [show {x ∈ X | ∀ idx, ablciCuts X f f' xbar Δ m a₀ (s + 1) idx x ≤ f xbar - Δ} =
        X ∩ ⋂ idx, {x : E | ablciCuts X f f' xbar Δ m a₀ (s + 1) idx x ≤ f xbar - Δ} by
      ext x; simp]
    exact hX_closed.inter (isClosed_iInter fun idx ↦
      isClosed_le (ablciCuts X f f' xbar Δ m a₀ (s + 1) idx).continuous continuous_const)
  have hF_conv : Convex ℝ
      {x ∈ X | ∀ idx, ablciCuts X f f' xbar Δ m a₀ (s + 1) idx x ≤ f xbar - Δ} :=
    fun x hx y hy a b ha hb hab ↦ ⟨hX_conv hx.1 hy.1 ha hb hab, fun idx ↦
      (convex_affineSublevel hX_conv (ablciCuts X f f' xbar Δ m a₀ (s + 1) idx) _
        ⟨hx.1, hx.2 idx⟩ ⟨hy.1, hy.2 idx⟩ ha hb hab).2⟩
  rw [ablciX_succ]
  exact Optimization.metricProj_mem hF_ne hF_closed hF_conv xbar

/-- Consecutive-iterate Pythagorean step inequality for `A-BLCI`: whenever `x_{t + 1}` is
generated (including `t = 0`), `‖x_{t + 1} - x_t‖ ^ 2 + ‖x_t - xbar‖ ^ 2 ≤ ‖x_{t + 1} - xbar‖ ^ 2`.
-/
theorem ablci_three_point_step {X : Set E} {f : E → ℝ} {f' : E → E} {xbar : E} {μ Δ : ℝ}
    {m : ℕ} {a₀ : E →ᴬ[ℝ] ℝ} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hf' : IsSubgradOracleOn X f f') (hxbar : xbar ∈ X) (hΔ : 0 < Δ) (hm : 1 ≤ m)
    (ha₀ : IsAffineMinorantOn X f a₀) {t : ℕ}
    (hgen : ablciGenerated X f f' xbar μ Δ m a₀ (t + 1)) :
    ‖ablciX X f f' xbar Δ m a₀ (t + 1) - ablciX X f f' xbar Δ m a₀ t‖ ^ 2 +
      ‖ablciX X f f' xbar Δ m a₀ t - xbar‖ ^ 2 ≤
      ‖ablciX X f f' xbar Δ m a₀ (t + 1) - xbar‖ ^ 2 := by
  have hx_mem := ablciX_succ_mem_cuts hX_closed hX_conv hgen
  have hx_none := hx_mem.2 none; rw [ablciCuts_none, Nat.add_sub_cancel] at hx_none
  have h3 := ablci_three_point hX_closed hX_conv hf' hxbar hΔ hm ha₀
    (ablciGenerated_mono (Nat.le_succ t) hgen) ⟨hx_mem.1, hx_none⟩
  rw [norm_sub_rev xbar (ablciX X f f' xbar Δ m a₀ t),
    norm_sub_rev (ablciX X f f' xbar Δ m a₀ t) (ablciX X f f' xbar Δ m a₀ (t + 1))] at h3
  linarith

private lemma norm_ablciX_telescoping {X : Set E} {f : E → ℝ} {f' : E → E} {xbar : E} {μ Δ : ℝ}
    {m : ℕ} {a₀ : E →ᴬ[ℝ] ℝ} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hf' : IsSubgradOracleOn X f f') (hxbar : xbar ∈ X) (hΔ : 0 < Δ) (hm : 1 ≤ m)
    (ha₀ : IsAffineMinorantOn X f a₀) :
    ∀ t, ablciGenerated X f f' xbar μ Δ m a₀ t →
      ‖ablciX X f f' xbar Δ m a₀ 0 - xbar‖ ^ 2 +
        ∑ j ∈ Finset.Icc 1 t,
          ‖ablciX X f f' xbar Δ m a₀ j - ablciX X f f' xbar Δ m a₀ (j - 1)‖ ^ 2 ≤
        ‖ablciX X f f' xbar Δ m a₀ t - xbar‖ ^ 2 := by
  intro t; induction t with
  | zero => intro _; simp
  | succ s ih =>
    intro hgen
    have ih' := ih (ablciGenerated_mono (Nat.le_succ s) hgen)
    have hstep := ablci_three_point_step hX_closed hX_conv hf' hxbar hΔ hm ha₀ hgen
    rw [Finset.sum_Icc_succ_top (by omega), Nat.add_sub_cancel]; linarith

private lemma ablci_slowness_progress_of_not_exits {X : Set E} {f : E → ℝ} {f' : E → E}
    {xbar : E} {ρ Mρ μ Δ : ℝ} {m : ℕ} {a₀ : E →ᴬ[ℝ] ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hSmooth : IsHolderSmoothOracleOn ρ Mρ f f' X) (hxbar : xbar ∈ X)
    (hΔ : 0 < Δ) (hm : 1 ≤ m) (ha₀ : IsAffineMinorantOn X f a₀) {t : ℕ}
    (hnot : ∀ r ≤ t, ¬ ablciExitsAt X f f' xbar μ Δ m a₀ r) :
    descentSlowness X f a₀ xbar Δ ^ 2 +
      ENNReal.ofReal
        ((1 / 100 : ℝ) * ((t : ℝ) ^ (1 + 3 * ρ) / (Mρ ^ 2 * Δ ^ (2 * ρ))) ^ (1 / (1 + ρ))) ≤
      descentSlowness X f (ablciAgg X f f' xbar Δ m a₀ t) xbar Δ ^ 2 := by
  obtain ⟨hρ0, hρ1, hMρ, hf', hcurv⟩ := isHolderSmoothOracleOn_iff.mp hSmooth
  have h1ρ : 0 < 1 + ρ := by linarith
  have h13ρ : 0 < 1 + 3 * ρ := by linarith
  rcases eq_or_ne t 0 with rfl | ht_ne
  · rw [Nat.cast_zero, Real.zero_rpow h13ρ.ne', zero_div,
      Real.zero_rpow (by positivity : (1 / (1 + ρ)) ≠ 0), mul_zero, ENNReal.ofReal_zero,
      add_zero, ablciAgg_zero]
  have ht : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht_ne
  have hgen_t : ablciGenerated X f f' xbar μ Δ m a₀ t := ablciGenerated_of_forall_not_exits hnot
  set ℓ : ℝ := f xbar - Δ
  let g : ℕ → ℝ := fun j ↦ f (ablciYbar X f f' xbar Δ m a₀ j) - ℓ
  let d : ℕ → ℝ := fun j ↦ ‖ablciX X f f' xbar Δ m a₀ j - ablciX X f f' xbar Δ m a₀ (j - 1)‖
  have hrec : ∀ j ∈ Finset.Icc 1 t,
      g j ≤ (1 - ablciAlpha j) * g (j - 1) +
        (Mρ / (1 + ρ)) * ablciAlpha j ^ (1 + ρ) * d j ^ (1 + ρ) := by
    intro j hj; obtain ⟨hj1, hjt⟩ := Finset.mem_Icc.mp hj
    have hgen_j := ablciGenerated_mono hjt hgen_t
    have hgen_jm1 := ablciGenerated_mono ((Nat.sub_le j 1).trans hjt) hgen_t
    have hinv_j := ablci_generated_invariants hX_closed hX_conv hf' hxbar hΔ hm ha₀ hgen_j
    have hinv_jm1 := ablci_generated_invariants hX_closed hX_conv hf' hxbar hΔ hm ha₀ hgen_jm1
    have hup := hcurv (ablciY X f f' xbar Δ m a₀ (j - 1)) hinv_jm1.2.2.2
      (ablciYbar X f f' xbar Δ m a₀ j) hinv_j.2.2.1
    have hrpow_diff :
        ‖ablciYbar X f f' xbar Δ m a₀ j - ablciY X f f' xbar Δ m a₀ (j - 1)‖ ^ (1 + ρ) =
          ablciAlpha j ^ (1 + ρ) * d j ^ (1 + ρ) := by
      rw [ablci_ybar_sub_y_pred X f f' xbar Δ m a₀ hj1, norm_smul,
        Real.norm_of_nonneg (ablciAlpha_nonneg j),
        Real.mul_rpow (ablciAlpha_nonneg j) (norm_nonneg _)]
    obtain ⟨s, rfl⟩ : ∃ s, j = s + 1 := ⟨j - 1, (Nat.sub_add_cancel hj1).symm⟩
    simp only [Nat.add_sub_cancel] at hup hrpow_diff hinv_jm1 ⊢
    have hline : ablciYbar X f f' xbar Δ m a₀ (s + 1) =
        AffineMap.lineMap (ablciYbar X f f' xbar Δ m a₀ s)
          (ablciX X f f' xbar Δ m a₀ (s + 1)) (ablciAlpha (s + 1)) := by
      rw [ablciYbar_succ, AffineMap.lineMap_apply_module, add_comm]
    have haff : linearModel f f' (ablciY X f f' xbar Δ m a₀ s)
        (ablciYbar X f f' xbar Δ m a₀ (s + 1)) =
        (1 - ablciAlpha (s + 1)) * linearModel f f' (ablciY X f f' xbar Δ m a₀ s)
          (ablciYbar X f f' xbar Δ m a₀ s) +
        ablciAlpha (s + 1) * linearModel f f' (ablciY X f f' xbar Δ m a₀ s)
          (ablciX X f f' xbar Δ m a₀ (s + 1)) := by
      rw [hline, ContinuousAffineMap.apply_lineMap, AffineMap.lineMap_apply_module,
        smul_eq_mul, smul_eq_mul]
    have hcut_ybar := isAffineMinorantOn_linearModel hf' hinv_jm1.2.2.2 _ hinv_jm1.2.2.1
    have hs_mem : s ∈ Finset.Icc ((s + 1) - m) ((s + 1) - 1) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hcut_x : linearModel f f' (ablciY X f f' xbar Δ m a₀ s)
        (ablciX X f f' xbar Δ m a₀ (s + 1)) ≤ ℓ := by
      have h := (ablciX_succ_mem_cuts hX_closed hX_conv hgen_j).2 (some ⟨s, hs_mem⟩)
      rwa [ablciCuts_some] at h
    have hlin_bound : linearModel f f' (ablciY X f f' xbar Δ m a₀ s)
        (ablciYbar X f f' xbar Δ m a₀ (s + 1)) - ℓ ≤
        (1 - ablciAlpha (s + 1)) * (f (ablciYbar X f f' xbar Δ m a₀ s) - ℓ) := by
      have h1mα_nn : 0 ≤ 1 - ablciAlpha (s + 1) :=
        sub_nonneg.mpr (ablciAlpha_le_one (by omega))
      rw [haff]
      nlinarith [mul_le_mul_of_nonneg_left hcut_ybar h1mα_nn,
        mul_le_mul_of_nonneg_left hcut_x (ablciAlpha_nonneg (s + 1))]
    rw [hrpow_diff] at hup; dsimp [g, d] at hup ⊢; linarith
  have homega := ablciOmega_mul_le_sum_Icc hrec
  have hnot_imp : ¬ f (ablciYbar X f f' xbar Δ m a₀ t) < f xbar - 4 * Δ / 5 := by
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
    have hs := hnot (s + 1) le_rfl; rw [ablciExitsAt_succ] at hs
    exact fun h ↦ hs (Or.inr (Or.inr h))
  push Not at hnot_imp
  have hlhs_lb : (t : ℝ) ^ 2 * Δ / 10 ≤ ablciOmega t * g t := by
    calc (t : ℝ) ^ 2 * Δ / 10
      _ = ((t : ℝ) ^ 2 / 2) * (Δ / 5) := by ring
      _ ≤ ablciOmega t * g t := mul_le_mul (half_sq_le_ablciOmega t) (by dsimp [g, ℓ]; linarith)
          (by positivity) (ablciOmega_nonneg t)
  set S : ℝ := ∑ j ∈ Finset.Icc 1 t, d j ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hd_nn : ∀ j ∈ Finset.Icc 1 t, 0 ≤ d j := fun _ _ ↦ norm_nonneg _
  have hsum_step : ∑ j ∈ Finset.Icc 1 t, ablciOmega j * ablciAlpha j ^ (1 + ρ) * d j ^ (1 + ρ) ≤
      2 ^ ρ * (S ^ ((1 + ρ) / 2) * (t : ℝ) ^ (3 * (1 - ρ) / 2)) := by
    calc ∑ j ∈ Finset.Icc 1 t, ablciOmega j * ablciAlpha j ^ (1 + ρ) * d j ^ (1 + ρ)
      _ ≤ ∑ j ∈ Finset.Icc 1 t, (2 ^ ρ * (j : ℝ) ^ (1 - ρ)) * d j ^ (1 + ρ) :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right
          (ablciOmega_mul_alpha_rpow_le hρ0 (Finset.mem_Icc.mp hj).1)
          (Real.rpow_nonneg (hd_nn j hj) _)
      _ = 2 ^ ρ * ∑ j ∈ Finset.Icc 1 t, (j : ℝ) ^ (1 - ρ) * d j ^ (1 + ρ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 2 ^ ρ * (S ^ ((1 + ρ) / 2) * (t : ℝ) ^ (3 * (1 - ρ) / 2)) :=
        mul_le_mul_of_nonneg_left (sum_Icc_rpow_mul_rpow_le hρ0 hρ1 hd_nn) (by positivity)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hmain_rew : (t : ℝ) ^ 2 * Δ / 10 ≤
      S ^ ((1 + ρ) / 2) * ((Mρ / (1 + ρ)) * 2 ^ ρ * (t : ℝ) ^ (3 * (1 - ρ) / 2)) := by
    have h1 := hlhs_lb.trans (homega.trans (mul_le_mul_of_nonneg_left hsum_step (by positivity)))
    linarith
  have hS_half : ((1 + ρ) / (5 * 2 ^ (ρ + 1))) *
      ((Δ / Mρ) * (t : ℝ) ^ ((1 + 3 * ρ) / 2)) ≤ S ^ ((1 + ρ) / 2) := by
    have hpos_fac : 0 < (Mρ / (1 + ρ)) * 2 ^ ρ * (t : ℝ) ^ (3 * (1 - ρ) / 2) := by positivity
    rw [← div_le_iff₀ hpos_fac] at hmain_rew
    refine le_trans ?_ hmain_rew
    have h2 : 10 * (2 : ℝ) ^ ρ = 5 * (2 : ℝ) ^ (ρ + 1) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
    have htr : (t : ℝ) ^ 2 / (t : ℝ) ^ (3 * (1 - ρ) / 2) = (t : ℝ) ^ ((1 + 3 * ρ) / 2) := by
      rw [← Real.rpow_natCast (t : ℝ) 2, ← Real.rpow_sub ht_pos]; congr 1; push_cast; ring
    rw [← h2, ← htr]; apply le_of_eq; field_simp
  have hS_lb : (1 / 100 : ℝ) *
      ((t : ℝ) ^ (1 + 3 * ρ) * Δ ^ 2 / Mρ ^ 2) ^ (1 / (1 + ρ)) ≤ S := by
    have hr := Real.rpow_le_rpow (by positivity) hS_half (by positivity : 0 ≤ 2 / (1 + ρ))
    rw [← Real.rpow_mul hS_nn, show (1 + ρ) / 2 * (2 / (1 + ρ)) = 1 by field_simp,
      Real.rpow_one, Real.mul_rpow (by positivity) (by positivity)] at hr
    have hrhs : ((Δ / Mρ) * (t : ℝ) ^ ((1 + 3 * ρ) / 2)) ^ (2 / (1 + ρ)) =
        ((t : ℝ) ^ (1 + 3 * ρ) * Δ ^ 2 / Mρ ^ 2) ^ (1 / (1 + ρ)) := by
      rw [show 2 / (1 + ρ) = (2 : ℝ) * (1 / (1 + ρ)) by ring, Real.rpow_mul (by positivity),
        Real.rpow_two, mul_pow, ← Real.rpow_natCast ((t : ℝ) ^ ((1 + 3 * ρ) / 2)) 2,
        ← Real.rpow_mul ht_pos.le,
        show (1 + 3 * ρ) / 2 * (2 : ℕ) = 1 + 3 * ρ by push_cast; ring]
      congr 1; ring
    rw [hrhs] at hr
    exact le_trans
      (mul_le_mul_of_nonneg_right (one_hundredth_le_holderConst hρ0) (by positivity)) hr
  have hdiv_delta : ((t : ℝ) ^ (1 + 3 * ρ) * Δ ^ 2 / Mρ ^ 2) ^ (1 / (1 + ρ)) / Δ ^ 2 =
      ((t : ℝ) ^ (1 + 3 * ρ) / (Mρ ^ 2 * Δ ^ (2 * ρ))) ^ (1 / (1 + ρ)) := by
    have hΔ2 : Δ ^ 2 = (Δ ^ (2 * (1 + ρ))) ^ (1 / (1 + ρ)) := by
      rw [← Real.rpow_mul hΔ.le, show 2 * (1 + ρ) * (1 / (1 + ρ)) = 2 by field_simp,
        Real.rpow_two]
    nth_rw 2 [hΔ2]
    rw [← Real.div_rpow (by positivity) (by positivity),
      show 2 * (1 + ρ) = (2 : ℝ) + 2 * ρ by ring, Real.rpow_add hΔ, Real.rpow_two]
    congr 1; field_simp
  have htel := div_le_div_of_nonneg_right
    (norm_ablciX_telescoping hX_closed hX_conv hf' hxbar hΔ hm ha₀ t hgen_t) (sq_nonneg Δ)
  have hS_div := div_le_div_of_nonneg_right hS_lb (sq_nonneg Δ)
  rw [add_div] at htel; rw [mul_div_assoc, hdiv_delta] at hS_div
  have hds0 := (ablci_iter_core hX_closed hX_conv hf' hxbar hΔ hm ha₀ 0
    (ablciGenerated_mono (Nat.zero_le t) hgen_t)).2.2.2.2.2.2
  have hdst := (ablci_iter_core hX_closed hX_conv hf' hxbar hΔ hm ha₀ t hgen_t).2.2.2.2.2.2
  rw [ablciAgg_zero] at hds0
  rw [hds0, hdst, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma nonterminal_pred_lt_two_hundred_scale {ρ Mρ μ Δ : ℝ} {k : ℕ}
    (hρ0 : 0 ≤ ρ) (hMρ : 0 < Mρ) (hμ : 0 < μ) (hΔ : 0 < Δ)
    (hlt : (1 / 100 : ℝ) * ((k : ℝ) ^ (1 + 3 * ρ) / (Mρ ^ 2 * Δ ^ (2 * ρ))) ^ (1 / (1 + ρ)) <
      2 / (μ * Δ)) :
    (k : ℝ) < 200 * holderComplexityScale ρ Mρ μ Δ := by
  have h1ρ : 0 < 1 + ρ := by linarith
  have h13ρ : 0 < 1 + 3 * ρ := by linarith
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [Nat.cast_zero]; exact mul_pos (by norm_num) (holderComplexityScale_pos hMρ hμ hΔ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
  have h200 : ((k : ℝ) ^ (1 + 3 * ρ) / (Mρ ^ 2 * Δ ^ (2 * ρ))) ^ (1 / (1 + ρ)) <
      200 / (μ * Δ) := by
    have : 200 / (μ * Δ) = 100 * (2 / (μ * Δ)) := by ring
    linarith
  have hmul : (k : ℝ) ^ (1 + 3 * ρ) <
      (200 / (μ * Δ)) ^ (1 + ρ) * (Mρ ^ 2 * Δ ^ (2 * ρ)) := by
    have h1 := Real.rpow_lt_rpow (by positivity) h200 h1ρ
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1ρ.ne', Real.rpow_one] at h1
    exact (div_lt_iff₀ (by positivity)).mp h1
  have hrhs_eq : (200 / (μ * Δ)) ^ (1 + ρ) * (Mρ ^ 2 * Δ ^ (2 * ρ)) =
      (200 : ℝ) ^ (1 + ρ) * (Mρ ^ 2 / (μ ^ (1 + ρ) * Δ ^ (1 - ρ))) := by
    rw [Real.div_rpow (by norm_num) (by positivity), Real.mul_rpow hμ.le hΔ.le]
    have hΔ_pow : Δ ^ (2 * ρ) / Δ ^ (1 + ρ) = 1 / Δ ^ (1 - ρ) := by
      rw [← Real.rpow_sub hΔ, show 2 * ρ - (1 + ρ) = -(1 - ρ) by ring, Real.rpow_neg hΔ.le,
        one_div]
    calc (200 : ℝ) ^ (1 + ρ) / (μ ^ (1 + ρ) * Δ ^ (1 + ρ)) * (Mρ ^ 2 * Δ ^ (2 * ρ))
      _ = (200 : ℝ) ^ (1 + ρ) * (Mρ ^ 2 / μ ^ (1 + ρ) * (Δ ^ (2 * ρ) / Δ ^ (1 + ρ))) := by ring
      _ = (200 : ℝ) ^ (1 + ρ) * (Mρ ^ 2 / (μ ^ (1 + ρ) * Δ ^ (1 - ρ))) := by rw [hΔ_pow]; ring
  rw [hrhs_eq] at hmul
  have hmul2 : (k : ℝ) ^ (1 + 3 * ρ) <
      (200 : ℝ) ^ (1 + 3 * ρ) * (Mρ ^ 2 / (μ ^ (1 + ρ) * Δ ^ (1 - ρ))) :=
    lt_of_lt_of_le hmul (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity))
  have hr2 := Real.rpow_lt_rpow (by positivity) hmul2 (by positivity : 0 < 1 / (1 + 3 * ρ))
  rwa [← Real.rpow_mul hk_pos.le, mul_one_div_cancel h13ρ.ne', Real.rpow_one,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
    mul_one_div_cancel h13ρ.ne', Real.rpow_one, ← holderComplexityScale_def] at hr2

/-- Termination of `A-BLCI` under `(ρ, Mρ)`-Hölder smoothness and positive `(μ, Δ)`: there exists
a finite iteration `t` at which `ablciExitsAt` holds. -/
theorem ablci_terminates {X : Set E} {f : E → ℝ} {f' : E → E} {xbar : E} {ρ Mρ μ Δ : ℝ}
    {m : ℕ} {a₀ : E →ᴬ[ℝ] ℝ} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hSmooth : IsHolderSmoothOracleOn ρ Mρ f f' X) (hxbar : xbar ∈ X)
    (hμ : 0 < μ) (hΔ : 0 < Δ) (hm : 1 ≤ m) (ha₀ : IsAffineMinorantOn X f a₀) :
    ∃ t, ablciExitsAt X f f' xbar μ Δ m a₀ t := by
  by_contra hno; push Not at hno
  obtain ⟨hρ0, _, hMρ, hf', _⟩ := isHolderSmoothOracleOn_iff.mp hSmooth
  let k : ℕ := ⌊200 * holderComplexityScale ρ Mρ μ Δ⌋₊ + 1
  have hprog := ablci_slowness_progress_of_not_exits hX_closed hX_conv hSmooth hxbar hΔ hm ha₀
    (t := k) (fun r _ ↦ hno r)
  have hgen_succ := ablciGenerated_of_forall_not_exits (t := k + 1) (fun r _ ↦ hno r)
  have hstep := ablci_three_point_step hX_closed hX_conv hf' hxbar hΔ hm ha₀ hgen_succ
  have hds_k := (ablci_iter_core hX_closed hX_conv hf' hxbar hΔ hm ha₀ k
    (ablciGenerated_mono (Nat.le_succ k) hgen_succ)).2.2.2.2.2.2
  have hds_succ := (ablci_iter_core hX_closed hX_conv hf' hxbar hΔ hm ha₀ (k + 1)
    hgen_succ).2.2.2.2.2.2
  have hnot_slow : ‖ablciX X f f' xbar Δ m a₀ (k + 1) - xbar‖ ^ 2 / Δ ^ 2 < 2 / (μ * Δ) := by
    have hs := hno (k + 1); rw [ablciExitsAt_succ] at hs
    have hle : ¬ 2 / (μ * Δ) ≤ ‖ablciX X f f' xbar Δ m a₀ (k + 1) - xbar‖ ^ 2 / Δ ^ 2 :=
      fun h ↦ hs (Or.inr (Or.inl h))
    linarith
  have hds_mono : descentSlowness X f (ablciAgg X f f' xbar Δ m a₀ k) xbar Δ ^ 2 ≤
      descentSlowness X f (ablciAgg X f f' xbar Δ m a₀ (k + 1)) xbar Δ ^ 2 := by
    rw [hds_k, hds_succ]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (by linarith [sq_nonneg (‖ablciX X f f' xbar Δ m a₀ (k + 1) - ablciX X f f' xbar Δ m a₀ k‖)])
      (sq_nonneg Δ))
  have hterm_le : ENNReal.ofReal
      ((1 / 100 : ℝ) * ((k : ℝ) ^ (1 + 3 * ρ) / (Mρ ^ 2 * Δ ^ (2 * ρ))) ^ (1 / (1 + ρ))) ≤
      ENNReal.ofReal (‖ablciX X f f' xbar Δ m a₀ (k + 1) - xbar‖ ^ 2 / Δ ^ 2) := by
    rw [← hds_succ]; exact le_trans le_add_self (hprog.trans hds_mono)
  have hk_lt := nonterminal_pred_lt_two_hundred_scale hρ0 hMρ hμ hΔ
    (lt_of_le_of_lt ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hterm_le) hnot_slow)
  have hk_gt : 200 * holderComplexityScale ρ Mρ μ Δ < (k : ℝ) := by
    dsimp [k]; push_cast; exact Nat.lt_floor_add_one _
  linarith

private lemma ablci_eq_at_find {X : Set E} {f : E → ℝ} {f' : E → E} {xbar : E} {ρ Mρ μ Δ : ℝ}
    {m : ℕ} {a₀ : E →ᴬ[ℝ] ℝ} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hSmooth : IsHolderSmoothOracleOn ρ Mρ f f' X) (hxbar : xbar ∈ X)
    (hμ : 0 < μ) (hΔ : 0 < Δ) (hm : 1 ≤ m) (ha₀ : IsAffineMinorantOn X f a₀) :
    let hex := ablci_terminates hX_closed hX_conv hSmooth hxbar hμ hΔ hm ha₀
    let t := @Nat.find (ablciExitsAt X f f' xbar μ Δ m a₀) (Classical.decPred _) hex
    ablci X f f' xbar μ Δ m a₀ = ablciAtIter X f f' xbar μ Δ m a₀ t ∧
      (ablci X f f' xbar μ Δ m a₀).termIter = t := by
  intro hex t
  have heq : ablci X f f' xbar μ Δ m a₀ = ablciAtIter X f f' xbar μ Δ m a₀ t := by
    rw [ablci_def, dite_eq_left hex]
  refine ⟨heq, ?_⟩
  rw [heq]; generalize t = n; rcases n with _ | s
  · rfl
  · classical dsimp only [ablciAtIter]; split_ifs <;> rfl

/-- Descent-slowness growth for every nonterminal inner iterate `t < (ablci ...).termIter`:
`s(a₀, xbar, Δ)^2 + (1 / 100) * (t^(1 + 3ρ) / (Mρ^2 * Δ^(2ρ)))^(1 / (1 + ρ)) ≤
s(a^{(t)}, xbar, Δ)^2`. -/
theorem ablci_slowness_progress {X : Set E} {f : E → ℝ} {f' : E → E} {xbar : E} {ρ Mρ μ Δ : ℝ}
    {m : ℕ} {a₀ : E →ᴬ[ℝ] ℝ} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hSmooth : IsHolderSmoothOracleOn ρ Mρ f f' X) (hxbar : xbar ∈ X)
    (hμ : 0 < μ) (hΔ : 0 < Δ) (hm : 1 ≤ m) (ha₀ : IsAffineMinorantOn X f a₀) {t : ℕ}
    (ht : t < (ablci X f f' xbar μ Δ m a₀).termIter) :
    descentSlowness X f a₀ xbar Δ ^ 2 +
      ENNReal.ofReal
        ((1 / 100 : ℝ) * ((t : ℝ) ^ (1 + 3 * ρ) / (Mρ ^ 2 * Δ ^ (2 * ρ))) ^ (1 / (1 + ρ))) ≤
      descentSlowness X f (ablciAgg X f f' xbar Δ m a₀ t) xbar Δ ^ 2 := by
  classical
  rw [(ablci_eq_at_find hX_closed hX_conv hSmooth hxbar hμ hΔ hm ha₀).2] at ht
  exact ablci_slowness_progress_of_not_exits hX_closed hX_conv hSmooth hxbar hΔ hm ha₀
    fun r hr ↦ @Nat.find_min _ (Classical.decPred _) _ _ (lt_of_le_of_lt hr ht)

/-- Every `A-BLCI` call preserves affine minorants (`IsAffineMinorantOn X f res.aPlus`) and
returns a feasible point `res.xPlus ∈ X`. -/
theorem ablci_output_minorant_and_mem {X : Set E} {f : E → ℝ} {f' : E → E} {xbar : E}
    {ρ Mρ μ Δ : ℝ} {m : ℕ} {a₀ : E →ᴬ[ℝ] ℝ} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hSmooth : IsHolderSmoothOracleOn ρ Mρ f f' X) (hxbar : xbar ∈ X)
    (hμ : 0 < μ) (hΔ : 0 < Δ) (hm : 1 ≤ m) (ha₀ : IsAffineMinorantOn X f a₀) :
    IsAffineMinorantOn X f (ablci X f f' xbar μ Δ m a₀).aPlus ∧
      (ablci X f f' xbar μ Δ m a₀).xPlus ∈ X := by
  classical
  obtain ⟨_, _, _, hf', _⟩ := isHolderSmoothOracleOn_iff.mp hSmooth
  let hex := ablci_terminates hX_closed hX_conv hSmooth hxbar hμ hΔ hm ha₀
  rw [(ablci_eq_at_find hX_closed hX_conv hSmooth hxbar hμ hΔ hm ha₀).1]
  set t := @Nat.find (ablciExitsAt X f f' xbar μ Δ m a₀) (Classical.decPred _) hex
  have hmin : ∀ r < t, ¬ ablciExitsAt X f f' xbar μ Δ m a₀ r :=
    fun r hr ↦ @Nat.find_min _ (Classical.decPred _) hex r hr
  rcases eq_or_ne t 0 with ht0 | ht_ne
  · rw [ht0]; exact ⟨ha₀, hxbar⟩
  · obtain ⟨s, hts⟩ : ∃ s, t = s + 1 :=
      ⟨t - 1, (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr ht_ne)).symm⟩
    rw [hts]; dsimp only [ablciAtIter]
    split_ifs with hpsi hslow
    · refine ⟨isAffineMinorantOn_const_of_forall_le fun x hx ↦ ?_, hxbar⟩
      set ψ := ablciMaxModel X f f' xbar Δ m a₀ (s + 1)
      have hgen_s : ablciGenerated X f f' xbar μ Δ m a₀ s :=
        ablciGenerated_of_forall_not_exits fun r hr ↦ hmin r (by omega)
      have hcuts_min : ∀ idx, IsAffineMinorantOn X f
          (ablciCuts X f f' xbar Δ m a₀ (s + 1) idx) := fun idx ↦ by
        cases idx with
        | none =>
          rw [ablciCuts_none, Nat.add_sub_cancel]
          exact (ablci_generated_invariants hX_closed hX_conv hf' hxbar hΔ hm ha₀ hgen_s).1
        | some j =>
          rw [ablciCuts_some]; have hj_le : j.1 ≤ s := (Finset.mem_Icc.mp j.2).2
          exact isAffineMinorantOn_linearModel hf'
            (ablci_generated_invariants hX_closed hX_conv hf' hxbar hΔ hm ha₀
              (ablciGenerated_mono hj_le hgen_s)).2.2.2
      have hbdd : BddBelow (ψ '' X) := ⟨f xbar - Δ, fun _ ⟨z, hz, h⟩ ↦ h ▸ hpsi z hz⟩
      exact (csInf_le hbdd ⟨x, hx, rfl⟩).trans
        ((ablciMaxModel_le_iff X f f' xbar Δ m a₀ (s + 1) x (f x)).mpr fun idx ↦
          hcuts_min idx x hx)
    · have hgen : ablciGenerated X f f' xbar μ Δ m a₀ (s + 1) :=
        ⟨fun r hr ↦ hmin r (by omega), hpsi⟩
      exact ⟨(ablci_generated_invariants hX_closed hX_conv hf' hxbar hΔ hm ha₀ hgen).1, hxbar⟩
    · have hgen : ablciGenerated X f f' xbar μ Δ m a₀ (s + 1) :=
        ⟨fun r hr ↦ hmin r (by omega), hpsi⟩
      have hinv := ablci_generated_invariants hX_closed hX_conv hf' hxbar hΔ hm ha₀ hgen
      exact ⟨hinv.1, hinv.2.2.1⟩

/-- Full specification of `A-BLCI` when returning `isCert = false`: `1 ≤ termIter`,
`xPlus = \bar y_{termIter} ∈ X`, `f xPlus < f xbar - 4 * Δ / 5`, `aPlus` is an affine minorant
with squared descent-slowness strictly below `2 / (μ * Δ)`, and `s(aPlus, xbar, Δ)^2` gains at
least the `(termIter - 1)` progress increment over `s(a₀, xbar, Δ)^2`. -/
theorem ablci_false_exit_progress {X : Set E} {f : E → ℝ} {f' : E → E} {xbar : E}
    {ρ Mρ μ Δ : ℝ} {m : ℕ} {a₀ : E →ᴬ[ℝ] ℝ} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hSmooth : IsHolderSmoothOracleOn ρ Mρ f f' X) (hxbar : xbar ∈ X)
    (hμ : 0 < μ) (hΔ : 0 < Δ) (hm : 1 ≤ m) (ha₀ : IsAffineMinorantOn X f a₀)
    (hfalse : (ablci X f f' xbar μ Δ m a₀).isCert = false) :
    let res := ablci X f f' xbar μ Δ m a₀
    1 ≤ res.termIter ∧ res.xPlus ∈ X ∧ f res.xPlus < f xbar - 4 * Δ / 5 ∧
      IsAffineMinorantOn X f res.aPlus ∧
      descentSlowness X f res.aPlus xbar Δ ^ 2 < ENNReal.ofReal (2 / (μ * Δ)) ∧
      descentSlowness X f a₀ xbar Δ ^ 2 +
        ENNReal.ofReal ((1 / 100 : ℝ) *
          (((res.termIter - 1 : ℕ) : ℝ) ^ (1 + 3 * ρ) / (Mρ ^ 2 * Δ ^ (2 * ρ))) ^
            (1 / (1 + ρ))) ≤
        descentSlowness X f res.aPlus xbar Δ ^ 2 ∧
      res.xPlus = ablciYbar X f f' xbar Δ m a₀ res.termIter ∧
      ablciGenerated X f f' xbar μ Δ m a₀ res.termIter := by
  classical
  intro res
  obtain ⟨_, _, _, hf', _⟩ := isHolderSmoothOracleOn_iff.mp hSmooth
  let hex := ablci_terminates hX_closed hX_conv hSmooth hxbar hμ hΔ hm ha₀
  obtain ⟨heq, _⟩ := ablci_eq_at_find hX_closed hX_conv hSmooth hxbar hμ hΔ hm ha₀
  set t := @Nat.find (ablciExitsAt X f f' xbar μ Δ m a₀) (Classical.decPred _) hex
  have hexit_t : ablciExitsAt X f f' xbar μ Δ m a₀ t :=
    @Nat.find_spec _ (Classical.decPred _) hex
  have hmin : ∀ r < t, ¬ ablciExitsAt X f f' xbar μ Δ m a₀ r :=
    fun r hr ↦ @Nat.find_min _ (Classical.decPred _) hex r hr
  have ht_ne : t ≠ 0 := fun ht0 ↦ by
    have : res.isCert = true := by dsimp [res]; rw [heq, ht0]; rfl
    rw [hfalse] at this; exact Bool.false_ne_true this
  obtain ⟨s, hts⟩ : ∃ s, t = s + 1 :=
    ⟨t - 1, (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr ht_ne)).symm⟩
  have hres_eq : res = ablciAtIter X f f' xbar μ Δ m a₀ (s + 1) := by dsimp [res]; rw [heq, hts]
  have hnot_psi : ¬ ∀ x ∈ X, f xbar - Δ ≤ ablciMaxModel X f f' xbar Δ m a₀ (s + 1) x := by
    intro hpsi
    have : res.isCert = true := by rw [hres_eq]; simp only [ablciAtIter, ite_eq_left hpsi]
    rw [hfalse] at this; exact Bool.false_ne_true this
  have hnot_slow : ¬ 2 / (μ * Δ) ≤ ‖ablciX X f f' xbar Δ m a₀ (s + 1) - xbar‖ ^ 2 / Δ ^ 2 := by
    intro hslow
    have : res.isCert = true := by
      rw [hres_eq]; simp only [ablciAtIter, ite_eq_right hnot_psi, ite_eq_left hslow]
    rw [hfalse] at this; exact Bool.false_ne_true this
  have hres_fields : res.aPlus = ablciAgg X f f' xbar Δ m a₀ (s + 1) ∧
      res.xPlus = ablciYbar X f f' xbar Δ m a₀ (s + 1) ∧ res.termIter = s + 1 := by
    rw [hres_eq]; dsimp only [ablciAtIter]; rw [ite_eq_right hnot_psi, ite_eq_right hnot_slow]
    exact ⟨rfl, rfl, rfl⟩
  rw [hts, ablciExitsAt_succ] at hexit_t
  have himp := hexit_t.resolve_left hnot_psi |>.resolve_left hnot_slow
  have hgen_succ : ablciGenerated X f f' xbar μ Δ m a₀ (s + 1) :=
    ⟨fun r hr ↦ hmin r (by omega), hnot_psi⟩
  have hcore_succ := ablci_iter_core hX_closed hX_conv hf' hxbar hΔ hm ha₀ (s + 1) hgen_succ
  have hcore_s := ablci_iter_core hX_closed hX_conv hf' hxbar hΔ hm ha₀ s
    (ablciGenerated_mono (Nat.le_succ s) hgen_succ)
  have hstep := ablci_three_point_step hX_closed hX_conv hf' hxbar hΔ hm ha₀ hgen_succ
  have hprog_s := ablci_slowness_progress_of_not_exits hX_closed hX_conv hSmooth hxbar hΔ hm ha₀
    (t := s) (fun r hr ↦ hmin r (by omega))
  have hds_mono : descentSlowness X f (ablciAgg X f f' xbar Δ m a₀ s) xbar Δ ^ 2 ≤
      descentSlowness X f (ablciAgg X f f' xbar Δ m a₀ (s + 1)) xbar Δ ^ 2 := by
    rw [hcore_s.2.2.2.2.2.2, hcore_succ.2.2.2.2.2.2]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (by linarith [sq_nonneg (‖ablciX X f f' xbar Δ m a₀ (s + 1) - ablciX X f f' xbar Δ m a₀ s‖)])
      (sq_nonneg Δ))
  rw [hres_fields.1, hres_fields.2.1, hres_fields.2.2, Nat.add_sub_cancel]
  refine ⟨by omega, hcore_succ.2.2.1, himp, hcore_succ.1, ?_, hprog_s.trans hds_mono, rfl,
    hgen_succ⟩
  rw [hcore_succ.2.2.2.2.2.2]
  exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (lt_of_not_ge hnot_slow)

/-- Pre-exit reference aggregate for any `A-BLCI` call with `2 ≤ termIter`: even when `A-BLCI`
exits with `isCert = true`, the last completed inner iterate `n = termIter - 1 ≥ 1` produces an
affine minorant `hRef` with squared descent-slowness strictly below `2 / (μ * Δ)` and at least the
`n`-step progress increment over `a₀`. -/
theorem ablci_pre_exit_progress {X : Set E} {f : E → ℝ} {f' : E → E} {xbar : E}
    {ρ Mρ μ Δ : ℝ} {m : ℕ} {a₀ : E →ᴬ[ℝ] ℝ} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hSmooth : IsHolderSmoothOracleOn ρ Mρ f f' X) (hxbar : xbar ∈ X)
    (hμ : 0 < μ) (hΔ : 0 < Δ) (hm : 1 ≤ m) (ha₀ : IsAffineMinorantOn X f a₀)
    (hterm2 : 2 ≤ (ablci X f f' xbar μ Δ m a₀).termIter) :
    let n := (ablci X f f' xbar μ Δ m a₀).termIter - 1
    ∃ hRef : E →ᴬ[ℝ] ℝ, IsAffineMinorantOn X f hRef ∧
      descentSlowness X f hRef xbar Δ ^ 2 < ENNReal.ofReal (2 / (μ * Δ)) ∧
      descentSlowness X f a₀ xbar Δ ^ 2 +
        ENNReal.ofReal ((1 / 100 : ℝ) *
          ((n : ℝ) ^ (1 + 3 * ρ) / (Mρ ^ 2 * Δ ^ (2 * ρ))) ^ (1 / (1 + ρ))) ≤
        descentSlowness X f hRef xbar Δ ^ 2 := by
  classical
  intro n
  obtain ⟨_, _, _, hf', _⟩ := isHolderSmoothOracleOn_iff.mp hSmooth
  let hex := ablci_terminates hX_closed hX_conv hSmooth hxbar hμ hΔ hm ha₀
  have hterm := (ablci_eq_at_find hX_closed hX_conv hSmooth hxbar hμ hΔ hm ha₀).2
  have hn_lt : n < @Nat.find (ablciExitsAt X f f' xbar μ Δ m a₀) (Classical.decPred _) hex := by
    dsimp [n]; omega
  have hnot : ∀ r ≤ n, ¬ ablciExitsAt X f f' xbar μ Δ m a₀ r :=
    fun r hr ↦ @Nat.find_min _ (Classical.decPred _) hex r (lt_of_le_of_lt hr hn_lt)
  have hcore_n := ablci_iter_core hX_closed hX_conv hf' hxbar hΔ hm ha₀ n
    (ablciGenerated_of_forall_not_exits hnot)
  obtain ⟨u, hun⟩ : ∃ u, n = u + 1 := ⟨n - 1, (Nat.sub_add_cancel (by dsimp [n]; omega)).symm⟩
  have hnot_n := hnot n le_rfl; rw [hun, ablciExitsAt_succ] at hnot_n
  have hnot_slow : ¬ 2 / (μ * Δ) ≤ ‖ablciX X f f' xbar Δ m a₀ n - xbar‖ ^ 2 / Δ ^ 2 := by
    rw [hun]; exact fun h ↦ hnot_n (Or.inr (Or.inl h))
  refine ⟨ablciAgg X f f' xbar Δ m a₀ n, hcore_n.1, ?_,
    ablci_slowness_progress_of_not_exits hX_closed hX_conv hSmooth hxbar hΔ hm ha₀ hnot⟩
  rw [hcore_n.2.2.2.2.2.2]
  exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (lt_of_not_ge hnot_slow)

/-- Oracle-evaluation complexity bound for a single `A-BLCI` call:
`((ablci X f f' xbar μ Δ m a₀).oracleCalls : ℝ) ≤ 400 * holderComplexityScale ρ Mρ μ Δ + 4`. -/
theorem ablci_oracleCalls_le {X : Set E} {f : E → ℝ} {f' : E → E} {xbar : E}
    {ρ Mρ μ Δ : ℝ} {m : ℕ} {a₀ : E →ᴬ[ℝ] ℝ} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hSmooth : IsHolderSmoothOracleOn ρ Mρ f f' X) (hxbar : xbar ∈ X)
    (hμ : 0 < μ) (hΔ : 0 < Δ) (hm : 1 ≤ m) (ha₀ : IsAffineMinorantOn X f a₀) :
    ((ablci X f f' xbar μ Δ m a₀).oracleCalls : ℝ) ≤
      400 * holderComplexityScale ρ Mρ μ Δ + 4 := by
  obtain ⟨hρ0, _, hMρ, _, _⟩ := isHolderSmoothOracleOn_iff.mp hSmooth
  have hQ_nn : 0 ≤ holderComplexityScale ρ Mρ μ Δ := holderComplexityScale_nonneg hμ.le hΔ.le
  set res := ablci X f f' xbar μ Δ m a₀
  have hwarm : res.oracleCalls ≤ 2 * (res.termIter - 1) + 2 :=
    ablci_oracleCalls_le_two_mul_pred_add_two X f f' xbar μ Δ m a₀
  rcases lt_or_ge res.termIter 2 with hlt2 | hge2
  · have hoc : res.oracleCalls ≤ 2 := by omega
    have hoc_r : (res.oracleCalls : ℝ) ≤ 2 := by exact_mod_cast hoc
    linarith
  · obtain ⟨hRef, _, hds_lt, hprog⟩ :=
      ablci_pre_exit_progress hX_closed hX_conv hSmooth hxbar hμ hΔ hm ha₀ hge2
    set n := res.termIter - 1
    have hterm_lt : ENNReal.ofReal ((1 / 100 : ℝ) *
        ((n : ℝ) ^ (1 + 3 * ρ) / (Mρ ^ 2 * Δ ^ (2 * ρ))) ^ (1 / (1 + ρ))) <
        ENNReal.ofReal (2 / (μ * Δ)) := lt_of_le_of_lt (le_trans le_add_self hprog) hds_lt
    have hn_lt := nonterminal_pred_lt_two_hundred_scale hρ0 hMρ hμ hΔ
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hterm_lt)
    have hoc_r : (res.oracleCalls : ℝ) ≤ 2 * (n : ℝ) + 2 := by exact_mod_cast hwarm
    linarith

/-- Soundness of the `true` certificate flag in `A-BLCI` under pointwise quadratic growth at
`xbar`: `(ablci ...).isCert = true` implies `IsCertifiedGap X f μStar xbar μ Δ`. -/
theorem ablci_isCertifiedGap_of_isCert {X : Set E} {f : E → ℝ} {f' : E → E} {xbar : E}
    {ρ Mρ μStar μ Δ : ℝ} {m : ℕ} {a₀ : E →ᴬ[ℝ] ℝ} (hX_closed : IsClosed X)
    (hX_conv : Convex ℝ X) (hXstar : (optSet X f).Nonempty)
    (hSmooth : IsHolderSmoothOracleOn ρ Mρ f f' X) (hxbar : xbar ∈ X)
    (hμStar : 0 < μStar) (hqg : HasPointwiseQG X f μStar xbar)
    (hμ : 0 < μ) (hΔ : 0 < Δ) (hm : 1 ≤ m) (ha₀ : IsAffineMinorantOn X f a₀)
    (hcert : (ablci X f f' xbar μ Δ m a₀).isCert = true) :
    IsCertifiedGap X f μStar xbar μ Δ := by
  classical
  obtain ⟨_, _, _, hf', _⟩ := isHolderSmoothOracleOn_iff.mp hSmooth
  let hex := ablci_terminates hX_closed hX_conv hSmooth hxbar hμ hΔ hm ha₀
  have heq := (ablci_eq_at_find hX_closed hX_conv hSmooth hxbar hμ hΔ hm ha₀).1
  set t := @Nat.find (ablciExitsAt X f f' xbar μ Δ m a₀) (Classical.decPred _) hex
  have hexit_t : ablciExitsAt X f f' xbar μ Δ m a₀ t :=
    @Nat.find_spec _ (Classical.decPred _) hex
  have hmin : ∀ r < t, ¬ ablciExitsAt X f f' xbar μ Δ m a₀ r :=
    fun r hr ↦ @Nat.find_min _ (Classical.decPred _) hex r hr
  have hout_min := (ablci_output_minorant_and_mem hX_closed hX_conv hSmooth hxbar hμ hΔ hm ha₀).1
  rcases eq_or_ne t 0 with ht0 | ht_ne
  · rw [ht0, ablciExitsAt_zero] at hexit_t
    have hlb : ∀ x ∈ X, f xbar - Δ ≤ a₀ x := fun x hx ↦ by
      by_contra hlt; push Not at hlt
      have hx_mem : x ∈ ({x ∈ X | a₀ x ≤ f xbar - Δ} : Set E) := ⟨hx, hlt.le⟩
      rw [hexit_t] at hx_mem; exact hx_mem
    exact (isCertifiedGap_of_forall_le_minorant hXstar ha₀ hlb).2
  · obtain ⟨s, hts⟩ : ∃ s, t = s + 1 :=
      ⟨t - 1, (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr ht_ne)).symm⟩
    rw [heq, hts] at hcert hout_min; dsimp only [ablciAtIter] at hcert hout_min
    split_ifs at hcert hout_min with hpsi hslow
    · have hlb : ∀ x ∈ X, f xbar - Δ ≤
          (ContinuousAffineMap.const ℝ E
            (sInf (ablciMaxModel X f f' xbar Δ m a₀ (s + 1) '' X))) x := fun _ _ ↦ by
        simp only [ContinuousAffineMap.coe_const, Function.const_apply]
        exact le_csInf ⟨_, xbar, hxbar, rfl⟩ fun _ ⟨z, hz, h⟩ ↦ h ▸ hpsi z hz
      exact (isCertifiedGap_of_forall_le_minorant hXstar hout_min hlb).2
    · have hgen : ablciGenerated X f f' xbar μ Δ m a₀ (s + 1) :=
        ⟨fun r hr ↦ hmin r (by omega), hpsi⟩
      have hds := (ablci_iter_core hX_closed hX_conv hf' hxbar hΔ hm ha₀ (s + 1)
        hgen).2.2.2.2.2.2
      exact (isWCertificate_iff.mpr ⟨hout_min, hds ▸ ENNReal.ofReal_le_ofReal hslow⟩).isCertifiedGap
        hXstar hX_conv hxbar hμStar hqg hμ hΔ

/-- Small-gap certification guarantee (growth-free): whenever `optSet X f` is nonempty and
`f xbar - optVal X f ≤ 4 * Δ / 5`, `A-BLCI` necessarily returns `isCert = true`. -/
theorem ablci_isCert_of_small_gap {X : Set E} {f : E → ℝ} {f' : E → E} {xbar : E}
    {ρ Mρ μ Δ : ℝ} {m : ℕ} {a₀ : E →ᴬ[ℝ] ℝ} (hX_closed : IsClosed X)
    (hX_conv : Convex ℝ X) (hXstar : (optSet X f).Nonempty)
    (hSmooth : IsHolderSmoothOracleOn ρ Mρ f f' X) (hxbar : xbar ∈ X)
    (hμ : 0 < μ) (hΔ : 0 < Δ) (hm : 1 ≤ m) (ha₀ : IsAffineMinorantOn X f a₀)
    (hgap : f xbar - optVal X f ≤ 4 * Δ / 5) :
    (ablci X f f' xbar μ Δ m a₀).isCert = true := by
  rcases hcert : (ablci X f f' xbar μ Δ m a₀).isCert with _ | _
  · have hf := ablci_false_exit_progress hX_closed hX_conv hSmooth hxbar hμ hΔ hm ha₀ hcert
    have hopt := optVal_le hXstar hf.2.1; linarith [hf.2.2.1]
  · rfl

/-- When `Δ = 0`, `f' xbar = 0`, and `a₀ = linearModel f f' xbar`, `A-BLCI` exits immediately at
step `1` on the lower-bound test with `isCert = true`, `oracleCalls = 1`, and `termIter = 1`. -/
theorem ablci_delta_zero_of_subgrad_zero {X : Set E} {f : E → ℝ} {f' : E → E} {xbar : E} {μ : ℝ}
    {m : ℕ} (hxbar : xbar ∈ X) (hg0 : f' xbar = 0) :
    let res := ablci X f f' xbar μ 0 m (linearModel f f' xbar)
    res.isCert = true ∧ res.oracleCalls = 1 ∧ res.termIter = 1 := by
  classical
  set a₀ := linearModel f f' xbar
  have ha₀_const : ∀ x, a₀ x = f xbar := fun x ↦ by
    dsimp [a₀]; rw [linearModel_apply, hg0, inner_zero_left, add_zero]
  have hnot0 : ¬ ablciExitsAt X f f' xbar μ 0 m a₀ 0 := by
    rw [ablciExitsAt_zero]
    exact Set.nonempty_iff_ne_empty.mp ⟨xbar, hxbar, by rw [ha₀_const, sub_zero]⟩
  have hpsi1 : ∀ x ∈ X, f xbar - 0 ≤ ablciMaxModel X f f' xbar 0 m a₀ 1 x := fun x _ ↦ by
    have hnone : ablciCuts X f f' xbar 0 m a₀ 1 none x ≤
        ablciMaxModel X f f' xbar 0 m a₀ 1 x :=
      Finset.le_sup' (fun idx ↦ ablciCuts X f f' xbar 0 m a₀ 1 idx x) (Finset.mem_univ none)
    rw [ablciCuts_none, Nat.sub_self, ablciAgg_zero, ha₀_const x] at hnone
    linarith
  have hex1 : ablciExitsAt X f f' xbar μ 0 m a₀ 1 := by
    rw [ablciExitsAt_succ]; exact .inl hpsi1
  have hex : ∃ t, ablciExitsAt X f f' xbar μ 0 m a₀ t := ⟨1, hex1⟩
  have hfind_eq1 : @Nat.find (ablciExitsAt X f f' xbar μ 0 m a₀) (Classical.decPred _) hex = 1 := by
    have hle1 := @Nat.find_min' _ (Classical.decPred _) hex 1 hex1
    have hspec := @Nat.find_spec _ (Classical.decPred _) hex
    have hne0 : @Nat.find (ablciExitsAt X f f' xbar μ 0 m a₀) (Classical.decPred _) hex ≠ 0 :=
      fun h0 ↦ hnot0 (h0 ▸ hspec)
    omega
  change let res := ablci X f f' xbar μ 0 m a₀; _
  have heq : ablci X f f' xbar μ 0 m a₀ = ablciAtIter X f f' xbar μ 0 m a₀ 1 := by
    rw [ablci_def, dite_eq_left hex, hfind_eq1]
  rw [heq]; dsimp only [ablciAtIter]; rw [ite_eq_left hpsi1]; exact ⟨rfl, rfl, rfl⟩

/-- Convenience wrapper for `ablci_oracleCalls_le`, `ablci_isCertifiedGap_of_isCert`, and
`ablci_isCert_of_small_gap` under subdifferential Hölder smoothness `IsHolderSmoothOn`. -/
theorem ablci_spec_of_isHolderSmoothOn {X : Set E} {f : E → ℝ} {f' : E → E} {xbar : E}
    {ρ Mρ μ Δ : ℝ} {m : ℕ} {a₀ : E →ᴬ[ℝ] ℝ} (hX_closed : IsClosed X)
    (hX_conv : Convex ℝ X) (hSmooth : IsHolderSmoothOn ρ Mρ f X)
    (hf' : ∀ x ∈ X, f' x ∈ Optimization.hilbertSubdiff f x) (hxbar : xbar ∈ X)
    (hμ : 0 < μ) (hΔ : 0 < Δ) (hm : 1 ≤ m) (ha₀ : IsAffineMinorantOn X f a₀) :
    let res := ablci X f f' xbar μ Δ m a₀
    IsAffineMinorantOn X f res.aPlus ∧ res.xPlus ∈ X ∧
      (res.oracleCalls : ℝ) ≤ 400 * holderComplexityScale ρ Mρ μ Δ + 4 ∧
      ((optSet X f).Nonempty → f xbar - optVal X f ≤ 4 * Δ / 5 → res.isCert = true) ∧
      (∀ {μStar : ℝ}, (optSet X f).Nonempty → 0 < μStar → HasPointwiseQG X f μStar xbar →
        res.isCert = true → IsCertifiedGap X f μStar xbar μ Δ) := by
  have hor := hSmooth.isHolderSmoothOracleOn hf'
  have hout := ablci_output_minorant_and_mem hX_closed hX_conv hor hxbar hμ hΔ hm ha₀
  refine ⟨hout.1, hout.2, ablci_oracleCalls_le hX_closed hX_conv hor hxbar hμ hΔ hm ha₀,
    fun hXstar hgap ↦ ablci_isCert_of_small_gap hX_closed hX_conv hXstar hor hxbar hμ hΔ hm ha₀
      hgap,
    fun hXstar hμStar hqg hcert ↦
      ablci_isCertifiedGap_of_isCert hX_closed hX_conv hXstar hor hxbar hμStar hqg hμ hΔ hm ha₀
        hcert⟩

/-- Two-pass accelerated safety check (`ablci_safe_two_pass`):
- Growth-free improvement & Fejér safety: if both calls return `false` and `optSet X f` is
  nonempty, then `res₂.xPlus ∈ X`, `f res₂.xPlus < f xbar - 3 * Δ / 5`, and
  `Metric.infDist res₂.xPlus (optSet X f) ≤ Metric.infDist xbar (optSet X f)`.
- Pointwise-QG certification: if either call returns `true`, `optSet X f` is nonempty,
  `0 < μStar`, and `HasPointwiseQG X f μStar xbar`, then `IsCertifiedGap X f μStar xbar μ Δ`. -/
theorem ablci_safe_two_pass {X : Set E} {f : E → ℝ} {f' : E → E} {xbar : E}
    {ρ Mρ μ Δ : ℝ} {m : ℕ} {a₀ : E →ᴬ[ℝ] ℝ} (hX_closed : IsClosed X)
    (hX_conv : Convex ℝ X) (hXstar : (optSet X f).Nonempty)
    (hSmooth : IsHolderSmoothOracleOn ρ Mρ f f' X) (hxbar : xbar ∈ X)
    (hμ : 0 < μ) (hΔ : 0 < Δ) (hm : 1 ≤ m) (ha₀ : IsAffineMinorantOn X f a₀) :
    let res₁ := ablci X f f' xbar μ Δ m a₀
    let res₂ := ablci X f f' xbar μ (4 * Δ / 5) m res₁.aPlus
    (res₁.isCert = false → res₂.isCert = false →
      res₂.xPlus ∈ X ∧ f res₂.xPlus < f xbar - 3 * Δ / 5 ∧
        Metric.infDist res₂.xPlus (optSet X f) ≤ Metric.infDist xbar (optSet X f)) ∧
    (∀ {μStar : ℝ}, 0 < μStar → HasPointwiseQG X f μStar xbar →
      (res₁.isCert = true ∨ res₂.isCert = true) →
        IsCertifiedGap X f μStar xbar μ Δ) := by
  intro res₁ res₂
  obtain ⟨_, _, _, hf', _⟩ := isHolderSmoothOracleOn_iff.mp hSmooth
  have ha₁ := (ablci_output_minorant_and_mem hX_closed hX_conv hSmooth hxbar hμ hΔ hm ha₀).1
  have hΔ₂ : 0 < 4 * Δ / 5 := by positivity
  refine ⟨fun hf₁ hf₂ ↦ ?_, fun {μStar} hμStar hqg htrue ↦ ?_⟩
  · have hp₁ := ablci_false_exit_progress hX_closed hX_conv hSmooth hxbar hμ hΔ hm ha₀ hf₁
    have hp₂ := ablci_false_exit_progress hX_closed hX_conv hSmooth hxbar hμ hΔ₂ hm ha₁ hf₂
    refine ⟨hp₂.2.1, by linarith [hp₂.2.2.1], ?_⟩
    rw [Metric.le_infDist hXstar]; intro xStar hxStar
    have hopt_lt : f xStar < f xbar - 4 * Δ / 5 := by
      rw [← optVal_eq_apply hxStar]; exact (optVal_le hXstar hp₁.2.1).trans_lt hp₁.2.2.1
    obtain ⟨hxPlus_eq, hgen_top⟩ := hp₂.2.2.2.2.2.2
    have hx_dist : ∀ j ≤ res₂.termIter,
        ‖ablciX X f f' xbar (4 * Δ / 5) m res₁.aPlus j - xStar‖ ≤ ‖xbar - xStar‖ := fun j hj ↦ by
      have hgen_j := ablciGenerated_mono hj hgen_top
      have hmin_j := (ablci_generated_invariants hX_closed hX_conv hf' hxbar hΔ₂ hm ha₁ hgen_j).1
      have h3 := ablci_three_point hX_closed hX_conv hf' hxbar hΔ₂ hm ha₁ hgen_j
        ⟨hxStar.1, (hmin_j xStar hxStar.1).trans hopt_lt.le⟩
      rw [norm_sub_rev xStar xbar] at h3
      exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
        (by nlinarith [sq_nonneg (‖xbar - ablciX X f f' xbar (4 * Δ / 5) m res₁.aPlus j‖)])
    have hybar_dist : ∀ j ≤ res₂.termIter,
        ‖ablciYbar X f f' xbar (4 * Δ / 5) m res₁.aPlus j - xStar‖ ≤ ‖xbar - xStar‖ := by
      intro j; induction j with
      | zero => intro hj; rw [ablciYbar_zero]; exact hx_dist 0 hj
      | succ u ih =>
        intro hj; rw [ablciYbar_succ]
        have hcomb : ablciAlpha (u + 1) • ablciX X f f' xbar (4 * Δ / 5) m res₁.aPlus (u + 1) +
            (1 - ablciAlpha (u + 1)) • ablciYbar X f f' xbar (4 * Δ / 5) m res₁.aPlus u - xStar =
            ablciAlpha (u + 1) • (ablciX X f f' xbar (4 * Δ / 5) m res₁.aPlus (u + 1) - xStar) +
              (1 - ablciAlpha (u + 1)) •
                (ablciYbar X f f' xbar (4 * Δ / 5) m res₁.aPlus u - xStar) := by module
        have hα_nn := ablciAlpha_nonneg (u + 1)
        have h1mα_nn : 0 ≤ 1 - ablciAlpha (u + 1) :=
          sub_nonneg.mpr (ablciAlpha_le_one (by omega))
        rw [hcomb]
        calc ‖ablciAlpha (u + 1) •
                (ablciX X f f' xbar (4 * Δ / 5) m res₁.aPlus (u + 1) - xStar) +
              (1 - ablciAlpha (u + 1)) •
                (ablciYbar X f f' xbar (4 * Δ / 5) m res₁.aPlus u - xStar)‖
          _ ≤ ablciAlpha (u + 1) *
                ‖ablciX X f f' xbar (4 * Δ / 5) m res₁.aPlus (u + 1) - xStar‖ +
              (1 - ablciAlpha (u + 1)) *
                ‖ablciYbar X f f' xbar (4 * Δ / 5) m res₁.aPlus u - xStar‖ := by
            refine (norm_add_le _ _).trans_eq ?_
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hα_nn, Real.norm_of_nonneg h1mα_nn]
          _ ≤ ablciAlpha (u + 1) * ‖xbar - xStar‖ + (1 - ablciAlpha (u + 1)) * ‖xbar - xStar‖ :=
            add_le_add (mul_le_mul_of_nonneg_left (hx_dist (u + 1) hj) hα_nn)
              (mul_le_mul_of_nonneg_left (ih (by omega)) h1mα_nn)
          _ = ‖xbar - xStar‖ := by ring
    calc Metric.infDist res₂.xPlus (optSet X f)
      _ ≤ dist res₂.xPlus xStar := Metric.infDist_le_dist_of_mem hxStar
      _ = ‖res₂.xPlus - xStar‖ := dist_eq_norm _ _
      _ ≤ ‖xbar - xStar‖ := by rw [hxPlus_eq]; exact hybar_dist res₂.termIter le_rfl
      _ = dist xbar xStar := (dist_eq_norm _ _).symm
  · rcases htrue with ht₁ | ht₂
    · exact ablci_isCertifiedGap_of_isCert hX_closed hX_conv hXstar hSmooth hxbar hμStar hqg
        hμ hΔ hm ha₀ ht₁
    · exact (ablci_isCertifiedGap_of_isCert hX_closed hX_conv hXstar hSmooth hxbar hμStar hqg
        hμ hΔ₂ hm ha₁ ht₂).mono_delta hμ.le hμStar (by linarith)

/-- Convenience wrapper for `ablci_safe_two_pass` under `IsHolderSmoothOn`. -/
theorem ablci_safe_two_pass_of_isHolderSmoothOn {X : Set E} {f : E → ℝ} {f' : E → E} {xbar : E}
    {ρ Mρ μ Δ : ℝ} {m : ℕ} {a₀ : E →ᴬ[ℝ] ℝ} (hX_closed : IsClosed X)
    (hX_conv : Convex ℝ X) (hXstar : (optSet X f).Nonempty)
    (hSmooth : IsHolderSmoothOn ρ Mρ f X)
    (hf' : ∀ x ∈ X, f' x ∈ Optimization.hilbertSubdiff f x) (hxbar : xbar ∈ X)
    (hμ : 0 < μ) (hΔ : 0 < Δ) (hm : 1 ≤ m) (ha₀ : IsAffineMinorantOn X f a₀) :
    let res₁ := ablci X f f' xbar μ Δ m a₀
    let res₂ := ablci X f f' xbar μ (4 * Δ / 5) m res₁.aPlus
    (res₁.isCert = false → res₂.isCert = false →
      res₂.xPlus ∈ X ∧ f res₂.xPlus < f xbar - 3 * Δ / 5 ∧
        Metric.infDist res₂.xPlus (optSet X f) ≤ Metric.infDist xbar (optSet X f)) ∧
    (∀ {μStar : ℝ}, 0 < μStar → HasPointwiseQG X f μStar xbar →
      (res₁.isCert = true ∨ res₂.isCert = true) →
        IsCertifiedGap X f μStar xbar μ Δ) :=
  ablci_safe_two_pass hX_closed hX_conv hXstar (hSmooth.isHolderSmoothOracleOn hf')
    hxbar hμ hΔ hm ha₀

end InnerAnalysis

end Papers.arxiv_2607_11878
