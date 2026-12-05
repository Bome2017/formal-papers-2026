module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam Van Tran, "A Second-Order Dynamical
   System for Solving Generalized Inverse Mixed Variational Inequality problems",
   arXiv:2601.16043, https://arxiv.org/abs/2601.16043. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_16043.DiscreteLinearRate
public import Papers.arxiv_2601_16043.ExponentialConvergence
public import Papers.arxiv_2601_16043.PrelimAndFProj

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.EReal.Operations

/-!
# Section 6 Numerical Example and Compiling Counterexamples

Formalization of Section 6 Example 6.1 and compiling counterexamples to the
statement discrepancies documented in Papers/arxiv_2601_16043/README.md (## Formalization Notes)
for Nam Van Tran, *"A Second-Order Dynamical System for Solving Generalized Inverse Mixed
Variational Inequality problems"* (`arXiv:2601.16043`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Section 6 Example 6.1** (`H = ℝ`, `K = [0, ∞)`, `g(w) = w / 2`, `T(w) = 3w / 4`,
  `f(w) = w^2 + 2w + 1`): verification that `f` is proper, convex, and lower semicontinuous on
  `K`; Lipschitz and strong monotonicity constants (`β = 1/2`, `ζ = 1/2`, `η = 3/4`, `λ = 3/4`,
  `α = 3/8`); contraction condition `< 1` (`3/4 < 1`); positivity of the repaired modulus
  `aCorr = 199/800` at `γ = 1.4 = 7/5`; unique GIMVIP solution `w* = 0`; joint non-vacuity of
  both the continuous-time schedule conditions (i)–(iii) of Theorem 4.1 (`κ(t) = 10^7`,
  `ρ(t) = 10^{11}`) and the discrete step conditions `(A1)`–`(A2)` of Theorem 5.2 (`κ = 59/100`,
  `ρ = 19/10000`); and full end-to-end joint non-vacuity instantiations of Theorem 3.1
  (`example_theorem31_unique_sol`), Theorem 4.1 (`example_theorem41_exponential_convergence`), and
  Theorem 5.2 (`example_theorem52_linear_convergence`) on Example 6.1.
- **Counterexamples on genuine Hilbert spaces (`ℝ` and `EuclideanSpace ℝ (Fin 2)`)**:
  1. `counterexample_lemma24_i`: Lemma 2.4(i) fails under all standing hypotheses when `f` is
     non-constant (`f(v) = v` on `[0, ∞)`).
  2. `counterexample_lemma26_beta`: Lemma 2.6 `\eqref{pt24}` fails under all standing hypotheses
     and unique GIMVIP solvability with `β` in place of `β^2` in `a`.
  3. `counterexample_lemma26_on_K`: Lemma 2.6 `\eqref{pt23n}` fails under all standing hypotheses
     and unique GIMVIP solvability when `T, g` are regular only on `K = [0, ∞)` rather than on
     all of `H = ℝ` (`T(w) = g(w) = -1/2` for `w < 0`).
  4. `counterexample_thm41_thm52_no_sol_with_aPaper` and
     `counterexample_thm41_thm52_euclidean2`: the coercivity step `\eqref{pt29}`/`\eqref{pt24}`
     used in Theorems 4.1 and 5.2 fails under all standing hypotheses and unique GIMVIP
     solvability when `aPaper > 0` (`β` instead of `β^2`) while `aCorr < 0`.
  5. `counterexample_thm41_with_aPaper` and `counterexample_thm52_with_aPaper`: on
     `EuclideanSpace ℝ (Fin 2)` with `K = Set.univ`, `f = 0`, `γ = 1`, `aPaper = 33/2 > 0`, and
     unique GIMVIP solution `w* = 0`, the literal `aPaper > 0` versions of Theorem 4.1 (continuous
     schedule `κ = 28`, `ρ = 5`) and Theorem 5.2 (discrete `κ = 5599/206000`, `ρ = 1/206000`)
     fail directly via diverging trajectories (`‖w t‖ = e^t` and `1 ≤ ‖w n‖`).
  6. `counterexample_lemma51_zn`: the forward product difference identity in Lemma 5.1 fails with
     the literal `z_n` typo in place of `f_n`.
-/

public section

namespace Papers.arxiv_2601_16043

open Set
open scoped InnerProductSpace

section Section6Example

/-- Constraint set `K = [0, ∞)` in Section 6 Example 6.1. -/
@[expose] def exampleK : Set ℝ := Set.Ici 0
/-- Definitional unfolding of `exampleK`. -/
theorem exampleK_def : exampleK = Set.Ici 0 := rfl
/-- Membership characterization for `exampleK`. -/
@[simp] theorem mem_exampleK_iff (w : ℝ) : w ∈ exampleK ↔ 0 ≤ w := Iff.rfl

/-- Mapping `g(w) = w / 2` in Section 6 Example 6.1. -/
@[expose] noncomputable def exampleG (w : ℝ) : ℝ := w / 2
/-- Definitional unfolding of `exampleG`. -/
theorem exampleG_def : exampleG = fun w : ℝ ↦ w / 2 := rfl
/-- Pointwise evaluation of `exampleG`. -/
@[simp] theorem exampleG_apply (w : ℝ) : exampleG w = w / 2 := rfl

/-- Mapping `T(w) = 3w / 4` in Section 6 Example 6.1. -/
@[expose] noncomputable def exampleT (w : ℝ) : ℝ := 3 * w / 4
/-- Definitional unfolding of `exampleT`. -/
theorem exampleT_def : exampleT = fun w : ℝ ↦ 3 * w / 4 := rfl
/-- Pointwise evaluation of `exampleT`. -/
@[simp] theorem exampleT_apply (w : ℝ) : exampleT w = 3 * w / 4 := rfl

/-- Extended-real functional `f(w) = w^2 + 2w + 1` in Section 6 Example 6.1. -/
@[expose] noncomputable def exampleF (w : ℝ) : EReal := ((w ^ 2 + 2 * w + 1 : ℝ) : EReal)
/-- Definitional unfolding of `exampleF`. -/
theorem exampleF_def : exampleF = fun w : ℝ ↦ ((w ^ 2 + 2 * w + 1 : ℝ) : EReal) := rfl
/-- Pointwise evaluation of `exampleF`. -/
@[simp] theorem exampleF_apply (w : ℝ) :
    exampleF w = ((w ^ 2 + 2 * w + 1 : ℝ) : EReal) := rfl

/-- Nonemptiness of `exampleK = [0, ∞)`. -/
theorem exampleK_nonempty : exampleK.Nonempty := ⟨0, le_rfl⟩
/-- Closedness of `exampleK = [0, ∞)`. -/
theorem exampleK_isClosed : IsClosed exampleK := isClosed_Ici
/-- Convexity of `exampleK = [0, ∞)`. -/
theorem exampleK_convex : Convex ℝ exampleK := convex_Ici 0

/-- `exampleF(w) = w^2 + 2w + 1` is proper, convex, and lower semicontinuous on `exampleK`. -/
theorem exampleF_isProperConvexLscOn : IsProperConvexLscOn exampleK exampleF := by
  refine ⟨fun v _ ↦ EReal.coe_ne_bot _, ⟨0, le_rfl, EReal.coe_ne_top _⟩, ?_, ?_⟩
  · intro ⟨x, r⟩ hxr ⟨y, s⟩ hys a b ha hb hab
    simp only [Set.mem_ofPred_eq, mem_exampleK_iff, exampleF_apply, EReal.coe_le_coe_iff,
      Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hxr hys ⊢
    refine ⟨by nlinarith [hxr.1, hys.1], ?_⟩
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    nlinarith [mul_nonneg ha hb, sq_nonneg (x - y), mul_le_mul_of_nonneg_left hxr.2 ha,
      mul_le_mul_of_nonneg_left hys.2 hb]
  · exact (continuous_coe_real_ereal.comp
      (by fun_prop : Continuous fun w : ℝ ↦ w ^ 2 + 2 * w +
        1)).lowerSemicontinuous.lowerSemicontinuousOn exampleK

/-- `exampleG(w) = w / 2` is globally `(1 / 2)`-Lipschitz on `ℝ`. -/
theorem exampleG_isLipschitzOn : IsLipschitzOn Set.univ (1 / 2) exampleG := fun w _ v _ ↦ by
  rw [exampleG_apply, exampleG_apply, Real.norm_eq_abs, Real.norm_eq_abs,
    show w / 2 - v / 2 = (1 / 2) * (w - v) by ring, abs_mul, abs_of_nonneg (by norm_num)]

/-- `exampleG(w) = w / 2` is globally `(1 / 2)`-strongly monotone on `ℝ`. -/
theorem exampleG_isStronglyMonotoneOn :
    GameTheory.IsStronglyMonotoneOperatorOn Set.univ (1 / 2) exampleG := by
  rw [GameTheory.isStronglyMonotoneOperatorOn_iff]; intro w _ v _
  rw [exampleG_apply, exampleG_apply, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
  linarith [sq_nonneg (w - v)]

/-- `exampleT(w) = 3w / 4` is globally `(3 / 4)`-Lipschitz on `ℝ`. -/
theorem exampleT_isLipschitzOn : IsLipschitzOn Set.univ (3 / 4) exampleT := fun w _ v _ ↦ by
  rw [exampleT_apply, exampleT_apply, Real.norm_eq_abs, Real.norm_eq_abs,
    show 3 * w / 4 - 3 * v / 4 = (3 / 4) * (w - v) by ring, abs_mul, abs_of_nonneg (by norm_num)]

/-- `exampleT(w) = 3w / 4` is globally `(3 / 4)`-strongly monotone on `ℝ`. -/
theorem exampleT_isStronglyMonotoneOn :
    GameTheory.IsStronglyMonotoneOperatorOn Set.univ (3 / 4) exampleT := by
  rw [GameTheory.isStronglyMonotoneOperatorOn_iff]; intro w _ v _
  rw [exampleT_apply, exampleT_apply, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
  linarith [sq_nonneg (w - v)]

/-- The pair `(exampleT, exampleG)` is globally `(3 / 8)`-strongly coupled monotone on `ℝ`. -/
theorem examplePair_isPairStronglyMonotoneOn :
    IsPairStronglyMonotoneOn Set.univ (3 / 8) exampleT exampleG := fun w _ v _ ↦ by
  rw [exampleT_apply, exampleT_apply, exampleG_apply, exampleG_apply, RCLike.inner_apply,
    conj_trivial, Real.norm_eq_abs, sq_abs]
  linarith [sq_nonneg (w - v)]

/-- The Theorem 3.1 contraction constant in Section 6 Example 6.1 evaluates to `3 / 4 < 1`. -/
theorem example_contraction_lt_one :
    Real.sqrt ((3 / 4) ^ 2 + (1 / 2) ^ 2 - 2 * (3 / 8)) +
      Real.sqrt (1 - 2 * (1 / 2) + (1 / 2) ^ 2) < 1 := by
  rw [show (3 / 4 : ℝ) ^ 2 + (1 / 2) ^ 2 - 2 * (3 / 8) = (1 / 4) ^ 2 by norm_num,
    show (1 : ℝ) - 2 * (1 / 2) + (1 / 2) ^ 2 = (1 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
  norm_num

/-- At `γ = 1.4 = 7 / 5`, the repaired modulus `aCorr` in Example 6.1 is `199 / 800 > 0`. -/
theorem example_aCorr_pos : 0 < aCorr (3 / 4) (3 / 8) (3 / 4) (1 / 2) (7 / 5) := by
  rw [aCorr_def]; norm_num

/-- At `γ = 1.4 = 7 / 5`, the repaired constant `aOneCorr` in Example 6.1 is `199 / 3872 > 0`. -/
theorem example_aOneCorr_pos : 0 < aOneCorr (3 / 4) (3 / 8) (3 / 4) (1 / 2) (7 / 5) := by
  rw [aOneCorr_def, aCorr_def]; norm_num

/-- `w* = 0` solves the GIMVIP in Section 6 Example 6.1. -/
theorem example_isGIMVIPSol_zero : IsGIMVIPSol exampleK exampleT exampleG exampleF 0 := by
  rw [isGIMVIPSol_iff_toReal exampleF_isProperConvexLscOn.ne_bot]
  refine ⟨by simp, by simpa using EReal.coe_ne_top 1, fun y hy _ ↦ ?_⟩
  simp only [mem_exampleK_iff, exampleT_apply, exampleG_apply, exampleF_apply, RCLike.inner_apply,
    conj_trivial, EReal.toReal_coe] at hy ⊢
  nlinarith [sq_nonneg y]

/-- `w* = 0` is the unique solution of the GIMVIP in Section 6 Example 6.1. -/
theorem example_isGIMVIPSol_iff {w : ℝ} :
    IsGIMVIPSol exampleK exampleT exampleG exampleF w ↔ w = 0 := by
  refine ⟨fun hw ↦ ?_, fun hw ↦ hw ▸ example_isGIMVIPSol_zero⟩
  obtain ⟨hwK, _, hall⟩ := (isGIMVIPSol_iff_toReal exampleF_isProperConvexLscOn.ne_bot).mp hw
  have h0 := hall 0 le_rfl (by simpa using EReal.coe_ne_top 1)
  simp only [mem_exampleK_iff, exampleT_apply, exampleG_apply, exampleF_apply, RCLike.inner_apply,
    conj_trivial, EReal.toReal_coe] at hwK h0
  nlinarith [sq_nonneg w]

/-- Joint non-vacuity of Theorem 4.1's continuous-time schedule conditions (i)–(iii) on
Section 6 Example 6.1 with `γ = 7 / 5` and constant schedules `κ(t) = 10^7`, `ρ(t) = 10^{11}`
(needed because condition (i) bounds `κ ≤ a^2 a₁ ρ + 1` while condition (iii) requires
`κ^2 - κ ≥ 2ρ / a₁`). -/
theorem example_continuous_schedule_valid :
    let a := aCorr (3 / 4) (3 / 8) (3 / 4) (1 / 2) (7 / 5)
    let a₁ := aOneCorr (3 / 4) (3 / 8) (3 / 4) (1 / 2) (7 / 5)
    let κ₀ : ℝ := 10000000
    let κ : ℝ → ℝ := fun _ ↦ 10000000
    let ρ : ℝ → ℝ := fun _ ↦ 100000000000
    0 < a ∧ 0 < a₁ ∧
      (∀ t ≥ 0, 0 ≤ κ t ∧ 0 ≤ ρ t) ∧
      (1 < κ₀ ∧ ∀ t ≥ 0, κ₀ ≤ κ t ∧ κ t ≤ a ^ 2 * a₁ * ρ t + 1) ∧
      (∀ t ≥ 0, deriv κ t ≤ 0 ∧ deriv (fun s ↦ κ s / ρ s) t ≤ 0) ∧
      (∀ t ≥ 0, 0 ≤ κ t ^ 2 - κ t - 2 * ρ t / a₁) := by
  dsimp only
  refine ⟨example_aCorr_pos, example_aOneCorr_pos, fun _ _ ↦ ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, fun _ _ ↦ ⟨le_rfl, by rw [aOneCorr_def, aCorr_def]; norm_num⟩⟩,
    fun _ _ ↦ by simp [deriv_const], fun _ _ ↦ by rw [aOneCorr_def, aCorr_def]; norm_num⟩

/-- Joint non-vacuity of Theorem 5.2's discrete step conditions `(A1)` and `(A2)` on Section 6
Example 6.1 with `γ = 7 / 5`, `κ = 59 / 100`, and `ρ = 19 / 10000` (from Table 2 of Example 6.1).
-/
theorem example_discrete_params_valid :
    let a₁ := aOneCorr (3 / 4) (3 / 8) (3 / 4) (1 / 2) (7 / 5)
    let κ : ℝ := 59 / 100
    let ρ : ℝ := 19 / 10000
    (0 < κ ∧ κ < 1) ∧
      (0 < ρ ∧ ρ < a₁ * min ((1 - κ) / 4) (κ ^ 2 / (4 - κ))) := by
  dsimp only; refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, ?_⟩⟩
  rw [aOneCorr_def, aCorr_def]; norm_num

/-- End-to-end instantiation of Theorem 3.1 on Section 6 Example 6.1,
establishing unique existence of a GIMVIP solution. -/
theorem example_theorem31_unique_sol :
    ∃! w : ℝ, IsGIMVIPSol exampleK exampleT exampleG exampleF w :=
  existsUnique_isGIMVIPSol_of_contraction exampleK_isClosed exampleF_isProperConvexLscOn
    exampleT_isLipschitzOn exampleG_isLipschitzOn exampleG_isStronglyMonotoneOn
    examplePair_isPairStronglyMonotoneOn (by norm_num) (by norm_num) example_contraction_lt_one

/-- End-to-end instantiation of Theorem 4.1 on Section 6 Example 6.1 with
`γ = 7 / 5`, `κ₀ = 10^7`, `κ(t) = 10^7`, `ρ(t) = 10^{11}`, and `w₀ = w₁ = 100`, showing full
joint non-vacuity of all hypotheses of Theorem 4.1 on a concrete intended-domain instance. -/
theorem example_theorem41_exponential_convergence :
    let κ : ℝ → ℝ := fun _ ↦ 10000000
    let ρ : ℝ → ℝ := fun _ ↦ 100000000000
    ∃! w_star : ℝ, IsGIMVIPSol exampleK exampleT exampleG exampleF w_star ∧
      ∃ w v : ℝ → ℝ,
        IsStrongGlobalSol exampleK exampleT exampleG exampleF (7 / 5) κ ρ 100 100 w v ∧
        (∀ w' v' : ℝ → ℝ,
          IsStrongGlobalSol exampleK exampleT exampleG exampleF (7 / 5) κ ρ 100 100 w' v' →
          (∀ t ≥ 0, w' t = w t) ∧ (∀ t ≥ 0, v' t = v t)) ∧
        (∃ C > 0, ∃ δ > 0, ∀ t ≥ 0, ‖w t - w_star‖ ≤ C * Real.exp (-δ * t)) ∧
        Filter.Tendsto w Filter.atTop (nhds w_star) := by
  dsimp only
  obtain ⟨-, -, -, hbound, -, hcond3⟩ := example_continuous_schedule_valid
  exact existsUnique_isStrongGlobalSol_exponential_convergence exampleK_isClosed
    exampleF_isProperConvexLscOn (by norm_num : (0 : ℝ) < 7 / 5) exampleT_isLipschitzOn
    exampleT_isStronglyMonotoneOn exampleG_isLipschitzOn examplePair_isPairStronglyMonotoneOn
    example_aCorr_pos
    ⟨hbound.1,
      fun _ _ ↦
        (LipschitzWith.const (10000000 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval,
      fun _ _ ↦
        (LipschitzWith.const (100000000000 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval,
      hbound.2,
      fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp [deriv_const],
      fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp [deriv_const],
      hcond3⟩ 100 100

/-- End-to-end instantiation of Theorem 5.2 on Section 6 Example 6.1 with `γ = 7 / 5`,
`κ = 59 / 100`, `ρ = 19 / 10000` (Table 2), and `w₀ = w₁ = 100`, showing full joint non-vacuity
of all hypotheses of Theorem 5.2 on a concrete intended-domain instance. -/
theorem example_theorem52_linear_convergence :
    let κ : ℝ := 59 / 100
    let ρ : ℝ := 19 / 10000
    ∃! w_star : ℝ, IsGIMVIPSol exampleK exampleT exampleG exampleF w_star ∧
      ∃ w : ℕ → ℝ,
        IsInertialDiscreteScheme exampleK exampleT exampleG exampleF (7 / 5) κ ρ 100 100 w ∧
        (∀ w' : ℕ → ℝ,
          IsInertialDiscreteScheme exampleK exampleT exampleG exampleF (7 / 5) κ ρ 100 100 w' →
          w' = w) ∧
        (∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ, ‖w n - w_star‖ ≤ C * r ^ n) ∧
        Filter.Tendsto w Filter.atTop (nhds w_star) := by
  dsimp only
  obtain ⟨⟨hκ0, hκ1⟩, ⟨hρ0, hρ1⟩⟩ := example_discrete_params_valid
  exact existsUnique_isInertialDiscreteScheme_linear_convergence exampleK_isClosed
    exampleF_isProperConvexLscOn (by norm_num : (0 : ℝ) < 7 / 5) exampleT_isLipschitzOn
    exampleT_isStronglyMonotoneOn exampleG_isLipschitzOn examplePair_isPairStronglyMonotoneOn
    example_aCorr_pos hκ0 hκ1 hρ0 hρ1 100 100

end Section6Example

section DiscrepancyCounterexamples

private theorem isProperConvexLscOn_Ici_coe :
    IsProperConvexLscOn (Set.Ici (0 : ℝ)) (fun v : ℝ ↦ (v : EReal)) := by
  refine ⟨fun v _ ↦ EReal.coe_ne_bot v, ⟨0, le_rfl, EReal.coe_ne_top 0⟩, ?_,
    continuous_coe_real_ereal.lowerSemicontinuous.lowerSemicontinuousOn (Set.Ici (0 : ℝ))⟩
  intro ⟨x, r⟩ hxr ⟨y, s⟩ hys a b ha hb hab
  simp only [Set.mem_ofPred_eq, Set.mem_Ici, EReal.coe_le_coe_iff, Prod.fst_add, Prod.smul_fst,
    Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hxr hys ⊢
  exact ⟨by nlinarith [hxr.1, hys.1], by nlinarith [hxr.2, hys.2]⟩

private theorem isProperConvexLscOn_univ_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    IsProperConvexLscOn (Set.univ : Set H) (fun _ : H ↦ (0 : EReal)) := by
  simpa only [EReal.coe_zero] using isProperConvexLscOn_const Set.univ_nonempty convex_univ 0

private theorem genFProj_univ_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (γ : ℝ) (hγ : 0 < γ) (x : H) :
    genFProj Set.univ (fun _ : H ↦ (0 : EReal)) γ x = x := by
  symm; rw [eq_genFProj_iff_toReal isClosed_univ isProperConvexLscOn_univ_zero hγ]
  refine ⟨Set.mem_univ x, EReal.coe_ne_top 0, fun v _ _ ↦ ?_⟩; simp

private theorem isLipschitzOn_mul (c : ℝ) (hc : 0 ≤ c) :
    IsLipschitzOn Set.univ c (fun w : ℝ ↦ c * w) := fun w _ v _ ↦ by
  rw [Real.norm_eq_abs, Real.norm_eq_abs, show c * w - c * v = c * (w - v) by ring,
    abs_mul, abs_of_nonneg hc]

private theorem isStronglyMonotoneOn_mul (c : ℝ) :
    GameTheory.IsStronglyMonotoneOperatorOn Set.univ c (fun w : ℝ ↦ c * w) := by
  rw [GameTheory.isStronglyMonotoneOperatorOn_iff]; intro w _ v _
  rw [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (w - v)]

private theorem isPairStronglyMonotoneOn_mul (a b : ℝ) :
    IsPairStronglyMonotoneOn Set.univ (a * b) (fun w : ℝ ↦ a * w) (fun w : ℝ ↦ b * w) :=
  fun w _ v _ ↦ by
    rw [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (w - v)]

private theorem isGIMVIPSol_mul_iff {a b : ℝ} (hab : 0 < a * b) (w : ℝ) :
    IsGIMVIPSol Set.univ (fun x : ℝ ↦ a * x) (fun x : ℝ ↦ b * x) (fun _ : ℝ ↦ (0 : EReal)) w ↔
      w = 0 := by
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · have h0 := (isGIMVIPSol_iff.mp hw).2.2 0 (Set.mem_univ 0)
    simp only [RCLike.inner_apply, conj_trivial, zero_sub, add_zero, EReal.coe_nonneg] at h0
    have hsq : w ^ 2 ≤ 0 := by nlinarith
    nlinarith [sq_nonneg w]
  · subst hw; rw [isGIMVIPSol_iff]; exact ⟨Set.mem_univ _, EReal.coe_ne_top 0, fun _ _ ↦ by simp⟩

private theorem euclid2_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private theorem euclid2_inner (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [mul_comm]

private theorem euclid2_lip_of_sq {L : ℝ} (hL : 0 ≤ L)
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hsq : ∀ w v, (F w 0 - F v 0) ^ 2 + (F w 1 - F v 1) ^ 2 ≤
      L ^ 2 * ((w 0 - v 0) ^ 2 + (w 1 - v 1) ^ 2)) : IsLipschitzOn Set.univ L F :=
  fun w _ v _ ↦ by
    have h1 : ‖F w - F v‖ ^ 2 ≤ (L * ‖w - v‖) ^ 2 := by
      rw [euclid2_norm_sq, mul_pow, euclid2_norm_sq]; exact hsq w v
    nlinarith [norm_nonneg (F w - F v), norm_nonneg (w - v), mul_nonneg hL (norm_nonneg (w - v))]

private theorem euclid2_sm_of_ineq {m : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (h : ∀ w v, m * ((w 0 - v 0) ^ 2 + (w 1 - v 1) ^ 2) ≤
      (F w 0 - F v 0) * (w 0 - v 0) + (F w 1 - F v 1) * (w 1 - v 1)) :
    GameTheory.IsStronglyMonotoneOperatorOn Set.univ m F := by
  rw [GameTheory.isStronglyMonotoneOperatorOn_iff]
  intro w _ v _; rw [euclid2_inner, euclid2_norm_sq]; exact h w v

private theorem euclid2_pair_of_ineq {α : ℝ}
    {F G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (h : ∀ w v, α * ((w 0 - v 0) ^ 2 + (w 1 - v 1) ^ 2) ≤
      (F w 0 - F v 0) * (G w 0 - G v 0) + (F w 1 - F v 1) * (G w 1 - G v 1)) :
    IsPairStronglyMonotoneOn Set.univ α F G :=
  fun w _ v _ ↦ by rw [euclid2_inner, euclid2_norm_sq]; exact h w v

private theorem euclid2_eq_zero_of_sq_le_zero {w : EuclideanSpace ℝ (Fin 2)}
    (hsq : w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 ≤ 0) : w = 0 := by
  have hw0 : w.ofLp 0 = 0 := by nlinarith [sq_nonneg (w.ofLp 0), sq_nonneg (w.ofLp 1)]
  have hw1 : w.ofLp 1 = 0 := by nlinarith [sq_nonneg (w.ofLp 0), sq_nonneg (w.ofLp 1)]
  apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [hw0, hw1]

private theorem euclid2_norm_le_of_sq {x : EuclideanSpace ℝ (Fin 2)} {M : ℝ} (hM : 0 ≤ M)
    (hsq : x 0 ^ 2 + x 1 ^ 2 ≤ M ^ 2) : ‖x‖ ≤ M := by
  rw [← euclid2_norm_sq] at hsq; nlinarith [norm_nonneg x]

private theorem tendsto_zero_absurd_of_one_le {H : Type*} [NormedAddCommGroup H] {α : Type*}
    {l : Filter α} [l.NeBot] {f : α → H} (hge : ∀ᶠ x in l, 1 ≤ ‖f x - 0‖) :
    ¬ Filter.Tendsto f l (nhds 0) := by
  intro htend
  have hnorm : Filter.Tendsto (fun x ↦ ‖f x‖) l (nhds 0) :=
    norm_zero (E := H) ▸ (continuous_norm.tendsto 0).comp htend
  simp only [sub_zero] at hge
  obtain ⟨x, hx1, hx2⟩ := (hge.and (hnorm.eventually (gt_mem_nhds zero_lt_one))).exists
  linarith

/-- Counterexample to Lemma 2.4(i) when `f` is non-constant: on `H = ℝ`, `K = [0, ∞)`, `f(v) = v`,
`γ = 1`, `w = 1`, `v = 1`, we have `P_K^{γ f}(1) = 0` and
`⟪1 - P_K^{γ f}(1), P_K^{γ f}(1) - 1⟫ = -1 < 0`. -/
theorem counterexample_lemma24_i :
    let K : Set ℝ := Set.Ici 0
    let f : ℝ → EReal := fun v ↦ (v : EReal)
    K.Nonempty ∧ IsClosed K ∧ Convex ℝ K ∧ (1 : ℝ) ∈ K ∧ IsProperConvexLscOn K f ∧
      genFProj K f 1 1 = 0 ∧
      ⟪(1 : ℝ) - genFProj K f 1 1, genFProj K f 1 1 - 1⟫_ℝ = -1 ∧
      ¬ (0 ≤ ⟪(1 : ℝ) - genFProj K f 1 1, genFProj K f 1 1 - 1⟫_ℝ) := by
  dsimp only
  have hp : genFProj (Set.Ici (0 : ℝ)) (fun v : ℝ ↦ (v : EReal)) 1 1 = 0 := by
    symm; rw [eq_genFProj_iff_toReal isClosed_Ici isProperConvexLscOn_Ici_coe zero_lt_one]
    refine ⟨le_rfl, EReal.coe_ne_top 0, fun v hv _ ↦ ?_⟩
    simp only [Set.mem_Ici] at hv
    simp only [RCLike.inner_apply, conj_trivial, EReal.toReal_coe]; linarith
  refine ⟨⟨0, le_rfl⟩, isClosed_Ici, convex_Ici 0, zero_le_one, isProperConvexLscOn_Ici_coe,
    hp, ?_, ?_⟩
  · rw [hp, RCLike.inner_apply, conj_trivial]; norm_num
  · intro h; rw [hp, RCLike.inner_apply, conj_trivial] at h; norm_num at h

/-- Counterexample to Lemma 2.6 `\eqref{pt24}` with the paper's `β` in place of `β^2` in `a`:
on `H = ℝ`, `K = ℝ`, `f = 0`, `T(w) = 4w`, `g(w) = 4w`, `γ = 1/2` (`λ = η = β = 4`, `α = 16`),
we have `aPaper = 3 > 0` and unique solution `w* = 0`, yet at `w = 1`,
`⟪-A(1), 1 - 0⟫ = -2 > -3 = -aPaper * ‖1 - 0‖^2`. -/
theorem counterexample_lemma26_beta :
    let K : Set ℝ := Set.univ
    let f : ℝ → EReal := fun _ ↦ (0 : EReal)
    let T : ℝ → ℝ := fun w ↦ 4 * w
    let g : ℝ → ℝ := fun w ↦ 4 * w
    IsClosed K ∧ Convex ℝ K ∧ IsProperConvexLscOn K f ∧
      IsLipschitzOn Set.univ 4 T ∧
      GameTheory.IsStronglyMonotoneOperatorOn Set.univ 4 T ∧
      IsLipschitzOn Set.univ 4 g ∧
      IsPairStronglyMonotoneOn Set.univ 16 T g ∧
      0 < aPaper 4 16 4 4 (1 / 2) ∧
      (∀ w : ℝ, IsGIMVIPSol K T g f w ↔ w = 0) ∧
      residualOpA K T g f (1 / 2) 1 = 2 ∧
      ¬ (⟪-residualOpA K T g f (1 / 2) 1, (1 : ℝ) - 0⟫_ℝ ≤
          -aPaper 4 16 4 4 (1 / 2) * ‖(1 : ℝ) - 0‖ ^ 2) := by
  dsimp only
  have hA1 : residualOpA Set.univ (fun w : ℝ ↦ 4 * w) (fun w : ℝ ↦ 4 * w)
      (fun _ : ℝ ↦ (0 : EReal)) (1 / 2) 1 = 2 := by
    rw [residualOpA_def, genFProj_univ_zero (1 / 2) (by norm_num)]; norm_num
  refine ⟨isClosed_univ, convex_univ, isProperConvexLscOn_univ_zero,
    isLipschitzOn_mul 4 (by norm_num), isStronglyMonotoneOn_mul 4,
    isLipschitzOn_mul 4 (by norm_num),
    by simpa only [show (4 : ℝ) * 4 = 16 by norm_num] using isPairStronglyMonotoneOn_mul 4 4,
    by rw [aPaper_def]; norm_num, isGIMVIPSol_mul_iff (by norm_num), hA1, ?_⟩
  intro h; rw [hA1, aPaper_def, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs] at h
  norm_num at h

/-- Counterexample to Lemma 2.6 `\eqref{pt23n}` without global (`Set.univ`) operator hypotheses:
on `H = ℝ`, `K = [0, ∞)`, `f = 0`, `T(w) = g(w) = 2w` for `w ≥ 0` and `-1/2` for `w < 0`, `γ = 1`,
all operator assumptions hold on `K` (`λ = η = β = 2`, `α = 4`) with `aCorr = 3/2 > 0` and
unique solution `w* = 0`, yet at `w = -1 ∉ K`, `A(-1) = -1/2` so `aCorr * ‖-1 - 0‖ = 3/2 > 1/2`. -/
theorem counterexample_lemma26_on_K :
    let K : Set ℝ := Set.Ici 0
    let f : ℝ → EReal := fun _ ↦ (0 : EReal)
    let T : ℝ → ℝ := fun w ↦ if 0 ≤ w then 2 * w else -(1 / 2)
    let g : ℝ → ℝ := fun w ↦ if 0 ≤ w then 2 * w else -(1 / 2)
    IsClosed K ∧ Convex ℝ K ∧ IsProperConvexLscOn K f ∧
      IsLipschitzOn K 2 T ∧
      GameTheory.IsStronglyMonotoneOperatorOn K 2 T ∧
      IsLipschitzOn K 2 g ∧
      IsPairStronglyMonotoneOn K 4 T g ∧
      0 < aCorr 2 4 2 2 1 ∧
      (∀ w : ℝ, IsGIMVIPSol K T g f w ↔ w = 0) ∧
      residualOpA K T g f 1 (-1) = -(1 / 2) ∧
      ¬ (aCorr 2 4 2 2 1 * ‖(-1 : ℝ) - 0‖ ≤ ‖residualOpA K T g f 1 (-1)‖) := by
  dsimp only
  let T : ℝ → ℝ := fun w ↦ if 0 ≤ w then 2 * w else -(1 / 2)
  have hmem {w : ℝ} (hw : w ∈ Set.Ici (0 : ℝ)) : T w = 2 * w :=
    ite_eq_left_iff.mpr fun h ↦ False.elim (h hw)
  have hT_lip : IsLipschitzOn (Set.Ici (0 : ℝ)) 2 T := by
    intro w hw v hv
    rw [hmem hw, hmem hv, Real.norm_eq_abs, Real.norm_eq_abs,
      show 2 * w - 2 * v = 2 * (w - v) by ring, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hT_sm : GameTheory.IsStronglyMonotoneOperatorOn (Set.Ici (0 : ℝ)) 2 T := by
    rw [GameTheory.isStronglyMonotoneOperatorOn_iff]; intro w hw v hv
    rw [hmem hw, hmem hv, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    linarith [sq_nonneg (w - v)]
  have hTg : IsPairStronglyMonotoneOn (Set.Ici (0 : ℝ)) 4 T T := by
    intro w hw v hv
    rw [hmem hw, hmem hv, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    linarith [sq_nonneg (w - v)]
  have h0 : IsProperConvexLscOn (Set.Ici (0 : ℝ)) (fun _ : ℝ ↦ (0 : EReal)) := by
    simpa only [EReal.coe_zero] using isProperConvexLscOn_const ⟨0, le_rfl⟩ (convex_Ici 0) 0
  have huniq : ∀ w : ℝ, IsGIMVIPSol (Set.Ici (0 : ℝ)) T T (fun _ : ℝ ↦ (0 : EReal)) w ↔ w = 0 := by
    refine fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
    · obtain ⟨hwK, _, hall⟩ := isGIMVIPSol_iff.mp hw
      by_cases hw0 : 0 ≤ w
      · have h0' := hall 0 le_rfl
        simp only [hmem hw0, RCLike.inner_apply, conj_trivial, zero_sub, add_zero,
          EReal.coe_nonneg] at h0'
        nlinarith [sq_nonneg w]
      · have hTw : T w = -(1 / 2) := ite_eq_right_iff.mpr fun h ↦ False.elim (hw0 h)
        simp only [Set.mem_Ici, hTw] at hwK; linarith
    · subst hw; rw [isGIMVIPSol_iff]; exact ⟨by simp [T], EReal.coe_ne_top 0, fun _ _ ↦ by simp [T]⟩
  have hp0 : genFProj (Set.Ici (0 : ℝ)) (fun _ : ℝ ↦ (0 : EReal)) 1 0 = 0 := by
    symm; rw [eq_genFProj_iff_toReal isClosed_Ici h0 zero_lt_one]
    exact ⟨le_rfl, EReal.coe_ne_top 0, fun _ _ _ ↦ by simp⟩
  have hAm1 : residualOpA (Set.Ici (0 : ℝ)) T T (fun _ : ℝ ↦ (0 : EReal)) 1 (-1) = -(1 / 2) := by
    have hT1 : T (-1) = -(1 / 2) := ite_eq_right_iff.mpr fun h ↦ by linarith
    rw [residualOpA_def, hT1, one_smul, sub_self, hp0, sub_zero]
  refine ⟨isClosed_Ici, convex_Ici 0, h0, hT_lip, hT_sm, hT_lip, hTg,
    by rw [aCorr_def]; norm_num, huniq, hAm1, ?_⟩
  intro h; rw [hAm1, aCorr_def, Real.norm_eq_abs, Real.norm_eq_abs] at h; norm_num at h

/-- Counterexample to the coercivity step `\eqref{pt29}`/`\eqref{pt24}` used in Theorems 4.1
and 5.2 when `aPaper > 0` (`β` instead of `β^2`): on `H = ℝ`, `K = ℝ`, `f = 0`, `T(w) = 2w`,
`g(w) = 8w`, `γ = 1/2` (`λ = η = 2`, `β = 8`, `α = 16`), we have `aPaper = 13/2 > 0` while
`aCorr = -1/2 < 0` and unique solution `w* = 0`, yet at `w = 1`,
`⟪A(1), 1 - 0⟫ = 4 < 13/2 = aPaper * ‖1 - 0‖^2`. -/
theorem counterexample_thm41_thm52_no_sol_with_aPaper :
    let K : Set ℝ := Set.univ
    let f : ℝ → EReal := fun _ ↦ (0 : EReal)
    let T : ℝ → ℝ := fun w ↦ 2 * w
    let g : ℝ → ℝ := fun w ↦ 8 * w
    IsClosed K ∧ Convex ℝ K ∧ IsProperConvexLscOn K f ∧
      IsLipschitzOn Set.univ 2 T ∧ GameTheory.IsStronglyMonotoneOperatorOn Set.univ 2 T ∧
      IsLipschitzOn Set.univ 8 g ∧ IsPairStronglyMonotoneOn Set.univ 16 T g ∧
      0 < aPaper 2 16 2 8 (1 / 2) ∧ aCorr 2 16 2 8 (1 / 2) < 0 ∧
      (∀ w : ℝ, IsGIMVIPSol K T g f w ↔ w = 0) ∧
      residualOpA K T g f (1 / 2) 1 = 4 ∧
      ¬ (aPaper 2 16 2 8 (1 / 2) * ‖(1 : ℝ) - 0‖ ^ 2 ≤
          ⟪residualOpA K T g f (1 / 2) 1, (1 : ℝ) - 0⟫_ℝ) := by
  dsimp only
  have hA1 : residualOpA Set.univ (fun w : ℝ ↦ 2 * w) (fun w : ℝ ↦ 8 * w)
      (fun _ : ℝ ↦ (0 : EReal)) (1 / 2) 1 = 4 := by
    rw [residualOpA_def, genFProj_univ_zero (1 / 2) (by norm_num)]; norm_num
  refine ⟨isClosed_univ, convex_univ, isProperConvexLscOn_univ_zero,
    isLipschitzOn_mul 2 (by norm_num), isStronglyMonotoneOn_mul 2,
    isLipschitzOn_mul 8 (by norm_num),
    by simpa only [show (2 : ℝ) * 8 = 16 by norm_num] using isPairStronglyMonotoneOn_mul 2 8,
    by rw [aPaper_def]; norm_num, by rw [aCorr_def]; norm_num,
    isGIMVIPSol_mul_iff (by norm_num), hA1, ?_⟩
  intro h; rw [hA1, aPaper_def, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs] at h
  norm_num at h

/-- Two-dimensional counterexample on `EuclideanSpace ℝ (Fin 2)` to the coercivity step
`\eqref{pt29}`/`\eqref{pt24}` with `aPaper > 0`: `T(w) = 2w` and a scaled `π/4` rotation
`g(w) = (3 w₀ - 3 w₁, 3 w₀ + 3 w₁)` with `γ = 1/2` (`λ = η = 2`, `β = 5`, `α = 6`) satisfy
`aPaper = 15/8 > 0` while `aCorr = -5/8 < 0` and `w* = 0` is unique, yet at `e₀ = (1, 0)`,
`⟪A(e₀), e₀⟫ = 3/2 < 15/8 = aPaper * ‖e₀‖^2`. -/
theorem counterexample_thm41_thm52_euclidean2 :
    let H := EuclideanSpace ℝ (Fin 2)
    let K : Set H := Set.univ
    let f : H → EReal := fun _ ↦ (0 : EReal)
    let T : H → H := fun w ↦ (2 : ℝ) • w
    let g : H → H := fun w ↦ WithLp.toLp 2 ![3 * w 0 - 3 * w 1, 3 * w 0 + 3 * w 1]
    let e₀ : H := WithLp.toLp 2 ![1, 0]
    IsClosed K ∧ Convex ℝ K ∧ IsProperConvexLscOn K f ∧
      IsLipschitzOn Set.univ 2 T ∧ GameTheory.IsStronglyMonotoneOperatorOn Set.univ 2 T ∧
      IsLipschitzOn Set.univ 5 g ∧ IsPairStronglyMonotoneOn Set.univ 6 T g ∧
      0 < aPaper 2 6 2 5 (1 / 2) ∧ aCorr 2 6 2 5 (1 / 2) < 0 ∧
      (∀ w : H, IsGIMVIPSol K T g f w ↔ w = 0) ∧
      ¬ (aPaper 2 6 2 5 (1 / 2) * ‖e₀ - 0‖ ^ 2 ≤
          ⟪residualOpA K T g f (1 / 2) e₀, e₀ - 0⟫_ℝ) := by
  dsimp only
  let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun w ↦ (2 : ℝ) • w
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun w ↦ WithLp.toLp 2 ![3 * w 0 - 3 * w 1, 3 * w 0 + 3 * w 1]
  have hT_lip : IsLipschitzOn Set.univ 2 T := by
    intro w _ v _
    rw [show T w - T v = (2 : ℝ) • (w - v) by simp [T, smul_sub], norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hT_sm : GameTheory.IsStronglyMonotoneOperatorOn Set.univ 2 T := by
    rw [GameTheory.isStronglyMonotoneOperatorOn_iff]; intro w _ v _
    rw [show T w - T v = (2 : ℝ) • (w - v) by simp [T, smul_sub], real_inner_smul_left,
      real_inner_self_eq_norm_sq]
  have hg_lip : IsLipschitzOn Set.univ 5 g := euclid2_lip_of_sq (by norm_num) fun w v ↦ by
    simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (w.ofLp 0 - v.ofLp 0), sq_nonneg (w.ofLp 1 - v.ofLp 1)]
  have hTg : IsPairStronglyMonotoneOn Set.univ 6 T g := euclid2_pair_of_ineq fun w v ↦ by
    simp only [T, g, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  have huniq : ∀ w : EuclideanSpace ℝ (Fin 2),
      IsGIMVIPSol Set.univ T g (fun _ ↦ (0 : EReal)) w ↔ w = 0 := fun w ↦
    ⟨fun hw ↦ by
      have h0 := (isGIMVIPSol_iff.mp hw).2.2 0 (Set.mem_univ 0)
      rw [zero_sub, inner_neg_right, euclid2_inner] at h0
      simp only [T, g, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        add_zero, EReal.coe_nonneg] at h0
      exact euclid2_eq_zero_of_sq_le_zero (by linarith),
    fun hw ↦ by
      subst hw; rw [isGIMVIPSol_iff]
      exact ⟨Set.mem_univ _, EReal.coe_ne_top 0, fun _ _ ↦ by simp [T, g, euclid2_inner]⟩⟩
  refine ⟨isClosed_univ, convex_univ, isProperConvexLscOn_univ_zero, hT_lip, hT_sm, hg_lip, hTg,
    by rw [aPaper_def]; norm_num, by rw [aCorr_def]; norm_num, huniq, fun h ↦ ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hAe₀ : residualOpA Set.univ T g (fun _ ↦ (0 : EReal)) (1 / 2) e₀ = (1 / 2 : ℝ) • g e₀ := by
    rw [residualOpA_def, genFProj_univ_zero (1 / 2) (by norm_num)]; abel
  rw [hAe₀, sub_zero, aPaper_def, euclid2_norm_sq, euclid2_inner] at h
  simp only [e₀, g, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  norm_num at h

private noncomputable def ceT (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![3 * w 0 - 4 * w 1, 4 * w 0 + 3 * w 1]
private noncomputable def ceG (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-5 * w 0 - 12 * w 1, 12 * w 0 - 5 * w 1]

private theorem counter_euclid2_setup :
    IsClosed (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      Convex ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsProperConvexLscOn (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) (fun _ ↦ (0 : EReal)) ∧
      IsLipschitzOn Set.univ 5 ceT ∧ GameTheory.IsStronglyMonotoneOperatorOn Set.univ 3 ceT ∧
      IsLipschitzOn Set.univ 13 ceG ∧ IsPairStronglyMonotoneOn Set.univ 33 ceT ceG ∧
      aPaper 3 33 5 13 1 = 33 / 2 ∧ 0 < aPaper 3 33 5 13 1 ∧
      aOnePaper 3 33 5 13 1 = 33 / 1058 ∧ 0 < aOnePaper 3 33 5 13 1 ∧
      (∀ w, IsGIMVIPSol Set.univ ceT ceG (fun _ ↦ (0 : EReal)) w ↔ w = 0) ∧
      (∀ w, residualOpA Set.univ ceT ceG (fun _ ↦ (0 : EReal)) 1 w = ceG w) := by
  have ha : aPaper 3 33 5 13 1 = 33 / 2 := by rw [aPaper_def]; norm_num
  have ha1 : aOnePaper 3 33 5 13 1 = 33 / 1058 := by rw [aOnePaper_def, ha]; norm_num
  have huniq : ∀ w, IsGIMVIPSol Set.univ ceT ceG (fun _ ↦ (0 : EReal)) w ↔ w = 0 := fun w ↦
    ⟨fun hw ↦ by
      have h0 := (isGIMVIPSol_iff.mp hw).2.2 0 (Set.mem_univ 0)
      rw [zero_sub, inner_neg_right, euclid2_inner] at h0
      simp only [ceT, ceG, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero,
        EReal.coe_nonneg] at h0
      exact euclid2_eq_zero_of_sq_le_zero (by linarith),
    fun hw ↦ by
      subst hw; rw [isGIMVIPSol_iff]
      exact ⟨Set.mem_univ _, EReal.coe_ne_top 0, fun _ _ ↦ by simp [ceT, ceG, euclid2_inner]⟩⟩
  exact ⟨isClosed_univ, convex_univ, isProperConvexLscOn_univ_zero,
    euclid2_lip_of_sq (by norm_num) fun w v ↦ by
      simp only [ceT, Matrix.cons_val_zero, Matrix.cons_val_one]; exact le_of_eq (by ring),
    euclid2_sm_of_ineq fun w v ↦ by
      simp only [ceT, Matrix.cons_val_zero, Matrix.cons_val_one]; exact le_of_eq (by ring),
    euclid2_lip_of_sq (by norm_num) fun w v ↦ by
      simp only [ceG, Matrix.cons_val_zero, Matrix.cons_val_one]; exact le_of_eq (by ring),
    euclid2_pair_of_ineq fun w v ↦ by
      simp only [ceT, ceG, Matrix.cons_val_zero, Matrix.cons_val_one]; exact le_of_eq (by ring),
    ha, by linarith, ha1, by linarith, huniq,
    fun w ↦ by rw [residualOpA_def, genFProj_univ_zero 1 zero_lt_one, one_smul]; abel⟩

private theorem hasDerivAt_euclid2 {f₁ f₂ : ℝ → ℝ} {f₁' f₂' t : ℝ}
    (h₁ : HasDerivAt f₁ f₁' t) (h₂ : HasDerivAt f₂ f₂' t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 ![f₁ s, f₂ s]) (WithLp.toLp 2 ![f₁', f₂']) t := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hpair (a b : ℝ) : WithLp.toLp 2 ![a, b] = a • e₀ + b • e₁ := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [e₀, e₁]
  have hfun : (fun s ↦ WithLp.toLp 2 ![f₁ s, f₂ s]) =
      (fun s ↦ f₁ s • e₀ + f₂ s • e₁) := funext fun s ↦ hpair (f₁ s) (f₂ s)
  rw [hfun, hpair f₁' f₂']; exact (h₁.smul_const e₀).add (h₂.smul_const e₁)

private theorem euclid2_ac_of_hasDerivAt {f f' : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hf : ∀ t : ℝ, HasDerivAt f (f' t) t) {c : ℝ} (hc : 0 < c)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ t ∈ Set.Icc 0 c, ‖f' t‖ ≤ M) :
    AbsolutelyContinuousOnInterval f 0 c :=
  (uIcc_of_le hc.le ▸ Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc 0 c)
    (fun t _ ↦ (hf t).hasDerivWithinAt) fun t ht ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal M hM]
      exact hbound t ht).absolutelyContinuousOnInterval

/-- Direct counterexample on `EuclideanSpace ℝ (Fin 2)` showing the literal `aPaper > 0` version
of Theorem 4.1 fails: with `K = Set.univ`, `f = 0`, `γ = 1`, `λ = 3`, `α = 33`, `η = 5`,
`β = 13`, `aPaper = 33/2 > 0`, `aOnePaper = 33/1058 > 0`, and constant admissible schedule
`κ(t) = 28`, `ρ(t) = 5`, the strong global solution `w(t) = e^t (cos(2t), -sin(2t))`
diverges with `‖w t - 0‖ = e^t`. -/
theorem counterexample_thm41_with_aPaper :
    let H := EuclideanSpace ℝ (Fin 2)
    let K : Set H := Set.univ
    let f : H → EReal := fun _ ↦ (0 : EReal)
    let T : H → H := fun w ↦ WithLp.toLp 2 ![3 * w 0 - 4 * w 1, 4 * w 0 + 3 * w 1]
    let g : H → H := fun w ↦ WithLp.toLp 2 ![-5 * w 0 - 12 * w 1, 12 * w 0 - 5 * w 1]
    let κ : ℝ → ℝ := fun _ ↦ 28
    let ρ : ℝ → ℝ := fun _ ↦ 5
    let w : ℝ → H := fun t ↦
      WithLp.toLp 2 ![Real.exp t * Real.cos (2 * t), -Real.exp t * Real.sin (2 * t)]
    let v : ℝ → H := fun t ↦
      WithLp.toLp 2 ![Real.exp t * (Real.cos (2 * t) - 2 * Real.sin (2 * t)),
        Real.exp t * (-2 * Real.cos (2 * t) - Real.sin (2 * t))]
    IsClosed K ∧ Convex ℝ K ∧ IsProperConvexLscOn K f ∧
      IsLipschitzOn Set.univ 5 T ∧ GameTheory.IsStronglyMonotoneOperatorOn Set.univ 3 T ∧
      IsLipschitzOn Set.univ 13 g ∧ IsPairStronglyMonotoneOn Set.univ 33 T g ∧
      aPaper 3 33 5 13 1 = 33 / 2 ∧ 0 < aPaper 3 33 5 13 1 ∧
      aOnePaper 3 33 5 13 1 = 33 / 1058 ∧ 0 < aOnePaper 3 33 5 13 1 ∧
      (∀ u : H, IsGIMVIPSol K T g f u ↔ u = 0) ∧
      (∀ u : H, residualOpA K T g f 1 u = g u) ∧
      IsAdmissibleSchedule (aPaper 3 33 5 13 1) (aOnePaper 3 33 5 13 1) 28 κ ρ ∧
      IsStrongGlobalSol K T g f 1 κ ρ (w 0) (v 0) w v ∧
      (∀ t ≥ 0, ‖w t - 0‖ = Real.exp t) ∧ ¬ Filter.Tendsto w Filter.atTop (nhds 0) := by
  dsimp only
  obtain ⟨hKcl, hKconv, hf, hT_lip, hT_sm, hg_lip, hTg, ha, ha_pos, ha1, ha1_pos, huniq, hres⟩ :=
    counter_euclid2_setup
  let w : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    WithLp.toLp 2 ![Real.exp t * Real.cos (2 * t), -Real.exp t * Real.sin (2 * t)]
  let v : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    WithLp.toLp 2 ![Real.exp t * (Real.cos (2 * t) - 2 * Real.sin (2 * t)),
      Real.exp t * (-2 * Real.cos (2 * t) - Real.sin (2 * t))]
  let v' : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    WithLp.toLp 2 ![Real.exp t * (-3 * Real.cos (2 * t) - 4 * Real.sin (2 * t)),
      Real.exp t * (-4 * Real.cos (2 * t) + 3 * Real.sin (2 * t))]
  have hcos2 (t : ℝ) : HasDerivAt (fun s ↦ Real.cos (2 * s)) (-Real.sin (2 * t) * 2) t :=
    ((Real.hasDerivAt_cos (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)).congr_deriv (by ring)
  have hsin2 (t : ℝ) : HasDerivAt (fun s ↦ Real.sin (2 * s)) (Real.cos (2 * t) * 2) t :=
    ((Real.hasDerivAt_sin (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)).congr_deriv (by ring)
  have hw_deriv : ∀ t : ℝ, HasDerivAt w (v t) t := fun t ↦
    hasDerivAt_euclid2 (((Real.hasDerivAt_exp t).mul (hcos2 t)).congr_deriv (by ring))
      ((((Real.hasDerivAt_exp t).neg).mul (hsin2 t)).congr_deriv
        (by simp only [Pi.neg_apply]; ring))
  have hv_deriv : ∀ t : ℝ, HasDerivAt v (v' t) t := fun t ↦
    hasDerivAt_euclid2
      (((Real.hasDerivAt_exp t).mul ((hcos2 t).sub ((hsin2 t).const_mul 2))).congr_deriv
        (by simp only [Pi.sub_apply]; ring))
      (((Real.hasDerivAt_exp t).mul (((hcos2 t).const_mul (-2)).sub (hsin2 t))).congr_deriv
        (by simp only [Pi.sub_apply]; ring))
  have hv'_eq (t : ℝ) : v' t = -(28 : ℝ) • v t - (5 : ℝ) • ceG (w t) := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [v', v, ceG, w] <;> ring
  have hsched : IsAdmissibleSchedule (aPaper 3 33 5 13 1) (aOnePaper 3 33 5 13 1) 28
      (fun _ ↦ 28) (fun _ ↦ 5) :=
    ⟨by norm_num,
      fun _ _ ↦ (LipschitzWith.const (28 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval,
      fun _ _ ↦ (LipschitzWith.const (5 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval,
      fun _ _ ↦ ⟨le_rfl, by rw [ha, ha1]; norm_num⟩,
      fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp [deriv_const],
      fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp [deriv_const],
      fun _ _ ↦ by rw [ha1]; norm_num⟩
  have hsol : IsStrongGlobalSol Set.univ ceT ceG (fun _ ↦ (0 : EReal)) 1
      (fun _ ↦ 28) (fun _ ↦ 5) (w 0) (v 0) w v := by
    refine ⟨rfl, rfl, fun c hc ↦ ?_, fun c hc ↦ ?_, fun t _ ↦ (hw_deriv t).hasDerivWithinAt,
      fun c _ ↦ Filter.Eventually.of_forall fun t ↦ ?_⟩
    · refine euclid2_ac_of_hasDerivAt hw_deriv hc (by positivity : 0 ≤ 3 * Real.exp c)
        fun t ht ↦ euclid2_norm_le_of_sq (by positivity) ?_
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hcs := Real.cos_sq_add_sin_sq (2 * t)
      have hval : (Real.exp t * (Real.cos (2 * t) - 2 * Real.sin (2 * t))) ^ 2 +
          (Real.exp t * (-2 * Real.cos (2 * t) - Real.sin (2 * t))) ^ 2 =
          5 * Real.exp t ^ 2 := by linear_combination 5 * Real.exp t ^ 2 * hcs
      have hexp_sq := pow_le_pow_left₀ (Real.exp_pos t).le (Real.exp_le_exp.mpr ht.2) 2
      nlinarith
    · refine euclid2_ac_of_hasDerivAt hv_deriv hc (by positivity : 0 ≤ 5 * Real.exp c)
        fun t ht ↦ euclid2_norm_le_of_sq (by positivity) ?_
      simp only [v', Matrix.cons_val_zero, Matrix.cons_val_one]
      have hcs := Real.cos_sq_add_sin_sq (2 * t)
      have hval : (Real.exp t * (-3 * Real.cos (2 * t) - 4 * Real.sin (2 * t))) ^ 2 +
          (Real.exp t * (-4 * Real.cos (2 * t) + 3 * Real.sin (2 * t))) ^ 2 =
          25 * Real.exp t ^ 2 := by linear_combination 25 * Real.exp t ^ 2 * hcs
      have hexp_sq := pow_le_pow_left₀ (Real.exp_pos t).le (Real.exp_le_exp.mpr ht.2) 2
      nlinarith
    · rw [hres (w t), ← hv'_eq t]; exact hv_deriv t
  have hnorm : ∀ t ≥ 0, ‖w t - 0‖ = Real.exp t := fun t _ ↦ by
    have hsq : ‖w t - 0‖ ^ 2 = Real.exp t ^ 2 := by
      rw [sub_zero, euclid2_norm_sq]; simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [Real.cos_sq_add_sin_sq (2 * t)]
    nlinarith [norm_nonneg (w t - 0), Real.exp_pos t]
  exact ⟨hKcl, hKconv, hf, hT_lip, hT_sm, hg_lip, hTg, ha, ha_pos, ha1, ha1_pos, huniq, hres,
    hsched, hsol, hnorm, tendsto_zero_absurd_of_one_le
      ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
        rw [hnorm t ht]; exact Real.one_le_exp ht)⟩

private noncomputable def rotStep : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | n + 1 => ((1001 / 1000) * (rotStep n).1 + (2 / 1000) * (rotStep n).2,
      -(2 / 1000) * (rotStep n).1 + (1001 / 1000) * (rotStep n).2)

/-- Direct counterexample on `EuclideanSpace ℝ (Fin 2)` showing the literal `aPaper > 0` version
of Theorem 5.2 fails: under the same `K, f, T, g, γ` (`aPaper = 33/2 > 0`, `aOnePaper = 33/1058`),
the parameters `κ = 5599 / 206000` and `ρ = 1 / 206000` satisfy `(A1)`–`(A2)`, yet the discrete
inertial sequence with `w(n) = (1001/1000, -2/1000)^n` satisfies `1 ≤ ‖w n - 0‖` for all `n`. -/
theorem counterexample_thm52_with_aPaper :
    let H := EuclideanSpace ℝ (Fin 2)
    let K : Set H := Set.univ
    let f : H → EReal := fun _ ↦ (0 : EReal)
    let T : H → H := fun w ↦ WithLp.toLp 2 ![3 * w 0 - 4 * w 1, 4 * w 0 + 3 * w 1]
    let g : H → H := fun w ↦ WithLp.toLp 2 ![-5 * w 0 - 12 * w 1, 12 * w 0 - 5 * w 1]
    let κ : ℝ := 5599 / 206000
    let ρ : ℝ := 1 / 206000
    IsClosed K ∧ Convex ℝ K ∧ IsProperConvexLscOn K f ∧
      IsLipschitzOn Set.univ 5 T ∧ GameTheory.IsStronglyMonotoneOperatorOn Set.univ 3 T ∧
      IsLipschitzOn Set.univ 13 g ∧ IsPairStronglyMonotoneOn Set.univ 33 T g ∧
      aPaper 3 33 5 13 1 = 33 / 2 ∧ 0 < aPaper 3 33 5 13 1 ∧
      aOnePaper 3 33 5 13 1 = 33 / 1058 ∧ 0 < aOnePaper 3 33 5 13 1 ∧
      (∀ u : H, IsGIMVIPSol K T g f u ↔ u = 0) ∧
      (∀ u : H, residualOpA K T g f 1 u = g u) ∧
      (0 < κ ∧ κ < 1 ∧ 0 < ρ ∧
        ρ < aOnePaper 3 33 5 13 1 * min ((1 - κ) / 4) (κ ^ 2 / (4 - κ))) ∧
      ∃ w : ℕ → H, IsInertialDiscreteScheme K T g f 1 κ ρ (w 0) (w 1) w ∧
        (∀ n : ℕ, 1 ≤ ‖w n - 0‖) ∧ ¬ Filter.Tendsto w Filter.atTop (nhds 0) := by
  dsimp only
  obtain ⟨hKcl, hKconv, hf, hT_lip, hT_sm, hg_lip, hTg, ha, ha_pos, ha1, ha1_pos, huniq, hres⟩ :=
    counter_euclid2_setup
  let w : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ WithLp.toLp 2 ![(rotStep n).1, (rotStep n).2]
  have hscheme : IsInertialDiscreteScheme Set.univ ceT ceG (fun _ ↦ (0 : EReal))
      1 (5599 / 206000) (1 / 206000) (w 0) (w 1) w := by
    refine ⟨rfl, rfl, fun n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [hres (w (k + 1))]; simp only [Nat.succ_sub_one]; apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> · dsimp [w, ceG, rotStep]; ring
  have hge1 : ∀ n : ℕ, 1 ≤ ‖w n - 0‖ := fun n ↦ by
    have hsq1 : 1 ≤ (rotStep n).1 ^ 2 + (rotStep n).2 ^ 2 := by
      induction n with
      | zero => simp [rotStep]
      | succ k ih =>
        have hid : ((1001 / 1000) * (rotStep k).1 + (2 / 1000) * (rotStep k).2) ^ 2 +
            (-(2 / 1000) * (rotStep k).1 + (1001 / 1000) * (rotStep k).2) ^ 2 =
            (1002005 / 1000000) * ((rotStep k).1 ^ 2 + (rotStep k).2 ^ 2) := by ring
        dsimp only [rotStep]; rw [hid]; nlinarith
    have hnsq : ‖w n - 0‖ ^ 2 = (rotStep n).1 ^ 2 + (rotStep n).2 ^ 2 := by
      rw [sub_zero, euclid2_norm_sq]; simp [w]
    nlinarith [norm_nonneg (w n - 0)]
  exact ⟨hKcl, hKconv, hf, hT_lip, hT_sm, hg_lip, hTg, ha, ha_pos, ha1, ha1_pos, huniq, hres,
    ⟨by norm_num, by norm_num, by norm_num, by rw [ha1]; norm_num⟩, w, hscheme, hge1,
    tendsto_zero_absurd_of_one_le (Filter.Eventually.of_forall hge1)⟩

/-- Counterexample to the literal `z_n` typo in Lemma 5.1 on `H = ℝ`:
`f_n = 0`, `g_n = n`, `z_n = 1` gives `⟨f, g⟩^Δ(0) = 0 ≠ 1`. -/
theorem counterexample_lemma51_zn :
    let f : ℕ → ℝ := fun _ ↦ 0
    let g : ℕ → ℝ := fun n ↦ (n : ℝ)
    let z : ℕ → ℝ := fun _ ↦ 1
    ⟪f 1, g 1⟫_ℝ - ⟪f 0, g 0⟫_ℝ ≠
      ⟪f 1 - f 0, g 0⟫_ℝ + ⟪z 0, g 1 - g 0⟫_ℝ + ⟪f 1 - f 0, g 1 - g 0⟫_ℝ := by simp

end DiscrepancyCounterexamples
end Papers.arxiv_2601_16043
