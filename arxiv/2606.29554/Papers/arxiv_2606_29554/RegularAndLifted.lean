module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Sweeney, "Optimizer Memory Makes
   Shuffle Order a First-Order Source of Fine-Tuning Noise", arXiv:2606.29554 (v1),
   https://arxiv.org/abs/2606.29554. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.List.Perm.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Regular Optimizer Families and the Lifted-State Clock Theorem

Formalization of Sections 1–2 and Appendices A.1–A.2 of John Sweeney,
*Optimizer Memory Makes Shuffle Order a First-Order Source of Fine-Tuning Noise*
(`arXiv:2606.29554v1`).

## Main declarations

- `Papers.arxiv_2606_29554.balancedObservable`: Balanced two-domain order contrast readout
  `\Delta_E(A, B; K)` (`eq:balanced-observable`).
- `Papers.arxiv_2606_29554.IsRegularOptimizerFamily`: Uniform first-order step-size expansion
  `F_D^\eta(z) = z + \eta X_D(z) + O(\eta^2)` on a neighborhood of a measurement state
  (`def:regular`, `eq:regular-map`).
- `Papers.arxiv_2606_29554.regular_orbit_expansion` and
  `Papers.arxiv_2606_29554.regular_equal_multiset_cancellation`: Flat first-order multiset sum
  and `O(\eta^2)` cancellation for equal-multiset words (`prop:regular-commutator`).
- `Papers.arxiv_2606_29554.IsSecondOrderRegular` and
  `Papers.arxiv_2606_29554.regular_two_step_commutator`: Second-order commutator expansion
  `\eta^2 (\mathrm{D}X_B(z_0)[X_A(z_0)] - \mathrm{D}X_A(z_0)[X_B(z_0)]) + O(\eta^3)`
  (`prop:regular-commutator`, Appendix A.1).
- `Papers.arxiv_2606_29554.FixedClockSystem`, `Papers.arxiv_2606_29554.liftedRun`, and
  `Papers.arxiv_2606_29554.frozenReplay`: Lifted-state fixed-clock dynamics and frozen-parameter
  optimizer-state replay (`eq:lifted-map`, `eq:frozen-replay-xi`).
- `Papers.arxiv_2606_29554.lifted_state_clock_expansion_uniform`,
  `Papers.arxiv_2606_29554.lifted_state_clock_expansion`,
  `Papers.arxiv_2606_29554.lifted_equal_multiset_contrast_uniform`,
  `Papers.arxiv_2606_29554.lifted_equal_multiset_contrast`, and
  `Papers.arxiv_2606_29554.lifted_equal_multiset_isTheta`: Lifted-state clock theorem (with
  word-uniform bounds) and `\Theta(\eta)` scaling under nondegenerate replay contrast
  (`thm:fixed-clock-singularity`, `assump:nongen`).
- `Papers.arxiv_2606_29554.linearMemoryFirstCoeff`: Explicit linear-memory replay formula
  (Appendix A.2).

## Source correspondence

- `sections/01_intro.tex`: .
- `sections/02_setup.tex`: , ,
  , , ,
  , ,
  , .
- `appendix/A_proofs.tex`: Regular commutator baseline and fixed-clock singularity proof.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_29554

open Asymptotics Filter Metric Topology

section RegularFamily

/-- Balanced two-domain order contrast readout
`\Delta_E(A, B; K) = \langle g_E, \theta_{A^{K/2} B^{K/2}} - \theta_{B^{K/2} A^{K/2}} \rangle`
for domains `A, B`, half-window `h = K / 2`, and evaluation vector `g_E`. -/
noncomputable def balancedObservable {Domain : Type*} {Θ : Type*}
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
    (θWord : List Domain → Θ) (gE : Θ) (A B : Domain) (h : ℕ) : ℝ :=
  @inner ℝ Θ _ gE (θWord (List.replicate h A ++ List.replicate h B) -
    θWord (List.replicate h B ++ List.replicate h A))

/-- Sequential composition of domain step maps `F` along a word `w` starting from `z₀`. -/
def composeWord {Domain Z : Type*} (F : Domain → ℝ → Z → Z) (η : ℝ) : List Domain → Z → Z
  | [], z => z
  | D :: w, z => composeWord F η w (F D η z)

@[simp]
theorem composeWord_nil {Domain Z : Type*} (F : Domain → ℝ → Z → Z) (η : ℝ) (z : Z) :
    composeWord F η [] z = z := by
  rfl

@[simp]
theorem composeWord_cons {Domain Z : Type*} (F : Domain → ℝ → Z → Z) (η : ℝ)
    (D : Domain) (w : List Domain) (z : Z) :
    composeWord F η (D :: w) z = composeWord F η w (F D η z) := by
  rfl

theorem composeWord_append {Domain Z : Type*} (F : Domain → ℝ → Z → Z) (η : ℝ)
    (w₁ w₂ : List Domain) (z : Z) :
    composeWord F η (w₁ ++ w₂) z = composeWord F η w₂ (composeWord F η w₁ z) := by
  induction w₁ generalizing z with
  | nil => rfl
  | cons D w₁ ih => simp [composeWord, ih]

variable {Domain : Type*} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A regular optimizer family satisfies `F_D^\eta(z) = z + \eta X_D(z) + O(\eta^2)` uniformly
on a ball around the measurement state `z₀`, with locally Lipschitz generators `X_D`. -/
structure IsRegularOptimizerFamily (F : Domain → ℝ → Z → Z) (X : Domain → Z → Z)
    (z₀ : Z) where
  /-- Neighborhood radius around `z₀`. -/
  radius : ℝ
  /-- Positivity of neighborhood radius. -/
  radius_pos : 0 < radius
  /-- Step-size bound `|\eta| \le \eta_0`. -/
  etaBound : ℝ
  /-- Positivity of step-size bound. -/
  etaBound_pos : 0 < etaBound
  /-- Uniform quadratic remainder constant per domain. -/
  remConst : Domain → ℝ
  /-- Nonnegativity of remainder constant. -/
  remConst_nonneg : ∀ D, 0 ≤ remConst D
  /-- Uniform local Lipschitz constant of `X_D`. -/
  lipConst : Domain → ℝ
  /-- Nonnegativity of Lipschitz constant. -/
  lipConst_nonneg : ∀ D, 0 ≤ lipConst D
  /-- Uniform generator norm bound on `B(z₀, radius)`. -/
  genBound : Domain → ℝ
  /-- Nonnegativity of generator bound. -/
  genBound_nonneg : ∀ D, 0 ≤ genBound D
  /-- Generator bound on the neighborhood. -/
  gen_bound : ∀ D z, z ∈ Metric.ball z₀ radius → ‖X D z‖ ≤ genBound D
  /-- Local Lipschitz regularity of the generator `X_D`. -/
  gen_lip : ∀ D z₁ z₂, z₁ ∈ Metric.ball z₀ radius → z₂ ∈ Metric.ball z₀ radius →
    ‖X D z₁ - X D z₂‖ ≤ lipConst D * ‖z₁ - z₂‖
  /-- Uniform `O(\eta^2)` local expansion remainder bound. -/
  step_remainder : ∀ D η z, |η| ≤ etaBound → z ∈ Metric.ball z₀ radius →
    ‖F D η z - (z + η • X D z)‖ ≤ remConst D * η ^ 2

private lemma norm_sub_le_of_step {F : Domain → ℝ → Z → Z} {X : Domain → Z → Z} {z₀ : Z}
    (hreg : IsRegularOptimizerFamily F X z₀) {D : Domain} {η : ℝ} {z : Z}
    (hη : |η| ≤ hreg.etaBound) (hz : z ∈ Metric.ball z₀ hreg.radius) :
    ‖F D η z - z‖ ≤ (hreg.genBound D + hreg.remConst D * hreg.etaBound) * |η| := by
  have h1 : F D η z - z = (F D η z - (z + η • X D z)) + η • X D z := by abel
  have h2 := hreg.step_remainder D η z hη hz
  have h3 := hreg.gen_bound D z hz
  have h4 : ‖η • X D z‖ ≤ |η| * hreg.genBound D := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left h3 (abs_nonneg η)
  have h5 : hreg.remConst D * η ^ 2 ≤ hreg.remConst D * hreg.etaBound * |η| := by
    have hsq : η ^ 2 = |η| * |η| := by rw [← sq_abs, sq]
    rw [hsq]
    calc hreg.remConst D * (|η| * |η|)
        = hreg.remConst D * |η| * |η| := by ring
      _ ≤ hreg.remConst D * hreg.etaBound * |η| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hη (hreg.remConst_nonneg D)) (abs_nonneg η)
  calc ‖F D η z - z‖
      ≤ ‖F D η z - (z + η • X D z)‖ + ‖η • X D z‖ := by rw [h1]; exact norm_add_le _ _
    _ ≤ hreg.remConst D * η ^ 2 + |η| * hreg.genBound D := add_le_add h2 h4
    _ ≤ hreg.remConst D * hreg.etaBound * |η| + |η| * hreg.genBound D :=
        add_le_add h5 le_rfl
    _ = (hreg.genBound D + hreg.remConst D * hreg.etaBound) * |η| := by ring

/-- Along any word `w`, a regular optimizer family expands to first order as the flat multiset
sum `z₀ + \eta \sum_{D \in w} X_D(z₀) + O(\eta^2)`. -/
theorem regular_orbit_expansion {F : Domain → ℝ → Z → Z} {X : Domain → Z → Z} {z₀ : Z}
    (hreg : IsRegularOptimizerFamily F X z₀) (w : List Domain) :
    (fun η : ℝ => composeWord F η w z₀ - (z₀ + η • (w.map fun D => X D z₀).sum))
      =O[𝓝 0] fun η : ℝ => η ^ 2 := by
  have hstay : ∀ u : List Domain, ∃ M ≥ 0, ∀ η : ℝ, |η| ≤ hreg.etaBound →
      M * |η| < hreg.radius → ‖composeWord F η u z₀ - z₀‖ ≤ M * |η| := by
    intro u
    induction u using List.reverseRecOn with
    | nil => exact ⟨0, le_rfl, fun _ _ _ => by simp⟩
    | append_singleton u d ihu =>
      rcases ihu with ⟨M, hM, hMu⟩
      let S := hreg.genBound d + hreg.remConst d * hreg.etaBound
      have hS : 0 ≤ S := add_nonneg (hreg.genBound_nonneg d)
        (mul_nonneg (hreg.remConst_nonneg d) hreg.etaBound_pos.le)
      refine ⟨M + S, add_nonneg hM hS, fun η hη hrad => ?_⟩
      have hrad₁ : M * |η| < hreg.radius := by nlinarith [abs_nonneg η]
      have hu_norm := hMu η hη hrad₁
      have hu_ball : composeWord F η u z₀ ∈ Metric.ball z₀ hreg.radius := by
        rw [Metric.mem_ball, dist_eq_norm]
        exact lt_of_le_of_lt hu_norm hrad₁
      rw [composeWord_append, composeWord_cons, composeWord_nil]
      have hstep := norm_sub_le_of_step (D := d) hreg hη hu_ball
      calc ‖F d η (composeWord F η u z₀) - z₀‖
          ≤ ‖F d η (composeWord F η u z₀) - composeWord F η u z₀‖ +
            ‖composeWord F η u z₀ - z₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ S * |η| + M * |η| := add_le_add hstep hu_norm
        _ = (M + S) * |η| := by ring
  have hquad : ∀ u : List Domain, ∃ C ≥ 0, ∃ δ > 0, ∀ η : ℝ, |η| ≤ δ →
      ‖composeWord F η u z₀ - (z₀ + η • (u.map fun d => X d z₀).sum)‖ ≤ C * η ^ 2 := by
    intro u
    induction u using List.reverseRecOn with
    | nil =>
      exact ⟨0, le_rfl, 1, zero_lt_one, fun _ _ => by simp⟩
    | append_singleton u d ihu =>
      rcases ihu with ⟨C₁, hC₁, δ₁, hδ₁, hCu⟩
      rcases hstay u with ⟨M, hM, hMu⟩
      let δ := min (min δ₁ hreg.etaBound) (hreg.radius / (2 * (M + 1)))
      have hδ : 0 < δ := by
        refine lt_min (lt_min hδ₁ hreg.etaBound_pos) ?_
        exact div_pos hreg.radius_pos (by positivity)
      have hC' : 0 ≤ C₁ + hreg.lipConst d * M + hreg.remConst d :=
        add_nonneg (add_nonneg hC₁ (mul_nonneg (hreg.lipConst_nonneg d) hM))
          (hreg.remConst_nonneg d)
      refine ⟨C₁ + hreg.lipConst d * M + hreg.remConst d, hC', δ, hδ, fun η hη => ?_⟩
      have hη₁ : |η| ≤ δ₁ := le_trans hη (le_trans (min_le_left _ _) (min_le_left _ _))
      have hη₂ : |η| ≤ hreg.etaBound :=
        le_trans hη (le_trans (min_le_left _ _) (min_le_right _ _))
      have hη₃ : |η| ≤ hreg.radius / (2 * (M + 1)) := le_trans hη (min_le_right _ _)
      have hrad : M * |η| < hreg.radius := by
        have h1 : (M + 1) * |η| ≤ hreg.radius / 2 := by
          rw [le_div_iff₀ (by positivity)] at hη₃
          linarith
        nlinarith [abs_nonneg η, hreg.radius_pos]
      have hu_norm := hMu η hη₂ hrad
      have hu_ball : composeWord F η u z₀ ∈ Metric.ball z₀ hreg.radius := by
        rw [Metric.mem_ball, dist_eq_norm]
        exact lt_of_le_of_lt hu_norm hrad
      let zu := composeWord F η u z₀
      let Lu := (u.map fun e => X e z₀).sum
      have hid : composeWord F η (u ++ [d]) z₀ -
            (z₀ + η • ((u ++ [d]).map fun e => X e z₀).sum) =
          (F d η zu - (zu + η • X d zu)) + η • (X d zu - X d z₀) +
            (zu - (z₀ + η • Lu)) := by
        rw [composeWord_append, composeWord_cons, composeWord_nil, List.map_append,
          List.sum_append, List.map_singleton, List.sum_singleton, smul_add, smul_sub]
        abel
      have hterm1 : ‖F d η zu - (zu + η • X d zu)‖ ≤ hreg.remConst d * η ^ 2 :=
        hreg.step_remainder d η zu hη₂ hu_ball
      have hterm2 : ‖η • (X d zu - X d z₀)‖ ≤ hreg.lipConst d * M * η ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs]
        have hlip := hreg.gen_lip d zu z₀ hu_ball (Metric.mem_ball_self hreg.radius_pos)
        calc |η| * ‖X d zu - X d z₀‖
            ≤ |η| * (hreg.lipConst d * ‖zu - z₀‖) :=
              mul_le_mul_of_nonneg_left hlip (abs_nonneg η)
          _ ≤ |η| * (hreg.lipConst d * (M * |η|)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hu_norm (hreg.lipConst_nonneg d)) (abs_nonneg η)
          _ = hreg.lipConst d * (M * (|η| * |η|)) := by ring
          _ = hreg.lipConst d * M * η ^ 2 := by rw [← sq, sq_abs]; ring
      have hterm3 : ‖zu - (z₀ + η • Lu)‖ ≤ C₁ * η ^ 2 := hCu η hη₁
      rw [hid]
      calc ‖(F d η zu - (zu + η • X d zu)) + η • (X d zu - X d z₀) + (zu - (z₀ + η • Lu))‖
          ≤ ‖(F d η zu - (zu + η • X d zu)) + η • (X d zu - X d z₀)‖ + ‖zu - (z₀ + η • Lu)‖ :=
            norm_add_le _ _
        _ ≤ (‖F d η zu - (zu + η • X d zu)‖ + ‖η • (X d zu - X d z₀)‖) + ‖zu - (z₀ + η • Lu)‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ ≤ (hreg.remConst d * η ^ 2 + hreg.lipConst d * M * η ^ 2) + C₁ * η ^ 2 :=
            add_le_add (add_le_add hterm1 hterm2) hterm3
        _ = (C₁ + hreg.lipConst d * M + hreg.remConst d) * η ^ 2 := by ring
  rcases hquad w with ⟨C, _, δ, hδ, hC⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Eventually.mono (Metric.ball_mem_nhds 0 hδ) fun η hη => ?_⟩
  change η ∈ Metric.ball 0 δ at hη
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hη
  rw [Real.norm_of_nonneg (sq_nonneg η)]
  exact hC η hη.le

/-- **Proposition 1** (`prop:regular-commutator`): If `F` is a regular optimizer family and
`w, w'` contain the same multiset of domains (`w.Perm w'`), then their endpoint difference is
`O(\eta^2)`. -/
theorem regular_equal_multiset_cancellation {F : Domain → ℝ → Z → Z} {X : Domain → Z → Z} {z₀ : Z}
    (hreg : IsRegularOptimizerFamily F X z₀) {w w' : List Domain} (hperm : w.Perm w') :
    (fun η : ℝ => composeWord F η w z₀ - composeWord F η w' z₀)
      =O[𝓝 0] fun η : ℝ => η ^ 2 := by
  have hw := regular_orbit_expansion hreg w
  have hw' := regular_orbit_expansion hreg w'
  have hsum : (w.map fun D => X D z₀).sum = (w'.map fun D => X D z₀).sum :=
    (hperm.map _).sum_eq
  have hsub := hw.sub hw'
  convert hsub using 1
  ext η
  rw [hsum]
  abel

/-- Second-order regular expansion `F_D^\eta(z) = z + \eta X_D(z) + \eta^2 Y_D(z) + O(\eta^3)`
around `z₀` with `C^1`/quadratic-remainder generators `X_D` and locally Lipschitz `Y_D`
(Appendix A.1). -/
structure IsSecondOrderRegular (F : Domain → ℝ → Z → Z) (X Y : Domain → Z → Z)
    (DX : Domain → Z →L[ℝ] Z) (z₀ : Z) where
  /-- Neighborhood radius around `z₀`. -/
  radius : ℝ
  /-- Positivity of neighborhood radius. -/
  radius_pos : 0 < radius
  /-- Step-size bound `|\eta| \le \eta_0`. -/
  etaBound : ℝ
  /-- Positivity of step-size bound. -/
  etaBound_pos : 0 < etaBound
  /-- Cubic remainder constant for `F_D^\eta`. -/
  remConst : Domain → ℝ
  /-- Nonnegativity of remainder constant. -/
  remConst_nonneg : ∀ D, 0 ≤ remConst D
  /-- Quadratic Taylor remainder constant for `X_D`. -/
  quadConst : Domain → ℝ
  /-- Nonnegativity of Taylor remainder constant. -/
  quadConst_nonneg : ∀ D, 0 ≤ quadConst D
  /-- Local Lipschitz constant for `Y_D`. -/
  lipY : Domain → ℝ
  /-- Nonnegativity of Lipschitz constant for `Y_D`. -/
  lipY_nonneg : ∀ D, 0 ≤ lipY D
  /-- Fréchet derivative witness for `X_D` at `z₀`. -/
  fderiv_X : ∀ D, HasFDerivAt (X D) (DX D) z₀
  /-- Second-order Taylor bound for `X_D` around `z₀`. -/
  taylor_X : ∀ D z, z ∈ Metric.ball z₀ radius →
    ‖X D z - X D z₀ - DX D (z - z₀)‖ ≤ quadConst D * ‖z - z₀‖ ^ 2
  /-- Local Lipschitz bound for `Y_D` at `z₀`. -/
  lip_Y : ∀ D z, z ∈ Metric.ball z₀ radius →
    ‖Y D z - Y D z₀‖ ≤ lipY D * ‖z - z₀‖
  /-- Uniform `O(|\eta|^3)` local step expansion remainder bound. -/
  step_remainder : ∀ D η z, |η| ≤ etaBound → z ∈ Metric.ball z₀ radius →
    ‖F D η z - (z + η • X D z + (η ^ 2) • Y D z)‖ ≤ remConst D * |η| ^ 3

/-- **Proposition 1 (commutator clause)** & Appendix A.1 (`app:proofs`): For a two-step swap
of second-order regular maps,
`F_B^\eta(F_A^\eta(z₀)) - F_A^\eta(F_B^\eta(z₀))` equals
`\eta^2 (\mathrm{D}X_B(z₀)[X_A(z₀)] - \mathrm{D}X_A(z₀)[X_B(z₀)]) + O(\eta^3)`. -/
theorem regular_two_step_commutator {F : Domain → ℝ → Z → Z} {X Y : Domain → Z → Z}
    {DX : Domain → Z →L[ℝ] Z} {z₀ : Z}
    (hreg : IsSecondOrderRegular F X Y DX z₀) (A B : Domain) :
    (fun η : ℝ => F B η (F A η z₀) - F A η (F B η z₀) -
      (η ^ 2) • (DX B (X A z₀) - DX A (X B z₀)))
      =O[𝓝 0] fun η : ℝ => |η| ^ 3 := by
  have single_step : ∀ C D : Domain,
      (fun η : ℝ => F D η (F C η z₀) -
        (z₀ + η • (X C z₀ + X D z₀) + (η ^ 2) • (Y C z₀ + Y D z₀ + DX D (X C z₀))))
        =O[𝓝 0] fun η : ℝ => |η| ^ 3 := by
    intro C D
    let S := ‖X C z₀‖ + ‖Y C z₀‖ * hreg.etaBound + hreg.remConst C * hreg.etaBound ^ 2
    have hS : 0 ≤ S := add_nonneg (add_nonneg (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) hreg.etaBound_pos.le))
      (mul_nonneg (hreg.remConst_nonneg C) (sq_nonneg _))
    let Q := ‖Y C z₀‖ + hreg.remConst C * hreg.etaBound
    have hQ : 0 ≤ Q := add_nonneg (norm_nonneg _)
      (mul_nonneg (hreg.remConst_nonneg C) hreg.etaBound_pos.le)
    let δ₀ := min (min hreg.etaBound 1) (hreg.radius / (2 * (S + 1)))
    have hδ₀ : 0 < δ₀ := by
      refine lt_min (lt_min hreg.etaBound_pos zero_lt_one) ?_
      exact div_pos hreg.radius_pos (by positivity)
    have hbound1 : ∀ η : ℝ, |η| ≤ δ₀ → ‖F C η z₀ - z₀‖ ≤ S * |η| := by
      intro η hη
      have hη1 : |η| ≤ hreg.etaBound := le_trans hη (le_trans (min_le_left _ _) (min_le_left _ _))
      have hrem := hreg.step_remainder C η z₀ hη1 (Metric.mem_ball_self hreg.radius_pos)
      have hid : F C η z₀ - z₀ =
          (F C η z₀ - (z₀ + η • X C z₀ + (η ^ 2) • Y C z₀)) + η • X C z₀ + (η ^ 2) • Y C z₀ := by
        abel
      have hsq : η ^ 2 ≤ hreg.etaBound * |η| := by
        rw [← sq_abs, sq]
        exact mul_le_mul_of_nonneg_right hη1 (abs_nonneg η)
      have hcub : |η| ^ 3 ≤ hreg.etaBound ^ 2 * |η| := by
        have : |η| ^ 3 = |η| ^ 2 * |η| := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg η) hη1 2) (abs_nonneg η)
      rw [hid]
      have htri :
          ‖(F C η z₀ - (z₀ + η • X C z₀ + (η ^ 2) • Y C z₀)) +
            η • X C z₀ + (η ^ 2) • Y C z₀‖ ≤
          ‖F C η z₀ - (z₀ + η • X C z₀ + (η ^ 2) • Y C z₀)‖ +
            ‖η • X C z₀‖ + ‖(η ^ 2) • Y C z₀‖ :=
        le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
      have h123 : ‖F C η z₀ - (z₀ + η • X C z₀ + (η ^ 2) • Y C z₀)‖ +
            ‖η • X C z₀‖ + ‖(η ^ 2) • Y C z₀‖ ≤
          hreg.remConst C * |η| ^ 3 + |η| * ‖X C z₀‖ + η ^ 2 * ‖Y C z₀‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg η)]
        exact add_le_add (add_le_add hrem le_rfl) le_rfl
      have hterm1 : hreg.remConst C * |η| ^ 3 ≤ hreg.remConst C * (hreg.etaBound ^ 2 * |η|) :=
        mul_le_mul_of_nonneg_left hcub (hreg.remConst_nonneg C)
      have hterm3 : η ^ 2 * ‖Y C z₀‖ ≤ (hreg.etaBound * |η|) * ‖Y C z₀‖ :=
        mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
      calc ‖(F C η z₀ - (z₀ + η • X C z₀ + (η ^ 2) • Y C z₀)) + η • X C z₀ + (η ^ 2) • Y C z₀‖
          ≤ hreg.remConst C * |η| ^ 3 + |η| * ‖X C z₀‖ + η ^ 2 * ‖Y C z₀‖ := le_trans htri h123
        _ ≤ hreg.remConst C * (hreg.etaBound ^ 2 * |η|) + |η| * ‖X C z₀‖ +
              (hreg.etaBound * |η|) * ‖Y C z₀‖ :=
            add_le_add (add_le_add hterm1 le_rfl) hterm3
        _ = S * |η| := by dsimp [S]; ring
    have hbound2 : ∀ η : ℝ, |η| ≤ δ₀ → ‖F C η z₀ - (z₀ + η • X C z₀)‖ ≤ Q * |η| ^ 2 := by
      intro η hη
      have hη1 : |η| ≤ hreg.etaBound := le_trans hη (le_trans (min_le_left _ _) (min_le_left _ _))
      have hrem := hreg.step_remainder C η z₀ hη1 (Metric.mem_ball_self hreg.radius_pos)
      have hid : F C η z₀ - (z₀ + η • X C z₀) =
          (F C η z₀ - (z₀ + η • X C z₀ + (η ^ 2) • Y C z₀)) + (η ^ 2) • Y C z₀ := by abel
      have hcub : |η| ^ 3 ≤ hreg.etaBound * |η| ^ 2 := by
        have : |η| ^ 3 = |η| * |η| ^ 2 := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right hη1 (sq_nonneg _)
      rw [hid]
      have h12 : ‖(F C η z₀ - (z₀ + η • X C z₀ + (η ^ 2) • Y C z₀)) + (η ^ 2) • Y C z₀‖ ≤
          hreg.remConst C * |η| ^ 3 + η ^ 2 * ‖Y C z₀‖ := by
        refine le_trans (norm_add_le _ _) ?_
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg η)]
        exact add_le_add hrem le_rfl
      have hterm1 : hreg.remConst C * |η| ^ 3 ≤ hreg.remConst C * (hreg.etaBound * |η| ^ 2) :=
        mul_le_mul_of_nonneg_left hcub (hreg.remConst_nonneg C)
      calc ‖(F C η z₀ - (z₀ + η • X C z₀ + (η ^ 2) • Y C z₀)) + (η ^ 2) • Y C z₀‖
          ≤ hreg.remConst C * |η| ^ 3 + η ^ 2 * ‖Y C z₀‖ := h12
        _ ≤ hreg.remConst C * (hreg.etaBound * |η| ^ 2) + η ^ 2 * ‖Y C z₀‖ :=
            add_le_add hterm1 le_rfl
        _ = Q * |η| ^ 2 := by rw [sq_abs]; dsimp [Q]; ring
    let K := hreg.remConst D + hreg.remConst C + ‖DX D‖ * Q +
        hreg.quadConst D * S ^ 2 + hreg.lipY D * S
    rw [Asymptotics.isBigO_iff]
    refine ⟨K, Eventually.mono (Metric.ball_mem_nhds 0 hδ₀) fun η hη => ?_⟩
    change η ∈ Metric.ball 0 δ₀ at hη
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hη
    have hηle : |η| ≤ δ₀ := hη.le
    have hη1 : |η| ≤ hreg.etaBound :=
      le_trans hηle (le_trans (min_le_left _ _) (min_le_left _ _))
    have hη3 : |η| ≤ hreg.radius / (2 * (S + 1)) := le_trans hηle (min_le_right _ _)
    have hrad : S * |η| < hreg.radius := by
      have h1 : (S + 1) * |η| ≤ hreg.radius / 2 := by
        rw [le_div_iff₀ (by positivity)] at hη3
        linarith
      nlinarith [abs_nonneg η, hreg.radius_pos]
    let z₁ := F C η z₀
    have hz₁_norm : ‖z₁ - z₀‖ ≤ S * |η| := hbound1 η hηle
    have hz₁_ball : z₁ ∈ Metric.ball z₀ hreg.radius := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_le_of_lt hz₁_norm hrad
    have hdecomp : F D η z₁ -
          (z₀ + η • (X C z₀ + X D z₀) + (η ^ 2) • (Y C z₀ + Y D z₀ + DX D (X C z₀))) =
        (F D η z₁ - (z₁ + η • X D z₁ + (η ^ 2) • Y D z₁)) +
        (z₁ - (z₀ + η • X C z₀ + (η ^ 2) • Y C z₀)) +
        η • DX D (z₁ - (z₀ + η • X C z₀)) +
        η • (X D z₁ - X D z₀ - DX D (z₁ - z₀)) +
        (η ^ 2) • (Y D z₁ - Y D z₀) := by
      have hlin : DX D (z₁ - z₀) = DX D (z₁ - (z₀ + η • X C z₀)) + η • DX D (X C z₀) := by
        have : z₁ - z₀ = (z₁ - (z₀ + η • X C z₀)) + η • X C z₀ := by abel
        rw [this, map_add, map_smul]
      have hsmul_lin : η • DX D (z₁ - z₀) =
          η • DX D (z₁ - (z₀ + η • X C z₀)) + (η ^ 2) • DX D (X C z₀) := by
        rw [hlin, smul_add, smul_smul, sq]
      simp only [smul_add, smul_sub]
      rw [hsmul_lin]
      abel
    have ht1 : ‖F D η z₁ - (z₁ + η • X D z₁ + (η ^ 2) • Y D z₁)‖ ≤ hreg.remConst D * |η| ^ 3 :=
      hreg.step_remainder D η z₁ hη1 hz₁_ball
    have ht2 : ‖z₁ - (z₀ + η • X C z₀ + (η ^ 2) • Y C z₀)‖ ≤ hreg.remConst C * |η| ^ 3 :=
      hreg.step_remainder C η z₀ hη1 (Metric.mem_ball_self hreg.radius_pos)
    have ht3 : ‖η • DX D (z₁ - (z₀ + η • X C z₀))‖ ≤ ‖DX D‖ * Q * |η| ^ 3 := by
      rw [norm_smul, Real.norm_eq_abs]
      have h1 := le_trans ((DX D).le_opNorm _)
        (mul_le_mul_of_nonneg_left (hbound2 η hηle) (norm_nonneg _))
      calc |η| * ‖DX D (z₁ - (z₀ + η • X C z₀))‖
          ≤ |η| * (‖DX D‖ * (Q * |η| ^ 2)) := mul_le_mul_of_nonneg_left h1 (abs_nonneg η)
        _ = ‖DX D‖ * Q * |η| ^ 3 := by ring
    have ht4 : ‖η • (X D z₁ - X D z₀ - DX D (z₁ - z₀))‖ ≤
        hreg.quadConst D * S ^ 2 * |η| ^ 3 := by
      rw [norm_smul, Real.norm_eq_abs]
      have h1 := hreg.taylor_X D z₁ hz₁_ball
      have h2 : ‖z₁ - z₀‖ ^ 2 ≤ (S * |η|) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hz₁_norm 2
      calc |η| * ‖X D z₁ - X D z₀ - DX D (z₁ - z₀)‖
          ≤ |η| * (hreg.quadConst D * ‖z₁ - z₀‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg η)
        _ ≤ |η| * (hreg.quadConst D * (S * |η|) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h2 (hreg.quadConst_nonneg D)) (abs_nonneg η)
        _ = hreg.quadConst D * S ^ 2 * |η| ^ 3 := by ring
    have ht5 : ‖(η ^ 2) • (Y D z₁ - Y D z₀)‖ ≤ hreg.lipY D * S * |η| ^ 3 := by
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg η), ← sq_abs]
      have h1 := hreg.lip_Y D z₁ hz₁_ball
      calc |η| ^ 2 * ‖Y D z₁ - Y D z₀‖
          ≤ |η| ^ 2 * (hreg.lipY D * ‖z₁ - z₀‖) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ ≤ |η| ^ 2 * (hreg.lipY D * (S * |η|)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hz₁_norm (hreg.lipY_nonneg D)) (sq_nonneg _)
        _ = hreg.lipY D * S * |η| ^ 3 := by ring
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg η) 3), hdecomp]
    have htri5 :
        ‖(F D η z₁ - (z₁ + η • X D z₁ + (η ^ 2) • Y D z₁)) +
          (z₁ - (z₀ + η • X C z₀ + (η ^ 2) • Y C z₀)) +
          η • DX D (z₁ - (z₀ + η • X C z₀)) +
          η • (X D z₁ - X D z₀ - DX D (z₁ - z₀)) +
          (η ^ 2) • (Y D z₁ - Y D z₀)‖ ≤
        ‖F D η z₁ - (z₁ + η • X D z₁ + (η ^ 2) • Y D z₁)‖ +
          ‖z₁ - (z₀ + η • X C z₀ + (η ^ 2) • Y C z₀)‖ +
          ‖η • DX D (z₁ - (z₀ + η • X C z₀))‖ +
          ‖η • (X D z₁ - X D z₀ - DX D (z₁ - z₀))‖ +
          ‖(η ^ 2) • (Y D z₁ - Y D z₀)‖ := by
      refine le_trans (norm_add_le _ _) (add_le_add (le_trans (norm_add_le _ _)
        (add_le_add (le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl))
          le_rfl)) le_rfl)
    have hsum5 := add_le_add (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4) ht5
    have hKeq : hreg.remConst D * |η| ^ 3 + hreg.remConst C * |η| ^ 3 + ‖DX D‖ * Q * |η| ^ 3 +
        hreg.quadConst D * S ^ 2 * |η| ^ 3 + hreg.lipY D * S * |η| ^ 3 = K * |η| ^ 3 := by
      dsimp [K]; ring
    exact le_trans htri5 (hKeq ▸ hsum5)
  have hAB := single_step A B
  have hBA := single_step B A
  have hsub := hAB.sub hBA
  convert hsub using 1
  ext η
  rw [add_comm (X A z₀) (X B z₀), add_comm (Y A z₀) (Y B z₀)]
  simp only [smul_add, smul_sub]
  abel

end RegularFamily

section LiftedStateClock

/-- Lifted-state fixed-clock optimizer dynamics (`eq:lifted-map`, `eq:frozen-replay-xi`):
`s_{t+1} = s_t + 1`, `\xi_{t+1} = G_D(s_t, \xi_t, \theta_t)`,
`\theta_{t+1} = \theta_t + \eta U_D(s_{t+1}, \xi_{t+1}, \theta_t) + R_D^\eta(s_t, \xi_t, \theta_t)`,
with `\eta`-independent leading maps `G_D` and `U_D` locally Lipschitz in continuous arguments. -/
structure FixedClockSystem (Domain Θ Ξ : Type*) where
  /-- Fixed-clock state transition map `G_D(s, \xi, \theta)`. -/
  G : Domain → ℕ → Ξ → Θ → Ξ
  /-- Parameter update map `U_D(s', \xi', \theta)`. -/
  U : Domain → ℕ → Ξ → Θ → Θ
  /-- Higher-order parameter remainder map `R_D^\eta(s, \xi, \theta)`. -/
  rem : Domain → ℝ → ℕ → Ξ → Θ → Θ

variable {Domain Θ Ξ : Type*}

/-- Joint trajectory `(s_K, \xi_K, \theta_K)` of a fixed-clock system along a word `w` starting
from `(s₀, \xi₀, \theta₀)` at step size `\eta`. -/
def liftedRun [Add Θ] [SMul ℝ Θ] (sys : FixedClockSystem Domain Θ Ξ) (η : ℝ) :
    List Domain → ℕ × Ξ × Θ → ℕ × Ξ × Θ
  | [], state => state
  | D :: w, (s, ξ, θ) =>
    let s' := s + 1
    let ξ' := sys.G D s ξ θ
    let θ' := θ + η • sys.U D s' ξ' θ + sys.rem D η s ξ θ
    liftedRun sys η w (s', ξ', θ')

/-- Frozen-parameter optimizer-state replay `\xi^0_t(w)` (`eq:frozen-replay-xi`) starting from
`(s₀, \xi₀)` with parameters pinned at `\theta₀`. -/
def frozenReplay (sys : FixedClockSystem Domain Θ Ξ) (θ₀ : Θ) :
    List Domain → ℕ × Ξ → ℕ × Ξ
  | [], st => st
  | D :: w, (s, ξ) => frozenReplay sys θ₀ w (s + 1, sys.G D s ξ θ₀)

private lemma frozenReplay_fst (sys : FixedClockSystem Domain Θ Ξ) (θ₀ : Θ)
    (w : List Domain) (s : ℕ) (ξ : Ξ) :
    (frozenReplay sys θ₀ w (s, ξ)).1 = s + w.length := by
  induction w generalizing s ξ with
  | nil => simp [frozenReplay]
  | cons D w ih =>
    simp only [frozenReplay, List.length_cons, ih]
    omega

private lemma liftedRun_fst [Add Θ] [SMul ℝ Θ] (sys : FixedClockSystem Domain Θ Ξ) (η : ℝ)
    (w : List Domain) (s : ℕ) (ξ : Ξ) (θ : Θ) :
    (liftedRun sys η w (s, ξ, θ)).1 = s + w.length := by
  induction w generalizing s ξ θ with
  | nil => simp [liftedRun]
  | cons D w ih =>
    simp only [liftedRun, List.length_cons, ih]
    omega

variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup Ξ]

/-- First-order frozen-parameter displacement sum `\sum_{t=1}^K U_{w_t}(\xi^0_t(w), \theta_0)`. -/
def frozenFirstCoeff (sys : FixedClockSystem Domain Θ Ξ) (θ₀ : Θ) :
    List Domain → ℕ × Ξ → Θ
  | [], _ => 0
  | D :: w, (s, ξ) =>
    let s' := s + 1
    let ξ' := sys.G D s ξ θ₀
    sys.U D s' ξ' θ₀ + frozenFirstCoeff sys θ₀ w (s', ξ')

/-- First-order replay contrast functional `\Lambda_{w, w'}(u)` (`eq:lifted-contrast`) for a
continuous linear readout `u : \Theta \toL[\mathbb{R}] \mathbb{R}`. -/
def replayContrast (sys : FixedClockSystem Domain Θ Ξ) (s₀ : ℕ) (ξ₀ : Ξ) (θ₀ : Θ)
    (w w' : List Domain) (u : Θ →L[ℝ] ℝ) : ℝ :=
  u (frozenFirstCoeff sys θ₀ w (s₀, ξ₀) - frozenFirstCoeff sys θ₀ w' (s₀, ξ₀))

/-- Smoothness and local boundedness hypotheses of **Theorem 1** (`thm:fixed-clock-singularity`)
along a finite window of length `K` around `(s₀, \xi₀, \theta₀)`. -/
structure IsRegularFixedClockWindow (sys : FixedClockSystem Domain Θ Ξ)
    (s₀ : ℕ) (ξ₀ : Ξ) (θ₀ : Θ) (K : ℕ) where
  /-- Neighborhood radius around `(ξ₀, θ₀)`. -/
  radius : ℝ
  /-- Positivity of neighborhood radius. -/
  radius_pos : 0 < radius
  /-- Step-size bound `|\eta| \le \eta_0`. -/
  etaBound : ℝ
  /-- Positivity of step-size bound. -/
  etaBound_pos : 0 < etaBound
  /-- Uniform Lipschitz constant for `G_D`. -/
  lipG : ℝ
  /-- Nonnegativity of `lipG`. -/
  lipG_nonneg : 0 ≤ lipG
  /-- Uniform Lipschitz constant for `U_D`. -/
  lipU : ℝ
  /-- Nonnegativity of `lipU`. -/
  lipU_nonneg : 0 ≤ lipU
  /-- Uniform norm bound on `U_D` on `B(ξ₀, radius) × B(θ₀, radius)`. -/
  boundU : ℝ
  /-- Nonnegativity of `boundU`. -/
  boundU_nonneg : 0 ≤ boundU
  /-- Quadratic remainder bound constant for `rem`. -/
  remConst : ℝ
  /-- Nonnegativity of `remConst`. -/
  remConst_nonneg : 0 ≤ remConst
  /-- Frozen trajectory stays inside `B(ξ₀, radius / 2)` for all words of length `≤ K`. -/
  frozen_in_ball : ∀ (w : List Domain) (k : ℕ), w.length ≤ K → k ≤ w.length →
    (frozenReplay sys θ₀ (w.take k) (s₀, ξ₀)).2 ∈ Metric.ball ξ₀ (radius / 2)
  /-- Local Lipschitz continuity of `G_D` in `(ξ, θ)`. -/
  G_lip : ∀ D s ξ₁ ξ₂ θ₁ θ₂, s ≤ s₀ + K →
    ξ₁ ∈ Metric.ball ξ₀ radius → ξ₂ ∈ Metric.ball ξ₀ radius →
    θ₁ ∈ Metric.ball θ₀ radius → θ₂ ∈ Metric.ball θ₀ radius →
    ‖sys.G D s ξ₁ θ₁ - sys.G D s ξ₂ θ₂‖ ≤ lipG * (‖ξ₁ - ξ₂‖ + ‖θ₁ - θ₂‖)
  /-- Local Lipschitz continuity of `U_D` in `(ξ, θ)`. -/
  U_lip : ∀ D s ξ₁ ξ₂ θ₁ θ₂, s ≤ s₀ + K + 1 →
    ξ₁ ∈ Metric.ball ξ₀ radius → ξ₂ ∈ Metric.ball ξ₀ radius →
    θ₁ ∈ Metric.ball θ₀ radius → θ₂ ∈ Metric.ball θ₀ radius →
    ‖sys.U D s ξ₁ θ₁ - sys.U D s ξ₂ θ₂‖ ≤ lipU * (‖ξ₁ - ξ₂‖ + ‖θ₁ - θ₂‖)
  /-- Local uniform bound on `‖U_D‖`. -/
  U_bound : ∀ D s ξ θ, s ≤ s₀ + K + 1 →
    ξ ∈ Metric.ball ξ₀ radius → θ ∈ Metric.ball θ₀ radius →
    ‖sys.U D s ξ θ‖ ≤ boundU
  /-- Local uniform `O(\eta^2)` bound on `‖rem‖`. -/
  rem_bound : ∀ D η s ξ θ, |η| ≤ etaBound → s ≤ s₀ + K →
    ξ ∈ Metric.ball ξ₀ radius → θ ∈ Metric.ball θ₀ radius →
    ‖sys.rem D η s ξ θ‖ ≤ remConst * η ^ 2

/-- **Theorem 1 (part 1, word-uniform version)** (`thm:fixed-clock-singularity`,
`eq:lifted-expansion`, `appendix/A_proofs.tex:23`):
There exist constants `C ≥ 0` and `\eta_0 > 0` independent of `w` and `\eta` such that for every
word `w` of length `≤ K` and every `|\eta| ≤ \eta_0`,
`\|\theta_K(w) - (\theta_0 + \eta \sum_{t=1}^K U_{w_t}(\xi^0_t(w), \theta_0))\| \le C \eta^2`. -/
theorem lifted_state_clock_expansion_uniform {sys : FixedClockSystem Domain Θ Ξ}
    {s₀ : ℕ} {ξ₀ : Ξ} {θ₀ : Θ} {K : ℕ}
    (hwin : IsRegularFixedClockWindow sys s₀ ξ₀ θ₀ K) :
    ∃ C ≥ 0, ∃ η₀ > 0, ∀ {w : List Domain}, w.length ≤ K → ∀ η : ℝ, |η| ≤ η₀ →
      ‖(liftedRun sys η w (s₀, ξ₀, θ₀)).2.2 -
        (θ₀ + η • frozenFirstCoeff sys θ₀ w (s₀, ξ₀))‖ ≤ C * η ^ 2 := by
  let S := hwin.boundU + hwin.remConst * hwin.etaBound
  have hS : 0 ≤ S := by
    have := hwin.boundU_nonneg
    have := hwin.remConst_nonneg
    have := hwin.etaBound_pos.le
    positivity
  have hpref : ∀ k ≤ K, ∃ Mξ ≥ 0, ∃ Mθ ≥ 0, ∃ Cθ ≥ 0, ∃ δ > 0,
      ∀ (w : List Domain), w.length ≤ K → ∀ η : ℝ, |η| ≤ δ →
        let st := liftedRun sys η (w.take k) (s₀, ξ₀, θ₀)
        let fr := frozenReplay sys θ₀ (w.take k) (s₀, ξ₀)
        st.2.1 ∈ Metric.ball ξ₀ hwin.radius ∧
        st.2.2 ∈ Metric.ball θ₀ hwin.radius ∧
        ‖st.2.1 - fr.2‖ ≤ Mξ * |η| ∧
        ‖st.2.2 - θ₀‖ ≤ Mθ * |η| ∧
        ‖st.2.2 - (θ₀ + η • frozenFirstCoeff sys θ₀ (w.take k) (s₀, ξ₀))‖ ≤ Cθ * η ^ 2 := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨0, le_rfl, 0, le_rfl, 0, le_rfl, 1, zero_lt_one, fun w _ _ _ => ?_⟩
      simp [liftedRun, frozenReplay, frozenFirstCoeff, Metric.mem_ball_self hwin.radius_pos]
    | succ k ih =>
      rcases ih (Nat.le_of_succ_le hk) with ⟨Mξ, hMξ, Mθ, hMθ, Cθ, hCθ, δ₁, hδ₁, hih⟩
      let Mξ' := max Mξ (hwin.lipG * (Mξ + Mθ))
      let Mθ' := Mθ + S
      let Cθ' := Cθ + hwin.lipU * (Mξ' + Mθ) + hwin.remConst
      have hMξ' : 0 ≤ Mξ' := le_trans hMξ (le_max_left _ _)
      have hMθ' : 0 ≤ Mθ' := add_nonneg hMθ hS
      have hCθ' : 0 ≤ Cθ' :=
        add_nonneg (add_nonneg hCθ (mul_nonneg hwin.lipU_nonneg (add_nonneg hMξ' hMθ)))
          hwin.remConst_nonneg
      let δ := min (min δ₁ hwin.etaBound) (hwin.radius / (2 * (Mξ' + Mθ' + 1)))
      have hδ : 0 < δ := by
        refine lt_min (lt_min hδ₁ hwin.etaBound_pos) ?_
        exact div_pos hwin.radius_pos (by positivity)
      refine ⟨Mξ', hMξ', Mθ', hMθ', Cθ', hCθ', δ, hδ, fun w hw η hη => ?_⟩
      have hη₁ : |η| ≤ δ₁ := le_trans hη (le_trans (min_le_left _ _) (min_le_left _ _))
      have hη₂ : |η| ≤ hwin.etaBound :=
        le_trans hη (le_trans (min_le_left _ _) (min_le_right _ _))
      have hη₃ : |η| ≤ hwin.radius / (2 * (Mξ' + Mθ' + 1)) := le_trans hη (min_le_right _ _)
      rcases hih w hw η hη₁ with ⟨hξ_ball, hθ_ball, hξ_err, hθ_err, hθ_quad⟩
      by_cases hk_lt : k < w.length
      · let D := w[k]
        have htake : w.take (k + 1) = w.take k ++ [D] := by simp [D]
        have hsmall : (Mξ' + Mθ' + 1) * |η| ≤ hwin.radius / 2 := by
          rw [le_div_iff₀ (by positivity)] at hη₃
          linarith
        have hMξ'_lt : Mξ' * |η| < hwin.radius / 2 := by
          have hle : Mξ' * |η| ≤ (Mξ' + Mθ' + 1) * |η| - |η| := by nlinarith [abs_nonneg η]
          have hsum_le : Mξ' * |η| ≤ hwin.radius / 2 - |η| := by linarith
          by_cases hη0 : |η| = 0
          · rw [hη0, mul_zero]; exact div_pos hwin.radius_pos two_pos
          · have hpos : 0 < |η| := lt_of_le_of_ne (abs_nonneg η) (Ne.symm hη0)
            linarith
        have hMθ'_lt : Mθ' * |η| < hwin.radius := by
          have hle : Mθ' * |η| ≤ (Mξ' + Mθ' + 1) * |η| := by nlinarith [abs_nonneg η]
          linarith [hwin.radius_pos]
        have hlifted_append : ∀ (u : List Domain) (s : ℕ) (ξ : Ξ) (θ : Θ),
            liftedRun sys η (u ++ [D]) (s, ξ, θ) =
              let st := liftedRun sys η u (s, ξ, θ)
              let s' := st.1 + 1
              let ξ' := sys.G D st.1 st.2.1 st.2.2
              (s', ξ', st.2.2 + η • sys.U D s' ξ' st.2.2 + sys.rem D η st.1 st.2.1 st.2.2) := by
          intro u
          induction u with
          | nil => intro s ξ θ; rfl
          | cons e u ihu => intro s ξ θ; exact ihu _ _ _
        have hfrozen_append : ∀ (u : List Domain) (s : ℕ) (ξ : Ξ),
            frozenReplay sys θ₀ (u ++ [D]) (s, ξ) =
              let fr := frozenReplay sys θ₀ u (s, ξ)
              (fr.1 + 1, sys.G D fr.1 fr.2 θ₀) := by
          intro u
          induction u with
          | nil => intro s ξ; rfl
          | cons e u ihu => intro s ξ; exact ihu _ _
        have hcoeff_append : ∀ (u : List Domain) (s : ℕ) (ξ : Ξ),
            frozenFirstCoeff sys θ₀ (u ++ [D]) (s, ξ) =
              frozenFirstCoeff sys θ₀ u (s, ξ) +
                let fr := frozenReplay sys θ₀ u (s, ξ)
                sys.U D (fr.1 + 1) (sys.G D fr.1 fr.2 θ₀) θ₀ := by
          intro u
          induction u with
          | nil => intro s ξ; simp [frozenFirstCoeff, frozenReplay]
          | cons e u ihu =>
            intro s ξ
            simp only [List.cons_append, frozenFirstCoeff, frozenReplay]
            rw [ihu, add_assoc]
        let st := liftedRun sys η (w.take k) (s₀, ξ₀, θ₀)
        let fr := frozenReplay sys θ₀ (w.take k) (s₀, ξ₀)
        have hs_eq : st.1 = s₀ + k := by
          have := liftedRun_fst sys η (w.take k) s₀ ξ₀ θ₀
          simp only [List.length_take, Nat.min_eq_left hk_lt.le] at this
          exact this
        have hfr_s_eq : fr.1 = s₀ + k := by
          have := frozenReplay_fst sys θ₀ (w.take k) s₀ ξ₀
          simp only [List.length_take, Nat.min_eq_left hk_lt.le] at this
          exact this
        have hs_le : st.1 ≤ s₀ + K := by omega
        have hfr_ball_half : fr.2 ∈ Metric.ball ξ₀ (hwin.radius / 2) :=
          hwin.frozen_in_ball w k hw hk_lt.le
        have hfr_ball : fr.2 ∈ Metric.ball ξ₀ hwin.radius := by
          rw [Metric.mem_ball] at hfr_ball_half ⊢
          linarith [hwin.radius_pos]
        have hfr_next_half : sys.G D fr.1 fr.2 θ₀ ∈ Metric.ball ξ₀ (hwin.radius / 2) := by
          have h1 := hwin.frozen_in_ball w (k + 1) hw hk_lt
          rw [htake, hfrozen_append] at h1
          exact h1
        have hfr_next_ball : sys.G D fr.1 fr.2 θ₀ ∈ Metric.ball ξ₀ hwin.radius := by
          rw [Metric.mem_ball] at hfr_next_half ⊢
          linarith [hwin.radius_pos]
        have hξ_next_err : ‖sys.G D st.1 st.2.1 st.2.2 - sys.G D fr.1 fr.2 θ₀‖ ≤ Mξ' * |η| := by
          rw [hs_eq, ← hfr_s_eq]
          have hgl := hwin.G_lip D fr.1 st.2.1 fr.2 st.2.2 θ₀ (by omega)
            hξ_ball hfr_ball hθ_ball (Metric.mem_ball_self hwin.radius_pos)
          have hlip_le : hwin.lipG * (Mξ + Mθ) ≤ Mξ' := le_max_right _ _
          calc ‖sys.G D fr.1 st.2.1 st.2.2 - sys.G D fr.1 fr.2 θ₀‖
              ≤ hwin.lipG * (‖st.2.1 - fr.2‖ + ‖st.2.2 - θ₀‖) := hgl
            _ ≤ hwin.lipG * (Mξ * |η| + Mθ * |η|) :=
                mul_le_mul_of_nonneg_left (add_le_add hξ_err hθ_err) hwin.lipG_nonneg
            _ = hwin.lipG * (Mξ + Mθ) * |η| := by ring
            _ ≤ Mξ' * |η| := mul_le_mul_of_nonneg_right hlip_le (abs_nonneg η)
        have hξ_next_ball : sys.G D st.1 st.2.1 st.2.2 ∈ Metric.ball ξ₀ hwin.radius := by
          rw [Metric.mem_ball, dist_eq_norm] at hfr_next_half ⊢
          calc ‖sys.G D st.1 st.2.1 st.2.2 - ξ₀‖
              ≤ ‖sys.G D st.1 st.2.1 st.2.2 - sys.G D fr.1 fr.2 θ₀‖ +
                ‖sys.G D fr.1 fr.2 θ₀ - ξ₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ < Mξ' * |η| + hwin.radius / 2 := add_lt_add_of_le_of_lt hξ_next_err hfr_next_half
            _ < hwin.radius := by linarith
        have hU_b := hwin.U_bound D (st.1 + 1) (sys.G D st.1 st.2.1 st.2.2) st.2.2
          (by omega) hξ_next_ball hθ_ball
        have hrem_b := hwin.rem_bound D η st.1 st.2.1 st.2.2 hη₂ hs_le hξ_ball hθ_ball
        have hθ_step : ‖(st.2.2 + η • sys.U D (st.1 + 1) (sys.G D st.1 st.2.1 st.2.2) st.2.2 +
              sys.rem D η st.1 st.2.1 st.2.2) - st.2.2‖ ≤ S * |η| := by
          have hid : (st.2.2 + η • sys.U D (st.1 + 1) (sys.G D st.1 st.2.1 st.2.2) st.2.2 +
                sys.rem D η st.1 st.2.1 st.2.2) - st.2.2 =
              η • sys.U D (st.1 + 1) (sys.G D st.1 st.2.1 st.2.2) st.2.2 +
                sys.rem D η st.1 st.2.1 st.2.2 := by abel
          have hsq : η ^ 2 ≤ hwin.etaBound * |η| := by
            rw [← sq_abs, sq]
            exact mul_le_mul_of_nonneg_right hη₂ (abs_nonneg η)
          have hrem_lin :
              ‖sys.rem D η st.1 st.2.1 st.2.2‖ ≤ hwin.remConst * (hwin.etaBound * |η|) :=
            le_trans hrem_b (mul_le_mul_of_nonneg_left hsq hwin.remConst_nonneg)
          rw [hid]
          calc ‖η • sys.U D (st.1 + 1) (sys.G D st.1 st.2.1 st.2.2) st.2.2 +
                sys.rem D η st.1 st.2.1 st.2.2‖
              ≤ ‖η • sys.U D (st.1 + 1) (sys.G D st.1 st.2.1 st.2.2) st.2.2‖ +
                ‖sys.rem D η st.1 st.2.1 st.2.2‖ := norm_add_le _ _
            _ ≤ |η| * hwin.boundU + hwin.remConst * (hwin.etaBound * |η|) := by
                rw [norm_smul, Real.norm_eq_abs]
                exact add_le_add (mul_le_mul_of_nonneg_left hU_b (abs_nonneg η)) hrem_lin
            _ = S * |η| := by dsimp [S]; ring
        have hθ_next_err : ‖(st.2.2 + η • sys.U D (st.1 + 1) (sys.G D st.1 st.2.1 st.2.2) st.2.2 +
              sys.rem D η st.1 st.2.1 st.2.2) - θ₀‖ ≤ Mθ' * |η| := by
          calc ‖(st.2.2 + η • sys.U D (st.1 + 1) (sys.G D st.1 st.2.1 st.2.2) st.2.2 +
                sys.rem D η st.1 st.2.1 st.2.2) - θ₀‖
              ≤ ‖(st.2.2 + η • sys.U D (st.1 + 1) (sys.G D st.1 st.2.1 st.2.2) st.2.2 +
                  sys.rem D η st.1 st.2.1 st.2.2) - st.2.2‖ + ‖st.2.2 - θ₀‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ S * |η| + Mθ * |η| := add_le_add hθ_step hθ_err
            _ = Mθ' * |η| := by dsimp [Mθ']; ring
        have hθ_next_ball : (st.2.2 + η • sys.U D (st.1 + 1) (sys.G D st.1 st.2.1 st.2.2) st.2.2 +
              sys.rem D η st.1 st.2.1 st.2.2) ∈ Metric.ball θ₀ hwin.radius := by
          rw [Metric.mem_ball, dist_eq_norm]
          exact lt_of_le_of_lt hθ_next_err hMθ'_lt
        have hθ_next_quad : ‖(st.2.2 + η • sys.U D (st.1 + 1) (sys.G D st.1 st.2.1 st.2.2) st.2.2 +
              sys.rem D η st.1 st.2.1 st.2.2) -
            (θ₀ + η • (frozenFirstCoeff sys θ₀ (w.take k) (s₀, ξ₀) +
              sys.U D (fr.1 + 1) (sys.G D fr.1 fr.2 θ₀) θ₀))‖ ≤ Cθ' * η ^ 2 := by
          have hid : (st.2.2 + η • sys.U D (st.1 + 1) (sys.G D st.1 st.2.1 st.2.2) st.2.2 +
                sys.rem D η st.1 st.2.1 st.2.2) -
              (θ₀ + η • (frozenFirstCoeff sys θ₀ (w.take k) (s₀, ξ₀) +
                sys.U D (fr.1 + 1) (sys.G D fr.1 fr.2 θ₀) θ₀)) =
            ((st.2.2 - (θ₀ + η • frozenFirstCoeff sys θ₀ (w.take k) (s₀, ξ₀))) +
            η • (sys.U D (st.1 + 1) (sys.G D st.1 st.2.1 st.2.2) st.2.2 -
                  sys.U D (fr.1 + 1) (sys.G D fr.1 fr.2 θ₀) θ₀)) +
            sys.rem D η st.1 st.2.1 st.2.2 := by
            rw [smul_add, smul_sub]; abel
          have hUlip := hwin.U_lip D (fr.1 + 1)
            (sys.G D st.1 st.2.1 st.2.2) (sys.G D fr.1 fr.2 θ₀) st.2.2 θ₀
            (by omega) hξ_next_ball hfr_next_ball hθ_ball (Metric.mem_ball_self hwin.radius_pos)
          have hUdiff : ‖sys.U D (fr.1 + 1) (sys.G D st.1 st.2.1 st.2.2) st.2.2 -
                sys.U D (fr.1 + 1) (sys.G D fr.1 fr.2 θ₀) θ₀‖ ≤
              hwin.lipU * ((Mξ' + Mθ) * |η|) := by
            have hsum_err : ‖sys.G D st.1 st.2.1 st.2.2 - sys.G D fr.1 fr.2 θ₀‖ + ‖st.2.2 - θ₀‖ ≤
                (Mξ' + Mθ) * |η| := by
              calc ‖sys.G D st.1 st.2.1 st.2.2 - sys.G D fr.1 fr.2 θ₀‖ + ‖st.2.2 - θ₀‖
                  ≤ Mξ' * |η| + Mθ * |η| := add_le_add hξ_next_err hθ_err
                _ = (Mξ' + Mθ) * |η| := by ring
            exact le_trans hUlip (mul_le_mul_of_nonneg_left hsum_err hwin.lipU_nonneg)
          have hsq : |η| * (hwin.lipU * ((Mξ' + Mθ) * |η|)) =
              hwin.lipU * (Mξ' + Mθ) * η ^ 2 := by
            calc |η| * (hwin.lipU * ((Mξ' + Mθ) * |η|))
                = hwin.lipU * (Mξ' + Mθ) * (|η| * |η|) := by ring
              _ = hwin.lipU * (Mξ' + Mθ) * η ^ 2 := by rw [← sq, sq_abs]
          have hid' : (st.2.2 + η • sys.U D (st.1 + 1) (sys.G D st.1 st.2.1 st.2.2) st.2.2 +
                sys.rem D η st.1 st.2.1 st.2.2) -
              (θ₀ + η • (frozenFirstCoeff sys θ₀ (w.take k) (s₀, ξ₀) +
                sys.U D (fr.1 + 1) (sys.G D fr.1 fr.2 θ₀) θ₀)) =
            ((st.2.2 - (θ₀ + η • frozenFirstCoeff sys θ₀ (w.take k) (s₀, ξ₀))) +
            η • (sys.U D (fr.1 + 1) (sys.G D st.1 st.2.1 st.2.2) st.2.2 -
                  sys.U D (fr.1 + 1) (sys.G D fr.1 fr.2 θ₀) θ₀)) +
            sys.rem D η st.1 st.2.1 st.2.2 := by
            rw [hid, hs_eq, hfr_s_eq]
          have htri1 := norm_add_le
            ((st.2.2 - (θ₀ + η • frozenFirstCoeff sys θ₀ (w.take k) (s₀, ξ₀))) +
              η • (sys.U D (fr.1 + 1) (sys.G D st.1 st.2.1 st.2.2) st.2.2 -
                sys.U D (fr.1 + 1) (sys.G D fr.1 fr.2 θ₀) θ₀))
            (sys.rem D η st.1 st.2.1 st.2.2)
          have htri2 := norm_add_le
            (st.2.2 - (θ₀ + η • frozenFirstCoeff sys θ₀ (w.take k) (s₀, ξ₀)))
            (η • (sys.U D (fr.1 + 1) (sys.G D st.1 st.2.1 st.2.2) st.2.2 -
              sys.U D (fr.1 + 1) (sys.G D fr.1 fr.2 θ₀) θ₀))
          have hmid : ‖η • (sys.U D (fr.1 + 1) (sys.G D st.1 st.2.1 st.2.2) st.2.2 -
              sys.U D (fr.1 + 1) (sys.G D fr.1 fr.2 θ₀) θ₀)‖ ≤
              |η| * (hwin.lipU * ((Mξ' + Mθ) * |η|)) := by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left hUdiff (abs_nonneg η)
          rw [hid']
          linarith [htri1, htri2, hθ_quad, hmid, hrem_b, hsq]
        rw [htake, hlifted_append, hfrozen_append, hcoeff_append]
        exact ⟨hξ_next_ball, hθ_next_ball, hξ_next_err, hθ_next_err, hθ_next_quad⟩
      · have hle_k : w.length ≤ k := not_lt.mp hk_lt
        have htake_eq : w.take (k + 1) = w.take k := by
          rw [List.take_of_length_le (by omega), List.take_of_length_le hle_k]
        rw [htake_eq]
        refine ⟨hξ_ball, hθ_ball, ?_, ?_, ?_⟩
        · exact le_trans hξ_err (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg η))
        · exact le_trans hθ_err (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hS)
            (abs_nonneg η))
        · have hC_le : Cθ ≤ Cθ' := by
            have : 0 ≤ hwin.lipU * (Mξ' + Mθ) := mul_nonneg hwin.lipU_nonneg (add_nonneg hMξ' hMθ)
            linarith [hwin.remConst_nonneg]
          exact le_trans hθ_quad (mul_le_mul_of_nonneg_right hC_le (sq_nonneg η))
  rcases hpref K le_rfl with ⟨_, _, _, _, Cθ, hCθ, δ, hδ, hC⟩
  refine ⟨Cθ, hCθ, δ, hδ, fun {w} hw η hη => ?_⟩
  have h := (hC w hw η hη).2.2.2.2
  rwa [List.take_of_length_le hw] at h

/-- **Theorem 1 (part 1)** (`thm:fixed-clock-singularity`, `eq:lifted-expansion`):
For any word `w` of length `≤ K`, the lifted-state endpoint expands as
`\theta_K(w) = \theta_0 + \eta \sum_{t=1}^K U_{w_t}(\xi^0_t(w), \theta_0) + O(\eta^2)`. -/
theorem lifted_state_clock_expansion {sys : FixedClockSystem Domain Θ Ξ}
    {s₀ : ℕ} {ξ₀ : Ξ} {θ₀ : Θ} {K : ℕ}
    (hwin : IsRegularFixedClockWindow sys s₀ ξ₀ θ₀ K)
    {w : List Domain} (hw : w.length ≤ K) :
    (fun η : ℝ => (liftedRun sys η w (s₀, ξ₀, θ₀)).2.2 -
      (θ₀ + η • frozenFirstCoeff sys θ₀ w (s₀, ξ₀)))
      =O[𝓝 0] fun η : ℝ => η ^ 2 := by
  rcases lifted_state_clock_expansion_uniform hwin with ⟨C, _, η₀, hη₀, hC⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Eventually.mono (Metric.ball_mem_nhds 0 hη₀) fun η hη => ?_⟩
  change η ∈ Metric.ball 0 η₀ at hη
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hη
  rw [Real.norm_of_nonneg (sq_nonneg η)]
  exact hC hw η hη.le

/-- **Theorem 1 (part 2, uniform version)** (`thm:fixed-clock-singularity`, `eq:lifted-contrast`,
`appendix/A_proofs.tex:23`):
There exist constants `C ≥ 0` and `\eta_0 > 0` independent of `u, w, w', \eta` such that for all
readouts `u : \Theta \toL[\mathbb{R}] \mathbb{R}`, all words `w, w'` of length `≤ K`, and all
`|\eta| ≤ \eta_0`,
`|u(\theta_K(w) - \theta_K(w')) - \eta \Lambda_{w, w'}(u)| \le C \|u\| \eta^2`. -/
theorem lifted_equal_multiset_contrast_uniform {sys : FixedClockSystem Domain Θ Ξ}
    {s₀ : ℕ} {ξ₀ : Ξ} {θ₀ : Θ} {K : ℕ}
    (hwin : IsRegularFixedClockWindow sys s₀ ξ₀ θ₀ K) :
    ∃ C ≥ 0, ∃ η₀ > 0, ∀ (u : Θ →L[ℝ] ℝ) {w w' : List Domain},
      w.length ≤ K → w'.length ≤ K → ∀ η : ℝ, |η| ≤ η₀ →
        |u ((liftedRun sys η w (s₀, ξ₀, θ₀)).2.2 -
            (liftedRun sys η w' (s₀, ξ₀, θ₀)).2.2) -
          η * replayContrast sys s₀ ξ₀ θ₀ w w' u| ≤ C * ‖u‖ * η ^ 2 := by
  rcases lifted_state_clock_expansion_uniform hwin with ⟨C, hC, η₀, hη₀, hbound⟩
  refine ⟨2 * C, by positivity, η₀, hη₀, fun u {w w'} hw hw' η hη => ?_⟩
  have ew := hbound hw η hη
  have ew' := hbound hw' η hη
  have hvec : ‖((liftedRun sys η w (s₀, ξ₀, θ₀)).2.2 -
        (liftedRun sys η w' (s₀, ξ₀, θ₀)).2.2) -
      η • (frozenFirstCoeff sys θ₀ w (s₀, ξ₀) - frozenFirstCoeff sys θ₀ w' (s₀, ξ₀))‖ ≤
      2 * C * η ^ 2 := by
    have hid : ((liftedRun sys η w (s₀, ξ₀, θ₀)).2.2 -
          (liftedRun sys η w' (s₀, ξ₀, θ₀)).2.2) -
        η • (frozenFirstCoeff sys θ₀ w (s₀, ξ₀) - frozenFirstCoeff sys θ₀ w' (s₀, ξ₀)) =
        ((liftedRun sys η w (s₀, ξ₀, θ₀)).2.2 -
          (θ₀ + η • frozenFirstCoeff sys θ₀ w (s₀, ξ₀))) -
        ((liftedRun sys η w' (s₀, ξ₀, θ₀)).2.2 -
          (θ₀ + η • frozenFirstCoeff sys θ₀ w' (s₀, ξ₀))) := by
      rw [smul_sub]; abel
    rw [hid]
    calc ‖((liftedRun sys η w (s₀, ξ₀, θ₀)).2.2 -
            (θ₀ + η • frozenFirstCoeff sys θ₀ w (s₀, ξ₀))) -
          ((liftedRun sys η w' (s₀, ξ₀, θ₀)).2.2 -
            (θ₀ + η • frozenFirstCoeff sys θ₀ w' (s₀, ξ₀)))‖
        ≤ ‖(liftedRun sys η w (s₀, ξ₀, θ₀)).2.2 -
            (θ₀ + η • frozenFirstCoeff sys θ₀ w (s₀, ξ₀))‖ +
          ‖(liftedRun sys η w' (s₀, ξ₀, θ₀)).2.2 -
            (θ₀ + η • frozenFirstCoeff sys θ₀ w' (s₀, ξ₀))‖ := norm_sub_le _ _
      _ ≤ C * η ^ 2 + C * η ^ 2 := add_le_add ew ew'
      _ = 2 * C * η ^ 2 := by ring
  have hlin : u ((liftedRun sys η w (s₀, ξ₀, θ₀)).2.2 -
        (liftedRun sys η w' (s₀, ξ₀, θ₀)).2.2) -
      η * replayContrast sys s₀ ξ₀ θ₀ w w' u =
      u (((liftedRun sys η w (s₀, ξ₀, θ₀)).2.2 -
          (liftedRun sys η w' (s₀, ξ₀, θ₀)).2.2) -
        η • (frozenFirstCoeff sys θ₀ w (s₀, ξ₀) - frozenFirstCoeff sys θ₀ w' (s₀, ξ₀))) := by
    simp only [map_sub, map_smul, smul_eq_mul, replayContrast]
  rw [hlin, ← Real.norm_eq_abs]
  calc ‖u (((liftedRun sys η w (s₀, ξ₀, θ₀)).2.2 -
          (liftedRun sys η w' (s₀, ξ₀, θ₀)).2.2) -
        η • (frozenFirstCoeff sys θ₀ w (s₀, ξ₀) - frozenFirstCoeff sys θ₀ w' (s₀, ξ₀)))‖
      ≤ ‖u‖ * ‖((liftedRun sys η w (s₀, ξ₀, θ₀)).2.2 -
          (liftedRun sys η w' (s₀, ξ₀, θ₀)).2.2) -
        η • (frozenFirstCoeff sys θ₀ w (s₀, ξ₀) - frozenFirstCoeff sys θ₀ w' (s₀, ξ₀))‖ :=
        u.le_opNorm _
    _ ≤ ‖u‖ * (2 * C * η ^ 2) := mul_le_mul_of_nonneg_left hvec (norm_nonneg u)
    _ = 2 * C * ‖u‖ * η ^ 2 := by ring

/-- **Theorem 1 (part 2)** (`thm:fixed-clock-singularity`, `eq:lifted-contrast`):
For two words `w, w'` of length `≤ K` and linear readout `u : \Theta \toL[\mathbb{R}] \mathbb{R}`,
`u(\theta_K(w) - \theta_K(w')) = \eta \Lambda_{w, w'}(u) + O(\eta^2)`. -/
theorem lifted_equal_multiset_contrast {sys : FixedClockSystem Domain Θ Ξ}
    {s₀ : ℕ} {ξ₀ : Ξ} {θ₀ : Θ} {K : ℕ}
    (hwin : IsRegularFixedClockWindow sys s₀ ξ₀ θ₀ K)
    {w w' : List Domain} (hw : w.length ≤ K) (hw' : w'.length ≤ K) (u : Θ →L[ℝ] ℝ) :
    (fun η : ℝ =>
      u ((liftedRun sys η w (s₀, ξ₀, θ₀)).2.2 - (liftedRun sys η w' (s₀, ξ₀, θ₀)).2.2) -
        η * replayContrast sys s₀ ξ₀ θ₀ w w' u)
      =O[𝓝 0] fun η : ℝ => η ^ 2 := by
  rcases lifted_equal_multiset_contrast_uniform hwin with ⟨C, _, η₀, hη₀, hC⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨C * ‖u‖, Eventually.mono (Metric.ball_mem_nhds 0 hη₀) fun η hη => ?_⟩
  change η ∈ Metric.ball 0 η₀ at hη
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hη
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg η)]
  simpa [mul_assoc] using hC u hw hw' η hη.le

/-- **Theorem 1 (part 3) & Assumption 1** (`thm:fixed-clock-singularity`, `assump:nongen`):
Whenever the replay contrast `\Lambda_{w, w'}(u) \neq 0`, the equal-multiset readout contrast
scales as `\Theta(\eta)` as `\eta \to 0`. -/
theorem lifted_equal_multiset_isTheta {sys : FixedClockSystem Domain Θ Ξ}
    {s₀ : ℕ} {ξ₀ : Ξ} {θ₀ : Θ} {K : ℕ}
    (hwin : IsRegularFixedClockWindow sys s₀ ξ₀ θ₀ K)
    {w w' : List Domain} (hw : w.length ≤ K) (hw' : w'.length ≤ K) (u : Θ →L[ℝ] ℝ)
    (hnongen : replayContrast sys s₀ ξ₀ θ₀ w w' u ≠ 0) :
    (fun η : ℝ =>
      u ((liftedRun sys η w (s₀, ξ₀, θ₀)).2.2 - (liftedRun sys η w' (s₀, ξ₀, θ₀)).2.2))
      =Θ[𝓝 0] fun η : ℝ => η := by
  have hrem := lifted_equal_multiset_contrast hwin hw hw' u
  have ho : (fun η : ℝ =>
      u ((liftedRun sys η w (s₀, ξ₀, θ₀)).2.2 - (liftedRun sys η w' (s₀, ξ₀, θ₀)).2.2) -
        η * replayContrast sys s₀ ξ₀ θ₀ w w' u)
      =o[𝓝 0] fun η : ℝ => η := by
    refine hrem.trans_isLittleO ?_
    simpa [sq] using
      (Asymptotics.isLittleO_id_one : (fun η : ℝ => η) =o[𝓝 0] fun _ => (1 : ℝ)).mul_isBigO
        (isBigO_refl (fun η : ℝ => η) (𝓝 0))
  let c := replayContrast sys s₀ ξ₀ θ₀ w w' u
  have hc_pos : 0 < |c| := abs_pos.mpr hnongen
  have ho_bound : ∀ᶠ η in 𝓝 (0 : ℝ),
      ‖u ((liftedRun sys η w (s₀, ξ₀, θ₀)).2.2 -
          (liftedRun sys η w' (s₀, ξ₀, θ₀)).2.2) - η * c‖ ≤ (|c| / 2) * ‖η‖ :=
    ho.bound (by positivity)
  refine ⟨?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨3 * |c| / 2, ho_bound.mono fun η hη => ?_⟩
    have htri := norm_le_norm_add_norm_sub (η * c)
      (u ((liftedRun sys η w (s₀, ξ₀, θ₀)).2.2 - (liftedRun sys η w' (s₀, ξ₀, θ₀)).2.2))
    rw [norm_sub_rev] at htri
    have hmul : ‖η * c‖ = |c| * ‖η‖ := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
    linarith
  · rw [Asymptotics.isBigO_iff]
    refine ⟨2 / |c|, ho_bound.mono fun η hη => ?_⟩
    have htri := norm_sub_le_norm_sub_add_norm_sub (η * c)
      (u ((liftedRun sys η w (s₀, ξ₀, θ₀)).2.2 - (liftedRun sys η w' (s₀, ξ₀, θ₀)).2.2)) 0
    have hlow : (|c| / 2) * ‖η‖ ≤
        ‖u ((liftedRun sys η w (s₀, ξ₀, θ₀)).2.2 - (liftedRun sys η w' (s₀, ξ₀, θ₀)).2.2)‖ := by
      have h1 : ‖η * c‖ - ‖u ((liftedRun sys η w (s₀, ξ₀, θ₀)).2.2 -
          (liftedRun sys η w' (s₀, ξ₀, θ₀)).2.2)‖ ≤
          ‖u ((liftedRun sys η w (s₀, ξ₀, θ₀)).2.2 -
            (liftedRun sys η w' (s₀, ξ₀, θ₀)).2.2) - η * c‖ := by
        simpa [sub_zero, norm_sub_rev] using htri
      have hmul : ‖η * c‖ = |c| * ‖η‖ := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
      linarith
    calc ‖η‖ = (2 / |c|) * ((|c| / 2) * ‖η‖) := by
          have : |c| ≠ 0 := hc_pos.ne'
          field_simp
      _ ≤ (2 / |c|) * ‖u ((liftedRun sys η w (s₀, ξ₀, θ₀)).2.2 -
            (liftedRun sys η w' (s₀, ξ₀, θ₀)).2.2)‖ :=
          mul_le_mul_of_nonneg_left hlow (by positivity)

variable [NormedSpace ℝ Ξ]

/-- Linear-memory fixed-clock system (`appendix/A_proofs.tex:36-45`):
`G_D(s, y, \theta) = M y + B g_D(\theta)`, `U_D(s, y, \theta) = -C_{s-1} y`. -/
def linearMemorySystem (M : Ξ →ₗ[ℝ] Ξ) (B : Θ →ₗ[ℝ] Ξ) (C : ℕ → Ξ →ₗ[ℝ] Θ)
    (g : Domain → Θ → Θ) : FixedClockSystem Domain Θ Ξ where
  G D _ y θ := M y + B (g D θ)
  U _ s y _ := -(C (s - 1) y)
  rem _ _ _ _ _ := 0

/-- Exact unrolled frozen-parameter memory state `y^0_K(w)` (`appendix/A_proofs.tex:38`):
`y^0_K(w) = M^K y_0 + \sum_{r : Fin w.length} M^{w.length - 1 - r} B g_{w_r}(\theta_0)`. -/
theorem linearMemory_frozenReplay_eq (M : Ξ →ₗ[ℝ] Ξ) (B : Θ →ₗ[ℝ] Ξ) (C : ℕ → Ξ →ₗ[ℝ] Θ)
    (g : Domain → Θ → Θ) (θ₀ : Θ) (s₀ : ℕ) (y₀ : Ξ) (w : List Domain) :
    (frozenReplay (linearMemorySystem M B C g) θ₀ w (s₀, y₀)).2 =
      (M ^ w.length) y₀ +
        ∑ r : Fin w.length, (M ^ (w.length - 1 - r.1)) (B (g w[r] θ₀)) := by
  induction w generalizing s₀ y₀ with
  | nil => simp [frozenReplay]
  | cons D w ih =>
    simp only [frozenReplay, List.length_cons]
    have hg : (linearMemorySystem M B C g).G D s₀ y₀ θ₀ = M y₀ + B (g D θ₀) := rfl
    rw [hg, ih (s₀ + 1) (M y₀ + B (g D θ₀)), map_add, Fin.sum_univ_succ]
    simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
      List.getElem_cons_succ, Nat.add_sub_cancel, Nat.sub_zero]
    have hpow : (M ^ w.length) (M y₀) = (M ^ (w.length + 1)) y₀ := by
      rw [pow_succ]; rfl
    have hsum_idx : ∑ x : Fin w.length, (M ^ (w.length - 1 - x.1)) (B (g w[x.1] θ₀)) =
        ∑ x : Fin w.length, (M ^ (w.length - (x.1 + 1))) (B (g w[x.1] θ₀)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hx : w.length - 1 - x.1 = w.length - (x.1 + 1) := by omega
      rw [hx]
    rw [hpow, hsum_idx, add_assoc]

/-- Initial-state cancellation for linear-memory replay (`appendix/A_proofs.tex:44`):
for equal-length words `w, w'`, the `M^K y₀` initial-memory contribution cancels identically
from `frozenFirstCoeff`. -/
theorem linearMemory_firstCoeff_sub_indep_init (M : Ξ →ₗ[ℝ] Ξ) (B : Θ →ₗ[ℝ] Ξ)
    (C : ℕ → Ξ →ₗ[ℝ] Θ) (g : Domain → Θ → Θ) (θ₀ : Θ) (s₀ : ℕ) (y₀ y₁ : Ξ)
    {w w' : List Domain} (hlen : w.length = w'.length) :
    frozenFirstCoeff (linearMemorySystem M B C g) θ₀ w (s₀, y₀) -
      frozenFirstCoeff (linearMemorySystem M B C g) θ₀ w' (s₀, y₀) =
    frozenFirstCoeff (linearMemorySystem M B C g) θ₀ w (s₀, y₁) -
      frozenFirstCoeff (linearMemorySystem M B C g) θ₀ w' (s₀, y₁) := by
  have hshift : ∀ (u : List Domain) (s : ℕ) (y : Ξ),
      frozenFirstCoeff (linearMemorySystem M B C g) θ₀ u (s, y) -
        frozenFirstCoeff (linearMemorySystem M B C g) θ₀ u (s, 0) =
      -∑ k : Fin u.length, C (s + k.1) ((M ^ (k.1 + 1)) y) := by
    intro u
    induction u with
    | nil => intro s y; simp [frozenFirstCoeff]
    | cons D u ih =>
      intro s y
      have h0 : frozenFirstCoeff (linearMemorySystem M B C g) θ₀ (D :: u) (s, y) =
          -(C s (M y + B (g D θ₀))) +
            frozenFirstCoeff (linearMemorySystem M B C g) θ₀ u (s + 1, M y + B (g D θ₀)) := by
        simp [frozenFirstCoeff, linearMemorySystem]
      have h00 : frozenFirstCoeff (linearMemorySystem M B C g) θ₀ (D :: u) (s, 0) =
          -(C s (B (g D θ₀))) +
            frozenFirstCoeff (linearMemorySystem M B C g) θ₀ u (s + 1, B (g D θ₀)) := by
        simp [frozenFirstCoeff, linearMemorySystem]
      have ih' := ih (s + 1) (M y + B (g D θ₀))
      have ih0 := ih (s + 1) (B (g D θ₀))
      have hdiff : ∀ k : Fin u.length,
          C (s + 1 + k.1) ((M ^ (k.1 + 1)) (M y + B (g D θ₀))) -
            C (s + 1 + k.1) ((M ^ (k.1 + 1)) (B (g D θ₀))) =
          C (s + (k.1 + 1)) ((M ^ (k.1 + 1 + 1)) y) := by
        intro k
        rw [map_add, map_add, add_sub_cancel_right]
        have hk1 : s + 1 + k.1 = s + (k.1 + 1) := by omega
        have hk2 : (M ^ (k.1 + 1)) (M y) = (M ^ (k.1 + 1 + 1)) y := by
          rw [pow_succ]; rfl
        rw [hk1, hk2]
      rw [h0, h00]
      have hstep1 :
          (-(C s (M y + B (g D θ₀))) +
              frozenFirstCoeff (linearMemorySystem M B C g) θ₀ u (s + 1, M y + B (g D θ₀))) -
            (-(C s (B (g D θ₀))) +
              frozenFirstCoeff (linearMemorySystem M B C g) θ₀ u (s + 1, B (g D θ₀))) =
          -(C s (M y)) +
            ((frozenFirstCoeff (linearMemorySystem M B C g) θ₀ u (s + 1, M y + B (g D θ₀)) -
              frozenFirstCoeff (linearMemorySystem M B C g) θ₀ u (s + 1, 0)) -
             (frozenFirstCoeff (linearMemorySystem M B C g) θ₀ u (s + 1, B (g D θ₀)) -
              frozenFirstCoeff (linearMemorySystem M B C g) θ₀ u (s + 1, 0))) := by
        rw [map_add]; abel
      rw [hstep1, ih', ih0]
      simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, zero_add, pow_one]
      have hsub_sum :
          (-∑ k : Fin u.length, C (s + 1 + k.1) ((M ^ (k.1 + 1)) (M y + B (g D θ₀))) -
           -∑ k : Fin u.length, C (s + 1 + k.1) ((M ^ (k.1 + 1)) (B (g D θ₀)))) =
          -∑ k : Fin u.length, C (s + (k.1 + 1)) ((M ^ (k.1 + 1 + 1)) y) := by
        have h1 :
            -∑ k : Fin u.length, C (s + 1 + k.1) ((M ^ (k.1 + 1)) (M y + B (g D θ₀))) -
             -∑ k : Fin u.length, C (s + 1 + k.1) ((M ^ (k.1 + 1)) (B (g D θ₀))) =
            -(∑ k : Fin u.length, C (s + 1 + k.1) ((M ^ (k.1 + 1)) (M y + B (g D θ₀))) -
              ∑ k : Fin u.length, C (s + 1 + k.1) ((M ^ (k.1 + 1)) (B (g D θ₀)))) := by abel
        rw [h1, ← Finset.sum_sub_distrib]
        congr 1
        exact Finset.sum_congr rfl fun k _ => hdiff k
      rw [hsub_sum]
      have hsum_comm :
          ∑ k : Fin u.length, C (s + (k.1 + 1)) ((M ^ (k.1 + 1 + 1)) y) =
          ∑ k : Fin u.length, C (s + (1 + k.1)) ((M ^ (2 • 1 + k.1)) y) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1 : s + (k.1 + 1) = s + (1 + k.1) := by omega
        have h2 : k.1 + 1 + 1 = 2 • 1 + k.1 := by change k.1 + 1 + 1 = 2 + k.1; omega
        rw [h1, h2]
      rw [hsum_comm]
      abel
  have h1 := hshift w s₀ y₀
  have h2 := hshift w' s₀ y₀
  have h3 := hshift w s₀ y₁
  have h4 := hshift w' s₀ y₁
  have hsum_eq : ∀ y : Ξ,
      ∑ k : Fin w.length, C (s₀ + k.1) ((M ^ (k.1 + 1)) y) =
      ∑ k : Fin w'.length, C (s₀ + k.1) ((M ^ (k.1 + 1)) y) := by
    intro y
    refine Finset.sum_bij (fun k _ => ⟨k.1, hlen ▸ k.2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro k₁ _ k₂ _ hk; exact Fin.ext (Fin.mk.inj hk)
    · intro k _; exact ⟨⟨k.1, hlen.symm ▸ k.2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro _ _; rfl
  have hw0 : frozenFirstCoeff (linearMemorySystem M B C g) θ₀ w (s₀, y₀) -
      frozenFirstCoeff (linearMemorySystem M B C g) θ₀ w' (s₀, y₀) =
      frozenFirstCoeff (linearMemorySystem M B C g) θ₀ w (s₀, 0) -
        frozenFirstCoeff (linearMemorySystem M B C g) θ₀ w' (s₀, 0) := by
    have hdiff0 : (frozenFirstCoeff (linearMemorySystem M B C g) θ₀ w (s₀, y₀) -
        frozenFirstCoeff (linearMemorySystem M B C g) θ₀ w (s₀, 0)) -
      (frozenFirstCoeff (linearMemorySystem M B C g) θ₀ w' (s₀, y₀) -
        frozenFirstCoeff (linearMemorySystem M B C g) θ₀ w' (s₀, 0)) = 0 := by
      rw [h1, h2, hsum_eq y₀, sub_self]
    exact sub_eq_of_eq_add (by rw [← sub_eq_zero]; convert hdiff0 using 1; abel)
  have hw1 : frozenFirstCoeff (linearMemorySystem M B C g) θ₀ w (s₀, y₁) -
      frozenFirstCoeff (linearMemorySystem M B C g) θ₀ w' (s₀, y₁) =
      frozenFirstCoeff (linearMemorySystem M B C g) θ₀ w (s₀, 0) -
        frozenFirstCoeff (linearMemorySystem M B C g) θ₀ w' (s₀, 0) := by
    have hdiff1 : (frozenFirstCoeff (linearMemorySystem M B C g) θ₀ w (s₀, y₁) -
        frozenFirstCoeff (linearMemorySystem M B C g) θ₀ w (s₀, 0)) -
      (frozenFirstCoeff (linearMemorySystem M B C g) θ₀ w' (s₀, y₁) -
        frozenFirstCoeff (linearMemorySystem M B C g) θ₀ w' (s₀, 0)) = 0 := by
      rw [h3, h4, hsum_eq y₁, sub_self]
    exact sub_eq_of_eq_add (by rw [← sub_eq_zero]; convert hdiff1 using 1; abel)
  rw [hw0, hw1]

/-- Non-vacuity benchmark: a two-domain scalar fixed-`1/2` momentum system (`g_A = 1`, `g_B = 0`)
jointly satisfies `IsRegularFixedClockWindow` and has nonzero replay contrast
`\Lambda_{AB, BA} = -1/4`, yielding a genuine `\Theta(\eta)` equal-multiset contrast. -/
theorem twoDomain_momentum_nonvacuous :
    let sys : FixedClockSystem Bool ℝ ℝ := {
      G := fun D _ m _ => (1 / 2 : ℝ) * m + (1 / 2 : ℝ) * (if D then 1 else 0)
      U := fun _ _ m _ => -m
      rem := fun _ _ _ _ _ => 0
    }
    Nonempty (IsRegularFixedClockWindow sys 0 0 0 2) ∧
      replayContrast sys 0 0 0 [true, false] [false, true]
        (ContinuousLinearMap.id ℝ ℝ) = -(1 / 4) := by
  intro sys
  refine ⟨⟨?_⟩, ?_⟩
  · exact {
      radius := 3
      radius_pos := by norm_num
      etaBound := 1
      etaBound_pos := by norm_num
      lipG := 1 / 2
      lipG_nonneg := by norm_num
      lipU := 1
      lipU_nonneg := by norm_num
      boundU := 3
      boundU_nonneg := by norm_num
      remConst := 0
      remConst_nonneg := le_rfl
      frozen_in_ball := by
        intro w k _ _
        have hgen : ∀ (u : List Bool) (s : ℕ) (m : ℝ), |m| ≤ 1 →
            |(frozenReplay sys 0 u (s, m)).2| ≤ 1 := by
          intro u
          induction u with
          | nil => intro s m hm; simpa [frozenReplay] using hm
          | cons D u ih =>
            intro s m hm
            simp only [frozenReplay]
            apply ih
            have hD : |(if D then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
            calc |(1 / 2 : ℝ) * m + (1 / 2 : ℝ) * (if D then 1 else 0)|
                ≤ |(1 / 2 : ℝ) * m| + |(1 / 2 : ℝ) * (if D then 1 else 0)| := abs_add_le _ _
              _ = (1 / 2 : ℝ) * |m| + (1 / 2 : ℝ) * |(if D then 1 else 0)| := by
                  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
              _ ≤ (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 1 := by linarith
              _ = 1 := by norm_num
        have hle := hgen (w.take k) 0 0 (by simp)
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
        linarith
      G_lip := by
        intro D s ξ₁ ξ₂ θ₁ θ₂ _ _ _ _ _
        simp only [sys, Real.norm_eq_abs]
        calc |(1 / 2 : ℝ) * ξ₁ + (1 / 2 : ℝ) * (if D then 1 else 0) -
                ((1 / 2 : ℝ) * ξ₂ + (1 / 2 : ℝ) * (if D then 1 else 0))|
            = (1 / 2 : ℝ) * |ξ₁ - ξ₂| := by
              have : (1 / 2 : ℝ) * ξ₁ + (1 / 2 : ℝ) * (if D then 1 else 0) -
                  ((1 / 2 : ℝ) * ξ₂ + (1 / 2 : ℝ) * (if D then 1 else 0)) =
                  (1 / 2 : ℝ) * (ξ₁ - ξ₂) := by ring
              rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          _ ≤ (1 / 2 : ℝ) * (|ξ₁ - ξ₂| + |θ₁ - θ₂|) := by linarith [abs_nonneg (θ₁ - θ₂)]
      U_lip := by
        intro D s ξ₁ ξ₂ θ₁ θ₂ _ _ _ _ _
        simp only [sys, Real.norm_eq_abs, neg_sub_neg, one_mul]
        rw [abs_sub_comm ξ₂ ξ₁]
        linarith [abs_nonneg (θ₁ - θ₂)]
      U_bound := by
        intro D s ξ θ _ hξ _
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hξ
        simp only [sys, Real.norm_eq_abs, abs_neg]
        exact hξ.le
      rem_bound := by
        intro D η s ξ θ _ _ _ _
        simp [sys]
    }
  · simp [replayContrast, frozenFirstCoeff, sys]
    norm_num

end LiftedStateClock

end Papers.arxiv_2606_29554
