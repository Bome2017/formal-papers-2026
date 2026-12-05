module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augustine Okolie, Johannes Müller, Eno
   Akarawakc, Isaac Ajiboye, "Multi-type branching inference on contact trees with application
   to COVID-19", arXiv:2606.19405 (v1), https://arxiv.org/abs/2606.19405v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_19405.Likelihood
public import Papers.arxiv_2606_19405.EquilibriumDepletion

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3 Likelihood Discrepancy Counterexamples

This module formalizes Case-1 errata counterexamples for the literal closed-form likelihood
expressions printed in Section 3 of `arXiv:2606.19405v1` under standard Lean axioms:
1. `literalLik3Final`, `literal_eq_lik3_final_vanishes_at_zero`, and
   `literal_eq_lik3_final_strict_pos_false`: refutations of the literal three-tip factorization
   in `eq:lik3-final` (`sec:construction`), both when an internal branch has zero length
   (`Δ₁ = 0`) and when all five branch durations are strictly positive (`Δ = 1`).
2. `literalThmLikelihoodN2` and `literal_eq_likelihood_conditioned_false`: refutation of the
   literal conditioned likelihood formula in `eq:likelihood-conditioned` (`thm:likelihood`) on a
   non-degenerate supercritical (`1 < W.meanDeg`, `0 < r`, `eigenCharFun W θ r = 1`) two-tip tree
   (`n = 2`, `k = 3`).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_19405

open MeasureTheory Set

/-! ### 1. Worked Three-Tip Counterexamples (`eq:lik3-final`) -/

/-- Verbatim literal expression printed in `eq:lik3-final` (`sec:construction`) for the 3-tip
worked example with branch durations `Δ₀, Δ₁, Δ₁₂, Δ₂₁, Δ₃₁`. -/
def literalLik3Final (W : DegreeDist) (θ : BranchingParams) (i₀ k j₁ j₂ j₃ : ℕ)
    (Δ₀ Δ₁ Δ₁₂ Δ₂₁ Δ₃₁ : ℝ) : ℝ :=
  randomObsDensity W θ (i₀ + 1) 0 i₀ k Δ₀ *
    (((k - i₀ : ℕ) : ℝ) * θ.β) * (((k - i₀ - 1 : ℕ) : ℝ) * θ.β) *
    (randomObsDensity W θ (i₀ + 2) 0 (i₀ + 1) k Δ₁ *
        avgNewbornObsDensity W (randomObsDensity W θ j₁ 0) Δ₁₂ +
      avgNewbornObsDensity W (randomObsDensity W θ (i₀ + 2) 0) Δ₁ *
        randomObsDensity W θ j₁ 0 (i₀ + 1) k Δ₁₂) *
    (randomObsDensity W θ j₂ 0 (i₀ + 2) k Δ₂₁ *
        avgNewbornObsDensity W (randomObsDensity W θ j₃ 0) Δ₃₁ +
      randomObsDensity W θ j₃ 0 (i₀ + 2) k Δ₃₁ *
        avgNewbornObsDensity W (randomObsDensity W θ j₂ 0) Δ₂₁)

/-- Defining equality for `literalLik3Final`. -/
theorem literalLik3Final_def (W : DegreeDist) (θ : BranchingParams) (i₀ k j₁ j₂ j₃ : ℕ)
    (Δ₀ Δ₁ Δ₁₂ Δ₂₁ Δ₃₁ : ℝ) :
    literalLik3Final W θ i₀ k j₁ j₂ j₃ Δ₀ Δ₁ Δ₁₂ Δ₂₁ Δ₃₁ =
      randomObsDensity W θ (i₀ + 1) 0 i₀ k Δ₀ *
        (((k - i₀ : ℕ) : ℝ) * θ.β) * (((k - i₀ - 1 : ℕ) : ℝ) * θ.β) *
        (randomObsDensity W θ (i₀ + 2) 0 (i₀ + 1) k Δ₁ *
            avgNewbornObsDensity W (randomObsDensity W θ j₁ 0) Δ₁₂ +
          avgNewbornObsDensity W (randomObsDensity W θ (i₀ + 2) 0) Δ₁ *
            randomObsDensity W θ j₁ 0 (i₀ + 1) k Δ₁₂) *
        (randomObsDensity W θ j₂ 0 (i₀ + 2) k Δ₂₁ *
            avgNewbornObsDensity W (randomObsDensity W θ j₃ 0) Δ₃₁ +
          randomObsDensity W θ j₃ 0 (i₀ + 2) k Δ₃₁ *
            avgNewbornObsDensity W (randomObsDensity W θ j₂ 0) Δ₂₁) := by
  unfold literalLik3Final; rfl

/-- Case-1 refutation of `eq:lik3-final` at a degenerate zero-length internal edge (`Δ₁ = 0`):
when `t₀ = -2`, `τ₂ = -1`, `τ₁ = -1`, `t₁ = t₂ = t₃ = 0`, `W = DegreeDist.deterministic 3`,
`i₀ = 0`, `θ = (1, 1/2, 1/2)`, and `j₁ = j₂ = j₃ = 0`, `literalLik3Final` vanishes whereas the
true `treeLikelihood` is strictly positive. -/
theorem literal_eq_lik3_final_vanishes_at_zero :
    let W := DegreeDist.deterministic 3
    let θ : BranchingParams :=
      ⟨1, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
    let T : ContactTree :=
      .branch (-1) (.tip 0 0) (.branch (-1) (.tip 0 0) (.tip 0 0))
    T.IsTimeOrdered (-2) ∧
      literalLik3Final W θ 0 3 0 0 0 1 0 1 1 1 = 0 ∧
      0 < treeLikelihood W θ 0 3 (-2) T ∧
      literalLik3Final W θ 0 3 0 0 0 1 0 1 1 1 ≠ treeLikelihood W θ 0 3 (-2) T := by
  intro W θ T
  have hord : T.IsTimeOrdered (-2) := by simp [T]
  have hk3 : (3 : ℕ) ≤ W.maxDeg := by rw [DegreeDist.deterministic_maxDeg]
  have hlit_zero : literalLik3Final W θ 0 3 0 0 0 1 0 1 1 1 = 0 := by
    rw [literalLik3Final_def]
    have hD12 : randomObsDensity W θ 2 0 1 3 0 = 0 := by
      rw [randomObsDensity_at_tau W θ 2 le_rfl hk3 (by norm_num),
        typeIndicator_of_ne (by norm_num), mul_zero]
    have havg2 : avgNewbornObsDensity W (randomObsDensity W θ 2 0) 0 = 0 := by
      rw [avgNewbornObsDensity_deterministic,
        randomObsDensity_at_tau W θ 2 le_rfl hk3 (Nat.zero_le 3),
        typeIndicator_of_ne (by norm_num), mul_zero]
    rw [hD12, havg2]; ring
  have hβ : 0 < θ.β := by norm_num [θ]
  have hσ : 0 < θ.σ := by norm_num [θ]
  have hD23_pos : 0 < randomObsDensity W θ 0 0 2 3 1 :=
    randomObsDensity_pos W θ hβ hσ le_rfl (by norm_num) (by norm_num) hk3 (Nat.zero_le 3)
      ⟨3, hk3, Nat.zero_le 3, by simp [W]⟩
  have hD03_pos : 0 < randomObsDensity W θ 0 0 0 3 1 :=
    randomObsDensity_diag_pos W θ hσ le_rfl (by norm_num) (Nat.zero_le 3) hk3
  let T₁ : ContactTree := .branch (-1) (.tip 0 0) (.tip 0 0)
  have hT₁_ord : T₁.IsTimeOrdered (-1) := by simp [T₁]
  have hT₁_pos : 0 < subtreeObsDensity W θ T₁ 1 3 1 := by
    have hbat := subtreeObsDensity_branch_at_tau W θ (by norm_num : (-1 : ℝ) ≤ 0)
      (.tip 0 0) (.tip 0 0) hk3 (by norm_num : 1 ≤ 3)
    simp only [neg_neg] at hbat
    rw [show T₁ = .branch (-1) (.tip 0 0) (.tip 0 0) from rfl, hbat]
    have hinf : 0 < θ.infRate 3 1 := by rw [BranchingParams.infRate_def]; norm_num [θ]
    have hterm : 0 < subtreeObsDensity W θ (.tip 0 0) 2 3 1 *
        avgNewbornSubtreeObsDensity W θ (.tip 0 0) 1 := by
      rw [subtreeObsDensity_tip, avgNewbornSubtreeObsDensity_tip,
        avgNewbornObsDensity_deterministic]
      simpa using mul_pos hD23_pos hD03_pos
    exact mul_pos hinf (add_pos hterm hterm)
  have htrue_pos : 0 < treeLikelihood W θ 0 3 (-2) T := by
    rw [treeLikelihood_def, show T = .branch (-1) (.tip 0 0) T₁ from rfl,
      subtreeObsDensity_branch]
    have htip_ord : (ContactTree.tip 0 0).IsTimeOrdered (-1) := by simp
    have hc_nn := branchInit_nonneg W θ (.tip 0 0) T₁ htip_ord hT₁_ord
    have hc_pos : 0 < θ.infRate 3 0 *
        (subtreeObsDensity W θ (.tip 0 0) 1 3 1 * avgNewbornSubtreeObsDensity W θ T₁ 1 +
          subtreeObsDensity W θ T₁ 1 3 1 *
            avgNewbornSubtreeObsDensity W θ (.tip 0 0) 1) := by
      have hinf : 0 < θ.infRate 3 0 := by rw [BranchingParams.infRate_def]; norm_num [θ]
      have ht1_nn : 0 ≤ subtreeObsDensity W θ (.tip 0 0) 1 3 1 *
          avgNewbornSubtreeObsDensity W θ T₁ 1 :=
        mul_nonneg (subtreeObsDensity_nonneg W θ htip_ord hk3 (by norm_num) (by simp))
          (avgNewbornSubtreeObsDensity_nonneg W θ hT₁_ord (by simp [T₁]))
      have ht2_pos : 0 < subtreeObsDensity W θ T₁ 1 3 1 *
          avgNewbornSubtreeObsDensity W θ (.tip 0 0) 1 := by
        rw [avgNewbornSubtreeObsDensity_tip, avgNewbornObsDensity_deterministic]
        simpa using mul_pos hT₁_pos hD03_pos
      exact mul_pos hinf (add_pos_of_nonneg_of_pos ht1_nn ht2_pos)
    have hlb := randomBranchSol_exp_neg_mul_le W θ hc_nn (by norm_num : (0 : ℝ) ≤ 1) hk3
      (Nat.zero_le 3) (by norm_num : (1 : ℝ) ≤ -(-2))
    rw [show -(-1 : ℝ) = 1 by norm_num, show -(-2 : ℝ) = 2 by norm_num] at hlb ⊢
    exact lt_of_lt_of_le (mul_pos hc_pos (Real.exp_pos _)) hlb
  exact ⟨hord, hlit_zero, htrue_pos, ne_of_lt (lt_of_eq_of_lt hlit_zero htrue_pos)⟩

private theorem hasDerivAt_exp_mul_err (c t : ℝ) :
    HasDerivAt (fun u => Real.exp (c * u)) (c * Real.exp (c * t)) t := by
  have h : HasDerivAt (fun u => Real.exp (c * u)) (Real.exp (c * t) * c) t := by
    simpa using ((hasDerivAt_id t).const_mul c).exp
  convert h using 1; ring

private theorem randomObsDensity_det3_0_3_ge {σ : ℝ} (hσ : 0 < σ) (hσ₁ : σ ≤ 1)
    {τ t : ℝ} (hτ : 0 ≤ τ) (ht : τ ≤ t) :
    let W := DegreeDist.deterministic 3
    let θ : BranchingParams := ⟨1, 1, σ, zero_le_one, zero_le_one, hσ.le, by linarith⟩
    σ * Real.exp (-5 * (t - τ)) ≤ randomObsDensity W θ 0 τ 0 3 t := by
  intro W θ
  have hk3 : (3 : ℕ) ≤ W.maxDeg := by rw [DegreeDist.deterministic_maxDeg]
  have hexit0 : θ.exitRate 3 0 ≤ 5 := by
    rw [BranchingParams.exitRate_def, BranchingParams.γ_def, BranchingParams.infRate_def]
    dsimp only [θ]; norm_num; linarith
  rw [randomObsDensity_def]
  have h1 := randomBranchSol_exp_neg_mul_le W θ
    (fun _ _ i' _ => mul_nonneg θ.σ_nonneg (typeIndicator_nonneg i' 0))
    hτ hk3 (Nat.zero_le 3) ht
  dsimp only [θ] at h1 ⊢
  simp only [typeIndicator_self, mul_one] at h1
  have hsub : 0 ≤ t - τ := sub_nonneg.mpr ht
  have h2 : -5 * (t - τ) ≤ -θ.exitRate 3 0 * (t - τ) := by
    dsimp only [θ] at hexit0 ⊢; nlinarith
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) hσ.le).trans h1

private theorem randomObsDensity_det3_one_ge {σ : ℝ} (hσ : 0 < σ) (hσ₁ : σ ≤ 1)
    {i : ℕ} (hi0 : 1 ≤ i) (hi3 : i < 3) :
    let W := DegreeDist.deterministic 3
    let θ : BranchingParams := ⟨1, 1, σ, zero_le_one, zero_le_one, hσ.le, by linarith⟩
    σ * Real.exp (-15) ≤ randomObsDensity W θ 0 0 i 3 1 := by
  intro W θ
  have hk3 : (3 : ℕ) ≤ W.maxDeg := by rw [DegreeDist.deterministic_maxDeg]
  have hi3_le : i ≤ 3 := hi3.le
  have hi1_le : i + 1 ≤ 3 := hi3
  let D := randomObsDensity W θ 0 0
  let r := θ.exitRate 3 i
  have hr_le : r ≤ 5 := by
    dsimp only [r]
    rw [BranchingParams.exitRate_def, BranchingParams.γ_def, BranchingParams.infRate_def]
    dsimp only [θ]
    have hsub : ((3 - i : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (by omega : 3 - i ≤ 3)
    linarith
  have hexit_next_le : θ.exitRate 3 (i + 1) ≤ 5 := by
    rw [BranchingParams.exitRate_def, BranchingParams.γ_def, BranchingParams.infRate_def]
    dsimp only [θ]
    have hsub : ((3 - (i + 1) : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (by omega : 3 - (i + 1) ≤ 3)
    linarith
  let g : ℝ → ℝ := fun u => Real.exp (r * u) * D i 3 u
  let g' : ℝ → ℝ := fun u => Real.exp (r * u) *
    (θ.infRate 3 i * avgNewbornUnobs W (randomUnobs W θ) u * D (i + 1) 3 u +
      θ.infRate 3 i * randomUnobs W θ (i + 1) 3 u * avgNewbornObsDensity W D u)
  have hg'_cont : ContinuousOn g' (Icc 0 1) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (((continuousOn_const.mul ((randomUnobs_avgNewborn_continuousOn W θ).mono
          Icc_subset_Ici_self)).mul
          ((randomObsDensity_continuousOn W θ 0 le_rfl hk3 (by omega)).mono
            Icc_subset_Ici_self)).add
        ((continuousOn_const.mul ((randomUnobs_continuousOn W θ hk3 (by omega)).mono
            Icc_subset_Ici_self)).mul
          ((avgNewbornObsDensity_continuousOn W fun ℓ hℓ =>
            randomObsDensity_continuousOn W θ 0 le_rfl hℓ (Nat.zero_le (ℓ + 1))).mono
            Icc_subset_Ici_self)))
  have hg'_int : IntervalIntegrable g' volume 0 1 := by
    rw [← uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hg'_cont; exact hg'_cont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := g)
    (zero_le_one : (0 : ℝ) ≤ 1)
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      ((randomObsDensity_continuousOn W θ 0 le_rfl hk3 (by omega)).mono Icc_subset_Ici_self))
    (fun u hu => ((hasDerivAt_exp_mul_err r u).mul
      (randomObsDensity_hasDerivAt W θ 0 le_rfl hk3 hi3_le hu.1)).congr_deriv
      (by dsimp only [g', r, D]; ring))
    hg'_int
  have hg0 : g 0 = 0 := by
    dsimp only [g, D]
    rw [randomObsDensity_at_tau W θ 0 le_rfl hk3 hi3_le,
      typeIndicator_of_ne (by omega)]
    simp
  have hlb_const : σ * Real.exp (-10) ≤ ∫ u in (0 : ℝ)..1, g' u := by
    have hmono := intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
      (continuous_const.intervalIntegrable 0 1) hg'_int fun u hu => by
        have hexp_ge1 : 1 ≤ Real.exp (r * u) :=
          Real.one_le_exp (mul_nonneg (θ.exitRate_pos 3 i).le hu.1)
        have hinf_ge : 1 ≤ θ.infRate 3 i := by
          rw [BranchingParams.infRate_def]; dsimp only [θ]
          have hsub : (1 : ℝ) ≤ ((3 - i : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 3 - i)
          linarith
        have hE_ge : Real.exp (-5) ≤ randomUnobs W θ (i + 1) 3 u := by
          have h1 := (randomUnobs_spec W θ).exp_neg_le hk3 hi1_le hu.1
          have h2 : -5 ≤ -θ.exitRate 3 (i + 1) * u := by
            nlinarith [mul_le_mul_of_nonneg_right hexit_next_le hu.1, hu.2,
              (θ.exitRate_pos 3 (i + 1)).le]
          exact (Real.exp_le_exp.mpr h2).trans h1
        have hD0_ge : σ * Real.exp (-5) ≤ D 0 3 u := by
          have h1 := randomObsDensity_det3_0_3_ge hσ hσ₁ le_rfl hu.1
          dsimp only at h1; rw [sub_zero] at h1
          exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hu.2]))
            hσ.le).trans h1
        have havgD_ge : σ * Real.exp (-5) ≤ avgNewbornObsDensity W D u := by
          dsimp only [D]; rw [avgNewbornObsDensity_deterministic]; exact hD0_ge
        have hterm1_nn : 0 ≤ θ.infRate 3 i * avgNewbornUnobs W (randomUnobs W θ) u *
            D (i + 1) 3 u :=
          mul_nonneg (mul_nonneg (θ.infRate_nonneg 3 i) (randomUnobs_avgNewborn_nonneg W θ hu.1))
            (randomObsDensity_nonneg W θ 0 le_rfl hk3 hi1_le hu.1)
        have hprod_eu : σ * Real.exp (-10) ≤
            randomUnobs W θ (i + 1) 3 u * avgNewbornObsDensity W D u := by
          rw [show (-10 : ℝ) = -5 + -5 by norm_num, Real.exp_add]
          calc σ * (Real.exp (-5) * Real.exp (-5))
              = Real.exp (-5) * (σ * Real.exp (-5)) := by ring
            _ ≤ _ := mul_le_mul hE_ge havgD_ge (mul_nonneg hσ.le (Real.exp_pos _).le)
                (randomUnobs_nonneg W θ hk3 hi1_le hu.1)
        have hprod_ge : σ * Real.exp (-10) ≤
            θ.infRate 3 i * randomUnobs W θ (i + 1) 3 u * avgNewbornObsDensity W D u := by
          calc σ * Real.exp (-10) = 1 * (σ * Real.exp (-10)) := (one_mul _).symm
            _ ≤ θ.infRate 3 i * (randomUnobs W θ (i + 1) 3 u * avgNewbornObsDensity W D u) :=
                mul_le_mul hinf_ge hprod_eu (mul_nonneg hσ.le (Real.exp_pos _).le)
                  (θ.infRate_nonneg 3 i)
            _ = _ := by ring
        have hσe_nn : 0 ≤ σ * Real.exp (-10) := mul_nonneg hσ.le (Real.exp_pos _).le
        exact le_trans (by simpa using mul_le_mul_of_nonneg_right hexp_ge1 hσe_nn)
          (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le)
    simpa using hmono
  have hg1_ge : σ * Real.exp (-10) ≤ g 1 := by linarith
  have hD_eq : randomObsDensity W θ 0 0 i 3 1 = Real.exp (-r * 1) * g 1 := by
    dsimp only [g, D]; rw [← mul_assoc, ← Real.exp_add]; simp
  rw [hD_eq]
  calc σ * Real.exp (-15) = Real.exp (-5) * (σ * Real.exp (-10)) := by
        rw [show (-15 : ℝ) = -5 + -10 by norm_num, Real.exp_add]; ring
    _ ≤ Real.exp (-r * 1) * g 1 :=
        mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hg1_ge
          (mul_nonneg hσ.le (Real.exp_pos _).le) (Real.exp_pos _).le

/-- Case-1 refutation of `eq:lik3-final` even with strictly positive branch lengths
`Δ₀ = Δ₁ = Δ₁₂ = Δ₂₁ = Δ₃₁ = 1` (`t₀ = -3`, `τ₂ = -2`, `τ₁ = -1`, `t₁ = -1`, `t₂ = t₃ = 0`):
for `W = DegreeDist.deterministic 3`, `i₀ = 0`, `j₁ = j₂ = j₃ = 0`, and sufficiently small
`σ > 0`, `literalLik3Final` is `O(σ^5)` while `treeLikelihood` is bounded below by `c * σ^3`,
so `literalLik3Final ≠ treeLikelihood`. -/
theorem literal_eq_lik3_final_strict_pos_false :
    let W := DegreeDist.deterministic 3
    let T : ContactTree :=
      .branch (-2) (.tip (-1) 0) (.branch (-1) (.tip 0 0) (.tip 0 0))
    ∃ θ : BranchingParams,
      0 < θ.β ∧ 0 < θ.μ ∧ 0 < θ.σ ∧
        T.IsStrictTimeOrdered (-3) ∧
        literalLik3Final W θ 0 3 0 0 0 1 1 1 1 1 ≠ treeLikelihood W θ 0 3 (-3) T := by
  intro W T
  let σ : ℝ := Real.exp (-50)
  have hσ_pos : 0 < σ := Real.exp_pos _
  have hσ_le : σ ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  let θ : BranchingParams := ⟨1, 1, σ, zero_le_one, zero_le_one, hσ_pos.le, by linarith⟩
  have hT_strict : T.IsStrictTimeOrdered (-3) := by simp [T]; norm_num
  have hk3 : (3 : ℕ) ≤ W.maxDeg := by rw [DegreeDist.deterministic_maxDeg]
  have hσe_nn : 0 ≤ σ * Real.exp 7 := mul_nonneg hσ_pos.le (Real.exp_pos _).le
  have hlit_ub : literalLik3Final W θ 0 3 0 0 0 1 1 1 1 1 ≤ 24 * σ ^ 5 * Real.exp 35 := by
    have hbd : ∀ j i : ℕ, i ≤ 3 →
        0 ≤ randomObsDensity W θ j 0 i 3 1 ∧
          randomObsDensity W θ j 0 i 3 1 ≤ σ * Real.exp 7 := fun j i hi => by
      refine ⟨randomObsDensity_nonneg W θ j le_rfl hk3 hi zero_le_one, ?_⟩
      have h := randomObsDensity_le_sigma_exp W θ j le_rfl hk3 hi zero_le_one
      rwa [show (2 * (W.maxDeg : ℝ) * θ.β + 1) * (1 - 0) = 7 by
        rw [DegreeDist.deterministic_maxDeg]; dsimp only [θ]; norm_num] at h
    have havg : ∀ j : ℕ, 0 ≤ avgNewbornObsDensity W (randomObsDensity W θ j 0) 1 ∧
        avgNewbornObsDensity W (randomObsDensity W θ j 0) 1 ≤ σ * Real.exp 7 := fun j => by
      rw [avgNewbornObsDensity_deterministic]; exact hbd j 0 (Nat.zero_le 3)
    obtain ⟨h0_nn, h0_le⟩ := hbd 1 0 (Nat.zero_le 3)
    obtain ⟨h1_nn, h1_le⟩ := hbd 2 1 (by norm_num)
    obtain ⟨h2_nn, h2_le⟩ := hbd 0 1 (by norm_num)
    obtain ⟨h3_nn, h3_le⟩ := hbd 0 2 (by norm_num)
    obtain ⟨ha0_nn, ha0_le⟩ := havg 0
    obtain ⟨ha2_nn, ha2_le⟩ := havg 2
    have hfac1 : randomObsDensity W θ 2 0 1 3 1 *
          avgNewbornObsDensity W (randomObsDensity W θ 0 0) 1 +
        avgNewbornObsDensity W (randomObsDensity W θ 2 0) 1 *
          randomObsDensity W θ 0 0 1 3 1 ≤ 2 * (σ * Real.exp 7) ^ 2 := by
      nlinarith [mul_le_mul h1_le ha0_le ha0_nn hσe_nn, mul_le_mul ha2_le h2_le h2_nn hσe_nn]
    have hfac2 : randomObsDensity W θ 0 0 2 3 1 *
          avgNewbornObsDensity W (randomObsDensity W θ 0 0) 1 +
        randomObsDensity W θ 0 0 2 3 1 *
          avgNewbornObsDensity W (randomObsDensity W θ 0 0) 1 ≤ 2 * (σ * Real.exp 7) ^ 2 := by
      nlinarith [mul_le_mul h3_le ha0_le ha0_nn hσe_nn]
    have hfac1_nn := add_nonneg (mul_nonneg h1_nn ha0_nn) (mul_nonneg ha2_nn h2_nn)
    have hfac2_nn := add_nonneg (mul_nonneg h3_nn ha0_nn) (mul_nonneg h3_nn ha0_nn)
    have hcoeff : (((3 - 0 : ℕ) : ℝ) * θ.β) * (((3 - 0 - 1 : ℕ) : ℝ) * θ.β) = 6 := by
      dsimp only [θ]; norm_num
    calc literalLik3Final W θ 0 3 0 0 0 1 1 1 1 1
        = (6 * randomObsDensity W θ 1 0 0 3 1) * _ * _ := by
          rw [literalLik3Final_def, ← hcoeff]; ring
      _ ≤ (6 * (σ * Real.exp 7)) * (2 * (σ * Real.exp 7) ^ 2) * (2 * (σ * Real.exp 7) ^ 2) :=
          mul_le_mul (mul_le_mul (by linarith) hfac1 hfac1_nn (mul_nonneg (by norm_num) hσe_nn))
            hfac2 hfac2_nn
            (mul_nonneg (mul_nonneg (by norm_num) hσe_nn) (mul_nonneg zero_le_two (sq_nonneg _)))
      _ = 24 * σ ^ 5 * (Real.exp 7) ^ 5 := by ring
      _ = 24 * σ ^ 5 * Real.exp 35 := by rw [← Real.exp_nat_mul 7 5]; norm_num
  have hexit0_le : θ.exitRate 3 0 ≤ 5 := by
    rw [BranchingParams.exitRate_def, BranchingParams.γ_def, BranchingParams.infRate_def]
    dsimp only [θ]; norm_num; linarith [hσ_le]
  have hexit1_le : θ.exitRate 3 1 ≤ 5 := by
    rw [BranchingParams.exitRate_def, BranchingParams.γ_def, BranchingParams.infRate_def]
    dsimp only [θ]; norm_num; linarith [hσ_le]
  let T₁ : ContactTree := .branch (-1) (.tip 0 0) (.tip 0 0)
  have hT₁_ord : T₁.IsTimeOrdered (-1) := by simp [T₁]
  have hT₁_ge : 4 * σ ^ 2 * Real.exp (-25) ≤ subtreeObsDensity W θ T₁ 1 3 2 := by
    rw [show T₁ = .branch (-1) (.tip 0 0) (.tip 0 0) from rfl, subtreeObsDensity_branch]
    have htip1 : (ContactTree.tip 0 0).IsTimeOrdered (-1) := by simp
    have hc₁_nn := branchInit_nonneg W θ (.tip 0 0) (.tip 0 0) htip1 htip1
    have h23_ge := randomObsDensity_det3_one_ge hσ_pos hσ_le (by norm_num) (by norm_num : 2 < 3)
    have h03_ge : σ * Real.exp (-5) ≤ randomObsDensity W θ 0 0 0 3 1 := by
      simpa using randomObsDensity_det3_0_3_ge hσ_pos hσ_le le_rfl zero_le_one
    have hc₁_ge : 4 * σ ^ 2 * Real.exp (-20) ≤ θ.infRate 3 1 *
        (subtreeObsDensity W θ (.tip 0 0) 2 3 1 * avgNewbornSubtreeObsDensity W θ (.tip 0 0) 1 +
          subtreeObsDensity W θ (.tip 0 0) 2 3 1 *
            avgNewbornSubtreeObsDensity W θ (.tip 0 0) 1) := by
      rw [subtreeObsDensity_tip, avgNewbornSubtreeObsDensity_tip,
        avgNewbornObsDensity_deterministic, neg_zero]
      have hinf : θ.infRate 3 1 = 2 := by
        rw [BranchingParams.infRate_def]; dsimp only [θ]; norm_num
      have hprod : σ ^ 2 * Real.exp (-20) ≤
          randomObsDensity W θ 0 0 2 3 1 * randomObsDensity W θ 0 0 0 3 1 := by
        rw [show (-20 : ℝ) = -15 + -5 by norm_num, Real.exp_add]
        calc σ ^ 2 * (Real.exp (-15) * Real.exp (-5)) =
              (σ * Real.exp (-15)) * (σ * Real.exp (-5)) := by ring
          _ ≤ _ := mul_le_mul h23_ge h03_ge (mul_nonneg hσ_pos.le (Real.exp_pos _).le)
              (randomObsDensity_nonneg W θ 0 le_rfl hk3 (by norm_num) zero_le_one)
      rw [hinf]; linarith
    have hlb := randomBranchSol_exp_neg_mul_le W θ hc₁_nn (zero_le_one : (0 : ℝ) ≤ 1) hk3
      (by norm_num : 1 ≤ 3) one_le_two
    simp only [show (2 : ℝ) - 1 = 1 by norm_num, mul_one,
      show -(-1 : ℝ) = 1 by norm_num] at hlb ⊢
    have hc₁_nn' : 0 ≤ 4 * σ ^ 2 * Real.exp (-20) :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Real.exp_pos _).le
    calc 4 * σ ^ 2 * Real.exp (-25) = (4 * σ ^ 2 * Real.exp (-20)) * Real.exp (-5) := by
          rw [show (-25 : ℝ) = -20 + -5 by norm_num, Real.exp_add]; ring
      _ ≤ _ := mul_le_mul hc₁_ge (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
          (hc₁_nn'.trans hc₁_ge)
      _ ≤ _ := hlb
  have htrue_lb : 12 * σ ^ 3 * Real.exp (-35) ≤ treeLikelihood W θ 0 3 (-3) T := by
    rw [treeLikelihood_def, show T = .branch (-2) (.tip (-1) 0) T₁ from rfl,
      subtreeObsDensity_branch]
    have htip2 : (ContactTree.tip (-1) 0).IsTimeOrdered (-2) := by simp
    have hc₂_nn := branchInit_nonneg W θ (.tip (-1) 0) T₁ htip2 (hT₁_ord.mono (by norm_num))
    have h03_2_ge : σ * Real.exp (-5) ≤ randomObsDensity W θ 0 1 0 3 2 := by
      have h := randomObsDensity_det3_0_3_ge hσ_pos hσ_le zero_le_one one_le_two
      dsimp only at h; rwa [show (2 : ℝ) - 1 = 1 by norm_num, mul_one] at h
    have hc₂_ge : 12 * σ ^ 3 * Real.exp (-30) ≤ θ.infRate 3 0 *
        (subtreeObsDensity W θ (.tip (-1) 0) 1 3 2 * avgNewbornSubtreeObsDensity W θ T₁ 2 +
          subtreeObsDensity W θ T₁ 1 3 2 * avgNewbornSubtreeObsDensity W θ (.tip (-1) 0) 2) := by
      have hinf : θ.infRate 3 0 = 3 := by
        rw [BranchingParams.infRate_def]; dsimp only [θ]; norm_num
      have ht1_nn : 0 ≤ subtreeObsDensity W θ (.tip (-1) 0) 1 3 2 *
          avgNewbornSubtreeObsDensity W θ T₁ 2 :=
        mul_nonneg (subtreeObsDensity_nonneg W θ htip2 hk3 (by norm_num) (by simp))
          (avgNewbornSubtreeObsDensity_nonneg W θ hT₁_ord (by simp [T₁]))
      have ht2_ge : 4 * σ ^ 3 * Real.exp (-30) ≤ subtreeObsDensity W θ T₁ 1 3 2 *
          avgNewbornSubtreeObsDensity W θ (.tip (-1) 0) 2 := by
        rw [avgNewbornSubtreeObsDensity_tip, avgNewbornObsDensity_deterministic,
          show -(-1 : ℝ) = 1 by norm_num, show (-30 : ℝ) = -25 + -5 by norm_num, Real.exp_add]
        calc 4 * σ ^ 3 * (Real.exp (-25) * Real.exp (-5)) =
              (4 * σ ^ 2 * Real.exp (-25)) * (σ * Real.exp (-5)) := by ring
          _ ≤ _ := mul_le_mul hT₁_ge h03_2_ge (mul_nonneg hσ_pos.le (Real.exp_pos _).le)
              (subtreeObsDensity_nonneg W θ hT₁_ord hk3 (by norm_num) (by simp [T₁]))
      rw [hinf]; linarith
    have hlb := randomBranchSol_exp_neg_mul_le W θ hc₂_nn (by norm_num : (0 : ℝ) ≤ 2) hk3
      (Nat.zero_le 3) (by norm_num : (2 : ℝ) ≤ -(-3))
    simp only [show -(-2 : ℝ) = 2 by norm_num, show -(-3 : ℝ) = 3 by norm_num,
      show (3 : ℝ) - 2 = 1 by norm_num, mul_one] at hlb ⊢
    have hc₂_nn' : 0 ≤ 12 * σ ^ 3 * Real.exp (-30) :=
      mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hσ_pos.le 3)) (Real.exp_pos _).le
    calc 12 * σ ^ 3 * Real.exp (-35) = (12 * σ ^ 3 * Real.exp (-30)) * Real.exp (-5) := by
          rw [show (-35 : ℝ) = -30 + -5 by norm_num, Real.exp_add]; ring
      _ ≤ _ := mul_le_mul hc₂_ge (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
          (hc₂_nn'.trans hc₂_ge)
      _ ≤ _ := hlb
  have hlt : 24 * σ ^ 5 * Real.exp 35 < 12 * σ ^ 3 * Real.exp (-35) := by
    have hlhs : 24 * σ ^ 5 * Real.exp 35 = 24 * Real.exp (-215) := by
      dsimp only [σ]; rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; norm_num
    have hrhs : 12 * σ ^ 3 * Real.exp (-35) = 12 * Real.exp (-185) := by
      dsimp only [σ]; rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; norm_num
    rw [hlhs, hrhs]
    have h30 : (2 : ℝ) < Real.exp 30 := by
      linarith [Real.add_one_lt_exp (by norm_num : (30 : ℝ) ≠ 0)]
    calc 24 * Real.exp (-215) < (12 * Real.exp 30) * Real.exp (-215) := by
          nlinarith [Real.exp_pos (-215 : ℝ)]
      _ = 12 * Real.exp (-185) := by rw [mul_assoc, ← Real.exp_add]; norm_num
  exact ⟨θ, by norm_num [θ], by norm_num [θ], hσ_pos, hT_strict,
    ne_of_lt (lt_of_le_of_lt hlit_ub (lt_of_lt_of_le hlt htrue_lb))⟩

/-! ### 2. Supercritical `n = 2` Counterexample (`eq:likelihood-conditioned`) -/

/-- Verbatim literal expression printed in `eq:likelihood-conditioned` (`thm:likelihood`)
evaluated at `n = 2` (1 internal branching node at `τ₁` and 2 tips `(t₁, j₁)`, `(t₂, j₂)`). -/
def literalThmLikelihoodN2 (W : DegreeDist) (θ : BranchingParams) (πCond : ℕ → ℕ → ℝ)
    (t₀ τ₁ t₁ t₂ : ℝ) (i₀ i₁ i₂ i_m j₁ j₂ : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (W.maxDeg + 1),
    W.w k *
      (∑ i' ∈ Finset.range (k + 1), πCond k i' / (1 - randomUnobs W θ i' k (-t₀))) *
      randomObsDensity W θ (i₀ + 1) 0 i₀ k (τ₁ - t₀) *
      (randomObsDensity W θ j₁ 0 i₁ k (t₁ - τ₁) *
        randomObsDensity W θ j₂ 0 i₂ k (t₂ - τ₁)) *
      (θ.infRate k i_m *
        (randomObsDensity W θ j₁ 0 (i_m + 1) k (t₁ - τ₁) *
            avgNewbornObsDensity W (randomObsDensity W θ j₂ 0) (t₂ - τ₁) +
          randomObsDensity W θ j₂ 0 (i_m + 1) k (t₂ - τ₁) *
            avgNewbornObsDensity W (randomObsDensity W θ j₁ 0) (t₁ - τ₁)))

/-- Defining equality for `literalThmLikelihoodN2`. -/
theorem literalThmLikelihoodN2_def (W : DegreeDist) (θ : BranchingParams)
    (πCond : ℕ → ℕ → ℝ) (t₀ τ₁ t₁ t₂ : ℝ) (i₀ i₁ i₂ i_m j₁ j₂ : ℕ) :
    literalThmLikelihoodN2 W θ πCond t₀ τ₁ t₁ t₂ i₀ i₁ i₂ i_m j₁ j₂ =
      ∑ k ∈ Finset.range (W.maxDeg + 1),
        W.w k *
          (∑ i' ∈ Finset.range (k + 1), πCond k i' / (1 - randomUnobs W θ i' k (-t₀))) *
          randomObsDensity W θ (i₀ + 1) 0 i₀ k (τ₁ - t₀) *
          (randomObsDensity W θ j₁ 0 i₁ k (t₁ - τ₁) *
            randomObsDensity W θ j₂ 0 i₂ k (t₂ - τ₁)) *
          (θ.infRate k i_m *
            (randomObsDensity W θ j₁ 0 (i_m + 1) k (t₁ - τ₁) *
                avgNewbornObsDensity W (randomObsDensity W θ j₂ 0) (t₂ - τ₁) +
              randomObsDensity W θ j₂ 0 (i_m + 1) k (t₂ - τ₁) *
                avgNewbornObsDensity W (randomObsDensity W θ j₁ 0) (t₁ - τ₁))) := by
  unfold literalThmLikelihoodN2; rfl

/-- Case-1 refutation of the literal expression in `eq:likelihood-conditioned`
(`thm:likelihood`) on a non-degenerate supercritical (`1 < W.meanDeg`, `0 < r`,
`eigenCharFun W θ r = 1`) two-tip tree (`n = 2`, `W = DegreeDist.deterministic 3`, `t₀ = -2`,
`τ₁ = -1`, `t₁ = t₂ = 0`, `j₁ = j₂ = 0`): for sufficiently small `σ > 0` and all
`i₀, i₁, i₂, i_m ≤ 3`, `literalThmLikelihoodN2` is `O(σ^4)` whereas `condTreeLikelihood` is
bounded below by `c * σ^2`, so `literalThmLikelihoodN2 ≠ condTreeLikelihood`. -/
theorem literal_eq_likelihood_conditioned_false :
    let W := DegreeDist.deterministic 3
    let T : ContactTree := .branch (-1) (.tip 0 0) (.tip 0 0)
    ∃ θ : BranchingParams, ∃ r : ℝ,
      0 < θ.β ∧ 0 < θ.μ ∧ 0 < θ.σ ∧
        1 < W.meanDeg ∧ 0 < r ∧ eigenCharFun W θ r = 1 ∧
        T.IsStrictTimeOrdered (-2) ∧
        ∀ i₀ ≤ 3, ∀ i₁ ≤ 3, ∀ i₂ ≤ 3, ∀ i_m ≤ 3,
          literalThmLikelihoodN2 W θ (condStationary θ r) (-2) (-1) 0 0 i₀ i₁ i₂ i_m 0 0 ≠
            condTreeLikelihood W θ (-2) (condStationary θ r) T := by
  intro W T
  let σ : ℝ := Real.exp (-50)
  have hσ_pos : 0 < σ := Real.exp_pos _
  have hσ_lt_one : σ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hσ_le : σ ≤ 1 := hσ_lt_one.le
  let θ : BranchingParams := ⟨1, 1, σ, zero_le_one, zero_le_one, hσ_pos.le, by linarith⟩
  let r : ℝ := (W.meanDeg - 1) * θ.β - θ.γ
  have hmean : 1 < W.meanDeg := by rw [DegreeDist.deterministic_meanDeg]; norm_num
  have hr_eq : r = 1 - σ := by
    dsimp only [r]
    rw [DegreeDist.deterministic_meanDeg, BranchingParams.γ_def]
    dsimp only [θ]; ring
  have hr_pos : 0 < r := by linarith
  have hr_gt : -θ.γ < r := by linarith [θ.γ_pos]
  have heig : eigenCharFun W θ r = 1 := by
    rw [eigenCharFun_eq_meanDeg_mul_beta_div W θ hr_gt,
      DegreeDist.deterministic_meanDeg, BranchingParams.γ_def]
    dsimp only [θ]; rw [hr_eq]; field_simp; norm_num
  have hT_strict : T.IsStrictTimeOrdered (-2) := by simp [T]
  have hk3 : (3 : ℕ) ≤ W.maxDeg := by rw [DegreeDist.deterministic_maxDeg]
  have hπ_nn : ∀ i' : ℕ, 0 ≤ condStationary θ r 3 i' := fun i' => by
    rw [condStationary_def]
    exact div_nonneg (prodFactor_nonneg θ hr_gt 3 i') (sum_prodFactor_pos θ hr_gt 3).le
  have hsurv_lb : ∀ i' ≤ 3, σ / 10 ≤ 1 - randomUnobs W θ i' 3 2 := fun i' hi' => by
    have hsub := (randomUnobs_spec W θ).sub_le_one_of_pos hk3 hi' (by norm_num : (0 : ℝ) ≤ 2)
    have hexit_ge : 1 ≤ θ.exitRate 3 i' := by
      rw [BranchingParams.exitRate_def, BranchingParams.γ_def, BranchingParams.infRate_def]
      dsimp only [θ]
      have hcast : (0 : ℝ) ≤ ((3 - i' : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hexit_le : θ.exitRate 3 i' ≤ 5 := by
      rw [BranchingParams.exitRate_def, BranchingParams.γ_def, BranchingParams.infRate_def]
      dsimp only [θ]
      have hcast : ((3 - i' : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (by omega : 3 - i' ≤ 3)
      linarith
    have hratio : σ / 5 ≤ θ.σ / θ.exitRate 3 i' := by
      change σ / 5 ≤ σ / θ.exitRate 3 i'
      exact div_le_div_of_nonneg_left hσ_pos.le (θ.exitRate_pos 3 i') hexit_le
    have hexp_le : Real.exp (-θ.exitRate 3 i' * 2) ≤ 1 / 2 := by
      have h2exp : (2 : ℝ) < Real.exp 2 := by
        linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
      have hexp2 : Real.exp (-2) ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) h2exp.le
      exact (Real.exp_le_exp.mpr (by linarith)).trans hexp2
    have hfac : 1 / 2 ≤ 1 - Real.exp (-θ.exitRate 3 i' * 2) := by linarith
    calc σ / 10 = (σ / 5) * (1 / 2) := by ring
      _ ≤ (θ.σ / θ.exitRate 3 i') * (1 - Real.exp (-θ.exitRate 3 i' * 2)) :=
          mul_le_mul hratio hfac (by norm_num) (div_nonneg hσ_pos.le (θ.exitRate_pos 3 i').le)
      _ ≤ 1 - randomUnobs W θ i' 3 2 := hsub
  have hroot_nn : 0 ≤ ∑ i' ∈ Finset.range 4,
      condStationary θ r 3 i' / (1 - randomUnobs W θ i' 3 2) :=
    Finset.sum_nonneg fun i' hi' => div_nonneg (hπ_nn i')
      (sub_nonneg.mpr (randomUnobs_le_one W θ hk3
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi')) (by norm_num)))
  have hroot_ub : ∑ i' ∈ Finset.range 4,
      condStationary θ r 3 i' / (1 - randomUnobs W θ i' 3 2) ≤ 10 / σ := by
    calc ∑ i' ∈ Finset.range 4, condStationary θ r 3 i' / (1 - randomUnobs W θ i' 3 2)
        ≤ ∑ i' ∈ Finset.range 4, condStationary θ r 3 i' / (σ / 10) := by
          refine Finset.sum_le_sum fun i' hi' => ?_
          have hi'_le : i' ≤ 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi')
          exact div_le_div_of_nonneg_left (hπ_nn i') (by positivity) (hsurv_lb i' hi'_le)
      _ = (10 / σ) * ∑ i' ∈ Finset.range 4, condStationary θ r 3 i' := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i' _ => by ring
      _ = 10 / σ := by rw [sum_condStationary θ hr_gt 3, mul_one]
  have hσe_nn : 0 ≤ σ * Real.exp 7 := mul_nonneg hσ_pos.le (Real.exp_pos _).le
  have hbd : ∀ j i : ℕ, i ≤ 3 →
      0 ≤ randomObsDensity W θ j 0 i 3 1 ∧
        randomObsDensity W θ j 0 i 3 1 ≤ σ * Real.exp 7 := fun j i hi => by
    refine ⟨randomObsDensity_nonneg W θ j le_rfl hk3 hi zero_le_one, ?_⟩
    have h := randomObsDensity_le_sigma_exp W θ j le_rfl hk3 hi zero_le_one
    rwa [show (2 * (W.maxDeg : ℝ) * θ.β + 1) * (1 - 0) = 7 by
      rw [DegreeDist.deterministic_maxDeg]; dsimp only [θ]; norm_num] at h
  have havg0 : 0 ≤ avgNewbornObsDensity W (randomObsDensity W θ 0 0) 1 ∧
      avgNewbornObsDensity W (randomObsDensity W θ 0 0) 1 ≤ σ * Real.exp 7 := by
    rw [avgNewbornObsDensity_deterministic]; exact hbd 0 0 (Nat.zero_le 3)
  have hπ0 : condStationary θ r 3 0 = 2 / 5 := by
    rw [condStationary_zero θ hr_gt 3, BranchingParams.γ_def]
    dsimp only [θ]; rw [hr_eq]; norm_num
  have hrhs_lb : (12 / 5 : ℝ) * σ ^ 2 * Real.exp (-25) ≤
      condTreeLikelihood W θ (-2) (condStationary θ r) T := by
    rw [condTreeLikelihood_def, DegreeDist.deterministic_maxDeg]
    rw [Finset.sum_eq_single 3 (fun k _ hne => by simp [W, hne])
        (fun h => absurd (Finset.mem_range.mpr (by norm_num)) h),
      DegreeDist.deterministic_w_self, one_mul]
    have hterm_nn : ∀ i' ∈ Finset.range 4,
        0 ≤ (condStationary θ r 3 i' / (1 - randomUnobs W θ i' 3 (-(-2)))) *
          treeLikelihood W θ i' 3 (-2) T := fun i' hi' => by
      have hi'_le : i' ≤ 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi')
      have hlt1 := randomUnobs_lt_one W θ hk3 hi'_le hσ_pos (by norm_num : (0 : ℝ) < -(-2))
      exact mul_nonneg (div_nonneg (hπ_nn i') (sub_nonneg.mpr hlt1.le))
        (treeLikelihood_nonneg W θ hT_strict.toIsTimeOrdered hk3 hi'_le)
    have h0_mem : 0 ∈ Finset.range 4 := Finset.mem_range.mpr (by norm_num)
    have hsingle := Finset.single_le_sum hterm_nn h0_mem
    have hsurv0_pos : 0 < 1 - randomUnobs W θ 0 3 2 :=
      sub_pos.mpr (randomUnobs_lt_one W θ hk3 (Nat.zero_le 3) hσ_pos two_pos)
    have hsurv0_le1 : 1 - randomUnobs W θ 0 3 2 ≤ 1 := by
      linarith [randomUnobs_nonneg W θ hk3 (Nat.zero_le 3) (by norm_num : (0 : ℝ) ≤ 2)]
    have hcoeff_lb : (2 / 5 : ℝ) ≤ condStationary θ r 3 0 / (1 - randomUnobs W θ 0 3 (-(-2))) := by
      rw [show -(-2 : ℝ) = 2 by norm_num, hπ0]
      exact (le_div_iff₀ hsurv0_pos).mpr (by nlinarith)
    have htree_lb : 6 * σ ^ 2 * Real.exp (-25) ≤ treeLikelihood W θ 0 3 (-2) T := by
      rw [treeLikelihood_def, show T = .branch (-1) (.tip 0 0) (.tip 0 0) from rfl,
        subtreeObsDensity_branch]
      have htip0 : (ContactTree.tip 0 0).IsTimeOrdered (-1) := by simp
      have hc_nn := branchInit_nonneg W θ (.tip 0 0) (.tip 0 0) htip0 htip0
      have h13_ge := randomObsDensity_det3_one_ge hσ_pos hσ_le le_rfl (by norm_num : 1 < 3)
      have h03_ge : σ * Real.exp (-5) ≤ randomObsDensity W θ 0 0 0 3 1 := by
        simpa using randomObsDensity_det3_0_3_ge hσ_pos hσ_le le_rfl zero_le_one
      have hc_ge : 6 * σ ^ 2 * Real.exp (-20) ≤ θ.infRate 3 0 *
          (subtreeObsDensity W θ (.tip 0 0) 1 3 1 * avgNewbornSubtreeObsDensity W θ (.tip 0 0) 1 +
            subtreeObsDensity W θ (.tip 0 0) 1 3 1 *
              avgNewbornSubtreeObsDensity W θ (.tip 0 0) 1) := by
        rw [subtreeObsDensity_tip, avgNewbornSubtreeObsDensity_tip,
          avgNewbornObsDensity_deterministic, neg_zero]
        have hinf : θ.infRate 3 0 = 3 := by
          rw [BranchingParams.infRate_def]; dsimp only [θ]; norm_num
        have hprod : σ ^ 2 * Real.exp (-20) ≤
            randomObsDensity W θ 0 0 1 3 1 * randomObsDensity W θ 0 0 0 3 1 := by
          rw [show (-20 : ℝ) = -15 + -5 by norm_num, Real.exp_add]
          calc σ ^ 2 * (Real.exp (-15) * Real.exp (-5)) =
                (σ * Real.exp (-15)) * (σ * Real.exp (-5)) := by ring
            _ ≤ _ := mul_le_mul h13_ge h03_ge (mul_nonneg hσ_pos.le (Real.exp_pos _).le)
                (randomObsDensity_nonneg W θ 0 le_rfl hk3 (by norm_num) zero_le_one)
        rw [hinf]; linarith
      have hexit0_le : θ.exitRate 3 0 ≤ 5 := by
        rw [BranchingParams.exitRate_def, BranchingParams.γ_def, BranchingParams.infRate_def]
        dsimp only [θ]; norm_num; linarith [hσ_le]
      have hlb := randomBranchSol_exp_neg_mul_le W θ hc_nn (zero_le_one : (0 : ℝ) ≤ 1) hk3
        (Nat.zero_le 3) (by norm_num : (1 : ℝ) ≤ -(-2))
      simp only [show -(-1 : ℝ) = 1 by norm_num, show -(-2 : ℝ) = 2 by norm_num,
        show (2 : ℝ) - 1 = 1 by norm_num, mul_one] at hlb ⊢
      have hc_nn' : 0 ≤ 6 * σ ^ 2 * Real.exp (-20) :=
        mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Real.exp_pos _).le
      calc 6 * σ ^ 2 * Real.exp (-25) = (6 * σ ^ 2 * Real.exp (-20)) * Real.exp (-5) := by
            rw [show (-25 : ℝ) = -20 + -5 by norm_num, Real.exp_add]; ring
        _ ≤ _ := mul_le_mul hc_ge (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
            (hc_nn'.trans hc_ge)
        _ ≤ _ := hlb
    have htree_nn : 0 ≤ treeLikelihood W θ 0 3 (-2) T :=
      treeLikelihood_nonneg W θ hT_strict.toIsTimeOrdered hk3 (Nat.zero_le 3)
    calc (12 / 5 : ℝ) * σ ^ 2 * Real.exp (-25) = (2 / 5 : ℝ) * (6 * σ ^ 2 * Real.exp (-25)) := by
          ring
      _ ≤ (condStationary θ r 3 0 / (1 - randomUnobs W θ 0 3 (-(-2)))) *
            treeLikelihood W θ 0 3 (-2) T :=
          mul_le_mul hcoeff_lb htree_lb (by positivity) (by positivity)
      _ ≤ _ := hsingle
  refine ⟨θ, r, by norm_num [θ], by norm_num [θ], hσ_pos, hmean, hr_pos, heig, hT_strict, ?_⟩
  intro i₀ hi₀ i₁ hi₁ i₂ hi₂ i_m hi_m
  have hlit_ub : literalThmLikelihoodN2 W θ (condStationary θ r) (-2) (-1) 0 0 i₀ i₁ i₂ i_m 0 0 ≤
      60 * σ ^ 4 * Real.exp 35 := by
    rw [literalThmLikelihoodN2_def, DegreeDist.deterministic_maxDeg]
    rw [Finset.sum_eq_single 3 (fun k _ hne => by simp [W, hne])
        (fun h => absurd (Finset.mem_range.mpr (by norm_num)) h),
      DegreeDist.deterministic_w_self, one_mul]
    simp only [show -(-2 : ℝ) = 2 by norm_num, show (-1 : ℝ) - -2 = 1 by norm_num, sub_neg_eq_add,
      zero_add]
    obtain ⟨h0_nn, h0_le⟩ := hbd (i₀ + 1) i₀ hi₀
    obtain ⟨h1_nn, h1_le⟩ := hbd 0 i₁ hi₁
    obtain ⟨h2_nn, h2_le⟩ := hbd 0 i₂ hi₂
    obtain ⟨ha0_nn, ha0_le⟩ := havg0
    have hpair_nn : 0 ≤ randomObsDensity W θ 0 0 i₁ 3 1 * randomObsDensity W θ 0 0 i₂ 3 1 :=
      mul_nonneg h1_nn h2_nn
    have hpair_le : randomObsDensity W θ 0 0 i₁ 3 1 * randomObsDensity W θ 0 0 i₂ 3 1 ≤
        (σ * Real.exp 7) ^ 2 := by
      rw [sq]; exact mul_le_mul h1_le h2_le h2_nn hσe_nn
    have hbr_nn : 0 ≤ θ.infRate 3 i_m *
        (randomObsDensity W θ 0 0 (i_m + 1) 3 1 *
            avgNewbornObsDensity W (randomObsDensity W θ 0 0) 1 +
          randomObsDensity W θ 0 0 (i_m + 1) 3 1 *
            avgNewbornObsDensity W (randomObsDensity W θ 0 0) 1) := by
      rcases eq_or_lt_of_le hi_m with rfl | him
      · simp [BranchingParams.infRate_self]
      · exact mul_nonneg (θ.infRate_nonneg 3 i_m) (add_nonneg
          (mul_nonneg (hbd 0 (i_m + 1) him).1 ha0_nn)
          (mul_nonneg (hbd 0 (i_m + 1) him).1 ha0_nn))
    have hbr_le : θ.infRate 3 i_m *
        (randomObsDensity W θ 0 0 (i_m + 1) 3 1 *
            avgNewbornObsDensity W (randomObsDensity W θ 0 0) 1 +
          randomObsDensity W θ 0 0 (i_m + 1) 3 1 *
            avgNewbornObsDensity W (randomObsDensity W θ 0 0) 1) ≤
        6 * (σ * Real.exp 7) ^ 2 := by
      rcases eq_or_lt_of_le hi_m with rfl | him
      · simp only [BranchingParams.infRate_self, zero_mul]
        exact mul_nonneg (by norm_num) (sq_nonneg _)
      · obtain ⟨hm_nn, hm_le⟩ := hbd 0 (i_m + 1) him
        have hsum_le : randomObsDensity W θ 0 0 (i_m + 1) 3 1 *
              avgNewbornObsDensity W (randomObsDensity W θ 0 0) 1 +
            randomObsDensity W θ 0 0 (i_m + 1) 3 1 *
              avgNewbornObsDensity W (randomObsDensity W θ 0 0) 1 ≤
            2 * (σ * Real.exp 7) ^ 2 := by
          nlinarith [mul_le_mul hm_le ha0_le ha0_nn hσe_nn]
        have hinf_le : θ.infRate 3 i_m ≤ 3 := by
          rw [BranchingParams.infRate_def]; dsimp only [θ]
          have hcast : ((3 - i_m : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (by omega : 3 - i_m ≤ 3)
          linarith
        calc θ.infRate 3 i_m * _ ≤ 3 * (2 * (σ * Real.exp 7) ^ 2) :=
              mul_le_mul hinf_le hsum_le (add_nonneg (mul_nonneg hm_nn ha0_nn)
                (mul_nonneg hm_nn ha0_nn)) (by norm_num)
          _ = 6 * (σ * Real.exp 7) ^ 2 := by ring
    have h12 : (∑ i' ∈ Finset.range (3 + 1),
          condStationary θ r 3 i' / (1 - randomUnobs W θ i' 3 2)) *
        randomObsDensity W θ (i₀ + 1) 0 i₀ 3 1 ≤ (10 / σ) * (σ * Real.exp 7) :=
      mul_le_mul hroot_ub h0_le h0_nn (by positivity)
    have h123 : (∑ i' ∈ Finset.range (3 + 1),
          condStationary θ r 3 i' / (1 - randomUnobs W θ i' 3 2)) *
        randomObsDensity W θ (i₀ + 1) 0 i₀ 3 1 *
        (randomObsDensity W θ 0 0 i₁ 3 1 * randomObsDensity W θ 0 0 i₂ 3 1) ≤
        ((10 / σ) * (σ * Real.exp 7)) * (σ * Real.exp 7) ^ 2 :=
      mul_le_mul h12 hpair_le hpair_nn (by positivity)
    have h1234 := mul_le_mul h123 hbr_le hbr_nn (by positivity)
    calc (∑ i' ∈ Finset.range (3 + 1),
            condStationary θ r 3 i' / (1 - randomUnobs W θ i' 3 2)) *
          randomObsDensity W θ (i₀ + 1) 0 i₀ 3 1 *
          (randomObsDensity W θ 0 0 i₁ 3 1 * randomObsDensity W θ 0 0 i₂ 3 1) *
          (θ.infRate 3 i_m *
            (randomObsDensity W θ 0 0 (i_m + 1) 3 1 *
                avgNewbornObsDensity W (randomObsDensity W θ 0 0) 1 +
              randomObsDensity W θ 0 0 (i_m + 1) 3 1 *
                avgNewbornObsDensity W (randomObsDensity W θ 0 0) 1))
        ≤ ((10 / σ) * (σ * Real.exp 7)) * (σ * Real.exp 7) ^ 2 * (6 * (σ * Real.exp 7) ^ 2) :=
          h1234
      _ = 60 * σ ^ 4 * (Real.exp 7) ^ 5 := by
          have hσ_ne : σ ≠ 0 := hσ_pos.ne'
          field_simp [hσ_ne]; ring
      _ = 60 * σ ^ 4 * Real.exp 35 := by rw [← Real.exp_nat_mul 7 5]; norm_num
  have hlt : 60 * σ ^ 4 * Real.exp 35 < (12 / 5 : ℝ) * σ ^ 2 * Real.exp (-25) := by
    have hlhs : 60 * σ ^ 4 * Real.exp 35 = 60 * Real.exp (-165) := by
      dsimp only [σ]; rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; norm_num
    have hrhs : (12 / 5 : ℝ) * σ ^ 2 * Real.exp (-25) = (12 / 5 : ℝ) * Real.exp (-125) := by
      dsimp only [σ]; rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; norm_num
    rw [hlhs, hrhs]
    have h40 : (25 : ℝ) < Real.exp 40 := by
      linarith [Real.add_one_lt_exp (by norm_num : (40 : ℝ) ≠ 0)]
    calc 60 * Real.exp (-165) < ((12 / 5 : ℝ) * Real.exp 40) * Real.exp (-165) := by
          nlinarith [Real.exp_pos (-165 : ℝ)]
      _ = (12 / 5 : ℝ) * Real.exp (-125) := by rw [mul_assoc, ← Real.exp_add]; norm_num
  exact ne_of_lt (lt_of_le_of_lt hlit_ub (lt_of_lt_of_le hlt hrhs_lb))

end Papers.arxiv_2606_19405
