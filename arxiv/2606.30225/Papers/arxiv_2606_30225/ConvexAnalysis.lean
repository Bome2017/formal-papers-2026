module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sadok Jerad, "Fast Adaptive Tensor Methods
   Under Local Smoothness", arXiv:2606.30225 (v1), https://arxiv.org/abs/2606.30225v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2606_30225.Basic
public import Papers.arxiv_2606_30225.LocalSmoothness
public import Papers.arxiv_2606_30225.NonconvexAnalysis

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Positivity

/-!
# Convex Complexity Analysis for `ARp-LS`

Suboptimality-gradient estimates under convexity and bounded initial sublevel sets, gradient-halving
iteration bounds prior to reaching $\varepsilon$-suboptimality, Nesterov's scalar power-recurrence
inequality, large/small gradient index-set decomposition, and worst-case iteration and evaluation
complexity of `ARp-LS` in the convex regime, proved strictly under standard Lean axioms.

## Main declarations

- `sub_le_mul_norm_gradient_of_convexOn`, `sub_le_mul_norm_gradient_of_isARpLSRunUpTo`: first-order
  convexity bound `f z - f xStar ≤ D * ‖gradient f z‖` on points within distance `D` of `xStar`,
  and its specialization along an `ARp-LS` trajectory with bounded initial sublevel set.
- `card_succGradDecrFinset_le_convex`, `card_succGradDecrFinset_le_convex_of_le_D`: bound on
  `|S_k^{g↘}|` in terms of `|S_k^{decr}|` in the convex suboptimality regime, both unconditionally
  (with `max D ε`) and under `ε ≤ D`.
- `nesterov_rpow_rec_step`, `nesterov_rpow_rec`, `one_div_ge_rpow_of_nesterov_rpow_rec`,
  `nesterov_rpow_rec_upper`: Nesterov scalar recurrence `ν_t - ν_{t+1} ≥ ν_t^{(p+1)/p}` and the
  resulting polynomial decay bounds.
- `largeGradDecrFinset`, `smallGradDecrFinset`, `card_largeGradDecrFinset_le`,
  `card_smallGradDecrFinset_le`: partition of `S_k^{decr}` at threshold `ς` and separate
  cardinality bounds for the large-gradient and small-gradient regimes.
- `card_succStepDecrFinset_le_convex`, `card_succFinset_le_convex`,
  `iter_le_convex_of_isARpLSRunUpTo`, `card_succFinset_le_convex_of_le_D`,
  `iter_le_convex_of_le_D`, `card_succFinset_le_convex_of_le_D_and_exp_neg_two`,
  `iter_le_convex_of_le_D_and_exp_neg_two`: convex successful-step and total-iteration complexity
  bounds with `kappaStarConvex`.

## Source correspondence

`document.tex` (`arXiv:2606.30225v1`, Section 3.2 and Appendix):
- `\label{assum5}`, `\label{Deltakgk}`:
  `sub_le_mul_norm_gradient_of_convexOn`, `sub_le_mul_norm_gradient_of_isARpLSRunUpTo`.
- `\label{Skgboundconvex}`,
  `\label{gkplusovergkconvex}`: `card_succGradDecrFinset_le_convex`,
  `card_succGradDecrFinset_le_convex_of_le_D`.
- `\label{nutbound}`: `nesterov_rpow_rec_step`, `nesterov_rpow_rec`,
  `one_div_ge_rpow_of_nesterov_rpow_rec`, `nesterov_rpow_rec_upper`.
- `\label{largesmallgrad}`, `\label{Skdecrbound}`:
  `largeGradDecrFinset`, `smallGradDecrFinset`, `card_largeGradDecrFinset_le`,
  `card_smallGradDecrFinset_le`, `card_succStepDecrFinset_le_convex`.
- `\label{complexsconvex}`, `\label{kapstarconvexdef}`: `card_succFinset_le_convex`,
  `iter_le_convex_of_isARpLSRunUpTo`, `iter_le_convex_of_le_D_and_exp_neg_two`.

## Formalization Notes

In `\label{gkplusovergkconvex}`, the step `\max(\varsigma D / \varepsilon, 1) \le D / \varepsilon`
requires `ε ≤ D`; replacing `D` by `max D ε` inside the logarithm yields an unconditional bound for
all `D > 0` and `ε ∈ (0, 1]`, specializing verbatim when `ε ≤ D`. In `\label{nutbound}`, the
equality `(ν_0^{-1/p} + t / p)^p = (t + p)^p / (ν_0 p^p)` conflates `ν_0^{-1/p} + t / p` with
`(1 + t / p) ν_0^{-1/p}`, dropping the `κ_C^{-1}` dependence on `D` and `σ_max` in
`\label{SkdecrS}`; `kappaStarConvex` restores this factor. See `README.md#formalization-notes`.
-/

public section

open Filter Set Topology Optimization
open scoped RealInnerProductSpace

namespace Papers.arxiv_2606_30225

section SuboptimalityGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- First-order convexity suboptimality bound: if `f` is differentiable and convex on `E` and
`‖z - xStar‖ ≤ D`, then `f z - f xStar ≤ D * ‖gradient f z‖`. -/
theorem sub_le_mul_norm_gradient_of_convexOn {f : E → ℝ} (hf : Differentiable ℝ f)
    (hconv : ConvexOn ℝ Set.univ f) {xStar z : E} {D : ℝ} (hD : ‖z - xStar‖ ≤ D) :
    f z - f xStar ≤ D * ‖gradient f z‖ := by
  let g : ℝ → ℝ := fun t ↦ f (z + t • (xStar - z))
  have hg_conv : ConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
    have haff : z + (a * s + b * t) • (xStar - z) =
        a • (z + s • (xStar - z)) + b • (z + t • (xStar - z)) := by
      calc z + (a * s + b * t) • (xStar - z)
          = (a + b) • z + (a * s + b * t) • (xStar - z) := by rw [hab, one_smul]
        _ = a • (z + s • (xStar - z)) + b • (z + t • (xStar - z)) := by module
    dsimp only [g]
    simp only [smul_eq_mul]
    rw [haff]
    exact hconv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hg_deriv : HasDerivAt g ⟪gradient f z, xStar - z⟫ 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ z + t • (xStar - z)) (xStar - z) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (xStar - z)).const_add z
    have hf0 : HasFDerivAt f (InnerProductSpace.toDual ℝ E (gradient f z))
        (z + (0 : ℝ) • (xStar - z)) := by
      simpa using (hf z).hasGradientAt.hasFDerivAt
    simpa [g, Function.comp_def] using hf0.comp_hasDerivAt (0 : ℝ) hlin
  have hslope := hg_conv.deriv_le_slope (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    zero_lt_one hg_deriv.differentiableAt
  rw [hg_deriv.deriv, slope_def_field] at hslope
  have htan : f z + ⟪gradient f z, xStar - z⟫ ≤ f xStar := by
    dsimp only [g] at hslope
    simp only [zero_smul, add_zero, one_smul, add_sub_cancel, sub_zero, div_one] at hslope
    linarith
  have hneg : ⟪gradient f z, xStar - z⟫ = -⟪gradient f z, z - xStar⟫ := by
    rw [show xStar - z = -(z - xStar) by abel, inner_neg_right]
  have hsub : f z - f xStar ≤ ⟪gradient f z, z - xStar⟫ := by linarith
  calc f z - f xStar
      ≤ ⟪gradient f z, z - xStar⟫ := hsub
    _ ≤ ‖gradient f z‖ * ‖z - xStar‖ := real_inner_le_norm _ _
    _ ≤ ‖gradient f z‖ * D := mul_le_mul_of_nonneg_left hD (norm_nonneg _)
    _ = D * ‖gradient f z‖ := mul_comm _ _

/-- Trajectory specialization of the convex suboptimality bound: along an `ARp-LS` run with
`f (x i) ≤ f (x 0)` and initial sublevel diameter bound `D`, every iterate `i ≤ K` satisfies
`f (x i) - f xStar ≤ D * ‖gradient f (x i)‖`. -/
theorem sub_le_mul_norm_gradient_of_isARpLSRunUpTo
    {f : E → ℝ} {p : ℕ} {σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε D : ℝ}
    {x s : ℕ → E} {σ : ℕ → ℝ} {xStar : E} {K i : ℕ}
    (hparam : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε)
    (hf : ContDiff ℝ p f) (hconv : ConvexOn ℝ Set.univ f)
    (hlevel : ∀ z : E, f z ≤ f (x 0) → ‖z - xStar‖ ≤ D)
    (hrun : IsARpLSRunUpTo f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ K)
    (hi : i ≤ K) :
    f (x i) - f xStar ≤ D * ‖gradient f (x i)‖ := by
  have hp_ne : (p : WithTop ℕ∞) ≠ 0 := by
    have hp1 := hparam.p_ge_one
    exact_mod_cast (by omega : p ≠ 0)
  have hf_diff : Differentiable ℝ f := hf.differentiable hp_ne
  have hfi : f (x i) ≤ f (x 0) :=
    f_antitone_of_isARpLSRunUpTo hparam hrun 0 i (Nat.zero_le i) hi
  exact sub_le_mul_norm_gradient_of_convexOn hf_diff hconv (hlevel (x i) hfi)

private lemma pos_of_eps_le_mul_norm {ε D g : ℝ} (hε : 0 < ε) (hg : 0 ≤ g) (hle : ε ≤ D * g) :
    0 < D ∧ 0 < g := by
  have hDg_pos : 0 < D * g := lt_of_lt_of_le hε hle
  have hD_pos : 0 < D := by
    by_contra hD_le
    push Not at hD_le
    have hnonpos : D * g ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hD_le hg
    linarith
  have hg_pos : 0 < g := by
    by_contra hg_le
    push Not at hg_le
    have hnonpos : D * g ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hD_pos.le hg_le
    linarith
  exact ⟨hD_pos, hg_pos⟩

end SuboptimalityGradient

section GradDecrBoundConvex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Unconditional upper bound on the number of gradient-halving successful steps in the convex
regime prior to reaching `ε`-suboptimality, using `max D ε` so the logarithmic factor remains
nonnegative even when `D < ε`. -/
theorem card_succGradDecrFinset_le_convex
    {f : E → ℝ} {p : ℕ} {σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε D : ℝ}
    {M₀ M₁ : ℕ → ℝ} {x s : ℕ → E} {σ : ℕ → ℝ} {xStar : E} {k : ℕ}
    (hparam : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε)
    (hf : ContDiff ℝ p f)
    (hconv : ConvexOn ℝ Set.univ f)
    (hlevel : ∀ z : E, f z ≤ f (x 0) → ‖z - xStar‖ ≤ D)
    (htens : HasLowerBoundedDirectionalTensors f p M₀ M₁)
    (hσ0 : σMin ≤ σ 0)
    (hrun : IsARpLSRunUpTo f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ (k + 1))
    (hΔ_ge : ∀ i ≤ k, ε ≤ f (x i) - f xStar) :
    ((succGradDecrFinset f x s k).card : ℝ) ≤
      Real.log (max D ε * kappaUp p σMin ϑ ς θ₁ M₀ M₁ / ε) *
          ((succStepDecrFinset f p ς κθ θ₁ x s σ k).card : ℝ) / Real.log 2 +
        (|Real.log ε| + Real.log D + Real.log ‖gradient f (x 0)‖) / Real.log 2 + 1 := by
  classical
  have hε_pos : 0 < ε := hparam.ε_pos
  have hε_le : ε ≤ 1 := hparam.ε_le_one
  have hDg : ∀ i ≤ k, ε ≤ D * ‖gradient f (x i)‖ := fun i hi ↦
    (hΔ_ge i hi).trans
      (sub_le_mul_norm_gradient_of_isARpLSRunUpTo hparam hf hconv hlevel hrun
        (Nat.le_succ_of_le hi))
  obtain ⟨hD_pos, hg0_pos⟩ :=
    pos_of_eps_le_mul_norm hε_pos (norm_nonneg _) (hDg 0 (Nat.zero_le k))
  have hg_pos : ∀ i ≤ k, 0 < ‖gradient f (x i)‖ := fun i hi ↦
    (pos_of_eps_le_mul_norm hε_pos (norm_nonneg _) (hDg i hi)).2
  let G' : Finset ℕ := (succGradDecrFinset f x s k).erase k
  let D' : Finset ℕ := (succStepDecrFinset f p ς κθ θ₁ x s σ k).erase k
  have hG'_sub : G' ⊆ Finset.range k := by
    intro i hi
    rcases Finset.mem_erase.mp hi with ⟨hne, hiG⟩
    have hi_le := ((mem_succFinset x s k i).mp ((mem_succGradDecrFinset f x s k i).mp hiG).1).1
    exact Finset.mem_range.mpr (lt_of_le_of_ne hi_le hne)
  have hD'_sub : D' ⊆ Finset.range k := by
    intro i hi
    rcases Finset.mem_erase.mp hi with ⟨hne, hiD⟩
    have hi_le :=
      ((mem_succFinset x s k i).mp ((mem_succStepDecrFinset f p ς κθ θ₁ x s σ k i).mp hiD).1).1
    exact Finset.mem_range.mpr (lt_of_le_of_ne hi_le hne)
  have hdisj : Disjoint G' D' :=
    (disjoint_succGradDecr_succStepDecr f p ς κθ θ₁ x s σ k).mono
      (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  let κup : ℝ := kappaUp p σMin ϑ ς θ₁ M₀ M₁
  let R : ℝ := max D ε * κup / ε
  have hκup_ge : 8 ≤ κup :=
    eight_le_kappaUp hparam.p_ge_one σMin ς hparam.ϑ_ge_one hparam.θ₁_ge_one M₀ M₁
  have hmax_ge_ε : ε ≤ max D ε := le_max_right D ε
  have hR_ge_one : 1 ≤ R := by
    dsimp [R]
    rw [one_le_div hε_pos]
    calc ε = ε * 1 := (mul_one ε).symm
      _ ≤ max D ε * κup :=
          mul_le_mul hmax_ge_ε (by linarith) zero_le_one (le_trans hε_pos.le hmax_ge_ε)
  have hstep_bound : ∀ i ∈ Finset.range k,
      ‖gradient f (x (i + 1))‖ / ‖gradient f (x i)‖ ≤
        (if i ∈ G' then (1 / 2 : ℝ) else 1) * (if i ∈ D' then R else 1) := by
    intro i hi
    have hik : i < k := Finset.mem_range.mp hi
    have hstep_i := ((isARpLSRunUpTo_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hrun).2 i
      (Nat.lt_succ_of_lt hik)
    have hgi_pos : 0 < ‖gradient f (x i)‖ := hg_pos i hik.le
    by_cases hx : x (i + 1) = x i + s i
    · have hiS : i ∈ succFinset x s k := (mem_succFinset x s k i).mpr ⟨hik.le, hx⟩
      have hiU : i ∈ succGradDecrFinset f x s k ∪ succStepDecrFinset f p ς κθ θ₁ x s σ k := by
        rwa [← succFinset_eq_union hrun]
      rcases Finset.mem_union.mp hiU with hiG | hiD
      · have hiG' : i ∈ G' := Finset.mem_erase.mpr ⟨hik.ne, hiG⟩
        have hi_not_D' : i ∉ D' := Finset.disjoint_left.mp hdisj hiG'
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hiG' h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hi_not_D', mul_one, hx]
        have hle := ((mem_succGradDecrFinset f x s k i).mp hiG).2
        rw [div_le_iff₀ hgi_pos]
        linarith
      · have hiD' : i ∈ D' := Finset.mem_erase.mpr ⟨hik.ne, hiD⟩
        have hi_not_G' : i ∉ G' := Finset.disjoint_right.mp hdisj hiD'
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi_not_G',
          ite_eq_left_iff.mpr fun h ↦ absurd hiD' h, one_mul, hx]
        have hnot_rej : ¬ ARpLSReject f p ϑ ς κθ θ₁ η₁ (x i) (s i) (σ i) :=
          hstep_i.x_succ_eq_add_iff_not_reject.mp hx
        have hnot_grad : ¬ ARpLSRejectGrad f p ς ϑ θ₁ (x i) (s i) (σ i) := fun h ↦
          hnot_rej ((arpLSReject_iff _ _ _ _ _ _ _ _ _ _).mpr (Or.inr (Or.inl h)))
        rw [arpLSRejectGrad_iff, not_lt] at hnot_grad
        have hs_le := norm_step_le_muConst_div hparam hf htens hσ0 hrun (Nat.lt_succ_of_lt hik)
        have hσi_pos : 0 < σ i := hrun.sigma_pos hparam i (Nat.le_succ_of_le hik.le)
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hparam.p_ge_one
        have hσs_le : σ i * ‖s i‖ ^ p ≤ muConst p σMin ς M₀ M₁ ^ p := by
          have hpow := pow_le_pow_left₀ (norm_nonneg _) hs_le p
          rw [div_pow, ← Real.rpow_natCast ((σ i) ^ ((1 : ℝ) / (p : ℝ))) p,
            ← Real.rpow_mul hσi_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hpow
          exact ((le_div_iff₀ hσi_pos).mp hpow).trans_eq' (mul_comm _ _)
        have hmax_le : max ς ‖gradient f (x i)‖ ≤ (max D ε / ε) * ‖gradient f (x i)‖ := by
          refine max_le ?_ ?_
          · have hD_le_max : D ≤ max D ε := le_max_left D ε
            have hε_le_max : ε ≤ max D ε * ‖gradient f (x i)‖ :=
              (hDg i hik.le).trans (mul_le_mul_of_nonneg_right hD_le_max (norm_nonneg _))
            calc ς ≤ 1 := hparam.ς_le_one
              _ = (1 / ε) * ε := by field_simp [hε_pos.ne']
              _ ≤ (1 / ε) * (max D ε * ‖gradient f (x i)‖) :=
                  mul_le_mul_of_nonneg_left hε_le_max (by positivity)
              _ = (max D ε / ε) * ‖gradient f (x i)‖ := by ring
          · calc ‖gradient f (x i)‖ = 1 * ‖gradient f (x i)‖ := (one_mul _).symm
              _ ≤ (max D ε / ε) * ‖gradient f (x i)‖ :=
                  mul_le_mul_of_nonneg_right ((one_le_div hε_pos).mpr hmax_ge_ε) (norm_nonneg _)
        have hkup_pos : 0 < kappaUpgrad p ϑ θ₁ :=
          kappaUpgrad_pos p hparam.ϑ_ge_one hparam.θ₁_ge_one
        have hbound_mul : ‖gradient f (x i + s i)‖ ≤ R * ‖gradient f (x i)‖ := by
          calc ‖gradient f (x i + s i)‖
              ≤ kappaUpgrad p ϑ θ₁ * max ς ‖gradient f (x i)‖ * (σ i * ‖s i‖ ^ p) := by
                linarith [show kappaUpgrad p ϑ θ₁ * max ς ‖gradient f (x i)‖ * σ i * ‖s i‖ ^ p =
                  kappaUpgrad p ϑ θ₁ * max ς ‖gradient f (x i)‖ * (σ i * ‖s i‖ ^ p) by ring]
            _ ≤ kappaUpgrad p ϑ θ₁ * ((max D ε / ε) * ‖gradient f (x i)‖) *
                  muConst p σMin ς M₀ M₁ ^ p :=
                mul_le_mul (mul_le_mul_of_nonneg_left hmax_le hkup_pos.le) hσs_le
                  (by positivity) (by positivity)
            _ = R * ‖gradient f (x i)‖ := by
                dsimp [R, κup]; rw [kappaUp_def]; ring
        exact (div_le_iff₀ hgi_pos).mpr hbound_mul
    · have hrej : ARpLSReject f p ϑ ς κθ θ₁ η₁ (x i) (s i) (σ i) := by
        by_contra hnot
        exact hx (hstep_i.x_succ_eq_add_iff_not_reject.mpr hnot)
      have hup := ((isARpLSStepAt_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hstep_i).2.2
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hrej h] at hup
      have hi_not_S : i ∉ succFinset x s k := fun h ↦ hx ((mem_succFinset x s k i).mp h).2
      have hi_not_G' : i ∉ G' := fun h ↦
        hi_not_S ((mem_succGradDecrFinset f x s k i).mp (Finset.mem_erase.mp h).2).1
      have hi_not_D' : i ∉ D' := fun h ↦
        hi_not_S ((mem_succStepDecrFinset f p ς κθ θ₁ x s σ k i).mp (Finset.mem_erase.mp h).2).1
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi_not_G',
        ite_eq_right_iff.mpr fun h ↦ absurd h hi_not_D', mul_one, hup.1, div_self hgi_pos.ne']
  have hprod_le :
      ∏ i ∈ Finset.range k, ‖gradient f (x (i + 1))‖ / ‖gradient f (x i)‖ ≤
        (1 / 2 : ℝ) ^ G'.card * R ^ D'.card := by
    calc ∏ i ∈ Finset.range k, ‖gradient f (x (i + 1))‖ / ‖gradient f (x i)‖
        ≤ ∏ i ∈ Finset.range k,
            (if i ∈ G' then (1 / 2 : ℝ) else 1) * (if i ∈ D' then R else 1) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hstep_bound
      _ = (∏ i ∈ Finset.range k, if i ∈ G' then (1 / 2 : ℝ) else 1) *
            (∏ i ∈ Finset.range k, if i ∈ D' then R else 1) :=
          Finset.prod_mul_distrib
      _ = (∏ _ ∈ Finset.range k ∩ G', (1 / 2 : ℝ)) * (∏ _ ∈ Finset.range k ∩ D', R) := by
          rw [Finset.prod_ite_mem, Finset.prod_ite_mem]
      _ = (1 / 2 : ℝ) ^ G'.card * R ^ D'.card := by
          rw [Finset.inter_eq_right.mpr hG'_sub, Finset.inter_eq_right.mpr hD'_sub,
            Finset.prod_const, Finset.prod_const]
  have htelescope : ∀ n ≤ k,
      ∏ i ∈ Finset.range n, ‖gradient f (x (i + 1))‖ / ‖gradient f (x i)‖ =
        ‖gradient f (x n)‖ / ‖gradient f (x 0)‖ := by
    intro n hn
    induction n with
    | zero => simp [div_self hg0_pos.ne']
    | succ m ih =>
      have hm_le : m ≤ k := Nat.le_of_succ_le hn
      have hgm_pos : 0 < ‖gradient f (x m)‖ := hg_pos m hm_le
      rw [Finset.prod_range_succ, ih hm_le]
      field_simp [hgm_pos.ne', hg0_pos.ne']
  have hD'_pow : R ^ D'.card ≤ R ^ (succStepDecrFinset f p ς κθ θ₁ x s σ k).card :=
    pow_le_pow_right₀ hR_ge_one Finset.card_erase_le
  have hgk_ge : ε / D ≤ ‖gradient f (x k)‖ :=
    (div_le_iff₀ hD_pos).mpr ((hDg k le_rfl).trans_eq (mul_comm _ _))
  have hchain :
      ε / (D * ‖gradient f (x 0)‖) ≤
        (1 / 2 : ℝ) ^ G'.card * R ^ (succStepDecrFinset f p ς κθ θ₁ x s σ k).card := by
    calc ε / (D * ‖gradient f (x 0)‖)
        = (ε / D) / ‖gradient f (x 0)‖ := (div_div _ _ _).symm
      _ ≤ ‖gradient f (x k)‖ / ‖gradient f (x 0)‖ :=
          div_le_div_of_nonneg_right hgk_ge hg0_pos.le
      _ = ∏ i ∈ Finset.range k, ‖gradient f (x (i + 1))‖ / ‖gradient f (x i)‖ :=
          (htelescope k le_rfl).symm
      _ ≤ (1 / 2 : ℝ) ^ G'.card * R ^ D'.card := hprod_le
      _ ≤ (1 / 2 : ℝ) ^ G'.card * R ^ (succStepDecrFinset f p ς κθ θ₁ x s σ k).card :=
          mul_le_mul_of_nonneg_left hD'_pow (by positivity)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge_one
  have hlog := Real.log_le_log (by positivity) hchain
  rw [Real.log_div hε_pos.ne' (mul_pos hD_pos hg0_pos).ne',
    Real.log_mul hD_pos.ne' hg0_pos.ne',
    Real.log_mul (by positivity) (pow_pos hR_pos _).ne',
    Real.log_pow, Real.log_pow, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at hlog
  have habs_ε : -Real.log ε = |Real.log ε| :=
    (abs_of_nonpos (Real.log_nonpos hε_pos.le hε_le)).symm
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hG'_mul : (G'.card : ℝ) * Real.log 2 ≤
      Real.log R * ((succStepDecrFinset f p ς κθ θ₁ x s σ k).card : ℝ) +
        (|Real.log ε| + Real.log D + Real.log ‖gradient f (x 0)‖) := by
    linarith
  have hG'_div : (G'.card : ℝ) ≤
      Real.log R * ((succStepDecrFinset f p ς κθ θ₁ x s σ k).card : ℝ) / Real.log 2 +
        (|Real.log ε| + Real.log D + Real.log ‖gradient f (x 0)‖) / Real.log 2 := by
    have hd := (div_le_div_iff_of_pos_right hlog2_pos).mpr hG'_mul
    rw [mul_div_cancel_right₀ _ hlog2_pos.ne', add_div] at hd
    exact hd
  have hcard_le : ((succGradDecrFinset f x s k).card : ℝ) ≤ (G'.card : ℝ) + 1 := by
    have hnat : (succGradDecrFinset f x s k).card ≤ G'.card + 1 := by
      have hpred := Finset.pred_card_le_card_erase (s := succGradDecrFinset f x s k) (a := k)
      change (succGradDecrFinset f x s k).card - 1 ≤ G'.card at hpred
      omega
    exact_mod_cast hnat
  dsimp [R, κup] at hG'_div
  linarith

/-- Specialization of `card_succGradDecrFinset_le_convex` under `ε ≤ D`, matching the literal
`Real.log (D * kappaUp ... / ε)` logarithmic factor. -/
theorem card_succGradDecrFinset_le_convex_of_le_D
    {f : E → ℝ} {p : ℕ} {σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε D : ℝ}
    {M₀ M₁ : ℕ → ℝ} {x s : ℕ → E} {σ : ℕ → ℝ} {xStar : E} {k : ℕ}
    (hparam : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε)
    (hf : ContDiff ℝ p f)
    (hconv : ConvexOn ℝ Set.univ f)
    (hlevel : ∀ z : E, f z ≤ f (x 0) → ‖z - xStar‖ ≤ D)
    (htens : HasLowerBoundedDirectionalTensors f p M₀ M₁)
    (hσ0 : σMin ≤ σ 0)
    (hrun : IsARpLSRunUpTo f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ (k + 1))
    (hΔ_ge : ∀ i ≤ k, ε ≤ f (x i) - f xStar)
    (hεD : ε ≤ D) :
    ((succGradDecrFinset f x s k).card : ℝ) ≤
      Real.log (D * kappaUp p σMin ϑ ς θ₁ M₀ M₁ / ε) *
          ((succStepDecrFinset f p ς κθ θ₁ x s σ k).card : ℝ) / Real.log 2 +
        (|Real.log ε| + Real.log D + Real.log ‖gradient f (x 0)‖) / Real.log 2 + 1 := by
  have h := card_succGradDecrFinset_le_convex hparam hf hconv hlevel htens hσ0 hrun hΔ_ge
  rwa [max_eq_left hεD] at h

end GradDecrBoundConvex

section NesterovRecurrence

/-- Single-step Nesterov power-recurrence inequality: if `0 < a`, `0 < b`, `1 ≤ p`, and
`a ^ ((p + 1) / p) ≤ a - b`, then `1 / p ≤ b ^ (-1 / p) - a ^ (-1 / p)`. -/
theorem nesterov_rpow_rec_step {p : ℕ} (hp : 1 ≤ p) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hstep : a ^ (((p : ℝ) + 1) / (p : ℝ)) ≤ a - b) :
    1 / (p : ℝ) ≤ b ^ (-(1 : ℝ) / (p : ℝ)) - a ^ (-(1 : ℝ) / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  let e : ℝ := ((p : ℝ) + 1) / (p : ℝ)
  have he_pos : 0 < e := by dsimp [e]; positivity
  have hae_pos : 0 < a ^ e := Real.rpow_pos_of_pos ha e
  have hba : b < a := by linarith
  let φ : ℝ → ℝ := fun u ↦ u ^ (-(1 : ℝ) / (p : ℝ))
  let φ' : ℝ → ℝ := fun u ↦ (-(1 : ℝ) / (p : ℝ)) * u ^ (-(1 : ℝ) / (p : ℝ) - 1)
  have hderiv_pos : ∀ u : ℝ, 0 < u → HasDerivAt φ (φ' u) u := fun u hu ↦ by
    simpa [φ, φ'] using Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / (p : ℝ)) (Or.inl hu.ne')
  have hcont : ContinuousOn φ (Set.Icc b a) := fun u hu ↦
    (hderiv_pos u (lt_of_lt_of_le hb hu.1)).continuousAt.continuousWithinAt
  have hderiv : ∀ u ∈ Set.Ioo b a, HasDerivAt φ (φ' u) u := fun u hu ↦
    hderiv_pos u (hb.trans hu.1)
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hba hcont hderiv
  have hc_pos : 0 < c := hb.trans hc_mem.1
  have hc_le_a : c ≤ a := hc_mem.2.le
  have hab_pos : 0 < a - b := sub_pos.mpr hba
  have hexp_eq : -(1 : ℝ) / (p : ℝ) - 1 = -e := by
    dsimp [e]
    field_simp [hp_pos.ne']
    ring
  have hdiff_eq : φ b - φ a = (1 / (p : ℝ)) * c ^ (-e) * (a - b) := by
    have hmul := (eq_div_iff hab_pos.ne').mp hc_eq
    dsimp only [φ'] at hmul
    rw [hexp_eq] at hmul
    linarith [show (-(1 : ℝ) / (p : ℝ)) * c ^ (-e) * (a - b) =
      -((1 / (p : ℝ)) * c ^ (-e) * (a - b)) by ring]
  have hce_ge : a ^ (-e) ≤ c ^ (-e) := by
    rw [Real.rpow_neg ha.le, Real.rpow_neg hc_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos e) (Real.rpow_le_rpow hc_pos.le hc_le_a he_pos.le)
  have hprod : 1 ≤ c ^ (-e) * (a - b) := by
    calc (1 : ℝ) = a ^ (-e + e) := by rw [neg_add_cancel, Real.rpow_zero]
      _ = a ^ (-e) * a ^ e := Real.rpow_add ha (-e) e
      _ ≤ c ^ (-e) * (a - b) :=
          mul_le_mul hce_ge hstep hae_pos.le (Real.rpow_nonneg hc_pos.le _)
  calc 1 / (p : ℝ) = (1 / (p : ℝ)) * 1 := (mul_one _).symm
    _ ≤ (1 / (p : ℝ)) * (c ^ (-e) * (a - b)) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = b ^ (-(1 : ℝ) / (p : ℝ)) - a ^ (-(1 : ℝ) / (p : ℝ)) := by
        dsimp [φ] at hdiff_eq
        linarith

/-- Telescoped Nesterov power-recurrence lower bound: if `0 < ν t` for `t ≤ T` and
`(ν t) ^ ((p + 1) / p) ≤ ν t - ν (t + 1)` for `t < T`, then
`(ν 0) ^ (-1 / p) + t / p ≤ (ν t) ^ (-1 / p)` for all `t ≤ T`. -/
theorem nesterov_rpow_rec {p : ℕ} (hp : 1 ≤ p) {ν : ℕ → ℝ} {T : ℕ}
    (hpos : ∀ t ≤ T, 0 < ν t)
    (hrec : ∀ t < T, (ν t) ^ (((p : ℝ) + 1) / (p : ℝ)) ≤ ν t - ν (t + 1)) :
    ∀ t ≤ T, (ν 0) ^ (-(1 : ℝ) / (p : ℝ)) + (t : ℝ) / (p : ℝ) ≤
      (ν t) ^ (-(1 : ℝ) / (p : ℝ)) := by
  intro t ht
  induction t with
  | zero => simp
  | succ m ih =>
    have hmT : m < T := ht
    have hprev := ih hmT.le
    have hstep := nesterov_rpow_rec_step hp (hpos m hmT.le) (hpos (m + 1) ht) (hrec m hmT)
    have hcast : ((m + 1 : ℕ) : ℝ) / (p : ℝ) = (m : ℝ) / (p : ℝ) + 1 / (p : ℝ) := by
      push_cast
      ring
    linarith

/-- Reciprocal lower bound `((ν 0) ^ (-1 / p) + t / p) ^ p ≤ 1 / ν t` deduced from
`nesterov_rpow_rec`. -/
theorem one_div_ge_rpow_of_nesterov_rpow_rec {p : ℕ} (hp : 1 ≤ p) {ν : ℕ → ℝ} {T : ℕ}
    (hpos : ∀ t ≤ T, 0 < ν t)
    (hrec : ∀ t < T, (ν t) ^ (((p : ℝ) + 1) / (p : ℝ)) ≤ ν t - ν (t + 1))
    {t : ℕ} (ht : t ≤ T) :
    ((ν 0) ^ (-(1 : ℝ) / (p : ℝ)) + (t : ℝ) / (p : ℝ)) ^ (p : ℝ) ≤ 1 / ν t := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hbase := nesterov_rpow_rec hp hpos hrec t ht
  have hν0_pos : 0 < ν 0 := hpos 0 (Nat.zero_le T)
  have hνt_pos : 0 < ν t := hpos t ht
  have hlhs_nonneg : 0 ≤ (ν 0) ^ (-(1 : ℝ) / (p : ℝ)) + (t : ℝ) / (p : ℝ) :=
    add_nonneg (Real.rpow_nonneg hν0_pos.le _) (by positivity)
  have hrpow := Real.rpow_le_rpow hlhs_nonneg hbase hp_pos.le
  refine hrpow.trans_eq ?_
  rw [← Real.rpow_mul hνt_pos.le,
    show (-(1 : ℝ) / (p : ℝ)) * (p : ℝ) = -1 by field_simp [hp_pos.ne'],
    Real.rpow_neg_one, one_div]

/-- Explicit polynomial decay upper bound `ν t ≤ (p / t) ^ p` for `1 ≤ t ≤ T` under the Nesterov
power recurrence. -/
theorem nesterov_rpow_rec_upper {p : ℕ} (hp : 1 ≤ p) {ν : ℕ → ℝ} {T : ℕ}
    (hpos : ∀ t ≤ T, 0 < ν t)
    (hrec : ∀ t < T, (ν t) ^ (((p : ℝ) + 1) / (p : ℝ)) ≤ ν t - ν (t + 1))
    {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    ν t ≤ ((p : ℝ) / (t : ℝ)) ^ (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
  have hrec_inv := one_div_ge_rpow_of_nesterov_rpow_rec hp hpos hrec htT
  have hν0_pos : 0 < (ν 0) ^ (-(1 : ℝ) / (p : ℝ)) :=
    Real.rpow_pos_of_pos (hpos 0 (Nat.zero_le T)) _
  have hνt_pos : 0 < ν t := hpos t htT
  have htp_le : ((t : ℝ) / (p : ℝ)) ^ (p : ℝ) ≤ 1 / ν t :=
    (Real.rpow_le_rpow (by positivity) (by linarith) hp_pos.le).trans hrec_inv
  have htp_pos : 0 < ((t : ℝ) / (p : ℝ)) ^ (p : ℝ) :=
    Real.rpow_pos_of_pos (div_pos ht_pos hp_pos) _
  have hinv : ν t ≤ (((t : ℝ) / (p : ℝ)) ^ (p : ℝ))⁻¹ := by
    rw [le_inv_comm₀ hνt_pos htp_pos]
    simpa [one_div] using htp_le
  refine hinv.trans_eq ?_
  rw [← Real.inv_rpow (by positivity), inv_div]

end NesterovRecurrence

section ConvexComplexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Subset of step-decrease successful iterations with gradient norm at least `ς`. -/
noncomputable def largeGradDecrFinset (f : E → ℝ) (p : ℕ) (ς κθ θ₁ : ℝ)
    (x s : ℕ → E) (σ : ℕ → ℝ) (k : ℕ) : Finset ℕ :=
  by classical
     exact (succStepDecrFinset f p ς κθ θ₁ x s σ k).filter (fun i ↦ ς ≤ ‖gradient f (x i)‖)

theorem largeGradDecrFinset_def (f : E → ℝ) (p : ℕ) (ς κθ θ₁ : ℝ)
    (x s : ℕ → E) (σ : ℕ → ℝ) (k : ℕ) :
    largeGradDecrFinset f p ς κθ θ₁ x s σ k =
      by classical
         exact (succStepDecrFinset f p ς κθ θ₁ x s σ k).filter
           (fun i ↦ ς ≤ ‖gradient f (x i)‖) := by
  unfold largeGradDecrFinset; rfl

@[simp, grind =]
theorem mem_largeGradDecrFinset (f : E → ℝ) (p : ℕ) (ς κθ θ₁ : ℝ)
    (x s : ℕ → E) (σ : ℕ → ℝ) (k i : ℕ) :
    i ∈ largeGradDecrFinset f p ς κθ θ₁ x s σ k ↔
      i ∈ succStepDecrFinset f p ς κθ θ₁ x s σ k ∧ ς ≤ ‖gradient f (x i)‖ := by
  classical simp [largeGradDecrFinset_def]

/-- Subset of step-decrease successful iterations with gradient norm strictly below `ς`. -/
noncomputable def smallGradDecrFinset (f : E → ℝ) (p : ℕ) (ς κθ θ₁ : ℝ)
    (x s : ℕ → E) (σ : ℕ → ℝ) (k : ℕ) : Finset ℕ :=
  by classical
     exact (succStepDecrFinset f p ς κθ θ₁ x s σ k).filter (fun i ↦ ‖gradient f (x i)‖ < ς)

theorem smallGradDecrFinset_def (f : E → ℝ) (p : ℕ) (ς κθ θ₁ : ℝ)
    (x s : ℕ → E) (σ : ℕ → ℝ) (k : ℕ) :
    smallGradDecrFinset f p ς κθ θ₁ x s σ k =
      by classical
         exact (succStepDecrFinset f p ς κθ θ₁ x s σ k).filter
           (fun i ↦ ‖gradient f (x i)‖ < ς) := by
  unfold smallGradDecrFinset; rfl

@[simp, grind =]
theorem mem_smallGradDecrFinset (f : E → ℝ) (p : ℕ) (ς κθ θ₁ : ℝ)
    (x s : ℕ → E) (σ : ℕ → ℝ) (k i : ℕ) :
    i ∈ smallGradDecrFinset f p ς κθ θ₁ x s σ k ↔
      i ∈ succStepDecrFinset f p ς κθ θ₁ x s σ k ∧ ‖gradient f (x i)‖ < ς := by
  classical simp [smallGradDecrFinset_def]

/-- Set-difference characterization of `smallGradDecrFinset` as
`succStepDecrFinset \ largeGradDecrFinset`. -/
theorem smallGradDecrFinset_eq_sdiff (f : E → ℝ) (p : ℕ) (ς κθ θ₁ : ℝ)
    (x s : ℕ → E) (σ : ℕ → ℝ) (k : ℕ) :
    smallGradDecrFinset f p ς κθ θ₁ x s σ k =
      succStepDecrFinset f p ς κθ θ₁ x s σ k \ largeGradDecrFinset f p ς κθ θ₁ x s σ k := by
  classical
  ext i
  simp only [mem_smallGradDecrFinset, Finset.mem_sdiff, mem_largeGradDecrFinset, not_and, not_le]
  exact ⟨fun ⟨hi, hlt⟩ ↦ ⟨hi, fun _ ↦ hlt⟩, fun ⟨hi, h⟩ ↦ ⟨hi, h hi⟩⟩

/-- Disjointness of `largeGradDecrFinset` and `smallGradDecrFinset`. -/
theorem disjoint_largeGradDecr_smallGradDecr (f : E → ℝ) (p : ℕ) (ς κθ θ₁ : ℝ)
    (x s : ℕ → E) (σ : ℕ → ℝ) (k : ℕ) :
    Disjoint (largeGradDecrFinset f p ς κθ θ₁ x s σ k)
      (smallGradDecrFinset f p ς κθ θ₁ x s σ k) := by
  rw [Finset.disjoint_left]
  intro i hiL hiS
  simp only [mem_largeGradDecrFinset, mem_smallGradDecrFinset] at hiL hiS
  linarith [hiL.2, hiS.2]

/-- Partition of `succStepDecrFinset` into `largeGradDecrFinset` and `smallGradDecrFinset`. -/
theorem succStepDecrFinset_eq_union_large_small (f : E → ℝ) (p : ℕ) (ς κθ θ₁ : ℝ)
    (x s : ℕ → E) (σ : ℕ → ℝ) (k : ℕ) :
    succStepDecrFinset f p ς κθ θ₁ x s σ k =
      largeGradDecrFinset f p ς κθ θ₁ x s σ k ∪ smallGradDecrFinset f p ς κθ θ₁ x s σ k := by
  classical
  ext i
  simp only [Finset.mem_union, mem_largeGradDecrFinset, mem_smallGradDecrFinset]
  constructor
  · intro hi
    rcases le_or_gt ς ‖gradient f (x i)‖ with hge | hlt
    · exact Or.inl ⟨hi, hge⟩
    · exact Or.inr ⟨hi, hlt⟩
  · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi

/-- Additive cardinality split of `succStepDecrFinset` into large-gradient and small-gradient
subsets. -/
theorem card_succStepDecrFinset_eq_add_large_small (f : E → ℝ) (p : ℕ) (ς κθ θ₁ : ℝ)
    (x s : ℕ → E) (σ : ℕ → ℝ) (k : ℕ) :
    (succStepDecrFinset f p ς κθ θ₁ x s σ k).card =
      (largeGradDecrFinset f p ς κθ θ₁ x s σ k).card +
        (smallGradDecrFinset f p ς κθ θ₁ x s σ k).card := by
  classical
  rw [succStepDecrFinset_eq_union_large_small f p ς κθ θ₁ x s σ k,
    Finset.card_union_of_disjoint (disjoint_largeGradDecr_smallGradDecr f p ς κθ θ₁ x s σ k)]

/-- Cardinality upper bound on `largeGradDecrFinset` obtained by telescoping objective decrease
over iterations where `ς ≤ ‖gradient f (x i)‖`. -/
theorem card_largeGradDecrFinset_le
    {f : E → ℝ} {p : ℕ} {σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε σMaxVal : ℝ}
    {x s : ℕ → E} {σ : ℕ → ℝ} {xStar : E} {k : ℕ}
    (hparam : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε)
    (hmin : IsMinOn f Set.univ xStar)
    (hσMax : ∀ i ≤ k, σ i ≤ σMaxVal)
    (hrun : IsARpLSRunUpTo f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ (k + 1)) :
    ((largeGradDecrFinset f p ς κθ θ₁ x s σ k).card : ℝ) ≤
      ((p + 1).factorial : ℝ) * (f (x 0) - f xStar) *
        (2 * kappaSup p κθ θ₁) ^ (((p : ℝ) + 1) / (p : ℝ)) *
        σMaxVal ^ ((1 : ℝ) / (p : ℝ)) / (η₁ * ς) := by
  have hσ0_pos : 0 < σ 0 := hrun.sigma_pos hparam 0 (Nat.zero_le _)
  have hσMax_pos : 0 < σMaxVal := lt_of_lt_of_le hσ0_pos (hσMax 0 (Nat.zero_le k))
  have hks : 0 < kappaSup p κθ θ₁ := kappaSup_pos p hparam.κθ_ge_one hparam.θ₁_ge_one
  have hς_pos : 0 < ς := hparam.ς_pos
  have hη₁_pos : 0 < η₁ := hparam.η₁_pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hparam.p_ge_one
  let e : ℝ := ((p : ℝ) + 1) / (p : ℝ)
  let c : ℝ := η₁ * ς /
    (((p + 1).factorial : ℝ) * (2 * kappaSup p κθ θ₁) ^ e * σMaxVal ^ ((1 : ℝ) / (p : ℝ)))
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hterm : ∀ i ∈ largeGradDecrFinset f p ς κθ θ₁ x s σ k,
      c ≤ f (x i) - f (x (i + 1)) := by
    intro i hi
    rcases (mem_largeGradDecrFinset f p ς κθ θ₁ x s σ k i).mp hi with ⟨hi_decr, hς_le⟩
    have hi_le : i ≤ k :=
      ((mem_succFinset x s k i).mp
        ((mem_succStepDecrFinset f p ς κθ θ₁ x s σ k i).mp hi_decr).1).1
    have hmin_eq : min (1 / 2 : ℝ) (‖gradient f (x i)‖ / (2 * ς)) = 1 / 2 := by
      refine min_eq_left ?_
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have hσi_pos : 0 < σ i := hrun.sigma_pos hparam i (Nat.le_succ_of_le hi_le)
    have hσ_rpow : (σ i) ^ ((1 : ℝ) / (p : ℝ)) ≤ σMaxVal ^ ((1 : ℝ) / (p : ℝ)) :=
      Real.rpow_le_rpow hσi_pos.le (hσMax i hi_le) (by positivity)
    have h2k : (2 * kappaSup p κθ θ₁) ^ e = (2 : ℝ) ^ e * (kappaSup p κθ θ₁) ^ e :=
      Real.mul_rpow (by norm_num) hks.le
    have hhalf_rpow : (1 / 2 : ℝ) ^ e = 1 / (2 : ℝ) ^ e := by
      rw [Real.div_rpow zero_le_one (by norm_num), Real.one_rpow]
    have hc_le_sub :
        c ≤ η₁ * ς * (min (1 / 2) (‖gradient f (x i)‖ / (2 * ς))) ^ e /
          (((p + 1).factorial : ℝ) * (σ i) ^ ((1 : ℝ) / (p : ℝ)) *
            (kappaSup p κθ θ₁) ^ e) := by
      rw [hmin_eq, hhalf_rpow]
      have hleft :
          c = η₁ * ς * (1 / (2 : ℝ) ^ e) /
            (((p + 1).factorial : ℝ) * σMaxVal ^ ((1 : ℝ) / (p : ℝ)) *
              (kappaSup p κθ θ₁) ^ e) := by
        dsimp [c]
        rw [h2k]
        ring
      rw [hleft]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
    exact hc_le_sub.trans (sub_add_ge_of_mem_succStepDecrFinset hparam hrun hi_decr)
  have hsub_range : largeGradDecrFinset f p ς κθ θ₁ x s σ k ⊆ Finset.range (k + 1) := by
    intro i hi
    have hi_decr := ((mem_largeGradDecrFinset f p ς κθ θ₁ x s σ k i).mp hi).1
    have hi_le :=
      ((mem_succFinset x s k i).mp
        ((mem_succStepDecrFinset f p ς κθ θ₁ x s σ k i).mp hi_decr).1).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hi_le)
  have hnonneg_range : ∀ i ∈ Finset.range (k + 1), 0 ≤ f (x i) - f (x (i + 1)) := by
    intro i hi
    have hik : i < k + 1 := Finset.mem_range.mp hi
    have hstep := ((isARpLSRunUpTo_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hrun).2 i hik
    have hσi := hrun.sigma_pos hparam i hik.le
    exact sub_nonneg.mpr (f_succ_le_of_isARpLSStepAt hparam hσi hstep)
  have hf_min : f xStar ≤ f (x (k + 1)) := isMinOn_iff.mp hmin (x (k + 1)) (Set.mem_univ _)
  have hsum_le :
      ((largeGradDecrFinset f p ς κθ θ₁ x s σ k).card : ℝ) * c ≤ f (x 0) - f xStar := by
    calc ((largeGradDecrFinset f p ς κθ θ₁ x s σ k).card : ℝ) * c
        = ∑ _ ∈ largeGradDecrFinset f p ς κθ θ₁ x s σ k, c := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ largeGradDecrFinset f p ς κθ θ₁ x s σ k, (f (x i) - f (x (i + 1))) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ i ∈ Finset.range (k + 1), (f (x i) - f (x (i + 1))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_range fun i hi _ ↦ hnonneg_range i hi
      _ = f (x 0) - f (x (k + 1)) := Finset.sum_range_sub' (fun i ↦ f (x i)) (k + 1)
      _ ≤ f (x 0) - f xStar := sub_le_sub_left hf_min (f (x 0))
  refine ((le_div_iff₀ hc_pos).mpr hsum_le).trans_eq ?_
  dsimp [c, e]
  have hfac_ne : (((p + 1).factorial : ℝ)) ≠ 0 := by positivity
  have h2k_ne : ((2 * kappaSup p κθ θ₁) ^ (((p : ℝ) + 1) / (p : ℝ))) ≠ 0 := by positivity
  have hσM_ne : (σMaxVal ^ ((1 : ℝ) / (p : ℝ))) ≠ 0 := by positivity
  field_simp [hη₁_pos.ne', hς_pos.ne', hfac_ne, h2k_ne, hσM_ne]

/-- Cardinality upper bound on `smallGradDecrFinset` obtained by applying Nesterov's power
recurrence to the ordered suboptimality sequence on iterations where `‖gradient f (x i)‖ < ς`. -/
theorem card_smallGradDecrFinset_le
    {f : E → ℝ} {p : ℕ} {σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε D σMaxVal : ℝ}
    {x s : ℕ → E} {σ : ℕ → ℝ} {xStar : E} {k : ℕ}
    (hparam : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε)
    (hf : ContDiff ℝ p f)
    (hconv : ConvexOn ℝ Set.univ f)
    (hlevel : ∀ z : E, f z ≤ f (x 0) → ‖z - xStar‖ ≤ D)
    (hσMax : ∀ i ≤ k, σ i ≤ σMaxVal)
    (hrun : IsARpLSRunUpTo f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ (k + 1))
    (hΔ_ge : ∀ i ≤ k, ε ≤ f (x i) - f xStar) :
    ((smallGradDecrFinset f p ς κθ θ₁ x s σ k).card : ℝ) ≤
      (p : ℝ) * ((p + 1).factorial : ℝ) *
        (2 * D * kappaSup p κθ θ₁) ^ (((p : ℝ) + 1) / (p : ℝ)) *
        (ς * σMaxVal) ^ ((1 : ℝ) / (p : ℝ)) / η₁ * ε ^ (-(1 : ℝ) / (p : ℝ)) + 1 := by
  have hp : 1 ≤ p := hparam.p_ge_one
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hε_pos : 0 < ε := hparam.ε_pos
  have hς_pos : 0 < ς := hparam.ς_pos
  have hη₁_pos : 0 < η₁ := hparam.η₁_pos
  have hks : 0 < kappaSup p κθ θ₁ := kappaSup_pos p hparam.κθ_ge_one hparam.θ₁_ge_one
  have hσ0_pos : 0 < σ 0 := hrun.sigma_pos hparam 0 (Nat.zero_le _)
  have hσMax_pos : 0 < σMaxVal := lt_of_lt_of_le hσ0_pos (hσMax 0 (Nat.zero_le k))
  have hDg0 : ε ≤ D * ‖gradient f (x 0)‖ :=
    (hΔ_ge 0 (Nat.zero_le k)).trans
      (sub_le_mul_norm_gradient_of_isARpLSRunUpTo hparam hf hconv hlevel hrun (Nat.zero_le _))
  have hD_pos : 0 < D := (pos_of_eps_le_mul_norm hε_pos (norm_nonneg _) hDg0).1
  let e : ℝ := ((p : ℝ) + 1) / (p : ℝ)
  let den : ℝ :=
    ((p + 1).factorial : ℝ) * (2 * D * kappaSup p κθ θ₁) ^ e *
      (ς * σMaxVal) ^ ((1 : ℝ) / (p : ℝ))
  have hden_pos : 0 < den := by dsimp [den, e]; positivity
  let κC : ℝ := η₁ / den
  have hκC_pos : 0 < κC := div_pos hη₁_pos hden_pos
  let S_small : Finset ℕ := smallGradDecrFinset f p ς κθ θ₁ x s σ k
  let m : ℕ := S_small.card
  have hgoal_eq :
      (p : ℝ) * ((p + 1).factorial : ℝ) * (2 * D * kappaSup p κθ θ₁) ^ e *
          (ς * σMaxVal) ^ ((1 : ℝ) / (p : ℝ)) / η₁ = (p : ℝ) / κC := by
    dsimp [κC, den]
    field_simp [hη₁_pos.ne', hden_pos.ne']
  change (m : ℝ) ≤ _
  rw [hgoal_eq]
  rcases le_or_gt m 1 with hm1 | hm2
  · have hm_cast : (m : ℝ) ≤ 1 := by exact_mod_cast hm1
    have hnonneg : 0 ≤ ((p : ℝ) / κC) * ε ^ (-(1 : ℝ) / (p : ℝ)) :=
      mul_nonneg (div_nonneg hp_pos.le hκC_pos.le) (Real.rpow_nonneg hε_pos.le _)
    linarith
  · have hm_ge2 : 2 ≤ m := hm2
    let jEmb : Fin m ↪o ℕ := S_small.orderEmbOfFin rfl
    let jNat : ℕ → ℕ := fun t ↦ jEmb ⟨min t (m - 1), by omega⟩
    have hj_eq : ∀ t (htm : t < m), jNat t = jEmb ⟨t, htm⟩ := by
      intro t htm
      dsimp only [jNat]
      congr 1
      ext
      exact min_eq_left (by omega)
    have hj_mem : ∀ t ≤ m - 1, jNat t ∈ S_small := by
      intro t ht
      exact Finset.orderEmbOfFin_mem S_small rfl ⟨min t (m - 1), by omega⟩
    let α : ℕ → ℝ := fun t ↦ f (x (jNat t)) - f xStar
    let ν : ℕ → ℝ := fun t ↦ κC ^ (p : ℝ) * α t
    have hj_le_k : ∀ t ≤ m - 1, jNat t ≤ k := by
      intro t ht
      have hmem := hj_mem t ht
      have hdecr := ((mem_smallGradDecrFinset f p ς κθ θ₁ x s σ k (jNat t)).mp hmem).1
      exact ((mem_succFinset x s k (jNat t)).mp
        ((mem_succStepDecrFinset f p ς κθ θ₁ x s σ k (jNat t)).mp hdecr).1).1
    have hα_ge_ε : ∀ t ≤ m - 1, ε ≤ α t := fun t ht ↦ hΔ_ge (jNat t) (hj_le_k t ht)
    have hν_pos : ∀ t ≤ m - 1, 0 < ν t := fun t ht ↦
      mul_pos (Real.rpow_pos_of_pos hκC_pos _) (lt_of_lt_of_le hε_pos (hα_ge_ε t ht))
    have hν_rec : ∀ t < m - 1, (ν t) ^ e ≤ ν t - ν (t + 1) := by
      intro t ht
      have htm : t < m := by omega
      have ht1m : t + 1 < m := by omega
      have hlt_j : jNat t < jNat (t + 1) := by
        rw [hj_eq t htm, hj_eq (t + 1) ht1m]
        exact jEmb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self t))
      have hj_step : jNat t + 1 ≤ jNat (t + 1) := hlt_j
      have hj1_le_k : jNat (t + 1) ≤ k := hj_le_k (t + 1) (by omega)
      have hf_mono : f (x (jNat (t + 1))) ≤ f (x (jNat t + 1)) :=
        f_antitone_of_isARpLSRunUpTo hparam hrun (jNat t + 1) (jNat (t + 1)) hj_step
          (Nat.le_succ_of_le hj1_le_k)
      have hmem := hj_mem t ht.le
      rcases (mem_smallGradDecrFinset f p ς κθ θ₁ x s σ k (jNat t)).mp hmem with
        ⟨hdecr, hg_lt_ς⟩
      have hi_le : jNat t ≤ k := hj_le_k t ht.le
      have hmin_eq :
          min (1 / 2 : ℝ) (‖gradient f (x (jNat t))‖ / (2 * ς)) =
            ‖gradient f (x (jNat t))‖ / (2 * ς) := by
        refine min_eq_right ?_
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hdecr_step := sub_add_ge_of_mem_succStepDecrFinset hparam hrun hdecr
      rw [hmin_eq] at hdecr_step
      have hα_pos : 0 < α t := lt_of_lt_of_le hε_pos (hα_ge_ε t ht.le)
      have hsub_grad : α t ≤ D * ‖gradient f (x (jNat t))‖ :=
        sub_le_mul_norm_gradient_of_isARpLSRunUpTo hparam hf hconv hlevel hrun
          (Nat.le_succ_of_le hi_le)
      have hquot_le : α t / (2 * D * ς) ≤ ‖gradient f (x (jNat t))‖ / (2 * ς) := by
        have h1 : α t / D ≤ ‖gradient f (x (jNat t))‖ :=
          (div_le_iff₀ hD_pos).mpr (hsub_grad.trans_eq (mul_comm _ _))
        calc α t / (2 * D * ς) = (α t / D) / (2 * ς) := by ring
          _ ≤ ‖gradient f (x (jNat t))‖ / (2 * ς) :=
              div_le_div_of_nonneg_right h1 (by positivity)
      have he_nonneg : 0 ≤ e := by dsimp [e]; positivity
      have hrpow_quot :
          (α t / (2 * D * ς)) ^ e ≤ (‖gradient f (x (jNat t))‖ / (2 * ς)) ^ e :=
        Real.rpow_le_rpow (by positivity) hquot_le he_nonneg
      have hσi_pos : 0 < σ (jNat t) := hrun.sigma_pos hparam (jNat t) (Nat.le_succ_of_le hi_le)
      have hσ_rpow : (σ (jNat t)) ^ ((1 : ℝ) / (p : ℝ)) ≤ σMaxVal ^ ((1 : ℝ) / (p : ℝ)) :=
        Real.rpow_le_rpow hσi_pos.le (hσMax (jNat t) hi_le) (by positivity)
      have hς_e : ς ^ e = ς * ς ^ ((1 : ℝ) / (p : ℝ)) := by
        dsimp [e]
        rw [show ((p : ℝ) + 1) / (p : ℝ) = 1 + (1 : ℝ) / (p : ℝ) by field_simp [hp_pos.ne'],
          Real.rpow_add hς_pos, Real.rpow_one]
      have hκC_step : κC * (α t) ^ e ≤ α t - α (t + 1) := by
        have h1 : κC * (α t) ^ e =
            η₁ * ς * (α t / (2 * D * ς)) ^ e /
              (((p + 1).factorial : ℝ) * σMaxVal ^ ((1 : ℝ) / (p : ℝ)) *
                (kappaSup p κθ θ₁) ^ e) := by
          dsimp [κC, den]
          rw [Real.div_rpow hα_pos.le (by positivity),
            Real.mul_rpow (by positivity : 0 ≤ 2 * D) hς_pos.le,
            Real.mul_rpow (by positivity : 0 ≤ 2 * D) hks.le,
            Real.mul_rpow hς_pos.le hσMax_pos.le, hς_e]
          have hfac_ne : (((p + 1).factorial : ℝ)) ≠ 0 := by positivity
          have h2D_ne : ((2 * D) ^ e) ≠ 0 := by positivity
          have hks_ne : ((kappaSup p κθ θ₁) ^ e) ≠ 0 := by positivity
          have hςp_ne : (ς ^ ((1 : ℝ) / (p : ℝ))) ≠ 0 := by positivity
          have hσp_ne : (σMaxVal ^ ((1 : ℝ) / (p : ℝ))) ≠ 0 := by positivity
          field_simp [hς_pos.ne', hfac_ne, h2D_ne, hks_ne, hςp_ne, hσp_ne]
        have h2 :
            η₁ * ς * (α t / (2 * D * ς)) ^ e /
                (((p + 1).factorial : ℝ) * σMaxVal ^ ((1 : ℝ) / (p : ℝ)) *
                  (kappaSup p κθ θ₁) ^ e) ≤
              η₁ * ς * (‖gradient f (x (jNat t))‖ / (2 * ς)) ^ e /
                (((p + 1).factorial : ℝ) * (σ (jNat t)) ^ ((1 : ℝ) / (p : ℝ)) *
                  (kappaSup p κθ θ₁) ^ e) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hrpow_quot (by positivity))
            (by positivity) (by gcongr)
        have h3 : f (x (jNat t)) - f (x (jNat t + 1)) ≤ α t - α (t + 1) := by
          dsimp [α]; linarith
        exact (h1.trans_le h2).trans (hdecr_step.trans h3)
      have hν_lhs : (ν t) ^ e = κC ^ (p : ℝ) * (κC * (α t) ^ e) := by
        dsimp [ν]
        rw [Real.mul_rpow (Real.rpow_nonneg hκC_pos.le _) hα_pos.le,
          ← Real.rpow_mul hκC_pos.le]
        dsimp [e]
        rw [mul_div_cancel₀ _ hp_pos.ne', Real.rpow_add hκC_pos, Real.rpow_one]
        ring
      calc (ν t) ^ e = κC ^ (p : ℝ) * (κC * (α t) ^ e) := hν_lhs
        _ ≤ κC ^ (p : ℝ) * (α t - α (t + 1)) :=
            mul_le_mul_of_nonneg_left hκC_step (Real.rpow_nonneg hκC_pos.le _)
        _ = ν t - ν (t + 1) := by dsimp [ν]; ring
    have hrec_T := nesterov_rpow_rec hp hν_pos hν_rec (m - 1) le_rfl
    have hν0_rpow_pos : 0 < (ν 0) ^ (-(1 : ℝ) / (p : ℝ)) :=
      Real.rpow_pos_of_pos (hν_pos 0 (Nat.zero_le _)) _
    have hT_le : ((m - 1 : ℕ) : ℝ) / (p : ℝ) ≤ (ν (m - 1)) ^ (-(1 : ℝ) / (p : ℝ)) := by
      linarith
    have hαT_pos : 0 < α (m - 1) := lt_of_lt_of_le hε_pos (hα_ge_ε (m - 1) le_rfl)
    have hνT_eq :
        (ν (m - 1)) ^ (-(1 : ℝ) / (p : ℝ)) = κC⁻¹ * (α (m - 1)) ^ (-(1 : ℝ) / (p : ℝ)) := by
      dsimp [ν]
      rw [Real.mul_rpow (Real.rpow_nonneg hκC_pos.le _) hαT_pos.le,
        ← Real.rpow_mul hκC_pos.le,
        show (p : ℝ) * (-(1 : ℝ) / (p : ℝ)) = -1 by field_simp [hp_pos.ne'],
        Real.rpow_neg_one]
    have hαT_rpow_le : (α (m - 1)) ^ (-(1 : ℝ) / (p : ℝ)) ≤ ε ^ (-(1 : ℝ) / (p : ℝ)) := by
      rw [show -(1 : ℝ) / (p : ℝ) = -((1 : ℝ) / (p : ℝ)) by ring,
        Real.rpow_neg hαT_pos.le, Real.rpow_neg hε_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hε_pos _)
        (Real.rpow_le_rpow hε_pos.le (hα_ge_ε (m - 1) le_rfl) (by positivity))
    have hdiv_le : ((m - 1 : ℕ) : ℝ) / (p : ℝ) ≤ κC⁻¹ * ε ^ (-(1 : ℝ) / (p : ℝ)) :=
      hT_le.trans (hνT_eq.trans_le (mul_le_mul_of_nonneg_left hαT_rpow_le (by positivity)))
    have hm_sub : (m : ℝ) - 1 ≤ ((p : ℝ) / κC) * ε ^ (-(1 : ℝ) / (p : ℝ)) := by
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      have hmul := (div_le_iff₀ hp_pos).mp hdiv_le
      rw [hcast] at hmul
      refine hmul.trans_eq ?_
      ring
    linarith

/-- Total step-decrease cardinality bound in the convex regime:
`|S_k^{decr}| ≤ kappaStarConvex ... * ε ^ (-1 / p)`. -/
theorem card_succStepDecrFinset_le_convex
    {f : E → ℝ} {p : ℕ} {σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε D σMaxVal : ℝ}
    {x s : ℕ → E} {σ : ℕ → ℝ} {xStar : E} {k : ℕ}
    (hparam : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε)
    (hf : ContDiff ℝ p f)
    (hconv : ConvexOn ℝ Set.univ f)
    (hmin : IsMinOn f Set.univ xStar)
    (hlevel : ∀ z : E, f z ≤ f (x 0) → ‖z - xStar‖ ≤ D)
    (hσMax : ∀ i ≤ k, σ i ≤ σMaxVal)
    (hrun : IsARpLSRunUpTo f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ (k + 1))
    (hΔ_ge : ∀ i ≤ k, ε ≤ f (x i) - f xStar) :
    ((succStepDecrFinset f p ς κθ θ₁ x s σ k).card : ℝ) ≤
      kappaStarConvex p κθ θ₁ η₁ ς σMaxVal (f (x 0)) (f xStar) D *
        ε ^ (-(1 : ℝ) / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hparam.p_ge_one
  have hε_pos : 0 < ε := hparam.ε_pos
  have hε_le : ε ≤ 1 := hparam.ε_le_one
  have hς_pos : 0 < ς := hparam.ς_pos
  have hς_le : ς ≤ 1 := hparam.ς_le_one
  have hη₁_pos : 0 < η₁ := hparam.η₁_pos
  have hks : 0 < kappaSup p κθ θ₁ := kappaSup_pos p hparam.κθ_ge_one hparam.θ₁_ge_one
  have hσ0_pos : 0 < σ 0 := hrun.sigma_pos hparam 0 (Nat.zero_le _)
  have hσMax_pos : 0 < σMaxVal := lt_of_lt_of_le hσ0_pos (hσMax 0 (Nat.zero_le k))
  have hDg0 : ε ≤ D * ‖gradient f (x 0)‖ :=
    (hΔ_ge 0 (Nat.zero_le k)).trans
      (sub_le_mul_norm_gradient_of_isARpLSRunUpTo hparam hf hconv hlevel hrun (Nat.zero_le _))
  have hD_pos : 0 < D := (pos_of_eps_le_mul_norm hε_pos (norm_nonneg _) hDg0).1
  have hf_sub_nonneg : 0 ≤ f (x 0) - f xStar :=
    sub_nonneg.mpr (isMinOn_iff.mp hmin (x 0) (Set.mem_univ _))
  have h1_le_ε_rpow : 1 ≤ ε ^ (-(1 : ℝ) / (p : ℝ)) := by
    rw [show -(1 : ℝ) / (p : ℝ) = -((1 : ℝ) / (p : ℝ)) by ring, Real.rpow_neg hε_pos.le,
      one_le_inv₀ (Real.rpow_pos_of_pos hε_pos _)]
    exact Real.rpow_le_one hε_pos.le hε_le (by positivity)
  have hsplit : ((succStepDecrFinset f p ς κθ θ₁ x s σ k).card : ℝ) =
      ((largeGradDecrFinset f p ς κθ θ₁ x s σ k).card : ℝ) +
        ((smallGradDecrFinset f p ς κθ θ₁ x s σ k).card : ℝ) := by
    exact_mod_cast card_succStepDecrFinset_eq_add_large_small f p ς κθ θ₁ x s σ k
  have hL := card_largeGradDecrFinset_le hparam hmin hσMax hrun
  have hS := card_smallGradDecrFinset_le hparam hf hconv hlevel hσMax hrun hΔ_ge
  let N₁ : ℝ :=
    ((p + 1).factorial : ℝ) * (f (x 0) - f xStar) *
      (2 * kappaSup p κθ θ₁) ^ (((p : ℝ) + 1) / (p : ℝ)) * σMaxVal ^ ((1 : ℝ) / (p : ℝ))
  let N₂ : ℝ :=
    (p : ℝ) * ((p + 1).factorial : ℝ) *
      (2 * D * kappaSup p κθ θ₁) ^ (((p : ℝ) + 1) / (p : ℝ)) *
      (ς * σMaxVal) ^ ((1 : ℝ) / (p : ℝ))
  have hN₁_nonneg : 0 ≤ N₁ := by dsimp [N₁]; positivity
  have hN₂_nonneg : 0 ≤ N₂ := by dsimp [N₂]; positivity
  have hL' : ((largeGradDecrFinset f p ς κθ θ₁ x s σ k).card : ℝ) ≤
      (N₁ / (η₁ * ς)) * ε ^ (-(1 : ℝ) / (p : ℝ)) :=
    hL.trans (le_mul_of_one_le_right (by positivity) h1_le_ε_rpow)
  have hN₂_div : N₂ / η₁ ≤ N₂ / (η₁ * ς) := by
    refine div_le_div_of_nonneg_left hN₂_nonneg (mul_pos hη₁_pos hς_pos) ?_
    nlinarith
  have hS' : ((smallGradDecrFinset f p ς κθ θ₁ x s σ k).card : ℝ) ≤
      (N₂ / (η₁ * ς)) * ε ^ (-(1 : ℝ) / (p : ℝ)) +
        ((η₁ * ς) / (η₁ * ς)) * ε ^ (-(1 : ℝ) / (p : ℝ)) := by
    have h1 : N₂ / η₁ * ε ^ (-(1 : ℝ) / (p : ℝ)) ≤
        N₂ / (η₁ * ς) * ε ^ (-(1 : ℝ) / (p : ℝ)) :=
      mul_le_mul_of_nonneg_right hN₂_div (Real.rpow_nonneg hε_pos.le _)
    have h2 : (1 : ℝ) ≤ ((η₁ * ς) / (η₁ * ς)) * ε ^ (-(1 : ℝ) / (p : ℝ)) := by
      rw [div_self (mul_ne_zero hη₁_pos.ne' hς_pos.ne'), one_mul]
      exact h1_le_ε_rpow
    exact hS.trans (add_le_add h1 h2)
  rw [hsplit, kappaStarConvex_def]
  calc ((largeGradDecrFinset f p ς κθ θ₁ x s σ k).card : ℝ) +
          ((smallGradDecrFinset f p ς κθ θ₁ x s σ k).card : ℝ)
      ≤ (N₁ / (η₁ * ς)) * ε ^ (-(1 : ℝ) / (p : ℝ)) +
          ((N₂ / (η₁ * ς)) * ε ^ (-(1 : ℝ) / (p : ℝ)) +
            ((η₁ * ς) / (η₁ * ς)) * ε ^ (-(1 : ℝ) / (p : ℝ))) := add_le_add hL' hS'
    _ = ((N₁ + N₂ + η₁ * ς) / (η₁ * ς)) * ε ^ (-(1 : ℝ) / (p : ℝ)) := by ring

/-- Unconditional convex successful-iteration complexity bound using `kappaStarConvex` and
`Real.log (max D ε * kappaUp ... / ε) / Real.log 2` for all `ε ∈ (0, 1]`. -/
theorem card_succFinset_le_convex
    {f : E → ℝ} {p : ℕ} {L₀ L₁ δ σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε D : ℝ}
    {M₀ M₁ : ℕ → ℝ} {x s : ℕ → E} {σ : ℕ → ℝ} {xStar : E} {k : ℕ}
    (hparam : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε)
    (hf : ContDiff ℝ p f) (hsmooth : HasLocalSmoothIteratedFDeriv f p L₀ L₁ δ)
    (hconv : ConvexOn ℝ Set.univ f)
    (hmin : IsMinOn f Set.univ xStar)
    (hlevel : ∀ z : E, f z ≤ f (x 0) → ‖z - xStar‖ ≤ D)
    (htens : HasLowerBoundedDirectionalTensors f p M₀ M₁)
    (hσ0 : σMin ≤ σ 0)
    (hrun : IsARpLSRunUpTo f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ (k + 1))
    (hΔ_ge : ∀ i ≤ k, ε ≤ f (x i) - f xStar) :
    ((succFinset x s k).card : ℝ) ≤
      (1 + Real.log (max D ε * kappaUp p σMin ϑ ς θ₁ M₀ M₁ / ε) / Real.log 2) *
          kappaStarConvex p κθ θ₁ η₁ ς
            (sigmaMax p (σ 0) σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ M₀ M₁) (f (x 0)) (f xStar) D *
          ε ^ (-(1 : ℝ) / (p : ℝ)) +
        (|Real.log ε| + Real.log D + Real.log ‖gradient f (x 0)‖) / Real.log 2 + 1 := by
  have hcard_eq : ((succFinset x s k).card : ℝ) =
      ((succGradDecrFinset f x s k).card : ℝ) +
        ((succStepDecrFinset f p ς κθ θ₁ x s σ k).card : ℝ) := by
    exact_mod_cast card_succFinset_eq_add hrun
  have hgrad := card_succGradDecrFinset_le_convex hparam hf hconv hlevel htens hσ0 hrun hΔ_ge
  have hσ_le : ∀ i ≤ k, σ i ≤ sigmaMax p (σ 0) σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ M₀ M₁ :=
    fun i hi ↦ sigma_le_sigmaMax hparam hf hsmooth htens hσ0 hrun i (Nat.le_succ_of_le hi)
  have hstep := card_succStepDecrFinset_le_convex hparam hf hconv hmin hlevel hσ_le hrun hΔ_ge
  have hκup_ge : 8 ≤ kappaUp p σMin ϑ ς θ₁ M₀ M₁ :=
    eight_le_kappaUp hparam.p_ge_one σMin ς hparam.ϑ_ge_one hparam.θ₁_ge_one M₀ M₁
  have hε_pos : 0 < ε := hparam.ε_pos
  have hmax_ge_ε : ε ≤ max D ε := le_max_right D ε
  have hlog_ge : 1 ≤ max D ε * kappaUp p σMin ϑ ς θ₁ M₀ M₁ / ε := by
    rw [one_le_div hε_pos]
    calc ε = ε * 1 := (mul_one ε).symm
      _ ≤ max D ε * kappaUp p σMin ϑ ς θ₁ M₀ M₁ :=
          mul_le_mul hmax_ge_ε (by linarith) zero_le_one (le_trans hε_pos.le hmax_ge_ε)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcoeff : 0 ≤ 1 + Real.log (max D ε * kappaUp p σMin ϑ ς θ₁ M₀ M₁ / ε) / Real.log 2 :=
    add_nonneg zero_le_one (div_nonneg (Real.log_nonneg hlog_ge) hlog2_pos.le)
  have hmul := mul_le_mul_of_nonneg_left hstep hcoeff
  calc ((succFinset x s k).card : ℝ)
      = ((succGradDecrFinset f x s k).card : ℝ) +
          ((succStepDecrFinset f p ς κθ θ₁ x s σ k).card : ℝ) := hcard_eq
    _ ≤ (Real.log (max D ε * kappaUp p σMin ϑ ς θ₁ M₀ M₁ / ε) *
            ((succStepDecrFinset f p ς κθ θ₁ x s σ k).card : ℝ) / Real.log 2 +
          (|Real.log ε| + Real.log D + Real.log ‖gradient f (x 0)‖) / Real.log 2 + 1) +
          ((succStepDecrFinset f p ς κθ θ₁ x s σ k).card : ℝ) := by linarith [hgrad]
    _ = (1 + Real.log (max D ε * kappaUp p σMin ϑ ς θ₁ M₀ M₁ / ε) / Real.log 2) *
          ((succStepDecrFinset f p ς κθ θ₁ x s σ k).card : ℝ) +
          (|Real.log ε| + Real.log D + Real.log ‖gradient f (x 0)‖) / Real.log 2 + 1 := by ring
    _ ≤ (1 + Real.log (max D ε * kappaUp p σMin ϑ ς θ₁ M₀ M₁ / ε) / Real.log 2) *
          (kappaStarConvex p κθ θ₁ η₁ ς
            (sigmaMax p (σ 0) σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ M₀ M₁) (f (x 0)) (f xStar) D *
            ε ^ (-(1 : ℝ) / (p : ℝ))) +
          (|Real.log ε| + Real.log D + Real.log ‖gradient f (x 0)‖) / Real.log 2 + 1 := by
          linarith
    _ = _ := by ring

/-- Unconditional convex total-iteration complexity bound prior to reaching `ε`-suboptimality,
valid for all `ε ∈ (0, 1]`. -/
theorem iter_le_convex_of_isARpLSRunUpTo
    {f : E → ℝ} {p : ℕ} {L₀ L₁ δ σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε D : ℝ}
    {M₀ M₁ : ℕ → ℝ} {x s : ℕ → E} {σ : ℕ → ℝ} {xStar : E} {k : ℕ}
    (hparam : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε)
    (hf : ContDiff ℝ p f) (hsmooth : HasLocalSmoothIteratedFDeriv f p L₀ L₁ δ)
    (hconv : ConvexOn ℝ Set.univ f)
    (hmin : IsMinOn f Set.univ xStar)
    (hlevel : ∀ z : E, f z ≤ f (x 0) → ‖z - xStar‖ ≤ D)
    (htens : HasLowerBoundedDirectionalTensors f p M₀ M₁)
    (hσ0 : σMin ≤ σ 0)
    (hrun : IsARpLSRunUpTo f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ (k + 1))
    (hΔ_ge : ∀ i ≤ k, ε ≤ f (x i) - f xStar) :
    (k : ℝ) ≤
      (1 + |Real.log γ₁| / Real.log γ₂) *
          ((1 + Real.log (max D ε * kappaUp p σMin ϑ ς θ₁ M₀ M₁ / ε) / Real.log 2) *
              kappaStarConvex p κθ θ₁ η₁ ς
                (sigmaMax p (σ 0) σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ M₀ M₁) (f (x 0)) (f xStar) D *
              ε ^ (-(1 : ℝ) / (p : ℝ)) +
            (|Real.log ε| + Real.log D + Real.log ‖gradient f (x 0)‖) / Real.log 2 + 1) +
        (1 / Real.log γ₂) *
          Real.log (sigmaMax p (σ 0) σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ M₀ M₁ / σ 0) := by
  have hσMax_pos : 0 < sigmaMax p (σ 0) σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ M₀ M₁ :=
    sigmaMax_pos p (hrun.sigma_pos hparam 0 (Nat.zero_le _))
      (lt_of_lt_of_le hparam.γ₂_gt_one hparam.γ₂_le_γ₃) M₀ M₁
  have hσk := sigma_le_sigmaMax hparam hf hsmooth htens hσ0 hrun k (Nat.le_succ k)
  have hiter := le_card_succFinset_mul_add_log hparam (hrun.mono (Nat.le_succ k)) hσMax_pos hσk
  have hsucc := card_succFinset_le_convex hparam hf hsmooth hconv hmin hlevel htens hσ0 hrun hΔ_ge
  have hlogγ₂ : 0 < Real.log γ₂ := Real.log_pos hparam.γ₂_gt_one
  have hcoeff : 0 ≤ 1 + |Real.log γ₁| / Real.log γ₂ := by positivity
  rw [mul_comm ((succFinset x s k).card : ℝ)] at hiter
  exact hiter.trans (add_le_add_left (mul_le_mul_of_nonneg_left hsucc hcoeff) _)

/-- Convex successful-iteration complexity bound under `ε ≤ D`, simplifying `max D ε` to `D`. -/
theorem card_succFinset_le_convex_of_le_D
    {f : E → ℝ} {p : ℕ} {L₀ L₁ δ σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε D : ℝ}
    {M₀ M₁ : ℕ → ℝ} {x s : ℕ → E} {σ : ℕ → ℝ} {xStar : E} {k : ℕ}
    (hparam : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε)
    (hf : ContDiff ℝ p f) (hsmooth : HasLocalSmoothIteratedFDeriv f p L₀ L₁ δ)
    (hconv : ConvexOn ℝ Set.univ f)
    (hmin : IsMinOn f Set.univ xStar)
    (hlevel : ∀ z : E, f z ≤ f (x 0) → ‖z - xStar‖ ≤ D)
    (htens : HasLowerBoundedDirectionalTensors f p M₀ M₁)
    (hσ0 : σMin ≤ σ 0)
    (hrun : IsARpLSRunUpTo f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ (k + 1))
    (hΔ_ge : ∀ i ≤ k, ε ≤ f (x i) - f xStar)
    (hεD : ε ≤ D) :
    ((succFinset x s k).card : ℝ) ≤
      (1 + Real.log (D * kappaUp p σMin ϑ ς θ₁ M₀ M₁ / ε) / Real.log 2) *
          kappaStarConvex p κθ θ₁ η₁ ς
            (sigmaMax p (σ 0) σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ M₀ M₁) (f (x 0)) (f xStar) D *
          ε ^ (-(1 : ℝ) / (p : ℝ)) +
        (|Real.log ε| + Real.log D + Real.log ‖gradient f (x 0)‖) / Real.log 2 + 1 := by
  have h := card_succFinset_le_convex hparam hf hsmooth hconv hmin hlevel htens hσ0 hrun hΔ_ge
  rwa [max_eq_left hεD] at h

/-- Convex total-iteration complexity bound under `ε ≤ D`, simplifying `max D ε` to `D`. -/
theorem iter_le_convex_of_le_D
    {f : E → ℝ} {p : ℕ} {L₀ L₁ δ σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε D : ℝ}
    {M₀ M₁ : ℕ → ℝ} {x s : ℕ → E} {σ : ℕ → ℝ} {xStar : E} {k : ℕ}
    (hparam : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε)
    (hf : ContDiff ℝ p f) (hsmooth : HasLocalSmoothIteratedFDeriv f p L₀ L₁ δ)
    (hconv : ConvexOn ℝ Set.univ f)
    (hmin : IsMinOn f Set.univ xStar)
    (hlevel : ∀ z : E, f z ≤ f (x 0) → ‖z - xStar‖ ≤ D)
    (htens : HasLowerBoundedDirectionalTensors f p M₀ M₁)
    (hσ0 : σMin ≤ σ 0)
    (hrun : IsARpLSRunUpTo f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ (k + 1))
    (hΔ_ge : ∀ i ≤ k, ε ≤ f (x i) - f xStar)
    (hεD : ε ≤ D) :
    (k : ℝ) ≤
      (1 + |Real.log γ₁| / Real.log γ₂) *
          ((1 + Real.log (D * kappaUp p σMin ϑ ς θ₁ M₀ M₁ / ε) / Real.log 2) *
              kappaStarConvex p κθ θ₁ η₁ ς
                (sigmaMax p (σ 0) σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ M₀ M₁) (f (x 0)) (f xStar) D *
              ε ^ (-(1 : ℝ) / (p : ℝ)) +
            (|Real.log ε| + Real.log D + Real.log ‖gradient f (x 0)‖) / Real.log 2 + 1) +
        (1 / Real.log γ₂) *
          Real.log (sigmaMax p (σ 0) σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ M₀ M₁ / σ 0) := by
  have h := iter_le_convex_of_isARpLSRunUpTo hparam hf hsmooth hconv hmin hlevel htens hσ0 hrun
    hΔ_ge
  rwa [max_eq_left hεD] at h

/-- Convex successful-iteration bound under `1 ≤ D` and `ε ≤ Real.exp (-2)`, recovering the
product logarithmic factor `Real.log (D * kappaUp ...) * |Real.log ε|` with `kappaStarConvex`. -/
theorem card_succFinset_le_convex_of_le_D_and_exp_neg_two
    {f : E → ℝ} {p : ℕ} {L₀ L₁ δ σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε D : ℝ}
    {M₀ M₁ : ℕ → ℝ} {x s : ℕ → E} {σ : ℕ → ℝ} {xStar : E} {k : ℕ}
    (hparam : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε)
    (hf : ContDiff ℝ p f) (hsmooth : HasLocalSmoothIteratedFDeriv f p L₀ L₁ δ)
    (hconv : ConvexOn ℝ Set.univ f)
    (hmin : IsMinOn f Set.univ xStar)
    (hlevel : ∀ z : E, f z ≤ f (x 0) → ‖z - xStar‖ ≤ D)
    (htens : HasLowerBoundedDirectionalTensors f p M₀ M₁)
    (hσ0 : σMin ≤ σ 0)
    (hrun : IsARpLSRunUpTo f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ (k + 1))
    (hΔ_ge : ∀ i ≤ k, ε ≤ f (x i) - f xStar)
    (hD : 1 ≤ D)
    (hε : ε ≤ Real.exp (-2)) :
    ((succFinset x s k).card : ℝ) ≤
      (1 + Real.log (D * kappaUp p σMin ϑ ς θ₁ M₀ M₁) * |Real.log ε| / Real.log 2) *
          kappaStarConvex p κθ θ₁ η₁ ς
            (sigmaMax p (σ 0) σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ M₀ M₁) (f (x 0)) (f xStar) D *
          ε ^ (-(1 : ℝ) / (p : ℝ)) +
        (|Real.log ε| + Real.log D + Real.log ‖gradient f (x 0)‖) / Real.log 2 + 1 := by
  have hεD : ε ≤ D := hparam.ε_le_one.trans hD
  have hsucc :=
    card_succFinset_le_convex_of_le_D hparam hf hsmooth hconv hmin hlevel htens hσ0 hrun hΔ_ge hεD
  have hκup_ge : 8 ≤ kappaUp p σMin ϑ ς θ₁ M₀ M₁ :=
    eight_le_kappaUp hparam.p_ge_one σMin ς hparam.ϑ_ge_one hparam.θ₁_ge_one M₀ M₁
  have hDκup_ge : 8 ≤ D * kappaUp p σMin ϑ ς θ₁ M₀ M₁ := by nlinarith
  have hlog_le := log_div_le_log_mul_abs_log hDκup_ge hparam.ε_pos hε
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hσMax_pos : 0 < sigmaMax p (σ 0) σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ M₀ M₁ :=
    sigmaMax_pos p (hrun.sigma_pos hparam 0 (Nat.zero_le _))
      (lt_of_lt_of_le hparam.γ₂_gt_one hparam.γ₂_le_γ₃) M₀ M₁
  have hks_pos : 0 < kappaSup p κθ θ₁ := kappaSup_pos p hparam.κθ_ge_one hparam.θ₁_ge_one
  have hf_diff : 0 ≤ f (x 0) - f xStar :=
    sub_nonneg.mpr (isMinOn_iff.mp hmin (x 0) (Set.mem_univ _))
  have hη₁_pos : 0 < η₁ := hparam.η₁_pos
  have hς_pos : 0 < ς := hparam.ς_pos
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hκstar_nonneg : 0 ≤ kappaStarConvex p κθ θ₁ η₁ ς
      (sigmaMax p (σ 0) σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ M₀ M₁) (f (x 0)) (f xStar) D := by
    rw [kappaStarConvex_def]
    positivity
  have hε_pow_nonneg : 0 ≤ ε ^ (-(1 : ℝ) / (p : ℝ)) := Real.rpow_nonneg hparam.ε_pos.le _
  refine hsucc.trans ?_
  gcongr

/-- Convex total-iteration complexity bound under `1 ≤ D` and `ε ≤ Real.exp (-2)`, recovering the
product logarithmic factor `Real.log (D * kappaUp ...) * |Real.log ε|` with `kappaStarConvex`. -/
theorem iter_le_convex_of_le_D_and_exp_neg_two
    {f : E → ℝ} {p : ℕ} {L₀ L₁ δ σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε D : ℝ}
    {M₀ M₁ : ℕ → ℝ} {x s : ℕ → E} {σ : ℕ → ℝ} {xStar : E} {k : ℕ}
    (hparam : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε)
    (hf : ContDiff ℝ p f) (hsmooth : HasLocalSmoothIteratedFDeriv f p L₀ L₁ δ)
    (hconv : ConvexOn ℝ Set.univ f)
    (hmin : IsMinOn f Set.univ xStar)
    (hlevel : ∀ z : E, f z ≤ f (x 0) → ‖z - xStar‖ ≤ D)
    (htens : HasLowerBoundedDirectionalTensors f p M₀ M₁)
    (hσ0 : σMin ≤ σ 0)
    (hrun : IsARpLSRunUpTo f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ (k + 1))
    (hΔ_ge : ∀ i ≤ k, ε ≤ f (x i) - f xStar)
    (hD : 1 ≤ D)
    (hε : ε ≤ Real.exp (-2)) :
    (k : ℝ) ≤
      (1 + |Real.log γ₁| / Real.log γ₂) *
          ((1 + Real.log (D * kappaUp p σMin ϑ ς θ₁ M₀ M₁) * |Real.log ε| / Real.log 2) *
              kappaStarConvex p κθ θ₁ η₁ ς
                (sigmaMax p (σ 0) σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ M₀ M₁) (f (x 0)) (f xStar) D *
              ε ^ (-(1 : ℝ) / (p : ℝ)) +
            (|Real.log ε| + Real.log D + Real.log ‖gradient f (x 0)‖) / Real.log 2 + 1) +
        (1 / Real.log γ₂) *
          Real.log (sigmaMax p (σ 0) σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ M₀ M₁ / σ 0) := by
  have hσMax_pos : 0 < sigmaMax p (σ 0) σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ M₀ M₁ :=
    sigmaMax_pos p (hrun.sigma_pos hparam 0 (Nat.zero_le _))
      (lt_of_lt_of_le hparam.γ₂_gt_one hparam.γ₂_le_γ₃) M₀ M₁
  have hσk := sigma_le_sigmaMax hparam hf hsmooth htens hσ0 hrun k (Nat.le_succ k)
  have hiter := le_card_succFinset_mul_add_log hparam (hrun.mono (Nat.le_succ k)) hσMax_pos hσk
  have hsucc := card_succFinset_le_convex_of_le_D_and_exp_neg_two hparam hf hsmooth hconv hmin
    hlevel htens hσ0 hrun hΔ_ge hD hε
  have hlogγ₂ : 0 < Real.log γ₂ := Real.log_pos hparam.γ₂_gt_one
  have hcoeff : 0 ≤ 1 + |Real.log γ₁| / Real.log γ₂ := by positivity
  rw [mul_comm ((succFinset x s k).card : ℝ)] at hiter
  exact hiter.trans (add_le_add_left (mul_le_mul_of_nonneg_left hsucc hcoeff) _)

end ConvexComplexity

end Papers.arxiv_2606_30225

end
