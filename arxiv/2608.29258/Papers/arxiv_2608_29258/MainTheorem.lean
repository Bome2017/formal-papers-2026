module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qianqian Li, Qiao Xin, Huicheng Yin, "Global small data radial symmetric solutions of 3D semilinear
Euler-Poisson-Darboux equations", arXiv:2608.29258, https://arxiv.org/abs/2608.29258v1. Original
paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2608_29258.Defs
public import Papers.arxiv_2608_29258.WeightedSpace

import PaperLib.Analysis.HeisenbergHeat.WeightedPicard
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2608_29258.LinearEstimates
import Papers.arxiv_2608_29258.LinearPDE
import Papers.arxiv_2608_29258.LiouvilleInverse
import Papers.arxiv_2608_29258.LiouvilleKernel
import Papers.arxiv_2608_29258.NonlinearEstimates
import Papers.arxiv_2608_29258.NonlinearKernel
import Papers.arxiv_2608_29258.NonlinearPDE
import Papers.arxiv_2608_29258.RepresentationFormula

/-!
# Main Existence and Uniqueness Theorem (`arXiv:2608.29258`, §5)

Combines the weighted linear estimates (`Proposition \ref{prop:linear}`), weighted nonlinear
contraction estimates (`Proposition \ref{prop:nonlinear}`), `C²` regularity of the Riemann
fixed point, converse Liouville equivalence, and Volterra light-cone uniqueness to prove
**Theorem 1.1**: for `14 / 5 ≤ μ < 3` and `5 / 3 < p ≤ 1 + 2 / μ`, smooth
radially symmetric compactly supported small initial data `(ε u₀, ε u₁)` yield a unique global
classical radial solution `u ∈ C([1, ∞) × ℝ³) ∩ C²([1, ∞) × (ℝ³ \ {0}))` of `\eqref{qq:1}`.

## Main declarations

* `fixedPtOpSpace`, `fixedPtOpSpace_apply`: contraction operator `Φ : X_κ → X_κ`.
* `existsUnique_fixedPtOpSpace`: Banach contraction fixed point in `WeightedRadialSpace κ`.
* `isEPDSol_of_fixedPt`: upgrades any fixed point `Φ w = w` in `X_κ` to a global classical
  solution `IsEPDSol`.
* `epdSol_unique_on_Ici`: unconditional global uniqueness on `[1, ∞) × ℝ³` among all
  `C([1, ∞) × ℝ³) ∩ C²([1, ∞) × (ℝ³ \ {0}))` solutions of `\eqref{qq:1}` for `p > 1`,
  `u₀ ∈ C¹(ℝ³)`, `u₁ ∈ C(ℝ³)`.
* `global_small_data_radial_solution`: **Theorem 1.1**.
* `global_small_data_radial_solution_witness`: concrete nonzero smooth compactly supported
  intended-domain witness at `μ = 14 / 5`, `p = 71 / 42`.

## Source correspondence

* `Li-XinQ-Yin_F2_.tex`:
  - Section 1 (`\label{thm:main}`, `\eqref{qq:1}`): `global_small_data_radial_solution`.
  - Section 5 (`\label{Sect5}`, `\eqref{Q2-02}`): `fixedPtOpSpace`,
    `existsUnique_fixedPtOpSpace`, `isEPDSol_of_fixedPt`, `epdSol_unique_on_Ici`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff Interval

namespace Papers.arxiv_2608_29258

/-! ### 1. Contraction Fixed Point in `WeightedRadialSpace κ` (§5) -/

section FixedPoint

/-- Contraction operator `Φ(w) = w_lin + T w` acting on `WeightedRadialSpace κ` (`X_κ`),
truncated to `0` for `t < 1`. -/
def fixedPtOpSpace (μ p κ : ℝ) (u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (ε : ℝ)
    (hμ_lo : 14 / 5 ≤ μ) (hμ_hi : μ < 3) (hp_lo : 5 / 3 < p) (hp_hi : p ≤ 1 + 2 / μ)
    (hκ : IsAdmissibleKappa μ p κ) (hκ₀ : 1 < κ) (hκ₁ : κ < 2 - liouvilleLambda μ)
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁)
    (hu₀r : Function.IsRadial u₀) (hu₁r : Function.IsRadial u₁)
    (hu₀s : tsupport u₀ ⊆ Metric.closedBall 0 1)
    (hu₁s : tsupport u₁ ⊆ Metric.closedBall 0 1)
    (w : WeightedRadialSpace κ) : WeightedRadialSpace κ :=
  wLinSpace μ u₀ u₁ ε (by linarith) hμ_hi hκ₀ hκ₁ hu₀ hu₁ hu₀r hu₁r hu₀s hu₁s +
    nonlinOpSpace μ p κ hμ_lo hμ_hi hp_lo hp_hi hκ w

/-- Pointwise evaluation formula for `fixedPtOpSpace`. -/
@[simp]
theorem fixedPtOpSpace_apply (μ p κ : ℝ) (u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (ε : ℝ)
    (hμ_lo : 14 / 5 ≤ μ) (hμ_hi : μ < 3) (hp_lo : 5 / 3 < p) (hp_hi : p ≤ 1 + 2 / μ)
    (hκ : IsAdmissibleKappa μ p κ) (hκ₀ : 1 < κ) (hκ₁ : κ < 2 - liouvilleLambda μ)
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁)
    (hu₀r : Function.IsRadial u₀) (hu₁r : Function.IsRadial u₁)
    (hu₀s : tsupport u₀ ⊆ Metric.closedBall 0 1)
    (hu₁s : tsupport u₁ ⊆ Metric.closedBall 0 1)
    (w : WeightedRadialSpace κ) (t r : ℝ) :
    fixedPtOpSpace μ p κ u₀ u₁ ε hμ_lo hμ_hi hp_lo hp_hi hκ hκ₀ hκ₁
        hu₀ hu₁ hu₀r hu₁r hu₀s hu₁s w (t, r) =
      if 1 ≤ t then fixedPtOp μ p u₀ u₁ ε w t r else 0 := by
  rw [fixedPtOpSpace, WeightedRadialSpace.add_apply, wLinSpace_apply, nonlinOpSpace_apply]
  split_ifs with ht
  · exact (fixedPtOp_def μ p u₀ u₁ ε w t r).symm
  · ring

/-- Existence and uniqueness of a small fixed point `Φ w = w` in `WeightedRadialSpace κ` (`X_κ`)
for `0 < ε ≤ ε₀`. -/
theorem existsUnique_fixedPtOpSpace {μ p κ : ℝ} {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hμ_lo : 14 / 5 ≤ μ) (hμ_hi : μ < 3) (hp_lo : 5 / 3 < p) (hp_hi : p ≤ 1 + 2 / μ)
    (hκ : IsAdmissibleKappa μ p κ) (hκ₀ : 1 < κ) (hκ₁ : κ < 2 - liouvilleLambda μ)
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁)
    (hu₀r : Function.IsRadial u₀) (hu₁r : Function.IsRadial u₁)
    (hu₀s : tsupport u₀ ⊆ Metric.closedBall 0 1)
    (hu₁s : tsupport u₁ ⊆ Metric.closedBall 0 1) :
    ∃ M > 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioc 0 ε₀,
      ∃! w : WeightedRadialSpace κ,
        w ∈ Metric.closedBall (0 : WeightedRadialSpace κ) (M * ε) ∧
        fixedPtOpSpace μ p κ u₀ u₁ ε hμ_lo hμ_hi hp_lo hp_hi hκ hκ₀ hκ₁
          hu₀ hu₁ hu₀r hu₁r hu₀s hu₁s w = w := by
  have hμ₀ : 2 < μ := by linarith
  have hp : 1 < p := by linarith
  obtain ⟨C₀, hC₀, _, hlin⟩ :=
    linear_weighted_estimate hμ₀ hμ_hi hκ₀ hκ₁ hu₀ hu₁ hu₀r hu₁r hu₀s hu₁s
  obtain ⟨Cnl, hCnl, _, hnl_bd, hnl_lip⟩ :=
    nonlinear_weighted_estimates hμ_lo hμ_hi hp_lo hp_hi hκ
  let C₁ : ℝ := max Cnl (Cnl / p)
  have hC₁ : 0 < C₁ := lt_of_lt_of_le hCnl (le_max_left _ _)
  obtain ⟨ε₀, hε₀, hpic⟩ := exists_eps_fixedPoint_supercritical (E := WeightedRadialSpace κ)
    hC₀ hC₁ zero_le_one hp
  refine ⟨2 * C₀, by positivity, ε₀, hε₀, fun ε hε ↦ ?_⟩
  let Φ : WeightedRadialSpace κ → WeightedRadialSpace κ :=
    fixedPtOpSpace μ p κ u₀ u₁ ε hμ_lo hμ_hi hp_lo hp_hi hκ hκ₀ hκ₁
      hu₀ hu₁ hu₀r hu₁r hu₀s hu₁s
  have hself : ∀ w ∈ Metric.closedBall (0 : WeightedRadialSpace κ) (2 * C₀ * 1 * ε),
      ‖Φ w‖ ≤ C₀ * 1 * ε + C₁ * ‖w‖ ^ p := fun w _ ↦ by
    have h1 : ‖wLinSpace μ u₀ u₁ ε hμ₀ hμ_hi hκ₀ hκ₁ hu₀ hu₁ hu₀r hu₁r hu₀s hu₁s‖ ≤ C₀ * ε := by
      simpa [abs_of_pos hε.1] using hlin ε
    have h2 : ‖nonlinOpSpace μ p κ hμ_lo hμ_hi hp_lo hp_hi hκ w‖ ≤ C₁ * ‖w‖ ^ p := by
      have hw0 : 0 ≤ ‖w‖ ^ p := Real.rpow_nonneg w.norm_nonneg p
      exact (hnl_bd w).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw0)
    calc ‖Φ w‖
        ≤ ‖wLinSpace μ u₀ u₁ ε hμ₀ hμ_hi hκ₀ hκ₁ hu₀ hu₁ hu₀r hu₁r hu₀s hu₁s‖ +
            ‖nonlinOpSpace μ p κ hμ_lo hμ_hi hp_lo hp_hi hκ w‖ := norm_add_le _ _
      _ ≤ C₀ * 1 * ε + C₁ * ‖w‖ ^ p := by linarith
  have hlip : ∀ w ∈ Metric.closedBall (0 : WeightedRadialSpace κ) (2 * C₀ * 1 * ε),
      ∀ v ∈ Metric.closedBall (0 : WeightedRadialSpace κ) (2 * C₀ * 1 * ε),
      ‖Φ w - Φ v‖ ≤ p * C₁ * ‖w - v‖ * (‖w‖ ^ (p - 1) + ‖v‖ ^ (p - 1)) := fun w _ v _ ↦ by
    have hsub : Φ w - Φ v =
        nonlinOpSpace μ p κ hμ_lo hμ_hi hp_lo hp_hi hκ w -
          nonlinOpSpace μ p κ hμ_lo hμ_hi hp_lo hp_hi hκ v := by
      dsimp only [Φ, fixedPtOpSpace]
      abel
    have hCp : Cnl ≤ p * C₁ := by
      have hdiv : Cnl / p ≤ C₁ := le_max_right _ _
      calc Cnl = p * (Cnl / p) := by field_simp [hp.ne']
        _ ≤ p * C₁ := mul_le_mul_of_nonneg_left hdiv (by positivity)
    have hnn : 0 ≤ (‖w‖ ^ (p - 1) + ‖v‖ ^ (p - 1)) * ‖w - v‖ :=
      mul_nonneg (add_nonneg (Real.rpow_nonneg w.norm_nonneg _)
        (Real.rpow_nonneg v.norm_nonneg _)) (w - v).norm_nonneg
    rw [hsub]
    calc ‖nonlinOpSpace μ p κ hμ_lo hμ_hi hp_lo hp_hi hκ w -
            nonlinOpSpace μ p κ hμ_lo hμ_hi hp_lo hp_hi hκ v‖
        ≤ Cnl * (‖w‖ ^ (p - 1) + ‖v‖ ^ (p - 1)) * ‖w - v‖ := hnl_lip w v
      _ = Cnl * ((‖w‖ ^ (p - 1) + ‖v‖ ^ (p - 1)) * ‖w - v‖) := by ring
      _ ≤ p * C₁ * ((‖w‖ ^ (p - 1) + ‖v‖ ^ (p - 1)) * ‖w - v‖) :=
          mul_le_mul_of_nonneg_right hCp hnn
      _ = p * C₁ * ‖w - v‖ * (‖w‖ ^ (p - 1) + ‖v‖ ^ (p - 1)) := by ring
  simpa [mul_one] using hpic ε hε Φ hself hlip

end FixedPoint

/-! ### 2. Upgrading a Fixed Point to a Classical Global Solution `IsEPDSol` (§5) -/

section FixedPointToPDE

private lemma mul_wLin_eq_psiLin_local {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu₀r : Function.IsRadial u₀) (hu₁r : Function.IsRadial u₁) (μ ε t r : ℝ) :
    r * wLin μ u₀ u₁ ε t r = psiLin μ u₀ u₁ ε t r := by
  by_cases hr : r = 0
  · subst hr; rw [zero_mul, psiLin_zero hu₀r hu₁r]
  · rw [wLin_of_ne_zero μ u₀ u₁ ε t hr]; field_simp [hr]

/-- Any fixed point `w ∈ WeightedRadialSpace κ` satisfying `fixedPtOpSpace ... w = w` yields a
classical radial global solution `u(t, x) = t^(-μ/2) w(t, ‖x‖)` of `\eqref{qq:1}`. -/
theorem isEPDSol_of_fixedPt {μ p κ : ℝ} {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ} (ε : ℝ)
    (hμ_lo : 14 / 5 ≤ μ) (hμ_hi : μ < 3) (hp_lo : 5 / 3 < p) (hp_hi : p ≤ 1 + 2 / μ)
    (hκ : IsAdmissibleKappa μ p κ) (hκ₀ : 1 < κ) (hκ₁ : κ < 2 - liouvilleLambda μ)
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁)
    (hu₀r : Function.IsRadial u₀) (hu₁r : Function.IsRadial u₁)
    (hu₀s : tsupport u₀ ⊆ Metric.closedBall 0 1)
    (hu₁s : tsupport u₁ ⊆ Metric.closedBall 0 1)
    {w : WeightedRadialSpace κ}
    (hw_fix : fixedPtOpSpace μ p κ u₀ u₁ ε hμ_lo hμ_hi hp_lo hp_hi hκ hκ₀ hκ₁
      hu₀ hu₁ hu₀r hu₁r hu₀s hu₁s w = w) :
    IsEPDSol u₀ u₁ μ p ε (fun q ↦ q.1 ^ (-μ / 2) * w (q.1, ‖q.2‖)) := by
  have hp : 1 < p := by linarith
  let ψ : ℝ × ℝ → ℝ := fun q ↦ q.2 * w q
  have hw_eq : ∀ {t r : ℝ}, 1 ≤ t → w (t, r) = wLin μ u₀ u₁ ε t r + nonlinOp μ p w t r :=
    fun {t r} ht ↦ by
      have h := congr_arg (fun f : WeightedRadialSpace κ ↦ f (t, r)) hw_fix.symm
      rw [fixedPtOpSpace_apply] at h
      split_ifs at h
      · rw [fixedPtOp_def] at h; exact h
  have hψ_eq_sum : ∀ {t r : ℝ}, 1 ≤ t → ψ (t, r) = psiLin μ u₀ u₁ ε t r + psiNonlin μ p w t r :=
    fun {t r} ht ↦ by
      dsimp only [ψ]
      rw [hw_eq ht, mul_add, mul_wLin_eq_psiLin_local hu₀r hu₁r, mul_nonlinOp_eq_psiNonlin]
  have hψ_lin_cd2 : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ psiLin μ u₀ u₁ ε q.1 q.2)
      (Set.Ici (1 : ℝ) ×ˢ Set.univ) :=
    (psiLin_contDiffOn μ hu₀ hu₁ ε).of_le (WithTop.coe_le_coe.mpr le_top)
  have hψ_nl_cd2 : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ psiNonlin μ p w q.1 q.2)
      (Set.Ici (1 : ℝ) ×ˢ Set.univ) :=
    psiNonlin_contDiffOn_two μ hp w
  have hψ_cd2 : ContDiffOn ℝ 2 ψ (Set.Ici (1 : ℝ) ×ˢ Set.univ) :=
    (hψ_lin_cd2.add hψ_nl_cd2).congr fun q hq ↦ hψ_eq_sum hq.1
  have hψ_sol : IsLiouvillePsiSol u₀ u₁ μ p ε w ψ := by
    rw [isLiouvillePsiSol_def]
    refine ⟨continuousOn_snd.mul w.continuousOn, hψ_cd2.mono (Set.prod_mono Subset.rfl
      (fun _ _ ↦ trivial)), fun _ _ _ ↦ rfl,
      fun t r ht ↦ by dsimp only [ψ]; rw [w.even_snd ht r]; ring, ?_, ?_, ?_⟩
    · intro t r ht _
      have hud := uniqueDiffOn_Ici (1 : ℝ)
      have hlin_t : ContDiffOn ℝ 2 (fun τ ↦ psiLin μ u₀ u₁ ε τ r) (Set.Ici 1) :=
        hψ_lin_cd2.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun τ hτ ↦ ⟨hτ, trivial⟩
      have hnl_t : ContDiffOn ℝ 2 (fun τ ↦ psiNonlin μ p w τ r) (Set.Ici 1) :=
        hψ_nl_cd2.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun τ hτ ↦ ⟨hτ, trivial⟩
      have hdt1_ev : derivWithin (fun τ ↦ ψ (τ, r)) (Set.Ici 1) =ᶠ[𝓝[Set.Ici 1] t]
          fun s ↦ derivWithin (fun τ ↦ psiLin μ u₀ u₁ ε τ r) (Set.Ici 1) s +
            derivWithin (fun τ ↦ psiNonlin μ p w τ r) (Set.Ici 1) s := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hcon1 : ∀ τ ∈ Set.Ici (1 : ℝ),
            ψ (τ, r) = psiLin μ u₀ u₁ ε τ r + psiNonlin μ p w τ r := fun τ hτ ↦ hψ_eq_sum hτ
        have hd := ((hlin_t.differentiableOn (by norm_num) s hs).hasDerivWithinAt.fun_add
          (hnl_t.differentiableOn (by norm_num) s hs).hasDerivWithinAt).congr
          hcon1 (hcon1 s hs)
        exact hd.derivWithin (hud s hs)
      have hlin1_d := ((hlin_t.derivWithin hud (m := 1) (by norm_num)).differentiableOn
        one_ne_zero t ht).hasDerivWithinAt
      have hnl1_d := ((hnl_t.derivWithin hud (m := 1) (by norm_num)).differentiableOn
        one_ne_zero t ht).hasDerivWithinAt
      have hdt2 : derivWithin (fun s ↦ derivWithin (fun τ ↦ ψ (τ, r)) (Set.Ici 1) s)
          (Set.Ici 1) t =
          derivWithin (fun s ↦ derivWithin (fun τ ↦ psiLin μ u₀ u₁ ε τ r) (Set.Ici 1) s)
            (Set.Ici 1) t +
          derivWithin (fun s ↦ derivWithin (fun τ ↦ psiNonlin μ p w τ r) (Set.Ici 1) s)
            (Set.Ici 1) t :=
        ((hlin1_d.fun_add hnl1_d).congr_of_eventuallyEq hdt1_ev
          (hdt1_ev.self_of_nhdsWithin ht)).derivWithin (hud t ht)
      have hlin_r : ContDiff ℝ 2 (fun y ↦ psiLin μ u₀ u₁ ε t y) := by
        rw [← contDiffOn_univ]
        exact hψ_lin_cd2.comp (contDiff_const.prodMk contDiff_id).contDiffOn
          fun _ _ ↦ ⟨ht, trivial⟩
      have hnl_r : ContDiff ℝ 2 (fun y ↦ psiNonlin μ p w t y) := by
        rw [← contDiffOn_univ]
        exact hψ_nl_cd2.comp (contDiff_const.prodMk contDiff_id).contDiffOn
          fun _ _ ↦ ⟨ht, trivial⟩
      have hdr1_ev : deriv (fun y ↦ ψ (t, y)) =ᶠ[𝓝 r]
          fun y ↦ deriv (fun z ↦ psiLin μ u₀ u₁ ε t z) y +
            deriv (fun z ↦ psiNonlin μ p w t z) y := by
        filter_upwards with y
        have hcon1 : ∀ z : ℝ, ψ (t, z) = psiLin μ u₀ u₁ ε t z + psiNonlin μ p w t z :=
          fun z ↦ hψ_eq_sum ht
        have hd := ((hlin_r.differentiable (by norm_num) y).hasDerivAt.fun_add
          (hnl_r.differentiable (by norm_num) y).hasDerivAt).congr_of_eventuallyEq
          (Eventually.of_forall hcon1)
        exact hd.deriv
      have hdr2 : deriv (deriv (fun y ↦ ψ (t, y))) r =
          deriv (deriv (fun y ↦ psiLin μ u₀ u₁ ε t y)) r +
          deriv (deriv (fun y ↦ psiNonlin μ p w t y)) r := by
        rw [hdr1_ev.deriv_eq]
        have hd1 : HasDerivAt (deriv (fun y ↦ psiLin μ u₀ u₁ ε t y)) _ r :=
          (((contDiff_succ_iff_deriv.mp hlin_r).2.2).differentiable one_ne_zero r).hasDerivAt
        have hd2 : HasDerivAt (deriv (fun y ↦ psiNonlin μ p w t y)) _ r :=
          (((contDiff_succ_iff_deriv.mp hnl_r).2.2).differentiable one_ne_zero r).hasDerivAt
        exact (hd1.fun_add hd2).deriv
      have hp1 := psiLin_pde μ hu₀ hu₁ ε ht r
      have hp2 := psiNonlin_pde μ hp w ht r
      rw [hdt2, hdr2, hψ_eq_sum ht]
      linear_combination hp1 + hp2
    · intro r; rw [hψ_eq_sum le_rfl, psiLin_ic0, psiNonlin_ic0, add_zero]
    · intro r
      have hlin_t : ContDiffOn ℝ 2 (fun s ↦ psiLin μ u₀ u₁ ε s r) (Set.Ici 1) :=
        hψ_lin_cd2.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun s hs ↦ ⟨hs, trivial⟩
      have hnl_t : ContDiffOn ℝ 2 (fun s ↦ psiNonlin μ p w s r) (Set.Ici 1) :=
        hψ_nl_cd2.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun s hs ↦ ⟨hs, trivial⟩
      have hcon1 : ∀ s ∈ Set.Ici (1 : ℝ),
          ψ (s, r) = psiLin μ u₀ u₁ ε s r + psiNonlin μ p w s r := fun s hs ↦ hψ_eq_sum hs
      have hd := ((hlin_t.differentiableOn (by norm_num) 1 le_rfl).hasDerivWithinAt.fun_add
        (hnl_t.differentiableOn (by norm_num) 1 le_rfl).hasDerivWithinAt).congr
        hcon1 (hcon1 1 le_rfl)
      rw [hd.derivWithin (uniqueDiffOn_Ici 1 1 le_rfl), psiLin_ic1 μ hu₀ hu₁ ε r,
        psiNonlin_ic1 μ hp w r, add_zero]
  have hw0_lin := wLin_differentiableWithinAt_zero μ hu₀ hu₁ hu₀r hu₁r ε
  have hw0_nl := nonlinOp_zero_derivWithin_one μ hp w
  have hcon_w : ∀ s ∈ Set.Ici (1 : ℝ), w (s, 0) = wLin μ u₀ u₁ ε s 0 + nonlinOp μ p w s 0 :=
    fun s hs ↦ hw_eq hs
  have hw0_hd := ((hw0_lin.hasDerivWithinAt.fun_add hw0_nl.1.hasDerivWithinAt).congr
    hcon_w (hcon_w 1 le_rfl))
  have hw0_diff : DifferentiableWithinAt ℝ (fun s ↦ w (s, 0)) (Set.Ici 1) 1 :=
    hw0_hd.differentiableWithinAt
  have hw0_ic1 : derivWithin (fun s ↦ w (s, 0)) (Set.Ici 1) 1 =
      ε * (radialSlice u₁ 0 + liouvilleA μ * radialSlice u₀ 0) := by
    rw [hw0_hd.derivWithin (uniqueDiffOn_Ici 1 1 le_rfl),
      derivWithin_wLin_zero_one μ hu₀ hu₁ hu₀r hu₁r ε, hw0_nl.2, add_zero]
  exact isEPDSol_of_isLiouvillePsiSol hu₀.continuous hu₀r hu₁r w.continuousOn
    (fun _ _ ht ↦ w.even_snd ht _) hw0_ic1 hw0_diff hψ_sol

end FixedPointToPDE

/-! ### 3. Unconditional Global Uniqueness on `[1, ∞) × ℝ³` (§5) -/

section Uniqueness

private lemma epdKernel_deriv_snd_continuousOn (lam : ℝ) :
    ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ deriv (fun y ↦ epdKernel lam q.1 q.2.1 y) q.2.2)
      { q : ℝ × (ℝ × ℝ) | 0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2 ^ 2 < q.1 ^ 2 + q.2.1 ^ 2 } := by
  let Ω₃ : Set (ℝ × (ℝ × ℝ)) :=
    { q : ℝ × (ℝ × ℝ) | 0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2 ^ 2 < q.1 ^ 2 + q.2.1 ^ 2 }
  have hΩ₃ : IsOpen Ω₃ :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
        (isOpen_lt ((continuous_snd.comp continuous_snd).pow 2)
          ((continuous_fst.pow 2).add ((continuous_fst.comp continuous_snd).pow 2))))
  let K₀ : ℝ × (ℝ × ℝ) → ℝ := fun q ↦ epdKernel lam q.1 q.2.1 q.2.2
  have hK₀ : ContDiffOn ℝ ∞ K₀ Ω₃ :=
    (epdKernel_contDiffOn lam).comp
      (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
        (contDiff_snd.comp contDiff_snd))).contDiffOn fun _ hq ↦ hq
  let Fσ₀ : ℝ × (ℝ × ℝ) → ℝ := fun q ↦ fderiv ℝ K₀ q (0, (0, 1))
  have hFσ₀ : ContinuousOn Fσ₀ Ω₃ :=
    ((hK₀.fderiv_of_isOpen hΩ₃ (m := 0) (by simp)).clm_apply contDiffOn_const).continuousOn
  refine hFσ₀.congr fun ⟨t, s, σ⟩ hq ↦ ?_
  have hfd := ((hK₀.contDiffAt (hΩ₃.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have hmap : HasDerivAt (fun y : ℝ ↦ (t, (s, y))) ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) σ :=
    (hasDerivAt_const σ t).prodMk ((hasDerivAt_const σ s).prodMk (hasDerivAt_id' σ))
  exact (hfd.comp_hasDerivAt σ hmap).deriv

private lemma coneKernelDerivBound (μ : ℝ) {T₀ : ℝ} :
    ∃ M_K ≥ 0, ∀ t s σ : ℝ, 1 ≤ s → s ≤ t → t ≤ T₀ → |σ| ≤ t - s →
      |deriv (fun y ↦ epdKernel (liouvilleLambda μ) t s y) σ| ≤ M_K := by
  let Kbox : Set (ℝ × (ℝ × ℝ)) := Set.Icc 1 T₀ ×ˢ (Set.Icc 1 T₀ ×ˢ Set.Icc (-T₀) T₀)
  let Kcone : Set (ℝ × (ℝ × ℝ)) :=
    { q : ℝ × (ℝ × ℝ) | (1 ≤ q.1 ∧ q.1 ≤ T₀) ∧ (1 ≤ q.2.1 ∧ q.2.1 ≤ q.1) ∧
      |q.2.2| ≤ q.1 - q.2.1 }
  have hKcone_sub : Kcone ⊆ Kbox := fun ⟨t, s, σ⟩ ⟨⟨ht1, htT⟩, ⟨hs1, hst⟩, hσ⟩ ↦
    ⟨⟨ht1, htT⟩, ⟨hs1, hst.trans htT⟩, abs_le.mp (hσ.trans (by linarith))⟩
  have hKcone_closed : IsClosed Kcone :=
    ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_fst continuous_const)).inter
      (((isClosed_le continuous_const (continuous_fst.comp continuous_snd)).inter
        (isClosed_le (continuous_fst.comp continuous_snd) continuous_fst)).inter
        (isClosed_le (continuous_abs.comp (continuous_snd.comp continuous_snd))
          (continuous_fst.sub (continuous_fst.comp continuous_snd))))
  have hKcone_comp : IsCompact Kcone :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset
      hKcone_closed hKcone_sub
  have hKcone_dom : Kcone ⊆
      { q : ℝ × (ℝ × ℝ) | 0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2 ^ 2 < q.1 ^ 2 + q.2.1 ^ 2 } :=
    fun ⟨t, s, σ⟩ ⟨⟨ht1, _⟩, ⟨hs1, hst⟩, hσ⟩ ↦ by
      have hsq : σ ^ 2 ≤ (t - s) ^ 2 := by rw [← sq_abs σ]; gcongr
      exact ⟨by linarith, by linarith, by change σ ^ 2 < t ^ 2 + s ^ 2; nlinarith⟩
  obtain ⟨M, hM⟩ := hKcone_comp.exists_bound_of_continuousOn
    ((epdKernel_deriv_snd_continuousOn (liouvilleLambda μ)).mono hKcone_dom)
  refine ⟨max M 0, le_max_right _ _, fun t s σ hs hst htT hσ ↦ ?_⟩
  exact (hM (t, (s, σ)) ⟨⟨hs.trans hst, htT⟩, ⟨hs, hst⟩, hσ⟩).trans (le_max_left _ _)

private lemma innerDerivIntegral_continuousOn (lam : ℝ) {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    {t : ℝ} (ht : 1 ≤ t) (r : ℝ) :
    ContinuousOn (fun s ↦
      (4 : ℝ) ^ lam * (G s (t - s + r) + G s (t - s - r)) +
        ∫ ρ in (r - (t - s))..(r + (t - s)),
          deriv (fun y ↦ epdKernel lam t s y) (r - ρ) * G s ρ)
      (Set.Icc 1 t) := by
  let S : Set (ℝ × ℝ) := Set.Icc (1 : ℝ) t ×ˢ Set.Icc (0 : ℝ) 1
  let H : ℝ × ℝ → ℝ := fun q ↦
    deriv (fun y ↦ epdKernel lam t q.1 y) ((t - q.1) * (1 - 2 * q.2)) *
      G q.1 (2 * (t - q.1) * q.2 + (r - (t - q.1)))
  have hKσ_c := epdKernel_deriv_snd_continuousOn lam
  have hm : MapsTo (fun q : ℝ × ℝ ↦ (t, (q.1, (t - q.1) * (1 - 2 * q.2)))) S
      { p : ℝ × (ℝ × ℝ) | 0 < p.1 ∧ 0 < p.2.1 ∧ p.2.2 ^ 2 < p.1 ^ 2 + p.2.1 ^ 2 } := by
    rintro ⟨s, θ⟩ ⟨hs, hθ0, hθ1⟩
    have hsq : ((t - s) * (1 - 2 * θ)) ^ 2 ≤ (t - s) ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg (t - s), show (1 - 2 * θ) ^ 2 ≤ 1 by nlinarith]
    exact ⟨by linarith, by linarith [hs.1], by
      change ((t - s) * (1 - 2 * θ)) ^ 2 < t ^ 2 + s ^ 2; nlinarith [hs.1]⟩
  have hH : ContinuousOn H S :=
    (hKσ_c.comp (by fun_prop : Continuous fun q : ℝ × ℝ ↦
        (t, (q.1, (t - q.1) * (1 - 2 * q.2)))).continuousOn hm).mul
      (hG.comp (by fun_prop : Continuous fun q : ℝ × ℝ ↦
          (q.1, 2 * (t - q.1) * q.2 + (r - (t - q.1)))).continuousOn
        fun _ hq ↦ ⟨hq.1.1, trivial⟩)
  have hunif := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hH)
  have hint_c : ContinuousOn (fun s ↦ ∫ θ in (0 : ℝ)..1, H (s, θ)) (Set.Icc 1 t) := by
    intro s₀ hs₀
    rw [Metric.continuousWithinAt_iff]
    intro η hη
    obtain ⟨δ, hδ_pos, hδ⟩ := hunif (η / 2) (half_pos hη)
    refine ⟨δ, hδ_pos, fun s hs hdist ↦ ?_⟩
    have hint : ∀ z ∈ Set.Icc (1 : ℝ) t, IntervalIntegrable (fun θ ↦ H (z, θ)) volume 0 1 :=
      fun z hz ↦ (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸
        hH.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hθ ↦ ⟨hz, hθ⟩).intervalIntegrable
    rw [Real.dist_eq, ← intervalIntegral.integral_sub (hint s hs) (hint s₀ hs₀)]
    have hpt : ∀ θ ∈ Set.uIoc (0 : ℝ) 1, ‖H (s, θ) - H (s₀, θ)‖ ≤ η / 2 := fun θ hθ ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hθ; rw [Real.norm_eq_abs, ← Real.dist_eq]
      refine (hδ (s, θ) ⟨hs, hθ.1.le, hθ.2⟩ (s₀, θ) ⟨hs₀, hθ.1.le, hθ.2⟩ ?_).le
      rw [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg (x := s) (y := s₀))]
      exact hdist
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs] at hle; linarith [show |1 - (0 : ℝ)| = 1 by norm_num]
  have hbd_c : ContinuousOn (fun s ↦ (4 : ℝ) ^ lam * (G s (t - s + r) + G s (t - s - r)))
      (Set.Icc 1 t) :=
    continuousOn_const.mul
      ((hG.comp (by fun_prop : Continuous fun s : ℝ ↦ (s, t - s + r)).continuousOn
          fun s (hs : s ∈ Set.Icc 1 t) ↦ ⟨hs.1, trivial⟩).add
        (hG.comp (by fun_prop : Continuous fun s : ℝ ↦ (s, t - s - r)).continuousOn
          fun s (hs : s ∈ Set.Icc 1 t) ↦ ⟨hs.1, trivial⟩))
  have hmul_c : ContinuousOn (fun s ↦ 2 * (t - s) * ∫ θ in (0 : ℝ)..1, H (s, θ)) (Set.Icc 1 t) :=
    (by fun_prop : Continuous fun s : ℝ ↦ 2 * (t - s)).continuousOn.mul hint_c
  refine (hbd_c.add hmul_c).congr fun s _ ↦ ?_
  congr 1
  have hsub := intervalIntegral.smul_integral_comp_mul_add
    (f := fun ρ ↦ deriv (fun y ↦ epdKernel lam t s y) (r - ρ) * G s ρ)
    (a := (0 : ℝ)) (b := 1) (2 * (t - s)) (r - (t - s))
  rw [smul_eq_mul, mul_zero, zero_add,
    show 2 * (t - s) * 1 + (r - (t - s)) = r + (t - s) by ring] at hsub
  rw [← hsub]; congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  dsimp only [H]
  rw [show r - (2 * (t - s) * θ + (r - (t - s))) = (t - s) * (1 - 2 * θ) by ring]

private lemma contDiff_one_slice_snd {ψ : ℝ × ℝ → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (Set.Ici (1 : ℝ) ×ˢ Set.univ)) {s : ℝ} (hs : 1 ≤ s) :
    ContDiff ℝ 1 (fun y ↦ ψ (s, y)) := by
  rw [← contDiffOn_univ]
  exact hψ.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ _ ↦ ⟨hs, trivial⟩

private def coneDerivSup (T₀ : ℝ) (ψ₁ ψ₂ : ℝ × ℝ → ℝ) (s : ℝ) : Set ℝ :=
  (fun q ↦ |deriv (fun y ↦ ψ₁ (s, y) - ψ₂ (s, y)) q|) '' Set.Icc (-(T₀ - s)) (T₀ - s)

private lemma coneDerivSup_nonempty {T₀ s : ℝ} (ψ₁ ψ₂ : ℝ × ℝ → ℝ) (hsT : s ≤ T₀) :
    (coneDerivSup T₀ ψ₁ ψ₂ s).Nonempty :=
  ⟨|deriv (fun y ↦ ψ₁ (s, y) - ψ₂ (s, y)) 0|, 0, ⟨by linarith, by linarith⟩, rfl⟩

private lemma coneDerivSup_bddAbove {T₀ s : ℝ} {ψ₁ ψ₂ : ℝ × ℝ → ℝ}
    (hψ₁ : ContDiffOn ℝ 1 ψ₁ (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    (hψ₂ : ContDiffOn ℝ 1 ψ₂ (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    (hs1 : 1 ≤ s) :
    BddAbove (coneDerivSup T₀ ψ₁ ψ₂ s) := by
  have hc1 := (contDiff_one_slice_snd hψ₁ hs1).continuous_deriv le_rfl
  have hc2 := (contDiff_one_slice_snd hψ₂ hs1).continuous_deriv le_rfl
  have hsub : Continuous (fun q : ℝ ↦ |deriv (fun y ↦ ψ₁ (s, y) - ψ₂ (s, y)) q|) := by
    refine ((hc1.sub hc2).congr fun q ↦ ?_).abs
    have hd1 := ((contDiff_one_slice_snd hψ₁ hs1).differentiable one_ne_zero q).hasDerivAt
    have hd2 := ((contDiff_one_slice_snd hψ₂ hs1).differentiable one_ne_zero q).hasDerivAt
    exact (hd1.fun_sub hd2).deriv.symm
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hsub.continuousOn
  refine ⟨M, ?_⟩
  rintro v ⟨q, hq, rfl⟩
  exact (le_abs_self _).trans (hM q hq)

private lemma sSup_coneDerivSup_nonneg {T₀ s : ℝ} {ψ₁ ψ₂ : ℝ × ℝ → ℝ}
    (hψ₁ : ContDiffOn ℝ 1 ψ₁ (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    (hψ₂ : ContDiffOn ℝ 1 ψ₂ (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    (hs1 : 1 ≤ s) (hsT : s ≤ T₀) :
    0 ≤ sSup (coneDerivSup T₀ ψ₁ ψ₂ s) :=
  (abs_nonneg _).trans
    (le_csSup (coneDerivSup_bddAbove hψ₁ hψ₂ hs1) ⟨0, ⟨by linarith, by linarith⟩, rfl⟩)

private lemma hadamard_diff_le_sSup {T₀ s q : ℝ} {w₁ w₂ ψ₁ ψ₂ : ℝ × ℝ → ℝ}
    (hψ₁ : ContDiffOn ℝ 1 ψ₁ (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    (hψ₂ : ContDiffOn ℝ 1 ψ₂ (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    (hrel₁ : ∀ t r : ℝ, 1 ≤ t → ψ₁ (t, r) = r * w₁ (t, r))
    (hrel₂ : ∀ t r : ℝ, 1 ≤ t → ψ₂ (t, r) = r * w₂ (t, r))
    (hder0₁ : deriv (fun y ↦ ψ₁ (s, y)) 0 = w₁ (s, 0))
    (hder0₂ : deriv (fun y ↦ ψ₂ (s, y)) 0 = w₂ (s, 0))
    (hs1 : 1 ≤ s) (hq : |q| ≤ T₀ - s) :
    |w₁ (s, q) - w₂ (s, q)| ≤ sSup (coneDerivSup T₀ ψ₁ ψ₂ s) := by
  have hb := coneDerivSup_bddAbove (T₀ := T₀) hψ₁ hψ₂ hs1
  have hs₁ := contDiff_one_slice_snd hψ₁ hs1
  have hs₂ := contDiff_one_slice_snd hψ₂ hs1
  have hsub_cd : ContDiff ℝ 1 (fun y ↦ ψ₁ (s, y) - ψ₂ (s, y)) := hs₁.sub hs₂
  have hderiv_sub : ∀ y : ℝ,
      deriv (fun z ↦ ψ₁ (s, z) - ψ₂ (s, z)) y =
        deriv (fun z ↦ ψ₁ (s, z)) y - deriv (fun z ↦ ψ₂ (s, z)) y := fun y ↦
    ((hs₁.differentiable one_ne_zero y).hasDerivAt.fun_sub
      (hs₂.differentiable one_ne_zero y).hasDerivAt).deriv
  have hw_eq : w₁ (s, q) - w₂ (s, q) =
      ∫ θ in (0 : ℝ)..1, deriv (fun y ↦ ψ₁ (s, y) - ψ₂ (s, y)) (θ * q) := by
    by_cases hq0 : q = 0
    · subst hq0
      simp only [mul_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
      rw [hderiv_sub 0, hder0₁, hder0₂]
    · have h0 : ψ₁ (s, 0) - ψ₂ (s, 0) = 0 := by
        rw [hrel₁ s 0 hs1, hrel₂ s 0 hs1]; ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ ↦ (hsub_cd.differentiable one_ne_zero y).hasDerivAt)
        ((hsub_cd.continuous_deriv le_rfl).intervalIntegrable 0 q)
      rw [h0, sub_zero, hrel₁ s q hs1, hrel₂ s q hs1] at hftc
      have hcomp := intervalIntegral.smul_integral_comp_mul_add
        (f := fun y ↦ deriv (fun z ↦ ψ₁ (s, z) - ψ₂ (s, z)) y) (a := (0 : ℝ)) (b := 1) q 0
      simp only [smul_eq_mul, mul_zero, mul_one, add_zero] at hcomp
      rw [hftc] at hcomp
      have hdiv := congr_arg (fun x ↦ x / q) hcomp.symm
      rw [mul_div_cancel_left₀ _ hq0] at hdiv
      have hq_lhs : (q * w₁ (s, q) - q * w₂ (s, q)) / q = w₁ (s, q) - w₂ (s, q) := by
        field_simp [hq0]
      rw [hq_lhs] at hdiv
      rw [hdiv]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [mul_comm]
  rw [hw_eq]
  have hpt : ∀ θ ∈ Set.uIoc (0 : ℝ) 1,
      ‖deriv (fun y ↦ ψ₁ (s, y) - ψ₂ (s, y)) (θ * q)‖ ≤ sSup (coneDerivSup T₀ ψ₁ ψ₂ s) :=
    fun θ hθ ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hθ
      have hmem : θ * q ∈ Set.Icc (-(T₀ - s)) (T₀ - s) := abs_le.mp <| by
        rw [abs_mul, abs_of_nonneg hθ.1.le]
        calc θ * |q| ≤ 1 * (T₀ - s) :=
              mul_le_mul hθ.2 hq (abs_nonneg _) zero_le_one
          _ = T₀ - s := one_mul _
      rw [Real.norm_eq_abs]
      exact le_csSup hb ⟨θ * q, hmem, rfl⟩
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  simpa [Real.norm_eq_abs] using hle

/-- Unconditional global uniqueness on `[1, ∞) × ℝ³` among all classical radial solutions
`IsEPDSol` in `C([1, ∞) × ℝ³) ∩ C²([1, ∞) × (ℝ³ \ {0}))` whenever `1 < p`, `u₀ ∈ C¹(ℝ³)`, and
`u₁ ∈ C(ℝ³)`. -/
theorem epdSol_unique_on_Ici {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ} {μ p ε : ℝ}
    {u v : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hp : 1 < p) (hu₀ : ContDiff ℝ 1 u₀) (hu₁ : Continuous u₁)
    (hu : IsEPDSol u₀ u₁ μ p ε u) (hv : IsEPDSol u₀ u₁ μ p ε v) :
    Set.EqOn u v (Set.Ici (1 : ℝ) ×ˢ Set.univ) := by
  intro ⟨t₀, x₀⟩ ht₀x₀
  have ht₀ : 1 ≤ t₀ := ht₀x₀.1
  let T₀ : ℝ := t₀ + ‖x₀‖ + 1
  let w₁ := liouvilleW μ u; let ψ₁ := liouvillePsi μ u
  let w₂ := liouvilleW μ v; let ψ₂ := liouvillePsi μ v
  obtain ⟨hw₁_c, _, _, _, _, _, hψ₁⟩ := liouville_forward_core hu
  obtain ⟨hw₂_c, _, _, _, _, _, hψ₂⟩ := liouville_forward_core hv
  obtain ⟨_, hψ₁_c2, hψ₁_rel, _, hψ₁_pde, hψ₁_ic0, hψ₁_ic1⟩ :=
    (isLiouvillePsiSol_def u₀ u₁ μ p ε w₁ ψ₁).mp hψ₁
  obtain ⟨_, hψ₂_c2, hψ₂_rel, _, hψ₂_pde, hψ₂_ic0, hψ₂_ic1⟩ :=
    (isLiouvillePsiSol_def u₀ u₁ μ p ε w₂ ψ₂).mp hψ₂
  have hψ₁_c1 : ContDiffOn ℝ 1 ψ₁ (Set.Ici (1 : ℝ) ×ˢ Set.univ) :=
    liouvillePsi_contDiffOn_one_of_isEPDSol hp hu₀ hu₁ hu
  have hψ₂_c1 : ContDiffOn ℝ 1 ψ₂ (Set.Ici (1 : ℝ) ×ˢ Set.univ) :=
    liouvillePsi_contDiffOn_one_of_isEPDSol hp hu₀ hu₁ hv
  have hp0 : 0 ≤ p := by linarith
  have hG₁_c : ContinuousOn (Function.uncurry (nonlinearSource μ p w₁))
      (Set.Ici (1 : ℝ) ×ˢ Set.univ) :=
    nonlinearSource_continuousOn_of_continuousOn μ hp0 hw₁_c
  have hG₂_c : ContinuousOn (Function.uncurry (nonlinearSource μ p w₂))
      (Set.Ici (1 : ℝ) ×ˢ Set.univ) :=
    nonlinearSource_continuousOn_of_continuousOn μ hp0 hw₂_c
  have hrep_diff : ∀ t r : ℝ, 1 ≤ t → ψ₁ (t, r) - ψ₂ (t, r) =
      psiNonlin μ p w₁ t r - psiNonlin μ p w₂ t r := fun t r ht ↦ by
    rw [full_representation_nonlinear hG₁_c hψ₁_c1 hψ₁_c2 hψ₁_pde hψ₁_ic0 hψ₁_ic1 ht r,
      full_representation_nonlinear hG₂_c hψ₂_c1 hψ₂_c2 hψ₂_pde hψ₂_ic0 hψ₂_ic1 ht r]
    ring
  let Kcone₂ : Set (ℝ × ℝ) := Set.Icc (1 : ℝ) T₀ ×ˢ Set.Icc (-T₀) T₀
  obtain ⟨B₁, hB₁⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hw₁_c.mono fun _ hq ↦ ⟨hq.1.1, trivial⟩ : ContinuousOn w₁ Kcone₂)
  obtain ⟨B₂, hB₂⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hw₂_c.mono fun _ hq ↦ ⟨hq.1.1, trivial⟩ : ContinuousOn w₂ Kcone₂)
  let B : ℝ := max 0 (max B₁ B₂)
  have hB_nn : 0 ≤ B := le_max_left _ _
  let C_s : ℝ := max 1 (T₀ ^ (-nonlinearBeta μ p))
  have hCs_pos : 0 < C_s := lt_of_lt_of_le one_pos (le_max_left _ _)
  let C_G : ℝ := T₀ * C_s * (p * (2 * B ^ (p - 1)))
  have hCG_nn : 0 ≤ C_G := by positivity
  have hG_diff_bd : ∀ s ρ : ℝ, 1 ≤ s → s ≤ T₀ → |ρ| ≤ T₀ - s →
      |nonlinearSource μ p w₁ s ρ - nonlinearSource μ p w₂ s ρ| ≤
        C_G * sSup (coneDerivSup T₀ ψ₁ ψ₂ s) := fun s ρ hs1 hsT hρ ↦ by
    have hρ_T : |ρ| ≤ T₀ := hρ.trans (by linarith)
    have hmem : (s, |ρ|) ∈ Kcone₂ :=
      ⟨⟨hs1, hsT⟩, abs_le.mp (by rw [abs_abs]; exact hρ_T)⟩
    have hw₁_le : |w₁ (s, |ρ|)| ≤ B :=
      (hB₁ (s, |ρ|) hmem).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hw₂_le : |w₂ (s, |ρ|)| ≤ B :=
      (hB₂ (s, |ρ|) hmem).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hs_pow : s ^ (-nonlinearBeta μ p) ≤ C_s := by
      rcases le_or_gt 0 (-nonlinearBeta μ p) with he | he
      · exact (Real.rpow_le_rpow (by linarith) hsT he).trans (le_max_right _ _)
      · exact (Real.rpow_le_one_of_one_le_of_nonpos hs1 he.le).trans (le_max_left _ _)
    have hlip_p := Real.abs_abs_rpow_sub_abs_rpow_le (a := w₁ (s, |ρ|)) (b := w₂ (s, |ρ|)) hp
    have hpow_le : |w₁ (s, |ρ|)| ^ (p - 1) + |w₂ (s, |ρ|)| ^ (p - 1) ≤ 2 * B ^ (p - 1) := by
      have hp1 : 0 ≤ p - 1 := by linarith
      linarith [Real.rpow_le_rpow (abs_nonneg _) hw₁_le hp1,
        Real.rpow_le_rpow (abs_nonneg _) hw₂_le hp1]
    have hwd_le : |w₁ (s, |ρ|) - w₂ (s, |ρ|)| ≤ sSup (coneDerivSup T₀ ψ₁ ψ₂ s) :=
      hadamard_diff_le_sSup hψ₁_c1 hψ₂_c1 hψ₁_rel hψ₂_rel
        (deriv_liouvillePsi_snd_zero hu hs1) (deriv_liouvillePsi_snd_zero hv hs1)
        hs1 (by simpa [abs_abs] using hρ)
    rw [nonlinearSource_def, nonlinearSource_def, show ρ * s ^ (-nonlinearBeta μ p) *
        |w₁ (s, |ρ|)| ^ p - ρ * s ^ (-nonlinearBeta μ p) * |w₂ (s, |ρ|)| ^ p =
        (ρ * s ^ (-nonlinearBeta μ p)) * (|w₁ (s, |ρ|)| ^ p - |w₂ (s, |ρ|)| ^ p) by ring,
      abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
    calc |ρ| * s ^ (-nonlinearBeta μ p) * |(|w₁ (s, |ρ|)| ^ p - |w₂ (s, |ρ|)| ^ p)|
        ≤ (T₀ * C_s) * (p * |w₁ (s, |ρ|) - w₂ (s, |ρ|)| *
            (|w₁ (s, |ρ|)| ^ (p - 1) + |w₂ (s, |ρ|)| ^ (p - 1))) :=
          mul_le_mul (mul_le_mul hρ_T hs_pow (by positivity) (by positivity)) hlip_p
            (abs_nonneg _) (by positivity)
      _ ≤ (T₀ * C_s) * (p * sSup (coneDerivSup T₀ ψ₁ ψ₂ s) * (2 * B ^ (p - 1))) := by
          have hnn2 : 0 ≤ |w₁ (s, |ρ|)| ^ (p - 1) + |w₂ (s, |ρ|)| ^ (p - 1) := by positivity
          have hnn3 : 0 ≤ sSup (coneDerivSup T₀ ψ₁ ψ₂ s) :=
            sSup_coneDerivSup_nonneg hψ₁_c1 hψ₂_c1 hs1 hsT
          have hm1 : p * |w₁ (s, |ρ|) - w₂ (s, |ρ|)| *
                (|w₁ (s, |ρ|)| ^ (p - 1) + |w₂ (s, |ρ|)| ^ (p - 1)) ≤
              p * sSup (coneDerivSup T₀ ψ₁ ψ₂ s) * (2 * B ^ (p - 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hwd_le (by positivity)) hpow_le hnn2
              (mul_nonneg (by positivity) hnn3)
          exact mul_le_mul_of_nonneg_left hm1 (by positivity)
      _ = C_G * sSup (coneDerivSup T₀ ψ₁ ψ₂ s) := by dsimp [C_G]; ring
  obtain ⟨M_K, hMK_nn, hMK⟩ := coneKernelDerivBound μ (T₀ := T₀)
  let c := epdConst (liouvilleLambda μ)
  have hc0 : 0 < c := epdConst_pos _
  let K : ℝ := c * (2 * (4 : ℝ) ^ (liouvilleLambda μ) + 2 * T₀ * M_K) * C_G
  have hK_nn : 0 ≤ K := by positivity
  let δ : ℝ → ℝ := fun τ ↦
    if 0 ≤ τ ∧ τ ≤ T₀ - 1 then sSup (coneDerivSup T₀ ψ₁ ψ₂ (1 + τ)) else 0
  have hδ_bdd : ∀ T > 0, ∃ M, ∀ τ ∈ Set.Ico 0 T, 0 ≤ δ τ ∧ δ τ ≤ M := by
    let Ω : Set (ℝ × ℝ) := Set.Ici (1 : ℝ) ×ˢ Set.univ
    have hΩ_ud : UniqueDiffOn ℝ Ω := (uniqueDiffOn_Ici 1).prod uniqueDiffOn_univ
    have hfd1 := ((hψ₁_c1.fderivWithin hΩ_ud (m := 0) le_rfl).continuousOn).clm_apply
      (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))
    have hfd2 := ((hψ₂_c1.fderivWithin hΩ_ud (m := 0) le_rfl).continuousOn).clm_apply
      (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))
    have hdiff_c : ContinuousOn (fun q : ℝ × ℝ ↦
        deriv (fun y ↦ ψ₁ (q.1, y) - ψ₂ (q.1, y)) q.2) Kcone₂ := by
      refine (hfd1.sub hfd2).mono (fun _ (hq : _ ∈ Kcone₂) ↦ ⟨hq.1.1, trivial⟩) |>.congr
        fun ⟨s, y⟩ ⟨hs, _⟩ ↦ ?_
      have h1 := ((hψ₁_c1.differentiableOn one_ne_zero (s, y) ⟨hs.1, trivial⟩).hasFDerivWithinAt)
      have h2 := ((hψ₂_c1.differentiableOn one_ne_zero (s, y) ⟨hs.1, trivial⟩).hasFDerivWithinAt)
      have hmap : HasDerivWithinAt (fun z : ℝ ↦ (s, z)) ((0 : ℝ), (1 : ℝ)) Set.univ y :=
        (hasDerivWithinAt_const y Set.univ s).prodMk (hasDerivAt_id' y).hasDerivWithinAt
      have hd1 := ((h1.comp_hasDerivWithinAt y hmap fun _ _ ↦ ⟨hs.1, trivial⟩).hasDerivAt
        Filter.univ_mem)
      have hd2 := ((h2.comp_hasDerivWithinAt y hmap fun _ _ ↦ ⟨hs.1, trivial⟩).hasDerivAt
        Filter.univ_mem)
      change deriv (fun y_1 ↦ ψ₁ (s, y_1) - ψ₂ (s, y_1)) y =
        (fderivWithin ℝ ψ₁ Ω (s, y)) (0, 1) - (fderivWithin ℝ ψ₂ Ω (s, y)) (0, 1)
      exact (hd1.fun_sub hd2).deriv
    obtain ⟨M₀, hM₀⟩ :=
      (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hdiff_c.norm
    refine fun _ _ ↦ ⟨max M₀ 0, fun τ ⟨_, _⟩ ↦ ?_⟩
    dsimp only [δ]
    split_ifs with hτ
    · refine ⟨sSup_coneDerivSup_nonneg hψ₁_c1 hψ₂_c1 (by linarith) (by linarith), ?_⟩
      refine csSup_le (coneDerivSup_nonempty ψ₁ ψ₂ (by linarith)) ?_
      rintro _ ⟨q, hq, rfl⟩
      have hmem : (1 + τ, q) ∈ Kcone₂ :=
        ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hq.1], by linarith [hq.2]⟩⟩
      have hbdq := hM₀ (1 + τ, q) hmem
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs] at hbdq
      exact hbdq.trans (le_max_left _ _)
    · exact ⟨le_rfl, le_max_right _ _⟩
  have hδ_step : ∀ τ ≥ 0, ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 τ) →
      (∀ σ ∈ Set.Ioo 0 τ, δ σ ≤ g σ) → δ τ ≤ K * ∫ σ in (0 : ℝ)..τ, g σ := by
    intro τ hτ0 g hg_cont hg_dom
    have hg_nn_Ioo : ∀ σ ∈ Set.Ioo 0 τ, 0 ≤ g σ := fun σ hσ ↦ by
      have h0 : 0 ≤ δ σ := by
        dsimp only [δ]; split_ifs with h
        · exact sSup_coneDerivSup_nonneg hψ₁_c1 hψ₂_c1 (by linarith [hσ.1]) (by linarith [h.2])
        · exact le_rfl
      exact h0.trans (hg_dom σ hσ)
    have hint_g : IntervalIntegrable g volume 0 τ :=
      (Set.uIcc_of_le hτ0 ▸ hg_cont).intervalIntegrable
    have hg_int_nn : 0 ≤ ∫ σ in (0 : ℝ)..τ, g σ := by
      rcases eq_or_lt_of_le hτ0 with rfl | hτ_pos
      · simp
      · refine intervalIntegral.integral_nonneg_of_ae_restrict hτ0 ?_
        have hs0 : (volume.restrict (Set.Icc (0 : ℝ) τ)) ({0} : Set ℝ) = 0 :=
          nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq (by simp))
        have hsτ : (volume.restrict (Set.Icc (0 : ℝ) τ)) ({τ} : Set ℝ) = 0 :=
          nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq (by simp))
        filter_upwards [ae_restrict_mem measurableSet_Icc,
          compl_mem_ae_iff.mpr hs0, compl_mem_ae_iff.mpr hsτ] with σ hσ h0 hτ
        exact hg_nn_Ioo σ ⟨lt_of_le_of_ne hσ.1 (Ne.symm h0), lt_of_le_of_ne hσ.2 hτ⟩
    by_cases hτT : τ ≤ T₀ - 1
    · dsimp only [δ]
      split_ifs with hif
      · refine csSup_le (coneDerivSup_nonempty ψ₁ ψ₂ (by linarith)) ?_
        rintro _ ⟨r, hr, rfl⟩
        let t := 1 + τ
        have ht1 : 1 ≤ t := by dsimp [t]; linarith
        have htT : t ≤ T₀ := by dsimp [t]; linarith
        have hr_bd : |r| ≤ T₀ - t := abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
        have hd1 := psiNonlin_deriv_r_of_continuousOn μ hp0 hw₁_c ht1 r
        have hd2 := psiNonlin_deriv_r_of_continuousOn μ hp0 hw₂_c ht1 r
        let F_s : ℝ → ℝ := fun s ↦
          (4 : ℝ) ^ (liouvilleLambda μ) *
              ((nonlinearSource μ p w₁ s (t - s + r) - nonlinearSource μ p w₂ s (t - s + r)) +
                (nonlinearSource μ p w₁ s (t - s - r) - nonlinearSource μ p w₂ s (t - s - r))) +
            ∫ ρ in (r - (t - s))..(r + (t - s)),
              deriv (fun y ↦ epdKernel (liouvilleLambda μ) t s y) (r - ρ) *
                (nonlinearSource μ p w₁ s ρ - nonlinearSource μ p w₂ s ρ)
        have hder_eq : deriv (fun y ↦ ψ₁ (t, y) - ψ₂ (t, y)) r = c * ∫ s in (1 : ℝ)..t, F_s s := by
          have hsub : deriv (fun y ↦ ψ₁ (t, y) - ψ₂ (t, y)) r =
              deriv (fun y ↦ psiNonlin μ p w₁ t y) r -
                deriv (fun y ↦ psiNonlin μ p w₂ t y) r := by
            have hd_nl := (hd1.fun_sub hd2).congr_of_eventuallyEq
              (Eventually.of_forall fun y ↦ hrep_diff t y ht1)
            rw [hd_nl.deriv, hd1.deriv, hd2.deriv]
          rw [hsub, hd1.deriv, hd2.deriv, ← mul_sub]
          have hint₁ := (Set.uIcc_of_le ht1 ▸
            innerDerivIntegral_continuousOn (liouvilleLambda μ) hG₁_c ht1 r).intervalIntegrable
              (μ := volume)
          have hint₂ := (Set.uIcc_of_le ht1 ▸
            innerDerivIntegral_continuousOn (liouvilleLambda μ) hG₂_c ht1 r).intervalIntegrable
              (μ := volume)
          rw [← intervalIntegral.integral_sub hint₁ hint₂]
          congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [Set.uIcc_of_le ht1] at hs
          have hint_in : ∀ (G : ℝ → ℝ → ℝ),
              ContinuousOn (Function.uncurry G) (Set.Ici (1 : ℝ) ×ˢ Set.univ) →
              IntervalIntegrable
                (fun ρ ↦ deriv (fun y ↦ epdKernel (liouvilleLambda μ) t s y) (r - ρ) * G s ρ)
                volume (r - (t - s)) (r + (t - s)) := fun G hG ↦ by
            let a := r - (t - s); let b := r + (t - s)
            have hab : a ≤ b := by dsimp [a, b]; linarith [hs.2]
            have hm : MapsTo (fun ρ : ℝ ↦ (t, (s, r - ρ))) (Set.Icc a b)
                { q | 0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2 ^ 2 < q.1 ^ 2 + q.2.1 ^ 2 } :=
              fun ρ hρ ↦ by
                have hsq : (r - ρ) ^ 2 ≤ (t - s) ^ 2 := by
                  have : |r - ρ| ≤ t - s := abs_le.mpr ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
                  rw [← sq_abs (r - ρ)]; gcongr
                exact ⟨by linarith, by linarith [hs.1], by
                  change (r - ρ) ^ 2 < t ^ 2 + s ^ 2; nlinarith [hs.1]⟩
            have hc := ((epdKernel_deriv_snd_continuousOn (liouvilleLambda μ)).comp
              (by fun_prop : Continuous fun ρ : ℝ ↦ (t, (s, r - ρ))).continuousOn hm).mul
              (hG.comp (by fun_prop : Continuous fun ρ : ℝ ↦ (s, ρ)).continuousOn
                fun _ _ ↦ ⟨hs.1, trivial⟩)
            exact (Set.uIcc_of_le hab ▸ hc).intervalIntegrable
          have hsub_int := intervalIntegral.integral_sub (hint_in _ hG₁_c) (hint_in _ hG₂_c)
          simp_rw [← mul_sub] at hsub_int
          dsimp only [F_s]; rw [hsub_int]; ring
        have hFs_cont : ContinuousOn F_s (Set.Icc 1 t) :=
          ((innerDerivIntegral_continuousOn (liouvilleLambda μ) hG₁_c ht1 r).sub
            (innerDerivIntegral_continuousOn (liouvilleLambda μ) hG₂_c ht1 r)).congr fun s hs ↦ by
            have hint_in : ∀ (G : ℝ → ℝ → ℝ),
                ContinuousOn (Function.uncurry G) (Set.Ici (1 : ℝ) ×ˢ Set.univ) →
                IntervalIntegrable
                  (fun ρ ↦ deriv (fun y ↦ epdKernel (liouvilleLambda μ) t s y) (r - ρ) * G s ρ)
                  volume (r - (t - s)) (r + (t - s)) := fun G hG ↦ by
              let a := r - (t - s); let b := r + (t - s)
              have hab : a ≤ b := by dsimp [a, b]; linarith [hs.2]
              have hm : MapsTo (fun ρ : ℝ ↦ (t, (s, r - ρ))) (Set.Icc a b)
                  { q | 0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2 ^ 2 < q.1 ^ 2 + q.2.1 ^ 2 } :=
                fun ρ hρ ↦ by
                  have hsq : (r - ρ) ^ 2 ≤ (t - s) ^ 2 := by
                    have : |r - ρ| ≤ t - s := abs_le.mpr ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
                    rw [← sq_abs (r - ρ)]; gcongr
                  exact ⟨by linarith, by linarith [hs.1], by
                    change (r - ρ) ^ 2 < t ^ 2 + s ^ 2; nlinarith [hs.1]⟩
              have hc := ((epdKernel_deriv_snd_continuousOn (liouvilleLambda μ)).comp
                (by fun_prop : Continuous fun ρ : ℝ ↦ (t, (s, r - ρ))).continuousOn hm).mul
                (hG.comp (by fun_prop : Continuous fun ρ : ℝ ↦ (s, ρ)).continuousOn
                  fun _ _ ↦ ⟨hs.1, trivial⟩)
              exact (Set.uIcc_of_le hab ▸ hc).intervalIntegrable
            dsimp only [Pi.sub_apply, F_s]
            have hsub_int := intervalIntegral.integral_sub (hint_in _ hG₁_c) (hint_in _ hG₂_c)
            simp_rw [← mul_sub] at hsub_int
            rw [hsub_int]; ring
        have hF_bd : ∀ s ∈ Set.Icc (1 : ℝ) t,
            |F_s s| ≤ (2 * (4 : ℝ) ^ (liouvilleLambda μ) + 2 * T₀ * M_K) * C_G *
              sSup (coneDerivSup T₀ ψ₁ ψ₂ s) := fun s hs ↦ by
          have hs1 : 1 ≤ s := hs.1
          have hst : s ≤ t := hs.2
          have hsT : s ≤ T₀ := hst.trans htT
          have hp_arg : |t - s + r| ≤ T₀ - s := abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
          have hm_arg : |t - s - r| ≤ T₀ - s := abs_le.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩
          have hp_bd := hG_diff_bd s (t - s + r) hs1 hsT hp_arg
          have hm_bd := hG_diff_bd s (t - s - r) hs1 hsT hm_arg
          have h4nn : 0 ≤ (4 : ℝ) ^ (liouvilleLambda μ) := by positivity
          have ht1_bd : |(4 : ℝ) ^ (liouvilleLambda μ) *
              ((nonlinearSource μ p w₁ s (t - s + r) - nonlinearSource μ p w₂ s (t - s + r)) +
                (nonlinearSource μ p w₁ s (t - s - r) - nonlinearSource μ p w₂ s (t - s - r)))| ≤
              2 * (4 : ℝ) ^ (liouvilleLambda μ) * C_G * sSup (coneDerivSup T₀ ψ₁ ψ₂ s) := by
            rw [abs_mul, abs_of_nonneg h4nn]
            calc (4 : ℝ) ^ (liouvilleLambda μ) *
                  |(nonlinearSource μ p w₁ s (t - s + r) - nonlinearSource μ p w₂ s (t - s + r)) +
                    (nonlinearSource μ p w₁ s (t - s - r) - nonlinearSource μ p w₂ s (t - s - r))|
                ≤ (4 : ℝ) ^ (liouvilleLambda μ) *
                    (|nonlinearSource μ p w₁ s (t - s + r) - nonlinearSource μ p w₂ s (t - s + r)| +
                      |nonlinearSource μ p w₁ s (t - s - r) -
                        nonlinearSource μ p w₂ s (t - s - r)|) :=
                  mul_le_mul_of_nonneg_left (abs_add_le _ _) h4nn
              _ ≤ (4 : ℝ) ^ (liouvilleLambda μ) *
                    (C_G * sSup (coneDerivSup T₀ ψ₁ ψ₂ s) + C_G * sSup (coneDerivSup T₀ ψ₁ ψ₂ s)) :=
                  mul_le_mul_of_nonneg_left (add_le_add hp_bd hm_bd) h4nn
              _ = 2 * (4 : ℝ) ^ (liouvilleLambda μ) * C_G *
                    sSup (coneDerivSup T₀ ψ₁ ψ₂ s) := by ring
          have ht2_bd : |∫ ρ in (r - (t - s))..(r + (t - s)),
                deriv (fun y ↦ epdKernel (liouvilleLambda μ) t s y) (r - ρ) *
                  (nonlinearSource μ p w₁ s ρ - nonlinearSource μ p w₂ s ρ)| ≤
              2 * T₀ * M_K * C_G * sSup (coneDerivSup T₀ ψ₁ ψ₂ s) := by
            have hpt : ∀ ρ ∈ Set.uIoc (r - (t - s)) (r + (t - s)),
                ‖deriv (fun y ↦ epdKernel (liouvilleLambda μ) t s y) (r - ρ) *
                  (nonlinearSource μ p w₁ s ρ - nonlinearSource μ p w₂ s ρ)‖ ≤
                  M_K * (C_G * sSup (coneDerivSup T₀ ψ₁ ψ₂ s)) := fun ρ hρ ↦ by
              rw [Set.uIoc_of_le (by linarith)] at hρ
              have hσ : |r - ρ| ≤ t - s := abs_le.mpr ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
              have hρ_bd : |ρ| ≤ T₀ - s := by
                have : |ρ| ≤ |r| + |r - ρ| := by
                  calc |ρ| = |r - (r - ρ)| := by ring_nf
                    _ ≤ |r| + |r - ρ| := abs_sub _ _
                linarith [hr_bd]
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul (hMK t s (r - ρ) hs1 hst htT hσ)
                (hG_diff_bd s ρ hs1 hsT hρ_bd) (abs_nonneg _) hMK_nn
            have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
            rw [Real.norm_eq_abs, show r + (t - s) - (r - (t - s)) = 2 * (t - s) by ring,
              abs_of_nonneg (a := 2 * (t - s)) (by linarith)] at hle
            have hlen : 2 * (t - s) ≤ 2 * T₀ := by linarith [hs1, htT]
            have hs_nn : 0 ≤ M_K * (C_G * sSup (coneDerivSup T₀ ψ₁ ψ₂ s)) :=
              mul_nonneg hMK_nn (mul_nonneg hCG_nn
                (sSup_coneDerivSup_nonneg hψ₁_c1 hψ₂_c1 hs1 hsT))
            calc |∫ ρ in (r - (t - s))..(r + (t - s)),
                    deriv (fun y ↦ epdKernel (liouvilleLambda μ) t s y) (r - ρ) *
                      (nonlinearSource μ p w₁ s ρ - nonlinearSource μ p w₂ s ρ)|
                ≤ M_K * (C_G * sSup (coneDerivSup T₀ ψ₁ ψ₂ s)) * (2 * (t - s)) := hle
              _ ≤ M_K * (C_G * sSup (coneDerivSup T₀ ψ₁ ψ₂ s)) * (2 * T₀) :=
                  mul_le_mul_of_nonneg_left hlen hs_nn
              _ = 2 * T₀ * M_K * C_G * sSup (coneDerivSup T₀ ψ₁ ψ₂ s) := by ring
          have hF_tri := (abs_add_le _ _).trans (add_le_add ht1_bd ht2_bd)
          exact hF_tri.trans_eq (by ring)
        let C_int := c * (2 * (4 : ℝ) ^ (liouvilleLambda μ) + 2 * T₀ * M_K) * C_G
        have hK_eq : K = C_int := rfl
        have hsub_bd : |deriv (fun y ↦ ψ₁ (t, y) - ψ₂ (t, y)) r| ≤
            K * ∫ σ in (0 : ℝ)..τ, g σ := by
          rcases eq_or_lt_of_le hτ0 with rfl | hτ_pos
          · rw [hder_eq]; simp [t]
          · have hint_F : IntervalIntegrable F_s volume 1 t :=
              (Set.uIcc_of_le ht1 ▸ hFs_cont).intervalIntegrable
            have hint_shift : IntervalIntegrable (fun s ↦ C_int / c * g (s - 1)) volume 1 t := by
              have hc_g : ContinuousOn (fun s ↦ C_int / c * g (s - 1)) (Set.Icc 1 t) :=
                continuousOn_const.mul
                  (hg_cont.comp (continuous_id.sub continuous_const).continuousOn
                    fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
              exact (Set.uIcc_of_le ht1 ▸ hc_g).intervalIntegrable
            have hshift_eq : (∫ s in (1 : ℝ)..t, C_int / c * g (s - 1)) =
                C_int / c * ∫ σ in (0 : ℝ)..τ, g σ := by
              rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right
                (fun σ ↦ g σ) (1 : ℝ)]
              simp [t]
            have hnorm_le : |∫ s in (1 : ℝ)..t, F_s s| ≤
                ∫ s in (1 : ℝ)..t, C_int / c * g (s - 1) := by
              refine (intervalIntegral.abs_integral_le_integral_abs ht1).trans ?_
              refine intervalIntegral.integral_mono_ae_restrict ht1 hint_F.abs hint_shift ?_
              have hs1_z : (volume.restrict (Set.Icc (1 : ℝ) t)) ({1} : Set ℝ) = 0 :=
                nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq (by simp))
              have hst_z : (volume.restrict (Set.Icc (1 : ℝ) t)) ({t} : Set ℝ) = 0 :=
                nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq (by simp))
              filter_upwards [ae_restrict_mem measurableSet_Icc,
                compl_mem_ae_iff.mpr hs1_z, compl_mem_ae_iff.mpr hst_z] with s hs h1 hte
              have hs_Ioo : s ∈ Set.Ioo (1 : ℝ) t :=
                ⟨lt_of_le_of_ne hs.1 (Ne.symm h1), lt_of_le_of_ne hs.2 hte⟩
              have hFb := hF_bd s hs
              have hdom_s : sSup (coneDerivSup T₀ ψ₁ ψ₂ s) ≤ g (s - 1) := by
                have hσ_mem : s - 1 ∈ Set.Ioo 0 τ :=
                  ⟨by linarith [hs_Ioo.1], by dsimp [t] at hs_Ioo; linarith [hs_Ioo.2]⟩
                have hle_T : s - 1 ≤ T₀ - 1 := by linarith [hs.2, htT]
                have hδ_s : δ (s - 1) = sSup (coneDerivSup T₀ ψ₁ ψ₂ s) := by
                  dsimp only [δ]
                  split_ifs with hif_s
                  · rw [show 1 + (s - 1) = s by ring]
                  · exact absurd ⟨hσ_mem.1.le, hle_T⟩ hif_s
                exact hδ_s ▸ hg_dom (s - 1) hσ_mem
              have hc_div : (2 * (4 : ℝ) ^ (liouvilleLambda μ) + 2 * T₀ * M_K) * C_G =
                  C_int / c := by
                dsimp only [C_int]; field_simp [hc0.ne']
              have hCnn : 0 ≤ C_int / c := by
                rw [← hc_div]; positivity
              calc |F_s s| ≤ C_int / c * sSup (coneDerivSup T₀ ψ₁ ψ₂ s) := by rwa [← hc_div]
                _ ≤ C_int / c * g (s - 1) := mul_le_mul_of_nonneg_left hdom_s hCnn
            rw [hder_eq, abs_mul, abs_of_pos hc0]
            calc c * |∫ s in (1 : ℝ)..t, F_s s|
                ≤ c * ∫ s in (1 : ℝ)..t, C_int / c * g (s - 1) :=
                    mul_le_mul_of_nonneg_left hnorm_le hc0.le
              _ = K * ∫ σ in (0 : ℝ)..τ, g σ := by
                  rw [hshift_eq, hK_eq]; field_simp [hc0.ne']
        exact hsub_bd
      · exact absurd ⟨hτ0, hτT⟩ hif
    · dsimp only [δ]
      split_ifs with hif
      · exact absurd hif.2 hτT
      · exact mul_nonneg hK_nn hg_int_nn
  have hδ_zero : ∀ τ ≥ 0, δ τ = 0 :=
    MeasureTheory.eq_zero_of_volterra_poly_bound_Ici hδ_bdd hδ_step
  have ht₀_sub : t₀ - 1 ≥ 0 := by linarith
  have ht₀_T : t₀ - 1 ≤ T₀ - 1 := by dsimp [T₀]; linarith [norm_nonneg x₀]
  have hsup_zero : sSup (coneDerivSup T₀ ψ₁ ψ₂ t₀) = 0 := by
    have h := hδ_zero (t₀ - 1) ht₀_sub
    dsimp only [δ] at h
    split_ifs at h with hif
    · rwa [show 1 + (t₀ - 1) = t₀ by ring] at h
    · exact absurd ⟨ht₀_sub, ht₀_T⟩ hif
  have hw_eq_slice : w₁ (t₀, ‖x₀‖) = w₂ (t₀, ‖x₀‖) := by
    have hbd := hadamard_diff_le_sSup hψ₁_c1 hψ₂_c1 hψ₁_rel hψ₂_rel
      (deriv_liouvillePsi_snd_zero hu ht₀) (deriv_liouvillePsi_snd_zero hv ht₀)
      ht₀ (by rw [abs_of_nonneg (norm_nonneg x₀)]; change ‖x₀‖ ≤ (t₀ + ‖x₀‖ + 1) - t₀; linarith)
    rw [hsup_zero] at hbd
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hbd)
  have ht₀_pos : 0 < t₀ := by linarith
  have hu_eq : u (t₀, x₀) = t₀ ^ (-μ / 2) * w₁ (t₀, ‖x₀‖) := by
    dsimp only [w₁]; rw [liouvilleW_def]
    have hrad : radialSlice (fun x ↦ u (t₀, x)) ‖x₀‖ = u (t₀, x₀) :=
      radialSlice_norm_of_isRadial
        ((isRadialSpacetime_def u).mp ((isEPDSol_def _ _ _ _ _ u).mp hu).2.2.1 t₀) x₀
    rw [hrad, ← mul_assoc, ← Real.rpow_add ht₀_pos, show -μ / 2 + μ / 2 = 0 by ring,
      Real.rpow_zero, one_mul]
  have hv_eq : v (t₀, x₀) = t₀ ^ (-μ / 2) * w₂ (t₀, ‖x₀‖) := by
    dsimp only [w₂]; rw [liouvilleW_def]
    have hrad : radialSlice (fun x ↦ v (t₀, x)) ‖x₀‖ = v (t₀, x₀) :=
      radialSlice_norm_of_isRadial
        ((isRadialSpacetime_def v).mp ((isEPDSol_def _ _ _ _ _ v).mp hv).2.2.1 t₀) x₀
    rw [hrad, ← mul_assoc, ← Real.rpow_add ht₀_pos, show -μ / 2 + μ / 2 = 0 by ring,
      Real.rpow_zero, one_mul]
  rw [hu_eq, hv_eq, hw_eq_slice]

end Uniqueness

/-! ### 4. Main Theorem (`thm:main`) and Nonzero Intended-Domain Witness (§1, §5) -/

section MainTheorem

/-- **Theorem 1.1**: For `14 / 5 ≤ μ < 3` and `5 / 3 < p ≤ 1 + 2 / μ`,
assuming smooth radially symmetric compactly supported initial data `(u₀, u₁)` with support
contained in `closedBall 0 1`, there exists `ε₀ > 0` such that for all `0 < ε ≤ ε₀`, the 3D
semilinear Euler–Poisson–Darboux Cauchy problem `\eqref{qq:1}` admits a unique global radial
classical solution `u ∈ C([1, ∞) × ℝ³) ∩ C²([1, ∞) × (ℝ³ \ {0}))` on `[1, ∞) × ℝ³`. -/
theorem global_small_data_radial_solution {μ p : ℝ}
    {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hμ_lo : 14 / 5 ≤ μ) (hμ_hi : μ < 3) (hp_lo : 5 / 3 < p) (hp_hi : p ≤ 1 + 2 / μ)
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁)
    (hu₀r : Function.IsRadial u₀) (hu₁r : Function.IsRadial u₁)
    (hu₀s : tsupport u₀ ⊆ Metric.closedBall 0 1)
    (hu₁s : tsupport u₁ ⊆ Metric.closedBall 0 1) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioc 0 ε₀,
      ∃ u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ,
        IsEPDSol u₀ u₁ μ p ε u ∧
        (∀ v : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ,
          IsEPDSol u₀ u₁ μ p ε v → Set.EqOn v u (Set.Ici (1 : ℝ) ×ˢ Set.univ)) := by
  obtain ⟨κ, hκ, hκ₀, _, hκ₁⟩ := exists_admissible_kappa hμ_lo hμ_hi hp_lo hp_hi
  have hκ_lt : κ < 2 - liouvilleLambda μ := by linarith
  obtain ⟨M, _, ε₀, hε₀, hfix⟩ := existsUnique_fixedPtOpSpace hμ_lo hμ_hi hp_lo hp_hi
    hκ hκ₀ hκ_lt hu₀ hu₁ hu₀r hu₁r hu₀s hu₁s
  have hp : 1 < p := by linarith
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  obtain ⟨w, ⟨_, hw_fix⟩, _⟩ := hfix ε hε
  let u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ := fun q ↦ q.1 ^ (-μ / 2) * w (q.1, ‖q.2‖)
  have hu_sol : IsEPDSol u₀ u₁ μ p ε u :=
    isEPDSol_of_fixedPt ε hμ_lo hμ_hi hp_lo hp_hi hκ hκ₀ hκ_lt
      hu₀ hu₁ hu₀r hu₁r hu₀s hu₁s hw_fix
  exact ⟨u, hu_sol, fun v hv ↦
    epdSol_unique_on_Ici hp (hu₀.of_le (by simp)) hu₁.continuous hv hu_sol⟩

/-- Concrete nonzero smooth compactly supported intended-domain witness verifying joint
satisfiability of `global_small_data_radial_solution` at `μ = 14 / 5`, `p = 71 / 42`,
`u₀(x) = Real.smoothTransition (1 - 4 ‖x‖²)`, `u₁ = 0`. -/
theorem global_small_data_radial_solution_witness :
    let μ : ℝ := 14 / 5
    let p : ℝ := 71 / 42
    let u₀ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ Real.smoothTransition (1 - 4 * ‖x‖ ^ 2)
    let u₁ : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 0
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioc 0 ε₀,
      ∃ u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ,
        u (1, 0) ≠ 0 ∧
        IsEPDSol u₀ u₁ μ p ε u ∧
        (∀ v : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ,
          IsEPDSol u₀ u₁ μ p ε v → Set.EqOn v u (Set.Ici (1 : ℝ) ×ˢ Set.univ)) := by
  intro μ p u₀ u₁
  have hμ_lo : 14 / 5 ≤ μ := le_rfl
  have hμ_hi : μ < 3 := by dsimp [μ]; norm_num
  have hp_lo : 5 / 3 < p := by dsimp [p]; norm_num
  have hp_hi : p ≤ 1 + 2 / μ := by dsimp [μ, p]; norm_num
  have hnorm2 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2) :=
    contDiff_norm_sq ℝ
  have hu₀ : ContDiff ℝ ∞ u₀ :=
    ((Real.smoothTransition.contDiff (n := ⊤)).of_le (by simp)).comp
      (contDiff_const.sub (contDiff_const.mul hnorm2))
  have hu₁ : ContDiff ℝ ∞ u₁ := contDiff_const
  have hu₀r : Function.IsRadial u₀ := by
    rw [Function.isRadial_def]
    intro x y hxy
    dsimp [u₀]; rw [hxy]
  have hu₁r : Function.IsRadial u₁ := by
    rw [Function.isRadial_def]
    intro _ _ _
    rfl
  have hu₀s : tsupport u₀ ⊆ Metric.closedBall 0 1 := by
    refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt
    push Not at hlt
    have hnonpos : 1 - 4 * ‖x‖ ^ 2 ≤ 0 := by nlinarith
    exact hx (Real.smoothTransition.zero_of_nonpos hnonpos)
  have hu₁s : tsupport u₁ ⊆ Metric.closedBall 0 1 := by
    have h : u₁ = 0 := rfl
    rw [h, tsupport_zero]; exact Set.empty_subset _
  obtain ⟨ε₀, hε₀, hsol⟩ := global_small_data_radial_solution
    hμ_lo hμ_hi hp_lo hp_hi hu₀ hu₁ hu₀r hu₁r hu₀s hu₁s
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  obtain ⟨u, hu_sol, hu_uniq⟩ := hsol ε hε
  refine ⟨u, ?_, hu_sol, hu_uniq⟩
  have hval : u (1, 0) = ε * u₀ 0 := ((isEPDSol_def _ _ _ _ _ u).mp hu_sol).2.2.2.2.1 0
  have hu₀0 : u₀ 0 = 1 := by
    change Real.smoothTransition (1 - 4 * ‖(0 : EuclideanSpace ℝ (Fin 3))‖ ^ 2) = 1
    simp [Real.smoothTransition.one_of_one_le le_rfl]
  rw [hval, hu₀0, mul_one]
  exact hε.1.ne'

end MainTheorem

end Papers.arxiv_2608_29258

end
