module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Regina S. Burachik, C. Yalçın Kaya,
   Xuemei Liu, "A Primal--Dual Penalty Algorithm and Optimal Control of the Double Integrator",
   arXiv:2606.06756, https://arxiv.org/abs/2606.06756. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06756.Problem
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke

import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Generalized Derivatives, Riesz Derivatives, and Lagrangian Minimizers (Lemma 3.1)

Formalization of Section 2.4 (sign function, generalized derivative of `|t|`, and Clarke
composition rule for `|η(u)|`), Appendix Remark A.1 (Fréchet derivative via Riesz
representation), Appendix Lemma A.1 (Fréchet derivatives of `Λ₁`, `Λ₂`, `h₁`, `h₂`, and `φ`),
and Section 3 Lemma 3.1 (subdifferential characterization and unique affine minimizer of the
penalty Lagrangian `L(·, c)`) from:
Regina S. Burachik, C. Yalçın Kaya, and Xuemei Liu,
*A Primal--Dual Penalty Algorithm and Optimal Control of the Double Integrator*,
`arXiv:2606.06756`.

## Main declarations

* `signFun`, `absSubdiff`, `clarkeGradSubdiff_abs_eq`, `clarkeGradSubdiff_abs_comp_of_pos`,
  `clarkeGradSubdiff_abs_comp_of_neg`, `clarkeGradSubdiff_abs_comp_of_eq_zero`,
  `clarkeGradSubdiff_abs_comp_eq`: sign function, Clarke subdifferential of `|t|`, and
  generalized gradient composition rule for `|η(u)|`.
* `remHilbert_riesz_deriv`, `remHilbert_clarkeGradSubdiff`, `diLambda1CLM`, `diLambda2CLM`,
  `hasStrictFDerivAt_diLambda1`, `hasStrictFDerivAt_diLambda2`, `hasStrictFDerivAt_diH1`,
  `hasStrictFDerivAt_diH2`, `hasStrictFDerivAt_diPhi`: Hilbert-space Riesz derivative and
  strict Fréchet derivatives for Problem (P1).
* `IsSubgradAlpha`, `mem_clarkeGradSubdiff_diLagrangian_iff`,
  `mem_clarkeGradSubdiff_diLagrangian_of_isSubgradAlpha`, `strongConvexOn_diLagrangian`,
  `strictConvexOn_diLagrangian`, `existsUnique_isMinOn_diLagrangian`, `diMinimizer`,
  `diMinimizer_isMinOn`, `eq_diMinimizer_of_isMinOn`, `diLagrangian_quadratic_growth`,
  `diMinimizer_mem_penaltyMinSet`, `diDualFun_eq_diLagrangian_diMinimizer`,
  `exists_isSubgradAlpha_diMinimizer_eq`, `eq_diMinimizer_iff_exists_isSubgradAlpha`:
  Lemma 3.1(i)-(ii), unique minimizer existence, quadratic growth, and characterization.

## Source correspondence

* Section 2.4, Eqns. \eqref{eq:abs}--\eqref{eq:comp} (`PDP_DI.tex`):
  `signFun`, `absSubdiff`, `clarkeGradSubdiff_abs_eq`, `clarkeGradSubdiff_abs_comp_of_pos`,
  `clarkeGradSubdiff_abs_comp_of_neg`, `clarkeGradSubdiff_abs_comp_of_eq_zero`,
  `clarkeGradSubdiff_abs_comp_eq`.
* Appendix Remark A.1 and Lemma A.1:
  `remHilbert_riesz_deriv`, `remHilbert_clarkeGradSubdiff`, `diLambda1CLM`, `diLambda2CLM`,
  `hasStrictFDerivAt_diLambda1`, `hasStrictFDerivAt_diLambda2`, `hasStrictFDerivAt_diH1`,
  `hasStrictFDerivAt_diH2`, `hasStrictFDerivAt_diPhi`.
* Section 3 Lemma 3.1,
  Eqns. \eqref{minimizerLagrnCarUnconstr}--\eqref{eq:minimizernCarUnconstr}:
  `IsSubgradAlpha`, `mem_clarkeGradSubdiff_diLagrangian_iff`,
  `mem_clarkeGradSubdiff_diLagrangian_of_isSubgradAlpha`, `strongConvexOn_diLagrangian`,
  `strictConvexOn_diLagrangian`, `existsUnique_isMinOn_diLagrangian`, `diMinimizer`,
  `diMinimizer_isMinOn`, `eq_diMinimizer_of_isMinOn`, `diLagrangian_quadratic_growth`,
  `diMinimizer_mem_penaltyMinSet`, `diDualFun_eq_diLagrangian_diMinimizer`,
  `exists_isSubgradAlpha_diMinimizer_eq`, `eq_diMinimizer_iff_exists_isSubgradAlpha`.

## Formalization Notes

None in this module (compiled under standard Lean axioms).
-/

@[expose] public section

noncomputable section

open Filter Set PaperLib
open scoped Topology InnerProductSpace Pointwise

namespace Papers.arxiv_2606_06756

private lemma ereal_le_limsup_of_eventually {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {a : EReal} (h : ∀ᶠ x in l, a ≤ u x) : a ≤ Filter.limsup u l := by
  refine le_of_eq_of_le (Filter.limsup_const (f := l) a).symm ?_
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hb ↦ (h.and hb).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma ereal_limsup_le_of_eventually {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {b : EReal} (h : ∀ᶠ x in l, u x ≤ b) : Filter.limsup u l ≤ b := by
  refine le_of_le_of_eq ?_ (Filter.limsup_const (f := l) b)
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma limsup_comp_le {α β : Type*} {l : Filter α} {l' : Filter β} {Φ : α → β}
    (hΦ : Tendsto Φ l l') (g : β → EReal) :
    Filter.limsup (fun x ↦ g (Φ x)) l ≤ Filter.limsup g l' := by
  rw [Filter.limsup_eq, Filter.limsup_eq]; exact sInf_le_sInf fun _ ha ↦ hΦ.eventually ha

private lemma ereal_le_of_forall_pos_sub {z : EReal} {r : ℝ}
    (h : ∀ ε > (0 : ℝ), ((r - ε : ℝ) : EReal) ≤ z) : (r : EReal) ≤ z := by
  induction z with
  | bot => exact False.elim (EReal.coe_ne_bot _ (le_bot_iff.1 (h 1 zero_lt_one)))
  | top => exact le_top
  | coe s =>
    rw [EReal.coe_le_coe_iff]
    exact le_of_forall_pos_le_add fun ε hε ↦ by linarith [EReal.coe_le_coe_iff.1 (h ε hε)]

private lemma ereal_le_of_forall_pos_add {z : EReal} {r : ℝ}
    (h : ∀ ε > (0 : ℝ), z ≤ ((r + ε : ℝ) : EReal)) : z ≤ (r : EReal) := by
  induction z with
  | bot => exact bot_le
  | top => exact False.elim (EReal.coe_ne_top _ (top_le_iff.1 (h 1 zero_lt_one)))
  | coe s =>
    rw [EReal.coe_le_coe_iff]
    exact le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.1 (h ε hε)

/-! ### 1. Sign function and generalized derivative of `|η(u)|` -/

/-- Sign function on `ℝ`, returning `1` for positive, `-1` for negative, and `0` at `0`. -/
def signFun (a : ℝ) : ℝ := if 0 < a then 1 else if a < 0 then -1 else 0

/-- Definitional formula for `signFun`. -/
theorem signFun_def (a : ℝ) :
    signFun a = if 0 < a then 1 else if a < 0 then -1 else 0 := rfl

/-- Evaluation of `signFun` on positive reals. -/
@[simp, grind =] theorem signFun_of_pos {a : ℝ} (ha : 0 < a) : signFun a = 1 := by
  simp [signFun_def, ha]

/-- Evaluation of `signFun` on negative reals. -/
@[simp, grind =] theorem signFun_of_neg {a : ℝ} (ha : a < 0) : signFun a = -1 := by
  simp [signFun_def, ha, ha.not_gt]

/-- Evaluation of `signFun` at zero. -/
@[simp, grind =] theorem signFun_zero : signFun 0 = 0 := by simp [signFun_def]

/-- For nonzero `a : ℝ`, `signFun a` is nonzero. -/
theorem signFun_ne_zero {a : ℝ} (ha : a ≠ 0) : signFun a ≠ 0 := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · rw [signFun_of_neg h]; norm_num
  · exact absurd rfl ha
  · rw [signFun_of_pos h]; norm_num

/-- Characterization of when `signFun a ≠ 0`. -/
theorem signFun_ne_zero_iff {a : ℝ} : signFun a ≠ 0 ↔ a ≠ 0 :=
  ⟨fun h ha ↦ h (ha ▸ signFun_zero), signFun_ne_zero⟩

/-- Every value of `signFun` lies in `[-1, 1]`. -/
theorem signFun_mem_Icc (a : ℝ) : signFun a ∈ Set.Icc (-1 : ℝ) 1 := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · rw [signFun_of_neg h]; exact ⟨le_rfl, by norm_num⟩
  · rw [signFun_zero]; norm_num
  · rw [signFun_of_pos h]; exact ⟨by norm_num, le_rfl⟩

/-- Representation `|a| = a * signFun a`. -/
theorem abs_eq_mul_signFun (a : ℝ) : |a| = a * signFun a := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · rw [abs_of_neg h, signFun_of_neg h]; ring
  · simp
  · rw [abs_of_pos h, signFun_of_pos h]; ring

/-- Clarke generalized derivative set `\partial |t|` from \eqref{eq:abs}. -/
def absSubdiff (t : ℝ) : Set ℝ :=
  if 0 < t then {1} else if t < 0 then {-1} else Set.Icc (-1 : ℝ) 1

/-- Definitional formula for `absSubdiff`. -/
theorem absSubdiff_def (t : ℝ) :
    absSubdiff t = if 0 < t then {1} else if t < 0 then {-1} else Set.Icc (-1 : ℝ) 1 := rfl

/-- Evaluation of `absSubdiff` on positive reals. -/
@[simp, grind =] theorem absSubdiff_of_pos {t : ℝ} (ht : 0 < t) : absSubdiff t = {1} := by
  simp [absSubdiff_def, ht]

/-- Evaluation of `absSubdiff` on negative reals. -/
@[simp, grind =] theorem absSubdiff_of_neg {t : ℝ} (ht : t < 0) : absSubdiff t = {-1} := by
  simp [absSubdiff_def, ht, ht.not_gt]

/-- Evaluation of `absSubdiff` at zero. -/
@[simp, grind =] theorem absSubdiff_zero : absSubdiff 0 = Set.Icc (-1 : ℝ) 1 := by
  simp [absSubdiff_def]

/-- Membership characterization for `absSubdiff t` matching \eqref{eq:abs} and \eqref{eq:alfa}. -/
theorem mem_absSubdiff_iff {t α : ℝ} :
    α ∈ absSubdiff t ↔ α ∈ Set.Icc (-1 : ℝ) 1 ∧ (t ≠ 0 → α = signFun t) := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [absSubdiff_of_neg ht, Set.mem_singleton_iff, signFun_of_neg ht]
    exact ⟨fun h ↦ ⟨by subst h; norm_num, fun _ ↦ h⟩, fun h ↦ h.2 ht.ne⟩
  · rw [absSubdiff_zero]; exact ⟨fun h ↦ ⟨h, fun h0 ↦ absurd rfl h0⟩, fun h ↦ h.1⟩
  · rw [absSubdiff_of_pos ht, Set.mem_singleton_iff, signFun_of_pos ht]
    exact ⟨fun h ↦ ⟨by subst h; norm_num, fun _ ↦ h⟩, fun h ↦ h.2 ht.ne'⟩

private lemma innerSL_real_one : innerSL ℝ (1 : ℝ) = ContinuousLinearMap.id ℝ ℝ := by
  ext; simp [innerSL_apply_apply]

section HilbertComposition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Composition rule \eqref{eq:comp}, positive branch:
`0 < η u → clarkeGradSubdiff (|η ·|) u = {g}`. -/
theorem clarkeGradSubdiff_abs_comp_of_pos {η : H → ℝ} {g u : H}
    (hη : HasStrictFDerivAt η (innerSL ℝ g) u) (hpos : 0 < η u) :
    VariationalAnalysis.clarkeGradSubdiff (fun v ↦ |η v|) u = {g} := by
  have hev : (fun v ↦ |η v|) =ᶠ[𝓝 u] η :=
    (hη.continuousAt.eventually (Ioi_mem_nhds hpos)).mono fun v hv ↦ abs_of_pos hv
  exact (hη.congr_of_eventuallyEq hev.symm).clarkeGradSubdiff_eq_singleton

/-- Composition rule \eqref{eq:comp}, negative branch:
`η u < 0 → clarkeGradSubdiff (|η ·|) u = {-g}`. -/
theorem clarkeGradSubdiff_abs_comp_of_neg {η : H → ℝ} {g u : H}
    (hη : HasStrictFDerivAt η (innerSL ℝ g) u) (hneg : η u < 0) :
    VariationalAnalysis.clarkeGradSubdiff (fun v ↦ |η v|) u = {-g} := by
  have hev : (fun v ↦ |η v|) =ᶠ[𝓝 u] fun v ↦ -η v :=
    (hη.continuousAt.eventually (Iio_mem_nhds hneg)).mono fun v hv ↦ abs_of_neg hv
  have hderiv : HasStrictFDerivAt (fun v ↦ |η v|) (innerSL ℝ (-g)) u := by
    convert hη.neg.congr_of_eventuallyEq hev.symm using 1; rw [map_neg]
  exact hderiv.clarkeGradSubdiff_eq_singleton

private lemma clarkeDirDeriv_abs_comp_of_eq_zero {η : H → ℝ} {g u : H}
    (hη : HasStrictFDerivAt η (innerSL ℝ g) u) (hzero : η u = 0) (w : H) :
    VariationalAnalysis.clarkeDirDeriv (fun v ↦ |η v|) u w = ((|⟪g, w⟫_ℝ| : ℝ) : EReal) := by
  have hshear : Tendsto (fun p : H × ℝ ↦ (p.1 + p.2 • w, p.1))
      (𝓝 u ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (u, u)) := by
    have hcont : Continuous (fun p : H × ℝ ↦ (p.1 + p.2 • w, p.1)) :=
      (continuous_fst.add (continuous_snd.smul continuous_const)).prodMk continuous_fst
    exact (by simpa using hcont.tendsto (u, (0 : ℝ)) :
      Tendsto (fun p : H × ℝ ↦ (p.1 + p.2 • w, p.1)) (𝓝 (u, (0 : ℝ))) (𝓝 (u, u))).mono_left
      (by rw [nhds_prod_eq]; exact prod_mono_right _ nhdsWithin_le_nhds)
  have hline : Tendsto (fun t : ℝ ↦ (u + t • w, u)) (𝓝[>] (0 : ℝ)) (𝓝 (u, u)) := by
    have hcont : Continuous (fun t : ℝ ↦ (u + t • w, u)) :=
      (continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const
    exact (by simpa using hcont.tendsto (0 : ℝ) :
      Tendsto (fun t : ℝ ↦ (u + t • w, u)) (𝓝 (0 : ℝ)) (𝓝 (u, u))).mono_left nhdsWithin_le_nhds
  have hdw {ε : ℝ} (hε : 0 < ε) : (ε / (‖w‖ + 1)) * ‖w‖ ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg w]
  refine le_antisymm ?_ ?_
  · refine ereal_le_of_forall_pos_add fun ε hε ↦ ?_
    rw [VariationalAnalysis.clarkeDirDeriv_def]
    refine ereal_limsup_le_of_eventually ?_
    let δ : ℝ := ε / (‖w‖ + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    filter_upwards [hshear.eventually (hη.isLittleO.bound hδ),
      prod_mem_prod univ_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))] with p hbd hp_pos
    have ht : 0 < p.2 := hp_pos.2
    change ‖η (p.1 + p.2 • w) - η p.1 - innerSL ℝ g (p.1 + p.2 • w - p.1)‖ ≤
      δ * ‖p.1 + p.2 • w - p.1‖ at hbd
    rw [add_sub_cancel_left, (innerSL ℝ g).map_smul, innerSL_apply_apply, smul_eq_mul,
      Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg ht.le] at hbd
    have htri : |η (p.1 + p.2 • w) - η p.1| ≤ p.2 * |⟪g, w⟫_ℝ| + δ * (p.2 * ‖w‖) := by
      have := abs_sub_abs_le_abs_sub (η (p.1 + p.2 • w) - η p.1) (p.2 * ⟪g, w⟫_ℝ)
      rw [abs_mul, abs_of_pos ht] at this; linarith
    have hsub := abs_sub_abs_le_abs_sub (η (p.1 + p.2 • w)) (η p.1)
    rw [EReal.coe_le_coe_iff, div_le_iff₀ ht]; nlinarith [hdw hε]
  · refine ereal_le_of_forall_pos_sub fun ε hε ↦ ?_
    have hslice : Filter.limsup (fun t : ℝ ↦ (((|η (u + t • w)| - |η u|) / t : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) ≤ VariationalAnalysis.clarkeDirDeriv (fun v ↦ |η v|) u w := by
      rw [VariationalAnalysis.clarkeDirDeriv_def]
      exact limsup_comp_le (tendsto_const_nhds.prodMk tendsto_id)
        (fun p : H × ℝ ↦ (((|η (p.1 + p.2 • w)| - |η p.1|) / p.2 : ℝ) : EReal))
    refine le_trans (ereal_le_limsup_of_eventually ?_) hslice
    let δ : ℝ := ε / (‖w‖ + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    filter_upwards [hline.eventually (hη.isLittleO.bound hδ),
      self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t hbd ht
    have ht0 : 0 < t := ht
    change ‖η (u + t • w) - η u - innerSL ℝ g (u + t • w - u)‖ ≤ δ * ‖u + t • w - u‖ at hbd
    rw [add_sub_cancel_left, (innerSL ℝ g).map_smul, innerSL_apply_apply, smul_eq_mul,
      Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg ht0.le, hzero, sub_zero] at hbd
    have htri : t * |⟪g, w⟫_ℝ| - |η (u + t • w)| ≤ δ * (t * ‖w‖) := by
      rw [abs_sub_comm] at hbd
      have := abs_sub_abs_le_abs_sub (t * ⟪g, w⟫_ℝ) (η (u + t • w))
      rw [abs_mul, abs_of_pos ht0] at this; linarith
    rw [EReal.coe_le_coe_iff, le_div_iff₀ ht0, hzero, abs_zero, sub_zero]; nlinarith [hdw hε]

/-- Composition rule \eqref{eq:comp}, kink branch:
`η u = 0 → clarkeGradSubdiff (|η ·|) u = (fun α ↦ α • g) '' Set.Icc (-1 : ℝ) 1`. -/
theorem clarkeGradSubdiff_abs_comp_of_eq_zero {η : H → ℝ} {g u : H}
    (hη : HasStrictFDerivAt η (innerSL ℝ g) u) (hzero : η u = 0) :
    VariationalAnalysis.clarkeGradSubdiff (fun v ↦ |η v|) u =
      (fun α ↦ α • g) '' Set.Icc (-1 : ℝ) 1 := by
  ext ξ
  rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le]
  have hchar : (∀ w : H, (⟪ξ, w⟫_ℝ : EReal) ≤
      VariationalAnalysis.clarkeDirDeriv (fun v ↦ |η v|) u w) ↔
      ∀ w : H, ⟪ξ, w⟫_ℝ ≤ |⟪g, w⟫_ℝ| := forall_congr' fun w ↦ by
    rw [clarkeDirDeriv_abs_comp_of_eq_zero hη hzero w, EReal.coe_le_coe_iff]
  rw [hchar]; constructor
  · intro h
    by_cases hg : g = 0
    · refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
      have h0 : ⟪ξ, ξ⟫_ℝ ≤ 0 := by simpa [hg] using h ξ
      rw [inner_self_eq_zero.mp (le_antisymm h0 real_inner_self_nonneg)]; simp
    · have hgn : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
      have hgn_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
      let α : ℝ := ⟪ξ, g⟫_ℝ / ‖g‖ ^ 2
      let w : H := ξ - α • g
      have hgw : ⟪g, w⟫_ℝ = 0 := by
        dsimp [w, α]
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          div_mul_cancel₀ _ hgn, real_inner_comm, sub_self]
      have hξw0 : ⟪ξ, w⟫_ℝ = 0 := le_antisymm (by simpa [hgw] using h w)
        (by linarith [show -⟪ξ, w⟫_ℝ ≤ 0 by simpa [hgw] using h (-w)])
      have hw0 : w = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp
        (by rw [inner_sub_left, real_inner_smul_left, hξw0, hgw, mul_zero, sub_zero])
      have hξ_eq : α • g = ξ := (sub_eq_zero.mp hw0).symm
      refine ⟨α, ⟨?_, ?_⟩, hξ_eq⟩
      · have hng := h (-g)
        rw [← hξ_eq, real_inner_smul_left, inner_neg_right, real_inner_self_eq_norm_sq,
          abs_neg, abs_of_nonneg (sq_nonneg ‖g‖)] at hng; nlinarith
      · have hpg := h g
        rw [← hξ_eq, real_inner_smul_left, real_inner_self_eq_norm_sq,
          abs_of_nonneg (sq_nonneg ‖g‖)] at hpg; nlinarith
  · rintro ⟨α, ⟨hlo, hhi⟩, rfl⟩ w
    rw [real_inner_smul_left]
    calc α * ⟪g, w⟫_ℝ ≤ |α * ⟪g, w⟫_ℝ| := le_abs_self _
      _ = |α| * |⟪g, w⟫_ℝ| := abs_mul _ _
      _ ≤ 1 * |⟪g, w⟫_ℝ| := mul_le_mul_of_nonneg_right (abs_le.mpr ⟨hlo, hhi⟩) (abs_nonneg _)
      _ = |⟪g, w⟫_ℝ| := one_mul _

/-- Unified composition rule \eqref{eq:comp}:
`clarkeGradSubdiff (fun v ↦ |η v|) u = (fun α ↦ α • g) '' absSubdiff (η u)`. -/
theorem clarkeGradSubdiff_abs_comp_eq {η : H → ℝ} {g u : H}
    (hη : HasStrictFDerivAt η (innerSL ℝ g) u) :
    VariationalAnalysis.clarkeGradSubdiff (fun v ↦ |η v|) u =
      (fun α ↦ α • g) '' absSubdiff (η u) := by
  rcases lt_trichotomy (η u) 0 with hneg | hzero | hpos
  · rw [clarkeGradSubdiff_abs_comp_of_neg hη hneg, absSubdiff_of_neg hneg]; ext w; simp
  · rw [clarkeGradSubdiff_abs_comp_of_eq_zero hη hzero, hzero, absSubdiff_zero]
  · rw [clarkeGradSubdiff_abs_comp_of_pos hη hpos, absSubdiff_of_pos hpos]; ext w; simp

/-- Membership characterization for the composition rule \eqref{eq:comp}. -/
theorem mem_clarkeGradSubdiff_abs_comp_iff {η : H → ℝ} {g u w : H}
    (hη : HasStrictFDerivAt η (innerSL ℝ g) u) :
    w ∈ VariationalAnalysis.clarkeGradSubdiff (fun v ↦ |η v|) u ↔
      ∃ α ∈ absSubdiff (η u), w = α • g := by
  rw [clarkeGradSubdiff_abs_comp_eq hη, Set.mem_image]
  exact ⟨fun ⟨α, hα, heq⟩ ↦ ⟨α, hα, heq.symm⟩, fun ⟨α, hα, heq⟩ ↦ ⟨α, hα, heq.symm⟩⟩

end HilbertComposition

/-- Generalized derivative of the absolute value function \eqref{eq:abs}:
`\partial (fun t : ℝ ↦ |t|) t = absSubdiff t`. -/
theorem clarkeGradSubdiff_abs_eq (t : ℝ) :
    VariationalAnalysis.clarkeGradSubdiff (fun s : ℝ ↦ |s|) t = absSubdiff t := by
  have hid : HasStrictFDerivAt (id : ℝ → ℝ) (innerSL ℝ (1 : ℝ)) t := by
    rw [innerSL_real_one]; exact hasStrictFDerivAt_id t
  simpa [smul_eq_mul] using clarkeGradSubdiff_abs_comp_eq hid

/-! ### 2. Remark A.1 and Lemma A.1 (Fréchet derivatives) -/

/-- **Remark A.1**: every continuous linear functional `Ψ : H →L[ℝ] ℝ` on
a real Hilbert space admits a unique Riesz representer `w : H` with `Ψ v = ⟪w, v⟫_ℝ` for all `v`,
and `HasStrictFDerivAt Ψ (innerSL ℝ w) u` at every `u : H`. -/
theorem remHilbert_riesz_deriv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Ψ : H →L[ℝ] ℝ) (u : H) :
    ∃! w : H, (∀ v : H, Ψ v = ⟪w, v⟫_ℝ) ∧ HasStrictFDerivAt Ψ (innerSL ℝ w) u := by
  let w : H := (InnerProductSpace.toDual ℝ H).symm Ψ
  have hw_eq : ∀ v : H, Ψ v = ⟪w, v⟫_ℝ := fun v ↦ by
    change Ψ v = (InnerProductSpace.toDual ℝ H w) v
    rw [LinearIsometryEquiv.apply_symm_apply]
  have hinner : innerSL ℝ w = Ψ := by
    ext v; rw [innerSL_apply_apply]; exact (hw_eq v).symm
  refine ⟨w, ⟨hw_eq, hinner ▸ Ψ.hasStrictFDerivAt⟩, fun w' ⟨hw', _⟩ ↦ ?_⟩
  have hzero : ⟪w' - w, w' - w⟫_ℝ = 0 := by
    rw [inner_sub_left, ← hw' (w' - w), ← hw_eq (w' - w), sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

/-- Clarke subdifferential consequence of Remark A.1: if `Ψ : H →L[ℝ] ℝ` has Riesz representer
`w`, then `clarkeGradSubdiff Ψ u = {w}`. -/
theorem remHilbert_clarkeGradSubdiff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Ψ : H →L[ℝ] ℝ) {w u : H} (hw : ∀ v : H, Ψ v = ⟪w, v⟫_ℝ) :
    VariationalAnalysis.clarkeGradSubdiff Ψ u = {w} := by
  have hinner : innerSL ℝ w = Ψ := by
    ext v; rw [innerSL_apply_apply]; exact (hw v).symm
  have hstrict : HasStrictFDerivAt Ψ (innerSL ℝ w) u := by rw [hinner]; exact Ψ.hasStrictFDerivAt
  exact hstrict.clarkeGradSubdiff_eq_singleton

/-- Continuous linear map form of the double-integrator functional `diLambda1`. -/
def diLambda1CLM : L2Unit →L[ℝ] ℝ := innerSL ℝ gammaL2

/-- Definitional formula for `diLambda1CLM`. -/
theorem diLambda1CLM_def : diLambda1CLM = innerSL ℝ gammaL2 := rfl

/-- Evaluation of `diLambda1CLM` agrees with `diLambda1`. -/
@[simp, grind =] theorem diLambda1CLM_apply (u : L2Unit) : diLambda1CLM u = diLambda1 u := by
  rw [diLambda1CLM_def, innerSL_apply_apply, real_inner_comm, ← diLambda1_eq_inner_gammaL2]

/-- Continuous linear map form of the single-integrator functional `diLambda2`. -/
def diLambda2CLM : L2Unit →L[ℝ] ℝ := innerSL ℝ oneL2

/-- Definitional formula for `diLambda2CLM`. -/
theorem diLambda2CLM_def : diLambda2CLM = innerSL ℝ oneL2 := rfl

/-- Evaluation of `diLambda2CLM` agrees with `diLambda2`. -/
@[simp, grind =] theorem diLambda2CLM_apply (u : L2Unit) : diLambda2CLM u = diLambda2 u := by
  rw [diLambda2CLM_def, innerSL_apply_apply, real_inner_comm, ← diLambda2_eq_inner_oneL2]

/-- **Lemma A.1**: `diLambda1` has strict Fréchet derivative `innerSL ℝ gammaL2`
at every `u : L2Unit`. -/
theorem hasStrictFDerivAt_diLambda1 (u : L2Unit) :
    HasStrictFDerivAt diLambda1 (innerSL ℝ gammaL2) u := by
  have heq : diLambda1 = diLambda1CLM := by ext v; exact (diLambda1CLM_apply v).symm
  rw [heq, diLambda1CLM_def]; exact (innerSL ℝ gammaL2).hasStrictFDerivAt

/-- `diLambda2` has strict Fréchet derivative `innerSL ℝ oneL2` at every `u : L2Unit`. -/
theorem hasStrictFDerivAt_diLambda2 (u : L2Unit) :
    HasStrictFDerivAt diLambda2 (innerSL ℝ oneL2) u := by
  have heq : diLambda2 = diLambda2CLM := by ext v; exact (diLambda2CLM_apply v).symm
  rw [heq, diLambda2CLM_def]; exact (innerSL ℝ oneL2).hasStrictFDerivAt

/-- The first affine constraint `diH1 r₁` has strict Fréchet derivative `innerSL ℝ gammaL2`. -/
theorem hasStrictFDerivAt_diH1 (r₁ : ℝ) (u : L2Unit) :
    HasStrictFDerivAt (diH1 r₁) (innerSL ℝ gammaL2) u := by
  have heq : diH1 r₁ = fun v ↦ r₁ + diLambda1 v := by ext v; exact diH1_def r₁ v
  rw [heq]; convert (hasStrictFDerivAt_const r₁ u).add (hasStrictFDerivAt_diLambda1 u) using 1
  simp

/-- The second affine constraint `diH2 r₂` has strict Fréchet derivative `innerSL ℝ oneL2`. -/
theorem hasStrictFDerivAt_diH2 (r₂ : ℝ) (u : L2Unit) :
    HasStrictFDerivAt (diH2 r₂) (innerSL ℝ oneL2) u := by
  have heq : diH2 r₂ = fun v ↦ r₂ + diLambda2 v := by ext v; exact diH2_def r₂ v
  rw [heq]; convert (hasStrictFDerivAt_const r₂ u).add (hasStrictFDerivAt_diLambda2 u) using 1
  simp

/-- The quadratic objective `diPhi` has strict Fréchet derivative `innerSL ℝ u` at `u : L2Unit`. -/
theorem hasStrictFDerivAt_diPhi (u : L2Unit) : HasStrictFDerivAt diPhi (innerSL ℝ u) u := by
  have heq : diPhi = fun v : L2Unit ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 := by ext v; exact diPhi_def v
  rw [heq]; convert (hasStrictFDerivAt_norm_sq u).const_mul (1 / 2 : ℝ) using 1
  ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring

/-- Clarke generalized gradient of `v ↦ |diH1 r₁ v|`, unified form. -/
theorem clarkeGradSubdiff_abs_diH1_eq (r₁ : ℝ) (u : L2Unit) :
    VariationalAnalysis.clarkeGradSubdiff (fun v ↦ |diH1 r₁ v|) u =
      (fun α ↦ α • gammaL2) '' absSubdiff (diH1 r₁ u) :=
  clarkeGradSubdiff_abs_comp_eq (hasStrictFDerivAt_diH1 r₁ u)

/-- Clarke generalized gradient of `v ↦ |diH1 r₁ v|` when `0 < diH1 r₁ u`. -/
theorem clarkeGradSubdiff_abs_diH1_of_pos {r₁ : ℝ} {u : L2Unit} (hpos : 0 < diH1 r₁ u) :
    VariationalAnalysis.clarkeGradSubdiff (fun v ↦ |diH1 r₁ v|) u = {gammaL2} :=
  clarkeGradSubdiff_abs_comp_of_pos (hasStrictFDerivAt_diH1 r₁ u) hpos

/-- Clarke generalized gradient of `v ↦ |diH1 r₁ v|` when `diH1 r₁ u < 0`. -/
theorem clarkeGradSubdiff_abs_diH1_of_neg {r₁ : ℝ} {u : L2Unit} (hneg : diH1 r₁ u < 0) :
    VariationalAnalysis.clarkeGradSubdiff (fun v ↦ |diH1 r₁ v|) u = {-gammaL2} :=
  clarkeGradSubdiff_abs_comp_of_neg (hasStrictFDerivAt_diH1 r₁ u) hneg

/-- Clarke generalized gradient of `v ↦ |diH1 r₁ v|` when `diH1 r₁ u = 0`. -/
theorem clarkeGradSubdiff_abs_diH1_of_eq_zero {r₁ : ℝ} {u : L2Unit} (hzero : diH1 r₁ u = 0) :
    VariationalAnalysis.clarkeGradSubdiff (fun v ↦ |diH1 r₁ v|) u =
      (fun α ↦ α • gammaL2) '' Set.Icc (-1 : ℝ) 1 :=
  clarkeGradSubdiff_abs_comp_of_eq_zero (hasStrictFDerivAt_diH1 r₁ u) hzero

/-- Clarke generalized gradient of `v ↦ |diH2 r₂ v|`, unified form. -/
theorem clarkeGradSubdiff_abs_diH2_eq (r₂ : ℝ) (u : L2Unit) :
    VariationalAnalysis.clarkeGradSubdiff (fun v ↦ |diH2 r₂ v|) u =
      (fun α ↦ α • oneL2) '' absSubdiff (diH2 r₂ u) :=
  clarkeGradSubdiff_abs_comp_eq (hasStrictFDerivAt_diH2 r₂ u)

/-- Clarke generalized gradient of `v ↦ |diH2 r₂ v|` when `0 < diH2 r₂ u`. -/
theorem clarkeGradSubdiff_abs_diH2_of_pos {r₂ : ℝ} {u : L2Unit} (hpos : 0 < diH2 r₂ u) :
    VariationalAnalysis.clarkeGradSubdiff (fun v ↦ |diH2 r₂ v|) u = {oneL2} :=
  clarkeGradSubdiff_abs_comp_of_pos (hasStrictFDerivAt_diH2 r₂ u) hpos

/-- Clarke generalized gradient of `v ↦ |diH2 r₂ v|` when `diH2 r₂ u < 0`. -/
theorem clarkeGradSubdiff_abs_diH2_of_neg {r₂ : ℝ} {u : L2Unit} (hneg : diH2 r₂ u < 0) :
    VariationalAnalysis.clarkeGradSubdiff (fun v ↦ |diH2 r₂ v|) u = {-oneL2} :=
  clarkeGradSubdiff_abs_comp_of_neg (hasStrictFDerivAt_diH2 r₂ u) hneg

/-- Clarke generalized gradient of `v ↦ |diH2 r₂ v|` when `diH2 r₂ u = 0`. -/
theorem clarkeGradSubdiff_abs_diH2_of_eq_zero {r₂ : ℝ} {u : L2Unit} (hzero : diH2 r₂ u = 0) :
    VariationalAnalysis.clarkeGradSubdiff (fun v ↦ |diH2 r₂ v|) u =
      (fun α ↦ α • oneL2) '' Set.Icc (-1 : ℝ) 1 :=
  clarkeGradSubdiff_abs_comp_of_eq_zero (hasStrictFDerivAt_diH2 r₂ u) hzero

/-! ### 3. Lemma 3.1: Subgradients and Unique Minimizer of `L(·, c)` -/

/-- Subgradient multiplier selection rule \eqref{eq:alfa}: `α₁, α₂ ∈ [-1, 1]` satisfying
`αᵢ = signFun (hᵢ(u))` whenever `hᵢ(u) ≠ 0`. -/
def IsSubgradAlpha (r₁ r₂ : ℝ) (u : L2Unit) (α₁ α₂ : ℝ) : Prop :=
  α₁ ∈ Set.Icc (-1 : ℝ) 1 ∧ α₂ ∈ Set.Icc (-1 : ℝ) 1 ∧
    (diH1 r₁ u ≠ 0 → α₁ = signFun (diH1 r₁ u)) ∧
    (diH2 r₂ u ≠ 0 → α₂ = signFun (diH2 r₂ u))

/-- Definitional characterization of `IsSubgradAlpha`. -/
theorem isSubgradAlpha_def (r₁ r₂ : ℝ) (u : L2Unit) (α₁ α₂ : ℝ) :
    IsSubgradAlpha r₁ r₂ u α₁ α₂ ↔
      α₁ ∈ Set.Icc (-1 : ℝ) 1 ∧ α₂ ∈ Set.Icc (-1 : ℝ) 1 ∧
        (diH1 r₁ u ≠ 0 → α₁ = signFun (diH1 r₁ u)) ∧
        (diH2 r₂ u ≠ 0 → α₂ = signFun (diH2 r₂ u)) := Iff.rfl

/-- Logical characterization of `IsSubgradAlpha`. -/
@[simp, grind =] theorem isSubgradAlpha_iff {r₁ r₂ : ℝ} {u : L2Unit} {α₁ α₂ : ℝ} :
    IsSubgradAlpha r₁ r₂ u α₁ α₂ ↔
      α₁ ∈ Set.Icc (-1 : ℝ) 1 ∧ α₂ ∈ Set.Icc (-1 : ℝ) 1 ∧
        (diH1 r₁ u ≠ 0 → α₁ = signFun (diH1 r₁ u)) ∧
        (diH2 r₂ u ≠ 0 → α₂ = signFun (diH2 r₂ u)) := Iff.rfl

/-- Equivalence between `IsSubgradAlpha` and membership in `absSubdiff (diH1 r₁ u)` and
`absSubdiff (diH2 r₂ u)`. -/
theorem isSubgradAlpha_iff_mem_absSubdiff {r₁ r₂ : ℝ} {u : L2Unit} {α₁ α₂ : ℝ} :
    IsSubgradAlpha r₁ r₂ u α₁ α₂ ↔
      α₁ ∈ absSubdiff (diH1 r₁ u) ∧ α₂ ∈ absSubdiff (diH2 r₂ u) := by
  rw [isSubgradAlpha_iff, mem_absSubdiff_iff, mem_absSubdiff_iff]; tauto

private lemma abs_comp_linear_convexOn (r : ℝ) (w : L2Unit) (f : L2Unit → ℝ)
    (hf : ∀ u : L2Unit, f u = r + ⟪u, w⟫_ℝ) : ConvexOn ℝ Set.univ (fun u : L2Unit ↦ |f u|) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hr : r = (a + b) * r := by rw [hab, one_mul]
  have hlin : f (a • x + b • y) = a * f x + b * f y := by
    rw [hf, hf, hf, inner_add_left, real_inner_smul_left, real_inner_smul_left]; linarith
  dsimp only; rw [hlin, smul_eq_mul, smul_eq_mul]
  calc |a * f x + b * f y| ≤ |a * f x| + |b * f y| := abs_add_le _ _
    _ = a * |f x| + b * |f y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- For every `c ≥ 0`, `u ↦ diLagrangian r₁ r₂ u c` is `1`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_diLagrangian (r₁ r₂ : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    StrongConvexOn Set.univ 1 (fun u ↦ diLagrangian r₁ r₂ u c) := by
  rw [strongConvexOn_iff_convex]
  have hsub : (fun u : L2Unit ↦ diLagrangian r₁ r₂ u c - (1 : ℝ) / 2 * ‖u‖ ^ 2) =
      fun u : L2Unit ↦ c * (|diH1 r₁ u| + |diH2 r₂ u|) := by
    ext u; rw [diLagrangian_apply, diPhi_def]; ring
  rw [hsub]
  have hc1 := abs_comp_linear_convexOn r₁ gammaL2 (diH1 r₁) fun u ↦ by
    rw [diH1_def, diLambda1_eq_inner_gammaL2]
  have hc2 := abs_comp_linear_convexOn r₂ oneL2 (diH2 r₂) fun u ↦ by
    rw [diH2_def, diLambda2_eq_inner_oneL2]
  exact (hc1.add hc2).smul hc

/-- For every `c ≥ 0`, `u ↦ diLagrangian r₁ r₂ u c` is strictly convex on `Set.univ`. -/
theorem strictConvexOn_diLagrangian (r₁ r₂ : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    StrictConvexOn ℝ Set.univ (fun u ↦ diLagrangian r₁ r₂ u c) :=
  (strongConvexOn_diLagrangian r₁ r₂ hc).strictConvexOn zero_lt_one

/-- For every `c ≥ 0`, `u ↦ diLagrangian r₁ r₂ u c` is convex on `Set.univ`. -/
theorem convexOn_diLagrangian (r₁ r₂ : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ Set.univ (fun u ↦ diLagrangian r₁ r₂ u c) :=
  strongConvexOn_zero.mp ((strongConvexOn_diLagrangian r₁ r₂ hc).mono zero_le_one)

/-- For every `c : ℝ`, `u ↦ diLagrangian r₁ r₂ u c` is continuous on `L2Unit`. -/
theorem continuous_diLagrangian (r₁ r₂ c : ℝ) :
    Continuous (fun u : L2Unit ↦ diLagrangian r₁ r₂ u c) := by
  have heq : (fun u : L2Unit ↦ diLagrangian r₁ r₂ u c) = fun u : L2Unit ↦
      (1 / 2 : ℝ) * ‖u‖ ^ 2 + c * (|r₁ + ⟪u, gammaL2⟫_ℝ| + |r₂ + ⟪u, oneL2⟫_ℝ|) := by
    ext u; rw [diLagrangian_apply, diPhi_def, diH1_def, diH2_def,
      diLambda1_eq_inner_gammaL2, diLambda2_eq_inner_oneL2]
  rw [heq]; fun_prop

private lemma abs_subgrad_ineq {t α s : ℝ} (hα : α ∈ absSubdiff t) : |t| + α * (s - t) ≤ |s| := by
  rw [mem_absSubdiff_iff] at hα
  have hαt : α * t = |t| := by
    by_cases ht : t = 0
    · simp [ht]
    · rw [hα.2 ht, mul_comm, ← abs_eq_mul_signFun]
  calc |t| + α * (s - t) = α * s := by linarith
    _ ≤ |α * s| := le_abs_self _
    _ = |α| * |s| := abs_mul _ _
    _ ≤ 1 * |s| := mul_le_mul_of_nonneg_right (abs_le.mpr hα.1) (abs_nonneg _)
    _ = |s| := one_mul _

private lemma diLagrangian_subgrad_ineq {r₁ r₂ c : ℝ} (hc : 0 ≤ c) (u y : L2Unit)
    {α₁ α₂ : ℝ} (hα : IsSubgradAlpha r₁ r₂ u α₁ α₂) :
    diLagrangian r₁ r₂ u c + ⟪u + (c * α₁) • gammaL2 + (c * α₂) • oneL2, y - u⟫_ℝ +
      (1 / 2 : ℝ) * ‖y - u‖ ^ 2 ≤ diLagrangian r₁ r₂ y c := by
  rw [isSubgradAlpha_iff_mem_absSubdiff] at hα
  have h1 : |diH1 r₁ u| + α₁ * ⟪gammaL2, y - u⟫_ℝ ≤ |diH1 r₁ y| := by
    rw [show ⟪gammaL2, y - u⟫_ℝ = diH1 r₁ y - diH1 r₁ u by
      rw [diH1_def, diH1_def, diLambda1_eq_inner_gammaL2, diLambda1_eq_inner_gammaL2,
        real_inner_comm, inner_sub_left]; ring]
    exact abs_subgrad_ineq hα.1
  have h2 : |diH2 r₂ u| + α₂ * ⟪oneL2, y - u⟫_ℝ ≤ |diH2 r₂ y| := by
    rw [show ⟪oneL2, y - u⟫_ℝ = diH2 r₂ y - diH2 r₂ u by
      rw [diH2_def, diH2_def, diLambda2_eq_inner_oneL2, diLambda2_eq_inner_oneL2,
        real_inner_comm, inner_sub_left]; ring]
    exact abs_subgrad_ineq hα.2
  have hphi : diPhi u + ⟪u, y - u⟫_ℝ + (1 / 2 : ℝ) * ‖y - u‖ ^ 2 = diPhi y := by
    have hnorm : ‖y‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, y - u⟫_ℝ + ‖y - u‖ ^ 2 := by
      conv_lhs => rw [show y = u + (y - u) by abel, norm_add_sq_real]
    rw [diPhi_def, diPhi_def, hnorm]; ring
  have hc1 := mul_le_mul_of_nonneg_left h1 hc; have hc2 := mul_le_mul_of_nonneg_left h2 hc
  rw [diLagrangian_apply, diLagrangian_apply, inner_add_left, inner_add_left,
    real_inner_smul_left, real_inner_smul_left]; linarith

private lemma isLocallyLipschitzAt_const_mul_abs_linear (c r : ℝ) (w u : L2Unit) :
    VariationalAnalysis.IsLocallyLipschitzAt (fun v : L2Unit ↦ c * |r + ⟪v, w⟫_ℝ|) u := by
  refine ⟨|c| * ‖w‖, mul_nonneg (abs_nonneg c) (norm_nonneg w), Set.univ, univ_mem,
    fun x _ y _ ↦ ?_⟩
  calc |c * (|r + ⟪x, w⟫_ℝ|) - c * (|r + ⟪y, w⟫_ℝ|)|
      = |c| * |(|r + ⟪x, w⟫_ℝ|) - (|r + ⟪y, w⟫_ℝ|)| := by rw [← mul_sub, abs_mul]
    _ ≤ |c| * |(r + ⟪x, w⟫_ℝ) - (r + ⟪y, w⟫_ℝ)| :=
        mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) (abs_nonneg c)
    _ = |c| * |⟪x - y, w⟫_ℝ| := by rw [inner_sub_left]; ring_nf
    _ ≤ |c| * (‖x - y‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (x - y) w) (abs_nonneg c)
    _ = |c| * ‖w‖ * ‖x - y‖ := by ring

private lemma clarkeGradSubdiff_const_mul_abs_eq (c r : ℝ) (w u : L2Unit) (f : L2Unit → ℝ)
    (hf : ∀ v : L2Unit, f v = r + ⟪v, w⟫_ℝ) :
    VariationalAnalysis.IsLocallyLipschitzAt (fun v ↦ c * |f v|) u ∧
      VariationalAnalysis.clarkeGradSubdiff (fun v ↦ c * |f v|) u =
        c • VariationalAnalysis.clarkeGradSubdiff (fun v ↦ |f v|) u := by
  have h1 : (fun v ↦ c * |f v|) = fun v ↦ c * |r + ⟪v, w⟫_ℝ| := funext fun v ↦ by rw [hf v]
  have h2 : (fun v ↦ |f v|) = fun v ↦ |r + ⟪v, w⟫_ℝ| := funext fun v ↦ by rw [hf v]
  have hlip1 : VariationalAnalysis.IsLocallyLipschitzAt (fun v ↦ |f v|) u := by
    rw [h2]; simpa only [one_mul] using isLocallyLipschitzAt_const_mul_abs_linear 1 r w u
  exact ⟨h1 ▸ isLocallyLipschitzAt_const_mul_abs_linear c r w u,
    VariationalAnalysis.clarkeGradSubdiff_smul hlip1 c⟩

/-- Exact Clarke subgradient characterization of `v ↦ diLagrangian r₁ r₂ v c` for `c ≥ 0`. -/
theorem mem_clarkeGradSubdiff_diLagrangian_iff {r₁ r₂ c : ℝ} (hc : 0 ≤ c) {u g : L2Unit} :
    g ∈ VariationalAnalysis.clarkeGradSubdiff (fun v ↦ diLagrangian r₁ r₂ v c) u ↔
      ∃ α₁ α₂ : ℝ, IsSubgradAlpha r₁ r₂ u α₁ α₂ ∧
        g = u + (c * α₁) • gammaL2 + (c * α₂) • oneL2 := by
  constructor
  · intro hg
    let f₁ : L2Unit → ℝ := fun v ↦ c * |diH1 r₁ v|
    let f₂ : L2Unit → ℝ := fun v ↦ c * |diH2 r₂ v|
    have hsplit : (fun v ↦ diLagrangian r₁ r₂ v c) = (f₁ + f₂) + diPhi := by
      ext v; change diLagrangian r₁ r₂ v c = c * |diH1 r₁ v| + c * |diH2 r₂ v| + diPhi v
      rw [diLagrangian_apply]; ring
    rw [hsplit, VariationalAnalysis.clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt
      (hasStrictFDerivAt_diPhi u), Set.mem_add] at hg
    obtain ⟨w, hw, z, hz, hg_eq⟩ := hg
    rw [Set.mem_singleton_iff] at hz
    obtain ⟨hf₁_lip, h1_eq⟩ := clarkeGradSubdiff_const_mul_abs_eq c r₁ gammaL2 u (diH1 r₁)
      fun v ↦ by rw [diH1_def, diLambda1_eq_inner_gammaL2]
    obtain ⟨hf₂_lip, h2_eq⟩ := clarkeGradSubdiff_const_mul_abs_eq c r₂ oneL2 u (diH2 r₂)
      fun v ↦ by rw [diH2_def, diLambda2_eq_inner_oneL2]
    obtain ⟨w₁, hw₁, w₂, hw₂, hw_sum⟩ :=
      Set.mem_add.1 (VariationalAnalysis.clarkeGradSubdiff_add_subset hf₁_lip hf₂_lip hw)
    rw [h1_eq, Set.mem_smul_set] at hw₁; obtain ⟨v₁, hv₁, rfl⟩ := hw₁
    rw [clarkeGradSubdiff_abs_diH1_eq, Set.mem_image] at hv₁; obtain ⟨α₁, hα₁, rfl⟩ := hv₁
    rw [h2_eq, Set.mem_smul_set] at hw₂; obtain ⟨v₂, hv₂, rfl⟩ := hw₂
    rw [clarkeGradSubdiff_abs_diH2_eq, Set.mem_image] at hv₂; obtain ⟨α₂, hα₂, rfl⟩ := hv₂
    refine ⟨α₁, α₂, isSubgradAlpha_iff_mem_absSubdiff.mpr ⟨hα₁, hα₂⟩, ?_⟩
    rw [← hg_eq, hz, ← hw_sum, smul_smul, smul_smul]; abel
  · rintro ⟨α₁, α₂, hα, rfl⟩
    rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn
      (convexOn_diLagrangian r₁ r₂ hc) (continuous_diLagrangian r₁ r₂ c).continuousAt]
    intro y; linarith [diLagrangian_subgrad_ineq hc u y hα, show (0 : ℝ) ≤ (1 / 2) * ‖y - u‖ ^ 2 by
      positivity]

/-- **Lemma 3.1(i)** (\eqref{minimizerLagrnCarUnconstr}): for `c ≥ 0` and any valid multiplier
pair `IsSubgradAlpha r₁ r₂ u α₁ α₂`, `u + (c * α₁) • gammaL2 + (c * α₂) • oneL2` belongs to
the Clarke subgradient of `v ↦ diLagrangian r₁ r₂ v c` at `u`. -/
theorem mem_clarkeGradSubdiff_diLagrangian_of_isSubgradAlpha {r₁ r₂ c : ℝ} (hc : 0 ≤ c)
    {u : L2Unit} {α₁ α₂ : ℝ} (hα : IsSubgradAlpha r₁ r₂ u α₁ α₂) :
    u + (c * α₁) • gammaL2 + (c * α₂) • oneL2 ∈
      VariationalAnalysis.clarkeGradSubdiff (fun v ↦ diLagrangian r₁ r₂ v c) u :=
  (mem_clarkeGradSubdiff_diLagrangian_iff hc).mpr ⟨α₁, α₂, hα, rfl⟩

/-- Strict-positivity specialization of Lemma 3.1(i) (`0 < c`). -/
theorem mem_clarkeGradSubdiff_diLagrangian_of_isSubgradAlpha_of_pos {r₁ r₂ c : ℝ} (hc : 0 < c)
    {u : L2Unit} {α₁ α₂ : ℝ} (hα : IsSubgradAlpha r₁ r₂ u α₁ α₂) :
    u + (c * α₁) • gammaL2 + (c * α₂) • oneL2 ∈
      VariationalAnalysis.clarkeGradSubdiff (fun v ↦ diLagrangian r₁ r₂ v c) u :=
  mem_clarkeGradSubdiff_diLagrangian_of_isSubgradAlpha hc.le hα

/-- Existence and uniqueness of the global minimizer of `u ↦ diLagrangian r₁ r₂ u c` for `c ≥ 0`,
proved via Tonelli's direct method (`TauCeti.existsUnique_isMinOn_of_strictConvexOn`). -/
theorem existsUnique_isMinOn_diLagrangian (r₁ r₂ : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ∃! u₀ : L2Unit, IsMinOn (fun u ↦ diLagrangian r₁ r₂ u c) Set.univ u₀ := by
  have hcoerc : TauCeti.IsNormCoerciveOn (fun u : L2Unit ↦ (diLagrangian r₁ r₂ u c : EReal))
      Set.univ := by
    refine TauCeti.isNormCoerciveOn_of_rpow_norm_le (α := 1 / 2) (β := 0) (p := 2)
      (by norm_num) (by norm_num) fun u _ ↦ ?_
    rw [EReal.coe_le_coe_iff, Real.rpow_two, sub_zero, diLagrangian_apply, diPhi_def]
    linarith [show 0 ≤ c * (|diH1 r₁ u| + |diH2 r₂ u|) by positivity]
  obtain ⟨u₀, ⟨_, hmin⟩, hunique⟩ := TauCeti.existsUnique_isMinOn_of_strictConvexOn
    (TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace (H := L2Unit))
    Set.univ_nonempty isClosed_univ (strictConvexOn_diLagrangian r₁ r₂ hc)
    ((continuous_diLagrangian r₁ r₂ c).lowerSemicontinuous.lowerSemicontinuousOn Set.univ)
    (Or.inr hcoerc)
  exact ⟨u₀, hmin, fun y hy ↦ hunique y ⟨mem_univ y, hy⟩⟩

/-- Canonical global minimizer `u_c` of the penalty Lagrangian `u ↦ diLagrangian r₁ r₂ u c`
for `c ≥ 0` (totalized to `0` when `c < 0`). -/
noncomputable def diMinimizer (r₁ r₂ c : ℝ) : L2Unit :=
  if hc : 0 ≤ c then Classical.choose (existsUnique_isMinOn_diLagrangian r₁ r₂ hc).exists else 0

/-- For `c ≥ 0`, `diMinimizer r₁ r₂ c` globally minimizes `u ↦ diLagrangian r₁ r₂ u c`. -/
theorem diMinimizer_isMinOn (r₁ r₂ : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    IsMinOn (fun u ↦ diLagrangian r₁ r₂ u c) Set.univ (diMinimizer r₁ r₂ c) := by
  simp only [diMinimizer, hc, ↓reduceDIte]
  exact Classical.choose_spec (existsUnique_isMinOn_diLagrangian r₁ r₂ hc).exists

/-- Any global minimizer of `u ↦ diLagrangian r₁ r₂ u c` for `c ≥ 0` equals
`diMinimizer r₁ r₂ c`. -/
theorem eq_diMinimizer_of_isMinOn {r₁ r₂ c : ℝ} (hc : 0 ≤ c) {u : L2Unit}
    (hu : IsMinOn (fun v ↦ diLagrangian r₁ r₂ v c) Set.univ u) : u = diMinimizer r₁ r₂ c :=
  (existsUnique_isMinOn_diLagrangian r₁ r₂ hc).unique hu (diMinimizer_isMinOn r₁ r₂ hc)

/-- Quadratic growth of `u ↦ diLagrangian r₁ r₂ u c` around `diMinimizer r₁ r₂ c` for `c ≥ 0`. -/
theorem diLagrangian_quadratic_growth (r₁ r₂ : ℝ) {c : ℝ} (hc : 0 ≤ c) (u : L2Unit) :
    (1 / 2 : ℝ) * ‖u - diMinimizer r₁ r₂ c‖ ^ 2 ≤
      diLagrangian r₁ r₂ u c - diLagrangian r₁ r₂ (diMinimizer r₁ r₂ c) c := by
  have hclarke := (VariationalAnalysis.strongConvexOn_univ_iff_isClarkeStronglyConvexOn
    fun v ↦ VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt
      (convexOn_diLagrangian r₁ r₂ hc)
      ((continuous_diLagrangian r₁ r₂ c).continuousAt (x := v))).mp
    (strongConvexOn_diLagrangian r₁ r₂ hc)
  have h0 : (0 : L2Unit) ∈ VariationalAnalysis.clarkeGradSubdiff
      (fun v ↦ diLagrangian r₁ r₂ v c) (diMinimizer r₁ r₂ c) :=
    VariationalAnalysis.zero_mem_clarkeGradSubdiff_of_isLocalMin
      ((diMinimizer_isMinOn r₁ r₂ hc).isLocalMin univ_mem)
  have hineq := hclarke (diMinimizer r₁ r₂ c) (mem_univ _) u (mem_univ _) 0 h0
  rw [inner_zero_left, add_zero] at hineq; linarith

/-- For `c ≥ 0`, `diMinimizer r₁ r₂ c` belongs to `Optimization.penaltyMinSet`. -/
theorem diMinimizer_mem_penaltyMinSet (r₁ r₂ : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    diMinimizer r₁ r₂ c ∈ Optimization.penaltyMinSet diPhi (diH r₁ r₂) diPenaltySigma c := by
  rw [Optimization.mem_penaltyMinSet_iff]
  simpa only [diLagrangian_def] using diMinimizer_isMinOn r₁ r₂ hc

/-- For `c ≥ 0`, the dual value `diDualFun r₁ r₂ c` equals `diLagrangian` at `diMinimizer`. -/
theorem diDualFun_eq_diLagrangian_diMinimizer (r₁ r₂ : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    diDualFun r₁ r₂ c = diLagrangian r₁ r₂ (diMinimizer r₁ r₂ c) c := by
  rw [diDualFun_def, diLagrangian_def]
  exact Optimization.penaltyDualFun_eq_of_isMinOn
    (by simpa only [diLagrangian_def] using diMinimizer_isMinOn r₁ r₂ hc)

private lemma affineL2_eq_neg_smul_gammaL2_sub_smul_oneL2 (c α₁ α₂ : ℝ) :
    affineL2 (c * α₁) (-c * (α₁ + α₂)) = -((c * α₁) • gammaL2 + (c * α₂) • oneL2) := by
  rw [affineL2_eq_smul_gammaL2_add_smul_oneL2, show c * α₁ + -c * (α₁ + α₂) = -(c * α₂) by ring,
    neg_smul, neg_smul, neg_add]

/-- **Lemma 3.1(ii)** (\eqref{eq:minimizernCarUnconstr}): for `c ≥ 0`, the unique minimizer
`diMinimizer r₁ r₂ c` has the affine form `affineL2 (c * α₁) (-c * (α₁ + α₂))` for a valid
subgradient multiplier pair `IsSubgradAlpha r₁ r₂ (diMinimizer r₁ r₂ c) α₁ α₂`. -/
theorem exists_isSubgradAlpha_diMinimizer_eq (r₁ r₂ : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ∃ α₁ α₂ : ℝ, IsSubgradAlpha r₁ r₂ (diMinimizer r₁ r₂ c) α₁ α₂ ∧
      diMinimizer r₁ r₂ c = affineL2 (c * α₁) (-c * (α₁ + α₂)) := by
  have h0 : (0 : L2Unit) ∈ VariationalAnalysis.clarkeGradSubdiff
      (fun v ↦ diLagrangian r₁ r₂ v c) (diMinimizer r₁ r₂ c) :=
    VariationalAnalysis.zero_mem_clarkeGradSubdiff_of_isLocalMin
      ((diMinimizer_isMinOn r₁ r₂ hc).isLocalMin univ_mem)
  obtain ⟨α₁, α₂, hα, hsum⟩ := (mem_clarkeGradSubdiff_diLagrangian_iff hc).mp h0
  refine ⟨α₁, α₂, hα, ?_⟩
  rw [affineL2_eq_neg_smul_gammaL2_sub_smul_oneL2]
  exact eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact hsum.symm)

/-- Strict-positivity specialization of Lemma 3.1(ii) (`0 < c`). -/
theorem exists_isSubgradAlpha_diMinimizer_eq_of_pos (r₁ r₂ : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ α₁ α₂ : ℝ, IsSubgradAlpha r₁ r₂ (diMinimizer r₁ r₂ c) α₁ α₂ ∧
      diMinimizer r₁ r₂ c = affineL2 (c * α₁) (-c * (α₁ + α₂)) :=
  exists_isSubgradAlpha_diMinimizer_eq r₁ r₂ hc.le

/-- Necessary and sufficient first-order characterization of `diMinimizer r₁ r₂ c` for `c ≥ 0`:
`u = diMinimizer r₁ r₂ c` iff there exist multipliers `IsSubgradAlpha r₁ r₂ u α₁ α₂` such that
`u = affineL2 (c * α₁) (-c * (α₁ + α₂))`. -/
theorem eq_diMinimizer_iff_exists_isSubgradAlpha {r₁ r₂ c : ℝ} (hc : 0 ≤ c) {u : L2Unit} :
    u = diMinimizer r₁ r₂ c ↔ ∃ α₁ α₂ : ℝ, IsSubgradAlpha r₁ r₂ u α₁ α₂ ∧
      u = affineL2 (c * α₁) (-c * (α₁ + α₂)) := by
  constructor
  · rintro rfl; exact exists_isSubgradAlpha_diMinimizer_eq r₁ r₂ hc
  · rintro ⟨α₁, α₂, hα, hu⟩
    have hsub : (0 : L2Unit) ∈ VariationalAnalysis.clarkeGradSubdiff
        (fun v ↦ diLagrangian r₁ r₂ v c) u := by
      rw [show (0 : L2Unit) = u + (c * α₁) • gammaL2 + (c * α₂) • oneL2 by
        rw [hu, affineL2_eq_neg_smul_gammaL2_sub_smul_oneL2]; abel]
      exact mem_clarkeGradSubdiff_diLagrangian_of_isSubgradAlpha hc hα
    rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn
      (convexOn_diLagrangian r₁ r₂ hc) (continuous_diLagrangian r₁ r₂ c).continuousAt] at hsub
    exact eq_diMinimizer_of_isMinOn hc fun y _ ↦ by simpa [inner_zero_left] using hsub y

/-- Non-vacuity check (Remark 3.2): for `(r₁, r₂) = (0, 0)` and any `c ≥ 0`,
`diMinimizer 0 0 c = 0`. -/
theorem diMinimizer_zero_zero {c : ℝ} (hc : 0 ≤ c) : diMinimizer 0 0 c = 0 := by
  symm
  rw [eq_diMinimizer_iff_exists_isSubgradAlpha hc]
  refine ⟨0, 0, ?_, by simp [affineL2_zero_zero]⟩
  have h1 : diH1 0 (0 : L2Unit) = 0 := by
    rw [diH1_def, diLambda1_eq_inner_gammaL2, inner_zero_left, add_zero]
  have h2 : diH2 0 (0 : L2Unit) = 0 := by
    rw [diH2_def, diLambda2_eq_inner_oneL2, inner_zero_left, add_zero]
  simp [isSubgradAlpha_iff, h1, h2]

/-- Non-degenerate witness: for `(r₁, r₂) = (1, 1)` and `c = 1 / 2`, the minimizer is
`affineL2 (1 / 2) (-1) ≠ 0`. -/
theorem diMinimizer_one_one_half :
    diMinimizer 1 1 (1 / 2) = affineL2 (1 / 2) (-1) ∧ diMinimizer 1 1 (1 / 2) ≠ 0 := by
  have heq : affineL2 (1 / 2) (-1) = diMinimizer 1 1 (1 / 2) := by
    rw [eq_diMinimizer_iff_exists_isSubgradAlpha (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine ⟨1, 1, ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
      fun _ ↦ (signFun_of_pos (by rw [diH1_affineL2]; norm_num)).symm,
      fun _ ↦ (signFun_of_pos (by rw [diH2_affineL2]; norm_num)).symm⟩, by norm_num⟩
  refine ⟨heq.symm, fun hz ↦ ?_⟩
  rw [← heq, ← affineL2_zero_zero, affineL2_eq_iff] at hz; norm_num at hz

end Papers.arxiv_2606_06756
