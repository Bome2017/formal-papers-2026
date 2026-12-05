module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao Luiz de Oliveira Madeira, Marcel
   Ortgiese, Sarah Penington, "Can deleterious mutations surf deterministic population waves?",
   arXiv:2607.12864, https://arxiv.org/abs/2607.12864. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12864.BrownianEstimates
public import Papers.arxiv_2607_12864.ClassicalToDuhamel
public import Papers.arxiv_2607_12864.HeatEstimates

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spatial Muller's Ratchet: Parabolic Feynman–Kac Representation Formula

Parabolic Feynman–Kac representation formula under standard Lean axioms for bounded
$\mathscr{C}^{1,2}((0, \infty) \times \mathbb{R})$ solutions to
$\partial_t v = \frac{m}{2} \Delta v + G v + H$ with $L_\infty(\mathbb{R})$ initial data
attained at continuity points (`arXiv:2607.12864`):
* `feynman_kac_formula` (Proposition 7.1, `\label{Paper02_general_version_feynman_kac}`):
  parabolic Feynman–Kac expectation formula over `[0, t]` (`0 ≤ t ≤ T`).

-/

public section

noncomputable section

namespace Papers.arxiv_2607_12864

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Scalar Duhamel Identity and Feynman–Kac Path Functional -/

private lemma duhamel_scalar_identity {s : ℝ} (hs : 0 ≤ s) (a : ℝ) {q h : ℝ → ℝ}
    (hq : ContinuousOn q (Icc 0 s)) (hh : ContinuousOn h (Icc 0 s)) :
    a * exp (∫ τ in Icc (0 : ℝ) s, q τ) +
        (∫ τ in Icc (0 : ℝ) s, h τ * exp (∫ θ in Icc (0 : ℝ) τ, q θ)) =
      a + ∫ r in Icc (0 : ℝ) s, (q r * (a * exp (∫ τ in Icc r s, q τ) +
        ∫ τ in Icc r s, h τ * exp (∫ θ in Icc r τ, q θ)) + h r) := by
  let cl : ℝ → ℝ := fun u ↦ max 0 (min s u)
  have hcl_cont : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  have hcl_mem (u : ℝ) : cl u ∈ Icc (0 : ℝ) s := ⟨le_max_left _ _, max_le hs (min_le_left _ _)⟩
  have hcl_eq {u : ℝ} (hu : u ∈ Icc (0 : ℝ) s) : cl u = u := by
    simp [cl, min_eq_right hu.2, max_eq_right hu.1]
  let qe : ℝ → ℝ := fun u ↦ q (cl u)
  let he : ℝ → ℝ := fun u ↦ h (cl u)
  have hqe : Continuous qe := hq.comp_continuous hcl_cont hcl_mem
  have hhe : Continuous he := hh.comp_continuous hcl_cont hcl_mem
  have hset_eq (f fe : ℝ → ℝ) {u v : ℝ} (huv : u ≤ v) (hu : 0 ≤ u) (hv : v ≤ s)
      (heq : ∀ w ∈ Icc (0 : ℝ) s, fe w = f w) : ∫ τ in Icc u v, f τ = ∫ τ in u..v, fe τ := by
    rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le huv]
    exact setIntegral_congr_fun measurableSet_Ioc fun w hw ↦
      (heq w ⟨hu.trans hw.1.le, hw.2.trans hv⟩).symm
  let Q : ℝ → ℝ := fun r ↦ ∫ τ in (0 : ℝ)..r, qe τ
  have hdQ (r : ℝ) : HasDerivAt Q (qe r) r :=
    intervalIntegral.integral_hasDerivAt_right (hqe.intervalIntegrable 0 r)
      hqe.aestronglyMeasurable.stronglyMeasurableAtFilter hqe.continuousAt
  have hcQ : Continuous Q := continuous_iff_continuousAt.mpr fun r ↦ (hdQ r).continuousAt
  let gJ : ℝ → ℝ := fun τ ↦ he τ * exp (Q τ)
  have hcgJ : Continuous gJ := hhe.mul (Real.continuous_exp.comp hcQ)
  let J : ℝ → ℝ := fun r ↦ ∫ τ in r..s, gJ τ
  have hdJ (r : ℝ) : HasDerivAt J (-gJ r) r :=
    intervalIntegral.integral_hasDerivAt_left (hcgJ.intervalIntegrable r s)
      hcgJ.aestronglyMeasurable.stronglyMeasurableAtFilter hcgJ.continuousAt
  let Φ : ℝ → ℝ := fun r ↦ exp (-Q r) * (a * exp (Q s) + J r)
  have hdΦ (r : ℝ) : HasDerivAt Φ (-(qe r * Φ r + he r)) r := by
    refine (((hdQ r).neg.exp).mul ((hasDerivAt_const r _).add (hdJ r))).congr_deriv ?_
    have hexp0 : exp (-Q r) * exp (Q r) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    dsimp [Φ, gJ]; linear_combination -he r * hexp0
  have hexp_sub (u v c : ℝ) : exp (-u) * (c * exp v) = c * exp (v - u) := by
    rw [mul_left_comm, ← exp_add, neg_add_eq_sub]
  have hΦ_eq {r : ℝ} (hr : r ∈ Icc (0 : ℝ) s) :
      Φ r = a * exp (∫ τ in Icc r s, q τ) + ∫ τ in Icc r s, h τ * exp (∫ θ in Icc r τ, q θ) := by
    have hQsub {u : ℝ} : Q u - Q r = ∫ τ in r..u, qe τ := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hqe.intervalIntegrable (μ := volume) 0 r) (hqe.intervalIntegrable (μ := volume) r u)
      dsimp [Q]; linarith
    have h1 : exp (-Q r) * (a * exp (Q s)) = a * exp (∫ τ in Icc r s, q τ) := by
      rw [hexp_sub, hQsub, ← hset_eq q qe hr.2 hr.1 le_rfl fun w hw ↦ by simp [qe, hcl_eq hw]]
    have h2 : exp (-Q r) * J r = ∫ τ in Icc r s, h τ * exp (∫ θ in Icc r τ, q θ) := by
      dsimp [J]; rw [← intervalIntegral.integral_const_mul, integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le hr.2]
      refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
      dsimp [gJ]; rw [hexp_sub, hQsub,
        ← hset_eq q qe hτ.1.le hr.1 hτ.2 fun w hw ↦ by simp [qe, hcl_eq hw],
        show he τ = h τ by simp [he, hcl_eq ⟨hr.1.trans hτ.1.le, hτ.2⟩]]
    dsimp [Φ]; rw [mul_add, h1, h2]
  have hcΦ : Continuous Φ := (Real.continuous_exp.comp hcQ.neg).mul
    (continuous_const.add (continuous_iff_continuousAt.mpr fun r ↦ (hdJ r).continuousAt))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
    (fun r _ ↦ hdΦ r) ((hqe.mul hcΦ |>.add hhe).neg.intervalIntegrable 0 s)
  rw [intervalIntegral.integral_neg, show Φ s = a by simp [Φ, J, hexp_sub], hΦ_eq ⟨le_rfl, hs⟩,
    ← hset_eq (fun r ↦ q r * (a * exp (∫ τ in Icc r s, q τ) +
      ∫ τ in Icc r s, h τ * exp (∫ θ in Icc r τ, q θ)) + h r)
      (fun r ↦ qe r * Φ r + he r) hs le_rfl le_rfl fun r hr ↦ by
        rw [← hΦ_eq hr]; simp [qe, he, hcl_eq hr]] at hftc
  linarith

private def fkTail (tEnd : ℝ) (G H : ℝ → ℝ → ℝ) (g₀ : ℝ → ℝ) (r s : ℝ) (γ : C(ℝ≥0, ℝ)) : ℝ :=
  g₀ (brownianCoord s γ) * exp (∫ τ in Icc r s, G (tEnd - τ) (brownianCoord τ γ)) +
    ∫ τ in Icc r s, H (tEnd - τ) (brownianCoord τ γ) *
      exp (∫ θ in Icc r τ, G (tEnd - θ) (brownianCoord θ γ))

private def fkIntegrand (t₀ : ℝ) (G H : ℝ → ℝ → ℝ) (g₀ : ℝ → ℝ) (s : ℝ)
    (γ : C(ℝ≥0, ℝ)) : ℝ := fkTail (t₀ + s) G H g₀ 0 s γ

private def fkValue (m t₀ : ℝ) (G H : ℝ → ℝ → ℝ) (g₀ : ℝ → ℝ) (s x : ℝ) : ℝ :=
  ∫ ω, fkIntegrand t₀ G H g₀ s ω ∂brownianMeasure m x

private lemma continuous_slice_pos {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Ioi 0 ×ˢ univ)) {t : ℝ} (ht : 0 < t) :
    Continuous (F t) :=
  hF.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ ⟨mem_Ioi.mpr ht, trivial⟩

private lemma continuousOn_timeSub_brownianCoord {S : Set ℝ} (tEnd : ℝ) (γ : C(ℝ≥0, ℝ))
    {F : ℝ → ℝ → ℝ} (hF : ContinuousOn (Function.uncurry F) (Ioi 0 ×ˢ univ))
    (hS : ∀ τ ∈ S, τ < tEnd) : ContinuousOn (fun τ ↦ F (tEnd - τ) (brownianCoord τ γ)) S :=
  hF.comp ((continuous_const.sub continuous_id).prodMk
    (γ.continuous.comp continuous_real_toNNReal)).continuousOn
    fun τ hτ ↦ ⟨mem_Ioi.mpr (sub_pos.mpr (hS τ hτ)), trivial⟩

private lemma abs_setIntegral_Icc_le {u : ℝ} (C : ℝ) (hu : 0 ≤ u) {f : ℝ → ℝ}
    (hf : ∀ θ ∈ Icc (0 : ℝ) u, |f θ| ≤ C) : |∫ θ in Icc (0 : ℝ) u, f θ| ≤ C * u := by
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := C) isCompact_Icc.measure_lt_top
    fun θ hθ ↦ ?_).trans_eq ?_
  · rw [Real.norm_eq_abs]; exact hf θ hθ
  · rw [Real.volume_real_Icc_of_le hu, sub_zero]

private lemma indicator_mul_add {α : Type*} (S : Set α) (f g h : α → ℝ) :
    S.indicator (fun a ↦ f a * g a + h a) =
      fun a ↦ S.indicator f a * S.indicator g a + S.indicator h a := by
  ext a; by_cases ha : a ∈ S <;> simp [ha]

private lemma measurable_indicator_posTime {α : Type*} [MeasurableSpace α]
    {F : ℝ → ℝ → ℝ} (hF : ContinuousOn (Function.uncurry F) (Ioi 0 ×ˢ univ))
    {S : Set α} (hS : MeasurableSet S) {τ z : α → ℝ} (hτ : Measurable τ) (hz : Measurable z)
    (hpos : ∀ a ∈ S, 0 < τ a) : Measurable (S.indicator (fun a ↦ F (τ a) (z a))) := by
  have heq : S.indicator (fun a ↦ F (τ a) (z a)) = S.indicator (fun a ↦
      (Ioi (0 : ℝ) ×ˢ univ).indicator (Function.uncurry F) (τ a, z a)) := by
    ext a; by_cases ha : a ∈ S
    · have hmem : (τ a, z a) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := ⟨mem_Ioi.mpr (hpos a ha), trivial⟩
      rw [indicator_of_mem ha, indicator_of_mem ha, indicator_of_mem hmem,
        Function.uncurry_apply_pair]
    · rw [indicator_of_notMem ha, indicator_of_notMem ha]
  exact heq ▸ ((measurable_indicator_of_continuousOn_isOpen (isOpen_Ioi.prod isOpen_univ) hF).comp
    (hτ.prodMk hz)).indicator hS

private lemma measurable_brownianCoord_pair :
    Measurable (fun p : C(ℝ≥0, ℝ) × ℝ ↦ brownianCoord p.2 p.1) :=
  (continuous_eval.comp (continuous_fst.prodMk
    (continuous_real_toNNReal.comp continuous_snd))).measurable

private lemma measurable_uncurry_scaleShiftPath (m : ℝ) :
    Measurable (fun p : ℝ × C(ℝ≥0, ℝ) ↦ scaleShiftPath m p.1 p.2) :=
  (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun u _ ↦
    measurable_fst.add
      (measurable_const.mul ((ContinuousMap.measurable_eval u).comp measurable_snd))

private lemma measurable_indicator_fkTail {α : Type*} [MeasurableSpace α] {G H : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Ioi 0 ×ˢ univ))
    (hH : ContinuousOn (Function.uncurry H) (Ioi 0 ×ˢ univ)) {g₀ : ℝ → ℝ} (hg₀ : Continuous g₀)
    {tEnd r s : α → ℝ} (htEnd : Measurable tEnd) (hr : Measurable r) (hs : Measurable s)
    {γ : α → C(ℝ≥0, ℝ)} (hγ : Measurable γ) {S : Set α} (hS : MeasurableSet S)
    (hlt : ∀ a ∈ S, s a < tEnd a) :
    Measurable (S.indicator (fun a ↦ fkTail (tEnd a) G H g₀ (r a) (s a) (γ a))) := by
  let U : Set (ℝ × ℝ) := Ioi 0 ×ˢ univ
  have hGp_m := measurable_indicator_of_continuousOn_isOpen (isOpen_Ioi.prod isOpen_univ) hG
  have hHp_m := measurable_indicator_of_continuousOn_isOpen (isOpen_Ioi.prod isOpen_univ) hH
  have hcoord_m : Measurable (fun p : α × ℝ ↦ brownianCoord p.2 (γ p.1)) :=
    measurable_brownianCoord_pair.comp ((hγ.comp measurable_fst).prodMk measurable_snd)
  let FG : α → ℝ → ℝ := fun a τ ↦
    U.indicator (Function.uncurry G) (tEnd a - τ, brownianCoord τ (γ a))
  have hFG_m : Measurable (Function.uncurry FG) :=
    hGp_m.comp (((htEnd.comp measurable_fst).sub measurable_snd).prodMk hcoord_m)
  let intG : α × ℝ → ℝ := fun q ↦ ∫ θ in Icc (r q.1) q.2, FG q.1 θ
  have hintG_m : Measurable intG := measurable_setIntegral_Icc (hr.comp measurable_fst)
    measurable_snd (hFG_m.comp (measurable_fst.fst.prodMk measurable_snd))
  let FH : α → ℝ → ℝ := fun a τ ↦
    U.indicator (Function.uncurry H) (tEnd a - τ, brownianCoord τ (γ a)) * exp (intG (a, τ))
  have hFH_m : Measurable (Function.uncurry FH) :=
    (hHp_m.comp (((htEnd.comp measurable_fst).sub measurable_snd).prodMk hcoord_m)).mul
      hintG_m.exp
  let fkM : α → ℝ := fun a ↦
    g₀ (brownianCoord (s a) (γ a)) * exp (intG (a, s a)) + ∫ τ in Icc (r a) (s a), FH a τ
  have hfkM_m : Measurable fkM :=
    ((hg₀.measurable.comp (measurable_brownianCoord_pair.comp (hγ.prodMk hs))).mul
      (hintG_m.comp (measurable_id.prodMk hs)).exp).add (measurable_setIntegral_Icc hr hs hFH_m)
  have heq :
      S.indicator (fun a ↦ fkTail (tEnd a) G H g₀ (r a) (s a) (γ a)) = S.indicator fkM := by
    ext a; by_cases ha : a ∈ S
    · rw [indicator_of_mem ha, indicator_of_mem ha]
      have hU {u : ℝ} (hu : u ≤ s a) : (tEnd a - u, brownianCoord u (γ a)) ∈ U :=
        ⟨mem_Ioi.mpr (sub_pos.mpr (hu.trans_lt (hlt a ha))), trivial⟩
      dsimp only [fkTail, fkM, intG, FH, FG]; congr 1
      · congr 2; exact setIntegral_congr_fun measurableSet_Icc fun τ hτ ↦ by
          rw [indicator_of_mem (hU hτ.2)]; rfl
      · refine setIntegral_congr_fun measurableSet_Icc fun τ hτ ↦ ?_
        rw [indicator_of_mem (hU hτ.2) (Function.uncurry H)]; congr 2
        exact setIntegral_congr_fun measurableSet_Icc fun θ hθ ↦ by
          rw [indicator_of_mem (hU (hθ.2.trans hτ.2))]; rfl
    · rw [indicator_of_notMem ha, indicator_of_notMem ha]
  exact heq ▸ hfkM_m.indicator hS

private lemma measurable_fkIntegrand {t₀ : ℝ} (ht₀ : 0 < t₀) {G H : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Ioi 0 ×ˢ univ))
    (hH : ContinuousOn (Function.uncurry H) (Ioi 0 ×ˢ univ))
    {g₀ : ℝ → ℝ} (hg₀ : Continuous g₀) (s : ℝ) : Measurable (fkIntegrand t₀ G H g₀ s) := by
  unfold fkIntegrand
  simpa using measurable_indicator_fkTail hG hH hg₀ (measurable_const (a := t₀ + s))
    (measurable_const (a := (0 : ℝ))) (measurable_const (a := s)) measurable_id .univ
    (fun _ _ ↦ by linarith)

private lemma fkIntegrand_meas_and_bdd {t₀ s S M : ℝ} (ht₀ : 0 < t₀) (hs : s ∈ Icc (0 : ℝ) S)
    (hM : 0 ≤ M) {G H : ℝ → ℝ → ℝ} (hG : ContinuousOn (Function.uncurry G) (Ioi 0 ×ˢ univ))
    (hH : ContinuousOn (Function.uncurry H) (Ioi 0 ×ˢ univ)) {g₀ : ℝ → ℝ} (hg₀ : Continuous g₀)
    (hGH : ∀ τ ∈ Icc t₀ (t₀ + s), ∀ y : ℝ, |G τ y| ≤ M ∧ |H τ y| ≤ M)
    (hg₀_bdd : ∀ y : ℝ, |g₀ y| ≤ M) :
    Measurable (fkIntegrand t₀ G H g₀ s) ∧
      ∀ γ : C(ℝ≥0, ℝ), |fkIntegrand t₀ G H g₀ s γ| ≤ (M + M * S) * exp (M * S) := by
  refine ⟨measurable_fkIntegrand ht₀ hG hH hg₀ s, fun γ ↦ ?_⟩
  have hGH_on (u : ℝ) (hu : u ∈ Icc (0 : ℝ) s) :=
    hGH (t₀ + s - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ (brownianCoord u γ)
  have hexp_le {u : ℝ} (hu : u ∈ Icc (0 : ℝ) s) :
      exp (∫ θ in Icc (0 : ℝ) u, G (t₀ + s - θ) (brownianCoord θ γ)) ≤ exp (M * S) :=
    exp_le_exp.mpr ((le_abs_self _).trans ((abs_setIntegral_Icc_le M hu.1 fun θ hθ ↦
      (hGH_on θ ⟨hθ.1, hθ.2.trans hu.2⟩).1).trans
      (mul_le_mul_of_nonneg_left (hu.2.trans hs.2) hM)))
  rw [fkIntegrand, fkTail]
  have h1 : |g₀ (brownianCoord s γ) *
      exp (∫ τ in Icc (0 : ℝ) s, G (t₀ + s - τ) (brownianCoord τ γ))| ≤ M * exp (M * S) := by
    rw [abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul (hg₀_bdd _) (hexp_le ⟨hs.1, le_rfl⟩) (exp_pos _).le hM
  have h2 : |∫ τ in Icc (0 : ℝ) s, H (t₀ + s - τ) (brownianCoord τ γ) *
      exp (∫ θ in Icc (0 : ℝ) τ, G (t₀ + s - θ) (brownianCoord θ γ))| ≤
      (M * S) * exp (M * S) := by
    refine (abs_setIntegral_Icc_le (M * exp (M * S)) hs.1 fun τ hτ ↦ ?_).trans ?_
    · rw [abs_mul, abs_of_pos (exp_pos _)]
      exact mul_le_mul (hGH_on τ hτ).2 (hexp_le hτ) (exp_pos _).le hM
    · rw [show M * exp (M * S) * s = (M * s) * exp (M * S) by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs.2 hM) (exp_pos _).le
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma fkTail_shift {t₀ s r : ℝ} (hr : r ≤ s) {G H : ℝ → ℝ → ℝ} {g₀ : ℝ → ℝ}
    {γ₁ γ₂ : C(ℝ≥0, ℝ)} (hpath : ∀ u, r ≤ u → brownianCoord u γ₁ = brownianCoord (u - r) γ₂) :
    fkTail (t₀ + s) G H g₀ r s γ₁ = fkIntegrand t₀ G H g₀ (s - r) γ₂ := by
  have hs_eq : Icc r s = Icc r (r + (s - r)) := by congr 1; ring
  rw [fkTail, fkIntegrand, fkTail]; congr 1
  · rw [hpath s hr]; congr 2; rw [hs_eq, setIntegral_Icc_add_left r (s - r)]
    refine setIntegral_congr_fun measurableSet_Icc fun τ hτ ↦ ?_
    rw [hpath (r + τ) (by linarith [hτ.1]), add_sub_cancel_left]; congr 1; ring
  · rw [hs_eq, setIntegral_Icc_add_left r (s - r)]
    refine setIntegral_congr_fun measurableSet_Icc fun τ hτ ↦ ?_
    rw [hpath (r + τ) (by linarith [hτ.1]), add_sub_cancel_left]; congr 1
    · congr 1; ring
    · congr 1; rw [setIntegral_Icc_add_left r τ]
      refine setIntegral_congr_fun measurableSet_Icc fun θ hθ ↦ ?_
      rw [hpath (r + θ) (by linarith [hθ.1]), add_sub_cancel_left]; congr 1; ring

private lemma measurable_indicator_fkValue {m t₀ s : ℝ} (ht₀ : 0 < t₀) {G H : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Ioi 0 ×ˢ univ))
    (hH : ContinuousOn (Function.uncurry H) (Ioi 0 ×ˢ univ)) {g₀ : ℝ → ℝ} (hg₀ : Continuous g₀) :
    Measurable ({p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) s}.indicator
      (Function.uncurry (fkValue m t₀ G H g₀))) := by
  let S3 : Set ((ℝ × ℝ) × C(ℝ≥0, ℝ)) := {q | q.1.1 ∈ Icc (0 : ℝ) s}
  let fn3 : (ℝ × ℝ) × C(ℝ≥0, ℝ) → ℝ :=
    fun q ↦ fkTail (t₀ + q.1.1) G H g₀ 0 q.1.1 (scaleShiftPath m q.1.2 q.2)
  have hS3_m : Measurable (S3.indicator fn3) := measurable_indicator_fkTail hG hH hg₀
    ((measurable_const (a := t₀)).add measurable_fst.fst) (measurable_const (a := (0 : ℝ)))
    measurable_fst.fst ((measurable_uncurry_scaleShiftPath m).comp
      (measurable_fst.snd.prodMk measurable_snd))
    (measurableSet_Icc.preimage measurable_fst.fst) (fun _ _ ↦ by dsimp; linarith)
  have heq : {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) s}.indicator
      (Function.uncurry (fkValue m t₀ G H g₀)) =
      fun p ↦ ∫ ω, S3.indicator fn3 (p, ω) ∂canonicalWienerMeasure := by
    ext ⟨σ, z⟩; by_cases hσ : σ ∈ Icc (0 : ℝ) s
    · rw [indicator_of_mem (s := {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) s}) hσ,
        Function.uncurry_apply_pair, fkValue, brownianMeasure_def,
        integral_map (measurable_scaleShiftPath m z).aemeasurable
          (measurable_fkIntegrand ht₀ hG hH hg₀ σ).aestronglyMeasurable]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      have hmem3 : ((σ, z), ω) ∈ S3 := hσ
      dsimp only; rw [indicator_of_mem hmem3]; rfl
    · rw [indicator_of_notMem (s := {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) s}) hσ]
      have h0 : (fun ω ↦ S3.indicator fn3 ((σ, z), ω)) = 0 :=
        funext fun _ ↦ indicator_of_notMem (s := S3) hσ fn3
      rw [h0, Pi.zero_def, integral_zero]
  exact heq ▸ (hS3_m.stronglyMeasurable.integral_prod_right').measurable

private lemma measurable_fkValue {m t₀ : ℝ} (ht₀ : 0 < t₀) {G H : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Ioi 0 ×ˢ univ))
    (hH : ContinuousOn (Function.uncurry H) (Ioi 0 ×ˢ univ))
    {g₀ : ℝ → ℝ} (hg₀ : Continuous g₀) (σ : ℝ) : Measurable (fkValue m t₀ G H g₀ σ) := by
  have hm := measurable_fkIntegrand ht₀ hG hH hg₀ σ
  have heq : fkValue m t₀ G H g₀ σ =
      fun z ↦ ∫ ω, fkIntegrand t₀ G H g₀ σ (scaleShiftPath m z ω) ∂canonicalWienerMeasure :=
    funext fun z ↦ by
      rw [fkValue, brownianMeasure_def,
        integral_map (measurable_scaleShiftPath m z).aemeasurable hm.aestronglyMeasurable]
  exact heq ▸ ((hm.comp (measurable_uncurry_scaleShiftPath m)).stronglyMeasurable
    |>.integral_prod_right').measurable

/-! ### 2. Pathwise Disintegration and Horizon-<`T` Formula -/

private def fkSlice (m t₀ s : ℝ) (G H : ℝ → ℝ → ℝ) (g₀ : ℝ → ℝ) (x r : ℝ)
    (ω : C(ℝ≥0, ℝ)) : ℝ :=
  G (t₀ + s - r) (brownianCoord r (scaleShiftPath m x ω)) *
      fkTail (t₀ + s) G H g₀ r s (scaleShiftPath m x ω) +
    H (t₀ + s - r) (brownianCoord r (scaleShiftPath m x ω))

private lemma measurable_indicator_fkSlice {m t₀ s : ℝ} (ht₀ : 0 < t₀) {G H : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Ioi 0 ×ˢ univ))
    (hH : ContinuousOn (Function.uncurry H) (Ioi 0 ×ˢ univ))
    {g₀ : ℝ → ℝ} (hg₀ : Continuous g₀) (x : ℝ) :
    Measurable ({p : ℝ × C(ℝ≥0, ℝ) | p.1 ∈ Icc (0 : ℝ) s}.indicator
      (Function.uncurry (fkSlice m t₀ s G H g₀ x))) := by
  let S2 : Set (ℝ × C(ℝ≥0, ℝ)) := {p | p.1 ∈ Icc (0 : ℝ) s}
  have hS2 : MeasurableSet S2 := measurableSet_Icc.preimage measurable_fst
  have hco_m : Measurable (fun p : ℝ × C(ℝ≥0, ℝ) ↦ brownianCoord p.1 (scaleShiftPath m x p.2)) :=
    measurable_brownianCoord_pair.comp
      (((measurable_scaleShiftPath m x).comp measurable_snd).prodMk measurable_fst)
  have hZ_m := measurable_indicator_fkTail (γ := fun p : ℝ × C(ℝ≥0, ℝ) ↦ scaleShiftPath m x p.2)
    hG hH hg₀ (measurable_const (a := t₀ + s)) measurable_fst (measurable_const (a := s))
    ((measurable_scaleShiftPath m x).comp measurable_snd) hS2 (fun _ hp ↦ by linarith [hp.2])
  have hG_m := measurable_indicator_posTime (τ := fun p : ℝ × C(ℝ≥0, ℝ) ↦ t₀ + s - p.1) hG
    hS2 (measurable_const.sub measurable_fst) hco_m (fun _ hp ↦ by linarith [hp.2])
  have hH_m := measurable_indicator_posTime (τ := fun p : ℝ × C(ℝ≥0, ℝ) ↦ t₀ + s - p.1) hH
    hS2 (measurable_const.sub measurable_fst) hco_m (fun _ hp ↦ by linarith [hp.2])
  change Measurable (S2.indicator fun p : ℝ × C(ℝ≥0, ℝ) ↦
    G (t₀ + s - p.1) (brownianCoord p.1 (scaleShiftPath m x p.2)) *
      fkTail (t₀ + s) G H g₀ p.1 s (scaleShiftPath m x p.2) +
    H (t₀ + s - p.1) (brownianCoord p.1 (scaleShiftPath m x p.2)))
  rw [indicator_mul_add]; exact (hG_m.mul hZ_m).add hH_m

private lemma integral_scaleShiftPath_eq_heatSemigroupReal {m r : ℝ} (hm : 0 < m) (hr : 0 ≤ r)
    {g : ℝ → ℝ} (hg : Measurable g) (x : ℝ) :
    (∫ ω, g (brownianCoord r (scaleShiftPath m x ω)) ∂canonicalWienerMeasure) =
      heatSemigroupReal m r g x := by
  rw [← integral_brownianCoord_eq_heatSemigroupReal hm hr x hg.aestronglyMeasurable,
    brownianMeasure_def]
  exact (integral_map (measurable_scaleShiftPath m x).aemeasurable
    (hg.comp (measurable_brownianCoord r)).aestronglyMeasurable).symm

private lemma fkValue_duhamel {m t₀ s : ℝ} (hm : 0 < m) (ht₀ : 0 < t₀) (hs : 0 ≤ s)
    {G H : ℝ → ℝ → ℝ} (hG : ContinuousOn (Function.uncurry G) (Ioi 0 ×ˢ univ))
    (hH : ContinuousOn (Function.uncurry H) (Ioi 0 ×ˢ univ))
    {g₀ : ℝ → ℝ} (hg₀ : Continuous g₀) {M : ℝ} (hM : 0 ≤ M)
    (hGH : ∀ τ ∈ Icc t₀ (t₀ + s), ∀ y : ℝ, |G τ y| ≤ M ∧ |H τ y| ≤ M)
    (hg₀_bdd : ∀ y : ℝ, |g₀ y| ≤ M) (x : ℝ) :
    fkValue m t₀ G H g₀ s x = heatSemigroupReal m s g₀ x +
      ∫ σ in Icc (0 : ℝ) s, heatSemigroupReal m (s - σ)
        (fun y ↦ G (t₀ + σ) y * fkValue m t₀ G H g₀ σ y + H (t₀ + σ) y) x := by
  let Bmax : ℝ := (M + M * s) * exp (M * s)
  have hfk_mb (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) s) := fkIntegrand_meas_and_bdd ht₀ hσ hM hG hH hg₀
    (fun τ hτ y ↦ hGH τ ⟨hτ.1, hτ.2.trans (by linarith [hσ.2])⟩ y) hg₀_bdd
  let P : Measure C(ℝ≥0, ℝ) := canonicalWienerMeasure
  let γx : C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ) := scaleShiftPath m x
  let sliceFn : ℝ → C(ℝ≥0, ℝ) → ℝ := fkSlice m t₀ s G H g₀ x
  have hpath_eq (ω : C(ℝ≥0, ℝ)) : fkIntegrand t₀ G H g₀ s (γx ω) =
      g₀ (brownianCoord s (γx ω)) + ∫ r in Icc (0 : ℝ) s, sliceFn r ω :=
    duhamel_scalar_identity hs _
      (continuousOn_timeSub_brownianCoord (S := Icc (0 : ℝ) s) (t₀ + s) (γx ω) hG
        fun τ hτ ↦ by linarith [hτ.2])
      (continuousOn_timeSub_brownianCoord (S := Icc (0 : ℝ) s) (t₀ + s) (γx ω) hH
        fun τ hτ ↦ by linarith [hτ.2])
  have hslice_m := measurable_indicator_fkSlice (m := m) (s := s) ht₀ hG hH hg₀ x
  have hZ_eq_fk (r : ℝ) (hr : r ∈ Icc (0 : ℝ) s) (ω₁ ω₂ : C(ℝ≥0, ℝ)) (hω₂0 : ω₂ 0 = 0) :
      fkTail (t₀ + s) G H g₀ r s (γx (gluePath r.toNNReal ω₁ ω₂)) =
        fkIntegrand t₀ G H g₀ (s - r) (scaleShiftPath m (brownianCoord r (γx ω₁)) ω₂) :=
    fkTail_shift hr.2 fun u hu ↦ by
      have hle_nn : r.toNNReal ≤ u.toNNReal := Real.toNNReal_le_toNNReal hu
      have hsub_nn : u.toNNReal - r.toNNReal = (u - r).toNNReal := NNReal.eq <| by
        rw [NNReal.coe_sub hle_nn, Real.coe_toNNReal _ (hr.1.trans hu),
          Real.coe_toNNReal _ hr.1, Real.coe_toNNReal _ (sub_nonneg.mpr hu)]
      simp only [γx, brownianCoord_scaleShiftPath, gluePath_apply_of_ge hle_nn, hω₂0, sub_zero,
        hsub_nn]; ring
  have hslice_bd (r : ℝ) (hr : r ∈ Icc (0 : ℝ) s) (ω : C(ℝ≥0, ℝ)) :
      |sliceFn r ω| ≤ M * Bmax + M := by
    let ω_sh : C(ℝ≥0, ℝ) := ⟨fun u ↦ ω (u + r.toNNReal) - ω r.toNNReal, by fun_prop⟩
    have hZ_bd : |fkTail (t₀ + s) G H g₀ r s (γx ω)| ≤ Bmax := by
      have hsh_eq : fkTail (t₀ + s) G H g₀ r s (γx ω) =
          fkIntegrand t₀ G H g₀ (s - r) (scaleShiftPath m (brownianCoord r (γx ω)) ω_sh) :=
        fkTail_shift hr.2 fun u hu ↦ by
          have hadd : (u - r).toNNReal + r.toNNReal = u.toNNReal := by
            rw [← Real.toNNReal_add (sub_nonneg.mpr hu) hr.1, sub_add_cancel]
          simp only [γx, ω_sh, brownianCoord_scaleShiftPath, ContinuousMap.coe_mk, hadd]; ring
      rw [hsh_eq]; exact (hfk_mb (s - r) ⟨sub_nonneg.mpr hr.2, sub_le_self s hr.1⟩).2 _
    have hGH_r := hGH (t₀ + s - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
      (brownianCoord r (γx ω))
    rw [show sliceFn r ω = _ from rfl]
    refine (abs_add_le _ _).trans (add_le_add ?_ hGH_r.2)
    rw [abs_mul]; exact mul_le_mul hGH_r.1 hZ_bd (abs_nonneg _) hM
  have hmem_prod : ∀ᵐ p ∂(volume.restrict (Icc (0 : ℝ) s)).prod P, p.1 ∈ Icc (0 : ℝ) s := by
    rw [← Measure.restrict_univ (μ := P), Measure.prod_restrict]
    exact (ae_restrict_mem (measurableSet_Icc.prod .univ)).mono fun _ hp ↦ hp.1
  have hprod_int : Integrable (Function.uncurry sliceFn)
      ((volume.restrict (Icc (0 : ℝ) s)).prod P) := by
    have : Fact (volume (Icc (0 : ℝ) s) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
    have : IsFiniteMeasure ((volume.restrict (Icc (0 : ℝ) s)).prod P) := inferInstance
    refine (integrable_const (M * Bmax + M)).mono' (hslice_m.aestronglyMeasurable.congr
      (hmem_prod.mono fun p hp ↦ indicator_of_mem
        (s := {q : ℝ × C(ℝ≥0, ℝ) | q.1 ∈ Icc (0 : ℝ) s}) hp _))
      (hmem_prod.mono fun p hp ↦ by rw [Real.norm_eq_abs]; exact hslice_bd p.1 hp p.2)
  have hdisint (r : ℝ) (hr : r ∈ Icc (0 : ℝ) s) :
      ∫ ω, sliceFn r ω ∂P = heatSemigroupReal m r
        (fun y ↦ G (t₀ + s - r) y * fkValue m t₀ G H g₀ (s - r) y + H (t₀ + s - r) y) x := by
    have hr_m : Measurable (sliceFn r) := by
      have hm_ind := hslice_m.comp ((measurable_const (a := r)).prodMk measurable_id)
      have heq_r : sliceFn r = {p : ℝ × C(ℝ≥0, ℝ) | p.1 ∈ Icc (0 : ℝ) s}.indicator
          (Function.uncurry sliceFn) ∘ fun ω ↦ (r, ω) := funext fun ω ↦ by
        have hmem : (r, ω) ∈ {p : ℝ × C(ℝ≥0, ℝ) | p.1 ∈ Icc (0 : ℝ) s} := hr
        simp only [Function.comp_apply, indicator_of_mem hmem, Function.uncurry_apply_pair]
      exact heq_r ▸ hm_ind
    have hr_int : Integrable (sliceFn r) P :=
      (integrable_const (M * Bmax + M)).mono' hr_m.aestronglyMeasurable
        (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hslice_bd r hr ω)
    rw [integral_canonicalWienerMeasure_gluePath r.toNNReal hr_m hr_int]
    have hinner (ω₁ : C(ℝ≥0, ℝ)) :
        (∫ ω₂, sliceFn r (gluePath r.toNNReal ω₁ ω₂) ∂P) =
          G (t₀ + s - r) (brownianCoord r (γx ω₁)) *
            fkValue m t₀ G H g₀ (s - r) (brownianCoord r (γx ω₁)) +
          H (t₀ + s - r) (brownianCoord r (γx ω₁)) := by
      have hae : (fun ω₂ ↦ sliceFn r (gluePath r.toNNReal ω₁ ω₂)) =ᵐ[P] fun ω₂ ↦
          G (t₀ + s - r) (brownianCoord r (γx ω₁)) *
            fkIntegrand t₀ G H g₀ (s - r) (scaleShiftPath m (brownianCoord r (γx ω₁)) ω₂) +
          H (t₀ + s - r) (brownianCoord r (γx ω₁)) := by
        filter_upwards [isPreBrownianReal_eval_canonicalWienerMeasure.eval_zero_ae_eq_zero]
          with ω₂ hω₂0
        have hat_r : brownianCoord r (γx (gluePath r.toNNReal ω₁ ω₂)) =
            brownianCoord r (γx ω₁) := by simp [γx, gluePath_apply_of_le le_rfl]
        change G (t₀ + s - r) (brownianCoord r (γx (gluePath r.toNNReal ω₁ ω₂))) *
            fkTail (t₀ + s) G H g₀ r s (γx (gluePath r.toNNReal ω₁ ω₂)) +
            H (t₀ + s - r) (brownianCoord r (γx (gluePath r.toNNReal ω₁ ω₂))) = _
        rw [hat_r, hZ_eq_fk r hr ω₁ ω₂ hω₂0]
      have hfk_sr := hfk_mb (s - r) ⟨sub_nonneg.mpr hr.2, sub_le_self s hr.1⟩
      have hint_fk : Integrable (fun ω₂ ↦
          fkIntegrand t₀ G H g₀ (s - r) (scaleShiftPath m (brownianCoord r (γx ω₁)) ω₂)) P :=
        (integrable_const Bmax).mono'
          (hfk_sr.1.comp (measurable_scaleShiftPath m _)).aestronglyMeasurable
          (.of_forall fun ω₂ ↦ by rw [Real.norm_eq_abs]; exact hfk_sr.2 _)
      rw [integral_congr_ae hae, integral_add (hint_fk.const_mul _) (integrable_const _),
        integral_const_mul, integral_const, probReal_univ, one_smul, fkValue, brownianMeasure_def,
        integral_map (measurable_scaleShiftPath m _).aemeasurable hfk_sr.1.aestronglyMeasurable]
    have hΨ_m : Measurable
        (fun y ↦ G (t₀ + s - r) y * fkValue m t₀ G H g₀ (s - r) y + H (t₀ + s - r) y) :=
      ((continuous_slice_pos hG (by linarith [hr.2])).measurable.mul
        (measurable_fkValue ht₀ hG hH hg₀ (s - r))).add
        (continuous_slice_pos hH (by linarith [hr.2])).measurable
    rw [integral_congr_ae (.of_forall hinner)]
    exact integral_scaleShiftPath_eq_heatSemigroupReal hm hr.1 hΨ_m x
  rw [fkValue, brownianMeasure_def, integral_map (measurable_scaleShiftPath m x).aemeasurable
    (hfk_mb s ⟨hs, le_rfl⟩).1.aestronglyMeasurable]
  have hint_g0 : Integrable (fun ω ↦ g₀ (brownianCoord s (γx ω))) P :=
    (integrable_const M).mono'
      (hg₀.measurable.comp ((measurable_brownianCoord s).comp
        (measurable_scaleShiftPath m x))).aestronglyMeasurable
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hg₀_bdd _)
  have hint_int : Integrable (fun ω ↦ ∫ r in Icc (0 : ℝ) s, sliceFn r ω) P :=
    hprod_int.swap.integral_prod_left
  rw [integral_congr_ae (.of_forall hpath_eq), integral_add hint_g0 hint_int,
    integral_scaleShiftPath_eq_heatSemigroupReal hm hs hg₀.measurable x,
    ← integral_integral_swap hprod_int]
  congr 1
  rw [setIntegral_congr_fun measurableSet_Icc hdisint,
    ← setIntegral_Icc_sub_left s (fun σ ↦ heatSemigroupReal m (s - σ)
      (fun y ↦ G (t₀ + σ) y * fkValue m t₀ G H g₀ σ y + H (t₀ + σ) y) x)]
  refine setIntegral_congr_fun measurableSet_Icc fun r _ ↦ ?_
  rw [sub_sub_cancel, show t₀ + (s - r) = t₀ + s - r by ring]

private lemma integrableOn_heatSemigroupReal_slice {m s C : ℝ} (hm : 0 < m) (hC : 0 ≤ C)
    {Q : ℝ → ℝ → ℝ}
    (hQ_meas : Measurable ({p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) s}.indicator (Function.uncurry Q)))
    (hQ_bdd : ∀ σ ∈ Icc (0 : ℝ) s, ∀ z : ℝ, |Q σ z| ≤ C) (y : ℝ) :
    IntegrableOn (fun σ ↦ heatSemigroupReal m (s - σ) (Q σ) y) (Icc (0 : ℝ) s) volume := by
  have hK_m : Measurable (fun p : ℝ × ℝ ↦ gaussianKernel m (s - p.1) (y - p.2)) :=
    (measurable_gaussianKernel_pair m).comp
      ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd))
  let KQ : ℝ × ℝ → ℝ := fun p ↦ gaussianKernel m (s - p.1) (y - p.2) *
    {q : ℝ × ℝ | q.1 ∈ Icc (0 : ℝ) s}.indicator (Function.uncurry Q) p
  have hKQ_m : Measurable (fun σ ↦ ∫ z : ℝ, KQ (σ, z)) :=
    (((hK_m.mul hQ_meas).stronglyMeasurable).integral_prod_right').measurable
  have hIco : IntegrableOn (fun σ ↦ heatSemigroupReal m (s - σ) (Q σ) y) (Ico (0 : ℝ) s) volume :=
    (integrableOn_const (C := C) measure_Ico_lt_top.ne).mono'
      (hKQ_m.aestronglyMeasurable.congr ((ae_restrict_mem measurableSet_Ico).mono fun σ hσ ↦ by
        dsimp only; rw [heatSemigroupReal_of_pos (sub_pos.mpr hσ.2)]
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        have hmem : (σ, z) ∈ {q : ℝ × ℝ | q.1 ∈ Icc (0 : ℝ) s} := Ico_subset_Icc_self hσ
        dsimp [KQ]; rw [indicator_of_mem hmem, Function.uncurry_apply_pair]))
      ((ae_restrict_mem measurableSet_Ico).mono fun σ hσ ↦ by
        rw [Real.norm_eq_abs]
        exact norm_heatSemigroupReal_le hm (sub_nonneg.mpr hσ.2.le) hC
          (hQ_bdd σ (Ico_subset_Icc_self hσ)) y)
  exact hIco.congr_set_ae Ico_ae_eq_Icc.symm

private lemma abs_heatSemigroupReal_sub_le {m r C₁ C₂ C : ℝ} (hm : 0 < m) (hr : 0 ≤ r)
    {g₁ g₂ : ℝ → ℝ} (hg₁ : AEStronglyMeasurable g₁ volume) (h₁ : ∀ z, |g₁ z| ≤ C₁)
    (hg₂ : AEStronglyMeasurable g₂ volume) (h₂ : ∀ z, |g₂ z| ≤ C₂)
    (hdiff : ∀ z, |g₁ z - g₂ z| ≤ C) (y : ℝ) :
    |heatSemigroupReal m r g₁ y - heatSemigroupReal m r g₂ y| ≤ C := by
  rcases hr.eq_or_lt with rfl | hrpos
  · rw [heatSemigroupReal_zero, heatSemigroupReal_zero]; exact hdiff y
  · have hsub : heatSemigroupReal m r g₁ y - heatSemigroupReal m r g₂ y =
        heatSemigroupReal m r (fun z ↦ g₁ z - g₂ z) y := by
      rw [heatSemigroupReal_of_pos hrpos, heatSemigroupReal_of_pos hrpos,
        heatSemigroupReal_of_pos hrpos,
        ← integral_sub (integrable_gaussianKernel_mul hm hrpos hg₁ (.of_forall h₁) y)
          (integrable_gaussianKernel_mul hm hrpos hg₂ (.of_forall h₂) y)]
      exact integral_congr_ae (.of_forall fun z ↦ (mul_sub _ _ _).symm)
    rw [hsub]; exact abs_heatSemigroupReal_le hm hrpos (.of_forall hdiff) y

private lemma exists_slab_majorant {S : ℝ} (hS : 0 < S) {G H v : ℝ → ℝ → ℝ}
    (hGH_bdd : ∀ T > 0, ∃ M : ℝ, ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : ℝ, |G t x| ≤ M ∧ |H t x| ≤ M)
    (hv_bdd : ∀ T > 0, ∃ M : ℝ, ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : ℝ, |v t x| ≤ M) :
    ∃ M : ℝ, 1 ≤ M ∧
      (∀ τ ∈ Ioc (0 : ℝ) S, ∀ y : ℝ, |G τ y| ≤ M ∧ |H τ y| ≤ M) ∧
      (∀ τ ∈ Ioc (0 : ℝ) S, ∀ y : ℝ, |v τ y| ≤ M) ∧
      (∀ τ ∈ Ioc (0 : ℝ) S, ∀ y : ℝ, |G τ y * v τ y + H τ y| ≤ M * M + M) := by
  obtain ⟨M₁, hM₁⟩ := hGH_bdd S hS
  obtain ⟨M₂, hM₂⟩ := hv_bdd S hS
  let M : ℝ := max 1 (max M₁ M₂)
  have h1M : M₁ ≤ M := (le_max_left M₁ M₂).trans (le_max_right 1 _)
  have h2M : M₂ ≤ M := (le_max_right M₁ M₂).trans (le_max_right 1 _)
  refine ⟨M, le_max_left _ _, fun τ hτ y ↦ ⟨(hM₁ τ hτ y).1.trans h1M, (hM₁ τ hτ y).2.trans h1M⟩,
    fun τ hτ y ↦ (hM₂ τ hτ y).trans h2M, fun τ hτ y ↦ ?_⟩
  refine (abs_add_le _ _).trans (add_le_add ?_ ((hM₁ τ hτ y).2.trans h1M))
  rw [abs_mul]
  exact mul_le_mul ((hM₁ τ hτ y).1.trans h1M) ((hM₂ τ hτ y).trans h2M)
    (abs_nonneg _) (by positivity)

private lemma feynman_kac_lt_horizon {m : ℝ} (hm : 0 < m) {G H : ℝ → ℝ → ℝ}
    (hG_cont : ContinuousOn (Function.uncurry G) (Ioi (0 : ℝ) ×ˢ univ))
    (hH_cont : ContinuousOn (Function.uncurry H) (Ioi (0 : ℝ) ×ˢ univ))
    (hGH_bdd : ∀ T > 0, ∃ M : ℝ, ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : ℝ, |G t x| ≤ M ∧ |H t x| ≤ M)
    {v : ℝ → ℝ → ℝ} (hv_reg : IsContDiffTimeOneSpaceTwo v)
    (hv_bdd : ∀ T > 0, ∃ M : ℝ, ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : ℝ, |v t x| ≤ M)
    (hv_pde : ∀ t > 0, ∀ x : ℝ,
      deriv (fun s ↦ v s x) t = (m / 2) * deriv (deriv (v t)) x + G t x * v t x + H t x)
    {T t : ℝ} (ht0 : 0 ≤ t) (htT : t < T) (x : ℝ) :
    v T x = ∫ ω, (v (T - t) (brownianCoord t ω) *
        exp (∫ τ in Icc (0 : ℝ) t, G (T - τ) (brownianCoord τ ω)) +
      ∫ τ in Icc (0 : ℝ) t, H (T - τ) (brownianCoord τ ω) *
        exp (∫ θ in Icc (0 : ℝ) τ, G (T - θ) (brownianCoord θ ω))) ∂brownianMeasure m x := by
  let t₀ : ℝ := T - t
  have ht₀ : 0 < t₀ := sub_pos.mpr htT
  obtain ⟨M, hM1, hGH_M, hv_M, hR_bdd⟩ := exists_slab_majorant (by linarith) hGH_bdd hv_bdd
  have hM0 : 0 ≤ M := by linarith
  let R : ℝ → ℝ → ℝ := fun τ y ↦ G τ y * v τ y + H τ y
  have hR_cont : ContinuousOn (Function.uncurry R) (Ioi 0 ×ˢ univ) :=
    (hG_cont.mul hv_reg.continuousOn).add hH_cont
  have hv_duh (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) (y : ℝ) :
      v (t₀ + s) y = heatSemigroupReal m s (v t₀) y +
        ∫ σ in Icc (0 : ℝ) s, heatSemigroupReal m (s - σ) (R (t₀ + σ)) y :=
    classical_to_duhamel hm ht₀ hs.1 hv_reg hR_cont (by positivity)
      (fun τ hτ z ↦ ⟨(hv_M τ ⟨by linarith [hτ.1], by linarith [hτ.2, hs.2]⟩ z).trans
        (by nlinarith), hR_bdd τ ⟨by linarith [hτ.1], by linarith [hτ.2, hs.2]⟩ z⟩)
      (fun τ hτ z ↦ by rw [hv_pde τ hτ z, add_assoc]) y
  have hg₀_cont : Continuous (v t₀) := (hv_reg.contDiff_space t₀ ht₀).continuous
  let w : ℝ → ℝ → ℝ := fkValue m t₀ G H (v t₀)
  have hw_duh (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) (y : ℝ) :
      w s y = heatSemigroupReal m s (v t₀) y +
        ∫ σ in Icc (0 : ℝ) s, heatSemigroupReal m (s - σ)
          (fun z ↦ G (t₀ + σ) z * w σ z + H (t₀ + σ) z) y :=
    fkValue_duhamel hm ht₀ hs.1 hG_cont hH_cont hg₀_cont hM0
      (fun τ hτ z ↦ hGH_M τ ⟨by linarith [hτ.1], by linarith [hτ.2, hs.2]⟩ z)
      (fun z ↦ hv_M t₀ ⟨ht₀, by linarith⟩ z) y
  let Bmax : ℝ := (M + M * t) * exp (M * t)
  have hw_slice_mb (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) t) :
      Measurable (w σ) ∧ ∀ z : ℝ, |w σ z| ≤ Bmax := by
    obtain ⟨_, hbd⟩ := fkIntegrand_meas_and_bdd ht₀ hσ hM0 hG_cont hH_cont hg₀_cont
      (fun τ hτ z ↦ hGH_M τ ⟨by linarith [hτ.1], by linarith [hτ.2, hσ.2]⟩ z)
      (fun z ↦ hv_M t₀ ⟨ht₀, by linarith⟩ z)
    refine ⟨measurable_fkValue ht₀ hG_cont hH_cont hg₀_cont σ, fun z ↦ ?_⟩
    rw [show w σ z = fkValue m t₀ G H (v t₀) σ z from rfl, fkValue, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_const _)
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hbd ω)).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul]
  let B0 : ℝ := M + Bmax
  have hdiff_iter (k : ℕ) : ∀ s ∈ Icc (0 : ℝ) t, ∀ y : ℝ,
      |v (t₀ + s) y - w s y| ≤ B0 * ((M * s) ^ k / (k.factorial : ℝ)) := by
    induction k with
    | zero =>
      intro s hs y; simpa using (abs_sub _ _).trans (add_le_add
        (hv_M (t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ y) ((hw_slice_mb s hs).2 y))
    | succ k ih =>
      intro s hs y
      rw [hv_duh s hs y, hw_duh s hs y, add_sub_add_left_eq_sub]
      let S2 : Set (ℝ × ℝ) := {p | p.1 ∈ Icc (0 : ℝ) s}
      have hS2 : MeasurableSet S2 := measurableSet_Icc.preimage measurable_fst
      let Q2 : ℝ → ℝ → ℝ := fun σ z ↦ G (t₀ + σ) z * w σ z + H (t₀ + σ) z
      have hsh_m {F : ℝ → ℝ → ℝ} (hF : ContinuousOn (Function.uncurry F) (Ioi 0 ×ˢ univ)) :=
        measurable_indicator_posTime (τ := fun p : ℝ × ℝ ↦ t₀ + p.1) hF hS2
          (measurable_const.add measurable_fst) measurable_snd (fun _ hp ↦ by linarith [hp.1])
      have hQ1_int := integrableOn_heatSemigroupReal_slice (m := m) hm (C := M * M + M)
        (by positivity) (hsh_m hR_cont)
        (fun σ hσ z ↦ hR_bdd (t₀ + σ) ⟨by linarith [hσ.1], by linarith [hσ.2, hs.2]⟩ z) y
      have hQ2_meas : Measurable (S2.indicator (Function.uncurry Q2)) := by
        change Measurable (S2.indicator fun p : ℝ × ℝ ↦
          G (t₀ + p.1) p.2 * Function.uncurry w p + H (t₀ + p.1) p.2)
        rw [indicator_mul_add]
        exact ((hsh_m hG_cont).mul
          (measurable_indicator_fkValue ht₀ hG_cont hH_cont hg₀_cont)).add (hsh_m hH_cont)
      have hQ2_bdd (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) s) (z : ℝ) : |Q2 σ z| ≤ M * Bmax + M := by
        have hgh := hGH_M (t₀ + σ) ⟨by linarith [hσ.1], by linarith [hσ.2, hs.2]⟩ z
        refine (abs_add_le _ _).trans (add_le_add ?_ hgh.2)
        rw [abs_mul]
        exact mul_le_mul hgh.1 ((hw_slice_mb σ ⟨hσ.1, hσ.2.trans hs.2⟩).2 z) (abs_nonneg _) hM0
      have hQ2_int := integrableOn_heatSemigroupReal_slice (m := m) hm (by positivity)
        hQ2_meas hQ2_bdd y
      rw [← integral_sub hQ1_int hQ2_int, ← Real.norm_eq_abs]
      let gMaj : ℝ → ℝ := fun σ ↦ M * (B0 * ((M * σ) ^ k / (k.factorial : ℝ)))
      have hgMaj_cont : Continuous gMaj := by dsimp [gMaj]; fun_prop
      refine (norm_integral_le_of_norm_le hgMaj_cont.integrableOn_Icc
        ((ae_restrict_mem measurableSet_Icc).mono fun σ hσ ↦ ?_)).trans_eq ?_
      · have htσ : 0 < t₀ + σ := by linarith [hσ.1]
        have hQ2_sm : AEStronglyMeasurable (Q2 σ) volume :=
          (((continuous_slice_pos hG_cont htσ).measurable.mul
            (hw_slice_mb σ ⟨hσ.1, hσ.2.trans hs.2⟩).1).add
            (continuous_slice_pos hH_cont htσ).measurable).aestronglyMeasurable
        rw [Real.norm_eq_abs]
        refine abs_heatSemigroupReal_sub_le hm (sub_nonneg.mpr hσ.2)
          (continuous_slice_pos hR_cont htσ).aestronglyMeasurable
          (fun z ↦ hR_bdd (t₀ + σ) ⟨htσ, by linarith [hσ.2, hs.2]⟩ z)
          hQ2_sm (hQ2_bdd σ hσ) (fun z ↦ ?_) y
        rw [show R (t₀ + σ) z - Q2 σ z = G (t₀ + σ) z * (v (t₀ + σ) z - w σ z) by
          dsimp [R, Q2]; ring, abs_mul]
        exact mul_le_mul (hGH_M (t₀ + σ) ⟨htσ, by linarith [hσ.2, hs.2]⟩ z).1
          (ih σ ⟨hσ.1, hσ.2.trans hs.2⟩ z) (abs_nonneg _) hM0
      · let Fant : ℝ → ℝ := fun σ ↦ B0 * ((M * σ) ^ (k + 1) / ((k + 1).factorial : ℝ))
        have hd_ant (σ : ℝ) : HasDerivAt Fant (gMaj σ) σ := by
          have hlin : HasDerivAt (fun u ↦ M * u) M σ :=
            ((hasDerivAt_id σ).const_mul M).congr_deriv (mul_one M)
          refine (((hlin.pow (k + 1)).div_const _).const_mul B0).congr_deriv ?_
          have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          dsimp [gMaj]; field_simp [hk1]
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.1,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ ↦ hd_ant σ)
            (hgMaj_cont.intervalIntegrable 0 s)]
        simp [Fant]
  have hzero_diff : v T x - w t x = 0 := by
    have hfac := ((Real.summable_pow_div_factorial (M * t)).tendsto_atTop_zero).const_mul B0
    have hle0 : |v (t₀ + t) x - w t x| ≤ 0 :=
      ge_of_tendsto (by simpa using hfac) (.of_forall fun k ↦ hdiff_iter k t ⟨ht0, le_rfl⟩ x)
    rw [show t₀ + t = T by dsimp [t₀]; ring] at hle0; exact abs_nonpos_iff.mp hle0
  rw [sub_eq_zero.mp hzero_diff]; refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp [w, fkValue, fkIntegrand, fkTail, t₀]
  simp only [show ∀ u, T - t + t - u = T - u from fun _ ↦ by ring]

/-! ### 3. Full Horizon Limit (`t = T`) and Main Feynman–Kac Formula -/

private lemma continuousOn_primitive_setIntegral_Icc {T K : ℝ} {ψ : ℝ → ℝ}
    (hψ_cont : ContinuousOn ψ (Ico (0 : ℝ) T)) (hψ_bdd : ∀ τ ∈ Ico (0 : ℝ) T, |ψ τ| ≤ K) :
    ContinuousOn (fun u ↦ ∫ τ in Icc (0 : ℝ) u, ψ τ) (Icc (0 : ℝ) T) := by
  let g : ℝ → ℝ := (Ico (0 : ℝ) T).indicator ψ
  have hg_int : Integrable g volume := (integrable_indicator_iff measurableSet_Ico).mpr
    ((integrableOn_const (C := K) measure_Ico_lt_top.ne).mono'
      (hψ_cont.aestronglyMeasurable measurableSet_Ico)
      ((ae_restrict_mem measurableSet_Ico).mono fun τ hτ ↦ by
        rw [Real.norm_eq_abs]; exact hψ_bdd τ hτ))
  refine (intervalIntegral.continuous_primitive (fun _ _ ↦ hg_int.intervalIntegrable)
    0).continuousOn.congr fun u hu ↦ ?_
  rw [← Measure.restrict_congr_set Ico_ae_eq_Icc,
    setIntegral_congr_fun measurableSet_Ico fun τ hτ ↦
      (indicator_of_mem (s := Ico (0 : ℝ) T) ⟨hτ.1, hτ.2.trans_le hu.2⟩ ψ).symm,
    Measure.restrict_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le hu.1]

/-- Parabolic Feynman–Kac representation formula for bounded
$\mathscr{C}^{1,2}((0, \infty) \times \mathbb{R})$ solutions to linear inhomogeneous parabolic
equations $\partial_t v = \frac{m}{2} \Delta v + G v + H$ with $L_\infty(\mathbb{R})$ initial data
attained at points of continuity. -/
theorem feynman_kac_formula {m : ℝ} (hm : 0 < m)
    {G H : ℝ → ℝ → ℝ}
    (hG_cont : ContinuousOn (Function.uncurry G) (Ioi (0 : ℝ) ×ˢ univ))
    (hH_cont : ContinuousOn (Function.uncurry H) (Ioi (0 : ℝ) ×ˢ univ))
    (hGH_bdd : ∀ T > 0, ∃ M : ℝ, ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : ℝ, |G t x| ≤ M ∧ |H t x| ≤ M)
    {f : ℝ → ℝ} (hf_lp : MemLp f ⊤ volume)
    (hf_cont : ∃ N : Set ℝ, volume N = 0 ∧ ∀ x ∈ univ \ N, ContinuousAt f x)
    {v : ℝ → ℝ → ℝ} (hv_reg : IsContDiffTimeOneSpaceTwo v)
    (hv_bdd : ∀ T > 0, ∃ M : ℝ, ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : ℝ, |v t x| ≤ M)
    (hv_pde : ∀ t > 0, ∀ x : ℝ,
      deriv (fun s ↦ v s x) t = (m / 2) * deriv (deriv (v t)) x + G t x * v t x + H t x)
    (hv_zero : v 0 = f)
    (hv_init : ∀ x : ℝ, ContinuousAt f x → Tendsto (fun t ↦ v t x) (𝓝[>] 0) (𝓝 (f x)))
    {T t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc (0 : ℝ) T) (x : ℝ) :
    v T x = ∫ ω, (v (T - t) (brownianCoord t ω) *
        exp (∫ τ in Icc (0 : ℝ) t, G (T - τ) (brownianCoord τ ω)) +
      ∫ τ in Icc (0 : ℝ) t, H (T - τ) (brownianCoord τ ω) *
        exp (∫ θ in Icc (0 : ℝ) τ, G (T - θ) (brownianCoord θ ω))) ∂brownianMeasure m x := by
  rcases lt_or_eq_of_le ht.2 with htT | ht_eq
  · exact feynman_kac_lt_horizon hm hG_cont hH_cont hGH_bdd hv_reg hv_bdd hv_pde ht.1 htT x
  · rw [ht_eq]
    rcases eq_or_lt_of_le hT with hT0 | hT_pos
    · rw [← hT0]
      simp only [sub_self, Icc_self, Measure.restrict_singleton, Real.volume_singleton,
        zero_smul, integral_zero_measure, exp_zero, mul_one, add_zero]
      have hae : (fun ω ↦ v 0 (brownianCoord 0 ω)) =ᵐ[brownianMeasure m x] fun _ ↦ v 0 x :=
        (brownianCoord_zero_ae m x).mono fun _ hω ↦ congrArg (v 0) hω
      rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
    · let δn (n : ℕ) : ℝ := min (T / 2) (1 / ((n : ℝ) + 2))
      have hδ_pos (n : ℕ) : 0 < δn n := lt_min (half_pos hT_pos) (by positivity)
      have hδ_le_half (n : ℕ) : δn n ≤ T / 2 := min_le_left _ _
      have hδ_lim : Tendsto δn atTop (𝓝 0) := squeeze_zero (fun n ↦ (hδ_pos n).le)
        (fun _ ↦ min_le_right _ _) (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      let tn (n : ℕ) : ℝ := T - δn n
      have htn_mem (n : ℕ) : tn n ∈ Icc (0 : ℝ) T :=
        ⟨by dsimp [tn]; linarith [hδ_le_half n], by dsimp [tn]; linarith [hδ_pos n]⟩
      have htn_lim : Tendsto tn atTop (𝓝 T) := by simpa [tn] using tendsto_const_nhds.sub hδ_lim
      let Φ (s : ℝ) (ω : C(ℝ≥0, ℝ)) : ℝ := fkTail T G H (v (T - s)) 0 s ω
      have hstep (n : ℕ) : v T x = ∫ ω, Φ (tn n) ω ∂brownianMeasure m x :=
        feynman_kac_lt_horizon hm hG_cont hH_cont hGH_bdd hv_reg hv_bdd hv_pde
          (htn_mem n).1 (by dsimp [tn]; linarith [hδ_pos n]) x
      let S : ℝ := max T 1
      have hTS : T ≤ S := le_max_left T 1
      obtain ⟨M, hM1, hGH_M, hv_M, hR_bdd⟩ :=
        exists_slab_majorant (lt_max_of_lt_right zero_lt_one) hGH_bdd hv_bdd
      have hM0 : 0 ≤ M := by linarith
      have hΦn_mb (n : ℕ) : Measurable (Φ (tn n)) ∧
          ∀ ω : C(ℝ≥0, ℝ), |Φ (tn n) ω| ≤ (M + M * T) * exp (M * T) := by
        have hΦ_eq : Φ (tn n) = fkIntegrand (δn n) G H (v (δn n)) (tn n) := funext fun _ ↦ by
          simp only [Φ, fkIntegrand, show T - tn n = δn n by dsimp [tn]; ring,
            show δn n + tn n = T by dsimp [tn]; ring]
        rw [hΦ_eq]
        exact fkIntegrand_meas_and_bdd (hδ_pos n) (htn_mem n) hM0 hG_cont hH_cont
          (hv_reg.contDiff_space (δn n) (hδ_pos n)).continuous
          (fun τ hτ y ↦ hGH_M τ ⟨by linarith [hδ_pos n, hτ.1],
            by linarith [hτ.2, show δn n + tn n = T by dsimp [tn]; ring, hTS]⟩ y)
          (fun y ↦ hv_M (δn n) ⟨hδ_pos n, (hδ_le_half n).trans (by linarith [hTS])⟩ y)
      have hR_cont : ContinuousOn (Function.uncurry fun τ y ↦ G τ y * v τ y + H τ y)
          (Ioi 0 ×ˢ univ) := (hG_cont.mul hv_reg.continuousOn).add hH_cont
      obtain ⟨N, hN_null, hN_cont⟩ := hf_cont
      have hpre_null : (brownianMeasure m x) (brownianCoord T ⁻¹' N) = 0 :=
        (quasiMeasurePreserving_brownianCoord hm hT_pos x).preimage_null hN_null
      have hae_lim :
          ∀ᵐ ω ∂brownianMeasure m x, Tendsto (fun n ↦ Φ (tn n) ω) atTop (𝓝 (Φ T ω)) := by
        filter_upwards [compl_mem_ae_iff.mpr hpre_null] with ω hω
        have h1S : 1 ≤ S := le_max_right T 1
        have hv_joint := classical_to_duhamel_tendsto_init hm hf_lp ⟨N, hN_null, hN_cont⟩
          hv_reg hR_cont hv_init hM0 (by positivity)
          (fun τ hτ w ↦ ⟨hv_M τ ⟨hτ.1, hτ.2.trans h1S⟩ w, hR_bdd τ ⟨hτ.1, hτ.2.trans h1S⟩ w⟩)
          (fun τ hτ w ↦ by rw [hv_pde τ hτ w, add_assoc])
          (hN_cont (brownianCoord T ω) ⟨trivial, hω⟩)
        have hsub_gt : Tendsto (fun n ↦ T - tn n) atTop (𝓝[>] 0) :=
          (show (fun n ↦ T - tn n) = δn from funext fun _ ↦ by dsimp [tn]; ring) ▸
            tendsto_nhdsWithin_iff.mpr ⟨hδ_lim, .of_forall hδ_pos⟩
        have hv_lim : Tendsto (fun n ↦ v (T - tn n) (brownianCoord (tn n) ω)) atTop
            (𝓝 (v (T - T) (brownianCoord T ω))) := by
          rw [sub_self, hv_zero]
          exact hv_joint.comp (hsub_gt.prodMk
            (((ω.continuous.comp continuous_real_toNNReal).tendsto T).comp htn_lim))
        let ψ₁ : ℝ → ℝ := fun τ ↦ G (T - τ) (brownianCoord τ ω)
        have hψ₁_bdd (τ : ℝ) (hτ : τ ∈ Ico (0 : ℝ) T) : |ψ₁ τ| ≤ M :=
          (hGH_M (T - τ) ⟨sub_pos.mpr hτ.2, (sub_le_self T hτ.1).trans hTS⟩ _).1
        have hΨ₁_cont := continuousOn_primitive_setIntegral_Icc
          (continuousOn_timeSub_brownianCoord (S := Ico (0 : ℝ) T) T ω hG_cont fun _ hτ ↦ hτ.2)
          hψ₁_bdd
        have htn_nhds : Tendsto tn atTop (𝓝[Icc (0 : ℝ) T] T) :=
          tendsto_nhdsWithin_iff.mpr ⟨htn_lim, .of_forall htn_mem⟩
        have hG_lim := (hΨ₁_cont.continuousWithinAt ⟨hT_pos.le, le_rfl⟩).tendsto.comp htn_nhds
        let ψ₂ : ℝ → ℝ := fun τ ↦
          H (T - τ) (brownianCoord τ ω) * exp (∫ θ in Icc (0 : ℝ) τ, ψ₁ θ)
        have hψ₂_cont : ContinuousOn ψ₂ (Ico (0 : ℝ) T) :=
          (continuousOn_timeSub_brownianCoord (S := Ico (0 : ℝ) T) T ω hH_cont
            fun _ hτ ↦ hτ.2).mul
            (Real.continuous_exp.comp_continuousOn (hΨ₁_cont.mono Ico_subset_Icc_self))
        have hψ₂_bdd (τ : ℝ) (hτ : τ ∈ Ico (0 : ℝ) T) : |ψ₂ τ| ≤ M * exp (M * T) := by
          rw [abs_mul, abs_of_pos (exp_pos _)]
          refine mul_le_mul
            (hGH_M (T - τ) ⟨sub_pos.mpr hτ.2, (sub_le_self T hτ.1).trans hTS⟩ _).2
            (exp_le_exp.mpr ((le_abs_self _).trans ((abs_setIntegral_Icc_le M hτ.1 fun θ hθ ↦
              hψ₁_bdd θ ⟨hθ.1, hθ.2.trans_lt hτ.2⟩).trans
              (mul_le_mul_of_nonneg_left hτ.2.le hM0))))
            (exp_pos _).le hM0
        have hΨ₂_cont := continuousOn_primitive_setIntegral_Icc hψ₂_cont hψ₂_bdd
        have hH_lim := (hΨ₂_cont.continuousWithinAt ⟨hT_pos.le, le_rfl⟩).tendsto.comp htn_nhds
        exact (hv_lim.mul (Real.continuous_exp.continuousAt.tendsto.comp hG_lim)).add hH_lim
      have hint_lim := tendsto_integral_of_dominated_convergence
        (fun _ ↦ (M + M * T) * exp (M * T)) (fun n ↦ (hΦn_mb n).1.aestronglyMeasurable)
        (integrable_const _)
        (fun n ↦ .of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact (hΦn_mb n).2 ω) hae_lim
      exact tendsto_nhds_unique (tendsto_const_nhds.congr hstep) hint_lim

end Papers.arxiv_2607_12864
