module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Meikle, Adri Olde Daalhuis,
   "Second-Order Linear $q$-Difference Equations", arXiv:2611.12688 (v1),
   https://arxiv.org/abs/2611.12688v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2611_12688.AnalyticKummer
public import Papers.arxiv_2611_12688.Defs
public import Papers.arxiv_2611_12688.HypergeometricExamples
public import TauCeti.Analysis.SpecialFunctions.QPochhammer

import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.Module.Cardinality
import Papers.arxiv_2611_12688.CauchyHeine
import Papers.arxiv_2611_12688.CoeffBounds
import Papers.arxiv_2611_12688.ExactSolutions
import Papers.arxiv_2611_12688.HyperterminantKernels
import Papers.arxiv_2611_12688.SecondSolution
import Papers.arxiv_2611_12688.StokesMonodromy
import Papers.arxiv_2611_12688.ThetaIdentities

/-!
# Cauchy–Heine Integral Representations on $(0, \infty)$ for ${}_2\phi_0$ (§10)

This module formalizes the Cauchy–Heine integral representation `\eqref{UqCauchyHeine}` for
the $q$-Kummer resummations $\mathrm{U}_{q,E}(a, b; x)$ and $\mathrm{U}_{q,\theta}(a, b; x)$
of ${}_2\phi_0(a, b; -; q, x)$ (`main.tex` L968–1010):

1. **Exact identification of the second solution**: `uSol_twoPhi0_eq_twoPhi0W2Alt_factor` and
   `uSol_twoPhi0_eq_twoPhi0W2_factor` identify $u(z)$ for ${}_2\phi_0$ with the
   $(b q^2 z; q)_\infty {}_1\phi_1(q/a; b q^2 z; q, a q^2 z)$ factor of $w_2(q z)$.
2. **Meromorphic continuation and algebraic decay of $B_q(t / q)$**: `twoPhi1Merom` implements
   Heine's transformation of ${}_2\phi_1(a, b; 0; q, -t)$ away from the poles $-q^{-m}$,
   identifies it globally with `qBorelMerom` (`twoPhi1Merom_eq_qBorelMerom`), and establishes
   algebraic decay on $(0, \infty)$ when $\lVert a \rVert < 1$ and $\lVert b \rVert < 1$
   (`norm_twoPhi1Merom_le_rpow`).
3. **Cauchy–Heine integral on $(0, \infty)$ (`\eqref{UqCauchyHeine}`)**:
   `uKumMeromE_eq_cauchyHeine_Ioi` and `uKumMeromTheta_eq_cauchyHeine_Ioi`.
-/

public section

namespace Papers.arxiv_2611_12688

open Complex Filter MeasureTheory Metric Set
open TauCeti (qPochhammer qPochhammerInf)
open QCalculus (basicHypergeom basicHypergeomTerm phi11 phi21)
open scoped BigOperators Real Topology

/-! ### Common Helpers -/

section Helpers

private lemma q_norm_lt_one_hc {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ‖(q : ℂ)‖ < 1 := by
  simpa [Real.norm_of_nonneg hq0.le] using hq1

private lemma q_ne_zero_hc {q : ℝ} (hq0 : 0 < q) : (q : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr hq0.ne'

private lemma norm_qPochhammer_self_hc {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ‖qPochhammer (q : ℂ) (q : ℂ) n‖ = qPochhammer q q n := by
  rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, norm_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hnn : 0 ≤ 1 - q * q ^ k := by
    have : q * q ^ k ≤ 1 := (mul_le_of_le_one_right hq0 (pow_le_one₀ hq0 hq1.le)).trans hq1.le
    linarith
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_of_nonneg hnn]

private lemma qPochhammer_self_ne_zero_hc {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    qPochhammer (q : ℂ) (q : ℂ) n ≠ 0 :=
  QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one (q_norm_lt_one_hc hq0 hq1) n

private lemma phi11_eq_tsum_hc (α β q z : ℂ) : phi11 α β q z =
    ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n.choose 2) * qPochhammer α q n /
      (qPochhammer q q n * qPochhammer β q n) * z ^ n := by
  rw [QCalculus.phi11_def, QCalculus.basicHypergeom_def]; refine tsum_congr fun n ↦ ?_
  rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_one, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Nat.cast_one, show ((1 : ℤ) + 1 - 1) = 1 by omega, zpow_one]
  ring

private lemma phi21_eq_tsum_hc (α β γ q z : ℂ) : phi21 α β γ q z =
    ∑' n : ℕ, qPochhammer α q n * qPochhammer β q n /
      (qPochhammer q q n * qPochhammer γ q n) * z ^ n := by
  rw [QCalculus.phi21_def, QCalculus.basicHypergeom_def]; refine tsum_congr fun n ↦ ?_
  rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_two, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one]; norm_num

private noncomputable def poleSetHC (q : ℝ) : Set ℂ :=
  ⋃ m : ℕ, { -((q : ℂ) ^ (-(m : ℤ))) }

private lemma isOpen_poleSetHC_compl {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    IsOpen (poleSetHC q)ᶜ := by
  rw [isOpen_iff_forall_mem_open]; intro w hw
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (by positivity : 0 < ‖w‖ + 1)) hq1
  have hM_gt : ∀ m : ℕ, M ≤ m → ‖w‖ + 1 < q ^ (-(m : ℤ)) := fun m hm ↦ by
    have hqm : q ^ m < (‖w‖ + 1)⁻¹ := (pow_le_pow_of_le_one hq0.le hq1.le hm).trans_lt hM
    rw [zpow_neg, zpow_natCast]
    exact (lt_inv_comm₀ (pow_pos hq0 m) (show 0 < ‖w‖ + 1 by positivity)).mp hqm
  have hfin : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ m : ℕ, m < M → δ ≤ ‖w - -((q : ℂ) ^ (-(m : ℤ)))‖ := by
    clear hM hM_gt
    induction M with
    | zero => exact ⟨1, one_pos, le_rfl, fun m hm ↦ absurd hm (Nat.not_lt_zero m)⟩
    | succ M ih =>
      obtain ⟨δ, hδ0, hδ1, hle⟩ := ih
      have hne : w ≠ -((q : ℂ) ^ (-(M : ℤ))) := fun h ↦
        hw (Set.mem_iUnion.mpr ⟨M, Set.mem_singleton_iff.mpr h⟩)
      refine ⟨min δ ‖w - -((q : ℂ) ^ (-(M : ℤ)))‖,
        lt_min hδ0 (norm_pos_iff.mpr (sub_ne_zero.mpr hne)),
        (min_le_left _ _).trans hδ1, fun m hm ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
      · exact (min_le_left _ _).trans (hle m hlt)
      · exact min_le_right _ _
  obtain ⟨δ, hδ0, hδ1, hle⟩ := hfin
  refine ⟨Metric.ball w δ, fun t ht htp ↦ ?_, Metric.isOpen_ball, Metric.mem_ball_self hδ0⟩
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp htp; rw [Set.mem_singleton_iff] at hm
  rcases lt_or_ge m M with hm_lt | hm_ge
  · have hlt := (Metric.mem_ball.mp ht).trans_le (hle m hm_lt)
    rw [dist_eq_norm, hm, norm_sub_rev] at hlt; exact lt_irrefl _ hlt
  · have h1 : ‖t‖ < ‖w‖ + 1 := by
      have := norm_sub_norm_le t w
      have hlt := (Metric.mem_ball.mp ht).trans_le hδ1
      rw [dist_eq_norm] at hlt; linarith
    have h2 : ‖t‖ = q ^ (-(m : ℤ)) := by
      rw [hm, norm_neg, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    linarith [hM_gt m hm_ge]

private lemma isPreconnected_poleSetHC_compl (q : ℝ) : IsPreconnected (poleSetHC q)ᶜ := by
  have hcnt : (poleSetHC q).Countable := Set.countable_iUnion fun _ ↦ Set.countable_singleton _
  have hrk : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  exact (hcnt.isPathConnected_compl_of_one_lt_rank hrk).isConnected.isPreconnected

private lemma integrableOn_Ioi_one_add_rpow {p : ℝ} (hp : 1 < p) :
    IntegrableOn (fun t : ℝ ↦ (1 + t) ^ (-p)) (Set.Ioi (0 : ℝ)) := by
  have h0 : IntegrableOn (fun u : ℝ ↦ u ^ (-p)) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith : -p < -1) (by norm_num : (0 : ℝ) < 1)
  have hpre : (fun t : ℝ ↦ t + 1) ⁻¹' Set.Ioi 1 = Set.Ioi 0 := by ext t; simp [Set.mem_Ioi]
  have hmp := (measurePreserving_add_right volume (1 : ℝ)).integrableOn_comp_preimage
    (measurableEmbedding_addRight (1 : ℝ)) (f := fun u : ℝ ↦ u ^ (-p)) (s := Set.Ioi 1)
  rw [hpre] at hmp
  exact (hmp.mpr h0).congr_fun (fun t _ ↦ by dsimp [Function.comp_def]; rw [add_comm])
    measurableSet_Ioi

private lemma integrableOn_Ioi_one_add_div_sq {M : ℝ} (hM : 0 < M) :
    IntegrableOn (fun t : ℝ ↦ (1 + t / M) ^ (-2 : ℝ)) (Set.Ioi (0 : ℝ)) := by
  have h0 := integrableOn_Ioi_one_add_rpow (by norm_num : (1 : ℝ) < 2)
  have heq : (fun t : ℝ ↦ (1 + t / M) ^ (-2 : ℝ)) =
      fun t : ℝ ↦ (fun u : ℝ ↦ (1 + u) ^ (-2 : ℝ)) (M⁻¹ * t) := by
    ext t; simp only [div_eq_mul_inv, mul_comm M⁻¹ t]
  rw [heq]
  have h := (integrableOn_Ioi_comp_mul_left_iff (f := fun u : ℝ ↦ (1 + u) ^ (-2 : ℝ))
    (c := 0) (inv_pos.mpr hM)).mpr
  rw [mul_zero] at h; exact h h0

private lemma slitPlane_add_ofReal_lower {x₀ : ℂ} (hx₀ : x₀ ∈ Complex.slitPlane) :
    ∃ r > (0 : ℝ), ∃ c > (0 : ℝ),
      Metric.ball x₀ r ⊆ Complex.slitPlane ∧
      ∀ x ∈ Metric.ball x₀ r, ∀ t : ℝ, 0 ≤ t → c ≤ ‖(t : ℂ) + x‖ := by
  rcases hx₀ with hre | him
  · refine ⟨x₀.re / 2, half_pos hre, x₀.re / 2, half_pos hre, fun x hx ↦ Or.inl ?_,
      fun x hx t ht ↦ ?_⟩
    · have hdx : |x.re - x₀.re| < x₀.re / 2 := (Complex.abs_re_le_norm (x - x₀)).trans_lt
        (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
      linarith [(abs_lt.mp hdx).1]
    · have hdx : |x.re - x₀.re| < x₀.re / 2 := (Complex.abs_re_le_norm (x - x₀)).trans_lt
        (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
      have hxre : x₀.re / 2 < x.re := by linarith [(abs_lt.mp hdx).1]
      exact (show x₀.re / 2 ≤ ((t : ℂ) + x).re by simp; linarith).trans (Complex.re_le_norm _)
  · have him_pos : 0 < |x₀.im| := abs_pos.mpr him
    refine ⟨|x₀.im| / 2, half_pos him_pos, |x₀.im| / 2, half_pos him_pos, fun x hx ↦ Or.inr ?_,
      fun x hx t _ ↦ ?_⟩
    · have hdx : |x.im - x₀.im| < |x₀.im| / 2 := (Complex.abs_im_le_norm (x - x₀)).trans_lt
        (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
      have htri := abs_sub_abs_le_abs_sub x₀.im x.im; rw [abs_sub_comm] at htri
      exact abs_pos.mp (by linarith)
    · have hdx : |x.im - x₀.im| < |x₀.im| / 2 := (Complex.abs_im_le_norm (x - x₀)).trans_lt
        (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
      have htri := abs_sub_abs_le_abs_sub x₀.im x.im; rw [abs_sub_comm] at htri
      exact (by linarith : |x₀.im| / 2 ≤ |x.im|).trans
        (by simpa using Complex.abs_im_le_norm ((t : ℂ) + x))

end Helpers

/-! ### Part 1: Exact Identification of `uSol` with the $w_2$ Factor -/

section SecondSolutionIdentification

private noncomputable def w2EntireFactor (a b q z : ℂ) : ℂ :=
  ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n.choose 2) * qPochhammer (q / a) q n / qPochhammer q q n *
    (a * q ^ 2 * z) ^ n * qPochhammerInf (b * q ^ 2 * z * q ^ n) q

private lemma w2EntireFactor_zero (a b q : ℂ) : w2EntireFactor a b q 0 = 1 := by
  rw [w2EntireFactor, tsum_eq_single 0]
  · simp
  · intro n hn; have hz : (a * q ^ 2 * (0 : ℂ)) ^ n = 0 := by rw [mul_zero]; exact zero_pow hn
    rw [hz, mul_zero, zero_mul]

private lemma differentiable_w2EntireFactor {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a b : ℂ) :
    Differentiable ℂ (w2EntireFactor a b (q : ℂ)) := by
  have hqnorm := q_norm_lt_one_hc hq0 hq1
  intro z₀
  set R : ℝ := ‖z₀‖ + 1
  have hR : 0 < R := by positivity
  let term : ℕ → ℂ → ℂ := fun n z ↦
    (-1 : ℂ) ^ n * (q : ℂ) ^ (n.choose 2) * qPochhammer ((q : ℂ) / a) (q : ℂ) n /
      qPochhammer (q : ℂ) (q : ℂ) n * (a * (q : ℂ) ^ 2 * z) ^ n *
      qPochhammerInf (b * (q : ℂ) ^ 2 * z * (q : ℂ) ^ n) (q : ℂ)
  have hterm_diff : ∀ n : ℕ, DifferentiableOn ℂ (term n) (Metric.ball 0 R) := fun n ↦
    (((differentiableOn_const _).mul
      (((differentiableOn_const _).mul differentiableOn_id).pow n)).mul
      ((TauCeti.differentiable_qPochhammerInf_left hqnorm).comp
        (((differentiable_const _).mul differentiable_id).mul_const _)).differentiableOn)
  let C : ℝ := Real.exp (‖(q : ℂ) / a‖ / (1 - q)) *
    ((1 + ‖b‖ * q ^ 2 * R) * Real.exp (‖b‖ * q ^ 2 * R / (1 - q)))
  let u : ℕ → ℝ := fun n ↦
    C * ‖(-1 : ℂ) ^ n * (q : ℂ) ^ (n.choose 2) * (a * (q : ℂ) ^ 2 * (R : ℂ)) ^ n /
      qPochhammer (q : ℂ) (q : ℂ) n‖
  have hu_sum : Summable u :=
    (QCalculus.summable_norm_euler_qPochhammerInf hqnorm (a * (q : ℂ) ^ 2 * (R : ℂ))).mul_left C
  have hM : ∀ n : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) R, ‖term n z‖ ≤ u n := fun n z hz ↦ by
    have hzR : ‖z‖ ≤ R := (mem_ball_zero_iff.mp hz).le
    have hq_norm : ‖(q : ℂ)‖ = q := by simp [Real.norm_of_nonneg hq0.le]
    have h1 := QCalculus.norm_qPochhammer_le_exp ((q : ℂ) / a) hqnorm n
    rw [hq_norm] at h1
    have hbn : ‖b * (q : ℂ) ^ 2 * z * (q : ℂ) ^ n‖ ≤ ‖b‖ * q ^ 2 * R := by
      simp only [norm_mul, norm_pow, hq_norm]
      calc ‖b‖ * q ^ 2 * ‖z‖ * q ^ n ≤ ‖b‖ * q ^ 2 * R * 1 := by
            gcongr; exact pow_le_one₀ hq0.le hq1.le
        _ = ‖b‖ * q ^ 2 * R := by ring
    have h2 : ‖qPochhammerInf (b * (q : ℂ) ^ 2 * z * (q : ℂ) ^ n) (q : ℂ)‖ ≤
        (1 + ‖b‖ * q ^ 2 * R) * Real.exp (‖b‖ * q ^ 2 * R / (1 - q)) := by
      refine (TauCeti.norm_qPochhammerInf_le hqnorm _).trans ?_
      rw [hq_norm]
      have hsub : ‖1 - b * (q : ℂ) ^ 2 * z * (q : ℂ) ^ n‖ ≤ 1 + ‖b‖ * q ^ 2 * R :=
        (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
      exact mul_le_mul hsub (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        ((mul_le_of_le_one_left (norm_nonneg _) hq1.le).trans hbn)
        (sub_pos.mpr hq1).le)) (Real.exp_nonneg _) (by positivity)
    have hrew : ‖term n z‖ =
        (‖qPochhammer ((q : ℂ) / a) (q : ℂ) n‖ *
          ‖qPochhammerInf (b * (q : ℂ) ^ 2 * z * (q : ℂ) ^ n) (q : ℂ)‖) *
          ‖(-1 : ℂ) ^ n * (q : ℂ) ^ (n.choose 2) * (a * (q : ℂ) ^ 2 * z) ^ n /
            qPochhammer (q : ℂ) (q : ℂ) n‖ := by
      dsimp only [term]; simp only [norm_div, norm_mul]; ring
    have hpow_le : ‖(-1 : ℂ) ^ n * (q : ℂ) ^ (n.choose 2) * (a * (q : ℂ) ^ 2 * z) ^ n /
          qPochhammer (q : ℂ) (q : ℂ) n‖ ≤
        ‖(-1 : ℂ) ^ n * (q : ℂ) ^ (n.choose 2) * (a * (q : ℂ) ^ 2 * (R : ℂ)) ^ n /
          qPochhammer (q : ℂ) (q : ℂ) n‖ := by
      simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
      gcongr
    rw [hrew]
    calc (‖qPochhammer ((q : ℂ) / a) (q : ℂ) n‖ *
            ‖qPochhammerInf (b * (q : ℂ) ^ 2 * z * (q : ℂ) ^ n) (q : ℂ)‖) *
            ‖(-1 : ℂ) ^ n * (q : ℂ) ^ (n.choose 2) * (a * (q : ℂ) ^ 2 * z) ^ n /
              qPochhammer (q : ℂ) (q : ℂ) n‖
        ≤ C * ‖(-1 : ℂ) ^ n * (q : ℂ) ^ (n.choose 2) * (a * (q : ℂ) ^ 2 * z) ^ n /
            qPochhammer (q : ℂ) (q : ℂ) n‖ := by dsimp only [C]; gcongr
      _ ≤ u n := mul_le_mul_of_nonneg_left hpow_le (by positivity)
  exact (differentiableOn_tsum_of_summable_norm hu_sum hterm_diff Metric.isOpen_ball hM
    ).differentiableAt (Metric.isOpen_ball.mem_nhds (by simp [R]))

private lemma w2EntireFactor_eq_phi11 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b z : ℂ}
    (hbq : ∀ k : ℕ, b * (q : ℂ) ^ 2 * z * (q : ℂ) ^ k ≠ 1) :
    w2EntireFactor a b (q : ℂ) z =
      qPochhammerInf (b * (q : ℂ) ^ 2 * z) (q : ℂ) *
        phi11 ((q : ℂ) / a) (b * (q : ℂ) ^ 2 * z) (q : ℂ) (a * (q : ℂ) ^ 2 * z) := by
  rw [w2EntireFactor, phi11_eq_tsum_hc, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul (q_norm_lt_one_hc hq0 hq1)
    (b * (q : ℂ) ^ 2 * z) n
  have hne : qPochhammer (b * (q : ℂ) ^ 2 * z) (q : ℂ) n ≠ 0 := by
    rw [TauCeti.qPochhammer_def]
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ sub_ne_zero.mpr (hbq k).symm
  rw [hfac]
  have hmul_div :
      (qPochhammer (b * (q : ℂ) ^ 2 * z) (q : ℂ) n *
          qPochhammerInf (b * (q : ℂ) ^ 2 * z * (q : ℂ) ^ n) (q : ℂ)) *
        ((-1 : ℂ) ^ n * (q : ℂ) ^ (n.choose 2) * qPochhammer ((q : ℂ) / a) (q : ℂ) n /
          (qPochhammer (q : ℂ) (q : ℂ) n * qPochhammer (b * (q : ℂ) ^ 2 * z) (q : ℂ) n) *
          (a * (q : ℂ) ^ 2 * z) ^ n) =
      (-1 : ℂ) ^ n * (q : ℂ) ^ (n.choose 2) * qPochhammer ((q : ℂ) / a) (q : ℂ) n /
        qPochhammer (q : ℂ) (q : ℂ) n * (a * (q : ℂ) ^ 2 * z) ^ n *
        qPochhammerInf (b * (q : ℂ) ^ 2 * z * (q : ℂ) ^ n) (q : ℂ) := by
    field_simp [hne]
  exact hmul_div.symm

private lemma w2EntireFactor_satisfies_uequation {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b : ℂ}
    (ha : a ≠ 0) (z : ℂ) :
    w2EntireFactor a b (q : ℂ) (z * (q : ℂ)⁻¹ ^ 2) -
      (1 - (a + b) * z) * w2EntireFactor a b (q : ℂ) (z * (q : ℂ)⁻¹) -
      (q : ℂ) * z * (1 - a * b * z) * w2EntireFactor a b (q : ℂ) z = 0 := by
  have hq_ne := q_ne_zero_hc hq0
  let F : ℂ → ℂ := fun z ↦
    w2EntireFactor a b (q : ℂ) (z * (q : ℂ)⁻¹ ^ 2) -
      (1 - (a + b) * z) * w2EntireFactor a b (q : ℂ) (z * (q : ℂ)⁻¹) -
      (q : ℂ) * z * (1 - a * b * z) * w2EntireFactor a b (q : ℂ) z
  have hF_cont : Continuous F := by
    have hd := differentiable_w2EntireFactor hq0 hq1 a b
    exact ((hd.comp (differentiable_id.mul_const _)).sub
      (((differentiable_const _).sub ((differentiable_const _).mul differentiable_id)).mul
        (hd.comp (differentiable_id.mul_const _)))).sub
      ((((differentiable_const _).mul differentiable_id).mul
        ((differentiable_const _).sub ((differentiable_const _).mul differentiable_id))).mul
        hd) |>.continuous
  let S : Set ℂ := {0} ∪ {z : ℂ | ∃ k : ℤ, b * (q : ℂ) * z = (q : ℂ) ^ k}
  have hS_cnt : S.Countable := by
    refine (Set.countable_singleton 0).union ?_
    by_cases hb : b = 0
    · have hemp : {z : ℂ | ∃ k : ℤ, b * (q : ℂ) * z = (q : ℂ) ^ k} = ∅ := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
        intro k hk; rw [hb, zero_mul, zero_mul] at hk; exact zpow_ne_zero k hq_ne hk.symm
      rw [hemp]; exact Set.countable_empty
    · refine (Set.countable_range fun k : ℤ ↦ (q : ℂ) ^ k / (b * (q : ℂ))).mono ?_
      rintro z ⟨k, hk⟩; exact ⟨k, by dsimp; rw [← hk]; field_simp [hb, hq_ne]⟩
  have hdense : Dense Sᶜ := hS_cnt.dense_compl ℂ
  have hF_zero_compl : ∀ w ∈ Sᶜ, F w = 0 := fun w hw ↦ by
    have hw0 : w ≠ 0 := fun h ↦ hw (Or.inl h)
    have hbq_int : ∀ k : ℤ, b * ((q : ℂ) * w) ≠ (q : ℂ) ^ k := fun k hk ↦
      hw (Or.inr ⟨k, by simpa [mul_assoc] using hk⟩)
    have hbq_nat : ∀ s : ℕ, ∀ z' ∈ ({w, w * (q : ℂ)⁻¹, w * (q : ℂ)⁻¹ ^ 2} : Set ℂ),
        b * (q : ℂ) ^ 2 * z' * (q : ℂ) ^ s ≠ 1 := by
      intro s z' hz' h1
      rcases hz' with rfl | rfl | rfl
      · apply hbq_int (-(s : ℤ) - 1)
        rw [zpow_sub₀ hq_ne, zpow_neg, zpow_natCast, zpow_one]
        field_simp [hq_ne, pow_ne_zero s hq_ne]; linear_combination h1
      · apply hbq_int (-(s : ℤ)); rw [zpow_neg, zpow_natCast]
        field_simp [pow_ne_zero s hq_ne]; rw [← h1]; field_simp [hq_ne]
      · apply hbq_int (1 - (s : ℤ)); rw [zpow_sub₀ hq_ne, zpow_one, zpow_natCast]
        field_simp [pow_ne_zero s hq_ne]; rw [← h1]; field_simp [hq_ne]
    have hdiff := twoPhi0W2Alt_satisfies_q_difference hq0 hq1
      (fun _ ht ↦ kappaE_mul_left hq0 hq1 ht) ha (mul_ne_zero hq_ne hw0) hbq_int
    have hK_ne : kappaE q (Complex.exp (Real.pi * Complex.I) * (q : ℂ) * ((q : ℂ) * w)) ≠ 0 :=
      kappaE_ne_zero hq0 hq1
        (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hq_ne) (mul_ne_zero hq_ne hw0))
    have hK_step1 : ∀ t : ℂ, t ≠ 0 →
        kappaE q (Complex.exp (Real.pi * Complex.I) * (q : ℂ) * (t * (q : ℂ)⁻¹)) =
        (-t⁻¹) * kappaE q (Complex.exp (Real.pi * Complex.I) * (q : ℂ) * t) := fun t ht ↦ by
      have h := kappaE_mul_left hq0 hq1 (t := Complex.exp (Real.pi * Complex.I) * t)
        (by rw [Complex.exp_pi_mul_I]; simp [ht])
      rw [show (q : ℂ) * (Complex.exp (Real.pi * Complex.I) * t) =
          Complex.exp (Real.pi * Complex.I) * (q : ℂ) * t by ring] at h
      rw [show Complex.exp (Real.pi * Complex.I) * (q : ℂ) * (t * (q : ℂ)⁻¹) =
          Complex.exp (Real.pi * Complex.I) * t by field_simp [hq_ne], h, Complex.exp_pi_mul_I]
      field_simp [ht]
    have hK1 := hK_step1 ((q : ℂ) * w) (mul_ne_zero hq_ne hw0)
    have hK2 : kappaE q (Complex.exp (Real.pi * Complex.I) * (q : ℂ) *
          (((q : ℂ) * w) * (q : ℂ)⁻¹ ^ 2)) =
        ((q : ℂ) * ((q : ℂ) * w)⁻¹ ^ 2) *
          kappaE q (Complex.exp (Real.pi * Complex.I) * (q : ℂ) * ((q : ℂ) * w)) := by
      have ha1 := hK_step1 (((q : ℂ) * w) * (q : ℂ)⁻¹)
        (mul_ne_zero (mul_ne_zero hq_ne hw0) (inv_ne_zero hq_ne))
      rw [show (((q : ℂ) * w) * (q : ℂ)⁻¹) * (q : ℂ)⁻¹ = ((q : ℂ) * w) * (q : ℂ)⁻¹ ^ 2 by ring]
        at ha1
      rw [ha1, hK1]; field_simp [hq_ne, hw0]
    have hw0_eq : twoPhi0W2Alt (kappaE q) a b (q : ℂ) ((q : ℂ) * w) =
        kappaE q (Complex.exp (Real.pi * Complex.I) * (q : ℂ) * ((q : ℂ) * w)) *
          w2EntireFactor a b (q : ℂ) w := by
      rw [twoPhi0W2Alt_def, w2EntireFactor_eq_phi11 hq0 hq1 (fun s ↦ hbq_nat s w (Or.inl rfl))]
      simp only [show b * (q : ℂ) * ((q : ℂ) * w) = b * (q : ℂ) ^ 2 * w by ring,
        show a * (q : ℂ) * ((q : ℂ) * w) = a * (q : ℂ) ^ 2 * w by ring, mul_assoc]
    have hw1_eq : twoPhi0W2Alt (kappaE q) a b (q : ℂ) (((q : ℂ) * w) * (q : ℂ)⁻¹) =
        kappaE q (Complex.exp (Real.pi * Complex.I) * (q : ℂ) * (((q : ℂ) * w) * (q : ℂ)⁻¹)) *
          w2EntireFactor a b (q : ℂ) (w * (q : ℂ)⁻¹) := by
      rw [twoPhi0W2Alt_def,
        w2EntireFactor_eq_phi11 hq0 hq1 (fun s ↦ hbq_nat s (w * (q : ℂ)⁻¹) (Or.inr (Or.inl rfl)))]
      simp only [mul_assoc]
      rw [show (q : ℂ) * ((q : ℂ) * (w * (q : ℂ)⁻¹)) = (q : ℂ) ^ 2 * (w * (q : ℂ)⁻¹) by ring]
    have hw2_eq : twoPhi0W2Alt (kappaE q) a b (q : ℂ) (((q : ℂ) * w) * (q : ℂ)⁻¹ ^ 2) =
        kappaE q (Complex.exp (Real.pi * Complex.I) * (q : ℂ) *
            (((q : ℂ) * w) * (q : ℂ)⁻¹ ^ 2)) *
          w2EntireFactor a b (q : ℂ) (w * (q : ℂ)⁻¹ ^ 2) := by
      rw [twoPhi0W2Alt_def,
        w2EntireFactor_eq_phi11 hq0 hq1
          (fun s ↦ hbq_nat s (w * (q : ℂ)⁻¹ ^ 2) (Or.inr (Or.inr rfl)))]
      simp only [mul_assoc]
      rw [show (q : ℂ) * ((q : ℂ) * (w * (q : ℂ)⁻¹ ^ 2)) =
          (q : ℂ) ^ 2 * (w * (q : ℂ)⁻¹ ^ 2) by ring]
    rw [hw0_eq, hw1_eq, hw2_eq, hK1, hK2] at hdiff
    have hfac : ((q : ℂ) * w) * (((q : ℂ) * ((q : ℂ) * w)⁻¹ ^ 2) *
          kappaE q (Complex.exp (Real.pi * Complex.I) * (q : ℂ) * ((q : ℂ) * w)) *
          w2EntireFactor a b (q : ℂ) (w * (q : ℂ)⁻¹ ^ 2)) +
        ((q : ℂ) - (a + b) * ((q : ℂ) * w)) *
          ((-((q : ℂ) * w)⁻¹) *
            kappaE q (Complex.exp (Real.pi * Complex.I) * (q : ℂ) * ((q : ℂ) * w)) *
            w2EntireFactor a b (q : ℂ) (w * (q : ℂ)⁻¹)) -
        ((q : ℂ) - a * b * ((q : ℂ) * w)) *
          (kappaE q (Complex.exp (Real.pi * Complex.I) * (q : ℂ) * ((q : ℂ) * w)) *
            w2EntireFactor a b (q : ℂ) w) =
        w⁻¹ * kappaE q (Complex.exp (Real.pi * Complex.I) * (q : ℂ) * ((q : ℂ) * w)) * F w := by
      dsimp only [F]; field_simp [hq_ne, hw0]; ring
    rw [hfac] at hdiff
    exact (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero (inv_ne_zero hw0) hK_ne)
  exact ((isClosed_eq hF_cont continuous_zero).closure_subset_iff.mpr hF_zero_compl) (hdense z)

private lemma uequation_analytic_eq_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a_fn b_fn h : ℂ → ℂ} (ha0 : a_fn 0 = 1) (hac : ContinuousAt a_fn 0)
    (hbc : ContinuousAt b_fn 0) (hh : AnalyticAt ℂ h 0) (hh0 : h 0 = 0)
    (heq : ∀ᶠ z in 𝓝 (0 : ℂ),
      h (z * (q : ℂ)⁻¹ ^ 2) - a_fn z * h (z * (q : ℂ)⁻¹) - (q : ℂ) * z * b_fn z * h z = 0) :
    ∀ᶠ z in 𝓝 (0 : ℂ), h z = 0 := by
  have hq_ne := q_ne_zero_hc hq0
  obtain ⟨p, r, hp⟩ := hh
  by_cases hall : ∀ n : ℕ, p.coeff n = 0
  · refine Filter.eventually_of_mem (Metric.eball_mem_nhds 0 hp.r_pos) fun z hz ↦ ?_
    have hs := (hp.hasSum (y := z) (by simpa [zero_add] using hz)).tsum_eq.symm
    rw [zero_add] at hs; rw [hs]
    refine (tsum_congr fun n ↦ ?_).trans tsum_zero
    rw [p.apply_eq_pow_smul_coeff, smul_eq_mul, hall n, mul_zero]
  · push Not at hall
    let k := Nat.find hall
    have hk_ne : p.coeff k ≠ 0 := Nat.find_spec hall
    have hk_lt : ∀ n < k, p.coeff n = 0 := fun n hn ↦ by
      by_contra hne; exact Nat.find_min hall hn hne
    have h0_coeff : p.coeff 0 = 0 := by
      have hp0 := hp.coeff_zero 1
      change p.coeff 0 = h 0 at hp0
      rw [hp0, hh0]
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ hk_ne (hk0 ▸ h0_coeff)
    obtain ⟨r₀, hr₀, hr₀_le⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
    have hr₀_pos : (0 : ℝ) < r₀ := by exact_mod_cast hr₀
    have hcoeff_sum : ∀ z ∈ Metric.ball (0 : ℂ) r₀,
        HasSum (fun n : ℕ ↦ p.coeff n * z ^ n) (h z) := fun z hz ↦ by
      have hz_eb : z ∈ Metric.eball (0 : ℂ) r := by
        refine lt_of_lt_of_le ?_ hr₀_le.le
        rw [edist_zero_right, eNorm_lt_coe]
        exact mem_ball_zero_iff.mp hz
      have hs := hp.hasSum (y := z) (by simpa [zero_add] using hz_eb)
      have hsc : HasSum (fun n : ℕ ↦ p.coeff n * z ^ n) (h (0 + z)) := by
        refine hs.congr_fun fun n ↦ ?_
        rw [p.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]
      rwa [zero_add] at hsc
    let g : ℂ → ℂ := fun z ↦ ∑' m : ℕ, p.coeff (m + k) * z ^ m
    have hg_eq : ∀ z ∈ Metric.ball (0 : ℂ) r₀, h z = z ^ k * g z := fun z hz ↦ by
      have hsu := (hcoeff_sum z hz).summable
      have hsum_split := hsu.sum_add_tsum_nat_add k
      have hfin0 : ∑ n ∈ Finset.range k, p.coeff n * z ^ n = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by rw [hk_lt n (Finset.mem_range.mp hn), zero_mul]
      rw [hfin0, zero_add] at hsum_split
      rw [← (hcoeff_sum z hz).tsum_eq, ← hsum_split, ← tsum_mul_left]
      exact tsum_congr fun m ↦ by rw [add_comm m k, pow_add]; ring
    have hg_cont : ContinuousAt g 0 := by
      let z₁ : ℂ := ((r₀ / 2 : ℝ) : ℂ)
      have hz₁_mem : z₁ ∈ Metric.ball (0 : ℂ) r₀ := by
        rw [mem_ball_zero_iff, Complex.norm_real,
          Real.norm_of_nonneg (half_pos hr₀_pos).le]
        linarith
      have hz₁_ne : z₁ ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hr₀_pos).ne'
      have hsum_z₁ : Summable fun m : ℕ ↦ p.coeff (m + k) * z₁ ^ m := by
        have hsu := (summable_nat_add_iff k).mpr (hcoeff_sum z₁ hz₁_mem).summable
        refine (hsu.mul_right ((z₁ ^ k)⁻¹)).congr fun m ↦ ?_
        rw [pow_add, mul_assoc, mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hz₁_ne), mul_one]
      have hbd_ev : ∀ᶠ m : ℕ in atTop, ‖p.coeff (m + k) * z₁ ^ m‖ < 1 :=
        hsum_z₁.tendsto_atTop_zero.norm.eventually (gt_mem_nhds (by simp : ‖(0 : ℂ)‖ < 1))
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hbd_ev
      let C : ℝ := 1 + ∑ m ∈ Finset.range N, ‖p.coeff (m + k) * z₁ ^ m‖
      have hC_bd : ∀ m : ℕ, ‖p.coeff (m + k) * z₁ ^ m‖ ≤ C := fun m ↦ by
        rcases lt_or_ge m N with hm | hm
        · have hle := Finset.single_le_sum (f := fun i ↦ ‖p.coeff (i + k) * z₁ ^ i‖)
            (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hm)
          dsimp only [C]; linarith
        · have := (hN m hm).le
          have hsum_nn : 0 ≤ ∑ i ∈ Finset.range N, ‖p.coeff (i + k) * z₁ ^ i‖ :=
            Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
          dsimp only [C]; linarith
      have hgeom : Summable fun m : ℕ ↦ C * (1 / 2 : ℝ) ^ m :=
        (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left C
      have hcont_ball : ContinuousOn g (Metric.ball (0 : ℂ) (r₀ / 4)) := by
        refine continuousOn_tsum (fun m ↦ (continuous_const.mul (continuous_pow m)).continuousOn)
          hgeom fun m z hz ↦ ?_
        have hz_lt : ‖z‖ ≤ r₀ / 4 := (mem_ball_zero_iff.mp hz).le
        have hz₁_norm : ‖z₁‖ = r₀ / 2 := by
          simp [z₁, Complex.norm_real]
        have hterm_bd : ‖p.coeff (m + k)‖ * (r₀ / 2) ^ m ≤ C := by
          have h := hC_bd m; rwa [norm_mul, norm_pow, hz₁_norm] at h
        rw [norm_mul, norm_pow]
        calc ‖p.coeff (m + k)‖ * ‖z‖ ^ m ≤ ‖p.coeff (m + k)‖ * (r₀ / 4) ^ m := by gcongr
          _ = (‖p.coeff (m + k)‖ * (r₀ / 2) ^ m) * (1 / 2 : ℝ) ^ m := by
              rw [show (r₀ / 4 : ℝ) = (r₀ / 2) * (1 / 2) by ring, mul_pow]; ring
          _ ≤ C * (1 / 2 : ℝ) ^ m := mul_le_mul_of_nonneg_right hterm_bd (by positivity)
      exact hcont_ball.continuousAt (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self (by positivity : (0 : ℝ) < r₀ / 4)))
    have hg0 : g 0 = p.coeff k := by
      dsimp only [g]; rw [tsum_eq_single 0] <;> simp +contextual
    have hg_tend : Tendsto g (𝓝[≠] 0) (𝓝 (p.coeff k)) :=
      (hg0 ▸ hg_cont.tendsto).mono_left nhdsWithin_le_nhds
    have hmul_tend : ∀ c : ℂ, c ≠ 0 → Tendsto (fun z : ℂ ↦ c * z) (𝓝[≠] 0) (𝓝[≠] 0) :=
      fun c hc ↦ tendsto_nhdsWithin_iff.mpr ⟨by
        have h1 : Tendsto (fun z : ℂ ↦ c * z) (𝓝[≠] 0) (𝓝 (c * 0)) :=
          (continuousAt_const.mul continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds
        simpa [mul_zero] using h1,
        eventually_nhdsWithin_of_forall fun z hz ↦ mul_ne_zero hc (mem_compl_singleton_iff.mp hz)⟩
    have hlim_lhs : Tendsto (fun z : ℂ ↦
        (h (z * (q : ℂ)⁻¹ ^ 2) - a_fn z * h (z * (q : ℂ)⁻¹) -
          (q : ℂ) * z * b_fn z * h z) / z ^ k)
        (𝓝[≠] 0) (𝓝 (((q : ℂ) ^ (-2 * (k : ℤ)) - (q : ℂ) ^ (-(k : ℤ))) * p.coeff k)) := by
      have hterm_eq : (fun z : ℂ ↦
          (h (z * (q : ℂ)⁻¹ ^ 2) - a_fn z * h (z * (q : ℂ)⁻¹) -
            (q : ℂ) * z * b_fn z * h z) / z ^ k) =ᶠ[𝓝[≠] 0]
          fun z : ℂ ↦ (q : ℂ) ^ (-2 * (k : ℤ)) * g (z * (q : ℂ)⁻¹ ^ 2) -
            a_fn z * (q : ℂ) ^ (-(k : ℤ)) * g (z * (q : ℂ)⁻¹) -
            (q : ℂ) * z * b_fn z * g z := by
        have hball_mem : ∀ c : ℂ, ∀ᶠ z in 𝓝[≠] (0 : ℂ), z * c ∈ Metric.ball (0 : ℂ) r₀ :=
          fun c ↦ nhdsWithin_le_nhds
            ((continuous_id.mul continuous_const).continuousAt.tendsto.eventually
              (Metric.isOpen_ball.mem_nhds (by simp [hr₀_pos])))
        filter_upwards [self_mem_nhdsWithin, hball_mem 1, hball_mem ((q : ℂ)⁻¹),
          hball_mem ((q : ℂ)⁻¹ ^ 2)] with z hz0 hb0 hb1 hb2
        rw [mul_one] at hb0
        rw [hg_eq z hb0, hg_eq (z * (q : ℂ)⁻¹) hb1, hg_eq (z * (q : ℂ)⁻¹ ^ 2) hb2]
        have hzk : z ^ k ≠ 0 := pow_ne_zero k (mem_compl_singleton_iff.mp hz0)
        rw [mul_pow, mul_pow, inv_pow, inv_pow, ← pow_mul,
          show (-2 * (k : ℤ)) = -((2 * k : ℕ) : ℤ) by omega,
          zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, mul_comm 2 k]
        simp only [inv_pow]
        field_simp [hzk, hq_ne]
      refine Tendsto.congr' hterm_eq.symm ?_
      have h1 := (tendsto_const_nhds (x := (q : ℂ) ^ (-2 * (k : ℤ)))).mul (hg_tend.comp
        ((hmul_tend ((q : ℂ)⁻¹ ^ 2) (pow_ne_zero 2 (inv_ne_zero hq_ne))).congr
          fun z ↦ mul_comm _ _))
      have h2 := ((hac.tendsto.mono_left nhdsWithin_le_nhds).mul
        (tendsto_const_nhds (x := (q : ℂ) ^ (-(k : ℤ))))).mul
        (hg_tend.comp ((hmul_tend ((q : ℂ)⁻¹) (inv_ne_zero hq_ne)).congr
          fun z ↦ mul_comm _ _))
      have h3 : Tendsto (fun z : ℂ ↦ (q : ℂ) * z * b_fn z * g z) (𝓝[≠] 0) (𝓝 0) := by
        have hc : Tendsto (fun z : ℂ ↦ (q : ℂ) * z) (𝓝[≠] 0) (𝓝 0) := by
          have h0 : Tendsto (fun z : ℂ ↦ (q : ℂ) * z) (𝓝[≠] 0) (𝓝 ((q : ℂ) * 0)) :=
            (continuousAt_const.mul continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds
          simpa [mul_zero] using h0
        simpa using (hc.mul (hbc.tendsto.mono_left nhdsWithin_le_nhds)).mul hg_tend
      simpa [ha0, one_mul, sub_zero, sub_mul] using (h1.sub h2).sub h3
    have hlim_zero : Tendsto (fun z : ℂ ↦
        (h (z * (q : ℂ)⁻¹ ^ 2) - a_fn z * h (z * (q : ℂ)⁻¹) -
          (q : ℂ) * z * b_fn z * h z) / z ^ k) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' ((heq.filter_mono nhdsWithin_le_nhds).mono fun z hz ↦ by
        dsimp only; rw [hz, zero_div])
    have hprod0 := tendsto_nhds_unique hlim_lhs hlim_zero
    have hq_diff : (q : ℂ) ^ (-2 * (k : ℤ)) - (q : ℂ) ^ (-(k : ℤ)) ≠ 0 := fun h0 ↦ by
      have hnorm : q ^ (-2 * (k : ℤ)) = q ^ (-(k : ℤ)) := by
        have := congrArg norm (sub_eq_zero.mp h0)
        simpa [norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le] using this
      linarith [zpow_lt_zpow_right_of_lt_one₀ hq0 hq1 (by omega : -2 * (k : ℤ) < -(k : ℤ))]
    exact absurd (mul_eq_zero.mp hprod0 |>.resolve_left hq_diff) hk_ne

private lemma uSol_twoPhi0_eq_w2EntireFactor {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a : ℂ} (ha : a ≠ 0) (b z : ℂ) :
    uSol (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) z = w2EntireFactor a b (q : ℂ) z := by
  set A : ℝ := ‖a + b‖ + 1
  set B : ℝ := ‖a * b‖ + 1
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  let a_fn : ℂ → ℂ := fun z ↦ 1 - (a + b) * z
  let b_fn : ℂ → ℂ := fun z ↦ 1 - a * b * z
  let h : ℂ → ℂ := fun z ↦
    uSol (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) z - w2EntireFactor a b (q : ℂ) z
  have hu_an : AnalyticAt ℂ (uSol (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b)) 0 :=
    analyticAt_uSol hq0 hq1 hA hB (norm_twoPhi0ACoeff_le a b) (norm_twoPhi0BCoeff_le a b)
      (by simp only [norm_zero, inv_pos]; positivity)
  have hw_an : AnalyticAt ℂ (w2EntireFactor a b (q : ℂ)) 0 :=
    (differentiable_w2EntireFactor hq0 hq1 a b).differentiableOn.analyticAt Filter.univ_mem
  have hh_an : AnalyticAt ℂ h 0 := hu_an.sub hw_an
  have hh0 : h 0 = 0 := by simp [h, uSol_zero, w2EntireFactor_zero]
  have heq : ∀ᶠ z in 𝓝 (0 : ℂ),
      h (z * (q : ℂ)⁻¹ ^ 2) - a_fn z * h (z * (q : ℂ)⁻¹) - (q : ℂ) * z * b_fn z * h z = 0 := by
    have hAB : 0 < max A B := lt_max_iff.mpr (Or.inl hA)
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (inv_pos.mpr hAB)) fun z hz ↦ ?_
    have hz_lt : ‖z‖ < (max A B)⁻¹ := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hu_eq := uSol_satisfies_uequation hq0 hq1 hA hB (twoPhi0ACoeff_zero a b)
      (norm_twoPhi0ACoeff_le a b) (norm_twoPhi0BCoeff_le a b) hz_lt
    dsimp only at hu_eq
    rw [twoPhi0ACoeff_tsum, twoPhi0BCoeff_tsum] at hu_eq
    have hw_eq := w2EntireFactor_satisfies_uequation hq0 hq1 (b := b) ha z
    dsimp only [h, a_fn, b_fn]; linear_combination hu_eq - hw_eq
  have hzero_nhds : ∀ᶠ z in 𝓝 (0 : ℂ),
      uSol (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) z = w2EntireFactor a b (q : ℂ) z := by
    have h0 := uequation_analytic_eq_zero hq0 hq1 (a_fn := a_fn) (b_fn := b_fn) (h := h)
      (by simp [a_fn]) ((continuous_const.sub (continuous_const.mul continuous_id)).continuousAt)
      ((continuous_const.sub (continuous_const.mul continuous_id)).continuousAt) hh_an hh0 heq
    exact h0.mono fun z hz ↦ sub_eq_zero.mp hz
  have hfps_u := hasFPowerSeriesOnBall_uSol hq0 hq1 hA hB
    (norm_twoPhi0ACoeff_le a b) (norm_twoPhi0BCoeff_le a b)
  have hfps_w1 := (differentiable_w2EntireFactor hq0 hq1 a b).differentiableOn.hasFPowerSeriesOnBall
    (c := 0) (R := 1) one_pos
  have hp_eq : FormalMultilinearSeries.ofScalars ℂ
        (dCoeff (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b)) =
      cauchyPowerSeries (w2EntireFactor a b (q : ℂ)) 0 1 :=
    hfps_u.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually hfps_w1.hasFPowerSeriesAt
      hzero_nhds
  have hfps_w_u : HasFPowerSeriesOnBall (w2EntireFactor a b (q : ℂ))
      (FormalMultilinearSeries.ofScalars ℂ
        (dCoeff (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b))) 0 1 :=
    hp_eq ▸ hfps_w1
  have hfps_top := hfps_w_u.r_eq_top_of_exists fun r' hr' ↦
    ⟨cauchyPowerSeries (w2EntireFactor a b (q : ℂ)) 0 r',
      (differentiable_w2EntireFactor hq0 hq1 a b).differentiableOn.hasFPowerSeriesOnBall hr'⟩
  have hsum_w := hfps_top.hasSum (y := z) (by simp)
  rw [zero_add] at hsum_w
  rw [uSol_def]
  have hsum_eq : (∑' n : ℕ, dCoeff (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) n * z ^ n) =
      w2EntireFactor a b (q : ℂ) z := by
    have h1 := hsum_w.tsum_eq
    refine (tsum_congr fun n ↦ ?_).trans h1
    simp [FormalMultilinearSeries.ofScalars, smul_eq_mul, mul_comm]
  exact hsum_eq

/-- Exact identification of the second solution $u(z)$ for ${}_2\phi_0$ with the
$(b q^2 z; q)_\infty {}_1\phi_1(q / a; b q^2 z; q, a q^2 z)$ factor of $w_2(q z)$. -/
theorem uSol_twoPhi0_eq_twoPhi0W2Alt_factor {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a : ℂ} (ha : a ≠ 0) (b z : ℂ)
    (hbq : ∀ k : ℕ, b * (q : ℂ) ^ 2 * z * (q : ℂ) ^ k ≠ 1) :
    uSol (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) z =
      qPochhammerInf (b * (q : ℂ) ^ 2 * z) (q : ℂ) *
        phi11 ((q : ℂ) / a) (b * (q : ℂ) ^ 2 * z) (q : ℂ) (a * (q : ℂ) ^ 2 * z) := by
  rw [uSol_twoPhi0_eq_w2EntireFactor hq0 hq1 ha b z, w2EntireFactor_eq_phi11 hq0 hq1 hbq]

/-- Exact identification of the second solution $u(z)$ for ${}_2\phi_0$ on
$\lVert a b q z \rVert < 1$ with $(a b q z; q)_\infty {}_2\phi_1(q / a, q / b; 0; q, a b q z)$. -/
theorem uSol_twoPhi0_eq_twoPhi0W2_factor {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a b z : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hz : ‖a * b * (q : ℂ) * z‖ < 1) :
    uSol (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) z =
      qPochhammerInf (a * b * (q : ℂ) * z) (q : ℂ) *
        basicHypergeom ![(q : ℂ) / a, (q : ℂ) / b] ![0] (q : ℂ) (a * b * (q : ℂ) * z) := by
  have hqnorm := q_norm_lt_one_hc hq0 hq1
  have hq_ne := q_ne_zero_hc hq0
  let abq : ℂ := a * b * (q : ℂ)
  have habq_ne : abq ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) hq_ne
  have habq_pos : 0 < ‖abq‖ := norm_pos_iff.mpr habq_ne
  have habq_z : ‖abq * z‖ < 1 := hz
  let r : ℝ := (‖abq * z‖ + 1) / 2
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := by dsimp only [r]; linarith [habq_z]
  let R : ℝ := r / ‖abq‖
  have hR_pos : 0 < R := div_pos hr_pos habq_pos
  have hz_mem : z ∈ Metric.ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, lt_div_iff₀ habq_pos, mul_comm, ← norm_mul]
    dsimp only [r]; linarith [habq_z]
  have hf1 : AnalyticOnNhd ℂ (w2EntireFactor a b (q : ℂ)) (Metric.ball (0 : ℂ) R) :=
    (differentiable_w2EntireFactor hq0 hq1 a b).differentiableOn.analyticOnNhd
      Metric.isOpen_ball
  let term : ℕ → ℂ → ℂ := fun n ζ ↦
    (qPochhammer ((q : ℂ) / a) (q : ℂ) n * qPochhammer ((q : ℂ) / b) (q : ℂ) n /
      qPochhammer (q : ℂ) (q : ℂ) n) * (abq * ζ) ^ n
  have hterm_diff : ∀ n : ℕ, DifferentiableOn ℂ (term n) (Metric.ball (0 : ℂ) R) := fun n ↦
    (differentiableOn_const _).mul (((differentiableOn_const abq).mul differentiableOn_id).pow n)
  let u : ℕ → ℝ := fun n ↦
    ‖qPochhammer ((q : ℂ) / a) (q : ℂ) n * qPochhammer ((q : ℂ) / b) (q : ℂ) n /
      (qPochhammer (q : ℂ) (q : ℂ) n * qPochhammer (0 : ℂ) (q : ℂ) n) * (r : ℂ) ^ n‖
  have hu_sum : Summable u :=
    QCalculus.summable_norm_phi21_term ((q : ℂ) / a) ((q : ℂ) / b) (c := (0 : ℂ)) hqnorm
      (by rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; exact hr_lt) (fun _ ↦ by simp)
  have hterm_bd : ∀ n : ℕ, ∀ ζ ∈ Metric.ball (0 : ℂ) R, ‖term n ζ‖ ≤ u n := fun n ζ hζ ↦ by
    have hζ_le : ‖abq‖ * ‖ζ‖ ≤ r := by
      have h1 : ‖ζ‖ < R := mem_ball_zero_iff.mp hζ
      exact ((mul_lt_mul_of_pos_left h1 habq_pos).trans_eq
        (mul_div_cancel₀ r habq_pos.ne')).le
    dsimp only [term, u]
    simp only [TauCeti.qPochhammer_zero_left, mul_one, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    gcongr
  have hphi_eq : ∀ ζ : ℂ,
      basicHypergeom ![(q : ℂ) / a, (q : ℂ) / b] ![0] (q : ℂ) (abq * ζ) =
        ∑' n : ℕ, term n ζ := fun ζ ↦ by
    rw [← QCalculus.phi21_def, phi21_eq_tsum_hc]
    exact tsum_congr fun n ↦ by simp [term, TauCeti.qPochhammer_zero_left]
  have hphi_diff : DifferentiableOn ℂ
      (fun ζ ↦ basicHypergeom ![(q : ℂ) / a, (q : ℂ) / b] ![0] (q : ℂ) (abq * ζ))
      (Metric.ball (0 : ℂ) R) :=
    (differentiableOn_tsum_of_summable_norm hu_sum hterm_diff Metric.isOpen_ball
      hterm_bd).congr fun ζ _ ↦ hphi_eq ζ
  let f₂ : ℂ → ℂ := fun ζ ↦
    qPochhammerInf (abq * ζ) (q : ℂ) *
      basicHypergeom ![(q : ℂ) / a, (q : ℂ) / b] ![0] (q : ℂ) (abq * ζ)
  have hf2 : AnalyticOnNhd ℂ f₂ (Metric.ball (0 : ℂ) R) :=
    (((TauCeti.differentiable_qPochhammerInf_left hqnorm).comp
      ((differentiable_const abq).mul differentiable_id)).differentiableOn.mul
      hphi_diff).analyticOnNhd Metric.isOpen_ball
  let δ : ℝ := min R ((‖b‖ * q ^ 2 + 1)⁻¹)
  have hδ_pos : 0 < δ := by positivity
  have hev : w2EntireFactor a b (q : ℂ) =ᶠ[𝓝 (0 : ℂ)] f₂ := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ_pos) fun ζ hζ ↦ ?_
    have hζ_norm : ‖ζ‖ < δ := mem_ball_zero_iff.mp hζ
    have hζ_abq : ‖a * b * (q : ℂ) * ζ‖ < 1 := by
      have hζ_R : ‖ζ‖ < R := hζ_norm.trans_le (min_le_left _ _)
      change ‖abq * ζ‖ < 1
      rw [norm_mul]
      calc ‖abq‖ * ‖ζ‖ < ‖abq‖ * R := mul_lt_mul_of_pos_left hζ_R habq_pos
        _ = r := mul_div_cancel₀ r habq_pos.ne'
        _ < 1 := hr_lt
    have hbq : ∀ k : ℕ, b * (q : ℂ) ^ 2 * ζ * (q : ℂ) ^ k ≠ 1 := fun k hk ↦ by
      have hnorm := congrArg norm hk
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hq0.le, norm_one] at hnorm
      have hζ_b : ‖ζ‖ < (‖b‖ * q ^ 2 + 1)⁻¹ := hζ_norm.trans_le (min_le_right _ _)
      have hlt1 : ‖b‖ * q ^ 2 * ‖ζ‖ < 1 := by
        calc ‖b‖ * q ^ 2 * ‖ζ‖ ≤ (‖b‖ * q ^ 2) * (‖b‖ * q ^ 2 + 1)⁻¹ :=
              mul_le_mul_of_nonneg_left hζ_b.le (by positivity)
          _ < (‖b‖ * q ^ 2 + 1) * (‖b‖ * q ^ 2 + 1)⁻¹ := by
              gcongr; linarith
          _ = 1 := mul_inv_cancel₀ (by positivity)
      have hlt2 : ‖b‖ * q ^ 2 * ‖ζ‖ * q ^ k < 1 :=
        (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hq0.le hq1.le)).trans_lt hlt1
      linarith
    by_cases hζ0 : ζ = 0
    · subst hζ0
      dsimp only [f₂]
      rw [w2EntireFactor_zero, mul_zero, TauCeti.qPochhammerInf_zero_left, one_mul,
        QCalculus.basicHypergeom_def, tsum_eq_single 0]
      · simp
      · intro k hk; rw [QCalculus.basicHypergeomTerm_def, zero_pow hk, mul_zero]
    · have h1 := uSol_twoPhi0_eq_twoPhi0W2Alt_factor hq0 hq1 ha b ζ hbq
      have h2 := twoPhi0W2_eq_twoPhi0W2Alt hq0 hq1 (kappaE q) ha hb
        (by simpa only [mul_assoc] using hζ_abq)
        (fun k ↦ by simpa only [mul_assoc, sq] using hbq k)
      rw [twoPhi0W2_def, twoPhi0W2Alt_def] at h2
      have hK :
          kappaE q (Complex.exp ((Real.pi : ℂ) * Complex.I) * (q : ℂ) * ((q : ℂ) * ζ)) ≠ 0 :=
        kappaE_ne_zero hq0 hq1
          (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hq_ne) (mul_ne_zero hq_ne hζ0))
      have h3 : qPochhammerInf (a * b * ((q : ℂ) * ζ)) (q : ℂ) *
            basicHypergeom ![(q : ℂ) / a, (q : ℂ) / b] ![0] (q : ℂ) (a * b * ((q : ℂ) * ζ)) =
          qPochhammerInf (b * (q : ℂ) * ((q : ℂ) * ζ)) (q : ℂ) *
            phi11 ((q : ℂ) / a) (b * (q : ℂ) * ((q : ℂ) * ζ)) (q : ℂ)
              (a * (q : ℂ) * ((q : ℂ) * ζ)) := by
        apply mul_left_cancel₀ hK; simpa [mul_assoc] using h2
      rw [← uSol_twoPhi0_eq_w2EntireFactor hq0 hq1 ha b ζ, h1]
      dsimp only [f₂, abq]
      simpa [mul_assoc, sq] using h3.symm
  have heq := hf1.eqOn_of_preconnected_of_eventuallyEq hf2
    (convex_ball (0 : ℂ) R).isPreconnected (Metric.mem_ball_self hR_pos) hev hz_mem
  rw [uSol_twoPhi0_eq_w2EntireFactor hq0 hq1 ha b z]
  exact heq

end SecondSolutionIdentification

/-! ### Part 2: Meromorphic Continuation `twoPhi1Merom` and Algebraic Decay -/

section TwoPhi1Merom

/-- Meromorphic continuation of ${}_2\phi_1(a, b; 0; q, -t)$ via Heine's first
transformation (`\eqref{heine}`):
$$(b; q)_\infty \sum_{n=0}^\infty \frac{(-a t q^n; q)_\infty}{(-t q^n; q)_\infty}
  \frac{b^n}{(q; q)_n}.$$ -/
noncomputable def twoPhi1Merom (a b q t : ℂ) : ℂ :=
  qPochhammerInf b q *
    ∑' n : ℕ, (qPochhammerInf (-a * t * q ^ n) q / qPochhammerInf (-t * q ^ n) q) *
      b ^ n / qPochhammer q q n

/-- Defining formula for `twoPhi1Merom`. -/
theorem twoPhi1Merom_def (a b q t : ℂ) :
    twoPhi1Merom a b q t =
      qPochhammerInf b q *
        ∑' n : ℕ, (qPochhammerInf (-a * t * q ^ n) q / qPochhammerInf (-t * q ^ n) q) *
          b ^ n / qPochhammer q q n := by
  unfold twoPhi1Merom; rfl

private lemma norm_inv_qPochhammerInf_le_of_norm_le_half {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖(qPochhammerInf u (q : ℂ))⁻¹‖ ≤ (qPochhammerInf (1 / 2 : ℝ) q)⁻¹ := by
  have hqnorm := q_norm_lt_one_hc hq0 hq1
  have hqnorm_r : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
  have hu_lt : ‖u‖ < 1 := hu.trans_lt (by norm_num)
  have hbin := QCalculus.tsum_qBinomial (0 : ℂ) hqnorm hu_lt
  rw [zero_mul, TauCeti.qPochhammerInf_zero_left, one_div] at hbin
  have hbin_r := QCalculus.tsum_qBinomial (0 : ℝ) hqnorm_r (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  rw [zero_mul, TauCeti.qPochhammerInf_zero_left, one_div] at hbin_r
  have hsum : Summable fun k : ℕ ↦ ‖u ^ k / qPochhammer (q : ℂ) (q : ℂ) k‖ :=
    (QCalculus.summable_norm_qBinomial_term (0 : ℂ) hqnorm hu_lt).congr fun k ↦ by
      simp [TauCeti.qPochhammer_zero_left, div_eq_mul_inv, mul_comm]
  have hsum_r : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ k / qPochhammer q q k :=
    (QCalculus.summable_norm_qBinomial_term (0 : ℝ) hqnorm_r
      (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).of_norm.congr fun k ↦ by
      simp [TauCeti.qPochhammer_zero_left, div_eq_mul_inv, mul_comm]
  rw [← hbin]
  calc ‖∑' k : ℕ, qPochhammer 0 (q : ℂ) k / qPochhammer (q : ℂ) (q : ℂ) k * u ^ k‖
      = ‖∑' k : ℕ, u ^ k / qPochhammer (q : ℂ) (q : ℂ) k‖ := by
        congr 1; exact tsum_congr fun k ↦ by simp [TauCeti.qPochhammer_zero_left]; ring
    _ ≤ ∑' k : ℕ, ‖u ^ k / qPochhammer (q : ℂ) (q : ℂ) k‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ k / qPochhammer q q k := by
        refine hsum.tsum_le_tsum (fun k ↦ ?_) hsum_r
        rw [norm_div, norm_pow, norm_qPochhammer_self_hc hq0.le hq1 k]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hu k)
          (qPochhammer_self_pos hq0.le hq1 k).le
    _ = (qPochhammerInf (1 / 2 : ℝ) q)⁻¹ := by
        rw [show (qPochhammerInf (1 / 2 : ℝ) q)⁻¹ = 1 / qPochhammerInf (2⁻¹ : ℝ) q by norm_num,
          ← hbin_r]
        exact tsum_congr fun k ↦ by simp [TauCeti.qPochhammer_zero_left]; ring

private lemma analyticOnNhd_twoPhi1Merom {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a : ℂ)
    {b : ℂ} (hb : ‖b‖ < 1) :
    AnalyticOnNhd ℂ (twoPhi1Merom a b (q : ℂ)) (poleSetHC q)ᶜ := by
  have hopen := isOpen_poleSetHC_compl hq0 hq1
  have hqnorm := q_norm_lt_one_hc hq0 hq1
  have hq_norm_eq : ‖(q : ℂ)‖ = q := by simp [Real.norm_of_nonneg hq0.le]
  rw [analyticOnNhd_iff_differentiableOn hopen]
  intro w hw
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.isOpen_iff.mp hopen w hw
  set r : ℝ := r₂ / 2; have hr0 : 0 < r := half_pos hr₂
  have hcb_sub : Metric.closedBall w r ⊆ (poleSetHC q)ᶜ :=
    (Metric.closedBall_subset_ball (by dsimp only [r]; linarith)).trans hr₂_sub
  set R_b : ℝ := ‖w‖ + r; have hRb_nn : 0 ≤ R_b := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < (1 / 2) / (R_b + 1)) hq1
  have hN₀_bd : ∀ n : ℕ, N₀ ≤ n → ∀ t ∈ Metric.ball w r, ‖-t * (q : ℂ) ^ n‖ ≤ 1 / 2 :=
    fun n hn t ht ↦ by
      have ht_bd : ‖t‖ ≤ R_b := by
        have := norm_sub_norm_le t w; have hlt := (Metric.mem_ball.mp ht).le
        rw [dist_eq_norm] at hlt; linarith
      rw [norm_mul, norm_neg, norm_pow, hq_norm_eq]
      calc ‖t‖ * q ^ n ≤ R_b * q ^ N₀ :=
            mul_le_mul ht_bd (pow_le_pow_of_le_one hq0.le hq1.le hn) (by positivity) hRb_nn
        _ ≤ (R_b + 1) * ((1 / 2) / (R_b + 1)) := by gcongr; linarith
        _ = 1 / 2 := by field_simp [show R_b + 1 ≠ 0 by positivity]
  have hqp_half_pos : 0 < qPochhammerInf (1 / 2 : ℝ) q := by
    have hnorm_r : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
    have hne :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hnorm_r (by norm_num : ‖(1/2 : ℝ)‖ < 1)
    have hmul := TauCeti.multipliable_one_sub_pow_mul hnorm_r (1 / 2 : ℝ)
    have h2nn : 0 ≤ ∏' k : ℕ, (1 - q ^ (k + 1) * (1 / 2 : ℝ)) :=
      ge_of_tendsto hmul.hasProd.tendsto_prod_nat (Eventually.of_forall fun N ↦
        Finset.prod_nonneg fun k _ ↦ by
          have : q ^ (k + 1) ≤ 1 := pow_le_one₀ hq0.le hq1.le; nlinarith)
    exact (by rw [TauCeti.qPochhammerInf_def]; exact mul_nonneg (by linarith) h2nn :
      0 ≤ qPochhammerInf (1 / 2 : ℝ) q).lt_of_ne' hne
  have hlow_head : ∀ n : ℕ, ∃ δ > (0 : ℝ), ∀ t ∈ Metric.closedBall w r,
      δ ≤ ‖qPochhammerInf (-t * (q : ℂ) ^ n) (q : ℂ)‖ := fun n ↦ by
    have hcont : Continuous fun t : ℂ ↦ ‖qPochhammerInf (-t * (q : ℂ) ^ n) (q : ℂ)‖ :=
      ((TauCeti.differentiable_qPochhammerInf_left hqnorm).comp
        (differentiable_id.neg.mul_const _)).continuous.norm
    have hne : ∀ t ∈ Metric.closedBall w r,
        qPochhammerInf (-t * (q : ℂ) ^ n) (q : ℂ) ≠ 0 := fun t ht ↦
      TauCeti.qPochhammerInf_ne_zero hqnorm fun k hk ↦ hcb_sub ht <|
        Set.mem_iUnion.mpr ⟨n + k, Set.mem_singleton_iff.mpr (by
          have h1 : -t * (q : ℂ) ^ (n + k) = 1 := by rw [pow_add]; linear_combination hk
          rw [zpow_neg, zpow_natCast]; field_simp [pow_ne_zero (n + k) (q_ne_zero_hc hq0)]
          linear_combination -h1)⟩
    obtain ⟨t₀, ht₀_mem, ht₀⟩ := (isCompact_closedBall w r).exists_isMinOn
      ⟨w, Metric.mem_closedBall_self hr0.le⟩ hcont.continuousOn
    exact ⟨‖qPochhammerInf (-t₀ * (q : ℂ) ^ n) (q : ℂ)‖,
      norm_pos_iff.mpr (hne t₀ ht₀_mem), fun t ht ↦ ht₀ ht⟩
  choose δ hδ_pos hδ_le using hlow_head
  let C_den : ℝ := (qPochhammerInf (1 / 2 : ℝ) q)⁻¹ + ∑ n ∈ Finset.range N₀, (δ n)⁻¹
  have hCden_nn : 0 ≤ C_den := add_nonneg (inv_nonneg.mpr hqp_half_pos.le)
    (Finset.sum_nonneg fun n _ ↦ inv_nonneg.mpr (hδ_pos n).le)
  have hinv_bd : ∀ n : ℕ, ∀ t ∈ Metric.ball w r,
      ‖qPochhammerInf (-t * (q : ℂ) ^ n) (q : ℂ)‖⁻¹ ≤ C_den := fun n t ht ↦ by
    rcases lt_or_ge n N₀ with hn_lt | hn_ge
    · have hle1 := Finset.single_le_sum (f := fun m ↦ (δ m)⁻¹)
        (fun m _ ↦ inv_nonneg.mpr (hδ_pos m).le) (Finset.mem_range.mpr hn_lt)
      have hle2 := inv_anti₀ (hδ_pos n) (hδ_le n t (Metric.ball_subset_closedBall ht))
      linarith [inv_nonneg.mpr hqp_half_pos.le]
    · have hle := norm_inv_qPochhammerInf_le_of_norm_le_half hq0 hq1 (hN₀_bd n hn_ge t ht)
      rw [norm_inv] at hle
      have hsum_nn : 0 ≤ ∑ m ∈ Finset.range N₀, (δ m)⁻¹ :=
        Finset.sum_nonneg fun m _ ↦ inv_nonneg.mpr (hδ_pos m).le
      linarith
  let term : ℕ → ℂ → ℂ := fun n t ↦
    (qPochhammerInf (-a * t * (q : ℂ) ^ n) (q : ℂ) /
      qPochhammerInf (-t * (q : ℂ) ^ n) (q : ℂ)) * b ^ n / qPochhammer (q : ℂ) (q : ℂ) n
  have hterm_diff : ∀ n : ℕ, DifferentiableOn ℂ (term n) (Metric.ball w r) := fun n ↦
    (((((TauCeti.differentiable_qPochhammerInf_left hqnorm).comp
        (((differentiable_const _).mul differentiable_id).mul_const _)).differentiableOn.div
      ((TauCeti.differentiable_qPochhammerInf_left hqnorm).comp
        (differentiable_id.neg.mul_const _)).differentiableOn fun t ht h0 ↦ by
          have := hδ_le n t (Metric.ball_subset_closedBall ht)
          dsimp [Function.comp_def] at h0; rw [h0, norm_zero] at this
          linarith [hδ_pos n]).mul
      (differentiableOn_const _)).div (differentiableOn_const _) fun _ _ ↦
        qPochhammer_self_ne_zero_hc hq0 hq1 n)
  let C_num : ℝ := (1 + ‖a‖ * R_b) * Real.exp (‖a‖ * R_b / (1 - q))
  let C_tot : ℝ := C_num * C_den / qPochhammerInf q q
  have hM : ∀ n : ℕ, ∀ t ∈ Metric.ball w r, ‖term n t‖ ≤ C_tot * ‖b‖ ^ n := fun n t ht ↦ by
    have ht_bd : ‖t‖ ≤ R_b := by
      have := norm_sub_norm_le t w; have hlt := (Metric.mem_ball.mp ht).le
      rw [dist_eq_norm] at hlt; linarith
    have hnum_le : ‖qPochhammerInf (-a * t * (q : ℂ) ^ n) (q : ℂ)‖ ≤ C_num := by
      refine (TauCeti.norm_qPochhammerInf_le hqnorm _).trans ?_; rw [hq_norm_eq]
      have hat_le : ‖-a * t * (q : ℂ) ^ n‖ ≤ ‖a‖ * R_b := by
        rw [norm_mul, norm_mul, norm_neg, norm_pow, hq_norm_eq]
        calc ‖a‖ * ‖t‖ * q ^ n ≤ ‖a‖ * R_b * 1 := by gcongr; exact pow_le_one₀ hq0.le hq1.le
          _ = ‖a‖ * R_b := mul_one _
      exact mul_le_mul ((norm_sub_le _ _).trans (by rw [norm_one]; linarith))
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          ((mul_le_of_le_one_left (norm_nonneg _) hq1.le).trans hat_le) (sub_pos.mpr hq1).le))
        (Real.exp_nonneg _) (by positivity)
    have hqp_le : ‖qPochhammer (q : ℂ) (q : ℂ) n‖⁻¹ ≤ (qPochhammerInf q q)⁻¹ := by
      rw [norm_qPochhammer_self_hc hq0.le hq1 n]
      exact inv_anti₀ (qPochhammerInf_self_pos hq0.le hq1) (qPochhammer_self_inf_le hq0.le hq1 n)
    dsimp only [term, C_tot]
    rw [norm_div, norm_mul, norm_div, norm_pow, div_eq_mul_inv (‖qPochhammerInf _ _‖),
      div_eq_mul_inv _ (‖qPochhammer _ _ _‖)]
    calc ‖qPochhammerInf (-a * t * (q : ℂ) ^ n) (q : ℂ)‖ *
            ‖qPochhammerInf (-t * (q : ℂ) ^ n) (q : ℂ)‖⁻¹ * ‖b‖ ^ n *
            ‖qPochhammer (q : ℂ) (q : ℂ) n‖⁻¹
        ≤ (C_num * C_den) * ‖b‖ ^ n * (qPochhammerInf q q)⁻¹ := by
          gcongr; exact hinv_bd n t ht
      _ = C_num * C_den / qPochhammerInf q q * ‖b‖ ^ n := by ring
  have hdiff := (differentiableOn_tsum_of_summable_norm
    ((summable_geometric_of_lt_one (norm_nonneg b) hb).mul_left C_tot) hterm_diff
    Metric.isOpen_ball hM).const_mul (qPochhammerInf b (q : ℂ))
  exact ((hdiff.congr fun t _ ↦ (twoPhi1Merom_def a b (q : ℂ) t).symm).differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr0))).differentiableWithinAt

/-- Identification of `twoPhi1Merom a b (q : ℂ) t` with ${}_2\phi_1(a, b; 0; q, -t)$ on
$\lVert t \rVert < 1$ when $\lVert a \rVert \le 1$ and $\lVert b \rVert < 1$. -/
theorem twoPhi1Merom_eq_basicHypergeom {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b t : ℂ}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ < 1) (ht : ‖t‖ < 1) :
    twoPhi1Merom a b (q : ℂ) t = basicHypergeom ![a, b] ![0] (q : ℂ) (-t) := by
  have hqnorm := q_norm_lt_one_hc hq0 hq1
  by_cases hb0 : b = 0
  · subst hb0
    rw [twoPhi1Merom_def, TauCeti.qPochhammerInf_zero_left, one_mul, tsum_eq_single 0]
    · simp only [pow_zero, mul_one, div_one, TauCeti.qPochhammer_zero]
      rw [← QCalculus.phi21_def, phi21_eq_tsum_hc]
      have hbin := QCalculus.tsum_qBinomial a hqnorm (by simpa [norm_neg] using ht : ‖-t‖ < 1)
      rw [show -a * t = a * -t by ring, ← hbin]
      exact tsum_congr fun n ↦ by simp [TauCeti.qPochhammer_zero_left]
    · intro n hn; simp [zero_pow hn]
  · have ht_neg : ‖-t‖ < 1 := by simpa [norm_neg] using ht
    have haz : ∀ k : ℕ, a * (-t) * (q : ℂ) ^ k ≠ 1 := fun k hk ↦ by
      have hlt : ‖a * (-t) * (q : ℂ) ^ k‖ < 1 := by
        rw [norm_mul, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
        calc ‖a‖ * ‖t‖ * q ^ k ≤ 1 * ‖t‖ * 1 := by gcongr; exact pow_le_one₀ hq0.le hq1.le
          _ = ‖t‖ := by ring
          _ < 1 := ht
      rw [hk, norm_one] at hlt; exact lt_irrefl 1 hlt
    have hheine := QCalculus.heine_first_transform a (b := b) (c := (0 : ℂ)) (q := (q : ℂ))
      (z := -t) hqnorm ht_neg hb hb0 (fun _ ↦ by simp) haz
    have ht_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqnorm ht_neg
    have hat_lt : ‖-a * t‖ < 1 := by
      rw [norm_mul, norm_neg]; calc ‖a‖ * ‖t‖ ≤ 1 * ‖t‖ := by gcongr
        _ < 1 := by linarith
    have hat_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqnorm hat_lt
    rw [← QCalculus.phi21_def, hheine, zero_div, phi21_eq_tsum_hc,
      TauCeti.qPochhammerInf_zero_left, one_mul, mul_div_assoc,
      mul_assoc (qPochhammerInf b (q : ℂ)), ← tsum_mul_left, twoPhi1Merom_def]
    congr 1; refine tsum_congr fun n ↦ ?_
    rw [TauCeti.qPochhammer_zero_left, one_mul, show a * (-t) = -a * t by ring,
      TauCeti.qPochhammerInf_eq_qPochhammer_mul hqnorm (-a * t) n,
      TauCeti.qPochhammerInf_eq_qPochhammer_mul hqnorm (-t) n]
    have h1 : qPochhammer (-(a * t)) (q : ℂ) n ≠ 0 := by
      rw [show -(a * t) = -a * t by ring]
      exact left_ne_zero_of_mul
        (TauCeti.qPochhammerInf_eq_qPochhammer_mul hqnorm (-a * t) n ▸ hat_inf)
    have h2 : qPochhammer (-t) (q : ℂ) n ≠ 0 :=
      left_ne_zero_of_mul (TauCeti.qPochhammerInf_eq_qPochhammer_mul hqnorm (-t) n ▸ ht_inf)
    field_simp [h1, h2, qPochhammer_self_ne_zero_hc hq0 hq1 n, ht_inf]

private lemma analyticOnNhd_qBorelMerom_div_q_hc {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (a b : ℂ) :
    AnalyticOnNhd ℂ
      (fun t ↦ qBorelMerom (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) (t / (q : ℂ)))
      (poleSetHC q)ᶜ := by
  have hopen := isOpen_poleSetHC_compl hq0 hq1
  rw [analyticOnNhd_iff_differentiableOn hopen]; intro w hw
  have hq_ne := q_ne_zero_hc hq0
  have hq_real_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  obtain ⟨M, hM, D, hD, hsum⟩ := exists_bound_sum_dCoeff_mul_alphaCoeff hq0 hq1
    (by positivity : 0 < ‖a + b‖ + 1) (by positivity : 0 < ‖a * b‖ + 1)
    (norm_twoPhi0ACoeff_le a b) (norm_twoPhi0BCoeff_le a b)
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (by positivity : 0 < ‖w‖ + 2)) hq1
  have hK_gt : ∀ m : ℕ, K ≤ m → ‖w‖ + 2 < q ^ (-(m : ℤ)) := fun m hm ↦ by
    rw [zpow_neg, zpow_natCast]
    exact (lt_inv_comm₀ (pow_pos hq0 m) (show 0 < ‖w‖ + 2 by positivity)).mp
      ((pow_le_pow_of_le_one hq0.le hq1.le hm).trans_lt hK)
  have hfin : ∃ d : ℝ, 0 < d ∧ ∀ m : ℕ, m < K → d ≤ ‖w + (q : ℂ) ^ (-(m : ℤ))‖ := by
    clear hK hK_gt
    induction K with
    | zero => exact ⟨1, one_pos, fun m hm ↦ absurd hm (Nat.not_lt_zero m)⟩
    | succ K ih =>
      obtain ⟨d, hd0, hdm⟩ := ih
      have hne : w + (q : ℂ) ^ (-(K : ℤ)) ≠ 0 := fun h0 ↦
        hw (Set.mem_iUnion.mpr ⟨K, Set.mem_singleton_iff.mpr (eq_neg_of_add_eq_zero_left h0)⟩)
      refine ⟨min d ‖w + (q : ℂ) ^ (-(K : ℤ))‖, lt_min hd0 (norm_pos_iff.mpr hne), fun m hm ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
      · exact (min_le_left _ _).trans (hdm m hlt)
      · exact min_le_right _ _
  obtain ⟨d, hd0, hdm⟩ := hfin
  set r := min (d / 2) 1; have hr0 : 0 < r := lt_min (half_pos hd0) one_pos
  set δ := r / q; have hδ0 : 0 < δ := div_pos hr0 hq0
  have hsep : ∀ t ∈ Metric.ball w r, ∀ m : ℕ, δ ≤ ‖t / (q : ℂ) + (q : ℂ) ^ (-(m + 1 : ℤ))‖ :=
    fun t ht m ↦ by
      have ht_w : ‖t - w‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using ht
      have hdiff : t / (q : ℂ) + (q : ℂ) ^ (-(m + 1 : ℤ)) =
          ((t - w) + (w + (q : ℂ) ^ (-(m : ℤ)))) / (q : ℂ) := by
        rw [show -(m + 1 : ℤ) = -(m : ℤ) - 1 by ring, zpow_sub₀ hq_ne, zpow_one]
        field_simp [hq_ne]; ring
      rw [hdiff, norm_div, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      refine div_le_div_of_nonneg_right ?_ hq0.le
      rcases lt_or_ge m K with hm_lt | hm_ge
      · have hw_m := hdm m hm_lt
        have htri : ‖w + (q : ℂ) ^ (-(m : ℤ))‖ ≤
            ‖(t - w) + (w + (q : ℂ) ^ (-(m : ℤ)))‖ + ‖t - w‖ := by
          have h1 := norm_add_le ((t - w) + (w + (q : ℂ) ^ (-(m : ℤ)))) (-(t - w))
          rw [show (t - w) + (w + (q : ℂ) ^ (-(m : ℤ))) + -(t - w) =
            w + (q : ℂ) ^ (-(m : ℤ)) by ring, norm_neg] at h1; exact h1
        have : r ≤ d / 2 := min_le_left _ _; linarith
      · have hq_gt := hK_gt m hm_ge; have : r ≤ 1 := min_le_right _ _
        have ht_bd : ‖t‖ < ‖w‖ + 1 := by have := norm_sub_norm_le t w; linarith
        have hqnorm_eq : ‖(q : ℂ) ^ (-(m : ℤ))‖ = q ^ (-(m : ℤ)) := by
          rw [norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
        have htri : q ^ (-(m : ℤ)) - ‖t‖ ≤ ‖t + (q : ℂ) ^ (-(m : ℤ))‖ := by
          rw [← hqnorm_eq, ← norm_neg t]
          simpa [add_comm] using norm_sub_norm_le ((q : ℂ) ^ (-(m : ℤ))) (-t)
        rw [show (t - w) + (w + (q : ℂ) ^ (-(m : ℤ))) = t + (q : ℂ) ^ (-(m : ℤ)) by ring]; linarith
  let term : ℕ → ℂ → ℂ := fun l t ↦
    (t / (q : ℂ)) ^ l * (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1) *
      ∑ m ∈ Finset.range (l + 1),
        dCoeff (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) m *
          alphaCoeff (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) (l - m) /
          (t / (q : ℂ) + (q : ℂ) ^ (-(m + 1 : ℤ)))
  have hterm_diff : ∀ l : ℕ, DifferentiableOn ℂ (term l) (Metric.ball w r) := fun l ↦
    ((differentiableOn_id.div_const (q : ℂ)).pow l |>.mul (differentiableOn_const _)).mul
      (DifferentiableOn.fun_sum fun m _ ↦ DifferentiableOn.div (differentiableOn_const _)
        ((differentiableOn_id.div_const (q : ℂ)).add (differentiableOn_const _)) fun t ht h0 ↦ by
          have := hsep t ht m; rw [h0, norm_zero] at this; linarith)
  set T : ℝ := (‖w‖ + r) / q
  let u : ℕ → ℝ := fun l ↦
    (M / (q * δ)) * (q ^ (l.choose 2) * (D * T / q) ^ l / qPochhammer q q l)
  have hM_sum : Summable u :=
    (QCalculus.summable_norm_euler_qPochhammerInf (q := q) hq_real_norm
      (-(D * T / q))).mul_left (M / (q * δ)) |>.congr fun l ↦ by
        have hqp_pos := qPochhammer_self_pos hq0.le hq1 l
        have hnn : 0 ≤ q ^ (l.choose 2) * (D * T / q) ^ l / qPochhammer q q l := by positivity
        rw [show (-1 : ℝ) ^ l * q ^ (l.choose 2) * (-(D * T / q)) ^ l =
            q ^ (l.choose 2) * (D * T / q) ^ l by rw [← mul_rotate, ← mul_pow]; ring_nf,
          Real.norm_of_nonneg hnn]
  have hchoose_fn : ∀ l : ℕ, ((l.choose 2 : ℕ) : ℤ) = (l : ℤ) * ((l : ℤ) - 1) / 2 := fun l ↦ by
    induction l with
    | zero => simp
    | succ m ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, ih]
      obtain ⟨k, hk⟩ := Int.even_mul_pred_self (m : ℤ)
      have h1 : (m : ℤ) * ((m : ℤ) - 1) / 2 = k := by omega
      have h2 : ((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - 1) = 2 * (k + m) := by
        rw [mul_add 2 k, two_mul k, ← hk]; push_cast; ring
      rw [h1, h2]; omega
  have hM_bound : ∀ l : ℕ, ∀ t ∈ Metric.ball w r, ‖term l t‖ ≤ u l := fun l t ht ↦ by
    dsimp only [term, u]
    have ht_bd : ‖t / (q : ℂ)‖ ≤ T := by
      have hdist : ‖t - w‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using ht
      have ht_le : ‖t‖ ≤ ‖w‖ + r := by
        have := norm_sub_le (t - w) (-w)
        rw [show (t - w) - (-w) = t by ring, norm_neg] at this; linarith
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      exact div_le_div_of_nonneg_right ht_le hq0.le
    have hinner : ‖∑ m ∈ Finset.range (l + 1),
        dCoeff (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) m *
          alphaCoeff (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) (l - m) /
          (t / (q : ℂ) + (q : ℂ) ^ (-(m + 1 : ℤ)))‖ ≤ (M * D ^ l) / δ :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m _ ↦ by
        rw [norm_div]; exact div_le_div_of_nonneg_left (norm_nonneg _) hδ0 (hsep t ht m)).trans
        ((Finset.sum_div _ _ _).symm.trans_le (div_le_div_of_nonneg_right (hsum l) hδ0.le)))
    have hqexp : (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1 : ℤ) =
        ((l.choose 2 : ℕ) : ℤ) - ((l : ℤ) + 1) := by
      rw [hchoose_fn l]; obtain ⟨k, hk⟩ := Int.even_mul_pred_self (l : ℤ)
      have h1 : (l : ℤ) * ((l : ℤ) - 1) / 2 = k := by omega
      have h2 : (l : ℤ) * ((l : ℤ) - 3) = 2 * (k - l) := by linarith
      omega
    have hqnorm_pow : ‖(q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1)‖ =
        q ^ (l.choose 2) / (q ^ l * q) := by
      rw [hqexp, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le,
        zpow_sub₀ hq0.ne', zpow_natCast, zpow_add₀ hq0.ne', zpow_natCast, zpow_one]
    have hqp_pos := qPochhammer_self_pos hq0.le hq1 l
    have hqp_le : qPochhammer q q l ≤ 1 := by
      rw [TauCeti.qPochhammer_def]
      exact (Finset.prod_induction _ (fun x : ℝ ↦ 0 ≤ x ∧ x ≤ 1)
        (fun _ _ h₁ h₂ ↦ ⟨mul_nonneg h₁.1 h₂.1, (mul_le_of_le_one_left h₂.1 h₁.2).trans h₂.2⟩)
        ⟨zero_le_one, le_rfl⟩ fun k _ ↦
          ⟨sub_nonneg.mpr ((mul_le_of_le_one_right hq0.le
            (pow_le_one₀ hq0.le hq1.le)).trans hq1.le),
           sub_le_self 1 (mul_nonneg hq0.le (pow_nonneg hq0.le k))⟩).2
    rw [norm_mul, norm_mul, norm_pow, hqnorm_pow]
    calc ‖t / (q : ℂ)‖ ^ l * (q ^ (l.choose 2) / (q ^ l * q)) * ‖∑ m ∈ Finset.range (l + 1), _‖
        ≤ T ^ l * (q ^ (l.choose 2) / (q ^ l * q)) * ((M * D ^ l) / δ) := by gcongr
      _ = (M / (q * δ)) * (q ^ (l.choose 2) * (D * T / q) ^ l) := by
            dsimp only [T]; rw [div_pow, div_pow, mul_pow, div_pow]; field_simp [hq0.ne', hδ0.ne']
      _ ≤ (M / (q * δ)) * (q ^ (l.choose 2) * (D * T / q) ^ l / qPochhammer q q l) := by
            gcongr; exact le_div_self (by positivity) hqp_pos hqp_le
  have hdiff_ball := differentiableOn_tsum_of_summable_norm hM_sum hterm_diff Metric.isOpen_ball
    hM_bound
  exact ((hdiff_ball.congr fun t _ ↦ by dsimp only [term]; rw [qBorelMerom_def]).differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr0))).differentiableWithinAt

/-- Global identification of `twoPhi1Merom a b (q : ℂ) t` with
`qBorelMerom (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) (t / (q : ℂ))`
away from the poles $-q^{-m}$ ($m \in \mathbb{N}$). -/
theorem twoPhi1Merom_eq_qBorelMerom {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b : ℂ}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ < 1) {t : ℂ} (ht : ∀ m : ℕ, t ≠ -((q : ℂ) ^ (-(m : ℤ)))) :
    twoPhi1Merom a b (q : ℂ) t =
      qBorelMerom (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) (t / (q : ℂ)) := by
  have hq_ne := q_ne_zero_hc hq0
  have hf1 := analyticOnNhd_twoPhi1Merom hq0 hq1 a hb
  have hf2 := analyticOnNhd_qBorelMerom_div_q_hc hq0 hq1 a b
  have h0_mem : (0 : ℂ) ∈ (poleSetHC q)ᶜ := fun h ↦ by
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp h
    exact (neg_ne_zero.mpr (zpow_ne_zero _ hq_ne)).symm (Set.mem_singleton_iff.mp hm)
  have hev : twoPhi1Merom a b (q : ℂ) =ᶠ[𝓝 (0 : ℂ)]
      fun s ↦ qBorelMerom (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) (s / (q : ℂ)) := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 one_pos) fun s hs ↦ ?_
    have hs_lt : ‖s‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hs
    rw [twoPhi1Merom_eq_basicHypergeom hq0 hq1 ha hb hs_lt,
      basicHypergeom_two_one_zero_eq_qBorelMerom hq0 hq1 a b hs_lt]
  have ht_mem : t ∈ (poleSetHC q)ᶜ := fun h ↦ by
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp h; exact ht m (Set.mem_singleton_iff.mp hm)
  exact hf1.eqOn_of_preconnected_of_eventuallyEq hf2 (isPreconnected_poleSetHC_compl q) h0_mem hev
    ht_mem

private lemma norm_qPochhammerInf_ratio_le_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a : ℂ} (ha : ‖a‖ ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    ‖qPochhammerInf (-a * (s : ℂ)) (q : ℂ) / qPochhammerInf (-(s : ℂ)) (q : ℂ)‖ ≤ 1 := by
  have hqnorm := q_norm_lt_one_hc hq0 hq1
  have hqnorm_r : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
  have hden_pos : 0 < qPochhammerInf (-s) q := by
    have hmul := TauCeti.multipliable_one_sub_pow_mul hqnorm_r (-s)
    have h2 : 1 ≤ ∏' k : ℕ, (1 - q ^ (k + 1) * (-s)) :=
      ge_of_tendsto hmul.hasProd.tendsto_prod_nat (Eventually.of_forall fun N ↦
        Finset.prod_induction _ (1 ≤ ·) (fun _ _ h₁ h₂ ↦ one_le_mul_of_one_le_of_one_le h₁ h₂)
          le_rfl fun k _ ↦ by
          have := mul_nonneg (pow_nonneg hq0.le (k + 1)) hs; linarith)
    rw [TauCeti.qPochhammerInf_def]; nlinarith
  have hden_eq : ‖qPochhammerInf (-(s : ℂ)) (q : ℂ)‖ = qPochhammerInf (-s) q := by
    refine tendsto_nhds_unique (TauCeti.tendsto_qPochhammer hqnorm (-(s : ℂ))).norm ?_
    refine (TauCeti.tendsto_qPochhammer hqnorm_r (-s)).congr fun N ↦ ?_
    rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, norm_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hnn : 0 ≤ 1 - (-s) * q ^ k := by
      have : 0 ≤ s * q ^ k := mul_nonneg hs (pow_nonneg hq0.le k); linarith
    rw [← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hnn]
  have hnum_le : ‖qPochhammerInf (-a * (s : ℂ)) (q : ℂ)‖ ≤ qPochhammerInf (-s) q := by
    refine le_of_tendsto_of_tendsto (TauCeti.tendsto_qPochhammer hqnorm (-a * (s : ℂ))).norm
      (TauCeti.tendsto_qPochhammer hqnorm_r (-s)) (Eventually.of_forall fun N ↦ ?_)
    dsimp only; rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, norm_prod]
    gcongr with k _
    calc ‖1 - -a * (s : ℂ) * (q : ℂ) ^ k‖
        ≤ ‖(1 : ℂ)‖ + ‖-a * (s : ℂ) * (q : ℂ) ^ k‖ := norm_sub_le _ _
      _ = 1 + ‖a‖ * s * q ^ k := by
          rw [norm_one, norm_mul, norm_mul, norm_neg, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg hs, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      _ ≤ 1 + 1 * s * q ^ k := by gcongr
      _ = 1 - (-s) * q ^ k := by ring
  rw [norm_div, hden_eq]; exact (div_le_one hden_pos).mpr hnum_le

/-- Uniform constant bound on `twoPhi1Merom a b (q : ℂ) t` for all $t \ge 0$ when
$\lVert a \rVert \le 1$ and $\lVert b \rVert < 1$. -/
theorem norm_twoPhi1Merom_le_const_of_nonneg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b : ℂ}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ < 1) :
    ∃ C > (0 : ℝ), ∀ t : ℝ, 0 ≤ t → ‖twoPhi1Merom a b (q : ℂ) (t : ℂ)‖ ≤ C := by
  have hsum : Summable fun n : ℕ ↦ ‖b‖ ^ n / qPochhammer q q n :=
    ((summable_geometric_of_lt_one (norm_nonneg b) hb).mul_left
      (qPochhammerInf q q)⁻¹).of_nonneg_of_le (fun _ ↦ div_nonneg (pow_nonneg (norm_nonneg b) _)
      (qPochhammer_self_pos hq0.le hq1 _).le) fun n ↦ by
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (qPochhammerInf_self_pos hq0.le hq1) (qPochhammer_self_inf_le hq0.le hq1 n))
        (pow_nonneg (norm_nonneg b) n)
  let C := ‖qPochhammerInf b (q : ℂ)‖ * (∑' n : ℕ, ‖b‖ ^ n / qPochhammer q q n) + 1
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ ‖qPochhammerInf b (q : ℂ)‖ * (∑' n : ℕ, ‖b‖ ^ n / qPochhammer q q n) :=
      mul_nonneg (norm_nonneg _) (tsum_nonneg fun n ↦ div_nonneg (pow_nonneg (norm_nonneg b) n)
        (qPochhammer_self_pos hq0.le hq1 n).le)
    dsimp only [C]; linarith
  refine ⟨C, hC_pos, fun t ht ↦ ?_⟩
  have hbd : ∀ n : ℕ, ‖(qPochhammerInf (-a * (t : ℂ) * (q : ℂ) ^ n) (q : ℂ) /
        qPochhammerInf (-(t : ℂ) * (q : ℂ) ^ n) (q : ℂ)) *
        b ^ n / qPochhammer (q : ℂ) (q : ℂ) n‖ ≤ ‖b‖ ^ n / qPochhammer q q n := fun n ↦ by
    have hrat := norm_qPochhammerInf_ratio_le_one hq0 hq1 ha (mul_nonneg ht (pow_nonneg hq0.le n))
    rw [show -a * (t : ℂ) * (q : ℂ) ^ n = -a * ((t * q ^ n : ℝ) : ℂ) by push_cast; ring,
      show -(t : ℂ) * (q : ℂ) ^ n = -((t * q ^ n : ℝ) : ℂ) by push_cast; ring,
      norm_div, norm_mul, norm_pow, norm_qPochhammer_self_hc hq0.le hq1 n]
    simpa only [one_mul] using
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hrat (pow_nonneg (norm_nonneg b) n))
        (qPochhammer_self_pos hq0.le hq1 n).le
  have hterm_sum := hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd
  rw [twoPhi1Merom_def, norm_mul]
  calc ‖qPochhammerInf b (q : ℂ)‖ * ‖∑' n : ℕ, _‖
      ≤ ‖qPochhammerInf b (q : ℂ)‖ * ∑' n : ℕ, ‖_‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hterm_sum) (norm_nonneg _)
    _ ≤ ‖qPochhammerInf b (q : ℂ)‖ * ∑' n : ℕ, ‖b‖ ^ n / qPochhammer q q n :=
        mul_le_mul_of_nonneg_left (hterm_sum.tsum_le_tsum hbd hsum) (norm_nonneg _)
    _ ≤ C := by dsimp only [C]; linarith

/-- Algebraic decay of `twoPhi1Merom a b (q : ℂ) t` on $(0, \infty)$ when $\lVert a \rVert < 1$
and $\lVert b \rVert < 1$. -/
theorem norm_twoPhi1Merom_le_rpow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b : ℂ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    ∃ C > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ t ∈ Set.Ioi (0 : ℝ),
      ‖twoPhi1Merom a b (q : ℂ) (t : ℂ)‖ ≤ C * (1 + t) ^ (-ε) := by
  have hqnorm := q_norm_lt_one_hc hq0 hq1; have hq_ne := q_ne_zero_hc hq0
  let r₁ : ℝ := (1 + ‖a‖) / 2
  have hr₁_pos : 0 < r₁ := by positivity
  have hr₁_lt : r₁ < 1 := by dsimp only [r₁]; linarith
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < (1 - ‖a‖) / 2) hq1
  let β : ℝ := Real.sqrt ‖b‖
  have hβ_nn : 0 ≤ β := Real.sqrt_nonneg _
  have hβ_lt : β < 1 :=
    (Real.sqrt_lt' (by positivity : (0 : ℝ) < 1)).mpr (by simpa using hb)
  have hβ_sq : β ^ 2 = ‖b‖ := Real.sq_sqrt (norm_nonneg b)
  let ρ : ℝ := max r₁ β
  have hρ_pos : 0 < ρ := lt_max_iff.mpr (Or.inl hr₁_pos)
  have hρ_lt : ρ < 1 := max_lt hr₁_lt hβ_lt
  have hlog_q_neg : Real.log q < 0 := Real.log_neg hq0 hq1
  let ε : ℝ := (-Real.log ρ) / (-Real.log q)
  have hε_pos : 0 < ε := div_pos (neg_pos.mpr (Real.log_neg hρ_pos hρ_lt)) (neg_pos.mpr hlog_q_neg)
  have hsum_β : Summable fun n : ℕ ↦ β ^ n / qPochhammer q q n :=
    ((summable_geometric_of_lt_one hβ_nn hβ_lt).mul_left (qPochhammerInf q q)⁻¹).of_nonneg_of_le
      (fun _ ↦ div_nonneg (pow_nonneg hβ_nn _) (qPochhammer_self_pos hq0.le hq1 _).le) fun n ↦ by
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (qPochhammerInf_self_pos hq0.le hq1) (qPochhammer_self_inf_le hq0.le hq1 n))
        (pow_nonneg hβ_nn n)
  have hshift_bd : ∀ (s : ℝ) (m : ℕ), 1 ≤ s →
      ‖qPochhammerInf (-a * ((s * q ^ (-(m : ℤ)) : ℝ) : ℂ)) (q : ℂ) /
        qPochhammerInf (-((s * q ^ (-(m : ℤ)) : ℝ) : ℂ)) (q : ℂ)‖ ≤
      r₁ ^ (-(J : ℤ)) * r₁ ^ m := fun s m hs1 ↦ by
    have hm_shift : ∀ w : ℂ, qPochhammerInf (w * (q : ℂ) ^ (-(m : ℤ))) (q : ℂ) =
        (∏ j ∈ Finset.range m, (1 - w * (q : ℂ) ^ (-((j + 1 : ℕ) : ℤ)))) *
          qPochhammerInf w (q : ℂ) := fun w ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep := TauCeti.qPochhammerInf_eq_mul_shift hqnorm
          (w * (q : ℂ) ^ (-((m + 1 : ℕ) : ℤ)))
        have hexp : w * (q : ℂ) ^ (-((m + 1 : ℕ) : ℤ)) * (q : ℂ) = w * (q : ℂ) ^ (-(m : ℤ)) := by
          rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ hq_ne, zpow_neg_one]
          field_simp [hq_ne]
        rw [hexp] at hstep; rw [hstep, ih, Finset.prod_range_succ]; ring
    have hnum_eq : (-a * ((s * q ^ (-(m : ℤ)) : ℝ) : ℂ)) =
        (-a * (s : ℂ)) * (q : ℂ) ^ (-(m : ℤ)) := by push_cast; ring
    have hden_eq : (-((s * q ^ (-(m : ℤ)) : ℝ) : ℂ)) =
        (-(s : ℂ)) * (q : ℂ) ^ (-(m : ℤ)) := by push_cast; ring
    rw [hnum_eq, hden_eq, hm_shift (-a * (s : ℂ)), hm_shift (-(s : ℂ)), mul_div_mul_comm]
    have hprod_eq : (∏ j ∈ Finset.range m,
          (1 - -a * (s : ℂ) * (q : ℂ) ^ (-((j + 1 : ℕ) : ℤ)))) /
        (∏ j ∈ Finset.range m,
          (1 - -(s : ℂ) * (q : ℂ) ^ (-((j + 1 : ℕ) : ℤ)))) =
        ∏ j ∈ Finset.range m,
          ((1 + a * (s : ℂ) * (q : ℂ) ^ (-((j + 1 : ℕ) : ℤ))) /
            (1 + (s : ℂ) * (q : ℂ) ^ (-((j + 1 : ℕ) : ℤ)))) := by
      rw [← Finset.prod_div_distrib]; exact Finset.prod_congr rfl fun j _ ↦ by ring_nf
    rw [norm_mul, hprod_eq, norm_prod]
    refine (mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      (norm_qPochhammerInf_ratio_le_one hq0 hq1 ha.le (by linarith))).trans ?_
    have hfac_bd : ∀ j : ℕ, ‖(1 + a * (s : ℂ) * (q : ℂ) ^ (-((j + 1 : ℕ) : ℤ))) /
        (1 + (s : ℂ) * (q : ℂ) ^ (-((j + 1 : ℕ) : ℤ)))‖ ≤ if j < J then 1 else r₁ := fun j ↦ by
      have hsqj_nn : 0 ≤ s * q ^ (-((j + 1 : ℕ) : ℤ)) :=
        mul_nonneg (by linarith) (zpow_nonneg hq0.le _)
      have hden_val : ‖1 + (s : ℂ) * (q : ℂ) ^ (-((j + 1 : ℕ) : ℤ))‖ =
          1 + s * q ^ (-((j + 1 : ℕ) : ℤ)) := by
        rw [← Complex.ofReal_zpow, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add,
          Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      split_ifs with hlt
      · rw [norm_div, hden_val]
        refine (div_le_one (by linarith)).mpr ((norm_add_le _ _).trans ?_)
        rw [norm_one, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
        have : ‖a‖ * s * q ^ (-((j + 1 : ℕ) : ℤ)) ≤ 1 * s * q ^ (-((j + 1 : ℕ) : ℤ)) := by
          gcongr
        linarith
      · have hj := not_lt.mp hlt
        have hsqj_ne : (s : ℂ) * (q : ℂ) ^ (-((j + 1 : ℕ) : ℤ)) ≠ 0 := by
          rw [← Complex.ofReal_zpow, ← Complex.ofReal_mul]
          exact Complex.ofReal_ne_zero.mpr (mul_pos (by linarith) (zpow_pos hq0 _)).ne'
        have hrat_eq : (1 + a * (s : ℂ) * (q : ℂ) ^ (-((j + 1 : ℕ) : ℤ))) /
              (1 + (s : ℂ) * (q : ℂ) ^ (-((j + 1 : ℕ) : ℤ))) =
            (a + (q : ℂ) ^ (j + 1) / (s : ℂ)) / (1 + (q : ℂ) ^ (j + 1) / (s : ℂ)) := by
          field_simp [hsqj_ne, show (s : ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr (by linarith)]
          rw [zpow_neg, zpow_natCast]; field_simp [pow_ne_zero (j + 1) hq_ne]; ring
        have hden_ge : 1 ≤ ‖1 + (q : ℂ) ^ (j + 1) / (s : ℂ)‖ := by
          rw [← Complex.ofReal_pow, ← Complex.ofReal_div, ← Complex.ofReal_one,
            ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          linarith [show 0 ≤ q ^ (j + 1) / s by positivity]
        have hnum_le : ‖a + (q : ℂ) ^ (j + 1) / (s : ℂ)‖ ≤ r₁ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le,
            Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          have hq_div : q ^ (j + 1) / s ≤ q ^ J / 1 :=
            div_le_div₀ (pow_nonneg hq0.le _) (pow_le_pow_of_le_one hq0.le hq1.le (by omega))
              one_pos hs1
          calc ‖a‖ + q ^ (j + 1) / s ≤ ‖a‖ + q ^ J / 1 := by linarith
            _ ≤ ‖a‖ + (1 - ‖a‖) / 2 := by rw [div_one]; linarith [hJ]
            _ = r₁ := by dsimp only [r₁]; ring
        rw [hrat_eq, norm_div]; exact (div_le_self (norm_nonneg _) hden_ge).trans hnum_le
    calc ∏ j ∈ Finset.range m, ‖(1 + a * (s : ℂ) * (q : ℂ) ^ (-((j + 1 : ℕ) : ℤ))) /
            (1 + (s : ℂ) * (q : ℂ) ^ (-((j + 1 : ℕ) : ℤ)))‖
        ≤ ∏ j ∈ Finset.range m, (if j < J then (1 : ℝ) else r₁) := by
          gcongr with j _; exact hfac_bd j
      _ = (∏ j ∈ Finset.range m, (if j < J then r₁⁻¹ else (1 : ℝ))) * r₁ ^ m := by
          rw [show r₁ ^ m = ∏ _j ∈ Finset.range m, r₁ by rw [Finset.prod_const, Finset.card_range],
            ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          split_ifs <;> simp [inv_mul_cancel₀ hr₁_pos.ne']
      _ ≤ (∏ _j ∈ Finset.range J, r₁⁻¹) * r₁ ^ m := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr₁_pos.le _)
          rw [← Finset.prod_filter]
          refine Finset.prod_le_prod_of_injOn₀ id (fun _ _ _ _ h ↦ h) ?_
            (fun _ _ ↦ le_rfl) (fun _ _ ↦ by positivity)
            (fun _ _ _ ↦ (one_le_inv₀ hr₁_pos).mpr hr₁_lt.le)
          simp only [Finset.image_id, Finset.subset_iff, Finset.mem_filter, Finset.mem_range]
          exact fun _ hj ↦ hj.2
      _ = r₁ ^ (-(J : ℤ)) * r₁ ^ m := by
          rw [Finset.prod_const, Finset.card_range, zpow_neg, zpow_natCast, inv_pow]
  obtain ⟨C₀, _, hC₀⟩ := norm_twoPhi1Merom_le_const_of_nonneg hq0 hq1 ha.le hb
  let C_inf := ‖qPochhammerInf b (q : ℂ)‖ * r₁ ^ (-(J : ℤ)) * ∑' n : ℕ, β ^ n / qPochhammer q q n
  have hCinf_nn : 0 ≤ C_inf := by
    dsimp only [C_inf]
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (zpow_nonneg hr₁_pos.le _))
      (tsum_nonneg fun n ↦ div_nonneg (pow_nonneg hβ_nn n) (qPochhammer_self_pos hq0.le hq1 n).le)
  let C_tot := max (C₀ * (2 : ℝ) ^ ε) (C_inf * (2 / q) ^ ε) + 1
  refine ⟨C_tot, by positivity, ε, hε_pos, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := Set.mem_Ioi.mp ht
  rcases lt_or_ge t 1 with ht1 | ht1
  · calc ‖twoPhi1Merom a b (q : ℂ) (t : ℂ)‖ ≤ C₀ := hC₀ t ht_pos.le
      _ = (C₀ * (2 : ℝ) ^ ε) * (2 : ℝ) ^ (-ε) := by
          rw [mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ C_tot * (1 + t) ^ (-ε) := by
          refine mul_le_mul ?_ (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
            (by linarith)) (by positivity) (by positivity)
          dsimp only [C_tot]; linarith [le_max_left (C₀ * (2 : ℝ) ^ ε) (C_inf * (2 / q) ^ ε)]
  · let k : ℕ := Nat.floor (Real.log t / (-Real.log q))
    let s : ℝ := t * q ^ k
    have hk_le := Nat.floor_le (div_nonneg (Real.log_nonneg ht1) (neg_pos.mpr hlog_q_neg).le)
    have hk_lt := Nat.lt_floor_add_one (Real.log t / (-Real.log q))
    have hs_ge1 : 1 ≤ s := by
      have hlog_s : 0 ≤ Real.log s := by
        dsimp only [s]; rw [Real.log_mul ht_pos.ne' (pow_ne_zero k hq0.ne'), Real.log_pow]
        have h1 : (k : ℝ) * (-Real.log q) ≤ Real.log t :=
          (le_div_iff₀ (neg_pos.mpr hlog_q_neg)).mp hk_le
        linarith
      have h1 := Real.exp_le_exp.mpr hlog_s
      rwa [Real.exp_zero, Real.exp_log (mul_pos ht_pos (pow_pos hq0 k))] at h1
    have hs_lt_qinv : s < q⁻¹ := by
      have hlog_s : Real.log s < -Real.log q := by
        dsimp only [s]; rw [Real.log_mul ht_pos.ne' (pow_ne_zero k hq0.ne'), Real.log_pow]
        have h1 : Real.log t < ((k : ℝ) + 1) * (-Real.log q) :=
          (div_lt_iff₀ (neg_pos.mpr hlog_q_neg)).mp hk_lt
        linarith
      rw [← Real.log_inv] at hlog_s
      have h1 := Real.exp_lt_exp.mpr hlog_s
      rwa [Real.exp_log (mul_pos ht_pos (pow_pos hq0 k)), Real.exp_log (inv_pos.mpr hq0)] at h1
    have ht_eq : t = s * q ^ (-(k : ℤ)) := by
      dsimp only [s]
      rw [zpow_neg, zpow_natCast, mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hq0.ne'), mul_one]
    have hterm_bd : ∀ n : ℕ,
        ‖(qPochhammerInf (-a * (t : ℂ) * (q : ℂ) ^ n) (q : ℂ) /
            qPochhammerInf (-(t : ℂ) * (q : ℂ) ^ n) (q : ℂ)) *
          b ^ n / qPochhammer (q : ℂ) (q : ℂ) n‖ ≤
        (r₁ ^ (-(J : ℤ)) * ρ ^ k) * (β ^ n / qPochhammer q q n) := fun n ↦ by
      have hbn : ‖b‖ ^ n = β ^ n * β ^ n := by
        rw [← hβ_sq, ← pow_mul, mul_comm 2 n, pow_mul, sq]
      rw [norm_div, norm_mul, norm_pow, norm_qPochhammer_self_hc hq0.le hq1 n]
      have hqp_pos := (qPochhammer_self_pos hq0.le hq1 n).le
      rcases lt_or_ge n k with hnk | hkn
      · have htqn : t * q ^ n = s * q ^ (-((k - n : ℕ) : ℤ)) := by
          rw [ht_eq, mul_assoc, ← zpow_natCast q n, ← zpow_add₀ hq0.ne',
            show -(k : ℤ) + (n : ℤ) = -((k - n : ℕ) : ℤ) by omega]
        have hsh := hshift_bd s (k - n) hs_ge1
        rw [show -a * (t : ℂ) * (q : ℂ) ^ n = -a * ((t * q ^ n : ℝ) : ℂ) by push_cast; ring,
          show -(t : ℂ) * (q : ℂ) ^ n = -((t * q ^ n : ℝ) : ℂ) by push_cast; ring, htqn]
        calc ‖_‖ * ‖b‖ ^ n / qPochhammer q q n
            ≤ (r₁ ^ (-(J : ℤ)) * r₁ ^ (k - n)) * (β ^ n * β ^ n) / qPochhammer q q n := by
              rw [hbn]; gcongr
          _ ≤ (r₁ ^ (-(J : ℤ)) * ρ ^ (k - n)) * (ρ ^ n * β ^ n) / qPochhammer q q n := by
              gcongr
              · exact le_max_left _ _
              · exact le_max_right _ _
          _ = r₁ ^ (-(J : ℤ)) * (ρ ^ (k - n) * ρ ^ n) * (β ^ n / qPochhammer q q n) := by ring
          _ = (r₁ ^ (-(J : ℤ)) * ρ ^ k) * (β ^ n / qPochhammer q q n) := by
              rw [← pow_add, Nat.sub_add_cancel hnk.le]
      · have hrat := norm_qPochhammerInf_ratio_le_one hq0 hq1 ha.le
          (mul_nonneg ht_pos.le (pow_nonneg hq0.le n))
        rw [show -a * (t : ℂ) * (q : ℂ) ^ n = -a * ((t * q ^ n : ℝ) : ℂ) by push_cast; ring,
          show -(t : ℂ) * (q : ℂ) ^ n = -((t * q ^ n : ℝ) : ℂ) by push_cast; ring]
        have hr1_ge1 : 1 ≤ r₁ ^ (-(J : ℤ)) := by
          rw [zpow_neg, zpow_natCast, ← inv_pow]
          exact one_le_pow₀ ((one_le_inv₀ hr₁_pos).mpr hr₁_lt.le)
        calc ‖_‖ * ‖b‖ ^ n / qPochhammer q q n
            ≤ 1 * (β ^ n * β ^ n) / qPochhammer q q n := by rw [hbn]; gcongr
          _ ≤ r₁ ^ (-(J : ℤ)) * (ρ ^ k * β ^ n) / qPochhammer q q n := by
              gcongr
              exact (pow_le_pow_of_le_one hβ_nn hβ_lt.le hkn).trans
                (pow_le_pow_left₀ hβ_nn (le_max_right _ _) k)
          _ = (r₁ ^ (-(J : ℤ)) * ρ ^ k) * (β ^ n / qPochhammer q q n) := by ring
    have hterm_sum := (hsum_β.mul_left (r₁ ^ (-(J : ℤ)) * ρ ^ k)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hterm_bd
    have hρk_le : ρ ^ k ≤ (q / 2) ^ (-ε) * (1 + t) ^ (-ε) := by
      have h1t_le : 1 + t ≤ 2 * q ^ (-((k : ℝ) + 1)) := by
        have ht_le : t < q ^ (-((k : ℤ) + 1)) := by
          rw [ht_eq, neg_add, zpow_add₀ hq0.ne', zpow_neg_one]
          exact (mul_lt_mul_of_pos_right hs_lt_qinv (zpow_pos hq0 (-(k : ℤ)))).trans_eq
            (mul_comm _ _)
        have hq_ge1 : 1 ≤ q ^ (-((k : ℤ) + 1)) := by
          rw [zpow_neg]
          have hexp : ((k : ℤ) + 1) = (((k + 1 : ℕ) : ℤ)) := by push_cast; rfl
          rw [hexp, zpow_natCast, ← inv_pow]
          exact one_le_pow₀ ((one_le_inv₀ hq0).mpr hq1.le)
        have hpow_eq : q ^ (-((k : ℤ) + 1)) = q ^ (-((k : ℝ) + 1)) := by
          rw [← Real.rpow_intCast q]; norm_cast
        linarith
      have hρ_eq : ρ ^ k = (q ^ (-(k : ℝ))) ^ (-ε) := by
        have h1 : (q ^ (-(k : ℝ))) ^ (-ε) = Real.exp ((k : ℝ) * Real.log ρ) := by
          rw [Real.rpow_def_of_pos hq0, ← Real.exp_mul]; congr 1; dsimp only [ε]
          field_simp [hlog_q_neg.ne]
        rw [h1, ← Real.rpow_natCast ρ k, Real.rpow_def_of_pos hρ_pos, mul_comm]
      have hpow_le : q ^ (-(k : ℝ)) ≥ (q / 2) * (1 + t) := by
        have hexp : (1 : ℝ) + -((k : ℝ) + 1) = -(k : ℝ) := by ring
        calc (q / 2) * (1 + t) ≤ (q / 2) * (2 * q ^ (-((k : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left h1t_le (by positivity)
          _ = q ^ (1 : ℝ) * q ^ (-((k : ℝ) + 1)) := by rw [Real.rpow_one]; ring
          _ = q ^ (-(k : ℝ)) := by rw [← Real.rpow_add hq0, hexp]
      rw [hρ_eq]
      calc (q ^ (-(k : ℝ))) ^ (-ε) ≤ ((q / 2) * (1 + t)) ^ (-ε) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hpow_le (by linarith)
        _ = (q / 2) ^ (-ε) * (1 + t) ^ (-ε) := Real.mul_rpow (by positivity) (by positivity)
    rw [twoPhi1Merom_def, norm_mul]
    calc ‖qPochhammerInf b (q : ℂ)‖ * ‖∑' n : ℕ, _‖
        ≤ ‖qPochhammerInf b (q : ℂ)‖ * ∑' n : ℕ, ‖_‖ :=
          mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hterm_sum) (norm_nonneg _)
      _ ≤ ‖qPochhammerInf b (q : ℂ)‖ *
            ∑' n : ℕ, (r₁ ^ (-(J : ℤ)) * ρ ^ k) * (β ^ n / qPochhammer q q n) :=
          mul_le_mul_of_nonneg_left (hterm_sum.tsum_le_tsum hterm_bd (hsum_β.mul_left _))
            (norm_nonneg _)
      _ = C_inf * ρ ^ k := by rw [tsum_mul_left]; dsimp only [C_inf]; ring
      _ ≤ C_inf * ((q / 2) ^ (-ε) * (1 + t) ^ (-ε)) :=
          mul_le_mul_of_nonneg_left hρk_le hCinf_nn
      _ = (C_inf * (2 / q) ^ ε) * (1 + t) ^ (-ε) := by
          rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]; ring
      _ ≤ C_tot * (1 + t) ^ (-ε) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          dsimp only [C_tot]; linarith [le_max_right (C₀ * (2 : ℝ) ^ ε) (C_inf * (2 / q) ^ ε)]

end TwoPhi1Merom

end Papers.arxiv_2611_12688
