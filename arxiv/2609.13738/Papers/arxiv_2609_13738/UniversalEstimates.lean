/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenguo Liang, Zhengce Zhang, "Gradient
   estimates and Liouville-type theorems for the semilinear elliptic equation involving the
   nonlinear gradient source", arXiv:2609.13738 (v1), https://arxiv.org/abs/2609.13738. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2609_13738.Defs

import PaperLib.Analysis.EllipticPDE.WeakPoissonHolder
import PaperLib.Analysis.EllipticPDE.WeakSuperharmonicLimit
import PaperLib.Geometry.Euclidean.DirectionalCone
import PaperLib.Topology.MetricSpace.DoublingLemma
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Order.Field
import Papers.arxiv_2609_13738.CriticalG6
import Papers.arxiv_2609_13738.G2G3
import Papers.arxiv_2609_13738.RegularityAndMaxPrinciple
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Universal Singularity Estimates (`arXiv:2609.13738` v1)

Formalizes Theorems `them:uni-esti` (`theorem_uni_esti_i`, `theorem_uni_esti`, TeX 465–482) and
`them:f-g` (`theorem_fg_i`, `theorem_fg_ii`, `theorem_fg`, TeX 498–515) of Liang–Zhang
(`arXiv:2609.13738` v1, `CC BY 4.0`) via the doubling lemma (`lem:doub`, 1386–1497).
Condition `assum-g` is formalized as the `cocompact` limit
`‖z‖ ^ (-(2 * p / (p + 1))) * g z → μ` (`‖z‖ → ∞`), matching lines 1467–1488.
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Gradient NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2609_13738

section Helpers

private lemma continuousOn_grad {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (hu : ContDiffOn ℝ 1 u Ω) : ContinuousOn (∇ u) Ω :=
  (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
    (hu.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl)

private lemma grad_eq_zero_of_notMem_tsupport {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x : E} (hx : x ∉ tsupport f) :
    ∇ f x = 0 := by
  change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x) = 0
  rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (tsupport_fderiv_subset ℝ h)), map_zero]

private lemma rpow_mul_rpow_eq {lam x e₁ e₂ : ℝ} (c : ℝ) (hlam : 0 ≤ lam) (hx : 0 ≤ x)
    (he : e₁ * e₂ = c) : (lam ^ e₁ * x) ^ e₂ = lam ^ c * x ^ e₂ := by
  rw [Real.mul_rpow (Real.rpow_nonneg hlam _) hx, ← Real.rpow_mul hlam, he]

private lemma rpow_inv_mul_cancel {x a b : ℝ} (hx : 0 ≤ x) (h : a * b = 1) : (x ^ a) ^ b = x := by
  rw [← Real.rpow_mul hx, h, Real.rpow_one]

private lemma rpow_le_two_of_add_le {a b c d : ℝ} (ha : 0 ≤ a) (hsum : a ^ b + c ≤ 2)
    (hc : 0 ≤ c) (hbd : b * d = 1) (hd : 0 ≤ d) : a ≤ 2 ^ d := by
  have h := Real.rpow_le_rpow (Real.rpow_nonneg ha _) ((le_add_of_nonneg_right hc).trans hsum) hd
  rwa [rpow_inv_mul_cancel ha hbd] at h

private lemma continuous_of_ball_tsupport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} {ψ : 𝓓((⊤ : Opens E), ℝ)} (hψ : tsupport (ψ : E → ℝ) ⊆ ball (0 : E) r) {G : E → ℝ}
    (hGc : ContinuousOn G (ball 0 r)) (hG0 : ∀ x ∉ tsupport (ψ : E → ℝ), G x = 0) :
    Continuous G := by
  rw [← continuousOn_univ, ← show ball (0 : E) r ∪ (tsupport (ψ : E → ℝ))ᶜ = Set.univ by
    ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ or_iff_not_imp_right.2 fun hx ↦ hψ (not_not.1 hx)⟩]
  exact hGc.union_of_isOpen (continuousOn_const.congr fun x hx ↦ hG0 x hx)
    isOpen_ball (isClosed_tsupport _).isOpen_compl

private lemma tendsto_integral_tsupport_ball {N : ℕ} {E_G : Type*} [NormedAddCommGroup E_G]
    {R C : ℝ} (hC : 0 ≤ C) {ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ)}
    (hψ_supp : tsupport (ψ : _ → ℝ) ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) R)
    {A : ℕ → EuclideanSpace ℝ (Fin N) → ℝ} {A₀ : EuclideanSpace ℝ (Fin N) → ℝ}
    {G : EuclideanSpace ℝ (Fin N) → E_G} (hAc : ∀ j, ContinuousOn (A j) (ball 0 R))
    (hA0 : ∀ j, ∀ y ∉ tsupport (ψ : _ → ℝ), A j y = 0)
    (hG_int : Integrable (fun y ↦ C * ‖G y‖) volume)
    (hA_bd : ∀ j, ∀ y ∈ ball 0 R, |A j y| ≤ C * ‖G y‖)
    (hA_lim : ∀ y, Tendsto (fun j ↦ A j y) atTop (𝓝 (A₀ y))) :
    Tendsto (fun j ↦ ∫ y, A j y) atTop (𝓝 (∫ y, A₀ y)) :=
  tendsto_integral_of_dominated_convergence (fun y ↦ C * ‖G y‖)
    (fun j ↦ (continuous_of_ball_tsupport hψ_supp (hAc j) (hA0 j)).aestronglyMeasurable)
    hG_int (fun j ↦ Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs]; by_cases hy : y ∈ ball 0 R
      · exact hA_bd j y hy
      · rw [hA0 j y fun h ↦ hy (hψ_supp h), abs_zero]; exact mul_nonneg hC (norm_nonneg _))
    (Eventually.of_forall hA_lim)

private lemma scaled_M_val {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p lam uval : ℝ} {gvec : E} (hp1 : 1 < p) (hlam : 0 ≤ lam) (hu : 0 ≤ uval) :
    (lam ^ (2 / (p - 1)) * uval) ^ ((p - 1) / 2) +
        ‖lam ^ ((p + 1) / (p - 1)) • gvec‖ ^ ((p - 1) / (p + 1)) =
      lam * (uval ^ ((p - 1) / 2) + ‖gvec‖ ^ ((p - 1) / (p + 1))) := by
  have hpm1 : 0 < p - 1 := sub_pos.2 hp1; have hpp1 : 0 < p + 1 := by linarith
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hlam _), rpow_mul_rpow_eq 1 hlam hu
    (by field_simp [hpm1.ne']), rpow_mul_rpow_eq 1 hlam (norm_nonneg _)
      (by field_simp [hpm1.ne', hpp1.ne']), Real.rpow_one, mul_add]

private lemma M_gt_of_sum_gt {p K R a b : ℝ} (hp1 : 1 < p) (hK : 0 < K) (hR : 0 < R)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hgt : 2 * (2 * K) ^ (2 / (p - 1)) * (1 + R ^ (-(2 / (p - 1)))) < a + b ^ (2 / (p + 1))) :
    K * (1 + R⁻¹) < a ^ ((p - 1) / 2) + b ^ ((p - 1) / (p + 1)) := by
  have hpm1 : 0 < p - 1 := sub_pos.2 hp1; have hpp1 : 0 < p + 1 := by linarith
  let r := 2 / (p - 1); have hr : 0 < r := by dsimp [r]; positivity
  by_contra! hle
  have hpow {x e c : ℝ} (hx : 0 ≤ x) (hxe : x ^ e ≤ K * (1 + R⁻¹)) (hc : e * r = c) :
      x ^ c ≤ (K * (1 + R⁻¹)) ^ r := by
    rw [← hc, Real.rpow_mul hx]; exact Real.rpow_le_rpow (Real.rpow_nonneg hx _) hxe hr.le
  have ha_pow : a ≤ (K * (1 + R⁻¹)) ^ r := Real.rpow_one a ▸ hpow ha
    ((le_add_of_nonneg_right (Real.rpow_nonneg hb _)).trans hle)
    (by dsimp [r]; field_simp [hpm1.ne'])
  have hb_pow : b ^ (2 / (p + 1)) ≤ (K * (1 + R⁻¹)) ^ r := hpow hb
    ((le_add_of_nonneg_left (Real.rpow_nonneg ha _)).trans hle)
    (by dsimp [r]; field_simp [hpm1.ne', hpp1.ne'])
  have hmax : (1 + R⁻¹) ^ r ≤ 2 ^ r * (1 + R ^ (-r)) := by
    rcases le_total (1 : ℝ) R⁻¹ with hR1 | hR1
    · have h1 := Real.rpow_le_rpow (by positivity) (by linarith : 1 + R⁻¹ ≤ 2 * R⁻¹) hr.le
      rw [Real.mul_rpow (by norm_num) (by positivity), show (R⁻¹) ^ r = R ^ (-r) by
        rw [← Real.rpow_neg_one R, ← Real.rpow_mul hR.le, neg_one_mul]] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))
    · exact (Real.rpow_le_rpow (by positivity) (by linarith : 1 + R⁻¹ ≤ 2) hr.le).trans
        (le_mul_of_one_le_right (by positivity) (by linarith [Real.rpow_nonneg hR.le (-r)]))
  have hKr : (K * (1 + R⁻¹)) ^ r ≤ (2 * K) ^ r * (1 + R ^ (-r)) := by
    rw [Real.mul_rpow hK.le (by positivity), Real.mul_rpow (by norm_num) hK.le]
    exact (mul_le_mul_of_nonneg_left hmax (by positivity)).trans_eq (by ring)
  linarith

private lemma growth_and_lower_of_bound {α : Type*} {q μ B R : ℝ} (hμ : 0 < μ) (hR : 1 ≤ R)
    {nrm : α → ℝ} (hnrm : ∀ x, 0 ≤ nrm x) {h : α → ℝ} (hloc : ∀ x, nrm x ≤ R → ‖h x‖ ≤ B)
    (hfar : ∀ x, R < nrm x → dist (nrm x ^ (-q) * h x) μ < μ / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, |h x| ≤ C * (1 + nrm x ^ q) ∧ -C ≤ h x := by
  let C : ℝ := max B (2 * μ) + 1; have hC : 0 < C := by linarith [le_max_right B (2 * μ)]
  refine ⟨C, hC, fun x ↦ ?_⟩
  rcases le_or_gt (nrm x) R with hx | hx
  · have hle : |h x| ≤ C :=
      (Real.norm_eq_abs _ ▸ hloc x hx).trans ((le_max_left B _).trans (by linarith))
    exact ⟨hle.trans (le_mul_of_one_le_right hC.le (by linarith [Real.rpow_nonneg (hnrm x) q])),
      (abs_le.1 hle).1⟩
  · have hs : 0 < nrm x := by linarith
    have hd := abs_lt.1 (Real.dist_eq (nrm x ^ (-q) * h x) μ ▸ hfar x hx)
    have hmul_eq : nrm x ^ q * (nrm x ^ (-q) * h x) = h x := by
      rw [← mul_assoc, ← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero, one_mul]
    have hm0 : 0 ≤ h x := by nlinarith [hd.1, hmul_eq, Real.rpow_nonneg hs.le q]
    exact ⟨le_of_eq_of_le (abs_of_nonneg hm0)
      (by dsimp [C]; nlinarith [hd.2, hmul_eq, Real.rpow_nonneg hs.le q, le_max_right B (2 * μ)]),
      by linarith⟩

private lemma fg_growth_and_lower {N : ℕ} {p l μ : ℝ} (hl : 0 < l) (hμ : 0 < μ)
    {f : ℝ → ℝ} {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hg_cont : Continuous g)
    (hf_lim : Tendsto (fun s ↦ s ^ (-p) * f s) atTop (𝓝 l))
    (hg_lim : Tendsto (fun z ↦ ‖z‖ ^ (-(2 * p / (p + 1))) * g z) (cocompact _) (𝓝 μ)) :
    (∃ Cf > 0, ∀ s : ℝ, 0 ≤ s → |f s| ≤ Cf * (1 + s ^ p) ∧ -Cf ≤ f s) ∧
    (∃ Cg > 0, ∀ z, |g z| ≤ Cg * (1 + ‖z‖ ^ (2 * p / (p + 1))) ∧ -Cg ≤ g z) := by
  obtain ⟨S₀, hS₀⟩ := Metric.tendsto_atTop.1 hf_lim (l / 2) (half_pos hl)
  obtain ⟨Bf, hBf⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max S₀ 1)).exists_bound_of_continuousOn
    (hf_cont.mono Icc_subset_Ici_self)
  obtain ⟨Cf, hCf, hf⟩ := growth_and_lower_of_bound (α := Set.Ici (0 : ℝ)) hl (le_max_right S₀ 1)
    (fun s ↦ s.2) (fun s hs ↦ hBf s.1 ⟨s.2, hs⟩)
    (fun s hs ↦ hS₀ s.1 ((le_max_left S₀ 1).trans hs.le))
  rw [← Metric.cobounded_eq_cocompact] at hg_lim
  obtain ⟨R₀, -, hR₀⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.1
    (hg_lim.eventually (Metric.ball_mem_nhds μ (half_pos hμ)))
  obtain ⟨Bg, hBg⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N))
    (max R₀ 1)).exists_bound_of_continuousOn hg_cont.continuousOn
  exact ⟨⟨Cf, hCf, fun s hs ↦ hf ⟨s, hs⟩⟩, growth_and_lower_of_bound hμ (le_max_right R₀ 1)
    norm_nonneg (fun z hz ↦ hBg z (mem_closedBall_zero_iff.2 hz))
    (fun z hz ↦ hR₀ ((le_max_left R₀ 1).trans hz.le))⟩

private lemma tendsto_rpow_neg_atTop {e : ℝ} (he : 0 < e) {lam : ℕ → ℝ}
    (hlam_pos : ∀ j, 0 < lam j) (hlam_lim : Tendsto lam atTop (𝓝 0)) :
    Tendsto (fun j ↦ lam j ^ (-e)) atTop atTop :=
  (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.2 he)).comp
    (tendsto_nhdsWithin_iff.2 ⟨hlam_lim, Eventually.of_forall hlam_pos⟩)

private lemma tendsto_blowup_f_term {p l v₀y : ℝ} (hp1 : 1 < p) (hv₀ : 0 < v₀y)
    {f : ℝ → ℝ} (hf_lim : Tendsto (fun s : ℝ ↦ s ^ (-p) * f s) atTop (𝓝 l))
    {lam vj uj : ℕ → ℝ} (hlam_pos : ∀ j, 0 < lam j) (hlam_lim : Tendsto lam atTop (𝓝 0))
    (hv_lim : Tendsto vj atTop (𝓝 v₀y)) (hu_eq : ∀ j, uj j = lam j ^ (-(2 / (p - 1))) * vj j) :
    Tendsto (fun j ↦ lam j ^ (2 * p / (p - 1)) * f (uj j)) atTop (𝓝 (l * v₀y ^ p)) := by
  have hpm1 : 0 < p - 1 := sub_pos.2 hp1
  refine ((hf_lim.comp ((tendsto_rpow_neg_atTop (e := 2 / (p - 1)) (by positivity) hlam_pos
    hlam_lim).atTop_mul_pos hv₀ hv_lim)).mul
      (hv_lim.rpow_const (Or.inr (zero_lt_one.trans hp1).le))).congr' ?_
  filter_upwards [hv_lim.eventually (Ioi_mem_nhds hv₀)] with j hvj_pos
  rw [Function.comp_apply, rpow_mul_rpow_eq (2 * p / (p - 1)) (hlam_pos j).le hvj_pos.le
    (by field_simp [hpm1.ne']), ← hu_eq j, mul_right_comm, mul_assoc _ (vj j ^ (-p)),
    ← Real.rpow_add hvj_pos, neg_add_cancel, Real.rpow_zero, mul_one]

private lemma tendsto_blowup_g_term {N : ℕ} {p μ Cg : ℝ} (hp1 : 1 < p)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg_bd : ∀ z, |g z| ≤ Cg * (1 + ‖z‖ ^ (2 * p / (p + 1))))
    (hg_lim : Tendsto (fun z ↦ ‖z‖ ^ (-(2 * p / (p + 1))) * g z) (cocompact _) (𝓝 μ))
    {lam : ℕ → ℝ} {gv gu : ℕ → EuclideanSpace ℝ (Fin N)} {gv₀ : EuclideanSpace ℝ (Fin N)}
    (hlam_pos : ∀ j, 0 < lam j) (hlam_lim : Tendsto lam atTop (𝓝 0))
    (hgv_lim : Tendsto gv atTop (𝓝 gv₀))
    (hgu_eq : ∀ j, gu j = lam j ^ (-((p + 1) / (p - 1))) • gv j) :
    Tendsto (fun j ↦ lam j ^ (2 * p / (p - 1)) * g (gu j)) atTop
      (𝓝 (μ * ‖gv₀‖ ^ (2 * p / (p + 1)))) := by
  have hpm1 : 0 < p - 1 := sub_pos.2 hp1; have hpp1 : 0 < p + 1 := by linarith
  let q := 2 * p / (p + 1); have hq_pos : 0 < q := by dsimp [q]; positivity
  have hnorm_gu j : ‖gu j‖ = lam j ^ (-((p + 1) / (p - 1))) * ‖gv j‖ := by
    rw [hgu_eq j, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (hlam_pos j).le _)]
  by_cases hgv0 : gv₀ = 0
  · rw [hgv0, norm_zero, Real.zero_rpow hq_pos.ne', mul_zero]
    have hgv_norm0 : Tendsto (fun j ↦ ‖gv j‖) atTop (𝓝 0) := by simpa [hgv0] using hgv_lim.norm
    refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (g := fun j ↦ Cg * (lam j ^ (2 * p / (p - 1)) + ‖gv j‖ ^ q)) (fun j ↦ ?_)
      (by simpa using ((hlam_lim.rpow_const_nhds_zero (by positivity : 0 < 2 * p / (p - 1))).add
        (hgv_norm0.rpow_const_nhds_zero hq_pos)).const_mul Cg))
    have hgn : lam j ^ (2 * p / (p - 1)) * ‖gu j‖ ^ q = ‖gv j‖ ^ q := by
      rw [hnorm_gu j, rpow_mul_rpow_eq (-(2 * p / (p - 1))) (hlam_pos j).le (norm_nonneg _)
        (by dsimp [q]; field_simp [hpm1.ne', hpp1.ne']), ← mul_assoc,
        ← Real.rpow_add (hlam_pos j), add_neg_cancel, Real.rpow_zero, one_mul]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hlam_pos j) _)]
    exact (mul_le_mul_of_nonneg_left (hg_bd (gu j))
      (Real.rpow_nonneg (hlam_pos j).le _)).trans_eq (by rw [← hgn]; ring)
  · have hnorm_pos : 0 < ‖gv₀‖ := norm_pos_iff.2 hgv0
    refine ((hg_lim.comp (by
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      exact ((tendsto_rpow_neg_atTop (e := (p + 1) / (p - 1)) (by positivity) hlam_pos
        hlam_lim).atTop_mul_pos hnorm_pos hgv_lim.norm).congr fun j ↦ (hnorm_gu j).symm)).mul
      (hgv_lim.norm.rpow_const (Or.inr hq_pos.le))).congr' ?_
    filter_upwards [hgv_lim.norm.eventually (Ioi_mem_nhds hnorm_pos)] with j hgj_pos
    rw [Function.comp_apply, show ‖gu j‖ ^ (-q) = lam j ^ (2 * p / (p - 1)) * ‖gv j‖ ^ (-q) by
        rw [hnorm_gu j]; exact rpow_mul_rpow_eq (2 * p / (p - 1)) (hlam_pos j).le hgj_pos.le
          (by dsimp [q]; field_simp [hpm1.ne', hpp1.ne']),
      mul_right_comm, mul_assoc _ (‖gv j‖ ^ (-q)), ← Real.rpow_add hgj_pos,
      neg_add_cancel, Real.rpow_zero, mul_one]

end Helpers

section BlowupEngine

private lemma exists_blowup_sequence_FG {N : ℕ} {p : ℝ} (hp1 : 1 < p)
    {f : ℝ → ℝ} {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hfail : ¬ ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Opens (EuclideanSpace ℝ (Fin N))} {u : _ → ℝ},
      Ω ≠ ⊤ → IsWeakSolutionFG N f g Ω u → ∀ x ∈ (Ω : Set _),
        u x + ‖∇ u x‖ ^ (2 / (p + 1)) ≤ C * (1 + infDist x (Ω : Set _)ᶜ ^ (-(2 / (p - 1))))) :
    ∀ k : ℕ, ∃ (Ωk : Opens (EuclideanSpace ℝ (Fin N))) (uk : _ → ℝ)
      (xk : EuclideanSpace ℝ (Fin N)) (lamk : ℝ), Ωk ≠ ⊤ ∧ IsWeakSolutionFG N f g Ωk uk ∧
      0 < lamk ∧ lamk < (2 * ((k : ℝ) + 1))⁻¹ ∧
      (∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) ((k : ℝ) + 1), xk + lamk • y ∈ (Ωk : Set _) ∧
        let v := fun z ↦ lamk ^ (2 / (p - 1)) * uk (xk + lamk • z);
        0 ≤ v y ∧ v y ^ ((p - 1) / 2) + ‖∇ v y‖ ^ ((p - 1) / (p + 1)) ≤ 2) ∧
      let v := fun z ↦ lamk ^ (2 / (p - 1)) * uk (xk + lamk • z);
      1 / 2 ≤ v 0 ^ ((p - 1) / 2) + ‖∇ v 0‖ ^ ((p - 1) / (p + 1)) := by
  have hpm1 : 0 < p - 1 := sub_pos.2 hp1; push Not at hfail; intro k
  let K : ℝ := 2 * ((k : ℝ) + 1); have hK_pos : 0 < K := by dsimp [K]; positivity
  obtain ⟨Ωk, uk, hΩk, huk, yk, hyk, hyk_gt⟩ := hfail (2 * (2 * K) ^ (2 / (p - 1))) (by positivity)
  let Dk : Set (EuclideanSpace ℝ (Fin N)) := Ωk
  have hRy_pos : 0 < infDist yk Dkᶜ :=
    EuclideanGeometry.infDist_compl_pos_of_isOpen Ωk.isOpen (fun h ↦ hΩk (Opens.ext h)) hyk
  let Mfn : Dk → ℝ := fun z ↦ uk z.1 ^ ((p - 1) / 2) + ‖∇ uk z.1‖ ^ ((p - 1) / (p + 1)) + 1
  have hMpos (z : Dk) : 0 < Mfn z := by have := huk.nonneg z.1 z.2; dsimp [Mfn]; positivity
  have hMcont : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) ↦
      uk z ^ ((p - 1) / 2) + ‖∇ uk z‖ ^ ((p - 1) / (p + 1)) + 1) Dk :=
    ((huk.contDiffOn.continuousOn.rpow_const fun _ _ ↦ Or.inr (by positivity)).add
      ((continuousOn_grad huk.contDiffOn).norm.rpow_const fun _ _ ↦
        Or.inr (by positivity))).add continuousOn_const
  have hMy_gt : K * (1 + (infDist yk Dkᶜ)⁻¹) < Mfn ⟨yk, hyk⟩ := by
    have := M_gt_of_sum_gt hp1 hK_pos hRy_pos (huk.nonneg yk hyk) (norm_nonneg _) hyk_gt
    dsimp [Mfn]; linarith
  have hMy_dist : 2 * ((k : ℝ) + 1) < Mfn ⟨yk, hyk⟩ * infDist yk Dkᶜ := by
    have h := mul_lt_mul_of_pos_right hMy_gt hRy_pos
    rw [mul_assoc, add_mul, one_mul, inv_mul_cancel₀ hRy_pos.ne'] at h; dsimp [K] at h; nlinarith
  obtain ⟨xk, hxk, _, hx_ge, hdoub⟩ := Metric.exists_doubling_point_of_lt_mul_infDist_compl Mfn
    hMpos (fun S hS hSsub ↦ let ⟨B, hB⟩ := hS.exists_bound_of_continuousOn (hMcont.mono hSsub)
      ⟨B, fun z hz ↦ (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hB z.1 hz)⟩)
    (k := (k : ℝ) + 1) (by positivity) hyk hMy_dist
  let lamk : ℝ := (Mfn ⟨xk, hxk⟩)⁻¹; have hMx_pos : 0 < Mfn ⟨xk, hxk⟩ := hMpos ⟨xk, hxk⟩
  have hlam_pos : 0 < lamk := inv_pos.2 hMx_pos
  have hlam_lt : lamk < K⁻¹ := (inv_lt_inv₀ hMx_pos hK_pos).2 (((lt_mul_of_one_lt_right hK_pos
    (by linarith [inv_pos.2 hRy_pos])).trans hMy_gt).trans_le hx_ge)
  have hcb y (hy : y ∈ ball 0 ((k : ℝ) + 1)) :
      xk + lamk • y ∈ closedBall xk (((k : ℝ) + 1) / Mfn ⟨xk, hxk⟩) := by
    simpa [dist_eq_norm, norm_smul, Real.norm_of_nonneg hlam_pos.le, div_eq_inv_mul] using
      mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hy).le hlam_pos.le
  have hmap : ∀ y ∈ (⟨ball 0 ((k : ℝ) + 1), isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin N))).1,
      xk + lamk • y ∈ (Ωk : Set _) := fun y hy ↦ Metric.ball_infDist_compl_subset <| mem_ball.2 <|
    (mem_closedBall.1 (hcb y hy)).trans_lt <| (div_lt_iff₀ hMx_pos).2 <| by
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hgrad_rel := (weak_eq_comp_add_smul huk.contDiffOn (2 / (p - 1)) lamk hlam_pos xk
    hmap huk.weak_eq).2.1
  have heq_g : (2 : ℝ) / (p - 1) + 1 = (p + 1) / (p - 1) := by field_simp [hpm1.ne']; ring
  refine ⟨Ωk, uk, xk, lamk, hΩk, huk, hlam_pos, hlam_lt, fun y hy ↦ ?_, ?_⟩
  · have hz := hmap y hy
    refine ⟨hz, mul_nonneg (Real.rpow_nonneg hlam_pos.le _) (huk.nonneg _ hz), ?_⟩
    dsimp only; rw [hgrad_rel y hy, heq_g, scaled_M_val hp1 hlam_pos.le (huk.nonneg _ hz)]
    exact (mul_le_mul_of_nonneg_left ((by dsimp [Mfn]; linarith :
      uk _ ^ ((p - 1) / 2) + ‖∇ uk _‖ ^ ((p - 1) / (p + 1)) ≤ Mfn ⟨_, hz⟩).trans
      (hdoub _ hz (hcb y hy))) hlam_pos.le).trans_eq (by dsimp [lamk]; field_simp [hMx_pos.ne'])
  · have hlam_half : lamk ≤ 1 / 2 := hlam_lt.le.trans ((inv_anti₀ zero_lt_two
      (by dsimp [K]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])).trans_eq
      (by norm_num : (2 : ℝ)⁻¹ = 1 / 2))
    dsimp only; rw [smul_zero, add_zero, hgrad_rel 0 (mem_ball_self (by positivity)), heq_g,
      smul_zero, add_zero, scaled_M_val hp1 hlam_pos.le (huk.nonneg xk hxk),
      eq_sub_of_add_eq (rfl : _ + 1 = Mfn ⟨xk, hxk⟩), mul_sub, mul_one,
      inv_mul_cancel₀ hMx_pos.ne']; linarith

private lemma blowup_ball_props {N : ℕ} {p Cf Cg : ℝ} (hp1 : 1 < p) (hCf : 0 < Cf) (hCg : 0 < Cg)
    {f : ℝ → ℝ} {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_bd : ∀ s, 0 ≤ s → |f s| ≤ Cf * (1 + s ^ p) ∧ -Cf ≤ f s)
    (hg_bd : ∀ z, |g z| ≤ Cg * (1 + ‖z‖ ^ (2 * p / (p + 1))) ∧ -Cg ≤ g z)
    {Ωk : Opens (EuclideanSpace ℝ (Fin N))} {uk : _ → ℝ} {xk : EuclideanSpace ℝ (Fin N)}
    {lamk R : ℝ} {k : ℕ} (huk : IsWeakSolutionFG N f g Ωk uk) (hlam_pos : 0 < lamk)
    (hlam_le : lamk ≤ 1) (hball_k : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) ((k : ℝ) + 1),
      xk + lamk • y ∈ (Ωk : Set _) ∧
      let v := fun z ↦ lamk ^ (2 / (p - 1)) * uk (xk + lamk • z);
      0 ≤ v y ∧ v y ^ ((p - 1) / 2) + ‖∇ v y‖ ^ ((p - 1) / (p + 1)) ≤ 2) (hRk : Nat.ceil R ≤ k) :
    let v := fun y ↦ lamk ^ (2 / (p - 1)) * uk (xk + lamk • y);
    let F := fun y ↦
      lamk ^ (2 * p / (p - 1)) * (f (uk (xk + lamk • y)) + g (∇ uk (xk + lamk • y)));
    let Mu := (2 : ℝ) ^ (2 / (p - 1)); let Mg := (2 : ℝ) ^ ((p + 1) / (p - 1));
    let MF := Cf * (1 + Mu ^ p) + Cg * (1 + Mg ^ (2 * p / (p + 1)));
    ContDiffOn ℝ 1 v (ball (0 : EuclideanSpace ℝ (Fin N)) R) ∧ ContinuousOn F (ball 0 R) ∧
    (∀ y ∈ ball 0 R, 0 ≤ v y ∧ v y ≤ Mu ∧ ‖∇ v y‖ ≤ Mg ∧
      |F y| ≤ MF ∧ -(Cf + Cg) * lamk ^ (2 * p / (p - 1)) ≤ F y) ∧
    (∀ y ∈ ball 0 R, ∇ v y = lamk ^ ((p + 1) / (p - 1)) • ∇ uk (xk + lamk • y)) ∧
    (∀ φ : 𝓓((⟨ball (0 : EuclideanSpace ℝ (Fin N)) R, isOpen_ball⟩ : Opens _), ℝ),
      ∫ y, ⟪∇ v y, ∇ (φ : _ → ℝ) y⟫_ℝ = ∫ y, F y * (φ : _ → ℝ) y) := by
  have hpm1 : 0 < p - 1 := sub_pos.2 hp1; have hpp1 : 0 < p + 1 := by linarith
  let q := 2 * p / (p + 1)
  let v := fun z ↦ lamk ^ (2 / (p - 1)) * uk (xk + lamk • z)
  have hsub : ball (0 : EuclideanSpace ℝ (Fin N)) R ⊆ ball 0 ((k : ℝ) + 1) := ball_subset_ball
    (by have hk' : R ≤ (k : ℝ) := (Nat.le_ceil R).trans (by exact_mod_cast hRk); linarith)
  have hmap : ∀ y ∈ (⟨ball 0 R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin N))).1,
      xk + lamk • y ∈ (Ωk : Set _) := fun y hy ↦ (hball_k y (hsub hy)).1
  have hcov := weak_eq_comp_add_smul huk.contDiffOn (2 / (p - 1)) lamk hlam_pos xk hmap huk.weak_eq
  have heq_e : 2 / (p - 1) + 2 = 2 * p / (p - 1) := by field_simp [hpm1.ne']; ring
  have heq_g : (2 : ℝ) / (p - 1) + 1 = (p + 1) / (p - 1) := by field_simp [hpm1.ne']; ring
  have haff : ContinuousOn (fun y : EuclideanSpace ℝ (Fin N) ↦ xk + lamk • y) (ball 0 R) :=
    (continuous_const.add (continuous_id.const_smul lamk)).continuousOn
  have hF_cont : ContinuousOn (fun y ↦ lamk ^ (2 * p / (p - 1)) *
      (f (uk (xk + lamk • y)) + g (∇ uk (xk + lamk • y)))) (ball 0 R) :=
    continuousOn_const.mul ((huk.f_cont.comp (huk.contDiffOn.continuousOn.comp haff hmap)
      fun y hy ↦ huk.nonneg _ (hmap y hy)).add (huk.g_cont.continuousOn.comp
        ((continuousOn_grad huk.contDiffOn).comp haff hmap) (mapsTo_univ _ _)))
  refine ⟨hcov.1, hF_cont, fun y hy ↦ ?_, fun y hy ↦ heq_g ▸ hcov.2.1 y hy,
    fun φ ↦ by simpa only [heq_e] using hcov.2.2 φ⟩
  obtain ⟨_, hv_nn, hv_sum⟩ := hball_k y (hsub hy)
  have hv_le := rpow_le_two_of_add_le hv_nn hv_sum (Real.rpow_nonneg (norm_nonneg _) _)
    (by field_simp [hpm1.ne']) (by positivity : 0 ≤ 2 / (p - 1))
  have hgv_le : ‖∇ v y‖ ≤ 2 ^ ((p + 1) / (p - 1)) := rpow_le_two_of_add_le (norm_nonneg _)
    ((add_comm (‖∇ v y‖ ^ ((p - 1) / (p + 1))) _).trans_le hv_sum) (Real.rpow_nonneg hv_nn _)
    (by field_simp [hpm1.ne', hpp1.ne']) (by positivity)
  have hu_nn : 0 ≤ uk (xk + lamk • y) := huk.nonneg _ (hmap y hy)
  have := Real.rpow_le_one hlam_pos.le hlam_le (by positivity : 0 ≤ 2 * p / (p - 1))
  have hpow_u : lamk ^ (2 * p / (p - 1)) * uk (xk + lamk • y) ^ p = v y ^ p :=
    (rpow_mul_rpow_eq (2 * p / (p - 1)) hlam_pos.le hu_nn (by field_simp [hpm1.ne'])).symm
  have hpow_gu : lamk ^ (2 * p / (p - 1)) * ‖∇ uk (xk + lamk • y)‖ ^ q = ‖∇ v y‖ ^ q := by
    rw [hcov.2.1 y hy, heq_g, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hlam_pos.le _),
      rpow_mul_rpow_eq (2 * p / (p - 1)) hlam_pos.le (norm_nonneg _)
        (by dsimp [q]; field_simp [hpm1.ne', hpp1.ne'])]
  obtain ⟨hf_abs, hf_lo⟩ := hf_bd _ hu_nn; obtain ⟨hg_abs, hg_lo⟩ := hg_bd (∇ uk (xk + lamk • y))
  have h1 : lamk ^ (2 * p / (p - 1)) * |f _ + g _| ≤
      Cf * (lamk ^ (2 * p / (p - 1)) + v y ^ p) + Cg * (lamk ^ (2 * p / (p - 1)) + ‖∇ v y‖ ^ q) :=
    (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hf_abs hg_abs))
      (by positivity)).trans_eq (by rw [← hpow_u, ← hpow_gu]; ring)
  refine ⟨hv_nn, hv_le, hgv_le, ?_, le_of_eq_of_le (by ring)
    (mul_le_mul_of_nonneg_left (add_le_add hf_lo hg_lo) (Real.rpow_nonneg hlam_pos.le _))⟩
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hlam_pos _)]; exact h1.trans (by gcongr)

private lemma wholeSpace_eq1_of_blowup_limit {N : ℕ} (hN : 2 ≤ N) {p l μ Cg Mg MF : ℝ}
    (hp1 : 1 < p) (hMg : 0 ≤ Mg) (hMF : 0 ≤ MF) (hl : 0 < l) (hμ : 0 < μ)
    {f : ℝ → ℝ} {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_lim : Tendsto (fun s ↦ s ^ (-p) * f s) atTop (𝓝 l))
    (hg_bd : ∀ z, |g z| ≤ Cg * (1 + ‖z‖ ^ (2 * p / (p + 1))))
    (hg_lim : Tendsto (fun z ↦ ‖z‖ ^ (-(2 * p / (p + 1))) * g z) (cocompact _) (𝓝 μ))
    {u : ℕ → _ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin N)} {lam : ℕ → ℝ} {v F : ℕ → _ → ℝ}
    (hv_eq : ∀ k y, v k y = lam k ^ (2 / (p - 1)) * u k (x k + lam k • y))
    (hF_eq : ∀ k y, F k y = lam k ^ (2 * p / (p - 1)) *
      (f (u k (x k + lam k • y)) + g (∇ (u k) (x k + lam k • y))))
    (hlam_pos : ∀ k, 0 < lam k) (hlam_lim : Tendsto lam atTop (𝓝 0))
    {v₀ : EuclideanSpace ℝ (Fin N) → ℝ} {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hv₀_c1 : ContDiff ℝ 1 v₀) (hv₀_pos : ∀ y, 0 < v₀ y)
    (hv_loc : TendstoLocallyUniformly (fun j ↦ v (φ j)) v₀ atTop)
    (hDv_loc : TendstoLocallyUniformly (fun j ↦ fderiv ℝ (v (φ j))) (fderiv ℝ v₀) atTop)
    (hball : ∀ (R : ℝ) (k : ℕ), Nat.ceil R ≤ k → ContDiffOn ℝ 1 (v k) (ball 0 R) ∧
      ContinuousOn (F k) (ball 0 R) ∧ (∀ y ∈ ball 0 R, ‖∇ (v k) y‖ ≤ Mg ∧ |F k y| ≤ MF) ∧
      (∀ y ∈ ball 0 R, ∇ (v k) y = lam k ^ ((p + 1) / (p - 1)) • ∇ (u k) (x k + lam k • y)) ∧
      (∀ ψ : 𝓓((⟨ball (0 : EuclideanSpace ℝ (Fin N)) R, isOpen_ball⟩ : Opens _), ℝ),
        ∫ y, ⟪∇ (v k) y, ∇ (ψ : _ → ℝ) y⟫_ℝ = ∫ y, F k y * (ψ : _ → ℝ) y)) :
    IsWeakSolutionEq1 N (μ * l ^ (-(1 / (p + 1)))) p (2 * p / (p + 1)) ⊤
      (fun y ↦ l ^ (1 / (p - 1)) * v₀ y) := by
  have hpm1 : 0 < p - 1 := sub_pos.2 hp1; have hpp1 : 0 < p + 1 := by linarith
  let q := 2 * p / (p + 1); have hq_pos : 0 < q := by dsimp [q]; positivity
  have hv₀_weak (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ)) :
      ∫ y, ⟪∇ v₀ y, ∇ (ψ : _ → ℝ) y⟫_ℝ =
        ∫ y, (l * v₀ y ^ p + μ * ‖∇ v₀ y‖ ^ q) * (ψ : _ → ℝ) y := by
    obtain ⟨r, -, hr_sub⟩ := ψ.hasCompactSupport.isCompact.isBounded.subset_closedBall_lt (0 : ℝ) 0
    let R : ℝ := r + 1; let k₀ : ℕ := Nat.ceil R
    let ψB : 𝓓((⟨ball (0 : EuclideanSpace ℝ (Fin N)) R, isOpen_ball⟩ : Opens _), ℝ) :=
      ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hr_sub.trans (closedBall_subset_ball (lt_add_one r))⟩
    have hj_ge j : k₀ ≤ φ (j + k₀) := (Nat.le_add_left k₀ j).trans (hφ_mono.id_le _)
    have hlam_sub := (hlam_lim.comp hφ_mono.tendsto_atTop).comp (tendsto_add_atTop_nat k₀)
    have hgrad_pt y : Tendsto (fun j ↦ ∇ (v (φ (j + k₀))) y) atTop (𝓝 (∇ v₀ y)) :=
      ((InnerProductSpace.toDual ℝ _).symm.continuous.continuousAt.tendsto.comp
        ((tendstoLocallyUniformly_iff_forall_isCompact.1 hDv_loc {y} isCompact_singleton).tendsto_at
          (mem_singleton y))).comp (tendsto_add_atTop_nat k₀)
    have hv_pt y : Tendsto (fun j ↦ v (φ (j + k₀)) y) atTop (𝓝 (v₀ y)) :=
      ((tendstoLocallyUniformly_iff_forall_isCompact.1 hv_loc {y} isCompact_singleton).tendsto_at
        (mem_singleton y)).comp (tendsto_add_atTop_nat k₀)
    have hψ_grad_c : Continuous (∇ (ψ : _ → ℝ)) :=
      (InnerProductSpace.toDual ℝ _).symm.continuous.comp (ψ.contDiff.continuous_fderiv (by simp))
    refine tendsto_nhds_unique ((tendsto_integral_tsupport_ball hMg ψB.tsupport_subset
      (A := fun j y ↦ ⟪∇ (v (φ (j + k₀))) y, ∇ (ψ : _ → ℝ) y⟫_ℝ)
      (A₀ := fun y ↦ ⟪∇ v₀ y, ∇ (ψ : _ → ℝ) y⟫_ℝ) (G := ∇ (ψ : _ → ℝ))
      (fun j ↦ ((continuousOn_grad (Ω := ⟨ball 0 R, isOpen_ball⟩) (hball R _ (hj_ge j)).1).inner
        hψ_grad_c.continuousOn)) (fun _ _ hy ↦ by simp [grad_eq_zero_of_notMem_tsupport hy])
      ((continuous_const.mul hψ_grad_c.norm).integrable_of_hasCompactSupport
        (ψ.hasCompactSupport.mono_of_forall_gradient fun _ _ h0 ↦ by simp [h0]))
      (fun j y hy ↦ (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        ((hball R _ (hj_ge j)).2.2.1 y hy).1 (norm_nonneg _)))
      (fun y ↦ (hgrad_pt y).inner tendsto_const_nhds)).congr fun j ↦
        (hball R _ (hj_ge j)).2.2.2.2 ψB)
      (tendsto_integral_tsupport_ball hMF ψB.tsupport_subset
        (A := fun j y ↦ F (φ (j + k₀)) y * (ψ : _ → ℝ) y)
        (A₀ := fun y ↦ (l * v₀ y ^ p + μ * ‖∇ v₀ y‖ ^ q) * (ψ : _ → ℝ) y) (G := (ψ : _ → ℝ))
        (fun j ↦ (hball R _ (hj_ge j)).2.1.mul ψ.continuous.continuousOn)
        (fun _ _ hy ↦ by simp [image_eq_zero_of_notMem_tsupport hy])
        ((continuous_const.mul ψ.continuous.norm).integrable_of_hasCompactSupport
          ψ.hasCompactSupport.norm.mul_left)
        (fun j y hy ↦ by rw [abs_mul, ← Real.norm_eq_abs ((ψ : _ → ℝ) y)]; exact
          mul_le_mul_of_nonneg_right ((hball R _ (hj_ge j)).2.2.1 y hy).2 (norm_nonneg _))
        fun y ↦ by
          by_cases hy : y ∈ tsupport (ψ : _ → ℝ)
          · have hf_j := tendsto_blowup_f_term hp1 (hv₀_pos y) hf_lim (fun _ ↦ hlam_pos _)
              hlam_sub (hv_pt y) (uj := fun j ↦ u (φ (j + k₀)) (x (φ (j + k₀)) +
                lam (φ (j + k₀)) • y)) fun j ↦ by rw [hv_eq, ← mul_assoc,
                  ← Real.rpow_add (hlam_pos _), neg_add_cancel, Real.rpow_zero, one_mul]
            have hg_j := tendsto_blowup_g_term hp1 hg_bd hg_lim (fun _ ↦ hlam_pos _) hlam_sub
              (hgrad_pt y) fun j ↦ by rw [(hball R _ (hj_ge j)).2.2.2.1 y (ψB.tsupport_subset hy),
                smul_smul, ← Real.rpow_add (hlam_pos _), neg_add_cancel, Real.rpow_zero, one_smul]
            simpa only [hF_eq, mul_add] using (hf_j.add hg_j).mul_const ((ψ : _ → ℝ) y)
          · simp [image_eq_zero_of_notMem_tsupport hy])
  let cl : ℝ := l ^ (1 / (p - 1)); have hcl_pos : 0 < cl := Real.rpow_pos_of_pos hl _
  have hw_cd : ContDiff ℝ 1 (fun y ↦ cl * v₀ y) := contDiff_const.mul hv₀_c1
  have hgrad_w y : ∇ (fun z ↦ cl * v₀ z) y = cl • ∇ v₀ y := show (InnerProductSpace.toDual ℝ _).symm
    (fderiv ℝ (fun z ↦ cl * v₀ z) y) = _ by
      rw [((hv₀_c1.differentiable one_ne_zero y).hasFDerivAt.const_mul cl).fderiv, map_smul]; rfl
  refine ⟨hN, by positivity, hw_cd.contDiffOn, fun y _ ↦ mul_pos hcl_pos (hv₀_pos y),
    ((continuousOn_grad (Ω := ⊤) hw_cd.contDiffOn).norm.rpow_const
      fun _ _ ↦ Or.inr hq_pos.le).locallyIntegrableOn isOpen_univ.measurableSet,
    fun hq_neg ↦ absurd hq_neg (not_lt_of_gt hq_pos), fun ψ ↦ ?_⟩
  change ∫ y, ⟪∇ (fun z ↦ cl * v₀ z) y, ∇ (ψ : _ → ℝ) y⟫_ℝ =
    ∫ y, ((cl * v₀ y) ^ p + μ * l ^ (-(1 / (p + 1))) * ‖∇ (fun z ↦ cl * v₀ z) y‖ ^ q) * ψ y
  simp_rw [hgrad_w, real_inner_smul_left]
  rw [integral_const_mul, hv₀_weak ψ, ← integral_const_mul]
  have h1 : cl ^ p = cl * l := by dsimp [cl]; rw [← Real.rpow_mul hl.le, show 1 / (p - 1) * p =
    1 / (p - 1) + 1 by field_simp [hpm1.ne']; ring, Real.rpow_add hl, Real.rpow_one]
  have h2 : μ * l ^ (-(1 / (p + 1))) * cl ^ q = cl * μ := by
    dsimp [cl]; rw [← Real.rpow_mul hl.le, mul_assoc μ, ← Real.rpow_add hl, show -(1 / (p + 1)) +
      1 / (p - 1) * q = 1 / (p - 1) by dsimp [q]; field_simp [hpm1.ne', hpp1.ne']; ring,
      mul_comm μ]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [Real.mul_rpow hcl_pos.le (hv₀_pos y).le, norm_smul,
    Real.norm_of_nonneg hcl_pos.le, Real.mul_rpow hcl_pos.le (norm_nonneg _),
    ← mul_assoc _ (cl ^ q), h1, h2]; ring

private lemma fg_estimate_of_no_bounded_wholeSpace
    {N : ℕ} (hN : 2 ≤ N) {p l μ : ℝ} (hp1 : 1 < p) (hl : 0 < l) (hμ : 0 < μ)
    {f : ℝ → ℝ} {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hg_cont : Continuous g)
    (hf_lim : Tendsto (fun s ↦ s ^ (-p) * f s) atTop (𝓝 l))
    (hg_lim : Tendsto (fun z ↦ ‖z‖ ^ (-(2 * p / (p + 1))) * g z) (cocompact _) (𝓝 μ))
    (hliouv : ∀ w : EuclideanSpace ℝ (Fin N) → ℝ,
      IsWeakSolutionEq1 N (μ * l ^ (-(1 / (p + 1)))) p (2 * p / (p + 1)) ⊤ w →
      (∃ m : ℝ, ∀ y, w y ≤ m) → False) :
    ∃ C : ℝ, 0 < C ∧ (∀ {Ω : Opens (EuclideanSpace ℝ (Fin N))} {u : _ → ℝ},
      Ω ≠ ⊤ → IsWeakSolutionFG N f g Ω u → ∀ x ∈ (Ω : Set _),
        u x + ‖∇ u x‖ ^ (2 / (p + 1)) ≤ C * (1 + infDist x (Ω : Set _)ᶜ ^ (-(2 / (p - 1))))) ∧
      (∀ {u : EuclideanSpace ℝ (Fin N) → ℝ},
        IsWeakSolutionFG N f g ⊤ u → ∀ x, u x + ‖∇ u x‖ ^ (2 / (p + 1)) ≤ 2 * C) := by
  have hpm1 : 0 < p - 1 := sub_pos.2 hp1; have hpp1 : 0 < p + 1 := by linarith
  have hproper : ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Opens (EuclideanSpace ℝ (Fin N))} {u : _ → ℝ},
      Ω ≠ ⊤ → IsWeakSolutionFG N f g Ω u → ∀ x ∈ (Ω : Set _),
        u x + ‖∇ u x‖ ^ (2 / (p + 1)) ≤ C * (1 + infDist x (Ω : Set _)ᶜ ^ (-(2 / (p - 1)))) := by
    by_contra hfail
    choose Ω u x lam hseq using exists_blowup_sequence_FG hp1 hfail
    obtain ⟨⟨Cf, hCf, hf_bd⟩, Cg, hCg, hg_bd⟩ :=
      fg_growth_and_lower hl hμ hf_cont hg_cont hf_lim hg_lim
    let v : ℕ → _ → ℝ := fun k y ↦ lam k ^ (2 / (p - 1)) * u k (x k + lam k • y)
    let F : ℕ → _ → ℝ := fun k y ↦
      lam k ^ (2 * p / (p - 1)) * (f (u k (x k + lam k • y)) + g (∇ (u k) (x k + lam k • y)))
    let Mu : ℝ := 2 ^ (2 / (p - 1)); let Mg : ℝ := 2 ^ ((p + 1) / (p - 1))
    let MF : ℝ := Cf * (1 + Mu ^ p) + Cg * (1 + Mg ^ (2 * p / (p + 1)))
    have hlam_lim : Tendsto lam atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop zero_lt_two
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
      (fun k ↦ (hseq k).2.2.1.le) (fun k ↦ (hseq k).2.2.2.1.le)
    have hlam_le k : lam k ≤ 1 := (hseq k).2.2.2.1.le.trans
      (inv_le_one_iff₀.2 (Or.inr (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])))
    have hball_k (R : ℝ) (k : ℕ) (hRk : Nat.ceil R ≤ k) := blowup_ball_props hp1 hCf hCg
      hf_bd hg_bd (hseq k).2.1 (hseq k).2.2.1 (hlam_le k) (hseq k).2.2.2.2.1 hRk
    obtain ⟨v₀, φ, hφ_mono, hv₀_c1, hv₀_pos, _, hv_loc, hDv_loc⟩ :=
      EllipticPDE.exists_contDiff_one_wholeSpace_of_exhausting_balls_weak_superharmonic
        (E := EuclideanSpace ℝ (Fin N)) (μ := volume)
        (fun r hr ↦ by
          obtain ⟨C_ell, α, _, hα0, _, hball⟩ := EllipticPDE.exists_c1r_of_energy_laplacian_ball
            (n := N) (by omega) 0 (r := r) (R := r + 1) hr (lt_add_one r)
          refine ⟨(C_ell * (Mu + MF)).toNNReal, α, Mu, C_ell * (Mu + MF), hα0,
            Nat.ceil (r + 1), fun k hk ↦ ?_⟩
          obtain ⟨hv_cd, hF_cont, hpts, _, hweak⟩ := hball_k (r + 1) k hk
          obtain ⟨hHol, hfd⟩ := hball (u := v k) (F := F k) (Mu := Mu) (MF := MF) hv_cd
            (hF_cont.locallyIntegrableOn isOpen_ball.measurableSet)
            (fun y hy ↦ by rw [abs_of_nonneg (hpts y hy).1]; exact (hpts y hy).2.1)
            (fun y hy ↦ (hpts y hy).2.2.2.1) hweak
          exact ⟨hv_cd, fun y hy ↦ let hyb := closedBall_subset_ball (lt_add_one r) hy
            ⟨by rw [Real.norm_eq_abs, abs_of_nonneg (hpts y hyb).1]; exact (hpts y hyb).2.1,
              hfd y hy⟩, hHol⟩)
        (fun r _ ↦ ⟨Nat.ceil (r + 1), fun k hk y hy ↦
          ((hball_k (r + 1) k hk).2.2.1 y (closedBall_subset_ball (lt_add_one r) hy)).1⟩)
        (fun r _ ↦ ⟨fun k ↦ (Cf + Cg) * lam k ^ (2 * p / (p - 1)), by simpa only [mul_zero]
          using (hlam_lim.rpow_const_nhds_zero (by positivity)).const_mul (Cf + Cg),
          Nat.ceil (r + 1), fun k hk ψ hψ_nn hψ_supp ↦ by
          obtain ⟨hv_cd, hF_cont, hpts, _, hweak⟩ := hball_k (r + 1) k hk
          let ψB : 𝓓((⟨ball 0 (r + 1), isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin N))), ℝ) :=
            ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hψ_supp.trans (ball_subset_ball (lt_add_one r).le)⟩
          have hΔ : ∫ y, Δ (ψ : _ → ℝ) y * v k y = -∫ y, F k y * (ψ : _ → ℝ) y := by
            have hgr := (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn hv_cd (μ := volume)
              (Ω := ⟨ball 0 (r + 1), isOpen_ball⟩)).integral_laplacian_smul_eq_neg_integral_inner
              ψB
            simp only [smul_eq_mul] at hgr; exact hgr.trans (congrArg Neg.neg
              ((integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_comm _ _)).trans
                (hweak ψB)))
          have hmono : -(Cf + Cg) * lam k ^ (2 * p / (p - 1)) * ∫ y, (ψ : _ → ℝ) y ≤
              ∫ y, F k y * (ψ : _ → ℝ) y := by
            rw [← integral_const_mul]; refine integral_mono ((continuous_const.mul
              ψ.continuous).integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_left)
              ((continuous_of_ball_tsupport ψB.tsupport_subset (hF_cont.mul
                ψ.continuous.continuousOn) fun _ hy ↦ mul_eq_zero_of_right _
                  (image_eq_zero_of_notMem_tsupport hy)).integrable_of_hasCompactSupport
                ψ.hasCompactSupport.mul_left) fun y ↦ by
                by_cases hy : y ∈ ball 0 (r + 1)
                · exact mul_le_mul_of_nonneg_right (hpts y hy).2.2.2.2 (hψ_nn y)
                · simp [image_eq_zero_of_notMem_tsupport fun h ↦
                    hy (ball_subset_ball (lt_add_one r).le (hψ_supp h))]
          linarith⟩)
        ⟨min ((1 / 4 : ℝ) ^ (2 / (p - 1))) ((1 / 4 : ℝ) ^ ((p + 1) / (p - 1))), by positivity,
          0, fun k _ ↦ by
          have hv0_nn : 0 ≤ v k 0 := ((hseq k).2.2.2.2.1 0 (mem_ball_self (by positivity))).2.1
          have hfd : ‖∇ (v k) 0‖ = ‖fderiv ℝ (v k) 0‖ :=
            (InnerProductSpace.toDual ℝ _).symm.norm_map _
          have hsum : 1 / 2 ≤ v k 0 ^ ((p - 1) / 2) + ‖∇ (v k) 0‖ ^ ((p - 1) / (p + 1)) :=
            (hseq k).2.2.2.2.2
          rw [hfd] at hsum
          have hpow_ge : ∀ {a b d : ℝ}, 0 ≤ a → 0 ≤ d → b * d = 1 → (1 / 4 : ℝ) ≤ a ^ b →
              (1 / 4 : ℝ) ^ d ≤ a := fun ha hd hbd h ↦
            (rpow_inv_mul_cancel ha hbd) ▸ Real.rpow_le_rpow (by norm_num) h hd
          rcases le_or_gt (1 / 4 : ℝ) (v k 0 ^ ((p - 1) / 2)) with h1 | h1
          · exact (min_le_left _ _).trans ((hpow_ge hv0_nn (by positivity)
              (by field_simp [hpm1.ne']) h1).trans (le_add_of_nonneg_right (norm_nonneg _)))
          · exact (min_le_right _ _).trans ((hpow_ge (b := (p - 1) / (p + 1)) (norm_nonneg _)
              (by positivity) (by field_simp [hpm1.ne', hpp1.ne']) (by linarith)).trans
              (le_add_of_nonneg_left hv0_nn))⟩
    have hv₀_bdd y : v₀ y ≤ Mu := le_of_tendsto ((tendstoLocallyUniformly_iff_forall_isCompact.1
      hv_loc {y} isCompact_singleton).tendsto_at (mem_singleton y)) (by
        filter_upwards [eventually_ge_atTop (Nat.ceil (‖y‖ + 1))] with j hj
        exact ((hball_k (‖y‖ + 1) (φ j) (hj.trans (hφ_mono.id_le j))).2.2.1 y
          (mem_ball_zero_iff.2 (by linarith))).2.1)
    exact hliouv (fun y ↦ l ^ (1 / (p - 1)) * v₀ y)
      (wholeSpace_eq1_of_blowup_limit hN hp1 (by positivity : 0 ≤ Mg) (by positivity : 0 ≤ MF)
        hl hμ hf_lim (fun z ↦ (hg_bd z).1) hg_lim (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun k ↦ (hseq k).2.2.1) hlam_lim hφ_mono hv₀_c1 hv₀_pos hv_loc hDv_loc fun R k hRk ↦
        let h := hball_k R k hRk
        ⟨h.1, h.2.1, fun y hy ↦ ⟨(h.2.2.1 y hy).2.2.1, (h.2.2.1 y hy).2.2.2.1⟩, h.2.2.2⟩)
      ⟨l ^ (1 / (p - 1)) * Mu, fun y ↦ mul_le_mul_of_nonneg_left (hv₀_bdd y) (by positivity)⟩
  obtain ⟨C, hC_pos, hC⟩ := hproper
  refine ⟨C, hC_pos, hC, fun {u} hu x ↦ ?_⟩
  simpa only [Opens.coe_mk, infDist_ball_compl (by omega : 0 < N) x zero_lt_one, Real.one_rpow,
    show C * (1 + 1) = 2 * C by ring] using hC (ball_opens_ne_top (by omega : 0 < N) x zero_lt_one)
      (hu.mono le_top) x (mem_ball_self zero_lt_one)

end BlowupEngine

section MainTheorems

/-- **Theorem `them:f-g` (i)** (TeX lines 498–512): universal estimate
`u(x) + ‖∇u(x)‖^{2/(p+1)} ≤ C (1 + dist(x, ∂Ω)^{-2/(p-1)})` on proper open domains `Ω ≠ ⊤`,
and uniform global bound `≤ 2 C` on `ℝ^N`, for nonnegative weak solutions of `-Δu = f(u) + g(∇u)`
with `1 < p < (N + 3) / (N - 1)`. -/
theorem theorem_fg_i {N : ℕ} (hN : 2 ≤ N) {p l μ : ℝ}
    (hp1 : 1 < p) (hp_top : p < ((N : ℝ) + 3) / ((N : ℝ) - 1)) (hl : 0 < l) (hμ : 0 < μ)
    {f : ℝ → ℝ} {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hg_cont : Continuous g)
    (hf_lim : Tendsto (fun s : ℝ ↦ s ^ (-p) * f s) atTop (𝓝 l))
    (hg_lim : Tendsto (fun z : EuclideanSpace ℝ (Fin N) ↦
      ‖z‖ ^ (-(2 * p / (p + 1))) * g z) (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 μ)) :
    ∃ C : ℝ, 0 < C ∧
      (∀ {Ω : Opens (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ},
        Ω ≠ ⊤ → IsWeakSolutionFG N f g Ω u →
        ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))),
          u x + ‖∇ u x‖ ^ (2 / (p + 1)) ≤
            C * (1 + infDist x (Ω : Set (EuclideanSpace ℝ (Fin N)))ᶜ ^ (-(2 / (p - 1))))) ∧
      (∀ {u : EuclideanSpace ℝ (Fin N) → ℝ},
        IsWeakSolutionFG N f g ⊤ u →
        ∀ x, u x + ‖∇ u x‖ ^ (2 / (p + 1)) ≤ 2 * C) :=
  fg_estimate_of_no_bounded_wholeSpace hN hp1 hl hμ hf_cont hg_cont hf_lim hg_lim
    (fun _ hw _ ↦ (theorem_G3 hN ⟨hp_top,
      two_mul_div_add_one_lt_of_lt_crit hN (by linarith) hp_top⟩).2 hw)

/-- **Theorem `them:f-g` (ii)** (TeX lines 498–515): universal estimate
`u(x) + ‖∇u(x)‖^{2/(p+1)} ≤ C (1 + dist(x, ∂Ω)^{-2/(p-1)})` on proper open domains `Ω ≠ ⊤`,
and uniform global bound `≤ 2 C` on `ℝ^N`, for nonnegative weak solutions of `-Δu = f(u) + g(∇u)`
when `(N + 3) / (N - 1) ≤ p` and `critM0 N p ≤ μ * l ^ (-(1 / (p + 1)))`. -/
theorem theorem_fg_ii {N : ℕ} (hN : 2 ≤ N) {p l μ : ℝ}
    (hp_bot : ((N : ℝ) + 3) / ((N : ℝ) - 1) ≤ p) (hl : 0 < l) (hμ : 0 < μ)
    (hM : critM0 N p ≤ μ * l ^ (-(1 / (p + 1))))
    {f : ℝ → ℝ} {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hg_cont : Continuous g)
    (hf_lim : Tendsto (fun s : ℝ ↦ s ^ (-p) * f s) atTop (𝓝 l))
    (hg_lim : Tendsto (fun z : EuclideanSpace ℝ (Fin N) ↦
      ‖z‖ ^ (-(2 * p / (p + 1))) * g z) (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 μ)) :
    ∃ C : ℝ, 0 < C ∧
      (∀ {Ω : Opens (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ},
        Ω ≠ ⊤ → IsWeakSolutionFG N f g Ω u →
        ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))),
          u x + ‖∇ u x‖ ^ (2 / (p + 1)) ≤
            C * (1 + infDist x (Ω : Set (EuclideanSpace ℝ (Fin N)))ᶜ ^ (-(2 / (p - 1))))) ∧
      (∀ {u : EuclideanSpace ℝ (Fin N) → ℝ},
        IsWeakSolutionFG N f g ⊤ u →
        ∀ x, u x + ‖∇ u x‖ ^ (2 / (p + 1)) ≤ 2 * C) :=
  let hp1 : 1 < p := have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    lt_of_lt_of_le ((lt_div_iff₀ (by linarith)).2 (by linarith)) hp_bot
  fg_estimate_of_no_bounded_wholeSpace hN hp1 hl hμ hf_cont hg_cont hf_lim hg_lim
    (fun _ hw hbdd ↦ cor_G6_liouville_bounded hN ⟨hp1, rfl⟩ hM hw hbdd)

/-- **Theorem `them:f-g`** (TeX lines 498–515): combined universal estimate for `-Δu = f(u) + g(∇u)`
in both regimes `1 < p < (N + 3) / (N - 1)` and `(N + 3) / (N - 1) ≤ p` with
`critM0 N p ≤ μ * l ^ (-(1 / (p + 1)))`. -/
theorem theorem_fg {N : ℕ} (hN : 2 ≤ N) {p l μ : ℝ} (hl : 0 < l) (hμ : 0 < μ)
    {f : ℝ → ℝ} {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hg_cont : Continuous g)
    (hf_lim : Tendsto (fun s : ℝ ↦ s ^ (-p) * f s) atTop (𝓝 l))
    (hg_lim : Tendsto (fun z : EuclideanSpace ℝ (Fin N) ↦
      ‖z‖ ^ (-(2 * p / (p + 1))) * g z) (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 μ)) :
    (1 < p → p < ((N : ℝ) + 3) / ((N : ℝ) - 1) →
      ∃ C : ℝ, 0 < C ∧
        (∀ {Ω : Opens (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ},
          Ω ≠ ⊤ → IsWeakSolutionFG N f g Ω u →
          ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))),
            u x + ‖∇ u x‖ ^ (2 / (p + 1)) ≤
              C * (1 + infDist x (Ω : Set (EuclideanSpace ℝ (Fin N)))ᶜ ^ (-(2 / (p - 1))))) ∧
        (∀ {u : EuclideanSpace ℝ (Fin N) → ℝ},
          IsWeakSolutionFG N f g ⊤ u →
          ∀ x, u x + ‖∇ u x‖ ^ (2 / (p + 1)) ≤ 2 * C)) ∧
    (((N : ℝ) + 3) / ((N : ℝ) - 1) ≤ p → critM0 N p ≤ μ * l ^ (-(1 / (p + 1))) →
      ∃ C : ℝ, 0 < C ∧
        (∀ {Ω : Opens (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ},
          Ω ≠ ⊤ → IsWeakSolutionFG N f g Ω u →
          ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))),
            u x + ‖∇ u x‖ ^ (2 / (p + 1)) ≤
              C * (1 + infDist x (Ω : Set (EuclideanSpace ℝ (Fin N)))ᶜ ^ (-(2 / (p - 1))))) ∧
        (∀ {u : EuclideanSpace ℝ (Fin N) → ℝ},
          IsWeakSolutionFG N f g ⊤ u →
          ∀ x, u x + ‖∇ u x‖ ^ (2 / (p + 1)) ≤ 2 * C)) :=
  ⟨fun hp1 hp_top ↦ theorem_fg_i hN hp1 hp_top hl hμ hf_cont hg_cont hf_lim hg_lim,
   fun hp_bot hM ↦ theorem_fg_ii hN hp_bot hl hμ hM hf_cont hg_cont hf_lim hg_lim⟩

/-- **Theorem `them:uni-esti` (i)** (TeX lines 465–476): for `(p, q) ∈ G_6` and `critM0 N p ≤ M`,
every positive weak solution of `-Δu = u^p + M |∇u|^q` on a proper open domain `Ω ≠ ⊤` satisfies
`u(x) + ‖∇u(x)‖^{2/(p+1)} ≤ C dist(x, ∂Ω)^{-2/(p-1)}`, and no positive weak solution exists on
`ℝ^N`. -/
theorem theorem_uni_esti_i {N : ℕ} (hN : 2 ≤ N) {M p q : ℝ} (hpq : inG6 p q)
    (hM : critM0 N p ≤ M) :
    (∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ},
        Ω ≠ ⊤ → IsWeakSolutionEq1 N M p q Ω u →
        ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))),
          u x + ‖∇ u x‖ ^ (2 / (p + 1)) ≤
            C * infDist x (Ω : Set (EuclideanSpace ℝ (Fin N)))ᶜ ^ (-(2 / (p - 1)))) ∧
    (∀ {u : EuclideanSpace ℝ (Fin N) → ℝ}, IsWeakSolutionEq1 N M p q ⊤ u → False) := by
  rcases hpq with ⟨hp1, rfl⟩
  have hp_pos : 0 < p := zero_lt_one.trans hp1; have hpm1 : 0 < p - 1 := sub_pos.2 hp1
  have hpp1 : 0 < p + 1 := by linarith
  have hM_pos : 0 < M := (critM0_pos hN hp1).trans_le hM
  let f : ℝ → ℝ := fun s ↦ s ^ p
  let g : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ M * ‖z‖ ^ (2 * p / (p + 1))
  have hf_cont : ContinuousOn f (Set.Ici 0) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr hp_pos.le).continuousOn
  have hg_cont : Continuous g :=
    continuous_const.mul (continuous_norm.rpow_const fun _ ↦ Or.inr (by positivity))
  have hf_lim : Tendsto (fun s : ℝ ↦ s ^ (-p) * f s) atTop (𝓝 1) := tendsto_const_nhds.congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦ by
      dsimp [f]; rw [← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero])
  have hg_lim : Tendsto (fun z : EuclideanSpace ℝ (Fin N) ↦ ‖z‖ ^ (-(2 * p / (p + 1))) * g z)
      (cocompact _) (𝓝 M) := tendsto_const_nhds.congr'
    ((tendsto_norm_cocompact_atTop.eventually_gt_atTop 0).mono fun z hz ↦ by
      dsimp [g]; rw [← mul_assoc, mul_comm _ M, mul_assoc, ← Real.rpow_add hz,
        neg_add_cancel, Real.rpow_zero, mul_one])
  obtain ⟨C, _, hfg_proper, hfg_top⟩ := (lt_or_ge p (((N : ℝ) + 3) / ((N : ℝ) - 1))).elim
    (fun hlt ↦ theorem_fg_i hN hp1 hlt zero_lt_one hM_pos hf_cont hg_cont hf_lim hg_lim)
    (fun hge ↦ theorem_fg_ii hN hge zero_lt_one hM_pos (by simpa using hM)
      hf_cont hg_cont hf_lim hg_lim)
  have heq_e : (2 : ℝ) / (p - 1) + 2 = 2 * p / (p - 1) := by field_simp [hpm1.ne']; ring
  have heq_g : (2 : ℝ) / (p - 1) + 1 = (p + 1) / (p - 1) := by field_simp [hpm1.ne']; ring
  refine ⟨⟨2 * C, by positivity, fun {Ω u} hΩ hu x₀ hx₀ ↦ ?_⟩, fun {u} hu ↦ ?_⟩
  · let R := infDist x₀ (Ω : Set (EuclideanSpace ℝ (Fin N)))ᶜ
    have hR_pos : 0 < R :=
      EuclideanGeometry.infDist_compl_pos_of_isOpen Ω.isOpen (fun h ↦ hΩ (Opens.ext h)) hx₀
    have hmap : ∀ y ∈ (⟨ball 0 1, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin N))).1,
        x₀ + R • y ∈ (Ω : Set _) := fun y hy ↦ Metric.ball_infDist_compl_subset <| mem_ball.2 <| by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR_pos.le]
      exact mul_lt_of_lt_one_right hR_pos (mem_ball_zero_iff.1 hy)
    have hcov := weak_eq_comp_add_smul hu.contDiffOn (2 / (p - 1)) R hR_pos x₀ hmap hu.weak_eq
    let v : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ R ^ (2 / (p - 1)) * u (x₀ + R • y)
    have hgrad_rpow y (hy : y ∈ ball 0 1) {e c : ℝ} (hc : (p + 1) / (p - 1) * e = c) :
        ‖∇ v y‖ ^ e = R ^ c * ‖∇ u (x₀ + R • y)‖ ^ e := by
      dsimp only [v]; rw [hcov.2.1 y hy, heq_g, norm_smul, Real.norm_of_nonneg
        (Real.rpow_nonneg hR_pos.le _), rpow_mul_rpow_eq c hR_pos.le (norm_nonneg _) hc]
    have hbd := hfg_proper (u := v) (ball_opens_ne_top (by omega : 0 < N) 0 zero_lt_one)
      ⟨hu.dim_ge_two, hf_cont, hg_cont, hcov.1,
        fun y hy ↦ mul_nonneg (Real.rpow_nonneg hR_pos.le _) (hu.pos _ (hmap y hy)).le,
        fun φ ↦ (hcov.2.2 φ).trans (integral_congr_ae <| Eventually.of_forall fun y ↦ by
          by_cases hy : y ∈ tsupport (φ : _ → ℝ)
          · dsimp [f, g]; rw [heq_e, mul_add, mul_left_comm (R ^ (2 * p / (p - 1))),
              ← rpow_mul_rpow_eq (e₁ := 2 / (p - 1)) (2 * p / (p - 1)) hR_pos.le
                (hu.pos _ (hmap y (φ.tsupport_subset hy))).le (by field_simp [hpm1.ne']),
              ← hgrad_rpow y (φ.tsupport_subset hy) (e := 2 * p / (p + 1)) (c := 2 * p / (p - 1))
                (by field_simp [hpm1.ne', hpp1.ne'])]
          · simp [image_eq_zero_of_notMem_tsupport hy])⟩ 0 (mem_ball_self zero_lt_one)
    rw [Opens.coe_mk, infDist_ball_compl (by omega : 0 < N) 0 zero_lt_one, Real.one_rpow,
      show C * (1 + 1) = 2 * C by ring, show v 0 = R ^ (2 / (p - 1)) * u x₀ by simp [v],
      hgrad_rpow 0 (mem_ball_self zero_lt_one) (e := 2 / (p + 1)) (c := 2 / (p - 1))
        (by field_simp [hpm1.ne', hpp1.ne']), smul_zero, add_zero, ← mul_add] at hbd
    have hmul := mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg hR_pos.le (-(2 / (p - 1))))
    rwa [← mul_assoc, ← Real.rpow_add hR_pos, neg_add_cancel, Real.rpow_zero, one_mul,
      mul_comm _ (2 * C)] at hmul
  · exact cor_G6_liouville_bounded hN ⟨hp1, rfl⟩ hM hu ⟨2 * C, fun y ↦ by
      linarith [hfg_top ⟨hu.dim_ge_two, hf_cont, hg_cont, hu.contDiffOn,
        fun _ hx ↦ (hu.pos _ hx).le, hu.weak_eq⟩ y,
        Real.rpow_nonneg (norm_nonneg (∇ u y)) (2 / (p + 1))]⟩

/-- **Theorem `them:uni-esti`** (TeX lines 465–482): complete universal singularity estimates and
Liouville theorem in `G_6` (`(i)` universal estimate and Liouville nonexistence for `M ≥ M_0`;
`(ii)` interior gradient estimate for bounded positive solutions). -/
theorem theorem_uni_esti {N : ℕ} (hN : 2 ≤ N) {p q : ℝ} (hpq : inG6 p q) :
    (∀ {M : ℝ}, critM0 N p ≤ M →
      (∃ C : ℝ, 0 < C ∧
        ∀ {Ω : Opens (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ},
          Ω ≠ ⊤ → IsWeakSolutionEq1 N M p q Ω u →
          ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))),
            u x + ‖∇ u x‖ ^ (2 / (p + 1)) ≤
              C * infDist x (Ω : Set (EuclideanSpace ℝ (Fin N)))ᶜ ^ (-(2 / (p - 1)))) ∧
      (∀ {u : EuclideanSpace ℝ (Fin N) → ℝ}, IsWeakSolutionEq1 N M p q ⊤ u → False)) ∧
    (∃ C : ℝ, 0 < C ∧
      ∀ {M m : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ},
        critM0 N p ≤ M → 0 < m → Ω ≠ ⊤ → IsWeakSolutionEq1 N M p q Ω u →
        (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), u x ≤ m) →
        ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))),
          ‖∇ u x‖ ≤ C * m * infDist x (Ω : Set (EuclideanSpace ℝ (Fin N)))ᶜ ^ (-1 : ℝ)) :=
  ⟨fun hM ↦ theorem_uni_esti_i hN hpq hM, theorem_uni_esti_ii hN hpq⟩

end MainTheorems

end Papers.arxiv_2609_13738
