module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tudor Micu, Cornel Pintea, George C.
   Țurcaș, "High-level convexity for products of squared Euclidean distance functions",
   arXiv:2606.00316, https://arxiv.org/abs/2606.00316. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_00316.Defs
public import TauCeti.Geometry.Manifold.RegularValue.Level

import PaperLib.Analysis.Calculus.SecondOrderTaylor
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorField.Transverse
import TauCeti.Geometry.Sphere.Connected

/-!
# Convexity Criterion and High-Level Set Consequences

This module formalizes Section 2 of `arXiv:2606.00316`:

* `Papers.arxiv_2606_00316.convex_sublevel_of_superlevel_subset_hessPosSet`: dimension-free
  convexity principle: if `f : ℝⁿ → ℝ` is `C²` and `f⁻¹([c, ∞)) ⊆ Hess⁺(f)`, then `{x | f x ≤ c}`
  is convex.
* `Papers.arxiv_2606_00316.isBounded_criticalSet_of_isBounded_hessPosCompl`: if `f` is `C²` and
  `K_f = ℝⁿ \ Hess⁺(f)` is bounded, then `C(f)` is bounded.
* `Papers.arxiv_2606_00316.exists_criticalSup_eq_of_isNormCoercive`: when `f` is `C²`,
  norm-coercive, and has bounded `K_f`, `C(f)` is nonempty and compact and `γ(f)` is finite and
  attained.
* `Papers.arxiv_2606_00316.highLevelConsequences`,
  `Papers.arxiv_2606_00316.isManifold_regularLevel_of_highLevel`, and
  `Papers.arxiv_2606_00316.isSmoothEmbedding_regularLevel_of_highLevel`: for
  `c > max(h_max(f), γ(f))`, `{f ≤ c}` is compact and convex with nonempty interior, `f⁻¹(c)` is a
  compact regular `C²` embedded hypersurface equal to `∂{f ≤ c}` (nonempty for `n ≥ 1`), and
  connected for `n ≥ 2`.

## Source correspondence

* Section 2, Proposition:
  `convex_sublevel_of_superlevel_subset_hessPosSet`.
* Section 2, Proposition:
  `isBounded_criticalSet_of_isBounded_hessPosCompl`.
* Section 2, Corollary:
  `exists_criticalSup_eq_of_isNormCoercive`, `highLevelConsequences`,
  `isManifold_regularLevel_of_highLevel`, `isSmoothEmbedding_regularLevel_of_highLevel`.

## Formalization Notes

None.
-/

public section

open Filter Set Metric
open scoped ContDiff EuclideanSpace Gradient InnerProductSpace Manifold Topology

namespace Papers.arxiv_2606_00316

section HighLevelCriterion

variable {n : ℕ}

/-- **Convexity criterion**: if `f : ℝⁿ → ℝ` is `C²` and `f⁻¹([c, ∞)) ⊆ Hess⁺(f)`, then the
sublevel set `{x | f x ≤ c}` is convex. -/
theorem convex_sublevel_of_superlevel_subset_hessPosSet
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) {c : ℝ}
    (hsuper : f ⁻¹' Set.Ici c ⊆ hessPosSet f) :
    Convex ℝ {x | f x ≤ c} := by
  intro a ha b hb u v hu hv huv
  rcases eq_or_ne a b with rfl | hab
  · simpa [← add_smul, huv] using ha
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · have hv1 : v = 1 := by linarith
    simpa [hv1] using hb
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · have hu1 : u = 1 := by linarith
    simpa [hu1] using ha
  by_contra hnot
  have hlt : c < f (u • a + v • b) := lt_of_not_ge hnot
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ a + t • (b - a)
  let φ : ℝ → ℝ := fun t ↦ f (γ t)
  have hγ_eq : ∀ t : ℝ, γ t = (1 - t) • a + t • b := fun t ↦ by
    dsimp [γ]
    module
  have hγ_v : γ v = u • a + v • b := by
    rw [hγ_eq, show (1 - v : ℝ) = u by linarith]
  have hφ_cont : Continuous φ :=
    hf.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hv_mem : v ∈ Set.Icc (0 : ℝ) 1 := ⟨hv, by linarith⟩
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨v, hv_mem⟩ hφ_cont.continuousOn
  have hφ_gt : c < φ t₀ := lt_of_lt_of_le (by simpa [φ, hγ_v] using hlt) (ht₀_max hv_mem)
  have ht₀_ne0 : t₀ ≠ 0 := by
    intro h0
    have hle : φ 0 ≤ c := by simpa [φ, γ] using ha
    linarith [h0 ▸ hφ_gt]
  have ht₀_ne1 : t₀ ≠ 1 := by
    intro h1
    have hle : φ 1 ≤ c := by simpa [φ, hγ_eq] using hb
    linarith [h1 ▸ hφ_gt]
  have ht₀_Ioo : t₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne ht₀_mem.1 ht₀_ne0.symm, lt_of_le_of_ne ht₀_mem.2 ht₀_ne1⟩
  have hloc : IsLocalMax φ t₀ :=
    ht₀_max.isLocalMax
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht₀_Ioo) Set.Ioo_subset_Icc_self)
  have hdiff1 : ∀ t : ℝ, DifferentiableAt ℝ φ t := fun t ↦ by
    have hft : DifferentiableAt ℝ f (γ t) := (hf.differentiable (by norm_num)).differentiableAt
    have hγt : DifferentiableAt ℝ γ t :=
      (differentiableAt_const a).add (differentiableAt_id.smul_const (b - a))
    exact hft.comp t hγt
  have hderiv_eq : deriv φ = fun t : ℝ ↦ fderiv ℝ f (γ t) (b - a) := funext fun t ↦ by
    have hft : HasFDerivAt f (fderiv ℝ f (γ t)) (γ t) :=
      ((hf.differentiable (by norm_num)).differentiableAt).hasFDerivAt
    have hγt : HasDerivAt γ (b - a) t := by
      convert ((hasDerivAt_id t).smul_const (b - a)).const_add a using 1
      · rfl
      · simp
    exact (hft.comp_hasDerivAt t hγt).deriv
  have hderiv2 : HasDerivAt (deriv φ)
      (fderiv ℝ (fderiv ℝ f) (γ t₀) (b - a) (b - a)) t₀ := by
    rw [hderiv_eq]
    have hf2 : DifferentiableAt ℝ (fderiv ℝ f) (γ t₀) :=
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero).differentiableAt
    exact ContDiff.hasDerivAt_fderiv_comp_line hf2
  have hnonpos : deriv (deriv φ) t₀ ≤ 0 :=
    ContDiff.second_deriv_nonpos_of_isLocalMax (Filter.Eventually.of_forall hdiff1)
      hderiv2.differentiableAt hloc
  rw [hderiv2.deriv] at hnonpos
  have hhess : γ t₀ ∈ hessPosSet f := hsuper hφ_gt.le
  rw [mem_hessPosSet_iff_fderiv hf.contDiffAt] at hhess
  have hpos := hhess (b - a) (sub_ne_zero.mpr hab.symm)
  linarith

/-- **Bounded critical set**: if `f : ℝⁿ → ℝ` is `C²` and `K_f = ℝⁿ \ Hess⁺(f)` is bounded, then
the critical set `C(f) = {x | ∇ f x = 0}` is bounded. -/
theorem isBounded_criticalSet_of_isBounded_hessPosCompl
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hbdd : Bornology.IsBounded (hessPosCompl f)) :
    Bornology.IsBounded (criticalSet f) := by
  by_cases hn : n = 0
  · subst hn
    refine Metric.isBounded_iff.mpr ⟨0, fun x _ y _ ↦ ?_⟩
    simp [Subsingleton.elim x y]
  have hpos_n : 0 < n := Nat.pos_of_ne_zero hn
  obtain ⟨R₀, hR₀⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))).mp hbdd
  let R : ℝ := max R₀ 0
  have hR_nn : 0 ≤ R := le_max_right R₀ 0
  have hKR : hessPosCompl f ⊆ Metric.closedBall 0 R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0))
  by_contra hunbdd
  have hex : ∀ k : ℕ, ∃ p ∈ criticalSet f, max (k : ℝ) (2 * R + 1) < ‖p‖ := fun k ↦ by
    by_contra hno
    push Not at hno
    apply hunbdd
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))]
    refine ⟨max (k : ℝ) (2 * R + 1), fun p hp ↦ ?_⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hno p hp
  choose x hx_crit hx_norm using hex
  have hx_pos : ∀ k : ℕ, 0 < ‖x k‖ := fun k ↦
    lt_of_le_of_lt (le_trans (by positivity) (le_max_right (k : ℝ) (2 * R + 1))) (hx_norm k)
  let u : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ ‖x k‖⁻¹ • x k
  have hu_mem : ∀ k : ℕ, u k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun k ↦ by
    simp [u, norm_smul, inv_mul_cancel₀ (hx_pos k).ne']
  obtain ⟨u₀, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).tendsto_subseq hu_mem
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hφ_lim (1 / 2 : ℝ) (by norm_num)
  let k : ℕ := φ M
  let L : ℕ := max M (Nat.floor ‖x k‖ + 1)
  let l : ℕ := φ L
  let z : EuclideanSpace ℝ (Fin n) := x k
  let y : EuclideanSpace ℝ (Fin n) := x l
  have hzk : z ∈ criticalSet f := hx_crit k
  have hyl : y ∈ criticalSet f := hx_crit l
  have hz_R : 2 * R < ‖z‖ :=
    lt_of_le_of_lt (le_trans (by linarith) (le_max_right (k : ℝ) (2 * R + 1))) (hx_norm k)
  have hzy : ‖z‖ < ‖y‖ := by
    have hfloor : ‖z‖ < (Nat.floor ‖z‖ : ℝ) + 1 := Nat.lt_floor_add_one ‖z‖
    have hL1 : (Nat.floor ‖z‖ : ℝ) + 1 ≤ (L : ℝ) := by
      exact_mod_cast le_max_right M (Nat.floor ‖z‖ + 1)
    have hL2 : (L : ℝ) ≤ (l : ℝ) := by exact_mod_cast hφ_mono.id_le L
    have hL3 : (l : ℝ) ≤ max (l : ℝ) (2 * R + 1) := le_max_left _ _
    exact lt_of_lt_of_le (hfloor.trans_le (hL1.trans (hL2.trans hL3))) (hx_norm l).le
  have hyz_ne : y - z ≠ 0 := by
    intro heq
    have : y = z := sub_eq_zero.mp heq
    rw [this] at hzy
    exact lt_irrefl _ hzy
  have hu_dist : dist (u k) (u l) < 1 := by
    have d1 : dist (u (φ M)) u₀ < 1 / 2 := hM M le_rfl
    have d2 : dist (u (φ L)) u₀ < 1 / 2 := hM L (le_max_left _ _)
    have d3 : dist (u k) (u l) ≤ dist (u (φ M)) u₀ + dist (u (φ L)) u₀ :=
      dist_triangle_right (u (φ M)) (u (φ L)) u₀
    linarith
  have hinner_gt : (1 / 2 : ℝ) < ⟪u k, u l⟫_ℝ := by
    have hu1 : ‖u k‖ = 1 := by simpa [Metric.mem_sphere] using hu_mem k
    have hu2 : ‖u l‖ = 1 := by simpa [Metric.mem_sphere] using hu_mem l
    have hsq : ‖u k - u l‖ ^ 2 < 1 := by
      have hnonneg : 0 ≤ dist (u k) (u l) := dist_nonneg
      rw [dist_eq_norm] at hu_dist hnonneg
      nlinarith
    rw [norm_sub_sq_real, hu1, hu2] at hsq
    linarith
  let w : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ z + t • (y - z)
  have hw_eq : ∀ t : ℝ, w t = (1 - t) • z + t • y := fun t ↦ by
    dsimp [w]
    module
  have hw_hess : ∀ t ∈ Set.Icc (0 : ℝ) 1, w t ∈ hessPosSet f := fun t ht ↦ by
    have hz_eq : z = ‖z‖ • u k := by
      simp [u, z, smul_smul, mul_inv_cancel₀ (hx_pos k).ne']
    have hy_eq : y = ‖y‖ • u l := by
      simp [u, y, smul_smul, mul_inv_cancel₀ (hx_pos l).ne']
    have hnorm_sq : ‖w t‖ ^ 2 = (1 - t) ^ 2 * ‖z‖ ^ 2 + t ^ 2 * ‖y‖ ^ 2 +
        2 * t * (1 - t) * (‖z‖ * ‖y‖ * ⟪u k, u l⟫_ℝ) := by
      rw [hw_eq t, norm_add_sq_real, norm_smul, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr ht.2), Real.norm_of_nonneg ht.1]
      conv_lhs =>
        arg 1; arg 2
        rw [hz_eq, hy_eq, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      ring
    have hz_nn : 0 ≤ ‖z‖ := norm_nonneg z
    have hzy_le : ‖z‖ ≤ ‖y‖ := hzy.le
    have hy2_ge : ‖z‖ ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith
    have hmul_ge : ‖z‖ ^ 2 * (1 / 2 : ℝ) ≤ ‖z‖ * ‖y‖ * ⟪u k, u l⟫_ℝ := by
      have h1 : ‖z‖ ^ 2 ≤ ‖z‖ * ‖y‖ := by nlinarith
      nlinarith
    have hcoeff_nn : 0 ≤ 2 * t * (1 - t) := by nlinarith [ht.1, ht.2]
    have hsq_ge : ((1 - t) ^ 2 + t ^ 2 + t * (1 - t)) * ‖z‖ ^ 2 ≤ ‖w t‖ ^ 2 := by
      have hterm1 : t ^ 2 * ‖z‖ ^ 2 ≤ t ^ 2 * ‖y‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hy2_ge (sq_nonneg t)
      have hterm2 : 2 * t * (1 - t) * (‖z‖ ^ 2 * (1 / 2 : ℝ)) ≤
          2 * t * (1 - t) * (‖z‖ * ‖y‖ * ⟪u k, u l⟫_ℝ) :=
        mul_le_mul_of_nonneg_left hmul_ge hcoeff_nn
      linarith
    have hpoly_ge : (3 / 4 : ℝ) ≤ (1 - t) ^ 2 + t ^ 2 + t * (1 - t) := by
      have hsq : 0 ≤ (t - 1 / 2) ^ 2 := sq_nonneg _
      linarith
    have hw_gt_R : R ^ 2 < ‖w t‖ ^ 2 := by
      have hz2_nn : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
      have h34 : (3 / 4 : ℝ) * ‖z‖ ^ 2 ≤ ((1 - t) ^ 2 + t ^ 2 + t * (1 - t)) * ‖z‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hpoly_ge hz2_nn
      have hR2 : R ^ 2 < (3 / 4 : ℝ) * ‖z‖ ^ 2 := by nlinarith
      linarith
    by_contra hnot
    have hmem : w t ∈ Metric.closedBall 0 R := hKR hnot
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have : ‖w t‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (w t)]
    linarith
  let g' : ℝ → ℝ := fun t ↦ fderiv ℝ f (w t) (y - z)
  have hg'_deriv : ∀ t : ℝ,
      HasDerivAt g' (fderiv ℝ (fderiv ℝ f) (w t) (y - z) (y - z)) t := fun t ↦ by
    have hf2 : DifferentiableAt ℝ (fderiv ℝ f) (w t) :=
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero).differentiableAt
    exact ContDiff.hasDerivAt_fderiv_comp_line hf2
  have hg'_strict : StrictMonoOn g' (Set.Icc (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) ?_ fun t ht ↦ ?_
    · exact (continuous_iff_continuousAt.mpr fun t ↦ (hg'_deriv t).continuousAt).continuousOn
    · have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
      rw [(hg'_deriv t).deriv]
      have hhess := hw_hess t ht_icc
      rw [mem_hessPosSet_iff_fderiv hf.contDiffAt] at hhess
      exact hhess (y - z) hyz_ne
  have hg'01 : g' 0 < g' 1 := hg'_strict ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
  have hg'0 : g' 0 = 0 := by
    have hfz : fderiv ℝ f z = 0 := mem_criticalSet_iff_fderiv.mp hzk
    simp [g', w, hfz]
  have hg'1 : g' 1 = 0 := by
    have hfy : fderiv ℝ f y = 0 := mem_criticalSet_iff_fderiv.mp hyl
    simp [g', w, hfy]
  linarith

/-- Under `C²` regularity, norm-coercivity, and boundedness of `K_f`, the critical set `C(f)` is
nonempty and compact, and `γ(f) = sup_{x ∈ C(f)} f x` is finite and attained. -/
theorem exists_criticalSup_eq_of_isNormCoercive
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) (hcoerc : isNormCoercive f)
    (hbdd : Bornology.IsBounded (hessPosCompl f)) :
    (criticalSet f).Nonempty ∧ IsCompact (criticalSet f) ∧
      ∃ γ : ℝ, ∃ x ∈ criticalSet f, f x = γ ∧ criticalSup f = (γ : EReal) ∧
        ∀ y ∈ criticalSet f, f y ≤ γ := by
  obtain ⟨x₀, hx₀, _⟩ :=
    exists_mem_criticalSet_isMin_of_isNormCoercive (hf.of_le (by norm_num)) hcoerc
  have hc_closed : IsClosed (criticalSet f) := isClosed_criticalSet (hf.of_le (by norm_num))
  have hc_bdd : Bornology.IsBounded (criticalSet f) :=
    isBounded_criticalSet_of_isBounded_hessPosCompl hf hbdd
  have hc_cpt : IsCompact (criticalSet f) :=
    Metric.isCompact_of_isClosed_isBounded hc_closed hc_bdd
  exact ⟨⟨x₀, hx₀⟩, hc_cpt,
    exists_mem_criticalSet_eq_criticalSup hf.continuous ⟨x₀, hx₀⟩ hc_cpt⟩

private lemma convex_combo_interior_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) {x₀ z : E} {r₀ t : ℝ} (hr₀ : 0 < r₀)
    (hball : Metric.ball x₀ r₀ ⊆ S) (hz : z ∈ S) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (1 - t) • x₀ + t • z ∈ interior S := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨(1 - t) * r₀, mul_pos (sub_pos.mpr ht1) hr₀, fun w hw ↦ ?_⟩
  let u : E := x₀ + (1 - t)⁻¹ • (w - ((1 - t) • x₀ + t • z))
  have hu_mem : u ∈ Metric.ball x₀ r₀ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (sub_pos.mpr ht1))]
    rw [Metric.mem_ball, dist_eq_norm] at hw
    calc (1 - t)⁻¹ * ‖w - ((1 - t) • x₀ + t • z)‖
        < (1 - t)⁻¹ * ((1 - t) * r₀) := mul_lt_mul_of_pos_left hw (inv_pos.mpr (sub_pos.mpr ht1))
      _ = r₀ := by field_simp [(sub_pos.mpr ht1).ne']
  have hw_eq : w = (1 - t) • u + t • z := by
    dsimp [u]
    rw [smul_add, smul_smul, mul_inv_cancel₀ (sub_pos.mpr ht1).ne', one_smul]
    abel
  rw [hw_eq]
  exact hS (hball hu_mem) hz (sub_nonneg.mpr ht1.le) ht0 (sub_add_cancel 1 t)

/-- **High-level consequences** (`cor:high-level-consequences`): if `f : ℝⁿ → ℝ` is `C²`,
norm-coercive, and has bounded Hessian-positive complement, then `C(f)` is nonempty and compact,
`K_f` is compact, `γ(f) = sup_{x ∈ C(f)} f x` is finite and attained, and for every
`c > max(h_max(f), γ(f))`:
* the sublevel set `{x | f x ≤ c}` is compact and convex with nonempty interior;
* the level set `f⁻¹(c)` is compact, equals the topological frontier `∂{f ≤ c}`, and `c` is a
  regular value of `f`;
* for `n ≥ 1`, `f⁻¹(c)` is nonempty;
* for `n ≥ 2`, `f⁻¹(c)` is connected. -/
theorem highLevelConsequences {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hcoerc : isNormCoercive f)
    (hbdd : Bornology.IsBounded (hessPosCompl f)) :
    (criticalSet f).Nonempty ∧
      IsCompact (criticalSet f) ∧
      IsCompact (hessPosCompl f) ∧
      (∃ γ : ℝ, criticalSup f = (γ : EReal) ∧ ∀ y ∈ criticalSet f, f y ≤ γ) ∧
      ∀ {c : ℝ}, max (hMax f) (criticalSup f) < (c : EReal) →
        IsCompact {x | f x ≤ c} ∧
        Convex ℝ {x | f x ≤ c} ∧
        (interior {x | f x ≤ c}).Nonempty ∧
        IsCompact (f ⁻¹' {c}) ∧
        TauCeti.IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) f c ∧
        f ⁻¹' {c} = frontier {x | f x ≤ c} ∧
        (1 ≤ n → (f ⁻¹' {c}).Nonempty) ∧
        (2 ≤ n → IsConnected (f ⁻¹' {c})) := by
  obtain ⟨hc_ne, hc_cpt, γ, xγ, _, _, hγ_eq, hγ_max⟩ :=
    exists_criticalSup_eq_of_isNormCoercive hf hcoerc hbdd
  have hK_cpt : IsCompact (hessPosCompl f) := isCompact_hessPosCompl_of_isBounded hf hbdd
  refine ⟨hc_ne, hc_cpt, hK_cpt, ⟨γ, hγ_eq, hγ_max⟩, fun {c} hc ↦ ?_⟩
  have hc_h : hMax f < (c : EReal) := lt_of_le_of_lt (le_max_left _ _) hc
  have hc_g : criticalSup f < (c : EReal) := lt_of_le_of_lt (le_max_right _ _) hc
  have hE_cpt : IsCompact {x | f x ≤ c} :=
    isCompact_sublevel_of_isNormCoercive hf.continuous hcoerc c
  have hE_conv : Convex ℝ {x | f x ≤ c} :=
    convex_sublevel_of_superlevel_subset_hessPosSet hf fun x hx ↦
      mem_hessPosSet_of_hMax_lt hc_h hx
  obtain ⟨x₀, hx₀_crit, hx₀_min⟩ :=
    exists_mem_criticalSet_isMin_of_isNormCoercive (hf.of_le (by norm_num)) hcoerc
  have hx₀_lt : f x₀ < c := by
    have hle : (f x₀ : EReal) ≤ criticalSup f := by
      rw [criticalSup_def]
      exact le_sSup ⟨x₀, hx₀_crit, rfl⟩
    exact EReal.coe_lt_coe_iff.mp (lt_of_le_of_lt hle hc_g)
  have hopen_lt : IsOpen {x | f x < c} := isOpen_lt hf.continuous continuous_const
  obtain ⟨r₀, hr₀_pos, hball_lt⟩ :=
    Metric.isOpen_iff.mp hopen_lt x₀ (show x₀ ∈ {x | f x < c} from hx₀_lt)
  have hball_le : Metric.ball x₀ r₀ ⊆ {x | f x ≤ c} := fun x hx ↦
    le_of_lt (show f x < c from hball_lt hx)
  have hint_ne : (interior {x | f x ≤ c}).Nonempty :=
    ⟨x₀, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r₀, hr₀_pos, hball_le⟩)⟩
  have hM_cpt : IsCompact (f ⁻¹' {c}) :=
    hE_cpt.of_isClosed_subset
      ((isClosed_singleton : IsClosed ({c} : Set ℝ)).preimage hf.continuous) fun x hx ↦
      (show f x = c from hx).le
  have hreg : TauCeti.IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) f c := by
    rw [TauCeti.isRegularValue_iff]
    intro x hx
    rw [TauCeti.isRegularPoint_iff_surjective_fderiv]
    have hnot : x ∉ criticalSet f := notMem_criticalSet_of_criticalSup_lt hc_g hx
    have hfd_ne : fderiv ℝ f x ≠ 0 := by
      rwa [mem_criticalSet_iff_fderiv] at hnot
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp hfd_ne
    intro r
    refine ⟨(r / fderiv ℝ f x v) • v, ?_⟩
    simp [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
  have hfrontier : f ⁻¹' {c} = frontier {x | f x ≤ c} := by
    symm
    refine TauCeti.frontier_setOf_le_eq_of_mvfderiv_pos
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      (Z := fun x ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (∇ f x))
      hf.continuous fun x hx ↦ ?_
    have hnot : x ∉ criticalSet f := notMem_criticalSet_of_criticalSup_lt hc_g hx
    have hgrad_ne : ∇ f x ≠ 0 := by rwa [mem_criticalSet_iff] at hnot
    rw [TauCeti.mvfderiv_eq_fderiv_apply, NormedSpace.fromTangentSpace_symm_apply,
      ← toDual_gradient, InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hgrad_ne)
  have hnonempty : 1 ≤ n → (f ⁻¹' {c}).Nonempty := fun hn ↦ by
    let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    have he_norm : ‖e‖ = 1 := by simp [e]
    obtain ⟨R, hR⟩ := hcoerc (c + 1)
    let T : ℝ := max (R + ‖x₀‖) 1
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hnorm_ge : R ≤ ‖x₀ + T • e‖ := by
      have hsum : (x₀ + T • e) + (-x₀) = T • e := by abel
      have htri : ‖T • e‖ - ‖x₀‖ ≤ ‖x₀ + T • e‖ := by
        linarith [hsum ▸ norm_add_le (x₀ + T • e) (-x₀), norm_neg x₀]
      have hTe : ‖T • e‖ = T := by simp [norm_smul, Real.norm_of_nonneg hT_pos.le, he_norm]
      have : R + ‖x₀‖ ≤ T := le_max_left _ _
      linarith
    have hfc_ge : c + 1 ≤ f (x₀ + T • e) := hR (x₀ + T • e) hnorm_ge
    let g : ℝ → ℝ := fun t ↦ f (x₀ + t • e)
    have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
      (hf.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
    have hmem_Icc : c ∈ g '' Set.Icc 0 T :=
      intermediate_value_Icc hT_pos.le hg_cont
        ⟨(by simpa [g] using hx₀_lt.le), by dsimp [g]; linarith⟩
    obtain ⟨t, _, ht⟩ := hmem_Icc
    exact ⟨x₀ + t • e, ht⟩
  have hconn : 2 ≤ n → IsConnected (f ⁻¹' {c}) := fun hn ↦ by
    have _ : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      TauCeti.connectedSpace_euclideanSphere (by omega : 1 < n)
    have hE_bdd : Bornology.IsBounded {x | f x ≤ c} := hE_cpt.isBounded
    obtain ⟨R₁, hR₁⟩ := (Metric.isBounded_iff_subset_closedBall x₀).mp hE_bdd
    let raySet : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → Set ℝ :=
      fun v ↦ {t : ℝ | 0 ≤ t ∧ f (x₀ + t • (v : EuclideanSpace ℝ (Fin n))) ≤ c}
    let ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun v ↦ sSup (raySet v)
    have hray_bdd : ∀ v, BddAbove (raySet v) := fun v ↦ by
      refine ⟨max R₁ 0, fun t ht ↦ ?_⟩
      have hmem := hR₁ ht.2
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.1, show ‖(v : EuclideanSpace ℝ (Fin n))‖ = 1 by
          simp, mul_one] at hmem
      exact le_trans hmem (le_max_left _ _)
    have hray_closed : ∀ v, IsClosed (raySet v) := fun v ↦ by
      rw [show raySet v =
          Set.Ici 0 ∩ {t : ℝ | f (x₀ + t • (v : EuclideanSpace ℝ (Fin n))) ≤ c} from rfl]
      refine (isClosed_Ici : IsClosed (Set.Ici (0 : ℝ))).inter ?_
      exact isClosed_le (hf.continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))) continuous_const
    have hρ_mem : ∀ v, ρ v ∈ raySet v := fun v ↦ by
      refine (hray_closed v).csSup_mem ⟨0, le_rfl, by simpa using hx₀_lt.le⟩ (hray_bdd v)
    have hρ_pos : ∀ v, 0 < ρ v := fun v ↦ by
      have hmem : r₀ / 2 ∈ raySet v := by
        refine ⟨by positivity, (hball_le ?_).out⟩
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity : 0 ≤ r₀ / 2),
          show ‖(v : EuclideanSpace ℝ (Fin n))‖ = 1 by simp, mul_one]
        linarith
      exact lt_of_lt_of_le (by positivity : 0 < r₀ / 2) (le_csSup (hray_bdd v) hmem)
    let φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n) :=
      fun v ↦ x₀ + ρ v • (v : EuclideanSpace ℝ (Fin n))
    have hφ_mem : ∀ v, φ v ∈ f ⁻¹' {c} := fun v ↦ by
      have hle : f (φ v) ≤ c := (hρ_mem v).2
      refine le_antisymm hle ?_
      by_contra hlt_c
      push Not at hlt_c
      have hcont_t : ContinuousAt
          (fun t : ℝ ↦ f (x₀ + t • (v : EuclideanSpace ℝ (Fin n)))) (ρ v) :=
        (hf.continuous.comp
          (continuous_const.add (continuous_id.smul continuous_const))).continuousAt
      obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcont_t (c - f (φ v)) (sub_pos.mpr hlt_c)
      have hδmem : ρ v + δ / 2 ∈ raySet v := by
        refine ⟨by linarith [(hρ_pos v)], ?_⟩
        have hdist : dist (ρ v + δ / 2) (ρ v) < δ := by
          rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδpos)]
          linarith
        have hlt_diff := hδ hdist
        rw [Real.dist_eq, abs_lt] at hlt_diff
        linarith [hlt_diff.2]
      have hle_sup := le_csSup (hray_bdd v) hδmem
      linarith
    have hφ_surj : Set.range φ = f ⁻¹' {c} := by
      refine Set.Subset.antisymm (fun _ ⟨v, hv⟩ ↦ hv ▸ hφ_mem v) fun y hy ↦ ?_
      have hy_eq : f y = c := hy
      have hy_ne : y ≠ x₀ := fun heq ↦ by rw [heq] at hy_eq; linarith
      let d : ℝ := ‖y - x₀‖
      have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hy_ne)
      let v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
        ⟨d⁻¹ • (y - x₀), by simp [norm_smul, d, inv_mul_cancel₀ hd_pos.ne']⟩
      have hy_vec : y = x₀ + d • (v : EuclideanSpace ℝ (Fin n)) := by
        simp [v, smul_smul, mul_inv_cancel₀ hd_pos.ne']
      have hd_mem : d ∈ raySet v := ⟨hd_pos.le, by simpa [← hy_vec] using hy_eq.le⟩
      have hd_le : d ≤ ρ v := le_csSup (hray_bdd v) hd_mem
      have hd_eq : d = ρ v := by
        rcases eq_or_lt_of_le hd_le with heq | hlt_ρ
        · exact heq
        · let t : ℝ := d / ρ v
          have ht0 : 0 ≤ t := div_nonneg hd_pos.le (hρ_pos v).le
          have ht1 : t < 1 := (div_lt_one (hρ_pos v)).mpr hlt_ρ
          have hy_combo : y = (1 - t) • x₀ + t • φ v := by
            have h1 : t • (ρ v • (v : EuclideanSpace ℝ (Fin n))) =
                d • (v : EuclideanSpace ℝ (Fin n)) := by
              rw [smul_smul, div_mul_cancel₀ d (hρ_pos v).ne']
            calc y = x₀ + d • (v : EuclideanSpace ℝ (Fin n)) := hy_vec
              _ = (1 - t) • x₀ + t • (x₀ + ρ v • (v : EuclideanSpace ℝ (Fin n))) := by
                rw [smul_add, h1, ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
          have hy_int : y ∈ interior {x | f x ≤ c} := by
            rw [hy_combo]
            exact convex_combo_interior_mem hE_conv hr₀_pos hball_le (hρ_mem v).2 ht0 ht1
          have hy_front : y ∈ frontier {x | f x ≤ c} := hfrontier ▸ hy
          exact absurd hy_int hy_front.2
      exact ⟨v, by rw [hy_vec, hd_eq]⟩
    have hρ_cont : Continuous ρ := by
      rw [continuous_iff_continuousAt]
      intro v
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hout : x₀ + (ρ v + ε) • (v : EuclideanSpace ℝ (Fin n)) ∉ {x | f x ≤ c} := by
        intro hmem
        have hmem_ray : ρ v + ε ∈ raySet v := ⟨by linarith [hρ_pos v], hmem⟩
        linarith [le_csSup (hray_bdd v) hmem_ray]
      have hopen_compl : IsOpen ({x | f x ≤ c}ᶜ) :=
        (isClosed_le hf.continuous continuous_const).isOpen_compl
      have hcont_w₁ : Continuous fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          x₀ + (ρ v + ε) • (w : EuclideanSpace ℝ (Fin n)) :=
        continuous_const.add
          ((continuous_const : Continuous
            fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ ρ v + ε).smul
            continuous_subtype_val)
      obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.isOpen_iff.mp (hopen_compl.preimage hcont_w₁) v hout
      let t₀ : ℝ := max 0 (ρ v - ε / 2)
      have ht₀_nn : 0 ≤ t₀ := le_max_left _ _
      have ht₀_lt : t₀ < ρ v := max_lt (hρ_pos v) (by linarith)
      have ht₀_gt : ρ v - ε < t₀ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hint_pt : x₀ + t₀ • (v : EuclideanSpace ℝ (Fin n)) ∈ interior {x | f x ≤ c} := by
        let s : ℝ := t₀ / ρ v
        have hs0 : 0 ≤ s := div_nonneg ht₀_nn (hρ_pos v).le
        have hs1 : s < 1 := (div_lt_one (hρ_pos v)).mpr ht₀_lt
        have hpt_eq : x₀ + t₀ • (v : EuclideanSpace ℝ (Fin n)) = (1 - s) • x₀ + s • φ v := by
          dsimp [φ]
          rw [smul_add, smul_smul, show s * ρ v = t₀ from
            div_mul_cancel₀ t₀ (hρ_pos v).ne', ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
        rw [hpt_eq]
        exact convex_combo_interior_mem hE_conv hr₀_pos hball_le (hρ_mem v).2 hs0 hs1
      have hcont_w₂ : Continuous fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          x₀ + t₀ • (w : EuclideanSpace ℝ (Fin n)) :=
        continuous_const.add
          ((continuous_const : Continuous
            fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ t₀).smul
            continuous_subtype_val)
      obtain ⟨δ₂, hδ₂, hsub₂⟩ :=
        Metric.isOpen_iff.mp (isOpen_interior.preimage hcont_w₂) v hint_pt
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun w hw ↦ ?_⟩
      have hw₁ : dist w v < δ₁ := lt_of_lt_of_le hw (min_le_left _ _)
      have hw₂ : dist w v < δ₂ := lt_of_lt_of_le hw (min_le_right _ _)
      have hupper : ρ w < ρ v + ε := by
        by_contra hle
        push Not at hle
        let θ : ℝ := (ρ v + ε) / ρ w
        have hρw_pos : 0 < ρ w := hρ_pos w
        have hθ0 : 0 ≤ θ := div_nonneg (by linarith [hρ_pos v]) hρw_pos.le
        have hθ1 : θ ≤ 1 := (div_le_one hρw_pos).mpr hle
        have hcombo : x₀ + (ρ v + ε) • (w : EuclideanSpace ℝ (Fin n)) =
            (1 - θ) • x₀ + θ • φ w := by
          dsimp [φ]
          rw [smul_add, smul_smul, show θ * ρ w = ρ v + ε from
            div_mul_cancel₀ _ hρw_pos.ne', ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
        have hin : x₀ + (ρ v + ε) • (w : EuclideanSpace ℝ (Fin n)) ∈ {x | f x ≤ c} := by
          rw [hcombo]
          exact hE_conv (hx₀_lt.le) (hρ_mem w).2 (sub_nonneg.mpr hθ1) hθ0 (sub_add_cancel 1 θ)
        exact hsub₁ hw₁ hin
      have hlower : ρ v - ε < ρ w := by
        have hin_t₀ : x₀ + t₀ • (w : EuclideanSpace ℝ (Fin n)) ∈ {x | f x ≤ c} :=
          interior_subset (hsub₂ hw₂)
        have hle_sup : t₀ ≤ ρ w := le_csSup (hray_bdd w) ⟨ht₀_nn, hin_t₀⟩
        linarith
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have hφ_cont : Continuous φ :=
      continuous_const.add (hρ_cont.smul continuous_subtype_val)
    rw [← hφ_surj, ← Set.image_univ]
    exact isConnected_univ.image φ hφ_cont.continuousOn
  exact ⟨hE_cpt, hE_conv, hint_ne, hM_cpt, hreg, hfrontier, hnonempty, hconn⟩

/-- Every value strictly above `criticalSup f` is a regular value of `f`. -/
theorem isRegularValue_of_criticalSup_lt {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    (hc : criticalSup f < (c : EReal)) :
    TauCeti.IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) f c := by
  rw [TauCeti.isRegularValue_iff]
  intro x hx
  rw [TauCeti.isRegularPoint_iff_surjective_fderiv]
  have hnot : x ∉ criticalSet f := notMem_criticalSet_of_criticalSup_lt hc hx
  have hfd_ne : fderiv ℝ f x ≠ 0 := by rwa [mem_criticalSet_iff_fderiv] at hnot
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp hfd_ne
  intro r
  refine ⟨(r / fderiv ℝ f x v) • v, ?_⟩
  simp [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]

/-- The regular level `f⁻¹(c)` in `cor:high-level-consequences` (applicable whenever
`criticalSup f < c`; finiteness of `criticalSup f` and `hMax f` is ensured by boundedness of
`hessPosCompl f` together with norm-coercivity) is an `(n - 1)`-dimensional `C²` manifold with
respect to `TauCeti.regularLevelChartedSpace`. -/
theorem isManifold_regularLevel_of_highLevel {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) {c : ℝ} (hc : criticalSup f < (c : EReal)) :
    let hreg := isRegularValue_of_criticalSup_lt hc
    let hfm : ∀ x, f x = c →
        ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) 2 f x :=
      fun _ _ ↦ hf.contDiffAt.contMDiffAt
    let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - Module.finrank ℝ ℝ = n - 1 := by
      rw [finrank_euclideanSpace_fin, Module.finrank_self]
    let _ := TauCeti.regularLevelChartedSpace (fun x hx ↦ (hfm x hx).of_le (by norm_num)) hreg hn
    IsManifold 𝓘(ℝ, Fin (n - 1) → ℝ) 2 {x : EuclideanSpace ℝ (Fin n) // f x = c} := by
  have hreg := isRegularValue_of_criticalSup_lt hc
  have hfm : ∀ x, f x = c → ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) 2 f x :=
    fun _ _ ↦ hf.contDiffAt.contMDiffAt
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - Module.finrank ℝ ℝ = n - 1 := by
    rw [finrank_euclideanSpace_fin, Module.finrank_self]
  exact TauCeti.isManifold_regularLevel (by norm_num : (1 : ℕ∞ω) ≤ 2) hfm hreg hn

/-- The inclusion `{x : ℝⁿ // f x = c} → ℝⁿ` in `cor:high-level-consequences` is a `C²` smooth
embedding with respect to `TauCeti.regularLevelChartedSpace`. -/
theorem isSmoothEmbedding_regularLevel_of_highLevel {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) {c : ℝ} (hc : criticalSup f < (c : EReal)) :
    let hreg := isRegularValue_of_criticalSup_lt hc
    let hfm : ∀ x, f x = c →
        ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) 2 f x :=
      fun _ _ ↦ hf.contDiffAt.contMDiffAt
    let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - Module.finrank ℝ ℝ = n - 1 := by
      rw [finrank_euclideanSpace_fin, Module.finrank_self]
    let _ := TauCeti.regularLevelChartedSpace (fun x hx ↦ (hfm x hx).of_le (by norm_num)) hreg hn
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 2
      (Subtype.val : {x : EuclideanSpace ℝ (Fin n) // f x = c} → EuclideanSpace ℝ (Fin n)) := by
  have hreg := isRegularValue_of_criticalSup_lt hc
  have hfm : ∀ x, f x = c → ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) 2 f x :=
    fun _ _ ↦ hf.contDiffAt.contMDiffAt
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - Module.finrank ℝ ℝ = n - 1 := by
    rw [finrank_euclideanSpace_fin, Module.finrank_self]
  exact TauCeti.isSmoothEmbedding_coe_regularLevel (by norm_num : (1 : ℕ∞ω) ≤ 2) hfm hreg hn

end HighLevelCriterion

end Papers.arxiv_2606_00316

end
