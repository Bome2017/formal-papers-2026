module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Baris Basaran, "A Calculus of
   Apartness over Separoids: Effective Convex Representation, Stratified Conservativity, and the
   Complexity of Entailment", arXiv:2606.12676, https://arxiv.org/abs/2606.12676. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12676.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Order.Compact

/-!
# Strict Separation, Margins, Three Laws, and Distance Functions

This module formalizes the convex-geometric and distance-function foundations of
Sections 2 and 4.2 of Alpay and Basaran (`arXiv:2606.12676`):

## Main results

* `strict_separation_with_margin` and `strict_separation_quantified` (Lemma 2.3,
  `lem:separation`): equivalence of disjointness, positive margin, and strict hyperplane
  separation for compact convex sets, with quantified witness `‖u‖ = μ(K, L)` and
  `ε = μ(K, L)^2 / 2`.
* `Scene.toApartnessSeparoid` (Proposition 2.4, `prop:threelaws`): every scene induces an
  apartness separoid satisfying `(A1)`–`(A3)`.
* `additivity_counterexample` (Remark 2.5, `rem:proximity`) and `runningScene` (Example 2.6,
  `ex:running`).
* `convexOn_infDist`, `lipschitzWith_infDist`, `le_infDist_of_lipschitzWith_one`,
  `infDist_anti_of_subset`, `margin_eq_isLeast_infDist_add`, `sublevel_infDist_eq_add_closedBall`
  (Lemma 4.10, `lem:distance`).
* `Scene.apart_iff_margin_pos`, `Scene.margin_swap`, `Scene.margin_anti_dominates`,
  `Scene.margin_emptyLeft` (Lemma 4.12, `lem:threshold`).
-/

public section

namespace Papers.arxiv_2606_12676

open scoped ENNReal InnerProductSpace Pointwise

/-! ### Closest pairs and margin realization -/

/-- For nonempty compact sets `K, L ⊆ ℝ^d`, the margin `μ(K, L)` is attained by a closest pair
`(p, q) ∈ K × L`. -/
theorem exists_closest_pair {d : ℕ} {K L : Set (EuclideanSpace ℝ (Fin d))}
    (hKc : IsCompact K) (hKne : K.Nonempty) (hLc : IsCompact L) (hLne : L.Nonempty) :
    ∃ p ∈ K, ∃ q ∈ L,
      (∀ x ∈ K, ∀ y ∈ L, dist p q ≤ dist x y) ∧
      margin K L = ENNReal.ofReal (dist p q) := by
  obtain ⟨p, hp, hminK⟩ :=
    hKc.exists_isMinOn hKne (Metric.continuous_infDist_pt L).continuousOn
  obtain ⟨q, hq, hdq⟩ := hLc.exists_infDist_eq_dist hLne p
  have hmin : ∀ x ∈ K, ∀ y ∈ L, dist p q ≤ dist x y := fun x hx y hy ↦ by
    calc dist p q = Metric.infDist p L := hdq.symm
      _ ≤ Metric.infDist x L := hminK hx
      _ ≤ dist x y := Metric.infDist_le_dist_of_mem hy
  refine ⟨p, hp, q, hq, hmin, ?_⟩
  apply le_antisymm
  · calc margin K L ≤ edist p q := margin_le_edist hp hq
      _ = ENNReal.ofReal (dist p q) := edist_dist p q
  · rw [le_margin_iff]
    intro x hx y hy
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (hmin x hx y hy)

theorem margin_ne_top_of_nonempty {d : ℕ} {K L : Set (EuclideanSpace ℝ (Fin d))}
    (hKne : K.Nonempty) (hLne : L.Nonempty) : margin K L ≠ ⊤ := by
  obtain ⟨x, hx⟩ := hKne
  obtain ⟨y, hy⟩ := hLne
  exact ne_top_of_le_ne_top (edist_ne_top x y) (margin_le_edist hx hy)

theorem margin_toReal_le_dist {d : ℕ} {K L : Set (EuclideanSpace ℝ (Fin d))}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ K) (hy : y ∈ L) :
    (margin K L).toReal ≤ dist x y := by
  have h := margin_le_edist hx hy
  rw [edist_dist] at h
  exact (ENNReal.toReal_le_toReal (margin_ne_top_of_nonempty ⟨x, hx⟩ ⟨y, hy⟩)
    ENNReal.ofReal_ne_top).mpr h |>.trans_eq (ENNReal.toReal_ofReal dist_nonneg)

/-! ### Lemma 2.3: Strict separation with margin (`lem:separation`) -/

/-- Variational inequality at a closest pair `(p, q) ∈ K × L` of convex sets: for every `x ∈ K`,
`⟪q - p, x - p⟫_ℝ ≤ 0`. -/
private theorem inner_le_zero_of_closest {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : Convex ℝ K) {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ K)
    (hmin : ∀ x ∈ K, dist p q ≤ dist x q) :
    ∀ x ∈ K, ⟪q - p, x - p⟫_ℝ ≤ 0 := by
  intro x hx
  by_contra hlt
  push Not at hlt
  set s := ⟪q - p, x - p⟫_ℝ
  set t : ℝ := min 1 (s / (‖x - p‖ ^ 2 + 1))
  have hden : 0 < ‖x - p‖ ^ 2 + 1 := by positivity
  have htpos : 0 < t := lt_min zero_lt_one (div_pos hlt hden)
  have htle1 : t ≤ 1 := min_le_left _ _
  have hts : t * (‖x - p‖ ^ 2 + 1) ≤ s := by
    calc t * (‖x - p‖ ^ 2 + 1)
        ≤ (s / (‖x - p‖ ^ 2 + 1)) * (‖x - p‖ ^ 2 + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hden.le
      _ = s := div_mul_cancel₀ s hden.ne'
  have hpt_mem : (1 - t) • p + t • x ∈ K := hK hp hx (sub_nonneg.mpr htle1) htpos.le (by ring)
  have hpt_eq : (1 - t) • p + t • x - q = (p - q) + t • (x - p) := by
    module
  have hsq : ‖p - q‖ ^ 2 ≤ ‖(1 - t) • p + t • x - q‖ ^ 2 := by
    have hd := hmin _ hpt_mem
    rw [dist_eq_norm, dist_eq_norm] at hd
    exact pow_le_pow_left₀ (norm_nonneg _) hd 2
  rw [hpt_eq, norm_add_sq_real, norm_smul, Real.norm_of_nonneg htpos.le,
    real_inner_smul_right] at hsq
  have hqp : ⟪p - q, x - p⟫_ℝ = -s := by
    have : p - q = -(q - p) := by abel
    rw [this, inner_neg_left]
  rw [hqp] at hsq
  have hquad : 0 ≤ t * (t * ‖x - p‖ ^ 2 - 2 * s) := by
    nlinarith [sq_nonneg t]
  have hbr : 0 ≤ t * ‖x - p‖ ^ 2 - 2 * s :=
    nonneg_of_mul_nonneg_right hquad htpos
  have hstrict : t * ‖x - p‖ ^ 2 < 2 * s := by
    have : t * ‖x - p‖ ^ 2 ≤ t * (‖x - p‖ ^ 2 + 1) := by nlinarith
    linarith
  linarith

/-- **Lemma 2.3 (quantified witness)**: if compact convex sets `K, L ⊆ ℝ^d` are nonempty and
disjoint, then there exist `u ∈ ℝ^d` and `c ∈ ℝ` with `‖u‖ = μ(K, L)` and margin
`ε = μ(K, L)^2 / 2 > 0` strictly separating `K` and `L`. -/
theorem strict_separation_quantified {d : ℕ} {K L : Set (EuclideanSpace ℝ (Fin d))}
    (hKc : IsCompact K) (hKcv : Convex ℝ K) (hKne : K.Nonempty)
    (hLc : IsCompact L) (hLcv : Convex ℝ L) (hLne : L.Nonempty)
    (hdisj : Disjoint K L) :
    ∃ (u : EuclideanSpace ℝ (Fin d)) (c : ℝ),
      ‖u‖ = (margin K L).toReal ∧
      0 < (margin K L).toReal ∧
      (∀ x ∈ K, ⟪u, x⟫_ℝ ≤ c - (margin K L).toReal ^ 2 / 2) ∧
      (∀ y ∈ L, c + (margin K L).toReal ^ 2 / 2 ≤ ⟪u, y⟫_ℝ) := by
  obtain ⟨p, hp, q, hq, hmin, hmarg⟩ := exists_closest_pair hKc hKne hLc hLne
  have hne : p ≠ q := fun heq ↦ Set.disjoint_left.mp hdisj hp (heq ▸ hq)
  have hδpos : 0 < dist p q := dist_pos.mpr hne
  have htoReal : (margin K L).toReal = dist p q := by
    rw [hmarg, ENNReal.toReal_ofReal dist_nonneg]
  refine ⟨q - p, ⟪q - p, (1 / 2 : ℝ) • (p + q)⟫_ℝ, ?_, ?_, ?_, ?_⟩
  · rw [htoReal, dist_eq_norm, norm_sub_rev]
  · rw [htoReal]; exact hδpos
  · intro x hx
    have hK := inner_le_zero_of_closest hKcv hp (fun z hz ↦ hmin z hz q hq) x hx
    rw [inner_sub_right] at hK
    have hdiff : ⟪q - p, (1 / 2 : ℝ) • (p + q)⟫_ℝ - ⟪q - p, p⟫_ℝ = ‖q - p‖ ^ 2 / 2 := by
      rw [real_inner_smul_right, inner_add_right, ← real_inner_self_eq_norm_sq,
        inner_sub_right]
      ring
    rw [htoReal, dist_eq_norm, norm_sub_rev]
    linarith
  · intro y hy
    have hL := inner_le_zero_of_closest hLcv hq
      (fun z hz ↦ by rw [dist_comm q p, dist_comm z p]; exact hmin p hp z hz) y hy
    have hL' : ⟪q - p, q⟫_ℝ ≤ ⟪q - p, y⟫_ℝ := by
      have : p - q = -(q - p) := by abel
      rw [this, inner_neg_left, inner_sub_right] at hL
      linarith
    have hdiff : ⟪q - p, q⟫_ℝ - ⟪q - p, (1 / 2 : ℝ) • (p + q)⟫_ℝ = ‖q - p‖ ^ 2 / 2 := by
      rw [real_inner_smul_right, inner_add_right, ← real_inner_self_eq_norm_sq,
        inner_sub_right]
      ring
    rw [htoReal, dist_eq_norm, norm_sub_rev]
    linarith

/-- **Lemma 2.3 (Strict separation, with margin, `lem:separation`)**: for compact convex sets
`K, L ⊆ ℝ^d`, disjointness, positive margin, and strict hyperplane separation are equivalent. -/
theorem strict_separation_with_margin {d : ℕ} {K L : Set (EuclideanSpace ℝ (Fin d))}
    (hKc : IsCompact K) (hKcv : Convex ℝ K) (hLc : IsCompact L) (hLcv : Convex ℝ L) :
    (Disjoint K L ↔ 0 < margin K L) ∧
    (Disjoint K L ↔ ∃ (u : EuclideanSpace ℝ (Fin d)) (c ε : ℝ),
      0 < ε ∧ (∀ x ∈ K, ⟪u, x⟫_ℝ ≤ c - ε) ∧ (∀ y ∈ L, c + ε ≤ ⟪u, y⟫_ℝ)) := by
  have h1 : Disjoint K L ↔ 0 < margin K L := by
    constructor
    · intro hdisj
      by_cases hKne : K.Nonempty
      · by_cases hLne : L.Nonempty
        · obtain ⟨p, hp, q, hq, _, hmarg⟩ := exists_closest_pair hKc hKne hLc hLne
          have hne : p ≠ q := fun heq ↦ Set.disjoint_left.mp hdisj hp (heq ▸ hq)
          rw [hmarg]
          exact ENNReal.ofReal_pos.mpr (dist_pos.mpr hne)
        · rw [Set.not_nonempty_iff_eq_empty.mp hLne, margin_empty_right]
          exact ENNReal.zero_lt_top
      · rw [Set.not_nonempty_iff_eq_empty.mp hKne, margin_empty_left]
        exact ENNReal.zero_lt_top
    · intro hpos
      rw [Set.disjoint_left]
      intro x hxK hxL
      have hle : margin K L ≤ edist x x := margin_le_edist hxK hxL
      simp only [edist_self, nonpos_iff_eq_zero] at hle
      exact hpos.ne' hle
  have h2 : Disjoint K L ↔ ∃ (u : EuclideanSpace ℝ (Fin d)) (c ε : ℝ),
      0 < ε ∧ (∀ x ∈ K, ⟪u, x⟫_ℝ ≤ c - ε) ∧ (∀ y ∈ L, c + ε ≤ ⟪u, y⟫_ℝ) := by
    constructor
    · intro hdisj
      by_cases hKne : K.Nonempty
      · by_cases hLne : L.Nonempty
        · obtain ⟨u, c, _, hδ, hKu, hLu⟩ :=
            strict_separation_quantified hKc hKcv hKne hLc hLcv hLne hdisj
          exact ⟨u, c, (margin K L).toReal ^ 2 / 2, by positivity, hKu, hLu⟩
        · rw [Set.not_nonempty_iff_eq_empty.mp hLne]
          exact ⟨0, 1, 1 / 2, by norm_num, fun x _ ↦ by simp; norm_num, fun _ hy ↦ hy.elim⟩
      · rw [Set.not_nonempty_iff_eq_empty.mp hKne]
        exact ⟨0, -1, 1 / 2, by norm_num, fun _ hx ↦ hx.elim, fun y _ ↦ by simp; norm_num⟩
    · rintro ⟨u, c, ε, hε, hKu, hLu⟩
      rw [Set.disjoint_left]
      intro x hxK hxL
      linarith [hKu x hxK, hLu x hxL]
  exact ⟨h1, h2⟩

/-! ### Proposition 2.4: The three laws (`prop:threelaws`) -/

/-- **Proposition 2.4 (The three laws, `prop:threelaws`)**: every Euclidean scene induces an
apartness separoid satisfying `(A1)`–`(A3)`. -/
def Scene.toApartnessSeparoid {E : Type*} {d : ℕ} (C : Scene E d) : ApartnessSeparoid E where
  apartSet := {p | C.Apart p}
  symm p h := (C.apart_iff_disjoint p.swap).mpr ((C.apart_iff_disjoint p).mp h).symm
  subsumption {p q} hq hpq :=
    (C.apart_iff_disjoint p).mpr
      (((C.apart_iff_disjoint q).mp hq).mono
        (C.hull_mono (DisjointPair.dominates_left hpq))
        (C.hull_mono (DisjointPair.dominates_right hpq)))
  vacuous_left B := (C.apart_iff_disjoint _).mpr (by simp)

theorem Scene.toApartnessSeparoid_apart {E : Type*} {d : ℕ} (C : Scene E d)
    (p : DisjointPair E) : C.toApartnessSeparoid.apart p ↔ C.Apart p := by rfl

theorem Scene.realizes_toApartnessSeparoid {E : Type*} {d : ℕ} (C : Scene E d) :
    C.Realizes C.toApartnessSeparoid :=
  (C.realizes_iff C.toApartnessSeparoid).mpr fun p ↦ (C.toApartnessSeparoid_apart p).symm

/-- Every separoid consequence is a geometric consequence (`⊨_sep ⊆ ⊨_geo`). -/
theorem entailsSep_imp_entailsGeo {E : Type*} {Γ : Set (Formula E)} {φ : Formula E}
    (h : EntailsSep Γ φ) : EntailsGeo Γ φ :=
  entailsGeo_iff.mpr fun _ C hΓ ↦ by
    have hmodels : ∀ ψ : Formula E, C.toApartnessSeparoid.Models ψ ↔ C.Models ψ := fun ψ ↦ by
      rw [ApartnessSeparoid.models_iff, Scene.models_iff]
      rfl
    exact (hmodels φ).mp (entailsSep_iff.mp h C.toApartnessSeparoid fun γ hγ ↦
      (hmodels γ).mpr (hΓ γ hγ))

/-! ### Lemma 4.10: Distance functions (`lem:distance`) -/

/-- **Lemma 4.10(i) (convexity)**: for nonempty compact convex `K ⊆ ℝ^d`, `x ↦ dist(x, K)` is
convex on `ℝ^d`. -/
theorem convexOn_infDist {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKc : IsCompact K) (hKcv : Convex ℝ K) (hKne : K.Nonempty) :
    ConvexOn ℝ Set.univ (fun x ↦ Metric.infDist x K) := by
  refine ⟨convex_univ, fun x₀ _ x₁ _ a b ha hb hab ↦ ?_⟩
  obtain ⟨y₀, hy₀, hd₀⟩ := hKc.exists_infDist_eq_dist hKne x₀
  obtain ⟨y₁, hy₁, hd₁⟩ := hKc.exists_infDist_eq_dist hKne x₁
  have hy_mem : a • y₀ + b • y₁ ∈ K := hKcv hy₀ hy₁ ha hb hab
  calc Metric.infDist (a • x₀ + b • x₁) K
      ≤ dist (a • x₀ + b • x₁) (a • y₀ + b • y₁) := Metric.infDist_le_dist_of_mem hy_mem
    _ = ‖a • (x₀ - y₀) + b • (x₁ - y₁)‖ := by
        rw [dist_eq_norm]
        congr 1
        module
    _ ≤ ‖a • (x₀ - y₀)‖ + ‖b • (x₁ - y₁)‖ := norm_add_le _ _
    _ = a * ‖x₀ - y₀‖ + b * ‖x₁ - y₁‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ = a * Metric.infDist x₀ K + b * Metric.infDist x₁ K := by
        rw [hd₀, hd₁, dist_eq_norm, dist_eq_norm]

/-- **Lemma 4.10(i) (1-Lipschitz)**: `x ↦ dist(x, K)` is 1-Lipschitz. -/
theorem lipschitzWith_infDist {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) :
    LipschitzWith 1 (fun x ↦ Metric.infDist x K) :=
  Metric.lipschitz_infDist_pt K

/-- **Lemma 4.10(i) (maximality)**: `x ↦ dist(x, K)` is the pointwise largest 1-Lipschitz function
vanishing on `K`. -/
theorem le_infDist_of_lipschitzWith_one {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKc : IsCompact K) (hKne : K.Nonempty)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : LipschitzWith 1 u) (hzero : ∀ y ∈ K, u y = 0) :
    ∀ x, u x ≤ Metric.infDist x K := by
  intro x
  obtain ⟨y, hy, hd⟩ := hKc.exists_infDist_eq_dist hKne x
  have hlip := hu.dist_le_mul x y
  rw [NNReal.coe_one, one_mul, Real.dist_eq, hzero y hy, sub_zero] at hlip
  rw [hd]
  exact (le_abs_self (u x)).trans hlip

/-- **Lemma 4.10(ii) (monotonicity under inclusion)**: if `K ⊆ K'` and `K` is nonempty, then
`d_{K'} ≤ d_K` pointwise. -/
theorem infDist_anti_of_subset {d : ℕ} {K K' : Set (EuclideanSpace ℝ (Fin d))}
    (hKne : K.Nonempty) (hsub : K ⊆ K') (x : EuclideanSpace ℝ (Fin d)) :
    Metric.infDist x K' ≤ Metric.infDist x K :=
  Metric.infDist_le_infDist_of_subset hsub hKne

/-- **Lemma 4.10(iii) (minimum formula for the margin)**: for nonempty compact convex `K, L ⊆ ℝ^d`,
`μ(K, L) = min_{x ∈ ℝ^d} (d_K(x) + d_L(x))`. -/
theorem margin_eq_isLeast_infDist_add {d : ℕ} {K L : Set (EuclideanSpace ℝ (Fin d))}
    (hKc : IsCompact K) (hKne : K.Nonempty) (hLc : IsCompact L) (hLne : L.Nonempty) :
    IsLeast (Set.range (fun x : EuclideanSpace ℝ (Fin d) ↦
      Metric.infDist x K + Metric.infDist x L)) (margin K L).toReal := by
  obtain ⟨p, hp, q, hq, hmin, hmarg⟩ := exists_closest_pair hKc hKne hLc hLne
  have htoReal : (margin K L).toReal = dist p q := by
    rw [hmarg, ENNReal.toReal_ofReal dist_nonneg]
  rw [htoReal]
  constructor
  · refine ⟨(1 / 2 : ℝ) • (p + q), ?_⟩
    set m := (1 / 2 : ℝ) • (p + q)
    have hmp : dist m p = dist p q / 2 := by
      rw [dist_eq_norm, dist_eq_norm]
      have : m - p = (1 / 2 : ℝ) • (q - p) := by dsimp [m]; module
      rw [this, norm_smul, Real.norm_of_nonneg (by norm_num), norm_sub_rev]
      ring
    have hmq : dist m q = dist p q / 2 := by
      rw [dist_eq_norm, dist_eq_norm]
      have : m - q = (1 / 2 : ℝ) • (p - q) := by dsimp [m]; module
      rw [this, norm_smul, Real.norm_of_nonneg (by norm_num)]
      ring
    have hle : Metric.infDist m K + Metric.infDist m L ≤ dist p q := by
      calc Metric.infDist m K + Metric.infDist m L
          ≤ dist m p + dist m q :=
            add_le_add (Metric.infDist_le_dist_of_mem hp) (Metric.infDist_le_dist_of_mem hq)
        _ = dist p q := by rw [hmp, hmq]; ring
    have hge : dist p q ≤ Metric.infDist m K + Metric.infDist m L := by
      obtain ⟨p', hp', hdK⟩ := hKc.exists_infDist_eq_dist hKne m
      obtain ⟨q', hq', hdL⟩ := hLc.exists_infDist_eq_dist hLne m
      rw [hdK, hdL, dist_comm m p']
      exact (hmin p' hp' q' hq').trans (dist_triangle p' m q')
    exact le_antisymm hle hge
  · rintro _ ⟨x, rfl⟩
    dsimp only
    obtain ⟨p', hp', hdK⟩ := hKc.exists_infDist_eq_dist hKne x
    obtain ⟨q', hq', hdL⟩ := hLc.exists_infDist_eq_dist hLne x
    rw [hdK, hdL, dist_comm x p']
    exact (hmin p' hp' q' hq').trans (dist_triangle p' x q')

/-- **Lemma 4.10(iv) (sublevel sets and outer parallel bodies)**: for nonempty compact `K ⊆ ℝ^d`
and `r ≥ 0`, `{x | d_K(x) ≤ r} = K + r · B^d`. -/
theorem sublevel_infDist_eq_add_closedBall {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKc : IsCompact K) (hKne : K.Nonempty) {r : ℝ} (hr : 0 ≤ r) :
    {x | Metric.infDist x K ≤ r} = K + r • Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  have hball : r • Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 = Metric.closedBall 0 r := by
    ext z
    simp only [Set.mem_smul_set, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨b, hb, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg hr]
      nlinarith
    · intro hz
      by_cases hr0 : r = 0
      · subst hr0
        have hz0 : z = 0 := norm_le_zero_iff.mp hz
        exact ⟨0, by simp, by simp [hz0]⟩
      · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
        refine ⟨r⁻¹ • z, ?_, smul_inv_smul₀ hr0 z⟩
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr)]
        exact (inv_mul_le_iff₀ hrpos).mpr (by simpa using hz)
  rw [hball]
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_add, Metric.mem_closedBall, dist_zero_right]
  constructor
  · intro hx
    obtain ⟨y, hy, hd⟩ := hKc.exists_infDist_eq_dist hKne x
    refine ⟨y, hy, x - y, ?_, by abel⟩
    rw [← dist_eq_norm, ← hd]
    exact hx
  · rintro ⟨y, hy, z, hz, rfl⟩
    calc Metric.infDist (y + z) K
        ≤ dist (y + z) y := Metric.infDist_le_dist_of_mem hy
      _ = ‖z‖ := by rw [dist_eq_norm, add_sub_cancel_left]
      _ ≤ r := hz

/-! ### Lemma 4.12: The three laws as thresholded monotonicity (`lem:threshold`) -/

/-- **Lemma 4.12(i)**: `A ‡_𝒞 B ↔ μ_𝒞(A, B) > 0`. -/
theorem Scene.apart_iff_margin_pos {E : Type*} {d : ℕ} (C : Scene E d) (p : DisjointPair E) :
    C.Apart p ↔ 0 < C.margin p := by
  rw [C.apart_iff_disjoint, C.margin_eq]
  exact (strict_separation_with_margin (C.hull_compact p.left) (C.hull_convex p.left)
    (C.hull_compact p.right) (C.hull_convex p.right)).1

/-- **Lemma 4.12(ii)**: `μ_𝒞(A, B) = μ_𝒞(B, A)`. -/
theorem Scene.margin_swap {E : Type*} {d : ℕ} (C : Scene E d) (p : DisjointPair E) :
    C.margin p.swap = C.margin p := by
  rw [C.margin_eq, C.margin_eq, DisjointPair.swap_left, DisjointPair.swap_right]
  exact margin_comm (C.hull p.right) (C.hull p.left)

/-- **Lemma 4.12(iii)**: `(A', B') ⊑ (A, B) → μ_𝒞(A', B') ≥ μ_𝒞(A, B)`. -/
theorem Scene.margin_anti_dominates {E : Type*} {d : ℕ} (C : Scene E d)
    {p q : DisjointPair E} (hpq : p.dominates q) :
    C.margin q ≤ C.margin p := by
  rw [C.margin_eq, C.margin_eq]
  exact margin_anti (C.hull_mono (DisjointPair.dominates_left hpq))
    (C.hull_mono (DisjointPair.dominates_right hpq))

/-- **Lemma 4.12(iv)**: `μ_𝒞(∅, B) = +∞`. -/
theorem Scene.margin_emptyLeft {E : Type*} {d : ℕ} (C : Scene E d) (B : Finset E) :
    C.margin (DisjointPair.emptyLeft B) = ⊤ := by
  rw [C.margin_eq, DisjointPair.emptyLeft_left, C.hull_empty, margin_empty_left]

/-! ### Remark 2.5 and Example 2.6: Concrete geometric witnesses -/

/-- **Remark 2.5 (Against additivity, `rem:proximity`)**: in `ℝ^1` with `C_0 = {0}`, `C_1 = {1}`,
`C_2 = {2}`, we have `{1} ‡ {0}` and `{1} ‡ {2}`, yet `{1} ≬ {0, 2}`. -/
theorem additivity_counterexample :
    ∃ C : Scene (Fin 3) 1,
      C.Apart ⟨{1}, {0}, by decide⟩ ∧
      C.Apart ⟨{1}, {2}, by decide⟩ ∧
      C.Cross ⟨{1}, {0, 2}, by decide⟩ := by
  let pt : Fin 3 → EuclideanSpace ℝ (Fin 1) := fun i ↦
    (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ (i : ℝ))
  let C : Scene (Fin 3) 1 :=
    { body := fun i ↦ {pt i}
      nonempty := fun i ↦ Set.singleton_nonempty _
      compact := fun i ↦ isCompact_singleton
      convex := fun i ↦ convex_singleton _ }
  refine ⟨C, ?_, ?_, ?_⟩
  · rw [C.apart_iff_disjoint, Scene.hull_singleton, Scene.hull_singleton, Set.disjoint_singleton]
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    norm_num [pt] at h0
  · rw [C.apart_iff_disjoint, Scene.hull_singleton, Scene.hull_singleton, Set.disjoint_singleton]
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    norm_num [pt] at h0
  · rw [Scene.cross_iff_inter_nonempty]
    refine ⟨pt 1, ?_, ?_⟩
    · exact C.subset_hull (by simp : (1 : Fin 3) ∈ ({1} : Finset (Fin 3))) rfl
    · have h0 : pt 0 ∈ C.hull {0, 2} :=
        C.subset_hull (by simp : (0 : Fin 3) ∈ ({0, 2} : Finset (Fin 3))) rfl
      have h2 : pt 2 ∈ C.hull {0, 2} :=
        C.subset_hull (by simp : (2 : Fin 3) ∈ ({0, 2} : Finset (Fin 3))) rfl
      have hmid : (1 / 2 : ℝ) • pt 0 + (1 / 2 : ℝ) • pt 2 = pt 1 := by
        ext j
        fin_cases j
        simp [pt]
      rw [← hmid]
      exact C.hull_convex {0, 2} h0 h2 (by norm_num) (by norm_num) (by norm_num)

/-- **Example 2.6 (A running scene, `ex:running`)**: the three rectangles in `ℝ^2`,
`C_a = [0, 1] × [0, 1]` (`0`), `C_b = [4, 5] × [0, 1]` (`1`), and
`C_c = [-1, -1/4] × [0, 1]` (`2`). -/
def runningScene : Scene (Fin 3) 2 where
  body
    | ⟨0, _⟩ => {x | x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc 0 1}
    | ⟨1, _⟩ => {x | x 0 ∈ Set.Icc 4 5 ∧ x 1 ∈ Set.Icc 0 1}
    | ⟨2, _⟩ => {x | x 0 ∈ Set.Icc (-1) (-(1 / 4 : ℝ)) ∧ x 1 ∈ Set.Icc 0 1}
  nonempty := by
    intro e
    fin_cases e
    · refine ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0], by norm_num⟩
    · refine ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![4, 0], by norm_num⟩
    · refine ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, 0], by norm_num⟩
  compact := by
    intro e
    have hbox : ∀ a b c d : ℝ,
        IsCompact {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc a b ∧ x 1 ∈ Set.Icc c d} := by
      intro a b c d
      have heq : {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc a b ∧ x 1 ∈ Set.Icc c d} =
          (EuclideanSpace.equiv (Fin 2) ℝ).symm ''
            Set.pi Set.univ (fun i : Fin 2 ↦ if i = 0 then Set.Icc a b else Set.Icc c d) := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_const]
        constructor
        · intro ⟨h0, h1⟩
          refine ⟨x.ofLp, fun i ↦ by fin_cases i <;> simpa, by rfl⟩
        · rintro ⟨y, hy, rfl⟩
          exact ⟨by simpa using hy 0, by simpa using hy 1⟩
      rw [heq]
      refine (isCompact_univ_pi fun i ↦ ?_).image
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous
      split_ifs <;> exact isCompact_Icc
    fin_cases e <;> exact hbox _ _ _ _
  convex := by
    intro e
    have hconv : ∀ a b c d : ℝ,
        Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc a b ∧ x 1 ∈ Set.Icc c d} := by
      intro a b c d x hx y hy s t hs ht hst
      simp only [Set.mem_ofPred_eq, Set.mem_Icc] at hx hy ⊢
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        calc a = (s + t) * a := by rw [hst, one_mul]
          _ = s * a + t * a := add_mul s t a
          _ ≤ s * x.ofLp 0 + t * y.ofLp 0 :=
            add_le_add (mul_le_mul_of_nonneg_left hx.1.1 hs) (mul_le_mul_of_nonneg_left hy.1.1 ht)
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        calc s * x.ofLp 0 + t * y.ofLp 0
            ≤ s * b + t * b :=
              add_le_add (mul_le_mul_of_nonneg_left hx.1.2 hs) (mul_le_mul_of_nonneg_left hy.1.2 ht)
          _ = (s + t) * b := (add_mul s t b).symm
          _ = b := by rw [hst, one_mul]
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        calc c = (s + t) * c := by rw [hst, one_mul]
          _ = s * c + t * c := add_mul s t c
          _ ≤ s * x.ofLp 1 + t * y.ofLp 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hx.2.1 hs) (mul_le_mul_of_nonneg_left hy.2.1 ht)
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        calc s * x.ofLp 1 + t * y.ofLp 1
            ≤ s * d + t * d :=
              add_le_add (mul_le_mul_of_nonneg_left hx.2.2 hs) (mul_le_mul_of_nonneg_left hy.2.2 ht)
          _ = (s + t) * d := (add_mul s t d).symm
          _ = d := by rw [hst, one_mul]
    fin_cases e <;> exact hconv _ _ _ _

/-- Verification of the apartness and crossing relations in Example 2.6 (`ex:running`):
`{b} ‡ {a, c}`, `{c} ‡ {a, b}`, and `{a} ≬ {b, c}`. -/
theorem runningScene_relations :
    runningScene.Apart ⟨{1}, {0, 2}, by decide⟩ ∧
    runningScene.Apart ⟨{2}, {0, 1}, by decide⟩ ∧
    runningScene.Cross ⟨{0}, {1, 2}, by decide⟩ := by
  have hsep : ∀ {A B : Finset (Fin 3)} (c : ℝ),
      (∀ e ∈ A, ∀ x ∈ runningScene.body e, c < x 0) →
      (∀ e ∈ B, ∀ x ∈ runningScene.body e, x 0 < c) →
      Disjoint (runningScene.hull A) (runningScene.hull B) := by
    intro A B c hA hB
    have hcvA : Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | c < x 0} := by
      intro x hx y hy s t hs ht hst
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      by_cases hs0 : s = 0
      · subst hs0
        have ht1 : t = 1 := by linarith
        simpa [ht1] using hy
      · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
        calc c = (s + t) * c := by rw [hst, one_mul]
          _ = s * c + t * c := add_mul s t c
          _ < s * x.ofLp 0 + t * y.ofLp 0 :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx hspos)
              (mul_le_mul_of_nonneg_left hy.le ht)
    have hcvB : Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | x 0 < c} := by
      intro x hx y hy s t hs ht hst
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      by_cases hs0 : s = 0
      · subst hs0
        have ht1 : t = 1 := by linarith
        simpa [ht1] using hy
      · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
        calc s * x.ofLp 0 + t * y.ofLp 0
            < s * c + t * c :=
              add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx hspos)
                (mul_le_mul_of_nonneg_left hy.le ht)
          _ = (s + t) * c := (add_mul s t c).symm
          _ = c := by rw [hst, one_mul]
    have hsubA : runningScene.hull A ⊆ {x | c < x 0} :=
      runningScene.hull_subset_of_convex (fun e he x hx ↦ hA e he x hx) hcvA
    have hsubB : runningScene.hull B ⊆ {x | x 0 < c} :=
      runningScene.hull_subset_of_convex (fun e he x hx ↦ hB e he x hx) hcvB
    rw [Set.disjoint_left]
    intro x hxA hxB
    have h1 : c < x 0 := hsubA hxA
    have h2 : x 0 < c := hsubB hxB
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [runningScene.apart_iff_disjoint]
    refine hsep (5 / 2 : ℝ) (fun e he x hx ↦ ?_) (fun e he x hx ↦ ?_)
    · fin_cases e
      · simp at he
      · dsimp [runningScene] at hx; linarith [hx.1.1]
      · simp at he
    · fin_cases e
      · dsimp [runningScene] at hx; linarith [hx.1.2]
      · simp at he
      · dsimp [runningScene] at hx; linarith [hx.1.2]
  · rw [runningScene.apart_iff_disjoint]
    refine (hsep (-(1 / 8 : ℝ)) (fun e he x hx ↦ ?_) (fun e he x hx ↦ ?_)).symm
    · fin_cases e
      · dsimp [runningScene] at hx; linarith [hx.1.1]
      · dsimp [runningScene] at hx; linarith [hx.1.1]
      · simp at he
    · fin_cases e
      · simp at he
      · simp at he
      · dsimp [runningScene] at hx; linarith [hx.1.2]
  · rw [Scene.cross_iff_inter_nonempty]
    let pa : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0]
    let pb : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![4, 0]
    let pc : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, 0]
    have hpa : pa ∈ runningScene.hull {0} :=
      runningScene.subset_hull (by simp : (0 : Fin 3) ∈ ({0} : Finset (Fin 3)))
        (by dsimp [runningScene, pa]; norm_num)
    have hpb : pb ∈ runningScene.hull {1, 2} :=
      runningScene.subset_hull (by simp : (1 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)))
        (by dsimp [runningScene, pb]; norm_num)
    have hpc : pc ∈ runningScene.hull {1, 2} :=
      runningScene.subset_hull (by simp : (2 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)))
        (by dsimp [runningScene, pc]; norm_num)
    have hcomb : (1 / 5 : ℝ) • pb + (4 / 5 : ℝ) • pc = pa := by
      ext i
      fin_cases i <;> simp [pa, pb, pc]
      norm_num
    refine ⟨pa, hpa, hcomb ▸ runningScene.hull_convex {1, 2} hpb hpc
      (by norm_num) (by norm_num) (by norm_num)⟩

attribute [nolint defsWithUnderscore]
  Scene.toApartnessSeparoid
  runningScene

end Papers.arxiv_2606_12676
