module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Meyer, "Finite convexification by
   Minkowski summation", arXiv:2610.26744, https://arxiv.org/abs/2610.26744. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_26744.Defs
public import Papers.arxiv_2610_26744.LowerDimensional
public import Papers.arxiv_2610_26744.CentroidCriterion
public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Geometry.Convex.Polytope.NormalCone

/-!
# Polyhedral Convexifiers and Strongly Isomorphic Polytopes

Formalization of Section 5 and Theorem 1.3 of Mark Meyer's paper
"Finite convexification by Minkowski summation" (`arXiv:2610.26744`):

- **Lemma 5.1 (`lemma_one_level_polytope`)**: For a nonempty convex polytope
  $P \subset \mathbb{R}^n$ and $u : \mathrm{Fin}\ j \to \mathbb{R}^n$, there exists
  $\varepsilon_0 > 0$ such that for all $0 < \varepsilon < \varepsilon_0$,
  $P_{w_\varepsilon} = P_{\mathbf{u}}$ where $w_\varepsilon = \sum_{i < j} \varepsilon^i u_i$.
  When $\mathbf{u} \in O_j$ with $j \ge 1$, $w_\varepsilon \ne 0$
  (`weightedSum_ne_zero_of_orthoFrame`).
- **Lemma 5.2 (`lemma_polytope_equivalence_simultaneous`)**: When $K$ and $\mathrm{conv}(A)$ are
  nonempty convex polytopes, every iterated face pair $(K_{\mathbf{u}}, A_{\mathbf{u}})$ for
  $\mathbf{u} \in O_j$ ($j \ge 1$) coincides with a single-direction face pair $(K_w, A_w)$ for
  some $w \in \mathbb{S}^{n-1}$.
- **Theorem 1.3 (`theorem_polygone_equivalence`)**: When $n \ge 2$, $K$ is a nonempty convex
  polytope with $\dim(K) \ge 1$, and $A$ is a nonempty compact set whose convex hull is a polytope,
  $c^{(K)}(A) < \infty \iff \sup_{u \in \mathbb{S}^{n-1}} \rho^{(K_u^*)}(A_u) < \infty$.
- **Corollary 5.3 (`corollary_strongly_isomorphic_polytopes`)**: Strongly isomorphic convex
  polytopes $K$ and $\mathrm{conv}(A)$ with nonempty interior have identical face direction
  subspaces (`vectorSpan_exposedSet_eq_of_isStronglyIsomorphic`) and satisfy
  $c^{(K)}(A) < \infty$.

## Main declarations

- `Papers.arxiv_2610_26744.lemma_one_level_polytope`
- `Papers.arxiv_2610_26744.weightedSum_ne_zero_of_orthoFrame`
- `Papers.arxiv_2610_26744.lemma_polytope_equivalence_simultaneous`
- `Papers.arxiv_2610_26744.theorem_polygone_equivalence`
- `Papers.arxiv_2610_26744.vectorSpan_exposedSet_eq_of_isStronglyIsomorphic`
- `Papers.arxiv_2610_26744.corollary_strongly_isomorphic_polytopes`

## Source correspondence

Compiled source:
`generalized_schneider_index/2_MEYER_generalized_index.tex`
(`arXiv:2610.26744`).

- Section 1, Theorem 1.3 (`\label{theorem:polygone_equivalence}`, lines 77–82, 585–600):
  `theorem_polygone_equivalence`.
- Section 5, Lemma 5.1 (`\label{lemma:one_level_polytope}`, lines 520–556):
  `lemma_one_level_polytope`, `weightedSum_ne_zero_of_orthoFrame`.
- Section 5, Lemma 5.2 (`\label{lemma:polytope_equivalence_simultaneous}`, lines 558–583):
  `lemma_polytope_equivalence_simultaneous`.
- Section 5, Corollary 5.3 (`\label{corollary:strongly_isomorphic_polytopes}`, lines 608–630):
  `vectorSpan_exposedSet_eq_of_isStronglyIsomorphic`, `corollary_strongly_isomorphic_polytopes`.

## Formalization Notes

None.
-/

public section

open Set Filter Topology Metric
open scoped Pointwise RealInnerProductSpace ENNReal

namespace Papers.arxiv_2610_26744

/-! ### 1. One-level reduction for polytopes -/

section OneLevelReduction

private lemma inner_lt_of_mem_exposedSet_of_not_mem {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_comp : IsCompact S)
    {v x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ exposedSet S v) (hyS : y ∈ S) (hy : y ∉ exposedSet S v) :
    ⟪y, v⟫ < ⟪x, v⟫ := by
  have hS_ne : S.Nonempty := ⟨y, hyS⟩
  rw [mem_exposedSet_iff hS_comp hS_ne] at hx hy
  refine lt_of_le_of_ne (hx.2 y hyS) fun heq ↦ hy ⟨hyS, fun z hz ↦ ?_⟩
  rw [heq]
  exact hx.2 z hz

private lemma exists_pos_forall_lt_finset {α : Type*} (s : Finset α)
    (P : α → ℝ → Prop)
    (h : ∀ a ∈ s, ∃ δ > 0, ∀ ε, 0 < ε → ε < δ → P a ε) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ a ∈ s, P a ε := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, fun _ _ _ _ ha ↦ by simp at ha⟩
  | insert a t _ ih =>
      obtain ⟨δa, hδa, ha⟩ := h a (Finset.mem_insert_self a t)
      obtain ⟨δt, hδt, ht⟩ := ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb)
      refine ⟨min δa δt, lt_min hδa hδt, fun ε hε0 hε b hb ↦ ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hbt
      · exact ha ε hε0 (hε.trans_le (min_le_left _ _))
      · exact ht ε hε0 (hε.trans_le (min_le_right _ _)) b hbt

private def takeDir {n j : ℕ} (u : Fin j → EuclideanSpace ℝ (Fin n))
    (r : ℕ) (hr : r ≤ j) : Fin r → EuclideanSpace ℝ (Fin n) :=
  fun i ↦ u (Fin.castLE hr i)

private lemma takeDir_self {n j : ℕ} (u : Fin j → EuclideanSpace ℝ (Fin n)) :
    takeDir u j le_rfl = u := by
  ext i; rfl

private lemma iteratedExposedSet_takeDir_succ {n j r : ℕ}
    (P : Set (EuclideanSpace ℝ (Fin n))) (u : Fin j → EuclideanSpace ℝ (Fin n))
    (hr : r + 1 ≤ j) :
    iteratedExposedSet P (takeDir u (r + 1) hr) =
      exposedSet (iteratedExposedSet P (takeDir u r (Nat.le_of_succ_le hr))) (u ⟨r, hr⟩) := by
  rw [iteratedExposedSet_succ]
  rfl

private lemma iteratedExposedSet_takeDir_congr {n j a b : ℕ} (hab : a = b)
    (P : Set (EuclideanSpace ℝ (Fin n))) (u : Fin j → EuclideanSpace ℝ (Fin n))
    (ha : a ≤ j) (hb : b ≤ j) :
    iteratedExposedSet P (takeDir u a ha) = iteratedExposedSet P (takeDir u b hb) := by
  subst hab
  rfl

private lemma isFace_iteratedExposedSet {n : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P) (hPne : P.Nonempty) :
    ∀ {r : ℕ} (v : Fin r → EuclideanSpace ℝ (Fin n)),
      Convex.IsFace P (iteratedExposedSet P v)
  | 0, _ => by
      rw [iteratedExposedSet_zero]
      exact Convex.isFace_self P
  | _ + 1, v => by
      have hF_prev := isFace_iteratedExposedSet hP hPne (Fin.init v)
      have hcomp := isCompact_iteratedExposedSet hP.isCompact hPne (Fin.init v)
      have hne := iteratedExposedSet_nonempty hP.isCompact hPne (Fin.init v)
      rw [iteratedExposedSet_succ, exposedSet_eq_supportFaceSet hcomp hne]
      exact hF_prev.trans hP (Convex.isFace_supportFaceSet _ _)

private lemma mem_iteratedExposedSet_takeDir_mono {n j : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin n))} (u : Fin j → EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} :
    ∀ {a b : ℕ} (ha : a ≤ j) (hb : b ≤ j), a ≤ b →
      x ∈ iteratedExposedSet P (takeDir u b hb) →
      x ∈ iteratedExposedSet P (takeDir u a ha) := by
  intro a b ha hb hab hxb
  induction b with
  | zero =>
      obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab
      exact hxb
  | succ k ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact hxb
      · rw [iteratedExposedSet_takeDir_succ] at hxb
        exact ih (Nat.le_of_succ_le hb) (Nat.lt_succ_iff.mp hlt) (exposedSet_subset _ _ hxb)

private lemma mem_iteratedExposedSet_takeDir_of_mem {n j : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin n))} (u : Fin j → EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ iteratedExposedSet P u)
    {r : ℕ} (hr : r ≤ j) :
    x ∈ iteratedExposedSet P (takeDir u r hr) :=
  mem_iteratedExposedSet_takeDir_mono u hr le_rfl hr (by rw [takeDir_self]; exact hx)

private lemma inner_eq_of_mem_takeDir_succ {n j : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin n))} (u : Fin j → EuclideanSpace ℝ (Fin n))
    {x y : EuclideanSpace ℝ (Fin n)} {k : ℕ} (hk : k + 1 ≤ j)
    (hx : x ∈ iteratedExposedSet P (takeDir u (k + 1) hk))
    (hy : y ∈ iteratedExposedSet P (takeDir u (k + 1) hk)) :
    ⟪x, u ⟨k, hk⟩⟫ = ⟪y, u ⟨k, hk⟩⟫ := by
  rw [iteratedExposedSet_takeDir_succ, exposedSet_def] at hx hy
  rw [hx.2, hy.2]

private lemma exists_first_drop_of_not_mem {n j : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P) (hPne : P.Nonempty)
    (u : Fin j → EuclideanSpace ℝ (Fin n)) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ iteratedExposedSet P u) (hyP : y ∈ P) (hy_not : y ∉ iteratedExposedSet P u) :
    ∃ (r : ℕ) (hr : r < j),
      (∀ i : Fin j, i.1 < r → ⟪x - y, u i⟫ = 0) ∧ 0 < ⟪x - y, u ⟨r, hr⟩⟫ := by
  classical
  let pred : ℕ → Prop := fun k ↦ ∃ hk : k ≤ j, y ∉ iteratedExposedSet P (takeDir u k hk)
  have hex : ∃ k, pred k := ⟨j, le_rfl, by rw [takeDir_self]; exact hy_not⟩
  let m := Nat.find hex
  have hm_spec : pred m := Nat.find_spec hex
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ hm_spec.2 <| by
    rw [iteratedExposedSet_takeDir_congr hm0 P u hm_spec.1 (Nat.zero_le j),
      iteratedExposedSet_zero]
    exact hyP
  obtain ⟨r, hmr⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  have hr_lt : r < j := by have := hm_spec.1; omega
  have hy_Fr : y ∈ iteratedExposedSet P (takeDir u r hr_lt.le) := by
    by_contra hy_not_r
    have := Nat.find_min' hex ⟨hr_lt.le, hy_not_r⟩
    omega
  have hy_not_Fr1 : y ∉ iteratedExposedSet P (takeDir u (r + 1) hr_lt) := by
    rw [← iteratedExposedSet_takeDir_congr hmr P u hm_spec.1 hr_lt]
    exact hm_spec.2
  refine ⟨r, hr_lt, fun i hi ↦ ?_, ?_⟩
  · have hy_Fi1 : y ∈ iteratedExposedSet P (takeDir u (i.1 + 1) i.2) := by
      by_contra hy_not_i1
      have := Nat.find_min' hex ⟨i.2, hy_not_i1⟩
      omega
    have hx_Fi1 := mem_iteratedExposedSet_takeDir_of_mem u hx i.2
    have hi_eq : (⟨i.1, i.2⟩ : Fin j) = i := Fin.ext rfl
    rw [inner_sub_left, inner_eq_of_mem_takeDir_succ u i.2 hx_Fi1 hy_Fi1, hi_eq, sub_self]
  · have hFr_comp := isCompact_iteratedExposedSet hP.isCompact hPne (takeDir u r hr_lt.le)
    have hx_Fr1 := mem_iteratedExposedSet_takeDir_of_mem u hx hr_lt
    rw [iteratedExposedSet_takeDir_succ] at hx_Fr1 hy_not_Fr1
    rw [inner_sub_left, sub_pos]
    exact inner_lt_of_mem_exposedSet_of_not_mem hFr_comp hx_Fr1 hy_Fr hy_not_Fr1

private lemma exists_pos_threshold_of_prefix_zero_lt {n j : ℕ}
    (u : Fin j → EuclideanSpace ℝ (Fin n)) {x y : EuclideanSpace ℝ (Fin n)}
    {r : ℕ} (hr : r < j)
    (hzero : ∀ i : Fin j, i.1 < r → ⟪x - y, u i⟫ = 0)
    (hpos : 0 < ⟪x - y, u ⟨r, hr⟩⟫) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      0 < ⟪x - y, ∑ i : Fin j, ε ^ (i : ℕ) • u i⟫ := by
  let i₀ : Fin j := ⟨r, hr⟩
  let c : ℝ := ⟪x - y, u i₀⟫
  let M : ℝ := ∑ i : Fin j, |⟪x - y, u i⟫|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨min 1 (c / (M + 1)), lt_min zero_lt_one (div_pos hpos (by linarith)),
    fun ε hε_pos hε_lt ↦ ?_⟩
  have hε_le_one : ε ≤ 1 := (hε_lt.trans_le (min_le_left _ _)).le
  have hεM_lt_c : ε * M < c := by
    have h1 : ε * M ≤ ε * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
    have h2 : ε * (M + 1) < (c / (M + 1)) * (M + 1) :=
      mul_lt_mul_of_pos_right (hε_lt.trans_le (min_le_right _ _)) (by linarith)
    rw [div_mul_cancel₀ c (by linarith)] at h2
    linarith
  have hsum_eq : ⟪x - y, ∑ i : Fin j, ε ^ (i : ℕ) • u i⟫ =
      ε ^ r * c + ∑ i ∈ Finset.univ.erase i₀, ε ^ (i : ℕ) * ⟪x - y, u i⟫ := by
    rw [inner_sum]
    simp_rw [real_inner_smul_right]
    rw [← Finset.add_sum_erase Finset.univ (fun i : Fin j ↦ ε ^ (i : ℕ) * ⟪x - y, u i⟫)
      (Finset.mem_univ i₀)]
  have htail_ge : -(ε ^ (r + 1) * M) ≤
      ∑ i ∈ Finset.univ.erase i₀, ε ^ (i : ℕ) * ⟪x - y, u i⟫ := by
    have hle1 : ∑ i ∈ Finset.univ.erase i₀, |⟪x - y, u i⟫| ≤ M :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ abs_nonneg _
    have hle2 : -(ε ^ (r + 1) * M) ≤
        ∑ i ∈ Finset.univ.erase i₀, -(ε ^ (r + 1) * |⟪x - y, u i⟫|) := by
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
      exact neg_le_neg (mul_le_mul_of_nonneg_left hle1 (pow_nonneg hε_pos.le _))
    refine hle2.trans (Finset.sum_le_sum fun i hi ↦ ?_)
    rcases lt_or_gt_of_ne (fun heq : (i : ℕ) = r ↦ (Finset.mem_erase.mp hi).1 (Fin.ext heq)) with
        hlt | hgt
    · simp [hzero i hlt]
    · have hpow : ε ^ (i : ℕ) ≤ ε ^ (r + 1) :=
        pow_le_pow_of_le_one hε_pos.le hε_le_one (by omega)
      have hpow_nn : 0 ≤ ε ^ (i : ℕ) := pow_nonneg hε_pos.le _
      nlinarith [abs_nonneg ⟪x - y, u i⟫, neg_abs_le ⟪x - y, u i⟫]
  have hmain_pos : 0 < ε ^ r * (c - ε * M) := mul_pos (pow_pos hε_pos r) (sub_pos.mpr hεM_lt_c)
  have halg : ε ^ r * c - ε ^ (r + 1) * M = ε ^ r * (c - ε * M) := by rw [pow_succ']; ring
  rw [hsum_eq]
  linarith

/-- For a nonempty convex polytope $P \subset \mathbb{R}^n$ and any tuple of directions
`u : Fin j → EuclideanSpace ℝ (Fin n)`, there exists $\varepsilon_0 > 0$ such that for all
$0 < \varepsilon < \varepsilon_0$, the exposed set $P_{w_\varepsilon}$ along
$w_\varepsilon = \sum_{i < j} \varepsilon^i u_i$ equals the iterated exposed set
$P_{\mathbf{u}}$. -/
theorem lemma_one_level_polytope {n j : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : Convex.IsPolytope P) (hPne : P.Nonempty)
    (u : Fin j → EuclideanSpace ℝ (Fin n)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      exposedSet P (∑ i : Fin j, ε ^ (i : ℕ) • u i) = iteratedExposedSet P u := by
  classical
  let V₀fin := hP.extremePoints_finite.toFinset
  let Fj := iteratedExposedSet P u
  let pairs := V₀fin.filter (· ∈ Fj) ×ˢ V₀fin.filter (· ∉ Fj)
  have hpair_thresh : ∀ p ∈ pairs, ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      0 < ⟪p.1 - p.2, ∑ i : Fin j, ε ^ (i : ℕ) • u i⟫ := by
    rintro ⟨x, y⟩ hp
    rw [Finset.mem_product] at hp
    have hy_ext : y ∈ P.extremePoints ℝ :=
      hP.extremePoints_finite.mem_toFinset.mp (Finset.mem_filter.mp hp.2).1
    obtain ⟨r, hr, hzero, hpos⟩ := exists_first_drop_of_not_mem hP hPne u
      (Finset.mem_filter.mp hp.1).2 (extremePoints_subset hy_ext) (Finset.mem_filter.mp hp.2).2
    exact exists_pos_threshold_of_prefix_zero_lt u hr hzero hpos
  obtain ⟨ε₀, hε₀_pos, hpos⟩ := exists_pos_forall_lt_finset pairs
    (fun p ε ↦ 0 < ⟪p.1 - p.2, ∑ i : Fin j, ε ^ (i : ℕ) • u i⟫) hpair_thresh
  refine ⟨ε₀, hε₀_pos, fun ε hε_pos hε_lt ↦ ?_⟩
  let w : EuclideanSpace ℝ (Fin n) := ∑ i : Fin j, ε ^ (i : ℕ) • u i
  have hFj_eq_hull : Fj = convexHull ℝ (P.extremePoints ℝ ∩ Fj) :=
    (isFace_iteratedExposedSet hP hPne u).eq_convexHull_extremePoints hP
  have hFj_ne : Fj.Nonempty := iteratedExposedSet_nonempty hP.isCompact hPne u
  have hVj_ne : (P.extremePoints ℝ ∩ Fj).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    rw [hempty, convexHull_empty] at hFj_eq_hull
    exact not_nonempty_empty (hFj_eq_hull ▸ hFj_ne)
  obtain ⟨x₀, hx₀_ext, hx₀_Fj⟩ := hVj_ne
  have hstrict : ∀ x ∈ P.extremePoints ℝ ∩ Fj, ∀ y ∈ P.extremePoints ℝ, y ∉ Fj →
      ⟪y, w⟫ < ⟪x, w⟫ := by
    intro x ⟨hx_ext, hx_Fj⟩ y hy_ext hy_not
    have hp : (x, y) ∈ pairs := Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hP.extremePoints_finite.mem_toFinset.mpr hx_ext, hx_Fj⟩,
       Finset.mem_filter.mpr ⟨hP.extremePoints_finite.mem_toFinset.mpr hy_ext, hy_not⟩⟩
    have hgt := hpos ε hε_pos hε_lt (x, y) hp
    rwa [inner_sub_left, sub_pos] at hgt
  have heq_Fj : ∀ x ∈ Fj, ∀ x' ∈ Fj, ⟪x, w⟫ = ⟪x', w⟫ := by
    intro x hx x' hx'
    rw [inner_sum, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [real_inner_smul_right]
    congr 1
    have h := inner_eq_of_mem_takeDir_succ u i.2
      (mem_iteratedExposedSet_takeDir_of_mem u hx i.2)
      (mem_iteratedExposedSet_takeDir_of_mem u hx' i.2)
    rwa [show (⟨i.1, i.2⟩ : Fin j) = i from Fin.ext rfl] at h
  have hmax_x₀ : ∀ z ∈ P, ⟪z, w⟫ ≤ ⟪x₀, w⟫ := by
    have hconv : Convex ℝ {z : EuclideanSpace ℝ (Fin n) | ⟪z, w⟫ ≤ ⟪x₀, w⟫} := by
      convert (convex_Iic ⟪x₀, w⟫).linear_preimage (innerSL ℝ w).toLinearMap using 1
      ext z; simp [real_inner_comm]
    have hsub : P.extremePoints ℝ ⊆ {z : EuclideanSpace ℝ (Fin n) | ⟪z, w⟫ ≤ ⟪x₀, w⟫} := by
      intro y hy_ext
      by_cases hy_Fj : y ∈ Fj
      · exact (heq_Fj y hy_Fj x₀ hx₀_Fj).le
      · exact (hstrict x₀ ⟨hx₀_ext, hx₀_Fj⟩ y hy_ext hy_Fj).le
    rw [hP.convexHull_extremePoints]
    exact convexHull_min hsub hconv
  apply subset_antisymm
  · have hface_w : Convex.IsFace P (exposedSet P w) := by
      rw [exposedSet_eq_supportFaceSet hP.isCompact hPne]
      exact Convex.isFace_supportFaceSet P w
    change _ ⊆ Fj
    rw [hface_w.eq_convexHull_extremePoints hP, hFj_eq_hull]
    refine convexHull_mono ?_
    rintro y ⟨hy_ext, hy_exp⟩
    refine ⟨hy_ext, ?_⟩
    by_contra hy_not
    have hlt := hstrict x₀ ⟨hx₀_ext, hx₀_Fj⟩ y hy_ext hy_not
    rw [mem_exposedSet_iff hP.isCompact hPne] at hy_exp
    linarith [hy_exp.2 x₀ (extremePoints_subset hx₀_ext)]
  · change Fj ⊆ _
    rw [hFj_eq_hull]
    refine convexHull_min ?_ (convex_exposedSet hP.isCompact hPne hP.convex w)
    rintro x ⟨hx_ext, hx_Fj⟩
    rw [mem_exposedSet_iff hP.isCompact hPne]
    refine ⟨extremePoints_subset hx_ext, fun z hzP ↦ ?_⟩
    rw [heq_Fj x hx_Fj x₀ hx₀_Fj]
    exact hmax_x₀ z hzP

/-- For any orthonormal $j$-frame `u : OrthoFrame n j` with $j \ge 1$ and $\varepsilon \in
\mathbb{R}$, the weighted direction $w_\varepsilon = \sum_{i < j} \varepsilon^i u_i$ is nonzero
because $\langle w_\varepsilon, u_0 \rangle = 1$. -/
theorem weightedSum_ne_zero_of_orthoFrame {n j : ℕ} (hj : 1 ≤ j)
    (u : OrthoFrame n j) (ε : ℝ) :
    ∑ i : Fin j, ε ^ (i : ℕ) • u.1 i ≠ 0 := by
  let i₀ : Fin j := ⟨0, hj⟩
  have hinner : ⟪∑ i : Fin j, ε ^ (i : ℕ) • u.1 i, u.1 i₀⟫ = 1 := by
    rw [sum_inner, Finset.sum_eq_single i₀
      (fun i _ hi ↦ by rw [real_inner_smul_left, u.2.2 i i₀ hi, mul_zero])
      (fun hi ↦ absurd (Finset.mem_univ i₀) hi), real_inner_smul_left]
    have hnorm : ‖u.1 i₀‖ = 1 := mem_sphere_zero_iff_norm.mp (u.2.1 i₀)
    rw [show (i₀ : ℕ) = 0 from rfl, pow_zero, one_mul, real_inner_self_eq_norm_sq, hnorm, one_pow]
  intro hzero
  rw [hzero, inner_zero_left] at hinner
  exact zero_ne_one hinner

/-- If $K \subset \mathbb{R}^n$ is a nonempty convex polytope and $A \subset \mathbb{R}^n$ is
nonempty compact such that $\mathrm{conv}(A)$ is a convex polytope, then for every $j \ge 1$ and
orthonormal $j$-frame $\mathbf{u} \in O_j$, there exists $w \in \mathbb{S}^{n-1}$ such that
$K_w = K_{\mathbf{u}}$ and $A_w = A_{\mathbf{u}}$. -/
theorem lemma_polytope_equivalence_simultaneous {n j : ℕ} (hj : 1 ≤ j)
    {K A : Set (EuclideanSpace ℝ (Fin n))}
    (hK_poly : Convex.IsPolytope K) (hK_ne : K.Nonempty)
    (hA_comp : IsCompact A) (hA_ne : A.Nonempty)
    (hA_poly : Convex.IsPolytope (convexHull ℝ A))
    (u : OrthoFrame n j) :
    ∃ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      exposedSet K w = iteratedExposedSet K u.1 ∧
        exposedSet A w = iteratedExposedSet A u.1 := by
  obtain ⟨εK, hεK_pos, hK_eq⟩ := lemma_one_level_polytope hK_poly hK_ne u.1
  obtain ⟨εC, hεC_pos, hC_eq⟩ := lemma_one_level_polytope hA_poly hA_ne.convexHull u.1
  let ε : ℝ := min εK εC / 2
  have hε_pos : 0 < ε := half_pos (lt_min hεK_pos hεC_pos)
  have hε_lt_K : ε < εK :=
    (half_lt_self (lt_min hεK_pos hεC_pos)).trans_le (min_le_left _ _)
  have hε_lt_C : ε < εC :=
    (half_lt_self (lt_min hεK_pos hεC_pos)).trans_le (min_le_right _ _)
  let w₀ : EuclideanSpace ℝ (Fin n) := ∑ i : Fin j, ε ^ (i : ℕ) • u.1 i
  have hnorm_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr (weightedSum_ne_zero_of_orthoFrame hj u ε)
  let w : EuclideanSpace ℝ (Fin n) := ‖w₀‖⁻¹ • w₀
  have hw_sph : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    exact inv_mul_cancel₀ hnorm_pos.ne'
  refine ⟨w, hw_sph, ?_, ?_⟩
  · rw [exposedSet_smul_dir_pos hK_poly.isCompact hK_ne w₀ (inv_pos.mpr hnorm_pos)]
    exact hK_eq ε hε_pos hε_lt_K
  · rw [exposedSet_eq_inter_convexHull hA_comp hA_ne w,
      exposedSet_smul_dir_pos hA_poly.isCompact hA_ne.convexHull w₀ (inv_pos.mpr hnorm_pos),
      hC_eq ε hε_pos hε_lt_C, ← iteratedExposedSet_eq_inter_convexHull hA_comp hA_ne u.1]

end OneLevelReduction

/-! ### 2. Polyhedral convexification equivalence -/

section MainPolyhedralTheorem

/-- Let $n \ge 2$, $K \subset \mathbb{R}^n$ be a nonempty convex polytope with $\dim(K) \ge 1$,
and $A \subset \mathbb{R}^n$ be nonempty compact with $\mathrm{conv}(A)$ a convex polytope. Then
$c^{(K)}(A) < \infty$ if and only if
$\sup_{u \in \mathbb{S}^{n-1}} \rho^{(K_u^*)}(A_u) < \infty$. -/
theorem theorem_polygone_equivalence {n : ℕ} (hn : 2 ≤ n)
    {K A : Set (EuclideanSpace ℝ (Fin n))}
    (hK_poly : Convex.IsPolytope K) (hK_ne : K.Nonempty)
    (hK_dim : 1 ≤ Module.finrank ℝ (vectorSpan ℝ K))
    (hA_comp : IsCompact A) (hA_ne : A.Nonempty)
    (hA_poly : Convex.IsPolytope (convexHull ℝ A)) :
    convexificationIndex K A < ⊤ ↔
      (⨆ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        coveringRadius (centeredSet (exposedSet K u.1)) (exposedSet A u.1)) < ⊤ := by
  rw [theorem_main_centroid_criterion hn hK_poly.isCompact hK_ne hK_poly.convex hK_dim
    hA_comp hA_ne]
  constructor
  · intro h_all
    refine lt_of_le_of_lt (iSup_le fun v ↦ ?_) (h_all 1 le_rfl (by omega))
    let u₁ : OrthoFrame n 1 :=
      ⟨fun _ ↦ v.1, fun _ ↦ v.2, fun i₁ i₂ hne ↦ absurd (Subsingleton.elim i₁ i₂) hne⟩
    rw [show exposedSet K v.1 = iteratedExposedSet K u₁.1 from
        (iteratedExposedSet_one K u₁.1).symm,
      show exposedSet A v.1 = iteratedExposedSet A u₁.1 from
        (iteratedExposedSet_one A u₁.1).symm]
    exact le_iSup (fun w : OrthoFrame n 1 ↦
      coveringRadius (centeredSet (iteratedExposedSet K w.1))
        (iteratedExposedSet A w.1)) u₁
  · intro hR1 j hj1 _
    refine lt_of_le_of_lt (iSup_le fun u ↦ ?_) hR1
    obtain ⟨w, hw_sph, hKw, hAw⟩ := lemma_polytope_equivalence_simultaneous hj1 hK_poly hK_ne
      hA_comp hA_ne hA_poly u
    rw [← hKw, ← hAw]
    exact le_iSup (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      coveringRadius (centeredSet (exposedSet K v.1)) (exposedSet A v.1)) ⟨w, hw_sph⟩

end MainPolyhedralTheorem

/-! ### 3. Strongly isomorphic polytopes -/

section StronglyIsomorphic

private lemma mem_intrinsicInterior_add_smul_of_mem_direction {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {u w : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ intrinsicInterior ℝ S) (hw : w ∈ vectorSpan ℝ S) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      u + ε • w ∈ intrinsicInterior ℝ S := by
  rw [mem_intrinsicInterior] at hu
  obtain ⟨y, hy_int, hyu⟩ := hu
  have hmem_aff : ∀ t : ℝ, u + t • w ∈ affineSpan ℝ S := fun t ↦ by
    have hdir := direction_affineSpan ℝ S ▸ (vectorSpan ℝ S).smul_mem t hw
    simpa [add_comm] using AffineSubspace.vadd_mem_of_mem_direction hdir (hyu ▸ y.2)
  let f : ℝ → affineSpan ℝ S := fun t ↦ ⟨u + t • w, hmem_aff t⟩
  have hf_cont : Continuous f :=
    Continuous.subtype_mk (continuous_const.add (continuous_id.smul continuous_const)) _
  have hf0 : f 0 = y := Subtype.ext (by simp [f, hyu])
  obtain ⟨ε₀, hε₀_pos, hball⟩ := Metric.mem_nhds_iff.mp <|
    hf_cont.continuousAt (x := (0 : ℝ)) (isOpen_interior.mem_nhds (hf0 ▸ hy_int))
  refine ⟨ε₀, hε₀_pos, fun ε hε_pos hε_lt ↦ mem_intrinsicInterior.mpr ⟨f ε, hball ?_, rfl⟩⟩
  simpa [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hε_pos.le] using hε_lt

private lemma exposedSet_add_smul_subset_of_polytope {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_poly : Convex.IsPolytope C) (hC_ne : C.Nonempty)
    (u w : EuclideanSpace ℝ (Fin n)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      exposedSet C (u + ε • w) ⊆ exposedSet C u := by
  classical
  obtain ⟨x₀, hx₀⟩ := exposedSet_nonempty hC_poly.isCompact hC_ne u
  let Vout := hC_poly.extremePoints_finite.toFinset.filter (· ∉ exposedSet C u)
  have hy_thresh : ∀ y ∈ Vout, ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      0 < ⟪x₀ - y, u + ε • w⟫ := by
    intro y hy
    have hy_ext : y ∈ C.extremePoints ℝ :=
      hC_poly.extremePoints_finite.mem_toFinset.mp (Finset.mem_filter.mp hy).1
    have hlt := inner_lt_of_mem_exposedSet_of_not_mem hC_poly.isCompact hx₀
      (extremePoints_subset hy_ext) (Finset.mem_filter.mp hy).2
    have hpos : 0 < ⟪x₀ - y, u⟫ := by rwa [inner_sub_left, sub_pos]
    let denom : ℝ := |⟪x₀ - y, w⟫| + 1
    refine ⟨⟪x₀ - y, u⟫ / denom, div_pos hpos (by positivity), fun ε hε0 hε ↦ ?_⟩
    have h1 : ε * |⟪x₀ - y, w⟫| ≤ ε * denom :=
      mul_le_mul_of_nonneg_left (by simp [denom]) hε0.le
    have h2 : ε * denom < ⟪x₀ - y, u⟫ := by
      simpa [denom, div_mul_cancel₀ _ (by positivity : denom ≠ 0)] using
        mul_lt_mul_of_pos_right hε (by positivity : 0 < denom)
    rw [inner_add_right, real_inner_smul_right]
    nlinarith [neg_abs_le ⟪x₀ - y, w⟫]
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := exists_pos_forall_lt_finset Vout
    (fun y ε ↦ 0 < ⟪x₀ - y, u + ε • w⟫) hy_thresh
  refine ⟨ε₀, hε₀_pos, fun ε hε0 hε ↦ ?_⟩
  have hface : Convex.IsFace C (exposedSet C (u + ε • w)) := by
    rw [exposedSet_eq_supportFaceSet hC_poly.isCompact hC_ne]
    exact Convex.isFace_supportFaceSet C (u + ε • w)
  rw [hface.eq_convexHull_extremePoints hC_poly]
  refine convexHull_min ?_ (convex_exposedSet hC_poly.isCompact hC_ne hC_poly.convex u)
  rintro y ⟨hy_ext, hy_exp⟩
  by_contra hy_not
  have hVout : y ∈ Vout :=
    Finset.mem_filter.mpr ⟨hC_poly.extremePoints_finite.mem_toFinset.mpr hy_ext, hy_not⟩
  have hpos := hε₀ ε hε0 hε y hVout
  rw [inner_sub_left, sub_pos] at hpos
  rw [mem_exposedSet_iff hC_poly.isCompact hC_ne] at hy_exp
  linarith [hy_exp.2 x₀ (exposedSet_subset C u hx₀)]

/-- If $K, C \subset \mathbb{R}^n$ are strongly isomorphic nonempty convex polytopes, then for
every unit direction $u \in \mathbb{S}^{n-1}$, their exposed faces $K_u$ and $C_u$ have equal
direction subspaces (`vectorSpan ℝ (exposedSet K u.1) = vectorSpan ℝ (exposedSet C u.1)`), so
their affine hulls are translates of one another. -/
theorem vectorSpan_exposedSet_eq_of_isStronglyIsomorphic {n : ℕ}
    {K C : Set (EuclideanSpace ℝ (Fin n))}
    (hK_poly : Convex.IsPolytope K) (hK_ne : K.Nonempty)
    (hC_poly : Convex.IsPolytope C) (hC_ne : C.Nonempty)
    (hiso : IsStronglyIsomorphic n K C)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    vectorSpan ℝ (exposedSet K u.1) = vectorSpan ℝ (exposedSet C u.1) := by
  let F := exposedSet K u.1
  let G := exposedSet C u.1
  have hF_supp : F = Convex.supportFaceSet K u.1 :=
    exposedSet_eq_supportFaceSet hK_poly.isCompact hK_ne u.1
  have hF_face : Convex.IsFace K F := hF_supp ▸ Convex.isFace_supportFaceSet K u.1
  have hF_ne : F.Nonempty := exposedSet_nonempty hK_poly.isCompact hK_ne u.1
  have horth_le : (vectorSpan ℝ F)ᗮ ≤ (vectorSpan ℝ G)ᗮ := by
    intro w hw_orth
    have hu_ri : u.1 ∈ intrinsicInterior ℝ (Convex.normalCone K F) :=
      (hK_poly.mem_intrinsicInterior_normalCone_iff hF_face hF_ne).mpr hF_supp
    have hw_span : w ∈ vectorSpan ℝ (Convex.normalCone K F) :=
      (hK_poly.vectorSpan_normalCone_eq_orthogonal_vectorSpan hF_face hF_ne).symm ▸ hw_orth
    obtain ⟨ε₁, hε₁_pos, hε₁_ri⟩ := mem_intrinsicInterior_add_smul_of_mem_direction hu_ri hw_span
    obtain ⟨ε₂, hε₂_pos, hε₂_sub⟩ := exposedSet_add_smul_subset_of_polytope hC_poly hC_ne u.1 w
    let ε₀ : ℝ := min (min ε₁ ε₂) (2 * (‖w‖ + 1))⁻¹
    have hε₀_pos : 0 < ε₀ := lt_min (lt_min hε₁_pos hε₂_pos) (inv_pos.mpr (by positivity))
    let ε : ℝ := ε₀ / 2
    have hε_pos : 0 < ε := half_pos hε₀_pos
    have hε_lt₁ : ε < ε₁ :=
      (half_lt_self hε₀_pos).trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hε_lt₂ : ε < ε₂ :=
      (half_lt_self hε₀_pos).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hε_lt₃ : ε < (2 * (‖w‖ + 1))⁻¹ := (half_lt_self hε₀_pos).trans_le (min_le_right _ _)
    let v : EuclideanSpace ℝ (Fin n) := u.1 + ε • w
    have hv_norm_pos : 0 < ‖v‖ := by
      have h1 : (1 : ℝ) = ‖v - ε • w‖ := by
        rw [show v - ε • w = u.1 by simp [v], mem_sphere_zero_iff_norm.mp u.2]
      have h2 : ‖v - ε • w‖ ≤ ‖v‖ + ε * ‖w‖ := by
        simpa [norm_smul, Real.norm_of_nonneg hε_pos.le] using norm_sub_le v (ε • w)
      have h3 : ε * ‖w‖ < 1 / 2 := by
        calc ε * ‖w‖ ≤ ε * (‖w‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
          _ < (2 * (‖w‖ + 1))⁻¹ * (‖w‖ + 1) := mul_lt_mul_of_pos_right hε_lt₃ (by positivity)
          _ = 1 / 2 := by field_simp
      linarith
    let v' : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨‖v‖⁻¹ • v, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
      exact inv_mul_cancel₀ hv_norm_pos.ne'⟩
    have hv_Kv : F = exposedSet K v := by
      rw [exposedSet_eq_supportFaceSet hK_poly.isCompact hK_ne v]
      exact (hK_poly.mem_intrinsicInterior_normalCone_iff hF_face hF_ne).mp (hε₁_ri ε hε_pos hε_lt₁)
    have hKv' : exposedSet K v'.1 = F := by
      dsimp only [v']
      rw [exposedSet_smul_dir_pos hK_poly.isCompact hK_ne v (inv_pos.mpr hv_norm_pos), ← hv_Kv]
    have hCv' : exposedSet C v'.1 = exposedSet C v :=
      exposedSet_smul_dir_pos hC_poly.isCompact hC_ne v (inv_pos.mpr hv_norm_pos)
    have hfr_eq : Module.finrank ℝ (vectorSpan ℝ (exposedSet C v)) =
        Module.finrank ℝ (vectorSpan ℝ G) := by
      rw [← hCv', ← hiso v', hKv', hiso u]
    have hCv_sub : exposedSet C v ⊆ G := hε₂_sub ε hε_pos hε_lt₂
    have hvspan_eq : vectorSpan ℝ (exposedSet C v) = vectorSpan ℝ G :=
      Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ hCv_sub) hfr_eq
    have horth_C : ∀ {S : Set (EuclideanSpace ℝ (Fin n))} {w' : EuclideanSpace ℝ (Fin n)},
        S ⊆ exposedSet C w' → w' ∈ (vectorSpan ℝ S)ᗮ := fun {S w'} hS ↦ by
      refine Convex.normalCone_subset_orthogonal_vectorSpan C S ?_
      rw [Convex.mem_normalCone_iff, ← exposedSet_eq_supportFaceSet hC_poly.isCompact hC_ne w']
      exact hS
    have hG_sub_Cv : G ⊆ exposedSet C v := by
      intro z hzG; by_contra hz_not
      obtain ⟨x₁, hx₁⟩ := exposedSet_nonempty hC_poly.isCompact hC_ne v
      have hz_diff_span : z - x₁ ∈ vectorSpan ℝ (exposedSet C v) := by
        rw [hvspan_eq, vectorSpan_def]
        exact Submodule.subset_span (vsub_mem_vsub hzG (hCv_sub hx₁))
      have hdiff_zero : ⟪z - x₁, v⟫ = 0 := horth_C Subset.rfl (z - x₁) hz_diff_span
      have hlt := inner_lt_of_mem_exposedSet_of_not_mem hC_poly.isCompact hx₁
        (exposedSet_subset C u.1 hzG) hz_not
      rw [inner_sub_left, sub_eq_zero] at hdiff_zero
      exact hlt.ne hdiff_zero
    rw [show w = ε⁻¹ • (v - u.1) by simp [v, inv_smul_smul₀ hε_pos.ne']]
    exact (vectorSpan ℝ G)ᗮ.smul_mem ε⁻¹
      ((vectorSpan ℝ G)ᗮ.sub_mem (horth_C hG_sub_Cv) (horth_C Subset.rfl))
  have hsub_le : vectorSpan ℝ G ≤ vectorSpan ℝ F := by
    simpa only [Submodule.orthogonal_orthogonal] using Submodule.orthogonal_le horth_le
  exact (Submodule.eq_of_le_of_finrank_eq hsub_le (hiso u).symm).symm

/-- If $n \ge 2$, $K \subset \mathbb{R}^n$ is a convex polytope with nonempty interior, and
$A \subset \mathbb{R}^n$ is a compact set whose convex hull is a convex polytope with nonempty
interior such that $K$ and $\mathrm{conv}(A)$ are strongly isomorphic, then
$c^{(K)}(A) < \infty$. -/
theorem corollary_strongly_isomorphic_polytopes {n : ℕ} (hn : 2 ≤ n)
    {K A : Set (EuclideanSpace ℝ (Fin n))}
    (hK_poly : Convex.IsPolytope K) (hK_int : (_root_.interior K).Nonempty)
    (hA_comp : IsCompact A)
    (hA_poly : Convex.IsPolytope (convexHull ℝ A))
    (hA_int : (_root_.interior (convexHull ℝ A)).Nonempty)
    (hiso : IsStronglyIsomorphic n K (convexHull ℝ A)) :
    convexificationIndex K A < ⊤ := by
  classical
  let C := convexHull ℝ A
  have hK_ne : K.Nonempty := hK_int.mono interior_subset
  have hC_ne : C.Nonempty := hA_int.mono interior_subset
  have hA_ne : A.Nonempty := convexHull_nonempty_iff.mp hC_ne
  have hK_dim : 1 ≤ Module.finrank ℝ (vectorSpan ℝ K) := by
    have haff := (hK_poly.convex.interior_nonempty_iff_affineSpan_eq_top).mp hK_int
    have hvspan : vectorSpan ℝ K = ⊤ := by rw [← direction_affineSpan, haff]; simp
    rw [hvspan, finrank_top, finrank_euclideanSpace_fin]
    omega
  have hcov_lt : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      coveringRadius (centeredSet (exposedSet K u.1)) (exposedSet A u.1) < ⊤ := by
    intro u
    let Ku := exposedSet K u.1
    let Au := exposedSet A u.1
    let Cu := exposedSet C u.1
    have hKu_comp := isCompact_exposedSet hK_poly.isCompact hK_ne u.1
    have hKu_ne := exposedSet_nonempty hK_poly.isCompact hK_ne u.1
    have hKu_conv := convex_exposedSet hK_poly.isCompact hK_ne hK_poly.convex u.1
    have hAu_comp := isCompact_exposedSet hA_comp hA_ne u.1
    have hAu_ne := exposedSet_nonempty hA_comp hA_ne u.1
    rcases Nat.eq_zero_or_pos (Module.finrank ℝ (vectorSpan ℝ Ku)) with hm0 | hm_pos
    · have hcent := centeredSet_eq_singleton_zero_of_finrank_zero hKu_comp hKu_ne hKu_conv hm0
      have hCu_sub : Cu.Subsingleton :=
        Convex.affineDim_eq_zero_iff_subsingleton.mp ((hiso u).symm.trans hm0)
      have hAu_sub : Au.Subsingleton := hCu_sub.anti <| by
        change exposedSet A u.1 ⊆ exposedSet C u.1
        rw [exposedSet_eq_inter_convexHull hA_comp hA_ne u.1]
        exact inter_subset_right
      rw [hcent, coveringRadius_singleton_zero_lt_top_iff]
      exact hAu_sub.convex
    · have hG_def : centeredSet Ku = (-relativeCentroid Ku) +ᵥ Ku := centeredSet_def Ku
      have hvspan_G : vectorSpan ℝ (centeredSet Ku) = vectorSpan ℝ Ku := by
        rw [hG_def, vectorSpan_def, vectorSpan_def]
        congr 1; ext z
        simp only [Set.mem_vsub, mem_vadd_set, vadd_eq_add, vsub_eq_sub]
        exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨x, hx, y, hy, by abel⟩,
          by rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, by abel⟩⟩
      have h0_ri := zero_mem_intrinsicInterior_centeredSet hKu_comp hKu_ne hKu_conv
      rw [proposition_hausdorff_distance_finite_condition (hG_def ▸ hKu_comp.vadd _)
        (hG_def ▸ hKu_ne.vadd_set) (hG_def ▸ hKu_conv.vadd _) (hvspan_G ▸ hm_pos)
        h0_ri hAu_comp hAu_ne]
      intro x hx_hull
      rw [convexHull_exposedSet hA_comp hA_ne u.1] at hx_hull
      obtain ⟨a, ha_Au⟩ := hAu_ne
      have ha_Cu : a ∈ Cu := by
        change a ∈ exposedSet A u.1 at ha_Au
        rw [exposedSet_eq_inter_convexHull hA_comp hA_ne u.1] at ha_Au
        exact ha_Au.2
      have hdiff_G : a - x ∈ vectorSpan ℝ (centeredSet Ku) := by
        rw [hvspan_G, vectorSpan_exposedSet_eq_of_isStronglyIsomorphic hK_poly hK_ne hA_poly hC_ne
          hiso u, vectorSpan_def]
        exact Submodule.subset_span (vsub_mem_vsub ha_Cu hx_hull)
      have hdiff_aff :
          a - x ∈ (affineSpan ℝ (centeredSet Ku) : Set (EuclideanSpace ℝ (Fin n))) := by
        have hdir : a - x ∈ (affineSpan ℝ (centeredSet Ku)).direction :=
          direction_affineSpan ℝ (centeredSet Ku) ▸ hdiff_G
        simpa using AffineSubspace.vadd_mem_of_mem_direction hdir
          (subset_affineSpan ℝ (centeredSet Ku) (intrinsicInterior_subset h0_ri))
      exact ⟨a, ⟨a - x, hdiff_aff, add_sub_cancel x a⟩, ha_Au⟩
  let φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
      Set (EuclideanSpace ℝ (Fin n)) × Set (EuclideanSpace ℝ (Fin n)) :=
    fun u ↦ (exposedSet K u.1, exposedSet C u.1)
  have hface_exp : ∀ {S : Set (EuclideanSpace ℝ (Fin n))}, IsCompact S → S.Nonempty →
      ∀ v, Convex.IsFace S (exposedSet S v) := fun hSc hSne v ↦ by
    rw [exposedSet_eq_supportFaceSet hSc hSne v]
    exact Convex.isFace_supportFaceSet _ v
  have hrange_fin : (Set.range φ).Finite :=
    (hK_poly.finite_faces.prod hA_poly.finite_faces).subset <| by
      rintro _ ⟨u, rfl⟩
      exact ⟨hface_exp hK_poly.isCompact hK_ne u.1, hface_exp hA_poly.isCompact hC_ne u.1⟩
  let f : Set (EuclideanSpace ℝ (Fin n)) × Set (EuclideanSpace ℝ (Fin n)) → ℝ≥0∞ :=
    fun p ↦ coveringRadius (centeredSet p.1) (A ∩ p.2)
  have hsup_lt : hrange_fin.toFinset.sup f < ⊤ := by
    rw [Finset.sup_lt_iff (bot_lt_top : (⊥ : ℝ≥0∞) < ⊤)]
    rintro p hp
    obtain ⟨u, rfl⟩ := hrange_fin.mem_toFinset.mp hp
    dsimp only [f]
    rw [← exposedSet_eq_inter_convexHull hA_comp hA_ne u.1]
    exact hcov_lt u
  refine (theorem_polygone_equivalence hn hK_poly hK_ne hK_dim hA_comp hA_ne hA_poly).mpr ?_
  refine lt_of_le_of_lt (iSup_le fun u ↦ ?_) hsup_lt
  change coveringRadius (centeredSet (φ u).1) (exposedSet A u.1) ≤ hrange_fin.toFinset.sup f
  rw [exposedSet_eq_inter_convexHull hA_comp hA_ne u.1]
  exact Finset.le_sup (f := f) (hrange_fin.mem_toFinset.mpr ⟨u, rfl⟩)

end StronglyIsomorphic

end Papers.arxiv_2610_26744
