module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Tinarrage, "Sharp approximate
   Carathéodory theorem and application to iterated Delaunay refinement", arXiv:2606.25854 (v1),
   https://arxiv.org/abs/2606.25854. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.ReachEstimates
public import Papers.arxiv_2606_25854.Defs
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Covering Bounds and Extremal Configurations for Minicenter and Centroid Refinements

Sharp Euclidean simplex covering bounds, extremal configurations, and regular-simplex comparisons
for the minicenter and centroid Steiner refinement schemes in `arXiv:2606.25854v1` under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2606_25854.steiner_covering_minicenter_ball`,
  `Papers.arxiv_2606_25854.steiner_covering_minicenter_steinerPoints_ball`,
  `Papers.arxiv_2606_25854.steiner_covering_minicenter_unitBall`,
  `Papers.arxiv_2606_25854.steiner_covering_minicenter`:
  Euclidean covering bound $1 / \sqrt{2}$ (and scaled $(1 / \sqrt{2})\,\delta$) for a simplex and
  its minicenter in any complete real inner product space and in $\mathbb{R}^d$.
- `Papers.arxiv_2606_25854.minicenterExtremalVertices`,
  `Papers.arxiv_2606_25854.sharpness_steiner_covering_minicenter`,
  `Papers.arxiv_2606_25854.regularSimplex_minicenter_and_centroid_eq_zero`,
  `Papers.arxiv_2606_25854.regularSimplex_steiner_covering_jungConst`:
  sharpness of $1 / \sqrt{2}$ on $\{-e_1, e_1, e_2, \dots, e_d\} \subset \mathbb{R}^d$ ($d \ge 2$)
  and comparison with the regular spherical simplex attaining the Jung constant
  $J_d = \sqrt{d / (2(d + 1))} < 1 / \sqrt{2}$.
- `Papers.arxiv_2606_25854.steiner_covering_centroid_unitBall`,
  `Papers.arxiv_2606_25854.steiner_covering_centroid_ball`,
  `Papers.arxiv_2606_25854.steiner_covering_centroid_steinerPoints_ball`,
  `Papers.arxiv_2606_25854.steiner_covering_centroid`:
  Euclidean covering bound $\alpha_d = \mathrm{centroidAlpha}\, d$ ($2/3$ for $d = 2$ and
  $(d^2 - 1)/(d^2 + 1)$ for $d \ge 3$) for a simplex and its centroid.
- `Papers.arxiv_2606_25854.sharpness_steiner_covering_centroid_two`,
  `Papers.arxiv_2606_25854.centroidExtremalVertices`,
  `Papers.arxiv_2606_25854.sharpness_steiner_covering_centroid_of_three_le`,
  `Papers.arxiv_2606_25854.sharpness_steiner_covering_centroid`:
  extremal configurations attaining $\alpha_d$ for $d = 2$ and all $d \ge 3$.

## Source correspondence

- `delaunay_refinement.tex` (`arXiv:2606.25854v1`):
  - `\label{prop:steiner_covering_minicenter}`: `steiner_covering_minicenter_ball`,
    `steiner_covering_minicenter_steinerPoints_ball`, `steiner_covering_minicenter_unitBall`,
    `steiner_covering_minicenter`.
  - `\label{rem:extremal_configuration_minicenter}`: `minicenterExtremalVertices`,
    `sharpness_steiner_covering_minicenter`, `regularSimplex_minicenter_and_centroid_eq_zero`,
    `regularSimplex_steiner_covering_jungConst`.
  - `\label{prop:steiner_covering_centroid}`: `steiner_covering_centroid_unitBall`,
    `steiner_covering_centroid_ball`, `steiner_covering_centroid_steinerPoints_ball`,
    `steiner_covering_centroid`.
  - `\label{rem:extremal_configuration_centroid}`: `sharpness_steiner_covering_centroid_two`,
    `centroidExtremalVertices`, `sharpness_steiner_covering_centroid_of_three_le`,
    `sharpness_steiner_covering_centroid`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_25854

open Set Finset
open scoped RealInnerProductSpace

/-! ### Private Convex-Hull, Sum, and Inner-Product Helpers -/

private theorem mem_convexHull_range_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    {v : Fin (m + 1) → E} {y : E} :
    y ∈ convexHull ℝ (Set.range v) ↔
      ∃ lam : Fin (m + 1) → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧ ∑ i, lam i • v i = y := by
  let S : Set E :=
    {z | ∃ lam : Fin (m + 1) → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧ ∑ i, lam i • v i = z}
  have hsub : Set.range v ⊆ S := by
    rintro _ ⟨i₀, rfl⟩
    refine ⟨Pi.single i₀ 1, fun i ↦ ?_, by simp, ?_⟩
    · simp only [Pi.single_apply]
      split_ifs <;> norm_num
    · simp [Pi.single_apply]
  have hconv : Convex ℝ S := by
    rintro z₁ ⟨lam₁, h0₁, h1₁, rfl⟩ z₂ ⟨lam₂, h0₂, h1₂, rfl⟩ a b ha hb hab
    refine ⟨fun i ↦ a * lam₁ i + b * lam₂ i,
      fun i ↦ add_nonneg (mul_nonneg ha (h0₁ i)) (mul_nonneg hb (h0₂ i)), ?_, ?_⟩
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h1₁, h1₂, mul_one, hab]
    · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  constructor
  · exact fun hy ↦ convexHull_min hsub hconv hy
  · rintro ⟨lam, h0, h1, rfl⟩
    exact (convex_convexHull ℝ (Set.range v)).sum_mem (fun i _ ↦ h0 i) h1
      (fun i _ ↦ subset_convexHull ℝ _ (Set.mem_range_self i))

private theorem affineComb_two_mem_convexHull_range {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (v : Fin n → E) (i₀ i₁ : Fin n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : a • v i₀ + b • v i₁ ∈ convexHull ℝ (Set.range v) :=
  convex_convexHull ℝ (Set.range v) (subset_convexHull ℝ _ (Set.mem_range_self i₀))
    (subset_convexHull ℝ _ (Set.mem_range_self i₁)) ha hb hab

private theorem sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [sq, Finset.mul_sum]
  exact Finset.single_le_sum (fun j hj ↦ mul_nonneg (hf i hi) (hf j hj)) hi

private theorem sum_pair_and_rest {M : Type*} [AddCommMonoid M] {n : ℕ}
    {i₀ i₁ : Fin n} (h01 : i₀ ≠ i₁) (f : Fin n → M) :
    ∑ i : Fin n, f i =
      f i₀ + f i₁ + ∑ i ∈ (Finset.univ.erase i₀).erase i₁, f i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩),
    add_assoc]

private theorem card_erase_two {n : ℕ} {i₀ i₁ : Fin n} (h01 : i₀ ≠ i₁) :
    ((Finset.univ : Finset (Fin n)).erase i₀ |>.erase i₁).card = n - 2 := by
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩),
    Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  omega

private theorem norm_sum_smul_le_of_ball {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {v : Fin n → E} {R : ℝ} (hv : ∀ i, ‖v i‖ ≤ R) {μ : Fin n → ℝ}
    (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1) :
    ‖∑ i, μ i • v i‖ ≤ R := by
  calc
    ‖∑ i, μ i • v i‖ ≤ ∑ i, ‖μ i • v i‖ := norm_sum_le _ _
    _ = ∑ i, μ i * ‖v i‖ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hμ0 i)]
    _ ≤ ∑ i, μ i * R := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hv i) (hμ0 i)
    _ = R := by rw [← Finset.sum_mul, hμ1, one_mul]

private theorem sum_smul_norm_sub_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (v : Fin n → E) {lam : Fin n → ℝ} (hlam_sum : ∑ i, lam i = 1)
    (y w : E) (hy : ∑ i, lam i • v i = y) :
    ∑ i, lam i * ‖y - v i‖ ^ 2 = (∑ i, lam i * ‖v i - w‖ ^ 2) - ‖y - w‖ ^ 2 := by
  have hterm : ∀ i,
      lam i * ‖y - v i‖ ^ 2 =
        lam i * ‖y - w‖ ^ 2 + lam i * ‖v i - w‖ ^ 2 - 2 * ⟪y - w, lam i • (v i - w)⟫ := by
    intro i
    have hsub : y - v i = (y - w) - (v i - w) := by abel
    rw [hsub, norm_sub_sq_real, real_inner_smul_right]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, ← inner_sum, hlam_sum, one_mul]
  have hcomb : ∑ i, lam i • (v i - w) = y - w := by
    simp only [smul_sub, Finset.sum_sub_distrib, hy, ← Finset.sum_smul, hlam_sum, one_smul]
  rw [hcomb, real_inner_self_eq_norm_sq]
  ring

private theorem norm_affineComb_two_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (A : ℝ) :
    ‖A • u + (1 - A) • v‖ ^ 2 = A * ‖u‖ ^ 2 + (1 - A) * ‖v‖ ^ 2 - A * (1 - A) * ‖u - v‖ ^ 2 := by
  have h1 : A • u + (1 - A) • v = v + A • (u - v) := by
    rw [sub_smul, smul_sub, one_smul]
    abel
  have h2 : u = v + (u - v) := by abel
  have hn1 := norm_add_sq_real v (A • (u - v))
  have hn2 := norm_add_sq_real v (u - v)
  rw [← h1, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hn1
  rw [← h2] at hn2
  rw [hn1, hn2]
  ring

private theorem eBasis_norm {d : ℕ} (k : Fin d) :
    ‖(WithLp.toLp 2 (Pi.single k 1) : EucSpace d)‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 (Pi.single k 1) : EucSpace d)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp [Pi.single_apply]
  nlinarith [norm_nonneg (WithLp.toLp 2 (Pi.single k 1) : EucSpace d)]

private theorem eBasis_inner {d : ℕ} (k j : Fin d) :
    ⟪(WithLp.toLp 2 (Pi.single k 1) : EucSpace d),
      (WithLp.toLp 2 (Pi.single j 1) : EucSpace d)⟫ = if k = j then 1 else 0 := by
  rw [PiLp.inner_apply, Finset.sum_eq_single k]
  · by_cases hkj : k = j
    · subst hkj
      simp
    · simp [hkj]
  · intro m _ hmk
    simp [Pi.single_apply, hmk]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

/-! ### Section 3.1: Covering Bound and Extremal Configurations for Minicenter Refinement -/

/-- For any $(d+1)$-tuple of vertices $v$ contained in a closed ball $\bar{B}(c_0, \delta)$
($\delta \ge 0$) in a complete real inner product space $E$, every point $y \in \mathrm{conv}(v)$
lies within distance $(1 / \sqrt{2})\,\delta$ of either a vertex $v_i$ or the minicenter
`tupleMinicenter v`. -/
theorem steiner_covering_minicenter_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {d : ℕ} (v : Fin (d + 1) → E)
    (c₀ : E) {δ : ℝ} (hδ : 0 ≤ δ) (hv : ∀ i, ‖v i - c₀‖ ≤ δ)
    {y : E} (hy : y ∈ convexHull ℝ (Set.range v)) :
    ∃ x ∈ Set.range v ∪ {tupleMinicenter v}, ‖x - y‖ ≤ (1 / Real.sqrt 2) * δ := by
  let w := tupleMinicenter v
  have hne : (Set.range v).Nonempty := Set.range_nonempty v
  have hbdd : Bornology.IsBounded (Set.range v) := (Set.finite_range v).isCompact.isBounded
  have hrad_c₀ : Metric.circumradius (Set.range v) c₀ ≤ δ := by
    refine Metric.circumradius_le hne ?_
    rintro _ ⟨i, rfl⟩
    rw [dist_eq_norm, norm_sub_rev]
    exact hv i
  have hrad_w : Metric.circumradius (Set.range v) w ≤ δ := by
    have hmin : Metric.circumradius (Set.range v) w ≤ Metric.circumradius (Set.range v) c₀ := by
      dsimp only [w]
      rw [tupleMinicenter_def]
      exact (Metric.isCircumcenter_iff.mp (Metric.isCircumcenter_circumcenter hne hbdd)) c₀
    exact hmin.trans hrad_c₀
  have hvw : ∀ i, ‖v i - w‖ ≤ δ := by
    intro i
    rw [← dist_eq_norm, dist_comm]
    exact (Metric.dist_le_circumradius hbdd (Set.mem_range_self i) w).trans hrad_w
  obtain ⟨lam, hlam0, hlam1, hcomb⟩ := mem_convexHull_range_iff.mp hy
  have hid := sum_smul_norm_sub_sq v hlam1 y w hcomb
  have hsum_vw : ∑ i, lam i * ‖v i - w‖ ^ 2 ≤ δ ^ 2 := by
    calc
      ∑ i, lam i * ‖v i - w‖ ^ 2 ≤ ∑ i, lam i * δ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hlam0 i)
        nlinarith [hvw i, norm_nonneg (v i - w)]
      _ = δ ^ 2 := by rw [← Finset.sum_mul, hlam1, one_mul]
  have hkey : ‖y - w‖ ^ 2 + ∑ i, lam i * ‖y - v i‖ ^ 2 ≤ δ ^ 2 := by linarith
  by_contra hall
  push Not at hall
  let r₀ : ℝ := (1 / Real.sqrt 2) * δ
  have hr₀_nonneg : 0 ≤ r₀ := by positivity
  have hr₀_sq : 2 * r₀ ^ 2 = δ ^ 2 := by
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    dsimp only [r₀]
    field_simp
    rw [hsq2]
  have hw_gt : r₀ ^ 2 < ‖y - w‖ ^ 2 := by
    have hw1 : r₀ < ‖w - y‖ := hall w (Or.inr rfl)
    rw [norm_sub_rev] at hw1
    nlinarith
  have hvi_gt : ∀ i, r₀ ^ 2 < ‖y - v i‖ ^ 2 := by
    intro i
    have hv1 : r₀ < ‖v i - y‖ := hall (v i) (Or.inl (Set.mem_range_self i))
    rw [norm_sub_rev] at hv1
    nlinarith
  have hsum_gt : r₀ ^ 2 ≤ ∑ i, lam i * ‖y - v i‖ ^ 2 := by
    calc
      r₀ ^ 2 = ∑ i, lam i * r₀ ^ 2 := by rw [← Finset.sum_mul, hlam1, one_mul]
      _ ≤ ∑ i, lam i * ‖y - v i‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hvi_gt i).le (hlam0 i)
  linarith

/-- Reformulation of `steiner_covering_minicenter_ball` in terms of
`euclideanSteinerPoints .minicenter v` and `coveringAlpha .minicenter d`. -/
theorem steiner_covering_minicenter_steinerPoints_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {d : ℕ} (v : Fin (d + 1) → E)
    (c₀ : E) {δ : ℝ} (hδ : 0 ≤ δ) (hv : ∀ i, ‖v i - c₀‖ ≤ δ)
    {y : E} (hy : y ∈ convexHull ℝ (Set.range v)) :
    ∃ x ∈ Set.range v ∪ euclideanSteinerPoints .minicenter v,
      ‖x - y‖ ≤ coveringAlpha .minicenter d * δ := by
  rw [euclideanSteinerPoints_minicenter, coveringAlpha_minicenter]
  exact steiner_covering_minicenter_ball v c₀ hδ hv hy

/-- Unit-ball Euclidean covering bound $1 / \sqrt{2}$ for minicenter refinement in any complete
real inner product space. -/
theorem steiner_covering_minicenter_unitBall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {d : ℕ} (v : Fin (d + 1) → E)
    (hv : ∀ i, ‖v i‖ ≤ 1) {y : E} (hy : y ∈ convexHull ℝ (Set.range v)) :
    ∃ x ∈ Set.range v ∪ {tupleMinicenter v}, ‖x - y‖ ≤ 1 / Real.sqrt 2 := by
  have hv0 : ∀ i, ‖v i - 0‖ ≤ 1 := fun i ↦ by simpa using hv i
  simpa using steiner_covering_minicenter_ball v 0 zero_le_one hv0 hy

/-- Unit-ball Euclidean covering bound $1 / \sqrt{2}$ for minicenter refinement in
$\mathbb{R}^d$. -/
theorem steiner_covering_minicenter {d : ℕ} (v : Fin (d + 1) → EucSpace d)
    (hv : ∀ i, ‖v i‖ ≤ 1) {y : EucSpace d} (hy : y ∈ convexHull ℝ (Set.range v)) :
    ∃ x ∈ Set.range v ∪ {tupleMinicenter v}, ‖x - y‖ ≤ 1 / Real.sqrt 2 :=
  steiner_covering_minicenter_unitBall v hv hy

/-- Extremal spherical vertex tuple $\{-e_1, e_1, e_2, \dots, e_d\}$ in $\mathbb{R}^d$ ($d \ge 2$)
attaining the covering constant $1 / \sqrt{2}$ for minicenter refinement. -/
noncomputable def minicenterExtremalVertices {d : ℕ} (hd : 2 ≤ d) : Fin (d + 1) → EucSpace d :=
  Fin.cases (-WithLp.toLp 2 (Pi.single ⟨0, by omega⟩ 1))
    (fun k ↦ WithLp.toLp 2 (Pi.single k 1))

theorem minicenterExtremalVertices_def {d : ℕ} (hd : 2 ≤ d) :
    minicenterExtremalVertices hd =
      Fin.cases (-WithLp.toLp 2 (Pi.single ⟨0, by omega⟩ 1))
        (fun k ↦ WithLp.toLp 2 (Pi.single k 1)) := by
  rfl

/-- Sharpness of $1 / \sqrt{2}$ for minicenter refinement in every dimension $d \ge 2$: the
affinely independent unit-sphere simplex $v = \{-e_1, e_1, e_2, \dots, e_d\}$ has minicenter $0$,
and the edge midpoint $y = (e_1 + e_2) / 2 \in \mathrm{conv}(v)$ lies at distance at least
$1 / \sqrt{2}$ from every point of $\mathrm{range}(v) \cup \{\mathrm{tupleMinicenter}(v)\}$, with
equality at $e_1$, $e_2$, and $0$. -/
theorem sharpness_steiner_covering_minicenter {d : ℕ} (hd : 2 ≤ d) :
    let v := minicenterExtremalVertices hd
    let e₁ : EucSpace d := WithLp.toLp 2 (Pi.single ⟨0, by omega⟩ 1)
    let e₂ : EucSpace d := WithLp.toLp 2 (Pi.single ⟨1, by omega⟩ 1)
    let y : EucSpace d := ((1 : ℝ) / 2) • (e₁ + e₂)
    (∀ i, ‖v i‖ = 1) ∧
    AffineIndependent ℝ v ∧
    tupleMinicenter v = 0 ∧
    y ∈ convexHull ℝ (Set.range v) ∧
    ‖e₁ - y‖ = 1 / Real.sqrt 2 ∧
    ‖e₂ - y‖ = 1 / Real.sqrt 2 ∧
    ‖tupleMinicenter v - y‖ = 1 / Real.sqrt 2 ∧
    ∀ x ∈ Set.range v ∪ {tupleMinicenter v}, 1 / Real.sqrt 2 ≤ ‖x - y‖ := by
  intro v e₁ e₂ y
  let k₀ : Fin d := ⟨0, by omega⟩
  let k₁ : Fin d := ⟨1, by omega⟩
  have hk₀₁ : k₀ ≠ k₁ := fun h ↦ by simpa [k₀, k₁] using congr_arg Fin.val h
  let e : Fin d → EucSpace d := fun k ↦ WithLp.toLp 2 (Pi.single k 1)
  have hv0 : v 0 = -e k₀ := rfl
  have hv_succ : ∀ k : Fin d, v k.succ = e k := fun _ ↦ rfl
  have hv_unit : ∀ i : Fin (d + 1), ‖v i‖ = 1 := by
    refine Fin.cases ?_ fun k ↦ ?_
    · rw [hv0, norm_neg]; exact eBasis_norm k₀
    · rw [hv_succ]; exact eBasis_norm k
  have hv_aff : AffineIndependent ℝ v := by
    rw [affineIndependent_iff_of_fintype]
    intro c hc_sum hc_vsub
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hc_sum (0 : EucSpace d),
      Finset.weightedVSubOfPoint_apply] at hc_vsub
    simp only [vsub_eq_sub, sub_zero] at hc_vsub
    rw [Fin.sum_univ_succ] at hc_sum
    rw [Fin.sum_univ_succ, hv0] at hc_vsub
    simp_rw [hv_succ] at hc_vsub
    have hcoord : ∀ k : Fin d, (if k = k₀ then -c 0 + c k.succ else c k.succ) = 0 := by
      intro k
      have hk := congr_arg (fun z : EucSpace d ↦ z.ofLp k) hc_vsub
      rw [WithLp.ofLp_add, WithLp.ofLp_sum] at hk
      simp only [WithLp.ofLp_smul, WithLp.ofLp_neg, WithLp.ofLp_zero, Pi.add_apply,
        Finset.sum_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, e,
        Pi.single_apply, smul_eq_mul] at hk
      rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm])
        (fun hk' ↦ (hk' (Finset.mem_univ k)).elim)] at hk
      simp only [↓reduceIte, mul_one] at hk
      by_cases hkk₀ : k = k₀
      · subst hkk₀; simp only [↓reduceIte, mul_neg, mul_one] at hk ⊢; linarith
      · simp only [hkk₀, ↓reduceIte, neg_zero, mul_zero, zero_add] at hk ⊢; exact hk
    have hc_succ_ne : ∀ k : Fin d, k ≠ k₀ → c k.succ = 0 := fun k hk ↦ by
      simpa [hk] using hcoord k
    have hc_k₀ : c k₀.succ = c 0 := by
      have h0 := hcoord k₀; simp only [ite_true] at h0; linarith
    have hsum_succ : ∑ k : Fin d, c k.succ = c 0 := by
      rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ hc_succ_ne k hk)
        (fun hk' ↦ (hk' (Finset.mem_univ k₀)).elim), hc_k₀]
    refine Fin.cases (by linarith) fun k ↦ ?_
    by_cases hk : k = k₀
    · subst hk; linarith
    · exact hc_succ_ne k hk
  have hw_zero : tupleMinicenter v = 0 := by
    have hne : (Set.range v).Nonempty := Set.range_nonempty v
    have hbdd : Bornology.IsBounded (Set.range v) := (Set.finite_range v).isCompact.isBounded
    rw [tupleMinicenter_def]
    symm
    apply Metric.eq_circumcenter_of_isCircumcenter hne hbdd
    rw [Metric.isCircumcenter_iff]
    intro x
    have h0_le : Metric.circumradius (Set.range v) 0 ≤ 1 := by
      refine Metric.circumradius_le hne ?_
      rintro _ ⟨i, rfl⟩
      rw [dist_zero_left, hv_unit i]
    have h1_le : 1 ≤ Metric.circumradius (Set.range v) x := by
      have hd0 : dist x (v 0) ≤ Metric.circumradius (Set.range v) x :=
        Metric.dist_le_circumradius hbdd (Set.mem_range_self 0) x
      have hd1 : dist x (v k₀.succ) ≤ Metric.circumradius (Set.range v) x :=
        Metric.dist_le_circumradius hbdd (Set.mem_range_self k₀.succ) x
      have htri : 2 ≤ dist x (v 0) + dist x (v k₀.succ) := by
        calc
          (2 : ℝ) = ‖(2 : ℝ) • e k₀‖ := by
            rw [norm_smul, Real.norm_eq_abs, eBasis_norm k₀]; norm_num
          _ = dist (v 0) (v k₀.succ) := by
            rw [dist_eq_norm, hv0, hv_succ]
            have heq : -e k₀ - e k₀ = -((2 : ℝ) • e k₀) := by rw [two_smul]; abel
            rw [heq, norm_neg]
          _ ≤ dist (v 0) x + dist x (v k₀.succ) := dist_triangle _ _ _
          _ = dist x (v 0) + dist x (v k₀.succ) := by rw [dist_comm (v 0) x]
      linarith
    exact h0_le.trans h1_le
  have hy_mem : y ∈ convexHull ℝ (Set.range v) := by
    change ((1 : ℝ) / 2) • (v k₀.succ + v k₁.succ) ∈ convexHull ℝ (Set.range v)
    rw [smul_add]
    exact affineComb_two_mem_convexHull_range v k₀.succ k₁.succ
      (by norm_num) (by norm_num) (by norm_num)
  have hsqrt_half : Real.sqrt (1 / 2 : ℝ) = 1 / Real.sqrt 2 := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hy_norm_sq : ‖y‖ ^ 2 = 1 / 2 := by
    have he01 : ‖e k₀ + e k₁‖ ^ 2 = 2 := by
      rw [norm_add_sq_real, eBasis_norm k₀, eBasis_norm k₁, eBasis_inner k₀ k₁, ite_eq_right hk₀₁]
      norm_num
    change ‖((1 : ℝ) / 2) • (e k₀ + e k₁)‖ ^ 2 = 1 / 2
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he01]
    norm_num
  have hdiff_e : ‖e k₀ - e k₁‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, eBasis_norm k₀, eBasis_norm k₁, eBasis_inner k₀ k₁, ite_eq_right hk₀₁]
    norm_num
  have he₀_dist_sq : ‖e₁ - y‖ ^ 2 = 1 / 2 := by
    have heq : e₁ - y = ((1 : ℝ) / 2) • (e₁ - e₂) := by ext p; simp [y]; ring
    rw [heq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    exact (by rw [show e₁ - e₂ = e k₀ - e k₁ from rfl, hdiff_e]; norm_num)
  have he₁_dist_sq : ‖e₂ - y‖ ^ 2 = 1 / 2 := by
    have heq : e₂ - y = (-(1 : ℝ) / 2) • (e₁ - e₂) := by ext p; simp [y]; ring
    rw [heq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    exact (by rw [show e₁ - e₂ = e k₀ - e k₁ from rfl, hdiff_e]; norm_num)
  have norm_of_sq_half : ∀ {z : EucSpace d}, ‖z‖ ^ 2 = 1 / 2 → ‖z‖ = 1 / Real.sqrt 2 := fun hz ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), hz, hsqrt_half]
  refine ⟨hv_unit, hv_aff, hw_zero, hy_mem, norm_of_sq_half he₀_dist_sq,
    norm_of_sq_half he₁_dist_sq, ?_, ?_⟩
  · rw [hw_zero, zero_sub, norm_neg]
    exact norm_of_sq_half hy_norm_sq
  · rintro x (⟨i, rfl⟩ | rfl)
    · have hsq_ge : (1 : ℝ) / 2 ≤ ‖v i - y‖ ^ 2 := by
        refine Fin.cases ?_ ?_ i
        · rw [hv0]
          have h1 : -e₁ - y = -(((3 : ℝ) / 2) • e₁ + ((1 : ℝ) / 2) • e₂) := by
            ext p; simp [y]; ring
          change (1 : ℝ) / 2 ≤ ‖-e₁ - y‖ ^ 2
          rw [h1, norm_neg, show e₁ = e k₀ from rfl, show e₂ = e k₁ from rfl, norm_add_sq_real,
            norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, real_inner_smul_left,
            real_inner_smul_right, eBasis_norm k₀, eBasis_norm k₁, eBasis_inner k₀ k₁,
            ite_eq_right hk₀₁]
          norm_num
        · intro k
          rw [hv_succ]
          by_cases hk0 : k = k₀
          · subst hk0; exact he₀_dist_sq.ge
          · by_cases hk1 : k = k₁
            · subst hk1; exact he₁_dist_sq.ge
            · rw [norm_sub_sq_real, eBasis_norm k, hy_norm_sq]
              have hin : ⟪e k, y⟫ = 0 := by
                change ⟪e k, ((1 : ℝ) / 2) • (e k₀ + e k₁)⟫ = 0
                rw [real_inner_smul_right, inner_add_right, eBasis_inner k k₀, eBasis_inner k k₁,
                  ite_eq_right hk0, ite_eq_right hk1]
                norm_num
              rw [hin]
              norm_num
      rw [← hsqrt_half, ← Real.sqrt_sq (norm_nonneg (v i - y))]
      exact Real.sqrt_le_sqrt hsq_ge
    · rw [hw_zero, zero_sub, norm_neg, norm_of_sq_half hy_norm_sq]

/-- Every regular simplex $v : \mathrm{Fin}(d + 1) \to \mathbb{R}^d$ ($d \ge 1$) inscribed in the
unit sphere ($\lVert v_i \rVert = 1$ and $\langle v_i, v_j \rangle = -1/d$ for $i \ne j$) has both
minicenter $0$ and centroid $0$. -/
theorem regularSimplex_minicenter_and_centroid_eq_zero {d : ℕ} (hd : 1 ≤ d)
    {v : Fin (d + 1) → EucSpace d} (hunit : ∀ i, ‖v i‖ = 1)
    (hinner : ∀ i j, i ≠ j → ⟪v i, v j⟫ = -(1 : ℝ) / (d : ℝ)) :
    tupleMinicenter v = 0 ∧ tupleCentroid v = 0 := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hsum_zero : ∑ i, v i = 0 := by
    have hsq : ‖∑ i, v i‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp_rw [inner_sum]
      have hrow : ∀ i : Fin (d + 1), ∑ j : Fin (d + 1), ⟪v i, v j⟫ = 0 := by
        intro i
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hii : ⟪v i, v i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hunit i, one_pow]
        have herase : ∑ j ∈ Finset.univ.erase i, ⟪v i, v j⟫ =
            ∑ _j ∈ Finset.univ.erase i, (-(1 : ℝ) / (d : ℝ)) :=
          Finset.sum_congr rfl fun j hj ↦ hinner i j (Finset.ne_of_mem_erase hj).symm
        rw [hii, herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
        field_simp
        ring
      simp_rw [hrow, Finset.sum_const_zero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  refine ⟨?_, by rw [tupleCentroid_apply, hsum_zero, smul_zero]⟩
  have hne : (Set.range v).Nonempty := Set.range_nonempty v
  have hbdd : Bornology.IsBounded (Set.range v) := (Set.finite_range v).isCompact.isBounded
  rw [tupleMinicenter_def]
  symm
  apply Metric.eq_circumcenter_of_isCircumcenter hne hbdd
  rw [Metric.isCircumcenter_iff]
  intro x
  have h0_le : Metric.circumradius (Set.range v) 0 ≤ 1 := by
    refine Metric.circumradius_le hne ?_
    rintro _ ⟨i, rfl⟩
    rw [dist_zero_left, hunit i]
  have h1_le : 1 ≤ Metric.circumradius (Set.range v) x := by
    by_contra hlt
    push Not at hlt
    have hall : ∀ i, ‖x - v i‖ ^ 2 < 1 := by
      intro i
      have hi : dist x (v i) < 1 :=
        (Metric.dist_le_circumradius hbdd (Set.mem_range_self i) x).trans_lt hlt
      rw [dist_eq_norm] at hi
      nlinarith [norm_nonneg (x - v i)]
    have hsum_lt : ∑ i : Fin (d + 1), ‖x - v i‖ ^ 2 < (d : ℝ) + 1 := by
      simpa using Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hall i
    have hsum_ge : (d : ℝ) + 1 ≤ ∑ i : Fin (d + 1), ‖x - v i‖ ^ 2 := by
      have hterm : ∀ i, ‖x - v i‖ ^ 2 = ‖x‖ ^ 2 + 1 - 2 * ⟪x, v i⟫ := fun i ↦ by
        rw [norm_sub_sq_real, hunit i]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← inner_sum, hsum_zero,
        inner_zero_right, mul_zero, sub_zero]
      push_cast
      nlinarith [sq_nonneg ‖x‖]
    linarith
  exact h0_le.trans h1_le

/-- For any regular simplex $v : \mathrm{Fin}(d + 1) \to \mathbb{R}^d$ ($d \ge 2$) on $S^{d-1}$,
the worst-case covering distance to $\mathrm{range}(v) \cup \{\mathrm{tupleMinicenter}(v)\}$ over
$\mathrm{conv}(v)$ equals `Metric.jungConst d` ($= \sqrt{d / (2(d + 1))} < 1 / \sqrt{2}$),
attained on the edges at $y = \frac{d + 2}{2(d + 1)} v_0 + \frac{d}{2(d + 1)} v_1$. -/
theorem regularSimplex_steiner_covering_jungConst {d : ℕ} (hd : 2 ≤ d)
    {v : Fin (d + 1) → EucSpace d} (hunit : ∀ i, ‖v i‖ = 1)
    (hinner : ∀ i j, i ≠ j → ⟪v i, v j⟫ = -(1 : ℝ) / (d : ℝ)) :
    let i₀ : Fin (d + 1) := ⟨0, by omega⟩
    let i₁ : Fin (d + 1) := ⟨1, by omega⟩
    let y₀ : EucSpace d :=
      (((d : ℝ) + 2) / (2 * ((d : ℝ) + 1))) • v i₀ +
        ((d : ℝ) / (2 * ((d : ℝ) + 1))) • v i₁
    (∀ y ∈ convexHull ℝ (Set.range v),
      ∃ x ∈ Set.range v ∪ {tupleMinicenter v}, ‖x - y‖ ≤ Metric.jungConst d) ∧
    y₀ ∈ convexHull ℝ (Set.range v) ∧
    ‖v i₀ - y₀‖ = Metric.jungConst d ∧
    ‖tupleMinicenter v - y₀‖ = Metric.jungConst d ∧
    (∀ x ∈ Set.range v ∪ {tupleMinicenter v}, Metric.jungConst d ≤ ‖x - y₀‖) ∧
    Metric.jungConst d < 1 / Real.sqrt 2 := by
  intro i₀ i₁ y₀
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hmc := (regularSimplex_minicenter_and_centroid_eq_zero hd1 hunit hinner).1
  have hcomb_norm_sq : ∀ (lam : Fin (d + 1) → ℝ), ∑ i, lam i = 1 →
      ‖∑ i, lam i • v i‖ ^ 2 =
        (((d : ℝ) + 1) / (d : ℝ)) * (∑ i, lam i ^ 2) - 1 / (d : ℝ) := by
    intro lam hlam1
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [real_inner_smul_left, inner_sum, real_inner_smul_right, Finset.mul_sum]
    have hpair : ∀ i j : Fin (d + 1),
        lam i * (lam j * ⟪v i, v j⟫) =
          (if i = j then (((d : ℝ) + 1) / (d : ℝ)) * lam i ^ 2 else 0) -
            (1 / (d : ℝ)) * (lam i * lam j) := by
      intro i j
      by_cases hij : i = j
      · subst hij
        have hii : ⟪v i, v i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hunit i, one_pow]
        simp only [ite_true, hii]; field_simp; ring
      · simp only [hij, ite_false, zero_sub, hinner i j hij]; ring
    simp_rw [hpair, Finset.sum_sub_distrib]
    have hdiag : (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        if i = j then (((d : ℝ) + 1) / (d : ℝ)) * lam i ^ 2 else 0) =
        (((d : ℝ) + 1) / (d : ℝ)) * ∑ i, lam i ^ 2 := by
      simp_rw [Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum]
    have hoff : (∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (1 / (d : ℝ)) * (lam i * lam j)) =
        1 / (d : ℝ) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hlam1, mul_one]
    rw [hdiag, hoff, Finset.mul_sum]
  have hcomb_inner : ∀ (lam : Fin (d + 1) → ℝ), ∑ i, lam i = 1 → ∀ k : Fin (d + 1),
      ⟪∑ i, lam i • v i, v k⟫ = (((d : ℝ) + 1) / (d : ℝ)) * lam k - 1 / (d : ℝ) := by
    intro lam hlam1 k
    rw [sum_inner]
    simp_rw [real_inner_smul_left]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have hkk : ⟪v k, v k⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hunit k, one_pow]
    have herase : ∑ i ∈ Finset.univ.erase k, lam i * ⟪v i, v k⟫ =
        (-(1 : ℝ) / (d : ℝ)) * ∑ i ∈ Finset.univ.erase k, lam i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hinner i k (Finset.ne_of_mem_erase hi)]; ring
    have hsum_er : ∑ i ∈ Finset.univ.erase k, lam i = 1 - lam k := by
      have hs := hlam1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hs
      linarith
    rw [hkk, herase, hsum_er]; field_simp; ring
  let Jsq : ℝ := (d : ℝ) / (2 * ((d : ℝ) + 1))
  have hJsq_nonneg : 0 ≤ Jsq := by positivity
  have hub : ∀ y ∈ convexHull ℝ (Set.range v),
      ∃ x ∈ Set.range v ∪ {tupleMinicenter v}, ‖x - y‖ ≤ Metric.jungConst d := by
    intro y hy
    obtain ⟨lam, hlam0, hlam1, rfl⟩ := mem_convexHull_range_iff.mp hy
    let y := ∑ i, lam i • v i
    by_cases hall_half : ∀ i, lam i ≤ 1 / 2
    · refine ⟨tupleMinicenter v, Or.inr rfl, ?_⟩
      rw [hmc, zero_sub, norm_neg, ← Real.sqrt_sq (norm_nonneg y), Metric.jungConst_def]
      apply Real.sqrt_le_sqrt
      have hsq_sum : ∑ i, lam i ^ 2 ≤ 1 / 2 := by
        calc
          ∑ i, lam i ^ 2 ≤ ∑ i, (1 / 2 : ℝ) * lam i :=
            Finset.sum_le_sum fun i _ ↦ by nlinarith [hlam0 i, hall_half i]
          _ = 1 / 2 := by rw [← Finset.mul_sum, hlam1, mul_one]
      have hy_le : ‖y‖ ^ 2 ≤ ((d : ℝ) - 1) / (2 * (d : ℝ)) := by
        rw [hcomb_norm_sq lam hlam1]
        have hpos_f : 0 ≤ ((d : ℝ) + 1) / (d : ℝ) := by positivity
        calc
          (((d : ℝ) + 1) / (d : ℝ)) * (∑ i, lam i ^ 2) - 1 / (d : ℝ)
            ≤ (((d : ℝ) + 1) / (d : ℝ)) * (1 / 2) - 1 / (d : ℝ) := by nlinarith
          _ = ((d : ℝ) - 1) / (2 * (d : ℝ)) := by field_simp; ring
      have hcmp : ((d : ℝ) - 1) / (2 * (d : ℝ)) ≤ Jsq := by
        dsimp only [Jsq]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      exact hy_le.trans hcmp
    · push Not at hall_half
      obtain ⟨k, hk_half⟩ := hall_half
      let M := lam k
      have hM_le_one : M ≤ 1 := by
        have hs := hlam1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hs
        linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ.erase k) ↦ hlam0 i]
      have hsq_bound : ∑ i, lam i ^ 2 ≤ M ^ 2 + (1 - M) ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        have hsum_er : ∑ i ∈ Finset.univ.erase k, lam i = 1 - M := by
          have hs := hlam1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hs
          linarith
        linarith [hsum_er ▸ sum_sq_le_sq_sum (Finset.univ.erase k) fun i _ ↦ hlam0 i]
      have hy_bound :
          ‖y‖ ^ 2 ≤ (((d : ℝ) + 1) / (d : ℝ)) * (M ^ 2 + (1 - M) ^ 2) - 1 / (d : ℝ) := by
        rw [hcomb_norm_sq lam hlam1]
        have hpos_f : 0 ≤ ((d : ℝ) + 1) / (d : ℝ) := by positivity
        nlinarith
      by_cases hM_cut : M ≤ ((d : ℝ) + 2) / (2 * ((d : ℝ) + 1))
      · refine ⟨tupleMinicenter v, Or.inr rfl, ?_⟩
        rw [hmc, zero_sub, norm_neg, ← Real.sqrt_sq (norm_nonneg y), Metric.jungConst_def]
        apply Real.sqrt_le_sqrt
        have hquad_le :
            M ^ 2 + (1 - M) ^ 2 ≤ (((d : ℝ) + 1) ^ 2 + 1) / (2 * ((d : ℝ) + 1) ^ 2) := by
          have hdiff : 0 < 2 * M - 1 := by linarith
          have hdiff_le : 2 * M - 1 ≤ 1 / ((d : ℝ) + 1) := by
            have h1 : 2 * M ≤ ((d : ℝ) + 2) / ((d : ℝ) + 1) := by
              calc
                2 * M ≤ 2 * (((d : ℝ) + 2) / (2 * ((d : ℝ) + 1))) := by linarith
                _ = ((d : ℝ) + 2) / ((d : ℝ) + 1) := by field_simp
            have h2 : ((d : ℝ) + 2) / ((d : ℝ) + 1) - 1 = 1 / ((d : ℝ) + 1) := by field_simp; ring
            linarith
          have hsq1 : (2 * M - 1) ^ 2 ≤ (1 / ((d : ℝ) + 1)) ^ 2 := by nlinarith
          have hid1 : M ^ 2 + (1 - M) ^ 2 = (1 + (2 * M - 1) ^ 2) / 2 := by ring
          have hid2 :
              (1 + (1 / ((d : ℝ) + 1)) ^ 2) / 2 =
                (((d : ℝ) + 1) ^ 2 + 1) / (2 * ((d : ℝ) + 1) ^ 2) := by field_simp
          rw [hid1, ← hid2]; linarith
        calc
          ‖y‖ ^ 2 ≤ (((d : ℝ) + 1) / (d : ℝ)) * (M ^ 2 + (1 - M) ^ 2) - 1 / (d : ℝ) := hy_bound
          _ ≤ (((d : ℝ) + 1) / (d : ℝ)) *
                ((((d : ℝ) + 1) ^ 2 + 1) / (2 * ((d : ℝ) + 1) ^ 2)) - 1 / (d : ℝ) := by
            have hpos_f : 0 ≤ ((d : ℝ) + 1) / (d : ℝ) := by positivity
            nlinarith
          _ = Jsq := by dsimp only [Jsq]; field_simp; ring
      · push Not at hM_cut
        refine ⟨v k, Or.inl (Set.mem_range_self k), ?_⟩
        rw [← Real.sqrt_sq (norm_nonneg (v k - y)), Metric.jungConst_def]
        apply Real.sqrt_le_sqrt
        have hvky : ‖v k - y‖ ^ 2 ≤ (2 * ((d : ℝ) + 1) / (d : ℝ)) * (1 - M) ^ 2 := by
          rw [norm_sub_rev, norm_sub_sq_real, hunit k, hcomb_inner lam hlam1 k]
          calc
            ‖y‖ ^ 2 - 2 * ((((d : ℝ) + 1) / (d : ℝ)) * M - 1 / (d : ℝ)) + 1 ^ 2
              ≤ ((((d : ℝ) + 1) / (d : ℝ)) * (M ^ 2 + (1 - M) ^ 2) - 1 / (d : ℝ)) -
                  2 * ((((d : ℝ) + 1) / (d : ℝ)) * M - 1 / (d : ℝ)) + 1 := by linarith
            _ = (2 * ((d : ℝ) + 1) / (d : ℝ)) * (1 - M) ^ 2 := by field_simp; ring
        have h1M : 1 - M < (d : ℝ) / (2 * ((d : ℝ) + 1)) := by
          have h1 :
              1 - ((d : ℝ) + 2) / (2 * ((d : ℝ) + 1)) = (d : ℝ) / (2 * ((d : ℝ) + 1)) := by
            field_simp; ring
          linarith
        have h1M_sq : (1 - M) ^ 2 ≤ ((d : ℝ) / (2 * ((d : ℝ) + 1))) ^ 2 := by nlinarith [hM_le_one]
        calc
          ‖v k - y‖ ^ 2 ≤ (2 * ((d : ℝ) + 1) / (d : ℝ)) * (1 - M) ^ 2 := hvky
          _ ≤ (2 * ((d : ℝ) + 1) / (d : ℝ)) * ((d : ℝ) / (2 * ((d : ℝ) + 1))) ^ 2 :=
            mul_le_mul_of_nonneg_left h1M_sq (by positivity)
          _ = Jsq := by dsimp only [Jsq]; field_simp
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congr_arg Fin.val h
  let a₀ : ℝ := ((d : ℝ) + 2) / (2 * ((d : ℝ) + 1))
  let a₁ : ℝ := (d : ℝ) / (2 * ((d : ℝ) + 1))
  have ha_sum : a₀ + a₁ = 1 := by dsimp only [a₀, a₁]; field_simp; ring
  have hy₀_mem : y₀ ∈ convexHull ℝ (Set.range v) :=
    affineComb_two_mem_convexHull_range v i₀ i₁ (by positivity) (by positivity) ha_sum
  have hy₀_norm_sq : ‖y₀‖ ^ 2 = Jsq := by
    change ‖a₀ • v i₀ + a₁ • v i₁‖ ^ 2 = Jsq
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      real_inner_smul_left, real_inner_smul_right, hunit i₀, hunit i₁, hinner i₀ i₁ hi₀₁,
      mul_one, mul_one, sq_abs, sq_abs]
    dsimp only [a₀, a₁, Jsq]; field_simp; ring
  have hy₀_inner : ∀ k : Fin (d + 1), ⟪v k, y₀⟫ = a₀ * ⟪v k, v i₀⟫ + a₁ * ⟪v k, v i₁⟫ := by
    intro k
    change ⟪v k, a₀ • v i₀ + a₁ • v i₁⟫ = _
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hvi₀_sq : ‖v i₀ - y₀‖ ^ 2 = Jsq := by
    rw [norm_sub_sq_real, hunit i₀, hy₀_norm_sq, hy₀_inner i₀, real_inner_self_eq_norm_sq,
      hunit i₀, hinner i₀ i₁ hi₀₁]
    dsimp only [a₀, a₁, Jsq]; field_simp; ring
  have hnorm_jung : ∀ {z : EucSpace d}, ‖z‖ ^ 2 = Jsq → ‖z‖ = Metric.jungConst d := fun hz ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), hz, ← Metric.jungConst_def]
  refine ⟨hub, hy₀_mem, hnorm_jung hvi₀_sq, ?_, ?_, ?_⟩
  · rw [hmc, zero_sub, norm_neg]; exact hnorm_jung hy₀_norm_sq
  · rintro x (⟨i, rfl⟩ | rfl)
    · have hsq_ge : Jsq ≤ ‖v i - y₀‖ ^ 2 := by
        by_cases hi0 : i = i₀
        · subst hi0; exact hvi₀_sq.ge
        · rw [norm_sub_sq_real, hunit i, hy₀_norm_sq, hy₀_inner i, hinner i i₀ hi0]
          by_cases hi1 : i = i₁
          · subst hi1
            rw [real_inner_self_eq_norm_sq, hunit i₁]
            have hval : 1 ^ 2 - 2 * (a₀ * (-1 / (d : ℝ)) + a₁ * 1 ^ 2) = 2 / (d : ℝ) := by
              dsimp only [a₀, a₁]; field_simp; ring
            have hpos2 : (0 : ℝ) ≤ 2 / (d : ℝ) := by positivity
            linarith
          · rw [hinner i i₁ hi1]
            have hval : 1 ^ 2 - 2 * (a₀ * (-1 / (d : ℝ)) + a₁ * (-1 / (d : ℝ))) =
                1 + 2 / (d : ℝ) := by
              dsimp only [a₀, a₁]; field_simp; ring
            have hpos2 : (0 : ℝ) ≤ 1 + 2 / (d : ℝ) := by positivity
            linarith
      rw [Metric.jungConst_def, ← Real.sqrt_sq (norm_nonneg (v i - y₀))]
      exact Real.sqrt_le_sqrt hsq_ge
    · rw [hmc, zero_sub, norm_neg, hnorm_jung hy₀_norm_sq]
  · exact Metric.jungConst_lt_inv_sqrt_two d

/-! ### Section 3.2: Covering Bound and Extremal Configurations for Centroid Refinement -/

private theorem steiner_covering_centroid_sorted_two {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {u : Fin 3 → E} (hu_ball : ∀ i, ‖u i‖ ≤ 1) {lam : Fin 3 → ℝ}
    (hlam_nonneg : ∀ i, 0 ≤ lam i) (hlam_sum : ∑ i, lam i = 1)
    (h01 : lam 1 ≤ lam 0) (h12 : lam 2 ≤ lam 1) {y : E} (hlam_comb : ∑ i, lam i • u i = y) :
    ∃ x ∈ Set.range u ∪ {tupleCentroid u}, ‖x - y‖ ≤ 2 / 3 := by
  have hsum3 : lam 0 + lam 1 + lam 2 = 1 := by
    simpa [Fin.sum_univ_three, add_assoc] using hlam_sum
  have h0_nonneg := hlam_nonneg 0
  have h1_nonneg := hlam_nonneg 1
  have h2_nonneg := hlam_nonneg 2
  by_cases h0_large : (2 : ℝ) / 3 ≤ lam 0
  · refine ⟨u 0, Or.inl (Set.mem_range_self 0), ?_⟩
    have hdiff : u 0 - y = (1 - lam 0) • u 0 - lam 1 • u 1 - lam 2 • u 2 := by
      rw [← hlam_comb, Fin.sum_univ_three, sub_smul, one_smul]
      abel
    calc
      ‖u 0 - y‖ = ‖(1 - lam 0) • u 0 + (-(lam 1 • u 1)) + (-(lam 2 • u 2))‖ := by
        congr 1; rw [hdiff]; abel
      _ ≤ ‖(1 - lam 0) • u 0 + (-(lam 1 • u 1))‖ + ‖-(lam 2 • u 2)‖ := norm_add_le _ _
      _ ≤ ‖(1 - lam 0) • u 0‖ + ‖-(lam 1 • u 1)‖ + ‖-(lam 2 • u 2)‖ := by
        linarith [norm_add_le ((1 - lam 0) • u 0) (-(lam 1 • u 1))]
      _ = |1 - lam 0| * ‖u 0‖ + |lam 1| * ‖u 1‖ + |lam 2| * ‖u 2‖ := by
        simp only [norm_neg, norm_smul, Real.norm_eq_abs]
      _ ≤ |1 - lam 0| * 1 + |lam 1| * 1 + |lam 2| * 1 := by
        gcongr
        · exact hu_ball 0
        · exact hu_ball 1
        · exact hu_ball 2
      _ ≤ 2 / 3 := by
        rw [abs_of_nonneg (by linarith), abs_of_nonneg h1_nonneg, abs_of_nonneg h2_nonneg]
        linarith
  · push Not at h0_large
    refine ⟨tupleCentroid u, Or.inr rfl, ?_⟩
    have h3 : (((2 : ℕ) : ℝ) + 1)⁻¹ = 1 / 3 := by norm_num
    have hdiff : y - tupleCentroid u = ∑ i : Fin 3, (lam i - 1 / 3) • u i := by
      rw [← hlam_comb, tupleCentroid_apply, h3, Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (sub_smul (lam i) (1 / 3) (u i)).symm
    calc
      ‖tupleCentroid u - y‖ = ‖y - tupleCentroid u‖ := norm_sub_rev _ _
      _ ≤ ∑ i : Fin 3, ‖(lam i - 1 / 3) • u i‖ := by rw [hdiff]; exact norm_sum_le _ _
      _ ≤ ∑ i : Fin 3, |lam i - 1 / 3| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (hu_ball i)
      _ = |lam 0 - 1 / 3| + |lam 1 - 1 / 3| + |lam 2 - 1 / 3| := by
        simp [Fin.sum_univ_three, add_assoc]
      _ ≤ 2 / 3 := by
        have ha0 : |lam 0 - 1 / 3| = lam 0 - 1 / 3 := abs_of_nonneg (by linarith)
        have ha2 : |lam 2 - 1 / 3| = -(lam 2 - 1 / 3) := abs_of_nonpos (by linarith)
        rw [ha0, ha2]
        by_cases h1_cut : lam 1 ≤ 1 / 3
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith

private theorem steiner_covering_centroid_sorted_gt_half {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {d : ℕ} (hd3 : 3 ≤ d) {u : Fin (d + 1) → E}
    (hu_ball : ∀ i, ‖u i‖ ≤ 1) {lam : Fin (d + 1) → ℝ} (hlam_nonneg : ∀ i, 0 ≤ lam i)
    (hlam_sum : ∑ i, lam i = 1) (h0_half : 1 / 2 < lam 0) {y : E}
    (hlam_comb : ∑ i, lam i • u i = y)
    (hu0_far : ((d : ℝ) ^ 2 - 1) / ((d : ℝ) ^ 2 + 1) < ‖u 0 - y‖) :
    ‖tupleCentroid u - y‖ ≤ ((d : ℝ) ^ 2 - 1) / ((d : ℝ) ^ 2 + 1) := by
  let α : ℝ := ((d : ℝ) ^ 2 - 1) / ((d : ℝ) ^ 2 + 1)
  let β : ℝ := ((d : ℝ) - 1) / ((d : ℝ) + 1)
  let t : ℝ := (2 * (d : ℝ)) / ((d : ℝ) ^ 2 + 1)
  have hd_cast : (3 : ℝ) ≤ d := by exact_mod_cast hd3
  have hd_sub_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hd_add_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hd_sq_pos : (0 : ℝ) < (d : ℝ) ^ 2 + 1 := by positivity
  have hα_pos : 0 < α :=
    div_pos (by linarith [show (9 : ℝ) ≤ (d : ℝ) ^ 2 by nlinarith]) hd_sq_pos
  have hβ_pos : 0 < β := div_pos hd_sub_pos hd_add_pos
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  have hαt_sq : α ^ 2 + t ^ 2 = 1 := by dsimp only [α, t]; field_simp; ring
  have hβαt : β * (1 + t) = α := by dsimp only [α, β, t]; field_simp; ring
  have hu0_close : α < ‖u 0 - y‖ := hu0_far
  have hsum_succ : lam 0 + ∑ j : Fin d, lam j.succ = 1 := by
    simpa only [Fin.sum_univ_succ] using hlam_sum
  have h0_lt_one : lam 0 < 1 := by
    have hle : lam 0 ≤ 1 := by
      linarith [Finset.sum_nonneg fun j (_ : j ∈ (Finset.univ : Finset (Fin d))) ↦
        hlam_nonneg j.succ]
    rcases hle.eq_or_lt with h0_eq | hlt
    · exfalso
      have hsum0 : ∑ j : Fin d, lam j.succ = 0 := by linarith
      have hsucc_zero : ∀ j : Fin d, lam j.succ = 0 := fun j ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hlam_nonneg k.succ).mp hsum0 j
          (Finset.mem_univ j)
      have hy_eq : y = u 0 := by
        rw [← hlam_comb, Fin.sum_univ_succ, h0_eq, one_smul]
        have hs0 : ∑ j : Fin d, lam j.succ • u j.succ = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by rw [hsucc_zero j, zero_smul]
        rw [hs0, add_zero]
      rw [hy_eq, sub_self, norm_zero] at hu0_close
      linarith
    · exact hlt
  have h1_sub_pos : 0 < 1 - lam 0 := by linarith
  let θ : Fin d → ℝ := fun j ↦ lam j.succ / (1 - lam 0)
  have hθ_nonneg : ∀ j, 0 ≤ θ j := fun j ↦ div_nonneg (hlam_nonneg j.succ) h1_sub_pos.le
  have hθ_sum : ∑ j : Fin d, θ j = 1 := by
    dsimp only [θ]
    rw [← Finset.sum_div, show (∑ j : Fin d, lam j.succ) = 1 - lam 0 by linarith,
      div_self h1_sub_pos.ne']
  let z : E := ∑ j : Fin d, θ j • u j.succ
  have hz_norm : ‖z‖ ≤ 1 :=
    norm_sum_smul_le_of_ball (fun j ↦ hu_ball j.succ) hθ_nonneg hθ_sum
  have hy_decomp : y = lam 0 • u 0 + (1 - lam 0) • z := by
    rw [← hlam_comb, Fin.sum_univ_succ]
    congr 1
    dsimp only [z, θ]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_div_cancel₀ _ h1_sub_pos.ne']
  have hy_sub_u0 : y - u 0 = (1 - lam 0) • (z - u 0) := by
    rw [hy_decomp, smul_sub, sub_smul, sub_smul, one_smul, one_smul]
    abel
  have hlam0_upper₁ : lam 0 < 1 - α / 2 := by
    have hzu0 : ‖z - u 0‖ ≤ 2 :=
      (norm_sub_le z (u 0)).trans (by linarith [hz_norm, hu_ball 0])
    have hlt : α < 2 * (1 - lam 0) := by
      calc
        α < ‖u 0 - y‖ := hu0_close
        _ = ‖y - u 0‖ := norm_sub_rev _ _
        _ = (1 - lam 0) * ‖z - u 0‖ := by
          rw [hy_sub_u0, norm_smul, Real.norm_eq_abs, abs_of_pos h1_sub_pos]
        _ ≤ (1 - lam 0) * 2 := mul_le_mul_of_nonneg_left hzu0 h1_sub_pos.le
        _ = 2 * (1 - lam 0) := by ring
    linarith
  have hlam0_upper₂ : ((d : ℝ) ^ 2 + 1) * lam 0 < (d : ℝ) ^ 2 - (d : ℝ) + 1 := by
    have h1 : 2 * (((d : ℝ) ^ 2 + 1) * (1 - α / 2)) = (d : ℝ) ^ 2 + 3 := by
      dsimp only [α]; field_simp; ring
    have h2 : 2 * (((d : ℝ) ^ 2 + 1) * lam 0) < 2 * (((d : ℝ) ^ 2 + 1) * (1 - α / 2)) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlam0_upper₁ hd_sq_pos) two_pos
    have hsq3 : 0 ≤ (d : ℝ) ^ 2 - 6 * (d : ℝ) + 9 := by
      have hs : ((d : ℝ) - 3) ^ 2 = (d : ℝ) ^ 2 - 6 * (d : ℝ) + 9 := by ring
      linarith [sq_nonneg ((d : ℝ) - 3)]
    linarith
  let η : Fin d → ℝ := fun j ↦ (1 - θ j) / ((d : ℝ) - 1)
  have hη_nonneg : ∀ j, 0 ≤ η j := by
    intro j
    have hθ_le : θ j ≤ 1 :=
      hθ_sum ▸ Finset.single_le_sum (fun k _ ↦ hθ_nonneg k) (Finset.mem_univ j)
    exact div_nonneg (by linarith) hd_sub_pos.le
  have hη_sum : ∑ j : Fin d, η j = 1 := by
    dsimp only [η]
    rw [← Finset.sum_div]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hθ_sum]
    exact div_self hd_sub_pos.ne'
  let w : E := ∑ j : Fin d, η j • u j.succ
  have hw_norm : ‖w‖ ≤ 1 :=
    norm_sum_smul_le_of_ball (fun j ↦ hu_ball j.succ) hη_nonneg hη_sum
  have hzw_sum : z + ((d : ℝ) - 1) • w = ∑ j : Fin d, u j.succ := by
    dsimp only [z, w, η]
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, mul_div_cancel₀ _ hd_sub_pos.ne', ← add_smul, add_sub_cancel, one_smul]
  let A : ℝ := (((d : ℝ) + 1) * lam 0 - 1) / ((d : ℝ) - 1)
  let x : E := A • u 0 + (1 - A) • z
  have hyc_eq : y - tupleCentroid u = β • (x - w) := by
    have hcent_eq :
        tupleCentroid u = (((d : ℝ) + 1))⁻¹ • (u 0 + (z + ((d : ℝ) - 1) • w)) := by
      rw [tupleCentroid_apply, Fin.sum_univ_succ, hzw_sum]
    have hc_u0 : lam 0 - (((d : ℝ) + 1))⁻¹ = β * A := by dsimp only [β, A]; field_simp
    have hc_z : 1 - lam 0 - (((d : ℝ) + 1))⁻¹ = β * (1 - A) := by
      dsimp only [β, A]; field_simp; ring
    have hc_w : (((d : ℝ) + 1))⁻¹ * ((d : ℝ) - 1) = β := by dsimp only [β]; field_simp
    rw [hy_decomp, hcent_eq]
    dsimp only [x]
    simp only [smul_add, smul_sub, smul_smul]
    rw [← hc_u0, ← hc_z, hc_w]
    simp only [sub_smul, one_smul]
    abel
  have hA_quad_gt : (1 - lam 0) ^ 2 < A * (1 - A) := by
    have hid :
        A * (1 - A) - (1 - lam 0) ^ 2 =
          (2 * lam 0 - 1) * ((d : ℝ) ^ 2 - (d : ℝ) + 1 - ((d : ℝ) ^ 2 + 1) * lam 0) /
            ((d : ℝ) - 1) ^ 2 := by
      dsimp only [A]; field_simp; ring
    have hpos :
        0 < (2 * lam 0 - 1) * ((d : ℝ) ^ 2 - (d : ℝ) + 1 - ((d : ℝ) ^ 2 + 1) * lam 0) /
          ((d : ℝ) - 1) ^ 2 :=
      div_pos (mul_pos (by linarith) (by linarith)) (sq_pos_of_pos hd_sub_pos)
    linarith
  have hA_pos : 0 < A := by
    dsimp only [A]
    have hnum : 1 < ((d : ℝ) + 1) * lam 0 := by
      calc
        (1 : ℝ) < 4 * (1 / 2) := by norm_num
        _ ≤ ((d : ℝ) + 1) * (1 / 2) := by linarith
        _ < ((d : ℝ) + 1) * lam 0 := mul_lt_mul_of_pos_left h0_half hd_add_pos
    exact div_pos (by linarith) hd_sub_pos
  have h1A_pos : 0 < 1 - A :=
    (pos_iff_pos_of_mul_pos (lt_of_le_of_lt (sq_nonneg _) hA_quad_gt)).mp hA_pos
  have hx_sq_lt : ‖x‖ ^ 2 < t ^ 2 := by
    have hx_id := norm_affineComb_two_sq (u 0) z A
    have hu0_sq : ‖u 0‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hu_ball 0)
    have hz_sq : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz_norm
    have hnorm_rev : ‖u 0 - z‖ ^ 2 = ‖z - u 0‖ ^ 2 := by rw [norm_sub_rev]
    have hy_u0_sq : (1 - lam 0) ^ 2 * ‖z - u 0‖ ^ 2 = ‖u 0 - y‖ ^ 2 := by
      rw [norm_sub_rev (u 0) y, hy_sub_u0, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hlin_part : A * ‖u 0‖ ^ 2 + (1 - A) * ‖z‖ ^ 2 ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left hu0_sq hA_pos.le
      have h2 := mul_le_mul_of_nonneg_left hz_sq h1A_pos.le
      linarith
    have hquad_part :
        (1 - lam 0) ^ 2 * ‖z - u 0‖ ^ 2 ≤ A * (1 - A) * ‖z - u 0‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hA_quad_gt.le (sq_nonneg _)
    have hα_lt_sq : α ^ 2 < ‖u 0 - y‖ ^ 2 :=
      sq_lt_sq.mpr (by rwa [abs_of_pos hα_pos, abs_of_nonneg (norm_nonneg _)])
    rw [hx_id, hnorm_rev]
    linarith
  have hx_le_t : ‖x‖ ≤ t := by
    rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_sq ht_pos.le]
    exact Real.sqrt_le_sqrt hx_sq_lt.le
  calc
    ‖tupleCentroid u - y‖ = ‖y - tupleCentroid u‖ := norm_sub_rev _ _
    _ = ‖β • (x - w)‖ := by rw [hyc_eq]
    _ = β * ‖x - w‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hβ_pos]
    _ ≤ β * (‖x‖ + ‖w‖) := mul_le_mul_of_nonneg_left (norm_sub_le x w) hβ_pos.le
    _ ≤ β * (t + 1) := mul_le_mul_of_nonneg_left (add_le_add hx_le_t hw_norm) hβ_pos.le
    _ = α := by rw [add_comm t 1, hβαt]

/-- Unit-ball Euclidean covering bound $\alpha_d = \mathrm{centroidAlpha}\, d$ ($d \ge 2$) for
centroid refinement in any real inner product space $E$: for every $y \in \mathrm{conv}(v)$ with
$\lVert v_i \rVert \le 1$, some point of $\mathrm{range}(v) \cup \{\mathrm{tupleCentroid}(v)\}$
lies within distance `centroidAlpha d` of $y$. -/
theorem steiner_covering_centroid_unitBall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {d : ℕ} (hd : 2 ≤ d) (v : Fin (d + 1) → E)
    (hv : ∀ i, ‖v i‖ ≤ 1) {y : E} (hy : y ∈ convexHull ℝ (Set.range v)) :
    ∃ x ∈ Set.range v ∪ {tupleCentroid v}, ‖x - y‖ ≤ centroidAlpha d := by
  obtain ⟨lam₀, hlam₀_nonneg, hlam₀_sum, hlam₀_comb⟩ := mem_convexHull_range_iff.mp hy
  let σ : Equiv.Perm (Fin (d + 1)) := Tuple.sort (fun i ↦ OrderDual.toDual (lam₀ i))
  have hanti : ∀ ⦃i j : Fin (d + 1)⦄, i ≤ j → lam₀ (σ j) ≤ lam₀ (σ i) :=
    Tuple.monotone_sort (fun i ↦ OrderDual.toDual (lam₀ i))
  let u : Fin (d + 1) → E := fun i ↦ v (σ i)
  let lam : Fin (d + 1) → ℝ := fun i ↦ lam₀ (σ i)
  have hu_range : Set.range u = Set.range v := σ.surjective.range_comp v
  have hu_cent : tupleCentroid u = tupleCentroid v := by
    rw [tupleCentroid_apply, tupleCentroid_apply]
    exact congr_arg _ (Equiv.sum_comp σ v)
  have hu_ball : ∀ i, ‖u i‖ ≤ 1 := fun i ↦ hv (σ i)
  have hlam_nonneg : ∀ i, 0 ≤ lam i := fun i ↦ hlam₀_nonneg (σ i)
  have hlam_sum : ∑ i, lam i = 1 := (Equiv.sum_comp σ lam₀).trans hlam₀_sum
  have hlam_comb : ∑ i, lam i • u i = y :=
    (Equiv.sum_comp σ fun i ↦ lam₀ i • v i).trans hlam₀_comb
  have hlam_le_zero : ∀ i, lam i ≤ lam 0 := fun i ↦ hanti (Fin.zero_le i)
  rw [← hu_range, ← hu_cent]
  by_cases hd2 : d = 2
  · subst hd2
    rw [centroidAlpha_two]
    exact steiner_covering_centroid_sorted_two hu_ball hlam_nonneg hlam_sum
      (hanti (by decide : (0 : Fin 3) ≤ 1)) (hanti (by decide : (1 : Fin 3) ≤ 2)) hlam_comb
  · have hd3 : 3 ≤ d := by omega
    rw [centroidAlpha_of_three_le hd3]
    let α : ℝ := ((d : ℝ) ^ 2 - 1) / ((d : ℝ) ^ 2 + 1)
    let β : ℝ := ((d : ℝ) - 1) / ((d : ℝ) + 1)
    let t : ℝ := (2 * (d : ℝ)) / ((d : ℝ) ^ 2 + 1)
    have hd_cast : (3 : ℝ) ≤ d := by exact_mod_cast hd3
    have hd_sub_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have hd_add_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hd_sq_pos : (0 : ℝ) < (d : ℝ) ^ 2 + 1 := by positivity
    have hβ_pos : 0 < β := div_pos hd_sub_pos hd_add_pos
    have ht_pos : 0 < t := by dsimp only [t]; positivity
    have hαt_sq : α ^ 2 + t ^ 2 = 1 := by dsimp only [α, t]; field_simp; ring
    have hβαt : β * (1 + t) = α := by dsimp only [α, β, t]; field_simp; ring
    by_cases h0_half : lam 0 ≤ 1 / 2
    · let μ : Fin (d + 1) → ℝ := fun i ↦ (1 - 2 * lam i) / ((d : ℝ) - 1)
      have hμ_nonneg : ∀ i, 0 ≤ μ i := fun i ↦ by
        have hi : lam i ≤ 1 / 2 := (hlam_le_zero i).trans h0_half
        exact div_nonneg (by linarith) hd_sub_pos.le
      have hμ_sum : ∑ i, μ i = 1 := by
        dsimp only [μ]
        rw [← Finset.sum_div]
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum, hlam_sum, mul_one]
        push_cast; field_simp; ring
      let z : E := ∑ i, μ i • u i
      have hz_norm : ‖z‖ ≤ 1 := norm_sum_smul_le_of_ball hu_ball hμ_nonneg hμ_sum
      have hyc_eq : y - tupleCentroid u = β • (y - z) := by
        rw [← hlam_comb, tupleCentroid_apply, Finset.smul_sum, ← Finset.sum_sub_distrib, smul_sub]
        dsimp only [z]
        rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul, smul_smul, ← sub_smul, ← sub_smul]
        congr 1; dsimp only [β, μ]; field_simp; ring
      have hyc_bound : ‖tupleCentroid u - y‖ ≤ β * (1 + ‖y‖) := by
        calc
          ‖tupleCentroid u - y‖ = ‖y - tupleCentroid u‖ := norm_sub_rev _ _
          _ = ‖β • (y - z)‖ := by rw [hyc_eq]
          _ = β * ‖y - z‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hβ_pos]
          _ ≤ β * (‖y‖ + ‖z‖) := mul_le_mul_of_nonneg_left (norm_sub_le y z) hβ_pos.le
          _ ≤ β * (1 + ‖y‖) := mul_le_mul_of_nonneg_left (by linarith) hβ_pos.le
      by_cases hy_le_t : ‖y‖ ≤ t
      · refine ⟨tupleCentroid u, Or.inr rfl, ?_⟩
        exact hyc_bound.trans ((mul_le_mul_of_nonneg_left (by linarith) hβ_pos.le).trans hβαt.le)
      · push Not at hy_le_t
        have hid := sum_smul_norm_sub_sq u hlam_sum y 0 hlam_comb
        simp only [sub_zero] at hid
        have hsum_u : ∑ i, lam i * ‖u i‖ ^ 2 ≤ 1 := by
          calc
            ∑ i, lam i * ‖u i‖ ^ 2 ≤ ∑ i, lam i * 1 :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
                (pow_le_one₀ (norm_nonneg _) (hu_ball i)) (hlam_nonneg i)
            _ = 1 := by rw [← Finset.sum_mul, hlam_sum, mul_one]
        have hsum_lt : ∑ i, lam i * ‖y - u i‖ ^ 2 < α ^ 2 := by
          have ht_sq : t ^ 2 < ‖y‖ ^ 2 :=
            sq_lt_sq.mpr (by rwa [abs_of_pos ht_pos, abs_of_nonneg (norm_nonneg _)])
          linarith
        by_contra hall_gt
        push Not at hall_gt
        have hα_nonneg : 0 ≤ α := div_nonneg (by nlinarith) hd_sq_pos.le
        have hvi_gt : ∀ i, α ^ 2 ≤ ‖y - u i‖ ^ 2 := fun i ↦ by
          have hi : α ≤ ‖y - u i‖ := by
            rw [norm_sub_rev]
            exact (hall_gt (u i) (Or.inl (Set.mem_range_self i))).le
          exact sq_le_sq.mpr (by rwa [abs_of_nonneg hα_nonneg, abs_of_nonneg (norm_nonneg _)])
        have hsum_ge : α ^ 2 ≤ ∑ i, lam i * ‖y - u i‖ ^ 2 := by
          calc
            α ^ 2 = ∑ i, lam i * α ^ 2 := by rw [← Finset.sum_mul, hlam_sum, one_mul]
            _ ≤ ∑ i, lam i * ‖y - u i‖ ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hvi_gt i) (hlam_nonneg i)
        linarith
    · push Not at h0_half
      by_cases hu0_close : ‖u 0 - y‖ ≤ α
      · exact ⟨u 0, Or.inl (Set.mem_range_self 0), hu0_close⟩
      · push Not at hu0_close
        exact ⟨tupleCentroid u, Or.inr rfl,
          steiner_covering_centroid_sorted_gt_half hd3 hu_ball hlam_nonneg hlam_sum h0_half
            hlam_comb hu0_close⟩

/-- Scaled-ball Euclidean covering bound $\alpha_d\,\delta$ ($d \ge 2$, $\delta \ge 0$) for
centroid refinement in any real inner product space $E$. -/
theorem steiner_covering_centroid_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {d : ℕ} (hd : 2 ≤ d) (v : Fin (d + 1) → E)
    (c₀ : E) {δ : ℝ} (hδ : 0 ≤ δ) (hv : ∀ i, ‖v i - c₀‖ ≤ δ)
    {y : E} (hy : y ∈ convexHull ℝ (Set.range v)) :
    ∃ x ∈ Set.range v ∪ {tupleCentroid v}, ‖x - y‖ ≤ centroidAlpha d * δ := by
  obtain ⟨lam, hlam0, hlam1, hcomb⟩ := mem_convexHull_range_iff.mp hy
  rcases hδ.eq_or_lt with rfl | hδ_pos
  · have hv_eq : ∀ i, v i = c₀ := fun i ↦ sub_eq_zero.mp (norm_le_zero_iff.mp (hv i))
    have hy_eq : y = c₀ := by
      rw [← hcomb]; simp only [hv_eq, ← Finset.sum_smul, hlam1, one_smul]
    refine ⟨v 0, Or.inl (Set.mem_range_self 0), ?_⟩
    rw [hv_eq 0, hy_eq, sub_self, norm_zero, mul_zero]
  · let v' : Fin (d + 1) → E := fun i ↦ δ⁻¹ • (v i - c₀)
    let y' : E := δ⁻¹ • (y - c₀)
    have hv'_ball : ∀ i, ‖v' i‖ ≤ 1 := fun i ↦ by
      dsimp only [v']
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ_pos)]
      exact (inv_mul_le_iff₀ hδ_pos).mpr (by simpa using hv i)
    have hy'_mem : y' ∈ convexHull ℝ (Set.range v') := by
      rw [mem_convexHull_range_iff]
      refine ⟨lam, hlam0, hlam1, ?_⟩
      dsimp only [v', y']
      simp_rw [smul_comm _ δ⁻¹, ← Finset.smul_sum, smul_sub, Finset.sum_sub_distrib, hcomb,
        ← Finset.sum_smul, hlam1, one_smul, smul_sub]
    obtain ⟨x', hx'_mem, hx'_dist⟩ := steiner_covering_centroid_unitBall hd v' hv'_ball hy'_mem
    refine ⟨c₀ + δ • x', ?_, ?_⟩
    · rcases hx'_mem with ⟨i, rfl⟩ | rfl
      · exact Or.inl ⟨i, by dsimp only [v']; rw [smul_smul, mul_inv_cancel₀ hδ_pos.ne', one_smul,
          add_sub_cancel]⟩
      · right
        rw [Set.mem_singleton_iff, tupleCentroid_apply, tupleCentroid_apply]
        dsimp only [v']
        rw [← Finset.smul_sum, smul_comm (((d : ℝ) + 1)⁻¹) δ⁻¹, smul_smul δ δ⁻¹,
          mul_inv_cancel₀ hδ_pos.ne', one_smul, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul]
        push_cast
        rw [inv_mul_cancel₀ (by positivity), one_smul, add_sub_cancel]
    · have hsub : (c₀ + δ • x') - y = δ • (x' - y') := by
        dsimp only [y']; rw [smul_sub, smul_smul, mul_inv_cancel₀ hδ_pos.ne', one_smul]; abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right hx'_dist hδ_pos.le

/-- Reformulation of `steiner_covering_centroid_ball` in terms of
`euclideanSteinerPoints .centroid v` and `coveringAlpha .centroid d`. -/
theorem steiner_covering_centroid_steinerPoints_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {d : ℕ} (hd : 2 ≤ d) (v : Fin (d + 1) → E)
    (c₀ : E) {δ : ℝ} (hδ : 0 ≤ δ) (hv : ∀ i, ‖v i - c₀‖ ≤ δ)
    {y : E} (hy : y ∈ convexHull ℝ (Set.range v)) :
    ∃ x ∈ Set.range v ∪ euclideanSteinerPoints .centroid v,
      ‖x - y‖ ≤ coveringAlpha .centroid d * δ := by
  rw [euclideanSteinerPoints_centroid, coveringAlpha_centroid]
  exact steiner_covering_centroid_ball hd v c₀ hδ hv hy

/-- Unit-ball Euclidean covering bound $\alpha_d = \mathrm{centroidAlpha}\, d$ ($d \ge 2$) for
centroid refinement in $\mathbb{R}^d$. -/
theorem steiner_covering_centroid {d : ℕ} (hd : 2 ≤ d) (v : Fin (d + 1) → EucSpace d)
    (hv : ∀ i, ‖v i‖ ≤ 1) {y : EucSpace d} (hy : y ∈ convexHull ℝ (Set.range v)) :
    ∃ x ∈ Set.range v ∪ {tupleCentroid v}, ‖x - y‖ ≤ centroidAlpha d :=
  steiner_covering_centroid_unitBall hd v hv hy

/-- Sharpness of $\alpha_2 = 2/3$ for centroid refinement in dimension $d = 2$: the degenerate
unit-circle configuration $v = (e_1, -e_1, -e_1) \in (S^1)^3$ has centroid $-e_1 / 3$, and
$y = e_1 / 3 \in \mathrm{conv}(v)$ lies at distance at least $2/3$ from every point of
$\mathrm{range}(v) \cup \{\mathrm{tupleCentroid}(v)\}$, with equality at $v_0$ and the centroid. -/
theorem sharpness_steiner_covering_centroid_two :
    let e₁ : EucSpace 2 := WithLp.toLp 2 (Pi.single 0 1)
    let v : Fin 3 → EucSpace 2 := ![e₁, -e₁, -e₁]
    let y : EucSpace 2 := ((1 : ℝ) / 3) • e₁
    (∀ i, ‖v i‖ = 1) ∧
    tupleCentroid v = (-(1 : ℝ) / 3) • e₁ ∧
    y ∈ convexHull ℝ (Set.range v) ∧
    ‖v 0 - y‖ = centroidAlpha 2 ∧
    ‖tupleCentroid v - y‖ = centroidAlpha 2 ∧
    ∀ x ∈ Set.range v ∪ {tupleCentroid v}, centroidAlpha 2 ≤ ‖x - y‖ := by
  intro e₁ v y
  have he₁ : ‖e₁‖ = 1 := eBasis_norm 0
  have hv_unit : ∀ i : Fin 3, ‖v i‖ = 1 := by
    intro i; fin_cases i <;> simp [v, he₁]
  have hcent : tupleCentroid v = (-(1 : ℝ) / 3) • e₁ := by
    ext k; rw [tupleCentroid_apply, Fin.sum_univ_three]; simp [v]; ring
  have hy_mem : y ∈ convexHull ℝ (Set.range v) := by
    have hy_eq : y = ((2 : ℝ) / 3) • v 0 + ((1 : ℝ) / 3) • v 1 := by
      ext k; simp [y, v]; ring
    rw [hy_eq]
    exact affineComb_two_mem_convexHull_range v 0 1 (by norm_num) (by norm_num) (by norm_num)
  have hv0_dist : ‖v 0 - y‖ = centroidAlpha 2 := by
    rw [centroidAlpha_two]
    have h1 : v 0 - y = ((2 : ℝ) / 3) • e₁ := by ext k; simp [v, y]; ring
    rw [h1, norm_smul, Real.norm_eq_abs, he₁]; norm_num
  have hcent_dist : ‖tupleCentroid v - y‖ = centroidAlpha 2 := by
    rw [centroidAlpha_two, hcent]
    have h1 : (-(1 : ℝ) / 3) • e₁ - y = (-(2 : ℝ) / 3) • e₁ := by ext k; simp [y]; ring
    rw [h1, norm_smul, Real.norm_eq_abs, he₁]; norm_num
  have hneg_dist : ‖-e₁ - y‖ = 4 / 3 := by
    have h1 : -e₁ - y = (-(4 : ℝ) / 3) • e₁ := by ext k; simp [y]; ring
    rw [h1, norm_smul, Real.norm_eq_abs, he₁]; norm_num
  refine ⟨hv_unit, hcent, hy_mem, hv0_dist, hcent_dist, ?_⟩
  rintro x (⟨i, rfl⟩ | rfl)
  · fin_cases i
    · exact hv0_dist.ge
    · change centroidAlpha 2 ≤ ‖-e₁ - y‖; rw [centroidAlpha_two, hneg_dist]; norm_num
    · change centroidAlpha 2 ≤ ‖-e₁ - y‖; rw [centroidAlpha_two, hneg_dist]; norm_num
  · exact hcent_dist.ge

/-- Extremal spherical vertex tuple in $\mathbb{R}^d$ ($d \ge 3$) attaining the centroid covering
constant $\alpha_d = (d^2 - 1)/(d^2 + 1)$, defined by $v_0 = \alpha_d e_1 + t e_2$,
$v_1 = -\alpha_d e_1 + t e_2$, and $v_2 = \dots = v_d = -e_2$ with $t = 2d/(d^2 + 1)$. -/
noncomputable def centroidExtremalVertices {d : ℕ} (hd : 3 ≤ d) : Fin (d + 1) → EucSpace d :=
  let e₁ : EucSpace d := WithLp.toLp 2 (Pi.single ⟨0, by omega⟩ 1)
  let e₂ : EucSpace d := WithLp.toLp 2 (Pi.single ⟨1, by omega⟩ 1)
  let α : ℝ := centroidAlpha d
  let t : ℝ := (2 * (d : ℝ)) / ((d : ℝ) ^ 2 + 1)
  fun i ↦
    if i.1 = 0 then α • e₁ + t • e₂
    else if i.1 = 1 then (-α) • e₁ + t • e₂
    else -e₂

theorem centroidExtremalVertices_def {d : ℕ} (hd : 3 ≤ d) (i : Fin (d + 1)) :
    centroidExtremalVertices hd i =
      let e₁ : EucSpace d := WithLp.toLp 2 (Pi.single ⟨0, by omega⟩ 1)
      let e₂ : EucSpace d := WithLp.toLp 2 (Pi.single ⟨1, by omega⟩ 1)
      let α : ℝ := centroidAlpha d
      let t : ℝ := (2 * (d : ℝ)) / ((d : ℝ) ^ 2 + 1)
      if i.1 = 0 then α • e₁ + t • e₂
      else if i.1 = 1 then (-α) • e₁ + t • e₂
      else -e₂ := by
  rfl

/-- Sharpness of $\alpha_d = (d^2 - 1)/(d^2 + 1)$ for centroid refinement in every dimension
$d \ge 3$: `centroidExtremalVertices hd` lies on the unit sphere $S^{d-1}$, has centroid
$\frac{-d^2 + 2d + 1}{d^2 + 1} e_2$, and the midpoint $y = (v_0 + v_1)/2 = t e_2 \in
\mathrm{conv}(v)$ lies at distance at least $\alpha_d$ from every point of
$\mathrm{range}(v) \cup \{\mathrm{tupleCentroid}(v)\}$, with equality at $v_0$, $v_1$, and the
centroid. -/
theorem sharpness_steiner_covering_centroid_of_three_le {d : ℕ} (hd : 3 ≤ d) :
    let v := centroidExtremalVertices hd
    let e₂ : EucSpace d := WithLp.toLp 2 (Pi.single ⟨1, by omega⟩ 1)
    let i₀ : Fin (d + 1) := ⟨0, by omega⟩
    let i₁ : Fin (d + 1) := ⟨1, by omega⟩
    let y : EucSpace d := ((1 : ℝ) / 2) • (v i₀ + v i₁)
    (∀ i, ‖v i‖ = 1) ∧
    tupleCentroid v = (((-(d : ℝ) ^ 2 + 2 * (d : ℝ) + 1) / ((d : ℝ) ^ 2 + 1))) • e₂ ∧
    y ∈ convexHull ℝ (Set.range v) ∧
    ‖v i₀ - y‖ = centroidAlpha d ∧
    ‖v i₁ - y‖ = centroidAlpha d ∧
    ‖tupleCentroid v - y‖ = centroidAlpha d ∧
    ∀ x ∈ Set.range v ∪ {tupleCentroid v}, centroidAlpha d ≤ ‖x - y‖ := by
  intro v e₂ i₀ i₁ y
  let k₀ : Fin d := ⟨0, by omega⟩
  let k₁ : Fin d := ⟨1, by omega⟩
  have hk₀₁ : k₀ ≠ k₁ := fun h ↦ by simpa [k₀, k₁] using congr_arg Fin.val h
  let e₁ : EucSpace d := WithLp.toLp 2 (Pi.single k₀ 1)
  have he₁ : ‖e₁‖ = 1 := eBasis_norm k₀
  have he₂ : ‖e₂‖ = 1 := eBasis_norm k₁
  have he₁₂ : ⟪e₁, e₂⟫ = 0 := by
    change ⟪WithLp.toLp 2 (Pi.single k₀ 1), WithLp.toLp 2 (Pi.single k₁ 1)⟫ = 0
    rw [eBasis_inner, ite_eq_right hk₀₁]
  let α : ℝ := centroidAlpha d
  let t : ℝ := (2 * (d : ℝ)) / ((d : ℝ) ^ 2 + 1)
  have hα_eq : α = ((d : ℝ) ^ 2 - 1) / ((d : ℝ) ^ 2 + 1) := centroidAlpha_of_three_le hd
  have hd_cast : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hα_pos : 0 < α := by rw [hα_eq]; exact div_pos (by nlinarith) (by positivity)
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  have hαt_sq : α ^ 2 + t ^ 2 = 1 := by rw [hα_eq]; dsimp only [t]; field_simp; ring
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congr_arg Fin.val h
  have hv0 : v i₀ = α • e₁ + t • e₂ := rfl
  have hv1 : v i₁ = (-α) • e₁ + t • e₂ := rfl
  have hv_other : ∀ i : Fin (d + 1), i ≠ i₀ → i ≠ i₁ → v i = -e₂ := by
    intro i h0 h1
    have h0' : i.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
    have h1' : i.1 ≠ 1 := fun h ↦ h1 (Fin.ext h)
    change centroidExtremalVertices hd i = -e₂
    rw [centroidExtremalVertices_def]
    dsimp only
    rw [ite_eq_right h0', ite_eq_right h1']
  have hv_unit : ∀ i : Fin (d + 1), ‖v i‖ = 1 := by
    intro i
    by_cases h0 : i = i₀
    · subst h0
      have hsq : ‖v i₀‖ ^ 2 = 1 := by
        rw [hv0, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          real_inner_smul_left, real_inner_smul_right, he₁, he₂, he₁₂]
        ring_nf; rw [sq_abs, sq_abs]; linarith [hαt_sq]
      nlinarith [norm_nonneg (v i₀)]
    · by_cases h1 : i = i₁
      · subst h1
        have hsq : ‖v i₁‖ ^ 2 = 1 := by
          rw [hv1, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            real_inner_smul_left, real_inner_smul_right, he₁, he₂, he₁₂]
          ring_nf; rw [sq_abs, sq_abs]; linarith [hαt_sq]
        nlinarith [norm_nonneg (v i₁)]
      · rw [hv_other i h0 h1, norm_neg, he₂]
  have hcent :
      tupleCentroid v = (((-(d : ℝ) ^ 2 + 2 * (d : ℝ) + 1) / ((d : ℝ) ^ 2 + 1))) • e₂ := by
    rw [tupleCentroid_apply, sum_pair_and_rest hi₀₁]
    have hrest :
        ∑ i ∈ (Finset.univ.erase i₀).erase i₁, v i = (-((d : ℝ) - 1)) • e₂ := by
      have hcongr :
          ∑ i ∈ (Finset.univ.erase i₀).erase i₁, v i =
            ∑ _i ∈ (Finset.univ.erase i₀).erase i₁, (-e₂) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        exact hv_other i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          (Finset.mem_erase.mp hi).1
      rw [hcongr, Finset.sum_const, card_erase_two hi₀₁, ← Nat.cast_smul_eq_nsmul ℝ]
      have hcard_eq : ((d + 1 - 2 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [show d + 1 - 2 = d - 1 by omega, Nat.cast_sub (by omega)]; simp
      rw [hcard_eq, smul_neg, ← neg_smul]
    rw [hv0, hv1, hrest]
    have hsum_v :
        (α • e₁ + t • e₂) + ((-α) • e₁ + t • e₂) + (-((d : ℝ) - 1)) • e₂ =
          (2 * t - ((d : ℝ) - 1)) • e₂ := by
      ext p; simp; ring
    rw [hsum_v, smul_smul]
    congr 1; dsimp only [t]; field_simp; ring
  have hy_eq : y = t • e₂ := by
    change ((1 : ℝ) / 2) • (v i₀ + v i₁) = t • e₂
    rw [hv0, hv1]; ext p; simp; ring
  have hy_mem : y ∈ convexHull ℝ (Set.range v) := by
    change ((1 : ℝ) / 2) • (v i₀ + v i₁) ∈ convexHull ℝ (Set.range v)
    rw [smul_add]
    exact affineComb_two_mem_convexHull_range v i₀ i₁ (by norm_num) (by norm_num) (by norm_num)
  have hv0_dist : ‖v i₀ - y‖ = α := by
    rw [hv0, hy_eq, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos, he₁,
      mul_one]
  have hv1_dist : ‖v i₁ - y‖ = α := by
    rw [hv1, hy_eq, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hα_pos,
      he₁, mul_one]
  have hcent_dist : ‖tupleCentroid v - y‖ = α := by
    rw [hcent, hy_eq, ← sub_smul, norm_smul, Real.norm_eq_abs, he₂, mul_one]
    have hdiff :
        (-(d : ℝ) ^ 2 + 2 * (d : ℝ) + 1) / ((d : ℝ) ^ 2 + 1) - t = -α := by
      rw [hα_eq]; dsimp only [t]; field_simp; ring
    rw [hdiff, abs_neg, abs_of_pos hα_pos]
  refine ⟨hv_unit, hcent, hy_mem, hv0_dist, hv1_dist, hcent_dist, ?_⟩
  rintro x (⟨i, rfl⟩ | rfl)
  · by_cases h0 : i = i₀
    · subst h0; exact hv0_dist.ge
    · by_cases h1 : i = i₁
      · subst h1; exact hv1_dist.ge
      · rw [hv_other i h0 h1, hy_eq]
        have hsub : -e₂ - t • e₂ = (-(1 + t)) • e₂ := by ext p; simp; ring
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith), he₂, mul_one]
        have hα_lt_one : α ≤ 1 := by
          rw [hα_eq]; exact div_le_one_of_le₀ (by linarith) (by positivity)
        change α ≤ 1 + t
        linarith
  · exact hcent_dist.ge

/-- Unified sharpness statement for centroid refinement in every dimension $d \ge 2$: there exist
unit-sphere vertices $v : \mathrm{Fin}(d + 1) \to \mathbb{R}^d$ and $y \in \mathrm{conv}(v)$ at
distance at least `centroidAlpha d` from every point of
$\mathrm{range}(v) \cup \{\mathrm{tupleCentroid}(v)\}$. -/
theorem sharpness_steiner_covering_centroid {d : ℕ} (hd : 2 ≤ d) :
    ∃ (v : Fin (d + 1) → EucSpace d) (y : EucSpace d),
      (∀ i, ‖v i‖ = 1) ∧
      y ∈ convexHull ℝ (Set.range v) ∧
      ∀ x ∈ Set.range v ∪ {tupleCentroid v}, centroidAlpha d ≤ ‖x - y‖ := by
  by_cases hd2 : d = 2
  · subst hd2
    obtain ⟨hv, _, hy, _, _, hall⟩ := sharpness_steiner_covering_centroid_two
    exact ⟨_, _, hv, hy, hall⟩
  · have hd3 : 3 ≤ d := by omega
    obtain ⟨hv, _, hy, _, _, _, hall⟩ := sharpness_steiner_covering_centroid_of_three_le hd3
    exact ⟨_, _, hv, hy, hall⟩

end Papers.arxiv_2606_25854
