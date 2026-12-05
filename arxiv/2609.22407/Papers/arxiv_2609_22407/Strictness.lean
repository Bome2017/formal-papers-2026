module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Abbas, A. Azzouz, "Rectifiability of the
   straight visible boundary and the limits of segment-based Hardy criteria", arXiv:2609.22407,
   https://arxiv.org/abs/2609.22407. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_22407.Basic

import Mathlib.Analysis.Convex.Segment
import TauCeti.Analysis.ConstantSpeed

/-!
# Strictness of the Inclusion into the Visual Boundary

Under standard Lean axioms, this module formalizes Section 5 (`\label{sec:strict}`, Proposition 5.1
`\label{prop:strict-inclusion}`) of Abbas and Azzouz (`arXiv:2609.22407`), constructing a bounded
planar tooth domain showing that the quantitatively straight visible boundary is strictly smaller
than the Koskela–Lehrbäck visual boundary already at a single boundary point:

1. **Planar tooth domain (`toothDomain`)**: obtained by removing the closed vertical segments
   $T_{k+1} = \{1 - \frac{1}{k+2}\} \times [2^{-(k+1)}, \frac{1}{2}]$ ($k \in \mathbb{N}$) from
   $R = (0, 1) \times (-1, 1) \subset \mathbb{R}^2$, with interior base point $x = (\frac{1}{4}, 0)$
   (`toothBasePoint`) and boundary point $\xi = (1, 0)$ (`toothBoundaryPoint`).
2. **Domain properties (`isDomain_toothDomain`, `isBounded_toothDomain`)**: `toothDomain` is an
   open, preconnected, nonempty, proper, bounded planar domain with `toothBasePoint ∈ toothDomain`
   and `toothBoundaryPoint ∈ frontier toothDomain`.
3. **Strict visibility separation (`exists_strict_visualBoundary_witness`)**:
   $\xi \in \partial^{\mathrm{dir}}_x\Omega$, $\xi \notin \partial^{\mathrm{str}}_{x,\alpha}\Omega$
   for all $\alpha \in (0, 1]$, and $\xi \in v_x(4)\text{--}\partial\Omega$.

## Main declarations

* `Papers.arxiv_2609_22407.toothRect`, `Papers.arxiv_2609_22407.toothSegment`,
  `Papers.arxiv_2609_22407.toothDomain`, `Papers.arxiv_2609_22407.toothBasePoint`,
  `Papers.arxiv_2609_22407.toothBoundaryPoint`.
* `Papers.arxiv_2609_22407.isOpen_toothDomain`,
  `Papers.arxiv_2609_22407.isPreconnected_toothDomain`,
  `Papers.arxiv_2609_22407.isBounded_toothDomain`,
  `Papers.arxiv_2609_22407.toothBasePoint_mem_toothDomain`,
  `Papers.arxiv_2609_22407.toothDomain_ne_univ`, `Papers.arxiv_2609_22407.isDomain_toothDomain`,
  `Papers.arxiv_2609_22407.toothBoundaryPoint_mem_frontier_toothDomain`.
* `Papers.arxiv_2609_22407.toothBoundaryPoint_mem_directVisibleBoundary`,
  `Papers.arxiv_2609_22407.toothBoundaryPoint_notMem_straightVisibleBoundary`,
  `Papers.arxiv_2609_22407.toothBoundaryPoint_mem_visualBoundary`,
  `Papers.arxiv_2609_22407.exists_strict_visualBoundary_witness`.

## Source correspondence

* `Rectifiability_straight_visible_boundary.tex`,
  `\label{sec:strict}`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal

namespace Papers.arxiv_2609_22407

/-! ### 1. The Planar Tooth Domain and Distinguished Points -/

/-- The open ambient rectangle $R = (0, 1) \times (-1, 1) \subset \mathbb{R}^2$. -/
def toothRect : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Ioo 0 1 ∧ p 1 ∈ Set.Ioo (-1) 1}

/-- The $k$-th closed vertical tooth segment
$T_{k+1} = \{1 - \frac{1}{k+2}\} \times [2^{-(k+1)}, \frac{1}{2}]$ for $k \in \mathbb{N}$. -/
noncomputable def toothSegment (k : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 = 1 - 1 / ((k : ℝ) + 2) ∧ p 1 ∈ Set.Icc ((1 / 2 : ℝ) ^ (k + 1)) (1 / 2)}

/-- The planar tooth domain $\Omega = R \setminus \bigcup_{k \ge 1} T_k \subset \mathbb{R}^2$. -/
noncomputable def toothDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  toothRect \ ⋃ k : ℕ, toothSegment k

/-- The interior base point $x = (\frac{1}{4}, 0) \in \Omega$. -/
noncomputable def toothBasePoint : EuclideanSpace ℝ (Fin 2) := !₂[1 / 4, 0]

/-- The visible boundary point $\xi = (1, 0) \in \partial\Omega$. -/
def toothBoundaryPoint : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]

/-- Definitional unfolding of `toothRect`. -/
theorem toothRect_def :
    toothRect = {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Ioo 0 1 ∧ p 1 ∈ Set.Ioo (-1) 1} := by
  unfold toothRect; rfl

/-- Membership characterization for `toothRect`. -/
@[simp]
theorem mem_toothRect_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ toothRect ↔ p 0 ∈ Set.Ioo 0 1 ∧ p 1 ∈ Set.Ioo (-1) 1 := by unfold toothRect; rfl

/-- Definitional unfolding of `toothSegment`. -/
theorem toothSegment_def (k : ℕ) :
    toothSegment k = {p : EuclideanSpace ℝ (Fin 2) |
      p 0 = 1 - 1 / ((k : ℝ) + 2) ∧ p 1 ∈ Set.Icc ((1 / 2 : ℝ) ^ (k + 1)) (1 / 2)} := by
  unfold toothSegment; rfl

/-- Membership characterization for `toothSegment`. -/
@[simp]
theorem mem_toothSegment_iff {k : ℕ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ toothSegment k ↔
      p 0 = 1 - 1 / ((k : ℝ) + 2) ∧ p 1 ∈ Set.Icc ((1 / 2 : ℝ) ^ (k + 1)) (1 / 2) := by
  unfold toothSegment; rfl

/-- Definitional unfolding of `toothDomain`. -/
theorem toothDomain_def : toothDomain = toothRect \ ⋃ k : ℕ, toothSegment k := by
  unfold toothDomain; rfl

/-- Membership characterization for `toothDomain`. -/
@[simp]
theorem mem_toothDomain_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ toothDomain ↔ p ∈ toothRect ∧ ∀ k : ℕ, p ∉ toothSegment k := by simp [toothDomain]

/-- Definitional unfolding of `toothBasePoint`. -/
theorem toothBasePoint_def : toothBasePoint = (!₂[1 / 4, 0] : EuclideanSpace ℝ (Fin 2)) := by
  unfold toothBasePoint; rfl

/-- First coordinate of `toothBasePoint`. -/
@[simp, grind =]
theorem toothBasePoint_zero : toothBasePoint 0 = 1 / 4 := by unfold toothBasePoint; rfl

/-- Second coordinate of `toothBasePoint`. -/
@[simp, grind =]
theorem toothBasePoint_one : toothBasePoint 1 = 0 := by unfold toothBasePoint; rfl

/-- Definitional unfolding of `toothBoundaryPoint`. -/
theorem toothBoundaryPoint_def : toothBoundaryPoint = (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) := by
  unfold toothBoundaryPoint; rfl

/-- First coordinate of `toothBoundaryPoint`. -/
@[simp, grind =]
theorem toothBoundaryPoint_zero : toothBoundaryPoint 0 = 1 := by unfold toothBoundaryPoint; rfl

/-- Second coordinate of `toothBoundaryPoint`. -/
@[simp, grind =]
theorem toothBoundaryPoint_one : toothBoundaryPoint 1 = 0 := by unfold toothBoundaryPoint; rfl

/-! ### 2. Topological and Metric Properties of the Tooth Domain -/

private lemma continuous_coord (i : Fin 2) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) := by
  fun_prop

private lemma abs_sub_zero_le_dist (p q : EuclideanSpace ℝ (Fin 2)) :
    |p 0 - q 0| ≤ dist p q := by
  rw [← Real.dist_eq, ← abs_of_nonneg (dist_nonneg (x := p) (y := q)),
    ← abs_of_nonneg (dist_nonneg (x := p 0) (y := q 0)), ← sq_le_sq,
    EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  exact le_add_of_nonneg_right (sq_nonneg _)

private lemma abs_sub_one_le_dist (p q : EuclideanSpace ℝ (Fin 2)) :
    |p 1 - q 1| ≤ dist p q := by
  rw [← Real.dist_eq, ← abs_of_nonneg (dist_nonneg (x := p) (y := q)),
    ← abs_of_nonneg (dist_nonneg (x := p 1) (y := q 1)), ← sq_le_sq,
    EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  exact le_add_of_nonneg_left (sq_nonneg _)

private lemma isOpen_toothRect : IsOpen toothRect :=
  (isOpen_Ioo.preimage (continuous_coord 0)).inter (isOpen_Ioo.preimage (continuous_coord 1))

private lemma isClosed_toothSegment (k : ℕ) : IsClosed (toothSegment k) :=
  (isClosed_singleton.preimage (continuous_coord 0)).inter
    (isClosed_Icc.preimage (continuous_coord 1))

/-- The planar tooth domain `toothDomain` is open in $\mathbb{R}^2$. -/
theorem isOpen_toothDomain : IsOpen toothDomain := by
  rw [isOpen_iff_forall_mem_open]
  intro p hp
  rw [mem_toothDomain_iff, mem_toothRect_iff] at hp
  rcases hp with ⟨⟨⟨hp0_pos, hp0_lt⟩, hp1⟩, hpT⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by linarith : 0 < (1 - p 0) / 2)
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    (toothRect ∩ {q | q 0 < (1 + p 0) / 2}) ∩
      ⋂ k ∈ Finset.range N, (toothSegment k)ᶜ
  refine ⟨U, ?_, ?_, ?_⟩
  · intro q hq
    rcases hq with ⟨⟨hqR, hq_half⟩, hq_fin⟩
    rw [mem_toothDomain_iff]
    refine ⟨hqR, fun k ↦ ?_⟩
    by_cases hk : k < N
    · exact mem_iInter₂.mp hq_fin k (Finset.mem_range.mpr hk)
    · have hkN : N ≤ k := Nat.le_of_not_lt hk
      have h_le : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / ((N : ℝ) + 1) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        have h_cast : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkN
        linarith
      intro hq_seg
      rw [mem_toothSegment_iff] at hq_seg
      have hq0_eq : q 0 = 1 - 1 / ((k : ℝ) + 2) := hq_seg.1
      have hq_lt : q 0 < (1 + p 0) / 2 := hq_half
      linarith
  · refine (isOpen_toothRect.inter (isOpen_Iio.preimage (continuous_coord 0))).inter ?_
    exact (Finset.range N).finite_toSet.isOpen_biInter fun k _ ↦
      (isClosed_toothSegment k).isOpen_compl
  · rw [mem_inter_iff, mem_inter_iff, mem_toothRect_iff, mem_iInter₂]
    refine ⟨⟨⟨⟨hp0_pos, hp0_lt⟩, hp1⟩, ?_⟩, fun k _ ↦ hpT k⟩
    change p 0 < (1 + p 0) / 2
    linarith

private lemma mem_Ioo_convex {u v x y a b : ℝ} (hx : x ∈ Set.Ioo u v) (hy : y ∈ Set.Ioo u v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : a * x + b * y ∈ Set.Ioo u v := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab
    subst hab
    simpa using hy
  · rcases eq_or_lt_of_le hb with rfl | hb'
    · rw [add_zero] at hab
      subst hab
      simpa using hx
    · have h1 : u < a * x + b * y := by
        calc u = (a + b) * u := by rw [hab, one_mul]
          _ = a * u + b * u := add_mul a b u
          _ < a * x + b * y :=
            add_lt_add (mul_lt_mul_of_pos_left hx.1 ha') (mul_lt_mul_of_pos_left hy.1 hb')
      have h2 : a * x + b * y < v := by
        calc a * x + b * y < a * v + b * v :=
            add_lt_add (mul_lt_mul_of_pos_left hx.2 ha') (mul_lt_mul_of_pos_left hy.2 hb')
          _ = (a + b) * v := (add_mul a b v).symm
          _ = v := by rw [hab, one_mul]
      exact ⟨h1, h2⟩

private lemma segment_down_subset_toothDomain {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ toothDomain) (hp1_le : p 1 ≤ 1 / 2) :
    segment ℝ !₂[p 0, -1 / 2] p ⊆ toothDomain := by
  rw [segment_subset_iff]
  intro a b ha hb hab
  rw [mem_toothDomain_iff, mem_toothRect_iff] at hp ⊢
  rcases hp with ⟨⟨hp0, hp1⟩, hpT⟩
  have hq0 : (a • (!₂[p 0, -1 / 2] : EuclideanSpace ℝ (Fin 2)) + b • p) 0 = p 0 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    calc a * p 0 + b * p 0 = (a + b) * p 0 := by ring
      _ = 1 * p 0 := by rw [hab]
      _ = p 0 := one_mul _
  have hq1_mem :
      (a • (!₂[p 0, -1 / 2] : EuclideanSpace ℝ (Fin 2)) + b • p) 1 ∈ Set.Ioo (-1) 1 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one]
    exact mem_Ioo_convex ⟨by norm_num, by norm_num⟩ hp1 ha hb hab
  refine ⟨⟨?_, hq1_mem⟩, fun k hqk ↦ ?_⟩
  · rw [hq0]
    exact hp0
  · rw [mem_toothSegment_iff] at hqk
    have h_le_p1 : (a • (!₂[p 0, -1 / 2] : EuclideanSpace ℝ (Fin 2)) + b • p) 1 ≤
        max (-1 / 2) (p 1) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one]
      calc a * (-1 / 2 : ℝ) + b * p 1
          ≤ a * max (-1 / 2) (p 1) + b * max (-1 / 2) (p 1) :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
        _ = (a + b) * max (-1 / 2) (p 1) := by ring
        _ = max (-1 / 2) (p 1) := by rw [hab, one_mul]
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
    have hp1_low : (1 / 2 : ℝ) ^ (k + 1) ≤ p 1 := by
      rcases le_max_iff.mp (hqk.2.1.trans h_le_p1) with h_neg | h_p1
      · linarith
      · exact h_p1
    exact hpT k ⟨hq0 ▸ hqk.1, hp1_low, hp1_le⟩

/-- The planar tooth domain `toothDomain` is preconnected. -/
theorem isPreconnected_toothDomain : IsPreconnected toothDomain := by
  let L : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Set.Ioo 0 1 ∧ p 1 ∈ Set.Ioo (-1) 0}
  let W : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Set.Ioo 0 (1 / 2) ∧ p 1 ∈ Set.Ioo (-1) 1}
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Set.Ioo 0 1 ∧ p 1 ∈ Set.Ioo (1 / 2) 1}
  have hL_sub : L ⊆ toothDomain := fun p hp ↦ by
    rw [mem_toothDomain_iff, mem_toothRect_iff]
    refine ⟨⟨hp.1, hp.2.1, hp.2.2.trans (by norm_num)⟩, fun k hk ↦ ?_⟩
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
    linarith [hp.2.2, hk.2.1]
  have hW_sub : W ⊆ toothDomain := fun p hp ↦ by
    rw [mem_toothDomain_iff, mem_toothRect_iff]
    refine ⟨⟨⟨hp.1.1, hp.1.2.trans (by norm_num)⟩, hp.2⟩, fun k hk ↦ ?_⟩
    have h_le : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith [hp.1.2, hk.1]
  have hU_sub : U ⊆ toothDomain := fun p hp ↦ by
    rw [mem_toothDomain_iff, mem_toothRect_iff]
    refine ⟨⟨hp.1, (by norm_num : (-1 : ℝ) < 1 / 2).trans hp.2.1, hp.2.2⟩, fun k hk ↦ ?_⟩
    linarith [hp.2.1, hk.2.2]
  have hL_conv : Convex ℝ L := fun x hx y hy a b ha hb hab ↦ by
    simp only [L, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    exact ⟨mem_Ioo_convex hx.1 hy.1 ha hb hab, mem_Ioo_convex hx.2 hy.2 ha hb hab⟩
  have hW_conv : Convex ℝ W := fun x hx y hy a b ha hb hab ↦ by
    simp only [W, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    exact ⟨mem_Ioo_convex hx.1 hy.1 ha hb hab, mem_Ioo_convex hx.2 hy.2 ha hb hab⟩
  have hU_conv : Convex ℝ U := fun x hx y hy a b ha hb hab ↦ by
    simp only [U, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    exact ⟨mem_Ioo_convex hx.1 hy.1 ha hb hab, mem_Ioo_convex hx.2 hy.2 ha hb hab⟩
  let base : EuclideanSpace ℝ (Fin 2) := !₂[1 / 4, -1 / 2]
  let bridge : EuclideanSpace ℝ (Fin 2) := !₂[1 / 4, 3 / 4]
  have hbase_L : base ∈ L := by simp [L, base]; norm_num
  have hbase_W : base ∈ W := by simp [W, base]; norm_num
  have hbridge_W : bridge ∈ W := by simp [W, bridge]; norm_num
  have hbridge_U : bridge ∈ U := by simp [U, bridge]; norm_num
  have hWU_pre : IsPreconnected (W ∪ U) :=
    hW_conv.isPreconnected.union bridge hbridge_W hbridge_U hU_conv.isPreconnected
  refine isPreconnected_of_forall base fun y hy ↦ ?_
  by_cases hy_top : (1 / 2 : ℝ) < y 1
  · have hy_U : y ∈ U :=
      ⟨(mem_toothDomain_iff.mp hy).1.1, hy_top, (mem_toothDomain_iff.mp hy).1.2.2⟩
    exact ⟨W ∪ U, Set.union_subset hW_sub hU_sub, Or.inl hbase_W, Or.inr hy_U, hWU_pre⟩
  · have hy_le : y 1 ≤ 1 / 2 := not_lt.mp hy_top
    let foot : EuclideanSpace ℝ (Fin 2) := !₂[y 0, -1 / 2]
    have hfoot_L : foot ∈ L := by
      simp only [L, foot, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨(mem_toothDomain_iff.mp hy).1.1, by norm_num, by norm_num⟩
    have h_pre : IsPreconnected (L ∪ segment ℝ foot y) :=
      hL_conv.isPreconnected.union foot hfoot_L (left_mem_segment ℝ foot y)
        (convex_segment foot y).isPreconnected
    exact ⟨L ∪ segment ℝ foot y,
      Set.union_subset hL_sub (segment_down_subset_toothDomain hy hy_le),
      Or.inl hbase_L, Or.inr (right_mem_segment ℝ foot y), h_pre⟩

/-- The planar tooth domain `toothDomain` is bounded in $\mathbb{R}^2$. -/
theorem isBounded_toothDomain : Bornology.IsBounded toothDomain := by
  refine (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2)).subset
    fun p hp ↦ ?_
  rw [mem_toothDomain_iff, mem_toothRect_iff] at hp
  rw [Metric.mem_closedBall, dist_zero_right, ← abs_of_nonneg (norm_nonneg p),
    ← abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ← sq_le_sq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hp0_sq : (p 0) ^ 2 ≤ 1 := by nlinarith [hp.1.1.1, hp.1.1.2]
  have hp1_sq : (p 1) ^ 2 ≤ 1 := by nlinarith [hp.1.2.1, hp.1.2.2]
  linarith

/-- The interior base point `toothBasePoint` belongs to `toothDomain`. -/
theorem toothBasePoint_mem_toothDomain : toothBasePoint ∈ toothDomain := by
  rw [mem_toothDomain_iff, mem_toothRect_iff]
  refine ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, fun k hk ↦ ?_⟩
  rw [mem_toothSegment_iff, toothBasePoint_one] at hk
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
  linarith [hk.2.1]

/-- The planar tooth domain `toothDomain` is a proper subset of $\mathbb{R}^2$. -/
theorem toothDomain_ne_univ : toothDomain ≠ Set.univ := by
  intro h_univ
  have hmem : toothBoundaryPoint ∈ toothDomain := h_univ ▸ Set.mem_univ _
  rw [mem_toothDomain_iff, mem_toothRect_iff, toothBoundaryPoint_zero] at hmem
  linarith [hmem.1.1.2]

/-- The planar tooth domain `toothDomain` is a proper Euclidean domain (`IsDomain`). -/
theorem isDomain_toothDomain : IsDomain toothDomain :=
  isDomain_iff toothDomain |>.mpr
    ⟨isOpen_toothDomain, isPreconnected_toothDomain,
      ⟨toothBasePoint, toothBasePoint_mem_toothDomain⟩, toothDomain_ne_univ⟩

private lemma seq_toothPoint_mem (k : ℕ) :
    (!₂[1 - 1 / ((k : ℝ) + 2), 0] : EuclideanSpace ℝ (Fin 2)) ∈ toothDomain := by
  let q : EuclideanSpace ℝ (Fin 2) := !₂[1 - 1 / ((k : ℝ) + 2), 0]
  have hq0 : q 0 = 1 - 1 / ((k : ℝ) + 2) := rfl
  have hq1 : q 1 = 0 := rfl
  rw [mem_toothDomain_iff, mem_toothRect_iff, hq0, hq1]
  have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hk_inv_pos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
  have hk_inv_lt : (1 : ℝ) / ((k : ℝ) + 2) < 1 :=
    div_lt_one hk_pos |>.mpr (by linarith)
  refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩⟩, fun j hj ↦ ?_⟩
  rw [mem_toothSegment_iff, hq1] at hj
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (j + 1) := by positivity
  linarith [hj.2.1]

/-- The point `toothBoundaryPoint = (1, 0)` belongs to the topological frontier of
`toothDomain`. -/
theorem toothBoundaryPoint_mem_frontier_toothDomain :
    toothBoundaryPoint ∈ frontier toothDomain := by
  rw [isOpen_toothDomain.frontier_eq]
  refine ⟨?_, fun hmem ↦ ?_⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    let q : EuclideanSpace ℝ (Fin 2) := !₂[1 - 1 / ((N : ℝ) + 2), 0]
    refine ⟨q, seq_toothPoint_mem N, ?_⟩
    rw [dist_comm, EuclideanSpace.dist_eq, Fin.sum_univ_two]
    have h0 : dist (q 0) (toothBoundaryPoint 0) = 1 / ((N : ℝ) + 2) := by
      rw [Real.dist_eq]
      have h_sub : q 0 - toothBoundaryPoint 0 = -(1 / ((N : ℝ) + 2)) := by
        simp [q]
      rw [h_sub, abs_neg, abs_of_pos (by positivity)]
    have h1 : dist (q 1) (toothBoundaryPoint 1) = 0 := by simp [q]
    rw [h0, h1, sq, zero_pow two_ne_zero, add_zero, Real.sqrt_mul_self (by positivity)]
    have h_le : (1 : ℝ) / ((N : ℝ) + 2) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact h_le.trans_lt hN
  · rw [mem_toothDomain_iff, mem_toothRect_iff, toothBoundaryPoint_zero] at hmem
    linarith [hmem.1.1.2]

/-! ### 3. Proof of Proposition 5.1: Direct, Straight, and Visual Visibility -/

/-- The boundary point `toothBoundaryPoint = (1, 0)` lies in the directly visible boundary
`directVisibleBoundary toothDomain toothBasePoint` (`\label{prop:strict-inclusion}`(i)). -/
theorem toothBoundaryPoint_mem_directVisibleBoundary :
    toothBoundaryPoint ∈ directVisibleBoundary toothDomain toothBasePoint := by
  rw [mem_directVisibleBoundary_iff]
  refine ⟨toothBoundaryPoint_mem_frontier_toothDomain, fun t ht0 ht1 ↦ ?_⟩
  rw [mem_toothDomain_iff, mem_toothRect_iff]
  have h0 : ((1 - t) • toothBasePoint + t • toothBoundaryPoint) 0 = 1 / 4 + 3 / 4 * t := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toothBasePoint_zero,
      toothBoundaryPoint_zero]
    ring
  have h1 : ((1 - t) • toothBasePoint + t • toothBoundaryPoint) 1 = 0 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toothBasePoint_one,
      toothBoundaryPoint_one]
    ring
  refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, fun k hk ↦ ?_⟩
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
  linarith [hk.2.1]

/-- The boundary point `toothBoundaryPoint = (1, 0)` does not belong to
`straightVisibleBoundary toothDomain toothBasePoint α` for any $\alpha \in (0, 1]$
(`\label{prop:strict-inclusion}`(ii)). -/
theorem toothBoundaryPoint_notMem_straightVisibleBoundary :
    ∀ α : ℝ, 0 < α → α ≤ 1 →
      toothBoundaryPoint ∉ straightVisibleBoundary toothDomain toothBasePoint α := by
  intro α hα_pos _ hmem
  rw [mem_straightVisibleBoundary_iff] at hmem
  have h_bound : ∀ k : ℕ, 1 ≤ k → α ≤ ((k : ℝ) + 2) * (1 / 2 : ℝ) ^ (k + 1) := by
    intro k hk
    let pk : EuclideanSpace ℝ (Fin 2) := !₂[1 - 1 / ((k : ℝ) + 2), 0]
    let tipk : EuclideanSpace ℝ (Fin 2) := !₂[1 - 1 / ((k : ℝ) + 2), (1 / 2 : ℝ) ^ (k + 1)]
    have hpk_mem : pk ∈ toothDomain := seq_toothPoint_mem k
    have htipk_seg : tipk ∈ toothSegment k := by
      have h0 : tipk 0 = 1 - 1 / ((k : ℝ) + 2) := rfl
      have h1 : tipk 1 = (1 / 2 : ℝ) ^ (k + 1) := rfl
      rw [mem_toothSegment_iff, h0, h1]
      refine ⟨rfl, le_rfl, ?_⟩
      rw [pow_succ]
      exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
    have htipk_compl : tipk ∈ toothDomainᶜ := by
      intro h_in
      exact (mem_toothDomain_iff.mp h_in).2 k htipk_seg
    have h_dist_tip : dist pk tipk = (1 / 2 : ℝ) ^ (k + 1) := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      have h0 : dist (pk 0) (tipk 0) = 0 := by simp [pk, tipk]
      have h1 : dist (pk 1) (tipk 1) = (1 / 2 : ℝ) ^ (k + 1) := by
        rw [Real.dist_eq]
        have h_sub : pk 1 - tipk 1 = -((1 / 2 : ℝ) ^ (k + 1)) := by simp [pk, tipk]
        rw [h_sub, abs_neg, abs_of_pos (by positivity)]
      rw [h0, h1, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by positivity)]
    have h_fdist_le : frontierDist toothDomain pk ≤ (1 / 2 : ℝ) ^ (k + 1) := by
      rw [frontierDist_def, Metric.infDist_frontier_eq_infDist_compl isOpen_toothDomain hpk_mem]
      exact (Metric.infDist_le_dist_of_mem htipk_compl).trans_eq h_dist_tip
    let sk : ℝ := 1 - 4 / (3 * ((k : ℝ) + 2))
    have hk_ge : (3 : ℝ) ≤ (k : ℝ) + 2 := by
      have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
      linarith
    have h_frac_le : 4 / (3 * ((k : ℝ) + 2)) ≤ 4 / 9 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have hsk_pos : 0 < sk := by linarith
    have hsk_lt : sk < 1 := by
      have : 0 < 4 / (3 * ((k : ℝ) + 2)) := by positivity
      linarith
    have h_seg_eq : (1 - sk) • toothBasePoint + sk • toothBoundaryPoint = pk := by
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          toothBasePoint_zero, toothBoundaryPoint_zero, pk, Matrix.cons_val_zero]
        dsimp [sk]
        field_simp
        ring
      · simp [pk, sk]
    have h_min_eq : min sk (1 - sk) = 4 / (3 * ((k : ℝ) + 2)) := by
      have h1_sub : 1 - sk = 4 / (3 * ((k : ℝ) + 2)) := by ring
      rw [h1_sub, min_eq_right (by linarith)]
    have h_dist_base : dist toothBasePoint toothBoundaryPoint = 3 / 4 := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      have h0 : dist (toothBasePoint 0) (toothBoundaryPoint 0) = 3 / 4 := by
        rw [Real.dist_eq, toothBasePoint_zero, toothBoundaryPoint_zero]
        norm_num
      have h1 : dist (toothBasePoint 1) (toothBoundaryPoint 1) = 0 := by simp
      rw [h0, h1, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by norm_num)]
    have h_thick := hmem.2 sk hsk_pos hsk_lt
    rw [h_seg_eq, h_min_eq, h_dist_base] at h_thick
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have h_div_le : α / ((k : ℝ) + 2) ≤ (1 / 2 : ℝ) ^ (k + 1) := by
      calc α / ((k : ℝ) + 2)
          = α * (4 / (3 * ((k : ℝ) + 2))) * (3 / 4) := by field_simp
        _ ≤ frontierDist toothDomain pk := h_thick
        _ ≤ (1 / 2 : ℝ) ^ (k + 1) := h_fdist_le
    simpa only [mul_comm] using (div_le_iff₀ hk2_pos).mp h_div_le
  have hpow_le : ∀ m : ℕ, (m : ℝ) + 1 ≤ (2 : ℝ) ^ m := fun m ↦ by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Nat.cast_succ, pow_succ]
      linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m)]
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hα_pos (by norm_num : (1 / 2 : ℝ) < 1)
  have h_even := h_bound (2 * m + 1) (by omega)
  have h_calc :
      ((↑(2 * m + 1) : ℝ) + 2) * (1 / 2 : ℝ) ^ (2 * m + 1 + 1) ≤ (1 / 2 : ℝ) ^ m := by
    have hm1 := hpow_le m
    have hpow_m_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
    have h1 : ((↑(2 * m + 1) : ℝ) + 2) ≤ 4 * ((m : ℝ) + 1) := by
      push_cast
      linarith
    have h2 :
        (1 / 2 : ℝ) ^ (2 * m + 1 + 1) =
          (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m) := by
      have h_exp : 2 * m + 1 + 1 = m + m + 2 := by omega
      rw [h_exp, pow_add, pow_add]
      ring
    rw [h2]
    calc ((↑(2 * m + 1) : ℝ) + 2) * ((1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m))
        ≤ (4 * ((m : ℝ) + 1)) * ((1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m)) := by
          gcongr
      _ = ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m := by ring
      _ ≤ (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m := by gcongr
      _ = ((2 : ℝ) * (1 / 2 : ℝ)) ^ m * (1 / 2 : ℝ) ^ m := by rw [← mul_pow]
      _ = (1 / 2 : ℝ) ^ m := by norm_num
  linarith

private theorem hasUnitSpeedOn_of_eqOn {E : Type*} [PseudoEMetricSpace E]
    {f g : ℝ → E} {s : Set ℝ} (hf : HasUnitSpeedOn f s) (hfg : EqOn f g s) :
    HasUnitSpeedOn g s := fun x hx y hy ↦ by
  rw [← eVariationOn.congr (hfg.mono Set.inter_subset_left), hf hx hy]

private theorem hasUnitSpeedOn_Icc_of_isometry {E : Type*} [PseudoMetricSpace E]
    {f : ℝ → E} {a b : ℝ}
    (h_iso : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, dist (f s) (f t) = |s - t|) :
    HasUnitSpeedOn f (Set.Icc a b) := by
  rw [HasUnitSpeedOn, hasConstantSpeedOnWith_iff_ordered]
  intro u hu v hv huv
  have h_lip : LipschitzOnWith 1 f (Set.Icc a b ∩ Set.Icc u v) := fun s hs t ht ↦ by
    rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist, h_iso s hs.1 t ht.1, Real.dist_eq]
  refine le_antisymm ?_ ?_
  · have hid := monotoneOn_id.eVariationOn_eq (s := Set.Icc a b ∩ Set.Icc u v)
      ⟨hu, le_rfl, huv⟩ ⟨hv, huv, le_rfl⟩
    rw [Set.inter_assoc, Set.inter_self] at hid
    have hcomp := h_lip.comp_eVariationOn_le (Set.mapsTo_id _)
    simp only [Function.comp_def, id_eq, ENNReal.coe_one, one_mul] at hcomp
    simpa using hcomp.trans hid.le
  · have hed := eVariationOn.edist_le f (s := Set.Icc a b ∩ Set.Icc u v)
      ⟨hu, le_rfl, huv⟩ ⟨hv, huv, le_rfl⟩
    rw [edist_dist, h_iso u hu v hv, abs_of_nonpos (sub_nonpos.mpr huv), neg_sub] at hed
    simpa using hed

private noncomputable def toothVisualLength : ℝ := (3 + Real.sqrt 2) / 4

private noncomputable def toothVisualCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if t ≤ 1 / 4 then !₂[1 / 4, -t]
  else if t ≤ 3 / 4 then !₂[t, -1 / 4]
  else !₂[3 / 4 + (t - 3 / 4) / Real.sqrt 2, -1 / 4 + (t - 3 / 4) / Real.sqrt 2]

private lemma mem_toothDomain_of_ball_toothVisualCurve {t : ℝ} (ht0 : 0 < t)
    (htℓ : t < toothVisualLength) {q : EuclideanSpace ℝ (Fin 2)}
    (hq0 : |q 0 - toothVisualCurve t 0| < (4 : ℝ)⁻¹ * min t (toothVisualLength - t))
    (hq1 : |q 1 - toothVisualCurve t 1| < (4 : ℝ)⁻¹ * min t (toothVisualLength - t)) :
    q ∈ toothDomain := by
  rw [mem_toothDomain_iff, mem_toothRect_iff]
  rcases abs_lt.mp hq0 with ⟨hq0_low, hq0_high⟩
  rcases abs_lt.mp hq1 with ⟨hq1_low, hq1_high⟩
  dsimp [toothVisualCurve] at hq0_low hq0_high hq1_low hq1_high
  split_ifs at hq0_low hq0_high hq1_low hq1_high with ht1 ht2
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hq0_low hq0_high hq1_low hq1_high
    have hr_le : (4 : ℝ)⁻¹ * min t (toothVisualLength - t) ≤ 1 / 16 := by
      have h_min : min t (toothVisualLength - t) ≤ 1 / 4 := (min_le_left _ _).trans ht1
      linarith
    have hq0_mem : q 0 ∈ Set.Ioo 0 1 := ⟨by linarith, by linarith⟩
    have hq1_mem : q 1 ∈ Set.Ioo (-1) 1 := ⟨by linarith, by linarith⟩
    refine ⟨⟨hq0_mem, hq1_mem⟩, fun k hk ↦ ?_⟩
    have h_le : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith [hk.1]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hq0_low hq0_high hq1_low hq1_high
    have hr_lt : (4 : ℝ)⁻¹ * min t (toothVisualLength - t) < 1 / 4 := by
      have h_min : min t (toothVisualLength - t) ≤ 3 / 4 := (min_le_left _ _).trans ht2
      linarith
    have hq0_mem : q 0 ∈ Set.Ioo 0 1 := ⟨by linarith, by linarith⟩
    have hq1_mem : q 1 ∈ Set.Ioo (-1) 1 := ⟨by linarith, by linarith⟩
    refine ⟨⟨hq0_mem, hq1_mem⟩, fun k hk ↦ ?_⟩
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
    linarith [hk.2.1]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hq0_low hq0_high hq1_low hq1_high
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt2_lt : Real.sqrt 2 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    let u : ℝ := (t - 3 / 4) / Real.sqrt 2
    have hu_pos : 0 < u := div_pos (by linarith) hsqrt2_pos
    have hu_lt : u < 1 / 4 := by
      rw [div_lt_iff₀ hsqrt2_pos]
      dsimp [toothVisualLength] at htℓ
      linarith
    have h_rem : toothVisualLength - t = Real.sqrt 2 * (1 / 4 - u) := by
      dsimp [toothVisualLength, u]
      field_simp
      ring
    have hr_le : (4 : ℝ)⁻¹ * min t (toothVisualLength - t) ≤ 1 / 4 - u := by
      have h_min : min t (toothVisualLength - t) ≤ Real.sqrt 2 * (1 / 4 - u) :=
        h_rem ▸ min_le_right _ _
      have h_mul : (4 : ℝ)⁻¹ * (Real.sqrt 2 * (1 / 4 - u)) ≤ 1 * (1 / 4 - u) := by
        have h1 : (4 : ℝ)⁻¹ * Real.sqrt 2 ≤ 1 := by linarith
        nlinarith
      linarith
    have hq0_mem : q 0 ∈ Set.Ioo 0 1 := ⟨by linarith, by linarith⟩
    have hq1_mem : q 1 ∈ Set.Ioo (-1) 1 := ⟨by linarith, by linarith⟩
    refine ⟨⟨hq0_mem, hq1_mem⟩, fun k hk ↦ ?_⟩
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
    linarith [hk.2.1]

/-- The boundary point `toothBoundaryPoint = (1, 0)` lies in the Koskela–Lehrbäck visual boundary
`Metric.visualBoundary toothDomain toothBasePoint 4` (`\label{prop:strict-inclusion}`(iii)). -/
theorem toothBoundaryPoint_mem_visualBoundary :
    toothBoundaryPoint ∈ Metric.visualBoundary toothDomain toothBasePoint 4 := by
  rw [Metric.mem_visualBoundary_iff]
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_lt : Real.sqrt 2 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hℓ_gt : 3 / 4 < toothVisualLength := by
    dsimp [toothVisualLength]
    linarith
  have hℓ_nonneg : 0 ≤ toothVisualLength := by linarith
  refine ⟨toothBoundaryPoint_mem_frontier_toothDomain, toothVisualLength, toothVisualCurve,
    hℓ_nonneg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · let γ₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[1 / 4, -t]
    let γ₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[t, -1 / 4]
    let γ₃ : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ !₂[3 / 4 + (t - 3 / 4) / Real.sqrt 2, -1 / 4 + (t - 3 / 4) / Real.sqrt 2]
    have h₁ : HasUnitSpeedOn γ₁ (Set.Icc 0 (1 / 4)) := by
      refine hasUnitSpeedOn_Icc_of_isometry fun s _ t _ ↦ ?_
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      have h0 : dist (γ₁ s 0) (γ₁ t 0) = 0 := by simp [γ₁]
      have h1 : dist (γ₁ s 1) (γ₁ t 1) = |s - t| := by
        simp [γ₁, Real.dist_eq]
      rw [h0, h1, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs, abs_abs]
    have h₂ : HasUnitSpeedOn γ₂ (Set.Icc (1 / 4) (3 / 4)) := by
      refine hasUnitSpeedOn_Icc_of_isometry fun s _ t _ ↦ ?_
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      have h0 : dist (γ₂ s 0) (γ₂ t 0) = |s - t| := by simp [γ₂, Real.dist_eq]
      have h1 : dist (γ₂ s 1) (γ₂ t 1) = 0 := by simp [γ₂]
      rw [h0, h1, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_abs]
    have h₃ : HasUnitSpeedOn γ₃ (Set.Icc (3 / 4) toothVisualLength) := by
      refine hasUnitSpeedOn_Icc_of_isometry fun s _ t _ ↦ ?_
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      have h0 : γ₃ s 0 - γ₃ t 0 = (s - t) / Real.sqrt 2 := by
        dsimp [γ₃]
        ring
      have h1 : γ₃ s 1 - γ₃ t 1 = (s - t) / Real.sqrt 2 := by
        dsimp [γ₃]
        ring
      simp_rw [Real.dist_eq, sq_abs]
      rw [h0, h1]
      have h_sum : ((s - t) / Real.sqrt 2) ^ 2 + ((s - t) / Real.sqrt 2) ^ 2 = (s - t) ^ 2 := by
        have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        calc ((s - t) / Real.sqrt 2) ^ 2 + ((s - t) / Real.sqrt 2) ^ 2
            = 2 * ((s - t) ^ 2 / Real.sqrt 2 ^ 2) := by ring
          _ = 2 * ((s - t) ^ 2 / 2) := by rw [hsq]
          _ = (s - t) ^ 2 := by ring
      rw [h_sum, Real.sqrt_sq_eq_abs]
    have h_eq₁ : EqOn γ₁ toothVisualCurve (Set.Icc 0 (1 / 4)) := fun t ht ↦ by
      dsimp [toothVisualCurve, γ₁]
      split_ifs with h1 h2
      · rfl
      · exact absurd ht.2 h1
      · exact absurd ht.2 h1
    have h_eq₂ : EqOn γ₂ toothVisualCurve (Set.Icc (1 / 4) (3 / 4)) := fun t ht ↦ by
      dsimp [toothVisualCurve, γ₂]
      split_ifs with h1 h2
      · obtain rfl : t = 1 / 4 := by linarith [ht.1]
        ext i
        fin_cases i <;> norm_num
      · rfl
      · exact absurd ht.2 h2
    have h_eq₃ : EqOn γ₃ toothVisualCurve (Set.Icc (3 / 4) toothVisualLength) := fun t ht ↦ by
      dsimp [toothVisualCurve, γ₃]
      split_ifs with h1 h2
      · exact absurd h1 (by linarith [ht.1])
      · obtain rfl : t = 3 / 4 := by linarith [ht.1]
        ext i
        fin_cases i <;> norm_num
      · rfl
    exact ((hasUnitSpeedOn_of_eqOn h₁ h_eq₁).Icc_Icc (hasUnitSpeedOn_of_eqOn h₂ h_eq₂)).Icc_Icc
      (hasUnitSpeedOn_of_eqOn h₃ h_eq₃)
  · ext i
    fin_cases i <;> simp [toothVisualCurve]
  · have h_div : (toothVisualLength - 3 / 4) / Real.sqrt 2 = 1 / 4 := by
      dsimp [toothVisualLength]
      field_simp
      ring
    dsimp [toothVisualCurve]
    split_ifs with h1 h2
    · linarith
    · linarith
    · ext i
      fin_cases i <;> simp [h_div] <;> norm_num
  · intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · have h0 : toothVisualCurve 0 = toothBasePoint := by
        ext i
        fin_cases i <;> simp [toothVisualCurve]
      rw [h0]
      exact Set.mem_insert_of_mem _ toothBasePoint_mem_toothDomain
    · rcases eq_or_lt_of_le ht.2 with rfl | htℓ
      · have hℓ : toothVisualCurve toothVisualLength = toothBoundaryPoint := by
          have h_div : (toothVisualLength - 3 / 4) / Real.sqrt 2 = 1 / 4 := by
            dsimp [toothVisualLength]
            field_simp
            ring
          dsimp [toothVisualCurve]
          split_ifs with h1 h2
          · linarith
          · linarith
          · ext i
            fin_cases i <;> simp [h_div] <;> norm_num
        rw [hℓ]
        exact Set.mem_insert _ _
      · have hr_pos : 0 < (4 : ℝ)⁻¹ * min t (toothVisualLength - t) := by
          have hmin : 0 < min t (toothVisualLength - t) := lt_min ht0 (sub_pos.mpr htℓ)
          positivity
        refine Set.mem_insert_of_mem _ (mem_toothDomain_of_ball_toothVisualCurve ht0 htℓ ?_ ?_)
        · simpa using hr_pos
        · simpa using hr_pos
  · have h_dist_base : dist toothBasePoint toothBoundaryPoint = 3 / 4 := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      have h0 : dist (toothBasePoint 0) (toothBoundaryPoint 0) = 3 / 4 := by
        rw [Real.dist_eq, toothBasePoint_zero, toothBoundaryPoint_zero]
        norm_num
      have h1 : dist (toothBasePoint 1) (toothBoundaryPoint 1) = 0 := by simp
      rw [h0, h1, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by norm_num)]
    dsimp [toothVisualLength]
    linarith
  · intro t ht
    rcases ht with ⟨ht0, htℓ⟩
    let r : ℝ := (4 : ℝ)⁻¹ * min t (toothVisualLength - t)
    have hr_pos : 0 < r := by
      have hmin : 0 < min t (toothVisualLength - t) := lt_min ht0 (sub_pos.mpr htℓ)
      positivity
    have hγt_mem : toothVisualCurve t ∈ toothDomain :=
      mem_toothDomain_of_ball_toothVisualCurve ht0 htℓ (by simpa [r] using hr_pos)
        (by simpa [r] using hr_pos)
    rw [Metric.infDist_frontier_eq_infDist_compl isOpen_toothDomain hγt_mem]
    have hcompl_ne : toothDomainᶜ.Nonempty := ⟨toothBoundaryPoint, fun hmem ↦ by
      rw [mem_toothDomain_iff, mem_toothRect_iff, toothBoundaryPoint_zero] at hmem
      linarith [hmem.1.1.2]⟩
    refine (Metric.le_infDist hcompl_ne).mpr fun q hq_compl ↦ ?_
    by_contra! h_lt
    have hq0 : |q 0 - toothVisualCurve t 0| < r :=
      (abs_sub_zero_le_dist q (toothVisualCurve t)).trans_lt
        (dist_comm q (toothVisualCurve t) ▸ h_lt)
    have hq1 : |q 1 - toothVisualCurve t 1| < r :=
      (abs_sub_one_le_dist q (toothVisualCurve t)).trans_lt
        (dist_comm q (toothVisualCurve t) ▸ h_lt)
    exact hq_compl (mem_toothDomain_of_ball_toothVisualCurve ht0 htℓ hq0 hq1)

/-- **Strictness of the Inclusion into the Visual Boundary (Proposition 5.1)**: there exist a
bounded planar domain
$\Omega \subset \mathbb{R}^2$, $x \in \Omega$, and $\xi \in \partial\Omega$ such that:
(i) $\xi \in \partial^{\mathrm{dir}}_x\Omega$;
(ii) $\xi \notin \partial^{\mathrm{str}}_{x,\alpha}\Omega$ for every $\alpha \in (0, 1]$; and
(iii) $\xi \in v_x(4)\text{--}\partial\Omega$. -/
theorem exists_strict_visualBoundary_witness :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (x ξ : EuclideanSpace ℝ (Fin 2)),
      IsDomain Ω ∧ Bornology.IsBounded Ω ∧
      x ∈ Ω ∧ ξ ∈ frontier Ω ∧
      ξ ∈ directVisibleBoundary Ω x ∧
      (∀ α : ℝ, 0 < α → α ≤ 1 → ξ ∉ straightVisibleBoundary Ω x α) ∧
      ξ ∈ Metric.visualBoundary Ω x 4 :=
  ⟨toothDomain, toothBasePoint, toothBoundaryPoint,
    isDomain_toothDomain, isBounded_toothDomain,
    toothBasePoint_mem_toothDomain, toothBoundaryPoint_mem_frontier_toothDomain,
    toothBoundaryPoint_mem_directVisibleBoundary,
    toothBoundaryPoint_notMem_straightVisibleBoundary,
    toothBoundaryPoint_mem_visualBoundary⟩

end Papers.arxiv_2609_22407
