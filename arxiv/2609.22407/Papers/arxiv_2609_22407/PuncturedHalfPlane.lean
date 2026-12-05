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

/-!
# The Punctured Upper Half-Plane and Unlocalized Visual Boundary Content

Under standard Lean axioms, this module constructs the punctured upper half-plane
$\Omega_{\mathrm{punc}} := \{x \in \mathbb{R}^2 : x_1 > 0 \wedge x \neq (0, 1)\}$ and establishes
its topological, metric, and visual-boundary content properties in preparation for the
counterexample in `Papers.arxiv_2609_22407.VisualErratum` to the unlocalized paraphrase of
`\label{thm:visual-criterion}` in Abbas and Azzouz (`arXiv:2609.22407`):

1. **Domain and frontier geometry (`puncturePoint`, `puncturedHalfPlane`,
   `isDomain_puncturedHalfPlane`, `frontier_puncturedHalfPlane`,
   `frontierDist_puncturedHalfPlane_near_puncture`)**:
   $\Omega_{\mathrm{punc}}$ is a proper planar domain with frontier
   $(\mathbb{R} \times \{0\}) \cup \{(0, 1)\}$ and boundary distance
   $d_{\Omega_{\mathrm{punc}}}(x) = \min\{x_1, \mathrm{dist}(x, (0, 1))\}$, which equals
   $\mathrm{dist}(x, (0, 1))$ whenever $\mathrm{dist}(x, (0, 1)) \le 1/2$.
2. **Global unlocalized vs. localized visual content
   (`unlocalizedVisualBoundaryContentCondition_puncturedHalfPlane`,
   `not_visualBoundaryContentCondition_puncturedHalfPlane`)**:
   $\Omega_{\mathrm{punc}}$ globally satisfies
   `UnlocalizedVisualBoundaryContentCondition puncturedHalfPlane 4 1 (1 / 2)` via straight-visible
   intervals on $\mathbb{R} \times \{0\}$, while failing the localized condition
   `VisualBoundaryContentCondition puncturedHalfPlane c 1 C C₀` near $(0, 1)$ for all $(c, C, C_0)$.

## Main declarations

* `Papers.arxiv_2609_22407.puncturePoint`, `Papers.arxiv_2609_22407.puncturedHalfPlane`,
  `Papers.arxiv_2609_22407.isOpen_puncturedHalfPlane`,
  `Papers.arxiv_2609_22407.isPreconnected_puncturedHalfPlane`,
  `Papers.arxiv_2609_22407.isDomain_puncturedHalfPlane`,
  `Papers.arxiv_2609_22407.frontier_puncturedHalfPlane`,
  `Papers.arxiv_2609_22407.frontierDist_puncturedHalfPlane_eq_min`,
  `Papers.arxiv_2609_22407.frontierDist_puncturedHalfPlane_near_puncture`.
* `Papers.arxiv_2609_22407.unlocalizedVisualBoundaryContentCondition_puncturedHalfPlane`,
  `Papers.arxiv_2609_22407.not_visualBoundaryContentCondition_puncturedHalfPlane`.

## Source correspondence

* `Rectifiability_straight_visible_boundary.tex`:
  `\label{sec:notation}`.

## Formalization Notes

* See `README.md#formalization-notes` and `Papers.arxiv_2609_22407.VisualErratum` for the
  statement discrepancy in `\label{thm:visual-criterion}` when $v_x(c)\text{--}\partial\Omega$ is
  defined via the unlocalized symmetric cigar bound $\ell \le c|x - \xi|$.
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2609_22407

/-! ### 1. The Punctured Upper Half-Plane and Its Frontier Distance -/

/-- The isolated boundary puncture $(0, 1) \in \mathbb{R}^2$. -/
def puncturePoint : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]

/-- Definitional unfolding of `puncturePoint`. -/
theorem puncturePoint_def : puncturePoint = (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) := by
  unfold puncturePoint; rfl

/-- First coordinate of `puncturePoint`. -/
@[simp] theorem puncturePoint_zero : puncturePoint 0 = 0 := by unfold puncturePoint; rfl

/-- Second coordinate of `puncturePoint`. -/
@[simp] theorem puncturePoint_one : puncturePoint 1 = 1 := by unfold puncturePoint; rfl

/-- The punctured upper half-plane $\Omega_{\mathrm{punc}} = \{x \in \mathbb{R}^2 : x_1 > 0 \wedge
x \neq (0, 1)\}$. -/
def puncturedHalfPlane : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 1 ∧ x ≠ puncturePoint}

/-- Definitional unfolding of `puncturedHalfPlane`. -/
theorem puncturedHalfPlane_def :
    puncturedHalfPlane = {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1 ∧ x ≠ puncturePoint} := by
  unfold puncturedHalfPlane; rfl

/-- Membership characterization for `puncturedHalfPlane`. -/
@[simp] theorem mem_puncturedHalfPlane_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ puncturedHalfPlane ↔ 0 < x 1 ∧ x ≠ puncturePoint := by unfold puncturedHalfPlane; rfl

private theorem dist_sq_two (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [Real.dist_eq, sq_abs]

private theorem abs_sub_coord_le_dist (i : Fin 2) (p q : EuclideanSpace ℝ (Fin 2)) :
    |p i - q i| ≤ dist p q := by
  have hsq : |p i - q i| ^ 2 ≤ dist p q ^ 2 := by
    rw [sq_abs, dist_sq_two]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
      linarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1)]
  nlinarith [abs_nonneg (p i - q i), dist_nonneg (x := p) (y := q)]

/-- `puncturedHalfPlane` is an open subset of $\mathbb{R}^2$. -/
theorem isOpen_puncturedHalfPlane : IsOpen puncturedHalfPlane := by
  have heq : puncturedHalfPlane = {x | 0 < x 1} ∩ {puncturePoint}ᶜ := by
    ext x; simp [puncturedHalfPlane]
  have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := by fun_prop
  exact heq ▸ (isOpen_Ioi.preimage hc).inter isClosed_singleton.isOpen_compl

private theorem convex_coord_gt (i : Fin 2) (c : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | c < x i} := fun x (hx : c < x i) y (hy : c < y i)
  a b ha hb hab ↦ by
  change c < a * x i + b * y i
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp only [zero_add] at hab; subst hab; simpa using hy
  · calc c = a * c + b * c := by rw [← add_mul, hab, one_mul]
      _ < a * x i + b * y i :=
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha') (mul_le_mul_of_nonneg_left hy.le hb)

private theorem convex_coord_lt (i : Fin 2) (c : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | x i < c} := fun x (hx : x i < c) y (hy : y i < c)
  a b ha hb hab ↦ by
  change a * x i + b * y i < c
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp only [zero_add] at hab; subst hab; simpa using hy
  · calc a * x i + b * y i < a * c + b * c :=
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha')
            (mul_le_mul_of_nonneg_left hy.le hb)
      _ = c := by rw [← add_mul, hab, one_mul]

/-- `puncturedHalfPlane` is preconnected in $\mathbb{R}^2$. -/
theorem isPreconnected_puncturedHalfPlane : IsPreconnected puncturedHalfPlane := by
  let H_top : Set (EuclideanSpace ℝ (Fin 2)) := {x | 1 < x 1}
  let H_right : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 0} ∩ {x | 0 < x 1}
  let H_left : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 < 0} ∩ {x | 0 < x 1}
  let H_bot : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 1} ∩ {x | x 1 < 1}
  have hu1 := (convex_coord_gt 1 1).isPreconnected.union (!₂[1, 2]) (by simp)
    (by simp) ((convex_coord_gt 0 0).inter (convex_coord_gt 1 0)).isPreconnected
  have hu2 := hu1.union (!₂[-1, 2]) (Or.inl (by simp)) (by simp)
    ((convex_coord_lt 0 0).inter (convex_coord_gt 1 0)).isPreconnected
  have hu3 := hu2.union (!₂[1, 1 / 2]) (Or.inl (Or.inr (by simp)))
    (by simp; norm_num) ((convex_coord_gt 1 0).inter (convex_coord_lt 1 1)).isPreconnected
  have heq : puncturedHalfPlane = ((H_top ∪ H_right) ∪ H_left) ∪ H_bot := by
    ext x; simp only [mem_puncturedHalfPlane_iff, mem_union, mem_inter_iff, H_top, H_right, H_left,
      H_bot, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hx1, hne⟩ ↦ ?_, ?_⟩
    · rcases lt_trichotomy (x 0) 0 with hneg | hz0 | hpos
      · exact Or.inl (Or.inr ⟨hneg, hx1⟩)
      · rcases lt_trichotomy (x 1) 1 with hlt | he1 | hgt
        · exact Or.inr ⟨hx1, hlt⟩
        · exfalso; apply hne; ext i; fin_cases i <;> simp [hz0, he1]
        · exact Or.inl (Or.inl (Or.inl hgt))
      · exact Or.inl (Or.inl (Or.inr ⟨hpos, hx1⟩))
    · rintro (((h | h) | h) | h)
      · exact ⟨by linarith, fun e ↦ by rw [e] at h; norm_num at h⟩
      · exact ⟨h.2, fun e ↦ by have := h.1; rw [e] at this; norm_num at this⟩
      · exact ⟨h.2, fun e ↦ by have := h.1; rw [e] at this; norm_num at this⟩
      · exact ⟨h.1, fun e ↦ by have := h.2; rw [e] at this; norm_num at this⟩
  rwa [heq]

/-- The punctured upper half-plane $\Omega_{\mathrm{punc}}$ is a proper Euclidean domain. -/
theorem isDomain_puncturedHalfPlane : IsDomain puncturedHalfPlane := by
  rw [isDomain_iff]
  refine ⟨isOpen_puncturedHalfPlane, isPreconnected_puncturedHalfPlane, ⟨!₂[1, 1], ?_⟩, ?_⟩
  · refine ⟨by simp, fun h ↦ ?_⟩
    have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h; simp at h0
  · intro huniv
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ puncturedHalfPlane := huniv ▸ trivial; simp at h0

/-- Topological frontier of `puncturedHalfPlane`: the horizontal axis together with $(0, 1)$. -/
theorem frontier_puncturedHalfPlane :
    frontier puncturedHalfPlane = {y | y 1 = 0} ∪ {puncturePoint} := by
  have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := by fun_prop
  have hclos : closure puncturedHalfPlane = {y | 0 ≤ y 1} := by
    refine le_antisymm (closure_minimal (fun _ hx ↦ hx.1.le) (isClosed_Ici.preimage hc1))
      fun y (hy1 : 0 ≤ y 1) ↦ ?_
    let v : EuclideanSpace ℝ (Fin 2) := !₂[if 0 ≤ y 0 then 1 else 0, 1]
    have htend : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine mem_closure_of_tendsto (f := fun k : ℕ ↦ y + ((k : ℝ) + 2)⁻¹ • v) (b := atTop)
      (by simpa using tendsto_const_nhds.add (htend.smul_const v)) (Eventually.of_forall fun k ↦ ?_)
    have hk_pos : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := by positivity
    refine ⟨?_, fun heq ↦ ?_⟩
    · have h1 : (y + ((k : ℝ) + 2)⁻¹ • v) 1 = y 1 + ((k : ℝ) + 2)⁻¹ := by simp [v]
      linarith
    · have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq
      by_cases hy0 : 0 ≤ y 0 <;> simp [v, hy0] at h0 <;> linarith
  rw [isOpen_puncturedHalfPlane.frontier_eq, hclos]
  ext y; simp only [Set.mem_sdiff, mem_puncturedHalfPlane_iff, mem_union, mem_singleton_iff,
    Set.mem_ofPred_eq]
  exact ⟨fun ⟨h1, h2⟩ ↦ (eq_or_lt_of_le h1).elim (Or.inl ∘ Eq.symm)
    (fun hp ↦ Or.inr (not_ne_iff.mp fun hne ↦ h2 ⟨hp, hne⟩)),
    fun h ↦ h.elim (fun hy0 ↦ ⟨hy0.ge, fun ⟨hp, _⟩ ↦ hy0.symm.not_lt hp⟩)
      (by rintro rfl; exact ⟨by simp, fun ⟨_, hne⟩ ↦ hne rfl⟩)⟩

/-- Exact formula $d_{\Omega_{\mathrm{punc}}}(x) = \min\{x_1, \mathrm{dist}(x, (0, 1))\}$ for
$x_1 \ge 0$. -/
theorem frontierDist_puncturedHalfPlane_eq_min {x : EuclideanSpace ℝ (Fin 2)}
    (hx : 0 ≤ x 1) : frontierDist puncturedHalfPlane x = min (x 1) (dist x puncturePoint) := by
  refine le_antisymm (le_min ?_ ?_) ?_
  · have hfr : (!₂[x 0, 0] : EuclideanSpace ℝ (Fin 2)) ∈ frontier puncturedHalfPlane := by
      rw [frontier_puncturedHalfPlane]; exact Or.inl (by simp)
    refine (frontierDist_le_dist_of_mem_frontier hfr).trans_eq ?_
    have hsq : dist x (!₂[x 0, 0] : EuclideanSpace ℝ (Fin 2)) ^ 2 = x 1 ^ 2 := by
      rw [dist_sq_two]; simp
    nlinarith [dist_nonneg (x := x) (y := (!₂[x 0, 0] : EuclideanSpace ℝ (Fin 2)))]
  · exact frontierDist_le_dist_of_mem_frontier (by rw [frontier_puncturedHalfPlane]; right; rfl)
  · rw [frontierDist_def]
    refine (Metric.le_infDist isDomain_puncturedHalfPlane.frontier_nonempty).mpr fun y hy ↦ ?_
    rw [frontier_puncturedHalfPlane] at hy
    rcases hy with (hy0 : y 1 = 0) | rfl
    · have h := abs_sub_coord_le_dist 1 x y
      rw [hy0, sub_zero, abs_of_nonneg hx] at h
      exact (min_le_left _ _).trans h
    · exact min_le_right _ _

/-- Near the puncture ($\mathrm{dist}(x, (0, 1)) \le 1/2$), the frontier distance of
`puncturedHalfPlane` equals $\mathrm{dist}(x, (0, 1))$. -/
theorem frontierDist_puncturedHalfPlane_near_puncture {x : EuclideanSpace ℝ (Fin 2)}
    (hx : dist x puncturePoint ≤ 1 / 2) :
    frontierDist puncturedHalfPlane x = dist x puncturePoint := by
  have h1 := (abs_sub_coord_le_dist 1 x puncturePoint).trans hx
  rw [puncturePoint_one] at h1
  have hx1_ge : 1 / 2 ≤ x 1 := by linarith [(abs_le.mp h1).1]
  exact (frontierDist_puncturedHalfPlane_eq_min (by linarith)).trans
    (min_eq_right (hx.trans hx1_ge))

/-! ### 2. Global Unlocalized Visual Content vs. Localized Failure -/

/-- `puncturedHalfPlane` satisfies the literal unlocalized visual boundary content condition at
$c = 4$, $\lambda = 1$, and $C = 1 / 2$. -/
theorem unlocalizedVisualBoundaryContentCondition_puncturedHalfPlane :
    UnlocalizedVisualBoundaryContentCondition puncturedHalfPlane 4 1 (1 / 2) := by
  rw [unlocalizedVisualBoundaryContentCondition_iff]
  refine ⟨by norm_num, by norm_num, fun x hx ↦ ?_⟩
  rcases mem_puncturedHalfPlane_iff.mp hx with ⟨hx1, hx_ne⟩
  let σ : ℝ := if 0 ≤ x 0 then 1 else -1
  have hσ_sq : σ * σ = 1 := by by_cases h : 0 ≤ x 0 <;> simp [σ, h]
  have hσ_abs : |σ| = 1 := by by_cases h : 0 ≤ x 0 <;> simp [σ, h]
  have hσ_x0 : 0 ≤ σ * x 0 := by
    by_cases h : 0 ≤ x 0; · simp [σ, h]
    · simp only [σ, h, ↓reduceIte, neg_one_mul]; linarith
  let cx : ℝ := x 0 + σ * (5 / 2) * x 1
  let rx : ℝ := (1 / 2) * x 1
  let π : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
    fun z ↦ EuclideanSpace.single 0 (z 0)
  have hπ_lip : LipschitzWith 1 π := by
    rw [lipschitzWith_iff_dist_le_mul]; intro z₁ z₂
    have hsub : π z₁ - π z₂ = EuclideanSpace.single 0 (z₁ 0 - z₂ 0) := by
      ext i; fin_cases i; simp [π]
    have hnorm : ‖π z₁ - π z₂‖ = |z₁ 0 - z₂ 0| := by rw [hsub]; simp
    rw [dist_eq_norm, hnorm, NNReal.coe_one, one_mul]; exact abs_sub_coord_le_dist 0 z₁ z₂
  have hcov : Metric.ball (EuclideanSpace.single (0 : Fin 1) cx) rx ⊆
      π '' Metric.visualBoundary puncturedHalfPlane x 4 := by
    intro y hy; let s : ℝ := y 0
    have hs_dist : |s - cx| < rx := by
      have hm := Metric.mem_ball.mp hy
      have hsub : y - EuclideanSpace.single 0 cx = EuclideanSpace.single 0 (s - cx) := by
        ext i; fin_cases i; simp [s]
      rw [dist_eq_norm, hsub] at hm; simpa using hm
    have hσ_diff : |σ * (s - cx)| < (1 / 2) * x 1 := by rwa [abs_mul, hσ_abs, one_mul]
    have hσ_sx : σ * (s - x 0) = (5 / 2) * x 1 + σ * (s - cx) := by
      calc σ * (s - x 0) = (σ * σ) * (5 / 2) * x 1 + σ * (s - cx) := by dsimp [cx]; ring
        _ = (5 / 2) * x 1 + σ * (s - cx) := by rw [hσ_sq, one_mul]
    have hσ_low : 2 * x 1 < σ * (s - x 0) := by linarith [(abs_lt.mp hσ_diff).1]
    have hσ_high : σ * (s - x 0) < 3 * x 1 := by linarith [(abs_lt.mp hσ_diff).2]
    have hsx_abs_lt : |s - x 0| < 3 * x 1 := by
      have h1 : |σ * (s - x 0)| = |s - x 0| := by rw [abs_mul, hσ_abs, one_mul]
      rwa [← h1, abs_of_pos (by linarith)]
    let ξ : EuclideanSpace ℝ (Fin 2) := !₂[s, 0]
    have hξ_fr : ξ ∈ frontier puncturedHalfPlane := by
      rw [frontier_puncturedHalfPlane]; exact Or.inl (by simp [ξ])
    have hdist_xξ : dist x ξ ≤ 4 * x 1 := by
      have hsq : dist x ξ ^ 2 ≤ (4 * x 1) ^ 2 := by
        rw [dist_sq_two]
        simp only [ξ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero]
        rcases abs_lt.mp hsx_abs_lt with ⟨hl, hr⟩
        have h2 : (x 0 - s) ^ 2 < (3 * x 1) ^ 2 := by rw [sub_sq_comm]; exact sq_lt_sq' hl hr
        nlinarith
      nlinarith [dist_nonneg (x := x) (y := ξ)]
    have hξ_str : ξ ∈ straightVisibleBoundary puncturedHalfPlane x (1 / 4) := by
      rw [mem_straightVisibleBoundary_iff, mem_directVisibleBoundary_iff]
      refine ⟨⟨hξ_fr, fun t ht0 ht1 ↦ ?_⟩, fun t ht0 ht1 ↦ ?_⟩
      · rw [mem_puncturedHalfPlane_iff]
        have hz1_pos : 0 < ((1 - t) • x + t • ξ) 1 := by
          have heq1 : ((1 - t) • x + t • ξ) 1 = (1 - t) * x 1 := by simp [ξ]
          rw [heq1]; exact mul_pos (sub_pos.mpr ht1) hx1
        refine ⟨hz1_pos, ?_⟩
        rcases eq_or_lt_of_le ht0 with rfl | ht_pos
        · simpa using hx_ne
        · intro heq
          have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq
          simp only [ξ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
            puncturePoint_zero] at h0
          have hpos : 0 < σ * ((1 - t) * x 0 + t * s) := by
            rw [show σ * ((1 - t) * x 0 + t * s) = σ * x 0 + t * (σ * (s - x 0)) by ring]
            nlinarith
          rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
      · let z : EuclideanSpace ℝ (Fin 2) := (1 - t) • x + t • ξ
        have hz1 : z 1 = (1 - t) * x 1 := by simp [z, ξ]
        rw [show (1 - t) • x + t • ξ = z from rfl,
          frontierDist_puncturedHalfPlane_eq_min (by rw [hz1]; positivity)]
        refine le_min ?_ ?_
        · rw [hz1]
          have h1 : (1 / 4 : ℝ) * min t (1 - t) * dist x ξ ≤ (1 / 4) * (1 - t) * (4 * x 1) :=
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (min_le_right t (1 - t)) (by norm_num)) dist_nonneg).trans
              (mul_le_mul_of_nonneg_left hdist_xξ (by linarith))
          nlinarith
        · have hz0 : z 0 = x 0 + t * (s - x 0) := by simp [z, ξ]; ring
          have hσ_z0 : 2 * t * x 1 ≤ σ * z 0 := by
            rw [hz0, show σ * (x 0 + t * (s - x 0)) = σ * x 0 + t * (σ * (s - x 0)) by ring]
            nlinarith
          have hz0_abs : 2 * t * x 1 ≤ |z 0| := by
            have h1 : |σ * z 0| = |z 0| := by rw [abs_mul, hσ_abs, one_mul]
            rwa [← h1, abs_of_nonneg (by nlinarith)]
          have hdist_zp : |z 0| ≤ dist z puncturePoint := by
            simpa using abs_sub_coord_le_dist 0 z puncturePoint
          have h1 : (1 / 4 : ℝ) * min t (1 - t) * dist x ξ ≤ (1 / 4) * t * (4 * x 1) :=
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (min_le_left t (1 - t)) (by norm_num)) dist_nonneg).trans
              (mul_le_mul_of_nonneg_left hdist_xξ (by linarith))
          nlinarith
    have hξ_vis : ξ ∈ Metric.visualBoundary puncturedHalfPlane x 4 := by
      simpa [show (1 / 4 : ℝ)⁻¹ = 4 by norm_num] using
        straightVisibleBoundary_subset_visualBoundary_of_isDomain isDomain_puncturedHalfPlane hx
          (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1) hξ_str
    exact ⟨ξ, hξ_vis, by ext i; fin_cases i; simp [π, ξ, s]⟩
  have hd_le := (frontierDist_puncturedHalfPlane_eq_min hx1.le).trans_le (min_le_left _ _)
  have h1 : ENNReal.ofReal ((1 / 2 : ℝ) * frontierDist puncturedHalfPlane x ^ (1 : ℝ)) ≤
      ENNReal.ofReal (rx ^ (1 : ℕ)) := by
    rw [Real.rpow_one, pow_one]; exact ENNReal.ofReal_le_ofReal (by dsimp [rx]; linarith)
  have h2 : ENNReal.ofReal (rx ^ (1 : ℕ)) ≤
      ballHausdorffContent 1 (Metric.ball (EuclideanSpace.single (0 : Fin 1) cx) rx) := by
    simpa using rpow_le_ballHausdorffContent_ball
      (m := 1) (EuclideanSpace.single (0 : Fin 1) cx) (by positivity : 0 < rx)
  have h4 : ballHausdorffContent 1 (π '' Metric.visualBoundary puncturedHalfPlane x 4) ≤
      ballHausdorffContent 1 (Metric.visualBoundary puncturedHalfPlane x 4) := by
    simpa using lipschitzWith_ballHausdorffContent_image_le hπ_lip zero_le_one
      (Metric.visualBoundary puncturedHalfPlane x 4)
  exact h1.trans (h2.trans ((ballHausdorffContent_mono 1 hcov).trans h4))

/-- The localized Koskela–Lehrbäck visual boundary content condition fails on `puncturedHalfPlane`
near `puncturePoint` for every choice of parameters $(c, C, C_0)$. -/
theorem not_visualBoundaryContentCondition_puncturedHalfPlane (c C C₀ : ℝ) :
    ¬ VisualBoundaryContentCondition puncturedHalfPlane c 1 C C₀ := by
  rw [visualBoundaryContentCondition_iff]; rintro ⟨_, hC₀, hC, hcov⟩
  have hC₀_pos : 0 < C₀ := by linarith
  let r : ℝ := 1 / (2 * C₀)
  have hr_pos : 0 < r := by positivity
  have hr_le : r ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  let x : EuclideanSpace ℝ (Fin 2) := !₂[0, 1 - r]
  have hx_mem : x ∈ puncturedHalfPlane := ⟨by simp [x]; linarith, fun heq ↦ by
    have h1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) heq
    simp only [x, Matrix.cons_val_one, Matrix.cons_val_fin_one, puncturePoint_one] at h1; linarith⟩
  have hdist : dist x puncturePoint = r := by
    have hsq : dist x puncturePoint ^ 2 = r ^ 2 := by rw [dist_sq_two]; simp [x]
    nlinarith [dist_nonneg (x := x) (y := puncturePoint)]
  have hfd : frontierDist puncturedHalfPlane x = r := by
    rw [frontierDist_puncturedHalfPlane_near_puncture (by linarith), hdist]
  have hsub : Metric.visualBoundary puncturedHalfPlane x c ∩
      Metric.ball x (C₀ * frontierDist puncturedHalfPlane x) ⊆ {puncturePoint} := by
    rintro y ⟨hy_vis, hy_ball⟩
    have hy_fr := Metric.visualBoundary_subset_frontier puncturedHalfPlane x c hy_vis
    rw [frontier_puncturedHalfPlane] at hy_fr
    rcases hy_fr with (hy0 : y 1 = 0) | rfl
    · exfalso
      have hrad : C₀ * frontierDist puncturedHalfPlane x = 1 / 2 := by
        rw [hfd]; dsimp [r]; field_simp [hC₀_pos.ne']
      rw [hrad, Metric.mem_ball] at hy_ball
      have h1 := abs_sub_coord_le_dist 1 y x
      simp only [hy0, x, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_sub, abs_neg] at h1
      rw [abs_of_pos (by linarith)] at h1; linarith
    · rfl
  have hzero : ballHausdorffContent 1 (Metric.visualBoundary puncturedHalfPlane x c ∩
      Metric.ball x (C₀ * frontierDist puncturedHalfPlane x)) = 0 :=
    nonpos_iff_eq_zero.mp ((ballHausdorffContent_mono 1 hsub).trans_eq
      (ballHausdorffContent_singleton_of_pos one_pos puncturePoint))
  have hle := hcov x hx_mem
  rw [hzero, hfd, Real.rpow_one, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
  linarith [mul_pos hC hr_pos]

end Papers.arxiv_2609_22407
