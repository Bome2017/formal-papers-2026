module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan J.S. Isneri, Piero Montecchiari,
   "Prescribed–energy connecting orbits for quasilinear conservative systems", arXiv:2606.22031,
   https://arxiv.org/abs/2606.22031, DOI: https://doi.org/10.1016/j.jde.2026.114667. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22031.GlobalOrbits

/-!
# Duffing-Type Potentials and Minimal c-Connections

Duffing-type potentials satisfying `(V₃)`–`(V₄)` (`duffingRegion`, `IsDuffingPotential`), boundary
geometry of `C₀`, mid-radius `duffingMidRadius`
and energy threshold `duffingThreshold`, sublevel separation plus bounded action minimization,
and existence of minimal `c`-connections and entire/brake-orbit weak solutions for Section 4.2
of
`Piero-Renan_2026_.tex`.

## Main declarations

* `Papers.arxiv_2606_22031.duffingRegion`, `Papers.arxiv_2606_22031.IsDuffingPotential`:
  region `C₀` and `(V₃)`–`(V₄)`.
* `Papers.arxiv_2606_22031.isOpen_duffingRegion`,
  `Papers.arxiv_2606_22031.nonempty_compl_duffingRegion`,
  `Papers.arxiv_2606_22031.nonempty_frontier_duffingRegion`,
  `Papers.arxiv_2606_22031.isCompact_frontier_duffingRegion`,
  `Papers.arxiv_2606_22031.eq_zero_on_frontier_duffingRegion`,
  `Papers.arxiv_2606_22031.exists_pos_norm_gradient_on_frontier_duffingRegion`,
  `Papers.arxiv_2606_22031.exists_neg_near_closure_duffingRegion`.
* `Papers.arxiv_2606_22031.duffingMidRadius`, `Papers.arxiv_2606_22031.duffingThreshold`,
  `Papers.arxiv_2606_22031.duffingMidRadius_pos`, `Papers.arxiv_2606_22031.duffingThreshold_le`,
  `Papers.arxiv_2606_22031.duffingThreshold_pos`.
* `Papers.arxiv_2606_22031.zero_mem_sublevel_inter_ball_duffing`,
  `Papers.arxiv_2606_22031.frontier_duffingRegion_subset_sublevel_inter_infDist_compl`,
  `Papers.arxiv_2606_22031.sublevel_inter_infDist_compl_subset_compl_closedBall`,
  `Papers.arxiv_2606_22031.isCompact_sublevel_inter_ball_duffing_of_lt`,
  `Papers.arxiv_2606_22031.isSublevelSeparated_duffing_of_lt`,
  `Papers.arxiv_2606_22031.hasBoundedMinimization_duffing_of_lt`.
* `Papers.arxiv_2606_22031.exists_duffing_minimalCConnection`,
  `Papers.arxiv_2606_22031.exists_duffing_entire_connectingOrbit`,
  `Papers.arxiv_2606_22031.exists_duffing_brakeOrbit_of_regularValue`.
* `Papers.arxiv_2606_22031.isDuffingPotential_radial_witness`,
  `Papers.arxiv_2606_22031.not_isDuffingPotential_norm_sq`,
  `Papers.arxiv_2606_22031.hasBoundedMinimization_radial_witness`,
  `Papers.arxiv_2606_22031.exists_duffing_minimalCConnection_radial_witness`,
  `Papers.arxiv_2606_22031.exists_duffing_entire_and_brake_radial_witness`:
  positive and negative witnesses.

## Source correspondence

* `(V₃)`, `(V₄)`,
  `\label{p:duffing-connection}`: Section 4.2.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

open Filter Set Topology TopologicalSpace
open scoped InnerProductSpace

namespace Papers.arxiv_2606_22031

/-! ### Section 4.2a: Duffing region `C₀` and hypotheses `(V₃)`–`(V₄)` -/

section DuffingDefinitions

/-- Positive-potential region `C₀ = {x | 0 < V x} ∪ {0}` around the origin. -/
def duffingRegion {E : Type*} [Zero E] (V : E → ℝ) : Set E :=
  {x : E | 0 < V x} ∪ {0}

theorem duffingRegion_def {E : Type*} [Zero E] (V : E → ℝ) :
    duffingRegion V = {x : E | 0 < V x} ∪ {0} := rfl

@[simp, grind =]
theorem mem_duffingRegion_iff {E : Type*} [Zero E] {V : E → ℝ} {x : E} :
    x ∈ duffingRegion V ↔ 0 < V x ∨ x = 0 := Iff.rfl

theorem zero_mem_duffingRegion {E : Type*} [Zero E] (V : E → ℝ) :
    (0 : E) ∈ duffingRegion V := Or.inr rfl

/-- Every point with `0 < V x` belongs to `duffingRegion V`. -/
theorem mem_duffingRegion_of_pos {E : Type*} [Zero E] {V : E → ℝ} {x : E} (hx : 0 < V x) :
    x ∈ duffingRegion V := Or.inl hx

/-- If `V 0 = 0`, then `0 ≤ V x` for every `x ∈ duffingRegion V`. -/
theorem nonneg_of_mem_duffingRegion {E : Type*} [Zero E] {V : E → ℝ} (hV0 : V 0 = 0)
    {x : E} (hx : x ∈ duffingRegion V) : 0 ≤ V x := by
  rcases mem_duffingRegion_iff.1 hx with hpos | rfl
  · exact hpos.le
  · exact hV0.ge

/-- Outside `duffingRegion V`, the potential satisfies `V x ≤ 0`. -/
theorem nonpos_of_notMem_duffingRegion {E : Type*} [Zero E] {V : E → ℝ} {x : E}
    (hx : x ∉ duffingRegion V) : V x ≤ 0 := by
  by_contra hgt; push Not at hgt
  exact hx (mem_duffingRegion_of_pos hgt)

/-- If `V` is continuous and `V 0 = 0`, then `0 ≤ V x` on `closure (duffingRegion V)`. -/
theorem nonneg_of_mem_closure_duffingRegion {E : Type*} [TopologicalSpace E] [Zero E]
    {V : E → ℝ} (hV : Continuous V) (hV0 : V 0 = 0) {x : E}
    (hx : x ∈ closure (duffingRegion V)) : 0 ≤ V x :=
  (isClosed_Ici.preimage hV).closure_subset_iff.2
    (fun _ hy ↦ nonneg_of_mem_duffingRegion hV0 hy) hx

/-- Duffing-type potential assumptions `(V₃)`–`(V₄)` on an inner product space `E`. -/
def IsDuffingPotential {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (V : E → ℝ) : Prop :=
  V 0 = 0 ∧
    (∃ r₀ > 0, ∀ x ∈ Metric.ball (0 : E) (4 * r₀), x ≠ 0 → 0 < V x) ∧
    Bornology.IsBounded (duffingRegion V) ∧
    ∀ x ∈ frontier (duffingRegion V), gradient V x ≠ 0

theorem isDuffingPotential_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (V : E → ℝ) :
    IsDuffingPotential V =
      (V 0 = 0 ∧
        (∃ r₀ > 0, ∀ x ∈ Metric.ball (0 : E) (4 * r₀), x ≠ 0 → 0 < V x) ∧
        Bornology.IsBounded (duffingRegion V) ∧
        ∀ x ∈ frontier (duffingRegion V), gradient V x ≠ 0) := rfl

@[simp, grind =]
theorem isDuffingPotential_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {V : E → ℝ} :
    IsDuffingPotential V ↔
      V 0 = 0 ∧
        (∃ r₀ > 0, ∀ x ∈ Metric.ball (0 : E) (4 * r₀), x ≠ 0 → 0 < V x) ∧
        Bornology.IsBounded (duffingRegion V) ∧
        ∀ x ∈ frontier (duffingRegion V), gradient V x ≠ 0 := Iff.rfl

namespace IsDuffingPotential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {V : E → ℝ}

theorem map_zero (h : IsDuffingPotential V) : V 0 = 0 := h.1

theorem exists_ball_pos (h : IsDuffingPotential V) :
    ∃ r₀ > 0, ∀ x ∈ Metric.ball (0 : E) (4 * r₀), x ≠ 0 → 0 < V x := h.2.1

theorem isBounded (h : IsDuffingPotential V) : Bornology.IsBounded (duffingRegion V) := h.2.2.1

theorem gradient_ne_zero (h : IsDuffingPotential V) {x : E}
    (hx : x ∈ frontier (duffingRegion V)) : gradient V x ≠ 0 := h.2.2.2 x hx

theorem exists_ball_subset_duffingRegion (h : IsDuffingPotential V) :
    ∃ r₀ > 0, Metric.ball (0 : E) (4 * r₀) ⊆ duffingRegion V := by
  obtain ⟨r₀, hr₀, hball⟩ := h.exists_ball_pos
  refine ⟨r₀, hr₀, fun x hx ↦ ?_⟩
  by_cases hx0 : x = 0
  · subst hx0; exact zero_mem_duffingRegion V
  · exact mem_duffingRegion_of_pos (hball x hx hx0)

end IsDuffingPotential

end DuffingDefinitions

/-! ### Section 4.2b: Boundary geometry of `C₀` -/

section Geometry

/-- The Duffing region `duffingRegion V` is open when `V` is continuous and satisfies `(V₃)`. -/
theorem isOpen_duffingRegion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {V : E → ℝ} (hV : Continuous V) (hduf : IsDuffingPotential V) :
    IsOpen (duffingRegion V) := by
  obtain ⟨r₀, hr₀, hball⟩ := hduf.exists_ball_subset_duffingRegion
  have heq : duffingRegion V = {x : E | 0 < V x} ∪ Metric.ball (0 : E) (4 * r₀) := by
    ext x; simp only [mem_duffingRegion_iff, mem_union, mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro (hpos | rfl)
      · exact Or.inl hpos
      · exact Or.inr (Metric.mem_ball_self (by positivity))
    · rintro (hpos | hx)
      · exact Or.inl hpos
      · exact mem_duffingRegion_iff.1 (hball hx)
  rw [heq]
  exact (isOpen_lt continuous_const hV).union Metric.isOpen_ball

/-- The complement of `duffingRegion V` is nonempty in any nontrivial space. -/
theorem nonempty_compl_duffingRegion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] {V : E → ℝ} (hduf : IsDuffingPotential V) :
    (duffingRegion V)ᶜ.Nonempty := by
  obtain ⟨R, hR⟩ := hduf.isBounded.subset_closedBall (0 : E)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  let x : E := ((max R 0 + 1) / ‖v‖) • v
  have hnorm : ‖x‖ = max R 0 + 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hv_pos.ne']
  refine ⟨x, fun hx ↦ ?_⟩
  have hle : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
  rw [hnorm] at hle
  linarith [le_max_left R 0]

/-- The topological frontier of `duffingRegion V` is nonempty in any nontrivial space. -/
theorem nonempty_frontier_duffingRegion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] {V : E → ℝ} (hduf : IsDuffingPotential V) :
    (frontier (duffingRegion V)).Nonempty := by
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hcl_sub : closure (duffingRegion V) ⊆ interior (duffingRegion V) :=
    sdiff_eq_empty.1 hemp
  have hopen : IsOpen (duffingRegion V) := by
    rw [← interior_eq_iff_isOpen]
    exact subset_antisymm interior_subset (subset_closure.trans hcl_sub)
  have hclosed : IsClosed (duffingRegion V) := by
    rw [← closure_eq_iff_isClosed]
    exact subset_antisymm (hcl_sub.trans interior_subset) subset_closure
  obtain ⟨x, _, hx1, hx2⟩ := convex_univ.isPreconnected (duffingRegion V) (duffingRegion V)ᶜ
    hopen hclosed.isOpen_compl (fun _ _ ↦ em _)
    ⟨0, trivial, zero_mem_duffingRegion V⟩
    (let ⟨z, hz⟩ := nonempty_compl_duffingRegion hduf; ⟨z, trivial, hz⟩)
  exact hx2 hx1

/-- The frontier of `duffingRegion V` is compact in any finite-dimensional space. -/
theorem isCompact_frontier_duffingRegion {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {V : E → ℝ} (hduf : IsDuffingPotential V) :
    IsCompact (frontier (duffingRegion V)) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_frontier
    (hduf.isBounded.closure.subset frontier_subset_closure)

/-- Potential `V` vanishes identically on `frontier (duffingRegion V)`. -/
theorem eq_zero_on_frontier_duffingRegion {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {V : E → ℝ} (hV : Continuous V)
    (hduf : IsDuffingPotential V) {x : E} (hx : x ∈ frontier (duffingRegion V)) :
    V x = 0 := by
  have hopen : IsOpen (duffingRegion V) := isOpen_duffingRegion hV hduf
  rw [hopen.frontier_eq] at hx
  exact le_antisymm (nonpos_of_notMem_duffingRegion hx.2)
    (nonneg_of_mem_closure_duffingRegion hV hduf.map_zero hx.1)

/-- Compactness of `frontier (duffingRegion V)` yields a positive lower bound `v₀ ≤ ‖∇V(x)‖`. -/
theorem exists_pos_norm_gradient_on_frontier_duffingRegion {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {V : E → ℝ} (hV : ContDiff ℝ 1 V)
    (hduf : IsDuffingPotential V) :
    ∃ v₀ > 0, ∀ x ∈ frontier (duffingRegion V), v₀ ≤ ‖gradient V x‖ := by
  rcases (frontier (duffingRegion V)).eq_empty_or_nonempty with hemp | hne
  · exact ⟨1, zero_lt_one, by simp [hemp]⟩
  · have hgrad_cont : Continuous (fun x : E ↦ ‖gradient V x‖) := by
      have hf : Continuous (fderiv ℝ V) := (contDiff_one_iff_fderiv.1 hV).2
      have hg : Continuous (gradient V) := by
        change Continuous (fun x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ V x))
        exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp hf
      exact continuous_norm.comp hg
    obtain ⟨x₀, hx₀, hmin⟩ :=
      (isCompact_frontier_duffingRegion hduf).exists_isMinOn hne hgrad_cont.continuousOn
    exact ⟨‖gradient V x₀‖, norm_pos_iff.2 (hduf.gradient_ne_zero hx₀),
      fun x hx ↦ isMinOn_iff.1 hmin x hx⟩

private lemma frontier_nearest_point_properties {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {V : E → ℝ} (hV : ContDiff ℝ 1 V)
    (hduf : IsDuffingPotential V) {x y : E} (hy_cl : y ∈ closure (duffingRegion V))
    (hx_pos : 0 < Metric.infDist x (closure (duffingRegion V)))
    (hdist : Metric.infDist x (closure (duffingRegion V)) = dist x y) :
    y ∈ frontier (duffingRegion V) ∧ V y = 0 ∧
      ⟪gradient V y, x - y⟫_ℝ = -‖x - y‖ * ‖gradient V y‖ := by
  have hxy_pos : 0 < dist x y := hdist ▸ hx_pos
  have hxy_ne : x - y ≠ 0 := sub_ne_zero.2 fun h ↦ by
    rw [h, dist_self] at hxy_pos; exact hxy_pos.not_ge le_rfl
  have hopen : IsOpen (duffingRegion V) := isOpen_duffingRegion hV.continuous hduf
  have hy_not_mem : y ∉ duffingRegion V := fun hy_mem ↦ by
    obtain ⟨ε, hε, hε_ball⟩ := Metric.isOpen_iff.1 hopen y hy_mem
    let t : ℝ := min (1 / 2) (ε / (2 * dist x y))
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
    have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let y' : E := y + t • (x - y)
    have hy'_dist : dist y' y < ε := by
      rw [dist_eq_norm, show y' - y = t • (x - y) by simp [y'], norm_smul,
        Real.norm_of_nonneg ht0.le, ← dist_eq_norm]
      have ht_le : t ≤ ε / (2 * dist x y) := min_le_right _ _
      calc t * dist x y ≤ (ε / (2 * dist x y)) * dist x y :=
            mul_le_mul_of_nonneg_right ht_le hxy_pos.le
        _ = ε / 2 := by field_simp [hxy_pos.ne']
        _ < ε := by linarith
    have hy'_cl : y' ∈ closure (duffingRegion V) := subset_closure (hε_ball hy'_dist)
    have hxy'_dist : dist x y' = (1 - t) * dist x y := by
      rw [dist_eq_norm, show x - y' = (1 - t) • (x - y) by simp [y']; module, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.2 ht1.le), ← dist_eq_norm]
    have hinf_le : Metric.infDist x (closure (duffingRegion V)) ≤ dist x y' :=
      Metric.infDist_le_dist_of_mem hy'_cl
    rw [hdist, hxy'_dist] at hinf_le
    nlinarith
  have hy_fr : y ∈ frontier (duffingRegion V) := by
    rw [hopen.frontier_eq]; exact ⟨hy_cl, hy_not_mem⟩
  have hVy : V y = 0 := eq_zero_on_frontier_duffingRegion hV.continuous hduf hy_fr
  have hgrady_ne : gradient V y ≠ 0 := hduf.gradient_ne_zero hy_fr
  have hV_diff : Differentiable ℝ V := (contDiff_one_iff_fderiv.1 hV).1
  have hinner_nonpos : ∀ w : E, 0 < ⟪gradient V y, w⟫_ℝ → ⟪x - y, w⟫_ℝ ≤ 0 := fun w hw ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ V (y + t • w)) ⟪gradient V y, w⟫_ℝ 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ y + t • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
      have hVf : HasFDerivAt V (InnerProductSpace.toDual ℝ E (gradient V y)) (y + (0 : ℝ) • w) := by
        simpa using (hV_diff y).hasGradientAt.hasFDerivAt
      exact (hVf.comp_hasDerivAt 0 hlin).congr_deriv
        (by rw [InnerProductSpace.toDual_apply_apply])
    have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (V (y + t • w) - V y)) (𝓝[>] 0)
        (𝓝 ⟪gradient V y, w⟫_ℝ) := by
      simpa [slope, zero_smul, add_zero, sub_zero] using hd.tendsto_slope_zero_right
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ * (V (y + t • w) - V y) :=
      htend.eventually (Ioi_mem_nhds hw)
    have hnorm_le : ∀ᶠ t in 𝓝[>] (0 : ℝ), 2 * ⟪x - y, w⟫_ℝ ≤ t * ‖w‖ ^ 2 := by
      filter_upwards [hev, self_mem_nhdsWithin] with t ht_div (ht_pos : 0 < t)
      have hVpos : 0 < V (y + t • w) := by
        have := mul_pos ht_div ht_pos
        rw [mul_assoc, mul_comm (V (y + t • w) - V y) t, ← mul_assoc,
          inv_mul_cancel₀ ht_pos.ne', one_mul, hVy, sub_zero] at this
        exact this
      have hmem : y + t • w ∈ closure (duffingRegion V) :=
        subset_closure (mem_duffingRegion_of_pos hVpos)
      have hle : dist x y ≤ dist x (y + t • w) := by
        rw [← hdist]; exact Metric.infDist_le_dist_of_mem hmem
      have hsq : ‖x - y‖ ^ 2 ≤ ‖x - (y + t • w)‖ ^ 2 := by
        rw [← dist_eq_norm, ← dist_eq_norm]
        exact sq_le_sq' (by linarith [dist_nonneg (x := x) (y := y)]) hle
      have hexp : ‖x - (y + t • w)‖ ^ 2 =
          ‖x - y‖ ^ 2 - 2 * t * ⟪x - y, w⟫_ℝ + t ^ 2 * ‖w‖ ^ 2 := by
        rw [show x - (y + t • w) = (x - y) - t • w by module, norm_sub_sq_real, norm_smul,
          Real.norm_of_nonneg ht_pos.le, real_inner_smul_right]
        ring
      rw [hexp] at hsq
      have hmul : t * (2 * ⟪x - y, w⟫_ℝ) ≤ t * (t * ‖w‖ ^ 2) := by linarith
      exact le_of_mul_le_mul_left hmul ht_pos
    have hlim : Tendsto (fun t : ℝ ↦ t * ‖w‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).mul_const
        (‖w‖ ^ 2)
    have h2le : 2 * ⟪x - y, w⟫_ℝ ≤ 0 := ge_of_tendsto hlim hnorm_le
    linarith
  have hinner_zero : ∀ w : E, ⟪gradient V y, w⟫_ℝ = 0 → ⟪x - y, w⟫_ℝ = 0 := fun w hw ↦ by
    have hle_dir : ∀ u : E, ⟪gradient V y, u⟫_ℝ = 0 → ⟪x - y, u⟫_ℝ ≤ 0 := fun u hu ↦ by
      have hpos : ∀ ε : ℝ, 0 < ε → ⟪x - y, u + ε • gradient V y⟫_ℝ ≤ 0 := fun ε hε ↦ by
        refine hinner_nonpos (u + ε • gradient V y) ?_
        rw [inner_add_right, hu, zero_add, real_inner_smul_right, real_inner_self_eq_norm_sq]
        exact mul_pos hε (sq_pos_of_pos (norm_pos_iff.2 hgrady_ne))
      have htend : Tendsto (fun ε : ℝ ↦ ⟪x - y, u⟫_ℝ + ε * ⟪x - y, gradient V y⟫_ℝ)
          (𝓝[>] 0) (𝓝 ⟪x - y, u⟫_ℝ) := by
        simpa using tendsto_const_nhds.add
          (((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).mul_const
            ⟪x - y, gradient V y⟫_ℝ)
      refine le_of_tendsto htend ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      simpa [inner_add_right, real_inner_smul_right] using hpos ε hε
    exact le_antisymm (hle_dir w hw) (by
      have hneg := hle_dir (-w) (by simpa using neg_eq_zero.2 hw)
      simpa using hneg)
  let c₀ : ℝ := ⟪gradient V y, x - y⟫_ℝ / ‖gradient V y‖ ^ 2
  let w₀ : E := (x - y) - c₀ • gradient V y
  have hw₀_grad : ⟪gradient V y, w₀⟫_ℝ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    dsimp [c₀]; field_simp [hgrady_ne]; ring
  have hw₀_xy : ⟪x - y, w₀⟫_ℝ = 0 := hinner_zero w₀ hw₀_grad
  have hw₀_zero : w₀ = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq]
    calc ⟪w₀, w₀⟫_ℝ = ⟪x - y, w₀⟫_ℝ - c₀ * ⟪gradient V y, w₀⟫_ℝ := by
          dsimp [w₀]; rw [inner_sub_left, real_inner_smul_left]
      _ = 0 := by rw [hw₀_xy, hw₀_grad, mul_zero, sub_zero]
  have hxy_eq : x - y = c₀ • gradient V y := sub_eq_zero.1 hw₀_zero
  have hc₀_nonpos : c₀ ≤ 0 := by
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    rw [real_inner_comm]
    refine hinner_nonpos (gradient V y) ?_
    rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.2 hgrady_ne)
  refine ⟨hy_fr, hVy, ?_⟩
  rw [hxy_eq, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
    Real.norm_of_nonpos hc₀_nonpos]
  ring

/-- Uniform sign change outside `closure (duffingRegion V)`: there exists `δ₀ > 0` such that
`V x < 0` whenever `0 < infDist x (closure (duffingRegion V)) < δ₀`. -/
theorem exists_neg_near_closure_duffingRegion {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {V : E → ℝ} (hV : ContDiff ℝ 1 V)
    (hduf : IsDuffingPotential V) :
    ∃ δ₀ > 0, ∀ x : E, 0 < Metric.infDist x (closure (duffingRegion V)) →
      Metric.infDist x (closure (duffingRegion V)) < δ₀ → V x < 0 := by
  obtain ⟨v₀, hv₀, hgrad_lb⟩ := exists_pos_norm_gradient_on_frontier_duffingRegion hV hduf
  obtain ⟨R₀, hR₀⟩ := hduf.isBounded.closure.subset_closedBall (0 : E)
  have hV_diff : Differentiable ℝ V := (contDiff_one_iff_fderiv.1 hV).1
  have hgrad_cont : Continuous (gradient V) := by
    change Continuous (fun x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ V x))
    exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp (contDiff_one_iff_fderiv.1 hV).2
  obtain ⟨η, hη, hη_unif⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : E) (R₀ + 1)).uniformContinuousOn_of_continuous
      hgrad_cont.continuousOn)
    (v₀ / 2) (by positivity)
  refine ⟨min 1 η, lt_min zero_lt_one hη, fun x hx_pos hx_lt ↦ ?_⟩
  have hx_lt1 : Metric.infDist x (closure (duffingRegion V)) < 1 :=
    hx_lt.trans_le (min_le_left _ _)
  have hx_ltη : Metric.infDist x (closure (duffingRegion V)) < η :=
    hx_lt.trans_le (min_le_right _ _)
  have hcl_ne : (closure (duffingRegion V)).Nonempty :=
    ⟨0, subset_closure (zero_mem_duffingRegion V)⟩
  obtain ⟨y, hy_cl, hdist⟩ := isClosed_closure.exists_infDist_eq_dist hcl_ne x
  obtain ⟨hy_fr, hVy, hinner_grad⟩ :=
    frontier_nearest_point_properties hV hduf hy_cl hx_pos hdist
  have hxy_pos : 0 < dist x y := hdist ▸ hx_pos
  have hxy_norm_pos : 0 < ‖x - y‖ := by rwa [← dist_eq_norm]
  have hgrady_lb : v₀ ≤ ‖gradient V y‖ := hgrad_lb y hy_fr
  have hy_ball : ‖y‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hy_cl
  have hseg_ball : ∀ t ∈ Icc (0 : ℝ) 1, y + t • (x - y) ∈ Metric.closedBall (0 : E) (R₀ + 1) :=
    fun t ht ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have htri : ‖y + t • (x - y)‖ ≤ ‖y‖ + t * ‖x - y‖ :=
        (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg ht.1])
      have h1 : t * ‖x - y‖ ≤ 1 * 1 := mul_le_mul ht.2
        (by rw [← dist_eq_norm, ← hdist]; exact hx_lt1.le) (norm_nonneg _) zero_le_one
      linarith
  have hseg_dist : ∀ t ∈ Icc (0 : ℝ) 1, dist (y + t • (x - y)) y < η := fun t ht ↦ by
    rw [dist_eq_norm, show y + t • (x - y) - y = t • (x - y) by abel, norm_smul,
      Real.norm_of_nonneg ht.1, ← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg ht.2).trans_lt (hdist ▸ hx_ltη)
  let g : ℝ → ℝ := fun t ↦ V (y + t • (x - y))
  let g' : ℝ → ℝ := fun t ↦ ⟪gradient V (y + t • (x - y)), x - y⟫_ℝ
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    (hV.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
  have hg_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ y + s • (x - y)) (x - y) t := by
      simpa using ((hasDerivAt_id t).smul_const (x - y)).const_add y
    exact ((hV_diff (y + t • (x - y))).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hlin).congr_deriv
      (by rw [InnerProductSpace.toDual_apply_apply])
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one hg_cont hg_deriv
  have ht_icc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  have hdiff_grad : ‖gradient V (y + t • (x - y)) - gradient V y‖ < v₀ / 2 := by
    rw [← dist_eq_norm]
    exact hη_unif (y + t • (x - y)) (hseg_ball t ht_icc) y
      (by simpa using hseg_ball 0 ⟨le_rfl, zero_le_one⟩) (hseg_dist t ht_icc)
  have hcs : ⟪gradient V (y + t • (x - y)) - gradient V y, x - y⟫_ℝ ≤
      ‖gradient V (y + t • (x - y)) - gradient V y‖ * ‖x - y‖ :=
    real_inner_le_norm _ _
  have hsplit : g' t = ⟪gradient V y, x - y⟫_ℝ +
      ⟪gradient V (y + t • (x - y)) - gradient V y, x - y⟫_ℝ := by
    dsimp [g']; rw [inner_sub_left]; ring
  have h1 : ‖gradient V (y + t • (x - y)) - gradient V y‖ * ‖x - y‖ < (v₀ / 2) * ‖x - y‖ :=
    mul_lt_mul_of_pos_right hdiff_grad hxy_norm_pos
  have h2 : -‖x - y‖ * ‖gradient V y‖ ≤ -v₀ * ‖x - y‖ := by
    have := mul_le_mul_of_nonneg_left hgrady_lb hxy_norm_pos.le
    linarith
  have hneg_prod : -v₀ * ‖x - y‖ + (v₀ / 2) * ‖x - y‖ < 0 := by
    have := mul_neg_of_neg_of_pos (by linarith : -v₀ + v₀ / 2 < 0) hxy_norm_pos
    linarith
  have hg1 : g 1 = V x := by simp [g]
  have hg0 : g 0 = 0 := by simp [g, hVy]
  rw [hg1, hg0, sub_zero, sub_zero, div_one] at hslope
  linarith

end Geometry

/-! ### Section 4.2c: Mid-radius `duffingMidRadius` and threshold `duffingThreshold` -/

section Threshold

/-- Half-distance from `0` to the complement `(duffingRegion V)ᶜ`. -/
def duffingMidRadius {E : Type*} [SeminormedAddCommGroup E] (V : E → ℝ) : ℝ :=
  Metric.infDist (0 : E) (duffingRegion V)ᶜ / 2

theorem duffingMidRadius_def {E : Type*} [SeminormedAddCommGroup E] (V : E → ℝ) :
    duffingMidRadius V = Metric.infDist (0 : E) (duffingRegion V)ᶜ / 2 := rfl

/-- Threshold value `c* = inf {V x | x ∈ C₀ \ (B_{r̄}(0) ∪ N_{r̄}(C₀ᶜ))}`. -/
def duffingThreshold {E : Type*} [SeminormedAddCommGroup E] (V : E → ℝ) : ℝ :=
  sInf (V '' (duffingRegion V \ (Metric.ball (0 : E) (duffingMidRadius V) ∪
    {x : E | Metric.infDist x (duffingRegion V)ᶜ < duffingMidRadius V})))

theorem duffingThreshold_def {E : Type*} [SeminormedAddCommGroup E] (V : E → ℝ) :
    duffingThreshold V =
      sInf (V '' (duffingRegion V \ (Metric.ball (0 : E) (duffingMidRadius V) ∪
        {x : E | Metric.infDist x (duffingRegion V)ᶜ < duffingMidRadius V}))) := rfl

/-- Strict positivity `0 < duffingMidRadius V` for a Duffing potential in a nontrivial space. -/
theorem duffingMidRadius_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] {V : E → ℝ} (hduf : IsDuffingPotential V) :
    0 < duffingMidRadius V := by
  obtain ⟨r₀, hr₀, hball⟩ := hduf.exists_ball_subset_duffingRegion
  have hle : 4 * r₀ ≤ Metric.infDist (0 : E) (duffingRegion V)ᶜ := by
    refine (Metric.le_infDist (nonempty_compl_duffingRegion hduf)).2 fun y hy ↦ ?_
    by_contra hlt; push Not at hlt
    exact hy (hball (by simpa [Metric.mem_ball, dist_comm] using hlt))
  rw [duffingMidRadius_def]
  linarith

private lemma duffingMidRegion_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] {V : E → ℝ} (hduf : IsDuffingPotential V) :
    (duffingRegion V \ (Metric.ball (0 : E) (duffingMidRadius V) ∪
      {x : E | Metric.infDist x (duffingRegion V)ᶜ < duffingMidRadius V})) =
      {x : E | duffingMidRadius V ≤ dist x 0 ∧
        duffingMidRadius V ≤ Metric.infDist x (duffingRegion V)ᶜ} := by
  have hr : 0 < duffingMidRadius V := duffingMidRadius_pos hduf
  ext x
  simp only [Set.mem_sdiff, mem_union, Metric.mem_ball, mem_ofPred_eq, not_or, not_lt]
  refine ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, h1, h2⟩⟩
  by_contra hnot
  have h0 := Metric.infDist_zero_of_mem (show x ∈ (duffingRegion V)ᶜ from hnot)
  linarith

private lemma duffingMidRadius_le_infDist_compl {E : Type*} [SeminormedAddCommGroup E]
    {V : E → ℝ} (hne : (duffingRegion V)ᶜ.Nonempty) {x : E}
    (hx : dist x 0 ≤ duffingMidRadius V) :
    duffingMidRadius V ≤ Metric.infDist x (duffingRegion V)ᶜ := by
  refine (Metric.le_infDist hne).2 fun w hw ↦ ?_
  have h1 : 2 * duffingMidRadius V ≤ dist 0 w := by
    rw [duffingMidRadius_def]; linarith [Metric.infDist_le_dist_of_mem (x := (0 : E)) hw]
  have htri : dist 0 w ≤ dist 0 x + dist x w := dist_triangle 0 x w
  rw [dist_comm 0 x] at htri
  linarith

private lemma duffingMidRegion_nonempty {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] {V : E → ℝ}
    (hV : Continuous V) (hduf : IsDuffingPotential V) :
    (duffingRegion V \ (Metric.ball (0 : E) (duffingMidRadius V) ∪
      {x : E | Metric.infDist x (duffingRegion V)ᶜ < duffingMidRadius V})).Nonempty := by
  have hclosed : IsClosed (duffingRegion V)ᶜ := (isOpen_duffingRegion hV hduf).isClosed_compl
  have hne : (duffingRegion V)ᶜ.Nonempty := nonempty_compl_duffingRegion hduf
  obtain ⟨z, _, hz_dist⟩ := hclosed.exists_infDist_eq_dist hne (0 : E)
  let m : E := (1 / 2 : ℝ) • z
  have hm_dist : dist m 0 = duffingMidRadius V := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num),
      ← dist_zero_left z, ← hz_dist, duffingMidRadius_def]
    ring
  rw [duffingMidRegion_eq hduf]
  exact ⟨m, hm_dist.ge, duffingMidRadius_le_infDist_compl hne hm_dist.le⟩

/-- Lower bound `duffingThreshold V ≤ V x` on the separating annulus of `duffingRegion V`. -/
theorem duffingThreshold_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {V : E → ℝ} (hduf : IsDuffingPotential V) {x : E}
    (hx : x ∈ duffingRegion V \ (Metric.ball (0 : E) (duffingMidRadius V) ∪
      {x : E | Metric.infDist x (duffingRegion V)ᶜ < duffingMidRadius V})) :
    duffingThreshold V ≤ V x := by
  refine csInf_le ⟨0, ?_⟩ ⟨x, hx, rfl⟩
  rintro _ ⟨y, hy, rfl⟩
  exact nonneg_of_mem_duffingRegion hduf.map_zero hy.1

/-- Strict positivity `0 < duffingThreshold V` for a continuous Duffing potential in a
finite-dimensional nontrivial space. -/
theorem duffingThreshold_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {V : E → ℝ} (hV : Continuous V)
    (hduf : IsDuffingPotential V) :
    0 < duffingThreshold V := by
  let A := duffingRegion V \ (Metric.ball (0 : E) (duffingMidRadius V) ∪
    {x : E | Metric.infDist x (duffingRegion V)ᶜ < duffingMidRadius V})
  have hA_closed : IsClosed A := by
    rw [show A = {x : E | duffingMidRadius V ≤ dist x 0 ∧
        duffingMidRadius V ≤ Metric.infDist x (duffingRegion V)ᶜ} from
      duffingMidRegion_eq hduf]
    exact (isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
      (isClosed_le continuous_const (Metric.continuous_infDist_pt _))
  have hA_compact : IsCompact A :=
    Metric.isCompact_of_isClosed_isBounded hA_closed (hduf.isBounded.subset sdiff_subset)
  obtain ⟨x₀, hx₀, hmin⟩ :=
    hA_compact.exists_isMinOn (duffingMidRegion_nonempty hV hduf) hV.continuousOn
  have hEq : duffingThreshold V = V x₀ := by
    refine le_antisymm (duffingThreshold_le hduf hx₀) ?_
    refine le_csInf ⟨V x₀, x₀, hx₀, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact isMinOn_iff.1 hmin y hy
  have hx₀_ne : x₀ ≠ 0 := fun h ↦
    absurd (Or.inl (h ▸ Metric.mem_ball_self (duffingMidRadius_pos hduf))) hx₀.2
  have hVpos : 0 < V x₀ := (mem_duffingRegion_iff.1 hx₀.1).resolve_right hx₀_ne
  rwa [hEq]

end Threshold

/-! ### Section 4.2d: Sublevel separation `(V_c)` and coercivity `(J_c)` -/

section SublevelAndBoundedMinimization

private lemma duffingThreshold_le_of_dist {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E] {V : E → ℝ}
    (hduf : IsDuffingPotential V) {x : E} (h1 : duffingMidRadius V ≤ dist x 0)
    (h2 : duffingMidRadius V ≤ Metric.infDist x (duffingRegion V)ᶜ) :
    duffingThreshold V ≤ V x := by
  refine duffingThreshold_le hduf ?_
  rw [duffingMidRegion_eq hduf]
  exact ⟨h1, h2⟩

private lemma infDist_compl_lt_duffingMidRadius_subset {E : Type*} [SeminormedAddCommGroup E]
    (V : E → ℝ) :
    {x : E | Metric.infDist x (duffingRegion V)ᶜ < duffingMidRadius V} ⊆
      (Metric.closedBall (0 : E) (duffingMidRadius V))ᶜ := by
  intro x hx hx_ball
  have hne : (duffingRegion V)ᶜ.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp only [mem_ofPred_eq, hemp, Metric.infDist_empty, duffingMidRadius_def, zero_div] at hx
    exact lt_irrefl 0 hx
  have hle := duffingMidRadius_le_infDist_compl hne (Metric.mem_closedBall.1 hx_ball)
  have hx_lt : Metric.infDist x (duffingRegion V)ᶜ < duffingMidRadius V := hx
  linarith

/-- Left well `VcMinus` contains `0` for any `c ≥ 0`. -/
theorem zero_mem_sublevel_inter_ball_duffing {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E] {V : E → ℝ}
    (hduf : IsDuffingPotential V) {c : ℝ} (hc : 0 ≤ c) :
    (0 : E) ∈ sublevel V c ∩ Metric.ball (0 : E) (duffingMidRadius V) :=
  ⟨by simpa [mem_sublevel_iff, hduf.map_zero] using hc,
    Metric.mem_ball_self (duffingMidRadius_pos hduf)⟩

/-- Frontier `∂C₀` is contained in `VcPlus` for any `c ≥ 0` (`\label{l321}`(a)). -/
theorem frontier_duffingRegion_subset_sublevel_inter_infDist_compl {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E]
    {V : E → ℝ} (hV : Continuous V) (hduf : IsDuffingPotential V) {c : ℝ} (hc : 0 ≤ c) :
    frontier (duffingRegion V) ⊆
      sublevel V c ∩ {x : E | Metric.infDist x (duffingRegion V)ᶜ < duffingMidRadius V} := by
  intro x hx
  have hVx : V x = 0 := eq_zero_on_frontier_duffingRegion hV hduf hx
  have hx_not : x ∉ duffingRegion V := by
    rw [(isOpen_duffingRegion hV hduf).frontier_eq] at hx
    exact hx.2
  refine ⟨by simpa [mem_sublevel_iff, hVx] using hc, ?_⟩
  rw [mem_ofPred_eq, Metric.infDist_zero_of_mem (show x ∈ (duffingRegion V)ᶜ from hx_not)]
  exact duffingMidRadius_pos hduf

/-- Right well `VcPlus` is separated from `closedBall 0 r̄` (`\label{l321}`(a)). -/
theorem sublevel_inter_infDist_compl_subset_compl_closedBall {E : Type*}
    [SeminormedAddCommGroup E] (V : E → ℝ) (c : ℝ) :
    sublevel V c ∩ {x : E | Metric.infDist x (duffingRegion V)ᶜ < duffingMidRadius V} ⊆
      (Metric.closedBall (0 : E) (duffingMidRadius V))ᶜ :=
  inter_subset_right.trans (infDist_compl_lt_duffingMidRadius_subset V)

private lemma sublevel_inter_ball_eq_inter_closedBall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E] {V : E → ℝ}
    (hduf : IsDuffingPotential V) {c : ℝ} (hc : c < duffingThreshold V) :
    sublevel V c ∩ Metric.ball (0 : E) (duffingMidRadius V) =
      sublevel V c ∩ Metric.closedBall (0 : E) (duffingMidRadius V) := by
  refine subset_antisymm (inter_subset_inter_right _ Metric.ball_subset_closedBall) ?_
  rintro x ⟨hVc, hx_cb⟩
  refine ⟨hVc, ?_⟩
  rw [Metric.mem_closedBall] at hx_cb
  rcases lt_or_eq_of_le hx_cb with hlt | heq
  · exact hlt
  · exfalso
    have hne : (duffingRegion V)ᶜ.Nonempty := nonempty_compl_duffingRegion hduf
    have hinf_ge := duffingMidRadius_le_infDist_compl hne heq.le
    have hle := duffingThreshold_le_of_dist hduf heq.ge hinf_ge
    have hsub : V x ≤ c := hVc
    linarith

/-- Left well `VcMinus` is compact for `c < duffingThreshold V` (`\label{l321}`(a)). -/
theorem isCompact_sublevel_inter_ball_duffing_of_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] {V : E → ℝ}
    (hV : Continuous V) (hduf : IsDuffingPotential V) {c : ℝ} (hc : c < duffingThreshold V) :
    IsCompact (sublevel V c ∩ Metric.ball (0 : E) (duffingMidRadius V)) := by
  rw [sublevel_inter_ball_eq_inter_closedBall hduf hc]
  exact (isCompact_closedBall (0 : E) (duffingMidRadius V)).inter_left (isClosed_sublevel hV c)

/-- Sublevel separation `(V_c)` holds for `c ∈ [0, duffingThreshold V)` (`\label{l321}`(a)). -/
theorem isSublevelSeparated_duffing_of_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] {V : E → ℝ}
    (hV : Continuous V) (hduf : IsDuffingPotential V) {c : ℝ}
    (hc : c ∈ Set.Ico 0 (duffingThreshold V)) :
    IsSublevelSeparated V c
      (sublevel V c ∩ Metric.ball (0 : E) (duffingMidRadius V))
      (sublevel V c ∩ {x : E | Metric.infDist x (duffingRegion V)ᶜ < duffingMidRadius V}) := by
  let VcMinus := sublevel V c ∩ Metric.ball (0 : E) (duffingMidRadius V)
  let VcPlus := sublevel V c ∩ {x : E | Metric.infDist x (duffingRegion V)ᶜ < duffingMidRadius V}
  have hcomp : IsCompact VcMinus := isCompact_sublevel_inter_ball_duffing_of_lt hV hduf hc.2
  have hm_ne : VcMinus.Nonempty := ⟨0, zero_mem_sublevel_inter_ball_duffing hduf hc.1⟩
  have hp_ne : VcPlus.Nonempty :=
    (nonempty_frontier_duffingRegion hduf).mono
      (frontier_duffingRegion_subset_sublevel_inter_infDist_compl hV hduf hc.1)
  have hunion : VcMinus ∪ VcPlus = sublevel V c := by
    refine subset_antisymm (union_subset inter_subset_left inter_subset_left) fun x hx ↦ ?_
    by_cases hball : x ∈ Metric.ball (0 : E) (duffingMidRadius V)
    · exact Or.inl ⟨hx, hball⟩
    · refine Or.inr ⟨hx, ?_⟩
      by_contra hnot
      have hle_inf : duffingMidRadius V ≤ Metric.infDist x (duffingRegion V)ᶜ := by
        simpa [mem_ofPred_eq] using hnot
      have hle := duffingThreshold_le_of_dist hduf (not_lt.1 (Metric.mem_ball.not.1 hball)) hle_inf
      have hVc : V x ≤ c := hx
      linarith [hc.2]
  have hp_eq : VcPlus = sublevel V c ∩ (Metric.ball (0 : E) (duffingMidRadius V))ᶜ := by
    refine subset_antisymm ?_ ?_
    · rintro x ⟨hVc, hx⟩
      refine ⟨hVc, fun hx_ball ↦ ?_⟩
      exact sublevel_inter_infDist_compl_subset_compl_closedBall V c ⟨hVc, hx⟩
        (Metric.ball_subset_closedBall hx_ball)
    · rintro x ⟨hVc, hx_not⟩
      have hx_u : x ∈ VcMinus ∪ VcPlus := hunion.symm ▸ hVc
      exact hx_u.resolve_left fun hm ↦ hx_not hm.2
  have hp_closed : IsClosed VcPlus := by
    rw [hp_eq]
    exact (isClosed_sublevel hV c).inter Metric.isOpen_ball.isClosed_compl
  have hdisj : Disjoint VcMinus VcPlus := disjoint_left.2 fun x hm hp ↦
    sublevel_inter_infDist_compl_subset_compl_closedBall V c hp
      (Metric.ball_subset_closedBall hm.2)
  have hdist_pos : 0 < setDist VcMinus VcPlus := by
    obtain ⟨x₀, hx₀, hmin⟩ :=
      hcomp.exists_isMinOn hm_ne (Metric.continuous_infDist_pt VcPlus).continuousOn
    have hx₀_not : x₀ ∉ VcPlus := hdisj.notMem_of_mem_left hx₀
    have hpos : 0 < Metric.infDist x₀ VcPlus := (hp_closed.notMem_iff_infDist_pos hp_ne).1 hx₀_not
    refine lt_of_lt_of_le hpos ((le_setDist_iff hm_ne hp_ne).2 fun x hx y hy ↦ ?_)
    exact (isMinOn_iff.1 hmin x hx).trans (Metric.infDist_le_dist_of_mem hy)
  exact ⟨hcomp.isClosed, hp_closed, hm_ne, hp_ne, hunion, hdist_pos⟩

/-- Bounded minimization `(J_c)` holds for `c ∈ [0, duffingThreshold V)` (`\label{l321}`(b)). -/
theorem hasBoundedMinimization_duffing_of_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] (ϕ : ℝ → ℝ)
    {V : E → ℝ} (hV : ContDiff ℝ 1 V) (hduf : IsDuffingPotential V)
    {c : ℝ} (hc : c ∈ Set.Ico 0 (duffingThreshold V)) :
    ∃ R > 0, HasBoundedMinimization (actionFun ϕ V c)
      (admissibleSet ϕ V c
        (sublevel V c ∩ Metric.ball (0 : E) (duffingMidRadius V))
        (sublevel V c ∩ {x : E | Metric.infDist x (duffingRegion V)ᶜ < duffingMidRadius V})) R := by
  obtain ⟨R₀, hR₀⟩ := hduf.isBounded.closure.subset_closedBall (0 : E)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let VcMinus := sublevel V c ∩ Metric.ball (0 : E) (duffingMidRadius V)
  let VcPlus := sublevel V c ∩ {x : E | Metric.infDist x (duffingRegion V)ᶜ < duffingMidRadius V}
  refine ⟨R, hR_pos, hR_pos, ?_⟩
  suffices hsub : ∀ q ∈ admissibleSet ϕ V c VcMinus VcPlus, ∀ t : ℝ, ‖q t‖ ≤ R by
    have heq : {q ∈ admissibleSet ϕ V c VcMinus VcPlus | ∀ t, ‖q t‖ ≤ R} =
        admissibleSet ϕ V c VcMinus VcPlus := by
      ext q; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hsub q h⟩⟩
    rw [heq]
  intro q hq t
  suffices hcl : q t ∈ closure (duffingRegion V) by
    have hball := hR₀ hcl
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    exact hball.trans (le_max_left _ _)
  rcases eq_or_lt_of_le hc.1 with rfl | hc_pos
  · by_contra hnot
    have hcl_ne : (closure (duffingRegion V)).Nonempty :=
      ⟨0, subset_closure (zero_mem_duffingRegion V)⟩
    have hf_t : 0 < Metric.infDist (q t) (closure (duffingRegion V)) :=
      (isClosed_closure.notMem_iff_infDist_pos hcl_ne).1 hnot
    obtain ⟨δ₀, hδ₀, hneg⟩ := exists_neg_near_closure_duffingRegion hV hduf
    obtain ⟨t₀, ht₀⟩ :=
      ((mem_admissibleSet_iff_frequently.1 hq).2.1 (duffingMidRadius V)
        (duffingMidRadius_pos hduf)).exists
    obtain ⟨y, hy_mem, hy_dist⟩ :=
      (Metric.infDist_lt_iff ⟨0, zero_mem_sublevel_inter_ball_duffing hduf le_rfl⟩).1 ht₀
    have hqt₀_in : q t₀ ∈ duffingRegion V := by
      by_contra hnot_reg
      have htri : Metric.infDist (0 : E) (duffingRegion V)ᶜ ≤ dist (0 : E) (q t₀) :=
        Metric.infDist_le_dist_of_mem (show q t₀ ∈ (duffingRegion V)ᶜ from hnot_reg)
      have hqt₀_dist : dist (0 : E) (q t₀) < 2 * duffingMidRadius V := by
        have hy_ball : dist (0 : E) y < duffingMidRadius V := by
          simpa [dist_comm] using Metric.mem_ball.1 hy_mem.2
        calc dist (0 : E) (q t₀) ≤ dist (0 : E) y + dist y (q t₀) := dist_triangle 0 y (q t₀)
          _ = dist (0 : E) y + dist (q t₀) y := by rw [dist_comm y (q t₀)]
          _ < duffingMidRadius V + duffingMidRadius V := add_lt_add hy_ball hy_dist
          _ = 2 * duffingMidRadius V := by ring
      rw [duffingMidRadius_def] at hqt₀_dist
      linarith
    have hf_t₀ : Metric.infDist (q t₀) (closure (duffingRegion V)) = 0 :=
      Metric.infDist_zero_of_mem (subset_closure hqt₀_in)
    let f : ℝ → ℝ := fun s ↦ Metric.infDist (q s) (closure (duffingRegion V))
    have hf_cont : Continuous f :=
      (Metric.continuous_infDist_pt (closure (duffingRegion V))).comp hq.1.1.continuous
    let a : ℝ := min (δ₀ / 2) (f t / 2)
    have ha_pos : 0 < a := lt_min (by positivity) (by positivity)
    have ha_lt_δ : a < δ₀ := (min_le_left _ _).trans_lt (by linarith)
    have ha_lt_ft : a < f t := (min_le_right _ _).trans_lt (by linarith)
    obtain ⟨t₂, _, ht₂⟩ : ∃ t₂, t₂ ∈ Icc (min t₀ t) (max t₀ t) ∧ f t₂ = a := by
      rcases le_total t₀ t with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]
        exact intermediate_value_Icc hle hf_cont.continuousOn
          ⟨by linarith [hf_t₀], ha_lt_ft.le⟩
      · rw [min_eq_right hle, max_eq_left hle]
        exact intermediate_value_Icc' hle hf_cont.continuousOn
          ⟨by linarith [hf_t₀], ha_lt_ft.le⟩
    rw [← ht₂] at ha_pos ha_lt_δ
    have hVneg : V (q t₂) < 0 := hneg (q t₂) ha_pos ha_lt_δ
    linarith [hq.1.2 t₂]
  · exact subset_closure (mem_duffingRegion_of_pos (lt_of_lt_of_le hc_pos (hq.1.2 t)))

/-- Existence of a minimal `c`-connection for any Duffing potential `V ∈ C¹(E; ℝ)` and energy
parameter `c ∈ [0, duffingThreshold V)`. -/
theorem exists_duffing_minimalCConnection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) {V : E → ℝ} (hV : ContDiff ℝ 1 V)
    (hduf : IsDuffingPotential V) {c : ℝ} (hc : c ∈ Set.Ico 0 (duffingThreshold V)) :
    ∃ α ω : EReal, ∃ q : ℝ → E, IsMinimalCConnection ϕ V c
      (sublevel V c ∩ Metric.ball (0 : E) (duffingMidRadius V))
      (sublevel V c ∩ {x : E | Metric.infDist x (duffingRegion V)ᶜ < duffingMidRadius V})
      α ω q := by
  obtain ⟨_, _, hJ⟩ := hasBoundedMinimization_duffing_of_lt ϕ hV hduf hc
  exact exists_minimalCConnection hϕ hV (isSublevelSeparated_duffing_of_lt hV.continuous hduf hc) hJ

/-- Every Duffing potential `V ∈ C¹(E; ℝ)` and energy `c ∈ [0, duffingThreshold V)` admits a
bounded entire `C¹` weak solution `q_c : ℝ → E` with constant energy `-c` connecting the two
separated sublevel components (Section 4.2). -/
theorem exists_duffing_entire_connectingOrbit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) {V : E → ℝ} (hV : ContDiff ℝ 1 V)
    (hduf : IsDuffingPotential V) {c : ℝ} (hc : c ∈ Set.Ico 0 (duffingThreshold V)) :
    let VcMinus := sublevel V c ∩ Metric.ball (0 : E) (duffingMidRadius V)
    let VcPlus := sublevel V c ∩ {x : E | Metric.infDist x (duffingRegion V)ᶜ < duffingMidRadius V}
    ∃ q_c : ℝ → E,
      ContDiff ℝ 1 q_c ∧
      IsW1PhiCurve ϕ q_c ∧
      IsWeakEulerLagrangeOn ϕ V ⊤ q_c (deriv q_c) ∧
      (∀ t : ℝ, energy ϕ V q_c (deriv q_c) t = -c) ∧
      (∀ t : ℝ, c ≤ V (q_c t)) ∧
      (∃ R > 0, ∀ t : ℝ, ‖q_c t‖ ≤ R) ∧
      (∀ ε > 0, ∃ t : ℝ, Metric.infDist (q_c t) VcMinus < ε) ∧
      (∀ ε > 0, ∃ t : ℝ, Metric.infDist (q_c t) VcPlus < ε) := by
  intro VcMinus VcPlus
  have hsep := isSublevelSeparated_duffing_of_lt hV.continuous hduf hc
  obtain ⟨R, hR, hJ⟩ := hasBoundedMinimization_duffing_of_lt ϕ hV hduf hc
  obtain ⟨α, ω, q, hmin, hbdd⟩ := exists_minimalCConnection_bounded hϕ hV hsep hJ
  obtain ⟨hcd1, hW, hEL, hen, hpot, hM_prop, hdm, hdp⟩ :=
    hmin.1.entireConnectingOrbit_properties hϕ hV hsep
  exact ⟨entireConnectingOrbit α ω q, hcd1, hW, hEL, hen, hpot,
    ⟨R, hR, hM_prop fun t ht ↦ hbdd t (openInterval_subset_closedInterval α ω ht)⟩, hdm, hdp⟩

/-- If `c ∈ [0, duffingThreshold V)` is a regular value of a Duffing potential `V`, the
generated entire weak solution is a bounded periodic brake orbit (`\label{R:cregular}`,
Section 4.2). -/
theorem exists_duffing_brakeOrbit_of_regularValue {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) {V : E → ℝ} (hV : ContDiff ℝ 1 V)
    (hduf : IsDuffingPotential V) {c : ℝ} (hc : c ∈ Set.Ico 0 (duffingThreshold V))
    (hreg : ∀ x : E, V x = c → gradient V x ≠ 0) :
    let VcMinus := sublevel V c ∩ Metric.ball (0 : E) (duffingMidRadius V)
    let VcPlus := sublevel V c ∩ {x : E | Metric.infDist x (duffingRegion V)ᶜ < duffingMidRadius V}
    ∃ a b : ℝ, ∃ q_c : ℝ → E, a < b ∧
      Function.Periodic q_c (2 * (b - a)) ∧
      ContDiff ℝ 1 q_c ∧
      IsW1PhiCurve ϕ q_c ∧
      IsWeakEulerLagrangeOn ϕ V ⊤ q_c (deriv q_c) ∧
      (∀ t : ℝ, energy ϕ V q_c (deriv q_c) t = -c) ∧
      (∃ R > 0, ∀ t : ℝ, ‖q_c t‖ ≤ R) ∧
      q_c a ∈ VcMinus ∧ q_c b ∈ VcPlus ∧ deriv q_c a = 0 ∧ deriv q_c b = 0 ∧
      (∀ t : ℝ, q_c (a - t) = q_c (a + t)) ∧ (∀ t : ℝ, q_c (b - t) = q_c (b + t)) := by
  intro VcMinus VcPlus
  have hsep := isSublevelSeparated_duffing_of_lt hV.continuous hduf hc
  obtain ⟨R, hR, hJ⟩ := hasBoundedMinimization_duffing_of_lt ϕ hV hduf hc
  obtain ⟨a, b, q_c, hab, hper, hcd1, hW, hEL, hen, hbdd, hqa, hqb, hda, hdb, hsymL, hsymR⟩ :=
    exists_entire_brakeOrbit_of_regularValue hϕ hV hsep hJ hreg
  exact ⟨a, b, q_c, hab, hper, hcd1, hW, hEL, hen, ⟨R, hR, hbdd⟩, hqa, hqb, hda, hdb, hsymL, hsymR⟩

end SublevelAndBoundedMinimization

/-! ### Section 4.2e: Positive and negative witnesses -/

section Witnesses

/-- Positive witness for `IsDuffingPotential`: `V x = ‖x‖² (1 - ‖x‖²)` on `ℝ^d`. -/
theorem isDuffingPotential_radial_witness (d : ℕ) :
    IsDuffingPotential (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 * (1 - ‖x‖ ^ 2)) := by
  let V : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x‖ ^ 2 * (1 - ‖x‖ ^ 2)
  have hreg : duffingRegion V = Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    ext x
    simp only [mem_duffingRegion_iff, Metric.mem_ball, dist_zero_right, V]
    refine ⟨?_, ?_⟩
    · rintro (hpos | rfl)
      · by_contra hge; push Not at hge
        have hsq : 1 ≤ ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ‖x‖) (sub_nonpos.2 hsq)]
      · norm_num
    · intro hlt
      by_cases hx : x = 0
      · exact Or.inr hx
      · have hsq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hx)
        exact Or.inl (mul_pos hsq_pos (sub_pos.2 (by nlinarith [norm_nonneg x])))
  refine isDuffingPotential_iff.2 ⟨by simp, ⟨1 / 4, by norm_num, fun x hx hx0 ↦ ?_⟩, ?_, ?_⟩
  · have hx_lt : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    exact mul_pos (sq_pos_of_pos (norm_pos_iff.2 hx0)) (sub_pos.2 (by nlinarith [norm_nonneg x]))
  · rw [hreg]; exact Metric.isBounded_ball
  · intro x hx
    rw [hreg, frontier_ball (0 : EuclideanSpace ℝ (Fin d)) one_ne_zero, Metric.mem_sphere,
      dist_zero_right] at hx
    let g : ℝ → ℝ := fun t ↦ t * (1 - t)
    have hg : HasDerivAt g (1 - 2 * ‖x‖ ^ 2) (‖x‖ ^ 2) := by
      refine ((hasDerivAt_id (‖x‖ ^ 2)).mul
        ((hasDerivAt_const (‖x‖ ^ 2) (1 : ℝ)).sub (hasDerivAt_id (‖x‖ ^ 2)))).congr_deriv ?_
      simp; ring
    have hV_fderiv :
        HasFDerivAt V (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
          ((2 * (1 - 2 * ‖x‖ ^ 2)) • x)) x := by
      refine (hg.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt).congr_fderiv ?_
      ext v
      simp [InnerProductSpace.toDual_apply_apply]
      ring
    have hgrad : gradient V x = (2 * (1 - 2 * ‖x‖ ^ 2)) • x :=
      (hasGradientAt_iff_hasFDerivAt.2 hV_fderiv).gradient
    rw [hgrad, hx, one_pow]
    norm_num
    intro hx0
    rw [hx0, norm_zero] at hx
    norm_num at hx

/-- Negative witness for `IsDuffingPotential`: `V x = ‖x‖²` on `ℝ^d` (`d ≥ 1`) fails
boundedness of `C₀`. -/
theorem not_isDuffingPotential_norm_sq (d : ℕ) [NeZero d] :
    ¬ IsDuffingPotential (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) := by
  intro h
  have huniv : duffingRegion (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) = univ := by
    ext x; simp only [mem_duffingRegion_iff, mem_univ, iff_true]
    by_cases hx : x = 0
    · exact Or.inr hx
    · exact Or.inl (sq_pos_of_pos (norm_pos_iff.2 hx))
  have hbdd : Bornology.IsBounded (univ : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [← huniv]; exact h.isBounded
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let e : EuclideanSpace ℝ (Fin d) := (|R| + 1) • EuclideanSpace.single 0 1
  have hle : ‖e‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR (mem_univ e)
  have hnorm : ‖e‖ = |R| + 1 := by
    simp [e, norm_smul, abs_of_nonneg (by positivity : 0 ≤ |R| + 1)]
  linarith [le_abs_self R]

/-- Active witness for `duffingThreshold_pos`, `isSublevelSeparated_duffing_of_lt`, and
`hasBoundedMinimization_duffing_of_lt` at `c = 0` on `ℝ^d` (`d ≥ 1`). -/
theorem hasBoundedMinimization_radial_witness (d : ℕ) [NeZero d] :
    let V : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x‖ ^ 2 * (1 - ‖x‖ ^ 2)
    0 < duffingThreshold V ∧
      IsSublevelSeparated V 0
        (sublevel V 0 ∩ Metric.ball 0 (duffingMidRadius V))
        (sublevel V 0 ∩ {x | Metric.infDist x (duffingRegion V)ᶜ < duffingMidRadius V}) ∧
      ∃ R > 0, HasBoundedMinimization (actionFun (fun s ↦ 1 + s ^ 2) V 0)
        (admissibleSet (fun s ↦ 1 + s ^ 2) V 0
          (sublevel V 0 ∩ Metric.ball 0 (duffingMidRadius V))
          (sublevel V 0 ∩ {x | Metric.infDist x (duffingRegion V)ᶜ < duffingMidRadius V})) R := by
  intro V
  have hcd : ContDiff ℝ 1 V :=
    (contDiff_norm_sq ℝ).mul (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hduf : IsDuffingPotential V := isDuffingPotential_radial_witness d
  have hpos : 0 < duffingThreshold V := duffingThreshold_pos hcd.continuous hduf
  have hc : (0 : ℝ) ∈ Set.Ico 0 (duffingThreshold V) := ⟨le_rfl, hpos⟩
  exact ⟨hpos, isSublevelSeparated_duffing_of_lt hcd.continuous hduf hc,
    hasBoundedMinimization_duffing_of_lt (fun s ↦ 1 + s ^ 2) hcd hduf hc⟩

/-- End-to-end active witness for `exists_duffing_minimalCConnection` with `ϕ(s) = 1 + s²` and
`V(x) = ‖x‖² (1 - ‖x‖²)` at `c = 0` on `ℝ^d` (`d ≥ 1`). -/
theorem exists_duffing_minimalCConnection_radial_witness (d : ℕ) [NeZero d] :
    let V : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x‖ ^ 2 * (1 - ‖x‖ ^ 2)
    ∃ α ω : EReal, ∃ q : ℝ → EuclideanSpace ℝ (Fin d),
      IsMinimalCConnection (fun s ↦ 1 + s ^ 2) V 0
        (sublevel V 0 ∩ Metric.ball 0 (duffingMidRadius V))
        (sublevel V 0 ∩ {x | Metric.infDist x (duffingRegion V)ᶜ < duffingMidRadius V})
        α ω q := by
  intro V
  have hcd : ContDiff ℝ 1 V :=
    (contDiff_norm_sq ℝ).mul (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hduf : IsDuffingPotential V := isDuffingPotential_radial_witness d
  exact exists_duffing_minimalCConnection isQuasilinearProfile_one_add_sq hcd hduf
    ⟨le_rfl, duffingThreshold_pos hcd.continuous hduf⟩

/-- Active witness: for `ϕ(s) = 1 + s²` and radial Duffing potential `V(x) = ‖x‖² (1 - ‖x‖²)` on
`ℝ^d` (`d ≥ 1`), `exists_duffing_entire_connectingOrbit` yields an entire `0`-energy weak solution
and `exists_duffing_brakeOrbit_of_regularValue` yields a periodic brake-orbit solution at the
regular level `c = 1 / 8 < 3 / 16 ≤ duffingThreshold V`. -/
theorem exists_duffing_entire_and_brake_radial_witness (d : ℕ) [NeZero d] :
    let V : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x‖ ^ 2 * (1 - ‖x‖ ^ 2)
    (∃ q₀ : ℝ → EuclideanSpace ℝ (Fin d),
      ContDiff ℝ 1 q₀ ∧ IsWeakEulerLagrangeOn (fun s ↦ 1 + s ^ 2) V ⊤ q₀ (deriv q₀) ∧
      ∀ t : ℝ, energy (fun s ↦ 1 + s ^ 2) V q₀ (deriv q₀) t = 0) ∧
    (∃ a b : ℝ, ∃ q₁ : ℝ → EuclideanSpace ℝ (Fin d), a < b ∧
      Function.Periodic q₁ (2 * (b - a)) ∧ ContDiff ℝ 1 q₁ ∧
      IsWeakEulerLagrangeOn (fun s ↦ 1 + s ^ 2) V ⊤ q₁ (deriv q₁) ∧
      ∀ t : ℝ, energy (fun s ↦ 1 + s ^ 2) V q₁ (deriv q₁) t = -(1 / 8)) := by
  intro V
  have hcd : ContDiff ℝ 1 V := (contDiff_norm_sq ℝ).mul (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hduf : IsDuffingPotential V := isDuffingPotential_radial_witness d
  have hreg_ball : duffingRegion V = Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    ext x; simp only [mem_duffingRegion_iff, Metric.mem_ball, dist_zero_right, V]
    refine ⟨?_, ?_⟩
    · rintro (hpos | rfl)
      · by_contra hge; push Not at hge
        have hsq : 1 ≤ ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ‖x‖) (sub_nonpos.2 hsq)]
      · norm_num
    · intro hlt
      by_cases hx : x = 0
      · exact Or.inr hx
      · exact Or.inl (mul_pos (sq_pos_of_pos (norm_pos_iff.2 hx))
          (sub_pos.2 (by nlinarith [norm_nonneg x])))
  have hr_eq : duffingMidRadius V = 1 / 2 := by
    rw [duffingMidRadius_def, hreg_ball]
    have he₀ : (EuclideanSpace.single (0 : Fin d) (1 : ℝ)) ∈
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ := by
      simp [Metric.mem_ball, dist_zero_right]
    have hinf1 : 1 ≤ Metric.infDist (0 : EuclideanSpace ℝ (Fin d)) (Metric.ball 0 1)ᶜ :=
      (Metric.le_infDist ⟨_, he₀⟩).2 fun y hy ↦ by
        simpa [Metric.mem_ball, dist_comm] using hy
    have hinf2 : Metric.infDist (0 : EuclideanSpace ℝ (Fin d)) (Metric.ball 0 1)ᶜ ≤ 1 :=
      (Metric.infDist_le_dist_of_mem he₀).trans_eq (by simp)
    linarith
  have hthresh : 3 / 16 ≤ duffingThreshold V := by
    rw [duffingThreshold_def]
    refine le_csInf ((duffingMidRegion_nonempty hcd.continuous hduf).image V) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [duffingMidRegion_eq hduf, hr_eq] at hx
    have hx_ball : ‖x‖ < 1 := by
      by_contra hge; push Not at hge
      have h0 : Metric.infDist x (duffingRegion V)ᶜ = 0 := Metric.infDist_zero_of_mem (by
        rw [hreg_ball, mem_compl_iff, Metric.mem_ball, dist_zero_right]
        linarith)
      linarith [hx.2]
    have hx_ge : 1 / 2 ≤ ‖x‖ := by simpa [dist_zero_right] using hx.1
    have hx_ne : x ≠ 0 := norm_pos_iff.1 (by linarith)
    have hbd_out : ‖x‖⁻¹ • x ∈ (duffingRegion V)ᶜ := by
      rw [hreg_ball, mem_compl_iff, Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg x)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hx_ne)]
      exact lt_irrefl 1
    have hinv : 1 ≤ ‖x‖⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ (norm_pos_iff.2 hx_ne)]
      linarith
    have hdist_le : Metric.infDist x (duffingRegion V)ᶜ ≤ 1 - ‖x‖ := by
      refine (Metric.infDist_le_dist_of_mem hbd_out).trans_eq ?_
      rw [dist_eq_norm, show x - ‖x‖⁻¹ • x = (-(‖x‖⁻¹ - 1)) • x by module, norm_smul,
        norm_neg, Real.norm_of_nonneg (sub_nonneg.2 hinv)]
      field_simp [norm_ne_zero_iff.2 hx_ne]
    have hnorm_eq : ‖x‖ = 1 / 2 := by linarith [hx.2, hdist_le]
    dsimp [V]; rw [hnorm_eq]; norm_num
  have hreg : ∀ x : EuclideanSpace ℝ (Fin d), V x = 1 / 8 → gradient V x ≠ 0 := by
    intro x hVx hg0
    let g : ℝ → ℝ := fun t ↦ t * (1 - t)
    have hg : HasDerivAt g (1 - 2 * ‖x‖ ^ 2) (‖x‖ ^ 2) := by
      refine ((hasDerivAt_id (‖x‖ ^ 2)).mul
        ((hasDerivAt_const (‖x‖ ^ 2) (1 : ℝ)).sub (hasDerivAt_id (‖x‖ ^ 2)))).congr_deriv ?_
      simp; ring
    have hVf : HasFDerivAt V (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        ((2 * (1 - 2 * ‖x‖ ^ 2)) • x)) x := by
      refine (hg.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt).congr_fderiv ?_
      ext v; simp [InnerProductSpace.toDual_apply_apply]; ring
    have hgrad : gradient V x = (2 * (1 - 2 * ‖x‖ ^ 2)) • x :=
      (hasGradientAt_iff_hasFDerivAt.2 hVf).gradient
    rw [hgrad] at hg0
    rcases smul_eq_zero.1 hg0 with hfac | hx0
    · have hnorm2 : ‖x‖ ^ 2 = 1 / 2 := by linarith
      dsimp [V] at hVx; rw [hnorm2] at hVx; norm_num at hVx
    · dsimp [V] at hVx; rw [hx0] at hVx; norm_num at hVx
  obtain ⟨q₀, hcd1_0, _, hEL_0, hen_0, _⟩ := exists_duffing_entire_connectingOrbit
    isQuasilinearProfile_one_add_sq hcd hduf ⟨le_rfl, duffingThreshold_pos hcd.continuous hduf⟩
  obtain ⟨a, b, q₁, hab, hper_1, hcd1_1, _, hEL_1, hen_1, _⟩ :=
    exists_duffing_brakeOrbit_of_regularValue isQuasilinearProfile_one_add_sq hcd hduf
      ⟨by norm_num, by linarith⟩ hreg
  exact ⟨⟨q₀, hcd1_0, hEL_0, fun t ↦ by simpa using hen_0 t⟩,
    ⟨a, b, q₁, hab, hper_1, hcd1_1, hEL_1, hen_1⟩⟩

end Witnesses

end Papers.arxiv_2606_22031
