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

public import PaperLib.Analysis.Sobolev.VisualBoundary
public import PaperLib.MeasureTheory.Geometric.BallHausdorffContent

/-!
# Domains, Visible Boundaries, and Content Conditions

Under standard Lean axioms, this module formalizes the foundational domain setting, visible
boundary definitions and inclusions, Hausdorff-content hypotheses, exponent-range remarks, and
unit-disk non-vacuity witnesses from Sections 1–2 of Abbas and Azzouz (`arXiv:2609.22407`).

## Main declarations

* `Papers.arxiv_2609_22407.IsDomain`, `Papers.arxiv_2609_22407.isDomain_iff`, and projection
  lemmas (`IsDomain.isOpen`, `IsDomain.isPreconnected`, `IsDomain.nonempty`, `IsDomain.ne_univ`,
  `IsDomain.frontierDist_pos`, `IsDomain.frontier_nonempty`, `IsDomain.dim_pos`,
  `IsDomain.ball_subset`, `IsDomain.mem_compl_of_mem_frontier`).
* `Papers.arxiv_2609_22407.frontierDist` and basic metric properties.
* `Papers.arxiv_2609_22407.halfOpenSegment`,
  `Papers.arxiv_2609_22407.directVisibleBoundary`,
  `Papers.arxiv_2609_22407.straightVisibleBoundary`, and
  `Papers.arxiv_2609_22407.straightVisibleBoundary_subset_visualBoundary`
  (`\label{def:visible}` and `\eqref{eq:str-in-visual}`).
* `Papers.arxiv_2609_22407.BoundaryDensityCondition`,
  `Papers.arxiv_2609_22407.VisualBoundaryContentCondition`,
  `Papers.arxiv_2609_22407.UnlocalizedVisualBoundaryContentCondition`,
  `Papers.arxiv_2609_22407.StraightVisibilityContentCondition`,
  `Papers.arxiv_2609_22407.RawVisibilityContentCondition`, comparison lemmas, and Remark 2.4
  exponent-range characterizations (`hardyExponent_lt_sub_one_of_le`,
  `exists_critical_hardyExponent_iff`, `nonpos_hardyExponent_subcritical`,
  `classical_hardyExponent_subcritical`).
* `Papers.arxiv_2609_22407.isDomain_ball`, `Papers.arxiv_2609_22407.isDomain_unitBall_two`,
  `Papers.arxiv_2609_22407.straightVisibilityContentCondition_unitBall_two`,
  `Papers.arxiv_2609_22407.rawVisibilityContentCondition_unitBall_two`,
  `Papers.arxiv_2609_22407.boundaryDensityCondition_unitBall_two`, and
  `Papers.arxiv_2609_22407.visualBoundaryContentCondition_unitBall_two`.

## Source correspondence

* `Rectifiability_straight_visible_boundary.tex`:
  `\label{sec:intro}` (`\eqref{eq:weighted-hardy}`, `\eqref{eq:density-intro}`) and
  `\label{sec:notation}` (`\label{def:visible}`, `\eqref{eq:str-in-visual}`).

## Formalization Notes

* In `\label{thm:visual-criterion}` (`Rectifiability_straight_visible_boundary.tex`, lines
  151–158), $v_x(c)\text{--}\partial\Omega$ is paraphrased via the scale-invariant cigar condition
  $\ell \le c|x - \xi|$ without restricting endpoints to a local ball $B(x, C_0 d_\Omega(x))$ (in
  Koskela–Lehrbäck 2009, Section 4, the John condition $d_\Omega(\gamma(t)) \ge c^{-1}(\ell - t)$
  automatically forces $\ell \le c d_\Omega(x)$). `VisualBoundaryContentCondition` incorporates the
  local ball $B(x, C_0 d_\Omega(x))$ ($C_0 \ge 2$), while
  `UnlocalizedVisualBoundaryContentCondition` records the literal unlocalized condition refuted in
  `Papers.arxiv_2609_22407.VisualErratum`; see `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2609_22407

/-! ### 1. Proper Euclidean Domains and Boundary Distance -/

section Domain

/-- Distance $d_\Omega(x) := \mathrm{dist}(x, \partial\Omega)$ from $x$ to the topological frontier
of $\Omega$. -/
noncomputable abbrev frontierDist {E : Type*} [PseudoMetricSpace E] (Ω : Set E) (x : E) : ℝ :=
  Metric.infDist x (frontier Ω)

/-- Definitional unfolding of `frontierDist`. -/
theorem frontierDist_def {E : Type*} [PseudoMetricSpace E] (Ω : Set E) (x : E) :
    frontierDist Ω x = Metric.infDist x (frontier Ω) := rfl

/-- Nonnegativity of `frontierDist`. -/
theorem frontierDist_nonneg {E : Type*} [PseudoMetricSpace E] (Ω : Set E) (x : E) :
    0 ≤ frontierDist Ω x :=
  Metric.infDist_nonneg

/-- `frontierDist Ω` is $1$-Lipschitz. -/
theorem lipschitzWith_frontierDist {E : Type*} [PseudoMetricSpace E] (Ω : Set E) :
    LipschitzWith 1 (frontierDist Ω) :=
  Metric.lipschitz_infDist_pt (frontier Ω)

/-- Upper bound $d_\Omega(x) \le \mathrm{dist}(x, \xi)$ for every $\xi \in \partial\Omega$. -/
theorem frontierDist_le_dist_of_mem_frontier {E : Type*} [PseudoMetricSpace E]
    {Ω : Set E} {x ξ : E} (hξ : ξ ∈ frontier Ω) :
    frontierDist Ω x ≤ dist x ξ :=
  Metric.infDist_le_dist_of_mem hξ

/-- Boundary points have zero `frontierDist`. -/
theorem frontierDist_eq_zero_of_mem_frontier {E : Type*} [PseudoMetricSpace E]
    {Ω : Set E} {ξ : E} (hξ : ξ ∈ frontier Ω) :
    frontierDist Ω ξ = 0 :=
  Metric.infDist_zero_of_mem hξ

/-- Exact boundary distance $d_{B(x_0, R)}(x) = R - \mathrm{dist}(x, x_0)$ on open balls. -/
theorem frontierDist_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {x₀ x : E} {R : ℝ} (hx : x ∈ Metric.ball x₀ R) :
    frontierDist (Metric.ball x₀ R) x = R - dist x x₀ :=
  Metric.infDist_frontier_ball hx

/-- A proper Euclidean domain $\Omega \subsetneq \mathbb{R}^n$: a nonempty, connected
(preconnected), open proper subset of $\mathbb{R}^n$. -/
def IsDomain {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen Ω ∧ IsPreconnected Ω ∧ Ω.Nonempty ∧ Ω ≠ Set.univ

/-- Definitional characterization of `IsDomain`. -/
@[simp]
theorem isDomain_iff {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsDomain Ω ↔ IsOpen Ω ∧ IsPreconnected Ω ∧ Ω.Nonempty ∧ Ω ≠ Set.univ := by
  unfold IsDomain; rfl

/-- A domain is open. -/
theorem IsDomain.isOpen {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsDomain Ω) :
    IsOpen Ω := (isDomain_iff Ω |>.mp hΩ).1

/-- A domain is preconnected. -/
theorem IsDomain.isPreconnected {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsDomain Ω) :
    IsPreconnected Ω := (isDomain_iff Ω |>.mp hΩ).2.1

/-- A domain is nonempty. -/
theorem IsDomain.nonempty {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsDomain Ω) :
    Ω.Nonempty := (isDomain_iff Ω |>.mp hΩ).2.2.1

/-- A domain is a proper subset of $\mathbb{R}^n$. -/
theorem IsDomain.ne_univ {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsDomain Ω) :
    Ω ≠ Set.univ := (isDomain_iff Ω |>.mp hΩ).2.2.2

/-- Strict positivity $d_\Omega(x) > 0$ at every point $x \in \Omega$ of a proper domain. -/
theorem IsDomain.frontierDist_pos {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsDomain Ω) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    0 < frontierDist Ω x :=
  Metric.infDist_frontier_pos hΩ.isOpen hΩ.ne_univ hx

/-- The topological frontier $\partial\Omega$ of a proper domain is nonempty. -/
theorem IsDomain.frontier_nonempty {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsDomain Ω) : (frontier Ω).Nonempty :=
  Metric.frontier_nonempty_of_proper hΩ.nonempty hΩ.ne_univ

/-- Every proper domain in $\mathbb{R}^n$ forces ambient dimension $n \ge 1$. -/
theorem IsDomain.dim_pos {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsDomain Ω) : 0 < n := by
  by_contra hn
  obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
  obtain ⟨x, hx⟩ := hΩ.nonempty
  apply hΩ.ne_univ
  ext y; obtain rfl : y = x := Subsingleton.elim y x; exact iff_of_true hx trivial

/-- Every open ball $B(x, r)$ with $x \in \Omega$ and $r \le d_\Omega(x)$ lies inside $\Omega$. -/
theorem IsDomain.ball_subset {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsDomain Ω) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω)
    {r : ℝ} (hr : r ≤ frontierDist Ω x) :
    Metric.ball x r ⊆ Ω :=
  Metric.ball_subset_of_le_infDist_frontier hΩ.isOpen hx hr

/-- Every point of $\partial\Omega$ lies outside an open domain $\Omega$. -/
theorem IsDomain.mem_compl_of_mem_frontier {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsDomain Ω) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ frontier Ω) :
    ξ ∉ Ω := (hΩ.isOpen.frontier_eq ▸ hξ).2

end Domain

/-! ### 2. Half-Open Segments and Visible Boundaries (Definition 2.1) -/

section VisibleBoundaries

/-- The half-open line segment $[x, \xi) := \{(1 - t)x + t\xi : 0 \le t < 1\}$. -/
def halfOpenSegment {n : ℕ} (x ξ : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ y = (1 - t) • x + t • ξ}

/-- Definitional characterization of membership in `halfOpenSegment`. -/
@[simp]
theorem mem_halfOpenSegment_iff {n : ℕ} {x ξ y : EuclideanSpace ℝ (Fin n)} :
    y ∈ halfOpenSegment x ξ ↔ ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ y = (1 - t) • x + t • ξ := by
  unfold halfOpenSegment; rfl

/-- The *directly visible boundary* $\partial^{\mathrm{dir}}_x\Omega := \{\xi \in \partial\Omega :
[x, \xi) \subseteq \Omega\}$. -/
def directVisibleBoundary {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {ξ ∈ frontier Ω | ∀ t : ℝ, 0 ≤ t → t < 1 → (1 - t) • x + t • ξ ∈ Ω}

/-- Definitional unfolding of `directVisibleBoundary`. -/
theorem directVisibleBoundary_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    directVisibleBoundary Ω x =
      {ξ ∈ frontier Ω | ∀ t : ℝ, 0 ≤ t → t < 1 → (1 - t) • x + t • ξ ∈ Ω} := by
  unfold directVisibleBoundary; rfl

/-- Membership characterization for `directVisibleBoundary`. -/
@[simp]
theorem mem_directVisibleBoundary_iff {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {x ξ : EuclideanSpace ℝ (Fin n)} :
    ξ ∈ directVisibleBoundary Ω x ↔
      ξ ∈ frontier Ω ∧ ∀ t : ℝ, 0 ≤ t → t < 1 → (1 - t) • x + t • ξ ∈ Ω := by
  unfold directVisibleBoundary; rfl

/-- Characterization of `directVisibleBoundary` via `halfOpenSegment`. -/
theorem mem_directVisibleBoundary_iff_halfOpenSegment {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {x ξ : EuclideanSpace ℝ (Fin n)} :
    ξ ∈ directVisibleBoundary Ω x ↔
      ξ ∈ frontier Ω ∧ halfOpenSegment x ξ ⊆ Ω := by
  rw [mem_directVisibleBoundary_iff]
  refine and_congr_right fun _ ↦ ⟨fun h y hy ↦ ?_, fun h t ht0 ht1 ↦ ?_⟩
  · rcases mem_halfOpenSegment_iff.mp hy with ⟨t, ht0, ht1, rfl⟩; exact h t ht0 ht1
  · exact h (mem_halfOpenSegment_iff.mpr ⟨t, ht0, ht1, rfl⟩)

/-- Inclusion $\partial^{\mathrm{dir}}_x\Omega \subseteq \partial\Omega$. -/
theorem directVisibleBoundary_subset_frontier {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    directVisibleBoundary Ω x ⊆ frontier Ω := fun _ h ↦ (mem_directVisibleBoundary_iff.mp h).1

/-- The *quantitatively straight visible boundary* $\partial^{\mathrm{str}}_{x,\alpha}\Omega$:
those $\xi \in \partial^{\mathrm{dir}}_x\Omega$ satisfying
$d_\Omega((1 - t)x + t\xi) \ge \alpha \min\{t, 1 - t\} |x - \xi|$ for all $t \in (0, 1)$. -/
def straightVisibleBoundary {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (α : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {ξ ∈ directVisibleBoundary Ω x |
    ∀ t : ℝ, 0 < t → t < 1 →
      α * min t (1 - t) * dist x ξ ≤ frontierDist Ω ((1 - t) • x + t • ξ)}

/-- Definitional unfolding of `straightVisibleBoundary`. -/
theorem straightVisibleBoundary_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    straightVisibleBoundary Ω x α =
      {ξ ∈ directVisibleBoundary Ω x |
        ∀ t : ℝ, 0 < t → t < 1 →
          α * min t (1 - t) * dist x ξ ≤ frontierDist Ω ((1 - t) • x + t • ξ)} := by
  unfold straightVisibleBoundary; rfl

/-- Membership characterization for `straightVisibleBoundary`. -/
@[simp]
theorem mem_straightVisibleBoundary_iff {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {x ξ : EuclideanSpace ℝ (Fin n)} {α : ℝ} :
    ξ ∈ straightVisibleBoundary Ω x α ↔
      ξ ∈ directVisibleBoundary Ω x ∧
        ∀ t : ℝ, 0 < t → t < 1 →
          α * min t (1 - t) * dist x ξ ≤ frontierDist Ω ((1 - t) • x + t • ξ) := by
  unfold straightVisibleBoundary; rfl

/-- Characterization of `straightVisibleBoundary` via `halfOpenSegment`. -/
theorem mem_straightVisibleBoundary_iff_halfOpenSegment {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {x ξ : EuclideanSpace ℝ (Fin n)} {α : ℝ} :
    ξ ∈ straightVisibleBoundary Ω x α ↔
      ξ ∈ frontier Ω ∧ halfOpenSegment x ξ ⊆ Ω ∧
        ∀ t : ℝ, 0 < t → t < 1 →
          α * min t (1 - t) * dist x ξ ≤ frontierDist Ω ((1 - t) • x + t • ξ) := by
  rw [mem_straightVisibleBoundary_iff, mem_directVisibleBoundary_iff_halfOpenSegment, and_assoc]

/-- Inclusion $\partial^{\mathrm{str}}_{x,\alpha}\Omega \subseteq \partial^{\mathrm{dir}}_x\Omega$.
-/
theorem straightVisibleBoundary_subset_directVisibleBoundary {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    straightVisibleBoundary Ω x α ⊆ directVisibleBoundary Ω x :=
  fun _ h ↦ (mem_straightVisibleBoundary_iff.mp h).1

/-- Inclusion $\partial^{\mathrm{str}}_{x,\alpha}\Omega \subseteq \partial\Omega$. -/
theorem straightVisibleBoundary_subset_frontier {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    straightVisibleBoundary Ω x α ⊆ frontier Ω :=
  (straightVisibleBoundary_subset_directVisibleBoundary Ω x α).trans
    (directVisibleBoundary_subset_frontier Ω x)

/-- Antitonicity of `straightVisibleBoundary` in the thickness parameter $\alpha_1 \le \alpha_2$.
-/
theorem straightVisibleBoundary_anti {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n))
    {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    straightVisibleBoundary Ω x α₂ ⊆ straightVisibleBoundary Ω x α₁ := by
  intro ξ hξ
  rcases mem_straightVisibleBoundary_iff.mp hξ with ⟨hdir, hthick⟩
  refine mem_straightVisibleBoundary_iff.mpr ⟨hdir, fun t ht0 ht1 ↦ ?_⟩
  have hmin_nn : 0 ≤ min t (1 - t) := le_min ht0.le (sub_nonneg.mpr ht1.le)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα hmin_nn) dist_nonneg).trans
    (hthick t ht0 ht1)

/-- Elementary inclusion $\partial^{\mathrm{str}}_{x,\alpha}\Omega \subseteq
v_x(\alpha^{-1})\text{--}\partial\Omega$ (`\eqref{eq:str-in-visual}`) for an open set
$\Omega \subseteq \mathbb{R}^n$, $x \in \Omega$, and $\alpha \in (0, 1]$. -/
theorem straightVisibleBoundary_subset_visualBoundary {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1) :
    straightVisibleBoundary Ω x α ⊆ Metric.visualBoundary Ω x α⁻¹ := by
  intro ξ hξ
  rcases mem_straightVisibleBoundary_iff.mp hξ with ⟨hdir, hξ_thick⟩
  rcases mem_directVisibleBoundary_iff.mp hdir with ⟨hξ_fr, hξ_seg⟩
  have hx_ne : x ≠ ξ := fun h ↦ by
    subst h
    exact (hΩ_open.frontier_eq ▸ hξ_fr).2 hx
  let ℓ : ℝ := dist x ξ
  have hℓ_pos : 0 < ℓ := dist_pos.mpr hx_ne
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (1 - t / ℓ) • x + (t / ℓ) • ξ
  refine Metric.mem_visualBoundary_iff.mpr ⟨hξ_fr, ℓ, γ, hℓ_pos.le, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [HasUnitSpeedOn, hasConstantSpeedOnWith_iff_ordered]
    intro a ha b hb hab
    have h_iso : ∀ s ∈ Icc (0 : ℝ) ℓ, ∀ t ∈ Icc (0 : ℝ) ℓ,
        edist (γ s) (γ t) = edist s t := fun s _ t _ ↦ by
      rw [edist_dist, edist_dist, dist_eq_norm, Real.dist_eq]
      have hsub : γ s - γ t = ((s - t) / ℓ) • (ξ - x) := by
        dsimp [γ]
        module
      rw [hsub, norm_smul, norm_div, Real.norm_of_nonneg hℓ_pos.le]
      simp_rw [← dist_eq_norm]
      rw [dist_comm ξ x, show ℓ = dist x ξ from rfl, div_mul_cancel₀ _ hℓ_pos.ne', Real.dist_eq]
    have h_lip : LipschitzOnWith 1 γ (Icc 0 ℓ ∩ Icc a b) := by
      intro s hs t ht
      rw [ENNReal.coe_one, one_mul]
      exact (h_iso s hs.1 t ht.1).le
    refine le_antisymm ?_ ?_
    · have hid := monotoneOn_id.eVariationOn_eq (s := Icc 0 ℓ ∩ Icc a b)
        ⟨ha, le_rfl, hab⟩ ⟨hb, hab, le_rfl⟩
      rw [inter_assoc, inter_self] at hid
      have hcomp := h_lip.comp_eVariationOn_le (mapsTo_id (Icc 0 ℓ ∩ Icc a b))
      simp only [Function.comp_def, id_eq, ENNReal.coe_one, one_mul] at hcomp
      simpa using hcomp.trans hid.le
    · have hed := eVariationOn.edist_le γ (s := Icc 0 ℓ ∩ Icc a b)
        ⟨ha, le_rfl, hab⟩ ⟨hb, hab, le_rfl⟩
      rw [h_iso a ha b hb, edist_dist, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
        at hed
      simpa using hed
  · simp [γ]
  · simp [γ, div_self hℓ_pos.ne']
  · intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · simp [γ, div_self hℓ_pos.ne']
    · exact mem_insert_of_mem ξ (hξ_seg (t / ℓ) (div_nonneg ht.1 hℓ_pos.le)
        ((div_lt_one hℓ_pos).mpr ht_lt))
  · have h1 : (1 : ℝ) ≤ α⁻¹ := (one_le_inv₀ hα_pos).mpr hα_le
    simpa [ℓ] using mul_le_mul_of_nonneg_right h1 hℓ_pos.le
  · intro t ht
    have hs0 : 0 < t / ℓ := div_pos ht.1 hℓ_pos
    have hs1 : t / ℓ < 1 := (div_lt_one hℓ_pos).mpr ht.2
    have hthick := hξ_thick (t / ℓ) hs0 hs1
    have hsub : 1 - t / ℓ = (ℓ - t) / ℓ := by field_simp [hℓ_pos.ne']
    have hdiv_min : min (t / ℓ) ((ℓ - t) / ℓ) = min t (ℓ - t) / ℓ :=
      min_div_div_right hℓ_pos.le t (ℓ - t)
    have hmin : min (t / ℓ) (1 - t / ℓ) * ℓ = min t (ℓ - t) := by
      rw [hsub, hdiv_min, div_mul_cancel₀ _ hℓ_pos.ne']
    have hcoeff : (α⁻¹)⁻¹ * min t (ℓ - t) = α * min (t / ℓ) (1 - t / ℓ) * dist x ξ := by
      rw [inv_inv, mul_assoc, hmin]
    change (α⁻¹)⁻¹ * min t (ℓ - t) ≤ frontierDist Ω ((1 - t / ℓ) • x + (t / ℓ) • ξ)
    rw [hcoeff]
    exact hthick

/-- Domain specialization of `\eqref{eq:str-in-visual}`. -/
theorem straightVisibleBoundary_subset_visualBoundary_of_isDomain {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsDomain Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    straightVisibleBoundary Ω x α ⊆ Metric.visualBoundary Ω x α⁻¹ :=
  straightVisibleBoundary_subset_visualBoundary hΩ.isOpen hx hα₀ hα₁

end VisibleBoundaries

/-! ### 3. Hausdorff-Content Conditions and Exponent Thresholds -/

section Criteria

/-- Local $\lambda$-Hausdorff content lower bound on $\partial\Omega \cap B(x, C_0 d_\Omega(x))$
with constant $c_0 > 0$ and radius factor $C_0 \ge 2$. The case $C_0 = 2$ is Lehrbäck's boundary
density hypothesis. -/
def BoundaryDensityCondition {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (s c₀ C₀ : ℝ) : Prop :=
  0 < c₀ ∧ 2 ≤ C₀ ∧
    ∀ x ∈ Ω,
      ENNReal.ofReal (c₀ * frontierDist Ω x ^ s) ≤
        ballHausdorffContent s (frontier Ω ∩ Metric.ball x (C₀ * frontierDist Ω x))

/-- Definitional characterization of `BoundaryDensityCondition`. -/
@[simp]
theorem boundaryDensityCondition_iff {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (s c₀ C₀ : ℝ) :
    BoundaryDensityCondition Ω s c₀ C₀ ↔
      0 < c₀ ∧ 2 ≤ C₀ ∧
        ∀ x ∈ Ω,
          ENNReal.ofReal (c₀ * frontierDist Ω x ^ s) ≤
            ballHausdorffContent s (frontier Ω ∩ Metric.ball x (C₀ * frontierDist Ω x)) := by
  unfold BoundaryDensityCondition; rfl

/-- Localized Koskela–Lehrbäck visual boundary $\lambda$-Hausdorff content condition with cigar
parameter $c \ge 1$, radius factor $C_0 \ge 2$, and constant $C > 0$:
$\mathcal{H}^\lambda_{\infty,\mathrm{ball}}(v_x(c)\text{--}\partial\Omega \cap
B(x, C_0 d_\Omega(x))) \ge C d_\Omega(x)^\lambda$ for every $x \in \Omega$. -/
def VisualBoundaryContentCondition {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (c s C C₀ : ℝ) : Prop :=
  1 ≤ c ∧ 2 ≤ C₀ ∧ 0 < C ∧
    ∀ x ∈ Ω,
      ENNReal.ofReal (C * frontierDist Ω x ^ s) ≤
        ballHausdorffContent s
          (Metric.visualBoundary Ω x c ∩ Metric.ball x (C₀ * frontierDist Ω x))

/-- Definitional characterization of `VisualBoundaryContentCondition`. -/
@[simp]
theorem visualBoundaryContentCondition_iff {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (c s C C₀ : ℝ) :
    VisualBoundaryContentCondition Ω c s C C₀ ↔
      1 ≤ c ∧ 2 ≤ C₀ ∧ 0 < C ∧
        ∀ x ∈ Ω,
          ENNReal.ofReal (C * frontierDist Ω x ^ s) ≤
            ballHausdorffContent s
              (Metric.visualBoundary Ω x c ∩ Metric.ball x (C₀ * frontierDist Ω x)) := by
  unfold VisualBoundaryContentCondition; rfl

/-- Literal unlocalized visual boundary $\lambda$-Hausdorff content condition
$\mathcal{H}^\lambda_{\infty,\mathrm{ball}}(v_x(c)\text{--}\partial\Omega) \ge
C d_\Omega(x)^\lambda$ as written in `\label{thm:visual-criterion}` without local ball
restriction. -/
def UnlocalizedVisualBoundaryContentCondition {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (c s C : ℝ) : Prop :=
  1 ≤ c ∧ 0 < C ∧
    ∀ x ∈ Ω,
      ENNReal.ofReal (C * frontierDist Ω x ^ s) ≤
        ballHausdorffContent s (Metric.visualBoundary Ω x c)

/-- Definitional characterization of `UnlocalizedVisualBoundaryContentCondition`. -/
@[simp]
theorem unlocalizedVisualBoundaryContentCondition_iff {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (c s C : ℝ) :
    UnlocalizedVisualBoundaryContentCondition Ω c s C ↔
      1 ≤ c ∧ 0 < C ∧
        ∀ x ∈ Ω,
          ENNReal.ofReal (C * frontierDist Ω x ^ s) ≤
            ballHausdorffContent s (Metric.visualBoundary Ω x c) := by
  unfold UnlocalizedVisualBoundaryContentCondition; rfl

/-- The localized visual boundary content condition implies the unlocalized condition. -/
theorem unlocalizedVisualBoundaryContentCondition_of_localized {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {c s C C₀ : ℝ}
    (hloc : VisualBoundaryContentCondition Ω c s C C₀) :
    UnlocalizedVisualBoundaryContentCondition Ω c s C := by
  rcases visualBoundaryContentCondition_iff Ω c s C C₀ |>.mp hloc with ⟨hc, _, hC, hbound⟩
  refine unlocalizedVisualBoundaryContentCondition_iff Ω c s C |>.mpr ⟨hc, hC, fun x hx ↦ ?_⟩
  exact (hbound x hx).trans (ballHausdorffContent_mono s Set.inter_subset_left)

/-- Segment-based visibility content condition (`\eqref{eq:str-hypothesis}`):
$\alpha \in (0, 1]$, $c_0 > 0$, $C_0 \ge 2$, and
$\mathcal{H}^\lambda_{\infty,\mathrm{ball}}(\partial^{\mathrm{str}}_{x,\alpha}\Omega \cap
B(x, C_0 d_\Omega(x))) \ge c_0 d_\Omega(x)^\lambda$ for every $x \in \Omega$. -/
def StraightVisibilityContentCondition {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (α s c₀ C₀ : ℝ) : Prop :=
  0 < α ∧ α ≤ 1 ∧ 0 < c₀ ∧ 2 ≤ C₀ ∧
    ∀ x ∈ Ω,
      ENNReal.ofReal (c₀ * frontierDist Ω x ^ s) ≤
        ballHausdorffContent s
          (straightVisibleBoundary Ω x α ∩ Metric.ball x (C₀ * frontierDist Ω x))

/-- Definitional characterization of `StraightVisibilityContentCondition`. -/
@[simp]
theorem straightVisibilityContentCondition_iff {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (α s c₀ C₀ : ℝ) :
    StraightVisibilityContentCondition Ω α s c₀ C₀ ↔
      0 < α ∧ α ≤ 1 ∧ 0 < c₀ ∧ 2 ≤ C₀ ∧
        ∀ x ∈ Ω,
          ENNReal.ofReal (c₀ * frontierDist Ω x ^ s) ≤
            ballHausdorffContent s
              (straightVisibleBoundary Ω x α ∩ Metric.ball x (C₀ * frontierDist Ω x)) := by
  unfold StraightVisibilityContentCondition; rfl

/-- Raw straight visibility content condition (`\eqref{eq:raw-hypothesis}`):
$c_0 > 0$, $C_0 \ge 2$, and
$\mathcal{H}^\lambda_{\infty,\mathrm{ball}}(\partial^{\mathrm{dir}}_x\Omega \cap
B(x, C_0 d_\Omega(x))) \ge c_0 d_\Omega(x)^\lambda$ for every $x \in \Omega$. -/
def RawVisibilityContentCondition {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (s c₀ C₀ : ℝ) : Prop :=
  0 < c₀ ∧ 2 ≤ C₀ ∧
    ∀ x ∈ Ω,
      ENNReal.ofReal (c₀ * frontierDist Ω x ^ s) ≤
        ballHausdorffContent s
          (directVisibleBoundary Ω x ∩ Metric.ball x (C₀ * frontierDist Ω x))

/-- Definitional characterization of `RawVisibilityContentCondition`. -/
@[simp]
theorem rawVisibilityContentCondition_iff {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (s c₀ C₀ : ℝ) :
    RawVisibilityContentCondition Ω s c₀ C₀ ↔
      0 < c₀ ∧ 2 ≤ C₀ ∧
        ∀ x ∈ Ω,
          ENNReal.ofReal (c₀ * frontierDist Ω x ^ s) ≤
            ballHausdorffContent s
              (directVisibleBoundary Ω x ∩ Metric.ball x (C₀ * frontierDist Ω x)) := by
  unfold RawVisibilityContentCondition; rfl

/-- Quantitatively straight visibility content implies raw straight visibility content. -/
theorem rawVisibilityContentCondition_of_straightVisibility {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {α s c₀ C₀ : ℝ}
    (hstr : StraightVisibilityContentCondition Ω α s c₀ C₀) :
    RawVisibilityContentCondition Ω s c₀ C₀ := by
  rcases straightVisibilityContentCondition_iff Ω α s c₀ C₀ |>.mp hstr with
    ⟨_, _, hc₀, hC₀, hbound⟩
  refine rawVisibilityContentCondition_iff Ω s c₀ C₀ |>.mpr ⟨hc₀, hC₀, fun x hx ↦ ?_⟩
  refine (hbound x hx).trans (ballHausdorffContent_mono s (Set.inter_subset_inter_left _ ?_))
  exact straightVisibleBoundary_subset_directVisibleBoundary Ω x α

/-- Raw straight visibility content implies the boundary density content condition. -/
theorem boundaryDensityCondition_of_rawVisibility {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {s c₀ C₀ : ℝ}
    (hraw : RawVisibilityContentCondition Ω s c₀ C₀) :
    BoundaryDensityCondition Ω s c₀ C₀ := by
  rcases rawVisibilityContentCondition_iff Ω s c₀ C₀ |>.mp hraw with ⟨hc₀, hC₀, hbound⟩
  refine boundaryDensityCondition_iff Ω s c₀ C₀ |>.mpr ⟨hc₀, hC₀, fun x hx ↦ ?_⟩
  refine (hbound x hx).trans (ballHausdorffContent_mono s (Set.inter_subset_inter_left _ ?_))
  exact directVisibleBoundary_subset_frontier Ω x

/-- Quantitatively straight visibility content implies the boundary density content condition. -/
theorem boundaryDensityCondition_of_straightVisibility {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {α s c₀ C₀ : ℝ}
    (hstr : StraightVisibilityContentCondition Ω α s c₀ C₀) :
    BoundaryDensityCondition Ω s c₀ C₀ :=
  boundaryDensityCondition_of_rawVisibility
    (rawVisibilityContentCondition_of_straightVisibility hstr)

/-- On any proper domain $\Omega$, the segment-based visibility content condition with thickness
$\alpha \in (0, 1]$ and radius factor $C_0 \ge 2$ implies the localized Koskela–Lehrbäck visual
boundary content condition with parameter $\alpha^{-1}$ and radius factor $C_0$. -/
theorem visualBoundaryContentCondition_of_straightVisibility {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsDomain Ω) {α s c₀ C₀ : ℝ}
    (hstr : StraightVisibilityContentCondition Ω α s c₀ C₀) :
    VisualBoundaryContentCondition Ω α⁻¹ s c₀ C₀ := by
  rcases straightVisibilityContentCondition_iff Ω α s c₀ C₀ |>.mp hstr with
    ⟨hα₀, hα₁, hc₀, hC₀, hbound⟩
  refine visualBoundaryContentCondition_iff Ω α⁻¹ s c₀ C₀ |>.mpr
    ⟨(one_le_inv₀ hα₀).mpr hα₁, hC₀, hc₀, fun x hx ↦ (hbound x hx).trans ?_⟩
  refine ballHausdorffContent_mono s (Set.inter_subset_inter_left _ ?_)
  exact straightVisibleBoundary_subset_visualBoundary_of_isDomain hΩ hx hα₀ hα₁

/-- Remark 2.4: the restriction $\lambda \le n - 1$ forces every
admissible Hardy exponent $\beta < p - n + \lambda$ to satisfy $\beta < p - 1$. -/
theorem hardyExponent_lt_sub_one_of_le {n : ℕ} {p s β : ℝ}
    (hs : s ≤ (n : ℝ) - 1) (hβ : β < p - (n : ℝ) + s) :
    β < p - 1 := by
  linarith

/-- Remark 2.4: the Hardy exponent range
$\{\beta : \beta < p - n + \lambda\}$ reaches the critical regime $\beta \ge p - 1$ if and only if
$\lambda > n - 1$. -/
theorem exists_critical_hardyExponent_iff {n : ℕ} (p s : ℝ) :
    (∃ β : ℝ, p - 1 ≤ β ∧ β < p - (n : ℝ) + s) ↔ (n : ℝ) - 1 < s :=
  ⟨fun ⟨_, h1, h2⟩ ↦ by linarith, fun hs ↦ ⟨p - 1, le_rfl, by linarith⟩⟩

/-- Remark 2.4: for $1 < p$ and $n \ge 1$, every exponent
$\beta \le 0$ satisfies $\beta < p - 1$ and lies in $\{\beta : \beta < p - n + \lambda\}$ at
$\lambda = n - 1 \ge 0$. -/
theorem nonpos_hardyExponent_subcritical {n : ℕ} (hn : 0 < n) {p β : ℝ}
    (hp : 1 < p) (hβ : β ≤ 0) :
    β < p - 1 ∧ 0 ≤ (n : ℝ) - 1 ∧ β < p - (n : ℝ) + ((n : ℝ) - 1) := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Remark 2.4: for $1 < p$ and $n \ge 1$, the classical unweighted
Hardy exponent $\beta = 0$ satisfies $\beta < p - 1$ and lies in
$\{\beta : \beta < p - n + \lambda\}$ at $\lambda = n - 1 \ge 0$. -/
theorem classical_hardyExponent_subcritical {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p) :
    (0 : ℝ) < p - 1 ∧ 0 ≤ (n : ℝ) - 1 ∧ (0 : ℝ) < p - (n : ℝ) + ((n : ℝ) - 1) :=
  nonpos_hardyExponent_subcritical hn hp le_rfl

end Criteria

/-! ### 4. Intended-Domain Non-Vacuity on Euclidean Balls -/

section NonVacuity

/-- Every open Euclidean ball $B(x_0, R)$ ($R > 0$) in $\mathbb{R}^{k+1}$ is a proper domain. -/
theorem isDomain_ball {k : ℕ} (x₀ : EuclideanSpace ℝ (Fin (k + 1))) {R : ℝ} (hR : 0 < R) :
    IsDomain (Metric.ball x₀ R) := by
  rw [isDomain_iff]
  refine ⟨Metric.isOpen_ball, (convex_ball x₀ R).isPreconnected, Metric.nonempty_ball.mpr hR, ?_⟩
  intro huniv
  let e : EuclideanSpace ℝ (Fin (k + 1)) := EuclideanSpace.single ⟨0, Nat.succ_pos k⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  have hy : x₀ + R • e ∈ Metric.ball x₀ R := huniv ▸ trivial
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le,
    he, mul_one] at hy
  exact lt_irrefl R hy

/-- The open unit disk $B(0, 1) \subset \mathbb{R}^2$ is a proper Euclidean domain. -/
theorem isDomain_unitBall_two :
    IsDomain (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  isDomain_ball 0 one_pos

private theorem unit_orth_frame_two (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ u v : EuclideanSpace ℝ (Fin 2),
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫_ℝ = 0 ∧ x = ‖x‖ • u := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let u : EuclideanSpace ℝ (Fin 2) := if x = 0 then e₀ else ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    by_cases hx : x = 0
    · simp [u, hx, e₀]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      simp only [u, hx, ↓reduceIte, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)]
      exact inv_mul_cancel₀ hx_pos.ne'
  have hxu : x = ‖x‖ • u := by
    by_cases hx : x = 0
    · simp [hx]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      simp only [u, hx, ↓reduceIte, smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq u
    rw [hu, one_pow, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  let v : EuclideanSpace ℝ (Fin 2) := (-(u 1)) • e₀ + (u 0) • e₁
  have hv0 : v 0 = -(u 1) := by simp [v, e₀, e₁]
  have hv1 : v 1 = u 0 := by simp [v, e₀, e₁]
  have hv : ‖v‖ = 1 := by
    have hv_sq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hv0, hv1]
      simp only [Real.norm_eq_abs, sq_abs]
      linarith
    nlinarith [norm_nonneg v]
  have huv : ⟪u, v⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, hv0, hv1]
    simp only [star_trivial]
    ring
  exact ⟨u, v, hu, hv, huv, hxu⟩

/-- The planar unit disk $B(0, 1) \subset \mathbb{R}^2$ satisfies the segment-based visibility
content condition at the critical exponent $\lambda = n - 1 = 1$ with $\alpha = 1/2$, $c_0 = 1/2$,
and $C_0 = 2$. -/
theorem straightVisibilityContentCondition_unitBall_two :
    StraightVisibilityContentCondition
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (1 / 2) 1 (1 / 2) 2 := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  rw [straightVisibilityContentCondition_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, le_rfl, fun x hx ↦ ?_⟩
  let d : ℝ := frontierDist Ω x
  have hd_eq : d = 1 - ‖x‖ := by
    simpa [d, Ω, dist_zero_right] using frontierDist_ball hx
  have hx_lt : ‖x‖ < 1 := by simpa [Ω, dist_zero_right] using Metric.mem_ball.mp hx
  have hd_pos : 0 < d := by linarith
  have hd_le : d ≤ 1 := by linarith [norm_nonneg x]
  obtain ⟨u, v, hu, hv, huv, hxu⟩ := unit_orth_frame_two x
  let π : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
    fun z ↦ EuclideanSpace.single 0 ⟪z, v⟫_ℝ
  have hπ_lip : LipschitzWith 1 π := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro z₁ z₂
    have hsub : π z₁ - π z₂ = EuclideanSpace.single 0 ⟪z₁ - z₂, v⟫_ℝ := by
      ext i
      fin_cases i
      simp [π, inner_sub_left]
    have hnorm_single :
        ‖EuclideanSpace.single (0 : Fin 1) ⟪z₁ - z₂, v⟫_ℝ‖ = |⟪z₁ - z₂, v⟫_ℝ| := by
      simp
    rw [dist_eq_norm, hsub, hnorm_single, NNReal.coe_one, one_mul, dist_eq_norm]
    simpa [hv] using abs_real_inner_le_norm (z₁ - z₂) v
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    straightVisibleBoundary Ω x (1 / 2) ∩ Metric.ball x (2 * d)
  have hcov : Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (d / 2) ⊆ π '' S := by
    intro y hy
    have hy_norm : ‖y‖ < d / 2 := by
      simpa [dist_zero_right] using Metric.mem_ball.mp hy
    let s : ℝ := y 0
    have hy_eq : y = EuclideanSpace.single 0 s := by
      ext i
      fin_cases i
      rfl
    have hs_abs : |s| < d / 2 := by
      have hyn : ‖y‖ = |s| := by
        nth_rw 1 [hy_eq]
        simp
      rwa [hyn] at hy_norm
    have hs_sq : s ^ 2 < d / 4 := by
      rcases abs_lt.mp hs_abs with ⟨hs_neg, hs_pos⟩
      have h1 : s ^ 2 < (d / 2) ^ 2 := sq_lt_sq' hs_neg hs_pos
      nlinarith
    let c : ℝ := Real.sqrt (1 - s ^ 2)
    have hc_sq : c ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by linarith)
    have hc_le1 : c ≤ 1 := Real.sqrt_le_one.mpr (by linarith [sq_nonneg s])
    have h1s_le_c : 1 - s ^ 2 ≤ c := Real.le_sqrt_of_sq_le (by nlinarith)
    let ξ : EuclideanSpace ℝ (Fin 2) := c • u + s • v
    have hvu : ⟪v, u⟫_ℝ = 0 := by rw [real_inner_comm, huv]
    have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    have hvv : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
    have hξ_norm : ‖ξ‖ = 1 := by
      have hξ_sq : ‖ξ‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        dsimp [ξ]
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          conj_trivial, huu, hvv, huv, hvu]
        nlinarith [hc_sq]
      nlinarith [norm_nonneg ξ]
    have hξ_fr : ξ ∈ frontier Ω := by
      rw [frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm]
      exact hξ_norm
    have hπ_ξ : π ξ = y := by
      ext i
      fin_cases i
      simp [π, ξ, inner_add_left, inner_smul_left, huv, hv, s]
    have hdist_xξ : dist x ξ < 2 * d := by
      have hsub : x - ξ = (‖x‖ - c) • u + (-s) • v := by
        nth_rw 1 [hxu]
        dsimp [ξ]
        module
      rw [dist_eq_norm, hsub]
      have htri : ‖(‖x‖ - c) • u + (-s) • v‖ ≤ ‖(‖x‖ - c) • u‖ + ‖(-s) • v‖ :=
        norm_add_le _ _
      rw [norm_smul, norm_smul, hu, hv, mul_one, mul_one, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_neg] at htri
      have hxc_abs : |‖x‖ - c| ≤ d + (1 - c) := by
        have h_eq : ‖x‖ - c = (1 - c) - d := by linarith
        rw [h_eq]
        exact (abs_sub (1 - c) d).trans_eq (by
          rw [abs_of_nonneg (by linarith), abs_of_pos hd_pos, add_comm])
      linarith
    have hξ_ball : ξ ∈ Metric.ball x (2 * d) := by
      rw [Metric.mem_ball, dist_comm]
      exact hdist_xξ
    have hξ_str : ξ ∈ straightVisibleBoundary Ω x (1 / 2) := by
      rw [mem_straightVisibleBoundary_iff, mem_directVisibleBoundary_iff]
      have hnorm_seg : ∀ t : ℝ, 0 ≤ t → t < 1 →
          ‖(1 - t) • x + t • ξ‖ ≤ 1 - (1 - t) * d := by
        intro t ht0 ht1
        have h1 : ‖(1 - t) • x + t • ξ‖ ≤ ‖(1 - t) • x‖ + ‖t • ξ‖ := norm_add_le _ _
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1.le),
          Real.norm_of_nonneg ht0, hξ_norm, mul_one] at h1
        nlinarith
      refine ⟨⟨hξ_fr, fun t ht0 ht1 ↦ ?_⟩, fun t ht0 ht1 ↦ ?_⟩
      · have hz_lt : ‖(1 - t) • x + t • ξ‖ < 1 := by
          have h := hnorm_seg t ht0 ht1
          nlinarith
        simpa [Ω, dist_zero_right] using hz_lt
      · let z : EuclideanSpace ℝ (Fin 2) := (1 - t) • x + t • ξ
        have hz_mem : z ∈ Ω := by
          have h := hnorm_seg t ht0.le ht1
          have hz_lt : ‖z‖ < 1 := by nlinarith
          simpa [Ω, dist_zero_right] using hz_lt
        have hfd_z : frontierDist Ω z = 1 - ‖z‖ := by
          simpa [Ω, dist_zero_right] using frontierDist_ball hz_mem
        have hmin_le : min t (1 - t) ≤ 1 - t := min_le_right t (1 - t)
        have h1 : (1 / 2 : ℝ) * min t (1 - t) * dist x ξ ≤
            (1 / 2 : ℝ) * (1 - t) * dist x ξ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmin_le (by norm_num)) dist_nonneg
        have h2 : (1 / 2 : ℝ) * (1 - t) * dist x ξ ≤ (1 - t) * d := by nlinarith
        have h3 : (1 - t) * d ≤ frontierDist Ω z := by
          have h := hnorm_seg t ht0.le ht1
          linarith
        exact h1.trans (h2.trans h3)
    exact ⟨ξ, ⟨hξ_str, hξ_ball⟩, hπ_ξ⟩
  have hrpow : ENNReal.ofReal ((d / 2) ^ (1 : ℕ)) ≤
      ballHausdorffContent 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (d / 2)) := by
    simpa using rpow_le_ballHausdorffContent_ball (m := 1) 0 (half_pos hd_pos)
  have hmono : ballHausdorffContent 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (d / 2)) ≤
      ballHausdorffContent 1 (π '' S) :=
    ballHausdorffContent_mono 1 hcov
  have hscale : ballHausdorffContent 1 (π '' S) ≤
      ((1 : ℝ≥0) : ℝ≥0∞) ^ (1 : ℝ) * ballHausdorffContent 1 S :=
    lipschitzWith_ballHausdorffContent_image_le hπ_lip zero_le_one S
  have hlhs : ENNReal.ofReal ((1 / 2 : ℝ) * d ^ (1 : ℝ)) =
      ENNReal.ofReal ((d / 2) ^ (1 : ℕ)) := by
    simp [Real.rpow_one, div_eq_mul_inv, mul_comm]
  have hrhs : ((1 : ℝ≥0) : ℝ≥0∞) ^ (1 : ℝ) * ballHausdorffContent 1 S =
      ballHausdorffContent 1 S := by
    simp
  exact hlhs.trans_le (hrpow.trans (hmono.trans (hscale.trans_eq hrhs)))

/-- The planar unit disk $B(0, 1) \subset \mathbb{R}^2$ satisfies the raw straight visibility
content condition at the critical exponent $\lambda = n - 1 = 1$. -/
theorem rawVisibilityContentCondition_unitBall_two :
    RawVisibilityContentCondition
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) 1 (1 / 2) 2 :=
  rawVisibilityContentCondition_of_straightVisibility
    straightVisibilityContentCondition_unitBall_two

/-- The planar unit disk $B(0, 1) \subset \mathbb{R}^2$ satisfies Lehrbäck's boundary density
condition at the critical exponent $\lambda = n - 1 = 1$ with constant $c_0 = 1/2$. -/
theorem boundaryDensityCondition_unitBall_two :
    BoundaryDensityCondition (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) 1 (1 / 2) 2 :=
  boundaryDensityCondition_of_straightVisibility
    straightVisibilityContentCondition_unitBall_two

/-- The planar unit disk $B(0, 1) \subset \mathbb{R}^2$ satisfies the localized Koskela–Lehrbäck
visual boundary content condition at $\lambda = n - 1 = 1$ with $c = 2$, $C = 1/2$, $C_0 = 2$. -/
theorem visualBoundaryContentCondition_unitBall_two :
    VisualBoundaryContentCondition
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) 2 1 (1 / 2) 2 := by
  simpa using visualBoundaryContentCondition_of_straightVisibility
    isDomain_unitBall_two straightVisibilityContentCondition_unitBall_two

end NonVacuity

end Papers.arxiv_2609_22407
