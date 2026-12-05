module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Studt, Georg Schildbach, "Provably Safe
   Decentralized Contingency MPC under State-Only Information and Limited Sensing for Nonlinear
   Multi-agent Systems", arXiv:2608.30874, https://arxiv.org/abs/2608.30874. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.Normed.Module.Convex

import Mathlib.Topology.Order.Compact

/-!
# Euclidean Ball Clearance and Canonical Pairwise Separating Halfspaces

This file formalizes the Euclidean ball geometry and the canonical antisymmetric pairwise
separating halfspace construction on $\mathbb{R}^{n_p}$ used in the decentralized contingency MPC
framework of Studt and Schildbach (`arXiv:2608.30874`).

In position space $\mathbb{R}^{n_p}$ (`EuclideanSpace ℝ (Fin n_p)`), agent bodies and state-induced
safe-set outer representations are modeled by closed Euclidean balls and nonempty compact convex
sets. Whenever two generated safe sets $\mathcal{G}_1, \mathcal{G}_2 \subseteq \mathbb{R}^{n_p}$
are disjoint, Hilbert projection of the origin onto the nonempty closed convex Minkowski difference
$\mathcal{G}_2 - \mathcal{G}_1$ selects a canonical minimum-norm displacement vector, whose unit
normalization defines the separating direction $n_{12}$ from $\mathcal{G}_1$ towards
$\mathcal{G}_2$. Placing the separating threshold midway between the extreme inner-product
projections $\alpha_1$ and $\alpha_2$ yields open convex halfspaces
$\mathcal{H}_{12}^{\mathrm{new}}$ and $\mathcal{H}_{21}^{\mathrm{new}}$ that strictly contain
$\mathcal{G}_1$ and $\mathcal{G}_2$ respectively, satisfy exact antisymmetry under swapping the two
sets, and are mutually disjoint.

## Main declarations

- `Papers.arxiv_2608_30874.disjoint_closedBall_iff`: two closed balls of nonnegative radii $r_1$
  and $r_2$ in a real normed space are disjoint iff $r_1 + r_2 < \mathrm{dist}(p_1, p_2)$.
- `Papers.arxiv_2608_30874.disjoint_closedBall_iff_norm_sub_gt`: specialization of closed-ball
  disjointness on `EuclideanSpace ℝ (Fin n_p)` in terms of `‖p₁ - p₂‖`.
- `Papers.arxiv_2608_30874.closedBall_subset_closedBall`,
  `Papers.arxiv_2608_30874.closedBall_subset_closedBall_iff`: triangle-inequality containment
  $\mathbb{B}(c_1, r_1) \subseteq \mathbb{B}(c_2, r_2)$ and exact equivalence with
  $\mathrm{dist}(c_1, c_2) + r_1 \le r_2$ for $r_1 \ge 0$ in nontrivial real normed spaces.
- `Papers.arxiv_2608_30874.minNormDisplacement`: canonical minimum-norm vector in the Minkowski
  difference $\mathcal{G}_2 - \mathcal{G}_1$ obtained via Hilbert projection onto complete convex
  sets (defaulting to $0$ outside the nonempty complete convex domain).
- `Papers.arxiv_2608_30874.separatingUnitNormal`: unit separating normal direction $n_{12}$ from
  $\mathcal{G}_1$ towards $\mathcal{G}_2$.
- `Papers.arxiv_2608_30874.sepMaxProj`, `Papers.arxiv_2608_30874.sepMinProj`,
  `Papers.arxiv_2608_30874.sepThreshold`: extreme projections $\alpha_1, \alpha_2$ and midpoint
  threshold $b_{12} = (\alpha_1 + \alpha_2) / 2$.
- `Papers.arxiv_2608_30874.newSeparator`: open separating halfspace
  $\mathcal{H}_{12}^{\mathrm{new}} = \{p \mid \langle n_{12}, p \rangle < b_{12}\}$.
- `Papers.arxiv_2608_30874.minNormDisplacement_swap`,
  `Papers.arxiv_2608_30874.separatingUnitNormal_swap`,
  `Papers.arxiv_2608_30874.sepMaxProj_swap`, `Papers.arxiv_2608_30874.sepMinProj_swap`,
  `Papers.arxiv_2608_30874.sepThreshold_swap`: exact antisymmetry of the separator geometry under
  exchanging $(\mathcal{G}_1, \mathcal{G}_2)$ with $(\mathcal{G}_2, \mathcal{G}_1)$.
- `Papers.arxiv_2608_30874.subset_newSeparator_left`,
  `Papers.arxiv_2608_30874.subset_newSeparator_right`,
  `Papers.arxiv_2608_30874.disjoint_newSeparator`: safe-set containment and mutual disjointness of
  the local pairwise separating halfspaces.
- `Papers.arxiv_2608_30874.minNormDisplacement_closedBall`,
  `Papers.arxiv_2608_30874.separatingUnitNormal_closedBall`: benchmark evaluation showing that for
  disjoint closed Euclidean balls $\mathbb{B}(c_1, R_1)$ and $\mathbb{B}(c_2, R_2)$, the canonical
  separating unit normal equals $\|c_2 - c_1\|^{-1} (c_2 - c_1)$.

## Source correspondence

- `root.tex`, Section II.A (Euclidean ball $\mathbb{B}(c, R)$ and
  physical agent body $\mathbb{B}(p_i(t), r_i)$) and Section II.C (body containment and pairwise
  safe-set disjointness).
- `root.tex`, Section IV, lines 581–615 (pairwise separating unit
  direction $n_{ij}(t)$, extreme projections $\alpha_i(t)$ and $\alpha_j(t)$, midpoint boundary
  $b_{ij}(t)$, and open separating halfspace $\mathcal{H}_{ij}^{\mathrm{new}}(t)$).
-/

public section

open Set Metric
open scoped Pointwise

namespace Papers.arxiv_2608_30874

/-! ### Euclidean Closed-Ball Collision Clearance -/

/-- Two closed balls of nonnegative radii `r₁` and `r₂` in a real normed vector space are disjoint
if and only if the distance between their centers strictly exceeds `r₁ + r₂`. -/
theorem disjoint_closedBall_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p₁ p₂ : E} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    Disjoint (Metric.closedBall p₁ r₁) (Metric.closedBall p₂ r₂) ↔ r₁ + r₂ < dist p₁ p₂ := by
  rw [Set.disjoint_left]
  constructor
  · intro hdisj
    by_contra hle
    push Not at hle
    have hr_nonneg : 0 ≤ r₁ + r₂ := add_nonneg hr₁ hr₂
    rcases hr_nonneg.eq_or_lt with hr0 | hr_pos
    · have hr₁0 : r₁ = 0 := by linarith
      have hd0 : dist p₁ p₂ ≤ 0 := by linarith
      have hp : p₁ = p₂ := dist_le_zero.mp hd0
      have hp₁ : p₁ ∈ Metric.closedBall p₁ r₁ := Metric.mem_closedBall_self hr₁
      have hp₂ : p₁ ∈ Metric.closedBall p₂ r₂ := by
        rw [hp]
        exact Metric.mem_closedBall_self hr₂
      exact hdisj hp₁ hp₂
    · let a : ℝ := r₂ / (r₁ + r₂)
      let b : ℝ := r₁ / (r₁ + r₂)
      let q : E := a • p₁ + b • p₂
      have ha_nonneg : 0 ≤ a := div_nonneg hr₂ hr_pos.le
      have hb_nonneg : 0 ≤ b := div_nonneg hr₁ hr_pos.le
      have hab : a + b = 1 := by
        dsimp [a, b]
        rw [← add_div, add_comm r₂ r₁, div_self hr_pos.ne']
      have hq₁ : q - p₁ = b • (p₂ - p₁) := by
        dsimp [q]
        calc
          a • p₁ + b • p₂ - p₁ = (a + b - 1) • p₁ + b • (p₂ - p₁) := by module
          _ = b • (p₂ - p₁) := by rw [hab, sub_self, zero_smul, zero_add]
      have hq₂ : q - p₂ = a • (p₁ - p₂) := by
        dsimp [q]
        calc
          a • p₁ + b • p₂ - p₂ = a • (p₁ - p₂) + (a + b - 1) • p₂ := by module
          _ = a • (p₁ - p₂) := by rw [hab, sub_self, zero_smul, add_zero]
      have hmem₁ : q ∈ Metric.closedBall p₁ r₁ := by
        rw [Metric.mem_closedBall, dist_eq_norm, hq₁, norm_smul, Real.norm_of_nonneg hb_nonneg,
          ← dist_eq_norm, dist_comm]
        calc
          b * dist p₁ p₂ ≤ b * (r₁ + r₂) := mul_le_mul_of_nonneg_left hle hb_nonneg
          _ = r₁ := div_mul_cancel₀ r₁ hr_pos.ne'
      have hmem₂ : q ∈ Metric.closedBall p₂ r₂ := by
        rw [Metric.mem_closedBall, dist_eq_norm, hq₂, norm_smul, Real.norm_of_nonneg ha_nonneg,
          ← dist_eq_norm]
        calc
          a * dist p₁ p₂ ≤ a * (r₁ + r₂) := mul_le_mul_of_nonneg_left hle ha_nonneg
          _ = r₂ := div_mul_cancel₀ r₂ hr_pos.ne'
      exact hdisj hmem₁ hmem₂
  · intro hlt q hq₁ hq₂
    rw [Metric.mem_closedBall] at hq₁ hq₂
    have htri : dist p₁ p₂ ≤ dist p₁ q + dist q p₂ := dist_triangle p₁ q p₂
    rw [dist_comm q p₁] at hq₁
    linarith

/-- Specialization of closed-ball disjointness to `EuclideanSpace ℝ (Fin n_p)` in norm-difference
form `r₁ + r₂ < ‖p₁ - p₂‖`. -/
theorem disjoint_closedBall_iff_norm_sub_gt {n_p : ℕ}
    {p₁ p₂ : EuclideanSpace ℝ (Fin n_p)} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    Disjoint (Metric.closedBall p₁ r₁) (Metric.closedBall p₂ r₂) ↔ r₁ + r₂ < ‖p₁ - p₂‖ := by
  rw [disjoint_closedBall_iff hr₁ hr₂, dist_eq_norm]

/-- Triangle-inequality inclusion of closed balls: if `dist c₁ c₂ + r₁ ≤ r₂`, then
`Metric.closedBall c₁ r₁ ⊆ Metric.closedBall c₂ r₂`. -/
theorem closedBall_subset_closedBall {E : Type*} [PseudoMetricSpace E]
    {c₁ c₂ : E} {r₁ r₂ : ℝ} (h : dist c₁ c₂ + r₁ ≤ r₂) :
    Metric.closedBall c₁ r₁ ⊆ Metric.closedBall c₂ r₂ := by
  intro p hp
  rw [Metric.mem_closedBall] at hp ⊢
  calc
    dist p c₂ ≤ dist p c₁ + dist c₁ c₂ := dist_triangle p c₁ c₂
    _ ≤ r₁ + dist c₁ c₂ := by gcongr
    _ = dist c₁ c₂ + r₁ := add_comm r₁ (dist c₁ c₂)
    _ ≤ r₂ := h

/-- Exact characterization of closed-ball containment in a nontrivial real normed space: for
`0 ≤ r₁`, `Metric.closedBall c₁ r₁ ⊆ Metric.closedBall c₂ r₂` holds if and only if
`dist c₁ c₂ + r₁ ≤ r₂`. -/
theorem closedBall_subset_closedBall_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {c₁ c₂ : E} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) :
    Metric.closedBall c₁ r₁ ⊆ Metric.closedBall c₂ r₂ ↔ dist c₁ c₂ + r₁ ≤ r₂ := by
  refine ⟨fun hsub => ?_, closedBall_subset_closedBall⟩
  by_cases hcc : c₁ = c₂
  · subst hcc
    obtain ⟨p, hp⟩ := (NormedSpace.sphere_nonempty (x := c₁) (r := r₁)).mpr hr₁
    have hp₂ : p ∈ Metric.closedBall c₁ r₂ := hsub (Metric.sphere_subset_closedBall hp)
    rw [Metric.mem_sphere] at hp
    rw [Metric.mem_closedBall, hp] at hp₂
    simpa only [dist_self, zero_add] using hp₂
  · have hd_pos : 0 < ‖c₁ - c₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hcc)
    let u : E := ‖c₁ - c₂‖⁻¹ • (c₁ - c₂)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), inv_mul_cancel₀ hd_pos.ne']
    let p : E := c₁ + r₁ • u
    have hp₁ : p ∈ Metric.closedBall c₁ r₁ := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr₁, hu_norm, mul_one]
    have hp₂ : p ∈ Metric.closedBall c₂ r₂ := hsub hp₁
    rw [Metric.mem_closedBall, dist_eq_norm] at hp₂
    have hp_vec : p - c₂ = (‖c₁ - c₂‖ + r₁) • u := by
      have hc_u : c₁ - c₂ = ‖c₁ - c₂‖ • u := by
        dsimp [u]
        rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
      calc
        c₁ + r₁ • u - c₂ = (c₁ - c₂) + r₁ • u := by abel
        _ = ‖c₁ - c₂‖ • u + r₁ • u := by nth_rw 1 [hc_u]
        _ = (‖c₁ - c₂‖ + r₁) • u := (add_smul ‖c₁ - c₂‖ r₁ u).symm
    have hnonneg : 0 ≤ ‖c₁ - c₂‖ + r₁ := by linarith
    rw [hp_vec, norm_smul, Real.norm_of_nonneg hnonneg, hu_norm, mul_one, ← dist_eq_norm] at hp₂
    exact hp₂

/-! ### Canonical Antisymmetric Pairwise Separator on Euclidean Space -/

/-- Variational characterization and uniqueness of the minimum-norm element in a convex subset of
a real inner product space: `v ∈ K` minimizes `‖0 - w‖` over `w ∈ K` if and only if
`0 ≤ inner ℝ v (w - v)` for all `w ∈ K`. -/
private lemma norm_zero_sub_eq_iInf_iff_inner_nonneg {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {K : Set F} (hconv : Convex ℝ K)
    {v : F} (hv : v ∈ K) :
    (‖(0 : F) - v‖ = ⨅ w : K, ‖(0 : F) - w‖) ↔ ∀ w ∈ K, 0 ≤ inner ℝ v (w - v) := by
  rw [norm_eq_iInf_iff_real_inner_le_zero hconv hv]
  refine forall₂_congr fun w _ => ?_
  rw [zero_sub, inner_neg_left]
  constructor <;> intro h <;> linarith

/-- Uniqueness of the minimum-norm vector in a convex subset of a real inner product space. -/
private lemma eq_of_norm_zero_sub_eq_iInf {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {K : Set F} (hconv : Convex ℝ K)
    {v₁ v₂ : F} (hv₁ : v₁ ∈ K) (hv₂ : v₂ ∈ K)
    (h₁ : ‖(0 : F) - v₁‖ = ⨅ w : K, ‖(0 : F) - w‖)
    (h₂ : ‖(0 : F) - v₂‖ = ⨅ w : K, ‖(0 : F) - w‖) :
    v₁ = v₂ := by
  have hi₁ := (norm_zero_sub_eq_iInf_iff_inner_nonneg hconv hv₁).mp h₁ v₂ hv₂
  have hi₂ := (norm_zero_sub_eq_iInf_iff_inner_nonneg hconv hv₂).mp h₂ v₁ hv₁
  have hsub : inner ℝ (v₁ - v₂) (v₁ - v₂) ≤ 0 := by
    have h₁₂ : inner ℝ v₁ (v₁ - v₂) = -inner ℝ v₁ (v₂ - v₁) := by
      rw [← neg_sub v₂ v₁, inner_neg_right]
    have hcalc :
        inner ℝ (v₁ - v₂) (v₁ - v₂) = -inner ℝ v₁ (v₂ - v₁) - inner ℝ v₂ (v₁ - v₂) := by
      rw [inner_sub_left, h₁₂]
    linarith
  have hle : ‖v₁ - v₂‖ ^ 2 ≤ 0 := by
    rwa [real_inner_self_eq_norm_sq] at hsub
  have hnorm0 : ‖v₁ - v₂‖ = 0 := by
    nlinarith [norm_nonneg (v₁ - v₂)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Canonical minimum-norm displacement vector from `G₁` to `G₂`, defined as the unique
minimum-norm element of the Minkowski difference `G₂ - G₁` when `G₂ - G₁` is nonempty, complete,
and convex, and `0` otherwise. -/
noncomputable def minNormDisplacement {n_p : ℕ}
    (G₁ G₂ : Set (EuclideanSpace ℝ (Fin n_p))) : EuclideanSpace ℝ (Fin n_p) := by
  classical
  exact if h : (G₂ - G₁).Nonempty ∧ IsComplete (G₂ - G₁) ∧ Convex ℝ (G₂ - G₁) then
    (exists_norm_eq_iInf_of_complete_convex h.1 h.2.1 h.2.2 0).choose
  else 0

/-- Definitional unfolding of `minNormDisplacement`. -/
theorem minNormDisplacement_def {n_p : ℕ}
    (G₁ G₂ : Set (EuclideanSpace ℝ (Fin n_p))) :
    minNormDisplacement G₁ G₂ =
      by
        classical
        exact if h : (G₂ - G₁).Nonempty ∧ IsComplete (G₂ - G₁) ∧ Convex ℝ (G₂ - G₁) then
          (exists_norm_eq_iInf_of_complete_convex h.1 h.2.1 h.2.2 0).choose
        else 0 := by
  rfl

/-- Canonical unit normal direction `n₁₂` separating `G₁` from `G₂`, obtained by normalizing
`minNormDisplacement G₁ G₂`. -/
noncomputable def separatingUnitNormal {n_p : ℕ}
    (G₁ G₂ : Set (EuclideanSpace ℝ (Fin n_p))) : EuclideanSpace ℝ (Fin n_p) :=
  ‖minNormDisplacement G₁ G₂‖⁻¹ • minNormDisplacement G₁ G₂

/-- Definitional unfolding of `separatingUnitNormal`. -/
theorem separatingUnitNormal_def {n_p : ℕ}
    (G₁ G₂ : Set (EuclideanSpace ℝ (Fin n_p))) :
    separatingUnitNormal G₁ G₂ = ‖minNormDisplacement G₁ G₂‖⁻¹ • minNormDisplacement G₁ G₂ := by
  rfl

/-- Maximum projection `α₁ = sup_{p ∈ G₁} ⟪n₁₂, p⟫` of `G₁` along `separatingUnitNormal G₁ G₂`. -/
noncomputable def sepMaxProj {n_p : ℕ}
    (G₁ G₂ : Set (EuclideanSpace ℝ (Fin n_p))) : ℝ :=
  sSup ((fun p ↦ inner ℝ (separatingUnitNormal G₁ G₂) p) '' G₁)

/-- Definitional unfolding of `sepMaxProj`. -/
theorem sepMaxProj_def {n_p : ℕ}
    (G₁ G₂ : Set (EuclideanSpace ℝ (Fin n_p))) :
    sepMaxProj G₁ G₂ = sSup ((fun p ↦ inner ℝ (separatingUnitNormal G₁ G₂) p) '' G₁) := by
  rfl

/-- Minimum projection `α₂ = inf_{p ∈ G₂} ⟪n₁₂, p⟫` of `G₂` along `separatingUnitNormal G₁ G₂`. -/
noncomputable def sepMinProj {n_p : ℕ}
    (G₁ G₂ : Set (EuclideanSpace ℝ (Fin n_p))) : ℝ :=
  sInf ((fun p ↦ inner ℝ (separatingUnitNormal G₁ G₂) p) '' G₂)

/-- Definitional unfolding of `sepMinProj`. -/
theorem sepMinProj_def {n_p : ℕ}
    (G₁ G₂ : Set (EuclideanSpace ℝ (Fin n_p))) :
    sepMinProj G₁ G₂ = sInf ((fun p ↦ inner ℝ (separatingUnitNormal G₁ G₂) p) '' G₂) := by
  rfl

/-- Midpoint separating threshold `b₁₂ = (α₁ + α₂) / 2` between `sepMaxProj` and `sepMinProj`. -/
noncomputable def sepThreshold {n_p : ℕ}
    (G₁ G₂ : Set (EuclideanSpace ℝ (Fin n_p))) : ℝ :=
  (sepMaxProj G₁ G₂ + sepMinProj G₁ G₂) / 2

/-- Definitional unfolding of `sepThreshold`. -/
theorem sepThreshold_def {n_p : ℕ}
    (G₁ G₂ : Set (EuclideanSpace ℝ (Fin n_p))) :
    sepThreshold G₁ G₂ = (sepMaxProj G₁ G₂ + sepMinProj G₁ G₂) / 2 := by
  rfl

/-- Open separating halfspace `{p | ⟪n₁₂, p⟫ < b₁₂}` associated with `(G₁, G₂)`. -/
def newSeparator {n_p : ℕ}
    (G₁ G₂ : Set (EuclideanSpace ℝ (Fin n_p))) : Set (EuclideanSpace ℝ (Fin n_p)) :=
  {p | inner ℝ (separatingUnitNormal G₁ G₂) p < sepThreshold G₁ G₂}

/-- Definitional unfolding of `newSeparator`. -/
theorem newSeparator_def {n_p : ℕ}
    (G₁ G₂ : Set (EuclideanSpace ℝ (Fin n_p))) :
    newSeparator G₁ G₂ = {p | inner ℝ (separatingUnitNormal G₁ G₂) p < sepThreshold G₁ G₂} := by
  rfl

/-- Membership in `newSeparator G₁ G₂` holds if and only if the inner product with
`separatingUnitNormal G₁ G₂` is strictly below `sepThreshold G₁ G₂`. -/
@[simp, grind =]
theorem mem_newSeparator_iff {n_p : ℕ}
    {G₁ G₂ : Set (EuclideanSpace ℝ (Fin n_p))} {p : EuclideanSpace ℝ (Fin n_p)} :
    p ∈ newSeparator G₁ G₂ ↔ inner ℝ (separatingUnitNormal G₁ G₂) p < sepThreshold G₁ G₂ := by
  rfl

/-! ### Core Theorems for Disjoint Nonempty Compact Convex Sets -/

/-- Auxiliary bundle showing that if `G₁` and `G₂` are nonempty compact convex subsets of
`EuclideanSpace ℝ (Fin n_p)`, then `G₂ - G₁` is nonempty, complete, and convex. -/
private lemma sub_nonempty_isComplete_convex {n_p : ℕ}
    {G₁ G₂ : Set (EuclideanSpace ℝ (Fin n_p))}
    (hG₁_ne : G₁.Nonempty) (hG₁_comp : IsCompact G₁) (hG₁_conv : Convex ℝ G₁)
    (hG₂_ne : G₂.Nonempty) (hG₂_comp : IsCompact G₂) (hG₂_conv : Convex ℝ G₂) :
    (G₂ - G₁).Nonempty ∧ IsComplete (G₂ - G₁) ∧ Convex ℝ (G₂ - G₁) := by
  refine ⟨hG₂_ne.sub hG₁_ne, ?_, hG₂_conv.sub hG₁_conv⟩
  have hcomp : IsCompact (G₂ - G₁) := by
    have himg :
        (fun x : EuclideanSpace ℝ (Fin n_p) × EuclideanSpace ℝ (Fin n_p) ↦ x.1 - x.2) ''
          (G₂ ×ˢ G₁) = G₂ - G₁ := by
      ext z
      simp [Set.mem_sub]
    rw [← himg]
    exact (hG₂_comp.prod hG₁_comp).image (continuous_fst.sub continuous_snd)
  exact hcomp.isComplete

/-- Characterization of `minNormDisplacement G₁ G₂` when `G₂ - G₁` is nonempty, complete, and
convex: a vector `v ∈ G₂ - G₁` equals `minNormDisplacement G₁ G₂` if and only if
`0 ≤ inner ℝ v (w - v)` for all `w ∈ G₂ - G₁`. -/
private lemma minNormDisplacement_eq_iff_inner_nonneg {n_p : ℕ}
    {G₁ G₂ : Set (EuclideanSpace ℝ (Fin n_p))}
    (h : (G₂ - G₁).Nonempty ∧ IsComplete (G₂ - G₁) ∧ Convex ℝ (G₂ - G₁))
    {v : EuclideanSpace ℝ (Fin n_p)} (hv : v ∈ G₂ - G₁) :
    minNormDisplacement G₁ G₂ = v ↔ ∀ w ∈ G₂ - G₁, 0 ≤ inner ℝ v (w - v) := by
  have hdef :
      minNormDisplacement G₁ G₂ =
        (exists_norm_eq_iInf_of_complete_convex h.1 h.2.1 h.2.2 0).choose := by
    unfold minNormDisplacement
    split_ifs
    rfl
  have hspec := (exists_norm_eq_iInf_of_complete_convex h.1 h.2.1 h.2.2 0).choose_spec
  rw [hdef]
  constructor
  · rintro rfl
    exact (norm_zero_sub_eq_iInf_iff_inner_nonneg h.2.2 hspec.1).mp hspec.2
  · intro hinner
    have hv_min :
        ‖(0 : EuclideanSpace ℝ (Fin n_p)) - v‖ =
          ⨅ w : (G₂ - G₁ : Set (EuclideanSpace ℝ (Fin n_p))),
            ‖(0 : EuclideanSpace ℝ (Fin n_p)) - w‖ :=
      (norm_zero_sub_eq_iInf_iff_inner_nonneg h.2.2 hv).mpr hinner
    exact eq_of_norm_zero_sub_eq_iInf h.2.2 hspec.1 hv hspec.2 hv_min

/-- Variational inequality satisfied by `minNormDisplacement G₁ G₂` on nonempty compact convex
sets: `0 ≤ inner ℝ (minNormDisplacement G₁ G₂) (w - minNormDisplacement G₁ G₂)` for every
`w ∈ G₂ - G₁`. -/
private lemma inner_minNormDisplacement_sub_nonneg {n_p : ℕ}
    {G₁ G₂ : Set (EuclideanSpace ℝ (Fin n_p))}
    (hG₁_ne : G₁.Nonempty) (hG₁_comp : IsCompact G₁) (hG₁_conv : Convex ℝ G₁)
    (hG₂_ne : G₂.Nonempty) (hG₂_comp : IsCompact G₂) (hG₂_conv : Convex ℝ G₂) :
    minNormDisplacement G₁ G₂ ∈ G₂ - G₁ ∧
      ∀ w ∈ G₂ - G₁,
        0 ≤ inner ℝ (minNormDisplacement G₁ G₂) (w - minNormDisplacement G₁ G₂) := by
  have h := sub_nonempty_isComplete_convex hG₁_ne hG₁_comp hG₁_conv hG₂_ne hG₂_comp hG₂_conv
  have hdef :
      minNormDisplacement G₁ G₂ =
        (exists_norm_eq_iInf_of_complete_convex h.1 h.2.1 h.2.2 0).choose := by
    unfold minNormDisplacement
    split_ifs
    rfl
  have hspec := (exists_norm_eq_iInf_of_complete_convex h.1 h.2.1 h.2.2 0).choose_spec
  rw [hdef]
  exact ⟨hspec.1, (norm_zero_sub_eq_iInf_iff_inner_nonneg h.2.2 hspec.1).mp hspec.2⟩

/-- For nonempty compact convex sets `G₁` and `G₂`, `minNormDisplacement G₁ G₂` belongs to the
Minkowski difference `G₂ - G₁`. -/
theorem minNormDisplacement_mem_sub {n_p : ℕ}
    {G₁ G₂ : Set (EuclideanSpace ℝ (Fin n_p))}
    (hG₁_ne : G₁.Nonempty) (hG₁_comp : IsCompact G₁) (hG₁_conv : Convex ℝ G₁)
    (hG₂_ne : G₂.Nonempty) (hG₂_comp : IsCompact G₂) (hG₂_conv : Convex ℝ G₂) :
    minNormDisplacement G₁ G₂ ∈ G₂ - G₁ :=
  (inner_minNormDisplacement_sub_nonneg hG₁_ne hG₁_comp hG₁_conv hG₂_ne hG₂_comp hG₂_conv).1

/-- Swapping nonempty compact convex sets `G₁` and `G₂` negates `minNormDisplacement`. -/
theorem minNormDisplacement_swap {n_p : ℕ}
    {G₁ G₂ : Set (EuclideanSpace ℝ (Fin n_p))}
    (hG₁_ne : G₁.Nonempty) (hG₁_comp : IsCompact G₁) (hG₁_conv : Convex ℝ G₁)
    (hG₂_ne : G₂.Nonempty) (hG₂_comp : IsCompact G₂) (hG₂_conv : Convex ℝ G₂) :
    minNormDisplacement G₂ G₁ = -minNormDisplacement G₁ G₂ := by
  have h₂₁ := sub_nonempty_isComplete_convex hG₂_ne hG₂_comp hG₂_conv hG₁_ne hG₁_comp hG₁_conv
  obtain ⟨hv_mem, hv_var⟩ :=
    inner_minNormDisplacement_sub_nonneg hG₁_ne hG₁_comp hG₁_conv hG₂_ne hG₂_comp hG₂_conv
  have hneg_mem : -minNormDisplacement G₁ G₂ ∈ G₁ - G₂ := by
    rcases hv_mem with ⟨q, hq, p, hp, hqp⟩
    refine ⟨p, hp, q, hq, ?_⟩
    rw [← hqp, neg_sub]
  rw [minNormDisplacement_eq_iff_inner_nonneg h₂₁ hneg_mem]
  intro w hw
  have hw_neg : -w ∈ G₂ - G₁ := by
    rcases hw with ⟨p, hp, q, hq, hpq⟩
    refine ⟨q, hq, p, hp, ?_⟩
    rw [← hpq, neg_sub]
  have hstep := hv_var (-w) hw_neg
  have heq :
      inner ℝ (-minNormDisplacement G₁ G₂) (w - -minNormDisplacement G₁ G₂) =
        inner ℝ (minNormDisplacement G₁ G₂) (-w - minNormDisplacement G₁ G₂) := by
    have hvec : -(w - -minNormDisplacement G₁ G₂) = -w - minNormDisplacement G₁ G₂ := by abel
    rw [inner_neg_left, ← inner_neg_right, hvec]
  linarith

/-- Swapping nonempty compact convex sets `G₁` and `G₂` negates `separatingUnitNormal`. -/
theorem separatingUnitNormal_swap {n_p : ℕ}
    {G₁ G₂ : Set (EuclideanSpace ℝ (Fin n_p))}
    (hG₁_ne : G₁.Nonempty) (hG₁_comp : IsCompact G₁) (hG₁_conv : Convex ℝ G₁)
    (hG₂_ne : G₂.Nonempty) (hG₂_comp : IsCompact G₂) (hG₂_conv : Convex ℝ G₂) :
    separatingUnitNormal G₂ G₁ = -separatingUnitNormal G₁ G₂ := by
  rw [separatingUnitNormal_def, separatingUnitNormal_def,
    minNormDisplacement_swap hG₁_ne hG₁_comp hG₁_conv hG₂_ne hG₂_comp hG₂_conv,
    norm_neg, smul_neg]

/-- When nonempty compact convex sets `G₁` and `G₂` are disjoint, their canonical minimum-norm
displacement is nonzero. -/
theorem minNormDisplacement_ne_zero {n_p : ℕ}
    {G₁ G₂ : Set (EuclideanSpace ℝ (Fin n_p))}
    (hG₁_ne : G₁.Nonempty) (hG₁_comp : IsCompact G₁) (hG₁_conv : Convex ℝ G₁)
    (hG₂_ne : G₂.Nonempty) (hG₂_comp : IsCompact G₂) (hG₂_conv : Convex ℝ G₂)
    (hDisj : Disjoint G₁ G₂) :
    minNormDisplacement G₁ G₂ ≠ 0 := by
  intro hzero
  have hmem := minNormDisplacement_mem_sub hG₁_ne hG₁_comp hG₁_conv hG₂_ne hG₂_comp hG₂_conv
  rw [hzero] at hmem
  rcases hmem with ⟨q, hq, p, hp, hqp⟩
  have hpq : p = q := by
    exact (sub_eq_zero.mp hqp).symm
  exact Set.disjoint_left.mp hDisj hp (hpq ▸ hq)

/-- When nonempty compact convex sets `G₁` and `G₂` are disjoint, `minNormDisplacement G₁ G₂` has
strictly positive Euclidean norm. -/
theorem norm_minNormDisplacement_pos {n_p : ℕ}
    {G₁ G₂ : Set (EuclideanSpace ℝ (Fin n_p))}
    (hG₁_ne : G₁.Nonempty) (hG₁_comp : IsCompact G₁) (hG₁_conv : Convex ℝ G₁)
    (hG₂_ne : G₂.Nonempty) (hG₂_comp : IsCompact G₂) (hG₂_conv : Convex ℝ G₂)
    (hDisj : Disjoint G₁ G₂) :
    0 < ‖minNormDisplacement G₁ G₂‖ :=
  norm_pos_iff.mpr
    (minNormDisplacement_ne_zero hG₁_ne hG₁_comp hG₁_conv hG₂_ne hG₂_comp hG₂_conv hDisj)

/-- For disjoint nonempty compact convex sets `G₁` and `G₂`, `separatingUnitNormal G₁ G₂` has unit
Euclidean norm. -/
theorem norm_separatingUnitNormal {n_p : ℕ}
    {G₁ G₂ : Set (EuclideanSpace ℝ (Fin n_p))}
    (hG₁_ne : G₁.Nonempty) (hG₁_comp : IsCompact G₁) (hG₁_conv : Convex ℝ G₁)
    (hG₂_ne : G₂.Nonempty) (hG₂_comp : IsCompact G₂) (hG₂_conv : Convex ℝ G₂)
    (hDisj : Disjoint G₁ G₂) :
    ‖separatingUnitNormal G₁ G₂‖ = 1 := by
  have hpos :=
    norm_minNormDisplacement_pos hG₁_ne hG₁_comp hG₁_conv hG₂_ne hG₂_comp hG₂_conv hDisj
  rw [separatingUnitNormal_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne']

/-- Quantitative separation margin: for disjoint nonempty compact convex sets `G₁` and `G₂`,
every `p ∈ G₁` and `q ∈ G₂` satisfy
`⟪separatingUnitNormal G₁ G₂, p⟫ + ‖minNormDisplacement G₁ G₂‖ ≤ ⟪separatingUnitNormal G₁ G₂, q⟫`.
-/
theorem inner_separatingUnitNormal_add_norm_le {n_p : ℕ}
    {G₁ G₂ : Set (EuclideanSpace ℝ (Fin n_p))}
    (hG₁_ne : G₁.Nonempty) (hG₁_comp : IsCompact G₁) (hG₁_conv : Convex ℝ G₁)
    (hG₂_ne : G₂.Nonempty) (hG₂_comp : IsCompact G₂) (hG₂_conv : Convex ℝ G₂)
    (hDisj : Disjoint G₁ G₂)
    {p q : EuclideanSpace ℝ (Fin n_p)} (hp : p ∈ G₁) (hq : q ∈ G₂) :
    inner ℝ (separatingUnitNormal G₁ G₂) p + ‖minNormDisplacement G₁ G₂‖ ≤
      inner ℝ (separatingUnitNormal G₁ G₂) q := by
  let v := minNormDisplacement G₁ G₂
  have hv_pos : 0 < ‖v‖ :=
    norm_minNormDisplacement_pos hG₁_ne hG₁_comp hG₁_conv hG₂_ne hG₂_comp hG₂_conv hDisj
  have hvar :=
    (inner_minNormDisplacement_sub_nonneg
      hG₁_ne hG₁_comp hG₁_conv hG₂_ne hG₂_comp hG₂_conv).2 (q - p) (Set.sub_mem_sub hq hp)
  change 0 ≤ inner ℝ v (q - p - v) at hvar
  rw [inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq] at hvar
  have hle_v : inner ℝ v p + ‖v‖ ^ 2 ≤ inner ℝ v q := by linarith
  have hmul := mul_le_mul_of_nonneg_left hle_v (inv_nonneg.mpr hv_pos.le)
  have hnorm_cancel : ‖v‖⁻¹ * (inner ℝ v p + ‖v‖ ^ 2) = ‖v‖⁻¹ * inner ℝ v p + ‖v‖ := by
    rw [mul_add, sq, ← mul_assoc, inv_mul_cancel₀ hv_pos.ne', one_mul]
  rw [hnorm_cancel] at hmul
  simpa only [separatingUnitNormal_def, v, inner_smul_left, RCLike.conj_to_real] using hmul

/-- Attainment of the maximum projection `sepMaxProj G₁ G₂` on a nonempty compact set `G₁`. -/
theorem exists_mem_inner_eq_sepMaxProj {n_p : ℕ}
    {G₁ G₂ : Set (EuclideanSpace ℝ (Fin n_p))}
    (hG₁_ne : G₁.Nonempty) (hG₁_comp : IsCompact G₁) :
    ∃ p ∈ G₁, inner ℝ (separatingUnitNormal G₁ G₂) p = sepMaxProj G₁ G₂ := by
  have hcont : ContinuousOn (fun p ↦ inner ℝ (separatingUnitNormal G₁ G₂) p) G₁ :=
    (continuous_const.inner continuous_id).continuousOn
  obtain ⟨p, hp, heq⟩ := hG₁_comp.exists_sSup_image_eq hG₁_ne hcont
  exact ⟨p, hp, heq.symm⟩

/-- Attainment of the minimum projection `sepMinProj G₁ G₂` on a nonempty compact set `G₂`. -/
theorem exists_mem_inner_eq_sepMinProj {n_p : ℕ}
    {G₁ G₂ : Set (EuclideanSpace ℝ (Fin n_p))}
    (hG₂_ne : G₂.Nonempty) (hG₂_comp : IsCompact G₂) :
    ∃ q ∈ G₂, inner ℝ (separatingUnitNormal G₁ G₂) q = sepMinProj G₁ G₂ := by
  have hcont : ContinuousOn (fun p ↦ inner ℝ (separatingUnitNormal G₁ G₂) p) G₂ :=
    (continuous_const.inner continuous_id).continuousOn
  obtain ⟨q, hq, heq⟩ := hG₂_comp.exists_sInf_image_eq hG₂_ne hcont
  exact ⟨q, hq, heq.symm⟩

/-- Every point `p ∈ G₁` of a compact set `G₁` has projection at most `sepMaxProj G₁ G₂`. -/
theorem inner_le_sepMaxProj {n_p : ℕ}
    {G₁ G₂ : Set (EuclideanSpace ℝ (Fin n_p))}
    (hG₁_comp : IsCompact G₁) {p : EuclideanSpace ℝ (Fin n_p)} (hp : p ∈ G₁) :
    inner ℝ (separatingUnitNormal G₁ G₂) p ≤ sepMaxProj G₁ G₂ := by
  have hcont : ContinuousOn (fun x ↦ inner ℝ (separatingUnitNormal G₁ G₂) x) G₁ :=
    (continuous_const.inner continuous_id).continuousOn
  exact le_csSup (hG₁_comp.bddAbove_image hcont) (Set.mem_image_of_mem _ hp)

/-- Every point `q ∈ G₂` of a compact set `G₂` has projection at least `sepMinProj G₁ G₂`. -/
theorem sepMinProj_le_inner {n_p : ℕ}
    {G₁ G₂ : Set (EuclideanSpace ℝ (Fin n_p))}
    (hG₂_comp : IsCompact G₂) {q : EuclideanSpace ℝ (Fin n_p)} (hq : q ∈ G₂) :
    sepMinProj G₁ G₂ ≤ inner ℝ (separatingUnitNormal G₁ G₂) q := by
  have hcont : ContinuousOn (fun x ↦ inner ℝ (separatingUnitNormal G₁ G₂) x) G₂ :=
    (continuous_const.inner continuous_id).continuousOn
  exact csInf_le (hG₂_comp.bddBelow_image hcont) (Set.mem_image_of_mem _ hq)

/-- Strict projection gap between disjoint nonempty compact convex sets:
`sepMaxProj G₁ G₂ < sepMinProj G₁ G₂`. -/
theorem sepMaxProj_lt_sepMinProj {n_p : ℕ}
    {G₁ G₂ : Set (EuclideanSpace ℝ (Fin n_p))}
    (hG₁_ne : G₁.Nonempty) (hG₁_comp : IsCompact G₁) (hG₁_conv : Convex ℝ G₁)
    (hG₂_ne : G₂.Nonempty) (hG₂_comp : IsCompact G₂) (hG₂_conv : Convex ℝ G₂)
    (hDisj : Disjoint G₁ G₂) :
    sepMaxProj G₁ G₂ < sepMinProj G₁ G₂ := by
  obtain ⟨p, hp, hp_eq⟩ := exists_mem_inner_eq_sepMaxProj (G₂ := G₂) hG₁_ne hG₁_comp
  obtain ⟨q, hq, hq_eq⟩ := exists_mem_inner_eq_sepMinProj (G₁ := G₁) hG₂_ne hG₂_comp
  have hgap :=
    inner_separatingUnitNormal_add_norm_le
      hG₁_ne hG₁_comp hG₁_conv hG₂_ne hG₂_comp hG₂_conv hDisj hp hq
  have hpos :=
    norm_minNormDisplacement_pos hG₁_ne hG₁_comp hG₁_conv hG₂_ne hG₂_comp hG₂_conv hDisj
  linarith

/-- For disjoint nonempty compact convex sets, `sepMaxProj G₁ G₂ < sepThreshold G₁ G₂`. -/
theorem sepMaxProj_lt_sepThreshold {n_p : ℕ}
    {G₁ G₂ : Set (EuclideanSpace ℝ (Fin n_p))}
    (hG₁_ne : G₁.Nonempty) (hG₁_comp : IsCompact G₁) (hG₁_conv : Convex ℝ G₁)
    (hG₂_ne : G₂.Nonempty) (hG₂_comp : IsCompact G₂) (hG₂_conv : Convex ℝ G₂)
    (hDisj : Disjoint G₁ G₂) :
    sepMaxProj G₁ G₂ < sepThreshold G₁ G₂ := by
  have hlt :=
    sepMaxProj_lt_sepMinProj hG₁_ne hG₁_comp hG₁_conv hG₂_ne hG₂_comp hG₂_conv hDisj
  rw [sepThreshold_def]
  linarith

/-- For disjoint nonempty compact convex sets, `sepThreshold G₁ G₂ < sepMinProj G₁ G₂`. -/
theorem sepThreshold_lt_sepMinProj {n_p : ℕ}
    {G₁ G₂ : Set (EuclideanSpace ℝ (Fin n_p))}
    (hG₁_ne : G₁.Nonempty) (hG₁_comp : IsCompact G₁) (hG₁_conv : Convex ℝ G₁)
    (hG₂_ne : G₂.Nonempty) (hG₂_comp : IsCompact G₂) (hG₂_conv : Convex ℝ G₂)
    (hDisj : Disjoint G₁ G₂) :
    sepThreshold G₁ G₂ < sepMinProj G₁ G₂ := by
  have hlt :=
    sepMaxProj_lt_sepMinProj hG₁_ne hG₁_comp hG₁_conv hG₂_ne hG₂_comp hG₂_conv hDisj
  rw [sepThreshold_def]
  linarith

/-- Antisymmetry of extreme projections under swapping nonempty compact convex sets:
`sepMaxProj G₂ G₁ = -sepMinProj G₁ G₂`. -/
theorem sepMaxProj_swap {n_p : ℕ}
    {G₁ G₂ : Set (EuclideanSpace ℝ (Fin n_p))}
    (hG₁_ne : G₁.Nonempty) (hG₁_comp : IsCompact G₁) (hG₁_conv : Convex ℝ G₁)
    (hG₂_ne : G₂.Nonempty) (hG₂_comp : IsCompact G₂) (hG₂_conv : Convex ℝ G₂) :
    sepMaxProj G₂ G₁ = -sepMinProj G₁ G₂ := by
  have hswap :=
    separatingUnitNormal_swap hG₁_ne hG₁_comp hG₁_conv hG₂_ne hG₂_comp hG₂_conv
  have himg :
      ((fun p ↦ inner ℝ (separatingUnitNormal G₂ G₁) p) '' G₂) =
        -((fun p ↦ inner ℝ (separatingUnitNormal G₁ G₂) p) '' G₂) := by
    ext r
    simp only [Set.mem_image, Set.mem_neg, hswap, inner_neg_left]
    constructor
    · rintro ⟨p, hp, hr⟩
      exact ⟨p, hp, by linarith⟩
    · rintro ⟨p, hp, hr⟩
      exact ⟨p, hp, by linarith⟩
  rw [sepMaxProj_def, sepMinProj_def, himg, Real.sSup_neg]

/-- Antisymmetry of minimum projections under swapping nonempty compact convex sets:
`sepMinProj G₂ G₁ = -sepMaxProj G₁ G₂`. -/
theorem sepMinProj_swap {n_p : ℕ}
    {G₁ G₂ : Set (EuclideanSpace ℝ (Fin n_p))}
    (hG₁_ne : G₁.Nonempty) (hG₁_comp : IsCompact G₁) (hG₁_conv : Convex ℝ G₁)
    (hG₂_ne : G₂.Nonempty) (hG₂_comp : IsCompact G₂) (hG₂_conv : Convex ℝ G₂) :
    sepMinProj G₂ G₁ = -sepMaxProj G₁ G₂ := by
  have h := sepMaxProj_swap hG₂_ne hG₂_comp hG₂_conv hG₁_ne hG₁_comp hG₁_conv
  linarith

/-- Antisymmetry of the midpoint separating threshold under swapping nonempty compact convex sets:
`sepThreshold G₂ G₁ = -sepThreshold G₁ G₂`. -/
theorem sepThreshold_swap {n_p : ℕ}
    {G₁ G₂ : Set (EuclideanSpace ℝ (Fin n_p))}
    (hG₁_ne : G₁.Nonempty) (hG₁_comp : IsCompact G₁) (hG₁_conv : Convex ℝ G₁)
    (hG₂_ne : G₂.Nonempty) (hG₂_comp : IsCompact G₂) (hG₂_conv : Convex ℝ G₂) :
    sepThreshold G₂ G₁ = -sepThreshold G₁ G₂ := by
  rw [sepThreshold_def, sepThreshold_def,
    sepMaxProj_swap hG₁_ne hG₁_comp hG₁_conv hG₂_ne hG₂_comp hG₂_conv,
    sepMinProj_swap hG₁_ne hG₁_comp hG₁_conv hG₂_ne hG₂_comp hG₂_conv]
  ring

/-- For disjoint nonempty compact convex sets `G₁` and `G₂`, `G₁` is contained in its open
separating halfspace `newSeparator G₁ G₂`. -/
theorem subset_newSeparator_left {n_p : ℕ}
    {G₁ G₂ : Set (EuclideanSpace ℝ (Fin n_p))}
    (hG₁_ne : G₁.Nonempty) (hG₁_comp : IsCompact G₁) (hG₁_conv : Convex ℝ G₁)
    (hG₂_ne : G₂.Nonempty) (hG₂_comp : IsCompact G₂) (hG₂_conv : Convex ℝ G₂)
    (hDisj : Disjoint G₁ G₂) :
    G₁ ⊆ newSeparator G₁ G₂ := by
  intro p hp
  rw [mem_newSeparator_iff]
  exact (inner_le_sepMaxProj hG₁_comp hp).trans_lt
    (sepMaxProj_lt_sepThreshold hG₁_ne hG₁_comp hG₁_conv hG₂_ne hG₂_comp hG₂_conv hDisj)

/-- For disjoint nonempty compact convex sets `G₁` and `G₂`, `G₂` is contained in the symmetric
local separating halfspace `newSeparator G₂ G₁`. -/
theorem subset_newSeparator_right {n_p : ℕ}
    {G₁ G₂ : Set (EuclideanSpace ℝ (Fin n_p))}
    (hG₁_ne : G₁.Nonempty) (hG₁_comp : IsCompact G₁) (hG₁_conv : Convex ℝ G₁)
    (hG₂_ne : G₂.Nonempty) (hG₂_comp : IsCompact G₂) (hG₂_conv : Convex ℝ G₂)
    (hDisj : Disjoint G₁ G₂) :
    G₂ ⊆ newSeparator G₂ G₁ :=
  subset_newSeparator_left hG₂_ne hG₂_comp hG₂_conv hG₁_ne hG₁_comp hG₁_conv hDisj.symm

/-- Mutual disjointness of the locally constructed pairwise separating halfspaces
`newSeparator G₁ G₂` and `newSeparator G₂ G₁` for nonempty compact convex sets `G₁` and `G₂`. -/
theorem disjoint_newSeparator {n_p : ℕ}
    {G₁ G₂ : Set (EuclideanSpace ℝ (Fin n_p))}
    (hG₁_ne : G₁.Nonempty) (hG₁_comp : IsCompact G₁) (hG₁_conv : Convex ℝ G₁)
    (hG₂_ne : G₂.Nonempty) (hG₂_comp : IsCompact G₂) (hG₂_conv : Convex ℝ G₂) :
    Disjoint (newSeparator G₁ G₂) (newSeparator G₂ G₁) := by
  rw [Set.disjoint_left]
  intro p hp₁₂ hp₂₁
  rw [mem_newSeparator_iff] at hp₁₂ hp₂₁
  rw [separatingUnitNormal_swap hG₁_ne hG₁_comp hG₁_conv hG₂_ne hG₂_comp hG₂_conv,
    inner_neg_left,
    sepThreshold_swap hG₁_ne hG₁_comp hG₁_conv hG₂_ne hG₂_comp hG₂_conv] at hp₂₁
  linarith

/-- Every pairwise separator `newSeparator G₁ G₂` is an open subset of
`EuclideanSpace ℝ (Fin n_p)`. -/
theorem isOpen_newSeparator {n_p : ℕ}
    (G₁ G₂ : Set (EuclideanSpace ℝ (Fin n_p))) :
    IsOpen (newSeparator G₁ G₂) :=
  isOpen_lt (continuous_const.inner continuous_id) continuous_const

/-- Every pairwise separator `newSeparator G₁ G₂` is a convex subset of
`EuclideanSpace ℝ (Fin n_p)`. -/
theorem convex_newSeparator {n_p : ℕ}
    (G₁ G₂ : Set (EuclideanSpace ℝ (Fin n_p))) :
    Convex ℝ (newSeparator G₁ G₂) := by
  have hlin : IsLinearMap ℝ (fun p : EuclideanSpace ℝ (Fin n_p) ↦
      inner ℝ (separatingUnitNormal G₁ G₂) p) :=
    { map_add := fun x y => inner_add_right (separatingUnitNormal G₁ G₂) x y
      map_smul := fun c x => inner_smul_right (separatingUnitNormal G₁ G₂) x c }
  exact convex_halfSpace_lt hlin (sepThreshold G₁ G₂)

/-! ### Concrete Benchmark on Disjoint Closed Euclidean Balls -/

/-- Minimum-norm displacement between two disjoint closed Euclidean balls `closedBall c₁ R₁` and
`closedBall c₂ R₂` with `R₁ + R₂ < dist c₁ c₂`: the unique closest vector in the Minkowski
difference equals `(1 - (R₁ + R₂) / ‖c₂ - c₁‖) • (c₂ - c₁)`. -/
theorem minNormDisplacement_closedBall {n_p : ℕ}
    {c₁ c₂ : EuclideanSpace ℝ (Fin n_p)} {R₁ R₂ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hdist : R₁ + R₂ < dist c₁ c₂) :
    minNormDisplacement (Metric.closedBall c₁ R₁) (Metric.closedBall c₂ R₂) =
      (1 - (R₁ + R₂) / ‖c₂ - c₁‖) • (c₂ - c₁) := by
  let d := c₂ - c₁
  have hd_eq : dist c₁ c₂ = ‖d‖ := by
    rw [dist_comm, dist_eq_norm]
  have hd_gt : R₁ + R₂ < ‖d‖ := hd_eq ▸ hdist
  have hd_pos : 0 < ‖d‖ := by linarith
  let u := ‖d‖⁻¹ • d
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), inv_mul_cancel₀ hd_pos.ne']
  have h_sub_prop :=
    sub_nonempty_isComplete_convex
      (Metric.nonempty_closedBall.mpr hR₁) (isCompact_closedBall c₁ R₁) (convex_closedBall c₁ R₁)
      (Metric.nonempty_closedBall.mpr hR₂) (isCompact_closedBall c₂ R₂) (convex_closedBall c₂ R₂)
  let v := (1 - (R₁ + R₂) / ‖d‖) • d
  have hv_alt : v = (‖d‖ - (R₁ + R₂)) • u := by
    dsimp [v, u]
    rw [smul_smul]
    congr 1
    field_simp [hd_pos.ne']
  have hv_mem : v ∈ Metric.closedBall c₂ R₂ - Metric.closedBall c₁ R₁ := by
    refine ⟨c₂ - R₂ • u, ?_, c₁ + R₁ • u, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hR₂, hu_norm, mul_one]
    · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hR₁, hu_norm, mul_one]
    · have hd_u : d = ‖d‖ • u := by
        dsimp [u]
        rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
      rw [hv_alt]
      calc
        c₂ - R₂ • u - (c₁ + R₁ • u) = (c₂ - c₁) - (R₁ + R₂) • u := by module
        _ = ‖d‖ • u - (R₁ + R₂) • u := by rw [← hd_u]
        _ = (‖d‖ - (R₁ + R₂)) • u := (sub_smul ‖d‖ (R₁ + R₂) u).symm
  rw [minNormDisplacement_eq_iff_inner_nonneg h_sub_prop hv_mem]
  intro w hw
  rcases Set.mem_sub.mp hw with ⟨q, hq, p, hp, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hp hq
  have hcoef_pos : 0 ≤ ‖d‖ - (R₁ + R₂) := by linarith
  have hw_decomp : q - p = d + (q - c₂) - (p - c₁) := by
    dsimp [d]
    abel
  have hu_d : inner ℝ u d = ‖d‖ := by
    dsimp [u]
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hd_pos.ne', one_mul]
  have hu_q : -R₂ ≤ inner ℝ u (q - c₂) := by
    have hcs : |inner ℝ u (q - c₂)| ≤ ‖u‖ * ‖q - c₂‖ := abs_real_inner_le_norm u (q - c₂)
    rw [hu_norm, one_mul] at hcs
    linarith [(abs_le.mp hcs).1]
  have hu_p : inner ℝ u (p - c₁) ≤ R₁ := by
    have hcs : |inner ℝ u (p - c₁)| ≤ ‖u‖ * ‖p - c₁‖ := abs_real_inner_le_norm u (p - c₁)
    rw [hu_norm, one_mul] at hcs
    linarith [(abs_le.mp hcs).2]
  have hu_v : inner ℝ u v = ‖d‖ - (R₁ + R₂) := by
    rw [hv_alt, inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
  have hu_w : 0 ≤ inner ℝ u (q - p - v) := by
    rw [inner_sub_right, hw_decomp, inner_sub_right, inner_add_right, hu_d, hu_v]
    linarith
  change 0 ≤ inner ℝ v (q - p - v)
  have hv_lhs : inner ℝ v (q - p - v) = (‖d‖ - (R₁ + R₂)) * inner ℝ u (q - p - v) := by
    nth_rw 1 [hv_alt]
    rw [inner_smul_left, RCLike.conj_to_real]
  rw [hv_lhs]
  exact mul_nonneg hcoef_pos hu_w

/-- Concrete benchmark check on disjoint closed Euclidean balls: for `0 ≤ R₁`, `0 ≤ R₂`, and
`R₁ + R₂ < dist c₁ c₂`, the canonical separating unit normal from `Metric.closedBall c₁ R₁`
towards `Metric.closedBall c₂ R₂` is `‖c₂ - c₁‖⁻¹ • (c₂ - c₁)`. -/
theorem separatingUnitNormal_closedBall {n_p : ℕ}
    {c₁ c₂ : EuclideanSpace ℝ (Fin n_p)} {R₁ R₂ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hdist : R₁ + R₂ < dist c₁ c₂) :
    separatingUnitNormal (Metric.closedBall c₁ R₁) (Metric.closedBall c₂ R₂) =
      ‖c₂ - c₁‖⁻¹ • (c₂ - c₁) := by
  have hd_eq : dist c₁ c₂ = ‖c₂ - c₁‖ := by
    rw [dist_comm, dist_eq_norm]
  have hd_gt : R₁ + R₂ < ‖c₂ - c₁‖ := hd_eq ▸ hdist
  have hd_pos : 0 < ‖c₂ - c₁‖ := by linarith
  let α : ℝ := 1 - (R₁ + R₂) / ‖c₂ - c₁‖
  have hα_pos : 0 < α := by
    dsimp [α]
    have hdiv : (R₁ + R₂) / ‖c₂ - c₁‖ < 1 := (div_lt_one hd_pos).mpr hd_gt
    linarith
  rw [separatingUnitNormal_def, minNormDisplacement_closedBall hR₁ hR₂ hdist]
  change ‖α • (c₂ - c₁)‖⁻¹ • (α • (c₂ - c₁)) = ‖c₂ - c₁‖⁻¹ • (c₂ - c₁)
  rw [norm_smul, Real.norm_of_nonneg hα_pos.le, mul_inv_rev, smul_smul]
  congr 1
  rw [mul_assoc, inv_mul_cancel₀ hα_pos.ne', mul_one]

end Papers.arxiv_2608_30874
