module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marios Papamichalis, Regina Ruane, "Which
   Question Is Your Attention Metric Answering? Attention Rows as Compositional Data",
   arXiv:2608.14712 (v1), https://arxiv.org/abs/2608.14712. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2608_14712.ClassicalMetrics
public import Papers.arxiv_2608_14712.SimplexGeometry
public import Papers.arxiv_2608_14712.SinkDecomposition

import Mathlib.Basic.Real.Basic

/-!
# Dynamic-Range Collapse and Content-Preserving Sink Transformations

Formalizes dynamic-range collapse of classical attention dissimilarities in the sink-dominated
regime alongside exact invariance of conditional-content Aitchison geometry under arbitrary
composition-specific sink-mass transformations, proved under standard Lean axioms.

## Main declarations

* `sinkDominatedSet`, `sinkDominatedPairs`, `isPreconnected_sinkDominatedPairs`: sink-dominated
  simplex region $\{p \in \mathcal{S}^D : p_0 \ge s_0\}$, pair region, and preconnectedness.
* `cosineRangeBound`, `cosineDist_lt_of_sinkDominated`, `cosineRangeBound_le_coarse`,
  `euclidDist_lt_of_sinkDominated`, `euclidRangeBound_le_coarse`,
  `jsDiv_lt_of_sinkDominated`, `jsRangeBound_le_coarse`: strict and coarse upper bounds on
  $1 - c(p, q)$, $\|p - q\|_2$, and $\mathrm{JS}(p, q)$ when $p_0, q_0 \ge s_0$.
* `rangeBoundaryP`, `rangeBoundaryQ`, `rangeApproxP`, `rangeApproxQ`,
  `image_cosineDist_sinkDominatedPairs`, `image_euclidDist_sinkDominatedPairs`,
  `image_jsDiv_sinkDominatedPairs`, `sSup_cosineDist_sinkDominatedPairs`,
  `sSup_euclidDist_sinkDominatedPairs`, `sSup_jsDiv_sinkDominatedPairs`: boundary-approximating
  family, exact half-open images $[0, B)$, sharp nonattained suprema, and $s_0 \uparrow 1$
  asymptotics (`tendsto_cosineRangeBound_nhdsWithin_one`, `isEquivalent_cosineRangeBound`).
* `sinkTransform`, `sinkDrop_sinkTransform`, `dAc_sinkTransform`, `CAc_sinkTransform`,
  `dAc_matrix_sinkTransform`, `CAc_family_sinkTransform`, `sinkTransform_strict_strengthening`:
  content-preserving sink transformations $T_t r = (t, (1 - t) r')$ leaving all pairwise
  $d_A^\perp$ values and all $C_A^\perp$ dispersions unchanged.

## Source correspondence

Formalizes `thm:range` (`main.tex:207-218`, `appendix.tex:1828-2293`) in `arXiv:2608.14712v1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_14712

open Filter
open scoped InnerProductSpace Topology Asymptotics

/-! ### Sink-dominated region and preconnectedness -/

/-- Sink-dominated region $\{p \in \mathcal{S}^D : p_0 \ge s_0\}$ in `OpenSimplex D`. -/
def sinkDominatedSet (D : ℕ) (s₀ : ℝ) : Set (OpenSimplex D) := { p | s₀ ≤ p.1 ⟨0, p.one_le_dim⟩ }
/-- Definition of `sinkDominatedSet`. -/
theorem sinkDominatedSet_def (D : ℕ) (s₀ : ℝ) :
    sinkDominatedSet D s₀ = { p | s₀ ≤ p.1 ⟨0, p.one_le_dim⟩ } := by rw [sinkDominatedSet]
@[simp] theorem mem_sinkDominatedSet_iff {D : ℕ} {s₀ : ℝ} {p : OpenSimplex D} :
    p ∈ sinkDominatedSet D s₀ ↔ s₀ ≤ p.1 ⟨0, p.one_le_dim⟩ := by rw [sinkDominatedSet]; rfl
/-- Membership in `sinkDominatedSet D s₀` written with coordinate `⟨0, hD⟩`. -/
theorem mem_sinkDominatedSet_iff_of_le {D : ℕ} (hD : 1 ≤ D) {s₀ : ℝ} {p : OpenSimplex D} :
    p ∈ sinkDominatedSet D s₀ ↔ s₀ ≤ p.1 ⟨0, hD⟩ := by rw [sinkDominatedSet]; rfl

/-- Product region of sink-dominated pairs $\{(p, q) \in (\mathcal{S}^D)^2 : p_0, q_0 \ge s_0\}$.
-/
def sinkDominatedPairs (D : ℕ) (s₀ : ℝ) : Set (OpenSimplex D × OpenSimplex D) :=
  sinkDominatedSet D s₀ ×ˢ sinkDominatedSet D s₀
/-- Definition of `sinkDominatedPairs`. -/
theorem sinkDominatedPairs_def (D : ℕ) (s₀ : ℝ) :
    sinkDominatedPairs D s₀ = sinkDominatedSet D s₀ ×ˢ sinkDominatedSet D s₀ := by
  rw [sinkDominatedPairs]
@[simp] theorem mem_sinkDominatedPairs_iff {D : ℕ} {s₀ : ℝ} {pq : OpenSimplex D × OpenSimplex D} :
    pq ∈ sinkDominatedPairs D s₀ ↔
      s₀ ≤ pq.1.1 ⟨0, pq.1.one_le_dim⟩ ∧ s₀ ≤ pq.2.1 ⟨0, pq.2.one_le_dim⟩ := by
  rw [sinkDominatedPairs, sinkDominatedSet]; rfl
/-- Membership in `sinkDominatedPairs D s₀` written with coordinate `⟨0, hD⟩`. -/
theorem mem_sinkDominatedPairs_iff_of_le {D : ℕ} (hD : 1 ≤ D) {s₀ : ℝ}
    {pq : OpenSimplex D × OpenSimplex D} :
    pq ∈ sinkDominatedPairs D s₀ ↔ s₀ ≤ pq.1.1 ⟨0, hD⟩ ∧ s₀ ≤ pq.2.1 ⟨0, hD⟩ := by
  rw [sinkDominatedPairs, sinkDominatedSet]; rfl

private noncomputable def convexSeg {D : ℕ} (p q : OpenSimplex D) (t : Set.Icc (0 : ℝ) 1) :
    OpenSimplex D :=
  ⟨(1 - t.1) • p.1 + t.1 • q.1, ⟨fun i ↦ by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rcases lt_or_eq_of_le t.2.1 with hpos | heq
      · linarith [mul_nonneg (sub_nonneg.mpr t.2.2) (p.pos i).le, mul_pos hpos (q.pos i)]
      · rw [← heq]; simp [p.pos i],
    by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
         ← Finset.mul_sum, p.sum_eq_one, q.sum_eq_one]; ring⟩⟩

/-- The sink-dominated region `sinkDominatedSet D s₀` is preconnected (by convexity). -/
theorem isPreconnected_sinkDominatedSet (D : ℕ) (s₀ : ℝ) :
    IsPreconnected (sinkDominatedSet D s₀) := by
  intro U V hU hV hsub ⟨p, hpS, hpU⟩ ⟨q, hqS, hqV⟩
  let γ := convexSeg p q
  have hγ_cont : Continuous γ := continuous_induced_rng.mpr <|
    ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  have hγ_mem : ∀ t : Set.Icc (0 : ℝ) 1, γ t ∈ sinkDominatedSet D s₀ := fun t ↦ by
    rw [mem_sinkDominatedSet_iff]; change s₀ ≤ ((1 - t.1) • p.1 + t.1 • q.1) ⟨0, _⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [mem_sinkDominatedSet_iff.mp hpS, mem_sinkDominatedSet_iff.mp hqS, t.2.1, t.2.2]
  have _ : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  obtain ⟨t, -, htU, htV⟩ := isPreconnected_univ (γ ⁻¹' U) (γ ⁻¹' V) (hU.preimage hγ_cont)
    (hV.preimage hγ_cont) (fun t _ ↦ hsub (hγ_mem t))
    ⟨⟨0, by norm_num, by norm_num⟩, trivial, by simpa [γ, convexSeg] using hpU⟩
    ⟨⟨1, by norm_num, by norm_num⟩, trivial, by simpa [γ, convexSeg] using hqV⟩
  exact ⟨γ t, hγ_mem t, htU, htV⟩

/-- The feasible pair set `sinkDominatedPairs D s₀` is preconnected. -/
theorem isPreconnected_sinkDominatedPairs (D : ℕ) (s₀ : ℝ) :
    IsPreconnected (sinkDominatedPairs D s₀) := by
  rw [sinkDominatedPairs_def]
  exact (isPreconnected_sinkDominatedSet D s₀).prod (isPreconnected_sinkDominatedSet D s₀)

/-! ### Content norm, inner-product decomposition, and strict upper bounds -/

private lemma norm_lt_one_openSimplex {m : ℕ} (hm : 2 ≤ m) (π : OpenSimplex m) : ‖π.1‖ < 1 := by
  have hlt : ∑ i : Fin m, (π.1 i) ^ 2 < ∑ i : Fin m, π.1 i :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i _ ↦ by
      nlinarith [π.pos i, π.lt_one hm i]
  have hsq : ‖π.1‖ ^ 2 < 1 := by rw [EuclideanSpace.real_norm_sq_eq]; linarith [π.sum_eq_one]
  nlinarith [norm_nonneg π.1]

private lemma inner_pos_openSimplex {m : ℕ} (hm : 1 ≤ m) (π₁ π₂ : OpenSimplex m) :
    0 < ⟪π₁.1, π₂.1⟫_ℝ := by
  rw [PiLp.inner_apply]; refine Finset.sum_pos (fun i _ ↦ ?_) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  simp only [RCLike.inner_apply, conj_trivial]; exact mul_pos (π₂.pos i) (π₁.pos i)

private lemma inner_eq_sink_add_content {D : ℕ} (hD : 2 ≤ D) (p q : OpenSimplex D) :
    ⟪p.1, q.1⟫_ℝ = p.1 ⟨0, by omega⟩ * q.1 ⟨0, by omega⟩ +
      (1 - p.1 ⟨0, by omega⟩) * (1 - q.1 ⟨0, by omega⟩) *
        ⟪(sinkDrop hD p).1, (sinkDrop hD q).1⟫_ℝ := by
  have hc : ∀ (r : OpenSimplex D) (j : Fin (D - 1)),
      r.1 (contentIdx hD j) = (1 - r.1 ⟨0, by omega⟩) * (sinkDrop hD r).1 j := fun r j ↦ by
    rw [sinkDrop_apply, mul_div_cancel₀ _ (sub_pos.mpr (r.lt_one hD _)).ne']
  rw [PiLp.inner_apply, PiLp.inner_apply, sum_fin_eq_zero_add_content hD]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [show (∑ j : Fin (D - 1), q.1 (contentIdx hD j) * p.1 (contentIdx hD j)) =
      (1 - p.1 ⟨0, by omega⟩) * (1 - q.1 ⟨0, by omega⟩) *
        ∑ j : Fin (D - 1), (sinkDrop hD q).1 j * (sinkDrop hD p).1 j by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hc p j, hc q j]; ring]; ring

private lemma norm_sq_eq_sink_add_content {D : ℕ} (hD : 2 ≤ D) (p : OpenSimplex D) :
    ‖p.1‖ ^ 2 =
      (p.1 ⟨0, by omega⟩) ^ 2 + (1 - p.1 ⟨0, by omega⟩) ^ 2 * ‖(sinkDrop hD p).1‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_eq_sink_add_content hD]
  ring
private lemma norm_le_sqrt_sink_sq {D : ℕ} (hD : 3 ≤ D) (p : OpenSimplex D) :
    ‖p.1‖ ≤ Real.sqrt ((p.1 ⟨0, by omega⟩) ^ 2 + (1 - p.1 ⟨0, by omega⟩) ^ 2) := by
  have hD2 : 2 ≤ D := by omega
  have hπ : ‖(sinkDrop hD2 p).1‖ < 1 := norm_lt_one_openSimplex (by omega) (sinkDrop hD2 p)
  rw [← Real.sqrt_sq (norm_nonneg p.1)]; refine Real.sqrt_le_sqrt ?_
  rw [norm_sq_eq_sink_add_content hD2 p]
  have h1 : ‖(sinkDrop hD2 p).1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (sinkDrop hD2 p).1]
  nlinarith [sq_nonneg (1 - p.1 ⟨0, by omega⟩)]

/-- Sharp upper-endpoint function $(1 - s_0)^2 / (s_0^2 + (1 - s_0)^2)$ for cosine dissimilarity
on the sink-dominated region. -/
noncomputable def cosineRangeBound (s₀ : ℝ) : ℝ := (1 - s₀) ^ 2 / (s₀ ^ 2 + (1 - s₀) ^ 2)
/-- Definition of `cosineRangeBound`. -/
theorem cosineRangeBound_def (s₀ : ℝ) :
    cosineRangeBound s₀ = (1 - s₀) ^ 2 / (s₀ ^ 2 + (1 - s₀) ^ 2) := by rw [cosineRangeBound]

private lemma sq_add_one_sub_sq_pos (s : ℝ) : 0 < s ^ 2 + (1 - s) ^ 2 := by
  have h : s ^ 2 + (1 - s) ^ 2 = 2 * (s - 1 / 2) ^ 2 + 1 / 2 := by ring
  nlinarith [sq_nonneg (s - 1 / 2)]
private noncomputable def cosineAuxH (s : ℝ) : ℝ := s / Real.sqrt (s ^ 2 + (1 - s) ^ 2)
private lemma cosineAuxH_mono {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hle : s₁ ≤ s₂) (hs₂ : s₂ < 1) :
    cosineAuxH s₁ ≤ cosineAuxH s₂ := by
  have hd₁ := sq_add_one_sub_sq_pos s₁; have hd₂ := sq_add_one_sub_sq_pos s₂
  have hh₁ : 0 < cosineAuxH s₁ := div_pos hs₁ (Real.sqrt_pos.mpr hd₁)
  have hh₂ : 0 < cosineAuxH s₂ := div_pos (hs₁.trans_le hle) (Real.sqrt_pos.mpr hd₂)
  have hsq_le : cosineAuxH s₁ ^ 2 ≤ cosineAuxH s₂ ^ 2 := by
    simp only [cosineAuxH, div_pow, Real.sq_sqrt hd₁.le, Real.sq_sqrt hd₂.le]
    rw [div_le_div_iff₀ hd₁ hd₂]
    nlinarith [show s₁ * (1 - s₂) ≤ s₂ * (1 - s₁) by linarith,
      mul_nonneg hs₁.le (sub_pos.mpr hs₂).le, sq_nonneg (s₂ * (1 - s₁) - s₁ * (1 - s₂))]
  nlinarith

/-- **Strict cosine dynamic-range bound** (`thm:range` (i)): for $D \ge 3$, $s_0 > 0$, and
$p, q \in \mathcal{S}^D$ with $p_0, q_0 \ge s_0$,
$1 - c(p, q) < (1 - s_0)^2 / (s_0^2 + (1 - s_0)^2)$. -/
theorem cosineDist_lt_of_sinkDominated {D : ℕ} (hD : 3 ≤ D) {s₀ : ℝ} (hs₀ : 0 < s₀)
    {p q : OpenSimplex D} (hp : s₀ ≤ p.1 ⟨0, by omega⟩) (hq : s₀ ≤ q.1 ⟨0, by omega⟩) :
    cosineDist p.1 q.1 < cosineRangeBound s₀ := by
  have hD2 : 2 ≤ D := by omega
  set sp := p.1 ⟨0, by omega⟩; set s_q := q.1 ⟨0, by omega⟩
  have hsp1 : sp < 1 := p.lt_one hD2 _; have hsq1 : s_q < 1 := q.lt_one hD2 _
  have hinn_gt : sp * s_q < ⟪p.1, q.1⟫_ℝ := by
    rw [inner_eq_sink_add_content hD2 p q]; linarith [mul_pos (mul_pos (sub_pos.mpr hsp1)
      (sub_pos.mpr hsq1)) (inner_pos_openSimplex (by omega) (sinkDrop hD2 p) (sinkDrop hD2 q))]
  have hden_pos : 0 < ‖p.1‖ * ‖q.1‖ := mul_pos p.norm_pos q.norm_pos
  have hcs1 : (sp * s_q) / (‖p.1‖ * ‖q.1‖) < cosineSim p.1 q.1 := by
    rw [cosineSim_def]; exact div_lt_div_of_pos_right hinn_gt hden_pos
  have hcs2 : cosineAuxH sp * cosineAuxH s_q ≤ (sp * s_q) / (‖p.1‖ * ‖q.1‖) := by
    rw [cosineAuxH, cosineAuxH, div_mul_div_comm]
    exact div_le_div_of_nonneg_left (mul_pos (hs₀.trans_le hp) (hs₀.trans_le hq)).le hden_pos
      (mul_le_mul (norm_le_sqrt_sink_sq hD p) (norm_le_sqrt_sink_sq hD q)
        q.norm_pos.le (Real.sqrt_nonneg _))
  have hh0_pos : 0 < cosineAuxH s₀ := div_pos hs₀ (Real.sqrt_pos.mpr (sq_add_one_sub_sq_pos s₀))
  have hcs3 : cosineAuxH s₀ ^ 2 ≤ cosineAuxH sp * cosineAuxH s_q := by
    rw [sq]; exact mul_le_mul (cosineAuxH_mono hs₀ hp hsp1) (cosineAuxH_mono hs₀ hq hsq1)
      hh0_pos.le (hh0_pos.le.trans (cosineAuxH_mono hs₀ hp hsp1))
  have hh0_sq : cosineAuxH s₀ ^ 2 = s₀ ^ 2 / (s₀ ^ 2 + (1 - s₀) ^ 2) := by
    rw [cosineAuxH, div_pow, Real.sq_sqrt (sq_add_one_sub_sq_pos s₀).le]
  have h1sub : 1 - s₀ ^ 2 / (s₀ ^ 2 + (1 - s₀) ^ 2) = cosineRangeBound s₀ := by
    rw [cosineRangeBound_def, one_sub_div (sq_add_one_sub_sq_pos s₀).ne']; ring
  rw [cosineDist_def, ← h1sub]; linarith [lt_of_le_of_lt (hh0_sq ▸ hcs3.trans hcs2) hcs1]

/-- Coarse cosine bound $(1 - s_0)^2 / (s_0^2 + (1 - s_0)^2) \le ((1 - s_0) / s_0)^2$ for
$s_0 > 0$. -/
theorem cosineRangeBound_le_coarse {s₀ : ℝ} (hs₀ : 0 < s₀) :
    cosineRangeBound s₀ ≤ ((1 - s₀) / s₀) ^ 2 := by
  rw [cosineRangeBound_def, div_pow]
  exact div_le_div_of_nonneg_left (sq_nonneg (1 - s₀)) (pow_pos hs₀ 2)
    (by linarith [sq_nonneg (1 - s₀)])

/-- **Strict Euclidean dynamic-range bound** (`thm:range` (i)): for $D \ge 3$ and
$p, q \in \mathcal{S}^D$ with $p_0, q_0 \ge s_0$, $\|p - q\|_2 < \sqrt{2}(1 - s_0)$. -/
theorem euclidDist_lt_of_sinkDominated {D : ℕ} (hD : 3 ≤ D) {s₀ : ℝ}
    {p q : OpenSimplex D} (hp : s₀ ≤ p.1 ⟨0, by omega⟩) (hq : s₀ ≤ q.1 ⟨0, by omega⟩) :
    euclidDist p.1 q.1 < Real.sqrt 2 * (1 - s₀) := by
  have hD2 : 2 ≤ D := by omega
  set a := 1 - p.1 ⟨0, by omega⟩; set b := 1 - q.1 ⟨0, by omega⟩; set ε := 1 - s₀
  have ha0 : 0 < a := sub_pos.mpr (p.lt_one hD2 _)
  have hb0 : 0 < b := sub_pos.mpr (q.lt_one hD2 _)
  have hπp : ‖(sinkDrop hD2 p).1‖ < 1 := norm_lt_one_openSimplex (by omega) (sinkDrop hD2 p)
  have hπq : ‖(sinkDrop hD2 q).1‖ < 1 := norm_lt_one_openSimplex (by omega) (sinkDrop hD2 q)
  have hinn : 0 < ⟪(sinkDrop hD2 p).1, (sinkDrop hD2 q).1⟫_ℝ :=
    inner_pos_openSimplex (by omega) (sinkDrop hD2 p) (sinkDrop hD2 q)
  have hdist_sq : euclidDist p.1 q.1 ^ 2 =
      (a - b) ^ 2 + a ^ 2 * ‖(sinkDrop hD2 p).1‖ ^ 2 + b ^ 2 * ‖(sinkDrop hD2 q).1‖ ^ 2 -
        2 * a * b * ⟪(sinkDrop hD2 p).1, (sinkDrop hD2 q).1⟫_ℝ := by
    rw [euclidDist_def, norm_sub_sq_real, norm_sq_eq_sink_add_content hD2 p,
      norm_sq_eq_sink_add_content hD2 q, inner_eq_sink_add_content hD2 p q]; ring
  have hπp_sq : ‖(sinkDrop hD2 p).1‖ ^ 2 < 1 := by nlinarith [norm_nonneg (sinkDrop hD2 p).1]
  have hπq_sq : ‖(sinkDrop hD2 q).1‖ ^ 2 < 1 := by nlinarith [norm_nonneg (sinkDrop hD2 q).1]
  have hlt1 : euclidDist p.1 q.1 ^ 2 < 2 * (a ^ 2 + b ^ 2 - a * b) := by
    rw [hdist_sq]; linarith [mul_lt_of_lt_one_right (pow_pos ha0 2) hπp_sq,
      mul_lt_of_lt_one_right (pow_pos hb0 2) hπq_sq,
      show 0 < 2 * a * b * ⟪(sinkDrop hD2 p).1, (sinkDrop hD2 q).1⟫_ℝ by positivity]
  have hquad : a ^ 2 + b ^ 2 - a * b ≤ ε ^ 2 := by
    have haε : a ≤ ε := by linarith
    have hbε : b ≤ ε := by linarith
    rcases le_total a b with hab | hba <;> nlinarith
  have hsq_lt : euclidDist p.1 q.1 ^ 2 < (Real.sqrt 2 * ε) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith
  have hnn : 0 ≤ euclidDist p.1 q.1 := by rw [euclidDist_def]; exact norm_nonneg _
  have hrhs : 0 < Real.sqrt 2 * ε := mul_pos (Real.sqrt_pos.mpr (by norm_num)) (by linarith)
  nlinarith

/-- Coarse Euclidean numerical relaxation $\sqrt{2}(1 - s_0) \le \sqrt{5}(1 - s_0)$ for
$s_0 \le 1$. -/
theorem euclidRangeBound_le_coarse {s₀ : ℝ} (hs₀1 : s₀ ≤ 1) :
    Real.sqrt 2 * (1 - s₀) ≤ Real.sqrt 5 * (1 - s₀) :=
  mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by norm_num)) (sub_nonneg.mpr hs₀1)

/-! ### Strict and coarse Jensen–Shannon dynamic-range bounds -/

private lemma mul_log_two_mul_div_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * Real.log (2 * a / (a + b)) ≤ a * Real.log 2 := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  · have hab : 0 < a + b := by linarith
    have hlog : Real.log (2 * a / (a + b)) ≤ Real.log 2 :=
      Real.log_le_log (div_pos (by linarith) hab) ((div_le_iff₀ hab).mpr (by linarith))
    exact mul_le_mul_of_nonneg_left hlog ha_pos.le

private lemma mul_log_two_mul_div_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * Real.log (2 * a / (a + b)) < a * Real.log 2 := by
  have hab : 0 < a + b := add_pos ha hb
  have hlog : Real.log (2 * a / (a + b)) < Real.log 2 :=
    Real.log_lt_log (div_pos (by linarith) hab) ((div_lt_iff₀ hab).mpr (by linarith))
  exact mul_lt_mul_of_pos_left hlog ha

private lemma sink_kl_term_le_sub_log_two {s₀ p₀ q₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hp₀ : s₀ ≤ p₀) (hq₀ : s₀ ≤ q₀) (hp_pos : 0 < p₀) :
    p₀ * Real.log (2 * p₀ / (p₀ + q₀)) ≤ (p₀ - s₀) * Real.log 2 := by
  rcases eq_or_lt_of_le hs₀ with rfl | hs₀_pos
  · simpa using mul_log_two_mul_div_le hp_pos.le (by linarith)
  · rcases eq_or_lt_of_le hp₀ with rfl | hp_gt
    · rw [sub_self, zero_mul]; have hden : 0 < s₀ + q₀ := by linarith
      exact mul_nonpos_of_nonneg_of_nonpos hp_pos.le
        (Real.log_nonpos (div_pos (by linarith) hden).le ((div_le_one hden).mpr (by linarith)))
    · have hu_pos : 0 < p₀ - s₀ := sub_pos.mpr hp_gt
      have huv_pos : 0 < (p₀ - s₀) + (q₀ - s₀) := by linarith
      have hden : 0 < p₀ + q₀ := by linarith
      have hls := InformationTheory.sum_mul_log_div_le (s := (Finset.univ : Finset (Fin 2)))
        (a := ![s₀, p₀ - s₀]) (b := ![s₀, ((p₀ - s₀) + (q₀ - s₀)) / 2]) ⟨0, Finset.mem_univ 0⟩
        (fun i _ ↦ by fin_cases i <;> simp <;> linarith)
        (fun i _ ↦ by fin_cases i <;> simp <;> linarith)
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hls
      rw [show (s₀ + (p₀ - s₀)) / (s₀ + ((p₀ - s₀) + (q₀ - s₀)) / 2) = 2 * p₀ / (p₀ + q₀) by
          field_simp [hden.ne']; ring, show s₀ + (p₀ - s₀) = p₀ by ring, div_self hs₀_pos.ne',
        Real.log_one, mul_zero, zero_add, show (p₀ - s₀) / (((p₀ - s₀) + (q₀ - s₀)) / 2) =
          2 * (p₀ - s₀) / ((p₀ - s₀) + (q₀ - s₀)) by field_simp [huv_pos.ne']] at hls
      exact hls.trans (mul_log_two_mul_div_le hu_pos.le (sub_nonneg.mpr hq₀))

/-- **Strict Jensen–Shannon dynamic-range bound** (`thm:range` (i)): for $D \ge 2$, $s_0 \ge 0$,
and $p, q \in \mathcal{S}^D$ with $p_0, q_0 \ge s_0$, $\mathrm{JS}(p, q) < (1 - s_0) \log 2$. -/
theorem jsDiv_lt_of_sinkDominated {D : ℕ} (hD : 2 ≤ D) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    {p q : OpenSimplex D} (hp : s₀ ≤ p.1 ⟨0, by omega⟩) (hq : s₀ ≤ q.1 ⟨0, by omega⟩) :
    jsDiv p.toClosedSimplex q.toClosedSimplex < (1 - s₀) * Real.log 2 := by
  rw [jsDiv_eq_half_sum_kl_open, sum_fin_eq_zero_add_content hD]
  have h1 := sink_kl_term_le_sub_log_two hs₀ hp hq (p.pos _)
  have h2 := sink_kl_term_le_sub_log_two hs₀ hq hp (q.pos _)
  rw [add_comm (q.1 ⟨0, by omega⟩)] at h2
  have hc_lt : ∑ j : Fin (D - 1),
      (p.1 (contentIdx hD j) * Real.log (2 * p.1 (contentIdx hD j) /
          (p.1 (contentIdx hD j) + q.1 (contentIdx hD j))) +
        q.1 (contentIdx hD j) * Real.log (2 * q.1 (contentIdx hD j) /
          (p.1 (contentIdx hD j) + q.1 (contentIdx hD j)))) <
      ∑ j : Fin (D - 1),
        (p.1 (contentIdx hD j) * Real.log 2 + q.1 (contentIdx hD j) * Real.log 2) := by
    refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun j _ ↦ ?_
    have hc1 := mul_log_two_mul_div_lt (p.pos (contentIdx hD j)) (q.pos (contentIdx hD j))
    have hc2 := mul_log_two_mul_div_lt (q.pos (contentIdx hD j)) (p.pos (contentIdx hD j))
    rw [add_comm (q.1 (contentIdx hD j))] at hc2; exact add_lt_add hc1 hc2
  have hc_eq : ∑ j : Fin (D - 1),
      (p.1 (contentIdx hD j) * Real.log 2 + q.1 (contentIdx hD j) * Real.log 2) =
      ((1 - p.1 ⟨0, by omega⟩) + (1 - q.1 ⟨0, by omega⟩)) * Real.log 2 := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      sum_content_eq_one_sub hD p, sum_content_eq_one_sub hD q]; ring
  linarith

/-- Coarse Jensen–Shannon bound $(1 - s_0) \log 2 \le \frac{3}{2}(1 - s_0)$ for $s_0 \le 1$. -/
theorem jsRangeBound_le_coarse {s₀ : ℝ} (hs₀1 : s₀ ≤ 1) :
    (1 - s₀) * Real.log 2 ≤ (3 / 2) * (1 - s₀) := by
  nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

/-! ### Boundary pair, open-simplex approximation, exact half-open ranges, and asymptotics -/

private noncomputable def boundaryClosed {D : ℕ} (hD : 2 ≤ D) (idx : Fin (D - 1)) {s₀ : ℝ}
    (hs₀0 : 0 ≤ s₀) (hs₀1 : s₀ ≤ 1) : ClosedSimplex D :=
  let f : Fin D → ℝ := fun i ↦ if i.1 = 0 then s₀ else if i = contentIdx hD idx then 1 - s₀ else 0
  ⟨WithLp.toLp 2 f, ⟨fun i ↦ by rw [PiLp.toLp_apply]; dsimp [f]; split_ifs <;> linarith, by
      have hcoord : (∑ i : Fin D, (WithLp.toLp 2 f : EuclideanSpace ℝ (Fin D)) i) =
          ∑ i : Fin D, f i := Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.toLp_apply]
      rw [hcoord, sum_fin_eq_zero_add_content hD, show f ⟨0, by omega⟩ = s₀ by simp [f],
        Finset.sum_eq_single idx (fun j _ hj ↦ by simp [f, (contentIdx_injective hD).ne hj])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]; simp [f]⟩⟩

private lemma boundaryClosed_zero {D : ℕ} (hD : 2 ≤ D) (idx : Fin (D - 1)) {s₀ : ℝ}
    (hs₀0 : 0 ≤ s₀) (hs₀1 : s₀ ≤ 1) :
    (boundaryClosed hD idx hs₀0 hs₀1).1 ⟨0, by omega⟩ = s₀ := by simp [boundaryClosed]
private lemma boundaryClosed_content {D : ℕ} (hD : 2 ≤ D) (idx : Fin (D - 1)) {s₀ : ℝ}
    (hs₀0 : 0 ≤ s₀) (hs₀1 : s₀ ≤ 1) (j : Fin (D - 1)) :
    (boundaryClosed hD idx hs₀0 hs₀1).1 (contentIdx hD j) = if j = idx then 1 - s₀ else 0 := by
  simp [boundaryClosed, (contentIdx_injective hD).eq_iff]

private lemma norm_sq_boundaryClosed {D : ℕ} (hD : 2 ≤ D) (idx : Fin (D - 1)) {s₀ : ℝ}
    (hs₀0 : 0 ≤ s₀) (hs₀1 : s₀ ≤ 1) :
    ‖(boundaryClosed hD idx hs₀0 hs₀1).1‖ ^ 2 = s₀ ^ 2 + (1 - s₀) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, sum_fin_eq_zero_add_content hD, boundaryClosed_zero]
  simp_rw [boundaryClosed_content]
  rw [Finset.sum_eq_single idx (fun j _ hj ↦ by simp [hj]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp

/-- Closed-simplex boundary composition $p^* = s_0 e_0 + (1 - s_0) e_1$ in
$\overline{\mathcal{S}}^D$ for $D \ge 3$ and $s_0 \in [0, 1]$. -/
noncomputable def rangeBoundaryP {D : ℕ} (hD : 3 ≤ D) {s₀ : ℝ}
    (hs₀0 : 0 ≤ s₀) (hs₀1 : s₀ ≤ 1) : ClosedSimplex D :=
  boundaryClosed (by omega) ⟨0, by omega⟩ hs₀0 hs₀1
/-- Closed-simplex boundary composition $q^* = s_0 e_0 + (1 - s_0) e_2$ in
$\overline{\mathcal{S}}^D$ for $D \ge 3$ and $s_0 \in [0, 1]$. -/
noncomputable def rangeBoundaryQ {D : ℕ} (hD : 3 ≤ D) {s₀ : ℝ}
    (hs₀0 : 0 ≤ s₀) (hs₀1 : s₀ ≤ 1) : ClosedSimplex D :=
  boundaryClosed (by omega) ⟨1, by omega⟩ hs₀0 hs₀1

private lemma sum_pair_01 {D : ℕ} (hD : 3 ≤ D) (g : Fin (D - 1) → ℝ)
    (h0 : ∀ j : Fin (D - 1), j ≠ ⟨0, by omega⟩ → j ≠ ⟨1, by omega⟩ → g j = 0) :
    ∑ j : Fin (D - 1), g j = g ⟨0, by omega⟩ + g ⟨1, by omega⟩ := by
  let S2 : Finset (Fin (D - 1)) := {⟨0, by omega⟩, ⟨1, by omega⟩}
  rw [← Finset.sum_subset (Finset.subset_univ S2), Finset.sum_pair (by simp [Fin.ext_iff])]
  intro j _ hj; simp only [S2, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  exact h0 j hj.1 hj.2

private lemma cosineDist_rangeBoundary {D : ℕ} (hD : 3 ≤ D) {s₀ : ℝ}
    (hs₀0 : 0 ≤ s₀) (hs₀1 : s₀ ≤ 1) :
    cosineDist (rangeBoundaryP hD hs₀0 hs₀1).1 (rangeBoundaryQ hD hs₀0 hs₀1).1 =
      cosineRangeBound s₀ := by
  have hd_pos := sq_add_one_sub_sq_pos s₀
  have hinn : ⟪(rangeBoundaryP hD hs₀0 hs₀1).1, (rangeBoundaryQ hD hs₀0 hs₀1).1⟫_ℝ = s₀ ^ 2 := by
    rw [rangeBoundaryP, rangeBoundaryQ, PiLp.inner_apply, sum_fin_eq_zero_add_content (by omega)]
    simp only [RCLike.inner_apply, conj_trivial, boundaryClosed_zero, boundaryClosed_content, sq]
    rw [Finset.sum_eq_zero fun j _ ↦ by
      by_cases hj0 : j = ⟨0, by omega⟩ <;> [subst hj0; skip] <;> simp [Fin.ext_iff, *], add_zero]
  have hp : ‖(rangeBoundaryP hD hs₀0 hs₀1).1‖ = Real.sqrt (s₀ ^ 2 + (1 - s₀) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), rangeBoundaryP, norm_sq_boundaryClosed]
  have hq : ‖(rangeBoundaryQ hD hs₀0 hs₀1).1‖ = Real.sqrt (s₀ ^ 2 + (1 - s₀) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), rangeBoundaryQ, norm_sq_boundaryClosed]
  rw [cosineDist_def, cosineSim_def, hinn, hp, hq, Real.mul_self_sqrt hd_pos.le,
    cosineRangeBound_def, one_sub_div hd_pos.ne']; ring

private lemma euclidDist_rangeBoundary {D : ℕ} (hD : 3 ≤ D) {s₀ : ℝ}
    (hs₀0 : 0 ≤ s₀) (hs₀1 : s₀ ≤ 1) :
    euclidDist (rangeBoundaryP hD hs₀0 hs₀1).1 (rangeBoundaryQ hD hs₀0 hs₀1).1 =
      Real.sqrt 2 * (1 - s₀) := by
  have hne : (⟨0, by omega⟩ : Fin (D - 1)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hsq : euclidDist (rangeBoundaryP hD hs₀0 hs₀1).1 (rangeBoundaryQ hD hs₀0 hs₀1).1 ^ 2 =
      (Real.sqrt 2 * (1 - s₀)) ^ 2 := by
    rw [rangeBoundaryP, rangeBoundaryQ, euclidDist_sq, sum_fin_eq_zero_add_content (by omega),
      mul_pow, Real.sq_sqrt (by norm_num), boundaryClosed_zero, boundaryClosed_zero, sub_self]
    simp_rw [boundaryClosed_content]
    rw [sum_pair_01 hD _ fun j h0 h1 ↦ by simp [h0, h1]]; simp [hne, hne.symm]; ring
  have hnn : 0 ≤ euclidDist (rangeBoundaryP hD hs₀0 hs₀1).1
      (rangeBoundaryQ hD hs₀0 hs₀1).1 := by rw [euclidDist_def]; exact norm_nonneg _
  nlinarith [mul_nonneg (Real.sqrt_nonneg 2) (sub_nonneg.mpr hs₀1)]

private lemma shannonEntropy_boundaryClosed {D : ℕ} (hD : 2 ≤ D) (idx : Fin (D - 1)) {s₀ : ℝ}
    (hs₀0 : 0 ≤ s₀) (hs₀1 : s₀ ≤ 1) :
    shannonEntropy (boundaryClosed hD idx hs₀0 hs₀1) =
      Real.negMulLog s₀ + Real.negMulLog (1 - s₀) := by
  rw [shannonEntropy_def, sum_fin_eq_zero_add_content hD, boundaryClosed_zero]
  simp_rw [boundaryClosed_content]
  rw [Finset.sum_eq_single idx (fun j _ hj ↦ by simp [hj]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp

private lemma jsDiv_rangeBoundary {D : ℕ} (hD : 3 ≤ D) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1) :
    jsDiv (rangeBoundaryP hD hs₀0.le hs₀1.le) (rangeBoundaryQ hD hs₀0.le hs₀1.le) =
      (1 - s₀) * Real.log 2 := by
  have hne : (⟨0, by omega⟩ : Fin (D - 1)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  rw [jsDiv_eq_entropy, rangeBoundaryP, rangeBoundaryQ, shannonEntropy_boundaryClosed,
    shannonEntropy_boundaryClosed, shannonEntropy_def, sum_fin_eq_zero_add_content (by omega)]
  simp only [ClosedSimplex.midpoint_apply, boundaryClosed_zero, boundaryClosed_content]
  rw [sum_pair_01 hD _ fun j h0 h1 ↦ by simp [h0, h1], show (s₀ + s₀) / 2 = s₀ by ring]
  simp only [hne, hne.symm, ↓reduceIte, add_zero, zero_add, Real.negMulLog]
  rw [Real.log_div (sub_pos.mpr hs₀1).ne' two_ne_zero]; ring

private noncomputable def approxContent {D : ℕ} (hD : 3 ≤ D) (idx : Fin (D - 1))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < ((D - 1 : ℕ) : ℝ)⁻¹) : OpenSimplex (D - 1) :=
  let g : Fin (D - 1) → ℝ := fun j ↦ if j = idx then 1 - ((D - 2 : ℕ) : ℝ) * δ else δ
  ⟨WithLp.toLp 2 g, ⟨fun j ↦ by
      rw [PiLp.toLp_apply]; dsimp [g]; split_ifs
      · have hD1 : (0 : ℝ) < (D - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
        have hlt := mul_lt_mul_of_pos_left hδ1 hD1; rw [mul_inv_cancel₀ hD1.ne'] at hlt
        linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : D - 2 ≤ D - 1)) hδ0.le]
      · exact hδ0,
    by have hcoord : (∑ j : Fin (D - 1), (WithLp.toLp 2 g : EuclideanSpace ℝ (Fin (D - 1))) j) =
          ∑ j : Fin (D - 1), g j := Finset.sum_congr rfl fun j _ ↦ by rw [PiLp.toLp_apply]
       rw [hcoord, ← Finset.add_sum_erase _ _ (Finset.mem_univ idx),
         Finset.sum_congr rfl fun j hj ↦ (ite_eq_right (Finset.mem_erase.mp hj).1 : g j = δ),
         Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ idx), Finset.card_univ,
         Fintype.card_fin, nsmul_eq_mul, show D - 1 - 1 = D - 2 by omega]; simp [g]⟩⟩

/-- Open-simplex approximating family $p_\delta = (s_0, (1 - s_0)\pi_{p,\delta})$ in
$\mathcal{S}^D$ for $0 < \delta < (D - 1)^{-1}$. -/
noncomputable def rangeApproxP {D : ℕ} (hD : 3 ≤ D) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < ((D - 1 : ℕ) : ℝ)⁻¹) : OpenSimplex D :=
  sinkEmbed (by omega) hs₀0 hs₀1 (approxContent hD ⟨0, by omega⟩ hδ0 hδ1)
/-- Open-simplex approximating family $q_\delta = (s_0, (1 - s_0)\pi_{q,\delta})$ in
$\mathcal{S}^D$ for $0 < \delta < (D - 1)^{-1}$. -/
noncomputable def rangeApproxQ {D : ℕ} (hD : 3 ≤ D) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < ((D - 1 : ℕ) : ℝ)⁻¹) : OpenSimplex D :=
  sinkEmbed (by omega) hs₀0 hs₀1 (approxContent hD ⟨1, by omega⟩ hδ0 hδ1)

/-- Every approximating pair `(rangeApproxP ..., rangeApproxQ ...)` lies in
`sinkDominatedPairs D s₀`. -/
theorem rangeApprox_mem_sinkDominatedPairs {D : ℕ} (hD : 3 ≤ D) {s₀ : ℝ}
    (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < ((D - 1 : ℕ) : ℝ)⁻¹) :
    (rangeApproxP hD hs₀0 hs₀1 hδ0 hδ1, rangeApproxQ hD hs₀0 hs₀1 hδ0 hδ1) ∈
      sinkDominatedPairs D s₀ := by
  rw [mem_sinkDominatedPairs_iff_of_le (by omega)]; simp [rangeApproxP, rangeApproxQ]

private lemma tendsto_approx_boundaryClosed {D : ℕ} (hD : 3 ≤ D) (idx : Fin (D - 1)) {s₀ : ℝ}
    (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1) :
    Tendsto (fun δ : Set.Ioo (0 : ℝ) (((D - 1 : ℕ) : ℝ)⁻¹) ↦
        (sinkEmbed (by omega) hs₀0 hs₀1 (approxContent hD idx δ.2.1 δ.2.2)).toClosedSimplex)
      (Filter.comap Subtype.val (𝓝 0)) (𝓝 (boundaryClosed (by omega) idx hs₀0.le hs₀1.le)) := by
  have hD2 : 2 ≤ D := by omega
  let e := EuclideanSpace.equiv (Fin D) ℝ
  have hδ : Tendsto (fun δ : Set.Ioo (0 : ℝ) (((D - 1 : ℕ) : ℝ)⁻¹) ↦ (δ : ℝ))
      (Filter.comap Subtype.val (𝓝 0)) (𝓝 0) := tendsto_comap
  rw [tendsto_subtype_rng, ← e.symm_apply_apply (boundaryClosed hD2 idx hs₀0.le hs₀1.le).1]
  refine (e.symm.continuous.tendsto _).comp (tendsto_pi_nhds.mpr fun i ↦ ?_)
  change Tendsto (fun δ : Set.Ioo (0 : ℝ) (((D - 1 : ℕ) : ℝ)⁻¹) ↦
    (sinkEmbed (by omega) hs₀0 hs₀1 (approxContent hD idx δ.2.1 δ.2.2)).toClosedSimplex.1 i) _
    (𝓝 ((boundaryClosed hD2 idx hs₀0.le hs₀1.le).1 i))
  simp only [OpenSimplex.coe_toClosedSimplex]
  by_cases hi0 : i.1 = 0
  · rw [(Fin.ext hi0 : i = ⟨0, by omega⟩), boundaryClosed_zero]
    simp only [sinkEmbed_zero]; exact tendsto_const_nhds
  · let j : Fin (D - 1) := ⟨i.1 - 1, by omega⟩
    rw [← (Fin.ext (by simp [j]; omega) : contentIdx hD2 j = i), boundaryClosed_content]
    simp only [sinkEmbed_content, approxContent]
    by_cases hjidx : j = idx <;> simp only [hjidx, ↓reduceIte]
    · simpa using (tendsto_const_nhds (x := 1 - s₀)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := ((D - 2 : ℕ) : ℝ))).mul hδ))
    · simpa using (tendsto_const_nhds (x := 1 - s₀)).mul hδ

/-- As $\delta \to 0^+$, `(rangeApproxP, rangeApproxQ)` converges in
`ClosedSimplex D × ClosedSimplex D` to `(rangeBoundaryP, rangeBoundaryQ)`. -/
theorem tendsto_rangeApprox_toClosedSimplex {D : ℕ} (hD : 3 ≤ D) {s₀ : ℝ}
    (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1) :
    Tendsto (fun δ : Set.Ioo (0 : ℝ) (((D - 1 : ℕ) : ℝ)⁻¹) ↦
        ((rangeApproxP hD hs₀0 hs₀1 δ.2.1 δ.2.2).toClosedSimplex,
         (rangeApproxQ hD hs₀0 hs₀1 δ.2.1 δ.2.2).toClosedSimplex))
      (Filter.comap Subtype.val (𝓝 0))
      (𝓝 (rangeBoundaryP hD hs₀0.le hs₀1.le, rangeBoundaryQ hD hs₀0.le hs₀1.le)) :=
  (tendsto_approx_boundaryClosed hD ⟨0, by omega⟩ hs₀0 hs₀1).prodMk_nhds
    (tendsto_approx_boundaryClosed hD ⟨1, by omega⟩ hs₀0 hs₀1)

private lemma neBot_comap_Ioo_zero {c : ℝ} (hc : 0 < c) :
    (Filter.comap (Subtype.val : Set.Ioo (0 : ℝ) c → ℝ) (𝓝 0)).NeBot := by
  rw [Filter.comap_neBot_iff]; intro U hU
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
  let x : ℝ := min (r / 2) (c / 2)
  have hx0 : 0 < x := lt_min (half_pos hr) (half_pos hc)
  refine ⟨⟨x, hx0, lt_of_le_of_lt (min_le_right _ _) (half_lt_self hc)⟩, hsub ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx0]
  exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)

private lemma continuous_toClosedSimplex {D : ℕ} :
    Continuous (OpenSimplex.toClosedSimplex (D := D)) := by
  rw [continuous_induced_rng]
  rw [show Subtype.val ∘ OpenSimplex.toClosedSimplex (D := D) = Subtype.val by
    ext p i; simp [OpenSimplex.coe_toClosedSimplex]]
  exact continuous_subtype_val

private lemma image_closedDissim_sinkDominatedPairs {D : ℕ} (hD : 3 ≤ D) {s₀ B : ℝ}
    (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1) (F : ClosedSimplex D × ClosedSimplex D → ℝ)
    (hcont : Continuous F) (hdiag : ∀ p : ClosedSimplex D, F (p, p) = 0)
    (hnn : ∀ pq : ClosedSimplex D × ClosedSimplex D, 0 ≤ F pq)
    (hlt : ∀ pq ∈ sinkDominatedPairs D s₀, F (pq.1.toClosedSimplex, pq.2.toClosedSimplex) < B)
    (hbd : F (rangeBoundaryP hD hs₀0.le hs₀1.le, rangeBoundaryQ hD hs₀0.le hs₀1.le) = B) :
    (fun pq : OpenSimplex D × OpenSimplex D ↦ F (pq.1.toClosedSimplex, pq.2.toClosedSimplex)) ''
        sinkDominatedPairs D s₀ = Set.Ico 0 B := by
  let I := Set.Ioo (0 : ℝ) (((D - 1 : ℕ) : ℝ)⁻¹)
  let f : OpenSimplex D × OpenSimplex D → ℝ := fun pq ↦
    F (pq.1.toClosedSimplex, pq.2.toClosedSimplex)
  have _ : (Filter.comap (Subtype.val : I → ℝ) (𝓝 0)).NeBot :=
    neBot_comap_Ioo_zero (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))
  have hf_cont : Continuous f :=
    hcont.comp (continuous_toClosedSimplex.prodMap continuous_toClosedSimplex)
  have htend : Tendsto (fun δ : I ↦
      f (rangeApproxP hD hs₀0 hs₀1 δ.2.1 δ.2.2, rangeApproxQ hD hs₀0 hs₀1 δ.2.1 δ.2.2))
      (Filter.comap Subtype.val (𝓝 0)) (𝓝 B) :=
    hbd ▸ (hcont.tendsto _).comp (tendsto_rangeApprox_toClosedSimplex hD hs₀0 hs₀1)
  let p₀ : OpenSimplex D := sinkEmbed (by omega) hs₀0 hs₀1 (uniformComp (D - 1) (by omega))
  have h0_mem : 0 ∈ f '' sinkDominatedPairs D s₀ :=
    ⟨(p₀, p₀), (mem_sinkDominatedPairs_iff_of_le (by omega)).mpr ⟨by simp [p₀], by simp [p₀]⟩,
      hdiag p₀.toClosedSimplex⟩
  refine Set.Subset.antisymm (fun y ⟨x, hx, hxy⟩ ↦ hxy ▸ ⟨hnn _, hlt x hx⟩) fun y ⟨hy0, hyB⟩ ↦ ?_
  rcases eq_or_lt_of_le hy0 with rfl | hy_pos
  · exact h0_mem
  · obtain ⟨δ, hδ⟩ := (htend.eventually (Ioi_mem_nhds hyB)).exists
    by_contra hnot
    obtain ⟨w, -, hw1, hw2⟩ := ((isPreconnected_sinkDominatedPairs D s₀).image f
      hf_cont.continuousOn) (Set.Iio y) (Set.Ioi y) isOpen_Iio isOpen_Ioi
      (fun z hz ↦ lt_or_gt_of_ne fun h ↦ hnot (h ▸ hz)) ⟨0, h0_mem, hy_pos⟩
      ⟨_, ⟨_, rangeApprox_mem_sinkDominatedPairs hD hs₀0 hs₀1 δ.2.1 δ.2.2, rfl⟩, hδ⟩
    exact lt_asymm hw1 hw2

/-- **Exact cosine dissimilarity range** (`thm:range` (i)): on `sinkDominatedPairs D s₀` with
$D \ge 3$ and $0 < s_0 < 1$, the image of $1 - c(p, q)$ is
$[0, (1 - s_0)^2 / (s_0^2 + (1 - s_0)^2))$. -/
theorem image_cosineDist_sinkDominatedPairs {D : ℕ} (hD : 3 ≤ D) {s₀ : ℝ}
    (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1) :
    (fun pq : OpenSimplex D × OpenSimplex D ↦ cosineDist pq.1.1 pq.2.1) ''
        sinkDominatedPairs D s₀ = Set.Ico 0 (cosineRangeBound s₀) := by
  have hcont : Continuous (fun pq : ClosedSimplex D × ClosedSimplex D ↦
      cosineDist pq.1.1 pq.2.1) :=
    (show (fun pq : ClosedSimplex D × ClosedSimplex D ↦ cosineDist pq.1.1 pq.2.1) =
        fun pq ↦ 1 - cosineSim pq.1.1 pq.2.1 by ext pq; exact cosineDist_def _ _) ▸
      continuous_const.sub continuous_cosineSim_closed
  simpa [OpenSimplex.coe_toClosedSimplex] using
    image_closedDissim_sinkDominatedPairs hD hs₀0 hs₀1 (fun pq ↦ cosineDist pq.1.1 pq.2.1) hcont
      (fun p ↦ cosineDist_self p.val_ne_zero)
      (fun pq ↦ cosineDist_nonneg pq.1.val_ne_zero pq.2.val_ne_zero)
      (fun pq hpq ↦ by
        rcases (mem_sinkDominatedPairs_iff_of_le (by omega)).mp hpq with ⟨hp, hq⟩
        simpa using cosineDist_lt_of_sinkDominated hD hs₀0 hp hq)
      (cosineDist_rangeBoundary hD hs₀0.le hs₀1.le)

/-- **Exact Euclidean distance range** (`thm:range` (i)): on `sinkDominatedPairs D s₀` with
$D \ge 3$ and $0 < s_0 < 1$, the image of $\|p - q\|_2$ is $[0, \sqrt{2}(1 - s_0))$. -/
theorem image_euclidDist_sinkDominatedPairs {D : ℕ} (hD : 3 ≤ D) {s₀ : ℝ}
    (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1) :
    (fun pq : OpenSimplex D × OpenSimplex D ↦ euclidDist pq.1.1 pq.2.1) ''
        sinkDominatedPairs D s₀ = Set.Ico 0 (Real.sqrt 2 * (1 - s₀)) := by
  simpa [OpenSimplex.coe_toClosedSimplex] using
    image_closedDissim_sinkDominatedPairs hD hs₀0 hs₀1 (fun pq ↦ euclidDist pq.1.1 pq.2.1)
      (continuous_euclidDist.comp (continuous_subtype_val.prodMap continuous_subtype_val))
      (fun p ↦ by simp [euclidDist_def]) (fun pq ↦ by rw [euclidDist_def]; exact norm_nonneg _)
      (fun pq hpq ↦ by
        rcases (mem_sinkDominatedPairs_iff_of_le (by omega)).mp hpq with ⟨hp, hq⟩
        simpa using euclidDist_lt_of_sinkDominated hD hp hq)
      (euclidDist_rangeBoundary hD hs₀0.le hs₀1.le)

/-- **Exact Jensen–Shannon divergence range** (`thm:range` (i)): on `sinkDominatedPairs D s₀` with
$D \ge 3$ and $0 < s_0 < 1$, the image of $\mathrm{JS}(p, q)$ is $[0, (1 - s_0) \log 2)$. -/
theorem image_jsDiv_sinkDominatedPairs {D : ℕ} (hD : 3 ≤ D) {s₀ : ℝ}
    (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1) :
    (fun pq : OpenSimplex D × OpenSimplex D ↦ jsDiv pq.1.toClosedSimplex pq.2.toClosedSimplex) ''
        sinkDominatedPairs D s₀ = Set.Ico 0 ((1 - s₀) * Real.log 2) :=
  image_closedDissim_sinkDominatedPairs hD hs₀0 hs₀1 (fun pq ↦ jsDiv pq.1 pq.2) continuous_jsDiv
    jsDiv_self (fun pq ↦ jsDiv_nonneg pq.1 pq.2)
    (fun pq hpq ↦ by
      rcases (mem_sinkDominatedPairs_iff_of_le (by omega)).mp hpq with ⟨hp, hq⟩
      exact jsDiv_lt_of_sinkDominated (by omega) hs₀0.le hp hq)
    (jsDiv_rangeBoundary hD hs₀0 hs₀1)

/-- **Exact supremum of cosine dissimilarity** on `sinkDominatedPairs D s₀`. -/
theorem sSup_cosineDist_sinkDominatedPairs {D : ℕ} (hD : 3 ≤ D) {s₀ : ℝ}
    (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1) :
    sSup ((fun pq : OpenSimplex D × OpenSimplex D ↦ cosineDist pq.1.1 pq.2.1) ''
        sinkDominatedPairs D s₀) = cosineRangeBound s₀ := by
  rw [image_cosineDist_sinkDominatedPairs hD hs₀0 hs₀1, cosineRangeBound_def]
  exact csSup_Ico (div_pos (pow_pos (sub_pos.mpr hs₀1) 2) (sq_add_one_sub_sq_pos s₀))
/-- **Exact supremum of Euclidean distance** on `sinkDominatedPairs D s₀`. -/
theorem sSup_euclidDist_sinkDominatedPairs {D : ℕ} (hD : 3 ≤ D) {s₀ : ℝ}
    (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1) :
    sSup ((fun pq : OpenSimplex D × OpenSimplex D ↦ euclidDist pq.1.1 pq.2.1) ''
        sinkDominatedPairs D s₀) = Real.sqrt 2 * (1 - s₀) := by
  rw [image_euclidDist_sinkDominatedPairs hD hs₀0 hs₀1]
  exact csSup_Ico (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (sub_pos.mpr hs₀1))
/-- **Exact supremum of Jensen–Shannon divergence** on `sinkDominatedPairs D s₀`. -/
theorem sSup_jsDiv_sinkDominatedPairs {D : ℕ} (hD : 3 ≤ D) {s₀ : ℝ}
    (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1) :
    sSup ((fun pq : OpenSimplex D × OpenSimplex D ↦
        jsDiv pq.1.toClosedSimplex pq.2.toClosedSimplex) '' sinkDominatedPairs D s₀) =
      (1 - s₀) * Real.log 2 := by
  rw [image_jsDiv_sinkDominatedPairs hD hs₀0 hs₀1]
  exact csSup_Ico (mul_pos (sub_pos.mpr hs₀1) (Real.log_pos (by norm_num)))

/-- Nonattainment of the cosine supremum on `sinkDominatedPairs D s₀`. -/
theorem cosineRangeBound_notMem_image {D : ℕ} (hD : 3 ≤ D) {s₀ : ℝ}
    (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1) :
    cosineRangeBound s₀ ∉ (fun pq : OpenSimplex D × OpenSimplex D ↦ cosineDist pq.1.1 pq.2.1) ''
      sinkDominatedPairs D s₀ := by
  rw [image_cosineDist_sinkDominatedPairs hD hs₀0 hs₀1]; simp
/-- Nonattainment of the Euclidean supremum on `sinkDominatedPairs D s₀`. -/
theorem euclidRangeBound_notMem_image {D : ℕ} (hD : 3 ≤ D) {s₀ : ℝ}
    (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1) :
    Real.sqrt 2 * (1 - s₀) ∉
      (fun pq : OpenSimplex D × OpenSimplex D ↦ euclidDist pq.1.1 pq.2.1) ''
        sinkDominatedPairs D s₀ := by
  rw [image_euclidDist_sinkDominatedPairs hD hs₀0 hs₀1]; simp
/-- Nonattainment of the Jensen–Shannon supremum on `sinkDominatedPairs D s₀`. -/
theorem jsRangeBound_notMem_image {D : ℕ} (hD : 3 ≤ D) {s₀ : ℝ}
    (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1) :
    (1 - s₀) * Real.log 2 ∉ (fun pq : OpenSimplex D × OpenSimplex D ↦
      jsDiv pq.1.toClosedSimplex pq.2.toClosedSimplex) '' sinkDominatedPairs D s₀ := by
  rw [image_jsDiv_sinkDominatedPairs hD hs₀0 hs₀1]; simp

/-- The cosine dynamic-range width tends to `0` as $s_0 \uparrow 1$. -/
theorem tendsto_cosineRangeBound_nhdsWithin_one :
    Tendsto cosineRangeBound (𝓝[<] 1) (𝓝 0) := by
  have hcont : Continuous cosineRangeBound := by
    have hfun : cosineRangeBound = fun s₀ ↦ (1 - s₀) ^ 2 / (s₀ ^ 2 + (1 - s₀) ^ 2) := by
      ext s₀; exact cosineRangeBound_def s₀
    rw [hfun]; exact ((continuous_const.sub continuous_id).pow 2).div
      ((continuous_id.pow 2).add ((continuous_const.sub continuous_id).pow 2))
      fun s₀ ↦ (sq_add_one_sub_sq_pos s₀).ne'
  exact (show cosineRangeBound 1 = 0 by simp [cosineRangeBound_def]) ▸
    hcont.continuousWithinAt.tendsto
/-- The Euclidean dynamic-range width $\sqrt{2}(1 - s_0)$ tends to `0` as $s_0 \uparrow 1$. -/
theorem tendsto_euclidRangeBound_nhdsWithin_one :
    Tendsto (fun s₀ : ℝ ↦ Real.sqrt 2 * (1 - s₀)) (𝓝[<] 1) (𝓝 0) := by
  have hc : Continuous (fun s₀ : ℝ ↦ Real.sqrt 2 * (1 - s₀)) :=
    continuous_const.mul (continuous_const.sub continuous_id)
  simpa using hc.continuousWithinAt (x := 1) (s := Set.Iio 1) |>.tendsto
/-- The Jensen–Shannon dynamic-range width $(1 - s_0) \log 2$ tends to `0` as $s_0 \uparrow 1$. -/
theorem tendsto_jsRangeBound_nhdsWithin_one :
    Tendsto (fun s₀ : ℝ ↦ (1 - s₀) * Real.log 2) (𝓝[<] 1) (𝓝 0) := by
  have hc : Continuous (fun s₀ : ℝ ↦ (1 - s₀) * Real.log 2) :=
    (continuous_const.sub continuous_id).mul continuous_const
  simpa using hc.continuousWithinAt (x := 1) (s := Set.Iio 1) |>.tendsto
/-- Ratio limit $((1 - s_0)^2 / (s_0^2 + (1 - s_0)^2)) / (1 - s_0)^2 \to 1$ as
$s_0 \uparrow 1$. -/
theorem tendsto_cosineRangeBound_div_sq_nhdsWithin_one :
    Tendsto (fun s₀ : ℝ ↦ cosineRangeBound s₀ / (1 - s₀) ^ 2) (𝓝[<] 1) (𝓝 1) := by
  have heq : (fun s₀ : ℝ ↦ cosineRangeBound s₀ / (1 - s₀) ^ 2) =ᶠ[𝓝[<] 1]
      fun s₀ : ℝ ↦ (s₀ ^ 2 + (1 - s₀) ^ 2)⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with s₀ hs₀
    rw [cosineRangeBound_def]
    field_simp [(sub_pos.mpr hs₀).ne', (sq_add_one_sub_sq_pos s₀).ne']
  have hcont : Continuous (fun s₀ : ℝ ↦ (s₀ ^ 2 + (1 - s₀) ^ 2)⁻¹) :=
    ((continuous_id.pow 2).add ((continuous_const.sub continuous_id).pow 2)).inv₀
      fun s₀ ↦ (sq_add_one_sub_sq_pos s₀).ne'
  exact (show Tendsto (fun s₀ : ℝ ↦ (s₀ ^ 2 + (1 - s₀) ^ 2)⁻¹) (𝓝[<] 1) (𝓝 1) by
    simpa using hcont.continuousWithinAt (x := 1) (s := Set.Iio 1) |>.tendsto).congr' heq.symm
/-- **Quadratic asymptotic scaling of the cosine band** (`thm:range` (i)):
$(1 - s_0)^2 / (s_0^2 + (1 - s_0)^2) \sim (1 - s_0)^2$ as $s_0 \uparrow 1$. -/
theorem isEquivalent_cosineRangeBound :
    cosineRangeBound ~[𝓝[<] 1] fun s₀ : ℝ ↦ (1 - s₀) ^ 2 :=
  Asymptotics.isEquivalent_of_tendsto_one tendsto_cosineRangeBound_div_sq_nhdsWithin_one

/-- **Combined statement of dynamic-range collapse** (`thm:range` (i), `appendix.tex:1829-1881`):
for $D \ge 3$ and $s_0 \in (\frac{1}{2}, 1)$, all three strict and coarse upper bounds hold on
`sinkDominatedPairs D s₀`, and the attainable values fill the exact half-open intervals $[0, B)$
with nonattained suprema $B$. -/
theorem dynamic_range_collapse {D : ℕ} (hD : 3 ≤ D) {s₀ : ℝ}
    (hs₀ : 1 / 2 < s₀) (hs₀1 : s₀ < 1) :
    (∀ pq ∈ sinkDominatedPairs D s₀,
      cosineDist pq.1.1 pq.2.1 < cosineRangeBound s₀ ∧
        cosineRangeBound s₀ ≤ ((1 - s₀) / s₀) ^ 2 ∧
        euclidDist pq.1.1 pq.2.1 < Real.sqrt 2 * (1 - s₀) ∧
        Real.sqrt 2 * (1 - s₀) ≤ Real.sqrt 5 * (1 - s₀) ∧
        jsDiv pq.1.toClosedSimplex pq.2.toClosedSimplex < (1 - s₀) * Real.log 2 ∧
        (1 - s₀) * Real.log 2 ≤ (3 / 2) * (1 - s₀)) ∧
    (fun pq : OpenSimplex D × OpenSimplex D ↦ cosineDist pq.1.1 pq.2.1) ''
        sinkDominatedPairs D s₀ = Set.Ico 0 (cosineRangeBound s₀) ∧
    (fun pq : OpenSimplex D × OpenSimplex D ↦ euclidDist pq.1.1 pq.2.1) ''
        sinkDominatedPairs D s₀ = Set.Ico 0 (Real.sqrt 2 * (1 - s₀)) ∧
    (fun pq : OpenSimplex D × OpenSimplex D ↦ jsDiv pq.1.toClosedSimplex pq.2.toClosedSimplex) ''
        sinkDominatedPairs D s₀ = Set.Ico 0 ((1 - s₀) * Real.log 2) := by
  have hs₀0 : 0 < s₀ := by linarith
  refine ⟨fun pq hpq ↦ ?_, image_cosineDist_sinkDominatedPairs hD hs₀0 hs₀1,
    image_euclidDist_sinkDominatedPairs hD hs₀0 hs₀1, image_jsDiv_sinkDominatedPairs hD hs₀0 hs₀1⟩
  rcases (mem_sinkDominatedPairs_iff_of_le (by omega)).mp hpq with ⟨hp, hq⟩
  exact ⟨cosineDist_lt_of_sinkDominated hD hs₀0 hp hq, cosineRangeBound_le_coarse hs₀0,
    euclidDist_lt_of_sinkDominated hD hp hq, euclidRangeBound_le_coarse hs₀1.le,
    jsDiv_lt_of_sinkDominated (by omega) hs₀0.le hp hq, jsRangeBound_le_coarse hs₀1.le⟩

/-! ### Content-preserving sink-mass transformations (`thm:range` (ii)) -/

/-- Content-preserving sink-mass transformation $T_t r := (t, (1 - t) r') \in \mathcal{S}^D$ for
$D \ge 2$ and $t \in (0, 1)$, replacing the sink mass of $r$ by $t$ while keeping $r' = R_0(r)$
fixed. -/
noncomputable def sinkTransform {D : ℕ} (hD : 2 ≤ D) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (r : OpenSimplex D) : OpenSimplex D := sinkEmbed hD ht0 ht1 (sinkDrop hD r)
/-- Definition of `sinkTransform`. -/
theorem sinkTransform_def {D : ℕ} (hD : 2 ≤ D) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (r : OpenSimplex D) :
    sinkTransform hD ht0 ht1 r = sinkEmbed hD ht0 ht1 (sinkDrop hD r) := by rw [sinkTransform]
/-- Designated sink coordinate of `sinkTransform hD ht0 ht1 r` equals `t`. -/
@[simp] theorem sinkTransform_zero {D : ℕ} (hD : 2 ≤ D) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (r : OpenSimplex D) : (sinkTransform hD ht0 ht1 r).1 ⟨0, by omega⟩ = t := by
  rw [sinkTransform_def, sinkEmbed_zero]
/-- Content coordinate formula for `sinkTransform`. -/
@[simp] theorem sinkTransform_content {D : ℕ} (hD : 2 ≤ D) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (r : OpenSimplex D) (j : Fin (D - 1)) :
    (sinkTransform hD ht0 ht1 r).1 (contentIdx hD j) = (1 - t) * (sinkDrop hD r).1 j := by
  rw [sinkTransform_def, sinkEmbed_content]
/-- `sinkDrop` recovers the original content composition `(T_t r)' = r'`. -/
@[simp] theorem sinkDrop_sinkTransform {D : ℕ} (hD : 2 ≤ D) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (r : OpenSimplex D) : sinkDrop hD (sinkTransform hD ht0 ht1 r) = sinkDrop hD r := by
  rw [sinkTransform_def, sinkDrop_sinkEmbed]
/-- Transforming a composition to its own sink mass is the identity. -/
@[simp] theorem sinkTransform_self {D : ℕ} (hD : 2 ≤ D) (r : OpenSimplex D) :
    sinkTransform hD (r.pos ⟨0, by omega⟩) (r.lt_one hD ⟨0, by omega⟩) r = r := by
  rw [sinkTransform_def, sinkEmbed_sinkDrop]

/-- **Pairwise content-distance invariance** (`thm:range` (ii)):
$d_A^\perp(T_t r, T_\tau z) = d_A^\perp(r, z)$ for all $r, z \in \mathcal{S}^D$ and
$t, \tau \in (0, 1)$. -/
@[simp] theorem dAc_sinkTransform {D : ℕ} (hD : 2 ≤ D) {t τ : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (r z : OpenSimplex D) :
    dAc hD (sinkTransform hD ht0 ht1 r) (sinkTransform hD hτ0 hτ1 z) = dAc hD r z := by
  rw [dAc_def, dAc_def, sinkDrop_sinkTransform, sinkDrop_sinkTransform]
/-- **Content-concentration invariance** (`thm:range` (ii)):
$C_A^\perp(T_t r) = C_A^\perp(r)$ for all $r \in \mathcal{S}^D$ and $t \in (0, 1)$. -/
@[simp] theorem CAc_sinkTransform {D : ℕ} (hD : 2 ≤ D) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (r : OpenSimplex D) : CAc hD (sinkTransform hD ht0 ht1 r) = CAc hD r := by
  rw [CAc_def, CAc_def, sinkDrop_sinkTransform]
/-- **Family content-distance matrix invariance** (`thm:range` (ii)): composition-specific sink
transformations $T_{t_i} r^{(i)}$ leave the entire $d_A^\perp$ dissimilarity matrix unchanged. -/
theorem dAc_matrix_sinkTransform {D : ℕ} (hD : 2 ≤ D) {ι : Type*} (r : ι → OpenSimplex D)
    {t : ι → ℝ} (ht0 : ∀ i, 0 < t i) (ht1 : ∀ i, t i < 1) :
    Matrix.of (fun i j ↦ dAc hD (sinkTransform hD (ht0 i) (ht1 i) (r i))
        (sinkTransform hD (ht0 j) (ht1 j) (r j))) =
      Matrix.of (fun i j ↦ dAc hD (r i) (r j)) := by ext i j; simp
/-- **Family content-concentration invariance** (`thm:range` (ii)): composition-specific sink
transformations $T_{t_i} r^{(i)}$ leave all $C_A^\perp$ dispersion values unchanged. -/
theorem CAc_family_sinkTransform {D : ℕ} (hD : 2 ≤ D) {ι : Type*} (r : ι → OpenSimplex D)
    {t : ι → ℝ} (ht0 : ∀ i, 0 < t i) (ht1 : ∀ i, t i < 1) :
    (fun i ↦ CAc hD (sinkTransform hD (ht0 i) (ht1 i) (r i))) = fun i ↦ CAc hD (r i) := by
  ext i; simp
/-- **Strict sink-strengthening with unchanged content geometry** (`thm:range` (ii),
`appendix.tex:1918-1920`): choosing $r^{(i)}_0 < t_i < 1$ strictly increases every designated
sink mass while leaving all pairwise $d_A^\perp$ values and all $C_A^\perp$ concentrations
unchanged. -/
theorem sinkTransform_strict_strengthening {D : ℕ} (hD : 2 ≤ D) {ι : Type*}
    (r : ι → OpenSimplex D) {t : ι → ℝ} (hlt : ∀ i, (r i).1 ⟨0, by omega⟩ < t i)
    (ht1 : ∀ i, t i < 1) :
    let ht0 : ∀ i, 0 < t i := fun i ↦ ((r i).pos ⟨0, by omega⟩).trans (hlt i)
    (∀ i, (r i).1 ⟨0, by omega⟩ < (sinkTransform hD (ht0 i) (ht1 i) (r i)).1 ⟨0, by omega⟩) ∧
      Matrix.of (fun i j ↦ dAc hD (sinkTransform hD (ht0 i) (ht1 i) (r i))
          (sinkTransform hD (ht0 j) (ht1 j) (r j))) =
        Matrix.of (fun i j ↦ dAc hD (r i) (r j)) ∧
      (fun i ↦ CAc hD (sinkTransform hD (ht0 i) (ht1 i) (r i))) = fun i ↦ CAc hD (r i) :=
  ⟨fun i ↦ by rw [sinkTransform_zero]; exact hlt i,
    dAc_matrix_sinkTransform hD r _ ht1, CAc_family_sinkTransform hD r _ ht1⟩

end Papers.arxiv_2608_14712
end
