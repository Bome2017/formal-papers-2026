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

public import Papers.arxiv_2608_14712.Characterization
public import Papers.arxiv_2608_14712.QuotientCharacterization
public import Papers.arxiv_2608_14712.TableOneWitness
public import Papers.arxiv_2608_14712.TripleSimplexMeasure

import Mathlib.Basic.Real.Basic

/-!
# Sink-Driven Ranking Reversal and Scope of Aitchison Diagnostics

Formalizes Theorem 1 (`thm:reversal`, parts (i)–(iv)) and the Aitchison scope remark in
`app:incoherence`: cosine similarity, Jensen–Shannon divergence, and Euclidean distance
simultaneously reverse pairwise rankings under sink removal on a nonempty open set of positive
$3(D - 1)$-dimensional measure, while $d_A^\perp$ induces an isometry on
$\mathcal{S}^D / {\sim_0} \cong (\mathcal{S}^{D-1}, d_A)$ and full $d_A$ flips above $s_A$.

## Main declarations

* `reversal_part_one`, `simplexMetric_sinkDrop_reversal`, `metricSpace_sinkDrop_reversal`:
  sink-removed identities and strict rankings (`thm:reversal` (i)).
* `reversalThreshold`, `reversalThreshold_mem_Ioo`, `reversal_part_two`: uniform threshold
  $s_\ast(\pi, s') \in (s', 1)$ and simultaneous ranking reversal (`thm:reversal` (ii)).
* `reversalTripleSet`, `isOpen_reversalTripleSet`,
  `pos_euclideanHausdorffMeasure_reversalTripleSet`: openness and positive $3(D - 1)$-measure.
* `QuotientSimplex`, `quotientSimplexIsoEquiv`, `aitchisonCutoff`,
  `dA_sinkEmbed_cutoff_trichotomy`: quotient isometry and full $d_A$ cutoff (`thm:reversal` (iv)).

## Source correspondence
Formalizes `thm:reversal` (`main.tex:118-125`, `appendix.tex:51-410`) and the scope remark
(`appendix.tex:412-442`) in `arXiv:2608.14712v1`, using standard Lean axioms.

## Formalization notes
None.
-/

public section
namespace Papers.arxiv_2608_14712
open MeasureTheory Filter Topology
open scoped InnerProductSpace

/-! ### Geometry of permuted content compositions -/

/-- Coordinate permutations preserve the squared Euclidean norm on `OpenSimplex m`. -/
theorem norm_sq_permuteComp {m : ℕ} (τ : Equiv.Perm (Fin m)) (π : OpenSimplex m) :
    ‖(permuteComp τ π).1‖ ^ 2 = ‖π.1‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp_rw [permuteComp_apply]; exact Equiv.sum_comp τ⁻¹ (fun i ↦ (π.1 i) ^ 2)
/-- Coordinate permutations preserve the Euclidean norm on `OpenSimplex m`. -/
@[simp] theorem norm_permuteComp {m : ℕ} (τ : Equiv.Perm (Fin m)) (π : OpenSimplex m) :
    ‖(permuteComp τ π).1‖ = ‖π.1‖ := by
  nlinarith [norm_sq_permuteComp τ π, norm_nonneg (permuteComp τ π).1, norm_nonneg π.1]
/-- Every composition in `OpenSimplex m` with $2 \le m$ satisfies $\|\pi\|_2^2 < 1$. -/
theorem norm_sq_lt_one_of_two_le {m : ℕ} (hm : 2 ≤ m) (π : OpenSimplex m) : ‖π.1‖ ^ 2 < 1 := by
  calc ‖π.1‖ ^ 2 = ∑ i, (π.1 i) ^ 2 := EuclideanSpace.real_norm_sq_eq _
    _ < ∑ i, π.1 i := Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        fun i _ ↦ by nlinarith [π.pos i, π.lt_one hm i]
    _ = 1 := π.sum_eq_one
/-- Inner product of any open-simplex composition with a permutation of itself is positive. -/
theorem inner_permuteComp_pos {m : ℕ} (τ : Equiv.Perm (Fin m)) (π : OpenSimplex m) :
    0 < ⟪π.1, (permuteComp τ π).1⟫_ℝ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_pos (fun i _ ↦ ?_) ⟨⟨0, π.one_le_dim⟩, Finset.mem_univ _⟩
  simp only [permuteComp_apply, RCLike.inner_apply, conj_trivial]
  exact mul_pos (π.pos _) (π.pos _)
/-- Squared Euclidean distance between $\pi$ and $\tau\pi$. -/
theorem norm_sub_permuteComp_sq {m : ℕ} (τ : Equiv.Perm (Fin m)) (π : OpenSimplex m) :
    ‖π.1 - (permuteComp τ π).1‖ ^ 2 = 2 * (‖π.1‖ ^ 2 - ⟪π.1, (permuteComp τ π).1⟫_ℝ) := by
  rw [norm_sub_sq_real, norm_sq_permuteComp]; ring
/-- For a nontrivial permutation $\tau\pi \ne \pi$, $\langle\pi,\tau\pi\rangle < \|\pi\|_2^2$. -/
theorem inner_permuteComp_lt_norm_sq {m : ℕ} {π : OpenSimplex m} {τ : Equiv.Perm (Fin m)}
    (hτ : permuteComp τ π ≠ π) : ⟪π.1, (permuteComp τ π).1⟫_ℝ < ‖π.1‖ ^ 2 := by
  have hne : π.1 - (permuteComp τ π).1 ≠ 0 := fun h0 ↦ hτ (Subtype.ext (sub_eq_zero.mp h0).symm)
  have hpos : 0 < ‖π.1 - (permuteComp τ π).1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  rw [norm_sub_permuteComp_sq] at hpos; linarith

/-! ### Part (i): Sink-removed identities and strict rankings -/

/-- Sink-removed identities $R_0(p_s) = R_0(q) = \pi$ and $R_0(r_{s,\tau}) = \tau\pi \ne \pi$. -/
theorem sinkDrop_reversal_identities {D : ℕ} (hD : 3 ≤ D) {s' s : ℝ} (hs'0 : 0 < s')
    (hs'1 : s' < 1) (hs_gt : s' < s) (hs1 : s < 1) (π : OpenSimplex (D - 1))
    {τ : Equiv.Perm (Fin (D - 1))} (hτ : permuteComp τ π ≠ π) :
    let hs0 : 0 < s := lt_trans hs'0 hs_gt
    sinkDrop (by omega) (sinkEmbed (by omega) hs0 hs1 π) = π ∧
    sinkDrop (by omega) (sinkEmbed (by omega) hs'0 hs'1 π) = π ∧
    sinkDrop (by omega) (sinkEmbed (by omega) hs0 hs1 (permuteComp τ π)) = permuteComp τ π ∧
    sinkDrop (by omega) (sinkEmbed (by omega) hs0 hs1 π) ≠
      sinkDrop (by omega) (sinkEmbed (by omega) hs0 hs1 (permuteComp τ π)) := by
  refine ⟨sinkDrop_sinkEmbed _ _ _ _, sinkDrop_sinkEmbed _ _ _ _, sinkDrop_sinkEmbed _ _ _ _, ?_⟩
  rw [sinkDrop_sinkEmbed, sinkDrop_sinkEmbed]; exact hτ.symm
/-- Sink-removed cosine similarity $c(R_0(p_s), R_0(q)) = 1$. -/
theorem cosineSim_sinkDrop_reversal_same {D : ℕ} (hD : 3 ≤ D) {s' s : ℝ} (hs'0 : 0 < s')
    (hs'1 : s' < 1) (hs0 : 0 < s) (hs1 : s < 1) (π : OpenSimplex (D - 1)) :
    cosineSim (sinkDrop (by omega) (sinkEmbed (by omega) hs0 hs1 π)).1
      (sinkDrop (by omega) (sinkEmbed (by omega) hs'0 hs'1 π)).1 = 1 := by
  rw [sinkDrop_sinkEmbed, sinkDrop_sinkEmbed]; exact cosineSim_self π.val_ne_zero
/-- Sink-removed cosine similarity $c(R_0(p_s), R_0(r_{s,\tau}))$ in terms of $\pi$ and $\tau$. -/
theorem cosineSim_sinkDrop_reversal_perm {D : ℕ} (hD : 3 ≤ D) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (π : OpenSimplex (D - 1)) (τ : Equiv.Perm (Fin (D - 1))) :
    cosineSim (sinkDrop (by omega) (sinkEmbed (by omega) hs0 hs1 π)).1
      (sinkDrop (by omega) (sinkEmbed (by omega) hs0 hs1 (permuteComp τ π))).1 =
      ⟪π.1, (permuteComp τ π).1⟫_ℝ / ‖π.1‖ ^ 2 := by
  rw [sinkDrop_sinkEmbed, sinkDrop_sinkEmbed, cosineSim_def, norm_permuteComp, sq]
/-- Strict sink-removed cosine ranking $c(R_0(p_s), R_0(r_{s,\tau})) < c(R_0(p_s), R_0(q))$. -/
theorem cosineSim_sinkDrop_reversal_lt {D : ℕ} (hD : 3 ≤ D) {s' s : ℝ} (hs'0 : 0 < s')
    (hs'1 : s' < 1) (hs0 : 0 < s) (hs1 : s < 1) (π : OpenSimplex (D - 1))
    {τ : Equiv.Perm (Fin (D - 1))} (hτ : permuteComp τ π ≠ π) :
    cosineSim (sinkDrop (by omega) (sinkEmbed (by omega) hs0 hs1 π)).1
        (sinkDrop (by omega) (sinkEmbed (by omega) hs0 hs1 (permuteComp τ π))).1 <
      cosineSim (sinkDrop (by omega) (sinkEmbed (by omega) hs0 hs1 π)).1
        (sinkDrop (by omega) (sinkEmbed (by omega) hs'0 hs'1 π)).1 := by
  rw [cosineSim_sinkDrop_reversal_perm hD, cosineSim_sinkDrop_reversal_same hD,
    div_lt_one (sq_pos_of_pos π.norm_pos)]; exact inner_permuteComp_lt_norm_sq hτ
/-- Strict sink-removed Jensen–Shannon ranking (`thm:reversal` (i)). -/
theorem jsDiv_sinkDrop_reversal_lt {D : ℕ} (hD : 3 ≤ D) {s' s : ℝ} (hs'0 : 0 < s')
    (hs'1 : s' < 1) (hs0 : 0 < s) (hs1 : s < 1) (π : OpenSimplex (D - 1))
    {τ : Equiv.Perm (Fin (D - 1))} (hτ : permuteComp τ π ≠ π) :
    jsDiv (sinkDrop (by omega) (sinkEmbed (by omega) hs0 hs1 π)).toClosedSimplex
        (sinkDrop (by omega) (sinkEmbed (by omega) hs'0 hs'1 π)).toClosedSimplex = 0 ∧
      0 < jsDiv (sinkDrop (by omega) (sinkEmbed (by omega) hs0 hs1 π)).toClosedSimplex
        (sinkDrop (by omega)
          (sinkEmbed (by omega) hs0 hs1 (permuteComp τ π))).toClosedSimplex := by
  rw [sinkDrop_sinkEmbed, sinkDrop_sinkEmbed, sinkDrop_sinkEmbed]
  refine ⟨jsDiv_self _, lt_of_le_of_ne (jsDiv_nonneg _ _) fun h0 ↦ hτ ?_⟩
  exact (OpenSimplex.toClosedSimplex_injective ((jsDiv_eq_zero_iff _ _).mp h0.symm)).symm
/-- Strict sink-removed Euclidean ranking (`thm:reversal` (i)). -/
theorem euclidDist_sinkDrop_reversal_lt {D : ℕ} (hD : 3 ≤ D) {s' s : ℝ} (hs'0 : 0 < s')
    (hs'1 : s' < 1) (hs0 : 0 < s) (hs1 : s < 1) (π : OpenSimplex (D - 1))
    {τ : Equiv.Perm (Fin (D - 1))} (hτ : permuteComp τ π ≠ π) :
    euclidDist (sinkDrop (by omega) (sinkEmbed (by omega) hs0 hs1 π)).1
        (sinkDrop (by omega) (sinkEmbed (by omega) hs'0 hs'1 π)).1 = 0 ∧
      0 < euclidDist (sinkDrop (by omega) (sinkEmbed (by omega) hs0 hs1 π)).1
        (sinkDrop (by omega) (sinkEmbed (by omega) hs0 hs1 (permuteComp τ π))).1 := by
  rw [sinkDrop_sinkEmbed, sinkDrop_sinkEmbed, sinkDrop_sinkEmbed, euclidDist_def, euclidDist_def,
    sub_self, norm_zero]
  exact ⟨rfl, norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hτ (Subtype.ext h.symm))⟩
/-- Strict sink-removed ranking under every `IsSimplexMetric` on $\mathcal{S}^{D-1}$. -/
theorem simplexMetric_sinkDrop_reversal {D : ℕ} (hD : 3 ≤ D) {s' s : ℝ} (hs'0 : 0 < s')
    (hs'1 : s' < 1) (hs0 : 0 < s) (hs1 : s < 1) (π : OpenSimplex (D - 1))
    {τ : Equiv.Perm (Fin (D - 1))} (hτ : permuteComp τ π ≠ π)
    {δ : OpenSimplex (D - 1) → OpenSimplex (D - 1) → ℝ} (hδ : IsSimplexMetric δ) :
    δ (sinkDrop (by omega) (sinkEmbed (by omega) hs0 hs1 π))
        (sinkDrop (by omega) (sinkEmbed (by omega) hs'0 hs'1 π)) = 0 ∧
      0 < δ (sinkDrop (by omega) (sinkEmbed (by omega) hs0 hs1 π))
        (sinkDrop (by omega) (sinkEmbed (by omega) hs0 hs1 (permuteComp τ π))) := by
  have h0 := hδ.self π; rw [isSimplexMetric_iff] at hδ
  rw [sinkDrop_sinkEmbed, sinkDrop_sinkEmbed, sinkDrop_sinkEmbed]
  exact ⟨h0, lt_of_le_of_ne (hδ.1 _ _) fun heq ↦ hτ ((hδ.2.1 _ _).mp heq.symm).symm⟩
/-- Strict sink-removed ranking under every `MetricSpace` on $\mathcal{S}^{D-1}$. -/
theorem metricSpace_sinkDrop_reversal {D : ℕ} (hD : 3 ≤ D) {s' s : ℝ} (hs'0 : 0 < s')
    (hs'1 : s' < 1) (hs0 : 0 < s) (hs1 : s < 1) (π : OpenSimplex (D - 1))
    {τ : Equiv.Perm (Fin (D - 1))} (hτ : permuteComp τ π ≠ π)
    (m : MetricSpace (OpenSimplex (D - 1))) :
    @dist _ m.toDist (sinkDrop (by omega) (sinkEmbed (by omega) hs0 hs1 π))
        (sinkDrop (by omega) (sinkEmbed (by omega) hs'0 hs'1 π)) = 0 ∧
      0 < @dist _ m.toDist (sinkDrop (by omega) (sinkEmbed (by omega) hs0 hs1 π))
        (sinkDrop (by omega) (sinkEmbed (by omega) hs0 hs1 (permuteComp τ π))) := by
  rw [sinkDrop_sinkEmbed, sinkDrop_sinkEmbed, sinkDrop_sinkEmbed]
  exact ⟨@dist_self _ m.toPseudoMetricSpace π, @dist_pos _ m _ _ |>.mpr hτ.symm⟩

/-- **Sink-removed strict distance ordering** (`thm:reversal` (i)): after sink removal, $q$ is
strictly closer to $p_s$ than $r_{s,\tau}$ under cosine, JS, Euclidean, and every metric on
$\mathcal{S}^{D-1}$. -/
theorem reversal_part_one {D : ℕ} (hD : 3 ≤ D) {s' s : ℝ} (hs'0 : 0 < s') (hs'1 : s' < 1)
    (hs_gt : s' < s) (hs1 : s < 1) (π : OpenSimplex (D - 1))
    {τ : Equiv.Perm (Fin (D - 1))} (hτ : permuteComp τ π ≠ π) :
    let hs0 : 0 < s := lt_trans hs'0 hs_gt
    let p_s := sinkEmbed (by omega) hs0 hs1 π; let q := sinkEmbed (by omega) hs'0 hs'1 π
    let r_s := sinkEmbed (by omega) hs0 hs1 (permuteComp τ π)
    sinkDrop (by omega) p_s = π ∧ sinkDrop (by omega) q = π ∧
    sinkDrop (by omega) r_s = permuteComp τ π ∧
    cosineSim (sinkDrop (by omega) p_s).1 (sinkDrop (by omega) r_s).1 <
      cosineSim (sinkDrop (by omega) p_s).1 (sinkDrop (by omega) q).1 ∧
    jsDiv (sinkDrop (by omega) p_s).toClosedSimplex (sinkDrop (by omega) q).toClosedSimplex <
      jsDiv (sinkDrop (by omega) p_s).toClosedSimplex (sinkDrop (by omega) r_s).toClosedSimplex ∧
    euclidDist (sinkDrop (by omega) p_s).1 (sinkDrop (by omega) q).1 <
      euclidDist (sinkDrop (by omega) p_s).1 (sinkDrop (by omega) r_s).1 ∧
    ∀ m : MetricSpace (OpenSimplex (D - 1)),
      @dist _ m.toDist (sinkDrop (by omega) p_s) (sinkDrop (by omega) q) <
        @dist _ m.toDist (sinkDrop (by omega) p_s) (sinkDrop (by omega) r_s) := by
  intro hs0 p_s q r_s
  have hjs := jsDiv_sinkDrop_reversal_lt hD hs'0 hs'1 hs0 hs1 π hτ
  have heu := euclidDist_sinkDrop_reversal_lt hD hs'0 hs'1 hs0 hs1 π hτ
  refine ⟨sinkDrop_sinkEmbed _ _ _ _, sinkDrop_sinkEmbed _ _ _ _, sinkDrop_sinkEmbed _ _ _ _,
    cosineSim_sinkDrop_reversal_lt hD hs'0 hs'1 hs0 hs1 π hτ,
    by linarith [hjs.1, hjs.2], by linarith [heu.1, heu.2], fun m ↦ ?_⟩
  have hm := metricSpace_sinkDrop_reversal hD hs'0 hs'1 hs0 hs1 π hτ m; linarith [hm.1, hm.2]

/-! ### Part (ii): With-sink closed forms, uniform threshold, and simultaneous reversal -/

/-- Squared Euclidean norm $\|(s, (1 - s)\pi)\|_2^2 = s^2 + \|\pi\|_2^2 (1 - s)^2$. -/
theorem norm_sq_sinkEmbed {D : ℕ} (hD : 2 ≤ D) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (π : OpenSimplex (D - 1)) :
    ‖(sinkEmbed hD hs0 hs1 π).1‖ ^ 2 = s ^ 2 + ‖π.1‖ ^ 2 * (1 - s) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, sum_fin_eq_zero_add_content hD,
    EuclideanSpace.real_norm_sq_eq]
  simp only [sinkEmbed_zero, sinkEmbed_content, mul_pow, ← Finset.mul_sum]; ring
/-- Euclidean norm of `sinkEmbed`. -/
theorem norm_sinkEmbed {D : ℕ} (hD : 2 ≤ D) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (π : OpenSimplex (D - 1)) :
    ‖(sinkEmbed hD hs0 hs1 π).1‖ = Real.sqrt (s ^ 2 + ‖π.1‖ ^ 2 * (1 - s) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_sinkEmbed]
/-- Squared Euclidean distance $\|p_s - q\|_2^2$ (`eq:rev-euclid-pq`). -/
theorem euclidDist_sq_sinkEmbed_same_content {D : ℕ} (hD : 2 ≤ D) {s s' : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hs'0 : 0 < s') (hs'1 : s' < 1) (π : OpenSimplex (D - 1)) :
    euclidDist (sinkEmbed hD hs0 hs1 π).1 (sinkEmbed hD hs'0 hs'1 π).1 ^ 2 =
      (s - s') ^ 2 * (1 + ‖π.1‖ ^ 2) := by
  rw [euclidDist_sq, sum_fin_eq_zero_add_content hD, EuclideanSpace.real_norm_sq_eq]
  simp only [sinkEmbed_zero, sinkEmbed_content]
  have hfac : ∀ j : Fin (D - 1), ((1 - s) * π.1 j - (1 - s') * π.1 j) ^ 2 =
      (s - s') ^ 2 * (π.1 j) ^ 2 := fun _ ↦ by ring
  simp_rw [hfac, ← Finset.mul_sum]; ring
/-- Squared Euclidean distance $\|p_s - r_{s,\tau}\|_2^2$ (`eq:rev-euclid-pr`). -/
theorem euclidDist_sq_sinkEmbed_same_sink_perm {D : ℕ} (hD : 2 ≤ D) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (π : OpenSimplex (D - 1)) (τ : Equiv.Perm (Fin (D - 1))) :
    euclidDist (sinkEmbed hD hs0 hs1 π).1 (sinkEmbed hD hs0 hs1 (permuteComp τ π)).1 ^ 2 =
      2 * (‖π.1‖ ^ 2 - ⟪π.1, (permuteComp τ π).1⟫_ℝ) * (1 - s) ^ 2 := by
  rw [euclidDist_sq, sum_fin_eq_zero_add_content hD]
  simp only [sinkEmbed_zero, sinkEmbed_content, sub_self, zero_pow two_ne_zero, zero_add]
  have hfac : ∀ j : Fin (D - 1), ((1 - s) * π.1 j - (1 - s) * (permuteComp τ π).1 j) ^ 2 =
      (1 - s) ^ 2 * ((π.1 - (permuteComp τ π).1) j) ^ 2 := fun _ ↦ by rw [PiLp.sub_apply]; ring
  simp_rw [hfac, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq, norm_sub_permuteComp_sq]
  ring
/-- Closed-form with-sink cosine similarity $c(p_s, r_{s,\tau})$ (`eq:rev-cos-pr`). -/
theorem cosineSim_sinkEmbed_same_sink_perm {D : ℕ} (hD : 2 ≤ D) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (π : OpenSimplex (D - 1)) (τ : Equiv.Perm (Fin (D - 1))) :
    cosineSim (sinkEmbed hD hs0 hs1 π).1 (sinkEmbed hD hs0 hs1 (permuteComp τ π)).1 =
      (s ^ 2 + ⟪π.1, (permuteComp τ π).1⟫_ℝ * (1 - s) ^ 2) /
        (s ^ 2 + ‖π.1‖ ^ 2 * (1 - s) ^ 2) := by
  rw [cosineSim_def, norm_sinkEmbed, norm_sinkEmbed, norm_permuteComp,
    Real.mul_self_sqrt (by positivity), PiLp.inner_apply, sum_fin_eq_zero_add_content hD,
    PiLp.inner_apply]
  simp only [sinkEmbed_zero, sinkEmbed_content, RCLike.inner_apply, conj_trivial]; congr 1
  have hfac : ∀ j : Fin (D - 1), (1 - s) * (permuteComp τ π).1 j * ((1 - s) * π.1 j) =
      ((permuteComp τ π).1 j * π.1 j) * (1 - s) ^ 2 := fun _ ↦ by ring
  simp_rw [hfac, ← Finset.sum_mul]; ring
/-- Subtracted form of $c(p_s, r_{s,\tau})$ (`eq:rev-cos-pr`). -/
theorem cosineSim_sinkEmbed_same_sink_perm_sub {D : ℕ} (hD : 2 ≤ D) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (π : OpenSimplex (D - 1)) (τ : Equiv.Perm (Fin (D - 1))) :
    cosineSim (sinkEmbed hD hs0 hs1 π).1 (sinkEmbed hD hs0 hs1 (permuteComp τ π)).1 =
      1 - (‖π.1‖ ^ 2 - ⟪π.1, (permuteComp τ π).1⟫_ℝ) * (1 - s) ^ 2 /
        (s ^ 2 + ‖π.1‖ ^ 2 * (1 - s) ^ 2) := by
  rw [cosineSim_sinkEmbed_same_sink_perm]
  have hden : 0 < s ^ 2 + ‖π.1‖ ^ 2 * (1 - s) ^ 2 := by positivity
  field_simp [hden.ne']; ring
/-- Closed-form with-sink cosine similarity $c(p_s, q)$ (`eq:rev-cos-pq`). -/
theorem cosineSim_sinkEmbed_same_content {D : ℕ} (hD : 2 ≤ D) {s s' : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hs'0 : 0 < s') (hs'1 : s' < 1) (π : OpenSimplex (D - 1)) :
    cosineSim (sinkEmbed hD hs0 hs1 π).1 (sinkEmbed hD hs'0 hs'1 π).1 =
      (s * s' + (1 - s) * (1 - s') * ‖π.1‖ ^ 2) /
        (Real.sqrt (s ^ 2 + ‖π.1‖ ^ 2 * (1 - s) ^ 2) *
          Real.sqrt (s' ^ 2 + ‖π.1‖ ^ 2 * (1 - s') ^ 2)) := by
  rw [cosineSim_def, norm_sinkEmbed, norm_sinkEmbed, PiLp.inner_apply,
    sum_fin_eq_zero_add_content hD, EuclideanSpace.real_norm_sq_eq]
  simp only [sinkEmbed_zero, sinkEmbed_content, RCLike.inner_apply, conj_trivial]; congr 1
  have hfac : ∀ j : Fin (D - 1), (1 - s') * π.1 j * ((1 - s) * π.1 j) =
      (1 - s) * (1 - s') * (π.1 j) ^ 2 := fun _ ↦ by ring
  simp_rw [hfac, ← Finset.mul_sum]; ring

/-- Auxiliary normalized sink cosine $\gamma(s', \pi)$ (`appendix.tex:147`). -/
noncomputable def reversalGamma {m : ℕ} (s' : ℝ) (π : OpenSimplex m) : ℝ :=
  s' / Real.sqrt (s' ^ 2 + ‖π.1‖ ^ 2 * (1 - s') ^ 2)
/-- Definition of `reversalGamma`. -/
theorem reversalGamma_def {m : ℕ} (s' : ℝ) (π : OpenSimplex m) :
    reversalGamma s' π = s' / Real.sqrt (s' ^ 2 + ‖π.1‖ ^ 2 * (1 - s') ^ 2) := by
  rw [reversalGamma]
/-- Explicit uniform tail width $\varepsilon_\ast(s', \pi)$. -/
noncomputable def reversalEpsilon {m : ℕ} (s' : ℝ) (π : OpenSimplex m) : ℝ :=
  min (min ((1 - s') / 2) ((1 - s') ^ 2 / (8 * Real.log 2)))
    (min ((1 - reversalGamma s' π) / (4 * Real.sqrt (1 + ‖π.1‖ ^ 2)))
      (Real.sqrt ((1 - reversalGamma s' π) / (8 * ‖π.1‖ ^ 2))))
/-- Definition of `reversalEpsilon`. -/
theorem reversalEpsilon_def {m : ℕ} (s' : ℝ) (π : OpenSimplex m) :
    reversalEpsilon s' π = min (min ((1 - s') / 2) ((1 - s') ^ 2 / (8 * Real.log 2)))
      (min ((1 - reversalGamma s' π) / (4 * Real.sqrt (1 + ‖π.1‖ ^ 2)))
        (Real.sqrt ((1 - reversalGamma s' π) / (8 * ‖π.1‖ ^ 2)))) := by rw [reversalEpsilon]
/-- Explicit uniform threshold $s_\ast(s', \pi) = 1 - \varepsilon_\ast(s', \pi)$, depending on
$\pi$ only through $\|\pi\|_2^2$ and hence uniform across all content permutations $\tau$. -/
noncomputable def reversalThreshold {m : ℕ} (s' : ℝ) (π : OpenSimplex m) : ℝ :=
  1 - reversalEpsilon s' π
/-- Definition of `reversalThreshold`. -/
theorem reversalThreshold_def {m : ℕ} (s' : ℝ) (π : OpenSimplex m) :
    reversalThreshold s' π = 1 - reversalEpsilon s' π := by rw [reversalThreshold]
private lemma reversalGamma_mem_Ioo {m : ℕ} {s' : ℝ} (hs'0 : 0 < s') (hs'1 : s' < 1)
    (π : OpenSimplex m) : 0 < reversalGamma s' π ∧ reversalGamma s' π < 1 := by
  have hprod := mul_pos (sq_pos_of_pos π.norm_pos) (sq_pos_of_pos (sub_pos.mpr hs'1))
  have hgt : s' < Real.sqrt (s' ^ 2 + ‖π.1‖ ^ 2 * (1 - s') ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq hs'0.le]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  rw [reversalGamma_def]
  exact ⟨div_pos hs'0 (lt_trans hs'0 hgt), (div_lt_one (lt_trans hs'0 hgt)).mpr hgt⟩
/-- The uniform reversal threshold lies strictly in $(s', 1)$. -/
theorem reversalThreshold_mem_Ioo {m : ℕ} {s' : ℝ} (hs'0 : 0 < s') (hs'1 : s' < 1)
    (π : OpenSimplex m) : s' < reversalThreshold s' π ∧ reversalThreshold s' π < 1 := by
  have ha := sq_pos_of_pos π.norm_pos; have hu := sub_pos.mpr hs'1
  have hη := sub_pos.mpr (reversalGamma_mem_Ioo hs'0 hs'1 π).2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hε_pos : 0 < reversalEpsilon s' π := by
    rw [reversalEpsilon_def]; exact lt_min (lt_min (by positivity) (by positivity))
      (lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity)))
  have hε_le : reversalEpsilon s' π ≤ (1 - s') / 2 := (min_le_left _ _).trans (min_le_left _ _)
  rw [reversalThreshold_def]; exact ⟨by linarith, by linarith⟩

/-- With-sink JS ranking reversal $\mathrm{JS}(p_s, r_{s,\tau}) < \mathrm{JS}(p_s, q)$ for
$s \in (s_\ast, 1)$ (`thm:reversal` (ii)). -/
theorem jsDiv_with_sink_reversal {D : ℕ} (hD : 3 ≤ D) {s' s : ℝ} (hs'0 : 0 < s') (hs'1 : s' < 1)
    (π : OpenSimplex (D - 1)) (hs_gt : reversalThreshold s' π < s) (hs1 : s < 1)
    (τ : Equiv.Perm (Fin (D - 1))) :
    let hs0 : 0 < s := lt_trans hs'0 (lt_trans (reversalThreshold_mem_Ioo hs'0 hs'1 π).1 hs_gt)
    jsDiv (sinkEmbed (by omega) hs0 hs1 π).toClosedSimplex
        (sinkEmbed (by omega) hs0 hs1 (permuteComp τ π)).toClosedSimplex <
      jsDiv (sinkEmbed (by omega) hs0 hs1 π).toClosedSimplex
        (sinkEmbed (by omega) hs'0 hs'1 π).toClosedSimplex := by
  intro hs0; set t : ℝ := 1 - s; set u : ℝ := 1 - s'; have ht_pos : 0 < t := sub_pos.mpr hs1
  have ht_lt_ε : t < reversalEpsilon s' π := by rw [reversalThreshold_def] at hs_gt; linarith
  have ht_u2 : t < u / 2 := lt_of_lt_of_le ht_lt_ε ((min_le_left _ _).trans (min_le_left _ _))
  have ht_log := lt_of_lt_of_le ht_lt_ε ((min_le_left _ _).trans (min_le_right _ _))
  have htlog_lt : t * Real.log 2 < u ^ 2 / 8 := by
    have := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 8)
      (Real.log_pos (by norm_num)))).mp ht_log; linarith
  have hpr : jsDiv (sinkEmbed (by omega) hs0 hs1 π).toClosedSimplex
      (sinkEmbed (by omega) hs0 hs1 (permuteComp τ π)).toClosedSimplex ≤ t * Real.log 2 := by
    rw [jsDiv_sinkEmbed_same_sink]
    exact mul_le_mul_of_nonneg_left (jsDiv_le_log_two _ _) ht_pos.le
  have hpin := half_sq_sub_le_jsDiv (sinkEmbed (by omega) hs0 hs1 π).toClosedSimplex
    (sinkEmbed (by omega) hs'0 hs'1 π).toClosedSimplex ⟨0, by omega⟩
  simp only [OpenSimplex.coe_toClosedSimplex, sinkEmbed_zero] at hpin
  nlinarith [sub_pos.mpr hs'1, show (s - s') ^ 2 / 2 = (u - t) ^ 2 / 2 by dsimp [t, u]; ring]
/-- With-sink Euclidean ranking reversal $\|p_s - r_{s,\tau}\|_2 < \|p_s - q\|_2$ for
$s \in (s_\ast, 1)$ (`thm:reversal` (ii)). -/
theorem euclidDist_with_sink_reversal {D : ℕ} (hD : 3 ≤ D) {s' s : ℝ} (hs'0 : 0 < s')
    (hs'1 : s' < 1) (π : OpenSimplex (D - 1)) (hs_gt : reversalThreshold s' π < s) (hs1 : s < 1)
    (τ : Equiv.Perm (Fin (D - 1))) :
    let hs0 : 0 < s := lt_trans hs'0 (lt_trans (reversalThreshold_mem_Ioo hs'0 hs'1 π).1 hs_gt)
    euclidDist (sinkEmbed (by omega) hs0 hs1 π).1
        (sinkEmbed (by omega) hs0 hs1 (permuteComp τ π)).1 <
      euclidDist (sinkEmbed (by omega) hs0 hs1 π).1 (sinkEmbed (by omega) hs'0 hs'1 π).1 := by
  intro hs0; have ht_pos : 0 < 1 - s := sub_pos.mpr hs1
  have ht_lt_ε : 1 - s < reversalEpsilon s' π := by rw [reversalThreshold_def] at hs_gt; linarith
  have ht_u2 := lt_of_lt_of_le ht_lt_ε ((min_le_left _ _).trans (min_le_left _ _))
  have hsq_lt : euclidDist (sinkEmbed (by omega) hs0 hs1 π).1
      (sinkEmbed (by omega) hs0 hs1 (permuteComp τ π)).1 ^ 2 <
      euclidDist (sinkEmbed (by omega) hs0 hs1 π).1 (sinkEmbed (by omega) hs'0 hs'1 π).1 ^ 2 := by
    rw [euclidDist_sq_sinkEmbed_same_sink_perm, euclidDist_sq_sinkEmbed_same_content]
    nlinarith [sq_pos_of_pos ht_pos, norm_sq_lt_one_of_two_le (by omega) π,
      inner_permuteComp_pos τ π, show (1 - s) ^ 2 < (s - s') ^ 2 by nlinarith]
  have hnn1 : 0 ≤ euclidDist (sinkEmbed (by omega) hs0 hs1 π).1
      (sinkEmbed (by omega) hs0 hs1 (permuteComp τ π)).1 := by
    rw [euclidDist_def]; exact norm_nonneg _
  have hnn2 : 0 ≤ euclidDist (sinkEmbed (by omega) hs0 hs1 π).1
      (sinkEmbed (by omega) hs'0 hs'1 π).1 := by rw [euclidDist_def]; exact norm_nonneg _
  nlinarith
/-- With-sink cosine similarity ranking reversal $c(p_s, q) < c(p_s, r_{s,\tau})$ for
$s \in (s_\ast, 1)$ (`thm:reversal` (ii)). -/
theorem cosineSim_with_sink_reversal {D : ℕ} (hD : 3 ≤ D) {s' s : ℝ} (hs'0 : 0 < s')
    (hs'1 : s' < 1) (π : OpenSimplex (D - 1)) (hs_gt : reversalThreshold s' π < s) (hs1 : s < 1)
    (τ : Equiv.Perm (Fin (D - 1))) :
    let hs0 : 0 < s := lt_trans hs'0 (lt_trans (reversalThreshold_mem_Ioo hs'0 hs'1 π).1 hs_gt)
    cosineSim (sinkEmbed (by omega) hs0 hs1 π).1 (sinkEmbed (by omega) hs'0 hs'1 π).1 <
      cosineSim (sinkEmbed (by omega) hs0 hs1 π).1
        (sinkEmbed (by omega) hs0 hs1 (permuteComp τ π)).1 := by
  intro hs0; set a : ℝ := ‖π.1‖ ^ 2; set t : ℝ := 1 - s; set u : ℝ := 1 - s'
  set γ : ℝ := reversalGamma s' π; set η : ℝ := 1 - γ
  have ha_pos : 0 < a := sq_pos_of_pos π.norm_pos; have ha_lt : a < 1 :=
    norm_sq_lt_one_of_two_le (by omega) π
  have ht_pos : 0 < t := sub_pos.mpr hs1; have hu_pos : 0 < u := sub_pos.mpr hs'1
  have hη_pos : 0 < η := sub_pos.mpr (reversalGamma_mem_Ioo hs'0 hs'1 π).2
  have ht_lt_ε : t < reversalEpsilon s' π := by rw [reversalThreshold_def] at hs_gt; linarith
  have ht_u2 := lt_of_lt_of_le ht_lt_ε ((min_le_left _ _).trans (min_le_left _ _))
  have ht_η1 := lt_of_lt_of_le ht_lt_ε ((min_le_right _ _).trans (min_le_left _ _))
  have ht_η2 := lt_of_lt_of_le ht_lt_ε ((min_le_right _ _).trans (min_le_right _ _))
  have hs_gt_half : 1 / 2 < s := by dsimp [t, u] at ht_u2; linarith
  have hNp_sq_gt : 1 / 4 < s ^ 2 + a * t ^ 2 := by nlinarith [sq_nonneg t]
  have hpr_gt : 1 - η / 2 < cosineSim (sinkEmbed (by omega) hs0 hs1 π).1
      (sinkEmbed (by omega) hs0 hs1 (permuteComp τ π)).1 := by
    rw [cosineSim_sinkEmbed_same_sink_perm_sub]
    have hdiv_lt : (a - ⟪π.1, (permuteComp τ π).1⟫_ℝ) * t ^ 2 / (s ^ 2 + a * t ^ 2) <
        4 * a * t ^ 2 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith [mul_lt_mul_of_pos_right
        (show a - ⟪π.1, (permuteComp τ π).1⟫_ℝ < a by linarith [inner_permuteComp_pos τ π])
        (sq_pos_of_pos ht_pos),
        mul_lt_mul_of_pos_left (show 1 < 4 * (s ^ 2 + a * t ^ 2) by linarith)
          (mul_pos ha_pos (sq_pos_of_pos ht_pos))]
    have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg (η / (8 * a))]) ht_η2
    rw [Real.sq_sqrt (by positivity)] at hsq
    linarith [(lt_div_iff₀ (by positivity : 0 < 8 * a)).mp hsq]
  have hpq_lt : cosineSim (sinkEmbed (by omega) hs0 hs1 π).1
      (sinkEmbed (by omega) hs'0 hs'1 π).1 < 1 - η / 2 := by
    set Np : ℝ := Real.sqrt (s ^ 2 + a * t ^ 2); set Nq : ℝ := Real.sqrt (s' ^ 2 + a * u ^ 2)
    have hNp_pos : 0 < Np := Real.sqrt_pos.mpr (by linarith)
    have hNq_pos : 0 < Nq := Real.sqrt_pos.mpr (by positivity)
    have hs_le_Np : s ≤ Np := by
      rw [← Real.sqrt_sq hs0.le]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])
    have hNp_gt_half : 1 / 2 < Np := Real.lt_sqrt_of_sq_lt (by norm_num; linarith)
    have hua_lt_Nq : u * a < Nq := by
      have hua2 : (u * a) ^ 2 < a * u ^ 2 := by
        rw [mul_pow, mul_comm a (u ^ 2)]
        exact mul_lt_mul_of_pos_left (by nlinarith) (sq_pos_of_pos hu_pos)
      exact Real.lt_sqrt_of_sq_lt (by linarith [sq_pos_of_pos hs'0])
    have ht_lt_η4 : t < η / 4 := by
      have := (lt_div_iff₀ (by positivity : 0 < 4 * Real.sqrt (1 + a))).mp ht_η1
      nlinarith [Real.lt_sqrt_of_sq_lt (by norm_num; linarith : (1 : ℝ) ^ 2 < 1 + a)]
    have hγNq : γ * Nq = s' := by
      dsimp [γ, Nq, a, u]; rw [reversalGamma_def]; exact div_mul_cancel₀ s' hNq_pos.ne'
    rw [cosineSim_sinkEmbed_same_content, show 1 - η / 2 = γ + η / 2 by dsimp [η]; ring,
      div_lt_iff₀ (mul_pos hNp_pos hNq_pos),
      show (γ + η / 2) * (Np * Nq) = Np * (γ * Nq) + (η / 2) * Np * Nq by ring, hγNq]
    have hterm2 : t * u * a < (η / 2) * Np * Nq := calc
      t * u * a = t * (u * a) := by ring
      _ < t * Nq := mul_lt_mul_of_pos_left hua_lt_Nq ht_pos
      _ < (η / 4) * Nq := mul_lt_mul_of_pos_right ht_lt_η4 hNq_pos
      _ < ((η / 2) * Np) * Nq := mul_lt_mul_of_pos_right (by nlinarith) hNq_pos
      _ = (η / 2) * Np * Nq := by ring
    linarith [mul_le_mul_of_nonneg_right hs_le_Np hs'0.le]
  exact lt_trans hpq_lt hpr_gt

/-- **Theorem 1(ii)** (`thm:reversal` (ii)): `reversalThreshold s' π` lies in $(s', 1)$ and for
every $s \in (s_\ast, 1)$ and every $\tau$ with $\tau\pi \ne \pi$, all three classical measures
simultaneously reverse their verdict between keep-sink and drop-sink. -/
theorem reversal_part_two {D : ℕ} (hD : 3 ≤ D) {s' : ℝ}
    (hs'0 : 0 < s') (hs'1 : s' < 1) (π : OpenSimplex (D - 1)) :
    (s' < reversalThreshold s' π ∧ reversalThreshold s' π < 1) ∧
    ∀ {s : ℝ} (hs_gt : reversalThreshold s' π < s) (hs1 : s < 1)
      {τ : Equiv.Perm (Fin (D - 1))}, permuteComp τ π ≠ π →
      let hs0 : 0 < s := lt_trans hs'0 (lt_trans (reversalThreshold_mem_Ioo hs'0 hs'1 π).1 hs_gt)
      let p_s := sinkEmbed (by omega) hs0 hs1 π; let q := sinkEmbed (by omega) hs'0 hs'1 π
      let r_s := sinkEmbed (by omega) hs0 hs1 (permuteComp τ π)
      let p' := sinkDrop (by omega) p_s; let q' := sinkDrop (by omega) q
      let r' := sinkDrop (by omega) r_s
      cosineSim p_s.1 q.1 < cosineSim p_s.1 r_s.1 ∧ cosineSim p'.1 r'.1 < cosineSim p'.1 q'.1 ∧
      jsDiv p_s.toClosedSimplex r_s.toClosedSimplex <
        jsDiv p_s.toClosedSimplex q.toClosedSimplex ∧
      jsDiv p'.toClosedSimplex q'.toClosedSimplex < jsDiv p'.toClosedSimplex r'.toClosedSimplex ∧
      euclidDist p_s.1 r_s.1 < euclidDist p_s.1 q.1 ∧
      euclidDist p'.1 q'.1 < euclidDist p'.1 r'.1 := by
  refine ⟨reversalThreshold_mem_Ioo hs'0 hs'1 π, fun {_} hs_gt hs1 {τ} hτ ↦ ?_⟩
  have hp1 := reversal_part_one hD hs'0 hs'1
    (lt_trans (reversalThreshold_mem_Ioo hs'0 hs'1 π).1 hs_gt) hs1 π hτ
  exact ⟨cosineSim_with_sink_reversal hD hs'0 hs'1 π hs_gt hs1 τ, hp1.2.2.2.1,
    jsDiv_with_sink_reversal hD hs'0 hs'1 π hs_gt hs1 τ, hp1.2.2.2.2.1,
    euclidDist_with_sink_reversal hD hs'0 hs'1 π hs_gt hs1 τ, hp1.2.2.2.2.2.1⟩
/-! ### Part (iii): Openness and positive $3(D - 1)$-dimensional measure -/
/-- The set $\mathcal{R}_D \subseteq (\mathcal{S}^D)^3$ of triples $(x, y, w)$ on which cosine,
JS, and Euclidean distance all reverse their strict closer-pair verdict under sink removal. -/
def reversalTripleSet {D : ℕ} (hD : 2 ≤ D) :
    Set (OpenSimplex D × OpenSimplex D × OpenSimplex D) :=
  { z | cosineSim z.1.1 z.2.1.1 < cosineSim z.1.1 z.2.2.1 ∧
    cosineSim (sinkDrop hD z.1).1 (sinkDrop hD z.2.2).1 <
      cosineSim (sinkDrop hD z.1).1 (sinkDrop hD z.2.1).1 ∧
    jsDiv z.1.toClosedSimplex z.2.2.toClosedSimplex <
      jsDiv z.1.toClosedSimplex z.2.1.toClosedSimplex ∧
    jsDiv (sinkDrop hD z.1).toClosedSimplex (sinkDrop hD z.2.1).toClosedSimplex <
      jsDiv (sinkDrop hD z.1).toClosedSimplex (sinkDrop hD z.2.2).toClosedSimplex ∧
    euclidDist z.1.1 z.2.2.1 < euclidDist z.1.1 z.2.1.1 ∧
    euclidDist (sinkDrop hD z.1).1 (sinkDrop hD z.2.1).1 <
      euclidDist (sinkDrop hD z.1).1 (sinkDrop hD z.2.2).1 }
/-- Membership characterization for `reversalTripleSet`. -/
@[simp] theorem mem_reversalTripleSet_iff {D : ℕ} (hD : 2 ≤ D)
    (z : OpenSimplex D × OpenSimplex D × OpenSimplex D) :
    z ∈ reversalTripleSet hD ↔ cosineSim z.1.1 z.2.1.1 < cosineSim z.1.1 z.2.2.1 ∧
      cosineSim (sinkDrop hD z.1).1 (sinkDrop hD z.2.2).1 <
        cosineSim (sinkDrop hD z.1).1 (sinkDrop hD z.2.1).1 ∧
      jsDiv z.1.toClosedSimplex z.2.2.toClosedSimplex <
        jsDiv z.1.toClosedSimplex z.2.1.toClosedSimplex ∧
      jsDiv (sinkDrop hD z.1).toClosedSimplex (sinkDrop hD z.2.1).toClosedSimplex <
        jsDiv (sinkDrop hD z.1).toClosedSimplex (sinkDrop hD z.2.2).toClosedSimplex ∧
      euclidDist z.1.1 z.2.2.1 < euclidDist z.1.1 z.2.1.1 ∧
      euclidDist (sinkDrop hD z.1).1 (sinkDrop hD z.2.1).1 <
        euclidDist (sinkDrop hD z.1).1 (sinkDrop hD z.2.2).1 := Iff.rfl
/-- The exact rational Table 1 triple belongs to `reversalTripleSet` at $D = 3$. -/
theorem tableWitness_mem_reversalTripleSet :
    (tableWitnessP, tableWitnessQ, tableWitnessR) ∈ reversalTripleSet (by omega) :=
  ⟨cosineSim_tableWitnessP_tableWitnessQ_lt_PR, cosineSim_sinkDrop_tableWitnessPR_lt_PQ,
   jsDiv_tableWitnessP_tableWitnessR_lt_PQ, jsDiv_sinkDrop_tableWitnessPQ_lt_PR,
   euclidDist_tableWitnessP_tableWitnessR_lt_PQ, euclidDist_sinkDrop_tableWitnessPQ_lt_PR⟩
private lemma continuous_toClosedSimplex {D : ℕ} :
    Continuous (OpenSimplex.toClosedSimplex (D := D)) := by
  rw [continuous_induced_rng]; change Continuous (fun p : OpenSimplex D ↦ p.toClosedSimplex.1)
  simp_rw [OpenSimplex.coe_toClosedSimplex]; exact continuous_subtype_val
private lemma continuous_cosineSim_open_comp {α : Type*} [TopologicalSpace α] {D : ℕ}
    {f g : α → OpenSimplex D} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a ↦ cosineSim (f a).1 (g a).1) := by
  have heq : (fun a ↦ cosineSim (f a).1 (g a).1) =
      fun a ↦ cosineSim (f a).toClosedSimplex.1 (g a).toClosedSimplex.1 := by ext a; simp
  rw [heq]; exact continuous_cosineSim_closed.comp
    ((continuous_toClosedSimplex.comp hf).prodMk (continuous_toClosedSimplex.comp hg))
/-- `reversalTripleSet hD` is open in $(\mathcal{S}^D)^3$ (`thm:reversal` (iii)). -/
theorem isOpen_reversalTripleSet {D : ℕ} (hD : 2 ≤ D) : IsOpen (reversalTripleSet hD) := by
  let P := OpenSimplex D × OpenSimplex D × OpenSimplex D
  have hx : Continuous (fun z : P ↦ z.1) := continuous_fst
  have hy : Continuous (fun z : P ↦ z.2.1) := continuous_fst.comp continuous_snd
  have hw : Continuous (fun z : P ↦ z.2.2) := continuous_snd.comp continuous_snd
  have hRx := (continuous_sinkDrop hD).comp hx; have hRy := (continuous_sinkDrop hD).comp hy
  have hRw := (continuous_sinkDrop hD).comp hw
  have hjs {m : ℕ} {f g : P → OpenSimplex m} (hf : Continuous f) (hg : Continuous g) :=
    continuous_jsDiv.comp
      ((continuous_toClosedSimplex.comp hf).prodMk (continuous_toClosedSimplex.comp hg))
  have heu {m : ℕ} {f g : P → OpenSimplex m} (hf : Continuous f) (hg : Continuous g) :=
    continuous_euclidDist.comp
      ((continuous_subtype_val.comp hf).prodMk (continuous_subtype_val.comp hg))
  exact (isOpen_lt (continuous_cosineSim_open_comp hx hy)
      (continuous_cosineSim_open_comp hx hw)).inter <|
    (isOpen_lt (continuous_cosineSim_open_comp hRx hRw)
      (continuous_cosineSim_open_comp hRx hRy)).inter <|
    (isOpen_lt (hjs hx hw) (hjs hx hy)).inter <| (isOpen_lt (hjs hRx hRy) (hjs hRx hRw)).inter <|
    (isOpen_lt (heu hx hw) (heu hx hy)).inter (isOpen_lt (heu hRx hRy) (heu hRx hRw))
/-- For every $3 \le D$, `reversalTripleSet` is nonempty. -/
theorem reversalTripleSet_nonempty {D : ℕ} (hD : 3 ≤ D) :
    (reversalTripleSet (by omega : 2 ≤ D)).Nonempty := by
  let π : OpenSimplex (D - 1) := openClosure (by omega)
    (fun j : Fin (D - 1) ↦ if j.1 = 0 then 2 else 1) (fun _ ↦ by split_ifs <;> norm_num)
  let τ : Equiv.Perm (Fin (D - 1)) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  have hτ : permuteComp τ π ≠ π := fun h ↦ by
    have h0 := congrArg (fun u : OpenSimplex (D - 1) ↦ u.1 ⟨0, by omega⟩) h
    have hswap : τ⁻¹ ⟨0, by omega⟩ = ⟨1, by omega⟩ := by simp [τ, Equiv.swap_apply_left]
    simp only [π, permuteComp_apply, hswap, openClosure_apply] at h0
    have hsum : 0 < ∑ k : Fin (D - 1), (if k.1 = 0 then (2 : ℝ) else 1) :=
      Finset.sum_pos (fun _ _ ↦ by split_ifs <;> norm_num) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hdiv := (div_left_inj₀ hsum.ne').mp h0; norm_num at hdiv
  have ⟨hs'0, hs'1⟩ : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by norm_num
  have hmem := reversalThreshold_mem_Ioo hs'0 hs'1 π
  let s : ℝ := (reversalThreshold (1 / 2) π + 1) / 2
  have hs_gt : reversalThreshold (1 / 2) π < s := by dsimp [s]; linarith [hmem.2]
  have hs1 : s < 1 := by dsimp [s]; linarith [hmem.2]
  let hs0 : 0 < s := lt_trans hs'0 (lt_trans hmem.1 hs_gt)
  exact ⟨(sinkEmbed (by omega) hs0 hs1 π, sinkEmbed (by omega) hs'0 hs'1 π,
      sinkEmbed (by omega) hs0 hs1 (permuteComp τ π)),
    (reversal_part_two hD hs'0 hs'1 π).2 hs_gt hs1 hτ⟩
/-- Canonical inclusion of `OpenSimplex D` into its unit-sum affine hull `simplexAffineHull D`. -/
def openToAffineHull {D : ℕ} (p : OpenSimplex D) : simplexAffineHull D :=
  ⟨p.1, openSimplex_mem_affineHull p⟩
/-- Underlying vector of `openToAffineHull p` is `p.1`. -/
@[simp] theorem openToAffineHull_val {D : ℕ} (p : OpenSimplex D) :
    (openToAffineHull p).1 = p.1 := by rw [openToAffineHull]
/-- Componentwise inclusion of $(\mathcal{S}^D)^3$ into $(\mathcal{A}_D)^3$. -/
def tripleToAffineHull {D : ℕ} (z : OpenSimplex D × OpenSimplex D × OpenSimplex D) :
    simplexAffineHull D × simplexAffineHull D × simplexAffineHull D :=
  (openToAffineHull z.1, openToAffineHull z.2.1, openToAffineHull z.2.2)
/-- `reversalTripleSet hD` embeds as an open subset of $(\mathcal{A}_D)^3$. -/
theorem isOpen_tripleToAffineHull_reversalTripleSet {D : ℕ} (hD : 2 ≤ D) :
    IsOpen (tripleToAffineHull '' reversalTripleSet hD) := by
  have hcomp : Subtype.val ∘ (openToAffineHull (D := D)) = Subtype.val := by ext p i; simp
  have hcont : Continuous (openToAffineHull (D := D)) := by
    rw [continuous_induced_rng, hcomp]; exact continuous_subtype_val
  have hind := Topology.IsInducing.of_comp hcont continuous_subtype_val
    (by rw [hcomp]; exact ⟨rfl⟩)
  have hinj : Function.Injective (openToAffineHull (D := D)) := fun _ _ h ↦
    Subtype.ext (by simpa using congrArg (Subtype.val : simplexAffineHull D → _) h)
  have hrange : Set.range (openToAffineHull (D := D)) = { x : simplexAffineHull D |
      (x.1 : EuclideanSpace ℝ (Fin D)) ∈ Set.range (Subtype.val : OpenSimplex D → _) } := by
    ext x; simp only [Set.mem_range, Set.mem_ofPred_eq]
    exact ⟨fun ⟨p, hp⟩ ↦ ⟨p, by rw [← hp, openToAffineHull_val]⟩,
      fun ⟨p, hp⟩ ↦ ⟨p, Subtype.ext (by rw [openToAffineHull_val, hp])⟩⟩
  have hemb : Topology.IsOpenEmbedding (openToAffineHull (D := D)) :=
    { toIsInducing := hind, injective := hinj,
      isOpen_range := hrange ▸ isOpen_openSimplex_in_affineHull (by omega) }
  have hprod : Topology.IsOpenEmbedding (tripleToAffineHull (D := D)) := by
    rw [show tripleToAffineHull (D := D) =
        Prod.map openToAffineHull (Prod.map openToAffineHull openToAffineHull) by
      ext z <;> rw [tripleToAffineHull] <;> rfl]
    exact hemb.prodMap (hemb.prodMap hemb)
  exact hprod.isOpenMap _ (isOpen_reversalTripleSet hD)
/-- **Theorem 1(iii)** (`thm:reversal` (iii)): for every $3 \le D$, `reversalTripleSet` has
strictly positive $3(D - 1)$-dimensional Euclidean Hausdorff (intrinsic Lebesgue) measure. -/
theorem pos_euclideanHausdorffMeasure_reversalTripleSet {D : ℕ} (hD : 3 ≤ D) :
    0 < MeasureTheory.Measure.euclideanHausdorffMeasure (3 * (D - 1))
      (tripleEmbed '' reversalTripleSet (by omega : 2 ≤ D)) :=
  pos_euclideanHausdorffMeasure_of_isOpen_triple (by omega)
    (isOpen_reversalTripleSet (by omega)) (reversalTripleSet_nonempty hD)

/-! ### Part (iv) and Scope Remark: Quotient isometry, full $d_A$ cutoff, and $s \to 1^-$ limit -/

/-- Quotient isometry summary for `thm:reversal` (iv): `(QuotientSimplex D hD, dist)` is
isometric to `(OpenSimplex (D - 1), dA)` via `quotientSimplexIsoEquiv`, with quotient class
distance `dAc`. -/
theorem quotientSimplex_reversal_isometry {D : ℕ} (hD : 2 ≤ D) :
    (∀ p q : OpenSimplex D,
      dist (toQuotientSimplex hD p) (toQuotientSimplex hD q) = dAc hD p q) ∧
    (∀ x : QuotientSimplex D hD, quotientSimplexIsoEquiv hD x = quotientDropEquiv hD x) ∧
    (∀ x y : QuotientSimplex D hD,
      @dist _ (aitchisonMetricSpace (D - 1)).toDist
        (quotientSimplexIsoEquiv hD x) (quotientSimplexIsoEquiv hD y) = dist x y) := by
  refine ⟨quotientSimplex_dist_mk hD, quotientSimplexIsoEquiv_apply hD, fun x y ↦ ?_⟩
  exact @IsometryEquiv.dist_eq _ _ (quotientSimplexMetricSpace hD).toPseudoMetricSpace
    (aitchisonMetricSpace (D - 1)).toPseudoMetricSpace (quotientSimplexIsoEquiv hD) x y

/-- Convention invariance of $d_A^\perp$ on the reversal family (`thm:reversal` (iv)). -/
theorem dAc_reversal_family {D : ℕ} (hD : 2 ≤ D) {s' s : ℝ} (hs'0 : 0 < s') (hs'1 : s' < 1)
    (hs0 : 0 < s) (hs1 : s < 1) (π : OpenSimplex (D - 1))
    {σ : Equiv.Perm (Fin (D - 1))} (hσ : permuteComp σ π ≠ π) :
    let p_s := sinkEmbed hD hs0 hs1 π; let q := sinkEmbed hD hs'0 hs'1 π
    let r_s := sinkEmbed hD hs0 hs1 (permuteComp σ π)
    dAc hD p_s q = 0 ∧ dA (sinkDrop hD p_s) (sinkDrop hD q) = 0 ∧
    dAc hD p_s r_s = dA π (permuteComp σ π) ∧
    dA (sinkDrop hD p_s) (sinkDrop hD r_s) = dA π (permuteComp σ π) ∧
    0 < dA π (permuteComp σ π) := by
  simp only [dAc_sinkEmbed, sinkDrop_sinkEmbed, dA_self, true_and]; exact dA_pos_of_ne hσ.symm

/-- Full Aitchison distance $d_A(p_s, q)$ for $s' < s < 1$ (`thm:reversal` (iv)). -/
theorem dA_sinkEmbed_same_content {D : ℕ} (hD : 2 ≤ D) {s' s : ℝ} (hs'0 : 0 < s')
    (hs'1 : s' < 1) (hs_gt : s' < s) (hs1 : s < 1) (π : OpenSimplex (D - 1)) :
    let hs0 : 0 < s := lt_trans hs'0 hs_gt
    dA (sinkEmbed hD hs0 hs1 π) (sinkEmbed hD hs'0 hs'1 π) =
      Real.sqrt (((D - 1 : ℕ) : ℝ) / D) * Real.log (s * (1 - s') / (s' * (1 - s))) := by
  intro hs0; have h1s := sub_pos.mpr hs1; have h1s' := sub_pos.mpr hs'1
  have hg := geomMean_pos π.pos
  have hlog : 0 < Real.log (s * (1 - s') / (s' * (1 - s))) :=
    Real.log_pos ((one_lt_div (mul_pos hs'0 h1s)).mpr (by nlinarith))
  have hbal : sinkBalance hD (sinkEmbed hD hs0 hs1 π) -
      sinkBalance hD (sinkEmbed hD hs'0 hs'1 π) =
      Real.sqrt (((D - 1 : ℕ) : ℝ) / D) * Real.log (s * (1 - s') / (s' * (1 - s))) := by
    rw [sinkBalance_sinkEmbed, sinkBalance_sinkEmbed, ← mul_sub,
      ← Real.log_div (div_pos hs0 (mul_pos h1s hg)).ne' (div_pos hs'0 (mul_pos h1s' hg)).ne']
    congr 2; field_simp [hs0.ne', hs'0.ne', h1s.ne', h1s'.ne', hg.ne']
  have hsq : dA (sinkEmbed hD hs0 hs1 π) (sinkEmbed hD hs'0 hs'1 π) ^ 2 =
      (Real.sqrt (((D - 1 : ℕ) : ℝ) / D) * Real.log (s * (1 - s') / (s' * (1 - s)))) ^ 2 := by
    rw [dA_sq_eq_dAc_sq_add_balance_sq hD, dAc_sinkEmbed, dA_self, hbal]; ring
  nlinarith [dA_nonneg (sinkEmbed hD hs0 hs1 π) (sinkEmbed hD hs'0 hs'1 π),
    mul_nonneg (Real.sqrt_nonneg (((D - 1 : ℕ) : ℝ) / D)) hlog.le]
/-- Full Aitchison distance $d_A(p_s, r_{s,\sigma}) = d_A(\pi, \sigma\pi)$. -/
theorem dA_sinkEmbed_same_sink_perm {D : ℕ} (hD : 2 ≤ D) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (π : OpenSimplex (D - 1)) (σ : Equiv.Perm (Fin (D - 1))) :
    dA (sinkEmbed hD hs0 hs1 π) (sinkEmbed hD hs0 hs1 (permuteComp σ π)) =
      dA π (permuteComp σ π) := by
  have hgm : geomMean (permuteComp σ π).1 = geomMean π.1 := by
    rw [geomMean_def, geomMean_def]; congr 1; simp_rw [permuteComp_apply]
    exact Equiv.prod_comp σ⁻¹ (fun j ↦ π.1 j)
  have hsq : dA (sinkEmbed hD hs0 hs1 π) (sinkEmbed hD hs0 hs1 (permuteComp σ π)) ^ 2 =
      dA π (permuteComp σ π) ^ 2 := by
    rw [dA_sq_eq_dAc_sq_add_balance_sq hD, dAc_sinkEmbed, sinkBalance_sinkEmbed,
      sinkBalance_sinkEmbed, hgm, sub_self]; ring
  nlinarith [dA_nonneg (sinkEmbed hD hs0 hs1 π) (sinkEmbed hD hs0 hs1 (permuteComp σ π)),
    dA_nonneg π (permuteComp σ π)]
/-- Explicit full-Aitchison cutoff $s_A = s' E / (1 - s' + s' E)$ (`thm:reversal` (iv)). -/
noncomputable def aitchisonCutoff {D : ℕ} (s' : ℝ) (π : OpenSimplex (D - 1))
    (σ : Equiv.Perm (Fin (D - 1))) : ℝ :=
  let E := Real.exp (dA π (permuteComp σ π) / Real.sqrt (((D - 1 : ℕ) : ℝ) / D))
  s' * E / (1 - s' + s' * E)
/-- Definition of `aitchisonCutoff`. -/
theorem aitchisonCutoff_def {D : ℕ} (s' : ℝ) (π : OpenSimplex (D - 1))
    (σ : Equiv.Perm (Fin (D - 1))) :
    aitchisonCutoff s' π σ =
      let E := Real.exp (dA π (permuteComp σ π) / Real.sqrt (((D - 1 : ℕ) : ℝ) / D))
      s' * E / (1 - s' + s' * E) := by rw [aitchisonCutoff]
/-- When $\sigma\pi \ne \pi$, `aitchisonCutoff s' π σ` lies strictly in $(s', 1)$. -/
theorem aitchisonCutoff_mem_Ioo {D : ℕ} (hD : 2 ≤ D) {s' : ℝ} (hs'0 : 0 < s') (hs'1 : s' < 1)
    (π : OpenSimplex (D - 1)) {σ : Equiv.Perm (Fin (D - 1))} (hσ : permuteComp σ π ≠ π) :
    s' < aitchisonCutoff s' π σ ∧ aitchisonCutoff s' π σ < 1 := by
  have hα := Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr (by omega : 0 < D - 1))
    (Nat.cast_pos.mpr (by omega : 0 < D)))
  set E := Real.exp (dA π (permuteComp σ π) / Real.sqrt (((D - 1 : ℕ) : ℝ) / D))
  have hE_gt : 1 < E := Real.one_lt_exp_iff.mpr (div_pos (dA_pos_of_ne hσ.symm) hα)
  have hden : 0 < 1 - s' + s' * E := by nlinarith [sub_pos.mpr hs'1]
  have hnum := mul_pos (mul_pos hs'0 (sub_pos.mpr hs'1)) (sub_pos.mpr hE_gt)
  rw [aitchisonCutoff_def]
  change s' < s' * E / (1 - s' + s' * E) ∧ s' * E / (1 - s' + s' * E) < 1
  exact ⟨(lt_div_iff₀ hden).mpr (by linarith), (div_lt_one hden).mpr (by linarith)⟩
/-- Exact cutoff trichotomy for full Aitchison distance on $s \in (s', 1)$. -/
theorem dA_sinkEmbed_cutoff_trichotomy {D : ℕ} (hD : 2 ≤ D) {s' s : ℝ} (hs'0 : 0 < s')
    (hs'1 : s' < 1) (hs_gt : s' < s) (hs1 : s < 1) (π : OpenSimplex (D - 1))
    (σ : Equiv.Perm (Fin (D - 1))) :
    let hs0 : 0 < s := lt_trans hs'0 hs_gt
    let p_s := sinkEmbed hD hs0 hs1 π; let q := sinkEmbed hD hs'0 hs'1 π
    let r_s := sinkEmbed hD hs0 hs1 (permuteComp σ π)
    (dA p_s q < dA p_s r_s ↔ s < aitchisonCutoff s' π σ) ∧
    (dA p_s q = dA p_s r_s ↔ s = aitchisonCutoff s' π σ) ∧
    (dA p_s r_s < dA p_s q ↔ aitchisonCutoff s' π σ < s) := by
  intro hs0 p_s q r_s; set α : ℝ := Real.sqrt (((D - 1 : ℕ) : ℝ) / D)
  set B : ℝ := dA π (permuteComp σ π); set E : ℝ := Real.exp (B / α)
  have hα : 0 < α :=
    Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
  have h1s := sub_pos.mpr hs1; have h1s' := sub_pos.mpr hs'1; have hE_pos := Real.exp_pos (B / α)
  have hden_s := mul_pos hs'0 h1s; have hrat_pos := div_pos (mul_pos hs0 h1s') hden_s
  have hden_E : 0 < 1 - s' + s' * E := by positivity
  have hdA_pq : dA p_s q = α * Real.log (s * (1 - s') / (s' * (1 - s))) :=
    dA_sinkEmbed_same_content hD hs'0 hs'1 hs_gt hs1 π
  have hdA_pr : dA p_s r_s = α * Real.log E := by
    rw [dA_sinkEmbed_same_sink_perm, Real.log_exp]; exact (mul_div_cancel₀ B hα.ne').symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hdA_pq, hdA_pr, mul_lt_mul_iff_right₀ hα, Real.log_lt_log_iff hrat_pos hE_pos,
      div_lt_iff₀ hden_s, aitchisonCutoff_def]
    change s * (1 - s') < E * (s' * (1 - s)) ↔ s < s' * E / (1 - s' + s' * E)
    rw [lt_div_iff₀ hden_E]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [hdA_pq, hdA_pr, mul_right_inj' hα.ne',
      (Real.strictMonoOn_log.injOn).eq_iff hrat_pos hE_pos, div_eq_iff hden_s.ne',
      aitchisonCutoff_def]
    change s * (1 - s') = E * (s' * (1 - s)) ↔ s = s' * E / (1 - s' + s' * E)
    rw [eq_div_iff hden_E.ne']; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [hdA_pq, hdA_pr, mul_lt_mul_iff_right₀ hα, Real.log_lt_log_iff hE_pos hrat_pos,
      lt_div_iff₀ hden_s, aitchisonCutoff_def]
    change E * (s' * (1 - s)) < s * (1 - s') ↔ s' * E / (1 - s' + s' * E) < s
    rw [div_lt_iff₀ hden_E]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- The Table 1 witness satisfies $s = 9/10 < s_A$, explaining why full $d_A$ agrees across
keep-vs-drop conventions on Table 1 (`thm:reversal` (iv)). -/
theorem tableWitness_lt_aitchisonCutoff :
    (9 / 10 : ℝ) < aitchisonCutoff (D := 3) (7 / 10) tableContentPos (Equiv.swap 0 1) := by
  have htri := (dA_sinkEmbed_cutoff_trichotomy (by omega : 2 ≤ 3) (s' := 7 / 10) (s := 9 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) tableContentPos (Equiv.swap 0 1)).1
  rw [← tableWitnessP_eq_sinkEmbed, ← tableWitnessQ_eq_sinkEmbed, ← tableWitnessR_eq_sinkEmbed]
    at htri; exact htri.mp dA_tableWitnessP_tableWitnessQ_lt_PR
/-- As $s \uparrow 1$, the full Aitchison distance $d_A(p_s, q)$ diverges to $+\infty$. -/
theorem tendsto_dA_sinkEmbed_atTop {D : ℕ} (hD : 2 ≤ D) {s' : ℝ} (hs'0 : 0 < s') (hs'1 : s' < 1)
    (π : OpenSimplex (D - 1)) :
    Tendsto (fun s : ℝ ↦ if hs : 0 < s ∧ s < 1 then
        dA (sinkEmbed hD hs.1 hs.2 π) (sinkEmbed hD hs'0 hs'1 π) else 0) (𝓝[<] 1) atTop := by
  have hα : 0 < Real.sqrt (((D - 1 : ℕ) : ℝ) / D) :=
    Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
  have h1s' := sub_pos.mpr hs'1
  have hsub : Tendsto (fun s : ℝ ↦ 1 - s) (𝓝[<] 1) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨((continuous_const.sub continuous_id).tendsto 1).mono_left nhdsWithin_le_nhds
      |>.trans_eq (by simp), eventually_nhdsWithin_of_forall fun _ (hs : _ < 1) ↦ sub_pos.mpr hs⟩
  have hlin : Tendsto (fun s : ℝ ↦ ((1 - s') / (2 * s')) * (1 - s)⁻¹) (𝓝[<] 1) atTop :=
    Tendsto.const_mul_atTop (by positivity) (tendsto_inv_nhdsGT_zero.comp hsub)
  have hrat : Tendsto (fun s : ℝ ↦ s * (1 - s') / (s' * (1 - s))) (𝓝[<] 1) atTop := by
    refine tendsto_atTop_mono' _ ?_ hlin
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with s ⟨hs_half, hs1⟩
    have h1s := sub_pos.mpr hs1
    rw [show ((1 - s') / (2 * s')) * (1 - s)⁻¹ = (1 / 2) * (1 - s') / (s' * (1 - s)) by
      field_simp [hs'0.ne', h1s.ne']]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  refine (Tendsto.const_mul_atTop hα (Real.tendsto_log_atTop.comp hrat)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hs'1] with s ⟨hs_gt, hs1⟩
  have hs : 0 < s ∧ s < 1 := ⟨lt_trans hs'0 hs_gt, hs1⟩
  split_ifs; exact (dA_sinkEmbed_same_content hD hs'0 hs'1 hs_gt hs1 π).symm
/-- Above $s_A$, full $d_A$ reverses its ranking relative to sink deletion. -/
theorem exists_dA_ranking_flip {D : ℕ} (hD : 2 ≤ D) {s' : ℝ} (hs'0 : 0 < s') (hs'1 : s' < 1)
    (π : OpenSimplex (D - 1)) {σ : Equiv.Perm (Fin (D - 1))} (hσ : permuteComp σ π ≠ π) :
    ∃ (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1), aitchisonCutoff s' π σ < s ∧
      dA (sinkEmbed hD hs0 hs1 π) (sinkEmbed hD hs0 hs1 (permuteComp σ π)) <
        dA (sinkEmbed hD hs0 hs1 π) (sinkEmbed hD hs'0 hs'1 π) ∧
      dA (sinkDrop hD (sinkEmbed hD hs0 hs1 π)) (sinkDrop hD (sinkEmbed hD hs'0 hs'1 π)) <
        dA (sinkDrop hD (sinkEmbed hD hs0 hs1 π))
          (sinkDrop hD (sinkEmbed hD hs0 hs1 (permuteComp σ π))) := by
  have hcut := aitchisonCutoff_mem_Ioo hD hs'0 hs'1 π hσ
  let s : ℝ := (aitchisonCutoff s' π σ + 1) / 2
  have hs_cut : aitchisonCutoff s' π σ < s := by dsimp [s]; linarith [hcut.2]
  have hs1 : s < 1 := by dsimp [s]; linarith [hcut.2]
  have hs_gt := lt_trans hcut.1 hs_cut; have hs0 := lt_trans hs'0 hs_gt
  refine ⟨s, hs0, hs1, hs_cut,
    (dA_sinkEmbed_cutoff_trichotomy hD hs'0 hs'1 hs_gt hs1 π σ).2.2.mpr hs_cut, ?_⟩
  rw [sinkDrop_sinkEmbed, sinkDrop_sinkEmbed, sinkDrop_sinkEmbed, dA_self]
  exact dA_pos_of_ne hσ.symm
end Papers.arxiv_2608_14712
end
