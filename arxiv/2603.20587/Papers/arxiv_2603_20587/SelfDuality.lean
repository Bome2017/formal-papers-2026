module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Alcala, Rayna Andreeva, Vladimir A.
   Kobzar, Dustin G. Mixon, Sanghoon Na, Shashank Sule, Yangxinyu Xie, "Neural collapse in the
   orthoplex regime", arXiv:2603.20587 (v1), https://arxiv.org/abs/2603.20587. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_20587.Defs
public import Papers.arxiv_2603_20587.OrthoplexBound
public import Papers.arxiv_2603_20587.OrthoplexStructure
import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Self-Duality of Hardmax Codes in the Orthoplex Regime

This module formalizes Section 3 of `arXiv:2603.20587v1`, proving that softmax codes in the
orthoplex regime $d + 2 \le n \le 2d$ have no softmax rattlers, establishing Jiang et al.'s
self-duality equivalence from absence of softmax and Tammes rattlers, deducing self-duality
($h_{k,i} = w_k$) for every hardmax code in the orthoplex regime, and providing a
sign-convention counterexample for the literal printed definition of
$\mathcal{L}_{\mathrm{HM}}(W, H)$.

## Main declarations

- `no_softmax_rattlers`: every softmax code in $S^{d-1}$ with $d \ge 2$ and
  $d + 2 \le n \le 2d$ has no softmax rattler.
- `isSoftmaxCode_of_isHardmaxCode` and `exists_hardmaxCode_of_isSoftmaxCode`: Theorem C.7 of Jiang
  et al. (2024), showing that for every hardmax code $(W, H)$, $W$ is a softmax code, and
  conversely every softmax code $W$ extends to a hardmax code $(W, H)$.
- `selfduality_from_lack_of_rattlers`: when $n$-point softmax codes have no softmax rattlers and
  $n$-point spherical codes have no Tammes rattlers, every hardmax code $(W, H)$ satisfies
  $h_{k,i} = w_k$ if and only if softmax codes coincide with spherical codes.
- `exists_selfduality_from_lack_of_rattlers_witness`: unconditional non-degenerate joint-hypothesis
  witness for `selfduality_from_lack_of_rattlers` in $(d, n, m) = (2, 4, 1)$ together with a
  self-dual hardmax code $(W, H)$.
- `hardmaxCode_selfdual`: every hardmax code $(W, H)$ in the orthoplex regime satisfies
  $h_{k,i} = w_k$ for all $k \in [n]$ and $i \in [m]$.
- `exists_hardmaxCode_orthoplex`: unconditional non-degenerate witness showing that the
  2-dimensional cross-polytope forms a self-dual hardmax code.
- `hardmaxLossLiteral_orthoplex_counterexample`: explicit counterexample on the 2-dimensional
  orthoplex showing that the literal printed sign in line 133 of `nc_submitted_version.tex`
  violates self-duality.
- `not_isHardmaxCodeLiteral_selfdual_orthoplex`: explicit disproof of Theorem 5
  (`thm.selfduality`) under the literal printed hardmax objective `hardmaxLossLiteral`.

## Source correspondence

- `nc_submitted_version.tex`, Section 3 (`\ref{thm.selfduality}`,
  `\ref{prop.selfduality from lack of rattlers}`, and `\ref{softmax-norattler}`), and Section 1
  (line 133 sign-convention counterexample).
-/

namespace Papers.arxiv_2603_20587

open scoped InnerProductSpace
open Finset Set

/-! ### 1. Absence of Softmax Rattlers in the Orthoplex Regime -/

private lemma convexHull_sub_compl_mem_offDiag {d n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (A : Set (Fin n)) (j : Fin n)
    {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ convexHull ℝ (X '' A) ∩ convexHull ℝ (X '' Aᶜ)) :
    v ∈ convexHull ℝ (X '' {i | i ≠ j}) := by
  by_cases hj : j ∈ A
  · have hsub : Aᶜ ⊆ {i | i ≠ j} := fun i hi hji ↦ hi (hji ▸ hj)
    exact convexHull_mono (Set.image_mono hsub) hv.2
  · have hsub : A ⊆ {i | i ≠ j} := fun i hi hji ↦ hj (hji ▸ hi)
    exact convexHull_mono (Set.image_mono hsub) hv.1

public section

/-- **Lemma 8** (`softmax-norattler` in `nc_submitted_version.tex`): every softmax code in the
orthoplex regime $d \ge 2$ and $d + 2 \le n \le 2d$ has no softmax rattler. -/
theorem no_softmax_rattlers {d n : ℕ} (hd : 2 ≤ d)
    (hn_lo : d + 2 ≤ n) (hn_hi : n ≤ 2 * d)
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : IsSoftmaxCode X) (j : Fin n) :
    ¬ IsSoftmaxRattler X j := by
  have hn2 : 2 ≤ n := by omega
  have hX_min : IsSphericalCodeMin X :=
    (isSoftmaxCode_iff_isSphericalCodeMin hd hn_lo hn_hi X).mp hX
  obtain ⟨Y₀, hY₀_cfg, hY₀_α⟩ := (rankin_orthoplex_bound hd hn_lo).2.mpr hn_hi
  have hα_le : sphericalMaxInner X ≤ 0 := hY₀_α ▸ hX_min.2 Y₀ hY₀_cfg
  have hα_eq : sphericalMaxInner X = 0 :=
    le_antisymm hα_le ((rankin_orthoplex_bound hd hn_lo).1 X hX.1)
  have hδ_eq : softmaxSep X = 1 := (softmaxSep_eq_one_iff hd hn_lo hX.1).mpr hα_eq
  have hnot_aff : ¬ AffineIndependent ℝ X := by
    intro haff
    have hcard := haff.card_le_finrank_succ
    have hfin := Submodule.finrank_le (vectorSpan ℝ (Set.range X))
    rw [Fintype.card_fin] at hcard
    rw [finrank_euclideanSpace_fin] at hfin
    omega
  obtain ⟨A, hK_ne⟩ := Convex.radon_partition hnot_aff
  have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈
      convexHull ℝ (X '' A) ∩ convexHull ℝ (X '' Aᶜ) := by
    by_contra h0
    have hlt := convex_inter_avoids_zero_imp_softmaxSep_lt_one hX.1 hK_ne h0
    linarith
  have h0_off : (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (X '' {i | i ≠ j}) :=
    convexHull_sub_compl_mem_offDiag X A j h0_mem
  rw [isSoftmaxRattler_def, not_lt]
  calc Metric.infDist (X j) (convexHull ℝ (X '' {i | i ≠ j}))
      ≤ dist (X j) 0 := Metric.infDist_le_dist_of_mem h0_off
    _ = ‖X j‖ := by simp [dist_eq_norm]
    _ = 1 := hX.1.norm_eq_one j
    _ = softmaxSep X := hδ_eq.symm

end

/-! ### 2. Inner Minimization of Hardmax Loss and Self-Duality from Lack of Rattlers -/

private def offIdx {n : ℕ} (k : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun k' ↦ k' ≠ k

private lemma offIdx_nonempty {n : ℕ} (hn : 2 ≤ n) (k : Fin n) : (offIdx k).Nonempty := by
  let k' : Fin n := if k = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  refine ⟨k', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  dsimp [k']
  split_ifs with hk
  · subst hk
    simp [Fin.ext_iff]
  · exact Ne.symm hk

private lemma offHull_nonempty {d n : ℕ} (hn : 2 ≤ n)
    (W : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin n) :
    (convexHull ℝ (W '' {k' | k' ≠ k})).Nonempty := by
  obtain ⟨k', hk'⟩ := offIdx_nonempty hn k
  rw [offIdx, Finset.mem_filter] at hk'
  exact ⟨W k', subset_convexHull ℝ _ ⟨k', hk'.2, rfl⟩⟩

private lemma isCompact_offHull {d n : ℕ}
    (W : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin n) :
    IsCompact (convexHull ℝ (W '' {k' | k' ≠ k})) :=
  ((Set.toFinite {k' : Fin n | k' ≠ k}).image W).isCompact_convexHull (𝕜 := ℝ)

private lemma norm_le_one_of_mem_offHull {d n : ℕ}
    {W : Fin n → EuclideanSpace ℝ (Fin d)} (hW : IsSphericalConfig W) (k : Fin n)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ convexHull ℝ (W '' {k' | k' ≠ k})) :
    ‖y‖ ≤ 1 := by
  have hball : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    refine convexHull_min ?_ (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) hy
    rintro _ ⟨k', _, rfl⟩
    simp [hW.norm_eq_one k']
  simpa using hball

private noncomputable def classMargin {d n : ℕ}
    (W : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin n)
    (h : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup {r : ℝ | ∃ k' : Fin n, k' ≠ k ∧ r = ⟪W k' - W k, h⟫_ℝ}

private lemma inner_sub_le_classMargin {d n : ℕ}
    (W : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin n)
    (h : EuclideanSpace ℝ (Fin d)) {k' : Fin n} (hk' : k' ≠ k) :
    ⟪W k' - W k, h⟫_ℝ ≤ classMargin W k h := by
  rw [classMargin]
  have hbdd : BddAbove {r : ℝ | ∃ j : Fin n, j ≠ k ∧ r = ⟪W j - W k, h⟫_ℝ} := by
    refine ⟨‖h‖ * (‖W k‖ + ∑ j : Fin n, ‖W j‖), ?_⟩
    rintro _ ⟨j, _, rfl⟩
    have hj_le : ‖W j‖ ≤ ∑ i : Fin n, ‖W i‖ :=
      Finset.single_le_sum (fun i _ ↦ norm_nonneg (W i)) (Finset.mem_univ j)
    calc ⟪W j - W k, h⟫_ℝ
        ≤ ‖W j - W k‖ * ‖h‖ := real_inner_le_norm (W j - W k) h
      _ ≤ (‖W j‖ + ‖W k‖) * ‖h‖ :=
          mul_le_mul_of_nonneg_right (norm_sub_le (W j) (W k)) (norm_nonneg h)
      _ ≤ ‖h‖ * (‖W k‖ + ∑ i : Fin n, ‖W i‖) := by
          nlinarith [norm_nonneg h]
  exact le_csSup hbdd ⟨k', hk', rfl⟩

private lemma classMargin_eq_sup' {d n : ℕ} (hn : 2 ≤ n)
    (W : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin n)
    (h : EuclideanSpace ℝ (Fin d)) :
    classMargin W k h = (offIdx k).sup' (offIdx_nonempty hn k) fun k' ↦ ⟪W k' - W k, h⟫_ℝ := by
  apply le_antisymm
  · rw [classMargin]
    refine csSup_le ?_ ?_
    · obtain ⟨k', hk'⟩ := offIdx_nonempty hn k
      rw [offIdx, Finset.mem_filter] at hk'
      exact ⟨⟪W k' - W k, h⟫_ℝ, k', hk'.2, rfl⟩
    · rintro _ ⟨k', hk', rfl⟩
      exact Finset.le_sup' (fun j : Fin n ↦ ⟪W j - W k, h⟫_ℝ)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ k', hk'⟩)
  · refine Finset.sup'_le _ _ fun k' hk' ↦ ?_
    rw [offIdx, Finset.mem_filter] at hk'
    exact inner_sub_le_classMargin W k h hk'.2

private lemma classMargin_le_iff {d n : ℕ} (hn : 2 ≤ n)
    (W : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin n)
    (h : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    classMargin W k h ≤ r ↔ ∀ k' : Fin n, k' ≠ k → ⟪W k' - W k, h⟫_ℝ ≤ r := by
  rw [classMargin_eq_sup' hn]
  refine ⟨fun hle k' hk' ↦ ?_, fun hle ↦ Finset.sup'_le _ _ fun k' hk' ↦ ?_⟩
  · exact (Finset.le_sup' (fun j : Fin n ↦ ⟪W j - W k, h⟫_ℝ)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ k', hk'⟩)).trans hle
  · rw [offIdx, Finset.mem_filter] at hk'
    exact hle k' hk'.2

private lemma inner_hull_sub_le_classMargin {d n : ℕ}
    (W : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin n)
    (h : EuclideanSpace ℝ (Fin d)) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ convexHull ℝ (W '' {k' | k' ≠ k})) :
    ⟪y - W k, h⟫_ℝ ≤ classMargin W k h := by
  let H : Set (EuclideanSpace ℝ (Fin d)) := {z | ⟪z - W k, h⟫_ℝ ≤ classMargin W k h}
  have hH_conv : Convex ℝ H := by
    intro u hu v hv a b ha hb hab
    change ⟪(a • u + b • v) - W k, h⟫_ℝ ≤ classMargin W k h
    have hsplit : (a • u + b • v) - W k = a • (u - W k) + b • (v - W k) := by
      calc (a • u + b • v) - W k
          = (a • u + b • v) - (a + b) • W k := by rw [hab, one_smul]
        _ = a • (u - W k) + b • (v - W k) := by
            rw [add_smul, smul_sub, smul_sub]
            abel
    rw [hsplit, inner_add_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]
    calc a * ⟪u - W k, h⟫_ℝ + b * ⟪v - W k, h⟫_ℝ
        ≤ a * classMargin W k h + b * classMargin W k h :=
          add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
      _ = classMargin W k h := by
          calc a * classMargin W k h + b * classMargin W k h
              = (a + b) * classMargin W k h := by ring
            _ = classMargin W k h := by rw [hab, one_mul]
  refine convexHull_min ?_ hH_conv hy
  rintro _ ⟨k', hk', rfl⟩
  exact inner_sub_le_classMargin W k h hk'

private lemma classMargin_le_hardmaxLoss {d n m : ℕ} (hn : 2 ≤ n)
    (W : Fin n → EuclideanSpace ℝ (Fin d))
    (H : Fin n → Fin m → EuclideanSpace ℝ (Fin d))
    (k : Fin n) (i : Fin m) :
    classMargin W k (H k i) ≤ hardmaxLoss W H := by
  rw [classMargin_eq_sup' hn, hardmaxLoss_def]
  refine Finset.sup'_le _ _ fun k' hk' ↦ ?_
  rw [offIdx, Finset.mem_filter] at hk'
  have hbdd : BddAbove
      {r : ℝ | ∃ (a : Fin n) (b : Fin m) (a' : Fin n), a' ≠ a ∧ r = ⟪W a' - W a, H a b⟫_ℝ} := by
    refine ⟨∑ a : Fin n, ∑ b : Fin m, ∑ a' : Fin n, |⟪W a' - W a, H a b⟫_ℝ|, ?_⟩
    rintro _ ⟨a, b, a', _, rfl⟩
    have h1 : |⟪W a' - W a, H a b⟫_ℝ| ≤ ∑ j : Fin n, |⟪W j - W a, H a b⟫_ℝ| :=
      Finset.single_le_sum (f := fun j : Fin n ↦ |⟪W j - W a, H a b⟫_ℝ|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a')
    have h2 : ∑ j : Fin n, |⟪W j - W a, H a b⟫_ℝ| ≤
        ∑ l : Fin m, ∑ j : Fin n, |⟪W j - W a, H a l⟫_ℝ| :=
      Finset.single_le_sum (f := fun l : Fin m ↦ ∑ j : Fin n, |⟪W j - W a, H a l⟫_ℝ|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ b)
    have h3 : ∑ l : Fin m, ∑ j : Fin n, |⟪W j - W a, H a l⟫_ℝ| ≤
        ∑ c : Fin n, ∑ l : Fin m, ∑ j : Fin n, |⟪W j - W c, H c l⟫_ℝ| :=
      Finset.single_le_sum (f := fun c : Fin n ↦ ∑ l : Fin m, ∑ j : Fin n, |⟪W j - W c, H c l⟫_ℝ|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ a)
    exact (le_abs_self _).trans (h1.trans (h2.trans h3))
  exact le_csSup hbdd ⟨k, i, k', hk'.2, rfl⟩

private lemma hardmaxLoss_le_iff {d n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (W : Fin n → EuclideanSpace ℝ (Fin d))
    (H : Fin n → Fin m → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    hardmaxLoss W H ≤ r ↔ ∀ (k : Fin n) (i : Fin m), classMargin W k (H k i) ≤ r := by
  refine ⟨fun h k i ↦ (classMargin_le_hardmaxLoss hn W H k i).trans h, fun h ↦ ?_⟩
  rw [hardmaxLoss_def]
  refine csSup_le ?_ ?_
  · obtain ⟨k', hk'⟩ := offIdx_nonempty hn ⟨0, by omega⟩
    rw [offIdx, Finset.mem_filter] at hk'
    exact ⟨⟪W k' - W ⟨0, by omega⟩, H ⟨0, by omega⟩ ⟨0, by omega⟩⟫_ℝ,
      ⟨0, by omega⟩, ⟨0, by omega⟩, k', hk'.2, rfl⟩
  · rintro _ ⟨k, i, k', hk', rfl⟩
    exact (inner_sub_le_classMargin W k (H k i) hk').trans (h k i)

private lemma exists_offHull_proj {d n : ℕ} (hn : 2 ≤ n)
    (W : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin n) :
    ∃ v ∈ convexHull ℝ (W '' {k' | k' ≠ k}),
      ‖W k - v‖ = Metric.infDist (W k) (convexHull ℝ (W '' {k' | k' ≠ k})) ∧
      ∀ y ∈ convexHull ℝ (W '' {k' | k' ≠ k}), ⟪W k - v, y - v⟫_ℝ ≤ 0 := by
  let C := convexHull ℝ (W '' {k' | k' ≠ k})
  have hC_ne : C.Nonempty := offHull_nonempty hn W k
  have : Nonempty C := hC_ne.to_subtype
  have hC_comp : IsComplete C := (isCompact_offHull W k).isClosed.isComplete
  have hC_conv : Convex ℝ C := convex_convexHull ℝ _
  obtain ⟨v, hvC, hv_min⟩ := exists_norm_eq_iInf_of_complete_convex hC_ne hC_comp hC_conv (W k)
  have hinf_eq : Metric.infDist (W k) C = ⨅ w : C, ‖W k - w.1‖ := by
    rw [Metric.infDist_eq_iInf]
    refine le_antisymm (le_ciInf fun w ↦ ?_) (le_ciInf fun w ↦ ?_)
    · have hle := ciInf_le (f := fun z : C ↦ dist (W k) z.1)
        ⟨0, by rintro _ ⟨z, rfl⟩; exact dist_nonneg⟩ w
      simpa [dist_eq_norm] using hle
    · have hle := ciInf_le (f := fun z : C ↦ ‖W k - z.1‖)
        ⟨0, by rintro _ ⟨z, rfl⟩; exact norm_nonneg _⟩ w
      simpa [dist_eq_norm] using hle
  refine ⟨v, hvC, hv_min.trans hinf_eq.symm, ?_⟩
  exact (norm_eq_iInf_iff_real_inner_le_zero hC_conv hvC).mp hv_min

private lemma neg_infDist_le_classMargin_and_unique {d n : ℕ}
    (W : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin n)
    {v : EuclideanSpace ℝ (Fin d)} (hvC : v ∈ convexHull ℝ (W '' {k' | k' ≠ k}))
    (hv_dist : ‖W k - v‖ = Metric.infDist (W k) (convexHull ℝ (W '' {k' | k' ≠ k})))
    {h : EuclideanSpace ℝ (Fin d)} (hh : ‖h‖ = 1) :
    -Metric.infDist (W k) (convexHull ℝ (W '' {k' | k' ≠ k})) ≤ classMargin W k h ∧
      (0 < Metric.infDist (W k) (convexHull ℝ (W '' {k' | k' ≠ k})) →
        classMargin W k h ≤ -Metric.infDist (W k) (convexHull ℝ (W '' {k' | k' ≠ k})) →
        h = (Metric.infDist (W k) (convexHull ℝ (W '' {k' | k' ≠ k})))⁻¹ • (W k - v)) := by
  let r := Metric.infDist (W k) (convexHull ℝ (W '' {k' | k' ≠ k}))
  have h1 : ⟪v - W k, h⟫_ℝ ≤ classMargin W k h := inner_hull_sub_le_classMargin W k h hvC
  have h2 : -r ≤ ⟪v - W k, h⟫_ℝ := by
    have hcs : ⟪W k - v, h⟫_ℝ ≤ r := by
      calc ⟪W k - v, h⟫_ℝ ≤ ‖W k - v‖ * ‖h‖ := real_inner_le_norm (W k - v) h
        _ = r := by rw [hv_dist, hh, mul_one]
    have hneg : ⟪v - W k, h⟫_ℝ = -⟪W k - v, h⟫_ℝ := by
      rw [← neg_sub, inner_neg_left]
    linarith
  refine ⟨h2.trans h1, fun hr_pos hm_le ↦ ?_⟩
  have hinner_ge : r ≤ ⟪W k - v, h⟫_ℝ := by
    have hneg : ⟪v - W k, h⟫_ℝ = -⟪W k - v, h⟫_ℝ := by
      rw [← neg_sub, inner_neg_left]
    linarith
  have hinner_le : ⟪W k - v, h⟫_ℝ ≤ ‖W k - v‖ * ‖h‖ := real_inner_le_norm (W k - v) h
  have hcs_eq : ⟪W k - v, h⟫_ℝ = ‖W k - v‖ * ‖h‖ := by
    rw [hv_dist, hh, mul_one]
    exact le_antisymm (by simpa [hv_dist, hh] using hinner_le) hinner_ge
  have hcol := inner_eq_norm_mul_iff_real.mp hcs_eq
  rw [hh, one_smul, hv_dist] at hcol
  calc h = r⁻¹ • (r • h) := by rw [smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
    _ = r⁻¹ • (W k - v) := by rw [← hcol]

private lemma exists_unit_minimizer_classMargin {d n : ℕ} (hn : 2 ≤ n)
    {W : Fin n → EuclideanSpace ℝ (Fin d)} (hW : IsSphericalConfig W) (k : Fin n) :
    ∃ h : EuclideanSpace ℝ (Fin d), ‖h‖ = 1 ∧
      classMargin W k h ≤ -Metric.infDist (W k) (convexHull ℝ (W '' {k' | k' ≠ k})) := by
  obtain ⟨v, hvC, hv_dist, hv_proj⟩ := exists_offHull_proj hn W k
  let r := Metric.infDist (W k) (convexHull ℝ (W '' {k' | k' ≠ k}))
  have hr_nonneg : 0 ≤ r := Metric.infDist_nonneg
  rcases eq_or_lt_of_le hr_nonneg with hr0 | hr_pos
  · refine ⟨W k, hW.norm_eq_one k, (classMargin_le_iff hn W k (W k) (-r)).mpr fun k' hk' ↦ ?_⟩
    rw [← hr0, neg_zero]
    calc ⟪W k' - W k, W k⟫_ℝ
        = ⟪W k', W k⟫_ℝ - ⟪W k, W k⟫_ℝ := inner_sub_left (W k') (W k) (W k)
      _ ≤ 1 - 1 := by linarith [hW.inner_le_one k' k, hW.inner_self_eq_one k]
      _ = 0 := by ring
  · refine ⟨r⁻¹ • (W k - v), ?_, (classMargin_le_iff hn W k _ (-r)).mpr fun k' hk' ↦ ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), hv_dist,
        inv_mul_cancel₀ hr_pos.ne']
    · have hwk'_mem : W k' ∈ convexHull ℝ (W '' {j | j ≠ k}) :=
        subset_convexHull ℝ _ ⟨k', hk', rfl⟩
      have hproj := hv_proj (W k') hwk'_mem
      have hinner_sub : ⟪W k' - W k, W k - v⟫_ℝ ≤ -r ^ 2 := by
        have hsplit : W k' - W k = (W k' - v) - (W k - v) := by abel
        rw [hsplit, inner_sub_left, real_inner_comm (W k - v) (W k' - v),
          real_inner_self_eq_norm_sq, hv_dist]
        linarith
      rw [inner_smul_right]
      have hr_ne : r ≠ 0 := hr_pos.ne'
      calc r⁻¹ * ⟪W k' - W k, W k - v⟫_ℝ
          ≤ r⁻¹ * (-r ^ 2) := mul_le_mul_of_nonneg_left hinner_sub (inv_nonneg.mpr hr_pos.le)
        _ = -(r⁻¹ * r * r) := by ring
        _ = -r := by rw [inv_mul_cancel₀ hr_ne, one_mul]

private lemma neg_softmaxSep_le_hardmaxLoss {d n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (W : Fin n → EuclideanSpace ℝ (Fin d))
    {H : Fin n → Fin m → EuclideanSpace ℝ (Fin d)} (hH : ∀ k : Fin n, IsSphericalConfig (H k)) :
    -softmaxSep W ≤ hardmaxLoss W H := by
  obtain ⟨k, hk⟩ := exists_eq_softmaxSep (by omega) W
  obtain ⟨v, hvC, hv_dist, _⟩ := exists_offHull_proj hn W k
  let i₀ : Fin m := ⟨0, by omega⟩
  have h1 := (neg_infDist_le_classMargin_and_unique W k hvC hv_dist ((hH k).norm_eq_one i₀)).1
  have h2 := classMargin_le_hardmaxLoss hn W H k i₀
  linarith

private lemma exists_optimal_hardmax_features {d n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    {W : Fin n → EuclideanSpace ℝ (Fin d)} (hW : IsSphericalConfig W) :
    ∃ H : Fin n → Fin m → EuclideanSpace ℝ (Fin d),
      (∀ k : Fin n, IsSphericalConfig (H k)) ∧ hardmaxLoss W H = -softmaxSep W := by
  choose h_opt hh_norm hh_margin using fun k : Fin n ↦ exists_unit_minimizer_classMargin hn hW k
  let H : Fin n → Fin m → EuclideanSpace ℝ (Fin d) := fun k _ ↦ h_opt k
  have hH_cfg : ∀ k : Fin n, IsSphericalConfig (H k) := fun k _ ↦ hh_norm k
  refine ⟨H, hH_cfg, le_antisymm ?_ (neg_softmaxSep_le_hardmaxLoss hn hm W hH_cfg)⟩
  rw [hardmaxLoss_le_iff hn hm]
  intro k _
  have hsep : softmaxSep W ≤ Metric.infDist (W k) (convexHull ℝ (W '' {k' | k' ≠ k})) :=
    softmaxSep_le_infDist W k
  exact (hh_margin k).trans (neg_le_neg hsep)

private lemma hardmaxLoss_self_eq {d n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    {W : Fin n → EuclideanSpace ℝ (Fin d)} (hW : IsSphericalConfig W) :
    hardmaxLoss W (fun k (_ : Fin m) ↦ W k) = sphericalMaxInner W - 1 := by
  let H_self : Fin n → Fin m → EuclideanSpace ℝ (Fin d) := fun k _ ↦ W k
  apply le_antisymm
  · rw [hardmaxLoss_le_iff hn hm]
    intro k _
    rw [classMargin_le_iff hn]
    intro k' hk'
    rw [inner_sub_left, hW.inner_self_eq_one k]
    linarith [inner_le_sphericalMaxInner W hk']
  · obtain ⟨k', k, hk'k, heq⟩ := exists_eq_sphericalMaxInner hn W
    let i₀ : Fin m := ⟨0, by omega⟩
    have h1 : ⟪W k' - W k, W k⟫_ℝ ≤ classMargin W k (H_self k i₀) :=
      inner_sub_le_classMargin W k (H_self k i₀) hk'k
    have h2 : classMargin W k (H_self k i₀) ≤ hardmaxLoss W H_self :=
      classMargin_le_hardmaxLoss hn W H_self k i₀
    rw [inner_sub_left, hW.inner_self_eq_one k, heq] at h1
    linarith

public section

/-- **Theorem C.7 in Jiang et al. (2024), first direction** (`nc_submitted_version.tex`, Section 1):
for every hardmax code $(W, H)$, $W$ is a softmax code. -/
theorem isSoftmaxCode_of_isHardmaxCode {d n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    {W : Fin n → EuclideanSpace ℝ (Fin d)}
    {H : Fin n → Fin m → EuclideanSpace ℝ (Fin d)}
    (hWH : IsHardmaxCode W H) :
    IsSoftmaxCode W := by
  refine ⟨hWH.1, fun Y hY ↦ ?_⟩
  obtain ⟨H_Y, hH_Y_cfg, hH_Y_loss⟩ := exists_optimal_hardmax_features hn hm hY
  have h1 : -softmaxSep W ≤ hardmaxLoss W H := neg_softmaxSep_le_hardmaxLoss hn hm W hWH.2.1
  have h2 : hardmaxLoss W H ≤ hardmaxLoss Y H_Y := hWH.2.2 Y H_Y hY hH_Y_cfg
  linarith

private lemma isHardmaxCode_of_optimal_on_softmaxCode {d n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    {W : Fin n → EuclideanSpace ℝ (Fin d)} (hW : IsSoftmaxCode W)
    {H : Fin n → Fin m → EuclideanSpace ℝ (Fin d)} (hH : ∀ k : Fin n, IsSphericalConfig (H k))
    (hloss : hardmaxLoss W H = -softmaxSep W) :
    IsHardmaxCode W H := by
  refine ⟨hW.1, hH, fun W' H' hW' hH' ↦ ?_⟩
  have h1 : -softmaxSep W' ≤ hardmaxLoss W' H' := neg_softmaxSep_le_hardmaxLoss hn hm W' hH'
  have h2 : softmaxSep W' ≤ softmaxSep W := hW.2 W' hW'
  linarith

/-- **Theorem C.7 in Jiang et al. (2024), second direction**
(`nc_submitted_version.tex`, Section 1): every softmax code $W$ can be extended to a hardmax code
$(W, H)$. -/
theorem exists_hardmaxCode_of_isSoftmaxCode {d n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    {W : Fin n → EuclideanSpace ℝ (Fin d)} (hW : IsSoftmaxCode W) :
    ∃ H : Fin n → Fin m → EuclideanSpace ℝ (Fin d), IsHardmaxCode W H := by
  obtain ⟨H, hH_cfg, hH_loss⟩ := exists_optimal_hardmax_features hn hm hW.1
  exact ⟨H, isHardmaxCode_of_optimal_on_softmaxCode hn hm hW hH_cfg hH_loss⟩

end

private lemma softmaxSep_pos_of_isSoftmaxCode {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n)
    {W : Fin n → EuclideanSpace ℝ (Fin d)} (hW : IsSoftmaxCode W) :
    0 < softmaxSep W := by
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  let e1 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨1, by omega⟩ 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he1_norm : ‖e1‖ = 1 := by simp [e1]
  have he01_inner : ⟪e0, e1⟫_ℝ = 0 := by
    simp [e0, e1, EuclideanSpace.inner_single_left, Fin.ext_iff]
  let t : Fin n → ℝ := fun k ↦ (k.1 : ℝ) + 1
  have ht_pos : ∀ k : Fin n, 0 < t k := fun k ↦ by
    dsimp [t]
    positivity
  have hden_pos : ∀ k : Fin n, 0 < 1 + (t k) ^ 2 := fun k ↦ by
    have := ht_pos k
    positivity
  let Y : Fin n → EuclideanSpace ℝ (Fin d) := fun k ↦
    ((1 - (t k) ^ 2) / (1 + (t k) ^ 2)) • e0 + ((2 * t k) / (1 + (t k) ^ 2)) • e1
  have hY_inner : ∀ i j : Fin n,
      ⟪Y i, Y j⟫_ℝ = 1 - 2 * (t i - t j) ^ 2 / ((1 + (t i) ^ 2) * (1 + (t j) ^ 2)) := by
    intro i j
    dsimp [Y]
    rw [inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, he0_norm, real_inner_self_eq_norm_sq, he1_norm,
      real_inner_comm e0 e1, he01_inner]
    simp only [conj_trivial, one_pow, mul_one, mul_zero, add_zero, zero_add]
    have hdi : 1 + (t i) ^ 2 ≠ 0 := (hden_pos i).ne'
    have hdj : 1 + (t j) ^ 2 ≠ 0 := (hden_pos j).ne'
    field_simp
    ring
  have hY_cfg : IsSphericalConfig Y := by
    intro k
    have hsq : ‖Y k‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hY_inner k k]
      simp
    nlinarith [norm_nonneg (Y k)]
  have hY_lt_one : ∀ i j : Fin n, i ≠ j → ⟪Y i, Y j⟫_ℝ < 1 := by
    intro i j hij
    rw [hY_inner i j]
    have hne : t i ≠ t j := by
      dsimp [t]
      intro heq
      apply hij
      exact Fin.ext (Nat.cast_injective (add_right_cancel heq))
    have hnum_pos : 0 < 2 * (t i - t j) ^ 2 := by
      have : 0 < (t i - t j) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      linarith
    have hden_pos' : 0 < (1 + (t i) ^ 2) * (1 + (t j) ^ 2) :=
      mul_pos (hden_pos i) (hden_pos j)
    have hdiv_pos : 0 < 2 * (t i - t j) ^ 2 / ((1 + (t i) ^ 2) * (1 + (t j) ^ 2)) :=
      div_pos hnum_pos hden_pos'
    linarith
  have hY_sep_pos : 0 < softmaxSep Y := by
    obtain ⟨j, hj⟩ := exists_eq_softmaxSep (by omega) Y
    rw [← hj]
    obtain ⟨v, hvC, hv_dist, _⟩ := exists_offHull_proj hn Y j
    rw [← hv_dist]
    refine norm_pos_iff.mpr fun hv0 ↦ ?_
    have hv_eq : v = Y j := (sub_eq_zero.mp hv0).symm
    have hYJ_mem : Y j ∈ convexHull ℝ (Y '' {i | i ≠ j}) := hv_eq ▸ hvC
    let c : ℝ := (offIdx j).sup' (offIdx_nonempty hn j) fun i ↦ ⟪Y i, Y j⟫_ℝ
    have hc_lt : c < 1 := by
      rw [Finset.sup'_lt_iff]
      intro i hi
      rw [offIdx, Finset.mem_filter] at hi
      exact hY_lt_one i j hi.2
    let H : Set (EuclideanSpace ℝ (Fin d)) := {z | ⟪z, Y j⟫_ℝ ≤ c}
    have hH_conv : Convex ℝ H := by
      intro u hu v' hv' a b ha hb hab
      change ⟪a • u + b • v', Y j⟫_ℝ ≤ c
      rw [inner_add_left, inner_smul_left, inner_smul_left]
      simp only [conj_trivial]
      calc a * ⟪u, Y j⟫_ℝ + b * ⟪v', Y j⟫_ℝ
          ≤ a * c + b * c :=
            add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv' hb)
        _ = c := by
            calc a * c + b * c = (a + b) * c := by ring
              _ = c := by rw [hab, one_mul]
    have hYJ_H : Y j ∈ H := by
      refine convexHull_min ?_ hH_conv hYJ_mem
      rintro _ ⟨i, hij, rfl⟩
      exact Finset.le_sup' (fun k' : Fin n ↦ ⟪Y k', Y j⟫_ℝ)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩)
    have h1 : ⟪Y j, Y j⟫_ℝ ≤ c := hYJ_H
    rw [hY_cfg.inner_self_eq_one j] at h1
    linarith
  exact hY_sep_pos.trans_le (hW.2 Y hY_cfg)

private lemma softmaxSep_pos_of_isSoftmaxCode_of_no_rattlers {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n)
    (h_soft : ∀ W' : Fin n → EuclideanSpace ℝ (Fin d),
      IsSoftmaxCode W' → ∀ j : Fin n, ¬ IsSoftmaxRattler W' j)
    {W : Fin n → EuclideanSpace ℝ (Fin d)} (hW : IsSoftmaxCode W) :
    0 < softmaxSep W := by
  by_cases hd2 : 2 ≤ d
  · exact softmaxSep_pos_of_isSoftmaxCode hd2 hn hW
  · have hd1 : d = 1 := by omega
    subst hd1
    by_cases hn2 : n = 2
    · subst hn2
      let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
      have he0_norm : ‖e0‖ = 1 := by simp [e0]
      let Y : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun k ↦ if k.1 = 0 then e0 else -e0
      have hY_cfg : IsSphericalConfig Y := by
        intro k
        fin_cases k <;> simp [Y, he0_norm]
      have hdist_two : dist e0 (-e0) = 2 := by
        rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ e0, norm_smul,
          Real.norm_of_nonneg (by norm_num), he0_norm]
        norm_num
      have hY_sep : softmaxSep Y = 2 := by
        obtain ⟨j, hj⟩ := exists_eq_softmaxSep (by omega) Y
        rw [← hj]
        fin_cases j <;> dsimp
        · have hset : ({i : Fin 2 | i ≠ (0 : Fin 2)} : Set (Fin 2)) = {1} := by
            ext i
            fin_cases i <;> simp
          rw [hset, Set.image_singleton, convexHull_singleton, Metric.infDist_singleton]
          simpa [Y] using hdist_two
        · have hset : ({i : Fin 2 | i ≠ (1 : Fin 2)} : Set (Fin 2)) = {0} := by
            ext i
            fin_cases i <;> simp
          rw [hset, Set.image_singleton, convexHull_singleton, Metric.infDist_singleton, dist_comm]
          simpa [Y] using hdist_two
      have hY_pos : 0 < softmaxSep Y := by linarith
      exact hY_pos.trans_le (hW.2 Y hY_cfg)
    · have hn3 : 3 ≤ n := by omega
      have hsep_nonneg : ∀ Z : Fin n → EuclideanSpace ℝ (Fin 1), 0 ≤ softmaxSep Z := by
        intro Z
        obtain ⟨j₀, hj₀⟩ := exists_eq_softmaxSep (by omega) Z
        exact hj₀ ▸ Metric.infDist_nonneg
      have hsep_zero : ∀ Y : Fin n → EuclideanSpace ℝ (Fin 1),
          IsSphericalConfig Y → softmaxSep Y = 0 := by
        intro Y hY
        have hcoord : ∀ i : Fin n, Y i 0 = 1 ∨ Y i 0 = -1 := by
          intro i
          have hsq : (Y i 0) ^ 2 = 1 := by
            have hnorm := hY.norm_eq_one i
            have h1 : ‖Y i‖ ^ 2 = 1 := by rw [hnorm, one_pow]
            rw [EuclideanSpace.norm_sq_eq] at h1
            simpa using h1
          exact sq_eq_one_iff.mp hsq
        let f : Fin n → Bool := fun i ↦ decide (0 < Y i 0)
        have hcard : Fintype.card Bool < Fintype.card (Fin n) := by
          simp
          omega
        obtain ⟨i₁, i₂, hi_ne, hi_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
        have hY_eq : Y i₁ = Y i₂ := by
          ext a
          fin_cases a
          rcases hcoord i₁ with h1 | h1 <;> rcases hcoord i₂ with h2 | h2
          · exact h1.trans h2.symm
          · simp [f, h1, h2] at hi_eq
            norm_num at hi_eq
          · simp [f, h1, h2] at hi_eq
            norm_num at hi_eq
          · exact h1.trans h2.symm
        have hmem : Y i₁ ∈ convexHull ℝ (Y '' {i | i ≠ i₁}) := by
          rw [hY_eq]
          exact subset_convexHull ℝ _ ⟨i₂, hi_ne.symm, rfl⟩
        have hinf0 : Metric.infDist (Y i₁) (convexHull ℝ (Y '' {i | i ≠ i₁})) = 0 :=
          Metric.infDist_zero_of_mem hmem
        exact le_antisymm ((softmaxSep_le_infDist Y i₁).trans hinf0.le) (hsep_nonneg Y)
      let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
      have he0_norm : ‖e0‖ = 1 := by simp [e0]
      let X : Fin n → EuclideanSpace ℝ (Fin 1) := fun i ↦ if i.1 = 0 then e0 else -e0
      have hX_cfg : IsSphericalConfig X := by
        intro i
        by_cases hi : i.1 = 0 <;> simp [X, hi, he0_norm]
      have hX_soft : IsSoftmaxCode X := by
        refine ⟨hX_cfg, fun Y hY ↦ ?_⟩
        rw [hsep_zero Y hY]
        exact hsep_nonneg X
      let i₀ : Fin n := ⟨0, by omega⟩
      have hX_off : X '' {i | i ≠ i₀} = {-e0} := by
        ext z
        simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        refine ⟨?_, ?_⟩
        · rintro ⟨i, hi, rfl⟩
          have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
          simp [X, hi0]
        · rintro rfl
          refine ⟨⟨1, by omega⟩, ?_, ?_⟩
          · intro h
            have : (1 : ℕ) = 0 := congrArg Fin.val h
            omega
          · have h10 : (⟨1, by omega⟩ : Fin n).1 ≠ 0 := by simp
            simp [X, h10]
      have hinf_two : Metric.infDist (X i₀) (convexHull ℝ (X '' {i | i ≠ i₀})) = 2 := by
        rw [hX_off, convexHull_singleton, Metric.infDist_singleton]
        have hXi0 : X i₀ = e0 := by simp [X, i₀]
        rw [hXi0, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ e0, norm_smul,
          Real.norm_of_nonneg (by norm_num), he0_norm]
        norm_num
      have hnot_rat := h_soft X hX_soft i₀
      rw [isSoftmaxRattler_def, hsep_zero X hX_cfg, hinf_two] at hnot_rat
      norm_num at hnot_rat

private lemma norm_add_smul_ortho_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w u : E} (hw : ‖w‖ = 1) (hu : ⟪u, w⟫_ℝ = 0) (t : ℝ) :
    ‖w + t • u‖ ^ 2 = 1 + t ^ 2 * ‖u‖ ^ 2 := by
  rw [norm_add_sq_real, hw, real_inner_comm (t • u) w, inner_smul_left, hu, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  simp only [conj_trivial, mul_zero, one_pow, add_zero]

private lemma ortho_pert_prod_norm_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w₁ w₂ u₁ u₂ : E} (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1)
    (hu₁ : ⟪u₁, w₁⟫_ℝ = 0) (hu₂ : ⟪u₂, w₂⟫_ℝ = 0)
    (α : ℝ) {t : ℝ} (ht_pos : 0 < t) (ht1 : t < 1) :
    1 ≤ ‖w₁ + t • u₁‖ * ‖w₂ + t • u₂‖ ∧
      α - t ^ 2 * (|α| * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 + ‖u₁‖ ^ 2 * ‖u₂‖ ^ 2)) ≤
        α * (‖w₁ + t • u₁‖ * ‖w₂ + t • u₂‖) := by
  have h1_ge : 1 ≤ ‖w₁ + t • u₁‖ := by
    have hsq : 1 ≤ ‖w₁ + t • u₁‖ ^ 2 := by
      rw [norm_add_smul_ortho_sq hw₁ hu₁ t]
      nlinarith [sq_nonneg t, sq_nonneg ‖u₁‖]
    nlinarith [norm_nonneg (w₁ + t • u₁)]
  have h2_ge : 1 ≤ ‖w₂ + t • u₂‖ := by
    have hsq : 1 ≤ ‖w₂ + t • u₂‖ ^ 2 := by
      rw [norm_add_smul_ortho_sq hw₂ hu₂ t]
      nlinarith [sq_nonneg t, sq_nonneg ‖u₂‖]
    nlinarith [norm_nonneg (w₂ + t • u₂)]
  set D : ℝ := ‖w₁ + t • u₁‖ * ‖w₂ + t • u₂‖
  have hD_ge : 1 ≤ D := by
    calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
      _ ≤ ‖w₁ + t • u₁‖ * ‖w₂ + t • u₂‖ :=
          mul_le_mul h1_ge h2_ge zero_le_one (zero_le_one.trans h1_ge)
  set C : ℝ := ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 + ‖u₁‖ ^ 2 * ‖u₂‖ ^ 2
  have hC_nonneg : 0 ≤ C := by dsimp [C]; positivity
  have ht2_nonneg : 0 ≤ t ^ 2 := sq_nonneg t
  have hD_le : D ≤ 1 + t ^ 2 * C := by
    have hsq_le : D ^ 2 ≤ 1 + t ^ 2 * C := by
      have hD_sq : D ^ 2 = (1 + t ^ 2 * ‖u₁‖ ^ 2) * (1 + t ^ 2 * ‖u₂‖ ^ 2) := by
        calc D ^ 2 = ‖w₁ + t • u₁‖ ^ 2 * ‖w₂ + t • u₂‖ ^ 2 := by dsimp [D]; ring
          _ = (1 + t ^ 2 * ‖u₁‖ ^ 2) * (1 + t ^ 2 * ‖u₂‖ ^ 2) := by
              rw [norm_add_smul_ortho_sq hw₁ hu₁ t, norm_add_smul_ortho_sq hw₂ hu₂ t]
      rw [hD_sq]
      have ht4 : t ^ 4 ≤ t ^ 2 := by
        have ht2_le1 : t ^ 2 ≤ 1 := by nlinarith
        calc t ^ 4 = t ^ 2 * t ^ 2 := by ring
          _ ≤ 1 * t ^ 2 := mul_le_mul_of_nonneg_right ht2_le1 ht2_nonneg
          _ = t ^ 2 := one_mul _
      have hc : t ^ 4 * (‖u₁‖ ^ 2 * ‖u₂‖ ^ 2) ≤ t ^ 2 * (‖u₁‖ ^ 2 * ‖u₂‖ ^ 2) :=
        mul_le_mul_of_nonneg_right ht4 (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      have hexp : (1 + t ^ 2 * ‖u₁‖ ^ 2) * (1 + t ^ 2 * ‖u₂‖ ^ 2) =
          1 + t ^ 2 * ‖u₁‖ ^ 2 + t ^ 2 * ‖u₂‖ ^ 2 + t ^ 4 * (‖u₁‖ ^ 2 * ‖u₂‖ ^ 2) := by ring
      have hC_eq : 1 + t ^ 2 * C =
          1 + t ^ 2 * ‖u₁‖ ^ 2 + t ^ 2 * ‖u₂‖ ^ 2 + t ^ 2 * (‖u₁‖ ^ 2 * ‖u₂‖ ^ 2) := by
        dsimp [C]; ring
      linarith
    have hsq_rhs : 1 + t ^ 2 * C ≤ (1 + t ^ 2 * C) ^ 2 := by
      have htC : 0 ≤ t ^ 2 * C := mul_nonneg ht2_nonneg hC_nonneg
      nlinarith
    nlinarith [zero_le_one.trans hD_ge, mul_nonneg ht2_nonneg hC_nonneg]
  refine ⟨hD_ge, ?_⟩
  have hdiff_le : D - 1 ≤ t ^ 2 * C := by linarith
  have hdiff_nonneg : 0 ≤ D - 1 := sub_nonneg.mpr hD_ge
  have habs_mul : -(|α| * (D - 1)) ≤ α * (D - 1) := by
    calc -(|α| * (D - 1)) = (-|α|) * (D - 1) := by ring
      _ ≤ α * (D - 1) := mul_le_mul_of_nonneg_right (neg_abs_le α) hdiff_nonneg
  have hscale : |α| * (D - 1) ≤ |α| * (t ^ 2 * C) :=
    mul_le_mul_of_nonneg_left hdiff_le (abs_nonneg α)
  calc α - t ^ 2 * (|α| * C)
      = α - |α| * (t ^ 2 * C) := by ring
    _ ≤ α - |α| * (D - 1) := by linarith
    _ ≤ α + α * (D - 1) := by linarith
    _ = α * D := by ring

private lemma softmaxSep_add_sphericalMaxInner_le_one {d n : ℕ} (hn : 2 ≤ n)
    {W : Fin n → EuclideanSpace ℝ (Fin d)} (hδ_pos : 0 < softmaxSep W)
    (hW_soft : IsSoftmaxCode W) (hW_min : IsSphericalCodeMin W)
    (h_no_soft : ∀ j : Fin n, ¬ IsSoftmaxRattler W j) :
    softmaxSep W + sphericalMaxInner W ≤ 1 := by
  let δ := softmaxSep W
  let α := sphericalMaxInner W
  by_contra hgt
  push Not at hgt
  have h1α_lt_δ : 1 - α < δ := by linarith
  choose v hvC hv_dist hv_proj using fun k : Fin n ↦ exists_offHull_proj hn W k
  have hv_dist_δ : ∀ k : Fin n, ‖W k - v k‖ = δ := by
    intro k
    have hnot : ¬ softmaxSep W < Metric.infDist (W k) (convexHull ℝ (W '' {i | i ≠ k})) := by
      have h := h_no_soft k
      rwa [isSoftmaxRattler_def] at h
    have hle : Metric.infDist (W k) (convexHull ℝ (W '' {i | i ≠ k})) ≤ δ := not_lt.mp hnot
    rw [hv_dist k]
    exact le_antisymm hle (softmaxSep_le_infDist W k)
  let u : Fin n → EuclideanSpace ℝ (Fin d) := fun k ↦
    (W k - v k) - ⟪W k - v k, W k⟫_ℝ • W k
  have hu_ortho : ∀ k : Fin n, ⟪u k, W k⟫_ℝ = 0 := by
    intro k
    dsimp [u]
    rw [inner_sub_left, inner_smul_left, hW_soft.1.inner_self_eq_one k]
    simp
  have hv_inner_bound : ∀ k : Fin n, 0 ≤ 1 - ⟪v k, W k⟫_ℝ ∧ 1 - ⟪v k, W k⟫_ℝ ≤ δ := by
    intro k
    have hv_norm : ‖v k‖ ≤ 1 := norm_le_one_of_mem_offHull hW_soft.1 k (hvC k)
    have hinner_le : ⟪v k, W k⟫_ℝ ≤ 1 := by
      calc ⟪v k, W k⟫_ℝ ≤ ‖v k‖ * ‖W k‖ := real_inner_le_norm (v k) (W k)
        _ ≤ 1 * 1 := mul_le_mul hv_norm (hW_soft.1.norm_eq_one k).le (norm_nonneg _) zero_le_one
        _ = 1 := mul_one 1
    have hcs_δ : 1 - ⟪v k, W k⟫_ℝ ≤ δ := by
      calc 1 - ⟪v k, W k⟫_ℝ
          = ⟪W k, W k⟫_ℝ - ⟪W k, v k⟫_ℝ := by
            rw [hW_soft.1.inner_self_eq_one k, real_inner_comm (W k) (v k)]
        _ = ⟪W k, W k - v k⟫_ℝ := (inner_sub_right (W k) (W k) (v k)).symm
        _ ≤ ‖W k‖ * ‖W k - v k‖ := real_inner_le_norm (W k) (W k - v k)
        _ = δ := by rw [hW_soft.1.norm_eq_one k, hv_dist_δ k, one_mul]
    exact ⟨by linarith, hcs_δ⟩
  have hu_dir_neg : ∀ k' k : Fin n, k' ≠ k → ⟪W k', W k⟫_ℝ = α →
      ⟪W k' - W k, u k⟫_ℝ < 0 := by
    intro k' k hk'k heq
    have hwk'_mem : W k' ∈ convexHull ℝ (W '' {j | j ≠ k}) :=
      subset_convexHull ℝ _ ⟨k', hk'k, rfl⟩
    have hproj := hv_proj k (W k') hwk'_mem
    have hsplit : ⟪W k' - W k, u k⟫_ℝ =
        ⟪W k - v k, W k' - v k⟫_ℝ - δ ^ 2 + (1 - ⟪v k, W k⟫_ℝ) * (1 - α) := by
      have hvec : W k' - W k = (W k' - v k) - (W k - v k) := by abel
      rw [inner_sub_right, inner_smul_right]
      have h1 : ⟪W k' - W k, W k - v k⟫_ℝ = ⟪W k - v k, W k' - v k⟫_ℝ - δ ^ 2 := by
        rw [hvec, inner_sub_left, real_inner_comm (W k' - v k) (W k - v k),
          real_inner_self_eq_norm_sq, hv_dist_δ k]
      have h2 : ⟪W k - v k, W k⟫_ℝ = 1 - ⟪v k, W k⟫_ℝ := by
        rw [inner_sub_left, hW_soft.1.inner_self_eq_one k]
      have h3 : ⟪W k' - W k, W k⟫_ℝ = α - 1 := by
        rw [inner_sub_left, hW_soft.1.inner_self_eq_one k, heq]
      rw [h1, h2, h3]
      ring
    obtain ⟨h0_le, h_le_δ⟩ := hv_inner_bound k
    rcases eq_or_lt_of_le h0_le with h0 | hpos
    · rw [hsplit, ← h0]
      nlinarith
    · have hprod : (1 - ⟪v k, W k⟫_ℝ) * (1 - α) < δ ^ 2 := by
        calc (1 - ⟪v k, W k⟫_ℝ) * (1 - α)
            < (1 - ⟪v k, W k⟫_ℝ) * δ := mul_lt_mul_of_pos_left h1α_lt_δ hpos
          _ ≤ δ * δ := mul_le_mul_of_nonneg_right h_le_δ hδ_pos.le
          _ = δ ^ 2 := (sq δ).symm
      linarith
  let W_pert : ℝ → Fin n → EuclideanSpace ℝ (Fin d) := fun t k ↦
    ‖W k + t • u k‖⁻¹ • (W k + t • u k)
  have hW_pert_cfg : ∀ {t : ℝ}, 0 < t → t < 1 → IsSphericalConfig (W_pert t) := by
    intro t ht_pos ht1 k
    have h1 := (ortho_pert_prod_norm_bound (hW_soft.1.norm_eq_one k) (hW_soft.1.norm_eq_one k)
      (hu_ortho k) (hu_ortho k) α ht_pos ht1).1
    have hpos : 0 < ‖W k + t • u k‖ := by
      nlinarith [norm_nonneg (W k + t • u k)]
    dsimp [W_pert]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  have hex_pair_t : ∀ p : Fin n × Fin n, p.1 ≠ p.2 →
      ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧
        ∀ t : ℝ, 0 < t → t < t₀ → ⟪W_pert t p.1, W_pert t p.2⟫_ℝ < α := by
    rintro ⟨k', k⟩ hk'k
    have hle_α : ⟪W k', W k⟫_ℝ ≤ α := inner_le_sphericalMaxInner W hk'k
    rcases lt_or_eq_of_le hle_α with hlt | heq
    · let gap : ℝ := α - ⟪W k', W k⟫_ℝ
      have hgap : 0 < gap := sub_pos.mpr hlt
      let M : ℝ := |⟪W k', u k⟫_ℝ| + |⟪u k', W k⟫_ℝ| + |⟪u k', u k⟫_ℝ| +
        |α| * (‖u k'‖ ^ 2 + ‖u k‖ ^ 2 + ‖u k'‖ ^ 2 * ‖u k‖ ^ 2) + 1
      have hM_pos : 0 < M := by dsimp [M]; positivity
      refine ⟨min 1 (gap / M), lt_min zero_lt_one (div_pos hgap hM_pos), min_le_left _ _,
        fun t ht_pos ht_lt ↦ ?_⟩
      have ht1 : t < 1 := lt_of_lt_of_le ht_lt (min_le_left _ _)
      have htM : t * M < gap := (lt_div_iff₀ hM_pos).mp (lt_of_lt_of_le ht_lt (min_le_right _ _))
      have hnum_le : ⟪W k' + t • u k', W k + t • u k⟫_ℝ ≤
          ⟪W k', W k⟫_ℝ + t * (|⟪W k', u k⟫_ℝ| + |⟪u k', W k⟫_ℝ| + |⟪u k', u k⟫_ℝ|) := by
        rw [inner_add_left, inner_add_right, inner_add_right,
          inner_smul_right, inner_smul_left, inner_smul_left, inner_smul_right]
        simp only [conj_trivial]
        have h1 : t * ⟪W k', u k⟫_ℝ ≤ t * |⟪W k', u k⟫_ℝ| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) ht_pos.le
        have h2 : t * ⟪u k', W k⟫_ℝ ≤ t * |⟪u k', W k⟫_ℝ| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) ht_pos.le
        have h3 : t * (t * ⟪u k', u k⟫_ℝ) ≤ t * |⟪u k', u k⟫_ℝ| := by
          have ha : t * ⟪u k', u k⟫_ℝ ≤ 1 * |⟪u k', u k⟫_ℝ| := by
            calc t * ⟪u k', u k⟫_ℝ ≤ t * |⟪u k', u k⟫_ℝ| :=
                  mul_le_mul_of_nonneg_left (le_abs_self _) ht_pos.le
              _ ≤ 1 * |⟪u k', u k⟫_ℝ| :=
                  mul_le_mul_of_nonneg_right ht1.le (abs_nonneg _)
          nlinarith
        linarith
      obtain ⟨hD_ge, hαD_sq⟩ := ortho_pert_prod_norm_bound
        (hW_soft.1.norm_eq_one k') (hW_soft.1.norm_eq_one k) (hu_ortho k') (hu_ortho k)
        α ht_pos ht1
      set D : ℝ := ‖W k' + t • u k'‖ * ‖W k + t • u k‖
      have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD_ge
      have hαD : α - t * (|α| * (‖u k'‖ ^ 2 + ‖u k‖ ^ 2 + ‖u k'‖ ^ 2 * ‖u k‖ ^ 2)) ≤ α * D := by
        have ht2_le_t : t ^ 2 ≤ t := by nlinarith
        have hC_nn : 0 ≤ |α| * (‖u k'‖ ^ 2 + ‖u k‖ ^ 2 + ‖u k'‖ ^ 2 * ‖u k‖ ^ 2) := by positivity
        have hmul := mul_le_mul_of_nonneg_right ht2_le_t hC_nn
        linarith
      have htM_exp : t * (|⟪W k', u k⟫_ℝ| + |⟪u k', W k⟫_ℝ| + |⟪u k', u k⟫_ℝ|) +
          t * (|α| * (‖u k'‖ ^ 2 + ‖u k‖ ^ 2 + ‖u k'‖ ^ 2 * ‖u k‖ ^ 2)) < gap := by
        have hM_eq : t * M =
            t * (|⟪W k', u k⟫_ℝ| + |⟪u k', W k⟫_ℝ| + |⟪u k', u k⟫_ℝ|) +
              t * (|α| * (‖u k'‖ ^ 2 + ‖u k‖ ^ 2 + ‖u k'‖ ^ 2 * ‖u k‖ ^ 2)) + t := by
          dsimp [M]
          ring
        linarith
      have hnum_lt_αD : ⟪W k' + t • u k', W k + t • u k⟫_ℝ < α * D := by
        dsimp [gap] at htM_exp
        linarith
      dsimp [W_pert]
      rw [inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      calc ‖W k' + t • u k'‖⁻¹ * (‖W k + t • u k‖⁻¹ * ⟪W k' + t • u k', W k + t • u k⟫_ℝ)
          = D⁻¹ * ⟪W k' + t • u k', W k + t • u k⟫_ℝ := by
            dsimp [D]
            rw [mul_inv_rev]
            ring
        _ < D⁻¹ * (α * D) := mul_lt_mul_of_pos_left hnum_lt_αD (inv_pos.mpr hD_pos)
        _ = α := by
            have hD_ne : D ≠ 0 := hD_pos.ne'
            field_simp
    · have hd1 : ⟪W k' - W k, u k⟫_ℝ < 0 := hu_dir_neg k' k hk'k heq
      have hd2 : ⟪W k - W k', u k'⟫_ℝ < 0 :=
        hu_dir_neg k k' hk'k.symm (by rw [real_inner_comm]; exact heq)
      let c : ℝ := -(⟪W k' - W k, u k⟫_ℝ + ⟪W k - W k', u k'⟫_ℝ)
      have hc_pos : 0 < c := by dsimp [c]; linarith
      let M : ℝ := |⟪u k', u k⟫_ℝ| +
        |α| * (‖u k'‖ ^ 2 + ‖u k‖ ^ 2 + ‖u k'‖ ^ 2 * ‖u k‖ ^ 2) + 1
      have hM_pos : 0 < M := by dsimp [M]; positivity
      refine ⟨min 1 (c / M), lt_min zero_lt_one (div_pos hc_pos hM_pos), min_le_left _ _,
        fun t ht_pos ht_lt ↦ ?_⟩
      have ht1 : t < 1 := lt_of_lt_of_le ht_lt (min_le_left _ _)
      have htM : t * M < c := (lt_div_iff₀ hM_pos).mp (lt_of_lt_of_le ht_lt (min_le_right _ _))
      have hnum_eq : ⟪W k' + t • u k', W k + t • u k⟫_ℝ =
          α - t * c + t ^ 2 * ⟪u k', u k⟫_ℝ := by
        rw [inner_add_left, inner_add_right, inner_add_right,
          inner_smul_right, inner_smul_left, inner_smul_left, inner_smul_right]
        simp only [conj_trivial]
        have h1 : ⟪W k', u k⟫_ℝ = ⟪W k' - W k, u k⟫_ℝ := by
          rw [inner_sub_left, real_inner_comm (u k) (W k), hu_ortho k, sub_zero]
        have h2 : ⟪u k', W k⟫_ℝ = ⟪W k - W k', u k'⟫_ℝ := by
          rw [real_inner_comm (u k') (W k - W k'), inner_sub_right, hu_ortho k', sub_zero]
        rw [heq, h1, h2]
        dsimp [c]
        ring
      have hnum_le : ⟪W k' + t • u k', W k + t • u k⟫_ℝ ≤
          α - t * c + t ^ 2 * |⟪u k', u k⟫_ℝ| := by
        rw [hnum_eq]
        have h3 : t ^ 2 * ⟪u k', u k⟫_ℝ ≤ t ^ 2 * |⟪u k', u k⟫_ℝ| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg t)
        linarith
      obtain ⟨hD_ge, hαD⟩ := ortho_pert_prod_norm_bound
        (hW_soft.1.norm_eq_one k') (hW_soft.1.norm_eq_one k) (hu_ortho k') (hu_ortho k)
        α ht_pos ht1
      set D : ℝ := ‖W k' + t • u k'‖ * ‖W k + t • u k‖
      have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD_ge
      have htM_exp : t ^ 2 * |⟪u k', u k⟫_ℝ| +
          t ^ 2 * (|α| * (‖u k'‖ ^ 2 + ‖u k‖ ^ 2 + ‖u k'‖ ^ 2 * ‖u k‖ ^ 2)) < t * c := by
        have hM_eq : t * (t * M) = t ^ 2 * |⟪u k', u k⟫_ℝ| +
            t ^ 2 * (|α| * (‖u k'‖ ^ 2 + ‖u k‖ ^ 2 + ‖u k'‖ ^ 2 * ‖u k‖ ^ 2)) + t ^ 2 := by
          dsimp [M]
          ring
        have hmul : t * (t * M) < t * c := mul_lt_mul_of_pos_left htM ht_pos
        linarith [sq_nonneg t]
      have hnum_lt_αD : ⟪W k' + t • u k', W k + t • u k⟫_ℝ < α * D := by
        linarith [hnum_le, hαD, htM_exp]
      dsimp [W_pert]
      rw [inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      calc ‖W k' + t • u k'‖⁻¹ * (‖W k + t • u k‖⁻¹ * ⟪W k' + t • u k', W k + t • u k⟫_ℝ)
          = D⁻¹ * ⟪W k' + t • u k', W k + t • u k⟫_ℝ := by
            dsimp [D]
            rw [mul_inv_rev]
            ring
        _ < D⁻¹ * (α * D) := mul_lt_mul_of_pos_left hnum_lt_αD (inv_pos.mpr hD_pos)
        _ = α := by
            have hD_ne : D ≠ 0 := hD_pos.ne'
            field_simp
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have hpairs_ne : pairs.Nonempty := by
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
    simp [pairs, Fin.ext_iff]
  have : Nonempty pairs := hpairs_ne.to_subtype
  choose t_pair ht_pos ht_le1 ht_bound using
    fun p : pairs ↦ hex_pair_t p.1 (Finset.mem_filter.mp p.2).2
  let t_min : ℝ := Finset.univ.inf' Finset.univ_nonempty fun p : pairs ↦ t_pair p
  have ht_min_pos : 0 < t_min := by
    rw [Finset.lt_inf'_iff]
    intro p _
    exact ht_pos p
  have ht_min_le1 : t_min ≤ 1 := by
    obtain ⟨p₀, hp₀⟩ := hpairs_ne
    exact (Finset.inf'_le _ (Finset.mem_univ (⟨p₀, hp₀⟩ : pairs))).trans (ht_le1 ⟨p₀, hp₀⟩)
  let t : ℝ := t_min / 2
  have ht_pos' : 0 < t := half_pos ht_min_pos
  have ht_lt1' : t < 1 := by dsimp [t]; linarith
  have hpert_lt : sphericalMaxInner (W_pert t) < α := by
    obtain ⟨k', k, hk'k, heq⟩ := exists_eq_sphericalMaxInner hn (W_pert t)
    rw [← heq]
    let p : pairs := ⟨(k', k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'k⟩⟩
    have ht_lt : t < t_pair p := by
      have hle : t_min ≤ t_pair p := Finset.inf'_le _ (Finset.mem_univ p)
      dsimp [t]
      linarith
    exact ht_bound p t ht_pos' ht_lt
  have hmin := hW_min.2 (W_pert t) (hW_pert_cfg ht_pos' ht_lt1')
  linarith

public section

/-- **Proposition 7** (`prop.selfduality from lack of rattlers` in `nc_submitted_version.tex`,
Theorem 3.7 in Jiang et al. 2024): if every $n$-point softmax code in $S^{d-1}$ has no softmax
rattler and every $n$-point spherical code in $S^{d-1}$ has no Tammes rattler, then every hardmax
code $(W, H)$ satisfies $h_{k,i} = w_k$ for all $k, i$ if and only if softmax codes coincide with
spherical codes. -/
theorem selfduality_from_lack_of_rattlers {d n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (h_soft : ∀ W : Fin n → EuclideanSpace ℝ (Fin d),
      IsSoftmaxCode W → ∀ j : Fin n, ¬ IsSoftmaxRattler W j)
    (h_tammes : ∀ W : Fin n → EuclideanSpace ℝ (Fin d),
      IsSphericalCodeMin W → ∀ j : Fin n, ¬ IsTammesRattler W j) :
    (∀ (W : Fin n → EuclideanSpace ℝ (Fin d))
       (H : Fin n → Fin m → EuclideanSpace ℝ (Fin d)),
       IsHardmaxCode W H → ∀ (k : Fin n) (i : Fin m), H k i = W k) ↔
      (∀ W : Fin n → EuclideanSpace ℝ (Fin d), IsSoftmaxCode W ↔ IsSphericalCodeMin W) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd1
  · have hnot : ∀ W : Fin n → EuclideanSpace ℝ (Fin 0), ¬ IsSphericalConfig W := by
      intro W hW
      have hnorm := hW.norm_eq_one ⟨0, by omega⟩
      have hzero : W ⟨0, by omega⟩ = 0 := Subsingleton.elim _ _
      rw [hzero, norm_zero] at hnorm
      exact zero_ne_one hnorm
    refine iff_of_true (fun W _ hWH ↦ False.elim (hnot W hWH.1)) fun W ↦
      ⟨fun hW ↦ False.elim (hnot W hW.1), fun hW ↦ False.elim (hnot W hW.1)⟩
  obtain ⟨W₀, hW₀⟩ := exists_isSoftmaxCode (d := d) hd1 n
  obtain ⟨H₀, hH₀_cfg, hH₀_loss⟩ := exists_optimal_hardmax_features hn hm hW₀.1
  have hWH₀ : IsHardmaxCode W₀ H₀ :=
    isHardmaxCode_of_optimal_on_softmaxCode hn hm hW₀ hH₀_cfg hH₀_loss
  obtain ⟨W₁, hW₁⟩ := exists_isSphericalCodeMin (d := d) hd1 hn
  refine ⟨fun h_sd ↦ ?_, fun h_iff ↦ ?_⟩
  · have hH₀_eq : H₀ = fun k (_ : Fin m) ↦ W₀ k := by
      funext k i
      exact h_sd W₀ H₀ hWH₀ k i
    have hW₀_rel : sphericalMaxInner W₀ - 1 = -softmaxSep W₀ := by
      rw [← hardmaxLoss_self_eq hn hm hW₀.1, ← hH₀_eq, hH₀_loss]
    have hW₁_soft : IsSoftmaxCode W₁ := by
      refine ⟨hW₁.1, fun Y hY ↦ ?_⟩
      have h1 : -softmaxSep W₁ ≤ sphericalMaxInner W₁ - 1 := by
        rw [← hardmaxLoss_self_eq hn hm hW₁.1]
        exact neg_softmaxSep_le_hardmaxLoss hn hm W₁ fun _ _ ↦ hW₁.1.norm_eq_one _
      have h2 : sphericalMaxInner W₁ ≤ sphericalMaxInner W₀ := hW₁.2 W₀ hW₀.1
      have h3 : softmaxSep Y ≤ softmaxSep W₀ := hW₀.2 Y hY
      linarith
    have hsep_eq : softmaxSep W₁ = softmaxSep W₀ :=
      le_antisymm (hW₀.2 W₁ hW₁.1) (hW₁_soft.2 W₀ hW₀.1)
    have hα_eq : sphericalMaxInner W₁ = sphericalMaxInner W₀ := by
      have h1 : -softmaxSep W₁ ≤ sphericalMaxInner W₁ - 1 := by
        rw [← hardmaxLoss_self_eq hn hm hW₁.1]
        exact neg_softmaxSep_le_hardmaxLoss hn hm W₁ fun _ _ ↦ hW₁.1.norm_eq_one _
      have h2 : sphericalMaxInner W₁ ≤ sphericalMaxInner W₀ := hW₁.2 W₀ hW₀.1
      linarith
    intro W
    refine ⟨fun hW ↦ ?_, fun hW ↦ ?_⟩
    · obtain ⟨H_W, hH_W_cfg, hH_W_loss⟩ := exists_optimal_hardmax_features hn hm hW.1
      have hWH : IsHardmaxCode W H_W :=
        isHardmaxCode_of_optimal_on_softmaxCode hn hm hW hH_W_cfg hH_W_loss
      have hH_W_eq : H_W = fun k (_ : Fin m) ↦ W k := by
        funext k i
        exact h_sd W H_W hWH k i
      have hsep_W : softmaxSep W = softmaxSep W₀ :=
        le_antisymm (hW₀.2 W hW.1) (hW.2 W₀ hW₀.1)
      have hW_rel : sphericalMaxInner W - 1 = -softmaxSep W := by
        rw [← hardmaxLoss_self_eq hn hm hW.1, ← hH_W_eq, hH_W_loss]
      refine ⟨hW.1, fun Y hY ↦ ?_⟩
      have hY_ge : sphericalMaxInner W₁ ≤ sphericalMaxInner Y := hW₁.2 Y hY
      linarith
    · refine ⟨hW.1, fun Y hY ↦ ?_⟩
      have h1 : -softmaxSep W ≤ sphericalMaxInner W - 1 := by
        rw [← hardmaxLoss_self_eq hn hm hW.1]
        exact neg_softmaxSep_le_hardmaxLoss hn hm W fun _ _ ↦ hW.1.norm_eq_one _
      have h2 : sphericalMaxInner W = sphericalMaxInner W₁ :=
        le_antisymm (hW.2 W₁ hW₁.1) (hW₁.2 W hW.1)
      have h3 : softmaxSep Y ≤ softmaxSep W₀ := hW₀.2 Y hY
      linarith
  · intro W H hWH k i
    have hW_soft : IsSoftmaxCode W := isSoftmaxCode_of_isHardmaxCode hn hm hWH
    have hW_min : IsSphericalCodeMin W := (h_iff W).mp hW_soft
    have hδ_pos : 0 < softmaxSep W :=
      softmaxSep_pos_of_isSoftmaxCode_of_no_rattlers hd1 hn h_soft hW_soft
    have hsum_le : softmaxSep W + sphericalMaxInner W ≤ 1 :=
      softmaxSep_add_sphericalMaxInner_le_one hn hδ_pos hW_soft hW_min (h_soft W hW_soft)
    have hself_ge : -softmaxSep W ≤ sphericalMaxInner W - 1 := by
      rw [← hardmaxLoss_self_eq hn hm hWH.1]
      exact neg_softmaxSep_le_hardmaxLoss hn hm W fun _ _ ↦ hWH.1.norm_eq_one _
    have hsum_eq : softmaxSep W + sphericalMaxInner W = 1 := by linarith
    obtain ⟨v, hvC, hv_dist, _⟩ := exists_offHull_proj hn W k
    have hno_soft_k : Metric.infDist (W k) (convexHull ℝ (W '' {j | j ≠ k})) = softmaxSep W := by
      have hnot : ¬ softmaxSep W < Metric.infDist (W k) (convexHull ℝ (W '' {j | j ≠ k})) := by
        have h := h_soft W hW_soft k
        rwa [isSoftmaxRattler_def] at h
      exact le_antisymm (not_lt.mp hnot) (softmaxSep_le_infDist W k)
    have hr_pos : 0 < Metric.infDist (W k) (convexHull ℝ (W '' {j | j ≠ k})) := by
      rw [hno_soft_k]
      exact hδ_pos
    have hloss_eq : hardmaxLoss W H = -softmaxSep W := by
      have h1 : -softmaxSep W ≤ hardmaxLoss W H := neg_softmaxSep_le_hardmaxLoss hn hm W hWH.2.1
      have h2 : hardmaxLoss W H ≤ hardmaxLoss W (fun j (_ : Fin m) ↦ W j) :=
        hWH.2.2 W (fun j (_ : Fin m) ↦ W j) hWH.1 fun _ _ ↦ hWH.1.norm_eq_one _
      rw [hardmaxLoss_self_eq hn hm hWH.1] at h2
      linarith
    have hH_margin : classMargin W k (H k i) ≤
        -Metric.infDist (W k) (convexHull ℝ (W '' {j | j ≠ k})) := by
      rw [hno_soft_k, ← hloss_eq]
      exact classMargin_le_hardmaxLoss hn W H k i
    have hW_margin : classMargin W k (W k) ≤
        -Metric.infDist (W k) (convexHull ℝ (W '' {j | j ≠ k})) := by
      have hno_tammes_k : sSup {r : ℝ | ∃ j : Fin n, j ≠ k ∧ r = ⟪W j, W k⟫_ℝ} =
          sphericalMaxInner W := by
        have hnot : ¬ sSup {r : ℝ | ∃ j : Fin n, j ≠ k ∧ r = ⟪W j, W k⟫_ℝ} <
            sphericalMaxInner W := by
          have h := h_tammes W hW_min k
          rwa [isTammesRattler_def] at h
        refine le_antisymm (csSup_le ?_ ?_) (not_lt.mp hnot)
        · obtain ⟨j, hj⟩ := offIdx_nonempty hn k
          rw [offIdx, Finset.mem_filter] at hj
          exact ⟨⟪W j, W k⟫_ℝ, j, hj.2, rfl⟩
        · rintro _ ⟨j, hjk, rfl⟩
          exact inner_le_sphericalMaxInner W hjk
      have hcm_eq : classMargin W k (W k) = sphericalMaxInner W - 1 := by
        apply le_antisymm
        · rw [classMargin_le_iff hn]
          intro j hjk
          rw [inner_sub_left, hWH.1.inner_self_eq_one k]
          linarith [inner_le_sphericalMaxInner W hjk]
        · have hle : sSup {r : ℝ | ∃ j : Fin n, j ≠ k ∧ r = ⟪W j, W k⟫_ℝ} ≤
              classMargin W k (W k) + 1 := by
            refine csSup_le ?_ ?_
            · obtain ⟨j, hj⟩ := offIdx_nonempty hn k
              rw [offIdx, Finset.mem_filter] at hj
              exact ⟨⟪W j, W k⟫_ℝ, j, hj.2, rfl⟩
            · rintro _ ⟨j, hjk, rfl⟩
              have hsub := inner_sub_le_classMargin W k (W k) hjk
              rw [inner_sub_left, hWH.1.inner_self_eq_one k] at hsub
              linarith
          linarith
      rw [hno_soft_k, hcm_eq]
      linarith
    have hH_eq := (neg_infDist_le_classMargin_and_unique W k hvC hv_dist
      ((hWH.2.1 k).norm_eq_one i)).2 hr_pos hH_margin
    have hW_eq := (neg_infDist_le_classMargin_and_unique W k hvC hv_dist
      (hWH.1.norm_eq_one k)).2 hr_pos hW_margin
    exact hH_eq.trans hW_eq.symm

/-! ### 3. Self-Duality in the Orthoplex Regime and Sign-Convention Verification -/

/-- **Theorem 5** (`thm.selfduality` in `nc_submitted_version.tex`): every hardmax code
$(W = \{w_k\}_{k \in [n]}, H = \{h_{k,i}\}_{k \in [n], i \in [m]})$ in the orthoplex regime
$d \ge 2$, $d + 2 \le n \le 2d$, and $m \ge 1$ satisfies $h_{k,i} = w_k$ for all $k \in [n]$ and
$i \in [m]$. -/
theorem hardmaxCode_selfdual {d n m : ℕ} (hd : 2 ≤ d)
    (hn_lo : d + 2 ≤ n) (hn_hi : n ≤ 2 * d) (hm : 1 ≤ m)
    {W : Fin n → EuclideanSpace ℝ (Fin d)}
    {H : Fin n → Fin m → EuclideanSpace ℝ (Fin d)}
    (hWH : IsHardmaxCode W H) (k : Fin n) (i : Fin m) :
    H k i = W k := by
  have hn : 2 ≤ n := by omega
  have h_soft : ∀ W' : Fin n → EuclideanSpace ℝ (Fin d),
      IsSoftmaxCode W' → ∀ j : Fin n, ¬ IsSoftmaxRattler W' j :=
    fun _ hW' j ↦ no_softmax_rattlers hd hn_lo hn_hi hW' j
  have h_tammes : ∀ W' : Fin n → EuclideanSpace ℝ (Fin d),
      IsSphericalCodeMin W' → ∀ j : Fin n, ¬ IsTammesRattler W' j := by
    intro W' hW' j
    obtain ⟨Y₀, hY₀_cfg, hY₀_α⟩ := (rankin_orthoplex_bound hd hn_lo).2.mpr hn_hi
    have hα_le : sphericalMaxInner W' ≤ 0 := hY₀_α ▸ hW'.2 Y₀ hY₀_cfg
    have hα_eq : sphericalMaxInner W' = 0 :=
      le_antisymm hα_le ((rankin_orthoplex_bound hd hn_lo).1 W' hW'.1)
    exact no_tammes_rattlers hd hn_lo hn_hi hW'.1 hα_eq j
  exact (selfduality_from_lack_of_rattlers hn hm h_soft h_tammes).mpr
    (isSoftmaxCode_iff_isSphericalCodeMin hd hn_lo hn_hi) W H hWH k i

/-- Unconditional non-degenerate intended-domain witness for `hardmaxCode_selfdual` in
$(d, n, m) = (2, 4, 1)$: the 4-vertex cross-polytope `InnerProductGeometry.crossPolytopeCode 2`
paired with self-dual features $h_{k,0} = w_k$ forms a hardmax code. -/
theorem exists_hardmaxCode_orthoplex :
    ∃ (W : Fin 4 → EuclideanSpace ℝ (Fin 2)) (H : Fin 4 → Fin 1 → EuclideanSpace ℝ (Fin 2)),
      IsHardmaxCode W H := by
  let W : Fin 4 → EuclideanSpace ℝ (Fin 2) := InnerProductGeometry.crossPolytopeCode 2
  let H : Fin 4 → Fin 1 → EuclideanSpace ℝ (Fin 2) := fun k _ ↦ W k
  have hW_soft : IsSoftmaxCode W :=
    (crossPolytopeCode_isSoftmaxCode_and_isSphericalCodeMin (by norm_num)).1
  obtain ⟨H', hH'_cfg, hH'_loss⟩ :=
    exists_optimal_hardmax_features (n := 4) (m := 1) (by decide) (by decide) hW_soft.1
  have hWH' : IsHardmaxCode W H' :=
    isHardmaxCode_of_optimal_on_softmaxCode (n := 4) (m := 1) (by decide) (by decide)
      hW_soft hH'_cfg hH'_loss
  have hH'_eq : H' = H := by
    funext k i
    exact hardmaxCode_selfdual (d := 2) (n := 4) (m := 1)
      (by decide) (by decide) (by decide) (by decide) hWH' k i
  exact ⟨W, H, hH'_eq ▸ hWH'⟩

/-- Unconditional non-degenerate intended-domain joint-hypothesis witness for
`selfduality_from_lack_of_rattlers` in $(d, n, m) = (2, 4, 1)$: all hypotheses of
`selfduality_from_lack_of_rattlers` hold jointly (no 4-point softmax or Tammes rattlers in $S^1$),
together with a concrete self-dual hardmax code $(W, H)$ satisfying $h_{k,i} = w_k$. -/
theorem exists_selfduality_from_lack_of_rattlers_witness :
    2 ≤ 4 ∧
    1 ≤ 1 ∧
    (∀ W : Fin 4 → EuclideanSpace ℝ (Fin 2),
      IsSoftmaxCode W → ∀ j : Fin 4, ¬ IsSoftmaxRattler W j) ∧
    (∀ W : Fin 4 → EuclideanSpace ℝ (Fin 2),
      IsSphericalCodeMin W → ∀ j : Fin 4, ¬ IsTammesRattler W j) ∧
    ∃ (W : Fin 4 → EuclideanSpace ℝ (Fin 2))
      (H : Fin 4 → Fin 1 → EuclideanSpace ℝ (Fin 2)),
      IsHardmaxCode W H ∧ ∀ (k : Fin 4) (i : Fin 1), H k i = W k := by
  have h_soft : ∀ W : Fin 4 → EuclideanSpace ℝ (Fin 2),
      IsSoftmaxCode W → ∀ j : Fin 4, ¬ IsSoftmaxRattler W j :=
    fun _ hW j ↦ no_softmax_rattlers (d := 2) (n := 4)
      (by decide) (by decide) (by decide) hW j
  have h_tammes : ∀ W : Fin 4 → EuclideanSpace ℝ (Fin 2),
      IsSphericalCodeMin W → ∀ j : Fin 4, ¬ IsTammesRattler W j :=
    fun _ hW ↦ isSphericalCodeMin_no_tammes_rattlers (d := 2) (n := 4)
      (by decide) (by decide) (by decide) hW
  obtain ⟨W, H, hWH⟩ := exists_hardmaxCode_orthoplex
  have h_eq : ∀ (k : Fin 4) (i : Fin 1), H k i = W k :=
    hardmaxCode_selfdual (d := 2) (n := 4) (m := 1)
      (by decide) (by decide) (by decide) (by decide) hWH
  exact ⟨by decide, by decide, h_soft, h_tammes, W, H, hWH, h_eq⟩

/-- Counterexample refuting self-duality under the literal printed sign in line 133 of
`nc_submitted_version.tex`: for the 2-dimensional orthoplex ($d = 2, n = 4$), $W$ is a softmax code
yet $\mathcal{L}_{\mathrm{HM}}^{\mathrm{lit}}(W, -W) = -1 < 2 =
\mathcal{L}_{\mathrm{HM}}^{\mathrm{lit}}(W, W)$. -/
theorem hardmaxLossLiteral_orthoplex_counterexample :
    let W := InnerProductGeometry.crossPolytopeCode 2
    IsSoftmaxCode W ∧
      hardmaxLossLiteral W (fun k (_ : Fin 1) ↦ -W k) <
        hardmaxLossLiteral W (fun k (_ : Fin 1) ↦ W k) := by
  intro W
  have hcp := InnerProductGeometry.isSphericalCode_crossPolytopeCode 2
  have hW_cfg : IsSphericalConfig W := fun i ↦ hcp.norm_eq_one i
  have hW_min : IsSphericalCodeMin W := by
    refine ⟨hW_cfg, fun Y hY ↦ ?_⟩
    have hα_le : sphericalMaxInner W ≤ 0 := by
      rw [sphericalMaxInner_le_iff (by omega) W 0]
      intro i j hij
      simpa [Real.cos_pi_div_two] using hcp.inner_le_cos hij
    exact hα_le.trans ((rankin_orthoplex_bound (by omega) (by omega)).1 Y hY)
  have hW_soft : IsSoftmaxCode W :=
    (isSoftmaxCode_iff_isSphericalCodeMin (by omega) (by omega) (by omega) W).mpr hW_min
  have hlit_neg : hardmaxLossLiteral W (fun k (_ : Fin 1) ↦ -W k) ≤ -1 := by
    rw [hardmaxLossLiteral_def]
    refine csSup_le ?_ ?_
    · exact ⟨⟪W 0 - W 1, -W 0⟫_ℝ, 0, 0, 1, by decide, rfl⟩
    · rintro _ ⟨k, _, k', hk'k, rfl⟩
      have hinner_nonpos : ⟪W k', W k⟫_ℝ ≤ 0 := by
        simpa [Real.cos_pi_div_two] using hcp.inner_le_cos hk'k
      rw [inner_neg_right, inner_sub_left, hW_cfg.inner_self_eq_one k]
      linarith
  have hlit_pos : 2 ≤ hardmaxLossLiteral W (fun k (_ : Fin 1) ↦ W k) := by
    rw [hardmaxLossLiteral_def]
    have hbdd : BddAbove
        {r : ℝ | ∃ (k : Fin 4) (i : Fin 1) (k' : Fin 4), k' ≠ k ∧ r = ⟪W k - W k', W k⟫_ℝ} := by
      refine ⟨2, ?_⟩
      rintro _ ⟨k, _, k', _, rfl⟩
      have habs : |⟪W k', W k⟫_ℝ| ≤ 1 := by
        simpa [hW_cfg.norm_eq_one k', hW_cfg.norm_eq_one k] using
          abs_real_inner_le_norm (W k') (W k)
      have hge : -1 ≤ ⟪W k', W k⟫_ℝ := (abs_le.mp habs).1
      rw [inner_sub_left, hW_cfg.inner_self_eq_one k]
      linarith
    have hW2_eq : W 2 = -W 0 := by
      dsimp [W]
      rw [InnerProductGeometry.crossPolytopeCode_def 2 2,
        InnerProductGeometry.crossPolytopeCode_def 2 0]
      simp
    have hval : (2 : ℝ) = ⟪W 0 - W 2, W 0⟫_ℝ := by
      rw [hW2_eq, sub_neg_eq_add, inner_add_left, hW_cfg.inner_self_eq_one 0]
      ring
    rw [hval]
    exact le_csSup hbdd ⟨0, 0, 2, by decide, rfl⟩
  exact ⟨hW_soft, by linarith⟩

/-- Explicit disproof of Theorem 5 (`thm.selfduality`) under the literal printed hardmax objective
`hardmaxLossLiteral` (`nc_submitted_version.tex`, line 133): in the orthoplex regime
$(d, n, m) = (2, 4, 1)$, it is false that every global minimizer $(W, H)$ of `hardmaxLossLiteral`
satisfies $h_{k,i} = w_k$ for all $k, i$. -/
theorem not_isHardmaxCodeLiteral_selfdual_orthoplex :
    ¬ (∀ (W : Fin 4 → EuclideanSpace ℝ (Fin 2))
        (H : Fin 4 → Fin 1 → EuclideanSpace ℝ (Fin 2)),
        IsSphericalConfig W → (∀ k : Fin 4, IsSphericalConfig (H k)) →
        (∀ (W' : Fin 4 → EuclideanSpace ℝ (Fin 2))
           (H' : Fin 4 → Fin 1 → EuclideanSpace ℝ (Fin 2)),
           IsSphericalConfig W' → (∀ k : Fin 4, IsSphericalConfig (H' k)) →
           hardmaxLossLiteral W H ≤ hardmaxLossLiteral W' H') →
        ∀ (k : Fin 4) (i : Fin 1), H k i = W k) := by
  have h_eq : ∀ (W : Fin 4 → EuclideanSpace ℝ (Fin 2))
      (H : Fin 4 → Fin 1 → EuclideanSpace ℝ (Fin 2)),
      hardmaxLossLiteral W H = hardmaxLoss W (fun k i ↦ -H k i) := by
    intro W H
    rw [hardmaxLossLiteral_def, hardmaxLoss_def]
    congr 1
    ext r
    refine exists_congr fun k ↦ exists_congr fun i ↦ exists_congr fun k' ↦
      and_congr_right fun _ ↦ ?_
    rw [inner_neg_right, ← inner_neg_left, neg_sub]
  intro h_sd
  obtain ⟨W, H, hWH⟩ := exists_hardmaxCode_orthoplex
  have hH0 : H 0 0 = W 0 := hardmaxCode_selfdual (d := 2) (n := 4) (m := 1)
    (by decide) (by decide) (by decide) (by decide) hWH 0 0
  let Hneg : Fin 4 → Fin 1 → EuclideanSpace ℝ (Fin 2) := fun k i ↦ -H k i
  have hHneg_cfg : ∀ k : Fin 4, IsSphericalConfig (Hneg k) := fun k i ↦ by
    simpa [Hneg, norm_neg] using (hWH.2.1 k).norm_eq_one i
  have hHneg_min : ∀ (W' : Fin 4 → EuclideanSpace ℝ (Fin 2))
      (H' : Fin 4 → Fin 1 → EuclideanSpace ℝ (Fin 2)),
      IsSphericalConfig W' → (∀ k : Fin 4, IsSphericalConfig (H' k)) →
      hardmaxLossLiteral W Hneg ≤ hardmaxLossLiteral W' H' := by
    intro W' H' hW' hH'
    rw [h_eq W Hneg, h_eq W' H']
    have hneg_neg : (fun k i ↦ -Hneg k i) = H := by
      funext k i
      simp [Hneg]
    rw [hneg_neg]
    exact hWH.2.2 W' (fun k i ↦ -H' k i) hW' fun k i ↦ by
      simpa [norm_neg] using (hH' k).norm_eq_one i
  have h_contr := h_sd W Hneg hWH.1 hHneg_cfg hHneg_min 0 0
  dsimp [Hneg] at h_contr
  rw [hH0] at h_contr
  have hW0_zero : W 0 = 0 := by
    have h2 : (2 : ℝ) • W 0 = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr h_contr.symm
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hW0_norm := hWH.1.norm_eq_one 0
  rw [hW0_zero, norm_zero] at hW0_norm
  norm_num at hW0_norm

end

end Papers.arxiv_2603_20587
