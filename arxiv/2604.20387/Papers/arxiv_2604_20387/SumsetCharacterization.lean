module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Meyer, "A sharp $p$-subadditive bound
   for the $l_p$ Hausdorff distance from convex hull", arXiv:2604.20387 (v2),
   https://arxiv.org/abs/2604.20387v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20387.Defs
public import Mathlib.Analysis.Convex.Intrinsic

import PaperLib.Geometry.Convex.MinkowskiCaratheodory
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Topology.Frontier

/-!
# Characterization of the Convex Hull of a Minkowski Sumset

Minkowski-sumset characterization theorems and supporting geometric lemmas under standard Lean
axioms from Section 2 of Mark Meyer, *A sharp $p$-subadditive bound for the $\ell_p$ Hausdorff
distance from convex hull* (`arXiv:2604.20387v2`).

## Main declarations

- `Papers.arxiv_2604_20387.exists_parallelogram_of_setAffineDim_eq_one`,
  `Papers.arxiv_2604_20387.exists_isParallelogram_of_setAffineDim_eq_one`
- `Papers.arxiv_2604_20387.exists_halfspace_min_gauge`
- `Papers.arxiv_2604_20387.zero_mem_affineSpan_and_add_eq_union_frontier`,
  `Papers.arxiv_2604_20387.zero_mem_affineSpan_and_add_eq_union_relFrontier`
- `Papers.arxiv_2604_20387.line_inter_convexHull_translate_eq_and_disjoint`
- `Papers.arxiv_2604_20387.exists_parallelogram_of_setAffineDim_two`,
  `Papers.arxiv_2604_20387.exists_isParallelogram_of_setAffineDim_two`
- `Papers.arxiv_2604_20387.exists_parallelogram_of_mem_convexHull_add_sdiff`,
  `Papers.arxiv_2604_20387.exists_isParallelogram_of_mem_convexHull_add_sdiff`,
  `Papers.arxiv_2604_20387.parallelogram_reduction_K_norm`,
  `Papers.arxiv_2604_20387.parallelogram_reduction_K_norm_nonvacuous`

## Source correspondence

Source file: `generalized_measure/v2_main.tex`.

- Lemma 2.1 (`\label{lemma:opposite_hyperplane}`, lines 121–130): `exists_halfspace_min_gauge`.
- Lemma 2.2 (`\label{lemma:sum_decomposition}`, lines 150–156):
  `zero_mem_affineSpan_and_add_eq_union_frontier`,
  `zero_mem_affineSpan_and_add_eq_union_relFrontier`.
- Lemma 2.3 (`\label{lemma:line_passing_technical_lemma}`, lines 168–178):
  `line_inter_convexHull_translate_eq_and_disjoint`.
- Lemma 2.4 (`\label{lemma:parallelogram_reduction_K_norm}`, lines 206–260):
  `exists_parallelogram_of_setAffineDim_eq_one`, `exists_isParallelogram_of_setAffineDim_eq_one`,
  `exists_parallelogram_of_setAffineDim_two`, `exists_isParallelogram_of_setAffineDim_two`,
  `exists_parallelogram_of_mem_convexHull_add_sdiff`,
  `exists_isParallelogram_of_mem_convexHull_add_sdiff`,
  `parallelogram_reduction_K_norm`, `parallelogram_reduction_K_norm_nonvacuous`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2604_20387

open Metric Set Filter Finset
open scoped Topology Pointwise ENNReal RealInnerProductSpace

/-! ### 1. One-dimensional case of Lemma `\label{lemma:parallelogram_reduction_K_norm}` -/

section DimOneChar

private lemma exists_line_basis_of_setAffineDim_eq_one {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : A.Nonempty) (hdim : setAffineDim A = 1) :
    ∃ a₀ u : EuclideanSpace ℝ (Fin n), a₀ ∈ A ∧ u ≠ 0 ∧
      (affineSpan ℝ A : Set (EuclideanSpace ℝ (Fin n))) = {z | ∃ t : ℝ, z = a₀ + t • u} := by
  obtain ⟨a₀, ha₀⟩ := hA
  rw [setAffineDim_def, direction_affineSpan, finrank_eq_one_iff'] at hdim
  obtain ⟨⟨u, hu_mem⟩, hu_ne, hu_span⟩ := hdim
  have hu0 : u ≠ 0 := fun h ↦ hu_ne (Subtype.ext h)
  refine ⟨a₀, u, ha₀, hu0, Set.ext fun z ↦ ?_⟩
  constructor
  · intro hz
    have hv : z -ᵥ a₀ ∈ vectorSpan ℝ A := by
      rw [← direction_affineSpan]
      exact AffineSubspace.vsub_mem_direction hz (subset_affineSpan ℝ A ha₀)
    obtain ⟨t, ht⟩ := hu_span ⟨z -ᵥ a₀, hv⟩
    refine ⟨t, ?_⟩
    have htu : t • u = z - a₀ := by simpa [vsub_eq_sub] using congrArg Subtype.val ht
    exact (eq_add_of_sub_eq htu.symm).trans (add_comm _ _)
  · rintro ⟨t, rfl⟩
    have hmem : t • u ∈ (affineSpan ℝ A).direction := by
      rw [direction_affineSpan]; exact Submodule.smul_mem _ t hu_mem
    simpa [vadd_eq_add, add_comm] using
      AffineSubspace.vadd_mem_of_mem_direction hmem (subset_affineSpan ℝ A ha₀)

private lemma exists_segment_of_setAffineDim_eq_one {n : ℕ}
    {K A : Set (EuclideanSpace ℝ (Fin n))} (hK : IsSymmetricConvexBody K)
    (hA : A.Nonempty) (hAc : IsCompact A) (hdim : setAffineDim A = 1)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ convexHull ℝ A) :
    ∃ a₁ ∈ A, ∃ a₂ ∈ A, a ∈ segment ℝ a₁ a₂ ∧
      gauge K (a₂ - a₁) ≤ 2 * kConvHausdorffDist K A := by
  obtain ⟨a₀, u, _, hu0, hspan⟩ := exists_line_basis_of_setAffineDim_eq_one hA hdim
  let f : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun t ↦ a₀ + t • u
      linear := LinearMap.toSpanSingleton ℝ _ u
      map_vadd' := fun p v ↦ by
        simp only [vadd_eq_add, LinearMap.toSpanSingleton_apply]
        rw [add_smul]; abel }
  have hf_eq : ∀ t : ℝ, f t = a₀ + t • u := fun _ ↦ rfl
  have hf_emb : Topology.IsClosedEmbedding f := by
    have h_eq : (f : ℝ → EuclideanSpace ℝ (Fin n)) = (· + a₀) ∘ fun t : ℝ ↦ t • u := by
      ext t; simp [hf_eq, add_comm]
    exact h_eq ▸ (Homeomorph.addRight a₀).isClosedEmbedding.comp (isClosedEmbedding_smul_left hu0)
  let S : Set ℝ := f ⁻¹' A
  have hSc : IsCompact S := hf_emb.isCompact_preimage hAc
  have hA_sub : A ⊆ Set.range f := fun z hz ↦ by
    have hzs : z ∈ (affineSpan ℝ A : Set _) := subset_affineSpan ℝ A hz
    rw [hspan] at hzs
    obtain ⟨t, rfl⟩ := hzs
    exact ⟨t, rfl⟩
  have hA_eq : A = f '' S := by
    ext z; refine ⟨fun hz ↦ ?_, ?_⟩
    · obtain ⟨t, rfl⟩ := hA_sub hz; exact ⟨t, hz, rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ht
  have hconv_sub : convexHull ℝ A ⊆ f '' convexHull ℝ S := by
    rw [hA_eq, ← f.image_convexHull S]
  obtain ⟨t_a, ht_a_conv, rfl⟩ := hconv_sub ha
  let S_le : Set ℝ := {t ∈ S | t ≤ t_a}
  let S_ge : Set ℝ := {t ∈ S | t_a ≤ t}
  have hS_le_ne : S_le.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hsub : S ⊆ Set.Ioi t_a := fun t ht ↦ lt_of_not_ge fun hle ↦ by
      have : t ∈ S_le := ⟨ht, hle⟩
      rw [hne] at this; exact this
    exact lt_irrefl t_a (convexHull_min hsub (convex_Ioi t_a) ht_a_conv)
  have hS_ge_ne : S_ge.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hsub : S ⊆ Set.Iio t_a := fun t ht ↦ lt_of_not_ge fun hle ↦ by
      have : t ∈ S_ge := ⟨ht, hle⟩
      rw [hne] at this; exact this
    exact lt_irrefl t_a (convexHull_min hsub (convex_Iio t_a) ht_a_conv)
  obtain ⟨t₁, ht₁, ht₁_max⟩ := (hSc.inter_right isClosed_Iic).exists_isGreatest hS_le_ne
  obtain ⟨t₂, ht₂, ht₂_min⟩ := (hSc.inter_right isClosed_Ici).exists_isLeast hS_ge_ne
  have ht₁_mem : t₁ ∈ S := ht₁.1
  have ht₂_mem : t₂ ∈ S := ht₂.1
  have ht₁_le : t₁ ≤ t_a := ht₁.2
  have ht₂_ge : t_a ≤ t₂ := ht₂.2
  refine ⟨f t₁, ht₁_mem, f t₂, ht₂_mem, ?_, ?_⟩
  · have hseg : t_a ∈ segment ℝ t₁ t₂ := by
      rw [segment_eq_Icc (ht₁_le.trans ht₂_ge)]
      exact ⟨ht₁_le, ht₂_ge⟩
    exact image_segment ℝ f t₁ t₂ ▸ ⟨t_a, hseg, rfl⟩
  · let m : EuclideanSpace ℝ (Fin n) := midpoint ℝ (f t₁) (f t₂)
    have hm_conv : m ∈ convexHull ℝ A :=
      (convex_convexHull ℝ A).midpoint_mem (subset_convexHull ℝ A ht₁_mem)
        (subset_convexHull ℝ A ht₂_mem)
    have hdist_le : kPointSetDist K m A ≤ kConvHausdorffDist K A :=
      kPointSetDist_le_kConvHausdorffDist hK hAc hm_conv
    obtain ⟨b, hbA, hgb⟩ := exists_mem_kPointSetDist_eq hK hA hAc m
    rw [← hgb] at hdist_le
    have hb_img : b ∈ f '' S := hA_eq ▸ hbA
    obtain ⟨tb, htbS, rfl⟩ := hb_img
    have hm_eq : m = f ((t₁ + t₂) / 2) := by
      simp only [m, midpoint_eq_smul_add, hf_eq]
      ext i; simp; ring
    have h_diff : ∀ s : ℝ, m - f s = ((t₁ + t₂) / 2 - s) • u := fun s ↦ by
      rw [hm_eq, hf_eq, hf_eq, add_sub_add_left_eq_sub, ← sub_smul]
    have h_len : gauge K (f t₂ - f t₁) = (t₂ - t₁) * gauge K u := by
      have : f t₂ - f t₁ = (t₂ - t₁) • u := by
        rw [hf_eq, hf_eq, add_sub_add_left_eq_sub, ← sub_smul]
      rw [this, hK.gauge_smul, abs_of_nonneg (sub_nonneg.mpr (ht₁_le.trans ht₂_ge))]
    have h_m_tb : gauge K (m - f tb) = |(t₁ + t₂) / 2 - tb| * gauge K u := by
      rw [h_diff tb, hK.gauge_smul]
    have h_tb_out : tb ≤ t₁ ∨ t₂ ≤ tb := by
      rcases le_or_gt tb t_a with hle | hgt
      · left; exact ht₁_max ⟨htbS, hle⟩
      · right; exact ht₂_min ⟨htbS, hgt.le⟩
    have h_abs : (t₂ - t₁) / 2 ≤ |(t₁ + t₂) / 2 - tb| := by
      rcases h_tb_out with h1 | h2
      · rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith)]; linarith
    have hu_nn : 0 ≤ gauge K u := gauge_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right h_abs hu_nn]

private lemma mem_add_convexHull_or_convexHull_add_of_pos_ratio {n : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin n))} {a₁ a₂ b₁ b₂ a b : EuclideanSpace ℝ (Fin n)}
    (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B)
    (ha : a ∈ segment ℝ a₁ a₂) (hb : b ∈ segment ℝ b₁ b₂)
    {r : ℝ} (hr : 0 < r) (hba : b₂ - b₁ = r • (a₂ - a₁)) :
    a + b ∈ (A + convexHull ℝ B) ∪ (convexHull ℝ A + B) := by
  rw [segment_eq_image'] at ha hb
  obtain ⟨sa, hsa, ha_eq⟩ := ha
  obtain ⟨sb, hsb, hb_eq⟩ := hb
  dsimp only at ha_eq hb_eq
  rcases le_or_gt (1 : ℝ) r with h1_le | _
  · left
    by_cases hsum : sb + sa / r ≤ 1
    · refine Set.mem_add.mpr ⟨a₁, ha₁, b₁ + (sb + sa / r) • (b₂ - b₁),
        (convex_convexHull ℝ B).segment_subset (subset_convexHull ℝ B hb₁)
          (subset_convexHull ℝ B hb₂) ?_, ?_⟩
      · rw [segment_eq_image']
        exact ⟨sb + sa / r, ⟨add_nonneg hsb.1 (div_nonneg hsa.1 hr.le), hsum⟩, rfl⟩
      · rw [← ha_eq, ← hb_eq, hba]
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        field_simp [hr.ne']; ring
    · have hlo : 0 ≤ sb - (1 - sa) / r := by
        have : (1 : ℝ) / r ≤ 1 := (div_le_one hr).mpr h1_le
        linarith [show sa / r + (1 - sa) / r = 1 / r by rw [← add_div]; ring]
      have hhi : sb - (1 - sa) / r ≤ 1 := by
        have : 0 ≤ (1 - sa) / r := div_nonneg (by linarith [hsa.2]) hr.le
        linarith [hsb.2]
      refine Set.mem_add.mpr ⟨a₂, ha₂, b₁ + (sb - (1 - sa) / r) • (b₂ - b₁),
        (convex_convexHull ℝ B).segment_subset (subset_convexHull ℝ B hb₁)
          (subset_convexHull ℝ B hb₂) ?_, ?_⟩
      · rw [segment_eq_image']
        exact ⟨sb - (1 - sa) / r, ⟨hlo, hhi⟩, rfl⟩
      · rw [← ha_eq, ← hb_eq, hba]
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        field_simp [hr.ne']; ring
  · right
    by_cases hsum : sa + sb * r ≤ 1
    · refine Set.mem_add.mpr ⟨a₁ + (sa + sb * r) • (a₂ - a₁),
        (convex_convexHull ℝ A).segment_subset (subset_convexHull ℝ A ha₁)
          (subset_convexHull ℝ A ha₂) ?_, b₁, hb₁, ?_⟩
      · rw [segment_eq_image']
        exact ⟨sa + sb * r, ⟨by linarith [hsa.1, mul_nonneg hsb.1 hr.le], hsum⟩, rfl⟩
      · rw [← ha_eq, ← hb_eq, hba]
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    · have hlo : 0 ≤ sa - (1 - sb) * r := by linarith
      have hhi : sa - (1 - sb) * r ≤ 1 := by
        have : 0 ≤ (1 - sb) * r := mul_nonneg (by linarith [hsb.2]) hr.le
        linarith [hsa.2]
      refine Set.mem_add.mpr ⟨a₁ + (sa - (1 - sb) * r) • (a₂ - a₁),
        (convex_convexHull ℝ A).segment_subset (subset_convexHull ℝ A ha₁)
          (subset_convexHull ℝ A ha₂) ?_, b₂, hb₂, ?_⟩
      · rw [segment_eq_image']
        exact ⟨sa - (1 - sb) * r, ⟨hlo, hhi⟩, rfl⟩
      · rw [← ha_eq, ← hb_eq, hba]
        have hb2_eq : b₂ = b₁ + r • (a₂ - a₁) := by rw [← hba]; abel
        rw [hb2_eq]
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring

private lemma mem_add_convexHull_or_convexHull_add_of_collinear {n : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin n))} {a₁ a₂ b₁ b₂ a b : EuclideanSpace ℝ (Fin n)}
    (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B)
    (ha : a ∈ segment ℝ a₁ a₂) (hb : b ∈ segment ℝ b₁ b₂)
    (hnot : ¬ LinearIndependent ℝ ![a₂ - a₁, b₂ - b₁]) :
    a + b ∈ (A + convexHull ℝ B) ∪ (convexHull ℝ A + B) := by
  by_cases ha_eq : a₂ - a₁ = 0
  · have : a = a₁ := by
      rw [sub_eq_zero.mp ha_eq, segment_same, Set.mem_singleton_iff] at ha; exact ha
    left
    refine Set.add_mem_add (this ▸ ha₁) ?_
    exact (convex_convexHull ℝ B).segment_subset (subset_convexHull ℝ B hb₁)
      (subset_convexHull ℝ B hb₂) hb
  by_cases hb_eq : b₂ - b₁ = 0
  · have : b = b₁ := by
      rw [sub_eq_zero.mp hb_eq, segment_same, Set.mem_singleton_iff] at hb; exact hb
    right
    refine Set.add_mem_add ?_ (this ▸ hb₁)
    exact (convex_convexHull ℝ A).segment_subset (subset_convexHull ℝ A ha₁)
      (subset_convexHull ℝ A ha₂) ha
  rw [Fintype.linearIndependent_iff] at hnot
  push Not at hnot
  obtain ⟨c, hc, i, hci⟩ := hnot
  have hc_eq : c 0 • (a₂ - a₁) + c 1 • (b₂ - b₁) = 0 := by
    simpa [Fin.sum_univ_two] using hc
  have hc0 : c 0 ≠ 0 := by
    intro h0; fin_cases i
    · exact hci h0
    · exact hci ((smul_eq_zero.mp (by simpa [h0] using hc_eq)).resolve_right hb_eq)
  have hc1 : c 1 ≠ 0 := by
    intro h1; fin_cases i
    · exact hci ((smul_eq_zero.mp (by simpa [h1] using hc_eq)).resolve_right ha_eq)
    · exact hci h1
  let r : ℝ := -(c 0 / c 1)
  have hr_ne : r ≠ 0 := neg_ne_zero.mpr (div_ne_zero hc0 hc1)
  have hba : b₂ - b₁ = r • (a₂ - a₁) := by
    have h' := congrArg ((c 1)⁻¹ • ·) hc_eq
    simp only [smul_add, smul_smul, smul_zero, inv_mul_cancel₀ hc1, one_smul] at h'
    rw [eq_neg_of_add_eq_zero_right h', neg_smul]
    simp [div_eq_inv_mul, mul_comm]
  rcases lt_or_gt_of_ne hr_ne with hr_neg | hr_pos
  · exact mem_add_convexHull_or_convexHull_add_of_pos_ratio ha₁ ha₂ hb₂ hb₁ ha
      (segment_symm ℝ b₁ b₂ ▸ hb) (neg_pos.mpr hr_neg)
      (by rw [← neg_sub b₂ b₁, hba, ← neg_smul])
  · exact mem_add_convexHull_or_convexHull_add_of_pos_ratio ha₁ ha₂ hb₁ hb₂ ha hb hr_pos hba

/-- One-dimensional case of `\label{lemma:parallelogram_reduction_K_norm}` (`v2_main.tex`,
`arXiv:2604.20387v2`): characterization of points in $\mathrm{conv}(A + B) \setminus ((A +
\mathrm{conv}(B)) \cup (\mathrm{conv}(A) + B))$ when both nonempty compact sets $A, B \subseteq
\mathbb{R}^n$ have affine dimension $1$, yielding endpoints in $A$ and $B$ spanning a
parallelogram whose sides have $K$-length at most $2 d^{(K)}(A)$ and $2 d^{(K)}(B)$. -/
theorem exists_parallelogram_of_setAffineDim_eq_one {n : ℕ}
    {K A B : Set (EuclideanSpace ℝ (Fin n))} (hK : IsSymmetricConvexBody K)
    (hA : A.Nonempty) (hAc : IsCompact A) (hdimA : setAffineDim A = 1)
    (hB : B.Nonempty) (hBc : IsCompact B) (hdimB : setAffineDim B = 1)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ convexHull ℝ (A + B) \ ((A + convexHull ℝ B) ∪ (convexHull ℝ A + B))) :
    ∃ a₁ ∈ A, ∃ a₂ ∈ A, ∃ b₁ ∈ B, ∃ b₂ ∈ B,
      LinearIndependent ℝ ![a₂ - a₁, b₂ - b₁] ∧
      x ∈ parallelogram (a₁ + b₁) (a₂ - a₁) (b₂ - b₁) ∧
      gauge K (a₂ - a₁) ≤ 2 * kConvHausdorffDist K A ∧
      gauge K (b₂ - b₁) ≤ 2 * kConvHausdorffDist K B := by
  have hx_sum : x ∈ convexHull ℝ A + convexHull ℝ B := by
    rw [← convexHull_add_eq]; exact hx.1
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hx_sum
  obtain ⟨a₁, ha₁, a₂, ha₂, ha_seg, ha_len⟩ :=
    exists_segment_of_setAffineDim_eq_one hK hA hAc hdimA ha
  obtain ⟨b₁, hb₁, b₂, hb₂, hb_seg, hb_len⟩ :=
    exists_segment_of_setAffineDim_eq_one hK hB hBc hdimB hb
  have hx_par : a + b ∈ parallelogram (a₁ + b₁) (a₂ - a₁) (b₂ - b₁) := by
    rw [← segment_add_segment_eq_parallelogram]
    exact Set.add_mem_add ha_seg hb_seg
  have hlin : LinearIndependent ℝ ![a₂ - a₁, b₂ - b₁] := by
    by_contra hnot
    exact hx.2 (mem_add_convexHull_or_convexHull_add_of_collinear
      ha₁ ha₂ hb₁ hb₂ ha_seg hb_seg hnot)
  exact ⟨a₁, ha₁, a₂, ha₂, b₁, hb₁, b₂, hb₂, hlin, hx_par, ha_len, hb_len⟩

private lemma extremePoints_parallelogram_subset_add {n : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin n))} {a₁ a₂ b₁ b₂ : EuclideanSpace ℝ (Fin n)}
    (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B)
    (hlin : LinearIndependent ℝ ![a₂ - a₁, b₂ - b₁]) :
    extremePoints ℝ (parallelogram (a₁ + b₁) (a₂ - a₁) (b₂ - b₁)) ⊆ A + B := by
  rw [extremePoints_parallelogram hlin]
  intro z hz
  rcases Set.mem_insert_iff.mp hz with rfl | hz
  · exact Set.add_mem_add ha₁ hb₁
  rcases Set.mem_insert_iff.mp hz with rfl | hz
  · rw [show a₁ + b₁ + (a₂ - a₁) = a₂ + b₁ by abel]; exact Set.add_mem_add ha₂ hb₁
  rcases Set.mem_insert_iff.mp hz with rfl | hz
  · rw [show a₁ + b₁ + (b₂ - b₁) = a₁ + b₂ by abel]; exact Set.add_mem_add ha₁ hb₂
  · rw [Set.mem_singleton_iff.mp hz, show a₁ + b₁ + (a₂ - a₁) + (b₂ - b₁) = a₂ + b₂ by abel]
    exact Set.add_mem_add ha₂ hb₂

/-- Packaged `IsParallelogram` corollary of `exists_parallelogram_of_setAffineDim_eq_one`
(`\label{lemma:parallelogram_reduction_K_norm}`, `v2_main.tex`, `arXiv:2604.20387v2`). -/
theorem exists_isParallelogram_of_setAffineDim_eq_one {n : ℕ}
    {K A B : Set (EuclideanSpace ℝ (Fin n))} (hK : IsSymmetricConvexBody K)
    (hA : A.Nonempty) (hAc : IsCompact A) (hdimA : setAffineDim A = 1)
    (hB : B.Nonempty) (hBc : IsCompact B) (hdimB : setAffineDim B = 1)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ convexHull ℝ (A + B) \ ((A + convexHull ℝ B) ∪ (convexHull ℝ A + B))) :
    ∃ p₀ u v : EuclideanSpace ℝ (Fin n),
      IsParallelogram (parallelogram p₀ u v) ∧
      x ∈ parallelogram p₀ u v ∧
      extremePoints ℝ (parallelogram p₀ u v) ⊆ A + B ∧
      gauge K u ≤ 2 * kConvHausdorffDist K A ∧
      gauge K v ≤ 2 * kConvHausdorffDist K B := by
  obtain ⟨a₁, ha₁, a₂, ha₂, b₁, hb₁, b₂, hb₂, hlin, hx_par, ha_len, hb_len⟩ :=
    exists_parallelogram_of_setAffineDim_eq_one hK hA hAc hdimA hB hBc hdimB hx
  exact ⟨a₁ + b₁, a₂ - a₁, b₂ - b₁, isParallelogram_iff.mpr ⟨_, _, _, hlin, rfl⟩, hx_par,
    extremePoints_parallelogram_subset_add ha₁ ha₂ hb₁ hb₂ hlin, ha_len, hb_len⟩

end DimOneChar

/-! ### 2. Half-space minimum-distance lemma -/

section MinimizationLemma

/-- Half-space minimum-distance lemma (`\label{lemma:opposite_hyperplane}`, `v2_main.tex`,
`arXiv:2604.20387v2`): for a symmetric convex body $K$, a nonempty compact set $B \subseteq
\mathbb{R}^n$, and a hyperplane $\{x \mid f(x) = c\}$ ($f \ne 0$) meeting $\mathrm{conv}(B)$,
both closed half-spaces $H^+ = \{x \mid c \le f(x)\}$ and $H^- = \{x \mid f(x) \le c\}$ meet $B$,
the minimum of $\|b_1 - b_2\|_K$ over $b_1 \in B \cap H^+$, $b_2 \in B \cap H^-$ is attained, and
every minimizing pair satisfies $\|y_1 - y_2\|_K \le 2 d^{(K)}(B)$. -/
theorem exists_halfspace_min_gauge {n : ℕ}
    {K B : Set (EuclideanSpace ℝ (Fin n))} (hK : IsSymmetricConvexBody K)
    (_hB : B.Nonempty) (hBc : IsCompact B)
    (f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (_hf : f ≠ 0) (c : ℝ)
    (hHB : ({x | f x = c} ∩ convexHull ℝ B).Nonempty) :
    let Hpos : Set (EuclideanSpace ℝ (Fin n)) := {x | c ≤ f x}
    let Hneg : Set (EuclideanSpace ℝ (Fin n)) := {x | f x ≤ c}
    (B ∩ Hpos).Nonempty ∧ (B ∩ Hneg).Nonempty ∧
      (∃ b₁ ∈ B ∩ Hpos, ∃ b₂ ∈ B ∩ Hneg,
        gauge K (b₁ - b₂) =
          sInf {r : ℝ | ∃ y₁ ∈ B ∩ Hpos, ∃ y₂ ∈ B ∩ Hneg, gauge K (y₁ - y₂) = r} ∧
        gauge K (b₁ - b₂) ≤ 2 * kConvHausdorffDist K B) ∧
      (∀ y₁ ∈ B ∩ Hpos, ∀ y₂ ∈ B ∩ Hneg,
        gauge K (y₁ - y₂) =
          sInf {r : ℝ | ∃ z₁ ∈ B ∩ Hpos, ∃ z₂ ∈ B ∩ Hneg, gauge K (z₁ - z₂) = r} →
        gauge K (y₁ - y₂) ≤ 2 * kConvHausdorffDist K B) := by
  intro Hpos Hneg
  obtain ⟨z, hz_eq, hz_conv⟩ := hHB
  have hfz : f z = c := hz_eq
  have hBpos : (B ∩ Hpos).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hsub : B ⊆ {x | f x < c} := fun x hx ↦ lt_of_not_ge fun hge ↦ by
      have : x ∈ B ∩ Hpos := ⟨hx, show c ≤ f x from hge⟩
      rw [hne] at this; exact this
    have hconv_lt : Convex ℝ {x : EuclideanSpace ℝ (Fin n) | f x < c} :=
      (convex_Iio c).linear_preimage f.toLinearMap
    exact lt_irrefl c (hfz ▸ convexHull_min hsub hconv_lt hz_conv)
  have hBneg : (B ∩ Hneg).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hsub : B ⊆ {x | c < f x} := fun x hx ↦ lt_of_not_ge fun hle ↦ by
      have : x ∈ B ∩ Hneg := ⟨hx, show f x ≤ c from hle⟩
      rw [hne] at this; exact this
    have hconv_gt : Convex ℝ {x : EuclideanSpace ℝ (Fin n) | c < f x} :=
      (convex_Ioi c).linear_preimage f.toLinearMap
    exact lt_irrefl c (hfz ▸ convexHull_min hsub hconv_gt hz_conv)
  have hHpos_cl : IsClosed Hpos := isClosed_le continuous_const f.continuous
  have hHneg_cl : IsClosed Hneg := isClosed_le f.continuous continuous_const
  have hProd_comp : IsCompact ((B ∩ Hpos) ×ˢ (B ∩ Hneg)) :=
    (hBc.inter_right hHpos_cl).prod (hBc.inter_right hHneg_cl)
  have hProd_ne : ((B ∩ Hpos) ×ˢ (B ∩ Hneg)).Nonempty := hBpos.prod hBneg
  have hcont : Continuous
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ gauge K (p.1 - p.2)) :=
    hK.continuous_gauge.comp (continuous_fst.sub continuous_snd)
  obtain ⟨⟨b₁, b₂⟩, ⟨hb₁, hb₂⟩, hmin⟩ := hProd_comp.exists_isMinOn hProd_ne hcont.continuousOn
  let M : ℝ := sInf {r : ℝ | ∃ y₁ ∈ B ∩ Hpos, ∃ y₂ ∈ B ∩ Hneg, gauge K (y₁ - y₂) = r}
  have hgb_eq : gauge K (b₁ - b₂) = M := by
    refine le_antisymm ?_ (csInf_le ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; exact gauge_nonneg _⟩
      ⟨b₁, hb₁, b₂, hb₂, rfl⟩)
    refine le_csInf ⟨gauge K (b₁ - b₂), b₁, hb₁, b₂, hb₂, rfl⟩ ?_
    rintro r ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    exact hmin (Set.mk_mem_prod hy₁ hy₂)
  have hgb_le : gauge K (b₁ - b₂) ≤ 2 * kConvHausdorffDist K B := by
    by_cases hM0 : gauge K (b₁ - b₂) = 0
    · rw [hM0]; exact mul_nonneg two_pos.le (kConvHausdorffDist_nonneg K B)
    · have hM_pos : 0 < gauge K (b₁ - b₂) :=
        lt_of_le_of_ne (gauge_nonneg _) (Ne.symm hM0)
      let m : EuclideanSpace ℝ (Fin n) := midpoint ℝ b₁ b₂
      let α : ℝ := gauge K (b₁ - b₂) / 2
      have hα_pos : 0 < α := half_pos hM_pos
      have hm_conv : m ∈ convexHull ℝ B :=
        (convex_convexHull ℝ B).midpoint_mem (subset_convexHull ℝ B hb₁.1)
          (subset_convexHull ℝ B hb₂.1)
      have hdisj : Disjoint (m +ᵥ interior (α • K)) B := by
        rw [Set.disjoint_left]
        intro b hbm hbB
        have hbm_lt : gauge K (m - b) < α := (mem_vadd_interior_smul_iff hK hα_pos).mp hbm
        have hm1 : gauge K (m - b₁) = α := by
          rw [show m - b₁ = (2 : ℝ)⁻¹ • (b₂ - b₁) by
              ext i; simp [m, midpoint_eq_smul_add]; ring,
            hK.gauge_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), hK.gauge_sub_comm b₂ b₁]
          dsimp only [α]; ring
        have hm2 : gauge K (m - b₂) = α := by
          rw [show m - b₂ = (2 : ℝ)⁻¹ • (b₁ - b₂) by
              ext i; simp [m, midpoint_eq_smul_add]; ring,
            hK.gauge_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
          dsimp only [α]; ring
        rcases le_total c (f b) with hbc | hbc
        · have hlt : gauge K (b - b₂) < gauge K (b₁ - b₂) := by
            have htri : gauge K (b - b₂) ≤ gauge K (b - m) + gauge K (m - b₂) := by
              rw [show b - b₂ = (b - m) + (m - b₂) by abel]; exact hK.gauge_add_le _ _
            rw [hK.gauge_sub_comm b m] at htri
            have : gauge K (b - b₂) < α + α := by linarith [htri, hbm_lt, hm2]
            dsimp only [α] at this; linarith
          have hge : gauge K (b₁ - b₂) ≤ gauge K (b - b₂) :=
            hmin (Set.mk_mem_prod ⟨hbB, hbc⟩ hb₂)
          exact absurd hlt (not_lt_of_ge hge)
        · have hlt : gauge K (b₁ - b) < gauge K (b₁ - b₂) := by
            have htri : gauge K (b₁ - b) ≤ gauge K (b₁ - m) + gauge K (m - b) := by
              rw [show b₁ - b = (b₁ - m) + (m - b) by abel]; exact hK.gauge_add_le _ _
            rw [hK.gauge_sub_comm b₁ m] at htri
            have : gauge K (b₁ - b) < α + α := by linarith [htri, hm1, hbm_lt]
            dsimp only [α] at this; linarith
          have hge : gauge K (b₁ - b₂) ≤ gauge K (b₁ - b) :=
            hmin (Set.mk_mem_prod hb₁ ⟨hbB, hbc⟩)
          exact absurd hlt (not_lt_of_ge hge)
      have hα_le : α ≤ kPointSetDist K m B :=
        (le_kPointSetDist_iff_disjoint hK ⟨b₁, hb₁.1⟩ hα_pos).mpr hdisj
      have hd_le : kPointSetDist K m B ≤ kConvHausdorffDist K B :=
        kPointSetDist_le_kConvHausdorffDist hK hBc hm_conv
      dsimp only [α] at hα_le
      linarith
  refine ⟨hBpos, hBneg, ⟨b₁, hb₁, b₂, hb₂, hgb_eq, hgb_le⟩, fun y₁ _ y₂ _ hy_eq ↦ ?_⟩
  exact (hy_eq.trans hgb_eq.symm).trans_le hgb_le

end MinimizationLemma

/-! ### 3. Sum-decomposition lemma -/

section SummationLemma

private lemma affineSubspace_eq_direction_of_zero_mem {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ S) :
    affineSpan ℝ S = (affineSpan ℝ S).direction.toAffineSubspace := by
  refine AffineSubspace.ext_of_direction_eq ?_ ⟨0, subset_affineSpan ℝ S h0, by simp⟩
  rw [Submodule.toAffineSubspace_direction]

/-- Sum-decomposition lemma (`\label{lemma:sum_decomposition}`, `v2_main.tex`,
`arXiv:2604.20387v2`): if $L, V \subseteq \mathbb{R}^n$ are compact convex sets with
$0 \in L \cap V$, then $\mathrm{aff}(L)$ and $\mathrm{aff}(V)$ are linear subspaces
(`0 ∈ affineSpan ℝ L` and `0 ∈ affineSpan ℝ V`), and if $\mathrm{aff}(L) \subseteq \mathrm{aff}(V)$
then $L + V = V \cup (\partial V + L)$. -/
theorem zero_mem_affineSpan_and_add_eq_union_frontier {n : ℕ}
    {L V : Set (EuclideanSpace ℝ (Fin n))} (_hLc : IsCompact L) (hL : Convex ℝ L)
    (hVc : IsCompact V) (_hV : Convex ℝ V)
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ L) (h0V : (0 : EuclideanSpace ℝ (Fin n)) ∈ V) :
    (0 ∈ affineSpan ℝ L ∧ affineSpan ℝ L = (affineSpan ℝ L).direction.toAffineSubspace) ∧
    (0 ∈ affineSpan ℝ V ∧ affineSpan ℝ V = (affineSpan ℝ V).direction.toAffineSubspace) ∧
    (affineSpan ℝ L ≤ affineSpan ℝ V → L + V = V ∪ (frontier V + L)) := by
  refine ⟨⟨subset_affineSpan ℝ L h0L, affineSubspace_eq_direction_of_zero_mem h0L⟩,
    ⟨subset_affineSpan ℝ V h0V, affineSubspace_eq_direction_of_zero_mem h0V⟩, fun _ ↦ ?_⟩
  refine Subset.antisymm ?_ ?_
  · rintro x hx
    by_cases hxV : x ∈ V
    · exact Or.inl hxV
    obtain ⟨l, hl, v, hv, rfl⟩ := Set.mem_add.mp hx
    have hcon : IsPreconnected (segment ℝ v (l + v)) := (convex_segment v (l + v)).isPreconnected
    obtain ⟨z, hz_seg, hz_fr⟩ := hcon.inter_frontier_nonempty
      ⟨v, left_mem_segment ℝ v (l + v), hv⟩ ⟨l + v, right_mem_segment ℝ v (l + v), hxV⟩
    right
    rw [segment_eq_image'] at hz_seg
    obtain ⟨t, ht, hz_eq⟩ := hz_seg
    refine Set.mem_add.mpr ⟨z, hz_fr, (1 - t) • l, ?_, ?_⟩
    · have hcomb : (1 - t) • l + t • (0 : EuclideanSpace ℝ (Fin n)) = (1 - t) • l := by simp
      rw [← hcomb]
      exact hL hl h0L (sub_nonneg.mpr ht.2) ht.1 (by ring)
    · rw [← hz_eq]
      dsimp only
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  · rintro x (hxV | hxfr)
    · simpa [zero_add] using Set.add_mem_add h0L hxV
    · obtain ⟨z, hz, l, hl, rfl⟩ := Set.mem_add.mp hxfr
      have hzV : z ∈ V := by rw [← hVc.isClosed.closure_eq]; exact frontier_subset_closure hz
      rw [add_comm z l]
      exact Set.add_mem_add hl hzV

/-- Relative-boundary variant of `zero_mem_affineSpan_and_add_eq_union_frontier`
(`\label{lemma:sum_decomposition}`, `v2_main.tex`, `arXiv:2604.20387v2`): under $0 \in L \cap V$
and $\mathrm{aff}(L) \subseteq \mathrm{aff}(V)$, $L + V = V \cup (\mathrm{rel}\partial V + L)$,
where $\mathrm{rel}\partial V = \mathrm{intrinsicFrontier}\ \mathbb{R}\ V$. -/
theorem zero_mem_affineSpan_and_add_eq_union_relFrontier {n : ℕ}
    {L V : Set (EuclideanSpace ℝ (Fin n))} (_hLc : IsCompact L) (hL : Convex ℝ L)
    (hVc : IsCompact V) (_hV : Convex ℝ V)
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ L) (h0V : (0 : EuclideanSpace ℝ (Fin n)) ∈ V)
    (haff : affineSpan ℝ L ≤ affineSpan ℝ V) :
    L + V = V ∪ (intrinsicFrontier ℝ V + L) := by
  refine Subset.antisymm ?_ ?_
  · rintro x hx
    by_cases hxV : x ∈ V
    · exact Or.inl hxV
    obtain ⟨l, hl, v, hv, rfl⟩ := Set.mem_add.mp hx
    have hl_span : l ∈ affineSpan ℝ V := haff (subset_affineSpan ℝ L hl)
    have hv_span : v ∈ affineSpan ℝ V := subset_affineSpan ℝ V hv
    have hl0_span : (0 : EuclideanSpace ℝ (Fin n)) ∈ affineSpan ℝ V := subset_affineSpan ℝ V h0V
    have hlv_span : l + v ∈ affineSpan ℝ V := by
      have hdir : l ∈ (affineSpan ℝ V).direction := by
        simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hl_span hl0_span
      simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hdir hv_span
    let p₀ : affineSpan ℝ V := ⟨v, hv_span⟩
    let p₁ : affineSpan ℝ V := ⟨l + v, hlv_span⟩
    let segSub : Set (affineSpan ℝ V) :=
      (fun t : ℝ ↦ (⟨v + t • l, by
        have ht_dir : t • l ∈ (affineSpan ℝ V).direction := by
          have hdir : l ∈ (affineSpan ℝ V).direction := by
            simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hl_span hl0_span
          exact Submodule.smul_mem _ t hdir
        simpa [vadd_eq_add, add_comm] using
          AffineSubspace.vadd_mem_of_mem_direction ht_dir hv_span⟩ : affineSpan ℝ V)) ''
        Set.Icc (0 : ℝ) 1
    have hcon_sub : IsPreconnected segSub := by
      refine isPreconnected_Icc.image _ (Continuous.continuousOn ?_)
      refine Continuous.subtype_mk (continuous_const.add (continuous_id.smul continuous_const)) _
    have hp₀_seg : p₀ ∈ segSub := ⟨0, ⟨le_rfl, zero_le_one⟩, by ext; simp [p₀]⟩
    have hp₁_seg : p₁ ∈ segSub := ⟨1, ⟨zero_le_one, le_rfl⟩, by ext; simp [p₁, add_comm]⟩
    have hp₀_in : p₀ ∈ ((↑) ⁻¹' V : Set (affineSpan ℝ V)) := hv
    have hp₁_out : p₁ ∉ ((↑) ⁻¹' V : Set (affineSpan ℝ V)) := hxV
    obtain ⟨zsub, ⟨t, ht, hzsub_eq⟩, hz_fr⟩ :=
      hcon_sub.inter_frontier_nonempty ⟨p₀, hp₀_seg, hp₀_in⟩ ⟨p₁, hp₁_seg, hp₁_out⟩
    have hz_infr : (zsub : EuclideanSpace ℝ (Fin n)) ∈ intrinsicFrontier ℝ V :=
      ⟨zsub, hz_fr, rfl⟩
    right
    refine Set.mem_add.mpr ⟨(zsub : EuclideanSpace ℝ (Fin n)), hz_infr, (1 - t) • l, ?_, ?_⟩
    · have hcomb : (1 - t) • l + t • (0 : EuclideanSpace ℝ (Fin n)) = (1 - t) • l := by simp
      rw [← hcomb]
      exact hL hl h0L (sub_nonneg.mpr ht.2) ht.1 (by ring)
    · have hz_val : (zsub : EuclideanSpace ℝ (Fin n)) = v + t • l := by
        simpa using congrArg Subtype.val hzsub_eq.symm
      rw [hz_val]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · rintro x (hxV | hxfr)
    · simpa [zero_add] using Set.add_mem_add h0L hxV
    · obtain ⟨z, hz, l, hl, rfl⟩ := Set.mem_add.mp hxfr
      have hzV : z ∈ V := intrinsicFrontier_subset hVc.isClosed hz
      rw [add_comm z l]
      exact Set.add_mem_add hl hzV

end SummationLemma

/-! ### 4. Line-passing lemma -/

section LineIntersection

/-- Line-cross-section identity and disjointness (`\label{lemma:line_passing_technical_lemma}`,
`v2_main.tex`, `arXiv:2604.20387v2`): for compact sets $A, B \subseteq \mathbb{R}^n$ with affine
dimension $\ge 1$, $x \in \mathrm{conv}(A + B) \setminus ((A + \mathrm{conv}(B)) \cup
(\mathrm{conv}(A) + B))$, distinct $a_1, a_2 \in A$ with $x \in [a_1, a_2] + \mathrm{conv}(B)$,
and the line $L = \{x + t (a_2 - a_1) \mid t \in \mathbb{R}\}$ through $x$ parallel to
$[a_1, a_2]$, the cross section $L \cap (\mathrm{conv}(B) + \{a_1\})$ is nonempty, translates by
$[0, a_2 - a_1]$ onto $L \cap (\mathrm{conv}(B) + [a_1, a_2])$, places $x$ in $\{y\} +
[0, a_2 - a_1]$ for every $y$ in the cross section, and is disjoint from $B + \{a_1, a_2\}$. -/
theorem line_inter_convexHull_translate_eq_and_disjoint {n : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin n))} (_hAc : IsCompact A) (_hBc : IsCompact B)
    (_hdimA : 1 ≤ setAffineDim A) (_hdimB : 1 ≤ setAffineDim B)
    {x a₁ a₂ : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ convexHull ℝ (A + B) \ ((A + convexHull ℝ B) ∪ (convexHull ℝ A + B)))
    (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (hne : a₁ ≠ a₂)
    (hxseg : x ∈ segment ℝ a₁ a₂ + convexHull ℝ B) :
    let L : Set (EuclideanSpace ℝ (Fin n)) := {z | ∃ t : ℝ, z = x + t • (a₂ - a₁)}
    (L ∩ (convexHull ℝ B + {a₁})).Nonempty ∧
      (L ∩ (convexHull ℝ B + {a₁})) + segment ℝ 0 (a₂ - a₁) =
        L ∩ (convexHull ℝ B + segment ℝ a₁ a₂) ∧
      (∀ y ∈ L ∩ (convexHull ℝ B + {a₁}), x ∈ ({y} : Set _) + segment ℝ 0 (a₂ - a₁)) ∧
      Disjoint (L ∩ (convexHull ℝ B + {a₁})) (B + ({a₁, a₂} : Set _)) := by
  intro L
  have hseg_shift : segment ℝ a₁ a₂ = {a₁} + segment ℝ 0 (a₂ - a₁) := by
    ext z; simp only [Set.mem_add, Set.mem_singleton_iff, exists_eq_left, segment_eq_image']
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨t • (a₂ - a₁), ⟨t, ht, by simp⟩, rfl⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, by simp⟩
  have hL_trans : ∀ z ∈ L, ∀ r : ℝ, z + r • (a₂ - a₁) ∈ L := by
    rintro z ⟨t, rfl⟩ r; exact ⟨t + r, by rw [add_assoc, ← add_smul]⟩
  have hL_sub_trans : ∀ z ∈ L, ∀ r : ℝ, z - r • (a₂ - a₁) ∈ L := by
    rintro z ⟨t, rfl⟩ r
    exact ⟨t - r, by rw [sub_eq_add_neg, add_assoc, ← neg_smul, ← add_smul, ← sub_eq_add_neg]⟩
  have heq : (L ∩ (convexHull ℝ B + {a₁})) + segment ℝ 0 (a₂ - a₁) =
      L ∩ (convexHull ℝ B + segment ℝ a₁ a₂) := by
    ext z
    constructor
    · rintro ⟨y, ⟨hyL, hyB⟩, s, hs, rfl⟩
      rw [segment_eq_image'] at hs
      obtain ⟨t, ht, rfl⟩ := hs
      refine ⟨by simpa using hL_trans y hyL t, ?_⟩
      rw [hseg_shift, ← add_assoc]
      refine Set.add_mem_add hyB ?_
      rw [segment_eq_image']
      exact ⟨t, ht, rfl⟩
    · rintro ⟨hzL, hzCB⟩
      rw [hseg_shift, ← add_assoc] at hzCB
      obtain ⟨y, hyB, s, hs, rfl⟩ := Set.mem_add.mp hzCB
      rw [segment_eq_image'] at hs
      obtain ⟨t, ht, rfl⟩ := hs
      refine ⟨y, ⟨?_, hyB⟩, 0 + t • (a₂ - a₁ - 0), ?_, rfl⟩
      · have hy_eq : y = (y + (0 + t • (a₂ - a₁ - 0))) - t • (a₂ - a₁) := by simp
        rw [hy_eq]
        exact hL_sub_trans _ hzL t
      · rw [segment_eq_image']
        exact ⟨t, ht, rfl⟩
  have hx_mem : x ∈ L ∩ (convexHull ℝ B + segment ℝ a₁ a₂) := by
    refine ⟨⟨0, by simp⟩, ?_⟩
    rwa [add_comm] at hxseg
  have hne_inter : (L ∩ (convexHull ℝ B + {a₁})).Nonempty := by
    rw [← heq] at hx_mem
    obtain ⟨y, hy, _, _, _⟩ := Set.mem_add.mp hx_mem
    exact ⟨y, hy⟩
  have h_between : ∀ y ∈ L ∩ (convexHull ℝ B + {a₁}),
      x ∈ ({y} : Set _) + segment ℝ 0 (a₂ - a₁) := by
    intro y hy
    obtain ⟨t, htx⟩ := hy.1
    have hx_y : x = y + (-t) • (a₂ - a₁) := by
      rw [htx, neg_smul, add_neg_cancel_right]
    have hx_mem' : x ∈ (L ∩ (convexHull ℝ B + {a₁})) + segment ℝ 0 (a₂ - a₁) := heq ▸ hx_mem
    obtain ⟨y₀, hy₀, s, hs, hxy₀⟩ := Set.mem_add.mp hx_mem'
    rw [segment_eq_image'] at hs
    obtain ⟨θ, hθ, rfl⟩ := hs
    dsimp only at hxy₀
    have hy₀L := hy₀.1
    obtain ⟨t₀, hty₀⟩ := hy₀L
    have hu0 : a₂ - a₁ ≠ 0 := sub_ne_zero.mpr hne.symm
    have ht₀_eq : t₀ = -θ := by
      have h0 : (t₀ + θ) • (a₂ - a₁) = 0 := by
        have h1 := congrArg (· - x) hxy₀
        rw [hty₀] at h1
        simpa [add_assoc, add_smul] using h1
      exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp h0).resolve_right hu0)
    have h_convex1 : Convex ℝ (convexHull ℝ B + {a₁}) :=
      (convex_convexHull ℝ B).add (convex_singleton a₁)
    have h_nonneg : 0 ≤ -t := by
      by_contra hlt
      push Not at hlt
      have ht_pos : 0 < t := by linarith
      have hx_seg1 : x ∈ segment ℝ y₀ y := by
        rw [segment_eq_image']
        have hden : 0 < θ + t := by linarith [hθ.1]
        refine ⟨θ / (θ + t), ⟨div_nonneg hθ.1 hden.le,
          (div_le_one hden).mpr (by linarith)⟩, ?_⟩
        dsimp only
        rw [hty₀, htx, ht₀_eq]
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        field_simp [hden.ne']; ring
      have hx_bad : x ∈ A + convexHull ℝ B := by
        have hx_in : x ∈ convexHull ℝ B + {a₁} := h_convex1.segment_subset hy₀.2 hy.2 hx_seg1
        rw [add_comm] at hx_in
        obtain ⟨a, ha_s, b, hb_s, rfl⟩ := Set.mem_add.mp hx_in
        rw [Set.mem_singleton_iff.mp ha_s]
        exact Set.add_mem_add ha₁ hb_s
      exact hx.2 (Or.inl hx_bad)
    have h_le_one : -t ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have ht1_neg : t + 1 < 0 := by linarith
      have h_convex2 : Convex ℝ (convexHull ℝ B + {a₂}) :=
        (convex_convexHull ℝ B).add (convex_singleton a₂)
      have hshift_mem : ∀ w ∈ convexHull ℝ B + {a₁}, w + (a₂ - a₁) ∈ convexHull ℝ B + {a₂} := by
        rintro w hw
        obtain ⟨b, hb, a, ha_s, rfl⟩ := Set.mem_add.mp hw
        rw [Set.mem_singleton_iff.mp ha_s]
        refine Set.mem_add.mpr ⟨b, hb, a₂, rfl, ?_⟩
        abel
      have hx_seg2 : x ∈ segment ℝ (y₀ + (a₂ - a₁)) (y + (a₂ - a₁)) := by
        rw [segment_eq_image']
        let p : ℝ := 1 - θ
        let q : ℝ := -(t + 1)
        have hp : 0 ≤ p := sub_nonneg.mpr hθ.2
        have hq : 0 < q := neg_pos.mpr ht1_neg
        have hden : 0 < p + q := by linarith
        refine ⟨p / (p + q), ⟨div_nonneg hp hden.le, (div_le_one hden).mpr (by linarith)⟩, ?_⟩
        dsimp only
        rw [hty₀, htx, ht₀_eq]
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        field_simp [hden.ne']
        dsimp only [p, q]; ring
      have hx_bad : x ∈ A + convexHull ℝ B := by
        have hx_in : x ∈ convexHull ℝ B + {a₂} :=
          h_convex2.segment_subset (hshift_mem y₀ hy₀.2) (hshift_mem y hy.2) hx_seg2
        rw [add_comm] at hx_in
        obtain ⟨a, ha_s, b, hb_s, rfl⟩ := Set.mem_add.mp hx_in
        rw [Set.mem_singleton_iff.mp ha_s]
        exact Set.add_mem_add ha₂ hb_s
      exact hx.2 (Or.inl hx_bad)
    refine Set.mem_add.mpr ⟨y, rfl, (-t) • (a₂ - a₁), ?_, hx_y.symm⟩
    rw [segment_eq_image']
    exact ⟨-t, ⟨h_nonneg, h_le_one⟩, by simp⟩
  refine ⟨hne_inter, heq, h_between, ?_⟩
  rw [Set.disjoint_left]
  rintro y hy ⟨b, hb, a, ha_pair, rfl⟩
  rcases Set.mem_insert_iff.mp ha_pair with ha_eq1 | ha2
  · rw [ha_eq1] at hy
    have hx_y := h_between (b + a₁) hy
    obtain ⟨y', hy', s, hs, hy_eq⟩ := Set.mem_add.mp hx_y
    rw [Set.mem_singleton_iff.mp hy'] at hy_eq
    rw [segment_eq_image'] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    have hx_bad : x ∈ convexHull ℝ A + B := by
      refine Set.mem_add.mpr ⟨a₁ + t • (a₂ - a₁),
        (convex_convexHull ℝ A).segment_subset (subset_convexHull ℝ A ha₁)
          (subset_convexHull ℝ A ha₂) ?_, b, hb, ?_⟩
      · rw [segment_eq_image']; exact ⟨t, ht, rfl⟩
      · rw [← hy_eq]; simp; abel
    exact hx.2 (Or.inr hx_bad)
  · rw [Set.mem_singleton_iff.mp ha2] at hy
    have h_trans_mem : b + a₁ ∈ L ∩ (convexHull ℝ B + {a₁}) := by
      refine ⟨?_, Set.add_mem_add (subset_convexHull ℝ B hb) rfl⟩
      have h_eq : b + a₁ = (b + a₂) - (1 : ℝ) • (a₂ - a₁) := by simp; abel
      rw [h_eq]
      exact hL_sub_trans (b + a₂) hy.1 1
    have hx_y := h_between (b + a₁) h_trans_mem
    obtain ⟨y', hy', s, hs, hy_eq⟩ := Set.mem_add.mp hx_y
    rw [Set.mem_singleton_iff.mp hy'] at hy_eq
    rw [segment_eq_image'] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    have hx_bad : x ∈ convexHull ℝ A + B := by
      refine Set.mem_add.mpr ⟨a₁ + t • (a₂ - a₁),
        (convex_convexHull ℝ A).segment_subset (subset_convexHull ℝ A ha₁)
          (subset_convexHull ℝ A ha₂) ?_, b, hb, ?_⟩
      · rw [segment_eq_image']; exact ⟨t, ht, rfl⟩
      · rw [← hy_eq]; simp; abel
    exact hx.2 (Or.inr hx_bad)

end LineIntersection

/-! ### 5. Two-dimensional case of Lemma `\label{lemma:parallelogram_reduction_K_norm}` -/

section DimTwoChar

private lemma exists_distinct_segment_of_mem_frontier_convexHull_sdiff
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hAc : IsCompact A)
    {a : EuclideanSpace ℝ (Fin 2)} (ha_fr : a ∈ frontier (convexHull ℝ A)) (ha_notA : a ∉ A) :
    ∃ a₁ ∈ A, ∃ a₂ ∈ A, a₁ ≠ a₂ ∧ a ∈ segment ℝ a₁ a₂ := by
  have ha_conv : a ∈ convexHull ℝ A := by
    rw [← hAc.convexHull.isClosed.closure_eq]; exact ha_fr.1
  obtain ⟨ι, hι, z, w, hz_sub, hz_ind, hw_pos, hw_sum, hw_eq⟩ :=
    eq_pos_convex_span_of_mem_convexHull ha_conv
  let _ : Fintype ι := hι
  have hcard_le : Fintype.card ι ≤ 3 := by
    have h1 := hz_ind.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ 2 :=
      (Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin
    omega
  have hcard_ne0 : Fintype.card ι ≠ 0 := by
    intro h0; have _ := Fintype.card_eq_zero_iff.mp h0; simp at hw_sum
  have hcard_ne1 : Fintype.card ι ≠ 1 := by
    intro h1
    let e : Fin 1 ≃ ι := (Fintype.equivFinOfCardEq h1).symm
    have hw0 : w (e 0) = 1 := by simpa [← e.sum_comp] using hw_sum
    have ha_eq : a = z (e 0) := by
      have hsum := hw_eq.symm
      rw [← e.sum_comp] at hsum
      simpa [hw0] using hsum
    exact ha_notA (ha_eq ▸ hz_sub ⟨e 0, rfl⟩)
  have hcard_ne3 : Fintype.card ι ≠ 3 := by
    intro h3
    have htot : affineSpan ℝ (Set.range z) = ⊤ :=
      hz_ind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
        (by rw [finrank_euclideanSpace_fin]; exact h3)
    let b : AffineBasis ι ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨z, hz_ind, htot⟩
    let U : Set (EuclideanSpace ℝ (Fin 2)) := ⋂ i : ι, {y | 0 < b.coord i y}
    have hU_open : IsOpen U := isOpen_iInter_of_finite fun i ↦
      isOpen_lt continuous_const (continuous_barycentric_coord b i)
    have ha_comb : Finset.univ.affineCombination ℝ b w = a := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum]; exact hw_eq
    have ha_U : a ∈ U := Set.mem_iInter.mpr fun i ↦ by
      change 0 < b.coord i a
      rw [← ha_comb, b.coord_apply_combination_of_mem (Finset.mem_univ i) hw_sum]
      exact hw_pos i
    have hU_sub : U ⊆ convexHull ℝ A := fun y hy ↦ by
      have hy_pos : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ b.coord i y :=
        fun i _ ↦ (Set.mem_iInter.mp hy i).le
      have hy_sum : ∑ i : ι, b.coord i y = 1 := b.sum_coord_apply_eq_one y
      have hy_cm : Finset.univ.centerMass (fun i ↦ b.coord i y) z = y := by
        rw [Finset.centerMass_eq_of_sum_1 _ _ hy_sum]
        exact b.linear_combination_coord_eq_self y
      exact hy_cm ▸ Finset.centerMass_mem_convexHull Finset.univ hy_pos
        (by rw [hy_sum]; exact zero_lt_one) (fun i _ ↦ hz_sub ⟨i, rfl⟩)
    exact ha_fr.2 (mem_interior.mpr ⟨U, hU_sub, hU_open, ha_U⟩)
  have hcard2 : Fintype.card ι = 2 := by omega
  let e : Fin 2 ≃ ι := (Fintype.equivFinOfCardEq hcard2).symm
  refine ⟨z (e 0), hz_sub ⟨e 0, rfl⟩, z (e 1), hz_sub ⟨e 1, rfl⟩, ?_, ?_⟩
  · intro h_eq; exact absurd (e.injective (hz_ind.injective h_eq)) (by decide)
  · refine ⟨w (e 0), w (e 1), (hw_pos (e 0)).le, (hw_pos (e 1)).le, ?_, ?_⟩
    · simpa [← e.sum_comp, Fin.sum_univ_two] using hw_sum
    · simpa [← e.sum_comp, Fin.sum_univ_two] using hw_eq

private lemma exists_segment_of_mem_segment_add_convexHull
    {K A B : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsSymmetricConvexBody K)
    (hAc : IsCompact A) (hBc : IsCompact B)
    (hdimA : 1 ≤ setAffineDim A) (hdimB : 1 ≤ setAffineDim B)
    {x a₁ a₂ : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ convexHull ℝ (A + B) \ ((A + convexHull ℝ B) ∪ (convexHull ℝ A + B)))
    (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (hne : a₁ ≠ a₂)
    (hxseg : x ∈ segment ℝ a₁ a₂ + convexHull ℝ B) :
    ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ ≠ b₂ ∧
      gauge K (b₂ - b₁) ≤ 2 * kConvHausdorffDist K B ∧
      x ∈ segment ℝ a₁ a₂ + segment ℝ b₁ b₂ := by
  have hB_ne : B.Nonempty := nonempty_of_one_le_setAffineDim hdimB
  obtain ⟨hne_inter, _, h_between, hdisj⟩ :=
    line_inter_convexHull_translate_eq_and_disjoint hAc hBc hdimA hdimB hx ha₁ ha₂ hne hxseg
  let u : EuclideanSpace ℝ (Fin 2) := a₂ - a₁
  have hu_ne : u ≠ 0 := sub_ne_zero.mpr hne.symm
  let n_vec : EuclideanSpace ℝ (Fin 2) := !₂[-u 1, u 0]
  have hn_ne : n_vec ≠ 0 := by
    intro h0; apply hu_ne; ext i
    have h00 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
    have h01 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h0
    fin_cases i <;> simp [n_vec] at h00 h01 ⊢ <;> linarith
  let f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ n_vec
  have hf_ne : f ≠ 0 := by
    intro hf0
    have hfn : f n_vec = 0 := by rw [hf0]; rfl
    simp only [f, innerSL_apply_apply, real_inner_self_eq_norm_sq] at hfn
    exact hn_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hfn))
  have hfu : f u = 0 := by
    simp only [f, n_vec, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, conj_trivial]
    simp; ring
  let L : Set (EuclideanSpace ℝ (Fin 2)) := {z | ∃ t : ℝ, z = x + t • u}
  have hL_iff : ∀ z : EuclideanSpace ℝ (Fin 2), z ∈ L ↔ f z = f x := fun z ↦ by
    constructor
    · rintro ⟨t, rfl⟩; simp [map_add, map_smul, hfu]
    · intro hfz
      have horth : -u 1 * (z 0 - x 0) + u 0 * (z 1 - x 1) = 0 := by
        have hsub : f (z - x) = 0 := by rw [map_sub, hfz, sub_self]
        simp only [f, n_vec, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
          RCLike.inner_apply, conj_trivial, PiLp.sub_apply] at hsub
        simpa [mul_comm] using hsub
      have hden_pos : 0 < u 0 ^ 2 + u 1 ^ 2 := by
        have hnorm : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
        rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs] at hnorm
      refine ⟨((z 0 - x 0) * u 0 + (z 1 - x 1) * u 1) / (u 0 ^ 2 + u 1 ^ 2), ?_⟩
      ext i; fin_cases i
      · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hden_pos.ne']
        linear_combination -u 1 * horth
      · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hden_pos.ne']
        linear_combination u 0 * horth
  let c : ℝ := f (x - a₁)
  have hHB : ({b | f b = c} ∩ convexHull ℝ B).Nonempty := by
    obtain ⟨y₀, hy₀L, hy₀B⟩ := hne_inter
    obtain ⟨b₀, hb₀_conv, _, ha₁_eq, rfl⟩ := Set.mem_add.mp hy₀B
    rw [Set.mem_singleton_iff.mp ha₁_eq] at hy₀L
    refine ⟨b₀, ?_, hb₀_conv⟩
    have hfy := (hL_iff (b₀ + a₁)).mp hy₀L
    simp only [Set.mem_ofPred_eq, c, map_sub, map_add] at hfy ⊢
    linarith
  obtain ⟨_, _, ⟨b₁, ⟨hb₁B, hb₁_ge⟩, b₂, ⟨hb₂B, hb₂_le⟩, _, hlen⟩, _⟩ :=
    exists_halfspace_min_gauge hK hB_ne hBc f hf_ne c hHB
  have h_not_eq : ∀ b ∈ B, f b ≠ c := fun b hbB hfb ↦ by
    have hmemL : b + a₁ ∈ L := (hL_iff (b + a₁)).mpr (by
      simp only [c, map_sub] at hfb; rw [map_add]; linarith)
    exact Set.disjoint_left.mp hdisj ⟨hmemL, Set.add_mem_add (subset_convexHull ℝ B hbB) rfl⟩
      (Set.add_mem_add hbB (by simp))
  have hb₁_gt : c < f b₁ := lt_of_le_of_ne hb₁_ge (h_not_eq b₁ hb₁B).symm
  have hb₂_lt : f b₂ < c := lt_of_le_of_ne hb₂_le (h_not_eq b₂ hb₂B)
  have hb_ne : b₁ ≠ b₂ := fun h ↦ by rw [h] at hb₁_gt; linarith
  have hden_pos : 0 < f b₁ - f b₂ := sub_pos.mpr (hb₂_lt.trans hb₁_gt)
  let θ : ℝ := (c - f b₂) / (f b₁ - f b₂)
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hb₂_lt.le) hden_pos.le
  have hθ1 : θ ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
  let b_mid : EuclideanSpace ℝ (Fin 2) := θ • b₁ + (1 - θ) • b₂
  have hb_seg : b_mid ∈ segment ℝ b₁ b₂ := ⟨θ, 1 - θ, hθ0, sub_nonneg.mpr hθ1, by ring, rfl⟩
  have hb_conv : b_mid ∈ convexHull ℝ B :=
    (convex_convexHull ℝ B).segment_subset (subset_convexHull ℝ B hb₁B)
      (subset_convexHull ℝ B hb₂B) hb_seg
  have hymem : b_mid + a₁ ∈ L ∩ (convexHull ℝ B + {a₁}) := by
    refine ⟨(hL_iff (b_mid + a₁)).mpr ?_, Set.add_mem_add hb_conv rfl⟩
    simp only [b_mid, θ, c, map_add, map_smul, map_sub, smul_eq_mul]
    field_simp [hden_pos.ne']; ring
  obtain ⟨y', hy', s, hs, hy_eq⟩ := Set.mem_add.mp (h_between (b_mid + a₁) hymem)
  rw [Set.mem_singleton_iff.mp hy'] at hy_eq
  rw [segment_eq_image'] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  refine ⟨b₁, hb₁B, b₂, hb₂B, hb_ne, (hK.gauge_sub_comm b₂ b₁).trans_le hlen, ?_⟩
  refine Set.mem_add.mpr ⟨a₁ + t • (a₂ - a₁), ?_, b_mid, hb_seg, ?_⟩
  · rw [segment_eq_image']; exact ⟨t, ht, rfl⟩
  · rw [← hy_eq]; simp; abel

private lemma exists_parallelogram_of_setAffineDim_left_two_zero_mem
    {K A B : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsSymmetricConvexBody K)
    (hAc : IsCompact A) (hBc : IsCompact B)
    (h0A : (0 : EuclideanSpace ℝ (Fin 2)) ∈ A) (h0B : (0 : EuclideanSpace ℝ (Fin 2)) ∈ B)
    (hdimA : setAffineDim A = 2) (hdimB : 1 ≤ setAffineDim B)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ convexHull ℝ (A + B) \ ((A + convexHull ℝ B) ∪ (convexHull ℝ A + B))) :
    ∃ a₁ ∈ A, ∃ a₂ ∈ A, ∃ b₁ ∈ B, ∃ b₂ ∈ B,
      LinearIndependent ℝ ![a₂ - a₁, b₂ - b₁] ∧
      x ∈ parallelogram (a₁ + b₁) (a₂ - a₁) (b₂ - b₁) ∧
      gauge K (a₂ - a₁) ≤ 2 * kConvHausdorffDist K A ∧
      gauge K (b₂ - b₁) ≤ 2 * kConvHausdorffDist K B := by
  let V : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ A
  let L : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ B
  have h0V : (0 : EuclideanSpace ℝ (Fin 2)) ∈ V := subset_convexHull ℝ A h0A
  have h0L : (0 : EuclideanSpace ℝ (Fin 2)) ∈ L := subset_convexHull ℝ B h0B
  have hV_aff : affineSpan ℝ V = ⊤ := by
    have hdir_top : (affineSpan ℝ V).direction = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_euclideanSpace_fin, ← setAffineDim_def, setAffineDim_convexHull]
      exact hdimA
    rw [eq_top_iff]
    intro y _
    have hy_dir : y -ᵥ (0 : EuclideanSpace ℝ (Fin 2)) ∈ (affineSpan ℝ V).direction := by
      rw [hdir_top]; trivial
    simpa using AffineSubspace.vadd_mem_of_mem_direction hy_dir (subset_affineSpan ℝ V h0V)
  have hsum := (zero_mem_affineSpan_and_add_eq_union_frontier hBc.convexHull
    (convex_convexHull ℝ B) hAc.convexHull (convex_convexHull ℝ A) h0L h0V).2.2
    (by rw [hV_aff]; exact le_top)
  have hx_LV : x ∈ L + V := by
    rw [add_comm L V, ← convexHull_add_eq]; exact hx.1
  rw [hsum] at hx_LV
  rcases hx_LV with hxV | hxfr
  · exfalso
    exact hx.2 (Or.inr (by simpa [add_zero] using Set.add_mem_add hxV h0B))
  obtain ⟨a, ha_fr, b, hb_conv, rfl⟩ := Set.mem_add.mp hxfr
  have ha_notA : a ∉ A := fun haA ↦ hx.2 (Or.inl (Set.add_mem_add haA hb_conv))
  obtain ⟨a₁₀, ha₁₀, a₂₀, ha₂₀, hne_a, ha_seg⟩ :=
    exists_distinct_segment_of_mem_frontier_convexHull_sdiff hAc ha_fr ha_notA
  have hdimA_ge : 1 ≤ setAffineDim A := by omega
  obtain ⟨b₁, hb₁, b₂, hb₂, hne_b, hb_len, hx_seg1⟩ :=
    exists_segment_of_mem_segment_add_convexHull hK hAc hBc hdimA_ge hdimB hx
      ha₁₀ ha₂₀ hne_a (Set.add_mem_add ha_seg hb_conv)
  have hx_swap :
      a + b ∈ convexHull ℝ (B + A) \ ((B + convexHull ℝ A) ∪ (convexHull ℝ B + A)) := by
    refine ⟨by rw [add_comm B A]; exact hx.1, ?_⟩
    rintro (hBA | hBA)
    · exact hx.2 (Or.inr (by rwa [add_comm]))
    · exact hx.2 (Or.inl (by rwa [add_comm]))
  have hx_seg_BA : a + b ∈ segment ℝ b₁ b₂ + convexHull ℝ A := by
    obtain ⟨p, hp, q, hq, hpq⟩ := Set.mem_add.mp hx_seg1
    exact Set.mem_add.mpr ⟨q, hq, p,
      (convex_convexHull ℝ A).segment_subset (subset_convexHull ℝ A ha₁₀)
        (subset_convexHull ℝ A ha₂₀) hp, (add_comm q p).trans hpq⟩
  obtain ⟨a₁, ha₁, a₂, ha₂, _, ha_len, hx_seg2⟩ :=
    exists_segment_of_mem_segment_add_convexHull hK hBc hAc hdimB hdimA_ge hx_swap
      hb₁ hb₂ hne_b hx_seg_BA
  rw [add_comm (segment ℝ b₁ b₂) (segment ℝ a₁ a₂)] at hx_seg2
  obtain ⟨p, hp, q, hq, hpq⟩ := Set.mem_add.mp hx_seg2
  have hx_par : a + b ∈ parallelogram (a₁ + b₁) (a₂ - a₁) (b₂ - b₁) := by
    rw [← segment_add_segment_eq_parallelogram]
    exact hx_seg2
  have hlin : LinearIndependent ℝ ![a₂ - a₁, b₂ - b₁] := by
    by_contra hnot
    have hbad := mem_add_convexHull_or_convexHull_add_of_collinear ha₁ ha₂ hb₁ hb₂ hp hq hnot
    rw [hpq] at hbad
    exact hx.2 hbad
  exact ⟨a₁, ha₁, a₂, ha₂, b₁, hb₁, b₂, hb₂, hlin, hx_par, ha_len, hb_len⟩

private lemma vadd_convexHull_eq {n : ℕ} (t : EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n))) : convexHull ℝ (t +ᵥ S) = t +ᵥ convexHull ℝ S := by
  have heq : ∀ T : Set (EuclideanSpace ℝ (Fin n)),
      t +ᵥ T = (AffineEquiv.vaddConst ℝ t).toAffineMap '' T := fun T ↦ by
    ext y; simp only [Set.mem_vadd_set, Set.mem_image, AffineEquiv.coe_toAffineMap,
      AffineEquiv.vaddConst_apply, vadd_eq_add]
    exact ⟨fun ⟨z, hz, hzy⟩ ↦ ⟨z, hz, (add_comm z t).trans hzy⟩,
      fun ⟨z, hz, hzy⟩ ↦ ⟨z, hz, (add_comm t z).trans hzy⟩⟩
  rw [heq S, heq (convexHull ℝ S), ← AffineMap.image_convexHull]

private lemma exists_parallelogram_of_setAffineDim_left_two
    {K A B : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsSymmetricConvexBody K)
    (hAc : IsCompact A) (hBc : IsCompact B)
    (hdimA : setAffineDim A = 2) (hdimB : 1 ≤ setAffineDim B)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ convexHull ℝ (A + B) \ ((A + convexHull ℝ B) ∪ (convexHull ℝ A + B))) :
    ∃ a₁ ∈ A, ∃ a₂ ∈ A, ∃ b₁ ∈ B, ∃ b₂ ∈ B,
      LinearIndependent ℝ ![a₂ - a₁, b₂ - b₁] ∧
      x ∈ parallelogram (a₁ + b₁) (a₂ - a₁) (b₂ - b₁) ∧
      gauge K (a₂ - a₁) ≤ 2 * kConvHausdorffDist K A ∧
      gauge K (b₂ - b₁) ≤ 2 * kConvHausdorffDist K B := by
  obtain ⟨a₀, ha₀⟩ := nonempty_of_one_le_setAffineDim (show 1 ≤ setAffineDim A by omega)
  obtain ⟨b₀, hb₀⟩ := nonempty_of_one_le_setAffineDim hdimB
  let A' : Set (EuclideanSpace ℝ (Fin 2)) := (-a₀) +ᵥ A
  let B' : Set (EuclideanSpace ℝ (Fin 2)) := (-b₀) +ᵥ B
  have h0A' : (0 : EuclideanSpace ℝ (Fin 2)) ∈ A' := ⟨a₀, ha₀, neg_add_cancel a₀⟩
  have h0B' : (0 : EuclideanSpace ℝ (Fin 2)) ∈ B' := ⟨b₀, hb₀, neg_add_cancel b₀⟩
  have hsum_eq : ∀ S T : Set (EuclideanSpace ℝ (Fin 2)),
      ((-a₀) +ᵥ S) + ((-b₀) +ᵥ T) = (-(a₀ + b₀)) +ᵥ (S + T) := fun S T ↦ by
    ext z; simp only [Set.mem_add, Set.mem_vadd_set, vadd_eq_add]
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨s + t, Set.add_mem_add hs ht, by abel⟩
    · rintro ⟨_, ⟨s, hs, t, ht, rfl⟩, rfl⟩
      exact ⟨-a₀ + s, ⟨s, hs, rfl⟩, -b₀ + t, ⟨t, ht, rfl⟩, by abel⟩
  have hx' : (-(a₀ + b₀)) +ᵥ x ∈
      convexHull ℝ (A' + B') \ ((A' + convexHull ℝ B') ∪ (convexHull ℝ A' + B')) := by
    refine ⟨?_, ?_⟩
    · rw [hsum_eq A B, vadd_convexHull_eq]
      exact Set.vadd_mem_vadd_set hx.1
    · rintro (h1 | h2)
      · dsimp only [A', B'] at h1
        rw [vadd_convexHull_eq (-b₀) B, hsum_eq A (convexHull ℝ B),
          vadd_mem_vadd_set_iff] at h1
        exact hx.2 (Or.inl h1)
      · dsimp only [A', B'] at h2
        rw [vadd_convexHull_eq (-a₀) A, hsum_eq (convexHull ℝ A) B,
          vadd_mem_vadd_set_iff] at h2
        exact hx.2 (Or.inr h2)
  have hA'c : IsCompact A' := (Convex.isTranslateSet_vadd A (-a₀)).isCompact hAc
  have hB'c : IsCompact B' := (Convex.isTranslateSet_vadd B (-b₀)).isCompact hBc
  obtain ⟨a₁', ⟨a₁, ha₁, rfl⟩, a₂', ⟨a₂, ha₂, rfl⟩, b₁', ⟨b₁, hb₁, rfl⟩, b₂', ⟨b₂, hb₂, rfl⟩,
      hlin', hx_par', ha_len', hb_len'⟩ :=
    exists_parallelogram_of_setAffineDim_left_two_zero_mem hK hA'c hB'c h0A' h0B'
      (by rw [setAffineDim_vadd]; exact hdimA) (by rw [setAffineDim_vadd]; exact hdimB) hx'
  simp only [vadd_eq_add] at hlin' hx_par' ha_len' hb_len'
  have hdiff_a : (-a₀ + a₂) - (-a₀ + a₁) = a₂ - a₁ := by abel
  have hdiff_b : (-b₀ + b₂) - (-b₀ + b₁) = b₂ - b₁ := by abel
  rw [hdiff_a, hdiff_b] at hlin' hx_par'
  rw [hdiff_a, kConvHausdorffDist_vadd] at ha_len'
  rw [hdiff_b, kConvHausdorffDist_vadd] at hb_len'
  refine ⟨a₁, ha₁, a₂, ha₂, b₁, hb₁, b₂, hb₂, hlin', ?_, ha_len', hb_len'⟩
  obtain ⟨s, hs, t, ht, hst⟩ := mem_parallelogram_iff.mp hx_par'
  exact mem_parallelogram_iff.mpr ⟨s, hs, t, ht, by
    calc a₁ + b₁ + s • (a₂ - a₁) + t • (b₂ - b₁)
        = (a₀ + b₀) + ((-a₀ + a₁ + (-b₀ + b₁)) + s • (a₂ - a₁) + t • (b₂ - b₁)) := by abel
      _ = (a₀ + b₀) + (-(a₀ + b₀) + x) := by rw [hst]
      _ = x := by abel⟩

/-- Two-dimensional case of `\label{lemma:parallelogram_reduction_K_norm}` (`v2_main.tex`,
`arXiv:2604.20387v2`): characterization of points in $\mathrm{conv}(A + B) \setminus ((A +
\mathrm{conv}(B)) \cup (\mathrm{conv}(A) + B))$ for compact planar sets $A, B \subseteq
\mathbb{R}^2$ when one set has affine dimension $2$ and the other has affine dimension $1$ or
$2$. -/
theorem exists_parallelogram_of_setAffineDim_two
    {K A B : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsSymmetricConvexBody K)
    (hAc : IsCompact A) (hBc : IsCompact B)
    (hdim : (setAffineDim A = 2 ∧ (setAffineDim B = 1 ∨ setAffineDim B = 2)) ∨
      (setAffineDim B = 2 ∧ (setAffineDim A = 1 ∨ setAffineDim A = 2)))
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ convexHull ℝ (A + B) \ ((A + convexHull ℝ B) ∪ (convexHull ℝ A + B))) :
    ∃ a₁ ∈ A, ∃ a₂ ∈ A, ∃ b₁ ∈ B, ∃ b₂ ∈ B,
      LinearIndependent ℝ ![a₂ - a₁, b₂ - b₁] ∧
      x ∈ parallelogram (a₁ + b₁) (a₂ - a₁) (b₂ - b₁) ∧
      gauge K (a₂ - a₁) ≤ 2 * kConvHausdorffDist K A ∧
      gauge K (b₂ - b₁) ≤ 2 * kConvHausdorffDist K B := by
  rcases hdim with ⟨hdimA, hdimB⟩ | ⟨hdimB, hdimA⟩
  · exact exists_parallelogram_of_setAffineDim_left_two hK hAc hBc hdimA (by omega) hx
  · have hx_swap : x ∈ convexHull ℝ (B + A) \ ((B + convexHull ℝ A) ∪ (convexHull ℝ B + A)) := by
      refine ⟨by rw [add_comm B A]; exact hx.1, ?_⟩
      rintro (h1 | h2)
      · exact hx.2 (Or.inr (by rwa [add_comm]))
      · exact hx.2 (Or.inl (by rwa [add_comm]))
    obtain ⟨b₁, hb₁, b₂, hb₂, a₁, ha₁, a₂, ha₂, hlin, hx_par, hb_len, ha_len⟩ :=
      exists_parallelogram_of_setAffineDim_left_two hK hBc hAc hdimB (by omega) hx_swap
    have hlin' : LinearIndependent ℝ ![a₂ - a₁, b₂ - b₁] := by
      have hswap := hlin.comp (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1).injective
      convert hswap using 1
      ext i; fin_cases i <;> rfl
    have hx_par' : x ∈ parallelogram (a₁ + b₁) (a₂ - a₁) (b₂ - b₁) := by
      rw [← segment_add_segment_eq_parallelogram, add_comm]
      rwa [← segment_add_segment_eq_parallelogram] at hx_par
    exact ⟨a₁, ha₁, a₂, ha₂, b₁, hb₁, b₂, hb₂, hlin', hx_par', ha_len, hb_len⟩

/-- Packaged `IsParallelogram` corollary of `exists_parallelogram_of_setAffineDim_two`
(`\label{lemma:parallelogram_reduction_K_norm}`, `v2_main.tex`, `arXiv:2604.20387v2`). -/
theorem exists_isParallelogram_of_setAffineDim_two
    {K A B : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsSymmetricConvexBody K)
    (hAc : IsCompact A) (hBc : IsCompact B)
    (hdim : (setAffineDim A = 2 ∧ (setAffineDim B = 1 ∨ setAffineDim B = 2)) ∨
      (setAffineDim B = 2 ∧ (setAffineDim A = 1 ∨ setAffineDim A = 2)))
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ convexHull ℝ (A + B) \ ((A + convexHull ℝ B) ∪ (convexHull ℝ A + B))) :
    ∃ p₀ u v : EuclideanSpace ℝ (Fin 2),
      IsParallelogram (parallelogram p₀ u v) ∧
      x ∈ parallelogram p₀ u v ∧
      extremePoints ℝ (parallelogram p₀ u v) ⊆ A + B ∧
      gauge K u ≤ 2 * kConvHausdorffDist K A ∧
      gauge K v ≤ 2 * kConvHausdorffDist K B := by
  obtain ⟨a₁, ha₁, a₂, ha₂, b₁, hb₁, b₂, hb₂, hlin, hx_par, ha_len, hb_len⟩ :=
    exists_parallelogram_of_setAffineDim_two hK hAc hBc hdim hx
  exact ⟨a₁ + b₁, a₂ - a₁, b₂ - b₁, isParallelogram_iff.mpr ⟨_, _, _, hlin, rfl⟩, hx_par,
    extremePoints_parallelogram_subset_add ha₁ ha₂ hb₁ hb₂ hlin, ha_len, hb_len⟩

end DimTwoChar

/-! ### 6. Planar parallelogram reduction -/

section PlanarCharacterizationTheorem

/-- Planar $K$-norm parallelogram reduction (`\label{lemma:parallelogram_reduction_K_norm}`,
`v2_main.tex`, `arXiv:2604.20387v2`): for a symmetric convex body $K \subseteq \mathbb{R}^2$ and
nonempty compact sets $A, B \subseteq \mathbb{R}^2$, every point $x \in \mathrm{conv}(A + B)
\setminus ((A + \mathrm{conv}(B)) \cup (\mathrm{conv}(A) + B))$ lies in a non-degenerate
parallelogram spanned by $a_1, a_2 \in A$ and $b_1, b_2 \in B$ with
$\|a_2 - a_1\|_K \le 2 d^{(K)}(A)$ and $\|b_2 - b_1\|_K \le 2 d^{(K)}(B)$. -/
theorem exists_parallelogram_of_mem_convexHull_add_sdiff
    {K A B : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsSymmetricConvexBody K)
    (hA : A.Nonempty) (hAc : IsCompact A) (hB : B.Nonempty) (hBc : IsCompact B)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ convexHull ℝ (A + B) \ ((A + convexHull ℝ B) ∪ (convexHull ℝ A + B))) :
    ∃ a₁ ∈ A, ∃ a₂ ∈ A, ∃ b₁ ∈ B, ∃ b₂ ∈ B,
      LinearIndependent ℝ ![a₂ - a₁, b₂ - b₁] ∧
      x ∈ parallelogram (a₁ + b₁) (a₂ - a₁) (b₂ - b₁) ∧
      gauge K (a₂ - a₁) ≤ 2 * kConvHausdorffDist K A ∧
      gauge K (b₂ - b₁) ≤ 2 * kConvHausdorffDist K B := by
  have hdimA_le : setAffineDim A ≤ 2 := setAffineDim_le A
  have hdimB_le : setAffineDim B ≤ 2 := setAffineDim_le B
  have hdimA_ne0 : setAffineDim A ≠ 0 := by
    intro h0
    obtain ⟨a₀, rfl⟩ := (setAffineDim_eq_zero_iff_singleton hA).mp h0
    have hmem := hx.1
    rw [convexHull_add_eq, convexHull_singleton] at hmem
    exact hx.2 (Or.inl hmem)
  have hdimB_ne0 : setAffineDim B ≠ 0 := by
    intro h0
    obtain ⟨b₀, rfl⟩ := (setAffineDim_eq_zero_iff_singleton hB).mp h0
    have hmem := hx.1
    rw [convexHull_add_eq, convexHull_singleton] at hmem
    exact hx.2 (Or.inr hmem)
  have hcases : (setAffineDim A = 1 ∧ setAffineDim B = 1) ∨
      ((setAffineDim A = 2 ∧ (setAffineDim B = 1 ∨ setAffineDim B = 2)) ∨
        (setAffineDim B = 2 ∧ (setAffineDim A = 1 ∨ setAffineDim A = 2))) := by omega
  rcases hcases with ⟨h1A, h1B⟩ | h2
  · exact exists_parallelogram_of_setAffineDim_eq_one hK hA hAc h1A hB hBc h1B hx
  · exact exists_parallelogram_of_setAffineDim_two hK hAc hBc h2 hx

/-- Packaged `IsParallelogram` formulation of `\label{lemma:parallelogram_reduction_K_norm}`
(`v2_main.tex`, `arXiv:2604.20387v2`): every point of $\mathrm{conv}(A + B) \setminus
((A + \mathrm{conv}(B)) \cup (\mathrm{conv}(A) + B))$ lies in a non-degenerate parallelogram
whose vertex set (`extremePoints`) lies in $A + B$ and whose sides have $K$-length at most
$2 d^{(K)}(A)$ and $2 d^{(K)}(B)$. -/
theorem exists_isParallelogram_of_mem_convexHull_add_sdiff
    {K A B : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsSymmetricConvexBody K)
    (hA : A.Nonempty) (hAc : IsCompact A) (hB : B.Nonempty) (hBc : IsCompact B)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ convexHull ℝ (A + B) \ ((A + convexHull ℝ B) ∪ (convexHull ℝ A + B))) :
    ∃ p₀ u v : EuclideanSpace ℝ (Fin 2),
      IsParallelogram (parallelogram p₀ u v) ∧
      x ∈ parallelogram p₀ u v ∧
      extremePoints ℝ (parallelogram p₀ u v) ⊆ A + B ∧
      gauge K u ≤ 2 * kConvHausdorffDist K A ∧
      gauge K v ≤ 2 * kConvHausdorffDist K B := by
  obtain ⟨a₁, ha₁, a₂, ha₂, b₁, hb₁, b₂, hb₂, hlin, hx_par, ha_len, hb_len⟩ :=
    exists_parallelogram_of_mem_convexHull_add_sdiff hK hA hAc hB hBc hx
  exact ⟨a₁ + b₁, a₂ - a₁, b₂ - b₁, isParallelogram_iff.mpr ⟨_, _, _, hlin, rfl⟩, hx_par,
    extremePoints_parallelogram_subset_add ha₁ ha₂ hb₁ hb₂ hlin, ha_len, hb_len⟩

private lemma affineSpan_segment_direction_le {n : ℕ}
    (u v : EuclideanSpace ℝ (Fin n)) :
    (affineSpan ℝ (segment ℝ u v)).direction ≤ Submodule.span ℝ {v - u} := by
  rw [direction_affineSpan, vectorSpan_def]
  refine Submodule.span_le.mpr ?_
  rintro w ⟨p, hp, q, hq, rfl⟩
  rw [segment_eq_image'] at hp hq
  obtain ⟨s, _, rfl⟩ := hp
  obtain ⟨t, _, rfl⟩ := hq
  have hsub : (u + s • (v - u)) -ᵥ (u + t • (v - u)) = (s - t) • (v - u) := by
    rw [vsub_eq_sub, sub_smul]; abel
  dsimp only
  rw [hsub]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

private lemma not_areParallelSets_segment_of_linearIndependent {n : ℕ}
    {a₁ a₂ b₁ b₂ : EuclideanSpace ℝ (Fin n)}
    (hlin : LinearIndependent ℝ ![a₂ - a₁, b₂ - b₁]) :
    ¬ AreParallelSets (segment ℝ a₁ a₂) (segment ℝ b₁ b₂) := by
  have hlin' := Fintype.linearIndependent_iff.mp hlin
  rw [areParallelSets_iff]
  rintro (hle | hle)
  · have hmem_a : a₂ - a₁ ∈ (affineSpan ℝ (segment ℝ a₁ a₂)).direction := by
      rw [direction_affineSpan]
      simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ
        (right_mem_segment ℝ a₁ a₂) (left_mem_segment ℝ a₁ a₂)
    have hmem_span : a₂ - a₁ ∈ Submodule.span ℝ {b₂ - b₁} :=
      affineSpan_segment_direction_le b₁ b₂ (hle hmem_a)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem_span
    have h0 : (1 : ℝ) • (a₂ - a₁) + (-c) • (b₂ - b₁) = 0 := by
      rw [one_smul, neg_smul, hc, add_neg_cancel]
    have h1 := hlin' ![1, -c] (by simpa [Fin.sum_univ_two] using h0) 0
    simp at h1
  · have hmem_b : b₂ - b₁ ∈ (affineSpan ℝ (segment ℝ b₁ b₂)).direction := by
      rw [direction_affineSpan]
      simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ
        (right_mem_segment ℝ b₁ b₂) (left_mem_segment ℝ b₁ b₂)
    have hmem_span : b₂ - b₁ ∈ Submodule.span ℝ {a₂ - a₁} :=
      affineSpan_segment_direction_le a₁ a₂ (hle hmem_b)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem_span
    have h0 : (-c) • (a₂ - a₁) + (1 : ℝ) • (b₂ - b₁) = 0 := by
      rw [one_smul, neg_smul, hc, neg_add_cancel]
    have h1 := hlin' ![-c, 1] (by simpa [Fin.sum_univ_two] using h0) 1
    simp at h1

/-- Parallelogram reduction (`\label{lemma:parallelogram_reduction_K_norm}`, `v2_main.tex`,
`arXiv:2604.20387v2`): for an origin-symmetric convex body $K \subseteq \mathbb{R}^2$, nonempty
compact sets $A, B \subseteq \mathbb{R}^2$, and
$x \in \mathrm{conv}(A + B) \setminus ((\mathrm{conv}(A) + B) \cup (A + \mathrm{conv}(B)))$,
there exist distinct $a_1, a_2 \in A$ and distinct $b_1, b_2 \in B$ with
$\|a_1 - a_2\|_K \le 2 d^{(K)}(A)$, $\|b_1 - b_2\|_K \le 2 d^{(K)}(B)$,
$x \in [a_1, a_2] + [b_1, b_2]$, and $[a_1, a_2]$ not parallel to $[b_1, b_2]$. -/
theorem parallelogram_reduction_K_norm
    {K A B : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsSymmetricConvexBody K)
    (hA : A.Nonempty) (hAc : IsCompact A) (hB : B.Nonempty) (hBc : IsCompact B)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ convexHull ℝ (A + B) \ ((convexHull ℝ A + B) ∪ (A + convexHull ℝ B))) :
    ∃ a₁ ∈ A, ∃ a₂ ∈ A, ∃ b₁ ∈ B, ∃ b₂ ∈ B,
      a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧
      gauge K (a₁ - a₂) ≤ 2 * kConvHausdorffDist K A ∧
      gauge K (b₁ - b₂) ≤ 2 * kConvHausdorffDist K B ∧
      x ∈ segment ℝ a₁ a₂ + segment ℝ b₁ b₂ ∧
      ¬ AreParallelSets (segment ℝ a₁ a₂) (segment ℝ b₁ b₂) := by
  have hx' : x ∈ convexHull ℝ (A + B) \ ((A + convexHull ℝ B) ∪ (convexHull ℝ A + B)) :=
    ⟨hx.1, by simpa [Set.union_comm] using hx.2⟩
  obtain ⟨a₁, ha₁, a₂, ha₂, b₁, hb₁, b₂, hb₂, hlin, hx_par, ha_len, hb_len⟩ :=
    exists_parallelogram_of_mem_convexHull_add_sdiff hK hA hAc hB hBc hx'
  have ha_ne : a₁ ≠ a₂ := fun h ↦ hlin.ne_zero 0 (by simp [h])
  have hb_ne : b₁ ≠ b₂ := fun h ↦ hlin.ne_zero 1 (by simp [h])
  refine ⟨a₁, ha₁, a₂, ha₂, b₁, hb₁, b₂, hb₂, ha_ne, hb_ne, ?_, ?_, ?_,
    not_areParallelSets_segment_of_linearIndependent hlin⟩
  · rwa [hK.gauge_sub_comm a₁ a₂]
  · rwa [hK.gauge_sub_comm b₁ b₂]
  · rwa [segment_add_segment_eq_parallelogram]

/-- Non-vacuity witness for `parallelogram_reduction_K_norm` using the Euclidean unit disk
$K = B_2^2$, $A = \{(0, 0), (2, 0)\}$, $B = \{(0, 0), (0, 2)\}$, and $x = (1, 1)$. -/
theorem parallelogram_reduction_K_norm_nonvacuous :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := lpUnitBall 2 2
    let A : Set (EuclideanSpace ℝ (Fin 2)) := {!₂[(0 : ℝ), 0], !₂[2, 0]}
    let B : Set (EuclideanSpace ℝ (Fin 2)) := {!₂[(0 : ℝ), 0], !₂[0, 2]}
    let x : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 1]
    IsSymmetricConvexBody K ∧ A.Nonempty ∧ IsCompact A ∧ B.Nonempty ∧ IsCompact B ∧
      x ∈ convexHull ℝ (A + B) \ ((convexHull ℝ A + B) ∪ (A + convexHull ℝ B)) := by
  intro K A B x
  refine ⟨isSymmetricConvexBody_lpUnitBall (n := 2) (by norm_num),
    ⟨!₂[(0 : ℝ), 0], by simp [A]⟩, isCompact_singleton.insert _,
    ⟨!₂[(0 : ℝ), 0], by simp [B]⟩, isCompact_singleton.insert _, ?_, ?_⟩
  · have h00 : !₂[(0 : ℝ), 0] ∈ A + B :=
      ⟨!₂[(0 : ℝ), 0], by simp [A], !₂[(0 : ℝ), 0], by simp [B], by simp⟩
    have h22 : !₂[(2 : ℝ), 2] ∈ A + B :=
      ⟨!₂[(2 : ℝ), 0], by simp [A], !₂[(0 : ℝ), 2], by simp [B],
        by ext i; fin_cases i <;> simp⟩
    have hmid : midpoint ℝ !₂[(0 : ℝ), 0] !₂[(2 : ℝ), 2] = x := by
      ext i; fin_cases i <;> simp [x, midpoint_eq_smul_add]
    rw [← hmid]
    exact segment_subset_convexHull h00 h22 (midpoint_mem_segment _ _)
  · rintro (hAB | hAB)
    · obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp hAB
      have ha_sub : convexHull ℝ A ⊆ {y : EuclideanSpace ℝ (Fin 2) | y 1 = 0} := by
        refine convexHull_min ?_ ?_
        · rintro z (rfl | h)
          · simp
          · rw [Set.mem_singleton_iff.mp h]; simp
        · intro u hu v hv c d _ _ _
          simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu hv ⊢
          rw [hu, hv, mul_zero, mul_zero, add_zero]
      have ha1 : a 1 = 0 := ha_sub ha
      have h1 : x 1 = b 1 := by
        have hcomp := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hab
        simp only [PiLp.add_apply, ha1, zero_add] at hcomp
        exact hcomp.symm
      rcases hb with rfl | hb
      · simp [x] at h1
      · rw [Set.mem_singleton_iff.mp hb] at h1
        simp [x] at h1
    · obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp hAB
      have hb_sub : convexHull ℝ B ⊆ {y : EuclideanSpace ℝ (Fin 2) | y 0 = 0} := by
        refine convexHull_min ?_ ?_
        · rintro z (rfl | h)
          · simp
          · rw [Set.mem_singleton_iff.mp h]; simp
        · intro u hu v hv c d _ _ _
          simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu hv ⊢
          rw [hu, hv, mul_zero, mul_zero, add_zero]
      have hb0 : b 0 = 0 := hb_sub hb
      have h0 : x 0 = a 0 := by
        have hcomp := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hab
        simp only [PiLp.add_apply, hb0, add_zero] at hcomp
        exact hcomp.symm
      rcases ha with rfl | ha
      · simp [x] at h0
      · rw [Set.mem_singleton_iff.mp ha] at h0
        simp [x] at h0

end PlanarCharacterizationTheorem

end Papers.arxiv_2604_20387
