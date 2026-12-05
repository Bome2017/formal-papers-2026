module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ng Ze-An (Ze-An Ng), "A universal support theorem for 1-Wasserstein optimal transport",
arXiv:2606.15249 (2026-06-16), https://arxiv.org/abs/2606.15249. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2606_15249.Preliminaries

/-!
# Stretch Rays, Hyperplane Slices, and Lipschitz Direction Fields

This module formalizes Definition 3 and the stretch-ray chart machinery from Section 3 of Ng Ze-An's
*A universal support theorem for 1-Wasserstein optimal transport* (`arXiv:2606.15249`):

1. **Stretch rays and oriented stretch rays**: `MeasureTheory.IsStretchRay` and
   `MeasureTheory.IsOrientedStretchRay`, together with symmetry, nonzero scaling invariance,
   subsegment restriction, and the orientation dichotomy
   `MeasureTheory.isStretchRay_iff_isOrientedStretchRay_or_swap`.
2. **Stretch ray decomposition**: `MeasureTheory.stretchSet_eq_diagonal_union_iUnion_stretchRay`,
   decomposing `MeasureTheory.stretchSet f` into the diagonal and the union of `segment ℝ a b ×ˢ
   segment ℝ a b` over all stretch rays `[a, b]`.
3. **Countable dense hyperplanes and slice sets**:
   `MeasureTheory.exists_countable_dense_unit_normals`,
   `MeasureTheory.denseRange_starProjection_orthogonal_span`, `MeasureTheory.shiftedHyperplane`,
   `MeasureTheory.gammaSlice`, and `MeasureTheory.gammaDirSet`.
4. **Unique direction field and chart covering**: `MeasureTheory.existsUnique_stretchDir`,
   `MeasureTheory.stretchDir`, `MeasureTheory.exists_gammaDirSet_inter_segment_nonempty`,
   `MeasureTheory.stretchChart`, and `MeasureTheory.segment_prod_subset_iUnion_stretchChart`.
5. **Global Lipschitz bound for the direction field**:
   `MeasureTheory.lipschitzOnWith_stretchDir` and
   `MeasureTheory.lipschitzOnWith_stretchDir_of_lipschitzSeminorm_pos`, proving that
   `MeasureTheory.stretchDir f m` is globally `m`-Lipschitz on `MeasureTheory.gammaDirSet f ν q m`.

## Main declarations

- `MeasureTheory.IsStretchRay`, `MeasureTheory.isStretchRay_def`,
  `MeasureTheory.isStretchRay_iff`, `MeasureTheory.isStretchRay_iff_segment_prod_subset`,
  `MeasureTheory.isStretchRay_symm`, `MeasureTheory.isStretchRay_comm`,
  `MeasureTheory.isStretchRay_smul`, `MeasureTheory.isStretchRay_neg`: stretch rays and their API.
- `MeasureTheory.IsOrientedStretchRay`, `MeasureTheory.isOrientedStretchRay_def`,
  `MeasureTheory.isOrientedStretchRay_iff`, `MeasureTheory.isOrientedStretchRay_subsegment`,
  `MeasureTheory.isOrientedStretchRay_smul_pos`, `MeasureTheory.IsOrientedStretchRay.isStretchRay`,
  `MeasureTheory.isStretchRay_iff_isOrientedStretchRay_or_swap`: oriented stretch rays and the
  orientation characterization.
- `MeasureTheory.stretchSet_eq_diagonal_union_iUnion_stretchRay`: stretch ray decomposition of the
  stretch set.
- `MeasureTheory.exists_countable_dense_unit_normals`,
  `MeasureTheory.starProjection_orthogonal_span_mem_projectionGrassmannian`,
  `MeasureTheory.denseRange_starProjection_orthogonal_span`: countable dense family of unit
  normals and orthogonal hyperplane projections in `MeasureTheory.projectionGrassmannian`.
- `MeasureTheory.shiftedHyperplane`, `MeasureTheory.shiftedHyperplane_def`,
  `MeasureTheory.mem_shiftedHyperplane_iff`, `MeasureTheory.shiftedHyperplane_eq_vadd_orthogonal`,
  `MeasureTheory.gammaSlice`, `MeasureTheory.gammaSlice_def`, `MeasureTheory.mem_gammaSlice_iff`,
  `MeasureTheory.gammaDirSet`, `MeasureTheory.gammaDirSet_def`, `MeasureTheory.mem_gammaDirSet_iff`,
  `MeasureTheory.gammaDirSet_zero`: affine hyperplane slices and directional slice sets.
- `MeasureTheory.existsUnique_stretchDir`,
  `MeasureTheory.existsUnique_stretchDir_of_lipschitzSeminorm_eq_one`,
  `MeasureTheory.stretchDir`, `MeasureTheory.stretchDir_mem_sphere`,
  `MeasureTheory.norm_stretchDir`, `MeasureTheory.isOrientedStretchRay_stretchDir`,
  `MeasureTheory.stretchDir_eq`, `MeasureTheory.stretchDir_eq_zero_of_not_exists`,
  `MeasureTheory.stretchDir_smul_pos`: uniqueness and selection of the stretch direction.
- `MeasureTheory.exists_gammaDirSet_inter_segment_nonempty`: nonempty slice intersection along any
  stretch ray.
- `MeasureTheory.stretchChart`, `MeasureTheory.stretchChart_def`,
  `MeasureTheory.stretchChart_apply`,
  `MeasureTheory.stretchDir_eq_of_isOrientedStretchRay`,
  `MeasureTheory.segment_prod_subset_iUnion_stretchChart`,
  `MeasureTheory.subset_iUnion_stretchChart_of_isStretchRay`: chart parameterization covering every
  stretch ray squared.
- `MeasureTheory.lipschitzOnWith_stretchDir`,
  `MeasureTheory.lipschitzOnWith_stretchDir_of_lipschitzSeminorm_pos`: global `m`-Lipschitz
  regularity of the stretch direction on `MeasureTheory.gammaDirSet`.

## Source correspondence

- `main.tex`:
  - Section 3, Definition 3 (`lines 104–113`, stretch ray and oriented stretch ray):
    `MeasureTheory.IsStretchRay`, `MeasureTheory.IsOrientedStretchRay`.
  - Section 3, Lemma `\label{stretch ray decomposition}` (`lines 122–124`, proof `lines 182–189`):
    `MeasureTheory.stretchSet_eq_diagonal_union_iUnion_stretchRay`.
  - Section 3, hyperplane and slice definitions (`lines 128–136`):
    `MeasureTheory.exists_countable_dense_unit_normals`,
    `MeasureTheory.denseRange_starProjection_orthogonal_span`, `MeasureTheory.shiftedHyperplane`,
    `MeasureTheory.gammaSlice`, `MeasureTheory.gammaDirSet`.
  - Section 3, Lemma `\label{unique direction}` (`line 139`, proof `lines 191–197`):
    `MeasureTheory.existsUnique_stretchDir`, `MeasureTheory.stretchDir`.
  - Section 3, Lemma `\label{nonempty intersection}` (`lines 141–142`, proof `lines 199–206`):
    `MeasureTheory.exists_gammaDirSet_inter_segment_nonempty`.
  - Section 3, Lemma `\label{contains every stretch}` (`lines 144–149`, proof `lines 208–210`):
    `MeasureTheory.stretchChart`, `MeasureTheory.segment_prod_subset_iUnion_stretchChart`.
  - Section 3, Lemma `\label{lipschitz angle}` (`lines 157–158`, proof `lines 212–251`):
    `MeasureTheory.lipschitzOnWith_stretchDir`,
    `MeasureTheory.lipschitzOnWith_stretchDir_of_lipschitzSeminorm_pos`.

-/

@[expose] public section

open MeasureTheory Set Metric Module Topology
open scoped NNReal InnerProductSpace Pointwise

namespace Papers.arxiv_2606_15249

section StretchRays

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma mem_segment_iff_exists_lineMap {a b x : E} :
    x ∈ segment ℝ a b ↔ ∃ t ∈ Icc (0 : ℝ) 1, (1 - t) • a + t • b = x := by
  rw [mem_segment_iff_exists_Icc]
  refine ⟨fun ⟨t, ht, htx⟩ ↦ ⟨1 - t, ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩, ?_⟩,
    fun ⟨t, ht, htx⟩ ↦ ⟨1 - t, ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩, ?_⟩⟩
  · simpa [sub_sub_cancel] using htx
  · simpa [sub_sub_cancel] using htx

private lemma lineMap_sub_lineMap (a b : E) (s t : ℝ) :
    ((1 - t) • a + t • b) - ((1 - s) • a + s • b) = (t - s) • (b - a) := by
  module

private lemma dist_lineMap_lineMap {a b : E} {s t : ℝ} (hst : s ≤ t) :
    dist ((1 - t) • a + t • b) ((1 - s) • a + s • b) = (t - s) * dist b a := by
  rw [dist_eq_norm, lineMap_sub_lineMap, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hst), dist_eq_norm]

private lemma lineMap_comp (a b : E) (α β t : ℝ) :
    (1 - t) • ((1 - α) • a + α • b) + t • ((1 - β) • a + β • b) =
      (1 - (α + t * (β - α))) • a + (α + t * (β - α)) • b := by
  have ha : (1 - t) * (1 - α) + t * (1 - β) = 1 - (α + t * (β - α)) := by ring
  have hb : (1 - t) * α + t * β = α + t * (β - α) := by ring
  rw [← ha, ← hb, add_smul, add_smul, smul_add, smul_add,
    smul_smul, smul_smul, smul_smul, smul_smul]
  module

/-- A *stretch ray* of `u : E → ℝ` is a non-degenerate closed segment `[a, b]` on every pair of
points of which `|u s - u t| = Metric.lipschitzSeminorm u * dist s t`. -/
def IsStretchRay (u : E → ℝ) (a b : E) : Prop :=
  a ≠ b ∧ ∀ s ∈ segment ℝ a b, ∀ t ∈ segment ℝ a b,
    |u s - u t| = lipschitzSeminorm u * dist s t

/-- Explicit equational unfolding of `MeasureTheory.IsStretchRay`. -/
theorem isStretchRay_def (u : E → ℝ) (a b : E) :
    IsStretchRay u a b =
      (a ≠ b ∧ ∀ s ∈ segment ℝ a b, ∀ t ∈ segment ℝ a b,
        |u s - u t| = lipschitzSeminorm u * dist s t) :=
  rfl

/-- Characterization of `MeasureTheory.IsStretchRay`. -/
@[simp, grind =]
theorem isStretchRay_iff {u : E → ℝ} {a b : E} :
    IsStretchRay u a b ↔
      a ≠ b ∧ ∀ s ∈ segment ℝ a b, ∀ t ∈ segment ℝ a b,
        |u s - u t| = lipschitzSeminorm u * dist s t :=
  Iff.rfl

/-- Characterization of `MeasureTheory.IsStretchRay` via product inclusion in
`MeasureTheory.stretchSet u`. -/
theorem isStretchRay_iff_segment_prod_subset {u : E → ℝ} {a b : E} :
    IsStretchRay u a b ↔ a ≠ b ∧ segment ℝ a b ×ˢ segment ℝ a b ⊆ stretchSet u := by
  simp only [isStretchRay_iff, prod_subset_iff, mem_stretchSet_iff]

/-- Every pair `(s, t)` on a stretch ray `[a, b]` belongs to `MeasureTheory.stretchSet u`. -/
theorem IsStretchRay.segment_prod_subset {u : E → ℝ} {a b : E} (h : IsStretchRay u a b) :
    segment ℝ a b ×ˢ segment ℝ a b ⊆ stretchSet u :=
  (isStretchRay_iff_segment_prod_subset.mp h).2

/-- Every point on a stretch ray belongs to `MeasureTheory.stretchProj u`. -/
theorem IsStretchRay.mem_stretchProj {u : E → ℝ} {a b x : E} (h : IsStretchRay u a b)
    (hx : x ∈ segment ℝ a b) : x ∈ stretchProj u := by
  rw [mem_stretchProj_iff_exists_ne]
  by_cases hxa : x = a
  · refine ⟨b, ?_, fun hxb ↦ h.1 (hxa.symm.trans hxb)⟩
    exact h.segment_prod_subset ⟨hx, right_mem_segment ℝ a b⟩
  · refine ⟨a, ?_, hxa⟩
    exact h.segment_prod_subset ⟨hx, left_mem_segment ℝ a b⟩

/-- Symmetry of `MeasureTheory.IsStretchRay` in its endpoints. -/
theorem isStretchRay_symm {u : E → ℝ} {a b : E} (h : IsStretchRay u a b) :
    IsStretchRay u b a := by
  rw [isStretchRay_iff, segment_symm]
  exact ⟨h.1.symm, h.2⟩

/-- Endpoint commutativity for `MeasureTheory.IsStretchRay`. -/
theorem isStretchRay_comm {u : E → ℝ} {a b : E} :
    IsStretchRay u a b ↔ IsStretchRay u b a :=
  ⟨isStretchRay_symm, isStretchRay_symm⟩

/-- Nonzero scalar multiplication preserves `MeasureTheory.IsStretchRay`. -/
theorem isStretchRay_smul {c : ℝ} (hc : c ≠ 0) (u : E → ℝ) (a b : E) :
    IsStretchRay (c • u) a b ↔ IsStretchRay u a b := by
  simp only [isStretchRay_iff_segment_prod_subset, stretchSet_smul hc]

/-- Negation preserves `MeasureTheory.IsStretchRay`. -/
theorem isStretchRay_neg (u : E → ℝ) (a b : E) :
    IsStretchRay (-u) a b ↔ IsStretchRay u a b := by
  simpa only [neg_one_smul] using isStretchRay_smul (by norm_num : (-1 : ℝ) ≠ 0) u a b

/-- An *oriented stretch ray* of `u : E → ℝ` is an ordered pair `(a, b)` with `a ≠ b` such that
`u ((1 - t) • a + t • b) - u ((1 - s) • a + s • b)` equals
`Metric.lipschitzSeminorm u * (t - s) * dist b a` for all `0 ≤ s < t ≤ 1`. -/
def IsOrientedStretchRay (u : E → ℝ) (a b : E) : Prop :=
  a ≠ b ∧ ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 →
    u ((1 - t) • a + t • b) - u ((1 - s) • a + s • b) =
      lipschitzSeminorm u * (t - s) * dist b a

/-- Explicit equational unfolding of `MeasureTheory.IsOrientedStretchRay`. -/
theorem isOrientedStretchRay_def (u : E → ℝ) (a b : E) :
    IsOrientedStretchRay u a b =
      (a ≠ b ∧ ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 →
        u ((1 - t) • a + t • b) - u ((1 - s) • a + s • b) =
          lipschitzSeminorm u * (t - s) * dist b a) :=
  rfl

/-- Characterization of `MeasureTheory.IsOrientedStretchRay`. -/
@[simp, grind =]
theorem isOrientedStretchRay_iff {u : E → ℝ} {a b : E} :
    IsOrientedStretchRay u a b ↔
      a ≠ b ∧ ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 →
        u ((1 - t) • a + t • b) - u ((1 - s) • a + s • b) =
          lipschitzSeminorm u * (t - s) * dist b a :=
  Iff.rfl

/-- Restricting an oriented stretch ray to a non-degenerate ordered subsegment preserves
`MeasureTheory.IsOrientedStretchRay`. -/
theorem isOrientedStretchRay_subsegment {u : E → ℝ} {a b : E}
    (h : IsOrientedStretchRay u a b) {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ 1) :
    IsOrientedStretchRay u ((1 - α) • a + α • b) ((1 - β) • a + β • b) := by
  refine ⟨?_, fun s t hs hst ht ↦ ?_⟩
  · intro heq
    have hdiff : ((1 - β) • a + β • b) - ((1 - α) • a + α • b) = 0 := by rw [heq, sub_self]
    rw [lineMap_sub_lineMap, smul_eq_zero] at hdiff
    rcases hdiff with h0 | hba
    · linarith
    · exact h.1 (sub_eq_zero.mp hba).symm
  · have hdist :
        dist ((1 - β) • a + β • b) ((1 - α) • a + α • b) = (β - α) * dist b a :=
      dist_lineMap_lineMap hαβ.le
    rw [lineMap_comp, lineMap_comp, hdist]
    have h1 := h.2 (α + s * (β - α)) (α + t * (β - α))
      (add_nonneg hα (mul_nonneg hs (sub_nonneg.mpr hαβ.le)))
      (by nlinarith)
      (by nlinarith)
    calc u ((1 - (α + t * (β - α))) • a + (α + t * (β - α)) • b) -
          u ((1 - (α + s * (β - α))) • a + (α + s * (β - α)) • b)
      _ = lipschitzSeminorm u * (α + t * (β - α) - (α + s * (β - α))) * dist b a := h1
      _ = lipschitzSeminorm u * (t - s) * ((β - α) * dist b a) := by ring

/-- Strictly positive scalar multiplication preserves `MeasureTheory.IsOrientedStretchRay`. -/
theorem isOrientedStretchRay_smul_pos {c : ℝ} (hc : 0 < c) (u : E → ℝ) (a b : E) :
    IsOrientedStretchRay (c • u) a b ↔ IsOrientedStretchRay u a b := by
  simp only [isOrientedStretchRay_iff, Pi.smul_apply, smul_eq_mul, lipschitzSeminorm_smul,
    abs_of_pos hc]
  refine and_congr_right fun _ ↦ forall₅_congr fun s t _ _ _ ↦ ?_
  have hrew : c * u ((1 - t) • a + t • b) - c * u ((1 - s) • a + s • b) =
      c * (u ((1 - t) • a + t • b) - u ((1 - s) • a + s • b)) := by ring
  have hmul : c * lipschitzSeminorm u * (t - s) * dist b a =
      c * (lipschitzSeminorm u * (t - s) * dist b a) := by ring
  rw [hrew, hmul, mul_right_inj' hc.ne']

/-- Every oriented stretch ray is a stretch ray. -/
theorem IsOrientedStretchRay.isStretchRay {u : E → ℝ} {a b : E}
    (h : IsOrientedStretchRay u a b) : IsStretchRay u a b := by
  refine ⟨h.1, fun x hx y hy ↦ ?_⟩
  obtain ⟨s, hs, rfl⟩ := mem_segment_iff_exists_lineMap.mp hx
  obtain ⟨t, ht, rfl⟩ := mem_segment_iff_exists_lineMap.mp hy
  rcases lt_trichotomy s t with hst | rfl | hts
  · have heq := h.2 s t hs.1 hst ht.2
    rw [dist_comm, dist_lineMap_lineMap hst.le, abs_sub_comm, heq, mul_assoc,
      abs_of_nonneg (mul_nonneg (lipschitzSeminorm_nonneg u)
        (mul_nonneg (sub_nonneg.mpr hst.le) dist_nonneg))]
  · simp
  · have heq := h.2 t s ht.1 hts hs.2
    rw [dist_lineMap_lineMap hts.le, heq, mul_assoc,
      abs_of_nonneg (mul_nonneg (lipschitzSeminorm_nonneg u)
        (mul_nonneg (sub_nonneg.mpr hts.le) dist_nonneg))]

private lemma isOrientedStretchRay_of_isStretchRay_of_le {u : E → ℝ} {a b : E}
    (h : IsStretchRay u a b) (hle : u a ≤ u b) : IsOrientedStretchRay u a b := by
  refine ⟨h.1, fun s t hs hst ht ↦ ?_⟩
  let x := (1 - s) • a + s • b
  let y := (1 - t) • a + t • b
  have ha : a ∈ segment ℝ a b := left_mem_segment ℝ a b
  have hb : b ∈ segment ℝ a b := right_mem_segment ℝ a b
  have hx : x ∈ segment ℝ a b := mem_segment_iff_exists_lineMap.mpr ⟨s, ⟨hs, hst.le.trans ht⟩, rfl⟩
  have hy : y ∈ segment ℝ a b := mem_segment_iff_exists_lineMap.mpr ⟨t, ⟨hs.trans hst.le, ht⟩, rfl⟩
  have hba : |u b - u a| = lipschitzSeminorm u * dist b a := h.2 b hb a ha
  rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hba
  have hxa : |u x - u a| = s * (lipschitzSeminorm u * dist b a) := by
    have hxa0 := h.2 x hx a ha
    have hdx : dist x a = s * dist b a := by
      simpa [x] using dist_lineMap_lineMap (a := a) (b := b) hs
    rw [hxa0, hdx]; ring
  have hyx : |u y - u x| = (t - s) * (lipschitzSeminorm u * dist b a) := by
    have hyx0 := h.2 y hy x hx
    have hdy : dist y x = (t - s) * dist b a := dist_lineMap_lineMap hst.le
    rw [hyx0, hdy]; ring
  have hby : |u b - u y| = (1 - t) * (lipschitzSeminorm u * dist b a) := by
    have hby0 := h.2 b hb y hy
    have hdb : dist b y = (1 - t) * dist b a := by
      simpa [y] using dist_lineMap_lineMap (a := a) (b := b) ht
    rw [hby0, hdb]; ring
  have hle1 : u x - u a ≤ |u x - u a| := le_abs_self _
  have hle2 : u y - u x ≤ |u y - u x| := le_abs_self _
  have hle3 : u b - u y ≤ |u b - u y| := le_abs_self _
  have hsum : (u x - u a) + (u y - u x) + (u b - u y) =
      |u x - u a| + |u y - u x| + |u b - u y| := by
    rw [hxa, hyx, hby]
    linarith
  have heq : u y - u x = |u y - u x| := by linarith
  rw [heq, hyx]
  ring

/-- A non-degenerate segment `[a, b]` is a stretch ray of `u` if and only if either `(a, b)` or
`(b, a)` is an oriented stretch ray of `u`. -/
theorem isStretchRay_iff_isOrientedStretchRay_or_swap {u : E → ℝ} {a b : E} :
    IsStretchRay u a b ↔ IsOrientedStretchRay u a b ∨ IsOrientedStretchRay u b a := by
  constructor
  · intro h
    rcases le_total (u a) (u b) with hle | hle
    · exact Or.inl (isOrientedStretchRay_of_isStretchRay_of_le h hle)
    · exact Or.inr (isOrientedStretchRay_of_isStretchRay_of_le (isStretchRay_symm h) hle)
  · rintro (h | h)
    · exact h.isStretchRay
    · exact isStretchRay_symm h.isStretchRay

/-- Helper for midpoint-centered oriented stretch rays: upper sub-step evaluation (`0 < r ≤ R`). -/
theorem IsOrientedStretchRay.apply_add_sub_self_of_le {u : E → ℝ} {x e : E} {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (he : ‖e‖ = 1)
    (h : IsOrientedStretchRay u (x - R • e) (x + R • e)) :
    u (x + r • e) - u x = lipschitzSeminorm u * r := by
  have hR : 0 < R := hr.trans_le hrR
  let β : ℝ := 1 / 2 + r / (2 * R)
  have hβ1 : β ≤ 1 := by
    have : r / (2 * R) ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    dsimp only [β]; linarith
  have hβ_gt : 1 / 2 < β := by
    have : 0 < r / (2 * R) := div_pos hr (by positivity)
    dsimp only [β]; linarith
  have hstep := h.2 (1 / 2) β (by norm_num) hβ_gt hβ1
  have hmid : (1 - (1 / 2 : ℝ)) • (x - R • e) + (1 / 2 : ℝ) • (x + R • e) = x := by module
  have hright : (1 - β) • (x - R • e) + β • (x + R • e) = x + r • e := by
    have hsm : (2 * β - 1) • (R • e) = r • e := by
      rw [smul_smul]; congr 1; dsimp only [β]; field_simp [hR.ne']; ring
    rw [← hsm]; module
  have hdist : dist (x + R • e) (x - R • e) = 2 * R := by
    rw [dist_eq_norm, show (x + R • e) - (x - R • e) = (2 * R) • e by module, norm_smul, he,
      mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hmid, hright, hdist] at hstep
  have hprod : (β - 1 / 2) * (2 * R) = r := by
    dsimp only [β]; field_simp [hR.ne']; ring
  rw [hstep, mul_assoc, hprod]

/-- Helper for midpoint-centered oriented stretch rays: lower sub-step evaluation (`0 < r ≤ R`). -/
theorem IsOrientedStretchRay.apply_self_sub_of_le {u : E → ℝ} {x e : E} {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (he : ‖e‖ = 1)
    (h : IsOrientedStretchRay u (x - R • e) (x + R • e)) :
    u x - u (x - r • e) = lipschitzSeminorm u * r := by
  have hR : 0 < R := hr.trans_le hrR
  let α : ℝ := 1 / 2 - r / (2 * R)
  have hα0 : 0 ≤ α := by
    have : r / (2 * R) ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    dsimp only [α]; linarith
  have hα_lt : α < 1 / 2 := by
    have : 0 < r / (2 * R) := div_pos hr (by positivity)
    dsimp only [α]; linarith
  have hstep := h.2 α (1 / 2) hα0 hα_lt (by norm_num)
  have hmid : (1 - (1 / 2 : ℝ)) • (x - R • e) + (1 / 2 : ℝ) • (x + R • e) = x := by module
  have hleft : (1 - α) • (x - R • e) + α • (x + R • e) = x - r • e := by
    have hsm : (1 - 2 * α) • (R • e) = r • e := by
      rw [smul_smul]; congr 1; dsimp only [α]; field_simp [hR.ne']; ring
    rw [← hsm]; module
  have hdist : dist (x + R • e) (x - R • e) = 2 * R := by
    rw [dist_eq_norm, show (x + R • e) - (x - R • e) = (2 * R) • e by module, norm_smul, he,
      mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hmid, hleft, hdist] at hstep
  have hprod : (1 / 2 - α) * (2 * R) = r := by
    dsimp only [α]; field_simp [hR.ne']; ring
  rw [hstep, mul_assoc, hprod]

/-- Helper for midpoint-centered oriented stretch rays: upper half-step evaluation. -/
theorem IsOrientedStretchRay.apply_add_sub_self {u : E → ℝ} {x e : E} {r : ℝ}
    (hr : 0 < r) (he : ‖e‖ = 1)
    (h : IsOrientedStretchRay u (x - r • e) (x + r • e)) :
    u (x + r • e) - u x = lipschitzSeminorm u * r :=
  h.apply_add_sub_self_of_le hr le_rfl he

/-- Helper for midpoint-centered oriented stretch rays: lower half-step evaluation. -/
theorem IsOrientedStretchRay.apply_self_sub {u : E → ℝ} {x e : E} {r : ℝ}
    (hr : 0 < r) (he : ‖e‖ = 1)
    (h : IsOrientedStretchRay u (x - r • e) (x + r • e)) :
    u x - u (x - r • e) = lipschitzSeminorm u * r :=
  h.apply_self_sub_of_le hr le_rfl he

private lemma isStretchRay_of_mem_stretchSet {f : E → ℝ} (hf : IsLipschitz f) {x y : E}
    (hxy : (x, y) ∈ stretchSet f) (hne : x ≠ y) : IsStretchRay f x y := by
  refine ⟨hne, fun a ha b hb ↦ ?_⟩
  obtain ⟨s, hs, rfl⟩ := mem_segment_iff_exists_lineMap.mp ha
  obtain ⟨t, ht, rfl⟩ := mem_segment_iff_exists_lineMap.mp hb
  clear ha hb
  wlog hst : s ≤ t generalizing s t
  · simpa only [abs_sub_comm, dist_comm] using this t ht s hs (le_of_not_ge hst)
  have h1 := abs_sub_le_lipschitzSeminorm_mul_dist hf x ((1 - s) • x + s • y)
  have h2 := abs_sub_le_lipschitzSeminorm_mul_dist hf ((1 - s) • x + s • y) ((1 - t) • x + t • y)
  have h3 := abs_sub_le_lipschitzSeminorm_mul_dist hf ((1 - t) • x + t • y) y
  have hd1 : dist x ((1 - s) • x + s • y) = s * dist y x := by
    rw [dist_comm]
    simpa using dist_lineMap_lineMap (a := x) (b := y) hs.1
  have hd2 : dist ((1 - s) • x + s • y) ((1 - t) • x + t • y) = (t - s) * dist y x := by
    rw [dist_comm]
    exact dist_lineMap_lineMap hst
  have hd3 : dist ((1 - t) • x + t • y) y = (1 - t) * dist y x := by
    rw [dist_comm]
    simpa using dist_lineMap_lineMap (a := x) (b := y) ht.2
  rw [hd1] at h1
  rw [hd2] at h2
  rw [hd3] at h3
  have hfxy : |f x - f y| = lipschitzSeminorm f * dist y x := by
    simpa only [mem_stretchSet_iff, dist_comm] using hxy
  have htri : |f x - f y| ≤
      |f x - f ((1 - s) • x + s • y)| +
      |f ((1 - s) • x + s • y) - f ((1 - t) • x + t • y)| +
      |f ((1 - t) • x + t • y) - f y| := by
    calc |f x - f y|
      _ = |(f x - f ((1 - s) • x + s • y)) +
            ((f ((1 - s) • x + s • y) - f ((1 - t) • x + t • y)) +
              (f ((1 - t) • x + t • y) - f y))| := by ring_nf
      _ ≤ |f x - f ((1 - s) • x + s • y)| +
            |(f ((1 - s) • x + s • y) - f ((1 - t) • x + t • y)) +
              (f ((1 - t) • x + t • y) - f y)| := abs_add_le _ _
      _ ≤ |f x - f ((1 - s) • x + s • y)| +
            (|f ((1 - s) • x + s • y) - f ((1 - t) • x + t • y)| +
              |f ((1 - t) • x + t • y) - f y|) := by gcongr; exact abs_add_le _ _
      _ = _ := by ring
  have hsum : lipschitzSeminorm f * (s * dist y x) +
      lipschitzSeminorm f * ((t - s) * dist y x) +
      lipschitzSeminorm f * ((1 - t) * dist y x) =
      lipschitzSeminorm f * dist y x := by ring
  have heq : |f ((1 - s) • x + s • y) - f ((1 - t) • x + t • y)| =
      lipschitzSeminorm f * ((t - s) * dist y x) := by linarith
  rw [heq, ← hd2]

/-- Stretch ray decomposition of `MeasureTheory.stretchSet f`: for any real-valued Lipschitz
function `f` on a real normed space `E`, `stretchSet f` equals the union of the diagonal and
`segment ℝ p.1 p.2 ×ˢ segment ℝ p.1 p.2` over all stretch rays `(p.1, p.2)` of `f`. -/
theorem stretchSet_eq_diagonal_union_iUnion_stretchRay {f : E → ℝ} (hf : IsLipschitz f) :
    stretchSet f = diagonal E ∪
      ⋃ (p : E × E) (_ : IsStretchRay f p.1 p.2),
        segment ℝ p.1 p.2 ×ˢ segment ℝ p.1 p.2 := by
  refine subset_antisymm ?_ (union_subset (diagonal_subset_stretchSet f) ?_)
  · rintro ⟨x, y⟩ hxy
    by_cases hxeq : x = y
    · exact Or.inl (mem_diagonal_iff.mpr hxeq)
    · refine Or.inr (mem_iUnion₂.mpr ⟨(x, y), isStretchRay_of_mem_stretchSet hf hxy hxeq, ?_⟩)
      exact ⟨left_mem_segment ℝ x y, right_mem_segment ℝ x y⟩
  · refine iUnion₂_subset fun p hp ↦ hp.segment_prod_subset

end StretchRays

section HyperplanesAndSlices

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On any nontrivial finite-dimensional real inner product space `E`, there exists a countable
sequence `ν : ℕ → E` of unit vectors that is dense in `Metric.sphere (0 : E) 1`. -/
theorem exists_countable_dense_unit_normals [FiniteDimensional ℝ E] [Nontrivial E] :
    ∃ (ν : ℕ → E) (hν : ∀ i, ‖ν i‖ = 1),
      DenseRange fun i ↦ (⟨ν i, mem_sphere_zero_iff_norm.mpr (hν i)⟩ : sphere (0 : E) 1) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  have : Nonempty (sphere (0 : E) 1) :=
    ⟨⟨‖x₀‖⁻¹ • x₀, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx₀)⟩⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (sphere (0 : E) 1)
  refine ⟨fun i ↦ (u i : E), fun i ↦ mem_sphere_zero_iff_norm.mp (u i).2, ?_⟩
  simpa only [Subtype.coe_eta] using hu

/-- For any nonzero vector `v : E` in a finite-dimensional real inner product space, the orthogonal
projection onto `(ℝ ∙ v)ᗮ` lies in
`MeasureTheory.projectionGrassmannian E (Module.finrank ℝ E - 1)`. -/
theorem starProjection_orthogonal_span_mem_projectionGrassmannian [FiniteDimensional ℝ E]
    {v : E} (hv : v ≠ 0) :
    ((ℝ ∙ v)ᗮ).starProjection ∈ projectionGrassmannian E (Module.finrank ℝ E - 1) := by
  rw [starProjection_mem_projectionGrassmannian_iff]
  have hsum := (ℝ ∙ v).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hv] at hsum
  omega

private lemma lipschitzWith_two_starProjection_orthogonal_span :
    LipschitzWith 2 fun e : sphere (0 : E) 1 ↦ ((ℝ ∙ (e : E))ᗮ).starProjection := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun e₁ e₂ ↦ ?_
  rw [dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have he₁ : ‖(e₁ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp e₁.2
  have he₂ : ‖(e₂ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp e₂.2
  have hsub : (((ℝ ∙ (e₁ : E))ᗮ).starProjection - ((ℝ ∙ (e₂ : E))ᗮ).starProjection) x =
      ⟪(e₂ : E), x⟫_ℝ • (e₂ : E) - ⟪(e₁ : E), x⟫_ℝ • (e₁ : E) := by
    rw [sub_apply, Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_orthogonal_val, Submodule.starProjection_unit_singleton ℝ he₁ x,
      Submodule.starProjection_unit_singleton ℝ he₂ x]
    abel
  have hsplit : ⟪(e₂ : E), x⟫_ℝ • (e₂ : E) - ⟪(e₁ : E), x⟫_ℝ • (e₁ : E) =
      ⟪(e₂ : E) - (e₁ : E), x⟫_ℝ • (e₂ : E) + ⟪(e₁ : E), x⟫_ℝ • ((e₂ : E) - (e₁ : E)) := by
    rw [inner_sub_left, sub_smul, smul_sub]
    abel
  rw [hsub, hsplit]
  calc ‖⟪(e₂ : E) - (e₁ : E), x⟫_ℝ • (e₂ : E) +
        ⟪(e₁ : E), x⟫_ℝ • ((e₂ : E) - (e₁ : E))‖
    _ ≤ ‖⟪(e₂ : E) - (e₁ : E), x⟫_ℝ • (e₂ : E)‖ +
        ‖⟪(e₁ : E), x⟫_ℝ • ((e₂ : E) - (e₁ : E))‖ := norm_add_le _ _
    _ = |⟪(e₂ : E) - (e₁ : E), x⟫_ℝ| * ‖(e₂ : E)‖ +
        |⟪(e₁ : E), x⟫_ℝ| * ‖(e₂ : E) - (e₁ : E)‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ (‖(e₂ : E) - (e₁ : E)‖ * ‖x‖) * 1 +
        (‖(e₁ : E)‖ * ‖x‖) * ‖(e₂ : E) - (e₁ : E)‖ := by
          gcongr
          · exact abs_real_inner_le_norm _ _
          · exact he₂.le
          · exact abs_real_inner_le_norm _ _
    _ = (2 : ℝ) * dist e₁ e₂ * ‖x‖ := by
          rw [he₁, Subtype.dist_eq, dist_comm, dist_eq_norm]
          ring

/-- A dense sequence of unit normals `ν : ℕ → E` induces a dense sequence of hyperplane
projections `((ℝ ∙ ν i)ᗮ).starProjection` in
`MeasureTheory.projectionGrassmannian E (Module.finrank ℝ E - 1)`. -/
theorem denseRange_starProjection_orthogonal_span [FiniteDimensional ℝ E] [Nontrivial E]
    {ν : ℕ → E} (hν : ∀ i, ‖ν i‖ = 1)
    (hdense : DenseRange fun i ↦
      (⟨ν i, mem_sphere_zero_iff_norm.mpr (hν i)⟩ : sphere (0 : E) 1)) :
    DenseRange fun i ↦
      (⟨((ℝ ∙ ν i)ᗮ).starProjection,
        starProjection_orthogonal_span_mem_projectionGrassmannian
          (ne_zero_of_norm_ne_zero (by simp [hν i]))⟩ :
        projectionGrassmannian E (Module.finrank ℝ E - 1)) := by
  let φ : sphere (0 : E) 1 → projectionGrassmannian E (Module.finrank ℝ E - 1) :=
    fun e ↦ ⟨((ℝ ∙ (e : E))ᗮ).starProjection,
      starProjection_orthogonal_span_mem_projectionGrassmannian
        (ne_zero_of_norm_ne_zero (by simp [mem_sphere_zero_iff_norm.mp e.2]))⟩
  have hcont : Continuous φ :=
    continuous_induced_rng.mpr lipschitzWith_two_starProjection_orthogonal_span.continuous
  have hsurj : Function.Surjective φ := by
    intro ⟨P, hP⟩
    let W := LinearMap.range P.toLinearMap
    have hdimW : Module.finrank ℝ W = Module.finrank ℝ E - 1 :=
      finrank_range_of_mem_projectionGrassmannian hP
    have hposE : 0 < Module.finrank ℝ E := Module.finrank_pos
    have hsum : Module.finrank ℝ W + Module.finrank ℝ Wᗮ = Module.finrank ℝ E :=
      W.finrank_add_finrank_orthogonal
    have hdimWort : Module.finrank ℝ Wᗮ = 1 := by omega
    have hne_bot : Wᗮ ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hdimWort
      omega
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    let e : E := ‖v‖⁻¹ • v
    have he_mem : e ∈ Wᗮ := Wᗮ.smul_mem _ hv_mem
    have he_norm : ‖e‖ = 1 := norm_smul_inv_norm hv_ne
    have he_ne : e ≠ 0 := ne_zero_of_norm_ne_zero (by simp [he_norm])
    have hspan : Wᗮ = ℝ ∙ e :=
      eq_span_singleton_of_mem_of_finrank_eq_one hdimWort he_mem he_ne
    have hW_eq : (ℝ ∙ e)ᗮ = W := by
      rw [← hspan, W.orthogonal_orthogonal]
    refine ⟨⟨e, mem_sphere_zero_iff_norm.mpr he_norm⟩, Subtype.ext ?_⟩
    dsimp only [φ]
    simp only [hW_eq]
    exact starProjection_range_eq_self_of_mem_projectionGrassmannian hP
  have hcomp :
      (fun i ↦ (⟨((ℝ ∙ ν i)ᗮ).starProjection,
          starProjection_orthogonal_span_mem_projectionGrassmannian
            (ne_zero_of_norm_ne_zero (by simp [hν i]))⟩ :
        projectionGrassmannian E (Module.finrank ℝ E - 1))) =
      φ ∘ (fun i ↦ ⟨ν i, mem_sphere_zero_iff_norm.mpr (hν i)⟩) := rfl
  rw [hcomp]
  exact hsurj.denseRange.comp hdense hcont

/-- The affine hyperplane `{x : E | ⟪x, ν⟫_ℝ = q}` normal to `ν` at offset `q`. -/
def shiftedHyperplane (ν : E) (q : ℝ) : Set E :=
  {x | ⟪x, ν⟫_ℝ = q}

/-- Explicit equational unfolding of `MeasureTheory.shiftedHyperplane`. -/
theorem shiftedHyperplane_def (ν : E) (q : ℝ) :
    shiftedHyperplane ν q = {x | ⟪x, ν⟫_ℝ = q} :=
  rfl

/-- Membership characterization for `MeasureTheory.shiftedHyperplane`. -/
@[simp, grind =]
theorem mem_shiftedHyperplane_iff {ν : E} {q : ℝ} {x : E} :
    x ∈ shiftedHyperplane ν q ↔ ⟪x, ν⟫_ℝ = q :=
  Iff.rfl

/-- When `‖ν‖ = 1`, `MeasureTheory.shiftedHyperplane ν q` equals the translate
`(q • ν) +ᵥ ((ℝ ∙ ν)ᗮ : Set E)`. -/
theorem shiftedHyperplane_eq_vadd_orthogonal {ν : E} (hν : ‖ν‖ = 1) (q : ℝ) :
    shiftedHyperplane ν q = (q • ν) +ᵥ ((ℝ ∙ ν)ᗮ : Set E) := by
  ext x
  rw [mem_shiftedHyperplane_iff, Set.mem_vadd_set_iff_neg_vadd_mem, SetLike.mem_coe,
    Submodule.mem_orthogonal_singleton_iff_inner_left, vadd_eq_add, neg_add_eq_sub,
    inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν, one_pow, mul_one]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- The hyperplane slice `MeasureTheory.stretchProj f ∩ MeasureTheory.shiftedHyperplane ν q`
(`Γ_{i, q}`). -/
def gammaSlice (f : E → ℝ) (ν : E) (q : ℝ) : Set E :=
  stretchProj f ∩ shiftedHyperplane ν q

/-- Explicit equational unfolding of `MeasureTheory.gammaSlice`. -/
theorem gammaSlice_def (f : E → ℝ) (ν : E) (q : ℝ) :
    gammaSlice f ν q = stretchProj f ∩ shiftedHyperplane ν q :=
  rfl

/-- Membership characterization for `MeasureTheory.gammaSlice`. -/
@[simp, grind =]
theorem mem_gammaSlice_iff {f : E → ℝ} {ν : E} {q : ℝ} {x : E} :
    x ∈ gammaSlice f ν q ↔ x ∈ stretchProj f ∧ ⟪x, ν⟫_ℝ = q :=
  Iff.rfl

/-- Nonzero scalar multiplication preserves `MeasureTheory.gammaSlice`. -/
@[simp]
theorem gammaSlice_smul {c : ℝ} (hc : c ≠ 0) (f : E → ℝ) (ν : E) (q : ℝ) :
    gammaSlice (c • f) ν q = gammaSlice f ν q := by
  simp only [gammaSlice_def, stretchProj_smul hc]

/-- The directional slice set `Γ_{i, q, m}` consisting of points `x ∈ gammaSlice f ν q` admitting
a unit direction `e ∈ sphere (0 : E) 1` such that `[x - m⁻¹ • e, x + m⁻¹ • e]` is an oriented
stretch ray of `f`. -/
def gammaDirSet (f : E → ℝ) (ν : E) (q : ℝ) (m : ℕ) : Set E :=
  {x ∈ gammaSlice f ν q | ∃ e ∈ sphere (0 : E) 1,
    IsOrientedStretchRay f (x - (m : ℝ)⁻¹ • e) (x + (m : ℝ)⁻¹ • e)}

/-- Explicit equational unfolding of `MeasureTheory.gammaDirSet`. -/
theorem gammaDirSet_def (f : E → ℝ) (ν : E) (q : ℝ) (m : ℕ) :
    gammaDirSet f ν q m = {x ∈ gammaSlice f ν q | ∃ e ∈ sphere (0 : E) 1,
      IsOrientedStretchRay f (x - (m : ℝ)⁻¹ • e) (x + (m : ℝ)⁻¹ • e)} :=
  rfl

/-- Membership characterization for `MeasureTheory.gammaDirSet`. -/
@[simp, grind =]
theorem mem_gammaDirSet_iff {f : E → ℝ} {ν : E} {q : ℝ} {m : ℕ} {x : E} :
    x ∈ gammaDirSet f ν q m ↔ x ∈ gammaSlice f ν q ∧
      ∃ e ∈ sphere (0 : E) 1,
        IsOrientedStretchRay f (x - (m : ℝ)⁻¹ • e) (x + (m : ℝ)⁻¹ • e) :=
  Iff.rfl

/-- Totalized-value guard: at `m = 0`, `MeasureTheory.gammaDirSet f ν q 0` is empty. -/
@[simp]
theorem gammaDirSet_zero (f : E → ℝ) (ν : E) (q : ℝ) :
    gammaDirSet f ν q 0 = ∅ := by
  ext x
  simp only [mem_gammaDirSet_iff, Nat.cast_zero, inv_zero, zero_smul, sub_zero, add_zero,
    mem_empty_iff_false, iff_false, not_and]
  rintro _ ⟨e, _, hray⟩
  exact hray.1 rfl

/-- Inclusion `gammaDirSet f ν q m ⊆ gammaSlice f ν q`. -/
theorem gammaDirSet_subset_gammaSlice (f : E → ℝ) (ν : E) (q : ℝ) (m : ℕ) :
    gammaDirSet f ν q m ⊆ gammaSlice f ν q :=
  fun _ hx ↦ hx.1

/-- Inclusion `gammaDirSet f ν q m ⊆ stretchProj f`. -/
theorem gammaDirSet_subset_stretchProj (f : E → ℝ) (ν : E) (q : ℝ) (m : ℕ) :
    gammaDirSet f ν q m ⊆ stretchProj f :=
  (gammaDirSet_subset_gammaSlice f ν q m).trans inter_subset_left

/-- Strictly positive scalar multiplication preserves `MeasureTheory.gammaDirSet`. -/
@[simp]
theorem gammaDirSet_smul_pos {c : ℝ} (hc : 0 < c) (f : E → ℝ) (ν : E) (q : ℝ) (m : ℕ) :
    gammaDirSet (c • f) ν q m = gammaDirSet f ν q m := by
  ext x
  simp only [mem_gammaDirSet_iff, mem_gammaSlice_iff, stretchProj_smul hc.ne',
    isOrientedStretchRay_smul_pos hc]

end HyperplanesAndSlices

section UniqueDirection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma eq_of_add_and_sub_oriented {f : E → ℝ} (hf : IsLipschitz f)
    (hL : 0 < lipschitzSeminorm f) {x e₁ e₂ : E} {r : ℝ} (hr : 0 < r)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (hpos : f (x + r • e₁) - f x = lipschitzSeminorm f * r)
    (hneg : f x - f (x - r • e₂) = lipschitzSeminorm f * r) :
    e₁ = e₂ := by
  have hsum : f (x + r • e₁) - f (x - r • e₂) = 2 * lipschitzSeminorm f * r := by linarith
  have hlip : f (x + r • e₁) - f (x - r • e₂) ≤
      lipschitzSeminorm f * dist (x + r • e₁) (x - r • e₂) :=
    (le_abs_self _).trans (abs_sub_le_lipschitzSeminorm_mul_dist hf _ _)
  have hdist : dist (x + r • e₁) (x - r • e₂) = r * ‖e₁ + e₂‖ := by
    rw [dist_eq_norm]
    have hdiff : (x + r • e₁) - (x - r • e₂) = r • (e₁ + e₂) := by module
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  rw [hsum, hdist] at hlip
  have hnorm_ge : 2 ≤ ‖e₁ + e₂‖ := by nlinarith [mul_pos hL hr]
  have hpar := parallelogram_law_with_norm ℝ e₁ e₂
  rw [he₁, he₂] at hpar
  have hsq : ‖e₁ - e₂‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖e₁ + e₂‖, sq_nonneg ‖e₁ - e₂‖]
  have h0 : ‖e₁ - e₂‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- Uniqueness of the unit stretch direction: when `f` is Lipschitz with
`0 < Metric.lipschitzSeminorm f` and `0 < m`, at most one unit vector `e ∈ sphere (0 : E) 1`
realizes `IsOrientedStretchRay f (x - m⁻¹ • e) (x + m⁻¹ • e)`. -/
theorem existsUnique_stretchDir {f : E → ℝ} (hf : IsLipschitz f) (hL : 0 < lipschitzSeminorm f)
    {m : ℕ} (hm : 0 < m) {x : E}
    (hx : ∃ e ∈ sphere (0 : E) 1,
      IsOrientedStretchRay f (x - (m : ℝ)⁻¹ • e) (x + (m : ℝ)⁻¹ • e)) :
    ∃! e, e ∈ sphere (0 : E) 1 ∧
      IsOrientedStretchRay f (x - (m : ℝ)⁻¹ • e) (x + (m : ℝ)⁻¹ • e) := by
  obtain ⟨e₁, he₁, h₁⟩ := hx
  refine ⟨e₁, ⟨he₁, h₁⟩, fun e₂ ⟨he₂, h₂⟩ ↦ ?_⟩
  have hr : (0 : ℝ) < (m : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hm)
  have hn₁ : ‖e₁‖ = 1 := mem_sphere_zero_iff_norm.mp he₁
  have hn₂ : ‖e₂‖ = 1 := mem_sphere_zero_iff_norm.mp he₂
  exact (eq_of_add_and_sub_oriented hf hL hr hn₁ hn₂
    (h₁.apply_add_sub_self hr hn₁) (h₂.apply_self_sub hr hn₂)).symm

/-- Specialization of `MeasureTheory.existsUnique_stretchDir` when
`Metric.lipschitzSeminorm f = 1`. -/
theorem existsUnique_stretchDir_of_lipschitzSeminorm_eq_one {f : E → ℝ} (hf : IsLipschitz f)
    (h1 : lipschitzSeminorm f = 1) {m : ℕ} (hm : 0 < m) {x : E}
    (hx : ∃ e ∈ sphere (0 : E) 1,
      IsOrientedStretchRay f (x - (m : ℝ)⁻¹ • e) (x + (m : ℝ)⁻¹ • e)) :
    ∃! e, e ∈ sphere (0 : E) 1 ∧
      IsOrientedStretchRay f (x - (m : ℝ)⁻¹ • e) (x + (m : ℝ)⁻¹ • e) :=
  existsUnique_stretchDir hf (by linarith) hm hx

/-- Canonical choice of the unit stretch direction at `x` for step scale `m`, defaulting to `0`
when no such unit direction exists. -/
noncomputable def stretchDir (f : E → ℝ) (m : ℕ) (x : E) : E :=
  @dite _ (∃ e ∈ sphere (0 : E) 1,
      IsOrientedStretchRay f (x - (m : ℝ)⁻¹ • e) (x + (m : ℝ)⁻¹ • e))
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Totalized-value guard: when no unit direction realizes an `m⁻¹`-centered oriented stretch ray
at `x`, `MeasureTheory.stretchDir f m x = 0`. -/
theorem stretchDir_eq_zero_of_not_exists {f : E → ℝ} {m : ℕ} {x : E}
    (hx : ¬ ∃ e ∈ sphere (0 : E) 1,
      IsOrientedStretchRay f (x - (m : ℝ)⁻¹ • e) (x + (m : ℝ)⁻¹ • e)) :
    stretchDir f m x = 0 := by
  rw [stretchDir, dite_eq_right hx]

/-- When an `m⁻¹`-centered oriented stretch ray exists at `x`, `MeasureTheory.stretchDir f m x`
lies on the unit sphere `Metric.sphere (0 : E) 1`. -/
theorem stretchDir_mem_sphere {f : E → ℝ} {m : ℕ} {x : E}
    (hx : ∃ e ∈ sphere (0 : E) 1,
      IsOrientedStretchRay f (x - (m : ℝ)⁻¹ • e) (x + (m : ℝ)⁻¹ • e)) :
    stretchDir f m x ∈ sphere (0 : E) 1 := by
  rw [stretchDir, dite_eq_left hx]
  exact hx.choose_spec.1

/-- Norm of `MeasureTheory.stretchDir f m x` when an `m⁻¹`-centered oriented stretch ray exists at
`x`. -/
theorem norm_stretchDir {f : E → ℝ} {m : ℕ} {x : E}
    (hx : ∃ e ∈ sphere (0 : E) 1,
      IsOrientedStretchRay f (x - (m : ℝ)⁻¹ • e) (x + (m : ℝ)⁻¹ • e)) :
    ‖stretchDir f m x‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (stretchDir_mem_sphere hx)

/-- When an `m⁻¹`-centered oriented stretch ray exists at `x`, `MeasureTheory.stretchDir f m x`
realizes it. -/
theorem isOrientedStretchRay_stretchDir {f : E → ℝ} {m : ℕ} {x : E}
    (hx : ∃ e ∈ sphere (0 : E) 1,
      IsOrientedStretchRay f (x - (m : ℝ)⁻¹ • e) (x + (m : ℝ)⁻¹ • e)) :
    IsOrientedStretchRay f
      (x - (m : ℝ)⁻¹ • stretchDir f m x) (x + (m : ℝ)⁻¹ • stretchDir f m x) := by
  rw [stretchDir, dite_eq_left hx]
  exact hx.choose_spec.2

/-- Identification of `MeasureTheory.stretchDir f m x` with any witnessing unit direction `e` when
`f` is Lipschitz with `0 < Metric.lipschitzSeminorm f` and `0 < m`. -/
theorem stretchDir_eq {f : E → ℝ} (hf : IsLipschitz f) (hL : 0 < lipschitzSeminorm f)
    {m : ℕ} (hm : 0 < m) {x e : E} (he : e ∈ sphere (0 : E) 1)
    (hray : IsOrientedStretchRay f (x - (m : ℝ)⁻¹ • e) (x + (m : ℝ)⁻¹ • e)) :
    stretchDir f m x = e := by
  have hx : ∃ e' ∈ sphere (0 : E) 1,
      IsOrientedStretchRay f (x - (m : ℝ)⁻¹ • e') (x + (m : ℝ)⁻¹ • e') := ⟨e, he, hray⟩
  exact (existsUnique_stretchDir hf hL hm hx).unique
    ⟨stretchDir_mem_sphere hx, isOrientedStretchRay_stretchDir hx⟩ ⟨he, hray⟩

/-- Strictly positive scalar multiplication preserves `MeasureTheory.stretchDir`. -/
@[simp]
theorem stretchDir_smul_pos {c : ℝ} (hc : 0 < c) (f : E → ℝ) (m : ℕ) (x : E) :
    stretchDir (c • f) m x = stretchDir f m x := by
  classical
  have hpred : (fun e : E ↦ e ∈ sphere (0 : E) 1 ∧
      IsOrientedStretchRay (c • f) (x - (m : ℝ)⁻¹ • e) (x + (m : ℝ)⁻¹ • e)) =
      (fun e : E ↦ e ∈ sphere (0 : E) 1 ∧
        IsOrientedStretchRay f (x - (m : ℝ)⁻¹ • e) (x + (m : ℝ)⁻¹ • e)) := by
    ext e
    rw [isOrientedStretchRay_smul_pos hc]
  simp only [stretchDir, hpred]

/-- For `x ∈ gammaDirSet f ν q m`, `MeasureTheory.stretchDir f m x` lies on the unit sphere. -/
theorem stretchDir_mem_sphere_of_mem_gammaDirSet {f : E → ℝ} {ν : E} {q : ℝ} {m : ℕ} {x : E}
    (hx : x ∈ gammaDirSet f ν q m) : stretchDir f m x ∈ sphere (0 : E) 1 :=
  stretchDir_mem_sphere (mem_gammaDirSet_iff.mp hx).2

/-- For `x ∈ gammaDirSet f ν q m`, `MeasureTheory.stretchDir f m x` realizes the centered
oriented stretch ray of step `m⁻¹`. -/
theorem isOrientedStretchRay_stretchDir_of_mem_gammaDirSet {f : E → ℝ} {ν : E} {q : ℝ} {m : ℕ}
    {x : E} (hx : x ∈ gammaDirSet f ν q m) :
    IsOrientedStretchRay f
      (x - (m : ℝ)⁻¹ • stretchDir f m x) (x + (m : ℝ)⁻¹ • stretchDir f m x) :=
  isOrientedStretchRay_stretchDir (mem_gammaDirSet_iff.mp hx).2

end UniqueDirection

section NonemptyIntersectionAndCharts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma exists_gammaDirSet_inter_segment_nonempty_of_oriented {f : E → ℝ} {ν : ℕ → E}
    (hν : ∀ i, ‖ν i‖ = 1)
    (hdense : DenseRange fun i ↦
      (⟨ν i, mem_sphere_zero_iff_norm.mpr (hν i)⟩ : sphere (0 : E) 1))
    {a b : E} (hor : IsOrientedStretchRay f a b) :
    ∃ (i : ℕ) (q : ℚ) (m : ℕ),
      0 < m ∧ (gammaDirSet f (ν i) (q : ℝ) m ∩ segment ℝ a b).Nonempty := by
  have hd_pos : 0 < dist b a := dist_pos.mpr hor.1.symm
  let d : ℝ := dist b a
  let e₀ : E := d⁻¹ • (b - a)
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos), ← dist_eq_norm]
    exact inv_mul_cancel₀ hd_pos.ne'
  let u₀ : sphere (0 : E) 1 := ⟨e₀, mem_sphere_zero_iff_norm.mpr he₀_norm⟩
  obtain ⟨i, hi⟩ := hdense.exists_mem_open (isOpen_ball (x := u₀) (ε := 1))
    ⟨u₀, mem_ball_self zero_lt_one⟩
  have hdist_lt : ‖ν i - e₀‖ < 1 := by
    simpa only [mem_ball, Subtype.dist_eq, dist_eq_norm, u₀] using hi
  have hinner_half : (1 / 2 : ℝ) < ⟪ν i, e₀⟫_ℝ := by
    have hsq : ‖ν i - e₀‖ ^ 2 < 1 := by nlinarith [norm_nonneg (ν i - e₀)]
    rw [norm_sub_sq_real, hν i, he₀_norm] at hsq
    linarith
  let w : ℝ := ⟪b - a, ν i⟫_ℝ
  have hw_eq : w = d * ⟪ν i, e₀⟫_ℝ := by
    have hba : b - a = d • e₀ := by
      dsimp only [e₀]
      rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
    rw [show w = ⟪b - a, ν i⟫_ℝ from rfl, hba, real_inner_smul_left, real_inner_comm]
  have hw_pos : 0 < w := by
    rw [hw_eq]
    exact mul_pos hd_pos (by linarith)
  let mid : E := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
  let q₀ : ℝ := ⟪mid, ν i⟫_ℝ
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (show q₀ - w / 4 < q₀ + w / 4 by linarith)
  let t : ℝ := 1 / 2 + ((q : ℝ) - q₀) / w
  have ht_abs : |t - 1 / 2| < 1 / 4 := by
    have hq_abs : |(q : ℝ) - q₀| < w / 4 := abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [show t - 1 / 2 = ((q : ℝ) - q₀) / w by ring, abs_div, abs_of_pos hw_pos]
    exact (div_lt_iff₀ hw_pos).mpr (by linarith)
  have ht_bounds : 1 / 4 < t ∧ t < 3 / 4 := by
    have := abs_lt.mp ht_abs
    exact ⟨by linarith, by linarith⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / d)
  have hm_pos : 0 < m := by
    have hm_real : (0 : ℝ) < m := lt_trans (div_pos (by norm_num) hd_pos) hm
    exact Nat.cast_pos.mp hm_real
  let δ : ℝ := (m : ℝ)⁻¹ / d
  have hδ_pos : 0 < δ := div_pos (inv_pos.mpr (Nat.cast_pos.mpr hm_pos)) hd_pos
  have hδ_lt : δ < 1 / 4 := by
    have hm_gt : 4 < (m : ℝ) * d := (div_lt_iff₀ hd_pos).mp hm
    rw [show δ = ((m : ℝ) * d)⁻¹ by ring]
    exact inv_lt_of_inv_lt₀ (by positivity) (by linarith)
  let p : E := (1 - t) • a + t • b
  have hp_seg : p ∈ segment ℝ a b :=
    mem_segment_iff_exists_lineMap.mpr ⟨t, ⟨by linarith, by linarith⟩, rfl⟩
  have hp_hyp : ⟪p, ν i⟫_ℝ = (q : ℝ) := by
    have hpmid : p - mid = (t - 1 / 2) • (b - a) := by
      dsimp only [p, mid]
      module
    have hinner : ⟪p - mid, ν i⟫_ℝ = (t - 1 / 2) * w := by
      rw [hpmid, real_inner_smul_left]
    rw [inner_sub_left] at hinner
    have ht_w : (t - 1 / 2) * w = (q : ℝ) - q₀ := by
      dsimp only [t]
      field_simp [hw_pos.ne']
      ring
    linarith
  have hray_sub : IsOrientedStretchRay f (p - (m : ℝ)⁻¹ • e₀) (p + (m : ℝ)⁻¹ • e₀) := by
    have hsub : IsOrientedStretchRay f ((1 - (t - δ)) • a + (t - δ) • b)
        ((1 - (t + δ)) • a + (t + δ) • b) :=
      isOrientedStretchRay_subsegment hor (by linarith) (by linarith) (by linarith)
    have hleft : (1 - (t - δ)) • a + (t - δ) • b = p - (m : ℝ)⁻¹ • e₀ := by
      have hδe : δ • (b - a) = (m : ℝ)⁻¹ • e₀ := by
        simp only [e₀, δ, smul_smul]
        ring_nf
      rw [← hδe]
      dsimp only [p]
      module
    have hright : (1 - (t + δ)) • a + (t + δ) • b = p + (m : ℝ)⁻¹ • e₀ := by
      have hδe : δ • (b - a) = (m : ℝ)⁻¹ • e₀ := by
        simp only [e₀, δ, smul_smul]
        ring_nf
      rw [← hδe]
      dsimp only [p]
      module
    simpa only [hleft, hright] using hsub
  refine ⟨i, q, m, hm_pos, p, ⟨⟨hor.isStretchRay.mem_stretchProj hp_seg, hp_hyp⟩,
    ⟨e₀, mem_sphere_zero_iff_norm.mpr he₀_norm, hray_sub⟩⟩, hp_seg⟩

/-- Every stretch ray `[a, b]` intersects `MeasureTheory.gammaDirSet f (ν i) q m` for some index
`i : ℕ`, rational offset `q : ℚ`, and positive integer `m : ℕ`. -/
theorem exists_gammaDirSet_inter_segment_nonempty {f : E → ℝ} {ν : ℕ → E}
    (hν : ∀ i, ‖ν i‖ = 1)
    (hdense : DenseRange fun i ↦
      (⟨ν i, mem_sphere_zero_iff_norm.mpr (hν i)⟩ : sphere (0 : E) 1))
    {a b : E} (hray : IsStretchRay f a b) :
    ∃ (i : ℕ) (q : ℚ) (m : ℕ),
      0 < m ∧ (gammaDirSet f (ν i) (q : ℝ) m ∩ segment ℝ a b).Nonempty := by
  rcases isStretchRay_iff_isOrientedStretchRay_or_swap.mp hray with hor | hor
  · exact exists_gammaDirSet_inter_segment_nonempty_of_oriented hν hdense hor
  · simpa only [segment_symm ℝ b a] using
      exists_gammaDirSet_inter_segment_nonempty_of_oriented hν hdense hor

/-- Chart map `ψ_{i,q,m,k}(x, s, t) = (x + s • e(x), x + t • e(x))` parameterizing pairs of points
along stretch rays from `MeasureTheory.stretchDir f m`. -/
noncomputable def stretchChart (f : E → ℝ) (m : ℕ) (p : E × ℝ × ℝ) : E × E :=
  (p.1 + p.2.1 • stretchDir f m p.1, p.1 + p.2.2 • stretchDir f m p.1)

/-- Explicit equational unfolding of `MeasureTheory.stretchChart`. -/
theorem stretchChart_def (f : E → ℝ) (m : ℕ) (p : E × ℝ × ℝ) :
    stretchChart f m p = (p.1 + p.2.1 • stretchDir f m p.1, p.1 + p.2.2 • stretchDir f m p.1) :=
  rfl

/-- Evaluation of `MeasureTheory.stretchChart` on `(x, s, t)`. -/
@[simp, grind =]
theorem stretchChart_apply (f : E → ℝ) (m : ℕ) (x : E) (s t : ℝ) :
    stretchChart f m (x, s, t) = (x + s • stretchDir f m x, x + t • stretchDir f m x) :=
  rfl

/-- At any point `x` on an oriented stretch ray `[a, b]` that also admits a centered `m⁻¹`-step
oriented stretch ray, `MeasureTheory.stretchDir f m x` equals the unit direction
`(dist b a)⁻¹ • (b - a)`. -/
theorem stretchDir_eq_of_isOrientedStretchRay {f : E → ℝ} (hf : IsLipschitz f)
    (hL : 0 < lipschitzSeminorm f) {m : ℕ} (hm : 0 < m) {a b x : E}
    (hor : IsOrientedStretchRay f a b) (hx_seg : x ∈ segment ℝ a b)
    (hx_dir : ∃ e ∈ sphere (0 : E) 1,
      IsOrientedStretchRay f (x - (m : ℝ)⁻¹ • e) (x + (m : ℝ)⁻¹ • e)) :
    stretchDir f m x = (dist b a)⁻¹ • (b - a) := by
  let e := stretchDir f m x
  have he_norm : ‖e‖ = 1 := norm_stretchDir hx_dir
  have hray_e : IsOrientedStretchRay f (x - (m : ℝ)⁻¹ • e) (x + (m : ℝ)⁻¹ • e) :=
    isOrientedStretchRay_stretchDir hx_dir
  have hd_pos : 0 < dist b a := dist_pos.mpr hor.1.symm
  let e₀ : E := (dist b a)⁻¹ • (b - a)
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos), ← dist_eq_norm]
    exact inv_mul_cancel₀ hd_pos.ne'
  obtain ⟨t, ht, htx⟩ := mem_segment_iff_exists_lineMap.mp hx_seg
  have hm_pos_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rcases lt_or_ge t 1 with ht1 | ht1
  · let r : ℝ := min (m : ℝ)⁻¹ ((1 - t) * dist b a)
    have hr_pos : 0 < r := lt_min (inv_pos.mpr hm_pos_real) (mul_pos (sub_pos.mpr ht1) hd_pos)
    have hr_le_inv : r ≤ (m : ℝ)⁻¹ := min_le_left _ _
    let ε : ℝ := r / dist b a
    have hε_pos : 0 < ε := div_pos hr_pos hd_pos
    have hε_le : ε ≤ 1 - t := (div_le_iff₀ hd_pos).mpr (min_le_right _ _)
    have hstep₀ := hor.2 t (t + ε) ht.1 (by linarith) (by linarith)
    have hpt : (1 - (t + ε)) • a + (t + ε) • b = x + r • e₀ := by
      rw [← htx, ← show ε • (b - a) = r • e₀ by simp only [e₀, ε, smul_smul, div_eq_mul_inv]]
      module
    have hpos : f (x + r • e₀) - f x = lipschitzSeminorm f * r := by
      rw [hpt, htx] at hstep₀
      have hprod : (t + ε - t) * dist b a = r := by
        dsimp only [ε]; field_simp [hd_pos.ne']; ring
      rw [hstep₀, mul_assoc, hprod]
    have hneg : f x - f (x - r • e) = lipschitzSeminorm f * r :=
      hray_e.apply_self_sub_of_le hr_pos hr_le_inv he_norm
    exact (eq_of_add_and_sub_oriented hf hL hr_pos he₀_norm he_norm hpos hneg).symm
  · have ht_eq : t = 1 := le_antisymm ht.2 ht1
    let r : ℝ := min (m : ℝ)⁻¹ (dist b a)
    have hr_pos : 0 < r := lt_min (inv_pos.mpr hm_pos_real) hd_pos
    have hr_le_inv : r ≤ (m : ℝ)⁻¹ := min_le_left _ _
    let ε : ℝ := r / dist b a
    have hε_pos : 0 < ε := div_pos hr_pos hd_pos
    have hε_le : ε ≤ 1 := (div_le_one hd_pos).mpr (min_le_right _ _)
    have hx_eq_b : x = b := by rw [← htx, ht_eq]; module
    have hstep₀ := hor.2 (1 - ε) 1 (by linarith) (by linarith) le_rfl
    have hpt : (1 - (1 - ε)) • a + (1 - ε) • b = x - r • e₀ := by
      rw [hx_eq_b, ← show ε • (b - a) = r • e₀ by simp only [e₀, ε, smul_smul, div_eq_mul_inv]]
      module
    have h1_eq : (1 - (1 : ℝ)) • a + (1 : ℝ) • b = x := by rw [hx_eq_b]; module
    have hneg : f x - f (x - r • e₀) = lipschitzSeminorm f * r := by
      rw [h1_eq, hpt] at hstep₀
      have hprod : (1 - (1 - ε)) * dist b a = r := by
        dsimp only [ε]; field_simp [hd_pos.ne']; ring
      rw [hstep₀, mul_assoc, hprod]
    have hpos : f (x + r • e) - f x = lipschitzSeminorm f * r :=
      hray_e.apply_add_sub_self_of_le hr_pos hr_le_inv he_norm
    exact eq_of_add_and_sub_oriented hf hL hr_pos he_norm he₀_norm hpos hneg

private lemma segment_prod_subset_stretchChart_of_oriented {f : E → ℝ} (hf : IsLipschitz f)
    (hL : 0 < lipschitzSeminorm f) {ν : ℕ → E} (hν : ∀ i, ‖ν i‖ = 1)
    (hdense : DenseRange fun i ↦
      (⟨ν i, mem_sphere_zero_iff_norm.mpr (hν i)⟩ : sphere (0 : E) 1))
    {a b : E} (hor : IsOrientedStretchRay f a b) :
    ∃ (i : ℕ) (q : ℚ) (m k : ℕ), 0 < m ∧ 0 < k ∧
      segment ℝ a b ×ˢ segment ℝ a b ⊆
        stretchChart f m ''
          (gammaDirSet f (ν i) (q : ℝ) m ×ˢ (Icc (-k : ℝ) k ×ˢ Icc (-k : ℝ) k)) := by
  obtain ⟨i, q, m, hm, x, hx_dir, hx_seg⟩ :=
    exists_gammaDirSet_inter_segment_nonempty_of_oriented hν hdense hor
  have he : stretchDir f m x = (dist b a)⁻¹ • (b - a) :=
    stretchDir_eq_of_isOrientedStretchRay hf hL hm hor hx_seg (mem_gammaDirSet_iff.mp hx_dir).2
  obtain ⟨t₀, ht₀, htx₀⟩ := mem_segment_iff_exists_lineMap.mp hx_seg
  obtain ⟨k, hk⟩ := exists_nat_gt (dist b a)
  have hk_pos : 0 < k := Nat.cast_pos.mp (lt_trans (dist_pos.mpr hor.1.symm) hk)
  have hs_mem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (t - t₀) * dist b a ∈ Icc (-k : ℝ) k := by
    have hdiff : |t - t₀| ≤ 1 :=
      abs_le.mpr ⟨by linarith [ht.1, ht₀.2], by linarith [ht.2, ht₀.1]⟩
    have habs : |(t - t₀) * dist b a| ≤ k := by
      rw [abs_mul, abs_of_nonneg dist_nonneg]
      nlinarith [dist_nonneg (x := b) (y := a)]
    exact abs_le.mp habs
  refine ⟨i, q, m, k, hm, hk_pos, fun ⟨u, v⟩ ⟨hu, hv⟩ ↦ ?_⟩
  obtain ⟨t₁, ht₁, htu⟩ := mem_segment_iff_exists_lineMap.mp hu
  obtain ⟨t₂, ht₂, htv⟩ := mem_segment_iff_exists_lineMap.mp hv
  have hd_ne : dist b a ≠ 0 := (dist_pos.mpr hor.1.symm).ne'
  refine ⟨(x, (t₁ - t₀) * dist b a, (t₂ - t₀) * dist b a),
    ⟨hx_dir, hs_mem t₁ ht₁, hs_mem t₂ ht₂⟩, ?_⟩
  rw [stretchChart_apply, he]
  have hcoord (t : ℝ) : x + ((t - t₀) * dist b a) • ((dist b a)⁻¹ • (b - a)) =
      (1 - t) • a + t • b := by
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hd_ne, mul_one, ← htx₀]
    module
  rw [hcoord t₁, hcoord t₂, htu, htv]

/-- Every stretch ray square `segment ℝ a b ×ˢ segment ℝ a b` is contained in the image of a single
chart `MeasureTheory.stretchChart f m` over `gammaDirSet f (ν i) q m ×ˢ Icc (-k) k ×ˢ Icc (-k) k`.
-/
theorem segment_prod_subset_iUnion_stretchChart {f : E → ℝ} (hf : IsLipschitz f)
    (hL : 0 < lipschitzSeminorm f) {ν : ℕ → E} (hν : ∀ i, ‖ν i‖ = 1)
    (hdense : DenseRange fun i ↦
      (⟨ν i, mem_sphere_zero_iff_norm.mpr (hν i)⟩ : sphere (0 : E) 1))
    {a b : E} (hray : IsStretchRay f a b) :
    ∃ (i : ℕ) (q : ℚ) (m k : ℕ), 0 < m ∧ 0 < k ∧
      segment ℝ a b ×ˢ segment ℝ a b ⊆
        stretchChart f m ''
          (gammaDirSet f (ν i) (q : ℝ) m ×ˢ (Icc (-k : ℝ) k ×ˢ Icc (-k : ℝ) k)) := by
  rcases isStretchRay_iff_isOrientedStretchRay_or_swap.mp hray with hor | hor
  · exact segment_prod_subset_stretchChart_of_oriented hf hL hν hdense hor
  · simpa only [segment_symm ℝ b a] using
      segment_prod_subset_stretchChart_of_oriented hf hL hν hdense hor

/-- Countable-union form of the chart covering lemma: for every stretch ray `[a, b]` of `f`,
`segment ℝ a b ×ˢ segment ℝ a b` is contained in the countable union of chart images
`stretchChart f m '' (gammaDirSet f (ν i) q m ×ˢ (Icc (-k) k ×ˢ Icc (-k) k))`. -/
theorem subset_iUnion_stretchChart_of_isStretchRay {f : E → ℝ} (hf : IsLipschitz f)
    (hL : 0 < lipschitzSeminorm f) {ν : ℕ → E} (hν : ∀ i, ‖ν i‖ = 1)
    (hdense : DenseRange fun i ↦
      (⟨ν i, mem_sphere_zero_iff_norm.mpr (hν i)⟩ : sphere (0 : E) 1))
    {a b : E} (hray : IsStretchRay f a b) :
    segment ℝ a b ×ˢ segment ℝ a b ⊆
      ⋃ (i : ℕ) (q : ℚ) (m : ℕ) (_ : 0 < m) (k : ℕ) (_ : 0 < k),
        stretchChart f m ''
          (gammaDirSet f (ν i) (q : ℝ) m ×ˢ (Icc (-k : ℝ) k ×ˢ Icc (-k : ℝ) k)) := by
  obtain ⟨i, q, m, k, hm, hk, hsub⟩ :=
    segment_prod_subset_iUnion_stretchChart hf hL hν hdense hray
  exact hsub.trans (subset_iUnion₂_of_subset i q
    (subset_iUnion₂_of_subset m hm (subset_iUnion₂_of_subset k hk subset_rfl)))

end NonemptyIntersectionAndCharts

section LipschitzAngle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- When `f` is `1`-Lipschitz with `Metric.lipschitzSeminorm f = 1` and `0 < m`,
`MeasureTheory.stretchDir f m` is globally `m`-Lipschitz on `MeasureTheory.gammaDirSet f ν q m`. -/
theorem lipschitzOnWith_stretchDir {f : E → ℝ} (hf : IsLipschitz f)
    (h1 : lipschitzSeminorm f = 1) {ν : E} {q : ℝ} {m : ℕ} (hm : 0 < m) :
    LipschitzOnWith m (stretchDir f m) (gammaDirSet f ν q m) := by
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_
  let ex := stretchDir f m x
  let ey := stretchDir f m y
  let r : ℝ := (m : ℝ)⁻¹
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hr_pos : 0 < r := inv_pos.mpr hm_pos
  have hex_norm : ‖ex‖ = 1 := norm_stretchDir (mem_gammaDirSet_iff.mp hx).2
  have hey_norm : ‖ey‖ = 1 := norm_stretchDir (mem_gammaDirSet_iff.mp hy).2
  have hrx := isOrientedStretchRay_stretchDir_of_mem_gammaDirSet hx
  have hry := isOrientedStretchRay_stretchDir_of_mem_gammaDirSet hy
  have hx_pos : f (x + r • ex) - f x = r := by
    simpa [h1] using hrx.apply_add_sub_self hr_pos hex_norm
  have hx_neg : f x - f (x - r • ex) = r := by
    simpa [h1] using hrx.apply_self_sub hr_pos hex_norm
  have hy_pos : f (y + r • ey) - f y = r := by
    simpa [h1] using hry.apply_add_sub_self hr_pos hey_norm
  have hy_neg : f y - f (y - r • ey) = r := by
    simpa [h1] using hry.apply_self_sub hr_pos hey_norm
  let u : E := x - y
  let v : E := r • (ex + ey)
  have hc1 : 2 * r + (f x - f y) ≤ ‖u + v‖ := by
    have hdiff_eq : (x + r • ex) - (y - r • ey) = u + v := by
      dsimp only [u, v]
      module
    have hf_le : f (x + r • ex) - f (y - r • ey) ≤ ‖(x + r • ex) - (y - r • ey)‖ := by
      have hbound := abs_sub_le_lipschitzSeminorm_mul_dist hf (x + r • ex) (y - r • ey)
      rw [h1, one_mul, dist_eq_norm] at hbound
      exact (le_abs_self _).trans hbound
    rw [hdiff_eq] at hf_le
    linarith
  have hc2 : 2 * r + (f y - f x) ≤ ‖u - v‖ := by
    have hdiff_eq : (y + r • ey) - (x - r • ex) = -(u - v) := by
      dsimp only [u, v]
      module
    have hf_le : f (y + r • ey) - f (x - r • ex) ≤ ‖(y + r • ey) - (x - r • ex)‖ := by
      have hbound := abs_sub_le_lipschitzSeminorm_mul_dist hf (y + r • ey) (x - r • ex)
      rw [h1, one_mul, dist_eq_norm] at hbound
      exact (le_abs_self _).trans hbound
    rw [hdiff_eq, norm_neg] at hf_le
    linarith
  have hsum : 4 * r ≤ ‖u + v‖ + ‖u - v‖ := by linarith
  have hsum_sq : (4 * r) ^ 2 ≤ (‖u + v‖ + ‖u - v‖) ^ 2 := by
    nlinarith [norm_nonneg (u + v), norm_nonneg (u - v)]
  have h2 : (‖u + v‖ + ‖u - v‖) ^ 2 ≤ 2 * (‖u + v‖ ^ 2 + ‖u - v‖ ^ 2) := by
    nlinarith [sq_nonneg (‖u + v‖ - ‖u - v‖)]
  have hpar_uv := parallelogram_law_with_norm ℝ u v
  have hsq_uv : 4 * r ^ 2 ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by linarith
  have hpar_e := parallelogram_law_with_norm ℝ ex ey
  rw [hex_norm, hey_norm] at hpar_e
  have hv_sq : ‖v‖ ^ 2 = r ^ 2 * (4 - ‖ex - ey‖ ^ 2) := by
    dsimp only [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, mul_pow,
      show ‖ex + ey‖ ^ 2 = 4 - ‖ex - ey‖ ^ 2 by linarith]
  rw [hv_sq] at hsq_uv
  have hle_r : r ^ 2 * ‖ex - ey‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    change r ^ 2 * ‖ex - ey‖ ^ 2 ≤ ‖u‖ ^ 2
    linarith
  have hrm : (m : ℝ) * r = 1 := mul_inv_cancel₀ hm_pos.ne'
  have hle_m : ‖ex - ey‖ ^ 2 ≤ ((m : ℝ) * ‖x - y‖) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hle_r (sq_nonneg (m : ℝ))
    calc ‖ex - ey‖ ^ 2
      _ = ((m : ℝ) * r) ^ 2 * ‖ex - ey‖ ^ 2 := by rw [hrm, one_pow, one_mul]
      _ = (m : ℝ) ^ 2 * (r ^ 2 * ‖ex - ey‖ ^ 2) := by ring
      _ ≤ (m : ℝ) ^ 2 * ‖x - y‖ ^ 2 := hmul
      _ = ((m : ℝ) * ‖x - y‖) ^ 2 := by ring
  have hnorm_le : ‖ex - ey‖ ≤ (m : ℝ) * ‖x - y‖ := by
    nlinarith [norm_nonneg (ex - ey), mul_nonneg hm_pos.le (norm_nonneg (x - y))]
  simpa only [dist_eq_norm, NNReal.coe_natCast] using hnorm_le

/-- General scaling form of `MeasureTheory.lipschitzOnWith_stretchDir`: for any Lipschitz map `f`
with `0 < Metric.lipschitzSeminorm f` and `0 < m`, `MeasureTheory.stretchDir f m` is globally
`m`-Lipschitz on `MeasureTheory.gammaDirSet f ν q m`. -/
theorem lipschitzOnWith_stretchDir_of_lipschitzSeminorm_pos {f : E → ℝ} (hf : IsLipschitz f)
    (hL : 0 < lipschitzSeminorm f) {ν : E} {q : ℝ} {m : ℕ} (hm : 0 < m) :
    LipschitzOnWith m (stretchDir f m) (gammaDirSet f ν q m) := by
  let L := lipschitzSeminorm f
  have hinv_pos : 0 < L⁻¹ := inv_pos.mpr hL
  have hg : IsLipschitz (L⁻¹ • f) := hf.smul L⁻¹
  have hg1 : lipschitzSeminorm (L⁻¹ • f) = 1 := by
    rw [lipschitzSeminorm_smul, abs_of_pos hinv_pos]
    exact inv_mul_cancel₀ hL.ne'
  have hlip := lipschitzOnWith_stretchDir hg hg1 (ν := ν) (q := q) hm
  have hfun : stretchDir (L⁻¹ • f) m = stretchDir f m := funext (stretchDir_smul_pos hinv_pos f m)
  rwa [hfun, gammaDirSet_smul_pos hinv_pos] at hlip

end LipschitzAngle

end Papers.arxiv_2606_15249

end
