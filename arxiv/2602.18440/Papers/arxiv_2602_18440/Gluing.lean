module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Puthawala, "Maximal Equidistant
   Spacings", arXiv:2602.18440v1, https://arxiv.org/abs/2602.18440v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Basic.ENNReal.Real
public import Papers.arxiv_2602_18440.Background
public import Papers.arxiv_2602_18440.Basic

/-!
# Glue Sites, Extent, and Gluings of Equidistant Spacings

This module formalizes glue sites, the extended-real extent invariant in
$\mathbb{R}_{\ge 0} \cup \{\infty\}$, ambient Euclidean isometry lifts, and general $N$-way,
binary, and ambient-identity gluings from Subsection 2.4 of Michael Puthawala, *Maximal
Equidistant Spacings* (`arXiv:2602.18440v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_18440.EquidistantSpacing.HasGlueSite`,
  `Papers.arxiv_2602_18440.EquidistantSpacing.locusSpacing`,
  `Papers.arxiv_2602_18440.EquidistantSpacing.glueSite`,
  `Papers.arxiv_2602_18440.EquidistantSpacing.glueRadius`: glue site and minimal
  circumscribing radius of the full locus `Y.locus`.
* `Papers.arxiv_2602_18440.EquidistantSpacing.extent`: extended real extent
  `ENNReal.ofReal (Y.glueRadius h)` when `Y.HasGlueSite` holds and `⊤` otherwise.
* `Papers.arxiv_2602_18440.isometryEuclideanToAffineIsometry`: every Euclidean `Isometry`
  between finite-dimensional real Euclidean spaces lifts to an `AffineIsometry` preserving
  affine spans, orthogonal complements, and dimensions.
* `Papers.arxiv_2602_18440.IsGluingIn`, `Papers.arxiv_2602_18440.AreGlueableFamilyIn`,
  `Papers.arxiv_2602_18440.AreGlueableFamily`, `Papers.arxiv_2602_18440.IsBinaryGluingIn`,
  `Papers.arxiv_2602_18440.AreGlueableIn`, `Papers.arxiv_2602_18440.AreGlueable`,
  `Papers.arxiv_2602_18440.CanDirectGlue`, `Papers.arxiv_2602_18440.directGlue`:
  general $N$-way, binary, and ambient-identity gluings of equidistant spacings.

## Source correspondence

* `\label{def:gluing}`: `EquidistantSpacing.HasGlueSite`, `EquidistantSpacing.glueSite`,
  `IsGluingIn`, `AreGlueableFamilyIn`, `AreGlueableFamily`, `IsBinaryGluingIn`, `AreGlueableIn`,
  `AreGlueable`, `CanDirectGlue`, `directGlue`.
* `\label{rmk:interpretation-of-centers-and-glue-sites}`: `IsBinaryGluingIn.recolor_two`,
  `IsGluingIn.recolor_N`.
* `\label{def:extent}`: `EquidistantSpacing.extent`, `extent_eq_top_iff`, `extent_lt_top_iff`,
  `extent_eq_ofReal`, `extent_toReal_eq_glueRadius`, `hasGlueSite_iff_extent_le_one`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Affine AffineSubspace Finset Function Module Submodule
open scoped ENNReal InnerProductSpace RealInnerProductSpace EuclideanSpace

namespace Papers.arxiv_2602_18440

/-! ### Section 1: Glue Sites and Extent -/

namespace EquidistantSpacing

variable {I n : ℕ}

/-- An equidistant spacing `Y` has a glue site when its combined point locus `Y.locus` forms a
single-class equidistant spacing `Fin 1 → Set (EuclideanSpace ℝ (Fin n))`. -/
def HasGlueSite (Y : EquidistantSpacing I n) : Prop :=
  IsEquidistantSpacing (fun _ : Fin 1 ↦ Y.locus)

/-- Explicit unfolding of `HasGlueSite`. -/
theorem hasGlueSite_def (Y : EquidistantSpacing I n) :
    Y.HasGlueSite = IsEquidistantSpacing (fun _ : Fin 1 ↦ Y.locus) :=
  rfl

/-- Simp characterization of `HasGlueSite`. -/
@[simp]
theorem hasGlueSite_iff (Y : EquidistantSpacing I n) :
    Y.HasGlueSite ↔ ∃ c : EuclideanSpace ℝ (Fin n), ∃ r : ℝ,
      0 ≤ r ∧ r ≤ 1 ∧ ∀ y ∈ Y.locus, ‖y - c‖ = r := by
  rw [hasGlueSite_def, isEquidistantSpacing_iff]
  refine ⟨fun ⟨_, _, _, h1⟩ ↦ ?_, fun ⟨c, r, hr0, hr1, hdist⟩ ↦ ?_⟩
  · obtain ⟨c, r, hr0, hr1, hcr⟩ := h1 rfl
    exact ⟨c, r, hr0, hr1, fun y hy ↦ hcr 0 y hy⟩
  · refine ⟨le_rfl, fun _ ↦ Y.locus_nonempty, fun h2 ↦ absurd h2 (by decide),
      fun _ ↦ ⟨c, r, hr0, hr1, fun _ y hy ↦ hdist y hy⟩⟩

/-- Bundled one-class equidistant spacing formed by the locus `Y.locus`. -/
def locusSpacing (Y : EquidistantSpacing I n) (h : Y.HasGlueSite) : EquidistantSpacing 1 n :=
  ⟨fun _ ↦ Y.locus, h⟩

@[simp]
theorem locusSpacing_classes (Y : EquidistantSpacing I n) (h : Y.HasGlueSite) (i : Fin 1) :
    (Y.locusSpacing h).classes i = Y.locus :=
  rfl

@[simp]
theorem locusSpacing_locus (Y : EquidistantSpacing I n) (h : Y.HasGlueSite) :
    (Y.locusSpacing h).locus = Y.locus := by
  ext x
  simp

@[simp]
theorem locusSpacing_classAffineSpan (Y : EquidistantSpacing I n) (h : Y.HasGlueSite)
    (i : Fin 1) :
    (Y.locusSpacing h).classAffineSpan i = affineSpan ℝ Y.locus :=
  rfl

/-- The glue site of `Y` (when `Y.HasGlueSite`), defined as the canonical center of `Y.locus`. -/
def glueSite (Y : EquidistantSpacing I n) (h : Y.HasGlueSite) : EuclideanSpace ℝ (Fin n) :=
  (Y.locusSpacing h).center 0

/-- The minimal circumscribing radius of `Y.locus` around `Y.glueSite h`. -/
def glueRadius (Y : EquidistantSpacing I n) (h : Y.HasGlueSite) : ℝ :=
  (Y.locusSpacing h).radius 0

/-- `Y.glueSite h` lies in the affine hull of `Y.locus`. -/
theorem glueSite_mem_affineSpan_locus (Y : EquidistantSpacing I n) (h : Y.HasGlueSite) :
    Y.glueSite h ∈ affineSpan ℝ Y.locus :=
  (Y.locusSpacing h).center_mem_classAffineSpan 0

/-- `Y.glueRadius h` is nonnegative. -/
theorem glueRadius_nonneg (Y : EquidistantSpacing I n) (h : Y.HasGlueSite) :
    0 ≤ Y.glueRadius h :=
  (Y.locusSpacing h).radius_nonneg 0

/-- `Y.glueRadius h` is at most `1`. -/
theorem glueRadius_le_one (Y : EquidistantSpacing I n) (h : Y.HasGlueSite) :
    Y.glueRadius h ≤ 1 :=
  (Y.locusSpacing h).radius_le_one 0

/-- `Y.glueRadius h` belongs to `[0, 1]`. -/
theorem glueRadius_mem_Icc (Y : EquidistantSpacing I n) (h : Y.HasGlueSite) :
    Y.glueRadius h ∈ Set.Icc 0 1 :=
  ⟨Y.glueRadius_nonneg h, Y.glueRadius_le_one h⟩

/-- Every point of `Y.locus` lies at distance `Y.glueRadius h` from `Y.glueSite h`. -/
@[simp]
theorem norm_sub_glueSite_eq_glueRadius (Y : EquidistantSpacing I n) (h : Y.HasGlueSite)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Y.locus) :
    ‖y - Y.glueSite h‖ = Y.glueRadius h :=
  (Y.locusSpacing h).norm_sub_center_eq_radius (i := 0) hy

/-- Every point of any class `Y.classes i` lies at distance `Y.glueRadius h` from `Y.glueSite h`.
-/
theorem norm_sub_glueSite_of_mem_classes (Y : EquidistantSpacing I n) (h : Y.HasGlueSite)
    {i : Fin I} {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Y.classes i) :
    ‖y - Y.glueSite h‖ = Y.glueRadius h :=
  Y.norm_sub_glueSite_eq_glueRadius h (Y.classes_subset_locus i hy)

/-- Uniqueness of `(Y.glueSite h, Y.glueRadius h)` inside `affineSpan ℝ Y.locus`. -/
theorem eq_glueSite_and_glueRadius_of_mem_affineSpan (Y : EquidistantSpacing I n)
    (h : Y.HasGlueSite) {c : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hc : c ∈ affineSpan ℝ Y.locus) (hdist : ∀ y ∈ Y.locus, ‖y - c‖ = r) :
    c = Y.glueSite h ∧ r = Y.glueRadius h :=
  (Y.locusSpacing h).eq_center_and_radius_of_mem_classAffineSpan hc hdist

/-- Proof-irrelevance of `glueSite` in `h : Y.HasGlueSite`. -/
theorem glueSite_congr_proof (Y : EquidistantSpacing I n) (h₁ h₂ : Y.HasGlueSite) :
    Y.glueSite h₁ = Y.glueSite h₂ :=
  rfl

/-- Proof-irrelevance of `glueRadius` in `h : Y.HasGlueSite`. -/
theorem glueRadius_congr_proof (Y : EquidistantSpacing I n) (h₁ h₂ : Y.HasGlueSite) :
    Y.glueRadius h₁ = Y.glueRadius h₂ :=
  rfl

/-- Every point of `Y.locus` has equal distance to `c` iff `c` projects onto `Y.glueSite h`, with
`r ^ 2 = (Y.glueRadius h) ^ 2 + ‖c - Y.glueSite h‖ ^ 2`. -/
theorem proj_affineSpan_locus_eq_glueSite (Y : EquidistantSpacing I n) (h : Y.HasGlueSite)
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hdist : ∀ y ∈ Y.locus, ‖y - c‖ = r) :
    let : Nonempty (affineSpan ℝ Y.locus) :=
      (Y.locus_nonempty.mono (subset_affineSpan ℝ Y.locus)).to_subtype
    affineProj (affineSpan ℝ Y.locus) c = Y.glueSite h ∧
      r ^ 2 = (Y.glueRadius h) ^ 2 + ‖c - Y.glueSite h‖ ^ 2 := by
  have hp := (Y.locusSpacing h).orthogonalProjection_eq_center_of_mem_equidistantPairs (i := 0)
    (((Y.locusSpacing h).mem_equidistantPairs_iff (i := 0)).mpr hdist)
  refine ⟨?_, hp.2⟩
  let _ : Nonempty (affineSpan ℝ Y.locus) :=
    (Y.locus_nonempty.mono (subset_affineSpan ℝ Y.locus)).to_subtype
  simpa [affineProj_def, locusSpacing_classAffineSpan, glueSite] using hp.1

/-- For any single-class spacing `Y : EquidistantSpacing 1 n`, `Y` automatically has a glue site,
its glue site equals `Y.center 0`, and its glue radius equals `Y.radius 0`. -/
theorem hasGlueSite_of_one (Y : EquidistantSpacing 1 n) : Y.HasGlueSite := by
  rw [hasGlueSite_iff]
  refine ⟨Y.center 0, Y.radius 0, Y.radius_nonneg 0, Y.radius_le_one 0, fun y hy ↦ ?_⟩
  rw [mem_locus_iff] at hy
  obtain ⟨i, hi⟩ := hy
  rw [Subsingleton.elim i 0] at hi
  exact Y.norm_sub_center_eq_radius hi

@[simp]
theorem glueSite_of_one (Y : EquidistantSpacing 1 n) :
    Y.glueSite Y.hasGlueSite_of_one = Y.center 0 := by
  refine (Y.eq_glueSite_and_glueRadius_of_mem_affineSpan Y.hasGlueSite_of_one
    (c := Y.center 0) (r := Y.radius 0) ?_ ?_).1.symm
  · have hloc : Y.locus = Y.classes 0 := by
      ext y
      simp only [mem_locus_iff]
      exact ⟨fun ⟨i, hi⟩ ↦ by rwa [Subsingleton.elim i 0] at hi, fun hy ↦ ⟨0, hy⟩⟩
    rw [hloc]
    exact Y.center_mem_classAffineSpan 0
  · intro y hy
    rw [mem_locus_iff] at hy
    obtain ⟨i, hi⟩ := hy
    rw [Subsingleton.elim i 0] at hi
    exact Y.norm_sub_center_eq_radius hi

@[simp]
theorem glueRadius_of_one (Y : EquidistantSpacing 1 n) :
    Y.glueRadius Y.hasGlueSite_of_one = Y.radius 0 := by
  obtain ⟨y₀, hy₀⟩ := Y.nonempty_classes 0
  have h1 := Y.norm_sub_glueSite_of_mem_classes Y.hasGlueSite_of_one hy₀
  rw [Y.glueSite_of_one, Y.norm_sub_center_eq_radius hy₀] at h1
  exact h1.symm

/-- Whenever `Y` has a glue site and `c` is any circumscribing center of `Y.locus` with radius
`r`, `Y.glueRadius h ≤ r`. -/
theorem glueRadius_le_of_forall_norm_sub_eq (Y : EquidistantSpacing I n) (h : Y.HasGlueSite)
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hdist : ∀ y ∈ Y.locus, ‖y - c‖ = r) :
    Y.glueRadius h ≤ r := by
  have hr0 : 0 ≤ r := by
    obtain ⟨y, hy⟩ := Y.locus_nonempty
    rw [← hdist y hy]
    exact norm_nonneg _
  have hsq := (Y.proj_affineSpan_locus_eq_glueSite h hdist).2
  nlinarith [Y.glueRadius_nonneg h, sq_nonneg ‖c - Y.glueSite h‖]

/-- The extent of `Y` in `ℝ≥0∞`: `ENNReal.ofReal (Y.glueRadius h)` when `Y.HasGlueSite` holds,
and `⊤` otherwise. -/
def extent (Y : EquidistantSpacing I n) : ℝ≥0∞ :=
  @dite ℝ≥0∞ Y.HasGlueSite (Classical.propDecidable Y.HasGlueSite)
    (fun h ↦ ENNReal.ofReal (Y.glueRadius h)) (fun _ ↦ ⊤)

/-- `Y.extent = ⊤` if and only if `¬ Y.HasGlueSite`. -/
@[simp]
theorem extent_eq_top_iff (Y : EquidistantSpacing I n) : Y.extent = ⊤ ↔ ¬ Y.HasGlueSite := by
  unfold extent
  split_ifs with h
  · exact ⟨fun htop ↦ absurd htop ENNReal.ofReal_ne_top, fun hn ↦ absurd h hn⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- `Y.extent < ⊤` if and only if `Y.HasGlueSite`. -/
@[simp]
theorem extent_lt_top_iff (Y : EquidistantSpacing I n) : Y.extent < ⊤ ↔ Y.HasGlueSite := by
  rw [lt_top_iff_ne_top, ne_eq, extent_eq_top_iff, not_not]

/-- When `h : Y.HasGlueSite`, `Y.extent = ENNReal.ofReal (Y.glueRadius h)`. -/
theorem extent_eq_ofReal (Y : EquidistantSpacing I n) (h : Y.HasGlueSite) :
    Y.extent = ENNReal.ofReal (Y.glueRadius h) := by
  unfold extent
  split_ifs
  rfl

/-- When `h : Y.HasGlueSite`, `Y.extent.toReal = Y.glueRadius h`. -/
theorem extent_toReal_eq_glueRadius (Y : EquidistantSpacing I n) (h : Y.HasGlueSite) :
    Y.extent.toReal = Y.glueRadius h := by
  rw [Y.extent_eq_ofReal h, ENNReal.toReal_ofReal (Y.glueRadius_nonneg h)]

/-- `Y.HasGlueSite` holds if and only if `Y.extent ≤ 1`. -/
theorem hasGlueSite_iff_extent_le_one (Y : EquidistantSpacing I n) :
    Y.HasGlueSite ↔ Y.extent ≤ 1 := by
  constructor
  · intro h
    rw [Y.extent_eq_ofReal h, ENNReal.ofReal_le_one]
    exact Y.glueRadius_le_one h
  · intro hle
    by_contra hnot
    have htop := (Y.extent_eq_top_iff).mpr hnot
    rw [htop] at hle
    exact not_le_of_gt ENNReal.one_lt_top hle

/-- `Y.extent ≤ 1` is equivalent to `Y.extent < ⊤`. -/
@[simp]
theorem extent_le_one_iff_lt_top (Y : EquidistantSpacing I n) : Y.extent ≤ 1 ↔ Y.extent < ⊤ :=
  (Y.hasGlueSite_iff_extent_le_one).symm.trans (Y.extent_lt_top_iff).symm

/-- `Y.extent ^ 2 = ENNReal.ofReal ((Y.glueRadius h) ^ 2)` when `h : Y.HasGlueSite`. -/
theorem extent_sq_eq_ofReal (Y : EquidistantSpacing I n) (h : Y.HasGlueSite) :
    Y.extent ^ 2 = ENNReal.ofReal ((Y.glueRadius h) ^ 2) := by
  rw [Y.extent_eq_ofReal h, ← ENNReal.ofReal_pow (Y.glueRadius_nonneg h) 2]

/-- If `Y : EquidistantSpacing 1 n`, then `Y.extent = ENNReal.ofReal (Y.radius 0)`. -/
@[simp]
theorem extent_of_one (Y : EquidistantSpacing 1 n) :
    Y.extent = ENNReal.ofReal (Y.radius 0) := by
  rw [Y.extent_eq_ofReal Y.hasGlueSite_of_one, Y.glueRadius_of_one]

/-- When `c` circumscribes `Y.locus` with radius `r ≤ 1`, `Y.HasGlueSite` holds. -/
theorem hasGlueSite_of_forall_norm_sub_eq (Y : EquidistantSpacing I n)
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hdist : ∀ y ∈ Y.locus, ‖y - c‖ = r) : Y.HasGlueSite :=
  Y.hasGlueSite_iff.mpr ⟨c, r, hr0, hr1, hdist⟩

/-- `Y.glueSite h` is orthogonal-projection invariant: for any `(c, r)` circumscribing
`Y.locus`, `Y.glueRadius h = r` iff `c = Y.glueSite h`. -/
theorem glueRadius_eq_iff_eq_glueSite (Y : EquidistantSpacing I n) (h : Y.HasGlueSite)
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr0 : 0 ≤ r)
    (hdist : ∀ y ∈ Y.locus, ‖y - c‖ = r) :
    Y.glueRadius h = r ↔ c = Y.glueSite h := by
  have hsq := (Y.proj_affineSpan_locus_eq_glueSite h hdist).2
  constructor
  · intro heq
    rw [heq] at hsq
    have hnorm0 : ‖c - Y.glueSite h‖ = 0 := by nlinarith [norm_nonneg (c - Y.glueSite h)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  · rintro rfl
    rw [sub_self, norm_zero] at hsq
    have hsq' : r ^ 2 = (Y.glueRadius h) ^ 2 := by linarith
    exact ((sq_eq_sq₀ hr0 (Y.glueRadius_nonneg h)).mp hsq').symm

/-- Every difference vector `y - Y.glueSite h` for `y ∈ Y.locus` lies in
`vectorSpan ℝ Y.locus`. -/
theorem sub_glueSite_mem_vectorSpan_locus (Y : EquidistantSpacing I n) (h : Y.HasGlueSite)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Y.locus) :
    y - Y.glueSite h ∈ vectorSpan ℝ Y.locus := by
  rw [← direction_affineSpan ℝ Y.locus]
  exact AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ hy) (Y.glueSite_mem_affineSpan_locus h)

/-- Recoloring preserves `HasGlueSite`, `glueSite`, `glueRadius`, and `extent`. -/
theorem recolor_hasGlueSite (Y : EquidistantSpacing I n) {J : ℕ} (p : Fin J → Set (Fin I))
    (hJ : 2 ≤ J)
    (hp : (∀ j, (p j).Nonempty) ∧ Pairwise (Disjoint on p) ∧ (⋃ j, p j) = Set.univ) :
    (Y.recolor p hJ hp).HasGlueSite ↔ Y.HasGlueSite := by
  simp only [hasGlueSite_iff, recolor_locus]

@[simp]
theorem recolor_extent (Y : EquidistantSpacing I n) {J : ℕ} (p : Fin J → Set (Fin I))
    (hJ : 2 ≤ J)
    (hp : (∀ j, (p j).Nonempty) ∧ Pairwise (Disjoint on p) ∧ (⋃ j, p j) = Set.univ) :
    (Y.recolor p hJ hp).extent = Y.extent := by
  classical
  by_cases h : Y.HasGlueSite
  · have h' : (Y.recolor p hJ hp).HasGlueSite := (Y.recolor_hasGlueSite p hJ hp).mpr h
    rw [Y.extent_eq_ofReal h, (Y.recolor p hJ hp).extent_eq_ofReal h']
    congr 1
    refine ((Y.recolor p hJ hp).eq_glueSite_and_glueRadius_of_mem_affineSpan h'
      (c := Y.glueSite h) (r := Y.glueRadius h) ?_ ?_).2.symm
    · rw [recolor_locus]
      exact Y.glueSite_mem_affineSpan_locus h
    · intro y hy
      rw [recolor_locus] at hy
      exact Y.norm_sub_glueSite_eq_glueRadius h hy
  · have h' : ¬ (Y.recolor p hJ hp).HasGlueSite := by
      rwa [Y.recolor_hasGlueSite p hJ hp]
    rw [Y.extent_eq_top_iff.mpr h, (Y.recolor p hJ hp).extent_eq_top_iff.mpr h']

end EquidistantSpacing

/-! ### Section 2: Euclidean Isometries Lift to Affine Isometries -/

/-- Every `Isometry` between real Euclidean spaces lifts to an `AffineIsometry` with the same
underlying function. -/
def isometryEuclideanToAffineIsometry {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) (hf : Isometry f) :
    EuclideanSpace ℝ (Fin d) →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin m) :=
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) := fun x ↦ f x - f 0
  have hg_norm : ∀ x, ‖g x‖ = ‖x‖ := fun x ↦ by
    simpa [g, dist_eq_norm] using hf.dist_eq x 0
  have hg_dist : ∀ x y, ‖g x - g y‖ = ‖x - y‖ := fun x y ↦ by
    have hsub : g x - g y = f x - f y := by simp [g]
    simpa [hsub, dist_eq_norm] using hf.dist_eq x y
  have hg_inner : ∀ x y, ⟪g x, g y⟫ = ⟪x, y⟫ := fun x y ↦ by
    have h1 := norm_sub_sq_real (g x) (g y)
    have h2 := norm_sub_sq_real x y
    rw [hg_norm x, hg_norm y, hg_dist x y] at h1
    linarith
  let L : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun := g
      map_add' := fun x y ↦ by
        rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
        have hsq : ‖g (x + y) - (g x + g y)‖ ^ 2 =
            ‖g (x + y)‖ ^ 2 + ‖g x‖ ^ 2 + ‖g y‖ ^ 2 -
              2 * ⟪g (x + y), g x⟫ - 2 * ⟪g (x + y), g y⟫ + 2 * ⟪g x, g y⟫ := by
          rw [norm_sub_sq_real, norm_add_sq_real, inner_add_right]
          ring
        rw [hsq, hg_norm (x + y), hg_norm x, hg_norm y, hg_inner (x + y) x, hg_inner (x + y) y,
          hg_inner x y]
        have hsq' : ‖(x + y) - (x + y)‖ ^ 2 =
            ‖x + y‖ ^ 2 + ‖x‖ ^ 2 + ‖y‖ ^ 2 -
              2 * ⟪x + y, x⟫ - 2 * ⟪x + y, y⟫ + 2 * ⟪x, y⟫ := by
          rw [norm_sub_sq_real, norm_add_sq_real, inner_add_right]
          ring
        have hz : ‖(x + y) - (x + y)‖ ^ 2 = 0 := by simp
        linarith
      map_smul' := fun c x ↦ by
        rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
        change ‖g (c • x) - c • g x‖ ^ 2 = 0
        have hsq : ‖g (c • x) - c • g x‖ ^ 2 =
            ‖g (c • x)‖ ^ 2 - 2 * c * ⟪g (c • x), g x⟫ + c ^ 2 * ‖g x‖ ^ 2 := by
          rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          ring
        rw [hsq, hg_norm (c • x), hg_norm x, hg_inner (c • x) x, norm_smul, Real.norm_eq_abs,
          mul_pow, sq_abs, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
        ring
      norm_map' := hg_norm }
  { toFun := f
    linear := L.toLinearMap
    map_vadd' := fun p v ↦ by
      simp only [vadd_eq_add]
      have hadd := show g (v + p) = g v + g p from L.map_add v p
      have hpv : f (v + p) = g (v + p) + f 0 := by simp [g]
      have hgv : L.toLinearMap v = g v := rfl
      have hf0 : g p + f 0 = f p := by simp [g]
      change f (v + p) = L.toLinearMap v + f p
      rw [hpv, hadd, hgv, add_assoc, hf0]
    norm_map := fun v ↦ hg_norm v }

@[simp]
theorem isometryEuclideanToAffineIsometry_apply {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) (hf : Isometry f)
    (x : EuclideanSpace ℝ (Fin d)) :
    isometryEuclideanToAffineIsometry f hf x = f x :=
  rfl

/-- Mapping every class of `Y : EquidistantSpacing I d` through an `Isometry f : ℝ^d → ℝ^m`
yields an `EquidistantSpacing I m`. -/
def EquidistantSpacing.mapIsometry {I d m : ℕ} (Y : EquidistantSpacing I d)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) (hf : Isometry f) :
    EquidistantSpacing I m where
  classes i := f '' Y.classes i
  isEquidistant := by
    rcases le_or_gt 2 I with hI2 | hI1
    · refine IsEquidistantSpacing.of_two_le hI2
        (fun i ↦ (Y.nonempty_classes i).image f) ?_
      rintro i j hij _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [← dist_eq_norm, hf.dist_eq x y, dist_eq_norm]
      exact Y.norm_sub_eq_one hij hx hy
    · have hIeq : I = 1 := by have := Y.one_le; omega
      let i0 : Fin I := ⟨0, Y.one_le⟩
      have hsub : Subsingleton (Fin I) := Fin.subsingleton_iff_le_one.mpr (by omega)
      refine IsEquidistantSpacing.of_eq_one hIeq
        (fun i ↦ (Y.nonempty_classes i).image f)
        (f (Y.center i0)) (Y.radius i0) (Y.radius_nonneg i0) (Y.radius_le_one i0) ?_
      rintro i _ ⟨y, hy, rfl⟩
      rw [hsub.elim i i0] at hy
      rw [← dist_eq_norm, hf.dist_eq y (Y.center i0), dist_eq_norm]
      exact Y.norm_sub_center_eq_radius hy

@[simp]
theorem EquidistantSpacing.mapIsometry_classes {I d m : ℕ} (Y : EquidistantSpacing I d)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) (hf : Isometry f) (i : Fin I) :
    (Y.mapIsometry f hf).classes i = f '' Y.classes i :=
  rfl

@[simp]
theorem EquidistantSpacing.mapIsometry_locus {I d m : ℕ} (Y : EquidistantSpacing I d)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) (hf : Isometry f) :
    (Y.mapIsometry f hf).locus = f '' Y.locus := by
  ext z
  simp only [EquidistantSpacing.mem_locus_iff, mapIsometry_classes, Set.mem_image]
  exact ⟨fun ⟨i, x, hx, hfx⟩ ↦ ⟨x, ⟨i, hx⟩, hfx⟩, fun ⟨x, ⟨i, hx⟩, hfx⟩ ↦ ⟨i, x, hx, hfx⟩⟩

/-- `mapIsometry` transports `classAffineSpan` via `AffineSubspace.map`. -/
theorem EquidistantSpacing.mapIsometry_classAffineSpan {I d m : ℕ} (Y : EquidistantSpacing I d)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) (hf : Isometry f) (i : Fin I) :
    (Y.mapIsometry f hf).classAffineSpan i =
      (Y.classAffineSpan i).map (isometryEuclideanToAffineIsometry f hf).toAffineMap := by
  rw [EquidistantSpacing.classAffineSpan_def, EquidistantSpacing.mapIsometry_classes]
  have himg : f '' Y.classes i =
      ⇑(isometryEuclideanToAffineIsometry f hf).toAffineMap '' Y.classes i := by
    ext z; simp
  rw [himg, ← AffineSubspace.map_span]
  rfl

/-- `mapIsometry` maps each center to `f (Y.center i)` and preserves every radius `Y.radius i`. -/
@[simp]
theorem EquidistantSpacing.mapIsometry_center {I d m : ℕ} (Y : EquidistantSpacing I d)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) (hf : Isometry f) (i : Fin I) :
    (Y.mapIsometry f hf).center i = f (Y.center i) := by
  refine ((Y.mapIsometry f hf).eq_center_and_radius_of_mem_classAffineSpan
    (c := f (Y.center i)) (r := Y.radius i) ?_ ?_).1.symm
  · rw [Y.mapIsometry_classAffineSpan f hf i]
    exact ⟨Y.center i, Y.center_mem_classAffineSpan i,
      isometryEuclideanToAffineIsometry_apply f hf (Y.center i)⟩
  · rintro _ ⟨y, hy, rfl⟩
    rw [← dist_eq_norm, hf.dist_eq y (Y.center i), dist_eq_norm]
    exact Y.norm_sub_center_eq_radius hy

@[simp]
theorem EquidistantSpacing.mapIsometry_radius {I d m : ℕ} (Y : EquidistantSpacing I d)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) (hf : Isometry f) (i : Fin I) :
    (Y.mapIsometry f hf).radius i = Y.radius i := by
  refine ((Y.mapIsometry f hf).eq_center_and_radius_of_mem_classAffineSpan
    (c := f (Y.center i)) (r := Y.radius i) ?_ ?_).2.symm
  · rw [Y.mapIsometry_classAffineSpan f hf i]
    exact ⟨Y.center i, Y.center_mem_classAffineSpan i,
      isometryEuclideanToAffineIsometry_apply f hf (Y.center i)⟩
  · rintro _ ⟨y, hy, rfl⟩
    rw [← dist_eq_norm, hf.dist_eq y (Y.center i), dist_eq_norm]
    exact Y.norm_sub_center_eq_radius hy

/-- `mapIsometry` preserves `HasGlueSite`, `glueSite`, `glueRadius`, and `extent`. -/
theorem EquidistantSpacing.mapIsometry_hasGlueSite {I d m : ℕ} (Y : EquidistantSpacing I d)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) (hf : Isometry f) :
    (Y.mapIsometry f hf).HasGlueSite ↔ Y.HasGlueSite := by
  rw [EquidistantSpacing.hasGlueSite_iff, EquidistantSpacing.hasGlueSite_iff]
  constructor
  · rintro ⟨c', r, hr0, hr1, hdist⟩
    let F := isometryEuclideanToAffineIsometry f hf
    let A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin m)) :=
      (affineSpan ℝ Y.locus).map F.toAffineMap
    have himg : f '' Y.locus = ⇑F.toAffineMap '' Y.locus := by ext z; simp [F]
    have hAeq : A = affineSpan ℝ (f '' Y.locus) := by
      rw [himg, ← AffineSubspace.map_span]
    let _ : Nonempty A :=
      ((Y.locus_nonempty.image f).mono (hAeq ▸ subset_affineSpan ℝ (f '' Y.locus))).to_subtype
    let p := affineProj A c'
    have hp_mem : p ∈ A := affineProj_mem A c'
    obtain ⟨c₀, _, hfc₀⟩ := hp_mem
    have hfc₀' : f c₀ = p := by simpa [F] using hfc₀
    have hc₀_dist : ∀ y ∈ Y.locus, ‖y - c₀‖ = ‖f Y.locus_nonempty.some - p‖ := by
      intro y hy
      have hpyth_y := norm_sub_sq_eq_norm_sub_affineProj_sq_add c'
        (hAeq ▸ mem_affineSpan ℝ (Set.mem_image_of_mem f hy))
      have hpyth_0 := norm_sub_sq_eq_norm_sub_affineProj_sq_add c'
        (hAeq ▸ mem_affineSpan ℝ (Set.mem_image_of_mem f Y.locus_nonempty.some_mem))
      have hdy := hdist (f y) (by rw [Y.mapIsometry_locus]; exact Set.mem_image_of_mem f hy)
      have hd0 := hdist (f Y.locus_nonempty.some)
        (by rw [Y.mapIsometry_locus]; exact Set.mem_image_of_mem f Y.locus_nonempty.some_mem)
      have hsub_y : ‖c' - f y‖ = r := by rw [norm_sub_rev]; exact hdy
      have hsub_0 : ‖c' - f Y.locus_nonempty.some‖ = r := by rw [norm_sub_rev]; exact hd0
      have hsq : ‖p - f y‖ ^ 2 = ‖p - f Y.locus_nonempty.some‖ ^ 2 := by
        change ‖c' - f y‖ ^ 2 =
            ‖c' - p‖ ^ 2 + ‖p - f y‖ ^ 2 at hpyth_y
        change ‖c' - f Y.locus_nonempty.some‖ ^ 2 =
            ‖c' - p‖ ^ 2 + ‖p - f Y.locus_nonempty.some‖ ^ 2 at hpyth_0
        rw [hsub_y] at hpyth_y
        rw [hsub_0] at hpyth_0
        linarith
      have hnorm_eq : ‖p - f y‖ = ‖p - f Y.locus_nonempty.some‖ :=
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      rw [← dist_eq_norm, ← hf.dist_eq y c₀, dist_eq_norm, hfc₀', norm_sub_rev,
        ← norm_sub_rev p (f Y.locus_nonempty.some)]
      exact hnorm_eq
    have hr'_le : ‖f Y.locus_nonempty.some - p‖ ≤ 1 := by
      have hpyth_0 := norm_sub_sq_eq_norm_sub_affineProj_sq_add c'
        (hAeq ▸ mem_affineSpan ℝ (Set.mem_image_of_mem f Y.locus_nonempty.some_mem))
      have hd0 := hdist (f Y.locus_nonempty.some)
        (by rw [Y.mapIsometry_locus]; exact Set.mem_image_of_mem f Y.locus_nonempty.some_mem)
      rw [norm_sub_rev] at hd0
      change ‖c' - f Y.locus_nonempty.some‖ ^ 2 =
          ‖c' - p‖ ^ 2 + ‖p - f Y.locus_nonempty.some‖ ^ 2 at hpyth_0
      rw [hd0] at hpyth_0
      have hsq_le : ‖f Y.locus_nonempty.some - p‖ ^ 2 ≤ 1 ^ 2 := by
        rw [norm_sub_rev]
        nlinarith [sq_nonneg ‖c' - p‖]
      nlinarith [norm_nonneg (f Y.locus_nonempty.some - p)]
    exact ⟨c₀, ‖f Y.locus_nonempty.some - p‖, norm_nonneg _, hr'_le, hc₀_dist⟩
  · rintro ⟨c, r, hr0, hr1, hdist⟩
    refine ⟨f c, r, hr0, hr1, ?_⟩
    rw [Y.mapIsometry_locus]
    rintro _ ⟨y, hy, rfl⟩
    rw [← dist_eq_norm, hf.dist_eq y c, dist_eq_norm]
    exact hdist y hy

theorem EquidistantSpacing.mapIsometry_glueSite {I d m : ℕ} (Y : EquidistantSpacing I d)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) (hf : Isometry f)
    (h : Y.HasGlueSite) :
    (Y.mapIsometry f hf).glueSite ((Y.mapIsometry_hasGlueSite f hf).mpr h) =
      f (Y.glueSite h) := by
  have h' := (Y.mapIsometry_hasGlueSite f hf).mpr h
  refine ((Y.mapIsometry f hf).eq_glueSite_and_glueRadius_of_mem_affineSpan h'
    (c := f (Y.glueSite h)) (r := Y.glueRadius h) ?_ ?_).1.symm
  · have himg : f '' Y.locus =
        ⇑(isometryEuclideanToAffineIsometry f hf).toAffineMap '' Y.locus := by
      ext z; simp
    have hA : affineSpan ℝ (Y.mapIsometry f hf).locus =
        (affineSpan ℝ Y.locus).map (isometryEuclideanToAffineIsometry f hf).toAffineMap := by
      rw [Y.mapIsometry_locus, himg, ← AffineSubspace.map_span]
    rw [hA]
    exact ⟨Y.glueSite h, Y.glueSite_mem_affineSpan_locus h,
      isometryEuclideanToAffineIsometry_apply f hf (Y.glueSite h)⟩
  · rw [Y.mapIsometry_locus]
    rintro _ ⟨y, hy, rfl⟩
    rw [← dist_eq_norm, hf.dist_eq y (Y.glueSite h), dist_eq_norm]
    exact Y.norm_sub_glueSite_eq_glueRadius h hy

theorem EquidistantSpacing.mapIsometry_glueRadius {I d m : ℕ} (Y : EquidistantSpacing I d)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) (hf : Isometry f)
    (h : Y.HasGlueSite) :
    (Y.mapIsometry f hf).glueRadius ((Y.mapIsometry_hasGlueSite f hf).mpr h) =
      Y.glueRadius h := by
  obtain ⟨y₀, hy₀⟩ := Y.locus_nonempty
  have h' := (Y.mapIsometry_hasGlueSite f hf).mpr h
  have hy₀' : f y₀ ∈ (Y.mapIsometry f hf).locus := by
    rw [Y.mapIsometry_locus]; exact Set.mem_image_of_mem f hy₀
  have h1 := (Y.mapIsometry f hf).norm_sub_glueSite_eq_glueRadius h' hy₀'
  rw [Y.mapIsometry_glueSite f hf h, ← dist_eq_norm, hf.dist_eq y₀ (Y.glueSite h), dist_eq_norm,
    Y.norm_sub_glueSite_eq_glueRadius h hy₀] at h1
  exact h1.symm

@[simp]
theorem EquidistantSpacing.mapIsometry_extent {I d m : ℕ} (Y : EquidistantSpacing I d)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) (hf : Isometry f) :
    (Y.mapIsometry f hf).extent = Y.extent := by
  classical
  by_cases h : Y.HasGlueSite
  · have h' := (Y.mapIsometry_hasGlueSite f hf).mpr h
    rw [Y.extent_eq_ofReal h, (Y.mapIsometry f hf).extent_eq_ofReal h',
      Y.mapIsometry_glueRadius f hf h]
  · have h' : ¬ (Y.mapIsometry f hf).HasGlueSite := by
      rwa [Y.mapIsometry_hasGlueSite f hf]
    rw [Y.extent_eq_top_iff.mpr h, (Y.mapIsometry f hf).extent_eq_top_iff.mpr h']

/-- An `Isometry f : ℝ^d → ℝ^m` preserves `finrank (vectorSpan ℝ S)` for every set `S ⊆ ℝ^d`. -/
theorem finrank_vectorSpan_image_of_isometry {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) (hf : Isometry f)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    Module.finrank ℝ (vectorSpan ℝ (f '' S)) = Module.finrank ℝ (vectorSpan ℝ S) := by
  let F := isometryEuclideanToAffineIsometry f hf
  have himg : f '' S = (fun x ↦ F.toAffineMap x) '' S := by ext z; simp [F]
  rw [himg, ← direction_affineSpan, ← direction_affineSpan]
  have hspan : affineSpan ℝ ((fun x ↦ F.toAffineMap x) '' S) =
      (affineSpan ℝ S).map F.toAffineMap := by
    rw [AffineSubspace.map_span]
  rw [hspan, AffineSubspace.map_direction]
  have hlin : F.toAffineMap.linear = F.linearIsometry.toLinearMap := F.linear_eq_linearIsometry
  rw [hlin]
  have hmap : Submodule.map F.linearIsometry.toLinearMap (affineSpan ℝ S).direction =
      LinearMap.range (F.linearIsometry.toLinearMap.comp (affineSpan ℝ S).direction.subtype) := by
    ext z
    simp [Submodule.mem_map, LinearMap.mem_range]
  have hinj :
      Function.Injective (F.linearIsometry.toLinearMap.comp (affineSpan ℝ S).direction.subtype) :=
    F.linearIsometry.injective.comp (affineSpan ℝ S).direction.injective_subtype
  rw [hmap, LinearMap.finrank_range_of_inj hinj]

/-- A spacing `Y : EquidistantSpacing I m` isometrically embeds into `ℝ^d` when there exists an
isometric map `φ : Y.locus → EuclideanSpace ℝ (Fin d)`. -/
def EquidistantSpacing.IsometricEmbedsInto {I m : ℕ} (Y : EquidistantSpacing I m) (d : ℕ) : Prop :=
  ∃ φ : Y.locus → EuclideanSpace ℝ (Fin d), Isometry φ

/-- An `EquidistantSpacing I m` embeds isometrically into `ℝ^d` if and only if
`Module.finrank ℝ (vectorSpan ℝ Y.locus) ≤ d`. -/
theorem EquidistantSpacing.isometricEmbedsInto_iff_finrank_le {I m d : ℕ}
    (Y : EquidistantSpacing I m) :
    Y.IsometricEmbedsInto d ↔ Module.finrank ℝ (vectorSpan ℝ Y.locus) ≤ d := by
  classical
  obtain ⟨x₀, hx₀⟩ := Y.locus_nonempty
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := vectorSpan ℝ Y.locus
  let k := Module.finrank ℝ W
  let bW : OrthonormalBasis (Fin k) ℝ W := stdOrthonormalBasis ℝ W
  constructor
  · rintro ⟨φ, hφ⟩
    have hinner : ∀ x y : Y.locus,
        ⟪φ x - φ ⟨x₀, hx₀⟩, φ y - φ ⟨x₀, hx₀⟩⟫_ℝ =
          ⟪(x : EuclideanSpace ℝ (Fin m)) - x₀, y - x₀⟫_ℝ := by
      intro x y
      have h1 := norm_sub_sq_real (φ x - φ ⟨x₀, hx₀⟩) (φ y - φ ⟨x₀, hx₀⟩)
      have h2 := norm_sub_sq_real ((x : EuclideanSpace ℝ (Fin m)) - x₀) (y - x₀)
      have hdx : ‖φ x - φ ⟨x₀, hx₀⟩‖ = ‖(x : EuclideanSpace ℝ (Fin m)) - x₀‖ := by
        have h := hφ.dist_eq x ⟨x₀, hx₀⟩
        change dist (φ x) (φ ⟨x₀, hx₀⟩) = dist (x : EuclideanSpace ℝ (Fin m)) x₀ at h
        simpa [dist_eq_norm] using h
      have hdy : ‖φ y - φ ⟨x₀, hx₀⟩‖ = ‖(y : EuclideanSpace ℝ (Fin m)) - x₀‖ := by
        have h := hφ.dist_eq y ⟨x₀, hx₀⟩
        change dist (φ y) (φ ⟨x₀, hx₀⟩) = dist (y : EuclideanSpace ℝ (Fin m)) x₀ at h
        simpa [dist_eq_norm] using h
      have hdxy : ‖(φ x - φ ⟨x₀, hx₀⟩) - (φ y - φ ⟨x₀, hx₀⟩)‖ =
          ‖((x : EuclideanSpace ℝ (Fin m)) - x₀) - (y - x₀)‖ := by
        have hs1 : (φ x - φ ⟨x₀, hx₀⟩) - (φ y - φ ⟨x₀, hx₀⟩) = φ x - φ y := by abel
        have hs2 : ((x : EuclideanSpace ℝ (Fin m)) - x₀) - (y - x₀) =
            (x : EuclideanSpace ℝ (Fin m)) - y := by abel
        rw [hs1, hs2]
        have h := hφ.dist_eq x y
        change dist (φ x) (φ y) = dist (x : EuclideanSpace ℝ (Fin m)) y at h
        simpa [dist_eq_norm] using h
      rw [hdx, hdy, hdxy] at h1
      linarith
    have hdiff_mem : ∀ u ∈ W,
        ∃ (r : ℕ) (a : Fin r → ℝ) (y : Fin r → Y.locus),
          u = ∑ j, a j • ((y j : EuclideanSpace ℝ (Fin m)) - x₀) := by
      intro u hu
      have hsp : Submodule.span ℝ
          (Set.range fun y : Y.locus ↦ (y : EuclideanSpace ℝ (Fin m)) - x₀) = W := by
        change _ = vectorSpan ℝ Y.locus
        rw [vectorSpan_eq_span_vsub_set_right ℝ hx₀]
        congr 1
        ext v
        simp only [Set.mem_range, Subtype.exists, vsub_eq_sub]
        exact ⟨fun ⟨y, hy, heq⟩ ↦ ⟨y, hy, heq⟩, fun ⟨y, hy, heq⟩ ↦ ⟨y, hy, heq⟩⟩
      rw [← hsp] at hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨y, rfl⟩
        exact ⟨1, ![1], ![y], by simp⟩
      · exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
      · rintro _ _ _ _ ⟨r₁, a₁, y₁, rfl⟩ ⟨r₂, a₂, y₂, rfl⟩
        refine ⟨r₁ + r₂, Fin.append a₁ a₂, Fin.append y₁ y₂, ?_⟩
        rw [Fin.sum_univ_add]
        congr 1
        · exact Finset.sum_congr rfl fun j _ ↦ by simp [Fin.append_left]
        · exact Finset.sum_congr rfl fun j _ ↦ by simp [Fin.append_right]
      · rintro c _ _ ⟨r, a, y, rfl⟩
        refine ⟨r, fun j ↦ c * a j, y, ?_⟩
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
    choose r_of a_of y_of h_of using fun i : Fin k ↦
      hdiff_mem (bW i : EuclideanSpace ℝ (Fin m)) (bW i).2
    let w : Fin k → EuclideanSpace ℝ (Fin d) :=
      fun i ↦ ∑ j, a_of i j • (φ (y_of i j) - φ ⟨x₀, hx₀⟩)
    have hgram : ∀ i j : Fin k,
        ⟪w i, w j⟫_ℝ = ⟪(bW i : EuclideanSpace ℝ (Fin m)), bW j⟫_ℝ := by
      intro i j
      calc ⟪w i, w j⟫_ℝ
          = ∑ t₁, ∑ t₂, a_of i t₁ * a_of j t₂ *
              ⟪φ (y_of i t₁) - φ ⟨x₀, hx₀⟩, φ (y_of j t₂) - φ ⟨x₀, hx₀⟩⟫_ℝ := by
            simp only [w, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
              RCLike.conj_to_real, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_congr rfl fun t₂ _ ↦ ?_
            ring
        _ = ∑ t₁, ∑ t₂, a_of i t₁ * a_of j t₂ *
              ⟪(y_of i t₁ : EuclideanSpace ℝ (Fin m)) - x₀,
               (y_of j t₂ : EuclideanSpace ℝ (Fin m)) - x₀⟫_ℝ := by
            refine Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_congr rfl fun t₂ _ ↦ ?_
            rw [hinner]
        _ = ⟪(bW i : EuclideanSpace ℝ (Fin m)), bW j⟫_ℝ := by
            rw [h_of i, h_of j]
            simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
              RCLike.conj_to_real, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_congr rfl fun t₂ _ ↦ ?_
            ring
    have hli : LinearIndependent ℝ w := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h0 : ⟪∑ j, c j • w j, w i⟫_ℝ = 0 := by rw [hc, inner_zero_left]
      rw [sum_inner] at h0
      have hterm : ∀ j, ⟪c j • w j, w i⟫_ℝ = if j = i then c i else 0 := fun j ↦ by
        rw [inner_smul_left, RCLike.conj_to_real, hgram j i]
        change c j * ⟪(bW j : W), bW i⟫_ℝ = _
        by_cases hji : j = i
        · subst hji; simp [bW.orthonormal.1 j]
        · simp [bW.orthonormal.2 hji, hji]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left] at h0
      exact h0
    simpa [W, k] using hli.fintype_card_le_finrank
  · intro hd
    have hk : k ≤ d := hd
    let emb : Fin k ↪ Fin d := ⟨Fin.castLE hk, Fin.castLE_injective hk⟩
    let φ : Y.locus → EuclideanSpace ℝ (Fin d) := fun y ↦
      ∑ i : Fin k,
        bW.repr ⟨(y : EuclideanSpace ℝ (Fin m)) - x₀,
          vsub_mem_vectorSpan ℝ y.2 hx₀⟩ i • EuclideanSpace.single (emb i) (1 : ℝ)
    refine ⟨φ, Isometry.of_dist_eq fun x y ↦ ?_⟩
    change dist (φ x) (φ y) = dist (x : EuclideanSpace ℝ (Fin m)) y
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : φ x - φ y = ∑ i : Fin k,
        bW.repr ⟨(x : EuclideanSpace ℝ (Fin m)) - y,
          vsub_mem_vectorSpan ℝ x.2 y.2⟩ i • EuclideanSpace.single (emb i) (1 : ℝ) := by
      simp only [φ, ← Finset.sum_sub_distrib, ← sub_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hvec : (⟨(x : EuclideanSpace ℝ (Fin m)) - x₀,
            vsub_mem_vectorSpan ℝ x.2 hx₀⟩ : W) -
          (⟨(y : EuclideanSpace ℝ (Fin m)) - x₀,
            vsub_mem_vectorSpan ℝ y.2 hx₀⟩ : W) =
          ⟨(x : EuclideanSpace ℝ (Fin m)) - y, vsub_mem_vectorSpan ℝ x.2 y.2⟩ := by
        ext k'; simp
      have hsub_repr : (bW.repr ⟨(x : EuclideanSpace ℝ (Fin m)) - x₀,
            vsub_mem_vectorSpan ℝ x.2 hx₀⟩).ofLp i -
          (bW.repr ⟨(y : EuclideanSpace ℝ (Fin m)) - x₀,
            vsub_mem_vectorSpan ℝ y.2 hx₀⟩).ofLp i =
          (bW.repr ⟨(x : EuclideanSpace ℝ (Fin m)) - y,
            vsub_mem_vectorSpan ℝ x.2 y.2⟩).ofLp i := by
        rw [← PiLp.sub_apply, ← map_sub, hvec]
      rw [hsub_repr]
    have hon_d : Orthonormal ℝ (fun i : Fin k ↦ (EuclideanSpace.single (emb i) (1 : ℝ) :
        EuclideanSpace ℝ (Fin d))) :=
      EuclideanSpace.orthonormal_single.comp emb emb.injective
    have hnorm_d : ‖φ x - φ y‖ ^ 2 =
        ∑ i : Fin k, (bW.repr ⟨(x : EuclideanSpace ℝ (Fin m)) - y,
          vsub_mem_vectorSpan ℝ x.2 y.2⟩ i) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hsub, hon_d.inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [sq]
    have hnorm_W : ‖(x : EuclideanSpace ℝ (Fin m)) - y‖ ^ 2 =
        ∑ i : Fin k, (bW.repr ⟨(x : EuclideanSpace ℝ (Fin m)) - y,
          vsub_mem_vectorSpan ℝ x.2 y.2⟩ i) ^ 2 := by
      let u : W := ⟨(x : EuclideanSpace ℝ (Fin m)) - y, vsub_mem_vectorSpan ℝ x.2 y.2⟩
      have hu_norm : ‖(x : EuclideanSpace ℝ (Fin m)) - y‖ = ‖u‖ := rfl
      rw [hu_norm, ← bW.repr.norm_map u, EuclideanSpace.real_norm_sq_eq]
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hnorm_d, hnorm_W]

/-- Characterization of the minimal isometric embedding dimension of an equidistant spacing as
`Module.finrank ℝ (vectorSpan ℝ Y.locus)`. -/
theorem EquidistantSpacing.isLeast_isometricEmbedsInto {I m : ℕ} (Y : EquidistantSpacing I m) :
    IsLeast {d : ℕ | Y.IsometricEmbedsInto d} (Module.finrank ℝ (vectorSpan ℝ Y.locus)) := by
  refine ⟨(Y.isometricEmbedsInto_iff_finrank_le).mpr le_rfl, fun d hd ↦ ?_⟩
  exact (Y.isometricEmbedsInto_iff_finrank_le).mp hd

/-! ### Section 3: General N-Way and Binary Gluings -/

/-- A spacing `Z : EquidistantSpacing K m` is an `N`-way gluing in `ℝ^m` of spacings
`Y k : EquidistantSpacing (I k) (n k)` (with `N ≥ 1` and `K = ∑ k, I k`) when there exist
isometries `f k : EuclideanSpace ℝ (Fin (n k)) → EuclideanSpace ℝ (Fin m)` and an equivalence
`σ : (k : Fin N) × Fin (I k) ≃ Fin K` sending class `(k, i)` to `f k '' (Y k).classes i`.
The paper's Definition `\ref{def:gluing}` phrases the ambient inclusion as an affine-subspace
embedding; by `isometryEuclideanToAffineIsometry`, every `Isometry` between real Euclidean
spaces is automatically an `AffineIsometry`. -/
def IsGluingIn {N : ℕ} (I n : Fin N → ℕ) (Y : ∀ k, EquidistantSpacing (I k) (n k))
    {K m : ℕ} (Z : EquidistantSpacing K m) : Prop :=
  ∃ (f : ∀ k, EuclideanSpace ℝ (Fin (n k)) → EuclideanSpace ℝ (Fin m))
    (σ : (k : Fin N) × Fin (I k) ≃ Fin K),
    (∀ k, Isometry (f k)) ∧
    (∀ k i, Z.classes (σ ⟨k, i⟩) = f k '' (Y k).classes i)

/-- A family `Y` is glueable in `ℝ^m` when there exists a gluing `Z : EquidistantSpacing K m`
with `K = ∑ k, I k`. -/
def AreGlueableFamilyIn {N : ℕ} (I n : Fin N → ℕ) (Y : ∀ k, EquidistantSpacing (I k) (n k))
    (m : ℕ) : Prop :=
  ∃ Z : EquidistantSpacing (∑ k, I k) m, IsGluingIn I n Y Z

/-- A family `Y` is glueable (in some Euclidean space `ℝ^m`) when `AreGlueableFamilyIn I n Y m`
holds for some `m`. -/
def AreGlueableFamily {N : ℕ} (I n : Fin N → ℕ) (Y : ∀ k, EquidistantSpacing (I k) (n k)) :
    Prop :=
  ∃ m, AreGlueableFamilyIn I n Y m

/-- Binary gluing predicate in `ℝ^m` for two spacings `Y₁ : EquidistantSpacing I₁ n₁` and
`Y₂ : EquidistantSpacing I₂ n₂`. -/
def IsBinaryGluingIn {I₁ n₁ I₂ n₂ m : ℕ}
    (Y₁ : EquidistantSpacing I₁ n₁) (Y₂ : EquidistantSpacing I₂ n₂)
    (Z : EquidistantSpacing (I₁ + I₂) m) : Prop :=
  ∃ (f₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin m))
    (f₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin m)),
    Isometry f₁ ∧ Isometry f₂ ∧
    (∀ i₁ : Fin I₁, Z.classes (finSumFinEquiv (Sum.inl i₁)) = f₁ '' Y₁.classes i₁) ∧
    (∀ i₂ : Fin I₂, Z.classes (finSumFinEquiv (Sum.inr i₂)) = f₂ '' Y₂.classes i₂)

/-- Two spacings `Y₁` and `Y₂` are glueable in `ℝ^m` when there exists a binary gluing
`Z : EquidistantSpacing (I₁ + I₂) m`. -/
def AreGlueableIn {I₁ n₁ I₂ n₂ : ℕ}
    (Y₁ : EquidistantSpacing I₁ n₁) (Y₂ : EquidistantSpacing I₂ n₂) (m : ℕ) : Prop :=
  ∃ Z : EquidistantSpacing (I₁ + I₂) m, IsBinaryGluingIn Y₁ Y₂ Z

/-- Two spacings `Y₁` and `Y₂` are glueable when they are glueable in some `ℝ^m`. -/
def AreGlueable {I₁ n₁ I₂ n₂ : ℕ}
    (Y₁ : EquidistantSpacing I₁ n₁) (Y₂ : EquidistantSpacing I₂ n₂) : Prop :=
  ∃ m, AreGlueableIn Y₁ Y₂ m

/-- Equivalence between binary gluing and the `N = 2` case of `IsGluingIn` (up to index
re-indexing). -/
theorem isBinaryGluingIn_implies_isGluingIn {I₁ n₁ I₂ n₂ m : ℕ}
    {Y₁ : EquidistantSpacing I₁ n₁} {Y₂ : EquidistantSpacing I₂ n₂}
    {Z : EquidistantSpacing (I₁ + I₂) m} (hZ : IsBinaryGluingIn Y₁ Y₂ Z) :
    IsGluingIn ![I₁, I₂] ![n₁, n₂]
      (Fin.cons Y₁ (Fin.cons Y₂ finZeroElim)) Z := by
  classical
  rcases hZ with ⟨f₁, f₂, hf₁, hf₂, hcls₁, hcls₂⟩
  let eFin : ((k : Fin 2) × Fin (![I₁, I₂] k)) ≃ Fin I₁ ⊕ Fin I₂ :=
    { toFun := fun ⟨k, i⟩ ↦ match k, i with
        | ⟨0, _⟩, i₁ => Sum.inl i₁
        | ⟨1, _⟩, i₂ => Sum.inr i₂
      invFun := fun s ↦ match s with
        | Sum.inl i₁ => ⟨0, i₁⟩
        | Sum.inr i₂ => ⟨1, i₂⟩
      left_inv := fun ⟨k, i⟩ ↦ by
        fin_cases k
        · rfl
        · rfl
      right_inv := fun s ↦ by
        rcases s with i₁ | i₂
        · rfl
        · rfl }
  let f : ∀ k : Fin 2,
      EuclideanSpace ℝ (Fin (![n₁, n₂] k)) → EuclideanSpace ℝ (Fin m) := fun k ↦
    match k with
    | ⟨0, _⟩ => f₁
    | ⟨1, _⟩ => f₂
  refine ⟨f, eFin.trans finSumFinEquiv, ?_, ?_⟩
  · intro k
    fin_cases k
    · exact hf₁
    · exact hf₂
  · intro k i
    fin_cases k
    · exact hcls₁ i
    · exact hcls₂ i

/-- Converse: an `N = 2` gluing induces a binary gluing in `ℝ^m` via `EquidistantSpacing.restrict`.
-/
theorem areGlueableIn_iff_areGlueableFamilyIn_two {I₁ n₁ I₂ n₂ m : ℕ}
    (Y₁ : EquidistantSpacing I₁ n₁) (Y₂ : EquidistantSpacing I₂ n₂) :
    AreGlueableIn Y₁ Y₂ m ↔
      AreGlueableFamilyIn ![I₁, I₂] ![n₁, n₂] (Fin.cons Y₁ (Fin.cons Y₂ finZeroElim)) m := by
  constructor
  · rintro ⟨Z, hZ⟩
    have hK : ∑ k : Fin 2, ![I₁, I₂] k = I₁ + I₂ := by simp [Fin.sum_univ_two]
    let e : Fin (∑ k : Fin 2, ![I₁, I₂] k) ≃ Fin (I₁ + I₂) := finCongr hK
    have h1 : 1 ≤ ∑ k : Fin 2, ![I₁, I₂] k := by have := Y₁.one_le; omega
    let Z' : EquidistantSpacing (∑ k : Fin 2, ![I₁, I₂] k) m := Z.restrict e.toEmbedding h1
    rcases isBinaryGluingIn_implies_isGluingIn hZ with ⟨f, σ, hf, hcls⟩
    refine ⟨Z', f, σ.trans e.symm, hf, fun k i ↦ ?_⟩
    simpa [Z', EquidistantSpacing.restrict_classes] using hcls k i
  · rintro ⟨Z, f, σ, hf, hcls⟩
    let toSum : Fin (I₁ + I₂) → Fin I₁ ⊕ Fin I₂ := finSumFinEquiv.symm
    let mapIdx : Fin (I₁ + I₂) → Fin (∑ k : Fin 2, ![I₁, I₂] k) := fun idx ↦
      match toSum idx with
      | Sum.inl i₁ => σ ⟨0, i₁⟩
      | Sum.inr i₂ => σ ⟨1, i₂⟩
    let eIdx : Fin (I₁ + I₂) ↪ Fin (∑ k : Fin 2, ![I₁, I₂] k) :=
      { toFun := mapIdx
        inj' := by
          intro a b hab
          have hσ : mapIdx a = mapIdx b := hab
          cases ha : toSum a with
          | inl i₁ =>
            cases hb : toSum b with
            | inl j₁ =>
              dsimp only [mapIdx] at hσ
              rw [ha, hb] at hσ
              have heq := σ.injective hσ
              have hi : i₁ = j₁ := by
                cases heq
                rfl
              exact finSumFinEquiv.symm.injective (by change toSum a = toSum b; rw [ha, hb, hi])
            | inr j₂ =>
              dsimp only [mapIdx] at hσ
              rw [ha, hb] at hσ
              have hk := congrArg Sigma.fst (σ.injective hσ)
              simp at hk
          | inr i₂ =>
            cases hb : toSum b with
            | inl j₁ =>
              dsimp only [mapIdx] at hσ
              rw [ha, hb] at hσ
              have hk := congrArg Sigma.fst (σ.injective hσ)
              simp at hk
            | inr j₂ =>
              dsimp only [mapIdx] at hσ
              rw [ha, hb] at hσ
              have heq := σ.injective hσ
              have hi : i₂ = j₂ := by
                cases heq
                rfl
              exact finSumFinEquiv.symm.injective (by change toSum a = toSum b; rw [ha, hb, hi]) }
    have h12 : 1 ≤ I₁ + I₂ := by have := Y₁.one_le; omega
    refine ⟨Z.restrict eIdx h12, f 0, f 1, hf 0, hf 1, ?_, ?_⟩
    · intro i₁
      change Z.classes (mapIdx (finSumFinEquiv (Sum.inl i₁))) = f 0 '' Y₁.classes i₁
      have harg : toSum (finSumFinEquiv (Sum.inl i₁)) = Sum.inl i₁ :=
        finSumFinEquiv.symm_apply_apply _
      dsimp only [mapIdx]
      rw [harg]
      exact hcls 0 i₁
    · intro i₂
      change Z.classes (mapIdx (finSumFinEquiv (Sum.inr i₂))) = f 1 '' Y₂.classes i₂
      have harg : toSum (finSumFinEquiv (Sum.inr i₂)) = Sum.inr i₂ :=
        finSumFinEquiv.symm_apply_apply _
      dsimp only [mapIdx]
      rw [harg]
      exact hcls 1 i₂

/-- Direct ambient-space gluing condition for two spacings `Y₁` and `Y₂` already embedded in the
same Euclidean space `ℝ^n`: every point in `Y₁.locus` is at unit distance from every point in
`Y₂.locus`. -/
def CanDirectGlue {I₁ I₂ n : ℕ}
    (Y₁ : EquidistantSpacing I₁ n) (Y₂ : EquidistantSpacing I₂ n) : Prop :=
  ∀ x ∈ Y₁.locus, ∀ y ∈ Y₂.locus, ‖x - y‖ = 1

/-- Direct gluing `Y₁ ∨ Y₂` in `ℝ^n` when `CanDirectGlue Y₁ Y₂` holds. -/
def directGlue {I₁ I₂ n : ℕ} (Y₁ : EquidistantSpacing I₁ n) (Y₂ : EquidistantSpacing I₂ n)
    (h : CanDirectGlue Y₁ Y₂) : EquidistantSpacing (I₁ + I₂) n where
  classes idx := Sum.elim Y₁.classes Y₂.classes (finSumFinEquiv.symm idx)
  isEquidistant := by
    have h2 : 2 ≤ I₁ + I₂ := by
      have := Y₁.one_le
      have := Y₂.one_le
      omega
    refine IsEquidistantSpacing.of_two_le h2 ?_ ?_
    · intro idx
      rcases finSumFinEquiv.symm idx with i₁ | i₂
      · exact Y₁.nonempty_classes i₁
      · exact Y₂.nonempty_classes i₂
    · intro idx₁ idx₂ hne x hx y hy
      cases h₁ : finSumFinEquiv.symm idx₁ with
      | inl i₁ =>
        rw [h₁, Sum.elim_inl] at hx
        cases h₂ : finSumFinEquiv.symm idx₂ with
        | inl j₁ =>
          rw [h₂, Sum.elim_inl] at hy
          have hij : i₁ ≠ j₁ := fun heq ↦ hne (finSumFinEquiv.symm.injective (by rw [h₁, h₂, heq]))
          exact Y₁.norm_sub_eq_one hij hx hy
        | inr j₂ =>
          rw [h₂, Sum.elim_inr] at hy
          exact h x (Y₁.classes_subset_locus i₁ hx) y (Y₂.classes_subset_locus j₂ hy)
      | inr i₂ =>
        rw [h₁, Sum.elim_inr] at hx
        cases h₂ : finSumFinEquiv.symm idx₂ with
        | inl j₁ =>
          rw [h₂, Sum.elim_inl] at hy
          rw [norm_sub_rev]
          exact h y (Y₁.classes_subset_locus j₁ hy) x (Y₂.classes_subset_locus i₂ hx)
        | inr j₂ =>
          rw [h₂, Sum.elim_inr] at hy
          have hij : i₂ ≠ j₂ := fun heq ↦ hne (finSumFinEquiv.symm.injective (by rw [h₁, h₂, heq]))
          exact Y₂.norm_sub_eq_one hij hx hy

theorem directGlue_classes_inl {I₁ I₂ n : ℕ}
    (Y₁ : EquidistantSpacing I₁ n) (Y₂ : EquidistantSpacing I₂ n)
    (h : CanDirectGlue Y₁ Y₂) (i₁ : Fin I₁) :
    (directGlue Y₁ Y₂ h).classes (finSumFinEquiv (Sum.inl i₁)) = Y₁.classes i₁ := by
  simp [directGlue]

theorem directGlue_classes_inr {I₁ I₂ n : ℕ}
    (Y₁ : EquidistantSpacing I₁ n) (Y₂ : EquidistantSpacing I₂ n)
    (h : CanDirectGlue Y₁ Y₂) (i₂ : Fin I₂) :
    (directGlue Y₁ Y₂ h).classes (finSumFinEquiv (Sum.inr i₂)) = Y₂.classes i₂ := by
  simp [directGlue]

@[simp]
theorem directGlue_classes_castAdd {I₁ I₂ n : ℕ}
    (Y₁ : EquidistantSpacing I₁ n) (Y₂ : EquidistantSpacing I₂ n)
    (h : CanDirectGlue Y₁ Y₂) (i₁ : Fin I₁) :
    (directGlue Y₁ Y₂ h).classes (Fin.castAdd I₂ i₁) = Y₁.classes i₁ := by
  rw [← finSumFinEquiv_apply_left, directGlue_classes_inl]

@[simp]
theorem directGlue_classes_natAdd {I₁ I₂ n : ℕ}
    (Y₁ : EquidistantSpacing I₁ n) (Y₂ : EquidistantSpacing I₂ n)
    (h : CanDirectGlue Y₁ Y₂) (i₂ : Fin I₂) :
    (directGlue Y₁ Y₂ h).classes (Fin.natAdd I₁ i₂) = Y₂.classes i₂ := by
  rw [← finSumFinEquiv_apply_right, directGlue_classes_inr]

@[simp]
theorem directGlue_locus {I₁ I₂ n : ℕ}
    (Y₁ : EquidistantSpacing I₁ n) (Y₂ : EquidistantSpacing I₂ n)
    (h : CanDirectGlue Y₁ Y₂) :
    (directGlue Y₁ Y₂ h).locus = Y₁.locus ∪ Y₂.locus := by
  ext z
  simp only [EquidistantSpacing.mem_locus_iff, directGlue, Set.mem_union]
  constructor
  · rintro ⟨idx, hz⟩
    cases hidx : finSumFinEquiv.symm idx with
    | inl i₁ => rw [hidx, Sum.elim_inl] at hz; exact Or.inl ⟨i₁, hz⟩
    | inr i₂ => rw [hidx, Sum.elim_inr] at hz; exact Or.inr ⟨i₂, hz⟩
  · rintro (⟨i₁, hz⟩ | ⟨i₂, hz⟩)
    · refine ⟨finSumFinEquiv (Sum.inl i₁), ?_⟩
      simpa using hz
    · refine ⟨finSumFinEquiv (Sum.inr i₂), ?_⟩
      simpa using hz

/-- A direct gluing `directGlue Y₁ Y₂ h` is a binary gluing of `Y₁` and `Y₂` via `id` maps. -/
theorem isBinaryGluingIn_directGlue {I₁ I₂ n : ℕ}
    (Y₁ : EquidistantSpacing I₁ n) (Y₂ : EquidistantSpacing I₂ n)
    (h : CanDirectGlue Y₁ Y₂) :
    IsBinaryGluingIn Y₁ Y₂ (directGlue Y₁ Y₂ h) := by
  refine ⟨id, id, isometry_id, isometry_id, ?_, ?_⟩
  · intro i₁; simp [directGlue]
  · intro i₂; simp [directGlue]

/-- Every binary gluing in `ℝ^m` yields isometric copies of `Y₁` and `Y₂` satisfying
`CanDirectGlue`, and is equal to their `directGlue`. -/
theorem IsBinaryGluingIn.exists_directGlue {I₁ n₁ I₂ n₂ m : ℕ}
    {Y₁ : EquidistantSpacing I₁ n₁} {Y₂ : EquidistantSpacing I₂ n₂}
    {Z : EquidistantSpacing (I₁ + I₂) m} (hZ : IsBinaryGluingIn Y₁ Y₂ Z) :
    ∃ (f₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin m))
      (f₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin m))
      (hf₁ : Isometry f₁) (hf₂ : Isometry f₂)
      (hcd : CanDirectGlue (Y₁.mapIsometry f₁ hf₁) (Y₂.mapIsometry f₂ hf₂)),
      Z = directGlue (Y₁.mapIsometry f₁ hf₁) (Y₂.mapIsometry f₂ hf₂) hcd := by
  rcases hZ with ⟨f₁, f₂, hf₁, hf₂, h1, h2⟩
  have hcd : CanDirectGlue (Y₁.mapIsometry f₁ hf₁) (Y₂.mapIsometry f₂ hf₂) := by
    rintro x hx y hy
    rw [EquidistantSpacing.mapIsometry_locus, Set.mem_image] at hx hy
    obtain ⟨x₀, hx₀, rfl⟩ := hx
    obtain ⟨y₀, hy₀, rfl⟩ := hy
    rw [EquidistantSpacing.mem_locus_iff] at hx₀ hy₀
    obtain ⟨i₁, hx₀⟩ := hx₀
    obtain ⟨i₂, hy₀⟩ := hy₀
    have hne : finSumFinEquiv (Sum.inl i₁) ≠ finSumFinEquiv (Sum.inr i₂) := by
      intro heq
      have := finSumFinEquiv.injective heq
      cases this
    have hx' : f₁ x₀ ∈ Z.classes (finSumFinEquiv (Sum.inl i₁)) := by
      rw [h1 i₁]; exact Set.mem_image_of_mem f₁ hx₀
    have hy' : f₂ y₀ ∈ Z.classes (finSumFinEquiv (Sum.inr i₂)) := by
      rw [h2 i₂]; exact Set.mem_image_of_mem f₂ hy₀
    exact Z.norm_sub_eq_one hne hx' hy'
  refine ⟨f₁, f₂, hf₁, hf₂, hcd, ?_⟩
  ext idx z
  rcases hidx : finSumFinEquiv.symm idx with i₁ | i₂
  · have hidx' : idx = finSumFinEquiv (Sum.inl i₁) :=
      finSumFinEquiv.symm.injective (by simp [hidx])
    subst hidx'
    rw [h1 i₁, directGlue_classes_inl, EquidistantSpacing.mapIsometry_classes]
  · have hidx' : idx = finSumFinEquiv (Sum.inr i₂) :=
      finSumFinEquiv.symm.injective (by simp [hidx])
    subst hidx'
    rw [h2 i₂, directGlue_classes_inr, EquidistantSpacing.mapIsometry_classes]

/-- Remark 2.4.2, binary case:
recoloring the classes of a binary gluing `Z` of `Y₁` and `Y₂` into two superclasses
(`0` for all `Y₁`-classes and `1` for all `Y₂`-classes) produces a two-class equidistant spacing
whose centers and radii are precisely the glue sites and glue radii of the embedded `Y₁` and `Y₂`
(which exist automatically). -/
theorem IsBinaryGluingIn.recolor_two_glueSite_and_radius {I₁ n₁ I₂ n₂ m : ℕ}
    {Y₁ : EquidistantSpacing I₁ n₁} {Y₂ : EquidistantSpacing I₂ n₂}
    {Z : EquidistantSpacing (I₁ + I₂) m} (hZ : IsBinaryGluingIn Y₁ Y₂ Z) :
    ∃ (f₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin m))
      (f₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin m))
      (_hf₁ : Isometry f₁) (_hf₂ : Isometry f₂)
      (h₁ : Y₁.HasGlueSite) (h₂ : Y₂.HasGlueSite),
      let p : Fin 2 → Set (Fin (I₁ + I₂)) :=
        ![finSumFinEquiv '' (Set.range Sum.inl), finSumFinEquiv '' (Set.range Sum.inr)]
      have hp : (∀ j, (p j).Nonempty) ∧ Pairwise (Disjoint on p) ∧ (⋃ j, p j) = Set.univ := by
        refine ⟨?_, ?_, ?_⟩
        · intro j
          fin_cases j
          · refine ⟨finSumFinEquiv (Sum.inl ⟨0, Y₁.one_le⟩), ?_⟩
            exact Set.mem_image_of_mem finSumFinEquiv ⟨⟨0, Y₁.one_le⟩, rfl⟩
          · refine ⟨finSumFinEquiv (Sum.inr ⟨0, Y₂.one_le⟩), ?_⟩
            exact Set.mem_image_of_mem finSumFinEquiv ⟨⟨0, Y₂.one_le⟩, rfl⟩
        · intro a b hab
          fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
          all_goals
            rw [Function.onFun, Set.disjoint_left]
            rintro idx ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, heq⟩
            rcases hs₁ with ⟨i, rfl⟩
            rcases hs₂ with ⟨j, rfl⟩
            have h' := finSumFinEquiv.injective heq
            cases h'
        · ext idx
          simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
          rcases hidx : finSumFinEquiv.symm idx with i₁ | i₂
          · refine ⟨0, ?_⟩
            have heq : idx = finSumFinEquiv (Sum.inl i₁) :=
              finSumFinEquiv.symm.injective (by simp [hidx])
            rw [heq]
            exact Set.mem_image_of_mem finSumFinEquiv ⟨i₁, rfl⟩
          · refine ⟨1, ?_⟩
            have heq : idx = finSumFinEquiv (Sum.inr i₂) :=
              finSumFinEquiv.symm.injective (by simp [hidx])
            rw [heq]
            exact Set.mem_image_of_mem finSumFinEquiv ⟨i₂, rfl⟩
      let Z₂ := Z.recolor p (le_refl 2) hp
      Z₂.center 0 = f₁ (Y₁.glueSite h₁) ∧
      Z₂.radius 0 = Y₁.glueRadius h₁ ∧
      Z₂.center 1 = f₂ (Y₂.glueSite h₂) ∧
      Z₂.radius 1 = Y₂.glueRadius h₂ := by
  obtain ⟨f₁, f₂, hf₁, hf₂, hcd, rfl⟩ := hZ.exists_directGlue
  let Y₁' := Y₁.mapIsometry f₁ hf₁
  let Y₂' := Y₂.mapIsometry f₂ hf₂
  obtain ⟨y₂, hy₂⟩ := Y₂'.locus_nonempty
  obtain ⟨y₁, hy₁⟩ := Y₁'.locus_nonempty
  have h₁' : Y₁'.HasGlueSite :=
    Y₁'.hasGlueSite_of_forall_norm_sub_eq zero_le_one le_rfl
      (fun x hx ↦ hcd x hx y₂ hy₂)
  have h₂' : Y₂'.HasGlueSite :=
    Y₂'.hasGlueSite_of_forall_norm_sub_eq zero_le_one le_rfl
      (fun y hy ↦ by rw [norm_sub_rev]; exact hcd y₁ hy₁ y hy)
  have h₁ : Y₁.HasGlueSite := (Y₁.mapIsometry_hasGlueSite f₁ hf₁).mp h₁'
  have h₂ : Y₂.HasGlueSite := (Y₂.mapIsometry_hasGlueSite f₂ hf₂).mp h₂'
  refine ⟨f₁, f₂, hf₁, hf₂, h₁, h₂, ?_⟩
  intro p hp Z₂
  have hcls0 : Z₂.classes 0 = Y₁'.locus := by
    ext z
    simp only [Z₂, EquidistantSpacing.recolor_classes, p, Matrix.cons_val_zero, Set.mem_iUnion,
      Set.mem_image, Set.mem_range, exists_exists_eq_and, EquidistantSpacing.mem_locus_iff, Y₁']
    constructor
    · rintro ⟨_, ⟨i₁, rfl⟩, hz⟩
      rw [directGlue_classes_inl] at hz
      exact ⟨i₁, hz⟩
    · rintro ⟨i₁, hz⟩
      refine ⟨_, ⟨i₁, rfl⟩, ?_⟩
      rwa [directGlue_classes_inl]
  have hcls1 : Z₂.classes 1 = Y₂'.locus := by
    ext z
    simp only [Z₂, EquidistantSpacing.recolor_classes, p, Matrix.cons_val_one,
      Matrix.cons_val_zero, Set.mem_iUnion, Set.mem_image, Set.mem_range, exists_exists_eq_and,
      EquidistantSpacing.mem_locus_iff, Y₂']
    constructor
    · rintro ⟨_, ⟨i₂, rfl⟩, hz⟩
      rw [directGlue_classes_inr] at hz
      exact ⟨i₂, hz⟩
    · rintro ⟨i₂, hz⟩
      refine ⟨_, ⟨i₂, rfl⟩, ?_⟩
      rwa [directGlue_classes_inr]
  have hc0 : Z₂.center 0 = Y₁'.glueSite h₁' ∧ Z₂.radius 0 = Y₁'.glueRadius h₁' := by
    have h := Z₂.eq_center_and_radius_of_mem_classAffineSpan (i := 0)
      (c := Y₁'.glueSite h₁') (r := Y₁'.glueRadius h₁')
      (by rw [EquidistantSpacing.classAffineSpan_def, hcls0]
          exact Y₁'.glueSite_mem_affineSpan_locus h₁')
      (fun y hy ↦ by rw [hcls0] at hy; exact Y₁'.norm_sub_glueSite_eq_glueRadius h₁' hy)
    exact ⟨h.1.symm, h.2.symm⟩
  have hc1 : Z₂.center 1 = Y₂'.glueSite h₂' ∧ Z₂.radius 1 = Y₂'.glueRadius h₂' := by
    have h := Z₂.eq_center_and_radius_of_mem_classAffineSpan (i := 1)
      (c := Y₂'.glueSite h₂') (r := Y₂'.glueRadius h₂')
      (by rw [EquidistantSpacing.classAffineSpan_def, hcls1]
          exact Y₂'.glueSite_mem_affineSpan_locus h₂')
      (fun y hy ↦ by rw [hcls1] at hy; exact Y₂'.norm_sub_glueSite_eq_glueRadius h₂' hy)
    exact ⟨h.1.symm, h.2.symm⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hc0.1]; exact Y₁.mapIsometry_glueSite f₁ hf₁ h₁
  · rw [hc0.2]; exact Y₁.mapIsometry_glueRadius f₁ hf₁ h₁
  · rw [hc1.1]; exact Y₂.mapIsometry_glueSite f₂ hf₂ h₂
  · rw [hc1.2]; exact Y₂.mapIsometry_glueRadius f₂ hf₂ h₂

/-- Remark 2.4.2, general `N`-way case:
for `2 ≤ N`, recoloring an `N`-way gluing `Z` by collapsing all classes of `Y k` into class `k`
produces an `N`-class spacing whose center `k` is `f k ((Y k).glueSite hk)` and whose radius `k`
is `(Y k).glueRadius hk`. -/
theorem IsGluingIn.recolor_N_glueSite_and_radius {N : ℕ} (hN : 2 ≤ N)
    {I n : Fin N → ℕ} {Y : ∀ k, EquidistantSpacing (I k) (n k)}
    {K m : ℕ} {Z : EquidistantSpacing K m} (hZ : IsGluingIn I n Y Z) :
    ∃ (f : ∀ k, EuclideanSpace ℝ (Fin (n k)) → EuclideanSpace ℝ (Fin m))
      (σ : (k : Fin N) × Fin (I k) ≃ Fin K)
      (_hf : ∀ k, Isometry (f k))
      (hgs : ∀ k, (Y k).HasGlueSite),
      let p : Fin N → Set (Fin K) := fun k ↦ {idx | (σ.symm idx).1 = k}
      have hp : (∀ k, (p k).Nonempty) ∧ Pairwise (Disjoint on p) ∧ (⋃ k, p k) = Set.univ := by
        refine ⟨?_, ?_, ?_⟩
        · intro k
          refine ⟨σ ⟨k, ⟨0, (Y k).one_le⟩⟩, ?_⟩
          simp [p]
        · intro a b hab
          rw [Function.onFun, Set.disjoint_left]
          intro idx ha hb
          exact hab (ha.symm.trans hb)
        · ext idx
          simp [p]
      let ZN := Z.recolor p hN hp
      (∀ k, Z.classes (σ ⟨k, ⟨0, (Y k).one_le⟩⟩) = f k '' (Y k).classes ⟨0, (Y k).one_le⟩) ∧
      (∀ k, ZN.center k = f k ((Y k).glueSite (hgs k))) ∧
      (∀ k, ZN.radius k = (Y k).glueRadius (hgs k)) := by
  rcases hZ with ⟨f, σ, hf, hcls⟩
  have hgs : ∀ k, (Y k).HasGlueSite := by
    intro k
    have hk' : ∃ j : Fin N, j ≠ k := by
      rcases eq_or_ne k ⟨0, by omega⟩ with rfl | hk0
      · exact ⟨⟨1, by omega⟩, by simp⟩
      · exact ⟨⟨0, by omega⟩, hk0.symm⟩
    obtain ⟨j, hjk⟩ := hk'
    obtain ⟨y₀, hy₀⟩ := (Y j).nonempty_classes ⟨0, (Y j).one_le⟩
    have hy₀Z : f j y₀ ∈ Z.classes (σ ⟨j, ⟨0, (Y j).one_le⟩⟩) := by
      rw [hcls j ⟨0, (Y j).one_le⟩]; exact Set.mem_image_of_mem (f j) hy₀
    have hne : ∀ i : Fin (I k), σ ⟨k, i⟩ ≠ σ ⟨j, ⟨0, (Y j).one_le⟩⟩ := by
      intro i heq
      exact hjk (congrArg Sigma.fst (σ.injective heq)).symm
    have hY' : ((Y k).mapIsometry (f k) (hf k)).HasGlueSite := by
      refine ((Y k).mapIsometry (f k) (hf k)).hasGlueSite_of_forall_norm_sub_eq
        (c := f j y₀) (r := 1) zero_le_one le_rfl ?_
      intro x hx
      rw [EquidistantSpacing.mapIsometry_locus, Set.mem_image] at hx
      obtain ⟨x₀, hx₀, rfl⟩ := hx
      rw [EquidistantSpacing.mem_locus_iff] at hx₀
      obtain ⟨i, hx₀⟩ := hx₀
      have hxZ : f k x₀ ∈ Z.classes (σ ⟨k, i⟩) := by
        rw [hcls k i]; exact Set.mem_image_of_mem (f k) hx₀
      exact Z.norm_sub_eq_one (hne i) hxZ hy₀Z
    exact ((Y k).mapIsometry_hasGlueSite (f k) (hf k)).mp hY'
  refine ⟨f, σ, hf, hgs, ?_⟩
  intro p hp ZN
  have hclsk : ∀ k, ZN.classes k = ((Y k).mapIsometry (f k) (hf k)).locus := by
    intro k
    ext z
    simp only [ZN, EquidistantSpacing.recolor_classes, p, Set.mem_iUnion, Set.mem_ofPred_eq,
      EquidistantSpacing.mapIsometry_locus, Set.mem_image, EquidistantSpacing.mem_locus_iff]
    constructor
    · rintro ⟨idx, hk_eq, hz⟩
      rcases hsym : σ.symm idx with ⟨k', i⟩
      rw [hsym] at hk_eq
      subst hk_eq
      have hidx : idx = σ ⟨k', i⟩ := σ.symm.injective (by simp [hsym])
      rw [hidx, hcls k' i] at hz
      rcases hz with ⟨x, hx, rfl⟩
      exact ⟨x, ⟨i, hx⟩, rfl⟩
    · rintro ⟨x, ⟨i, hx⟩, rfl⟩
      refine ⟨σ ⟨k, i⟩, by simp, ?_⟩
      rw [hcls k i]
      exact Set.mem_image_of_mem (f k) hx
  have hcr : ∀ k, ZN.center k = f k ((Y k).glueSite (hgs k)) ∧
      ZN.radius k = (Y k).glueRadius (hgs k) := by
    intro k
    let Y' := (Y k).mapIsometry (f k) (hf k)
    have hY' : Y'.HasGlueSite := ((Y k).mapIsometry_hasGlueSite (f k) (hf k)).mpr (hgs k)
    have h := ZN.eq_center_and_radius_of_mem_classAffineSpan (i := k)
      (c := Y'.glueSite hY') (r := Y'.glueRadius hY')
      (by
        rw [EquidistantSpacing.classAffineSpan_def, hclsk k]
        exact Y'.glueSite_mem_affineSpan_locus hY')
      (fun y hy ↦ by rw [hclsk k] at hy; exact Y'.norm_sub_glueSite_eq_glueRadius hY' hy)
    refine ⟨?_, ?_⟩
    · rw [← h.1]; exact (Y k).mapIsometry_glueSite (f k) (hf k) (hgs k)
    · rw [← h.2]; exact (Y k).mapIsometry_glueRadius (f k) (hf k) (hgs k)
  exact ⟨fun k ↦ hcls k ⟨0, (Y k).one_le⟩, fun k ↦ (hcr k).1, fun k ↦ (hcr k).2⟩

end Papers.arxiv_2602_18440

end
