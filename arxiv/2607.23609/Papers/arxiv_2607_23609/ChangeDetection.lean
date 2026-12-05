module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristiano Tamborrino, "Random Indexing for
   Image Change Detection: A Distance-Threshold Vocabulary Approach", arXiv:2607.23609 (v1),
   https://arxiv.org/abs/2607.23609v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2607_23609.LeaderVocabulary

import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Spatial Context Accumulation, Cosine Change Score, CVA Baseline, and Otsu Thresholding

Formalizes the spatial context-accumulation operator, cosine-distance change score, end-to-end
change-score stability under bounded radiometric perturbations, per-date per-band spectral
standardization, Change Vector Analysis (CVA) baseline, and Otsu's between-class variance
thresholding criterion.

## Main declarations

- `spatialWindow`, `mem_spatialWindow_self`, `spatialWindow_card_pos`: square spatial
  neighbourhood `N(i)` of radius `r` centred on pixel `i` in an `H × W` image grid.
- `contextVector`, `contextVector_eq_of_eq_on`, `contextVector_eq_const_of_uniform`:
  neighbourhood-averaged random index vector `v_i^t`.
- `cosineSimilarity`, `cosineDistance`, `cosineSimilarity_mem_Icc`, `cosineDistance_mem_Icc`,
  `cosineDistance_self`, `cosineDistance_zero_left`: cosine similarity and cosine distance on real
  inner product spaces, including Cauchy–Schwarz bounds and the degenerate zero-vector case.
- `riChangeScore`, `riChangeScore_eq_zero_of_stability`: cosine-distance change score `δ_i`
  between bi-temporal context vectors and end-to-end zero-change theorem whenever all pixels in
  `N(i)` lie within the leader-clustering stability radius.
- `bandMean`, `bandStd`, `standardizeImage`, `standardizeImage_add_const`: per-date per-band
  standardization and exact invariance under constant per-band radiometric offsets.
- `cvaScore`, `smoothedCvaScore`, `smoothedCvaScore_nonneg`, `smoothedCvaScore_eq_zero_iff`:
  unsmoothed and window-smoothed Change Vector Analysis change scores.
- `otsuBackground`, `otsuForeground`, `otsuBetweenVariance`, `otsuBetweenVariance_nonneg`,
  `otsu_partition_invariant_of_strictMono`: Otsu's between-class variance criterion and exact
  partition invariance under strictly increasing transformations.

## Source correspondence

- `arXiv:2607.23609v1`, Section 3.1: image grid `Fin H × Fin W → EuclideanSpace ℝ (Fin B)`.
- `arXiv:2607.23609v1`, Section 3.2.1 & Section 4.2: `bandMean`, `bandStd`, `standardizeImage`,
  `standardizeImage_add_const`, `cvaScore`, `smoothedCvaScore`.
- `arXiv:2607.23609v1`, Section 3.3 & Section 3.4: `spatialWindow`, `contextVector`,
  `cosineSimilarity`, `cosineDistance`, `riChangeScore`, `riChangeScore_eq_zero_of_stability`.
- `arXiv:2607.23609v1`, Section 3.3 & Section 4.8:
  `otsuBackground`, `otsuForeground`, `otsuBetweenVariance`,
  `otsu_partition_invariant_of_strictMono`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_23609

section SpatialContextAndCosineScore

/-- Square spatial neighbourhood `N(i)` of Chebyshev radius `r` centred on pixel `i` in an
`H × W` image grid. -/
def spatialWindow (H W r : ℕ) (i : Fin H × Fin W) : Finset (Fin H × Fin W) :=
  Finset.univ.filter fun j : Fin H × Fin W ↦
    Int.natAbs ((j.1 : ℤ) - (i.1 : ℤ)) ≤ r ∧ Int.natAbs ((j.2 : ℤ) - (i.2 : ℤ)) ≤ r

/-- Every pixel `i` belongs to its own spatial neighbourhood `spatialWindow H W r i`. -/
theorem mem_spatialWindow_self (H W r : ℕ) (i : Fin H × Fin W) :
    i ∈ spatialWindow H W r i := by
  simp [spatialWindow]

/-- Every spatial neighbourhood `spatialWindow H W r i` is nonempty. -/
theorem spatialWindow_nonempty (H W r : ℕ) (i : Fin H × Fin W) :
    (spatialWindow H W r i).Nonempty :=
  ⟨i, mem_spatialWindow_self H W r i⟩

/-- Every spatial neighbourhood `spatialWindow H W r i` has strictly positive cardinality. -/
theorem spatialWindow_card_pos (H W r : ℕ) (i : Fin H × Fin W) :
    0 < (spatialWindow H W r i).card :=
  Finset.card_pos.mpr (spatialWindow_nonempty H W r i)

/-- Spatial context vector `v_i^t = |N(i)|⁻¹ ∑_{j ∈ N(i)} r_{m(j)}` obtained by averaging the
assigned prototype random index vectors over the spatial window around `i`. -/
noncomputable def contextVector {H W M d : ℕ} (r : ℕ)
    (vec : Fin M → EuclideanSpace ℝ (Fin d))
    (m : Fin H × Fin W → Fin M) (i : Fin H × Fin W) :
    EuclideanSpace ℝ (Fin d) :=
  (((spatialWindow H W r i).card : ℝ))⁻¹ • ∑ j ∈ spatialWindow H W r i, vec (m j)

/-- Context vectors agree at pixel `i` whenever the prototype assignments `m₁` and `m₂` agree
on `spatialWindow H W r i`. -/
theorem contextVector_eq_of_eq_on {H W M d : ℕ} (r : ℕ)
    (vec : Fin M → EuclideanSpace ℝ (Fin d))
    {m₁ m₂ : Fin H × Fin W → Fin M} {i : Fin H × Fin W}
    (h : ∀ j ∈ spatialWindow H W r i, m₁ j = m₂ j) :
    contextVector r vec m₁ i = contextVector r vec m₂ i := by
  simp only [contextVector]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [h j hj]

/-- If every pixel in `spatialWindow H W r i` is assigned the same prototype `c`, then the
context vector at `i` equals `vec c`. -/
theorem contextVector_eq_const_of_uniform {H W M d : ℕ} (r : ℕ)
    (vec : Fin M → EuclideanSpace ℝ (Fin d))
    {m : Fin H × Fin W → Fin M} {i : Fin H × Fin W} {c : Fin M}
    (h : ∀ j ∈ spatialWindow H W r i, m j = c) :
    contextVector r vec m i = vec c := by
  simp only [contextVector]
  have hsum : ∑ j ∈ spatialWindow H W r i, vec (m j) =
      ((spatialWindow H W r i).card : ℝ) • vec c := by
    calc
      ∑ j ∈ spatialWindow H W r i, vec (m j)
        = ∑ _j ∈ spatialWindow H W r i, vec c :=
          Finset.sum_congr rfl fun j hj ↦ by rw [h j hj]
      _ = (spatialWindow H W r i).card • vec c := by simp
      _ = ((spatialWindow H W r i).card : ℝ) • vec c :=
          (Nat.cast_smul_eq_nsmul ℝ _ _).symm
  rw [hsum, smul_smul]
  have hne : ((spatialWindow H W r i).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (spatialWindow_card_pos H W r i).ne'
  rw [inv_mul_cancel₀ hne, one_smul]

/-- Cosine similarity `⟪u, v⟫ / (‖u‖ * ‖v‖)` between two vectors in a real inner product space. -/
noncomputable def cosineSimilarity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) : ℝ :=
  inner ℝ u v / (‖u‖ * ‖v‖)

/-- Cosine distance `1 - cosineSimilarity u v` between two vectors in a real inner product
space. -/
noncomputable def cosineDistance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) : ℝ :=
  1 - cosineSimilarity u v

/-- Cosine similarity lies in `[-1, 1]` for all vectors `u, v` by the Cauchy–Schwarz inequality. -/
theorem cosineSimilarity_mem_Icc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) :
    cosineSimilarity u v ∈ Set.Icc (-1 : ℝ) 1 := by
  by_cases hu : u = 0
  · subst hu
    simp [cosineSimilarity]
  by_cases hv : v = 0
  · subst hv
    simp [cosineSimilarity]
  have hpos : 0 < ‖u‖ * ‖v‖ := mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)
  have hcs : |inner ℝ u v| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
  rw [Set.mem_Icc, cosineSimilarity, le_div_iff₀ hpos, div_le_iff₀ hpos]
  rcases abs_le.mp hcs with ⟨h1, h2⟩
  constructor <;> linarith

/-- Cosine distance lies in `[0, 2]` for all vectors `u, v`. -/
theorem cosineDistance_mem_Icc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) :
    cosineDistance u v ∈ Set.Icc (0 : ℝ) 2 := by
  obtain ⟨h1, h2⟩ := cosineSimilarity_mem_Icc u v
  rw [Set.mem_Icc, cosineDistance]
  constructor <;> linarith

/-- Any non-zero vector has self-similarity `1` and self-distance `0`. -/
theorem cosineDistance_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} (hu : u ≠ 0) :
    cosineSimilarity u u = 1 ∧ cosineDistance u u = 0 := by
  have hnorm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hsim : cosineSimilarity u u = 1 := by
    rw [cosineSimilarity, real_inner_self_eq_norm_sq, sq, div_self (mul_ne_zero hnorm hnorm)]
  exact ⟨hsim, by simp [cosineDistance, hsim]⟩

/-- When either vector is `0`, `cosineDistance` takes the degenerate value `1`. -/
theorem cosineDistance_zero_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) :
    cosineDistance 0 v = 1 := by
  simp [cosineDistance, cosineSimilarity]

/-- Random Indexing change score `δ_i = 1 - (v_i^{t_1} · v_i^{t_2}) / (‖v_i^{t_1}‖ ‖v_i^{t_2}‖)`
at pixel `i`. -/
noncomputable def riChangeScore {H W M d : ℕ} (r : ℕ)
    (vec : Fin M → EuclideanSpace ℝ (Fin d))
    (m₁ m₂ : Fin H × Fin W → Fin M) (i : Fin H × Fin W) : ℝ :=
  cosineDistance (contextVector r vec m₁ i) (contextVector r vec m₂ i)

/-- **End-to-end stability of the RI change score**: if `c : Fin M → E` enumerates a leader
vocabulary `C = leaderCluster ε xs` without duplicates, `m₂` assigns each pixel to a nearest
prototype in `C`, and every pixel `j` in the spatial window around `i` experiences radiometric
perturbation `dist (I₂ j) (I₁ j) ≤ δ` with `δ < ε / 2 - dist (I₁ j) (c (m₁ j))`, then `m₁` and
`m₂` coincide on the window; consequently, whenever `contextVector r vec m₁ i ≠ 0`, the RI change
score at `i` vanishes identically (`riChangeScore r vec m₁ m₂ i = 0`). -/
theorem riChangeScore_eq_zero_of_stability {H W M B d : ℕ} (r : ℕ)
    {ε δ : ℝ} {xs : List (EuclideanSpace ℝ (Fin B))}
    {c : Fin M → EuclideanSpace ℝ (Fin B)} (hc_mem : ∀ k : Fin M, c k ∈ leaderCluster ε xs)
    (hc_inj : Function.Injective c)
    {I₁ I₂ : Fin H × Fin W → EuclideanSpace ℝ (Fin B)}
    {m₁ m₂ : Fin H × Fin W → Fin M}
    (hm₂ : ∀ j, IsNearestPrototype (leaderCluster ε xs) (I₂ j) (c (m₂ j)))
    (vec : Fin M → EuclideanSpace ℝ (Fin d))
    {i : Fin H × Fin W}
    (hpert : ∀ j ∈ spatialWindow H W r i,
      dist (I₂ j) (I₁ j) ≤ δ ∧ δ < ε / 2 - dist (I₁ j) (c (m₁ j)))
    (hv_ne : contextVector r vec m₁ i ≠ 0) :
    riChangeScore r vec m₁ m₂ i = 0 := by
  have hm_eq : ∀ j ∈ spatialWindow H W r i, m₁ j = m₂ j := by
    intro j hj
    obtain ⟨hδ, hrad⟩ := hpert j hj
    obtain ⟨_, huniq⟩ := leaderCluster_stability_radius (hc_mem (m₁ j)) hδ hrad
    exact (hc_inj (huniq (c (m₂ j)) (hm₂ j))).symm
  have hv_eq : contextVector r vec m₁ i = contextVector r vec m₂ i :=
    contextVector_eq_of_eq_on r vec hm_eq
  rw [riChangeScore, ← hv_eq]
  exact (cosineDistance_self hv_ne).2

end SpatialContextAndCosineScore

section StandardizationAndCVA

/-- Spatial mean of spectral band `b` across an `H × W` image `I`. -/
noncomputable def bandMean {H W B : ℕ}
    (I : Fin H × Fin W → EuclideanSpace ℝ (Fin B)) (b : Fin B) : ℝ :=
  (((H * W : ℕ) : ℝ))⁻¹ * ∑ i : Fin H × Fin W, I i b

/-- Spatial standard deviation of spectral band `b` across an `H × W` image `I`. -/
noncomputable def bandStd {H W B : ℕ}
    (I : Fin H × Fin W → EuclideanSpace ℝ (Fin B)) (b : Fin B) : ℝ :=
  Real.sqrt ((((H * W : ℕ) : ℝ))⁻¹ * ∑ i : Fin H × Fin W, (I i b - bandMean I b) ^ 2)

/-- Per-date, per-band standardized image `(I i b - μ_b) / σ_b`. -/
noncomputable def standardizeImage {H W B : ℕ}
    (I : Fin H × Fin W → EuclideanSpace ℝ (Fin B))
    (i : Fin H × Fin W) : EuclideanSpace ℝ (Fin B) :=
  WithLp.toLp 2 fun b : Fin B ↦ (I i b - bandMean I b) / bandStd I b

/-- Adding a constant per-band radiometric offset `Δ : Fin B → ℝ` to every pixel shifts
`bandMean` by `Δ b`. -/
theorem bandMean_add_const {H W B : ℕ} (hH : 0 < H) (hW : 0 < W)
    (I : Fin H × Fin W → EuclideanSpace ℝ (Fin B)) (Δ : Fin B → ℝ) (b : Fin B) :
    bandMean (fun i ↦ I i + WithLp.toLp 2 Δ) b = bandMean I b + Δ b := by
  simp only [bandMean, PiLp.add_apply, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  have hne : ((H * W : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hH hW).ne'
  field_simp [hne]

/-- Per-date per-band standardization is completely invariant to additive per-band radiometric
offsets `I i ↦ I i + Δ`. -/
theorem standardizeImage_add_const {H W B : ℕ} (hH : 0 < H) (hW : 0 < W)
    (I : Fin H × Fin W → EuclideanSpace ℝ (Fin B)) (Δ : Fin B → ℝ) :
    standardizeImage (fun i ↦ I i + WithLp.toLp 2 Δ) = standardizeImage I := by
  ext i b
  have hmean : bandMean (fun j ↦ I j + WithLp.toLp 2 Δ) b = bandMean I b + Δ b :=
    bandMean_add_const hH hW I Δ b
  have hstd : bandStd (fun j ↦ I j + WithLp.toLp 2 Δ) b = bandStd I b := by
    simp only [bandStd, PiLp.add_apply, hmean]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp only [standardizeImage, WithLp.ofLp_toLp, PiLp.add_apply, hmean, hstd]
  ring

/-- Classical Change Vector Analysis (CVA) pixelwise spectral difference norm `‖I₂ i - I₁ i‖`. -/
noncomputable def cvaScore {H W B : ℕ}
    (I₁ I₂ : Fin H × Fin W → EuclideanSpace ℝ (Fin B)) (i : Fin H × Fin W) : ℝ :=
  ‖I₂ i - I₁ i‖

/-- Window-smoothed CVA change score over `spatialWindow H W r i`. -/
noncomputable def smoothedCvaScore {H W B : ℕ} (r : ℕ)
    (I₁ I₂ : Fin H × Fin W → EuclideanSpace ℝ (Fin B)) (i : Fin H × Fin W) : ℝ :=
  (((spatialWindow H W r i).card : ℝ))⁻¹ * ∑ j ∈ spatialWindow H W r i, cvaScore I₁ I₂ j

/-- The window-smoothed CVA score is nonnegative everywhere. -/
theorem smoothedCvaScore_nonneg {H W B : ℕ} (r : ℕ)
    (I₁ I₂ : Fin H × Fin W → EuclideanSpace ℝ (Fin B)) (i : Fin H × Fin W) :
    0 ≤ smoothedCvaScore r I₁ I₂ i := by
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
  exact Finset.sum_nonneg fun j _ ↦ norm_nonneg _

/-- The window-smoothed CVA score at `i` vanishes if and only if `I₁` and `I₂` agree on every
pixel in `spatialWindow H W r i`. -/
theorem smoothedCvaScore_eq_zero_iff {H W B : ℕ} (r : ℕ)
    (I₁ I₂ : Fin H × Fin W → EuclideanSpace ℝ (Fin B)) (i : Fin H × Fin W) :
    smoothedCvaScore r I₁ I₂ i = 0 ↔ ∀ j ∈ spatialWindow H W r i, I₂ j = I₁ j := by
  have hcard : (((spatialWindow H W r i).card : ℝ))⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (spatialWindow_card_pos H W r i).ne')
  rw [smoothedCvaScore, mul_eq_zero, or_iff_right hcard]
  simp only [cvaScore]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ norm_nonneg _)]
  refine ⟨fun h j hj ↦ sub_eq_zero.mp (norm_eq_zero.mp (h j hj)), fun h j hj ↦ ?_⟩
  simp [h j hj]

end StandardizationAndCVA

section OtsuThresholding

/-- Background pixel set `{i | s i ≤ τ}` induced by threshold `τ`. -/
noncomputable def otsuBackground {ι : Type*} [Fintype ι] (s : ι → ℝ) (τ : ℝ) : Finset ι :=
  Finset.univ.filter fun i ↦ s i ≤ τ

/-- Foreground pixel set `{i | τ < s i}` induced by threshold `τ`. -/
noncomputable def otsuForeground {ι : Type*} [Fintype ι] (s : ι → ℝ) (τ : ℝ) : Finset ι :=
  Finset.univ.filter fun i ↦ τ < s i

/-- Background class probability weight `|B(τ)| / |ι|`. -/
noncomputable def otsuWeight₀ {ι : Type*} [Fintype ι] (s : ι → ℝ) (τ : ℝ) : ℝ :=
  ((otsuBackground s τ).card : ℝ) / (Fintype.card ι : ℝ)

/-- Foreground class probability weight `|F(τ)| / |ι|`. -/
noncomputable def otsuWeight₁ {ι : Type*} [Fintype ι] (s : ι → ℝ) (τ : ℝ) : ℝ :=
  ((otsuForeground s τ).card : ℝ) / (Fintype.card ι : ℝ)

/-- Mean change score in the background class `B(τ)`. -/
noncomputable def otsuMean₀ {ι : Type*} [Fintype ι] (s : ι → ℝ) (τ : ℝ) : ℝ :=
  ((otsuBackground s τ).card : ℝ)⁻¹ * ∑ i ∈ otsuBackground s τ, s i

/-- Mean change score in the foreground class `F(τ)`. -/
noncomputable def otsuMean₁ {ι : Type*} [Fintype ι] (s : ι → ℝ) (τ : ℝ) : ℝ :=
  ((otsuForeground s τ).card : ℝ)⁻¹ * ∑ i ∈ otsuForeground s τ, s i

/-- Otsu's between-class variance objective `w₀(τ) * w₁(τ) * (μ₀(τ) - μ₁(τ))^2`. -/
noncomputable def otsuBetweenVariance {ι : Type*} [Fintype ι] (s : ι → ℝ) (τ : ℝ) : ℝ :=
  otsuWeight₀ s τ * otsuWeight₁ s τ * (otsuMean₀ s τ - otsuMean₁ s τ) ^ 2

/-- Otsu's between-class variance is nonnegative for every threshold `τ`. -/
theorem otsuBetweenVariance_nonneg {ι : Type*} [Fintype ι] (s : ι → ℝ) (τ : ℝ) :
    0 ≤ otsuBetweenVariance s τ := by
  refine mul_nonneg (mul_nonneg ?_ ?_) (sq_nonneg _)
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- **Strict-monotone partition invariance of Otsu thresholding**: applying any strictly
increasing transformation `φ : ℝ → ℝ` to the change scores preserves every background/foreground
threshold partition `(otsuBackground s τ, otsuForeground s τ)` at the transformed threshold
`φ τ`. -/
theorem otsu_partition_invariant_of_strictMono {ι : Type*} [Fintype ι]
    (s : ι → ℝ) {φ : ℝ → ℝ} (hφ : StrictMono φ) (τ : ℝ) :
    otsuBackground (φ ∘ s) (φ τ) = otsuBackground s τ ∧
      otsuForeground (φ ∘ s) (φ τ) = otsuForeground s τ := by
  constructor
  · ext i
    simp [otsuBackground, hφ.le_iff_le]
  · ext i
    simp [otsuForeground, hφ.lt_iff_lt]

end OtsuThresholding

end Papers.arxiv_2607_23609
