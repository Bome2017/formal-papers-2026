module

/- Source paper attribution (adapted work):
   Title: "An elementary proof of the Komlós conjecture"
   Authors: Sankeerth Rao Karingula, Shachar Lovett
   Source: arXiv:2609.20979v2 (https://arxiv.org/abs/2609.20979v2)
   Copyright (c) 2026 Sankeerth Rao Karingula, Shachar Lovett. Retained under CC BY 4.0.
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/;
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
   Disclaimer of warranties: Section 5 of CC BY 4.0 (provided without warranties).
   Adaptation: AI-generated Lean 4 formalization adapted from the source preprint;
   this adapted work does not imply endorsement by the original authors. -/

public import Papers.arxiv_2609_20979.ContinuousCube
public import Papers.arxiv_2609_20979.ShiftDistance

import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Rational Grid Rounding and the Near-Invariant Cube Distribution (`arXiv:2609.20979`)

This module formalizes the rational grid discretization of the continuous product cube density and
proves `\label{lemma:cube}` from Section 1 and Section 4 of Sankeerth Rao Karingula and
Shachar Lovett, *An elementary proof of the Komlós conjecture* (`arXiv:2609.20979`).

Given a positive grid resolution $N \in \mathbb{N}$, the lattice $G := N^{-1} \mathbb{Z}^d$ and
the half-open cell $C := [-\frac{1}{2N}, \frac{1}{2N})^d$ partition $\mathbb{R}^d$ into measurable
translates $x + C$ ($x \in G$). Integrating `Papers.«arxiv-2609.20979».cubeDensity` over each
cell defines a finitely supported distribution $P$ (`Papers.«arxiv-2609.20979».roundedCubeDist`)
supported on $[-6, 6]^d$ with:
1. $P(x) \ge 0$ and $\sum_{x \in G} P(x) = \int_{\mathbb{R}^d} F(z)\,dz = 1$;
2. $P(-x) = P(x)$ for all $x \in \mathbb{R}^d$ (since cell boundaries have Lebesgue measure zero)
   and hence $\mu(P) = 0$;
3. $\Delta(P, v) \le \frac{1}{2} \int_{\mathbb{R}^d} |F(z - v) - F(z)|\,dz
   \le \|v\|_2 / \sqrt{12}$ for every grid shift $v \in G$.

Clearing denominators across any finite family of rational vectors
$v_1, \dots, v_n \in \mathbb{Q}^d$ satisfying $\|v_i\|_2 \le 1$ places every $v_i$ in $G$,
yielding $\Delta(P, v_i) \le 1/\sqrt{12} < 1/3$.

## Main declarations

- **Rational grid $N^{-1}\mathbb{Z}^d$, cells, and finite index box**:
  `Papers.«arxiv-2609.20979».gridPoint`, `Papers.«arxiv-2609.20979».gridPoint_def`,
  `Papers.«arxiv-2609.20979».gridPoint_apply`, `Papers.«arxiv-2609.20979».gridPoint_zero`,
  `Papers.«arxiv-2609.20979».gridPoint_neg`, `Papers.«arxiv-2609.20979».gridPoint_add`,
  `Papers.«arxiv-2609.20979».gridPoint_sub`, `Papers.«arxiv-2609.20979».gridPoint_injective`,
  `Papers.«arxiv-2609.20979».gridCell`, `Papers.«arxiv-2609.20979».gridCell_def`,
  `Papers.«arxiv-2609.20979».mem_gridCell_iff`,
  `Papers.«arxiv-2609.20979».measurableSet_gridCell`,
  `Papers.«arxiv-2609.20979».closedGridCell`, `Papers.«arxiv-2609.20979».closedGridCell_def`,
  `Papers.«arxiv-2609.20979».mem_closedGridCell_iff`,
  `Papers.«arxiv-2609.20979».gridCell_ae_eq_closedGridCell`,
  `Papers.«arxiv-2609.20979».shiftedGridCell`, `Papers.«arxiv-2609.20979».shiftedGridCell_def`,
  `Papers.«arxiv-2609.20979».mem_shiftedGridCell_iff`,
  `Papers.«arxiv-2609.20979».measurableSet_shiftedGridCell`,
  `Papers.«arxiv-2609.20979».mem_shiftedGridCell_iff_sub_mem_gridCell`,
  `Papers.«arxiv-2609.20979».shiftedGridCell_eq_preimage`,
  `Papers.«arxiv-2609.20979».shiftedGridCell_eq_image`,
  `Papers.«arxiv-2609.20979».pairwiseDisjoint_shiftedGridCell`,
  `Papers.«arxiv-2609.20979».gridBox`, `Papers.«arxiv-2609.20979».gridBox_def`,
  `Papers.«arxiv-2609.20979».mem_gridBox_iff`, `Papers.«arxiv-2609.20979».neg_mem_gridBox_iff`,
  `Papers.«arxiv-2609.20979».gridPoint_mem_cubeSet_of_mem_gridBox`,
  `Papers.«arxiv-2609.20979».cubeSet_subset_biUnion_shiftedGridCell`.
- **Rounded cube weights and finitely supported distribution**:
  `Papers.«arxiv-2609.20979».roundedCubeWeight`,
  `Papers.«arxiv-2609.20979».roundedCubeWeight_def`,
  `Papers.«arxiv-2609.20979».roundedCubeWeight_nonneg`,
  `Papers.«arxiv-2609.20979».roundedCubeWeight_eq_setIntegral_shiftedGridCell`,
  `Papers.«arxiv-2609.20979».roundedCubeWeight_eq_setIntegral_closedGridCell`,
  `Papers.«arxiv-2609.20979».roundedCubeWeight_eq_zero_of_notMem_gridBox`,
  `Papers.«arxiv-2609.20979».roundedCubeWeight_neg`,
  `Papers.«arxiv-2609.20979».roundedCubeDist`, `Papers.«arxiv-2609.20979».roundedCubeDist_def`,
  `Papers.«arxiv-2609.20979».roundedCubeDist_gridPoint_eq_weight`,
  `Papers.«arxiv-2609.20979».roundedCubeDist_gridPoint`,
  `Papers.«arxiv-2609.20979».roundedCubeDist_eq_zero_of_notMem_range`,
  `Papers.«arxiv-2609.20979».support_roundedCubeDist_subset_cubeSet`,
  `Papers.«arxiv-2609.20979».isProbMeasure_roundedCubeDist`,
  `Papers.«arxiv-2609.20979».roundedCubeDist_neg`,
  `Papers.«arxiv-2609.20979».mean_roundedCubeDist`.
- **Grid shift contraction, common denominator, and near-invariant cube distribution
  (`\label{lemma:cube}`)**:
  `Papers.«arxiv-2609.20979».shiftDist_roundedCubeDist_gridPoint_le`,
  `Papers.«arxiv-2609.20979».shiftDist_roundedCubeDist_gridPoint_lt_one_third`,
  `Papers.«arxiv-2609.20979».shiftDist_roundedCubeDist_gridPoint_le_one_third`,
  `Papers.«arxiv-2609.20979».ratToEuclidean`, `Papers.«arxiv-2609.20979».ratToEuclidean_def`,
  `Papers.«arxiv-2609.20979».ratToEuclidean_apply`,
  `Papers.«arxiv-2609.20979».commonDenom`, `Papers.«arxiv-2609.20979».commonDenom_def`,
  `Papers.«arxiv-2609.20979».commonDenom_pos`,
  `Papers.«arxiv-2609.20979».scaledNumerator`, `Papers.«arxiv-2609.20979».scaledNumerator_def`,
  `Papers.«arxiv-2609.20979».ratToEuclidean_eq_gridPoint_commonDenom`,
  `Papers.«arxiv-2609.20979».exists_cube_probMeasure_of_rat`,
  `Papers.«arxiv-2609.20979».exists_cube_probMeasure_lt`,
  `Papers.«arxiv-2609.20979».exists_cube_probMeasure`,
  `Papers.«arxiv-2609.20979».exists_cube_probMeasure_pythagorean_fin2`.

## Source correspondence

- `\label{sec:cube}` (Section 4 grid rounding construction):
  `Papers.«arxiv-2609.20979».gridPoint`, `Papers.«arxiv-2609.20979».gridCell`,
  `Papers.«arxiv-2609.20979».shiftedGridCell`, `Papers.«arxiv-2609.20979».gridBox`,
  `Papers.«arxiv-2609.20979».roundedCubeWeight`, `Papers.«arxiv-2609.20979».roundedCubeDist`,
  `Papers.«arxiv-2609.20979».isProbMeasure_roundedCubeDist`,
  `Papers.«arxiv-2609.20979».roundedCubeDist_neg`,
  `Papers.«arxiv-2609.20979».mean_roundedCubeDist`,
  `Papers.«arxiv-2609.20979».shiftDist_roundedCubeDist_gridPoint_le`.
- `\label{lemma:cube}` (near-invariant distribution in the cube):
  `Papers.«arxiv-2609.20979».exists_cube_probMeasure_of_rat`,
  `Papers.«arxiv-2609.20979».exists_cube_probMeasure_lt`,
  `Papers.«arxiv-2609.20979».exists_cube_probMeasure`,
  `Papers.«arxiv-2609.20979».exists_cube_probMeasure_pythagorean_fin2`.
-/

public section

namespace Papers.arxiv_2609_20979

open MeasureTheory

/-! ### 1. Rational grid $N^{-1}\mathbb{Z}^d$, cells, and finite covering of $[-6, 6]^d$ -/

/-- Lattice point $m / N \in N^{-1}\mathbb{Z}^d \subseteq \mathbb{R}^d$ in
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def gridPoint {d : ℕ} (N : ℕ) (m : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun k ↦ (m k : ℝ) / (N : ℝ))

/-- Definitional unfolding of `gridPoint`. -/
theorem gridPoint_def {d : ℕ} (N : ℕ) (m : Fin d → ℤ) :
    gridPoint N m = WithLp.toLp 2 (fun k ↦ (m k : ℝ) / (N : ℝ)) := by
  rfl

@[simp, grind =]
theorem gridPoint_apply {d : ℕ} (N : ℕ) (m : Fin d → ℤ) (k : Fin d) :
    gridPoint N m k = (m k : ℝ) / (N : ℝ) := by
  rfl

@[simp]
theorem gridPoint_zero (d N : ℕ) : gridPoint (d := d) N 0 = 0 := by
  ext k
  simp

@[simp]
theorem gridPoint_neg {d : ℕ} (N : ℕ) (m : Fin d → ℤ) :
    gridPoint N (-m) = -gridPoint N m := by
  ext k
  simp [neg_div]

/-- `gridPoint N` preserves vector addition in $\mathbb{Z}^d$. -/
theorem gridPoint_add {d : ℕ} (N : ℕ) (m m' : Fin d → ℤ) :
    gridPoint N (m + m') = gridPoint N m + gridPoint N m' := by
  ext k
  simp [add_div]

/-- `gridPoint N` preserves vector subtraction in $\mathbb{Z}^d$. -/
theorem gridPoint_sub {d : ℕ} (N : ℕ) (m m' : Fin d → ℤ) :
    gridPoint N (m - m') = gridPoint N m - gridPoint N m' := by
  ext k
  simp [sub_div]

/-- For `0 < N`, `gridPoint N` is injective on `Fin d → ℤ`. -/
theorem gridPoint_injective {d N : ℕ} (hN : 0 < N) :
    Function.Injective (gridPoint (d := d) N) := by
  intro m m' h
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  ext k
  have hk : (m k : ℝ) / (N : ℝ) = (m' k : ℝ) / (N : ℝ) :=
    congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) h
  exact Int.cast_injective ((div_left_inj₀ hN_ne).mp hk)

/-- Half-open fundamental cell $C := [-\frac{1}{2N}, \frac{1}{2N})^d$ in
`EuclideanSpace ℝ (Fin d)`. -/
def gridCell (d N : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {z | ∀ k : Fin d, z k ∈ Set.Ico (-(1 / (2 * (N : ℝ)))) (1 / (2 * (N : ℝ)))}

/-- Definitional unfolding of `gridCell`. -/
theorem gridCell_def (d N : ℕ) :
    gridCell d N =
      {z | ∀ k : Fin d, z k ∈ Set.Ico (-(1 / (2 * (N : ℝ)))) (1 / (2 * (N : ℝ)))} := by
  rfl

@[simp, grind =]
theorem mem_gridCell_iff {d N : ℕ} {z : EuclideanSpace ℝ (Fin d)} :
    z ∈ gridCell d N ↔
      ∀ k : Fin d, z k ∈ Set.Ico (-(1 / (2 * (N : ℝ)))) (1 / (2 * (N : ℝ))) :=
  Iff.rfl

/-- `gridCell d N` is Borel measurable in `EuclideanSpace ℝ (Fin d)`. -/
theorem measurableSet_gridCell (d N : ℕ) : MeasurableSet (gridCell d N) := by
  have heq : gridCell d N = ⋂ k : Fin d,
      (PiLp.proj (p := 2) (β := fun _ : Fin d ↦ ℝ) (𝕜 := ℝ) k) ⁻¹'
        Set.Ico (-(1 / (2 * (N : ℝ)))) (1 / (2 * (N : ℝ))) := by
    ext z
    simp
  rw [heq]
  exact MeasurableSet.iInter fun k ↦
    measurableSet_Ico.preimage
      (PiLp.proj (p := 2) (β := fun _ : Fin d ↦ ℝ) (𝕜 := ℝ) k).continuous.measurable

/-- Symmetric closed cell $\bar{C} := [-\frac{1}{2N}, \frac{1}{2N}]^d$ in
`EuclideanSpace ℝ (Fin d)`. -/
def closedGridCell (d N : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {z | ∀ k : Fin d, z k ∈ Set.Icc (-(1 / (2 * (N : ℝ)))) (1 / (2 * (N : ℝ)))}

/-- Definitional unfolding of `closedGridCell`. -/
theorem closedGridCell_def (d N : ℕ) :
    closedGridCell d N =
      {z | ∀ k : Fin d, z k ∈ Set.Icc (-(1 / (2 * (N : ℝ)))) (1 / (2 * (N : ℝ)))} := by
  rfl

@[simp, grind =]
theorem mem_closedGridCell_iff {d N : ℕ} {z : EuclideanSpace ℝ (Fin d)} :
    z ∈ closedGridCell d N ↔
      ∀ k : Fin d, z k ∈ Set.Icc (-(1 / (2 * (N : ℝ)))) (1 / (2 * (N : ℝ))) :=
  Iff.rfl

private lemma ae_coord_ne_const (d : ℕ) (c : ℝ) :
    ∀ᵐ z : EuclideanSpace ℝ (Fin d) ∂volume, ∀ k : Fin d, z k ≠ c := by
  rw [ae_all_iff]
  intro k
  have hqmp : QuasiMeasurePreserving (fun z : EuclideanSpace ℝ (Fin d) ↦ z k)
      volume volume :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin d ↦ (volume : Measure ℝ)) k).comp
      (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving
  have hset : {z : EuclideanSpace ℝ (Fin d) | ¬z k ≠ c} =
      (fun z : EuclideanSpace ℝ (Fin d) ↦ z k) ⁻¹' {c} := by
    ext z
    simp
  rw [ae_iff, hset]
  exact hqmp.preimage_null (measure_singleton c)

/-- The half-open cell `gridCell d N` and the symmetric closed cell `closedGridCell d N` agree
almost everywhere with respect to Lebesgue measure (cell boundaries have zero measure). -/
theorem gridCell_ae_eq_closedGridCell (d N : ℕ) :
    (gridCell d N : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume] closedGridCell d N := by
  filter_upwards [ae_coord_ne_const d (1 / (2 * (N : ℝ)))] with z hz
  exact forall_congr' fun k ↦ and_congr_right fun _ ↦
    ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle (hz k)⟩

/-- Translated half-open cell $\prod_{k=1}^d [\frac{m_k - 1/2}{N}, \frac{m_k + 1/2}{N})$ around
`gridPoint N m`. -/
def shiftedGridCell {d : ℕ} (N : ℕ) (m : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ k : Fin d,
    y k ∈ Set.Ico (((m k : ℝ) - 1 / 2) / (N : ℝ)) (((m k : ℝ) + 1 / 2) / (N : ℝ))}

/-- Definitional unfolding of `shiftedGridCell`. -/
theorem shiftedGridCell_def {d : ℕ} (N : ℕ) (m : Fin d → ℤ) :
    shiftedGridCell N m =
      {y | ∀ k : Fin d,
        y k ∈ Set.Ico (((m k : ℝ) - 1 / 2) / (N : ℝ)) (((m k : ℝ) + 1 / 2) / (N : ℝ))} := by
  rfl

@[simp, grind =]
theorem mem_shiftedGridCell_iff {d N : ℕ} {m : Fin d → ℤ} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ shiftedGridCell N m ↔
      ∀ k : Fin d,
        y k ∈ Set.Ico (((m k : ℝ) - 1 / 2) / (N : ℝ)) (((m k : ℝ) + 1 / 2) / (N : ℝ)) :=
  Iff.rfl

/-- Every `shiftedGridCell N m` is Borel measurable in `EuclideanSpace ℝ (Fin d)`. -/
theorem measurableSet_shiftedGridCell {d : ℕ} (N : ℕ) (m : Fin d → ℤ) :
    MeasurableSet (shiftedGridCell N m) := by
  have heq : shiftedGridCell N m = ⋂ k : Fin d,
      (PiLp.proj (p := 2) (β := fun _ : Fin d ↦ ℝ) (𝕜 := ℝ) k) ⁻¹'
        Set.Ico (((m k : ℝ) - 1 / 2) / (N : ℝ)) (((m k : ℝ) + 1 / 2) / (N : ℝ)) := by
    ext y
    simp
  rw [heq]
  exact MeasurableSet.iInter fun k ↦
    measurableSet_Ico.preimage
      (PiLp.proj (p := 2) (β := fun _ : Fin d ↦ ℝ) (𝕜 := ℝ) k).continuous.measurable

/-- For `0 < N`, $y \in \mathrm{shiftedGridCell}(N, m)$ if and only if
$y - m / N \in \mathrm{gridCell}(d, N)$. -/
theorem mem_shiftedGridCell_iff_sub_mem_gridCell {d N : ℕ} (hN : 0 < N) {m : Fin d → ℤ}
    {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ shiftedGridCell N m ↔ y - gridPoint N m ∈ gridCell d N := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [mem_shiftedGridCell_iff, mem_gridCell_iff, Set.mem_Ico, PiLp.sub_apply,
    gridPoint_apply]
  refine forall_congr' fun k ↦ ?_
  have hl : ((m k : ℝ) - 1 / 2) / (N : ℝ) = (m k : ℝ) / (N : ℝ) - 1 / (2 * (N : ℝ)) := by
    field_simp
  have hr : ((m k : ℝ) + 1 / 2) / (N : ℝ) = (m k : ℝ) / (N : ℝ) + 1 / (2 * (N : ℝ)) := by
    field_simp
  rw [hl, hr]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Preimage characterization of `shiftedGridCell N m` for `0 < N`. -/
theorem shiftedGridCell_eq_preimage {d N : ℕ} (hN : 0 < N) (m : Fin d → ℤ) :
    shiftedGridCell N m = (fun y ↦ y - gridPoint N m) ⁻¹' gridCell d N := by
  ext y
  exact mem_shiftedGridCell_iff_sub_mem_gridCell hN

/-- Image characterization `shiftedGridCell N m = gridPoint N m + gridCell d N` for `0 < N`. -/
theorem shiftedGridCell_eq_image {d N : ℕ} (hN : 0 < N) (m : Fin d → ℤ) :
    shiftedGridCell N m = (fun z ↦ gridPoint N m + z) '' gridCell d N := by
  ext y
  rw [mem_shiftedGridCell_iff_sub_mem_gridCell hN, Set.mem_image]
  constructor
  · intro hy
    exact ⟨y - gridPoint N m, hy, add_sub_cancel (gridPoint N m) y⟩
  · rintro ⟨z, hz, rfl⟩
    simpa only [add_sub_cancel_left] using hz

/-- For `0 < N`, the cells `shiftedGridCell N m` are pairwise disjoint across all
`m : Fin d → ℤ`. -/
theorem pairwiseDisjoint_shiftedGridCell {d N : ℕ} (hN : 0 < N) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin d → ℤ)) (shiftedGridCell (d := d) N) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  intro m _ m' _ hne
  change Disjoint (shiftedGridCell N m) (shiftedGridCell N m')
  rw [Set.disjoint_left]
  intro y hm hm'
  apply hne
  ext k
  have hmk := hm k
  have hm'k := hm' k
  simp only [Set.mem_Ico] at hmk hm'k
  have hm1 : (m k : ℝ) - 1 / 2 ≤ y k * (N : ℝ) := (div_le_iff₀ hN_pos).mp hmk.1
  have hm2 : y k * (N : ℝ) < (m k : ℝ) + 1 / 2 := (lt_div_iff₀ hN_pos).mp hmk.2
  have hm'1 : (m' k : ℝ) - 1 / 2 ≤ y k * (N : ℝ) := (div_le_iff₀ hN_pos).mp hm'k.1
  have hm'2 : y k * (N : ℝ) < (m' k : ℝ) + 1 / 2 := (lt_div_iff₀ hN_pos).mp hm'k.2
  have hlt1 : ((m k - m' k : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hgt1 : ((-1 : ℤ) : ℝ) < ((m k - m' k : ℤ) : ℝ) := by
    push_cast
    linarith
  have hi1 : m k - m' k < 1 := Int.cast_lt.mp hlt1
  have hi2 : -1 < m k - m' k := Int.cast_lt.mp hgt1
  omega

/-- Finite integer box $\{-6N, \dots, 6N\}^d$ indexing all grid points in $[-6, 6]^d$. -/
def gridBox (d N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(6 * (N : ℤ))) (6 * (N : ℤ)))

/-- Definitional unfolding of `gridBox`. -/
theorem gridBox_def (d N : ℕ) :
    gridBox d N =
      Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(6 * (N : ℤ))) (6 * (N : ℤ))) := by
  rfl

@[simp, grind =]
theorem mem_gridBox_iff {d N : ℕ} {m : Fin d → ℤ} :
    m ∈ gridBox d N ↔ ∀ k : Fin d, -(6 * (N : ℤ)) ≤ m k ∧ m k ≤ 6 * (N : ℤ) := by
  simp [gridBox_def, Fintype.mem_piFinset, Finset.mem_Icc]

/-- `gridBox d N` is closed under negation. -/
theorem neg_mem_gridBox_iff {d N : ℕ} {m : Fin d → ℤ} :
    -m ∈ gridBox d N ↔ m ∈ gridBox d N := by
  simp only [mem_gridBox_iff, Pi.neg_apply]
  exact forall_congr' fun k ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, by omega⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by omega, by omega⟩⟩

/-- For `0 < N`, every integer vector `m ∈ gridBox d N` maps to `gridPoint N m ∈ cubeSet d`. -/
theorem gridPoint_mem_cubeSet_of_mem_gridBox {d N : ℕ} (hN : 0 < N) {m : Fin d → ℤ}
    (hm : m ∈ gridBox d N) : gridPoint N m ∈ cubeSet d := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [mem_cubeSet_iff]
  intro k
  obtain ⟨hl, hr⟩ := (mem_gridBox_iff.mp hm) k
  have hl_r : -(6 * (N : ℝ)) ≤ (m k : ℝ) := by exact_mod_cast hl
  have hr_r : (m k : ℝ) ≤ 6 * (N : ℝ) := by exact_mod_cast hr
  rw [Set.mem_Icc, gridPoint_apply, le_div_iff₀ hN_pos, div_le_iff₀ hN_pos]
  exact ⟨by linarith, by linarith⟩

/-- For `0 < N`, the closed cube `cubeSet d` is covered by the cells `shiftedGridCell N m` with
`m ∈ gridBox d N`. -/
theorem cubeSet_subset_biUnion_shiftedGridCell {d N : ℕ} (hN : 0 < N) :
    cubeSet d ⊆ ⋃ m ∈ gridBox d N, shiftedGridCell N m := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  intro y hy
  let m : Fin d → ℤ := fun k ↦ ⌊(N : ℝ) * y k + 1 / 2⌋
  rw [Set.mem_iUnion₂]
  refine ⟨m, ?_, ?_⟩
  · rw [mem_gridBox_iff]
    intro k
    obtain ⟨hy1, hy2⟩ := (mem_cubeSet_iff.mp hy) k
    constructor
    · refine Int.le_floor.mpr ?_
      push_cast
      nlinarith
    · have hlt : m k < 6 * (N : ℤ) + 1 := by
        refine Int.floor_lt.mpr ?_
        push_cast
        nlinarith
      omega
  · rw [mem_shiftedGridCell_iff]
    intro k
    rw [Set.mem_Ico, div_le_iff₀ hN_pos, lt_div_iff₀ hN_pos]
    have hfl1 : (m k : ℝ) ≤ (N : ℝ) * y k + 1 / 2 := Int.floor_le _
    have hfl2 : (N : ℝ) * y k + 1 / 2 < (m k : ℝ) + 1 := Int.lt_floor_add_one _
    exact ⟨by linarith, by linarith⟩

/-! ### 2. Rounded cube weights and finitely supported probability distribution -/

/-- Cell-integrated probability weight $P(m / N) := \int_C F(m / N + z)\,dz$ assigned to the
grid point `gridPoint N m`. -/
noncomputable def roundedCubeWeight {d : ℕ} (N : ℕ) (m : Fin d → ℤ) : ℝ :=
  ∫ z in gridCell d N, cubeDensity (gridPoint N m + z)

/-- Definitional unfolding of `roundedCubeWeight`. -/
theorem roundedCubeWeight_def {d : ℕ} (N : ℕ) (m : Fin d → ℤ) :
    roundedCubeWeight N m = ∫ z in gridCell d N, cubeDensity (gridPoint N m + z) := by
  rfl

/-- Every `roundedCubeWeight N m` is nonnegative. -/
theorem roundedCubeWeight_nonneg {d : ℕ} (N : ℕ) (m : Fin d → ℤ) :
    0 ≤ roundedCubeWeight N m :=
  setIntegral_nonneg (measurableSet_gridCell d N) fun z _ ↦ cubeDensity_nonneg (gridPoint N m + z)

/-- For `0 < N`, `roundedCubeWeight N m` equals the integral of `cubeDensity` over
`shiftedGridCell N m`. -/
theorem roundedCubeWeight_eq_setIntegral_shiftedGridCell {d N : ℕ} (hN : 0 < N)
    (m : Fin d → ℤ) :
    roundedCubeWeight N m = ∫ y in shiftedGridCell N m, cubeDensity y := by
  rw [roundedCubeWeight_def, shiftedGridCell_eq_image hN m]
  exact ((measurePreserving_add_left volume (gridPoint N m)).setIntegral_image_emb
    (MeasurableEquiv.addLeft (gridPoint N m)).measurableEmbedding cubeDensity (gridCell d N)).symm

/-- `roundedCubeWeight N m` equals the integral over the symmetric closed cell
`closedGridCell d N`. -/
theorem roundedCubeWeight_eq_setIntegral_closedGridCell {d : ℕ} (N : ℕ) (m : Fin d → ℤ) :
    roundedCubeWeight N m = ∫ z in closedGridCell d N, cubeDensity (gridPoint N m + z) :=
  setIntegral_congr_set (gridCell_ae_eq_closedGridCell d N)

/-- For `0 < N` and `m ∉ gridBox d N`, `roundedCubeWeight N m = 0` because the translated cell
`gridPoint N m + gridCell d N` is disjoint from `cubeSet d`. -/
theorem roundedCubeWeight_eq_zero_of_notMem_gridBox {d N : ℕ} (hN : 0 < N) {m : Fin d → ℤ}
    (hm : m ∉ gridBox d N) : roundedCubeWeight N m = 0 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [roundedCubeWeight_def]
  refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
  refine cubeDensity_eq_zero_of_notMem_cubeSet fun hmem ↦ hm ?_
  rw [mem_gridBox_iff]
  intro k
  obtain ⟨hc1, hc2⟩ := (mem_cubeSet_iff.mp hmem) k
  obtain ⟨hz1, hz2⟩ := (mem_gridCell_iff.mp hz) k
  simp only [PiLp.add_apply, gridPoint_apply] at hc1 hc2
  have hmul_N : 2 * (N : ℝ) > 0 := by positivity
  have hz1_mul : -1 ≤ 2 * (N : ℝ) * z k := by
    have hz1' : (-1 : ℝ) / (2 * (N : ℝ)) ≤ z k := by
      rwa [neg_div]
    have h := (div_le_iff₀ hmul_N).mp hz1'
    linarith
  have hz2_mul : 2 * (N : ℝ) * z k < 1 := by
    have h := (lt_div_iff₀ hmul_N).mp hz2
    linarith
  have hc1_mul : -12 * (N : ℝ) ≤ 2 * (m k : ℝ) + 2 * (N : ℝ) * z k := by
    have h1 : (m k : ℝ) + (N : ℝ) * z k = ((m k : ℝ) / (N : ℝ) + z k) * (N : ℝ) := by
      field_simp
    nlinarith
  have hc2_mul : 2 * (m k : ℝ) + 2 * (N : ℝ) * z k ≤ 12 * (N : ℝ) := by
    have h1 : (m k : ℝ) + (N : ℝ) * z k = ((m k : ℝ) / (N : ℝ) + z k) * (N : ℝ) := by
      field_simp
    nlinarith
  have hlow_r : ((-12 * (N : ℤ) - 1 : ℤ) : ℝ) < (2 * m k : ℤ) := by
    push_cast
    linarith
  have hhigh_r : ((2 * m k : ℤ) : ℝ) ≤ ((12 * (N : ℤ) + 1 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hlow_i : -12 * (N : ℤ) - 1 < 2 * m k := Int.cast_lt.mp hlow_r
  have hhigh_i : 2 * m k ≤ 12 * (N : ℤ) + 1 := Int.cast_le.mp hhigh_r
  omega

/-- Origin symmetry of cell weights: `roundedCubeWeight N (-m) = roundedCubeWeight N m`. -/
theorem roundedCubeWeight_neg {d : ℕ} (N : ℕ) (m : Fin d → ℤ) :
    roundedCubeWeight N (-m) = roundedCubeWeight N m := by
  rw [roundedCubeWeight_eq_setIntegral_closedGridCell,
    roundedCubeWeight_eq_setIntegral_closedGridCell]
  have hpre : (Neg.neg ⁻¹' closedGridCell d N : Set (EuclideanSpace ℝ (Fin d))) =
      closedGridCell d N := by
    ext z
    simp only [Set.mem_preimage, mem_closedGridCell_iff, PiLp.neg_apply, Set.mem_Icc]
    exact forall_congr' fun k ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hmp := (Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin d)))
    ).setIntegral_preimage_emb
    (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin d))).measurableEmbedding
    (fun z ↦ cubeDensity (gridPoint N (-m) + z)) (closedGridCell d N)
  rw [← hmp, hpre]
  refine setIntegral_congr_fun (by
    have heq : closedGridCell d N = ⋂ k : Fin d,
        (PiLp.proj (p := 2) (β := fun _ : Fin d ↦ ℝ) (𝕜 := ℝ) k) ⁻¹'
          Set.Icc (-(1 / (2 * (N : ℝ)))) (1 / (2 * (N : ℝ))) := by ext z; simp
    rw [heq]
    exact MeasurableSet.iInter fun k ↦ measurableSet_Icc.preimage
      (PiLp.proj (p := 2) (β := fun _ : Fin d ↦ ℝ) (𝕜 := ℝ) k).continuous.measurable) ?_
  intro z _
  dsimp only
  have hneg_pt : gridPoint N (-m) + -z = -(gridPoint N m + z) := by
    rw [gridPoint_neg, neg_add]
  rw [hneg_pt, cubeDensity_neg]

/-- Finitely supported rounded cube distribution $P$ on `EuclideanSpace ℝ (Fin d)` assigning
mass `roundedCubeWeight N m` to each grid point `gridPoint N m` for `m ∈ gridBox d N`. -/
noncomputable def roundedCubeDist (d N : ℕ) : EuclideanSpace ℝ (Fin d) →₀ ℝ :=
  ∑ m ∈ gridBox d N, roundedCubeWeight N m • Finsupp.single (gridPoint N m) 1

/-- Definitional unfolding of `roundedCubeDist`. -/
theorem roundedCubeDist_def (d N : ℕ) :
    roundedCubeDist d N =
      ∑ m ∈ gridBox d N, roundedCubeWeight N m • Finsupp.single (gridPoint N m) 1 := by
  rfl

/-- For `0 < N`, evaluating `roundedCubeDist d N` at any grid point `gridPoint N m` recovers
`roundedCubeWeight N m` (both inside and outside `gridBox d N`). -/
theorem roundedCubeDist_gridPoint_eq_weight {d N : ℕ} (hN : 0 < N) (m : Fin d → ℤ) :
    roundedCubeDist d N (gridPoint N m) = roundedCubeWeight N m := by
  classical
  rw [roundedCubeDist_def, Finsupp.finsetSum_apply]
  by_cases hm : m ∈ gridBox d N
  · rw [Finset.sum_eq_single m]
    · simp
    · intro m' _ hne
      have hpt_ne : gridPoint N m ≠ gridPoint N m' :=
        fun h ↦ hne (gridPoint_injective hN h.symm)
      simp [Finsupp.single_eq_of_ne hpt_ne]
    · intro hnot
      exact (hnot hm).elim
  · rw [roundedCubeWeight_eq_zero_of_notMem_gridBox hN hm]
    refine Finset.sum_eq_zero fun m' hm' ↦ ?_
    have hne : m ≠ m' := fun h ↦ hm (h ▸ hm')
    have hpt_ne : gridPoint N m ≠ gridPoint N m' := fun h ↦ hne (gridPoint_injective hN h)
    simp [Finsupp.single_eq_of_ne hpt_ne]

/-- Exact cell-integral formula $P(m / N) = \int_C F(m / N + z)\,dz$ for `roundedCubeDist` at
every grid point. -/
theorem roundedCubeDist_gridPoint {d N : ℕ} (hN : 0 < N) (m : Fin d → ℤ) :
    roundedCubeDist d N (gridPoint N m) =
      ∫ z in gridCell d N, cubeDensity (gridPoint N m + z) :=
  roundedCubeDist_gridPoint_eq_weight hN m

/-- Outside the grid `Set.range (gridPoint N)`, `roundedCubeDist d N` vanishes. -/
theorem roundedCubeDist_eq_zero_of_notMem_range {d N : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ Set.range (gridPoint (d := d) N)) : roundedCubeDist d N x = 0 := by
  rw [roundedCubeDist_def, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  have hne : x ≠ gridPoint N m := fun h ↦ hx ⟨m, h.symm⟩
  simp [Finsupp.single_eq_of_ne hne]

/-- For `0 < N`, the support of `roundedCubeDist d N` is contained in `cubeSet d`
($[-6, 6]^d$). -/
theorem support_roundedCubeDist_subset_cubeSet {d N : ℕ} (hN : 0 < N) :
    ((roundedCubeDist d N).support : Set (EuclideanSpace ℝ (Fin d))) ⊆ cubeSet d := by
  intro x hx
  rw [Finset.mem_coe, Finsupp.mem_support_iff, roundedCubeDist_def, Finsupp.finsetSum_apply] at hx
  obtain ⟨m, hm, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  have hxeq : x = gridPoint N m := by
    by_contra hne_pt
    exact hne (by simp [Finsupp.single_eq_of_ne hne_pt])
  rw [hxeq]
  exact gridPoint_mem_cubeSet_of_mem_gridBox hN hm

/-- For `0 < N`, `roundedCubeDist d N` is a finitely supported probability distribution on
`EuclideanSpace ℝ (Fin d)`. -/
theorem isProbMeasure_roundedCubeDist {d N : ℕ} (hN : 0 < N) :
    (roundedCubeDist d N).IsProbMeasure := by
  rw [Finsupp.isProbMeasure_iff]
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [roundedCubeDist_def, Finsupp.finsetSum_apply]
    refine Finset.sum_nonneg fun m _ ↦ ?_
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (roundedCubeWeight_nonneg N m)
      ((Finsupp.isProbMeasure_single (gridPoint N m)).nonneg x)
  · rw [roundedCubeDist_def, Finsupp.mass_sum]
    have hcongr : ∑ m ∈ gridBox d N,
        (roundedCubeWeight N m • Finsupp.single (gridPoint N m) (1 : ℝ)).mass =
        ∑ m ∈ gridBox d N, ∫ y in shiftedGridCell N m, cubeDensity y := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finsupp.mass_smul, Finsupp.mass_single, mul_one,
        roundedCubeWeight_eq_setIntegral_shiftedGridCell hN m]
    rw [hcongr]
    have hpw : Set.PairwiseDisjoint (gridBox d N : Set (Fin d → ℤ))
        (shiftedGridCell (d := d) N) :=
      (pairwiseDisjoint_shiftedGridCell hN).subset (Set.subset_univ _)
    rw [← MeasureTheory.integral_biUnion_finset (gridBox d N)
      (fun m _ ↦ measurableSet_shiftedGridCell N m) hpw
      (fun m _ ↦ (integrable_cubeDensity d).integrableOn)]
    have hcompl : ∀ y : EuclideanSpace ℝ (Fin d),
        y ∉ (⋃ m ∈ gridBox d N, shiftedGridCell N m) → cubeDensity y = 0 :=
      fun y hy ↦ cubeDensity_eq_zero_of_notMem_cubeSet
        (fun hcube ↦ hy (cubeSet_subset_biUnion_shiftedGridCell hN hcube))
    rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
    exact integral_cubeDensity d

/-- For `0 < N`, `roundedCubeDist d N` is symmetric under negation: $P(-x) = P(x)$. -/
theorem roundedCubeDist_neg {d N : ℕ} (hN : 0 < N) (x : EuclideanSpace ℝ (Fin d)) :
    roundedCubeDist d N (-x) = roundedCubeDist d N x := by
  by_cases hx : x ∈ Set.range (gridPoint (d := d) N)
  · obtain ⟨m, rfl⟩ := hx
    rw [← gridPoint_neg, roundedCubeDist_gridPoint_eq_weight hN (-m),
      roundedCubeWeight_neg, roundedCubeDist_gridPoint_eq_weight hN m]
  · have hnx : -x ∉ Set.range (gridPoint (d := d) N) := by
      rintro ⟨m, hm⟩
      apply hx
      refine ⟨-m, ?_⟩
      rw [gridPoint_neg, hm, neg_neg]
    rw [roundedCubeDist_eq_zero_of_notMem_range hnx, roundedCubeDist_eq_zero_of_notMem_range hx]

/-- For `0 < N`, `roundedCubeDist d N` has mean zero on `EuclideanSpace ℝ (Fin d)`. -/
theorem mean_roundedCubeDist {d N : ℕ} (hN : 0 < N) :
    mean (roundedCubeDist d N) = 0 := by
  let negL : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := -LinearMap.id
  have hmap : Finsupp.mapDomain negL (roundedCubeDist d N) = roundedCubeDist d N := by
    ext x
    have hcoe : (negL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
        Equiv.neg (EuclideanSpace ℝ (Fin d)) := rfl
    rw [hcoe, Finsupp.mapDomain_equiv_apply, Equiv.neg_symm, Equiv.neg_apply,
      roundedCubeDist_neg hN]
  have hneg : -mean (roundedCubeDist d N) = mean (roundedCubeDist d N) := by
    have hm := mean_mapDomain_linearMap negL (roundedCubeDist d N)
    rw [hmap] at hm
    simpa [negL] using hm.symm
  ext k
  have hk := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z k) hneg
  simp only [PiLp.neg_apply, PiLp.zero_apply] at hk ⊢
  linarith

/-! ### 3. Grid shift contraction, common denominator, and near-invariant cube distribution -/

/-- Grid shift contraction: for `0 < N` and any integer vector `r : Fin d → ℤ`, the shift
distance of `roundedCubeDist d N` along `v = gridPoint N r` is at most
`‖gridPoint N r‖ / Real.sqrt 12`. -/
theorem shiftDist_roundedCubeDist_gridPoint_le {d N : ℕ} (hN : 0 < N) (r : Fin d → ℤ) :
    shiftDist (roundedCubeDist d N) (gridPoint N r) ≤
      ‖gridPoint N r‖ / Real.sqrt 12 := by
  classical
  set P : EuclideanSpace ℝ (Fin d) →₀ ℝ := roundedCubeDist d N
  set v : EuclideanSpace ℝ (Fin d) := gridPoint N r
  let B : Finset (Fin d → ℤ) := gridBox d N ∪ (gridBox d N).image (· + r)
  have hP_sum : P = ∑ m ∈ B, roundedCubeWeight N m • Finsupp.single (gridPoint N m) 1 := by
    rw [show P = roundedCubeDist d N from rfl, roundedCubeDist_def]
    refine Finset.sum_subset Finset.subset_union_left fun m _ hmnot ↦ ?_
    rw [roundedCubeWeight_eq_zero_of_notMem_gridBox hN hmnot, zero_smul]
  have htr_sum : translate v P =
      ∑ m ∈ B, roundedCubeWeight N (m - r) • Finsupp.single (gridPoint N m) 1 := by
    have hmap : translate v P =
        ∑ m ∈ gridBox d N, roundedCubeWeight N m • Finsupp.single (gridPoint N (m + r)) 1 := by
      rw [show P = roundedCubeDist d N from rfl, roundedCubeDist_def]
      have hind : ∀ S : Finset (Fin d → ℤ),
          translate v (∑ m ∈ S, roundedCubeWeight N m • Finsupp.single (gridPoint N m) (1 : ℝ)) =
            ∑ m ∈ S, roundedCubeWeight N m • Finsupp.single (gridPoint N (m + r)) 1 := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          rw [Finset.sum_insert ha, translate_add_finsupp,
            translate_smul_finsupp, translate_single, ih,
            ← gridPoint_add, Finset.sum_insert ha]
      exact hind (gridBox d N)
    rw [hmap]
    have himg : (∑ m ∈ gridBox d N,
        roundedCubeWeight N m • Finsupp.single (gridPoint N (m + r)) (1 : ℝ)) =
        ∑ m' ∈ (gridBox d N).image (· + r),
          roundedCubeWeight N (m' - r) • Finsupp.single (gridPoint N m') 1 := by
      refine Finset.sum_equiv (Equiv.addRight r) ?_ ?_
      · intro m
        simp only [Finset.mem_image, Equiv.coe_addRight]
        exact ⟨fun hm ↦ ⟨m, hm, rfl⟩, fun ⟨m₀, hm₀, heq⟩ ↦ by
          have hm_eq : m₀ = m := add_right_cancel heq
          exact hm_eq ▸ hm₀⟩
      · intro m _
        simp [Equiv.coe_addRight]
    rw [himg]
    refine Finset.sum_subset Finset.subset_union_right fun m _ hmnot ↦ ?_
    have hsub_not : m - r ∉ gridBox d N := by
      intro hmem
      exact hmnot (Finset.mem_image.mpr ⟨m - r, hmem, sub_add_cancel m r⟩)
    rw [roundedCubeWeight_eq_zero_of_notMem_gridBox hN hsub_not, zero_smul]
  have hdiff : P - translate v P =
      ∑ m ∈ B, (roundedCubeWeight N m - roundedCubeWeight N (m - r)) •
        Finsupp.single (gridPoint N m) 1 := by
    rw [htr_sum, hP_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [sub_smul]
  have hl1 : (P - translate v P).l1Norm ≤
      ∑ m ∈ B, |roundedCubeWeight N m - roundedCubeWeight N (m - r)| := by
    rw [hdiff]
    calc
      (∑ m ∈ B, (roundedCubeWeight N m - roundedCubeWeight N (m - r)) •
          Finsupp.single (gridPoint N m) (1 : ℝ)).l1Norm
        ≤ ∑ m ∈ B, ((roundedCubeWeight N m - roundedCubeWeight N (m - r)) •
            Finsupp.single (gridPoint N m) (1 : ℝ)).l1Norm :=
          Finsupp.l1Norm_sum_le B _
      _ = ∑ m ∈ B, |roundedCubeWeight N m - roundedCubeWeight N (m - r)| := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finsupp.l1Norm_smul, Finsupp.l1Norm_single, abs_one, mul_one]
  have hcell_bound : ∀ m : Fin d → ℤ,
      |roundedCubeWeight N m - roundedCubeWeight N (m - r)| ≤
        ∫ y in shiftedGridCell N m, |cubeDensity (y - v) - cubeDensity y| := by
    intro m
    have hw1 : roundedCubeWeight N m = ∫ y in shiftedGridCell N m, cubeDensity y :=
      roundedCubeWeight_eq_setIntegral_shiftedGridCell hN m
    have hw2 : roundedCubeWeight N (m - r) =
        ∫ y in shiftedGridCell N m, cubeDensity (y - v) := by
      rw [roundedCubeWeight_def, shiftedGridCell_eq_image hN m,
        (measurePreserving_add_left volume (gridPoint N m)).setIntegral_image_emb
          (MeasurableEquiv.addLeft (gridPoint N m)).measurableEmbedding
          (fun y ↦ cubeDensity (y - v)) (gridCell d N)]
      refine setIntegral_congr_fun (measurableSet_gridCell d N) fun z _ ↦ ?_
      have hpt : gridPoint N (m - r) + z = gridPoint N m + z - v := by
        simp only [v, gridPoint_sub]
        abel
      rw [hpt]
    have hint1 : IntegrableOn cubeDensity (shiftedGridCell N m) :=
      (integrable_cubeDensity d).integrableOn
    have hint2 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ cubeDensity (y - v))
        (shiftedGridCell N m) := by
      have heq_fn : (fun y : EuclideanSpace ℝ (Fin d) ↦ cubeDensity (y - v)) =
          fun y ↦ cubeDensity (y + -v) := by
        ext y
        rw [sub_eq_add_neg]
      rw [heq_fn]
      exact ((integrable_cubeDensity d).comp_add_right (-v)).integrableOn
    rw [hw1, hw2, ← integral_sub hint1 hint2]
    calc
      |∫ y in shiftedGridCell N m, (cubeDensity y - cubeDensity (y - v))|
        = ‖∫ y in shiftedGridCell N m, (cubeDensity y - cubeDensity (y - v))‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ y in shiftedGridCell N m, ‖cubeDensity y - cubeDensity (y - v)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ y in shiftedGridCell N m, |cubeDensity (y - v) - cubeDensity y| := by
          refine setIntegral_congr_fun (measurableSet_shiftedGridCell N m) fun y _ ↦ ?_
          rw [Real.norm_eq_abs, abs_sub_comm]
  have hint_abs : Integrable
      (fun y : EuclideanSpace ℝ (Fin d) ↦ |cubeDensity (y - v) - cubeDensity y|) := by
    simpa only [sub_eq_add_neg] using integrable_abs_cubeDensity_shift_sub (-v)
  have hpw : Set.PairwiseDisjoint (B : Set (Fin d → ℤ))
      (shiftedGridCell (d := d) N) :=
    (pairwiseDisjoint_shiftedGridCell hN).subset (Set.subset_univ _)
  have hsum_le : ∑ m ∈ B, |roundedCubeWeight N m - roundedCubeWeight N (m - r)| ≤
      ∫ y : EuclideanSpace ℝ (Fin d), |cubeDensity (y - v) - cubeDensity y| := by
    calc
      ∑ m ∈ B, |roundedCubeWeight N m - roundedCubeWeight N (m - r)|
        ≤ ∑ m ∈ B, ∫ y in shiftedGridCell N m, |cubeDensity (y - v) - cubeDensity y| :=
          Finset.sum_le_sum fun m _ ↦ hcell_bound m
      _ = ∫ y in ⋃ m ∈ B, shiftedGridCell N m, |cubeDensity (y - v) - cubeDensity y| :=
          (MeasureTheory.integral_biUnion_finset B
            (fun m _ ↦ measurableSet_shiftedGridCell N m) hpw
            (fun m _ ↦ hint_abs.integrableOn)).symm
      _ ≤ ∫ y : EuclideanSpace ℝ (Fin d), |cubeDensity (y - v) - cubeDensity y| :=
          setIntegral_le_integral hint_abs (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
  rw [shiftDist_eq_half_l1Norm_sub]
  calc
    (1 / 2 : ℝ) * (P - translate v P).l1Norm
      ≤ (1 / 2 : ℝ) * ∑ m ∈ B, |roundedCubeWeight N m - roundedCubeWeight N (m - r)| :=
        mul_le_mul_of_nonneg_left hl1 (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ∫ y : EuclideanSpace ℝ (Fin d), |cubeDensity (y - v) - cubeDensity y| :=
        mul_le_mul_of_nonneg_left hsum_le (by norm_num)
    _ ≤ ‖v‖ / Real.sqrt 12 :=
        half_integral_abs_cubeDensity_sub_shift_le v

private lemma inv_sqrt_twelve_lt_one_third : (1 : ℝ) / Real.sqrt 12 < 1 / 3 := by
  have h3_lt : (3 : ℝ) < Real.sqrt 12 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact one_div_lt_one_div_of_lt (by norm_num) h3_lt

/-- For `0 < N` and any grid vector `gridPoint N r` in the unit ball (`‖gridPoint N r‖ ≤ 1`),
the shift distance of `roundedCubeDist d N` is strictly less than `1 / 3`. -/
theorem shiftDist_roundedCubeDist_gridPoint_lt_one_third {d N : ℕ} (hN : 0 < N)
    {r : Fin d → ℤ} (hr : ‖gridPoint N r‖ ≤ 1) :
    shiftDist (roundedCubeDist d N) (gridPoint N r) < 1 / 3 := by
  calc
    shiftDist (roundedCubeDist d N) (gridPoint N r)
      ≤ ‖gridPoint N r‖ / Real.sqrt 12 := shiftDist_roundedCubeDist_gridPoint_le hN r
    _ ≤ 1 / Real.sqrt 12 := by gcongr
    _ < 1 / 3 := inv_sqrt_twelve_lt_one_third

/-- For `0 < N` and any grid vector `gridPoint N r` in the unit ball (`‖gridPoint N r‖ ≤ 1`),
the shift distance of `roundedCubeDist d N` is at most `1 / 3`. -/
theorem shiftDist_roundedCubeDist_gridPoint_le_one_third {d N : ℕ} (hN : 0 < N)
    {r : Fin d → ℤ} (hr : ‖gridPoint N r‖ ≤ 1) :
    shiftDist (roundedCubeDist d N) (gridPoint N r) ≤ 1 / 3 :=
  (shiftDist_roundedCubeDist_gridPoint_lt_one_third hN hr).le

/-- Embedding $\mathbb{Q}^d \hookrightarrow \mathbb{R}^d$ into `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def ratToEuclidean {d : ℕ} (w : Fin d → ℚ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun k ↦ (w k : ℝ))

/-- Definitional unfolding of `ratToEuclidean`. -/
theorem ratToEuclidean_def {d : ℕ} (w : Fin d → ℚ) :
    ratToEuclidean w = WithLp.toLp 2 (fun k ↦ (w k : ℝ)) := by
  rfl

@[simp, grind =]
theorem ratToEuclidean_apply {d : ℕ} (w : Fin d → ℚ) (k : Fin d) :
    ratToEuclidean w k = (w k : ℝ) := by
  rfl

/-- Product of all coordinate denominators of a family `q : Fin n → Fin d → ℚ`. -/
def commonDenom {n d : ℕ} (q : Fin n → Fin d → ℚ) : ℕ :=
  ∏ i : Fin n, ∏ k : Fin d, (q i k).den

/-- Definitional unfolding of `commonDenom`. -/
theorem commonDenom_def {n d : ℕ} (q : Fin n → Fin d → ℚ) :
    commonDenom q = ∏ i : Fin n, ∏ k : Fin d, (q i k).den := by
  rfl

/-- `commonDenom q` is strictly positive for every `q : Fin n → Fin d → ℚ`. -/
theorem commonDenom_pos {n d : ℕ} (q : Fin n → Fin d → ℚ) : 0 < commonDenom q :=
  Finset.prod_pos fun i _ ↦ Finset.prod_pos fun k _ ↦ (q i k).pos

/-- Integer numerator vector placing `q i` over the common denominator `commonDenom q`. -/
def scaledNumerator {n d : ℕ} (q : Fin n → Fin d → ℚ) (i : Fin n) (k : Fin d) : ℤ :=
  (q i k).num * ((commonDenom q / (q i k).den : ℕ) : ℤ)

/-- Definitional unfolding of `scaledNumerator`. -/
theorem scaledNumerator_def {n d : ℕ} (q : Fin n → Fin d → ℚ) (i : Fin n) (k : Fin d) :
    scaledNumerator q i k = (q i k).num * ((commonDenom q / (q i k).den : ℕ) : ℤ) := by
  rfl

/-- Every vector `ratToEuclidean (q i)` lies in the lattice `gridPoint (commonDenom q)`. -/
theorem ratToEuclidean_eq_gridPoint_commonDenom {n d : ℕ} (q : Fin n → Fin d → ℚ)
    (i : Fin n) :
    ratToEuclidean (q i) = gridPoint (commonDenom q) (scaledNumerator q i) := by
  ext k
  rw [ratToEuclidean_apply, gridPoint_apply, scaledNumerator_def]
  have hdvd1 : (q i k).den ∣ ∏ k' : Fin d, (q i k').den :=
    Finset.dvd_prod_of_mem (fun k' ↦ (q i k').den) (Finset.mem_univ k)
  have hdvd2 : (∏ k' : Fin d, (q i k').den) ∣ commonDenom q :=
    Finset.dvd_prod_of_mem (fun i' ↦ ∏ k' : Fin d, (q i' k').den) (Finset.mem_univ i)
  have hdvd : (q i k).den ∣ commonDenom q := dvd_trans hdvd1 hdvd2
  set c : ℕ := commonDenom q / (q i k).den
  have hN_eq : commonDenom q = (q i k).den * c := (Nat.mul_div_cancel' hdvd).symm
  have hc_ne : (c : ℝ) ≠ 0 := by
    have hpos : 0 < commonDenom q := commonDenom_pos q
    rw [hN_eq] at hpos
    exact Nat.cast_ne_zero.mpr (Nat.pos_of_mul_pos_left hpos).ne'
  rw [hN_eq]
  push_cast
  rw [mul_div_mul_right ((q i k).num : ℝ) ((q i k).den : ℝ) hc_ne, ← Rat.cast_def]

/-- Rational-coordinate formulation of the near-invariant cube distribution: for any family
`q : Fin n → Fin d → ℚ` with Euclidean norm at most `1`, `roundedCubeDist d (commonDenom q)` is a
finitely supported mean-zero probability distribution on `cubeSet d` with shift distance strictly
below `1 / 3` at every `ratToEuclidean (q i)`. -/
theorem exists_cube_probMeasure_of_rat {n d : ℕ} (q : Fin n → Fin d → ℚ)
    (hq : ∀ i : Fin n, ‖ratToEuclidean (q i)‖ ≤ 1) :
    ∃ P : EuclideanSpace ℝ (Fin d) →₀ ℝ,
      P.IsProbMeasure ∧
      (P.support : Set (EuclideanSpace ℝ (Fin d))) ⊆ cubeSet d ∧
      mean P = 0 ∧
      ∀ i : Fin n, shiftDist P (ratToEuclidean (q i)) < 1 / 3 := by
  have hN : 0 < commonDenom q := commonDenom_pos q
  refine ⟨roundedCubeDist d (commonDenom q), isProbMeasure_roundedCubeDist hN,
    support_roundedCubeDist_subset_cubeSet hN, mean_roundedCubeDist hN, fun i ↦ ?_⟩
  have hqi := ratToEuclidean_eq_gridPoint_commonDenom q i
  have hr_norm : ‖gridPoint (commonDenom q) (scaledNumerator q i)‖ ≤ 1 := by
    rw [← hqi]
    exact hq i
  rw [hqi]
  exact shiftDist_roundedCubeDist_gridPoint_lt_one_third hN hr_norm

/-- Strict form of the near-invariant cube distribution existence theorem: for any rational
vectors $v_1, \dots, v_n \in \mathbb{Q}^d \subseteq \mathbb{R}^d$ satisfying $\|v_i\|_2 \le 1$,
there exists a finitely supported mean-zero probability distribution $P$ supported on $[-6, 6]^d$
with $\Delta(P, v_i) < 1/3$ for every $i$. -/
theorem exists_cube_probMeasure_lt {n d : ℕ}
    (v : Fin n → EuclideanSpace ℝ (Fin d))
    (hv_rat : ∀ (i : Fin n) (k : Fin d), ∃ q : ℚ, v i k = q)
    (hv_norm : ∀ i : Fin n, ‖v i‖ ≤ 1) :
    ∃ P : EuclideanSpace ℝ (Fin d) →₀ ℝ,
      P.IsProbMeasure ∧
      (P.support : Set (EuclideanSpace ℝ (Fin d))) ⊆ cubeSet d ∧
      mean P = 0 ∧
      ∀ i : Fin n, shiftDist P (v i) < 1 / 3 := by
  choose q hq using hv_rat
  have hv_eq : ∀ i : Fin n, v i = ratToEuclidean (q i) := by
    intro i
    ext k
    exact hq i k
  have hq_norm : ∀ i : Fin n, ‖ratToEuclidean (q i)‖ ≤ 1 := by
    intro i
    rw [← hv_eq i]
    exact hv_norm i
  obtain ⟨P, hP_prob, hP_supp, hP_mean, hP_shift⟩ := exists_cube_probMeasure_of_rat q hq_norm
  refine ⟨P, hP_prob, hP_supp, hP_mean, fun i ↦ ?_⟩
  rw [hv_eq i]
  exact hP_shift i

/-- **A near-invariant distribution in the cube**:
Let $v_1, \dots, v_n \in \mathbb{Q}^d$ satisfy $\|v_i\|_2 \le 1$. There is a finitely supported
probability distribution $P$ on $[-6, 6]^d$ with mean zero and $\Delta(P, v_i) \le 1 / 3$ for all
$i = 1, \dots, n$. -/
theorem exists_cube_probMeasure {n d : ℕ}
    (v : Fin n → EuclideanSpace ℝ (Fin d))
    (hv_rat : ∀ (i : Fin n) (k : Fin d), ∃ q : ℚ, v i k = q)
    (hv_norm : ∀ i : Fin n, ‖v i‖ ≤ 1) :
    ∃ P : EuclideanSpace ℝ (Fin d) →₀ ℝ,
      P.IsProbMeasure ∧
      (P.support : Set (EuclideanSpace ℝ (Fin d))) ⊆ cubeSet d ∧
      mean P = 0 ∧
      ∀ i : Fin n, shiftDist P (v i) ≤ 1 / 3 := by
  obtain ⟨P, hP_prob, hP_supp, hP_mean, hP_shift⟩ :=
    exists_cube_probMeasure_lt v hv_rat hv_norm
  exact ⟨P, hP_prob, hP_supp, hP_mean, fun i ↦ (hP_shift i).le⟩

/-! ### 4. Non-degenerate Pythagorean rational witness in $\mathbb{R}^2$ -/

/-- Concrete intended-domain witness in `EuclideanSpace ℝ (Fin 2)` using the orthogonal
Pythagorean unit vectors $v_0 = (3/5, 4/5)$ and $v_1 = (-4/5, 3/5)$, verifying that all hypotheses
and conclusions of `exists_cube_probMeasure` are non-vacuously and simultaneously satisfied on
non-axis-aligned rational unit vectors. -/
theorem exists_cube_probMeasure_pythagorean_fin2 :
    ∃ (v : Fin 2 → EuclideanSpace ℝ (Fin 2)) (P : EuclideanSpace ℝ (Fin 2) →₀ ℝ),
      (∀ i k, v i k ≠ 0) ∧
      (∀ i, ‖v i‖ = 1) ∧
      (∀ i k, ∃ q : ℚ, v i k = q) ∧
      P.IsProbMeasure ∧
      (P.support : Set (EuclideanSpace ℝ (Fin 2))) ⊆ cubeSet 2 ∧
      mean P = 0 ∧
      ∀ i : Fin 2, shiftDist P (v i) < 1 / 3 := by
  let q : Fin 2 → Fin 2 → ℚ := ![![3 / 5, 4 / 5], ![-4 / 5, 3 / 5]]
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ ratToEuclidean (q i)
  have hv_nz : ∀ i k, v i k ≠ 0 := by
    intro i k
    fin_cases i <;> fin_cases k <;> simp [v, q]
  have hv_norm_eq : ∀ i, ‖v i‖ = 1 := by
    intro i
    have hsq : ‖v i‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      fin_cases i <;> simp [v, q] <;> norm_num
    exact (sq_eq_sq₀ (norm_nonneg (v i)) zero_le_one).mp hsq
  have hv_rat : ∀ i k, ∃ r : ℚ, v i k = r := fun i k ↦ ⟨q i k, rfl⟩
  obtain ⟨P, hP_prob, hP_supp, hP_mean, hP_shift⟩ :=
    exists_cube_probMeasure_lt v hv_rat (fun i ↦ (hv_norm_eq i).le)
  exact ⟨v, P, hv_nz, hv_norm_eq, hv_rat, hP_prob, hP_supp, hP_mean, hP_shift⟩

end Papers.arxiv_2609_20979
