module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph-Uwe Börner, Stefan Güttel, Thomas
   Günther, "Scalable parallel 3-D TEM inversion via rational approximation of the matrix
   exponential", arXiv:2605.19951, https://arxiv.org/abs/2605.19951v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19951.GaussNewtonLSQR
public import Papers.arxiv_2605_19951.JacobianAndAdjoint
public import Papers.arxiv_2605_19951.NedelecDiscretization
public import Papers.arxiv_2605_19951.RationalExponential
public import Papers.arxiv_2605_19951.RaviartThomasRegularization

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# 3-D Synthetic TEM Model, Parallel Scaling, and End-to-End Inversion Integration

Formalization of Sections 4 and 5 (*Synthetic examples* and *Conclusion*,
`main.tex` lines 584–792) of Ralph-Uwe Börner, Stefan Güttel, and
Thomas Günther, *Scalable Parallel 3-D TEM Inversion via Rational Approximation of the Matrix
Exponential* (`arXiv:2605.19951v1`), with an end-to-end integration link across Nédélec
discretization, rational matrix-exponential forward solver, $RT_0$ regularization, and
Gauss–Newton–LSQR optimization.

## Main declarations

- **3-D synthetic conductivity model & anomalies**: `TEMInversion.synthBox`,
  `TEMInversion.synthConductivity`, `TEMInversion.synthConductivity_bounds`,
  `TEMInversion.synthConductivity_pos`, `TEMInversion.log_synthConductivity_mem_Icc`,
  `TEMInversion.condBlock1`, `TEMInversion.condBlock2`, `TEMInversion.resBlock1`,
  `TEMInversion.resBlock2`, `TEMInversion.synthBlocks_dims_and_depth`,
  `TEMInversion.synthBlocks_pairwise_disjoint`, `TEMInversion.synthConductivity_concrete_values`.
- **Survey specification & $\partial_t B_z$ curl observation**: `TEMInversion.txLoopSide`,
  `TEMInversion.synthDofs`, `TEMInversion.synthPolesFull`, `TEMInversion.synthPolesReduced`,
  `TEMInversion.synthNumReceivers`, `TEMInversion.synthNumTimeChannels`,
  `TEMInversion.receiverGridPos`, `TEMInversion.receiverGridPos_z_eq_zero`,
  `TEMInversion.receiverGridPos_card`, `TEMInversion.receiverGridPos_span_15`,
  `TEMInversion.receiverGridPos_span_20`, `TEMInversion.not_exists_seven_grid_15_spanning_60`,
  `TEMInversion.logTimeChannel`, `TEMInversion.strictMono_logTimeChannel`,
  `TEMInversion.logTimeChannel_zero`, `TEMInversion.logTimeChannel_last`,
  `TEMInversion.logTimeChannel_mem_Icc`, `TEMInversion.curl3D_nedelecLocalEdgeFields`,
  `TEMInversion.curlVertObsMatrix`, `TEMInversion.curlVertObsMatrix_mulVec`,
  `TEMInversion.curlVertObsMatrix_mulVec_eq_curl3D_sum`.
- **Gauss–Newton linear runtime & parallel scaling**: `TEMInversion.gnLinearRuntime`,
  `TEMInversion.gnLinearRuntime_add`, `TEMInversion.gnLinearRuntime_mono`,
  `TEMInversion.parallelCriticalPath`, `TEMInversion.parallelCriticalPath_eq_div_of_dvd`,
  `TEMInversion.parallelCriticalPath_sixteen_scaling`,
  `TEMInversion.exists_rankOf_card_localPoleFinset_le`, `TEMInversion.eulerSequentialCost`,
  `TEMInversion.criticalPath_rba_lt_euler`, `TEMInversion.serial_rba_gt_euler_of_one_rank`,
  `TEMInversion.exists_channel_threshold_rba_lt_euler`.
- **End-to-end 2-tetrahedron TEM integration witness**: `TEMInversion.synthForwardData`,
  `TEMInversion.synthLinearizedData`, `TEMInversion.twoTetObsMatrix`,
  `TEMInversion.twoTet_rba_rt0_gn_integration_witness`.

## Source correspondence

- `main.tex`: Section 4.2 (`lines 613–642`), Sections 4.3–4.4 & 5
  (`lines 716–792`), and end-to-end integration across Sections 2–4 (`lines 584–771`).

## Formalization Notes

- Statement discrepancy in Section 4.2 (`line 629`): the text describes 49 receivers in a
  regular `7 × 7` grid with spacing `15 m` as covering `[-60, 60]` m horizontally. Since a
  `7`-point grid has `6` intervals, `15 m` spacing spans `6 * 15 = 90 m` (`[-45, 45]` when centered,
  `receiverGridPos_span_15`), whereas spanning `[-60, 60]` requires `20 m` spacing
  (`receiverGridPos_span_20`, `not_exists_seven_grid_15_spanning_60`).
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace

namespace TEMInversion

section SyntheticModelAndSurvey

/-- Axis-aligned rectangular 3-D box `[x₀, x₁] × [y₀, y₁] × [z₀, z₁]` in `ℝ³`. -/
def synthBox (x₀ x₁ y₀ y₁ z₀ z₁ : ℝ) : Set (Fin 3 → ℝ) :=
  {r | x₀ ≤ r 0 ∧ r 0 ≤ x₁ ∧ y₀ ≤ r 1 ∧ r 1 ≤ y₁ ∧ z₀ ≤ r 2 ∧ r 2 ≤ z₁}
theorem synthBox_def (x₀ x₁ y₀ y₁ z₀ z₁ : ℝ) : synthBox x₀ x₁ y₀ y₁ z₀ z₁ =
    {r | x₀ ≤ r 0 ∧ r 0 ≤ x₁ ∧ y₀ ≤ r 1 ∧ r 1 ≤ y₁ ∧ z₀ ≤ r 2 ∧ r 2 ≤ z₁} := rfl
@[simp, grind =] theorem mem_synthBox_iff (x₀ x₁ y₀ y₁ z₀ z₁ : ℝ) (r : Fin 3 → ℝ) :
    r ∈ synthBox x₀ x₁ y₀ y₁ z₀ z₁ ↔
      x₀ ≤ r 0 ∧ r 0 ≤ x₁ ∧ y₀ ≤ r 1 ∧ r 1 ≤ y₁ ∧ z₀ ≤ r 2 ∧ r 2 ≤ z₁ := Iff.rfl

private lemma synthBox_disjoint_of_coord_lt {x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ z₀ z₁ z₂ z₃ : ℝ}
    (h : x₁ < x₂ ∨ y₁ < y₂) :
    Disjoint (synthBox x₀ x₁ y₀ y₁ z₀ z₁) (synthBox x₂ x₃ y₂ y₃ z₂ z₃) := by
  rw [Set.disjoint_left]; intro r h1 h2; rw [mem_synthBox_iff] at h1 h2
  rcases h with hx | hy <;> linarith

/-- Synthetic 3-D electrical conductivity `σ(r)` (`S/m`): background `0.1 S/m`, conductive blocks
`cond₁ ∪ cond₂` at `1 S/m`, and resistive blocks `res₁ ∪ res₂` at `0.01 S/m`. -/
noncomputable def synthConductivity (cond₁ cond₂ res₁ res₂ : Set (Fin 3 → ℝ))
    (r : Fin 3 → ℝ) : ℝ :=
  @ite ℝ (r ∈ cond₁ ∨ r ∈ cond₂) (Classical.propDecidable _) 1
    (@ite ℝ (r ∈ res₁ ∨ r ∈ res₂) (Classical.propDecidable _) (1 / 100) (1 / 10))
theorem synthConductivity_def (cond₁ cond₂ res₁ res₂ : Set (Fin 3 → ℝ)) (r : Fin 3 → ℝ) :
    synthConductivity cond₁ cond₂ res₁ res₂ r =
      @ite ℝ (r ∈ cond₁ ∨ r ∈ cond₂) (Classical.propDecidable _) 1
        (@ite ℝ (r ∈ res₁ ∨ r ∈ res₂) (Classical.propDecidable _) (1 / 100) (1 / 10)) := rfl

/-- Uniform conductivity bounds `0.01 ≤ σ(r) ≤ 1` for `TEMInversion.synthConductivity`. -/
theorem synthConductivity_bounds (cond₁ cond₂ res₁ res₂ : Set (Fin 3 → ℝ)) (r : Fin 3 → ℝ) :
    0.01 ≤ synthConductivity cond₁ cond₂ res₁ res₂ r ∧
      synthConductivity cond₁ cond₂ res₁ res₂ r ≤ 1 := by
  rw [synthConductivity_def]; split_ifs <;> constructor <;> norm_num

/-- Strict positivity `0 < σ(r)` of `TEMInversion.synthConductivity`. -/
theorem synthConductivity_pos (cond₁ cond₂ res₁ res₂ : Set (Fin 3 → ℝ)) (r : Fin 3 → ℝ) :
    0 < synthConductivity cond₁ cond₂ res₁ res₂ r :=
  lt_of_lt_of_le (by norm_num) (synthConductivity_bounds cond₁ cond₂ res₁ res₂ r).1

/-- Boundedness of log-conductivity `log σ(r) ∈ [log (1 / 100), 0]`. -/
theorem log_synthConductivity_mem_Icc (cond₁ cond₂ res₁ res₂ : Set (Fin 3 → ℝ))
    (r : Fin 3 → ℝ) :
    Real.log (synthConductivity cond₁ cond₂ res₁ res₂ r) ∈ Set.Icc (Real.log (1 / 100)) 0 := by
  have h := synthConductivity_bounds cond₁ cond₂ res₁ res₂ r
  refine ⟨Real.log_le_log (by norm_num) (by linarith [h.1]), ?_⟩
  rw [← Real.log_one]; exact Real.log_le_log (synthConductivity_pos cond₁ cond₂ res₁ res₂ r) h.2

/-- First concrete conductive `25 × 25 × 5 m³` block at depth `10 m` (`z ∈ [-15, -10]`). -/
def condBlock1 : Set (Fin 3 → ℝ) := synthBox (-35) (-10) (-35) (-10) (-15) (-10)
theorem condBlock1_def : condBlock1 = synthBox (-35) (-10) (-35) (-10) (-15) (-10) := rfl
/-- Second concrete conductive `25 × 25 × 5 m³` block at depth `10 m` (`z ∈ [-15, -10]`). -/
def condBlock2 : Set (Fin 3 → ℝ) := synthBox 10 35 10 35 (-15) (-10)
theorem condBlock2_def : condBlock2 = synthBox 10 35 10 35 (-15) (-10) := rfl
/-- First concrete resistive `25 × 25 × 5 m³` block at depth `10 m` (`z ∈ [-15, -10]`). -/
def resBlock1 : Set (Fin 3 → ℝ) := synthBox (-35) (-10) 10 35 (-15) (-10)
theorem resBlock1_def : resBlock1 = synthBox (-35) (-10) 10 35 (-15) (-10) := rfl
/-- Second concrete resistive `25 × 25 × 5 m³` block at depth `10 m` (`z ∈ [-15, -10]`). -/
def resBlock2 : Set (Fin 3 → ℝ) := synthBox 10 35 (-35) (-10) (-15) (-10)
theorem resBlock2_def : resBlock2 = synthBox 10 35 (-35) (-10) (-15) (-10) := rfl

/-- Exact `25 × 25 × 5 m³` dimensions, volume `3125 m³`, depth `z ∈ [-15, -10]`, and nonemptiness
of `condBlock1`, `condBlock2`, `resBlock1`, and `resBlock2`. -/
theorem synthBlocks_dims_and_depth :
    ((-10 : ℝ) - (-35) = 25 ∧ (-10 : ℝ) - (-15) = 5 ∧
      (35 : ℝ) - 10 = 25 ∧ (25 : ℝ) * 25 * 5 = 3125) ∧
      (![(-22.5 : ℝ), -22.5, -12.5] ∈ condBlock1 ∧ ![22.5, 22.5, -12.5] ∈ condBlock2 ∧
        ![(-22.5 : ℝ), 22.5, -12.5] ∈ resBlock1 ∧ ![22.5, -22.5, -12.5] ∈ resBlock2) ∧
      (∀ r ∈ condBlock1 ∪ condBlock2 ∪ resBlock1 ∪ resBlock2,
        r 2 ∈ Set.Icc (-15 : ℝ) (-10)) := by
  refine ⟨by norm_num, ⟨by rw [condBlock1_def, mem_synthBox_iff]; norm_num,
    by rw [condBlock2_def, mem_synthBox_iff]; norm_num,
    by rw [resBlock1_def, mem_synthBox_iff]; norm_num,
    by rw [resBlock2_def, mem_synthBox_iff]; norm_num⟩, fun r hr ↦ ?_⟩
  rcases hr with ((hr | hr) | hr) | hr <;>
    [rw [condBlock1_def, mem_synthBox_iff] at hr; rw [condBlock2_def, mem_synthBox_iff] at hr;
      rw [resBlock1_def, mem_synthBox_iff] at hr; rw [resBlock2_def, mem_synthBox_iff] at hr] <;>
    exact ⟨hr.2.2.2.2.1, hr.2.2.2.2.2⟩

/-- Pairwise disjointness of all four synthetic anomaly blocks. -/
theorem synthBlocks_pairwise_disjoint :
    Disjoint condBlock1 condBlock2 ∧ Disjoint condBlock1 resBlock1 ∧
      Disjoint condBlock1 resBlock2 ∧ Disjoint condBlock2 resBlock1 ∧
      Disjoint condBlock2 resBlock2 ∧ Disjoint resBlock1 resBlock2 :=
  ⟨synthBox_disjoint_of_coord_lt (Or.inl (by norm_num)),
    synthBox_disjoint_of_coord_lt (Or.inr (by norm_num)),
    synthBox_disjoint_of_coord_lt (Or.inl (by norm_num)),
    (synthBox_disjoint_of_coord_lt (Or.inl (by norm_num))).symm,
    (synthBox_disjoint_of_coord_lt (Or.inr (by norm_num))).symm,
    synthBox_disjoint_of_coord_lt (Or.inl (by norm_num))⟩

/-- Exact conductivity evaluation on the concrete synthetic anomaly blocks (`1 S/m` on conductive
blocks, `0.01 S/m` on resistive blocks, `0.1 S/m` in the background). -/
theorem synthConductivity_concrete_values (r : Fin 3 → ℝ) :
    ((r ∈ condBlock1 ∨ r ∈ condBlock2) →
        synthConductivity condBlock1 condBlock2 resBlock1 resBlock2 r = 1) ∧
      ((r ∈ resBlock1 ∨ r ∈ resBlock2) →
        synthConductivity condBlock1 condBlock2 resBlock1 resBlock2 r = 1 / 100) ∧
      (r ∉ condBlock1 → r ∉ condBlock2 → r ∉ resBlock1 → r ∉ resBlock2 →
        synthConductivity condBlock1 condBlock2 resBlock1 resBlock2 r = 1 / 10) := by
  have hd := synthBlocks_pairwise_disjoint
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun hc1 hc2 hr1 hr2 ↦ ?_⟩
  · rw [synthConductivity_def]; split_ifs; rfl
  · have hc1 : r ∉ condBlock1 := h.elim (fun hr ↦ Set.disjoint_right.mp hd.2.1 hr)
      (fun hr ↦ Set.disjoint_right.mp hd.2.2.1 hr)
    have hc2 : r ∉ condBlock2 := h.elim (fun hr ↦ Set.disjoint_right.mp hd.2.2.2.1 hr)
      (fun hr ↦ Set.disjoint_right.mp hd.2.2.2.2.1 hr)
    rw [synthConductivity_def]; split_ifs with hc
    · exact absurd hc (not_or.mpr ⟨hc1, hc2⟩)
    · rfl
  · rw [synthConductivity_def]; split_ifs with h1 h2
    · exact absurd h1 (not_or.mpr ⟨hc1, hc2⟩)
    · exact absurd h2 (not_or.mpr ⟨hr1, hr2⟩)
    · rfl

/-- Side length (`40 m`) of the surface square transmitter loop at `z = 0`. -/
def txLoopSide : ℝ := 40
/-- Number of Nédélec edge degrees of freedom (`N = 685,350`) in the synthetic experiment. -/
def synthDofs : ℕ := 685350
/-- Full number of rational poles (`42`) prior to conjugate-symmetry reduction. -/
def synthPolesFull : ℕ := 42
/-- Reduced number of complex shifted systems (`21`) after conjugate-symmetry reduction. -/
def synthPolesReduced : ℕ := 21
/-- Number of surface receiver stations (`49 = 7 × 7`). -/
def synthNumReceivers : ℕ := 49
/-- Number of logarithmically spaced time channels (`31`). -/
def synthNumTimeChannels : ℕ := 31
/-- Conjugate symmetry halves the `42` poles to `21` complex shifted systems. -/
theorem synthPolesFull_eq_two_mul_reduced : synthPolesFull = 2 * synthPolesReduced := by decide

/-- Regular `7 × 7` surface receiver station coordinates at `z = 0` centered at `(0, 0, 0)`:
`((i - 3) * spacing, (j - 3) * spacing, 0)`. -/
noncomputable def receiverGridPos (spacing : ℝ) (i j : Fin 7) : Fin 3 → ℝ :=
  ![((i : ℝ) - 3) * spacing, ((j : ℝ) - 3) * spacing, 0]
theorem receiverGridPos_def (spacing : ℝ) (i j : Fin 7) :
    receiverGridPos spacing i j = ![((i : ℝ) - 3) * spacing, ((j : ℝ) - 3) * spacing, 0] := rfl
@[simp, grind =] theorem receiverGridPos_z_eq_zero (spacing : ℝ) (i j : Fin 7) :
    receiverGridPos spacing i j 2 = 0 := rfl

/-- Injectivity of `TEMInversion.receiverGridPos` on `Fin 7 × Fin 7` whenever `spacing ≠ 0`. -/
theorem receiverGridPos_injective {spacing : ℝ} (hsp : spacing ≠ 0) :
    Function.Injective (fun p : Fin 7 × Fin 7 ↦ receiverGridPos spacing p.1 p.2) := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
  have hx := congrFun heq 0; have hy := congrFun heq 1
  simp only [receiverGridPos_def, Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy
  have hi : (i₁ : ℝ) = (i₂ : ℝ) := by linarith [mul_right_cancel₀ hsp hx]
  have hj : (j₁ : ℝ) = (j₂ : ℝ) := by linarith [mul_right_cancel₀ hsp hy]
  exact Prod.ext (Fin.ext (Nat.cast_injective hi)) (Fin.ext (Nat.cast_injective hj))

/-- Exact cardinality `49` of the `7 × 7` surface receiver grid when `spacing ≠ 0`. -/
theorem receiverGridPos_card {spacing : ℝ} (hsp : spacing ≠ 0) :
    (Finset.univ.image (fun p : Fin 7 × Fin 7 ↦ receiverGridPos spacing p.1 p.2)).card =
      synthNumReceivers := by
  rw [Finset.card_image_of_injective _ (receiverGridPos_injective hsp), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin]; decide

private lemma receiverGridPos_mem_Icc_of_nonneg {spacing : ℝ} (hsp : 0 ≤ spacing) (i j : Fin 7) :
    receiverGridPos spacing i j 0 ∈ Set.Icc (-3 * spacing) (3 * spacing) ∧
      receiverGridPos spacing i j 1 ∈ Set.Icc (-3 * spacing) (3 * spacing) := by
  have hi : (i : ℝ) ≤ 6 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hj : (j : ℝ) ≤ 6 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _; have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  simp only [receiverGridPos_def, Set.mem_Icc, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> constructor <;> nlinarith

/-- Centered `7 × 7` grid with `15 m` spacing spans `[-45, 45]` in both horizontal directions. -/
theorem receiverGridPos_span_15 :
    receiverGridPos 15 0 0 0 = -45 ∧ receiverGridPos 15 6 6 0 = 45 ∧
      ∀ i j : Fin 7, receiverGridPos 15 i j 0 ∈ Set.Icc (-45 : ℝ) 45 ∧
        receiverGridPos 15 i j 1 ∈ Set.Icc (-45 : ℝ) 45 := by
  refine ⟨by simp [receiverGridPos_def]; norm_num, by simp [receiverGridPos_def]; norm_num,
    fun i j ↦ ?_⟩
  have h := receiverGridPos_mem_Icc_of_nonneg (by norm_num : (0 : ℝ) ≤ 15) i j
  exact ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩

/-- Centered `7 × 7` grid with `20 m` spacing spans `[-60, 60]` in both horizontal directions. -/
theorem receiverGridPos_span_20 :
    receiverGridPos 20 0 0 0 = -60 ∧ receiverGridPos 20 6 6 0 = 60 ∧
      ∀ i j : Fin 7, receiverGridPos 20 i j 0 ∈ Set.Icc (-60 : ℝ) 60 ∧
        receiverGridPos 20 i j 1 ∈ Set.Icc (-60 : ℝ) 60 := by
  refine ⟨by simp [receiverGridPos_def]; norm_num, by simp [receiverGridPos_def]; norm_num,
    fun i j ↦ ?_⟩
  have h := receiverGridPos_mem_Icc_of_nonneg (by norm_num : (0 : ℝ) ≤ 20) i j
  exact ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩

/-- No uniform `7`-point line of spacing `15 m` can cover both `-60` and `60` (`6 * 15 = 90`). -/
theorem not_exists_seven_grid_15_spanning_60 :
    ¬ ∃ (x₀ s : ℝ), |s| = 15 ∧
      (∃ i : Fin 7, x₀ + (i : ℝ) * s = -60) ∧ (∃ j : Fin 7, x₀ + (j : ℝ) * s = 60) := by
  rintro ⟨x₀, s, hs, ⟨i, hi⟩, ⟨j, hj⟩⟩
  have hdiff : ((j : ℝ) - (i : ℝ)) * s = 120 := by linarith
  have hi_le : (i : ℝ) ≤ 6 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hj_le : (j : ℝ) ≤ 6 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _; have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have habs_ji : |(j : ℝ) - (i : ℝ)| ≤ 6 := abs_le.mpr ⟨by linarith, by linarith⟩
  have habs_prod : |((j : ℝ) - (i : ℝ)) * s| = 120 := by rw [hdiff]; norm_num
  rw [abs_mul, hs] at habs_prod; nlinarith

/-- Logarithmically spaced time channels `t_j = 10 ^ (-6 + j / 10)` for `j : Fin 31` spanning
`[10⁻⁶, 10⁻³]` s (`lines 636–637`). -/
noncomputable def logTimeChannel (j : Fin 31) : ℝ := (10 : ℝ) ^ ((-6 : ℝ) + (j : ℝ) / 10)
theorem logTimeChannel_def (j : Fin 31) :
    logTimeChannel j = (10 : ℝ) ^ ((-6 : ℝ) + (j : ℝ) / 10) := rfl

/-- Every time channel in `TEMInversion.logTimeChannel` is strictly positive. -/
theorem logTimeChannel_pos (j : Fin 31) : 0 < logTimeChannel j :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- Strict monotonicity of `TEMInversion.logTimeChannel` across all `31` channels. -/
theorem strictMono_logTimeChannel : StrictMono logTimeChannel := fun i j hij ↦ by
  rw [logTimeChannel_def, logTimeChannel_def]
  have hijR : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 10) (by linarith)

/-- Initial channel `logTimeChannel 0 = 10⁻⁶` s. -/
@[simp] theorem logTimeChannel_zero : logTimeChannel 0 = (10 : ℝ) ^ (-6 : ℝ) := by
  simp [logTimeChannel_def]

/-- Final channel `logTimeChannel ⟨30, ...⟩ = 10⁻³` s. -/
@[simp] theorem logTimeChannel_last : logTimeChannel ⟨30, by decide⟩ = (10 : ℝ) ^ (-3 : ℝ) := by
  rw [logTimeChannel_def]; norm_num

/-- Every time channel lies in `[10⁻⁶, 10⁻³]` s. -/
theorem logTimeChannel_mem_Icc (j : Fin 31) :
    logTimeChannel j ∈ Set.Icc ((10 : ℝ) ^ (-6 : ℝ)) ((10 : ℝ) ^ (-3 : ℝ)) :=
  ⟨logTimeChannel_zero ▸ strictMono_logTimeChannel.monotone (Fin.zero_le j),
    logTimeChannel_last ▸ strictMono_logTimeChannel.monotone (Nat.le_of_lt_succ j.isLt)⟩

private lemma curl3D_sum {ι : Type*} (s : Finset ι)
    (f : ι → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (r : Fin 3 → ℝ)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) r) :
    curl3D (fun x ↦ ∑ i ∈ s, f i x) r = ∑ i ∈ s, curl3D (f i) r := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact curl3D_const 0 r
  | @insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      have ha_diff := hf a (Finset.mem_insert_self a t)
      have ht_diff := DifferentiableAt.fun_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      rw [show (fun x ↦ f a x + ∑ i ∈ t, f i x) = f a + fun x ↦ ∑ i ∈ t, f i x from rfl,
        curl3D_add ha_diff ht_diff, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma differentiableAt_nedelecLocalEdgeFields (K : NedelecTetrahedron) {N : ℕ}
    (dof : Fin 6 → Option (Fin N)) (sgn : Fin 6 → ℝ) (n : Fin N) (r : Fin 3 → ℝ) :
    DifferentiableAt ℝ (nedelecLocalEdgeFields K dof sgn n) r := by
  have hfn : nedelecLocalEdgeFields K dof sgn n = fun x ↦ ∑ e : Fin 6,
      if dof e = some n then sgn e • FiniteElement.whitneyEdgeField K.baryCoord
        (fun i _ ↦ K.baryGrad i) (tetEdgePair e).1 (tetEdgePair e).2 x else 0 := by
    ext x k; rw [nedelecLocalEdgeFields_def]; simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun e _ ↦ ?_; split_ifs <;> rfl
  rw [hfn]; refine DifferentiableAt.fun_sum fun e _ ↦ ?_; split_ifs
  · exact ((K.hasFDerivAt_whitneyEdgeField _ _ r).differentiableAt).const_smul (sgn e)
  · exact differentiableAt_const 0

/-- Analytical curl of `nedelecLocalEdgeFields` equals `nedelecLocalCurlFields` everywhere. -/
theorem curl3D_nedelecLocalEdgeFields (K : NedelecTetrahedron) {N : ℕ}
    (dof : Fin 6 → Option (Fin N)) (sgn : Fin 6 → ℝ) (n : Fin N) (r : Fin 3 → ℝ) :
    curl3D (nedelecLocalEdgeFields K dof sgn n) r = nedelecLocalCurlFields K dof sgn n r := by
  have hfn : nedelecLocalEdgeFields K dof sgn n = fun x ↦ ∑ e : Fin 6,
      if dof e = some n then sgn e • FiniteElement.whitneyEdgeField K.baryCoord
        (fun i _ ↦ K.baryGrad i) (tetEdgePair e).1 (tetEdgePair e).2 x else 0 := by
    ext x k; rw [nedelecLocalEdgeFields_def]; simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun e _ ↦ ?_; split_ifs <;> rfl
  have hdiff : ∀ e ∈ (Finset.univ : Finset (Fin 6)), DifferentiableAt ℝ
      (fun x ↦ if dof e = some n then sgn e • FiniteElement.whitneyEdgeField K.baryCoord
        (fun i _ ↦ K.baryGrad i) (tetEdgePair e).1 (tetEdgePair e).2 x else 0) r := by
    intro e _; split_ifs
    · exact ((K.hasFDerivAt_whitneyEdgeField _ _ r).differentiableAt).const_smul (sgn e)
    · exact differentiableAt_const 0
  rw [hfn, curl3D_sum Finset.univ _ r hdiff, nedelecLocalCurlFields_def, Finset.sum_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_; split_ifs
  · rw [show (fun x ↦ sgn e • FiniteElement.whitneyEdgeField K.baryCoord
        (fun i _ ↦ K.baryGrad i) (tetEdgePair e).1 (tetEdgePair e).2 x) =
      sgn e • FiniteElement.whitneyEdgeField K.baryCoord (fun i _ ↦ K.baryGrad i)
        (tetEdgePair e).1 (tetEdgePair e).2 from rfl,
      curl3D_smul, K.curl3D_whitneyEdgeField_eq_whitneyEdgeCurl]; rfl
  · exact curl3D_const 0 r

/-- Observation operator `Q : Matrix (Fin M) (Fin N) ℝ` approximating `∂_t B_z` by extracting the
vertical (`2`-nd) component of `curl3D` of local Nédélec basis fields (`lines 632–635`). -/
noncomputable def curlVertObsMatrix {M N : ℕ} (elem : Fin M → NedelecTetrahedron)
    (dof : Fin M → Fin 6 → Option (Fin N)) (sgn : Fin M → Fin 6 → ℝ)
    (pos : Fin M → (Fin 3 → ℝ)) : Matrix (Fin M) (Fin N) ℝ :=
  Matrix.of fun m n ↦ curl3D (nedelecLocalEdgeFields (elem m) (dof m) (sgn m) n) (pos m) 2
theorem curlVertObsMatrix_def {M N : ℕ} (elem : Fin M → NedelecTetrahedron)
    (dof : Fin M → Fin 6 → Option (Fin N)) (sgn : Fin M → Fin 6 → ℝ)
    (pos : Fin M → (Fin 3 → ℝ)) : curlVertObsMatrix elem dof sgn pos =
      Matrix.of fun m n ↦ curl3D (nedelecLocalEdgeFields (elem m) (dof m) (sgn m) n) (pos m) 2 :=
  rfl
@[simp, grind =] theorem curlVertObsMatrix_apply {M N : ℕ} (elem : Fin M → NedelecTetrahedron)
    (dof : Fin M → Fin 6 → Option (Fin N)) (sgn : Fin M → Fin 6 → ℝ)
    (pos : Fin M → (Fin 3 → ℝ)) (m : Fin M) (n : Fin N) :
    curlVertObsMatrix elem dof sgn pos m n =
      curl3D (nedelecLocalEdgeFields (elem m) (dof m) (sgn m) n) (pos m) 2 := rfl

/-- Exact linearity of the observation matrix: `(Q *ᵥ u) m = (∑ n, u n • curl φ_n (r_m))_2`. -/
theorem curlVertObsMatrix_mulVec {M N : ℕ} (elem : Fin M → NedelecTetrahedron)
    (dof : Fin M → Fin 6 → Option (Fin N)) (sgn : Fin M → Fin 6 → ℝ)
    (pos : Fin M → (Fin 3 → ℝ)) (u : Fin N → ℝ) :
    curlVertObsMatrix elem dof sgn pos *ᵥ u =
      fun m ↦ (∑ n : Fin N, u n • curl3D (nedelecLocalEdgeFields (elem m) (dof m) (sgn m) n)
        (pos m)) 2 := by
  ext m; simp only [Matrix.mulVec, dotProduct, curlVertObsMatrix_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun n _ ↦ mul_comm _ (u n)

/-- Consistency with `curl3D` of the assembled local electric field at receiver `m`. -/
theorem curlVertObsMatrix_mulVec_eq_curl3D_sum {M N : ℕ} (elem : Fin M → NedelecTetrahedron)
    (dof : Fin M → Fin 6 → Option (Fin N)) (sgn : Fin M → Fin 6 → ℝ)
    (pos : Fin M → (Fin 3 → ℝ)) (u : Fin N → ℝ) (m : Fin M) :
    (curlVertObsMatrix elem dof sgn pos *ᵥ u) m =
      curl3D (fun x ↦ ∑ n : Fin N,
        u n • nedelecLocalEdgeFields (elem m) (dof m) (sgn m) n x) (pos m) 2 := by
  have hdiff : ∀ n ∈ (Finset.univ : Finset (Fin N)),
      DifferentiableAt ℝ (fun x ↦ u n • nedelecLocalEdgeFields (elem m) (dof m) (sgn m) n x)
        (pos m) := fun n _ ↦
    (differentiableAt_nedelecLocalEdgeFields (elem m) (dof m) (sgn m) n (pos m)).const_smul (u n)
  rw [curlVertObsMatrix_mulVec]; dsimp only
  rw [curl3D_sum Finset.univ _ (pos m) hdiff, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show (fun x ↦ u n • nedelecLocalEdgeFields (elem m) (dof m) (sgn m) n x) =
      u n • nedelecLocalEdgeFields (elem m) (dof m) (sgn m) n from rfl, curl3D_smul]

end SyntheticModelAndSurvey

section RuntimeAndParallelScaling

/-- Linear runtime model per Gauss–Newton iteration (`lines 742–750`). -/
noncomputable def gnLinearRuntime (t_fact t_solve c_overhead : ℝ) (n_lsqr : ℕ) : ℝ :=
  t_fact + (n_lsqr : ℝ) * t_solve + c_overhead
theorem gnLinearRuntime_def (t_fact t_solve c_overhead : ℝ) (n_lsqr : ℕ) :
    gnLinearRuntime t_fact t_solve c_overhead n_lsqr =
      t_fact + (n_lsqr : ℝ) * t_solve + c_overhead := rfl
@[simp, grind =] theorem gnLinearRuntime_zero (t_fact t_solve c_overhead : ℝ) :
    gnLinearRuntime t_fact t_solve c_overhead 0 = t_fact + c_overhead := by
  simp [gnLinearRuntime_def]

/-- Affine additivity of `TEMInversion.gnLinearRuntime`. -/
theorem gnLinearRuntime_add (t_fact t_solve c_overhead : ℝ) (n₁ n₂ : ℕ) :
    gnLinearRuntime t_fact t_solve c_overhead (n₁ + n₂) =
      gnLinearRuntime t_fact t_solve c_overhead n₁ + (n₂ : ℝ) * t_solve := by
  rw [gnLinearRuntime_def, gnLinearRuntime_def]; push_cast; ring

/-- Monotonicity of `TEMInversion.gnLinearRuntime` in `n_lsqr` when `0 ≤ t_solve`. -/
theorem gnLinearRuntime_mono {t_fact t_solve c_overhead : ℝ} (ht : 0 ≤ t_solve) :
    Monotone (gnLinearRuntime t_fact t_solve c_overhead) := fun n₁ n₂ hle ↦ by
  rw [gnLinearRuntime_def, gnLinearRuntime_def]
  linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle : (n₁ : ℝ) ≤ n₂) ht]

/-- Strict monotonicity of `TEMInversion.gnLinearRuntime` in `n_lsqr` when `0 < t_solve`. -/
theorem gnLinearRuntime_strictMono {t_fact t_solve c_overhead : ℝ} (ht : 0 < t_solve) :
    StrictMono (gnLinearRuntime t_fact t_solve c_overhead) := fun n₁ n₂ hlt ↦ by
  rw [gnLinearRuntime_def, gnLinearRuntime_def]
  linarith [mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlt : (n₁ : ℝ) < n₂) ht]

/-- Parallel critical-path cost `⌈m / p⌉ * t_unit` of `m` shifted systems across `p` MPI ranks. -/
noncomputable def parallelCriticalPath (m p : ℕ) (t_unit : ℝ) : ℝ :=
  ((Nat.div (m + p - 1) p : ℕ) : ℝ) * t_unit
theorem parallelCriticalPath_def (m p : ℕ) (t_unit : ℝ) :
    parallelCriticalPath m p t_unit = ((Nat.div (m + p - 1) p : ℕ) : ℝ) * t_unit := rfl

/-- When `0 < m ≤ p`, each rank receives at most one pole, so the critical path is `t_unit`. -/
theorem parallelCriticalPath_eq_t_unit_of_le {m p : ℕ} (hm : 0 < m) (hmp : m ≤ p) (t_unit : ℝ) :
    parallelCriticalPath m p t_unit = t_unit := by
  have hp : 0 < p := lt_of_lt_of_le hm hmp
  have hdiv : Nat.div (m + p - 1) p = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [parallelCriticalPath_def, hdiv]; simp

/-- Exact `p`-fold ideal speedup `parallelCriticalPath m p t_unit = (m * t_unit) / p` whenever
`0 < p` and `p ∣ m`. -/
theorem parallelCriticalPath_eq_div_of_dvd {m p : ℕ} (hp : 0 < p) (hdvd : p ∣ m) (t_unit : ℝ) :
    parallelCriticalPath m p t_unit = ((m : ℝ) * t_unit) / (p : ℝ) := by
  rcases hdvd with ⟨k, rfl⟩
  have hdiv : Nat.div (p * k + p - 1) p = k := by
    rcases k with _ | k
    · rw [mul_zero, zero_add]; exact Nat.div_eq_of_lt (Nat.sub_lt hp Nat.one_pos)
    · apply Nat.div_eq_of_lt_le <;>
        [rw [mul_comm p (k + 1)]; rw [mul_comm p (k + 1), Nat.succ_mul (k + 1) p]] <;> omega
  rw [parallelCriticalPath_def, hdiv]
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  push_cast; field_simp [hpR]

/-- Ideal `p`-fold strong scaling of the `16`-pole benchmark across `p ∈ {1, 2, 4, 8, 16}`
(`lines 722–735`). -/
theorem parallelCriticalPath_sixteen_scaling (t_unit : ℝ) :
    ∀ p ∈ ({1, 2, 4, 8, 16} : Finset ℕ),
      parallelCriticalPath 16 p t_unit = 16 * t_unit / (p : ℝ) ∧
        (0 < t_unit → parallelCriticalPath 16 1 t_unit / parallelCriticalPath 16 p t_unit = p) := by
  intro p hp
  have hp_pos : 0 < p := by fin_cases hp <;> decide
  have hdvd : p ∣ 16 := by fin_cases hp <;> decide
  have hdiv := parallelCriticalPath_eq_div_of_dvd hp_pos hdvd t_unit
  refine ⟨by simpa using hdiv, fun ht ↦ ?_⟩
  have h1 := parallelCriticalPath_eq_div_of_dvd one_pos (one_dvd 16) t_unit
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  rw [h1, hdiv]; push_cast; field_simp [ht.ne', hpR]

/-- Round-robin MPI rank assignment balances Algorithm 1 (`localPoleFinset`) so that every rank
receives at most `⌈m / p⌉` shifted systems. -/
theorem exists_rankOf_card_localPoleFinset_le (m : ℕ) {p : ℕ} (hp : 0 < p) :
    ∃ rankOf : Fin m → Fin p,
      ∀ q : Fin p, (localPoleFinset rankOf q).card ≤ Nat.div (m + p - 1) p := by
  let rankOf : Fin m → Fin p := fun i ↦ ⟨i.1 % p, Nat.mod_lt _ hp⟩
  refine ⟨rankOf, fun q ↦ ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Finset.eq_empty_of_isEmpty (localPoleFinset rankOf q)]
  let f : Fin (Nat.div (m + p - 1) p) → Fin m := fun k ↦
    if hk : k.1 * p + q.1 < m then ⟨k.1 * p + q.1, hk⟩ else ⟨0, hm⟩
  have hsub : localPoleFinset rankOf q ⊆ Finset.image f Finset.univ := by
    intro i hi; rw [mem_localPoleFinset_iff] at hi
    have hik : i.1 / p * p + q.1 = i.1 := by
      rw [← congrArg Fin.val hi, mul_comm]; exact Nat.div_add_mod i.1 p
    have hk_lt : i.1 / p < Nat.div (m + p - 1) p := by
      by_contra hle; rw [not_lt] at hle
      have h1 := Nat.mul_le_mul_right p hle
      have h2 : Nat.div (m + p - 1) p * p + (m + p - 1) % p = m + p - 1 := by
        rw [mul_comm]; exact Nat.div_add_mod (m + p - 1) p
      have hmod := Nat.mod_lt (m + p - 1) hp; have h3 := Nat.div_mul_le_self i.1 p
      have hi_lt := i.isLt; omega
    exact Finset.mem_image.mpr ⟨⟨i.1 / p, hk_lt⟩, Finset.mem_univ _,
      Fin.ext (by simp [f, hik, i.isLt])⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Finset.card_fin _))

/-- Sequential cost model for implicit Euler time stepping (`lines 756–761`). -/
noncomputable def eulerSequentialCost (K_euler s_sub : ℕ) (t_fact_real t_step_real : ℝ) : ℝ :=
  (K_euler : ℝ) * (t_fact_real + (s_sub : ℝ) * t_step_real)
theorem eulerSequentialCost_def (K_euler s_sub : ℕ) (t_fact_real t_step_real : ℝ) :
    eulerSequentialCost K_euler s_sub t_fact_real t_step_real =
      (K_euler : ℝ) * (t_fact_real + (s_sub : ℝ) * t_step_real) := rfl

/-- Strict linear growth of sequential implicit Euler cost with `K_euler`. -/
theorem eulerSequentialCost_strictMono (s_sub : ℕ) {t_fact_real t_step_real : ℝ}
    (ht : 0 < t_fact_real + (s_sub : ℝ) * t_step_real) :
    StrictMono (fun K_euler ↦ eulerSequentialCost K_euler s_sub t_fact_real t_step_real) :=
  fun _ _ hlt ↦ mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlt) ht

/-- **Critical-path advantage over implicit Euler (`lines 756–770` and `785–788`)**:
with `m = 21` poles, `c_cplx ∈ [2, 4]`, and `p ≥ 4` MPI ranks (e.g. `p = 8` or `p = 21`), the
parallel RBA critical path is strictly shorter than `31` sequential real Euler factorizations. -/
theorem criticalPath_rba_lt_euler {p s_sub : ℕ} (hp : 4 ≤ p) {c_cplx : ℝ}
    (hc : c_cplx ∈ Set.Icc (2 : ℝ) 4) {t_fact_real t_step_real : ℝ}
    (hf : 0 < t_fact_real) (hs : 0 ≤ t_step_real) :
    parallelCriticalPath synthPolesReduced p (c_cplx * t_fact_real) <
      eulerSequentialCost synthNumTimeChannels s_sub t_fact_real t_step_real := by
  have hceil : Nat.div (synthPolesReduced + p - 1) p ≤ 6 := by
    change (synthPolesReduced + p - 1) / p ≤ 6
    rw [synthPolesReduced, Nat.div_le_iff_le_mul_add_pred (by omega)]; omega
  have hceilR : ((Nat.div (synthPolesReduced + p - 1) p : ℕ) : ℝ) ≤ 6 := by exact_mod_cast hceil
  have hrba_le : parallelCriticalPath synthPolesReduced p (c_cplx * t_fact_real) ≤
      24 * t_fact_real := by
    rw [parallelCriticalPath_def]
    calc ((Nat.div (synthPolesReduced + p - 1) p : ℕ) : ℝ) * (c_cplx * t_fact_real)
        ≤ 6 * (4 * t_fact_real) := mul_le_mul hceilR (mul_le_mul_of_nonneg_right hc.2 hf.le)
            (mul_nonneg (by linarith [hc.1]) hf.le) (by norm_num)
      _ = 24 * t_fact_real := by ring
  have heuler_ge : 31 * t_fact_real ≤
      eulerSequentialCost synthNumTimeChannels s_sub t_fact_real t_step_real := by
    rw [eulerSequentialCost_def, synthNumTimeChannels]; norm_num
    nlinarith [mul_nonneg (Nat.cast_nonneg s_sub) hs]
  linarith

/-- On `p = 1` rank with `2 ≤ c_cplx`, serial RBA arithmetic (`21 * c_cplx ≥ 42`) exceeds `31`
real Euler factorizations (`lines 766` and `785–788`). -/
theorem serial_rba_gt_euler_of_one_rank {c_cplx t_fact_real : ℝ} (hc : 2 ≤ c_cplx)
    (hf : 0 < t_fact_real) :
    eulerSequentialCost synthNumTimeChannels 0 t_fact_real 0 <
      parallelCriticalPath synthPolesReduced 1 (c_cplx * t_fact_real) := by
  rw [eulerSequentialCost_def, parallelCriticalPath_def, synthNumTimeChannels, synthPolesReduced]
  norm_num; rw [show Nat.div 21 1 = 21 from rfl]; norm_num; nlinarith

/-- Channel-count independence: `parallelCriticalPath` does not depend on the number of time
channels and strictly beats sequential implicit Euler for all channel counts `K_euler ≥ K₀`. -/
theorem exists_channel_threshold_rba_lt_euler (m p s_sub : ℕ)
    {c_cplx t_fact_real t_step_real : ℝ} (hf : 0 < t_fact_real) (hs : 0 ≤ t_step_real) :
    ∃ K₀ : ℕ, ∀ K_euler ≥ K₀,
      parallelCriticalPath m p (c_cplx * t_fact_real) <
        eulerSequentialCost K_euler s_sub t_fact_real t_step_real := by
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (parallelCriticalPath m p (c_cplx * t_fact_real) / t_fact_real)
  refine ⟨K₀, fun K_euler hK ↦ ?_⟩
  have hlt : parallelCriticalPath m p (c_cplx * t_fact_real) < (K_euler : ℝ) * t_fact_real :=
    (div_lt_iff₀ hf).mp (lt_of_lt_of_le hK₀ (Nat.cast_le.mpr hK))
  rw [eulerSequentialCost_def]
  exact lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_left
    (by linarith [mul_nonneg (Nat.cast_nonneg s_sub) hs]) (Nat.cast_nonneg _))

end RuntimeAndParallelScaling

section EndToEndIntegrationWitness

/-- Predicted `K_t`-channel single-receiver RBA data `d_j(m) = (Q *ᵥ rbaFieldApprox ... j) 0` on
a Nédélec mesh assembly `A` (`lines 266–276`). -/
noncomputable def synthForwardData {P N K_t m : ℕ} (A : NedelecMeshAssembly P N)
    (Q : Matrix (Fin 1) (Fin N) ℝ) (f : Fin N → ℝ) (ξ : Fin m → ℂ)
    (α : Fin K_t → Fin m → ℂ) (m_vec : Fin P → ℝ) : Fin K_t → ℝ :=
  fun j ↦ (Q *ᵥ rbaFieldApprox A.globalStiffness (A.globalMass m_vec) f ξ α j) 0
theorem synthForwardData_def {P N K_t m : ℕ} (A : NedelecMeshAssembly P N)
    (Q : Matrix (Fin 1) (Fin N) ℝ) (f : Fin N → ℝ) (ξ : Fin m → ℂ)
    (α : Fin K_t → Fin m → ℂ) (m_vec : Fin P → ℝ) (j : Fin K_t) :
    synthForwardData A Q f ξ α m_vec j =
      (Q *ᵥ rbaFieldApprox A.globalStiffness (A.globalMass m_vec) f ξ α j) 0 := rfl

/-- Gauss–Newton linearized RBA data map `d(m₀) + J (m - m₀)` (`lines 379–386` & `512–526`). -/
noncomputable def synthLinearizedData {P D : ℕ} (d₀ : Fin D → ℝ) (J : Matrix (Fin D) (Fin P) ℝ)
    (m₀ m : Fin P → ℝ) : Fin D → ℝ :=
  d₀ + J *ᵥ (m - m₀)
theorem synthLinearizedData_def {P D : ℕ} (d₀ : Fin D → ℝ) (J : Matrix (Fin D) (Fin P) ℝ)
    (m₀ m : Fin P → ℝ) : synthLinearizedData d₀ J m₀ m = d₀ + J *ᵥ (m - m₀) := rfl

@[simp, grind =] theorem synthLinearizedData_self {P D : ℕ} (d₀ : Fin D → ℝ)
    (J : Matrix (Fin D) (Fin P) ℝ) (m₀ : Fin P → ℝ) :
    synthLinearizedData d₀ J m₀ m₀ = d₀ := by simp [synthLinearizedData_def]

private lemma scalarRbaApprox_pole_two_le {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ)
    (ht : t = 1 ∨ t = 2) :
    |Real.exp (-t * lam) - scalarRbaApprox (fun _ : Fin 1 ↦ -1 + Complex.I)
      (fun _ : Fin 1 ↦ (1 / 2 : ℂ)) lam| ≤ 2 / 3 := by
  set u : ℝ := lam + 1
  have hrba_eq : scalarRbaApprox (fun _ : Fin 1 ↦ -1 + Complex.I)
      (fun _ : Fin 1 ↦ (1 / 2 : ℂ)) lam = u / (u ^ 2 + 1) := by
    rw [scalarRbaApprox_def, Fin.sum_univ_one,
      show (lam : ℂ) - (-1 + Complex.I) = ((u : ℂ) - Complex.I) by simp [u]; ring, div_eq_mul_inv]
    have hre : ((1 / 2 : ℂ) * ((u : ℂ) - Complex.I)⁻¹).re = (1 / 2 : ℝ) * (u / (u ^ 2 + 1)) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul, Complex.inv_re, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.I_re, sub_zero,
        Complex.sub_im, Complex.ofReal_im, Complex.I_im, zero_sub]; ring
    rw [hre]; ring
  rw [hrba_eq, abs_le]
  have hrba_nonneg : 0 ≤ u / (u ^ 2 + 1) := by positivity
  have hrba_le_half : u / (u ^ 2 + 1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) zero_lt_two]; nlinarith [sq_nonneg (u - 1)]
  have hexp_inv_lt : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, ← one_div, div_lt_div_iff₀ (Real.exp_pos 1) zero_lt_two]
    linarith [Real.add_one_lt_exp one_ne_zero]
  have hinv_exp_gt : 1 / 3 < Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div, div_lt_div_iff₀ zero_lt_three (Real.exp_pos 1)]
    linarith [Real.exp_one_lt_d9]
  have hrba_ge_of_le (hle1 : lam ≤ 1) : 2 / 5 ≤ u / (u ^ 2 + 1) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [mul_nonneg hlam (sub_nonneg.mpr hle1)]
  rcases ht with rfl | rfl
  · rw [show -(1 : ℝ) * lam = -lam by ring]
    rcases le_total lam 1 with hle1 | hge1
    · have hexp_ge := hinv_exp_gt.le.trans (Real.exp_le_exp.mpr (by linarith : -1 ≤ -lam))
      have hexp_le := Real.exp_le_one_iff.mpr (by linarith : -lam ≤ 0)
      have hrba_ge := hrba_ge_of_le hle1; constructor <;> linarith
    · have hexp_le := (Real.exp_le_exp.mpr (by linarith : -lam ≤ -1)).trans hexp_inv_lt.le
      constructor <;> linarith [(Real.exp_pos (-lam)).le]
  · rw [show -(2 : ℝ) * lam = -(2 * lam) by ring]
    have hexp2_gt : 1 / 9 < Real.exp (-2) := by
      rw [Real.exp_neg, ← one_div, div_lt_div_iff₀ (by norm_num) (Real.exp_pos 2),
        show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    have hexp2_lt : Real.exp (-2) < 1 / 4 := by
      rw [Real.exp_neg, ← one_div, div_lt_div_iff₀ (Real.exp_pos 2) (by norm_num),
        show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.add_one_lt_exp one_ne_zero]
    rcases le_total lam 1 with hle1 | hge1
    · have hexp_ge := hexp2_gt.le.trans (Real.exp_le_exp.mpr (by linarith : -2 ≤ -(2 * lam)))
      have hexp_le := Real.exp_le_one_iff.mpr (by linarith : -(2 * lam) ≤ 0)
      have hrba_ge := hrba_ge_of_le hle1; constructor <;> linarith
    · have hexp_le := (Real.exp_le_exp.mpr (by linarith : -(2 * lam) ≤ -2)).trans hexp2_lt.le
      constructor <;> linarith [(Real.exp_pos (-(2 * lam))).le]

private lemma hasDerivAt_invObjective_ray {D P : ℕ}
    (W_d : Matrix (Fin D) (Fin D) ℝ) {L : Matrix (Fin P) (Fin P) ℝ} (hL : L.IsSymm)
    (J : Matrix (Fin D) (Fin P) ℝ) (d : (Fin P → ℝ) → (Fin D → ℝ))
    (d_obs : Fin D → ℝ) (m_val m_ref δm : Fin P → ℝ) (lam : ℝ)
    (hd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin P) ↦ WithLp.toLp 2 (d x.ofLp))
      J.toEuclideanLin.toContinuousLinearMap (WithLp.toLp 2 m_val)) :
    HasDerivAt (fun η : ℝ ↦ invObjective W_d L d d_obs m_ref lam (m_val + η • δm))
      (invGradient W_d L J (d m_val) d_obs m_val m_ref lam ⬝ᵥ δm) 0 := by
  let mE : EuclideanSpace ℝ (Fin P) := WithLp.toLp 2 m_val
  let δmE : EuclideanSpace ℝ (Fin P) := WithLp.toLp 2 δm
  have hgrad := (hasGradientAt_invObjective W_d hL J d d_obs m_ref lam hd).hasFDerivAt
  have hpt : mE + (0 : ℝ) • δmE = WithLp.toLp 2 m_val := by simp [mE]
  rw [← hpt] at hgrad
  have hray : HasDerivAt (fun η : ℝ ↦ mE + η • δmE) δmE 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const δmE).const_add mE
  have hcomp := hgrad.comp_hasDerivAt 0 hray; rw [hpt] at hcomp
  refine hcomp.congr_deriv ?_
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, dotProduct, δmE]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Single-receiver vertical-curl observation matrix on `refNedelecTet` at `(0, 0, 0)`. -/
noncomputable def twoTetObsMatrix : Matrix (Fin 1) (Fin 9) ℝ :=
  curlVertObsMatrix (fun _ ↦ refNedelecTet) (fun _ ↦ twoTetDofMap 0) (fun _ _ ↦ 1)
    (fun _ ↦ ![0, 0, 0])
theorem twoTetObsMatrix_def : twoTetObsMatrix = curlVertObsMatrix (fun _ ↦ refNedelecTet)
    (fun _ ↦ twoTetDofMap 0) (fun _ _ ↦ 1) (fun _ ↦ ![0, 0, 0]) := rfl

private lemma refNedelecTet_vertices_eq :
    refNedelecTet.vertices = ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] := rfl
private lemma twoTetDofMap_zero_eq :
    twoTetDofMap 0 = ![some 0, some 1, some 2, some 3, some 4, some 5] := rfl

private lemma twoTetObsMatrix_ne_zero : twoTetObsMatrix ≠ 0 := by
  have hmat : nedelecTetEdgeMatrix refNedelecTet.vertices = 1 := by
    ext k j; fin_cases k <;> fin_cases j <;>
      simp [refNedelecTet_vertices_eq, nedelecTetEdgeMatrix_apply]
  have hinv : (nedelecTetEdgeMatrix refNedelecTet.vertices)⁻¹ = 1 := by rw [hmat, inv_one]
  have hsum : ∀ k : Fin 3, (∑ j : Fin 3, (1 : Matrix (Fin 3) (Fin 3) ℝ) j) k = 1 := fun k ↦ by
    rw [Finset.sum_apply k Finset.univ (fun j ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) j)]
    fin_cases k <;> simp [Matrix.one_apply]
  have hg0 : refNedelecTet.baryGrad 0 = ![-1, -1, -1] := by
    ext k; fin_cases k <;> simp [NedelecTetrahedron.baryGrad_zero, hinv, hsum]
  have hg1 : refNedelecTet.baryGrad 1 = ![1, 0, 0] := by
    rw [show (1 : Fin 4) = Fin.succ 0 from rfl, NedelecTetrahedron.baryGrad_succ, hinv]
    ext k; fin_cases k <;> simp [Matrix.one_apply]
  have h00 : twoTetObsMatrix 0 0 = 2 := by
    rw [twoTetObsMatrix_def, curlVertObsMatrix_apply, curl3D_nedelecLocalEdgeFields,
      twoTetDofMap_zero_eq]
    have hfn : nedelecLocalCurlFields refNedelecTet
        (![some 0, some 1, some 2, some 3, some 4, some 5] : Fin 6 → Option (Fin 9))
        (fun _ ↦ 1) 0 = FiniteElement.whitneyEdgeCurl (fun i _ ↦ refNedelecTet.baryGrad i) 0 1 := by
      funext x; simp [nedelecLocalCurlFields_def, Fin.sum_univ_six, tetEdgePair_def]
    rw [hfn, FiniteElement.whitneyEdgeCurl_def, hg0, hg1]
    simp only [Pi.smul_apply, smul_eq_mul, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  intro h0; rw [h0, Matrix.zero_apply] at h00; norm_num at h00

private lemma gn_step_from_fderiv {D P : ℕ}
    (W_d : Matrix (Fin D) (Fin D) ℝ) (J : Matrix (Fin D) (Fin P) ℝ)
    {L R : Matrix (Fin P) (Fin P) ℝ} (hL_pd : L.PosDef) (hR_chol : Rᵀ * R = L)
    (d : (Fin P → ℝ) → (Fin D → ℝ)) (d_obs : Fin D → ℝ) (m_val m_ref : Fin P → ℝ)
    (hg_ne : invGradient W_d L J (d m_val) d_obs m_val m_ref 1 ≠ 0)
    (hd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin P) ↦ WithLp.toLp 2 (d x.ofLp))
      J.toEuclideanLin.toContinuousLinearMap (WithLp.toLp 2 m_val)) :
    ∃ δm : Fin P → ℝ,
      let H := Jᵀ * (W_dᵀ * W_d) * J + (1 : ℝ) • L
      let g := invGradient W_d L J (d m_val) d_obs m_val m_ref 1
      H.PosDef ∧ (gnAugMatrix W_d J R 1).IsLeastSquaresSol
        (WithLp.toLp 2 (gnAugRhs W_d (d m_val - d_obs) (m_val - m_ref) R 1)) (WithLp.toLp 2 δm) ∧
      (∀ v : Fin P → ℝ, (gnAugMatrix W_d J R 1).IsLeastSquaresSol
          (WithLp.toLp 2 (gnAugRhs W_d (d m_val - d_obs) (m_val - m_ref) R 1))
          (WithLp.toLp 2 v) ↔
        H *ᵥ v = (Jᵀ * (W_dᵀ * W_d)) *ᵥ (d_obs - d m_val) + (1 : ℝ) • (L *ᵥ (m_ref - m_val))) ∧
      g ≠ 0 ∧ H *ᵥ δm = -g ∧ g ⬝ᵥ δm < 0 ∧
      ∃ k : ℕ, Optimization.SatisfiesArmijo
          (fun η ↦ invObjective W_d L d d_obs m_ref 1 (m_val + η • δm))
          (1 / 10000 : ℝ) ((1 / 2 : ℝ) ^ k) ∧
        invObjective W_d L d d_obs m_ref 1 (m_val + ((1 / 2 : ℝ) ^ k) • δm) <
          invObjective W_d L d d_obs m_ref 1 m_val := by
  let H := Jᵀ * (W_dᵀ * W_d) * J + (1 : ℝ) • L
  let g := invGradient W_d L J (d m_val) d_obs m_val m_ref 1; let δm : Fin P → ℝ := -(H⁻¹ *ᵥ g)
  have hH_pd : H.PosDef := posDef_gnHessian W_d J hL_pd one_pos
  have hiff : ∀ v : Fin P → ℝ, (gnAugMatrix W_d J R 1).IsLeastSquaresSol
      (WithLp.toLp 2 (gnAugRhs W_d (d m_val - d_obs) (m_val - m_ref) R 1)) (WithLp.toLp 2 v) ↔
      H *ᵥ v = (Jᵀ * (W_dᵀ * W_d)) *ᵥ (d_obs - d m_val) + (1 : ℝ) • (L *ᵥ (m_ref - m_val)) :=
    fun v ↦ isLeastSquaresSol_gnAugMatrix_iff_normalEq W_d J hR_chol (d m_val) d_obs
      m_val m_ref v zero_le_one
  have hsol : H *ᵥ δm = -g := by
    dsimp only [δm]; rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv H (Ne.isUnit hH_pd.det_pos.ne'), Matrix.one_mulVec]
  have hlsqr := (hiff δm).mpr (by rw [hsol, neg_invGradient])
  have hdesc : g ⬝ᵥ δm < 0 := gnDescent_lt_zero hH_pd hsol hg_ne
  obtain ⟨k, hk_arm, hk_lt⟩ := exists_armijoHalving_lt_zero_of_hasDerivAt (1 / 10000 : ℝ)
    (hasDerivAt_invObjective_ray W_d hL_pd.isHermitian.isSymm J d d_obs m_val m_ref δm 1 hd)
    hdesc (by norm_num) (by norm_num)
  rw [zero_smul, add_zero] at hk_lt
  exact ⟨δm, hH_pd, hlsqr, hiff, hg_ne, hsol, hdesc, k, hk_arm, hk_lt⟩

private lemma hasFDerivAt_synthForwardData {P N K_t m : ℕ}
    (A : NedelecMeshAssembly P N) (Q : Matrix (Fin 1) (Fin N) ℝ) (f : Fin N → ℝ)
    {ξ : Fin m → ℂ} (hξ : ∀ i, ¬ (0 ≤ (ξ i).re ∧ (ξ i).im = 0))
    (α : Fin K_t → Fin m → ℂ) (m_val : Fin P → ℝ) :
    let J_mat : Matrix (Fin K_t) (Fin P) ℝ :=
      Matrix.of fun j p ↦ channelJacobian A Q f ξ α j m_val 0 p
    HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin P) ↦ WithLp.toLp 2 (synthForwardData A Q f ξ α x.ofLp))
      J_mat.toEuclideanLin.toContinuousLinearMap (WithLp.toLp 2 m_val) := by
  intro J_mat
  have hrow (j : Fin K_t) :
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin P) ↦ synthForwardData A Q f ξ α x.ofLp j)
        (((ContinuousLinearMap.proj (0 : Fin 1)).comp
          (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap).comp
          (channelJacobian A Q f ξ α j m_val).toEuclideanLin.toContinuousLinearMap)
        (WithLp.toLp 2 m_val) :=
    (((ContinuousLinearMap.proj (0 : Fin 1)).comp
      (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap).hasFDerivAt.comp
      (WithLp.toLp 2 m_val) (hasFDerivAt_rbaDataChannel A Q f hξ α j (WithLp.toLp 2 m_val))
      ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine ((EuclideanSpace.equiv (Fin K_t) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp
    (WithLp.toLp 2 m_val) (hasFDerivAt_pi.2 hrow)).congr_fderiv ?_
  ext1 v; refine PiLp.ext fun j ↦ ?_
  simp [J_mat, Matrix.mulVec, dotProduct]

/-- **End-to-End Integration Witness (`lines 584–771`)**: connects the 2-tetrahedron Nédélec
mesh assembly (`twoTetAssembly`, `P = 2`, `N = 9`), the nonlinear RBA forward operator
(`synthForwardData` / `rbaData`, `m = 1` conjugate pole pair `ξ = -1 + I`, `K_t = 2` channels
`t = ![1, 2]`, uniform `M`-energy approximation error `2 / 3 < 1`), vertical-curl observation
operator (`M_obs = 1`, `twoTetObsMatrix`), exact RBA Fréchet Jacobian (`channelJacobian` /
`stackedJacobian`) and $O(h^2)$ Taylor remainder (`isBigO_taylorRemainder1`), $RT_0$ SPD smoothness
regularization (`twoTetDivIncidenceBdry`, `twoTetMassMatrix`, `twoTetCholeskyUpper`), error-weighted
data matrix `W_d = dataWeightMatrix (1/10) (1/100) d_obs`, augmented least-squares vs
normal-equations equivalence (`isLeastSquaresSol_gnAugMatrix_iff_normalEq`), strict Gauss–Newton
descent (`gnDescent_lt_zero`), and Armijo halving termination on the true nonlinear TEM objective
(`exists_armijoHalving_lt_zero_of_hasDerivAt`). -/
theorem twoTet_rba_rt0_gn_integration_witness :
    let A := twoTetAssembly (fun _ ↦ 1) (fun _ ↦ zero_le_one)
    let m_val : Fin 2 → ℝ := ![0, Real.log (1 / 100)]
    let m_ref : Fin 2 → ℝ := ![Real.log (1 / 10), Real.log (1 / 10)]
    let K := A.globalStiffness; let M := A.globalMass m_val; let f : Fin 9 → ℝ := Pi.single 3 1
    let ξ : Fin 1 → ℂ := fun _ ↦ -1 + Complex.I; let α : Fin 2 → Fin 1 → ℂ := fun _ _ ↦ (1 / 2 : ℂ)
    let t : Fin 2 → ℝ := ![1, 2]
    let d : (Fin 2 → ℝ) → (Fin 2 → ℝ) := synthForwardData A twoTetObsMatrix f ξ α
    let J : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun j p ↦ channelJacobian A twoTetObsMatrix f ξ α j m_val 0 p
    let d_obs : Fin 2 → ℝ := d m_val; let W_d := dataWeightMatrix (1 / 10) (1 / 100) d_obs
    let L := rt0RegMatrix twoTetDivIncidenceBdry twoTetMassMatrix; let R := twoTetCholeskyUpper
    let H := Jᵀ * (W_dᵀ * W_d) * J + (1 : ℝ) • L
    let g := invGradient W_d L J (d m_val) d_obs m_val m_ref 1
    f ≠ 0 ∧ K ≠ 0 ∧ twoTetObsMatrix ≠ 0 ∧ K.PosSemidef ∧ M.PosDef ∧
      IsUnit (shiftedSystemMatrix K M (-1 + Complex.I)) ∧
      (∀ j : Fin 2,
        rbaConjugatePairEval K M f ξ α j = Complex.ofReal ∘ rbaFieldApprox K M f ξ α j) ∧
      0 < mEnergyNorm M (M⁻¹ *ᵥ f) ∧
      (∀ j : Fin 2,
        mEnergyNorm M (NormedSpace.exp ((-t j) • (M⁻¹ * K)) *ᵥ (M⁻¹ *ᵥ f) -
          rbaFieldApprox K M f ξ α j) ≤ (2 / 3 : ℝ) * mEnergyNorm M (M⁻¹ *ᵥ f)) ∧
      (∀ j p, J j p = stackedJacobian A twoTetObsMatrix f ξ α m_val (j, 0) p) ∧
      L.PosDef ∧ R.IsUpperTriangular ∧ Rᵀ * R = L ∧ IsUnit R ∧ W_d.PosDef ∧ H.PosDef ∧
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 (d x.ofLp))
        J.toEuclideanLin.toContinuousLinearMap (WithLp.toLp 2 m_val) ∧
      ∃ δm : Fin 2 → ℝ,
        ((fun h : ℝ ↦
          ‖WithLp.toLp 2 (taylorRemainder1 A twoTetObsMatrix f ξ α m_val δm h)‖) =O[nhds 0]
          fun h : ℝ ↦ h ^ 2) ∧
        (gnAugMatrix W_d J R 1).IsLeastSquaresSol
          (WithLp.toLp 2 (gnAugRhs W_d (d m_val - d_obs) (m_val - m_ref) R 1))
          (WithLp.toLp 2 δm) ∧
        (∀ v : Fin 2 → ℝ, (gnAugMatrix W_d J R 1).IsLeastSquaresSol
            (WithLp.toLp 2 (gnAugRhs W_d (d m_val - d_obs) (m_val - m_ref) R 1))
            (WithLp.toLp 2 v) ↔
          H *ᵥ v = (Jᵀ * (W_dᵀ * W_d)) *ᵥ (d_obs - d m_val) + (1 : ℝ) • (L *ᵥ (m_ref - m_val))) ∧
        g ≠ 0 ∧ H *ᵥ δm = -g ∧ g ⬝ᵥ δm < 0 ∧
        ∃ k : ℕ, Optimization.SatisfiesArmijo
            (fun η ↦ invObjective W_d L d d_obs m_ref 1 (m_val + η • δm))
            (1 / 10000 : ℝ) ((1 / 2 : ℝ) ^ k) ∧
          invObjective W_d L d d_obs m_ref 1 (m_val + ((1 / 2 : ℝ) ^ k) • δm) <
            invObjective W_d L d d_obs m_ref 1 m_val := by
  intro A m_val m_ref K M f ξ α t d J d_obs W_d L R H g
  rcases twoTet_semiDiscrete_witness m_val with ⟨hf_ne, hK_ne, hK_psd, hM_pd, -, -, -, -⟩
  have hξ_off : ∀ i : Fin 1, ¬ (0 ≤ (ξ i).re ∧ (ξ i).im = 0) := fun _ ⟨_, him⟩ ↦ by
    simp [ξ] at him
  have hb_ne : M⁻¹ *ᵥ f ≠ 0 := fun hb ↦ hf_ne <| by
    have h1 := congrArg (M *ᵥ ·) hb
    rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (Ne.isUnit hM_pd.det_pos.ne'),
      Matrix.one_mulVec, Matrix.mulVec_zero] at h1
  have henergy_pos : 0 < mEnergyNorm M (M⁻¹ *ᵥ f) := by
    rw [mEnergyNorm_def, Real.sqrt_pos]
    simpa only [star_trivial] using hM_pd.dotProduct_mulVec_pos hb_ne
  have hrba_err : ∀ j : Fin 2,
      mEnergyNorm M (NormedSpace.exp ((-t j) • (M⁻¹ * K)) *ᵥ (M⁻¹ *ᵥ f) -
        rbaFieldApprox K M f ξ α j) ≤ (2 / 3 : ℝ) * mEnergyNorm M (M⁻¹ *ᵥ f) := fun j ↦
    mEnergyNorm_exp_sub_rbaFieldApprox_le hK_psd hM_pd f hξ_off α j (t j) (2 / 3) fun lam' hlam' ↦
      scalarRbaApprox_pole_two_le hlam' (t j) (by fin_cases j <;> simp [t])
  have hJ_stack : ∀ j p, J j p = stackedJacobian A twoTetObsMatrix f ξ α m_val (j, 0) p :=
    fun j p ↦ (stackedJacobian_apply A twoTetObsMatrix f ξ α m_val j 0 p).symm
  have hL_pd : L.PosDef := posDef_twoTetRegMatrixBdry
  have hR_chol : Rᵀ * R = L := twoTetCholeskyUpper_transpose_mul_self
  have hW_pd : W_d.PosDef := posDef_dataWeightMatrix (by norm_num) (by norm_num) d_obs
  have hd_fderiv := hasFDerivAt_synthForwardData A twoTetObsMatrix f hξ_off α m_val
  have hm_diff : m_val - m_ref ≠ 0 := fun h0 ↦ by
    have h00 := congrFun h0 0
    simp only [m_val, m_ref, Pi.sub_apply, Matrix.cons_val_zero, Pi.zero_apply] at h00
    linarith [Real.log_neg (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num)]
  have hg_ne : g ≠ 0 := by
    have hg_eq : g = L *ᵥ (m_val - m_ref) := by
      dsimp only [g, d_obs]; rw [invGradient_def]; simp
    rw [hg_eq]; intro h0
    have hdot := congrArg (fun v ↦ (m_val - m_ref) ⬝ᵥ v) h0; rw [dotProduct_zero] at hdot
    linarith [show 0 < (m_val - m_ref) ⬝ᵥ (L *ᵥ (m_val - m_ref)) by
      simpa only [star_trivial] using hL_pd.dotProduct_mulVec_pos hm_diff]
  obtain ⟨δm, hH_pd, hlsqr, hiff, -, hsol, hdesc, k, hk_arm, hk_lt⟩ :=
    gn_step_from_fderiv W_d J hL_pd hR_chol d d_obs m_val m_ref hg_ne hd_fderiv
  exact ⟨hf_ne, hK_ne, twoTetObsMatrix_ne_zero, hK_psd, hM_pd,
    isUnit_shiftedSystemMatrix hK_psd hM_pd (hξ_off 0),
    fun j ↦ rbaConjugatePairEval_eq_rbaFieldApprox K hM_pd f ξ α j, henergy_pos, hrba_err,
    hJ_stack, hL_pd, twoTetCholeskyUpper_isUpperTriangular, hR_chol, isUnit_twoTetCholeskyUpper,
    hW_pd, hH_pd, hd_fderiv, δm, isBigO_taylorRemainder1 A twoTetObsMatrix f hξ_off α m_val δm,
    hlsqr, hiff, hg_ne, hsol, hdesc, k, hk_arm, hk_lt⟩

end EndToEndIntegrationWitness

end TEMInversion
