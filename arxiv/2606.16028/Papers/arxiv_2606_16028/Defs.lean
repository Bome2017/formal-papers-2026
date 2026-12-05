/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Dittrich, Oliver Potocki, Philipp
   Grohs, "The Information-Theoretic Benefit of Shared Representations under Orthogonality
   Constraints", arXiv:2606.16028 (v1), https://arxiv.org/abs/2606.16028v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.Positivity

/-!
# Measures, `L^∞` Coordinates, and Codec Definitions

Defines the canonical `L^∞` measure spaces on `[0, 1]` and on dyadic subintervals
`\mathcal{U}_j^{(L)}`, the coordinate isomorphism between `L^∞([0, 1]; ℝ^M)` and
`(Fin M → L^∞([0, 1]))`, finite-bit codecs and projective discretization maps (`def:prelim_codec`,
`def:disc_maps`), and separate vs. joint coding (Section 3, `main.tex:348–367`) from
`arXiv:2606.16028v1`.

## Main declarations

* `Papers.arxiv_2606_16028.unitMeasure`, `Papers.arxiv_2606_16028.dyadicMeasure`: Lebesgue
  measure restricted to `[0, 1]` and to dyadic subintervals `\mathcal{U}_i^{(L)}`.
* `Papers.arxiv_2606_16028.dyadicU`, `Papers.arxiv_2606_16028.dyadicV`: dyadic intervals in
  `[0, 1)` and `[-1, 1)`.
* `Papers.arxiv_2606_16028.restrictDyadic`,
  `Papers.arxiv_2606_16028.norm_lp_top_le_of_ae_bound`,
  `Papers.arxiv_2606_16028.ae_norm_le_lp_top`,
  `Papers.arxiv_2606_16028.le_norm_lp_top_of_pos_measure`: restriction from `L^∞([0, 1])` to
  `L^∞(\mathcal{U}_j^{(L_0)})` and `L^∞` essential supremum bounds.
* `Papers.arxiv_2606_16028.coordLp`, `Papers.arxiv_2606_16028.vecOfCoords`: coordinatewise API
  for `L^∞([0, 1]; ℝ^M)`.
* `Papers.arxiv_2606_16028.Codec`, `Papers.arxiv_2606_16028.minimaxDistortion`,
  `Papers.arxiv_2606_16028.IsDiscretizationMap`, `Papers.arxiv_2606_16028.projDiscretization`,
  `Papers.arxiv_2606_16028.projError`, `Papers.arxiv_2606_16028.SeparateCodec`,
  `Papers.arxiv_2606_16028.sepMinimaxDistortion`, `Papers.arxiv_2606_16028.JointCodec`,
  `Papers.arxiv_2606_16028.jointMinimaxDistortion`.

## Source correspondence

* `main.tex` (Section 2 & Section 3, `def:prelim_codec`,
  `def:disc_maps`, lines 275–376): measures, dyadic intervals, codecs, and coding schemes.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2606_16028

open MeasureTheory Set

/-! ### 1. Measures on `[0, 1]` and Dyadic Subsets -/

/-- Lebesgue measure restricted to `[0, 1]`. -/
noncomputable def unitMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

lemma unitMeasure_def : unitMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rw [unitMeasure]

lemma unitMeasure_eq_restrict_Ico :
    unitMeasure = volume.restrict (Set.Ico (0 : ℝ) 1) := by
  rw [unitMeasure_def]
  exact (Measure.restrict_congr_set Ico_ae_eq_Icc).symm

instance instIsProbabilityMeasureUnitMeasure : IsProbabilityMeasure unitMeasure := by
  constructor
  rw [unitMeasure_def, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

instance instIsFiniteMeasureUnitMeasure : IsFiniteMeasure unitMeasure :=
  inferInstance

/-- The `i`-th dyadic subinterval of `[0, 1)` at scale `L`: `2^{-L}[i, i + 1)`. -/
noncomputable def dyadicU (L i : ℕ) : Set ℝ :=
  Set.Ico ((i : ℝ) * (2 : ℝ) ^ (-(L : ℤ))) (((i : ℝ) + 1) * (2 : ℝ) ^ (-(L : ℤ)))

lemma dyadicU_def (L i : ℕ) :
    dyadicU L i =
      Set.Ico ((i : ℝ) * (2 : ℝ) ^ (-(L : ℤ))) (((i : ℝ) + 1) * (2 : ℝ) ^ (-(L : ℤ))) := by
  rw [dyadicU]

@[simp]
lemma mem_dyadicU {L i : ℕ} {x : ℝ} :
    x ∈ dyadicU L i ↔
      (i : ℝ) * (2 : ℝ) ^ (-(L : ℤ)) ≤ x ∧ x < ((i : ℝ) + 1) * (2 : ℝ) ^ (-(L : ℤ)) := by
  rw [dyadicU_def, mem_Ico]

@[simp]
lemma dyadicU_zero_zero : dyadicU 0 0 = Set.Ico (0 : ℝ) 1 := by
  simp [dyadicU_def]

lemma measurableSet_dyadicU (L i : ℕ) : MeasurableSet (dyadicU L i) := by
  rw [dyadicU_def]
  exact measurableSet_Ico

/-- The `i`-th dyadic subinterval of `[-1, 1)` at scale `L`: `2^{-L+1}[i, i + 1) - 1`. -/
noncomputable def dyadicV (L i : ℕ) : Set ℝ :=
  Set.Ico ((i : ℝ) * (2 : ℝ) ^ (-(L : ℤ) + 1) - 1)
    (((i : ℝ) + 1) * (2 : ℝ) ^ (-(L : ℤ) + 1) - 1)

lemma dyadicV_def (L i : ℕ) :
    dyadicV L i =
      Set.Ico ((i : ℝ) * (2 : ℝ) ^ (-(L : ℤ) + 1) - 1)
        (((i : ℝ) + 1) * (2 : ℝ) ^ (-(L : ℤ) + 1) - 1) := by
  rw [dyadicV]

@[simp]
lemma mem_dyadicV {L i : ℕ} {y : ℝ} :
    y ∈ dyadicV L i ↔ (y + 1) / 2 ∈ dyadicU L i := by
  rw [mem_dyadicU, dyadicV_def, mem_Ico]
  have hz : (2 : ℝ) ^ (-(L : ℤ) + 1) = 2 * (2 : ℝ) ^ (-(L : ℤ)) := by
    rw [zpow_add₀ (by norm_num), zpow_one, mul_comm]
  rw [hz]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma dyadicU_subset_Ico {L i : ℕ} (hi : i < 2 ^ L) : dyadicU L i ⊆ Set.Ico (0 : ℝ) 1 := by
  intro x hx
  rw [mem_dyadicU] at hx
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(L : ℤ)) := by positivity
  have h0 : (0 : ℝ) ≤ (i : ℝ) * (2 : ℝ) ^ (-(L : ℤ)) := by positivity
  have hle : ((i : ℝ) + 1) * (2 : ℝ) ^ (-(L : ℤ)) ≤ 1 := by
    have hi1 : (i : ℝ) + 1 ≤ (2 : ℝ) ^ L := by exact_mod_cast hi
    have hmul : ((i : ℝ) + 1) * (2 : ℝ) ^ (-(L : ℤ)) ≤ (2 : ℝ) ^ L * (2 : ℝ) ^ (-(L : ℤ)) :=
      mul_le_mul_of_nonneg_right hi1 hpos.le
    calc ((i : ℝ) + 1) * (2 : ℝ) ^ (-(L : ℤ))
        ≤ (2 : ℝ) ^ (L : ℤ) * (2 : ℝ) ^ (-(L : ℤ)) := by simpa [zpow_natCast] using hmul
      _ = 1 := by rw [← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
  exact ⟨h0.trans hx.1, hx.2.trans_le hle⟩

lemma dyadicU_disjoint {L i j : ℕ} (hij : i ≠ j) : Disjoint (dyadicU L i) (dyadicU L j) := by
  wlog hlt : i < j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  rw [Set.disjoint_left]
  intro x hxi hxj
  rw [mem_dyadicU] at hxi hxj
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(L : ℤ)) := by positivity
  have hi1 : ((i : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast hlt
  have hle : ((i : ℝ) + 1) * (2 : ℝ) ^ (-(L : ℤ)) ≤ (j : ℝ) * (2 : ℝ) ^ (-(L : ℤ)) :=
    mul_le_mul_of_nonneg_right hi1 hpos.le
  linarith [hxi.2, hxj.1]

/-- Lebesgue measure restricted to the dyadic interval `\mathcal{U}_i^{(L)}`. -/
noncomputable def dyadicMeasure (L i : ℕ) : Measure ℝ :=
  volume.restrict (dyadicU L i)

lemma dyadicMeasure_def (L i : ℕ) : dyadicMeasure L i = volume.restrict (dyadicU L i) := by
  rw [dyadicMeasure]

lemma dyadicMeasure_zero_zero : dyadicMeasure 0 0 = unitMeasure := by
  rw [dyadicMeasure_def, dyadicU_zero_zero, unitMeasure_eq_restrict_Ico]

lemma dyadicMeasure_le_unitMeasure {L i : ℕ} (hi : i < 2 ^ L) :
    dyadicMeasure L i ≤ unitMeasure := by
  rw [dyadicMeasure_def, unitMeasure_eq_restrict_Ico]
  exact Measure.restrict_mono (dyadicU_subset_Ico hi) le_rfl

lemma volume_dyadicU (L i : ℕ) : volume (dyadicU L i) = ENNReal.ofReal ((2 : ℝ) ^ (-(L : ℤ))) := by
  rw [dyadicU_def, Real.volume_Ico]
  congr 1
  ring

instance instNeZeroDyadicMeasure (L i : ℕ) : NeZero (dyadicMeasure L i) := by
  constructor
  intro h0
  have h := congrArg (fun μ : Measure ℝ ↦ μ (dyadicU L i)) h0
  rw [dyadicMeasure_def, Measure.restrict_apply_self, volume_dyadicU] at h
  simp only [FunLike.coe_zero, Pi.zero_apply] at h
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(L : ℤ)) := by positivity
  exact (ENNReal.ofReal_pos.mpr hpos).ne' h

instance instIsFiniteMeasureDyadicMeasure (L i : ℕ) : IsFiniteMeasure (dyadicMeasure L i) := by
  constructor
  rw [dyadicMeasure_def, Measure.restrict_apply_univ, volume_dyadicU]
  exact ENNReal.ofReal_lt_top

lemma norm_lp_top_le_of_ae_bound {E : Type*} [NormedAddCommGroup E] {μ : Measure ℝ}
    (f : Lp E ⊤ μ) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : ‖f‖ ≤ C := by
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.memLp f).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hC (eLpNormEssSup_le_of_ae_bound hf)

lemma ae_norm_le_lp_top {E : Type*} [NormedAddCommGroup E] {μ : Measure ℝ}
    (f : Lp E ⊤ μ) : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖f‖ := by
  simpa [Lp.norm_def, toReal_eLpNorm] using ae_le_lpNorm_exponent_top (Lp.memLp f)

lemma le_norm_lp_top_of_pos_measure {E : Type*} [NormedAddCommGroup E] {μ : Measure ℝ}
    (f : Lp E ⊤ μ) {c : ℝ}
    (hpos : ∀ r < c, 0 < μ {x | r ≤ ‖f x‖}) : c ≤ ‖f‖ := by
  by_contra hlt
  push Not at hlt
  let r := (‖f‖ + c) / 2
  have hr1 : ‖f‖ < r := by dsimp [r]; linarith
  have hr2 : r < c := by dsimp [r]; linarith
  have hae : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖f‖ := ae_norm_le_lp_top f
  have hnull : μ {x | r ≤ ‖f x‖} = 0 := by
    rw [ae_iff] at hae
    refine measure_mono_null (fun x hx ↦ ?_) hae
    simp only [Set.mem_ofPred_eq, not_le]
    exact lt_of_lt_of_le hr1 hx
  exact (hpos r hr2).ne' hnull

/-- Restrict an `L^∞([0, 1])` function to `L^∞(\mathcal{U}_j^{(L_0)})`. -/
noncomputable def restrictDyadic {L₀ j : ℕ} (hj : j < 2 ^ L₀) (f : Lp ℝ ⊤ unitMeasure) :
    Lp ℝ ⊤ (dyadicMeasure L₀ j) :=
  ((Lp.memLp f).mono_measure (dyadicMeasure_le_unitMeasure hj)).toLp f

lemma restrictDyadic_ae_eq {L₀ j : ℕ} (hj : j < 2 ^ L₀) (f : Lp ℝ ⊤ unitMeasure) :
    (restrictDyadic hj f : ℝ → ℝ) =ᵐ[dyadicMeasure L₀ j] f := by
  rw [restrictDyadic]
  exact MemLp.coeFn_toLp _

lemma restrictDyadic_sub {L₀ j : ℕ} (hj : j < 2 ^ L₀) (f g : Lp ℝ ⊤ unitMeasure) :
    restrictDyadic hj (f - g) = restrictDyadic hj f - restrictDyadic hj g := by
  ext1
  have hf := restrictDyadic_ae_eq hj f
  have hg := restrictDyadic_ae_eq hj g
  have hfg := restrictDyadic_ae_eq hj (f - g)
  have hsub1 : ((restrictDyadic hj f - restrictDyadic hj g : Lp ℝ ⊤ (dyadicMeasure L₀ j)) :
      ℝ → ℝ) =ᵐ[dyadicMeasure L₀ j] fun x ↦ restrictDyadic hj f x - restrictDyadic hj g x :=
    Lp.coeFn_sub _ _
  have hsub2 : ((f - g : Lp ℝ ⊤ unitMeasure) : ℝ → ℝ) =ᵐ[dyadicMeasure L₀ j]
      fun x ↦ f x - g x :=
    ae_mono (dyadicMeasure_le_unitMeasure hj) (Lp.coeFn_sub f g)
  filter_upwards [hf, hg, hfg, hsub1, hsub2] with x hxf hxg hxfg hs1 hs2
  rw [hxfg, hs1, hs2, hxf, hxg]

lemma norm_restrictDyadic_le {L₀ j : ℕ} (hj : j < 2 ^ L₀) (f : Lp ℝ ⊤ unitMeasure) :
    ‖restrictDyadic hj f‖ ≤ ‖f‖ := by
  refine norm_lp_top_le_of_ae_bound _ (norm_nonneg f) ?_
  filter_upwards [restrictDyadic_ae_eq hj f,
    ae_mono (dyadicMeasure_le_unitMeasure hj) (ae_norm_le_lp_top f)] with x hx1 hx2
  simpa [hx1] using hx2

lemma restrictDyadic_zero_zero (f : Lp ℝ ⊤ unitMeasure) :
    ‖restrictDyadic (L₀ := 0) (j := 0) (by norm_num) f‖ = ‖f‖ := by
  refine le_antisymm (norm_restrictDyadic_le _ f) ?_
  refine norm_lp_top_le_of_ae_bound f (norm_nonneg _) ?_
  have hbound : ∀ᵐ x ∂dyadicMeasure 0 0,
      ‖restrictDyadic (L₀ := 0) (j := 0) (by norm_num) f x‖ ≤
        ‖restrictDyadic (L₀ := 0) (j := 0) (by norm_num) f‖ :=
    ae_norm_le_lp_top _
  have hae := restrictDyadic_ae_eq (L₀ := 0) (j := 0) (by norm_num) f
  have hcomb : ∀ᵐ x ∂dyadicMeasure 0 0,
      ‖f x‖ ≤ ‖restrictDyadic (L₀ := 0) (j := 0) (by norm_num) f‖ := by
    filter_upwards [hae, hbound] with x hx1 hx2
    simpa [hx1] using hx2
  exact ae_mono dyadicMeasure_zero_zero.ge hcomb

/-! ### 2. `L^∞` Coordinate API on `[0, 1]` -/

/-- Extract the `j`-th coordinate of an element of `L^∞([0, 1]; ℝ^M)`. -/
noncomputable def coordLp {M : ℕ} (h : Lp (Fin M → ℝ) ⊤ unitMeasure) (j : Fin M) :
    Lp ℝ ⊤ unitMeasure :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M ↦ ℝ) j).compLpL ⊤ unitMeasure h

lemma coordLp_ae_eq {M : ℕ} (h : Lp (Fin M → ℝ) ⊤ unitMeasure) (j : Fin M) :
    (coordLp h j : ℝ → ℝ) =ᵐ[unitMeasure] fun x ↦ h x j := by
  simpa [coordLp] using
    (ContinuousLinearMap.coeFn_compLpL
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M ↦ ℝ) j) h)

lemma norm_coordLp_le {M : ℕ} (h : Lp (Fin M → ℝ) ⊤ unitMeasure) (j : Fin M) :
    ‖coordLp h j‖ ≤ ‖h‖ := by
  have hclm := ContinuousLinearMap.le_of_opNorm_le _
    (ContinuousLinearMap.norm_compLpL_le
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M ↦ ℝ) j)) h
  have hp : ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M ↦ ℝ) j‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      simpa using norm_le_pi_norm v j
  exact hclm.trans (mul_le_of_le_one_left (norm_nonneg h) hp)

/-- Bundle `M` scalar `L^∞([0, 1])` functions into `L^∞([0, 1]; ℝ^M)`. -/
noncomputable def vecOfCoords {M : ℕ} (v : Fin M → Lp ℝ ⊤ unitMeasure) :
    Lp (Fin M → ℝ) ⊤ unitMeasure :=
  MemLp.toLp (fun x j ↦ v j x) (by
    refine memLp_top_of_bound ?_ (∑ j : Fin M, ‖v j‖) ?_
    · exact (AEMeasurable.of_eval fun j ↦
        (Lp.memLp (v j)).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    · have hae : ∀ j : Fin M, ∀ᵐ x ∂unitMeasure, |v j x| ≤ ‖v j‖ := fun j ↦ by
        simpa [Real.norm_eq_abs] using ae_norm_le_lp_top (v j)
      filter_upwards [ae_all_iff.mpr hae] with x hx
      rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
      intro j
      exact (hx j).trans (Finset.single_le_sum (fun k _ ↦ norm_nonneg (v k)) (Finset.mem_univ j)))

lemma vecOfCoords_ae_eq {M : ℕ} (v : Fin M → Lp ℝ ⊤ unitMeasure) :
    (vecOfCoords v : ℝ → Fin M → ℝ) =ᵐ[unitMeasure] fun x j ↦ v j x := by
  rw [vecOfCoords]
  exact MemLp.coeFn_toLp _

@[simp]
lemma coordLp_vecOfCoords {M : ℕ} (v : Fin M → Lp ℝ ⊤ unitMeasure) (j : Fin M) :
    coordLp (vecOfCoords v) j = v j := by
  ext1
  filter_upwards [coordLp_ae_eq (vecOfCoords v) j, vecOfCoords_ae_eq v] with x hx1 hx2
  simp [hx1, hx2]

@[simp]
lemma vecOfCoords_coordLp {M : ℕ} (h : Lp (Fin M → ℝ) ⊤ unitMeasure) :
    vecOfCoords (coordLp h) = h := by
  ext1
  have hae : ∀ j : Fin M, (coordLp h j : ℝ → ℝ) =ᵐ[unitMeasure] fun x ↦ h x j :=
    fun j ↦ coordLp_ae_eq h j
  filter_upwards [vecOfCoords_ae_eq (coordLp h), ae_all_iff.mpr hae] with x hx1 hx2
  ext j
  simp [hx1, hx2 j]

lemma norm_lp_pi_eq_sup {M : ℕ} [NeZero M] (h : Lp (Fin M → ℝ) ⊤ unitMeasure) :
    ‖h‖ = ⨆ j : Fin M, ‖coordLp h j‖ := by
  refine le_antisymm ?_ ?_
  · refine norm_lp_top_le_of_ae_bound h (Real.iSup_nonneg fun _ ↦ norm_nonneg _) ?_
    have hae : ∀ j : Fin M, ∀ᵐ x ∂unitMeasure, ‖coordLp h j x‖ ≤ ‖coordLp h j‖ :=
      fun j ↦ ae_norm_le_lp_top (coordLp h j)
    have hae2 : ∀ j : Fin M, (coordLp h j : ℝ → ℝ) =ᵐ[unitMeasure] fun x ↦ h x j :=
      fun j ↦ coordLp_ae_eq h j
    filter_upwards [ae_all_iff.mpr hae, ae_all_iff.mpr hae2] with x hx1 hx2
    rw [pi_norm_le_iff_of_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _)]
    intro j
    have hj : ‖h x j‖ ≤ ‖coordLp h j‖ := by
      simpa [hx2 j] using hx1 j
    exact hj.trans (le_ciSup (f := fun i ↦ ‖coordLp h i‖) (Finite.bddAbove_range _) j)
  · exact ciSup_le fun j ↦ norm_coordLp_le h j

/-! ### 3. Codecs, Discretization Maps, and Joint/Separate Coding -/

/-- An `n`-bit encoder/decoder pair for `S ⊆ X`. -/
@[ext]
structure Codec (X : Type*) (S : Set X) (n : ℕ) where
  /-- Encoder mapping elements of `S` to `n`-bit vectors. -/
  encode : S → (Fin n → Bool)
  /-- Decoder mapping `n`-bit vectors back to `X`. -/
  decode : (Fin n → Bool) → X

/-- Realized reconstruction map `δ_D ∘ δ_E` of a codec on `S`. -/
def Codec.apply {X : Type*} {S : Set X} {n : ℕ} (c : Codec X S n) (x : S) : X :=
  c.decode (c.encode x)

lemma Codec.apply_def {X : Type*} {S : Set X} {n : ℕ} (c : Codec X S n) (x : S) :
    c.apply x = c.decode (c.encode x) := by
  rw [Codec.apply]

lemma Codec.apply_mem_range_decode {X : Type*} {S : Set X} {n : ℕ} (c : Codec X S n) (x : S) :
    c.apply x ∈ Set.range c.decode :=
  ⟨c.encode x, rfl⟩

/-- Worst-case reconstruction distortion `sup_{x ∈ S} ‖x - δ_D(δ_E(x))‖` of a codec. -/
noncomputable def Codec.worstDistortion {X : Type*} [NormedAddCommGroup X]
    {S : Set X} {n : ℕ} (c : Codec X S n) : ℝ :=
  ⨆ x : S, ‖(x : X) - c.apply x‖

lemma Codec.worstDistortion_def {X : Type*} [NormedAddCommGroup X]
    {S : Set X} {n : ℕ} (c : Codec X S n) :
    c.worstDistortion = ⨆ x : S, ‖(x : X) - c.apply x‖ := by
  rw [Codec.worstDistortion]

lemma Codec.norm_sub_apply_le_worstDistortion {X : Type*} [NormedAddCommGroup X]
    {S : Set X} {n : ℕ} (c : Codec X S n)
    (hbdd : BddAbove (Set.range fun x : S ↦ ‖(x : X) - c.apply x‖)) (x : S) :
    ‖(x : X) - c.apply x‖ ≤ c.worstDistortion :=
  le_ciSup hbdd x

/-- Minimax `n`-bit distortion `D_n(S, X)`. -/
noncomputable def minimaxDistortion (X : Type*) [NormedAddCommGroup X]
    (S : Set X) (n : ℕ) : ℝ :=
  ⨅ c : Codec X S n, c.worstDistortion

lemma minimaxDistortion_def (X : Type*) [NormedAddCommGroup X] (S : Set X) (n : ℕ) :
    minimaxDistortion X S n = ⨅ c : Codec X S n, c.worstDistortion := by
  rw [minimaxDistortion]

/-- A map `Δ : X → X` is a `B`-bit discretization map if `|range Δ| = 2^B`. -/
def IsDiscretizationMap {X : Type*} (B : ℕ) (Δ : X → X) : Prop :=
  (Set.range Δ).Finite ∧ (Set.range Δ).ncard = 2 ^ B

/-- Projective discretization map `Δ_C(x) ∈ argmin_{y ∈ C} ‖x - y‖` for finite nonempty `C`. -/
noncomputable def projDiscretization {X : Type*} [NormedAddCommGroup X]
    (C : Set X) (x : X) : X := by
  classical
  exact if h : C.Finite ∧ C.Nonempty then
    Classical.choose (Finset.exists_min_image h.1.toFinset (fun y ↦ ‖x - y‖)
      (by simpa [Set.Finite.toFinset_nonempty] using h.2))
  else 0

lemma projDiscretization_mem {X : Type*} [NormedAddCommGroup X]
    {C : Set X} (hfin : C.Finite) (hne : C.Nonempty) (x : X) :
    projDiscretization C x ∈ C := by
  classical
  rw [projDiscretization]
  simp only [hfin, hne, and_self, ↓reduceDIte]
  have hspec := Classical.choose_spec (Finset.exists_min_image hfin.toFinset (fun y ↦ ‖x - y‖)
    (by simpa [Set.Finite.toFinset_nonempty] using hne))
  exact hfin.mem_toFinset.mp hspec.1

lemma norm_sub_projDiscretization_le {X : Type*} [NormedAddCommGroup X]
    {C : Set X} (hfin : C.Finite) (hne : C.Nonempty) (x : X) {y : X} (hy : y ∈ C) :
    ‖x - projDiscretization C x‖ ≤ ‖x - y‖ := by
  classical
  rw [projDiscretization]
  simp only [hfin, hne, and_self, ↓reduceDIte]
  have hspec := Classical.choose_spec (Finset.exists_min_image hfin.toFinset (fun z ↦ ‖x - z‖)
    (by simpa [Set.Finite.toFinset_nonempty] using hne))
  exact hspec.2 y (hfin.mem_toFinset.mpr hy)

/-- Worst-case approximation error `sup_{x ∈ S} ‖x - Δ_C(x)‖` of projective discretization. -/
noncomputable def projError {X : Type*} [NormedAddCommGroup X] (S C : Set X) : ℝ :=
  ⨆ x : S, ‖(x : X) - projDiscretization C x‖

/-- Marginal set `H_j = {h_j | h ∈ H}` in `L^∞([0, 1])`. -/
noncomputable def marginalSet {M : ℕ} (H : Set (Lp (Fin M → ℝ) ⊤ unitMeasure)) (j : Fin M) :
    Set (Lp ℝ ⊤ unitMeasure) :=
  (fun h ↦ coordLp h j) '' H

lemma mem_marginalSet {M : ℕ} {H : Set (Lp (Fin M → ℝ) ⊤ unitMeasure)}
    {h : Lp (Fin M → ℝ) ⊤ unitMeasure} (hh : h ∈ H) (j : Fin M) :
    coordLp h j ∈ marginalSet H j := by
  rw [marginalSet]
  exact ⟨h, hh, rfl⟩

lemma mem_marginalSet_iff {M : ℕ} {H : Set (Lp (Fin M → ℝ) ⊤ unitMeasure)} {j : Fin M}
    {g : Lp ℝ ⊤ unitMeasure} :
    g ∈ marginalSet H j ↔ ∃ h ∈ H, coordLp h j = g := by
  rw [marginalSet]
  rfl

/-- Separate `n`-bit codec tuple `C_sep^n` acting independently on each marginal `H_j`. -/
abbrev SeparateCodec (M : ℕ) (H : Set (Lp (Fin M → ℝ) ⊤ unitMeasure)) (n : Fin M → ℕ) : Type :=
  (j : Fin M) → Codec (Lp ℝ ⊤ unitMeasure) (marginalSet H j) (n j)

/-- Reconstructed vector `(δ_{D,0}(δ_{E,0}(h_0)), ..., δ_{D,M-1}(δ_{E,M-1}(h_{M-1})))`. -/
noncomputable def SeparateCodec.apply {M : ℕ} {H : Set (Lp (Fin M → ℝ) ⊤ unitMeasure)}
    {n : Fin M → ℕ} (c : SeparateCodec M H n) (h : H) : Lp (Fin M → ℝ) ⊤ unitMeasure :=
  vecOfCoords fun j ↦ (c j).apply ⟨coordLp h.1 j, mem_marginalSet h.2 j⟩

lemma SeparateCodec.coord_apply {M : ℕ} {H : Set (Lp (Fin M → ℝ) ⊤ unitMeasure)}
    {n : Fin M → ℕ} (c : SeparateCodec M H n) (h : H) (j : Fin M) :
    coordLp (c.apply h) j = (c j).apply ⟨coordLp h.1 j, mem_marginalSet h.2 j⟩ := by
  rw [SeparateCodec.apply]
  exact coordLp_vecOfCoords _ j

/-- Worst-case `L^∞([0, 1]; ℝ^M)` distortion of a separate codec over `H`. -/
noncomputable def SeparateCodec.worstDistortion {M : ℕ}
    {H : Set (Lp (Fin M → ℝ) ⊤ unitMeasure)} {n : Fin M → ℕ}
    (c : SeparateCodec M H n) : ℝ :=
  ⨆ h : H, ‖(h : Lp (Fin M → ℝ) ⊤ unitMeasure) - c.apply h‖

/-- Minimax separate distortion over `C_sep^n`. -/
noncomputable def sepMinimaxDistortion (M : ℕ) (H : Set (Lp (Fin M → ℝ) ⊤ unitMeasure))
    (n : Fin M → ℕ) : ℝ :=
  ⨅ c : SeparateCodec M H n, c.worstDistortion

/-- Joint `N`-bit codec `C_joint^N` acting directly on `H ⊆ L^∞([0, 1]; ℝ^M)`. -/
abbrev JointCodec (M : ℕ) (H : Set (Lp (Fin M → ℝ) ⊤ unitMeasure)) (N : ℕ) : Type :=
  Codec (Lp (Fin M → ℝ) ⊤ unitMeasure) H N

/-- Minimax joint distortion over `C_joint^N`. -/
noncomputable def jointMinimaxDistortion (M : ℕ) (H : Set (Lp (Fin M → ℝ) ⊤ unitMeasure))
    (N : ℕ) : ℝ :=
  minimaxDistortion (Lp (Fin M → ℝ) ⊤ unitMeasure) H N

end Papers.arxiv_2606_16028
