module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quan-Hui Yang and Lilu Zhao, "Products of
   Two Integers Avoiding Perfect Powers", arXiv:2608.11921 (2026-08-12 source),
   https://arxiv.org/abs/2608.11921. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11921.DyadicBounds
public import Papers.arxiv_2608_11921.VolumeRegion

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Positivity

/-!
# Coordinate-Boundary Volume and Lattice-Point Bounds for the Two-Height Region

Formalization of Section 4 (`\label{lem:coordinateboundary}`, `\eqref{eq:coordinateboundary}`)
of Quan-Hui Yang and Lilu Zhao, *Products of Two Integers Avoiding Perfect Powers*
(`arXiv:2608.11921`).

## Main declarations
- **Coordinate-boundary region, volume, and integer count**: `smallCoordTwoHeightRegion`,
  `mem_smallCoordTwoHeightRegion_iff`, `smallCoordTwoHeightRegion_subset_twoHeightRegion`,
  `measurableSet_smallCoordTwoHeightRegion`, `smallCoordTwoHeightVolume`,
  `smallCoordTwoHeightVolume_def`, `smallCoordTwoHeightVolume_nonneg`,
  `smallCoordTwoHeightVolume_le_volume_twoHeightRegion`, `smallCoordTwoHeightIntCount`,
  `smallCoordTwoHeightIntCount_def`, `smallCoordTwoHeightIntCount_eq_natCard`,
  `smallCoordTwoHeightIntCount_le_card_twoHeightRegion`.
- **Dyadic covering boxes**: `dyadicCoordBox`, `mem_dyadicCoordBox_iff`,
  `measurableSet_dyadicCoordBox`, `volume_real_dyadicCoordBox`,
  `card_int_dyadicCoordBox`, `twoHeightRegion_subset_biUnion_dyadicCoordBox`,
  `twoHeightRegion_int_le_dyadicSum`, `smallCoordTwoHeightDyadicFinset`,
  `smallCoordTwoHeightVolume_le_dyadicSum`, `smallCoordTwoHeightIntCount_le_dyadicSum`.
- **Coordinate-boundary asymptotics**: `tendsto_limsup_smallCoordTwoHeightVolume_div`,
  `tendsto_limsup_smallCoordTwoHeightIntCount_div`, `eventually_smallCoordTwoHeight_lt`.

## Source correspondence
- Section 4 (`lines 594–631`): `smallCoordTwoHeightVolume` ($V_{d,\varepsilon}(X)$),
  `smallCoordTwoHeightIntCount` ($N_{d,\varepsilon}(X)$),
  `tendsto_limsup_smallCoordTwoHeightVolume_div`,
  `tendsto_limsup_smallCoordTwoHeightIntCount_div` (`\label{lem:coordinateboundary}`,
  `\eqref{eq:coordinateboundary}`).

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2608_11921

open Filter MeasureTheory Set
open scoped Topology

section ImportedHelpers

private lemma mem_twoHeightRegion_iff {d : ℕ} {X : ℝ} {x : EuclideanSpace ℝ (Fin (d - 1))} :
    x ∈ twoHeightRegion d X ↔
      (∀ j, 1 ≤ x j) ∧ (∏ j : Fin (d - 1), (x j) ^ (j.1 + 1) ≤ X) ∧
        (∏ j : Fin (d - 1), (x j) ^ (d - (j.1 + 1)) ≤ X) :=
  Iff.rfl

end ImportedHelpers

section CoordinateBoundaryDefs

/-- The subset of `twoHeightRegion d X` where at least one coordinate satisfies `x j < X ^ ε`. -/
def smallCoordTwoHeightRegion (d : ℕ) (ε X : ℝ) : Set (EuclideanSpace ℝ (Fin (d - 1))) :=
  {x ∈ twoHeightRegion d X | ∃ j : Fin (d - 1), x j < X ^ ε}

/-- Membership characterization for `smallCoordTwoHeightRegion`. -/
@[simp, grind =]
theorem mem_smallCoordTwoHeightRegion_iff {d : ℕ} {ε X : ℝ}
    {x : EuclideanSpace ℝ (Fin (d - 1))} :
    x ∈ smallCoordTwoHeightRegion d ε X ↔
      x ∈ twoHeightRegion d X ∧ ∃ j : Fin (d - 1), x j < X ^ ε :=
  Iff.rfl

/-- `smallCoordTwoHeightRegion d ε X` is contained in `twoHeightRegion d X`. -/
theorem smallCoordTwoHeightRegion_subset_twoHeightRegion (d : ℕ) (ε X : ℝ) :
    smallCoordTwoHeightRegion d ε X ⊆ twoHeightRegion d X :=
  fun _ hx ↦ hx.1

/-- `smallCoordTwoHeightRegion d ε X` is Borel measurable. -/
theorem measurableSet_smallCoordTwoHeightRegion (d : ℕ) (ε X : ℝ) :
    MeasurableSet (smallCoordTwoHeightRegion d ε X) := by
  have heq : smallCoordTwoHeightRegion d ε X =
      twoHeightRegion d X ∩ ⋃ j : Fin (d - 1),
        {x : EuclideanSpace ℝ (Fin (d - 1)) | x j < X ^ ε} := by
    ext x
    simp [Set.mem_iUnion]
  rw [heq]
  exact (measurableSet_twoHeightRegion d X).inter (MeasurableSet.iUnion fun j ↦
    (isOpen_lt (PiLp.continuous_apply 2 _ j) continuous_const).measurableSet)

/-- Volume $V_{d,\varepsilon}(X)$ of points in $\mathcal{R}_d(X)$ with
$\min_j x_j < X^\varepsilon$. -/
noncomputable def smallCoordTwoHeightVolume (d : ℕ) (ε X : ℝ) : ℝ :=
  volume.real (smallCoordTwoHeightRegion d ε X)

/-- Definitional unfolding of `smallCoordTwoHeightVolume`. -/
theorem smallCoordTwoHeightVolume_def (d : ℕ) (ε X : ℝ) :
    smallCoordTwoHeightVolume d ε X = volume.real (smallCoordTwoHeightRegion d ε X) :=
  rfl

/-- `smallCoordTwoHeightVolume d ε X` is nonnegative. -/
theorem smallCoordTwoHeightVolume_nonneg (d : ℕ) (ε X : ℝ) :
    0 ≤ smallCoordTwoHeightVolume d ε X :=
  ENNReal.toReal_nonneg

/-- Volume monotonicity: `smallCoordTwoHeightVolume d ε X ≤ volume.real (twoHeightRegion d X)`. -/
theorem smallCoordTwoHeightVolume_le_volume_twoHeightRegion (d : ℕ) (ε X : ℝ) :
    smallCoordTwoHeightVolume d ε X ≤ volume.real (twoHeightRegion d X) := by
  rw [smallCoordTwoHeightVolume_def]
  exact MeasureTheory.measureReal_mono (smallCoordTwoHeightRegion_subset_twoHeightRegion d ε X)
    (volume_twoHeightRegion_ne_top d X)

/-- Number $N_{d,\varepsilon}(X)$ of positive integer lattice points in $\mathcal{R}_d(X)$ with
at least one coordinate `< X ^ ε`. -/
noncomputable def smallCoordTwoHeightIntCount (d : ℕ) (ε X : ℝ) : ℕ := by
  classical
  exact ((Fintype.piFinset fun _ : Fin (d - 1) ↦ Finset.Icc 1 ⌊X⌋₊).filter
    fun u ↦ WithLp.toLp 2 (fun j ↦ (u j : ℝ)) ∈ smallCoordTwoHeightRegion d ε X).card

/-- Definitional unfolding of `smallCoordTwoHeightIntCount`. -/
theorem smallCoordTwoHeightIntCount_def (d : ℕ) (ε X : ℝ) :
    smallCoordTwoHeightIntCount d ε X =
      by classical exact ((Fintype.piFinset fun _ : Fin (d - 1) ↦ Finset.Icc 1 ⌊X⌋₊).filter
        fun u ↦ WithLp.toLp 2 (fun j ↦ (u j : ℝ)) ∈ smallCoordTwoHeightRegion d ε X).card :=
  rfl

private lemma mem_twoHeightRegion_toLp_coord_le {d : ℕ} {X : ℝ} (hX : 0 ≤ X)
    {u : Fin (d - 1) → ℕ}
    (hu : WithLp.toLp 2 (fun j ↦ (u j : ℝ)) ∈ twoHeightRegion d X) (j₀ : Fin (d - 1)) :
    1 ≤ u j₀ ∧ u j₀ ≤ ⌊X⌋₊ := by
  rw [mem_twoHeightRegion_iff] at hu
  rcases hu with ⟨hu1, hprod, _⟩
  have hu1_nat : ∀ j : Fin (d - 1), 1 ≤ u j := fun j ↦ by
    have hj : (1 : ℝ) ≤ (u j : ℝ) := hu1 j
    exact Nat.one_le_cast.mp hj
  have hge1 : ∀ j : Fin (d - 1), (1 : ℝ) ≤ (u j : ℝ) ^ (j.1 + 1) := fun j ↦
    one_le_pow₀ (hu1 j)
  have hsingle : (u j₀ : ℝ) ^ (j₀.1 + 1) ≤ ∏ j : Fin (d - 1), (u j : ℝ) ^ (j.1 + 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    exact le_mul_of_one_le_right (pow_nonneg (Nat.cast_nonneg _) _)
      (Finset.prod_induction _ (fun v ↦ 1 ≤ v)
        (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun k _ ↦ hge1 k)
  have hpow : (u j₀ : ℝ) ≤ (u j₀ : ℝ) ^ (j₀.1 + 1) :=
    le_self_pow₀ (hu1 j₀) (Nat.succ_ne_zero j₀.1)
  exact ⟨hu1_nat j₀, (Nat.le_floor_iff hX).mpr (hpow.trans (hsingle.trans hprod))⟩

/-- `Nat.card` characterization of `smallCoordTwoHeightIntCount` over all `Fin (d - 1) → ℕ`. -/
theorem smallCoordTwoHeightIntCount_eq_natCard (d : ℕ) (ε : ℝ) {X : ℝ} (hX : 0 ≤ X) :
    smallCoordTwoHeightIntCount d ε X =
      Nat.card {u : Fin (d - 1) → ℕ //
        WithLp.toLp 2 (fun j ↦ (u j : ℝ)) ∈ smallCoordTwoHeightRegion d ε X} := by
  classical
  rw [smallCoordTwoHeightIntCount_def]
  let S := (Fintype.piFinset fun _ : Fin (d - 1) ↦ Finset.Icc 1 ⌊X⌋₊).filter
    fun u ↦ WithLp.toLp 2 (fun j ↦ (u j : ℝ)) ∈ smallCoordTwoHeightRegion d ε X
  let e : {u : Fin (d - 1) → ℕ //
      WithLp.toLp 2 (fun j ↦ (u j : ℝ)) ∈ smallCoordTwoHeightRegion d ε X} ≃
      {u : Fin (d - 1) → ℕ // u ∈ S} :=
    { toFun := fun u ↦ ⟨u.1, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦
        Finset.mem_Icc.mpr (mem_twoHeightRegion_toLp_coord_le hX u.2.1 j), u.2⟩⟩
      invFun := fun u ↦ ⟨u.1, (Finset.mem_filter.mp u.2).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Upper bound comparing `smallCoordTwoHeightIntCount d ε X` to all integer points in
`twoHeightRegion d X`. -/
theorem smallCoordTwoHeightIntCount_le_card_twoHeightRegion (d : ℕ) (ε X : ℝ) :
    smallCoordTwoHeightIntCount d ε X ≤
      by classical exact ((Fintype.piFinset fun _ : Fin (d - 1) ↦ Finset.Icc 1 ⌊X⌋₊).filter
        fun u ↦ WithLp.toLp 2 (fun j ↦ (u j : ℝ)) ∈ twoHeightRegion d X).card := by
  classical
  rw [smallCoordTwoHeightIntCount_def]
  exact Finset.card_le_card fun u hu ↦ by
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨hu.1, hu.2.1⟩

end CoordinateBoundaryDefs

section DyadicCovering

/-- Dyadic box $\prod_j [2^{a_j}, 2^{a_j+1})$ in `EuclideanSpace ℝ (Fin (d - 1))`. -/
def dyadicCoordBox (d : ℕ) (a : Fin (d - 1) → ℕ) : Set (EuclideanSpace ℝ (Fin (d - 1))) :=
  {x | ∀ j : Fin (d - 1), (2 : ℝ) ^ (a j) ≤ x j ∧ x j < (2 : ℝ) ^ (a j + 1)}

/-- Membership characterization for `dyadicCoordBox`. -/
@[simp, grind =]
theorem mem_dyadicCoordBox_iff {d : ℕ} {a : Fin (d - 1) → ℕ}
    {x : EuclideanSpace ℝ (Fin (d - 1))} :
    x ∈ dyadicCoordBox d a ↔
      ∀ j : Fin (d - 1), (2 : ℝ) ^ (a j) ≤ x j ∧ x j < (2 : ℝ) ^ (a j + 1) :=
  Iff.rfl

/-- `dyadicCoordBox d a` is Borel measurable. -/
theorem measurableSet_dyadicCoordBox (d : ℕ) (a : Fin (d - 1) → ℕ) :
    MeasurableSet (dyadicCoordBox d a) := by
  have heq : dyadicCoordBox d a =
      ⋂ j : Fin (d - 1),
        {x : EuclideanSpace ℝ (Fin (d - 1)) | (2 : ℝ) ^ (a j) ≤ x j} ∩
        {x : EuclideanSpace ℝ (Fin (d - 1)) | x j < (2 : ℝ) ^ (a j + 1)} := by
    ext x
    simp [Set.mem_iInter]
  rw [heq]
  exact MeasurableSet.iInter fun j ↦
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ j)).measurableSet.inter
      (isOpen_lt (PiLp.continuous_apply 2 _ j) continuous_const).measurableSet

/-- Lebesgue volume of `dyadicCoordBox d a` is exactly `2 ^ (∑ j, a j)`. -/
theorem volume_real_dyadicCoordBox (d : ℕ) (a : Fin (d - 1) → ℕ) :
    volume.real (dyadicCoordBox d a) = (2 : ℝ) ^ (∑ j : Fin (d - 1), a j) := by
  let S : Set (Fin (d - 1) → ℝ) :=
    Set.pi Set.univ fun j ↦ Set.Ico ((2 : ℝ) ^ (a j)) ((2 : ℝ) ^ (a j + 1))
  have hS_meas : MeasurableSet S :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hpre : dyadicCoordBox d a = (@WithLp.ofLp 2 (Fin (d - 1) → ℝ)) ⁻¹' S := by
    ext x
    simp [S, Set.mem_Ico]
  have hmp := (PiLp.volume_preserving_ofLp (Fin (d - 1))).measure_preimage hS_meas.nullMeasurableSet
  rw [Measure.real, hpre, hmp,
    Real.volume_pi_Ico_toReal (fun j ↦ pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))]
  calc ∏ j : Fin (d - 1), ((2 : ℝ) ^ (a j + 1) - (2 : ℝ) ^ (a j))
      = ∏ j : Fin (d - 1), (2 : ℝ) ^ (a j) :=
        Finset.prod_congr rfl fun j _ ↦ by rw [pow_succ]; ring
    _ = (2 : ℝ) ^ (∑ j : Fin (d - 1), a j) := by
        rw [Finset.prod_pow_eq_pow_sum]

/-- Exact integer-point count inside `dyadicCoordBox d a`: there are `2 ^ (∑ j, a j)` tuples. -/
theorem card_int_dyadicCoordBox (d : ℕ) (a : Fin (d - 1) → ℕ) :
    ((Fintype.piFinset fun j : Fin (d - 1) ↦ Finset.Ico (2 ^ (a j)) (2 ^ (a j + 1))).card : ℝ) =
      (2 : ℝ) ^ (∑ j : Fin (d - 1), a j) := by
  rw [Fintype.card_piFinset, Nat.cast_prod]
  have hcoord : ∀ j : Fin (d - 1),
      ((Finset.Ico (2 ^ (a j)) (2 ^ (a j + 1))).card : ℝ) = (2 : ℝ) ^ (a j) := fun j ↦ by
    rw [Nat.card_Ico, Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)),
      Nat.cast_pow, Nat.cast_pow, pow_succ]
    norm_num; ring
  calc ∏ j : Fin (d - 1), ((Finset.Ico (2 ^ (a j)) (2 ^ (a j + 1))).card : ℝ)
      = ∏ j : Fin (d - 1), (2 : ℝ) ^ (a j) := Finset.prod_congr rfl fun j _ ↦ hcoord j
    _ = (2 : ℝ) ^ (∑ j : Fin (d - 1), a j) := by rw [Finset.prod_pow_eq_pow_sum]

private lemma mem_dyadicExponentFinset_zero_of_box {d : ℕ} (hd : 2 ≤ d) {X : ℝ} (hX : 1 ≤ X)
    {x : EuclideanSpace ℝ (Fin (d - 1))} (hx : x ∈ twoHeightRegion d X)
    {a : Fin (d - 1) → ℕ} (hbox : ∀ j, (2 : ℝ) ^ (a j) ≤ x j) :
    a ∈ dyadicExponentFinset d X 0 := by
  rw [mem_dyadicExponentFinset_zero_iff hd hX]
  rw [mem_twoHeightRegion_iff] at hx
  rcases hx with ⟨_, hp1, hp2⟩
  have hlog_pow : ∀ S : ℕ, (2 : ℝ) ^ S ≤ X → (S : ℝ) ≤ Real.logb 2 X := fun S hle ↦ by
    have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX
    calc (S : ℝ) = Real.logb 2 ((2 : ℝ) ^ (S : ℝ)) :=
          (Real.logb_rpow (by norm_num) (by norm_num)).symm
      _ = Real.logb 2 ((2 : ℝ) ^ S) := by rw [Real.rpow_natCast]
      _ ≤ Real.logb 2 X := Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
  refine ⟨?_, ?_⟩
  · have h2pow : (2 : ℝ) ^ (∑ j : Fin (d - 1), (j.1 + 1) * a j) ≤ X := by
      calc (2 : ℝ) ^ (∑ j : Fin (d - 1), (j.1 + 1) * a j)
          = ∏ j : Fin (d - 1), ((2 : ℝ) ^ (a j)) ^ (j.1 + 1) := by
            rw [← Finset.prod_pow_eq_pow_sum]
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            rw [← pow_mul, mul_comm]
        _ ≤ ∏ j : Fin (d - 1), (x j) ^ (j.1 + 1) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
              fun j _ ↦ pow_le_pow_left₀ (by positivity) (hbox j) _
        _ ≤ X := hp1
    simpa [Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hlog_pow _ h2pow
  · have h2pow : (2 : ℝ) ^ (∑ j : Fin (d - 1), (d - (j.1 + 1)) * a j) ≤ X := by
      calc (2 : ℝ) ^ (∑ j : Fin (d - 1), (d - (j.1 + 1)) * a j)
          = ∏ j : Fin (d - 1), ((2 : ℝ) ^ (a j)) ^ (d - (j.1 + 1)) := by
            rw [← Finset.prod_pow_eq_pow_sum]
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            rw [← pow_mul, mul_comm]
        _ ≤ ∏ j : Fin (d - 1), (x j) ^ (d - (j.1 + 1)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
              fun j _ ↦ pow_le_pow_left₀ (by positivity) (hbox j) _
        _ ≤ X := hp2
    simpa [Nat.cast_sum, Nat.cast_mul] using hlog_pow _ h2pow

private lemma exists_dyadicCoordBox_mem {d : ℕ} (hd : 2 ≤ d) {X : ℝ} (hX : 1 ≤ X)
    {x : EuclideanSpace ℝ (Fin (d - 1))} (hx : x ∈ twoHeightRegion d X) :
    ∃ a ∈ dyadicExponentFinset d X 0, x ∈ dyadicCoordBox d a := by
  let a : Fin (d - 1) → ℕ := fun j ↦ ⌊Real.logb 2 (x j)⌋₊
  have hbox : x ∈ dyadicCoordBox d a := fun j ↦ by
    have hxj : 1 ≤ x j := (mem_twoHeightRegion_iff.mp hx).1 j
    have hxj_pos : 0 < x j := lt_of_lt_of_le zero_lt_one hxj
    have hlog_nn : 0 ≤ Real.logb 2 (x j) := Real.logb_nonneg (by norm_num) hxj
    have hfl_le : (a j : ℝ) ≤ Real.logb 2 (x j) := Nat.floor_le hlog_nn
    have hlt_fl : Real.logb 2 (x j) < (a j : ℝ) + 1 := Nat.lt_floor_add_one _
    refine ⟨?_, ?_⟩
    · calc (2 : ℝ) ^ (a j) = (2 : ℝ) ^ (a j : ℝ) := (Real.rpow_natCast 2 (a j)).symm
        _ ≤ (2 : ℝ) ^ Real.logb 2 (x j) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hfl_le
        _ = x j := Real.rpow_logb (by norm_num) (by norm_num) hxj_pos
    · calc x j = (2 : ℝ) ^ Real.logb 2 (x j) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hxj_pos).symm
        _ < (2 : ℝ) ^ ((a j : ℝ) + 1) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt_fl
        _ = (2 : ℝ) ^ (a j + 1) := by
          rw [← Real.rpow_natCast 2 (a j + 1), Nat.cast_add, Nat.cast_one]
  exact ⟨a, mem_dyadicExponentFinset_zero_of_box hd hX hx fun j ↦ (hbox j).1, hbox⟩

/-- Every point of `twoHeightRegion d X` (`2 ≤ d`, `1 ≤ X`) is covered by the dyadic boxes indexed
by `dyadicExponentFinset d X 0`. -/
theorem twoHeightRegion_subset_biUnion_dyadicCoordBox {d : ℕ} (hd : 2 ≤ d) {X : ℝ} (hX : 1 ≤ X) :
    twoHeightRegion d X ⊆ ⋃ a ∈ dyadicExponentFinset d X 0, dyadicCoordBox d a := by
  intro x hx
  obtain ⟨a, ha, hbox⟩ := exists_dyadicCoordBox_mem hd hX hx
  exact Set.mem_iUnion₂.mpr ⟨a, ha, hbox⟩

/-- Finset of dyadic exponent vectors in `dyadicExponentFinset d X 0` with at least one
coordinate strictly below `⌈ε * Real.logb 2 X⌉₊`. -/
noncomputable def smallCoordTwoHeightDyadicFinset (d : ℕ) (ε X : ℝ) :
    Finset (Fin (d - 1) → ℕ) := by
  classical
  exact (dyadicExponentFinset d X 0).filter
    fun a ↦ ∃ j₀ : Fin (d - 1), a j₀ < ⌈ε * Real.logb 2 X⌉₊

/-- Membership characterization for `smallCoordTwoHeightDyadicFinset`. -/
@[simp, grind =]
theorem mem_smallCoordTwoHeightDyadicFinset {d : ℕ} {ε X : ℝ} {a : Fin (d - 1) → ℕ} :
    a ∈ smallCoordTwoHeightDyadicFinset d ε X ↔
      a ∈ dyadicExponentFinset d X 0 ∧ ∃ j₀ : Fin (d - 1), a j₀ < ⌈ε * Real.logb 2 X⌉₊ := by
  classical
  rw [smallCoordTwoHeightDyadicFinset, Finset.mem_filter]

private lemma exists_coord_lt_ceil_of_mem_smallCoord {d : ℕ} {ε X : ℝ}
    {x : EuclideanSpace ℝ (Fin (d - 1))} {a : Fin (d - 1) → ℕ}
    (hx : ∃ j : Fin (d - 1), x j < X ^ ε) (hbox : x ∈ dyadicCoordBox d a) (hX : 1 ≤ X) :
    ∃ j₀ : Fin (d - 1), a j₀ < ⌈ε * Real.logb 2 X⌉₊ := by
  obtain ⟨j₀, hj₀⟩ := hx
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hpow_lt : (2 : ℝ) ^ (a j₀ : ℝ) < (2 : ℝ) ^ (ε * Real.logb 2 X) := by
    calc (2 : ℝ) ^ (a j₀ : ℝ) = (2 : ℝ) ^ (a j₀) := Real.rpow_natCast 2 (a j₀)
      _ ≤ x j₀ := (hbox j₀).1
      _ < X ^ ε := hj₀
      _ = ((2 : ℝ) ^ Real.logb 2 X) ^ ε := by rw [Real.rpow_logb (by norm_num) (by norm_num) hX_pos]
      _ = (2 : ℝ) ^ (ε * Real.logb 2 X) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
  have hlt_real : (a j₀ : ℝ) < ε * Real.logb 2 X :=
    (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hpow_lt
  exact ⟨j₀, Nat.lt_ceil.mpr hlt_real⟩

/-- Filtered-finset dyadic upper bound for integer points in any subset `S ⊆ twoHeightRegion d X`
whose dyadic boxes all lie in `F ⊆ dyadicExponentFinset d X 0`. -/
private lemma card_int_subset_twoHeightRegion_le_dyadicSum {d : ℕ} (hd : 2 ≤ d)
    {X : ℝ} (hX : 1 ≤ X) (P : EuclideanSpace ℝ (Fin (d - 1)) → Prop)
    (F : Finset (Fin (d - 1) → ℕ))
    (hF : ∀ x a, x ∈ twoHeightRegion d X → P x → x ∈ dyadicCoordBox d a → a ∈ F) :
    (Nat.card {u : Fin (d - 1) → ℕ //
        WithLp.toLp 2 (fun j ↦ (u j : ℝ)) ∈ twoHeightRegion d X ∧
          P (WithLp.toLp 2 (fun j ↦ (u j : ℝ)))} : ℝ) ≤
      ∑ a ∈ F, (2 : ℝ) ^ (∑ j : Fin (d - 1), a j) := by
  classical
  let U := (Fintype.piFinset fun _ : Fin (d - 1) ↦ Finset.Icc 1 ⌊X⌋₊).filter
    fun u : Fin (d - 1) → ℕ ↦ WithLp.toLp 2 (fun j ↦ (u j : ℝ)) ∈ twoHeightRegion d X ∧
      P (WithLp.toLp 2 (fun j ↦ (u j : ℝ)))
  have hX0 : 0 ≤ X := by linarith
  let e : {u : Fin (d - 1) → ℕ //
      WithLp.toLp 2 (fun j ↦ (u j : ℝ)) ∈ twoHeightRegion d X ∧
        P (WithLp.toLp 2 (fun j ↦ (u j : ℝ)))} ≃ {u : Fin (d - 1) → ℕ // u ∈ U} :=
    { toFun := fun u ↦ ⟨u.1, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦
        Finset.mem_Icc.mpr (mem_twoHeightRegion_toLp_coord_le hX0 u.2.1 j), u.2⟩⟩
      invFun := fun u ↦ ⟨u.1, (Finset.mem_filter.mp u.2).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hnat : Nat.card {u : Fin (d - 1) → ℕ //
      WithLp.toLp 2 (fun j ↦ (u j : ℝ)) ∈ twoHeightRegion d X ∧
        P (WithLp.toLp 2 (fun j ↦ (u j : ℝ)))} = U.card := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  let IntBox : (Fin (d - 1) → ℕ) → Finset (Fin (d - 1) → ℕ) := fun a ↦
    Fintype.piFinset fun j ↦ Finset.Ico (2 ^ (a j)) (2 ^ (a j + 1))
  have hsub : U ⊆ F.biUnion IntBox := fun u hu ↦ by
    obtain ⟨_, hx, hPx⟩ := Finset.mem_filter.mp hu
    obtain ⟨a, _, hbox⟩ := exists_dyadicCoordBox_mem hd hX hx
    refine Finset.mem_biUnion.mpr ⟨a, hF _ a hx hPx hbox, Fintype.mem_piFinset.mpr fun j ↦ ?_⟩
    have hj : (2 : ℝ) ^ (a j) ≤ (u j : ℝ) ∧ (u j : ℝ) < (2 : ℝ) ^ (a j + 1) := by
      simpa [PiLp.toLp_apply] using hbox j
    exact Finset.mem_Ico.mpr ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
  rw [hnat]
  calc (U.card : ℝ) ≤ ((F.biUnion IntBox).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ a ∈ F, ((IntBox a).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ = ∑ a ∈ F, (2 : ℝ) ^ (∑ j : Fin (d - 1), a j) :=
        Finset.sum_congr rfl fun a _ ↦ card_int_dyadicCoordBox d a

/-- General dyadic upper bound on all integer points in `twoHeightRegion d X` (`2 ≤ d`, `1 ≤ X`). -/
theorem twoHeightRegion_int_le_dyadicSum {d : ℕ} (hd : 2 ≤ d) {X : ℝ} (hX : 1 ≤ X)
    [DecidablePred fun u : Fin (d - 1) → ℕ ↦
      WithLp.toLp 2 (fun j ↦ (u j : ℝ)) ∈ twoHeightRegion d X] :
    (((Fintype.piFinset fun _ : Fin (d - 1) ↦ Finset.Icc 1 ⌊X⌋₊).filter
        fun u ↦ WithLp.toLp 2 (fun j ↦ (u j : ℝ)) ∈ twoHeightRegion d X).card : ℝ) ≤
      ∑ a ∈ dyadicExponentFinset d X 0, (2 : ℝ) ^ (∑ j : Fin (d - 1), a j) := by
  have hle := card_int_subset_twoHeightRegion_le_dyadicSum hd hX (fun _ ↦ True)
    (dyadicExponentFinset d X 0) fun _ a hx _ hbox ↦
      mem_dyadicExponentFinset_zero_of_box hd hX hx fun j ↦ (hbox j).1
  let U := (Fintype.piFinset fun _ : Fin (d - 1) ↦ Finset.Icc 1 ⌊X⌋₊).filter
    fun u ↦ WithLp.toLp 2 (fun j ↦ (u j : ℝ)) ∈ twoHeightRegion d X
  have hX0 : 0 ≤ X := by linarith
  let e : {u : Fin (d - 1) → ℕ // u ∈ U} ≃
      {u : Fin (d - 1) → ℕ //
        WithLp.toLp 2 (fun j ↦ (u j : ℝ)) ∈ twoHeightRegion d X ∧ True} :=
    { toFun := fun u ↦ ⟨u.1, (Finset.mem_filter.mp u.2).2, trivial⟩
      invFun := fun u ↦ ⟨u.1, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦
        Finset.mem_Icc.mpr (mem_twoHeightRegion_toLp_coord_le hX0 u.2.1 j), u.2.1⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hcard : U.card = Nat.card {u : Fin (d - 1) → ℕ //
      WithLp.toLp 2 (fun j ↦ (u j : ℝ)) ∈ twoHeightRegion d X ∧ True} := by
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact (congrArg (Nat.cast (R := ℝ)) hcard).trans_le hle

/-- Dyadic sum upper bound on `smallCoordTwoHeightVolume d ε X` (`2 ≤ d`, `1 ≤ X`). -/
theorem smallCoordTwoHeightVolume_le_dyadicSum {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) {X : ℝ}
    (hX : 1 ≤ X) :
    smallCoordTwoHeightVolume d ε X ≤
      ∑ a ∈ smallCoordTwoHeightDyadicFinset d ε X, (2 : ℝ) ^ (∑ j : Fin (d - 1), a j) := by
  let F := smallCoordTwoHeightDyadicFinset d ε X
  have hsub : smallCoordTwoHeightRegion d ε X ⊆ ⋃ a ∈ F, dyadicCoordBox d a := fun x hx ↦ by
    obtain ⟨a, ha, hbox⟩ := exists_dyadicCoordBox_mem hd hX hx.1
    exact Set.mem_iUnion₂.mpr ⟨a, mem_smallCoordTwoHeightDyadicFinset.mpr
      ⟨ha, exists_coord_lt_ceil_of_mem_smallCoord hx.2 hbox hX⟩, hbox⟩
  have hfin : ∀ a ∈ F, volume (dyadicCoordBox d a) ≠ ⊤ := fun a _ ↦
    lt_top_iff_ne_top.mp (by
      let S : Set (Fin (d - 1) → ℝ) :=
        Set.pi Set.univ fun j ↦ Set.Ico ((2 : ℝ) ^ (a j)) ((2 : ℝ) ^ (a j + 1))
      have hpre : dyadicCoordBox d a = (@WithLp.ofLp 2 (Fin (d - 1) → ℝ)) ⁻¹' S := by
        ext x; simp [S, Set.mem_Ico]
      have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
      have hmp :=
        (PiLp.volume_preserving_ofLp (Fin (d - 1))).measure_preimage hS_meas.nullMeasurableSet
      rw [hpre, hmp, Real.volume_pi_Ico]
      exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top)
  rw [smallCoordTwoHeightVolume_def]
  calc volume.real (smallCoordTwoHeightRegion d ε X)
      ≤ volume.real (⋃ a ∈ F, dyadicCoordBox d a) :=
        MeasureTheory.measureReal_mono hsub
          (lt_top_iff_ne_top.mp (measure_biUnion_lt_top F.finite_toSet
            fun a ha ↦ lt_top_iff_ne_top.mpr (hfin a ha)))
    _ ≤ ∑ a ∈ F, volume.real (dyadicCoordBox d a) :=
        MeasureTheory.measureReal_biUnion_finset_le F (dyadicCoordBox d)
    _ = ∑ a ∈ F, (2 : ℝ) ^ (∑ j : Fin (d - 1), a j) :=
        Finset.sum_congr rfl fun a _ ↦ volume_real_dyadicCoordBox d a

/-- Dyadic sum upper bound on `smallCoordTwoHeightIntCount d ε X` (`2 ≤ d`, `1 ≤ X`). -/
theorem smallCoordTwoHeightIntCount_le_dyadicSum {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) {X : ℝ}
    (hX : 1 ≤ X) :
    (smallCoordTwoHeightIntCount d ε X : ℝ) ≤
      ∑ a ∈ smallCoordTwoHeightDyadicFinset d ε X, (2 : ℝ) ^ (∑ j : Fin (d - 1), a j) := by
  have hle := card_int_subset_twoHeightRegion_le_dyadicSum hd hX
    (fun x ↦ ∃ j : Fin (d - 1), x j < X ^ ε)
    (smallCoordTwoHeightDyadicFinset d ε X)
    fun _ a hx hPx hbox ↦ mem_smallCoordTwoHeightDyadicFinset.mpr
      ⟨mem_dyadicExponentFinset_zero_of_box hd hX hx fun j ↦ (hbox j).1,
        exists_coord_lt_ceil_of_mem_smallCoord hPx hbox hX⟩
  let e : {u : Fin (d - 1) → ℕ //
        WithLp.toLp 2 (fun j ↦ (u j : ℝ)) ∈ smallCoordTwoHeightRegion d ε X} ≃
      {u : Fin (d - 1) → ℕ //
        WithLp.toLp 2 (fun j ↦ (u j : ℝ)) ∈ twoHeightRegion d X ∧
          ∃ j : Fin (d - 1), (WithLp.toLp 2 (fun j ↦ (u j : ℝ))) j < X ^ ε} :=
    { toFun := fun u ↦ ⟨u.1, mem_smallCoordTwoHeightRegion_iff.mp u.2⟩
      invFun := fun u ↦ ⟨u.1, mem_smallCoordTwoHeightRegion_iff.mpr u.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [smallCoordTwoHeightIntCount_eq_natCard d ε (by linarith), Nat.card_congr e]
  exact hle

end DyadicCovering

section AsymptoticBounds

private lemma card_dyadicWInterval_le_local {d : ℕ} (hd : 1 ≤ d) {L₀ : ℝ} (hL₀ : 0 ≤ L₀)
    {s : ℕ} (hs : s ≤ ⌊2 * L₀ / d⌋₊) :
    (Finset.Icc ⌈(d : ℝ) * (s : ℝ) - L₀⌉₊ ⌊L₀⌋₊).card ≤ d * (⌊2 * L₀ / d⌋₊ - s + 1) := by
  let M : ℕ := ⌊2 * L₀ / d⌋₊
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [Nat.card_Icc]
  have hM_lt : 2 * L₀ / d < (M : ℝ) + 1 := Nat.lt_floor_add_one (2 * L₀ / d)
  have h2L₀_lt : 2 * L₀ < (d : ℝ) * ((M : ℝ) + 1) := by
    simpa [mul_comm] using (div_lt_iff₀ hd_pos).mp hM_lt
  have hk_lt : ((⌊L₀⌋₊ + 1 - ⌈(d : ℝ) * (s : ℝ) - L₀⌉₊ : ℕ) : ℝ) <
      ((d * (M - s + 1) + 1 : ℕ) : ℝ) := by
    by_cases hle : ⌈(d : ℝ) * (s : ℝ) - L₀⌉₊ ≤ ⌊L₀⌋₊ + 1
    · rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
      have hfl : (⌊L₀⌋₊ : ℝ) ≤ L₀ := Nat.floor_le hL₀
      have hcl : (d : ℝ) * (s : ℝ) - L₀ ≤ (⌈(d : ℝ) * (s : ℝ) - L₀⌉₊ : ℝ) := Nat.le_ceil _
      have hMs : ((M - s + 1 : ℕ) : ℝ) = (M : ℝ) + 1 - (s : ℝ) := by
        rw [Nat.cast_add, Nat.cast_sub hs, Nat.cast_one]; ring
      rw [Nat.cast_add, Nat.cast_mul, hMs, Nat.cast_one]; linarith
    · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]; positivity
  exact Nat.le_of_lt_succ (by exact_mod_cast hk_lt)

private lemma filtered_dyadic_sum_le_ge_four {d : ℕ} (hd : 4 ≤ d) {X : ℝ} (hX : 2 ≤ X)
    (ε : ℝ) (hε : 0 < ε) :
    (∑ a ∈ smallCoordTwoHeightDyadicFinset d ε X, (2 : ℝ) ^ (∑ j : Fin (d - 1), a j)) ≤
      ((d : ℝ) * ((d : ℝ) - 1) * dyadicTailSeries 0 * (2 / Real.log 2 + 1) ^ (d - 4)) *
        X ^ ((2 : ℝ) / d) * ((ε / Real.log 2) * Real.log X + 1) *
        (1 + Real.log X) ^ (d - 4) := by
  classical
  let F := smallCoordTwoHeightDyadicFinset d ε X
  let L₀ : ℝ := Real.logb 2 X
  let M : ℕ := ⌊2 * L₀ / d⌋₊
  let Bnd : ℕ := ⌈ε * L₀⌉₊
  have hX1 : 1 ≤ X := by linarith
  have hL₀_nn : 0 ≤ L₀ := Real.logb_nonneg (by norm_num) hX1
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd1_nn : (0 : ℝ) ≤ (d : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ d))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg hX1
  let I_s := Finset.Icc 0 M
  let I_W : ℕ → Finset ℕ := fun s ↦ Finset.Icc ⌈(d : ℝ) * (s : ℝ) - L₀⌉₊ ⌊L₀⌋₊
  let B : ℕ → ℕ → Finset (Fin (d - 1) → ℕ) := fun s W ↦
    (Fintype.piFinset fun _ : Fin (d - 1) ↦ Finset.Icc 0 s).filter
      fun a ↦ ∑ j : Fin (d - 1), a j = s ∧ ∑ j : Fin (d - 1), (j.1 + 1) * a j = W ∧
        ∃ j₀ : Fin (d - 1), a j₀ < Bnd
  have hcover : F ⊆ I_s.biUnion fun s ↦ (I_W s).biUnion fun W ↦ B s W := fun a ha ↦ by
    obtain ⟨ha0, hcoord⟩ := mem_smallCoordTwoHeightDyadicFinset.mp ha
    obtain ⟨_, h1, h2, h3⟩ := mem_dyadicExponentFinset.mp ha0
    let s := ∑ j : Fin (d - 1), a j
    let W := ∑ j : Fin (d - 1), (j.1 + 1) * a j
    have hW_lo : (d : ℝ) * (s : ℝ) - L₀ ≤ (W : ℝ) := by
      have hsum_d : (d : ℝ) * (s : ℝ) - (W : ℝ) =
          ∑ j : Fin (d - 1), ((d - (j.1 + 1) : ℕ) : ℝ) * (a j : ℝ) := by
        simp only [s, W, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hc : ((d - (j.1 + 1) : ℕ) : ℝ) = (d : ℝ) - ((j.1 : ℝ) + 1) := by
          have := Nat.cast_sub (R := ℝ) (by omega : j.1 + 1 ≤ d); push_cast at this; exact this
        rw [hc]; ring
      linarith
    have hsM : s ≤ M := by change (∑ j, a j) + 0 ≤ M at h3; omega
    exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hsM⟩,
      Finset.mem_biUnion.mpr ⟨W, Finset.mem_Icc.mpr
        ⟨Nat.ceil_le.mpr hW_lo, (Nat.le_floor_iff hL₀_nn).mpr (by simpa [W] using h1)⟩,
      Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _,
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)⟩, rfl, rfl, hcoord⟩⟩⟩
  have hdisj_s : (I_s : Set ℕ).PairwiseDisjoint fun s ↦ (I_W s).biUnion fun W ↦ B s W := by
    intro s₁ _ s₂ _ hne; simp only [Function.onFun, Finset.disjoint_left]; intro a ha₁ ha₂
    rcases Finset.mem_biUnion.mp ha₁ with ⟨_, _, hb₁⟩
    rcases Finset.mem_biUnion.mp ha₂ with ⟨_, _, hb₂⟩
    exact hne ((Finset.mem_filter.mp hb₁).2.1.symm.trans (Finset.mem_filter.mp hb₂).2.1)
  have hdisj_W : ∀ s : ℕ, (I_W s : Set ℕ).PairwiseDisjoint (B s) := fun s W₁ _ W₂ _ hne ↦ by
    simp only [Function.onFun, Finset.disjoint_left]; intro a ha₁ ha₂
    exact hne ((Finset.mem_filter.mp ha₁).2.2.1.symm.trans (Finset.mem_filter.mp ha₂).2.2.1)
  have hsum1 : (∑ a ∈ F, (2 : ℝ) ^ (∑ j : Fin (d - 1), a j)) ≤
      ∑ s ∈ I_s, ∑ W ∈ I_W s, ∑ _a ∈ B s W, (2 : ℝ) ^ s := by
    calc (∑ a ∈ F, (2 : ℝ) ^ (∑ j : Fin (d - 1), a j))
        ≤ ∑ a ∈ I_s.biUnion (fun s ↦ (I_W s).biUnion fun W ↦ B s W),
            (2 : ℝ) ^ (∑ j : Fin (d - 1), a j) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ ↦ by positivity
      _ = ∑ s ∈ I_s, ∑ W ∈ I_W s, ∑ a ∈ B s W, (2 : ℝ) ^ (∑ j : Fin (d - 1), a j) := by
          rw [Finset.sum_biUnion hdisj_s]
          exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_biUnion (hdisj_W s)
      _ = ∑ s ∈ I_s, ∑ W ∈ I_W s, ∑ _a ∈ B s W, (2 : ℝ) ^ s :=
          Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun W _ ↦
            Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2.1]
  have hsum2 : (∑ s ∈ I_s, ∑ W ∈ I_W s, ∑ _a ∈ B s W, (2 : ℝ) ^ s) ≤
      ∑ s ∈ I_s, (d : ℝ) * ((M - s : ℕ) + 1 : ℝ) * (2 : ℝ) ^ s *
        (((d - 1 : ℕ) : ℝ) * (Bnd : ℝ) * ((M : ℝ) + 1) ^ (d - 4)) := by
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have hs_le : s ≤ M := (Finset.mem_Icc.mp hs).2
    have hinner : ∑ W ∈ I_W s, ∑ _a ∈ B s W, (2 : ℝ) ^ s ≤
        ∑ _W ∈ I_W s, (((d - 1 : ℕ) : ℝ) * (Bnd : ℝ) * (s + 1 : ℝ) ^ (d - 4) * (2 : ℝ) ^ s) := by
      refine Finset.sum_le_sum fun W _ ↦ ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_dyadicVectors_sum_eq_coord_lt hd s W Bnd) (by positivity)
    refine hinner.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_nat : (I_W s).card ≤ d * (M - s + 1) :=
      card_dyadicWInterval_le_local (by omega) hL₀_nn hs_le
    have hcard_R : ((I_W s).card : ℝ) ≤ (d : ℝ) * ((M - s : ℕ) + 1 : ℝ) := by
      exact_mod_cast hcard_nat
    have hpow_R : ((s + 1 : ℝ) ^ (d - 4)) ≤ ((M : ℝ) + 1) ^ (d - 4) :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hs_le) _
    calc ((I_W s).card : ℝ) *
          (((d - 1 : ℕ) : ℝ) * (Bnd : ℝ) * (s + 1 : ℝ) ^ (d - 4) * (2 : ℝ) ^ s)
        ≤ ((d : ℝ) * ((M - s : ℕ) + 1 : ℝ)) *
            (((d - 1 : ℕ) : ℝ) * (Bnd : ℝ) * ((M : ℝ) + 1) ^ (d - 4) * (2 : ℝ) ^ s) :=
          mul_le_mul hcard_R (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_R (by positivity)) (by positivity))
            (by positivity) (by positivity)
      _ = (d : ℝ) * ((M - s : ℕ) + 1 : ℝ) * (2 : ℝ) ^ s *
            (((d - 1 : ℕ) : ℝ) * (Bnd : ℝ) * ((M : ℝ) + 1) ^ (d - 4)) := by ring
  have hsum3 :
      (∑ s ∈ I_s, (d : ℝ) * ((M - s : ℕ) + 1 : ℝ) * (2 : ℝ) ^ s *
          (((d - 1 : ℕ) : ℝ) * (Bnd : ℝ) * ((M : ℝ) + 1) ^ (d - 4))) ≤
        (d : ℝ) * ((d - 1 : ℕ) : ℝ) * dyadicTailSeries 0 * (2 : ℝ) ^ M *
          (Bnd : ℝ) * ((M : ℝ) + 1) ^ (d - 4) := by
    have hfactor : ∀ s ∈ I_s,
        (d : ℝ) * ((M - s : ℕ) + 1 : ℝ) * (2 : ℝ) ^ s *
            (((d - 1 : ℕ) : ℝ) * (Bnd : ℝ) * ((M : ℝ) + 1) ^ (d - 4)) =
          ((d : ℝ) * ((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ M * (Bnd : ℝ) * ((M : ℝ) + 1) ^ (d - 4)) *
            ((2 : ℝ) ^ (-(((M - s : ℕ) : ℤ))) * ((M - s : ℕ) + 1 : ℝ)) := fun s hs ↦ by
      have hs_le : s ≤ M := (Finset.mem_Icc.mp hs).2
      have hpow_eq : (2 : ℝ) ^ M * (2 : ℝ) ^ (-(((M - s : ℕ) : ℤ))) = (2 : ℝ) ^ s := by
        rw [zpow_neg, zpow_natCast, mul_inv_eq_iff_eq_mul₀ (by positivity), ← pow_add,
          Nat.add_sub_of_le hs_le]
      rw [← hpow_eq]; ring
    rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
    have htail : (∑ s ∈ I_s, (2 : ℝ) ^ (-(((M - s : ℕ) : ℤ))) * ((M - s : ℕ) + 1 : ℝ)) ≤
        dyadicTailSeries 0 := by
      have hreindex : ∑ s ∈ I_s, (2 : ℝ) ^ (-(((M - s : ℕ) : ℤ))) * ((M - s : ℕ) + 1 : ℝ) =
          ∑ k ∈ Finset.range (M + 1),
            (2 : ℝ) ^ (-(((0 + k : ℕ) : ℤ))) * (((0 : ℕ) : ℝ) + (k : ℝ) + 1) := by
        refine Finset.sum_bij (fun s _ ↦ M - s) (fun s hs ↦ Finset.mem_range.mpr ?_)
          (fun s₁ hs₁ s₂ hs₂ hEq ↦ ?_) (fun k hk ↦ ?_) (fun s _ ↦ by simp)
        · have hs2 := (Finset.mem_Icc.mp hs).2; omega
        · have hs1 := (Finset.mem_Icc.mp hs₁).2; have hs2 := (Finset.mem_Icc.mp hs₂).2; omega
        · rw [Finset.mem_range] at hk
          refine ⟨M - k, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, by omega⟩
      rw [hreindex, dyadicTailSeries_def]
      exact (summable_dyadicTailSeries 0).sum_le_tsum (Finset.range (M + 1))
        fun _ _ ↦ by positivity
    calc ((d : ℝ) * ((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ M * (Bnd : ℝ) * ((M : ℝ) + 1) ^ (d - 4)) *
          ∑ s ∈ I_s, (2 : ℝ) ^ (-(((M - s : ℕ) : ℤ))) * ((M - s : ℕ) + 1 : ℝ)
        ≤ ((d : ℝ) * ((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ M * (Bnd : ℝ) * ((M : ℝ) + 1) ^ (d - 4)) *
            dyadicTailSeries 0 :=
          mul_le_mul_of_nonneg_left htail (by positivity)
      _ = _ := by ring
  have h2M : (2 : ℝ) ^ M ≤ X ^ ((2 : ℝ) / d) := by
    have hM_le : (M : ℝ) ≤ 2 * L₀ / d := Nat.floor_le (by positivity)
    calc (2 : ℝ) ^ M = (2 : ℝ) ^ (M : ℝ) := (Real.rpow_natCast 2 M).symm
      _ ≤ (2 : ℝ) ^ (2 * L₀ / d) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hM_le
      _ = ((2 : ℝ) ^ L₀) ^ ((2 : ℝ) / d) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
      _ = X ^ ((2 : ℝ) / d) := by rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
  have hM1 : (M : ℝ) + 1 ≤ (2 / Real.log 2 + 1) * (1 + Real.log X) := by
    have hM_le : (M : ℝ) ≤ (2 / (d * Real.log 2)) * Real.log X := by
      have heq : 2 * L₀ / d = (2 / (d * Real.log 2)) * Real.log X := by
        simp [L₀, Real.logb]; ring
      exact (Nat.floor_le (by positivity)).trans_eq heq
    have hcoef : 2 / (d * Real.log 2) ≤ 2 / Real.log 2 + 1 := by
      have h1 : 2 / (d * Real.log 2) ≤ 2 / Real.log 2 :=
        div_le_div_of_nonneg_left (by norm_num) hlog2
          (le_mul_of_one_le_left hlog2.le (by exact_mod_cast (by omega : 1 ≤ d)))
      linarith
    have h1 : (2 / (d * Real.log 2)) * Real.log X ≤ (2 / Real.log 2 + 1) * Real.log X :=
      mul_le_mul_of_nonneg_right hcoef hlogX
    have h2 : 0 ≤ 2 / Real.log 2 := by positivity
    linarith
  have hM1_pow : ((M : ℝ) + 1) ^ (d - 4) ≤
      (2 / Real.log 2 + 1) ^ (d - 4) * (1 + Real.log X) ^ (d - 4) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hM1 _
  have hBnd_le : (Bnd : ℝ) ≤ (ε / Real.log 2) * Real.log X + 1 := by
    have hcl : (Bnd : ℝ) < ε * L₀ + 1 := Nat.ceil_lt_add_one (by positivity)
    have hεL : ε * L₀ = (ε / Real.log 2) * Real.log X := by simp [L₀, Real.logb]; ring
    linarith
  have hm_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have htail_pos : 0 ≤ dyadicTailSeries 0 := (dyadicTailSeries_pos 0).le
  have hBnd_part : 0 ≤ (ε / Real.log 2) * Real.log X + 1 := by positivity
  have hM1_base : 0 ≤ (M : ℝ) + 1 := by positivity
  calc (∑ a ∈ F, (2 : ℝ) ^ (∑ j : Fin (d - 1), a j))
      ≤ (d : ℝ) * ((d - 1 : ℕ) : ℝ) * dyadicTailSeries 0 * (2 : ℝ) ^ M *
          (Bnd : ℝ) * ((M : ℝ) + 1) ^ (d - 4) :=
        hsum1.trans (hsum2.trans hsum3)
    _ = (d : ℝ) * ((d : ℝ) - 1) * dyadicTailSeries 0 * (2 : ℝ) ^ M *
          (Bnd : ℝ) * ((M : ℝ) + 1) ^ (d - 4) := by rw [hm_cast]
    _ ≤ (d : ℝ) * ((d : ℝ) - 1) * dyadicTailSeries 0 * X ^ ((2 : ℝ) / d) *
          ((ε / Real.log 2) * Real.log X + 1) *
          ((2 / Real.log 2 + 1) ^ (d - 4) * (1 + Real.log X) ^ (d - 4)) := by
        refine mul_le_mul ?_ hM1_pow (pow_nonneg hM1_base _) ?_
        · refine mul_le_mul (mul_le_mul_of_nonneg_left h2M (by positivity)) hBnd_le
            (Nat.cast_nonneg _) (by positivity)
        · exact mul_nonneg (mul_nonneg (mul_nonneg hd_pos.le hd1_nn) htail_pos |>
            (mul_nonneg · (Real.rpow_nonneg (by linarith) _))) hBnd_part
    _ = ((d : ℝ) * ((d : ℝ) - 1) * dyadicTailSeries 0 * (2 / Real.log 2 + 1) ^ (d - 4)) *
          X ^ ((2 : ℝ) / d) * ((ε / Real.log 2) * Real.log X + 1) *
          (1 + Real.log X) ^ (d - 4) := by ring

private lemma mem_dyadicExponentFinset_H_of_three {X ε : ℝ} (hX : 2 ≤ X) (hε0 : 0 < ε)
    (hε1 : ε < 1 / 3) {a : Fin (3 - 1) → ℕ}
    (ha : a ∈ dyadicExponentFinset 3 X 0)
    (hcoord : ∃ j₀ : Fin (3 - 1), a j₀ < ⌈ε * Real.logb 2 X⌉₊) :
    a ∈ dyadicExponentFinset 3 X ⌊max 0 (((1 - 3 * ε) / 6) * Real.logb 2 X - 1)⌋₊ := by
  let L₀ : ℝ := Real.logb 2 X
  have hX1 : 1 ≤ X := by linarith
  have hL₀_nn : 0 ≤ L₀ := Real.logb_nonneg (by norm_num) hX1
  obtain ⟨ha_box, ha1, ha2, ha3⟩ := mem_dyadicExponentFinset.mp ha
  rw [mem_dyadicExponentFinset]
  refine ⟨ha_box, ha1, ha2, ?_⟩
  by_cases hH0 : ⌊max 0 (((1 - 3 * ε) / 6) * Real.logb 2 X - 1)⌋₊ = 0
  · simpa [hH0] using ha3
  · have hHpos : 0 < ⌊max 0 (((1 - 3 * ε) / 6) * L₀ - 1)⌋₊ := Nat.pos_of_ne_zero hH0
    obtain ⟨j₀, hj₀⟩ := hcoord
    have hj₀_real : (a j₀ : ℝ) < ε * L₀ := Nat.lt_ceil.mp hj₀
    have ha1' : (a 0 : ℝ) + 2 * (a 1 : ℝ) ≤ L₀ := by
      rw [Fin.sum_univ_two] at ha1; norm_num at ha1; exact ha1
    have ha2' : 2 * (a 0 : ℝ) + (a 1 : ℝ) ≤ L₀ := by
      rw [Fin.sum_univ_two] at ha2; norm_num at ha2; exact ha2
    have hsum_le : (a 0 : ℝ) + (a 1 : ℝ) < ((1 + ε) / 2) * L₀ := by
      fin_cases j₀
      · have hj₀0 : (a 0 : ℝ) < ε * L₀ := hj₀_real
        linarith
      · have hj₀1 : (a 1 : ℝ) < ε * L₀ := hj₀_real
        linarith
    have hH_le : (⌊max 0 (((1 - 3 * ε) / 6) * L₀ - 1)⌋₊ : ℝ) ≤
        ((1 - 3 * ε) / 6) * L₀ - 1 := by
      have hfl : (⌊max 0 (((1 - 3 * ε) / 6) * L₀ - 1)⌋₊ : ℝ) ≤
          max 0 (((1 - 3 * ε) / 6) * L₀ - 1) := Nat.floor_le (le_max_left _ _)
      rcases max_cases (0 : ℝ) (((1 - 3 * ε) / 6) * L₀ - 1) with ⟨hmax, _⟩ | ⟨hmax, _⟩
      · have hH1 : (1 : ℝ) ≤ (⌊max 0 (((1 - 3 * ε) / 6) * L₀ - 1)⌋₊ : ℝ) :=
          Nat.one_le_cast.mpr hHpos
        linarith
      · linarith
    have hlt_M : ((∑ j : Fin (3 - 1), a j : ℕ) : ℝ) +
          (⌊max 0 (((1 - 3 * ε) / 6) * L₀ - 1)⌋₊ : ℝ) < (⌊2 * L₀ / 3⌋₊ : ℝ) + 1 := by
      rw [Fin.sum_univ_two, Nat.cast_add]
      have h2L3 := Nat.lt_floor_add_one (2 * L₀ / 3)
      linarith
    have hlt_M_nat : (∑ j : Fin (3 - 1), a j) +
        ⌊max 0 (((1 - 3 * ε) / 6) * L₀ - 1)⌋₊ < ⌊2 * L₀ / 3⌋₊ + 1 := by
      exact_mod_cast hlt_M
    change (∑ j : Fin (3 - 1), a j) + ⌊max 0 (((1 - 3 * ε) / 6) * L₀ - 1)⌋₊ ≤
      ⌊2 * L₀ / ((3 : ℕ) : ℝ)⌋₊
    norm_num; omega

private lemma tendsto_limsup_zero_of_bound_ge_four {d : ℕ} (hd : 4 ≤ d)
    (f : ℝ → ℝ → ℝ) (hf_nn : ∀ ε X, 0 ≤ f ε X)
    (hf_le : ∀ ε > 0, ∀ X ≥ 2, f ε X ≤
      ((d : ℝ) * ((d : ℝ) - 1) * dyadicTailSeries 0 * (2 / Real.log 2 + 1) ^ (d - 4)) *
        X ^ ((2 : ℝ) / d) * ((ε / Real.log 2) * Real.log X + 1) *
        (1 + Real.log X) ^ (d - 4)) :
    Tendsto (fun ε : ℝ ↦
      limsup (fun X : ℝ ↦ f ε X / (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3))) atTop)
      (𝓝[>] 0) (𝓝 0) := by
  let K : ℝ := (d : ℝ) * ((d : ℝ) - 1) * dyadicTailSeries 0 * (2 / Real.log 2 + 1) ^ (d - 4)
  let C : ℝ := K * (2 : ℝ) ^ (d - 4) / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK_nn : 0 ≤ K := by
    have := (dyadicTailSeries_pos 0).le
    have : (0 : ℝ) ≤ (d : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ d))
    positivity
  have hlim_C : Tendsto (fun ε : ℝ ↦ C * ε) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun ε : ℝ ↦ C * ε) := continuous_const.mul continuous_id
    exact (hcont.tendsto' 0 0 (mul_zero C)).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_C ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : 0 < ε := Set.mem_Ioi.mp hε
    have hX_bdd : IsBoundedUnder (· ≤ ·) atTop
        (fun X : ℝ ↦ f ε X / (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3))) := by
      refine ⟨K * (2 : ℝ) ^ (d - 4) * (ε / Real.log 2 + 1), ?_⟩
      rw [eventually_map]
      filter_upwards [eventually_ge_atTop (Real.exp 1)] with X hX
      have hlogX1 : 1 ≤ Real.log X := by simpa using Real.log_le_log (Real.exp_pos 1) hX
      have hX2 : 2 ≤ X := (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1).trans hX
      have h1log : 1 + Real.log X ≤ 2 * Real.log X := by linarith
      have hX_pow : 0 < X ^ ((2 : ℝ) / d) := Real.rpow_pos_of_pos (by linarith) _
      have hlog_pow : 0 < (Real.log X) ^ (d - 3) := pow_pos (by linarith) _
      have hpow_split : (Real.log X) ^ (d - 3) = Real.log X * (Real.log X) ^ (d - 4) := by
        rw [show d - 3 = 1 + (d - 4) by omega, pow_add, pow_one]
      have h1 : (ε / Real.log 2) * Real.log X + 1 ≤ (ε / Real.log 2 + 1) * Real.log X := by
        nlinarith
      have h2 : (1 + Real.log X) ^ (d - 4) ≤ (2 : ℝ) ^ (d - 4) * (Real.log X) ^ (d - 4) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) h1log _
      have hden_pos : 0 < X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3) := mul_pos hX_pow hlog_pow
      rw [div_le_iff₀ hden_pos]
      calc f ε X ≤ K * X ^ ((2 : ℝ) / d) * ((ε / Real.log 2) * Real.log X + 1) *
              (1 + Real.log X) ^ (d - 4) := hf_le ε hε0 X hX2
        _ ≤ K * X ^ ((2 : ℝ) / d) * ((ε / Real.log 2 + 1) * Real.log X) *
              ((2 : ℝ) ^ (d - 4) * (Real.log X) ^ (d - 4)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
              (by positivity) (by positivity)
        _ = (K * (2 : ℝ) ^ (d - 4) * (ε / Real.log 2 + 1)) *
              (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3)) := by rw [hpow_split]; ring
    refine le_limsup_of_frequently_le ?_ hX_bdd
    exact ((eventually_ge_atTop (Real.exp 1)).mono fun X hX ↦ by
      have hlogX1 : 1 ≤ Real.log X := by simpa using Real.log_le_log (Real.exp_pos 1) hX
      have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) hX
      exact div_nonneg (hf_nn ε X) (mul_nonneg (Real.rpow_pos_of_pos hXpos _).le
        (pow_nonneg (by linarith) _))).frequently
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : 0 < ε := Set.mem_Ioi.mp hε
    let u : ℝ → ℝ := fun X ↦ f ε X / (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3))
    let v : ℝ → ℝ := fun X ↦ C * ε + K * (2 : ℝ) ^ (d - 4) / Real.log X
    have hu_cob : IsCoboundedUnder (· ≤ ·) atTop u :=
      isCoboundedUnder_le_of_eventually_le atTop <|
        (eventually_ge_atTop (Real.exp 1)).mono fun X hX ↦ by
          have hlogX1 : 1 ≤ Real.log X := by simpa using Real.log_le_log (Real.exp_pos 1) hX
          have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) hX
          exact div_nonneg (hf_nn ε X) (mul_nonneg (Real.rpow_pos_of_pos hXpos _).le
            (pow_nonneg (by linarith) _))
    have hv_lim : Tendsto v atTop (𝓝 (C * ε)) := by
      have h0 : Tendsto (fun X : ℝ ↦ K * (2 : ℝ) ^ (d - 4) / Real.log X) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
      simpa [v] using (tendsto_const_nhds (x := C * ε)).add h0
    have hv_bdd : IsBoundedUnder (· ≤ ·) atTop v := hv_lim.isBoundedUnder_le
    have huv : ∀ᶠ X : ℝ in atTop, u X ≤ v X := by
      filter_upwards [eventually_ge_atTop (Real.exp 1)] with X hX
      have hlogX1 : 1 ≤ Real.log X := by simpa using Real.log_le_log (Real.exp_pos 1) hX
      have hX2 : 2 ≤ X := (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1).trans hX
      have h1log : 1 + Real.log X ≤ 2 * Real.log X := by linarith
      have hX_pow : 0 < X ^ ((2 : ℝ) / d) := Real.rpow_pos_of_pos (by linarith) _
      have hlog_pow : 0 < (Real.log X) ^ (d - 3) := pow_pos (by linarith) _
      have hpow_split : (Real.log X) ^ (d - 3) = Real.log X * (Real.log X) ^ (d - 4) := by
        rw [show d - 3 = 1 + (d - 4) by omega, pow_add, pow_one]
      have h2 : (1 + Real.log X) ^ (d - 4) ≤ (2 : ℝ) ^ (d - 4) * (Real.log X) ^ (d - 4) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) h1log _
      have hden_pos : 0 < X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3) := mul_pos hX_pow hlog_pow
      dsimp only [u, v]
      rw [div_le_iff₀ hden_pos]
      calc f ε X ≤ K * X ^ ((2 : ℝ) / d) * ((ε / Real.log 2) * Real.log X + 1) *
              (1 + Real.log X) ^ (d - 4) := hf_le ε hε0 X hX2
        _ ≤ K * X ^ ((2 : ℝ) / d) * ((ε / Real.log 2) * Real.log X + 1) *
              ((2 : ℝ) ^ (d - 4) * (Real.log X) ^ (d - 4)) := by
            refine mul_le_mul (le_rfl) h2 (by positivity) ?_
            have : 0 ≤ (ε / Real.log 2) * Real.log X + 1 := by positivity
            positivity
        _ = (C * ε + K * (2 : ℝ) ^ (d - 4) / Real.log X) *
              (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3)) := by
            dsimp only [C]
            rw [hpow_split]
            field_simp [hlog2.ne', (by linarith : Real.log X ≠ 0)]
    exact (limsup_le_limsup huv hu_cob hv_bdd).trans_eq hv_lim.limsup_eq

private lemma tendsto_limsup_zero_of_bound_three {C : ℝ}
    (f : ℝ → ℝ → ℝ) (hf_nn : ∀ ε X, 0 ≤ f ε X)
    (hf_le : ∀ ε ∈ Ioo (0 : ℝ) (1 / 3), ∀ X ≥ 2, f ε X ≤
      C * X ^ ((2 : ℝ) / 3) * (1 + Real.log X) ^ (3 - 3) *
        dyadicTailSeries ⌊max 0 (((1 - 3 * ε) / 6) * Real.logb 2 X - 1)⌋₊) :
    Tendsto (fun ε : ℝ ↦
      limsup (fun X : ℝ ↦ f ε X / (X ^ ((2 : ℝ) / 3) * (Real.log X) ^ (3 - 3))) atTop)
      (𝓝[>] 0) (𝓝 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_zero : ∀ ε ∈ Ioo (0 : ℝ) (1 / 3),
      limsup (fun X : ℝ ↦ f ε X / (X ^ ((2 : ℝ) / 3) * (Real.log X) ^ (3 - 3))) atTop = 0 := by
    intro ε hε
    have hc : 0 < (1 - 3 * ε) / 6 := by linarith [hε.1, hε.2]
    let H : ℝ → ℕ := fun X ↦ ⌊max 0 (((1 - 3 * ε) / 6) * Real.logb 2 X - 1)⌋₊
    have hH_top : Tendsto H atTop atTop := by
      have hlog2_top : Tendsto (fun X : ℝ ↦ Real.logb 2 X) atTop atTop :=
        Real.tendsto_log_atTop.atTop_div_const hlog2
      have harg_top : Tendsto (fun X : ℝ ↦ ((1 - 3 * ε) / 6) * Real.logb 2 X - 1) atTop atTop :=
        (hlog2_top.const_mul_atTop hc).atTop_add tendsto_const_nhds
      have hmax_top : Tendsto (fun X : ℝ ↦ max 0 (((1 - 3 * ε) / 6) * Real.logb 2 X - 1))
          atTop atTop :=
        tendsto_atTop_mono (fun X ↦ le_max_right 0 (((1 - 3 * ε) / 6) * Real.logb 2 X - 1))
          harg_top
      exact tendsto_nat_floor_atTop.comp hmax_top
    have htail_zero : Tendsto (fun X : ℝ ↦ C * dyadicTailSeries (H X)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C)).mul (tendsto_dyadicTailSeries.comp hH_top)
    have hlim : Tendsto
        (fun X : ℝ ↦ f ε X / (X ^ ((2 : ℝ) / 3) * (Real.log X) ^ (3 - 3))) atTop (𝓝 0) := by
      refine squeeze_zero' ((eventually_ge_atTop (2 : ℝ)).mono fun X hX ↦ ?_)
        ((eventually_ge_atTop (2 : ℝ)).mono fun X hX ↦ ?_) htail_zero
      · have hXpos : 0 < X := by linarith
        simpa using div_nonneg (hf_nn ε X) (Real.rpow_pos_of_pos hXpos _).le
      · have hXpos : 0 < X := by linarith
        have hpow_pos : 0 < X ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hXpos _
        have hbd := hf_le ε hε X hX
        simp only [Nat.sub_self, pow_zero, mul_one] at hbd ⊢
        rw [div_le_iff₀ hpow_pos]
        exact hbd.trans_eq (by ring)
    exact hlim.limsup_eq
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      limsup (fun X : ℝ ↦ f ε X / (X ^ ((2 : ℝ) / 3) * (Real.log X) ^ (3 - 3))) atTop = 0 := by
    have hIoo : Ioo (0 : ℝ) (1 / 3) ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT (by norm_num)
    exact mem_of_superset hIoo h_zero
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

private lemma filtered_dyadic_sum_le_three {X ε : ℝ} (hX : 2 ≤ X) (hε0 : 0 < ε) (hε1 : ε < 1 / 3) :
    (∑ a ∈ smallCoordTwoHeightDyadicFinset 3 ε X, (2 : ℝ) ^ (∑ j : Fin (3 - 1), a j)) ≤
      (∑ a ∈ dyadicExponentFinset 3 X
        ⌊max 0 (((1 - 3 * ε) / 6) * Real.logb 2 X - 1)⌋₊,
        (2 : ℝ) ^ (∑ j : Fin (3 - 1), a j)) := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha ↦ ?_) (fun _ _ _ ↦ by positivity)
  obtain ⟨ha0, hcoord⟩ := mem_smallCoordTwoHeightDyadicFinset.mp ha
  exact mem_dyadicExponentFinset_H_of_three hX hε0 hε1 ha0 hcoord

/-- Volume coordinate-boundary lemma:
$\lim_{\varepsilon \to 0^+} \limsup_{X \to \infty}
V_{d,\varepsilon}(X) / (X^{2/d} (\log X)^{d-3}) = 0$. -/
theorem tendsto_limsup_smallCoordTwoHeightVolume_div {d : ℕ} (hd : 3 ≤ d) :
    Tendsto (fun ε : ℝ ↦
      limsup (fun X : ℝ ↦
        smallCoordTwoHeightVolume d ε X / (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3))) atTop)
      (𝓝[>] 0) (𝓝 0) := by
  rcases eq_or_lt_of_le hd with rfl | hd4
  · obtain ⟨C, _, hbound⟩ := sum_dyadicExponentFinset_le_H (d := 3) (by omega)
    refine tendsto_limsup_zero_of_bound_three (C := C) (smallCoordTwoHeightVolume 3)
      (fun ε X ↦ smallCoordTwoHeightVolume_nonneg 3 ε X) fun ε hε X hX ↦ ?_
    exact (smallCoordTwoHeightVolume_le_dyadicSum (by omega) ε (by linarith)).trans
      ((filtered_dyadic_sum_le_three hX hε.1 hε.2).trans (hbound X hX _))
  · exact tendsto_limsup_zero_of_bound_ge_four hd4 (smallCoordTwoHeightVolume d)
      (fun ε X ↦ smallCoordTwoHeightVolume_nonneg d ε X) fun ε hε X hX ↦
        (smallCoordTwoHeightVolume_le_dyadicSum (by omega) ε (by linarith)).trans
          (filtered_dyadic_sum_le_ge_four hd4 hX ε hε)

/-- Lattice-point coordinate-boundary lemma:
$\lim_{\varepsilon \to 0^+} \limsup_{X \to \infty}
N_{d,\varepsilon}(X) / (X^{2/d} (\log X)^{d-3}) = 0$. -/
theorem tendsto_limsup_smallCoordTwoHeightIntCount_div {d : ℕ} (hd : 3 ≤ d) :
    Tendsto (fun ε : ℝ ↦
      limsup (fun X : ℝ ↦
        (smallCoordTwoHeightIntCount d ε X : ℝ) /
          (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3))) atTop)
      (𝓝[>] 0) (𝓝 0) := by
  rcases eq_or_lt_of_le hd with rfl | hd4
  · obtain ⟨C, _, hbound⟩ := sum_dyadicExponentFinset_le_H (d := 3) (by omega)
    refine tendsto_limsup_zero_of_bound_three (C := C)
      (fun ε X ↦ (smallCoordTwoHeightIntCount 3 ε X : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) fun ε hε X hX ↦ ?_
    exact (smallCoordTwoHeightIntCount_le_dyadicSum (by omega) ε (by linarith)).trans
      ((filtered_dyadic_sum_le_three hX hε.1 hε.2).trans (hbound X hX _))
  · exact tendsto_limsup_zero_of_bound_ge_four hd4
      (fun ε X ↦ (smallCoordTwoHeightIntCount d ε X : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) fun ε hε X hX ↦
        (smallCoordTwoHeightIntCount_le_dyadicSum (by omega) ε (by linarith)).trans
          (filtered_dyadic_sum_le_ge_four hd4 hX ε hε)

private lemma isBoundedUnder_coordRatio {d : ℕ} (hd : 3 ≤ d)
    (f : ℝ → ℝ)
    (hf : ∀ X ≥ 1, f X ≤ ∑ a ∈ dyadicExponentFinset d X 0, (2 : ℝ) ^ (∑ j : Fin (d - 1), a j)) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun X : ℝ ↦ f X / (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3))) := by
  obtain ⟨C, _, hC⟩ := sum_dyadicExponentFinset_le hd
  refine ⟨C * (2 : ℝ) ^ (d - 3), ?_⟩
  rw [eventually_map]
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with X hX
  have hlogX1 : 1 ≤ Real.log X := by simpa using Real.log_le_log (Real.exp_pos 1) hX
  have hX1 : 1 ≤ X := (by linarith [Real.exp_one_gt_d9] : (1 : ℝ) ≤ Real.exp 1).trans hX
  have hX_pow : 0 < X ^ ((2 : ℝ) / d) := Real.rpow_pos_of_pos (by linarith) _
  have hlog_pow : 0 < (Real.log X) ^ (d - 3) := pow_pos (by linarith) _
  have h1log : 1 + Real.log X ≤ 2 * Real.log X := by linarith
  have hpow : (1 + Real.log X) ^ (d - 3) ≤ (2 : ℝ) ^ (d - 3) * (Real.log X) ^ (d - 3) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) h1log _
  rw [div_le_iff₀ (mul_pos hX_pow hlog_pow)]
  calc f X ≤ ∑ a ∈ dyadicExponentFinset d X 0, (2 : ℝ) ^ (∑ j : Fin (d - 1), a j) := hf X hX1
    _ ≤ C * X ^ ((2 : ℝ) / d) * (1 + Real.log X) ^ (d - 3) := hC X hX1
    _ ≤ C * X ^ ((2 : ℝ) / d) * ((2 : ℝ) ^ (d - 3) * (Real.log X) ^ (d - 3)) :=
        mul_le_mul_of_nonneg_left hpow (by have := hC 1 le_rfl; positivity)
    _ = C * (2 : ℝ) ^ (d - 3) * (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3)) := by ring

/-- Quantitative small-coordinate tail consequence of Lemma 4.2 for downstream use:
given `δ > 0`, for all sufficiently small `ε > 0`, eventually as `X → ∞` both
`smallCoordTwoHeightVolume d ε X` and `smallCoordTwoHeightIntCount d ε X` are bounded by
`δ * X ^ (2 / d) * (Real.log X) ^ (d - 3)`. -/
theorem eventually_smallCoordTwoHeight_lt {d : ℕ} (hd : 3 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ᶠ X : ℝ in atTop,
      smallCoordTwoHeightVolume d ε X < δ * X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3) ∧
      (smallCoordTwoHeightIntCount d ε X : ℝ) <
        δ * X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3) := by
  have hvol := (tendsto_limsup_smallCoordTwoHeightVolume_div hd).eventually (gt_mem_nhds hδ)
  have hint := (tendsto_limsup_smallCoordTwoHeightIntCount_div hd).eventually (gt_mem_nhds hδ)
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhdsWithin_iff.mp hvol
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhdsWithin_iff.mp hint
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun ε hε ↦ ?_⟩
  have hmem₁ : ε ∈ Metric.ball (0 : ℝ) r₁ ∩ Ioi 0 :=
    ⟨by simpa [Real.dist_eq, abs_of_pos hε.1] using hε.2.trans_le (min_le_left _ _), hε.1⟩
  have hmem₂ : ε ∈ Metric.ball (0 : ℝ) r₂ ∩ Ioi 0 :=
    ⟨by simpa [Real.dist_eq, abs_of_pos hε.1] using hε.2.trans_le (min_le_right _ _), hε.1⟩
  have hbdV := isBoundedUnder_coordRatio hd (smallCoordTwoHeightVolume d ε) fun X hX ↦
    (smallCoordTwoHeightVolume_le_dyadicSum (by omega) ε hX).trans
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ ha ↦ (mem_smallCoordTwoHeightDyadicFinset.mp ha).1)
        fun _ _ _ ↦ by positivity)
  have hbdN := isBoundedUnder_coordRatio hd
    (fun X ↦ (smallCoordTwoHeightIntCount d ε X : ℝ)) fun X hX ↦
      (smallCoordTwoHeightIntCount_le_dyadicSum (by omega) ε hX).trans
        (Finset.sum_le_sum_of_subset_of_nonneg
          (fun _ ha ↦ (mem_smallCoordTwoHeightDyadicFinset.mp ha).1)
          fun _ _ _ ↦ by positivity)
  have hevV := eventually_lt_of_limsup_lt (hball₁ hmem₁) hbdV
  have hevN := eventually_lt_of_limsup_lt (hball₂ hmem₂) hbdN
  filter_upwards [hevV, hevN, eventually_gt_atTop (1 : ℝ)] with X hVX hNX hX1
  have hden : 0 < X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3) :=
    mul_pos (Real.rpow_pos_of_pos (by linarith) _) (pow_pos (Real.log_pos hX1) _)
  rw [div_lt_iff₀ hden] at hVX hNX
  exact ⟨hVX.trans_eq (by ring), hNX.trans_eq (by ring)⟩

end AsymptoticBounds

end Papers.arxiv_2608_11921
