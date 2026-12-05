module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Ashburn, "On three conjectures of
   Kimberling concerning the array $\lfloor k\varphi^n\rfloor$", arXiv:2610.05776,
   https://arxiv.org/abs/2610.05776. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_05776.Basic
public import Papers.arxiv_2610_05776.Occurrence
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.OuterMeasure.Basic
public import PaperLib.Combinatorics.Additive.ProgressionDensity
public import PaperLib.NumberTheory.Equidistribution.Basic
public import PaperLib.NumberTheory.Equidistribution.Discrepancy
public import PaperLib.NumberTheory.Equidistribution.Polynomial
public import PaperLib.Probability.Exchangeability.AsymptoticDensity

/-!
# Asymptotic Densities of Occurrence-Count Level Sets (Existence)

This module formalizes the existence half of the natural-density analysis for Alex Ashburn's
paper *On three conjectures of Kimberling concerning the array $\lfloor k\varphi^n\rfloor$*
(`arXiv:2610.05776`):

* `densitySlice`, `truncSliceCount`, `sliceCount`, and `occDensity`: the open-arc slices
  $S_m = \{x \in [0, 1) \mid \{(-1)^{m+1} F_m x\} > 1 - \varphi^{-m}\}$, the truncated and
  total slice-counting functions $A_M(x)$ and $A(x)$, and the limiting Lebesgue measure
  $d_v = \lambda(\{x \in [0, 1) \mid A(x) = v\})$.
* `densitySlice_eq_biUnion`, `measurableSet_densitySlice`, `volume_real_densitySlice`, and
  `fract_add_one_div_fib_mem_densitySlice_iff`: decomposition of $S_m$ into $F_m$ pairwise
  disjoint open intervals of total Lebesgue measure $\varphi^{-m}$, and invariance of $S_m$
  under $x \mapsto x + 1 / F_m$ modulo $1$.
* `fract_mul_goldenRatio_inv_pow`, `mem_row_iff_fract_mem_densitySlice`, and
  `sliceCount_fract_mul_goldenRatio`: the bridge $N \in R_m \iff \{N\varphi\} \in S_m$ and
  $a(N) = A(\{N\varphi\})$.
* `hasAsymptoticDensity_truncSliceCount_eq` and `hasAsymptoticDensity_occCount_eq`: Weyl
  equidistribution for the finite-union approximants $\{N \ge 1 \mid A_M(\{N\varphi\}) = v\}$
  and natural density $d_v$ for $\{N \ge 1 \mid a(N) = v\}$.

## Main declarations

* `Papers.arxiv_2610_05776.densitySlice`, `Papers.arxiv_2610_05776.truncSliceCount`,
  `Papers.arxiv_2610_05776.sliceCount`, `Papers.arxiv_2610_05776.occDensity`
* `Papers.arxiv_2610_05776.densitySlice_eq_biUnion`,
  `Papers.arxiv_2610_05776.measurableSet_densitySlice`,
  `Papers.arxiv_2610_05776.volume_real_densitySlice`,
  `Papers.arxiv_2610_05776.fract_add_one_div_fib_mem_densitySlice_iff`
* `Papers.arxiv_2610_05776.fract_mul_goldenRatio_inv_pow`,
  `Papers.arxiv_2610_05776.mem_row_iff_fract_mem_densitySlice`,
  `Papers.arxiv_2610_05776.sliceCount_fract_mul_goldenRatio`
* `Papers.arxiv_2610_05776.hasAsymptoticDensity_truncSliceCount_eq`,
  `Papers.arxiv_2610_05776.hasAsymptoticDensity_occCount_eq`

## Source correspondence

* `kimberling_golden_array.tex` (`arXiv:2610.05776`):
  * Section 5: `densitySlice`, `sliceLeft`, `sliceRight`,
    `truncSliceCount`, `sliceCount`, `occDensity`, `densitySlice_eq_biUnion`,
    `measurableSet_densitySlice`, `volume_real_densitySlice`, `volume_densitySlice`,
    `fract_add_one_div_fib_mem_densitySlice_iff`.
  * Proposition  (existence): `fract_mul_goldenRatio_inv_pow`,
    `mem_row_iff_fract_mem_densitySlice`, `sliceCount_fract_mul_goldenRatio`,
    `occCount_eq_iff_sliceCount_fract_eq`, `hasAsymptoticDensity_truncSliceCount_eq`,
    `hasAsymptoticDensity_occCount_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_05776

open scoped BigOperators Pointwise symmDiff

private lemma inv_goldenRatio_add_inv_sq :
    Real.goldenRatio⁻¹ + (Real.goldenRatio ^ 2)⁻¹ = 1 := by
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have h1 : Real.goldenRatio ^ 2 * Real.goldenRatio⁻¹ = Real.goldenRatio := by
    rw [sq, mul_assoc, mul_inv_cancel₀ hφ_pos.ne', mul_one]
  have h2 : Real.goldenRatio ^ 2 * (Real.goldenRatio ^ 2)⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero 2 hφ_pos.ne')
  have hmul : Real.goldenRatio ^ 2 * (Real.goldenRatio⁻¹ + (Real.goldenRatio ^ 2)⁻¹) =
      Real.goldenRatio ^ 2 * 1 := by
    rw [mul_add, h1, h2, hsq]
    ring
  exact mul_left_cancel₀ (pow_ne_zero 2 hφ_pos.ne') hmul

/-! ### Open-arc slices $S_m$ and slice-counting functions $A_M(x)$, $A(x)$ -/

section SliceDefinitions

/-- The open-arc slice
$S_m = \{x \in [0, 1) \mid \{(-1)^{m+1} F_m x\} > 1 - \varphi^{-m}\}$. -/
def densitySlice (m : ℕ) : Set ℝ :=
  {x : ℝ | 0 ≤ x ∧ x < 1 ∧
    1 - (Real.goldenRatio ^ m)⁻¹ < Int.fract ((-1 : ℝ) ^ (m + 1) * (Nat.fib m : ℝ) * x)}

/-- Definitional unfolding of `densitySlice`. -/
theorem densitySlice_def (m : ℕ) :
    densitySlice m = {x : ℝ | 0 ≤ x ∧ x < 1 ∧
      1 - (Real.goldenRatio ^ m)⁻¹ < Int.fract ((-1 : ℝ) ^ (m + 1) * (Nat.fib m : ℝ) * x)} :=
  rfl

/-- Membership characterization for `densitySlice`. -/
@[simp]
theorem mem_densitySlice_iff {m : ℕ} {x : ℝ} :
    x ∈ densitySlice m ↔ 0 ≤ x ∧ x < 1 ∧
      1 - (Real.goldenRatio ^ m)⁻¹ < Int.fract ((-1 : ℝ) ^ (m + 1) * (Nat.fib m : ℝ) * x) :=
  Iff.rfl

/-- Every `densitySlice m` is contained in `[0, 1)`. -/
theorem densitySlice_subset_Ico (m : ℕ) : densitySlice m ⊆ Set.Ico 0 1 := by
  intro x hx
  exact ⟨hx.1, hx.2.1⟩

/-- Left endpoint of the $k$-th open subinterval of $S_m$ inside $[0, 1)$. -/
noncomputable def sliceLeft (m k : ℕ) : ℝ :=
  if Even m then (k : ℝ) / (Nat.fib m : ℝ)
  else ((k : ℝ) + 1 - (Real.goldenRatio ^ m)⁻¹) / (Nat.fib m : ℝ)

/-- Definitional unfolding of `sliceLeft`. -/
theorem sliceLeft_def (m k : ℕ) :
    sliceLeft m k =
      if Even m then (k : ℝ) / (Nat.fib m : ℝ)
      else ((k : ℝ) + 1 - (Real.goldenRatio ^ m)⁻¹) / (Nat.fib m : ℝ) :=
  rfl

/-- Right endpoint of the $k$-th open subinterval of $S_m$ inside $[0, 1)$. -/
noncomputable def sliceRight (m k : ℕ) : ℝ :=
  if Even m then ((k : ℝ) + (Real.goldenRatio ^ m)⁻¹) / (Nat.fib m : ℝ)
  else ((k : ℝ) + 1) / (Nat.fib m : ℝ)

/-- Definitional unfolding of `sliceRight`. -/
theorem sliceRight_def (m k : ℕ) :
    sliceRight m k =
      if Even m then ((k : ℝ) + (Real.goldenRatio ^ m)⁻¹) / (Nat.fib m : ℝ)
      else ((k : ℝ) + 1) / (Nat.fib m : ℝ) :=
  rfl

/-- The truncated slice-counting function $A_M(x) = \#\{1 \le m \le M \mid x \in S_m\}$. -/
noncomputable def truncSliceCount (M : ℕ) (x : ℝ) : ℕ :=
  {m : ℕ | 1 ≤ m ∧ m ≤ M ∧ x ∈ densitySlice m}.ncard

/-- Definitional unfolding of `truncSliceCount`. -/
theorem truncSliceCount_def (M : ℕ) (x : ℝ) :
    truncSliceCount M x = {m : ℕ | 1 ≤ m ∧ m ≤ M ∧ x ∈ densitySlice m}.ncard :=
  rfl

/-- The total slice-counting function
$A(x) = \#\{m \ge 1 \mid x \in S_m\} \in \mathbb{N}_\infty$. -/
noncomputable def sliceCount (x : ℝ) : ℕ∞ :=
  {m : ℕ | 1 ≤ m ∧ x ∈ densitySlice m}.encard

/-- Definitional unfolding of `sliceCount`. -/
theorem sliceCount_def (x : ℝ) :
    sliceCount x = {m : ℕ | 1 ≤ m ∧ x ∈ densitySlice m}.encard :=
  rfl

/-- The limiting natural density $d_v = \lambda(\{x \in [0, 1) \mid A(x) = v\})$. -/
noncomputable def occDensity (v : ℕ) : ℝ :=
  MeasureTheory.volume.real {x : ℝ | 0 ≤ x ∧ x < 1 ∧ sliceCount x = (v : ℕ∞)}

/-- Definitional unfolding of `occDensity`. -/
theorem occDensity_def (v : ℕ) :
    occDensity v =
      MeasureTheory.volume.real {x : ℝ | 0 ≤ x ∧ x < 1 ∧ sliceCount x = (v : ℕ∞)} :=
  rfl

/-- Every `occDensity v` is nonnegative. -/
theorem occDensity_nonneg (v : ℕ) : 0 ≤ occDensity v :=
  MeasureTheory.measureReal_nonneg

end SliceDefinitions

/-! ### Interval decomposition and Lebesgue measure of $S_m$ -/

section SliceGeometry

private lemma sliceEndpoints_bounds {m k : ℕ} (hm : 1 ≤ m) (hk : k < Nat.fib m) :
    0 ≤ sliceLeft m k ∧ sliceLeft m k < sliceRight m k ∧ sliceRight m k ≤ 1 ∧
      sliceRight m k - sliceLeft m k = (Real.goldenRatio ^ m)⁻¹ / (Nat.fib m : ℝ) := by
  have hF_pos : (0 : ℝ) < (Nat.fib m : ℝ) := by exact_mod_cast Nat.fib_pos.mpr hm
  have hφ_gt : 1 < Real.goldenRatio ^ m := one_lt_goldenRatio_pow hm
  have hinv_pos : 0 < (Real.goldenRatio ^ m)⁻¹ := inv_pos.mpr (zero_lt_one.trans hφ_gt)
  have hinv_lt1 : (Real.goldenRatio ^ m)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hφ_gt
  have hk1_le : (k : ℝ) + 1 ≤ (Nat.fib m : ℝ) := by exact_mod_cast hk
  dsimp only [sliceLeft, sliceRight]
  split_ifs
  · refine ⟨by positivity, ?_, ?_, ?_⟩
    · exact div_lt_div_of_pos_right (by linarith) hF_pos
    · exact (div_le_one hF_pos).mpr (by linarith)
    · rw [← sub_div]
      ring
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact div_nonneg (by linarith) hF_pos.le
    · exact div_lt_div_of_pos_right (by linarith) hF_pos
    · exact (div_le_one hF_pos).mpr hk1_le
    · rw [← sub_div]
      ring

private lemma sliceEndpoints_mono {m k₁ k₂ : ℕ} (hm : 1 ≤ m) (hk : k₁ < k₂) :
    sliceRight m k₁ ≤ sliceLeft m k₂ := by
  have hF_pos : (0 : ℝ) < (Nat.fib m : ℝ) := by exact_mod_cast Nat.fib_pos.mpr hm
  have hφ_gt : 1 < Real.goldenRatio ^ m := one_lt_goldenRatio_pow hm
  have hinv_lt1 : (Real.goldenRatio ^ m)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hφ_gt
  have hk1_le : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hk
  dsimp only [sliceRight, sliceLeft]
  split_ifs
  · exact div_le_div_of_nonneg_right (by linarith) hF_pos.le
  · exact div_le_div_of_nonneg_right (by linarith) hF_pos.le

/-- Decomposition of $S_m$ ($m \ge 1$) into $F_m$ pairwise disjoint open intervals in $[0, 1)$. -/
theorem densitySlice_eq_biUnion {m : ℕ} (hm : 1 ≤ m) :
    densitySlice m =
      ⋃ k ∈ Finset.range (Nat.fib m), Set.Ioo (sliceLeft m k) (sliceRight m k) := by
  have hF_pos : (0 : ℝ) < (Nat.fib m : ℝ) := by exact_mod_cast Nat.fib_pos.mpr hm
  have hφ_gt : 1 < Real.goldenRatio ^ m := one_lt_goldenRatio_pow hm
  have hinv_pos : 0 < (Real.goldenRatio ^ m)⁻¹ := inv_pos.mpr (zero_lt_one.trans hφ_gt)
  have hinv_lt1 : (Real.goldenRatio ^ m)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hφ_gt
  ext x
  simp only [mem_densitySlice_iff, Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_Ioo]
  rcases Nat.even_or_odd m with hev | hodd
  · have hsign : (-1 : ℝ) ^ (m + 1) = -1 := (hev.add_one).neg_one_pow
    rw [hsign]
    constructor
    · rintro ⟨hx0, hx1, hfr⟩
      have hx_pos : 0 < x := by
        rcases eq_or_lt_of_le hx0 with rfl | hpos
        · simp at hfr
          linarith
        · exact hpos
      set z : ℤ := ⌊-1 * (Nat.fib m : ℝ) * x⌋
      have hz_le : (z : ℝ) ≤ -1 * (Nat.fib m : ℝ) * x := Int.floor_le _
      have hz_gt : -1 * (Nat.fib m : ℝ) * x - 1 < (z : ℝ) := Int.sub_one_lt_floor _
      have hneg_lt0 : -1 * (Nat.fib m : ℝ) * x < 0 := by nlinarith
      have hneg_gt : -(Nat.fib m : ℝ) < -1 * (Nat.fib m : ℝ) * x := by nlinarith
      have hz_lt0 : z < 0 := by
        have : (z : ℝ) < 0 := lt_of_le_of_lt hz_le hneg_lt0
        exact_mod_cast this
      have hz_ge : -((Nat.fib m : ℕ) : ℤ) ≤ z := by
        have : -((Nat.fib m : ℕ) : ℝ) < (z : ℝ) + 1 := by
          linarith
        have hlt_int : -((Nat.fib m : ℕ) : ℤ) < z + 1 := by exact_mod_cast this
        omega
      set k : ℕ := (-z - 1).toNat
      have hk_eq : z = -((k : ℤ) + 1) := by
        have : 0 ≤ -z - 1 := by omega
        omega
      have hk_lt : k < Nat.fib m := by omega
      refine ⟨k, hk_lt, ?_⟩
      dsimp only [sliceLeft, sliceRight]
      simp only [hev, ↓reduceIte, div_lt_iff₀ hF_pos, lt_div_iff₀ hF_pos]
      have hfr_eq : Int.fract (-1 * (Nat.fib m : ℝ) * x) =
          (k : ℝ) + 1 - x * (Nat.fib m : ℝ) := by
        rw [← Int.self_sub_floor]
        change -1 * (Nat.fib m : ℝ) * x - (z : ℝ) = (k : ℝ) + 1 - x * (Nat.fib m : ℝ)
        rw [hk_eq]
        push_cast
        ring
      rw [hfr_eq] at hfr
      have hz_gt' : -1 * (Nat.fib m : ℝ) * x - 1 < -((k : ℝ) + 1) := by
        have : ((z : ℤ) : ℝ) = -((k : ℝ) + 1) := by rw [hk_eq]; push_cast; ring
        linarith
      constructor <;> linarith
    · rintro ⟨k, hk, hlo, hhi⟩
      have hb := sliceEndpoints_bounds hm hk
      refine ⟨hb.1.trans hlo.le, hhi.trans_le hb.2.2.1, ?_⟩
      dsimp only [sliceLeft, sliceRight] at hlo hhi
      simp only [hev, ↓reduceIte, div_lt_iff₀ hF_pos, lt_div_iff₀ hF_pos] at hlo hhi
      have hfl : ⌊-1 * (Nat.fib m : ℝ) * x⌋ = -((k : ℤ) + 1) := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      rw [← Int.self_sub_floor, hfl]
      push_cast
      linarith
  · have hsign : (-1 : ℝ) ^ (m + 1) = 1 := (hodd.add_odd odd_one).neg_one_pow
    have hnot_ev : ¬ Even m := Nat.not_even_iff_odd.mpr hodd
    rw [hsign]
    constructor
    · rintro ⟨hx0, hx1, hfr⟩
      set z : ℤ := ⌊1 * (Nat.fib m : ℝ) * x⌋
      have hz_le : (z : ℝ) ≤ 1 * (Nat.fib m : ℝ) * x := Int.floor_le _
      have hz_gt : 1 * (Nat.fib m : ℝ) * x - 1 < (z : ℝ) := Int.sub_one_lt_floor _
      have hz0 : 0 ≤ z := by
        have : (0 : ℝ) ≤ 1 * (Nat.fib m : ℝ) * x := by positivity
        exact Int.floor_nonneg.mpr this
      set k : ℕ := z.toNat
      have hk_eq : (k : ℤ) = z := Int.toNat_of_nonneg hz0
      have hk_lt : k < Nat.fib m := by
        have hltR : (k : ℝ) < (Nat.fib m : ℝ) := by
          have : (z : ℝ) < (Nat.fib m : ℝ) := by nlinarith
          have hkR : (k : ℝ) = (z : ℝ) := by exact_mod_cast hk_eq
          linarith
        exact_mod_cast hltR
      refine ⟨k, hk_lt, ?_⟩
      dsimp only [sliceLeft, sliceRight]
      simp only [hnot_ev, ↓reduceIte, div_lt_iff₀ hF_pos, lt_div_iff₀ hF_pos]
      have hkR : (k : ℝ) = (z : ℝ) := by exact_mod_cast hk_eq
      have hfr_eq : Int.fract (1 * (Nat.fib m : ℝ) * x) =
          x * (Nat.fib m : ℝ) - (k : ℝ) := by
        rw [← Int.self_sub_floor]
        change 1 * (Nat.fib m : ℝ) * x - (z : ℝ) = x * (Nat.fib m : ℝ) - (k : ℝ)
        rw [← hkR]
        ring
      rw [hfr_eq] at hfr
      constructor <;> linarith
    · rintro ⟨k, hk, hlo, hhi⟩
      have hb := sliceEndpoints_bounds hm hk
      refine ⟨hb.1.trans hlo.le, hhi.trans_le hb.2.2.1, ?_⟩
      dsimp only [sliceLeft, sliceRight] at hlo hhi
      simp only [hnot_ev, ↓reduceIte, div_lt_iff₀ hF_pos, lt_div_iff₀ hF_pos] at hlo hhi
      have hfl : ⌊1 * (Nat.fib m : ℝ) * x⌋ = (k : ℤ) := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      rw [← Int.self_sub_floor, hfl]
      push_cast
      linarith

/-- For every $m \ge 1$, `densitySlice m` is Lebesgue measurable. -/
theorem measurableSet_densitySlice {m : ℕ} (hm : 1 ≤ m) :
    MeasurableSet (densitySlice m) := by
  rw [densitySlice_eq_biUnion hm]
  exact Finset.measurableSet_biUnion _ (fun _ _ ↦ measurableSet_Ioo)

/-- For every $m \ge 1$, the Lebesgue measure of $S_m$ is $\varphi^{-m}$. -/
theorem volume_real_densitySlice {m : ℕ} (hm : 1 ≤ m) :
    MeasureTheory.volume.real (densitySlice m) = (Real.goldenRatio ^ m)⁻¹ := by
  have hF_pos : (0 : ℝ) < (Nat.fib m : ℝ) := by exact_mod_cast Nat.fib_pos.mpr hm
  rw [densitySlice_eq_biUnion hm, MeasureTheory.measureReal_biUnion_finset
    (h := fun _ _ ↦ by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)]
  · have hterm : ∀ k ∈ Finset.range (Nat.fib m),
        MeasureTheory.volume.real (Set.Ioo (sliceLeft m k) (sliceRight m k)) =
          (Real.goldenRatio ^ m)⁻¹ / (Nat.fib m : ℝ) := by
      intro k hk
      have hb := sliceEndpoints_bounds hm (Finset.mem_range.mp hk)
      rw [MeasureTheory.measureReal_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith), hb.2.2.2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_div_cancel₀ _ hF_pos.ne']
  · intro k₁ _ k₂ _ hne
    change Disjoint (Set.Ioo (sliceLeft m k₁) (sliceRight m k₁))
      (Set.Ioo (sliceLeft m k₂) (sliceRight m k₂))
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle := sliceEndpoints_mono hm hlt
      linarith [hx₁.2, hx₂.1]
    · have hle := sliceEndpoints_mono hm hgt
      linarith [hx₁.1, hx₂.2]
  · intro _ _
    exact measurableSet_Ioo

/-- In `ℝ≥0∞`, `MeasureTheory.volume (densitySlice m) = ENNReal.ofReal ((Real.goldenRatio ^ m)⁻¹)`
for every $m \ge 1$. -/
theorem volume_densitySlice {m : ℕ} (hm : 1 ≤ m) :
    MeasureTheory.volume (densitySlice m) = ENNReal.ofReal ((Real.goldenRatio ^ m)⁻¹) := by
  have hfin : MeasureTheory.volume (densitySlice m) ≠ ⊤ := by
    have hle : MeasureTheory.volume (densitySlice m) ≤
        MeasureTheory.volume (Set.Ico (0 : ℝ) 1) :=
      MeasureTheory.measure_mono (densitySlice_subset_Ico m)
    rw [Real.volume_Ico, sub_zero, ENNReal.ofReal_one] at hle
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  rw [← MeasureTheory.ofReal_measureReal hfin, volume_real_densitySlice hm]

private lemma fract_intCast_mul_fract (c : ℤ) (y : ℝ) :
    Int.fract ((c : ℝ) * Int.fract y) = Int.fract ((c : ℝ) * y) := by
  have hy : (c : ℝ) * y = (c : ℝ) * Int.fract y + ((c * ⌊y⌋ : ℤ) : ℝ) := by
    have h := (Int.fract_add_floor y).symm
    calc (c : ℝ) * y
        = (c : ℝ) * (Int.fract y + (⌊y⌋ : ℝ)) := by nth_rw 1 [h]
      _ = (c : ℝ) * Int.fract y + ((c * ⌊y⌋ : ℤ) : ℝ) := by push_cast; ring
  rw [hy, Int.fract_add_intCast]

/-- Periodicity of $S_m$ ($m \ge 1$) modulo $1$ under translation by $1 / F_m$:
$\{x + 1 / F_m\} \in S_m \iff \{x\} \in S_m$. -/
theorem fract_add_one_div_fib_mem_densitySlice_iff {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    Int.fract (x + 1 / (Nat.fib m : ℝ)) ∈ densitySlice m ↔ Int.fract x ∈ densitySlice m := by
  have hF_ne : (Nat.fib m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.fib_pos.mpr hm).ne'
  simp only [mem_densitySlice_iff, Int.fract_nonneg, Int.fract_lt_one, true_and]
  set c : ℤ := (-1 : ℤ) ^ (m + 1) * (Nat.fib m : ℤ)
  have hc : (c : ℝ) = (-1 : ℝ) ^ (m + 1) * (Nat.fib m : ℝ) := by
    dsimp only [c]
    push_cast
    rfl
  have hshift : (c : ℝ) * (x + 1 / (Nat.fib m : ℝ)) =
      (c : ℝ) * x + (((-1 : ℤ) ^ (m + 1) : ℤ) : ℝ) := by
    rw [hc]
    push_cast
    field_simp [hF_ne]
  rw [← hc, fract_intCast_mul_fract, fract_intCast_mul_fract, hshift, Int.fract_add_intCast]

end SliceGeometry

/-! ### Bridge from row membership $N \in R_m$ to $\{N\varphi\} \in S_m$ -/

section ArithmeticBridge

/-- Fractional-part reduction of $N\varphi^{-m}$: for every $m, N \in \mathbb{N}$,
$\{N\varphi^{-m}\} = \{(-1)^{m+1} F_m \{N\varphi\}\}$. -/
theorem fract_mul_goldenRatio_inv_pow (m N : ℕ) :
    Int.fract ((N : ℝ) * (Real.goldenRatio ^ m)⁻¹) =
      Int.fract ((-1 : ℝ) ^ (m + 1) * (Nat.fib m : ℝ) *
        Int.fract ((N : ℝ) * Real.goldenRatio)) := by
  have hinv := goldenRatio_inv_pow_eq_fib m
  set q : ℤ := ⌊(N : ℝ) * Real.goldenRatio⌋
  have hNφ : (N : ℝ) * Real.goldenRatio = Int.fract ((N : ℝ) * Real.goldenRatio) + (q : ℝ) :=
    (Int.fract_add_floor _).symm
  have hsign1 : (-1 : ℝ) ^ (m + 1) = (((-1 : ℤ) ^ (m + 1) : ℤ) : ℝ) := by push_cast; rfl
  have hsign0 : (-1 : ℝ) ^ m = (((-1 : ℤ) ^ m : ℤ) : ℝ) := by push_cast; rfl
  set z : ℤ := ((-1 : ℤ) ^ (m + 1)) * (Nat.fib m : ℤ) * q +
    ((-1 : ℤ) ^ m) * (N : ℤ) * (Nat.fib (m + 1) : ℤ)
  have hid : (N : ℝ) * (Real.goldenRatio ^ m)⁻¹ =
      (-1 : ℝ) ^ (m + 1) * (Nat.fib m : ℝ) * Int.fract ((N : ℝ) * Real.goldenRatio) + (z : ℝ) := by
    have hpow_neg : (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ m) := by
      rw [pow_succ]
      ring
    calc (N : ℝ) * (Real.goldenRatio ^ m)⁻¹
        = (N : ℝ) * ((-1 : ℝ) ^ m * ((Nat.fib (m + 1) : ℝ) -
            (Nat.fib m : ℝ) * Real.goldenRatio)) := by rw [hinv]
      _ = -((-1 : ℝ) ^ m) * (Nat.fib m : ℝ) * ((N : ℝ) * Real.goldenRatio) +
            (-1 : ℝ) ^ m * (N : ℝ) * (Nat.fib (m + 1) : ℝ) := by ring
      _ = (-1 : ℝ) ^ (m + 1) * (Nat.fib m : ℝ) *
            (Int.fract ((N : ℝ) * Real.goldenRatio) + (q : ℝ)) +
            (-1 : ℝ) ^ m * (N : ℝ) * (Nat.fib (m + 1) : ℝ) := by
          rw [← hpow_neg]
          nth_rw 1 [hNφ]
      _ = (-1 : ℝ) ^ (m + 1) * (Nat.fib m : ℝ) * Int.fract ((N : ℝ) * Real.goldenRatio) +
            (z : ℝ) := by
          dsimp only [z]
          rw [hsign1, hsign0]
          push_cast
          ring
  rw [hid, Int.fract_add_intCast]

/-- Row membership bridge: for $m \ge 1$ and $N \in \mathbb{N}$,
$N \in R_m \iff \{N\varphi\} \in S_m$. -/
theorem mem_row_iff_fract_mem_densitySlice {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    N ∈ row m ↔ Int.fract ((N : ℝ) * Real.goldenRatio) ∈ densitySlice m := by
  rw [mem_row_iff_fract hm, mem_densitySlice_iff, fract_mul_goldenRatio_inv_pow]
  simp only [Int.fract_nonneg, Int.fract_lt_one, true_and]

/-- Equality of occurrence count and total slice count at $x_N = \{N\varphi\}$:
$A(\{N\varphi\}) = a(N)$ for every $N \in \mathbb{N}$. -/
theorem sliceCount_fract_mul_goldenRatio (N : ℕ) :
    sliceCount (Int.fract ((N : ℝ) * Real.goldenRatio)) = (occCount N : ℕ∞) := by
  have hset : {m : ℕ | 1 ≤ m ∧ Int.fract ((N : ℝ) * Real.goldenRatio) ∈ densitySlice m} =
      rowSet N := by
    ext m
    simp only [Set.mem_ofPred_eq, mem_rowSet_iff]
    exact and_congr_right (fun hm ↦ (mem_row_iff_fract_mem_densitySlice hm N).symm)
  rw [sliceCount_def, hset, (finite_rowSet N).encard_eq_coe_toFinset_card,
    occCount_eq_toFinset_card]

/-- Equivalence between `occCount N = v` and `sliceCount (Int.fract (N * φ)) = v`. -/
theorem occCount_eq_iff_sliceCount_fract_eq (N v : ℕ) :
    occCount N = v ↔ sliceCount (Int.fract ((N : ℝ) * Real.goldenRatio)) = (v : ℕ∞) := by
  rw [sliceCount_fract_mul_goldenRatio, Nat.cast_inj]

end ArithmeticBridge

/-! ### Weyl equidistribution for truncated slice counts $A_M$ -/

section WeylTruncated

private noncomputable def truncEndpoints (M : ℕ) : Finset ℝ :=
  {0, 1} ∪ (Finset.Icc 1 M).biUnion (fun m ↦
    (Finset.range (Nat.fib m)).biUnion (fun k ↦ {sliceLeft m k, sliceRight m k}))

private lemma zero_mem_truncEndpoints (M : ℕ) : (0 : ℝ) ∈ truncEndpoints M := by
  simp [truncEndpoints]

private lemma one_mem_truncEndpoints (M : ℕ) : (1 : ℝ) ∈ truncEndpoints M := by
  simp [truncEndpoints]

private lemma sliceLeft_mem_truncEndpoints {M m k : ℕ} (hm : m ∈ Finset.Icc 1 M)
    (hk : k ∈ Finset.range (Nat.fib m)) : sliceLeft m k ∈ truncEndpoints M := by
  unfold truncEndpoints
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨m, hm,
    Finset.mem_biUnion.mpr ⟨k, hk, by simp⟩⟩)

private lemma sliceRight_mem_truncEndpoints {M m k : ℕ} (hm : m ∈ Finset.Icc 1 M)
    (hk : k ∈ Finset.range (Nat.fib m)) : sliceRight m k ∈ truncEndpoints M := by
  unfold truncEndpoints
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨m, hm,
    Finset.mem_biUnion.mpr ⟨k, hk, by simp⟩⟩)

private lemma mem_truncEndpoints_bounds {M : ℕ} {y : ℝ} (hy : y ∈ truncEndpoints M) :
    0 ≤ y ∧ y ≤ 1 := by
  unfold truncEndpoints at hy
  rcases Finset.mem_union.mp hy with h01 | hbi
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h01
    rcases h01 with rfl | rfl <;> norm_num
  · obtain ⟨m, hm, hbi2⟩ := Finset.mem_biUnion.mp hbi
    obtain ⟨k, hk, hpair⟩ := Finset.mem_biUnion.mp hbi2
    have hb := sliceEndpoints_bounds (Finset.mem_Icc.mp hm).1 (Finset.mem_range.mp hk)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpair
    rcases hpair with rfl | rfl
    · exact ⟨hb.1, hb.2.1.le.trans hb.2.2.1⟩
    · exact ⟨hb.1.trans hb.2.1.le, hb.2.2.1⟩

private lemma two_le_card_truncEndpoints (M : ℕ) : 2 ≤ (truncEndpoints M).card := by
  have h1 : 1 < (truncEndpoints M).card :=
    Finset.one_lt_card.mpr ⟨0, zero_mem_truncEndpoints M, 1, one_mem_truncEndpoints M, zero_ne_one⟩
  omega

private lemma truncSliceCount_const_on_open_cell {M : ℕ} {a b x y : ℝ}
    (hno_pt : ∀ z ∈ truncEndpoints M, z ≤ a ∨ b ≤ z)
    (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) :
    truncSliceCount M x = truncSliceCount M y := by
  rw [truncSliceCount_def, truncSliceCount_def]
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right (fun hm1 ↦ and_congr_right (fun hmM ↦ ?_))
  have hm : m ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hm1, hmM⟩
  rw [densitySlice_eq_biUnion hm1]
  simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_Ioo]
  refine exists_congr (fun k ↦ and_congr_right (fun hk ↦ ?_))
  have hk_range : k ∈ Finset.range (Nat.fib m) := Finset.mem_range.mpr hk
  have hu := hno_pt (sliceLeft m k) (sliceLeft_mem_truncEndpoints hm hk_range)
  have hw := hno_pt (sliceRight m k) (sliceRight_mem_truncEndpoints hm hk_range)
  constructor
  · rintro ⟨hx_lo, hx_hi⟩
    have hu_le : sliceLeft m k ≤ a := by
      rcases hu with h1 | h2
      · exact h1
      · linarith [hx.2]
    have hw_ge : b ≤ sliceRight m k := by
      rcases hw with h1 | h2
      · linarith [hx.1]
      · exact h2
    exact ⟨hu_le.trans_lt hy.1, hy.2.trans_le hw_ge⟩
  · rintro ⟨hy_lo, hy_hi⟩
    have hu_le : sliceLeft m k ≤ a := by
      rcases hu with h1 | h2
      · exact h1
      · linarith [hy.2]
    have hw_ge : b ≤ sliceRight m k := by
      rcases hw with h1 | h2
      · linarith [hy.1]
      · exact h2
    exact ⟨hu_le.trans_lt hx.1, hx.2.trans_le hw_ge⟩

private lemma fract_mul_goldenRatio_injective :
    Function.Injective (fun N : ℕ ↦ Int.fract ((N : ℝ) * Real.goldenRatio)) := by
  intro N₁ N₂ hEq
  by_contra hne
  have hsub : ((N₁ : ℝ) - (N₂ : ℝ)) * Real.goldenRatio =
      ((⌊(N₁ : ℝ) * Real.goldenRatio⌋ - ⌊(N₂ : ℝ) * Real.goldenRatio⌋ : ℤ) : ℝ) := by
    have h1 := Int.fract_add_floor ((N₁ : ℝ) * Real.goldenRatio)
    have h2 := Int.fract_add_floor ((N₂ : ℝ) * Real.goldenRatio)
    push_cast
    linarith
  have hdiff_ne : ((N₁ : ℤ) - (N₂ : ℤ)) ≠ 0 := by omega
  have hdiffR_ne : ((N₁ : ℝ) - (N₂ : ℝ)) ≠ 0 := by
    have : (((N₁ : ℤ) - (N₂ : ℤ) : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hdiff_ne
    push_cast at this
    exact this
  let q : ℚ := ((⌊(N₁ : ℝ) * Real.goldenRatio⌋ - ⌊(N₂ : ℝ) * Real.goldenRatio⌋ : ℤ) : ℚ) /
    (((N₁ : ℤ) - (N₂ : ℤ) : ℤ) : ℚ)
  have hrat : (q : ℝ) = Real.goldenRatio := by
    dsimp only [q]
    push_cast
    rw [div_eq_iff hdiffR_ne]
    push_cast at hsub
    linarith
  exact Real.goldenRatio_irrational ⟨q, hrat⟩

private lemma finite_fract_mul_goldenRatio_mem_finset (E : Finset ℝ) :
    {N : ℕ | Int.fract ((N : ℝ) * Real.goldenRatio) ∈ (E : Set ℝ)}.Finite :=
  E.finite_toSet.preimage fract_mul_goldenRatio_injective.injOn

/-- Weyl equidistribution for the finite-union approximants: for every $M \ge 0$ and $v \ge 0$,
the set $\{N \ge 1 \mid A_M(\{N\varphi\}) = v\}$ has asymptotic natural density equal to
$\lambda(\{x \in [0, 1) \mid A_M(x) = v\})$. -/
theorem hasAsymptoticDensity_truncSliceCount_eq (M v : ℕ) :
    ProbabilityTheory.HasAsymptoticDensity
      {N : ℕ | 1 ≤ N ∧ truncSliceCount M (Int.fract ((N : ℝ) * Real.goldenRatio)) = v}
      (MeasureTheory.volume.real {x : ℝ | 0 ≤ x ∧ x < 1 ∧ truncSliceCount M x = v}) := by
  let E : Finset ℝ := truncEndpoints M
  have hE_card : 2 ≤ E.card := two_le_card_truncEndpoints M
  let r : ℕ := E.card - 1
  have hr_add : r + 1 = E.card := by omega
  let p : Fin E.card ↪o ℝ := E.orderEmbOfFin rfl
  let pt : ℕ → ℝ := fun j ↦ if hj : j < E.card then p ⟨j, hj⟩ else 1
  have hpt_mem : ∀ j < E.card, pt j ∈ E := by
    intro j hj
    dsimp only [pt]
    simp only [hj, ↓reduceDIte]
    exact Finset.orderEmbOfFin_mem E rfl ⟨j, hj⟩
  have hpt_strictMono : ∀ i j, i < j → j < E.card → pt i < pt j := by
    intro i j hij hj
    dsimp only [pt]
    simp only [hij.trans hj, hj, ↓reduceDIte]
    exact p.strictMono hij
  have hpt_zero : pt 0 = 0 := by
    have h0_mem : (0 : ℝ) ∈ Set.range p := by
      rw [Finset.range_orderEmbOfFin]
      exact zero_mem_truncEndpoints M
    obtain ⟨i₀, hi₀⟩ := h0_mem
    have h0_le : 0 ≤ pt 0 := (mem_truncEndpoints_bounds (hpt_mem 0 (by omega))).1
    have hpt0_le : pt 0 ≤ p i₀ := by
      dsimp only [pt]
      simp only [show 0 < E.card by omega, ↓reduceDIte]
      exact p.monotone (Nat.zero_le _)
    linarith
  have hpt_r : pt r = 1 := by
    have h1_mem : (1 : ℝ) ∈ Set.range p := by
      rw [Finset.range_orderEmbOfFin]
      exact one_mem_truncEndpoints M
    obtain ⟨i₁, hi₁⟩ := h1_mem
    have hle1 : pt r ≤ 1 := (mem_truncEndpoints_bounds (hpt_mem r (by omega))).2
    have h1_le : p i₁ ≤ pt r := by
      dsimp only [pt]
      simp only [show r < E.card by omega, ↓reduceDIte]
      exact p.monotone (by omega : i₁.1 ≤ r)
    linarith
  have hno_pt : ∀ j < r, ∀ z ∈ E, z ≤ pt j ∨ pt (j + 1) ≤ z := by
    intro j hj z hz
    have hz_range : z ∈ Set.range p := by
      rw [Finset.range_orderEmbOfFin]
      exact hz
    obtain ⟨i, rfl⟩ := hz_range
    rcases le_or_gt i.1 j with hij | hij
    · left
      dsimp only [pt]
      simp only [show j < E.card by omega, ↓reduceDIte]
      exact p.monotone hij
    · right
      dsimp only [pt]
      simp only [show j + 1 < E.card by omega, ↓reduceDIte]
      exact p.monotone (by omega : j + 1 ≤ i.1)
  let mid : ℕ → ℝ := fun j ↦ (pt j + pt (j + 1)) / 2
  have hmid_mem : ∀ j < r, mid j ∈ Set.Ioo (pt j) (pt (j + 1)) := by
    intro j hj
    have hlt := hpt_strictMono j (j + 1) (by omega) (by omega)
    dsimp only [mid]
    constructor <;> linarith
  have hconst : ∀ j < r, ∀ x ∈ Set.Ioo (pt j) (pt (j + 1)),
      truncSliceCount M x = truncSliceCount M (mid j) := by
    intro j hj x hx
    exact truncSliceCount_const_on_open_cell (hno_pt j hj) hx (hmid_mem j hj)
  have hpart : ∀ x ∈ Set.Ico (0 : ℝ) 1, x ∉ (E : Set ℝ) →
      ∃! j, j ∈ Finset.range r ∧ x ∈ Set.Ioo (pt j) (pt (j + 1)) := by
    intro x hx01 hxE
    let S := (Finset.range (r + 1)).filter (fun j ↦ pt j < x)
    have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
      rw [hpt_zero]
      by_contra hle
      have hx0 : x = 0 := le_antisymm (not_lt.mp hle) hx01.1
      subst hx0
      exact hxE (Finset.mem_coe.mpr (zero_mem_truncEndpoints M))⟩
    have hS_ne : S.Nonempty := ⟨0, h0S⟩
    let j := S.max' hS_ne
    have hj_mem : j ∈ S := Finset.max'_mem S hS_ne
    have hj_lt_r1 : j < r + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
    have hptj_lt : pt j < x := (Finset.mem_filter.mp hj_mem).2
    have hj_ne_r : j ≠ r := by
      intro hjr
      rw [hjr, hpt_r] at hptj_lt
      linarith [hx01.2]
    have hj_lt_r : j < r := by omega
    have hj1_not_S : j + 1 ∉ S := fun h ↦ by
      have := Finset.le_max' S (j + 1) h
      omega
    have hx_le_j1 : x ≤ pt (j + 1) := by
      by_contra hlt
      push Not at hlt
      exact hj1_not_S (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlt⟩)
    have hx_ne_j1 : x ≠ pt (j + 1) :=
      fun h ↦ hxE (h ▸ Finset.mem_coe.mpr (hpt_mem (j + 1) (by omega)))
    refine ⟨j, ⟨Finset.mem_range.mpr hj_lt_r, hptj_lt, lt_of_le_of_ne hx_le_j1 hx_ne_j1⟩, ?_⟩
    rintro j' ⟨hj'r, hlo', hhi'⟩
    have hj'_lt : j' < r := Finset.mem_range.mp hj'r
    rcases lt_trichotomy j' j with hlt | rfl | hgt
    · have hle : pt (j' + 1) ≤ pt j := by
        rcases eq_or_lt_of_le (show j' + 1 ≤ j by omega) with heq | hlt2
        · rw [heq]
        · exact (hpt_strictMono (j' + 1) j hlt2 (by omega)).le
      linarith
    · rfl
    · have hle : pt (j + 1) ≤ pt j' := by
        rcases eq_or_lt_of_le (show j + 1 ≤ j' by omega) with heq | hlt2
        · rw [heq]
        · exact (hpt_strictMono (j + 1) j' hlt2 (by omega)).le
      linarith
  let J : Finset ℕ := (Finset.range r).filter (fun j ↦ truncSliceCount M (mid j) = v)
  let U_nat : Set ℕ := ⋃ j ∈ J,
    {N : ℕ | 1 ≤ N ∧ Int.fract ((N : ℝ) * Real.goldenRatio) ∈ Set.Ioo (pt j) (pt (j + 1))}
  let U_real : Set ℝ := ⋃ j ∈ J, Set.Ioo (pt j) (pt (j + 1))
  have hU_nat_dens :
      ProbabilityTheory.HasAsymptoticDensity U_nat (∑ j ∈ J, (pt (j + 1) - pt j)) := by
    apply ProbabilityTheory.hasAsymptoticDensity_biUnion_disjoint J
    · intro j₁ hj₁ j₂ hj₂ hne
      have hj₁_lt : j₁ < r := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1
      have hj₂_lt : j₂ < r := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1
      change Disjoint
        {N : ℕ | 1 ≤ N ∧ Int.fract ((N : ℝ) * Real.goldenRatio) ∈ Set.Ioo (pt j₁) (pt (j₁ + 1))}
        {N : ℕ | 1 ≤ N ∧ Int.fract ((N : ℝ) * Real.goldenRatio) ∈ Set.Ioo (pt j₂) (pt (j₂ + 1))}
      rw [Set.disjoint_left]
      intro N hN₁ hN₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : pt (j₁ + 1) ≤ pt j₂ := by
          rcases eq_or_lt_of_le (show j₁ + 1 ≤ j₂ by omega) with heq | hlt2
          · rw [heq]
          · exact (hpt_strictMono (j₁ + 1) j₂ hlt2 (by omega)).le
        linarith [hN₁.2.2, hN₂.2.1]
      · have hle : pt (j₂ + 1) ≤ pt j₁ := by
          rcases eq_or_lt_of_le (show j₂ + 1 ≤ j₁ by omega) with heq | hlt2
          · rw [heq]
          · exact (hpt_strictMono (j₂ + 1) j₁ hlt2 (by omega)).le
        linarith [hN₂.2.2, hN₁.2.1]
    · intro j hj
      have hj_lt : j < r := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      have h0_le : 0 ≤ pt j := (mem_truncEndpoints_bounds (hpt_mem j (by omega))).1
      have hlt_j : pt j < pt (j + 1) := hpt_strictMono j (j + 1) (by omega) (by omega)
      have h1_le : pt (j + 1) ≤ 1 := (mem_truncEndpoints_bounds (hpt_mem (j + 1) (by omega))).2
      have hweyl := (Real.isEquidistributedModOne_iff_Ioo _).mp
        ((Real.isEquidistributedModOne_nat_mul_iff Real.goldenRatio).mpr
          Real.goldenRatio_irrational)
        (pt j) (pt (j + 1)) h0_le hlt_j h1_le
      rw [ProbabilityTheory.hasAsymptoticDensity_iff_tendsto_Iic_div]
      refine hweyl.congr (fun l ↦ ?_)
      have hcard_eq : (Set.Iic l ∩
          {N : ℕ | 1 ≤ N ∧
            Int.fract ((N : ℝ) * Real.goldenRatio) ∈ Set.Ioo (pt j) (pt (j + 1))}).ncard =
          ((Finset.Icc (1 : ℕ) l).filter (fun n : ℕ ↦
            pt j < Int.fract ((n : ℝ) * Real.goldenRatio) ∧
              Int.fract ((n : ℝ) * Real.goldenRatio) < pt (j + 1))).card := by
        have hset_eq : Set.Iic l ∩
            {N : ℕ | 1 ≤ N ∧
              Int.fract ((N : ℝ) * Real.goldenRatio) ∈ Set.Ioo (pt j) (pt (j + 1))} =
            (((Finset.Icc (1 : ℕ) l).filter (fun n : ℕ ↦
              pt j < Int.fract ((n : ℝ) * Real.goldenRatio) ∧
                Int.fract ((n : ℝ) * Real.goldenRatio) < pt (j + 1))) : Set ℕ) := by
          ext N
          simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_ofPred_eq, Set.mem_Ioo,
            Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
          tauto
        rw [hset_eq, Set.ncard_coe_finset]
      rw [hcard_eq]
  have hU_real_vol : MeasureTheory.volume.real U_real = ∑ j ∈ J, (pt (j + 1) - pt j) := by
    rw [MeasureTheory.measureReal_biUnion_finset
      (h := fun _ _ ↦ by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)]
    · refine Finset.sum_congr rfl (fun j hj ↦ ?_)
      have hj_lt : j < r := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      have hlt_j : pt j < pt (j + 1) := hpt_strictMono j (j + 1) (by omega) (by omega)
      rw [MeasureTheory.measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
    · intro j₁ hj₁ j₂ hj₂ hne
      have hj₁_lt : j₁ < r := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1
      have hj₂_lt : j₂ < r := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1
      change Disjoint (Set.Ioo (pt j₁) (pt (j₁ + 1))) (Set.Ioo (pt j₂) (pt (j₂ + 1)))
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : pt (j₁ + 1) ≤ pt j₂ := by
          rcases eq_or_lt_of_le (show j₁ + 1 ≤ j₂ by omega) with heq | hlt2
          · rw [heq]
          · exact (hpt_strictMono (j₁ + 1) j₂ hlt2 (by omega)).le
        linarith [hx₁.2, hx₂.1]
      · have hle : pt (j₂ + 1) ≤ pt j₁ := by
          rcases eq_or_lt_of_le (show j₂ + 1 ≤ j₁ by omega) with heq | hlt2
          · rw [heq]
          · exact (hpt_strictMono (j₂ + 1) j₁ hlt2 (by omega)).le
        linarith [hx₂.2, hx₁.1]
    · intro _ _
      exact measurableSet_Ioo
  have hsymm_nat :
      ({N : ℕ | 1 ≤ N ∧ truncSliceCount M (Int.fract ((N : ℝ) * Real.goldenRatio)) = v} ∆
        U_nat).Finite := by
    refine (finite_fract_mul_goldenRatio_mem_finset E).subset (fun N hN ↦ ?_)
    by_contra hnotE
    simp only [Set.mem_ofPred_eq] at hnotE
    set x := Int.fract ((N : ℝ) * Real.goldenRatio)
    obtain ⟨j, ⟨hj_range, hx_Ioo⟩, _⟩ := hpart x ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ hnotE
    have hj_lt : j < r := Finset.mem_range.mp hj_range
    have hval : truncSliceCount M x = truncSliceCount M (mid j) := hconst j hj_lt x hx_Ioo
    have hiff : (1 ≤ N ∧ truncSliceCount M x = v) ↔ N ∈ U_nat := by
      simp only [U_nat, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq, J, Finset.mem_filter]
      constructor
      · rintro ⟨hN1, hxv⟩
        refine ⟨j, ⟨hj_range, hval ▸ hxv⟩, hN1, hx_Ioo⟩
      · rintro ⟨j', ⟨hj'_range, hj'v⟩, hN1, hx'_Ioo⟩
        have hj'_eq : j' = j :=
          (hpart x ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ hnotE).unique
            ⟨hj'_range, hx'_Ioo⟩ ⟨hj_range, hx_Ioo⟩
        subst hj'_eq
        exact ⟨hN1, hval.trans hj'v⟩
    rcases Set.mem_symmDiff.mp hN with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 (hiff.mp h1)
    · exact h2 (hiff.mpr h1)
  have hsymm_real :
      ({x : ℝ | 0 ≤ x ∧ x < 1 ∧ truncSliceCount M x = v} ∆ U_real) ⊆ (E : Set ℝ) := by
    intro x hx
    by_contra hnotE
    have hx_iff_in_U : x ∈ U_real → 0 ≤ x ∧ x < 1 ∧ truncSliceCount M x = v := by
      intro hxU
      simp only [U_real, Set.mem_iUnion, exists_prop, J, Finset.mem_filter] at hxU
      obtain ⟨j, ⟨hj_range, hjv⟩, hx_Ioo⟩ := hxU
      have hj_lt : j < r := Finset.mem_range.mp hj_range
      have h0_le : 0 ≤ pt j := (mem_truncEndpoints_bounds (hpt_mem j (by omega))).1
      have h1_le : pt (j + 1) ≤ 1 := (mem_truncEndpoints_bounds (hpt_mem (j + 1) (by omega))).2
      exact ⟨h0_le.trans hx_Ioo.1.le, hx_Ioo.2.trans_le h1_le, (hconst j hj_lt x hx_Ioo).trans hjv⟩
    rcases Set.mem_symmDiff.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨j, ⟨hj_range, hx_Ioo⟩, _⟩ := hpart x ⟨h1.1, h1.2.1⟩ hnotE
      have hj_lt : j < r := Finset.mem_range.mp hj_range
      have hj_mem_J : j ∈ J :=
        Finset.mem_filter.mpr ⟨hj_range, (hconst j hj_lt x hx_Ioo).symm.trans h1.2.2⟩
      exact h2 (Set.mem_biUnion hj_mem_J hx_Ioo)
    · exact h2 (hx_iff_in_U h1)
  have hvol_eq : MeasureTheory.volume.real {x : ℝ | 0 ≤ x ∧ x < 1 ∧ truncSliceCount M x = v} =
      MeasureTheory.volume.real U_real := by
    have hnull :
        MeasureTheory.volume ({x : ℝ | 0 ≤ x ∧ x < 1 ∧ truncSliceCount M x = v} ∆ U_real) = 0 :=
      MeasureTheory.measure_mono_null hsymm_real (E.finite_toSet.measure_zero _)
    have hae : ({x : ℝ | 0 ≤ x ∧ x < 1 ∧ truncSliceCount M x = v} : Set ℝ)
        =ᵐ[MeasureTheory.volume] U_real :=
      MeasureTheory.ae_eq_set.mpr
        ⟨MeasureTheory.measure_mono_null (fun _ hx ↦ Set.mem_symmDiff.mpr (Or.inl hx)) hnull,
          MeasureTheory.measure_mono_null (fun _ hx ↦ Set.mem_symmDiff.mpr (Or.inr hx)) hnull⟩
    exact MeasureTheory.measureReal_congr hae
  rw [hvol_eq, hU_real_vol]
  exact (ProbabilityTheory.hasAsymptoticDensity_congr_symmDiff hsymm_nat).mpr hU_nat_dens

end WeylTruncated

/-! ### Existence of asymptotic occurrence-count densities -/

section DensityExistence

private lemma geometric_tail_goldenRatio_inv {M : ℕ} (hM : 1 ≤ M) :
    (∑' k : ℕ, (Real.goldenRatio⁻¹) ^ (M + 1 + k)) = (Real.goldenRatio⁻¹) ^ (M - 1) := by
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hinv_pos : 0 < Real.goldenRatio⁻¹ := inv_pos.mpr hφ_pos
  have hinv_lt1 : Real.goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  have hshift : (fun k : ℕ ↦ (Real.goldenRatio⁻¹) ^ (M + 1 + k)) =
      fun k : ℕ ↦ (Real.goldenRatio⁻¹) ^ (M + 1) * (Real.goldenRatio⁻¹) ^ k := by
    ext k
    rw [pow_add]
  rw [hshift, tsum_mul_left, tsum_geometric_of_lt_one hinv_pos.le hinv_lt1]
  have hsub : 1 - Real.goldenRatio⁻¹ = (Real.goldenRatio ^ 2)⁻¹ := by
    linarith [inv_goldenRatio_add_inv_sq]
  have hexp : M + 1 = (M - 1) + 2 := by omega
  have h2 : Real.goldenRatio⁻¹ ^ 2 * Real.goldenRatio ^ 2 = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hφ_pos.ne')]
  rw [hsub, inv_inv, hexp, pow_add, mul_assoc, h2, mul_one]

private lemma truncSliceCount_eq_filter_card (M : ℕ) (x : ℝ)
    [DecidablePred (fun m ↦ x ∈ densitySlice m)] :
    truncSliceCount M x = ((Finset.Icc 1 M).filter (fun m ↦ x ∈ densitySlice m)).card := by
  rw [truncSliceCount_def, ← Set.ncard_coe_finset]
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
  tauto

private lemma measurableSet_sliceCount_eq (v : ℕ) :
    MeasurableSet {x : ℝ | 0 ≤ x ∧ x < 1 ∧ sliceCount x = (v : ℕ∞)} := by
  classical
  have hset : {x : ℝ | 0 ≤ x ∧ x < 1 ∧ sliceCount x = (v : ℕ∞)} =
      Set.Ico (0 : ℝ) 1 ∩ ⋃ M₀ : ℕ, ⋂ M ≥ M₀, {x : ℝ | truncSliceCount M x = v} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ico, Set.mem_iUnion, Set.mem_iInter]
    refine ⟨fun ⟨hx0, hx1, hsc⟩ ↦ ⟨⟨hx0, hx1⟩, ?_⟩,
      fun ⟨⟨hx0, hx1⟩, hex⟩ ↦ ⟨hx0, hx1, ?_⟩⟩
    · set S := {m : ℕ | 1 ≤ m ∧ x ∈ densitySlice m}
      have hS_fin : S.Finite :=
        Set.encard_ne_top_iff.mp
          (by rw [← sliceCount_def, hsc]; exact ENat.natCast_ne_top v)
      rw [sliceCount_def, hS_fin.encard_eq_coe_toFinset_card] at hsc
      have hS_card : hS_fin.toFinset.card = v := by exact_mod_cast hsc
      refine ⟨hS_fin.toFinset.sup id, fun M hM ↦ ?_⟩
      have hfilter_eq : (Finset.Icc 1 M).filter (fun m ↦ x ∈ densitySlice m) = hS_fin.toFinset := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_Icc, Set.Finite.mem_toFinset, S, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨hm1, _⟩, hxm⟩
          exact ⟨hm1, hxm⟩
        · rintro ⟨hm1, hxm⟩
          have hm_mem : m ∈ hS_fin.toFinset := hS_fin.mem_toFinset.mpr ⟨hm1, hxm⟩
          have hm_le : m ≤ hS_fin.toFinset.sup id := Finset.le_sup (f := id) hm_mem
          exact ⟨⟨hm1, hm_le.trans hM⟩, hxm⟩
      rw [truncSliceCount_eq_filter_card, hfilter_eq, hS_card]
    · obtain ⟨M₀, hM₀⟩ := hex
      set S := {m : ℕ | 1 ≤ m ∧ x ∈ densitySlice m}
      have hS_sub : S ⊆ ((Finset.Icc 1 M₀).filter (fun m ↦ x ∈ densitySlice m) : Set ℕ) := by
        intro m ⟨hm1, hxm⟩
        by_contra hnot
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, not_and] at hnot
        have hm_gt : M₀ < m := by
          by_contra hle
          exact hnot ⟨hm1, by omega⟩ hxm
        have hM₀_eq := hM₀ M₀ le_rfl
        have hm_eq := hM₀ m hm_gt.le
        have hsub : (Finset.Icc 1 M₀).filter (fun k ↦ x ∈ densitySlice k) ⊆
            (Finset.Icc 1 m).filter (fun k ↦ x ∈ densitySlice k) := by
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
          exact ⟨⟨hk.1.1, hk.1.2.trans hm_gt.le⟩, hk.2⟩
        have heq_fin := Finset.eq_of_subset_of_card_le hsub (by
          rw [← truncSliceCount_eq_filter_card, ← truncSliceCount_eq_filter_card]
          omega)
        have hm_in : m ∈ (Finset.Icc 1 m).filter (fun k ↦ x ∈ densitySlice k) :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, le_rfl⟩, hxm⟩
        rw [← heq_fin] at hm_in
        exact hnot (Finset.mem_Icc.mp (Finset.mem_filter.mp hm_in).1) hxm
      have hS_eq : S = ((Finset.Icc 1 M₀).filter (fun m ↦ x ∈ densitySlice m) : Set ℕ) := by
        refine Set.Subset.antisymm hS_sub (fun m hm ↦ ?_)
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm
        exact ⟨hm.1.1, hm.2⟩
      rw [sliceCount_def]
      change S.encard = (v : ℕ∞)
      rw [hS_eq, Set.encard_coe_eq_coe_finsetCard, ← truncSliceCount_eq_filter_card,
        hM₀ M₀ le_rfl]
  rw [hset]
  refine measurableSet_Ico.inter (MeasurableSet.iUnion (fun M₀ ↦ MeasurableSet.iInter (fun M ↦
    MeasurableSet.iInter (fun _ ↦ ?_))))
  have hsum_eq : (fun x : ℝ ↦ truncSliceCount M x) =
      fun x : ℝ ↦ ∑ m ∈ Finset.Icc 1 M, if x ∈ densitySlice m then 1 else 0 := by
    ext x
    rw [truncSliceCount_eq_filter_card, Finset.card_filter]
  refine (measurableSet_singleton v).preimage ?_
  change Measurable (fun x : ℝ ↦ truncSliceCount M x)
  rw [hsum_eq]
  refine Finset.measurable_sum _ (fun m hm ↦ ?_)
  exact Measurable.ite (measurableSet_densitySlice (Finset.mem_Icc.mp hm).1)
    measurable_const measurable_const

private lemma abs_occDensity_sub_trunc_le {M : ℕ} (hM : 1 ≤ M) (v : ℕ) :
    |occDensity v - MeasureTheory.volume.real {x : ℝ | 0 ≤ x ∧ x < 1 ∧ truncSliceCount M x = v}| ≤
      (Real.goldenRatio⁻¹) ^ (M - 1) := by
  classical
  let E : Set ℝ := {x : ℝ | 0 ≤ x ∧ x < 1 ∧ sliceCount x = (v : ℕ∞)}
  let EM : Set ℝ := {x : ℝ | 0 ≤ x ∧ x < 1 ∧ truncSliceCount M x = v}
  let Tail : Set ℝ := ⋃ k : ℕ, densitySlice (M + 1 + k)
  have hsub : E ∆ EM ⊆ Tail := by
    intro x hx
    by_contra hnotTail
    simp only [Tail, Set.mem_iUnion, not_exists] at hnotTail
    have hset_eq : {m : ℕ | 1 ≤ m ∧ x ∈ densitySlice m} =
        ((Finset.Icc 1 M).filter (fun m ↦ x ∈ densitySlice m) : Set ℕ) := by
      ext m
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨fun ⟨hm1, hxm⟩ ↦ ⟨⟨hm1, ?_⟩, hxm⟩, fun ⟨⟨hm1, _⟩, hxm⟩ ↦ ⟨hm1, hxm⟩⟩
      by_contra hgt
      have hidx : m = M + 1 + (m - (M + 1)) := by omega
      rw [hidx] at hxm
      exact hnotTail (m - (M + 1)) hxm
    have hsc_eq : sliceCount x = (truncSliceCount M x : ℕ∞) := by
      rw [sliceCount_def, hset_eq, Set.encard_coe_eq_coe_finsetCard,
        ← truncSliceCount_eq_filter_card]
    have hiff : x ∈ E ↔ x ∈ EM := by
      simp only [E, EM, Set.mem_ofPred_eq, hsc_eq, Nat.cast_inj]
    rcases Set.mem_symmDiff.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 (hiff.mp h1)
    · exact h2 (hiff.mpr h1)
  have hvol_Tail :
      MeasureTheory.volume Tail ≤ ENNReal.ofReal ((Real.goldenRatio⁻¹) ^ (M - 1)) := by
    have hinv_nonneg : ∀ k : ℕ, 0 ≤ (Real.goldenRatio⁻¹) ^ (M + 1 + k) := fun _ ↦ by positivity
    have hsumm : Summable (fun k : ℕ ↦ (Real.goldenRatio⁻¹) ^ (M + 1 + k)) := by
      have h0 : Summable (fun k : ℕ ↦ (Real.goldenRatio⁻¹) ^ (M + 1) * (Real.goldenRatio⁻¹) ^ k) :=
        (summable_geometric_of_lt_one (inv_nonneg.mpr Real.goldenRatio_pos.le)
          (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio)).mul_left _
      exact h0.congr (fun k ↦ (pow_add _ _ _).symm)
    calc MeasureTheory.volume Tail
        ≤ ∑' k : ℕ, MeasureTheory.volume (densitySlice (M + 1 + k)) :=
          MeasureTheory.measure_iUnion_le _
      _ = ∑' k : ℕ, ENNReal.ofReal ((Real.goldenRatio⁻¹) ^ (M + 1 + k)) := by
          refine tsum_congr (fun k ↦ ?_)
          rw [volume_densitySlice (by omega), inv_pow]
      _ = ENNReal.ofReal (∑' k : ℕ, (Real.goldenRatio⁻¹) ^ (M + 1 + k)) :=
          (ENNReal.ofReal_tsum_of_nonneg hinv_nonneg hsumm).symm
      _ = ENNReal.ofReal ((Real.goldenRatio⁻¹) ^ (M - 1)) := by
          rw [geometric_tail_goldenRatio_inv hM]
  have hsymm_real : MeasureTheory.volume.real (E ∆ EM) ≤ (Real.goldenRatio⁻¹) ^ (M - 1) := by
    rw [MeasureTheory.measureReal_def]
    have hle : MeasureTheory.volume (E ∆ EM) ≤ ENNReal.ofReal ((Real.goldenRatio⁻¹) ^ (M - 1)) :=
      (MeasureTheory.measure_mono hsub).trans hvol_Tail
    calc (MeasureTheory.volume (E ∆ EM)).toReal
        ≤ (ENNReal.ofReal ((Real.goldenRatio⁻¹) ^ (M - 1))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      _ = (Real.goldenRatio⁻¹) ^ (M - 1) := ENNReal.toReal_ofReal (by positivity)
  have hE_fin : MeasureTheory.volume E ≠ ⊤ := by
    have hle : MeasureTheory.volume E ≤ MeasureTheory.volume (Set.Ico (0 : ℝ) 1) :=
      MeasureTheory.measure_mono (fun x hx ↦ ⟨hx.1, hx.2.1⟩)
    rw [Real.volume_Ico, sub_zero, ENNReal.ofReal_one] at hle
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hEM_fin : MeasureTheory.volume EM ≠ ⊤ := by
    have hle : MeasureTheory.volume EM ≤ MeasureTheory.volume (Set.Ico (0 : ℝ) 1) :=
      MeasureTheory.measure_mono (fun x hx ↦ ⟨hx.1, hx.2.1⟩)
    rw [Real.volume_Ico, sub_zero, ENNReal.ofReal_one] at hle
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have h1 : MeasureTheory.volume.real E ≤
      MeasureTheory.volume.real EM + MeasureTheory.volume.real (E \ EM) := by
    have hsub_u : E ⊆ EM ∪ (E \ EM) := fun x hx ↦ by
      by_cases h : x ∈ EM <;> simp [h, hx]
    calc MeasureTheory.volume.real E
        ≤ MeasureTheory.volume.real (EM ∪ (E \ EM)) :=
          MeasureTheory.measureReal_mono hsub_u (MeasureTheory.measure_union_ne_top hEM_fin
            (ne_top_of_le_ne_top hE_fin (MeasureTheory.measure_mono Set.sdiff_subset)))
      _ ≤ MeasureTheory.volume.real EM + MeasureTheory.volume.real (E \ EM) :=
          MeasureTheory.measureReal_union_le _ _
  have h2 : MeasureTheory.volume.real EM ≤
      MeasureTheory.volume.real E + MeasureTheory.volume.real (EM \ E) := by
    have hsub_u : EM ⊆ E ∪ (EM \ E) := fun x hx ↦ by
      by_cases h : x ∈ E <;> simp [h, hx]
    calc MeasureTheory.volume.real EM
        ≤ MeasureTheory.volume.real (E ∪ (EM \ E)) :=
          MeasureTheory.measureReal_mono hsub_u (MeasureTheory.measure_union_ne_top hE_fin
            (ne_top_of_le_ne_top hEM_fin (MeasureTheory.measure_mono Set.sdiff_subset)))
      _ ≤ MeasureTheory.volume.real E + MeasureTheory.volume.real (EM \ E) :=
          MeasureTheory.measureReal_union_le _ _
  have hdiff1 : MeasureTheory.volume.real (E \ EM) ≤ MeasureTheory.volume.real (E ∆ EM) :=
    MeasureTheory.measureReal_mono (fun _ hx ↦ Set.mem_symmDiff.mpr (Or.inl hx))
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        ((MeasureTheory.measure_mono hsub).trans hvol_Tail))
  have hdiff2 : MeasureTheory.volume.real (EM \ E) ≤ MeasureTheory.volume.real (E ∆ EM) :=
    MeasureTheory.measureReal_mono (fun _ hx ↦ Set.mem_symmDiff.mpr (Or.inr hx))
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        ((MeasureTheory.measure_mono hsub).trans hvol_Tail))
  rw [occDensity_def]
  change |MeasureTheory.volume.real E - MeasureTheory.volume.real EM| ≤ _
  rw [abs_le]
  constructor <;> linarith

private lemma prefix_symmDiff_occCount_trunc_le {M l : ℕ} (hM : 1 ≤ M) (hl : 1 ≤ l) (v : ℕ) :
    |(((Set.Iic l ∩ {N : ℕ | 1 ≤ N ∧ occCount N = v}).ncard : ℝ) / (l : ℝ)) -
      (((Set.Iic l ∩ {N : ℕ | 1 ≤ N ∧
        truncSliceCount M (Int.fract ((N : ℝ) * Real.goldenRatio)) = v}).ncard : ℝ) / (l : ℝ))| ≤
      2 * (Real.goldenRatio⁻¹) ^ (M - 1) := by
  classical
  let A : Finset ℕ := (Finset.Icc 1 l).filter (fun N ↦ occCount N = v)
  let B : Finset ℕ := (Finset.Icc 1 l).filter
    (fun N ↦ truncSliceCount M (Int.fract ((N : ℝ) * Real.goldenRatio)) = v)
  have hA_eq : Set.Iic l ∩ {N : ℕ | 1 ≤ N ∧ occCount N = v} = (A : Set ℕ) := by
    ext N
    simp only [A, Set.mem_inter_iff, Set.mem_Iic, Set.mem_ofPred_eq, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_Icc]
    tauto
  have hB_eq : Set.Iic l ∩ {N : ℕ | 1 ≤ N ∧
      truncSliceCount M (Int.fract ((N : ℝ) * Real.goldenRatio)) = v} = (B : Set ℕ) := by
    ext N
    simp only [B, Set.mem_inter_iff, Set.mem_Iic, Set.mem_ofPred_eq, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_Icc]
    tauto
  rw [hA_eq, hB_eq, Set.ncard_coe_finset, Set.ncard_coe_finset]
  let Bad : Finset ℕ := (Finset.Icc 1 l).filter
    (fun N ↦ ∃ m ∈ Finset.Ioc M (2 * l + 2), N ∈ row m)
  have hAB_sub : A \ B ⊆ Bad := by
    intro N hN
    simp only [A, B, Bad, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_Icc, Finset.mem_Ioc] at hN ⊢
    rcases hN with ⟨⟨⟨hN1, hNl⟩, hocc⟩, hnotB⟩
    refine ⟨⟨hN1, hNl⟩, ?_⟩
    by_contra hno_gt
    push Not at hno_gt
    have hrowSet_sub : rowSet N ⊆
        ((Finset.Icc 1 M).filter
          (fun m ↦ Int.fract ((N : ℝ) * Real.goldenRatio) ∈ densitySlice m) : Set ℕ) := by
      intro m hm
      have hm1 : 1 ≤ m := (mem_rowSet_iff.mp hm).1
      have hmrow : N ∈ row m := (mem_rowSet_iff.mp hm).2
      have hm_lt : m < 2 * N + 2 := lt_two_mul_add_two_of_mem_rowSet hm
      have hm_le_M : m ≤ M := by
        by_contra hgt
        exact hno_gt m ⟨by omega, by omega⟩ hmrow
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hm_le_M⟩,
        (mem_row_iff_fract_mem_densitySlice hm1 N).mp hmrow⟩)
    have hrowSet_eq : rowSet N =
        ((Finset.Icc 1 M).filter
          (fun m ↦ Int.fract ((N : ℝ) * Real.goldenRatio) ∈ densitySlice m) : Set ℕ) := by
      refine Set.Subset.antisymm hrowSet_sub (fun m hm ↦ ?_)
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm
      exact mem_rowSet_iff.mpr
        ⟨hm.1.1, (mem_row_iff_fract_mem_densitySlice hm.1.1 N).mpr hm.2⟩
    have heq_v : truncSliceCount M (Int.fract ((N : ℝ) * Real.goldenRatio)) = v := by
      rw [← hocc, occCount_def, hrowSet_eq, Set.ncard_coe_finset,
        ← truncSliceCount_eq_filter_card]
    exact hnotB ⟨⟨hN1, hNl⟩, heq_v⟩
  have hBA_sub : B \ A ⊆ Bad := by
    intro N hN
    simp only [A, B, Bad, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_Icc, Finset.mem_Ioc] at hN ⊢
    rcases hN with ⟨⟨⟨hN1, hNl⟩, htrunc⟩, hnotA⟩
    refine ⟨⟨hN1, hNl⟩, ?_⟩
    by_contra hno_gt
    push Not at hno_gt
    have hrowSet_eq : rowSet N =
        ((Finset.Icc 1 M).filter
          (fun m ↦ Int.fract ((N : ℝ) * Real.goldenRatio) ∈ densitySlice m) : Set ℕ) := by
      ext m
      simp only [mem_rowSet_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hm1, hmrow⟩
        have hm_lt : m < 2 * N + 2 :=
          lt_two_mul_add_two_of_mem_rowSet (mem_rowSet_iff.mpr ⟨hm1, hmrow⟩)
        have hm_le_M : m ≤ M := by
          by_contra hgt
          exact hno_gt m ⟨by omega, by omega⟩ hmrow
        exact ⟨⟨hm1, hm_le_M⟩, (mem_row_iff_fract_mem_densitySlice hm1 N).mp hmrow⟩
      · rintro ⟨⟨hm1, _⟩, hxm⟩
        exact ⟨hm1, (mem_row_iff_fract_mem_densitySlice hm1 N).mpr hxm⟩
    have heq_v : occCount N = v := by
      rw [occCount_def, hrowSet_eq, Set.ncard_coe_finset,
        ← truncSliceCount_eq_filter_card, htrunc]
    exact hnotA ⟨⟨hN1, hNl⟩, heq_v⟩
  have hBad_card : (Bad.card : ℝ) ≤ ((l : ℝ) + 1) * (Real.goldenRatio⁻¹) ^ (M - 1) := by
    have hBad_sub : Bad ⊆ (Finset.Ioc M (2 * l + 2)).biUnion
        (fun m ↦ (Finset.Icc 1 l).filter (fun N ↦ N ∈ row m)) := by
      intro N hN
      simp only [Bad, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Ioc] at hN ⊢
      obtain ⟨hNl, m, hm, hmrow⟩ := hN
      exact ⟨m, hm, hNl, hmrow⟩
    calc (Bad.card : ℝ)
        ≤ (((Finset.Ioc M (2 * l + 2)).biUnion
            (fun m ↦ (Finset.Icc 1 l).filter (fun N ↦ N ∈ row m))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hBad_sub
      _ ≤ ∑ m ∈ Finset.Ioc M (2 * l + 2),
            (((Finset.Icc 1 l).filter (fun N ↦ N ∈ row m)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ m ∈ Finset.Ioc M (2 * l + 2), ((l : ℝ) + 1) * (Real.goldenRatio⁻¹) ^ m := by
          refine Finset.sum_le_sum (fun m hm ↦ ?_)
          have hm_gt : M < m := (Finset.mem_Ioc.mp hm).1
          have hm1 : 1 ≤ m := by omega
          have hbeatty := Beatty.card_Icc_filter_mem_posSet_lt (one_lt_goldenRatio_pow hm1) l
          have hrow_eq : (Finset.Icc 1 l).filter (fun N ↦ N ∈ row m) =
              (Finset.Icc 1 l).filter (· ∈ Beatty.posSet (Real.goldenRatio ^ m)) := by
            ext N
            simp [row_def]
          rw [hrow_eq]
          have hdiv_eq : ((l : ℝ) + 1) / Real.goldenRatio ^ m =
              ((l : ℝ) + 1) * (Real.goldenRatio⁻¹) ^ m := by
            rw [div_eq_mul_inv, inv_pow]
          linarith
      _ = ((l : ℝ) + 1) * ∑ m ∈ Finset.Ioc M (2 * l + 2), (Real.goldenRatio⁻¹) ^ m := by
          rw [Finset.mul_sum]
      _ ≤ ((l : ℝ) + 1) * (Real.goldenRatio⁻¹) ^ (M - 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hreidx : ∑ m ∈ Finset.Ioc M (2 * l + 2), (Real.goldenRatio⁻¹) ^ m =
              ∑ k ∈ Finset.range (2 * l + 2 - M), (Real.goldenRatio⁻¹) ^ (M + 1 + k) := by
            refine Finset.sum_nbij (fun m ↦ m - (M + 1)) ?_ ?_ ?_ ?_
            · intro m hm
              simp only [Finset.mem_Ioc, Finset.mem_range] at hm ⊢
              omega
            · intro m₁ hm₁ m₂ hm₂ hEq
              dsimp only at hEq
              simp only [Finset.mem_coe, Finset.mem_Ioc] at hm₁ hm₂
              omega
            · intro k hk
              simp only [Finset.mem_coe, Finset.mem_range] at hk
              refine ⟨M + 1 + k, Finset.mem_coe.mpr
                (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩), ?_⟩
              dsimp only
              omega
            · intro m hm
              simp only [Finset.mem_Ioc] at hm
              congr 1
              omega
          rw [hreidx, ← geometric_tail_goldenRatio_inv hM]
          have h0 : Summable
              (fun k : ℕ ↦ (Real.goldenRatio⁻¹) ^ (M + 1) * (Real.goldenRatio⁻¹) ^ k) :=
            (summable_geometric_of_lt_one (inv_nonneg.mpr Real.goldenRatio_pos.le)
              (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio)).mul_left _
          exact (h0.congr (fun k ↦ (pow_add _ _ _).symm)).sum_le_tsum
            (Finset.range (2 * l + 2 - M)) (fun k _ ↦ by positivity)
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hcard1 : (A.card : ℝ) ≤ (B.card : ℝ) + (Bad.card : ℝ) := by
    have h1 := Finset.card_sdiff_add_card_inter A B
    have hle : (A ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
    have h2 : (A \ B).card ≤ Bad.card := Finset.card_le_card hAB_sub
    exact_mod_cast (by omega : A.card ≤ B.card + Bad.card)
  have hcard2 : (B.card : ℝ) ≤ (A.card : ℝ) + (Bad.card : ℝ) := by
    have h1 := Finset.card_sdiff_add_card_inter B A
    have hle : (B ∩ A).card ≤ A.card := Finset.card_le_card Finset.inter_subset_right
    have h2 : (B \ A).card ≤ Bad.card := Finset.card_le_card hBA_sub
    exact_mod_cast (by omega : B.card ≤ A.card + Bad.card)
  have hratio_le2 : ((l : ℝ) + 1) / (l : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hl_pos]
    have : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    linarith
  have hbad_div : (Bad.card : ℝ) / (l : ℝ) ≤ 2 * (Real.goldenRatio⁻¹) ^ (M - 1) := by
    calc (Bad.card : ℝ) / (l : ℝ)
        ≤ (((l : ℝ) + 1) * (Real.goldenRatio⁻¹) ^ (M - 1)) / (l : ℝ) :=
          div_le_div_of_nonneg_right hBad_card hl_pos.le
      _ = (((l : ℝ) + 1) / (l : ℝ)) * (Real.goldenRatio⁻¹) ^ (M - 1) := by ring
      _ ≤ 2 * (Real.goldenRatio⁻¹) ^ (M - 1) :=
          mul_le_mul_of_nonneg_right hratio_le2 (by positivity)
  rw [← sub_div, abs_div, abs_of_pos hl_pos, div_le_iff₀ hl_pos]
  rw [div_le_iff₀ hl_pos] at hbad_div
  rw [abs_le]
  constructor <;> linarith

/-- For every $v \in \mathbb{N}$, the set $\{N \ge 1 \mid a(N) = v\}$ has asymptotic natural
density $d_v = \lambda(\{x \in [0, 1) \mid A(x) = v\})$. -/
theorem hasAsymptoticDensity_occCount_eq (v : ℕ) :
    ProbabilityTheory.HasAsymptoticDensity {N : ℕ | 1 ≤ N ∧ occCount N = v} (occDensity v) := by
  rw [ProbabilityTheory.hasAsymptoticDensity_iff_tendsto_Iic_div, Metric.tendsto_atTop]
  intro ε hε
  have hinv_nonneg : 0 ≤ Real.goldenRatio⁻¹ := inv_nonneg.mpr Real.goldenRatio_pos.le
  have hinv_lt1 : Real.goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  have htend_pow : Filter.Tendsto (fun k : ℕ ↦ (Real.goldenRatio⁻¹) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nonneg hinv_lt1
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp htend_pow (ε / 6) (by linarith)
  let M : ℕ := M₀ + 1
  have hM1 : 1 ≤ M := by omega
  have hpow_small : (Real.goldenRatio⁻¹) ^ (M - 1) < ε / 6 := by
    have hsub : M - 1 = M₀ := by omega
    rw [hsub]
    have hm := hM₀ M₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hinv_nonneg M₀)] at hm
    exact hm
  let dM : ℝ := MeasureTheory.volume.real {x : ℝ | 0 ≤ x ∧ x < 1 ∧ truncSliceCount M x = v}
  have hweyl := (ProbabilityTheory.hasAsymptoticDensity_iff_tendsto_Iic_div).mp
    (hasAsymptoticDensity_truncSliceCount_eq M v)
  obtain ⟨L₀, hL₀⟩ := Metric.tendsto_atTop.mp hweyl (ε / 3) (by linarith)
  refine ⟨max L₀ 1, fun l hl ↦ ?_⟩
  have hl_L₀ : L₀ ≤ l := le_trans (le_max_left _ _) hl
  have hl1 : 1 ≤ l := le_trans (le_max_right _ _) hl
  have h1 := prefix_symmDiff_occCount_trunc_le hM1 hl1 v
  have h2 : |(((Set.Iic l ∩ {N : ℕ | 1 ≤ N ∧
      truncSliceCount M (Int.fract ((N : ℝ) * Real.goldenRatio)) = v}).ncard : ℝ) / (l : ℝ)) - dM| <
      ε / 3 := by
    simpa [Real.dist_eq, dM] using hL₀ l hl_L₀
  have h3 := abs_occDensity_sub_trunc_le hM1 v
  rw [Real.dist_eq]
  set q₁ := (((Set.Iic l ∩ {N : ℕ | 1 ≤ N ∧ occCount N = v}).ncard : ℝ) / (l : ℝ))
  set q₂ := (((Set.Iic l ∩ {N : ℕ | 1 ≤ N ∧
    truncSliceCount M (Int.fract ((N : ℝ) * Real.goldenRatio)) = v}).ncard : ℝ) / (l : ℝ))
  have htri1 : |q₁ - occDensity v| ≤ |q₁ - q₂| + |q₂ - occDensity v| := abs_sub_le q₁ q₂ _
  have htri2 : |q₂ - occDensity v| ≤ |q₂ - dM| + |dM - occDensity v| := abs_sub_le q₂ dM _
  rw [abs_sub_comm dM (occDensity v)] at htri2
  linarith

end DensityExistence

end Papers.arxiv_2610_05776
