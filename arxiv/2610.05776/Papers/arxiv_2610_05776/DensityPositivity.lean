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
public import Papers.arxiv_2610_05776.Density
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.OuterMeasure.Basic

/-!
# Positivity of Occurrence-Count Densities, Exact Floor Formula, and Open Conjecture

This module completes the natural-density and computational analysis for Alex Ashburn's paper
*On three conjectures of Kimberling concerning the array $\lfloor k\varphi^n\rfloor$*
(`arXiv:2610.05776`):

* `arrayEntry_eq_lucas_add_sqrt_div_two`: the exact integer arithmetic floor formula
  $\lfloor k\varphi^m \rfloor_+ =
    \lfloor (k L_m + \lfloor \sqrt{5 k^2 F_m^2} \rfloor) / 2 \rfloor$.
* `occDensity_pos`, `hasAsymptoticDensity_setOf_occCount_eq`, and
  `occCount_hasAsymptoticDensity_and_pos`: strict positivity $d_v > 0$ and the combined
  natural-density theorem for $\{N : a(N) = v\}$ for every $v \ge 1$.
* `leastOccurrenceConjecture` and `leastOccurrenceConjecture_iff_forall_lt_ne`: the open
  minimality question asking whether $L_{4v - 5}$ is the least positive integer $N$ with
  $a(N) = v$ for all $v \ge 2$, together with its pure minimality reduction and unconditional
  verification for $v = 1$ (`isLeast_occCount_eq_one`) and $v = 2$ (`isLeast_occCount_eq_two`).

## Main declarations

* `Papers.arxiv_2610_05776.arrayEntry_eq_lucas_add_sqrt_div_two`
* `Papers.arxiv_2610_05776.occDensity_pos`
* `Papers.arxiv_2610_05776.hasAsymptoticDensity_setOf_occCount_eq`
* `Papers.arxiv_2610_05776.occCount_hasAsymptoticDensity_and_pos`
* `Papers.arxiv_2610_05776.leastOccurrenceConjecture`
* `Papers.arxiv_2610_05776.leastOccurrenceConjecture_iff_forall_lt_ne`
* `Papers.arxiv_2610_05776.isLeast_occCount_eq_one`
* `Papers.arxiv_2610_05776.rowSet_three`, `Papers.arxiv_2610_05776.occCount_three`,
  `Papers.arxiv_2610_05776.isLeast_occCount_eq_two`

## Source correspondence

* `kimberling_golden_array.tex` (`arXiv:2610.05776`):
  * Section 5: `arrayEntry_eq_lucas_add_sqrt_div_two`,
    `leastOccurrenceConjecture`, `leastOccurrenceConjecture_iff_forall_lt_ne`,
    `isLeast_occCount_eq_one`, `rowSet_three`, `occCount_three`, `isLeast_occCount_eq_two`.
  * Proposition : `occDensity_pos`,
    `hasAsymptoticDensity_setOf_occCount_eq`, `occCount_hasAsymptoticDensity_and_pos`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_05776

open scoped BigOperators Pointwise

/-! ### Exact integer arithmetic floor formula for `arrayEntry` -/

section ExactFloorFormula

private lemma natFloor_add_sqrt_div_two (A B : ℕ) :
    ⌊((A : ℝ) + Real.sqrt (B : ℝ)) / 2⌋₊ = (A + Nat.sqrt B) / 2 := by
  set s : ℕ := Nat.sqrt B
  set q : ℕ := (A + s) / 2
  rw [Nat.floor_eq_iff (by positivity)]
  have hs_sq : s * s ≤ B := Nat.sqrt_le B
  have hB_lt : B < (s + 1) * (s + 1) := Nat.lt_succ_sqrt B
  have hs_le : (s : ℝ) ≤ Real.sqrt (B : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hcast : ((s * s : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hs_sq
    push_cast at hcast
    linarith
  have hsqrt_lt : Real.sqrt (B : ℝ) < (s : ℝ) + 1 := by
    rw [Real.sqrt_lt' (by positivity)]
    have hcast : (B : ℝ) < (((s + 1) * (s + 1) : ℕ) : ℝ) := by exact_mod_cast hB_lt
    push_cast at hcast
    linarith
  have hq_lo : 2 * q ≤ A + s := by omega
  have hq_hi : A + s ≤ 2 * q + 1 := by omega
  have hq_lo_R : 2 * (q : ℝ) ≤ (A : ℝ) + (s : ℝ) := by exact_mod_cast hq_lo
  have hq_hi_R : (A : ℝ) + (s : ℝ) ≤ 2 * (q : ℝ) + 1 := by exact_mod_cast hq_hi
  constructor <;> linarith

/-- Exact integer arithmetic formula for Kimberling's array: for all $m, k \in \mathbb{N}$,
$\lfloor k\varphi^m \rfloor_+ =
  \lfloor (k L_m + \lfloor \sqrt{5 k^2 F_m^2} \rfloor) / 2 \rfloor$. -/
theorem arrayEntry_eq_lucas_add_sqrt_div_two (m k : ℕ) :
    arrayEntry m k = (k * Nat.lucas m + Nat.sqrt (5 * k ^ 2 * Nat.fib m ^ 2)) / 2 := by
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
  · rw [arrayEntry_apply, pow_zero, mul_one, Nat.floor_natCast, Nat.lucas_zero, Nat.fib_zero]
    simp
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hlucas : Nat.lucas (n + 1) = Nat.fib (n + 1) + 2 * Nat.fib n := by
      have h1 := Nat.lucas_succ_eq_fib_add_fib_add_two n
      have h2 := Nat.fib_add_two (n := n)
      omega
    have hsqrt : Real.sqrt ((5 * k ^ 2 * Nat.fib (n + 1) ^ 2 : ℕ) : ℝ) =
        (k : ℝ) * (Nat.fib (n + 1) : ℝ) * Real.sqrt 5 := by
      have hcast : ((5 * k ^ 2 * Nat.fib (n + 1) ^ 2 : ℕ) : ℝ) =
          5 * ((k : ℝ) * (Nat.fib (n + 1) : ℝ)) ^ 2 := by
        push_cast
        ring
      rw [hcast, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
      ring
    have hid : (k : ℝ) * Real.goldenRatio ^ (n + 1) =
        (((k * Nat.lucas (n + 1) : ℕ) : ℝ) +
          Real.sqrt ((5 * k ^ 2 * Nat.fib (n + 1) ^ 2 : ℕ) : ℝ)) / 2 := by
      rw [goldenRatio_pow_eq_fib (by omega : 1 ≤ n + 1), hsqrt, hlucas]
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      rw [Real.goldenRatio]
      push_cast
      ring
    rw [arrayEntry_apply, hid, natFloor_add_sqrt_div_two]

end ExactFloorFormula

/-! ### Positivity of occurrence-count densities -/

section DensityPositivity

private lemma inv_goldenRatio_add_inv_sq' :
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

private lemma geometric_tail_goldenRatio_inv_from (m₀ : ℕ) (hm₀ : 2 ≤ m₀) :
    (∑' k : ℕ, (Real.goldenRatio⁻¹) ^ (m₀ + k)) = (Real.goldenRatio⁻¹) ^ (m₀ - 2) := by
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hinv_pos : 0 < Real.goldenRatio⁻¹ := inv_pos.mpr hφ_pos
  have hinv_lt1 : Real.goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  have hshift : (fun k : ℕ ↦ (Real.goldenRatio⁻¹) ^ (m₀ + k)) =
      fun k : ℕ ↦ (Real.goldenRatio⁻¹) ^ m₀ * (Real.goldenRatio⁻¹) ^ k := by
    ext k
    rw [pow_add]
  rw [hshift, tsum_mul_left, tsum_geometric_of_lt_one hinv_pos.le hinv_lt1]
  have hsub : 1 - Real.goldenRatio⁻¹ = (Real.goldenRatio ^ 2)⁻¹ := by
    linarith [inv_goldenRatio_add_inv_sq']
  rw [hsub, inv_inv]
  have hexp : m₀ = (m₀ - 2) + 2 := by omega
  have h2 : Real.goldenRatio⁻¹ ^ 2 * Real.goldenRatio ^ 2 = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hφ_pos.ne')]
  conv_lhs => rw [hexp, pow_add, mul_assoc, h2, mul_one]

private lemma geometric_tail_goldenRatio_inv_sq (m₀ : ℕ) :
    (∑' k : ℕ, ((Real.goldenRatio ^ 2)⁻¹) ^ (m₀ + k)) =
      Real.goldenRatio ^ ((1 : ℤ) - 2 * (m₀ : ℤ)) := by
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hinv2_pos : 0 < (Real.goldenRatio ^ 2)⁻¹ := inv_pos.mpr (pow_pos hφ_pos 2)
  have hinv2_lt1 : (Real.goldenRatio ^ 2)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (one_lt_goldenRatio_pow (by omega))
  have hshift : (fun k : ℕ ↦ ((Real.goldenRatio ^ 2)⁻¹) ^ (m₀ + k)) =
      fun k : ℕ ↦ ((Real.goldenRatio ^ 2)⁻¹) ^ m₀ * ((Real.goldenRatio ^ 2)⁻¹) ^ k := by
    ext k
    rw [pow_add]
  rw [hshift, tsum_mul_left, tsum_geometric_of_lt_one hinv2_pos.le hinv2_lt1]
  have hsub : 1 - (Real.goldenRatio ^ 2)⁻¹ = Real.goldenRatio⁻¹ := by
    linarith [inv_goldenRatio_add_inv_sq']
  rw [hsub, inv_inv, inv_pow, ← pow_mul, ← zpow_natCast, ← zpow_neg]
  conv_lhs => arg 2; rw [← zpow_one Real.goldenRatio]
  rw [← zpow_add₀ hφ_pos.ne']
  congr 1
  push_cast
  ring

private lemma volume_real_Ico_inter_densitySlice_le (a : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    MeasureTheory.volume.real (Set.Ico a (a + 1 / (Nat.fib m : ℝ)) ∩ densitySlice m) ≤
      (Real.goldenRatio ^ m)⁻¹ / (Nat.fib m : ℝ) := by
  classical
  have hF_pos : (0 : ℝ) < (Nat.fib m : ℝ) := by exact_mod_cast Nat.fib_pos.mpr hm
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hinv_pos : 0 < (Real.goldenRatio ^ m)⁻¹ := inv_pos.mpr (pow_pos hφ_pos m)
  have hinv_lt1 : (Real.goldenRatio ^ m)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_goldenRatio_pow hm)
  let J : Set ℝ := Set.Ico a (a + 1 / (Nat.fib m : ℝ))
  let K : Finset ℕ := (Finset.range (Nat.fib m)).filter
    (fun k ↦ (J ∩ Set.Ioo (sliceLeft m k) (sliceRight m k)).Nonempty)
  have hsub_K : J ∩ densitySlice m ⊆
      ⋃ k ∈ K, (J ∩ Set.Ioo (sliceLeft m k) (sliceRight m k)) := by
    intro x ⟨hxJ, hxS⟩
    rw [densitySlice_eq_biUnion hm, Set.mem_iUnion] at hxS
    obtain ⟨k, hk⟩ := hxS
    rw [Set.mem_iUnion] at hk
    obtain ⟨hk_range, hxI⟩ := hk
    have hkK : k ∈ K := Finset.mem_filter.mpr ⟨hk_range, ⟨x, hxJ, hxI⟩⟩
    exact Set.mem_biUnion hkK ⟨hxJ, hxI⟩
  have hK_spread : ∀ k₁ ∈ K, ∀ k₂ ∈ K, k₁ < k₂ → k₂ = k₁ + 1 := by
    intro k₁ hk₁ k₂ hk₂ hlt
    obtain ⟨y₁, hy₁J, hy₁I⟩ := (Finset.mem_filter.mp hk₁).2
    obtain ⟨y₂, hy₂J, hy₂I⟩ := (Finset.mem_filter.mp hk₂).2
    have hright_le : sliceRight m k₁ ≤ ((k₁ : ℝ) + 1) / (Nat.fib m : ℝ) := by
      rw [sliceRight_def]
      split_ifs
      · exact div_le_div_of_nonneg_right (by linarith) hF_pos.le
      · exact le_rfl
    have hleft_ge : (k₂ : ℝ) / (Nat.fib m : ℝ) ≤ sliceLeft m k₂ := by
      rw [sliceLeft_def]
      split_ifs
      · exact le_rfl
      · exact div_le_div_of_nonneg_right (by linarith) hF_pos.le
    have h1 : a < ((k₁ : ℝ) + 1) / (Nat.fib m : ℝ) :=
      lt_of_le_of_lt hy₁J.1 (hy₁I.2.trans_le hright_le)
    have h2 : (k₂ : ℝ) / (Nat.fib m : ℝ) < a + 1 / (Nat.fib m : ℝ) :=
      lt_of_le_of_lt hleft_ge (hy₂I.1.trans hy₂J.2)
    have hdiff : (k₂ : ℝ) < (k₁ : ℝ) + 2 := by
      rw [div_lt_iff₀ hF_pos] at h2
      rw [lt_div_iff₀ hF_pos] at h1
      have hmul : (a + 1 / (Nat.fib m : ℝ)) * (Nat.fib m : ℝ) = a * (Nat.fib m : ℝ) + 1 := by
        field_simp [hF_pos.ne']
      linarith
    have hdiff_nat : k₂ < k₁ + 2 := by exact_mod_cast hdiff
    omega
  have hfin_J : MeasureTheory.volume J ≠ ⊤ := by
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_ne_top
  by_cases hK : K.Nonempty
  · let k₁ := K.min' hK
    let k₂ := K.max' hK
    have hk₁_mem : k₁ ∈ K := Finset.min'_mem K hK
    have hk₂_mem : k₂ ∈ K := Finset.max'_mem K hK
    have hk₁_le_k₂ : k₁ ≤ k₂ := Finset.min'_le K k₂ hk₂_mem
    rcases eq_or_lt_of_le hk₁_le_k₂ with heq | hlt
    · have hK_sub_sing : K ⊆ {k₁} := by
        intro k hk
        have hle1 : k₁ ≤ k := Finset.min'_le K k hk
        have hle2 : k ≤ k₂ := Finset.le_max' K k hk
        simp [show k = k₁ by omega]
      have hsub1 : J ∩ densitySlice m ⊆ Set.Ioo (sliceLeft m k₁) (sliceRight m k₁) := by
        intro x hx
        have hmem := hsub_K hx
        simp only [Set.mem_iUnion, exists_prop] at hmem
        obtain ⟨k, hkK, _, hxI⟩ := hmem
        have hkeq : k = k₁ := Finset.mem_singleton.mp (hK_sub_sing hkK)
        rwa [hkeq] at hxI
      have hdiff :
          sliceRight m k₁ - sliceLeft m k₁ = (Real.goldenRatio ^ m)⁻¹ / (Nat.fib m : ℝ) := by
        rw [sliceLeft_def, sliceRight_def]
        split_ifs <;> · rw [← sub_div]; ring
      calc MeasureTheory.volume.real (J ∩ densitySlice m)
          ≤ MeasureTheory.volume.real (Set.Ioo (sliceLeft m k₁) (sliceRight m k₁)) :=
            MeasureTheory.measureReal_mono hsub1
              (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
        _ = (Real.goldenRatio ^ m)⁻¹ / (Nat.fib m : ℝ) := by
            rw [MeasureTheory.measureReal_def, Real.volume_Ioo,
              ENNReal.toReal_ofReal (by rw [hdiff]; positivity), hdiff]
    · have hk₂_eq : k₂ = k₁ + 1 := hK_spread k₁ hk₁_mem k₂ hk₂_mem hlt
      have hK_sub_pair : K ⊆ {k₁, k₁ + 1} := by
        intro k hk
        have hle1 : k₁ ≤ k := Finset.min'_le K k hk
        have hle2 : k ≤ k₂ := Finset.le_max' K k hk
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      let I₁ : Set ℝ := Set.Ico (max a (sliceLeft m k₁)) (sliceRight m k₁)
      let I₂ : Set ℝ := Set.Ioo (sliceLeft m (k₁ + 1)) (min (a + 1 / (Nat.fib m : ℝ))
        (sliceRight m (k₁ + 1)))
      have hsub2 : J ∩ densitySlice m ⊆ I₁ ∪ I₂ := by
        intro x hx
        have hmem := hsub_K hx
        simp only [Set.mem_iUnion, exists_prop] at hmem
        obtain ⟨k, hkK, hxJ, hxI⟩ := hmem
        have hcases := hK_sub_pair hkK
        simp only [Finset.mem_insert, Finset.mem_singleton] at hcases
        rcases hcases with rfl | rfl
        · exact Or.inl ⟨max_le hxJ.1 hxI.1.le, hxI.2⟩
        · exact Or.inr ⟨hxI.1, lt_min hxJ.2 hxI.2⟩
      have hI₁_le : MeasureTheory.volume.real I₁ ≤ max 0 (sliceRight m k₁ - a) := by
        rw [MeasureTheory.measureReal_def, Real.volume_Ico]
        rcases le_or_gt (sliceRight m k₁) (max a (sliceLeft m k₁)) with hle | hlt2
        · rw [ENNReal.ofReal_of_nonpos (by linarith), ENNReal.toReal_zero]
          exact le_max_left _ _
        · rw [ENNReal.toReal_ofReal (by linarith)]
          have ha_le : a ≤ max a (sliceLeft m k₁) := le_max_left _ _
          exact le_trans (by linarith) (le_max_right _ _)
      have hI₂_le : MeasureTheory.volume.real I₂ ≤
          max 0 (a + 1 / (Nat.fib m : ℝ) - sliceLeft m (k₁ + 1)) := by
        rw [MeasureTheory.measureReal_def, Real.volume_Ioo]
        rcases le_or_gt (min (a + 1 / (Nat.fib m : ℝ)) (sliceRight m (k₁ + 1)))
            (sliceLeft m (k₁ + 1)) with hle | hlt2
        · rw [ENNReal.ofReal_of_nonpos (by linarith), ENNReal.toReal_zero]
          exact le_max_left _ _
        · rw [ENNReal.toReal_ofReal (by linarith)]
          have hm_le : min (a + 1 / (Nat.fib m : ℝ)) (sliceRight m (k₁ + 1)) ≤
              a + 1 / (Nat.fib m : ℝ) := min_le_left _ _
          exact le_trans (by linarith) (le_max_right _ _)
      obtain ⟨y₁, hy₁J, hy₁I⟩ := (Finset.mem_filter.mp hk₁_mem).2
      obtain ⟨y₂, hy₂J, hy₂I⟩ := (Finset.mem_filter.mp hk₂_mem).2
      rw [hk₂_eq] at hy₂I
      have hpos1 : 0 ≤ sliceRight m k₁ - a := by linarith [hy₁J.1, hy₁I.2]
      have hpos2 : 0 ≤ a + 1 / (Nat.fib m : ℝ) - sliceLeft m (k₁ + 1) := by
        linarith [hy₂J.2, hy₂I.1]
      have hsum_len : (sliceRight m k₁ - a) + (a + 1 / (Nat.fib m : ℝ) - sliceLeft m (k₁ + 1)) =
          (Real.goldenRatio ^ m)⁻¹ / (Nat.fib m : ℝ) := by
        rw [sliceRight_def, sliceLeft_def]
        split_ifs <;> · push_cast; field_simp [hF_pos.ne']; ring
      calc MeasureTheory.volume.real (J ∩ densitySlice m)
          ≤ MeasureTheory.volume.real (I₁ ∪ I₂) :=
            MeasureTheory.measureReal_mono hsub2 (MeasureTheory.measure_union_ne_top
              (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
              (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
        _ ≤ MeasureTheory.volume.real I₁ + MeasureTheory.volume.real I₂ :=
            MeasureTheory.measureReal_union_le _ _
        _ ≤ max 0 (sliceRight m k₁ - a) +
              max 0 (a + 1 / (Nat.fib m : ℝ) - sliceLeft m (k₁ + 1)) :=
            add_le_add hI₁_le hI₂_le
        _ = (sliceRight m k₁ - a) + (a + 1 / (Nat.fib m : ℝ) - sliceLeft m (k₁ + 1)) := by
            rw [max_eq_right hpos1, max_eq_right hpos2]
        _ = (Real.goldenRatio ^ m)⁻¹ / (Nat.fib m : ℝ) := hsum_len
  · rw [Finset.not_nonempty_iff_eq_empty] at hK
    have hempty : J ∩ densitySlice m = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      have hmem := hsub_K hx
      rw [hK] at hmem
      simp at hmem
    rw [hempty, MeasureTheory.measureReal_empty]
    positivity

private lemma volume_real_inter_densitySlice_le (xN : ℝ) {δ : ℝ} (hδ : 0 < δ)
    {m : ℕ} (hm : 1 ≤ m) :
    MeasureTheory.volume.real (Set.Ioo (xN - δ) (xN + δ) ∩ densitySlice m) ≤
      (2 * δ + 1 / (Nat.fib m : ℝ)) * (Real.goldenRatio ^ m)⁻¹ := by
  have hF_pos : (0 : ℝ) < (Nat.fib m : ℝ) := by exact_mod_cast Nat.fib_pos.mpr hm
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  let M_cov : ℕ := ⌊2 * δ * (Nat.fib m : ℝ)⌋₊ + 1
  let cell : ℕ → Set ℝ := fun j ↦
    Set.Ico ((xN - δ) + (j : ℝ) / (Nat.fib m : ℝ))
      ((xN - δ) + ((j : ℝ) + 1) / (Nat.fib m : ℝ))
  have hW_sub : Set.Ioo (xN - δ) (xN + δ) ⊆ ⋃ j ∈ Finset.range M_cov, cell j := by
    intro x hx
    have hdiff_nonneg : 0 ≤ (x - (xN - δ)) * (Nat.fib m : ℝ) := by
      have : 0 < x - (xN - δ) := by linarith [hx.1]
      positivity
    let j : ℕ := ⌊(x - (xN - δ)) * (Nat.fib m : ℝ)⌋₊
    have hj_lt : j < M_cov := by
      have hlt_2δ : (x - (xN - δ)) * (Nat.fib m : ℝ) < 2 * δ * (Nat.fib m : ℝ) := by
        have : x - (xN - δ) < 2 * δ := by linarith [hx.2]
        exact mul_lt_mul_of_pos_right this hF_pos
      have hj_le : (j : ℝ) ≤ (x - (xN - δ)) * (Nat.fib m : ℝ) := Nat.floor_le hdiff_nonneg
      have hlt_fl : 2 * δ * (Nat.fib m : ℝ) < (⌊2 * δ * (Nat.fib m : ℝ)⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hj_cast : (j : ℝ) < ((⌊2 * δ * (Nat.fib m : ℝ)⌋₊ + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast hj_cast
    refine Set.mem_biUnion (Finset.mem_range.mpr hj_lt) ⟨?_, ?_⟩
    · have hj_le : (j : ℝ) ≤ (x - (xN - δ)) * (Nat.fib m : ℝ) := Nat.floor_le hdiff_nonneg
      have hdiv : (j : ℝ) / (Nat.fib m : ℝ) ≤ x - (xN - δ) := (div_le_iff₀ hF_pos).mpr hj_le
      linarith
    · have hlt_j1 : (x - (xN - δ)) * (Nat.fib m : ℝ) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
      have hdiv : x - (xN - δ) < ((j : ℝ) + 1) / (Nat.fib m : ℝ) :=
        (lt_div_iff₀ hF_pos).mpr hlt_j1
      linarith
  have hsub_inter : Set.Ioo (xN - δ) (xN + δ) ∩ densitySlice m ⊆
      ⋃ j ∈ Finset.range M_cov, (cell j ∩ densitySlice m) := by
    intro x ⟨hxW, hxS⟩
    obtain ⟨j, hj, hx_cell⟩ := Set.mem_iUnion₂.mp (hW_sub hxW)
    exact Set.mem_biUnion hj ⟨hx_cell, hxS⟩
  have hfin_union :
      MeasureTheory.volume (⋃ j ∈ Finset.range M_cov, (cell j ∩ densitySlice m)) ≠ ⊤ := by
    have hsum : (∑ j ∈ Finset.range M_cov, MeasureTheory.volume (cell j ∩ densitySlice m)) < ⊤ := by
      refine ENNReal.sum_lt_top.mpr (fun j _ ↦ ?_)
      have hle : MeasureTheory.volume (cell j ∩ densitySlice m) ≤ MeasureTheory.volume (cell j) :=
        MeasureTheory.measure_mono Set.inter_subset_left
      have hcell_fin : MeasureTheory.volume (cell j) < ⊤ := by
        dsimp only [cell]
        rw [Real.volume_Ico]
        exact ENNReal.ofReal_lt_top
      exact hle.trans_lt hcell_fin
    exact ne_top_of_le_ne_top hsum.ne (MeasureTheory.measure_biUnion_finset_le _ _)
  have hMcov_le : (M_cov : ℝ) ≤ 2 * δ * (Nat.fib m : ℝ) + 1 := by
    have hfl : (⌊2 * δ * (Nat.fib m : ℝ)⌋₊ : ℝ) ≤ 2 * δ * (Nat.fib m : ℝ) :=
      Nat.floor_le (by positivity)
    dsimp only [M_cov]
    push_cast
    linarith
  calc MeasureTheory.volume.real (Set.Ioo (xN - δ) (xN + δ) ∩ densitySlice m)
      ≤ MeasureTheory.volume.real (⋃ j ∈ Finset.range M_cov, (cell j ∩ densitySlice m)) :=
        MeasureTheory.measureReal_mono hsub_inter hfin_union
    _ ≤ ∑ j ∈ Finset.range M_cov, MeasureTheory.volume.real (cell j ∩ densitySlice m) :=
        MeasureTheory.measureReal_biUnion_finset_le (Finset.range M_cov)
          (fun j ↦ cell j ∩ densitySlice m)
    _ ≤ ∑ _j ∈ Finset.range M_cov, (Real.goldenRatio ^ m)⁻¹ / (Nat.fib m : ℝ) := by
        refine Finset.sum_le_sum (fun j _ ↦ ?_)
        have hcell_eq : cell j =
            Set.Ico ((xN - δ) + (j : ℝ) / (Nat.fib m : ℝ))
              (((xN - δ) + (j : ℝ) / (Nat.fib m : ℝ)) + 1 / (Nat.fib m : ℝ)) := by
          dsimp only [cell]
          congr 1
          ring
        rw [hcell_eq]
        exact volume_real_Ico_inter_densitySlice_le ((xN - δ) + (j : ℝ) / (Nat.fib m : ℝ)) hm
    _ = (M_cov : ℝ) * ((Real.goldenRatio ^ m)⁻¹ / (Nat.fib m : ℝ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (2 * δ * (Nat.fib m : ℝ) + 1) * ((Real.goldenRatio ^ m)⁻¹ / (Nat.fib m : ℝ)) :=
        mul_le_mul_of_nonneg_right hMcov_le (by positivity)
    _ = (2 * δ + 1 / (Nat.fib m : ℝ)) * (Real.goldenRatio ^ m)⁻¹ := by
        field_simp [hF_pos.ne']

private lemma fib_shift_eq_goldenRatio_inv_pow_add_int (N m : ℕ) :
    ∃ z : ℤ, (N : ℝ) * (Real.goldenRatio ^ m)⁻¹ =
      (-1 : ℝ) ^ (m + 1) * (Nat.fib m : ℝ) * Int.fract ((N : ℝ) * Real.goldenRatio) + (z : ℝ) := by
  have hinv := goldenRatio_inv_pow_eq_fib m
  set q : ℤ := ⌊(N : ℝ) * Real.goldenRatio⌋
  have hNφ : (N : ℝ) * Real.goldenRatio = Int.fract ((N : ℝ) * Real.goldenRatio) + (q : ℝ) :=
    (Int.fract_add_floor _).symm
  have hsign1 : (-1 : ℝ) ^ (m + 1) = (((-1 : ℤ) ^ (m + 1) : ℤ) : ℝ) := by push_cast; rfl
  have hsign0 : (-1 : ℝ) ^ m = (((-1 : ℤ) ^ m : ℤ) : ℝ) := by push_cast; rfl
  have hpow_neg : (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ m) := by
    rw [pow_succ]
    ring
  refine ⟨((-1 : ℤ) ^ (m + 1)) * (Nat.fib m : ℤ) * q +
    ((-1 : ℤ) ^ m) * (N : ℤ) * (Nat.fib (m + 1) : ℤ), ?_⟩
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
          ((((-1 : ℤ) ^ (m + 1)) * (Nat.fib m : ℤ) * q +
            ((-1 : ℤ) ^ m) * (N : ℤ) * (Nat.fib (m + 1) : ℤ) : ℤ) : ℝ) := by
        rw [hsign1, hsign0]
        push_cast
        ring

private lemma mem_densitySlice_iff_of_le_R {N R m : ℕ} (hN : 1 ≤ N) (hm1 : 1 ≤ m) (hmR : m ≤ R)
    {x : ℝ} (hx01 : x ∈ Set.Ioo (0 : ℝ) 1)
    (hx_close : |x - Int.fract ((N : ℝ) * Real.goldenRatio)| <
      1 / (3 * ((N : ℝ) + 1) * (Nat.fib R : ℝ) ^ 2)) :
    x ∈ densitySlice m ↔ Int.fract ((N : ℝ) * Real.goldenRatio) ∈ densitySlice m := by
  let xN : ℝ := Int.fract ((N : ℝ) * Real.goldenRatio)
  simp only [mem_densitySlice_iff, hx01.1.le, hx01.2, Int.fract_nonneg, Int.fract_lt_one, true_and]
  have hFm_pos : 0 < (Nat.fib m : ℝ) := by exact_mod_cast Nat.fib_pos.mpr hm1
  have hFR_pos : 0 < (Nat.fib R : ℝ) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set η : ℝ := (-1 : ℝ) ^ (m + 1) * (Nat.fib m : ℝ) * (x - xN)
  have hη_abs : |η| < 1 / (3 * ((N : ℝ) + 1) * (Nat.fib m : ℝ)) := by
    have hsign1 : |(-1 : ℝ) ^ (m + 1)| = 1 := by
      rcases Nat.even_or_odd (m + 1) with hev | hodd
      · rw [hev.neg_one_pow, abs_one]
      · rw [hodd.neg_one_pow, abs_neg, abs_one]
    have hFm_le_FR : (Nat.fib m : ℝ) ≤ (Nat.fib R : ℝ) := by exact_mod_cast Nat.fib_mono hmR
    have habs_eq : |η| = (Nat.fib m : ℝ) * |x - xN| := by
      dsimp only [η]
      rw [abs_mul, abs_mul, hsign1, one_mul, abs_of_pos hFm_pos]
    have hlt_Fδ : |η| < (Nat.fib m : ℝ) * (1 / (3 * ((N : ℝ) + 1) * (Nat.fib R : ℝ) ^ 2)) := by
      rw [habs_eq]
      exact mul_lt_mul_of_pos_left hx_close hFm_pos
    have hFδ_le : (Nat.fib m : ℝ) * (1 / (3 * ((N : ℝ) + 1) * (Nat.fib R : ℝ) ^ 2)) ≤
        1 / (3 * ((N : ℝ) + 1) * (Nat.fib m : ℝ)) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : (Nat.fib m : ℝ) ^ 2 ≤ (Nat.fib R : ℝ) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos hFm_pos, abs_of_pos hFR_pos]; exact hFm_le_FR)
      nlinarith
    exact hlt_Fδ.trans_le hFδ_le
  have hsplit : (-1 : ℝ) ^ (m + 1) * (Nat.fib m : ℝ) * x =
      (-1 : ℝ) ^ (m + 1) * (Nat.fib m : ℝ) * xN + η := by
    dsimp only [η]
    ring
  rw [hsplit]
  obtain ⟨z, hz⟩ := fib_shift_eq_goldenRatio_inv_pow_add_int N m
  have hdist1 : |η| < Real.distInt ((-1 : ℝ) ^ (m + 1) * (Nat.fib m : ℝ) * xN) := by
    have hdioph := one_div_three_mul_lt_distInt_mul_goldenRatio_inv_pow hN hm1
    have hdist_eq : Real.distInt ((-1 : ℝ) ^ (m + 1) * (Nat.fib m : ℝ) * xN) =
        Real.distInt ((N : ℝ) * (Real.goldenRatio ^ m)⁻¹) := by
      rw [hz, Real.distInt_add_intCast]
    rw [hdist_eq]
    have hden_pos : 0 < 3 * (N : ℝ) * (Nat.fib m : ℝ) :=
      mul_pos (mul_pos (by norm_num) hN_pos) hFm_pos
    have hle : 1 / (3 * ((N : ℝ) + 1) * (Nat.fib m : ℝ)) ≤
        1 / (3 * (N : ℝ) * (Nat.fib m : ℝ)) := by
      gcongr
      linarith
    exact hη_abs.trans (hle.trans_lt hdioph)
  have hdist2 : |η| <
      Real.distInt ((-1 : ℝ) ^ (m + 1) * (Nat.fib m : ℝ) * xN + (Real.goldenRatio ^ m)⁻¹) := by
    have hdioph :=
      one_div_three_mul_lt_distInt_mul_goldenRatio_inv_pow (by omega : 1 ≤ N + 1) hm1
    conv_lhs at hdioph => rw [Nat.cast_add, Nat.cast_one]
    have hdist_eq :
        Real.distInt ((-1 : ℝ) ^ (m + 1) * (Nat.fib m : ℝ) * xN + (Real.goldenRatio ^ m)⁻¹) =
        Real.distInt (((N + 1 : ℕ) : ℝ) * (Real.goldenRatio ^ m)⁻¹) := by
      have hcast : ((N + 1 : ℕ) : ℝ) * (Real.goldenRatio ^ m)⁻¹ =
          (-1 : ℝ) ^ (m + 1) * (Nat.fib m : ℝ) * xN + (Real.goldenRatio ^ m)⁻¹ + (z : ℝ) := by
        push_cast
        rw [add_mul, one_mul, hz]
        ring
      rw [hcast, Real.distInt_add_intCast]
    rw [hdist_eq]
    exact hη_abs.trans hdioph
  exact one_sub_lt_fract_add_iff_of_lt_distInt hdist1 hdist2

private lemma notMem_densitySlice_of_mid_range {N m : ℕ} (hN2 : 2 ≤ N) (hm6 : 6 ≤ m)
    (hpow_m : 2 * ((N : ℝ) + 1) < Real.goldenRatio ^ m)
    {x δ : ℝ} (hFδ_le : (Nat.fib m : ℝ) * δ ≤ (N : ℝ) * (Real.goldenRatio ^ m)⁻¹)
    (hx_close : |x - Int.fract ((N : ℝ) * Real.goldenRatio)| < δ) :
    x ∉ densitySlice m := by
  intro hxS
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hφ_gt : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hbounds := goldenRatio_bounds
  have hFm_pos : 0 < (Nat.fib m : ℝ) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
  obtain ⟨z, hz⟩ := fib_shift_eq_goldenRatio_inv_pow_add_int N m
  set xN : ℝ := Int.fract ((N : ℝ) * Real.goldenRatio)
  set y : ℝ := (N : ℝ) * (Real.goldenRatio ^ m)⁻¹ +
    (-1 : ℝ) ^ (m + 1) * (Nat.fib m : ℝ) * (x - xN)
  have hid : (-1 : ℝ) ^ (m + 1) * (Nat.fib m : ℝ) * x = y + ((-z : ℤ) : ℝ) := by
    have h1 : (-1 : ℝ) ^ (m + 1) * (Nat.fib m : ℝ) * x =
        (-1 : ℝ) ^ (m + 1) * (Nat.fib m : ℝ) * xN +
          (-1 : ℝ) ^ (m + 1) * (Nat.fib m : ℝ) * (x - xN) := by ring
    push_cast
    linarith
  have hy_abs : |(-1 : ℝ) ^ (m + 1) * (Nat.fib m : ℝ) * (x - xN)| < (Nat.fib m : ℝ) * δ := by
    have hsign_abs : |(-1 : ℝ) ^ (m + 1)| = 1 := by
      rcases Nat.even_or_odd (m + 1) with hev | hodd
      · rw [hev.neg_one_pow, abs_one]
      · rw [hodd.neg_one_pow, abs_neg, abs_one]
    rw [abs_mul, abs_mul, hsign_abs, one_mul, abs_of_pos hFm_pos]
    exact mul_lt_mul_of_pos_left hx_close hFm_pos
  have hy_pos : 0 < y := by
    have h1 := (abs_lt.mp hy_abs).1
    linarith
  have hy_add_lt1 : y + (Real.goldenRatio ^ m)⁻¹ < 1 := by
    have h1 := (abs_lt.mp hy_abs).2
    have hN1_inv_lt_half : ((N : ℝ) + 1) * (Real.goldenRatio ^ m)⁻¹ < 1 / 2 := by
      rw [← div_eq_mul_inv, div_lt_iff₀ (pow_pos hφ_pos m)]
      linarith
    have hpos_inv : 0 < (Real.goldenRatio ^ m)⁻¹ := inv_pos.mpr (pow_pos hφ_pos m)
    have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    have h2N1 : (2 * (N : ℝ) + 1) * (Real.goldenRatio ^ m)⁻¹ <
        2 * (((N : ℝ) + 1) * (Real.goldenRatio ^ m)⁻¹) := by nlinarith
    have hy_expand : y + (Real.goldenRatio ^ m)⁻¹ <
        (2 * (N : ℝ) + 1) * (Real.goldenRatio ^ m)⁻¹ := by
      dsimp only [y]
      nlinarith
    linarith
  have hy_lt1 : y < 1 := by
    have : 0 < (Real.goldenRatio ^ m)⁻¹ := inv_pos.mpr (pow_pos hφ_pos m)
    linarith
  have hfr := (mem_densitySlice_iff.mp hxS).2.2
  rw [hid, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hy_pos.le, hy_lt1⟩] at hfr
  linarith

private lemma badUnion_volume_real_lt {N m₀ : ℕ} (hN2 : 2 ≤ N) (hm₀ : 6 ≤ m₀)
    {xN δ : ℝ} (hδ_pos : 0 < δ) (hW_sub_Ioo : Set.Ioo (xN - δ) (xN + δ) ⊆ Set.Ioo (0 : ℝ) 1)
    (hm₀_lt : (N : ℝ) * (Real.goldenRatio ^ m₀)⁻¹ < (Nat.fib m₀ : ℝ) * δ) :
    MeasureTheory.volume.real
      (⋃ k : ℕ, (Set.Ioo (xN - δ) (xN + δ) ∩ densitySlice (m₀ + k))) < 2 * δ := by
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hφ_gt : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hbounds := goldenRatio_bounds
  have hN1 : 1 ≤ N := by omega
  let W : Set ℝ := Set.Ioo (xN - δ) (xN + δ)
  let BadUnion : Set ℝ := ⋃ k : ℕ, (W ∩ densitySlice (m₀ + k))
  have hterm_le : ∀ k : ℕ,
      MeasureTheory.volume.real (W ∩ densitySlice (m₀ + k)) ≤
        2 * δ * (Real.goldenRatio⁻¹) ^ (m₀ + k) +
          Real.goldenRatio ^ 2 * ((Real.goldenRatio ^ 2)⁻¹) ^ (m₀ + k) := by
    intro k
    have hm1 : 1 ≤ m₀ + k := by omega
    have hstep1 := volume_real_inter_densitySlice_le xN hδ_pos hm1
    have hF_low : Real.goldenRatio ^ ((m₀ + k : ℕ) - 2 : ℤ) ≤ (Nat.fib (m₀ + k) : ℝ) :=
      goldenRatio_zpow_sub_two_le_fib hm1
    have hF_low_pos : 0 < Real.goldenRatio ^ ((m₀ + k : ℕ) - 2 : ℤ) := zpow_pos hφ_pos _
    have hinv_F : 1 / (Nat.fib (m₀ + k) : ℝ) ≤ (Real.goldenRatio ^ ((m₀ + k : ℕ) - 2 : ℤ))⁻¹ :=
      (one_div_le_one_div_of_le hF_low_pos hF_low).trans_eq (one_div _)
    have hprod_le : (1 / (Nat.fib (m₀ + k) : ℝ)) * (Real.goldenRatio ^ (m₀ + k))⁻¹ ≤
        Real.goldenRatio ^ 2 * ((Real.goldenRatio ^ 2)⁻¹) ^ (m₀ + k) := by
      have hid : (Real.goldenRatio ^ ((m₀ + k : ℕ) - 2 : ℤ))⁻¹ * (Real.goldenRatio ^ (m₀ + k))⁻¹ =
          Real.goldenRatio ^ 2 * ((Real.goldenRatio ^ 2)⁻¹) ^ (m₀ + k) := by
        rw [← zpow_neg, ← zpow_natCast Real.goldenRatio (m₀ + k), ← zpow_neg,
          ← zpow_add₀ hφ_pos.ne', inv_pow, ← pow_mul, ← zpow_natCast Real.goldenRatio 2,
          ← zpow_natCast Real.goldenRatio (2 * (m₀ + k)), ← zpow_neg, ← zpow_add₀ hφ_pos.ne']
        congr 1
        push_cast
        ring
      rw [← hid]
      exact mul_le_mul_of_nonneg_right hinv_F (by positivity)
    rw [add_mul, ← inv_pow] at hstep1
    rw [← inv_pow] at hprod_le
    linarith
  have hsumm : Summable (fun k : ℕ ↦
      2 * δ * (Real.goldenRatio⁻¹) ^ (m₀ + k) +
        Real.goldenRatio ^ 2 * ((Real.goldenRatio ^ 2)⁻¹) ^ (m₀ + k)) := by
    have hs1 :
        Summable (fun k : ℕ ↦ 2 * δ * (Real.goldenRatio⁻¹) ^ m₀ * (Real.goldenRatio⁻¹) ^ k) :=
      (summable_geometric_of_lt_one (inv_nonneg.mpr hφ_pos.le)
        (inv_lt_one_of_one_lt₀ hφ_gt)).mul_left _
    have hs2 : Summable (fun k : ℕ ↦
        Real.goldenRatio ^ 2 * ((Real.goldenRatio ^ 2)⁻¹) ^ m₀ *
          ((Real.goldenRatio ^ 2)⁻¹) ^ k) :=
      (summable_geometric_of_lt_one (inv_nonneg.mpr (pow_nonneg hφ_pos.le 2))
        (inv_lt_one_of_one_lt₀ (one_lt_goldenRatio_pow (by omega)))).mul_left _
    exact (hs1.congr (fun k ↦ by rw [pow_add]; ring)).add
      (hs2.congr (fun k ↦ by rw [pow_add]; ring))
  have hvol_each : ∀ k : ℕ, MeasureTheory.volume (W ∩ densitySlice (m₀ + k)) =
      ENNReal.ofReal (MeasureTheory.volume.real (W ∩ densitySlice (m₀ + k))) := by
    intro k
    refine (MeasureTheory.ofReal_measureReal ?_).symm
    have hle : MeasureTheory.volume (W ∩ densitySlice (m₀ + k)) ≤
        MeasureTheory.volume (Set.Ioo (0 : ℝ) 1) :=
      MeasureTheory.measure_mono (Set.inter_subset_left.trans hW_sub_Ioo)
    rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_one] at hle
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hBad_vol_le : MeasureTheory.volume.real BadUnion ≤
      2 * δ * (Real.goldenRatio⁻¹) ^ (m₀ - 2) + Real.goldenRatio ^ ((3 : ℤ) - 2 * (m₀ : ℤ)) := by
    have hBad_enn : MeasureTheory.volume BadUnion ≤
        ENNReal.ofReal (2 * δ * (Real.goldenRatio⁻¹) ^ (m₀ - 2) +
          Real.goldenRatio ^ ((3 : ℤ) - 2 * (m₀ : ℤ))) := by
      calc MeasureTheory.volume BadUnion
          ≤ ∑' k : ℕ, MeasureTheory.volume (W ∩ densitySlice (m₀ + k)) :=
            MeasureTheory.measure_iUnion_le _
        _ = ∑' k : ℕ, ENNReal.ofReal (MeasureTheory.volume.real (W ∩ densitySlice (m₀ + k))) :=
            tsum_congr hvol_each
        _ ≤ ∑' k : ℕ, ENNReal.ofReal (2 * δ * (Real.goldenRatio⁻¹) ^ (m₀ + k) +
              Real.goldenRatio ^ 2 * ((Real.goldenRatio ^ 2)⁻¹) ^ (m₀ + k)) :=
            tsum_le_tsum (fun k ↦ ENNReal.ofReal_le_ofReal (hterm_le k))
        _ = ENNReal.ofReal (∑' k : ℕ, (2 * δ * (Real.goldenRatio⁻¹) ^ (m₀ + k) +
              Real.goldenRatio ^ 2 * ((Real.goldenRatio ^ 2)⁻¹) ^ (m₀ + k))) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm).symm
        _ = ENNReal.ofReal (2 * δ * (Real.goldenRatio⁻¹) ^ (m₀ - 2) +
              Real.goldenRatio ^ ((3 : ℤ) - 2 * (m₀ : ℤ))) := by
            congr 1
            have hs1 : Summable (fun k : ℕ ↦ 2 * δ * (Real.goldenRatio⁻¹) ^ (m₀ + k)) := by
              have h := (summable_geometric_of_lt_one (inv_nonneg.mpr hφ_pos.le)
                (inv_lt_one_of_one_lt₀ hφ_gt)).mul_left (2 * δ * (Real.goldenRatio⁻¹) ^ m₀)
              exact h.congr (fun k ↦ by rw [pow_add]; ring)
            have hs2 : Summable (fun k : ℕ ↦
                Real.goldenRatio ^ 2 * ((Real.goldenRatio ^ 2)⁻¹) ^ (m₀ + k)) := by
              have h := (summable_geometric_of_lt_one (inv_nonneg.mpr (pow_nonneg hφ_pos.le 2))
                (inv_lt_one_of_one_lt₀ (one_lt_goldenRatio_pow (by omega)))).mul_left
                (Real.goldenRatio ^ 2 * ((Real.goldenRatio ^ 2)⁻¹) ^ m₀)
              exact h.congr (fun k ↦ by rw [pow_add]; ring)
            rw [hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left,
              geometric_tail_goldenRatio_inv_from m₀ (by omega), geometric_tail_goldenRatio_inv_sq]
            congr 1
            rw [← zpow_natCast Real.goldenRatio 2, ← zpow_add₀ hφ_pos.ne']
            congr 1
            ring
    rw [MeasureTheory.measureReal_def]
    calc (MeasureTheory.volume BadUnion).toReal
        ≤ (ENNReal.ofReal (2 * δ * (Real.goldenRatio⁻¹) ^ (m₀ - 2) +
            Real.goldenRatio ^ ((3 : ℤ) - 2 * (m₀ : ℤ)))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hBad_enn
      _ = 2 * δ * (Real.goldenRatio⁻¹) ^ (m₀ - 2) +
            Real.goldenRatio ^ ((3 : ℤ) - 2 * (m₀ : ℤ)) :=
          ENNReal.toReal_ofReal (by positivity)
  have hbound1 : (Real.goldenRatio⁻¹) ^ (m₀ - 2) ≤ (Real.goldenRatio ^ 4)⁻¹ := by
    rw [inv_pow]
    exact inv_anti₀ (pow_pos hφ_pos 4) (pow_le_pow_right₀ hφ_gt.le (by omega))
  have hbound2 :
      Real.goldenRatio ^ ((3 : ℤ) - 2 * (m₀ : ℤ)) < Real.goldenRatio ^ 2 * δ / (N : ℝ) := by
    have hFm0_le : (Nat.fib m₀ : ℝ) ≤ Real.goldenRatio ^ (m₀ - 1) :=
      fib_le_goldenRatio_pow_sub_one (by omega)
    have hkey : (N : ℝ) * (Real.goldenRatio ^ m₀)⁻¹ < Real.goldenRatio ^ (m₀ - 1) * δ :=
      lt_of_lt_of_le hm₀_lt (mul_le_mul_of_nonneg_right hFm0_le hδ_pos.le)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hpow_z : Real.goldenRatio ^ ((3 : ℤ) - 2 * (m₀ : ℤ)) =
        Real.goldenRatio ^ 2 * ((Real.goldenRatio ^ m₀)⁻¹ * (Real.goldenRatio ^ (m₀ - 1))⁻¹) := by
      rw [← zpow_natCast Real.goldenRatio 2, ← zpow_natCast Real.goldenRatio m₀,
        ← zpow_natCast Real.goldenRatio (m₀ - 1), ← zpow_neg, ← zpow_neg,
        ← zpow_add₀ hφ_pos.ne', ← zpow_add₀ hφ_pos.ne']
      congr 1
      have : ((m₀ - 1 : ℕ) : ℤ) = (m₀ : ℤ) - 1 := by omega
      omega
    rw [hpow_z, lt_div_iff₀ hN_pos]
    have hmul : Real.goldenRatio ^ 2 * ((Real.goldenRatio ^ m₀)⁻¹ *
        (Real.goldenRatio ^ (m₀ - 1))⁻¹) * (N : ℝ) =
        Real.goldenRatio ^ 2 * (((N : ℝ) * (Real.goldenRatio ^ m₀)⁻¹) *
          (Real.goldenRatio ^ (m₀ - 1))⁻¹) := by ring
    rw [hmul]
    have h1 : ((N : ℝ) * (Real.goldenRatio ^ m₀)⁻¹) * (Real.goldenRatio ^ (m₀ - 1))⁻¹ <
        (Real.goldenRatio ^ (m₀ - 1) * δ) * (Real.goldenRatio ^ (m₀ - 1))⁻¹ :=
      mul_lt_mul_of_pos_right hkey (inv_pos.mpr (pow_pos hφ_pos _))
    have h2 : (Real.goldenRatio ^ (m₀ - 1) * δ) * (Real.goldenRatio ^ (m₀ - 1))⁻¹ = δ := by
      rw [mul_comm (Real.goldenRatio ^ (m₀ - 1)), mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hφ_pos.ne'), mul_one]
    rw [h2] at h1
    exact mul_lt_mul_of_pos_left h1 (pow_pos hφ_pos 2)
  have hnum_lt2 : 2 * (Real.goldenRatio ^ 4)⁻¹ + Real.goldenRatio ^ 2 / (N : ℝ) < 2 := by
    have hφ2 : Real.goldenRatio ^ 2 < 2.63 := by nlinarith
    have hφ4 : (6.8 : ℝ) < Real.goldenRatio ^ 4 := by
      have h2 : (2.61 : ℝ) < Real.goldenRatio ^ 2 := by nlinarith
      rw [show Real.goldenRatio ^ 4 = (Real.goldenRatio ^ 2) ^ 2 by ring]
      nlinarith
    have hinv4 : (Real.goldenRatio ^ 4)⁻¹ < 1 / 6.8 := by
      rw [← one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) hφ4
    have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    have hdivN : Real.goldenRatio ^ 2 / (N : ℝ) ≤ 2.63 / 2 := by
      calc Real.goldenRatio ^ 2 / (N : ℝ) ≤ 2.63 / (N : ℝ) :=
            div_le_div_of_nonneg_right hφ2.le (by linarith)
        _ ≤ 2.63 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN_ge2
    linarith
  have h1 : 2 * δ * (Real.goldenRatio⁻¹) ^ (m₀ - 2) ≤ 2 * δ * (Real.goldenRatio ^ 4)⁻¹ :=
    mul_le_mul_of_nonneg_left hbound1 (by positivity)
  have h3 : 2 * δ * (Real.goldenRatio ^ 4)⁻¹ + Real.goldenRatio ^ 2 * δ / (N : ℝ) =
      (2 * (Real.goldenRatio ^ 4)⁻¹ + Real.goldenRatio ^ 2 / (N : ℝ)) * δ := by ring
  have h4 : (2 * (Real.goldenRatio ^ 4)⁻¹ + Real.goldenRatio ^ 2 / (N : ℝ)) * δ < 2 * δ :=
    mul_lt_mul_of_pos_right hnum_lt2 hδ_pos
  change MeasureTheory.volume.real BadUnion < 2 * δ
  linarith

/-- For every $v \ge 1$, the asymptotic density
$d_v = \lambda(\{x \in [0, 1) \mid A(x) = v\})$ is strictly positive. -/
theorem occDensity_pos {v : ℕ} (hv : 1 ≤ v) : 0 < occDensity v := by
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hφ_gt : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hbounds := goldenRatio_bounds
  obtain ⟨N, hN2, hN_occ⟩ : ∃ N : ℕ, 2 ≤ N ∧ occCount N = v := by
    rcases eq_or_lt_of_le hv with rfl | hv2
    · exact ⟨2, le_rfl, occCount_two⟩
    · refine ⟨Nat.lucas (4 * v - 5), ?_, occCount_lucas_four_mul_sub_five hv2⟩
      have h3 : Nat.lucas 3 ≤ Nat.lucas (4 * v - 5) := by
        rcases eq_or_lt_of_le (show 3 ≤ 4 * v - 5 by omega) with h | h
        · rw [← h]
        · exact (Nat.lucas_strictMonoOn (Set.mem_Ici.mpr (by omega))
            (Set.mem_Ici.mpr (by omega)) h).le
      have hL3 : Nat.lucas 3 = 4 := by
        simp only [Nat.lucas_add_two, Nat.lucas_one]
        norm_num
      omega
  have hN1 : 1 ≤ N := by omega
  let xN : ℝ := Int.fract ((N : ℝ) * Real.goldenRatio)
  let R : ℕ := ⌊Real.logb Real.goldenRatio ((N : ℝ) + 1)⌋₊ + 3
  have hR5 : 5 ≤ R := by
    have hpow2 : Real.goldenRatio ^ (2 : ℝ) < (N : ℝ) + 1 := by
      rw [Real.rpow_two]
      have hNR : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      nlinarith
    have hlog2 : (2 : ℝ) < Real.logb Real.goldenRatio ((N : ℝ) + 1) :=
      (Real.lt_logb_iff_rpow_lt hφ_gt (by positivity)).mpr hpow2
    have hfl2 : 2 ≤ ⌊Real.logb Real.goldenRatio ((N : ℝ) + 1)⌋₊ :=
      Nat.le_floor hlog2.le
    omega
  have hFR_ge : (2 : ℝ) ≤ (Nat.fib R : ℝ) := by
    have h3 : Nat.fib 3 ≤ Nat.fib R := Nat.fib_mono (by omega)
    have hf3 : Nat.fib 3 = 2 := by decide
    have : 2 ≤ Nat.fib R := by omega
    exact_mod_cast this
  let δ : ℝ := 1 / (3 * ((N : ℝ) + 1) * (Nat.fib R : ℝ) ^ 2)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  let W : Set ℝ := Set.Ioo (xN - δ) (xN + δ)
  have hW_sub_Ioo : W ⊆ Set.Ioo (0 : ℝ) 1 := by
    have hdioph := one_div_three_mul_lt_distInt_mul_goldenRatio hN1
    have hdist_le_fr : Real.distInt ((N : ℝ) * Real.goldenRatio) ≤ xN := by
      rw [Real.distInt_eq_min_fract]
      exact min_le_left _ _
    have hdist_le_1fr : Real.distInt ((N : ℝ) * Real.goldenRatio) ≤ 1 - xN := by
      rw [Real.distInt_eq_min_fract]
      exact min_le_right _ _
    have hδ_lt : δ < 1 / (3 * (N : ℝ)) := by
      dsimp only [δ]
      have hFR_sq : (4 : ℝ) ≤ (Nat.fib R : ℝ) ^ 2 := by nlinarith
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      have hden : 3 * (N : ℝ) < 3 * ((N : ℝ) + 1) * (Nat.fib R : ℝ) ^ 2 := by nlinarith
      exact one_div_lt_one_div_of_lt (by positivity) hden
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hpowR1 : 2 * ((N : ℝ) + 1) < Real.goldenRatio ^ (R + 1) := by
    have hlt : Real.logb Real.goldenRatio ((N : ℝ) + 1) < ((R - 2 : ℕ) : ℝ) := by
      have hfl : ⌊Real.logb Real.goldenRatio ((N : ℝ) + 1)⌋₊ < R - 2 := by omega
      exact (Nat.floor_lt (Real.logb_nonneg hφ_gt
        (by linarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN1]))).mp hfl
    rw [Real.logb_lt_iff_lt_rpow hφ_gt (by positivity), Real.rpow_natCast] at hlt
    have h2_lt_pow3 : (2 : ℝ) < Real.goldenRatio ^ 3 := by
      have h2 : (2.6 : ℝ) ≤ Real.goldenRatio ^ 2 := by nlinarith
      rw [show Real.goldenRatio ^ 3 = Real.goldenRatio ^ 2 * Real.goldenRatio by ring]
      nlinarith
    have hsplit : Real.goldenRatio ^ (R + 1) =
        Real.goldenRatio ^ 3 * Real.goldenRatio ^ (R - 2) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hsplit]
    nlinarith [pow_pos hφ_pos (R - 2)]
  have hex_large :
      ∃ m : ℕ, R + 1 ≤ m ∧ (N : ℝ) * (Real.goldenRatio ^ m)⁻¹ < (Nat.fib m : ℝ) * δ := by
    have htend :
        Filter.Tendsto (fun m : ℕ ↦ (N : ℝ) * (Real.goldenRatio⁻¹) ^ m) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hφ_pos.le)
        (inv_lt_one_of_one_lt₀ hφ_gt)).const_mul (N : ℝ)
    obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp htend δ hδ_pos
    refine ⟨max (R + 1) M₁, le_max_left _ _, ?_⟩
    set m := max (R + 1) M₁
    have hm1 : 1 ≤ m := by omega
    have hFm_ge1 : (1 : ℝ) ≤ (Nat.fib m : ℝ) := by exact_mod_cast Nat.fib_pos.mpr hm1
    have hpow_lt : (N : ℝ) * (Real.goldenRatio ^ m)⁻¹ < δ := by
      have hm := hM₁ m (le_max_right _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), inv_pow] at hm
      exact hm
    nlinarith
  let m₀ : ℕ := Nat.find hex_large
  have hm₀_spec := Nat.find_spec hex_large
  have hm₀_ge_R1 : R + 1 ≤ m₀ := hm₀_spec.1
  have hm₀_ge6 : 6 ≤ m₀ := by omega
  let Good : Set ℝ := {x : ℝ | 0 ≤ x ∧ x < 1 ∧ sliceCount x = (v : ℕ∞)}
  let BadUnion : Set ℝ := ⋃ k : ℕ, (W ∩ densitySlice (m₀ + k))
  have hW_diff_sub : W \ BadUnion ⊆ Good := by
    intro x ⟨hxW, hx_not_bad⟩
    have hx01 := hW_sub_Ioo hxW
    have hx_close : |x - xN| < δ := abs_lt.mpr ⟨by linarith [hxW.1], by linarith [hxW.2]⟩
    simp only [BadUnion, Set.mem_iUnion, Set.mem_inter_iff, not_exists, not_and] at hx_not_bad
    have hset_eq : {m : ℕ | 1 ≤ m ∧ x ∈ densitySlice m} = rowSet N := by
      ext m
      simp only [Set.mem_ofPred_eq, mem_rowSet_iff]
      rcases lt_or_ge m 1 with hm0 | hm1
      · simp [Nat.not_le.mpr hm0]
      · refine and_congr_right (fun _ ↦ ?_)
        rcases le_or_gt m R with hmR | hm_gt_R
        · rw [mem_densitySlice_iff_of_le_R hN1 hm1 hmR hx01 hx_close,
            ← mem_row_iff_fract_mem_densitySlice hm1 N]
        · have hnot_row : N ∉ row m := by
            apply notMem_row_of_add_one_le_pow
            have hle_m : Real.goldenRatio ^ (R + 1) ≤ Real.goldenRatio ^ m :=
              pow_le_pow_right₀ hφ_gt.le (by omega)
            linarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]
          have hnot_slice : x ∉ densitySlice m := by
            rcases lt_or_ge m m₀ with hm_lt | hm_ge
            · have hFδ_le : (Nat.fib m : ℝ) * δ ≤ (N : ℝ) * (Real.goldenRatio ^ m)⁻¹ := by
                by_contra hlt
                push Not at hlt
                exact Nat.find_min hex_large hm_lt ⟨by omega, hlt⟩
              exact notMem_densitySlice_of_mid_range hN2 (by omega)
                (lt_of_lt_of_le hpowR1 (pow_le_pow_right₀ hφ_gt.le (by omega))) hFδ_le hx_close
            · have hidx : m = m₀ + (m - m₀) := by omega
              rw [hidx]
              exact hx_not_bad (m - m₀) hxW
          exact ⟨fun h ↦ (hnot_slice h).elim, fun h ↦ (hnot_row h).elim⟩
    have hsc : sliceCount x = (v : ℕ∞) := by
      rw [sliceCount_def, hset_eq, (finite_rowSet N).encard_eq_coe_toFinset_card,
        ← occCount_eq_toFinset_card, hN_occ]
    exact ⟨hx01.1.le, hx01.2, hsc⟩
  have hBad_lt_2δ : MeasureTheory.volume.real BadUnion < 2 * δ :=
    badUnion_volume_real_lt hN2 hm₀_ge6 hδ_pos hW_sub_Ioo hm₀_spec.2
  have hW_vol : MeasureTheory.volume.real W = 2 * δ := by
    rw [MeasureTheory.measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hGood_fin : MeasureTheory.volume Good ≠ ⊤ := by
    have hle : MeasureTheory.volume Good ≤ MeasureTheory.volume (Set.Ico (0 : ℝ) 1) :=
      MeasureTheory.measure_mono (fun x hx ↦ ⟨hx.1, hx.2.1⟩)
    rw [Real.volume_Ico, sub_zero, ENNReal.ofReal_one] at hle
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hBad_fin : MeasureTheory.volume BadUnion ≠ ⊤ := by
    have hle : MeasureTheory.volume BadUnion ≤ MeasureTheory.volume (Set.Ioo (0 : ℝ) 1) :=
      MeasureTheory.measure_mono
        (Set.iUnion_subset (fun _ ↦ Set.inter_subset_left.trans hW_sub_Ioo))
    rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_one] at hle
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hW_sub_union : W ⊆ Good ∪ BadUnion := by
    intro x hxW
    by_cases hxB : x ∈ BadUnion
    · exact Or.inr hxB
    · exact Or.inl (hW_diff_sub ⟨hxW, hxB⟩)
  have hW_le : MeasureTheory.volume.real W ≤
      MeasureTheory.volume.real Good + MeasureTheory.volume.real BadUnion :=
    (MeasureTheory.measureReal_mono hW_sub_union
      (MeasureTheory.measure_union_ne_top hGood_fin hBad_fin)).trans
      (MeasureTheory.measureReal_union_le Good BadUnion)
  rw [occDensity_def]
  change 0 < MeasureTheory.volume.real Good
  linarith

/-- For every $v \ge 1$, the level set $\{N \in \mathbb{N} \mid a(N) = v\}$ has asymptotic
natural density $d_v = \lambda(\{x \in [0, 1) \mid A(x) = v\})$. -/
theorem hasAsymptoticDensity_setOf_occCount_eq {v : ℕ} (hv : 1 ≤ v) :
    ProbabilityTheory.HasAsymptoticDensity {N : ℕ | occCount N = v} (occDensity v) := by
  have hset : {N : ℕ | occCount N = v} = {N : ℕ | 1 ≤ N ∧ occCount N = v} := by
    ext N
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
    rcases eq_or_ne N 0 with rfl | hne
    · rw [occCount_zero] at h
      omega
    · omega
  rw [hset]
  exact hasAsymptoticDensity_occCount_eq v

/-- For every $v \ge 1$, $\{N \in \mathbb{N} \mid a(N) = v\}$ has natural density $d_v$ and
$0 < d_v$. -/
theorem occCount_hasAsymptoticDensity_and_pos {v : ℕ} (hv : 1 ≤ v) :
    ProbabilityTheory.HasAsymptoticDensity {N : ℕ | occCount N = v} (occDensity v) ∧
      0 < occDensity v :=
  ⟨hasAsymptoticDensity_setOf_occCount_eq hv, occDensity_pos hv⟩

end DensityPositivity

/-! ### Open conjecture on the least $N$ with $a(N) = v$ -/

section OpenConjecture

/-- Conjecture that for every $v \ge 2$, the least positive integer $N$ with $a(N) = v$ is the
Lucas number $L_{4v - 5}$. -/
def leastOccurrenceConjecture : Prop :=
  ∀ v : ℕ, 2 ≤ v → IsLeast {N : ℕ | 1 ≤ N ∧ occCount N = v} (Nat.lucas (4 * v - 5))

/-- Definitional unfolding of `leastOccurrenceConjecture`. -/
@[simp]
theorem leastOccurrenceConjecture_def :
    leastOccurrenceConjecture ↔
      ∀ v : ℕ, 2 ≤ v → IsLeast {N : ℕ | 1 ≤ N ∧ occCount N = v} (Nat.lucas (4 * v - 5)) :=
  Iff.rfl

/-- Equivalence reducing `leastOccurrenceConjecture` to pure minimality below $L_{4v - 5}$:
since $a(L_{4v - 5}) = v$ holds unconditionally for every $v \ge 2$, the conjecture holds if
and only if $a(N) \ne v$ for all $1 \le N < L_{4v - 5}$. -/
theorem leastOccurrenceConjecture_iff_forall_lt_ne :
    leastOccurrenceConjecture ↔
      ∀ v : ℕ, 2 ≤ v → ∀ N : ℕ, 1 ≤ N → N < Nat.lucas (4 * v - 5) → occCount N ≠ v := by
  rw [leastOccurrenceConjecture_def]
  refine forall₂_congr (fun v hv ↦ ?_)
  have hmem : Nat.lucas (4 * v - 5) ∈ {N : ℕ | 1 ≤ N ∧ occCount N = v} :=
    ⟨Nat.one_le_lucas _, occCount_lucas_four_mul_sub_five hv⟩
  constructor
  · rintro ⟨_, hlow⟩ N hN1 hlt hocc
    have hle : Nat.lucas (4 * v - 5) ≤ N := hlow ⟨hN1, hocc⟩
    omega
  · intro hmin
    refine ⟨hmem, fun N hN ↦ ?_⟩
    by_contra hnot_le
    exact hmin N hN.1 (by omega) hN.2

/-- For $v = 1$, the least positive integer $N$ with $a(N) = 1$ is $L_1 = 1$. -/
theorem isLeast_occCount_eq_one :
    IsLeast {N : ℕ | 1 ≤ N ∧ occCount N = 1} (Nat.lucas 1) := by
  rw [Nat.lucas_one]
  exact ⟨⟨le_rfl, occCount_one⟩, fun _ hN ↦ hN.1⟩

/-- `3` occurs exclusively in row `1`: $\mathcal{M}(3) = \{1\}$. -/
@[simp]
theorem rowSet_three : rowSet 3 = {1} := by
  ext m
  rw [mem_rowSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hm, hmem⟩
    rcases lt_trichotomy m 2 with hm1 | rfl | hm3
    · omega
    · exfalso
      obtain ⟨k, hk1, hk_eq⟩ := mem_row_iff.mp hmem
      rcases lt_trichotomy k 2 with hk_lt2 | rfl | hk_gt2
      · have : k = 1 := by omega
        subst this
        have : arrayEntry 2 1 = 2 := by
          rw [arrayEntry_apply, Nat.cast_one, one_mul, Real.goldenRatio_sq,
            Nat.floor_eq_iff (by positivity)]
          have hbounds := goldenRatio_bounds
          norm_num
          constructor <;> linarith
        omega
      · have : arrayEntry 2 2 = 5 := by
          rw [arrayEntry_apply, Real.goldenRatio_sq, Nat.floor_eq_iff (by positivity)]
          have hbounds := goldenRatio_bounds
          norm_num
          constructor <;> linarith
        omega
      · have hlt : arrayEntry 2 2 < arrayEntry 2 k :=
          arrayEntry_strictMono (by omega : 1 ≤ 2) hk_gt2
        have : arrayEntry 2 2 = 5 := by
          rw [arrayEntry_apply, Real.goldenRatio_sq, Nat.floor_eq_iff (by positivity)]
          have hbounds := goldenRatio_bounds
          norm_num
          constructor <;> linarith
        omega
    · exfalso
      have hφ3 : ((3 : ℕ) : ℝ) + 1 ≤ Real.goldenRatio ^ m := by
        have hbounds := goldenRatio_bounds
        have hpow2 : (2.6 : ℝ) ≤ Real.goldenRatio ^ 2 := by nlinarith
        have hpow3 : (4 : ℝ) ≤ Real.goldenRatio ^ 3 := by
          rw [show Real.goldenRatio ^ 3 = Real.goldenRatio ^ 2 * Real.goldenRatio by ring]
          nlinarith
        have hmono : Real.goldenRatio ^ 3 ≤ Real.goldenRatio ^ m :=
          pow_le_pow_right₀ Real.one_lt_goldenRatio.le (by omega)
        norm_num
        linarith
      exact notMem_row_of_add_one_le_pow hφ3 hmem
  · rintro rfl
    refine ⟨le_rfl, ?_⟩
    have hfl : arrayEntry 1 2 = 3 := by
      rw [arrayEntry_apply, pow_one, Nat.floor_eq_iff (by positivity)]
      have hbounds := goldenRatio_bounds
      norm_num
      constructor <;> linarith
    have hmem := arrayEntry_mem_row 1 (by omega : 1 ≤ 2)
    rwa [hfl] at hmem

/-- `occCount 3 = 1`. -/
@[simp]
theorem occCount_three : occCount 3 = 1 := by
  rw [occCount_def, rowSet_three, Set.ncard_singleton]

/-- Verification of the $v = 2$ base case of `leastOccurrenceConjecture`: the least positive
integer $N$ with $a(N) = 2$ is $L_3 = 4$. -/
theorem isLeast_occCount_eq_two :
    IsLeast {N : ℕ | 1 ≤ N ∧ occCount N = 2} (Nat.lucas (4 * 2 - 5)) := by
  have hL3 : Nat.lucas (4 * 2 - 5) = 4 := by
    have h3 : (4 * 2 - 5 : ℕ) = 3 := by omega
    rw [h3]
    simp only [Nat.lucas_add_two, Nat.lucas_one]
    norm_num
  rw [hL3]
  refine ⟨⟨by omega, ?_⟩, ?_⟩
  · have hL3' : Nat.lucas 3 = 4 := by
      simp only [Nat.lucas_add_two, Nat.lucas_one]
      norm_num
    simpa [hL3'] using occCount_lucas_four_mul_sub_five (v := 2) le_rfl
  · rintro N ⟨hN1, hocc2⟩
    by_contra hlt
    have hcases : N = 1 ∨ N = 2 ∨ N = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · simp [occCount_one] at hocc2
    · simp [occCount_two] at hocc2
    · simp [occCount_three] at hocc2

end OpenConjecture

end Papers.arxiv_2610_05776
