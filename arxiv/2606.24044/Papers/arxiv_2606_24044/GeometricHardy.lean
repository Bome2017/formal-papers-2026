module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludovick Bouthat, Pierre-Olivier Parisé,
   "Weighted Hardy Inequalities for Nested Averages", arXiv:2606.24044 (v1),
   https://arxiv.org/abs/2606.24044. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24044.Characterization
public import Papers.arxiv_2606_24044.LocalSufficiency
public import Mathlib.MeasureTheory.Measure.Count

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Geometric Hardy Inequalities: Characterization Bound and Sharp Local Sufficiency

Formalization under standard Lean axioms of the geometric partition of `ℕ+` for integer base
`b ≥ 2` and both geometric Hardy inequality derivations in the paper:

1. **Muckenhoupt–Bradley characterization bound**: for `p = q = 2`, `X = ℕ+` with counting
   measure, geometric blocks `X_0 = {1, ..., b}` and `X_{n+1} = {b^{n+1} + 1, ..., b^{n+2}}`,
   `b_n ≡ 1`, `m ≡ 1`, and `M_n = b^{(n+1)/2}`, evaluates `β = √(b / (b - 1))` and deduces the
   measure-level bound with constant `2 √(b / (b - 1))` and the squared-norm series bound with
   constant `4b / (b - 1)`.
2. **Sharp local sufficiency bound**: evaluates the local difference expression at `n = 0` to
   `1 - 1 / (2 √(b - 1))` and at `n + 1` to `(√b - 1) / √(b - 1)`, establishes the uniform lower
   bound `(√b - 1) / √(b - 1)`, and recovers the sharp squared-norm series constant
   `(√b + 1) / (√b - 1) < 4b / (b - 1)`.

## Main declarations

- `Papers.«arxiv-2606.24044».geomPartition`: geometric partition of `ℕ+` with base `b`, together
  with `geomPartition_pairwiseDisjoint`, `geomPartition_iUnion`, `geomPartition_card`, and
  `nestedUnion_geomPartition`.
- `Papers.«arxiv-2606.24044».geometric_hardy_charac_example`,
  `Papers.«arxiv-2606.24044».geometric_hardy_charac_series_le`,
  `Papers.«arxiv-2606.24044».geometric_hardy_charac_finset_series_le`: Muckenhoupt–Bradley
  characterization bound with squared-series constant `4b / (b - 1)`.
- `Papers.«arxiv-2606.24044».localConditionExpr_geomPartition_zero`,
  `Papers.«arxiv-2606.24044».localConditionExpr_geomPartition_succ`,
  `Papers.«arxiv-2606.24044».geometric_hardy_local_example`,
  `Papers.«arxiv-2606.24044».geometric_hardy_local_series_le`,
  `Papers.«arxiv-2606.24044».geometric_hardy_local_finset_series_le`: sharp local-condition
  evaluation and squared-series bound `(√b + 1) / (√b - 1)`.
- `Papers.«arxiv-2606.24044».geometric_hardy_sharp_lt_charac`: strict comparison
  `(√b + 1) / (√b - 1) < 4b / (b - 1)` for `b ≥ 2`.

## Source correspondence

- `arXiv:2606.24044v1`:
  Section 2, Example 2 and Section 3, Particular Case 2 (geometric Hardy inequality).
-/

public section

namespace Papers.arxiv_2606_24044

open Filter MeasureTheory Set
open scoped ENNReal Topology

private lemma conjExponent_two : ENNReal.conjExponent 2 = 2 := by
  simp only [ENNReal.conjExponent]
  rw [show (2 : ℝ≥0∞) - 1 = 1 by norm_cast, inv_one]
  norm_num

private lemma setIntegral_finset_count {X : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (s : Finset X) (f : X → ℂ) :
    ∫ x in (s : Set X), f x ∂Measure.count = ∑ x ∈ s, f x := by
  have hint : IntegrableOn f (s : Set X) Measure.count := by
    refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, MeasureTheory.lintegral_finset s (fun x ↦ ‖f x‖ₑ)]
    exact ENNReal.sum_lt_top.mpr fun x _ ↦ by simp [eNorm_lt_top]
  rw [MeasureTheory.setIntegral_finset s hint]
  simp [Measure.real]

private lemma summable_and_tsum_le_of_tsum_ofReal_le {ι : Type*} {g : ι → ℝ} {R : ℝ}
    (hg : ∀ i, 0 ≤ g i) (hR : 0 ≤ R)
    (hle : ∑' i, ENNReal.ofReal (g i) ≤ ENNReal.ofReal R) :
    Summable g ∧ ∑' i, g i ≤ R := by
  have hfin (u : Finset ι) : ∑ i ∈ u, g i ≤ R := by
    refine (ENNReal.ofReal_le_ofReal_iff hR).mp ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hg i]
    exact (sum_le_tsum u).trans hle
  exact ⟨summable_of_sum_le hg hfin, Real.tsum_le_of_sum_le hg hfin⟩

/-! ### Geometric Partition of `ℕ+` -/

/-- Geometric partition of `ℕ+` for integer base `b`: `X_0 = {1, ..., b}` and
`X_{n+1} = {b^{n+1} + 1, ..., b^{n+2}}`. -/
def geomPartition (b : ℕ) (n : ℕ) : Set ℕ+ :=
  if n = 0 then {k : ℕ+ | (k : ℕ) ≤ b}
  else {k : ℕ+ | b ^ n < (k : ℕ) ∧ (k : ℕ) ≤ b ^ (n + 1)}

/-- Explicit unfolding formula for `geomPartition`. -/
theorem geomPartition_def (b : ℕ) (n : ℕ) :
    geomPartition b n =
      if n = 0 then {k : ℕ+ | (k : ℕ) ≤ b}
      else {k : ℕ+ | b ^ n < (k : ℕ) ∧ (k : ℕ) ≤ b ^ (n + 1)} := by
  rfl

/-- For integer base `b ≥ 2`, the blocks `geomPartition b n` are pairwise disjoint. -/
theorem geomPartition_pairwiseDisjoint {b : ℕ} (hb : 2 ≤ b) :
    Pairwise fun i j ↦ Disjoint (geomPartition b i) (geomPartition b j) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro k hki hkj
  rcases eq_or_ne i 0 with rfl | hi0 <;> rcases eq_or_ne j 0 with rfl | hj0
  · exact hij rfl
  · simp only [geomPartition_def, ↓reduceIte, hj0, mem_ofPred] at hki hkj
    have hpow : b ≤ b ^ j := Nat.le_self_pow hj0 b
    omega
  · simp only [geomPartition_def, hi0, ↓reduceIte, mem_ofPred] at hki hkj
    have hpow : b ≤ b ^ i := Nat.le_self_pow hi0 b
    omega
  · simp only [geomPartition_def, hi0, hj0, ↓reduceIte, mem_ofPred] at hki hkj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hpow : b ^ (i + 1) ≤ b ^ j := Nat.pow_le_pow_right (by omega) hlt
      omega
    · have hpow : b ^ (j + 1) ≤ b ^ i := Nat.pow_le_pow_right (by omega) hgt
      omega

/-- For integer base `b ≥ 2`, the blocks `geomPartition b n` cover `ℕ+`. -/
theorem geomPartition_iUnion {b : ℕ} (hb : 2 ≤ b) : ⋃ n : ℕ, geomPartition b n = univ := by
  have hb1 : 1 < b := by omega
  ext k
  simp only [mem_iUnion, mem_univ, iff_true]
  by_cases hk : (k : ℕ) ≤ b
  · exact ⟨0, by simp [geomPartition_def, hk]⟩
  · push Not at hk
    classical
    let S : Set ℕ := {m : ℕ | (k : ℕ) ≤ b ^ m}
    have hSne : S.Nonempty := ⟨k, (Nat.lt_pow_self hb1).le⟩
    let m := Nat.find hSne
    have hm_spec : (k : ℕ) ≤ b ^ m := Nat.find_spec hSne
    have hm0 : m ≠ 0 := by
      intro hm_zero
      have hk1 : 1 ≤ (k : ℕ) := k.pos
      rw [hm_zero, pow_zero] at hm_spec
      omega
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    rw [hn] at hm_spec
    have hn_lt : b ^ n < (k : ℕ) := by
      by_contra! hle
      exact Nat.find_min hSne (by change n < m; omega) hle
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp only [pow_one] at hm_spec
      omega
    exact ⟨n, by simp [geomPartition_def, hn0, hn_lt, hm_spec]⟩

/-- Counting measure of the `n`-th geometric block `geomPartition b n`: `b` for `n = 0` and
`b^{n+1} - b^n` for `n ≥ 1`. -/
theorem geomPartition_card (b n : ℕ) :
    Measure.count (geomPartition b n) =
      if n = 0 then (b : ℝ≥0∞) else ((b ^ (n + 1) - b ^ n : ℕ) : ℝ≥0∞) := by
  let g : ℕ → ℕ+ := fun j ↦ ⟨max j 1, by positivity⟩
  have hfin (m : ℕ) : {k : ℕ+ | (k : ℕ) ≤ m} = ((Finset.Icc 1 m).image g : Set ℕ+) := by
    ext k
    rw [mem_ofPred, Finset.mem_coe, Finset.mem_image]
    constructor
    · intro hk
      refine ⟨k, Finset.mem_Icc.mpr ⟨k.pos, hk⟩, PNat.eq ?_⟩
      simp [g, Nat.max_eq_left k.pos]
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
      simpa [g, Nat.max_eq_left hj1] using hjm
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [geomPartition_def, ↓reduceIte, hfin b]
    rw [Measure.count_apply_finset, Finset.card_image_of_injOn]
    · simp
    · intro i hi j hj hij
      have hi1 : 1 ≤ i := (Finset.mem_coe.mp hi |> Finset.mem_Icc.mp).1
      have hj1 : 1 ≤ j := (Finset.mem_coe.mp hj |> Finset.mem_Icc.mp).1
      have hval := congrArg PNat.val hij
      simpa [g, Nat.max_eq_left hi1, Nat.max_eq_left hj1] using hval
  · simp only [geomPartition_def, hn0, ↓reduceIte]
    have hset : {k : ℕ+ | b ^ n < (k : ℕ) ∧ (k : ℕ) ≤ b ^ (n + 1)} =
        ((Finset.Ioc (b ^ n) (b ^ (n + 1))).image g : Set ℕ+) := by
      ext k
      rw [mem_ofPred, Finset.mem_coe, Finset.mem_image]
      constructor
      · intro ⟨h1, h2⟩
        refine ⟨k, Finset.mem_Ioc.mpr ⟨h1, h2⟩, PNat.eq ?_⟩
        simp [g, Nat.max_eq_left k.pos]
      · rintro ⟨j, hj, rfl⟩
        obtain ⟨hj1, hj2⟩ := Finset.mem_Ioc.mp hj
        have hjpos : 1 ≤ j := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hj1)
        simpa [g, Nat.max_eq_left hjpos] using ⟨hj1, hj2⟩
    rw [hset, Measure.count_apply_finset, Finset.card_image_of_injOn]
    · simp
    · intro i hi j hj hij
      have hi1 : 1 ≤ i := Nat.succ_le_of_lt
        (lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_coe.mp hi |> Finset.mem_Ioc.mp).1)
      have hj1 : 1 ≤ j := Nat.succ_le_of_lt
        (lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_coe.mp hj |> Finset.mem_Ioc.mp).1)
      have hval := congrArg PNat.val hij
      simpa [g, Nat.max_eq_left hi1, Nat.max_eq_left hj1] using hval

/-- Cumulative union of the first `n + 1` geometric blocks:
`nestedUnion (geomPartition b) n = {k : ℕ+ | k ≤ b^{n+1}}`. -/
theorem nestedUnion_geomPartition {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    nestedUnion (geomPartition b) n = {k : ℕ+ | (k : ℕ) ≤ b ^ (n + 1)} := by
  induction n with
  | zero =>
    ext k
    simp [nestedUnion_def, geomPartition_def]
  | succ n ih =>
    have hsplit : nestedUnion (geomPartition b) (n + 1) =
        nestedUnion (geomPartition b) n ∪ geomPartition b (n + 1) := by
      ext k
      simp only [nestedUnion_def, mem_iUnion, mem_union, Finset.mem_Iic, Nat.le_succ_iff]
      constructor
      · rintro ⟨j, hj | rfl, hkj⟩
        · exact Or.inl ⟨j, hj, hkj⟩
        · exact Or.inr hkj
      · rintro (⟨j, hj, hkj⟩ | hkn)
        · exact ⟨j, Or.inl hj, hkj⟩
        · exact ⟨n + 1, Or.inr rfl, hkn⟩
    rw [hsplit, ih, geomPartition_def]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    ext k
    simp only [mem_union, mem_ofPred]
    constructor
    · rintro (hle | ⟨_, hle⟩)
      · exact hle.trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
      · exact hle
    · intro hle
      by_cases h : (k : ℕ) ≤ b ^ (n + 1)
      · exact Or.inl h
      · exact Or.inr ⟨by omega, hle⟩

private lemma pnat_series_le_of_norm_bound {b : ℕ} (hb : 2 ≤ b) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ f : ℕ+ → ℂ,
      eHardyMeasureLHS Measure.count (geomPartition b) 1
        (fun n ↦ ENNReal.ofReal ((b : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2))) 2 (fun _ ↦ 1) f ≤
        ENNReal.ofReal C * eLpNorm f 2 Measure.count)
    {a : ℕ+ → ℂ} (hsumm : Summable fun n : ℕ+ ↦ ‖a n‖ ^ 2) :
    Summable (fun k : ℕ ↦
      (1 / ((b : ℝ) ^ (k + 1))) *
        ‖∫ n in nestedUnion (geomPartition b) k, a n ∂Measure.count‖ ^ 2) ∧
    ∑' k : ℕ,
      (1 / ((b : ℝ) ^ (k + 1))) *
        ‖∫ n in nestedUnion (geomPartition b) k, a n ∂Measure.count‖ ^ 2 ≤
      C ^ 2 * ∑' n : ℕ+, ‖a n‖ ^ 2 := by
  have hb_real : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb_pos : (0 : ℝ) < b := by linarith
  let X_set : ℕ → Set ℕ+ := geomPartition b
  let M : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal ((b : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2))
  let m : ℕ+ → ℂ := fun _ ↦ 1
  have hex := hbound a
  have h2ne : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hRHS : eLpNorm a 2 Measure.count ^ (2 : ℝ) = ENNReal.ofReal (∑' n : ℕ+, ‖a n‖ ^ 2) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) h2ne
      Measurable.of_discrete.aestronglyMeasurable, ENNReal.toReal_ofNat,
      ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one,
      MeasureTheory.lintegral_count,
      ENNReal.ofReal_tsum_of_nonneg (fun n ↦ sq_nonneg ‖a n‖) hsumm]
    refine tsum_congr fun n ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      Real.rpow_two]
  have hLHS : eHardyMeasureLHS Measure.count X_set 1 M 2 m a ^ (2 : ℝ) =
      ∑' k : ℕ, ENNReal.ofReal ((1 / ((b : ℝ) ^ (k + 1))) *
        ‖∫ n in nestedUnion (geomPartition b) k, a n ∂Measure.count‖ ^ 2) := by
    rw [eHardyMeasureLHS_def, weightedSeqELpNorm_of_ne_top _ _ h2ne, ENNReal.toReal_ofNat,
      ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
    refine tsum_congr fun k ↦ ?_
    have hm_int : ∫ n in nestedUnion X_set k, m n * a n ∂Measure.count =
        ∫ n in nestedUnion (geomPartition b) k, a n ∂Measure.count := by
      simp [X_set, m]
    have hM_inv_sq : ((M k)⁻¹) ^ (2 : ℝ) = ENNReal.ofReal (1 / ((b : ℝ) ^ (k + 1))) := by
      have hrpos : 0 < (b : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) := Real.rpow_pos_of_pos hb_pos _
      simp only [M]
      rw [← ENNReal.ofReal_inv_of_pos hrpos,
        ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hrpos.le) (by norm_num),
        Real.inv_rpow hrpos.le, ← Real.rpow_mul hb_pos.le,
        div_mul_cancel₀ _ (by norm_num), Real.rpow_natCast, one_div]
    simp only [Pi.one_apply, one_mul, hm_int,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), hM_inv_sq]
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      Real.rpow_two, ← ENNReal.ofReal_mul (by positivity)]
  have hpow_le := ENNReal.rpow_le_rpow hex (by norm_num : (0 : ℝ) ≤ 2)
  have hconst_sq : ENNReal.ofReal C ^ (2 : ℝ) = ENNReal.ofReal (C ^ 2) := by
    rw [ENNReal.ofReal_rpow_of_nonneg hC (by norm_num), Real.rpow_two]
  rw [hLHS, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), hconst_sq, hRHS,
    ← ENNReal.ofReal_mul (sq_nonneg C)] at hpow_le
  exact summable_and_tsum_le_of_tsum_ofReal_le
    (fun k ↦ mul_nonneg (by positivity) (sq_nonneg _))
    (mul_nonneg (sq_nonneg C) (tsum_nonneg fun n ↦ sq_nonneg _)) hpow_le

private lemma finset_series_le_of_pnat_series_le {b : ℕ} (hb : 2 ≤ b) {K : ℝ}
    (hpnat : ∀ {aP : ℕ+ → ℂ}, Summable (fun n : ℕ+ ↦ ‖aP n‖ ^ 2) →
      Summable (fun k : ℕ ↦
        (1 / ((b : ℝ) ^ (k + 1))) *
          ‖∫ n in nestedUnion (geomPartition b) k, aP n ∂Measure.count‖ ^ 2) ∧
      ∑' k : ℕ,
        (1 / ((b : ℝ) ^ (k + 1))) *
          ‖∫ n in nestedUnion (geomPartition b) k, aP n ∂Measure.count‖ ^ 2 ≤
        K * ∑' n : ℕ+, ‖aP n‖ ^ 2)
    {a : ℕ → ℂ} (hsumm : Summable fun n : ℕ ↦ ‖a (n + 1)‖ ^ 2) :
    Summable (fun k : ℕ ↦
      (1 / ((b : ℝ) ^ (k + 1))) * ‖∑ j ∈ Finset.Icc 1 (b ^ (k + 1)), a j‖ ^ 2) ∧
    ∑' k : ℕ, (1 / ((b : ℝ) ^ (k + 1))) * ‖∑ j ∈ Finset.Icc 1 (b ^ (k + 1)), a j‖ ^ 2 ≤
      K * ∑' n : ℕ, ‖a (n + 1)‖ ^ 2 := by
  let e : ℕ ≃ ℕ+ :=
    { toFun := fun m ↦ ⟨m + 1, Nat.succ_pos m⟩
      invFun := fun n ↦ (n : ℕ) - 1
      left_inv := fun m ↦ Nat.add_sub_cancel m 1
      right_inv := fun n ↦ PNat.eq (Nat.sub_add_cancel n.pos) }
  let aP : ℕ+ → ℂ := fun n ↦ a (n : ℕ)
  have hsumm_P : Summable fun n : ℕ+ ↦ ‖aP n‖ ^ 2 :=
    (e.summable_iff (f := fun n : ℕ+ ↦ ‖aP n‖ ^ 2)).mp hsumm
  have htsum_P : ∑' n : ℕ+, ‖aP n‖ ^ 2 = ∑' m : ℕ, ‖a (m + 1)‖ ^ 2 :=
    (e.tsum_eq (fun n : ℕ+ ↦ ‖aP n‖ ^ 2)).symm
  have hint_eq (k : ℕ) :
      ∫ n in nestedUnion (geomPartition b) k, aP n ∂Measure.count =
        ∑ j ∈ Finset.Icc 1 (b ^ (k + 1)), a j := by
    let g : ℕ → ℕ+ := fun j ↦ ⟨max j 1, by positivity⟩
    let s : Finset ℕ+ := (Finset.Icc 1 (b ^ (k + 1))).image g
    have hset : nestedUnion (geomPartition b) k = (s : Set ℕ+) := by
      rw [nestedUnion_geomPartition hb k]
      ext n
      rw [mem_ofPred, Finset.mem_coe, Finset.mem_image]
      constructor
      · intro hn
        exact ⟨n, Finset.mem_Icc.mpr ⟨n.pos, hn⟩, PNat.eq (by simp [g, Nat.max_eq_left n.pos])⟩
      · rintro ⟨j, hj, rfl⟩
        obtain ⟨hj1, hjb⟩ := Finset.mem_Icc.mp hj
        simpa [g, Nat.max_eq_left hj1] using hjb
    rw [hset, setIntegral_finset_count, Finset.sum_image]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      simp [aP, g, Nat.max_eq_left hj1]
    · intro i hi j hj hij
      have hi1 : 1 ≤ i := (Finset.mem_coe.mp hi |> Finset.mem_Icc.mp).1
      have hj1 : 1 ≤ j := (Finset.mem_coe.mp hj |> Finset.mem_Icc.mp).1
      have hval := congrArg PNat.val hij
      simpa [g, Nat.max_eq_left hi1, Nat.max_eq_left hj1] using hval
  obtain ⟨hs, hle⟩ := hpnat hsumm_P
  simp_rw [hint_eq, htsum_P] at hs hle
  exact ⟨hs, hle⟩

private lemma weightSeq_geomPartition_two {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    weightSeq Measure.count (geomPartition b) (fun _ : ℕ+ ↦ (1 : ℂ)) 2 k =
      if k = 0 then ENNReal.ofReal (Real.sqrt b)
      else ENNReal.ofReal ((b : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt ((b : ℝ) - 1)) := by
  have hb_real : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb_pos : (0 : ℝ) < b := by linarith
  have hb_sub : (0 : ℝ) < (b : ℝ) - 1 := by linarith
  have h2ne : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  rw [weightSeq_def, conjExponent_two, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) h2ne
    Measurable.of_discrete.aestronglyMeasurable]
  simp only [eNorm_one, ENNReal.one_rpow, ENNReal.toReal_ofNat, setLIntegral_const,
    one_mul, geomPartition_card b k]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [↓reduceIte]
    rw [← ENNReal.ofReal_natCast b,
      ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg b) (by norm_num), Real.sqrt_eq_rpow]
  · simp only [hk0, ↓reduceIte]
    have hle : b ^ k ≤ b ^ (k + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
    have hfactor : (b : ℝ) ^ (k + 1) - (b : ℝ) ^ k = (b : ℝ) ^ k * ((b : ℝ) - 1) := by ring
    rw [← ENNReal.ofReal_natCast, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, hfactor,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    congr 1
    rw [Real.mul_rpow (pow_nonneg hb_pos.le k) hb_sub.le,
      ← Real.rpow_natCast (b : ℝ) k, ← Real.rpow_mul hb_pos.le,
      ← Real.sqrt_eq_rpow ((b : ℝ) - 1)]
    ring_nf

/-! ### Section 2, Example 2: Geometric Hardy Bound via Characterization -/

/-- For integer `b ≥ 2`, `p = q = 2`, `X = ℕ+` with counting measure, geometric blocks
`geomPartition b`, `b_n ≡ 1`, `m ≡ 1`, and `M_n = b^{(n+1)/2}`, the Muckenhoupt–Bradley constant
equals `√(b / (b - 1))`, and the nested-average Hardy bound holds with constant
`2 √(b / (b - 1))`. -/
theorem geometric_hardy_charac_example {b : ℕ} (hb : 2 ≤ b) :
    let X_set : ℕ → Set ℕ+ := geomPartition b
    let M : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal ((b : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2))
    let m : ℕ+ → ℂ := fun _ ↦ 1
    weightBradleyConst Measure.count X_set 1 M 2 2 m =
      ENNReal.ofReal (Real.sqrt ((b : ℝ) / ((b : ℝ) - 1))) ∧
    ∀ f : ℕ+ → ℂ,
      eHardyMeasureLHS Measure.count X_set 1 M 2 m f ≤
        ENNReal.ofReal (2 * Real.sqrt ((b : ℝ) / ((b : ℝ) - 1))) *
          eLpNorm f 2 Measure.count := by
  intro X_set M m
  have hb_real : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb_pos : (0 : ℝ) < b := by linarith
  have hb_sub : (0 : ℝ) < (b : ℝ) - 1 := by linarith
  have h2ne : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hw_sq (k : ℕ) : weightSeq Measure.count X_set m 2 k ^ (2 : ℝ) =
      if k = 0 then (b : ℝ≥0∞) else ((b ^ (k + 1) - b ^ k : ℕ) : ℝ≥0∞) := by
    rw [weightSeq_def, conjExponent_two, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) h2ne
      Measurable.of_discrete.aestronglyMeasurable]
    simp only [m, eNorm_one, ENNReal.one_rpow, ENNReal.toReal_ofNat, one_div,
      ← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one,
      setLIntegral_const, one_mul]
    exact geomPartition_card b k
  have hrange (N : ℕ) : Finset.Iic N = Finset.range (N + 1) := by
    ext k
    simp
  have hsum_w (N : ℕ) :
      ∑ k ∈ Finset.Iic N, weightSeq Measure.count X_set m 2 k ^ (2 : ℝ) =
        ((b ^ (N + 1) : ℕ) : ℝ≥0∞) := by
    induction N with
    | zero =>
      rw [hrange 0, Finset.sum_range_one, hw_sq 0]
      simp
    | succ N ih =>
      rw [hrange (N + 1), Finset.sum_range_succ, ← hrange N, ih, hw_sq (N + 1)]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hle : b ^ (N + 1) ≤ b ^ (N + 2) := Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
      rw [← Nat.cast_add, Nat.add_sub_cancel' hle]
  have hM_sq (n : ℕ) : M n ^ (2 : ℝ) = ((b ^ (n + 1) : ℕ) : ℝ≥0∞) := by
    simp only [M]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hb_pos.le _) (by norm_num),
      ← Real.rpow_mul hb_pos.le, div_mul_cancel₀ _ (by norm_num)]
    norm_cast
  have htail (N : ℕ) :
      ∑' n : ℕ, (if N ≤ n then (1 : ℝ≥0∞) / M n ^ (2 : ℝ) else 0) =
        ENNReal.ofReal ((b : ℝ) / (((b : ℝ) - 1) * (b ^ (N + 1) : ℕ))) := by
    have hshift : ∑' n : ℕ, (if N ≤ n then (1 : ℝ≥0∞) / M n ^ (2 : ℝ) else 0) =
        ∑' k : ℕ, ((b : ℝ≥0∞)⁻¹) ^ ((N + 1) + k) := by
      rw [← (add_left_injective N).tsum_eq ?_]
      · refine tsum_congr fun k ↦ ?_
        have hle : N ≤ k + N := Nat.le_add_left N k
        simp only [hle, ↓reduceIte, hM_sq, one_div, Nat.cast_pow, ENNReal.inv_pow]
        ring_nf
      · intro n hn
        rw [Function.mem_support] at hn
        have hge : N ≤ n := by
          by_contra hlt
          exact hn (ite_eq_right_iff.mpr fun h ↦ absurd h hlt)
        exact ⟨n - N, Nat.sub_add_cancel hge⟩
    rw [hshift]
    simp_rw [pow_add ((b : ℝ≥0∞)⁻¹) (N + 1), ENNReal.tsum_mul_left]
    have hgeom : ∑' k : ℕ, ((b : ℝ≥0∞)⁻¹) ^ k =
        ENNReal.ofReal ((b : ℝ) / ((b : ℝ) - 1)) := by
      rw [ENNReal.tsum_geometric]
      have h1b : (1 : ℝ≥0∞) - (b : ℝ≥0∞)⁻¹ = ENNReal.ofReal (((b : ℝ) - 1) / b) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_natCast b,
          ← ENNReal.ofReal_inv_of_pos hb_pos,
          ← ENNReal.ofReal_sub _ (inv_nonneg.mpr hb_pos.le)]
        congr 1
        field_simp [hb_pos.ne']
      rw [h1b, ← ENNReal.ofReal_inv_of_pos (div_pos hb_sub hb_pos), inv_div]
    rw [hgeom, ← ENNReal.ofReal_natCast b, ← ENNReal.ofReal_inv_of_pos hb_pos,
      ← ENNReal.ofReal_pow (inv_nonneg.mpr hb_pos.le),
      ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hb_pos.le) _)]
    congr 1
    rw [inv_pow]
    push_cast
    field_simp [hb_pos.ne', hb_sub.ne']
  have hB_eq : weightBradleyConst Measure.count X_set 1 M 2 2 m =
      ENNReal.ofReal (Real.sqrt ((b : ℝ) / ((b : ℝ) - 1))) := by
    rw [weightBradleyConst_eq_tsum Measure.count X_set (b := 1) (M := M)
      (fun _ ↦ ⟨zero_lt_one, ENNReal.one_lt_top⟩) (by norm_num) le_rfl h2ne h2ne m]
    have hN_eq (N : ℕ) :
        (∑' n : ℕ, if N ≤ n then (1 : ℝ≥0∞) / M n ^ (2 : ℝ≥0∞).toReal else 0) ^
            (1 / (2 : ℝ≥0∞).toReal) *
          (∑ k ∈ Finset.Iic N,
            weightSeq Measure.count X_set m 2 k ^ (ENNReal.conjExponent 2).toReal /
              (1 : ℝ≥0∞) ^ ((ENNReal.conjExponent 2).toReal / (2 : ℝ≥0∞).toReal)) ^
            (1 / (ENNReal.conjExponent 2).toReal) =
        ENNReal.ofReal (Real.sqrt ((b : ℝ) / ((b : ℝ) - 1))) := by
      simp only [conjExponent_two, ENNReal.toReal_ofNat, ENNReal.one_rpow, div_one,
        htail N, hsum_w N]
      have hpow_pos : (0 : ℝ) < ((b ^ (N + 1) : ℕ) : ℝ) := by positivity
      rw [← ENNReal.ofReal_natCast (b ^ (N + 1)),
        ENNReal.ofReal_rpow_of_nonneg (div_nonneg hb_pos.le
          (mul_nonneg hb_sub.le hpow_pos.le)) (by norm_num),
        ENNReal.ofReal_rpow_of_pos hpow_pos,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg
          (div_nonneg hb_pos.le (mul_nonneg hb_sub.le hpow_pos.le)) _),
        Real.sqrt_eq_rpow, ← Real.mul_rpow (div_nonneg hb_pos.le
          (mul_nonneg hb_sub.le hpow_pos.le)) hpow_pos.le]
      congr 2
      field_simp [hb_sub.ne', hpow_pos.ne']
    simp_rw [Pi.one_apply, hN_eq]
    exact ciSup_const
  refine ⟨hB_eq, fun f ↦ ?_⟩
  have hfac2 : discreteHardyFactor 2 2 = 2 :=
    (discreteHardyFactor_eq_two_iff (by norm_num) le_rfl).mpr ⟨rfl, rfl⟩
  have hprod_eq : discreteHardyFactor 2 2 * weightBradleyConst Measure.count X_set 1 M 2 2 m =
      ENNReal.ofReal (2 * Real.sqrt ((b : ℝ) / ((b : ℝ) - 1))) := by
    rw [hfac2, hB_eq, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
  rw [← hprod_eq]
  refine (cor_charac_b_one Measure.count (by norm_num) le_rfl
    (fun _ ↦ MeasurableSet.of_discrete) (geomPartition_pairwiseDisjoint hb)
    (geomPartition_iUnion hb) M (fun n ↦ ?_)
    Measurable.of_discrete.aestronglyMeasurable).2.2
    (by rw [hB_eq]; exact ENNReal.ofReal_lt_top) f Measurable.of_discrete.aestronglyMeasurable
  exact ⟨ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hb_pos _), ENNReal.ofReal_lt_top⟩

/-- Squared-norm series geometric Hardy bound on `ℕ+` deduced from the general characterization:
for integer `b ≥ 2` and an `ℓ^2` sequence `a : ℕ+ → ℂ`,
`∑' k, b^{-(k+1)} ‖∫_{X^{(k)}} a d#‖^2 ≤ (4b / (b - 1)) ∑' n, ‖a n‖^2`. -/
theorem geometric_hardy_charac_series_le {b : ℕ} (hb : 2 ≤ b) {a : ℕ+ → ℂ}
    (hsumm : Summable fun n : ℕ+ ↦ ‖a n‖ ^ 2) :
    Summable (fun k : ℕ ↦
      (1 / ((b : ℝ) ^ (k + 1))) *
        ‖∫ n in nestedUnion (geomPartition b) k, a n ∂Measure.count‖ ^ 2) ∧
    ∑' k : ℕ,
      (1 / ((b : ℝ) ^ (k + 1))) *
        ‖∫ n in nestedUnion (geomPartition b) k, a n ∂Measure.count‖ ^ 2 ≤
      (4 * (b : ℝ) / ((b : ℝ) - 1)) * ∑' n : ℕ+, ‖a n‖ ^ 2 := by
  have hb_real : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb_pos : (0 : ℝ) < b := by linarith
  have hb_sub : (0 : ℝ) < (b : ℝ) - 1 := by linarith
  obtain ⟨hs, hle⟩ := pnat_series_le_of_norm_bound hb (by positivity)
    (geometric_hardy_charac_example hb).2 hsumm
  have hsq : (2 * Real.sqrt ((b : ℝ) / ((b : ℝ) - 1))) ^ 2 = 4 * (b : ℝ) / ((b : ℝ) - 1) := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hb_pos.le hb_sub.le)]
    ring
  rw [hsq] at hle
  exact ⟨hs, hle⟩

/-- Explicit finite-sum geometric Hardy bound deduced from the general characterization: for
integer `b ≥ 2` and a complex sequence `a : ℕ → ℂ` with `∑' n, ‖a (n + 1)‖^2 < ∞`,
`∑' k, (1 / b^{k+1}) ‖∑_{j=1}^{b^{k+1}} a j‖^2 ≤ (4b / (b - 1)) ∑' n, ‖a (n + 1)‖^2`. -/
theorem geometric_hardy_charac_finset_series_le {b : ℕ} (hb : 2 ≤ b) {a : ℕ → ℂ}
    (hsumm : Summable fun n : ℕ ↦ ‖a (n + 1)‖ ^ 2) :
    Summable (fun k : ℕ ↦
      (1 / ((b : ℝ) ^ (k + 1))) * ‖∑ j ∈ Finset.Icc 1 (b ^ (k + 1)), a j‖ ^ 2) ∧
    ∑' k : ℕ, (1 / ((b : ℝ) ^ (k + 1))) * ‖∑ j ∈ Finset.Icc 1 (b ^ (k + 1)), a j‖ ^ 2 ≤
      (4 * (b : ℝ) / ((b : ℝ) - 1)) * ∑' n : ℕ, ‖a (n + 1)‖ ^ 2 :=
  finset_series_le_of_pnat_series_le hb (fun h ↦ geometric_hardy_charac_series_le hb h) hsumm

/-! ### Section 3, Particular Case 2: Sharp Geometric Hardy Bound via Local Sufficiency -/

private lemma localGamma_geomPartition_two {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    localGamma Measure.count (geomPartition b) 1 2 2 (fun _ : ℕ+ ↦ (1 : ℂ)) k =
      if k = 0 then 1 / Real.sqrt b
      else 1 / ((b : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt ((b : ℝ) - 1)) := by
  have hb_real : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb_pos : (0 : ℝ) < b := by linarith
  have hb_sub : (0 : ℝ) < (b : ℝ) - 1 := by linarith
  rw [localGamma_eq_div, weightSeq_geomPartition_two hb k]
  simp only [Pi.one_apply, ENNReal.toReal_one, Real.one_rpow]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [ENNReal.toReal_ofReal (Real.sqrt_nonneg b)]
  · simp only [hk0, ↓reduceIte]
    rw [ENNReal.toReal_ofReal (by positivity)]

/-- At `n = 0`, the local difference expression for `geomPartition b` with `p = q = 2`, `b_n ≡ 1`,
`m ≡ 1`, and `M_n = b^{(n+1)/2}` evaluates to `1 - 1 / (2 √(b - 1))`. -/
theorem localConditionExpr_geomPartition_zero {b : ℕ} (hb : 2 ≤ b) :
    localConditionExpr Measure.count (geomPartition b) 1
      (fun n ↦ ENNReal.ofReal ((b : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2))) 2 2
      (fun _ : ℕ+ ↦ (1 : ℂ)) 0 =
    1 - 1 / (2 * Real.sqrt ((b : ℝ) - 1)) := by
  have hb_real : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb_pos : (0 : ℝ) < b := by linarith
  have hb_sub : (0 : ℝ) < (b : ℝ) - 1 := by linarith
  rw [localConditionExpr_zero, conjExponent_two, localGamma_geomPartition_two hb 0,
    localGamma_geomPartition_two hb 1]
  simp only [ENNReal.toReal_ofNat, Pi.one_apply, ENNReal.toReal_one, div_one, ↓reduceIte,
    one_ne_zero, zero_add, Nat.cast_one]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hb_pos.le _), ← Real.sqrt_eq_rpow]
  have hrb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb_pos).ne'
  have hrs : Real.sqrt ((b : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr hb_sub).ne'
  field_simp [hrb, hrs]
  ring

/-- At `n + 1`, the local difference expression for `geomPartition b` with `p = q = 2`, `b_n ≡ 1`,
`m ≡ 1`, and `M_n = b^{(n+1)/2}` evaluates identically to `(√b - 1) / √(b - 1)`. -/
theorem localConditionExpr_geomPartition_succ {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    localConditionExpr Measure.count (geomPartition b) 1
      (fun k ↦ ENNReal.ofReal ((b : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2))) 2 2
      (fun _ : ℕ+ ↦ (1 : ℂ)) (n + 1) =
    (Real.sqrt b - 1) / Real.sqrt ((b : ℝ) - 1) := by
  have hb_real : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb_pos : (0 : ℝ) < b := by linarith
  have hb_sub : (0 : ℝ) < (b : ℝ) - 1 := by linarith
  set A : ℝ := (b : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)
  have hA_pos : 0 < A := Real.rpow_pos_of_pos hb_pos _
  have hAn2 : (b : ℝ) ^ (((n + 1 + 1 : ℕ) : ℝ) / 2) = A * Real.sqrt b := by
    have hexp : (((n + 1 + 1 : ℕ) : ℝ) / 2) = (((n + 1 : ℕ) : ℝ) / 2) + 1 / 2 := by
      push_cast
      ring
    rw [hexp, Real.rpow_add hb_pos, ← Real.sqrt_eq_rpow]
  rw [localConditionExpr_succ, conjExponent_two, localGamma_geomPartition_two hb (n + 1),
    localGamma_geomPartition_two hb (n + 1 + 1)]
  simp only [ENNReal.toReal_ofNat, Pi.one_apply, ENNReal.toReal_one, div_one, Nat.succ_ne_zero,
    ↓reduceIte, ENNReal.toReal_ofReal (Real.rpow_nonneg hb_pos.le _)]
  rw [hAn2]
  have hrb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb_pos).ne'
  have hrs : Real.sqrt ((b : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr hb_sub).ne'
  field_simp [hA_pos.ne', hrb, hrs]
  ring

/-- Sharp local-condition evaluation and measure-level bound for the geometric Hardy inequality:
evaluates `localConditionExpr` at `0` and `n + 1`, establishes the uniform lower bound
`(√b - 1) / √(b - 1)`, verifies `(√(b - 1) / (√b - 1))^2 = (√b + 1) / (√b - 1)`, and deduces the
norm bound with constant `√(b - 1) / (√b - 1)`. -/
theorem geometric_hardy_local_example {b : ℕ} (hb : 2 ≤ b) :
    let X_set : ℕ → Set ℕ+ := geomPartition b
    let M : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal ((b : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2))
    let m : ℕ+ → ℂ := fun _ ↦ 1
    localConditionExpr Measure.count X_set 1 M 2 2 m 0 =
      1 - 1 / (2 * Real.sqrt ((b : ℝ) - 1)) ∧
    (∀ n : ℕ, localConditionExpr Measure.count X_set 1 M 2 2 m (n + 1) =
      (Real.sqrt b - 1) / Real.sqrt ((b : ℝ) - 1)) ∧
    (∀ n : ℕ, (Real.sqrt b - 1) / Real.sqrt ((b : ℝ) - 1) ≤
      localConditionExpr Measure.count X_set 1 M 2 2 m n) ∧
    (Real.sqrt ((b : ℝ) - 1) / (Real.sqrt b - 1)) ^ 2 =
      (Real.sqrt b + 1) / (Real.sqrt b - 1) ∧
    ∀ f : ℕ+ → ℂ,
      eHardyMeasureLHS Measure.count X_set 1 M 2 m f ≤
        ENNReal.ofReal (Real.sqrt ((b : ℝ) - 1) / (Real.sqrt b - 1)) *
          eLpNorm f 2 Measure.count := by
  intro X_set M m
  have hb_real : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb_pos : (0 : ℝ) < b := by linarith
  have hb_sub : (0 : ℝ) < (b : ℝ) - 1 := by linarith
  have h0 : localConditionExpr Measure.count X_set 1 M 2 2 m 0 =
      1 - 1 / (2 * Real.sqrt ((b : ℝ) - 1)) :=
    localConditionExpr_geomPartition_zero hb
  have hsucc (n : ℕ) : localConditionExpr Measure.count X_set 1 M 2 2 m (n + 1) =
      (Real.sqrt b - 1) / Real.sqrt ((b : ℝ) - 1) :=
    localConditionExpr_geomPartition_succ hb n
  have hle_zero :
      (Real.sqrt b - 1) / Real.sqrt ((b : ℝ) - 1) ≤
        1 - 1 / (2 * Real.sqrt ((b : ℝ) - 1)) := by
    set s := Real.sqrt ((b : ℝ) - 1)
    set r := Real.sqrt b
    have hs_ge1 : 1 ≤ s := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    have hs_pos : 0 < s := by linarith
    have hr2 : r ^ 2 = b := Real.sq_sqrt hb_pos.le
    have hs2 : s ^ 2 = (b : ℝ) - 1 := Real.sq_sqrt hb_sub.le
    have hsq : (2 * r) ^ 2 ≤ (2 * s + 1) ^ 2 := by nlinarith
    have h2r_le : 2 * r ≤ 2 * s + 1 := by
      by_contra! hlt
      nlinarith
    have hdiff : 1 - 1 / (2 * s) - (r - 1) / s = (2 * s + 1 - 2 * r) / (2 * s) := by
      field_simp [hs_pos.ne']
      ring
    have hnn : 0 ≤ (2 * s + 1 - 2 * r) / (2 * s) := div_nonneg (by linarith) (by positivity)
    linarith
  have hloc_all (n : ℕ) :
      (Real.sqrt b - 1) / Real.sqrt ((b : ℝ) - 1) ≤
        localConditionExpr Measure.count X_set 1 M 2 2 m n := by
    cases n with
    | zero => rw [h0]; exact hle_zero
    | succ k => rw [hsucc k]
  have hr_gt1 : 1 < Real.sqrt b := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hr_sub_pos : 0 < Real.sqrt b - 1 := sub_pos.mpr hr_gt1
  have hρ_sq : (Real.sqrt ((b : ℝ) - 1) / (Real.sqrt b - 1)) ^ 2 =
      (Real.sqrt b + 1) / (Real.sqrt b - 1) := by
    have hr2 : (b : ℝ) = Real.sqrt b ^ 2 := (Real.sq_sqrt hb_pos.le).symm
    have hs2 : Real.sqrt ((b : ℝ) - 1) ^ 2 = (b : ℝ) - 1 := Real.sq_sqrt hb_sub.le
    have hsub_eq : (b : ℝ) - 1 = (Real.sqrt b - 1) * (Real.sqrt b + 1) := by
      calc (b : ℝ) - 1 = Real.sqrt b ^ 2 - 1 := by rw [← hr2]
        _ = (Real.sqrt b - 1) * (Real.sqrt b + 1) := by ring
    rw [div_pow, hs2, hsub_eq]
    field_simp [hr_sub_pos.ne']
  refine ⟨h0, hsucc, hloc_all, hρ_sq, fun f ↦ ?_⟩
  set ρ := Real.sqrt ((b : ℝ) - 1) / (Real.sqrt b - 1)
  have hρ_pos : 0 < ρ := div_pos (Real.sqrt_pos.mpr hb_sub) hr_sub_pos
  refine thm_main_b_one Measure.count (p := 2) (q := 2) (by norm_num) le_rfl (by norm_num)
    (fun _ ↦ MeasurableSet.of_discrete) (geomPartition_pairwiseDisjoint hb)
    (geomPartition_iUnion hb)
    (fun n ↦ ⟨ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hb_pos _), ENNReal.ofReal_lt_top⟩)
    Measurable.of_discrete.aestronglyMeasurable
    (fun n ↦ by
      rw [weightSeq_geomPartition_two hb n]
      split_ifs <;> exact ENNReal.ofReal_pos.mpr (by positivity))
    hρ_pos
    (fun n ↦ by
      rw [show 1 / ρ = (Real.sqrt b - 1) / Real.sqrt ((b : ℝ) - 1) from one_div_div _ _]
      exact hloc_all n)
    Measurable.of_discrete.aestronglyMeasurable

/-- Sharp squared-norm series geometric Hardy bound on `ℕ+` deduced from the local sufficient
condition: for integer `b ≥ 2` and an `ℓ^2` sequence `a : ℕ+ → ℂ`,
`∑' k, b^{-(k+1)} ‖∫_{X^{(k)}} a d#‖^2 ≤ ((√b + 1) / (√b - 1)) ∑' n, ‖a n‖^2`. -/
theorem geometric_hardy_local_series_le {b : ℕ} (hb : 2 ≤ b) {a : ℕ+ → ℂ}
    (hsumm : Summable fun n : ℕ+ ↦ ‖a n‖ ^ 2) :
    Summable (fun k : ℕ ↦
      (1 / ((b : ℝ) ^ (k + 1))) *
        ‖∫ n in nestedUnion (geomPartition b) k, a n ∂Measure.count‖ ^ 2) ∧
    ∑' k : ℕ,
      (1 / ((b : ℝ) ^ (k + 1))) *
        ‖∫ n in nestedUnion (geomPartition b) k, a n ∂Measure.count‖ ^ 2 ≤
      ((Real.sqrt b + 1) / (Real.sqrt b - 1)) * ∑' n : ℕ+, ‖a n‖ ^ 2 := by
  have hb_real : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hr_gt1 : 1 < Real.sqrt b := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hC_nn : 0 ≤ Real.sqrt ((b : ℝ) - 1) / (Real.sqrt b - 1) :=
    div_nonneg (Real.sqrt_nonneg _) (sub_pos.mpr hr_gt1).le
  have hex := geometric_hardy_local_example hb
  obtain ⟨hs, hle⟩ := pnat_series_le_of_norm_bound hb hC_nn hex.2.2.2.2 hsumm
  rw [hex.2.2.2.1] at hle
  exact ⟨hs, hle⟩

/-- Sharp finite-sum geometric Hardy inequality deduced from the local sufficient condition: for
integer `b ≥ 2` and a complex sequence `a : ℕ → ℂ` with `∑' n, ‖a (n + 1)‖^2 < ∞`,
`∑' k, (1 / b^{k+1}) ‖∑_{j=1}^{b^{k+1}} a j‖^2 ≤ ((√b + 1) / (√b - 1)) ∑' n, ‖a (n + 1)‖^2`. -/
theorem geometric_hardy_local_finset_series_le {b : ℕ} (hb : 2 ≤ b) {a : ℕ → ℂ}
    (hsumm : Summable fun n : ℕ ↦ ‖a (n + 1)‖ ^ 2) :
    Summable (fun k : ℕ ↦
      (1 / ((b : ℝ) ^ (k + 1))) * ‖∑ j ∈ Finset.Icc 1 (b ^ (k + 1)), a j‖ ^ 2) ∧
    ∑' k : ℕ, (1 / ((b : ℝ) ^ (k + 1))) * ‖∑ j ∈ Finset.Icc 1 (b ^ (k + 1)), a j‖ ^ 2 ≤
      ((Real.sqrt b + 1) / (Real.sqrt b - 1)) * ∑' n : ℕ, ‖a (n + 1)‖ ^ 2 :=
  finset_series_le_of_pnat_series_le hb (fun h ↦ geometric_hardy_local_series_le hb h) hsumm

/-- For every integer `b ≥ 2`, the sharp geometric Hardy constant `(√b + 1) / (√b - 1)` is strictly
smaller than the Muckenhoupt–Bradley characterization bound `4b / (b - 1)`. -/
theorem geometric_hardy_sharp_lt_charac {b : ℕ} (hb : 2 ≤ b) :
    (Real.sqrt b + 1) / (Real.sqrt b - 1) < 4 * (b : ℝ) / ((b : ℝ) - 1) := by
  have hb_real : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb_pos : (0 : ℝ) < b := by linarith
  have hb_sub : (0 : ℝ) < (b : ℝ) - 1 := by linarith
  set r := Real.sqrt b
  have hr_gt1 : 1 < r := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hr_sub : 0 < r - 1 := sub_pos.mpr hr_gt1
  have hr2 : (b : ℝ) = r ^ 2 := (Real.sq_sqrt hb_pos.le).symm
  have hsub_eq : (b : ℝ) - 1 = (r - 1) * (r + 1) := by rw [hr2]; ring
  have hdiff : 4 * (b : ℝ) / ((b : ℝ) - 1) - (r + 1) / (r - 1) = (3 * r + 1) / (r + 1) := by
    rw [hsub_eq, hr2]
    field_simp [hr_sub.ne', (by linarith : r + 1 ≠ 0)]
    ring
  have hpos : 0 < (3 * r + 1) / (r + 1) := div_pos (by linarith) (by linarith)
  linarith

end Papers.arxiv_2606_24044
