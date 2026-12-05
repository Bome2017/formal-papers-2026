module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Risto Korhonen, Chengliang Tan, "n-th
   Tropical Nevanlinna Theory", arXiv:2602.03500, https://arxiv.org/abs/2602.03500. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03500.Casoratian
public import Papers.arxiv_2602_03500.LogDeriv

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Truncated Second Main Theorem and the $n = 1$ Tropical Casoratian Relation

Formalization of the remaining Section 6 results of *n-th Tropical Nevanlinna Theory*
(`arXiv:2602.03500`): the shift-counting comparisons (–,
, , ), the Casoratian vs. diagonal-shift estimate, Theorem 6.2 (, Eqs. –), and
Corollary 6.4 (, Eqs. –).

## Main declarations

* `Papers.arxiv_2602_03500.tropCounting_tropShift_odd_bounds`,
  `Papers.arxiv_2602_03500.tropCounting_tropShift_sub_partial_bounds`,
  `Papers.arxiv_2602_03500.tropPartialCounting_shift_perturbation`: shift-counting comparison
  and partial-counting perturbation bounds (Eqs. –, ,
  ).
* `Papers.arxiv_2602_03500.tropShift_counting_diff_estimate`: Eq. , asymptotic
  comparison of shifted and unshifted root counting functions outside a set of finite logarithmic
  measure.
* `Papers.arxiv_2602_03500.tropCasoratian_sub_diagShift_estimate`: Eq. ,
  pointwise comparison between `tropCasoratian f` and the diagonal shift sum outside a set of
  finite logarithmic measure.
* `Papers.arxiv_2602_03500.tropTruncatedSMT_estimate`,
  `Papers.arxiv_2602_03500.tropTruncatedSMT_isLittleO`: Theorem 6.2 (,
  Eqs. –).
* `Papers.arxiv_2602_03500.tropTruncatedSMT_one_estimate`,
  `Papers.arxiv_2602_03500.tropTruncatedSMT_one_isLittleO`: Corollary 6.4 (,
  Eqs. –).

## Source correspondence

* Section 6 (, –, –,
  –, –, ,
  –) of `tropical_tan.tex` (`arXiv:2602.03500`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Papers.arxiv_2602_03500

/-! ### 1. Basic Helpers for Shifts, Partial Counting, and Exceptional Sets -/

private lemma tropInv_tropShift (g : ℝ → ℝ) (c : ℝ) :
    tropInv (tropShift g c) = tropShift (tropInv g) c := by
  ext x; simp [tropInv_apply, tropShift_apply]

private lemma tropShift_entire_one {g : ℝ → ℝ} (hg : IsTropicalEntire 1 g) (c : ℝ) :
    IsTropicalEntire 1 (tropShift g c) := by
  refine ⟨hg.isTropicalMeromorphic.tropShift c, fun x j hj ↦ ?_⟩
  have hj1 : j = 1 := le_antisymm hj.2 hj.1
  subst hj1
  rw [tropJump_tropShift_of_odd g odd_one]
  exact hg.tropJump_nonneg _ hj

private lemma hasFiniteLogMeasure_biUnion_finset {ι : Type*} (s : Finset ι) {E : ι → Set ℝ}
    (hE : ∀ i ∈ s, MeasureTheory.HasFiniteLogMeasure (E i)) :
    MeasureTheory.HasFiniteLogMeasure (⋃ i ∈ s, E i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a t ha ih =>
    have hunion : (⋃ i ∈ insert a t, E i) = E a ∪ ⋃ i ∈ t, E i := by
      ext x; simp
    rw [hunion]
    exact (hE a (Finset.mem_insert_self a t)).union
      (ih fun i hi ↦ hE i (Finset.mem_insert_of_mem hi))

private lemma exists_hasFiniteLogMeasure_finset {ι : Type*} (s : Finset ι)
    {P : ι → ℝ → ℝ → Prop}
    (hP : ∀ i ∈ s, ∃ E : Set ℝ, MeasurableSet E ∧ MeasureTheory.HasFiniteLogMeasure E ∧
      ∀ ε > 0, ∀ᶠ r in Filter.atTop, r ∉ E → P i ε r) :
    ∃ E : Set ℝ, MeasurableSet E ∧ MeasureTheory.HasFiniteLogMeasure E ∧
      ∀ ε > 0, ∀ᶠ r in Filter.atTop, r ∉ E → ∀ i ∈ s, P i ε r := by
  classical
  choose E hE_meas hE_fin hE_ev using fun i : s ↦ hP i.1 i.2
  let Efull : Set ℝ := ⋃ i ∈ s.attach, E i
  have hmeas : MeasurableSet Efull :=
    MeasurableSet.biUnion s.attach.countable_toSet fun i _ ↦ hE_meas i
  have hfin : MeasureTheory.HasFiniteLogMeasure Efull :=
    hasFiniteLogMeasure_biUnion_finset s.attach fun i _ ↦ hE_fin i
  refine ⟨Efull, hmeas, hfin, fun ε hε ↦ ?_⟩
  have hall : ∀ᶠ r in Filter.atTop, ∀ i ∈ s.attach, r ∉ E i → P i.1 ε r :=
    (Filter.eventually_all_finset s.attach).mpr fun i _ ↦ hE_ev i ε hε
  filter_upwards [hall] with r hr hnot i hi
  have hnoti : r ∉ E ⟨i, hi⟩ := fun hmem ↦
    hnot (Set.mem_biUnion (Finset.mem_attach s ⟨i, hi⟩) hmem)
  exact hr ⟨i, hi⟩ (Finset.mem_attach s ⟨i, hi⟩) hnoti

private lemma isLittleO_of_eventually_notMem_abs_le' {E : Set ℝ} {g T : ℝ → ℝ} {σ : ℝ}
    (hT_nn : ∀ r ≥ 0, 0 ≤ T r)
    (h : ∀ ε > 0, ∀ᶠ r in Filter.atTop, r ∉ E → |g r| ≤ ε * (T r / r ^ σ)) :
    g =o[Filter.atTop ⊓ Filter.principal Eᶜ] (fun r ↦ T r / r ^ σ) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  rw [Filter.eventually_inf_principal]
  filter_upwards [h ε hε, Filter.eventually_gt_atTop (0 : ℝ)] with r hr hr0 hnot
  have hdiv : 0 ≤ T r / r ^ σ := div_nonneg (hT_nn r hr0.le) (Real.rpow_pos_of_pos hr0 σ).le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hdiv]
  exact hr hnot

private lemma sigma_lt_one_of_ofReal_lt {T : ℝ → ℝ} {σ : ℝ}
    (hσlt : ENNReal.ofReal σ < 1 - MeasureTheory.logHyperOrder T) : σ < 1 := by
  have hlt1 : ENNReal.ofReal σ < ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_one]
    exact lt_of_lt_of_le hσlt tsub_le_self
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp hlt1

private lemma tropPartialCounting_nonneg {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f)
    {j : ℕ} (hj : j ∈ Set.Icc 1 n) (I : Set ℝ) (r : ℝ) : 0 ≤ tropPartialCounting f j I r := by
  classical
  let S := (finite_tropJump_ne_zero hf (-r) r).toFinset
  rw [tropPartialCounting_eq_sum hf hj I r (S := S) fun x hx hlt ↦
    (Set.Finite.mem_toFinset _).mpr ⟨hx.1, j, hj, hlt.ne⟩]
  refine div_nonneg (Finset.sum_nonneg fun x hx ↦ ?_) (by norm_num)
  have hxIcc := (Finset.mem_filter.mp hx).2.1
  exact mul_nonneg (le_max_right _ _)
    (pow_nonneg (sub_nonneg.mpr (abs_le.mpr hxIcc)) j)

private lemma tropPartialCounting_le_tropCounting {n : ℕ} {f : ℝ → ℝ}
    (hf : IsTropicalMeromorphic n f) {j : ℕ} (hj : j ∈ Set.Icc 1 n) {I : Set ℝ} {r : ℝ}
    (hI : I ⊆ Set.Ioo (-r) r) :
    tropPartialCounting f j I r ≤ tropCounting f j r := by
  classical
  let S := (finite_tropJump_ne_zero hf (-r) r).toFinset
  rw [tropPartialCounting_eq_sum hf hj I r (S := S) fun x hx hlt ↦
        (Set.Finite.mem_toFinset _).mpr ⟨hx.1, j, hj, hlt.ne⟩,
      tropCounting_eq_sum hf hj r (S := S) fun x hx hlt ↦
        (Set.Finite.mem_toFinset _).mpr ⟨⟨hx.1.le, hx.2.le⟩, j, hj, hlt.ne⟩]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) (fun x hx _ ↦ ?_)
  · rcases Finset.mem_filter.mp hx with ⟨hxS, _, hxI⟩
    exact Finset.mem_filter.mpr ⟨hxS, hI hxI⟩
  · have hxIoo := (Finset.mem_filter.mp hx).2
    exact mul_nonneg (le_max_right _ _)
      (pow_nonneg (sub_nonneg.mpr (le_of_lt (abs_lt.mpr hxIoo))) j)

private lemma tropCounting_sub_tropPartialCounting_eq_sum {n : ℕ} {f : ℝ → ℝ}
    (hf : IsTropicalMeromorphic n f) {j : ℕ} (hj : j ∈ Set.Icc 1 n) {I : Set ℝ}
    [DecidablePred (· ∈ I)] {r : ℝ} (hI : I ⊆ Set.Ioo (-r) r) {S : Finset ℝ}
    (hS : ∀ x ∈ Set.Ioo (-r) r, tropJump f j x < 0 → x ∈ S) :
    tropCounting f j r - tropPartialCounting f j I r =
      (∑ x ∈ S.filter (fun x ↦ (-r < x ∧ x < r) ∧ x ∉ I),
        max (-tropJump f j x) 0 * (r - |x|) ^ j) / 2 := by
  rw [tropCounting_eq_sum hf hj r hS,
      tropPartialCounting_eq_sum hf hj I r (S := S) fun x hx hlt ↦ hS x (hI hx.2) hlt]
  rw [← sub_div]
  congr 1
  rw [sub_eq_iff_eq_add, add_comm]
  rw [← Finset.sum_filter_add_sum_filter_not (S.filter (fun x ↦ -r < x ∧ x < r)) (fun x ↦ x ∈ I)]
  congr 1
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x
    simp only [Finset.mem_filter, Set.mem_inter_iff, Set.mem_Icc]
    exact ⟨fun ⟨⟨hxS, _⟩, hxI⟩ ↦ ⟨hxS, ⟨(hI hxI).1.le, (hI hxI).2.le⟩, hxI⟩,
      fun ⟨hxS, _, hxI⟩ ↦ ⟨⟨hxS, hI hxI⟩, hxI⟩⟩
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x; simp [and_assoc]

private lemma pow_sub_pow_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ j : ℕ, b ^ j - a ^ j ≤ (j : ℝ) * (b - a) * b ^ (j - 1)
  | 0 => by simp
  | j + 1 => by
    have ih := pow_sub_pow_le ha hab j
    have hb : 0 ≤ b := ha.trans hab
    have hstep : b ^ (j + 1) - a ^ (j + 1) = (b - a) * b ^ j + a * (b ^ j - a ^ j) := by ring
    rw [hstep, Nat.add_sub_cancel]
    rcases eq_or_ne j 0 with rfl | hj
    · simp
    · have hpow : b * b ^ (j - 1) = b ^ j := by
        rw [← pow_succ', show j - 1 + 1 = j by omega]
      have h1 : a * (b ^ j - a ^ j) ≤ b * ((j : ℝ) * (b - a) * b ^ (j - 1)) := by
        have hdiff_nn : 0 ≤ b ^ j - a ^ j := sub_nonneg.mpr (pow_le_pow_left₀ ha hab j)
        calc a * (b ^ j - a ^ j)
            ≤ b * (b ^ j - a ^ j) := mul_le_mul_of_nonneg_right hab hdiff_nn
          _ ≤ b * ((j : ℝ) * (b - a) * b ^ (j - 1)) := mul_le_mul_of_nonneg_left ih hb
      have h2 : b * ((j : ℝ) * (b - a) * b ^ (j - 1)) = (j : ℝ) * (b - a) * b ^ j := by
        calc b * ((j : ℝ) * (b - a) * b ^ (j - 1))
            = (j : ℝ) * (b - a) * (b * b ^ (j - 1)) := by ring
          _ = (j : ℝ) * (b - a) * b ^ j := by rw [hpow]
      push_cast
      linarith

/-! ### 2. Shift-Counting Comparisons (Eqs. –, ,
) -/

/-- **Eq. **: For odd `j ∈ [1, n]` and any `c ≥ 0`, the shifted root counting
function is sandwiched between the unshifted counting functions at `r - c` and `r + c`. -/
theorem tropCounting_tropShift_odd_bounds {n : ℕ} {g : ℝ → ℝ} (hg : IsTropicalMeromorphic n g)
    {c : ℝ} (hc : 0 ≤ c) {j : ℕ} (hj : j ∈ Set.Icc 1 n) (hj_odd : Odd j) (r : ℝ) :
    tropCounting (tropInv g) j (r - c) ≤ tropCounting (tropInv (tropShift g c)) j r ∧
      tropCounting (tropInv (tropShift g c)) j r ≤ tropCounting (tropInv g) j (r + c) := by
  rw [tropInv_tropShift]
  constructor
  · have hlow := tropCounting_tropShift_odd_le (hg.tropInv.tropShift c) (-c) hj hj_odd (r - c)
    rw [tropShift_add, add_neg_cancel, tropShift_zero, abs_neg, abs_of_nonneg hc,
      sub_add_cancel] at hlow
    exact hlow
  · simpa only [abs_of_nonneg hc] using tropCounting_tropShift_odd_le hg.tropInv c hj hj_odd r

/-- **Eqs. – and **: For any `j ∈ [1, n]`, `k ≥ 0`,
and `r > 2 * k`, subtracting the central partial counting contribution on `[-k, k]` (respectively
`[-2k, 0]` for the shifted function) yields exact two-sided shift inequalities. -/
theorem tropCounting_tropShift_sub_partial_bounds {n : ℕ} {g : ℝ → ℝ}
    (hg : IsTropicalMeromorphic n g) {k : ℝ} (hk : 0 ≤ k) {j : ℕ} (hj : j ∈ Set.Icc 1 n)
    {r : ℝ} (hr : 2 * k < r) :
    tropCounting (tropInv g) j (r - k) -
        tropPartialCounting (tropInv g) j (Set.Icc (-k) k) (r - k) ≤
      tropCounting (tropInv (tropShift g k)) j r -
        tropPartialCounting (tropInv (tropShift g k)) j (Set.Icc (-(2 * k)) 0) r ∧
    tropCounting (tropInv (tropShift g k)) j r -
        tropPartialCounting (tropInv (tropShift g k)) j (Set.Icc (-(2 * k)) 0) r ≤
      tropCounting (tropInv g) j (r + k) -
        tropPartialCounting (tropInv g) j (Set.Icc (-k) k) (r + k) := by
  classical
  let f : ℝ → ℝ := tropInv g
  have hf : IsTropicalMeromorphic n f := hg.tropInv
  rw [tropInv_tropShift]
  change tropCounting f j (r - k) - tropPartialCounting f j (Set.Icc (-k) k) (r - k) ≤
      tropCounting (tropShift f k) j r -
        tropPartialCounting (tropShift f k) j (Set.Icc (-(2 * k)) 0) r ∧
    tropCounting (tropShift f k) j r -
        tropPartialCounting (tropShift f k) j (Set.Icc (-(2 * k)) 0) r ≤
      tropCounting f j (r + k) - tropPartialCounting f j (Set.Icc (-k) k) (r + k)
  let S : Finset ℝ :=
    (finite_tropJump_ne_zero hf (-(r + k)) (r + k)).toFinset ∪
      ((finite_tropJump_ne_zero (hf.tropShift k) (-r) r).toFinset).image (· + k)
  have hS_lo : ∀ x ∈ Set.Ioo (-(r - k)) (r - k), tropJump f j x < 0 → x ∈ S := fun x hx hlt ↦
    Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr
      ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, j, hj, hlt.ne⟩)
  have hS_hi : ∀ x ∈ Set.Ioo (-(r + k)) (r + k), tropJump f j x < 0 → x ∈ S := fun x hx hlt ↦
    Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr
      ⟨⟨hx.1.le, hx.2.le⟩, j, hj, hlt.ne⟩)
  have hS_sh : ∀ y ∈ Set.Ioo (-r) r, tropJump (tropShift f k) j y < 0 →
      y ∈ S.image (· - k) := fun y hy hlt ↦ by
    refine Finset.mem_image.mpr ⟨y + k, Finset.mem_union_right _ ?_, by ring⟩
    exact Finset.mem_image.mpr
      ⟨y, (Set.Finite.mem_toFinset _).mpr ⟨⟨hy.1.le, hy.2.le⟩, j, hj, hlt.ne⟩, rfl⟩
  have hI_lo : Set.Icc (-k) k ⊆ Set.Ioo (-(r - k)) (r - k) := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hI_hi : Set.Icc (-k) k ⊆ Set.Ioo (-(r + k)) (r + k) := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hI_sh : Set.Icc (-(2 * k)) 0 ⊆ Set.Ioo (-r) r := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [tropCounting_sub_tropPartialCounting_eq_sum hf hj hI_lo hS_lo,
      tropCounting_sub_tropPartialCounting_eq_sum hf hj hI_hi hS_hi,
      tropCounting_sub_tropPartialCounting_eq_sum (hf.tropShift k) hj hI_sh hS_sh]
  let w : ℝ → ℝ → ℝ := fun R x ↦ max (-tropJump f j x) 0 * (R - |x|) ^ j
  let L_lo := S.filter (fun x ↦ -(r - k) < x ∧ x < -k)
  let R_lo := S.filter (fun x ↦ k < x ∧ x < r - k)
  let L_hi := S.filter (fun x ↦ -(r + k) < x ∧ x < -k)
  let R_hi := S.filter (fun x ↦ k < x ∧ x < r + k)
  have hsplit_unsh : ∀ R : ℝ, k < R →
      ∑ x ∈ S.filter (fun x ↦ (-R < x ∧ x < R) ∧ x ∉ Set.Icc (-k) k), w R x =
        (∑ x ∈ S.filter (fun x ↦ -R < x ∧ x < -k), w R x) +
          ∑ x ∈ S.filter (fun x ↦ k < x ∧ x < R), w R x := fun R hR ↦ by
    have hdisj : Disjoint (S.filter (fun x ↦ -R < x ∧ x < -k))
        (S.filter (fun x ↦ k < x ∧ x < R)) := Finset.disjoint_filter.mpr fun x _ h1 h2 ↦ by
      linarith
    have hunion : S.filter (fun x ↦ (-R < x ∧ x < R) ∧ x ∉ Set.Icc (-k) k) =
        S.filter (fun x ↦ -R < x ∧ x < -k) ∪ S.filter (fun x ↦ k < x ∧ x < R) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_union, Set.mem_Icc, not_and_or, not_le]
      constructor
      · rintro ⟨hxS, ⟨h1, h2⟩, hlt | hgt⟩
        · exact Or.inl ⟨hxS, h1, hlt⟩
        · exact Or.inr ⟨hxS, hgt, h2⟩
      · rintro (⟨hxS, h1, h2⟩ | ⟨hxS, h1, h2⟩)
        · exact ⟨hxS, ⟨h1, by linarith⟩, Or.inl h2⟩
        · exact ⟨hxS, ⟨by linarith, h2⟩, Or.inr h1⟩
    rw [hunion, Finset.sum_union hdisj]
  have hsh_eq :
      ∑ y ∈ (S.image (· - k)).filter (fun y ↦ (-r < y ∧ y < r) ∧ y ∉ Set.Icc (-(2 * k)) 0),
          max (-tropJump (tropShift f k) j y) 0 * (r - |y|) ^ j =
        (∑ x ∈ L_lo, w (r - k) x) + ∑ x ∈ R_hi, w (r + k) x := by
    have hflt :
        (S.image (· - k)).filter (fun y ↦ (-r < y ∧ y < r) ∧ y ∉ Set.Icc (-(2 * k)) 0) =
          (L_lo ∪ R_hi).image (· - k) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_union, Set.mem_Icc, not_and_or,
        not_le, L_lo, R_hi]
      constructor
      · rintro ⟨⟨x, hxS, rfl⟩, ⟨h1, h2⟩, hlt | hgt⟩
        · exact ⟨x, Or.inl ⟨hxS, by linarith, by linarith⟩, rfl⟩
        · exact ⟨x, Or.inr ⟨hxS, by linarith, by linarith⟩, rfl⟩
      · rintro ⟨x, ⟨hxS, h1, h2⟩ | ⟨hxS, h1, h2⟩, rfl⟩
        · exact ⟨⟨x, hxS, rfl⟩, ⟨by linarith, by linarith⟩, Or.inl (by linarith)⟩
        · exact ⟨⟨x, hxS, rfl⟩, ⟨by linarith, by linarith⟩, Or.inr (by linarith)⟩
    have hinj : Function.Injective (fun x : ℝ ↦ x - k) := fun a b hab ↦ by linarith
    have hdisj : Disjoint L_lo R_hi :=
      Finset.disjoint_filter.mpr fun x _ h1 h2 ↦ by linarith
    rw [hflt, Finset.sum_image (fun _ _ _ _ h ↦ hinj h), Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      rcases (Finset.mem_filter.mp hx).2 with ⟨h1, h2⟩
      have hsign : 0 < (x - k) * ((x - k) + k) := by
        rw [sub_add_cancel]; exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
      dsimp only [w]
      rw [tropJump_tropShift_of_mul_pos f j hsign, sub_add_cancel,
        abs_of_neg (show x - k < 0 by linarith), abs_of_neg (show x < 0 by linarith)]
      congr 2; ring
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      rcases (Finset.mem_filter.mp hx).2 with ⟨h1, h2⟩
      have hsign : 0 < (x - k) * ((x - k) + k) := by
        rw [sub_add_cancel]; exact mul_pos (by linarith) (by linarith)
      dsimp only [w]
      rw [tropJump_tropShift_of_mul_pos f j hsign, sub_add_cancel,
        abs_of_pos (show 0 < x - k by linarith), abs_of_pos (show 0 < x by linarith)]
      congr 2; ring
  have hlo_eq :
      ∑ x ∈ S.filter (fun x ↦ (-(r - k) < x ∧ x < r - k) ∧ x ∉ Set.Icc (-k) k), w (r - k) x =
        (∑ x ∈ L_lo, w (r - k) x) + ∑ x ∈ R_lo, w (r - k) x :=
    hsplit_unsh (r - k) (by linarith)
  have hhi_eq :
      ∑ x ∈ S.filter (fun x ↦ (-(r + k) < x ∧ x < r + k) ∧ x ∉ Set.Icc (-k) k), w (r + k) x =
        (∑ x ∈ L_hi, w (r + k) x) + ∑ x ∈ R_hi, w (r + k) x :=
    hsplit_unsh (r + k) (by linarith)
  dsimp only [w] at hlo_eq hhi_eq
  rw [hlo_eq, hhi_eq, hsh_eq]
  constructor
  · refine div_le_div_of_nonneg_right (add_le_add le_rfl ?_) (by norm_num)
    have hsub : R_lo ⊆ R_hi := fun x hx ↦ by
      rcases Finset.mem_filter.mp hx with ⟨hxS, h1, h2⟩
      exact Finset.mem_filter.mpr ⟨hxS, h1, by linarith⟩
    refine (Finset.sum_le_sum fun x hx ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ ↦ ?_)
    · rcases (Finset.mem_filter.mp hx).2 with ⟨h1, h2⟩
      have hnn : 0 ≤ r - k - |x| := by rw [abs_of_pos (by linarith)]; linarith
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn (by linarith) j) (le_max_right _ _)
    · rcases (Finset.mem_filter.mp hx).2 with ⟨h1, h2⟩
      have hnn : 0 ≤ r + k - |x| := by rw [abs_of_pos (by linarith)]; linarith
      exact mul_nonneg (le_max_right _ _) (pow_nonneg hnn j)
  · refine div_le_div_of_nonneg_right (add_le_add ?_ le_rfl) (by norm_num)
    have hsub : L_lo ⊆ L_hi := fun x hx ↦ by
      rcases Finset.mem_filter.mp hx with ⟨hxS, h1, h2⟩
      exact Finset.mem_filter.mpr ⟨hxS, by linarith, h2⟩
    refine (Finset.sum_le_sum fun x hx ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ ↦ ?_)
    · rcases (Finset.mem_filter.mp hx).2 with ⟨h1, h2⟩
      have hnn : 0 ≤ r - k - |x| := by rw [abs_of_neg (by linarith)]; linarith
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn (by linarith) j) (le_max_right _ _)
    · rcases (Finset.mem_filter.mp hx).2 with ⟨h1, h2⟩
      have hnn : 0 ≤ r + k - |x| := by rw [abs_of_neg (by linarith)]; linarith
      exact mul_nonneg (le_max_right _ _) (pow_nonneg hnn j)

/-- **Partial counting perturbation** (lines 1303–1308 of `tropical_tan.tex`): shifting the
radius by `± k` perturbs `N_{[-k, k]}^{(j)}(r, 1₀ ⊘ g)` by `O(1 / r)` relative to itself. -/
theorem tropPartialCounting_shift_perturbation {n : ℕ} {g : ℝ → ℝ}
    (hg : IsTropicalMeromorphic n g) {k : ℝ} (hk : 0 ≤ k) {j : ℕ} (hj : j ∈ Set.Icc 1 n) :
    ∃ C ≥ 0, ∀ r : ℝ, 2 * k < r →
      |tropPartialCounting (tropInv g) j (Set.Icc (-k) k) (r + k) -
        tropPartialCounting (tropInv g) j (Set.Icc (-k) k) r| ≤
        C * tropPartialCounting (tropInv g) j (Set.Icc (-k) k) r / r ∧
      |tropPartialCounting (tropInv g) j (Set.Icc (-k) k) (r - k) -
        tropPartialCounting (tropInv g) j (Set.Icc (-k) k) r| ≤
        C * tropPartialCounting (tropInv g) j (Set.Icc (-k) k) r / r := by
  classical
  let f : ℝ → ℝ := tropInv g
  have hf : IsTropicalMeromorphic n f := hg.tropInv
  let C : ℝ := (j : ℝ) * (2 : ℝ) ^ j * k
  refine ⟨C, by positivity, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := by linarith
  let S : Finset ℝ := (finite_tropJump_ne_zero hf (-k) k).toFinset
  let S₀ := S.filter (fun x ↦ x ∈ Set.Icc (-k) k)
  have hpc_eq : ∀ R : ℝ, k ≤ R →
      tropPartialCounting f j (Set.Icc (-k) k) R =
        (∑ x ∈ S₀, max (-tropJump f j x) 0 * (R - |x|) ^ j) / 2 := fun R hR ↦ by
    rw [tropPartialCounting_eq_sum hf hj (Set.Icc (-k) k) R (S := S) fun x hx hlt ↦
      (Set.Finite.mem_toFinset _).mpr ⟨hx.2, j, hj, hlt.ne⟩]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x
    simp only [Finset.mem_filter, Set.mem_inter_iff, Set.mem_Icc, S₀]
    exact ⟨fun ⟨hxS, _, h2⟩ ↦ ⟨hxS, h2⟩,
      fun ⟨hxS, h1, h2⟩ ↦ ⟨hxS, ⟨by linarith, by linarith⟩, h1, h2⟩⟩
  change |tropPartialCounting f j (Set.Icc (-k) k) (r + k) -
        tropPartialCounting f j (Set.Icc (-k) k) r| ≤
      C * tropPartialCounting f j (Set.Icc (-k) k) r / r ∧
    |tropPartialCounting f j (Set.Icc (-k) k) (r - k) -
        tropPartialCounting f j (Set.Icc (-k) k) r| ≤
      C * tropPartialCounting f j (Set.Icc (-k) k) r / r
  rw [hpc_eq (r + k) (by linarith), hpc_eq (r - k) (by linarith), hpc_eq r (by linarith)]
  have hj1 : 1 ≤ j := hj.1
  have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ j := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj1
  have hpow_pred : ∀ a : ℝ, 0 < a → a ^ (j - 1) = a ^ j / a := fun a ha ↦ by
    rw [eq_div_iff ha.ne', ← pow_succ, show j - 1 + 1 = j by omega]
  constructor
  · have hdiff :
        (∑ x ∈ S₀, max (-tropJump f j x) 0 * (r + k - |x|) ^ j) / 2 -
          (∑ x ∈ S₀, max (-tropJump f j x) 0 * (r - |x|) ^ j) / 2 =
        (∑ x ∈ S₀, max (-tropJump f j x) 0 * ((r + k - |x|) ^ j - (r - |x|) ^ j)) / 2 := by
      rw [← sub_div, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hdiff]
    have hnn : 0 ≤ (∑ x ∈ S₀, max (-tropJump f j x) 0 *
        ((r + k - |x|) ^ j - (r - |x|) ^ j)) / 2 := by
      refine div_nonneg (Finset.sum_nonneg fun x hx ↦ ?_) (by norm_num)
      have hx_abs : |x| ≤ k := abs_le.mpr (Finset.mem_filter.mp hx).2
      have ha_nn : 0 ≤ r - |x| := by linarith
      exact mul_nonneg (le_max_right _ _)
        (sub_nonneg.mpr (pow_le_pow_left₀ ha_nn (by linarith) j))
    rw [abs_of_nonneg hnn]
    have hrhs : C * ((∑ x ∈ S₀, max (-tropJump f j x) 0 * (r - |x|) ^ j) / 2) / r =
        (∑ x ∈ S₀, max (-tropJump f j x) 0 * (C * (r - |x|) ^ j / r)) / 2 := by
      rw [mul_div_assoc', div_div, mul_comm (2 : ℝ) r, ← div_div, Finset.mul_sum, Finset.sum_div]
      congr 1; refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hrhs]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x hx ↦ ?_) (by norm_num)
    have hx_abs : |x| ≤ k := abs_le.mpr (Finset.mem_filter.mp hx).2
    let a : ℝ := r - |x|
    let b : ℝ := r + k - |x|
    have ha_pos : 0 < a := by dsimp only [a]; linarith
    have ha_half : r / 2 ≤ a := by dsimp only [a]; linarith
    have hb_le : b ≤ 2 * a := by dsimp only [a, b]; linarith
    have hpow_le : b ^ j - a ^ j ≤ C * a ^ j / r := by
      have h1 := pow_sub_pow_le ha_pos.le (show a ≤ b by dsimp only [a, b]; linarith) j
      have hba : b - a = k := by dsimp only [a, b]; ring
      rw [hba] at h1
      have h2 : b ^ (j - 1) ≤ (2 : ℝ) ^ (j - 1) * a ^ (j - 1) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by dsimp only [b]; linarith) hb_le (j - 1)
      have h3 : a ^ (j - 1) ≤ 2 * (a ^ j / r) := by
        rw [hpow_pred a ha_pos]
        have hinv : a ^ j / a ≤ a ^ j / (r / 2) :=
          div_le_div_of_nonneg_left (pow_nonneg ha_pos.le j) (by linarith) ha_half
        linarith [show a ^ j / (r / 2) = 2 * (a ^ j / r) by ring]
      have hpow2 : (2 : ℝ) ^ (j - 1) * 2 = (2 : ℝ) ^ j := by
        rw [← pow_succ, show j - 1 + 1 = j by omega]
      calc b ^ j - a ^ j
          ≤ (j : ℝ) * k * b ^ (j - 1) := h1
        _ ≤ (j : ℝ) * k * ((2 : ℝ) ^ (j - 1) * a ^ (j - 1)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ (j : ℝ) * k * ((2 : ℝ) ^ (j - 1) * (2 * (a ^ j / r))) := by gcongr
        _ = (j : ℝ) * ((2 : ℝ) ^ (j - 1) * 2) * k * (a ^ j / r) := by ring
        _ = C * a ^ j / r := by rw [hpow2]; dsimp only [C]; ring
    exact mul_le_mul_of_nonneg_left hpow_le (le_max_right _ _)
  · have hdiff :
        (∑ x ∈ S₀, max (-tropJump f j x) 0 * (r - k - |x|) ^ j) / 2 -
          (∑ x ∈ S₀, max (-tropJump f j x) 0 * (r - |x|) ^ j) / 2 =
        -((∑ x ∈ S₀, max (-tropJump f j x) 0 * ((r - |x|) ^ j - (r - k - |x|) ^ j)) / 2) := by
      rw [← sub_div, ← neg_div, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      congr 1; refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hdiff, abs_neg]
    have hnn : 0 ≤ (∑ x ∈ S₀, max (-tropJump f j x) 0 *
        ((r - |x|) ^ j - (r - k - |x|) ^ j)) / 2 := by
      refine div_nonneg (Finset.sum_nonneg fun x hx ↦ ?_) (by norm_num)
      have hx_abs : |x| ≤ k := abs_le.mpr (Finset.mem_filter.mp hx).2
      have ha'_nn : 0 ≤ r - k - |x| := by linarith
      exact mul_nonneg (le_max_right _ _)
        (sub_nonneg.mpr (pow_le_pow_left₀ ha'_nn (by linarith) j))
    rw [abs_of_nonneg hnn]
    have hrhs : C * ((∑ x ∈ S₀, max (-tropJump f j x) 0 * (r - |x|) ^ j) / 2) / r =
        (∑ x ∈ S₀, max (-tropJump f j x) 0 * (C * (r - |x|) ^ j / r)) / 2 := by
      rw [mul_div_assoc', div_div, mul_comm (2 : ℝ) r, ← div_div, Finset.mul_sum, Finset.sum_div]
      congr 1; refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hrhs]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x hx ↦ ?_) (by norm_num)
    have hx_abs : |x| ≤ k := abs_le.mpr (Finset.mem_filter.mp hx).2
    let a' : ℝ := r - k - |x|
    let a : ℝ := r - |x|
    have ha'_nn : 0 ≤ a' := by dsimp only [a']; linarith
    have ha_pos : 0 < a := by dsimp only [a]; linarith
    have ha_half : r / 2 ≤ a := by dsimp only [a]; linarith
    have hpow_le : a ^ j - a' ^ j ≤ C * a ^ j / r := by
      have h1 := pow_sub_pow_le ha'_nn (show a' ≤ a by dsimp only [a', a]; linarith) j
      have haa' : a - a' = k := by dsimp only [a', a]; ring
      rw [haa'] at h1
      have h3 : a ^ (j - 1) ≤ 2 * (a ^ j / r) := by
        rw [hpow_pred a ha_pos]
        have hinv : a ^ j / a ≤ a ^ j / (r / 2) :=
          div_le_div_of_nonneg_left (pow_nonneg ha_pos.le j) (by linarith) ha_half
        linarith [show a ^ j / (r / 2) = 2 * (a ^ j / r) by ring]
      calc a ^ j - a' ^ j
          ≤ (j : ℝ) * k * a ^ (j - 1) := h1
        _ ≤ (j : ℝ) * k * (2 * (a ^ j / r)) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (j : ℝ) * 2 * k * (a ^ j / r) := by ring
        _ ≤ (j : ℝ) * (2 : ℝ) ^ j * k * (a ^ j / r) := by gcongr
        _ = C * a ^ j / r := by dsimp only [C]; ring
    exact mul_le_mul_of_nonneg_left hpow_le (le_max_right _ _)

/-! ### 3. Shift-Counting Asymptotic Identity (Eq. ) -/

private lemma tropCounting_linear_lower_bound_of_tropJump_neg {n : ℕ} {f : ℝ → ℝ}
    (hf : IsTropicalMeromorphic n f) {x₀ : ℝ} {j : ℕ} (hj : j ∈ Set.Icc 1 n)
    (hjump : tropJump f j x₀ < 0) :
    ∃ c₀ > 0, ∀ᶠ r in Filter.atTop, c₀ * r ≤ tropCounting f j r := by
  classical
  let m₀ : ℝ := -tropJump f j x₀
  have hm_pos : 0 < m₀ := neg_pos.mpr hjump
  refine ⟨m₀ / 4, by positivity,
    Filter.eventually_atTop.mpr ⟨2 * |x₀| + 2, fun r hr ↦ ?_⟩⟩
  have hx₀_Ioo : x₀ ∈ Set.Ioo (-r) r := abs_lt.mp (by linarith [abs_nonneg x₀])
  let S : Finset ℝ := (finite_tropJump_ne_zero hf (-r) r).toFinset
  have hx₀_S : x₀ ∈ S.filter (fun x ↦ -r < x ∧ x < r) :=
    Finset.mem_filter.mpr
      ⟨(Set.Finite.mem_toFinset _).mpr ⟨⟨hx₀_Ioo.1.le, hx₀_Ioo.2.le⟩, j, hj, hjump.ne⟩, hx₀_Ioo⟩
  have hcnt_eq := tropCounting_eq_sum hf hj r (S := S) fun x hx hlt ↦
    (Set.Finite.mem_toFinset _).mpr ⟨⟨hx.1.le, hx.2.le⟩, j, hj, hlt.ne⟩
  have hterm_le : m₀ * (r - |x₀|) ^ j ≤ 2 * tropCounting f j r := by
    rw [hcnt_eq, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    have hsingle := Finset.single_le_sum (f := fun x ↦ max (-tropJump f j x) 0 * (r - |x|) ^ j)
      (fun x hx ↦ mul_nonneg (le_max_right _ _) (pow_nonneg
        (sub_nonneg.mpr (abs_lt.mpr (Finset.mem_filter.mp hx).2).le) j)) hx₀_S
    rwa [max_eq_left hm_pos.le] at hsingle
  have hpow_ge : r / 2 ≤ (r - |x₀|) ^ j :=
    (show r / 2 ≤ r - |x₀| by linarith [abs_nonneg x₀]).trans
      (le_self_pow₀ (by linarith [abs_nonneg x₀]) (Nat.one_le_iff_ne_zero.mp hj.1))
  have hmul : m₀ * (r / 2) ≤ m₀ * (r - |x₀|) ^ j := mul_le_mul_of_nonneg_left hpow_ge hm_pos.le
  linarith

private lemma sum_Icc_even_eq (n : ℕ) (F : ℕ → ℝ) :
    ∑ j ∈ (Finset.Icc 1 n).filter Even, F j = ∑ t ∈ Finset.Icc 1 (n / 2), F (2 * t) := by
  have hflt : (Finset.Icc 1 n).filter Even = (Finset.Icc 1 (n / 2)).image (2 * ·) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨t, rfl⟩⟩
      exact ⟨t, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩, ⟨t, by omega⟩⟩
  rw [hflt, Finset.sum_image (fun a _ b _ hab ↦ by omega)]

private lemma sum_Icc_odd_add_even (n : ℕ) (F : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 1 n, F j =
      (∑ j ∈ (Finset.Icc 1 n).filter Odd, F j) + ∑ j ∈ (Finset.Icc 1 n).filter Even, F j := by
  have hdisj : Disjoint ((Finset.Icc 1 n).filter Odd) ((Finset.Icc 1 n).filter Even) :=
    Finset.disjoint_filter.mpr fun j _ hodd heven ↦ (Nat.not_even_iff_odd.mpr hodd) heven
  have hunion : Finset.Icc 1 n = (Finset.Icc 1 n).filter Odd ∪ (Finset.Icc 1 n).filter Even := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hj
      rcases Nat.even_or_odd j with hev | hod
      · exact Or.inr ⟨hj, hev⟩
      · exact Or.inl ⟨hj, hod⟩
    · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
  conv_lhs => rw [hunion]
  exact Finset.sum_union hdisj

/-- **Eq. **: Asymptotic comparison between shifted and unshifted root counting
functions of any coordinate `f i` of an `n`-th tropical holomorphic curve of hyper-order `< 1`,
outside a measurable set of finite logarithmic measure. -/
theorem tropShift_counting_diff_estimate {n m : ℕ} {f : Fin (m + 1) → ℝ → ℝ}
    (hf : IsTropHolomorphicCurve n m f)
    (hord : MeasureTheory.logHyperOrder (tropCartanChar f) < 1)
    {σ : ℝ} (hσpos : 0 < σ)
    (hσlt : ENNReal.ofReal σ < 1 - MeasureTheory.logHyperOrder (tropCartanChar f))
    (i : Fin (m + 1)) (k : ℕ) :
    ∃ E : Set ℝ, MeasurableSet E ∧ MeasureTheory.HasFiniteLogMeasure E ∧
      ∀ ε > 0, ∀ᶠ r in Filter.atTop, r ∉ E →
        |(∑ j ∈ Finset.Icc 1 n,
            |tropCounting (tropInv (tropShift (f i) (k : ℝ))) j r -
              tropCounting (tropInv (f i)) j r|) -
          (∑ j ∈ Finset.Icc 1 (n / 2),
            |tropPartialCounting (tropInv (tropShift (f i) (k : ℝ))) (2 * j)
                (Set.Icc (-(2 * (k : ℝ))) 0) r -
              tropPartialCounting (tropInv (f i)) (2 * j)
                (Set.Icc (-(k : ℝ)) (k : ℝ)) r|)| ≤
          ε * (tropCartanChar f r / r ^ σ) := by
  classical
  let g := f i
  have hg : IsTropicalEntire n g := hf i
  have hgm : IsTropicalMeromorphic n g := hg.isTropicalMeromorphic
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  by_cases hroot : ∃ x₀ : ℝ, ∃ j₀ ∈ Set.Icc 1 n, tropJump g j₀ x₀ ≠ 0
  · rcases hroot with ⟨x₀, j₀, hj₀, hjump_ne⟩
    have hjump_pos : 0 < tropJump g j₀ x₀ :=
      lt_of_le_of_ne (hg.tropJump_nonneg x₀ hj₀) (Ne.symm hjump_ne)
    have hjump_neg : tropJump (tropInv g) j₀ x₀ < 0 := by
      rw [show tropJump (tropInv g) j₀ x₀ = -tropJump g j₀ x₀ from tropJump_neg g j₀ x₀]
      linarith
    obtain ⟨c₀, hc₀_pos, hc₀_ev⟩ :=
      tropCounting_linear_lower_bound_of_tropJump_neg hgm.tropInv hj₀ hjump_neg
    have hT_tend : Filter.Tendsto (tropCartanChar f) Filter.atTop Filter.atTop := by
      have hlin : Filter.Tendsto (fun r : ℝ ↦ c₀ * r - (curveMax f 0 - g 0))
          Filter.atTop Filter.atTop :=
        (Filter.tendsto_id.const_mul_atTop hc₀_pos).atTop_add tendsto_const_nhds
      refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlin
      filter_upwards [hc₀_ev, Filter.eventually_gt_atTop (0 : ℝ)] with r hcr hr0
      have hle_sum : tropCounting (tropInv g) j₀ r ≤
          ∑ j ∈ Finset.Icc 1 n, tropCounting (tropInv g) j r :=
        Finset.single_le_sum
          (fun j hj ↦ tropCounting_nonneg hgm.tropInv (Finset.mem_Icc.mp hj) r)
          (Finset.mem_Icc.mpr hj₀)
      have hcart := tropCounting_inv_component_le_tropCartanChar hf i hr0
      linarith
    have hσ_lt1 : σ < 1 := sigma_lt_one_of_ofReal_lt hσlt
    have hD_ev : ∀ᶠ r in Filter.atTop, curveMax f 0 - g 0 ≤ tropCartanChar f r :=
      hT_tend.eventually_ge_atTop (curveMax f 0 - g 0)
    have hper_j : ∀ j ∈ Finset.Icc 1 n,
        ∃ E : Set ℝ, MeasurableSet E ∧ MeasureTheory.HasFiniteLogMeasure E ∧
          ∀ ε' > 0, ∀ᶠ r in Filter.atTop, r ∉ E →
            (Odd j → |tropCounting (tropInv (tropShift g (k : ℝ))) j r -
                tropCounting (tropInv g) j r| ≤ ε' * (tropCartanChar f r / r ^ σ)) ∧
            (Even j →
              abs (|tropCounting (tropInv (tropShift g (k : ℝ))) j r -
                  tropCounting (tropInv g) j r| -
                |tropPartialCounting (tropInv (tropShift g (k : ℝ))) j
                    (Set.Icc (-(2 * (k : ℝ))) 0) r -
                  tropPartialCounting (tropInv g) j
                    (Set.Icc (-(k : ℝ)) (k : ℝ)) r|) ≤
                ε' * (tropCartanChar f r / r ^ σ)) := by
      intro j hj
      have hj' : j ∈ Set.Icc 1 n := Finset.mem_Icc.mp hj
      let Nj : ℝ → ℝ := tropCounting (tropInv g) j
      have hNj_mono : MonotoneOn Nj (Set.Ici 0) :=
        fun _ _ _ _ hle ↦ tropCounting_mono hgm.tropInv hj' hle
      have hNj_nn : ∀ r ≥ 0, 0 ≤ Nj r := fun r _ ↦ tropCounting_nonneg hgm.tropInv hj' r
      have hNj_le_T : ∀ᶠ r in Filter.atTop,
          0 ≤ Nj r ∧ Nj r ≤ 1 * tropCartanChar f r + (curveMax f 0 - g 0) := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr0
        refine ⟨tropCounting_nonneg hgm.tropInv hj' r, ?_⟩
        have hle_sum : Nj r ≤ ∑ t ∈ Finset.Icc 1 n, tropCounting (tropInv g) t r :=
          Finset.single_le_sum
            (fun t ht ↦ tropCounting_nonneg hgm.tropInv (Finset.mem_Icc.mp ht) r) hj
        linarith [tropCounting_inv_component_le_tropCartanChar hf i hr0]
      have hNj_ord_le : MeasureTheory.logHyperOrder Nj ≤
          MeasureTheory.logHyperOrder (tropCartanChar f) :=
        MeasureTheory.logHyperOrder_le_of_eventually_le 1 (curveMax f 0 - g 0) hNj_le_T
      have hNj_ord : MeasureTheory.logHyperOrder Nj < 1 := lt_of_le_of_lt hNj_ord_le hord
      have hNj_σlt : ENNReal.ofReal σ < 1 - MeasureTheory.logHyperOrder Nj :=
        lt_of_lt_of_le hσlt (tsub_le_tsub_left hNj_ord_le 1)
      obtain ⟨Ep, hEp_meas, hEp_fin, hEp_ev⟩ :=
        MeasureTheory.exists_hasFiniteLogMeasure_shift_sub_le_of_lt_one
          hNj_mono hNj_nn hNj_ord hσpos hNj_σlt (k : ℝ)
      obtain ⟨Em, hEm_meas, hEm_fin, hEm_ev⟩ :=
        MeasureTheory.exists_hasFiniteLogMeasure_shift_sub_le_of_lt_one
          hNj_mono hNj_nn hNj_ord hσpos hNj_σlt (-(k : ℝ))
      obtain ⟨C, hC_nn, hC_pert⟩ := tropPartialCounting_shift_perturbation hgm hk_nn hj'
      refine ⟨Ep ∪ Em, hEp_meas.union hEm_meas, hEp_fin.union hEm_fin, fun ε' hε' ↦ ?_⟩
      have hη_pos : 0 < 1 - σ := sub_pos.mpr hσ_lt1
      have hC_ev : ∀ᶠ r in Filter.atTop, 2 * C * r ^ (-(1 - σ)) ≤ ε' / 2 := by
        have htend : Filter.Tendsto (fun r : ℝ ↦ (2 * C) * r ^ (-(1 - σ))) Filter.atTop (𝓝 0) := by
          simpa [mul_zero] using (tendsto_rpow_neg_atTop hη_pos).const_mul (2 * C)
        exact htend.eventually (Iic_mem_nhds (by positivity))
      filter_upwards [Filter.eventually_gt_atTop (max (2 * (k : ℝ)) 0), hD_ev,
        hEp_ev (ε' / 4) (by positivity), hEm_ev (ε' / 4) (by positivity), hC_ev] with
        r hr hrD hrp hrm hrC hrE
      have hr2k : 2 * (k : ℝ) < r := lt_of_le_of_lt (le_max_left _ _) hr
      have hr0 : 0 < r := lt_of_le_of_lt (le_max_right _ _) hr
      have hrp' : |Nj (r + (k : ℝ)) - Nj r| ≤ (ε' / 4) * (Nj r / r ^ σ) :=
        hrp fun h ↦ hrE (Or.inl h)
      have hrm' : |Nj (r - (k : ℝ)) - Nj r| ≤ (ε' / 4) * (Nj r / r ^ σ) := by
        simpa only [sub_eq_add_neg] using hrm fun h ↦ hrE (Or.inr h)
      have hNj_le_2T : Nj r ≤ 2 * tropCartanChar f r := by
        have hle_sum : Nj r ≤ ∑ t ∈ Finset.Icc 1 n, tropCounting (tropInv g) t r :=
          Finset.single_le_sum
            (fun t ht ↦ tropCounting_nonneg hgm.tropInv (Finset.mem_Icc.mp ht) r) hj
        linarith [tropCounting_inv_component_le_tropCartanChar hf i hr0]
      have hNj_div : Nj r / r ^ σ ≤ 2 * (tropCartanChar f r / r ^ σ) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hNj_le_2T (Real.rpow_pos_of_pos hr0 σ).le
      have hshift_p : |Nj (r + (k : ℝ)) - Nj r| ≤ (ε' / 2) * (tropCartanChar f r / r ^ σ) := by
        nlinarith
      have hshift_m : |Nj (r - (k : ℝ)) - Nj r| ≤ (ε' / 2) * (tropCartanChar f r / r ^ σ) := by
        nlinarith
      constructor
      · intro hodd
        obtain ⟨hlo, hhi⟩ := tropCounting_tropShift_odd_bounds hgm hk_nn hj' hodd r
        rw [abs_le]
        have h1 := (abs_le.mp hshift_m).1
        have h2 := (abs_le.mp hshift_p).2
        have hT_nn : 0 ≤ tropCartanChar f r / r ^ σ :=
          div_nonneg (tropCartanChar_nonneg hf hr0.le) (Real.rpow_pos_of_pos hr0 σ).le
        exact ⟨by linarith, by linarith⟩
      · intro _
        obtain ⟨hlo, hhi⟩ := tropCounting_tropShift_sub_partial_bounds hgm hk_nn hj' hr2k
        obtain ⟨hpert_p, hpert_m⟩ := hC_pert r hr2k
        have hI_sub : Set.Icc (-(k : ℝ)) (k : ℝ) ⊆ Set.Ioo (-r) r := fun x hx ↦
          ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hP_le_Nj : tropPartialCounting (tropInv g) j (Set.Icc (-(k : ℝ)) (k : ℝ)) r ≤
            Nj r := tropPartialCounting_le_tropCounting hgm.tropInv hj' hI_sub
        have hP_div :
            C * tropPartialCounting (tropInv g) j (Set.Icc (-(k : ℝ)) (k : ℝ)) r / r ≤
              (ε' / 2) * (tropCartanChar f r / r ^ σ) := by
          have hr_pow : r ^ (-(1 - σ)) / r ^ σ = r⁻¹ := by
            rw [← Real.rpow_sub hr0, show -(1 - σ) - σ = -1 by ring, Real.rpow_neg_one]
          have hP_le_2T :
              tropPartialCounting (tropInv g) j (Set.Icc (-(k : ℝ)) (k : ℝ)) r ≤
                2 * tropCartanChar f r := hP_le_Nj.trans hNj_le_2T
          calc C * tropPartialCounting (tropInv g) j (Set.Icc (-(k : ℝ)) (k : ℝ)) r / r
              ≤ C * (2 * tropCartanChar f r) / r := by gcongr
            _ = (2 * C * r ^ (-(1 - σ))) * (tropCartanChar f r / r ^ σ) := by
                rw [div_eq_mul_inv, ← hr_pow]; ring
            _ ≤ (ε' / 2) * (tropCartanChar f r / r ^ σ) :=
                mul_le_mul_of_nonneg_right hrC
                  (div_nonneg (tropCartanChar_nonneg hf hr0.le)
                    (Real.rpow_pos_of_pos hr0 σ).le)
        have hpp :
            |tropPartialCounting (tropInv g) j (Set.Icc (-(k : ℝ)) (k : ℝ)) (r + (k : ℝ)) -
              tropPartialCounting (tropInv g) j (Set.Icc (-(k : ℝ)) (k : ℝ)) r| ≤
              (ε' / 2) * (tropCartanChar f r / r ^ σ) := hpert_p.trans hP_div
        have hpm :
            |tropPartialCounting (tropInv g) j (Set.Icc (-(k : ℝ)) (k : ℝ)) (r - (k : ℝ)) -
              tropPartialCounting (tropInv g) j (Set.Icc (-(k : ℝ)) (k : ℝ)) r| ≤
              (ε' / 2) * (tropCartanChar f r / r ^ σ) := hpert_m.trans hP_div
        refine (abs_abs_sub_abs_le _ _).trans ?_
        rw [abs_le]
        have hm1 := (abs_le.mp hshift_m).1
        have hp2 := (abs_le.mp hshift_p).2
        have hpm2 := (abs_le.mp hpm).2
        have hpp1 := (abs_le.mp hpp).1
        exact ⟨by linarith, by linarith⟩
    obtain ⟨E, hE_meas, hE_fin, hE_ev⟩ := exists_hasFiniteLogMeasure_finset (Finset.Icc 1 n) hper_j
    refine ⟨E, hE_meas, hE_fin, fun ε hε ↦ ?_⟩
    let ε' : ℝ := ε / ((n : ℝ) + 1)
    have hε'_pos : 0 < ε' := by positivity
    filter_upwards [hE_ev ε' hε'_pos, Filter.eventually_gt_atTop (0 : ℝ)] with r hr hr0 hnot
    have hstep := hr hnot
    rw [sum_Icc_odd_add_even n, ← sum_Icc_even_eq n (fun j ↦
      |tropPartialCounting (tropInv (tropShift g (k : ℝ))) j (Set.Icc (-(2 * (k : ℝ))) 0) r -
        tropPartialCounting (tropInv g) j (Set.Icc (-(k : ℝ)) (k : ℝ)) r|)]
    have hrew :
        ((∑ j ∈ (Finset.Icc 1 n).filter Odd,
            |tropCounting (tropInv (tropShift g (k : ℝ))) j r - tropCounting (tropInv g) j r|) +
          ∑ j ∈ (Finset.Icc 1 n).filter Even,
            |tropCounting (tropInv (tropShift g (k : ℝ))) j r - tropCounting (tropInv g) j r|) -
          ∑ j ∈ (Finset.Icc 1 n).filter Even,
            |tropPartialCounting (tropInv (tropShift g (k : ℝ))) j
                (Set.Icc (-(2 * (k : ℝ))) 0) r -
              tropPartialCounting (tropInv g) j (Set.Icc (-(k : ℝ)) (k : ℝ)) r| =
        (∑ j ∈ (Finset.Icc 1 n).filter Odd,
            |tropCounting (tropInv (tropShift g (k : ℝ))) j r - tropCounting (tropInv g) j r|) +
          ∑ j ∈ (Finset.Icc 1 n).filter Even,
            (|tropCounting (tropInv (tropShift g (k : ℝ))) j r - tropCounting (tropInv g) j r| -
              |tropPartialCounting (tropInv (tropShift g (k : ℝ))) j
                  (Set.Icc (-(2 * (k : ℝ))) 0) r -
                tropPartialCounting (tropInv g) j (Set.Icc (-(k : ℝ)) (k : ℝ)) r|) := by
      rw [add_sub_assoc, ← Finset.sum_sub_distrib]
    rw [hrew]
    have hodd_le :
        abs (∑ j ∈ (Finset.Icc 1 n).filter Odd,
            |tropCounting (tropInv (tropShift g (k : ℝ))) j r - tropCounting (tropInv g) j r|) ≤
          ∑ j ∈ (Finset.Icc 1 n).filter Odd, ε' * (tropCartanChar f r / r ^ σ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
      rw [abs_abs]
      exact (hstep j (Finset.mem_filter.mp hj).1).1 (Finset.mem_filter.mp hj).2
    have heven_le :
        |∑ j ∈ (Finset.Icc 1 n).filter Even,
            (|tropCounting (tropInv (tropShift g (k : ℝ))) j r - tropCounting (tropInv g) j r| -
              |tropPartialCounting (tropInv (tropShift g (k : ℝ))) j
                  (Set.Icc (-(2 * (k : ℝ))) 0) r -
                tropPartialCounting (tropInv g) j (Set.Icc (-(k : ℝ)) (k : ℝ)) r|)| ≤
          ∑ j ∈ (Finset.Icc 1 n).filter Even, ε' * (tropCartanChar f r / r ^ σ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
      exact (hstep j (Finset.mem_filter.mp hj).1).2 (Finset.mem_filter.mp hj).2
    have hsum_const :
        (∑ _j ∈ (Finset.Icc 1 n).filter Odd, ε' * (tropCartanChar f r / r ^ σ)) +
          (∑ _j ∈ (Finset.Icc 1 n).filter Even, ε' * (tropCartanChar f r / r ^ σ)) =
        (n : ℝ) * ε' * (tropCartanChar f r / r ^ σ) := by
      rw [← sum_Icc_odd_add_even n (fun _ ↦ ε' * (tropCartanChar f r / r ^ σ)),
        Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_assoc]
    have hT_nn : 0 ≤ tropCartanChar f r / r ^ σ :=
      div_nonneg (tropCartanChar_nonneg hf hr0.le) (Real.rpow_pos_of_pos hr0 σ).le
    have hn_le : (n : ℝ) * ε' ≤ ε := by
      dsimp only [ε']
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ (n : ℝ) * ε' * (tropCartanChar f r / r ^ σ) := by linarith
      _ ≤ ε * (tropCartanChar f r / r ^ σ) := mul_le_mul_of_nonneg_right hn_le hT_nn
  · push Not at hroot
    have hinv_ent : IsTropicalEntire n (tropInv g) :=
      ⟨hgm.tropInv, fun x j hj ↦ by
        rw [show tropJump (tropInv g) j x = -tropJump g j x from tropJump_neg g j x,
          hroot x j hj, neg_zero]⟩
    refine ⟨∅, MeasurableSet.empty, MeasureTheory.hasFiniteLogMeasure_empty, fun ε hε ↦ ?_⟩
    filter_upwards [Filter.eventually_gt_atTop (max (2 * (k : ℝ)) 0)] with r hr _
    have hr2k : 2 * (k : ℝ) < r := lt_of_le_of_lt (le_max_left _ _) hr
    have hr0 : 0 < r := lt_of_le_of_lt (le_max_right _ _) hr
    have hN0 : ∀ j ∈ Set.Icc 1 n, ∀ R : ℝ, tropCounting (tropInv g) j R = 0 := fun j hj R ↦
      tropCounting_eq_zero_of_entire hinv_ent hj R
    have hP0 : ∀ j ∈ Set.Icc 1 n, ∀ R : ℝ, (k : ℝ) < R →
        tropPartialCounting (tropInv g) j (Set.Icc (-(k : ℝ)) (k : ℝ)) R = 0 := fun j hj R hR ↦
      le_antisymm
        ((tropPartialCounting_le_tropCounting hgm.tropInv hj
          (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)).trans_eq (hN0 j hj R))
        (tropPartialCounting_nonneg hgm.tropInv hj _ R)
    have hodd0 : ∀ j ∈ (Finset.Icc 1 n).filter Odd,
        |tropCounting (tropInv (tropShift g (k : ℝ))) j r - tropCounting (tropInv g) j r| = 0 := by
      intro j hj
      have hj' := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
      have hodd := (Finset.mem_filter.mp hj).2
      obtain ⟨hlo, hhi⟩ := tropCounting_tropShift_odd_bounds hgm hk_nn hj' hodd r
      rw [hN0 j hj' (r - k)] at hlo
      rw [hN0 j hj' (r + k)] at hhi
      rw [hN0 j hj' r, show tropCounting (tropInv (tropShift g (k : ℝ))) j r = 0 by linarith,
        sub_zero, abs_zero]
    have heven_eq : ∀ j ∈ (Finset.Icc 1 n).filter Even,
        |tropCounting (tropInv (tropShift g (k : ℝ))) j r - tropCounting (tropInv g) j r| =
          |tropPartialCounting (tropInv (tropShift g (k : ℝ))) j (Set.Icc (-(2 * (k : ℝ))) 0) r -
            tropPartialCounting (tropInv g) j (Set.Icc (-(k : ℝ)) (k : ℝ)) r| := by
      intro j hj
      have hj' := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
      obtain ⟨hlo, hhi⟩ := tropCounting_tropShift_sub_partial_bounds hgm hk_nn hj' hr2k
      rw [hN0 j hj' (r - k), hP0 j hj' (r - k) (by linarith), sub_self] at hlo
      rw [hN0 j hj' (r + k), hP0 j hj' (r + k) (by linarith), sub_self] at hhi
      have heq : tropCounting (tropInv (tropShift g (k : ℝ))) j r =
          tropPartialCounting (tropInv (tropShift g (k : ℝ))) j (Set.Icc (-(2 * (k : ℝ))) 0) r :=
        by linarith
      rw [heq, hN0 j hj' r, hP0 j hj' r (by linarith)]
    rw [sum_Icc_odd_add_even n, ← sum_Icc_even_eq n (fun j ↦
        |tropPartialCounting (tropInv (tropShift g (k : ℝ))) j (Set.Icc (-(2 * (k : ℝ))) 0) r -
          tropPartialCounting (tropInv g) j (Set.Icc (-(k : ℝ)) (k : ℝ)) r|),
      Finset.sum_eq_zero hodd0, zero_add, Finset.sum_congr rfl heven_eq, sub_self, abs_zero]
    exact mul_nonneg hε.le
      (div_nonneg (tropCartanChar_nonneg hf hr0.le) (Real.rpow_pos_of_pos hr0 σ).le)

/-! ### 4. Casoratian vs. Diagonal Shift Pointwise Bound (Eq. ) -/

private lemma tropCasoratian_sub_diagShift_abs_le {m : ℕ} (f : Fin (m + 1) → ℝ → ℝ)
    (l : Fin (m + 1)) (x : ℝ) :
    |tropCasoratian f x - ∑ i : Fin (m + 1), tropShift (f i) (i : ℝ) x| ≤
      2 * ∑ i : Fin (m + 1), ∑ k : Fin (m + 1),
        |tropDiv (f i) (f l) (x + (k : ℝ)) - tropDiv (f i) (f l) x| := by
  let g : Fin (m + 1) → ℝ → ℝ := fun i ↦ tropDiv (f i) (f l)
  have hf_eq : f = fun i ↦ tropMul (g i) (f l) := by
    ext i t; simp [g, tropMul_apply, tropDiv_apply]
  have hcas : tropCasoratian f x =
      (∑ j : Fin (m + 1), tropShift (f l) (j : ℝ) x) + tropCasoratian g x := by
    conv_lhs => rw [hf_eq]
    exact tropCasoratian_tropMul_apply g (f l) x
  have hdiag : (∑ i : Fin (m + 1), tropShift (f i) (i : ℝ) x) =
      (∑ i : Fin (m + 1), tropShift (g i) (i : ℝ) x) +
        ∑ i : Fin (m + 1), tropShift (f l) (i : ℝ) x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [g, tropShift_apply, tropDiv_apply]
  obtain ⟨π, hπ⟩ := exists_tropCasoratian_eq g x
  have hdiff : tropCasoratian f x - ∑ i : Fin (m + 1), tropShift (f i) (i : ℝ) x =
      ∑ i : Fin (m + 1), (g i (x + ((π i : ℕ) : ℝ)) - g i (x + (i : ℝ))) := by
    rw [hcas, hdiag, hπ]
    have hsub : (∑ i : Fin (m + 1), tropShift (g i) ((π i : ℕ) : ℝ) x) -
        ∑ i : Fin (m + 1), tropShift (g i) (i : ℝ) x =
      ∑ i : Fin (m + 1), (g i (x + ((π i : ℕ) : ℝ)) - g i (x + (i : ℝ))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [tropShift_apply]
    linarith
  rw [hdiff]
  calc |∑ i : Fin (m + 1), (g i (x + ((π i : ℕ) : ℝ)) - g i (x + (i : ℝ)))|
      ≤ ∑ i : Fin (m + 1), |g i (x + ((π i : ℕ) : ℝ)) - g i (x + (i : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (m + 1),
          (|g i (x + ((π i : ℕ) : ℝ)) - g i x| + |g i (x + (i : ℝ)) - g i x|) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have := abs_sub_le (g i (x + ((π i : ℕ) : ℝ))) (g i x) (g i (x + (i : ℝ)))
        rwa [abs_sub_comm (g i x) (g i (x + (i : ℝ)))] at this
    _ ≤ ∑ i : Fin (m + 1),
          (2 * ∑ k : Fin (m + 1), |g i (x + (k : ℝ)) - g i x|) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 : |g i (x + ((π i : ℕ) : ℝ)) - g i x| ≤
            ∑ k : Fin (m + 1), |g i (x + (k : ℝ)) - g i x| :=
          Finset.single_le_sum (f := fun k : Fin (m + 1) ↦ |g i (x + (k : ℝ)) - g i x|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (π i))
        have h2 : |g i (x + (i : ℝ)) - g i x| ≤
            ∑ k : Fin (m + 1), |g i (x + (k : ℝ)) - g i x| :=
          Finset.single_le_sum (f := fun k : Fin (m + 1) ↦ |g i (x + (k : ℝ)) - g i x|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
        linarith
    _ = 2 * ∑ i : Fin (m + 1), ∑ k : Fin (m + 1), |g i (x + (k : ℝ)) - g i x| := by
        rw [Finset.mul_sum]

/-- **Eq. **: Pointwise comparison between the averaged Casoratian
`(C_0(f)(r) + C_0(f)(-r)) / 2` and the averaged diagonal shift sum
`∑_i (f_i(r + i) + f_i(-r + i)) / 2`, outside a measurable set of finite logarithmic measure. -/
theorem tropCasoratian_sub_diagShift_estimate {n m : ℕ} {f : Fin (m + 1) → ℝ → ℝ}
    (hf : IsTropHolomorphicCurve n m f) (l : Fin (m + 1))
    (hwd : ∀ i : Fin (m + 1), IsWellDefinedTropical n (tropDiv (f i) (f l)))
    (hord : MeasureTheory.logHyperOrder (tropCartanChar f) < 1)
    {σ : ℝ} (hσpos : 0 < σ)
    (hσlt : ENNReal.ofReal σ < 1 - MeasureTheory.logHyperOrder (tropCartanChar f)) :
    ∃ E : Set ℝ, MeasurableSet E ∧ MeasureTheory.HasFiniteLogMeasure E ∧
      ∀ ε > 0, ∀ᶠ r in Filter.atTop, r ∉ E →
        |(tropCasoratian f r + tropCasoratian f (-r)) / 2 -
            ∑ i : Fin (m + 1),
              (tropShift (f i) (i : ℝ) r + tropShift (f i) (i : ℝ) (-r)) / 2| ≤
          ε * (tropCartanChar f r / r ^ σ) := by
  classical
  let g : Fin (m + 1) → ℝ → ℝ := fun i ↦ tropDiv (f i) (f l)
  have hpair : ∀ p ∈ (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))),
      ∃ E : Set ℝ, MeasurableSet E ∧ MeasureTheory.HasFiniteLogMeasure E ∧
        ∀ ε' > 0, ∀ᶠ r in Filter.atTop, r ∉ E →
          |g p.1 (r + (p.2 : ℝ)) - g p.1 r| ≤ ε' * (tropCartanChar f r / r ^ σ) ∧
          |g p.1 (-r + (p.2 : ℝ)) - g p.1 (-r)| ≤ ε' * (tropCartanChar f r / r ^ σ) := by
    intro p _
    rcases p with ⟨i, k⟩
    by_cases hk0 : (k : ℕ) = 0
    · refine ⟨∅, MeasurableSet.empty, MeasureTheory.hasFiniteLogMeasure_empty, fun ε' hε' ↦ ?_⟩
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr0 _
      have hdiv : 0 ≤ ε' * (tropCartanChar f r / r ^ σ) :=
        mul_nonneg hε'.le (div_nonneg (tropCartanChar_nonneg hf hr0.le)
          (Real.rpow_pos_of_pos hr0 σ).le)
      simp [hk0, hdiv]
    · by_cases hconst : ∃ C : ℝ, ∀ x : ℝ, g i x = C
      · rcases hconst with ⟨C, hC⟩
        refine ⟨∅, MeasurableSet.empty, MeasureTheory.hasFiniteLogMeasure_empty, fun ε' hε' ↦ ?_⟩
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr0 _
        have hdiv : 0 ≤ ε' * (tropCartanChar f r / r ^ σ) :=
          mul_nonneg hε'.le (div_nonneg (tropCartanChar_nonneg hf hr0.le)
            (Real.rpow_pos_of_pos hr0 σ).le)
        rw [hC (r + (k : ℝ)), hC r, hC (-r + (k : ℝ)), hC (-r), sub_self, abs_zero]
        exact ⟨hdiv, hdiv⟩
      · have hkc : ((k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
        obtain ⟨D, hD⟩ := exists_tropChar_div_le_tropCartanChar hf i l
        have hg_ord_le : tropHyperOrder n (g i) ≤ MeasureTheory.logHyperOrder (tropCartanChar f) :=
          MeasureTheory.logHyperOrder_le_of_eventually_le 1 D <| by
            filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr0
            exact ⟨tropChar_nonneg (hwd i).1 r, by linarith [hD r hr0]⟩
        have hg_ord : tropHyperOrder n (g i) < 1 := lt_of_le_of_lt hg_ord_le hord
        have hg_σlt : ENNReal.ofReal σ < 1 - tropHyperOrder n (g i) :=
          lt_of_lt_of_le hσlt (tsub_le_tsub_left hg_ord_le 1)
        obtain ⟨E₁, hE₁_meas, hE₁_fin, hE₁_ev⟩ :=
          pointwise_tropLogDeriv_estimate (hwd i) hkc hg_ord hσpos hg_σlt (Or.inl rfl)
        obtain ⟨E₂, hE₂_meas, hE₂_fin, hE₂_ev⟩ :=
          pointwise_tropLogDeriv_estimate (hwd i) hkc hg_ord hσpos hg_σlt (Or.inr rfl)
        have hT_tend : Filter.Tendsto (tropCartanChar f) Filter.atTop Filter.atTop := by
          have hg_tend := tropChar_tendsto_atTop_of_not_const (hwd i).1 hconst
          refine Filter.tendsto_atTop_mono' Filter.atTop ?_ (hg_tend.atTop_add (tendsto_const_nhds
            (x := -D)))
          filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr0
          linarith [hD r hr0]
        refine ⟨E₁ ∪ E₂, hE₁_meas.union hE₂_meas, hE₁_fin.union hE₂_fin, fun ε' hε' ↦ ?_⟩
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hT_tend.eventually_ge_atTop D,
          hE₁_ev (ε' / 2) (by positivity), hE₂_ev (ε' / 2) (by positivity)] with
          r hr0 hrD hr1 hr2 hrE
        have h1 : |g i (r + (k : ℝ)) - g i r| ≤ (ε' / 2) * (tropChar n (g i) r / r ^ σ) := by
          simpa only [one_mul] using hr1 fun h ↦ hrE (Or.inl h)
        have h2 : |g i (-r + (k : ℝ)) - g i (-r)| ≤ (ε' / 2) * (tropChar n (g i) r / r ^ σ) := by
          simpa only [neg_one_mul] using hr2 fun h ↦ hrE (Or.inr h)
        have hTg_le : tropChar n (g i) r ≤ 2 * tropCartanChar f r := by linarith [hD r hr0]
        have hdiv_le : tropChar n (g i) r / r ^ σ ≤ 2 * (tropCartanChar f r / r ^ σ) := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right hTg_le (Real.rpow_pos_of_pos hr0 σ).le
        exact ⟨by nlinarith, by nlinarith⟩
  obtain ⟨E, hE_meas, hE_fin, hE_ev⟩ := exists_hasFiniteLogMeasure_finset Finset.univ hpair
  refine ⟨E, hE_meas, hE_fin, fun ε hε ↦ ?_⟩
  let M : ℝ := 2 * ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)
  have hM_pos : 0 < M := by positivity
  let ε' : ℝ := ε / M
  have hε'_pos : 0 < ε' := div_pos hε hM_pos
  filter_upwards [hE_ev ε' hε'_pos] with r hr hnot
  have hall := hr hnot
  have hrew :
      (tropCasoratian f r + tropCasoratian f (-r)) / 2 -
        ∑ i : Fin (m + 1), (tropShift (f i) (i : ℝ) r + tropShift (f i) (i : ℝ) (-r)) / 2 =
      ((tropCasoratian f r - ∑ i : Fin (m + 1), tropShift (f i) (i : ℝ) r) +
        (tropCasoratian f (-r) - ∑ i : Fin (m + 1), tropShift (f i) (i : ℝ) (-r))) / 2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib]; ring
  rw [hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hbound_pos : |tropCasoratian f r - ∑ i : Fin (m + 1), tropShift (f i) (i : ℝ) r| ≤
      ε * (tropCartanChar f r / r ^ σ) := by
    calc |tropCasoratian f r - ∑ i : Fin (m + 1), tropShift (f i) (i : ℝ) r|
        ≤ 2 * ∑ i : Fin (m + 1), ∑ k : Fin (m + 1), |g i (r + (k : ℝ)) - g i r| :=
          tropCasoratian_sub_diagShift_abs_le f l r
      _ ≤ 2 * ∑ i : Fin (m + 1), ∑ k : Fin (m + 1), ε' * (tropCartanChar f r / r ^ σ) := by
          gcongr with i _ k _
          exact (hall (i, k) (Finset.mem_univ _)).1
      _ = M * ε' * (tropCartanChar f r / r ^ σ) := by
          simp [M]; ring
      _ = ε * (tropCartanChar f r / r ^ σ) := by
          dsimp only [ε']; rw [mul_div_cancel₀ _ hM_pos.ne']
  have hbound_neg : |tropCasoratian f (-r) - ∑ i : Fin (m + 1), tropShift (f i) (i : ℝ) (-r)| ≤
      ε * (tropCartanChar f r / r ^ σ) := by
    calc |tropCasoratian f (-r) - ∑ i : Fin (m + 1), tropShift (f i) (i : ℝ) (-r)|
        ≤ 2 * ∑ i : Fin (m + 1), ∑ k : Fin (m + 1), |g i (-r + (k : ℝ)) - g i (-r)| :=
          tropCasoratian_sub_diagShift_abs_le f l (-r)
      _ ≤ 2 * ∑ i : Fin (m + 1), ∑ k : Fin (m + 1), ε' * (tropCartanChar f r / r ^ σ) := by
          gcongr with i _ k _
          exact (hall (i, k) (Finset.mem_univ _)).2
      _ = M * ε' * (tropCartanChar f r / r ^ σ) := by
          simp [M]; ring
      _ = ε * (tropCartanChar f r / r ^ σ) := by
          dsimp only [ε']; rw [mul_div_cancel₀ _ hM_pos.ne']
  have htri := abs_add_le
    (tropCasoratian f r - ∑ i : Fin (m + 1), tropShift (f i) (i : ℝ) r)
    (tropCasoratian f (-r) - ∑ i : Fin (m + 1), tropShift (f i) (i : ℝ) (-r))
  linarith

/-! ### 5. Theorem 6.2 and Corollary 6.4 -/

private lemma jensen_casoratian_counting_diff {n m : ℕ} {f : Fin (m + 1) → ℝ → ℝ}
    (hf : IsTropHolomorphicCurve n m f) {r : ℝ} (hr : 0 < r) :
    (∑ i : Fin (m + 1), ∑ j ∈ Finset.Icc 1 n, tropCounting (tropInv (f i)) j r) -
        ∑ j ∈ Finset.Icc 1 n, tropCounting (tropInv (tropCasoratian f)) j r =
      (∑ i : Fin (m + 1), ∑ j ∈ Finset.Icc 1 n,
          (tropCounting (tropInv (f i)) j r -
            tropCounting (tropInv (tropShift (f i) (i : ℝ))) j r)) -
        (∑ j ∈ Finset.Icc 1 n,
          (tropCounting (tropCasoratian f) j r -
            ∑ i : Fin (m + 1), tropCounting (tropShift (f i) (i : ℝ)) j r)) -
        ((tropCasoratian f r + tropCasoratian f (-r)) / 2 -
          ∑ i : Fin (m + 1),
            (tropShift (f i) (i : ℝ) r + tropShift (f i) (i : ℝ) (-r)) / 2) +
        (tropCasoratian f 0 - ∑ i : Fin (m + 1), tropShift (f i) (i : ℝ) 0) := by
  have hC := sum_tropCounting_tropInv_sub_sum_tropCounting
    (tropCasoratian_meromorphic fun i ↦ hf.meromorphic i) hr
  have hS : ∀ i : Fin (m + 1),
      (∑ j ∈ Finset.Icc 1 n, tropCounting (tropInv (tropShift (f i) (i : ℝ))) j r) -
        (∑ j ∈ Finset.Icc 1 n, tropCounting (tropShift (f i) (i : ℝ)) j r) =
      (tropShift (f i) (i : ℝ) r + tropShift (f i) (i : ℝ) (-r)) / 2 -
        tropShift (f i) (i : ℝ) 0 := fun i ↦
    sum_tropCounting_tropInv_sub_sum_tropCounting ((hf.meromorphic i).tropShift (i : ℝ)) hr
  have hS_sum :
      (∑ i : Fin (m + 1),
          ∑ j ∈ Finset.Icc 1 n, tropCounting (tropInv (tropShift (f i) (i : ℝ))) j r) -
        (∑ i : Fin (m + 1), ∑ j ∈ Finset.Icc 1 n, tropCounting (tropShift (f i) (i : ℝ)) j r) =
      (∑ i : Fin (m + 1), (tropShift (f i) (i : ℝ) r + tropShift (f i) (i : ℝ) (-r)) / 2) -
        ∑ i : Fin (m + 1), tropShift (f i) (i : ℝ) 0 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hS i
  have hswap :
      ∑ j ∈ Finset.Icc 1 n,
          (tropCounting (tropCasoratian f) j r -
            ∑ i : Fin (m + 1), tropCounting (tropShift (f i) (i : ℝ)) j r) =
        (∑ j ∈ Finset.Icc 1 n, tropCounting (tropCasoratian f) j r) -
          ∑ i : Fin (m + 1), ∑ j ∈ Finset.Icc 1 n, tropCounting (tropShift (f i) (i : ℝ)) j r := by
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
  have hdiff_i :
      ∑ i : Fin (m + 1), ∑ j ∈ Finset.Icc 1 n,
          (tropCounting (tropInv (f i)) j r -
            tropCounting (tropInv (tropShift (f i) (i : ℝ))) j r) =
        (∑ i : Fin (m + 1), ∑ j ∈ Finset.Icc 1 n, tropCounting (tropInv (f i)) j r) -
          ∑ i : Fin (m + 1),
            ∑ j ∈ Finset.Icc 1 n, tropCounting (tropInv (tropShift (f i) (i : ℝ))) j r := by
    simp only [Finset.sum_sub_distrib]
  rw [hswap, hdiff_i]
  linarith

/-- **Theorem 6.2** (, Eqs. –): Truncated Second
Main Theorem inequality for an `n`-th tropical holomorphic curve with reduced representation `f`
and hyper-order `< 1`, outside a measurable set of finite logarithmic measure. -/
theorem tropTruncatedSMT_estimate {n m : ℕ} {f : Fin (m + 1) → ℝ → ℝ}
    (hf : IsReducedRep n m f) (l : Fin (m + 1))
    (hwd : ∀ i : Fin (m + 1), IsWellDefinedTropical n (tropDiv (f i) (f l)))
    (hord : MeasureTheory.logHyperOrder (tropCartanChar f) < 1)
    {σ : ℝ} (hσpos : 0 < σ)
    (hσlt : ENNReal.ofReal σ < 1 - MeasureTheory.logHyperOrder (tropCartanChar f)) :
    ∃ E : Set ℝ, MeasurableSet E ∧ MeasureTheory.HasFiniteLogMeasure E ∧
      ∀ ε > 0, ∀ᶠ r in Filter.atTop, r ∉ E →
        |(∑ i : Fin (m + 1), ∑ j ∈ Finset.Icc 1 n, tropCounting (tropInv (f i)) j r) -
            ∑ j ∈ Finset.Icc 1 n, tropCounting (tropInv (tropCasoratian f)) j r| ≤
          (∑ j ∈ Finset.Icc 1 n,
              |tropCounting (tropCasoratian f) j r -
                ∑ i : Fin (m + 1), tropCounting (tropShift (f i) (i : ℝ)) j r|) +
            (∑ i : Fin (m + 1), ∑ j ∈ Finset.Icc 1 (n / 2),
              |tropPartialCounting (tropInv (tropShift (f i) (i : ℝ))) (2 * j)
                  (Set.Icc (-(2 * (i : ℝ))) 0) r -
                tropPartialCounting (tropInv (f i)) (2 * j)
                  (Set.Icc (-(i : ℝ)) (i : ℝ)) r|) +
            ε * (tropCartanChar f r / r ^ σ) := by
  classical
  by_cases hconst : ∀ i : Fin (m + 1), ∃ c : ℝ, ∀ x : ℝ, tropDiv (f i) (f l) x = c
  · -- Case 1: constant projective curve (`f i = f l + c i`)
    choose c hc using hconst
    have hfi_eq : ∀ i : Fin (m + 1), f i = f l + fun _ ↦ c i := fun i ↦ by
      ext x
      have h := hc i x
      rw [tropDiv_apply] at h
      simp only [Pi.add_apply]; linarith
    have hcas_eq : ∀ x : ℝ,
        tropCasoratian f x = ∑ i : Fin (m + 1), tropShift (f i) (i : ℝ) x := fun x ↦ by
      have hterm : ∀ π : Equiv.Perm (Fin (m + 1)),
          (∑ i : Fin (m + 1), tropShift (f i) ((π i : ℕ) : ℝ) x) =
            ∑ i : Fin (m + 1), tropShift (f i) (i : ℝ) x := fun π ↦ by
        have h1 : ∀ σ : Equiv.Perm (Fin (m + 1)),
            (∑ i : Fin (m + 1), tropShift (f i) ((σ i : ℕ) : ℝ) x) =
              (∑ i : Fin (m + 1), f l (x + (i : ℝ))) + ∑ i : Fin (m + 1), c i := fun σ ↦ by
          have hadd : (∑ i : Fin (m + 1), tropShift (f i) ((σ i : ℕ) : ℝ) x) =
              (∑ i : Fin (m + 1), f l (x + ((σ i : ℕ) : ℝ))) + ∑ i : Fin (m + 1), c i := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [tropShift_apply, hfi_eq i]; simp
          rw [hadd, Equiv.sum_comp σ (fun j : Fin (m + 1) ↦ f l (x + (j : ℝ)))]
        rw [h1 π, ← h1 1]
        rfl
      refine le_antisymm (tropCasoratian_le_iff.mpr fun π ↦ (hterm π).le) ?_
      simpa only [Equiv.Perm.coe_one, id_eq] using le_tropCasoratian f 1 x
    have hj_zero : ∀ i : Fin (m + 1), ∀ x : ℝ, ∀ j ∈ Set.Icc 1 n, tropJump (f i) j x = 0 := by
      have hjump_eq : ∀ i : Fin (m + 1), ∀ x : ℝ, ∀ j ∈ Set.Icc 1 n,
          tropJump (f i) j x = tropJump (f l) j x := fun i x j hj ↦ by
        rw [hfi_eq i, tropJump_add (hf.1.meromorphic l) (isTropicalMeromorphic_const n (c i))]
        have hconst0 : tropJump (fun _ ↦ c i) j x = 0 := by
          rw [tropJump_def, show (fun _ : ℝ ↦ c i) = fun t ↦ (Polynomial.C (c i)).eval t by
            ext; simp, rightPoly_poly, leftPoly_poly]
          have hj0 : j ≠ 0 := Nat.one_le_iff_ne_zero.mp hj.1
          rw [show Polynomial.derivative^[j] (Polynomial.C (c i)) = 0 by
            obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
            rw [Function.iterate_succ_apply, Polynomial.derivative_C]
            clear hj0 hj
            induction k with
            | zero => rfl
            | succ k ih => rw [Function.iterate_succ_apply', ih, Polynomial.derivative_zero]]
          simp
        linarith
      intro i x j hj
      obtain ⟨i₀, hi₀⟩ := hf.2 x j hj
      rw [hjump_eq i x j hj, ← hjump_eq i₀ x j hj, hi₀]
    refine ⟨∅, MeasurableSet.empty, MeasureTheory.hasFiniteLogMeasure_empty, fun ε hε ↦ ?_⟩
    filter_upwards [Filter.eventually_gt_atTop (max (2 * (m : ℝ)) 0)] with r hr _
    have hr2m : 2 * (m : ℝ) < r := lt_of_le_of_lt (le_max_left _ _) hr
    have hr0 : 0 < r := lt_of_le_of_lt (le_max_right _ _) hr
    have hid := jensen_casoratian_counting_diff hf.1 hr0
    rw [hcas_eq r, hcas_eq (-r), hcas_eq 0] at hid
    have havg0 :
        ((∑ i : Fin (m + 1), tropShift (f i) (i : ℝ) r) +
          ∑ i : Fin (m + 1), tropShift (f i) (i : ℝ) (-r)) / 2 -
        ∑ i : Fin (m + 1), (tropShift (f i) (i : ℝ) r + tropShift (f i) (i : ℝ) (-r)) / 2 = 0 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, sub_self]
    rw [havg0, sub_zero, sub_self, add_zero] at hid
    have hshift_eq : ∀ i : Fin (m + 1),
        ∑ j ∈ Finset.Icc 1 n,
            |tropCounting (tropInv (f i)) j r -
              tropCounting (tropInv (tropShift (f i) (i : ℝ))) j r| =
          ∑ j ∈ Finset.Icc 1 (n / 2),
            |tropPartialCounting (tropInv (tropShift (f i) (i : ℝ))) (2 * j)
                (Set.Icc (-(2 * (i : ℝ))) 0) r -
              tropPartialCounting (tropInv (f i)) (2 * j)
                (Set.Icc (-(i : ℝ)) (i : ℝ)) r| := fun i ↦ by
      have hi_le_m : (i : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)
      have hr2i : 2 * (i : ℝ) < r := by linarith
      have hi_nn : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i.1
      have hinv_ent : IsTropicalEntire n (tropInv (f i)) :=
        ⟨(hf.1.meromorphic i).tropInv, fun x j hj ↦ by
          rw [show tropJump (tropInv (f i)) j x = -tropJump (f i) j x from tropJump_neg _ j x,
            hj_zero i x j hj, neg_zero]⟩
      have hN0 : ∀ j ∈ Set.Icc 1 n, ∀ R : ℝ, tropCounting (tropInv (f i)) j R = 0 := fun j hj R ↦
        tropCounting_eq_zero_of_entire hinv_ent hj R
      have hP0 : ∀ j ∈ Set.Icc 1 n, ∀ R : ℝ, (i : ℝ) < R →
          tropPartialCounting (tropInv (f i)) j (Set.Icc (-(i : ℝ)) (i : ℝ)) R = 0 :=
        fun j hj R hR ↦
          le_antisymm
            ((tropPartialCounting_le_tropCounting (hf.1.meromorphic i).tropInv hj
              (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)).trans_eq (hN0 j hj R))
            (tropPartialCounting_nonneg (hf.1.meromorphic i).tropInv hj _ R)
      rw [sum_Icc_odd_add_even n, ← sum_Icc_even_eq n (fun j ↦
        |tropPartialCounting (tropInv (tropShift (f i) (i : ℝ))) j
            (Set.Icc (-(2 * (i : ℝ))) 0) r -
          tropPartialCounting (tropInv (f i)) j (Set.Icc (-(i : ℝ)) (i : ℝ)) r|)]
      have hodd0 : ∀ j ∈ (Finset.Icc 1 n).filter Odd,
          |tropCounting (tropInv (f i)) j r -
            tropCounting (tropInv (tropShift (f i) (i : ℝ))) j r| = 0 := by
        intro j hj
        have hj' := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
        obtain ⟨hlo, hhi⟩ := tropCounting_tropShift_odd_bounds (hf.1.meromorphic i) hi_nn hj'
          (Finset.mem_filter.mp hj).2 r
        rw [hN0 j hj' (r - i)] at hlo
        rw [hN0 j hj' (r + i)] at hhi
        rw [hN0 j hj' r, show tropCounting (tropInv (tropShift (f i) (i : ℝ))) j r = 0 by linarith,
          sub_zero, abs_zero]
      have hev : ∀ j ∈ (Finset.Icc 1 n).filter Even,
          |tropCounting (tropInv (f i)) j r -
            tropCounting (tropInv (tropShift (f i) (i : ℝ))) j r| =
          |tropPartialCounting (tropInv (tropShift (f i) (i : ℝ))) j
              (Set.Icc (-(2 * (i : ℝ))) 0) r -
            tropPartialCounting (tropInv (f i)) j (Set.Icc (-(i : ℝ)) (i : ℝ)) r| := by
        intro j hj
        have hj' := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
        obtain ⟨hlo, hhi⟩ :=
          tropCounting_tropShift_sub_partial_bounds (hf.1.meromorphic i) hi_nn hj' hr2i
        rw [hN0 j hj' (r - i), hP0 j hj' (r - i) (by linarith), sub_self] at hlo
        rw [hN0 j hj' (r + i), hP0 j hj' (r + i) (by linarith), sub_self] at hhi
        have heq : tropCounting (tropInv (tropShift (f i) (i : ℝ))) j r =
            tropPartialCounting (tropInv (tropShift (f i) (i : ℝ))) j
              (Set.Icc (-(2 * (i : ℝ))) 0) r := by linarith
        rw [abs_sub_comm, heq, hN0 j hj' r, hP0 j hj' r (by linarith)]
      rw [Finset.sum_eq_zero hodd0, zero_add]
      exact Finset.sum_congr rfl hev
    have htri1 := abs_sub_le
      (∑ i : Fin (m + 1), ∑ j ∈ Finset.Icc 1 n,
        (tropCounting (tropInv (f i)) j r - tropCounting (tropInv (tropShift (f i) (i : ℝ))) j r))
      0
      (∑ j ∈ Finset.Icc 1 n,
        (tropCounting (tropCasoratian f) j r -
          ∑ i : Fin (m + 1), tropCounting (tropShift (f i) (i : ℝ)) j r))
    simp only [sub_zero, zero_sub, abs_neg] at htri1
    have hbound1 :
        |∑ i : Fin (m + 1), ∑ j ∈ Finset.Icc 1 n,
            (tropCounting (tropInv (f i)) j r -
              tropCounting (tropInv (tropShift (f i) (i : ℝ))) j r)| ≤
          ∑ i : Fin (m + 1), ∑ j ∈ Finset.Icc 1 (n / 2),
            |tropPartialCounting (tropInv (tropShift (f i) (i : ℝ))) (2 * j)
                (Set.Icc (-(2 * (i : ℝ))) 0) r -
              tropPartialCounting (tropInv (f i)) (2 * j)
                (Set.Icc (-(i : ℝ)) (i : ℝ)) r| := by
      calc _ ≤ ∑ i : Fin (m + 1), |∑ j ∈ Finset.Icc 1 n,
                (tropCounting (tropInv (f i)) j r -
                  tropCounting (tropInv (tropShift (f i) (i : ℝ))) j r)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin (m + 1), ∑ j ∈ Finset.Icc 1 n,
              |tropCounting (tropInv (f i)) j r -
                tropCounting (tropInv (tropShift (f i) (i : ℝ))) j r| :=
            Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ = _ := Finset.sum_congr rfl fun i _ ↦ hshift_eq i
    have hbound2 :
        |∑ j ∈ Finset.Icc 1 n,
            (tropCounting (tropCasoratian f) j r -
              ∑ i : Fin (m + 1), tropCounting (tropShift (f i) (i : ℝ)) j r)| ≤
          ∑ j ∈ Finset.Icc 1 n,
            |tropCounting (tropCasoratian f) j r -
              ∑ i : Fin (m + 1), tropCounting (tropShift (f i) (i : ℝ)) j r| :=
      Finset.abs_sum_le_sum_abs _ _
    have herr_nn : 0 ≤ ε * (tropCartanChar f r / r ^ σ) :=
      mul_nonneg hε.le
        (div_nonneg (tropCartanChar_nonneg hf.1 hr0.le) (Real.rpow_pos_of_pos hr0 σ).le)
    rw [hid]
    linarith
  · -- Case 2: non-constant projective curve (`∃ i₀, ¬ const (f i₀ ⊘ f l)`)
    obtain ⟨i₀, hi₀_nc⟩ := not_forall.mp hconst
    obtain ⟨c₀, hc₀_pos, hc₀_ev⟩ :=
      tropChar_linear_lower_bound_of_not_const (hwd i₀).1 hi₀_nc
    obtain ⟨D₀, hD₀⟩ := exists_tropChar_div_le_tropCartanChar hf.1 i₀ l
    have hT_lin : ∀ᶠ r in Filter.atTop, (c₀ / 2) * r ≤ tropCartanChar f r := by
      filter_upwards [hc₀_ev, Filter.eventually_gt_atTop (max (2 * D₀ / c₀) 0)] with r hcr hr
      have hr0 : 0 < r := lt_of_le_of_lt (le_max_right _ _) hr
      have hD_le : D₀ ≤ (c₀ / 2) * r := by
        have hlt := lt_of_le_of_lt (le_max_left _ _) hr
        have := (div_lt_iff₀ hc₀_pos).mp hlt
        linarith
      linarith [hD₀ r hr0]
    obtain ⟨E₁, hE₁_meas, hE₁_fin, hE₁_ev⟩ := exists_hasFiniteLogMeasure_finset Finset.univ
      (fun i _ ↦ tropShift_counting_diff_estimate hf.1 hord hσpos hσlt i i.1)
    obtain ⟨E₂, hE₂_meas, hE₂_fin, hE₂_ev⟩ :=
      tropCasoratian_sub_diagShift_estimate hf.1 l hwd hord hσpos hσlt
    refine ⟨E₁ ∪ E₂, hE₁_meas.union hE₂_meas, hE₁_fin.union hE₂_fin, fun ε hε ↦ ?_⟩
    let K₀ : ℝ := |tropCasoratian f 0 - ∑ i : Fin (m + 1), tropShift (f i) (i : ℝ) 0|
    have hσ_lt1 : σ < 1 := sigma_lt_one_of_ofReal_lt hσlt
    have hK₀_ev : ∀ᶠ r in Filter.atTop, K₀ ≤ (ε / 3) * (tropCartanChar f r / r ^ σ) := by
      have hη_pos : 0 < 1 - σ := sub_pos.mpr hσ_lt1
      have htend : Filter.Tendsto (fun r : ℝ ↦ (2 * K₀ / c₀) * r ^ (-(1 - σ)))
          Filter.atTop (𝓝 0) := by
        simpa [mul_zero] using (tendsto_rpow_neg_atTop hη_pos).const_mul (2 * K₀ / c₀)
      filter_upwards [hT_lin, Filter.eventually_gt_atTop (0 : ℝ),
        htend.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 3))] with r hrT hr0 hrK
      have hpow : r ^ (-(1 - σ)) * (r / r ^ σ) = 1 := by
        calc r ^ (-(1 - σ)) * (r / r ^ σ)
            = r ^ (-(1 - σ)) * (r ^ (1 : ℝ) * r ^ (-σ)) := by
              rw [Real.rpow_one, div_eq_mul_inv, ← Real.rpow_neg hr0.le]
          _ = r ^ (-(1 - σ) + 1 + -σ) := by
              rw [← Real.rpow_add hr0, ← Real.rpow_add hr0]; congr 1; ring
          _ = 1 := by rw [show -(1 - σ) + 1 + -σ = 0 by ring, Real.rpow_zero]
      have hdiv_ge : (c₀ / 2) * (r / r ^ σ) ≤ tropCartanChar f r / r ^ σ := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hrT (Real.rpow_pos_of_pos hr0 σ).le
      calc K₀ = (2 * K₀ / c₀ * r ^ (-(1 - σ))) * ((c₀ / 2) * (r / r ^ σ)) := by
            have h1 : (2 * K₀ / c₀) * (c₀ / 2) = K₀ := by field_simp [hc₀_pos.ne']
            calc K₀ = K₀ * 1 := (mul_one K₀).symm
              _ = ((2 * K₀ / c₀) * (c₀ / 2)) * (r ^ (-(1 - σ)) * (r / r ^ σ)) := by
                  rw [h1, hpow]
              _ = _ := by ring
        _ ≤ (ε / 3) * ((c₀ / 2) * (r / r ^ σ)) :=
            mul_le_mul_of_nonneg_right hrK (by positivity)
        _ ≤ (ε / 3) * (tropCartanChar f r / r ^ σ) :=
            mul_le_mul_of_nonneg_left hdiv_ge (by positivity)
    let ε₁ : ℝ := ε / (3 * ((m + 1 : ℕ) : ℝ))
    have hε₁_pos : 0 < ε₁ := by positivity
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hE₁_ev ε₁ hε₁_pos,
      hE₂_ev (ε / 3) (by positivity), hK₀_ev] with r hr0 hr1 hr2 hrK hrE
    have h1 := hr1 fun h ↦ hrE (Or.inl h)
    have h2 := hr2 fun h ↦ hrE (Or.inr h)
    have hid := jensen_casoratian_counting_diff hf.1 hr0
    have htri :
        |(∑ i : Fin (m + 1), ∑ j ∈ Finset.Icc 1 n, tropCounting (tropInv (f i)) j r) -
            ∑ j ∈ Finset.Icc 1 n, tropCounting (tropInv (tropCasoratian f)) j r| ≤
          (∑ i : Fin (m + 1), ∑ j ∈ Finset.Icc 1 n,
              |tropCounting (tropInv (tropShift (f i) (i : ℝ))) j r -
                tropCounting (tropInv (f i)) j r|) +
            (∑ j ∈ Finset.Icc 1 n,
              |tropCounting (tropCasoratian f) j r -
                ∑ i : Fin (m + 1), tropCounting (tropShift (f i) (i : ℝ)) j r|) +
            |(tropCasoratian f r + tropCasoratian f (-r)) / 2 -
              ∑ i : Fin (m + 1),
                (tropShift (f i) (i : ℝ) r + tropShift (f i) (i : ℝ) (-r)) / 2| + K₀ := by
      rw [hid]
      set A := ∑ i : Fin (m + 1), ∑ j ∈ Finset.Icc 1 n,
        (tropCounting (tropInv (f i)) j r - tropCounting (tropInv (tropShift (f i) (i : ℝ))) j r)
      set B := ∑ j ∈ Finset.Icc 1 n,
        (tropCounting (tropCasoratian f) j r -
          ∑ i : Fin (m + 1), tropCounting (tropShift (f i) (i : ℝ)) j r)
      set C := (tropCasoratian f r + tropCasoratian f (-r)) / 2 -
        ∑ i : Fin (m + 1), (tropShift (f i) (i : ℝ) r + tropShift (f i) (i : ℝ) (-r)) / 2
      set D := tropCasoratian f 0 - ∑ i : Fin (m + 1), tropShift (f i) (i : ℝ) 0
      have hA : |A| ≤ ∑ i : Fin (m + 1), ∑ j ∈ Finset.Icc 1 n,
          |tropCounting (tropInv (tropShift (f i) (i : ℝ))) j r -
            tropCounting (tropInv (f i)) j r| := by
        calc |A| ≤ ∑ i : Fin (m + 1), |∑ j ∈ Finset.Icc 1 n,
                  (tropCounting (tropInv (f i)) j r -
                    tropCounting (tropInv (tropShift (f i) (i : ℝ))) j r)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin (m + 1), ∑ j ∈ Finset.Icc 1 n,
                |tropCounting (tropInv (f i)) j r -
                  tropCounting (tropInv (tropShift (f i) (i : ℝ))) j r| :=
              Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
          _ = _ := Finset.sum_congr rfl fun i _ ↦
              Finset.sum_congr rfl fun j _ ↦ abs_sub_comm _ _
      have hB : |B| ≤ ∑ j ∈ Finset.Icc 1 n,
          |tropCounting (tropCasoratian f) j r -
            ∑ i : Fin (m + 1), tropCounting (tropShift (f i) (i : ℝ)) j r| :=
        Finset.abs_sum_le_sum_abs _ _
      have ht1 := abs_add_le (A - B - C) D
      have ht2 := abs_sub_le (A - B) 0 C
      have ht3 := abs_sub_le A 0 B
      simp only [sub_zero, zero_sub, abs_neg] at ht2 ht3
      change |A - B - C + D| ≤ _ + _ + |C| + |D|
      linarith
    have hshift_sum :
        (∑ i : Fin (m + 1), ∑ j ∈ Finset.Icc 1 n,
            |tropCounting (tropInv (tropShift (f i) (i : ℝ))) j r -
              tropCounting (tropInv (f i)) j r|) ≤
          (∑ i : Fin (m + 1), ∑ j ∈ Finset.Icc 1 (n / 2),
            |tropPartialCounting (tropInv (tropShift (f i) (i : ℝ))) (2 * j)
                (Set.Icc (-(2 * (i : ℝ))) 0) r -
              tropPartialCounting (tropInv (f i)) (2 * j)
                (Set.Icc (-(i : ℝ)) (i : ℝ)) r|) +
          (ε / 3) * (tropCartanChar f r / r ^ σ) := by
      have hsum_i :
          ∑ i : Fin (m + 1), ∑ j ∈ Finset.Icc 1 n,
              |tropCounting (tropInv (tropShift (f i) (i : ℝ))) j r -
                tropCounting (tropInv (f i)) j r| ≤
            ∑ i : Fin (m + 1),
              ((∑ j ∈ Finset.Icc 1 (n / 2),
                |tropPartialCounting (tropInv (tropShift (f i) (i : ℝ))) (2 * j)
                    (Set.Icc (-(2 * (i : ℝ))) 0) r -
                  tropPartialCounting (tropInv (f i)) (2 * j)
                    (Set.Icc (-(i : ℝ)) (i : ℝ)) r|) +
                ε₁ * (tropCartanChar f r / r ^ σ)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi := (abs_le.mp (h1 i (Finset.mem_univ i))).2
        linarith
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hsum_i
      have hcoef : ((m + 1 : ℕ) : ℝ) * (ε₁ * (tropCartanChar f r / r ^ σ)) =
          (ε / 3) * (tropCartanChar f r / r ^ σ) := by
        dsimp only [ε₁]
        have hmpos : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hmpos]
      linarith
    linarith

/-- Asymptotic `IsLittleO` form of Theorem 6.2 (, Eq. ). -/
theorem tropTruncatedSMT_isLittleO {n m : ℕ} {f : Fin (m + 1) → ℝ → ℝ}
    (hf : IsReducedRep n m f) (l : Fin (m + 1))
    (hwd : ∀ i : Fin (m + 1), IsWellDefinedTropical n (tropDiv (f i) (f l)))
    (hord : MeasureTheory.logHyperOrder (tropCartanChar f) < 1)
    {σ : ℝ} (hσpos : 0 < σ)
    (hσlt : ENNReal.ofReal σ < 1 - MeasureTheory.logHyperOrder (tropCartanChar f)) :
    ∃ E : Set ℝ, MeasurableSet E ∧ MeasureTheory.HasFiniteLogMeasure E ∧
      (fun r ↦ max
        (|(∑ i : Fin (m + 1), ∑ j ∈ Finset.Icc 1 n, tropCounting (tropInv (f i)) j r) -
            ∑ j ∈ Finset.Icc 1 n, tropCounting (tropInv (tropCasoratian f)) j r| -
          ((∑ j ∈ Finset.Icc 1 n,
              |tropCounting (tropCasoratian f) j r -
                ∑ i : Fin (m + 1), tropCounting (tropShift (f i) (i : ℝ)) j r|) +
            (∑ i : Fin (m + 1), ∑ j ∈ Finset.Icc 1 (n / 2),
              |tropPartialCounting (tropInv (tropShift (f i) (i : ℝ))) (2 * j)
                  (Set.Icc (-(2 * (i : ℝ))) 0) r -
                tropPartialCounting (tropInv (f i)) (2 * j)
                  (Set.Icc (-(i : ℝ)) (i : ℝ)) r|))) 0)
        =o[Filter.atTop ⊓ Filter.principal Eᶜ] (fun r ↦ tropCartanChar f r / r ^ σ) := by
  obtain ⟨E, hE_meas, hE_fin, hE_ev⟩ := tropTruncatedSMT_estimate hf l hwd hord hσpos hσlt
  refine ⟨E, hE_meas, hE_fin, isLittleO_of_eventually_notMem_abs_le'
    (fun r hr ↦ tropCartanChar_nonneg hf.1 hr) fun ε hε ↦ ?_⟩
  filter_upwards [hE_ev ε hε, Filter.eventually_gt_atTop (0 : ℝ)] with r hr hr0 hnot
  rw [abs_of_nonneg (le_max_right _ _)]
  have hdiv_nn : 0 ≤ ε * (tropCartanChar f r / r ^ σ) :=
    mul_nonneg hε.le (div_nonneg (tropCartanChar_nonneg hf.1 hr0.le)
      (Real.rpow_pos_of_pos hr0 σ).le)
  exact max_le (by linarith [hr hnot]) hdiv_nn

/-- **Corollary 6.4** (, Eqs. –): For a `1`-st tropical
holomorphic curve of hyper-order `< 1`, the sum of coordinate root counting functions equals the
Casoratian root counting function up to `o(T_f(r) / r^σ)` outside a measurable set of finite
logarithmic measure. -/
theorem tropTruncatedSMT_one_estimate {m : ℕ} {f : Fin (m + 1) → ℝ → ℝ}
    (hf : IsReducedRep 1 m f)
    (hord : MeasureTheory.logHyperOrder (tropCartanChar f) < 1)
    {σ : ℝ} (hσpos : 0 < σ)
    (hσlt : ENNReal.ofReal σ < 1 - MeasureTheory.logHyperOrder (tropCartanChar f)) :
    ∃ E : Set ℝ, MeasurableSet E ∧ MeasureTheory.HasFiniteLogMeasure E ∧
      ∀ ε > 0, ∀ᶠ r in Filter.atTop, r ∉ E →
        |(∑ i : Fin (m + 1), tropCounting (tropInv (f i)) 1 r) -
            tropCounting (tropInv (tropCasoratian f)) 1 r| ≤
          ε * (tropCartanChar f r / r ^ σ) := by
  have hwd : ∀ i : Fin (m + 1), IsWellDefinedTropical 1 (tropDiv (f i) (f 0)) := fun i ↦
    isWellDefinedTropical_of_one ((hf.1.meromorphic i).tropDiv (hf.1.meromorphic 0))
  obtain ⟨E, hE_meas, hE_fin, hE_ev⟩ := tropTruncatedSMT_estimate hf 0 hwd hord hσpos hσlt
  refine ⟨E, hE_meas, hE_fin, fun ε hε ↦ ?_⟩
  filter_upwards [hE_ev ε hε] with r hr hnot
  have h := hr hnot
  have hcas0 : tropCounting (tropCasoratian f) 1 r = 0 :=
    tropCounting_eq_zero_of_entire (tropCasoratian_entire_one hf.1) ⟨le_rfl, le_rfl⟩ r
  have hsh0 : ∀ i : Fin (m + 1), tropCounting (tropShift (f i) (i : ℝ)) 1 r = 0 := fun i ↦
    tropCounting_eq_zero_of_entire (tropShift_entire_one (hf.1 i) (i : ℝ)) ⟨le_rfl, le_rfl⟩ r
  simpa only [Finset.Icc_self, Finset.sum_singleton, hcas0, hsh0, Finset.sum_const_zero,
    sub_self, abs_zero, show (1 : ℕ) / 2 = 0 by norm_num, Finset.Icc_eq_empty_of_lt
      (by norm_num : (0 : ℕ) < 1), Finset.sum_empty, zero_add] using h

/-- Asymptotic `IsLittleO` form of Corollary 6.4 (, Eq. ). -/
theorem tropTruncatedSMT_one_isLittleO {m : ℕ} {f : Fin (m + 1) → ℝ → ℝ}
    (hf : IsReducedRep 1 m f)
    (hord : MeasureTheory.logHyperOrder (tropCartanChar f) < 1)
    {σ : ℝ} (hσpos : 0 < σ)
    (hσlt : ENNReal.ofReal σ < 1 - MeasureTheory.logHyperOrder (tropCartanChar f)) :
    ∃ E : Set ℝ, MeasurableSet E ∧ MeasureTheory.HasFiniteLogMeasure E ∧
      (fun r ↦ (∑ i : Fin (m + 1), tropCounting (tropInv (f i)) 1 r) -
          tropCounting (tropInv (tropCasoratian f)) 1 r)
        =o[Filter.atTop ⊓ Filter.principal Eᶜ] (fun r ↦ tropCartanChar f r / r ^ σ) := by
  obtain ⟨E, hE_meas, hE_fin, hE_ev⟩ := tropTruncatedSMT_one_estimate hf hord hσpos hσlt
  exact ⟨E, hE_meas, hE_fin,
    isLittleO_of_eventually_notMem_abs_le' (fun r hr ↦ tropCartanChar_nonneg hf.1 hr) hE_ev⟩

end Papers.arxiv_2602_03500
