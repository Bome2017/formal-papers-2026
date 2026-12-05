module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Risto Korhonen, Chengliang Tan, "n-th Tropical Nevanlinna Theory", arXiv:2602.03500,
https://arxiv.org/abs/2602.03500. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2602_03500.Entire

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite

/-!
# Foundations and Nevanlinna Functions for $n$-th Tropical Meromorphic Theory

Re-exports `PiecewisePoly`, `Defs`, `Telescoping`, and `Entire`, and defines the $n$-th tropical
Nevanlinna functions (Section 3 of `arXiv:2602.03500`): proximity function `tropProximity`
`m(r, f)`, integrated `j`-th counting functions `tropCounting` `N^{(j)}(r, f)` and partial
counting functions `tropPartialCounting`, characteristic function `tropChar` `T(r, f)`, the
$n$-th Tropical Jensen Formula (`tropJensenFormula`), and First Main Theorem / basic properties.

## Main declarations

* `Papers.arxiv_2602_03500.tropProximity`, `Papers.arxiv_2602_03500.tropCounting`,
  `Papers.arxiv_2602_03500.tropPartialCounting`, `Papers.arxiv_2602_03500.tropChar`:
  $n$-th tropical proximity, integrated counting, partial counting, and characteristic functions.
* `Papers.arxiv_2602_03500.tropJensenFormula`, `Papers.arxiv_2602_03500.tropChar_tropInv`:
  the $n$-th tropical Jensen formula (`3j`, `3j1`) and First Main Theorem
  `T(r, f) = T(r, -f) + f 0`.
* `Papers.arxiv_2602_03500.tropChar_nonneg`,
  `Papers.arxiv_2602_03500.tropChar_eq_tropProximity_of_entire`,
  `Papers.arxiv_2602_03500.tropChar_add_le`, `Papers.arxiv_2602_03500.tropChar_tropAdd_one_le`,
  `Papers.arxiv_2602_03500.tropChar_mono_one`,
  `Papers.arxiv_2602_03500.tropChar_tropShift_one_le`: core Nevanlinna inequalities and
  monotonicity/shift properties.

## Source correspondence

* Section 3 of `tropical_tan.tex` (`arXiv:2602.03500`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Polynomial

namespace Papers.arxiv_2602_03500

/-! ### 1. Proximity, Integrated Counting, and Characteristic Functions (Section 3) -/

/-- `n`-th max-plus proximity function `m(r, f) = (max (f r) 0 + max (f (-r)) 0) / 2`. -/
def tropProximity (f : ℝ → ℝ) (r : ℝ) : ℝ := (max (f r) 0 + max (f (-r)) 0) / 2

theorem tropProximity_def (f : ℝ → ℝ) (r : ℝ) :
    tropProximity f r = (max (f r) 0 + max (f (-r)) 0) / 2 := rfl

theorem tropProximity_nonneg (f : ℝ → ℝ) (r : ℝ) : 0 ≤ tropProximity f r := by
  rw [tropProximity_def]
  exact div_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _)) (by norm_num)

theorem tropProximity_neg_arg (f : ℝ → ℝ) (r : ℝ) :
    tropProximity (fun t ↦ f (-t)) r = tropProximity f r := by
  simp only [tropProximity_def, neg_neg, add_comm]

theorem tropProximity_sub_tropProximity_neg (f : ℝ → ℝ) (r : ℝ) :
    tropProximity f r - tropProximity (-f) r = (f r + f (-r)) / 2 := by
  rw [tropProximity_def, tropProximity_def]
  have h1 : max (f r) 0 - max ((-f) r) 0 = f r := by
    simp only [Pi.neg_apply]; rcases le_total (f r) 0 with h | h <;> simp [h]
  have h2 : max (f (-r)) 0 - max ((-f) (-r)) 0 = f (-r) := by
    simp only [Pi.neg_apply]; rcases le_total (f (-r)) 0 with h | h <;> simp [h]
  linarith

/-- Partial `j`-th integrated max-plus counting function `N_I^{(j)}(r, f)` summing pole
contributions `max (-tropJump f j x) 0 * (r - |x|)^j / 2` over `x ∈ [-r, r] ∩ I`. -/
def tropPartialCounting (f : ℝ → ℝ) (j : ℕ) (I : Set ℝ) (r : ℝ) : ℝ := by
  classical
  exact if h : ({x : ℝ | -r ≤ x ∧ x ≤ r ∧ tropJump f j x < 0} ∩ I).Finite then
    (∑ x ∈ h.toFinset, (-tropJump f j x) * (r - |x|) ^ j) / 2 else 0

theorem tropPartialCounting_def (f : ℝ → ℝ) (j : ℕ) (I : Set ℝ) (r : ℝ) :
    tropPartialCounting f j I r = by
      classical
      exact if h : ({x : ℝ | -r ≤ x ∧ x ≤ r ∧ tropJump f j x < 0} ∩ I).Finite then
        (∑ x ∈ h.toFinset, (-tropJump f j x) * (r - |x|) ^ j) / 2 else 0 := rfl

/-- `j`-th integrated max-plus counting function `N^{(j)}(r, f) = N_{(-r, r)}^{(j)}(r, f)`
(Eq. `3aN`). -/
def tropCounting (f : ℝ → ℝ) (j : ℕ) (r : ℝ) : ℝ :=
  tropPartialCounting f j (Set.Ioo (-r) r) r

theorem tropCounting_def (f : ℝ → ℝ) (j : ℕ) (r : ℝ) :
    tropCounting f j r = tropPartialCounting f j (Set.Ioo (-r) r) r := rfl

private lemma finite_poles_inter {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 n) (I : Set ℝ) (r : ℝ) :
    ({x : ℝ | -r ≤ x ∧ x ≤ r ∧ tropJump f j x < 0} ∩ I).Finite :=
  (finite_tropJump_ne_zero hf (-r) r).subset fun _ hx ↦
    ⟨⟨hx.1.1, hx.1.2.1⟩, j, Finset.mem_Icc.mp hj, hx.1.2.2.ne⟩

theorem tropPartialCounting_eq_sum {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f)
    {j : ℕ} (hj : j ∈ Set.Icc 1 n) (I : Set ℝ) (r : ℝ) {S : Finset ℝ}
    (hS : ∀ x ∈ Set.Icc (-r) r ∩ I, tropJump f j x < 0 → x ∈ S) :
    tropPartialCounting f j I r = by
      classical
      exact (∑ x ∈ S.filter (fun x ↦ x ∈ Set.Icc (-r) r ∩ I),
        max (-tropJump f j x) 0 * (r - |x|) ^ j) / 2 := by
  classical
  have hfin : ({x : ℝ | -r ≤ x ∧ x ≤ r ∧ tropJump f j x < 0} ∩ I).Finite :=
    finite_poles_inter hf (Finset.mem_Icc.mpr hj) I r
  rw [tropPartialCounting_def, dite_eq_left hfin]
  congr 1
  let P := hfin.toFinset
  let Q := S.filter (fun x ↦ x ∈ Set.Icc (-r) r ∩ I)
  have hsub : P ⊆ Q := fun x hx ↦ by
    have hmem := (Set.Finite.mem_toFinset _).mp hx
    exact Finset.mem_filter.mpr
      ⟨hS x ⟨⟨hmem.1.1, hmem.1.2.1⟩, hmem.2⟩ hmem.1.2.2, ⟨hmem.1.1, hmem.1.2.1⟩, hmem.2⟩
  refine (Finset.sum_congr rfl fun x hx ↦ ?_).trans (Finset.sum_subset hsub fun x hxQ hxP ↦ ?_)
  · have hneg : tropJump f j x < 0 := ((Set.Finite.mem_toFinset _).mp hx).1.2.2
    rw [max_eq_left (neg_nonneg.mpr hneg.le)]
  · have hxI := (Finset.mem_filter.mp hxQ).2
    have hge : 0 ≤ tropJump f j x := by
      by_contra hlt
      exact hxP ((Set.Finite.mem_toFinset _).mpr ⟨⟨hxI.1.1, hxI.1.2, not_le.mp hlt⟩, hxI.2⟩)
    rw [max_eq_right (neg_nonpos.mpr hge), zero_mul]

theorem tropCounting_eq_sum {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f)
    {j : ℕ} (hj : j ∈ Set.Icc 1 n) (r : ℝ) {S : Finset ℝ}
    (hS : ∀ x ∈ Set.Ioo (-r) r, tropJump f j x < 0 → x ∈ S) :
    tropCounting f j r =
      (∑ x ∈ S.filter (fun x ↦ -r < x ∧ x < r), max (-tropJump f j x) 0 * (r - |x|) ^ j) / 2 := by
  classical
  rw [tropCounting_def, tropPartialCounting_eq_sum hf hj (Set.Ioo (-r) r) r (S := S)]
  · congr 2; ext x
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ⟨h2.1.le, h2.2.le⟩, h2⟩⟩
  · exact fun x hx hneg ↦ hS x hx.2 hneg

theorem tropCounting_nonpos {j : ℕ} {f : ℝ → ℝ} {r : ℝ} (hr : r ≤ 0) :
    tropCounting f j r = 0 := by
  classical
  have hIoo : Set.Ioo (-r) r = ∅ := Set.Ioo_eq_empty (by linarith)
  have hemp : ({x : ℝ | -r ≤ x ∧ x ≤ r ∧ tropJump f j x < 0} ∩ Set.Ioo (-r) r).Finite := by
    rw [hIoo, Set.inter_empty]; exact Set.finite_empty
  rw [tropCounting_def, tropPartialCounting_def, dite_eq_left hemp]
  have h0 : hemp.toFinset = ∅ := by ext x; simp [hIoo]
  simp [h0]

theorem tropCounting_nonneg {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f)
    {j : ℕ} (hj : j ∈ Set.Icc 1 n) (r : ℝ) : 0 ≤ tropCounting f j r := by
  classical
  let S := (finite_tropJump_ne_zero hf (-r) r).toFinset
  rw [tropCounting_eq_sum hf hj r (S := S) fun x hx hlt ↦
    (Set.Finite.mem_toFinset _).mpr ⟨⟨hx.1.le, hx.2.le⟩, j, hj, hlt.ne⟩]
  refine div_nonneg (Finset.sum_nonneg fun x hx ↦ ?_) (by norm_num)
  exact mul_nonneg (le_max_right _ _)
    (pow_nonneg (sub_nonneg.mpr (le_of_lt (abs_lt.mpr (Finset.mem_filter.mp hx).2))) j)

theorem tropCounting_eq_zero_of_entire {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalEntire n f)
    {j : ℕ} (hj : j ∈ Set.Icc 1 n) (r : ℝ) : tropCounting f j r = 0 := by
  rw [tropCounting_eq_sum hf.isTropicalMeromorphic hj r (S := ∅)]
  · simp
  · intro x _ hneg; exact absurd (hf.tropJump_nonneg x hj) (not_le.mpr hneg)

theorem tropCounting_mono {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f)
    {j : ℕ} (hj : j ∈ Set.Icc 1 n) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    tropCounting f j r₁ ≤ tropCounting f j r₂ := by
  classical
  rcases le_or_gt r₁ 0 with hr1 | hr1
  · rw [tropCounting_nonpos hr1]; exact tropCounting_nonneg hf hj r₂
  · let S := (finite_tropJump_ne_zero hf (-r₂) r₂).toFinset
    have hS₁ : ∀ x ∈ Set.Ioo (-r₁) r₁, tropJump f j x < 0 → x ∈ S := fun x hx hlt ↦
      (Set.Finite.mem_toFinset _).mpr ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, j, hj, hlt.ne⟩
    have hS₂ : ∀ x ∈ Set.Ioo (-r₂) r₂, tropJump f j x < 0 → x ∈ S := fun x hx hlt ↦
      (Set.Finite.mem_toFinset _).mpr ⟨⟨hx.1.le, hx.2.le⟩, j, hj, hlt.ne⟩
    rw [tropCounting_eq_sum hf hj r₁ hS₁, tropCounting_eq_sum hf hj r₂ hS₂]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    have hsub : S.filter (fun x ↦ -r₁ < x ∧ x < r₁) ⊆ S.filter (fun x ↦ -r₂ < x ∧ x < r₂) :=
      fun x hx ↦ by
        rcases Finset.mem_filter.mp hx with ⟨hxS, h1, h2⟩
        exact Finset.mem_filter.mpr ⟨hxS, by linarith, by linarith⟩
    refine (Finset.sum_le_sum fun x hx ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
    · have h1 : 0 ≤ r₁ - |x| := sub_nonneg.mpr (le_of_lt (abs_lt.mpr (Finset.mem_filter.mp hx).2))
      have h2 : r₁ - |x| ≤ r₂ - |x| := sub_le_sub_right hr |x|
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1 h2 j) (le_max_right _ _)
    · intro x hx _
      exact mul_nonneg (le_max_right _ _)
        (pow_nonneg (sub_nonneg.mpr (le_of_lt (abs_lt.mpr (Finset.mem_filter.mp hx).2))) j)

theorem tropCounting_neg_arg {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f)
    {j : ℕ} (hj : j ∈ Set.Icc 1 n) (r : ℝ) :
    tropCounting (fun t ↦ f (-t)) j r = tropCounting f j r := by
  classical
  let S := (finite_tropJump_ne_zero hf (-r) r).toFinset
  have hS₁ : ∀ y ∈ Set.Ioo (-r) r, tropJump (fun t ↦ f (-t)) j y < 0 → y ∈ S.image (-·) :=
    fun y hy hlt ↦ Finset.mem_image.mpr ⟨-y, (Set.Finite.mem_toFinset _).mpr
      ⟨⟨by linarith [hy.2], by linarith [hy.1]⟩, j, hj, by
        rw [← tropJump_neg_arg f j (-y), neg_neg]; exact hlt.ne⟩, neg_neg y⟩
  have hS₂ : ∀ x ∈ Set.Ioo (-r) r, tropJump f j x < 0 → x ∈ S := fun x hx hlt ↦
    (Set.Finite.mem_toFinset _).mpr ⟨⟨hx.1.le, hx.2.le⟩, j, hj, hlt.ne⟩
  rw [tropCounting_eq_sum hf.comp_neg hj r hS₁, tropCounting_eq_sum hf hj r hS₂]
  have hflt : (S.image (-·)).filter (fun y ↦ -r < y ∧ y < r) =
      (S.filter (fun x ↦ -r < x ∧ x < r)).image (-·) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, h1, h2⟩; exact ⟨x, ⟨hx, by linarith, by linarith⟩, rfl⟩
    · rintro ⟨x, ⟨hx, h1, h2⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, by linarith, by linarith⟩
  rw [hflt, Finset.sum_image fun _ _ _ _ h ↦ neg_injective h]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [tropJump_neg_arg, abs_neg]

/-- `n`-th max-plus characteristic function `T(r, f) = m(r, f) + ∑_{j=1}^n N^{(j)}(r, f)`. -/
def tropChar (n : ℕ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  tropProximity f r + ∑ j ∈ Finset.Icc 1 n, tropCounting f j r

theorem tropChar_def (n : ℕ) (f : ℝ → ℝ) (r : ℝ) :
    tropChar n f r = tropProximity f r + ∑ j ∈ Finset.Icc 1 n, tropCounting f j r := rfl

theorem tropChar_nonneg {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f) (r : ℝ) :
    0 ≤ tropChar n f r :=
  add_nonneg (tropProximity_nonneg f r)
    (Finset.sum_nonneg fun _ hj ↦ tropCounting_nonneg hf (Finset.mem_Icc.mp hj) r)

theorem tropChar_eq_tropProximity_of_entire {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalEntire n f)
    (r : ℝ) : tropChar n f r = tropProximity f r := by
  rw [tropChar_def, Finset.sum_eq_zero fun j hj ↦
    tropCounting_eq_zero_of_entire hf (Finset.mem_Icc.mp hj) r, add_zero]

theorem tropChar_neg_arg {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f) (r : ℝ) :
    tropChar n (fun t ↦ f (-t)) r = tropChar n f r := by
  rw [tropChar_def, tropChar_def, tropProximity_neg_arg]
  congr 1
  exact Finset.sum_congr rfl fun j hj ↦ tropCounting_neg_arg hf (Finset.mem_Icc.mp hj) r

/-! ### 2. $n$-th Tropical Jensen Formula and Algebraic Inequalities (Theorem 3.3, Eq. 3j1) -/

/-- The `$n$-th` tropical Jensen formula (Eq. `3j` / `3j1`):
`T(r, f) = T(r, 1₀ ⊘ f) + f 0` for all `r > 0`. -/
theorem tropJensenFormula {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f) {r : ℝ}
    (hr : 0 < r) : tropChar n f r = tropChar n (tropInv f) r + f 0 := by
  classical
  let S := ((finite_rightPoly_ne_leftPoly hf (-r) r).union (Set.finite_singleton 0)).toFinset
  have hS : ∀ x ∈ Set.Ioo (-r) r, (rightPoly f x ≠ leftPoly f x ∨ x = 0) → x ∈ S := fun x hx h ↦ by
    rw [Set.Finite.mem_toFinset]
    exact h.elim (fun hne ↦ Or.inl ⟨⟨hx.1.le, hx.2.le⟩, hne⟩) (fun hz ↦ Or.inr hz)
  have hid := jensen_sum_identity hf hr hS
  have hprox : tropProximity f r - tropProximity (tropInv f) r = (f r + f (-r)) / 2 :=
    tropProximity_sub_tropProximity_neg f r
  have hcount : ∀ j ∈ Finset.Icc 1 n,
      tropCounting f j r - tropCounting (tropInv f) j r =
        -(∑ x ∈ S.filter (fun x ↦ -r < x ∧ x < r), tropJump f j x * (r - |x|) ^ j) / 2 := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have hS1 : ∀ x ∈ Set.Ioo (-r) r, tropJump f j x < 0 → x ∈ S := fun x hx hlt ↦
      hS x hx <| by
        by_cases hx0 : x = 0
        · exact Or.inr hx0
        · refine Or.inl fun heq ↦ hlt.ne ?_
          rw [tropJump_eq_polyDerivJump_of_ne_zero f j hx0, polyDerivJump_eq_zero_of_eq heq,
            mul_zero]
    have hS2 : ∀ x ∈ Set.Ioo (-r) r, tropJump (tropInv f) j x < 0 → x ∈ S := fun x hx hlt ↦
      hS x hx <| by
        by_cases hx0 : x = 0
        · exact Or.inr hx0
        · refine Or.inl fun heq ↦ hlt.ne ?_
          change tropJump (-f) j x = 0
          rw [tropJump_neg, tropJump_eq_polyDerivJump_of_ne_zero f j hx0,
            polyDerivJump_eq_zero_of_eq heq, mul_zero, neg_zero]
    rw [tropCounting_eq_sum hf hj' r hS1, tropCounting_eq_sum hf.tropInv hj' r hS2]
    have hinv_neg : ∀ x : ℝ, max (-tropJump f j x) 0 - max (-tropJump (tropInv f) j x) 0 =
        -tropJump f j x := fun x ↦ by
      change max (-tropJump f j x) 0 - max (-tropJump (-f) j x) 0 = -tropJump f j x
      rw [tropJump_neg, neg_neg]
      rcases le_total (tropJump f j x) 0 with h | h <;> simp [h]
    rw [← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    calc ∑ x ∈ S.filter (fun x ↦ -r < x ∧ x < r),
            (max (-tropJump f j x) 0 * (r - |x|) ^ j -
              max (-tropJump (tropInv f) j x) 0 * (r - |x|) ^ j)
        = ∑ x ∈ S.filter (fun x ↦ -r < x ∧ x < r), (-tropJump f j x) * (r - |x|) ^ j :=
          Finset.sum_congr rfl fun x _ ↦ by rw [← sub_mul, hinv_neg]
      _ = -(∑ x ∈ S.filter (fun x ↦ -r < x ∧ x < r), tropJump f j x * (r - |x|) ^ j) := by
          simp [neg_mul, Finset.sum_neg_distrib]
  have hsum : ∑ j ∈ Finset.Icc 1 n, tropCounting f j r -
      ∑ j ∈ Finset.Icc 1 n, tropCounting (tropInv f) j r = -(f r + f (-r) - 2 * f 0) / 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hcount]
    calc ∑ j ∈ Finset.Icc 1 n,
          -(∑ x ∈ S.filter (fun x ↦ -r < x ∧ x < r), tropJump f j x * (r - |x|) ^ j) / 2
        = -(∑ j ∈ Finset.Icc 1 n,
            ∑ x ∈ S.filter (fun x ↦ -r < x ∧ x < r), tropJump f j x * (r - |x|) ^ j) / 2 := by
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_neg_distrib]
      _ = -(f r + f (-r) - 2 * f 0) / 2 := by rw [Finset.sum_comm, ← hid]
  rw [tropChar_def, tropChar_def]
  linarith

theorem tropChar_tropInv {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f) {r : ℝ}
    (hr : 0 < r) : tropChar n (tropInv f) r = tropChar n f r - f 0 := by
  linarith [tropJensenFormula hf hr]

theorem tropCounting_add_le {n : ℕ} {f g : ℝ → ℝ} (hf : IsTropicalMeromorphic n f)
    (hg : IsTropicalMeromorphic n g) {j : ℕ} (hj : j ∈ Set.Icc 1 n) (r : ℝ) :
    tropCounting (f + g) j r ≤ tropCounting f j r + tropCounting g j r := by
  classical
  let S := ((finite_tropJump_ne_zero hf (-r) r).union
    ((finite_tropJump_ne_zero hg (-r) r).union
      (finite_tropJump_ne_zero (hf.add hg) (-r) r))).toFinset
  have hSf : ∀ x ∈ Set.Ioo (-r) r, tropJump f j x < 0 → x ∈ S := fun x hx hlt ↦
    (Set.Finite.mem_toFinset _).mpr <| Or.inl ⟨⟨hx.1.le, hx.2.le⟩, j, hj, hlt.ne⟩
  have hSg : ∀ x ∈ Set.Ioo (-r) r, tropJump g j x < 0 → x ∈ S := fun x hx hlt ↦
    (Set.Finite.mem_toFinset _).mpr <| Or.inr (Or.inl ⟨⟨hx.1.le, hx.2.le⟩, j, hj, hlt.ne⟩)
  have hSfg : ∀ x ∈ Set.Ioo (-r) r, tropJump (f + g) j x < 0 → x ∈ S := fun x hx hlt ↦
    (Set.Finite.mem_toFinset _).mpr <| Or.inr (Or.inr ⟨⟨hx.1.le, hx.2.le⟩, j, hj, hlt.ne⟩)
  rw [tropCounting_eq_sum (hf.add hg) hj r hSfg, tropCounting_eq_sum hf hj r hSf,
    tropCounting_eq_sum hg hj r hSg, ← add_div, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x hx ↦ ?_) (by norm_num)
  have hsub : 0 ≤ (r - |x|) ^ j :=
    pow_nonneg (sub_nonneg.mpr (le_of_lt (abs_lt.mpr (Finset.mem_filter.mp hx).2))) j
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ hsub
  rw [tropJump_add hf hg]
  have h1 : -tropJump f j x ≤ max (-tropJump f j x) 0 := le_max_left _ _
  have h2 : -tropJump g j x ≤ max (-tropJump g j x) 0 := le_max_left _ _
  exact max_le (by linarith) (add_nonneg (le_max_right _ _) (le_max_right _ _))

theorem tropChar_add_le {n : ℕ} {f g : ℝ → ℝ} (hf : IsTropicalMeromorphic n f)
    (hg : IsTropicalMeromorphic n g) (r : ℝ) :
    tropChar n (f + g) r ≤ tropChar n f r + tropChar n g r := by
  have hprox : tropProximity (f + g) r ≤ tropProximity f r + tropProximity g r := by
    simp only [tropProximity_def, Pi.add_apply]
    have h1 : max (f r + g r) 0 ≤ max (f r) 0 + max (g r) 0 :=
      max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
        (add_nonneg (le_max_right _ _) (le_max_right _ _))
    have h2 : max (f (-r) + g (-r)) 0 ≤ max (f (-r)) 0 + max (g (-r)) 0 :=
      max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
        (add_nonneg (le_max_right _ _) (le_max_right _ _))
    linarith
  have hcnt : ∑ j ∈ Finset.Icc 1 n, tropCounting (f + g) j r ≤
      ∑ j ∈ Finset.Icc 1 n, tropCounting f j r + ∑ j ∈ Finset.Icc 1 n, tropCounting g j r := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j hj ↦ tropCounting_add_le hf hg (Finset.mem_Icc.mp hj) r
  simp only [tropChar_def]
  linarith

theorem tropChar_tropMul_le {n : ℕ} {f g : ℝ → ℝ} (hf : IsTropicalMeromorphic n f)
    (hg : IsTropicalMeromorphic n g) (r : ℝ) :
    tropChar n (tropMul f g) r ≤ tropChar n f r + tropChar n g r :=
  tropChar_add_le hf hg r

theorem tropChar_smul_of_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c) {f : ℝ → ℝ}
    (hf : IsTropicalMeromorphic n f) (r : ℝ) :
    tropChar n (c • f) r = c * tropChar n f r := by
  classical
  have hprox : tropProximity (c • f) r = c * tropProximity f r := by
    have hm1 : max (c * f r) 0 = c * max (f r) 0 := by
      simpa only [mul_zero] using (mul_max_of_nonneg (f r) 0 hc).symm
    have hm2 : max (c * f (-r)) 0 = c * max (f (-r)) 0 := by
      simpa only [mul_zero] using (mul_max_of_nonneg (f (-r)) 0 hc).symm
    simp only [tropProximity_def, Pi.smul_apply, smul_eq_mul, hm1, hm2]
    ring
  have hcnt : ∀ j ∈ Finset.Icc 1 n, tropCounting (c • f) j r = c * tropCounting f j r :=
    fun j hj ↦ by
      have hj' := Finset.mem_Icc.mp hj
      let S := ((finite_tropJump_ne_zero hf (-r) r).union
        (finite_tropJump_ne_zero (hf.smul c) (-r) r)).toFinset
      have hS1 : ∀ x ∈ Set.Ioo (-r) r, tropJump f j x < 0 → x ∈ S := fun x hx hlt ↦
        (Set.Finite.mem_toFinset _).mpr <| Or.inl ⟨⟨hx.1.le, hx.2.le⟩, j, hj', hlt.ne⟩
      have hS2 : ∀ x ∈ Set.Ioo (-r) r, tropJump (c • f) j x < 0 → x ∈ S := fun x hx hlt ↦
        (Set.Finite.mem_toFinset _).mpr <| Or.inr ⟨⟨hx.1.le, hx.2.le⟩, j, hj', hlt.ne⟩
      rw [tropCounting_eq_sum (hf.smul c) hj' r hS2, tropCounting_eq_sum hf hj' r hS1,
        mul_div_assoc', Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [tropJump_smul, ← mul_neg, ← mul_zero c, ← mul_max_of_nonneg _ _ hc, mul_zero, mul_assoc]
  rw [tropChar_def, tropChar_def, hprox, Finset.sum_congr rfl hcnt, ← Finset.mul_sum, mul_add]

theorem tropChar_const (n : ℕ) (c r : ℝ) : tropChar n (fun _ ↦ c) r = max c 0 := by
  rw [tropChar_eq_tropProximity_of_entire (isTropicalEntire_const n c) r, tropProximity_def]
  ring

theorem tropChar_tropOne (n : ℕ) (r : ℝ) : tropChar n tropOne r = 0 := by
  have h0 : tropOne = fun _ : ℝ ↦ (0 : ℝ) := rfl
  rw [h0, tropChar_const]; norm_num

/-! ### 3. Monotonicity, Tropical Addition, and Shift Estimates for `n = 1` -/

private lemma tropJump_one_eq_polyDerivJump (f : ℝ → ℝ) (x : ℝ) :
    tropJump f 1 x = polyDerivJump f 1 x := by
  rw [tropJump_def, polyDerivJump_def, show (1 + 1 : ℕ) = 2 by rfl, sgnRight_sq, sgnLeft_sq,
    one_mul, one_mul]

private lemma deriv_linear_const {P : ℝ[X]} (hP : P.natDegree ≤ 1) (x y : ℝ) :
    P.derivative.eval x = P.derivative.eval y := by
  have hd : P.derivative.natDegree = 0 :=
    Nat.eq_zero_of_le_zero ((Polynomial.natDegree_derivative_le P).trans (by omega))
  rw [Polynomial.eq_C_of_natDegree_eq_zero hd]; simp

private lemma slope_mono_one_aux {k : ℝ → ℝ} (hk : IsTropicalEntire 1 k) :
    ∀ (m : ℕ) (pts : Fin (m + 1) → ℝ) (polys : Fin m → ℝ[X]), StrictMono pts →
      (∀ i : Fin m, (polys i).natDegree ≤ 1 ∧
        ∀ t ∈ Set.Icc (pts i.castSucc) (pts i.succ), k t = (polys i).eval t) →
      ∀ i j : Fin m, i ≤ j → (polys i).derivative.eval 0 ≤ (polys j).derivative.eval 0 := by
  intro m pts polys hmono hpolys i j hij
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
  have hind : ∀ (d : ℕ) (i : Fin m) (h : i.1 + d < m),
      (polys i).derivative.eval 0 ≤ (polys ⟨i.1 + d, h⟩).derivative.eval 0 := by
    intro d
    induction d with
    | zero => intro i _; exact le_rfl
    | succ d ih =>
      intro i hi
      have hi1 : i.1 + d < m := by omega
      refine (ih i hi1).trans ?_
      let idx : Fin m := ⟨i.1 + d, hi1⟩
      let idx1 : Fin m := ⟨i.1 + d + 1, hi⟩
      let x := pts idx.succ
      have hidx_eq : idx1.castSucc = idx.succ := Fin.ext (by simp [idx, idx1])
      have hr : rightPoly k x = polys idx1 := by
        refine rightPoly_eq_of_eqOn (sub_pos.mpr (hmono (show idx1.castSucc < idx1.succ from
          Fin.castSucc_lt_succ))) fun t ht ↦ (hpolys idx1).2 t ⟨?_, ?_⟩
        · exact hidx_eq ▸ ht.1
        · change t ≤ pts idx1.succ
          rw [show idx1.castSucc = idx.succ from hidx_eq] at ht
          linarith [ht.2]
      have hl : leftPoly k x = polys idx := by
        refine leftPoly_eq_of_eqOn (sub_pos.mpr (hmono (show idx.castSucc < idx.succ from
          Fin.castSucc_lt_succ))) fun t ht ↦ (hpolys idx).2 t ⟨by linarith [ht.1], ht.2⟩
      have hj := hk.tropJump_nonneg x ⟨le_rfl, le_rfl⟩
      rw [tropJump_one_eq_polyDerivJump, polyDerivJump_def, hr, hl] at hj
      simp only [Function.iterate_one, Nat.factorial_one, Nat.cast_one, div_one, sub_nonneg] at hj
      rw [deriv_linear_const (hpolys idx).1 x 0, deriv_linear_const (hpolys idx1).1 x 0] at hj
      exact hj
  have heq : j = ⟨i.1 + d, by rw [← hd]; exact j.2⟩ := Fin.ext hd
  rw [heq]; exact hind d i (by rw [← hd]; exact j.2)

private lemma leftPoly_deriv_le_rightPoly_deriv_of_le {k : ℝ → ℝ} (hk : IsTropicalEntire 1 k)
    {u v : ℝ} (huv : u ≤ v) :
    (leftPoly k u).derivative.eval u ≤ (rightPoly k v).derivative.eval v := by
  obtain ⟨δL, hδL, hEqL⟩ := exists_eqOn_leftPoly hk.isTropicalMeromorphic u
  obtain ⟨δR, hδR, hEqR⟩ := exists_eqOn_rightPoly hk.isTropicalMeromorphic v
  obtain ⟨m, pts, polys, h0, hm_eq, hmono, hpolys⟩ :=
    (hk.isTropicalMeromorphic.isPiecewisePolyOn (by linarith : u - δL ≤ v + δR)).2 (by linarith)
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by subst hm0; linarith [h0.symm.trans hm_eq]
  let i₀ : Fin m := ⟨0, hm_pos⟩
  let i₁ : Fin m := ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩
  have hl_eq : leftPoly k u = polys i₀ := by
    let δ := min δL (pts i₀.succ - (u - δL))
    have h01 : i₀.castSucc < i₀.succ := Fin.castSucc_lt_succ
    have hδ : 0 < δ := lt_min hδL (sub_pos.mpr (h0 ▸ hmono h01))
    exact (Polynomial.eq_of_infinite_eval_eq (polys i₀) (leftPoly k u)
      ((Set.Icc_infinite (lt_add_of_pos_right (u - δL) hδ)).mono fun t ht ↦ by
        have hleR : t ≤ pts i₀.succ := by linarith [ht.2, min_le_right δL (pts i₀.succ - (u - δL))]
        have hleL : t ≤ u := by linarith [ht.2, min_le_left δL (pts i₀.succ - (u - δL))]
        exact ((hpolys i₀).2 t ⟨h0 ▸ ht.1, hleR⟩).symm.trans (hEqL ⟨ht.1, hleL⟩))).symm
  have hr_eq : rightPoly k v = polys i₁ := by
    let δ := min δR ((v + δR) - pts i₁.castSucc)
    have hsucc : i₁.succ = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by simp [i₁]; omega)
    have hδ : 0 < δ :=
      lt_min hδR (sub_pos.mpr (hm_eq ▸ hsucc ▸ hmono (show i₁.castSucc < i₁.succ from
        Fin.castSucc_lt_succ)))
    exact (Polynomial.eq_of_infinite_eval_eq (polys i₁) (rightPoly k v)
      ((Set.Icc_infinite (sub_lt_self (v + δR) hδ)).mono fun t ht ↦ by
        have hgeR : pts i₁.castSucc ≤ t := by
          linarith [ht.1, min_le_right δR ((v + δR) - pts i₁.castSucc)]
        have hgeL : v ≤ t := by linarith [ht.1, min_le_left δR ((v + δR) - pts i₁.castSucc)]
        have hleR : t ≤ pts i₁.succ := by rw [hsucc, hm_eq]; exact ht.2
        exact ((hpolys i₁).2 t ⟨hgeR, hleR⟩).symm.trans (hEqR ⟨hgeL, ht.2⟩))).symm
  rw [hl_eq, hr_eq, deriv_linear_const (hpolys i₀).1 u 0, deriv_linear_const (hpolys i₁).1 v 0]
  exact slope_mono_one_aux hk m pts polys hmono (fun i ↦ hpolys i) i₀ i₁
    (Fin.le_def.mpr (by dsimp [i₀, i₁]; omega))

private lemma tropChar_mono_one_entire {k : ℝ → ℝ} (hk : IsTropicalEntire 1 k) {r₁ r₂ : ℝ}
    (hr1 : 0 ≤ r₁) (hr : r₁ ≤ r₂) : (k r₁ + k (-r₁)) / 2 ≤ (k r₂ + k (-r₂)) / 2 := by
  classical
  rcases eq_or_lt_of_le hr with rfl | hr12
  · exact le_rfl
  · rcases eq_or_lt_of_le hr1 with rfl | hr1_pos
    · simp only [neg_zero]
      linarith [tropJensen_ineq_of_entire hk hr12]
    · let S := (finite_rightPoly_ne_leftPoly hk.isTropicalMeromorphic (-r₂) r₂).toFinset
      have hS_pos : ∀ x ∈ Set.Ioo r₁ r₂, rightPoly k x ≠ leftPoly k x → x ∈ S := fun x hx hne ↦
        (Set.Finite.mem_toFinset _).mpr ⟨⟨by linarith [hx.1], hx.2.le⟩, hne⟩
      have hS_neg : ∀ x ∈ Set.Ioo (-r₂) (-r₁), rightPoly k x ≠ leftPoly k x → x ∈ S :=
        fun x hx hne ↦ (Set.Finite.mem_toFinset _).mpr ⟨⟨hx.1.le, by linarith [hx.2]⟩, hne⟩
      have hR := right_telescoping hk.isTropicalMeromorphic hr1 hr12 hS_pos
      have hL := left_telescoping hk.isTropicalMeromorphic (neg_lt_neg hr12) (neg_nonpos.mpr hr1)
        hS_neg
      have h0R : (rightPoly k r₁).eval r₂ - k r₁ =
          (rightPoly k r₁).derivative.eval r₁ * (r₂ - r₁) := by
        have ht := poly_eval_sub_eq_sum_Icc
          (rightPoly_natDegree_le hk.isTropicalMeromorphic r₁) r₁ r₂
        rwa [rightPoly_eval hk.isTropicalMeromorphic r₁, Finset.Icc_self, Finset.sum_singleton,
          Function.iterate_one, Nat.factorial_one, Nat.cast_one, div_one, pow_one] at ht
      have h0L : (leftPoly k (-r₁)).eval (-r₂) - k (-r₁) =
          -(leftPoly k (-r₁)).derivative.eval (-r₁) * (r₂ - r₁) := by
        have ht := poly_eval_sub_eq_sum_Icc
          (leftPoly_natDegree_le hk.isTropicalMeromorphic (-r₁)) (-r₁) (-r₂)
        rw [leftPoly_eval hk.isTropicalMeromorphic (-r₁), Finset.Icc_self, Finset.sum_singleton,
          Function.iterate_one, Nat.factorial_one, Nat.cast_one, div_one, pow_one] at ht
        linarith
      have hsumR_nn : 0 ≤ ∑ x ∈ S.filter (fun x ↦ r₁ < x ∧ x < r₂),
          ∑ j ∈ Finset.Icc 1 1, tropJump k j x * (r₂ - x) ^ j := by
        refine Finset.sum_nonneg fun x hx ↦ Finset.sum_nonneg fun j hj ↦ ?_
        have hsub : 0 ≤ r₂ - x := sub_nonneg.mpr (Finset.mem_filter.mp hx).2.2.le
        exact mul_nonneg (hk.tropJump_nonneg x (Finset.mem_Icc.mp hj)) (pow_nonneg hsub j)
      have hsumL_nn : 0 ≤ ∑ x ∈ S.filter (fun x ↦ -r₂ < x ∧ x < -r₁),
          ∑ j ∈ Finset.Icc 1 1, tropJump k j x * (x - (-r₂)) ^ j := by
        refine Finset.sum_nonneg fun x hx ↦ Finset.sum_nonneg fun j hj ↦ ?_
        have hsub : 0 ≤ x - (-r₂) := sub_nonneg.mpr (Finset.mem_filter.mp hx).2.1.le
        exact mul_nonneg (hk.tropJump_nonneg x (Finset.mem_Icc.mp hj)) (pow_nonneg hsub j)
      have hslope : (leftPoly k (-r₁)).derivative.eval (-r₁) ≤
          (rightPoly k r₁).derivative.eval r₁ :=
        leftPoly_deriv_le_rightPoly_deriv_of_le hk (by linarith)
      have hlin : 0 ≤ ((rightPoly k r₁).derivative.eval r₁ -
          (leftPoly k (-r₁)).derivative.eval (-r₁)) * (r₂ - r₁) :=
        mul_nonneg (sub_nonneg.mpr hslope) (sub_nonneg.mpr hr)
      linarith

private lemma isTropicalEntire_one_of_le {m : ℕ} {k : ℝ → ℝ} (hm : m ≤ 1)
    (hk : IsTropicalEntire m k) : IsTropicalEntire 1 k :=
  ⟨hk.isTropicalMeromorphic.mono_deg hm, fun x j hj ↦ by
    obtain rfl : j = 1 := le_antisymm hj.2 hj.1
    by_cases h1 : 1 ∈ Set.Icc 1 m
    · exact hk.tropJump_nonneg x h1
    · have hm0 : m < 1 := by simp only [Set.mem_Icc, not_and, not_le] at h1; exact h1 le_rfl
      rw [tropJump_eq_zero_of_gt hk.isTropicalMeromorphic hm0 x]⟩

private lemma tropCounting_coprime_one {f g h : ℝ → ℝ} (hf : IsTropicalMeromorphic 1 f)
    (hg : IsTropicalEntire 1 g) (hh : IsTropicalEntire 1 h) (hfg : f = h - g)
    (hcop : ∀ x : ℝ, ¬ (0 < tropJump g 1 x ∧ 0 < tropJump h 1 x)) {r : ℝ} (hr : 0 < r) :
    tropCounting f 1 r = (g r + g (-r) - 2 * g 0) / 2 := by
  classical
  let S := ((finite_rightPoly_ne_leftPoly hg.isTropicalMeromorphic (-r) r).union
    ((finite_rightPoly_ne_leftPoly hf (-r) r).union (Set.finite_singleton 0))).toFinset
  have hSg : ∀ x ∈ Set.Ioo (-r) r, (rightPoly g x ≠ leftPoly g x ∨ x = 0) → x ∈ S :=
    fun x hx hne ↦ (Set.Finite.mem_toFinset _).mpr <|
      hne.elim (fun he ↦ Or.inl ⟨⟨hx.1.le, hx.2.le⟩, he⟩) (fun hz ↦ Or.inr (Or.inr hz))
  have hSf : ∀ x ∈ Set.Ioo (-r) r, tropJump f 1 x < 0 → x ∈ S := fun x hx hlt ↦
    (Set.Finite.mem_toFinset _).mpr <| by
      by_cases hx0 : x = 0
      · exact Or.inr (Or.inr hx0)
      · refine Or.inr (Or.inl ⟨⟨hx.1.le, hx.2.le⟩, fun heq ↦ hlt.ne ?_⟩)
        rw [tropJump_eq_polyDerivJump_of_ne_zero f 1 hx0, polyDerivJump_eq_zero_of_eq heq, mul_zero]
  rw [tropCounting_eq_sum hf ⟨le_rfl, le_rfl⟩ r hSf,
    jensen_sum_identity hg.isTropicalMeromorphic hr hSg]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.Icc_self, Finset.sum_singleton]
  congr 1
  have hjump_f : tropJump f 1 x = tropJump h 1 x - tropJump g 1 x := by
    rw [hfg, tropJump_sub hh.isTropicalMeromorphic hg.isTropicalMeromorphic]
  have hgj : 0 ≤ tropJump g 1 x := hg.tropJump_nonneg x ⟨le_rfl, le_rfl⟩
  have hhj : 0 ≤ tropJump h 1 x := hh.tropJump_nonneg x ⟨le_rfl, le_rfl⟩
  rcases eq_or_lt_of_le hgj with h0 | hpos
  · rw [← h0, max_eq_right]; linarith
  · have hh0 : tropJump h 1 x = 0 := by
      by_contra hne; exact hcop x ⟨hpos, lt_of_le_of_ne hhj (Ne.symm hne)⟩
    rw [hjump_f, hh0, zero_sub, neg_neg, max_eq_left hgj]

/-- Monotonicity of `tropChar 1 f r` on `[0, ∞)` for any `1`-st tropical meromorphic function. -/
theorem tropChar_mono_one {f : ℝ → ℝ} (hf : IsTropicalMeromorphic 1 f) {r₁ r₂ : ℝ}
    (hr1 : 0 ≤ r₁) (hr : r₁ ≤ r₂) : tropChar 1 f r₁ ≤ tropChar 1 f r₂ := by
  rcases tropMeromorphic_div_tropEntire hf with
    ⟨n₁, n₂, g, h, hn1, hn2, _, _, _, hg, hh, hdiv, hcop⟩
  have hg1 := isTropicalEntire_one_of_le hn1 hg
  have hh1 := isTropicalEntire_one_of_le hn2 hh
  let m : ℝ → ℝ := fun x ↦ max (g x) (h x)
  have hm1 : IsTropicalEntire 1 m := hg1.max_one hh1
  have hfg : f = h - g := by ext x; rw [hdiv]; rfl
  have hf_eq : ∀ x : ℝ, max (f x) 0 = m x - g x := fun x ↦ by
    have hfx : f x = h x - g x := by rw [hfg]; rfl
    rw [hfx, show m x = max (g x) (h x) from rfl]
    rcases le_total (h x) (g x) with hle | hge
    · rw [max_eq_left hle, max_eq_right (sub_nonpos.mpr hle), sub_self]
    · rw [max_eq_right hge, max_eq_left (sub_nonneg.mpr hge)]
  have hid : ∀ r : ℝ, 0 ≤ r → tropChar 1 f r = (m r + m (-r)) / 2 - g 0 := fun r hr0 ↦ by
    have hprox : tropProximity f r = (m r + m (-r)) / 2 - (g r + g (-r)) / 2 := by
      rw [tropProximity_def, hf_eq r, hf_eq (-r)]; ring
    have hf_char : tropChar 1 f r = tropProximity f r + tropCounting f 1 r := by
      rw [tropChar_def, Finset.Icc_self, Finset.sum_singleton]
    rcases eq_or_lt_of_le hr0 with rfl | hrp
    · simp only [neg_zero, tropCounting_nonpos le_rfl, add_zero] at hf_char hprox ⊢
      linarith
    · have hcop1 : ∀ x : ℝ, ¬ (0 < tropJump g 1 x ∧ 0 < tropJump h 1 x) := fun x ↦ by
        by_cases h1 : 1 ∈ Set.Icc 1 n₁
        · exact (hcop x 1 ⟨le_rfl, le_trans le_rfl (by omega)⟩).2.2
        · have hn0 : n₁ < 1 := by simp only [Set.mem_Icc, not_and, not_le] at h1; exact h1 le_rfl
          rw [tropJump_eq_zero_of_gt hg.isTropicalMeromorphic hn0 x]; exact fun hlt ↦ hlt.1.false
      have hcnt := tropCounting_coprime_one hf hg1 hh1 hfg hcop1 hrp
      linarith
  rw [hid r₁ hr1, hid r₂ (le_trans hr1 hr)]
  exact sub_le_sub_right (tropChar_mono_one_entire hm1 hr1 hr) (g 0)

theorem tropChar_tropAdd_one_le {f g : ℝ → ℝ} (hf : IsTropicalMeromorphic 1 f)
    (hg : IsTropicalMeromorphic 1 g) {r : ℝ} (hr : 0 ≤ r) :
    tropChar 1 (tropAdd f g) r ≤ tropChar 1 f r + tropChar 1 g r := by
  classical
  rcases eq_or_lt_of_le hr with rfl | hrp
  · simp only [tropChar_def, Finset.Icc_self, Finset.sum_singleton, tropCounting_nonpos le_rfl,
      add_zero, tropProximity_def, neg_zero, tropAdd_apply]
    have hle : max (max (f 0) (g 0)) 0 ≤ max (f 0) 0 + max (g 0) 0 := by
      rcases le_total (f 0) 0 with h1 | h1 <;> rcases le_total (g 0) 0 with h2 | h2 <;>
        simp [h1, h2] <;> linarith
    linarith
  · rcases tropMeromorphic_div_tropEntire hf with
      ⟨nf₁, nf₂, gf, hf', hnf1, hnf2, _, _, _, hgf, hhf, hfdiv, hfcop⟩
    rcases tropMeromorphic_div_tropEntire hg with
      ⟨ng₁, ng₂, gg, hg', hng1, hng2, _, _, _, hgg, hhg, hgdiv, hgcop⟩
    have hgf1 := isTropicalEntire_one_of_le hnf1 hgf
    have hhf1 := isTropicalEntire_one_of_le hnf2 hhf
    have hgg1 := isTropicalEntire_one_of_le hng1 hgg
    have hhg1 := isTropicalEntire_one_of_le hng2 hhg
    have hff : f = hf' - gf := by ext x; rw [hfdiv]; rfl
    have hgg_eq : g = hg' - gg := by ext x; rw [hgdiv]; rfl
    let p : ℝ → ℝ := fun x ↦ max (hf' x + gg x) (hg' x + gf x)
    let q : ℝ → ℝ := gf + gg
    have hp1 : IsTropicalEntire 1 p := (hhf1.add hgg1).max_one (hhg1.add hgf1)
    have hq1 : IsTropicalEntire 1 q := hgf1.add hgg1
    have hfg_eq : tropAdd f g = p - q := by
      ext x
      simp only [tropAdd_apply, Pi.sub_apply, p, q, Pi.add_apply,
        show f x = hf' x - gf x from congr_fun hff x,
        show g x = hg' x - gg x from congr_fun hgg_eq x]
      have hmax := max_add_add_right (hf' x - gf x) (hg' x - gg x) (gf x + gg x)
      rw [show hf' x - gf x + (gf x + gg x) = hf' x + gg x by ring,
        show hg' x - gg x + (gf x + gg x) = hg' x + gf x by ring] at hmax
      linarith
    have hcnt_le : tropCounting (p - q) 1 r ≤ (q r + q (-r) - 2 * q 0) / 2 := by
      let S := ((finite_rightPoly_ne_leftPoly hq1.isTropicalMeromorphic (-r) r).union
        ((finite_rightPoly_ne_leftPoly (hp1.isTropicalMeromorphic.sub hq1.isTropicalMeromorphic)
          (-r) r).union (Set.finite_singleton 0))).toFinset
      have hSq : ∀ x ∈ Set.Ioo (-r) r, (rightPoly q x ≠ leftPoly q x ∨ x = 0) → x ∈ S :=
        fun x hx h ↦ (Set.Finite.mem_toFinset _).mpr <|
          h.elim (fun he ↦ Or.inl ⟨⟨hx.1.le, hx.2.le⟩, he⟩) (fun hz ↦ Or.inr (Or.inr hz))
      have hSpq : ∀ x ∈ Set.Ioo (-r) r, tropJump (p - q) 1 x < 0 → x ∈ S := fun x hx hlt ↦
        (Set.Finite.mem_toFinset _).mpr <| by
          by_cases hx0 : x = 0
          · exact Or.inr (Or.inr hx0)
          · refine Or.inr (Or.inl ⟨⟨hx.1.le, hx.2.le⟩, fun heq ↦ hlt.ne ?_⟩)
            rw [tropJump_eq_polyDerivJump_of_ne_zero (p - q) 1 hx0,
              polyDerivJump_eq_zero_of_eq heq, mul_zero]
      rw [tropCounting_eq_sum (hp1.isTropicalMeromorphic.sub hq1.isTropicalMeromorphic)
          ⟨le_rfl, le_rfl⟩ r hSpq,
        jensen_sum_identity hq1.isTropicalMeromorphic hrp hSq]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x hx ↦ ?_) (by norm_num)
      rw [Finset.Icc_self, Finset.sum_singleton]
      have hsub : 0 ≤ (r - |x|) ^ 1 := by
        rw [pow_one]; exact sub_nonneg.mpr (le_of_lt (abs_lt.mpr (Finset.mem_filter.mp hx).2))
      refine mul_le_mul_of_nonneg_right ?_ hsub
      rw [tropJump_sub hp1.isTropicalMeromorphic hq1.isTropicalMeromorphic]
      exact max_le (by linarith [hp1.tropJump_nonneg x ⟨le_rfl, le_rfl⟩])
        (hq1.tropJump_nonneg x ⟨le_rfl, le_rfl⟩)
    have hcop_f : ∀ x : ℝ, ¬ (0 < tropJump gf 1 x ∧ 0 < tropJump hf' 1 x) := fun x ↦ by
      by_cases h1 : 1 ∈ Set.Icc 1 nf₁
      · exact (hfcop x 1 ⟨le_rfl, le_trans le_rfl (by omega)⟩).2.2
      · have hn0 : nf₁ < 1 := by simp only [Set.mem_Icc, not_and, not_le] at h1; exact h1 le_rfl
        rw [tropJump_eq_zero_of_gt hgf.isTropicalMeromorphic hn0 x]; exact fun hlt ↦ hlt.1.false
    have hcop_g : ∀ x : ℝ, ¬ (0 < tropJump gg 1 x ∧ 0 < tropJump hg' 1 x) := fun x ↦ by
      by_cases h1 : 1 ∈ Set.Icc 1 ng₁
      · exact (hgcop x 1 ⟨le_rfl, le_trans le_rfl (by omega)⟩).2.2
      · have hn0 : ng₁ < 1 := by simp only [Set.mem_Icc, not_and, not_le] at h1; exact h1 le_rfl
        rw [tropJump_eq_zero_of_gt hgg.isTropicalMeromorphic hn0 x]; exact fun hlt ↦ hlt.1.false
    have hcnt_f := tropCounting_coprime_one hf hgf1 hhf1 hff hcop_f hrp
    have hcnt_g := tropCounting_coprime_one hg hgg1 hhg1 hgg_eq hcop_g hrp
    have hprox_pq : ∀ t : ℝ, max (p t - q t) 0 + q t ≤
        (max (hf' t - gf t) 0 + gf t) + (max (hg' t - gg t) 0 + gg t) := fun t ↦ by
      have h1 : max (p t - q t) 0 + q t =
          max (max (hf' t + gg t) (hg' t + gf t)) (gf t + gg t) := by
        simp only [p, q, Pi.add_apply]
        have := (max_add_add_right (p t - q t) 0 (q t)).symm
        simp only [p, q, Pi.add_apply, sub_add_cancel, zero_add] at this
        exact this
      have h2 : max (hf' t - gf t) 0 + gf t = max (hf' t) (gf t) := by
        have := (max_add_add_right (hf' t - gf t) 0 (gf t)).symm
        simpa [sub_add_cancel, zero_add] using this
      have h3 : max (hg' t - gg t) 0 + gg t = max (hg' t) (gg t) := by
        have := (max_add_add_right (hg' t - gg t) 0 (gg t)).symm
        simpa [sub_add_cancel, zero_add] using this
      rw [h1, h2, h3]
      refine max_le (max_le ?_ ?_) (add_le_add (le_max_right _ _) (le_max_right _ _))
      · exact add_le_add (le_max_left _ _) (le_max_right _ _)
      · rw [add_comm (max (hf' t) (gf t))]
        exact add_le_add (le_max_left _ _) (le_max_right _ _)
    have hprox_ineq : tropProximity (p - q) r ≤
        tropProximity f r + tropProximity g r +
          (q r + q (-r) - (gf r + gf (-r) + gg r + gg (-r))) / 2 := by
      simp only [tropProximity_def, Pi.sub_apply, hff, hgg_eq]
      have hr_ := hprox_pq r
      have hmr_ := hprox_pq (-r)
      simp only [q, Pi.add_apply] at hr_ hmr_ ⊢
      linarith
    have hc_pq : tropChar 1 (p - q) r = tropProximity (p - q) r + tropCounting (p - q) 1 r := by
      rw [tropChar_def, Finset.Icc_self, Finset.sum_singleton]
    have hc_f : tropChar 1 f r = tropProximity f r + tropCounting f 1 r := by
      rw [tropChar_def, Finset.Icc_self, Finset.sum_singleton]
    have hc_g : tropChar 1 g r = tropProximity g r + tropCounting g 1 r := by
      rw [tropChar_def, Finset.Icc_self, Finset.sum_singleton]
    have hq0 : q 0 = gf 0 + gg 0 := rfl
    have hq_sum : q r + q (-r) = (gf r + gf (-r)) + (gg r + gg (-r)) := by
      simp only [q, Pi.add_apply]; ring
    rw [hfg_eq, hc_pq]; linarith

theorem tropCounting_tropShift_odd_le {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f)
    (c : ℝ) {j : ℕ} (hj : j ∈ Set.Icc 1 n) (hj_odd : Odd j) (r : ℝ) :
    tropCounting (tropShift f c) j r ≤ tropCounting f j (r + |c|) := by
  classical
  rcases le_or_gt r 0 with hr0 | hrp
  · rw [tropCounting_nonpos hr0]; exact tropCounting_nonneg hf hj (r + |c|)
  · let S := (finite_tropJump_ne_zero hf (-(r + |c|)) (r + |c|)).toFinset
    have hS₁ : ∀ x ∈ Set.Ioo (-r) r, tropJump (tropShift f c) j x < 0 →
        x ∈ S.image (fun y ↦ y - c) := fun x hx hlt ↦ by
      rw [tropJump_tropShift_of_odd f hj_odd] at hlt
      refine Finset.mem_image.mpr ⟨x + c, (Set.Finite.mem_toFinset _).mpr ?_, by ring⟩
      exact ⟨⟨by linarith [hx.1, neg_abs_le c], by linarith [hx.2, le_abs_self c]⟩, j, hj, hlt.ne⟩
    have hS₂ : ∀ y ∈ Set.Ioo (-(r + |c|)) (r + |c|), tropJump f j y < 0 → y ∈ S :=
      fun y hy hlt ↦ (Set.Finite.mem_toFinset _).mpr ⟨⟨hy.1.le, hy.2.le⟩, j, hj, hlt.ne⟩
    rw [tropCounting_eq_sum (hf.tropShift c) hj r hS₁, tropCounting_eq_sum hf hj (r + |c|) hS₂]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    let S₁ := (S.image (fun y ↦ y - c)).filter (fun x ↦ -r < x ∧ x < r)
    let S₂ := S.filter (fun y ↦ -(r + |c|) < y ∧ y < r + |c|)
    have hinj : Function.Injective (fun y : ℝ ↦ y - c) := fun a b hab ↦ by linarith
    have hsub : S₁ ⊆ S₂.image (fun y ↦ y - c) := fun x hx ↦ by
      rcases Finset.mem_filter.mp hx with ⟨hxI, hx1, hx2⟩
      rcases Finset.mem_image.mp hxI with ⟨y, hyS, rfl⟩
      exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr
        ⟨hyS, by linarith [neg_abs_le c], by linarith [le_abs_self c]⟩, rfl⟩
    calc ∑ x ∈ S₁, max (-tropJump (tropShift f c) j x) 0 * (r - |x|) ^ j
        ≤ ∑ x ∈ S₁, max (-tropJump f j (x + c)) 0 * (r + |c| - |x + c|) ^ j := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          rw [tropJump_tropShift_of_odd f hj_odd]
          have hxIoo := (Finset.mem_filter.mp hx).2
          have h1 : 0 ≤ r - |x| := sub_nonneg.mpr (le_of_lt (abs_lt.mpr hxIoo))
          have h2 : r - |x| ≤ r + |c| - |x + c| := by linarith [abs_add_le x c]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1 h2 j) (le_max_right _ _)
      _ ≤ ∑ x ∈ S₂.image (fun y ↦ y - c),
            max (-tropJump f j (x + c)) 0 * (r + |c| - |x + c|) ^ j := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ ↦ ?_
          rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
          have hyIoo := (Finset.mem_filter.mp hy).2
          have hsub_nn : 0 ≤ r + |c| - |(y - c) + c| := by
            rw [sub_add_cancel]; exact sub_nonneg.mpr (le_of_lt (abs_lt.mpr hyIoo))
          exact mul_nonneg (le_max_right _ _) (pow_nonneg hsub_nn j)
      _ = ∑ y ∈ S₂, max (-tropJump f j y) 0 * (r + |c| - |y|) ^ j := by
          rw [Finset.sum_image fun _ _ _ _ h ↦ hinj h]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [sub_add_cancel]

/-- Shift bound for `n = 1`: `T(r, tropShift f c) ≤ 3 * T(r + |c|, f)` for all `r ≥ 0`. -/
theorem tropChar_tropShift_one_le {f : ℝ → ℝ} (hf : IsTropicalMeromorphic 1 f) (c : ℝ) {r : ℝ}
    (hr : 0 ≤ r) : tropChar 1 (tropShift f c) r ≤ 3 * tropChar 1 f (r + |c|) := by
  have hpoint : ∀ x : ℝ, |x| ≤ r + |c| → max (f x) 0 ≤ 2 * tropChar 1 f (r + |c|) := fun x hx ↦ by
    have hpx : max (f x) 0 ≤ 2 * tropProximity f |x| := by
      rw [tropProximity_def]
      rcases le_total x 0 with hx0 | hx0
      · rw [abs_of_nonpos hx0, neg_neg]; linarith [le_max_right (f (-x)) (0 : ℝ)]
      · rw [abs_of_nonneg hx0]; linarith [le_max_right (f (-x)) (0 : ℝ)]
    have hle1 : tropProximity f |x| ≤ tropChar 1 f |x| := by
      rw [tropChar_def, Finset.Icc_self, Finset.sum_singleton]
      linarith [tropCounting_nonneg hf ⟨le_rfl, le_rfl⟩ |x|]
    have hle2 : tropChar 1 f |x| ≤ tropChar 1 f (r + |c|) :=
      tropChar_mono_one hf (abs_nonneg x) hx
    linarith
  have hprox : tropProximity (tropShift f c) r ≤ 2 * tropChar 1 f (r + |c|) := by
    rw [tropProximity_def, tropShift_apply, tropShift_apply]
    have h1 := hpoint (r + c) (le_trans (abs_add_le r c) (by rw [abs_of_nonneg hr]))
    have h2 := hpoint (-r + c) (le_trans (abs_add_le (-r) c) (by rw [abs_neg, abs_of_nonneg hr]))
    linarith
  have hcnt : tropCounting (tropShift f c) 1 r ≤ tropChar 1 f (r + |c|) := by
    have hc := tropCounting_tropShift_odd_le hf c (j := 1) ⟨le_rfl, le_rfl⟩ odd_one r
    have hT : tropCounting f 1 (r + |c|) ≤ tropChar 1 f (r + |c|) := by
      rw [tropChar_def, Finset.Icc_self, Finset.sum_singleton]
      linarith [tropProximity_nonneg f (r + |c|)]
    exact hc.trans hT
  rw [tropChar_def, Finset.Icc_self, Finset.sum_singleton]
  linarith

end Papers.arxiv_2602_03500
