module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Javaheri, "A new arrangement
   inequality (revised and extended version)", arXiv:2610.33653 (v1),
   https://arxiv.org/abs/2610.33653. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Rational Bernstein Box Certification and Local Neighborhood Positivity

This module formalizes the two exact rational verification tools of Section 5.3 (`Bernstein bounds`
and `Local lemma`) of Mohammad Javaheri, "A new arrangement inequality (revised and extended
version)" (`arXiv:2610.33653v1`), proved under standard Lean axioms:

1. **Univariate Bernstein box certificates**: evaluating a rational coefficient list
   `[c_0, ..., c_d]` as $\sum_{i=0}^d c_i t^i (1 - t)^{d - i}$ (with binomial weights absorbed into
   the rational coefficients), proving strict positivity on $[0, 1]$ whenever all entries are
   strictly positive, and transferring positivity to arbitrary compact intervals $[a, b]$ via affine
   reparametrization.
2. **Bivariate Bernstein box certificates**: evaluating a rational coefficient grid
   `coeffs : Fin (d₁ + 1) → Fin (d₂ + 1) → ℚ` on $[0, 1]^2$, proving strict positivity when all
   grid entries are positive, and transferring positivity to arbitrary coordinate boxes
   $[u_0, u_1] \times [v_0, v_1]$ together with box subdivision and center excision combinators.
3. **Local quadratic-form neighborhood positivity (`Local lemma`)**: lower-bounding a positive
   definite binary quadratic form $c_{20} u^2 + c_{11} u v + c_{02} v^2 \ge m(u^2 + v^2)$ via its
   discriminant, bounding higher-degree monomials $|u^a v^b| \le \max(|u|, |v|)^{a+b-2}(u^2 + v^2)$,
   and certifying strict positivity on punctured neighborhoods $0 < \max(|u|, |v|) \le \rho$ (and
   the analogous 1D neighborhood $0 < |u| \le \rho$).

## Main declarations

- `Papers.«arxiv-2610.33653».bernsteinEval1D`,
  `Papers.«arxiv-2610.33653».bernsteinEval1D_pos_of_pos`,
  `Papers.«arxiv-2610.33653».pos_on_Icc_of_bernstein1D`: 1D Bernstein evaluation and interval
  positivity.
- `Papers.«arxiv-2610.33653».bernsteinEval2D`,
  `Papers.«arxiv-2610.33653».bernsteinTable2D`,
  `Papers.«arxiv-2610.33653».bernsteinEval2D_pos_of_pos`,
  `Papers.«arxiv-2610.33653».pos_on_box_of_bernstein2D`,
  `Papers.«arxiv-2610.33653».pos_on_box_excise_square`: 2D Bernstein box evaluation, positivity,
  and box excision.
- `Papers.«arxiv-2610.33653».quadForm2D_ge_mul_normSq`,
  `Papers.«arxiv-2610.33653».abs_monomial_le_max_pow`,
  `Papers.«arxiv-2610.33653».local_quad2D_pos`,
  `Papers.«arxiv-2610.33653».local_quad1D_pos`: local quadratic dominance and punctured
  neighborhood positivity.

## Source correspondence

From `arrangement_revised.tex` (`arXiv:2610.33653v1`):
- Section 5.3 (`Bernstein bounds`): `bernsteinEval1D`, `bernsteinEval1D_pos_of_pos`,
  `pos_on_Icc_of_bernstein1D`, `bernsteinEval2D`, `bernsteinEval2D_pos_of_pos`,
  `pos_on_box_of_bernstein2D`.
- Section 5.3 (`Local lemma`): `quadForm2D_ge_mul_normSq`, `abs_monomial_le_max_pow`,
  `local_quad2D_pos`, `local_quad1D_pos`.

-/

@[expose] public section

namespace Papers.arxiv_2610_33653

/-! ### 1. Univariate Bernstein Evaluation and Interval Positivity -/

/-- Evaluate a univariate Bernstein polynomial on `ℝ` from its list of binomial-weighted rational
coefficients `[c_0, ..., c_d]` (where `d = coeffs.length - 1`):
`∑_{i=0}^d c_i t^i (1 - t)^{d - i}`. -/
def bernsteinEval1D (coeffs : List ℚ) (t : ℝ) : ℝ :=
  ∑ i : Fin coeffs.length,
    (coeffs[i] : ℝ) * t ^ i.val * (1 - t) ^ (coeffs.length - 1 - i.val)

lemma bernsteinEval1D_def (coeffs : List ℚ) (t : ℝ) :
    bernsteinEval1D coeffs t =
      ∑ i : Fin coeffs.length,
        (coeffs[i] : ℝ) * t ^ i.val * (1 - t) ^ (coeffs.length - 1 - i.val) := rfl

@[simp]
lemma bernsteinEval1D_nil (t : ℝ) : bernsteinEval1D [] t = 0 := by
  simp [bernsteinEval1D_def]

@[simp]
lemma bernsteinEval1D_singleton (c0 : ℚ) (t : ℝ) : bernsteinEval1D [c0] t = (c0 : ℝ) := by
  simp [bernsteinEval1D_def]

lemma bernsteinEval1D_cons (c0 c1 : ℚ) (cs : List ℚ) (t : ℝ) :
    bernsteinEval1D (c0 :: c1 :: cs) t =
      (c0 : ℝ) * (1 - t) ^ (cs.length + 1) + t * bernsteinEval1D (c1 :: cs) t := by
  simp only [bernsteinEval1D_def, List.length_cons, Nat.add_sub_cancel]
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Fin.val_succ, Nat.reduceSubDiff]
    have hget : (c0 :: c1 :: cs)[j.succ] = (c1 :: cs)[j] := rfl
    rw [hget, pow_succ' t j.val]
    ring

lemma bernsteinEval1D_pair (c0 c1 : ℚ) (t : ℝ) :
    bernsteinEval1D [c0, c1] t = (c0 : ℝ) * (1 - t) + (c1 : ℝ) * t := by
  rw [bernsteinEval1D_cons, bernsteinEval1D_singleton]
  simp only [List.length_nil]
  ring

lemma bernsteinEval1D_three (c0 c1 c2 : ℚ) (t : ℝ) :
    bernsteinEval1D [c0, c1, c2] t =
      (c0 : ℝ) * (1 - t) ^ 2 + (c1 : ℝ) * t * (1 - t) + (c2 : ℝ) * t ^ 2 := by
  rw [bernsteinEval1D_cons, bernsteinEval1D_pair]
  simp only [List.length_singleton]
  ring

lemma bernsteinEval1D_four (c0 c1 c2 c3 : ℚ) (t : ℝ) :
    bernsteinEval1D [c0, c1, c2, c3] t =
      (c0 : ℝ) * (1 - t) ^ 3 + (c1 : ℝ) * t * (1 - t) ^ 2 +
        (c2 : ℝ) * t ^ 2 * (1 - t) + (c3 : ℝ) * t ^ 3 := by
  rw [bernsteinEval1D_cons, bernsteinEval1D_three]
  simp only [List.length_cons, List.length_nil]
  ring

lemma bernsteinEval1D_five (c0 c1 c2 c3 c4 : ℚ) (t : ℝ) :
    bernsteinEval1D [c0, c1, c2, c3, c4] t =
      (c0 : ℝ) * (1 - t) ^ 4 + (c1 : ℝ) * t * (1 - t) ^ 3 +
        (c2 : ℝ) * t ^ 2 * (1 - t) ^ 2 + (c3 : ℝ) * t ^ 3 * (1 - t) + (c4 : ℝ) * t ^ 4 := by
  rw [bernsteinEval1D_cons, bernsteinEval1D_four]
  simp only [List.length_cons, List.length_nil]
  ring

lemma bernsteinEval1D_six (c0 c1 c2 c3 c4 c5 : ℚ) (t : ℝ) :
    bernsteinEval1D [c0, c1, c2, c3, c4, c5] t =
      (c0 : ℝ) * (1 - t) ^ 5 + (c1 : ℝ) * t * (1 - t) ^ 4 +
        (c2 : ℝ) * t ^ 2 * (1 - t) ^ 3 + (c3 : ℝ) * t ^ 3 * (1 - t) ^ 2 +
        (c4 : ℝ) * t ^ 4 * (1 - t) + (c5 : ℝ) * t ^ 5 := by
  rw [bernsteinEval1D_cons, bernsteinEval1D_five]
  simp only [List.length_cons, List.length_nil]
  ring

lemma bernsteinEval1D_seven (c0 c1 c2 c3 c4 c5 c6 : ℚ) (t : ℝ) :
    bernsteinEval1D [c0, c1, c2, c3, c4, c5, c6] t =
      (c0 : ℝ) * (1 - t) ^ 6 + (c1 : ℝ) * t * (1 - t) ^ 5 +
        (c2 : ℝ) * t ^ 2 * (1 - t) ^ 4 + (c3 : ℝ) * t ^ 3 * (1 - t) ^ 3 +
        (c4 : ℝ) * t ^ 4 * (1 - t) ^ 2 + (c5 : ℝ) * t ^ 5 * (1 - t) + (c6 : ℝ) * t ^ 6 := by
  rw [bernsteinEval1D_cons, bernsteinEval1D_six]
  simp only [List.length_cons, List.length_nil]
  ring

/-- If all rational Bernstein coefficients are nonnegative, then `bernsteinEval1D coeffs t ≥ 0`
for every `t ∈ [0, 1]`. -/
lemma bernsteinEval1D_nonneg_of_nonneg {coeffs : List ℚ}
    (hnonneg : ∀ q ∈ coeffs, 0 ≤ q) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ bernsteinEval1D coeffs t := by
  rw [bernsteinEval1D_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hc : (0 : ℝ) ≤ coeffs[i] := Rat.cast_nonneg.mpr (hnonneg _ (List.getElem_mem i.isLt))
  have ht1 : 0 ≤ t ^ i.val := pow_nonneg ht.1 _
  have ht2 : 0 ≤ (1 - t) ^ (coeffs.length - 1 - i.val) := pow_nonneg (sub_nonneg.mpr ht.2) _
  exact mul_nonneg (mul_nonneg hc ht1) ht2

/-- If `coeffs` is nonempty and every rational coefficient is strictly positive, then
`bernsteinEval1D coeffs t > 0` for every `t ∈ [0, 1]`. -/
theorem bernsteinEval1D_pos_of_pos {coeffs : List ℚ} (hne : coeffs ≠ [])
    (hpos : ∀ q ∈ coeffs, 0 < q) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < bernsteinEval1D coeffs t := by
  have hlen : 0 < coeffs.length := List.length_pos_of_ne_nil hne
  have hterm_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin coeffs.length)),
      0 ≤ (coeffs[i] : ℝ) * t ^ i.val * (1 - t) ^ (coeffs.length - 1 - i.val) := by
    intro i _
    have hc : (0 : ℝ) ≤ coeffs[i] :=
      Rat.cast_nonneg.mpr (le_of_lt (hpos _ (List.getElem_mem i.isLt)))
    exact mul_nonneg (mul_nonneg hc (pow_nonneg ht.1 _)) (pow_nonneg (sub_nonneg.mpr ht.2) _)
  rw [bernsteinEval1D_def]
  rcases lt_or_eq_of_le ht.2 with ht1 | rfl
  · let i0 : Fin coeffs.length := ⟨0, hlen⟩
    refine Finset.sum_pos' hterm_nonneg ⟨i0, Finset.mem_univ i0, ?_⟩
    have hc : (0 : ℝ) < coeffs[i0] := Rat.cast_pos.mpr (hpos _ (List.getElem_mem i0.isLt))
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    simp only [i0, pow_zero, mul_one, Nat.sub_zero]
    exact mul_pos hc (pow_pos h1t _)
  · let id : Fin coeffs.length := ⟨coeffs.length - 1, Nat.sub_lt hlen zero_lt_one⟩
    refine Finset.sum_pos' hterm_nonneg ⟨id, Finset.mem_univ id, ?_⟩
    have hc : (0 : ℝ) < coeffs[id] := Rat.cast_pos.mpr (hpos _ (List.getElem_mem id.isLt))
    simp only [id, one_pow, mul_one, Nat.sub_self, sub_self, pow_zero, hc]

private lemma affine_param_mem_Icc {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b) :
    (x - a) / (b - a) ∈ Set.Icc (0 : ℝ) 1 ∧ a + (b - a) * ((x - a) / (b - a)) = x := by
  rcases hx with ⟨hxa, hxb⟩
  have hba : 0 < b - a := sub_pos.mpr hab
  refine ⟨⟨div_nonneg (sub_nonneg.mpr hxa) hba.le,
      (div_le_one hba).mpr (sub_le_sub_right hxb a)⟩, ?_⟩
  rw [mul_div_cancel₀ _ hba.ne', add_sub_cancel]

/-- Certify strict positivity of `f` on `[a, b]` (`a < b`) from strictly positive rational
Bernstein coefficients of `t ↦ f (a + (b - a) * t)`. -/
theorem pos_on_Icc_of_bernstein1D {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} {coeffs : List ℚ}
    (heq : ∀ t : ℝ, f (a + (b - a) * t) = bernsteinEval1D coeffs t)
    (hne : coeffs ≠ []) (hpos : ∀ q ∈ coeffs, 0 < q) :
    ∀ x ∈ Set.Icc a b, 0 < f x := by
  intro x hx
  rcases affine_param_mem_Icc hab hx with ⟨ht, hxt⟩
  rw [← hxt, heq]
  exact bernsteinEval1D_pos_of_pos hne hpos ht

/-- Subdivide an interval positivity proof at an intermediate point `m`. -/
lemma pos_on_Icc_split {a m b : ℝ} {f : ℝ → ℝ}
    (h1 : ∀ x ∈ Set.Icc a m, 0 < f x) (h2 : ∀ x ∈ Set.Icc m b, 0 < f x) :
    ∀ x ∈ Set.Icc a b, 0 < f x := by
  intro x hx
  rcases le_total x m with hxm | hmx
  · exact h1 x ⟨hx.1, hxm⟩
  · exact h2 x ⟨hmx, hx.2⟩

/-! ### 2. Bivariate Bernstein Box Evaluation and Positivity -/

/-- Evaluate a bivariate Bernstein polynomial of bidegree `(d₁, d₂)` on `ℝ × ℝ` from a grid
`coeffs : Fin (d₁ + 1) → Fin (d₂ + 1) → ℚ` of binomial-weighted rational coefficients:
`∑_{i=0}^{d₁} ∑_{j=0}^{d₂} c_{i,j} s^i (1 - s)^{d₁ - i} r^j (1 - r)^{d₂ - j}`. -/
def bernsteinEval2D (d₁ d₂ : ℕ) (coeffs : Fin (d₁ + 1) → Fin (d₂ + 1) → ℚ) (s r : ℝ) : ℝ :=
  ∑ i : Fin (d₁ + 1), ∑ j : Fin (d₂ + 1),
    (coeffs i j : ℝ) * s ^ i.val * (1 - s) ^ (d₁ - i.val) * r ^ j.val * (1 - r) ^ (d₂ - j.val)

lemma bernsteinEval2D_def (d₁ d₂ : ℕ) (coeffs : Fin (d₁ + 1) → Fin (d₂ + 1) → ℚ) (s r : ℝ) :
    bernsteinEval2D d₁ d₂ coeffs s r =
      ∑ i : Fin (d₁ + 1), ∑ j : Fin (d₂ + 1),
        (coeffs i j : ℝ) * s ^ i.val * (1 - s) ^ (d₁ - i.val) *
          r ^ j.val * (1 - r) ^ (d₂ - j.val) := rfl

/-- Evaluating `bernsteinEval1D` on `List.ofFn v` coincides with the direct `Fin (d + 1)` sum. -/
lemma bernsteinEval1D_ofFn {d : ℕ} (v : Fin (d + 1) → ℚ) (r : ℝ) :
    bernsteinEval1D (List.ofFn v) r =
      ∑ j : Fin (d + 1), (v j : ℝ) * r ^ j.val * (1 - r) ^ (d - j.val) := by
  rw [bernsteinEval1D_def]
  refine Finset.sum_equiv (finCongr List.length_ofFn) (fun _ ↦ by simp) fun j _ ↦ ?_
  simp only [List.length_ofFn, finCongr_apply, Fin.val_cast, Nat.add_sub_cancel]
  congr 3
  exact List.getElem_ofFn (i := j.val) j.isLt

/-- Factor out the `s`-basis monomials row-by-row to express `bernsteinEval2D` via 1D rows. -/
lemma bernsteinEval2D_eq_sum_bernsteinEval1D (d₁ d₂ : ℕ)
    (coeffs : Fin (d₁ + 1) → Fin (d₂ + 1) → ℚ) (s r : ℝ) :
    bernsteinEval2D d₁ d₂ coeffs s r =
      ∑ i : Fin (d₁ + 1),
        s ^ i.val * (1 - s) ^ (d₁ - i.val) * bernsteinEval1D (List.ofFn (coeffs i)) r := by
  rw [bernsteinEval2D_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [bernsteinEval1D_ofFn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Convert a nested rational list `rows : List (List ℚ)` into a `(d₁ + 1) × (d₂ + 1)` grid,
defaulting out-of-range entries to `0`. -/
def bernsteinTable2D (rows : List (List ℚ)) (d₁ d₂ : ℕ) : Fin (d₁ + 1) → Fin (d₂ + 1) → ℚ :=
  fun i j ↦ (rows.getD i.val []).getD j.val 0

lemma bernsteinTable2D_apply (rows : List (List ℚ)) (d₁ d₂ : ℕ)
    (i : Fin (d₁ + 1)) (j : Fin (d₂ + 1)) :
    bernsteinTable2D rows d₁ d₂ i j = (rows.getD i.val []).getD j.val 0 := rfl

/-- If every rational coefficient in `coeffs` is nonnegative, then
`bernsteinEval2D d₁ d₂ coeffs s r ≥ 0` on `[0, 1]^2`. -/
lemma bernsteinEval2D_nonneg_of_nonneg {d₁ d₂ : ℕ}
    {coeffs : Fin (d₁ + 1) → Fin (d₂ + 1) → ℚ}
    (hnonneg : ∀ i j, 0 ≤ coeffs i j) {s r : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ bernsteinEval2D d₁ d₂ coeffs s r := by
  rw [bernsteinEval2D_eq_sum_bernsteinEval1D]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hs_nonneg : 0 ≤ s ^ i.val * (1 - s) ^ (d₁ - i.val) :=
    mul_nonneg (pow_nonneg hs.1 _) (pow_nonneg (sub_nonneg.mpr hs.2) _)
  have hrow : 0 ≤ bernsteinEval1D (List.ofFn (coeffs i)) r := by
    refine bernsteinEval1D_nonneg_of_nonneg (fun q hq ↦ ?_) hr
    rcases List.mem_ofFn.mp hq with ⟨j, rfl⟩
    exact hnonneg i j
  exact mul_nonneg hs_nonneg hrow

/-- If every rational coefficient in `coeffs` is strictly positive, then
`bernsteinEval2D d₁ d₂ coeffs s r > 0` for all `(s, r) ∈ [0, 1]^2`. -/
theorem bernsteinEval2D_pos_of_pos {d₁ d₂ : ℕ}
    {coeffs : Fin (d₁ + 1) → Fin (d₂ + 1) → ℚ}
    (hpos : ∀ i j, 0 < coeffs i j) {s r : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    0 < bernsteinEval2D d₁ d₂ coeffs s r := by
  have hrow_pos : ∀ i : Fin (d₁ + 1), 0 < bernsteinEval1D (List.ofFn (coeffs i)) r := by
    intro i
    have hne : List.ofFn (coeffs i) ≠ [] := by
      intro hnil
      have hlen := congrArg List.length hnil
      simp at hlen
    refine bernsteinEval1D_pos_of_pos hne (fun q hq ↦ ?_) hr
    rcases List.mem_ofFn.mp hq with ⟨j, rfl⟩
    exact hpos i j
  have hterm_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin (d₁ + 1))),
      0 ≤ s ^ i.val * (1 - s) ^ (d₁ - i.val) *
        bernsteinEval1D (List.ofFn (coeffs i)) r := by
    intro i _
    exact mul_nonneg (mul_nonneg (pow_nonneg hs.1 _) (pow_nonneg (sub_nonneg.mpr hs.2) _))
      (le_of_lt (hrow_pos i))
  rw [bernsteinEval2D_eq_sum_bernsteinEval1D]
  rcases lt_or_eq_of_le hs.2 with hs1 | rfl
  · let i0 : Fin (d₁ + 1) := 0
    refine Finset.sum_pos' hterm_nonneg ⟨i0, Finset.mem_univ i0, ?_⟩
    simp only [i0, Fin.val_zero, pow_zero, one_mul, Nat.sub_zero]
    exact mul_pos (pow_pos (sub_pos.mpr hs1) _) (hrow_pos i0)
  · let id : Fin (d₁ + 1) := ⟨d₁, Nat.lt_succ_self d₁⟩
    refine Finset.sum_pos' hterm_nonneg ⟨id, Finset.mem_univ id, ?_⟩
    simp only [id, one_pow, mul_one, Nat.sub_self, sub_self, pow_zero, one_mul]
    exact hrow_pos id

/-- Certify strict positivity of `F` on the closed coordinate box `[u₀, u₁] × [v₀, v₁]`
(`u₀ < u₁`, `v₀ < v₁`) from strictly positive rational bivariate Bernstein coefficients on
`[0, 1]^2`. -/
theorem pos_on_box_of_bernstein2D {u₀ u₁ v₀ v₁ : ℝ} (hu : u₀ < u₁) (hv : v₀ < v₁)
    {F : ℝ → ℝ → ℝ} {d₁ d₂ : ℕ} {coeffs : Fin (d₁ + 1) → Fin (d₂ + 1) → ℚ}
    (heq : ∀ s r : ℝ,
      F (u₀ + (u₁ - u₀) * s) (v₀ + (v₁ - v₀) * r) = bernsteinEval2D d₁ d₂ coeffs s r)
    (hpos : ∀ i j, 0 < coeffs i j) :
    ∀ p ∈ Set.Icc u₀ u₁, ∀ q ∈ Set.Icc v₀ v₁, 0 < F p q := by
  intro p hp q hq
  rcases affine_param_mem_Icc hu hp with ⟨hs, hps⟩
  rcases affine_param_mem_Icc hv hq with ⟨hr, hqr⟩
  rw [← hps, ← hqr, heq]
  exact bernsteinEval2D_pos_of_pos hpos hs hr

/-- Subdivide a 2D box positivity proof along the first coordinate at `um`. -/
lemma pos_on_box_split_fst {u₀ um u₁ v₀ v₁ : ℝ} {F : ℝ → ℝ → ℝ}
    (h1 : ∀ p ∈ Set.Icc u₀ um, ∀ q ∈ Set.Icc v₀ v₁, 0 < F p q)
    (h2 : ∀ p ∈ Set.Icc um u₁, ∀ q ∈ Set.Icc v₀ v₁, 0 < F p q) :
    ∀ p ∈ Set.Icc u₀ u₁, ∀ q ∈ Set.Icc v₀ v₁, 0 < F p q := by
  intro p hp q hq
  rcases le_total p um with hpm | hmp
  · exact h1 p ⟨hp.1, hpm⟩ q hq
  · exact h2 p ⟨hmp, hp.2⟩ q hq

/-- Subdivide a 2D box positivity proof along the second coordinate at `vm`. -/
lemma pos_on_box_split_snd {u₀ u₁ v₀ vm v₁ : ℝ} {F : ℝ → ℝ → ℝ}
    (h1 : ∀ p ∈ Set.Icc u₀ u₁, ∀ q ∈ Set.Icc v₀ vm, 0 < F p q)
    (h2 : ∀ p ∈ Set.Icc u₀ u₁, ∀ q ∈ Set.Icc vm v₁, 0 < F p q) :
    ∀ p ∈ Set.Icc u₀ u₁, ∀ q ∈ Set.Icc v₀ v₁, 0 < F p q := by
  intro p hp q hq
  rcases le_total q vm with hqm | hmq
  · exact h1 p hp q ⟨hq.1, hqm⟩
  · exact h2 p hp q ⟨hmq, hq.2⟩

/-- Combine punctured square positivity around `(p₀, q₀)` of radius `ρ` with positivity on the
four outer framing rectangles to certify strict positivity on `[u₀, u₁] × [v₀, v₁] \ {(p₀, q₀)}`.
-/
theorem pos_on_box_excise_square {u₀ u₁ v₀ v₁ p₀ q₀ ρ : ℝ} {F : ℝ → ℝ → ℝ}
    (hloc : ∀ p q : ℝ, |p - p₀| ≤ ρ → |q - q₀| ≤ ρ → (p ≠ p₀ ∨ q ≠ q₀) → 0 < F p q)
    (hleft : ∀ p ∈ Set.Icc u₀ (p₀ - ρ), ∀ q ∈ Set.Icc v₀ v₁, 0 < F p q)
    (hright : ∀ p ∈ Set.Icc (p₀ + ρ) u₁, ∀ q ∈ Set.Icc v₀ v₁, 0 < F p q)
    (hbot : ∀ p ∈ Set.Icc (p₀ - ρ) (p₀ + ρ), ∀ q ∈ Set.Icc v₀ (q₀ - ρ), 0 < F p q)
    (htop : ∀ p ∈ Set.Icc (p₀ - ρ) (p₀ + ρ), ∀ q ∈ Set.Icc (q₀ + ρ) v₁, 0 < F p q) :
    ∀ p ∈ Set.Icc u₀ u₁, ∀ q ∈ Set.Icc v₀ v₁, (p ≠ p₀ ∨ q ≠ q₀) → 0 < F p q := by
  intro p hp q hq hne
  rcases le_or_gt p (p₀ - ρ) with hpl | hpl
  · exact hleft p ⟨hp.1, hpl⟩ q hq
  · rcases le_or_gt (p₀ + ρ) p with hpr | hpr
    · exact hright p ⟨hpr, hp.2⟩ q hq
    · have hp_box : p ∈ Set.Icc (p₀ - ρ) (p₀ + ρ) := ⟨le_of_lt hpl, le_of_lt hpr⟩
      have hp_abs : |p - p₀| ≤ ρ := abs_le.mpr ⟨by linarith, by linarith⟩
      rcases le_or_gt q (q₀ - ρ) with hqb | hqb
      · exact hbot p hp_box q ⟨hq.1, hqb⟩
      · rcases le_or_gt (q₀ + ρ) q with hqt | hqt
        · exact htop p hp_box q ⟨hqt, hq.2⟩
        · have hq_abs : |q - q₀| ≤ ρ := abs_le.mpr ⟨by linarith, by linarith⟩
          exact hloc p q hp_abs hq_abs hne

/-! ### 3. Local Quadratic-Form Neighborhood Positivity (`Local lemma`) -/

/-- If `0 < m`, `0 < c20 - m`, and `4 * (c20 - m) * (c02 - m) - c11 ^ 2 ≥ 0`, then the binary
quadratic form `c20 * u^2 + c11 * u * v + c02 * v^2` dominates `m * (u^2 + v^2)` everywhere. -/
theorem quadForm2D_ge_mul_normSq {m c20 c11 c02 : ℝ} (_hm : 0 < m) (hc20 : 0 < c20 - m)
    (hdisc : 0 ≤ 4 * (c20 - m) * (c02 - m) - c11 ^ 2) (u v : ℝ) :
    m * (u ^ 2 + v ^ 2) ≤ c20 * u ^ 2 + c11 * u * v + c02 * v ^ 2 := by
  have hsq : 0 ≤ (2 * (c20 - m) * u + c11 * v) ^ 2 +
      (4 * (c20 - m) * (c02 - m) - c11 ^ 2) * v ^ 2 := by
    positivity
  have hid : (2 * (c20 - m) * u + c11 * v) ^ 2 +
      (4 * (c20 - m) * (c02 - m) - c11 ^ 2) * v ^ 2 =
      4 * (c20 - m) * ((c20 - m) * u ^ 2 + c11 * u * v + (c02 - m) * v ^ 2) := by
    ring
  have hprod : 0 ≤ 4 * (c20 - m) * ((c20 - m) * u ^ 2 + c11 * u * v + (c02 - m) * v ^ 2) := by
    linarith
  have hpos4 : 0 < 4 * (c20 - m) := by linarith
  have hquad : 0 ≤ (c20 - m) * u ^ 2 + c11 * u * v + (c02 - m) * v ^ 2 :=
    nonneg_of_mul_nonneg_right hprod hpos4
  linarith

/-- Bound any monomial `u ^ a * v ^ b` of total degree `a + b ≥ 2` by
`max |u| |v| ^ (a + b - 2) * (u ^ 2 + v ^ 2)`. -/
theorem abs_monomial_le_max_pow {a b : ℕ} (hab : 2 ≤ a + b) (u v : ℝ) :
    |u ^ a * v ^ b| ≤ max |u| |v| ^ (a + b - 2) * (u ^ 2 + v ^ 2) := by
  set r := max |u| |v|
  have hu_le : |u| ≤ r := le_max_left _ _
  have hv_le : |v| ≤ r := le_max_right _ _
  have hu2 : |u| ^ 2 ≤ u ^ 2 + v ^ 2 := by
    rw [sq_abs]
    linarith [sq_nonneg v]
  have hv2 : |v| ^ 2 ≤ u ^ 2 + v ^ 2 := by
    rw [sq_abs]
    linarith [sq_nonneg u]
  have huv : |u| * |v| ≤ u ^ 2 + v ^ 2 := by
    have hdiff : 0 ≤ (|u| - |v|) ^ 2 := sq_nonneg _
    have hprod : 0 ≤ |u| * |v| := mul_nonneg (abs_nonneg u) (abs_nonneg v)
    nlinarith [sq_abs u, sq_abs v]
  rw [abs_mul, abs_pow, abs_pow]
  rcases le_or_gt 2 a with ha2 | ha_lt2
  · have hexp : a = (a - 2) + 2 := (Nat.sub_add_cancel ha2).symm
    have hdeg : (a - 2) + b = a + b - 2 := by omega
    nth_rw 1 [hexp]
    rw [pow_add]
    calc |u| ^ (a - 2) * |u| ^ 2 * |v| ^ b
        = (|u| ^ (a - 2) * |v| ^ b) * |u| ^ 2 := by ring
      _ ≤ (r ^ (a - 2) * r ^ b) * (u ^ 2 + v ^ 2) := by
          refine mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg u) hu_le _)
            (pow_le_pow_left₀ (abs_nonneg v) hv_le _)
            (pow_nonneg (abs_nonneg v) _) (pow_nonneg (le_trans (abs_nonneg u) hu_le) _))
            hu2 (pow_nonneg (abs_nonneg u) 2) (by positivity)
      _ = r ^ (a + b - 2) * (u ^ 2 + v ^ 2) := by rw [← pow_add, hdeg]
  · interval_cases a
    · have hb2 : 2 ≤ b := by omega
      have hexp : b = (b - 2) + 2 := (Nat.sub_add_cancel hb2).symm
      have hdeg : b - 2 = 0 + b - 2 := by omega
      simp only [pow_zero, one_mul]
      nth_rw 1 [hexp]
      rw [pow_add, ← hdeg]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg v) hv_le _) hv2
        (pow_nonneg (abs_nonneg v) 2) (by positivity)
    · have hb1 : 1 ≤ b := by omega
      have hexp : b = (b - 1) + 1 := (Nat.sub_add_cancel hb1).symm
      have hdeg : b - 1 = 1 + b - 2 := by omega
      simp only [pow_one]
      nth_rw 1 [hexp]
      rw [pow_add, pow_one, ← hdeg]
      calc |u| * (|v| ^ (b - 1) * |v|)
          = |v| ^ (b - 1) * (|u| * |v|) := by ring
        _ ≤ r ^ (b - 1) * (u ^ 2 + v ^ 2) :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg v) hv_le _) huv
              (mul_nonneg (abs_nonneg u) (abs_nonneg v)) (by positivity)

/-- Monomial bound scaled by a rational/real coefficient `c`. -/
lemma abs_monomial_mul_le_max_pow (c : ℝ) {a b : ℕ} (hab : 2 ≤ a + b) (u v : ℝ) :
    |c * u ^ a * v ^ b| ≤ |c| * max |u| |v| ^ (a + b - 2) * (u ^ 2 + v ^ 2) := by
  rw [mul_assoc, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_monomial_le_max_pow hab u v) (abs_nonneg c)

/-- Local punctured-square positivity (`Local lemma` of Section 5.3): if
`F = F2 + F3 + F4 + F5 + F6`, where `F2(u, v) = c20 * u^2 + c11 * u * v + c02 * v^2` dominates
`m * (u^2 + v^2)` (`m > 0`), each homogeneous higher-degree remainder `Fk` (`k = 3, 4, 5, 6`)
satisfies `|Fk u v| ≤ Mk * max |u| |v| ^ (k - 2) * (u^2 + v^2)`, and
`M3 * ρ + M4 * ρ^2 + M5 * ρ^3 + M6 * ρ^4 < m`, then `0 < F u v` on the punctured square
`0 < max |u| |v| ≤ ρ`. -/
theorem local_quad2D_pos {F F2 F3 F4 F5 F6 : ℝ → ℝ → ℝ}
    {c20 c11 c02 m M3 M4 M5 M6 ρ : ℝ}
    (hF : ∀ u v : ℝ, F u v = F2 u v + F3 u v + F4 u v + F5 u v + F6 u v)
    (hF2 : ∀ u v : ℝ, F2 u v = c20 * u ^ 2 + c11 * u * v + c02 * v ^ 2)
    (hm : 0 < m) (hc20 : 0 < c20 - m)
    (hdisc : 0 ≤ 4 * (c20 - m) * (c02 - m) - c11 ^ 2)
    (hM3 : 0 ≤ M3) (hM4 : 0 ≤ M4) (hM5 : 0 ≤ M5) (hM6 : 0 ≤ M6)
    (hF3 : ∀ u v : ℝ, |F3 u v| ≤ M3 * max |u| |v| ^ 1 * (u ^ 2 + v ^ 2))
    (hF4 : ∀ u v : ℝ, |F4 u v| ≤ M4 * max |u| |v| ^ 2 * (u ^ 2 + v ^ 2))
    (hF5 : ∀ u v : ℝ, |F5 u v| ≤ M5 * max |u| |v| ^ 3 * (u ^ 2 + v ^ 2))
    (hF6 : ∀ u v : ℝ, |F6 u v| ≤ M6 * max |u| |v| ^ 4 * (u ^ 2 + v ^ 2))
    (_hρ : 0 < ρ)
    (hbound : M3 * ρ + M4 * ρ ^ 2 + M5 * ρ ^ 3 + M6 * ρ ^ 4 < m)
    {u v : ℝ} (hu : |u| ≤ ρ) (hv : |v| ≤ ρ) (huv : u ≠ 0 ∨ v ≠ 0) :
    0 < F u v := by
  set r := max |u| |v|
  have hr0 : 0 ≤ r := le_max_of_le_left (abs_nonneg u)
  have hrρ : r ≤ ρ := max_le hu hv
  have hnorm_pos : 0 < u ^ 2 + v ^ 2 := by
    rcases huv with hu0 | hv0
    · linarith [sq_pos_of_ne_zero hu0, sq_nonneg v]
    · linarith [sq_nonneg u, sq_pos_of_ne_zero hv0]
  have hnorm_nonneg : 0 ≤ u ^ 2 + v ^ 2 := le_of_lt hnorm_pos
  have h2 : m * (u ^ 2 + v ^ 2) ≤ F2 u v := by
    rw [hF2]
    exact quadForm2D_ge_mul_normSq hm hc20 hdisc u v
  have h3 : -(M3 * ρ * (u ^ 2 + v ^ 2)) ≤ F3 u v := by
    have h1 : |F3 u v| ≤ M3 * ρ * (u ^ 2 + v ^ 2) := by
      calc |F3 u v| ≤ M3 * r ^ 1 * (u ^ 2 + v ^ 2) := hF3 u v
        _ ≤ M3 * ρ * (u ^ 2 + v ^ 2) := by
            rw [pow_one]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hrρ hM3) hnorm_nonneg
    linarith [(abs_le.mp h1).1]
  have h4 : -(M4 * ρ ^ 2 * (u ^ 2 + v ^ 2)) ≤ F4 u v := by
    have h1 : |F4 u v| ≤ M4 * ρ ^ 2 * (u ^ 2 + v ^ 2) := by
      calc |F4 u v| ≤ M4 * r ^ 2 * (u ^ 2 + v ^ 2) := hF4 u v
        _ ≤ M4 * ρ ^ 2 * (u ^ 2 + v ^ 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hrρ 2) hM4) hnorm_nonneg
    linarith [(abs_le.mp h1).1]
  have h5 : -(M5 * ρ ^ 3 * (u ^ 2 + v ^ 2)) ≤ F5 u v := by
    have h1 : |F5 u v| ≤ M5 * ρ ^ 3 * (u ^ 2 + v ^ 2) := by
      calc |F5 u v| ≤ M5 * r ^ 3 * (u ^ 2 + v ^ 2) := hF5 u v
        _ ≤ M5 * ρ ^ 3 * (u ^ 2 + v ^ 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hrρ 3) hM5) hnorm_nonneg
    linarith [(abs_le.mp h1).1]
  have h6 : -(M6 * ρ ^ 4 * (u ^ 2 + v ^ 2)) ≤ F6 u v := by
    have h1 : |F6 u v| ≤ M6 * ρ ^ 4 * (u ^ 2 + v ^ 2) := by
      calc |F6 u v| ≤ M6 * r ^ 4 * (u ^ 2 + v ^ 2) := hF6 u v
        _ ≤ M6 * ρ ^ 4 * (u ^ 2 + v ^ 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hrρ 4) hM6) hnorm_nonneg
    linarith [(abs_le.mp h1).1]
  have hmargin : 0 < (m - (M3 * ρ + M4 * ρ ^ 2 + M5 * ρ ^ 3 + M6 * ρ ^ 4)) * (u ^ 2 + v ^ 2) :=
    mul_pos (sub_pos.mpr hbound) hnorm_pos
  rw [hF]
  linarith

/-- Univariate local punctured-interval positivity: if `f u = c2 * u ^ 2 + R u` with `0 < c2`,
`|R u| ≤ M * |u| ^ 3`, `0 < ρ`, and `M * ρ < c2`, then `0 < f u` whenever `0 < |u| ≤ ρ`. -/
theorem local_quad1D_pos {f R : ℝ → ℝ} {c2 M ρ : ℝ}
    (hf : ∀ u : ℝ, f u = c2 * u ^ 2 + R u)
    (hc2 : 0 < c2) (hR : ∀ u : ℝ, |R u| ≤ M * |u| ^ 3)
    (_hρ : 0 < ρ) (hbound : M * ρ < c2)
    {u : ℝ} (hu : |u| ≤ ρ) (hu0 : u ≠ 0) :
    0 < f u := by
  have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero hu0
  have hMu : M * |u| < c2 := by
    rcases le_or_gt 0 M with hM | hM
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu hM) hbound
    · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (le_of_lt hM) (abs_nonneg u)) hc2
  have hRu : |R u| < c2 * u ^ 2 := by
    calc |R u| ≤ M * |u| ^ 3 := hR u
      _ = (M * |u|) * u ^ 2 := by
          rw [pow_succ', sq_abs]
          ring
      _ < c2 * u ^ 2 := mul_lt_mul_of_pos_right hMu hu2
  rw [hf]
  linarith [(abs_lt.mp hRu).1]

end Papers.arxiv_2610_33653
