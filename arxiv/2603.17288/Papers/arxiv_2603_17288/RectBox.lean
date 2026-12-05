module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy Duff, Kisun Lee, "Certifying
   Galois/monodromy Actions via Homotopy Graphs", arXiv:2603.17288,
   https://arxiv.org/abs/2603.17288v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic

/-!
# Complex Interval Boxes and Real-$\ell^\infty$ Norm

This module formalizes the real-$\ell^\infty$ norm $\|z\| := \max_{1 \le i \le n}
\max\{|\Re(z_i)|, |\Im(z_i)|\}$ on $\mathbb{C}^n$ and closed rectangular complex interval boxes
$x + r([-1,1] + i[-1,1])^n$ from Section 2.1 of Duff and Lee (`arXiv:2603.17288`).

## Main declarations

- `rectInfNorm`: the real $\ell^\infty$ norm $\|z\| := \max_i \max\{|\Re(z_i)|, |\Im(z_i)|\}$ on
  $\mathbb{C}^n$.
- `closedRectBox`: closed complex interval box $x + r([-1,1] + i[-1,1])^n$.
- `rectInfNorm_le_norm` and `norm_le_two_mul_rectInfNorm`: norm equivalence between `rectInfNorm`
  and the standard sup norm on `Fin n → ℂ`.
- `convex_closedRectBox` and `isClosed_closedRectBox`: convexity and topological closedness of
  complex interval boxes.

## Source correspondence

- Section 2.1 (`certified-galois.tex`, lines 173–187):
  `rectInfNorm` and `closedRectBox`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_17288

open scoped NNReal

/-! ### Complex real-$\ell^\infty$ norm and interval boxes -/

/-- The real $\ell^\infty$ norm $\|z\| := \max_{1 \le i \le n} \max\{|\Re(z_i)|, |\Im(z_i)|\}$ on
$\mathbb{C}^n$, modeling the radius norm of complex interval vectors. -/
noncomputable def rectInfNorm {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  (Finset.univ.sup fun i : Fin n => Real.toNNReal (max |(z i).re| |(z i).im| : ℝ) : ℝ≥0)

/-- Unfolding lemma for `rectInfNorm`. -/
lemma rectInfNorm_def {n : ℕ} (z : Fin n → ℂ) :
    rectInfNorm z =
      (Finset.univ.sup fun i : Fin n => Real.toNNReal (max |(z i).re| |(z i).im| : ℝ) : ℝ≥0) :=
  rfl

@[simp]
lemma rectInfNorm_nonneg {n : ℕ} (z : Fin n → ℂ) : 0 ≤ rectInfNorm z :=
  NNReal.coe_nonneg _

lemma abs_re_le_rectInfNorm {n : ℕ} (z : Fin n → ℂ) (i : Fin n) :
    |(z i).re| ≤ rectInfNorm z := by
  have h1 : Real.toNNReal (max |(z i).re| |(z i).im|) ≤
      Finset.univ.sup fun j : Fin n => Real.toNNReal (max |(z j).re| |(z j).im|) :=
    Finset.le_sup (f := fun j : Fin n => Real.toNNReal (max |(z j).re| |(z j).im|))
      (Finset.mem_univ i)
  have h2 : max |(z i).re| |(z i).im| ≤ rectInfNorm z := by
    have h1' : (Real.toNNReal (max |(z i).re| |(z i).im|) : ℝ) ≤ rectInfNorm z :=
      NNReal.coe_le_coe.mpr h1
    rwa [Real.coe_toNNReal _ (le_max_of_le_left (abs_nonneg _))] at h1'
  exact (le_max_left _ _).trans h2

lemma abs_im_le_rectInfNorm {n : ℕ} (z : Fin n → ℂ) (i : Fin n) :
    |(z i).im| ≤ rectInfNorm z := by
  have h1 : Real.toNNReal (max |(z i).re| |(z i).im|) ≤
      Finset.univ.sup fun j : Fin n => Real.toNNReal (max |(z j).re| |(z j).im|) :=
    Finset.le_sup (f := fun j : Fin n => Real.toNNReal (max |(z j).re| |(z j).im|))
      (Finset.mem_univ i)
  have h2 : max |(z i).re| |(z i).im| ≤ rectInfNorm z := by
    have h1' : (Real.toNNReal (max |(z i).re| |(z i).im|) : ℝ) ≤ rectInfNorm z :=
      NNReal.coe_le_coe.mpr h1
    rwa [Real.coe_toNNReal _ (le_max_of_le_left (abs_nonneg _))] at h1'
  exact (le_max_right _ _).trans h2

lemma rectInfNorm_le_iff {n : ℕ} {z : Fin n → ℂ} {r : ℝ} (hr : 0 ≤ r) :
    rectInfNorm z ≤ r ↔ ∀ i : Fin n, |(z i).re| ≤ r ∧ |(z i).im| ≤ r := by
  constructor
  · intro h i
    exact ⟨(abs_re_le_rectInfNorm z i).trans h, (abs_im_le_rectInfNorm z i).trans h⟩
  · intro h
    rw [rectInfNorm_def]
    have hsup :
        ((Finset.univ.sup fun i : Fin n => Real.toNNReal (max |(z i).re| |(z i).im|)) : ℝ≥0) ≤
        Real.toNNReal r :=
      Finset.sup_le fun i _ => Real.toNNReal_le_toNNReal (max_le (h i).1 (h i).2)
    have hcoe : ((Finset.univ.sup (α := ℝ≥0) fun i : Fin n =>
        Real.toNNReal (max |(z i).re| |(z i).im|)) : ℝ) ≤ (Real.toNNReal r : ℝ) :=
      NNReal.coe_le_coe.mpr hsup
    rwa [Real.coe_toNNReal r hr] at hcoe

@[simp]
lemma rectInfNorm_zero (n : ℕ) : rectInfNorm (0 : Fin n → ℂ) = 0 := by
  apply le_antisymm _ (rectInfNorm_nonneg _)
  rw [rectInfNorm_le_iff le_rfl]
  intro i
  simp

@[simp]
lemma rectInfNorm_eq_zero {n : ℕ} {z : Fin n → ℂ} : rectInfNorm z = 0 ↔ z = 0 := by
  constructor
  · intro h
    ext i
    have hi := (rectInfNorm_le_iff le_rfl).mp h.le i
    have hre : (z i).re = 0 := abs_nonpos_iff.mp hi.1
    have him : (z i).im = 0 := abs_nonpos_iff.mp hi.2
    exact Complex.ext hre him
  · rintro rfl
    exact rectInfNorm_zero n

@[simp]
lemma rectInfNorm_neg {n : ℕ} (z : Fin n → ℂ) : rectInfNorm (-z) = rectInfNorm z := by
  apply le_antisymm
  · rw [rectInfNorm_le_iff (rectInfNorm_nonneg z)]
    intro i
    simpa using ⟨abs_re_le_rectInfNorm z i, abs_im_le_rectInfNorm z i⟩
  · rw [rectInfNorm_le_iff (rectInfNorm_nonneg (-z))]
    intro i
    have hre : |(z i).re| ≤ rectInfNorm (-z) := by
      simpa using abs_re_le_rectInfNorm (-z) i
    have him : |(z i).im| ≤ rectInfNorm (-z) := by
      simpa using abs_im_le_rectInfNorm (-z) i
    exact ⟨hre, him⟩

lemma rectInfNorm_add_le {n : ℕ} (y z : Fin n → ℂ) :
    rectInfNorm (y + z) ≤ rectInfNorm y + rectInfNorm z := by
  rw [rectInfNorm_le_iff (add_nonneg (rectInfNorm_nonneg y) (rectInfNorm_nonneg z))]
  intro i
  refine ⟨?_, ?_⟩
  · calc
      |((y + z) i).re| = |(y i).re + (z i).re| := rfl
      _ ≤ |(y i).re| + |(z i).re| := abs_add_le _ _
      _ ≤ rectInfNorm y + rectInfNorm z :=
        add_le_add (abs_re_le_rectInfNorm y i) (abs_re_le_rectInfNorm z i)
  · calc
      |((y + z) i).im| = |(y i).im + (z i).im| := rfl
      _ ≤ |(y i).im| + |(z i).im| := abs_add_le _ _
      _ ≤ rectInfNorm y + rectInfNorm z :=
        add_le_add (abs_im_le_rectInfNorm y i) (abs_im_le_rectInfNorm z i)

lemma rectInfNorm_sub_le {n : ℕ} (y z : Fin n → ℂ) :
    rectInfNorm (y - z) ≤ rectInfNorm y + rectInfNorm z := by
  rw [sub_eq_add_neg, ← rectInfNorm_neg z]
  exact rectInfNorm_add_le y (-z)

lemma rectInfNorm_smul_real {n : ℕ} (c : ℝ) (z : Fin n → ℂ) :
    rectInfNorm (c • z) = |c| * rectInfNorm z := by
  apply le_antisymm
  · rw [rectInfNorm_le_iff (mul_nonneg (abs_nonneg c) (rectInfNorm_nonneg z))]
    intro i
    refine ⟨?_, ?_⟩
    · rw [Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_re_le_rectInfNorm z i) (abs_nonneg c)
    · rw [Pi.smul_apply, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_im_le_rectInfNorm z i) (abs_nonneg c)
  · by_cases hc : c = 0
    · simp [hc]
    · have h2 : rectInfNorm z ≤ |c⁻¹| * rectInfNorm (c • z) := by
        rw [rectInfNorm_le_iff (mul_nonneg (abs_nonneg c⁻¹) (rectInfNorm_nonneg (c • z)))]
        intro i
        have hre : |((c⁻¹ • (c • z)) i).re| ≤ |c⁻¹| * rectInfNorm (c • z) := by
          rw [Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_re_le_rectInfNorm (c • z) i) (abs_nonneg c⁻¹)
        have him : |((c⁻¹ • (c • z)) i).im| ≤ |c⁻¹| * rectInfNorm (c • z) := by
          rw [Pi.smul_apply, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero, abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_im_le_rectInfNorm (c • z) i) (abs_nonneg c⁻¹)
        rw [inv_smul_smul₀ hc] at hre him
        exact ⟨hre, him⟩
      have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg c)
      rw [← mul_assoc, ← abs_mul, mul_inv_cancel₀ hc, abs_one, one_mul] at h3
      exact h3

/-- `rectInfNorm` is bounded above by the standard sup norm on `Fin n → ℂ`. -/
lemma rectInfNorm_le_norm {n : ℕ} (z : Fin n → ℂ) : rectInfNorm z ≤ ‖z‖ := by
  rw [rectInfNorm_le_iff (norm_nonneg z)]
  intro i
  refine ⟨?_, ?_⟩
  · exact (Complex.abs_re_le_norm (z i)).trans (norm_le_pi_norm z i)
  · exact (Complex.abs_im_le_norm (z i)).trans (norm_le_pi_norm z i)

/-- The standard sup norm on `Fin n → ℂ` is bounded by `2 * rectInfNorm`. -/
lemma norm_le_two_mul_rectInfNorm {n : ℕ} (z : Fin n → ℂ) : ‖z‖ ≤ 2 * rectInfNorm z := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg zero_le_two (rectInfNorm_nonneg z))]
  intro i
  calc
    ‖z i‖ ≤ |(z i).re| + |(z i).im| := Complex.norm_le_abs_re_add_abs_im (z i)
    _ ≤ rectInfNorm z + rectInfNorm z :=
      add_le_add (abs_re_le_rectInfNorm z i) (abs_im_le_rectInfNorm z i)
    _ = 2 * rectInfNorm z := by ring

/-- Closed complex interval box
$x + r([-1,1] + i[-1,1])^n = \{y \in \mathbb{C}^n \mid \|y - x\| \le r\}$. -/
def closedRectBox {n : ℕ} (x : Fin n → ℂ) (r : ℝ) : Set (Fin n → ℂ) :=
  {y | rectInfNorm (y - x) ≤ r}

lemma mem_closedRectBox_iff {n : ℕ} {x y : Fin n → ℂ} {r : ℝ} :
    y ∈ closedRectBox x r ↔ rectInfNorm (y - x) ≤ r :=
  Iff.rfl

lemma self_mem_closedRectBox {n : ℕ} (x : Fin n → ℂ) {r : ℝ} (hr : 0 ≤ r) :
    x ∈ closedRectBox x r := by
  simp [closedRectBox, hr]

lemma closedRectBox_mono {n : ℕ} (x : Fin n → ℂ) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    closedRectBox x r₁ ⊆ closedRectBox x r₂ :=
  fun _ hy => hy.trans h

lemma convex_closedRectBox {n : ℕ} (x : Fin n → ℂ) (r : ℝ) :
    Convex ℝ (closedRectBox x r) := by
  intro y hy z hz a b ha hb hab
  rw [mem_closedRectBox_iff] at hy hz ⊢
  have hdiff : (a • y + b • z) - x = a • (y - x) + b • (z - x) := by
    calc
      (a • y + b • z) - x = (a • y + b • z) - (a + b) • x := by rw [hab, one_smul]
      _ = a • (y - x) + b • (z - x) := by
        rw [add_smul, smul_sub, smul_sub]
        abel
  rw [hdiff]
  calc
    rectInfNorm (a • (y - x) + b • (z - x))
        ≤ rectInfNorm (a • (y - x)) + rectInfNorm (b • (z - x)) := rectInfNorm_add_le _ _
    _ = |a| * rectInfNorm (y - x) + |b| * rectInfNorm (z - x) := by
      rw [rectInfNorm_smul_real, rectInfNorm_smul_real]
    _ = a * rectInfNorm (y - x) + b * rectInfNorm (z - x) := by
      rw [abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * r + b * r :=
      add_le_add (mul_le_mul_of_nonneg_left hy ha) (mul_le_mul_of_nonneg_left hz hb)
    _ = (a + b) * r := by ring
    _ = r := by rw [hab, one_mul]

lemma continuous_rectInfNorm {n : ℕ} : Continuous (@rectInfNorm n) := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.continuousAt_iff.mpr fun ε hε => ?_
  refine ⟨ε, hε, fun {y} hy => ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hy
  have h1 : rectInfNorm y - rectInfNorm x ≤ rectInfNorm (y - x) :=
    sub_le_iff_le_add.mpr (by simpa [sub_add_cancel] using rectInfNorm_add_le (y - x) x)
  have h2 : rectInfNorm x - rectInfNorm y ≤ rectInfNorm (y - x) := by
    have hsum : rectInfNorm x ≤ rectInfNorm (x - y) + rectInfNorm y := by
      simpa [sub_add_cancel] using rectInfNorm_add_le (x - y) y
    rw [← rectInfNorm_neg (x - y), neg_sub] at hsum
    exact sub_le_iff_le_add.mpr hsum
  have h3 : |rectInfNorm y - rectInfNorm x| ≤ rectInfNorm (y - x) :=
    abs_le.mpr ⟨neg_le.mp (by simpa [neg_sub] using h2), h1⟩
  exact h3.trans_lt ((rectInfNorm_le_norm (y - x)).trans_lt hy)

lemma isClosed_closedRectBox {n : ℕ} (x : Fin n → ℂ) (r : ℝ) :
    IsClosed (closedRectBox x r) := by
  have hcont : Continuous fun y : Fin n → ℂ => rectInfNorm (y - x) :=
    continuous_rectInfNorm.comp (continuous_id.sub continuous_const)
  exact isClosed_le hcont continuous_const

end Papers.arxiv_2603_17288
