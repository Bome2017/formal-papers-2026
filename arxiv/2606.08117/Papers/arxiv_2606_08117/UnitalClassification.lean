module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Berthier, Gabriel Niebel, Edoardo
   Provenzi, "Markovian dynamics of single-rebit open quantum systems with applications to
   colour perception", arXiv:2606.08117 (v1), https://arxiv.org/abs/2606.08117v1, DOI:
   https://doi.org/10.1007/s10773-026-06379-1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08117.UnitalExponentials

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Classification and Complete Positivity of Unital Markovian Rebit Channels

This module completes Section 2.3 of Berthier, Niebel, and Provenzi (`arXiv:2606.08117v1`) on top
of `Papers.arxiv_2606_08117.UnitalExponentials`, establishing under standard Lean axioms:

* **Complete-positivity equivalence (Proposition 2, `theo1.1`)**: `cp_unitalZero_iff`,
  `cp_unitalNeg_iff`, `cp_unitalPos_iff`, and the unified equivalence `cp_unital_iff` proving
  `(∀ t ≥ 0, SatisfiesChannelConstraints (Λ₁ t) (Λ₂ t) 0) ↔ l₁ + l₀ ≤ 0` for `0 ≤ l₁` across
  all three `sl(2, ℝ)` orbit regimes `q = 0`, `q < 0`, and `q > 0`.
* **Classification theorems and Corollary 2.1 (`eq:corRDR`)**: `proposition_unital_classification`,
  `proposition_unital_classification_with_cp` (incorporating the WLOG ordering `0 ≤ l₁` via `C` or
  `C.swapChannel`, conjugation by `U ∈ {rotMat (C.θ₂ 0), rotMat (π / 2) * rotMat (C.θ₂ 0)}`,
  canonical singular values, and the unified CP equivalence), `corollary_unital_RDR`, and
  `MarkovianRebitChannel.exists_conjChannel_linMat_RDR`.
* **Witnesses**: `exists_signed_angle_erratum_q_pos`, `exists_crossing_singular_values_q_pos`,
  and `exists_unital_markovianRebitChannel_all_orbits`.

## Source correspondence

* `arXiv:2606.08117v1`, Section 2.3 (`subsec:unitalgeneral`): `eq:l1assumption`, `eq:necessary`,
  `eq:l0assumption`, `eq:CPunital`, Proposition 2 (`theo1.1`), Corollary 2.1 (`eq:corRDR`), and
  Figure 3.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_08117

open Matrix
open scoped InnerProductSpace

/-! ### Part 5: Complete positivity equivalence `CP ↔ l₁ + l₀ ≤ 0` (Proposition 2) -/

private lemma hasDerivAt_exp_mul (a s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (a * u)) (a * Real.exp (a * s)) s := by
  have h := ((hasDerivAt_id s).const_mul a).exp
  rw [show Real.exp (a * id s) * (a * 1) = a * Real.exp (a * s) from by simp [mul_comm]] at h
  exact h

private lemma quadratic_le_exp {u : ℝ} (hu : 0 ≤ u) :
    1 + u + u ^ 2 / 2 ≤ Real.exp u := by
  let f : ℝ → ℝ := fun x ↦ Real.exp x - (1 + x + x ^ 2 / 2)
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (Real.exp x - (1 + x)) x := by
    intro x
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
      convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
    have hpoly : HasDerivAt (fun y : ℝ ↦ 1 + y + y ^ 2 / 2) (1 + x) x := by
      have h := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).add hsq
      convert h using 1
      · rfl
      · ring
    exact (Real.hasDerivAt_exp x).sub hpoly
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hf_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hf_deriv x).differentiableAt.differentiableWithinAt) fun x _ ↦ ?_
    rw [(hf_deriv x).deriv]; linarith [Real.add_one_le_exp x]
  have h0 : f 0 ≤ f u := hmono Set.self_mem_Ici hu hu
  simp only [f, Real.exp_zero, zero_pow two_ne_zero, zero_div, add_zero, sub_self] at h0
  linarith

private lemma sqrt_one_add_sq_add_le_exp {u : ℝ} (hu : 0 ≤ u) :
    √(1 + u ^ 2) + u ≤ Real.exp u := by
  have hexp := quadratic_le_exp hu
  have hsub : 0 ≤ Real.exp u - u := by nlinarith
  have hsq : 1 + u ^ 2 ≤ (Real.exp u - u) ^ 2 := by
    have h1 : 1 + u ^ 2 / 2 ≤ Real.exp u - u := by linarith
    have h2 : (1 + u ^ 2 / 2) ^ 2 ≤ (Real.exp u - u) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (u ^ 2)]
  linarith [(Real.sqrt_le_iff).mpr ⟨hsub, hsq⟩]

private lemma mul_sinh_le_sinh_mul {c x : ℝ} (hc : 1 ≤ c) (hx : 0 ≤ x) :
    c * Real.sinh x ≤ Real.sinh (c * x) := by
  let g : ℝ → ℝ := fun y ↦ Real.sinh (c * y) - c * Real.sinh y
  have hg_deriv : ∀ y : ℝ, HasDerivAt g (c * (Real.cosh (c * y) - Real.cosh y)) y := by
    intro y
    have h1 : HasDerivAt (fun u ↦ Real.sinh (c * u)) (Real.cosh (c * y) * c) y := by
      simpa using ((hasDerivAt_id y).const_mul c).sinh
    have h2 : HasDerivAt (fun u ↦ c * Real.sinh u) (c * Real.cosh y) y :=
      (Real.hasDerivAt_sinh y).const_mul c
    convert h1.sub h2 using 1; ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ ↦ (hg_deriv y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hg_deriv y).differentiableAt.differentiableWithinAt) fun y hy ↦ ?_
    rw [(hg_deriv y).deriv]
    have hy0 : 0 ≤ y := le_of_lt (by simpa [interior_Ici] using hy)
    have hcosh : Real.cosh y ≤ Real.cosh (c * y) := by
      rw [Real.cosh_eq, Real.cosh_eq]
      have h1 : Real.exp y ≤ Real.exp (c * y) := Real.exp_le_exp.mpr (by nlinarith)
      have h2 : 1 ≤ Real.exp (y + c * y) := by
        rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith)
      have hprod := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
      have hid : Real.exp (c * y) + Real.exp (-(c * y)) - (Real.exp y + Real.exp (-y)) =
          (Real.exp (c * y) - Real.exp y) * (Real.exp (y + c * y) - 1) / Real.exp (y + c * y) := by
        rw [Real.exp_neg, Real.exp_neg, Real.exp_add]
        field_simp [(Real.exp_pos y).ne', (Real.exp_pos (c * y)).ne']; ring
      linarith [div_nonneg hprod (Real.exp_pos (y + c * y)).le]
    exact mul_nonneg (by linarith) (sub_nonneg.mpr hcosh)
  have h0 : g 0 ≤ g x := hmono Set.self_mem_Ici hx hx
  simp only [g, mul_zero, Real.sinh_zero, sub_self] at h0; linarith

private lemma self_le_sinh {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  let g : ℝ → ℝ := fun y ↦ Real.sinh y - y
  have hg_deriv : ∀ y : ℝ, HasDerivAt g (Real.cosh y - 1) y :=
    fun y ↦ (Real.hasDerivAt_sinh y).sub (hasDerivAt_id y)
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ ↦ (hg_deriv y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hg_deriv y).differentiableAt.differentiableWithinAt) fun y _ ↦ ?_
    rw [(hg_deriv y).deriv]; linarith [Real.one_le_cosh y]
  have h0 : g 0 ≤ g x := hmono Set.self_mem_Ici hx hx
  simp only [g, Real.sinh_zero, sub_self] at h0; linarith

private lemma nonneg_of_hasDerivAt_zero_of_nonneg {f : ℝ → ℝ} {d : ℝ} (hf0 : f 0 = 0)
    (hnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t) (hd : HasDerivAt f d 0) : 0 ≤ d := by
  have hlim : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * f t) (nhdsWithin 0 (Set.Ioi 0)) (nhds d) := by
    have h1 := hd.hasDerivWithinAt (s := Set.Ioi 0)
    rw [hasDerivWithinAt_iff_tendsto_slope] at h1
    refine (h1.mono_left (nhdsWithin_mono 0 fun x hx ↦ ⟨hx, ne_of_gt hx⟩)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp [slope_def_field, div_eq_inv_mul, hf0]
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact mul_nonneg (inv_nonneg.mpr (le_of_lt ht)) (hnn t (le_of_lt ht))

private lemma add_le_zero_of_exp_mul_one_add_le {l₀ l₁ : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → Real.exp (l₀ * t) * (1 + l₁ * t) ≤ 1) : l₁ + l₀ ≤ 0 := by
  have hnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.exp ((-l₀) * t) - (1 + l₁ * t) := by
    intro t ht
    have h2 := mul_le_mul_of_nonneg_left (h t ht) (Real.exp_pos ((-l₀) * t)).le
    rw [← mul_assoc, ← Real.exp_add, show (-l₀) * t + l₀ * t = 0 from by ring, Real.exp_zero,
      one_mul, mul_one] at h2
    linarith
  have h1 : HasDerivAt (fun t ↦ Real.exp ((-l₀) * t)) (-l₀) 0 := by
    have := hasDerivAt_exp_mul (-l₀) 0; convert this using 1; simp
  have h2 : HasDerivAt (fun t ↦ 1 + l₁ * t) l₁ 0 := by
    have := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasDerivAt_id 0).const_mul l₁)
    convert this using 1
    · ext; simp
    · simp
  linarith [nonneg_of_hasDerivAt_zero_of_nonneg (by simp) hnn (h1.sub h2)]

/-- Complete positivity equivalence in Case 1 (`q = 0`, Proposition 2): for `l₁ ≥ 0`, the unital CP
conditions hold for all `t ≥ 0` if and only if `l₁ + l₀ ≤ 0`. -/
theorem cp_unitalZero_iff {l₀ l₁ : ℝ} (hl₁ : 0 ≤ l₁) :
    (∀ t : ℝ, 0 ≤ t →
      SatisfiesChannelConstraints (unitalLam₁Zero l₀ l₁ t) (unitalLam₂Zero l₀ l₁ t) 0) ↔
      l₁ + l₀ ≤ 0 := by
  constructor
  · intro h
    refine add_le_zero_of_exp_mul_one_add_le fun t ht ↦ ?_
    have hpos := unitalLamZero_pos l₀ l₁ t
    have hle := ((satisfiesChannelConstraints_zero_iff hpos.1.le hpos.2.le).mp (h t ht)).1
    rw [unitalLam₁Zero_def] at hle
    have hsq : 1 ≤ √(1 + (l₁ * t) ^ 2) :=
      Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le) hle
  · intro hsum t ht
    have hpos := unitalLamZero_pos l₀ l₁ t
    rw [satisfiesChannelConstraints_zero_iff hpos.1.le hpos.2.le]
    have h1 : unitalLam₁Zero l₀ l₁ t ≤ 1 := by
      rw [unitalLam₁Zero_def]
      calc
        Real.exp (l₀ * t) * (√(1 + (l₁ * t) ^ 2) + l₁ * t)
          ≤ Real.exp (l₀ * t) * Real.exp (l₁ * t) :=
            mul_le_mul_of_nonneg_left (sqrt_one_add_sq_add_le_exp (mul_nonneg hl₁ ht))
              (Real.exp_pos _).le
        _ = Real.exp ((l₁ + l₀) * t) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg hsum ht)
        _ = 1 := Real.exp_zero
    have h2 : unitalLam₂Zero l₀ l₁ t ≤ unitalLam₁Zero l₀ l₁ t := by
      rw [unitalLam₁Zero_def, unitalLam₂Zero_def]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (Real.exp_pos _).le
    exact ⟨h1, h2.trans h1⟩

/-- Complete positivity equivalence in Case 2 (`q < 0`, Proposition 2): for `l₁ ≥ 0`, the unital CP
conditions hold for all `t ≥ 0` if and only if `l₁ + l₀ ≤ 0`. -/
theorem cp_unitalNeg_iff {l₀ l₁ l₃ : ℝ} (hq : l₃ ^ 2 - l₁ ^ 2 < 0) (hl₁ : 0 ≤ l₁) :
    (∀ t : ℝ, 0 ≤ t →
      SatisfiesChannelConstraints (unitalLam₁Neg l₀ l₁ l₃ t) (unitalLam₂Neg l₀ l₁ l₃ t) 0) ↔
      l₁ + l₀ ≤ 0 := by
  set q := l₃ ^ 2 - l₁ ^ 2
  set r := √(-q)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hq)
  have hr_sq : r ^ 2 = -q := Real.sq_sqrt (neg_nonneg.mpr hq.le)
  have hr_le : r ≤ l₁ := by nlinarith [sq_nonneg l₃]
  have hrew : ∀ t : ℝ,
      unitalLam₁Neg l₀ l₁ l₃ t =
        Real.exp (l₀ * t) * (√(1 + ((l₁ / r) * Real.sinh (t * r)) ^ 2) +
          (l₁ / r) * Real.sinh (t * r)) := by
    intro t
    rw [unitalLam₁Neg_def]
    have hsq : 1 + ((l₁ / r) * Real.sinh (t * r)) ^ 2 =
        (Real.sinh (t * r) ^ 2 * l₁ ^ 2 - q) / r ^ 2 := by
      field_simp [hr_pos.ne']; linarith [hr_sq]
    rw [hsq, Real.sqrt_div (by nlinarith [sq_nonneg (Real.sinh (t * r) * l₁)]),
      Real.sqrt_sq hr_pos.le]; ring
  constructor
  · intro h
    refine add_le_zero_of_exp_mul_one_add_le fun t ht ↦ ?_
    have hpos := unitalLamNeg_pos l₀ hq t
    have hle := ((satisfiesChannelConstraints_zero_iff hpos.1.le hpos.2.le).mp (h t ht)).1
    rw [hrew t] at hle
    set u := (l₁ / r) * Real.sinh (t * r)
    have hu : l₁ * t ≤ u := by
      calc
        l₁ * t = (l₁ / r) * (t * r) := by field_simp [hr_pos.ne']
        _ ≤ (l₁ / r) * Real.sinh (t * r) :=
          mul_le_mul_of_nonneg_left (self_le_sinh (mul_nonneg ht hr_pos.le))
            (div_nonneg hl₁ hr_pos.le)
    have hsq : 1 ≤ √(1 + u ^ 2) :=
      Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le) hle
  · intro hsum t ht
    have hpos := unitalLamNeg_pos l₀ hq t
    rw [satisfiesChannelConstraints_zero_iff hpos.1.le hpos.2.le]
    have h1 : unitalLam₁Neg l₀ l₁ l₃ t ≤ 1 := by
      rw [hrew t]
      set u := (l₁ / r) * Real.sinh (t * r)
      have hu_nn : 0 ≤ u :=
        mul_nonneg (div_nonneg hl₁ hr_pos.le) (Real.sinh_nonneg_iff.mpr (mul_nonneg ht hr_pos.le))
      have hu_le : u ≤ Real.sinh (l₁ * t) := by
        have hm := mul_sinh_le_sinh_mul ((one_le_div hr_pos).mpr hr_le) (mul_nonneg ht hr_pos.le)
        rwa [show (l₁ / r) * (t * r) = l₁ * t from by field_simp [hr_pos.ne']] at hm
      have hsqrt_le : √(1 + u ^ 2) + u ≤ Real.exp (l₁ * t) := by
        have hcosh : √(1 + Real.sinh (l₁ * t) ^ 2) = Real.cosh (l₁ * t) := by
          rw [show 1 + Real.sinh (l₁ * t) ^ 2 = Real.cosh (l₁ * t) ^ 2 from by
            linarith [Real.cosh_sq_sub_sinh_sq (l₁ * t)], Real.sqrt_sq (Real.cosh_pos _).le]
        have hle1 : √(1 + u ^ 2) ≤ Real.cosh (l₁ * t) :=
          hcosh ▸ Real.sqrt_le_sqrt (by nlinarith)
        linarith [Real.cosh_add_sinh (l₁ * t)]
      calc
        Real.exp (l₀ * t) * (√(1 + u ^ 2) + u)
          ≤ Real.exp (l₀ * t) * Real.exp (l₁ * t) :=
            mul_le_mul_of_nonneg_left hsqrt_le (Real.exp_pos _).le
        _ = Real.exp ((l₁ + l₀) * t) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg hsum ht)
        _ = 1 := Real.exp_zero
    have h2 : unitalLam₂Neg l₀ l₁ l₃ t ≤ unitalLam₁Neg l₀ l₁ l₃ t := by
      rw [unitalLam₁Neg_def, unitalLam₂Neg_def]
      have hsh : 0 ≤ Real.sinh (t * r) * l₁ :=
        mul_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg ht hr_pos.le)) hl₁
      exact mul_le_mul_of_nonneg_left (by linarith) (div_pos (Real.exp_pos _) hr_pos).le
    exact ⟨h1, h2.trans h1⟩

/-- Complete positivity equivalence in Case 3 (`q > 0`, Proposition 2): for `l₁ ≥ 0`, the unital CP
conditions hold for all `t ≥ 0` if and only if `l₁ + l₀ ≤ 0`. -/
theorem cp_unitalPos_iff {l₀ l₁ l₃ : ℝ} (hq : 0 < l₃ ^ 2 - l₁ ^ 2) (hl₁ : 0 ≤ l₁) :
    (∀ t : ℝ, 0 ≤ t →
      SatisfiesChannelConstraints (unitalLam₁Pos l₀ l₁ l₃ t) (unitalLam₂Pos l₀ l₁ l₃ t) 0) ↔
      l₁ + l₀ ≤ 0 := by
  set q := l₃ ^ 2 - l₁ ^ 2
  set ω := √q
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr hq
  have hω_sq : ω ^ 2 = q := Real.sq_sqrt hq.le
  constructor
  · intro h
    have hnn : ∀ t : ℝ, 0 ≤ t →
        0 ≤ Real.exp ((-l₀) * t) - (1 + (l₁ / ω) * Real.sin (t * ω)) := by
      intro t ht
      have hpos := unitalLamPos_pos l₀ hq t
      have hle := ((satisfiesChannelConstraints_zero_iff hpos.1.le hpos.2.le).mp (h t ht)).1
      rw [unitalLam₁Pos_def] at hle
      have hsq : ω ≤ √(Real.sin (t * ω) ^ 2 * l₁ ^ 2 + q) := by
        rw [← Real.sqrt_sq hω_pos.le, hω_sq]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Real.sin (t * ω) * l₁)])
      have h1 : Real.exp (l₀ * t) * (1 + (l₁ / ω) * Real.sin (t * ω)) ≤ 1 := by
        rw [show Real.exp (l₀ * t) * (1 + (l₁ / ω) * Real.sin (t * ω)) =
            (Real.exp (l₀ * t) / ω) * (ω + Real.sin (t * ω) * l₁) from by
          field_simp [hω_pos.ne']]
        exact le_trans (mul_le_mul_of_nonneg_left (by linarith)
          (div_pos (Real.exp_pos _) hω_pos).le) hle
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos ((-l₀) * t)).le
      rw [← mul_assoc, ← Real.exp_add, show (-l₀) * t + l₀ * t = 0 from by ring, Real.exp_zero,
        one_mul, mul_one] at h2
      linarith
    have h1 : HasDerivAt (fun t ↦ Real.exp ((-l₀) * t)) (-l₀) 0 := by
      have := hasDerivAt_exp_mul (-l₀) 0; convert this using 1; simp
    have hsin : HasDerivAt (fun t ↦ Real.sin (t * ω)) ω 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ω).sin
    have h2 : HasDerivAt (fun t ↦ 1 + (l₁ / ω) * Real.sin (t * ω)) l₁ 0 := by
      have := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hsin.const_mul (l₁ / ω))
      convert this using 1
      rw [zero_add, div_mul_cancel₀ _ hω_pos.ne']
    linarith [nonneg_of_hasDerivAt_zero_of_nonneg (by simp) hnn (h1.sub h2)]
  · intro hsum t ht
    have hpos := unitalLamPos_pos l₀ hq t
    rw [satisfiesChannelConstraints_zero_iff hpos.1.le hpos.2.le]
    set u := l₁ * |Real.sin (t * ω)| / ω
    have hu_nn : 0 ≤ u := by positivity
    have hu_le : u ≤ l₁ * t := by
      have hs : |Real.sin (t * ω)| ≤ t * ω := by
        simpa [abs_of_nonneg (mul_nonneg ht hω_pos.le)] using Real.abs_sin_le_abs (x := t * ω)
      calc
        u ≤ l₁ * (t * ω) / ω :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs hl₁) hω_pos.le
        _ = l₁ * t := by field_simp [hω_pos.ne']
    have hsqrt_eq : √(Real.sin (t * ω) ^ 2 * l₁ ^ 2 + q) / ω = √(1 + u ^ 2) := by
      have hsq : 1 + u ^ 2 = (Real.sin (t * ω) ^ 2 * l₁ ^ 2 + q) / ω ^ 2 := by
        have habs : |Real.sin (t * ω)| ^ 2 = Real.sin (t * ω) ^ 2 := sq_abs _
        dsimp [u]; field_simp [hω_pos.ne']; nlinarith [hω_sq, habs]
      rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq hω_pos.le]
    have hbound : Real.exp (l₀ * t) * (√(1 + u ^ 2) + u) ≤ 1 := by
      calc
        Real.exp (l₀ * t) * (√(1 + u ^ 2) + u)
          ≤ Real.exp (l₀ * t) * Real.exp u :=
            mul_le_mul_of_nonneg_left (sqrt_one_add_sq_add_le_exp hu_nn) (Real.exp_pos _).le
        _ ≤ Real.exp (l₀ * t) * Real.exp (l₁ * t) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu_le) (Real.exp_pos _).le
        _ = Real.exp ((l₁ + l₀) * t) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg hsum ht)
        _ = 1 := Real.exp_zero
    have hsin_le : Real.sin (t * ω) * l₁ / ω ≤ u := by
      refine div_le_div_of_nonneg_right ?_ hω_pos.le
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_abs_self _) hl₁
    have hnsin_le : -(Real.sin (t * ω) * l₁) / ω ≤ u := by
      refine div_le_div_of_nonneg_right ?_ hω_pos.le
      rw [← neg_mul, mul_comm]; exact mul_le_mul_of_nonneg_left (neg_le_abs _) hl₁
    constructor
    · refine le_trans ?_ hbound
      rw [unitalLam₁Pos_def, show (Real.exp (l₀ * t) / ω) * (√(Real.sin (t * ω) ^ 2 * l₁ ^ 2 + q) +
          Real.sin (t * ω) * l₁) = Real.exp (l₀ * t) *
          (√(Real.sin (t * ω) ^ 2 * l₁ ^ 2 + q) / ω + Real.sin (t * ω) * l₁ / ω) from by ring,
        hsqrt_eq]
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    · refine le_trans ?_ hbound
      rw [unitalLam₂Pos_def, show (Real.exp (l₀ * t) / ω) * (√(Real.sin (t * ω) ^ 2 * l₁ ^ 2 + q) -
          Real.sin (t * ω) * l₁) = Real.exp (l₀ * t) *
          (√(Real.sin (t * ω) ^ 2 * l₁ ^ 2 + q) / ω + -(Real.sin (t * ω) * l₁) / ω) from by ring,
        hsqrt_eq]
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le

/-! ### Part 6: Unified Proposition 2 (`theo1.1`), Corollary 2.1 (`eq:corRDR`), and Witnesses -/

section Classification

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- Proposition 2 (`theo1.1`): complete classification of unital Markovian rebit channels into the
three `sl(2, ℝ)` orbit families `q = 0`, `q < 0`, and `q > 0`. -/
theorem proposition_unital_classification (C : MarkovianRebitChannel) (hU : C.IsUnital) :
    ∃ (l₀ l₁ l₃ : ℝ),
      l₀ + l₁ ≤ 0 ∧ l₀ - l₁ ≤ 0 ∧ l₀ ≤ 0 ∧
      (∀ t : ℝ, 0 ≤ t → ∀ v : EuclideanSpace ℝ (Fin 2),
        C.action t v =
          (rotMat (-C.θ₂ 0) * C.conjChannel.linMat t * rotMat (C.θ₂ 0)).toEuclideanLin v) ∧
      ((l₃ ^ 2 - l₁ ^ 2 = 0 ∧ (l₃ = l₁ ∨ l₃ = -l₁) ∧
          ∀ t : ℝ, 0 ≤ t → C.conjChannel.linMat t = unitalZeroMat l₀ l₁ l₃ t) ∨
        (l₃ ^ 2 - l₁ ^ 2 < 0 ∧
          ∀ t : ℝ, 0 ≤ t → C.conjChannel.linMat t = unitalNegMat l₀ l₁ l₃ t) ∨
        (0 < l₃ ^ 2 - l₁ ^ 2 ∧
          ∀ t : ℝ, 0 ≤ t → C.conjChannel.linMat t = unitalPosMat l₀ l₁ l₃ t)) := by
  obtain ⟨l₀, l₁, l₃, _, _, _, _, h1, h2, h0, hlin, _⟩ := C.exists_unitalGenMat
  refine ⟨l₀, l₁, l₃, h1, h2, h0, fun t ht v ↦ ?_, ?_⟩
  · rw [C.action_eq_linMat_of_isUnital hU ht, C.linMat_eq_conjChannel t]
  · rcases lt_trichotomy (l₃ ^ 2 - l₁ ^ 2) 0 with hneg | hzero | hpos
    · exact Or.inr (Or.inl ⟨hneg, fun t ht ↦
        (hlin t ht).trans (exp_unitalGenMat_of_q_neg hneg t)⟩)
    · exact Or.inl ⟨hzero, sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith), fun t ht ↦
        (hlin t ht).trans (exp_unitalGenMat_of_q_eq_zero hzero t)⟩
    · exact Or.inr (Or.inr ⟨hpos, fun t ht ↦
        (hlin t ht).trans (exp_unitalGenMat_of_q_pos hpos t)⟩)

/-- Corollary 2.1 (`eq:corRDR`): every matrix exponential `exp (t • unitalGenMat l₀ l₁ l₃)` admits
the symmetric factorization `R(θ(t)) D(Λ₁(t), Λ₂(t)) R(θ(t))` in all six subcases. -/
theorem corollary_unital_RDR (l₀ l₁ l₃ : ℝ) :
    ∃ (θ Λ₁ Λ₂ : ℝ → ℝ),
      (∀ t : ℝ, 0 < Λ₁ t ∧ 0 < Λ₂ t) ∧
      (∀ t : ℝ, NormedSpace.exp (t • unitalGenMat l₀ l₁ l₃) =
        rotMat (θ t) * scaleMat (Λ₁ t) (Λ₂ t) * rotMat (θ t)) ∧
      ((l₃ ^ 2 - l₁ ^ 2 = 0 ∧ l₁ = 0 ∧ (∀ t, θ t = 0) ∧
          (∀ t, Λ₁ t = Real.exp (l₀ * t) ∧ Λ₂ t = Real.exp (l₀ * t))) ∨
        (l₃ ^ 2 - l₁ ^ 2 = 0 ∧ l₁ ≠ 0 ∧ (∀ t, θ t = unitalAngleZero l₃ t) ∧
          (∀ t, Λ₁ t = unitalLam₁Zero l₀ l₁ t ∧ Λ₂ t = unitalLam₂Zero l₀ l₁ t)) ∨
        (l₃ ^ 2 - l₁ ^ 2 < 0 ∧ l₃ = 0 ∧ 0 < l₁ ∧ (∀ t, θ t = 0) ∧
          (∀ t, Λ₁ t = Real.exp ((l₀ + l₁) * t) ∧ Λ₂ t = Real.exp ((l₀ - l₁) * t))) ∨
        (l₃ ^ 2 - l₁ ^ 2 < 0 ∧ (l₃ ≠ 0 ∨ l₁ ≤ 0) ∧ (∀ t, θ t = unitalAngleNeg l₁ l₃ t) ∧
          (∀ t, Λ₁ t = unitalLam₁Neg l₀ l₁ l₃ t ∧ Λ₂ t = unitalLam₂Neg l₀ l₁ l₃ t)) ∨
        (0 < l₃ ^ 2 - l₁ ^ 2 ∧ l₁ = 0 ∧ (∀ t, θ t = l₃ * t / 2) ∧
          (∀ t, Λ₁ t = Real.exp (l₀ * t) ∧ Λ₂ t = Real.exp (l₀ * t))) ∨
        (0 < l₃ ^ 2 - l₁ ^ 2 ∧ l₁ ≠ 0 ∧ (∀ t, θ t = unitalAnglePos l₁ l₃ t) ∧
          (∀ t, Λ₁ t = unitalLam₁Pos l₀ l₁ l₃ t ∧ Λ₂ t = unitalLam₂Pos l₀ l₁ l₃ t))) := by
  rcases lt_trichotomy (l₃ ^ 2 - l₁ ^ 2) 0 with hneg | hzero | hpos
  · by_cases hsub : l₃ = 0 ∧ 0 < l₁
    · obtain ⟨rfl, hl₁⟩ := hsub
      refine ⟨fun _ ↦ 0, fun t ↦ Real.exp ((l₀ + l₁) * t), fun t ↦ Real.exp ((l₀ - l₁) * t),
        fun t ↦ ⟨Real.exp_pos _, Real.exp_pos _⟩, fun t ↦ ?_,
        Or.inr (Or.inr (Or.inl ⟨hneg, rfl, hl₁, fun _ ↦ rfl, fun _ ↦ ⟨rfl, rfl⟩⟩))⟩
      rw [exp_unitalGenMat_of_q_neg hneg t, unitalNegMat_of_l3_eq_zero hl₁ t, rotMat_zero,
        one_mul, mul_one]
    · push Not at hsub
      have hor : l₃ ≠ 0 ∨ l₁ ≤ 0 := if h3 : l₃ = 0 then Or.inr (hsub h3) else Or.inl h3
      refine ⟨unitalAngleNeg l₁ l₃, unitalLam₁Neg l₀ l₁ l₃, unitalLam₂Neg l₀ l₁ l₃,
        fun t ↦ unitalLamNeg_pos l₀ hneg t, fun t ↦ ?_,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨hneg, hor, fun _ ↦ rfl, fun _ ↦ ⟨rfl, rfl⟩⟩)))⟩
      rw [exp_unitalGenMat_of_q_neg hneg t, unitalNegMat_eq_rotMat_scaleMat_rotMat hneg t]
  · by_cases hl₁ : l₁ = 0
    · refine ⟨fun _ ↦ 0, fun t ↦ Real.exp (l₀ * t), fun t ↦ Real.exp (l₀ * t),
        fun t ↦ ⟨Real.exp_pos _, Real.exp_pos _⟩, fun t ↦ ?_,
        Or.inl ⟨hzero, hl₁, fun _ ↦ rfl, fun _ ↦ ⟨rfl, rfl⟩⟩⟩
      rw [exp_unitalGenMat_of_q_eq_zero hzero t, unitalZeroMat_of_l1_eq_zero hzero hl₁ t,
        rotMat_zero, one_mul, mul_one]
    · refine ⟨unitalAngleZero l₃, unitalLam₁Zero l₀ l₁, unitalLam₂Zero l₀ l₁,
        fun t ↦ unitalLamZero_pos l₀ l₁ t, fun t ↦ ?_,
        Or.inr (Or.inl ⟨hzero, hl₁, fun _ ↦ rfl, fun _ ↦ ⟨rfl, rfl⟩⟩)⟩
      rw [exp_unitalGenMat_of_q_eq_zero hzero t, unitalZeroMat_eq_rotMat_scaleMat_rotMat hzero t]
  · by_cases hl₁ : l₁ = 0
    · have hl₃ : l₃ ≠ 0 := by intro h3; subst hl₁; subst h3; norm_num at hpos
      refine ⟨fun t ↦ l₃ * t / 2, fun t ↦ Real.exp (l₀ * t), fun t ↦ Real.exp (l₀ * t),
        fun t ↦ ⟨Real.exp_pos _, Real.exp_pos _⟩, fun t ↦ ?_,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpos, hl₁, fun _ ↦ rfl, fun _ ↦ ⟨rfl, rfl⟩⟩))))⟩
      rw [exp_unitalGenMat_of_q_pos hpos t, hl₁, unitalPosMat_of_l1_eq_zero_RDR hl₃ t]
    · refine ⟨unitalAnglePos l₁ l₃, unitalLam₁Pos l₀ l₁ l₃, unitalLam₂Pos l₀ l₁ l₃,
        fun t ↦ unitalLamPos_pos l₀ hpos t, fun t ↦ ?_,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hpos, hl₁, fun _ ↦ rfl, fun _ ↦ ⟨rfl, rfl⟩⟩))))⟩
      rw [exp_unitalGenMat_of_q_pos hpos t, unitalPosMat_eq_rotMat_scaleMat_rotMat hpos t]

private lemma unitalLamZero_of_l1_eq_zero (l₀ t : ℝ) :
    unitalLam₁Zero l₀ 0 t = Real.exp (l₀ * t) ∧ unitalLam₂Zero l₀ 0 t = Real.exp (l₀ * t) := by
  simp [unitalLam₁Zero_def, unitalLam₂Zero_def]

private lemma unitalLamNeg_of_l3_eq_zero {l₀ l₁ : ℝ} (hl₁ : 0 < l₁) (t : ℝ) :
    unitalLam₁Neg l₀ l₁ 0 t = Real.exp ((l₀ + l₁) * t) ∧
      unitalLam₂Neg l₀ l₁ 0 t = Real.exp ((l₀ - l₁) * t) := by
  rw [unitalLam₁Neg_def, unitalLam₂Neg_def]
  have hr : √(-((0 : ℝ) ^ 2 - l₁ ^ 2)) = l₁ := by
    simpa [zero_pow, sub_eq_add_neg] using Real.sqrt_sq hl₁.le
  have hch : √(Real.sinh (t * l₁) ^ 2 * l₁ ^ 2 - ((0 : ℝ) ^ 2 - l₁ ^ 2)) =
      Real.cosh (t * l₁) * l₁ := by
    rw [show Real.sinh (t * l₁) ^ 2 * l₁ ^ 2 - ((0 : ℝ) ^ 2 - l₁ ^ 2) =
        (Real.cosh (t * l₁) * l₁) ^ 2 by
      have := Real.cosh_sq_sub_sinh_sq (t * l₁); ring_nf; nlinarith]
    exact Real.sqrt_sq (mul_pos (Real.cosh_pos _) hl₁).le
  rw [hr, hch]
  constructor
  · rw [show (Real.exp (l₀ * t) / l₁) * (Real.cosh (t * l₁) * l₁ + Real.sinh (t * l₁) * l₁) =
        Real.exp (l₀ * t) * (Real.cosh (t * l₁) + Real.sinh (t * l₁)) by field_simp [hl₁.ne'],
      Real.cosh_add_sinh, ← Real.exp_add]
    congr 1; ring
  · rw [show (Real.exp (l₀ * t) / l₁) * (Real.cosh (t * l₁) * l₁ - Real.sinh (t * l₁) * l₁) =
        Real.exp (l₀ * t) * (Real.cosh (t * l₁) - Real.sinh (t * l₁)) by field_simp [hl₁.ne'],
      Real.cosh_sub_sinh, ← Real.exp_add]
    congr 1; ring

private lemma unitalLamPos_of_l1_eq_zero {l₀ l₃ : ℝ} (hl₃ : l₃ ≠ 0) (t : ℝ) :
    unitalLam₁Pos l₀ 0 l₃ t = Real.exp (l₀ * t) ∧ unitalLam₂Pos l₀ 0 l₃ t = Real.exp (l₀ * t) := by
  rw [unitalLam₁Pos_def, unitalLam₂Pos_def]
  have hω : 0 < √(l₃ ^ 2 - (0 : ℝ) ^ 2) :=
    Real.sqrt_pos.mpr (by simpa using sq_pos_iff.mpr hl₃)
  simp only [mul_zero, add_zero, sub_zero, zero_pow two_ne_zero, zero_add]
  rw [div_mul_cancel₀ _ (by simpa using hω.ne')]; exact ⟨rfl, rfl⟩

/-- Unified complete-positivity equivalence across all three `sl(2, ℝ)` orbit regimes
`q = 0`, `q < 0`, and `q > 0` (`MarkovRebit.tex:561`): for `0 ≤ l₁`, the canonical singular
values `(Λ₁ t, Λ₂ t)` of `exp (t • unitalGenMat l₀ l₁ l₃)` satisfy the unital CP constraints for
all `t ≥ 0` if and only if `l₁ + l₀ ≤ 0`. -/
theorem cp_unital_iff {l₀ l₁ l₃ : ℝ} (hl₁ : 0 ≤ l₁) :
    ∃ (θ Λ₁ Λ₂ : ℝ → ℝ),
      (∀ t : ℝ, 0 < Λ₁ t ∧ 0 < Λ₂ t) ∧
      (∀ t : ℝ, NormedSpace.exp (t • unitalGenMat l₀ l₁ l₃) =
        rotMat (θ t) * scaleMat (Λ₁ t) (Λ₂ t) * rotMat (θ t)) ∧
      ((l₃ ^ 2 - l₁ ^ 2 = 0 ∧
          (∀ t : ℝ, NormedSpace.exp (t • unitalGenMat l₀ l₁ l₃) = unitalZeroMat l₀ l₁ l₃ t) ∧
          (∀ t : ℝ, Λ₁ t = unitalLam₁Zero l₀ l₁ t ∧ Λ₂ t = unitalLam₂Zero l₀ l₁ t) ∧
          (l₁ + l₀ ≤ 0 ↔ ∀ t : ℝ, 0 ≤ t → SatisfiesChannelConstraints (Λ₁ t) (Λ₂ t) 0)) ∨
        (l₃ ^ 2 - l₁ ^ 2 < 0 ∧
          (∀ t : ℝ, NormedSpace.exp (t • unitalGenMat l₀ l₁ l₃) = unitalNegMat l₀ l₁ l₃ t) ∧
          (∀ t : ℝ, Λ₁ t = unitalLam₁Neg l₀ l₁ l₃ t ∧ Λ₂ t = unitalLam₂Neg l₀ l₁ l₃ t) ∧
          (l₁ + l₀ ≤ 0 ↔ ∀ t : ℝ, 0 ≤ t → SatisfiesChannelConstraints (Λ₁ t) (Λ₂ t) 0)) ∨
        (0 < l₃ ^ 2 - l₁ ^ 2 ∧
          (∀ t : ℝ, NormedSpace.exp (t • unitalGenMat l₀ l₁ l₃) = unitalPosMat l₀ l₁ l₃ t) ∧
          (∀ t : ℝ, Λ₁ t = unitalLam₁Pos l₀ l₁ l₃ t ∧ Λ₂ t = unitalLam₂Pos l₀ l₁ l₃ t) ∧
          (l₁ + l₀ ≤ 0 ↔ ∀ t : ℝ, 0 ≤ t → SatisfiesChannelConstraints (Λ₁ t) (Λ₂ t) 0))) := by
  obtain ⟨θ, Λ₁, Λ₂, hpos, hexp, hcases⟩ := corollary_unital_RDR l₀ l₁ l₃
  refine ⟨θ, Λ₁, Λ₂, hpos, hexp, ?_⟩
  rcases hcases with ⟨hq, rfl, _, hlam⟩ | ⟨hq, _, _, hlam⟩ |
      ⟨hq, rfl, hl₁', _, hlam⟩ | ⟨hq, _, _, hlam⟩ |
      ⟨hq, rfl, _, hlam⟩ | ⟨hq, _, _, hlam⟩
  · have hlam' : ∀ t : ℝ, Λ₁ t = unitalLam₁Zero l₀ 0 t ∧ Λ₂ t = unitalLam₂Zero l₀ 0 t :=
      fun t ↦ ⟨(hlam t).1.trans (unitalLamZero_of_l1_eq_zero l₀ t).1.symm,
        (hlam t).2.trans (unitalLamZero_of_l1_eq_zero l₀ t).2.symm⟩
    have hcp : (∀ t : ℝ, 0 ≤ t → SatisfiesChannelConstraints (Λ₁ t) (Λ₂ t) 0) ↔
        (0 : ℝ) + l₀ ≤ 0 := by
      have heq1 : Λ₁ = unitalLam₁Zero l₀ 0 := funext fun t ↦ (hlam' t).1
      have heq2 : Λ₂ = unitalLam₂Zero l₀ 0 := funext fun t ↦ (hlam' t).2
      rw [heq1, heq2]; exact cp_unitalZero_iff (l₀ := l₀) (le_refl 0)
    exact Or.inl ⟨hq, exp_unitalGenMat_of_q_eq_zero hq, hlam', hcp.symm⟩
  · have hcp : (∀ t : ℝ, 0 ≤ t → SatisfiesChannelConstraints (Λ₁ t) (Λ₂ t) 0) ↔ l₁ + l₀ ≤ 0 := by
      have heq1 : Λ₁ = unitalLam₁Zero l₀ l₁ := funext fun t ↦ (hlam t).1
      have heq2 : Λ₂ = unitalLam₂Zero l₀ l₁ := funext fun t ↦ (hlam t).2
      rw [heq1, heq2]; exact cp_unitalZero_iff (l₀ := l₀) hl₁
    exact Or.inl ⟨hq, exp_unitalGenMat_of_q_eq_zero hq, hlam, hcp.symm⟩
  · have hlam' : ∀ t : ℝ, Λ₁ t = unitalLam₁Neg l₀ l₁ 0 t ∧ Λ₂ t = unitalLam₂Neg l₀ l₁ 0 t :=
      fun t ↦ ⟨(hlam t).1.trans (unitalLamNeg_of_l3_eq_zero hl₁' t).1.symm,
        (hlam t).2.trans (unitalLamNeg_of_l3_eq_zero hl₁' t).2.symm⟩
    have hcp : (∀ t : ℝ, 0 ≤ t → SatisfiesChannelConstraints (Λ₁ t) (Λ₂ t) 0) ↔ l₁ + l₀ ≤ 0 := by
      have heq1 : Λ₁ = unitalLam₁Neg l₀ l₁ 0 := funext fun t ↦ (hlam' t).1
      have heq2 : Λ₂ = unitalLam₂Neg l₀ l₁ 0 := funext fun t ↦ (hlam' t).2
      rw [heq1, heq2]; exact cp_unitalNeg_iff (l₀ := l₀) hq hl₁
    exact Or.inr (Or.inl ⟨hq, exp_unitalGenMat_of_q_neg hq, hlam', hcp.symm⟩)
  · have hcp : (∀ t : ℝ, 0 ≤ t → SatisfiesChannelConstraints (Λ₁ t) (Λ₂ t) 0) ↔ l₁ + l₀ ≤ 0 := by
      have heq1 : Λ₁ = unitalLam₁Neg l₀ l₁ l₃ := funext fun t ↦ (hlam t).1
      have heq2 : Λ₂ = unitalLam₂Neg l₀ l₁ l₃ := funext fun t ↦ (hlam t).2
      rw [heq1, heq2]; exact cp_unitalNeg_iff (l₀ := l₀) hq hl₁
    exact Or.inr (Or.inl ⟨hq, exp_unitalGenMat_of_q_neg hq, hlam, hcp.symm⟩)
  · have hl₃ : l₃ ≠ 0 := fun h3 ↦ by subst h3; norm_num at hq
    have hlam' : ∀ t : ℝ, Λ₁ t = unitalLam₁Pos l₀ 0 l₃ t ∧ Λ₂ t = unitalLam₂Pos l₀ 0 l₃ t :=
      fun t ↦ ⟨(hlam t).1.trans (unitalLamPos_of_l1_eq_zero hl₃ t).1.symm,
        (hlam t).2.trans (unitalLamPos_of_l1_eq_zero hl₃ t).2.symm⟩
    have hcp : (∀ t : ℝ, 0 ≤ t → SatisfiesChannelConstraints (Λ₁ t) (Λ₂ t) 0) ↔
        (0 : ℝ) + l₀ ≤ 0 := by
      have heq1 : Λ₁ = unitalLam₁Pos l₀ 0 l₃ := funext fun t ↦ (hlam' t).1
      have heq2 : Λ₂ = unitalLam₂Pos l₀ 0 l₃ := funext fun t ↦ (hlam' t).2
      rw [heq1, heq2]; exact cp_unitalPos_iff (l₀ := l₀) hq (le_refl 0)
    exact Or.inr (Or.inr ⟨hq, exp_unitalGenMat_of_q_pos hq, hlam', hcp.symm⟩)
  · have hcp : (∀ t : ℝ, 0 ≤ t → SatisfiesChannelConstraints (Λ₁ t) (Λ₂ t) 0) ↔ l₁ + l₀ ≤ 0 := by
      have heq1 : Λ₁ = unitalLam₁Pos l₀ l₁ l₃ := funext fun t ↦ (hlam t).1
      have heq2 : Λ₂ = unitalLam₂Pos l₀ l₁ l₃ := funext fun t ↦ (hlam t).2
      rw [heq1, heq2]; exact cp_unitalPos_iff (l₀ := l₀) hq hl₁
    exact Or.inr (Or.inr ⟨hq, exp_unitalGenMat_of_q_pos hq, hlam, hcp.symm⟩)

/-- Proposition 2 (`theo1.1`, `MarkovRebit.tex:532-562`): complete classification of unital
Markovian rebit channels with WLOG ordering `0 ≤ l₁` (obtained via `C` or `C.swapChannel` and
orthogonal conjugation by `U ∈ {rotMat (C.θ₂ 0), rotMat (Real.pi / 2) * rotMat (C.θ₂ 0)}`) into
the three `sl(2, ℝ)` orbit families `q = 0`, `q < 0`, and `q > 0`, together with the unified
necessity-and-sufficiency complete-positivity equivalence
`l₁ + l₀ ≤ 0 ↔ ∀ t : ℝ, 0 ≤ t → SatisfiesChannelConstraints (Λ₁ t) (Λ₂ t) 0`. -/
theorem proposition_unital_classification_with_cp (C : MarkovianRebitChannel)
    (hU : C.IsUnital) :
    (∃ (C' : MarkovianRebitChannel) (U : Matrix (Fin 2) (Fin 2) ℝ)
      (l₀ l₁ l₃ : ℝ) (θ Λ₁ Λ₂ : ℝ → ℝ),
      ((C' = C ∧ U = rotMat (C.θ₂ 0)) ∨
        (C' = C.swapChannel ∧ U = rotMat (Real.pi / 2) * rotMat (C.θ₂ 0))) ∧
      U ∈ ({rotMat (C.θ₂ 0), rotMat (Real.pi / 2) * rotMat (C.θ₂ 0)} :
        Set (Matrix (Fin 2) (Fin 2) ℝ)) ∧
      C'.IsUnital ∧
      C'.conjChannel.θ₁ 0 = 0 ∧ C'.conjChannel.θ₂ 0 = 0 ∧
      0 ≤ l₁ ∧ l₁ + l₀ ≤ 0 ∧ l₀ ≤ 0 ∧
      HasDerivWithinAt C'.conjChannel.linMat (unitalGenMat l₀ l₁ l₃) (Set.Ici 0) 0 ∧
      HasDerivWithinAt (fun t ↦ C'.lam₁ t - C'.lam₂ t) (2 * l₁) (Set.Ici 0) 0 ∧
      (∀ t : ℝ, 0 ≤ t → C.linMat t = U⁻¹ * C'.conjChannel.linMat t * U) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ v : EuclideanSpace ℝ (Fin 2),
        C.action t v = (U⁻¹ * C'.conjChannel.linMat t * U).toEuclideanLin v) ∧
      (∀ t : ℝ, 0 < Λ₁ t ∧ 0 < Λ₂ t) ∧
      (∀ t : ℝ, 0 ≤ t →
        C'.conjChannel.linMat t =
          rotMat (θ t) * scaleMat (Λ₁ t) (Λ₂ t) * rotMat (θ t)) ∧
      ((l₃ ^ 2 - l₁ ^ 2 = 0 ∧ (l₃ = l₁ ∨ l₃ = -l₁) ∧
          (∀ t : ℝ, 0 ≤ t → C'.conjChannel.linMat t = unitalZeroMat l₀ l₁ l₃ t) ∧
          (∀ t : ℝ, Λ₁ t = unitalLam₁Zero l₀ l₁ t ∧ Λ₂ t = unitalLam₂Zero l₀ l₁ t) ∧
          (l₁ + l₀ ≤ 0 ↔ ∀ t : ℝ, 0 ≤ t → SatisfiesChannelConstraints (Λ₁ t) (Λ₂ t) 0)) ∨
        (l₃ ^ 2 - l₁ ^ 2 < 0 ∧
          (∀ t : ℝ, 0 ≤ t → C'.conjChannel.linMat t = unitalNegMat l₀ l₁ l₃ t) ∧
          (∀ t : ℝ, Λ₁ t = unitalLam₁Neg l₀ l₁ l₃ t ∧ Λ₂ t = unitalLam₂Neg l₀ l₁ l₃ t) ∧
          (l₁ + l₀ ≤ 0 ↔ ∀ t : ℝ, 0 ≤ t → SatisfiesChannelConstraints (Λ₁ t) (Λ₂ t) 0)) ∨
        (0 < l₃ ^ 2 - l₁ ^ 2 ∧
          (∀ t : ℝ, 0 ≤ t → C'.conjChannel.linMat t = unitalPosMat l₀ l₁ l₃ t) ∧
          (∀ t : ℝ, Λ₁ t = unitalLam₁Pos l₀ l₁ l₃ t ∧ Λ₂ t = unitalLam₂Pos l₀ l₁ l₃ t) ∧
          (l₁ + l₀ ≤ 0 ↔ ∀ t : ℝ, 0 ≤ t → SatisfiesChannelConstraints (Λ₁ t) (Λ₂ t) 0)))) ∧
    (∀ (l₀ l₁ l₃ : ℝ), 0 ≤ l₁ →
      ∃ (θ Λ₁ Λ₂ : ℝ → ℝ),
        (∀ t : ℝ, 0 < Λ₁ t ∧ 0 < Λ₂ t) ∧
        (∀ t : ℝ, NormedSpace.exp (t • unitalGenMat l₀ l₁ l₃) =
          rotMat (θ t) * scaleMat (Λ₁ t) (Λ₂ t) * rotMat (θ t)) ∧
        ((l₃ ^ 2 - l₁ ^ 2 = 0 ∧
            (∀ t : ℝ, NormedSpace.exp (t • unitalGenMat l₀ l₁ l₃) = unitalZeroMat l₀ l₁ l₃ t) ∧
            (∀ t : ℝ, Λ₁ t = unitalLam₁Zero l₀ l₁ t ∧ Λ₂ t = unitalLam₂Zero l₀ l₁ t) ∧
            (l₁ + l₀ ≤ 0 ↔ ∀ t : ℝ, 0 ≤ t → SatisfiesChannelConstraints (Λ₁ t) (Λ₂ t) 0)) ∨
          (l₃ ^ 2 - l₁ ^ 2 < 0 ∧
            (∀ t : ℝ, NormedSpace.exp (t • unitalGenMat l₀ l₁ l₃) = unitalNegMat l₀ l₁ l₃ t) ∧
            (∀ t : ℝ, Λ₁ t = unitalLam₁Neg l₀ l₁ l₃ t ∧ Λ₂ t = unitalLam₂Neg l₀ l₁ l₃ t) ∧
            (l₁ + l₀ ≤ 0 ↔ ∀ t : ℝ, 0 ≤ t → SatisfiesChannelConstraints (Λ₁ t) (Λ₂ t) 0)) ∨
          (0 < l₃ ^ 2 - l₁ ^ 2 ∧
            (∀ t : ℝ, NormedSpace.exp (t • unitalGenMat l₀ l₁ l₃) = unitalPosMat l₀ l₁ l₃ t) ∧
            (∀ t : ℝ, Λ₁ t = unitalLam₁Pos l₀ l₁ l₃ t ∧ Λ₂ t = unitalLam₂Pos l₀ l₁ l₃ t) ∧
            (l₁ + l₀ ≤ 0 ↔ ∀ t : ℝ, 0 ≤ t → SatisfiesChannelConstraints (Λ₁ t) (Λ₂ t) 0)))) := by
  refine ⟨?_, fun _ _ _ hl₁ ↦ cp_unital_iff hl₁⟩
  obtain ⟨l₀, l₁', l₃, _, hderiv, _, hlam_d, h1, h2, h0, hlin, _⟩ := C.exists_unitalGenMat
  have hbuild : ∀ (C' : MarkovianRebitChannel) (U : Matrix (Fin 2) (Fin 2) ℝ) (l₁ : ℝ),
      ((C' = C ∧ U = rotMat (C.θ₂ 0)) ∨
        (C' = C.swapChannel ∧ U = rotMat (Real.pi / 2) * rotMat (C.θ₂ 0))) →
      C'.IsUnital → 0 ≤ l₁ → l₁ + l₀ ≤ 0 →
      HasDerivWithinAt C'.conjChannel.linMat (unitalGenMat l₀ l₁ l₃) (Set.Ici 0) 0 →
      HasDerivWithinAt (fun t ↦ C'.lam₁ t - C'.lam₂ t) (2 * l₁) (Set.Ici 0) 0 →
      (∀ t : ℝ, 0 ≤ t → C.linMat t = U⁻¹ * C'.conjChannel.linMat t * U) →
      (∀ t : ℝ, 0 ≤ t → C'.conjChannel.linMat t = NormedSpace.exp (t • unitalGenMat l₀ l₁ l₃)) →
      ∃ (C'' : MarkovianRebitChannel) (U' : Matrix (Fin 2) (Fin 2) ℝ)
        (l₀' l₁' l₃' : ℝ) (θ Λ₁ Λ₂ : ℝ → ℝ),
        ((C'' = C ∧ U' = rotMat (C.θ₂ 0)) ∨
          (C'' = C.swapChannel ∧ U' = rotMat (Real.pi / 2) * rotMat (C.θ₂ 0))) ∧
        U' ∈ ({rotMat (C.θ₂ 0), rotMat (Real.pi / 2) * rotMat (C.θ₂ 0)} :
          Set (Matrix (Fin 2) (Fin 2) ℝ)) ∧
        C''.IsUnital ∧
        C''.conjChannel.θ₁ 0 = 0 ∧ C''.conjChannel.θ₂ 0 = 0 ∧
        0 ≤ l₁' ∧ l₁' + l₀' ≤ 0 ∧ l₀' ≤ 0 ∧
        HasDerivWithinAt C''.conjChannel.linMat (unitalGenMat l₀' l₁' l₃') (Set.Ici 0) 0 ∧
        HasDerivWithinAt (fun t ↦ C''.lam₁ t - C''.lam₂ t) (2 * l₁') (Set.Ici 0) 0 ∧
        (∀ t : ℝ, 0 ≤ t → C.linMat t = U'⁻¹ * C''.conjChannel.linMat t * U') ∧
        (∀ t : ℝ, 0 ≤ t → ∀ v : EuclideanSpace ℝ (Fin 2),
          C.action t v = (U'⁻¹ * C''.conjChannel.linMat t * U').toEuclideanLin v) ∧
        (∀ t : ℝ, 0 < Λ₁ t ∧ 0 < Λ₂ t) ∧
        (∀ t : ℝ, 0 ≤ t →
          C''.conjChannel.linMat t =
            rotMat (θ t) * scaleMat (Λ₁ t) (Λ₂ t) * rotMat (θ t)) ∧
        ((l₃' ^ 2 - l₁' ^ 2 = 0 ∧ (l₃' = l₁' ∨ l₃' = -l₁') ∧
            (∀ t : ℝ, 0 ≤ t → C''.conjChannel.linMat t = unitalZeroMat l₀' l₁' l₃' t) ∧
            (∀ t : ℝ, Λ₁ t = unitalLam₁Zero l₀' l₁' t ∧ Λ₂ t = unitalLam₂Zero l₀' l₁' t) ∧
            (l₁' + l₀' ≤ 0 ↔ ∀ t : ℝ, 0 ≤ t → SatisfiesChannelConstraints (Λ₁ t) (Λ₂ t) 0)) ∨
          (l₃' ^ 2 - l₁' ^ 2 < 0 ∧
            (∀ t : ℝ, 0 ≤ t → C''.conjChannel.linMat t = unitalNegMat l₀' l₁' l₃' t) ∧
            (∀ t : ℝ, Λ₁ t = unitalLam₁Neg l₀' l₁' l₃' t ∧ Λ₂ t = unitalLam₂Neg l₀' l₁' l₃' t) ∧
            (l₁' + l₀' ≤ 0 ↔ ∀ t : ℝ, 0 ≤ t → SatisfiesChannelConstraints (Λ₁ t) (Λ₂ t) 0)) ∨
          (0 < l₃' ^ 2 - l₁' ^ 2 ∧
            (∀ t : ℝ, 0 ≤ t → C''.conjChannel.linMat t = unitalPosMat l₀' l₁' l₃' t) ∧
            (∀ t : ℝ, Λ₁ t = unitalLam₁Pos l₀' l₁' l₃' t ∧ Λ₂ t = unitalLam₂Pos l₀' l₁' l₃' t) ∧
            (l₁' + l₀' ≤ 0 ↔
              ∀ t : ℝ, 0 ≤ t → SatisfiesChannelConstraints (Λ₁ t) (Λ₂ t) 0))) := by
    intro C' U l₁ hCU hU' hl₁ hsum hdG hdlam hmat hexpC'
    obtain ⟨θ, Λ₁, Λ₂, hpos, hexpRDR, hcases⟩ := cp_unital_iff hl₁
    have hUmem : U ∈ ({rotMat (C.θ₂ 0), rotMat (Real.pi / 2) * rotMat (C.θ₂ 0)} :
        Set (Matrix (Fin 2) (Fin 2) ℝ)) := by
      rcases hCU with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    refine ⟨C', U, l₀, l₁, l₃, θ, Λ₁, Λ₂, hCU, hUmem, hU', C'.conjChannel_θ₁_zero,
      C'.conjChannel_θ₂_zero, hl₁, hsum, h0, hdG, hdlam, hmat, fun t ht v ↦ ?_, hpos,
      fun t ht ↦ (hexpC' t ht).trans (hexpRDR t), ?_⟩
    · rw [C.action_eq_linMat_of_isUnital hU ht, hmat t ht]
    · rcases hcases with ⟨hq, hexpQ, hlamQ, hcpQ⟩ | ⟨hq, hexpQ, hlamQ, hcpQ⟩ |
          ⟨hq, hexpQ, hlamQ, hcpQ⟩
      · exact Or.inl ⟨hq, sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith),
          fun t ht ↦ (hexpC' t ht).trans (hexpQ t), hlamQ, hcpQ⟩
      · exact Or.inr (Or.inl ⟨hq, fun t ht ↦ (hexpC' t ht).trans (hexpQ t), hlamQ, hcpQ⟩)
      · exact Or.inr (Or.inr ⟨hq, fun t ht ↦ (hexpC' t ht).trans (hexpQ t), hlamQ, hcpQ⟩)
  by_cases hl₁ : 0 ≤ l₁'
  · refine hbuild C (rotMat (C.θ₂ 0)) l₁' (Or.inl ⟨rfl, rfl⟩) hU hl₁ (by linarith) hderiv
      hlam_d (fun t _ ↦ ?_) hlin
    rw [rotMat_inv, C.linMat_eq_conjChannel t]
  · push Not at hl₁
    have hdG_swap : HasDerivWithinAt C.swapChannel.conjChannel.linMat
        (unitalGenMat l₀ (-l₁') l₃) (Set.Ici 0) 0 := by
      have hfun : C.swapChannel.conjChannel.linMat =
          fun t ↦ rotMat (Real.pi / 2) * C.conjChannel.linMat t * rotMat (-(Real.pi / 2)) :=
        funext C.swapChannel_conjChannel_linMat
      rw [hfun, ← rotMat_pi_div_two_conj_unitalGenMat l₀ l₁' l₃]
      exact (hderiv.const_mul (rotMat (Real.pi / 2))).mul_const (rotMat (-(Real.pi / 2)))
    have hdlam_swap : HasDerivWithinAt (fun t ↦ C.swapChannel.lam₁ t - C.swapChannel.lam₂ t)
        (2 * (-l₁')) (Set.Ici 0) 0 := by
      have hfun : (fun t ↦ C.swapChannel.lam₁ t - C.swapChannel.lam₂ t) =
          fun t ↦ -(C.lam₁ t - C.lam₂ t) := by
        funext t; simp [neg_sub]
      rw [hfun, show 2 * (-l₁') = -(2 * l₁') by ring]
      exact hlam_d.neg
    obtain ⟨G', _, _, hG'_deriv, _, _, hG'_exp⟩ := C.swapChannel.conjChannel.exists_generator
    have hG'_eq : G' = unitalGenMat l₀ (-l₁') l₃ :=
      (hG'_deriv.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
        (hdG_swap.derivWithin (uniqueDiffWithinAt_Ici 0))
    refine hbuild C.swapChannel (rotMat (Real.pi / 2) * rotMat (C.θ₂ 0)) (-l₁')
      (Or.inr ⟨rfl, rfl⟩) (C.swapChannel_isUnital_iff.mpr hU) (by linarith) (by linarith)
      hdG_swap hdlam_swap (fun t _ ↦ ?_) (fun t ht ↦ hG'_eq ▸ hG'_exp t ht)
    have hU_inv : (rotMat (Real.pi / 2) * rotMat (C.θ₂ 0))⁻¹ =
        rotMat (-C.θ₂ 0) * rotMat (-(Real.pi / 2)) := by
      rw [← rotMat_add, rotMat_inv,
        show -(Real.pi / 2 + C.θ₂ 0) = -C.θ₂ 0 + -(Real.pi / 2) by ring, rotMat_add]
    calc
      C.linMat t = rotMat (-C.θ₂ 0) * C.conjChannel.linMat t * rotMat (C.θ₂ 0) :=
        C.linMat_eq_conjChannel t
      _ = rotMat (-C.θ₂ 0) * (rotMat (-(Real.pi / 2)) * rotMat (Real.pi / 2)) *
            C.conjChannel.linMat t * (rotMat (-(Real.pi / 2)) * rotMat (Real.pi / 2)) *
            rotMat (C.θ₂ 0) := by
        rw [rotMat_neg_mul, mul_one, mul_one]
      _ = (rotMat (Real.pi / 2) * rotMat (C.θ₂ 0))⁻¹ *
            (rotMat (Real.pi / 2) * C.conjChannel.linMat t * rotMat (-(Real.pi / 2))) *
            (rotMat (Real.pi / 2) * rotMat (C.θ₂ 0)) := by
        rw [hU_inv]; simp only [mul_assoc]
      _ = (rotMat (Real.pi / 2) * rotMat (C.θ₂ 0))⁻¹ *
            C.swapChannel.conjChannel.linMat t * (rotMat (Real.pi / 2) * rotMat (C.θ₂ 0)) := by
        rw [C.swapChannel_conjChannel_linMat t]

/-- Channel-level `R(θ) D(Λ₁, Λ₂) R(θ)` representation for the linear part `C.conjChannel.linMat`
of any Markovian rebit channel (unital or non-unital). -/
theorem MarkovianRebitChannel.exists_conjChannel_linMat_RDR (C : MarkovianRebitChannel) :
    ∃ (l₀ l₁ l₃ : ℝ) (θ Λ₁ Λ₂ : ℝ → ℝ),
      l₀ + l₁ ≤ 0 ∧ l₀ - l₁ ≤ 0 ∧ l₀ ≤ 0 ∧
      HasDerivWithinAt C.conjChannel.linMat (unitalGenMat l₀ l₁ l₃) (Set.Ici 0) 0 ∧
      (∀ t : ℝ, 0 < Λ₁ t ∧ 0 < Λ₂ t) ∧
      (∀ t : ℝ, 0 ≤ t → C.conjChannel.linMat t =
        rotMat (θ t) * scaleMat (Λ₁ t) (Λ₂ t) * rotMat (θ t)) := by
  obtain ⟨l₀, l₁, l₃, _, hderiv, _, _, h1, h2, h0, hlin, _⟩ := C.exists_unitalGenMat
  obtain ⟨θ, Λ₁, Λ₂, hpos, hexp, _⟩ := corollary_unital_RDR l₀ l₁ l₃
  exact ⟨l₀, l₁, l₃, θ, Λ₁, Λ₂, h1, h2, h0, hderiv, hpos, fun t ht ↦ (hlin t ht).trans (hexp t)⟩

/-- Erratum witness for the `q > 0, l₁ = 0` subcase when `l₃ < 0`: at `l₀ = -1, l₁ = 0, l₃ = -1,
t = π / 2`, the true exponential uses the signed angle `l₃ * t`, disagreeing with `|l₃| * t`. -/
theorem exists_signed_angle_erratum_q_pos :
    ∃ (l₀ l₃ t : ℝ), 0 < t ∧ l₃ < 0 ∧ l₀ ≤ 0 ∧
      NormedSpace.exp (t • unitalGenMat l₀ 0 l₃) =
        scaleMat (Real.exp (l₀ * t)) (Real.exp (l₀ * t)) * rotMat (l₃ * t) ∧
      NormedSpace.exp (t • unitalGenMat l₀ 0 l₃) ≠
        scaleMat (Real.exp (l₀ * t)) (Real.exp (l₀ * t)) * rotMat (|l₃| * t) := by
  refine ⟨-1, -1, Real.pi / 2, by positivity, by norm_num, by norm_num, ?_, ?_⟩
  · have hq : (0 : ℝ) < (-1 : ℝ) ^ 2 - (0 : ℝ) ^ 2 := by norm_num
    rw [exp_unitalGenMat_of_q_pos hq, unitalPosMat_of_l1_eq_zero (by norm_num)]
  · have hq : (0 : ℝ) < (-1 : ℝ) ^ 2 - (0 : ℝ) ^ 2 := by norm_num
    rw [exp_unitalGenMat_of_q_pos hq, unitalPosMat_of_l1_eq_zero (by norm_num)]
    intro heq
    have h10 := congr_fun₂ heq 1 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, scaleMat_apply_one_zero, scaleMat_apply_one_one,
      rotMat_zero_zero, rotMat_one_zero, zero_mul, zero_add, neg_one_mul, abs_neg, abs_one,
      one_mul, Real.sin_neg, Real.sin_pi_div_two, mul_neg, mul_one] at h10
    linarith [Real.exp_pos (-(Real.pi / 2))]

end Classification

/-- Crossing witness (Figure 3): for `l₀ = -3, l₁ = 3, l₃ = 8`, `q = 55 > 0`, the singular values
`λ₁(t)` and `λ₂(t)` cross, with `λ₂(t₁) < λ₁(t₁)` at `t₁ = π / (2 √55)` and `λ₁(t₂) < λ₂(t₂)` at
`t₂ = 3π / (2 √55)`. -/
theorem exists_crossing_singular_values_q_pos :
    ∃ (t₁ t₂ : ℝ), 0 < t₁ ∧ t₁ < t₂ ∧
      unitalLam₂Pos (-3) 3 8 t₁ < unitalLam₁Pos (-3) 3 8 t₁ ∧
      unitalLam₁Pos (-3) 3 8 t₂ < unitalLam₂Pos (-3) 3 8 t₂ := by
  have h55 : (8 : ℝ) ^ 2 - 3 ^ 2 = 55 := by norm_num
  have hω_pos : 0 < √55 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨Real.pi / (2 * √55), 3 * Real.pi / (2 * √55), by positivity, ?_, ?_, ?_⟩
  · rw [div_lt_div_iff_of_pos_right (by positivity)]; linarith [Real.pi_pos]
  · rw [unitalLam₁Pos_def, unitalLam₂Pos_def, h55,
      show Real.pi / (2 * √55) * √55 = Real.pi / 2 from by field_simp [hω_pos.ne'],
      Real.sin_pi_div_two]
    have hfac : 0 < Real.exp (-3 * (Real.pi / (2 * √55))) / √55 :=
      div_pos (Real.exp_pos _) hω_pos
    nlinarith
  · rw [unitalLam₁Pos_def, unitalLam₂Pos_def, h55,
      show 3 * Real.pi / (2 * √55) * √55 = 3 * Real.pi / 2 from by field_simp [hω_pos.ne'],
      show Real.sin (3 * Real.pi / 2) = -1 from by
        rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi from by ring,
          Real.sin_add_pi, Real.sin_pi_div_two]]
    have hfac : 0 < Real.exp (-3 * (3 * Real.pi / (2 * √55))) / √55 :=
      div_pos (Real.exp_pos _) hω_pos
    nlinarith

private def mkUnitalExpChannel (a b c : ℝ) (ha : a ≤ 0) (hb : b ≤ 0)
    (hcomm : c = 0 ∨ a = b) : MarkovianRebitChannel where
  θ₁ t := c * t
  lam₁ t := Real.exp (a * t)
  lam₂ t := Real.exp (b * t)
  θ₂ _ := 0
  w _ := 0
  semigroup t₁ t₂ _ _ v _ := by
    simp only [rebitChannelAction_eq_linear_add_shift, map_zero, add_zero, rotMat_zero, mul_one]
    rw [← toEuclideanLin_mul]
    refine congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M.toEuclideanLin v) ?_
    rcases hcomm with rfl | rfl
    · simp only [zero_mul, add_zero, rotMat_zero, one_mul, scaleMat_mul, ← Real.exp_add, mul_add]
    · have hrot : ∀ x y : ℝ,
          rotMat (c * x) * scaleMat (Real.exp (a * y)) (Real.exp (a * y)) =
            scaleMat (Real.exp (a * y)) (Real.exp (a * y)) * rotMat (c * x) := by
        intro x y; ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
      calc
        rotMat (c * (t₁ + t₂)) *
            scaleMat (Real.exp (a * (t₁ + t₂))) (Real.exp (a * (t₁ + t₂)))
          = (rotMat (c * t₁) * rotMat (c * t₂)) *
              (scaleMat (Real.exp (a * t₁)) (Real.exp (a * t₁)) *
                scaleMat (Real.exp (a * t₂)) (Real.exp (a * t₂))) := by
            rw [mul_add, rotMat_add, scaleMat_mul, ← Real.exp_add, mul_add]
        _ = rotMat (c * t₁) *
              (rotMat (c * t₂) * scaleMat (Real.exp (a * t₁)) (Real.exp (a * t₁))) *
              scaleMat (Real.exp (a * t₂)) (Real.exp (a * t₂)) := by
            simp only [mul_assoc]
        _ = (rotMat (c * t₁) * scaleMat (Real.exp (a * t₁)) (Real.exp (a * t₁))) *
              (rotMat (c * t₂) * scaleMat (Real.exp (a * t₂)) (Real.exp (a * t₂))) := by
            rw [hrot t₂ t₁]; simp only [mul_assoc]
  zero_id v _ := by simp [rebitChannelAction_eq_linear_add_shift]
  continuousOn_θ₁ := (continuous_const.mul continuous_id).continuousOn
  continuousOn_lam₁ := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  continuousOn_lam₂ := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  continuousOn_θ₂ := continuousOn_const
  continuousOn_w := continuousOn_const
  preserves_blochDisk t ht := by
    rw [preservesBlochDisk_rebitChannelAction_iff, preservesBlochDisk_iff]
    intro v hv
    rw [mem_blochDisk_iff_coords] at hv ⊢
    simp only [affineAction_zero, affineAction_one, PiLp.zero_apply, add_zero]
    have h1 : Real.exp (a * t) ^ 2 ≤ 1 := by
      have hp : 0 ≤ Real.exp (a * t) := (Real.exp_pos _).le
      have hl : Real.exp (a * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ha ht)
      nlinarith
    have h2 : Real.exp (b * t) ^ 2 ≤ 1 := by
      have hp : 0 ≤ Real.exp (b * t) := (Real.exp_pos _).le
      have hl : Real.exp (b * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hb ht)
      nlinarith
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  channel_constraints t ht := by
    rw [satisfiesChannelConstraints_zero_iff (Real.exp_pos _).le (Real.exp_pos _).le]
    exact ⟨Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ha ht),
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hb ht)⟩

private lemma mkUnitalExpChannel_spec (a b c : ℝ) (ha : a ≤ 0) (hb : b ≤ 0)
    (hcomm : c = 0 ∨ a = b) :
    let C := mkUnitalExpChannel a b c ha hb hcomm
    C.IsUnital ∧
      HasDerivWithinAt C.conjChannel.linMat
        (unitalGenMat ((a + b) / 2) ((a - b) / 2) c) (Set.Ici 0) 0 := by
  intro C
  refine ⟨C.isUnital_iff.mpr fun _ _ ↦ rfl, ?_⟩
  obtain ⟨l₀', l₁', l₃', _, hG, _⟩ := C.exists_unitalGenMat
  have hlam₁ : HasDerivWithinAt C.lam₁ a (Set.Ici 0) 0 := by
    have h : HasDerivAt (fun t : ℝ ↦ Real.exp (a * t)) a 0 := by
      simpa using hasDerivAt_exp_mul a 0
    exact h.hasDerivWithinAt (s := Set.Ici 0)
  have hlam₂ : HasDerivWithinAt C.lam₂ b (Set.Ici 0) 0 := by
    have h : HasDerivAt (fun t : ℝ ↦ Real.exp (b * t)) b 0 := by
      simpa using hasDerivAt_exp_mul b 0
    exact h.hasDerivWithinAt (s := Set.Ici 0)
  have hθ₁ : HasDerivWithinAt C.θ₁ c (Set.Ici 0) 0 := by
    have h : HasDerivAt (fun t : ℝ ↦ c * t) c 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
    exact h.hasDerivWithinAt (s := Set.Ici 0)
  have hθ₂ : HasDerivWithinAt C.θ₂ 0 (Set.Ici 0) 0 :=
    hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) 0
  obtain ⟨hG_eq, _⟩ := C.unitalGenMat_eq_of_hasDerivWithinAt hlam₁ hlam₂ hθ₁ hθ₂ hG
  rw [add_zero] at hG_eq
  rwa [← hG_eq]

/-- Non-vacuity witnesses for `MarkovianRebitChannel.IsUnital` across all three `sl(2, ℝ)`
orbit regimes (`q = 0`, `q < 0`, and `q > 0`) with `0 ≤ l₁` and `l₁ + l₀ ≤ 0`. -/
theorem exists_unital_markovianRebitChannel_all_orbits :
    (∃ (C : MarkovianRebitChannel) (l₀ l₁ l₃ : ℝ),
      C.IsUnital ∧ 0 ≤ l₁ ∧ l₁ + l₀ ≤ 0 ∧ l₃ ^ 2 - l₁ ^ 2 = 0 ∧
        HasDerivWithinAt C.conjChannel.linMat (unitalGenMat l₀ l₁ l₃) (Set.Ici 0) 0) ∧
    (∃ (C : MarkovianRebitChannel) (l₀ l₁ l₃ : ℝ),
      C.IsUnital ∧ 0 ≤ l₁ ∧ l₁ + l₀ ≤ 0 ∧ l₃ ^ 2 - l₁ ^ 2 < 0 ∧
        HasDerivWithinAt C.conjChannel.linMat (unitalGenMat l₀ l₁ l₃) (Set.Ici 0) 0) ∧
    (∃ (C : MarkovianRebitChannel) (l₀ l₁ l₃ : ℝ),
      C.IsUnital ∧ 0 ≤ l₁ ∧ l₁ + l₀ ≤ 0 ∧ 0 < l₃ ^ 2 - l₁ ^ 2 ∧
        HasDerivWithinAt C.conjChannel.linMat (unitalGenMat l₀ l₁ l₃) (Set.Ici 0) 0) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨hU, hG⟩ :=
      mkUnitalExpChannel_spec (-1) (-1) 0 (by norm_num) (by norm_num) (Or.inl rfl)
    norm_num at hG
    exact ⟨_, -1, 0, 0, hU, by norm_num, by norm_num, by norm_num, hG⟩
  · obtain ⟨hU, hG⟩ :=
      mkUnitalExpChannel_spec (-1) (-2) 0 (by norm_num) (by norm_num) (Or.inl rfl)
    norm_num at hG
    rw [show -(3 / 2 : ℝ) = -3 / 2 by ring] at hG
    exact ⟨_, -3 / 2, 1 / 2, 0, hU, by norm_num, by norm_num, by norm_num, hG⟩
  · obtain ⟨hU, hG⟩ :=
      mkUnitalExpChannel_spec (-1) (-1) 1 (by norm_num) (by norm_num) (Or.inr rfl)
    norm_num at hG
    exact ⟨_, -1, 0, 1, hU, by norm_num, by norm_num, by norm_num, hG⟩

end Papers.arxiv_2606_08117

end
