module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Rusu, Gabriela Ileana Sebe,
   "Hausdorff Dimension of Growth Rate Level Sets in $\theta$-expansions",
   arXiv:2604.00587 (arXiv:2604.00587v1), https://arxiv.org/abs/2604.00587v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.ThetaExpansion.Basic
public import PaperLib.NumberTheory.DiophantineApproximation.ThetaExpansion.Convergents
public import PaperLib.NumberTheory.DiophantineApproximation.ThetaExpansion.Metric
public import Papers.arxiv_2604_00587.DimensionPreservation
public import Papers.arxiv_2604_00587.HolderMap
public import Papers.arxiv_2604_00587.SparseSequence

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Adjacent Subcylinder Contact and Separation Counterexamples (`arXiv:2604.00587v1`)

This module formalizes the geometric contact of adjacent $\theta$-expansion subcylinders and
explicit counterexamples to the intermediate separation lower bound in Step 1 of the proof of
Lemma 3.9 in Andreas Rusu and Gabriela Ileana Sebe, "Hausdorff
Dimension of Growth Rate Level Sets in $\theta$-expansions" (`arXiv:2604.00587v1`, source file
`Rusu_Sebe_DCDS-S_v4.tex`):

* **Shared subcylinder endpoint (`adjacent_subcylinder_shared_endpoint`)**: For any valid digit
  prefix $(\ell_1, \dots, \ell_n)$ and any digit $d \ge m$, the endpoint
  $\psi_{n+1}(\theta; \ell_1, \dots, \ell_n, d; \theta)$ of the $d$-th subcylinder coincides with
  the endpoint $\psi_{n+1}(\theta; \ell_1, \dots, \ell_n, d + 1; 0)$ of the $(d + 1)$-th
  subcylinder, so the closures of adjacent subcylinders intersect at this common boundary point
  and have separation gap zero, while $\Delta_d$ equals the diameter of the $d$-th subcylinder.
* **Counterexamples (`erratum_adjacent_subcylinder_gap` and
  `erratum_adjacent_subcylinder_gap_cylinderPiece`)**: Under $m = 2$, $\theta = 1/\sqrt{2}$, both
  for $\bar{n} = 2$ and for points $y_1, y_2 \in F(\ell_1, \dots, \ell_L) =
  \mathrm{cylinderPiece}\,\theta\,2\,10000\,N_0\,L\,1\,a$ satisfying all standing and local
  hypotheses of Definition 3.8 and Lemma 3.9 ($M = 10000 > 2m + 1$, $\alpha = 1 > 0$, $N_0 \ge 16$
  satisfying `CondA`, `CondB`, `CondC`, $L = \mathrm{sparseSeq}\,N_0$, `IsAdmissiblePrefix`, and
  first differing digit $d_1 = 2 < 3 = d_2$ at $\bar{n} + 1 = L + 1$), $|y_1 - y_2| < \Delta_2 /
  100 < (\theta Q_{\bar{n}}^2 (d_1 + 1)(d_1 + 2))^{-1}$ holds under standard Lean axioms.

## Main declarations

* `adjacent_subcylinder_shared_endpoint`: identity of the adjacent subcylinder boundary endpoints,
  membership in the intersection of their closures, and subcylinder diameter formula for $\Delta_d$.
* `erratum_adjacent_subcylinder_gap`, `erratum_adjacent_subcylinder_gap_cylinderPiece`: explicit
  irrational counterexamples (including inside `cylinderPiece θ 2 10000 N₀ L 1 a`) violating the
  claimed adjacent-subcylinder gap lower bound.

## Source correspondence

* `Rusu_Sebe_DCDS-S_v4.tex`:
  - Section 3.3.1, Proof of Lemma 3.9 (`\label{lem:holder_continuity}`, Step 1):
    `adjacent_subcylinder_shared_endpoint`, `erratum_adjacent_subcylinder_gap`,
    `erratum_adjacent_subcylinder_gap_cylinderPiece`.

## Formalization Notes

* Formalizes the adjacent subcylinder contact discrepancy in Section 3.3.1 (Step 1 of the proof of
  Lemma 3.9) of `arXiv:2604.00587v1`.
-/

public section

namespace Papers.arxiv_2604_00587

/-! ### Standing Parameter and Quadratic Irrationality Helpers -/

private lemma not_isSquare_of_lt {n k : ℕ} (h1 : k ^ 2 < n) (h2 : n < (k + 1) ^ 2) :
    ¬ IsSquare n := by
  rintro ⟨r, rfl⟩
  rcases le_or_gt r k with hr | hr
  · nlinarith
  · have : k + 1 ≤ r := hr
    nlinarith

private lemma sqrt_two_bounds : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 3 / 2 := by
  refine ⟨Real.lt_sqrt_of_sq_lt (by norm_num), ?_⟩
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private lemma standing_params_two :
    let m : ℕ := 2
    let θ : ℝ := 1 / Real.sqrt 2
    0 < θ ∧ θ < 1 ∧ 0 < m ∧ ¬ IsSquare m ∧ θ ^ 2 = 1 / (m : ℝ) ∧ Irrational θ := by
  intro m θ
  have hsqrt : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 3 / 2 := sqrt_two_bounds
  have hθ0 : 0 < θ := one_div_pos.mpr (by linarith)
  have hθ1 : θ < 1 := (div_lt_one (by linarith)).mpr hsqrt.1
  have hm0 : 0 < m := by decide
  have hm_nsq : ¬ IsSquare m := not_isSquare_of_lt (k := 1) (by decide) (by decide)
  have hθm : θ ^ 2 = 1 / (m : ℝ) := by
    simp only [θ, m, one_div, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Nat.cast_ofNat]
  have hirr : Irrational θ :=
    ThetaExpansion.irrational_of_sq_eq_inv_not_isSquare hθ0 hm_nsq hθm
  exact ⟨hθ0, hθ1, hm0, hm_nsq, hθm, hirr⟩

private lemma not_sq_eq_nat_mul_sq {d : ℕ} (hd : ¬ IsSquare d) (a b : ℤ) (hb : b ≠ 0) :
    a ^ 2 ≠ (d : ℤ) * b ^ 2 := by
  intro h
  have hirr : Irrational (Real.sqrt d) := irrational_sqrt_natCast_iff.mpr hd
  have hrat : ((a : ℚ) / (b : ℚ)) ^ 2 = (d : ℚ) := by
    have hbq : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
    have hq : (a : ℚ) ^ 2 = (d : ℚ) * (b : ℚ) ^ 2 := by exact_mod_cast h
    field_simp
    linarith
  have hsq : (((a : ℚ) / (b : ℚ) : ℚ) : ℝ) = Real.sqrt d ∨
      (((a : ℚ) / (b : ℚ) : ℚ) : ℝ) = -Real.sqrt d := by
    rw [← sq_eq_sq_iff_eq_or_eq_neg, Real.sq_sqrt (Nat.cast_nonneg d)]
    exact_mod_cast hrat
  rcases hsq with hpos | hneg
  · exact hirr ⟨(a : ℚ) / (b : ℚ), hpos⟩
  · refine hirr ⟨-((a : ℚ) / (b : ℚ)), ?_⟩
    rw [Rat.cast_neg, hneg, neg_neg]

private lemma digit_add_eq_digit_iterate (θ x : ℝ) :
    ∀ n j : ℕ, 1 ≤ j →
      ThetaExpansion.digit θ x (n + j) =
        ThetaExpansion.digit θ ((ThetaExpansion.gaussMap θ)^[n] x) j
  | 0, j, _ => by simp
  | n + 1, j, hj => by
    obtain ⟨r, rfl⟩ : ∃ r, j = r + 1 := ⟨j - 1, (Nat.sub_add_cancel hj).symm⟩
    rw [show n + 1 + (r + 1) = (n + r) + 2 by omega, ThetaExpansion.digit_succ_succ,
      show n + r + 1 = n + (r + 1) by omega,
      digit_add_eq_digit_iterate θ (ThetaExpansion.gaussMap θ x) n (r + 1) (by omega),
      ← Function.iterate_succ_apply]

/-! ### Adjacent Subcylinder Shared Endpoint and Counterexample -/

/-- For any valid prefix `a` of length `n` and any digit `d ≥ m`, the endpoint
`mobiusEval θ (Function.update a (n + 1) d) (n + 1) θ` of the $d$-th subcylinder coincides with
the endpoint `mobiusEval θ (Function.update a (n + 1) (d + 1)) (n + 1) 0` of the adjacent
$(d + 1)$-th subcylinder, so their closures share this boundary point and the expression
$\Delta_d$ equals the diameter of the $d$-th subcylinder. -/
theorem adjacent_subcylinder_shared_endpoint {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (a : ℕ → ℕ) (n d : ℕ)
    (ha : ∀ i, 1 ≤ i → i ≤ n → m ≤ a i) (hd : m ≤ d) :
    let w₁ := Function.update a (n + 1) d
    let w₂ := Function.update a (n + 1) (d + 1)
    ThetaExpansion.mobiusEval θ w₁ (n + 1) θ = ThetaExpansion.mobiusEval θ w₂ (n + 1) 0 ∧
      ThetaExpansion.mobiusEval θ w₁ (n + 1) θ ∈
        closure (ThetaExpansion.cylinder θ (n + 1) w₁) ∩
        closure (ThetaExpansion.cylinder θ (n + 1) w₂) ∧
      |ThetaExpansion.mobiusEval θ w₁ (n + 1) θ - ThetaExpansion.mobiusEval θ w₁ (n + 1) 0| =
        θ / ((ThetaExpansion.convDen θ a n * (d : ℝ) * θ + ThetaExpansion.convDenPrev θ a n) *
          (ThetaExpansion.convDen θ a n * ((d : ℝ) + 1) * θ +
            ThetaExpansion.convDenPrev θ a n)) := by
  intro w₁ w₂
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (hm0.trans_le hd)
  have hw₁_self : w₁ (n + 1) = d := Function.update_self (n + 1) d a
  have hw₂_self : w₂ (n + 1) = d + 1 := Function.update_self (n + 1) (d + 1) a
  have h1 : 0 < (w₁ (n + 1) : ℝ) * θ + θ := by
    rw [hw₁_self]
    positivity
  have h2 : 0 < (w₂ (n + 1) : ℝ) * θ + 0 := by
    rw [hw₂_self]
    positivity
  have hcongr : ∀ i, 1 ≤ i → i ≤ n → w₁ i = w₂ i := by
    intro i _ hin
    simp [w₁, w₂, Function.update_of_ne (by omega : i ≠ n + 1)]
  have hshared : ThetaExpansion.mobiusEval θ w₁ (n + 1) θ =
      ThetaExpansion.mobiusEval θ w₂ (n + 1) 0 := by
    rw [ThetaExpansion.mobiusEval_succ θ w₁ n h1, ThetaExpansion.mobiusEval_succ θ w₂ n h2,
      hw₁_self, hw₂_self, ThetaExpansion.mobiusEval_congr θ _ hcongr]
    congr 1
    push_cast
    ring
  have hw₁_m : ∀ i, 1 ≤ i → i ≤ n + 1 → m ≤ w₁ i := by
    intro i hi1 hin
    rcases Nat.lt_or_eq_of_le hin with hlt | rfl
    · simp only [w₁, Function.update_of_ne (by omega : i ≠ n + 1)]
      exact ha i hi1 (Nat.lt_succ_iff.mp hlt)
    · simpa [w₁] using hd
  have hw₂_m : ∀ i, 1 ≤ i → i ≤ n + 1 → m ≤ w₂ i := by
    intro i hi1 hin
    rcases Nat.lt_or_eq_of_le hin with hlt | rfl
    · simp only [w₂, Function.update_of_ne (by omega : i ≠ n + 1)]
      exact ha i hi1 (Nat.lt_succ_iff.mp hlt)
    · simp only [w₂, Function.update_self]
      omega
  have hmem1 : ThetaExpansion.mobiusEval θ w₁ (n + 1) θ ∈
      closure (ThetaExpansion.cylinder θ (n + 1) w₁) := by
    rw [ThetaExpansion.closure_cylinder_eq_Icc hθ0 hm0 hθm (Nat.succ_pos n) hw₁_m]
    exact ⟨min_le_right _ _, le_max_right _ _⟩
  have hmem2 : ThetaExpansion.mobiusEval θ w₁ (n + 1) θ ∈
      closure (ThetaExpansion.cylinder θ (n + 1) w₂) := by
    rw [hshared, ThetaExpansion.closure_cylinder_eq_Icc hθ0 hm0 hθm (Nat.succ_pos n) hw₂_m]
    exact ⟨min_le_left _ _, le_max_left _ _⟩
  have hcongr1 : ∀ i, 1 ≤ i → i ≤ n → w₁ i = a i :=
    fun i _ hin ↦ Function.update_of_ne (by omega : i ≠ n + 1) d a
  have hdiam :
      |ThetaExpansion.mobiusEval θ w₁ (n + 1) θ - ThetaExpansion.mobiusEval θ w₁ (n + 1) 0| =
        θ / ((ThetaExpansion.convDen θ a n * (d : ℝ) * θ + ThetaExpansion.convDenPrev θ a n) *
          (ThetaExpansion.convDen θ a n * ((d : ℝ) + 1) * θ +
            ThetaExpansion.convDenPrev θ a n)) := by
    have hsub := ThetaExpansion.abs_mobiusEval_sub hθ0
      (fun i hi1 hin ↦ hm0.trans_le (hw₁_m i hi1 hin)) hθ0.le le_rfl
    rw [sub_zero, abs_of_pos hθ0, zero_mul, add_zero] at hsub
    rw [hsub]
    congr 1
    rw [ThetaExpansion.convDen_succ, ThetaExpansion.convDenPrev_succ,
      ThetaExpansion.convDen_congr θ hcongr1, ThetaExpansion.convDenPrev_congr θ hcongr1,
      hw₁_self]
    ring
  exact ⟨hshared, ⟨hmem1, hmem2⟩, hdiam⟩

private lemma shift_evalSeq {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {w : ℕ → ℕ} (hw : ∀ i, 1 ≤ i → m ≤ w i) (n : ℕ) :
    (ThetaExpansion.gaussMap θ)^[n] (ThetaExpansion.evalSeq θ w) =
      ThetaExpansion.evalSeq θ (fun j ↦ w (n + j)) := by
  have hy_icc : ThetaExpansion.evalSeq θ w ∈ Set.Icc 0 θ :=
    Set.Ioo_subset_Icc_self (ThetaExpansion.evalSeq_mem_Ioo hθ0 hm0 hθm hw)
  have hy_inf : ThetaExpansion.InfiniteExpansion θ (ThetaExpansion.evalSeq θ w) :=
    ThetaExpansion.infiniteExpansion_evalSeq hθ0 hm0 hθm hw
  have hiter_inf :
      ∀ k : ℕ, ThetaExpansion.InfiniteExpansion θ
        ((ThetaExpansion.gaussMap θ)^[k] (ThetaExpansion.evalSeq θ w)) := by
    intro k
    induction k with
    | zero => simpa using hy_inf
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ThetaExpansion.infiniteExpansion_gaussMap ih
  have hiter_icc : (ThetaExpansion.gaussMap θ)^[n] (ThetaExpansion.evalSeq θ w) ∈ Set.Icc 0 θ :=
    ThetaExpansion.iterate_gaussMap_mem_Icc hθ0 hy_icc n
  have hcongr : ∀ j, 1 ≤ j →
      ThetaExpansion.natDigit θ ((ThetaExpansion.gaussMap θ)^[n] (ThetaExpansion.evalSeq θ w)) j =
        w (n + j) := by
    intro j hj
    rw [← Nat.cast_inj (R := ℕ∞), ThetaExpansion.coe_natDigit_eq_digit (hiter_inf n) hj,
      ← digit_add_eq_digit_iterate θ (ThetaExpansion.evalSeq θ w) n j hj,
      ThetaExpansion.digit_evalSeq hθ0 hm0 hθm hw (by omega)]
  rw [← ThetaExpansion.evalSeq_natDigit_eq hθ0 hm0 hθm hiter_icc (hiter_inf n)]
  exact ThetaExpansion.evalSeq_congr hcongr

private lemma in_q_sqrt_two_gaussMap :
    let θ : ℝ := 1 / Real.sqrt 2
    ∀ x : ℝ, x ∈ Set.Ioc 0 θ →
      (∃ a b c : ℤ, c ≠ 0 ∧ x = ((a : ℝ) + (b : ℝ) * Real.sqrt 2) / (c : ℝ)) →
      ∃ a' b' c' : ℤ, c' ≠ 0 ∧
        ThetaExpansion.gaussMap θ x = ((a' : ℝ) + (b' : ℝ) * Real.sqrt 2) / (c' : ℝ) := by
  intro θ x hx ⟨a, b, c, hc, hx_eq⟩
  rw [ThetaExpansion.gaussMap_of_mem hx, hx_eq]
  set d : ℤ := ⌊1 / (θ * (((a : ℝ) + (b : ℝ) * Real.sqrt 2) / (c : ℝ)))⌋
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hden_ne : (a : ℝ) + (b : ℝ) * Real.sqrt 2 ≠ 0 := by
    intro h0
    have hx0 : x = 0 := by rw [hx_eq, h0, zero_div]
    exact hx.1.ne' hx0
  have hnorm_ne : a ^ 2 - 2 * b ^ 2 ≠ 0 := by
    intro h0
    have h2 : a ^ 2 = (2 : ℤ) * b ^ 2 := by omega
    by_cases hb0 : b = 0
    · have ha0 : a = 0 := by nlinarith
      apply hden_ne
      simp [ha0, hb0]
    · exact not_sq_eq_nat_mul_sq (not_isSquare_of_lt (n := 2) (k := 1) (by decide) (by decide))
        a b hb0 h2
  refine ⟨2 * c * a, -(2 * c * b + d * (a ^ 2 - 2 * b ^ 2)), 2 * (a ^ 2 - 2 * b ^ 2),
    by omega, ?_⟩
  have hc_r : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hnorm_r : (a : ℝ) ^ 2 - 2 * (b : ℝ) ^ 2 ≠ 0 := by exact_mod_cast hnorm_ne
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hsq3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hsq2]
  simp only [θ]
  push_cast
  rw [eq_div_iff (mul_ne_zero two_ne_zero hnorm_r)]
  field_simp
  ring_nf
  simp only [hsq2, hsq3]
  ring

private lemma irrational_tail_two :
    let θ : ℝ := 1 / Real.sqrt 2
    let uStar : ℝ := ThetaExpansion.evalSeq θ (fun _ ↦ 2)
    ∀ a b c : ℤ, c ≠ 0 → uStar ≠ ((a : ℝ) + (b : ℝ) * Real.sqrt 2) / (c : ℝ) := by
  intro θ uStar a b c hc heq
  obtain ⟨hθ0, _, hm0, _, hθm, _⟩ := standing_params_two
  change 0 < θ at hθ0
  change θ ^ 2 = 1 / (2 : ℝ) at hθm
  have hw2 : ∀ i : ℕ, 1 ≤ i → 2 ≤ (fun _ : ℕ ↦ 2) i := fun _ _ ↦ le_rfl
  have huStar_ioo : uStar ∈ Set.Ioo 0 θ :=
    ThetaExpansion.evalSeq_mem_Ioo hθ0 hm0 hθm hw2
  have huStar_inf : ThetaExpansion.InfiniteExpansion θ uStar :=
    ThetaExpansion.infiniteExpansion_evalSeq hθ0 hm0 hθm hw2
  have hmap_eq : ThetaExpansion.gaussMap θ uStar = uStar := by
    have hsh := shift_evalSeq hθ0 hm0 hθm hw2 1
    simpa [uStar] using hsh
  have hrec : uStar = 1 / (2 * θ + uStar) := by
    have hinv := ThetaExpansion.iterate_gaussMap_eq_inv_add hθ0
      (Set.Ioo_subset_Icc_self huStar_ioo) huStar_inf 0
    have hdig1 : ThetaExpansion.natDigit θ uStar 1 = 2 :=
      ThetaExpansion.natDigit_evalSeq hθ0 hm0 hθm hw2 le_rfl
    simpa [hdig1, hmap_eq] using hinv
  have hden_pos : 0 < 2 * θ + uStar := by linarith [huStar_ioo.1]
  have hquad : uStar ^ 2 + 2 * θ * uStar - 1 = 0 := by
    rw [eq_div_iff hden_pos.ne'] at hrec
    linarith
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc_r : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hid : ((a ^ 2 + 2 * b ^ 2 + 2 * c * b - c ^ 2 : ℤ) : ℝ) +
      ((a * (2 * b + c) : ℤ) : ℝ) * Real.sqrt 2 = 0 := by
    have h2θ : 2 * θ = Real.sqrt 2 := by
      simp only [θ]
      field_simp
      nlinarith
    rw [heq, h2θ] at hquad
    have hmul2 : ((a : ℝ) + (b : ℝ) * Real.sqrt 2) ^ 2 +
        Real.sqrt 2 * ((a : ℝ) + (b : ℝ) * Real.sqrt 2) * (c : ℝ) - (c : ℝ) ^ 2 = 0 := by
      field_simp at hquad
      linarith
    calc ((a ^ 2 + 2 * b ^ 2 + 2 * c * b - c ^ 2 : ℤ) : ℝ) +
          ((a * (2 * b + c) : ℤ) : ℝ) * Real.sqrt 2
        = ((a : ℝ) + (b : ℝ) * Real.sqrt 2) ^ 2 +
            Real.sqrt 2 * ((a : ℝ) + (b : ℝ) * Real.sqrt 2) * (c : ℝ) - (c : ℝ) ^ 2 := by
          push_cast
          ring_nf
          rw [hsq2]
      _ = 0 := hmul2
  have hcoeff2 : a * (2 * b + c) = 0 := by
    by_contra hne
    have hne_r : ((a * (2 * b + c) : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hne
    let qRat : ℚ := -(a ^ 2 + 2 * b ^ 2 + 2 * c * b - c ^ 2 : ℤ) / (a * (2 * b + c) : ℤ)
    have hrat : (qRat : ℝ) = Real.sqrt 2 := by
      simp only [qRat, Rat.cast_div, Rat.cast_neg, Rat.cast_intCast]
      rw [div_eq_iff hne_r]
      linarith
    exact irrational_sqrt_two ⟨qRat, hrat⟩
  have hcoeff1 : a ^ 2 + 2 * b ^ 2 + 2 * c * b - c ^ 2 = 0 := by
    rw [hcoeff2, Int.cast_zero, zero_mul, add_zero] at hid
    exact_mod_cast hid
  rcases mul_eq_zero.mp hcoeff2 with rfl | hbc
  · exact not_sq_eq_nat_mul_sq (not_isSquare_of_lt (n := 3) (k := 1) (by decide) (by decide))
      (2 * b + c) c hc (by push_cast; linear_combination 2 * hcoeff1)
  · have hc_eq : c = -2 * b := by omega
    have hb_ne : b ≠ 0 := by
      intro hb0
      apply hc
      omega
    exact not_sq_eq_nat_mul_sq (not_isSquare_of_lt (n := 6) (k := 2) (by decide) (by decide))
      a b hb_ne (by rw [hc_eq] at hcoeff1; push_cast; linear_combination hcoeff1)

private lemma irrational_of_tail_two (w : ℕ → ℕ) (hw : ∀ i, 1 ≤ i → 2 ≤ w i) (N : ℕ)
    (htail : ∀ j, 1 ≤ j → w (N + j) = 2) :
    let θ : ℝ := 1 / Real.sqrt 2
    Irrational (ThetaExpansion.evalSeq θ w) := by
  intro θ
  obtain ⟨hθ0, _, hm0, _, hθm, _⟩ := standing_params_two
  change 0 < θ at hθ0
  change θ ^ 2 = 1 / (2 : ℝ) at hθm
  set y := ThetaExpansion.evalSeq θ w
  have hy_icc : y ∈ Set.Icc 0 θ :=
    Set.Ioo_subset_Icc_self (ThetaExpansion.evalSeq_mem_Ioo hθ0 hm0 hθm hw)
  have hy_inf : ThetaExpansion.InfiniteExpansion θ y :=
    ThetaExpansion.infiniteExpansion_evalSeq hθ0 hm0 hθm hw
  rintro ⟨qRat, hy_eq⟩
  have hy_rat : ((qRat.num : ℝ) / (qRat.den : ℝ)) = y := by
    rwa [Rat.cast_def] at hy_eq
  have hiter_in : ∀ n : ℕ, ∃ a b c : ℤ, c ≠ 0 ∧
      (ThetaExpansion.gaussMap θ)^[n] y = ((a : ℝ) + (b : ℝ) * Real.sqrt 2) / (c : ℝ) := by
    intro n
    induction n with
    | zero =>
      refine ⟨qRat.num, 0, qRat.den, Int.natCast_ne_zero.mpr qRat.den_nz, ?_⟩
      simpa using hy_rat.symm
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hn_icc := ThetaExpansion.iterate_gaussMap_mem_Icc hθ0 hy_icc n
      have hn_ne : (ThetaExpansion.gaussMap θ)^[n] y ≠ 0 :=
        (ThetaExpansion.infiniteExpansion_iff_iterate_ne_zero θ y).mp hy_inf n
      exact in_q_sqrt_two_gaussMap _ ⟨lt_of_le_of_ne hn_icc.1 (Ne.symm hn_ne), hn_icc.2⟩ ih
  obtain ⟨a, b, c, hc, hN⟩ := hiter_in N
  have hshift : (ThetaExpansion.gaussMap θ)^[N] y = ThetaExpansion.evalSeq θ (fun _ ↦ 2) := by
    rw [shift_evalSeq hθ0 hm0 hθm hw N]
    exact ThetaExpansion.evalSeq_congr htail
  exact irrational_tail_two a b c hc (hshift.symm.trans hN)

/-- Explicit counterexample showing that adjacent subcylinders are not separated by $\Delta_d$:
for $m = 2$, $\theta = 1/\sqrt{2}$, $n = 2$, prefix $(2, 2)$, and adjacent digits
$d_1 = 2 < 3 = d_2$, the irrational points
$y_1 = [2, 2, 2, 2, 1000, 2, 2, \dots]_\theta \in I_3(2, 2, 2)$ and
$y_2 = [2, 2, 3, 1000, 2, 2, \dots]_\theta \in I_3(2, 2, 3)$ lie near the common boundary point
$\psi_3(\theta; w_1; \theta) = \psi_3(\theta; w_2; 0) = 4/(11\theta)$ of the two adjacent
subcylinders, so $\ell_3(y_1) = 2 < 3 = \ell_3(y_2)$ while
$|y_1 - y_2| < \Delta_2 / 100 < (\theta Q_2^2 (d_1 + 1)(d_1 + 2))^{-1}$. -/
theorem erratum_adjacent_subcylinder_gap :
    let m : ℕ := 2
    let θ : ℝ := 1 / Real.sqrt 2
    let n : ℕ := 2
    let d₁ : ℕ := 2
    let d₂ : ℕ := 3
    let w₁ : ℕ → ℕ := fun i ↦
      if i = 1 then 2 else if i = 2 then 2 else if i = 3 then 2
      else if i = 4 then 2 else if i = 5 then 1000 else 2
    let w₂ : ℕ → ℕ := fun i ↦
      if i = 1 then 2 else if i = 2 then 2 else if i = 3 then 3
      else if i = 4 then 1000 else 2
    let y₁ : ℝ := ThetaExpansion.evalSeq θ w₁
    let y₂ : ℝ := ThetaExpansion.evalSeq θ w₂
    let P := ThetaExpansion.convNum θ w₁ n
    let P₁ := ThetaExpansion.convNumPrev θ w₁ n
    let Q := ThetaExpansion.convDen θ w₁ n
    let Q₁ := ThetaExpansion.convDenPrev θ w₁ n
    let Δ₂ := (P * (d₁ : ℝ) * θ + P₁) / (Q * (d₁ : ℝ) * θ + Q₁) -
      (P * ((d₁ : ℝ) + 1) * θ + P₁) / (Q * ((d₁ : ℝ) + 1) * θ + Q₁)
    0 < θ ∧ θ < 1 ∧ 0 < m ∧ ¬ IsSquare m ∧ θ ^ 2 = 1 / (m : ℝ) ∧ Irrational θ ∧
      d₁ < d₂ ∧
      y₁ ∈ ThetaExpansion.cylinder θ 3 w₁ ∧
      y₂ ∈ ThetaExpansion.cylinder θ 3 w₂ ∧
      ThetaExpansion.natDigit θ y₁ 3 = d₁ ∧
      ThetaExpansion.natDigit θ y₂ 3 = d₂ ∧
      Δ₂ = θ / ((Q * (d₁ : ℝ) * θ + Q₁) * (Q * ((d₁ : ℝ) + 1) * θ + Q₁)) ∧
      |y₁ - y₂| < Δ₂ / 100 ∧
      |y₁ - y₂| < 1 / (θ * Q ^ 2 * ((d₁ : ℝ) + 1) * ((d₁ : ℝ) + 2)) := by
  intro m θ n d₁ d₂ w₁ w₂ y₁ y₂ P P₁ Q Q₁ Δ₂
  obtain ⟨hθ0, hθ1, hm0, hm_nsq, hθm, hirr_θ⟩ := standing_params_two
  change 0 < θ at hθ0
  change θ < 1 at hθ1
  change θ ^ 2 = 1 / (m : ℝ) at hθm
  have hw₁_ge2 : ∀ i, 1 ≤ i → 2 ≤ w₁ i := by
    intro i _
    dsimp only [w₁]
    split_ifs <;> omega
  have hw₂_ge2 : ∀ i, 1 ≤ i → 2 ≤ w₂ i := by
    intro i _
    dsimp only [w₂]
    split_ifs <;> omega
  have hw₂_congr : ∀ i, 1 ≤ i → i ≤ 2 → w₂ i = w₁ i := by
    intro i hi1 hi2
    dsimp only [w₁, w₂]
    split_ifs <;> first | rfl | omega
  have hy₁_irr : Irrational y₁ :=
    irrational_of_tail_two w₁ hw₁_ge2 5 (fun j hj ↦ by dsimp only [w₁]; split_ifs <;> omega)
  have hy₂_irr : Irrational y₂ :=
    irrational_of_tail_two w₂ hw₂_ge2 4 (fun j hj ↦ by dsimp only [w₂]; split_ifs <;> omega)
  have hy₁_ioo : y₁ ∈ Set.Ioo 0 θ := ThetaExpansion.evalSeq_mem_Ioo hθ0 hm0 hθm hw₁_ge2
  have hy₂_ioo : y₂ ∈ Set.Ioo 0 θ := ThetaExpansion.evalSeq_mem_Ioo hθ0 hm0 hθm hw₂_ge2
  have hy₁_cyl : y₁ ∈ ThetaExpansion.cylinder θ 3 w₁ := by
    rw [ThetaExpansion.mem_cylinder_iff]
    exact ⟨hy₁_ioo.1.le, hy₁_ioo.2.le, hy₁_irr,
      fun i hi _ ↦ ThetaExpansion.digit_evalSeq hθ0 hm0 hθm hw₁_ge2 hi⟩
  have hy₂_cyl : y₂ ∈ ThetaExpansion.cylinder θ 3 w₂ := by
    rw [ThetaExpansion.mem_cylinder_iff]
    exact ⟨hy₂_ioo.1.le, hy₂_ioo.2.le, hy₂_irr,
      fun i hi _ ↦ ThetaExpansion.digit_evalSeq hθ0 hm0 hθm hw₂_ge2 hi⟩
  have hdig_y₁ : ThetaExpansion.natDigit θ y₁ 3 = d₁ :=
    ThetaExpansion.natDigit_evalSeq hθ0 hm0 hθm hw₁_ge2 (by omega)
  have hdig_y₂ : ThetaExpansion.natDigit θ y₂ 3 = d₂ :=
    ThetaExpansion.natDigit_evalSeq hθ0 hm0 hθm hw₂_ge2 (by omega)
  have hP_val : P = 2 * θ := by
    dsimp only [P, n]
    rw [ThetaExpansion.convNum_succ, ThetaExpansion.convNum_one,
      ThetaExpansion.convNumPrev_succ, ThetaExpansion.convNum_zero]
    simp [w₁]
  have hP₁_val : P₁ = 1 := by
    dsimp only [P₁, n]
    rw [ThetaExpansion.convNumPrev_succ, ThetaExpansion.convNum_one]
  have hQ_val : Q = 3 := by
    dsimp only [Q, n]
    rw [ThetaExpansion.convDen_succ, ThetaExpansion.convDen_one,
      ThetaExpansion.convDenPrev_succ, ThetaExpansion.convDen_zero]
    simp only [w₁, ↓reduceIte, Nat.cast_ofNat]
    calc (2 : ℝ) * θ * (2 * θ) + 1 = 4 * θ ^ 2 + 1 := by ring
      _ = 4 * ((1 : ℝ) / 2) + 1 := by rw [hθm]; norm_num [m]
      _ = 3 := by ring
  have hQ₁_val : Q₁ = 2 * θ := by
    dsimp only [Q₁, n]
    rw [ThetaExpansion.convDenPrev_succ, ThetaExpansion.convDen_one]
    simp [w₁]
  have hΔ₂_eq : Δ₂ = θ / ((Q * (d₁ : ℝ) * θ + Q₁) * (Q * ((d₁ : ℝ) + 1) * θ + Q₁)) := by
    simp only [Δ₂, hP_val, hP₁_val, hQ_val, hQ₁_val, d₁, Nat.cast_ofNat]
    have hd1 : (3 : ℝ) * 2 * θ + 2 * θ ≠ 0 := by positivity
    have hd2 : (3 : ℝ) * (2 + 1) * θ + 2 * θ ≠ 0 := by positivity
    rw [div_sub_div _ _ hd1 hd2]
    congr 1
    calc (2 * θ * 2 * θ + 1) * (3 * (2 + 1) * θ + 2 * θ) -
          (3 * 2 * θ + 2 * θ) * (2 * θ * (2 + 1) * θ + 1)
        = (4 * θ ^ 2 + 1) * (11 * θ) - (8 * θ) * (6 * θ ^ 2 + 1) := by ring
      _ = (4 * ((1 : ℝ) / 2) + 1) * (11 * θ) -
            (8 * θ) * (6 * ((1 : ℝ) / 2) + 1) := by rw [hθm]; norm_num [m]
      _ = θ := by ring
  have hΔ₂_val : Δ₂ = θ / 44 := by
    rw [hΔ₂_eq, hQ_val, hQ₁_val]
    simp only [d₁, Nat.cast_ofNat]
    calc θ / ((3 * 2 * θ + 2 * θ) * (3 * (2 + 1) * θ + 2 * θ))
        = θ / (88 * θ ^ 2) := by ring
      _ = θ / (88 * ((1 : ℝ) / 2)) := by rw [hθm]; norm_num [m]
      _ = θ / 44 := by ring
  have hbound_val : 1 / (θ * Q ^ 2 * ((d₁ : ℝ) + 1) * ((d₁ : ℝ) + 2)) = θ / 54 := by
    rw [hQ_val]
    simp only [d₁, Nat.cast_ofNat]
    have hθ_ne : θ ≠ 0 := hθ0.ne'
    calc 1 / (θ * 3 ^ 2 * (2 + 1) * (2 + 2))
        = 1 / (108 * θ) := by ring
      _ = (2 * θ ^ 2) / (108 * θ) := by rw [hθm]; ring
      _ = θ / 54 := by field_simp; ring
  have hQ3_w₁ : ThetaExpansion.convDen θ w₁ 3 = 8 * θ := by
    rw [ThetaExpansion.convDen_succ]
    change (w₁ 3 : ℝ) * θ * Q + Q₁ = 8 * θ
    have hw₁3 : w₁ 3 = 2 := by decide
    rw [hw₁3, hQ_val, hQ₁_val]
    push_cast
    ring
  have hQ2_w₁ : ThetaExpansion.convDenPrev θ w₁ 3 = 3 := by
    rw [ThetaExpansion.convDenPrev_succ]
    exact hQ_val
  have hQ3_w₂ : ThetaExpansion.convDen θ w₂ 3 = 11 * θ := by
    rw [ThetaExpansion.convDen_succ, ThetaExpansion.convDen_congr θ hw₂_congr,
      ThetaExpansion.convDenPrev_congr θ hw₂_congr]
    change (w₂ 3 : ℝ) * θ * Q + Q₁ = 11 * θ
    have hw₂3 : w₂ 3 = 3 := by decide
    rw [hw₂3, hQ_val, hQ₁_val]
    push_cast
    ring
  have hQ2_w₂ : ThetaExpansion.convDenPrev θ w₂ 3 = 3 := by
    rw [ThetaExpansion.convDenPrev_succ, ThetaExpansion.convDen_congr θ hw₂_congr]
    exact hQ_val
  let zStar := ThetaExpansion.mobiusEval θ w₁ 3 θ
  have hzStar_eq : ThetaExpansion.mobiusEval θ w₂ 3 0 = zStar := by
    have hw₁3 : w₁ 3 = 2 := by decide
    have hw₂3 : w₂ 3 = 3 := by decide
    have h1 : 0 < (w₂ 3 : ℝ) * θ + 0 := by rw [hw₂3]; positivity
    have h2 : 0 < (w₁ 3 : ℝ) * θ + θ := by rw [hw₁3]; positivity
    dsimp only [zStar]
    rw [ThetaExpansion.mobiusEval_succ θ w₂ 2 h1, ThetaExpansion.mobiusEval_succ θ w₁ 2 h2,
      ThetaExpansion.mobiusEval_congr θ _ hw₂_congr]
    congr 1
    rw [hw₁3, hw₂3]
    push_cast
    ring
  have hy₁_cyl5 : y₁ ∈ ThetaExpansion.fullCylinder θ 5 w₁ :=
    ThetaExpansion.evalSeq_mem_fullCylinder hθ0 hm0 hθm hw₁_ge2 5
  obtain ⟨v₁, hv₁, hv₁_eq⟩ :=
    (ThetaExpansion.mem_fullCylinder_iff_exists_mobiusEval hθ0 hm0 hθm (by omega : 1 ≤ 5)
      (fun i hi _ ↦ hw₁_ge2 i hi) (Or.inr (by decide)) y₁).mp hy₁_cyl5
  have hw₁4 : (w₁ 4 : ℝ) = 2 := by norm_num [show w₁ 4 = 2 by decide]
  have hw₁5 : (w₁ 5 : ℝ) = 1000 := by norm_num [show w₁ 5 = 1000 by decide]
  have hv₁_den : 0 < (w₁ 5 : ℝ) * θ + v₁ := by
    rw [hw₁5]
    linarith [hv₁.1, hθ0]
  have hu₁_den : 0 < (w₁ 4 : ℝ) * θ + 1 / ((w₁ 5 : ℝ) * θ + v₁) := by
    have hpos : 0 < 1 / ((w₁ 5 : ℝ) * θ + v₁) := one_div_pos.mpr hv₁_den
    rw [hw₁4]
    linarith [hθ0]
  set u₁ : ℝ := 1 / ((w₁ 4 : ℝ) * θ + 1 / ((w₁ 5 : ℝ) * θ + v₁))
  have hy₁_mob3 : y₁ = ThetaExpansion.mobiusEval θ w₁ 3 u₁ := by
    rw [hv₁_eq, ThetaExpansion.mobiusEval_succ θ w₁ 4 hv₁_den,
      ThetaExpansion.mobiusEval_succ θ w₁ 3 hu₁_den]
  have hu₁_nn : 0 ≤ u₁ := one_div_nonneg.mpr hu₁_den.le
  have hu₁_diff : |u₁ - θ| ≤ θ / 1001 := by
    have hθ_ne : θ ≠ 0 := hθ0.ne'
    have hv₁_le : 1 / ((w₁ 5 : ℝ) * θ + v₁) ≤ θ / 500 := by
      rw [hw₁5]
      calc 1 / (1000 * θ + v₁) ≤ 1 / (1000 * θ) :=
            one_div_le_one_div_of_le (by positivity) (by linarith [hv₁.1])
        _ = (2 * θ ^ 2) / (1000 * θ) := by rw [hθm]; ring
        _ = θ / 500 := by field_simp; ring
    have hden_le : (w₁ 4 : ℝ) * θ + 1 / ((w₁ 5 : ℝ) * θ + v₁) ≤ 1001 / (1000 * θ) := by
      rw [hw₁4]
      calc 2 * θ + 1 / ((w₁ 5 : ℝ) * θ + v₁)
          ≤ 2 * θ + θ / 500 := by linarith
        _ = (2000 * θ ^ 2 + 2 * θ ^ 2) / (1000 * θ) := by field_simp; ring
        _ = 1001 / (1000 * θ) := by rw [hθm]; field_simp; ring
    have hu₁_ge : (1000 / 1001 : ℝ) * θ ≤ u₁ := by
      calc (1000 / 1001 : ℝ) * θ = 1 / (1001 / (1000 * θ)) := by field_simp
        _ ≤ 1 / ((w₁ 4 : ℝ) * θ + 1 / ((w₁ 5 : ℝ) * θ + v₁)) :=
            one_div_le_one_div_of_le hu₁_den hden_le
    have hu₁_lt : u₁ < θ := by
      rw [show u₁ = 1 / ((w₁ 4 : ℝ) * θ + 1 / ((w₁ 5 : ℝ) * θ + v₁)) from rfl,
        div_lt_iff₀ hu₁_den, hw₁4]
      have hpos : 0 < 1 / ((w₁ 5 : ℝ) * θ + v₁) := one_div_pos.mpr hv₁_den
      have hsq : 2 * θ ^ 2 = 1 := by rw [hθm]; ring
      nlinarith
    rw [abs_of_neg (sub_neg.mpr hu₁_lt)]
    linarith
  have hdist₁ : |y₁ - zStar| ≤ θ / 44044 := by
    rw [hy₁_mob3, ThetaExpansion.abs_mobiusEval_sub hθ0
      (fun i hi _ ↦ le_trans (by decide) (hw₁_ge2 i hi)) hu₁_nn hθ0.le,
      hQ3_w₁, hQ2_w₁]
    have hden_ge : 44 ≤ (8 * θ + u₁ * 3) * (8 * θ + θ * 3) := by
      have h1 : 8 * θ ≤ 8 * θ + u₁ * 3 := by linarith
      have h2 : 0 < 8 * θ + θ * 3 := by positivity
      calc (44 : ℝ) = 88 * ((1 : ℝ) / 2) := by norm_num
        _ = 88 * θ ^ 2 := by rw [hθm]; norm_num [m]
        _ = (8 * θ) * (8 * θ + θ * 3) := by ring
        _ ≤ (8 * θ + u₁ * 3) * (8 * θ + θ * 3) := mul_le_mul_of_nonneg_right h1 h2.le
    calc |u₁ - θ| / ((8 * θ + u₁ * 3) * (8 * θ + θ * 3))
        ≤ (θ / 1001) / 44 := div_le_div₀ (by positivity) hu₁_diff (by norm_num) hden_ge
      _ = θ / 44044 := by ring
  have hy₂_cyl4 : y₂ ∈ ThetaExpansion.fullCylinder θ 4 w₂ :=
    ThetaExpansion.evalSeq_mem_fullCylinder hθ0 hm0 hθm hw₂_ge2 4
  obtain ⟨v₂, hv₂, hv₂_eq⟩ :=
    (ThetaExpansion.mem_fullCylinder_iff_exists_mobiusEval hθ0 hm0 hθm (by omega : 1 ≤ 4)
      (fun i hi _ ↦ hw₂_ge2 i hi) (Or.inr (by decide)) y₂).mp hy₂_cyl4
  have hw₂4 : (w₂ 4 : ℝ) = 1000 := by norm_num [show w₂ 4 = 1000 by decide]
  have hv₂_den : 0 < (w₂ 4 : ℝ) * θ + v₂ := by
    rw [hw₂4]
    linarith [hv₂.1, hθ0]
  set u₂ : ℝ := 1 / ((w₂ 4 : ℝ) * θ + v₂)
  have hy₂_mob3 : y₂ = ThetaExpansion.mobiusEval θ w₂ 3 u₂ := by
    rw [hv₂_eq, ThetaExpansion.mobiusEval_succ θ w₂ 3 hv₂_den]
  have hu₂_nn : 0 ≤ u₂ := one_div_nonneg.mpr hv₂_den.le
  have hu₂_le : u₂ ≤ θ / 500 := by
    have hθ_ne : θ ≠ 0 := hθ0.ne'
    rw [show u₂ = 1 / ((w₂ 4 : ℝ) * θ + v₂) from rfl, hw₂4]
    calc 1 / (1000 * θ + v₂) ≤ 1 / (1000 * θ) :=
          one_div_le_one_div_of_le (by positivity) (by linarith [hv₂.1])
      _ = (2 * θ ^ 2) / (1000 * θ) := by rw [hθm]; ring
      _ = θ / 500 := by field_simp; ring
  have hdist₂ : |y₂ - zStar| ≤ θ / 30000 := by
    rw [hy₂_mob3, ← hzStar_eq, ThetaExpansion.abs_mobiusEval_sub hθ0
      (fun i hi _ ↦ le_trans (by decide) (hw₂_ge2 i hi)) hu₂_nn le_rfl,
      hQ3_w₂, hQ2_w₂, sub_zero, zero_mul, add_zero, abs_of_nonneg hu₂_nn]
    have hden_ge : 60 ≤ (11 * θ + u₂ * 3) * (11 * θ) := by
      have h1 : 11 * θ ≤ 11 * θ + u₂ * 3 := by linarith
      have h2 : 0 < 11 * θ := by positivity
      have h3 : (60 : ℝ) ≤ 121 * θ ^ 2 := by
        rw [hθm]
        norm_num
      calc (60 : ℝ) ≤ 121 * θ ^ 2 := h3
        _ = (11 * θ) * (11 * θ) := by ring
        _ ≤ (11 * θ + u₂ * 3) * (11 * θ) := mul_le_mul_of_nonneg_right h1 h2.le
    calc u₂ / ((11 * θ + u₂ * 3) * (11 * θ))
        ≤ (θ / 500) / 60 := div_le_div₀ (by positivity) hu₂_le (by norm_num) hden_ge
      _ = θ / 30000 := by ring
  have hdist_total : |y₁ - y₂| ≤ θ / 44044 + θ / 30000 := by
    calc |y₁ - y₂| = |(y₁ - zStar) - (y₂ - zStar)| := by ring_nf
      _ ≤ |y₁ - zStar| + |y₂ - zStar| := abs_sub _ _
      _ ≤ θ / 44044 + θ / 30000 := add_le_add hdist₁ hdist₂
  have hlt_Δ : |y₁ - y₂| < Δ₂ / 100 := by
    rw [hΔ₂_val]
    linarith
  have hlt_bound : |y₁ - y₂| < 1 / (θ * Q ^ 2 * ((d₁ : ℝ) + 1) * ((d₁ : ℝ) + 2)) := by
    rw [hbound_val]
    linarith
  exact ⟨hθ0, hθ1, hm0, hm_nsq, hθm, hirr_θ, by decide, hy₁_cyl, hy₂_cyl, hdig_y₁, hdig_y₂,
    hΔ₂_eq, hlt_Δ, hlt_bound⟩

private lemma not_countable_nat_to_bool : ¬ Countable (ℕ → Bool) := by
  intro _
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  let diag : ℕ → Bool := fun n ↦ !(f n n)
  obtain ⟨n, hn⟩ := hf diag
  have hdiag : f n n = diag n := congrFun hn n
  dsimp only [diag] at hdiag
  cases h : f n n <;> simp [h] at hdiag

private lemma sparseSeq_add_four_le_succ {k : ℕ} (hk : 16 ≤ k) :
    sparseSeq k + 4 ≤ sparseSeq (k + 1) := by
  have hk1 : 1 ≤ k := by omega
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk1_nn : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg (k + 1)
  set a : ℝ := (k : ℝ) ^ ((1 : ℝ) / 4)
  set b : ℝ := ((k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)
  have ha2 : 2 ≤ a := by
    have h16 : (16 : ℝ) ≤ k := Nat.cast_le.mpr hk
    calc (2 : ℝ) = (16 : ℝ) ^ ((1 : ℝ) / 4) := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (k : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num) h16 (by norm_num)
  have hab : a ≤ b :=
    Real.rpow_le_rpow hk_nn (by exact_mod_cast (by omega : k ≤ k + 1)) (by norm_num)
  have ha4 : a ^ 4 = k := by rw [← Real.rpow_natCast, ← Real.rpow_mul hk_nn]; norm_num
  have hb4 : b ^ 4 = ((k + 1 : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk1_nn]; norm_num
  have hb_le_2a : b ≤ 2 * a := (pow_le_pow_iff_left₀ (by positivity) (by positivity)
    (by decide : 4 ≠ 0)).mp (by
      rw [hb4, show (2 * a) ^ 4 = 16 * a ^ 4 by ring, ha4]
      exact_mod_cast (by omega : k + 1 ≤ 16 * k))
  have hba_sub : 1 / (15 * a ^ 3) ≤ b - a := by
    have hid : (b - a) * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) = 1 := by
      calc (b - a) * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) = b ^ 4 - a ^ 4 := by ring
        _ = ((k + 1 : ℕ) : ℝ) - (k : ℝ) := by rw [hb4, ha4]
        _ = 1 := by push_cast; ring
    have hsum_le : b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3 ≤ 15 * a ^ 3 := by
      have h1 : b ^ 3 ≤ (2 * a) ^ 3 := pow_le_pow_left₀ (by positivity) hb_le_2a 3
      have h2 : b ^ 2 * a ≤ (2 * a) ^ 2 * a := by gcongr
      have h3 : b * a ^ 2 ≤ (2 * a) * a ^ 2 := by gcongr
      linarith [show (2 * a) ^ 3 = 8 * a ^ 3 by ring,
        show (2 * a) ^ 2 * a = 4 * a ^ 3 by ring, show (2 * a) * a ^ 2 = 2 * a ^ 3 by ring]
    rw [div_le_iff₀ (by positivity)]
    exact hid.symm.trans_le (mul_le_mul_of_nonneg_left hsum_le (sub_nonneg.mpr hab))
  have hdiff_ge : 1 / (5 * a) ≤ b ^ 3 - a ^ 3 := by
    have hid : b ^ 3 - a ^ 3 = (b - a) * (b ^ 2 + b * a + a ^ 2) := by ring
    have hquad : 3 * a ^ 2 ≤ b ^ 2 + b * a + a ^ 2 := by nlinarith
    have ha_ne : a ≠ 0 := by positivity
    calc 1 / (5 * a) = (1 / (15 * a ^ 3)) * (3 * a ^ 2) := by field_simp; ring
      _ ≤ (b - a) * (b ^ 2 + b * a + a ^ 2) :=
          mul_le_mul hba_sub hquad (by positivity) (sub_nonneg.mpr hab)
      _ = b ^ 3 - a ^ 3 := hid.symm
  set u : ℝ := (k : ℝ) ^ ((3 : ℝ) / 4)
  set v : ℝ := ((k + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4)
  have hu_eq : u = a ^ 3 := by
    dsimp only [u, a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk_nn]
    norm_num
  have hv_eq : v = b ^ 3 := by
    dsimp only [v, b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk1_nn]
    norm_num
  have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ a ^ 3) 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_ofNat] at hsum
  norm_num [Nat.factorial] at hsum
  have hexp_ge : 25 * a ≤ Real.exp u := by
    rw [hu_eq]
    have hpow2 : (a ^ 3) ^ 2 = a ^ 6 := by ring
    have hpow3 : (a ^ 3) ^ 3 = a ^ 9 := by ring
    rw [hpow2, hpow3] at hsum
    have h1 : 4 ≤ a ^ 2 := by nlinarith
    have h2 : 16 ≤ a ^ 4 := by nlinarith
    have h3 : 256 ≤ a ^ 8 := by nlinarith
    have h4 : 256 * a ≤ a ^ 9 := by nlinarith
    have h5 : 0 ≤ a ^ 3 := by positivity
    have h6 : 0 ≤ a ^ 6 := by positivity
    linarith
  have huv_prod : (5 : ℝ) ≤ Real.exp u * (v - u) := by
    have ha_ne : a ≠ 0 := by positivity
    have h5_eq : (5 : ℝ) = (25 * a) * (1 / (5 * a)) := by field_simp; ring
    have hv_sub : b ^ 3 - a ^ 3 = v - u := by rw [hv_eq, hu_eq]
    rw [h5_eq]
    exact mul_le_mul hexp_ge (hv_sub ▸ hdiff_ge) (by positivity) (by positivity)
  have hexp_diff : 5 ≤ Real.exp v - Real.exp u :=
    huv_prod.trans ((mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp (v - u)] : v - u ≤ Real.exp (v - u) - 1)
      (Real.exp_pos u).le).trans_eq (by rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]))
  rw [sparseSeq_def, sparseSeq_def]
  refine Nat.le_floor ?_
  rw [Nat.cast_add, Nat.cast_ofNat]
  linarith [Nat.floor_le (Real.exp_pos u).le]

private lemma exists_irrational_tail_extension {θ : ℝ} (hθ0 : 0 < θ) {m M N₀ : ℕ}
    (hm0 : 0 < m) (hm3M : m + 1 ≤ M) (hθm : θ ^ 2 = 1 / (m : ℝ))
    (hN₀ : 2 ≤ N₀) {α : ℝ} (hA : ∀ k, N₀ ≤ k → CondA m M α k)
    (a₀ : ℕ → ℕ) (ha₀ : ∀ j, 1 ≤ j → m ≤ a₀ j ∧ a₀ j ≤ M) (R : ℕ) :
    ∃ x ∈ ThetaExpansion.unrestrictedBoundedDigitsSet θ m M,
      (∀ j, 1 ≤ j → j ≤ R → ThetaExpansion.natDigit θ x j = a₀ j) ∧
      Irrational (insertionMap θ N₀ α x) := by
  let seqOf : (ℕ → Bool) → (ℕ → ℕ) := fun b j ↦
    if j ≤ R then a₀ j else if b (j - R - 1) then m else m + 1
  have hseq_bounds : ∀ b j, 1 ≤ j → m ≤ seqOf b j ∧ seqOf b j ≤ M := by
    intro b j hj
    dsimp only [seqOf]
    split_ifs with h1 h2
    · exact ha₀ j hj
    · exact ⟨le_rfl, by omega⟩
    · exact ⟨by omega, hm3M⟩
  let xOf : (ℕ → Bool) → ℝ := fun b ↦ ThetaExpansion.evalSeq θ (seqOf b)
  have hxOf_mem : ∀ b, xOf b ∈ ThetaExpansion.unrestrictedBoundedDigitsSet θ m M := by
    intro b
    have hge : ∀ j, 1 ≤ j → m ≤ seqOf b j := fun j hj ↦ (hseq_bounds b j hj).1
    have hioo := ThetaExpansion.evalSeq_mem_Ioo hθ0 hm0 hθm hge
    rw [ThetaExpansion.mem_unrestrictedBoundedDigitsSet_iff]
    refine ⟨hioo.1.le, hioo.2.le, fun j hj ↦ ?_⟩
    rw [ThetaExpansion.digit_evalSeq hθ0 hm0 hθm hge hj]
    exact_mod_cast hseq_bounds b j hj
  have hxOf_dig : ∀ b j, 1 ≤ j → ThetaExpansion.natDigit θ (xOf b) j = seqOf b j := by
    intro b j hj
    exact ThetaExpansion.natDigit_evalSeq hθ0 hm0 hθm (fun r hr ↦ (hseq_bounds b r hr).1) hj
  have hseqOf_tail : ∀ b t, seqOf b (R + t + 1) = if b t then m else m + 1 := by
    intro b t
    have hnot : ¬ R + t + 1 ≤ R := by omega
    have hsub : R + t + 1 - R - 1 = t := by omega
    dsimp only [seqOf]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, hsub]
  have hxOf_inj : Function.Injective xOf := by
    intro b₁ b₂ heq
    funext t
    have hdig := congrArg (fun z ↦ ThetaExpansion.natDigit θ z (R + t + 1)) heq
    rw [hxOf_dig b₁ _ (by omega), hxOf_dig b₂ _ (by omega),
      hseqOf_tail b₁ t, hseqOf_tail b₂ t] at hdig
    cases hb₁ : b₁ t <;> cases hb₂ : b₂ t
    · rfl
    · rw [hb₁, hb₂] at hdig; simp at hdig
    · rw [hb₁, hb₂] at hdig; simp at hdig
    · rfl
  let F : (ℕ → Bool) → ℝ := fun b ↦ insertionMap θ N₀ α (xOf b)
  have hF_inj : Function.Injective F := by
    intro b₁ b₂ hF
    have hseed := congrArg (seedMap θ N₀) hF
    rw [seedMap_insertionMap hθ0 hm0 hθm hN₀ hA (hxOf_mem b₁),
      seedMap_insertionMap hθ0 hm0 hθm hN₀ hA (hxOf_mem b₂)] at hseed
    exact hxOf_inj hseed
  by_contra h_all_rat
  push Not at h_all_rat
  have h_sub : Set.range F ⊆ Set.range ((↑) : ℚ → ℝ) := by
    rintro _ ⟨b, rfl⟩
    have hnot_irr : ¬ Irrational (F b) :=
      h_all_rat (xOf b) (hxOf_mem b) fun j hj1 hjR ↦ by
        rw [hxOf_dig b j hj1]; dsimp only [seqOf]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hjR h]
    simpa [Irrational] using hnot_irr
  have hcnt_range : (Set.range F).Countable := (Set.countable_range _).mono h_sub
  have hcnt_univ : (Set.univ : Set (ℕ → Bool)).Countable := by
    have hpre : F ⁻¹' Set.range F = Set.univ := Set.eq_univ_of_forall fun b ↦ ⟨b, rfl⟩
    rw [← hpre]
    exact hcnt_range.preimage hF_inj
  exact not_countable_nat_to_bool (Set.countable_univ_iff.mp hcnt_univ)

/-- Strengthened counterexample to Step 1 of Lemma 3.9 satisfying
all standing and local hypotheses of Definition 3.8 and Lemma 3.9 simultaneously: for $m = 2$,
$\theta = 1/\sqrt{2}$, $M = 10000 > 2m + 1$, and $\alpha = 1 > 0$, there exist $N_0 \ge 16$
satisfying `CondA`, `CondB`, and `CondC` for all $k \ge N_0$, cylinder order $L = n_{N_0}$, an
admissible prefix $a \in D_L$, and distinct points
$y_1, y_2 \in F(a_1, \dots, a_L) = \mathrm{cylinderPiece}\,\theta\,m\,M\,N_0\,L\,\alpha\,a$ whose
first differing $\theta$-digit occurs at $\bar{n} + 1 = L + 1$ with adjacent digits
$d_1 = \ell_{L+1}(y_1) = 2 < 3 = \ell_{L+1}(y_2) = d_2$, yet
$|y_1 - y_2| < \Delta_{d_1} / 100 < (\theta Q_L^2(y_2) (d_1 + 1)(d_1 + 2))^{-1}$. -/
theorem erratum_adjacent_subcylinder_gap_cylinderPiece :
    let m : ℕ := 2
    let θ : ℝ := 1 / Real.sqrt 2
    let M : ℕ := 10000
    let α : ℝ := 1
    let d₁ : ℕ := 2
    let d₂ : ℕ := 3
    0 < θ ∧ θ < 1 ∧ 0 < m ∧ ¬ IsSquare m ∧ θ ^ 2 = 1 / (m : ℝ) ∧ Irrational θ ∧
      2 * m + 1 < M ∧ 0 < α ∧ d₁ < d₂ ∧
      ∃ N₀ : ℕ, 16 ≤ N₀ ∧
        (∀ k, N₀ ≤ k → CondA m M α k ∧ CondB α k ∧ CondC k) ∧
        let L := sparseSeq N₀
        ∃ a : ℕ → ℕ, IsAdmissiblePrefix m M N₀ α L a ∧
          ∃ y₁ ∈ cylinderPiece θ m M N₀ L α a,
          ∃ y₂ ∈ cylinderPiece θ m M N₀ L α a,
            (∀ i, 1 ≤ i → i ≤ L →
              ThetaExpansion.natDigit θ y₁ i = ThetaExpansion.natDigit θ y₂ i) ∧
            ThetaExpansion.natDigit θ y₁ (L + 1) = d₁ ∧
            ThetaExpansion.natDigit θ y₂ (L + 1) = d₂ ∧
            let P := ThetaExpansion.convNum θ (ThetaExpansion.natDigit θ y₂) L
            let P₁ := ThetaExpansion.convNumPrev θ (ThetaExpansion.natDigit θ y₂) L
            let Q := ThetaExpansion.convDen θ (ThetaExpansion.natDigit θ y₂) L
            let Q₁ := ThetaExpansion.convDenPrev θ (ThetaExpansion.natDigit θ y₂) L
            let Δ := |((P * ((d₁ : ℝ) + 1) * θ + P₁) / (Q * ((d₁ : ℝ) + 1) * θ + Q₁)) -
              ((P * (d₁ : ℝ) * θ + P₁) / (Q * (d₁ : ℝ) * θ + Q₁))|
            Δ = θ / ((Q * (d₁ : ℝ) * θ + Q₁) * (Q * ((d₁ : ℝ) + 1) * θ + Q₁)) ∧
            |y₁ - y₂| < Δ / 100 ∧
            |y₁ - y₂| < 1 / (θ * Q ^ 2 * ((d₁ : ℝ) + 1) * ((d₁ : ℝ) + 2)) := by
  intro m θ M α d₁ d₂
  obtain ⟨hθ0, hθ1, hm0, hm_nsq, hθm, hirr_θ⟩ := standing_params_two
  change 0 < θ at hθ0; change θ < 1 at hθ1; change θ ^ 2 = 1 / (m : ℝ) at hθm
  obtain ⟨N₀, hN₀_16, hcond, _⟩ := exists_strong_threshold hm0 M (by norm_num : (0 : ℝ) < α)
  have hN₀_2 : 2 ≤ N₀ := by omega
  have hA : ∀ k, N₀ ≤ k → CondA m M α k := fun k hk ↦ (hcond k hk).1
  refine ⟨hθ0, hθ1, hm0, hm_nsq, hθm, hirr_θ, by decide, by norm_num, by decide,
    N₀, hN₀_16, hcond, ?_⟩
  intro L
  have hL_ge3 : 3 ≤ L := three_le_sparseSeq hN₀_2
  have hgap4 : L + 4 ≤ sparseSeq (N₀ + 1) := sparseSeq_add_four_le_succ hN₀_16
  have hnot_ins : ∀ t, 1 ≤ t → t ≤ 3 → ¬ IsInsertedIndex N₀ (L + t) := by
    intro t ht1 ht3 h
    rw [isInsertedIndex_def] at h
    rcases h with ⟨k, hkN, hk_eq⟩
    have hk_gt : N₀ < k := strictMono_sparseSeq.lt_iff_lt.mp (by omega : sparseSeq N₀ < sparseSeq k)
    have hk_ge : sparseSeq (N₀ + 1) ≤ sparseSeq k := strictMono_sparseSeq.monotone hk_gt
    omega
  have hcnt_L : insertedCount N₀ L = 1 := by
    obtain ⟨n, hn⟩ : ∃ n, L = n + 1 := ⟨L - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    have hins_L : IsInsertedIndex N₀ (n + 1) := by
      rw [isInsertedIndex_def]
      exact ⟨N₀, le_rfl, hn⟩
    have hcnt_n : insertedCount N₀ n = 0 := by
      rw [insertedCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      have hmono := strictMono_sparseSeq.monotone hk.1.1
      omega
    rw [hn, insertedCount_succ_of_inserted hins_L, hcnt_n]
  have hdel_add : ∀ t, 1 ≤ t → t ≤ 3 → deletedIdx N₀ (L + t) = L - 1 + t := by
    intro t ht1 ht3
    have hcnt_eq : insertedCount N₀ (L + t) = 1 := by
      rcases t with _ | _ | _ | _ | t
      · omega
      · rw [insertedCount_succ_of_not_inserted (hnot_ins 1 le_rfl (by omega)), hcnt_L]
      · rw [show L + 2 = (L + 1) + 1 by omega,
          insertedCount_succ_of_not_inserted
            (by simpa [Nat.add_assoc] using hnot_ins 2 (by omega) (by omega)),
          insertedCount_succ_of_not_inserted (hnot_ins 1 le_rfl (by omega)), hcnt_L]
      · rw [show L + 3 = (L + 2) + 1 by omega,
          insertedCount_succ_of_not_inserted
            (by simpa [Nat.add_assoc] using hnot_ins 3 (by omega) le_rfl),
          show L + 2 = (L + 1) + 1 by omega,
          insertedCount_succ_of_not_inserted
            (by simpa [Nat.add_assoc] using hnot_ins 2 (by omega) (by omega)),
          insertedCount_succ_of_not_inserted (hnot_ins 1 le_rfl (by omega)), hcnt_L]
      · omega
    rw [deletedIdx_def, hcnt_eq]; omega
  let aSeed₁ : ℕ → ℕ := fun j ↦
    if j ≤ L - 1 then 2
    else if j = L then 2
    else if j = L + 1 then 2
    else if j = L + 2 then 10000
    else 2
  let aSeed₂ : ℕ → ℕ := fun j ↦
    if j ≤ L - 1 then 2
    else if j = L then 3
    else if j = L + 1 then 10000
    else 2
  have haSeed₁ : ∀ j, 1 ≤ j → m ≤ aSeed₁ j ∧ aSeed₁ j ≤ M := by
    intro j _; dsimp only [aSeed₁, m, M]; split_ifs <;> omega
  have haSeed₂ : ∀ j, 1 ≤ j → m ≤ aSeed₂ j ∧ aSeed₂ j ≤ M := by
    intro j _; dsimp only [aSeed₂, m, M]; split_ifs <;> omega
  obtain ⟨x₁, hx₁_mem, hx₁_pref, hy₁_irr⟩ :=
    exists_irrational_tail_extension hθ0 hm0 (by decide) hθm hN₀_2 hA
      aSeed₁ haSeed₁ (L + 2)
  obtain ⟨x₂, hx₂_mem, hx₂_pref, hy₂_irr⟩ :=
    exists_irrational_tail_extension hθ0 hm0 (by decide) hθm hN₀_2 hA
      aSeed₂ haSeed₂ (L + 1)
  set y₁ := insertionMap θ N₀ α x₁
  set y₂ := insertionMap θ N₀ α x₂
  have hy₁_raw : y₁ ∈ rawConstructedSubset θ m M N₀ α :=
    insertionMap_mem_rawConstructedSubset hθ0 hm0 hθm hN₀_2 hA hx₁_mem
  have hy₂_raw : y₂ ∈ rawConstructedSubset θ m M N₀ α :=
    insertionMap_mem_rawConstructedSubset hθ0 hm0 hθm hN₀_2 hA hx₂_mem
  let a := ThetaExpansion.natDigit θ y₂
  have hy₁_ge : ∀ i, 1 ≤ i → m ≤ ThetaExpansion.natDigit θ y₁ i := by
    intro i hi
    exact ThetaExpansion.le_natDigit_of_infiniteExpansion hθ0 hm0 hθm hy₁_raw.1 hy₁_raw.2.1 hi
  have hy₂_ge : ∀ i, 1 ≤ i → m ≤ ThetaExpansion.natDigit θ y₂ i := by
    intro i hi
    exact ThetaExpansion.le_natDigit_of_infiniteExpansion hθ0 hm0 hθm hy₂_raw.1 hy₂_raw.2.1 hi
  have hdig_ins : ∀ {x : ℝ}, x ∈ ThetaExpansion.unrestrictedBoundedDigitsSet θ m M →
      ∀ i, 1 ≤ i →
        ThetaExpansion.natDigit θ (insertionMap θ N₀ α x) i =
          insertionDigits N₀ α (ThetaExpansion.natDigit θ x) i := by
    intro x hx i hi
    rw [ThetaExpansion.mem_unrestrictedBoundedDigitsSet_iff] at hx
    have hx_inf : ThetaExpansion.InfiniteExpansion θ x := by
      rw [ThetaExpansion.infiniteExpansion_def]
      exact fun n hn ↦
        WithTop.lt_top_iff_ne_top.mp ((hx.2.2 n hn).2.trans_lt (WithTop.coe_lt_top M))
    have ha₀ : ∀ j, 1 ≤ j →
        m ≤ ThetaExpansion.natDigit θ x j ∧ ThetaExpansion.natDigit θ x j ≤ M := by
      intro j hj
      have hb := hx.2.2 j hj
      rwa [← ThetaExpansion.coe_natDigit_eq_digit hx_inf hj, Nat.cast_le, Nat.cast_le] at hb
    have hge : ∀ t, 1 ≤ t → m ≤ insertionDigits N₀ α (ThetaExpansion.natDigit θ x) t := by
      intro t
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        intro ht1
        by_cases hins : IsInsertedIndex N₀ t
        · rw [isInsertedIndex_def] at hins
          obtain ⟨k, hkN, rfl⟩ := hins
          rw [insertionDigits_of_inserted hkN]
          have h3r : (3 : ℝ) ≤ sparseSeq k :=
            Nat.cast_le.mpr (three_le_sparseSeq (hN₀_2.trans hkN))
          have hlog1 : 1 < Real.log (sparseSeq k) := by
            rw [← Real.log_exp 1]
            exact Real.log_lt_log (Real.exp_pos 1)
              (lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith))
          have hD : 0 < Real.log (sparseSeq k) * Real.log (Real.log (sparseSeq k)) :=
            mul_pos (by linarith) (Real.log_pos hlog1)
          have hsum : (sparseSeq k - 1) * m ≤
              ∑ j ∈ Finset.range (sparseSeq k - 1),
                insertionDigits N₀ α (ThetaExpansion.natDigit θ x) (j + 1) := by
            calc (sparseSeq k - 1) * m = ∑ _j ∈ Finset.range (sparseSeq k - 1), m := by
                  rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
              _ ≤ ∑ j ∈ Finset.range (sparseSeq k - 1),
                    insertionDigits N₀ α (ThetaExpansion.natDigit θ x) (j + 1) :=
                  Finset.sum_le_sum fun j hj ↦
                    ih (j + 1) (by have := Finset.mem_range.mp hj; omega) (Nat.succ_pos j)
          have hAk := hA k hkN; rw [condA_def] at hAk
          have hcast : ((sparseSeq k - 1 : ℕ) : ℝ) = (sparseSeq k : ℝ) - 1 := by
            rw [Nat.cast_sub (sparseSeq_pos k)]; simp
          have hS : (m : ℝ) * ((sparseSeq k : ℝ) - 1) ≤
              ((∑ j ∈ Finset.range (sparseSeq k - 1),
                insertionDigits N₀ α (ThetaExpansion.natDigit θ x) (j + 1) : ℕ) : ℝ) := by
            rw [← hcast, mul_comm]; exact_mod_cast hsum
          have hdiv : (M : ℝ) + 1 < α * ((∑ j ∈ Finset.range (sparseSeq k - 1),
              insertionDigits N₀ α (ThetaExpansion.natDigit θ x) (j + 1) : ℕ) : ℝ) /
              (Real.log (sparseSeq k) * Real.log (Real.log (sparseSeq k))) :=
            hAk.trans_le
              (div_le_div_of_nonneg_right (by nlinarith [show (0 : ℝ) < α by norm_num]) hD.le)
          have hfl : M + 1 ≤ Nat.floor (α * ((∑ j ∈ Finset.range (sparseSeq k - 1),
              insertionDigits N₀ α (ThetaExpansion.natDigit θ x) (j + 1) : ℕ) : ℝ) /
              (Real.log (sparseSeq k) * Real.log (Real.log (sparseSeq k)))) := by
            refine Nat.le_floor ?_
            rw [Nat.cast_add, Nat.cast_one]
            exact hdiv.le
          omega
        · rw [insertionDigits_of_not_inserted ht1 hins]
          obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, (Nat.sub_add_cancel ht1).symm⟩
          have hcnt_le := (insertedCount_le_sub N₀ t').trans (Nat.sub_le t' N₀)
          have hdel_pos : 1 ≤ deletedIdx N₀ (t' + 1) := by
            rw [deletedIdx_def, insertedCount_succ_of_not_inserted hins]; omega
          exact (ha₀ _ hdel_pos).1
    rw [insertionMap_def]
    exact ThetaExpansion.natDigit_evalSeq hθ0 hm0 hθm hge hi
  have hagree_L : ∀ i, 1 ≤ i → i ≤ L →
      ThetaExpansion.natDigit θ y₁ i = ThetaExpansion.natDigit θ y₂ i := by
    intro i hi1 hiL
    rw [hdig_ins hx₁_mem i hi1, hdig_ins hx₂_mem i hi1]
    rcases Nat.lt_or_eq_of_le hiL with hlt | rfl
    · have hni : ¬ IsInsertedIndex N₀ i := by
        rw [isInsertedIndex_def]
        rintro ⟨k, hkN, rfl⟩
        have := strictMono_sparseSeq.monotone hkN
        omega
      have hcnt0 : insertedCount N₀ i = 0 := by
        rw [insertedCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro k hk; rw [Finset.mem_filter, Finset.mem_Icc] at hk
        have := strictMono_sparseSeq.monotone hk.1.1; omega
      have hdel_eq : deletedIdx N₀ i = i := by rw [deletedIdx_def, hcnt0, Nat.sub_zero]
      rw [insertionDigits_of_not_inserted hi1 hni, insertionDigits_of_not_inserted hi1 hni,
        hdel_eq, hx₁_pref i hi1 (by omega), hx₂_pref i hi1 (by omega)]
      dsimp only [aSeed₁, aSeed₂]
      rw [ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
    · rw [insertionDigits_of_inserted le_rfl, insertionDigits_of_inserted le_rfl]
      have hsum_eq : (∑ j ∈ Finset.range (sparseSeq N₀ - 1),
            insertionDigits N₀ α (ThetaExpansion.natDigit θ x₁) (j + 1)) =
          ∑ j ∈ Finset.range (sparseSeq N₀ - 1),
            insertionDigits N₀ α (ThetaExpansion.natDigit θ x₂) (j + 1) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        have hj1 : 1 ≤ j + 1 := Nat.succ_pos j
        have hj_lt : j + 1 < L := by omega
        have hni : ¬ IsInsertedIndex N₀ (j + 1) := by
          rw [isInsertedIndex_def]
          rintro ⟨k, hkN, hk_eq⟩; have := strictMono_sparseSeq.monotone hkN; omega
        have hcnt0 : insertedCount N₀ (j + 1) = 0 := by
          rw [insertedCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro k hk; rw [Finset.mem_filter, Finset.mem_Icc] at hk
          have := strictMono_sparseSeq.monotone hk.1.1; omega
        have hdel_eq : deletedIdx N₀ (j + 1) = j + 1 := by rw [deletedIdx_def, hcnt0, Nat.sub_zero]
        rw [insertionDigits_of_not_inserted hj1 hni, insertionDigits_of_not_inserted hj1 hni,
          hdel_eq, hx₁_pref (j + 1) hj1 (by omega), hx₂_pref (j + 1) hj1 (by omega)]
        dsimp only [aSeed₁, aSeed₂]
        rw [ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
      rw [hsum_eq]
  have hadm : IsAdmissiblePrefix m M N₀ α L a := by
    rw [isAdmissiblePrefix_iff_exists_mem hθ0 hm0 (by decide : m ≤ M) hθm hN₀_2 hA]
    exact ⟨y₂, hy₂_raw, fun _ _ _ ↦ rfl⟩
  have hy₁_piece : y₁ ∈ cylinderPiece θ m M N₀ L α a := by
    rw [mem_cylinderPiece_iff, mem_constructedSubset_iff]
    refine ⟨⟨hy₁_raw, hy₁_irr⟩, ?_⟩
    rw [ThetaExpansion.mem_cylinder_iff]
    refine ⟨hy₁_raw.1.1, hy₁_raw.1.2, hy₁_irr, fun i hi1 hiL ↦ ?_⟩
    rw [← ThetaExpansion.coe_natDigit_eq_digit hy₁_raw.2.1 hi1, hagree_L i hi1 hiL]
  have hy₂_piece : y₂ ∈ cylinderPiece θ m M N₀ L α a := by
    rw [mem_cylinderPiece_iff, mem_constructedSubset_iff]
    refine ⟨⟨hy₂_raw, hy₂_irr⟩, ?_⟩
    rw [ThetaExpansion.mem_cylinder_iff]
    refine ⟨hy₂_raw.1.1, hy₂_raw.1.2, hy₂_irr, fun i hi1 _ ↦ ?_⟩
    rw [← ThetaExpansion.coe_natDigit_eq_digit hy₂_raw.2.1 hi1]
  have hy₁_L1 : ThetaExpansion.natDigit θ y₁ (L + 1) = 2 := by
    rw [hdig_ins hx₁_mem (L + 1) (by omega),
      insertionDigits_of_not_inserted (by omega) (hnot_ins 1 le_rfl (by omega)),
      hdel_add 1 le_rfl (by omega), show L - 1 + 1 = L by omega,
      hx₁_pref L (by omega) (by omega)]
    dsimp only [aSeed₁]; split_ifs <;> omega
  have hy₁_L2 : ThetaExpansion.natDigit θ y₁ (L + 2) = 2 := by
    rw [hdig_ins hx₁_mem (L + 2) (by omega),
      insertionDigits_of_not_inserted (by omega) (hnot_ins 2 (by omega) (by omega)),
      hdel_add 2 (by omega) (by omega), show L - 1 + 2 = L + 1 by omega,
      hx₁_pref (L + 1) (by omega) (by omega)]
    dsimp only [aSeed₁]; split_ifs <;> omega
  have hy₁_L3 : ThetaExpansion.natDigit θ y₁ (L + 3) = 10000 := by
    rw [hdig_ins hx₁_mem (L + 3) (by omega),
      insertionDigits_of_not_inserted (by omega) (hnot_ins 3 (by omega) le_rfl),
      hdel_add 3 (by omega) le_rfl, show L - 1 + 3 = L + 2 by omega,
      hx₁_pref (L + 2) (by omega) le_rfl]
    dsimp only [aSeed₁]; split_ifs <;> omega
  have hy₂_L1 : ThetaExpansion.natDigit θ y₂ (L + 1) = 3 := by
    rw [hdig_ins hx₂_mem (L + 1) (by omega),
      insertionDigits_of_not_inserted (by omega) (hnot_ins 1 le_rfl (by omega)),
      hdel_add 1 le_rfl (by omega), show L - 1 + 1 = L by omega,
      hx₂_pref L (by omega) (by omega)]
    dsimp only [aSeed₂]; split_ifs <;> omega
  have hy₂_L2 : ThetaExpansion.natDigit θ y₂ (L + 2) = 10000 := by
    rw [hdig_ins hx₂_mem (L + 2) (by omega),
      insertionDigits_of_not_inserted (by omega) (hnot_ins 2 (by omega) (by omega)),
      hdel_add 2 (by omega) (by omega), show L - 1 + 2 = L + 1 by omega,
      hx₂_pref (L + 1) (by omega) le_rfl]
    dsimp only [aSeed₂]; split_ifs <;> omega
  refine ⟨a, hadm, y₁, hy₁_piece, y₂, hy₂_piece, hagree_L, hy₁_L1, hy₂_L1, ?_⟩
  intro P P₁ Q Q₁ Δ
  let w₁ := ThetaExpansion.natDigit θ y₁
  let w₂ := ThetaExpansion.natDigit θ y₂
  have hQ_pos : 0 < Q :=
    ThetaExpansion.convDen_pos hθ0 (fun i hi _ ↦ le_trans (by decide) (hy₂_ge i hi))
  have hQ₁_nn : 0 ≤ Q₁ :=
    ThetaExpansion.convDenPrev_nonneg hθ0 (fun i hi _ ↦ le_trans (by decide) (hy₂_ge i hi))
  have hQ₁_le : Q₁ ≤ θ * Q :=
    ThetaExpansion.convDenPrev_le_mul_convDen hθ0 hm0 hθm (fun i hi _ ↦ hy₂_ge i hi)
  have hadj := adjacent_subcylinder_shared_endpoint hθ0 hm0 hθm w₂ L d₁
    (fun i hi _ ↦ hy₂_ge i hi) (by decide : m ≤ d₁)
  have hmob0_eq : ThetaExpansion.mobiusEval θ (Function.update w₂ (L + 1) d₁) (L + 1) 0 =
      (P * (d₁ : ℝ) * θ + P₁) / (Q * (d₁ : ℝ) * θ + Q₁) := by
    have hw_self : Function.update w₂ (L + 1) d₁ (L + 1) = d₁ := Function.update_self _ _ _
    have hw_congr : ∀ i, 1 ≤ i → i ≤ L → Function.update w₂ (L + 1) d₁ i = w₂ i :=
      fun i _ hiL ↦ Function.update_of_ne (by omega) d₁ w₂
    simp only [ThetaExpansion.mobiusEval_def, ThetaExpansion.convNum_succ,
      ThetaExpansion.convDen_succ, hw_self,
      ThetaExpansion.convNum_congr θ hw_congr, ThetaExpansion.convNumPrev_congr θ hw_congr,
      ThetaExpansion.convDen_congr θ hw_congr, ThetaExpansion.convDenPrev_congr θ hw_congr]
    ring
  have hmobθ_eq : ThetaExpansion.mobiusEval θ (Function.update w₂ (L + 1) d₁) (L + 1) θ =
      (P * ((d₁ : ℝ) + 1) * θ + P₁) / (Q * ((d₁ : ℝ) + 1) * θ + Q₁) := by
    rw [hadj.1]
    have hw_self : Function.update w₂ (L + 1) (d₁ + 1) (L + 1) = d₁ + 1 :=
      Function.update_self _ _ _
    have hw_congr : ∀ i, 1 ≤ i → i ≤ L → Function.update w₂ (L + 1) (d₁ + 1) i = w₂ i :=
      fun i _ hiL ↦ Function.update_of_ne (by omega) (d₁ + 1) w₂
    simp only [ThetaExpansion.mobiusEval_def, ThetaExpansion.convNum_succ,
      ThetaExpansion.convDen_succ, hw_self,
      ThetaExpansion.convNum_congr θ hw_congr, ThetaExpansion.convNumPrev_congr θ hw_congr,
      ThetaExpansion.convDen_congr θ hw_congr, ThetaExpansion.convDenPrev_congr θ hw_congr]
    push_cast; ring
  have hsq : 2 * θ ^ 2 = 1 := by
    have hm_cast : (m : ℝ) = 2 := rfl
    rw [hθm, hm_cast]; ring
  have hΔ_eq : Δ = θ / ((Q * (d₁ : ℝ) * θ + Q₁) * (Q * ((d₁ : ℝ) + 1) * θ + Q₁)) := by
    dsimp only [Δ]
    rw [← hmobθ_eq, ← hmob0_eq]
    exact hadj.2.2
  have hΔ_ge : 1 / (θ * Q ^ 2 * ((d₁ : ℝ) + 1) * ((d₁ : ℝ) + 2)) ≤ Δ := by
    rw [hΔ_eq]
    have hd1_le : Q * (d₁ : ℝ) * θ + Q₁ ≤ Q * θ * ((d₁ : ℝ) + 1) := by linarith
    have hd2_le : Q * ((d₁ : ℝ) + 1) * θ + Q₁ ≤ Q * θ * ((d₁ : ℝ) + 2) := by linarith
    have hprod_le : (Q * (d₁ : ℝ) * θ + Q₁) * (Q * ((d₁ : ℝ) + 1) * θ + Q₁) ≤
        (Q * θ * ((d₁ : ℝ) + 1)) * (Q * θ * ((d₁ : ℝ) + 2)) :=
      mul_le_mul hd1_le hd2_le (by positivity) (by positivity)
    have hθ_ne : θ ≠ 0 := hθ0.ne'
    calc 1 / (θ * Q ^ 2 * ((d₁ : ℝ) + 1) * ((d₁ : ℝ) + 2))
        = θ / ((Q * θ * ((d₁ : ℝ) + 1)) * (Q * θ * ((d₁ : ℝ) + 2))) := by field_simp
      _ ≤ θ / ((Q * (d₁ : ℝ) * θ + Q₁) * (Q * ((d₁ : ℝ) + 1) * θ + Q₁)) :=
          div_le_div_of_nonneg_left hθ0.le (by positivity) hprod_le
  have hΔ_ge_6 : θ / (6 * Q ^ 2) ≤ Δ := by
    have hθ_ne : θ ≠ 0 := hθ0.ne'
    have hd1_cast : (d₁ : ℝ) = 2 := rfl
    have hval : 1 / (θ * Q ^ 2 * ((d₁ : ℝ) + 1) * ((d₁ : ℝ) + 2)) = θ / (6 * Q ^ 2) := by
      rw [hd1_cast]
      calc 1 / (θ * Q ^ 2 * (2 + 1) * (2 + 2)) = (2 * θ ^ 2) / (12 * θ * Q ^ 2) := by
            rw [hsq]; ring
        _ = θ / (6 * Q ^ 2) := by field_simp; ring
    exact hval ▸ hΔ_ge
  set zStar := ThetaExpansion.mobiusEval θ w₁ (L + 1) θ
  have hw₁_upd : ∀ i, 1 ≤ i → i ≤ L + 1 → w₁ i = Function.update w₂ (L + 1) d₁ i := by
    intro i hi1 hiL1
    rcases Nat.lt_or_eq_of_le hiL1 with hlt | rfl
    · rw [Function.update_of_ne (by omega)]
      exact hagree_L i hi1 (Nat.lt_succ_iff.mp hlt)
    · rw [Function.update_self]
      exact hy₁_L1
  have hw₂_upd : ∀ i, 1 ≤ i → i ≤ L + 1 → w₂ i = Function.update w₂ (L + 1) (d₁ + 1) i := by
    intro i _ hiL1
    rcases Nat.lt_or_eq_of_le hiL1 with hlt | rfl
    · rw [Function.update_of_ne (by omega)]
    · rw [Function.update_self]
      exact hy₂_L1
  have hzStar_eq2 : ThetaExpansion.mobiusEval θ w₂ (L + 1) 0 = zStar := by
    dsimp only [zStar]
    rw [ThetaExpansion.mobiusEval_congr θ 0 hw₂_upd,
      ThetaExpansion.mobiusEval_congr θ θ hw₁_upd]
    exact hadj.1.symm
  have hy₁_eq_eval : y₁ = ThetaExpansion.evalSeq θ w₁ :=
    (ThetaExpansion.evalSeq_natDigit_eq hθ0 hm0 hθm hy₁_raw.1 hy₁_raw.2.1).symm
  have hy₂_eq_eval : y₂ = ThetaExpansion.evalSeq θ w₂ :=
    (ThetaExpansion.evalSeq_natDigit_eq hθ0 hm0 hθm hy₂_raw.1 hy₂_raw.2.1).symm
  have hy₁_cyl3 : y₁ ∈ ThetaExpansion.fullCylinder θ (L + 3) w₁ := by
    rw [hy₁_eq_eval]
    exact ThetaExpansion.evalSeq_mem_fullCylinder hθ0 hm0 hθm hy₁_ge (L + 3)
  have hw₁_gt : m < w₁ (L + 3) := by
    change 2 < ThetaExpansion.natDigit θ y₁ (L + 3)
    rw [hy₁_L3]; decide
  obtain ⟨v₁, hv₁, hv₁_eq⟩ :=
    (ThetaExpansion.mem_fullCylinder_iff_exists_mobiusEval hθ0 hm0 hθm (by omega : 1 ≤ L + 3)
      (fun i hi _ ↦ hy₁_ge i hi) (Or.inr hw₁_gt) y₁).mp hy₁_cyl3
  have hw₁_3r : (w₁ (L + 3) : ℝ) = 10000 := by exact_mod_cast hy₁_L3
  have hw₁_2r : (w₁ (L + 2) : ℝ) = 2 := by exact_mod_cast hy₁_L2
  have hw₁_1r : (w₁ (L + 1) : ℝ) = 2 := by exact_mod_cast hy₁_L1
  have hv₁_den : 0 < (w₁ (L + 3) : ℝ) * θ + v₁ := by rw [hw₁_3r]; linarith [hv₁.1, hθ0]
  have hu₁_den : 0 < (w₁ (L + 2) : ℝ) * θ + 1 / ((w₁ (L + 3) : ℝ) * θ + v₁) := by
    have := one_div_pos.mpr hv₁_den; rw [hw₁_2r]; linarith [hθ0]
  set u₁ : ℝ := 1 / ((w₁ (L + 2) : ℝ) * θ + 1 / ((w₁ (L + 3) : ℝ) * θ + v₁))
  have hy₁_mob : y₁ = ThetaExpansion.mobiusEval θ w₁ (L + 1) u₁ := by
    rw [hv₁_eq, ThetaExpansion.mobiusEval_succ θ w₁ (L + 2) hv₁_den,
      ThetaExpansion.mobiusEval_succ θ w₁ (L + 1) hu₁_den]
  have hu₁_nn : 0 ≤ u₁ := one_div_nonneg.mpr hu₁_den.le
  have hu₁_diff : |u₁ - θ| ≤ θ / 10001 := by
    have hθ_ne : θ ≠ 0 := hθ0.ne'
    have hv₁_le : 1 / ((w₁ (L + 3) : ℝ) * θ + v₁) ≤ θ / 5000 := by
      rw [hw₁_3r]
      calc 1 / (10000 * θ + v₁) ≤ 1 / (10000 * θ) :=
            one_div_le_one_div_of_le (by positivity) (by linarith [hv₁.1])
        _ = (2 * θ ^ 2) / (10000 * θ) := by rw [hsq]
        _ = θ / 5000 := by field_simp; ring
    have hden_le :
        (w₁ (L + 2) : ℝ) * θ + 1 / ((w₁ (L + 3) : ℝ) * θ + v₁) ≤ 10001 / (10000 * θ) := by
      rw [hw₁_2r]
      calc 2 * θ + 1 / ((w₁ (L + 3) : ℝ) * θ + v₁) ≤ 2 * θ + θ / 5000 := by linarith
        _ = (10001 * (2 * θ ^ 2)) / (10000 * θ) := by field_simp; ring
        _ = 10001 / (10000 * θ) := by rw [hsq]; ring
    have hu₁_ge : (10000 / 10001 : ℝ) * θ ≤ u₁ := by
      calc (10000 / 10001 : ℝ) * θ = 1 / (10001 / (10000 * θ)) := by field_simp
        _ ≤ u₁ := one_div_le_one_div_of_le hu₁_den hden_le
    have hu₁_lt : u₁ < θ := by
      rw [show u₁ = 1 / ((w₁ (L + 2) : ℝ) * θ + 1 / ((w₁ (L + 3) : ℝ) * θ + v₁)) from rfl,
        div_lt_iff₀ hu₁_den, hw₁_2r]
      have := one_div_pos.mpr hv₁_den
      nlinarith
    rw [abs_of_neg (sub_neg.mpr hu₁_lt)]; linarith
  have hQL1_w₁ : ThetaExpansion.convDen θ w₁ (L + 1) = 2 * θ * Q + Q₁ := by
    rw [ThetaExpansion.convDen_succ, hw₁_1r,
      ThetaExpansion.convDen_congr θ hagree_L, ThetaExpansion.convDenPrev_congr θ hagree_L]
  have hQL1p_w₁ : ThetaExpansion.convDenPrev θ w₁ (L + 1) = Q := by
    rw [ThetaExpansion.convDenPrev_succ, ThetaExpansion.convDen_congr θ hagree_L]
  have hdist₁ : |y₁ - zStar| ≤ θ / (20002 * Q ^ 2) := by
    rw [hy₁_mob, ThetaExpansion.abs_mobiusEval_sub hθ0
      (fun i hi _ ↦ le_trans (by decide) (hy₁_ge i hi)) hu₁_nn hθ0.le,
      hQL1_w₁, hQL1p_w₁]
    have h1 : 2 * θ * Q ≤ 2 * θ * Q + Q₁ + u₁ * Q := by
      have : 0 ≤ u₁ * Q := mul_nonneg hu₁_nn hQ_pos.le
      linarith
    have h2 : 2 * θ * Q ≤ 2 * θ * Q + Q₁ + θ * Q := by
      have : 0 ≤ θ * Q := mul_nonneg hθ0.le hQ_pos.le
      linarith
    have hden_ge : 2 * Q ^ 2 ≤ (2 * θ * Q + Q₁ + u₁ * Q) * (2 * θ * Q + Q₁ + θ * Q) := by
      calc 2 * Q ^ 2 = 2 * (2 * θ ^ 2) * Q ^ 2 := by rw [hsq]; ring
        _ = (2 * θ * Q) * (2 * θ * Q) := by ring
        _ ≤ (2 * θ * Q + Q₁ + u₁ * Q) * (2 * θ * Q + Q₁ + θ * Q) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
    calc |u₁ - θ| / ((2 * θ * Q + Q₁ + u₁ * Q) * (2 * θ * Q + Q₁ + θ * Q))
        ≤ (θ / 10001) / (2 * Q ^ 2) :=
          div_le_div₀ (by positivity) hu₁_diff (by positivity) hden_ge
      _ = θ / (20002 * Q ^ 2) := by ring
  have hy₂_cyl2 : y₂ ∈ ThetaExpansion.fullCylinder θ (L + 2) w₂ := by
    rw [hy₂_eq_eval]
    exact ThetaExpansion.evalSeq_mem_fullCylinder hθ0 hm0 hθm hy₂_ge (L + 2)
  have hw₂_gt : m < w₂ (L + 2) := by
    change 2 < ThetaExpansion.natDigit θ y₂ (L + 2)
    rw [hy₂_L2]; decide
  obtain ⟨v₂, hv₂, hv₂_eq⟩ :=
    (ThetaExpansion.mem_fullCylinder_iff_exists_mobiusEval hθ0 hm0 hθm (by omega : 1 ≤ L + 2)
      (fun i hi _ ↦ hy₂_ge i hi) (Or.inr hw₂_gt) y₂).mp hy₂_cyl2
  have hw₂_2r : (w₂ (L + 2) : ℝ) = 10000 := by exact_mod_cast hy₂_L2
  have hw₂_1r : (w₂ (L + 1) : ℝ) = 3 := by exact_mod_cast hy₂_L1
  have hv₂_den : 0 < (w₂ (L + 2) : ℝ) * θ + v₂ := by rw [hw₂_2r]; linarith [hv₂.1, hθ0]
  set u₂ : ℝ := 1 / ((w₂ (L + 2) : ℝ) * θ + v₂)
  have hy₂_mob : y₂ = ThetaExpansion.mobiusEval θ w₂ (L + 1) u₂ := by
    rw [hv₂_eq, ThetaExpansion.mobiusEval_succ θ w₂ (L + 1) hv₂_den]
  have hu₂_nn : 0 ≤ u₂ := one_div_nonneg.mpr hv₂_den.le
  have hu₂_le : u₂ ≤ θ / 5000 := by
    have hθ_ne : θ ≠ 0 := hθ0.ne'
    rw [show u₂ = 1 / ((w₂ (L + 2) : ℝ) * θ + v₂) from rfl, hw₂_2r]
    calc 1 / (10000 * θ + v₂) ≤ 1 / (10000 * θ) :=
          one_div_le_one_div_of_le (by positivity) (by linarith [hv₂.1])
      _ = (2 * θ ^ 2) / (10000 * θ) := by rw [hsq]
      _ = θ / 5000 := by field_simp; ring
  have hQL1_w₂ : ThetaExpansion.convDen θ w₂ (L + 1) = 3 * θ * Q + Q₁ := by
    rw [ThetaExpansion.convDen_succ, hw₂_1r]
  have hQL1p_w₂ : ThetaExpansion.convDenPrev θ w₂ (L + 1) = Q := by
    rw [ThetaExpansion.convDenPrev_succ]
  have hdist₂ : |y₂ - zStar| ≤ θ / (22500 * Q ^ 2) := by
    rw [hy₂_mob, ← hzStar_eq2, ThetaExpansion.abs_mobiusEval_sub hθ0
      (fun i hi _ ↦ le_trans (by decide) (hy₂_ge i hi)) hu₂_nn le_rfl,
      hQL1_w₂, hQL1p_w₂, sub_zero, zero_mul, add_zero, abs_of_nonneg hu₂_nn]
    have h1 : 3 * θ * Q ≤ 3 * θ * Q + Q₁ + u₂ * Q := by
      have : 0 ≤ u₂ * Q := mul_nonneg hu₂_nn hQ_pos.le
      linarith
    have h2 : 3 * θ * Q ≤ 3 * θ * Q + Q₁ := by linarith
    have hden_ge : (9 / 2 : ℝ) * Q ^ 2 ≤ (3 * θ * Q + Q₁ + u₂ * Q) * (3 * θ * Q + Q₁) := by
      calc (9 / 2 : ℝ) * Q ^ 2 = (9 / 2) * (2 * θ ^ 2) * Q ^ 2 := by rw [hsq]; ring
        _ = (3 * θ * Q) * (3 * θ * Q) := by ring
        _ ≤ (3 * θ * Q + Q₁ + u₂ * Q) * (3 * θ * Q + Q₁) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
    calc u₂ / ((3 * θ * Q + Q₁ + u₂ * Q) * (3 * θ * Q + Q₁))
        ≤ (θ / 5000) / ((9 / 2 : ℝ) * Q ^ 2) :=
          div_le_div₀ (by positivity) hu₂_le (by positivity) hden_ge
      _ = θ / (22500 * Q ^ 2) := by ring
  have hdist_total : |y₁ - y₂| ≤ θ / (20002 * Q ^ 2) + θ / (22500 * Q ^ 2) := by
    calc |y₁ - y₂| = |(y₁ - zStar) - (y₂ - zStar)| := by ring_nf
      _ ≤ |y₁ - zStar| + |y₂ - zStar| := abs_sub _ _
      _ ≤ θ / (20002 * Q ^ 2) + θ / (22500 * Q ^ 2) := add_le_add hdist₁ hdist₂
  have hsum_lt : θ / (20002 * Q ^ 2) + θ / (22500 * Q ^ 2) < (θ / (6 * Q ^ 2)) / 100 := by
    have hdiv_pos : 0 < θ / Q ^ 2 := div_pos hθ0 (pow_pos hQ_pos 2)
    calc θ / (20002 * Q ^ 2) + θ / (22500 * Q ^ 2)
        = (θ / Q ^ 2) * (1 / 20002 + 1 / 22500) := by ring
      _ < (θ / Q ^ 2) * (1 / 600) := mul_lt_mul_of_pos_left (by norm_num) hdiv_pos
      _ = (θ / (6 * Q ^ 2)) / 100 := by ring
  have hlt_Δ100 : |y₁ - y₂| < Δ / 100 :=
    (hdist_total.trans_lt hsum_lt).trans_le (by linarith [hΔ_ge_6])
  have hΔ100_le : Δ / 100 ≤ 1 / (θ * Q ^ 2 * ((d₁ : ℝ) + 1) * ((d₁ : ℝ) + 2)) := by
    rw [hΔ_eq]
    have hd1_ge : Q * (d₁ : ℝ) * θ ≤ Q * (d₁ : ℝ) * θ + Q₁ := by linarith
    have hd2_ge : Q * ((d₁ : ℝ) + 1) * θ ≤ Q * ((d₁ : ℝ) + 1) * θ + Q₁ := by linarith
    have hprod_ge : (Q * (d₁ : ℝ) * θ) * (Q * ((d₁ : ℝ) + 1) * θ) ≤
        (Q * (d₁ : ℝ) * θ + Q₁) * (Q * ((d₁ : ℝ) + 1) * θ + Q₁) :=
      mul_le_mul hd1_ge hd2_ge (by positivity) (by positivity)
    have hθ_ne : θ ≠ 0 := hθ0.ne'
    have hd1_cast : (d₁ : ℝ) = 2 := rfl
    have hΔ_le : θ / ((Q * (d₁ : ℝ) * θ + Q₁) * (Q * ((d₁ : ℝ) + 1) * θ + Q₁)) ≤
        θ / (3 * Q ^ 2) := by
      calc θ / ((Q * (d₁ : ℝ) * θ + Q₁) * (Q * ((d₁ : ℝ) + 1) * θ + Q₁))
          ≤ θ / ((Q * (d₁ : ℝ) * θ) * (Q * ((d₁ : ℝ) + 1) * θ)) :=
            div_le_div_of_nonneg_left hθ0.le (by positivity) hprod_ge
        _ = θ / (3 * Q ^ 2) := by
            rw [hd1_cast]
            have : (Q * 2 * θ) * (Q * (2 + 1) * θ) = 3 * (2 * θ ^ 2) * Q ^ 2 := by ring
            rw [this, hsq]; ring
    have hrhs_eq : 1 / (θ * Q ^ 2 * ((d₁ : ℝ) + 1) * ((d₁ : ℝ) + 2)) = θ / (6 * Q ^ 2) := by
      rw [hd1_cast]
      calc 1 / (θ * Q ^ 2 * (2 + 1) * (2 + 2)) = (2 * θ ^ 2) / (12 * θ * Q ^ 2) := by
            rw [hsq]; ring
        _ = θ / (6 * Q ^ 2) := by field_simp; ring
    rw [hrhs_eq]
    have h300_6 : (θ / (3 * Q ^ 2)) / 100 ≤ θ / (6 * Q ^ 2) := by
      calc (θ / (3 * Q ^ 2)) / 100 = (θ / Q ^ 2) * (1 / 300) := by ring
        _ ≤ (θ / Q ^ 2) * (1 / 6) :=
            mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
        _ = θ / (6 * Q ^ 2) := by ring
    exact (div_le_div_of_nonneg_right hΔ_le (by norm_num)).trans h300_6
  exact ⟨hΔ_eq, hlt_Δ100, hlt_Δ100.trans_le hΔ100_le⟩

end Papers.arxiv_2604_00587

end
