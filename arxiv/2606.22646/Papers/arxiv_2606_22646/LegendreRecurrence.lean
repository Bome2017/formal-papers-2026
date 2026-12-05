module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. A. Garmanova, I. A. Sheipak, "On Sharp
   Estimates of Derivatives of Even Order", arXiv:2606.22646, https://arxiv.org/abs/2606.22646.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22646.EmbeddingConstants
public import Papers.arxiv_2606_22646.LegendreRootsAndCentral

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Base Case `k = 0`, Fundamental Recurrence `\eqref{eq:PA}`, and Explicit `k = 1`

Formalizes the recurrence part of Section 3 (and the `[-1, 1]` recurrence in Section 5) of
T. A. Garmanova and I. A. Sheipak, *On Sharp Estimates of Derivatives of Even Order in Sobolev
Spaces* (`arXiv:2606.22646`):

1. **Base case `k = 0`**: explicit evaluation
   `A^2_{n,0,[0,1]}(x) = (x - x^2)^{2n - 1} / (((n - 1)!)^2 (2n - 1))` directly from the diagonal
   extremal spline `g_{n,0}(x, x)`.
2. **Fundamental recurrence `\eqref{eq:PA}` on `[0, 1]` and `[-1, 1]`**:
   `A^2_{n+1,k+1,[0,1]}(x) = A^2_{n,k,[0,1]}(x) - (2n + 1) (P_n^{(k - n)}(x))^2` proved from the
   one-dimensional orthogonal complement of `W^{n+1,2}_0(0, 1)` inside `W^{n,2}_0(0, 1)` spanned
   by the Legendre antiderivative `(x^2 - x)^n / n!`, together with its `[-1, 1]` rescaled
   counterpart and explicit `k = 1` formula.

## Main declarations

* `Papers.arxiv_2606_22646.pointConstSqUnit_zero_right`,
  `Papers.arxiv_2606_22646.pointConstSqUnit_succ`,
  `Papers.arxiv_2606_22646.pointConstSqIcc_succ`,
  `Papers.arxiv_2606_22646.pointConstSqUnit_one_right`.

## Source correspondence

* `glob_max_1-ENG.tex` (`arXiv:2606.22646`):
  - Section 3, `\eqref{eq:PA}` (line 535), explicit `k = 1` (line 551):
    `pointConstSqUnit_zero_right`, `pointConstSqUnit_succ`, `pointConstSqUnit_one_right`.
  - Section 5, `[-1, 1]` recurrence (line 984): `pointConstSqIcc_succ`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set intervalIntegral
open scoped ENNReal Nat Topology

namespace Papers.arxiv_2606_22646

section BaseCaseKZero

private lemma alt_binom_sum (M : ℕ) :
    ∀ r : ℕ, ∑ j ∈ Finset.range (r + 1), (-1 : ℝ) ^ j * ((M + 1).choose j : ℝ) =
      (-1 : ℝ) ^ r * (M.choose r : ℝ)
  | 0 => by simp
  | r + 1 => by
    rw [Finset.sum_range_succ, alt_binom_sum M r, Nat.choose_succ_succ M r, Nat.cast_add,
      pow_succ]
    ring

private lemma choose_two_mul_choose_eq (N m : ℕ) (hm : m ≤ N) :
    ((2 * N).choose (N - m) : ℝ) * ((N + m).choose m : ℝ) =
      ((2 * N).choose N : ℝ) * (N.choose m : ℝ) := by
  have h1 : ((2 * N).choose (N - m) : ℝ) * ((N - m)! : ℝ) * ((N + m)! : ℝ) = ((2 * N)! : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial (show N - m ≤ 2 * N by omega)
    rw [show 2 * N - (N - m) = N + m by omega] at this
    exact_mod_cast this
  have h2 : ((N + m).choose m : ℝ) * (m ! : ℝ) * (N ! : ℝ) = ((N + m)! : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial (show m ≤ N + m by omega)
    rw [Nat.add_sub_cancel] at this
    exact_mod_cast this
  have h3 : ((2 * N).choose N : ℝ) * (N ! : ℝ) * (N ! : ℝ) = ((2 * N)! : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial (show N ≤ 2 * N by omega)
    rw [show 2 * N - N = N by omega] at this
    exact_mod_cast this
  have h4 : (N.choose m : ℝ) * (m ! : ℝ) * ((N - m)! : ℝ) = (N ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm
  have hne1 : ((N - m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (N - m).factorial_ne_zero
  have hne3 : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hne4 : (N ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
  have hLHS' : ((2 * N).choose (N - m) : ℝ) * ((N + m).choose m : ℝ) *
      (((N - m)! : ℝ) * (m ! : ℝ) * (N ! : ℝ)) = ((2 * N)! : ℝ) := by
    calc ((2 * N).choose (N - m) : ℝ) * ((N + m).choose m : ℝ) *
          (((N - m)! : ℝ) * (m ! : ℝ) * (N ! : ℝ))
        = ((2 * N).choose (N - m) : ℝ) * ((N - m)! : ℝ) *
            (((N + m).choose m : ℝ) * (m ! : ℝ) * (N ! : ℝ)) := by ring
      _ = ((2 * N).choose (N - m) : ℝ) * ((N - m)! : ℝ) * ((N + m)! : ℝ) := by rw [h2]
      _ = ((2 * N)! : ℝ) := h1
  have hRHS' : ((2 * N).choose N : ℝ) * (N.choose m : ℝ) *
      (((N - m)! : ℝ) * (m ! : ℝ) * (N ! : ℝ)) = ((2 * N)! : ℝ) := by
    calc ((2 * N).choose N : ℝ) * (N.choose m : ℝ) *
          (((N - m)! : ℝ) * (m ! : ℝ) * (N ! : ℝ))
        = ((2 * N).choose N : ℝ) * (N ! : ℝ) *
            ((N.choose m : ℝ) * (m ! : ℝ) * ((N - m)! : ℝ)) := by ring
      _ = ((2 * N).choose N : ℝ) * (N ! : ℝ) * (N ! : ℝ) := by rw [h4]
      _ = ((2 * N)! : ℝ) := h3
  exact mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hne1 hne3) hne4)
    (hLHS'.trans hRHS'.symm)

/-- **Base case `k = 0`** on `[0, 1]`:
`A^2_{n,0,[0,1]}(x) = (x - x^2)^{2n - 1} / (((n - 1)!)^2 (2n - 1))` for `n ≥ 1` and `x ∈ [0, 1]`. -/
theorem pointConstSqUnit_zero_right {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    pointConstSqUnit n 0 hn x =
      (x - x ^ 2) ^ (2 * n - 1) / ((((n - 1)! : ℝ) ^ 2) * (2 * (n : ℝ) - 1)) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hpos
  · rw [pointConstSqUnit_zero, sq, mul_zero, sub_self, zero_pow (by omega), zero_div]
  · rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · rw [pointConstSqUnit_one, one_pow, sub_self, zero_pow (by omega), zero_div]
    · have hIoo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hpos, hlt⟩
      have hdiag : pointConstSqUnit n 0 hn x = (extremalSplineRightPoly n 0 x).eval x := by
        rw [pointConstSqUnit_eq_extremalSplineDeriv hn hIoo, extremalSplineDeriv_zero,
          extremalSpline_def]
        simp only [le_refl, ↓reduceIte]
        have hd := congrArg (eval x) (extremalSplineRightPoly_sub_leftPoly hn x)
        simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C, sub_self,
          zero_pow (by omega : 2 * n - 1 - 0 ≠ 0), mul_zero, sub_eq_zero] at hd
        exact hd.symm
      rw [hdiag]
      cases n with
      | zero => exact absurd hn (lt_irrefl 0)
      | succ N =>
        rw [extremalSplineRightPoly_def, extremalSplinePoly_def, eval_mul, eval_mul, eval_C,
          eval_pow, eval_sub, eval_one, eval_X, eval_finsetSum]
        simp only [Nat.add_sub_cancel, Nat.sub_zero, eval_mul, eval_C, eval_pow, eval_X,
          eval_finsetSum, show 2 * (N + 1) - 1 = 2 * N + 1 by omega]
        have hinner_pad : ∀ l ∈ Finset.range (N + 1),
            (-1 : ℝ) ^ (N - l) * ((2 * N + 1).choose (N - l) : ℝ) * x ^ l * x ^ (N - l) *
              ∑ m ∈ Finset.range (l + 1), ((N + m).choose m : ℝ) * x ^ m =
            ∑ m ∈ Finset.range (N + 1),
              if m ≤ l then
                x ^ N * (((N + m).choose m : ℝ) * x ^ m) *
                  ((-1 : ℝ) ^ (N - l) * ((2 * N + 1).choose (N - l) : ℝ))
              else 0 := by
          intro l hl
          simp only [Finset.mem_range] at hl
          have hxN : x ^ l * x ^ (N - l) = x ^ N := by
            rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp hl)]
          have hsum_eq : ∑ m ∈ Finset.range (l + 1), ((N + m).choose m : ℝ) * x ^ m =
              ∑ m ∈ Finset.range (N + 1),
                if m ≤ l then ((N + m).choose m : ℝ) * x ^ m else 0 := by
            rw [← Finset.sum_filter]
            congr 1
            ext m
            simp only [Finset.mem_range, Finset.mem_filter]
            omega
          rw [hsum_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          split_ifs
          · linear_combination
              (-1 : ℝ) ^ (N - l) * ((2 * N + 1).choose (N - l) : ℝ) *
                (((N + m).choose m : ℝ) * x ^ m) * hxN
          · ring
        have hpoly_val : (∑ l ∈ Finset.range (N + 1),
            (-1 : ℝ) ^ (N - l) * ((2 * N + 1).choose (N - l) : ℝ) * x ^ l * x ^ (N - l) *
              ∑ m ∈ Finset.range (l + 1), ((N + m).choose m : ℝ) * x ^ m) =
            x ^ N * ((2 * N).choose N : ℝ) * (-1 : ℝ) ^ N * (1 - x) ^ N := by
          rw [Finset.sum_congr rfl hinner_pad, Finset.sum_comm]
          have hterm_m : ∀ m ∈ Finset.range (N + 1),
              (∑ l ∈ Finset.range (N + 1),
                if m ≤ l then
                  x ^ N * (((N + m).choose m : ℝ) * x ^ m) *
                    ((-1 : ℝ) ^ (N - l) * ((2 * N + 1).choose (N - l) : ℝ))
                else 0) =
              x ^ N * ((2 * N).choose N : ℝ) * (-1 : ℝ) ^ N *
                ((-x) ^ m * (1 : ℝ) ^ (N - m) * (N.choose m : ℝ)) := by
            intro m hm
            simp only [Finset.mem_range] at hm
            have hmN : m ≤ N := Nat.lt_succ_iff.mp hm
            rw [← Finset.sum_filter, ← Finset.mul_sum]
            have hbij : (∑ l ∈ (Finset.range (N + 1)).filter (m ≤ ·),
                (-1 : ℝ) ^ (N - l) * ((2 * N + 1).choose (N - l) : ℝ)) =
                ∑ j ∈ Finset.range (N - m + 1), (-1 : ℝ) ^ j * ((2 * N + 1).choose j : ℝ) := by
              refine Finset.sum_nbij (fun l ↦ N - l) ?_ ?_ ?_ ?_
              · intro l hl
                simp only [Finset.mem_filter, Finset.mem_range] at hl ⊢; omega
              · intro l₁ hl₁ l₂ hl₂ heq
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hl₁ hl₂
                dsimp only at heq
                omega
              · intro j hj
                simp only [Finset.mem_coe, Finset.mem_range] at hj
                refine ⟨N - j, ?_, ?_⟩
                · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]; omega
                · dsimp only; omega
              · intro _ _; rfl
            rw [hbij, alt_binom_sum (2 * N) (N - m)]
            have hbin := choose_two_mul_choose_eq N m hmN
            have hsign : (-1 : ℝ) ^ (N - m) = (-1 : ℝ) ^ N * (-1 : ℝ) ^ m := by
              rw [← pow_add, show N + m = (N - m) + 2 * m by omega, pow_add, pow_mul, neg_one_sq,
                one_pow, mul_one]
            rw [show (-x : ℝ) = (-1 : ℝ) * x by ring, mul_pow, one_pow, mul_one, hsign]
            linear_combination x ^ N * (-1 : ℝ) ^ N * (-1 : ℝ) ^ m * x ^ m * hbin
          rw [Finset.sum_congr rfl hterm_m, ← Finset.mul_sum, ← add_pow (-x) 1 N,
            show -x + 1 = 1 - x by ring]
        rw [hpoly_val]
        have hchooseN : ((2 * N).choose N : ℝ) * (N ! : ℝ) ^ 2 = ((2 * N)! : ℝ) := by
          have := Nat.choose_mul_factorial_mul_factorial (show N ≤ 2 * N by omega)
          rw [show 2 * N - N = N by omega, mul_assoc] at this
          rw [sq]
          exact_mod_cast this
        have hfac : ((2 * N + 1)! : ℝ) = (2 * (N : ℝ) + 1) * ((2 * N)! : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hpowx : x ^ (N + 1) * (1 - x) ^ (N + 1) * (x ^ N * (1 - x) ^ N) =
            (x - x ^ 2) ^ (2 * N + 1) := by
          rw [show x - x ^ 2 = x * (1 - x) by ring, mul_pow,
            show 2 * N + 1 = (N + 1) + N by omega, pow_add, pow_add]; ring
        have hne2 : (N ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
        have hneC : ((2 * N).choose N : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
        have hsignN : (-1 : ℝ) ^ N * (-1 : ℝ) ^ N = 1 := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
        rw [show 2 * ((N + 1 : ℕ) : ℝ) - 1 = 2 * (N : ℝ) + 1 by push_cast; ring]
        have hne3' : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
        calc (-1 : ℝ) ^ N / ((2 * N + 1)! : ℝ) * x ^ (N + 1) * (1 - x) ^ (N + 1) *
              (x ^ N * ((2 * N).choose N : ℝ) * (-1 : ℝ) ^ N * (1 - x) ^ N)
            = ((-1 : ℝ) ^ N * (-1 : ℝ) ^ N) * (((2 * N).choose N : ℝ) / ((2 * N + 1)! : ℝ)) *
                (x ^ (N + 1) * (1 - x) ^ (N + 1) * (x ^ N * (1 - x) ^ N)) := by ring
          _ = (((2 * N).choose N : ℝ) / ((2 * N + 1)! : ℝ)) * (x - x ^ 2) ^ (2 * N + 1) := by
              rw [hsignN, one_mul, hpowx]
          _ = (x - x ^ 2) ^ (2 * N + 1) / ((N ! : ℝ) ^ 2 * (2 * (N : ℝ) + 1)) := by
              rw [hfac, ← hchooseN]
              field_simp [hne2, hne3', hneC]

end BaseCaseKZero

section FundamentalRecurrence

private lemma poly_memLp_Ioo' (P : ℝ[X]) :
    MemLp (fun x ↦ P.eval x) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn P.continuous.continuousOn
  refine MemLp.of_bound P.continuous.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hC x (Ioo_subset_Icc_self hx)

private lemma intervalIntegrable_lp_mul_unit
    (f g : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    IntervalIntegrable (fun s ↦ (f : ℝ → ℝ) s * (g : ℝ → ℝ) s) volume 0 1 := by
  have hmul : IntegrableOn (fun s ↦ (f : ℝ → ℝ) s * (g : ℝ → ℝ) s) (Set.Ioo 0 1) volume :=
    (Lp.memLp f).integrable_mul (Lp.memLp g)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
    (hmul.congr_set_ae Ioo_ae_eq_Ioc.symm)

private theorem exists_legendreUnitSobolev {n : ℕ} (hn : 1 ≤ n) :
    ∃ e : TauCeti.Wkp0 volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n,
      (∀ (j : ℕ) (hj : j < n) (t : Set.Icc (0 : ℝ) 1),
        TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) j hj
          (e : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n) t =
          (legendreUnitDeriv n j).eval t.1) ∧
      (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n e : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
        fun x ↦ (legendreUnit n).eval x := by
  have h := TauCeti.Wkp0.exists_of_hasWeakLineDerivOn (by norm_num : (0 : ℝ) < 1)
    (p := 2) (by norm_num) hn
    (F := fun j x ↦ (legendreUnitDeriv n j).eval x)
    (g := fun x ↦ (legendreUnitDeriv n n).eval x)
    (fun j _ ↦ (legendreUnitDeriv n j).continuous.continuousOn)
    (fun j hj ↦ legendreUnitDeriv_eval_zero_of_lt hj)
    (fun j hj ↦ legendreUnitDeriv_eval_one_of_lt hj)
    (fun j _ ↦ TauCeti.HasWeakLineDerivOn.of_continuousOn_Ioo zero_le_one
      (legendreUnitDeriv n j).continuous.continuousOn
      (fun x _ ↦ hasDerivAt_eval_legendreUnitDeriv n j x)
      ((poly_memLp_Ioo' _).integrable (by norm_num)))
    (TauCeti.HasWeakLineDerivOn.of_continuousOn_Ioo zero_le_one
      (legendreUnitDeriv n (n - 1)).continuous.continuousOn
      (fun x _ ↦ by
        have hd := hasDerivAt_eval_legendreUnitDeriv n (n - 1) x
        rwa [Nat.sub_add_cancel hn] at hd)
      ((poly_memLp_Ioo' _).integrable (by norm_num)))
    (poly_memLp_Ioo' (legendreUnitDeriv n n))
  rcases h with ⟨e, hrep, htop⟩
  refine ⟨e, hrep, htop.trans (Eventually.of_forall fun x ↦ ?_)⟩
  rw [legendreUnit_eq_rodrigues, legendreUnitDeriv_def]

private theorem exists_antideriv_wkp0 {n : ℕ} (hn : 1 ≤ n)
    (w : TauCeti.Wkp0 volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)
    (hint0 : ∫ s in (0 : ℝ)..1,
      TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) (p := 2) (n := n) 0 (by omega)
        (w : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)
        (Set.projIcc 0 1 zero_le_one s) = 0) :
    ∃ W : TauCeti.Wkp0 volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 (n + 1),
      (∀ (j : ℕ) (hj : j < n) (t : Set.Icc (0 : ℝ) 1),
        TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) (j + 1) (Nat.succ_lt_succ hj)
          (W : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 (n + 1)) t =
          TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) j hj
            (w : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n) t) ∧
      (TauCeti.Wkp0.intervalTopDerivL 0 1 2 (n + 1) W : ℝ → ℝ)
        =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
        (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n w : ℝ → ℝ) := by
  have h0n : 0 < n := by omega
  let w0 : ℝ → ℝ := fun s ↦
    TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) (p := 2) (n := n) 0 h0n
      (w : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)
      (Set.projIcc 0 1 zero_le_one s)
  have hw0_cont : Continuous w0 :=
    (TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) (p := 2) (n := n) 0 h0n
      (w : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)).continuous.comp
      continuous_projIcc
  let f : ℕ → ℝ → ℝ := fun j t ↦
    match j with
    | 0 => ∫ s in (0 : ℝ)..t, w0 s
    | m + 1 =>
        if hm : m < n then
          TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) (p := 2) (n := n) m hm
            (w : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)
            (Set.projIcc 0 1 zero_le_one t)
        else (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n w : ℝ → ℝ) t
  have hf_cont : ∀ j < n + 1, ContinuousOn (f j) (Set.Icc (0 : ℝ) 1) := by
    intro j hj
    cases j with
    | zero =>
      exact (intervalIntegral.continuous_primitive (fun a b ↦ hw0_cont.intervalIntegrable a b)
        0).continuousOn
    | succ m =>
      have hm : m < n := Nat.lt_of_succ_lt_succ hj
      have heq : f (m + 1) = fun t ↦
          TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) (p := 2) (n := n) m hm
            (w : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)
            (Set.projIcc 0 1 zero_le_one t) := by
        ext t; simp only [f, hm, ↓reduceDIte]
      rw [heq]
      exact ((TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) (p := 2) (n := n) m hm
        (w : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)).continuous.comp
        continuous_projIcc).continuousOn
  have hf0 : ∀ j < n + 1, f j 0 = 0 := by
    intro j hj
    cases j with
    | zero => exact intervalIntegral.integral_same
    | succ m =>
      have hm : m < n := Nat.lt_of_succ_lt_succ hj
      simp only [f, hm, ↓reduceDIte, Set.projIcc_left]
      exact TauCeti.Wkp0.intervalDerivRepL_left_eq_zero (by norm_num : (0 : ℝ) < 1) m hm w
  have hf1 : ∀ j < n + 1, f j 1 = 0 := by
    intro j hj
    cases j with
    | zero => exact hint0
    | succ m =>
      have hm : m < n := Nat.lt_of_succ_lt_succ hj
      simp only [f, hm, ↓reduceDIte, Set.projIcc_right]
      exact TauCeti.Wkp0.intervalDerivRepL_right_eq_zero (by norm_num : (0 : ℝ) < 1) m hm w
  have hwd : ∀ j, j + 1 < n + 1 →
      TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ (f j) (f (j + 1)) 1 := by
    intro j hj
    have hj' : j < n := Nat.lt_of_succ_lt_succ hj
    cases j with
    | zero =>
      have heq1 : f 1 = w0 := by
        ext s; simp only [f, w0, h0n, ↓reduceDIte]
      rw [heq1]
      exact TauCeti.hasWeakLineDerivOn_intervalIntegral_left
        (hw0_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    | succ m =>
      have hm1 : m + 1 < n := hj'
      have hm : m < n := Nat.lt_of_succ_lt hm1
      have heq1 : f (m + 1) = fun t ↦
          TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) (p := 2) (n := n) m hm
            (w : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)
            (Set.projIcc 0 1 zero_le_one t) := by
        ext t; simp only [f, hm, ↓reduceDIte]
      have heq2 : f (m + 2) = fun t ↦
          TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) (p := 2) (n := n) (m + 1) hm1
            (w : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)
            (Set.projIcc 0 1 zero_le_one t) := by
        ext t; simp only [f, hm1, ↓reduceDIte]
      rw [heq1, heq2]
      refine TauCeti.HasWeakLineDerivOn.of_continuousOn_Ioo zero_le_one
        (((TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) (p := 2) (n := n) m hm
          (w : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)).continuous.comp
          continuous_projIcc).continuousOn)
        (fun x hx ↦ ?_)
        (((TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) (p := 2) (n := n) (m + 1) hm1
          (w : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)).continuous.comp
          continuous_projIcc).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      simpa only [Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hx)] using
        TauCeti.Wkp.hasDerivAt_intervalDerivRepL (by norm_num : (0 : ℝ) < 1) hm1
          (w : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n) hx
  have hwd_top :
      TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
        (f n) (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n w : ℝ → ℝ) 1 := by
    have hbase := TauCeti.hasWeakLineDerivOn_intervalIntegral_left (a := (0 : ℝ)) (b := 1)
      (u' := (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n w : ℝ → ℝ))
      ((Lp.memLp (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n w)).integrable (by norm_num))
    refine hbase.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    cases n with
    | zero => exact absurd hn (by omega)
    | succ m =>
      simp only [f, Nat.lt_succ_self m, ↓reduceDIte,
        Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht)]
      have hftc := TauCeti.Wkp.integral_intervalTopDerivL_eq_sub (by norm_num : (0 : ℝ) < 1)
        (by omega : 1 ≤ m + 1) (w : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 (m + 1))
        ⟨0, left_mem_Icc.2 zero_le_one⟩ ⟨t, Ioo_subset_Icc_self ht⟩
      have h0 := TauCeti.Wkp0.intervalDerivRepL_left_eq_zero (by norm_num : (0 : ℝ) < 1)
        (m + 1 - 1) (Nat.sub_lt (by omega) zero_lt_one) w
      rw [h0, sub_zero] at hftc
      rw [TauCeti.Wkp0.intervalTopDerivL_apply]
      simpa only [Nat.add_sub_cancel] using hftc
  have hmemLp : MemLp (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n w : ℝ → ℝ) 2
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    Lp.memLp (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n w)
  rcases TauCeti.Wkp0.exists_of_hasWeakLineDerivOn (by norm_num : (0 : ℝ) < 1) (p := 2)
      (by norm_num) (by omega : 1 ≤ n + 1) hf_cont hf0 hf1 hwd
      (by simpa only [Nat.add_sub_cancel] using hwd_top) hmemLp with ⟨W, hWrep, hWtop⟩
  refine ⟨W, fun j hj t ↦ ?_, hWtop⟩
  have h := hWrep (j + 1) (Nat.succ_lt_succ hj) t
  simpa only [f, hj, ↓reduceDIte, Set.projIcc_of_mem zero_le_one t.2] using h

private lemma lp_norm_sub_sq_unit (f g : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) (c : ℝ) :
    ‖f - c • g‖ ^ 2 =
      ‖f‖ ^ 2 - 2 * c * (∫ x in (0 : ℝ)..1, (f : ℝ → ℝ) x * (g : ℝ → ℝ) x) + c ^ 2 * ‖g‖ ^ 2 := by
  have hnorm : ∀ h : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ‖h‖ ^ 2 = ∫ x in (0 : ℝ)..1, (h : ℝ → ℝ) x ^ 2 := fun h ↦ by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    exact intervalIntegral.integral_congr fun x _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [hnorm (f - c • g), hnorm f, hnorm g]
  have hae : (fun x ↦ ((f - c • g : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) : ℝ → ℝ) x ^ 2)
      =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun x ↦ (f : ℝ → ℝ) x ^ 2 - 2 * c * ((f : ℝ → ℝ) x * (g : ℝ → ℝ) x) +
        c ^ 2 * ((g : ℝ → ℝ) x ^ 2) := by
    filter_upwards [Lp.coeFn_sub f (c • g), Lp.coeFn_smul c g] with x hsub hsmul
    rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul]; ring
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    MeasureTheory.integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  have h1 : IntervalIntegrable (fun x ↦ (f : ℝ → ℝ) x ^ 2) volume 0 1 := by
    simpa only [sq] using intervalIntegrable_lp_mul_unit f f
  have h2 : IntervalIntegrable (fun x ↦ 2 * c * ((f : ℝ → ℝ) x * (g : ℝ → ℝ) x)) volume 0 1 :=
    (intervalIntegrable_lp_mul_unit f g).const_mul (2 * c)
  have h3 : IntervalIntegrable (fun x ↦ c ^ 2 * ((g : ℝ → ℝ) x ^ 2)) volume 0 1 := by
    have hsq : (fun x ↦ c ^ 2 * ((g : ℝ → ℝ) x ^ 2)) =
        fun x ↦ c ^ 2 * ((g : ℝ → ℝ) x * (g : ℝ → ℝ) x) := funext fun x ↦ by ring
    rw [hsq]; exact (intervalIntegrable_lp_mul_unit g g).const_mul (c ^ 2)
  rw [intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private lemma lp_cs_unit (f g : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    |∫ x in (0 : ℝ)..1, (f : ℝ → ℝ) x * (g : ℝ → ℝ) x| ≤ ‖f‖ * ‖g‖ := by
  by_cases hg : ‖g‖ = 0
  · have hg0 : g = 0 := norm_eq_zero.mp hg
    subst hg0
    have hzero : ∫ x in (0 : ℝ)..1,
        (f : ℝ → ℝ) x * ((0 : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) : ℝ → ℝ) x = 0 := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))] with x hx
      rw [hx, Pi.zero_apply, mul_zero]
    rw [hzero, abs_zero, norm_zero, mul_zero]
  · have hgpos : 0 < ‖g‖ ^ 2 := pow_pos (lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg)) 2
    set I := ∫ x in (0 : ℝ)..1, (f : ℝ → ℝ) x * (g : ℝ → ℝ) x
    have h0 : 0 ≤ ‖f - (I / ‖g‖ ^ 2) • g‖ ^ 2 := sq_nonneg _
    rw [lp_norm_sub_sq_unit f g (I / ‖g‖ ^ 2)] at h0
    have hsq : I ^ 2 ≤ (‖f‖ * ‖g‖) ^ 2 := by
      have hcalc : ‖f‖ ^ 2 - 2 * (I / ‖g‖ ^ 2) * I + (I / ‖g‖ ^ 2) ^ 2 * ‖g‖ ^ 2 =
          (‖f‖ ^ 2 * ‖g‖ ^ 2 - I ^ 2) / ‖g‖ ^ 2 := by field_simp [ne_of_gt hgpos]; ring
      rw [hcalc] at h0
      have hnum : 0 ≤ ‖f‖ ^ 2 * ‖g‖ ^ 2 - I ^ 2 :=
        (div_nonneg_iff.mp h0).resolve_right (fun h ↦ not_lt.mpr h.2 hgpos) |>.1
      nlinarith
    exact abs_le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg f) (norm_nonneg g))

/-- **Fundamental Legendre recurrence on `[0, 1]`**:
`A^2_{n+1,k+1,[0,1]}(x) = A^2_{n,k,[0,1]}(x) - (2n + 1) (P_n^{(k - n)}(x))^2`
for `k < n` and `x ∈ [0, 1]`. -/
theorem pointConstSqUnit_succ {n k : ℕ} (hk : k < n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    pointConstSqUnit (n + 1) (k + 1) (Nat.succ_lt_succ hk) x =
      pointConstSqUnit n k hk x - (2 * (n : ℝ) + 1) * ((legendreUnitDeriv n k).eval x) ^ 2 := by
  rcases eq_or_lt_of_le hx.1 with rfl | hpos
  · rw [pointConstSqUnit_zero, pointConstSqUnit_zero, legendreUnitDeriv_eval_zero_of_lt hk]
    ring
  · rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · rw [pointConstSqUnit_one, pointConstSqUnit_one, legendreUnitDeriv_eval_one_of_lt hk]
      ring
    · have hIoo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hpos, hlt⟩
      have hn1 : 1 ≤ n := by omega
      obtain ⟨e, he_rep, he_top⟩ := exists_legendreUnitSobolev hn1
      set G := extremalSobolev n k hk x hIoo
      set p := (legendreUnitDeriv n k).eval x
      set c := (2 * (n : ℝ) + 1) * p
      set w : TauCeti.Wkp0 volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n := G - c • e
      have he_norm_sq : ‖TauCeti.Wkp0.intervalTopDerivL 0 1 2 n e‖ ^ 2 =
          (2 * (n : ℝ) + 1)⁻¹ := by
        rw [← Lp.integral_norm_sq_eq_norm_sq]
        have hcongr : ∫ s in Set.Ioo (0 : ℝ) 1,
              ‖(TauCeti.Wkp0.intervalTopDerivL 0 1 2 n e : ℝ → ℝ) s‖ ^ 2 =
            ∫ s in Set.Ioo (0 : ℝ) 1, ((legendreUnit n).eval s) ^ 2 := by
          refine MeasureTheory.integral_congr_ae (he_top.mono fun s hs ↦ ?_)
          dsimp only at hs ⊢
          rw [hs, Real.norm_eq_abs, sq_abs]
        rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
          integral_legendreUnit_sq, one_div]
      have hGe_int : ∫ s in (0 : ℝ)..1,
            (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n G : ℝ → ℝ) s *
              (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n e : ℝ → ℝ) s = p := by
        have hcomm : ∫ s in (0 : ℝ)..1,
              (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n G : ℝ → ℝ) s *
                (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n e : ℝ → ℝ) s =
            ∫ s in (0 : ℝ)..1,
              (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n e : ℝ → ℝ) s *
                (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n G : ℝ → ℝ) s :=
          intervalIntegral.integral_congr fun s _ ↦ mul_comm _ _
        rw [hcomm, integral_intervalTopDerivL_mul_extremalSobolev_eq hk hIoo e,
          he_rep k hk ⟨x, Ioo_subset_Icc_self hIoo⟩]
      have hw_norm_sq : ‖TauCeti.Wkp0.intervalTopDerivL 0 1 2 n w‖ ^ 2 =
          pointConstSqUnit n k hk x - (2 * (n : ℝ) + 1) * p ^ 2 := by
        have hmap : TauCeti.Wkp0.intervalTopDerivL 0 1 2 n w =
            TauCeti.Wkp0.intervalTopDerivL 0 1 2 n G -
              c • TauCeti.Wkp0.intervalTopDerivL 0 1 2 n e := by
          dsimp only [w]; rw [map_sub, map_smul]
        rw [hmap, lp_norm_sub_sq_unit, hGe_int, he_norm_sq,
          ← pointConstSqUnit_eq_norm_extremalSobolev_sq hk hIoo]
        dsimp only [c]
        have h2n : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
        field_simp [h2n]; ring
      have hw_orth_P : ∫ s in (0 : ℝ)..1,
            (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n w : ℝ → ℝ) s *
              (legendreUnit n).eval s = 0 := by
        have hcongr : ∫ s in (0 : ℝ)..1,
              (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n w : ℝ → ℝ) s *
                (legendreUnit n).eval s =
            ∫ s in (0 : ℝ)..1,
              (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n w : ℝ → ℝ) s *
                (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n e : ℝ → ℝ) s := by
          rw [intervalIntegral.integral_of_le zero_le_one,
            intervalIntegral.integral_of_le zero_le_one,
            integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
          refine MeasureTheory.integral_congr_ae (he_top.mono fun s hs ↦ ?_)
          dsimp only at hs ⊢
          rw [hs]
        rw [hcongr]
        have hmap : TauCeti.Wkp0.intervalTopDerivL 0 1 2 n w =
            TauCeti.Wkp0.intervalTopDerivL 0 1 2 n G -
              c • TauCeti.Wkp0.intervalTopDerivL 0 1 2 n e := by
          dsimp only [w]; rw [map_sub, map_smul]
        have hae_sub : (fun s ↦ (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n w : ℝ → ℝ) s *
              (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n e : ℝ → ℝ) s)
            =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
            fun s ↦
              (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n G : ℝ → ℝ) s *
                (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n e : ℝ → ℝ) s -
              c * ((TauCeti.Wkp0.intervalTopDerivL 0 1 2 n e : ℝ → ℝ) s *
                (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n e : ℝ → ℝ) s) := by
          filter_upwards [Lp.coeFn_sub (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n G)
                (c • TauCeti.Wkp0.intervalTopDerivL 0 1 2 n e),
              Lp.coeFn_smul c (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n e)] with s hsub hsmul
          rw [hmap, hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul]; ring
        have hint1 := intervalIntegrable_lp_mul_unit
          (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n G) (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n e)
        have hint2 := (intervalIntegrable_lp_mul_unit
          (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n e)
          (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n e)).const_mul c
        rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
          MeasureTheory.integral_congr_ae hae_sub, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul, hGe_int]
        have hee : ∫ s in (0 : ℝ)..1,
              (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n e : ℝ → ℝ) s *
                (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n e : ℝ → ℝ) s = (2 * (n : ℝ) + 1)⁻¹ := by
          rw [← he_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le zero_le_one]
          exact intervalIntegral.integral_congr fun s _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
        rw [hee]; dsimp only [c]
        have h2n : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
        field_simp [h2n]; ring
      have hw_int0 : ∫ s in (0 : ℝ)..1,
            TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) (p := 2) (n := n) 0 (by omega)
              (w : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)
              (Set.projIcc 0 1 zero_le_one s) = 0 := by
        set lc := (legendreUnit n).leadingCoeff
        have hlc : lc ≠ 0 := leadingCoeff_ne_zero.mpr (legendreUnit_ne_zero n)
        let Q : ℝ[X] := X ^ n - C lc⁻¹ * legendreUnit n
        have hdegQ : Q.degree < n := by
          have hPdeg : (legendreUnit n).natDegree = n := natDegree_legendreUnit n
          have hCdeg : (C lc⁻¹ * legendreUnit n).natDegree = n := by
            rw [natDegree_C_mul (inv_ne_zero hlc), hPdeg]
          have hcoeff : Q.coeff n = 0 := by
            have hln : (legendreUnit n).coeff n = lc :=
              (congrArg (legendreUnit n).coeff hPdeg.symm).trans (coeff_natDegree)
            rw [coeff_sub, coeff_X_pow_self, coeff_C_mul, hln, inv_mul_cancel₀ hlc, sub_self]
          have hle : Q.natDegree ≤ n :=
            (natDegree_sub_le _ _).trans (max_le (by simp) hCdeg.le)
          by_cases hQ0 : Q = 0
          · rw [hQ0, degree_zero]; exact WithBot.bot_lt_coe n
          · rw [degree_eq_natDegree hQ0, Nat.cast_lt]
            refine lt_of_le_of_ne hle fun heq ↦ ?_
            exact leadingCoeff_ne_zero.mpr hQ0 (by rw [leadingCoeff, heq, hcoeff])
        have hQ_orth := TauCeti.Wkp0.integral_intervalTopDerivL_mul_poly_eq_zero
          (by norm_num : (0 : ℝ) < 1) (p := 2) n w hdegQ
        have hXn_zero : ∫ s in (0 : ℝ)..1,
              (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n w : ℝ → ℝ) s * s ^ n = 0 := by
          have hdecomp : ∀ s : ℝ,
              (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n w : ℝ → ℝ) s * s ^ n =
                (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n w : ℝ → ℝ) s * Q.eval s +
                  lc⁻¹ * ((TauCeti.Wkp0.intervalTopDerivL 0 1 2 n w : ℝ → ℝ) s *
                    (legendreUnit n).eval s) := fun s ↦ by
            simp only [Q, eval_sub, eval_pow, eval_X, eval_mul, eval_C]; ring
          have hint_p : ∀ P : ℝ[X], IntervalIntegrable
              (fun s ↦ (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n w : ℝ → ℝ) s * P.eval s)
              volume 0 1 := fun P ↦ by
            have hmul : IntegrableOn
                (fun s ↦ (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n w : ℝ → ℝ) s * P.eval s)
                (Set.Ioo 0 1) volume :=
              (Lp.memLp (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n w)).integrable_mul
                (poly_memLp_Ioo' P)
            exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
              (hmul.congr_set_ae Ioo_ae_eq_Ioc.symm)
          rw [intervalIntegral.integral_congr fun s _ ↦ hdecomp s,
            intervalIntegral.integral_add (hint_p Q) ((hint_p (legendreUnit n)).const_mul lc⁻¹),
            intervalIntegral.integral_const_mul, hQ_orth, hw_orth_P, mul_zero, add_zero]
        have hibp := TauCeti.Wkp0.integral_intervalTopDerivL_mul_iteratedDeriv_eq
          (by norm_num : (0 : ℝ) < 1) (p := 2) n w (v := fun s ↦ s ^ n)
          ((contDiff_id.pow n).of_le le_top).contDiffOn
        have hiter_poly : ∀ (m : ℕ) (P : ℝ[X]) (t : ℝ),
            iteratedDeriv m (fun y : ℝ ↦ P.eval y) t = (derivative^[m] P).eval t := by
          intro m
          induction m with
          | zero => intro P t; rfl
          | succ m ih =>
            intro P t
            rw [iteratedDeriv_succ, Function.iterate_succ_apply']
            have hfun : iteratedDeriv m (fun y : ℝ ↦ P.eval y) =
                fun y : ℝ ↦ (derivative^[m] P).eval y := funext fun y ↦ ih P y
            rw [hfun]
            exact ((derivative^[m] P).hasDerivAt t).deriv
        have hiter : ∀ s : ℝ, iteratedDeriv n (fun t : ℝ ↦ t ^ n) s = (n ! : ℝ) := fun s ↦ by
          have hpoly : (fun t : ℝ ↦ t ^ n) = fun t : ℝ ↦ (X ^ n : ℝ[X]).eval t :=
            funext fun t ↦ by simp
          rw [hpoly, hiter_poly]
          have hder : derivative^[n] (X ^ n : ℝ[X]) = C (n ! : ℝ) := by
            have := iterate_derivative_X_pow_eq_C_mul (R := ℝ) n n
            simpa [Nat.descFactorial_self] using this
          rw [hder, eval_C]
        have hibp' : ∫ s in (0 : ℝ)..1,
              (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n w : ℝ → ℝ) s * s ^ n =
            (-1 : ℝ) ^ n * (n ! : ℝ) *
              ∫ s in (0 : ℝ)..1,
                TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) (p := 2) (n := n) 0
                  (by omega) (w : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)
                  (Set.projIcc 0 1 zero_le_one s) := by
          have hval : ∫ s in (0 : ℝ)..1,
                (TauCeti.Wkp.value n
                  (w : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n) : ℝ → ℝ) s *
                  iteratedDeriv n (fun t : ℝ ↦ t ^ n) s =
              (n ! : ℝ) * ∫ s in (0 : ℝ)..1,
                TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) (p := 2) (n := n) 0
                  (by omega) (w : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)
                  (Set.projIcc 0 1 zero_le_one s) := by
            have hae := TauCeti.Wkp.value_ae_eq_intervalDerivRepL_zero (n := n)
              (by norm_num : (0 : ℝ) < 1) (by omega : 0 < n)
              (w : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)
            rw [intervalIntegral.integral_of_le zero_le_one,
              intervalIntegral.integral_of_le zero_le_one,
              integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
              ← MeasureTheory.integral_const_mul]
            refine MeasureTheory.integral_congr_ae (hae.mono fun s hs ↦ ?_)
            dsimp only at hs ⊢
            rw [hiter, hs, mul_comm]
          rw [hibp, hval, mul_assoc]
        rw [hXn_zero] at hibp'
        exact (mul_eq_zero.mp hibp'.symm).resolve_left
          (mul_ne_zero (pow_ne_zero n (by norm_num)) (Nat.cast_ne_zero.mpr n.factorial_ne_zero))
      obtain ⟨W, hW_rep, hW_top⟩ := exists_antideriv_wkp0 hn1 w hw_int0
      have hW_norm : ‖TauCeti.Wkp0.intervalTopDerivL 0 1 2 (n + 1) W‖ =
          ‖TauCeti.Wkp0.intervalTopDerivL 0 1 2 n w‖ := by
        have hEq : TauCeti.Wkp0.intervalTopDerivL 0 1 2 (n + 1) W =
            TauCeti.Wkp0.intervalTopDerivL 0 1 2 n w := Lp.ext hW_top
        rw [hEq]
      have hupper : pointConstSqUnit (n + 1) (k + 1) (Nat.succ_lt_succ hk) x ≤
          ‖TauCeti.Wkp0.intervalTopDerivL 0 1 2 n w‖ ^ 2 := by
        set G1 := extremalSobolev (n + 1) (k + 1) (Nat.succ_lt_succ hk) x hIoo
        set u := TauCeti.Wkp0.intervalDerivL 0 1 2 n G1
        have hu_coe : (u : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n) =
            TauCeti.Wkp.intervalDerivL 0 1 2 n
              (G1 : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 (n + 1)) :=
          TauCeti.Wkp0.coe_intervalDerivL n G1
        have hT : TauCeti.Wkp0.intervalTopDerivL 0 1 2 n u =
            TauCeti.Wkp0.intervalTopDerivL 0 1 2 (n + 1) G1 := by
          rw [TauCeti.Wkp0.intervalTopDerivL_apply, TauCeti.Wkp0.intervalTopDerivL_apply, hu_coe]
          exact (TauCeti.Wkp.intervalTopDerivL_succ n
            (G1 : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 (n + 1))).symm
        have hR : TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) k hk
              (u : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)
              ⟨x, Ioo_subset_Icc_self hIoo⟩ =
            TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) (k + 1)
              (Nat.succ_lt_succ hk)
              (G1 : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 (n + 1))
              ⟨x, Ioo_subset_Icc_self hIoo⟩ := by
          have hR_eq : TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) k hk
                (u : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n) =
              TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) (k + 1)
                (Nat.succ_lt_succ hk)
                (G1 : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 (n + 1)) := by
            rw [TauCeti.Wkp.intervalDerivRepL_eq_iff]
            have htop_eq : TauCeti.Wkp.intervalTopDerivL 0 1 2 k
                  (TauCeti.Wkp.intervalLowerOrderL 0 1 2 hk.le
                    (u : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)) =
                TauCeti.Wkp.intervalTopDerivL 0 1 2 (k + 1)
                  (TauCeti.Wkp.intervalLowerOrderL 0 1 2 (Nat.succ_lt_succ hk).le
                    (G1 : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 (n + 1))) := by
              rw [← TauCeti.Wkp.value_intervalIteratedDerivL_eq_intervalTopDerivL,
                ← TauCeti.Wkp.value_intervalIteratedDerivL_eq_intervalTopDerivL, hu_coe]
              exact (TauCeti.Wkp.value_intervalIteratedDerivL_succ_right hk.le
                (G1 : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 (n + 1))).symm
            rw [htop_eq]
            exact TauCeti.Wkp.value_ae_eq_intervalDerivRepL (by norm_num : (0 : ℝ) < 1) (k + 1)
              (Nat.succ_lt_succ hk)
              (G1 : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 (n + 1))
          exact congrArg (fun q : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ q ⟨x, Ioo_subset_Icc_self hIoo⟩) hR_eq
        have hu_orth_e : ∫ s in (0 : ℝ)..1,
              (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n u : ℝ → ℝ) s *
                (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n e : ℝ → ℝ) s = 0 := by
          have hcongr : ∫ s in (0 : ℝ)..1,
                (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n u : ℝ → ℝ) s *
                  (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n e : ℝ → ℝ) s =
              ∫ s in (0 : ℝ)..1,
                (TauCeti.Wkp0.intervalTopDerivL 0 1 2 (n + 1) G1 : ℝ → ℝ) s *
                  (legendreUnit n).eval s := by
            rw [hT, intervalIntegral.integral_of_le zero_le_one,
              intervalIntegral.integral_of_le zero_le_one,
              integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
            refine MeasureTheory.integral_congr_ae (he_top.mono fun s hs ↦ ?_)
            dsimp only at hs ⊢
            rw [hs]
          rw [hcongr]
          refine TauCeti.Wkp0.integral_intervalTopDerivL_mul_poly_eq_zero
            (by norm_num : (0 : ℝ) < 1) (p := 2) (n + 1) G1 (Q := legendreUnit n) ?_
          rw [degree_legendreUnit]; exact_mod_cast Nat.lt_succ_self n
        have hu_int_w : ∫ s in (0 : ℝ)..1,
              (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n u : ℝ → ℝ) s *
                (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n w : ℝ → ℝ) s =
            pointConstSqUnit (n + 1) (k + 1) (Nat.succ_lt_succ hk) x := by
          have hmap : TauCeti.Wkp0.intervalTopDerivL 0 1 2 n w =
              TauCeti.Wkp0.intervalTopDerivL 0 1 2 n G -
                c • TauCeti.Wkp0.intervalTopDerivL 0 1 2 n e := by
            dsimp only [w]; rw [map_sub, map_smul]
          have hae_sub : (fun s ↦ (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n u : ℝ → ℝ) s *
                (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n w : ℝ → ℝ) s)
              =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
              fun s ↦
                (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n u : ℝ → ℝ) s *
                  (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n G : ℝ → ℝ) s -
                c * ((TauCeti.Wkp0.intervalTopDerivL 0 1 2 n u : ℝ → ℝ) s *
                  (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n e : ℝ → ℝ) s) := by
            filter_upwards [Lp.coeFn_sub (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n G)
                  (c • TauCeti.Wkp0.intervalTopDerivL 0 1 2 n e),
                Lp.coeFn_smul c (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n e)] with s hsub hsmul
            rw [hmap, hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul]; ring
          have hint1 := intervalIntegrable_lp_mul_unit
            (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n u) (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n G)
          have hint2 := (intervalIntegrable_lp_mul_unit
            (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n u)
            (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n e)).const_mul c
          rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
            MeasureTheory.integral_congr_ae hae_sub, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le zero_le_one,
            intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
            hu_orth_e, mul_zero, sub_zero,
            integral_intervalTopDerivL_mul_extremalSobolev_eq hk hIoo u, hR,
            ← norm_intervalTopDerivL_extremalSobolev_sq_eq (Nat.succ_lt_succ hk) hIoo,
            ← pointConstSqUnit_eq_norm_extremalSobolev_sq (Nat.succ_lt_succ hk) hIoo]
        have hcs := lp_cs_unit (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n u)
          (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n w)
        rw [hu_int_w, hT, abs_of_pos (pointConstSqUnit_pos (Nat.succ_lt_succ hk) hIoo),
          pointConstSqUnit_eq_norm_extremalSobolev_sq (Nat.succ_lt_succ hk) hIoo, sq] at hcs
        have hposG1 := norm_intervalTopDerivL_extremalSobolev_pos (Nat.succ_lt_succ hk) hIoo
        have hle := le_of_mul_le_mul_left hcs hposG1
        rw [pointConstSqUnit_eq_norm_extremalSobolev_sq (Nat.succ_lt_succ hk) hIoo]
        exact pow_le_pow_left₀ hposG1.le hle 2
      have hlower : ‖TauCeti.Wkp0.intervalTopDerivL 0 1 2 n w‖ ^ 2 ≤
          pointConstSqUnit (n + 1) (k + 1) (Nat.succ_lt_succ hk) x := by
        have hW_eval : TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) (k + 1)
              (Nat.succ_lt_succ hk)
              (W : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 (n + 1))
              ⟨x, Ioo_subset_Icc_self hIoo⟩ =
            ‖TauCeti.Wkp0.intervalTopDerivL 0 1 2 n w‖ ^ 2 := by
          rw [hW_rep k hk ⟨x, Ioo_subset_Icc_self hIoo⟩, hw_norm_sq]
          dsimp only [w]
          rw [Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul, ContinuousMap.sub_apply,
            ContinuousMap.smul_apply, smul_eq_mul,
            ← norm_intervalTopDerivL_extremalSobolev_sq_eq hk hIoo,
            ← pointConstSqUnit_eq_norm_extremalSobolev_sq hk hIoo,
            he_rep k hk ⟨x, Ioo_subset_Icc_self hIoo⟩]
          dsimp only [c, p]; ring
        have hle := abs_intervalDerivRepL_le_pointConstUnit (Nat.succ_lt_succ hk) W
          ⟨x, Ioo_subset_Icc_self hIoo⟩
        rw [hW_eval, hW_norm, abs_of_nonneg (sq_nonneg _), sq] at hle
        by_cases hw0 : ‖TauCeti.Wkp0.intervalTopDerivL 0 1 2 n w‖ = 0
        · rw [hw0, sq, zero_mul]
          exact (pointConstSqUnit_pos (Nat.succ_lt_succ hk) hIoo).le
        · have hwpos : 0 < ‖TauCeti.Wkp0.intervalTopDerivL 0 1 2 n w‖ :=
            lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)
          have hlin : ‖TauCeti.Wkp0.intervalTopDerivL 0 1 2 n w‖ ≤
              pointConstUnit (n + 1) (k + 1) (Nat.succ_lt_succ hk) x :=
            le_of_mul_le_mul_right hle hwpos
          rw [pointConstSqUnit_def]
          exact pow_le_pow_left₀ hwpos.le hlin 2
      rw [le_antisymm hupper hlower, hw_norm_sq]

/-- **Fundamental Legendre recurrence on `[-1, 1]`**:
`A^2_{n+1,k+1,[-1,1]}(y) = A^2_{n,k,[-1,1]}(y) - (n + 1/2) (P_{n,[-1,1]}^{(k - n)}(y))^2`
for `k < n` and `y ∈ [-1, 1]`. -/
theorem pointConstSqIcc_succ {n k : ℕ} (hk : k < n) {y : ℝ}
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    pointConstSqIcc (n + 1) (k + 1) (Nat.succ_lt_succ hk) y =
      pointConstSqIcc n k hk y - ((n : ℝ) + 1 / 2) * ((legendreIccDeriv n k).eval y) ^ 2 := by
  set x := (y + 1) / 2
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp only [x]; linarith [hy.1],
    by dsimp only [x]; linarith [hy.2]⟩
  have hy_eq : 2 * x - 1 = y := by dsimp only [x]; ring
  rw [← hy_eq, pointConstSqIcc_two_mul_sub_one (Nat.succ_lt_succ hk) hx,
    pointConstSqIcc_two_mul_sub_one hk hx,
    pointConstSqUnit_succ hk hx, legendreIccDeriv_eval_two_mul_sub_one hk.le x]
  have hexp : 2 * (n + 1) - 2 * (k + 1) - 1 = 2 * n - 2 * k - 1 := by omega
  have hpow : (2 : ℝ) ^ (2 * n - 2 * k - 1) * 2 = ((2 : ℝ) ^ (n - k)) ^ 2 := by
    rw [← pow_succ, ← pow_mul, show 2 * n - 2 * k - 1 + 1 = (n - k) * 2 by omega]
  rw [hexp, mul_sub, mul_pow]
  linear_combination -((n : ℝ) + 1 / 2) * ((legendreUnitDeriv n k).eval x) ^ 2 * hpow

/-- **Explicit formula for `k = 1` on `[0, 1]`**:
for `2 ≤ n` and `x ∈ [0, 1]`, writing `t = x^2 - x`,
`A^2_{n,1,[0,1]}(x) = (-t^{2n - 3} / (((n - 1)!)^2 (2n - 3))) ((2n - 1)(2n - 3) t + (n - 1)^2)`. -/
theorem pointConstSqUnit_one_right {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    pointConstSqUnit n 1 (by omega) x =
      (-(x ^ 2 - x) ^ (2 * n - 3) / ((((n - 1)! : ℝ) ^ 2) * (2 * (n : ℝ) - 3))) *
        ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (x ^ 2 - x) + ((n : ℝ) - 1) ^ 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hrec := pointConstSqUnit_succ (n := m + 1) (k := 0) (by omega) hx
  rw [hrec, pointConstSqUnit_zero_right (by omega : 0 < m + 1) hx, legendreUnitDeriv_zero_right]
  simp only [Nat.add_sub_cancel, eval_mul, eval_C, eval_pow, eval_sub, eval_X]
  set t := x ^ 2 - x
  have hneg : (x - x ^ 2) ^ (2 * (m + 1) - 1) = -t ^ (2 * m + 1) := by
    rw [show x - x ^ 2 = -t by dsimp only [t]; ring, neg_pow,
      show 2 * (m + 1) - 1 = 2 * m + 1 by omega, pow_succ, pow_mul, neg_one_sq, one_pow,
      one_mul, neg_one_mul]
  have hfac : (((m + 1)! : ℝ)) = ((m : ℝ) + 1) * (m ! : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hne1 : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hne2 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  have hne3 : ((m : ℝ) + 1) ≠ 0 := by positivity
  rw [hneg, show 2 * (m + 2) - 3 = 2 * m + 1 by omega,
    show m + 2 - 1 = m + 1 by omega, hfac, mul_pow,
    show (t ^ (m + 1)) ^ 2 = t ^ (2 * m + 1) * t by
      rw [← pow_mul, show (m + 1) * 2 = (2 * m + 1) + 1 by omega, pow_succ]]
  push_cast
  rw [show (2 : ℝ) * ((m : ℝ) + 1) - 1 = 2 * (m : ℝ) + 1 by ring,
    show (2 : ℝ) * ((m : ℝ) + 2) - 3 = 2 * (m : ℝ) + 1 by ring]
  field_simp [hne1, hne2, hne3]
  ring

end FundamentalRecurrence

end Papers.arxiv_2606_22646
