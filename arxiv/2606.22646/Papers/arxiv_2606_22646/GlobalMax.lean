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

public import Papers.arxiv_2606_22646.LocalExtrema

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact

/-!
# Upper/Lower Envelopes, Monotonicity of Extrema, and Global Maximum Location

Formalizes Section 4 of T. A. Garmanova and I. A. Sheipak, *On Sharp Estimates of Derivatives of
Even Order in Sobolev Spaces* (`arXiv:2606.22646`), together with the global-maximum conjecture
posed in Section 1:

1. **Upper envelope `B_{n,k}` and exact derivative**:
   `auxMaxEnvelope n k hk x = A^2_{n,k,[0,1]}(x) + ((x - x^2)/(k + 1)) (P_n^{(k - n + 1)}(x))^2`
   satisfies `B'_{n,k}(x) = (1 - 2x) ((2n - k)/(k + 1)) (P_n^{(k - n + 1)}(x))^2` on `(0, 1)`.
   Also includes compiling witnesses (`deriv_auxF_ne_paper_L817`,
   `deriv_auxMaxEnvelope_ne_paper_L821`) for the minor coefficient discrepancy in lines 817 and
   821 of `glob_max_1-ENG.tex`.
2. **Theorem 4.1**:
   strict monotonicity of the local maxima of `A^2_{n,k,[0,1]}` on `[0, 1/2]` (increasing) and
   `[1/2, 1]` (decreasing).
3. **Global maximum characterization for all `k < n`**:
   - Unified nearest-to-midpoint characterization (`isMaxOn_pointConstSqUnit_iff_nearest_half`).
   - For even `k < n`, `x = 1/2` is the unique global maximizer on `[0, 1]` and `y = 0` is the
     unique global maximizer on `[-1, 1]`.
   - For odd `k = 2l + 1 < n`, the two symmetric zeros `x_l < 1/2 < x_{l+1} = 1 - x_l` of
     `P_n^{(k - n + 1)}` nearest `1/2` are the exact global maximizers on `[0, 1]`.
4. **Remark 4.1 (`\begin{rim}`, lines 908–923)**:
   simultaneous correspondence between local maxima of `A^2_{n,k}` and local minima of
   `A^2_{n+1,k+1}`, plus the lower envelope `C_{n,k}` and strict monotonicity of local minima on
   `[0, 1/2]` and `[1/2, 1]`.

## Main declarations

* `Papers.arxiv_2606_22646.auxMaxEnvelope`,
  `Papers.arxiv_2606_22646.auxMaxEnvelope_def`,
  `Papers.arxiv_2606_22646.hasDerivAt_auxMaxEnvelope`,
  `Papers.arxiv_2606_22646.deriv_auxF_ne_paper_L817`,
  `Papers.arxiv_2606_22646.deriv_auxMaxEnvelope_ne_paper_L821`,
  `Papers.arxiv_2606_22646.auxMaxEnvelope_strictMonoOn_left`,
  `Papers.arxiv_2606_22646.auxMaxEnvelope_strictAntiOn_right`.
* `Papers.arxiv_2606_22646.pointConstSqUnit_localMax_strictMono_left`,
  `Papers.arxiv_2606_22646.pointConstSqUnit_localMax_strictAnti_right`,
  `Papers.arxiv_2606_22646.pointConstSqUnit_lt_half_of_even`,
  `Papers.arxiv_2606_22646.embeddingConstSqUnit_eq_half_of_even`,
  `Papers.arxiv_2606_22646.pointConstSqIcc_lt_zero_of_even`,
  `Papers.arxiv_2606_22646.embeddingConstSqIcc_eq_zero_of_even`,
  `Papers.arxiv_2606_22646.pointConstSqUnit_lt_odd_globalMax`,
  `Papers.arxiv_2606_22646.embeddingConstSqUnit_eq_odd_globalMax`,
  `Papers.arxiv_2606_22646.isMaxOn_pointConstSqUnit_iff_nearest_half`.
* `Papers.arxiv_2606_22646.isLocalMax_iff_isLocalMin_succ`,
  `Papers.arxiv_2606_22646.auxMinEnvelope`,
  `Papers.arxiv_2606_22646.hasDerivAt_auxMinEnvelope`,
  `Papers.arxiv_2606_22646.pointConstSqUnit_localMin_strictMono_left`,
  `Papers.arxiv_2606_22646.pointConstSqUnit_localMin_strictAnti_right`.

## Source correspondence

* `glob_max_1-ENG.tex` (`arXiv:2606.22646`):
  - Section 4, Theorem 1 (`\label{thm:derAPP}`, lines 746–838):
    `auxMaxEnvelope`, `hasDerivAt_auxMaxEnvelope`, `auxMaxEnvelope_strictMonoOn_left`,
    `auxMaxEnvelope_strictAntiOn_right`, `pointConstSqUnit_localMax_strictMono_left`,
    `pointConstSqUnit_localMax_strictAnti_right`.
  - Abstract (lines 66–76), Section 1 (lines 288–299), Section 4, Section 5 (lines 971–976):
    `pointConstSqUnit_lt_half_of_even`, `embeddingConstSqUnit_eq_half_of_even`,
    `pointConstSqIcc_lt_zero_of_even`, `embeddingConstSqIcc_eq_zero_of_even`,
    `pointConstSqUnit_lt_odd_globalMax`, `embeddingConstSqUnit_eq_odd_globalMax`,
    `isMaxOn_pointConstSqUnit_iff_nearest_half`.
  - Section 4, Remark 1 (`\begin{rim}`, lines 908–923):
    `isLocalMax_iff_isLocalMin_succ`, `auxMinEnvelope`, `hasDerivAt_auxMinEnvelope`,
    `pointConstSqUnit_localMin_strictMono_left`, `pointConstSqUnit_localMin_strictAnti_right`.

## Formalization Notes

* Section 4, proof of Theorem `\ref{thm:derAPP}`, lines 817 and 821: the intermediate derivative
  formula writes `f'(x) = (1 - 2x) · 2(n - k)/(k + 1)` and
  `B'_{n,k}(x) = (1 - 2x) · ((2n - k + 1)/(k + 1)) · (P_n^{(k - n + 1)})^2`; the exact values are
  `(1 - 2x) · (2n - 2k - 1)/(k + 1)` and `(1 - 2x) · ((2n - k)/(k + 1)) · (P_n^{(k - n + 1)})^2`.
  The theorem statement and monotonicity conclusion are unaffected since `(2n - k)/(k + 1) > 0`.
  See `deriv_auxF_ne_paper_L817`, `deriv_auxMaxEnvelope_ne_paper_L821`, and
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Polynomial Set
open scoped Nat Topology

namespace Papers.arxiv_2606_22646

section MonotonicityHelper

private lemma strictMonoOn_of_hasDerivAt_nonneg_finite_zeros {f f' : ℝ → ℝ} {a b : ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hf'_nonneg : ∀ x ∈ Set.Ioo a b, 0 ≤ f' x)
    (hfin : {x ∈ Set.Ioo a b | f' x = 0}.Finite) :
    StrictMonoOn f (Set.Icc a b) := by
  have hmono : MonotoneOn f (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hf_cont ?_ ?_
    · rw [interior_Icc]
      exact fun x hx ↦ (hf_deriv x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hf_deriv x hx).deriv]
      exact hf'_nonneg x hx
  intro u hu v hv huv
  refine lt_of_le_of_ne (hmono hu hv huv.le) fun heq ↦ ?_
  have hsub : Set.Ioo u v ⊆ {x ∈ Set.Ioo a b | f' x = 0} := by
    intro x hx
    have hxab : x ∈ Set.Ioo a b := ⟨lt_of_le_of_lt hu.1 hx.1, lt_of_lt_of_le hx.2 hv.2⟩
    refine ⟨hxab, ?_⟩
    have hconst : f =ᶠ[𝓝 x] fun _ ↦ f u := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
      have htIcc : t ∈ Set.Icc a b :=
        ⟨le_trans hu.1 ht.1.le, le_trans ht.2.le hv.2⟩
      exact le_antisymm ((hmono htIcc hv ht.2.le).trans heq.symm.le) (hmono hu htIcc ht.1.le)
    have hd0 : HasDerivAt f 0 x := (hasDerivAt_const x (f u)).congr_of_eventuallyEq hconst
    exact (hf_deriv x hxab).unique hd0
  exact Set.Ioo_infinite huv (hfin.subset hsub)

private lemma strictAntiOn_of_hasDerivAt_nonpos_finite_zeros {f f' : ℝ → ℝ} {a b : ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hf'_nonpos : ∀ x ∈ Set.Ioo a b, f' x ≤ 0)
    (hfin : {x ∈ Set.Ioo a b | f' x = 0}.Finite) :
    StrictAntiOn f (Set.Icc a b) := by
  have hmono := strictMonoOn_of_hasDerivAt_nonneg_finite_zeros
    (f := fun x ↦ -f x) (f' := fun x ↦ -f' x)
    hf_cont.neg (fun x hx ↦ (hf_deriv x hx).fun_neg)
    (fun x hx ↦ neg_nonneg.mpr (hf'_nonpos x hx))
    (by
      have heq : {x ∈ Set.Ioo a b | -f' x = 0} = {x ∈ Set.Ioo a b | f' x = 0} := by
        ext x; simp
      rw [heq]; exact hfin)
  intro u hu v hv huv
  linarith [hmono hu hv huv]

end MonotonicityHelper

section UpperEnvelopeAndTheoremDerAPP

/-- **Upper envelope function `B_{n,k}`**:
`B_{n,k}(x) = A^2_{n,k,[0,1]}(x) + ((x - x^2) / (k + 1)) (P_n^{(k - n + 1)}(x))^2`. -/
def auxMaxEnvelope (n k : ℕ) (hk : k < n) (x : ℝ) : ℝ :=
  pointConstSqUnit n k hk x +
    ((x - x ^ 2) / ((k : ℝ) + 1)) * ((legendreUnitDeriv n (k + 1)).eval x) ^ 2

/-- Definitional expansion of `auxMaxEnvelope`. -/
theorem auxMaxEnvelope_def (n k : ℕ) (hk : k < n) (x : ℝ) :
    auxMaxEnvelope n k hk x =
      pointConstSqUnit n k hk x +
        ((x - x ^ 2) / ((k : ℝ) + 1)) * ((legendreUnitDeriv n (k + 1)).eval x) ^ 2 := by
  rfl

/-- `auxMaxEnvelope` is continuous on `ℝ`. -/
theorem continuous_auxMaxEnvelope {n k : ℕ} (hk : k < n) :
    Continuous (auxMaxEnvelope n k hk) := by
  have hEq : auxMaxEnvelope n k hk = fun x ↦ pointConstSqUnit n k hk x +
      ((x - x ^ 2) / ((k : ℝ) + 1)) * ((legendreUnitDeriv n (k + 1)).eval x) ^ 2 := rfl
  rw [hEq]
  exact (continuous_pointConstSqUnit hk).add
    ((((continuous_id.sub (continuous_id.pow 2)).div_const _)).mul
      ((legendreUnitDeriv n (k + 1)).continuous.pow 2))

/-- At any zero of `P_n^{(k - n + 1)}`, `B_{n,k}(x) = A^2_{n,k,[0,1]}(x)`. -/
theorem auxMaxEnvelope_eq_of_eval_zero {n k : ℕ} (hk : k < n) {x : ℝ}
    (hz : (legendreUnitDeriv n (k + 1)).eval x = 0) :
    auxMaxEnvelope n k hk x = pointConstSqUnit n k hk x := by
  rw [auxMaxEnvelope_def, hz, zero_pow two_ne_zero, mul_zero, add_zero]

/-- **Exact derivative of the upper envelope `B_{n,k}`** on `(0, 1)`:
`B'_{n,k}(x) = (1 - 2x) ((2n - k) / (k + 1)) (P_n^{(k - n + 1)}(x))^2`. -/
theorem hasDerivAt_auxMaxEnvelope {n k : ℕ} (hk : k < n) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (auxMaxEnvelope n k hk)
      ((1 - 2 * x) * ((2 * (n : ℝ) - k) / ((k : ℝ) + 1)) *
        ((legendreUnitDeriv n (k + 1)).eval x) ^ 2) x := by
  have h1 := hasDerivAt_pointConstSqUnit hk hx
  have hquad : HasDerivAt (fun t : ℝ ↦ (t - t ^ 2) / ((k : ℝ) + 1))
      ((1 - 2 * x) / ((k : ℝ) + 1)) x := by
    have hsub : HasDerivAt (fun t : ℝ ↦ t - t ^ 2) (1 - 2 * x) x := by
      simpa [pow_one] using (hasDerivAt_id' x).fun_sub ((hasDerivAt_id' x).fun_pow 2)
    exact hsub.div_const ((k : ℝ) + 1)
  have hP : HasDerivAt (fun t : ℝ ↦ ((legendreUnitDeriv n (k + 1)).eval t) ^ 2)
      (2 * (legendreUnitDeriv n (k + 1)).eval x * (legendreUnitDeriv n (k + 2)).eval x) x := by
    have hp := hasDerivAt_eval_legendreUnitDeriv n (k + 1) x
    simpa [pow_one, mul_assoc] using hp.fun_pow 2
  have hsum : HasDerivAt (auxMaxEnvelope n k hk)
      (-((legendreUnitDeriv (n - 1) k).eval x * (legendreUnitDeriv n (k + 1)).eval x) +
        ((1 - 2 * x) / ((k : ℝ) + 1) * ((legendreUnitDeriv n (k + 1)).eval x) ^ 2 +
          (x - x ^ 2) / ((k : ℝ) + 1) *
            (2 * (legendreUnitDeriv n (k + 1)).eval x * (legendreUnitDeriv n (k + 2)).eval x)))
      x := h1.fun_add (hquad.fun_mul hP)
  have hsub_k := congrArg (eval x) (legendreUnitDeriv_sub_k hk)
  simp only [eval_mul, eval_C, eval_sub] at hsub_k
  have hsucc_k := legendreUnitDeriv_succ_k n k x
  have hode := legendreUnitDeriv_ode_gen_eval n k x
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have halg :
      -((legendreUnitDeriv (n - 1) k).eval x * (legendreUnitDeriv n (k + 1)).eval x) +
        ((1 - 2 * x) / ((k : ℝ) + 1) * ((legendreUnitDeriv n (k + 1)).eval x) ^ 2 +
          (x - x ^ 2) / ((k : ℝ) + 1) *
            (2 * (legendreUnitDeriv n (k + 1)).eval x * (legendreUnitDeriv n (k + 2)).eval x)) =
      (1 - 2 * x) * ((2 * (n : ℝ) - k) / ((k : ℝ) + 1)) *
        ((legendreUnitDeriv n (k + 1)).eval x) ^ 2 := by
    field_simp [hk1]
    linear_combination
      -((k : ℝ) + 1) * (legendreUnitDeriv n (k + 1)).eval x * (hsub_k + hsucc_k) +
        2 * (legendreUnitDeriv n (k + 1)).eval x * hode
  rwa [halg] at hsum

/-- **Counterexample witness for the shifted auxiliary derivative coefficient**:
for `n = 1, k = 0`, `f(t) = (t - t^2) / (k + 1)` has `f'(1/4) = 1/2`, which differs from
`(1 - 2x) · 2(n - k) / (k + 1) = 1` at `x = 1/4`. -/
theorem deriv_auxF_ne_paper_L817 :
    let n : ℕ := 1
    let k : ℕ := 0
    let x : ℝ := 1 / 4
    let f : ℝ → ℝ := fun t ↦ (t - t ^ 2) / ((k : ℝ) + 1)
    deriv f x = 1 / 2 ∧
      deriv f x ≠ (1 - 2 * x) * (2 * ((n : ℝ) - k) / ((k : ℝ) + 1)) := by
  dsimp only
  simp only [Nat.cast_zero, Nat.cast_one]
  have hd : HasDerivAt (fun t : ℝ ↦ (t - t ^ 2) / (0 + 1)) (1 / 2) (1 / 4) := by
    have hsub : HasDerivAt (fun t : ℝ ↦ t - t ^ 2) (1 - 2 * (1 / 4 : ℝ)) (1 / 4) := by
      simpa [pow_one] using
        (hasDerivAt_id' (1 / 4 : ℝ)).fun_sub ((hasDerivAt_id' (1 / 4 : ℝ)).fun_pow 2)
    have hdiv := hsub.div_const ((0 : ℝ) + 1)
    convert hdiv using 1
    norm_num
  rw [hd.deriv]
  norm_num

/-- **Counterexample witness for the shifted upper-envelope derivative coefficient**:
at `n = 1, k = 0, x = 1/4`, the exact derivative of `B_{1,0}` is `1/4`, which differs from
`(1 - 2x) · ((2n - k + 1) / (k + 1)) · (P_1(x))^2 = 3/8`. -/
theorem deriv_auxMaxEnvelope_ne_paper_L821 :
    deriv (auxMaxEnvelope 1 0 (by omega)) (1 / 4) = 1 / 4 ∧
      deriv (auxMaxEnvelope 1 0 (by omega)) (1 / 4) ≠
        (1 - 2 * (1 / 4 : ℝ)) * ((2 * (1 : ℝ) - (0 : ℕ) + 1) / ((0 : ℕ) + 1)) *
          ((legendreUnitDeriv 1 1).eval (1 / 4)) ^ 2 := by
  have hd := hasDerivAt_auxMaxEnvelope (n := 1) (k := 0) (by omega)
    (by norm_num : (1 / 4 : ℝ) ∈ Set.Ioo 0 1)
  have hp : (legendreUnitDeriv 1 1).eval (1 / 4) = -(1 / 2) := by
    rw [legendreUnitDeriv_one_right (by omega)]
    simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
      eval_sub, eval_mul, eval_C, eval_X, eval_one]
    norm_num
  rw [hd.deriv, hp]
  norm_num

/-- **Strict increase of the upper envelope `B_{n,k}` on `[0, 1/2]`** for `k < n`. -/
theorem auxMaxEnvelope_strictMonoOn_left {n k : ℕ} (hk : k < n) :
    StrictMonoOn (auxMaxEnvelope n k hk) (Set.Icc (0 : ℝ) (1 / 2)) := by
  refine strictMonoOn_of_hasDerivAt_nonneg_finite_zeros
    (continuous_auxMaxEnvelope hk).continuousOn
    (fun x hx ↦ hasDerivAt_auxMaxEnvelope hk ⟨hx.1, lt_trans hx.2 (by norm_num)⟩)
    (fun x hx ↦ ?_) ?_
  · have h1 : 0 ≤ 1 - 2 * x := by linarith [hx.2]
    have h2 : 0 ≤ (2 * (n : ℝ) - k) / ((k : ℝ) + 1) := by
      have hkn : (k : ℝ) ≤ n := mod_cast hk.le
      exact div_nonneg (by linarith) (by positivity)
    exact mul_nonneg (mul_nonneg h1 h2) (sq_nonneg _)
  · have hsub :
        {x ∈ Set.Ioo (0 : ℝ) (1 / 2) |
          (1 - 2 * x) * ((2 * (n : ℝ) - k) / ((k : ℝ) + 1)) *
            ((legendreUnitDeriv n (k + 1)).eval x) ^ 2 = 0} ⊆
        ((legendreUnitDeriv n (k + 1)).roots.toFinset : Set ℝ) := by
      intro x hx
      rcases hx with ⟨hxI, hz⟩
      have h1 : 1 - 2 * x ≠ 0 := by linarith [hxI.2]
      have h2 : (2 * (n : ℝ) - k) / ((k : ℝ) + 1) ≠ 0 := by
        have hkn : (k : ℝ) < n := mod_cast hk
        exact div_ne_zero (by linarith) (by positivity)
      have hp0 : (legendreUnitDeriv n (k + 1)).eval x = 0 := by
        have hsq := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero h1 h2)
        exact sq_eq_zero_iff.mp hsq
      exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
        ((mem_roots (legendreUnitDeriv_ne_zero (by omega : k + 1 ≤ 2 * n))).mpr hp0))
    exact ((legendreUnitDeriv n (k + 1)).roots.toFinset.finite_toSet).subset hsub

/-- **Strict decrease of the upper envelope `B_{n,k}` on `[1/2, 1]`** for `k < n`. -/
theorem auxMaxEnvelope_strictAntiOn_right {n k : ℕ} (hk : k < n) :
    StrictAntiOn (auxMaxEnvelope n k hk) (Set.Icc (1 / 2 : ℝ) 1) := by
  refine strictAntiOn_of_hasDerivAt_nonpos_finite_zeros
    (continuous_auxMaxEnvelope hk).continuousOn
    (fun x hx ↦ hasDerivAt_auxMaxEnvelope hk ⟨lt_trans (by norm_num) hx.1, hx.2⟩)
    (fun x hx ↦ ?_) ?_
  · have h1 : 1 - 2 * x ≤ 0 := by linarith [hx.1]
    have h2 : 0 ≤ (2 * (n : ℝ) - k) / ((k : ℝ) + 1) := by
      have hkn : (k : ℝ) ≤ n := mod_cast hk.le
      exact div_nonneg (by linarith) (by positivity)
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h1 h2) (sq_nonneg _)
  · have hsub :
        {x ∈ Set.Ioo (1 / 2 : ℝ) 1 |
          (1 - 2 * x) * ((2 * (n : ℝ) - k) / ((k : ℝ) + 1)) *
            ((legendreUnitDeriv n (k + 1)).eval x) ^ 2 = 0} ⊆
        ((legendreUnitDeriv n (k + 1)).roots.toFinset : Set ℝ) := by
      intro x hx
      rcases hx with ⟨hxI, hz⟩
      have h1 : 1 - 2 * x ≠ 0 := by linarith [hxI.1]
      have h2 : (2 * (n : ℝ) - k) / ((k : ℝ) + 1) ≠ 0 := by
        have hkn : (k : ℝ) < n := mod_cast hk
        exact div_ne_zero (by linarith) (by positivity)
      have hp0 : (legendreUnitDeriv n (k + 1)).eval x = 0 := by
        have hsq := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero h1 h2)
        exact sq_eq_zero_iff.mp hsq
      exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
        ((mem_roots (legendreUnitDeriv_ne_zero (by omega : k + 1 ≤ 2 * n))).mpr hp0))
    exact ((legendreUnitDeriv n (k + 1)).roots.toFinset.finite_toSet).subset hsub

/-- **Strict increase of local maxima on `[0, 1/2]`**:
the values of `A^2_{n,k,[0,1]}` at interior local maximum points in `[0, 1/2]` are strictly
increasing. -/
theorem pointConstSqUnit_localMax_strictMono_left {n k : ℕ} (hk : k < n) {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ Set.Ioo (0 : ℝ) 1) (hx₂ : x₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hm₁ : IsLocalMax (pointConstSqUnit n k hk) x₁)
    (hm₂ : IsLocalMax (pointConstSqUnit n k hk) x₂)
    (hle₁ : x₁ ≤ 1 / 2) (hle₂ : x₂ ≤ 1 / 2) (hlt : x₁ < x₂) :
    pointConstSqUnit n k hk x₁ < pointConstSqUnit n k hk x₂ := by
  have hz₁ := (isLocalMax_pointConstSqUnit_iff hk hx₁).mp hm₁
  have hz₂ := (isLocalMax_pointConstSqUnit_iff hk hx₂).mp hm₂
  rw [← auxMaxEnvelope_eq_of_eval_zero hk hz₁, ← auxMaxEnvelope_eq_of_eval_zero hk hz₂]
  exact auxMaxEnvelope_strictMonoOn_left hk ⟨hx₁.1.le, hle₁⟩ ⟨hx₂.1.le, hle₂⟩ hlt

/-- **Strict decrease of local maxima on `[1/2, 1]`**:
the values of `A^2_{n,k,[0,1]}` at interior local maximum points in `[1/2, 1]` are strictly
decreasing. -/
theorem pointConstSqUnit_localMax_strictAnti_right {n k : ℕ} (hk : k < n) {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ Set.Ioo (0 : ℝ) 1) (hx₂ : x₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hm₁ : IsLocalMax (pointConstSqUnit n k hk) x₁)
    (hm₂ : IsLocalMax (pointConstSqUnit n k hk) x₂)
    (hge₁ : 1 / 2 ≤ x₁) (hge₂ : 1 / 2 ≤ x₂) (hlt : x₁ < x₂) :
    pointConstSqUnit n k hk x₂ < pointConstSqUnit n k hk x₁ := by
  have hz₁ := (isLocalMax_pointConstSqUnit_iff hk hx₁).mp hm₁
  have hz₂ := (isLocalMax_pointConstSqUnit_iff hk hx₂).mp hm₂
  rw [← auxMaxEnvelope_eq_of_eval_zero hk hz₁, ← auxMaxEnvelope_eq_of_eval_zero hk hz₂]
  exact auxMaxEnvelope_strictAntiOn_right hk ⟨hge₁, hx₁.2.le⟩ ⟨hge₂, hx₂.2.le⟩ hlt

end UpperEnvelopeAndTheoremDerAPP

section GlobalMaximumLocation

private lemma mem_Ioo_and_isLocalMax_of_isMaxOn {n k : ℕ} (hk : k < n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hmax : IsMaxOn (pointConstSqUnit n k hk) (Set.Icc (0 : ℝ) 1) x) :
    x ∈ Set.Ioo (0 : ℝ) 1 ∧ IsLocalMax (pointConstSqUnit n k hk) x := by
  have hpos_half : 0 < pointConstSqUnit n k hk (1 / 2) :=
    pointConstSqUnit_pos hk (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)
  have hpos_x : 0 < pointConstSqUnit n k hk x :=
    lt_of_lt_of_le hpos_half (hmax (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1))
  have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, pointConstSqUnit_zero] at hpos_x; exact lt_irrefl 0 hpos_x
  have hx1 : x ≠ 1 := fun h1 ↦ by rw [h1, pointConstSqUnit_one] at hpos_x; exact lt_irrefl 0 hpos_x
  have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), lt_of_le_of_ne hx.2 hx1⟩
  refine ⟨hxIoo, ?_⟩
  rw [IsLocalMax, IsMaxFilter]
  filter_upwards [Ioo_mem_nhds hxIoo.1 hxIoo.2] with t ht
  exact hmax (Ioo_subset_Icc_self ht)

private lemma exists_globalMax_pointConstSqUnit {n k : ℕ} (hk : k < n) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1,
      IsMaxOn (pointConstSqUnit n k hk) (Set.Icc (0 : ℝ) 1) x :=
  isCompact_Icc.exists_isMaxOn ⟨1 / 2, by norm_num⟩ (continuous_pointConstSqUnit hk).continuousOn

/-- **Global maximum for even `k` on `[0, 1]`**:
for even `k < n`, `x = 1/2` is the unique global maximizer of `A^2_{n,k,[0,1]}` on `[0, 1]`. -/
theorem pointConstSqUnit_lt_half_of_even {n k : ℕ} (hk : k < n) (heven : Even k) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hne : x ≠ 1 / 2) :
    pointConstSqUnit n k hk x < pointConstSqUnit n k hk (1 / 2) := by
  obtain ⟨x₀, hx₀, hmax₀⟩ := exists_globalMax_pointConstSqUnit hk
  have hhalf_max : IsMaxOn (pointConstSqUnit n k hk) (Set.Icc (0 : ℝ) 1) (1 / 2) := by
    have ⟨hx₀Ioo, hloc₀⟩ := mem_Ioo_and_isLocalMax_of_isMaxOn hk hx₀ hmax₀
    have hloc_half : IsLocalMax (pointConstSqUnit n k hk) (1 / 2) :=
      (isLocalMax_pointConstSqUnit_half_iff hk).mpr heven
    have hx₀_eq : x₀ = 1 / 2 := by
      rcases lt_trichotomy x₀ (1 / 2) with hlt | heq | hgt
      · exfalso
        have hlt_val := pointConstSqUnit_localMax_strictMono_left hk hx₀Ioo
          (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1) hloc₀ hloc_half hlt.le le_rfl hlt
        have hle := isMaxOn_iff.mp hmax₀ (1 / 2) (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
        linarith
      · exact heq
      · exfalso
        have hlt_val := pointConstSqUnit_localMax_strictAnti_right hk
          (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1) hx₀Ioo hloc_half hloc₀ le_rfl hgt.le hgt
        have hle := isMaxOn_iff.mp hmax₀ (1 / 2) (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
        linarith
    rwa [hx₀_eq] at hmax₀
  refine lt_of_le_of_ne (isMaxOn_iff.mp hhalf_max x hx) fun heq ↦ ?_
  have hxmax : IsMaxOn (pointConstSqUnit n k hk) (Set.Icc (0 : ℝ) 1) x :=
    isMaxOn_iff.mpr fun y hy ↦ by rw [heq]; exact isMaxOn_iff.mp hhalf_max y hy
  have ⟨hxIoo, hlocx⟩ := mem_Ioo_and_isLocalMax_of_isMaxOn hk hx hxmax
  have hloc_half : IsLocalMax (pointConstSqUnit n k hk) (1 / 2) :=
    (isLocalMax_pointConstSqUnit_half_iff hk).mpr heven
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt_val := pointConstSqUnit_localMax_strictMono_left hk hxIoo
      (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1) hlocx hloc_half hlt.le le_rfl hlt
    linarith
  · have hlt_val := pointConstSqUnit_localMax_strictAnti_right hk
      (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1) hxIoo hloc_half hlocx le_rfl hgt.le hgt
    linarith

/-- For even `k < n`, `Λ^2_{n,k,[0,1]} = A^2_{n,k,[0,1]}(1/2)`. -/
theorem embeddingConstSqUnit_eq_half_of_even {n k : ℕ} (hk : k < n) (heven : Even k) :
    embeddingConstSqUnit n k hk = pointConstSqUnit n k hk (1 / 2) := by
  refine embeddingConstSqUnit_eq_of_isMaxOn hk (by norm_num) fun y hy ↦ ?_
  by_cases hyh : y = 1 / 2
  · rw [hyh]
  · exact (pointConstSqUnit_lt_half_of_even hk heven hy hyh).le

/-- **Global maximum for even `k` on `[-1, 1]`**:
for even `k < n`, `y = 0` is the unique global maximizer of `A^2_{n,k,[-1,1]}` on `[-1, 1]`. -/
theorem pointConstSqIcc_lt_zero_of_even {n k : ℕ} (hk : k < n) (heven : Even k) {y : ℝ}
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) (hne : y ≠ 0) :
    pointConstSqIcc n k hk y < pointConstSqIcc n k hk 0 := by
  set x := (y + 1) / 2
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp only [x]; linarith [hy.1],
    by dsimp only [x]; linarith [hy.2]⟩
  have hxh : x ≠ 1 / 2 := fun h ↦ hne (by dsimp only [x] at h; linarith)
  have hy_eq : 2 * x - 1 = y := by dsimp only [x]; ring
  have h0_eq : 2 * (1 / 2 : ℝ) - 1 = 0 := by norm_num
  rw [← hy_eq, ← h0_eq, pointConstSqIcc_two_mul_sub_one hk hx,
    pointConstSqIcc_two_mul_sub_one hk (by norm_num)]
  exact mul_lt_mul_of_pos_left (pointConstSqUnit_lt_half_of_even hk heven hx hxh) (by positivity)

/-- For even `k < n`, `Λ^2_{n,k,[-1,1]} = A^2_{n,k,[-1,1]}(0)`. -/
theorem embeddingConstSqIcc_eq_zero_of_even {n k : ℕ} (hk : k < n) (heven : Even k) :
    embeddingConstSqIcc n k hk = pointConstSqIcc n k hk 0 := by
  rw [embeddingConstSqIcc_eq_two_pow_mul hk, embeddingConstSqUnit_eq_half_of_even hk heven,
    ← pointConstSqIcc_two_mul_sub_one hk (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1)]
  norm_num

/-- **Global maxima for odd `k = 2l + 1` on `[0, 1]`**:
let `α = n - 1 - (2l + 1)` and `x_l < 1/2 < x_{l+1} = 1 - x_l` be the two central zeros of
`P_n^{(k - n + 1)}`. Then `A^2_{n,k,[0,1]}(x_l) = A^2_{n,k,[0,1]}(x_{l+1})`, and every other
`x ∈ [0, 1]` satisfies `A^2_{n,k,[0,1]}(x) < A^2_{n,k,[0,1]}(x_l)`. -/
theorem pointConstSqUnit_lt_odd_globalMax {n l : ℕ} (hk : 2 * l + 1 < n) :
    let α : ℝ := (n : ℝ) - 1 - ((2 * l + 1 : ℕ) : ℝ)
    let xL : ℝ := unitJacobiZero α α (2 * l + 2) ⟨l, by omega⟩
    let xR : ℝ := unitJacobiZero α α (2 * l + 2) ⟨l + 1, by omega⟩
    xL < 1 / 2 ∧ 1 / 2 < xR ∧ xR = 1 - xL ∧
      pointConstSqUnit n (2 * l + 1) hk xR = pointConstSqUnit n (2 * l + 1) hk xL ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, x ≠ xL → x ≠ xR →
        pointConstSqUnit n (2 * l + 1) hk x < pointConstSqUnit n (2 * l + 1) hk xL := by
  intro α xL xR
  have hα : -1 < α := by
    dsimp only [α]
    have : ((2 * l + 2 : ℕ) : ℝ) ≤ n := mod_cast hk
    push_cast at this ⊢; linarith
  have hrev_idx : (⟨l, by omega⟩ : Fin (2 * l + 2)).rev = ⟨l + 1, by omega⟩ := by
    ext; simp [Fin.rev]; omega
  have hxR_eq : xR = 1 - xL := by
    dsimp only [xR, xL]
    rw [← hrev_idx]
    exact unitJacobiZero_symm_rev hα (2 * l + 2) ⟨l, by omega⟩
  have hxL_lt_xR : xL < xR :=
    strictMono_unitJacobiZero hα hα (2 * l + 2) (show (⟨l, by omega⟩ : Fin (2 * l + 2)) <
      ⟨l + 1, by omega⟩ by simp)
  have hxL_lt_half : xL < 1 / 2 := by linarith
  have hhalf_lt_xR : 1 / 2 < xR := by linarith
  have hxL_Ioo : xL ∈ Set.Ioo (0 : ℝ) 1 := unitJacobiZero_mem_Ioo hα hα (2 * l + 2) ⟨l, by omega⟩
  have hxR_Ioo : xR ∈ Set.Ioo (0 : ℝ) 1 :=
    unitJacobiZero_mem_Ioo hα hα (2 * l + 2) ⟨l + 1, by omega⟩
  have hval_eq : pointConstSqUnit n (2 * l + 1) hk xR = pointConstSqUnit n (2 * l + 1) hk xL := by
    rw [hxR_eq]
    exact pointConstSqUnit_one_sub hk (Ioo_subset_Icc_self hxL_Ioo)
  have hlocL : IsLocalMax (pointConstSqUnit n (2 * l + 1) hk) xL :=
    isLocalMax_pointConstSqUnit_at_unitJacobiZero hk ⟨l, by omega⟩
  have hlocR : IsLocalMax (pointConstSqUnit n (2 * l + 1) hk) xR :=
    isLocalMax_pointConstSqUnit_at_unitJacobiZero hk ⟨l + 1, by omega⟩
  have hlt_of_loc : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      IsLocalMax (pointConstSqUnit n (2 * l + 1) hk) y → y ≠ xL → y ≠ xR →
      pointConstSqUnit n (2 * l + 1) hk y < pointConstSqUnit n (2 * l + 1) hk xL := by
    intro y hy hlocy hyL hyR
    have hz := (isLocalMax_pointConstSqUnit_iff hk hy).mp hlocy
    rcases (eval_legendreUnitDeriv_eq_zero_iff_on_Ioo (n := n) (r := 2 * l + 2) hk hy).mp hz with
      ⟨i, hi⟩
    have hcast : (n : ℝ) - ((2 * l + 2 : ℕ) : ℝ) = α := by dsimp only [α]; push_cast; ring
    rw [hcast] at hi
    have hi_ne_l : i.val ≠ l := fun h ↦ hyL (by
      rw [← hi]; congr 1; exact Fin.ext h)
    have hi_ne_l1 : i.val ≠ l + 1 := fun h ↦ hyR (by
      rw [← hi]; congr 1; exact Fin.ext h)
    by_cases hilt : i.val < l
    · have hy_lt : y < xL := by
        rw [← hi]
        exact strictMono_unitJacobiZero hα hα (2 * l + 2) hilt
      exact pointConstSqUnit_localMax_strictMono_left hk hy hxL_Ioo hlocy hlocL
        (by linarith) hxL_lt_half.le hy_lt
    · have higt : l + 1 < i.val := by omega
      have hxR_lt : xR < y := by
        rw [← hi]
        exact strictMono_unitJacobiZero hα hα (2 * l + 2) higt
      rw [← hval_eq]
      exact pointConstSqUnit_localMax_strictAnti_right hk hxR_Ioo hy hlocR hlocy
        hhalf_lt_xR.le (by linarith) hxR_lt
  obtain ⟨x₀, hx₀, hmax₀⟩ := exists_globalMax_pointConstSqUnit hk
  have ⟨hx₀Ioo, hloc₀⟩ := mem_Ioo_and_isLocalMax_of_isMaxOn hk hx₀ hmax₀
  have hmaxL : IsMaxOn (pointConstSqUnit n (2 * l + 1) hk) (Set.Icc (0 : ℝ) 1) xL := by
    by_cases h0L : x₀ = xL
    · rwa [h0L] at hmax₀
    · by_cases h0R : x₀ = xR
      · exact isMaxOn_iff.mpr fun y hy ↦ by
          rw [← hval_eq, ← h0R]; exact isMaxOn_iff.mp hmax₀ y hy
      · exfalso
        have hlt := hlt_of_loc x₀ hx₀Ioo hloc₀ h0L h0R
        have hle := isMaxOn_iff.mp hmax₀ xL (Ioo_subset_Icc_self hxL_Ioo)
        linarith
  refine ⟨hxL_lt_half, hhalf_lt_xR, hxR_eq, hval_eq, fun x hx hxL hxR ↦ ?_⟩
  refine lt_of_le_of_ne (isMaxOn_iff.mp hmaxL x hx) fun heq ↦ ?_
  have hxmax : IsMaxOn (pointConstSqUnit n (2 * l + 1) hk) (Set.Icc (0 : ℝ) 1) x :=
    isMaxOn_iff.mpr fun y hy ↦ by rw [heq]; exact isMaxOn_iff.mp hmaxL y hy
  have ⟨hxIoo, hlocx⟩ := mem_Ioo_and_isLocalMax_of_isMaxOn hk hx hxmax
  linarith [hlt_of_loc x hxIoo hlocx hxL hxR]

/-- For odd `k = 2l + 1 < n`, `Λ^2_{n,k,[0,1]} = A^2_{n,k,[0,1]}(x_l)`. -/
theorem embeddingConstSqUnit_eq_odd_globalMax {n l : ℕ} (hk : 2 * l + 1 < n) :
    let α : ℝ := (n : ℝ) - 1 - ((2 * l + 1 : ℕ) : ℝ)
    embeddingConstSqUnit n (2 * l + 1) hk =
      pointConstSqUnit n (2 * l + 1) hk (unitJacobiZero α α (2 * l + 2) ⟨l, by omega⟩) := by
  intro α
  have hα : -1 < α := by
    dsimp only [α]
    have : ((2 * l + 2 : ℕ) : ℝ) ≤ n := mod_cast hk
    push_cast at this ⊢; linarith
  have hodd := pointConstSqUnit_lt_odd_globalMax hk
  rcases hodd with ⟨_, _, _, hval_eq, hlt⟩
  refine embeddingConstSqUnit_eq_of_isMaxOn hk
    (Ioo_subset_Icc_self (unitJacobiZero_mem_Ioo hα hα (2 * l + 2) ⟨l, by omega⟩))
    fun y hy ↦ ?_
  by_cases hyL : y = unitJacobiZero α α (2 * l + 2) ⟨l, by omega⟩
  · rw [hyL]
  · by_cases hyR : y = unitJacobiZero α α (2 * l + 2) ⟨l + 1, by omega⟩
    · rw [hyR, hval_eq]
    · exact (hlt y hy hyL hyR).le

/-- **Unified global maximum characterization for arbitrary `k < n`**:
`x ∈ [0, 1]` is a global maximizer of `A^2_{n,k,[0,1]}` on `[0, 1]` iff `x ∈ (0, 1)` is a local
maximum of `A^2_{n,k,[0,1]}` nearest to `1/2` among all interior local maxima. -/
theorem isMaxOn_pointConstSqUnit_iff_nearest_half {n k : ℕ} (hk : k < n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    IsMaxOn (pointConstSqUnit n k hk) (Set.Icc (0 : ℝ) 1) x ↔
      x ∈ Set.Ioo (0 : ℝ) 1 ∧ IsLocalMax (pointConstSqUnit n k hk) x ∧
        ∀ y ∈ Set.Ioo (0 : ℝ) 1, IsLocalMax (pointConstSqUnit n k hk) y →
          |x - 1 / 2| ≤ |y - 1 / 2| := by
  rcases Nat.even_or_odd k with heven | hodd
  · constructor
    · intro hmax
      have hx_half : x = 1 / 2 := by
        by_contra hne
        have hlt := pointConstSqUnit_lt_half_of_even hk heven hx hne
        have hle := isMaxOn_iff.mp hmax (1 / 2) (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
        linarith
      subst hx_half
      exact ⟨by norm_num, (isLocalMax_pointConstSqUnit_half_iff hk).mpr heven,
        fun y _ _ ↦ by norm_num⟩
    · rintro ⟨_, _, hnear⟩
      have h0 := hnear (1 / 2) (by norm_num) ((isLocalMax_pointConstSqUnit_half_iff hk).mpr heven)
      simp only [sub_self, abs_zero] at h0
      have hx_half : x = 1 / 2 := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _)))
      subst hx_half
      refine isMaxOn_iff.mpr fun y hy ↦ ?_
      by_cases hyh : y = 1 / 2
      · rw [hyh]
      · exact (pointConstSqUnit_lt_half_of_even hk heven hy hyh).le
  · rcases hodd with ⟨l, rfl⟩
    set α : ℝ := (n : ℝ) - 1 - ((2 * l + 1 : ℕ) : ℝ)
    have hα : -1 < α := by
      dsimp only [α]
      have : ((2 * l + 2 : ℕ) : ℝ) ≤ n := mod_cast hk
      push_cast at this ⊢; linarith
    set xL : ℝ := unitJacobiZero α α (2 * l + 2) ⟨l, by omega⟩
    set xR : ℝ := unitJacobiZero α α (2 * l + 2) ⟨l + 1, by omega⟩
    have ⟨hxL_lt, hxR_gt, hxR_eq, hval_eq, hstrict⟩ := pointConstSqUnit_lt_odd_globalMax hk
    change xL < 1 / 2 at hxL_lt
    change 1 / 2 < xR at hxR_gt
    change xR = 1 - xL at hxR_eq
    change pointConstSqUnit n (2 * l + 1) hk xR = pointConstSqUnit n (2 * l + 1) hk xL at hval_eq
    change ∀ y ∈ Set.Icc (0 : ℝ) 1, y ≠ xL → y ≠ xR →
      pointConstSqUnit n (2 * l + 1) hk y < pointConstSqUnit n (2 * l + 1) hk xL at hstrict
    have hxL_Ioo : xL ∈ Set.Ioo (0 : ℝ) 1 :=
      unitJacobiZero_mem_Ioo hα hα (2 * l + 2) ⟨l, by omega⟩
    have hxR_Ioo : xR ∈ Set.Ioo (0 : ℝ) 1 :=
      unitJacobiZero_mem_Ioo hα hα (2 * l + 2) ⟨l + 1, by omega⟩
    have hlocL : IsLocalMax (pointConstSqUnit n (2 * l + 1) hk) xL :=
      isLocalMax_pointConstSqUnit_at_unitJacobiZero hk ⟨l, by omega⟩
    have hlocR : IsLocalMax (pointConstSqUnit n (2 * l + 1) hk) xR :=
      isLocalMax_pointConstSqUnit_at_unitJacobiZero hk ⟨l + 1, by omega⟩
    have hdist_eq : |xR - 1 / 2| = |xL - 1 / 2| := by
      rw [hxR_eq, show (1 - xL) - 1 / 2 = -(xL - 1 / 2) by ring, abs_neg]
    have hdist_le : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
        IsLocalMax (pointConstSqUnit n (2 * l + 1) hk) y → |xL - 1 / 2| ≤ |y - 1 / 2| := by
      intro y hy hlocy
      have hz := (isLocalMax_pointConstSqUnit_iff hk hy).mp hlocy
      rcases (eval_legendreUnitDeriv_eq_zero_iff_on_Ioo (n := n) (r := 2 * l + 2) hk hy).mp hz with
        ⟨i, hi⟩
      have hcast : (n : ℝ) - ((2 * l + 2 : ℕ) : ℝ) = α := by dsimp only [α]; push_cast; ring
      rw [hcast] at hi
      by_cases hil : i.val ≤ l
      · have hyle : y ≤ xL := by
          rw [← hi]
          exact (strictMono_unitJacobiZero hα hα (2 * l + 2)).monotone hil
        rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
      · have hil1 : l + 1 ≤ i.val := by omega
        have hxRle : xR ≤ y := by
          rw [← hi]
          exact (strictMono_unitJacobiZero hα hα (2 * l + 2)).monotone hil1
        rw [← hdist_eq, abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
    constructor
    · intro hmax
      have hx_or : x = xL ∨ x = xR := by
        by_contra hne
        push Not at hne
        have hlt := hstrict x hx hne.1 hne.2
        have hle := isMaxOn_iff.mp hmax xL (Ioo_subset_Icc_self hxL_Ioo)
        linarith
      rcases hx_or with rfl | rfl
      · exact ⟨hxL_Ioo, hlocL, hdist_le⟩
      · exact ⟨hxR_Ioo, hlocR, fun y hy hly ↦ hdist_eq ▸ hdist_le y hy hly⟩
    · rintro ⟨hxIoo, hlocx, hnear⟩
      have hleL := hnear xL hxL_Ioo hlocL
      have hgeL := hdist_le x hxIoo hlocx
      have habs_eq : |x - 1 / 2| = |xL - 1 / 2| := le_antisymm hleL hgeL
      have hx_or : x = xL ∨ x = xR := by
        rcases abs_eq_abs.mp habs_eq with hpos | hneg
        · left; linarith
        · right; linarith
      refine isMaxOn_iff.mpr fun y hy ↦ ?_
      have hval_x : pointConstSqUnit n (2 * l + 1) hk x =
          pointConstSqUnit n (2 * l + 1) hk xL := by
        rcases hx_or with rfl | rfl
        · rfl
        · exact hval_eq
      rw [hval_x]
      by_cases hyL : y = xL
      · rw [hyL]
      · by_cases hyR : y = xR
        · rw [hyR, hval_eq]
        · exact (hstrict y hy hyL hyR).le

end GlobalMaximumLocation

section RemarkLocalMinima

/-- **Simultaneous local-maximum and shifted local-minimum correspondence**:
for `k < n` and `x ∈ (0, 1)`, `x` is a local maximum of `A^2_{n,k,[0,1]}` iff `x` is a local
minimum of `A^2_{n+1,k+1,[0,1]}`. -/
theorem isLocalMax_iff_isLocalMin_succ {n k : ℕ} (hk : k < n) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    IsLocalMax (pointConstSqUnit n k hk) x ↔
      IsLocalMin (pointConstSqUnit (n + 1) (k + 1) (Nat.succ_lt_succ hk)) x := by
  rw [isLocalMax_pointConstSqUnit_iff hk hx,
    isLocalMin_pointConstSqUnit_iff (Nat.succ_lt_succ hk) hx, Nat.succ_sub_one]

/-- **Lower envelope `C_{n,k}`** for interior local minima:
`C_{n,k}(x) = A^2_{n,k,[0,1]}(x) - ((x - x^2) / (2n - k - 1)) (P_{n-1}^{(k - n + 1)}(x))^2`. -/
def auxMinEnvelope (n k : ℕ) (hk : k < n) (x : ℝ) : ℝ :=
  pointConstSqUnit n k hk x -
    ((x - x ^ 2) / (2 * (n : ℝ) - k - 1)) * ((legendreUnitDeriv (n - 1) k).eval x) ^ 2

/-- Definitional expansion of `auxMinEnvelope`. -/
theorem auxMinEnvelope_def (n k : ℕ) (hk : k < n) (x : ℝ) :
    auxMinEnvelope n k hk x =
      pointConstSqUnit n k hk x -
        ((x - x ^ 2) / (2 * (n : ℝ) - k - 1)) * ((legendreUnitDeriv (n - 1) k).eval x) ^ 2 := by
  rfl

/-- `auxMinEnvelope` is continuous on `ℝ`. -/
theorem continuous_auxMinEnvelope {n k : ℕ} (hk : k < n) :
    Continuous (auxMinEnvelope n k hk) := by
  have hEq : auxMinEnvelope n k hk = fun x ↦ pointConstSqUnit n k hk x -
      ((x - x ^ 2) / (2 * (n : ℝ) - k - 1)) * ((legendreUnitDeriv (n - 1) k).eval x) ^ 2 := rfl
  rw [hEq]
  exact (continuous_pointConstSqUnit hk).sub
    (((continuous_id.sub (continuous_id.pow 2)).div_const _).mul
      ((legendreUnitDeriv (n - 1) k).continuous.pow 2))

/-- At any zero of `P_{n-1}^{(k - n + 1)}`, `C_{n,k}(x) = A^2_{n,k,[0,1]}(x)`. -/
theorem auxMinEnvelope_eq_of_eval_zero {n k : ℕ} (hk : k < n) {x : ℝ}
    (hz : (legendreUnitDeriv (n - 1) k).eval x = 0) :
    auxMinEnvelope n k hk x = pointConstSqUnit n k hk x := by
  rw [auxMinEnvelope_def, hz, zero_pow two_ne_zero, mul_zero, sub_zero]

/-- **Exact derivative of the lower envelope `C_{n,k}`** for `1 ≤ k < n` and `x ∈ (0, 1)`:
`C'_{n,k}(x) = (1 - 2x) (k / (2n - k - 1)) (P_{n-1}^{(k - n + 1)}(x))^2`. -/
theorem hasDerivAt_auxMinEnvelope {n k : ℕ} (hk0 : 1 ≤ k) (hk : k < n) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (auxMinEnvelope n k hk)
      ((1 - 2 * x) * ((k : ℝ) / (2 * (n : ℝ) - k - 1)) *
        ((legendreUnitDeriv (n - 1) k).eval x) ^ 2) x := by
  have h1 := hasDerivAt_pointConstSqUnit hk hx
  have hquad : HasDerivAt (fun t : ℝ ↦ (t - t ^ 2) / (2 * (n : ℝ) - k - 1))
      ((1 - 2 * x) / (2 * (n : ℝ) - k - 1)) x := by
    have hsub : HasDerivAt (fun t : ℝ ↦ t - t ^ 2) (1 - 2 * x) x := by
      simpa [pow_one] using (hasDerivAt_id' x).fun_sub ((hasDerivAt_id' x).fun_pow 2)
    exact hsub.div_const (2 * (n : ℝ) - k - 1)
  have hP : HasDerivAt (fun t : ℝ ↦ ((legendreUnitDeriv (n - 1) k).eval t) ^ 2)
      (2 * (legendreUnitDeriv (n - 1) k).eval x *
        (legendreUnitDeriv (n - 1) (k + 1)).eval x) x := by
    have hp := hasDerivAt_eval_legendreUnitDeriv (n - 1) k x
    simpa [pow_one, mul_assoc] using hp.fun_pow 2
  have hsub : HasDerivAt (auxMinEnvelope n k hk)
      (-((legendreUnitDeriv (n - 1) k).eval x * (legendreUnitDeriv n (k + 1)).eval x) -
        ((1 - 2 * x) / (2 * (n : ℝ) - k - 1) * ((legendreUnitDeriv (n - 1) k).eval x) ^ 2 +
          (x - x ^ 2) / (2 * (n : ℝ) - k - 1) *
            (2 * (legendreUnitDeriv (n - 1) k).eval x *
              (legendreUnitDeriv (n - 1) (k + 1)).eval x))) x :=
    h1.fun_sub (hquad.fun_mul hP)
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨r, hr⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  have hsucc := legendreUnitDeriv_succ_k m r x
  have hode := legendreUnitDeriv_ode_gen_eval m r x
  have hden : 2 * (n : ℝ) - k - 1 ≠ 0 := by
    have : (k : ℝ) + 1 ≤ n := mod_cast hk
    linarith
  have halg :
      -((legendreUnitDeriv (n - 1) k).eval x * (legendreUnitDeriv n (k + 1)).eval x) -
        ((1 - 2 * x) / (2 * (n : ℝ) - k - 1) * ((legendreUnitDeriv (n - 1) k).eval x) ^ 2 +
          (x - x ^ 2) / (2 * (n : ℝ) - k - 1) *
            (2 * (legendreUnitDeriv (n - 1) k).eval x *
              (legendreUnitDeriv (n - 1) (k + 1)).eval x)) =
      (1 - 2 * x) * ((k : ℝ) / (2 * (n : ℝ) - k - 1)) *
        ((legendreUnitDeriv (n - 1) k).eval x) ^ 2 := by
    subst hm hr
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hden ⊢
    field_simp [hden]
    linear_combination
      -(2 * (m : ℝ) - r) * (legendreUnitDeriv m (r + 1)).eval x * hsucc -
        2 * (legendreUnitDeriv m (r + 1)).eval x * hode
  rwa [halg] at hsub

/-- **Strict increase of `C_{n,k}` on `[0, 1/2]`** for `1 ≤ k < n`. -/
theorem auxMinEnvelope_strictMonoOn_left {n k : ℕ} (hk0 : 1 ≤ k) (hk : k < n) :
    StrictMonoOn (auxMinEnvelope n k hk) (Set.Icc (0 : ℝ) (1 / 2)) := by
  refine strictMonoOn_of_hasDerivAt_nonneg_finite_zeros
    (continuous_auxMinEnvelope hk).continuousOn
    (fun x hx ↦ hasDerivAt_auxMinEnvelope hk0 hk ⟨hx.1, lt_trans hx.2 (by norm_num)⟩)
    (fun x hx ↦ ?_) ?_
  · have h1 : 0 ≤ 1 - 2 * x := by linarith [hx.2]
    have h2 : 0 ≤ (k : ℝ) / (2 * (n : ℝ) - k - 1) := by
      have : (k : ℝ) + 1 ≤ n := mod_cast hk
      exact div_nonneg (Nat.cast_nonneg k) (by linarith)
    exact mul_nonneg (mul_nonneg h1 h2) (sq_nonneg _)
  · have hsub :
        {x ∈ Set.Ioo (0 : ℝ) (1 / 2) |
          (1 - 2 * x) * ((k : ℝ) / (2 * (n : ℝ) - k - 1)) *
            ((legendreUnitDeriv (n - 1) k).eval x) ^ 2 = 0} ⊆
        ((legendreUnitDeriv (n - 1) k).roots.toFinset : Set ℝ) := by
      intro x hx
      rcases hx with ⟨hxI, hz⟩
      have h1 : 1 - 2 * x ≠ 0 := by linarith [hxI.2]
      have h2 : (k : ℝ) / (2 * (n : ℝ) - k - 1) ≠ 0 := by
        have hkn : (k : ℝ) + 1 ≤ n := mod_cast hk
        have hkpos : (0 : ℝ) < k := mod_cast hk0
        exact div_ne_zero hkpos.ne' (by linarith)
      have hp0 : (legendreUnitDeriv (n - 1) k).eval x = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero h1 h2))
      exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
        ((mem_roots (legendreUnitDeriv_ne_zero (by omega : k ≤ 2 * (n - 1)))).mpr hp0))
    exact ((legendreUnitDeriv (n - 1) k).roots.toFinset.finite_toSet).subset hsub

/-- **Strict decrease of `C_{n,k}` on `[1/2, 1]`** for `1 ≤ k < n`. -/
theorem auxMinEnvelope_strictAntiOn_right {n k : ℕ} (hk0 : 1 ≤ k) (hk : k < n) :
    StrictAntiOn (auxMinEnvelope n k hk) (Set.Icc (1 / 2 : ℝ) 1) := by
  refine strictAntiOn_of_hasDerivAt_nonpos_finite_zeros
    (continuous_auxMinEnvelope hk).continuousOn
    (fun x hx ↦ hasDerivAt_auxMinEnvelope hk0 hk ⟨lt_trans (by norm_num) hx.1, hx.2⟩)
    (fun x hx ↦ ?_) ?_
  · have h1 : 1 - 2 * x ≤ 0 := by linarith [hx.1]
    have h2 : 0 ≤ (k : ℝ) / (2 * (n : ℝ) - k - 1) := by
      have : (k : ℝ) + 1 ≤ n := mod_cast hk
      exact div_nonneg (Nat.cast_nonneg k) (by linarith)
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h1 h2) (sq_nonneg _)
  · have hsub :
        {x ∈ Set.Ioo (1 / 2 : ℝ) 1 |
          (1 - 2 * x) * ((k : ℝ) / (2 * (n : ℝ) - k - 1)) *
            ((legendreUnitDeriv (n - 1) k).eval x) ^ 2 = 0} ⊆
        ((legendreUnitDeriv (n - 1) k).roots.toFinset : Set ℝ) := by
      intro x hx
      rcases hx with ⟨hxI, hz⟩
      have h1 : 1 - 2 * x ≠ 0 := by linarith [hxI.1]
      have h2 : (k : ℝ) / (2 * (n : ℝ) - k - 1) ≠ 0 := by
        have hkn : (k : ℝ) + 1 ≤ n := mod_cast hk
        have hkpos : (0 : ℝ) < k := mod_cast hk0
        exact div_ne_zero hkpos.ne' (by linarith)
      have hp0 : (legendreUnitDeriv (n - 1) k).eval x = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero h1 h2))
      exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
        ((mem_roots (legendreUnitDeriv_ne_zero (by omega : k ≤ 2 * (n - 1)))).mpr hp0))
    exact ((legendreUnitDeriv (n - 1) k).roots.toFinset.finite_toSet).subset hsub

/-- **Strict increase of local minima on `[0, 1/2]`**:
the values of `A^2_{n,k,[0,1]}` at interior local minimum points in `[0, 1/2]` are strictly
increasing. -/
theorem pointConstSqUnit_localMin_strictMono_left {n k : ℕ} (hk0 : 1 ≤ k) (hk : k < n)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Set.Ioo (0 : ℝ) 1) (hx₂ : x₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hm₁ : IsLocalMin (pointConstSqUnit n k hk) x₁)
    (hm₂ : IsLocalMin (pointConstSqUnit n k hk) x₂)
    (hle₁ : x₁ ≤ 1 / 2) (hle₂ : x₂ ≤ 1 / 2) (hlt : x₁ < x₂) :
    pointConstSqUnit n k hk x₁ < pointConstSqUnit n k hk x₂ := by
  have hz₁ := (isLocalMin_pointConstSqUnit_iff hk hx₁).mp hm₁
  have hz₂ := (isLocalMin_pointConstSqUnit_iff hk hx₂).mp hm₂
  rw [← auxMinEnvelope_eq_of_eval_zero hk hz₁, ← auxMinEnvelope_eq_of_eval_zero hk hz₂]
  exact auxMinEnvelope_strictMonoOn_left hk0 hk ⟨hx₁.1.le, hle₁⟩ ⟨hx₂.1.le, hle₂⟩ hlt

/-- **Strict decrease of local minima on `[1/2, 1]`**:
the values of `A^2_{n,k,[0,1]}` at interior local minimum points in `[1/2, 1]` are strictly
decreasing. -/
theorem pointConstSqUnit_localMin_strictAnti_right {n k : ℕ} (hk0 : 1 ≤ k) (hk : k < n)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Set.Ioo (0 : ℝ) 1) (hx₂ : x₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hm₁ : IsLocalMin (pointConstSqUnit n k hk) x₁)
    (hm₂ : IsLocalMin (pointConstSqUnit n k hk) x₂)
    (hge₁ : 1 / 2 ≤ x₁) (hge₂ : 1 / 2 ≤ x₂) (hlt : x₁ < x₂) :
    pointConstSqUnit n k hk x₂ < pointConstSqUnit n k hk x₁ := by
  have hz₁ := (isLocalMin_pointConstSqUnit_iff hk hx₁).mp hm₁
  have hz₂ := (isLocalMin_pointConstSqUnit_iff hk hx₂).mp hm₂
  rw [← auxMinEnvelope_eq_of_eval_zero hk hz₁, ← auxMinEnvelope_eq_of_eval_zero hk hz₂]
  exact auxMinEnvelope_strictAntiOn_right hk0 hk ⟨hge₁, hx₁.2.le⟩ ⟨hge₂, hx₂.2.le⟩ hlt

end RemarkLocalMinima

end Papers.arxiv_2606_22646
