module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanuš Kameník, "On certain fine
   properties of sequence spaces" (metadata: "On Certian Fine Properties of Sequence Spaces"),
   arXiv:2609.17143 (2026-09-15; no version suffix supplied), https://arxiv.org/abs/2609.17143.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.ConjExponents
public import Papers.arxiv_2609_17143.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Count

/-!
# Discrete Weighted Hardy Inequalities

Formalizes the elementary discrete weighted Hardy inequalities needed in Section 5 of Hanuš
Kameník, *On certain fine properties of sequence spaces* (`arXiv:2609.17143`), under standard Lean
axioms: the `q = 1` case via Tonelli's theorem, the `1 < q < ∞` forward discrete weighted Hardy
inequality under the Muckenhoupt condition (`[Ben:91, Thm. 1]`), and the dual partial-sum discrete
weighted Hardy inequality used in Proposition 5.7.

## Main declarations

* `Papers.arxiv_2609_17143.discrete_hardy_one`: `q = 1` discrete weighted Hardy inequality.
* `Papers.arxiv_2609_17143.discrete_hardy_muckenhoupt_pow`: `q`-th power form of the forward
  discrete weighted Hardy inequality for conjugate exponents `1 < q, q' < ∞`.
* `Papers.arxiv_2609_17143.discrete_hardy_muckenhoupt`,
  `Papers.arxiv_2609_17143.discrete_hardy_muckenhoupt_of_rpow`: `L^q` norm forms of the forward
  discrete weighted Hardy inequality under the discrete Muckenhoupt condition.
* `Papers.arxiv_2609_17143.discrete_dual_hardy_partial`: dual partial-sum discrete weighted Hardy
  inequality `∑_n u_n (∑_{k=n}^∞ b_k)^q ≤ q^q ∑_n (∑_{k=0}^n u_k)^q u_n^{1-q} b_n^q`.

## Source correspondence

* Section 5a / Proposition 5.3 (`body.tex:457, 634-654`, citing `[Ben:91, Thm. 1]`):
  `discrete_hardy_one`, `discrete_hardy_muckenhoupt_pow`, `discrete_hardy_muckenhoupt`,
  `discrete_hardy_muckenhoupt_of_rpow`.
* Section 5b / Proposition 5.7 (`body.tex:844-850`): `discrete_dual_hardy_partial`.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2609_17143

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal

/-! ### Elementary MVT power inequalities and finite summation-by-parts helpers -/

private lemma rpow_concave_diff_le {a b α : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (b - a) * b ^ (α - 1) ≤ α⁻¹ * (b ^ α - a ^ α) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hb0 : 0 < b := lt_of_le_of_lt ha hlt
  rcases eq_or_lt_of_le ha with rfl | ha0
  · simp only [sub_zero, Real.zero_rpow hα0.ne']
    have hmul : b * b ^ (α - 1) = b ^ α := by
      calc b * b ^ (α - 1) = b ^ (1 : ℝ) * b ^ (α - 1) := by rw [Real.rpow_one]
        _ = b ^ (1 + (α - 1)) := by rw [← Real.rpow_add hb0]
        _ = b ^ α := by ring_nf
    have h1 : 1 ≤ α⁻¹ := (one_le_inv₀ hα0).2 hα1
    simpa [hmul] using mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hb0.le α)
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ α)
      (fun t ↦ α * t ^ (α - 1)) hlt
      (fun t ht ↦ (Real.hasDerivAt_rpow_const
        (Or.inl (lt_of_lt_of_le ha0 ht.1).ne')).continuousAt.continuousWithinAt)
      (fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_trans ha0 ht.1).ne'))
    have hξ0 : 0 < ξ := lt_trans ha0 hξ.1
    have hpow : b ^ (α - 1) ≤ ξ ^ (α - 1) :=
      Real.rpow_le_rpow_of_nonpos hξ0 hξ.2.le (by linarith)
    have hdiff : 0 < b - a := sub_pos.2 hlt
    rw [eq_div_iff hdiff.ne'] at hslope
    have hineq : α * ((b - a) * b ^ (α - 1)) ≤ b ^ α - a ^ α := calc
      α * ((b - a) * b ^ (α - 1)) ≤ α * ((b - a) * ξ ^ (α - 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hdiff.le) hα0.le
      _ = α * ξ ^ (α - 1) * (b - a) := by ring
      _ = b ^ α - a ^ α := hslope
    exact (le_inv_mul_iff₀ hα0).2 (by simpa [mul_comm] using hineq)

private lemma rpow_convex_diff_le {y x q : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hq : 1 ≤ q) :
    x ^ q - y ^ q ≤ q * (x - y) * x ^ (q - 1) := by
  rcases eq_or_lt_of_le hyx with rfl | hlt
  · simp
  have hx0 : 0 < x := lt_of_le_of_lt hy hlt
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ q)
    (fun t ↦ q * t ^ (q - 1)) hlt
    (fun t _ ↦ (Real.hasDerivAt_rpow_const (Or.inr hq)).continuousAt.continuousWithinAt)
    (fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_of_le_of_lt hy ht.1).ne'))
  have hpow : ξ ^ (q - 1) ≤ x ^ (q - 1) :=
    Real.rpow_le_rpow (lt_of_le_of_lt hy hξ.1).le hξ.2.le (by linarith)
  have hdiff : 0 < x - y := sub_pos.2 hlt
  rw [eq_div_iff hdiff.ne'] at hslope
  calc x ^ q - y ^ q = q * ξ ^ (q - 1) * (x - y) := hslope.symm
    _ ≤ q * x ^ (q - 1) * (x - y) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hq0.le) hdiff.le
    _ = q * (x - y) * x ^ (q - 1) := by ring

private lemma sum_range_concave_prefix {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), w k * (∑ j ∈ Finset.range (k + 1), w j) ^ (α - 1) ≤
      α⁻¹ * (∑ j ∈ Finset.range (n + 1), w j) ^ α := by
  let W : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range (k + 1), w j
  have hW_nn : ∀ k, 0 ≤ W k := fun k ↦ Finset.sum_nonneg fun j _ ↦ hw j
  induction n with
  | zero =>
      simpa [W, Real.zero_rpow hα0.ne'] using rpow_concave_diff_le le_rfl (hW_nn 0) hα0 hα1
  | succ n ih =>
      have hstep : w (n + 1) * W (n + 1) ^ (α - 1) ≤ α⁻¹ * (W (n + 1) ^ α - W n ^ α) := by
        have hdiff : w (n + 1) = W (n + 1) - W n := by
          dsimp only [W]; rw [Finset.sum_range_succ]; ring
        have hle : W n ≤ W (n + 1) := by linarith [hw (n + 1)]
        simpa [← hdiff] using rpow_concave_diff_le (hW_nn n) hle hα0 hα1
      rw [Finset.sum_range_succ]
      exact (add_le_add ih hstep).trans_eq (by dsimp only [W]; ring)

private lemma sum_Ico_concave_tail {U : ℕ → ℝ} (hUnn : ∀ n, 0 ≤ U n)
    (hUanti : ∀ n, U (n + 1) ≤ U n) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {k N : ℕ}
    (hkN : k ≤ N) :
    ∑ n ∈ Finset.Ico k N, (U n - U (n + 1)) * U n ^ (α - 1) ≤ α⁻¹ * (U k ^ α - U N ^ α) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkN
  induction d with
  | zero => simp
  | succ d ih =>
      have hkd : k ≤ k + d := Nat.le_add_right k d
      rw [← add_assoc, Finset.sum_Ico_succ_top hkd]
      have hstep := rpow_concave_diff_le (hUnn (k + d + 1)) (hUanti (k + d)) hα0 hα1
      exact (add_le_add (ih hkd) hstep).trans_eq (by ring)

private lemma sum_range_partial_abel (u X : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, (∑ k ∈ Finset.range (n + 1), u k) * (X n - X (n + 1)) =
      (∑ k ∈ Finset.range N, u k * X k) - (∑ k ∈ Finset.range N, u k) * X N := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
      ring

private lemma sum_range_sum_range_succ_swap {M : Type*} [AddCommMonoid M] (N : ℕ)
    (G : ℕ → ℕ → M) :
    ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1), G n k =
      ∑ k ∈ Finset.range N, ∑ n ∈ Finset.Ico k N, G n k := by
  have hL : ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1), G n k =
      ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N, if k ≤ n then G n k else 0 := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnN := Finset.mem_range.1 hn
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  have hR : ∑ k ∈ Finset.range N, ∑ n ∈ Finset.range N, (if k ≤ n then G n k else 0) =
      ∑ k ∈ Finset.range N, ∑ n ∈ Finset.Ico k N, G n k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN := Finset.mem_range.1 hk
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hL, Finset.sum_comm, hR]

/-! ### Discrete weighted Hardy inequality for `q = 1` -/

/-- Discrete weighted Hardy inequality for `q = 1`: if `∑_{n ≥ k} u_n ≤ A v_k` for all `k`, then
`∑_n u_n (∑_{k=0}^n f_k) ≤ A ∑_k v_k f_k`. -/
theorem discrete_hardy_one {u v f : ℕ → ℝ≥0∞} {A : ℝ≥0}
    (hM : ∀ k : ℕ, (∑' n : ℕ, if k ≤ n then u n else 0) ≤ (A : ℝ≥0∞) * v k) :
    (∑' n : ℕ, u n * ∑ k ∈ Finset.range (n + 1), f k) ≤ (A : ℝ≥0∞) * ∑' k : ℕ, v k * f k := by
  have hstep : ∀ n : ℕ, u n * (∑ k ∈ Finset.range (n + 1), f k) =
      ∑' k : ℕ, if k ≤ n then u n * f k else 0 := fun n ↦ by
    have hsum : (∑ k ∈ Finset.range (n + 1), f k) = ∑' k : ℕ, if k ≤ n then f k else 0 := by
      rw [tsum_eq_sum (s := Finset.range (n + 1))]
      · exact Finset.sum_congr rfl fun k hk ↦
          (ite_eq_left_iff.2 fun h ↦ absurd (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) h).symm
      · intro k hk
        exact ite_eq_right_iff.2 fun h ↦ absurd (Finset.mem_range.2 (Nat.lt_succ_of_le h)) hk
    rw [hsum, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    split_ifs <;> simp
  calc (∑' n : ℕ, u n * ∑ k ∈ Finset.range (n + 1), f k)
      = ∑' n : ℕ, ∑' k : ℕ, if k ≤ n then u n * f k else 0 := tsum_congr hstep
    _ = ∑' k : ℕ, ∑' n : ℕ, if k ≤ n then u n * f k else 0 := tsum_comm
    _ = ∑' k : ℕ, (∑' n : ℕ, if k ≤ n then u n else 0) * f k := by
        refine tsum_congr fun k ↦ ?_
        rw [← ENNReal.tsum_mul_right]
        exact tsum_congr fun n ↦ by split_ifs <;> simp
    _ ≤ ∑' k : ℕ, ((A : ℝ≥0∞) * v k) * f k :=
        tsum_le_tsum fun k ↦ mul_le_mul_of_nonneg_right (hM k) zero_le
    _ = (A : ℝ≥0∞) * ∑' k : ℕ, v k * f k := by
        simp only [mul_assoc, ENNReal.tsum_mul_left]

/-! ### Discrete weighted Hardy inequality for `1 < q < ∞` (`[Ben:91]`) -/

/-- Forward discrete weighted Hardy inequality (`q`-th power form) for conjugate exponents
`1 < q, q' < ∞` under the discrete Muckenhoupt condition. -/
theorem discrete_hardy_muckenhoupt_pow {q q' : ℝ} (hq : q.HolderConjugate q')
    {u v f : ℕ → ℝ≥0∞} {A : ℝ≥0} (hv : ∀ n : ℕ, 0 < v n ∧ v n < ∞)
    (hM : ∀ n : ℕ, (∑' k : ℕ, if n ≤ k then u k else 0) *
      (∑ k ∈ Finset.range (n + 1), (v k) ^ (1 - q')) ^ (q - 1) ≤ (A : ℝ≥0∞) ^ q) :
    (∑' n : ℕ, u n * (∑ k ∈ Finset.range (n + 1), f k) ^ q) ≤
      ENNReal.ofReal (q * q' ^ (q - 1)) * (A : ℝ≥0∞) ^ q * ∑' n : ℕ, v n * (f n) ^ q := by
  have hq1 : 1 < q := (Real.holderConjugate_iff.1 hq).1
  have hq0 : 0 < q := lt_trans zero_lt_one hq1
  have hq'1 : 1 < q' := (Real.holderConjugate_iff.1 hq.symm).1
  have hq'0 : 0 < q' := lt_trans zero_lt_one hq'1
  have hqm1 : 0 < q - 1 := hq.sub_one_pos
  have hq_inv : 1 / q ≤ 1 := (div_le_one hq0).2 hq1.le
  have hq'_inv : 1 / q' ≤ 1 := (div_le_one hq'0).2 hq'1.le
  let w : ℕ → ℝ≥0∞ := fun k ↦ (v k) ^ (1 - q')
  let W : ℕ → ℝ≥0∞ := fun n ↦ ∑ k ∈ Finset.range (n + 1), w k
  let U : ℕ → ℝ≥0∞ := fun n ↦ ∑' k : ℕ, if n ≤ k then u k else 0
  have hw_pos : ∀ k, 0 < w k := fun k ↦ ENNReal.rpow_pos (hv k).1 (hv k).2.ne
  have hw_lt : ∀ k, w k < ∞ :=
    fun k ↦ (ENNReal.rpow_ne_top_of_nonneg' (hv k).1 (hv k).2.ne).lt_top
  have hW_pos : ∀ n, 0 < W n := fun n ↦ lt_of_lt_of_le (hw_pos 0)
    (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_range.2 (Nat.succ_pos n)))
  have hW_lt : ∀ n, W n < ∞ := fun n ↦ ENNReal.sum_lt_top.2 fun k _ ↦ hw_lt k
  have hU_lt : ∀ n, U n < ∞ := fun n ↦ by
    have hWp : 0 < W n ^ (q - 1) := ENNReal.rpow_pos (hW_pos n) (hW_lt n).ne
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    have hmul : U n * W n ^ (q - 1) = ∞ := by rw [htop, ENNReal.top_mul hWp.ne']
    have hle := (hM n).trans_lt (ENNReal.rpow_lt_top_of_nonneg hq0.le ENNReal.coe_ne_top)
    rw [hmul] at hle; exact lt_irrefl ∞ hle
  by_cases hA0 : A = 0
  · subst hA0
    have hU0 : ∀ n, U n = 0 := fun n ↦ by
      have hWp : 0 < W n ^ (q - 1) := ENNReal.rpow_pos (hW_pos n) (hW_lt n).ne
      have hle := hM n
      simp only [ENNReal.coe_zero, ENNReal.zero_rpow_of_pos hq0, nonpos_iff_eq_zero,
        mul_eq_zero] at hle
      exact hle.resolve_right hWp.ne'
    have hu0 : ∀ n, u n = 0 := fun n ↦ by
      have hle : u n ≤ U n := by simpa using le_tsum (fun k ↦ if n ≤ k then u k else 0) n
      exact nonpos_iff_eq_zero.1 (hle.trans_eq (hU0 n))
    simp [hu0]
  have hA : 0 < A := pos_iff_ne_zero.2 hA0
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N ↦ ?_
  have hinner : ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), f k) ^ q ≤
      ENNReal.ofReal (q' ^ (q / q')) * W n ^ (q / q' ^ 2) *
        ∑ k ∈ Finset.range (n + 1), v k * (f k) ^ q * W k ^ (1 / q') := fun n ↦ by
    let a : ℕ → ℝ≥0∞ := fun k ↦ f k * w k ^ (-(1 / q')) * W k ^ (1 / (q * q'))
    let b : ℕ → ℝ≥0∞ := fun k ↦ w k ^ (1 / q') * W k ^ (-(1 / (q * q')))
    have hsplit : ∑ k ∈ Finset.range (n + 1), f k = ∑ k ∈ Finset.range (n + 1), a k * b k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hprod1 : w k ^ (-(1 / q')) * w k ^ (1 / q') = 1 := by
        rw [← ENNReal.rpow_add _ _ (hw_pos k).ne' (hw_lt k).ne, neg_add_cancel, ENNReal.rpow_zero]
      have hprod2 : W k ^ (1 / (q * q')) * W k ^ (-(1 / (q * q'))) = 1 := by
        rw [← ENNReal.rpow_add _ _ (hW_pos k).ne' (hW_lt k).ne, add_neg_cancel, ENNReal.rpow_zero]
      dsimp only [a, b]
      calc f k = f k * 1 * 1 := by simp
        _ = f k * (w k ^ (-(1 / q')) * w k ^ (1 / q')) *
              (W k ^ (1 / (q * q')) * W k ^ (-(1 / (q * q')))) := by rw [hprod1, hprod2]
        _ = (f k * w k ^ (-(1 / q')) * W k ^ (1 / (q * q'))) *
              (w k ^ (1 / q') * W k ^ (-(1 / (q * q')))) := by ring
    have hholder := ENNReal.inner_le_Lp_mul_Lq (Finset.range (n + 1)) a b hq
    have hpow := ENNReal.rpow_le_rpow hholder hq0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hq0.ne', ENNReal.rpow_one, one_div] at hpow
    have hmul_qq' : q + q' = q * q' := by
      have hinv := hq.inv_add_inv_eq_one
      field_simp [hq0.ne', hq'0.ne'] at hinv; linarith
    have hA_eq : ∑ k ∈ Finset.range (n + 1), a k ^ q =
        ∑ k ∈ Finset.range (n + 1), v k * (f k) ^ q * W k ^ (1 / q') := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hexp_w : (1 - q') * -(1 / q') * q = 1 := by
        field_simp [hq0.ne', hq'0.ne']; linarith
      have hexp_W : 1 / (q * q') * q = 1 / q' := by field_simp [hq0.ne', hq'0.ne']
      dsimp only [a, w]
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul]
      rw [hexp_W, hexp_w, ENNReal.rpow_one]; ring
    have hB_le : ∑ k ∈ Finset.range (n + 1), b k ^ q' ≤
        ENNReal.ofReal q' * W n ^ (1 / q') := by
      have hterm : ∑ k ∈ Finset.range (n + 1), b k ^ q' =
          ENNReal.ofReal (∑ k ∈ Finset.range (n + 1),
            (w k).toReal * (∑ j ∈ Finset.range (k + 1), (w j).toReal) ^ (1 / q' - 1)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg ENNReal.toReal_nonneg
          (Real.rpow_nonneg (Finset.sum_nonneg fun j _ ↦ ENNReal.toReal_nonneg) _)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hWreal : (W k).toReal = ∑ j ∈ Finset.range (k + 1), (w j).toReal :=
          ENNReal.toReal_sum fun j _ ↦ (hw_lt j).ne
        have hexp_b2 : -(1 / (q * q')) * q' = 1 / q' - 1 := by
          have hinv := hq.inv_add_inv_eq_one
          simp only [← one_div] at hinv
          rw [show 1 / q' - 1 = -(1 / q) by linarith]; field_simp [hq0.ne', hq'0.ne']
        have hb1 : (w k ^ (1 / q')) ^ q' = w k := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hq'0.ne', ENNReal.rpow_one]
        have hb2 : (W k ^ (-(1 / (q * q')))) ^ q' = W k ^ (1 / q' - 1) := by
          rw [← ENNReal.rpow_mul, hexp_b2]
        dsimp only [b]
        calc (w k ^ (1 / q') * W k ^ (-(1 / (q * q')))) ^ q'
            = (w k ^ (1 / q')) ^ q' * (W k ^ (-(1 / (q * q')))) ^ q' :=
              ENNReal.mul_rpow_of_nonneg _ _ hq'0.le
          _ = w k * W k ^ (1 / q' - 1) := by rw [hb1, hb2]
          _ = ENNReal.ofReal (w k).toReal * ENNReal.ofReal ((W k).toReal ^ (1 / q' - 1)) := by
              rw [ENNReal.ofReal_toReal (hw_lt k).ne,
                ← ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos (hW_pos k).ne' (hW_lt k).ne),
                ENNReal.ofReal_toReal (hW_lt k).ne]
          _ = ENNReal.ofReal ((w k).toReal *
                (∑ j ∈ Finset.range (k + 1), (w j).toReal) ^ (1 / q' - 1)) := by
              rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, hWreal]
      rw [hterm]
      have hconc := sum_range_concave_prefix (w := fun j ↦ (w j).toReal)
        (fun j ↦ ENNReal.toReal_nonneg) (one_div_pos.2 hq'0) hq'_inv n
      simp only [one_div, inv_inv] at hconc
      have hW_eq : (W n).toReal = ∑ j ∈ Finset.range (n + 1), (w j).toReal :=
        ENNReal.toReal_sum fun j _ ↦ (hw_lt j).ne
      rw [← one_div, ← hW_eq] at hconc
      refine (ENNReal.ofReal_le_ofReal hconc).trans_eq ?_
      rw [ENNReal.ofReal_mul hq'0.le,
        ← ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos (hW_pos n).ne' (hW_lt n).ne),
        ENNReal.ofReal_toReal (hW_lt n).ne]
    have hBq_le : (∑ k ∈ Finset.range (n + 1), b k ^ q') ^ (q'⁻¹ * q) ≤
        ENNReal.ofReal (q' ^ (q / q')) * W n ^ (q / q' ^ 2) := by
      have hpow_nn : 0 ≤ q'⁻¹ * q := mul_nonneg (inv_nonneg.2 hq'0.le) hq0.le
      calc (∑ k ∈ Finset.range (n + 1), b k ^ q') ^ (q'⁻¹ * q)
          ≤ (ENNReal.ofReal q' * W n ^ (1 / q')) ^ (q'⁻¹ * q) :=
            ENNReal.rpow_le_rpow hB_le hpow_nn
        _ = (ENNReal.ofReal q') ^ (q'⁻¹ * q) * (W n ^ (1 / q')) ^ (q'⁻¹ * q) :=
            ENNReal.mul_rpow_of_nonneg _ _ hpow_nn
        _ = ENNReal.ofReal (q' ^ (q / q')) * W n ^ (q / q' ^ 2) := by
            rw [ENNReal.ofReal_rpow_of_pos hq'0, ← ENNReal.rpow_mul,
              show q'⁻¹ * q = q / q' by ring, show 1 / q' * (q / q') = q / q' ^ 2 by ring]
    rw [hsplit]
    calc (∑ k ∈ Finset.range (n + 1), a k * b k) ^ q
        ≤ (∑ k ∈ Finset.range (n + 1), a k ^ q) *
            (∑ k ∈ Finset.range (n + 1), b k ^ q') ^ (q'⁻¹ * q) := hpow
      _ ≤ (∑ k ∈ Finset.range (n + 1), v k * (f k) ^ q * W k ^ (1 / q')) *
            (ENNReal.ofReal (q' ^ (q / q')) * W n ^ (q / q' ^ 2)) := by
          rw [hA_eq]; exact mul_le_mul_of_nonneg_left hBq_le zero_le
      _ = ENNReal.ofReal (q' ^ (q / q')) * W n ^ (q / q' ^ 2) *
            ∑ k ∈ Finset.range (n + 1), v k * (f k) ^ q * W k ^ (1 / q') := by ring
  have houter_sum : ∀ k ∈ Finset.range N,
      (∑ n ∈ Finset.Ico k N, u n * W n ^ (q / q' ^ 2)) * W k ^ (1 / q') ≤
        ENNReal.ofReal q * (A : ℝ≥0∞) ^ q := fun k hkN ↦ by
    have hM_real : ∀ n : ℕ, (U n).toReal * (W n).toReal ^ (q - 1) ≤ (A : ℝ) ^ q := fun n ↦ by
      have h1 := ENNReal.toReal_mono
        (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.coe_ne_top) (hM n)
      dsimp only [U, W] at h1 ⊢
      rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
        ENNReal.coe_toReal] at h1
    have hterm_le : ∀ n : ℕ, u n * W n ^ (q / q' ^ 2) ≤
        ENNReal.ofReal ((A : ℝ) ^ (q - 1)) *
          ENNReal.ofReal (((U n).toReal - (U (n + 1)).toReal) * (U n).toReal ^ (1 / q - 1)) :=
      fun n ↦ by
        have hU_step : U n = u n + U (n + 1) := by
          dsimp only [U]
          have hsub : (fun m : ℕ ↦ if n ≤ m then u m else 0) = fun m ↦
              (if m = n then u n else 0) + (if n + 1 ≤ m then u m else 0) := by
            ext m; split_ifs <;> simp_all <;> omega
          rw [hsub, tsum_add, tsum_ite_eq]
        have hu_lt : u n < ∞ :=
          lt_of_le_of_lt (by simpa using le_tsum (fun m ↦ if n ≤ m then u m else 0) n) (hU_lt n)
        have hu_real : (u n).toReal = (U n).toReal - (U (n + 1)).toReal := by
          have := congrArg ENNReal.toReal hU_step
          rw [ENNReal.toReal_add hu_lt.ne (hU_lt (n + 1)).ne] at this; linarith
        rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := U n)) with hUn0 | hUn_pos
        · have hU0 : U n = 0 := ((ENNReal.toReal_eq_zero_iff (U n)).1 hUn0.symm).resolve_right
            (hU_lt n).ne
          have hu0 : u n = 0 := nonpos_iff_eq_zero.1
            ((by simpa using le_tsum (fun m ↦ if n ≤ m then u m else 0) n : u n ≤ U n).trans_eq
              hU0)
          simp [hu0]
        · have hW_bnd : (W n).toReal ≤ ((A : ℝ) ^ q / (U n).toReal) ^ (q' / q) := by
            have h1 : (W n).toReal ^ (q - 1) ≤ (A : ℝ) ^ q / (U n).toReal :=
              (le_div_iff₀ hUn_pos).2 (by linarith [hM_real n])
            have h2 := Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _) h1
              (inv_nonneg.2 hqm1.le)
            rw [← Real.rpow_mul ENNReal.toReal_nonneg, mul_inv_cancel₀ hqm1.ne',
              Real.rpow_one] at h2
            have hexp : (q - 1)⁻¹ = q' / q := by
              have := hq.sub_one_mul_conj
              field_simp [hqm1.ne', hq0.ne']; linarith
            exact hexp ▸ h2
          have hW_pow : (W n).toReal ^ (q / q' ^ 2) ≤
              (A : ℝ) ^ (q - 1) * (U n).toReal ^ (1 / q - 1) := by
            have hq2_nn : 0 ≤ q / q' ^ 2 := by positivity
            have h1 := Real.rpow_le_rpow ENNReal.toReal_nonneg hW_bnd hq2_nn
            have hmul_exp : q' / q * (q / q' ^ 2) = 1 / q' := by field_simp [hq0.ne', hq'0.ne']
            have hAq_nn : 0 ≤ (A : ℝ) ^ q := Real.rpow_nonneg (NNReal.coe_nonneg A) q
            have hA_exp : q * (1 / q') = q - 1 := by
              rw [mul_one_div]; exact hq.div_conj_eq_sub_one
            have hU_exp : -(1 / q') = 1 / q - 1 := by
              have hinv := hq.inv_add_inv_eq_one
              simp only [← one_div] at hinv; linarith
            rw [← Real.rpow_mul (div_nonneg hAq_nn hUn_pos.le), hmul_exp,
              Real.div_rpow hAq_nn hUn_pos.le, ← Real.rpow_mul (NNReal.coe_nonneg A), hA_exp,
              div_eq_mul_inv _ ((U n).toReal ^ (1 / q')), ← Real.rpow_neg hUn_pos.le, hU_exp] at h1
            exact h1
          have hmul_real : (u n).toReal * (W n).toReal ^ (q / q' ^ 2) ≤
              (A : ℝ) ^ (q - 1) * (((U n).toReal - (U (n + 1)).toReal) *
                (U n).toReal ^ (1 / q - 1)) := by
            rw [← hu_real, mul_left_comm]
            exact mul_le_mul_of_nonneg_left hW_pow ENNReal.toReal_nonneg
          calc u n * W n ^ (q / q' ^ 2)
              = ENNReal.ofReal (u n).toReal *
                  (ENNReal.ofReal (W n).toReal) ^ (q / q' ^ 2) := by
                rw [ENNReal.ofReal_toReal hu_lt.ne, ENNReal.ofReal_toReal (hW_lt n).ne]
            _ = ENNReal.ofReal ((u n).toReal * (W n).toReal ^ (q / q' ^ 2)) := by
                rw [ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos (hW_pos n).ne' (hW_lt n).ne),
                  ENNReal.ofReal_mul ENNReal.toReal_nonneg]
            _ ≤ ENNReal.ofReal ((A : ℝ) ^ (q - 1) * (((U n).toReal - (U (n + 1)).toReal) *
                  (U n).toReal ^ (1 / q - 1))) := ENNReal.ofReal_le_ofReal hmul_real
            _ = ENNReal.ofReal ((A : ℝ) ^ (q - 1)) *
                  ENNReal.ofReal (((U n).toReal - (U (n + 1)).toReal) *
                    (U n).toReal ^ (1 / q - 1)) :=
                ENNReal.ofReal_mul (Real.rpow_nonneg (NNReal.coe_nonneg A) _)
    have hUanti : ∀ n, (U (n + 1)).toReal ≤ (U n).toReal := fun n ↦ by
      refine ENNReal.toReal_mono (hU_lt n).ne (tsum_le_tsum fun m ↦ ?_)
      split_ifs <;> first | exact le_rfl | exact zero_le | omega
    have hconc := sum_Ico_concave_tail (fun n ↦ ENNReal.toReal_nonneg (a := U n)) hUanti
      (one_div_pos.2 hq0) hq_inv (Finset.mem_range.1 hkN).le
    have hconc' : ∑ n ∈ Finset.Ico k N,
          ((U n).toReal - (U (n + 1)).toReal) * (U n).toReal ^ (1 / q - 1) ≤
        q * (U k).toReal ^ (1 / q) := by
      have hU_nonneg : 0 ≤ (U N).toReal ^ (1 / q) := Real.rpow_nonneg ENNReal.toReal_nonneg _
      simp only [one_div, inv_inv] at hconc; rw [← one_div] at hconc
      linarith [mul_le_mul_of_nonneg_left (sub_le_self ((U k).toReal ^ (1 / q)) hU_nonneg) hq0.le]
    have hsum_ico : ∑ n ∈ Finset.Ico k N, u n * W n ^ (q / q' ^ 2) ≤
        ENNReal.ofReal ((A : ℝ) ^ (q - 1)) * ENNReal.ofReal q * U k ^ (1 / q) := calc
      ∑ n ∈ Finset.Ico k N, u n * W n ^ (q / q' ^ 2)
        ≤ ∑ n ∈ Finset.Ico k N, ENNReal.ofReal ((A : ℝ) ^ (q - 1)) *
            ENNReal.ofReal (((U n).toReal - (U (n + 1)).toReal) *
              (U n).toReal ^ (1 / q - 1)) := Finset.sum_le_sum fun n _ ↦ hterm_le n
      _ = ENNReal.ofReal ((A : ℝ) ^ (q - 1)) * ENNReal.ofReal (∑ n ∈ Finset.Ico k N,
            ((U n).toReal - (U (n + 1)).toReal) * (U n).toReal ^ (1 / q - 1)) := by
          rw [← Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun n _ ↦ mul_nonneg
            (sub_nonneg.2 (hUanti n)) (Real.rpow_nonneg ENNReal.toReal_nonneg _)]
      _ ≤ ENNReal.ofReal ((A : ℝ) ^ (q - 1)) * ENNReal.ofReal (q * (U k).toReal ^ (1 / q)) :=
          mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hconc') zero_le
      _ = ENNReal.ofReal ((A : ℝ) ^ (q - 1)) * ENNReal.ofReal q * U k ^ (1 / q) := by
          rw [ENNReal.ofReal_mul hq0.le,
            ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (one_div_nonneg.2 hq0.le),
            ENNReal.ofReal_toReal (hU_lt k).ne, mul_assoc]
    have hMk : U k ^ (1 / q) * W k ^ (1 / q') ≤ (A : ℝ≥0∞) := by
      have hr := ENNReal.rpow_le_rpow (hM k) (one_div_nonneg.2 hq0.le)
      have hinv := hq.one_sub_inv
      simp only [← one_div] at hinv
      have hW_exp : (q - 1) * (1 / q) = 1 / q' := by
        rw [one_div, ← div_eq_mul_inv, sub_div, div_self hq0.ne', hinv]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hq0.le), ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one, hW_exp] at hr
      exact hr
    have hA_coe : ENNReal.ofReal ((A : ℝ) ^ (q - 1)) = (A : ℝ≥0∞) ^ (q - 1) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg A) hqm1.le, ENNReal.ofReal_coe_nnreal]
    calc (∑ n ∈ Finset.Ico k N, u n * W n ^ (q / q' ^ 2)) * W k ^ (1 / q')
        ≤ (ENNReal.ofReal ((A : ℝ) ^ (q - 1)) * ENNReal.ofReal q * U k ^ (1 / q)) *
            W k ^ (1 / q') := mul_le_mul_of_nonneg_right hsum_ico zero_le
      _ = ENNReal.ofReal q * (A : ℝ≥0∞) ^ (q - 1) * (U k ^ (1 / q) * W k ^ (1 / q')) := by
          rw [hA_coe]; ring
      _ ≤ ENNReal.ofReal q * (A : ℝ≥0∞) ^ (q - 1) * (A : ℝ≥0∞) :=
          mul_le_mul_of_nonneg_left hMk zero_le
      _ = ENNReal.ofReal q * (A : ℝ≥0∞) ^ q := by
          conv_lhs => rhs; rw [← ENNReal.rpow_one (A : ℝ≥0∞)]
          rw [mul_assoc, ← ENNReal.rpow_add _ _ (ENNReal.coe_pos.2 hA).ne' ENNReal.coe_ne_top,
            sub_add_cancel]
  calc ∑ n ∈ Finset.range N, u n * (∑ k ∈ Finset.range (n + 1), f k) ^ q
      ≤ ∑ n ∈ Finset.range N, u n * (ENNReal.ofReal (q' ^ (q / q')) * W n ^ (q / q' ^ 2) *
          ∑ k ∈ Finset.range (n + 1), v k * (f k) ^ q * W k ^ (1 / q')) :=
        Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (hinner n) zero_le
    _ = ENNReal.ofReal (q' ^ (q / q')) * ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1),
          (u n * W n ^ (q / q' ^ 2)) * (v k * (f k) ^ q * W k ^ (1 / q')) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
        simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ENNReal.ofReal (q' ^ (q / q')) * ∑ k ∈ Finset.range N,
          ((∑ n ∈ Finset.Ico k N, u n * W n ^ (q / q' ^ 2)) * W k ^ (1 / q')) *
            (v k * (f k) ^ q) := by
        rw [sum_range_sum_range_succ_swap]; congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ ↦ by ring
    _ ≤ ENNReal.ofReal (q' ^ (q / q')) * ∑ k ∈ Finset.range N,
          (ENNReal.ofReal q * (A : ℝ≥0∞) ^ q) * (v k * (f k) ^ q) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦
          mul_le_mul_of_nonneg_right (houter_sum k hk) zero_le) zero_le
    _ = ENNReal.ofReal (q * q' ^ (q - 1)) * (A : ℝ≥0∞) ^ q *
          ∑ k ∈ Finset.range N, v k * (f k) ^ q := by
        rw [← Finset.mul_sum, ← mul_assoc, mul_left_comm (ENNReal.ofReal (q' ^ (q / q'))),
          ← mul_assoc, ← ENNReal.ofReal_mul hq0.le, hq.div_conj_eq_sub_one]
    _ ≤ ENNReal.ofReal (q * q' ^ (q - 1)) * (A : ℝ≥0∞) ^ q * ∑' n : ℕ, v n * (f n) ^ q :=
        mul_le_mul_of_nonneg_left (sum_le_tsum (Finset.range N)) zero_le

/-- Forward discrete weighted Hardy inequality (`L^q` norm form) for conjugate exponents
`1 < q, q' < ∞` under the discrete Muckenhoupt condition. -/
theorem discrete_hardy_muckenhoupt {q q' : ℝ} (hq : q.HolderConjugate q')
    {u v f : ℕ → ℝ≥0∞} {A : ℝ≥0} (hv : ∀ n : ℕ, 0 < v n ∧ v n < ∞)
    (hM : ∀ n : ℕ, (∑' k : ℕ, if n ≤ k then u k else 0) *
      (∑ k ∈ Finset.range (n + 1), (v k) ^ (1 - q')) ^ (q - 1) ≤ (A : ℝ≥0∞) ^ q) :
    (∑' n : ℕ, u n * (∑ k ∈ Finset.range (n + 1), f k) ^ q) ^ (1 / q) ≤
      ENNReal.ofReal (q ^ (1 / q) * q' ^ (1 / q')) * (A : ℝ≥0∞) *
        (∑' n : ℕ, v n * (f n) ^ q) ^ (1 / q) := by
  have hq0 : 0 < q := lt_trans zero_lt_one (Real.holderConjugate_iff.1 hq).1
  have hq'0 : 0 < q' := lt_trans zero_lt_one (Real.holderConjugate_iff.1 hq.symm).1
  have hpow := ENNReal.rpow_le_rpow (discrete_hardy_muckenhoupt_pow hq hv hM (f := f))
    (one_div_nonneg.2 hq0.le)
  have hexp : (q - 1) * (1 / q) = 1 / q' := by
    have hinv := hq.one_sub_inv
    simp only [← one_div] at hinv
    rw [one_div, ← div_eq_mul_inv, sub_div, div_self hq0.ne', hinv]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hq0.le),
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hq0.le),
    ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_pos (mul_pos hq0 (Real.rpow_pos_of_pos hq'0 _)),
    Real.mul_rpow hq0.le (Real.rpow_nonneg hq'0.le _), ← Real.rpow_mul hq'0.le, hexp] at hpow
  exact hpow

/-- Forward discrete weighted Hardy inequality (`L^q` norm form) from the `(1/q, 1/q')`
Muckenhoupt bound `U_n^{1/q} W_n^{1/q'} ≤ A`. -/
theorem discrete_hardy_muckenhoupt_of_rpow {q q' : ℝ} (hq : q.HolderConjugate q')
    {u v f : ℕ → ℝ≥0∞} {A : ℝ≥0} (hv : ∀ n : ℕ, 0 < v n ∧ v n < ∞)
    (hM : ∀ n : ℕ, (∑' k : ℕ, if n ≤ k then u k else 0) ^ (1 / q) *
      (∑ k ∈ Finset.range (n + 1), (v k) ^ (1 - q')) ^ (1 / q') ≤ (A : ℝ≥0∞)) :
    (∑' n : ℕ, u n * (∑ k ∈ Finset.range (n + 1), f k) ^ q) ^ (1 / q) ≤
      ENNReal.ofReal (q ^ (1 / q) * q' ^ (1 / q')) * (A : ℝ≥0∞) *
        (∑' n : ℕ, v n * (f n) ^ q) ^ (1 / q) := by
  have hq0 : 0 < q := lt_trans zero_lt_one (Real.holderConjugate_iff.1 hq).1
  refine discrete_hardy_muckenhoupt hq hv fun n ↦ ?_
  have hr := ENNReal.rpow_le_rpow (hM n) hq0.le
  have hexp : 1 / q' * q = q - 1 := by
    rw [one_div_mul_eq_div]; exact hq.div_conj_eq_sub_one
  rwa [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hq0.ne', ENNReal.rpow_one, hexp] at hr

/-! ### Dual partial-sum discrete weighted Hardy inequality -/

/-- Dual partial-sum discrete weighted Hardy inequality: for `1 ≤ q` and positive finite weights
`u_n ∈ (0, ∞)`, `∑_n u_n (∑_{k=n}^∞ b_k)^q ≤ q^q ∑_n (∑_{k=0}^n u_k)^q u_n^{1-q} b_n^q`. -/
theorem discrete_dual_hardy_partial {q : ℝ} (hq : 1 ≤ q) {u b : ℕ → ℝ≥0∞}
    (hu : ∀ n : ℕ, 0 < u n ∧ u n < ∞) :
    (∑' n : ℕ, u n * (∑' k : ℕ, if n ≤ k then b k else 0) ^ q) ≤
      ENNReal.ofReal (q ^ q) *
        ∑' n : ℕ, (∑ k ∈ Finset.range (n + 1), u k) ^ q * (u n) ^ (1 - q) * (b n) ^ q := by
  rcases eq_or_lt_of_le hq with rfl | hq1
  · simp only [Real.rpow_one, ENNReal.rpow_one, sub_self, ENNReal.rpow_zero, mul_one,
      ENNReal.ofReal_one, one_mul]
    have hEq : (∑' n : ℕ, u n * ∑' k : ℕ, if n ≤ k then b k else 0) =
        ∑' k : ℕ, (∑ n ∈ Finset.range (k + 1), u n) * b k := by
      calc (∑' n : ℕ, u n * ∑' k : ℕ, if n ≤ k then b k else 0)
          = ∑' n : ℕ, ∑' k : ℕ, if n ≤ k then u n * b k else 0 := tsum_congr fun n ↦ by
            rw [← ENNReal.tsum_mul_left]
            exact tsum_congr fun k ↦ by split_ifs <;> simp
        _ = ∑' k : ℕ, ∑' n : ℕ, if n ≤ k then u n * b k else 0 := tsum_comm
        _ = ∑' k : ℕ, (∑ n ∈ Finset.range (k + 1), u n) * b k := tsum_congr fun k ↦ by
            rw [show (fun n ↦ if n ≤ k then u n * b k else 0) =
                fun n ↦ (if n ≤ k then u n else 0) * b k from funext fun n ↦ by
                  split_ifs <;> simp,
              ENNReal.tsum_mul_right, tsum_eq_sum (s := Finset.range (k + 1))]
            · exact congrArg (· * b k) (Finset.sum_congr rfl fun n hn ↦
                ite_eq_left_iff.2 fun h ↦ absurd (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)) h)
            · intro n hn
              exact ite_eq_right_iff.2 fun h ↦
                absurd (Finset.mem_range.2 (Nat.lt_succ_of_le h)) hn
    exact le_of_eq hEq
  have hq0 : 0 < q := lt_trans zero_lt_one hq1
  let q' := Real.conjExponent q
  have hq' : q.HolderConjugate q' := Real.HolderConjugate.conjExponent hq1
  have hq'0 : 0 < q' := lt_trans zero_lt_one (Real.holderConjugate_iff.1 hq'.symm).1
  let bTrunc : ℕ → ℕ → ℝ≥0∞ := fun N k ↦ if k < N then b k else 0
  have hb_mono : ∀ n : ℕ, Monotone (fun N k ↦ if n ≤ k then bTrunc N k else 0) :=
    fun n N M hNM k ↦ by
      dsimp only [bTrunc]; split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have hb_sup : ∀ n : ℕ, (∑' k : ℕ, if n ≤ k then b k else 0) =
      ⨆ N : ℕ, ∑' k : ℕ, if n ≤ k then bTrunc N k else 0 := fun n ↦ by
    have hsup_pt : ∀ k : ℕ, (if n ≤ k then b k else 0) =
        ⨆ N : ℕ, if n ≤ k then bTrunc N k else 0 := fun k ↦ by
      apply le_antisymm
      · refine le_iSup_of_le (k + 1) ?_
        dsimp only [bTrunc]; split_ifs <;> first | exact le_rfl | omega
      · refine iSup_le fun N ↦ ?_
        dsimp only [bTrunc]; split_ifs <;> first | exact le_rfl | exact zero_le
    calc (∑' k : ℕ, if n ≤ k then b k else 0)
        = ∫⁻ k : ℕ, (⨆ N : ℕ, if n ≤ k then bTrunc N k else 0) ∂Measure.count := by
          rw [MeasureTheory.lintegral_count]; exact tsum_congr hsup_pt
      _ = ⨆ N : ℕ, ∫⁻ k : ℕ, (if n ≤ k then bTrunc N k else 0) ∂Measure.count :=
          MeasureTheory.lintegral_iSup (fun _ ↦ Measurable.of_discrete) (hb_mono n)
      _ = ⨆ N : ℕ, ∑' k : ℕ, if n ≤ k then bTrunc N k else 0 := by
          simp_rw [MeasureTheory.lintegral_count]
  have houter_sup : (∑' n : ℕ, u n * (∑' k : ℕ, if n ≤ k then b k else 0) ^ q) =
      ⨆ N : ℕ, ∑' n : ℕ, u n * (∑' k : ℕ, if n ≤ k then bTrunc N k else 0) ^ q := by
    have hmono : Monotone (fun N n ↦ u n * (∑' k : ℕ, if n ≤ k then bTrunc N k else 0) ^ q) :=
      fun N M hNM n ↦ mul_le_mul_of_nonneg_left
        (ENNReal.rpow_le_rpow (tsum_le_tsum fun k ↦ hb_mono n hNM k) hq0.le) zero_le
    calc (∑' n : ℕ, u n * (∑' k : ℕ, if n ≤ k then b k else 0) ^ q)
        = ∫⁻ n : ℕ, ⨆ N : ℕ, u n * (∑' k : ℕ, if n ≤ k then bTrunc N k else 0) ^ q
            ∂Measure.count := by
          rw [MeasureTheory.lintegral_count]; refine tsum_congr fun n ↦ ?_
          rw [hb_sup n, ENNReal.iSup_rpow_of_pos hq0, ENNReal.mul_iSup]
      _ = ⨆ N : ℕ, ∫⁻ n : ℕ, u n * (∑' k : ℕ, if n ≤ k then bTrunc N k else 0) ^ q
            ∂Measure.count :=
          MeasureTheory.lintegral_iSup (fun _ ↦ Measurable.of_discrete) hmono
      _ = ⨆ N : ℕ, ∑' n : ℕ, u n * (∑' k : ℕ, if n ≤ k then bTrunc N k else 0) ^ q := by
          simp_rw [MeasureTheory.lintegral_count]
  rw [houter_sup]
  refine iSup_le fun N ↦ ?_
  have htail_zero : ∀ n : ℕ, N ≤ n →
      (∑' k : ℕ, if n ≤ k then bTrunc N k else 0) = 0 := fun n hnN ↦
    tsum_eq_zero_iff.2 fun k ↦ by dsimp only [bTrunc]; split_ifs <;> first | rfl | omega
  have hLHS_fin : (∑' n : ℕ, u n * (∑' k : ℕ, if n ≤ k then bTrunc N k else 0) ^ q) =
      ∑ n ∈ Finset.range N,
        u n * (∑ k ∈ Finset.range N, if n ≤ k then bTrunc N k else 0) ^ q := by
    rw [tsum_eq_sum (s := Finset.range N)]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      congr 2
      rw [tsum_eq_sum (s := Finset.range N)]
      intro k hk
      have hb0 : bTrunc N k = 0 :=
        ite_eq_right_iff.2 fun h ↦ absurd (Finset.mem_range.2 h) hk
      simp [hb0]
    · intro n hn
      have hnN : N ≤ n := by simpa [Finset.mem_range] using hn
      rw [htail_zero n hnN, ENNReal.zero_rpow_of_pos hq0, mul_zero]
  rw [hLHS_fin]
  by_cases htop : ∃ k ∈ Finset.range N, b k = ∞
  · obtain ⟨k, _, hbk⟩ := htop
    have hUpos : 0 < ∑ j ∈ Finset.range (k + 1), u j :=
      lt_of_lt_of_le (hu k).1 (Finset.single_le_sum (fun _ _ ↦ zero_le)
        (Finset.mem_range.2 (Nat.lt_succ_self k)))
    have hUlt : (∑ j ∈ Finset.range (k + 1), u j) < ∞ :=
      ENNReal.sum_lt_top.2 fun j _ ↦ (hu j).2
    have h1 : 0 < (∑ j ∈ Finset.range (k + 1), u j) ^ q :=
      ENNReal.rpow_pos hUpos hUlt.ne
    have h2 : 0 < (u k) ^ (1 - q) := ENNReal.rpow_pos (hu k).1 (hu k).2.ne
    have hterm_top : (∑ j ∈ Finset.range (k + 1), u j) ^ q * (u k) ^ (1 - q) * (b k) ^ q = ∞ := by
      rw [hbk, ENNReal.top_rpow_of_pos hq0, ENNReal.mul_top (ENNReal.mul_pos h1.ne' h2.ne').ne']
    have htsum_top : (∑' n : ℕ, (∑ j ∈ Finset.range (n + 1), u j) ^ q *
        (u n) ^ (1 - q) * (b n) ^ q) = ∞ :=
      top_le_iff.1 (hterm_top ▸ le_tsum (fun n ↦ (∑ j ∈ Finset.range (n + 1), u j) ^ q *
        (u n) ^ (1 - q) * (b n) ^ q) k)
    have hqq : 0 < ENNReal.ofReal (q ^ q) :=
      ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hq0 q)
    rw [htsum_top, ENNReal.mul_top hqq.ne']
    exact le_top
  push Not at htop
  let br : ℕ → ℝ := fun k ↦ (bTrunc N k).toReal
  let ur : ℕ → ℝ := fun n ↦ (u n).toReal
  let Ur : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.range (n + 1), ur j
  let Br : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range N, if n ≤ k then br k else 0
  have hbr_nn : ∀ k, 0 ≤ br k := fun _ ↦ ENNReal.toReal_nonneg
  have hur_pos : ∀ n, 0 < ur n := fun n ↦ ENNReal.toReal_pos (hu n).1.ne' (hu n).2.ne
  have hUr_nn : ∀ n, 0 ≤ Ur n := fun n ↦ Finset.sum_nonneg fun j _ ↦ (hur_pos j).le
  have hBr_nn : ∀ n, 0 ≤ Br n := fun n ↦
    Finset.sum_nonneg fun k _ ↦ by split_ifs <;> [exact hbr_nn k; exact le_rfl]
  have hBrN : Br N = 0 := Finset.sum_eq_zero fun k hk ↦ by
    have hkN := Finset.mem_range.1 hk
    exact ite_eq_right_iff.2 fun h ↦ absurd h (by omega)
  have hBr_step : ∀ n ∈ Finset.range N, Br n - Br (n + 1) = br n := fun n hn ↦ by
    have hnN := Finset.mem_range.1 hn
    dsimp only [Br]
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single n]
    · simp
    · intro k _ hkn; split_ifs <;> first | omega | simp
    · intro hn'; exact absurd hn hn'
  have hBr_anti : ∀ n ∈ Finset.range N, Br (n + 1) ≤ Br n := fun n hn ↦
    sub_nonneg.1 ((hBr_step n hn).symm ▸ hbr_nn n)
  have hbTrunc_lt : ∀ k : ℕ, bTrunc N k < ∞ := fun k ↦ by
    dsimp only [bTrunc]; split_ifs with hk
    · exact lt_top_iff_ne_top.2 (htop k (Finset.mem_range.2 hk))
    · exact ENNReal.zero_lt_top
  have hLHS_real : ∑ n ∈ Finset.range N,
        u n * (∑ k ∈ Finset.range N, if n ≤ k then bTrunc N k else 0) ^ q =
      ENNReal.ofReal (∑ n ∈ Finset.range N, ur n * Br n ^ q) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦
      mul_nonneg (hur_pos n).le (Real.rpow_nonneg (hBr_nn n) _)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hB_eq : (∑ k ∈ Finset.range N, if n ≤ k then bTrunc N k else 0) =
        ENNReal.ofReal (Br n) := by
      dsimp only [Br]
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by split_ifs <;> [exact hbr_nn k; exact le_rfl]]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with h
      · exact (ENNReal.ofReal_toReal (hbTrunc_lt k).ne).symm
      · simp
    rw [hB_eq, ← ENNReal.ofReal_toReal (hu n).2.ne,
      ENNReal.ofReal_rpow_of_nonneg (hBr_nn n) hq0.le,
      ← ENNReal.ofReal_mul (hur_pos n).le]
  rw [hLHS_real]
  let S : ℝ := ∑ n ∈ Finset.range N, ur n * Br n ^ q
  let R : ℝ := ∑ n ∈ Finset.range N, Ur n ^ q * ur n ^ (1 - q) * br n ^ q
  have hR_nn : 0 ≤ R := Finset.sum_nonneg fun n _ ↦
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (hUr_nn n) _)
      (Real.rpow_nonneg (hur_pos n).le _)) (Real.rpow_nonneg (hbr_nn n) _)
  have hS_bound : S ≤ q ^ q * R := by
    rcases le_or_gt S 0 with hS0 | hS_pos
    · exact hS0.trans (mul_nonneg (Real.rpow_nonneg hq0.le q) hR_nn)
    have hAbel : S = ∑ n ∈ Finset.range N, Ur n * (Br n ^ q - Br (n + 1) ^ q) := by
      have h := sum_range_partial_abel ur (fun n ↦ Br n ^ q) N
      rw [hBrN, Real.zero_rpow hq0.ne', mul_zero, sub_zero] at h
      exact h.symm
    have hconv : S ≤ q * ∑ n ∈ Finset.range N, Ur n * br n * Br n ^ (q - 1) := by
      rw [hAbel, Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hc := rpow_convex_diff_le (hBr_nn (n + 1)) (hBr_anti n hn) hq
      rw [hBr_step n hn] at hc
      calc Ur n * (Br n ^ q - Br (n + 1) ^ q)
          ≤ Ur n * (q * br n * Br n ^ (q - 1)) := mul_le_mul_of_nonneg_left hc (hUr_nn n)
        _ = q * (Ur n * br n * Br n ^ (q - 1)) := by ring
    let f₁ : ℕ → ℝ := fun n ↦ Ur n * ur n ^ (-(1 / q')) * br n
    let f₂ : ℕ → ℝ := fun n ↦ ur n ^ (1 / q') * Br n ^ (q - 1)
    have hf_split : ∑ n ∈ Finset.range N, Ur n * br n * Br n ^ (q - 1) =
        ∑ n ∈ Finset.range N, f₁ n * f₂ n := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hprod : ur n ^ (-(1 / q')) * ur n ^ (1 / q') = 1 := by
        rw [← Real.rpow_add (hur_pos n), neg_add_cancel, Real.rpow_zero]
      dsimp only [f₁, f₂]
      calc Ur n * br n * Br n ^ (q - 1) = Ur n * 1 * br n * Br n ^ (q - 1) := by simp
        _ = Ur n * (ur n ^ (-(1 / q')) * ur n ^ (1 / q')) * br n * Br n ^ (q - 1) := by rw [hprod]
        _ = (Ur n * ur n ^ (-(1 / q')) * br n) * (ur n ^ (1 / q') * Br n ^ (q - 1)) := by ring
    have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.range N) (f := f₁) (g := f₂) hq'
      (fun n _ ↦ mul_nonneg (mul_nonneg (hUr_nn n) (Real.rpow_nonneg (hur_pos n).le _))
        (hbr_nn n))
      (fun n _ ↦ mul_nonneg (Real.rpow_nonneg (hur_pos n).le _)
        (Real.rpow_nonneg (hBr_nn n) _))
    have hf₁_sum : ∑ n ∈ Finset.range N, f₁ n ^ q = R := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hexp : -(1 / q') * q = 1 - q := by
        rw [neg_mul, one_div_mul_eq_div, hq'.div_conj_eq_sub_one]; ring
      dsimp only [f₁]
      rw [Real.mul_rpow (mul_nonneg (hUr_nn n) (Real.rpow_nonneg (hur_pos n).le _)) (hbr_nn n),
        Real.mul_rpow (hUr_nn n) (Real.rpow_nonneg (hur_pos n).le _),
        ← Real.rpow_mul (hur_pos n).le, hexp]
    have hf₂_sum : ∑ n ∈ Finset.range N, f₂ n ^ q' = S := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hexp1 : 1 / q' * q' = 1 := one_div_mul_cancel hq'0.ne'
      have hexp2 : (q - 1) * q' = q := hq'.sub_one_mul_conj
      dsimp only [f₂]
      rw [Real.mul_rpow (Real.rpow_nonneg (hur_pos n).le _) (Real.rpow_nonneg (hBr_nn n) _),
        ← Real.rpow_mul (hur_pos n).le, ← Real.rpow_mul (hBr_nn n), hexp1, Real.rpow_one, hexp2]
    rw [← hf_split, hf₁_sum, hf₂_sum] at hholder
    have hS_ineq : S ≤ q * R ^ (1 / q) * S ^ (1 / q') := by
      calc S ≤ q * (R ^ (1 / q) * S ^ (1 / q')) :=
            hconv.trans (mul_le_mul_of_nonneg_left hholder hq0.le)
        _ = q * R ^ (1 / q) * S ^ (1 / q') := by ring
    have hSq'_pos : 0 < S ^ (1 / q') := Real.rpow_pos_of_pos hS_pos _
    have hS_div : S ^ (1 / q) ≤ q * R ^ (1 / q) := by
      have h1 := (div_le_iff₀ hSq'_pos).2 hS_ineq
      have hinv : 1 - 1 / q' = 1 / q := by
        have := hq'.inv_add_inv_eq_one
        simp only [← one_div] at this; linarith
      conv_lhs at h1 => lhs; rw [← Real.rpow_one S]
      rwa [← Real.rpow_sub hS_pos, hinv] at h1
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hS_pos.le _) hS_div hq0.le
    rw [← Real.rpow_mul hS_pos.le, one_div_mul_cancel hq0.ne', Real.rpow_one,
      Real.mul_rpow hq0.le (Real.rpow_nonneg hR_nn _), ← Real.rpow_mul hR_nn,
      one_div_mul_cancel hq0.ne', Real.rpow_one] at hpow
    exact hpow
  have hR_le : ENNReal.ofReal R ≤
      ∑' n : ℕ, (∑ k ∈ Finset.range (n + 1), u k) ^ q * (u n) ^ (1 - q) * (b n) ^ q := by
    have hR_eq : ENNReal.ofReal R = ∑ n ∈ Finset.range N,
        (∑ k ∈ Finset.range (n + 1), u k) ^ q * (u n) ^ (1 - q) * (bTrunc N n) ^ q := by
      dsimp only [R]
      rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (hUr_nn n) _)
          (Real.rpow_nonneg (hur_pos n).le _)) (Real.rpow_nonneg (hbr_nn n) _)]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hUr_eq : ENNReal.ofReal (Ur n) = ∑ k ∈ Finset.range (n + 1), u k := by
        dsimp only [Ur]
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ (hur_pos k).le]
        exact Finset.sum_congr rfl fun k _ ↦ ENNReal.ofReal_toReal (hu k).2.ne
      rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (hUr_nn n) _)
          (Real.rpow_nonneg (hur_pos n).le _)),
        ENNReal.ofReal_mul (Real.rpow_nonneg (hUr_nn n) _),
        ← ENNReal.ofReal_rpow_of_nonneg (hUr_nn n) hq0.le, hUr_eq,
        ← ENNReal.ofReal_rpow_of_pos (hur_pos n), ENNReal.ofReal_toReal (hu n).2.ne,
        ← ENNReal.ofReal_rpow_of_nonneg (hbr_nn n) hq0.le,
        ENNReal.ofReal_toReal (hbTrunc_lt n).ne]
    rw [hR_eq]
    calc ∑ n ∈ Finset.range N,
          (∑ k ∈ Finset.range (n + 1), u k) ^ q * (u n) ^ (1 - q) * (bTrunc N n) ^ q
        ≤ ∑ n ∈ Finset.range N,
            (∑ k ∈ Finset.range (n + 1), u k) ^ q * (u n) ^ (1 - q) * (b n) ^ q :=
          Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left
            (ENNReal.rpow_le_rpow
              (by dsimp only [bTrunc]; split_ifs <;> [exact le_rfl; exact zero_le])
              hq0.le) zero_le
      _ ≤ ∑' n : ℕ, (∑ k ∈ Finset.range (n + 1), u k) ^ q * (u n) ^ (1 - q) * (b n) ^ q :=
          sum_le_tsum (Finset.range N)
  calc ENNReal.ofReal S ≤ ENNReal.ofReal (q ^ q * R) := ENNReal.ofReal_le_ofReal hS_bound
    _ = ENNReal.ofReal (q ^ q) * ENNReal.ofReal R :=
        ENNReal.ofReal_mul (Real.rpow_nonneg hq0.le q)
    _ ≤ ENNReal.ofReal (q ^ q) *
          ∑' n : ℕ, (∑ k ∈ Finset.range (n + 1), u k) ^ q * (u n) ^ (1 - q) * (b n) ^ q :=
        mul_le_mul_of_nonneg_left hR_le zero_le

end Papers.arxiv_2609_17143
