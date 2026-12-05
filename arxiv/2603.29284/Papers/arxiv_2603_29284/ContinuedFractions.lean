module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shruthi C. Bhat, B. R. Srivatsa Kumar, "On
   new identities connecting Ramanujan-Göllnitz-Gordon continued fraction and Ramanujan's
   continued fraction of order four", arXiv:2603.29284, https://arxiv.org/abs/2603.29284.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.ContinuedFractions.Basic
public import Papers.arxiv_2603_29284.ThetaPrelims

import PaperLib.Analysis.QCalculus.BaileyLattice
import PaperLib.Analysis.QCalculus.ClassicalBaileyPairs
import PaperLib.Analysis.QCalculus.Summation
import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Convergence of the Ramanujan--Göllnitz--Gordon and Order-Four Continued Fractions

Formalization of the Section 1 continued-fraction representations `\eqref{H}` and `\eqref{I}` of
`arXiv:2603.29284v2` on `GenContFract ℂ`, proved under standard Lean axioms for all $q \in
\mathbb{C}$ with $\lVert q \rVert < 1$:
$$\mathfrak{H}(q) = q^{1/2} \frac{f(-q, -q^7)}{f(-q^3, -q^5)}
  = \cfrac{q^{1/2}}{1 + q + \cfrac{q^2}{1 + q^3 + \cfrac{q^4}{1 + q^5 + \cdots}}},$$
$$\mathfrak{I}(q) = \frac{f(-q, -q^3)}{f(-q^2, -q^2)}
  = \cfrac{1}{1 + \cfrac{q}{1 + \cfrac{q^2 + q}{1 + \cfrac{q^3}{1 + \cfrac{q^4 + q^2}{1 +
    \cdots}}}}}.$$

## Main declarations

* Order-four continued fraction (`\eqref{I}`): `ramanujanIGCF`, `ramanujanIGCF_def`,
  `ramanujanIGCF_nums_recurrence`, `ramanujanIGCF_dens_recurrence`,
  `tendsto_ramanujanIGCF_nums`, `tendsto_ramanujanIGCF_dens`, `tendsto_ramanujanIGCF`.
* Ramanujan--Göllnitz--Gordon continued fraction (`\eqref{H}`): `ramanujanHUnitGCF`,
  `ramanujanHGCF`, `ramanujanHSqGCF`, `ramanujanHGCF_convs_eq`, `ramanujanHSqGCF_convs_eq`,
  `tendsto_ramanujanHUnitGCF_nums`, `tendsto_ramanujanHUnitGCF_dens`,
  `tendsto_ramanujanHUnitGCF`, `tendsto_ramanujanHGCF`, `tendsto_ramanujanHSqGCF`.
* Non-vacuity witness: `tendsto_continuedFractions_quarter_witness` at $q = 1 / 4$.

## Source correspondence

* `Identities_on_RGGCF_and_RCF_4_ArXiv_2.tex`
  (`arXiv:2603.29284v2`,
  Sec. 1, `\eqref{H}` and `\eqref{I}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_29284

open Filter GenContFract
open scoped Topology

/-! ### Private Euler--Wallis / contiguous-series convergence engine -/

section ContiguousEngine

private lemma norm_sq_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero

private lemma norm_pow_lt_one_of_pos {q : ℂ} (hq : ‖q‖ < 1) {n : ℕ} (hn : n ≠ 0) :
    ‖q ^ n‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hn

private lemma one_sub_pow_succ_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) :
    1 - q ^ (m + 1) ≠ 0 := by
  intro h; have hlt := norm_pow_lt_one_of_pos hq (Nat.succ_ne_zero m)
  rw [← sub_eq_zero.mp h, norm_one] at hlt; exact lt_irrefl 1 hlt

private lemma two_mul_tri_nat (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private lemma tri_succ_eq (m : ℕ) : (m + 1) * (m + 1 + 1) / 2 = (m + 1) + m * (m + 1) / 2 := by
  nlinarith [two_mul_tri_nat (m + 1), two_mul_tri_nat m]

private lemma continuous_qPochhammer_neg_left (q : ℂ) (j : ℕ) :
    Continuous fun w : ℂ ↦ TauCeti.qPochhammer (-w) q j := by
  induction j with
  | zero => simp [continuous_const]
  | succ j ih => simp_rw [TauCeti.qPochhammer_succ]; fun_prop

private lemma contiguous_casoratian {c d C X : ℕ → ℂ}
    (hC_rec : ∀ n, C n = (1 + d n) * C (n + 1) + c n * C (n + 2))
    (hX_rec : ∀ n, X (n + 2) = (1 + d (n + 1)) * X (n + 1) + c n * X n) (n : ℕ) :
    X (n + 1) * C (n + 1) + c n * X n * C (n + 2) = X 1 * C 1 + c 0 * X 0 * C 2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [hX_rec n]; linear_combination ih - X (n + 1) * hC_rec (n + 1)

private lemma contiguous_seq_bounded {c d X : ℕ → ℂ}
    (hc : Summable fun n ↦ ‖c n‖) (hd : Summable fun n ↦ ‖d n‖)
    (hX_rec : ∀ n, X (n + 2) = (1 + d (n + 1)) * X (n + 1) + c n * X n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ‖X n‖ ≤ B := by
  let w : ℕ → ℝ := fun k ↦ ‖d (k + 1)‖ + ‖c k‖
  have hw_nn : ∀ k, 0 ≤ w k := fun _ ↦ by dsimp only [w]; positivity
  have hw_sum : Summable w := ((summable_nat_add_iff 1).mpr hd).add hc
  let M0 : ℝ := max ‖X 1‖ ‖X 0‖
  have hM0 : 0 ≤ M0 := le_max_of_le_left (norm_nonneg _)
  have hind : ∀ n : ℕ, max ‖X (n + 1)‖ ‖X n‖ ≤
      Real.exp (∑ k ∈ Finset.range n, w k) * M0 := fun n ↦ by
    induction n with
    | zero => simp [M0]
    | succ n ih =>
      set Mn := max ‖X (n + 1)‖ ‖X n‖
      have hMn : 0 ≤ Mn := le_max_of_le_left (norm_nonneg _)
      have hX2 : ‖X (n + 2)‖ ≤ (1 + w n) * Mn := by
        rw [hX_rec n]
        calc ‖(1 + d (n + 1)) * X (n + 1) + c n * X n‖
            ≤ ‖1 + d (n + 1)‖ * ‖X (n + 1)‖ + ‖c n‖ * ‖X n‖ := by
              refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
          _ ≤ (1 + ‖d (n + 1)‖) * Mn + ‖c n‖ * Mn := by
              have h1d : ‖(1 : ℂ) + d (n + 1)‖ ≤ 1 + ‖d (n + 1)‖ := by
                simpa using norm_add_le (1 : ℂ) (d (n + 1))
              exact add_le_add
                (mul_le_mul h1d (le_max_left _ _) (norm_nonneg _) (by positivity))
                (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))
          _ = (1 + w n) * Mn := by dsimp only [w]; ring
      have hX1 : ‖X (n + 1)‖ ≤ (1 + w n) * Mn :=
        (le_max_left _ _).trans (le_mul_of_one_le_left hMn (by linarith [hw_nn n]))
      have hstep : max ‖X (n + 2)‖ ‖X (n + 1)‖ ≤ Real.exp (w n) * Mn :=
        (max_le hX2 hX1).trans (mul_le_mul_of_nonneg_right
          (by linarith [Real.add_one_le_exp (w n)]) hMn)
      exact (hstep.trans (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le)).trans_eq (by
        rw [Finset.sum_range_succ, add_comm (∑ k ∈ Finset.range n, w k),
          Real.exp_add (w n) (∑ k ∈ Finset.range n, w k)]; ring)
  refine ⟨Real.exp (∑' k, w k) * M0, mul_nonneg (Real.exp_pos _).le hM0, fun n ↦ ?_⟩
  exact (le_max_right _ _).trans ((hind n).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (hw_sum.sum_le_tsum (Finset.range n) fun _ _ ↦ hw_nn _)) hM0))

private lemma contiguous_seq_tendsto {c d C X : ℕ → ℂ}
    (hc : Summable fun n ↦ ‖c n‖) (hd : Summable fun n ↦ ‖d n‖)
    (hC_rec : ∀ n, C n = (1 + d n) * C (n + 1) + c n * C (n + 2))
    (hC_lim : Tendsto C atTop (nhds 1))
    (hX_rec : ∀ n, X (n + 2) = (1 + d (n + 1)) * X (n + 1) + c n * X n) :
    Tendsto X atTop (nhds (X 1 * C 1 + c 0 * X 0 * C 2)) := by
  set L := X 1 * C 1 + c 0 * X 0 * C 2
  obtain ⟨B, _, hB⟩ := contiguous_seq_bounded hc hd hX_rec
  have hC2_norm : Tendsto (fun n ↦ ‖C (n + 2)‖) atTop (nhds 1) := by
    simpa using (hC_lim.comp (tendsto_add_atTop_nat 2)).norm
  have herr_norm : Tendsto (fun n ↦ ‖c n * X n * C (n + 2)‖) atTop (nhds 0) :=
    squeeze_zero (g := fun n ↦ ‖c n‖ * B * ‖C (n + 2)‖) (fun _ ↦ norm_nonneg _)
      (fun n ↦ by
        rw [norm_mul, norm_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hB n) (norm_nonneg _)) (norm_nonneg _))
      (by simpa using (hc.tendsto_atTop_zero.mul_const B).mul hC2_norm)
  have herr : Tendsto (fun n ↦ c n * X n * C (n + 2)) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr herr_norm
  have hsub := (tendsto_const_nhds (x := L)).sub herr
  rw [sub_zero] at hsub
  have hprod : Tendsto (fun n ↦ X (n + 1) * C (n + 1)) atTop (nhds L) :=
    hsub.congr' (Eventually.of_forall fun n ↦ by
      linear_combination -(contiguous_casoratian hC_rec hX_rec n))
  have hC1 : Tendsto (fun n ↦ C (n + 1)) atTop (nhds 1) :=
    hC_lim.comp (tendsto_add_atTop_nat 1)
  have hdiv := hprod.div hC1 one_ne_zero
  rw [div_one] at hdiv
  have hX1 : Tendsto (fun n ↦ X (n + 1)) atTop (nhds L) :=
    hdiv.congr' ((hC1.eventually_ne one_ne_zero).mono fun n hn ↦
      mul_div_cancel_right₀ (X (n + 1)) hn)
  exact (tendsto_add_atTop_iff_nat 1).mp hX1

private lemma inv_qPochhammer_self_le {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, ‖(TauCeti.qPochhammer q q n)⁻¹‖ ≤ K := by
  have hqinf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  refine ⟨2 * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖, by positivity, fun n ↦ ?_⟩
  rw [show (TauCeti.qPochhammer q q n)⁻¹ = TauCeti.qPochhammerInf (q * q ^ n) q /
      TauCeti.qPochhammerInf q q by
    rw [eq_div_iff hqinf, TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q n]
    field_simp [QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n], norm_div]
  have hqn_le : ‖q * q ^ n‖ ≤ 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg q) n) hq.le).trans
      (pow_le_one₀ (norm_nonneg q) hq.le)
  refine div_le_div_of_nonneg_right ((TauCeti.norm_qPochhammerInf_le hq (q * q ^ n)).trans
    (mul_le_mul ((norm_sub_le (1 : ℂ) (q * q ^ n)).trans (by rw [norm_one]; linarith))
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (norm_nonneg q) hqn_le) (by linarith)))
      (Real.exp_nonneg _) (by positivity))) (norm_nonneg _)

end ContiguousEngine

/-! ### Ramanujan's continued fraction of order four `\eqref{I}` -/

section OrderFourCF

private noncomputable def rcf4Num (q : ℂ) (m : ℕ) : ℂ :=
  if m % 2 = 0 then q ^ (m + 1) else q ^ (m + 1) + q ^ ((m + 1) / 2)

/-- Ramanujan's continued fraction of order four `\eqref{I}`:
`0 + 1 / (1 + q / (1 + (q^2 + q) / (1 + q^3 / (1 + (q^4 + q^2) / (1 + ...)))))`. -/
noncomputable def ramanujanIGCF (q : ℂ) : GenContFract ℂ where
  h := 0
  s := Stream'.Seq.nats.map fun n ↦ match n with
    | 0 => ⟨1, 1⟩
    | m + 1 => ⟨if m % 2 = 0 then q ^ (m + 1) else q ^ (m + 1) + q ^ ((m + 1) / 2), 1⟩
/-- Defining formula for `ramanujanIGCF`. -/
theorem ramanujanIGCF_def (q : ℂ) :
    ramanujanIGCF q = { h := 0, s := Stream'.Seq.nats.map fun n ↦ match n with
      | 0 => ⟨1, 1⟩
      | m + 1 => ⟨if m % 2 = 0 then q ^ (m + 1) else q ^ (m + 1) + q ^ ((m + 1) / 2), 1⟩ } := by
  rfl
/-- The head term of `ramanujanIGCF q` is `0`. -/
@[simp, grind =] theorem ramanujanIGCF_h (q : ℂ) : (ramanujanIGCF q).h = 0 := by rfl
/-- Initial partial numerator-denominator pair `(1, 1)` of `ramanujanIGCF q`. -/
theorem ramanujanIGCF_s_get?_zero (q : ℂ) : (ramanujanIGCF q).s.get? 0 = some ⟨1, 1⟩ := by rfl
/-- `(m + 1)`-st partial numerator-denominator pair of `ramanujanIGCF q`. -/
theorem ramanujanIGCF_s_get?_succ (q : ℂ) (m : ℕ) :
    (ramanujanIGCF q).s.get? (m + 1) =
      some ⟨if m % 2 = 0 then q ^ (m + 1) else q ^ (m + 1) + q ^ ((m + 1) / 2), 1⟩ := by rfl
/-- Zeroth numerator continuant of `ramanujanIGCF q`. -/
@[grind =] theorem ramanujanIGCF_nums_zero (q : ℂ) : (ramanujanIGCF q).nums 0 = 0 := by rfl
/-- First numerator continuant of `ramanujanIGCF q`. -/
@[simp, grind =] theorem ramanujanIGCF_nums_one (q : ℂ) : (ramanujanIGCF q).nums 1 = 1 := by
  rw [first_num_eq (ramanujanIGCF_s_get?_zero q)]; simp
/-- Zeroth denominator continuant of `ramanujanIGCF q`. -/
@[simp, grind =] theorem ramanujanIGCF_dens_zero (q : ℂ) : (ramanujanIGCF q).dens 0 = 1 := by rfl
/-- First denominator continuant of `ramanujanIGCF q`. -/
@[simp, grind =] theorem ramanujanIGCF_dens_one (q : ℂ) : (ramanujanIGCF q).dens 1 = 1 := by
  exact first_den_eq (ramanujanIGCF_s_get?_zero q)
/-- First convergent of `ramanujanIGCF q`. -/
@[simp, grind =] theorem ramanujanIGCF_convs_one (q : ℂ) : (ramanujanIGCF q).convs 1 = 1 := by
  rw [conv_eq_num_div_den, ramanujanIGCF_nums_one, ramanujanIGCF_dens_one, div_one]
/-- Second-order recurrence for the numerator continuants of `ramanujanIGCF q`. -/
theorem ramanujanIGCF_nums_recurrence (q : ℂ) (m : ℕ) :
    (ramanujanIGCF q).nums (m + 2) = (ramanujanIGCF q).nums (m + 1) +
      (if m % 2 = 0 then q ^ (m + 1) else q ^ (m + 1) + q ^ ((m + 1) / 2)) *
        (ramanujanIGCF q).nums m := by
  simpa only [one_mul] using nums_recurrence (ramanujanIGCF_s_get?_succ q m) rfl rfl
/-- Second-order recurrence for the denominator continuants of `ramanujanIGCF q`. -/
theorem ramanujanIGCF_dens_recurrence (q : ℂ) (m : ℕ) :
    (ramanujanIGCF q).dens (m + 2) = (ramanujanIGCF q).dens (m + 1) +
      (if m % 2 = 0 then q ^ (m + 1) else q ^ (m + 1) + q ^ ((m + 1) / 2)) *
        (ramanujanIGCF q).dens m := by
  simpa only [one_mul] using dens_recurrence (ramanujanIGCF_s_get?_succ q m) rfl rfl

private noncomputable def rcf4LTerm (q z b : ℂ) (j : ℕ) : ℂ :=
  TauCeti.qPochhammer (-z) q j / TauCeti.qPochhammer q q j * b ^ j * q ^ (j * (j + 1) / 2)
private noncomputable def rcf4L (q z b : ℂ) : ℂ := ∑' j : ℕ, rcf4LTerm q z b j
private noncomputable def rcf4C (q : ℂ) (n : ℕ) : ℂ := rcf4L q (q ^ ((n + 1) / 2)) (q ^ (n / 2))

private lemma summable_norm_rcf4LTerm {q z b : ℂ} (hq : ‖q‖ < 1) (hb : ‖b‖ ≤ 1) :
    Summable fun j : ℕ ↦ ‖rcf4LTerm q z b j‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    (summable_norm_lebesgue_complex hq z)
  dsimp only [rcf4LTerm]
  rw [show TauCeti.qPochhammer (-z) q j / TauCeti.qPochhammer q q j * b ^ j *
      q ^ (j * (j + 1) / 2) =
      (TauCeti.qPochhammer (-z) q j / TauCeti.qPochhammer q q j * q ^ (j * (j + 1) / 2)) * b ^ j
    by ring, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg b) hb)

private lemma rcf4L_one_right {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    rcf4L q z 1 = TauCeti.qPochhammerInf (-z * q) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2) := by
  dsimp only [rcf4L, rcf4LTerm]; simpa only [one_pow, mul_one] using tsum_lebesgue_complex hq z

private lemma rcf4L_sub_shift_left {q z b : ℂ} (hq : ‖q‖ < 1) (hb : ‖b‖ ≤ 1) :
    rcf4L q z b - rcf4L q (z * q) b = z * b * q * rcf4L q (z * q) (b * q) := by
  have hs1 := (summable_norm_rcf4LTerm (z := z) hq hb).of_norm
  have hs2 := (summable_norm_rcf4LTerm (z := z * q) hq hb).of_norm
  dsimp only [rcf4L]
  rw [hs1.tsum_eq_zero_add, hs2.tsum_eq_zero_add,
    show rcf4LTerm q z b 0 = rcf4LTerm q (z * q) b 0 by simp [rcf4LTerm],
    add_sub_add_left_eq_sub, ← ((summable_nat_add_iff 1).mpr hs1).tsum_sub
      ((summable_nat_add_iff 1).mpr hs2), ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  dsimp only [rcf4LTerm]
  have hql := TauCeti.qPochhammer_succ_left (-z) q m; rw [sub_neg_eq_add, neg_mul] at hql
  have hqr := TauCeti.qPochhammer_succ (-(z * q)) q m
  rw [neg_mul, sub_neg_eq_add, mul_assoc z q, ← pow_succ'] at hqr
  have hqq := TauCeti.qPochhammer_succ q q m; rw [← pow_succ'] at hqq
  rw [hql, hqr, hqq, tri_succ_eq m, pow_add q (m + 1), pow_succ b m, mul_pow b q m]
  field_simp [QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m,
    one_sub_pow_succ_ne_zero hq m]; ring

private lemma rcf4L_sub_shift_right {q z b : ℂ} (hq : ‖q‖ < 1) (hb : ‖b‖ ≤ 1) :
    rcf4L q z b - rcf4L q z (b * q) = b * q * (1 + z) * rcf4L q (z * q) (b * q) := by
  have hbq : ‖b * q‖ ≤ 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg q) hb).trans hq.le
  have hs1 := (summable_norm_rcf4LTerm (z := z) hq hb).of_norm
  have hs2 := (summable_norm_rcf4LTerm (z := z) hq hbq).of_norm
  dsimp only [rcf4L]
  rw [hs1.tsum_eq_zero_add, hs2.tsum_eq_zero_add,
    show rcf4LTerm q z b 0 = rcf4LTerm q z (b * q) 0 by simp [rcf4LTerm],
    add_sub_add_left_eq_sub, ← ((summable_nat_add_iff 1).mpr hs1).tsum_sub
      ((summable_nat_add_iff 1).mpr hs2), ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  dsimp only [rcf4LTerm]
  have hql := TauCeti.qPochhammer_succ_left (-z) q m; rw [sub_neg_eq_add, neg_mul] at hql
  have hqq := TauCeti.qPochhammer_succ q q m; rw [← pow_succ'] at hqq
  rw [hql, hqq, tri_succ_eq m, pow_add q (m + 1), mul_pow b q (m + 1), mul_pow b q m, pow_succ b m]
  field_simp [QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m,
    one_sub_pow_succ_ne_zero hq m]; ring

private lemma rcf4C_recurrence {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    rcf4C q n = (1 + 0) * rcf4C q (n + 1) + rcf4Num q n * rcf4C q (n + 2) := by
  rw [add_zero, one_mul]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hbk : ‖q ^ k‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
    have h := rcf4L_sub_shift_left (z := q ^ k) hq hbk
    rw [← pow_succ q k, show q ^ k * q ^ k * q = q ^ (2 * k + 1) by
      rw [← pow_add, ← pow_succ]; congr 1; omega] at h
    dsimp only [rcf4C, rcf4Num]
    have hd1 : (2 * k + 1) / 2 = k := by omega
    have hd2 : (2 * k) / 2 = k := by omega
    have hd3 : (2 * k + 2) / 2 = k + 1 := by omega
    have hd4 : (2 * k + 2 + 1) / 2 = k + 1 := by omega
    simp only [hd1, hd2, hd3, hd4, Nat.mul_mod_right, ↓reduceIte]; linear_combination h
  · have hbk : ‖q ^ k‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
    have h := rcf4L_sub_shift_right (z := q ^ (k + 1)) hq hbk
    rw [← pow_succ q (k + 1), ← pow_succ q k,
      show q ^ (k + 1) * (1 + q ^ (k + 1)) = q ^ (2 * k + 1 + 1) + q ^ (k + 1) by
        rw [mul_add, mul_one, ← pow_add, show k + 1 + (k + 1) = 2 * k + 1 + 1 by omega,
          add_comm]] at h
    dsimp only [rcf4C, rcf4Num]
    have hd1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have hd2 : (2 * k + 1) / 2 = k := by omega
    have hd3 : (2 * k + 1 + 2) / 2 = k + 1 := by omega
    have hd4 : (2 * k + 1 + 2 + 1) / 2 = k + 2 := by omega
    have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
    simp only [hd1, hd2, hd3, hd4, ite_eq_right_iff.mpr fun hm ↦ (hmod hm).elim]
    linear_combination h

private lemma tendsto_rcf4C {q : ℂ} (hq : ‖q‖ < 1) : Tendsto (rcf4C q) atTop (nhds 1) := by
  obtain ⟨K, _, hK⟩ := inv_qPochhammer_self_le hq
  let M : ℕ → ℝ := fun j ↦ Real.exp (1 / (1 - ‖q‖)) * K * ‖q‖ ^ j
  have hM_sum : Summable M := (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left _
  have hdom : ∀ n j : ℕ, ‖rcf4LTerm q (q ^ ((n + 1) / 2)) (q ^ (n / 2)) j‖ ≤ M j := fun n j ↦ by
    dsimp only [rcf4LTerm, M]
    have hz : ‖-(q ^ ((n + 1) / 2))‖ ≤ 1 := by
      rw [norm_neg, norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
    have h1 : ‖TauCeti.qPochhammer (-(q ^ ((n + 1) / 2))) q j‖ ≤ Real.exp (1 / (1 - ‖q‖)) :=
      (QCalculus.norm_qPochhammer_le_exp _ hq j).trans
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hz (sub_pos.mpr hq).le))
    have h2 := hK j
    have h3 : ‖(q ^ (n / 2)) ^ j‖ ≤ 1 := by
      rw [norm_pow, norm_pow]; exact pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg q) hq.le)
    have h4 : ‖q ^ (j * (j + 1) / 2)‖ ≤ ‖q‖ ^ j := by
      rw [norm_pow]; refine pow_le_pow_of_le_one (norm_nonneg q) hq.le ?_
      cases j with | zero => simp | succ m => have ht := two_mul_tri_nat (m + 1); nlinarith
    rw [div_eq_mul_inv, norm_mul, norm_mul, norm_mul]
    calc ‖TauCeti.qPochhammer (-(q ^ ((n + 1) / 2))) q j‖ * ‖(TauCeti.qPochhammer q q j)⁻¹‖ *
          ‖(q ^ (n / 2)) ^ j‖ * ‖q ^ (j * (j + 1) / 2)‖
        ≤ Real.exp (1 / (1 - ‖q‖)) * K * 1 * ‖q‖ ^ j := by gcongr
      _ = Real.exp (1 / (1 - ‖q‖)) * K * ‖q‖ ^ j := by ring
  have hlim_term : ∀ j : ℕ, Tendsto (fun n : ℕ ↦ rcf4LTerm q (q ^ ((n + 1) / 2)) (q ^ (n / 2)) j)
      atTop (nhds (if j = 0 then (1 : ℂ) else 0)) := fun j ↦ by
    cases j with
    | zero => simp [rcf4LTerm]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hdiv2 : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop :=
        tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.div_le_div_right h)
          fun b ↦ ⟨2 * b, by omega⟩
      have hb0 : Tendsto (fun n : ℕ ↦ (q ^ (n / 2)) ^ (m + 1)) atTop (nhds 0) :=
        ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one
          (norm_pow_lt_one_of_pos hq (Nat.succ_ne_zero m))).comp hdiv2).congr fun n ↦ by
            dsimp only [Function.comp_apply]; rw [← pow_mul, mul_comm, pow_mul]
      have hz0 : Tendsto (fun n : ℕ ↦ q ^ ((n + 1) / 2)) atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp (hdiv2.comp (tendsto_add_atTop_nat 1))
      simpa [rcf4LTerm] using
        ((((continuous_qPochhammer_neg_left q (m + 1)).tendsto 0).comp hz0).div_const
          (TauCeti.qPochhammer q q (m + 1))).mul hb0
          |>.mul_const (q ^ ((m + 1) * (m + 1 + 1) / 2))
  have ht := tendsto_tsum_of_dominated_convergence hM_sum hlim_term (Eventually.of_forall hdom)
  rwa [tsum_ite_eq] at ht

private lemma summable_norm_rcf4Num {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun m : ℕ ↦ ‖rcf4Num q m‖ := by
  have hgeom := summable_geometric_of_lt_one (norm_nonneg q) hq
  have hdiv2 : Summable fun m : ℕ ↦ ‖q‖ ^ ((m + 1) / 2) :=
    Summable.even_add_odd (hgeom.congr fun k ↦ by rw [show (2 * k + 1) / 2 = k by omega])
      (((summable_nat_add_iff 1).mpr hgeom).congr fun k ↦ by
        rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega])
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    (((summable_nat_add_iff 1).mpr hgeom).add hdiv2)
  dsimp only [rcf4Num]; split_ifs
  · rw [norm_pow]; exact le_add_of_nonneg_right (by positivity)
  · exact (norm_add_le _ _).trans (by rw [norm_pow, norm_pow])

/-- Convergence of the numerator continuants of `ramanujanIGCF q` to
`(-q^2; q^2)_∞ / (q; q^2)_∞` for `‖q‖ < 1`. -/
theorem tendsto_ramanujanIGCF_nums {q : ℂ} (hq : ‖q‖ < 1) :
    Tendsto (ramanujanIGCF q).nums atTop
      (nhds (TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2))) := by
  have h := contiguous_seq_tendsto (d := fun _ ↦ 0) (summable_norm_rcf4Num hq) (by simp)
    (rcf4C_recurrence hq) (tendsto_rcf4C hq) (X := (ramanujanIGCF q).nums)
    (fun m ↦ by simpa [rcf4Num] using ramanujanIGCF_nums_recurrence q m)
  rw [ramanujanIGCF_nums_one, ramanujanIGCF_nums_zero, one_mul, mul_zero, zero_mul, add_zero] at h
  have hC1 : rcf4C q 1 =
      TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2) := by
    change rcf4L q (q ^ 1) (q ^ 0) = _
    rw [pow_one, pow_zero, rcf4L_one_right hq q, show -q * q = -(q ^ 2) by ring]
  rwa [hC1] at h

/-- Convergence of the denominator continuants of `ramanujanIGCF q` to
`(-q; q^2)_∞ / (q; q^2)_∞` for `‖q‖ < 1`. -/
theorem tendsto_ramanujanIGCF_dens {q : ℂ} (hq : ‖q‖ < 1) :
    Tendsto (ramanujanIGCF q).dens atTop
      (nhds (TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2))) := by
  have h := contiguous_seq_tendsto (d := fun _ ↦ 0) (summable_norm_rcf4Num hq) (by simp)
    (rcf4C_recurrence hq) (tendsto_rcf4C hq) (X := (ramanujanIGCF q).dens)
    (fun m ↦ by simpa [rcf4Num] using ramanujanIGCF_dens_recurrence q m)
  have hL : (ramanujanIGCF q).dens 1 * rcf4C q 1 + rcf4Num q 0 * (ramanujanIGCF q).dens 0 *
      rcf4C q 2 = rcf4C q 0 := by
    rw [ramanujanIGCF_dens_one, ramanujanIGCF_dens_zero]
    linear_combination -(rcf4C_recurrence hq 0)
  have hC0 : rcf4C q 0 =
      TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2) := by
    change rcf4L q (q ^ 0) (q ^ 0) = _
    rw [pow_zero, rcf4L_one_right hq 1, neg_one_mul]
  rwa [hL, hC0] at h

/-- Convergence of Ramanujan's continued fraction of order four `ramanujanIGCF q` (`\eqref{I}`)
to `ramanujanI q = f(-q, -q^3) / f(-q^2, -q^2)` on the open unit disc `‖q‖ < 1`. -/
theorem tendsto_ramanujanIGCF {q : ℂ} (hq : ‖q‖ < 1) :
    Tendsto (ramanujanIGCF q).convs atTop (nhds (ramanujanI q)) := by
  have hq2 := norm_sq_lt_one hq
  have hden_top := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (a := -q) hq2
    (by simpa only [norm_neg] using hq)
  have hden_bot := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
  have hdiv := (tendsto_ramanujanIGCF_nums hq).div (tendsto_ramanujanIGCF_dens hq)
    (div_ne_zero hden_top hden_bot)
  rw [div_div_div_cancel_right₀ hden_bot, ← ramanujanI_eq_qPochhammerInf hq] at hdiv
  exact hdiv.congr fun _ ↦ conv_eq_num_div_den.symm

end OrderFourCF

/-! ### Ramanujan--Göllnitz--Gordon continued fraction `\eqref{H}` -/

section RGGCF

/-- Unit-numerator Ramanujan--Göllnitz--Gordon continued fraction:
`0 + 1 / ((1 + q) + q^2 / ((1 + q^3) + q^4 / ((1 + q^5) + ...)))`. -/
noncomputable def ramanujanHUnitGCF (q : ℂ) : GenContFract ℂ where
  h := 0
  s := Stream'.Seq.nats.map fun n ↦ match n with
    | 0 => ⟨1, 1 + q⟩
    | i + 1 => ⟨q ^ (2 * i + 2), 1 + q ^ (2 * i + 3)⟩
/-- Defining formula for `ramanujanHUnitGCF`. -/
theorem ramanujanHUnitGCF_def (q : ℂ) :
    ramanujanHUnitGCF q = { h := 0, s := Stream'.Seq.nats.map fun n ↦ match n with
      | 0 => ⟨1, 1 + q⟩
      | i + 1 => ⟨q ^ (2 * i + 2), 1 + q ^ (2 * i + 3)⟩ } := by rfl
/-- Head term of `ramanujanHUnitGCF q`. -/
@[simp, grind =] theorem ramanujanHUnitGCF_h (q : ℂ) : (ramanujanHUnitGCF q).h = 0 := by rfl
/-- Initial pair `(1, 1 + q)` of `ramanujanHUnitGCF q`. -/
theorem ramanujanHUnitGCF_s_get?_zero (q : ℂ) :
    (ramanujanHUnitGCF q).s.get? 0 = some ⟨1, 1 + q⟩ := by rfl
/-- `(i + 1)`-st pair `(q ^ (2 * i + 2), 1 + q ^ (2 * i + 3))` of `ramanujanHUnitGCF q`. -/
theorem ramanujanHUnitGCF_s_get?_succ (q : ℂ) (i : ℕ) :
    (ramanujanHUnitGCF q).s.get? (i + 1) = some ⟨q ^ (2 * i + 2), 1 + q ^ (2 * i + 3)⟩ := by rfl
/-- Zeroth numerator continuant of `ramanujanHUnitGCF q`. -/
@[grind =] theorem ramanujanHUnitGCF_nums_zero (q : ℂ) :
    (ramanujanHUnitGCF q).nums 0 = 0 := by rfl
/-- First numerator continuant of `ramanujanHUnitGCF q`. -/
@[simp, grind =] theorem ramanujanHUnitGCF_nums_one (q : ℂ) :
    (ramanujanHUnitGCF q).nums 1 = 1 := by
  rw [first_num_eq (ramanujanHUnitGCF_s_get?_zero q)]; simp
/-- Zeroth denominator continuant of `ramanujanHUnitGCF q`. -/
@[simp, grind =] theorem ramanujanHUnitGCF_dens_zero (q : ℂ) :
    (ramanujanHUnitGCF q).dens 0 = 1 := by rfl
/-- First denominator continuant of `ramanujanHUnitGCF q`. -/
@[simp, grind =] theorem ramanujanHUnitGCF_dens_one (q : ℂ) :
    (ramanujanHUnitGCF q).dens 1 = 1 + q := by
  exact first_den_eq (ramanujanHUnitGCF_s_get?_zero q)
/-- Second-order recurrence for the numerator continuants of `ramanujanHUnitGCF q`. -/
theorem ramanujanHUnitGCF_nums_recurrence (q : ℂ) (n : ℕ) :
    (ramanujanHUnitGCF q).nums (n + 2) =
      (1 + q ^ (2 * n + 3)) * (ramanujanHUnitGCF q).nums (n + 1) +
        q ^ (2 * n + 2) * (ramanujanHUnitGCF q).nums n := by
  exact nums_recurrence (ramanujanHUnitGCF_s_get?_succ q n) rfl rfl
/-- Second-order recurrence for the denominator continuants of `ramanujanHUnitGCF q`. -/
theorem ramanujanHUnitGCF_dens_recurrence (q : ℂ) (n : ℕ) :
    (ramanujanHUnitGCF q).dens (n + 2) =
      (1 + q ^ (2 * n + 3)) * (ramanujanHUnitGCF q).dens (n + 1) +
        q ^ (2 * n + 2) * (ramanujanHUnitGCF q).dens n := by
  exact dens_recurrence (ramanujanHUnitGCF_s_get?_succ q n) rfl rfl

/-- Ramanujan--Göllnitz--Gordon continued fraction `\eqref{H}`:
`0 + q^{1/2} / ((1 + q) + q^2 / ((1 + q^3) + q^4 / ((1 + q^5) + ...)))`. -/
noncomputable def ramanujanHGCF (q : ℂ) : GenContFract ℂ where
  h := 0
  s := Stream'.Seq.nats.map fun n ↦ match n with
    | 0 => ⟨q ^ (1 / 2 : ℂ), 1 + q⟩
    | i + 1 => ⟨q ^ (2 * i + 2), 1 + q ^ (2 * i + 3)⟩
/-- Defining formula for `ramanujanHGCF`. -/
theorem ramanujanHGCF_def (q : ℂ) :
    ramanujanHGCF q = { h := 0, s := Stream'.Seq.nats.map fun n ↦ match n with
      | 0 => ⟨q ^ (1 / 2 : ℂ), 1 + q⟩
      | i + 1 => ⟨q ^ (2 * i + 2), 1 + q ^ (2 * i + 3)⟩ } := by rfl
/-- Head term of `ramanujanHGCF q`. -/
@[simp, grind =] theorem ramanujanHGCF_h (q : ℂ) : (ramanujanHGCF q).h = 0 := by rfl
/-- Initial pair `(q ^ (1 / 2 : ℂ), 1 + q)` of `ramanujanHGCF q`. -/
theorem ramanujanHGCF_s_get?_zero (q : ℂ) :
    (ramanujanHGCF q).s.get? 0 = some ⟨q ^ (1 / 2 : ℂ), 1 + q⟩ := by rfl
/-- `(i + 1)`-st pair `(q ^ (2 * i + 2), 1 + q ^ (2 * i + 3))` of `ramanujanHGCF q`. -/
theorem ramanujanHGCF_s_get?_succ (q : ℂ) (i : ℕ) :
    (ramanujanHGCF q).s.get? (i + 1) = some ⟨q ^ (2 * i + 2), 1 + q ^ (2 * i + 3)⟩ := by rfl
/-- Zeroth numerator continuant of `ramanujanHGCF q`. -/
@[grind =] theorem ramanujanHGCF_nums_zero (q : ℂ) : (ramanujanHGCF q).nums 0 = 0 := by rfl
/-- First numerator continuant of `ramanujanHGCF q`. -/
@[simp, grind =] theorem ramanujanHGCF_nums_one (q : ℂ) :
    (ramanujanHGCF q).nums 1 = q ^ (1 / 2 : ℂ) := by
  rw [first_num_eq (ramanujanHGCF_s_get?_zero q)]; simp
/-- Zeroth denominator continuant of `ramanujanHGCF q`. -/
@[simp, grind =] theorem ramanujanHGCF_dens_zero (q : ℂ) : (ramanujanHGCF q).dens 0 = 1 := by rfl
/-- First denominator continuant of `ramanujanHGCF q`. -/
@[simp, grind =] theorem ramanujanHGCF_dens_one (q : ℂ) :
    (ramanujanHGCF q).dens 1 = 1 + q := by
  exact first_den_eq (ramanujanHGCF_s_get?_zero q)
/-- Second-order recurrence for the numerator continuants of `ramanujanHGCF q`. -/
theorem ramanujanHGCF_nums_recurrence (q : ℂ) (n : ℕ) :
    (ramanujanHGCF q).nums (n + 2) =
      (1 + q ^ (2 * n + 3)) * (ramanujanHGCF q).nums (n + 1) +
        q ^ (2 * n + 2) * (ramanujanHGCF q).nums n := by
  exact nums_recurrence (ramanujanHGCF_s_get?_succ q n) rfl rfl
/-- Second-order recurrence for the denominator continuants of `ramanujanHGCF q`. -/
theorem ramanujanHGCF_dens_recurrence (q : ℂ) (n : ℕ) :
    (ramanujanHGCF q).dens (n + 2) =
      (1 + q ^ (2 * n + 3)) * (ramanujanHGCF q).dens (n + 1) +
        q ^ (2 * n + 2) * (ramanujanHGCF q).dens n := by
  exact dens_recurrence (ramanujanHGCF_s_get?_succ q n) rfl rfl

/-- Square-root-free Ramanujan--Göllnitz--Gordon continued fraction in $s$ ($q = s^2$):
`0 + s / ((1 + s^2) + s^4 / ((1 + s^6) + s^8 / ((1 + s^{10}) + ...)))`. -/
noncomputable def ramanujanHSqGCF (s : ℂ) : GenContFract ℂ where
  h := 0
  s := Stream'.Seq.nats.map fun n ↦ match n with
    | 0 => ⟨s, 1 + s ^ 2⟩
    | i + 1 => ⟨(s ^ 2) ^ (2 * i + 2), 1 + (s ^ 2) ^ (2 * i + 3)⟩
/-- Defining formula for `ramanujanHSqGCF`. -/
theorem ramanujanHSqGCF_def (s : ℂ) :
    ramanujanHSqGCF s = { h := 0, s := Stream'.Seq.nats.map fun n ↦ match n with
      | 0 => ⟨s, 1 + s ^ 2⟩
      | i + 1 => ⟨(s ^ 2) ^ (2 * i + 2), 1 + (s ^ 2) ^ (2 * i + 3)⟩ } := by rfl
/-- Head term of `ramanujanHSqGCF s`. -/
@[simp, grind =] theorem ramanujanHSqGCF_h (s : ℂ) : (ramanujanHSqGCF s).h = 0 := by rfl
/-- Initial pair `(s, 1 + s ^ 2)` of `ramanujanHSqGCF s`. -/
theorem ramanujanHSqGCF_s_get?_zero (s : ℂ) :
    (ramanujanHSqGCF s).s.get? 0 = some ⟨s, 1 + s ^ 2⟩ := by rfl
/-- `(i + 1)`-st pair of `ramanujanHSqGCF s`. -/
theorem ramanujanHSqGCF_s_get?_succ (s : ℂ) (i : ℕ) :
    (ramanujanHSqGCF s).s.get? (i + 1) =
      some ⟨(s ^ 2) ^ (2 * i + 2), 1 + (s ^ 2) ^ (2 * i + 3)⟩ := by rfl
/-- Zeroth numerator continuant of `ramanujanHSqGCF s`. -/
@[grind =] theorem ramanujanHSqGCF_nums_zero (s : ℂ) :
    (ramanujanHSqGCF s).nums 0 = 0 := by rfl
/-- First numerator continuant of `ramanujanHSqGCF s`. -/
@[simp, grind =] theorem ramanujanHSqGCF_nums_one (s : ℂ) :
    (ramanujanHSqGCF s).nums 1 = s := by
  rw [first_num_eq (ramanujanHSqGCF_s_get?_zero s)]; simp
/-- Zeroth denominator continuant of `ramanujanHSqGCF s`. -/
@[simp, grind =] theorem ramanujanHSqGCF_dens_zero (s : ℂ) :
    (ramanujanHSqGCF s).dens 0 = 1 := by rfl
/-- First denominator continuant of `ramanujanHSqGCF s`. -/
@[simp, grind =] theorem ramanujanHSqGCF_dens_one (s : ℂ) :
    (ramanujanHSqGCF s).dens 1 = 1 + s ^ 2 := by
  exact first_den_eq (ramanujanHSqGCF_s_get?_zero s)
/-- Exact scaling relation between convergents of `ramanujanHGCF q` and `ramanujanHUnitGCF q`. -/
theorem ramanujanHGCF_convs_eq (q : ℂ) (n : ℕ) :
    (ramanujanHGCF q).convs n = q ^ (1 / 2 : ℂ) * (ramanujanHUnitGCF q).convs n := by
  have hnums : ∀ k : ℕ, (ramanujanHGCF q).nums k =
      q ^ (1 / 2 : ℂ) * (ramanujanHUnitGCF q).nums k := fun k ↦ by
    induction k using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more k ih0 ih1 =>
      rw [ramanujanHGCF_nums_recurrence, ramanujanHUnitGCF_nums_recurrence, ih1, ih0]; ring
  have hdens : ∀ k : ℕ, (ramanujanHGCF q).dens k = (ramanujanHUnitGCF q).dens k := fun k ↦ by
    induction k using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more k ih0 ih1 =>
      rw [ramanujanHGCF_dens_recurrence, ramanujanHUnitGCF_dens_recurrence, ih1, ih0]
  rw [conv_eq_num_div_den, conv_eq_num_div_den, hnums n, hdens n, mul_div_assoc]
/-- Exact scaling relation between convergents of `ramanujanHSqGCF s` and
`ramanujanHUnitGCF (s ^ 2)`. -/
theorem ramanujanHSqGCF_convs_eq (s : ℂ) (n : ℕ) :
    (ramanujanHSqGCF s).convs n = s * (ramanujanHUnitGCF (s ^ 2)).convs n := by
  have hnums : ∀ k : ℕ, (ramanujanHSqGCF s).nums k =
      s * (ramanujanHUnitGCF (s ^ 2)).nums k := fun k ↦ by
    induction k using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more k ih0 ih1 =>
      rw [nums_recurrence (ramanujanHSqGCF_s_get?_succ s k) rfl rfl,
        ramanujanHUnitGCF_nums_recurrence (s ^ 2) k, ih1, ih0]; ring
  have hdens : ∀ k : ℕ, (ramanujanHSqGCF s).dens k =
      (ramanujanHUnitGCF (s ^ 2)).dens k := fun k ↦ by
    induction k using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more k ih0 ih1 =>
      rw [dens_recurrence (ramanujanHSqGCF_s_get?_succ s k) rfl rfl,
        ramanujanHUnitGCF_dens_recurrence (s ^ 2) k, ih1, ih0]
  rw [conv_eq_num_div_den, conv_eq_num_div_den, hnums n, hdens n, mul_div_assoc]

private noncomputable def rggGTerm (q : ℂ) (k j : ℕ) : ℂ :=
  q ^ (j ^ 2 + 2 * k * j) * TauCeti.qPochhammer (-q) (q ^ 2) j /
    TauCeti.qPochhammer (q ^ 2) (q ^ 2) j
private noncomputable def rggG (q : ℂ) (k : ℕ) : ℂ := ∑' j : ℕ, rggGTerm q k j

private lemma summable_norm_rggGTerm {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    Summable fun j : ℕ ↦ ‖rggGTerm q k j‖ := by
  have hq2 := norm_sq_lt_one hq
  obtain ⟨K, _, hK⟩ := inv_qPochhammer_self_le hq2
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left
      (Real.exp (‖q‖ / (1 - ‖q ^ 2‖)) * K))
  dsimp only [rggGTerm]
  have h1 : ‖TauCeti.qPochhammer (-q) (q ^ 2) j‖ ≤ Real.exp (‖q‖ / (1 - ‖q ^ 2‖)) := by
    simpa only [norm_neg] using QCalculus.norm_qPochhammer_le_exp (-q) hq2 j
  have h2 := hK j
  have h3 : ‖q ^ (j ^ 2 + 2 * k * j)‖ ≤ ‖q‖ ^ j := by
    rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
  rw [div_eq_mul_inv, norm_mul, norm_mul,
    show ‖q ^ (j ^ 2 + 2 * k * j)‖ * ‖TauCeti.qPochhammer (-q) (q ^ 2) j‖ *
      ‖(TauCeti.qPochhammer (q ^ 2) (q ^ 2) j)⁻¹‖ =
      ‖TauCeti.qPochhammer (-q) (q ^ 2) j‖ * ‖(TauCeti.qPochhammer (q ^ 2) (q ^ 2) j)⁻¹‖ *
        ‖q ^ (j ^ 2 + 2 * k * j)‖ by ring]
  gcongr

private lemma rggG_recurrence {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    rggG q k = (1 + q ^ (2 * k + 1)) * rggG q (k + 1) + q ^ (2 * k + 2) * rggG q (k + 2) := by
  have hs0 := (summable_norm_rggGTerm hq k).of_norm
  have hs1 := (summable_norm_rggGTerm hq (k + 1)).of_norm
  have hs2 := (summable_norm_rggGTerm hq (k + 2)).of_norm
  have hdiff : rggG q k - rggG q (k + 1) =
      q ^ (2 * k + 1) * rggG q (k + 1) + q ^ (2 * k + 2) * rggG q (k + 2) := by
    have hlhs : rggG q k - rggG q (k + 1) =
        ∑' m : ℕ, (rggGTerm q k (m + 1) - rggGTerm q (k + 1) (m + 1)) := by
      dsimp only [rggG]
      rw [hs0.tsum_eq_zero_add, hs1.tsum_eq_zero_add,
        show rggGTerm q k 0 = rggGTerm q (k + 1) 0 by simp [rggGTerm],
        add_sub_add_left_eq_sub, ← ((summable_nat_add_iff 1).mpr hs0).tsum_sub
          ((summable_nat_add_iff 1).mpr hs1)]
    rw [hlhs]; dsimp only [rggG]
    rw [← tsum_mul_left, ← tsum_mul_left,
      ← (hs1.mul_left (q ^ (2 * k + 1))).tsum_add (hs2.mul_left (q ^ (2 * k + 2)))]
    refine tsum_congr fun m ↦ ?_
    dsimp only [rggGTerm]
    have hq2 := norm_sq_lt_one hq
    have hqq := TauCeti.qPochhammer_succ (q ^ 2) (q ^ 2) m
    rw [← pow_succ', ← pow_mul, show 2 * (m + 1) = (2 * m + 1) + 1 by omega] at hqq
    have hqn := TauCeti.qPochhammer_succ (-q) (q ^ 2) m
    rw [neg_mul, sub_neg_eq_add, ← pow_mul, mul_comm q, ← pow_succ] at hqn
    have he1 : (m + 1) ^ 2 + 2 * (k + 1) * (m + 1) =
        ((m + 1) ^ 2 + 2 * k * (m + 1)) + ((2 * m + 1) + 1) := by ring
    have he2 : (m + 1) ^ 2 + 2 * k * (m + 1) = (2 * k + 1) + (m ^ 2 + 2 * (k + 1) * m) := by ring
    have he3 : ((2 * k + 1) + (m ^ 2 + 2 * (k + 1) * m)) + (2 * m + 1) =
        (2 * k + 2) + (m ^ 2 + 2 * (k + 2) * m) := by ring
    have hrhs2 : q ^ (2 * k + 2) *
        (q ^ (m ^ 2 + 2 * (k + 2) * m) * TauCeti.qPochhammer (-q) (q ^ 2) m /
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) m) =
        q ^ (2 * k + 1) * q ^ (m ^ 2 + 2 * (k + 1) * m) * q ^ (2 * m + 1) *
          TauCeti.qPochhammer (-q) (q ^ 2) m / TauCeti.qPochhammer (q ^ 2) (q ^ 2) m := by
      rw [← mul_div_assoc, ← mul_assoc, ← pow_add, ← he3, pow_add, pow_add]
    rw [he1, pow_add q ((m + 1) ^ 2 + 2 * k * (m + 1)), he2, hqq, hqn,
      pow_add q (2 * k + 1), hrhs2]
    field_simp [QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq2 m,
      one_sub_pow_succ_ne_zero hq (2 * m + 1)]
  linear_combination hdiff

private lemma tendsto_rggG {q : ℂ} (hq : ‖q‖ < 1) : Tendsto (rggG q) atTop (nhds 1) := by
  have hM_sum := summable_norm_rggGTerm hq 0
  have hdom : ∀ k j : ℕ, ‖rggGTerm q k j‖ ≤ ‖rggGTerm q 0 j‖ := fun k j ↦ by
    dsimp only [rggGTerm]
    simp only [mul_zero, zero_mul, add_zero, norm_div, norm_mul, norm_pow]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.le_add_right _ _)) (norm_nonneg _))
      (norm_nonneg _)
  have hlim_term : ∀ j : ℕ, Tendsto (fun k : ℕ ↦ rggGTerm q k j) atTop
      (nhds (if j = 0 then (1 : ℂ) else 0)) := fun j ↦ by
    cases j with
    | zero => simp [rggGTerm]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hp : Tendsto (fun k : ℕ ↦ (q ^ (2 * (m + 1))) ^ k) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_pow_lt_one_of_pos hq (by omega))
      have hrew : (fun k : ℕ ↦ rggGTerm q k (m + 1)) = fun k ↦
          (q ^ ((m + 1) ^ 2) * TauCeti.qPochhammer (-q) (q ^ 2) (m + 1) /
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (m + 1)) * (q ^ (2 * (m + 1))) ^ k := by
        ext k; dsimp only [rggGTerm]
        rw [← pow_mul, show 2 * (m + 1) * k = 2 * k * (m + 1) by ring, pow_add]; ring
      rw [hrew]; simpa using hp.const_mul _
  have ht := tendsto_tsum_of_dominated_convergence hM_sum hlim_term (Eventually.of_forall hdom)
  rwa [tsum_ite_eq] at ht

private lemma neg_one_pow_mul_neg_pow_sq (q : ℂ) (n : ℕ) :
    (-1 : ℂ) ^ n * (-q) ^ (n ^ 2) = q ^ (n ^ 2) := by
  rw [neg_eq_neg_one_mul q, mul_pow, ← mul_assoc, ← pow_add]
  obtain ⟨t, ht⟩ := (Nat.even_mul_pred_self n).two_dvd
  have hpar : n + n ^ 2 = 2 * (t + n) := by
    cases n with
    | zero => simp at ht ⊢; omega
    | succ m => simp only [Nat.add_sub_cancel] at ht; nlinarith
  rw [hpar, pow_mul, neg_one_sq, one_pow, one_mul]

private lemma ramanujanF_neg_pow_eq_tsum_nat {q : ℂ} (hq : ‖q‖ < 1) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ramanujanF (-(q ^ a)) (-(q ^ b)) = ∑' n : ℕ, if n = 0 then (1 : ℂ) else
      (-1 : ℂ) ^ n * (q ^ (a * (n * (n + 1) / 2) + b * (n * (n - 1) / 2)) +
        q ^ (a * (n * (n - 1) / 2) + b * (n * (n + 1) / 2))) := by
  let f : ℤ → ℂ := fun j ↦ (-(q ^ a)) ^ (j * (j + 1) / 2) * (-(q ^ b)) ^ (j * (j - 1) / 2)
  have hf : Summable f := summable_ramanujanF (by
    rw [neg_mul_neg, ← pow_add]; exact norm_pow_lt_one_of_pos hq (by omega))
  have hf_pos : Summable fun r : ℕ ↦ f ((r : ℤ) + 1) := hf.comp_injective fun _ _ h ↦ by omega
  have hf_neg : Summable fun r : ℕ ↦ f (-((r : ℤ) + 1)) := hf.comp_injective fun _ _ h ↦ by omega
  have hterm : ∀ r : ℕ, f ((r : ℤ) + 1) + f (-((r : ℤ) + 1)) =
      (-1 : ℂ) ^ (r + 1) * (q ^ (a * ((r + 1) * (r + 2) / 2) + b * ((r + 1) * r / 2)) +
        q ^ (a * ((r + 1) * r / 2) + b * ((r + 1) * (r + 2) / 2))) := fun r ↦ by
    set m : ℕ := r + 1
    have hp1 : ((m : ℤ) * ((m : ℤ) + 1)) / 2 = ((m * (m + 1) / 2 : ℕ) : ℤ) := by
      have h2 : (m : ℤ) * ((m : ℤ) + 1) = 2 * ((m * (m + 1) / 2 : ℕ) : ℤ) := by
        exact_mod_cast (two_mul_tri_nat m).symm
      omega
    have hp2 : ((m : ℤ) * ((m : ℤ) - 1)) / 2 = ((m * r / 2 : ℕ) : ℤ) := by
      have h2 : (m : ℤ) * ((m : ℤ) - 1) = 2 * ((m * r / 2 : ℕ) : ℤ) := by
        rw [show (m : ℤ) - 1 = (r : ℤ) by dsimp only [m]; omega, mul_comm (m : ℤ), mul_comm m r]
        exact_mod_cast (two_mul_tri_nat r).symm
      omega
    have hn1 : (-(m : ℤ)) * (-(m : ℤ) + 1) / 2 = ((m * r / 2 : ℕ) : ℤ) := by
      rw [show (-(m : ℤ)) * (-(m : ℤ) + 1) = (m : ℤ) * ((m : ℤ) - 1) by ring, hp2]
    have hn2 : (-(m : ℤ)) * (-(m : ℤ) - 1) / 2 = ((m * (m + 1) / 2 : ℕ) : ℤ) := by
      rw [show (-(m : ℤ)) * (-(m : ℤ) - 1) = (m : ℤ) * ((m : ℤ) + 1) by ring, hp1]
    have hpar : (-1 : ℂ) ^ (m * (m + 1) / 2) * (-1 : ℂ) ^ (m * r / 2) = (-1 : ℂ) ^ m := by
      rw [← pow_add]
      have hsum : m * (m + 1) / 2 + m * r / 2 = m ^ 2 := by
        have h1 := two_mul_tri_nat m; have h2 := two_mul_tri_nat r
        rw [mul_comm m r]; dsimp only [m] at h1 ⊢; nlinarith
      obtain ⟨t, ht⟩ := (Nat.even_mul_pred_self m).two_dvd
      have hsq : m ^ 2 = m + 2 * t := by
        dsimp only [m] at ht ⊢; rw [Nat.add_sub_cancel] at ht; nlinarith
      rw [hsum, hsq, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    dsimp only [f]
    rw [show ((r : ℤ) + 1) = (m : ℤ) by dsimp only [m]; push_cast; rfl, hp1, hp2, hn1, hn2,
      zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast,
      neg_eq_neg_one_mul (q ^ a), neg_eq_neg_one_mul (q ^ b),
      mul_pow, mul_pow, mul_pow, mul_pow,
      ← pow_mul q, ← pow_mul q, ← pow_mul q, ← pow_mul q]
    have hmul1 : ((-1 : ℂ) ^ (m * (m + 1) / 2) * q ^ (a * (m * (m + 1) / 2))) *
        ((-1 : ℂ) ^ (m * r / 2) * q ^ (b * (m * r / 2))) =
        ((-1 : ℂ) ^ (m * (m + 1) / 2) * (-1 : ℂ) ^ (m * r / 2)) *
          q ^ (a * (m * (m + 1) / 2) + b * (m * r / 2)) := by rw [pow_add]; ring
    have hmul2 : ((-1 : ℂ) ^ (m * r / 2) * q ^ (a * (m * r / 2))) *
        ((-1 : ℂ) ^ (m * (m + 1) / 2) * q ^ (b * (m * (m + 1) / 2))) =
        ((-1 : ℂ) ^ (m * (m + 1) / 2) * (-1 : ℂ) ^ (m * r / 2)) *
          q ^ (a * (m * r / 2) + b * (m * (m + 1) / 2)) := by rw [pow_add]; ring
    rw [hmul1, hmul2, hpar]; dsimp only [m]; ring
  let g : ℕ → ℂ := fun n ↦ if n = 0 then (1 : ℂ) else
    (-1 : ℂ) ^ n * (q ^ (a * (n * (n + 1) / 2) + b * (n * (n - 1) / 2)) +
      q ^ (a * (n * (n - 1) / 2) + b * (n * (n + 1) / 2)))
  have hg_succ : (fun r : ℕ ↦ g (r + 1)) = fun r : ℕ ↦ f ((r : ℤ) + 1) + f (-((r : ℤ) + 1)) := by
    ext r; rw [hterm r]; dsimp only [g]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, show r + 1 + 1 = r + 2 by omega]
  have hg_sum : Summable g := (summable_nat_add_iff 1).mp (hg_succ.symm ▸ hf_pos.add hf_neg)
  rw [ramanujanF_def]; change (∑' j : ℤ, f j) = ∑' n : ℕ, g n
  rw [tsum_of_add_one_of_neg_add_one hf_pos hf_neg, hg_sum.tsum_eq_zero_add, hg_succ,
    (hf_pos.tsum_add hf_neg), show f 0 = 1 by simp [f], show g 0 = 1 by simp [g]]; ring

private lemma rggG_zero {q : ℂ} (hq : ‖q‖ < 1) :
    rggG q 0 = (TauCeti.qPochhammerInf (-q) (q ^ 2) /
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) * ramanujanF (-(q ^ 3)) (-(q ^ 5)) := by
  have hq2 := norm_sq_lt_one hq
  have hq_neg : ‖-q‖ < 1 := by rwa [norm_neg]
  have hpair : QCalculus.IsBaileyPair 1 ((-q) ^ 2)
      (QCalculus.eulerPentagonalAlpha (q ^ 2)) (QCalculus.eulerPentagonalBeta (q ^ 2)) := by
    rw [neg_sq]
    exact QCalculus.isBaileyPair_eulerPentagonal
      (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq2)
  have hα_sum : Summable fun n : ℕ ↦
      ‖QCalculus.eulerPentagonalAlpha (q ^ 2) n‖ * ‖-q‖ ^ (n ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left 2)
    rw [norm_neg]
    cases n with
    | zero => simp
    | succ r =>
      rw [QCalculus.eulerPentagonalAlpha_succ, norm_mul, norm_mul, norm_pow (-1 : ℂ), norm_neg,
        norm_one, one_pow, one_mul, norm_pow, norm_pow]
      have h1 : ‖(1 : ℂ) + (q ^ 2) ^ (r + 1)‖ ≤ 2 :=
        (norm_add_le (1 : ℂ) _).trans (by
          rw [norm_one, norm_pow]; linarith [pow_le_one₀ (norm_nonneg (q ^ 2)) hq2.le (n := r + 1)])
      have h2 : (‖q‖ ^ 2) ^ ((r + 1) * (3 * (r + 1) - 1) / 2) ≤ 1 :=
        pow_le_one₀ (by positivity) (by nlinarith [norm_nonneg q])
      have h3 : ‖q‖ ^ ((r + 1) ^ 2) ≤ ‖q‖ ^ (r + 1) :=
        pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
      calc (‖q‖ ^ 2) ^ ((r + 1) * (3 * (r + 1) - 1) / 2) *
            ‖1 + (q ^ 2) ^ (r + 1)‖ * ‖q‖ ^ ((r + 1) ^ 2)
          ≤ 1 * 2 * ‖q‖ ^ (r + 1) := by gcongr
        _ = 2 * ‖q‖ ^ (r + 1) := by ring
  have hb := QCalculus.tsum_bailey_s2_one_neg hpair hq_neg hα_sum
  rw [neg_sq] at hb
  have hlhs : rggG q 0 = ∑' n : ℕ, (-1 : ℂ) ^ n * (-q) ^ (n ^ 2) *
      TauCeti.qPochhammer (-q) (q ^ 2) n * QCalculus.eulerPentagonalBeta (q ^ 2) n := by
    dsimp only [rggG]; refine tsum_congr fun n ↦ ?_
    rw [neg_one_pow_mul_neg_pow_sq, QCalculus.eulerPentagonalBeta_def, rggGTerm]
    simp [div_eq_mul_inv]
  have hrhs : (∑' n : ℕ, (-1 : ℂ) ^ n * (-q) ^ (n ^ 2) *
      QCalculus.eulerPentagonalAlpha (q ^ 2) n) = ramanujanF (-(q ^ 3)) (-(q ^ 5)) := by
    rw [ramanujanF_neg_pow_eq_tsum_nat hq (by norm_num) (by norm_num)]
    refine tsum_congr fun n ↦ ?_
    rw [neg_one_pow_mul_neg_pow_sq]
    cases n with
    | zero => simp
    | succ r =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, QCalculus.eulerPentagonalAlpha_succ,
        Nat.add_sub_cancel]
      have hdvd : 2 * ((r + 1) * (3 * (r + 1) - 1) / 2) = (r + 1) * (3 * r + 2) := by
        rw [show 3 * (r + 1) - 1 = 3 * r + 2 by omega]
        obtain ⟨t, ht⟩ := even_iff_two_dvd.mp (Nat.even_mul_succ_self r)
        exact Nat.mul_div_cancel' ⟨t + (r + 1) ^ 2, by nlinarith⟩
      have he1 : (r + 1) ^ 2 + 2 * ((r + 1) * (3 * (r + 1) - 1) / 2) =
          3 * ((r + 1) * (r + 1 + 1) / 2) + 5 * ((r + 1) * r / 2) := by
        have h1 := two_mul_tri_nat (r + 1); have h2 := two_mul_tri_nat r
        rw [mul_comm (r + 1) r]; nlinarith
      have he2 : (r + 1) ^ 2 + 2 * ((r + 1) * (3 * (r + 1) - 1) / 2) + 2 * (r + 1) =
          3 * ((r + 1) * r / 2) + 5 * ((r + 1) * (r + 1 + 1) / 2) := by
        have h1 := two_mul_tri_nat (r + 1); have h2 := two_mul_tri_nat r
        rw [mul_comm (r + 1) r]; nlinarith
      rw [← pow_mul q 2, ← pow_mul q 2,
        show q ^ ((r + 1) ^ 2) * ((-1 : ℂ) ^ (r + 1) *
            q ^ (2 * ((r + 1) * (3 * (r + 1) - 1) / 2)) * (1 + q ^ (2 * (r + 1)))) =
          (-1 : ℂ) ^ (r + 1) * (q ^ ((r + 1) ^ 2 + 2 * ((r + 1) * (3 * (r + 1) - 1) / 2)) +
            q ^ ((r + 1) ^ 2 + 2 * ((r + 1) * (3 * (r + 1) - 1) / 2) + 2 * (r + 1))) by
          rw [pow_add, pow_add]; ring,
        he2, he1]
  rw [hlhs, hb, hrhs]

private noncomputable def rggAlpha1 (Q : ℂ) (r : ℕ) : ℂ :=
  if r = 0 then 1 else (-1 : ℂ) ^ r * (Q ^ (3 * r * (r - 1) / 2) + Q ^ (3 * r * (r + 1) / 2))

private noncomputable def rggBeta1 (Q : ℂ) (n : ℕ) : ℂ :=
  Q ^ n / TauCeti.qPochhammer Q Q n

private lemma isBaileyPair_rggOne {Q : ℂ} (hQ : ∀ m : ℕ, TauCeti.qPochhammer Q Q m ≠ 0) :
    QCalculus.IsBaileyPair 1 Q (rggAlpha1 Q) (rggBeta1 Q) := by
  intro n
  have h1Q : 1 - Q ≠ 0 := by simpa using hQ 1
  let u : ℕ → ℂ := fun s ↦ (-1 : ℂ) ^ s * Q ^ (3 * s * (s + 1) / 2)
  let D : ℕ → ℂ := fun r ↦ TauCeti.qPochhammer Q Q (n + r) * TauCeti.qPochhammer Q Q (n - r)
  have hu_step : ∀ s : ℕ, rggAlpha1 Q (s + 1) = u (s + 1) - u s := fun s ↦ by
    dsimp only [rggAlpha1, u]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      show 3 * (s + 1) * s = 3 * s * (s + 1) by ring, pow_succ (-1 : ℂ) s]; ring
  have hsum1 : (∑ r ∈ Finset.range (n + 1),
      rggAlpha1 Q r / (TauCeti.qPochhammer (1 * Q) Q (n + r) * TauCeti.qPochhammer Q Q (n - r))) =
      (∑ s ∈ Finset.range (n + 1), u s / D s) - ∑ s ∈ Finset.range n, u s / D (s + 1) := by
    simp only [one_mul]; change (∑ r ∈ Finset.range (n + 1), rggAlpha1 Q r / D r) = _
    rw [Finset.sum_range_succ' (fun r ↦ rggAlpha1 Q r / D r) n,
      Finset.sum_range_succ' (fun s ↦ u s / D s) n,
      show rggAlpha1 Q 0 = u 0 by simp [rggAlpha1, u],
      Finset.sum_congr rfl fun s _ ↦ by rw [hu_step s, sub_div], Finset.sum_sub_distrib]; ring
  have hsum2 : (∑ s ∈ Finset.range n, u s / D (s + 1)) =
      ∑ s ∈ Finset.range (n + 1), u s * (1 - Q ^ (n - s)) /
        (TauCeti.qPochhammer Q Q (n + s + 1) * TauCeti.qPochhammer Q Q (n - s)) := by
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, sub_self, mul_zero, zero_div, add_zero]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hslt : s < n := Finset.mem_range.mp hs
    have hsub : n - s = (n - (s + 1)) + 1 := by omega
    have hqq := TauCeti.qPochhammer_succ Q Q (n - (s + 1))
    rw [← pow_succ', ← hsub] at hqq; dsimp only [D]
    rw [show n + (s + 1) = n + s + 1 by omega, hqq]
    field_simp [hQ (n + s + 1), hQ (n - (s + 1)), right_ne_zero_of_mul (hqq ▸ hQ (n - s))]
  have hcomb : (∑ s ∈ Finset.range (n + 1), u s / D s) -
      (∑ s ∈ Finset.range (n + 1), u s * (1 - Q ^ (n - s)) /
        (TauCeti.qPochhammer Q Q (n + s + 1) * TauCeti.qPochhammer Q Q (n - s))) =
      Q ^ n * ∑ s ∈ Finset.range (n + 1), QCalculus.slaterPentagonalAlpha Q s /
        (TauCeti.qPochhammer (Q * Q) Q (n + s) * TauCeti.qPochhammer Q Q (n - s)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsle : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hqq1 : TauCeti.qPochhammer Q Q (n + s + 1) =
        TauCeti.qPochhammer Q Q (n + s) * (1 - Q ^ (n + s + 1)) := by
      rw [TauCeti.qPochhammer_succ, ← pow_succ']
    have hqq2 := TauCeti.qPochhammer_succ_left Q Q (n + s)
    have hexp1 : 3 * s * (s + 1) / 2 + (n - s) = n + s * (3 * s + 1) / 2 := by
      have h1 : 2 * (3 * s * (s + 1) / 2) = 3 * (s * (s + 1)) := by
        rw [mul_assoc 3 s]; obtain ⟨t, ht⟩ := even_iff_two_dvd.mp (Nat.even_mul_succ_self s)
        rw [ht, show 3 * (2 * t) = 2 * (3 * t) by ring, Nat.mul_div_cancel_left _ two_pos]
      have h2 : 2 * (s * (3 * s + 1) / 2) = s * (3 * s + 1) := by
        obtain ⟨t, ht⟩ := even_iff_two_dvd.mp (Nat.even_mul_succ_self s)
        exact Nat.mul_div_cancel' ⟨t + s ^ 2, by nlinarith⟩
      have hsub := Nat.sub_add_cancel hsle
      nlinarith
    have hexp2 : (n - s) + (2 * s + 1) = n + s + 1 := by omega
    dsimp only [D, u]
    rw [QCalculus.slaterPentagonalAlpha_def]
    have hLHS : (-1 : ℂ) ^ s * Q ^ (3 * s * (s + 1) / 2) /
          (TauCeti.qPochhammer Q Q (n + s) * TauCeti.qPochhammer Q Q (n - s)) -
        (-1 : ℂ) ^ s * Q ^ (3 * s * (s + 1) / 2) * (1 - Q ^ (n - s)) /
          (TauCeti.qPochhammer Q Q (n + s + 1) * TauCeti.qPochhammer Q Q (n - s)) =
        (-1 : ℂ) ^ s * (Q ^ (3 * s * (s + 1) / 2) * Q ^ (n - s)) * (1 - Q ^ (2 * s + 1)) /
          (TauCeti.qPochhammer Q Q (n + s + 1) * TauCeti.qPochhammer Q Q (n - s)) := by
      rw [hqq1]
      field_simp [hQ (n + s), hQ (n - s), right_ne_zero_of_mul (hqq1 ▸ hQ (n + s + 1))]
      rw [← hexp2, pow_add Q (n - s)]; ring
    rw [hLHS, ← pow_add Q, hexp1, pow_add Q n, hqq2]
    field_simp [h1Q, right_ne_zero_of_mul (hqq2 ▸ hQ (n + s + 1)), hQ (n - s)]
  rw [hsum1, hsum2, hcomb, ← QCalculus.isBaileyPair_slaterPentagonal hQ n,
    QCalculus.slaterPentagonalBeta_def, rggBeta1, div_eq_mul_inv]

private lemma rggG_one {q : ℂ} (hq : ‖q‖ < 1) :
    rggG q 1 = (TauCeti.qPochhammerInf (-q) (q ^ 2) /
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) * ramanujanF (-q) (-(q ^ 7)) := by
  have hq2 := norm_sq_lt_one hq
  have hq_neg : ‖-q‖ < 1 := by rwa [norm_neg]
  have hpair : QCalculus.IsBaileyPair 1 ((-q) ^ 2)
      (rggAlpha1 (q ^ 2)) (rggBeta1 (q ^ 2)) := by
    rw [neg_sq]
    exact isBaileyPair_rggOne (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq2)
  have hα_sum : Summable fun n : ℕ ↦ ‖rggAlpha1 (q ^ 2) n‖ * ‖-q‖ ^ (n ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left 2)
    rw [norm_neg]
    cases n with
    | zero => simp [rggAlpha1]
    | succ r =>
      dsimp only [rggAlpha1]
      simp only [Nat.succ_ne_zero, ↓reduceIte, norm_mul, norm_pow (-1 : ℂ), norm_neg, norm_one,
        one_pow, one_mul]
      have h1 : ‖(q ^ 2) ^ (3 * (r + 1) * (r + 1 - 1) / 2) +
          (q ^ 2) ^ (3 * (r + 1) * (r + 1 + 1) / 2)‖ ≤ 2 :=
        (norm_add_le _ _).trans (by
          simp only [← pow_mul, norm_pow]
          linarith [pow_le_one₀ (norm_nonneg q) hq.le
              (n := 2 * (3 * (r + 1) * (r + 1 - 1) / 2)),
            pow_le_one₀ (norm_nonneg q) hq.le
              (n := 2 * (3 * (r + 1) * (r + 1 + 1) / 2))])
      have h2 : ‖q‖ ^ ((r + 1) ^ 2) ≤ ‖q‖ ^ (r + 1) :=
        pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
      gcongr
  have hb := QCalculus.tsum_bailey_s2_one_neg hpair hq_neg hα_sum
  rw [neg_sq] at hb
  have hlhs : rggG q 1 = ∑' n : ℕ, (-1 : ℂ) ^ n * (-q) ^ (n ^ 2) *
      TauCeti.qPochhammer (-q) (q ^ 2) n * rggBeta1 (q ^ 2) n := by
    dsimp only [rggG]; refine tsum_congr fun n ↦ ?_
    rw [neg_one_pow_mul_neg_pow_sq, rggBeta1, rggGTerm, ← pow_mul q 2 n, mul_one,
      pow_add q (n ^ 2) (2 * n)]; ring
  have hrhs : (∑' n : ℕ, (-1 : ℂ) ^ n * (-q) ^ (n ^ 2) * rggAlpha1 (q ^ 2) n) =
      ramanujanF (-q) (-(q ^ 7)) := by
    have hf := ramanujanF_neg_pow_eq_tsum_nat hq (a := 1) (b := 7) (by norm_num) (by norm_num)
    rw [pow_one] at hf; rw [hf]
    refine tsum_congr fun n ↦ ?_
    rw [neg_one_pow_mul_neg_pow_sq]
    cases n with
    | zero => simp [rggAlpha1]
    | succ r =>
      dsimp only [rggAlpha1]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, one_mul]
      have he1 : (r + 1) ^ 2 + 2 * (3 * (r + 1) * r / 2) =
          (r + 1) * (r + 1 + 1) / 2 + 7 * ((r + 1) * r / 2) := by
        have h1 := two_mul_tri_nat (r + 1); have h2 := two_mul_tri_nat r
        have h3 : 2 * (3 * (r + 1) * r / 2) = 3 * (r * (r + 1)) := by
          rw [mul_assoc 3, mul_comm (r + 1) r]
          obtain ⟨t, ht⟩ := even_iff_two_dvd.mp (Nat.even_mul_succ_self r)
          rw [ht, show 3 * (2 * t) = 2 * (3 * t) by ring, Nat.mul_div_cancel_left _ two_pos]
        rw [mul_comm (r + 1) r]; nlinarith
      have he2 : (r + 1) ^ 2 + 2 * (3 * (r + 1) * (r + 1 + 1) / 2) =
          (r + 1) * r / 2 + 7 * ((r + 1) * (r + 1 + 1) / 2) := by
        have h1 := two_mul_tri_nat (r + 1); have h2 := two_mul_tri_nat r
        have h3 : 2 * (3 * (r + 1) * (r + 1 + 1) / 2) = 3 * ((r + 1) * (r + 1 + 1)) := by
          rw [mul_assoc 3]
          obtain ⟨t, ht⟩ := even_iff_two_dvd.mp (Nat.even_mul_succ_self (r + 1))
          rw [ht, show 3 * (2 * t) = 2 * (3 * t) by ring, Nat.mul_div_cancel_left _ two_pos]
        rw [mul_comm (r + 1) r]; nlinarith
      rw [← pow_mul q 2, ← pow_mul q 2,
        show q ^ ((r + 1) ^ 2) * ((-1 : ℂ) ^ (r + 1) *
            (q ^ (2 * (3 * (r + 1) * r / 2)) + q ^ (2 * (3 * (r + 1) * (r + 1 + 1) / 2)))) =
          (-1 : ℂ) ^ (r + 1) * (q ^ ((r + 1) ^ 2 + 2 * (3 * (r + 1) * r / 2)) +
            q ^ ((r + 1) ^ 2 + 2 * (3 * (r + 1) * (r + 1 + 1) / 2))) by
          rw [pow_add, pow_add]; ring,
        he2, he1]
  rw [hlhs, hb, hrhs]

private lemma summable_norm_pow_two_mul_add {q : ℂ} (hq : ‖q‖ < 1) (c : ℕ) :
    Summable fun n : ℕ ↦ ‖q ^ (2 * n + c)‖ := by
  have hq2 := norm_sq_lt_one hq
  exact ((summable_geometric_of_lt_one (norm_nonneg (q ^ 2)) hq2).mul_right (‖q‖ ^ c)).congr
    fun n ↦ by simp only [pow_add, pow_mul, norm_mul, norm_pow]

/-- Convergence of the numerator continuants of `ramanujanHUnitGCF q` to
`((-q; q^2)_∞ / (q^2; q^2)_∞) * f(-q, -q^7)` for `‖q‖ < 1`. -/
theorem tendsto_ramanujanHUnitGCF_nums {q : ℂ} (hq : ‖q‖ < 1) :
    Tendsto (ramanujanHUnitGCF q).nums atTop
      (nhds ((TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) *
        ramanujanF (-q) (-(q ^ 7)))) := by
  have h := contiguous_seq_tendsto
    (c := fun n ↦ q ^ (2 * n + 2)) (d := fun n ↦ q ^ (2 * n + 1))
    (summable_norm_pow_two_mul_add hq 2) (summable_norm_pow_two_mul_add hq 1)
    (rggG_recurrence hq) (tendsto_rggG hq) (X := (ramanujanHUnitGCF q).nums)
    (fun n ↦ by
      simpa only [show 2 * (n + 1) + 1 = 2 * n + 3 by omega] using
        ramanujanHUnitGCF_nums_recurrence q n)
  rw [ramanujanHUnitGCF_nums_one, ramanujanHUnitGCF_nums_zero, one_mul, mul_zero, zero_mul,
    add_zero, rggG_one hq] at h
  exact h

/-- Convergence of the denominator continuants of `ramanujanHUnitGCF q` to
`((-q; q^2)_∞ / (q^2; q^2)_∞) * f(-q^3, -q^5)` for `‖q‖ < 1`. -/
theorem tendsto_ramanujanHUnitGCF_dens {q : ℂ} (hq : ‖q‖ < 1) :
    Tendsto (ramanujanHUnitGCF q).dens atTop
      (nhds ((TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) *
        ramanujanF (-(q ^ 3)) (-(q ^ 5)))) := by
  have h := contiguous_seq_tendsto
    (c := fun n ↦ q ^ (2 * n + 2)) (d := fun n ↦ q ^ (2 * n + 1))
    (summable_norm_pow_two_mul_add hq 2) (summable_norm_pow_two_mul_add hq 1)
    (rggG_recurrence hq) (tendsto_rggG hq) (X := (ramanujanHUnitGCF q).dens)
    (fun n ↦ by
      simpa only [show 2 * (n + 1) + 1 = 2 * n + 3 by omega] using
        ramanujanHUnitGCF_dens_recurrence q n)
  have hL : (ramanujanHUnitGCF q).dens 1 * rggG q 1 +
      q ^ (2 * 0 + 2) * (ramanujanHUnitGCF q).dens 0 * rggG q 2 = rggG q 0 := by
    rw [ramanujanHUnitGCF_dens_one, ramanujanHUnitGCF_dens_zero]
    have hr0 := rggG_recurrence hq 0
    simp only [mul_zero, zero_add, pow_one] at hr0 ⊢
    linear_combination -hr0
  rwa [hL, rggG_zero hq] at h

/-- Convergence of the unit-numerator Ramanujan--Göllnitz--Gordon continued fraction
`ramanujanHUnitGCF q` to `f(-q, -q^7) / f(-q^3, -q^5)` for all `‖q‖ < 1`. -/
theorem tendsto_ramanujanHUnitGCF {q : ℂ} (hq : ‖q‖ < 1) :
    Tendsto (ramanujanHUnitGCF q).convs atTop
      (nhds (ramanujanF (-q) (-(q ^ 7)) / ramanujanF (-(q ^ 3)) (-(q ^ 5)))) := by
  have hq2 := norm_sq_lt_one hq
  have hfac_ne : TauCeti.qPochhammerInf (-q) (q ^ 2) /
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    div_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (a := -q) hq2
      (by simpa only [norm_neg] using hq))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2)
  have hf_ne : ramanujanF (-(q ^ 3)) (-(q ^ 5)) ≠ 0 :=
    ramanujanF_ne_zero_of_norm_lt_one
      (by rw [norm_neg]; exact norm_pow_lt_one_of_pos hq (by norm_num))
      (by rw [norm_neg]; exact norm_pow_lt_one_of_pos hq (by norm_num))
  have hdiv := (tendsto_ramanujanHUnitGCF_nums hq).div
    (tendsto_ramanujanHUnitGCF_dens hq) (mul_ne_zero hfac_ne hf_ne)
  rw [mul_div_mul_left _ _ hfac_ne] at hdiv
  exact hdiv.congr fun _ ↦ conv_eq_num_div_den.symm

/-- Convergence of the Ramanujan--Göllnitz--Gordon continued fraction `ramanujanHGCF q`
(`\eqref{H}`) to `ramanujanH q = q^{1/2} f(-q, -q^7) / f(-q^3, -q^5)` on the open unit disc
`‖q‖ < 1`. -/
theorem tendsto_ramanujanHGCF {q : ℂ} (hq : ‖q‖ < 1) :
    Tendsto (ramanujanHGCF q).convs atTop (nhds (ramanujanH q)) := by
  have h := (tendsto_ramanujanHUnitGCF hq).const_mul (q ^ (1 / 2 : ℂ))
  rw [← mul_div_assoc, ← ramanujanH_def] at h
  exact h.congr fun n ↦ (ramanujanHGCF_convs_eq q n).symm

/-- Convergence of the square-root-free Ramanujan--Göllnitz--Gordon continued fraction
`ramanujanHSqGCF s` to `ramanujanH_sq s = s f(-s^2, -s^{14}) / f(-s^6, -s^{10})` for `‖s‖ < 1`. -/
theorem tendsto_ramanujanHSqGCF {s : ℂ} (hs : ‖s‖ < 1) :
    Tendsto (ramanujanHSqGCF s).convs atTop (nhds (ramanujanH_sq s)) := by
  have h := (tendsto_ramanujanHUnitGCF (norm_sq_lt_one hs)).const_mul s
  rw [← mul_div_assoc, show (s ^ 2) ^ 7 = s ^ 14 by ring, show (s ^ 2) ^ 3 = s ^ 6 by ring,
    show (s ^ 2) ^ 5 = s ^ 10 by ring, ← ramanujanH_sq_def] at h
  exact h.congr fun n ↦ (ramanujanHSqGCF_convs_eq s n).symm

end RGGCF

/-! ### Non-vacuity witness -/

section Witness

/-- Non-vacuity witness at $q = 1 / 4$: both `ramanujanHGCF (1 / 4)` and `ramanujanIGCF (1 / 4)`
converge to nonzero values `ramanujanH (1 / 4)` and `ramanujanI (1 / 4)`. -/
theorem tendsto_continuedFractions_quarter_witness :
    ‖(1 / 4 : ℂ)‖ < 1 ∧
      ramanujanH (1 / 4) ≠ 0 ∧
      ramanujanI (1 / 4) ≠ 0 ∧
      Tendsto (ramanujanHGCF (1 / 4)).convs atTop (nhds (ramanujanH (1 / 4))) ∧
      Tendsto (ramanujanIGCF (1 / 4)).convs atTop (nhds (ramanujanI (1 / 4))) := by
  have hq : ‖(1 / 4 : ℂ)‖ < 1 := by norm_num
  have hq0 : 0 < ‖(1 / 4 : ℂ)‖ := by norm_num
  exact ⟨hq, ramanujanH_ne_zero hq0 hq, ramanujanI_ne_zero hq,
    tendsto_ramanujanHGCF hq, tendsto_ramanujanIGCF hq⟩

end Witness

end Papers.arxiv_2603_29284
