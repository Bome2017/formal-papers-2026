module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koustav Banerjee, Manosij Ghosh Dastidar,
   "Conguences for Odd Unimodal Sequences and a Problem of Bringmann And Lovejoy",
   arXiv:2610.20135v1, https://arxiv.org/abs/2610.20135v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.NumberTheory.QSeries.TwoDissection
public import Papers.arxiv_2610_20135.Defs
public import Papers.arxiv_2610_20135.GeneratingFunctions
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

import PaperLib.Analysis.QCalculus.QGauss
import Papers.arxiv_2610_20135.OpenDiscEval

/-!
# Analytic $q$-Series Helpers and Bailey-Pair Expansions for Third-Order Mock Theta Functions

Analytic $q$-series convergence, double-sum rearrangement, and Bailey-pair partial-fraction
expansions for Ramanujan's third-order mock theta functions $f(q)$ and $\omega(q)$ on the open
disc $\lVert z \rVert < 1 / 32$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `summable_prod_mul_pow`, `tsum_sum_range_succ_eq`, `norm_qPochhammerInf_le_norm_qPochhammer`:
  analytic double-sum and $q$-Pochhammer norm bounds on the open unit disc.
* `qPochhammerInf_mul_evalAt_mockThetaF`: partial-fraction expansion of $(z; z)_\infty f(z)$.
* `qPochhammerInf_mul_evalAt_mockThetaOmega`: partial-fraction expansion of
  $(z^2; z^2)_\infty \omega(z)$.

## Source correspondence

Supporting analytic $q$-series machinery for Section 2 (`\label{thm:watson}`, `\eqref{W1}`,
`\eqref{W2}`, `\eqref{thm:fine}`) of `UnimodalcongruenceBL.tex`
(`arXiv:2610.20135`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_20135

open PowerSeries QAnalogue
open scoped PowerSeries.WithPiTopology

/-! ### Double-Sum Rearrangements and $q$-Pochhammer Norm Bounds -/

section AnalyticHelpers

/-- Product-type geometric summability on `ℕ × ℕ` for `0 ≤ r < 1` and `0 ≤ C`. -/
theorem summable_prod_mul_pow {C r : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun p : ℕ × ℕ ↦ C * r ^ (p.1 + p.2) := by
  refine (summable_prod_of_nonneg fun p ↦ mul_nonneg hC (pow_nonneg hr0 _)).mpr ⟨fun k ↦ ?_, ?_⟩
  · simpa [pow_add, mul_assoc] using (summable_geometric_of_lt_one hr0 hr1).mul_left (C * r ^ k)
  · have hrow : (fun k : ℕ ↦ ∑' m : ℕ, C * r ^ (k + m)) =
        fun k : ℕ ↦ C * (1 - r)⁻¹ * r ^ k := by
      ext k
      simp only [pow_add, ← mul_assoc, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
      ring
    rw [hrow]
    exact (summable_geometric_of_lt_one hr0 hr1).mul_left _

/-- Rearrangement of an iterated triangular sum `∑' n, ∑ k ∈ range (n + 1), f n k` into
`∑' k, ∑' m, f (k + m) k`. -/
theorem tsum_sum_range_succ_eq {f : ℕ → ℕ → ℂ}
    (hs : Summable fun p : ℕ × ℕ ↦ f (p.1 + p.2) p.1) :
    (∑' n : ℕ, ∑ k ∈ Finset.range (n + 1), f n k) = ∑' k : ℕ, ∑' m : ℕ, f (k + m) k := by
  let e : ℕ × ℕ ≃ {p : ℕ × ℕ // p.2 ≤ p.1} :=
    { toFun := fun p ↦ ⟨(p.1 + p.2, p.1), Nat.le_add_right p.1 p.2⟩
      invFun := fun q ↦ (q.1.2, q.1.1 - q.1.2)
      left_inv := fun ⟨k, m⟩ ↦ Prod.ext rfl (Nat.add_sub_cancel_left k m)
      right_inv := fun ⟨⟨n, k⟩, h⟩ ↦ Subtype.ext (Prod.ext (Nat.add_sub_of_le h) rfl) }
  let g : ℕ × ℕ → ℂ := fun p ↦ if p.2 ≤ p.1 then f p.1 p.2 else 0
  have hsub : Summable (g ∘ Subtype.val : {p : ℕ × ℕ // p.2 ≤ p.1} → ℂ) :=
    e.summable_iff.mp (hs.congr fun ⟨k, m⟩ ↦
      (ite_eq_left_iff.mpr fun h ↦ (h (Nat.le_add_right k m)).elim).symm)
  have hg : Summable g :=
    ((summable_subtype_iff_indicator (s := {p : ℕ × ℕ | p.2 ≤ p.1})).mp hsub).congr fun p ↦ by
      dsimp [g, Set.indicator]
      split_ifs with h <;> simp
  have h1 : (∑' n : ℕ, ∑ k ∈ Finset.range (n + 1), f n k) = ∑' p : ℕ × ℕ, g p := by
    rw [hg.tsum_prod]
    refine tsum_congr fun n ↦ ?_
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦
      ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_range.not.mp hk) (Nat.lt_succ_of_le h)).elim]
    exact Finset.sum_congr rfl fun k hk ↦
      (ite_eq_left_iff.mpr fun h ↦ (h (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).elim).symm
  have h2 : (∑' p : ℕ × ℕ, g p) = ∑' k : ℕ, ∑' m : ℕ, f (k + m) k := by
    have hind : (∑' p : ℕ × ℕ, g p) = ∑' q : {p : ℕ × ℕ // p.2 ≤ p.1}, g q.1 := by
      have h_ind : (fun p : ℕ × ℕ ↦ {p : ℕ × ℕ | p.2 ≤ p.1}.indicator g p) = g := by
        ext p; dsimp [g, Set.indicator]; split_ifs with h <;> simp
      calc (∑' p : ℕ × ℕ, g p)
          = ∑' p : ℕ × ℕ, {p : ℕ × ℕ | p.2 ≤ p.1}.indicator g p := by rw [h_ind]
        _ = ∑' q : {p : ℕ × ℕ | p.2 ≤ p.1}, g q.1 :=
            (tsum_subtype {p : ℕ × ℕ | p.2 ≤ p.1} g).symm
    have he : (∑' q : {p : ℕ × ℕ // p.2 ≤ p.1}, g q.1) = ∑' k : ℕ, ∑' m : ℕ, f (k + m) k := by
      rw [← e.tsum_eq (fun q : {p : ℕ × ℕ // p.2 ≤ p.1} ↦ g q.1), ← hs.tsum_prod]
      exact tsum_congr fun p ↦
        ite_eq_left_iff.mpr fun h ↦ (h (Nat.le_add_right p.1 p.2)).elim
    exact hind.trans he
  exact h1.trans h2

/-- Uniform lower bound `‖(‖a‖; ‖q‖)_∞‖ ≤ ‖(a; q)_n‖` for `‖a‖ < 1` and `‖q‖ < 1`. -/
theorem norm_qPochhammerInf_le_norm_qPochhammer {a q : ℂ} (ha : ‖a‖ < 1) (hq : ‖q‖ < 1)
    (n : ℕ) :
    ‖TauCeti.qPochhammerInf (‖a‖) (‖q‖)‖ ≤ ‖TauCeti.qPochhammer a q n‖ := by
  have hq' : ‖‖q‖‖ < 1 := by simpa using hq
  have hpos : ∀ m : ℕ, 0 < TauCeti.qPochhammer (‖a‖) (‖q‖) m := fun m ↦
    TauCeti.qPochhammer_pos ha (norm_nonneg q) hq.le m
  have hant : Antitone (TauCeti.qPochhammer (‖a‖) (‖q‖)) := by
    refine antitone_nat_of_succ_le fun m ↦ ?_
    rw [TauCeti.qPochhammer_succ]
    have hle1 : 1 - ‖a‖ * ‖q‖ ^ m ≤ 1 := by
      have : 0 ≤ ‖a‖ * ‖q‖ ^ m := by positivity
      linarith
    nlinarith [hpos m]
  have hle_norm : ∀ m : ℕ, TauCeti.qPochhammer (‖a‖) (‖q‖) m ≤ ‖TauCeti.qPochhammer a q m‖ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, norm_mul]
      have h1 : 1 - ‖a‖ * ‖q‖ ^ m ≤ ‖1 - a * q ^ m‖ := by
        simpa [norm_mul, norm_pow] using norm_sub_norm_le (1 : ℂ) (a * q ^ m)
      have h0 : 0 ≤ 1 - ‖a‖ * ‖q‖ ^ m := by
        have hmul : ‖a‖ * ‖q‖ ^ m ≤ 1 * 1 :=
          mul_le_mul ha.le (pow_le_one₀ (norm_nonneg q) hq.le) (by positivity) zero_le_one
        linarith
      exact mul_le_mul ih h1 h0 (norm_nonneg _)
  have hinf_le : TauCeti.qPochhammerInf (‖a‖) (‖q‖) ≤ TauCeti.qPochhammer (‖a‖) (‖q‖) n :=
    le_of_tendsto (TauCeti.tendsto_qPochhammer hq' (‖a‖))
      (Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ hant hm⟩)
  have hinf_nn : 0 ≤ TauCeti.qPochhammerInf (‖a‖) (‖q‖) :=
    ge_of_tendsto' (TauCeti.tendsto_qPochhammer hq' (‖a‖)) fun m ↦ (hpos m).le
  rw [Real.norm_of_nonneg hinf_nn]
  exact hinf_le.trans (hle_norm n)

end AnalyticHelpers

/-! ### Bailey-Pair Partial-Fraction Expansion for $f(q)$ -/

section BaileyF

private lemma sum_Ico_one_sub (g : ℕ → ℂ) (n : ℕ) :
    (∑ r ∈ Finset.Ico 1 (n + 1), (g (r + 1) - g r)) = g (n + 1) - g 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Ico_succ_top (by omega), ih]
    ring

private noncomputable def baileyAlphaF (z : ℂ) (r : ℕ) : ℂ :=
  if r = 0 then 1 else 4 * (-1 : ℂ) ^ r * z ^ (r * (r + 1) / 2) / (1 + z ^ r)

private lemma bailey_f_finite {z : ℂ} (hz : ‖z‖ < 1 / 32) (n : ℕ) :
    (∑ r ∈ Finset.range (n + 1), baileyAlphaF z r /
      (TauCeti.qPochhammer z z (n - r) * TauCeti.qPochhammer z z (n + r))) =
    1 / TauCeti.qPochhammer (-z) z n ^ 2 := by
  have hz1 : ‖z‖ < 1 := lt_trans hz (by norm_num)
  have hsub_ne : ∀ m : ℕ, 1 ≤ m → 1 - z ^ m ≠ 0 := fun m hm h ↦ by
    have h1 : ‖z ^ m‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
    rw [norm_pow] at h1
    have hlt : ‖z‖ ^ m < 1 := pow_lt_one₀ (norm_nonneg z) hz1 (by omega)
    linarith
  have hadd_ne : ∀ m : ℕ, 1 ≤ m → 1 + z ^ m ≠ 0 := fun m hm h ↦ by
    have h1 : ‖z ^ m‖ = 1 := by
      rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one]
    rw [norm_pow] at h1
    have hlt : ‖z‖ ^ m < 1 := pow_lt_one₀ (norm_nonneg z) hz1 (by omega)
    linarith
  have hqp_ne : ∀ m : ℕ, TauCeti.qPochhammer z z m ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hz1
  have hqneg_ne : ∀ m : ℕ, TauCeti.qPochhammer (-z) z m ≠ 0 := fun m ↦
    TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ by
      rw [neg_mul, ← pow_succ']
      exact fun h ↦ hadd_ne (k + 1) (by omega) (by linear_combination -h)
  induction n with
  | zero => simp [baileyAlphaF]
  | succ n ih =>
    have h1n : 1 + z ^ (n + 1) ≠ 0 := hadd_ne (n + 1) (by omega)
    have h1n_sub : 1 - z ^ (n + 1) ≠ 0 := hsub_ne (n + 1) (by omega)
    have hstep_rhs : 1 / TauCeti.qPochhammer (-z) z (n + 1) ^ 2 =
        (1 + z ^ (n + 1))⁻¹ ^ 2 * (1 / TauCeti.qPochhammer (-z) z n ^ 2) := by
      rw [TauCeti.qPochhammer_succ, neg_mul, ← pow_succ', sub_neg_eq_add]
      field_simp [hqneg_ne n, h1n]
    rw [hstep_rhs, ← ih]
    refine mul_left_cancel₀ (pow_ne_zero 2 h1n) ?_
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ h1n, one_pow, one_mul, Finset.mul_sum]
    set U : ℕ → ℂ := fun r ↦
      4 * (-1 : ℂ) ^ (r - 1) * z ^ (n + 1 + r * (r - 1) / 2) /
        ((1 - z ^ (n + 1)) * TauCeti.qPochhammer z z (n + 1 - r) *
          TauCeti.qPochhammer z z (n + r))
    have hU_step : ∀ r ∈ Finset.Ico 1 (n + 1),
        (1 + z ^ (n + 1)) ^ 2 * (baileyAlphaF z r /
          (TauCeti.qPochhammer z z (n + 1 - r) * TauCeti.qPochhammer z z (n + 1 + r))) -
        baileyAlphaF z r /
          (TauCeti.qPochhammer z z (n - r) * TauCeti.qPochhammer z z (n + r)) =
        U (r + 1) - U r := by
      intro r hr
      rcases Finset.mem_Ico.mp hr with ⟨hr1, hrn⟩
      have hr0 : r ≠ 0 := by omega
      have hr1_ne : 1 + z ^ r ≠ 0 := hadd_ne r hr1
      have hqp1 : TauCeti.qPochhammer z z (n + 1 - r) =
          TauCeti.qPochhammer z z (n - r) * (1 - z ^ (n + 1 - r)) := by
        have hsub : n + 1 - r = (n - r) + 1 := by omega
        rw [hsub, TauCeti.qPochhammer_succ, ← pow_succ']
      have hqp2 : TauCeti.qPochhammer z z (n + 1 + r) =
          TauCeti.qPochhammer z z (n + r) * (1 - z ^ (n + 1 + r)) := by
        have hadd : n + 1 + r = (n + r) + 1 := by omega
        rw [hadd, TauCeti.qPochhammer_succ, ← pow_succ']
      have hqp4 : TauCeti.qPochhammer z z (n + r + 1) =
          TauCeti.qPochhammer z z (n + r) * (1 - z ^ (n + r + 1)) := by
        rw [TauCeti.qPochhammer_succ, ← pow_succ']
      have hexp1 : r * (r + 1) / 2 + (n + 1 - r) = n + 1 + r * (r - 1) / 2 := by
        cases r with
        | zero => omega
        | succ m =>
          have h1 : (m + 1) * (m + 2) / 2 = m * (m + 1) / 2 + (m + 1) := by
            rw [show (m + 1) * (m + 2) = m * (m + 1) + (m + 1) * 2 by ring,
              Nat.add_mul_div_right _ _ (by norm_num)]
          simp only [Nat.add_sub_cancel, show m + 1 + 1 = m + 2 by omega,
            show (m + 1) * m = m * (m + 1) by ring]
          omega
      have hexp2 : (n + 1 + (r + 1) * r / 2) = (n + 1 + r * (r - 1) / 2) + r := by
        cases r with
        | zero => omega
        | succ m =>
          have h1 : (m + 2) * (m + 1) / 2 = (m + 1) * m / 2 + (m + 1) := by
            rw [show (m + 2) * (m + 1) = (m + 1) * m + (m + 1) * 2 by ring,
              Nat.add_mul_div_right _ _ (by norm_num)]
          simp only [Nat.add_sub_cancel, show m + 1 + 1 = m + 2 by omega]
          omega
      have hsub_r : n + 1 - (r + 1) = n - r := by omega
      have hsub_r1 : r + 1 - 1 = r := Nat.add_sub_cancel r 1
      have hpow_split : z ^ (n + 1) = z ^ (n + 1 - r) * z ^ r := by
        rw [← pow_add]; congr 1; omega
      have hpow_split2 : z ^ (n + 1 + r) = z ^ (n + 1 - r) * z ^ r * z ^ r := by
        rw [show n + 1 + r = (n + 1 - r) + r + r by omega, pow_add, pow_add]
      have hpow_split3 : z ^ (n + r + 1) = z ^ (n + 1 - r) * z ^ r * z ^ r := by
        rw [show n + r + 1 = (n + 1 - r) + r + r by omega, pow_add, pow_add]
      dsimp only [baileyAlphaF, U]
      rw [ite_eq_right_iff.mpr fun h ↦ (hr0 h).elim, hsub_r, hsub_r1, hqp1, hqp2,
        show n + (r + 1) = n + r + 1 by omega, hqp4]
      have hpow_r : (-1 : ℂ) ^ r = (-1 : ℂ) ^ (r - 1) * (-1) := by
        cases r with
        | zero => omega
        | succ m => simp [pow_succ]
      rw [hexp2, pow_add z (n + 1 + r * (r - 1) / 2) r, ← hexp1,
        pow_add z (r * (r + 1) / 2) (n + 1 - r), hpow_r, hpow_split, hpow_split2, hpow_split3]
      have hne_a : 1 - z ^ (n + 1 - r) ≠ 0 := hsub_ne _ (by omega)
      have hne_b : 1 - z ^ (n + 1 - r) * z ^ r * z ^ r ≠ 0 := by
        rw [← hpow_split3]; exact hsub_ne _ (by omega)
      have hne_c : 1 - z ^ (n + 1 - r) * z ^ r ≠ 0 := by rw [← hpow_split]; exact h1n_sub
      generalize z ^ (n + 1 - r) = x at hne_a hne_b hne_c ⊢
      generalize z ^ r = y at hr1_ne hne_b hne_c ⊢
      generalize z ^ (n + 1 + r * (r - 1) / 2) = w
      have hne_b' : 1 - x * y ^ 2 ≠ 0 := by simpa [sq, mul_assoc] using hne_b
      field_simp [hr1_ne, hne_c, hqp_ne (n - r), hqp_ne (n + r), hne_a, hne_b]
      refine mul_right_cancel₀ hne_b' ?_
      ring
    have hU_sum : ∑ r ∈ Finset.Ico 1 (n + 1),
        ((1 + z ^ (n + 1)) ^ 2 * (baileyAlphaF z r /
          (TauCeti.qPochhammer z z (n + 1 - r) * TauCeti.qPochhammer z z (n + 1 + r))) -
        baileyAlphaF z r /
          (TauCeti.qPochhammer z z (n - r) * TauCeti.qPochhammer z z (n + r))) =
        U (n + 1) - U 1 := by
      rw [Finset.sum_congr rfl hU_step]
      exact sum_Ico_one_sub U n
    rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ']
    have hIco : ∀ g : ℕ → ℂ,
        (∑ k ∈ Finset.range n, g (k + 1)) = ∑ r ∈ Finset.Ico 1 (n + 1), g r := by
      intro g
      rw [Finset.sum_Ico_eq_sum_range]
      simp [add_comm]
    rw [hIco fun r ↦ (1 + z ^ (n + 1)) ^ 2 * (baileyAlphaF z r /
          (TauCeti.qPochhammer z z (n + 1 - r) * TauCeti.qPochhammer z z (n + 1 + r))),
      hIco fun r ↦ baileyAlphaF z r /
        (TauCeti.qPochhammer z z (n - r) * TauCeti.qPochhammer z z (n + r))]
    have h0 : (1 + z ^ (n + 1)) ^ 2 * (baileyAlphaF z 0 /
        (TauCeti.qPochhammer z z (n + 1 - 0) * TauCeti.qPochhammer z z (n + 1 + 0))) -
        baileyAlphaF z 0 /
          (TauCeti.qPochhammer z z (n - 0) * TauCeti.qPochhammer z z (n + 0)) = U 1 := by
      dsimp only [baileyAlphaF, U]
      simp only [↓reduceIte, Nat.sub_zero, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
        add_zero, mul_one]
      have hqp_n1 : TauCeti.qPochhammer z z (n + 1) =
          TauCeti.qPochhammer z z n * (1 - z ^ (n + 1)) := by
        rw [TauCeti.qPochhammer_succ, ← pow_succ']
      rw [hqp_n1]
      field_simp [h1n_sub, hqp_ne n]
      ring
    have hn1 : (1 + z ^ (n + 1)) ^ 2 * (baileyAlphaF z (n + 1) /
        (TauCeti.qPochhammer z z (n + 1 - (n + 1)) * TauCeti.qPochhammer z z (n + 1 + (n + 1)))) +
        U (n + 1) = 0 := by
      dsimp only [baileyAlphaF, U]
      rw [ite_eq_right_iff.mpr fun h ↦ (Nat.succ_ne_zero n h).elim]
      simp only [Nat.sub_self, TauCeti.qPochhammer_zero, one_mul, Nat.add_sub_cancel]
      have hexp_n : (n + 1) * (n + 1 + 1) / 2 = n + 1 + (n + 1) * n / 2 := by
        rw [show (n + 1) * (n + 1 + 1) = (n + 1) * n + (n + 1) * 2 by ring,
          Nat.add_mul_div_right _ _ (by norm_num)]
        omega
      have hqp_2n2 : TauCeti.qPochhammer z z (n + 1 + (n + 1)) =
          TauCeti.qPochhammer z z (n + (n + 1)) * (1 - z ^ (2 * (n + 1))) := by
        have heq : n + 1 + (n + 1) = (n + (n + 1)) + 1 := by omega
        rw [heq, TauCeti.qPochhammer_succ, ← pow_succ']
        congr 3; omega
      have hdiff_sq : 1 - z ^ (2 * (n + 1)) = (1 - z ^ (n + 1)) * (1 + z ^ (n + 1)) := by
        rw [pow_mul]; ring
      have hpow_n : (-1 : ℂ) ^ (n + 1) = (-1 : ℂ) ^ n * (-1) := by rw [pow_succ]
      rw [hexp_n, hqp_2n2, hdiff_sq, hpow_n]
      field_simp [h1n, h1n_sub, hqp_ne (n + (n + 1))]
      ring
    have hsplit_sum :
        (∑ r ∈ Finset.Ico 1 (n + 1), (1 + z ^ (n + 1)) ^ 2 * (baileyAlphaF z r /
          (TauCeti.qPochhammer z z (n + 1 - r) * TauCeti.qPochhammer z z (n + 1 + r)))) =
        (∑ r ∈ Finset.Ico 1 (n + 1), baileyAlphaF z r /
          (TauCeti.qPochhammer z z (n - r) * TauCeti.qPochhammer z z (n + r))) +
        (U (n + 1) - U 1) := by
      rw [← hU_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hsplit_sum]
    linear_combination h0 + hn1

/-- Watson's partial-fraction expansion for `(z; z)_∞ * f(z)` on `‖z‖ < 1 / 32`:
`(z; z)_∞ f(z) = 1 + 4 ∑_{r ≥ 0} (-1)^{r+1} z^{(r+1)(3(r+1)+1)/2} / (1 + z^{r+1})`. -/
theorem qPochhammerInf_mul_evalAt_mockThetaF {z : ℂ} (hz : ‖z‖ < 1 / 32) :
    TauCeti.qPochhammerInf z z * (mockThetaF ℂ).evalAt z =
      1 + 4 * ∑' r : ℕ, (-1 : ℂ) ^ (r + 1) * z ^ ((r + 1) * (3 * (r + 1) + 1) / 2) /
        (1 + z ^ (r + 1)) := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [evalAt_mockThetaF hz]
    simp only [TauCeti.qPochhammerInf_zero_right]
    have h0 : (∑' n : ℕ, (0 : ℂ) ^ (n ^ 2) / TauCeti.qPochhammer (-0) 0 n ^ 2) = 1 := by
      rw [tsum_eq_single (0 : ℕ)]
      · simp
      · intro n hn
        have hexp : n ^ 2 ≠ 0 := pow_ne_zero 2 hn
        simp [zero_pow hexp]
    rw [h0]
    symm
    have h1 : (∑' r : ℕ, (-1 : ℂ) ^ (r + 1) * (0 : ℂ) ^ ((r + 1) * (3 * (r + 1) + 1) / 2) /
        (1 + (0 : ℂ) ^ (r + 1))) = 0 := by
      rw [tsum_congr fun r ↦ ?_, tsum_zero]
      have hexp : (r + 1) * (3 * (r + 1) + 1) / 2 ≠ 0 := by
        have : 2 ≤ (r + 1) * (3 * (r + 1) + 1) := by nlinarith
        omega
      simp [zero_pow hexp]
    rw [h1]
    norm_num
  have hz1 : ‖z‖ < 1 := lt_trans hz (by norm_num)
  have hz1' : ‖‖z‖‖ < 1 := by simpa using hz1
  have hqp_ne : ∀ m : ℕ, TauCeti.qPochhammer z z m ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hz1
  have hcz := norm_qPochhammerInf_le_norm_qPochhammer hz1 hz1
  have hpz : 0 < ‖TauCeti.qPochhammerInf (‖z‖) (‖z‖)‖ :=
    norm_pos_iff.mpr (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hz1' hz1')
  have h1z_pos : 0 < 1 - ‖z‖ := by linarith
  have hadd_ge : ∀ m : ℕ, 1 ≤ m → 1 - ‖z‖ ≤ ‖1 + z ^ m‖ := fun m hm ↦ by
    have h1 := norm_sub_norm_le (1 : ℂ) (-z ^ m)
    rw [norm_one, norm_neg, norm_pow, sub_neg_eq_add] at h1
    have hpow : ‖z‖ ^ m ≤ ‖z‖ := by simpa using pow_le_pow_of_le_one (norm_nonneg z) hz1.le hm
    linarith
  have halpha_bdd : ∀ r : ℕ, ‖baileyAlphaF z r‖ ≤ 4 / (1 - ‖z‖) := fun r ↦ by
    dsimp [baileyAlphaF]
    split_ifs with hr
    · rw [norm_one]
      have : 1 - ‖z‖ ≤ 1 := by linarith [norm_nonneg z]
      rw [le_div_iff₀ h1z_pos]; linarith
    · rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, norm_neg, norm_one,
        one_pow, mul_one, norm_pow]
      have h1 : ‖z‖ ^ (r * (r + 1) / 2) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz1.le
      exact div_le_div₀ (by positivity) (by linarith) h1z_pos (hadd_ge r (by omega))
  let C : ℝ := (4 / (1 - ‖z‖)) /
    (‖TauCeti.qPochhammerInf (‖z‖) (‖z‖)‖ * ‖TauCeti.qPochhammerInf (‖z‖) (‖z‖)‖)
  have hs : Summable fun p : ℕ × ℕ ↦
      z ^ ((p.1 + p.2) ^ 2) * (baileyAlphaF z p.1 /
        (TauCeti.qPochhammer z z (p.1 + p.2 - p.1) *
          TauCeti.qPochhammer z z (p.1 + p.2 + p.1))) := by
    refine Summable.of_norm_bounded
      (summable_prod_mul_pow (C := C) (by positivity) (norm_nonneg z) hz1)
      fun ⟨r, m⟩ ↦ ?_
    rw [Nat.add_sub_cancel_left, norm_mul, norm_div, norm_mul, norm_pow]
    have h1 : ‖z‖ ^ ((r + m) ^ 2) ≤ ‖z‖ ^ (r + m) :=
      pow_le_pow_of_le_one (norm_nonneg z) hz1.le (by nlinarith)
    calc ‖z‖ ^ ((r + m) ^ 2) * (‖baileyAlphaF z r‖ /
            (‖TauCeti.qPochhammer z z m‖ * ‖TauCeti.qPochhammer z z (r + m + r)‖))
        ≤ ‖z‖ ^ (r + m) * ((4 / (1 - ‖z‖)) /
            (‖TauCeti.qPochhammerInf (‖z‖) (‖z‖)‖ * ‖TauCeti.qPochhammerInf (‖z‖) (‖z‖)‖)) := by
          refine mul_le_mul h1 (div_le_div₀ (by positivity) (halpha_bdd r) (mul_pos hpz hpz)
            (mul_le_mul (hcz m) (hcz (r + m + r)) hpz.le (norm_nonneg _)))
            (by positivity) (by positivity)
      _ = C * ‖z‖ ^ (r + m) := by dsimp [C]; ring
  rw [evalAt_mockThetaF hz]
  have hrew : (∑' n : ℕ, z ^ (n ^ 2) / TauCeti.qPochhammer (-z) z n ^ 2) =
      ∑' r : ℕ, baileyAlphaF z r * ∑' m : ℕ, z ^ ((r + m) ^ 2) /
        (TauCeti.qPochhammer z z m * TauCeti.qPochhammer z z (2 * r + m)) := by
    have h1 : (∑' n : ℕ, z ^ (n ^ 2) / TauCeti.qPochhammer (-z) z n ^ 2) =
        ∑' n : ℕ, ∑ r ∈ Finset.range (n + 1),
          z ^ (n ^ 2) * (baileyAlphaF z r /
            (TauCeti.qPochhammer z z (n - r) * TauCeti.qPochhammer z z (n + r))) := by
      refine tsum_congr fun n ↦ ?_
      rw [← Finset.mul_sum, bailey_f_finite hz n, div_eq_mul_inv, one_div]
    rw [h1, tsum_sum_range_succ_eq hs]
    refine tsum_congr fun r ↦ ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [Nat.add_sub_cancel_left]
    have hidx : r + m + r = 2 * r + m := by omega
    rw [hidx]; ring
  have hinner : ∀ r : ℕ, (∑' m : ℕ, z ^ ((r + m) ^ 2) /
      (TauCeti.qPochhammer z z m * TauCeti.qPochhammer z z (2 * r + m))) =
      z ^ (r ^ 2) / TauCeti.qPochhammerInf z z := by
    intro r
    have hzr_ne : TauCeti.qPochhammerInf (z ^ (2 * r + 1)) z ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hz1
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz1 (by omega))
    have hdur := QCalculus.tsum_durfee (q := z) (z := z ^ (2 * r + 1)) hz1 hzr_ne
    have hsplit_inf : TauCeti.qPochhammerInf z z =
        TauCeti.qPochhammer z z (2 * r) * TauCeti.qPochhammerInf (z ^ (2 * r + 1)) z := by
      simpa [← pow_succ'] using TauCeti.qPochhammerInf_eq_qPochhammer_mul hz1 z (2 * r)
    have hterm : (∑' m : ℕ, z ^ ((r + m) ^ 2) /
        (TauCeti.qPochhammer z z m * TauCeti.qPochhammer z z (2 * r + m))) =
        (z ^ (r ^ 2) / TauCeti.qPochhammer z z (2 * r)) *
          ∑' m : ℕ, z ^ (m * (m - 1)) * (z ^ (2 * r + 1)) ^ m /
            (TauCeti.qPochhammer z z m * TauCeti.qPochhammer (z ^ (2 * r + 1)) z m) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      have hqp_split : TauCeti.qPochhammer z z (2 * r + m) =
          TauCeti.qPochhammer z z (2 * r) * TauCeti.qPochhammer (z ^ (2 * r + 1)) z m := by
        simpa [← pow_succ'] using TauCeti.qPochhammer_add z z (2 * r) m
      have hexp : (r + m) ^ 2 = r ^ 2 + (m * (m - 1) + (2 * r + 1) * m) := by
        cases m with
        | zero => simp
        | succ k => simp only [Nat.add_sub_cancel]; nlinarith
      rw [hqp_split, hexp, pow_add, pow_add, ← pow_mul]
      field_simp [hqp_ne m, hqp_ne (2 * r),
        show TauCeti.qPochhammer (z ^ (2 * r + 1)) z m ≠ 0 from
          TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ by
            rw [← pow_add]
            have h1 : ‖z ^ (2 * r + 1 + k)‖ < 1 := by
              rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz1 (by omega)
            intro h; rw [h, norm_one] at h1; linarith]
    rw [hterm, hdur, hsplit_inf]
    field_simp [hqp_ne (2 * r), hzr_ne]
  rw [hrew]
  have hsum_alpha : Summable fun r : ℕ ↦
      baileyAlphaF z r * (z ^ (r ^ 2) / TauCeti.qPochhammerInf z z) := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg z) hz1).mul_left
      ((4 / (1 - ‖z‖)) / ‖TauCeti.qPochhammerInf z z‖)) fun r ↦ ?_
    rw [norm_mul, norm_div, norm_pow]
    have h1 : ‖z‖ ^ (r ^ 2) ≤ ‖z‖ ^ r :=
      pow_le_pow_of_le_one (norm_nonneg z) hz1.le (by nlinarith)
    have hinf_pos : 0 < ‖TauCeti.qPochhammerInf z z‖ :=
      norm_pos_iff.mpr (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hz1 hz1)
    calc ‖baileyAlphaF z r‖ * (‖z‖ ^ (r ^ 2) / ‖TauCeti.qPochhammerInf z z‖)
        ≤ (4 / (1 - ‖z‖)) * (‖z‖ ^ r / ‖TauCeti.qPochhammerInf z z‖) :=
          mul_le_mul (halpha_bdd r) (div_le_div_of_nonneg_right h1 hinf_pos.le)
            (by positivity) (by positivity)
      _ = (4 / (1 - ‖z‖)) / ‖TauCeti.qPochhammerInf z z‖ * ‖z‖ ^ r := by ring
  rw [tsum_congr fun r ↦ by rw [hinner r], hsum_alpha.tsum_eq_zero_add]
  have hinf_ne : TauCeti.qPochhammerInf z z ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hz1 hz1
  dsimp only [baileyAlphaF]
  simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, pow_zero, one_mul]
  rw [mul_add, mul_one_div_cancel hinf_ne]
  congr 1
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun r ↦ ?_
  have hexp : (r + 1) * (r + 1 + 1) / 2 + (r + 1) ^ 2 = (r + 1) * (3 * (r + 1) + 1) / 2 := by
    rw [show (r + 1) * (3 * (r + 1) + 1) = (r + 1) * (r + 1 + 1) + (r + 1) ^ 2 * 2 by ring,
      Nat.add_mul_div_right _ _ (by norm_num)]
  have h1r : 1 + z ^ (r + 1) ≠ 0 := fun h ↦ by
    have h1 : ‖z ^ (r + 1)‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one]
    rw [norm_pow] at h1
    have hlt : ‖z‖ ^ (r + 1) < 1 := pow_lt_one₀ (norm_nonneg z) hz1 (by omega)
    linarith
  field_simp [hinf_ne, h1r]
  rw [← pow_add, hexp]

end BaileyF

/-! ### Bailey-Pair Partial-Fraction Expansion for $\omega(q)$ -/

section BaileyOmega

private noncomputable def baileyAlphaOmega (z : ℂ) (r : ℕ) : ℂ :=
  (-1 : ℂ) ^ r * z ^ (r ^ 2 + r) * (1 + z ^ (2 * r + 1)) / (1 - z ^ (2 * r + 1))

private lemma bailey_omega_finite {z : ℂ} (hz : ‖z‖ < 1 / 32) (n : ℕ) :
    (∑ r ∈ Finset.range (n + 1), baileyAlphaOmega z r /
      (TauCeti.qPochhammer (z ^ 2) (z ^ 2) (n - r) *
        TauCeti.qPochhammer (z ^ 2) (z ^ 2) (n + r + 1))) =
    1 / TauCeti.qPochhammer z (z ^ 2) (n + 1) ^ 2 := by
  have hz1 : ‖z‖ < 1 := lt_trans hz (by norm_num)
  have hz2 : ‖z ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg z]
  have hsub_ne : ∀ m : ℕ, 1 ≤ m → 1 - z ^ m ≠ 0 := fun m hm h ↦ by
    have h1 : ‖z ^ m‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
    rw [norm_pow] at h1
    have hlt : ‖z‖ ^ m < 1 := pow_lt_one₀ (norm_nonneg z) hz1 (by omega)
    linarith
  have hqp2_ne : ∀ m : ℕ, TauCeti.qPochhammer (z ^ 2) (z ^ 2) m ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hz2
  have hqz_ne : ∀ m : ℕ, TauCeti.qPochhammer z (z ^ 2) m ≠ 0 := fun m ↦
    TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ by
      rw [← pow_mul, ← pow_succ']
      exact fun h ↦ hsub_ne (2 * k + 1) (by omega) (sub_eq_zero.mpr h.symm)
  induction n with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self,
      TauCeti.qPochhammer_zero, one_mul, TauCeti.qPochhammer_one, baileyAlphaOmega, pow_zero,
      mul_zero, add_zero, pow_one, sq]
    have h1 : 1 - z ≠ 0 := by simpa using hsub_ne 1 le_rfl
    have h2 : 1 - z ^ 2 ≠ 0 := hsub_ne 2 (by omega)
    have hsq : 1 - z ^ 2 = (1 - z) * (1 + z) := by ring
    rw [← sq, hsq]
    field_simp [h1, show 1 + z ≠ 0 by intro h; apply h2; linear_combination (1 - z) * h]
  | succ n ih =>
    have h2n3 : 1 - z ^ (2 * n + 3) ≠ 0 := hsub_ne (2 * n + 3) (by omega)
    have h2n2 : 1 - z ^ (2 * n + 2) ≠ 0 := hsub_ne (2 * n + 2) (by omega)
    have hstep_rhs : 1 / TauCeti.qPochhammer z (z ^ 2) (n + 2) ^ 2 =
        (1 - z ^ (2 * n + 3))⁻¹ ^ 2 * (1 / TauCeti.qPochhammer z (z ^ 2) (n + 1) ^ 2) := by
      rw [TauCeti.qPochhammer_succ, ← pow_mul, ← pow_succ']
      have hexp : 2 * (n + 1) + 1 = 2 * n + 3 := by omega
      rw [hexp]
      field_simp [hqz_ne (n + 1), h2n3]
    rw [hstep_rhs, ← ih]
    refine mul_left_cancel₀ (pow_ne_zero 2 h2n3) ?_
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ h2n3, one_pow, one_mul, Finset.mul_sum]
    set V : ℕ → ℂ := fun r ↦
      (-1 : ℂ) ^ (r - 1) * z ^ (2 * n + 2 + r ^ 2 - r) * (1 - z ^ (2 * r)) /
        ((1 - z ^ (2 * n + 2)) * TauCeti.qPochhammer (z ^ 2) (z ^ 2) (n + 1 - r) *
          TauCeti.qPochhammer (z ^ 2) (z ^ 2) (n + 1 + r))
    have hV_step : ∀ r ∈ Finset.range (n + 1),
        (1 - z ^ (2 * n + 3)) ^ 2 * (baileyAlphaOmega z r /
          (TauCeti.qPochhammer (z ^ 2) (z ^ 2) (n + 1 - r) *
            TauCeti.qPochhammer (z ^ 2) (z ^ 2) (n + r + 2))) -
        baileyAlphaOmega z r /
          (TauCeti.qPochhammer (z ^ 2) (z ^ 2) (n - r) *
            TauCeti.qPochhammer (z ^ 2) (z ^ 2) (n + r + 1)) =
        V (r + 1) - V r := by
      intro r hr
      have hrn : r ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
      have hr21 : 1 - z ^ (2 * r + 1) ≠ 0 := hsub_ne (2 * r + 1) (by omega)
      have hqp1 : TauCeti.qPochhammer (z ^ 2) (z ^ 2) (n + 1 - r) =
          TauCeti.qPochhammer (z ^ 2) (z ^ 2) (n - r) * (1 - z ^ (2 * (n + 1 - r))) := by
        have hsub : n + 1 - r = (n - r) + 1 := by omega
        rw [hsub, TauCeti.qPochhammer_succ, ← pow_mul, ← pow_add]
        congr 3; omega
      have hqp2 : TauCeti.qPochhammer (z ^ 2) (z ^ 2) (n + r + 2) =
          TauCeti.qPochhammer (z ^ 2) (z ^ 2) (n + r + 1) * (1 - z ^ (2 * (n + r + 2))) := by
        rw [TauCeti.qPochhammer_succ, ← pow_mul, ← pow_add]
        congr 3; omega
      have hqp3 : TauCeti.qPochhammer (z ^ 2) (z ^ 2) (n + 1 + (r + 1)) =
          TauCeti.qPochhammer (z ^ 2) (z ^ 2) (n + r + 1) * (1 - z ^ (2 * (n + r + 2))) := by
        have heq : n + 1 + (r + 1) = (n + r + 1) + 1 := by omega
        rw [heq]; exact hqp2
      have hsub_r : n + 1 - (r + 1) = n - r := by omega
      have hsub_r1 : r + 1 - 1 = r := Nat.add_sub_cancel r 1
      have hV0 : V r = if r = 0 then 0 else
          (-1 : ℂ) ^ (r - 1) * z ^ (2 * n + 2 + r ^ 2 - r) * (1 - z ^ (2 * r)) /
            ((1 - z ^ (2 * n + 2)) * TauCeti.qPochhammer (z ^ 2) (z ^ 2) (n + 1 - r) *
              TauCeti.qPochhammer (z ^ 2) (z ^ 2) (n + 1 + r)) := by
        split_ifs with h0
        · subst h0; simp [V]
        · rfl
      rw [hV0]
      dsimp only [baileyAlphaOmega, V]
      rw [hsub_r, hsub_r1, hqp1, hqp2, hqp3, show n + 1 + r = n + r + 1 by omega]
      split_ifs with h0
      · subst h0
        simp only [pow_zero, mul_zero, add_zero, one_mul, Nat.sub_zero, zero_add, pow_one]
        have h1 : 1 - z ≠ 0 := by simpa using hsub_ne 1 le_rfl
        have h2 : 1 - z ^ 2 ≠ 0 := hsub_ne 2 (by omega)
        have h2n4 : 1 - z ^ (2 * (n + 2)) ≠ 0 := hsub_ne _ (by omega)
        have h2n1 : 2 * (n + 1) = 2 * n + 2 := by omega
        have hsq : 1 - z ^ 2 = (1 - z) * (1 + z) := by ring
        rw [h2n1, hsq]
        field_simp [h1, show 1 + z ≠ 0 by intro h; apply h2; linear_combination (1 - z) * h,
          h2n2, h2n4, hqp2_ne n, hqp2_ne (n + 1)]
        have hp1 : z ^ (2 * (n + 2)) = z ^ (2 * n + 2) * z ^ 2 := by rw [← pow_add]; rfl
        have hp2 : z ^ (2 * n + 3) = z ^ (2 * n + 2) * z := by rw [pow_succ]
        have hexp0 : 2 * n + 2 + 1 ^ 2 - 1 = 2 * n + 2 := by omega
        rw [hp1, hp2, hexp0]
        ring
      · have hpow_r : (-1 : ℂ) ^ r = (-1 : ℂ) ^ (r - 1) * (-1) := by
          cases r with
          | zero => omega
          | succ m => simp [pow_succ]
        have hexp_a : 2 * n + 2 + (r + 1) ^ 2 - (r + 1) = (2 * n + 2 + r ^ 2 - r) + 2 * r := by
          zify [show r ≤ 2 * n + 2 + r ^ 2 by nlinarith,
            show r + 1 ≤ 2 * n + 2 + (r + 1) ^ 2 by nlinarith]
          ring
        have hexp_b : r ^ 2 + r + 2 * (n + 1 - r) = (2 * n + 2 + r ^ 2 - r) := by
          zify [show r ≤ n + 1 by omega, show r ≤ 2 * n + 2 + r ^ 2 by nlinarith]
          ring
        have hsub' : n + 1 - r = n - r + 1 := by omega
        rw [hexp_a, pow_add z (2 * n + 2 + r ^ 2 - r) (2 * r), ← hexp_b,
          pow_add z (r ^ 2 + r) (2 * (n + 1 - r)), hpow_r]
        have hne_a : 1 - z ^ (2 * (n + 1 - r)) ≠ 0 := hsub_ne _ (by omega)
        have hne_b : 1 - z ^ (2 * (n + r + 2)) ≠ 0 := hsub_ne _ (by omega)
        field_simp [hr21, h2n2, hqp2_ne (n - r), hqp2_ne (n + r + 1), hne_a, hne_b]
        rw [hsub']
        have hp1 : z ^ (2 * (n - r + 1)) * z ^ (2 * r) = z ^ (2 * n + 2) := by
          rw [← pow_add]; congr 1; omega
        have hp2 : z ^ (2 * n + 3) = z ^ (2 * n + 2) * z := by rw [pow_succ]
        have hp3 : z ^ (2 * (n + r + 2)) = z ^ (2 * n + 2) * z ^ (2 * r) * z ^ 2 := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        have hp4 : z ^ (2 * r + 1) = z ^ (2 * r) * z := by rw [pow_succ]
        have hp5 : z ^ (2 * (r + 1)) = z ^ (2 * r) * z ^ 2 := by rw [← pow_add]; rfl
        rw [hp2, hp3, hp4, hp5, ← hp1]
        ring
    have hV_sum : ∑ r ∈ Finset.range (n + 1),
        ((1 - z ^ (2 * n + 3)) ^ 2 * (baileyAlphaOmega z r /
          (TauCeti.qPochhammer (z ^ 2) (z ^ 2) (n + 1 - r) *
            TauCeti.qPochhammer (z ^ 2) (z ^ 2) (n + r + 2))) -
        baileyAlphaOmega z r /
          (TauCeti.qPochhammer (z ^ 2) (z ^ 2) (n - r) *
            TauCeti.qPochhammer (z ^ 2) (z ^ 2) (n + r + 1))) =
        V (n + 1) := by
      rw [Finset.sum_congr rfl hV_step, Finset.sum_range_sub]
      simp [V]
    conv_lhs => rw [Finset.sum_range_succ]
    simp only [show ∀ r : ℕ, n + 1 + r + 1 = n + r + 2 by intro r; omega]
    have hn1 : (1 - z ^ (2 * n + 3)) ^ 2 * (baileyAlphaOmega z (n + 1) /
        (TauCeti.qPochhammer (z ^ 2) (z ^ 2) (n + 1 - (n + 1)) *
          TauCeti.qPochhammer (z ^ 2) (z ^ 2) (n + (n + 1) + 2))) +
        V (n + 1) = 0 := by
      dsimp only [baileyAlphaOmega, V]
      simp only [Nat.sub_self, TauCeti.qPochhammer_zero, one_mul, Nat.add_sub_cancel]
      have hexp : 2 * n + 2 + (n + 1) ^ 2 - (n + 1) = (n + 1) ^ 2 + (n + 1) := by
        zify [show n + 1 ≤ 2 * n + 2 + (n + 1) ^ 2 by nlinarith]; ring
      have hqp_last : TauCeti.qPochhammer (z ^ 2) (z ^ 2) (n + (n + 1) + 2) =
          TauCeti.qPochhammer (z ^ 2) (z ^ 2) (n + 1 + (n + 1)) * (1 - z ^ (2 * (2 * n + 3))) := by
        have heq : n + (n + 1) + 2 = (n + 1 + (n + 1)) + 1 := by omega
        rw [heq, TauCeti.qPochhammer_succ, ← pow_mul, ← pow_add]
        congr 3; omega
      have hdiff_sq : 1 - z ^ (2 * (2 * n + 3)) =
          (1 - z ^ (2 * n + 3)) * (1 + z ^ (2 * n + 3)) := by
        rw [pow_mul]; ring
      have h1p2n3 : 1 + z ^ (2 * n + 3) ≠ 0 := fun h ↦
        hsub_ne (2 * (2 * n + 3)) (by omega) (by rw [hdiff_sq, h, mul_zero])
      have hpow_n : (-1 : ℂ) ^ (n + 1) = (-1 : ℂ) ^ n * (-1) := by rw [pow_succ]
      have ha1 : 2 * (n + 1) + 1 = 2 * n + 3 := by omega
      have ha2 : 2 * (n + 1) = 2 * n + 2 := by omega
      rw [hexp, ha1, ha2, hqp_last, hdiff_sq, hpow_n]
      field_simp [h2n3, h1p2n3, h2n2, hqp2_ne (n + 1 + (n + 1))]
      ring
    have hsplit_sum :
        (∑ r ∈ Finset.range (n + 1), (1 - z ^ (2 * n + 3)) ^ 2 * (baileyAlphaOmega z r /
          (TauCeti.qPochhammer (z ^ 2) (z ^ 2) (n + 1 - r) *
            TauCeti.qPochhammer (z ^ 2) (z ^ 2) (n + r + 2)))) =
        (∑ r ∈ Finset.range (n + 1), baileyAlphaOmega z r /
          (TauCeti.qPochhammer (z ^ 2) (z ^ 2) (n - r) *
            TauCeti.qPochhammer (z ^ 2) (z ^ 2) (n + r + 1))) + V (n + 1) := by
      rw [← hV_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hsplit_sum]
    linear_combination hn1

/-- Watson's partial-fraction expansion for `(z^2; z^2)_∞ * ω(z)` on `‖z‖ < 1 / 32`:
`(z^2; z^2)_∞ ω(z) = ∑_{r ≥ 0} (-1)^r z^{3r^2 + 3r} (1 + z^{2r+1}) / (1 - z^{2r+1})`. -/
theorem qPochhammerInf_mul_evalAt_mockThetaOmega {z : ℂ} (hz : ‖z‖ < 1 / 32) :
    TauCeti.qPochhammerInf (z ^ 2) (z ^ 2) * (mockThetaOmega ℂ).evalAt z =
      ∑' r : ℕ, (-1 : ℂ) ^ r * z ^ (3 * r ^ 2 + 3 * r) * (1 + z ^ (2 * r + 1)) /
        (1 - z ^ (2 * r + 1)) := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [evalAt_mockThetaOmega hz]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      TauCeti.qPochhammerInf_zero_right, sub_zero, one_mul]
    have h0 : (∑' n : ℕ, (0 : ℂ) ^ (2 * n * (n + 1)) /
        TauCeti.qPochhammer 0 0 (n + 1) ^ 2) = 1 := by
      rw [tsum_eq_single (0 : ℕ)]
      · simp
      · intro n hn
        have : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
        have hexp : 2 * n * (n + 1) ≠ 0 := by nlinarith
        simp [zero_pow hexp]
    rw [h0]
    symm
    rw [tsum_eq_single (0 : ℕ)]
    · simp
    · intro r hr
      have : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr
      have hexp : 3 * r ^ 2 + 3 * r ≠ 0 := by nlinarith
      simp [zero_pow hexp]
  have hz1 : ‖z‖ < 1 := lt_trans hz (by norm_num)
  have hz2 : ‖z ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg z]
  have hz2' : ‖‖z ^ 2‖‖ < 1 := by simpa using hz2
  have hsub_ne : ∀ m : ℕ, 1 ≤ m → 1 - z ^ m ≠ 0 := fun m hm h ↦ by
    have h1 : ‖z ^ m‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
    rw [norm_pow] at h1
    have hlt : ‖z‖ ^ m < 1 := pow_lt_one₀ (norm_nonneg z) hz1 (by omega)
    linarith
  have hqp2_ne : ∀ m : ℕ, TauCeti.qPochhammer (z ^ 2) (z ^ 2) m ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hz2
  have hc2 := norm_qPochhammerInf_le_norm_qPochhammer hz2 hz2
  have hp2 : 0 < ‖TauCeti.qPochhammerInf (‖z ^ 2‖) (‖z ^ 2‖)‖ :=
    norm_pos_iff.mpr (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hz2' hz2')
  have h1z_pos : 0 < 1 - ‖z‖ := by linarith
  have hsub_ge : ∀ m : ℕ, 1 ≤ m → 1 - ‖z‖ ≤ ‖1 - z ^ m‖ := fun m hm ↦ by
    have h1 := norm_sub_norm_le (1 : ℂ) (z ^ m)
    rw [norm_one, norm_pow] at h1
    have hpow : ‖z‖ ^ m ≤ ‖z‖ := by simpa using pow_le_pow_of_le_one (norm_nonneg z) hz1.le hm
    linarith
  have halpha_bdd : ∀ r : ℕ, ‖baileyAlphaOmega z r‖ ≤ 2 / (1 - ‖z‖) := fun r ↦ by
    dsimp [baileyAlphaOmega]
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    have h1 : ‖z‖ ^ (r ^ 2 + r) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz1.le
    have h2 : ‖1 + z ^ (2 * r + 1)‖ ≤ 2 := by
      calc ‖1 + z ^ (2 * r + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ (2 * r + 1)‖ := norm_add_le _ _
        _ ≤ 1 + 1 := by
          rw [norm_one, norm_pow]
          linarith [pow_le_one₀ (norm_nonneg z) hz1.le (n := 2 * r + 1)]
        _ = 2 := by norm_num
    have hnum : ‖z‖ ^ (r ^ 2 + r) * ‖1 + z ^ (2 * r + 1)‖ ≤ 2 := by
      have := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      linarith
    exact div_le_div₀ (by positivity) hnum h1z_pos (hsub_ge (2 * r + 1) (by omega))
  let C : ℝ := (2 / (1 - ‖z‖)) /
    (‖TauCeti.qPochhammerInf (‖z ^ 2‖) (‖z ^ 2‖)‖ * ‖TauCeti.qPochhammerInf (‖z ^ 2‖) (‖z ^ 2‖)‖)
  have hs : Summable fun p : ℕ × ℕ ↦
      z ^ (2 * (p.1 + p.2) * (p.1 + p.2 + 1)) * (baileyAlphaOmega z p.1 /
        (TauCeti.qPochhammer (z ^ 2) (z ^ 2) (p.1 + p.2 - p.1) *
          TauCeti.qPochhammer (z ^ 2) (z ^ 2) (p.1 + p.2 + p.1 + 1))) := by
    refine Summable.of_norm_bounded
      (summable_prod_mul_pow (C := C) (by positivity) (norm_nonneg z) hz1)
      fun ⟨r, m⟩ ↦ ?_
    rw [Nat.add_sub_cancel_left, norm_mul, norm_div, norm_mul, norm_pow]
    have h1 : ‖z‖ ^ (2 * (r + m) * (r + m + 1)) ≤ ‖z‖ ^ (r + m) :=
      pow_le_pow_of_le_one (norm_nonneg z) hz1.le (by nlinarith)
    calc ‖z‖ ^ (2 * (r + m) * (r + m + 1)) * (‖baileyAlphaOmega z r‖ /
            (‖TauCeti.qPochhammer (z ^ 2) (z ^ 2) m‖ *
              ‖TauCeti.qPochhammer (z ^ 2) (z ^ 2) (r + m + r + 1)‖))
        ≤ ‖z‖ ^ (r + m) * ((2 / (1 - ‖z‖)) /
            (‖TauCeti.qPochhammerInf (‖z ^ 2‖) (‖z ^ 2‖)‖ *
              ‖TauCeti.qPochhammerInf (‖z ^ 2‖) (‖z ^ 2‖)‖)) := by
          refine mul_le_mul h1 (div_le_div₀ (by positivity) (halpha_bdd r) (mul_pos hp2 hp2)
            (mul_le_mul (hc2 m) (hc2 (r + m + r + 1)) hp2.le (norm_nonneg _)))
            (by positivity) (by positivity)
      _ = C * ‖z‖ ^ (r + m) := by dsimp [C]; ring
  rw [evalAt_mockThetaOmega hz]
  have hrew : (∑' n : ℕ, z ^ (2 * n * (n + 1)) / TauCeti.qPochhammer z (z ^ 2) (n + 1) ^ 2) =
      ∑' r : ℕ, baileyAlphaOmega z r * ∑' m : ℕ, z ^ (2 * (r + m) * (r + m + 1)) /
        (TauCeti.qPochhammer (z ^ 2) (z ^ 2) m *
          TauCeti.qPochhammer (z ^ 2) (z ^ 2) (2 * r + m + 1)) := by
    have h1 : (∑' n : ℕ, z ^ (2 * n * (n + 1)) / TauCeti.qPochhammer z (z ^ 2) (n + 1) ^ 2) =
        ∑' n : ℕ, ∑ r ∈ Finset.range (n + 1),
          z ^ (2 * n * (n + 1)) * (baileyAlphaOmega z r /
            (TauCeti.qPochhammer (z ^ 2) (z ^ 2) (n - r) *
              TauCeti.qPochhammer (z ^ 2) (z ^ 2) (n + r + 1))) := by
      refine tsum_congr fun n ↦ ?_
      rw [← Finset.mul_sum, bailey_omega_finite hz n, div_eq_mul_inv, one_div]
    rw [h1, tsum_sum_range_succ_eq hs]
    refine tsum_congr fun r ↦ ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [Nat.add_sub_cancel_left]
    have hidx : r + m + r + 1 = 2 * r + m + 1 := by omega
    rw [hidx]; ring
  have hinner : ∀ r : ℕ, (∑' m : ℕ, z ^ (2 * (r + m) * (r + m + 1)) /
      (TauCeti.qPochhammer (z ^ 2) (z ^ 2) m *
        TauCeti.qPochhammer (z ^ 2) (z ^ 2) (2 * r + m + 1))) =
      z ^ (2 * r * (r + 1)) / TauCeti.qPochhammerInf (z ^ 2) (z ^ 2) := by
    intro r
    have hzr_ne : TauCeti.qPochhammerInf (z ^ (4 * r + 4)) (z ^ 2) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hz2
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz1 (by omega))
    have hdur := QCalculus.tsum_durfee (q := z ^ 2) (z := z ^ (4 * r + 4)) hz2 hzr_ne
    have hsplit_inf : TauCeti.qPochhammerInf (z ^ 2) (z ^ 2) =
        TauCeti.qPochhammer (z ^ 2) (z ^ 2) (2 * r + 1) *
          TauCeti.qPochhammerInf (z ^ (4 * r + 4)) (z ^ 2) := by
      have harg : z ^ 2 * (z ^ 2) ^ (2 * r + 1) = z ^ (4 * r + 4) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      rw [← harg]
      exact TauCeti.qPochhammerInf_eq_qPochhammer_mul hz2 (z ^ 2) (2 * r + 1)
    have hterm : (∑' m : ℕ, z ^ (2 * (r + m) * (r + m + 1)) /
        (TauCeti.qPochhammer (z ^ 2) (z ^ 2) m *
          TauCeti.qPochhammer (z ^ 2) (z ^ 2) (2 * r + m + 1))) =
        (z ^ (2 * r * (r + 1)) / TauCeti.qPochhammer (z ^ 2) (z ^ 2) (2 * r + 1)) *
          ∑' m : ℕ, (z ^ 2) ^ (m * (m - 1)) * (z ^ (4 * r + 4)) ^ m /
            (TauCeti.qPochhammer (z ^ 2) (z ^ 2) m *
              TauCeti.qPochhammer (z ^ (4 * r + 4)) (z ^ 2) m) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      have hqp_split : TauCeti.qPochhammer (z ^ 2) (z ^ 2) (2 * r + m + 1) =
          TauCeti.qPochhammer (z ^ 2) (z ^ 2) (2 * r + 1) *
            TauCeti.qPochhammer (z ^ (4 * r + 4)) (z ^ 2) m := by
        have hidx : 2 * r + m + 1 = (2 * r + 1) + m := by omega
        have harg : z ^ 2 * (z ^ 2) ^ (2 * r + 1) = z ^ (4 * r + 4) := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        rw [hidx, ← harg]
        exact TauCeti.qPochhammer_add (z ^ 2) (z ^ 2) (2 * r + 1) m
      have hexp : 2 * (r + m) * (r + m + 1) =
          2 * r * (r + 1) + (2 * (m * (m - 1)) + (4 * r + 4) * m) := by
        cases m with
        | zero => simp
        | succ k => simp only [Nat.add_sub_cancel]; nlinarith
      rw [hqp_split, hexp, pow_add, pow_add, ← pow_mul, ← pow_mul]
      field_simp [hqp2_ne m, hqp2_ne (2 * r + 1),
        show TauCeti.qPochhammer (z ^ (4 * r + 4)) (z ^ 2) m ≠ 0 from
          TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ by
            rw [← pow_mul, ← pow_add]
            have h1 : ‖z ^ (4 * r + 4 + 2 * k)‖ < 1 := by
              rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz1 (by omega)
            intro h
            rw [h, norm_one] at h1
            linarith]
    rw [hterm, hdur, hsplit_inf]
    field_simp [hqp2_ne (2 * r + 1), hzr_ne]
  have hinf2_ne : TauCeti.qPochhammerInf (z ^ 2) (z ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hz2 hz2
  have hrew2 : (∑' r : ℕ, baileyAlphaOmega z r *
      ∑' m : ℕ, z ^ (2 * (r + m) * (r + m + 1)) /
        (TauCeti.qPochhammer (z ^ 2) (z ^ 2) m *
          TauCeti.qPochhammer (z ^ 2) (z ^ 2) (2 * r + m + 1))) =
      ∑' r : ℕ, baileyAlphaOmega z r *
        (z ^ (2 * r * (r + 1)) / TauCeti.qPochhammerInf (z ^ 2) (z ^ 2)) :=
    tsum_congr fun r ↦ by rw [hinner r]
  rw [hrew.trans hrew2]
  have hmul : TauCeti.qPochhammerInf (z ^ 2) (z ^ 2) *
      (∑' r : ℕ, baileyAlphaOmega z r *
        (z ^ (2 * r * (r + 1)) / TauCeti.qPochhammerInf (z ^ 2) (z ^ 2))) =
      ∑' r : ℕ, TauCeti.qPochhammerInf (z ^ 2) (z ^ 2) *
        (baileyAlphaOmega z r *
          (z ^ (2 * r * (r + 1)) / TauCeti.qPochhammerInf (z ^ 2) (z ^ 2))) :=
    tsum_mul_left.symm
  rw [hmul]
  refine tsum_congr fun r ↦ ?_
  dsimp only [baileyAlphaOmega]
  have hexp : r ^ 2 + r + 2 * r * (r + 1) = 3 * r ^ 2 + 3 * r := by ring
  field_simp [hinf2_ne, hsub_ne (2 * r + 1) (by omega)]
  rw [mul_right_comm, ← pow_add, hexp]
  ring

end BaileyOmega

end Papers.arxiv_2610_20135
