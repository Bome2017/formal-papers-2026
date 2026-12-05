module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenyu Lu, Zijun Chen, Nian Si,
   "Distributionally Robust Average-Reward Reinforcement Learning: Finite-Sample Guarantees
   under Weak Communication", arXiv:2609.32727 (v1), https://arxiv.org/abs/2609.32727v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32727.Bellman

import PaperLib.Optimization.Minimax.SionMinimax
import PaperLib.Probability.Concentration.Bennett
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Empirical Good-Event Concentration and KL Robust Bellman Dual Forms

This module formalizes the finite-sample relative-error concentration bound for the generative
empirical transition kernel and the convex-duality representations of the SA- and S-rectangular
Kullback–Leibler fixed-policy robust Bellman operators from Section 3.2 and Appendix B of
`arXiv:2609.32727v1`, proved under standard Lean axioms:

- **Proposition 3 (`prop_good_event_concentration`)**: Bennett/Bernstein-type relative-error
  concentration showing that `(goodEvent P n (goodEventRadius P n β))ᶜ` occurs with generative
  probability at most `β`.
- **Guarded KL dual objective (`klDualObj`)**: right-continuous extension of
  `-λ δ - λ log(p[e^{-z/λ}])` to `λ = 0` via `inf_{x ∈ supp(p)} z(x)`, with right-hand limit
  `tendsto_klDualObj_nhdsGT_zero` and supremum equivalence `sSup_klDualObj_nonneg_eq_sSup_pos`.
- **Lemmas 5 and 6 (`lem_sa_rec_kl_dual`, `lem_sa_rec_kl_dual_pos`, `lem_s_rec_kl_dual`)**:
  SA- and S-rectangular KL fixed-policy robust Bellman dual representations via Sion's minimax
  theorem and exponential tilting.

## Main declarations

- `Papers.arxiv_2609_32727.goodEventRadius_pos`,
  `Papers.arxiv_2609_32727.prop_good_event_concentration`,
  `Papers.arxiv_2609_32727.one_sub_le_generativeProb_goodEvent`
- `Papers.arxiv_2609_32727.klDualObj`,
  `Papers.arxiv_2609_32727.tendsto_klDualObj_nhdsGT_zero`,
  `Papers.arxiv_2609_32727.sSup_klDualObj_nonneg_eq_sSup_pos`
- `Papers.arxiv_2609_32727.klLocalSet_dual_pos`,
  `Papers.arxiv_2609_32727.klLocalSet_dual`,
  `Papers.arxiv_2609_32727.saPolicyBellmanOp_klLocalSet_dual`,
  `Papers.arxiv_2609_32727.saPolicyBellmanOp_klLocalSet_dual_pos`,
  `Papers.arxiv_2609_32727.lem_sa_rec_kl_dual`,
  `Papers.arxiv_2609_32727.lem_sa_rec_kl_dual_pos`,
  `Papers.arxiv_2609_32727.lem_s_rec_kl_dual`

## Source correspondence

- `sections/SRectangularAndSARectangularDR_AMDP.tex` and `appendices/NotationsAndDualForms.tex`
  (`arXiv:2609.32727v1`):
  - `\label{prop:good-event-concentration}`: `goodEventRadius_pos`,
    `prop_good_event_concentration`, `one_sub_le_generativeProb_goodEvent`.
  - `\label{lem:sa-rec-kl-dual}`: `klDualObj`, `tendsto_klDualObj_nhdsGT_zero`,
    `sSup_klDualObj_nonneg_eq_sSup_pos`, `lem_sa_rec_kl_dual`, `lem_sa_rec_kl_dual_pos`.
  - `\label{lem:s-rec-kl-dual}`: `lem_s_rec_kl_dual`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2609_32727

/-! ### 1. Empirical Relative-Error Concentration on `goodEvent` -/

section Concentration

variable {S A : Type*}

private lemma hasDerivAt_bennettRate_local {u : ℝ} (hu : -1 < u) :
    HasDerivAt bennettRate (Real.log (1 + u)) u := by
  have h1u : 0 < 1 + u := by linarith
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 u := by simpa using (hasDerivAt_id' u).const_add 1
  rw [show bennettRate = fun x : ℝ ↦ (1 + x) * Real.log (1 + x) - x from funext bennettRate_def]
  convert (h1.mul (h1.log h1u.ne')).sub (hasDerivAt_id' u) using 1; field_simp [h1u.ne']; ring

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hd : ∀ r ≥ 0, HasDerivAt f (f' r) r) (hnn : ∀ r > 0, 0 ≤ f' r) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ f r := by
  rw [← hf0]
  exact monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (by rw [interior_Ici]; exact fun x (hx : 0 < x) ↦
      (hd x hx.le).differentiableAt.differentiableWithinAt)
    (by rw [interior_Ici]; intro x (hx : 0 < x); rw [(hd x hx.le).deriv]; exact hnn x hx)
    (le_rfl : (0 : ℝ) ∈ Ici 0) hr hr

private lemma le_bennettRate_third_add_sqrt {w : ℝ} (hw : 0 ≤ w) :
    w ≤ bennettRate (w / 3 + Real.sqrt (2 * w)) := by
  let g : ℝ → ℝ := fun r ↦ Real.log (1 + r + r ^ 2 / 6) - (3 - 9 / (3 + r))
  have hg_d : ∀ r ≥ 0, HasDerivAt g ((1 + r / 3) / (1 + r + r ^ 2 / 6) - 9 / (3 + r) ^ 2) r :=
    fun r hr ↦ by
      have hq : 0 < 1 + r + r ^ 2 / 6 := by positivity
      have h3r : (3 + r : ℝ) ≠ 0 := by linarith
      have hqd : HasDerivAt (fun x : ℝ ↦ 1 + x + x ^ 2 / 6) (1 + r / 3) r :=
        (((hasDerivAt_id' r).const_add 1).add ((hasDerivAt_pow 2 r).div_const 6)).congr_deriv
          (by ring)
      have hrat : HasDerivAt (fun x : ℝ ↦ 3 - 9 / (3 + x)) (9 / (3 + r) ^ 2) r := by
        rw [show (fun x : ℝ ↦ 3 - 9 / (3 + x)) = fun x ↦ 3 - 9 * (3 + x)⁻¹ by
          ext x; rw [div_eq_mul_inv]]
        exact ((hasDerivAt_const r (3 : ℝ)).sub
          ((((hasDerivAt_id' r).const_add 3).inv h3r).const_mul 9)).congr_deriv (by ring)
      exact (hqd.log hq.ne').sub hrat
  have hg0 : ∀ r ≥ 0, 0 ≤ g r := fun r hr ↦ nonneg_of_hasDerivAt_nonneg (by norm_num [g]) hg_d
    (fun x hx ↦ by
      have hq : 0 < 1 + x + x ^ 2 / 6 := by positivity
      have h3x : 0 < 3 + x := by linarith
      rw [show (1 + x / 3) / (1 + x + x ^ 2 / 6) - 9 / (3 + x) ^ 2 =
        (9 * x ^ 2 + 2 * x ^ 3) / (6 * (1 + x + x ^ 2 / 6) * (3 + x) ^ 2) by
        field_simp [hq.ne', h3x.ne']; ring]; positivity) hr
  let f : ℝ → ℝ := fun r ↦ bennettRate (r + r ^ 2 / 6) - r ^ 2 / 2
  have hf_d : ∀ r ≥ 0, HasDerivAt f ((1 + r / 3) * Real.log (1 + (r + r ^ 2 / 6)) - r) r :=
    fun r hr ↦ by
      have hr2 : 0 ≤ r ^ 2 / 6 := by positivity
      have hquad : HasDerivAt (fun x : ℝ ↦ x + x ^ 2 / 6) (1 + r / 3) r :=
        ((hasDerivAt_id' r).add ((hasDerivAt_pow 2 r).div_const 6)).congr_deriv (by ring)
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) r r :=
        ((hasDerivAt_pow 2 r).div_const 2).congr_deriv (by ring)
      have hcomp : HasDerivAt (fun x : ℝ ↦ bennettRate (x + x ^ 2 / 6))
          (Real.log (1 + (r + r ^ 2 / 6)) * (1 + r / 3)) r :=
        (hasDerivAt_bennettRate_local (by linarith)).comp r hquad
      exact (hcomp.sub hsq).congr_deriv (by ring)
  let r := Real.sqrt (2 * w); have hr_sq : r ^ 2 = 2 * w := Real.sq_sqrt (by positivity)
  have hf0 : 0 ≤ f r := nonneg_of_hasDerivAt_nonneg (by simp [f]) hf_d (fun x hx ↦ by
    have h3x : 0 < 3 + x := by linarith
    have hid : (1 + x / 3) * (3 - 9 / (3 + x)) = x := by field_simp [h3x.ne']; ring
    have hprod : 0 ≤ (1 + x / 3) * g x := mul_nonneg (by positivity) (hg0 x hx.le)
    dsimp only [g] at hprod
    linarith [show (1 + x / 3) * (Real.log (1 + x + x ^ 2 / 6) - (3 - 9 / (3 + x))) =
      (1 + x / 3) * Real.log (1 + (x + x ^ 2 / 6)) - x by rw [mul_sub, hid, add_assoc]])
    (Real.sqrt_nonneg _)
  dsimp only [f] at hf0
  rw [show r + r ^ 2 / 6 = w / 3 + r by rw [hr_sq]; ring,
    show r ^ 2 / 2 = w by rw [hr_sq]; ring] at hf0; linarith

private lemma sum_sampleWeight_mul_prod [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P) (n : ℕ) (s : S) (a : A) (g : S → ℝ) :
    (∑ ω : SampleSpace S A n, sampleWeight P ω * ∏ i : Fin n, g (ω (s, a) i)) =
      expect (P s a) g ^ n := by
  let F : S × A → (Fin n → S) → ℝ := fun sa y ↦
    if sa = (s, a) then ∏ i : Fin n, P sa.1 sa.2 (y i) * g (y i) else ∏ i : Fin n, P sa.1 sa.2 (y i)
  have hterm : ∀ ω : SampleSpace S A n,
      sampleWeight P ω * (∏ i : Fin n, g (ω (s, a) i)) = ∏ sa : S × A, F sa (ω sa) := fun ω ↦ by
    rw [sampleWeight_def, ← Finset.mul_prod_erase Finset.univ
      (fun sa : S × A ↦ ∏ i : Fin n, P sa.1 sa.2 (ω sa i)) (Finset.mem_univ (s, a)),
      ← Finset.mul_prod_erase Finset.univ (fun sa : S × A ↦ F sa (ω sa)) (Finset.mem_univ (s, a)),
      Finset.prod_congr rfl fun sa hsa ↦ ite_eq_right (Finset.ne_of_mem_erase hsa),
      show F (s, a) (ω (s, a)) = (∏ i, P s a (ω (s, a) i)) * ∏ i, g (ω (s, a) i) by
        simp only [F, ↓reduceIte, Finset.prod_mul_distrib]]; ring
  simp_rw [hterm]; rw [← Fintype.prod_sum F,
    ← Finset.mul_prod_erase Finset.univ (fun sa ↦ ∑ y : Fin n → S, F sa y) (Finset.mem_univ (s, a)),
    Finset.prod_eq_one fun sa hsa ↦ by
      simp only [F, Finset.ne_of_mem_erase hsa, ↓reduceIte,
        ← Fintype.prod_sum (fun (_ : Fin n) (x : S) ↦ P sa.1 sa.2 x)]
      exact Finset.prod_eq_one fun _ _ ↦ (isTransitionKernel_iff.mp hP sa.1 sa.2).sum_eq_one,
    mul_one]
  simp only [F, ↓reduceIte, ← Fintype.prod_sum (fun (_ : Fin n) (x : S) ↦ P s a x * g x),
    expect_def, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma expect_ite_eq [Fintype S] [DecidableEq S] {p : S → ℝ} (hp : IsProbDist p)
    (s' : S) (a_val b_val : ℝ) :
    expect p (fun x ↦ if x = s' then a_val else b_val) = p s' * a_val + (1 - p s') * b_val := by
  rw [expect_def]
  simp_rw [show ∀ x : S, p x * (if x = s' then a_val else b_val) =
    p x * b_val + if x = s' then p s' * (a_val - b_val) else 0 from fun x ↦ by
      rcases eq_or_ne x s' with rfl | hne <;> [(simp; ring); simp [hne]]]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hp.sum_eq_one, one_mul, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ s')]; ring

private lemma empiricalKernel_eq_zero_of_sampleWeight_ne_zero [Fintype S] [Fintype A]
    {P : S → A → S → ℝ} {n : ℕ} {ω : SampleSpace S A n} (hω : sampleWeight P ω ≠ 0)
    {s : S} {a : A} {s' : S} (hp0 : P s a s' = 0) : empiricalKernel ω s a s' = 0 := by
  classical
  have hsa := (Finset.prod_ne_zero_iff.mp (sampleWeight_def P ω ▸ hω)) (s, a) (Finset.mem_univ _)
  rw [empiricalKernel_apply, Finset.sum_eq_zero fun i _ ↦ ?_, mul_zero]
  simp [show ω (s, a) i ≠ s' from fun heq ↦
    (Finset.prod_ne_zero_iff.mp hsa) i (Finset.mem_univ _) (heq ▸ hp0)]

private lemma sum_centered_indicator [DecidableEq S] {n : ℕ} (hn : 1 ≤ n)
    (ω : SampleSpace S A n) (s : S) (a : A) (s' : S) (p : ℝ) :
    (∑ i : Fin n, if ω (s, a) i = s' then 1 - p else -p) =
      (n : ℝ) * (empiricalKernel ω s a s' - p) := by
  simp_rw [show ∀ i : Fin n, (if ω (s, a) i = s' then (1 : ℝ) - p else -p) =
    (if ω (s, a) i = s' then (1 : ℝ) else 0) - p from fun _ ↦ by split_ifs <;> ring]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    empiricalKernel_apply, mul_sub, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
    one_mul]

private lemma sum_sampleWeight_exp_tilt_le [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P) {n : ℕ} (hn : 1 ≤ n)
    (s : S) (a : A) (s' : S) (v B : ℝ) :
    (∑ ω ∈ Finset.univ.filter (fun ω : SampleSpace S A n ↦
        B ≤ v * ((n : ℝ) * (empiricalKernel ω s a s' - P s a s'))), sampleWeight P ω) ≤
      Real.exp (-B + (n : ℝ) * P s a s' * bennettPhi v) := by
  set p := P s a s'; have hp_dist : IsProbDist (P s a) := isTransitionKernel_iff.mp hP s a
  let g : S → ℝ := fun x ↦ Real.exp (v * if x = s' then 1 - p else -p)
  have hsum_le : (∑ ω ∈ Finset.univ.filter (fun ω : SampleSpace S A n ↦
      B ≤ v * ((n : ℝ) * (empiricalKernel ω s a s' - p))), sampleWeight P ω) ≤
      Real.exp (-B) * expect (P s a) g ^ n := by
    calc
      (∑ ω ∈ Finset.univ.filter (fun ω : SampleSpace S A n ↦
          B ≤ v * ((n : ℝ) * (empiricalKernel ω s a s' - p))), sampleWeight P ω)
        ≤ ∑ ω ∈ Finset.univ.filter (fun ω : SampleSpace S A n ↦
            B ≤ v * ((n : ℝ) * (empiricalKernel ω s a s' - p))),
            Real.exp (-B) * (sampleWeight P ω * ∏ i : Fin n, g (ω (s, a) i)) := by
          refine Finset.sum_le_sum fun ω hω ↦ ?_
          have h1 : 1 ≤ Real.exp (-B) * ∏ i : Fin n, g (ω (s, a) i) := by
            dsimp only [g]
            rw [← Real.exp_sum, ← Finset.mul_sum, sum_centered_indicator hn ω s a s' p,
              ← Real.exp_add]
            exact Real.one_le_exp (by linarith [(Finset.mem_filter.mp hω).2])
          linarith [mul_le_mul_of_nonneg_right h1 ((isProbDist_sampleWeight hP n).nonneg ω)]
      _ ≤ ∑ ω : SampleSpace S A n,
            Real.exp (-B) * (sampleWeight P ω * ∏ i : Fin n, g (ω (s, a) i)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ω _ _ ↦
            mul_nonneg (Real.exp_nonneg _) (mul_nonneg ((isProbDist_sampleWeight hP n).nonneg ω)
              (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _))
      _ = Real.exp (-B) * expect (P s a) g ^ n := by
          rw [← Finset.mul_sum, sum_sampleWeight_mul_prod hP n s a g]
  have hexp_g : expect (P s a) g ≤ Real.exp (p * bennettPhi v) := by
    have hg_ite : g = fun x ↦ if x = s' then Real.exp (v * (1 - p)) else Real.exp (-v * p) := by
      ext x; dsimp only [g]; split_ifs <;> ring_nf
    rw [show expect (P s a) g = Real.exp (-v * p) * (p * (Real.exp v - 1) + 1) by
      rw [hg_ite, expect_ite_eq hp_dist s', show v * (1 - p) = v + -v * p by ring, Real.exp_add]
      ring, bennettPhi_def]
    exact (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_nonneg _)).trans_eq
      (by rw [← Real.exp_add]; ring_nf)
  have hg_nn : 0 ≤ expect (P s a) g :=
    expect_zero_right (P s a) ▸ expect_mono hp_dist.nonneg fun _ ↦ Real.exp_nonneg _
  exact (hsum_le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg_nn hexp_g n)
    (Real.exp_nonneg _))).trans_eq (by rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf)

private lemma sum_sampleWeight_upper_tail_le [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P) {n : ℕ} (hn : 1 ≤ n)
    {s : S} {a : A} {s' : S} {t : ℝ} (ht : 0 < t) :
    (∑ ω ∈ Finset.univ.filter (fun ω : SampleSpace S A n ↦
        t * P s a s' ≤ empiricalKernel ω s a s' - P s a s'), sampleWeight P ω) ≤
      Real.exp (-(n : ℝ) * P s a s' * bennettRate t) := by
  set p := P s a s'; let u := Real.log (1 + t); have hu_pos : 0 < u := Real.log_pos (by linarith)
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.univ.filter fun ω ↦
      u * ((n : ℝ) * (t * p)) ≤ u * ((n : ℝ) * (empiricalKernel ω s a s' - p)))
    (fun ω hω ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ ω, mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hω).2 (Nat.cast_nonneg n)) hu_pos.le⟩)
    fun ω _ _ ↦ (isProbDist_sampleWeight hP n).nonneg ω).trans
      ((sum_sampleWeight_exp_tilt_le hP hn s a s' u (u * ((n : ℝ) * (t * p)))).trans_eq ?_)
  rw [show -(u * ((n : ℝ) * (t * p))) + (n : ℝ) * p * bennettPhi u =
    -(n : ℝ) * p * (u * t - bennettPhi u) by ring,
    mul_sub_bennettPhi_log_one_add (by linarith : -1 < t)]

private lemma sum_sampleWeight_lower_tail_le [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P) {n : ℕ} (hn : 1 ≤ n)
    {s : S} {a : A} {s' : S} (hp_pos : 0 < P s a s') {L : ℝ} (hL : 0 < L) :
    let p := P s a s'; let w := L / ((n : ℝ) * p); let t := w / 3 + Real.sqrt (2 * w)
    (∑ ω ∈ Finset.univ.filter (fun ω : SampleSpace S A n ↦
        t * p ≤ p - empiricalKernel ω s a s'), sampleWeight P ω) ≤ Real.exp (-L) := by
  intro p w t
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw_pos : 0 < w := div_pos hL (mul_pos hn_pos hp_pos)
  have ht_pos : 0 < t := add_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))
  rcases lt_or_ge 1 t with ht_gt1 | ht_le1
  · rw [Finset.filter_eq_empty_iff.mpr fun ω _ hle ↦ by
      have := (isTransitionKernel_iff.mp (isTransitionKernel_empiricalKernel hn ω) s a).nonneg s'
      nlinarith, Finset.sum_empty]; exact Real.exp_nonneg _
  · let u := min t (9 / 10); have hu_pos : 0 < u := lt_min ht_pos (by norm_num)
    have hu_lt1 : u < 1 := (min_le_right t (9 / 10)).trans_lt (by norm_num)
    have hw_le_sq : w ≤ u ^ 2 / 2 := by
      dsimp only [u]
      rcases le_or_gt t (9 / 10) with hle | hgt
      · rw [min_eq_left hle]
        have hsq : 2 * w ≤ t ^ 2 := (Real.sq_sqrt (by positivity)).symm.trans_le
          (pow_le_pow_left₀ (Real.sqrt_nonneg _) (by dsimp only [t]; linarith) 2)
        linarith
      · rw [min_eq_right hgt.le]; by_contra hlt; push Not at hlt
        have hrt : (8 / 9 : ℝ) ≤ Real.sqrt (2 * w) :=
          (show (8 / 9 : ℝ) = Real.sqrt ((8 / 9) ^ 2) by
            rw [Real.sqrt_sq (by norm_num)]).trans_le (Real.sqrt_le_sqrt (by linarith))
        linarith [show 1 < t by dsimp only [t]; linarith]
    let v := Real.log (1 + (-u)); have hv_neg : v < 0 := Real.log_neg (by linarith) (by linarith)
    have hben : (∑ ω ∈ Finset.univ.filter (fun ω : SampleSpace S A n ↦
        t * p ≤ p - empiricalKernel ω s a s'), sampleWeight P ω) ≤
        Real.exp (-(n : ℝ) * p * bennettRate (-u)) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.univ.filter fun ω ↦
          (-v) * ((n : ℝ) * (u * p)) ≤ v * ((n : ℝ) * (empiricalKernel ω s a s' - p)))
        (fun ω hω ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ ω, by
          have hup : u * p ≤ p - empiricalKernel ω s a s' :=
            (mul_le_mul_of_nonneg_right (min_le_left _ _) hp_pos.le).trans
              (Finset.mem_filter.mp hω).2
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hup hn_pos.le)
            (neg_pos.mpr hv_neg).le; linarith⟩)
        fun ω _ _ ↦ (isProbDist_sampleWeight hP n).nonneg ω).trans
          ((sum_sampleWeight_exp_tilt_le hP hn s a s' v ((-v) * ((n : ℝ) * (u * p)))).trans_eq ?_)
      rw [show -((-v) * ((n : ℝ) * (u * p))) + (n : ℝ) * p * bennettPhi v =
        -(n : ℝ) * p * (v * (-u) - bennettPhi v) by ring,
        mul_sub_bennettPhi_log_one_add (by linarith : -1 < -u)]
    have hmul := mul_le_mul_of_nonneg_left
      (hw_le_sq.trans (sq_div_two_le_bennettRate_neg hu_pos.le hu_lt1)) (mul_pos hn_pos hp_pos).le
    have hlhs : (n : ℝ) * p * w = L := mul_div_cancel₀ L (mul_pos hn_pos hp_pos).ne'
    exact hben.trans (Real.exp_le_exp.mpr (by linarith))

private lemma sum_le_sum_of_forall_mem {α ι : Type*} [Fintype ι] {s : Finset α}
    {t : ι → Finset α} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) (hcov : ∀ x ∈ s, ∃ i, x ∈ t i) :
    (∑ x ∈ s, f x) ≤ ∑ i : ι, ∑ x ∈ t i, f x := by
  classical
  calc
    (∑ x ∈ s, f x)
      ≤ ∑ x ∈ s, ∑ i : ι, if x ∈ t i then f x else 0 := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        obtain ⟨i, hi⟩ := hcov x hx
        simpa [hi] using Finset.single_le_sum (f := fun j : ι ↦ if x ∈ t j then f x else 0)
          (fun _ _ ↦ by split_ifs <;> [exact hf x; exact le_rfl]) (Finset.mem_univ i)
    _ = ∑ i : ι, ∑ x ∈ s.filter (· ∈ t i), f x := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_filter]
    _ ≤ ∑ i : ι, ∑ x ∈ t i, f x :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
          (fun x hx ↦ (Finset.mem_filter.mp hx).2) fun x _ _ ↦ hf x

private lemma log_card_div_pos [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    0 < Real.log (2 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) / β) := by
  have hS : (1 : ℝ) ≤ (Fintype.card S : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hA : (1 : ℝ) ≤ (Fintype.card A : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  exact Real.log_pos (by rw [one_lt_div hβ₀]; nlinarith)

/-- Strict positivity of `goodEventRadius P n β` for `n ≥ 1` and `β ∈ (0, 1)`. -/
theorem goodEventRadius_pos [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P) {n : ℕ} (hn : 1 ≤ n)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) : 0 < goodEventRadius P n β := by
  rw [goodEventRadius_def]
  have hL := log_card_div_pos (S := S) (A := A) hβ₀ hβ₁
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_min : 0 < minSupport P := minSupport_pos hP
  exact add_pos (div_pos hL (by positivity)) (Real.sqrt_pos.mpr (by positivity))

/-- Relative-error concentration bound: for `β ∈ (0, 1)` and `n ≥ 1`, the complement
`(goodEvent P n (goodEventRadius P n β))ᶜ` has generative probability at most `β`. -/
theorem prop_good_event_concentration [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P) {n : ℕ} (hn : 1 ≤ n)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    generativeProb P hP n (goodEvent P n (goodEventRadius P n β))ᶜ ≤ β := by
  classical
  set η := goodEventRadius P n β
  let M : ℝ := 2 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ)
  have hM_pos : 0 < M := mul_pos
    (mul_pos zero_lt_two (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) 2))
    (Nat.cast_pos.mpr Fintype.card_pos)
  let L : ℝ := Real.log (M / β); have hL_pos : 0 < L := log_card_div_pos hβ₀ hβ₁
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_min_pos : 0 < minSupport P := minSupport_pos hP
  let B : S × A × S → Finset (SampleSpace S A n) := fun q ↦ Finset.univ.filter fun ω ↦
    η * P q.1 q.2.1 q.2.2 < |empiricalKernel ω q.1 q.2.1 q.2.2 - P q.1 q.2.1 q.2.2|
  have hunion_le : generativeProb P hP n (goodEvent P n η)ᶜ ≤
      ∑ q : S × A × S, ∑ ω ∈ B q, sampleWeight P ω := by
    rw [generativeProb_eq_sum_filter]
    refine sum_le_sum_of_forall_mem (isProbDist_sampleWeight hP n).nonneg fun ω hω ↦ ?_
    have hnot : ω ∉ goodEvent P n η := (Finset.mem_filter.mp hω).2
    rw [mem_goodEvent_iff] at hnot; push Not at hnot; obtain ⟨s, a, s', hlt⟩ := hnot
    exact ⟨(s, a, s'), Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hlt⟩⟩
  have htriple : ∀ q : S × A × S, (∑ ω ∈ B q, sampleWeight P ω) ≤ 2 * Real.exp (-L) := by
    rintro ⟨s, a, s'⟩; have hp_dist : IsProbDist (P s a) := isTransitionKernel_iff.mp hP s a
    rcases eq_or_lt_of_le (hp_dist.nonneg s') with hp0 | hp_pos
    · rw [Finset.sum_eq_zero fun ω hω ↦ by
        by_contra hne; have hlt := (Finset.mem_filter.mp hω).2; dsimp only at hlt
        rw [empiricalKernel_eq_zero_of_sampleWeight_ne_zero hne hp0.symm, ← hp0] at hlt
        simp at hlt]; positivity
    · set p := P s a s'; let w := L / ((n : ℝ) * p); let t := w / 3 + Real.sqrt (2 * w)
      have hw_pos : 0 < w := div_pos hL_pos (mul_pos hn_pos hp_pos)
      have ht_pos : 0 < t := add_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))
      have hw_le : w ≤ L / ((n : ℝ) * minSupport P) :=
        div_le_div_of_nonneg_left hL_pos.le (mul_pos hn_pos hp_min_pos)
          (mul_le_mul_of_nonneg_left (minSupport_le_of_pos hp_pos) hn_pos.le)
      have ht_le_η : t ≤ η := by
        have hη_eq : η = (L / ((n : ℝ) * minSupport P)) / 3 +
            Real.sqrt (2 * (L / ((n : ℝ) * minSupport P))) := by
          dsimp only [η, L, M]; rw [goodEventRadius_def]; dsimp only
          congr 1 <;> [ring; (congr 1; ring)]
        rw [hη_eq]; exact add_le_add (by linarith) (Real.sqrt_le_sqrt (by linarith))
      let U_up := Finset.univ.filter (fun ω : SampleSpace S A n ↦
        t * p ≤ empiricalKernel ω s a s' - p)
      let U_lo := Finset.univ.filter (fun ω : SampleSpace S A n ↦
        t * p ≤ p - empiricalKernel ω s a s')
      have hB_le : (∑ ω ∈ B (s, a, s'), sampleWeight P ω) ≤
          (∑ ω ∈ U_up, sampleWeight P ω) + ∑ ω ∈ U_lo, sampleWeight P ω := by
        refine (sum_le_sum_of_forall_mem (t := fun b : Bool ↦ cond b U_up U_lo)
          (isProbDist_sampleWeight hP n).nonneg fun ω hB ↦ ?_).trans_eq (Fintype.sum_bool _)
        rcases lt_abs.mp ((mul_le_mul_of_nonneg_right ht_le_η hp_pos.le).trans_lt
          (Finset.mem_filter.mp hB).2) with h1 | h2
        · exact ⟨true, Finset.mem_filter.mpr ⟨Finset.mem_univ ω, h1.le⟩⟩
        · exact ⟨false, Finset.mem_filter.mpr ⟨Finset.mem_univ ω, by linarith⟩⟩
      have hup_le : (∑ ω ∈ U_up, sampleWeight P ω) ≤ Real.exp (-L) := by
        have hmul := mul_le_mul_of_nonneg_left (le_bennettRate_third_add_sqrt hw_pos.le)
          (mul_pos hn_pos hp_pos).le
        have hlhs : (n : ℝ) * p * w = L := mul_div_cancel₀ L (mul_pos hn_pos hp_pos).ne'
        exact (sum_sampleWeight_upper_tail_le hP hn ht_pos).trans
          (Real.exp_le_exp.mpr (by linarith))
      linarith [sum_sampleWeight_lower_tail_le hP hn hp_pos hL_pos]
  refine hunion_le.trans ((Finset.sum_le_sum fun q _ ↦ htriple q).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    show (Fintype.card (S × A × S) : ℝ) = (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) by
      simp only [Fintype.card_prod, Nat.cast_mul]; ring,
    show Real.exp (-L) = β / M by
      dsimp only [L]; rw [Real.exp_neg, Real.exp_log (div_pos hM_pos hβ₀), inv_div]]
  dsimp only [M]; field_simp [hM_pos.ne']

/-- High-probability lower bound `1 - β ≤ generativeProb P hP n (goodEvent P n η)` for `β ∈ (0, 1)`
and `n ≥ 1`. -/
theorem one_sub_le_generativeProb_goodEvent [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P) {n : ℕ} (hn : 1 ≤ n)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    1 - β ≤ generativeProb P hP n (goodEvent P n (goodEventRadius P n β)) := by
  linarith [generativeProb_compl hP n (goodEvent P n (goodEventRadius P n β)),
    prop_good_event_concentration hP hn hβ₀ hβ₁]

end Concentration

/-! ### 2. SA- and S-Rectangular KL Robust Bellman Dual Forms -/

section DualKL

variable {S A : Type*}

private lemma continuous_sum_finset {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (h : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s' ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Guarded KL dual objective equal to `-λ δ - λ log(p[e^{-z/λ}])` for `λ > 0` and extended
continuously at `λ ≤ 0` by `inf_{x ∈ supp(p)} z(x)`. -/
def klDualObj [Fintype S] (p z : S → ℝ) (δ lam : ℝ) : ℝ :=
  if 0 < lam then -lam * δ - lam * Real.log (expect p (fun x ↦ Real.exp (-z x / lam)))
  else sInf (z '' {x | 0 < p x})

/-- Explicit formula for `klDualObj`. -/
lemma klDualObj_def [Fintype S] (p z : S → ℝ) (δ lam : ℝ) :
    klDualObj p z δ lam =
      if 0 < lam then -lam * δ - lam * Real.log (expect p (fun x ↦ Real.exp (-z x / lam)))
      else sInf (z '' {x | 0 < p x}) := by rfl

/-- Evaluation of `klDualObj p z δ lam` for `lam > 0`. -/
@[simp] lemma klDualObj_of_pos [Fintype S] (p z : S → ℝ) (δ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    klDualObj p z δ lam = -lam * δ - lam * Real.log (expect p (fun x ↦ Real.exp (-z x / lam))) := by
  rw [klDualObj_def, ite_eq_left hlam]

/-- Evaluation of `klDualObj p z δ lam` for `lam ≤ 0`. -/
@[simp] lemma klDualObj_of_nonpos [Fintype S] (p z : S → ℝ) (δ : ℝ) {lam : ℝ} (hlam : lam ≤ 0) :
    klDualObj p z δ lam = sInf (z '' {x | 0 < p x}) := by
  rw [klDualObj_def, ite_eq_right (not_lt.mpr hlam)]

private lemma expect_exp_pos [Fintype S] {p : S → ℝ} (hp : IsProbDist p) (f : S → ℝ) :
    0 < expect p (fun x ↦ Real.exp (f x)) := by
  obtain ⟨x₀, hx₀⟩ := hp.exists_pos; rw [expect_def]
  exact lt_of_lt_of_le (mul_pos hx₀ (Real.exp_pos _))
    (Finset.single_le_sum (f := fun x ↦ p x * Real.exp (f x))
      (fun x _ ↦ mul_nonneg (hp.nonneg x) (Real.exp_nonneg _)) (Finset.mem_univ x₀))

private lemma neg_mul_log_expect_exp_bounds [Fintype S] {p : S → ℝ} (hp : IsProbDist p)
    (z : S → ℝ) :
    ∃ x₀ : S, 0 < p x₀ ∧ z x₀ = sInf (z '' {x | 0 < p x}) ∧
      ∀ lam > 0, sInf (z '' {x | 0 < p x}) ≤
          -lam * Real.log (expect p (fun x ↦ Real.exp (-z x / lam))) ∧
        -lam * Real.log (expect p (fun x ↦ Real.exp (-z x / lam))) ≤
          sInf (z '' {x | 0 < p x}) - lam * Real.log (p x₀) := by
  have hfin : (z '' {x | 0 < p x}).Finite := Set.toFinite _
  obtain ⟨x₀, hx₀_pos, hx₀_eq⟩ := hfin.isCompact.sInf_mem
    (let ⟨x, hx⟩ := hp.exists_pos; ⟨z x, x, hx, rfl⟩)
  refine ⟨x₀, hx₀_pos, hx₀_eq, fun lam hlam ↦ ?_⟩
  set m := sInf (z '' {x | 0 < p x})
  have hexp_le : expect p (fun x ↦ Real.exp (-z x / lam)) ≤ Real.exp (-m / lam) := by
    rw [← expect_const hp (Real.exp (-m / lam))]; refine Finset.sum_le_sum fun x _ ↦ ?_
    rcases eq_or_lt_of_le (hp.nonneg x) with hx0 | hx_pos
    · simp [← hx0]
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (neg_le_neg (csInf_le hfin.bddBelow ⟨x, hx_pos, rfl⟩))
          hlam.le)) hx_pos.le
  have hexp_ge : p x₀ * Real.exp (-m / lam) ≤ expect p (fun x ↦ Real.exp (-z x / lam)) := by
    rw [expect_def, ← hx₀_eq]
    exact Finset.single_le_sum (f := fun x ↦ p x * Real.exp (-z x / lam))
      (fun x _ ↦ mul_nonneg (hp.nonneg x) (Real.exp_nonneg _)) (Finset.mem_univ x₀)
  have hlog_le := Real.log_le_log (expect_exp_pos hp _) hexp_le; rw [Real.log_exp] at hlog_le
  have hlog_ge := Real.log_le_log (mul_pos hx₀_pos (Real.exp_pos _)) hexp_ge
  rw [Real.log_mul hx₀_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_ge
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hlog_le hlam.le,
      show lam * (-m / lam) = -m by field_simp [hlam.ne']],
    by linarith [mul_le_mul_of_nonneg_left hlog_ge hlam.le,
      show lam * (Real.log (p x₀) + -m / lam) = lam * Real.log (p x₀) - m by
        field_simp [hlam.ne']; ring]⟩

/-- Right-hand continuity of `klDualObj p z δ` as `λ ↓ 0` toward `klDualObj p z δ 0`. -/
theorem tendsto_klDualObj_nhdsGT_zero [Fintype S] {p : S → ℝ} (hp : IsProbDist p)
    (z : S → ℝ) (δ : ℝ) : Tendsto (klDualObj p z δ) (𝓝[>] 0) (𝓝 (klDualObj p z δ 0)) := by
  rw [klDualObj_of_nonpos p z δ le_rfl]
  obtain ⟨x₀, _, _, hbnds⟩ := neg_mul_log_expect_exp_bounds hp z
  set m := sInf (z '' {x | 0 < p x})
  have hid0 : Tendsto (fun lam : ℝ ↦ lam) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlo := tendsto_const_nhds (x := m).sub (hid0.mul_const δ)
  have hhi := tendsto_const_nhds (x := m).sub (hid0.mul_const (δ + Real.log (p x₀)))
  rw [zero_mul, sub_zero] at hlo hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun lam (hlam : 0 < lam) ↦ ?_))
    (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun lam (hlam : 0 < lam) ↦ ?_))
  · rw [klDualObj_of_pos p z δ hlam]; linarith [(hbnds lam hlam).1]
  · rw [klDualObj_of_pos p z δ hlam]; linarith [(hbnds lam hlam).2]

private lemma sum_filter_pos_eq_one [Fintype S] {q p : S → ℝ} (hq : IsProbDist q)
    (hp : IsProbDist p) (hac : AbsCont q p) [DecidablePred (0 < p ·)] :
    ∑ x ∈ Finset.univ.filter (0 < p ·), q x = 1 := by
  rw [Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ hac x (le_antisymm
    (not_lt.mp fun h ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)) (hp.nonneg x)),
    hq.sum_eq_one]

private lemma klDivDist_nonneg [Fintype S] {q p : S → ℝ} (hq : IsProbDist q) (hp : IsProbDist p)
    (hac : AbsCont q p) : 0 ≤ klDivDist q p := by
  classical
  rw [klDivDist_eq_sum_filter]
  have hsum := Finset.sum_le_sum fun x (hx : x ∈ Finset.univ.filter (0 < p ·)) ↦
    show q x - p x ≤ q x * Real.log (q x / p x) by
      have hpx : 0 < p x := (Finset.mem_filter.mp hx).2
      rcases eq_or_lt_of_le (hq.nonneg x) with hqx0 | hqx_pos
      · rw [← hqx0]; linarith
      · have hlog := Real.log_le_sub_one_of_pos (div_pos hpx hqx_pos)
        rw [show Real.log (p x / q x) = -Real.log (q x / p x) by rw [← inv_div, Real.log_inv]]
          at hlog
        linarith [mul_le_mul_of_nonneg_left hlog hqx_pos.le,
          show q x * (p x / q x - 1) = p x - q x by field_simp [hqx_pos.ne']]
  rwa [Finset.sum_sub_distrib, sum_filter_pos_eq_one hq hp hac,
    sum_filter_pos_eq_one hp hp (absCont_refl p), sub_self] at hsum

private def tiltedDist [Fintype S] (p w : S → ℝ) (lam : ℝ) (x : S) : ℝ :=
  p x * Real.exp (-w x / lam) / expect p (fun y ↦ Real.exp (-w y / lam))

private lemma isProbDist_tiltedDist [Fintype S] {p : S → ℝ} (hp : IsProbDist p) (w : S → ℝ)
    (lam : ℝ) : IsProbDist (tiltedDist p w lam) := by
  have hZ : 0 < expect p (fun y ↦ Real.exp (-w y / lam)) := expect_exp_pos hp _
  refine isProbDist_iff.mpr ⟨fun x ↦ div_nonneg (mul_nonneg (hp.nonneg x) (Real.exp_nonneg _))
    hZ.le, ?_⟩
  dsimp only [tiltedDist]; rw [← Finset.sum_div, ← expect_def, div_self hZ.ne']

private lemma absCont_tiltedDist [Fintype S] (p w : S → ℝ) (lam : ℝ) :
    AbsCont (tiltedDist p w lam) p := absCont_iff.mpr fun _ hx ↦ by simp [tiltedDist, hx]

private lemma absCont_of_absCont_tiltedDist [Fintype S] {q p : S → ℝ} (hp : IsProbDist p)
    (hac : AbsCont q p) (w : S → ℝ) (lam : ℝ) : AbsCont q (tiltedDist p w lam) :=
  absCont_iff.mpr fun x hx ↦ hac x <| by
    by_contra hne
    exact absurd hx (div_pos (mul_pos (lt_of_le_of_ne (hp.nonneg x) (Ne.symm hne))
      (Real.exp_pos _)) (expect_exp_pos hp _)).ne'

private lemma klDivDist_tiltedDist_right [Fintype S] {q p : S → ℝ} (hq : IsProbDist q)
    (hp : IsProbDist p) (hac : AbsCont q p) (w : S → ℝ) (lam : ℝ) :
    klDivDist q (tiltedDist p w lam) =
      klDivDist q p + Real.log (expect p (fun y ↦ Real.exp (-w y / lam))) + expect q w / lam := by
  classical
  set Z := expect p (fun y ↦ Real.exp (-w y / lam)); have hZ : 0 < Z := expect_exp_pos hp _
  let S_pos := Finset.univ.filter (0 < p ·)
  have hfilt : Finset.univ.filter (0 < tiltedDist p w lam ·) = S_pos := by
    ext x; simp only [S_pos, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ lt_of_le_of_ne (hp.nonneg x) fun hp0 ↦ ?_,
      fun h ↦ div_pos (mul_pos h (Real.exp_pos _)) hZ⟩
    change 0 < p x * Real.exp (-w x / lam) / Z at h; rw [← hp0, zero_mul, zero_div] at h
    exact lt_irrefl 0 h
  have hqw_sum : ∑ x ∈ S_pos, q x * (w x / lam) = expect q w / lam := by
    have hout : ∀ x ∈ Finset.univ, x ∉ S_pos → q x * w x / lam = 0 := fun x _ hx ↦ by
      rw [hac x (le_antisymm (not_lt.mp fun h ↦
        hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)) (hp.nonneg x)), zero_mul, zero_div]
    rw [expect_def, Finset.sum_div, ← Finset.sum_subset (Finset.subset_univ _) hout]
    exact Finset.sum_congr rfl fun _ _ ↦ (mul_div_assoc _ _ _).symm
  rw [klDivDist_eq_sum_filter, hfilt, klDivDist_eq_sum_filter]
  have hterm : ∀ x ∈ S_pos, q x * Real.log (q x / tiltedDist p w lam x) =
      q x * Real.log (q x / p x) + q x * Real.log Z + q x * (w x / lam) := fun x hx ↦ by
    have hpx : 0 < p x := (Finset.mem_filter.mp hx).2
    rcases eq_or_lt_of_le (hq.nonneg x) with hqx0 | hqx_pos
    · simp [← hqx0]
    · have htilt : tiltedDist p w lam x = p x * (Real.exp (w x / lam))⁻¹ / Z := by
        change p x * Real.exp (-w x / lam) / Z = _; rw [neg_div, Real.exp_neg]
      rw [show q x / tiltedDist p w lam x = (q x / p x) * Z * Real.exp (w x / lam) by
        rw [htilt]; field_simp [hpx.ne', hZ.ne', (Real.exp_pos (w x / lam)).ne'],
        Real.log_mul (mul_pos (div_pos hqx_pos hpx) hZ).ne' (Real.exp_pos _).ne',
        Real.log_mul (div_pos hqx_pos hpx).ne' hZ.ne', Real.log_exp]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, sum_filter_pos_eq_one hq hp hac, one_mul, hqw_sum]

/-- Equality of KL dual suprema over `{λ | 0 ≤ λ}` and `{λ | 0 < λ}` for `δ ≥ 0`. -/
theorem sSup_klDualObj_nonneg_eq_sSup_pos [Fintype S] {p : S → ℝ} (hp : IsProbDist p)
    (z : S → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    sSup (klDualObj p z δ '' {lam : ℝ | 0 ≤ lam}) =
      sSup ((fun lam : ℝ ↦ -lam * δ - lam * Real.log (expect p (fun x ↦ Real.exp (-z x / lam)))) ''
        {lam : ℝ | 0 < lam}) := by
  let g : ℝ → ℝ := fun lam ↦ -lam * δ - lam * Real.log (expect p (fun x ↦ Real.exp (-z x / lam)))
  have hg_le : ∀ {lam : ℝ}, 0 < lam → g lam ≤ expect p z := fun {lam} hlam ↦ by
    have h0 := klDivDist_nonneg hp (isProbDist_tiltedDist hp z lam)
      (absCont_of_absCont_tiltedDist hp (absCont_refl p) z lam)
    rw [klDivDist_tiltedDist_right hp hp (absCont_refl p) z lam, klDivDist_self, zero_add] at h0
    have hrhs : lam * (Real.log (expect p (fun y ↦ Real.exp (-z y / lam))) + expect p z / lam) =
        lam * Real.log (expect p (fun y ↦ Real.exp (-z y / lam))) + expect p z := by
      field_simp [hlam.ne']
    dsimp only [g]; nlinarith [mul_le_mul_of_nonneg_left h0 hlam.le]
  have hbdd_pos : BddAbove (g '' {lam : ℝ | 0 < lam}) :=
    ⟨expect p z, by rintro _ ⟨lam, hlam, rfl⟩; exact hg_le hlam⟩
  have hm_le : klDualObj p z δ 0 ≤ sSup (g '' {lam : ℝ | 0 < lam}) := by
    rw [klDualObj_of_nonpos p z δ le_rfl]
    obtain ⟨_, _, _, hbnds⟩ := neg_mul_log_expect_exp_bounds hp z
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let lam := ε / (δ + 1); have hlam : 0 < lam := div_pos hε (by linarith)
    have hlam_δ : lam * δ ≤ ε := by
      dsimp only [lam]; rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; linarith
    have hge : sInf (z '' {x | 0 < p x}) - lam * δ ≤ g lam := by
      dsimp only [g]; linarith [(hbnds lam hlam).1]
    linarith [le_csSup hbdd_pos ⟨lam, Set.mem_ofPred.mpr hlam, rfl⟩]
  have hbdd_nn : BddAbove (klDualObj p z δ '' {lam : ℝ | 0 ≤ lam}) :=
    ⟨max (expect p z) (klDualObj p z δ 0), by
      rintro _ ⟨lam, hlam : 0 ≤ lam, rfl⟩; rcases eq_or_lt_of_le hlam with rfl | hpos
      · exact le_max_right _ _
      · rw [klDualObj_of_pos p z δ hpos]; exact (hg_le hpos).trans (le_max_left _ _)⟩
  refine le_antisymm (csSup_le ⟨klDualObj p z δ 0, 0, Set.mem_ofPred.mpr le_rfl, rfl⟩ ?_)
    (csSup_le ⟨g 1, 1, Set.mem_ofPred.mpr zero_lt_one, rfl⟩ ?_)
  · rintro _ ⟨lam, hlam : 0 ≤ lam, rfl⟩; rcases eq_or_lt_of_le hlam with rfl | hpos
    · exact hm_le
    · rw [klDualObj_of_pos p z δ hpos]; exact le_csSup hbdd_pos ⟨lam, Set.mem_ofPred.mpr hpos, rfl⟩
  · rintro _ ⟨lam, hlam : 0 < lam, rfl⟩
    change g lam ≤ _; rw [show g lam = klDualObj p z δ lam from (klDualObj_of_pos p z δ hlam).symm]
    exact le_csSup hbdd_nn ⟨lam, Set.mem_ofPred.mpr hlam.le, rfl⟩

private lemma s_rec_kl_dual_core [Fintype S] [Fintype A] [Nonempty A]
    {p : A → S → ℝ} (hp : ∀ a, IsProbDist (p a)) (w : A → S → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    sInf ((fun q_s : A → S → ℝ ↦ ∑ a : A, expect (q_s a) (w a)) ''
      {q_s | (∀ a, IsProbDist (q_s a) ∧ AbsCont (q_s a) (p a)) ∧
        ∑ a : A, klDivDist (q_s a) (p a) ≤ (Fintype.card A : ℝ) * δ}) =
      sSup ((fun lam : ℝ ↦ -lam * (Fintype.card A : ℝ) * δ -
        lam * ∑ a : A, Real.log (expect (p a) (fun x ↦ Real.exp (-w a x / lam)))) ''
        {lam : ℝ | 0 < lam}) := by
  classical
  let U : Set (A → S → ℝ) := {q_s | (∀ a, IsProbDist (q_s a) ∧ AbsCont (q_s a) (p a)) ∧
    ∑ a : A, klDivDist (q_s a) (p a) ≤ (Fintype.card A : ℝ) * δ}
  let D : ℝ → ℝ := fun lam ↦ -lam * (Fintype.card A : ℝ) * δ -
    lam * ∑ a : A, Real.log (expect (p a) (fun x ↦ Real.exp (-w a x / lam)))
  have hp_mem : p ∈ U := ⟨fun a ↦ ⟨hp a, absCont_refl _⟩, by
    simp only [klDivDist_self, Finset.sum_const_zero]; positivity⟩
  have hkl_id : ∀ {a : A} {q : S → ℝ} {lam : ℝ}, IsProbDist q → AbsCont q (p a) → 0 < lam →
      expect q (w a) + lam * klDivDist q (p a) =
        lam * klDivDist q (tiltedDist (p a) (w a) lam) -
          lam * Real.log (expect (p a) (fun x ↦ Real.exp (-w a x / lam))) :=
    fun {a q lam} hq hac hlam ↦ by
      have h := congrArg (lam * ·) (klDivDist_tiltedDist_right hq (hp a) hac (w a) lam)
      have hrhs : lam * (klDivDist q (p a) +
          Real.log (expect (p a) (fun x ↦ Real.exp (-w a x / lam))) + expect q (w a) / lam) =
          lam * (klDivDist q (p a) + Real.log (expect (p a) (fun x ↦ Real.exp (-w a x / lam)))) +
          expect q (w a) := by field_simp [hlam.ne']
      linarith
  have ha_ge : ∀ {a : A} {q : S → ℝ} {lam : ℝ}, IsProbDist q → AbsCont q (p a) → 0 < lam →
      -(lam * Real.log (expect (p a) (fun x ↦ Real.exp (-w a x / lam)))) ≤
        expect q (w a) + lam * klDivDist q (p a) := fun {a q lam} hq hac hlam ↦
    by linarith [hkl_id hq hac hlam, mul_nonneg hlam.le (klDivDist_nonneg hq
      (isProbDist_tiltedDist (hp a) (w a) lam)
      (absCont_of_absCont_tiltedDist (hp a) hac (w a) lam))]
  have hweak : ∀ lam > (0 : ℝ), ∀ q_s ∈ U, D lam ≤ ∑ a : A, expect (q_s a) (w a) := by
    intro lam hlam q_s hq
    have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ ha_ge (hq.1 a).1 (hq.1 a).2 hlam
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    dsimp only [D]; nlinarith [hq.2]
  have hbdd_U : BddBelow ((fun q_s : A → S → ℝ ↦ ∑ a : A, expect (q_s a) (w a)) '' U) :=
    ⟨D 1, by rintro _ ⟨q_s, hq, rfl⟩; exact hweak 1 zero_lt_one q_s hq⟩
  have hbdd_D : BddAbove (D '' {lam : ℝ | 0 < lam}) :=
    ⟨∑ a : A, expect (p a) (w a), by rintro _ ⟨lam, hlam, rfl⟩; exact hweak lam hlam p hp_mem⟩
  apply le_antisymm
  · let X : Set ℝ := Set.Ioi 0
    let Y : Set (A → S → ℝ) := {q_s | ∀ a, IsProbDist (q_s a) ∧ AbsCont (q_s a) (p a)}
    have hcoord : ∀ (a : A) (x : S), Continuous (fun q_s : A → S → ℝ ↦ q_s a x) := fun a x ↦
      (continuous_apply x).comp (continuous_apply a : Continuous fun q_s : A → S → ℝ ↦ q_s a)
    have hY_conv : Convex ℝ Y := fun q1 hq1 q2 hq2 c1 c2 hc1 hc2 hsum a ↦ by
      refine ⟨isProbDist_iff.mpr ⟨fun x ↦ add_nonneg (mul_nonneg hc1 ((hq1 a).1.nonneg x))
        (mul_nonneg hc2 ((hq2 a).1.nonneg x)), ?_⟩, absCont_iff.mpr fun x hx ↦ ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          (hq1 a).1.sum_eq_one, (hq2 a).1.sum_eq_one]
        linarith
      · simp [Pi.add_apply, Pi.smul_apply, (hq1 a).2 x hx, (hq2 a).2 x hx]
    have hY_comp : IsCompact Y := by
      have hclosed : IsClosed Y := by
        rw [show Y = ((⋂ a : A, ⋂ x : S, {q_s : A → S → ℝ | 0 ≤ q_s a x}) ∩
            ⋂ a : A, {q_s : A → S → ℝ | ∑ x : S, q_s a x = 1}) ∩
            ⋂ (a : A) (x : S) (_ : p a x = 0), {q_s : A → S → ℝ | q_s a x = 0} by
          ext q_s; simp [Y, isProbDist_iff, absCont_iff, forall_and]]
        exact ((isClosed_iInter fun a ↦ isClosed_iInter fun x ↦
          isClosed_le continuous_const (hcoord a x)).inter
          (isClosed_iInter fun a ↦ isClosed_eq
            (continuous_sum_finset Finset.univ fun x _ ↦ hcoord a x) continuous_const)).inter
          (isClosed_iInter fun a ↦ isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
            isClosed_eq (hcoord a x) continuous_const)
      exact (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
        hclosed fun q_s hq a _ x _ ↦ (hq a).1.mem_Icc x
    let L : ℝ → (A → S → ℝ) → ℝ := fun lam q_s ↦
      -((∑ a : A, expect (q_s a) (w a)) +
        lam * ((∑ a : A, klDivDist (q_s a) (p a)) - (Fintype.card A : ℝ) * δ))
    have hkl_rewrite : ∀ (a : A) (q : S → ℝ), klDivDist q (p a) =
        ∑ x ∈ Finset.univ.filter (fun x : S ↦ 0 < p a x),
          p a x * ((q x / p a x) * Real.log (q x / p a x)) := fun a q ↦ by
      rw [klDivDist_eq_sum_filter]; refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [← mul_assoc, mul_div_cancel₀ _ (Finset.mem_filter.mp hx).2.ne']
    have hcont_x : ∀ q_s ∈ Y, ContinuousOn (fun lam ↦ L lam q_s) X := fun _ _ ↦ by
      dsimp only [L]; fun_prop
    have hconv_x : ∀ q_s ∈ Y, ConvexOn ℝ X (fun lam ↦ L lam q_s) := fun q_s _ ↦
      ⟨convex_Ioi 0, fun _ _ _ _ u v _ _ huv ↦ by
        dsimp only [L]; simp only [smul_eq_mul]
        linarith [show u * (-∑ a, expect (q_s a) (w a)) + v * (-∑ a, expect (q_s a) (w a)) =
          -∑ a, expect (q_s a) (w a) by linear_combination -(∑ a, expect (q_s a) (w a)) * huv]⟩
    have hcont_y : ∀ lam ∈ X, ContinuousOn (fun q_s ↦ L lam q_s) Y := fun _ _ ↦ by
      dsimp only [L]; simp_rw [expect_def, hkl_rewrite]
      exact Continuous.continuousOn (Continuous.neg (Continuous.add
        (continuous_sum_finset Finset.univ fun a _ ↦
          continuous_sum_finset Finset.univ fun x _ ↦ (hcoord a x).mul continuous_const)
        (continuous_const.mul (Continuous.sub
          (continuous_sum_finset Finset.univ fun a _ ↦ continuous_sum_finset _ fun x _ ↦
            continuous_const.mul (Real.continuous_mul_log.comp ((hcoord a x).div_const (p a x))))
          continuous_const))))
    have hconc_y : ∀ lam ∈ X, ConcaveOn ℝ Y (fun q_s ↦ L lam q_s) := fun lam (hlam : 0 < lam) ↦ by
      refine ConvexOn.neg ⟨hY_conv, fun q1 h1 q2 h2 u v hu hv huv ↦ ?_⟩
      dsimp only; simp only [expect_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hexp_lin : ∑ a : A, ∑ x : S, (u * q1 a x + v * q2 a x) * w a x =
          u * (∑ a : A, ∑ x : S, q1 a x * w a x) + v * (∑ a : A, ∑ x : S, q2 a x * w a x) := by
        simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hkl_sum : ∑ a : A, klDivDist (u • q1 a + v • q2 a) (p a) ≤
          u * (∑ a : A, klDivDist (q1 a) (p a)) + v * ∑ a : A, klDivDist (q2 a) (p a) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [hkl_rewrite, hkl_rewrite, hkl_rewrite, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun x hx ↦ ?_
        have hpx : 0 < p a x := (Finset.mem_filter.mp hx).2
        have hcvx := Real.convexOn_mul_log.2
          (div_nonneg ((h1 a).1.nonneg x) hpx.le : q1 a x / p a x ∈ Ici 0)
          (div_nonneg ((h2 a).1.nonneg x) hpx.le : q2 a x / p a x ∈ Ici 0) hu hv huv
        simp only [smul_eq_mul] at hcvx
        rw [show (u • q1 a + v • q2 a) x / p a x = u * (q1 a x / p a x) + v * (q2 a x / p a x) by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring]
        nlinarith [mul_le_mul_of_nonneg_left hcvx hpx.le]
      have hconst : (u + v) * (lam * ((Fintype.card A : ℝ) * δ)) =
          lam * ((Fintype.card A : ℝ) * δ) := by rw [huv, one_mul]
      have hmul_cvx := mul_le_mul_of_nonneg_left hkl_sum hlam.le
      exact (by simpa only [Pi.add_apply, Pi.smul_apply] using
        show ∑ a, ∑ x, (u * q1 a x + v * q2 a x) * w a x +
            lam * (∑ a, klDivDist (u • q1 a + v • q2 a) (p a) - (Fintype.card A : ℝ) * δ) ≤
          u * (∑ a, ∑ x, q1 a x * w a x +
            lam * (∑ a, klDivDist (q1 a) (p a) - (Fintype.card A : ℝ) * δ)) +
          v * (∑ a, ∑ x, q2 a x * w a x +
            lam * (∑ a, klDivDist (q2 a) (p a) - (Fintype.card A : ℝ) * δ)) by linarith)
    have hsion := Optimization.iSup_iInf_eq_iInf_iSup_of_convexOn_concaveOn
      ⟨p, hp_mem.1⟩ hY_conv hY_comp hcont_x hconv_x hcont_y hconc_y
    have hinner : ∀ lam ∈ X, (⨆ q_s ∈ Y, (L lam q_s : EReal)) = (-D lam : ℝ) :=
      fun lam (hlam : 0 < lam) ↦ le_antisymm
        (iSup₂_le fun q_s hq_Y ↦ EReal.coe_le_coe_iff.mpr <| by
          have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦
            ha_ge (hq_Y a).1 (hq_Y a).2 hlam
          rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
            ← Finset.mul_sum] at hsum; dsimp only [L, D]; linarith)
        (by
          let q_opt : A → S → ℝ := fun a ↦ tiltedDist (p a) (w a) lam
          have hq_opt_Y : q_opt ∈ Y := fun a ↦ ⟨isProbDist_tiltedDist (hp a) (w a) lam,
            absCont_tiltedDist (p a) (w a) lam⟩
          refine le_iSup₂_of_le q_opt hq_opt_Y (EReal.coe_le_coe_iff.mpr ?_)
          have ha_eq : ∀ a : A, expect (q_opt a) (w a) + lam * klDivDist (q_opt a) (p a) =
              -(lam * Real.log (expect (p a) (fun x ↦ Real.exp (-w a x / lam)))) := fun a ↦ by
            have hid := hkl_id (hq_opt_Y a).1 (hq_opt_Y a).2 hlam
            dsimp only [q_opt] at hid; rw [klDivDist_self] at hid; linarith
          have hsum := Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) ↦ ha_eq a
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib,
            ← Finset.mul_sum] at hsum; dsimp only [L, D]; linarith)
    set primal := sInf ((fun q_s : A → S → ℝ ↦ ∑ a : A, expect (q_s a) (w a)) '' U)
    have hlhs_le : (⨆ q_s ∈ Y, ⨅ lam ∈ X, (L lam q_s : EReal)) ≤ (-primal : ℝ) := by
      refine iSup₂_le fun q_s hq_Y ↦ ?_
      by_cases hbud : ∑ a : A, klDivDist (q_s a) (p a) ≤ (Fintype.card A : ℝ) * δ
      · have hpr : primal ≤ ∑ a : A, expect (q_s a) (w a) :=
          csInf_le hbdd_U ⟨q_s, ⟨hq_Y, hbud⟩, rfl⟩
        let C := (Fintype.card A : ℝ) * δ - ∑ a : A, klDivDist (q_s a) (p a)
        have hC_nn : 0 ≤ C := sub_nonneg.mpr hbud
        by_contra hgt; push Not at hgt; obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real hgt
        have hε_pos : 0 < r - (-primal) := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hr1)
        let lam := (r - (-primal)) / (C + 1)
        have hlam_pos : 0 < lam := div_pos hε_pos (by linarith)
        have hle_lam := EReal.coe_lt_coe_iff.mp (hr2.trans_le (iInf₂_le lam hlam_pos))
        have hlam_C : lam * C < r - (-primal) := by
          dsimp only [lam]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; linarith
        dsimp only [L, C] at hle_lam hlam_C; linarith
      · push Not at hbud
        let d := (∑ a : A, klDivDist (q_s a) (p a)) - (Fintype.card A : ℝ) * δ
        have hd_pos : 0 < d := sub_pos.mpr hbud
        let lam_c := max ((primal - ∑ a : A, expect (q_s a) (w a)) / d) 1
        refine (iInf₂_le lam_c (lt_of_lt_of_le zero_lt_one (le_max_right _ _))).trans
          (EReal.coe_le_coe_iff.mpr ?_)
        have h1 : (primal - ∑ a : A, expect (q_s a) (w a)) / d * d =
            primal - ∑ a : A, expect (q_s a) (w a) := div_mul_cancel₀ _ hd_pos.ne'
        have hge : primal - (∑ a : A, expect (q_s a) (w a)) ≤ lam_c * d := by
          nlinarith [le_max_left ((primal - ∑ a : A, expect (q_s a) (w a)) / d) 1]
        dsimp only [L, d] at hge ⊢; linarith
    have hrhs_ge : ((-sSup (D '' {lam : ℝ | 0 < lam}) : ℝ) : EReal) ≤
        ⨅ lam ∈ X, ⨆ q_s ∈ Y, (L lam q_s : EReal) :=
      le_iInf₂ fun lam (hlam : 0 < lam) ↦
        (EReal.coe_le_coe_iff.mpr (neg_le_neg (le_csSup hbdd_D
          ⟨lam, Set.mem_ofPred.mpr hlam, rfl⟩))).trans_eq (hinner lam hlam).symm
    linarith [EReal.coe_le_coe_iff.mp (hrhs_ge.trans (hsion.symm.le.trans hlhs_le))]
  · refine csSup_le ⟨D 1, 1, Set.mem_ofPred.mpr zero_lt_one, rfl⟩ ?_
    rintro _ ⟨lam, hlam : 0 < lam, rfl⟩
    exact le_csInf ⟨_, p, hp_mem, rfl⟩ (by rintro _ ⟨q_s, hq, rfl⟩; exact hweak lam hlam q_s hq)

/-- Local KL worst-case expectation duality over `{λ | 0 < λ}`. -/
theorem klLocalSet_dual_pos [Fintype S] {p : S → ℝ} (hp : IsProbDist p) {δ : ℝ} (hδ : 0 < δ)
    (z : S → ℝ) :
    sInf ((fun q : S → ℝ ↦ expect q z) '' klLocalSet p δ) =
      sSup ((fun lam : ℝ ↦ -lam * δ - lam * Real.log (expect p (fun x ↦ Real.exp (-z x / lam)))) ''
        {lam : ℝ | 0 < lam}) := by
  rw [← show ((fun q_s : Unit → S → ℝ ↦ ∑ a : Unit, expect (q_s a) z) ''
      {q_s | (∀ a : Unit, IsProbDist (q_s a) ∧ AbsCont (q_s a) p) ∧
        ∑ a : Unit, klDivDist (q_s a) p ≤ (Fintype.card Unit : ℝ) * δ}) =
      (fun q : S → ℝ ↦ expect q z) '' klLocalSet p δ by
    ext y; simp only [Set.mem_image, Set.mem_ofPred, Fintype.univ_punit, Finset.sum_singleton,
      Fintype.card_unit, Nat.cast_one, one_mul, mem_klLocalSet_iff]
    exact ⟨fun ⟨q_s, ⟨h1, h2⟩, hy⟩ ↦ ⟨q_s (), ⟨(h1 ()).1, (h1 ()).2, h2⟩, hy⟩,
      fun ⟨q, ⟨h1, h2, h3⟩, hy⟩ ↦ ⟨fun _ ↦ q, ⟨fun _ ↦ ⟨h1, h2⟩, h3⟩, hy⟩⟩,
    s_rec_kl_dual_core (A := Unit) (p := fun _ ↦ p) (fun _ ↦ hp) (fun _ ↦ z) hδ]; simp

/-- Local KL worst-case expectation duality over `{λ | 0 ≤ λ}` with `klDualObj`. -/
theorem klLocalSet_dual [Fintype S] {p : S → ℝ} (hp : IsProbDist p) {δ : ℝ} (hδ : 0 < δ)
    (z : S → ℝ) :
    sInf ((fun q : S → ℝ ↦ expect q z) '' klLocalSet p δ) =
      sSup (klDualObj p z δ '' {lam : ℝ | 0 ≤ lam}) := by
  rw [klLocalSet_dual_pos hp hδ z, ← sSup_klDualObj_nonneg_eq_sSup_pos hp z hδ.le]

/-- SA-rectangular KL fixed-policy Bellman duality on `saPolicyBellmanOp` over `{λ_a | 0 ≤ λ_a}`. -/
theorem saPolicyBellmanOp_klLocalSet_dual [Fintype S] [Fintype A] {P : S → A → S → ℝ}
    (hP : IsTransitionKernel P) {δ : ℝ} (hδ : 0 < δ) (r : S → A → S → ℝ) (γ : ℝ)
    (π : S → A → ℝ) (v : S → ℝ) (s : S) :
    saPolicyBellmanOp (fun s' a ↦ klLocalSet (P s' a) δ) r γ π v s =
      ∑ a : A, π s a *
        sSup (klDualObj (P s a) (stagePayoff r γ v s a) δ '' {lam : ℝ | 0 ≤ lam}) := by
  rw [saPolicyBellmanOp_apply]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [klLocalSet_dual (isTransitionKernel_iff.mp hP s a) hδ]

/-- SA-rectangular KL fixed-policy Bellman duality on `saPolicyBellmanOp` over `{λ_a | 0 < λ_a}`. -/
theorem saPolicyBellmanOp_klLocalSet_dual_pos [Fintype S] [Fintype A] {P : S → A → S → ℝ}
    (hP : IsTransitionKernel P) {δ : ℝ} (hδ : 0 < δ) (r : S → A → S → ℝ) (γ : ℝ)
    (π : S → A → ℝ) (v : S → ℝ) (s : S) :
    saPolicyBellmanOp (fun s' a ↦ klLocalSet (P s' a) δ) r γ π v s =
      ∑ a : A, π s a * sSup ((fun lam : ℝ ↦ -lam * δ - lam * Real.log (expect (P s a)
        (fun x ↦ Real.exp (-stagePayoff r γ v s a x / lam)))) '' {lam : ℝ | 0 < lam}) := by
  rw [saPolicyBellmanOp_apply]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [klLocalSet_dual_pos (isTransitionKernel_iff.mp hP s a) hδ]

/-- SA-rectangular KL fixed-policy Bellman dual representation over `{λ_a | 0 ≤ λ_a}` with
`klDualObj`. -/
theorem lem_sa_rec_kl_dual [Fintype S] [Fintype A] {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    {δ : ℝ} (hδ : 0 < δ) (r : S → A → S → ℝ) (γ : ℝ) {π : S → A → ℝ} (hπ : IsStationaryPolicy π)
    (v : S → ℝ) (s : S) :
    sPolicyBellmanOp (klSASet P δ) r γ π v s =
      ∑ a : A, π s a *
        sSup (klDualObj (P s a) (stagePayoff r γ v s a) δ '' {lam : ℝ | 0 ≤ lam}) := by
  rw [klSASet_eq_saLift, sPolicyBellmanOp_saLift
    (fun s' a ↦ ⟨P s' a, center_mem_klLocalSet (isTransitionKernel_iff.mp hP s' a) hδ.le⟩)
    (fun _ _ _ hq ↦ (mem_klLocalSet_iff.mp hq).1) r γ hπ v]
  exact saPolicyBellmanOp_klLocalSet_dual hP hδ r γ π v s

/-- Positive-multiplier SA-rectangular KL fixed-policy Bellman dual representation on
`{λ_a | 0 < λ_a}`. -/
theorem lem_sa_rec_kl_dual_pos [Fintype S] [Fintype A] {P : S → A → S → ℝ}
    (hP : IsTransitionKernel P) {δ : ℝ} (hδ : 0 < δ) (r : S → A → S → ℝ) (γ : ℝ)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (v : S → ℝ) (s : S) :
    sPolicyBellmanOp (klSASet P δ) r γ π v s =
      ∑ a : A, π s a * sSup ((fun lam : ℝ ↦ -lam * δ - lam * Real.log (expect (P s a)
        (fun x ↦ Real.exp (-stagePayoff r γ v s a x / lam)))) '' {lam : ℝ | 0 < lam}) := by
  rw [klSASet_eq_saLift, sPolicyBellmanOp_saLift
    (fun s' a ↦ ⟨P s' a, center_mem_klLocalSet (isTransitionKernel_iff.mp hP s' a) hδ.le⟩)
    (fun _ _ _ hq ↦ (mem_klLocalSet_iff.mp hq).1) r γ hπ v]
  exact saPolicyBellmanOp_klLocalSet_dual_pos hP hδ r γ π v s

/-- S-rectangular KL fixed-policy Bellman dual representation over `{λ | 0 < λ}` under the coupled
statewise KL budget `|A| δ`. -/
theorem lem_s_rec_kl_dual [Fintype S] [Fintype A] {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    {δ : ℝ} (hδ : 0 < δ) (r : S → A → S → ℝ) (γ : ℝ) {π : S → A → ℝ} (hπ : IsStationaryPolicy π)
    (v : S → ℝ) (s : S) :
    sPolicyBellmanOp (klSSet P δ) r γ π v s =
      sSup ((fun lam : ℝ ↦ -lam * (Fintype.card A : ℝ) * δ - lam * ∑ a : A,
        Real.log (expect (P s a) (fun x ↦ Real.exp (-(π s a * stagePayoff r γ v s a x) / lam)))) ''
        {lam : ℝ | 0 < lam}) := by
  have hA : Nonempty A := (isStationaryPolicy_iff.mp hπ s).nonempty
  rw [sPolicyBellmanOp_apply, ← s_rec_kl_dual_core (fun a ↦ isTransitionKernel_iff.mp hP s a)
    (fun a x ↦ π s a * stagePayoff r γ v s a x) hδ]
  congr 1; ext y; simp only [Set.mem_image, mem_klSSet_iff, Set.mem_ofPred]
  exact exists_congr fun q_s ↦ and_congr_right fun _ ↦ by
    rw [Finset.sum_congr rfl fun a _ ↦ (expect_smul (q_s a) (π s a) (stagePayoff r γ v s a)).symm]
    rfl

end DualKL

end Papers.arxiv_2609_32727
