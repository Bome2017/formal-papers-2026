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

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv


/-!
# `f_k`-Divergence Robust Bellman Dual Forms

This module formalizes the fixed-policy robust Bellman dual representations for SA- and
S-rectangular `f_k`-divergence uncertainty sets from Appendix B of `arXiv:2609.32727v1`:

- **Lemmas 7 and 8 (`lem_sa_rec_fk_dual`, `lem_s_rec_fk_dual`)**: SA- and S-rectangular
  `f_k`-divergence fixed-policy Bellman duality with conjugate exponent `k^* = k / (k - 1)`.

## Main declarations

- `Papers.arxiv_2609_32727.fkLocalSet_dual`,
  `Papers.arxiv_2609_32727.saPolicyBellmanOp_fkLocalSet_dual`,
  `Papers.arxiv_2609_32727.lem_sa_rec_fk_dual`,
  `Papers.arxiv_2609_32727.lem_s_rec_fk_dual`

## Source correspondence

- `appendices/NotationsAndDualForms.tex` (`arXiv:2609.32727v1`):
  - `\label{lem:sa-rec-fk-dual}`: `lem_sa_rec_fk_dual`.
  - `\label{lem:s-rec-fk-dual}`: `lem_s_rec_fk_dual`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_32727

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


/-! ### 1. Lemmas 7 and 8: SA- and S-Rectangular `f_k`-Divergence Dual Forms -/

section DualFk

variable {S A : Type*}

private lemma holderConjugate_fk {k : ℝ} (hk : 1 < k) :
    Real.HolderConjugate k (k / (k - 1)) := by
  rw [Real.holderConjugate_iff]
  refine ⟨hk, ?_⟩
  have hk0 : k ≠ 0 := by linarith
  have hk1 : k - 1 ≠ 0 := by linarith
  field_simp; ring

private lemma hasDerivAt_max_zero_rpow {p : ℝ} (hp : 1 < p) (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ max x 0 ^ p) (p * max r 0 ^ (p - 1)) r := by
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · have hev : (fun x : ℝ ↦ max x 0 ^ p) =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hr_neg] with x (hx : x < 0)
      rw [max_eq_right hx.le, Real.zero_rpow (by linarith)]
    rw [max_eq_right hr_neg.le, Real.zero_rpow (by linarith), mul_zero]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, Real.zero_rpow (by linarith : p - 1 ≠ 0), mul_zero,
      hasDerivAt_iff_tendsto_slope_zero]
    have hcont : Continuous (fun t : ℝ ↦ |t| ^ (p - 1)) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
    have htend0 : Tendsto (fun t : ℝ ↦ |t| ^ (p - 1)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow (by linarith : p - 1 ≠ 0)] using hcont.tendsto 0
    refine (squeeze_zero_norm (fun t : ℝ ↦ ?_) htend0).mono_left nhdsWithin_le_nhds
    simp only [smul_eq_mul, zero_add, max_self, Real.zero_rpow (by linarith : p ≠ 0), sub_zero,
      Real.norm_eq_abs]
    rcases le_or_gt t 0 with ht_np | ht_pos
    · rw [max_eq_right ht_np, Real.zero_rpow (by linarith), mul_zero, abs_zero]
      exact Real.rpow_nonneg (abs_nonneg t) _
    · rw [max_eq_left ht_pos.le, abs_of_pos (mul_pos (inv_pos.mpr ht_pos)
        (Real.rpow_pos_of_pos ht_pos p)), abs_of_pos ht_pos,
        Real.rpow_sub_one ht_pos.ne', div_eq_inv_mul]
  · have hev : (fun x : ℝ ↦ max x 0 ^ p) =ᶠ[𝓝 r] fun x ↦ x ^ p := by
      filter_upwards [Ioi_mem_nhds hr_pos] with x (hx : 0 < x)
      rw [max_eq_left hx.le]
    rw [max_eq_left hr_pos.le]
    exact (Real.hasDerivAt_rpow_const (p := p) (Or.inl hr_pos.ne')).congr_of_eventuallyEq hev

private lemma fkDivDist_eq_of_absCont [Fintype S] (k : ℝ) {q p : S → ℝ}
    (hq : IsProbDist q) (hp : IsProbDist p) (hac : AbsCont q p)
    [DecidablePred fun x : S ↦ 0 < p x] :
    fkDivDist k q p =
      ((∑ x ∈ Finset.univ.filter (fun x ↦ 0 < p x), p x * (q x / p x) ^ k) - 1) /
        (k * (k - 1)) := by
  let S_pos := Finset.univ.filter (fun x : S ↦ 0 < p x)
  have hp_out : ∀ x ∉ S_pos, p x = 0 := fun x hx ↦
    le_antisymm (not_lt.mp fun hpos ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpos⟩))
      (hp.nonneg x)
  have hq_sum : ∑ x ∈ S_pos, q x = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ _) (fun x _ hx ↦ hac x (hp_out x hx)), hq.sum_eq_one]
  have hp_sum : ∑ x ∈ S_pos, p x = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ _) (fun x _ hx ↦ hp_out x hx), hp.sum_eq_one]
  rw [fkDivDist_eq_sum_filter]
  have hterm : ∀ x ∈ S_pos, p x * fkGen k (q x / p x) =
      (p x * (q x / p x) ^ k - k * q x + (k - 1) * p x) / (k * (k - 1)) := fun x hx ↦ by
    have hpx : 0 < p x := (Finset.mem_filter.mp hx).2
    rw [fkGen_def, ← mul_div_assoc]; congr 1; field_simp [hpx.ne']; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]; congr 1
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hq_sum, hp_sum]
  ring

private lemma s_rec_fk_dual_core [Fintype S] [Fintype A] [Nonempty A]
    {k δ : ℝ} (hk : 1 < k) (hδ : 0 < δ)
    {p : A → S → ℝ} (hp : ∀ a, IsProbDist (p a)) (w : A → S → ℝ) :
    let ks := k / (k - 1)
    sInf ((fun q_s : A → S → ℝ ↦ ∑ a : A, expect (q_s a) (w a)) ''
      {q_s | (∀ a, IsProbDist (q_s a) ∧ AbsCont (q_s a) (p a)) ∧
        ∑ a : A, fkDivDist k (q_s a) (p a) ≤ (Fintype.card A : ℝ) * δ}) =
      sSup ((fun θ : A → ℝ ↦ (∑ a : A, θ a) -
        (Fintype.card A : ℝ) ^ (1 / k) * (1 + k * (k - 1) * δ) ^ (1 / k) *
          (∑ a : A, expect (p a) (fun x ↦ max (θ a - w a x) 0 ^ ks)) ^ (1 / ks)) ''
        Set.univ) := by
  classical
  intro ks
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k - 1 := by linarith
  have hks_gt1 : 1 < ks := by dsimp only [ks]; rw [one_lt_div hk1]; linarith
  have hks_pos : 0 < ks := by linarith
  have hks_sub1 : ks - 1 = 1 / (k - 1) := by dsimp only [ks]; field_simp [hk1.ne']; ring
  have hinv_sum : 1 / k + 1 / ks = 1 := by dsimp only [ks]; field_simp [hk0.ne', hk1.ne']; ring
  have hconj : Real.HolderConjugate k ks := holderConjugate_fk hk
  let U : Set (A → S → ℝ) := {q_s | (∀ a, IsProbDist (q_s a) ∧ AbsCont (q_s a) (p a)) ∧
    ∑ a : A, fkDivDist k (q_s a) (p a) ≤ (Fintype.card A : ℝ) * δ}
  let c : ℝ := (Fintype.card A : ℝ) ^ (1 / k) * (1 + k * (k - 1) * δ) ^ (1 / k)
  have hcard_pos : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hkkδ_pos : 0 < k * (k - 1) * δ := mul_pos (mul_pos hk0 hk1) hδ
  have hc_pow : c ^ k = (Fintype.card A : ℝ) * (1 + k * (k - 1) * δ) := by
    dsimp only [c]
    rw [Real.mul_rpow (Real.rpow_nonneg hcard_pos.le _) (Real.rpow_nonneg (by linarith) _),
      ← Real.rpow_mul hcard_pos.le, ← Real.rpow_mul (by linarith),
      one_div_mul_cancel hk0.ne', Real.rpow_one, Real.rpow_one]
  have hc_gt : (Fintype.card A : ℝ) ^ (1 / k) < c := by
    dsimp only [c]
    have hgt1 : 1 < (1 + k * (k - 1) * δ) ^ (1 / k) :=
      Real.one_lt_rpow (by linarith) (by positivity)
    nlinarith [Real.rpow_pos_of_pos hcard_pos (1 / k)]
  have hc_pos : 0 < c := lt_trans (Real.rpow_pos_of_pos hcard_pos _) hc_gt
  let B : (A → ℝ) → ℝ := fun θ ↦ ∑ a : A, expect (p a) (fun x ↦ max (θ a - w a x) 0 ^ ks)
  let f : (A → ℝ) → ℝ := fun θ ↦ (∑ a : A, θ a) - c * B θ ^ (1 / ks)
  have hB_nn : ∀ θ : A → ℝ, 0 ≤ B θ := fun θ ↦
    Finset.sum_nonneg fun a _ ↦ by
      rw [expect_def]
      exact Finset.sum_nonneg fun x _ ↦
        mul_nonneg ((hp a).nonneg x) (Real.rpow_nonneg (le_max_right _ _) _)
  let S_pos : A → Finset S := fun a ↦ Finset.univ.filter (fun x : S ↦ 0 < p a x)
  have hfk_iff : ∀ q_s : A → S → ℝ, (∀ a, IsProbDist (q_s a) ∧ AbsCont (q_s a) (p a)) →
      (∑ a : A, fkDivDist k (q_s a) (p a) ≤ (Fintype.card A : ℝ) * δ ↔
        ∑ a : A, ∑ x ∈ S_pos a, p a x * (q_s a x / p a x) ^ k ≤ c ^ k) := fun q_s hq ↦ by
    have ha_eq : ∀ a : A, fkDivDist k (q_s a) (p a) =
        ((∑ x ∈ S_pos a, p a x * (q_s a x / p a x) ^ k) - 1) / (k * (k - 1)) :=
      fun a ↦ fkDivDist_eq_of_absCont k (hq a).1 (hp a) (hq a).2
    simp_rw [ha_eq, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, div_le_iff₀ (mul_pos hk0 hk1), hc_pow]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hp_mem : p ∈ U := ⟨fun a ↦ ⟨hp a, absCont_refl _⟩, by
    simp only [fkDivDist_self, Finset.sum_const_zero]; positivity⟩
  have hweak : ∀ (θ : A → ℝ), ∀ q_s ∈ U, f θ ≤ ∑ a : A, expect (q_s a) (w a) := by
    intro θ q_s hq
    let g1 : A × S → ℝ := fun ax ↦
      if 0 < p ax.1 ax.2 then p ax.1 ax.2 ^ (1 / k) * (q_s ax.1 ax.2 / p ax.1 ax.2) else 0
    let g2 : A × S → ℝ := fun ax ↦ p ax.1 ax.2 ^ (1 / ks) * max (θ ax.1 - w ax.1 ax.2) 0
    have hg1_nn : ∀ ax ∈ (Finset.univ : Finset (A × S)), 0 ≤ g1 ax := fun ax _ ↦ by
      dsimp only [g1]; split_ifs with hpx
      · exact mul_nonneg (Real.rpow_nonneg hpx.le _) (div_nonneg ((hq.1 ax.1).1.nonneg _) hpx.le)
      · exact le_rfl
    have hg2_nn : ∀ ax ∈ (Finset.univ : Finset (A × S)), 0 ≤ g2 ax := fun ax _ ↦
      mul_nonneg (Real.rpow_nonneg ((hp ax.1).nonneg _) _) (le_max_right _ _)
    have hdiff_le : (∑ a : A, θ a) - (∑ a : A, expect (q_s a) (w a)) ≤
        ∑ ax : A × S, g1 ax * g2 ax := by
      rw [← Finset.sum_sub_distrib, Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      have hq_out : ∀ x ∉ S_pos a, q_s a x = 0 := fun x hx ↦
        (hq.1 a).2 x (le_antisymm (not_lt.mp fun hpos ↦
          hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpos⟩)) ((hp a).nonneg x))
      have hsub_eq : θ a - expect (q_s a) (w a) = ∑ x ∈ S_pos a, q_s a x * (θ a - w a x) := by
        have hθa : θ a = ∑ x ∈ S_pos a, q_s a x * θ a := by
          rw [← Finset.sum_mul, Finset.sum_subset (Finset.subset_univ _)
            (fun x _ hx ↦ hq_out x hx), (hq.1 a).1.sum_eq_one, one_mul]
        have hexp : expect (q_s a) (w a) = ∑ x ∈ S_pos a, q_s a x * w a x := by
          rw [expect_def, ← Finset.sum_subset (Finset.subset_univ (S_pos a))
            fun x _ hx ↦ by simp [hq_out x hx]]
        rw [hexp]
        nth_rw 1 [hθa]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hrhs_eq : (∑ x : S, g1 (a, x) * g2 (a, x)) =
          ∑ x ∈ S_pos a, p a x * (q_s a x / p a x) * max (θ a - w a x) 0 := by
        dsimp only [S_pos]; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        dsimp only [g1, g2]; split_ifs with hpx
        · have hp_sp : p a x ^ (1 / k) * p a x ^ (1 / ks) = p a x := by
            rw [← Real.rpow_add hpx, hinv_sum, Real.rpow_one]
          linarith [show p a x ^ (1 / k) * (q_s a x / p a x) *
            (p a x ^ (1 / ks) * max (θ a - w a x) 0) =
            (p a x ^ (1 / k) * p a x ^ (1 / ks)) * (q_s a x / p a x) * max (θ a - w a x) 0 by ring,
            congrArg (fun t ↦ t * (q_s a x / p a x) * max (θ a - w a x) 0) hp_sp]
        · ring
      rw [hsub_eq, hrhs_eq]
      refine Finset.sum_le_sum fun x hx ↦ ?_
      rw [mul_div_cancel₀ _ (Finset.mem_filter.mp hx).2.ne']
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) ((hq.1 a).1.nonneg x)
    have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hconj hg1_nn hg2_nn
    have hg1_sum : (∑ ax : A × S, g1 ax ^ k) ≤ c ^ k := by
      rw [Fintype.sum_prod_type]
      have ha_g1 : ∀ a : A, (∑ x : S, g1 (a, x) ^ k) =
          ∑ x ∈ S_pos a, p a x * (q_s a x / p a x) ^ k := fun a ↦ by
        dsimp only [S_pos]; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        dsimp only [g1]; split_ifs with hpx
        · rw [Real.mul_rpow (Real.rpow_nonneg hpx.le _) (div_nonneg ((hq.1 a).1.nonneg x) hpx.le),
            ← Real.rpow_mul hpx.le, one_div_mul_cancel hk0.ne', Real.rpow_one]
        · exact Real.zero_rpow hk0.ne'
      simp_rw [ha_g1]; exact (hfk_iff q_s hq.1).mp hq.2
    have hg2_sum : (∑ ax : A × S, g2 ax ^ ks) = B θ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [expect_def]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [g2]
      rw [Real.mul_rpow (Real.rpow_nonneg ((hp a).nonneg x) _) (le_max_right _ _),
        ← Real.rpow_mul ((hp a).nonneg x), one_div_mul_cancel hks_pos.ne', Real.rpow_one]
    have hg1_rpow : (∑ ax : A × S, g1 ax ^ k) ^ (1 / k) ≤ c := by
      calc
        _ ≤ (c ^ k) ^ (1 / k) := Real.rpow_le_rpow (Finset.sum_nonneg fun ax _ ↦
            Real.rpow_nonneg (hg1_nn ax (Finset.mem_univ ax)) _) hg1_sum (by positivity)
        _ = c := by rw [← Real.rpow_mul hc_pos.le, mul_one_div_cancel hk0.ne', Real.rpow_one]
    rw [hg2_sum] at hholder
    have hprod_le := hholder.trans (mul_le_mul_of_nonneg_right hg1_rpow
      (Real.rpow_nonneg (hB_nn θ) _))
    dsimp only [f]; linarith
  have hbdd_U : BddBelow ((fun q_s : A → S → ℝ ↦ ∑ a : A, expect (q_s a) (w a)) '' U) :=
    ⟨f 0, by rintro _ ⟨q_s, hq, rfl⟩; exact hweak 0 q_s hq⟩
  have hbdd_f : BddAbove (f '' Set.univ) :=
    ⟨∑ a : A, expect (p a) (w a), by rintro _ ⟨θ, -, rfl⟩; exact hweak θ p hp_mem⟩
  apply le_antisymm
  · have hS_ne : ∀ a : A, (S_pos a).Nonempty := fun a ↦
      let ⟨x, hx⟩ := (hp a).exists_pos; ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
    let L : A → ℝ := fun a ↦ (S_pos a).inf' (hS_ne a) (w a)
    let M : A → ℝ := fun a ↦ (S_pos a).sup' (hS_ne a) (w a)
    have hL_le_M : ∀ a : A, L a ≤ M a := fun a ↦
      let ⟨x, hx⟩ := hS_ne a; (Finset.inf'_le (w a) hx).trans (Finset.le_sup' (w a) hx)
    let gap_c := c - (Fintype.card A : ℝ) ^ (1 / k)
    have hgap_pos : 0 < gap_c := sub_pos.mpr hc_gt
    let R := (∑ a : A, (M a - L a)) / gap_c
    have hR_nn : 0 ≤ R :=
      div_nonneg (Finset.sum_nonneg fun a _ ↦ sub_nonneg.mpr (hL_le_M a)) hgap_pos.le
    let X : Set (A → ℝ) := Set.univ.pi fun a : A ↦ Set.Icc (L a) (M a + R)
    have hL_mem_X : L ∈ X := fun a _ ↦ ⟨le_rfl, (hL_le_M a).trans (by linarith)⟩
    have hf_cont : Continuous f := by
      refine (continuous_sum_finset Finset.univ fun a _ ↦ continuous_apply a).sub
        (continuous_const.mul (Continuous.rpow_const ?_ fun _ ↦ Or.inr (by positivity)))
      refine continuous_sum_finset Finset.univ fun a _ ↦ ?_
      simp only [expect_def]
      exact continuous_sum_finset Finset.univ fun x _ ↦ continuous_const.mul
        ((((continuous_apply a).sub continuous_const).max continuous_const).rpow_const
          fun _ ↦ Or.inr hks_pos.le)
    obtain ⟨θ_star, hθ_X, hθ_max_X⟩ :=
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).exists_isMaxOn ⟨L, hL_mem_X⟩ hf_cont.continuousOn
    have hBL : B L = 0 := Finset.sum_eq_zero fun a _ ↦ by
      rw [expect_def]; refine Finset.sum_eq_zero fun x _ ↦ ?_
      rcases eq_or_lt_of_le ((hp a).nonneg x) with hp0 | hpx
      · simp [← hp0]
      · rw [max_eq_right (sub_nonpos.mpr (Finset.inf'_le (w a)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpx⟩))), Real.zero_rpow hks_pos.ne', mul_zero]
    have hfL : f L = ∑ a : A, L a := by
      dsimp only [f]; rw [hBL, Real.zero_rpow (one_div_ne_zero hks_pos.ne'), mul_zero, sub_zero]
    have hθ_global : ∀ θ : A → ℝ, f θ ≤ f θ_star := fun θ ↦ by
      let θ' : A → ℝ := fun a ↦ max (θ a) (L a)
      have hB_eq : B θ' = B θ := Finset.sum_congr rfl fun a _ ↦ by
        rw [expect_def, expect_def]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rcases eq_or_lt_of_le ((hp a).nonneg x) with hp0 | hpx
        · simp [← hp0]
        · have hxm : x ∈ S_pos a := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpx⟩
          have hLw := Finset.inf'_le (w a) hxm
          dsimp only [θ']; rcases le_or_gt (θ a) (L a) with hle | hgt
          · rw [max_eq_right hle, max_eq_right (sub_nonpos.mpr hLw),
              max_eq_right (sub_nonpos.mpr (hle.trans hLw))]
          · rw [max_eq_left hgt.le]
      have hf_le : f θ ≤ f θ' := by
        dsimp only [f]; rw [hB_eq]
        linarith [Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ le_max_left (θ a) (L a)]
      rcases lt_or_ge (f θ') (f L) with hlt_L | hge_L
      · exact hf_le.trans (hlt_L.le.trans (isMaxOn_iff.mp hθ_max_X L hL_mem_X))
      · refine hf_le.trans (isMaxOn_iff.mp hθ_max_X θ' fun a _ ↦ ⟨le_max_right _ _, ?_⟩)
        let u : A → ℝ := fun b ↦ max (θ' b - M b) 0
        have hu_le_B : (∑ b : A, u b ^ ks) ≤ B θ' := Finset.sum_le_sum fun b _ ↦ by
          rw [← expect_const (hp b) (u b ^ ks), expect_def, expect_def]
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rcases eq_or_lt_of_le ((hp b).nonneg x) with hp0 | hpx
          · simp [← hp0]
          · have hxm : x ∈ S_pos b := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpx⟩
            have hwM := Finset.le_sup' (w b) hxm
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_max_right _ _)
              (max_le_max_right 0 (by linarith)) hks_pos.le) hpx.le
        let U_norm := (∑ b : A, u b ^ ks) ^ (1 / ks)
        have hu_sum_le : (∑ b : A, u b) ≤ (Fintype.card A : ℝ) ^ (1 / k) * U_norm := by
          simpa [U_norm] using Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
            (f := fun _ : A ↦ (1 : ℝ)) (g := u) hconj (fun _ _ ↦ zero_le_one)
            (fun _ _ ↦ le_max_right _ _)
        have hU_le_B : U_norm ≤ B θ' ^ (1 / ks) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (le_max_right _ _) _)
            hu_le_B (by positivity)
        have hθ'_sum : (∑ b : A, θ' b) ≤ (∑ b : A, M b) + ∑ b : A, u b := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun b _ ↦ by dsimp only [u]; linarith [le_max_left (θ' b - M b) 0]
        have hfθ'_ub : f θ' ≤ (∑ b : A, M b) - gap_c * U_norm := by
          dsimp only [f, gap_c]; nlinarith [mul_le_mul_of_nonneg_left hU_le_B hc_pos.le]
        have hU_le_R : U_norm ≤ R := by
          rw [le_div_iff₀ hgap_pos, Finset.sum_sub_distrib]; linarith [hge_L, hfL, hfθ'_ub]
        have hua_le : u a ≤ U_norm := by
          calc
            u a = (u a ^ ks) ^ (1 / ks) := by
              rw [← Real.rpow_mul (le_max_right _ _), mul_one_div_cancel hks_pos.ne', Real.rpow_one]
            _ ≤ U_norm := Real.rpow_le_rpow (Real.rpow_nonneg (le_max_right _ _) _)
                (Finset.single_le_sum (f := fun b ↦ u b ^ ks)
                  (fun _ _ ↦ Real.rpow_nonneg (le_max_right _ _) _)
                  (Finset.mem_univ a)) (by positivity)
        have hθ'a : θ' a ≤ M a + u a := by dsimp only [u]; linarith [le_max_left (θ' a - M a) 0]
        linarith
    rcases eq_or_lt_of_le (hB_nn θ_star) with hB0 | hB_pos
    · have hθ_eq_L : θ_star = L := by
        ext a
        obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := Finset.exists_mem_eq_inf' (hS_ne a) (w a)
        have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ by
          rw [expect_def]
          exact Finset.sum_nonneg fun x _ ↦
            mul_nonneg ((hp b).nonneg x) (Real.rpow_nonneg (le_max_right _ _) _)).mp
          hB0.symm a (Finset.mem_univ a)
        rw [expect_def] at ha0
        have hx0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
          mul_nonneg ((hp a).nonneg x) (Real.rpow_nonneg (le_max_right _ _) _)).mp ha0 x₀
            (Finset.mem_univ x₀)
        have hr0 := (mul_eq_zero.mp hx0).resolve_left (Finset.mem_filter.mp hx₀_mem).2.ne'
        have hm0 : max (θ_star a - w a x₀) 0 = 0 := by
          by_contra hne
          exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (le_max_right _ _) (Ne.symm hne)) ks).ne' hr0
        have hle : θ_star a ≤ L a := by
          change θ_star a ≤ (S_pos a).inf' (hS_ne a) (w a)
          linarith [le_max_left (θ_star a - w a x₀) 0]
        exact le_antisymm hle (hθ_X a (Set.mem_univ a)).1
      let S_min : A → Finset S := fun a ↦ (S_pos a).filter (fun x ↦ w a x = L a)
      let mass : A → ℝ := fun a ↦ ∑ x ∈ S_min a, p a x
      have hmass_pos : ∀ a : A, 0 < mass a := fun a ↦ by
        obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := Finset.exists_mem_eq_inf' (hS_ne a) (w a)
        exact lt_of_lt_of_le (Finset.mem_filter.mp hx₀_mem).2
          (Finset.single_le_sum (fun x _ ↦ (hp a).nonneg x)
            (Finset.mem_filter.mpr ⟨hx₀_mem, hx₀_eq.symm⟩))
      let u : A → ℝ := fun a ↦ mass a ^ (1 - k)
      have hu_pos : ∀ a : A, 0 < u a := fun a ↦ Real.rpow_pos_of_pos (hmass_pos a) _
      let Gaps := Finset.univ.filter (fun ax : A × S ↦ 0 < p ax.1 ax.2 ∧ L ax.1 < w ax.1 ax.2)
      obtain ⟨t, ht_pos, ht_small⟩ : ∃ t : ℝ, 0 < t ∧
          ∀ a : A, ∀ x ∈ S_pos a, w a x ≠ L a → t * u a ≤ w a x - L a := by
        by_cases hG : Gaps.Nonempty
        · refine ⟨Gaps.inf' hG (fun ax ↦ (w ax.1 ax.2 - L ax.1) / u ax.1),
            (Finset.lt_inf'_iff hG).mpr fun ax hax ↦
              div_pos (sub_pos.mpr (Finset.mem_filter.mp hax).2.2) (hu_pos ax.1),
            fun a x hx hne ↦ ?_⟩
          have hmem : (a, x) ∈ Gaps := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hx).2, lt_of_le_of_ne (Finset.inf'_le (w a) hx) (Ne.symm hne)⟩
          exact (le_div_iff₀ (hu_pos a)).mp
            (Finset.inf'_le (fun ax : A × S ↦ (w ax.1 ax.2 - L ax.1) / u ax.1) hmem)
        · rw [Finset.not_nonempty_iff_eq_empty] at hG
          refine ⟨1, zero_lt_one, fun a x hx hne ↦ ?_⟩
          have hmem : (a, x) ∈ Gaps := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hx).2, lt_of_le_of_ne (Finset.inf'_le (w a) hx) (Ne.symm hne)⟩
          rw [hG] at hmem; exact absurd hmem (Finset.notMem_empty _)
      have hB_t : B (fun a ↦ L a + t * u a) = t ^ ks * ∑ a : A, mass a * u a ^ ks := by
        dsimp only [B]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [expect_def, ← Finset.sum_subset (Finset.subset_univ (S_pos a)) fun x _ hx ↦ by
          have hp0 : p a x = 0 := le_antisymm
            (not_lt.mp fun hpos ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpos⟩))
            ((hp a).nonneg x)
          simp [hp0]]
        have hterm : ∀ x ∈ S_pos a, p a x * max (L a + t * u a - w a x) 0 ^ ks =
            if w a x = L a then p a x * (t * u a) ^ ks else 0 := fun x hx ↦ by
          by_cases hwx : w a x = L a
          · rw [ite_eq_left hwx, hwx, show L a + t * u a - L a = t * u a by ring,
              max_eq_left (mul_pos ht_pos (hu_pos a)).le]
          · rw [ite_eq_right hwx, max_eq_right (by linarith [ht_small a x hx hwx]),
              Real.zero_rpow hks_pos.ne', mul_zero]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
          show (S_pos a).filter (fun x ↦ w a x = L a) = S_min a from rfl,
          ← Finset.sum_mul, Real.mul_rpow ht_pos.le (hu_pos a).le]
        dsimp only [mass]; ring
      have hf_t := hθ_global (fun a ↦ L a + t * u a)
      rw [hθ_eq_L, hfL] at hf_t; dsimp only [f] at hf_t
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hB_t,
        Real.mul_rpow (Real.rpow_nonneg ht_pos.le _) (Finset.sum_nonneg fun a _ ↦
          mul_nonneg (hmass_pos a).le (Real.rpow_nonneg (hu_pos a).le _)),
        ← Real.rpow_mul ht_pos.le, mul_one_div_cancel hks_pos.ne', Real.rpow_one] at hf_t
      have hdir : (∑ a : A, u a) ≤ c * (∑ a : A, mass a * u a ^ ks) ^ (1 / ks) :=
        le_of_mul_le_mul_left (by linarith) ht_pos
      have hmu_eq : ∀ a : A, mass a * u a ^ ks = u a := fun a ↦ by
        dsimp only [u]
        rw [← Real.rpow_mul (hmass_pos a).le,
          show (1 - k) * ks = -k by dsimp only [ks]; field_simp [hk1.ne']; ring,
          ← Real.rpow_one_add' (hmass_pos a).le (by linarith)]
        ring_nf
      simp_rw [hmu_eq] at hdir
      let M_sum := ∑ a : A, u a
      have hM_pos : 0 < M_sum := Finset.sum_pos (fun a _ ↦ hu_pos a) Finset.univ_nonempty
      have hM_le_ck : M_sum ≤ c ^ k := by
        have h1k : M_sum ^ (1 / k) ≤ c := by
          have heq : M_sum = M_sum ^ (1 / k) * M_sum ^ (1 / ks) := by
            rw [← Real.rpow_add hM_pos, hinv_sum, Real.rpow_one]
          exact le_of_mul_le_mul_right (by linarith) (Real.rpow_pos_of_pos hM_pos (1 / ks))
        calc
          M_sum = (M_sum ^ (1 / k)) ^ k := by
            rw [← Real.rpow_mul hM_pos.le, one_div_mul_cancel hk0.ne', Real.rpow_one]
          _ ≤ c ^ k := Real.rpow_le_rpow (Real.rpow_nonneg hM_pos.le _) h1k hk0.le
      let q_star : A → S → ℝ := fun a x ↦ if x ∈ S_min a then p a x / mass a else 0
      have hq_ac_prob : ∀ a : A, IsProbDist (q_star a) ∧ AbsCont (q_star a) (p a) := fun a ↦ by
        have hnn : ∀ x : S, 0 ≤ q_star a x := fun x ↦ by
          dsimp only [q_star]; split_ifs
          · exact div_nonneg ((hp a).nonneg x) (hmass_pos a).le
          · exact le_rfl
        refine ⟨isProbDist_iff.mpr ⟨hnn, ?_⟩, absCont_iff.mpr fun x hx0 ↦ ?_⟩
        · dsimp only [q_star]
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            ← Finset.sum_div, div_self (hmass_pos a).ne']
        · have hnot : x ∉ S_min a := fun hm ↦
            (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2.ne' hx0
          simp [q_star, hnot]
      have hq_mem : q_star ∈ U := by
        refine ⟨hq_ac_prob, (hfk_iff q_star hq_ac_prob).mpr ?_⟩
        have ha_sum : ∀ a : A, (∑ x ∈ S_pos a, p a x * (q_star a x / p a x) ^ k) = u a := fun a ↦ by
          have hterm : ∀ x ∈ S_pos a, p a x * (q_star a x / p a x) ^ k =
              if x ∈ S_min a then p a x * mass a ^ (-k) else 0 := fun x hx ↦ by
            have hpx : 0 < p a x := (Finset.mem_filter.mp hx).2
            dsimp only [q_star]; split_ifs with hxm
            · rw [show p a x / mass a / p a x = (mass a)⁻¹ by field_simp [hpx.ne'],
                Real.inv_rpow (hmass_pos a).le, Real.rpow_neg (hmass_pos a).le]
            · rw [zero_div, Real.zero_rpow hk0.ne', mul_zero]
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (Finset.filter_subset _ _), ← Finset.sum_mul]
          change mass a * mass a ^ (-k) = mass a ^ (1 - k)
          rw [← Real.rpow_one_add' (hmass_pos a).le (by linarith)]; ring_nf
        simp_rw [ha_sum]; exact hM_le_ck
      have hq_val : (∑ a : A, expect (q_star a) (w a)) = f θ_star := by
        rw [hθ_eq_L, hfL]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [expect_def]
        have hterm : ∀ x : S, q_star a x * w a x =
            if x ∈ S_min a then (p a x / mass a) * L a else 0 := fun x ↦ by
          dsimp only [q_star]; split_ifs with hxm
          · rw [(Finset.mem_filter.mp hxm).2]
          · simp
        rw [Finset.sum_congr rfl (fun x _ ↦ hterm x), ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_mul, ← Finset.sum_div,
          div_self (hmass_pos a).ne', one_mul]
      exact (csInf_le hbdd_U ⟨q_star, hq_mem, rfl⟩).trans
        (hq_val.trans_le (le_csSup hbdd_f ⟨θ_star, Set.mem_univ _, rfl⟩))
    · have hfoc : ∀ a : A, c * B θ_star ^ (-1 / k) *
          expect (p a) (fun x ↦ max (θ_star a - w a x) 0 ^ (ks - 1)) = 1 := fun a ↦ by
        let g_a : ℝ → ℝ := fun t ↦ f (Function.update θ_star a (θ_star a + t))
        have hg_max : IsLocalMax g_a 0 := Filter.Eventually.of_forall fun t ↦ by
          simpa [g_a] using hθ_global (Function.update θ_star a (θ_star a + t))
        have hlin_d : HasDerivAt (fun t : ℝ ↦
            ∑ b : A, Function.update θ_star a (θ_star a + t) b) 1 0 := by
          have heq : (fun t : ℝ ↦ ∑ b : A, Function.update θ_star a (θ_star a + t) b) =
              fun t ↦ (∑ b ∈ Finset.univ.erase a, θ_star b) + (θ_star a + t) := by
            ext t
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), Function.update_self,
              Finset.sum_congr rfl fun b hb ↦ Function.update_of_ne (Finset.ne_of_mem_erase hb) _ _,
              add_comm]
          rw [heq]
          simpa using ((hasDerivAt_id' (0 : ℝ)).const_add (θ_star a)).const_add
            (∑ b ∈ Finset.univ.erase a, θ_star b)
        have hBa_d : HasDerivAt (fun t : ℝ ↦ B (Function.update θ_star a (θ_star a + t)))
            (ks * expect (p a) (fun x ↦ max (θ_star a - w a x) 0 ^ (ks - 1))) 0 := by
          have heq : (fun t : ℝ ↦ B (Function.update θ_star a (θ_star a + t))) =
              fun t ↦ (∑ b ∈ Finset.univ.erase a,
                expect (p b) (fun x ↦ max (θ_star b - w b x) 0 ^ ks)) +
                expect (p a) (fun x ↦ max (θ_star a + t - w a x) 0 ^ ks) := by
            ext t; dsimp only [B]
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), Function.update_self]
            have her : ∑ b ∈ Finset.univ.erase a,
                expect (p b) (fun x ↦ max (Function.update θ_star a (θ_star a + t) b - w b x) 0
                  ^ ks) =
                ∑ b ∈ Finset.univ.erase a, expect (p b) (fun x ↦ max (θ_star b - w b x) 0 ^ ks) :=
              Finset.sum_congr rfl fun b hb ↦ by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]
            rw [her, add_comm]
          rw [heq, expect_def, Finset.mul_sum]
          have hsum_d : HasDerivAt (fun t : ℝ ↦ ∑ x : S,
              p a x * max (θ_star a + t - w a x) 0 ^ ks)
              (∑ x : S, ks * (p a x * max (θ_star a - w a x) 0 ^ (ks - 1))) 0 := by
            have hterm_d : ∀ x ∈ (Finset.univ : Finset S),
                HasDerivAt (fun t : ℝ ↦ p a x * max (θ_star a + t - w a x) 0 ^ ks)
                  (ks * (p a x * max (θ_star a - w a x) 0 ^ (ks - 1))) 0 := fun x _ ↦ by
              have hsh : HasDerivAt (fun t : ℝ ↦ (θ_star a - w a x) + t) 1 0 := by
                simpa using (hasDerivAt_id' (0 : ℝ)).const_add (θ_star a - w a x)
              have hcp := (hasDerivAt_max_zero_rpow hks_gt1 ((θ_star a - w a x) + 0)).comp 0 hsh
              have hfn : ((fun u : ℝ ↦ max u 0 ^ ks) ∘ fun t : ℝ ↦ (θ_star a - w a x) + t) =
                  fun t : ℝ ↦ max (θ_star a + t - w a x) 0 ^ ks := by
                ext t; simp [sub_eq_add_neg, add_assoc, add_comm t]
              rw [hfn, add_zero, mul_one] at hcp
              convert hcp.const_mul (p a x) using 1; ring
            have hfn_sum : (fun t : ℝ ↦ ∑ x : S, p a x * max (θ_star a + t - w a x) 0 ^ ks) =
                ∑ x : S, fun t : ℝ ↦ p a x * max (θ_star a + t - w a x) 0 ^ ks := by
              ext t; simp [Finset.sum_apply]
            rw [hfn_sum]
            exact HasDerivAt.sum hterm_d
          simpa [expect_def, Finset.mul_sum] using hsum_d.const_add
            (∑ b ∈ Finset.univ.erase a, expect (p b) (fun x ↦ max (θ_star b - w b x) 0 ^ ks))
        have hB0_eq : B (Function.update θ_star a (θ_star a + 0)) = B θ_star := by simp
        have hB0_ne : B (Function.update θ_star a (θ_star a + 0)) ≠ 0 := by
          rw [hB0_eq]; exact hB_pos.ne'
        have hrpow_d := hBa_d.rpow_const (p := 1 / ks) (Or.inl hB0_ne)
        have hderiv_g : HasDerivAt g_a (1 - c * B θ_star ^ (-1 / k) *
            expect (p a) (fun x ↦ max (θ_star a - w a x) 0 ^ (ks - 1))) 0 := by
          convert hlin_d.sub (hrpow_d.const_mul c) using 1
          rw [hB0_eq, show 1 / ks - 1 = -1 / k by rw [neg_div]; linarith [hinv_sum]]
          field_simp [hks_pos.ne']
        linarith [hg_max.hasDerivAt_eq_zero hderiv_g]
      let q_star : A → S → ℝ := fun a x ↦
        c * B θ_star ^ (-1 / k) * p a x * max (θ_star a - w a x) 0 ^ (ks - 1)
      have hq_ac_prob : ∀ a : A, IsProbDist (q_star a) ∧ AbsCont (q_star a) (p a) := fun a ↦ by
        refine ⟨isProbDist_iff.mpr ⟨fun x ↦ mul_nonneg (mul_nonneg (mul_nonneg hc_pos.le
          (Real.rpow_nonneg hB_pos.le _)) ((hp a).nonneg x))
          (Real.rpow_nonneg (le_max_right _ _) _), ?_⟩,
          absCont_iff.mpr fun x hx0 ↦ by simp [q_star, hx0]⟩
        rw [show (∑ x : S, q_star a x) = c * B θ_star ^ (-1 / k) *
          expect (p a) (fun x ↦ max (θ_star a - w a x) 0 ^ (ks - 1)) by
          dsimp only [q_star]; rw [expect_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring, hfoc a]
      have hq_mem : q_star ∈ U := by
        refine ⟨hq_ac_prob, (hfk_iff q_star hq_ac_prob).mpr ?_⟩
        have ha_k : ∀ a : A, (∑ x ∈ S_pos a, p a x * (q_star a x / p a x) ^ k) =
            c ^ k * (B θ_star)⁻¹ * expect (p a) (fun x ↦ max (θ_star a - w a x) 0 ^ ks) :=
          fun a ↦ by
            rw [expect_def, ← Finset.sum_subset (Finset.subset_univ (S_pos a)) fun x _ hx ↦ by
              have hp0 : p a x = 0 := le_antisymm
                (not_lt.mp fun hpos ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpos⟩))
                ((hp a).nonneg x)
              simp [hp0], Finset.mul_sum]
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hpx : 0 < p a x := (Finset.mem_filter.mp hx).2
            rw [show q_star a x / p a x =
                c * B θ_star ^ (-1 / k) * max (θ_star a - w a x) 0 ^ (ks - 1) by
              dsimp only [q_star]; field_simp [hpx.ne'],
              Real.mul_rpow (mul_nonneg hc_pos.le (Real.rpow_nonneg hB_pos.le _))
                (Real.rpow_nonneg (le_max_right _ _) _),
              Real.mul_rpow hc_pos.le (Real.rpow_nonneg hB_pos.le _),
              ← Real.rpow_mul hB_pos.le, ← Real.rpow_mul (le_max_right _ _),
              show -1 / k * k = -1 by field_simp [hk0.ne'],
              show (ks - 1) * k = ks by rw [hks_sub1]; dsimp only [ks]; ring,
              Real.rpow_neg_one]
            ring
        simp_rw [ha_k, ← Finset.mul_sum]
        change c ^ k * (B θ_star)⁻¹ * B θ_star ≤ c ^ k
        rw [inv_mul_cancel_right₀ hB_pos.ne']
      have hq_val : (∑ a : A, expect (q_star a) (w a)) = f θ_star := by
        have ha_diff : ∀ a : A, θ_star a - expect (q_star a) (w a) =
            c * B θ_star ^ (-1 / k) * expect (p a) (fun x ↦ max (θ_star a - w a x) 0 ^ ks) :=
          fun a ↦ by
            have hθa : θ_star a = ∑ x : S, q_star a x * θ_star a := by
              rw [← Finset.sum_mul, (hq_ac_prob a).1.sum_eq_one, one_mul]
            nth_rw 1 [hθa]
            rw [expect_def, expect_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            have hmax_id : max (θ_star a - w a x) 0 ^ (ks - 1) * (θ_star a - w a x) =
                max (θ_star a - w a x) 0 ^ ks := by
              rcases le_or_gt (θ_star a - w a x) 0 with hle | hgt
              · rw [max_eq_right hle, Real.zero_rpow (by linarith : ks - 1 ≠ 0), zero_mul,
                  Real.zero_rpow hks_pos.ne']
              · rw [max_eq_left hgt.le, ← Real.rpow_add_one hgt.ne', sub_add_cancel]
            dsimp only [q_star]
            linear_combination c * B θ_star ^ (-1 / k) * p a x * hmax_id
        have hsum_diff := Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) ↦ ha_diff a
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_diff
        change (∑ a : A, θ_star a) - (∑ a : A, expect (q_star a) (w a)) =
          c * B θ_star ^ (-1 / k) * B θ_star at hsum_diff
        rw [mul_assoc, ← Real.rpow_add_one hB_pos.ne',
          show -1 / k + 1 = 1 / ks by rw [neg_div]; linarith [hinv_sum]] at hsum_diff
        dsimp only [f]; linarith
      exact (csInf_le hbdd_U ⟨q_star, hq_mem, rfl⟩).trans
        (hq_val.trans_le (le_csSup hbdd_f ⟨θ_star, Set.mem_univ _, rfl⟩))
  · refine csSup_le ⟨f 0, 0, Set.mem_univ 0, rfl⟩ ?_
    rintro _ ⟨θ, -, rfl⟩
    exact le_csInf ⟨_, p, hp_mem, rfl⟩ (by rintro _ ⟨q_s, hq, rfl⟩; exact hweak θ q_s hq)

/-- Local `f_k`-divergence worst-case expectation duality for `k > 1` and `δ > 0`. -/
theorem fkLocalSet_dual [Fintype S] {k δ : ℝ} (hk : 1 < k) (hδ : 0 < δ)
    {p : S → ℝ} (hp : IsProbDist p) (z : S → ℝ) :
    sInf ((fun q : S → ℝ ↦ expect q z) '' fkLocalSet k p δ) =
      sSup ((fun θ : ℝ ↦ θ - (1 + k * (k - 1) * δ) ^ (1 / k) *
        expect p (fun x ↦ max (θ - z x) 0 ^ (k / (k - 1))) ^ (1 / (k / (k - 1)))) ''
        Set.univ) := by
  have hunit := s_rec_fk_dual_core (A := Unit) hk hδ (fun _ ↦ hp) (fun _ ↦ z)
  have himg_l : ((fun q_s : Unit → S → ℝ ↦ ∑ a : Unit, expect (q_s a) z) ''
      {q_s | (∀ a : Unit, IsProbDist (q_s a) ∧ AbsCont (q_s a) p) ∧
        ∑ a : Unit, fkDivDist k (q_s a) p ≤ (Fintype.card Unit : ℝ) * δ}) =
      (fun q : S → ℝ ↦ expect q z) '' fkLocalSet k p δ := by
    ext y; constructor
    · rintro ⟨q_s, ⟨h1, h2⟩, rfl⟩
      simp only [Fintype.univ_punit, Finset.sum_singleton, Fintype.card_unit, Nat.cast_one,
        one_mul] at h2 ⊢
      exact ⟨q_s (), mem_fkLocalSet_iff.mpr ⟨(h1 ()).1, (h1 ()).2, h2⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨hq1, hq2, hq3⟩ := mem_fkLocalSet_iff.mp hq
      exact ⟨fun _ ↦ q, ⟨fun _ ↦ ⟨hq1, hq2⟩, by simpa using hq3⟩, by simp⟩
  have himg_r : ((fun θ : Unit → ℝ ↦ (∑ a : Unit, θ a) -
      (Fintype.card Unit : ℝ) ^ (1 / k) * (1 + k * (k - 1) * δ) ^ (1 / k) *
        (∑ a : Unit, expect p (fun x ↦ max (θ a - z x) 0 ^ (k / (k - 1)))) ^
          (1 / (k / (k - 1)))) '' Set.univ) =
      ((fun θ : ℝ ↦ θ - (1 + k * (k - 1) * δ) ^ (1 / k) *
        expect p (fun x ↦ max (θ - z x) 0 ^ (k / (k - 1))) ^ (1 / (k / (k - 1)))) ''
        Set.univ) := by
    ext y
    simp only [Set.mem_image, Set.mem_univ, true_and, Fintype.univ_punit, Finset.sum_singleton,
      Fintype.card_unit, Nat.cast_one, Real.one_rpow, one_mul]
    exact ⟨fun ⟨θ, hy⟩ ↦ ⟨θ (), hy⟩, fun ⟨θ, hy⟩ ↦ ⟨fun _ ↦ θ, hy⟩⟩
  rw [← himg_l, hunit, himg_r]

/-- For `k > 1` and `δ > 0`, the SA-rectangular fixed-policy Bellman operator on local
`f_k`-divergence balls admits a state-actionwise scalar dual supremum representation with
conjugate exponent `k / (k - 1)`. -/
theorem saPolicyBellmanOp_fkLocalSet_dual [Fintype S] [Fintype A]
    {k δ : ℝ} (hk : 1 < k) (hδ : 0 < δ) {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    (r : S → A → S → ℝ) (γ : ℝ) (π : S → A → ℝ) (v : S → ℝ) (s : S) :
    saPolicyBellmanOp (fun s' a ↦ fkLocalSet k (P s' a) δ) r γ π v s =
      ∑ a : A, π s a * sSup ((fun θ : ℝ ↦ θ - (1 + k * (k - 1) * δ) ^ (1 / k) *
        expect (P s a) (fun x ↦ max (θ - stagePayoff r γ v s a x) 0 ^ (k / (k - 1))) ^
          (1 / (k / (k - 1)))) '' Set.univ) := by
  rw [saPolicyBellmanOp_apply]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [fkLocalSet_dual hk hδ (isTransitionKernel_iff.mp hP s a)]

/-- For `k > 1`, `δ > 0`, a transition kernel `P`, and a stationary randomized policy `π`, the
fixed-policy Bellman operator on the SA-rectangular `f_k`-divergence uncertainty set equals the
`π`-weighted sum of local scalar dual suprema with conjugate exponent `k / (k - 1)`. -/
theorem lem_sa_rec_fk_dual [Fintype S] [Fintype A]
    {k δ : ℝ} (hk : 1 < k) (hδ : 0 < δ) {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    (r : S → A → S → ℝ) (γ : ℝ) {π : S → A → ℝ} (hπ : IsStationaryPolicy π)
    (v : S → ℝ) (s : S) :
    sPolicyBellmanOp (fkSASet k P δ) r γ π v s =
      ∑ a : A, π s a * sSup ((fun θ : ℝ ↦ θ - (1 + k * (k - 1) * δ) ^ (1 / k) *
        expect (P s a) (fun x ↦ max (θ - stagePayoff r γ v s a x) 0 ^ (k / (k - 1))) ^
          (1 / (k / (k - 1)))) '' Set.univ) := by
  rw [fkSASet_eq_saLift, sPolicyBellmanOp_saLift
    (fun s' a ↦ ⟨P s' a, center_mem_fkLocalSet k (isTransitionKernel_iff.mp hP s' a) hδ.le⟩)
    (fun _ _ _ hq ↦ (mem_fkLocalSet_iff.mp hq).1) r γ hπ v]
  exact saPolicyBellmanOp_fkLocalSet_dual hk hδ hP r γ π v s

/-- For `k > 1`, `δ > 0`, a transition kernel `P`, and a stationary randomized policy `π`, the
fixed-policy Bellman operator on the S-rectangular `f_k`-divergence uncertainty set equals the
coupled vector dual supremum over `θ : A → ℝ` with conjugate exponent `k / (k - 1)`. -/
theorem lem_s_rec_fk_dual [Fintype S] [Fintype A]
    {k δ : ℝ} (hk : 1 < k) (hδ : 0 < δ) {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    (r : S → A → S → ℝ) (γ : ℝ) {π : S → A → ℝ} (hπ : IsStationaryPolicy π)
    (v : S → ℝ) (s : S) :
    sPolicyBellmanOp (fkSSet k P δ) r γ π v s =
      sSup ((fun θ : A → ℝ ↦ (∑ a : A, θ a) -
        (Fintype.card A : ℝ) ^ (1 / k) * (1 + k * (k - 1) * δ) ^ (1 / k) *
          (∑ a : A, expect (P s a)
            (fun x ↦ max (θ a - π s a * stagePayoff r γ v s a x) 0 ^ (k / (k - 1)))) ^
            (1 / (k / (k - 1)))) '' Set.univ) := by
  have hA : Nonempty A := (isStationaryPolicy_iff.mp hπ s).nonempty
  rw [sPolicyBellmanOp_apply]
  have himg : ((fun q_s : A → S → ℝ ↦
      ∑ a : A, π s a * expect (q_s a) (stagePayoff r γ v s a)) '' fkSSet k P δ s) =
      ((fun q_s : A → S → ℝ ↦
        ∑ a : A, expect (q_s a) (fun x ↦ π s a * stagePayoff r γ v s a x)) ''
      {q_s | (∀ a, IsProbDist (q_s a) ∧ AbsCont (q_s a) (P s a)) ∧
        ∑ a : A, fkDivDist k (q_s a) (P s a) ≤ (Fintype.card A : ℝ) * δ}) := by
    ext y; simp only [Set.mem_image, mem_fkSSet_iff, Set.mem_ofPred]
    refine exists_congr fun q_s ↦ and_congr_right fun _ ↦ ?_
    rw [show (∑ a : A, π s a * expect (q_s a) (stagePayoff r γ v s a)) =
      ∑ a : A, expect (q_s a) (fun x ↦ π s a * stagePayoff r γ v s a x) from
      Finset.sum_congr rfl fun a _ ↦ (expect_smul (q_s a) (π s a) (stagePayoff r γ v s a)).symm]
  rw [himg]
  exact s_rec_fk_dual_core hk hδ (fun a ↦ isTransitionKernel_iff.mp hP s a)
    (fun a x ↦ π s a * stagePayoff r γ v s a x)

end DualFk


end Papers.arxiv_2609_32727
