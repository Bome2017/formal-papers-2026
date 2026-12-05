module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adway Girish, Andreina Patrizia Motter, and Emre Telatar, "Tail Exponents of Conditional Guesswork
via the Method of Types", arXiv:2608.17949 (v1), https://arxiv.org/abs/2608.17949. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2608_17949.UniformCutoffs

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Theorem 1: Single-Type Conditional Guesswork Tail Exponents

Asymptotic convergence of $-\frac{1}{n + 1} \log_2 \Pr\{G(\boldsymbol{X}) \gtrless
2^{(n + 1) h} \mid \boldsymbol{Y} = \boldsymbol{y}^{(n)}\}$ along sequences $\boldsymbol{y}^{(n)}$
with $Q_{\boldsymbol{y}^{(n)}} \to Q$, formalizing Theorem 1
of Girish–Motter–Telatar (`arXiv:2608.17949v1`, Section 3, lines 611–662) without any
full-support restriction on $W : \beta \to \mathrm{PMF}(\alpha)$ or $Q$. All results depend only
on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal Topology
open Filter InformationTheory Set

namespace Papers.arxiv_2608_17949

/-! ### 1. Tilted Parameter Selection, Approximations, and Guesswork Wrapper -/

section Helpers

private lemma condSuppLe_trans {α β : Type*} {V R W : β → PMF α} {Q_Y : PMF β}
    (hVR : CondSuppLe V R Q_Y) (hRW : CondSuppLe R W Q_Y) : CondSuppLe V W Q_Y :=
  fun y hy ↦ SuppLe_trans (hVR y hy) (hRW y hy)

private lemma exists_condType_approx_seq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Nonempty α] (W : β → PMF α) {lam : ℝ} (hlam : lam ≠ 0)
    (yseq : ∀ n : ℕ, Fin (n + 1) → β) :
    ∃ Vseq : ℕ → β → PMF α, (∀ n, Vseq n ∈ nCondTypes (α := α) (yseq n)) ∧
      (∀ n, CondSuppLe (Vseq n) W (empiricalType (yseq n))) ∧
      (∀ (n : ℕ) (b : β), 0 < empiricalCount (yseq n) b → ∀ a : α,
        |(Vseq n b a).toReal - (condTiltedPMF W lam b a).toReal| ≤
          (Fintype.card α : ℝ) / (empiricalCount (yseq n) b : ℝ)) := by
  choose V hV_mem hV_supp hV_app using
    fun n : ℕ ↦ exists_condType_approx (yseq n) (condTiltedPMF W lam)
  exact ⟨V, hV_mem, fun n ↦
    condSuppLe_trans (hV_supp n) (condSuppLe_condTiltedPMF_self W (empiricalType (yseq n)) hlam),
    hV_app⟩

private lemma tendsto_sum_empirical_mul {β : Type*} [Fintype β] [DecidableEq β] (Q : PMF β)
    (yseq : ∀ n : ℕ, Fin (n + 1) → β)
    (hy : ∀ b, Tendsto (fun n ↦ (empiricalType (yseq n) b).toReal) atTop (nhds (Q b).toReal))
    (g : β → ℝ) :
    Tendsto (fun n ↦ ∑ b : β, (empiricalType (yseq n) b).toReal * g b) atTop
      (nhds (∑ b : β, (Q b).toReal * g b)) :=
  tendsto_finsetSum Finset.univ fun b _ ↦ (hy b).mul_const _

private def wrapOptCond {α β : Type*} [Fintype α] {n : ℕ} (W : β → PMF α)
    (y₀ : Fin (n + 1) → β) (G : (Fin (n + 1) → α) → ℕ) :
    (Fin (n + 1) → α) → (Fin (n + 1) → β) → ℕ := by
  classical
  exact fun x' y' ↦ if y' = y₀ then G x' else
    optimalGuesswork (PMF.pi (fun i : Fin (n + 1) ↦ W (y' i))) x'

private lemma wrapOptCond_apply {α β : Type*} [Fintype α] {n : ℕ} (W : β → PMF α)
    (y₀ : Fin (n + 1) → β) (G : (Fin (n + 1) → α) → ℕ) (x : Fin (n + 1) → α) :
    wrapOptCond W y₀ G x y₀ = G x := by simp [wrapOptCond]

private lemma isOptimalCondGuesswork_wrapOptCond {α β : Type*} [Fintype α] {n : ℕ}
    (W : β → PMF α) (y₀ : Fin (n + 1) → β) (G : (Fin (n + 1) → α) → ℕ)
    (hG : IsOptimalGuesswork (PMF.pi (fun i : Fin (n + 1) ↦ W (y₀ i))) G) :
    IsOptimalCondGuesswork (n + 1) W (wrapOptCond W y₀ G) := by
  rw [isOptimalCondGuesswork_iff]; intro y'
  by_cases hy' : y' = y₀
  · subst hy'; simpa [wrapOptCond] using hG
  · simpa [wrapOptCond, hy'] using
      isOptimalGuesswork_optimalGuesswork (PMF.pi (fun i : Fin (n + 1) ↦ W (y' i)))

private lemma exists_gt_lower_params {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (W : β → PMF α) (huniq : ∀ y, ∃ x₀, ∀ x ≠ x₀, W y x < W y x₀) (Q : PMF β)
    {h lam ε : ℝ} (hh0 : 0 < h) (hh1 : h < maxCondEntropy2 W Q) (hlam : 0 < lam)
    (hh : condEntropy2 (jointOfCondPMF Q (condTiltedPMF W lam)) = h) (hε : 0 < ε) :
    ∃ lam' lam'' : ℝ, 0 < lam' ∧ lam' < lam'' ∧
      condKLDiv2 (condTiltedPMF W lam') W Q < (if condEntropy2 (jointOfCondPMF Q W) < h then
        condKLDiv2 (condTiltedPMF W lam) W Q else 0) + ε / 2 ∧
      h < condEntropy2 (jointOfCondPMF Q (condTiltedPMF W lam'')) := by
  let f : ℝ → ℝ := fun t ↦ condEntropy2 (jointOfCondPMF Q (condTiltedPMF W t))
  let d : ℝ → ℝ := fun t ↦ condKLDiv2 (condTiltedPMF W t) W Q
  have hf_anti := strictAntiOn_condEntropy2_condTiltedPMF_of_unique_max huniq (hh0.trans hh1)
  have hf1 : f 1 = condEntropy2 (jointOfCondPMF Q W) := by simp [f]
  have hd1 : d 1 = 0 := by simp [d]
  rcases lt_trichotomy (condEntropy2 (jointOfCondPMF Q W)) h with hlt | heq | hgt
  · simp only [hlt, ↓reduceIte]
    have hd_at :=
      (continuousOn_condKLDiv2_condTiltedPMF W Q).continuousAt (isOpen_Ioi.mem_nhds hlam)
    obtain ⟨lam', hd_lt, h0, _⟩ := ((hd_at.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by linarith : d lam < d lam + ε / 2))).and (Ioo_mem_nhdsLT hlam) |>.exists
    exact ⟨lam', (lam' + lam) / 2, h0, by linarith, hd_lt,
      hh ▸ hf_anti (by linarith : 0 < (lam' + lam) / 2) hlam (by linarith)⟩
  · have hnot : ¬ condEntropy2 (jointOfCondPMF Q W) < h := by linarith
    simp only [hnot, ↓reduceIte]
    have hd_at :=
      (continuousOn_condKLDiv2_condTiltedPMF W Q).continuousAt (isOpen_Ioi.mem_nhds zero_lt_one)
    obtain ⟨lam', hd_lt, h0, _⟩ := ((hd_at.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by linarith : d 1 < 0 + ε / 2))).and (Ioo_mem_nhdsLT zero_lt_one) |>.exists
    exact ⟨lam', (lam' + 1) / 2, h0, by linarith, hd_lt,
      heq ▸ hf1 ▸ hf_anti (by linarith : 0 < (lam' + 1) / 2) zero_lt_one (by linarith)⟩
  · have hnot : ¬ condEntropy2 (jointOfCondPMF Q W) < h := not_lt.mpr hgt.le
    simp only [hnot, ↓reduceIte]
    have hf_at :=
      (continuousOn_condEntropy2_condTiltedPMF W Q).continuousAt (isOpen_Ioi.mem_nhds zero_lt_one)
    obtain ⟨lam'', hf_gt, h1lt⟩ := ((hf_at.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds (by linarith : h < f 1))).and (self_mem_nhdsWithin (s := Set.Ioi 1)) |>.exists
    exact ⟨1, lam'', zero_lt_one, h1lt, by linarith [hd1], hf_gt⟩

private lemma exists_lt_lower_params {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (W : β → PMF α) (huniq : ∀ y, ∃ x₀, ∀ x ≠ x₀, W y x < W y x₀) (Q : PMF β)
    {h lam ε : ℝ} (hh0 : 0 < h) (hh1 : h < maxCondEntropy2 W Q) (hlam : 0 < lam)
    (hh : condEntropy2 (jointOfCondPMF Q (condTiltedPMF W lam)) = h) (hε : 0 < ε) :
    ∃ lam'' lam' : ℝ, 0 < lam'' ∧ lam'' < lam' ∧
      condKLDiv2 (condTiltedPMF W lam') W Q < (if h < condEntropy2 (jointOfCondPMF Q W) then
        condKLDiv2 (condTiltedPMF W lam) W Q else 0) + ε / 2 ∧
      condEntropy2 (jointOfCondPMF Q (condTiltedPMF W lam'')) < h := by
  let f : ℝ → ℝ := fun t ↦ condEntropy2 (jointOfCondPMF Q (condTiltedPMF W t))
  let d : ℝ → ℝ := fun t ↦ condKLDiv2 (condTiltedPMF W t) W Q
  have hf_anti := strictAntiOn_condEntropy2_condTiltedPMF_of_unique_max huniq (hh0.trans hh1)
  have hf1 : f 1 = condEntropy2 (jointOfCondPMF Q W) := by simp [f]
  have hd1 : d 1 = 0 := by simp [d]
  rcases lt_trichotomy h (condEntropy2 (jointOfCondPMF Q W)) with hlt | heq | hgt
  · simp only [hlt, ↓reduceIte]
    have hd_at :=
      (continuousOn_condKLDiv2_condTiltedPMF W Q).continuousAt (isOpen_Ioi.mem_nhds hlam)
    obtain ⟨lam', hd_lt, _⟩ := ((hd_at.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by linarith : d lam < d lam + ε / 2))).and
      (self_mem_nhdsWithin (s := Set.Ioi lam)) |>.exists
    exact ⟨(lam + lam') / 2, lam', by linarith, by linarith, hd_lt,
      hh ▸ hf_anti hlam (by linarith : 0 < (lam + lam') / 2) (by linarith)⟩
  · have hnot : ¬ h < condEntropy2 (jointOfCondPMF Q W) := by linarith
    simp only [hnot, ↓reduceIte]
    have hd_at :=
      (continuousOn_condKLDiv2_condTiltedPMF W Q).continuousAt (isOpen_Ioi.mem_nhds zero_lt_one)
    obtain ⟨lam', hd_lt, _⟩ := ((hd_at.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by linarith : d 1 < 0 + ε / 2))).and
      (self_mem_nhdsWithin (s := Set.Ioi 1)) |>.exists
    exact ⟨(1 + lam') / 2, lam', by linarith, by linarith, hd_lt,
      heq ▸ hf1 ▸ hf_anti zero_lt_one (by linarith : 0 < (1 + lam') / 2) (by linarith)⟩
  · have hnot : ¬ h < condEntropy2 (jointOfCondPMF Q W) := not_lt.mpr hgt.le
    simp only [hnot, ↓reduceIte]
    have hf_at :=
      (continuousOn_condEntropy2_condTiltedPMF W Q).continuousAt (isOpen_Ioi.mem_nhds zero_lt_one)
    obtain ⟨lam'', hf_lt, h0, hlt1⟩ := ((hf_at.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by linarith : f 1 < h))).and (Ioo_mem_nhdsLT zero_lt_one) |>.exists
    exact ⟨lam'', 1, h0, hlt1, by linarith [hd1], hf_lt⟩

end Helpers

/-! ### 2. Tail-Probability Exponential Lower and Upper Bounds -/

section TailBounds

private lemma condKLDiv2_tilted_le_of_mul_nonneg {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] {V W : β → PMF α} {Q_Y : PMF β} (hVW : CondSuppLe V W Q_Y)
    {lam : ℝ} (hlam : 0 < lam)
    (hent : 0 ≤ (1 - lam) * (condEntropy2 (jointOfCondPMF Q_Y V) -
      condEntropy2 (jointOfCondPMF Q_Y (condTiltedPMF W lam)))) :
    condKLDiv2 (condTiltedPMF W lam) W Q_Y ≤ condKLDiv2 V W Q_Y := by
  have hmul : 0 ≤ lam * (condKLDiv2 V W Q_Y - condKLDiv2 (condTiltedPMF W lam) W Q_Y) := by
    rw [mul_condKLDiv2_sub_condTiltedPMF hVW hlam.ne']
    exact add_nonneg (condKLDiv2_nonneg_of_support
      (condSuppLe_condTiltedPMF_of_condSuppLe hVW hlam.ne')) hent
  linarith [nonneg_of_mul_nonneg_right hmul hlam]

private lemma tendsto_rate_of_ite_bounds {p : ℕ → ℝ} {cond : Prop} [Decidable cond]
    {c : ℝ} {d : ℕ} (hp1 : ∀ n, p n ≤ 1)
    (hlow : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (-(n + 1 : ℝ) * ((if cond then c else 0) + ε / 2)) / ((n + 2 : ℝ) ^ d) ≤ p n)
    (hup : cond → ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      p n ≤ ((n + 2 : ℝ) ^ d) * (2 : ℝ) ^ (-(n + 1 : ℝ) * (c - ε / 2))) :
    Tendsto (fun n : ℕ ↦ -(1 / (n + 1 : ℝ)) * Real.logb 2 (p n)) atTop
      (nhds (if cond then c else 0)) := by
  let L : ℝ := if cond then c else 0
  have ht : Tendsto (fun n : ℕ ↦ -Real.logb 2 (p n) / (n + 1 : ℝ)) atTop (nhds L) :=
    tendsto_of_eventually_Icc fun ε hε ↦ by
      have hl := hlow ε hε; have hp0 := eventually_pos_of_div_rpow_le hl
      have hub := eventually_neg_div_logb_le_of_div_rpow_le hl (half_pos hε)
      have hlb : ∀ᶠ n : ℕ in atTop, L - ε ≤ -Real.logb 2 (p n) / (n + 1 : ℝ) := by
        by_cases hc : cond
        · have hL : L = c := ite_eq_left_iff.mpr fun h ↦ absurd hc h
          filter_upwards [eventually_le_neg_div_logb_of_le_mul_rpow hp0 (hup hc ε hε)
            (half_pos hε)] with n hn
          rw [hL]; linarith
        · have hL : L = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hc
          filter_upwards [hp0] with n hpn
          have := neg_div_logb_nonneg_of_pos_of_le_one hpn (hp1 n) (by positivity : (0 : ℝ) ≤ n + 1)
          rw [hL]; linarith
      filter_upwards [hlb, hub] with n hn1 hn2
      exact ⟨hn1, by linarith⟩
  exact ht.congr fun n ↦ by ring

private lemma eventually_div_rpow_le_sum_condTypeClass {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Nonempty α] (W : β → PMF α) {lam : ℝ} (hlam : lam ≠ 0)
    (Q : PMF β) (yseq : ∀ n : ℕ, Fin (n + 1) → β)
    (hy : ∀ b, Tendsto (fun n ↦ (empiricalType (yseq n) b).toReal) atTop (nhds (Q b).toReal))
    (Vseq : ℕ → β → PMF α) (hV_mem : ∀ n, Vseq n ∈ nCondTypes (α := α) (yseq n))
    (hV_supp : ∀ n, CondSuppLe (Vseq n) W (empiricalType (yseq n)))
    (hV_approx : ∀ (n : ℕ) (b : β), 0 < empiricalCount (yseq n) b → ∀ a : α,
      |(Vseq n b a).toReal - (condTiltedPMF W lam b a).toReal| ≤
        (Fintype.card α : ℝ) / (empiricalCount (yseq n) b : ℝ))
    {L : ℝ} (hL : condKLDiv2 (condTiltedPMF W lam) W Q < L) :
    ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (-(n + 1 : ℝ) * L) / ((n + 2 : ℝ) ^ (Fintype.card α * Fintype.card β)) ≤
        ∑ x ∈ condTypeClass (Vseq n) (yseq n),
          (PMF.pi (fun i : Fin (n + 1) ↦ W (yseq n i)) x).toReal := by
  have hkl_V := tendsto_condKLDiv2_approx W (condTiltedPMF W lam) Q yseq Vseq hV_supp
    (condSuppLe_condTiltedPMF_self W Q hlam) hy hV_approx
  filter_upwards [hkl_V.eventually (gt_mem_nhds hL)] with n hkl_lt
  have hprob_ge := sum_toReal_pi_condTypeClass_ge_div_rpow_condKLDiv2 (hV_mem n) (hV_supp n)
  rw [show ((n + 1 : ℕ) : ℝ) = (n + 1 : ℝ) by push_cast; ring,
    show (n + 1 : ℝ) + 1 = (n + 2 : ℝ) by ring] at hprob_ge
  exact (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two
    (mul_le_mul_of_nonpos_left hkl_lt.le (neg_nonpos.mpr (by positivity))))
    (by positivity)).trans hprob_ge

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] [Nonempty α]
  (W : β → PMF α) (Q : PMF β) {h lam : ℝ} (yseq : ∀ n : ℕ, Fin (n + 1) → β)
  (G : ∀ n : ℕ, (Fin (n + 1) → α) → ℕ)
  (huniq : ∀ y, ∃ x₀, ∀ x ≠ x₀, W y x < W y x₀) (hh0 : 0 < h)
  (hh1 : h < maxCondEntropy2 W Q) (hlam : 0 < lam)
  (hh : condEntropy2 (jointOfCondPMF Q (condTiltedPMF W lam)) = h)
  (hy : ∀ b, Tendsto (fun n ↦ (empiricalType (yseq n) b).toReal) atTop (nhds (Q b).toReal))
  (hG : ∀ n, IsOptimalGuesswork (PMF.pi (fun i ↦ W (yseq n i))) (G n))

include huniq hh0 hh1 hlam hh hy hG

private lemma singleCondGuessworkTailGt_eventually_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (-(n + 1 : ℝ) * ((if condEntropy2 (jointOfCondPMF Q W) < h then
        condKLDiv2 (condTiltedPMF W lam) W Q else 0) + ε / 2)) /
        ((n + 2 : ℝ) ^ (Fintype.card α * Fintype.card β)) ≤
      singleCondGuessworkTailGt W (yseq n) (G n) h := by
  classical
  obtain ⟨lam', lam'', hlam', hlt_lam, hd_lt, hf_gt⟩ :=
    exists_gt_lower_params W huniq Q hh0 hh1 hlam hh hε
  have hlam'' : 0 < lam'' := hlam'.trans hlt_lam
  let R := condTiltedPMF W lam'; let R' := condTiltedPMF W lam''
  obtain ⟨Vseq, hV_mem, hV_supp, hV_approx⟩ := exists_condType_approx_seq W hlam'.ne' yseq
  obtain ⟨V'seq, hV'_mem, hV'_supp, hV'_approx⟩ := exists_condType_approx_seq W hlam''.ne' yseq
  have hcross_anti := strictAntiOn_condCrossEntropy2_condTiltedPMF_of_unique_max
    huniq (hh0.trans hh1) hlam' hlam'' hlt_lam
  let γ : ℝ := (condEntropy2 (jointOfCondPMF Q R') - h) / 2
  obtain ⟨N₁, hN₁⟩ :=
    exists_nat_poly_lt_rpow (d := Fintype.card α * Fintype.card β) (half_pos (sub_pos.mpr hf_gt))
  filter_upwards [(tendsto_condCrossEntropy2_approx W R' Q yseq V'seq hy hV'_approx).eventually
      (gt_mem_nhds (by linarith : condCrossEntropy2 R' W Q <
        (condCrossEntropy2 R' W Q + condCrossEntropy2 R W Q) / 2)),
    (tendsto_condCrossEntropy2_approx W R Q yseq Vseq hy hV_approx).eventually
      (lt_mem_nhds (by linarith : (condCrossEntropy2 R' W Q + condCrossEntropy2 R W Q) / 2 <
        condCrossEntropy2 R W Q)),
    (tendsto_condEntropy2_approx R' Q yseq V'seq hy hV'_approx).eventually
      (lt_mem_nhds (by dsimp [γ]; linarith : h + γ < condEntropy2 (jointOfCondPMF Q R'))),
    eventually_ge_atTop N₁, eventually_div_rpow_le_sum_condTypeClass W hlam'.ne' Q yseq hy Vseq
      hV_mem hV_supp hV_approx hd_lt] with n hcross1 hcross2 hent_gt hnN₁ hsum_ge
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hden_pos : 0 < ((n + 2 : ℝ) ^ (Fintype.card α * Fintype.card β)) := by positivity
  have hrpow_lt : (2 : ℝ) ^ ((n + 1 : ℝ) * h) <
      (2 : ℝ) ^ ((n + 1 : ℝ) * (h + γ)) / ((n + 2 : ℝ) ^ (Fintype.card α * Fintype.card β)) := by
    rw [lt_div_iff₀ hden_pos]
    refine (mul_lt_mul_of_pos_left (hN₁ n hnN₁) (Real.rpow_pos_of_pos zero_lt_two _)).trans_eq ?_
    rw [← Real.rpow_add zero_lt_two]; congr 1; ring
  have hcard_ge := card_condTypeClass_ge_div_rpow_condEntropy2 (hV'_mem n)
  rw [show ((n + 1 : ℕ) : ℝ) = (n + 1 : ℝ) by push_cast; ring,
    show (n + 1 : ℝ) + 1 = (n + 2 : ℝ) by ring] at hcard_ge
  have hrpow_le : (2 : ℝ) ^ ((n + 1 : ℝ) * (h + γ)) /
        ((n + 2 : ℝ) ^ (Fintype.card α * Fintype.card β)) ≤
      (2 : ℝ) ^ ((n + 1 : ℝ) * condEntropy2 (jointOfCondPMF (empiricalType (yseq n)) (V'seq n))) /
        ((n + 2 : ℝ) ^ (Fintype.card α * Fintype.card β)) :=
    div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_left hent_gt.le hn_pos.le)) hden_pos.le
  refine hsum_ge.trans (sum_toReal_pi_condTypeClass_le_singleCondGuessworkTailGt (W := W)
    (V := Vseq n) (y := yseq n) (G := G n) (h := h) ?_)
  intro x hx
  have hx_eq : condEmpiricalType x (yseq n) = Vseq n :=
    (mem_condTypeClass_iff_condEmpiricalType_eq (hV_mem n)).mp hx
  have hcard_le : ((condTypeClass (V'seq n) (yseq n)).card : ℝ) ≤
      condGuessworkTypeLower W (Vseq n) (yseq n) := by
    exact_mod_cast card_condTypeClass_le_condGuessworkTypeLower (hV'_mem n) (hV'_supp n)
      ((condGuessTypeLt_iff ..).mpr (hcross1.trans hcross2))
  have hG_gt : (condGuessworkTypeLower W (Vseq n) (yseq n) : ℝ) < G n x := by
    have h1 := condGuessworkTypeLower_lt_of_isOptimalCondGuesswork
      (isOptimalCondGuesswork_wrapOptCond W (yseq n) (G n) (hG n)) (by rw [hx_eq]; exact hV_supp n)
    rw [hx_eq, wrapOptCond_apply] at h1; exact_mod_cast h1
  rw [show ((n + 1 : ℕ) : ℝ) = (n + 1 : ℝ) by push_cast; ring]; linarith

private lemma singleCondGuessworkTailGt_eventually_upper_bound
    (hlt : condEntropy2 (jointOfCondPMF Q W) < h) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, singleCondGuessworkTailGt W (yseq n) (G n) h ≤
      ((n + 2 : ℝ) ^ (Fintype.card α * Fintype.card β)) *
        (2 : ℝ) ^ (-(n + 1 : ℝ) * (condKLDiv2 (condTiltedPMF W lam) W Q - ε / 2)) := by
  classical
  have hlam1 : lam < 1 := lt_one_of_condEntropy2_lt_condTiltedPMF hlam (hh ▸ hlt)
  have hd_at := (continuousOn_condKLDiv2_condTiltedPMF W Q).continuousAt (isOpen_Ioi.mem_nhds hlam)
  obtain ⟨lam', hd_gt, hlam_lt, hlam'_lt1⟩ :=
    ((hd_at.tendsto.mono_left nhdsWithin_le_nhds).eventually
    (lt_mem_nhds (sub_lt_self _ (half_pos hε)))).and (Ioo_mem_nhdsGT hlam1) |>.exists
  have hlam'_pos : 0 < lam' := hlam.trans hlam_lt
  have hf_lt : condEntropy2 (jointOfCondPMF Q (condTiltedPMF W lam')) < h :=
    hh ▸ strictAntiOn_condEntropy2_condTiltedPMF_of_unique_max huniq (hh0.trans hh1)
      hlam hlam'_pos hlam_lt
  let δ : ℝ := (h - condEntropy2 (jointOfCondPMF Q (condTiltedPMF W lam'))) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_le_sSup_condEntropy2_of_condGuesswork_gt W h hδ
  have hent_lim : Tendsto (fun n ↦ condEntropy2 (jointOfCondPMF (empiricalType (yseq n))
      (condTiltedPMF W lam'))) atTop
      (nhds (condEntropy2 (jointOfCondPMF Q (condTiltedPMF W lam')))) := by
    simp_rw [condEntropy2_jointOfCondPMF]; exact tendsto_sum_empirical_mul Q yseq hy _
  have hkl_lim : Tendsto (fun n ↦ condKLDiv2 (condTiltedPMF W lam') W (empiricalType (yseq n)))
      atTop (nhds (condKLDiv2 (condTiltedPMF W lam') W Q)) := by
    simp_rw [condKLDiv2_def]; exact tendsto_sum_empirical_mul Q yseq hy _
  filter_upwards [eventually_ge_atTop N₀, hent_lim.eventually (gt_mem_nhds (by dsimp [δ]; linarith :
      condEntropy2 (jointOfCondPMF Q (condTiltedPMF W lam')) < h - 2 * δ)),
    hkl_lim.eventually (lt_mem_nhds hd_gt)] with n hnN₀ hent_le hkl_ge
  have hbound := singleCondGuessworkTailGt_le_mul_rpow (W := W) (y := yseq n) (G := G n) (h := h)
    (c := condKLDiv2 (condTiltedPMF W lam) W Q - ε / 2) fun x hsupp hG_gt ↦ by
    let Q_n := empiricalType (yseq n); let V := condEmpiricalType x (yseq n)
    have hsup_ge := hN₀ n hnN₀ (wrapOptCond W (yseq n) (G n))
      (isOptimalCondGuesswork_wrapOptCond W (yseq n) (G n) (hG n)) (yseq n) x hsupp
      (by simpa [wrapOptCond_apply] using hG_gt)
    let S : Set ℝ := (fun V' ↦ condEntropy2 (jointOfCondPMF Q_n V')) ''
      {V' : β → PMF α | CondSuppLe V' W Q_n ∧ condGuessTypeLe W Q_n V' V}
    have hex_V' : ∃ V' : β → PMF α, CondSuppLe V' W Q_n ∧
        h - 2 * δ ≤ condEntropy2 (jointOfCondPMF Q_n V') ∧
        condKLDiv2 V' W Q_n ≤ condKLDiv2 V W Q_n := by
      by_cases hV_ge : h - 2 * δ ≤ condEntropy2 (jointOfCondPMF Q_n V)
      · exact ⟨V, hsupp, hV_ge, le_rfl⟩
      · push Not at hV_ge
        have hS_ne : S.Nonempty := ⟨_, V, ⟨hsupp, (condGuessTypeLe_iff ..).mpr le_rfl⟩, rfl⟩
        obtain ⟨_, ⟨V', ⟨hV'supp, hV'le⟩, rfl⟩, hr_gt⟩ :=
          exists_lt_of_lt_csSup hS_ne (by linarith : h - 2 * δ < sSup S)
        have hcross_le := (condGuessTypeLe_iff ..).mp hV'le
        rw [condCrossEntropy2_eq_condEntropy2_add_condKLDiv2_of_support hV'supp,
          condCrossEntropy2_eq_condEntropy2_add_condKLDiv2_of_support hsupp] at hcross_le
        exact ⟨V', hV'supp, hr_gt.le, by linarith⟩
    obtain ⟨V', hV'supp, hV'ent, hV'kl⟩ := hex_V'
    have hkl_le := condKLDiv2_tilted_le_of_mul_nonneg hV'supp hlam'_pos
      (mul_nonneg (sub_nonneg.mpr hlam'_lt1.le) (by linarith [hent_le]))
    exact hkl_ge.le.trans (hkl_le.trans hV'kl)
  rw [show ((n + 1 : ℕ) : ℝ) = (n + 1 : ℝ) by push_cast; ring,
    show (n + 1 : ℝ) + 1 = (n + 2 : ℝ) by ring] at hbound; exact hbound

private lemma singleCondGuessworkTailLt_eventually_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (-(n + 1 : ℝ) * ((if h < condEntropy2 (jointOfCondPMF Q W) then
        condKLDiv2 (condTiltedPMF W lam) W Q else 0) + ε / 2)) /
        ((n + 2 : ℝ) ^ (Fintype.card α * Fintype.card β)) ≤
      singleCondGuessworkTailLt W (yseq n) (G n) h := by
  classical
  obtain ⟨lam'', lam', hlam'', hlt_lam, hd_lt, hf_lt⟩ :=
    exists_lt_lower_params W huniq Q hh0 hh1 hlam hh hε
  let R := condTiltedPMF W lam'; let R'' := condTiltedPMF W lam''
  have hlam' : 0 < lam' := hlam''.trans hlt_lam
  obtain ⟨Vseq, hV_mem, hV_supp, hV_approx⟩ := exists_condType_approx_seq W hlam'.ne' yseq
  have hcross_anti := strictAntiOn_condCrossEntropy2_condTiltedPMF_of_unique_max
    huniq (hh0.trans hh1) hlam'' hlam' hlt_lam
  let γ : ℝ := (h - condEntropy2 (jointOfCondPMF Q R'')) / 2
  obtain ⟨N₁, hN₁⟩ :=
    exists_nat_poly_lt_rpow (d := Fintype.card α * Fintype.card β) (half_pos (sub_pos.mpr hf_lt))
  have hcross_R'' : Tendsto (fun n ↦ condCrossEntropy2 R'' W (empiricalType (yseq n)))
      atTop (nhds (condCrossEntropy2 R'' W Q)) := by
    simp_rw [condCrossEntropy2_def]; exact tendsto_sum_empirical_mul Q yseq hy _
  have hent_R'' : Tendsto (fun n ↦ condEntropy2 (jointOfCondPMF (empiricalType (yseq n)) R''))
      atTop (nhds (condEntropy2 (jointOfCondPMF Q R''))) := by
    simp_rw [condEntropy2_jointOfCondPMF]; exact tendsto_sum_empirical_mul Q yseq hy _
  filter_upwards [(tendsto_condCrossEntropy2_approx W R Q yseq Vseq hy hV_approx).eventually
      (gt_mem_nhds (by linarith : condCrossEntropy2 R W Q <
        (condCrossEntropy2 R W Q + condCrossEntropy2 R'' W Q) / 2)),
    hcross_R''.eventually (lt_mem_nhds (by linarith :
      (condCrossEntropy2 R W Q + condCrossEntropy2 R'' W Q) / 2 < condCrossEntropy2 R'' W Q)),
    hent_R''.eventually (gt_mem_nhds (by dsimp [γ]; linarith :
      condEntropy2 (jointOfCondPMF Q R'') < h - γ)),
    eventually_ge_atTop N₁, eventually_div_rpow_le_sum_condTypeClass W hlam'.ne' Q yseq hy Vseq
      hV_mem hV_supp hV_approx hd_lt] with n hcross1 hcross2 hent_le hnN₁ hsum_ge
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hsSup_le :
      sSup ((fun V' ↦ condEntropy2 (jointOfCondPMF (empiricalType (yseq n)) V')) ''
        {V' : β → PMF α | CondSuppLe V' W (empiricalType (yseq n)) ∧
          condGuessTypeLe W (empiricalType (yseq n)) V' (Vseq n)}) ≤
      condEntropy2 (jointOfCondPMF (empiricalType (yseq n)) R'') := by
    rw [← sSup_condEntropy2_condGuessTypeLe_condTiltedPMF W (empiricalType (yseq n)) hlam'']
    refine csSup_le ⟨_, Vseq n, ⟨hV_supp n, (condGuessTypeLe_iff ..).mpr le_rfl⟩, rfl⟩ ?_
    rintro _ ⟨V', ⟨hV'supp, hV'le⟩, rfl⟩
    refine le_csSup ⟨Real.logb 2 (Fintype.card α),
      by rintro _ ⟨_, _, rfl⟩; exact condEntropy2_le_logb_card _⟩ ?_
    exact ⟨V', ⟨hV'supp, (condGuessTypeLe_iff ..).mpr
      (((condGuessTypeLe_iff ..).mp hV'le).trans (hcross1.trans hcross2).le)⟩, rfl⟩
  have hrpow_lt :
      ((n + 2 : ℝ) ^ (Fintype.card α * Fintype.card β)) * (2 : ℝ) ^ ((n + 1 : ℝ) * (h - γ)) <
        (2 : ℝ) ^ ((n + 1 : ℝ) * h) := by
    refine (mul_lt_mul_of_pos_right (hN₁ n hnN₁) (Real.rpow_pos_of_pos zero_lt_two _)).trans_eq ?_
    rw [← Real.rpow_add zero_lt_two]; congr 1; ring
  refine hsum_ge.trans (sum_toReal_pi_condTypeClass_le_singleCondGuessworkTailLt (W := W)
    (V := Vseq n) (y := yseq n) (G := G n) (h := h) ?_)
  intro x hx
  have hx_eq : condEmpiricalType x (yseq n) = Vseq n :=
    (mem_condTypeClass_iff_condEmpiricalType_eq (hV_mem n)).mp hx
  have hG_le : (G n x : ℝ) ≤ condGuessworkTypeUpper W (Vseq n) (yseq n) := by
    have h1 := le_condGuessworkTypeUpper_of_isOptimalCondGuesswork
      (isOptimalCondGuesswork_wrapOptCond W (yseq n) (G n) (hG n)) (by rw [hx_eq]; exact hV_supp n)
    rw [hx_eq, wrapOptCond_apply] at h1; exact_mod_cast h1
  have hupper := condGuessworkTypeUpper_le_mul_rpow_sSup W (Vseq n) (yseq n)
  rw [show ((n + 1 : ℕ) : ℝ) = (n + 1 : ℝ) by push_cast; ring] at hupper ⊢
  rw [show (n + 1 : ℝ) + 1 = (n + 2 : ℝ) by ring] at hupper
  calc (G n x : ℝ) ≤ condGuessworkTypeUpper W (Vseq n) (yseq n) := hG_le
    _ ≤ _ := hupper
    _ ≤ ((n + 2 : ℝ) ^ (Fintype.card α * Fintype.card β)) * (2 : ℝ) ^ ((n + 1 : ℝ) * (h - γ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two
          (mul_le_mul_of_nonneg_left (hsSup_le.trans hent_le.le) hn_pos.le)) (by positivity)
    _ < (2 : ℝ) ^ ((n + 1 : ℝ) * h) := hrpow_lt

private lemma singleCondGuessworkTailLt_eventually_upper_bound
    (hlt : h < condEntropy2 (jointOfCondPMF Q W)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, singleCondGuessworkTailLt W (yseq n) (G n) h ≤
      ((n + 2 : ℝ) ^ (Fintype.card α * Fintype.card β)) *
        (2 : ℝ) ^ (-(n + 1 : ℝ) * (condKLDiv2 (condTiltedPMF W lam) W Q - ε / 2)) := by
  classical
  have h1lam : 1 < lam := one_lt_of_condTiltedPMF_lt_condEntropy2 hlam (hh.symm ▸ hlt)
  have hd_at := (continuousOn_condKLDiv2_condTiltedPMF W Q).continuousAt (isOpen_Ioi.mem_nhds hlam)
  obtain ⟨lam', hd_gt, h1_lt_lam', hlam'_lt⟩ :=
    ((hd_at.tendsto.mono_left nhdsWithin_le_nhds).eventually
    (lt_mem_nhds (sub_lt_self _ (half_pos hε)))).and (Ioo_mem_nhdsLT h1lam) |>.exists
  have hlam'_pos : 0 < lam' := zero_lt_one.trans h1_lt_lam'
  have hf_gt : h < condEntropy2 (jointOfCondPMF Q (condTiltedPMF W lam')) :=
    hh ▸ strictAntiOn_condEntropy2_condTiltedPMF_of_unique_max huniq (hh0.trans hh1)
      hlam'_pos hlam hlam'_lt
  let δ : ℝ := (condEntropy2 (jointOfCondPMF Q (condTiltedPMF W lam')) - h) / 2
  obtain ⟨N₀, hN₀⟩ :=
    exists_nat_condEntropy2_le_of_condGuesswork_lt W huniq hh0 (half_pos (sub_pos.mpr hf_gt))
  have hent_lim : Tendsto (fun n ↦ condEntropy2 (jointOfCondPMF (empiricalType (yseq n))
      (condTiltedPMF W lam'))) atTop
      (nhds (condEntropy2 (jointOfCondPMF Q (condTiltedPMF W lam')))) := by
    simp_rw [condEntropy2_jointOfCondPMF]; exact tendsto_sum_empirical_mul Q yseq hy _
  have hkl_lim : Tendsto (fun n ↦ condKLDiv2 (condTiltedPMF W lam') W (empiricalType (yseq n)))
      atTop (nhds (condKLDiv2 (condTiltedPMF W lam') W Q)) := by
    simp_rw [condKLDiv2_def]; exact tendsto_sum_empirical_mul Q yseq hy _
  filter_upwards [eventually_ge_atTop N₀, hent_lim.eventually (lt_mem_nhds (by dsimp [δ]; linarith :
      h + δ < condEntropy2 (jointOfCondPMF Q (condTiltedPMF W lam')))),
    hkl_lim.eventually (lt_mem_nhds hd_gt)] with n hnN₀ hent_ge hkl_ge
  have hbound := singleCondGuessworkTailLt_le_mul_rpow (W := W) (y := yseq n) (G := G n) (h := h)
    (c := condKLDiv2 (condTiltedPMF W lam) W Q - ε / 2) fun x hsupp hG_lt ↦ by
    let Q_n := empiricalType (yseq n); let V := condEmpiricalType x (yseq n)
    have hent_x_le := hN₀ n hnN₀ (wrapOptCond W (yseq n) (G n))
      (isOptimalCondGuesswork_wrapOptCond W (yseq n) (G n) (hG n)) (yseq n) x hsupp
      (by simpa [wrapOptCond_apply] using hG_lt)
    rw [← jointOfCondPMF_empiricalType_condEmpiricalType x (yseq n)] at hent_x_le
    have hkl_le := condKLDiv2_tilted_le_of_mul_nonneg hsupp hlam'_pos
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h1_lt_lam'.le)
        (by change condEntropy2 (jointOfCondPMF Q_n V) ≤ h + δ at hent_x_le; linarith [hent_ge]))
    exact hkl_ge.le.trans hkl_le
  rw [show ((n + 1 : ℕ) : ℝ) = (n + 1 : ℝ) by push_cast; ring,
    show (n + 1 : ℝ) + 1 = (n + 2 : ℝ) by ring] at hbound; exact hbound

end TailBounds

/-! ### 3. Theorem 1: Single-Type Conditional Guesswork Exponents -/

section Theorem1

/-- **Theorem 1 (Upper tail)**: without any full-support
assumption on `W : β → PMF α`, along `empiricalType (yseq n) → Q` and optimal rankings `G n`,
$-\frac{1}{n + 1} \log_2 \Pr\{G(\boldsymbol{X}) > 2^{(n + 1) h} \mid
\boldsymbol{Y} = \boldsymbol{y}^{(n)}\} \to
\mathbf{1}\{H_{Q W}(X \mid Y) < h\} \, D(W^{(\lambda)} \Vert W \mid Q)$. -/
theorem thm1_singleCondGuesswork_gt_tendsto {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [Nonempty α] (W : β → PMF α)
    (huniq : ∀ y, ∃ x₀, ∀ x ≠ x₀, W y x < W y x₀) (Q : PMF β) {h lam : ℝ} (hh0 : 0 < h)
    (hh1 : h < maxCondEntropy2 W Q) (hlam : 0 < lam)
    (hh : condEntropy2 (jointOfCondPMF Q (condTiltedPMF W lam)) = h)
    (yseq : ∀ n : ℕ, Fin (n + 1) → β)
    (hy : ∀ b, Tendsto (fun n ↦ (empiricalType (yseq n) b).toReal) atTop (nhds (Q b).toReal))
    (G : ∀ n : ℕ, (Fin (n + 1) → α) → ℕ)
    (hG : ∀ n, IsOptimalGuesswork (PMF.pi (fun i ↦ W (yseq n i))) (G n)) :
    Tendsto (fun n : ℕ ↦ -(1 / (n + 1 : ℝ)) *
        Real.logb 2 (singleCondGuessworkTailGt W (yseq n) (G n) h)) atTop
      (nhds (if condEntropy2 (jointOfCondPMF Q W) < h then
        condKLDiv2 (condTiltedPMF W lam) W Q else 0)) :=
  tendsto_rate_of_ite_bounds (fun n ↦ singleCondGuessworkTailGt_le_one W (yseq n) (G n) h)
    (fun _ hε ↦ singleCondGuessworkTailGt_eventually_lower_bound
      W Q yseq G huniq hh0 hh1 hlam hh hy hG hε)
    (fun hlt _ hε ↦ singleCondGuessworkTailGt_eventually_upper_bound
      W Q yseq G huniq hh0 hh1 hlam hh hy hG hlt hε)

/-- **Theorem 1 (Lower tail)**: without any full-support
assumption on `W : β → PMF α`, along `empiricalType (yseq n) → Q` and optimal rankings `G n`,
$-\frac{1}{n + 1} \log_2 \Pr\{G(\boldsymbol{X}) < 2^{(n + 1) h} \mid
\boldsymbol{Y} = \boldsymbol{y}^{(n)}\} \to
\mathbf{1}\{h < H_{Q W}(X \mid Y)\} \, D(W^{(\lambda)} \Vert W \mid Q)$. -/
theorem thm1_singleCondGuesswork_lt_tendsto {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [Nonempty α] (W : β → PMF α)
    (huniq : ∀ y, ∃ x₀, ∀ x ≠ x₀, W y x < W y x₀) (Q : PMF β) {h lam : ℝ} (hh0 : 0 < h)
    (hh1 : h < maxCondEntropy2 W Q) (hlam : 0 < lam)
    (hh : condEntropy2 (jointOfCondPMF Q (condTiltedPMF W lam)) = h)
    (yseq : ∀ n : ℕ, Fin (n + 1) → β)
    (hy : ∀ b, Tendsto (fun n ↦ (empiricalType (yseq n) b).toReal) atTop (nhds (Q b).toReal))
    (G : ∀ n : ℕ, (Fin (n + 1) → α) → ℕ)
    (hG : ∀ n, IsOptimalGuesswork (PMF.pi (fun i ↦ W (yseq n i))) (G n)) :
    Tendsto (fun n : ℕ ↦ -(1 / (n + 1 : ℝ)) *
        Real.logb 2 (singleCondGuessworkTailLt W (yseq n) (G n) h)) atTop
      (nhds (if h < condEntropy2 (jointOfCondPMF Q W) then
        condKLDiv2 (condTiltedPMF W lam) W Q else 0)) :=
  tendsto_rate_of_ite_bounds (fun n ↦ singleCondGuessworkTailLt_le_one W (yseq n) (G n) h)
    (fun _ hε ↦ singleCondGuessworkTailLt_eventually_lower_bound
      W Q yseq G huniq hh0 hh1 hlam hh hy hG hε)
    (fun hlt _ hε ↦ singleCondGuessworkTailLt_eventually_upper_bound
      W Q yseq G huniq hh0 hh1 hlam hh hy hG hlt hε)

/-- **Theorem 1 (Upper tail, unique $\lambda_{h, Q}$)**: existence and uniqueness of $\lambda > 0$
solving $H_{Q W^{(\lambda)}}(X \mid Y) = h$ together with the upper-tail log-rate limit. -/
theorem thm1_singleCondGuesswork_gt_existsUnique_tendsto {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [Nonempty α] (W : β → PMF α)
    (huniq : ∀ y, ∃ x₀, ∀ x ≠ x₀, W y x < W y x₀) (Q : PMF β) {h : ℝ} (hh0 : 0 < h)
    (hh1 : h < maxCondEntropy2 W Q) (yseq : ∀ n : ℕ, Fin (n + 1) → β)
    (hy : ∀ b, Tendsto (fun n ↦ (empiricalType (yseq n) b).toReal) atTop (nhds (Q b).toReal))
    (G : ∀ n : ℕ, (Fin (n + 1) → α) → ℕ)
    (hG : ∀ n, IsOptimalGuesswork (PMF.pi (fun i ↦ W (yseq n i))) (G n)) :
    ∃! lam : ℝ, 0 < lam ∧ condEntropy2 (jointOfCondPMF Q (condTiltedPMF W lam)) = h ∧
      Tendsto (fun n : ℕ ↦ -(1 / (n + 1 : ℝ)) *
          Real.logb 2 (singleCondGuessworkTailGt W (yseq n) (G n) h)) atTop
        (nhds (if condEntropy2 (jointOfCondPMF Q W) < h then
          condKLDiv2 (condTiltedPMF W lam) W Q else 0)) := by
  obtain ⟨lam, ⟨hlam, hh⟩, huniq_lam⟩ :=
    existsUnique_pos_condEntropy2_condTiltedPMF_eq huniq hh0 hh1
  exact ⟨lam, ⟨hlam, hh,
    thm1_singleCondGuesswork_gt_tendsto W huniq Q hh0 hh1 hlam hh yseq hy G hG⟩,
    fun lam' ⟨h1, h2, _⟩ ↦ huniq_lam lam' ⟨h1, h2⟩⟩

/-- **Theorem 1 (Lower tail, unique $\lambda_{h, Q}$)**: existence and uniqueness of $\lambda > 0$
solving $H_{Q W^{(\lambda)}}(X \mid Y) = h$ together with the lower-tail log-rate limit. -/
theorem thm1_singleCondGuesswork_lt_existsUnique_tendsto {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [Nonempty α] (W : β → PMF α)
    (huniq : ∀ y, ∃ x₀, ∀ x ≠ x₀, W y x < W y x₀) (Q : PMF β) {h : ℝ} (hh0 : 0 < h)
    (hh1 : h < maxCondEntropy2 W Q) (yseq : ∀ n : ℕ, Fin (n + 1) → β)
    (hy : ∀ b, Tendsto (fun n ↦ (empiricalType (yseq n) b).toReal) atTop (nhds (Q b).toReal))
    (G : ∀ n : ℕ, (Fin (n + 1) → α) → ℕ)
    (hG : ∀ n, IsOptimalGuesswork (PMF.pi (fun i ↦ W (yseq n i))) (G n)) :
    ∃! lam : ℝ, 0 < lam ∧ condEntropy2 (jointOfCondPMF Q (condTiltedPMF W lam)) = h ∧
      Tendsto (fun n : ℕ ↦ -(1 / (n + 1 : ℝ)) *
          Real.logb 2 (singleCondGuessworkTailLt W (yseq n) (G n) h)) atTop
        (nhds (if h < condEntropy2 (jointOfCondPMF Q W) then
          condKLDiv2 (condTiltedPMF W lam) W Q else 0)) := by
  obtain ⟨lam, ⟨hlam, hh⟩, huniq_lam⟩ :=
    existsUnique_pos_condEntropy2_condTiltedPMF_eq huniq hh0 hh1
  exact ⟨lam, ⟨hlam, hh,
    thm1_singleCondGuesswork_lt_tendsto W huniq Q hh0 hh1 hlam hh yseq hy G hG⟩,
    fun lam' ⟨h1, h2, _⟩ ↦ huniq_lam lam' ⟨h1, h2⟩⟩

/-- **Theorem 1 (Upper tail, variational exponent)**: convergence to `singleCondGuessworkExpGt`. -/
theorem thm1_singleCondGuesswork_gt_tendsto_exp {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [Nonempty α] (W : β → PMF α)
    (huniq : ∀ y, ∃ x₀, ∀ x ≠ x₀, W y x < W y x₀) (Q : PMF β) {h : ℝ} (hh0 : 0 < h)
    (hh1 : h < maxCondEntropy2 W Q) (yseq : ∀ n : ℕ, Fin (n + 1) → β)
    (hy : ∀ b, Tendsto (fun n ↦ (empiricalType (yseq n) b).toReal) atTop (nhds (Q b).toReal))
    (G : ∀ n : ℕ, (Fin (n + 1) → α) → ℕ)
    (hG : ∀ n, IsOptimalGuesswork (PMF.pi (fun i ↦ W (yseq n i))) (G n)) :
    Tendsto (fun n : ℕ ↦ -(1 / (n + 1 : ℝ)) *
        Real.logb 2 (singleCondGuessworkTailGt W (yseq n) (G n) h))
      atTop (nhds (singleCondGuessworkExpGt W Q h)) := by
  obtain ⟨lam, ⟨hlam, hh⟩, _⟩ := existsUnique_pos_condEntropy2_condTiltedPMF_eq huniq hh0 hh1
  rw [singleCondGuessworkExpGt_eq W Q hlam hh]
  exact thm1_singleCondGuesswork_gt_tendsto W huniq Q hh0 hh1 hlam hh yseq hy G hG

/-- **Theorem 1 (Lower tail, variational exponent)**: convergence to `singleCondGuessworkExpLt`. -/
theorem thm1_singleCondGuesswork_lt_tendsto_exp {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [Nonempty α] (W : β → PMF α)
    (huniq : ∀ y, ∃ x₀, ∀ x ≠ x₀, W y x < W y x₀) (Q : PMF β) {h : ℝ} (hh0 : 0 < h)
    (hh1 : h < maxCondEntropy2 W Q) (yseq : ∀ n : ℕ, Fin (n + 1) → β)
    (hy : ∀ b, Tendsto (fun n ↦ (empiricalType (yseq n) b).toReal) atTop (nhds (Q b).toReal))
    (G : ∀ n : ℕ, (Fin (n + 1) → α) → ℕ)
    (hG : ∀ n, IsOptimalGuesswork (PMF.pi (fun i ↦ W (yseq n i))) (G n)) :
    Tendsto (fun n : ℕ ↦ -(1 / (n + 1 : ℝ)) *
        Real.logb 2 (singleCondGuessworkTailLt W (yseq n) (G n) h))
      atTop (nhds (singleCondGuessworkExpLt W Q h)) := by
  obtain ⟨lam, ⟨hlam, hh⟩, _⟩ := existsUnique_pos_condEntropy2_condTiltedPMF_eq huniq hh0 hh1
  rw [singleCondGuessworkExpLt_eq W Q hlam hh]
  exact thm1_singleCondGuesswork_lt_tendsto W huniq Q hh0 hh1 hlam hh yseq hy G hG

end Theorem1

/-! ### 4. Concrete Non-Full-Support Non-Vacuity Witness -/

section NonVacuity

private def boolPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ ENNReal.ofReal (if b then p else 1 - p)) (by
    rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]; simp)

private lemma empiricalCount_altBool_eq (m : ℕ) :
    empiricalCount (fun i : Fin m ↦ decide (i.1 % 2 = 0)) true = (m + 1) / 2 ∧
      empiricalCount (fun i : Fin m ↦ decide (i.1 % 2 = 0)) false = m / 2 := by
  induction m with
  | zero => simp [empiricalCount_def]
  | succ m ih =>
    have hstep : ∀ b : Bool, empiricalCount (fun i : Fin (m + 1) ↦ decide (i.1 % 2 = 0)) b =
        empiricalCount (fun i : Fin m ↦ decide (i.1 % 2 = 0)) b +
          if decide (m % 2 = 0) = b then 1 else 0 := fun b ↦ by
      simp only [empiricalCount_def, Finset.card_filter]
      simpa using Fin.sum_univ_castSucc
        (fun i : Fin (m + 1) ↦ if decide (i.1 % 2 = 0) = b then (1 : ℕ) else 0)
    rw [hstep true, hstep false, ih.1, ih.2]
    by_cases hm : m % 2 = 0 <;> [simp [hm]; simp [hm]] <;> omega

/-- Concrete non-degenerate, non-full-support witness jointly satisfying all hypotheses (and
conclusions) of `thm1_singleCondGuesswork_gt_existsUnique_tendsto` and
`thm1_singleCondGuesswork_lt_existsUnique_tendsto`. -/
theorem thm1_nonvacuous_witness :
    ∃ (W : Bool → PMF Bool) (Q : PMF Bool) (h : ℝ)
      (yseq : ∀ n : ℕ, Fin (n + 1) → Bool) (G : ∀ n : ℕ, (Fin (n + 1) → Bool) → ℕ),
      (∃ b x, W b x = 0) ∧ (∀ y, ∃ x₀, ∀ x ≠ x₀, W y x < W y x₀) ∧
      0 < h ∧ h < maxCondEntropy2 W Q ∧
      (∀ b, Tendsto (fun n ↦ (empiricalType (yseq n) b).toReal) atTop (nhds (Q b).toReal)) ∧
      (∀ n, IsOptimalGuesswork (PMF.pi (fun i ↦ W (yseq n i))) (G n)) ∧
      (∃! lam : ℝ, 0 < lam ∧ condEntropy2 (jointOfCondPMF Q (condTiltedPMF W lam)) = h ∧
        Tendsto (fun n : ℕ ↦ -(1 / (n + 1 : ℝ)) *
          Real.logb 2 (singleCondGuessworkTailGt W (yseq n) (G n) h)) atTop
          (nhds (if condEntropy2 (jointOfCondPMF Q W) < h then
            condKLDiv2 (condTiltedPMF W lam) W Q else 0))) ∧
      (∃! lam : ℝ, 0 < lam ∧ condEntropy2 (jointOfCondPMF Q (condTiltedPMF W lam)) = h ∧
        Tendsto (fun n : ℕ ↦ -(1 / (n + 1 : ℝ)) *
          Real.logb 2 (singleCondGuessworkTailLt W (yseq n) (G n) h)) atTop
          (nhds (if h < condEntropy2 (jointOfCondPMF Q W) then
            condKLDiv2 (condTiltedPMF W lam) W Q else 0))) := by
  let W : Bool → PMF Bool := fun b ↦
    if b then boolPMF (3 / 4) (by norm_num) (by norm_num) else PMF.pure true
  let Q : PMF Bool := boolPMF (1 / 2) (by norm_num) (by norm_num)
  let yseq : ∀ n : ℕ, Fin (n + 1) → Bool := fun _ i ↦ decide (i.1 % 2 = 0)
  let G : ∀ n : ℕ, (Fin (n + 1) → Bool) → ℕ :=
    fun n ↦ optimalGuesswork (PMF.pi (fun i ↦ W (yseq n i)))
  have huniq : ∀ y, ∃ x₀, ∀ x ≠ x₀, W y x < W y x₀ := fun y ↦ ⟨true, fun x hx ↦ by
    cases x with | true => exact absurd rfl hx | false =>
    cases y with
    | false => simp [W]
    | true =>
      simp only [W, boolPMF, ↓reduceIte, PMF.ofFintype_apply, Bool.false_eq_true]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)⟩
  have hcard_false : pmfSupportCard (W false) = 1 := by
    have hset : Finset.univ.filter (fun x : Bool ↦ W false x ≠ 0) = {true} := by
      ext x; cases x <;> simp [W]
    rw [pmfSupportCard_def, hset, Finset.card_singleton]
  have hcard_true : pmfSupportCard (W true) = 2 := by
    have hset : Finset.univ.filter (fun x : Bool ↦ W true x ≠ 0) = Finset.univ := by
      ext x; cases x <;> [simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, W,
        boolPMF, ↓reduceIte, PMF.ofFintype_apply, Bool.false_eq_true];
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, W, boolPMF, ↓reduceIte,
        PMF.ofFintype_apply]] <;> exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    rw [pmfSupportCard_def, hset, Finset.card_univ, Fintype.card_bool]
  have hQ_toReal : ∀ b : Bool, (Q b).toReal = 1 / 2 := fun b ↦ by
    cases b
    · simp only [Q, boolPMF, PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte]
      rw [ENNReal.toReal_ofReal (by norm_num)]; norm_num
    · simp only [Q, boolPMF, PMF.ofFintype_apply, ↓reduceIte]
      rw [ENNReal.toReal_ofReal (by norm_num)]
  have hmax : maxCondEntropy2 W Q = 1 / 2 := by
    rw [maxCondEntropy2_def, Fintype.sum_bool, hcard_true, hcard_false,
      hQ_toReal true, hQ_toReal false]; simp
  have hh0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hh1 : (1 / 4 : ℝ) < maxCondEntropy2 W Q := by rw [hmax]; norm_num
  have hy : ∀ b, Tendsto (fun n ↦ (empiricalType (yseq n) b).toReal) atTop (nhds (Q b).toReal) := by
    intro b; rw [hQ_toReal b, Metric.tendsto_nhds]; intro ε hε
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1 : ℝ)) atTop (nhds 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
          fun n ↦ Nat.cast_add_one n)
    filter_upwards [(Metric.tendsto_nhds.mp hinv) ε hε] with n hlt
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hlt
    rw [Real.dist_eq, toReal_empiricalType_apply, Nat.cast_add_one]
    have hbounds : (n : ℝ) ≤ 2 * (empiricalCount (yseq n) b : ℝ) ∧
        2 * (empiricalCount (yseq n) b : ℝ) ≤ (n + 2 : ℝ) := by
      have hnat_b : n ≤ 2 * empiricalCount (yseq n) b ∧ 2 * empiricalCount (yseq n) b ≤ n + 2 := by
        cases b <;> [rw [(empiricalCount_altBool_eq (n + 1)).2];
          rw [(empiricalCount_altBool_eq (n + 1)).1]] <;> omega
      exact_mod_cast hnat_b
    have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hdiff : |(empiricalCount (yseq n) b : ℝ) / (n + 1 : ℝ) - 1 / 2| ≤ 1 / (n + 1 : ℝ) := by
      rw [abs_sub_le_iff]; constructor
      · rw [sub_le_iff_le_add, div_le_iff₀ hn_pos]; field_simp; linarith
      · rw [sub_le_comm, le_div_iff₀ hn_pos]; field_simp; linarith
    exact hdiff.trans_lt hlt
  have hG : ∀ n, IsOptimalGuesswork (PMF.pi (fun i ↦ W (yseq n i))) (G n) :=
    fun n ↦ isOptimalGuesswork_optimalGuesswork _
  exact ⟨W, Q, 1 / 4, yseq, G, ⟨false, false, by simp [W]⟩, huniq, hh0, hh1, hy, hG,
    thm1_singleCondGuesswork_gt_existsUnique_tendsto W huniq Q hh0 hh1 yseq hy G hG,
    thm1_singleCondGuesswork_lt_existsUnique_tendsto W huniq Q hh0 hh1 yseq hy G hG⟩

end NonVacuity

end Papers.arxiv_2608_17949

end
