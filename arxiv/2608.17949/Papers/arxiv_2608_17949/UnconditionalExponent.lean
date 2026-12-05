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

import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Unconditional Guesswork Tail Exponents (`arXiv:2608.17949v1`, Section 3, Proposition 1 & Remark 1)

Asymptotic finite-blocklength tail-exponent convergence for optimal unconditional guesswork
(Proposition 1), Arikan–Markov upper-bound optimality at
$\rho = 1/\lambda_h - 1$ (Remark 1), and a concrete non-vacuous witness on `Bool`, proved strictly
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `prop1_uncondGuesswork_gt_tendsto`, `prop1_uncondGuesswork_lt_tendsto`: support-generalized
  asymptotic upper- and lower-tail exponents under unique maximizer.
- `prop1_uncondGuesswork_gt_existsUnique_tendsto`, `prop1_uncondGuesswork_lt_existsUnique_tendsto`:
  full-support paper statement combining unique $\lambda_h > 0$ and tail-exponent convergence.
- `prop1_uncondGuesswork_gt_tendsto_exp`, `prop1_uncondGuesswork_lt_tendsto_exp`: convergence to the
  variational guesswork exponents `uncondGuessworkExpGt` and `uncondGuessworkExpLt`.
- `remark1_arikan_optimal_rho`: Remark 1 optimality of $\rho = 1/\lambda_h - 1$ and finite-$n$
  Arikan–Markov upper bound.
- `prop1_nonvacuous_witness`: non-degenerate witness on `Bool` jointly satisfying all hypotheses of
  Proposition 1.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Topology
open Filter InformationTheory Set

namespace Papers.arxiv_2608_17949

/-! ### 1. Local Type-Approximation and Continuity Helpers -/

section Helpers

private lemma two_le_pmfSupportCard_of_pos_logb {α : Type*} [Fintype α] {P : PMF α}
    (hpos : 0 < Real.logb 2 (pmfSupportCard P)) : 2 ≤ pmfSupportCard P := by
  have h1 := pmfSupportCard_pos P
  by_contra hlt
  have heq : pmfSupportCard P = 1 := by omega
  rw [heq, Nat.cast_one, Real.logb_one] at hpos
  exact lt_irrefl 0 hpos

private lemma pmfSupportCard_eq_card_of_fullSupport {α : Type*} [Fintype α] {P : PMF α}
    (hP : ∀ x, P x ≠ 0) : pmfSupportCard P = Fintype.card α := by
  classical simp [pmfSupportCard_def, hP]

private lemma exists_lt_of_continuousOn_Ioi {f : ℝ → ℝ} {a b B : ℝ}
    (hf : ContinuousOn f (Set.Ioi 0)) (ha : 0 ≤ a) (hab : a < b) (hfb : f b < B) :
    ∃ t : ℝ, a < t ∧ t < b ∧ f t < B := by
  have hb : b ∈ Set.Ioi (0 : ℝ) := lt_of_le_of_lt ha hab
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp (hf.continuousAt (Ioi_mem_nhds hb)) (B - f b) (sub_pos.mpr hfb)
  let t : ℝ := b - min (b - a) δ / 2
  have hmin_pos : 0 < min (b - a) δ := lt_min (sub_pos.mpr hab) hδ_pos
  have hdist : dist t b < δ := by
    rw [Real.dist_eq, show t - b = -(min (b - a) δ / 2) by dsimp [t]; ring,
      abs_neg, abs_of_pos (half_pos hmin_pos)]
    linarith [min_le_right (b - a) δ]
  have hft := hδ hdist
  rw [Real.dist_eq] at hft
  exact ⟨t, by dsimp [t]; linarith [min_le_left (b - a) δ],
    by dsimp [t]; linarith, by linarith [(le_abs_self _).trans_lt hft]⟩

private lemma exists_gt_of_continuousOn_Ioi {f : ℝ → ℝ} {a b B : ℝ}
    (hf : ContinuousOn f (Set.Ioi 0)) (ha : 0 < a) (hab : a < b) (hfa : f a < B) :
    ∃ t : ℝ, a < t ∧ t < b ∧ f t < B := by
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp (hf.continuousAt (Ioi_mem_nhds ha)) (B - f a) (sub_pos.mpr hfa)
  let t : ℝ := a + min (b - a) δ / 2
  have hmin_pos : 0 < min (b - a) δ := lt_min (sub_pos.mpr hab) hδ_pos
  have hdist : dist t a < δ := by
    rw [Real.dist_eq, show t - a = min (b - a) δ / 2 by dsimp [t]; ring,
      abs_of_pos (half_pos hmin_pos)]
    linarith [min_le_right (b - a) δ]
  have hft := hδ hdist
  rw [Real.dist_eq] at hft
  exact ⟨t, by dsimp [t]; linarith,
    by dsimp [t]; linarith [min_le_left (b - a) δ], by linarith [(le_abs_self _).trans_lt hft]⟩

private lemma exists_nType_seq_approx {α : Type*} [Fintype α] [DecidableEq α]
    {P R : PMF α} (hRP : SuppLe R P) :
    ∃ Q : ℕ → PMF α,
      (∀ n, Q n ∈ nTypes (n + 1) α) ∧
      (∀ n, SuppLe (Q n) P) ∧
      Tendsto (fun n ↦ pmfEntropy2 (Q n)) atTop (nhds (pmfEntropy2 R)) ∧
      Tendsto (fun n ↦ pmfCrossEntropy2 (Q n) P) atTop (nhds (pmfCrossEntropy2 R P)) ∧
      Tendsto (fun n ↦ pmfKLDiv2 (Q n) P) atTop (nhds (pmfKLDiv2 R P)) := by
  let Q : ℕ → PMF α := fun n ↦ (exists_nType_approx (n := n + 1) R).choose
  have hmem : ∀ n, Q n ∈ nTypes (n + 1) α :=
    fun n ↦ (exists_nType_approx (n := n + 1) R).choose_spec.1
  have hsuppR : ∀ n, SuppLe (Q n) R :=
    fun n ↦ (exists_nType_approx (n := n + 1) R).choose_spec.2.1
  have hsuppP : ∀ n, SuppLe (Q n) P := fun n a hPa ↦ hsuppR n a (hRP a hPa)
  have hbound : ∀ n a, |(Q n a).toReal - (R a).toReal| ≤
      (Fintype.card α : ℝ) / ((n + 1 : ℕ) : ℝ) :=
    fun n ↦ (exists_nType_approx (n := n + 1) R).choose_spec.2.2
  have htoReal : ∀ a : α, Tendsto (fun n ↦ (Q n a).toReal) atTop (nhds (R a).toReal) := fun a ↦ by
    have hrad : Tendsto (fun n : ℕ ↦ (Fintype.card α : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    exact Metric.tendsto_nhds.mpr fun ε hε ↦ by
      filter_upwards [(Metric.tendsto_nhds.mp hrad) ε hε] with n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn
      rw [Real.dist_eq]
      exact (hbound n a).trans_lt hn
  exact ⟨Q, hmem, hsuppP, tendsto_pmfEntropy2_of_tendsto_toReal htoReal,
    tendsto_pmfCrossEntropy2_of_tendsto_toReal htoReal,
    tendsto_pmfKLDiv2_of_tendsto_toReal hsuppP hRP htoReal⟩

private lemma neg_one_div_mul_eq_neg_div (k x : ℝ) : -(1 / k) * x = -x / k := by ring

end Helpers

/-! ### 2. Proposition 1: Unconditional Guesswork Tail Exponents -/

section Proposition1

/-- **Proposition 1 (Upper-tail convergence)**: for any finite source
`P : PMF α` with a unique maximizer, threshold $h \in (0, \log_2 |\mathrm{supp}(P)|)$, tilting
parameter $\lambda > 0$ solving $H(P^{(\lambda)}) = h$, and sequence of optimal guesswork rankings
`G n`, the normalized upper-tail log-probability converges to
$D(P^{(\lambda)} \Vert P) \cdot \mathbf{1}\{h > H(P)\}$. -/
theorem prop1_uncondGuesswork_gt_tendsto {α : Type*} [Fintype α]
    (P : PMF α) (huniq : ∃ x₀, ∀ x ≠ x₀, P x < P x₀) {h lam : ℝ} (hh0 : 0 < h)
    (hh1 : h < Real.logb 2 (pmfSupportCard P)) (hlam : 0 < lam)
    (hh : pmfEntropy2 (tiltedPMF P lam) = h)
    (G : ∀ n : ℕ, (Fin (n + 1) → α) → ℕ)
    (hG : ∀ n, IsOptimalGuesswork (PMF.pi (fun _ : Fin (n + 1) ↦ P)) (G n)) :
    Tendsto (fun n : ℕ ↦ -(1 / (n + 1 : ℝ)) * Real.logb 2 (uncondGuessworkTailGt P (G n) h))
      atTop (nhds (if pmfEntropy2 P < h then pmfKLDiv2 (tiltedPMF P lam) P else 0)) := by
  classical
  obtain ⟨x₀, hx₀⟩ := huniq
  have hcard2 : 2 ≤ pmfSupportCard P := two_le_pmfSupportCard_of_pos_logb (hh0.trans hh1)
  have hantiH := strictAntiOn_pmfEntropy2_tiltedPMF_of_unique_max hx₀ hcard2
  have hantiC := strictAntiOn_pmfCrossEntropy2_tiltedPMF_of_unique_max hx₀ hcard2
  have hcontH := continuousOn_pmfEntropy2_tiltedPMF P
  have hcontD := continuousOn_pmfKLDiv2_tiltedPMF P
  let L : ℝ := if pmfEntropy2 P < h then pmfKLDiv2 (tiltedPMF P lam) P else 0
  let lam₀ : ℝ := if pmfEntropy2 P < h then lam else 1
  have hlam₀_pos : 0 < lam₀ := by dsimp [lam₀]; split_ifs <;> linarith
  have hL_eq : pmfKLDiv2 (tiltedPMF P lam₀) P = L := by
    dsimp [lam₀, L]; split_ifs <;> simp [tiltedPMF_one]
  have hH_lam₀ : h ≤ pmfEntropy2 (tiltedPMF P lam₀) := by
    dsimp [lam₀]; split_ifs with hgt
    · exact hh.ge
    · rw [tiltedPMF_one]; exact not_lt.mp hgt
  have hlower_bound : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (-(n + 1 : ℝ) * (L + ε / 2)) / ((n + 2 : ℝ) ^ Fintype.card α) ≤
        uncondGuessworkTailGt P (G n) h := fun ε hε ↦ by
    obtain ⟨lam₁, hlam₁_pos, hlam₁_lt, hD₁_lt⟩ := exists_lt_of_continuousOn_Ioi hcontD le_rfl
      hlam₀_pos (show pmfKLDiv2 (tiltedPMF P lam₀) P < L + ε / 2 by linarith)
    have hH₁_gt : h < pmfEntropy2 (tiltedPMF P lam₁) :=
      lt_of_le_of_lt hH_lam₀ (hantiH hlam₁_pos hlam₀_pos hlam₁_lt)
    obtain ⟨lam₂, hlam₁_lt₂, _, hH₂_gt⟩ := exists_gt_of_continuousOn_Ioi
      (f := fun t ↦ -pmfEntropy2 (tiltedPMF P t)) hcontH.neg hlam₁_pos
      (lt_add_one lam₁) (show -pmfEntropy2 (tiltedPMF P lam₁) < -h by linarith)
    have hlam₂_pos : 0 < lam₂ := hlam₁_pos.trans hlam₁_lt₂
    have hH₂ : h < pmfEntropy2 (tiltedPMF P lam₂) := by linarith
    have hC_lt : pmfCrossEntropy2 (tiltedPMF P lam₂) P < pmfCrossEntropy2 (tiltedPMF P lam₁) P :=
      hantiC hlam₁_pos hlam₂_pos hlam₁_lt₂
    obtain ⟨Q, hQ_mem, hQ_supp, _, hQ_C, hQ_D⟩ :=
      exists_nType_seq_approx (suppLe_tiltedPMF_self P hlam₁_pos.ne')
    obtain ⟨Q', hQ'_mem, hQ'_supp, hQ'_H, hQ'_C, _⟩ :=
      exists_nType_seq_approx (suppLe_tiltedPMF_self P hlam₂_pos.ne')
    let δ_H : ℝ := (pmfEntropy2 (tiltedPMF P lam₂) - h) / 2
    have hδ_H : 0 < δ_H := by dsimp [δ_H]; linarith
    obtain ⟨N_poly, hN_poly⟩ := exists_nat_poly_lt_rpow (d := Fintype.card α) (γ := δ_H) hδ_H
    have hev_C : ∀ᶠ n : ℕ in atTop, pmfCrossEntropy2 (Q' n) P < pmfCrossEntropy2 (Q n) P := by
      have hdiff := hQ_C.sub hQ'_C
      filter_upwards [hdiff.eventually (lt_mem_nhds (sub_pos.mpr hC_lt))] with n hn
      linarith
    filter_upwards [hev_C, hQ'_H.eventually (lt_mem_nhds (show h + δ_H <
        pmfEntropy2 (tiltedPMF P lam₂) by dsimp [δ_H]; linarith)),
      hQ_D.eventually (gt_mem_nhds hD₁_lt), eventually_ge_atTop N_poly] with n hCn hH'n hDn hnN
    have hn_cast : ((n + 1 : ℕ) : ℝ) = (n + 1 : ℝ) := by push_cast; ring
    have hn2_cast : (n : ℝ) + 1 + 1 = (n + 2 : ℝ) := by ring
    have hden_pos : 0 < ((n + 2 : ℝ) ^ Fintype.card α) := by positivity
    have hlow_gt : (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * h) <
        (guessworkTypeLower (n + 1) P (Q n) : ℝ) := by
      have hrpow_lt : (2 : ℝ) ^ ((n + 1 : ℝ) * h) <
          (2 : ℝ) ^ ((n + 1 : ℝ) * (h + δ_H)) / ((n + 2 : ℝ) ^ Fintype.card α) := by
        rw [lt_div_iff₀ hden_pos]
        refine (mul_lt_mul_of_pos_left (hN_poly n hnN)
          (Real.rpow_pos_of_pos zero_lt_two _)).trans_eq ?_
        rw [← Real.rpow_add zero_lt_two]; congr 1; ring
      have hrpow_le : (2 : ℝ) ^ ((n + 1 : ℝ) * (h + δ_H)) / ((n + 2 : ℝ) ^ Fintype.card α) ≤
          (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * pmfEntropy2 (Q' n)) /
            ((((n + 1 : ℕ) : ℝ) + 1) ^ Fintype.card α) := by
        rw [hn_cast, hn2_cast]
        exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two
          (mul_le_mul_of_nonneg_left hH'n.le (by positivity))) hden_pos.le
      have hcard_ge := card_typeClass_ge_div_rpow_pmfEntropy2 (hQ'_mem n)
      have hcard_le : ((typeClass (n := n + 1) (Q' n)).card : ℝ) ≤
          (guessworkTypeLower (n + 1) P (Q n) : ℝ) := by
        exact_mod_cast card_typeClass_le_guessworkTypeLower (hQ'_mem n) (hQ'_supp n)
          ((guessTypeLt_iff ..).mpr hCn)
      rw [hn_cast]; linarith
    have htail_ge : ∑ x ∈ typeClass (n := n + 1) (Q n),
        (PMF.pi (fun _ : Fin (n + 1) ↦ P) x).toReal ≤ uncondGuessworkTailGt P (G n) h :=
      sum_toReal_pi_typeClass_le_uncondGuessworkTailGt fun x hx ↦ by
        have hx_eq : empiricalType x = Q n := mem_typeClass_iff.mp hx
        have hG_gt : (guessworkTypeLower (n + 1) P (Q n) : ℝ) < (G n x : ℝ) := by
          exact_mod_cast hx_eq ▸ guessworkTypeLower_lt_of_isOptimalGuesswork (hG n)
            (hx_eq.symm ▸ hQ_supp n)
        exact hlow_gt.trans hG_gt
    have hck := sum_toReal_pi_typeClass_ge_div_rpow_pmfKLDiv2 (hQ_mem n) (hQ_supp n)
    rw [hn_cast, hn2_cast] at hck
    exact (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonpos_left hDn.le (by linarith : -(n + 1 : ℝ) ≤ 0))) hden_pos.le).trans
      (hck.trans htail_ge)
  have hpos_ev : ∀ᶠ n : ℕ in atTop, 0 < uncondGuessworkTailGt P (G n) h :=
    eventually_pos_of_div_rpow_le (hlower_bound 1 zero_lt_one)
  refine tendsto_of_eventually_Icc fun ε hε ↦ ?_
  have hupper : ∀ᶠ n : ℕ in atTop,
      -(1 / (n + 1 : ℝ)) * Real.logb 2 (uncondGuessworkTailGt P (G n) h) ≤ L + ε := by
    filter_upwards [eventually_neg_div_logb_le_of_div_rpow_le (hlower_bound ε hε) (half_pos hε)]
      with n hn
    rw [neg_one_div_mul_eq_neg_div]; linarith
  have hlower : ∀ᶠ n : ℕ in atTop,
      L - ε ≤ -(1 / (n + 1 : ℝ)) * Real.logb 2 (uncondGuessworkTailGt P (G n) h) := by
    by_cases hgt : pmfEntropy2 P < h
    · have hL : L = pmfKLDiv2 (tiltedPMF P lam) P := by simp [L, hgt]
      have hlam1 : lam < 1 := lt_one_of_pmfEntropy2_lt_tiltedPMF hlam (hh.symm ▸ hgt)
      obtain ⟨lam₁, hlam_lt, hlam₁_lt1, hD₁_gt⟩ := exists_gt_of_continuousOn_Ioi
        (f := fun t ↦ -pmfKLDiv2 (tiltedPMF P t) P) hcontD.neg hlam hlam1
        (show -pmfKLDiv2 (tiltedPMF P lam) P < -(L - ε / 2) by linarith)
      have hlam₁_pos : 0 < lam₁ := hlam.trans hlam_lt
      let h₁ : ℝ := pmfEntropy2 (tiltedPMF P lam₁)
      have hh₁_lt : h₁ < h := hh ▸ hantiH hlam hlam₁_pos hlam_lt
      have hH_lt_h₁ : pmfEntropy2 P < h₁ := by
        simpa only [tiltedPMF_one] using hantiH hlam₁_pos zero_lt_one hlam₁_lt1
      obtain ⟨N₀, hN₀⟩ := exists_nat_le_sSup_pmfEntropy2_of_uncondGuesswork_gt P h
        (ε := h - h₁) (sub_pos.mpr hh₁_lt)
      have htail_le : ∀ᶠ n : ℕ in atTop, uncondGuessworkTailGt P (G n) h ≤
          ((n + 2 : ℝ) ^ Fintype.card α) * (2 : ℝ) ^ (-(n + 1 : ℝ) * (L - ε / 2)) := by
        filter_upwards [eventually_ge_atTop N₀] with n hnN
        have hmul := uncondGuessworkTailGt_le_mul_rpow (n := n + 1) (P := P) (G := G n) (h := h)
          (c := L - ε / 2) fun x hsupp hGx ↦ by
            have hGx' : (2 : ℝ) ^ ((n + 1 : ℝ) * h) < (G n x : ℝ) := by
              simpa only [Nat.cast_add, Nat.cast_one] using hGx
            have hsup : h₁ ≤ sSup (pmfEntropy2 '' {Q' : PMF α |
                SuppLe Q' P ∧ guessTypeLe P Q' (empiricalType x)}) := by
              linarith [hN₀ n hnN (G n) (hG n) x hsupp hGx']
            have hexp : pmfKLDiv2 (tiltedPMF P lam₁) P ≤ pmfKLDiv2 (empiricalType x) P := by
              have heq := uncondGuessworkExpGt_eq P (h := h₁) hlam₁_pos rfl
              simp only [hH_lt_h₁, ↓reduceIte] at heq
              rw [← heq, uncondGuessworkExpGt_def]
              refine csInf_le ⟨0, ?_⟩ ⟨empiricalType x, hsupp, hsup, rfl⟩
              rintro _ ⟨Q', hQ', _, rfl⟩
              exact pmfKLDiv2_nonneg_of_support hQ'
            linarith
        rw [Nat.cast_add, Nat.cast_one, show (n : ℝ) + 1 + 1 = (n + 2 : ℝ) by ring] at hmul
        exact hmul
      filter_upwards [eventually_le_neg_div_logb_of_le_mul_rpow hpos_ev htail_le (half_pos hε)]
        with n hn
      rw [neg_one_div_mul_eq_neg_div]; linarith
    · have hL : L = 0 := by simp [L, hgt]
      filter_upwards [hpos_ev] with n hpos
      rw [hL, neg_one_div_mul_eq_neg_div]
      linarith [neg_div_logb_nonneg_of_pos_of_le_one hpos
        (uncondGuessworkTailGt_le_one P (G n) h) (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ))]
  filter_upwards [hlower, hupper] with n hl hu
  exact ⟨hl, hu⟩

/-- **Proposition 1 (Lower-tail convergence)**: for any finite source
`P : PMF α` with a unique maximizer, threshold $h \in (0, \log_2 |\mathrm{supp}(P)|)$, tilting
parameter $\lambda > 0$ solving $H(P^{(\lambda)}) = h$, and sequence of optimal guesswork rankings
`G n`, the normalized lower-tail log-probability converges to
$D(P^{(\lambda)} \Vert P) \cdot \mathbf{1}\{h < H(P)\}$. -/
theorem prop1_uncondGuesswork_lt_tendsto {α : Type*} [Fintype α]
    (P : PMF α) (huniq : ∃ x₀, ∀ x ≠ x₀, P x < P x₀) {h lam : ℝ} (hh0 : 0 < h)
    (hh1 : h < Real.logb 2 (pmfSupportCard P)) (hlam : 0 < lam)
    (hh : pmfEntropy2 (tiltedPMF P lam) = h)
    (G : ∀ n : ℕ, (Fin (n + 1) → α) → ℕ)
    (hG : ∀ n, IsOptimalGuesswork (PMF.pi (fun _ : Fin (n + 1) ↦ P)) (G n)) :
    Tendsto (fun n : ℕ ↦ -(1 / (n + 1 : ℝ)) * Real.logb 2 (uncondGuessworkTailLt P (G n) h))
      atTop (nhds (if h < pmfEntropy2 P then pmfKLDiv2 (tiltedPMF P lam) P else 0)) := by
  classical
  have ⟨x₀, hx₀⟩ := huniq
  have hcard2 : 2 ≤ pmfSupportCard P := two_le_pmfSupportCard_of_pos_logb (hh0.trans hh1)
  have hantiH := strictAntiOn_pmfEntropy2_tiltedPMF_of_unique_max hx₀ hcard2
  have hantiC := strictAntiOn_pmfCrossEntropy2_tiltedPMF_of_unique_max hx₀ hcard2
  have hcontH := continuousOn_pmfEntropy2_tiltedPMF P
  have hcontD := continuousOn_pmfKLDiv2_tiltedPMF P
  let L : ℝ := if h < pmfEntropy2 P then pmfKLDiv2 (tiltedPMF P lam) P else 0
  let lam₀ : ℝ := if h < pmfEntropy2 P then lam else 1
  have hlam₀_pos : 0 < lam₀ := by dsimp [lam₀]; split_ifs <;> linarith
  have hL_eq : pmfKLDiv2 (tiltedPMF P lam₀) P = L := by
    dsimp [lam₀, L]; split_ifs <;> simp [tiltedPMF_one]
  have hH_lam₀ : pmfEntropy2 (tiltedPMF P lam₀) ≤ h := by
    dsimp [lam₀]; split_ifs with hlt
    · exact hh.le
    · rw [tiltedPMF_one]; exact not_lt.mp hlt
  have hlower_bound : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (-(n + 1 : ℝ) * (L + ε / 2)) / ((n + 2 : ℝ) ^ Fintype.card α) ≤
        uncondGuessworkTailLt P (G n) h := fun ε hε ↦ by
    obtain ⟨lam₁, hlam₀_lt₁, _, hD₁_lt⟩ := exists_gt_of_continuousOn_Ioi hcontD hlam₀_pos
      (lt_add_one lam₀) (show pmfKLDiv2 (tiltedPMF P lam₀) P < L + ε / 2 by linarith)
    have hlam₁_pos : 0 < lam₁ := hlam₀_pos.trans hlam₀_lt₁
    have hH₁_lt : pmfEntropy2 (tiltedPMF P lam₁) < h :=
      lt_of_lt_of_le (hantiH hlam₀_pos hlam₁_pos hlam₀_lt₁) hH_lam₀
    obtain ⟨lam₂, hlam₂_pos, hlam₂_lt₁, hH₂_lt⟩ := exists_lt_of_continuousOn_Ioi hcontH le_rfl
      hlam₁_pos hH₁_lt
    have hC_lt : pmfCrossEntropy2 (tiltedPMF P lam₁) P < pmfCrossEntropy2 (tiltedPMF P lam₂) P :=
      hantiC hlam₂_pos hlam₁_pos hlam₂_lt₁
    obtain ⟨Q, hQ_mem, hQ_supp, _, hQ_C, hQ_D⟩ :=
      exists_nType_seq_approx (suppLe_tiltedPMF_self P hlam₁_pos.ne')
    let δ_H : ℝ := h - pmfEntropy2 (tiltedPMF P lam₂)
    have hδ_H : 0 < δ_H := sub_pos.mpr hH₂_lt
    obtain ⟨N_poly, hN_poly⟩ := exists_nat_poly_lt_rpow (d := Fintype.card α) (γ := δ_H) hδ_H
    filter_upwards [hQ_C.eventually (gt_mem_nhds hC_lt), hQ_D.eventually (gt_mem_nhds hD₁_lt),
      eventually_ge_atTop N_poly] with n hCn hDn hnN
    have hn_cast : ((n + 1 : ℕ) : ℝ) = (n + 1 : ℝ) := by push_cast; ring
    have hn2_cast : (n : ℝ) + 1 + 1 = (n + 2 : ℝ) := by ring
    have hden_pos : 0 < ((n + 2 : ℝ) ^ Fintype.card α) := by positivity
    have hsup_le : sSup (pmfEntropy2 '' {Q' : PMF α | SuppLe Q' P ∧ guessTypeLe P Q' (Q n)}) ≤
        pmfEntropy2 (tiltedPMF P lam₂) := by
      rw [← sSup_pmfEntropy2_guessTypeLe_tiltedPMF P hlam₂_pos]
      refine csSup_le_csSup ⟨Real.logb 2 (Fintype.card α), by
          rintro _ ⟨R, _, rfl⟩; exact pmfEntropy2_le_logb_card R⟩
        ⟨pmfEntropy2 (Q n), Q n, ⟨hQ_supp n, (guessTypeLe_iff ..).mpr le_rfl⟩, rfl⟩ ?_
      rintro _ ⟨Q', ⟨hQ'P, hle⟩, rfl⟩
      exact ⟨Q', ⟨hQ'P, (guessTypeLe_iff ..).mpr (((guessTypeLe_iff ..).mp hle).trans hCn.le)⟩, rfl⟩
    have hup_lt : (guessworkTypeUpper (n + 1) P (Q n) : ℝ) <
        (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * h) := by
      have h1 := guessworkTypeUpper_le_mul_rpow_sSup (n := n + 1) P (Q n)
      rw [hn_cast] at h1 ⊢
      rw [hn2_cast] at h1
      calc (guessworkTypeUpper (n + 1) P (Q n) : ℝ)
          ≤ ((n + 2 : ℝ) ^ Fintype.card α) *
              (2 : ℝ) ^ ((n + 1 : ℝ) * pmfEntropy2 (tiltedPMF P lam₂)) :=
            h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two
              (mul_le_mul_of_nonneg_left hsup_le (by positivity))) hden_pos.le)
        _ < (2 : ℝ) ^ ((n + 1 : ℝ) * δ_H) *
              (2 : ℝ) ^ ((n + 1 : ℝ) * pmfEntropy2 (tiltedPMF P lam₂)) :=
            mul_lt_mul_of_pos_right (hN_poly n hnN) (Real.rpow_pos_of_pos zero_lt_two _)
        _ = (2 : ℝ) ^ ((n + 1 : ℝ) * h) := by
            rw [← Real.rpow_add zero_lt_two]; congr 1; dsimp [δ_H]; ring
    have htail_ge : ∑ x ∈ typeClass (n := n + 1) (Q n),
        (PMF.pi (fun _ : Fin (n + 1) ↦ P) x).toReal ≤ uncondGuessworkTailLt P (G n) h :=
      sum_toReal_pi_typeClass_le_uncondGuessworkTailLt fun x hx ↦ by
        have hx_eq : empiricalType x = Q n := mem_typeClass_iff.mp hx
        have hG_le : (G n x : ℝ) ≤ (guessworkTypeUpper (n + 1) P (Q n) : ℝ) := by
          exact_mod_cast hx_eq ▸ le_guessworkTypeUpper_of_isOptimalGuesswork (hG n)
            (hx_eq.symm ▸ hQ_supp n)
        exact hG_le.trans_lt hup_lt
    have hck := sum_toReal_pi_typeClass_ge_div_rpow_pmfKLDiv2 (hQ_mem n) (hQ_supp n)
    rw [hn_cast, hn2_cast] at hck
    exact (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonpos_left hDn.le (by linarith : -(n + 1 : ℝ) ≤ 0))) hden_pos.le).trans
      (hck.trans htail_ge)
  have hpos_ev : ∀ᶠ n : ℕ in atTop, 0 < uncondGuessworkTailLt P (G n) h :=
    eventually_pos_of_div_rpow_le (hlower_bound 1 zero_lt_one)
  refine tendsto_of_eventually_Icc fun ε hε ↦ ?_
  have hupper : ∀ᶠ n : ℕ in atTop,
      -(1 / (n + 1 : ℝ)) * Real.logb 2 (uncondGuessworkTailLt P (G n) h) ≤ L + ε := by
    filter_upwards [eventually_neg_div_logb_le_of_div_rpow_le (hlower_bound ε hε) (half_pos hε)]
      with n hn
    rw [neg_one_div_mul_eq_neg_div]; linarith
  have hlower : ∀ᶠ n : ℕ in atTop,
      L - ε ≤ -(1 / (n + 1 : ℝ)) * Real.logb 2 (uncondGuessworkTailLt P (G n) h) := by
    by_cases hlt : h < pmfEntropy2 P
    · have hL : L = pmfKLDiv2 (tiltedPMF P lam) P := by simp [L, hlt]
      have h1lam : 1 < lam := one_lt_of_tiltedPMF_lt_pmfEntropy2 hlam (hh.symm ▸ hlt)
      obtain ⟨lam₁, h1_lt₁, hlam₁_lt, hD₁_gt⟩ := exists_lt_of_continuousOn_Ioi
        (f := fun t ↦ -pmfKLDiv2 (tiltedPMF P t) P) hcontD.neg zero_le_one h1lam
        (show -pmfKLDiv2 (tiltedPMF P lam) P < -(L - ε / 2) by linarith)
      have hlam₁_pos : 0 < lam₁ := zero_lt_one.trans h1_lt₁
      let h₁ : ℝ := pmfEntropy2 (tiltedPMF P lam₁)
      have hh_lt_h₁ : h < h₁ := hh ▸ hantiH hlam₁_pos hlam hlam₁_lt
      have hh₁_lt_H : h₁ < pmfEntropy2 P := by
        simpa only [tiltedPMF_one] using hantiH zero_lt_one hlam₁_pos h1_lt₁
      obtain ⟨N₀, hN₀⟩ := exists_nat_pmfEntropy2_le_of_uncondGuesswork_lt P huniq hh0
        (ε := h₁ - h) (sub_pos.mpr hh_lt_h₁)
      have htail_le : ∀ᶠ n : ℕ in atTop, uncondGuessworkTailLt P (G n) h ≤
          ((n + 2 : ℝ) ^ Fintype.card α) * (2 : ℝ) ^ (-(n + 1 : ℝ) * (L - ε / 2)) := by
        filter_upwards [eventually_ge_atTop N₀] with n hnN
        have hmul := uncondGuessworkTailLt_le_mul_rpow (n := n + 1) (P := P) (G := G n) (h := h)
          (c := L - ε / 2) fun x hsupp hGx ↦ by
            have hGx' : (G n x : ℝ) < (2 : ℝ) ^ ((n + 1 : ℝ) * h) := by
              simpa only [Nat.cast_add, Nat.cast_one] using hGx
            have hH_le : pmfEntropy2 (empiricalType x) ≤ h₁ := by
              linarith [hN₀ n hnN (G n) (hG n) x hsupp hGx']
            linarith [pmfKLDiv2_tiltedPMF_le_of_pmfEntropy2_le hsupp hlam₁_pos
              (rfl : pmfEntropy2 (tiltedPMF P lam₁) = h₁) hh₁_lt_H hH_le]
        rw [Nat.cast_add, Nat.cast_one, show (n : ℝ) + 1 + 1 = (n + 2 : ℝ) by ring] at hmul
        exact hmul
      filter_upwards [eventually_le_neg_div_logb_of_le_mul_rpow hpos_ev htail_le (half_pos hε)]
        with n hn
      rw [neg_one_div_mul_eq_neg_div]; linarith
    · have hL : L = 0 := by simp [L, hlt]
      filter_upwards [hpos_ev] with n hpos
      rw [hL, neg_one_div_mul_eq_neg_div]
      linarith [neg_div_logb_nonneg_of_pos_of_le_one hpos
        (uncondGuessworkTailLt_le_one P (G n) h) (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ))]
  filter_upwards [hlower, hupper] with n hl hu
  exact ⟨hl, hu⟩

/-- **Proposition 1 (Full-support upper-tail existence, uniqueness, and convergence)**: for a
full-support source `P : PMF α` with a unique maximizer and $h \in (0, \log_2 |\alpha|)$, there
exists a unique $\lambda > 0$ solving $H(P^{(\lambda)}) = h$, and the normalized upper-tail
log-probability converges to $D(P^{(\lambda)} \Vert P) \cdot \mathbf{1}\{h > H(P)\}$. -/
theorem prop1_uncondGuesswork_gt_existsUnique_tendsto {α : Type*} [Fintype α]
    (P : PMF α) (hP : ∀ x, P x ≠ 0) (huniq : ∃ x₀, ∀ x ≠ x₀, P x < P x₀)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < Real.logb 2 (Fintype.card α))
    (G : ∀ n : ℕ, (Fin (n + 1) → α) → ℕ)
    (hG : ∀ n, IsOptimalGuesswork (PMF.pi (fun _ : Fin (n + 1) ↦ P)) (G n)) :
    ∃! lam : ℝ, 0 < lam ∧ pmfEntropy2 (tiltedPMF P lam) = h ∧
      Tendsto (fun n : ℕ ↦ -(1 / (n + 1 : ℝ)) * Real.logb 2 (uncondGuessworkTailGt P (G n) h))
        atTop (nhds (if pmfEntropy2 P < h then pmfKLDiv2 (tiltedPMF P lam) P else 0)) := by
  have ⟨_, hx₀⟩ := huniq
  have hh1' : h < Real.logb 2 (pmfSupportCard P) := by
    rwa [pmfSupportCard_eq_card_of_fullSupport hP]
  obtain ⟨lam, ⟨hlam, hh⟩, hlam_uniq⟩ := existsUnique_pos_pmfEntropy2_tiltedPMF_eq hx₀ hh0 hh1'
  exact ⟨lam, ⟨hlam, hh, prop1_uncondGuesswork_gt_tendsto P huniq hh0 hh1' hlam hh G hG⟩,
    fun lam' ⟨hlam', hh', _⟩ ↦ hlam_uniq lam' ⟨hlam', hh'⟩⟩

/-- **Proposition 1 (Full-support lower-tail existence, uniqueness, and convergence)**: for a
full-support source `P : PMF α` with a unique maximizer and $h \in (0, \log_2 |\alpha|)$, there
exists a unique $\lambda > 0$ solving $H(P^{(\lambda)}) = h$, and the normalized lower-tail
log-probability converges to $D(P^{(\lambda)} \Vert P) \cdot \mathbf{1}\{h < H(P)\}$. -/
theorem prop1_uncondGuesswork_lt_existsUnique_tendsto {α : Type*} [Fintype α]
    (P : PMF α) (hP : ∀ x, P x ≠ 0) (huniq : ∃ x₀, ∀ x ≠ x₀, P x < P x₀)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < Real.logb 2 (Fintype.card α))
    (G : ∀ n : ℕ, (Fin (n + 1) → α) → ℕ)
    (hG : ∀ n, IsOptimalGuesswork (PMF.pi (fun _ : Fin (n + 1) ↦ P)) (G n)) :
    ∃! lam : ℝ, 0 < lam ∧ pmfEntropy2 (tiltedPMF P lam) = h ∧
      Tendsto (fun n : ℕ ↦ -(1 / (n + 1 : ℝ)) * Real.logb 2 (uncondGuessworkTailLt P (G n) h))
        atTop (nhds (if h < pmfEntropy2 P then pmfKLDiv2 (tiltedPMF P lam) P else 0)) := by
  have ⟨_, hx₀⟩ := huniq
  have hh1' : h < Real.logb 2 (pmfSupportCard P) := by
    rwa [pmfSupportCard_eq_card_of_fullSupport hP]
  obtain ⟨lam, ⟨hlam, hh⟩, hlam_uniq⟩ := existsUnique_pos_pmfEntropy2_tiltedPMF_eq hx₀ hh0 hh1'
  exact ⟨lam, ⟨hlam, hh, prop1_uncondGuesswork_lt_tendsto P huniq hh0 hh1' hlam hh G hG⟩,
    fun lam' ⟨hlam', hh', _⟩ ↦ hlam_uniq lam' ⟨hlam', hh'⟩⟩

/-- Convergence of the normalized unconditional upper-tail log-probability to the variational
exponent `uncondGuessworkExpGt P h`. -/
theorem prop1_uncondGuesswork_gt_tendsto_exp {α : Type*} [Fintype α]
    (P : PMF α) (huniq : ∃ x₀, ∀ x ≠ x₀, P x < P x₀) {h : ℝ} (hh0 : 0 < h)
    (hh1 : h < Real.logb 2 (pmfSupportCard P))
    (G : ∀ n : ℕ, (Fin (n + 1) → α) → ℕ)
    (hG : ∀ n, IsOptimalGuesswork (PMF.pi (fun _ : Fin (n + 1) ↦ P)) (G n)) :
    Tendsto (fun n : ℕ ↦ -(1 / (n + 1 : ℝ)) * Real.logb 2 (uncondGuessworkTailGt P (G n) h))
      atTop (nhds (uncondGuessworkExpGt P h)) := by
  have ⟨_, hx₀⟩ := huniq
  obtain ⟨lam, ⟨hlam, hh⟩, _⟩ := existsUnique_pos_pmfEntropy2_tiltedPMF_eq hx₀ hh0 hh1
  rw [uncondGuessworkExpGt_eq P hlam hh]
  exact prop1_uncondGuesswork_gt_tendsto P huniq hh0 hh1 hlam hh G hG

/-- Convergence of the normalized unconditional lower-tail log-probability to the variational
exponent `uncondGuessworkExpLt P h`. -/
theorem prop1_uncondGuesswork_lt_tendsto_exp {α : Type*} [Fintype α]
    (P : PMF α) (huniq : ∃ x₀, ∀ x ≠ x₀, P x < P x₀) {h : ℝ} (hh0 : 0 < h)
    (hh1 : h < Real.logb 2 (pmfSupportCard P))
    (G : ∀ n : ℕ, (Fin (n + 1) → α) → ℕ)
    (hG : ∀ n, IsOptimalGuesswork (PMF.pi (fun _ : Fin (n + 1) ↦ P)) (G n)) :
    Tendsto (fun n : ℕ ↦ -(1 / (n + 1 : ℝ)) * Real.logb 2 (uncondGuessworkTailLt P (G n) h))
      atTop (nhds (uncondGuessworkExpLt P h)) := by
  have ⟨_, hx₀⟩ := huniq
  obtain ⟨lam, ⟨hlam, hh⟩, _⟩ := existsUnique_pos_pmfEntropy2_tiltedPMF_eq hx₀ hh0 hh1
  rw [uncondGuessworkExpLt_eq P hlam hh]
  exact prop1_uncondGuesswork_lt_tendsto P huniq hh0 hh1 hlam hh G hG

end Proposition1

/-! ### 3. Remark 1: Optimal Arikan–Markov Parameter and Non-Vacuity Witness -/

section Remark1AndWitness

/-- **Remark 1 (Optimal Arikan–Markov parameter and finite-$n$ upper bound)**: when
$H(P) < h = H(P^{(\lambda)})$ with $\lambda > 0$, the moment parameter $\rho = 1/\lambda - 1 > 0$
globally maximizes `arikanMarkovExp P h` over $(0, \infty)$ with optimal value
$D(P^{(\lambda)} \Vert P)$, yielding the finite-blocklength upper bound
$\Pr\{G(\boldsymbol{X}) > 2^{(n + 1) h}\} \le 2^{-(n + 1) D(P^{(\lambda)} \Vert P)}$ for every
optimal guesswork ranking `G n`. -/
theorem remark1_arikan_optimal_rho {α : Type*} [Fintype α] (P : PMF α) {h lam : ℝ}
    (hgt : pmfEntropy2 P < h) (hlam : 0 < lam) (hh : pmfEntropy2 (tiltedPMF P lam) = h)
    (G : ∀ n : ℕ, (Fin (n + 1) → α) → ℕ)
    (hG : ∀ n, IsOptimalGuesswork (PMF.pi (fun _ : Fin (n + 1) ↦ P)) (G n)) :
    let ρ : ℝ := 1 / lam - 1
    0 < ρ ∧ arikanMarkovExp P h ρ = pmfKLDiv2 (tiltedPMF P lam) P ∧
      (∀ ρ' > 0, arikanMarkovExp P h ρ' ≤ arikanMarkovExp P h ρ) ∧
      ∀ n : ℕ, uncondGuessworkTailGt P (G n) h ≤
        (2 : ℝ) ^ (-((n + 1 : ℝ)) * pmfKLDiv2 (tiltedPMF P lam) P) := by
  dsimp only
  have hlam1 : lam < 1 := lt_one_of_pmfEntropy2_lt_tiltedPMF hlam (hh.symm ▸ hgt)
  have hρ_pos : 0 < 1 / lam - 1 := sub_pos.mpr ((one_lt_div hlam).mpr hlam1)
  have heq := arikanMarkovExp_eq_pmfKLDiv2_tiltedPMF P hlam hh
  refine ⟨hρ_pos, heq, fun ρ' hρ' ↦ heq.symm ▸ arikanMarkovExp_le_pmfKLDiv2_tiltedPMF P hlam hh hρ',
    fun n ↦ ?_⟩
  have hbound := guesswork_tail_le_arikan (hG n) hρ_pos h
  rw [heq, Nat.cast_add, Nat.cast_one] at hbound
  exact hbound

/-- **Non-vacuity witness for Proposition 1**: the non-uniform binary distribution
$(3/4, 1/4)$ on `Bool` with threshold $h = 1/2 \in (0, \log_2 2)$ and canonical optimal rankings
jointly satisfies all hypotheses of both `prop1_uncondGuesswork_gt_existsUnique_tendsto` and
`prop1_uncondGuesswork_lt_existsUnique_tendsto`. -/
theorem prop1_nonvacuous_witness :
    ∃ (P : PMF Bool) (h : ℝ) (G : ∀ n : ℕ, (Fin (n + 1) → Bool) → ℕ),
      (∀ x, P x ≠ 0) ∧ (∃ x₀, ∀ x ≠ x₀, P x < P x₀) ∧
      0 < h ∧ h < Real.logb 2 (Fintype.card Bool) ∧
      (∀ n, IsOptimalGuesswork (PMF.pi (fun _ : Fin (n + 1) ↦ P)) (G n)) ∧
      (∃! lam : ℝ, 0 < lam ∧ pmfEntropy2 (tiltedPMF P lam) = h ∧
        Tendsto (fun n : ℕ ↦ -(1 / (n + 1 : ℝ)) * Real.logb 2 (uncondGuessworkTailGt P (G n) h))
          atTop (nhds (if pmfEntropy2 P < h then pmfKLDiv2 (tiltedPMF P lam) P else 0))) ∧
      (∃! lam : ℝ, 0 < lam ∧ pmfEntropy2 (tiltedPMF P lam) = h ∧
        Tendsto (fun n : ℕ ↦ -(1 / (n + 1 : ℝ)) * Real.logb 2 (uncondGuessworkTailLt P (G n) h))
          atTop (nhds (if h < pmfEntropy2 P then pmfKLDiv2 (tiltedPMF P lam) P else 0))) := by
  let P : PMF Bool := PMF.ofFintype
    (fun b : Bool ↦ if b then ENNReal.ofReal (3 / 4) else ENNReal.ofReal (1 / 4))
    (by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num)
  have hP : ∀ x : Bool, P x ≠ 0 := fun x ↦ by cases x <;> simp [P]
  have huniq : ∃ x₀ : Bool, ∀ x ≠ x₀, P x < P x₀ := ⟨true, fun x hx ↦ by
    cases x
    · simp only [P, PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    · exact absurd rfl hx⟩
  have hh0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hh1 : (1 / 2 : ℝ) < Real.logb 2 (Fintype.card Bool) := by
    rw [Fintype.card_bool, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two]; norm_num
  let G : ∀ n : ℕ, (Fin (n + 1) → Bool) → ℕ :=
    fun n ↦ optimalGuesswork (PMF.pi (fun _ : Fin (n + 1) ↦ P))
  have hG : ∀ n, IsOptimalGuesswork (PMF.pi (fun _ : Fin (n + 1) ↦ P)) (G n) :=
    fun n ↦ isOptimalGuesswork_optimalGuesswork _
  exact ⟨P, 1 / 2, G, hP, huniq, hh0, hh1, hG,
    prop1_uncondGuesswork_gt_existsUnique_tendsto P hP huniq hh0 hh1 G hG,
    prop1_uncondGuesswork_lt_existsUnique_tendsto P hP huniq hh0 hh1 G hG⟩

end Remark1AndWitness

end Papers.arxiv_2608_17949

end
