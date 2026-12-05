module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack J. Mayo, "Minimax-Optimal Small-Loss
   Bounds for Online Linear Optimisation on $\ell_p$ Balls", arXiv:2610.36097 (v1),
   https://arxiv.org/abs/2610.36097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36097.SupportGeometry
public import Papers.arxiv_2610_36097.Learners

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Unknown-Width Impossibility for FTL-Competitive Deterministic Learners

Formalization of Proposition `prop:unknown-width` from Jack J. Mayo,
*Minimax-Optimal Small-Loss Bounds for Online Linear Optimisation on $\ell_p$ Balls*
(`arXiv:2610.36097v1`, `olo_paper_ftl_core.tex`, `olo_paper_one_clock_proofs.tex:863-904`),
under standard Lean axioms only.
-/

public section

noncomputable section

open Filter Finset Set
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2610_36097

section UnknownWidth

private lemma lpPowerBregman_eq_zero_iff {p : ℝ} (hp : 1 < p) (a b : ℝ) :
    Convex.lpPowerBregman p a b = 0 ↔ a = b := by
  constructor
  · intro h0
    by_contra hne
    let m := (a + b) / 2
    have hmono := Convex.strictMono_lpPowerDeriv hp
    have ham := Convex.lpPowerBregman_nonneg hp a m
    have hmb := Convex.lpPowerBregman_nonneg hp m b
    rw [Convex.lpPowerBregman_apply] at h0 ham hmb
    rcases lt_or_gt_of_ne hne with hab | hba
    · have hm1 : a < m := by dsimp [m]; linarith
      have hm2 : m < b := by dsimp [m]; linarith
      have hd := hmono hm2
      nlinarith
    · have hm1 : b < m := by dsimp [m]; linarith
      have hm2 : m < a := by dsimp [m]; linarith
      have hd := hmono hm1
      nlinarith
  · rintro rfl; exact Convex.lpPowerBregman_self p a

private lemma inner_lt_supportFun_of_ne_ftlSelect {d : ℕ} {p : ℝ} (hp : 1 < p)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ lpBall d p) (hy : y ≠ 0) (hne : x ≠ ftlSelect p y) :
    ⟪x, y⟫_ℝ < supportFun p y := by
  have hle : ⟪x, y⟫_ℝ ≤ supportFun p y := inner_le_supportFun_of_mem_lpBall hp hx
  refine lt_of_le_of_ne hle fun heq ↦ hne ?_
  let b := ftlSelect p y
  have hy_pos : 0 < supportFun p y := (supportFun_pos_iff hp y).2 hy
  have hb_norm : primalNorm p b = 1 := primalNorm_ftlSelect_eq_one hp hy
  have hx_norm : primalNorm p x ≤ 1 := mem_lpBall_iff.1 hx
  have hr : 1 < dualExp p := (dualExp_holderConjugate hp).symm.lt
  have hconj := dualExp_holderConjugate hp
  have hgrad_b : ∀ i : Fin d, Convex.lpPowerDeriv p (b.ofLp i) = y.ofLp i / supportFun p y := by
    intro i
    dsimp [b]
    rw [ftlSelect_apply, WithLp.ofLp_toLp, Convex.lpVecNormGrad_apply, ← supportFun_apply]
    set s := y.ofLp i
    set hy_r := supportFun p y ^ (dualExp p - 1)
    have hhy_r : 0 < hy_r := Real.rpow_pos_of_pos hy_pos _
    have hexp : (dualExp p - 1) * (p - 1) = 1 := by
      have hsum := hconj.inv_add_inv_eq_one
      have h1 : p ≠ 0 := (zero_lt_one.trans hp).ne'
      have h2 : dualExp p ≠ 0 := (zero_lt_one.trans hr).ne'
      field_simp [h1, h2] at hsum ⊢
      linarith
    have hpow_hy : hy_r ^ (p - 1) = supportFun p y := by
      dsimp [hy_r]
      rw [← Real.rpow_mul hy_pos.le, hexp, Real.rpow_one]
    rcases lt_trichotomy s 0 with hs0 | hs0 | hs0
    · have hsign : Real.sign s = -1 := Real.sign_of_neg hs0
      have hsgn : Real.sign (Convex.lpPowerDeriv (dualExp p) s / hy_r) = -1 := by
        rw [Convex.lpPowerDeriv_of_neg hs0]
        exact Real.sign_of_neg (div_neg_of_neg_of_pos (neg_lt_zero.2
          (Real.rpow_pos_of_pos (neg_pos.2 hs0) _)) hhy_r)
      rw [Convex.lpPowerDeriv_eq_sign_mul, hsgn, Convex.lpPowerDeriv_eq_sign_mul,
        hsign, abs_div, abs_mul, abs_neg, abs_one, one_mul,
        abs_of_pos (Real.rpow_pos_of_pos (abs_pos.2 hs0.ne) _), abs_of_pos hhy_r,
        Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) _) hhy_r.le, ← Real.rpow_mul (abs_nonneg _),
        hexp, Real.rpow_one, hpow_hy, mul_div_assoc', neg_one_mul,
        show -|s| = s by rw [abs_of_neg hs0, neg_neg]]
    · rw [hs0]; simp
    · have hsign : Real.sign s = 1 := Real.sign_of_pos hs0
      have hsgn : Real.sign (Convex.lpPowerDeriv (dualExp p) s / hy_r) = 1 := by
        rw [Convex.lpPowerDeriv_of_pos hs0]
        exact Real.sign_of_pos (div_pos (Real.rpow_pos_of_pos hs0 _) hhy_r)
      rw [Convex.lpPowerDeriv_eq_sign_mul, hsgn, Convex.lpPowerDeriv_eq_sign_mul,
        hsign, abs_div, abs_mul, abs_one, one_mul,
        abs_of_pos (Real.rpow_pos_of_pos (abs_pos.2 hs0.ne') _), abs_of_pos hhy_r, one_mul,
        Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) _) hhy_r.le, ← Real.rpow_mul (abs_nonneg _),
        hexp, Real.rpow_one, hpow_hy, abs_of_pos hs0]
  have hbr_sum : Convex.lpPowerSumBregman p x.ofLp b.ofLp ≤ 0 := by
    rw [Convex.lpPowerSumBregman_eq_sub]
    have hPx : Convex.lpPowerSum p x.ofLp ≤ 1 / p := by
      rw [Convex.lpPowerSum_apply]
      simp_rw [Convex.lpPower_apply]
      rw [← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ (zero_lt_one.trans hp).le
      have h1 : (primalNorm p x) ^ p = ∑ i : Fin d, |x.ofLp i| ^ p := by
        rw [primalNorm_apply]; exact Convex.lpVecNorm_rpow (zero_lt_one.trans hp).ne' x.ofLp
      rw [← h1]
      exact Real.rpow_le_one (primalNorm_nonneg p x) hx_norm (zero_lt_one.trans hp).le
    have hPb : Convex.lpPowerSum p b.ofLp = 1 / p := by
      rw [Convex.lpPowerSum_apply]
      simp_rw [Convex.lpPower_apply]
      rw [← Finset.sum_div]
      have h1 : (primalNorm p b) ^ p = ∑ i : Fin d, |b.ofLp i| ^ p := by
        rw [primalNorm_apply]; exact Convex.lpVecNorm_rpow (zero_lt_one.trans hp).ne' b.ofLp
      rw [← h1, hb_norm, Real.one_rpow]
    have hlin : ∑ i : Fin d, Convex.lpPowerDeriv p (b.ofLp i) * (x.ofLp i - b.ofLp i) = 0 := by
      simp_rw [hgrad_b, div_mul_eq_mul_div, ← Finset.sum_div, mul_sub]
      have hxy : ∑ i : Fin d, y.ofLp i * x.ofLp i = ⟪x, y⟫_ℝ := by
        simp [PiLp.inner_apply]
      have hby : ∑ i : Fin d, y.ofLp i * b.ofLp i = ⟪b, y⟫_ℝ := by
        simp [PiLp.inner_apply]
      rw [Finset.sum_sub_distrib, hxy, hby, heq]
      have hby2 : ⟪b, y⟫_ℝ = supportFun p y := by dsimp [b]; exact inner_ftlSelect_self hp y
      rw [hby2, sub_self, zero_div]
    linarith
  have hbr_0 : ∀ i : Fin d, Convex.lpPowerBregman p (x.ofLp i) (b.ofLp i) = 0 := by
    rw [Convex.lpPowerSumBregman_apply] at hbr_sum
    have hge : 0 ≤ ∑ i : Fin d, Convex.lpPowerBregman p (x.ofLp i) (b.ofLp i) :=
      Finset.sum_nonneg fun i _ ↦ Convex.lpPowerBregman_nonneg hp _ _
    have hsum0 : ∑ i : Fin d, Convex.lpPowerBregman p (x.ofLp i) (b.ofLp i) = 0 :=
      le_antisymm hbr_sum hge
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ Convex.lpPowerBregman_nonneg hp _ _)).1
      hsum0 i (Finset.mem_univ i)
  ext i
  exact (lpPowerBregman_eq_zero_iff hp _ _).1 (hbr_0 i)

private lemma sum_range_two_mul (f : ℕ → ℝ) (M : ℕ) :
    ∑ t ∈ Finset.range (2 * M), f t = ∑ j : Fin M, (f (2 * j.1) + f (2 * j.1 + 1)) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    ring

/-- Proposition `prop:unknown-width` (first claim): if a deterministic causal learner on
`lpBall d p` satisfies `Reg_T ≤ K * Reg_T^{FTL}` for all finite loss sequences (of arbitrary norm)
with a finite constant `K`, then at every history with `Y_t ≠ 0` it must play `f(Y_t)`. -/
theorem unknown_width_ftl_forced {d : ℕ} {p : ℝ} (hp : 1 < p)
    (x : ℕ → (ℕ → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (hx : IsCausalAction d (lpBall d p) x)
    (K : ℝ) (hcomp : ∀ θ T, regret p (fun t ↦ x t θ) θ T ≤ K * ftlRegret p θ T)
    (hist : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (hY : negCumLoss hist t ≠ 0) :
    x t hist = ftlSelect p (negCumLoss hist t) := by
  obtain ⟨hx_mem, hx_caus⟩ := (isCausalAction_def _ _ _).1 hx
  by_contra hne
  let Y := negCumLoss hist t
  let a := x t hist
  have ha_mem : a ∈ lpBall d p := hx_mem t hist
  have hgap : 0 < supportFun p Y - ⟪a, Y⟫_ℝ :=
    sub_pos.2 (inner_lt_supportFun_of_ne_ftlSelect hp ha_mem hY hne)
  have hY_pos : 0 < supportFun p Y := (supportFun_pos_iff hp Y).2 hY
  let M : ℝ := max 0 (K * ftlRegret p hist t - regret p (fun s ↦ x s hist) hist t) + 1
  let L : ℝ := M * supportFun p Y / (supportFun p Y - ⟪a, Y⟫_ℝ)
  have hL_pos : 0 < L := by dsimp [L, M]; positivity
  let θ : ℕ → EuclideanSpace ℝ (Fin d) :=
    fun s ↦ if s = t then -(L / supportFun p Y) • Y else hist s
  have hagree : ∀ s < t, θ s = hist s := fun s hs ↦ by simp [θ, hs.ne]
  have hx_eq : ∀ s ≤ t, x s θ = x s hist := fun s hs ↦
    hx_caus s θ hist fun j hj ↦ hagree j (hj.trans_le hs)
  have hY_t : negCumLoss θ t = Y := by
    dsimp [Y]
    rw [negCumLoss_apply, negCumLoss_apply]
    congr 1
    exact Finset.sum_congr rfl fun s hs ↦ hagree s (Finset.mem_range.1 hs)
  have hY_succ : negCumLoss θ (t + 1) = (1 + L / supportFun p Y) • Y := by
    rw [negCumLoss_succ, hY_t]
    have hlast : θ t = -(L / supportFun p Y) • Y := by dsimp [θ]; rw [ite_eq_left rfl]
    rw [hlast, sub_eq_add_neg, neg_smul, neg_neg]
    calc Y + (L / supportFun p Y) • Y
        = (1 : ℝ) • Y + (L / supportFun p Y) • Y := by rw [one_smul]
      _ = (1 + L / supportFun p Y) • Y := (add_smul _ _ _).symm
  have hftl_eq : ftlRegret p θ (t + 1) = ftlRegret p hist t := by
    have hftlt : ftlRegret p θ t = ftlRegret p hist t := by
      rw [ftlRegret_apply, ftlRegret_apply, regret_apply, regret_apply, hY_t]
      dsimp [Y]
      congr 1
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hss : s < t := Finset.mem_range.1 hs
      rw [hagree s hss, ftlSeq_apply, ftlSeq_apply]
      congr 2
      rw [negCumLoss_apply, negCumLoss_apply]
      congr 1
      exact Finset.sum_congr rfl fun j hj ↦ hagree j ((Finset.mem_range.1 hj).trans hss)
    have hsucc := ftlRegret_succ hp θ t
    rw [hftlt, hY_t, hY_succ, supportBregman_apply,
      supportFun_smul hp, abs_of_pos (by positivity : 0 < 1 + L / supportFun p Y),
      inner_smul_right, inner_ftlSelect_self hp Y] at hsucc
    linarith
  have hreg_eq : regret p (fun s ↦ x s θ) θ (t + 1) =
      regret p (fun s ↦ x s hist) hist t + M := by
    have hregt : regret p (fun s ↦ x s θ) θ t = regret p (fun s ↦ x s hist) hist t := by
      rw [regret_apply, regret_apply, hY_t]
      dsimp [Y]
      congr 1
      exact Finset.sum_congr rfl fun s hs ↦ by
        have hss : s < t := Finset.mem_range.1 hs
        rw [hx_eq s hss.le, hagree s hss]
    rw [regret_apply, Finset.sum_range_succ, hY_succ, supportFun_smul hp,
      abs_of_pos (by positivity : 0 < 1 + L / supportFun p Y), one_add_mul]
    have hprev : ∑ s ∈ Finset.range t, ⟪x s θ, θ s⟫_ℝ =
        regret p (fun s ↦ x s hist) hist t - supportFun p Y := by
      rw [← hregt, regret_apply, hY_t]; ring
    have hlast : θ t = -(L / supportFun p Y) • Y := by dsimp [θ]; rw [ite_eq_left rfl]
    rw [hprev, hx_eq t le_rfl, hlast, neg_smul, inner_neg_right, inner_smul_right]
    have hM_eq : (L / supportFun p Y) * (supportFun p Y - ⟪a, Y⟫_ℝ) = M := by
      dsimp [L]; field_simp [hY_pos.ne', hgap.ne']
    have ha_eq : ⟪x t hist, Y⟫_ℝ = ⟪a, Y⟫_ℝ := rfl
    rw [ha_eq]
    linarith
  have hbound := hcomp θ (t + 1)
  rw [hreg_eq, hftl_eq] at hbound
  have hM_lt : K * ftlRegret p hist t - regret p (fun s ↦ x s hist) hist t < M := by
    dsimp [M]; linarith [le_max_right (0 : ℝ) (K * ftlRegret p hist t -
      regret p (fun s ↦ x s hist) hist t)]
  linarith

/-- Proposition `prop:unknown-width` (second claim): for `d ≥ 1` and `p ≥ 2`, no deterministic
causal learner on `lpBall d p` can simultaneously satisfy `Reg_T ≤ K * Reg_T^{FTL}` over arbitrary
loss sequences and `Reg_T ≤ C * (1 + W_p(Δ_T, d))` over all sequences with `h(θ_t) ≤ 1`. -/
theorem unknown_width_incompatible {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    (x : ℕ → (ℕ → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (hx : IsCausalAction d (lpBall d p) x)
    (K : ℝ) (hcomp : ∀ θ T, regret p (fun t ↦ x t θ) θ T ≤ K * ftlRegret p θ T) :
    ¬ ∃ C : ℝ, ∀ θ T, (∀ t < T, supportFun p (θ t) ≤ 1) →
      regret p (fun t ↦ x t θ) θ T ≤ C * (1 + widthProfile p (slack p θ T) d) := by
  obtain ⟨_, hx_caus⟩ := (isCausalAction_def _ _ _).1 hx
  rintro ⟨C, hC⟩
  have hp1 : 1 < p := by linarith
  let e0 : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun i : Fin d ↦ if i.1 = 0 then (1 : ℝ) else 0)
  have he0_norm : supportFun p e0 = 1 := by
    have hr : 0 < dualExp p := (dualExp_holderConjugate hp1).symm.pos
    rw [supportFun_apply, Convex.lpVecNorm_apply]
    have hsum : ∑ i : Fin d, |e0.ofLp i| ^ dualExp p = 1 := by
      have hmem0 : (⟨0, hd⟩ : Fin d) ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.add_sum_erase Finset.univ _ hmem0]
      have h0 : |e0.ofLp ⟨0, hd⟩| ^ dualExp p = 1 := by simp [e0]
      have hrest : ∑ i ∈ Finset.univ.erase ⟨0, hd⟩, |e0.ofLp i| ^ dualExp p = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hne : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.1 hi).1 (Fin.ext h)
          simp [e0, hne, Real.zero_rpow hr.ne']
      linarith
    rw [hsum, Real.one_rpow]
  let seq : ∀ {M : ℕ}, (Fin M → Bool) → ℕ → EuclideanSpace ℝ (Fin d) := fun {M} σ t ↦
    if h : t / 2 < M then
      let sgn : ℝ := if σ ⟨t / 2, h⟩ then 1 else -1
      (if Even t then sgn else -sgn) • e0
    else 0
  have hseq_norm : ∀ M (σ : Fin M → Bool) t, supportFun p (seq σ t) ≤ 1 := by
    intro M σ t
    dsimp [seq]
    split_ifs with h1 h2
    · rw [supportFun_smul hp1, he0_norm, mul_one, abs_one]
    · rw [supportFun_smul hp1, he0_norm, mul_one, abs_neg, abs_one]
    · rw [supportFun_smul hp1, he0_norm, mul_one, abs_neg, abs_one]
    · rw [supportFun_smul hp1, he0_norm, mul_one, abs_neg, abs_neg, abs_one]
    · rw [supportFun_zero hp1]; exact zero_le_one
  have hY_even : ∀ M (σ : Fin M → Bool) (j : ℕ), j ≤ M → negCumLoss (seq σ) (2 * j) = 0 := by
    intro M σ j _
    induction j with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, negCumLoss_succ, negCumLoss_succ, ih (by omega)]
      simp only [zero_sub]
      by_cases hlt : k < M
      · have h0 : (2 * k) / 2 < M := by omega
        have h1 : (2 * k + 1) / 2 < M := by omega
        have he : Even (2 * k) := even_two_mul k
        have ho : ¬ Even (2 * k + 1) := Nat.not_even_two_mul_add_one k
        have hidx0 : (⟨(2 * k) / 2, h0⟩ : Fin M) = ⟨k, hlt⟩ := by
          refine Fin.ext ?_; dsimp; omega
        have hidx1 : (⟨(2 * k + 1) / 2, h1⟩ : Fin M) = ⟨k, hlt⟩ := by
          refine Fin.ext ?_; dsimp; omega
        have hseq0 : seq σ (2 * k) = (if σ ⟨k, hlt⟩ then (1 : ℝ) else -1) • e0 := by
          dsimp [seq]
          rw [dite_eq_left_of_eq_true (eq_true h0), ite_eq_left he, hidx0]
        have hseq1 : seq σ (2 * k + 1) = -(if σ ⟨k, hlt⟩ then (1 : ℝ) else -1) • e0 := by
          dsimp [seq]
          rw [dite_eq_left_of_eq_true (eq_true h1), ite_eq_right ho, hidx1]
        rw [hseq0, hseq1, neg_smul, sub_eq_add_neg, neg_neg, neg_add_cancel]
      · have h0 : ¬ (2 * k) / 2 < M := by omega
        have h1 : ¬ (2 * k + 1) / 2 < M := by omega
        have hseq0 : seq σ (2 * k) = 0 := by
          dsimp [seq]; rw [dite_eq_right_of_eq_false (eq_false h0)]
        have hseq1 : seq σ (2 * k + 1) = 0 := by
          dsimp [seq]; rw [dite_eq_right_of_eq_false (eq_false h1)]
        simp [hseq0, hseq1]
  have hodd_one : ∀ M (σ : Fin M → Bool) (j : Fin M),
      ⟪x (2 * j.1 + 1) (seq σ), seq σ (2 * j.1 + 1)⟫_ℝ = 1 := by
    intro M σ j
    have hj_lt : (2 * j.1) / 2 < M := by omega
    have hj1_lt : (2 * j.1 + 1) / 2 < M := by omega
    have hidx0 : (⟨(2 * j.1) / 2, hj_lt⟩ : Fin M) = j :=
      Fin.ext (Nat.mul_div_right _ zero_lt_two)
    have hidx1 : (⟨(2 * j.1 + 1) / 2, hj1_lt⟩ : Fin M) = j := by
      apply Fin.ext; change (2 * j.1 + 1) / 2 = j.1; omega
    have hseq0 : seq σ (2 * j.1) = (if σ j then (1 : ℝ) else -1) • e0 := by
      dsimp [seq]
      rw [dite_eq_left_of_eq_true (eq_true hj_lt), ite_eq_left (even_two_mul j.1), hidx0]
    have hseq1 : seq σ (2 * j.1 + 1) = -seq σ (2 * j.1) := by
      dsimp [seq]
      rw [dite_eq_left_of_eq_true (eq_true hj_lt), dite_eq_left_of_eq_true (eq_true hj1_lt),
        ite_eq_left (even_two_mul j.1), ite_eq_right (Nat.not_even_two_mul_add_one j.1),
        hidx0, hidx1, neg_smul]
    have hY1 : negCumLoss (seq σ) (2 * j.1 + 1) = -seq σ (2 * j.1) := by
      rw [negCumLoss_succ, hY_even M σ j.1 j.2.le, zero_sub]
    have hY1_nz : negCumLoss (seq σ) (2 * j.1 + 1) ≠ 0 := by
      intro h0_eq
      have := congrArg (supportFun p) h0_eq
      rw [hY1, supportFun_neg, hseq0, supportFun_smul hp1, he0_norm, mul_one,
        supportFun_zero hp1] at this
      split_ifs at this <;> norm_num at this
    have hx_forced := unknown_width_ftl_forced hp1 x hx K hcomp (seq σ) (2 * j.1 + 1) hY1_nz
    rw [hx_forced, hY1, hseq1, inner_ftlSelect_self hp1, supportFun_neg, hseq0,
      supportFun_smul hp1, he0_norm, mul_one]
    split_ifs <;> norm_num
  have heven_zero : ∀ M (j : Fin M),
      ∑ σ : Fin M → Bool, ⟪x (2 * j.1) (seq σ), seq σ (2 * j.1)⟫_ℝ = 0 := by
    intro M j
    let flip : (Fin M → Bool) → (Fin M → Bool) := fun σ ↦ Function.update σ j (!σ j)
    have hflip_inv : Function.Involutive flip := fun σ ↦ by
      ext k
      dsimp [flip]
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [Function.update_of_ne hkj]
    have hx_flip : ∀ σ, x (2 * j.1) (seq (flip σ)) = x (2 * j.1) (seq σ) := fun σ ↦ by
      refine hx_caus (2 * j.1) _ _ fun s hs ↦ ?_
      have hsj : s / 2 < j.1 := by omega
      have hsM : s / 2 < M := hsj.trans j.2
      dsimp [seq]
      rw [dite_eq_left_of_eq_true (eq_true hsM), dite_eq_left_of_eq_true (eq_true hsM)]
      have hne : (⟨s / 2, hsM⟩ : Fin M) ≠ j := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp [flip, Function.update_of_ne hne]
    have hθ_flip : ∀ σ, seq (flip σ) (2 * j.1) = -seq σ (2 * j.1) := fun σ ↦ by
      have hjM : (2 * j.1) / 2 < M := by omega
      have h0 : (⟨(2 * j.1) / 2, hjM⟩ : Fin M) = j :=
        Fin.ext (Nat.mul_div_right _ zero_lt_two)
      dsimp [seq]
      rw [dite_eq_left_of_eq_true (eq_true hjM), dite_eq_left_of_eq_true (eq_true hjM),
        ite_eq_left (even_two_mul j.1), h0]
      dsimp [flip]
      by_cases hσ : σ j = true <;> simp [hσ, neg_smul]
    have hsum_eq : ∑ σ : Fin M → Bool, ⟪x (2 * j.1) (seq σ), seq σ (2 * j.1)⟫_ℝ =
        ∑ σ : Fin M → Bool, -⟪x (2 * j.1) (seq σ), seq σ (2 * j.1)⟫_ℝ := by
      calc ∑ σ : Fin M → Bool, ⟪x (2 * j.1) (seq σ), seq σ (2 * j.1)⟫_ℝ
          = ∑ σ : Fin M → Bool, ⟪x (2 * j.1) (seq (flip σ)), seq (flip σ) (2 * j.1)⟫_ℝ :=
            (Equiv.sum_comp ⟨flip, flip, hflip_inv, hflip_inv⟩ _).symm
        _ = ∑ σ : Fin M → Bool, -⟪x (2 * j.1) (seq σ), seq σ (2 * j.1)⟫_ℝ :=
            Finset.sum_congr rfl fun σ _ ↦ by rw [hx_flip σ, hθ_flip σ, inner_neg_right]
    rw [Finset.sum_neg_distrib] at hsum_eq
    linarith
  have hC_ge : ∀ M : ℕ, 1 ≤ M → (M : ℝ) ≤
      C * (1 + (d : ℝ) ^ (1 / 2 - 1 / p) * Real.sqrt (2 * M)) := by
    intro M hM1
    have hsum_reg : ∑ σ : Fin M → Bool, regret p (fun t ↦ x t (seq σ)) (seq σ) (2 * M) =
        (2 ^ M : ℝ) * (M : ℝ) := by
      have hpair : ∀ σ : Fin M → Bool,
          regret p (fun t ↦ x t (seq σ)) (seq σ) (2 * M) =
            ∑ j : Fin M,
              (⟪x (2 * j.1) (seq σ), seq σ (2 * j.1)⟫_ℝ +
               ⟪x (2 * j.1 + 1) (seq σ), seq σ (2 * j.1 + 1)⟫_ℝ) := fun σ ↦ by
        rw [regret_apply, hY_even M σ M le_rfl, supportFun_zero hp1, add_zero]
        exact sum_range_two_mul (fun t ↦ ⟪x t (seq σ), seq σ t⟫_ℝ) M
      calc ∑ σ : Fin M → Bool, regret p (fun t ↦ x t (seq σ)) (seq σ) (2 * M)
          = ∑ σ : Fin M → Bool, ∑ j : Fin M,
              (⟪x (2 * j.1) (seq σ), seq σ (2 * j.1)⟫_ℝ +
               ⟪x (2 * j.1 + 1) (seq σ), seq σ (2 * j.1 + 1)⟫_ℝ) :=
            Finset.sum_congr rfl fun σ _ ↦ hpair σ
        _ = ∑ j : Fin M, (∑ σ : Fin M → Bool, ⟪x (2 * j.1) (seq σ), seq σ (2 * j.1)⟫_ℝ +
              ∑ σ : Fin M → Bool, ⟪x (2 * j.1 + 1) (seq σ), seq σ (2 * j.1 + 1)⟫_ℝ) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_add_distrib
        _ = ∑ j : Fin M, (0 + (2 ^ M : ℝ)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [heven_zero M j, Finset.sum_congr rfl fun σ _ ↦ hodd_one M σ j, Finset.sum_const,
              Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
            simp
        _ = (2 ^ M : ℝ) * (M : ℝ) := by simp [mul_comm]
    have hex_σ : ∃ σ : Fin M → Bool,
        (M : ℝ) ≤ regret p (fun t ↦ x t (seq σ)) (seq σ) (2 * M) := by
      by_contra hlt
      push Not at hlt
      have hs := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun σ _ ↦ hlt σ
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hs
      linarith
    obtain ⟨σ, hσ⟩ := hex_σ
    have hbd := hC (seq σ) (2 * M) fun t _ ↦ hseq_norm M σ t
    have hΔ : slack p (seq σ) (2 * M) = 2 * (M : ℝ) := by
      rw [slack_apply, hY_even M σ M le_rfl, supportFun_zero hp1, sub_zero, cumLossNorm_apply]
      have hnorm1 : ∀ t < 2 * M, supportFun p (seq σ t) = 1 := fun t ht ↦ by
        have htd : t / 2 < M := by omega
        dsimp [seq]; rw [dite_eq_left_of_eq_true (eq_true htd)]
        split_ifs <;> rw [supportFun_smul hp1, he0_norm, mul_one] <;> norm_num
      rw [Finset.sum_congr rfl fun t ht ↦ hnorm1 t (Finset.mem_range.1 ht), Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one]
      push_cast; rfl
    have hw : widthProfile p (slack p (seq σ) (2 * M)) d ≤
        (d : ℝ) ^ (1 / 2 - 1 / p) * Real.sqrt (2 * M) := by
      rw [hΔ, widthProfile_apply]; exact min_le_right _ _
    have hC0 : 0 ≤ C := by
      have h0 := hC (seq σ) 0 fun _ h ↦ absurd h (Nat.not_lt_zero _)
      have hreg0 : regret p (fun t ↦ x t (seq σ)) (seq σ) 0 = 0 := by
        simp [regret_apply, supportFun_zero hp1]
      have hΔ0 : slack p (seq σ) 0 = 0 := by
        simp [slack_apply, cumLossNorm_apply, supportFun_zero hp1]
      rw [hreg0, hΔ0, widthProfile_apply,
        Real.zero_rpow (one_div_ne_zero (dualExp_holderConjugate hp1).symm.ne_zero),
        Real.sqrt_zero, mul_zero, min_self, add_zero, mul_one] at h0
      exact h0
    calc (M : ℝ) ≤ regret p (fun t ↦ x t (seq σ)) (seq σ) (2 * M) := hσ
      _ ≤ C * (1 + widthProfile p (slack p (seq σ) (2 * M)) d) := hbd
      _ ≤ C * (1 + (d : ℝ) ^ (1 / 2 - 1 / p) * Real.sqrt (2 * M)) := by gcongr
  let A := max C 0 * (d : ℝ) ^ (1 / 2 - 1 / p) * Real.sqrt 2
  obtain ⟨N, hN⟩ := exists_nat_gt ((max C 0 + 1 + A) ^ 2 + 1)
  have hN_pos : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) < N := by nlinarith [sq_nonneg (max C 0 + 1 + A)]
    exact_mod_cast this.le
  have hM := hC_ge N hN1
  have hC_nn : 0 ≤ C := by
    have h0 := hC (fun _ ↦ 0) 0 fun _ h ↦ absurd h (Nat.not_lt_zero _)
    simp only [regret_apply, Finset.range_zero, Finset.sum_empty, negCumLoss_zero,
      supportFun_zero hp1, add_zero, slack_apply, cumLossNorm_apply, sub_zero] at h0
    rw [widthProfile_apply,
      Real.zero_rpow (one_div_ne_zero (dualExp_holderConjugate hp1).symm.ne_zero),
      Real.sqrt_zero, mul_zero, min_self, add_zero, mul_one] at h0
    exact h0
  have hA_eq : A = C * (d : ℝ) ^ (1 / 2 - 1 / p) * Real.sqrt 2 := by
    dsimp [A]; rw [max_eq_left hC_nn]
  have hsq : Real.sqrt (2 * (N : ℝ)) = Real.sqrt 2 * Real.sqrt N :=
    Real.sqrt_mul zero_le_two (N : ℝ)
  have hM' : (N : ℝ) ≤ C + A * Real.sqrt N := by
    have hM_mul : C * (1 + (d : ℝ) ^ (1 / 2 - 1 / p) * Real.sqrt (2 * (N : ℝ))) =
        C + A * Real.sqrt N := by
      rw [hsq, hA_eq]; ring
    linarith
  have hA_nn : 0 ≤ A := by dsimp [A]; positivity
  have hsq_lt : C + 1 + A < Real.sqrt N := by
    have hmax : max C 0 = C := max_eq_left hC_nn
    rw [hmax] at hN
    have hlt : (C + 1 + A) ^ 2 < (N : ℝ) := by linarith
    calc C + 1 + A = Real.sqrt ((C + 1 + A) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ < Real.sqrt N := Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  have hsq1 : (1 : ℝ) ≤ Real.sqrt N := by nlinarith
  have hN_gt : C + A * Real.sqrt N < (N : ℝ) := by
    have hsq_eq : (N : ℝ) = Real.sqrt N * Real.sqrt N := (Real.mul_self_sqrt hN_pos.le).symm
    nlinarith
  linarith

end UnknownWidth

end Papers.arxiv_2610_36097
