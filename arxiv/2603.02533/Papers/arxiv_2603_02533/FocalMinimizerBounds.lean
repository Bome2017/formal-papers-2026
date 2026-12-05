module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaimin Shah, Martina Cardone, Alex Dytso,
   "Functional Properties of the Focal-Entropy", arXiv:2603.02533 (v1),
   https://arxiv.org/abs/2603.02533v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_02533.FocalMinimizer

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Bounds on $\alpha_\gamma^\star$ and Two-Point Support (`arXiv:2603.02533`, Section 3.4)

Formalization of Section 3.4 (and Appendix B.7–B.8) of Jaimin Shah, Martina Cardone, and Alex
Dytso, *Functional Properties of the Focal-Entropy* (`arXiv:2603.02533v1`), proved in Lean under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Support extrema & multiplier bounds (Proposition 8)**: `supportMinProb`,
  `supportMinProb_def`, `supportMaxProb`, `supportMaxProb_def`, `supportMinProb_pos`,
  `supportMaxProb_le_one`, `supportMinProb_le_toReal`, `toReal_le_supportMaxProb`,
  `supportMinProb_le_inv_card`, `inv_card_le_supportMaxProb`,
  `supportMinProb_lt_supportMaxProb_iff`, `focalAlphaStar_le_sSup_phiFocal`,
  `focalAlphaStar_le_one_add`, `supportMinProb_mul_le_focalAlphaStar`,
  `focalAlphaStar_le_supportMaxProb_mul`, `phiFocal_supportMaxProb_le_focalAlphaStar`,
  `focalAlphaStar_le_phiFocal_supportMinProb`, `phiFocal_supportMinProb_lt_focalAlphaStar`,
  `focalAlphaStar_lt_phiFocal_supportMaxProb`.
* **Non-idempotency (Remark 4)**: `focalOptim_not_idempotent`.
* **Two-point support bounds (Proposition 9)**: `binaryPowerLawProb`, `binaryPowerLawProb_def`,
  `binary_focalOptim_bounds`, `binaryPowerLawProb_diff_le`.

## Source correspondence

* `AISTATS_arXiv_v2.tex` (Section 3.4, ll. 592–694;
  Appendix B.7–B.8, ll. 1425–1532): Proposition 8 (`prop:BoundsAlpha`, Eqs. (26)–(29)),
  Remark 4 (non-idempotency), and Proposition 9 (`prop:binary-focal-minimizer`, Eqs. (32)–(34)).

## Formalization Notes

Proposition 8 Bullet 3 in `arXiv:2603.02533v1` requires both $0 < \gamma$ and
$p_{\min} < p_{\max}$ (non-uniform distribution) for the strict inequalities
$\phi_\gamma(p_{\min}) < \alpha_\gamma^\star < \phi_\gamma(p_{\max})$ (since at $\gamma = 0$,
$\phi_0 \equiv 1$ yields equality even for non-uniform laws with $p_{\max} < \mathrm{w}$; see
`nonuniform_fin6_zero_boundsAlpha_eq` in `Papers/arxiv_2603_02533/Counterexamples.lean` and
`README.md#formalization-notes`).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2603_02533

/-! ### Private Helpers -/

private lemma ite_true_of {P : Prop} [Decidable P] {α : Type*} (a b : α) (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private lemma ite_false_of {P : Prop} [Decidable P] {α : Type*} (a b : α) (h : ¬ P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h

private lemma pmf_toReal_pos_of_mem_support {X : Type*} {P : PMF X} {x : X}
    (hx : x ∈ P.support) : 0 < (P x).toReal :=
  ENNReal.toReal_pos ((P.mem_support_iff x).mp hx) (P.apply_ne_top x)

private lemma pmf_toReal_le_one {X : Type*} (P : PMF X) (x : X) : (P x).toReal ≤ 1 :=
  ENNReal.toReal_mono ENNReal.one_ne_top (P.coe_le_one x)

private lemma summable_of_tsum_ofReal_lt_top {X : Type*} {f : X → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hfin : (∑' x : X, ENNReal.ofReal (f x)) < ⊤) : Summable f := by
  simpa [Real.coe_toNNReal _ (hf _)] using
    NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hfin.ne)

private lemma pmf_summable_toReal {X : Type*} (P : PMF X) :
    Summable (fun x : X ↦ (P x).toReal) := by
  refine summable_of_tsum_ofReal_lt_top (fun _ ↦ ENNReal.toReal_nonneg) ?_
  simp_rw [ENNReal.ofReal_toReal (P.apply_ne_top _)]; rw [P.tsum_coe]; exact ENNReal.one_lt_top

private lemma pmf_tsum_toReal {X : Type*} (P : PMF X) : (∑' x : X, (P x).toReal) = 1 := by
  have h1 : ENNReal.ofReal (∑' x : X, (P x).toReal) = 1 := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (pmf_summable_toReal P)]
    simp_rw [ENNReal.ofReal_toReal (P.apply_ne_top _)]; exact P.tsum_coe
  have h2 := congrArg ENNReal.toReal h1
  rwa [ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg), ENNReal.toReal_one] at h2

private lemma pmf_toReal_lt_one_of_nontrivial {X : Type*} {P : PMF X}
    (hnt : P.support.Nontrivial) (x : X) : (P x).toReal < 1 := by
  classical
  by_cases hx : x ∈ P.support
  · obtain ⟨y, hy, hyx⟩ := hnt.exists_ne x
    have hsum := (pmf_summable_toReal P).sum_le_tsum {x, y} (fun _ _ ↦ ENNReal.toReal_nonneg)
    rw [Finset.sum_pair hyx.symm, pmf_tsum_toReal P] at hsum
    linarith [pmf_toReal_pos_of_mem_support hy]
  · rw [(P.apply_eq_zero_iff x).mpr hx, ENNReal.toReal_zero]; exact zero_lt_one

private lemma sum_toFinset_toReal_eq_one {X : Type*} (P : PMF X) (hS : P.support.Finite) :
    ∑ x ∈ hS.toFinset, (P x).toReal = 1 := by
  have hsum : (∑' x : X, (P x).toReal) = ∑ x ∈ hS.toFinset, (P x).toReal :=
    tsum_eq_sum fun x hx ↦ by
      rw [(P.apply_eq_zero_iff x).mpr (by simpa [hS.mem_toFinset] using hx), ENNReal.toReal_zero]
  rw [← hsum, pmf_tsum_toReal P]

private lemma rpow_sub_one_mul_self {x r : ℝ} (hx : 0 < x) : x ^ (r - 1) * x = x ^ r := by
  calc x ^ (r - 1) * x = x ^ (r - 1) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = x ^ (r - 1 + 1) := (Real.rpow_add hx _ _).symm
    _ = x ^ r := by ring_nf

private lemma rpow_sub_one_mul_sq {x r : ℝ} (hx : 0 < x) : x ^ (r - 1) * x ^ 2 = x ^ (r + 1) := by
  calc x ^ (r - 1) * x ^ 2 = x ^ (r - 1) * x ^ (2 : ℝ) := by rw [Real.rpow_two]
    _ = x ^ (r - 1 + 2) := (Real.rpow_add hx _ _).symm
    _ = x ^ (r + 1) := by ring_nf

/-! ### Bounds on $\alpha_\gamma^\star$ and Non-Idempotency (Proposition 8 & Remark 4) -/

/-- Minimum probability mass $p_{\min} = \min_{x \in \mathcal{S}} P_X(x)$ on a finite support. -/
def supportMinProb {X : Type*} (P : PMF X) (hS : P.support.Finite) : ℝ :=
  hS.toFinset.inf' (hS.toFinset_nonempty.mpr P.support_nonempty) (fun x ↦ (P x).toReal)

/-- Definitional unfolding of `supportMinProb`. -/
theorem supportMinProb_def {X : Type*} (P : PMF X) (hS : P.support.Finite) :
    supportMinProb P hS =
      hS.toFinset.inf' (hS.toFinset_nonempty.mpr P.support_nonempty) (fun x ↦ (P x).toReal) := rfl

/-- Maximum probability mass $p_{\max} = \max_{x \in \mathcal{S}} P_X(x)$ on a finite support. -/
def supportMaxProb {X : Type*} (P : PMF X) (hS : P.support.Finite) : ℝ :=
  hS.toFinset.sup' (hS.toFinset_nonempty.mpr P.support_nonempty) (fun x ↦ (P x).toReal)

/-- Definitional unfolding of `supportMaxProb`. -/
theorem supportMaxProb_def {X : Type*} (P : PMF X) (hS : P.support.Finite) :
    supportMaxProb P hS =
      hS.toFinset.sup' (hS.toFinset_nonempty.mpr P.support_nonempty) (fun x ↦ (P x).toReal) := rfl

/-- Strict positivity of $p_{\min}$ on a finite support: $0 < p_{\min}$. -/
theorem supportMinProb_pos {X : Type*} (P : PMF X) (hS : P.support.Finite) :
    0 < supportMinProb P hS :=
  (Finset.lt_inf'_iff _).mpr fun _ hx ↦ pmf_toReal_pos_of_mem_support (hS.mem_toFinset.mp hx)

/-- Upper bound $p_{\max} \le 1$ on a finite support. -/
theorem supportMaxProb_le_one {X : Type*} (P : PMF X) (hS : P.support.Finite) :
    supportMaxProb P hS ≤ 1 := Finset.sup'_le _ _ fun _ _ ↦ pmf_toReal_le_one P _

/-- Lower bound $p_{\min} \le P_X(x)$ for every $x \in \mathrm{supp}(P_X)$. -/
theorem supportMinProb_le_toReal {X : Type*} (P : PMF X) (hS : P.support.Finite) {x : X}
    (hx : x ∈ P.support) : supportMinProb P hS ≤ (P x).toReal :=
  Finset.inf'_le (fun y ↦ (P y).toReal) (hS.mem_toFinset.mpr hx)

/-- Upper bound $P_X(x) \le p_{\max}$ for every $x \in \mathrm{supp}(P_X)$. -/
theorem toReal_le_supportMaxProb {X : Type*} (P : PMF X) (hS : P.support.Finite) {x : X}
    (hx : x ∈ P.support) : (P x).toReal ≤ supportMaxProb P hS :=
  Finset.le_sup' (fun y ↦ (P y).toReal) (hS.mem_toFinset.mpr hx)

private lemma supportMinProb_le_supportMaxProb {X : Type*} (P : PMF X) (hS : P.support.Finite) :
    supportMinProb P hS ≤ supportMaxProb P hS := by
  obtain ⟨x₀, hx₀⟩ := P.support_nonempty
  exact (supportMinProb_le_toReal P hS hx₀).trans (toReal_le_supportMaxProb P hS hx₀)

/-- Upper bound $p_{\min} \le 1 / |\mathcal{S}|$ on a finite support. -/
theorem supportMinProb_le_inv_card {X : Type*} (P : PMF X) (hS : P.support.Finite) :
    supportMinProb P hS ≤ 1 / (hS.toFinset.card : ℝ) := by
  have hcard_pos : 0 < (hS.toFinset.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (hS.toFinset_nonempty.mpr P.support_nonempty))
  have hsum : (hS.toFinset.card : ℝ) * supportMinProb P hS ≤ 1 := by
    calc (hS.toFinset.card : ℝ) * supportMinProb P hS
        = ∑ _ ∈ hS.toFinset, supportMinProb P hS := by simp
      _ ≤ ∑ x ∈ hS.toFinset, (P x).toReal :=
          Finset.sum_le_sum fun x hx ↦ supportMinProb_le_toReal P hS (hS.mem_toFinset.mp hx)
      _ = 1 := sum_toFinset_toReal_eq_one P hS
  rw [le_div_iff₀ hcard_pos]; linarith

/-- Lower bound $1 / |\mathcal{S}| \le p_{\max}$ on a finite support. -/
theorem inv_card_le_supportMaxProb {X : Type*} (P : PMF X) (hS : P.support.Finite) :
    1 / (hS.toFinset.card : ℝ) ≤ supportMaxProb P hS := by
  have hcard_pos : 0 < (hS.toFinset.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (hS.toFinset_nonempty.mpr P.support_nonempty))
  have hsum : 1 ≤ (hS.toFinset.card : ℝ) * supportMaxProb P hS := by
    calc (1 : ℝ) = ∑ x ∈ hS.toFinset, (P x).toReal := (sum_toFinset_toReal_eq_one P hS).symm
      _ ≤ ∑ _ ∈ hS.toFinset, supportMaxProb P hS :=
          Finset.sum_le_sum fun x hx ↦ toReal_le_supportMaxProb P hS (hS.mem_toFinset.mp hx)
      _ = (hS.toFinset.card : ℝ) * supportMaxProb P hS := by simp
  rw [div_le_iff₀ hcard_pos]; linarith

/-- Characterization of strict spread $p_{\min} < p_{\max}$ as non-uniformity of $P_X$ on its
support. -/
theorem supportMinProb_lt_supportMaxProb_iff {X : Type*} (P : PMF X) (hS : P.support.Finite) :
    supportMinProb P hS < supportMaxProb P hS ↔
      ∃ x₁ ∈ P.support, ∃ x₂ ∈ P.support, P x₁ ≠ P x₂ := by
  constructor
  · intro hlt
    obtain ⟨x₁, hx₁f, hx₁_eq⟩ :=
      Finset.exists_mem_eq_inf' (hS.toFinset_nonempty.mpr P.support_nonempty) (fun x ↦ (P x).toReal)
    obtain ⟨x₂, hx₂f, hx₂_eq⟩ :=
      Finset.exists_mem_eq_sup' (hS.toFinset_nonempty.mpr P.support_nonempty) (fun x ↦ (P x).toReal)
    refine ⟨x₁, hS.mem_toFinset.mp hx₁f, x₂, hS.mem_toFinset.mp hx₂f, fun heq ↦ ?_⟩
    rw [supportMinProb_def, hx₁_eq, supportMaxProb_def, hx₂_eq, heq] at hlt; exact lt_irrefl _ hlt
  · rintro ⟨x₁, hx₁, x₂, hx₂, hne⟩
    have hne_real : (P x₁).toReal ≠ (P x₂).toReal := fun heq ↦
      hne ((ENNReal.toReal_eq_toReal_iff' (P.apply_ne_top x₁) (P.apply_ne_top x₂)).mp heq)
    rcases lt_or_gt_of_ne hne_real with hlt | hgt
    · exact (supportMinProb_le_toReal P hS hx₁).trans_lt
        (hlt.trans_le (toReal_le_supportMaxProb P hS hx₂))
    · exact (supportMinProb_le_toReal P hS hx₂).trans_lt
        (hgt.trans_le (toReal_le_supportMaxProb P hS hx₁))

/-- Proposition 8 (Eq. (26), first bound): $\alpha_\gamma^\star \le \sup_{t \in (0, 1)}
\phi_\gamma(t)$ for $\gamma \ge 0$ and non-degenerate $P_X$. -/
theorem focalAlphaStar_le_sSup_phiFocal {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) {P : PMF X}
    (hN : P.support.Nontrivial) :
    focalAlphaStar γ P ≤ sSup (phiFocal γ '' Ioo 0 1) := by
  classical
  set M : ℝ := sSup (phiFocal γ '' Ioo 0 1)
  have hbdd : BddAbove (phiFocal γ '' Ioo 0 1) :=
    ⟨1 + γ, by rintro _ ⟨p, hp, rfl⟩; exact phiFocal_le_one_add hγ hp⟩
  have hhalf_le : phiFocal γ (1 / 2) ≤ M :=
    le_csSup hbdd ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hM_pos : 0 < M := (phiFocal_pos hγ ⟨by norm_num, by norm_num⟩).trans_le hhalf_le
  rw [focalAlphaStar_le_iff hγ hN hM_pos, focalNormFunc_def, ← pmf_tsum_toReal P]
  refine (summable_focalNormFunc hγ P hM_pos).tsum_le_tsum (fun x ↦ ?_) (pmf_summable_toReal P)
  by_cases hx : x ∈ P.support
  · rw [ite_true_of _ _ hx]; have hp_pos : 0 < (P x).toReal := pmf_toReal_pos_of_mem_support hx
    have ht_lt : -M / (P x).toReal < focalDerivUpper γ := by
      rcases eq_or_lt_of_le hγ with rfl | hγ_pos
      · have h1 : 1 ≤ M := by
          rw [phiFocal_zero_eq (p := 1 / 2) (by norm_num) (by norm_num)] at hhalf_le; exact hhalf_le
        rw [focalDerivUpper_zero, div_lt_iff₀ hp_pos]
        linarith [pmf_toReal_lt_one_of_nontrivial hN x]
      · rw [focalDerivUpper_of_pos hγ_pos]
        exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hM_pos) hp_pos
    rw [focalLossDerivInvExt_of_lt ht_lt]
    set q : ℝ := focalLossDerivInv γ (-M / (P x).toReal)
    have hphi_q : phiFocal γ q = M * q / (P x).toReal := by
      rw [phiFocal_def, focalLossDeriv_focalLossDerivInv hγ ht_lt]; field_simp [hp_pos.ne']
    have hphi_le : phiFocal γ q ≤ M := le_csSup hbdd ⟨q, focalLossDerivInv_mem_Ioo hγ ht_lt, rfl⟩
    rw [hphi_q, div_le_iff₀ hp_pos] at hphi_le; exact le_of_mul_le_mul_left hphi_le hM_pos
  · rw [ite_false_of _ _ hx]; exact ENNReal.toReal_nonneg

/-- Proposition 8 (Eq. (26), uniform upper bound): $\alpha_\gamma^\star \le 1 + \gamma$ for
$\gamma \ge 0$ and non-degenerate $P_X$. -/
theorem focalAlphaStar_le_one_add {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) {P : PMF X}
    (hN : P.support.Nontrivial) : focalAlphaStar γ P ≤ 1 + γ :=
  (focalAlphaStar_le_sSup_phiFocal hγ hN).trans
    (csSup_le ⟨phiFocal γ (1 / 2), 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
      fun _ ⟨_, hp, heq⟩ ↦ heq ▸ phiFocal_le_one_add hγ hp)

private lemma focalNormFunc_eq_sum_toFinset {X : Type*} (γ : ℝ) (P : PMF X)
    (hS : P.support.Finite) (α : ℝ) :
    focalNormFunc γ P α = ∑ x ∈ hS.toFinset, focalLossDerivInvExt γ (-α / (P x).toReal) := by
  classical
  rw [focalNormFunc_def, tsum_eq_sum (s := hS.toFinset)]
  · exact Finset.sum_congr rfl fun x hx ↦ ite_true_of _ _ (hS.mem_toFinset.mp hx)
  · intro x hx; exact ite_false_of _ _ (by simpa [hS.mem_toFinset] using hx)

private lemma inv_card_mem_Ioo {X : Type*} {P : PMF X} (hS : P.support.Finite)
    (hN : P.support.Nontrivial) : 1 / (hS.toFinset.card : ℝ) ∈ Ioo 0 1 := by
  obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hN
  have hgt1 : 1 < (hS.toFinset.card : ℝ) := Nat.one_lt_cast.mpr
    (Finset.one_lt_card.mpr ⟨x₁, hS.mem_toFinset.mpr hx₁, x₂, hS.mem_toFinset.mpr hx₂, hne⟩)
  exact ⟨one_div_pos.mpr (zero_lt_one.trans hgt1), (div_lt_one (zero_lt_one.trans hgt1)).mpr hgt1⟩

private lemma focalLossDerivInvExt_neg_neg_deriv {γ p : ℝ} (hγ : 0 ≤ γ) (hp : p ∈ Ioo 0 1) :
    focalLossDerivInvExt γ (-(-focalLossDeriv γ p)) = p := by
  rw [neg_neg, focalLossDerivInvExt_of_lt (mapsTo_focalLossDeriv hγ hp),
    focalLossDerivInv_focalLossDeriv hγ hp]

/-- Proposition 8 (Eq. (27), lower bound): $p_{\min} (-\mathsf{L}_\gamma'(1/|\mathcal{S}|)) \le
\alpha_\gamma^\star$ on finite non-degenerate support. -/
theorem supportMinProb_mul_le_focalAlphaStar {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) {P : PMF X}
    (hS : P.support.Finite) (hN : P.support.Nontrivial) :
    supportMinProb P hS * (-focalLossDeriv γ (1 / (hS.toFinset.card : ℝ))) ≤
      focalAlphaStar γ P := by
  set N : ℝ := (hS.toFinset.card : ℝ); have hinv_mem : 1 / N ∈ Ioo 0 1 := inv_card_mem_Ioo hS hN
  have hN_pos : 0 < N := one_div_pos.mp hinv_mem.1
  set c : ℝ := -focalLossDeriv γ (1 / N)
  have hc_pos : 0 < c := neg_pos.mpr (focalLossDeriv_neg hγ hinv_mem)
  set α₁ : ℝ := supportMinProb P hS * c
  rw [le_focalAlphaStar_iff hγ hN (mul_pos (supportMinProb_pos P hS) hc_pos),
    focalNormFunc_eq_sum_toFinset γ P hS α₁]
  calc (1 : ℝ) = N * (1 / N) := (mul_one_div_cancel hN_pos.ne').symm
    _ = ∑ _ ∈ hS.toFinset, (1 / N) := by simp [N]
    _ ≤ ∑ x ∈ hS.toFinset, focalLossDerivInvExt γ (-α₁ / (P x).toReal) := by
        refine Finset.sum_le_sum fun x hx ↦ ?_; have hxS : x ∈ P.support := hS.mem_toFinset.mp hx
        have hle_c : α₁ / (P x).toReal ≤ c := by
          rw [div_le_iff₀ (pmf_toReal_pos_of_mem_support hxS)]
          calc α₁ = supportMinProb P hS * c := rfl
            _ ≤ (P x).toReal * c :=
                mul_le_mul_of_nonneg_right (supportMinProb_le_toReal P hS hxS) hc_pos.le
            _ = c * (P x).toReal := mul_comm _ _
        have hneg : -c ≤ -α₁ / (P x).toReal := by
          have h1 : -c ≤ -(α₁ / (P x).toReal) := neg_le_neg hle_c; simpa [neg_div] using h1
        exact (focalLossDerivInvExt_neg_neg_deriv hγ hinv_mem).symm.trans_le
          (focalLossDerivInvExt_monotone hγ hneg)

/-- Proposition 8 (Eq. (27), upper bound): $\alpha_\gamma^\star \le p_{\max}
(-\mathsf{L}_\gamma'(1/|\mathcal{S}|))$ on finite non-degenerate support. -/
theorem focalAlphaStar_le_supportMaxProb_mul {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) {P : PMF X}
    (hS : P.support.Finite) (hN : P.support.Nontrivial) :
    focalAlphaStar γ P ≤
      supportMaxProb P hS * (-focalLossDeriv γ (1 / (hS.toFinset.card : ℝ))) := by
  set N : ℝ := (hS.toFinset.card : ℝ); have hinv_mem : 1 / N ∈ Ioo 0 1 := inv_card_mem_Ioo hS hN
  have hN_pos : 0 < N := one_div_pos.mp hinv_mem.1
  set c : ℝ := -focalLossDeriv γ (1 / N)
  have hc_pos : 0 < c := neg_pos.mpr (focalLossDeriv_neg hγ hinv_mem)
  have hmax_pos : 0 < supportMaxProb P hS :=
    (supportMinProb_pos P hS).trans_le (supportMinProb_le_supportMaxProb P hS)
  set α₂ : ℝ := supportMaxProb P hS * c
  rw [focalAlphaStar_le_iff hγ hN (mul_pos hmax_pos hc_pos),
    focalNormFunc_eq_sum_toFinset γ P hS α₂]
  calc ∑ x ∈ hS.toFinset, focalLossDerivInvExt γ (-α₂ / (P x).toReal)
      ≤ ∑ _ ∈ hS.toFinset, (1 / N) := by
        refine Finset.sum_le_sum fun x hx ↦ ?_; have hxS : x ∈ P.support := hS.mem_toFinset.mp hx
        have hge_c : c ≤ α₂ / (P x).toReal := by
          rw [le_div_iff₀ (pmf_toReal_pos_of_mem_support hxS)]
          calc c * (P x).toReal = (P x).toReal * c := mul_comm _ _
            _ ≤ supportMaxProb P hS * c :=
                mul_le_mul_of_nonneg_right (toReal_le_supportMaxProb P hS hxS) hc_pos.le
        have hneg : -α₂ / (P x).toReal ≤ -c := by
          have h1 : -(α₂ / (P x).toReal) ≤ -c := neg_le_neg hge_c; simpa [neg_div] using h1
        exact (focalLossDerivInvExt_monotone hγ hneg).trans_eq
          (focalLossDerivInvExt_neg_neg_deriv hγ hinv_mem)
    _ = N * (1 / N) := by simp [N]
    _ = 1 := mul_one_div_cancel hN_pos.ne'

private lemma supportMaxProb_lt_one_of_nontrivial {X : Type*} {P : PMF X} (hS : P.support.Finite)
    (hN : P.support.Nontrivial) : supportMaxProb P hS < 1 := by
  obtain ⟨x, _, hx_eq⟩ :=
    Finset.exists_mem_eq_sup' (hS.toFinset_nonempty.mpr P.support_nonempty) (fun x ↦ (P x).toReal)
  rw [supportMaxProb_def, hx_eq]; exact pmf_toReal_lt_one_of_nontrivial hN x

private lemma supportProb_Ioo {X : Type*} {P : PMF X} (hS : P.support.Finite)
    (hN : P.support.Nontrivial) :
    supportMinProb P hS ∈ Ioo 0 1 ∧ supportMaxProb P hS ∈ Ioo 0 1 := by
  have h1 := supportMaxProb_lt_one_of_nontrivial hS hN
  have hle := supportMinProb_le_supportMaxProb P hS
  exact ⟨⟨supportMinProb_pos P hS, hle.trans_lt h1⟩, ⟨(supportMinProb_pos P hS).trans_le hle, h1⟩⟩

private lemma self_le_invExt_neg_div {γ p α : ℝ} (hγ : 0 ≤ γ) (hp : p ∈ Ioo 0 1)
    (h : α ≤ phiFocal γ p) : p ≤ focalLossDerivInvExt γ (-α / p) := by
  have hderiv : focalLossDeriv γ p ≤ -α / p := by
    rw [phiFocal_def] at h; rw [le_div_iff₀ hp.1]; linarith
  have hinv : focalLossDerivInvExt γ (focalLossDeriv γ p) = p := by
    rw [focalLossDerivInvExt_of_lt (mapsTo_focalLossDeriv hγ hp),
      focalLossDerivInv_focalLossDeriv hγ hp]
  exact hinv.symm.trans_le (focalLossDerivInvExt_monotone hγ hderiv)

private lemma invExt_neg_div_le_self {γ p α : ℝ} (hγ : 0 ≤ γ) (hp : p ∈ Ioo 0 1)
    (h : phiFocal γ p ≤ α) : focalLossDerivInvExt γ (-α / p) ≤ p := by
  have hderiv : -α / p ≤ focalLossDeriv γ p := by
    rw [phiFocal_def] at h; rw [div_le_iff₀ hp.1]; linarith
  have hinv : focalLossDerivInvExt γ (focalLossDeriv γ p) = p := by
    rw [focalLossDerivInvExt_of_lt (mapsTo_focalLossDeriv hγ hp),
      focalLossDerivInv_focalLossDeriv hγ hp]
  exact (focalLossDerivInvExt_monotone hγ hderiv).trans_eq hinv

private lemma self_lt_invExt_neg_div {γ p α : ℝ} (hγ : 0 ≤ γ) (hp : p ∈ Ioo 0 1)
    (h : α < phiFocal γ p) : p < focalLossDerivInvExt γ (-α / p) := by
  have hderiv : focalLossDeriv γ p < -α / p := by
    rw [phiFocal_def] at h; rw [lt_div_iff₀ hp.1]; linarith
  have hinv : focalLossDerivInvExt γ (focalLossDeriv γ p) = p := by
    rw [focalLossDerivInvExt_of_lt (mapsTo_focalLossDeriv hγ hp),
      focalLossDerivInv_focalLossDeriv hγ hp]
  exact hinv.symm.trans_lt
    (focalLossDerivInvExt_strictMono_of_lt hγ (mapsTo_focalLossDeriv hγ hp) hderiv)

private lemma invExt_neg_div_lt_self {γ p α : ℝ} (hγ : 0 ≤ γ) (hp : p ∈ Ioo 0 1)
    (h : phiFocal γ p < α) : focalLossDerivInvExt γ (-α / p) < p := by
  have hderiv : -α / p < focalLossDeriv γ p := by
    rw [phiFocal_def] at h; rw [div_lt_iff₀ hp.1]; linarith
  have hinv : focalLossDerivInvExt γ (focalLossDeriv γ p) = p := by
    rw [focalLossDerivInvExt_of_lt (mapsTo_focalLossDeriv hγ hp),
      focalLossDerivInv_focalLossDeriv hγ hp]
  exact (focalLossDerivInvExt_strictMono_of_lt hγ
    (hderiv.trans (mapsTo_focalLossDeriv hγ hp)) hderiv).trans_eq hinv

/-- Proposition 8 (Eq. (28), lower bound): when $\gamma > \kappa(p_{\min})$,
$\phi_\gamma(p_{\max}) \le \alpha_\gamma^\star$. -/
theorem phiFocal_supportMaxProb_le_focalAlphaStar {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) {P : PMF X}
    (hS : P.support.Finite) (hN : P.support.Nontrivial)
    (hκ : kappaFocal (supportMinProb P hS) < γ) :
    phiFocal γ (supportMaxProb P hS) ≤ focalAlphaStar γ P := by
  obtain ⟨hp_min_oo, hp_max_oo⟩ := supportProb_Ioo hS hN
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · rw [focalAlphaStar_zero hN, phiFocal_zero_eq hp_max_oo.1.ne' hp_max_oo.2.ne]
  · set α₁ : ℝ := phiFocal γ (supportMaxProb P hS)
    rw [le_focalAlphaStar_iff hγ_pos.le hN (phiFocal_pos hγ_pos.le hp_max_oo),
      focalNormFunc_eq_sum_toFinset γ P hS α₁, ← sum_toFinset_toReal_eq_one P hS]
    have hκ_max : kappaFocal (supportMaxProb P hS) < γ := (kappaFocal_strictAntiOn.antitoneOn
      hp_min_oo hp_max_oo (supportMinProb_le_supportMaxProb P hS)).trans_lt hκ
    refine Finset.sum_le_sum fun x hx ↦ ?_; have hxS : x ∈ P.support := hS.mem_toFinset.mp hx
    have hpx_oo : (P x).toReal ∈ Ioo 0 1 :=
      ⟨pmf_toReal_pos_of_mem_support hxS, pmf_toReal_lt_one_of_nontrivial hN x⟩
    have hκ_x : kappaFocal (P x).toReal < γ := (kappaFocal_strictAntiOn.antitoneOn
      hp_min_oo hpx_oo (supportMinProb_le_toReal P hS hxS)).trans_lt hκ
    exact self_le_invExt_neg_div hγ_pos.le hpx_oo
      ((phiFocal_strictAnti_of_gt_kappa hγ_pos).antitoneOn
        ⟨hpx_oo, hκ_x⟩ ⟨hp_max_oo, hκ_max⟩ (toReal_le_supportMaxProb P hS hxS))

/-- Proposition 8 (Eq. (28), upper bound): when $\gamma > \kappa(p_{\min})$,
$\alpha_\gamma^\star \le \phi_\gamma(p_{\min})$. -/
theorem focalAlphaStar_le_phiFocal_supportMinProb {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) {P : PMF X}
    (hS : P.support.Finite) (hN : P.support.Nontrivial)
    (hκ : kappaFocal (supportMinProb P hS) < γ) :
    focalAlphaStar γ P ≤ phiFocal γ (supportMinProb P hS) := by
  obtain ⟨hp_min_oo, _⟩ := supportProb_Ioo hS hN
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · rw [focalAlphaStar_zero hN, phiFocal_zero_eq hp_min_oo.1.ne' hp_min_oo.2.ne]
  · set α₂ : ℝ := phiFocal γ (supportMinProb P hS)
    rw [focalAlphaStar_le_iff hγ_pos.le hN (phiFocal_pos hγ_pos.le hp_min_oo),
      focalNormFunc_eq_sum_toFinset γ P hS α₂, ← sum_toFinset_toReal_eq_one P hS]
    refine Finset.sum_le_sum fun x hx ↦ ?_; have hxS : x ∈ P.support := hS.mem_toFinset.mp hx
    have hpx_oo : (P x).toReal ∈ Ioo 0 1 :=
      ⟨pmf_toReal_pos_of_mem_support hxS, pmf_toReal_lt_one_of_nontrivial hN x⟩
    have hκ_x : kappaFocal (P x).toReal < γ := (kappaFocal_strictAntiOn.antitoneOn
      hp_min_oo hpx_oo (supportMinProb_le_toReal P hS hxS)).trans_lt hκ
    exact invExt_neg_div_le_self hγ_pos.le hpx_oo
      ((phiFocal_strictAnti_of_gt_kappa hγ_pos).antitoneOn
        ⟨hp_min_oo, hκ⟩ ⟨hpx_oo, hκ_x⟩ (supportMinProb_le_toReal P hS hxS))

private lemma nontrivial_of_supportMinProb_lt {X : Type*} {P : PMF X} (hS : P.support.Finite)
    (hlt : supportMinProb P hS < supportMaxProb P hS) : P.support.Nontrivial := by
  obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := (supportMinProb_lt_supportMaxProb_iff P hS).mp hlt
  exact ⟨x₁, hx₁, x₂, hx₂, fun h ↦ hne (congrArg P h)⟩

/-- Proposition 8 (Eq. (29), strict lower bound): when $0 < \gamma < \kappa(p_{\max})$ and
$p_{\min} < p_{\max}$, $\phi_\gamma(p_{\min}) < \alpha_\gamma^\star$. -/
theorem phiFocal_supportMinProb_lt_focalAlphaStar {X : Type*} {γ : ℝ} (hγ : 0 < γ) {P : PMF X}
    (hS : P.support.Finite) (hlt : supportMinProb P hS < supportMaxProb P hS)
    (hκ : γ < kappaFocal (supportMaxProb P hS)) :
    phiFocal γ (supportMinProb P hS) < focalAlphaStar γ P := by
  have hN : P.support.Nontrivial := nontrivial_of_supportMinProb_lt hS hlt
  obtain ⟨hp_min_oo, hp_max_oo⟩ := supportProb_Ioo hS hN
  set α₁ : ℝ := phiFocal γ (supportMinProb P hS)
  rw [lt_focalAlphaStar_iff hγ.le hN (phiFocal_pos hγ.le hp_min_oo),
    focalNormFunc_eq_sum_toFinset γ P hS α₁, ← sum_toFinset_toReal_eq_one P hS]
  obtain ⟨x_max, hx_maxf, hx_max_eq⟩ :=
    Finset.exists_mem_eq_sup' (hS.toFinset_nonempty.mpr P.support_nonempty) (fun x ↦ (P x).toReal)
  have hκ_min : γ < kappaFocal (supportMinProb P hS) :=
    hκ.trans (kappaFocal_strictAntiOn hp_min_oo hp_max_oo hlt)
  refine Finset.sum_lt_sum (fun x hx ↦ ?_) ⟨x_max, hx_maxf, ?_⟩
  · have hxS : x ∈ P.support := hS.mem_toFinset.mp hx
    have hpx_oo : (P x).toReal ∈ Ioo 0 1 :=
      ⟨pmf_toReal_pos_of_mem_support hxS, pmf_toReal_lt_one_of_nontrivial hN x⟩
    have hκ_x : γ < kappaFocal (P x).toReal := hκ.trans_le
      (kappaFocal_strictAntiOn.antitoneOn hpx_oo hp_max_oo (toReal_le_supportMaxProb P hS hxS))
    exact self_le_invExt_neg_div hγ.le hpx_oo ((phiFocal_strictMono_of_lt_kappa hγ).monotoneOn
      ⟨hp_min_oo, hκ_min⟩ ⟨hpx_oo, hκ_x⟩ (supportMinProb_le_toReal P hS hxS))
  · have hpx_oo : (P x_max).toReal ∈ Ioo 0 1 := by rwa [← hx_max_eq]
    have hκ_x : γ < kappaFocal (P x_max).toReal := by rwa [← hx_max_eq]
    exact self_lt_invExt_neg_div hγ.le hpx_oo (phiFocal_strictMono_of_lt_kappa hγ
      ⟨hp_min_oo, hκ_min⟩ ⟨hpx_oo, hκ_x⟩ (by rwa [← hx_max_eq]))

/-- Proposition 8 (Eq. (29), strict upper bound): when $0 < \gamma < \kappa(p_{\max})$ and
$p_{\min} < p_{\max}$, $\alpha_\gamma^\star < \phi_\gamma(p_{\max})$. -/
theorem focalAlphaStar_lt_phiFocal_supportMaxProb {X : Type*} {γ : ℝ} (hγ : 0 < γ) {P : PMF X}
    (hS : P.support.Finite) (hlt : supportMinProb P hS < supportMaxProb P hS)
    (hκ : γ < kappaFocal (supportMaxProb P hS)) :
    focalAlphaStar γ P < phiFocal γ (supportMaxProb P hS) := by
  have hN : P.support.Nontrivial := nontrivial_of_supportMinProb_lt hS hlt
  obtain ⟨hp_min_oo, hp_max_oo⟩ := supportProb_Ioo hS hN
  set α₂ : ℝ := phiFocal γ (supportMaxProb P hS)
  rw [focalAlphaStar_lt_iff hγ.le hN (phiFocal_pos hγ.le hp_max_oo),
    focalNormFunc_eq_sum_toFinset γ P hS α₂, ← sum_toFinset_toReal_eq_one P hS]
  obtain ⟨x_min, hx_minf, hx_min_eq⟩ :=
    Finset.exists_mem_eq_inf' (hS.toFinset_nonempty.mpr P.support_nonempty) (fun x ↦ (P x).toReal)
  refine Finset.sum_lt_sum (fun x hx ↦ ?_) ⟨x_min, hx_minf, ?_⟩
  · have hxS : x ∈ P.support := hS.mem_toFinset.mp hx
    have hpx_oo : (P x).toReal ∈ Ioo 0 1 :=
      ⟨pmf_toReal_pos_of_mem_support hxS, pmf_toReal_lt_one_of_nontrivial hN x⟩
    have hκ_x : γ < kappaFocal (P x).toReal := hκ.trans_le
      (kappaFocal_strictAntiOn.antitoneOn hpx_oo hp_max_oo (toReal_le_supportMaxProb P hS hxS))
    exact invExt_neg_div_le_self hγ.le hpx_oo ((phiFocal_strictMono_of_lt_kappa hγ).monotoneOn
      ⟨hpx_oo, hκ_x⟩ ⟨hp_max_oo, hκ⟩ (toReal_le_supportMaxProb P hS hxS))
  · have hpx_oo : (P x_min).toReal ∈ Ioo 0 1 := by rwa [← hx_min_eq]
    have hlt_x : (P x_min).toReal < supportMaxProb P hS := by rwa [← hx_min_eq]
    have hκ_x : γ < kappaFocal (P x_min).toReal :=
      hκ.trans (kappaFocal_strictAntiOn hpx_oo hp_max_oo hlt_x)
    exact invExt_neg_div_lt_self hγ.le hpx_oo (phiFocal_strictMono_of_lt_kappa hγ
      ⟨hpx_oo, hκ_x⟩ ⟨hp_max_oo, hκ⟩ hlt_x)

/-- Remark 4 (non-idempotency): $P_X \mapsto P_\gamma^\star$ is not idempotent for $\gamma = 1$,
witnessed on `Fin 3` by $P_X = (1/2, 1/4, 1/4)$. -/
theorem focalOptim_not_idempotent :
    ∃ P : PMF (Fin 3), focalOptim 1 (focalOptim 1 P) ≠ focalOptim 1 P := by
  let w : Fin 3 → ℝ≥0∞ := ![1 / 2, 1 / 4, 1 / 4]
  have hw_ne : ∀ i : Fin 3, w i ≠ ⊤ := fun i ↦ by fin_cases i <;> simp [w]
  have hw_sum : ∑ i : Fin 3, w i = 1 := by
    rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.sum_ne_top.mpr fun i _ ↦ hw_ne i)
      ENNReal.one_ne_top, ENNReal.toReal_sum (fun i _ ↦ hw_ne i)]
    simp only [w, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, ENNReal.toReal_one]; norm_num [ENNReal.toReal_div]
  let P : PMF (Fin 3) := PMF.ofFintype w hw_sum
  refine ⟨P, fun hidem ↦ ?_⟩
  have hP0 : (P 0).toReal = 1 / 2 := by simp [P, w, PMF.ofFintype_apply]
  have hP1 : (P 1).toReal = 1 / 4 := by simp [P, w, PMF.ofFintype_apply]
  have h0S : (0 : Fin 3) ∈ P.support := by
    rw [PMF.mem_support_iff]; simp [P, w, PMF.ofFintype_apply]
  have h1S : (1 : Fin 3) ∈ P.support := by
    rw [PMF.mem_support_iff]; simp [P, w, PMF.ofFintype_apply]
  have hN : P.support.Nontrivial := ⟨0, h0S, 1, h1S, by decide⟩
  have hcard : (focalOptim 1 P).support.encard ≤ 3 := by
    rw [focalOptim_support zero_le_one P]
    calc P.support.encard ≤ (Set.univ : Set (Fin 3)).encard :=
          Set.encard_le_encard (Set.subset_univ _)
      _ = 3 := by simp
  have hunif := ((focalOptim_eq_self_iff_uniform_of_encard_le_three zero_le_one hcard).mp
    hidem).resolve_left one_ne_zero
  have h0Q : (0 : Fin 3) ∈ (focalOptim 1 P).support := by rwa [focalOptim_support zero_le_one P]
  have h1Q : (1 : Fin 3) ∈ (focalOptim 1 P).support := by rwa [focalOptim_support zero_le_one P]
  have hd0 := focalLossDeriv_toReal_focalOptim zero_le_one hN h0S
  have hd1 := focalLossDeriv_toReal_focalOptim zero_le_one hN h1S
  rw [hunif 0 h0Q 1 h1Q, hd1, hP0, hP1] at hd0
  have hα_pos : 0 < focalAlphaStar 1 P := focalAlphaStar_pos zero_le_one hN
  linarith [show -focalAlphaStar 1 P / (1 / 2) = -2 * focalAlphaStar 1 P by ring,
    show -focalAlphaStar 1 P / (1 / 4) = -4 * focalAlphaStar 1 P by ring]

/-! ### Two-Point Support Bounds (Proposition 9) -/

/-- Power-law binary probability $\widetilde{Q}_\gamma(1) =
\frac{p^{1/\gamma}}{p^{1/\gamma} + (1 - p)^{1/\gamma}}$. -/
def binaryPowerLawProb (p γ : ℝ) : ℝ :=
  p ^ (1 / γ) / (p ^ (1 / γ) + (1 - p) ^ (1 / γ))

/-- Definitional unfolding of `binaryPowerLawProb`. -/
theorem binaryPowerLawProb_def (p γ : ℝ) :
    binaryPowerLawProb p γ = p ^ (1 / γ) / (p ^ (1 / γ) + (1 - p) ^ (1 / γ)) := rfl

private lemma binaryPowerLawProb_mem_Ioo {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    binaryPowerLawProb p γ ∈ Ioo 0 1 := by
  have hu : 0 < p ^ (1 / γ) := Real.rpow_pos_of_pos hp0 (1 / γ)
  have hv : 0 < (1 - p) ^ (1 / γ) := Real.rpow_pos_of_pos (sub_pos.mpr hp1) (1 / γ)
  rw [binaryPowerLawProb_def]
  exact ⟨div_pos hu (add_pos hu hv), (div_lt_one (add_pos hu hv)).mpr (lt_add_of_pos_right _ hv)⟩

private lemma binaryPowerLawProb_le_half {p γ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hγ : 0 < γ) : binaryPowerLawProb p γ ≤ 1 / 2 := by
  have hu : 0 < p ^ (1 / γ) := Real.rpow_pos_of_pos hp0 (1 / γ)
  have hv : 0 < (1 - p) ^ (1 / γ) := Real.rpow_pos_of_pos (by linarith) (1 / γ)
  have huv : p ^ (1 / γ) ≤ (1 - p) ^ (1 / γ) :=
    Real.rpow_le_rpow hp0.le (by linarith) (one_div_pos.mpr hγ).le
  rw [binaryPowerLawProb_def, div_le_div_iff₀ (add_pos hu hv) (by norm_num)]; linarith

private lemma one_sub_binaryPowerLawProb {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    1 - binaryPowerLawProb p γ = (1 - p) ^ (1 / γ) / (p ^ (1 / γ) + (1 - p) ^ (1 / γ)) := by
  have hu : 0 < p ^ (1 / γ) := Real.rpow_pos_of_pos hp0 (1 / γ)
  have hv : 0 < (1 - p) ^ (1 / γ) := Real.rpow_pos_of_pos (sub_pos.mpr hp1) (1 / γ)
  rw [binaryPowerLawProb_def]; field_simp [(add_pos hu hv).ne']; ring

private lemma binaryPowerLawProb_ratio_rpow {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hγ : γ ≠ 0) :
    (1 - p) * binaryPowerLawProb p γ ^ γ = p * (1 - binaryPowerLawProb p γ) ^ γ := by
  have hu : 0 < p ^ (1 / γ) := Real.rpow_pos_of_pos hp0 (1 / γ)
  have hv : 0 < (1 - p) ^ (1 / γ) := Real.rpow_pos_of_pos (sub_pos.mpr hp1) (1 / γ)
  have hden_pos : 0 < p ^ (1 / γ) + (1 - p) ^ (1 / γ) := add_pos hu hv
  have h1 : binaryPowerLawProb p γ ^ γ = p / (p ^ (1 / γ) + (1 - p) ^ (1 / γ)) ^ γ := by
    rw [binaryPowerLawProb_def, Real.div_rpow hu.le hden_pos.le,
      ← Real.rpow_mul hp0.le, one_div_mul_cancel hγ, Real.rpow_one]
  have h2 : (1 - binaryPowerLawProb p γ) ^ γ =
      (1 - p) / (p ^ (1 / γ) + (1 - p) ^ (1 / γ)) ^ γ := by
    rw [one_sub_binaryPowerLawProb hp0 hp1, Real.div_rpow hv.le hden_pos.le,
      ← Real.rpow_mul (sub_pos.mpr hp1).le, one_div_mul_cancel hγ, Real.rpow_one]
  rw [h1, h2]; ring

private lemma one_sub_mul_log_le_mul_log {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) :
    (1 - q) * Real.log (1 / (1 - q)) ≤ q * Real.log (1 / q) := by
  have h1mq : 0 < 1 - q := by linarith
  set t : ℝ := (1 - q) / q
  have ht_pos : 0 < t := div_pos h1mq hq0
  have h1pt : 1 + t = 1 / q := by dsimp only [t]; field_simp [hq0.ne']; ring
  have hdiv_t : (1 + t) / t = 1 / (1 - q) := by
    rw [h1pt]; dsimp only [t]; field_simp [hq0.ne', h1mq.ne']
  have hlog_t : 1 - 1 / t ≤ Real.log t := by
    have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr ht_pos)
    rw [one_div, Real.log_inv] at h; linarith [show 1 / t = t⁻¹ from one_div t]
  have hlog_1pt : Real.log (1 + t) ≤ Real.log t + 1 / t := by
    have hpos1 : 0 < 1 + 1 / t := by positivity
    rw [show 1 + t = t * (1 + 1 / t) by field_simp [ht_pos.ne']; ring,
      Real.log_mul ht_pos.ne' hpos1.ne']; linarith [Real.log_le_sub_one_of_pos hpos1]
  have ht_ge1 : 1 ≤ t := (one_le_div hq0).mpr (show q ≤ 1 - q by linarith)
  have hkey : (t - 1) * Real.log (1 + t) ≤ t * Real.log t := by
    calc (t - 1) * Real.log (1 + t)
        ≤ (t - 1) * (Real.log t + 1 / t) := mul_le_mul_of_nonneg_left hlog_1pt (by linarith)
      _ = t * Real.log t + (1 - 1 / t - Real.log t) := by field_simp [ht_pos.ne']; ring
      _ ≤ t * Real.log t := by linarith
  have hkey2 : t * (Real.log (1 + t) - Real.log t) ≤ Real.log (1 + t) := by linarith
  rw [← Real.log_div (by positivity) ht_pos.ne', hdiv_t, h1pt] at hkey2
  have hqt : q * t = 1 - q := by dsimp only [t]; field_simp [hq0.ne']
  calc (1 - q) * Real.log (1 / (1 - q))
      = q * (t * Real.log (1 / (1 - q))) := by rw [← mul_assoc, hqt]
    _ ≤ q * Real.log (1 / q) := mul_le_mul_of_nonneg_left hkey2 hq0.le

private lemma sq_mul_log_le_one_sub_sq_mul_log {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) :
    q ^ 2 * Real.log (1 / q) ≤ (1 - q) ^ 2 * Real.log (1 / (1 - q)) := by
  have h1mq : 0 < 1 - q := by linarith
  set t : ℝ := (1 - q) / q
  have ht_pos : 0 < t := div_pos h1mq hq0
  have ht_ge1 : 1 ≤ t := (one_le_div hq0).mpr (show q ≤ 1 - q by linarith)
  have h1pt : 1 + t = 1 / q := by dsimp only [t]; field_simp [hq0.ne']; ring
  have hdiv_t : (1 + t) / t = 1 / (1 - q) := by
    rw [h1pt]; dsimp only [t]; field_simp [hq0.ne', h1mq.ne']
  set f : ℝ → ℝ := fun s ↦ (s ^ 2 - 1) * Real.log (1 + s) - s ^ 2 * Real.log s
  set f' : ℝ → ℝ := fun s ↦ 2 * s * Real.log (1 + 1 / s) - 1
  have hf_cont : ContinuousOn f (Ici 1) :=
    (((continuous_id.pow 2).sub continuous_const).continuousOn.fun_mul
      (Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn
        fun s hs ↦ mem_compl_singleton_iff.mpr
          (show (1 : ℝ) + s ≠ 0 by linarith [mem_Ici.mp hs]))).fun_sub
      ((continuous_id.pow 2).continuousOn.fun_mul (Real.continuousOn_log.comp continuousOn_id
          fun s hs ↦ mem_compl_singleton_iff.mpr (by linarith [mem_Ici.mp hs])))
  have hf_deriv : ∀ s ∈ interior (Ici (1 : ℝ)), HasDerivAt f (f' s) s := by
    intro s hs; rw [interior_Ici, mem_Ioi] at hs
    have hs0 : 0 < s := zero_lt_one.trans hs; have h1ps : 0 < 1 + s := by linarith
    have hd_sq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by
      simpa [pow_one] using (hasDerivAt_id s).fun_pow 2
    have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 1) (2 * s) s := by
      simpa using hd_sq.fun_sub (hasDerivAt_const s (1 : ℝ))
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + s)) s := by
      simpa [one_div] using ((hasDerivAt_const s (1 : ℝ)).fun_add (hasDerivAt_id s)).log h1ps.ne'
    refine ((hd1.fun_mul hd2).fun_sub (hd_sq.fun_mul (Real.hasDerivAt_log hs0.ne'))).congr_deriv ?_
    dsimp only [f']
    have hlog_eq : Real.log (1 + s) - Real.log s = Real.log (1 + 1 / s) := by
      rw [← Real.log_div h1ps.ne' hs0.ne']; congr 1; field_simp [hs0.ne']; ring
    have halg : 2 * s * Real.log (1 + s) + (s ^ 2 - 1) * (1 / (1 + s)) -
        (2 * s * Real.log s + s ^ 2 * s⁻¹) = 2 * s * (Real.log (1 + s) - Real.log s) - 1 := by
      field_simp [hs0.ne', h1ps.ne']; ring
    rw [halg, hlog_eq]
  have hf_mono : MonotoneOn f (Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) hf_cont
      (fun s hs ↦ (hf_deriv s hs).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [(hf_deriv s hs).deriv]; rw [interior_Ici, mem_Ioi] at hs
    have hs0 : 0 < s := zero_lt_one.trans hs; have h1ps : 0 < 1 + s := by linarith
    have hlog_lb : 1 / (s + 1) ≤ Real.log (1 + 1 / s) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hs0 h1ps)
      rw [show Real.log (s / (1 + s)) = -Real.log (1 + 1 / s) by
        rw [← Real.log_inv]; congr 1; field_simp [hs0.ne']; ring] at h
      have hsub : s / (1 + s) - 1 = -(1 / (s + 1)) := by field_simp [h1ps.ne']; ring
      linarith
    have hmul : 1 ≤ 2 * s * (1 / (s + 1)) := by
      rw [mul_one_div, le_div_iff₀ (by linarith)]; linarith
    dsimp only [f']; linarith [mul_le_mul_of_nonneg_left hlog_lb (by linarith : 0 ≤ 2 * s)]
  have hf_nonneg : 0 ≤ f t := by
    have h1 := hf_mono self_mem_Ici ht_ge1 ht_ge1
    have hf1 : f 1 = 0 := by simp [f]
    linarith
  have hkey : t ^ 2 * Real.log t ≤ (t ^ 2 - 1) * Real.log (1 + t) := by
    dsimp only [f] at hf_nonneg; linarith
  have hkey2 : Real.log (1 + t) ≤ t ^ 2 * (Real.log (1 + t) - Real.log t) := by linarith
  rw [← Real.log_div (by positivity) ht_pos.ne', hdiv_t, h1pt] at hkey2
  have hqt : q ^ 2 * t ^ 2 = (1 - q) ^ 2 := by dsimp only [t]; field_simp [hq0.ne']
  calc q ^ 2 * Real.log (1 / q)
      ≤ q ^ 2 * (t ^ 2 * Real.log (1 / (1 - q))) := mul_le_mul_of_nonneg_left hkey2 (sq_nonneg q)
    _ = (1 - q) ^ 2 * Real.log (1 / (1 - q)) := by rw [← mul_assoc, hqt]

private lemma binary_D_eq {p γ q c : ℝ} (hq : 0 < q) (h1mq : 0 < 1 - q)
    (hc : (1 - p) * q ^ (γ - 1) = p * (1 - q) ^ (γ - 1) * c) :
    p * focalLossDeriv γ q - (1 - p) * focalLossDeriv γ (1 - q) =
      p * (1 - q) ^ (γ - 1) * (c * (γ * Real.log (1 / (1 - q)) + q / (1 - q)) -
          (γ * Real.log (1 / q) + (1 - q) / q)) := by
  rw [focalLossDeriv_def, focalLossDeriv_def, show 1 - (1 - q) = q by ring]
  calc p * (-(1 - q) ^ (γ - 1) * (γ * Real.log (1 / q) + (1 - q) / q)) -
        (1 - p) * (-q ^ (γ - 1) * (γ * Real.log (1 / (1 - q)) + q / (1 - q)))
      = -p * (1 - q) ^ (γ - 1) * (γ * Real.log (1 / q) + (1 - q) / q) +
        ((1 - p) * q ^ (γ - 1)) * (γ * Real.log (1 / (1 - q)) + q / (1 - q)) := by ring
    _ = -p * (1 - q) ^ (γ - 1) * (γ * Real.log (1 / q) + (1 - q) / q) +
        (p * (1 - q) ^ (γ - 1) * c) * (γ * Real.log (1 / (1 - q)) + q / (1 - q)) := by rw [hc]
    _ = p * (1 - q) ^ (γ - 1) * (c * (γ * Real.log (1 / (1 - q)) + q / (1 - q)) -
          (γ * Real.log (1 / q) + (1 - q) / q)) := by field_simp [hq.ne', h1mq.ne']; ring

/-- Proposition 9 (Eqs. (32)–(33)): for a binary distribution $P_X$ on `Bool` with
$p = P_X(\mathrm{true}) \in (0, 1/2]$ and $\gamma > 0$,
$\widetilde{Q}_\gamma(1) \le P_\gamma^\star(\mathrm{true}) \le \widetilde{Q}_{\gamma+1}(1)$. -/
theorem binary_focalOptim_bounds (P : PMF Bool) (hp0 : 0 < (P true).toReal)
    (hp1 : (P true).toReal ≤ 1 / 2) {γ : ℝ} (hγ : 0 < γ) :
    binaryPowerLawProb (P true).toReal γ ≤ (focalOptim γ P true).toReal ∧
      (focalOptim γ P true).toReal ≤ binaryPowerLawProb (P true).toReal (γ + 1) := by
  set p : ℝ := (P true).toReal; have hp_lt1 : p < 1 := hp1.trans_lt (by norm_num)
  have hp_false : (P false).toReal = 1 - p := by
    have hsum : p + (P false).toReal = 1 := by
      simpa [p, Fintype.sum_bool] using PMF.sum_toReal_eq_one P
    linarith
  have htrueS : true ∈ P.support := by
    rw [PMF.mem_support_iff]; intro h0
    have hpz : p = 0 := by dsimp only [p]; rw [h0, ENNReal.toReal_zero]
    linarith
  have hfalseS : false ∈ P.support := by
    rw [PMF.mem_support_iff]; intro h0; rw [h0, ENNReal.toReal_zero] at hp_false; linarith
  have hN : P.support.Nontrivial := ⟨true, htrueS, false, hfalseS, by decide⟩
  set q_star : ℝ := (focalOptim γ P true).toReal
  have hq_star_false : (focalOptim γ P false).toReal = 1 - q_star := by
    have hsum : q_star + (focalOptim γ P false).toReal = 1 := by
      simpa [q_star, Fintype.sum_bool] using PMF.sum_toReal_eq_one (focalOptim γ P)
    linarith
  have hq_star_mem : q_star ∈ Ioo 0 1 :=
    ⟨toReal_focalOptim_pos hγ.le P htrueS, toReal_focalOptim_lt_one hγ.le hN true⟩
  let D : ℝ → ℝ := fun q ↦ p * focalLossDeriv γ q - (1 - p) * focalLossDeriv γ (1 - q)
  have hD_mono : StrictMonoOn D (Ioo 0 1) := by
    intro q₁ hq₁ q₂ hq₂ hlt
    have h1 := mul_lt_mul_of_pos_left (focalLossDeriv_strictMonoOn hγ.le hq₁ hq₂ hlt) hp0
    have h2 := mul_lt_mul_of_pos_left (focalLossDeriv_strictMonoOn hγ.le
      ⟨sub_pos.mpr hq₂.2, by linarith [hq₂.1]⟩
      ⟨sub_pos.mpr hq₁.2, by linarith [hq₁.1]⟩ (by linarith)) (by linarith : 0 < 1 - p)
    dsimp only [D]; linarith
  have hD_star : D q_star = 0 := by
    have hd_t : focalLossDeriv γ q_star = -focalAlphaStar γ P / p :=
      focalLossDeriv_toReal_focalOptim hγ.le hN htrueS
    have hd_f : focalLossDeriv γ (1 - q_star) = -focalAlphaStar γ P / (1 - p) := by
      simpa only [hq_star_false, hp_false] using focalLossDeriv_toReal_focalOptim hγ.le hN hfalseS
    dsimp only [D]; rw [hd_t, hd_f]; have h1p : 1 - p ≠ 0 := by linarith
    field_simp [hp0.ne', h1p]; ring
  set q1 : ℝ := binaryPowerLawProb p γ
  have hq1_mem : q1 ∈ Ioo 0 1 := binaryPowerLawProb_mem_Ioo hp0 hp_lt1
  have hD_q1 : D q1 ≤ 0 := by
    have hq1_pos : 0 < q1 := hq1_mem.1; have h1mq1_pos : 0 < 1 - q1 := sub_pos.mpr hq1_mem.2
    have hsub : (1 - p) * q1 ^ (γ - 1) = p * (1 - q1) ^ (γ - 1) * ((1 - q1) / q1) := by
      have hmul : ((1 - p) * q1 ^ (γ - 1)) * q1 =
          (p * (1 - q1) ^ (γ - 1) * ((1 - q1) / q1)) * q1 := by
        calc ((1 - p) * q1 ^ (γ - 1)) * q1
            = (1 - p) * q1 ^ γ := by rw [mul_assoc, rpow_sub_one_mul_self hq1_pos]
          _ = p * (1 - q1) ^ γ := binaryPowerLawProb_ratio_rpow hp0 hp_lt1 hγ.ne'
          _ = p * ((1 - q1) ^ (γ - 1) * (1 - q1)) := by rw [rpow_sub_one_mul_self h1mq1_pos]
          _ = (p * (1 - q1) ^ (γ - 1) * ((1 - q1) / q1)) * q1 := by field_simp [hq1_pos.ne']
      exact mul_right_cancel₀ hq1_pos.ne' hmul
    have hD_eq : D q1 = p * ((1 - q1) ^ (γ - 1) / q1) *
        (γ * ((1 - q1) * Real.log (1 / (1 - q1)) - q1 * Real.log (1 / q1)) + (2 * q1 - 1)) := by
      dsimp only [D]; rw [binary_D_eq hq1_pos h1mq1_pos hsub]
      field_simp [hq1_pos.ne', h1mq1_pos.ne']; ring
    rw [hD_eq]; have hfac_pos : 0 < p * ((1 - q1) ^ (γ - 1) / q1) :=
      mul_pos hp0 (div_pos (Real.rpow_pos_of_pos h1mq1_pos (γ - 1)) hq1_pos)
    have hq1_half : q1 ≤ 1 / 2 := binaryPowerLawProb_le_half hp0 hp1 hγ
    have hdel : (1 - q1) * Real.log (1 / (1 - q1)) - q1 * Real.log (1 / q1) ≤ 0 :=
      sub_nonpos.mpr (one_sub_mul_log_le_mul_log hq1_pos hq1_half)
    exact mul_nonpos_of_nonneg_of_nonpos hfac_pos.le
      (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hγ.le hdel) (by linarith))
  set q2 : ℝ := binaryPowerLawProb p (γ + 1)
  have hq2_mem : q2 ∈ Ioo 0 1 := binaryPowerLawProb_mem_Ioo hp0 hp_lt1
  have hD_q2 : 0 ≤ D q2 := by
    have hq2_pos : 0 < q2 := hq2_mem.1; have h1mq2_pos : 0 < 1 - q2 := sub_pos.mpr hq2_mem.2
    have hsub : (1 - p) * q2 ^ (γ - 1) = p * (1 - q2) ^ (γ - 1) * ((1 - q2) ^ 2 / q2 ^ 2) := by
      have hmul : ((1 - p) * q2 ^ (γ - 1)) * q2 ^ 2 =
          (p * (1 - q2) ^ (γ - 1) * ((1 - q2) ^ 2 / q2 ^ 2)) * q2 ^ 2 := by
        calc ((1 - p) * q2 ^ (γ - 1)) * q2 ^ 2
            = (1 - p) * q2 ^ (γ + 1) := by rw [mul_assoc, rpow_sub_one_mul_sq hq2_pos]
          _ = p * (1 - q2) ^ (γ + 1) :=
              binaryPowerLawProb_ratio_rpow hp0 hp_lt1 (by linarith : γ + 1 ≠ 0)
          _ = p * ((1 - q2) ^ (γ - 1) * (1 - q2) ^ 2) := by rw [rpow_sub_one_mul_sq h1mq2_pos]
          _ = (p * (1 - q2) ^ (γ - 1) * ((1 - q2) ^ 2 / q2 ^ 2)) * q2 ^ 2 := by
              field_simp [hq2_pos.ne']
      exact mul_right_cancel₀ (pow_ne_zero 2 hq2_pos.ne') hmul
    have hD_eq : D q2 = γ * p * ((1 - q2) ^ (γ - 1) / q2 ^ 2) *
        ((1 - q2) ^ 2 * Real.log (1 / (1 - q2)) - q2 ^ 2 * Real.log (1 / q2)) := by
      dsimp only [D]; rw [binary_D_eq hq2_pos h1mq2_pos hsub]
      field_simp [hq2_pos.ne', h1mq2_pos.ne']; ring
    rw [hD_eq]; have hfac_pos : 0 < γ * p * ((1 - q2) ^ (γ - 1) / q2 ^ 2) :=
      mul_pos (mul_pos hγ hp0)
        (div_pos (Real.rpow_pos_of_pos h1mq2_pos (γ - 1)) (sq_pos_of_pos hq2_pos))
    exact mul_nonneg hfac_pos.le (sub_nonneg.mpr
      (sq_mul_log_le_one_sub_sq_mul_log hq2_pos (binaryPowerLawProb_le_half hp0 hp1 (by linarith))))
  refine ⟨by_contra fun hgt ↦ ?_, by_contra fun hlt ↦ ?_⟩
  · push Not at hgt; linarith [hD_mono hq_star_mem hq1_mem hgt]
  · push Not at hlt; linarith [hD_mono hq2_mem hq_star_mem hlt]

/-- Proposition 9 (Eq. (34)): for $p \in (0, 1/2]$ and $\gamma > 0$,
$\widetilde{Q}_{\gamma+1}(1) - \widetilde{Q}_\gamma(1) \le
\frac{|\log(p / (1 - p))|}{4\gamma^2}$. -/
theorem binaryPowerLawProb_diff_le {p γ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hγ : 0 < γ) :
    binaryPowerLawProb p (γ + 1) - binaryPowerLawProb p γ ≤
      |Real.log (p / (1 - p))| / (4 * γ ^ 2) := by
  have hp_lt1 : p < 1 := hp1.trans_lt (by norm_num); have h1mp : 0 < 1 - p := sub_pos.mpr hp_lt1
  let f : ℝ → ℝ := binaryPowerLawProb p
  let f' : ℝ → ℝ := fun β ↦
    -Real.log (p / (1 - p)) * (binaryPowerLawProb p β * (1 - binaryPowerLawProb p β)) / β ^ 2
  have hrpow_deriv : ∀ {a β : ℝ}, 0 < a → 0 < β →
      HasDerivAt (fun t : ℝ ↦ a ^ (1 / t)) (a ^ (1 / β) * Real.log a * (-1 / β ^ 2)) β := by
    intro a β ha hβ
    have hinv : HasDerivAt (fun t : ℝ ↦ 1 / t) (-1 / β ^ 2) β := by
      simpa [one_div, neg_div] using hasDerivAt_inv hβ.ne'
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp ((1 / t) * Real.log a))
        (Real.exp ((1 / β) * Real.log a) * ((-1 / β ^ 2) * Real.log a)) β :=
      (hinv.mul_const (Real.log a)).exp
    refine (hexp.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with t; rw [Real.rpow_def_of_pos ha, mul_comm]
    · rw [Real.rpow_def_of_pos ha, mul_comm (Real.log a)]; ring
  have hf_deriv : ∀ β : ℝ, 0 < β → HasDerivAt f (f' β) β := by
    intro β hβ
    have hden_pos : 0 < p ^ (1 / β) + (1 - p) ^ (1 / β) :=
      add_pos (Real.rpow_pos_of_pos hp0 (1 / β)) (Real.rpow_pos_of_pos h1mp (1 / β))
    have hu := hrpow_deriv hp0 hβ; have hv := hrpow_deriv h1mp hβ
    refine (hu.fun_div (hu.fun_add hv) hden_pos.ne').congr_deriv ?_; dsimp only [f']
    rw [one_sub_binaryPowerLawProb hp0 hp_lt1, binaryPowerLawProb_def,
      Real.log_div hp0.ne' h1mp.ne']
    field_simp [hden_pos.ne', hβ.ne']; ring
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : γ < γ + 1)
    (fun β hβ ↦ (hf_deriv β (hγ.trans_le hβ.1)).continuousAt.continuousWithinAt)
    (fun β hβ ↦ hf_deriv β (hγ.trans hβ.1))
  have hslope : f' ξ = binaryPowerLawProb p (γ + 1) - binaryPowerLawProb p γ := by
    simpa [f] using hξ_eq
  have habs_log : -Real.log (p / (1 - p)) = |Real.log (p / (1 - p))| :=
    (abs_of_nonpos (Real.log_nonpos (div_nonneg hp0.le h1mp.le)
      ((div_le_one h1mp).mpr (by linarith)))).symm
  have hq_mem : binaryPowerLawProb p ξ ∈ Ioo 0 1 := binaryPowerLawProb_mem_Ioo hp0 hp_lt1
  have hprod_nn : 0 ≤ binaryPowerLawProb p ξ * (1 - binaryPowerLawProb p ξ) :=
    mul_nonneg hq_mem.1.le (sub_nonneg.mpr hq_mem.2.le)
  have hprod_le : binaryPowerLawProb p ξ * (1 - binaryPowerLawProb p ξ) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (binaryPowerLawProb p ξ - 1 / 2)]
  have hξ_pos : 0 < ξ := hγ.trans hξ_mem.1
  have hsq_le : γ ^ 2 ≤ ξ ^ 2 := by nlinarith [hξ_mem.1]
  rw [← hslope]; dsimp only [f']; rw [habs_log]
  calc |Real.log (p / (1 - p))| * (binaryPowerLawProb p ξ * (1 - binaryPowerLawProb p ξ)) / ξ ^ 2
      ≤ |Real.log (p / (1 - p))| * (1 / 4) / ξ ^ 2 := by gcongr
    _ = |Real.log (p / (1 - p))| / (4 * ξ ^ 2) := by ring
    _ ≤ |Real.log (p / (1 - p))| / (4 * γ ^ 2) := by gcongr

end Papers.arxiv_2603_02533

end

end
