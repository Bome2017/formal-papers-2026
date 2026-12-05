module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Skórski, "Birthday Estimators Are
   Uniformly Optimal for Renyi Entropy", arXiv:2610.28581 (v1),
   https://arxiv.org/abs/2610.28581. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Entropy

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Preliminaries: Collision Probability, Rényi Entropy, Order Cap, and Elementary Bounds

Formalization of Section 2.1, Section 2.4, and Lemma 7 (`\label{lem:cap}`, entropy order cap) of
Maciej Skórski, *Birthday Estimators Are Uniformly Optimal for Rényi Entropy*
(`arXiv:2610.28581v1`).

## Main declarations

- Section 2.1 (Collision probability, Rényi entropy, min-entropy, and effective alphabet scale):
  - `Papers.arxiv_2610_28581.collisionProb`: order-$d$ collision probability
    $P_d(p) = C_d(p) = \sum_x p_x^d$.
  - `Papers.arxiv_2610_28581.collisionNorm`: collision $\ell_d$-norm $\|p\|_d = P_d(p)^{1/d}$.
  - `Papers.arxiv_2610_28581.renyiEntropy`: real-valued order-$d$ Rényi entropy
    $H_d(p) = -\log P_d(p) / (d - 1)$ and its bridges
    `ofReal_renyiEntropy_eq_pmfRenyiEntropy` and `toReal_pmfRenyiEntropy_eq_renyiEntropy` to
    `InformationTheory.pmfRenyiEntropy`.
  - `Papers.arxiv_2610_28581.toReal_pmfMinEntropy_eq_neg_log_iSup`,
    `Papers.arxiv_2610_28581.toReal_pmfMinEntropy_eq_neg_log_sup'`,
    `Papers.arxiv_2610_28581.toReal_pmfMinEntropy_le_renyiEntropy`, and
    `Papers.arxiv_2610_28581.toReal_pmfMinEntropy_le_log_card`: min-entropy identity
    $H_\infty(p) = -\log p_{\max}$ and bounds $H_\infty(p) \le H_d(p) \le \log k$.
  - `Papers.arxiv_2610_28581.alphabetScale`: effective alphabet scale $K = k^{1 - 1/d}$.
  - `Papers.arxiv_2610_28581.card_rpow_one_sub_le_collisionProb` and
    `Papers.arxiv_2610_28581.inv_collisionNorm_le_alphabetScale`: power-mean lower bound
    $P_d(p) \ge k^{1-d}$ and distribution scale bound $\|p\|_d^{-1} \le K$, with equality on the
    uniform distribution.
- Lemma 7 (`\label{lem:cap}`, Entropy order cap):
  - `Papers.arxiv_2610_28581.renyiEntropy_anti_nat`,
    `Papers.arxiv_2610_28581.sub_renyiEntropy_nonneg_of_le`,
    `Papers.arxiv_2610_28581.renyiEntropy_sub_le_log_card_div_of_le`, and
    `Papers.arxiv_2610_28581.renyiEntropy_sub_le_log_div_of_card_le`: order monotonicity and
    $0 \le H_{d'}(p) - H_d(p) \le \frac{\log k}{d' - 1}$ for $2 \le d' \le d$.
- Section 2.4 (Elementary inequalities):
  - `Papers.arxiv_2610_28581.div_pow_le_choose`,
    `Papers.arxiv_2610_28581.mul_choose_pred_eq_mul_choose`,
    `Papers.arxiv_2610_28581.choose_pred_eq_div_mul_choose`,
    `Papers.arxiv_2610_28581.choose_pred_le_half_choose`,
    `Papers.arxiv_2610_28581.choose_sub_choose_pred`,
    `Papers.arxiv_2610_28581.choose_pred_le_pow_div_factorial`, and
    `Papers.arxiv_2610_28581.div_exp_pow_le_factorial`.

## Source correspondence

In `main.tex`:
- Section 2.1 (lines 190–196): `collisionProb`, `collisionNorm`, `renyiEntropy`,
  `toReal_pmfMinEntropy_eq_neg_log_iSup`, `toReal_pmfMinEntropy_eq_neg_log_sup'`,
  `toReal_pmfMinEntropy_le_renyiEntropy`, `toReal_pmfMinEntropy_le_log_card`, `alphabetScale`,
  `card_rpow_one_sub_le_collisionProb`, `inv_collisionNorm_le_alphabetScale`,
  `collisionProb_of_apply_eq_inv_card`, `inv_collisionNorm_eq_alphabetScale_of_apply_eq_inv_card`.
- Lemma 7 (`\label{lem:cap}`, lines 460–470): `renyiEntropy_anti_nat`,
  `sub_renyiEntropy_nonneg_of_le`, `renyiEntropy_sub_le_log_card_div_of_le`,
  `renyiEntropy_sub_le_log_div_of_card_le`.
- Section 2.4 (lines 213–215): `div_pow_le_choose`, `mul_choose_pred_eq_mul_choose`,
  `choose_pred_eq_div_mul_choose`, `choose_pred_le_half_choose`, `choose_sub_choose_pred`,
  `choose_pred_le_pow_div_factorial`, `div_exp_pow_le_factorial`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory

namespace Papers.arxiv_2610_28581

variable {α : Type*}

/-! ### Section 2.1: Collision probability, Rényi entropy, and order cap -/

/-- Order-$d$ collision probability $P_d(p) = C_d(p) = \sum_{x \in \alpha} p(x)^d$ of a probability
mass function `p : PMF α` on a finite alphabet `α`. -/
def collisionProb [Fintype α] (d : ℕ) (p : PMF α) : ℝ :=
  ∑ x : α, (p x).toReal ^ d

/-- Definitional unfolding of `collisionProb d p`. -/
lemma collisionProb_def [Fintype α] (d : ℕ) (p : PMF α) :
    collisionProb d p = ∑ x : α, (p x).toReal ^ d := by rfl

/-- At order $d = 1$, the collision probability equals $1$. -/
@[simp, grind =]
lemma collisionProb_one [Fintype α] (p : PMF α) : collisionProb 1 p = 1 := by
  simp [collisionProb_def]

/-- Collision probability is nonnegative for every order $d$. -/
lemma collisionProb_nonneg [Fintype α] (d : ℕ) (p : PMF α) : 0 ≤ collisionProb d p :=
  Finset.sum_nonneg fun _ _ ↦ pow_nonneg ENNReal.toReal_nonneg d

/-- Collision probability is strictly positive for every order $d$ and every `p : PMF α`. -/
lemma collisionProb_pos [Fintype α] (d : ℕ) (p : PMF α) : 0 < collisionProb d p := by
  obtain ⟨a, ha⟩ := p.support_nonempty
  have hpa : 0 < (p a).toReal :=
    ENNReal.toReal_pos ((p.mem_support_iff a).mp ha) (p.apply_ne_top a)
  exact (pow_pos hpa d).trans_le <|
    Finset.single_le_sum (fun _ _ ↦ pow_nonneg ENNReal.toReal_nonneg d) (Finset.mem_univ a)

/-- For every order $d \ge 1$, the collision probability is at most $1$. -/
lemma collisionProb_le_one [Fintype α] {d : ℕ} (hd : 1 ≤ d) (p : PMF α) :
    collisionProb d p ≤ 1 := by
  calc
    collisionProb d p = ∑ x : α, (p x).toReal ^ d := by rfl
    _ ≤ ∑ x : α, (p x).toReal ^ 1 := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have hx0 : 0 ≤ (p x).toReal := ENNReal.toReal_nonneg
      have hx1 : (p x).toReal ≤ 1 :=
        ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x)
      exact pow_le_pow_of_le_one hx0 hx1 hd
    _ = 1 := by simp

/-- The collision $\ell_d$-norm $\|p\|_d = P_d(p)^{1/d}$. -/
def collisionNorm [Fintype α] (d : ℕ) (p : PMF α) : ℝ :=
  (collisionProb d p) ^ (1 / (d : ℝ))

/-- Definitional unfolding of `collisionNorm d p`. -/
lemma collisionNorm_def [Fintype α] (d : ℕ) (p : PMF α) :
    collisionNorm d p = (collisionProb d p) ^ (1 / (d : ℝ)) := by rfl

/-- The collision norm $\|p\|_d$ is nonnegative. -/
lemma collisionNorm_nonneg [Fintype α] (d : ℕ) (p : PMF α) : 0 ≤ collisionNorm d p :=
  Real.rpow_nonneg (collisionProb_nonneg d p) _

/-- The collision norm $\|p\|_d$ is strictly positive. -/
lemma collisionNorm_pos [Fintype α] (d : ℕ) (p : PMF α) : 0 < collisionNorm d p :=
  Real.rpow_pos_of_pos (collisionProb_pos d p) _

/-- For $d \ge 1$, the collision norm satisfies $\|p\|_d \le 1$. -/
lemma collisionNorm_le_one [Fintype α] {d : ℕ} (hd : 1 ≤ d) (p : PMF α) :
    collisionNorm d p ≤ 1 := by
  have hd0 : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
  exact Real.rpow_le_one (collisionProb_nonneg d p) (collisionProb_le_one hd p) hd0

/-- For $d \ge 1$, raising `collisionNorm d p` to the real power `(d : ℝ)` recovers
`collisionProb d p`. -/
lemma collisionNorm_rpow_natCast [Fintype α] {d : ℕ} (hd : 1 ≤ d) (p : PMF α) :
    (collisionNorm d p) ^ (d : ℝ) = collisionProb d p := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [collisionNorm_def, ← Real.rpow_mul (collisionProb_nonneg d p), one_div_mul_cancel hd0,
    Real.rpow_one]

/-- For $d \ge 1$, raising `collisionNorm d p` to the natural power `d` recovers
`collisionProb d p`. -/
@[simp, grind =]
lemma collisionNorm_pow [Fintype α] {d : ℕ} (hd : 1 ≤ d) (p : PMF α) :
    (collisionNorm d p) ^ d = collisionProb d p := by
  rw [← Real.rpow_natCast, collisionNorm_rpow_natCast hd]

/-- Real-valued order-$d$ Rényi entropy $H_d(p) = -\log P_d(p) / (d - 1)$ in nats. -/
def renyiEntropy [Fintype α] (d : ℕ) (p : PMF α) : ℝ :=
  -Real.log (collisionProb d p) / ((d : ℝ) - 1)

/-- Definitional unfolding of `renyiEntropy d p`. -/
lemma renyiEntropy_def [Fintype α] (d : ℕ) (p : PMF α) :
    renyiEntropy d p = -Real.log (collisionProb d p) / ((d : ℝ) - 1) := by rfl

/-- Equivalent collision-norm expression $H_d(p) = \frac{d}{d - 1} \log(1 / \|p\|_d)$ for
$d \ge 1$. -/
lemma renyiEntropy_eq_mul_log_inv_collisionNorm [Fintype α] {d : ℕ} (hd : 1 ≤ d) (p : PMF α) :
    renyiEntropy d p = ((d : ℝ) / ((d : ℝ) - 1)) * Real.log (1 / collisionNorm d p) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [renyiEntropy_def, one_div, Real.log_inv, collisionNorm_def,
    Real.log_rpow (collisionProb_pos d p)]
  field_simp [hd0]

/-- For $d \ge 2$, the real-valued Rényi entropy $H_d(p)$ is nonnegative. -/
lemma renyiEntropy_nonneg [Fintype α] {d : ℕ} (hd : 2 ≤ d) (p : PMF α) :
    0 ≤ renyiEntropy d p := by
  rw [renyiEntropy_def]
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hlog : Real.log (collisionProb d p) ≤ 0 :=
    Real.log_nonpos (collisionProb_nonneg d p) (collisionProb_le_one (by omega) p)
  exact div_nonneg (neg_nonneg.mpr hlog) hd1.le

/-- Exact bridge from real-valued `renyiEntropy d p` to `InformationTheory.pmfRenyiEntropy` for
integer order $d \ge 2$. -/
theorem ofReal_renyiEntropy_eq_pmfRenyiEntropy [Fintype α] {d : ℕ} (hd : 2 ≤ d) (p : PMF α) :
    ENNReal.ofReal (renyiEntropy d p) = InformationTheory.pmfRenyiEntropy (d : ℝ≥0∞) p := by
  have hd0 : (d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1 : (d : ℝ≥0∞) ≠ 1 := by
    intro h
    have : d = 1 := by exact_mod_cast h
    omega
  have hdtop : (d : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top d
  rw [InformationTheory.pmfRenyiEntropy_fintype hd0 hd1 hdtop p, ENNReal.toReal_natCast]
  congr 1
  have hsum : (∑ x : α, (p x).toReal ^ (d : ℝ)) = collisionProb d p := by
    rw [collisionProb_def]
    exact Finset.sum_congr rfl fun x _ ↦ Real.rpow_natCast (p x).toReal d
  rw [hsum, renyiEntropy_def, div_eq_inv_mul,
    show (1 - (d : ℝ))⁻¹ * Real.log (collisionProb d p) =
      ((d : ℝ) - 1)⁻¹ * -Real.log (collisionProb d p) by
      rw [show (1 : ℝ) - (d : ℝ) = -((d : ℝ) - 1) by ring, inv_neg, neg_mul_comm]]

/-- Exact `.toReal` bridge from `InformationTheory.pmfRenyiEntropy` to `renyiEntropy d p` for
integer order $d \ge 2$. -/
@[simp, grind =]
theorem toReal_pmfRenyiEntropy_eq_renyiEntropy [Fintype α] {d : ℕ} (hd : 2 ≤ d) (p : PMF α) :
    (InformationTheory.pmfRenyiEntropy (d : ℝ≥0∞) p).toReal = renyiEntropy d p := by
  rw [← ofReal_renyiEntropy_eq_pmfRenyiEntropy hd p,
    ENNReal.toReal_ofReal (renyiEntropy_nonneg hd p)]

/-- For any discrete distribution `p : PMF α`, the min-entropy satisfies
$H_\infty(p) = -\log(\sup_x p(x))$. -/
theorem toReal_pmfMinEntropy_eq_neg_log_iSup (p : PMF α) :
    (InformationTheory.pmfMinEntropy p).toReal = -Real.log ((⨆ x : α, p x).toReal) := by
  obtain ⟨a, ha⟩ := p.support_nonempty
  have hsup_pos : (⨆ x : α, p x) ≠ 0 :=
    (((p.apply_pos_iff a).mpr ha).trans_le (le_iSup (fun x ↦ p x) a)).ne'
  have hsup_le : (⨆ x : α, p x) ≤ 1 := iSup_le p.coe_le_one
  have hsup_top : (⨆ x : α, p x) ≠ ∞ := (hsup_le.trans_lt ENNReal.one_lt_top).ne
  have hpos_r : 0 < (⨆ x : α, p x).toReal := ENNReal.toReal_pos hsup_pos hsup_top
  have hle_r : (⨆ x : α, p x).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top hsup_le
  have hneg_nn : 0 ≤ -Real.log ((⨆ x : α, p x).toReal) :=
    neg_nonneg.mpr (Real.log_nonpos hpos_r.le hle_r)
  rw [InformationTheory.pmfMinEntropy_def, ENNReal.log_pos_real hsup_pos hsup_top]
  change (((-Real.log ((⨆ x : α, p x).toReal) : ℝ) : EReal).toENNReal).toReal =
    -Real.log ((⨆ x : α, p x).toReal)
  rw [EReal.real_coe_toENNReal, ENNReal.toReal_ofReal hneg_nn]

/-- On a finite alphabet `α`, the min-entropy equals $H_\infty(p) = -\log p_{\max}$ where
$p_{\max} = \max_{x \in \alpha} p(x)$. -/
theorem toReal_pmfMinEntropy_eq_neg_log_sup' [Fintype α] (p : PMF α) :
    (InformationTheory.pmfMinEntropy p).toReal =
      -Real.log (Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr p.support_nonempty.nonempty)
        (fun x ↦ (p x).toReal)) := by
  rw [toReal_pmfMinEntropy_eq_neg_log_iSup]
  have hne : (Finset.univ : Finset α).Nonempty :=
    Finset.univ_nonempty_iff.mpr p.support_nonempty.nonempty
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_max_image (Finset.univ : Finset α)
    (fun x ↦ (p x).toReal) hne
  have hsup_eq : (⨆ x : α, p x) = p x₀ := by
    refine le_antisymm (iSup_le fun x ↦ ?_) (le_iSup (fun x ↦ p x) x₀)
    exact (ENNReal.toReal_le_toReal (p.apply_ne_top x) (p.apply_ne_top x₀)).mp
      (hx₀ x (Finset.mem_univ x))
  have hfin_eq :
      Finset.univ.sup' hne (fun x ↦ (p x).toReal) = (p x₀).toReal := by
    refine le_antisymm (Finset.sup'_le hne _ fun x _ ↦ hx₀ x (Finset.mem_univ x)) ?_
    exact Finset.le_sup' (fun x ↦ (p x).toReal) (Finset.mem_univ x₀)
  rw [hsup_eq, hfin_eq]

/-- For $d \ge 2$, the min-entropy satisfies $H_\infty(p) \le H_d(p)$. -/
theorem toReal_pmfMinEntropy_le_renyiEntropy [Fintype α] {d : ℕ} (hd : 2 ≤ d) (p : PMF α) :
    (InformationTheory.pmfMinEntropy p).toReal ≤ renyiEntropy d p := by
  have hd1 : (1 : ℝ) < (d : ℝ) := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have h := InformationTheory.pmfMinEntropy_le_pmfRenyiEntropy_ofReal hd1 p
  rw [ENNReal.ofReal_natCast, ← ofReal_renyiEntropy_eq_pmfRenyiEntropy hd p] at h
  exact (ENNReal.toReal_le_toReal (InformationTheory.pmfMinEntropy_ne_top p)
    ENNReal.ofReal_ne_top).mpr h |>.trans_eq (ENNReal.toReal_ofReal (renyiEntropy_nonneg hd p))

/-- For $d \ge 2$, the order-$d$ Rényi entropy is at most $\log |\alpha|$. -/
theorem renyiEntropy_le_log_card [Fintype α] {d : ℕ} (hd : 2 ≤ d) (p : PMF α) :
    renyiEntropy d p ≤ Real.log (Fintype.card α : ℝ) := by
  have hle := InformationTheory.pmfRenyiEntropy_le_log_card (d : ℝ≥0∞) p
  rw [← ofReal_renyiEntropy_eq_pmfRenyiEntropy hd p] at hle
  have hne : Nonempty α := p.support_nonempty.nonempty
  have hlog_nn : 0 ≤ Real.log (Fintype.card α : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  exact (ENNReal.ofReal_le_ofReal_iff hlog_nn).mp hle

/-- On a finite alphabet `α`, the min-entropy satisfies $H_\infty(p) \le \log |\alpha|$. -/
theorem toReal_pmfMinEntropy_le_log_card [Fintype α] (p : PMF α) :
    (InformationTheory.pmfMinEntropy p).toReal ≤ Real.log (Fintype.card α : ℝ) :=
  (toReal_pmfMinEntropy_le_renyiEntropy (d := 2) le_rfl p).trans
    (renyiEntropy_le_log_card (d := 2) le_rfl p)

/-- On a uniform distribution over `α`, the order-$d$ Rényi entropy equals $\log |\alpha|$. -/
theorem renyiEntropy_of_apply_eq_inv_card [Fintype α] {d : ℕ} (hd : 2 ≤ d) {p : PMF α}
    (hp : ∀ x : α, p x = (Fintype.card α : ℝ≥0∞)⁻¹) :
    renyiEntropy d p = Real.log (Fintype.card α : ℝ) := by
  have hne : Nonempty α := p.support_nonempty.nonempty
  have hlog_nn : 0 ≤ Real.log (Fintype.card α : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  rw [← toReal_pmfRenyiEntropy_eq_renyiEntropy hd p,
    InformationTheory.pmfRenyiEntropy_of_apply_eq_inv_card (d : ℝ≥0∞) hp,
    ENNReal.toReal_ofReal hlog_nn]

/-- Effective alphabet scale $K = k^{1 - 1/d}$. -/
def alphabetScale (k d : ℕ) : ℝ :=
  (k : ℝ) ^ (1 - 1 / (d : ℝ))

/-- Definitional unfolding of `alphabetScale k d`. -/
lemma alphabetScale_def (k d : ℕ) :
    alphabetScale k d = (k : ℝ) ^ (1 - 1 / (d : ℝ)) := by rfl

/-- The effective alphabet scale $K = k^{1 - 1/d}$ is nonnegative. -/
lemma alphabetScale_nonneg (k d : ℕ) : 0 ≤ alphabetScale k d :=
  Real.rpow_nonneg (Nat.cast_nonneg k) _

/-- For $k \ge 1$, the effective alphabet scale $K = k^{1 - 1/d}$ is strictly positive. -/
lemma alphabetScale_pos {k : ℕ} (hk : 1 ≤ k) (d : ℕ) : 0 < alphabetScale k d :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _

/-- For $k \ge 1$ and $d \ge 1$, $1 \le K = k^{1 - 1/d}$. -/
lemma one_le_alphabetScale {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) :
    1 ≤ alphabetScale k d := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hexp : 0 ≤ 1 - 1 / (d : ℝ) := sub_nonneg.mpr (div_le_one_of_le₀ hd1 (by positivity))
  exact Real.one_le_rpow hk1 hexp

/-- For $k \ge 1$ and $d \ge 1$, $K = k^{1 - 1/d} \le k$. -/
lemma alphabetScale_le_self {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) :
    alphabetScale k d ≤ (k : ℝ) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hexp : 1 - 1 / (d : ℝ) ≤ 1 := sub_le_self 1 (by positivity)
  rw [alphabetScale_def]
  exact (Real.rpow_le_rpow_of_exponent_le hk1 hexp).trans_eq (Real.rpow_one _)

/-- For $d \ge 1$, $K^d = k^{d - 1}$ in real powers. -/
lemma alphabetScale_rpow_eq {k d : ℕ} (hd : 1 ≤ d) :
    (alphabetScale k d) ^ (d : ℝ) = (k : ℝ) ^ ((d : ℝ) - 1) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [alphabetScale_def, ← Real.rpow_mul (Nat.cast_nonneg k)]
  congr 1
  field_simp [hd0]

/-- For $d \ge 1$, $K^d = k^{d - 1}$ in natural powers. -/
@[simp, grind =]
lemma alphabetScale_pow {k d : ℕ} (hd : 1 ≤ d) :
    (alphabetScale k d) ^ d = (k : ℝ) ^ (d - 1) := by
  rw [← Real.rpow_natCast, alphabetScale_rpow_eq hd, ← Real.rpow_natCast,
    Nat.cast_sub hd, Nat.cast_one]

/-- Monotonicity of `alphabetScale k d` in the alphabet size $k$ for $d \ge 1$. -/
lemma alphabetScale_mono_left {k₁ k₂ d : ℕ} (hk : k₁ ≤ k₂) (hd : 1 ≤ d) :
    alphabetScale k₁ d ≤ alphabetScale k₂ d := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hexp : 0 ≤ 1 - 1 / (d : ℝ) := sub_nonneg.mpr (div_le_one_of_le₀ hd1 (by positivity))
  exact Real.rpow_le_rpow (Nat.cast_nonneg k₁) (by exact_mod_cast hk) hexp

/-- Monotonicity of `alphabetScale k d` in the order $d$ for $k \ge 1$ and $1 \le d₁ \le d₂$. -/
lemma alphabetScale_mono_right {k d₁ d₂ : ℕ} (hk : 1 ≤ k) (hd₁ : 1 ≤ d₁) (hdd : d₁ ≤ d₂) :
    alphabetScale k d₁ ≤ alphabetScale k d₂ := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hd₁_pos : (0 : ℝ) < (d₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd₁₂ : (d₁ : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hdd
  have hexp : 1 - 1 / (d₁ : ℝ) ≤ 1 - 1 / (d₂ : ℝ) :=
    sub_le_sub_left (one_div_le_one_div_of_le hd₁_pos hd₁₂) 1
  exact Real.rpow_le_rpow_of_exponent_le hk1 hexp

/-- Logarithm of the effective alphabet scale: $\log K = (1 - 1/d) \log k$. -/
lemma log_alphabetScale (k d : ℕ) :
    Real.log (alphabetScale k d) = (1 - 1 / (d : ℝ)) * Real.log (k : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [alphabetScale_def, Nat.cast_zero, Real.log_zero, mul_zero]
    by_cases hy : 1 - 1 / (d : ℝ) = 0
    · rw [hy, Real.rpow_zero, Real.log_one]
    · rw [Real.zero_rpow hy, Real.log_zero]
  · rw [alphabetScale_def, Real.log_rpow (Nat.cast_pos.mpr hk)]

/-- For $k \ge 1$ and $d \ge 2$, $\log k \le 2 \log K$. -/
lemma log_le_two_mul_log_alphabetScale {k d : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d) :
    Real.log (k : ℝ) ≤ 2 * Real.log (alphabetScale k d) := by
  rw [log_alphabetScale]
  have hlog : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdiv : 1 / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd2
  nlinarith

/-- Power-mean lower bound on the collision probability: for every order $d$,
$|\alpha|^{1 - d} \le P_d(p)$. -/
theorem card_rpow_one_sub_le_collisionProb [Fintype α] (d : ℕ) (p : PMF α) :
    (Fintype.card α : ℝ) ^ (1 - (d : ℝ)) ≤ collisionProb d p := by
  have hne : Nonempty α := p.support_nonempty.nonempty
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ d) := convexOn_pow d
  have hw_nonneg : ∀ _ : α, 0 ≤ (Fintype.card α : ℝ)⁻¹ := fun _ ↦ inv_nonneg.mpr hcard_pos.le
  have hw_sum : ∑ _ : α, (Fintype.card α : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
  have hz_mem : ∀ x : α, (p x).toReal ∈ Set.Ici (0 : ℝ) := fun x ↦ ENNReal.toReal_nonneg
  have hjensen := hconv.map_sum_le (t := Finset.univ)
    (fun x _ ↦ hw_nonneg x) hw_sum (fun x _ ↦ hz_mem x)
  simp only [smul_eq_mul] at hjensen
  rw [← Finset.mul_sum, p.sum_toReal_eq_one, mul_one, ← Finset.mul_sum, ← collisionProb_def]
    at hjensen
  have hmul := mul_le_mul_of_nonneg_left hjensen hcard_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul] at hmul
  refine le_of_eq_of_le ?_ hmul
  rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hcard_pos.le, mul_comm (Fintype.card α : ℝ),
    ← Real.rpow_add_one hcard_pos.ne']
  congr 1
  ring

/-- The distribution scale $\|p\|_d^{-1}$ never exceeds $K = |\alpha|^{1 - 1/d}$ for $d \ge 1$. -/
theorem inv_collisionNorm_le_alphabetScale [Fintype α] {d : ℕ} (hd : 1 ≤ d) (p : PMF α) :
    (collisionNorm d p)⁻¹ ≤ alphabetScale (Fintype.card α) d := by
  have hne : Nonempty α := p.support_nonempty.nonempty
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow := card_rpow_one_sub_le_collisionProb d p
  have hrpow :=
    Real.rpow_le_rpow (Real.rpow_nonneg hcard_pos.le _) hpow (one_div_nonneg.mpr hd_pos.le)
  rw [← collisionNorm_def, ← Real.rpow_mul hcard_pos.le] at hrpow
  have hinv := inv_anti₀ (Real.rpow_pos_of_pos hcard_pos _) hrpow
  refine hinv.trans_eq ?_
  rw [← Real.rpow_neg hcard_pos.le, alphabetScale_def]
  congr 1
  field_simp [hd_pos.ne']
  ring

/-- For the uniform distribution on `α`, the order-$d$ collision probability equals
$|\alpha|^{1 - d}$. -/
theorem collisionProb_of_apply_eq_inv_card [Fintype α] (d : ℕ) {p : PMF α}
    (hp : ∀ x : α, p x = (Fintype.card α : ℝ≥0∞)⁻¹) :
    collisionProb d p = (Fintype.card α : ℝ) ^ (1 - (d : ℝ)) := by
  have hne : Nonempty α := p.support_nonempty.nonempty
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpoint : ∀ x : α, (p x).toReal = (Fintype.card α : ℝ)⁻¹ := fun x ↦ by
    rw [hp x, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [collisionProb_def]
  simp_rw [hpoint]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_pow, ← Real.rpow_natCast,
    ← Real.rpow_neg hcard_pos.le, mul_comm (Fintype.card α : ℝ),
    ← Real.rpow_add_one hcard_pos.ne']
  congr 1
  ring

/-- For the uniform distribution on `α`, the distribution scale $\|p\|_d^{-1}$ attains the
alphabet scale $K = |\alpha|^{1 - 1/d}$ for $d \ge 1$. -/
theorem inv_collisionNorm_eq_alphabetScale_of_apply_eq_inv_card [Fintype α] {d : ℕ} (hd : 1 ≤ d)
    {p : PMF α} (hp : ∀ x : α, p x = (Fintype.card α : ℝ≥0∞)⁻¹) :
    (collisionNorm d p)⁻¹ = alphabetScale (Fintype.card α) d := by
  have hne : Nonempty α := p.support_nonempty.nonempty
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [collisionNorm_def, collisionProb_of_apply_eq_inv_card d hp, ← Real.rpow_mul hcard_pos.le,
    ← Real.rpow_neg hcard_pos.le, alphabetScale_def]
  congr 1
  field_simp [hd_pos.ne']
  ring

/-- Order antotonicity of real-valued Rényi entropy: for integers $2 \le d' \le d$,
$H_d(p) \le H_{d'}(p)$. -/
theorem renyiEntropy_anti_nat [Fintype α] {d' d : ℕ} (hd' : 2 ≤ d') (hdd : d' ≤ d) (p : PMF α) :
    renyiEntropy d p ≤ renyiEntropy d' p := by
  have hd : 2 ≤ d := hd'.trans hdd
  have hanti :
      InformationTheory.pmfRenyiEntropy (d : ℝ≥0∞) p ≤
        InformationTheory.pmfRenyiEntropy (d' : ℝ≥0∞) p :=
    InformationTheory.pmfRenyiEntropy_anti p
      (show (d' : ℝ≥0∞) ≤ (d : ℝ≥0∞) by exact_mod_cast hdd)
  rw [← ofReal_renyiEntropy_eq_pmfRenyiEntropy hd p,
    ← ofReal_renyiEntropy_eq_pmfRenyiEntropy hd' p] at hanti
  exact (ENNReal.ofReal_le_ofReal_iff (renyiEntropy_nonneg hd' p)).mp hanti

/-- For integers $2 \le d' \le d$, the Rényi entropy difference $H_{d'}(p) - H_d(p)$ is
nonnegative (first inequality of the entropy order-cap lemma). -/
theorem sub_renyiEntropy_nonneg_of_le [Fintype α] {d' d : ℕ} (hd' : 2 ≤ d') (hdd : d' ≤ d)
    (p : PMF α) : 0 ≤ renyiEntropy d' p - renyiEntropy d p :=
  sub_nonneg.mpr (renyiEntropy_anti_nat hd' hdd p)

/-- Entropy order cap on a finite alphabet `α`: for integers $2 \le d' \le d$,
$H_{d'}(p) - H_d(p) \le \frac{\log |\alpha|}{d' - 1}$. -/
theorem renyiEntropy_sub_le_log_card_div_of_le [Fintype α] {d' d : ℕ} (hd' : 2 ≤ d')
    (hdd : d' ≤ d) (p : PMF α) :
    renyiEntropy d' p - renyiEntropy d p ≤ Real.log (Fintype.card α : ℝ) / ((d' : ℝ) - 1) := by
  have hd : 2 ≤ d := hd'.trans hdd
  have hd'1 : (1 : ℝ) < (d' : ℝ) := by
    have : (2 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast hd'
    linarith
  have hmin_ne_top : InformationTheory.pmfMinEntropy p ≠ ∞ :=
    InformationTheory.pmfMinEntropy_ne_top p
  have hmin_le_d : (InformationTheory.pmfMinEntropy p).toReal ≤ renyiEntropy d p :=
    toReal_pmfMinEntropy_le_renyiEntropy hd p
  have hd'_le_min : renyiEntropy d' p ≤
      ((d' : ℝ) / ((d' : ℝ) - 1)) * (InformationTheory.pmfMinEntropy p).toReal := by
    have h := InformationTheory.pmfRenyiEntropy_ofReal_le_mul_pmfMinEntropy hd'1 p
    rw [ENNReal.ofReal_natCast, ← ofReal_renyiEntropy_eq_pmfRenyiEntropy hd' p] at h
    have hto := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmin_ne_top)).mpr h
    have hdiv_nn : 0 ≤ (d' : ℝ) / ((d' : ℝ) - 1) := by
      positivity [sub_pos.mpr hd'1]
    rwa [ENNReal.toReal_ofReal (renyiEntropy_nonneg hd' p), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hdiv_nn] at hto
  have hmin_le_card : (InformationTheory.pmfMinEntropy p).toReal ≤
      Real.log (Fintype.card α : ℝ) :=
    toReal_pmfMinEntropy_le_log_card p
  have hd'_sub : (0 : ℝ) < (d' : ℝ) - 1 := sub_pos.mpr hd'1
  calc
    renyiEntropy d' p - renyiEntropy d p ≤
        ((d' : ℝ) / ((d' : ℝ) - 1)) * (InformationTheory.pmfMinEntropy p).toReal -
          (InformationTheory.pmfMinEntropy p).toReal := by
      linarith
    _ = (InformationTheory.pmfMinEntropy p).toReal / ((d' : ℝ) - 1) := by
      field_simp [hd'_sub.ne']
      ring
    _ ≤ Real.log (Fintype.card α : ℝ) / ((d' : ℝ) - 1) :=
      div_le_div_of_nonneg_right hmin_le_card hd'_sub.le

/-- Entropy order cap for a distribution on at most $k$ symbols: for $|\alpha| \le k$ and integers
$2 \le d' \le d$, $H_{d'}(p) - H_d(p) \le \frac{\log k}{d' - 1}$. -/
theorem renyiEntropy_sub_le_log_div_of_card_le [Fintype α] {k d' d : ℕ}
    (hk : Fintype.card α ≤ k) (hd' : 2 ≤ d') (hdd : d' ≤ d) (p : PMF α) :
    renyiEntropy d' p - renyiEntropy d p ≤ Real.log (k : ℝ) / ((d' : ℝ) - 1) := by
  have hne : Nonempty α := p.support_nonempty.nonempty
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hd'_sub : (0 : ℝ) < (d' : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast hd'
    linarith
  exact (renyiEntropy_sub_le_log_card_div_of_le hd' hdd p).trans <|
    div_le_div_of_nonneg_right (Real.log_le_log hcard_pos (by exact_mod_cast hk)) hd'_sub.le

/-! ### Section 2.4: Elementary inequalities -/

/-- Natural absorption identity $N \binom{N - 1}{d - 1} = d \binom{N}{d}$ for $d \ge 1$ and
$N \ge 1$. -/
theorem mul_choose_pred_eq_mul_choose {N d : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) :
    N * (N - 1).choose (d - 1) = d * N.choose d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  simpa [mul_comm] using Nat.add_one_mul_choose_eq m k

/-- Real absorption identity $\binom{N - 1}{d - 1} = \frac{d}{N} \binom{N}{d}$ for $d \ge 1$ and
$N \ge 1$. -/
theorem choose_pred_eq_div_mul_choose {N d : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) :
    ((N - 1).choose (d - 1) : ℝ) = ((d : ℝ) / (N : ℝ)) * (N.choose d : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnat : (N : ℝ) * ((N - 1).choose (d - 1) : ℝ) = (d : ℝ) * (N.choose d : ℝ) := by
    exact_mod_cast mul_choose_pred_eq_mul_choose hd hN
  rw [div_mul_eq_mul_div, eq_div_iff hN0, mul_comm]
  exact hnat

/-- High-count binomial ratio bound: for $1 \le d$ and $N \ge 2 d$,
$\binom{N - 1}{d - 1} \le \frac{1}{2} \binom{N}{d}$. -/
theorem choose_pred_le_half_choose {N d : ℕ} (hd : 1 ≤ d) (hN : 2 * d ≤ N) :
    ((N - 1).choose (d - 1) : ℝ) ≤ (N.choose d : ℝ) / 2 := by
  rw [choose_pred_eq_div_mul_choose hd (by omega)]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv : (d : ℝ) / (N : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hN_pos (by norm_num)]
    have : (2 : ℝ) * (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  calc
    ((d : ℝ) / (N : ℝ)) * (N.choose d : ℝ) ≤ (1 / 2) * (N.choose d : ℝ) :=
      mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg _)
    _ = (N.choose d : ℝ) / 2 := by ring

/-- Pascal difference identity $\binom{N}{d} - \binom{N - 1}{d - 1} = \binom{N - 1}{d}$ for
$d \ge 1$ and $N \ge 1$. -/
theorem choose_sub_choose_pred {N d : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) :
    N.choose d - (N - 1).choose (d - 1) = (N - 1).choose d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  simp [Nat.choose_succ_succ]

/-- Lower bound $\binom{N}{d} \ge (N / d)^d$ for integers $1 \le d \le N$. -/
theorem div_pow_le_choose {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) :
    ((N : ℝ) / (d : ℝ)) ^ d ≤ (N.choose d : ℝ) := by
  induction d generalizing N with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · simp
    · have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
      have hkN : k + 1 ≤ N - 1 := by omega
      have hN1 : 1 ≤ N := by omega
      have hrec := ih hk1 hkN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk1_pos : (0 : ℝ) < ((k + 1 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hratio :
          (N : ℝ) / ((k + 1 + 1 : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hk1_pos hk_pos, Nat.cast_sub hN1]
        have hdN_r : ((k + 1 + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hdN
        push_cast at hdN_r ⊢
        nlinarith
      have hpow : ((N : ℝ) / ((k + 1 + 1 : ℕ) : ℝ)) ^ (k + 1) ≤
          ((N - 1).choose (k + 1) : ℝ) :=
        (pow_le_pow_left₀ (by positivity) hratio (k + 1)).trans hrec
      have hmul := mul_le_mul_of_nonneg_left hpow
        (div_nonneg hN_pos.le hk1_pos.le)
      rw [← pow_succ'] at hmul
      refine hmul.trans_eq ?_
      have hrel := choose_pred_eq_div_mul_choose (N := N) (d := k + 1 + 1) (by omega) hN1
      simp only [Nat.add_sub_cancel] at hrel
      rw [hrel]
      field_simp [hN_pos.ne', hk1_pos.ne']

/-- Upper bound $\binom{N - 1}{d - 1} \le N^{d - 1} / (d - 1)!$ for all natural numbers $N$ and
$d$. -/
theorem choose_pred_le_pow_div_factorial (N d : ℕ) :
    ((N - 1).choose (d - 1) : ℝ) ≤ (N : ℝ) ^ (d - 1) / ((d - 1).factorial : ℝ) := by
  have hfac_pos : (0 : ℝ) < ((d - 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (d - 1))
  rw [le_div_iff₀ hfac_pos]
  have hnat : (N - 1).choose (d - 1) * (d - 1).factorial ≤ N ^ (d - 1) := by
    calc
      (N - 1).choose (d - 1) * (d - 1).factorial =
          (d - 1).factorial * (N - 1).choose (d - 1) := mul_comm _ _
      _ = (N - 1).descFactorial (d - 1) :=
        (Nat.descFactorial_eq_factorial_mul_choose (N - 1) (d - 1)).symm
      _ ≤ (N - 1) ^ (d - 1) := Nat.descFactorial_le_pow (N - 1) (d - 1)
      _ ≤ N ^ (d - 1) := Nat.pow_le_pow_left (Nat.sub_le N 1) (d - 1)
  exact_mod_cast hnat

/-- Elementary lower bound $d! \ge (d / e)^d$ for every natural number $d$. -/
theorem div_exp_pow_le_factorial (d : ℕ) :
    ((d : ℝ) / Real.exp 1) ^ d ≤ (d.factorial : ℝ) := by
  have hexp_pos : 0 < (Real.exp 1) ^ d := pow_pos (Real.exp_pos 1) d
  have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  rw [div_pow, div_le_iff₀ hexp_pos, ← div_le_iff₀' hfac_pos, ← Real.exp_nat_mul, mul_one]
  exact (Finset.single_le_sum (fun _ _ ↦ by positivity)
    (Finset.mem_range.mpr (Nat.lt_succ_self d))).trans
    (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg d) (d + 1))

end Papers.arxiv_2610_28581

end
