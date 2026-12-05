module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farzan Farnia, Mohammad Jalali, Azim
   Ospanov, "Exposing Diversity Bias in Deep Generative Models: Statistical Origins and
   Correction of Diversity Error", arXiv:2602.14682 (v1), https://arxiv.org/abs/2602.14682v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.Entropy
import PaperLib.InformationTheory.Entropy.Shannon
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Audenaert Continuity Bound for von Neumann Entropy and Vendi Stability Constants

This module formalizes the binary entropy function, the classical sharp total-variation continuity
bound for Shannon entropy, Weyl's eigenvalue monotonicity for positive semidefinite differences,
Audenaert's sharp continuity bound for von Neumann entropy (`audenaert2007sharp`, J. Phys. A 40,
8127–8136), and the stability constant $c_m$ governing the bounded-differences sensitivity of the
log-Vendi score in Appendix A.2 of Farnia, Jalali, and Ospanov (`arXiv:2602.14682v1`).

In particular, we prove the valid upper bound $c_m \le 2\log(em)/m$ for all $m \ge 2$ and exhibit
an explicit counterexample at $m = 2$ refuting the stronger inequality $c_m \le \log(em)/m$ stated
in the paper's Appendix A.2 (`c_2 = \tfrac{1}{2}\log 12 > \tfrac{1}{2}\log(2e)`). All results are
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open scoped BigOperators Matrix NNReal

namespace Papers.arxiv_2602_14682

/-! ### Binary entropy -/

/-- The binary Shannon entropy $h(t) = -t \log t - (1 - t) \log (1 - t)$ in natural logarithms,
extended to $\mathbb{R}$ via `Real.negMulLog` with $0 \log 0 = 0$. -/
def binaryEntropy (t : ℝ) : ℝ :=
  Real.negMulLog t + Real.negMulLog (1 - t)

/-- Definitional unfolding of `binaryEntropy`. -/
theorem binaryEntropy_def :
    binaryEntropy = fun t ↦ Real.negMulLog t + Real.negMulLog (1 - t) := by
  funext t
  rw [binaryEntropy]

/-- Pointwise evaluation of `binaryEntropy`. -/
@[simp]
theorem binaryEntropy_apply (t : ℝ) :
    binaryEntropy t = Real.negMulLog t + Real.negMulLog (1 - t) := by
  rw [binaryEntropy]

/-- Compatibility between `binaryEntropy` and Mathlib's `Real.binEntropy`. -/
theorem binaryEntropy_eq_binEntropy (t : ℝ) : binaryEntropy t = Real.binEntropy t := by
  rw [binaryEntropy_apply, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

/-- `binaryEntropy 0 = 0`. -/
theorem binaryEntropy_zero : binaryEntropy 0 = 0 := by
  simp

/-- `binaryEntropy 1 = 0`. -/
theorem binaryEntropy_one : binaryEntropy 1 = 0 := by
  simp

/-- Symmetry $h(1 - t) = h(t)$ of binary entropy. -/
theorem binaryEntropy_symm (t : ℝ) : binaryEntropy (1 - t) = binaryEntropy t := by
  rw [binaryEntropy_eq_binEntropy, binaryEntropy_eq_binEntropy]
  exact Real.binEntropy_one_sub t

/-- Nonnegativity of `binaryEntropy` on $[0, 1]$. -/
theorem binaryEntropy_nonneg {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ binaryEntropy t := by
  rw [binaryEntropy_eq_binEntropy]
  exact Real.binEntropy_nonneg ht.1 ht.2

/-- Monotonicity of `binaryEntropy` on $[0, 1/2]$. -/
theorem monotoneOn_binaryEntropy_Icc_zero_half :
    MonotoneOn binaryEntropy (Set.Icc (0 : ℝ) (1 / 2)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
  · rw [show binaryEntropy = Real.binEntropy from funext binaryEntropy_eq_binEntropy]
    exact Real.binEntropy_continuous.continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    have hx₀ : x ≠ 0 := hx.1.ne'
    have hx₁ : 1 - x ≠ 0 := by linarith [hx.2]
    have hd : DifferentiableAt ℝ binaryEntropy x := by
      rw [binaryEntropy_def]
      exact (Real.differentiableAt_negMulLog hx₀).add
        ((Real.differentiableAt_negMulLog hx₁).comp x (differentiableAt_id.const_sub 1))
    exact hd.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hx₀ : x ≠ 0 := hx.1.ne'
    have hx₁ : x ≠ 1 := by linarith [hx.2]
    rw [show deriv binaryEntropy x = deriv Real.binEntropy x by
      congr 1; ext y; exact binaryEntropy_eq_binEntropy y, Real.deriv_binEntropy]
    have hlog : Real.log x ≤ Real.log (1 - x) :=
      Real.log_le_log hx.1 (by linarith [hx.2])
    linarith

/-- Standard upper bound $h(t) \le t \log(e / t)$ for $0 < t \le 1/2$. -/
theorem binaryEntropy_le_mul_log_e_div {t : ℝ} (ht₀ : 0 < t) (ht₁ : t ≤ 1 / 2) :
    binaryEntropy t ≤ t * Real.log (Real.exp 1 / t) := by
  have h1t : 0 < 1 - t := by linarith
  have hinv_pos : 0 < (1 - t)⁻¹ := inv_pos.mpr h1t
  have hlog_inv : -Real.log (1 - t) ≤ (1 - t)⁻¹ - 1 := by
    rw [← Real.log_inv]
    exact Real.log_le_sub_one_of_pos hinv_pos
  have hterm : Real.negMulLog (1 - t) ≤ t := by
    simp only [Real.negMulLog_def]
    calc
      -(1 - t) * Real.log (1 - t) = (1 - t) * (-Real.log (1 - t)) := by ring
      _ ≤ (1 - t) * ((1 - t)⁻¹ - 1) := mul_le_mul_of_nonneg_left hlog_inv h1t.le
      _ = (1 - t) * (1 - t)⁻¹ - (1 - t) := by ring
      _ = 1 - (1 - t) := by rw [mul_inv_cancel₀ h1t.ne']
      _ = t := by ring
  have hrhs : t * Real.log (Real.exp 1 / t) = Real.negMulLog t + t := by
    rw [Real.log_div (Real.exp_ne_zero 1) ht₀.ne', Real.log_exp]
    simp only [Real.negMulLog_def]
    ring
  rw [binaryEntropy_apply, hrhs]
  linarith

/-! ### Classical sharp continuity bound for Shannon entropy -/

private noncomputable def toPMF {α : Type*} [Fintype α] (w : α → ℝ)
    (hw₀ : ∀ a, 0 ≤ w a) (hw₁ : ∑ a, w a = 1) : PMF α :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (w a)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hw₀ a), hw₁, ENNReal.ofReal_one]

private lemma pmfShannonEntropyReal_toPMF {α : Type*} [Fintype α] (w : α → ℝ)
    (hw₀ : ∀ a, 0 ≤ w a) (hw₁ : ∑ a, w a = 1) :
    InformationTheory.pmfShannonEntropyReal (toPMF w hw₀ hw₁) =
      ∑ a, Real.negMulLog (w a) := by
  rw [InformationTheory.pmfShannonEntropyReal_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [toPMF, ENNReal.toReal_ofReal (hw₀ a)]

private lemma sum_negMulLog_le_log_sub_one {d : ℕ} (hd : 2 ≤ d) {u : Fin d → ℝ}
    (hu₀ : ∀ i, 0 ≤ u i) (hu₁ : ∑ i, u i = 1) {i₀ : Fin d} (hui₀ : u i₀ = 0) :
    ∑ i, Real.negMulLog (u i) ≤ Real.log ((d : ℝ) - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  let u' : Fin m → ℝ := fun j ↦ u (i₀.succAbove j)
  have hu'₀ : ∀ j, 0 ≤ u' j := fun j ↦ hu₀ (i₀.succAbove j)
  have hu'₁ : ∑ j, u' j = 1 := by
    have hsplit := Fin.sum_univ_succAbove u i₀
    rw [hu₁, hui₀, zero_add] at hsplit
    exact hsplit.symm
  have hent : ∑ i, Real.negMulLog (u i) = ∑ j, Real.negMulLog (u' j) := by
    have hsplit := Fin.sum_univ_succAbove (fun i ↦ Real.negMulLog (u i)) i₀
    rw [hui₀, Real.negMulLog_zero, zero_add] at hsplit
    exact hsplit
  rw [hent, ← pmfShannonEntropyReal_toPMF u' hu'₀ hu'₁]
  have hcard := InformationTheory.pmfShannonEntropyReal_le_log_card (toPMF u' hu'₀ hu'₁)
  simpa [Nat.cast_add, Nat.cast_one] using hcard

private lemma shannon_entropy_sub_le_tv {d : ℕ} (hd : 2 ≤ d) {p q : Fin d → ℝ}
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1)
    (hq₀ : ∀ i, 0 ≤ q i) (hq₁ : ∑ i, q i = 1)
    (ht_lt : (1 / 2 : ℝ) * ∑ i, |p i - q i| < 1) :
    ∑ i, Real.negMulLog (p i) - ∑ i, Real.negMulLog (q i) ≤
      ((1 / 2 : ℝ) * ∑ i, |p i - q i|) * Real.log ((d : ℝ) - 1) +
        binaryEntropy ((1 / 2 : ℝ) * ∑ i, |p i - q i|) := by
  set t : ℝ := (1 / 2 : ℝ) * ∑ i, |p i - q i|
  have ht_nonneg : 0 ≤ t := by dsimp [t]; positivity
  rcases eq_or_lt_of_le ht_nonneg with ht0 | ht_pos
  · have hsum_abs : ∑ i, |p i - q i| = 0 := by dsimp [t] at ht0; linarith
    have hpq : p = q := by
      ext i
      have hi : |p i - q i| = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ abs_nonneg _)).mp hsum_abs i
          (Finset.mem_univ i)
      exact sub_eq_zero.mp (abs_eq_zero.mp hi)
    subst hpq
    simp [← ht0]
  · have hsum_diff : ∑ i, (p i - q i) = 0 := by simp [Finset.sum_sub_distrib, hp₁, hq₁]
    have hsum_pos_neg_sub : ∑ i, (max (p i - q i) 0 - max (q i - p i) 0) = 0 := by
      have hpt : ∀ i, max (p i - q i) 0 - max (q i - p i) 0 = p i - q i := fun i ↦ by
        rcases le_total (p i) (q i) with hle | hge
        · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle)]; ring
        · rw [max_eq_left (sub_nonneg.mpr hge), max_eq_right (sub_nonpos.mpr hge)]; ring
      simp_rw [hpt]; exact hsum_diff
    have hsum_pos_neg_add : ∑ i, (max (p i - q i) 0 + max (q i - p i) 0) = 2 * t := by
      have hpt : ∀ i, max (p i - q i) 0 + max (q i - p i) 0 = |p i - q i| := fun i ↦ by
        rcases le_total (p i) (q i) with hle | hge
        · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle),
            abs_of_nonpos (sub_nonpos.mpr hle)]; ring
        · rw [max_eq_left (sub_nonneg.mpr hge), max_eq_right (sub_nonpos.mpr hge),
            abs_of_nonneg (sub_nonneg.mpr hge)]; ring
      simp_rw [hpt]; dsimp [t]; ring
    have hsum_max_pq : ∑ i, max (p i - q i) 0 = t := by
      have hs1 := hsum_pos_neg_sub; have hs2 := hsum_pos_neg_add
      rw [Finset.sum_sub_distrib] at hs1; rw [Finset.sum_add_distrib] at hs2; linarith
    have hsum_max_qp : ∑ i, max (q i - p i) 0 = t := by
      have hs1 := hsum_pos_neg_sub; have hs2 := hsum_pos_neg_add
      rw [Finset.sum_sub_distrib] at hs1; rw [Finset.sum_add_distrib] at hs2; linarith
    let u : Fin d → ℝ := fun i ↦ max (p i - q i) 0 / t
    let v : Fin d → ℝ := fun i ↦ max (q i - p i) 0 / t
    have hu₀ : ∀ i, 0 ≤ u i := fun i ↦ div_nonneg (le_max_right _ _) ht_pos.le
    have hv₀ : ∀ i, 0 ≤ v i := fun i ↦ div_nonneg (le_max_right _ _) ht_pos.le
    have hu₁ : ∑ i, u i = 1 := by
      dsimp [u]; rw [← Finset.sum_div, hsum_max_pq, div_self ht_pos.ne']
    have hv₁ : ∑ i, v i = 1 := by
      dsimp [v]; rw [← Finset.sum_div, hsum_max_qp, div_self ht_pos.ne']
    have hex_v : ∃ i₀ : Fin d, v i₀ ≠ 0 := by
      by_contra hall; push Not at hall
      have hzero : ∑ i, v i = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
      linarith
    obtain ⟨i₀, hvi₀⟩ := hex_v
    have hui₀ : u i₀ = 0 := by
      have hv_pos : 0 < v i₀ := lt_of_le_of_ne (hv₀ i₀) (Ne.symm hvi₀)
      have hqp_pos : 0 < max (q i₀ - p i₀) 0 := (div_pos_iff_of_pos_right ht_pos).mp hv_pos
      have hqp : 0 < q i₀ - p i₀ := by
        by_contra hle; push Not at hle; rw [max_eq_right hle] at hqp_pos; exact lt_irrefl 0 hqp_pos
      dsimp [u]; rw [max_eq_right (by linarith), zero_div]
    have hu_ent : ∑ i, Real.negMulLog (u i) ≤ Real.log ((d : ℝ) - 1) :=
      sum_negMulLog_le_log_sub_one hd hu₀ hu₁ hui₀
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt
    let r : Fin d → ℝ := fun i ↦ (q i - t * v i) / (1 - t)
    have hr_num_nonneg : ∀ i, 0 ≤ q i - t * v i := fun i ↦ by
      have htv : t * v i = max (q i - p i) 0 := by dsimp [v]; exact mul_div_cancel₀ _ ht_pos.ne'
      rw [htv]
      rcases le_total (q i) (p i) with hle | hge
      · rw [max_eq_right (sub_nonpos.mpr hle)]; linarith [hq₀ i]
      · rw [max_eq_left (sub_nonneg.mpr hge)]; linarith [hp₀ i]
    have hr₀ : ∀ i, 0 ≤ r i := fun i ↦ div_nonneg (hr_num_nonneg i) h1t_pos.le
    have hr₁ : ∑ i, r i = 1 := by
      dsimp [r]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hq₁, hv₁, mul_one,
        div_self h1t_pos.ne']
    have hmix_q : ∀ i, (1 - t) * r i + t * v i = q i := fun i ↦ by
      dsimp [r]; rw [mul_div_cancel₀ _ h1t_pos.ne']; ring
    have hmix_p : ∀ i, (1 - t) * r i + t * u i = p i := fun i ↦ by
      have h1 : (1 - t) * r i = q i - max (q i - p i) 0 := by
        dsimp [r, v]; rw [mul_div_cancel₀ _ h1t_pos.ne', mul_div_cancel₀ _ ht_pos.ne']
      have h2 : t * u i = max (p i - q i) 0 := by dsimp [u]; exact mul_div_cancel₀ _ ht_pos.ne'
      rw [h1, h2]
      rcases le_total (p i) (q i) with hle | hge
      · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle)]; ring
      · rw [max_eq_left (sub_nonneg.mpr hge), max_eq_right (sub_nonpos.mpr hge)]; ring
    let a : ℝ≥0 := Real.toNNReal (1 - t)
    let b : ℝ≥0 := Real.toNNReal t
    have ha_coe : (a : ℝ) = 1 - t := Real.coe_toNNReal (1 - t) h1t_pos.le
    have hb_coe : (b : ℝ) = t := Real.coe_toNNReal t ht_pos.le
    have hab : a + b = 1 := by ext; simp [ha_coe, hb_coe]
    let P_pmf := toPMF p hp₀ hp₁
    let Q_pmf := toPMF q hq₀ hq₁
    let R_pmf := toPMF r hr₀ hr₁
    let U_pmf := toPMF u hu₀ hu₁
    let V_pmf := toPMF v hv₀ hv₁
    have hQ_eq : R_pmf.mix hab V_pmf = Q_pmf := by
      ext i
      rw [PMF.mix_apply]
      simp only [R_pmf, V_pmf, Q_pmf, toPMF, PMF.ofFintype_apply]
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal, ha_coe, hb_coe,
        ← ENNReal.ofReal_mul h1t_pos.le, ← ENNReal.ofReal_mul ht_pos.le,
        ← ENNReal.ofReal_add (mul_nonneg h1t_pos.le (hr₀ i)) (mul_nonneg ht_pos.le (hv₀ i)),
        hmix_q i]
    have hP_eq : R_pmf.mix hab U_pmf = P_pmf := by
      ext i
      rw [PMF.mix_apply]
      simp only [R_pmf, U_pmf, P_pmf, toPMF, PMF.ofFintype_apply]
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal, ha_coe, hb_coe,
        ← ENNReal.ofReal_mul h1t_pos.le, ← ENNReal.ofReal_mul ht_pos.le,
        ← ENNReal.ofReal_add (mul_nonneg h1t_pos.le (hr₀ i)) (mul_nonneg ht_pos.le (hu₀ i)),
        hmix_p i]
    have hconc := InformationTheory.add_mul_pmfShannonEntropyReal_le_mix hab R_pmf V_pmf
    rw [hQ_eq] at hconc
    have hmix_up := InformationTheory.pmfShannonEntropyReal_mix_le_add_binEntropy hab R_pmf U_pmf
    rw [hP_eq] at hmix_up
    have hV_nn : 0 ≤ InformationTheory.pmfShannonEntropyReal V_pmf :=
      InformationTheory.pmfShannonEntropyReal_nonneg V_pmf
    have hR_le_Q : (1 - t) * InformationTheory.pmfShannonEntropyReal R_pmf ≤
        InformationTheory.pmfShannonEntropyReal Q_pmf := by
      rw [ha_coe, hb_coe] at hconc
      have hb_nn : 0 ≤ t * InformationTheory.pmfShannonEntropyReal V_pmf :=
        mul_nonneg ht_pos.le hV_nn
      linarith
    dsimp [P_pmf, Q_pmf, R_pmf, U_pmf] at hR_le_Q hmix_up
    rw [pmfShannonEntropyReal_toPMF r hr₀ hr₁] at hR_le_Q hmix_up
    rw [pmfShannonEntropyReal_toPMF q hq₀ hq₁] at hR_le_Q
    rw [pmfShannonEntropyReal_toPMF p hp₀ hp₁, pmfShannonEntropyReal_toPMF u hu₀ hu₁,
      ha_coe, hb_coe, Real.binEntropy_one_sub, ← binaryEntropy_eq_binEntropy] at hmix_up
    have htu : t * ∑ i, Real.negMulLog (u i) ≤ t * Real.log ((d : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left hu_ent ht_pos.le
    linarith

private lemma monotoneOn_audenaert_rhs {d : ℕ} (hd : 2 ≤ d) :
    MonotoneOn (fun x ↦ x * Real.log ((d : ℝ) - 1) + binaryEntropy x)
      (Set.Icc (0 : ℝ) (1 - 1 / (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have h1d_pos : 0 < 1 / (d : ℝ) := one_div_pos.mpr hd_pos
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 - 1 / (d : ℝ))) ?_ ?_ ?_
  · simp_rw [binaryEntropy_eq_binEntropy]
    exact (continuous_id.mul continuous_const).continuousOn.add
      Real.binEntropy_continuous.continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    have hx₀ : x ≠ 0 := hx.1.ne'
    have hx₁ : 1 - x ≠ 0 := by linarith [hx.2, h1d_pos]
    have hd_bin : DifferentiableAt ℝ binaryEntropy x := by
      rw [binaryEntropy_def]
      exact (Real.differentiableAt_negMulLog hx₀).add
        ((Real.differentiableAt_negMulLog hx₁).comp x (differentiableAt_id.const_sub 1))
    exact ((differentiableAt_id.mul_const (Real.log ((d : ℝ) - 1))).add
      hd_bin).differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hx₀ : x ≠ 0 := hx.1.ne'
    have h1x_pos : 0 < 1 - x := by linarith [hx.2, h1d_pos]
    have hderiv_lin :
        deriv (fun y : ℝ ↦ y * Real.log ((d : ℝ) - 1)) x = Real.log ((d : ℝ) - 1) := by
      simp
    have hderiv_bin : deriv binaryEntropy x = Real.log (1 - x) - Real.log x := by
      rw [show deriv binaryEntropy x = deriv Real.binEntropy x by
        congr 1; ext y; exact binaryEntropy_eq_binEntropy y, Real.deriv_binEntropy]
    have hderiv_tot :
        deriv (fun y ↦ y * Real.log ((d : ℝ) - 1) + binaryEntropy y) x =
          Real.log ((d : ℝ) - 1) + (Real.log (1 - x) - Real.log x) := by
      have hd1 : DifferentiableAt ℝ (fun y : ℝ ↦ y * Real.log ((d : ℝ) - 1)) x :=
        differentiableAt_id.mul_const _
      have hd2 : DifferentiableAt ℝ binaryEntropy x := by
        rw [binaryEntropy_def]
        exact (Real.differentiableAt_negMulLog hx₀).add
          ((Real.differentiableAt_negMulLog h1x_pos.ne').comp x (differentiableAt_id.const_sub 1))
      rw [deriv_fun_add hd1 hd2, hderiv_lin, hderiv_bin]
    rw [hderiv_tot]
    have h1d_le : 1 / (d : ℝ) ≤ 1 - x := by linarith [hx.2]
    have hx_le_prod : x ≤ ((d : ℝ) - 1) * (1 - x) := by
      calc
        x ≤ 1 - 1 / (d : ℝ) := hx.2.le
        _ = ((d : ℝ) - 1) * (1 / (d : ℝ)) := by
          field_simp [hd_pos.ne']
        _ ≤ ((d : ℝ) - 1) * (1 - x) :=
          mul_le_mul_of_nonneg_left h1d_le hd1_pos.le
    have hlog_le : Real.log x ≤ Real.log (((d : ℝ) - 1) * (1 - x)) :=
      Real.log_le_log hx.1 hx_le_prod
    rw [Real.log_mul hd1_pos.ne' h1x_pos.ne'] at hlog_le
    linarith

/-- **Classical sharp continuity bound for Shannon entropy**: if $p, q$ are probability vectors on
`Fin d` ($d \ge 2$) with total variation distance $\frac{1}{2}\sum_i |p_i - q_i| \le T \le 1 - 1/d$,
then $|H(p) - H(q)| \le T \log(d - 1) + h(T)$. -/
theorem shannon_entropy_abs_sub_le {d : ℕ} (hd : 2 ≤ d) {p q : Fin d → ℝ}
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1)
    (hq₀ : ∀ i, 0 ≤ q i) (hq₁ : ∑ i, q i = 1)
    {T : ℝ} (hTV : (1 / 2 : ℝ) * ∑ i, |p i - q i| ≤ T) (hT : T ≤ 1 - 1 / (d : ℝ)) :
    |∑ i, Real.negMulLog (p i) - ∑ i, Real.negMulLog (q i)| ≤
      T * Real.log ((d : ℝ) - 1) + binaryEntropy T := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have htop_lt : 1 - 1 / (d : ℝ) < 1 := by
    have : 0 < 1 / (d : ℝ) := one_div_pos.mpr hd_pos
    linarith
  set t : ℝ := (1 / 2 : ℝ) * ∑ i, |p i - q i|
  have ht_nonneg : 0 ≤ t := by
    dsimp [t]
    positivity
  have ht_lt : t < 1 := lt_of_le_of_lt (hTV.trans hT) htop_lt
  have h1 := shannon_entropy_sub_le_tv hd hp₀ hp₁ hq₀ hq₁ ht_lt
  have hqp_tv : (1 / 2 : ℝ) * ∑ i, |q i - p i| = t := by
    simp only [t, abs_sub_comm]
  have ht_qp_lt : (1 / 2 : ℝ) * ∑ i, |q i - p i| < 1 := by
    rwa [hqp_tv]
  have h2 := shannon_entropy_sub_le_tv hd hq₀ hq₁ hp₀ hp₁ ht_qp_lt
  rw [hqp_tv] at h2
  have hmono := monotoneOn_audenaert_rhs hd ⟨ht_nonneg, hTV.trans hT⟩
    ⟨ht_nonneg.trans hTV, hT⟩ hTV
  rw [abs_sub_le_iff]
  exact ⟨h1.trans hmono, h2.trans hmono⟩

/-! ### Weyl monotonicity and Audenaert's sharp quantum continuity bound -/

/-- The Schatten $1$-norm (trace norm) $\|A\|_1 = \sum_i |\lambda_i(A)|$ of a real Hermitian matrix,
computed from its nonincreasing eigenvalue list `Matrix.IsHermitian.eigenvalues₀`. -/
def hermitianTraceNorm {N : Type*} [Fintype N] [DecidableEq N]
    {A : Matrix N N ℝ} (hA : A.IsHermitian) : ℝ :=
  ∑ i, |hA.eigenvalues₀ i|

/-- Definitional unfolding of `hermitianTraceNorm`. -/
theorem hermitianTraceNorm_def {N : Type*} [Fintype N] [DecidableEq N]
    {A : Matrix N N ℝ} (hA : A.IsHermitian) :
    hermitianTraceNorm hA = ∑ i, |hA.eigenvalues₀ i| := by
  rw [hermitianTraceNorm]

/-- Pointwise evaluation of `hermitianTraceNorm`. -/
@[simp]
theorem hermitianTraceNorm_apply {N : Type*} [Fintype N] [DecidableEq N]
    {A : Matrix N N ℝ} (hA : A.IsHermitian) :
    hermitianTraceNorm hA = ∑ i, |hA.eigenvalues₀ i| := by
  rw [hermitianTraceNorm]

private lemma eigenvalues₀_neg_nonpos_of_posSemidef {N : Type*} [Fintype N] [DecidableEq N]
    {C : Matrix N N ℝ} (hC : C.PosSemidef) (j : Fin (Fintype.card N)) :
    hC.1.neg.eigenvalues₀ j ≤ 0 := by
  have hcard : 0 < Fintype.card N := Nat.zero_lt_of_lt j.2
  let iLast : Fin (Fintype.card N) := ⟨Fintype.card N - 1, Nat.sub_lt hcard Nat.one_pos⟩
  have hk : (j : ℕ) + Fintype.card N ≤ (iLast : ℕ) + (j : ℕ) + 1 := by
    dsimp [iLast]
    omega
  have hweyl := hC.1.le_eigenvalues₀_add hC.1.neg hk
  have hzero : (hC.1.add hC.1.neg).eigenvalues₀ j = 0 := by
    have hsum : C + -C = 0 := add_neg_cancel C
    have h0_psd : (C + -C).PosSemidef := by
      rw [hsum]
      exact Matrix.PosSemidef.zero
    have h0_rk : (C + -C).rank ≤ 0 := by
      rw [hsum]
      simp
    exact h0_psd.eigenvalues₀_eq_zero_of_rank_le h0_rk j (Nat.zero_le _)
  have hi_nn : 0 ≤ hC.1.eigenvalues₀ iLast := hC.eigenvalues₀_nonneg iLast
  linarith

/-- **Weyl eigenvalue monotonicity**: if $B - A$ is positive semidefinite for real Hermitian
matrices $A, B$, then $\lambda_i^\downarrow(A) \le \lambda_i^\downarrow(B)$ for every index $i$. -/
theorem IsHermitian.eigenvalues₀_le_of_posSemidef_sub {N : Type*} [Fintype N] [DecidableEq N]
    {A B : Matrix N N ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hBA : (B - A).PosSemidef) (i : Fin (Fintype.card N)) :
    hA.eigenvalues₀ i ≤ hB.eigenvalues₀ i := by
  have hcard : 0 < Fintype.card N := Nat.zero_lt_of_lt i.2
  let i0 : Fin (Fintype.card N) := ⟨0, hcard⟩
  have hk : (i : ℕ) + (i0 : ℕ) ≤ (i : ℕ) := by
    dsimp [i0]
    omega
  have hweyl := hB.eigenvalues₀_add_le hBA.1.neg hk
  have hA_eq : (hB.add hBA.1.neg).eigenvalues₀ i = hA.eigenvalues₀ i := by
    have hmat : B + -(B - A) = A := by abel
    simp only [hmat]
  have hneg_le : hBA.1.neg.eigenvalues₀ i0 ≤ 0 :=
    eigenvalues₀_neg_nonpos_of_posSemidef hBA i0
  linarith

private lemma cfc_posSemidef_of_nonneg {N : Type*} [Fintype N] [DecidableEq N]
    {A : Matrix N N ℝ} (hA : A.IsHermitian) {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (cfc f A).PosSemidef := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  let U : Matrix N N ℝ := hA.eigenvectorUnitary
  let D : Matrix N N ℝ := Matrix.diagonal (fun i ↦ f (hA.eigenvalues i))
  have hD : D.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ hf (hA.eigenvalues i)
  have hconj : U * D * star U = U * D * Uᴴ := by
    rw [Matrix.star_eq_conjTranspose]
  change (U * D * star U).PosSemidef
  rw [hconj]
  simpa using hD.mul_mul_conjTranspose_same U

private lemma sum_eigenvalues₀_eq_trace {N : Type*} [Fintype N] [DecidableEq N]
    {A : Matrix N N ℝ} (hA : A.IsHermitian) :
    ∑ i : Fin (Fintype.card N), hA.eigenvalues₀ i = A.trace := by
  let e : Fin (Fintype.card N) ≃ N := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card N))
  have hsum : ∑ i : Fin (Fintype.card N), hA.eigenvalues₀ i = ∑ k : N, hA.eigenvalues k := by
    refine Fintype.sum_equiv e (fun i ↦ hA.eigenvalues₀ i) (fun k ↦ hA.eigenvalues k) fun i ↦ ?_
    exact (hA.eigenvalues_apply_equivOfCardEq i).symm
  rw [hsum, hA.trace_eq_sum_eigenvalues]
  simp

private lemma sum_abs_eigenvalues_eq_traceNorm {N : Type*} [Fintype N] [DecidableEq N]
    {A : Matrix N N ℝ} (hA : A.IsHermitian) :
    ∑ k : N, |hA.eigenvalues k| = hermitianTraceNorm hA := by
  let e : Fin (Fintype.card N) ≃ N := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card N))
  rw [hermitianTraceNorm_apply]
  symm
  refine Fintype.sum_equiv e (fun i ↦ |hA.eigenvalues₀ i|) (fun k ↦ |hA.eigenvalues k|) fun i ↦ ?_
  rw [hA.eigenvalues_apply_equivOfCardEq i]

private lemma vonNeumannEntropy_eq_sum_eigenvalues₀ {N : Type*} [Fintype N] [DecidableEq N]
    {ρ : Matrix N N ℝ} (hρ : ρ.IsHermitian) :
    ρ.vonNeumannEntropy = ∑ i : Fin (Fintype.card N), Real.negMulLog (hρ.eigenvalues₀ i) := by
  rw [hρ.vonNeumannEntropy_eq_sum_negMulLog]
  let e : Fin (Fintype.card N) ≃ N := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card N))
  symm
  refine Fintype.sum_equiv e (fun i ↦ Real.negMulLog (hρ.eigenvalues₀ i))
    (fun k ↦ Real.negMulLog (hρ.eigenvalues k)) fun i ↦ ?_
  rw [hρ.eigenvalues_apply_equivOfCardEq i]

/-- **Audenaert's sharp continuity bound for von Neumann entropy** (`audenaert2007sharp`,
J. Phys. A 40, 8127–8136): for real density matrices $\rho, \sigma$ with
$\mathrm{rank}(\rho) + \mathrm{rank}(\sigma) \le d$ ($d \ge 2$) and trace distance
$\frac{1}{2}\|\rho - \sigma\|_1 \le T \le 1 - 1/d$,
$$|S(\rho) - S(\sigma)| \le T \log(d - 1) + h(T).$$ -/
theorem audenaert_vonNeumannEntropy_continuity {N d : ℕ} (hd : 2 ≤ d)
    {ρ σ : Matrix (Fin N) (Fin N) ℝ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hρ_tr : ρ.trace = 1) (hσ_tr : σ.trace = 1)
    (hrank : ρ.rank + σ.rank ≤ d)
    {T : ℝ} (hT_norm : (1 / 2 : ℝ) * hermitianTraceNorm (hρ.1.sub hσ.1) ≤ T)
    (hT : T ≤ 1 - 1 / (d : ℝ)) :
    |ρ.vonNeumannEntropy - σ.vonNeumannEntropy| ≤
      T * Real.log ((d : ℝ) - 1) + binaryEntropy T := by
  set Δ : Matrix (Fin N) (Fin N) ℝ := ρ - σ
  have hΔ : Δ.IsHermitian := hρ.1.sub hσ.1
  let Δpos : Matrix (Fin N) (Fin N) ℝ := cfc (fun x : ℝ ↦ max x 0) Δ
  let Δneg : Matrix (Fin N) (Fin N) ℝ := cfc (fun x : ℝ ↦ max (-x) 0) Δ
  have hΔpos : Δpos.PosSemidef := cfc_posSemidef_of_nonneg hΔ fun x ↦ le_max_right x 0
  have hΔneg : Δneg.PosSemidef := cfc_posSemidef_of_nonneg hΔ fun x ↦ le_max_right (-x) 0
  have hΔ_sub : Δpos - Δneg = Δ := by
    dsimp [Δpos, Δneg]
    rw [← cfc_sub (fun x : ℝ ↦ max x 0) (fun x : ℝ ↦ max (-x) 0) Δ]
    have hfn : (fun x : ℝ ↦ max x 0 - max (-x) 0) = fun x : ℝ ↦ x := by
      ext x
      rcases le_total x 0 with hle | hge
      · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]; ring
      · rw [max_eq_left hge, max_eq_right (neg_nonpos.mpr hge)]; ring
    rw [hfn, cfc_id' ℝ Δ hΔ.isSelfAdjoint]
  have hΔ_add : Δpos + Δneg = cfc (fun x : ℝ ↦ |x|) Δ := by
    dsimp [Δpos, Δneg]
    rw [← cfc_add (a := Δ) (fun x : ℝ ↦ max x 0) (fun x : ℝ ↦ max (-x) 0)]
    have hfn : (fun x : ℝ ↦ max x 0 + max (-x) 0) = fun x : ℝ ↦ |x| := by
      ext x
      rcases le_total x 0 with hle | hge
      · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle), abs_of_nonpos hle]; ring
      · rw [max_eq_left hge, max_eq_right (neg_nonpos.mpr hge), abs_of_nonneg hge]; ring
    rw [hfn]
  have htr_sub : Δpos.trace - Δneg.trace = 0 := by
    rw [← Matrix.trace_sub, hΔ_sub]
    dsimp [Δ]
    rw [Matrix.trace_sub, hρ_tr, hσ_tr, sub_self]
  have htr_add : Δpos.trace + Δneg.trace = hermitianTraceNorm hΔ := by
    rw [← Matrix.trace_add, hΔ_add, hΔ.trace_cfc (fun x : ℝ ↦ |x|)]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    exact sum_abs_eigenvalues_eq_traceNorm hΔ
  have hΔneg_tr : 2 * Δneg.trace = hermitianTraceNorm hΔ := by linarith
  let M : Matrix (Fin N) (Fin N) ℝ := ρ + Δneg
  have hM : M.PosSemidef := hρ.add hΔneg
  have hM_sub_ρ : (M - ρ).PosSemidef := by
    have : M - ρ = Δneg := add_sub_cancel_left ρ Δneg
    rwa [this]
  have hM_sub_σ : (M - σ).PosSemidef := by
    have hM_eq : M = σ + Δpos := by
      have : Δpos - Δneg = ρ - σ := hΔ_sub
      dsimp [M]
      calc
        ρ + Δneg = (ρ - σ) + σ + Δneg := by abel
        _ = (Δpos - Δneg) + σ + Δneg := by rw [this]
        _ = σ + Δpos := by abel
    have : M - σ = Δpos := by rw [hM_eq]; exact add_sub_cancel_left σ Δpos
    rwa [this]
  have hmax_le : ∀ j : Fin (Fintype.card (Fin N)),
      max (hρ.1.eigenvalues₀ j) (hσ.1.eigenvalues₀ j) ≤ hM.1.eigenvalues₀ j := fun j ↦
    max_le
      (IsHermitian.eigenvalues₀_le_of_posSemidef_sub hρ.isHermitian hM.isHermitian hM_sub_ρ j)
      (IsHermitian.eigenvalues₀_le_of_posSemidef_sub hσ.isHermitian hM.isHermitian hM_sub_σ j)
  have hspec_tv :
      ∑ j : Fin (Fintype.card (Fin N)), |hρ.1.eigenvalues₀ j - hσ.1.eigenvalues₀ j| ≤
        hermitianTraceNorm hΔ := by
    have hpt : ∀ j : Fin (Fintype.card (Fin N)),
        |hρ.1.eigenvalues₀ j - hσ.1.eigenvalues₀ j| =
          2 * max (hρ.1.eigenvalues₀ j) (hσ.1.eigenvalues₀ j) -
            (hρ.1.eigenvalues₀ j + hσ.1.eigenvalues₀ j) := fun j ↦ by
      rcases le_total (hρ.1.eigenvalues₀ j) (hσ.1.eigenvalues₀ j) with hle | hge
      · rw [abs_of_nonpos (sub_nonpos.mpr hle), max_eq_right hle]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr hge), max_eq_left hge]; ring
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
      sum_eigenvalues₀_eq_trace hρ.1, sum_eigenvalues₀_eq_trace hσ.1, hρ_tr, hσ_tr]
    have hsum_max :
        ∑ j : Fin (Fintype.card (Fin N)), max (hρ.1.eigenvalues₀ j) (hσ.1.eigenvalues₀ j) ≤
          ∑ j : Fin (Fintype.card (Fin N)), hM.1.eigenvalues₀ j :=
      Finset.sum_le_sum fun j _ ↦ hmax_le j
    rw [sum_eigenvalues₀_eq_trace hM.1] at hsum_max
    have hM_tr : M.trace = 1 + Δneg.trace := by dsimp [M]; rw [Matrix.trace_add, hρ_tr]
    linarith
  let p : Fin d → ℝ := fun i ↦
    if h : (i : ℕ) < Fintype.card (Fin N) then hρ.1.eigenvalues₀ ⟨i, h⟩ else 0
  let q : Fin d → ℝ := fun i ↦
    if h : (i : ℕ) < Fintype.card (Fin N) then hσ.1.eigenvalues₀ ⟨i, h⟩ else 0
  have hp₀ : ∀ i, 0 ≤ p i := fun i ↦ by
    dsimp [p]; split_ifs with h
    · exact hρ.eigenvalues₀_nonneg ⟨i, h⟩
    · exact le_rfl
  have hq₀ : ∀ i, 0 ≤ q i := fun i ↦ by
    dsimp [q]; split_ifs with h
    · exact hσ.eigenvalues₀_nonneg ⟨i, h⟩
    · exact le_rfl
  have hsum_restrict : ∀ (f : Fin (Fintype.card (Fin N)) → ℝ),
      (∀ j : Fin (Fintype.card (Fin N)), d ≤ (j : ℕ) → f j = 0) →
      (∑ i : Fin d, if h : (i : ℕ) < Fintype.card (Fin N) then f ⟨i, h⟩ else 0) =
        ∑ j : Fin (Fintype.card (Fin N)), f j := by
    classical
    intro f hf0
    rw [← Finset.sum_filter_of_ne (p := fun i : Fin d ↦ (i : ℕ) < Fintype.card (Fin N))
      (f := fun i : Fin d ↦ if h : (i : ℕ) < Fintype.card (Fin N) then f ⟨i, h⟩ else 0)
      (hp := fun i _ hne ↦ by
        split_ifs at hne with h
        · exact h
        · exact absurd rfl hne)]
    symm
    rw [← Finset.sum_filter_of_ne (p := fun j : Fin (Fintype.card (Fin N)) ↦ (j : ℕ) < d)
      (f := f) (hp := fun j _ hne ↦ by by_contra hnot; exact hne (hf0 j (Nat.not_lt.mp hnot)))]
    symm
    refine Finset.sum_bij
      (fun i hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin (Fintype.card (Fin N))))
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun i₁ _ i₂ _ heq ↦ Fin.ext
        (congrArg (Fin.val : Fin (Fintype.card (Fin N)) → ℕ) heq))
      (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩)
      (fun i hi ↦ dite_eq_left (Finset.mem_filter.mp hi).2)
  have hp₁ : ∑ i, p i = 1 := by
    rw [hsum_restrict (fun j ↦ hρ.1.eigenvalues₀ j)
        fun j hj ↦ hρ.eigenvalues₀_eq_zero_of_rank_le (by omega) j hj,
      sum_eigenvalues₀_eq_trace hρ.1, hρ_tr]
  have hq₁ : ∑ i, q i = 1 := by
    rw [hsum_restrict (fun j ↦ hσ.1.eigenvalues₀ j)
        fun j hj ↦ hσ.eigenvalues₀_eq_zero_of_rank_le (by omega) j hj,
      sum_eigenvalues₀_eq_trace hσ.1, hσ_tr]
  have hp_ent : ∑ i, Real.negMulLog (p i) = ρ.vonNeumannEntropy := by
    have hpt : ∀ i : Fin d, Real.negMulLog (p i) =
        if h : (i : ℕ) < Fintype.card (Fin N) then
          Real.negMulLog (hρ.1.eigenvalues₀ ⟨i, h⟩)
        else 0 := fun i ↦ by
      dsimp [p]
      split_ifs <;> simp
    simp_rw [hpt]
    rw [hsum_restrict (fun j ↦ Real.negMulLog (hρ.1.eigenvalues₀ j)) fun j hj ↦ by
      rw [hρ.eigenvalues₀_eq_zero_of_rank_le (by omega) j hj, Real.negMulLog_zero],
      ← vonNeumannEntropy_eq_sum_eigenvalues₀ hρ.1]
  have hq_ent : ∑ i, Real.negMulLog (q i) = σ.vonNeumannEntropy := by
    have hpt : ∀ i : Fin d, Real.negMulLog (q i) =
        if h : (i : ℕ) < Fintype.card (Fin N) then
          Real.negMulLog (hσ.1.eigenvalues₀ ⟨i, h⟩)
        else 0 := fun i ↦ by
      dsimp [q]
      split_ifs <;> simp
    simp_rw [hpt]
    rw [hsum_restrict (fun j ↦ Real.negMulLog (hσ.1.eigenvalues₀ j)) fun j hj ↦ by
      rw [hσ.eigenvalues₀_eq_zero_of_rank_le (by omega) j hj, Real.negMulLog_zero],
      ← vonNeumannEntropy_eq_sum_eigenvalues₀ hσ.1]
  have hpq_tv : (1 / 2 : ℝ) * ∑ i, |p i - q i| ≤ T := by
    have hpt : ∀ i : Fin d, |p i - q i| =
        if h : (i : ℕ) < Fintype.card (Fin N) then
          |hρ.1.eigenvalues₀ ⟨i, h⟩ - hσ.1.eigenvalues₀ ⟨i, h⟩|
        else 0 := fun i ↦ by
      dsimp [p, q]
      split_ifs <;> simp
    simp_rw [hpt]
    rw [hsum_restrict (fun j ↦ |hρ.1.eigenvalues₀ j - hσ.1.eigenvalues₀ j|) fun j hj ↦ by
      rw [hρ.eigenvalues₀_eq_zero_of_rank_le (by omega) j hj,
        hσ.eigenvalues₀_eq_zero_of_rank_le (by omega) j hj, sub_self, abs_zero]]
    linarith
  have hmain := shannon_entropy_abs_sub_le hd hp₀ hp₁ hq₀ hq₁ hpq_tv hT
  rwa [hp_ent, hq_ent] at hmain

/-! ### Vendi stability constant $c_m$ and counterexample at $m = 2$ -/

/-- The Vendi score bounded-differences stability constant
$c_m = \frac{1}{m}\log(2m - 1) + h(1/m)$ defined in Appendix A.2 of `arXiv:2602.14682v1`. -/
def vendiStabilityConst (m : ℕ) : ℝ :=
  (1 / (m : ℝ)) * Real.log (2 * (m : ℝ) - 1) + binaryEntropy (1 / (m : ℝ))

/-- Definitional unfolding of `vendiStabilityConst`. -/
theorem vendiStabilityConst_def :
    vendiStabilityConst =
      fun m : ℕ ↦ (1 / (m : ℝ)) * Real.log (2 * (m : ℝ) - 1) + binaryEntropy (1 / (m : ℝ)) := by
  funext m
  rw [vendiStabilityConst]

/-- Pointwise evaluation of `vendiStabilityConst`. -/
@[simp]
theorem vendiStabilityConst_apply (m : ℕ) :
    vendiStabilityConst m =
      (1 / (m : ℝ)) * Real.log (2 * (m : ℝ) - 1) + binaryEntropy (1 / (m : ℝ)) := by
  rw [vendiStabilityConst]

/-- Sharp upper bound $c_m \le 2 \log(em) / m$ for all sample sizes $m \ge 2$. -/
theorem vendiStabilityConst_le {m : ℕ} (hm : 2 ≤ m) :
    vendiStabilityConst m ≤ 2 * Real.log (Real.exp 1 * (m : ℝ)) / (m : ℝ) := by
  have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have h1m_pos : (0 : ℝ) < 1 / (m : ℝ) := one_div_pos.mpr hm_pos
  have h1m_le : 1 / (m : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hm_real
  have hbin := binaryEntropy_le_mul_log_e_div h1m_pos h1m_le
  have hbin' : binaryEntropy (1 / (m : ℝ)) ≤ Real.log (Real.exp 1 * (m : ℝ)) / (m : ℝ) := by
    have hdiv : Real.exp 1 / (1 / (m : ℝ)) = Real.exp 1 * (m : ℝ) := by
      field_simp [hm_pos.ne']
    rw [hdiv] at hbin
    linarith [show (1 / (m : ℝ)) * Real.log (Real.exp 1 * (m : ℝ)) =
      Real.log (Real.exp 1 * (m : ℝ)) / (m : ℝ) by ring]
  have hexp_ge2 : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
  have h2m_le : 2 * (m : ℝ) - 1 ≤ Real.exp 1 * (m : ℝ) := by
    nlinarith
  have hlog1 : (1 / (m : ℝ)) * Real.log (2 * (m : ℝ) - 1) ≤
      Real.log (Real.exp 1 * (m : ℝ)) / (m : ℝ) := by
    have hle := Real.log_le_log h2m_pos h2m_le
    calc
      (1 / (m : ℝ)) * Real.log (2 * (m : ℝ) - 1) ≤
          (1 / (m : ℝ)) * Real.log (Real.exp 1 * (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hle h1m_pos.le
      _ = Real.log (Real.exp 1 * (m : ℝ)) / (m : ℝ) := by ring
  calc
    vendiStabilityConst m =
        (1 / (m : ℝ)) * Real.log (2 * (m : ℝ) - 1) + binaryEntropy (1 / (m : ℝ)) :=
      vendiStabilityConst_apply m
    _ ≤ Real.log (Real.exp 1 * (m : ℝ)) / (m : ℝ) +
          Real.log (Real.exp 1 * (m : ℝ)) / (m : ℝ) :=
      add_le_add hlog1 hbin'
    _ = 2 * Real.log (Real.exp 1 * (m : ℝ)) / (m : ℝ) := by ring

/-- Explicit counterexample at $m = 2$ to the inequality $c_m \le \log(em)/m$ stated in
Appendix A.2 of `arXiv:2602.14682v1`: $c_2 = \frac{1}{2}\log 12 > \frac{1}{2}\log(2e)$. -/
theorem exists_vendiStabilityConst_gt_paper_bound :
    ∃ m : ℕ, 2 ≤ m ∧ Real.log (Real.exp 1 * (m : ℝ)) / (m : ℝ) < vendiStabilityConst m := by
  refine ⟨2, le_rfl, ?_⟩
  have h12 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.exp_neg]
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hp : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    nlinarith [mul_inv_cancel₀ hp.ne']
  have hexp1 : Real.exp 1 ≤ 4 := by
    have : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
      rw [← Real.exp_add]
      norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hbin_half : binaryEntropy (1 / 2 : ℝ) = Real.log 2 := by
    rw [binaryEntropy_eq_binEntropy, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
    exact Real.binEntropy_two_inv
  have hlog12 : Real.log 12 = Real.log 3 + 2 * Real.log 2 := by
    have h12_eq : (12 : ℝ) = 3 * 2 ^ 2 := by norm_num
    rw [h12_eq, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hlt : Real.log (Real.exp 1 * (2 : ℝ)) < Real.log 12 :=
    Real.log_lt_log (mul_pos (Real.exp_pos 1) (by norm_num)) (by linarith)
  rw [vendiStabilityConst_apply, Nat.cast_ofNat, hbin_half]
  norm_num at hlt ⊢
  linarith

end Papers.arxiv_2602_14682
