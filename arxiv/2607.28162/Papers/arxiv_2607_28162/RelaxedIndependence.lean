module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Chen, Shun Watanabe, Lei Yu, "On The
   Most Discriminative Boolean Functions for Correlated Sources", arXiv:2607.28162 (v1),
   https://arxiv.org/abs/2607.28162v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28162.RelaxedSetup
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Independence Reference Upper Bound for the Relaxed Divergence Problem

Formalization of the $\rho_1 = 0$ mutual-information upper bound for the relaxed optimization
problem in Section 3.4 (`\subsection{Remarks on the Remaining Case}`) of Jun Chen, Shun Watanabe,
and Lei Yu, *On The Most Discriminative Boolean Functions for Correlated Sources*
(`arXiv:2607.28162v1`).

## Main declarations

- `klDiv_relaxedJointMeasure_zero_right_le`, `sSup_klDiv_relaxedJointMeasure_zero_right_le`:
  when $\rho_1 = 0$, the relaxed KL divergence against the product distribution is bounded above
  by $\ln 2 - h((1 + \rho_0) / 2)$.

## Source correspondence

`Most-Discriminative-Function.tex`, Section 3.4
(`\subsection{Remarks on the Remaining Case}`), `\eqref{eq:relaxed-optimization}` in the
$\rho_1 = 0$ specialization.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2607_28162

open Filter MeasureTheory ProbabilityTheory Real Set BooleanFunction
open scoped BigOperators BooleanFunction ENNReal NNReal Topology
open InformationTheory (klDiv klDiv_self klDiv_map_le)
open CommunicationComplexity (boolSign_false boolSign_true)

local notation "σ" => CommunicationComplexity.boolSign

private lemma klDiv_map_leftInv_indep {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {φ : α → β} {ψ : β → α}
    (hφ : Measurable φ) (hψ : Measurable ψ) (hinv : ∀ x, ψ (φ x) = x) :
    klDiv (μ.map φ) (ν.map φ) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν hφ) ?_
  have hm (m : Measure α) : (m.map φ).map ψ = m := by
    rw [Measure.map_map hψ hφ, show ψ ∘ φ = id from funext hinv, Measure.map_id]
  simpa only [hm μ, hm ν] using klDiv_map_le (μ.map φ) (ν.map φ) hψ

private def signToBoolIndep (r : ℝ) : Bool := if r < 0 then true else false

private lemma measurable_signToBoolIndep : Measurable signToBoolIndep :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

private lemma relaxedJointMeasure_weights_nonneg_indep {a b θ : ℝ}
    (ha : 1 / 2 ≤ a) (hab : a ≤ b) (_hb : b ≤ 1)
    (hθ_lo : -(1 - a) * (1 - b) ≤ θ) (hθ_hi : θ ≤ a * (1 - b)) :
    0 ≤ a * b + θ ∧ 0 ≤ a * (1 - b) - θ ∧ 0 ≤ (1 - a) * b - θ ∧ 0 ≤ (1 - a) * (1 - b) + θ :=
  ⟨by nlinarith, by linarith, by nlinarith, by linarith⟩

/-! ### Independence Reference Case ($\rho_1 = 0$) -/
section IndependenceReference
private def klZeroReal (a b θ : ℝ) : ℝ :=
  (a * b + θ) * Real.log ((a * b + θ) / (a * b)) +
    (a * (1 - b) - θ) * Real.log ((a * (1 - b) - θ) / (a * (1 - b))) +
    ((1 - a) * b - θ) * Real.log (((1 - a) * b - θ) / ((1 - a) * b)) +
    ((1 - a) * (1 - b) + θ) * Real.log (((1 - a) * (1 - b) + θ) / ((1 - a) * (1 - b)))

private def rhsEntropy (t : ℝ) : ℝ := Real.log 2 - Real.binEntropy ((1 + t) / 2)

private def fPosAux (s x : ℝ) : ℝ :=
  (x / (x + s)) * Real.log (1 + x * s) + (x * s / (1 + x * s)) * (Real.log (x + s) - Real.log s) +
    (s * (1 - x ^ 2) / ((x + s) * (1 + x * s))) * Real.log (1 - x ^ 2)

private def fPosNum (s x : ℝ) : ℝ :=
  -(1 + x * s) ^ 2 * Real.log (1 + x * s) + (x + s) ^ 2 * (Real.log (x + s) - Real.log s) +
    (1 - x ^ 2) * (1 - s ^ 2) * Real.log (1 - x ^ 2)

private def fPosNumDerivS (s x : ℝ) : ℝ :=
  -2 * s * (1 - x ^ 2) * Real.log (1 - x ^ 2) - 2 * x * (s * x + 1) * Real.log (s * x + 1) -
    x * (s * x + 1) + (s + x) - (s + x) ^ 2 / s + 2 * (s + x) * (Real.log (s + x) - Real.log s)

private lemma klZeroReal_one_sub_left (a b θ : ℝ) :
    klZeroReal (1 - a) b θ = klZeroReal a b (-θ) := by
  dsimp [klZeroReal]; rw [show 1 - (1 - a) = a by ring]
  simp only [sub_neg_eq_add, ← sub_eq_add_neg]; ring

private lemma klDiv_relaxedJointMeasure_zero_eq_ofReal {a b θ : ℝ}
    (ha : 1 / 2 ≤ a) (hab : a ≤ b) (hb : b < 1)
    (hθ_lo : -(1 - a) * (1 - b) ≤ θ) (hθ_hi : θ ≤ a * (1 - b)) :
    klDiv (relaxedJointMeasure a b θ) (relaxedJointMeasure a b 0) =
      ENNReal.ofReal (klZeroReal a b θ) := by
  have ⟨ha0, h1a, hb0, h1b⟩ : 0 < a ∧ 0 < 1 - a ∧ 0 < b ∧ 0 < 1 - b :=
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨h11, h1m, hm1, hmm⟩ :=
    relaxedJointMeasure_weights_nonneg_indep ha hab hb.le hθ_lo hθ_hi
  let φ : Bool × Bool → ℝ × ℝ := fun p ↦ (σ p.1, σ p.2)
  let ψ : ℝ × ℝ → Bool × Bool := fun q ↦ (signToBoolIndep q.1, signToBoolIndep q.2)
  have hφ : Measurable φ := measurable_of_finite φ
  have hψ : Measurable ψ := (measurable_signToBoolIndep.comp measurable_fst).prodMk
    (measurable_signToBoolIndep.comp measurable_snd)
  have hψφ : ∀ p : Bool × Bool, ψ (φ p) = p := by
    rintro ⟨_ | _, _ | _⟩ <;> simp [φ, ψ, signToBoolIndep, boolSign_false, boolSign_true]
  let mkB (t : ℝ) : Measure (Bool × Bool) :=
    ENNReal.ofReal (a * b + t) • Measure.dirac (false, false) +
      ENNReal.ofReal (a * (1 - b) - t) • Measure.dirac (false, true) +
      ENNReal.ofReal ((1 - a) * b - t) • Measure.dirac (true, false) +
      ENNReal.ofReal ((1 - a) * (1 - b) + t) • Measure.dirac (true, true)
  have hmap (t : ℝ) : relaxedJointMeasure a b t = (mkB t).map φ := by
    simp only [mkB, Measure.map_add _ _ hφ, Measure.map_smul _ hφ.aemeasurable,
      Measure.map_dirac' hφ, φ, boolSign_false, boolSign_true, relaxedJointMeasure_def]
  have hprob {t : ℝ} (h1 : 0 ≤ a * b + t) (h2 : 0 ≤ a * (1 - b) - t)
      (h3 : 0 ≤ (1 - a) * b - t) (h4 : 0 ≤ (1 - a) * (1 - b) + t) :
      IsProbabilityMeasure (mkB t) := by
    refine ⟨?_⟩; simp only [mkB, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add (add_nonneg h1 h2) h3,
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg h1 h2) h3) h4,
      show a * b + t + (a * (1 - b) - t) + ((1 - a) * b - t) + ((1 - a) * (1 - b) + t) = 1 by
        ring, ENNReal.ofReal_one]
  have : IsProbabilityMeasure (mkB θ) := hprob h11 h1m hm1 hmm
  have : IsProbabilityMeasure (mkB 0) :=
    hprob (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
  have hmkB_ne : ∀ b' : Bool × Bool, mkB 0 {b'} ≠ 0 := by
    have hne : ∀ {r : ℝ}, 0 < r → ENNReal.ofReal r ≠ 0 := fun hr ↦ (ENNReal.ofReal_pos.mpr hr).ne'
    have hdirac (x y : Bool × Bool) : (Measure.dirac x : Measure (Bool × Bool)) {y} =
        if x = y then 1 else 0 := by
      by_cases h : x = y <;> simp [h]
    rintro ⟨_ | _, _ | _⟩ <;> simp only [mkB, add_apply, smul_apply, smul_eq_mul, hdirac,
      Prod.mk.injEq, and_self, Bool.false_eq_true, Bool.true_eq_false, and_true, true_and,
      ↓reduceIte, mul_one, mul_zero, zero_add, add_zero, sub_zero]
    · exact hne (mul_pos ha0 hb0)
    · exact hne (mul_pos ha0 h1b)
    · exact hne (mul_pos h1a hb0)
    · exact hne (mul_pos h1a h1b)
  rw [hmap θ, hmap 0, klDiv_map_leftInv_indep (mkB θ) (mkB 0) hφ hψ hψφ,
    TauCeti.klDiv_eq_ofReal_sum_log_singleton hmkB_ne, probReal_univ, probReal_univ,
    add_sub_cancel_right]
  congr 1; rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_bool]
  have hμr (p : Bool × Bool) : (mkB θ).real {p} = match p with
      | (false, false) => a * b + θ | (false, true) => a * (1 - b) - θ
      | (true, false) => (1 - a) * b - θ | (true, true) => (1 - a) * (1 - b) + θ := by
    rcases p with ⟨_ | _, _ | _⟩ <;>
      simp [mkB, Measure.real, ENNReal.toReal_ofReal, h11, h1m, hm1, hmm]
  have hνr (p : Bool × Bool) : (mkB 0).real {p} = match p with
      | (false, false) => a * b | (false, true) => a * (1 - b)
      | (true, false) => (1 - a) * b | (true, true) => (1 - a) * (1 - b) := by
    rcases p with ⟨_ | _, _ | _⟩ <;> simp [mkB, Measure.real, ENNReal.toReal_ofReal,
      mul_nonneg ha0.le hb0.le, mul_nonneg ha0.le h1b.le, mul_nonneg h1a.le hb0.le,
      mul_nonneg h1a.le h1b.le]
  simp only [hμr, hνr, klZeroReal]; ring

private lemma relaxedTheta_range_from_feasible {n : ℕ} {P N : Finset (Finset (Fin n))}
    (hP : ∀ S ∈ P, S.Nonempty) (hN : ∀ S ∈ N, S.Nonempty)
    {a b : ℝ} {z : Finset (Fin n) → ℝ} (hz : z ∈ relaxedCoeffSet P N a b)
    {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1) :
    -(|ρ₀| * (Real.sqrt (a * (1 - a) * b * (1 - b)) + (1 - a) * (1 - b)) / 2) ≤
        relaxedTheta P N z ρ₀ ∧ relaxedTheta P N z ρ₀ ≤
          |ρ₀| * (Real.sqrt (a * (1 - a) * b * (1 - b)) + a * (1 - b)) / 2 := by
  obtain ⟨hzP, hzN, hzIcc, hzL1⟩ := hz; let s : ℝ := if 0 ≤ ρ₀ then 1 else -1
  have hs_bounds := hzIcc s (by dsimp [s]; split_ifs <;> norm_num)
  have hρ_eq : ρ₀ = s * |ρ₀| := by
    dsimp [s]; split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  have hpow_bds {k : ℕ} (hk : 0 < k) :
      -(|ρ₀| * (1 - s ^ k) / 2) ≤ ρ₀ ^ k ∧ ρ₀ ^ k ≤ |ρ₀| * (1 + s ^ k) / 2 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hrk : |ρ₀| ^ (m + 1) ≤ |ρ₀| := by
      rw [pow_succ]
      exact mul_le_of_le_one_left (abs_nonneg ρ₀) (pow_le_one₀ (abs_nonneg ρ₀) (abs_le.mpr hρ₀))
    have hrk0 : 0 ≤ |ρ₀| ^ (m + 1) := pow_nonneg (abs_nonneg ρ₀) _
    have hpow : ρ₀ ^ (m + 1) = s ^ (m + 1) * |ρ₀| ^ (m + 1) := by
      conv_lhs => rw [hρ_eq]; exact mul_pow _ _ _
    have hsk : s ^ (m + 1) = 1 ∨ s ^ (m + 1) = -1 := by
      dsimp [s]; split_ifs
      · exact Or.inl (one_pow _)
      · exact (Nat.even_or_odd (m + 1)).imp (·.neg_one_pow) (·.neg_one_pow)
    rw [hpow]; rcases hsk with h1 | h1 <;> rw [h1] <;> exact ⟨by nlinarith, by nlinarith⟩
  have hP_lo : -(|ρ₀| / 2) * ∑ T ∈ P, z T + (|ρ₀| / 2) * ∑ T ∈ P, z T * s ^ T.card ≤
      ∑ T ∈ P, z T * ρ₀ ^ T.card := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun T hT ↦
      by linarith only [mul_le_mul_of_nonneg_left (hpow_bds (hP T hT).card_pos).1 (hzP T hT)]
  have hP_hi : ∑ T ∈ P, z T * ρ₀ ^ T.card ≤
      (|ρ₀| / 2) * ∑ T ∈ P, z T + (|ρ₀| / 2) * ∑ T ∈ P, z T * s ^ T.card := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun T hT ↦
      by linarith only [mul_le_mul_of_nonneg_left (hpow_bds (hP T hT).card_pos).2 (hzP T hT)]
  have hN_lo : (|ρ₀| / 2) * ∑ T ∈ N, z T + (|ρ₀| / 2) * ∑ T ∈ N, z T * s ^ T.card ≤
      ∑ T ∈ N, z T * ρ₀ ^ T.card := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun T hT ↦
      by linarith only [mul_le_mul_of_nonpos_right (hpow_bds (hN T hT).card_pos).2 (hzN T hT)]
  have hN_hi : ∑ T ∈ N, z T * ρ₀ ^ T.card ≤
      -(|ρ₀| / 2) * ∑ T ∈ N, z T + (|ρ₀| / 2) * ∑ T ∈ N, z T * s ^ T.card := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun T hT ↦
      by linarith only [mul_le_mul_of_nonpos_right (hpow_bds (hN T hT).card_pos).1 (hzN T hT)]
  have h_lo : -(|ρ₀| * (((1 / 4 : ℝ) * ∑ T ∈ P, z T - (1 / 4 : ℝ) * ∑ T ∈ N, z T) -
      relaxedTheta P N z s) / 2) ≤ relaxedTheta P N z ρ₀ := by
    rw [relaxedTheta_def, relaxedTheta_def]; linarith only [hP_lo, hN_lo]
  have h_hi : relaxedTheta P N z ρ₀ ≤ |ρ₀| * (((1 / 4 : ℝ) * ∑ T ∈ P, z T -
      (1 / 4 : ℝ) * ∑ T ∈ N, z T) + relaxedTheta P N z s) / 2 := by
    rw [relaxedTheta_def, relaxedTheta_def]; linarith only [hP_hi, hN_hi]
  have hm_lo := mul_le_mul_of_nonneg_left
    (show ((1 / 4 : ℝ) * ∑ T ∈ P, z T - (1 / 4 : ℝ) * ∑ T ∈ N, z T) - relaxedTheta P N z s ≤
      Real.sqrt (a * (1 - a) * b * (1 - b)) + (1 - a) * (1 - b) by
      linarith only [hzL1, hs_bounds.1]) (abs_nonneg ρ₀)
  have hm_hi := mul_le_mul_of_nonneg_left
    (show ((1 / 4 : ℝ) * ∑ T ∈ P, z T - (1 / 4 : ℝ) * ∑ T ∈ N, z T) + relaxedTheta P N z s ≤
      Real.sqrt (a * (1 - a) * b * (1 - b)) + a * (1 - b) by
      linarith only [hzL1, hs_bounds.2]) (abs_nonneg ρ₀)
  exact ⟨by linarith only [h_lo, hm_lo], by linarith only [h_hi, hm_hi]⟩

private lemma hasDerivAt_fPosAux {s x : ℝ} (hs : 0 < s) (hx0 : 0 < x) (_hx1 : x < 1) :
    HasDerivAt (fun t ↦ fPosAux t x) (x * fPosNum s x / ((x + s) ^ 2 * (1 + x * s) ^ 2)) s := by
  have ⟨hxs, h1xs⟩ : 0 < x + s ∧ 0 < 1 + x * s := ⟨by linarith, by nlinarith⟩
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 s := hasDerivAt_id s
  have hq1 : HasDerivAt (fun t ↦ x / (x + t)) (-x / (x + s) ^ 2) s :=
    ((hasDerivAt_const s x).fun_div ((hasDerivAt_const s x).fun_add hid) hxs.ne').congr_deriv
      (by ring)
  have hl1 : HasDerivAt (fun t ↦ Real.log (1 + x * t)) (x / (1 + x * s)) s :=
    (((hasDerivAt_const s (1 : ℝ)).fun_add (hid.const_mul x)).log h1xs.ne').congr_deriv (by ring)
  have hq2 : HasDerivAt (fun t ↦ x * t / (1 + x * t)) (x / (1 + x * s) ^ 2) s :=
    ((hid.const_mul x).fun_div ((hasDerivAt_const s (1 : ℝ)).fun_add (hid.const_mul x))
      h1xs.ne').congr_deriv (by ring)
  have hl2 : HasDerivAt (fun t ↦ Real.log (x + t) - Real.log t) (1 / (x + s) - 1 / s) s :=
    ((((hasDerivAt_const s x).fun_add hid).log hxs.ne').sub (hid.log hs.ne')).congr_deriv (by ring)
  have hq3 : HasDerivAt (fun t ↦ t * (1 - x ^ 2) / ((x + t) * (1 + x * t)))
      ((1 - x ^ 2) * (x * (1 - s ^ 2)) / ((x + s) * (1 + x * s)) ^ 2) s :=
    ((hid.mul_const (1 - x ^ 2)).fun_div (((hasDerivAt_const s x).fun_add hid).fun_mul
      ((hasDerivAt_const s (1 : ℝ)).fun_add (hid.const_mul x)))
      (mul_pos hxs h1xs).ne').congr_deriv (by ring)
  refine (((hq1.fun_mul hl1).fun_add (hq2.fun_mul hl2)).fun_add
    (hq3.mul_const (Real.log (1 - x ^ 2)))).congr_deriv ?_
  dsimp only [fPosNum]; field_simp [hs.ne', hxs.ne', h1xs.ne']; ring

private lemma hasDerivAt_fPosNum {s x : ℝ} (hs : 0 < s) (hx0 : 0 < x) (_hx1 : x < 1) :
    HasDerivAt (fun t ↦ fPosNum t x) (fPosNumDerivS s x) s := by
  have ⟨hxs, h1xs⟩ : 0 < x + s ∧ 0 < 1 + x * s := ⟨by linarith, by nlinarith⟩
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 s := hasDerivAt_id s
  have hp1 : HasDerivAt (fun t ↦ -(1 + x * t) ^ 2) (-2 * x * (1 + x * s)) s :=
    ((((hasDerivAt_const s (1 : ℝ)).fun_add (hid.const_mul x)).pow 2).neg).congr_deriv (by ring)
  have hl1 : HasDerivAt (fun t ↦ Real.log (1 + x * t)) (x / (1 + x * s)) s :=
    (((hasDerivAt_const s (1 : ℝ)).fun_add (hid.const_mul x)).log h1xs.ne').congr_deriv (by ring)
  have hp2 : HasDerivAt (fun t ↦ (x + t) ^ 2) (2 * (x + s)) s :=
    (((hasDerivAt_const s x).fun_add hid).pow 2).congr_deriv (by ring)
  have hl2 : HasDerivAt (fun t ↦ Real.log (x + t) - Real.log t) (1 / (x + s) - 1 / s) s :=
    ((((hasDerivAt_const s x).fun_add hid).log hxs.ne').sub (hid.log hs.ne')).congr_deriv (by ring)
  have hp3 : HasDerivAt (fun t ↦ (1 - x ^ 2) * (1 - t ^ 2) * Real.log (1 - x ^ 2))
      (-2 * s * (1 - x ^ 2) * Real.log (1 - x ^ 2)) s :=
    ((((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_pow 2 s)).const_mul (1 - x ^ 2)).mul_const
      (Real.log (1 - x ^ 2))).congr_deriv (by ring)
  refine (((hp1.fun_mul hl1).fun_add (hp2.fun_mul hl2)).fun_add hp3).congr_deriv ?_
  dsimp only [fPosNumDerivS]; field_simp [hs.ne', hxs.ne', h1xs.ne']; ring_nf

private lemma fPosNumDerivS_nonpos {s x : ℝ} (hs : 0 < s) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    fPosNumDerivS s x ≤ 0 := by
  have h0 : fPosNumDerivS s 0 = 0 := by dsimp [fPosNumDerivS]; norm_num; field_simp [hs.ne']; ring
  rw [← h0]; have hdiff : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt (fun y ↦ fPosNumDerivS s y)
      ((2 / s) * (2 * s ^ 2 * t * Real.log (1 - t ^ 2) - 2 * s ^ 2 * t * Real.log (s * t + 1) +
        s * (Real.log (s + t) - Real.log s - Real.log (s * t + 1)) - t)) t := fun t ht ↦ by
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hx1
    have ⟨h1t2, hst1, hst⟩ : 0 < 1 - t ^ 2 ∧ 0 < s * t + 1 ∧ 0 < s + t :=
      ⟨by nlinarith [ht.1], by nlinarith [ht.1], by linarith [ht.1]⟩
    have hid : HasDerivAt (fun y : ℝ ↦ y) 1 t := hasDerivAt_id t
    have hsq : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * t) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t)).congr_deriv (by ring)
    have h1 := ((hsq.const_mul (-2 * s)).fun_mul (hsq.log h1t2.ne')).congr_deriv
      (show (-2 * s * (-2 * t)) * Real.log (1 - t ^ 2) +
          (-2 * s * (1 - t ^ 2)) * (-2 * t / (1 - t ^ 2)) =
          4 * s * t * Real.log (1 - t ^ 2) + 4 * s * t by field_simp [h1t2.ne']; ring)
    have h2 := (((hid.const_mul (2 : ℝ)).fun_mul
        ((hid.const_mul s).fun_add (hasDerivAt_const t 1))).fun_mul
      (((hid.const_mul s).fun_add (hasDerivAt_const t 1)).log hst1.ne')).congr_deriv
      (show (2 * 1 * (s * t + 1) + 2 * t * (s * 1 + 0)) * Real.log (s * t + 1) +
          (2 * t * (s * t + 1)) * ((s * 1 + 0) / (s * t + 1)) =
          (4 * s * t + 2) * Real.log (s * t + 1) + 2 * s * t by field_simp [hst1.ne']; ring)
    have h3 := (hid.fun_mul ((hid.const_mul s).fun_add (hasDerivAt_const t 1))).congr_deriv
      (show 1 * (s * t + 1) + t * (s * 1 + 0) = 2 * s * t + 1 by ring)
    have h4 : HasDerivAt (fun y ↦ s + y) 1 t :=
      ((hasDerivAt_const t s).fun_add hid).congr_deriv (by ring)
    have h5 := (((h4.pow 2)).div_const s).congr_deriv
      (show (2 * (s + t) ^ 1 * 1) / s = 2 * (s + t) / s by ring)
    have h6 := ((h4.const_mul 2).fun_mul
        ((h4.log hst.ne').fun_sub (hasDerivAt_const t (Real.log s)))).congr_deriv
      (show (2 * 1) * (Real.log (s + t) - Real.log s) + (2 * (s + t)) * (1 / (s + t) - 0) =
          2 * (Real.log (s + t) - Real.log s) + 2 by field_simp [hst.ne']; ring)
    refine (((((h1.fun_sub h2).fun_sub h3).fun_add h4).fun_sub h5).fun_add h6).congr_deriv ?_
    field_simp [hs.ne']; ring
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
    (fun t ht ↦ (hdiff t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hdiff t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ ?_) ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  rw [interior_Icc] at ht; rw [(hdiff t (Ioo_subset_Icc_self ht)).deriv]
  have ht1 : t < 1 := lt_of_lt_of_le ht.2 hx1.le
  have ⟨h1t2, hst1, hst⟩ : 0 < 1 - t ^ 2 ∧ 0 < s * t + 1 ∧ 0 < s + t :=
    ⟨by nlinarith [ht.1], by nlinarith [ht.1], by linarith [ht.1]⟩
  have hlog1 : Real.log (1 - t ^ 2) ≤ 0 := Real.log_nonpos h1t2.le (by nlinarith)
  have hlog2 : 0 ≤ Real.log (s * t + 1) := Real.log_nonneg (by nlinarith [ht.1])
  have hlog3 : s * (Real.log (s + t) - Real.log s - Real.log (s * t + 1)) ≤ t := by
    rw [← Real.log_div hst.ne' hs.ne', ← Real.log_div (div_pos hst hs).ne' hst1.ne', div_div]
    have hmul := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hst (mul_pos hs hst1))) hs.le
    have hsimp : s * ((s + t) / (s * (s * t + 1)) - 1) - t = -t * s * (s + t) / (s * t + 1) := by
      field_simp [hs.ne', hst1.ne']; ring
    linarith [div_nonpos_of_nonpos_of_nonneg (by linarith [mul_pos (mul_pos ht.1 hs) hst] :
      -t * s * (s + t) ≤ 0) hst1.le]
  have hcoeff : 0 ≤ 2 * s ^ 2 * t := mul_nonneg (mul_nonneg zero_le_two (sq_nonneg s)) ht.1.le
  refine mul_nonpos_of_nonneg_of_nonpos (div_pos zero_lt_two hs).le ?_
  linarith [mul_nonpos_of_nonneg_of_nonpos hcoeff hlog1, mul_nonneg hcoeff hlog2]

private lemma fPosAux_le_one {s x : ℝ} (hs : 0 < s) (hx0 : 0 < x) (hx1 : x < 1) :
    fPosAux s x ≤ fPosAux 1 x := by
  have hnum1 : fPosNum 1 x = 0 := by dsimp [fPosNum]; ring_nf; simp
  have hnum_anti : AntitoneOn (fun t ↦ fPosNum t x) (Set.Ioi 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun t ht ↦ (hasDerivAt_fPosNum ht hx0 hx1).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hasDerivAt_fPosNum (interior_subset ht) hx0
        hx1).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Ioi] at ht; rw [(hasDerivAt_fPosNum ht hx0 hx1).deriv]
        exact fPosNumDerivS_nonpos ht hx0.le hx1
  rcases le_total s 1 with hs1 | h1s
  · refine monotoneOn_of_deriv_nonneg (convex_Icc s 1)
      (fun t ht ↦ (hasDerivAt_fPosAux (lt_of_lt_of_le hs ht.1) hx0
        hx1).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hasDerivAt_fPosAux (lt_of_lt_of_le hs (interior_subset ht).1) hx0
        hx1).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_) ⟨le_rfl, hs1⟩ ⟨hs1, le_rfl⟩ hs1
    rw [interior_Icc] at ht; have ht0 : 0 < t := lt_trans hs ht.1
    rw [(hasDerivAt_fPosAux ht0 hx0 hx1).deriv]; exact div_nonneg
      (mul_nonneg hx0.le (hnum1 ▸ hnum_anti ht0 (by norm_num) ht.2.le)) (by positivity)
  · refine antitoneOn_of_deriv_nonpos (convex_Icc 1 s)
      (fun t ht ↦ (hasDerivAt_fPosAux (by linarith [ht.1]) hx0
        hx1).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hasDerivAt_fPosAux (by linarith [(interior_subset ht).1]) hx0
        hx1).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_) ⟨le_rfl, h1s⟩ ⟨h1s, le_rfl⟩ h1s
    rw [interior_Icc] at ht; have ht0 : 0 < t := by linarith [ht.1]
    rw [(hasDerivAt_fPosAux ht0 hx0 hx1).deriv]; exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hx0.le (hnum1 ▸ hnum_anti (by norm_num) ht0 ht.1.le))
      (by positivity)

private lemma fPosAux_one_le_rhs {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    fPosAux 1 x ≤ rhsEntropy (2 * x / (1 + x)) := by
  let ψ : ℝ → ℝ := fun y ↦ ((3 * y + 1) * Real.log (3 * y + 1) + Real.negMulLog (1 - y) -
    4 * (y + 1) * Real.log (y + 1)) / (2 * (y + 1))
  have hψ_eq : ∀ y ∈ Set.Ioo (0 : ℝ) 1, rhsEntropy (2 * y / (1 + y)) - fPosAux 1 y = ψ y := by
    intro y hy; have ⟨hy1, hy2, hy2', hy3⟩ : 0 < 1 - y ∧ 0 < 1 + y ∧ 0 < y + 1 ∧ 0 < 3 * y + 1 :=
      ⟨sub_pos.mpr hy.2, by linarith [hy.1], by linarith [hy.1], by linarith [hy.1]⟩
    have hp : (1 + 2 * y / (1 + y)) / 2 = (3 * y + 1) / (2 * (y + 1)) := by
      field_simp [hy2.ne', hy2'.ne']; ring
    have hq : 1 - (3 * y + 1) / (2 * (y + 1)) = (1 - y) / (2 * (y + 1)) := by
      field_simp [hy2'.ne']; ring
    have hlog12 : Real.log (1 - y ^ 2) = Real.log (1 - y) + Real.log (y + 1) := by
      rw [show 1 - y ^ 2 = (1 - y) * (y + 1) by ring, Real.log_mul hy1.ne' hy2'.ne']
    have hlogp : Real.log ((3 * y + 1) / (2 * (y + 1))) =
        Real.log (3 * y + 1) - Real.log 2 - Real.log (y + 1) := by
      rw [Real.log_div hy3.ne' (by positivity), Real.log_mul (by norm_num) hy2'.ne']; ring
    have hlogq : Real.log ((1 - y) / (2 * (y + 1))) =
        Real.log (1 - y) - Real.log 2 - Real.log (y + 1) := by
      rw [Real.log_div hy1.ne' (by positivity), Real.log_mul (by norm_num) hy2'.ne']; ring
    rw [rhsEntropy, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, hp, hq]
    simp only [Real.negMulLog, hlogp, hlogq, fPosAux, mul_one, Real.log_one, sub_zero, one_mul,
      hlog12, ψ]; rw [show y + 1 = 1 + y by ring]; field_simp [hy2.ne']; ring
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) := fun y hy ↦ by
    have h1 : ContinuousAt (fun t : ℝ ↦ (3 * t + 1) * Real.log (3 * t + 1)) y :=
      (by fun_prop : ContinuousAt (fun t : ℝ ↦ 3 * t + 1) y).mul
        ((Real.continuousAt_log (by linarith [hy.1])).comp (by fun_prop))
    have h2 : ContinuousAt (fun t : ℝ ↦ Real.negMulLog (1 - t)) y :=
      Real.continuous_negMulLog.continuousAt.comp (by fun_prop)
    have h3 : ContinuousAt (fun t : ℝ ↦ 4 * (t + 1) * Real.log (t + 1)) y :=
      (by fun_prop : ContinuousAt (fun t : ℝ ↦ 4 * (t + 1)) y).mul
        ((Real.continuousAt_log (by linarith [hy.1])).comp (by fun_prop))
    exact (((h1.add h2).sub h3).div (by fun_prop) (by linarith [hy.1])).continuousWithinAt
  have hψ_deriv : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt ψ ((Real.log (1 - y) + Real.log (3 * y + 1)) / (y + 1) ^ 2) y := fun y hy ↦ by
    have ⟨hy1, hy2, hy3⟩ : 0 < 1 - y ∧ 0 < y + 1 ∧ 0 < 3 * y + 1 :=
      ⟨sub_pos.mpr hy.2, by linarith [hy.1], by linarith [hy.1]⟩
    have hid : HasDerivAt (fun t : ℝ ↦ t) 1 y := hasDerivAt_id y
    have ha1 := (hid.const_mul (3 : ℝ)).fun_add (hasDerivAt_const y 1)
    have h1 := (ha1.fun_mul (ha1.log hy3.ne')).congr_deriv
      (show (3 * 1 + 0) * Real.log (3 * y + 1) + (3 * y + 1) * ((3 * 1 + 0) / (3 * y + 1)) =
          3 * Real.log (3 * y + 1) + 3 by field_simp [hy3.ne']; ring)
    have h2 := ((Real.hasDerivAt_negMulLog hy1.ne').comp y
      ((hasDerivAt_const y (1 : ℝ)).fun_sub hid)).congr_deriv (show (-Real.log (1 - y) - 1) *
        (0 - 1) = Real.log (1 - y) + 1 by ring)
    have ha3 := hid.fun_add (hasDerivAt_const y 1)
    have h3 := ((ha3.const_mul 4).fun_mul (ha3.log hy2.ne')).congr_deriv
      (show (4 * (1 + 0)) * Real.log (y + 1) + (4 * (y + 1)) * ((1 + 0) / (y + 1)) =
          4 * Real.log (y + 1) + 4 by field_simp [hy2.ne']; ring)
    have hden := (ha3.const_mul 2).congr_deriv (show 2 * (1 + 0) = 2 by ring)
    refine (((h1.fun_add h2).fun_sub h3).fun_div hden (by positivity)).congr_deriv ?_
    simp only [Function.comp_apply, Real.negMulLog]; field_simp [hy2.ne']; ring
  have hψ0 : ψ 0 = 0 := by simp [ψ, Real.negMulLog]
  have hψ1 : ψ 1 = 0 := by
    dsimp [ψ]; simp only [sub_self, Real.negMulLog_zero]
    rw [show (3 * (1 : ℝ) + 1) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; ring
  have hψ_nn : 0 ≤ ψ x := by
    rcases le_total x (2 / 3) with hx_le | hx_ge
    · rw [← hψ0]; refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (2 / 3))
        (hψ_cont.mono fun y hy ↦ ⟨hy.1, by linarith [hy.2]⟩)
        (fun y hy ↦ by
          rw [interior_Icc] at hy
          exact (hψ_deriv y ⟨hy.1, by linarith [hy.2]⟩).differentiableAt.differentiableWithinAt)
        (fun y hy ↦ ?_) ⟨le_rfl, by norm_num⟩ ⟨hx0.le, hx_le⟩ hx0.le
      rw [interior_Icc] at hy; rw [(hψ_deriv y ⟨hy.1, by linarith [hy.2]⟩).deriv]
      refine div_nonneg ?_ (sq_nonneg _)
      rw [← Real.log_mul (by linarith [hy.2]) (by linarith [hy.1])]
      exact Real.log_nonneg (by nlinarith [hy.1, hy.2])
    · rw [← hψ1]; refine antitoneOn_of_deriv_nonpos (convex_Icc (2 / 3) 1)
        (hψ_cont.mono fun y hy ↦ ⟨by linarith [hy.1], hy.2⟩)
        (fun y hy ↦ by
          rw [interior_Icc] at hy
          exact (hψ_deriv y ⟨by linarith [hy.1], hy.2⟩).differentiableAt.differentiableWithinAt)
        (fun y hy ↦ ?_) ⟨hx_ge, hx1.le⟩ ⟨by norm_num, le_rfl⟩ hx1.le
      rw [interior_Icc] at hy; rw [(hψ_deriv y ⟨by linarith [hy.1], hy.2⟩).deriv]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
      rw [← Real.log_mul (by linarith [hy.2]) (by linarith [hy.1])]
      exact Real.log_nonpos (by nlinarith [hy.1, hy.2]) (by nlinarith [hy.1, hy.2])
  linarith [hψ_eq x ⟨hx0, hx1⟩]

private lemma klZeroReal_upper_endpoint_le {a b : ℝ} (ha0 : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    klZeroReal a b (a * (1 - b)) ≤ rhsEntropy (2 * (a * (1 - b)) /
      (Real.sqrt (a * (1 - a) * b * (1 - b)) + a * (1 - b))) := by
  set S := Real.sqrt (a * (1 - a) * b * (1 - b)); set U := a * (1 - b)
  have ⟨h1a, hb0, h1b⟩ : 0 < 1 - a ∧ 0 < b ∧ 0 < 1 - b := ⟨by linarith, by linarith, by linarith⟩
  rcases hab.eq_or_lt with rfl | hab_lt
  · have hS : S = a * (1 - a) := by
      dsimp [S]; rw [show a * (1 - a) * a * (1 - a) = (a * (1 - a)) ^ 2 by ring,
        Real.sqrt_sq (mul_nonneg ha0.le h1a.le)]
    rw [show 2 * U / (S + U) = 1 by dsimp [U]; rw [hS]; field_simp [(mul_pos ha0 h1a).ne']; ring,
      rhsEntropy, show (1 + (1 : ℝ)) / 2 = 1 by norm_num, Real.binEntropy_one, sub_zero, klZeroReal,
      show a * a + U = a by dsimp [U]; ring, show a * (1 - a) - U = 0 by dsimp [U]; ring,
      show (1 - a) * a - U = 0 by dsimp [U]; ring, show (1 - a) * (1 - a) + U = 1 - a by
        dsimp [U]; ring, zero_mul, zero_mul, add_zero, add_zero,
      show a / (a * a) = a⁻¹ by field_simp [ha0.ne'],
      show (1 - a) / ((1 - a) * (1 - a)) = (1 - a)⁻¹ by field_simp [h1a.ne'],
      Real.log_inv, Real.log_inv]
    have hbe := Real.binEntropy_le_log_two (p := a)
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog] at hbe
    linarith
  · set u : ℝ := (1 - a) / a; set v : ℝ := (1 - b) / b; set x : ℝ := Real.sqrt (v / u)
    have hu0 : 0 < u := div_pos h1a ha0; have hv0 : 0 < v := div_pos h1b hb0
    have hvu : v < u := by dsimp [u, v]; rw [div_lt_div_iff₀ hb0 ha0]; nlinarith
    have hx0 : 0 < x := Real.sqrt_pos.mpr (div_pos hv0 hu0)
    have hx1 : x < 1 := by
      dsimp [x]; rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one hu0]; exact hvu
    have hv_eq : v = x ^ 2 * u := by
      dsimp [x]; rw [Real.sq_sqrt (div_nonneg hv0.le hu0.le), div_mul_cancel₀ _ hu0.ne']
    have ha_eq : a = 1 / (1 + u) := by dsimp [u]; field_simp [ha0.ne']; ring
    have hb_eq : b = 1 / (1 + x ^ 2 * u) := by rw [← hv_eq]; dsimp [v]; field_simp [hb0.ne']; ring
    have h1a_eq : 1 - a = u / (1 + u) := by
      rw [ha_eq]; field_simp [(by positivity : 1 + u ≠ 0)]; ring
    have h1b_eq : 1 - b = x ^ 2 * u / (1 + x ^ 2 * u) := by
      rw [hb_eq]; field_simp [(by positivity : 1 + x ^ 2 * u ≠ 0)]; ring
    have hU_eq : U = x ^ 2 * u / ((1 + u) * (1 + x ^ 2 * u)) := by
      dsimp [U]; rw [h1b_eq, ha_eq]
      field_simp [(by positivity : 1 + u ≠ 0), (by positivity : 1 + x ^ 2 * u ≠ 0)]
    have hS_eq : S = x * u / ((1 + u) * (1 + x ^ 2 * u)) := by
      dsimp [S]; rw [h1a_eq, h1b_eq, ha_eq, hb_eq,
        show 1 / (1 + u) * (u / (1 + u)) * (1 / (1 + x ^ 2 * u)) *
          (x ^ 2 * u / (1 + x ^ 2 * u)) = (x * u / ((1 + u) * (1 + x ^ 2 * u))) ^ 2 by
          field_simp [(by positivity : 1 + u ≠ 0), (by positivity : 1 + x ^ 2 * u ≠ 0)],
        Real.sqrt_sq (by positivity)]
    have harg : 2 * U / (S + U) = 2 * x / (1 + x) := by
      rw [hU_eq, hS_eq]; field_simp [hx0.ne', hu0.ne', (by positivity : 1 + u ≠ 0),
        (by positivity : 1 + x ^ 2 * u ≠ 0), (by positivity : 1 + x ≠ 0)]
    have hkl_eq : klZeroReal a b U = fPosAux (x * u) x := by
      have hba : b - a = u * (1 - x ^ 2) / ((1 + u) * (1 + x ^ 2 * u)) := by
        rw [ha_eq, hb_eq]
        field_simp [(by positivity : 1 + u ≠ 0), (by positivity : 1 + x ^ 2 * u ≠ 0)]; ring
      have hq1 : a / (a * b) = 1 + x ^ 2 * u := by
        rw [hb_eq]; field_simp [ha0.ne', (by positivity : 1 + x ^ 2 * u ≠ 0)]
      have hq3 : (b - a) / ((1 - a) * b) = 1 - x ^ 2 := by
        rw [hba, h1a_eq, hb_eq]
        field_simp [hu0.ne', (by positivity : 1 + u ≠ 0), (by positivity : 1 + x ^ 2 * u ≠ 0)]
      have hq4 : (1 - b) / ((1 - a) * (1 - b)) = (1 + u) / u := by
        rw [h1a_eq]; field_simp [h1b.ne', hu0.ne', (by positivity : 1 + u ≠ 0)]
      rw [klZeroReal, show a * b + U = a by dsimp [U]; ring,
        show a * (1 - b) - U = 0 by dsimp [U]; ring,
        show (1 - a) * b - U = b - a by dsimp [U]; ring,
        show (1 - a) * (1 - b) + U = 1 - b by dsimp [U]; ring, zero_mul, add_zero, hq1, hq3, hq4,
        Real.log_div (by positivity) hu0.ne', hba, h1b_eq, ha_eq, fPosAux,
        show x + x * u = x * (1 + u) by ring, show x * (x * u) = x ^ 2 * u by ring,
        Real.log_mul hx0.ne' (by positivity), Real.log_mul hx0.ne' hu0.ne']
      field_simp [hx0.ne', hu0.ne', (by positivity : 1 + u ≠ 0),
        (by positivity : 1 + x ^ 2 * u ≠ 0), (by positivity : x * (1 + u) ≠ 0)]; ring
    rw [hkl_eq, harg]; exact (fPosAux_le_one (mul_pos hx0 hu0) hx0 hx1).trans
      (fPosAux_one_le_rhs hx0 hx1)

private lemma hasDerivAt_rhsEntropy {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) :
    HasDerivAt rhsEntropy ((Real.log (1 + t) - Real.log (1 - t)) / 2) t := by
  have hlin : HasDerivAt (fun x : ℝ ↦ (1 + x) / 2) (1 / 2) t :=
    (((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)).div_const 2).congr_deriv (by ring)
  refine ((hasDerivAt_const t (Real.log 2)).fun_sub
    ((Real.hasDerivAt_binEntropy (by linarith) (by linarith)).comp t hlin)).congr_deriv ?_
  rw [show 1 - (1 + t) / 2 = (1 - t) / 2 by ring,
    Real.log_div (by linarith) (by norm_num), Real.log_div (by linarith) (by norm_num)]; ring

private lemma monotoneOn_rhsEntropy : MonotoneOn rhsEntropy (Set.Icc 0 1) :=
  monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (continuous_const.sub (Real.binEntropy_continuous.comp (by fun_prop))).continuousOn
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      exact (hasDerivAt_rhsEntropy (by linarith [ht.1])
        ht.2).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      rw [interior_Icc] at ht; rw [(hasDerivAt_rhsEntropy (by linarith [ht.1]) ht.2).deriv]
      exact div_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith [ht.2]) (by linarith [ht.1])))
        (by norm_num)

private lemma nonpos_of_single_sign_change_second_deriv {f f' f'' : ℝ → ℝ} {M : ℝ} (_hM : 0 < M)
    (hcont : ContinuousOn f (Set.Icc 0 M)) (hdiff : ∀ t ∈ Set.Ioo 0 M, HasDerivAt f (f' t) t)
    (hdiff' : ∀ t ∈ Set.Ioo 0 M, HasDerivAt f' (f'' t) t) (hf0 : f 0 = 0) (hfM : f M ≤ 0)
    (hf'0 : HasDerivWithinAt f 0 (Set.Ici 0) 0)
    (hchange : ∀ x y, x ∈ Set.Ioo 0 M → y ∈ Set.Ioo 0 M → x < y → f'' x ≥ 0 → f'' y ≥ 0) :
    ∀ t ∈ Set.Icc 0 M, f t ≤ 0 := by
  by_contra hnot; push Not at hnot; obtain ⟨t₀, ht₀_mem, ht₀_pos⟩ := hnot
  obtain ⟨c, hc_mem, hc_max⟩ := isCompact_Icc.exists_isMaxOn ⟨t₀, ht₀_mem⟩ hcont
  have hc_pos : 0 < f c := lt_of_lt_of_le ht₀_pos (hc_max ht₀_mem)
  have hc0 : 0 < c :=
    lt_of_le_of_ne hc_mem.1 fun h ↦ by rw [← h, hf0] at hc_pos; exact lt_irrefl 0 hc_pos
  have hcM : c < M := lt_of_le_of_ne hc_mem.2 fun h ↦ by rw [h] at hc_pos; linarith
  have hf'c : f' c = 0 :=
    (hc_max.isLocalMax (Icc_mem_nhds hc0 hcM)).hasDerivAt_eq_zero (hdiff c ⟨hc0, hcM⟩)
  by_cases hall : ∀ x ∈ Set.Ioo 0 c, f'' x ≤ 0
  · have hanti : AntitoneOn f' (Set.Ioc 0 c) := antitoneOn_of_deriv_nonpos (convex_Ioc 0 c)
      (fun x hx ↦ (hdiff' x ⟨hx.1, lt_of_le_of_lt hx.2 hcM⟩).continuousAt.continuousWithinAt)
      (fun x hx ↦ by
        rw [interior_Ioc] at hx
        exact (hdiff' x ⟨hx.1, lt_trans hx.2 hcM⟩).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        rw [interior_Ioc] at hx; rw [(hdiff' x ⟨hx.1, lt_trans hx.2 hcM⟩).deriv]; exact hall x hx
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope f f' hc0
      (hcont.mono fun x hx ↦ ⟨hx.1, hx.2.trans hcM.le⟩)
      (fun x hx ↦ hdiff x ⟨hx.1, lt_trans hx.2 hcM⟩)
    have hf'ξ_pos : 0 < f' ξ := by rw [hξ_eq, hf0, sub_zero, sub_zero]; exact div_pos hc_pos hc0
    have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), f' ξ ≤ (x - 0)⁻¹ • (f x - f 0) := by
      filter_upwards [Ioo_mem_nhdsGT hξ_mem.1] with x hx
      obtain ⟨ζ, hζ, hζ_eq⟩ := exists_hasDerivAt_eq_slope f f' hx.1
        (hcont.mono fun y hy ↦ ⟨hy.1, hy.2.trans (lt_trans hx.2 (lt_trans hξ_mem.2 hcM)).le⟩)
        (fun y hy ↦ hdiff y ⟨hy.1, lt_trans hy.2 (lt_trans hx.2 (lt_trans hξ_mem.2 hcM))⟩)
      rw [sub_zero] at hζ_eq; rw [sub_zero, smul_eq_mul, inv_mul_eq_div, ← hζ_eq]
      exact hanti ⟨hζ.1, (lt_trans hζ.2 (lt_trans hx.2 hξ_mem.2)).le⟩ ⟨hξ_mem.1, hξ_mem.2.le⟩
        (lt_trans hζ.2 hx.2).le
    have htend' : Tendsto (fun x ↦ (x - 0)⁻¹ • (f x - f 0)) (𝓝[>] 0) (𝓝 0) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp hf'0).mono_left
        (nhdsWithin_mono 0 fun x hx ↦ by simp [Set.mem_Ioi.mp hx])
    linarith [ge_of_tendsto htend' hev]
  · push Not at hall; obtain ⟨x₀, hx₀_mem, hx₀_pos⟩ := hall
    have hmono' : MonotoneOn f' (Set.Ico c M) := monotoneOn_of_deriv_nonneg (convex_Ico c M)
      (fun y hy ↦ (hdiff' y ⟨lt_of_lt_of_le hc0 hy.1, hy.2⟩).continuousAt.continuousWithinAt)
      (fun y hy ↦ by
        rw [interior_Ico] at hy
        exact (hdiff' y ⟨lt_trans hc0 hy.1, hy.2⟩).differentiableAt.differentiableWithinAt)
      fun y hy ↦ by
        rw [interior_Ico] at hy; rw [(hdiff' y ⟨lt_trans hc0 hy.1, hy.2⟩).deriv]
        exact hchange x₀ y ⟨hx₀_mem.1, lt_trans hx₀_mem.2 hcM⟩ ⟨lt_trans hc0 hy.1, hy.2⟩
          (lt_trans hx₀_mem.2 hy.1) hx₀_pos.le
    have hmono : MonotoneOn f (Set.Icc c M) := monotoneOn_of_deriv_nonneg (convex_Icc c M)
      (hcont.mono fun y hy ↦ ⟨hc0.le.trans hy.1, hy.2⟩)
      (fun y hy ↦ by
        rw [interior_Icc] at hy
        exact (hdiff y ⟨lt_trans hc0 hy.1, hy.2⟩).differentiableAt.differentiableWithinAt)
      fun y hy ↦ by
        rw [interior_Icc] at hy; rw [(hdiff y ⟨lt_trans hc0 hy.1, hy.2⟩).deriv, ← hf'c]
        exact hmono' ⟨le_rfl, hcM⟩ ⟨hy.1.le, hy.2⟩ hy.1.le
    linarith [hmono ⟨le_rfl, hcM.le⟩ ⟨hcM.le, le_rfl⟩ hcM.le]

private lemma hasDerivAt_klZeroReal {a b θ : ℝ}
    (h11 : 0 < a * b + θ) (h1m : 0 < a * (1 - b) - θ) (hm1 : 0 < (1 - a) * b - θ)
    (hmm : 0 < (1 - a) * (1 - b) + θ) (hab0 : 0 < a * b) (ha1b : 0 < a * (1 - b))
    (h1ab : 0 < (1 - a) * b) (h1a1b : 0 < (1 - a) * (1 - b)) :
    HasDerivAt (klZeroReal a b)
      (Real.log ((a * b + θ) / (a * b)) - Real.log ((a * (1 - b) - θ) / (a * (1 - b))) -
        Real.log (((1 - a) * b - θ) / ((1 - a) * b)) +
        Real.log (((1 - a) * (1 - b) + θ) / ((1 - a) * (1 - b)))) θ := by
  have hterm (c d s : ℝ) (hd : 0 < d) (hcd : 0 < c + s * θ) :
      HasDerivAt (fun t ↦ (c + s * t) * Real.log ((c + s * t) / d))
        (s * Real.log ((c + s * θ) / d) + s) θ := by
    have hlin : HasDerivAt (fun t : ℝ ↦ c + s * t) s θ :=
      ((hasDerivAt_const θ c).fun_add ((hasDerivAt_id θ).const_mul s)).congr_deriv (by ring)
    exact (hlin.fun_mul ((hlin.div_const d).log (div_pos hcd hd).ne')).congr_deriv
      (by field_simp [hcd.ne', hd.ne'])
  have t1 := hterm (a * b) (a * b) 1 hab0 (by simpa using h11)
  have t2 := hterm (a * (1 - b)) (a * (1 - b)) (-1) ha1b (by simpa [sub_eq_add_neg] using h1m)
  have t3 := hterm ((1 - a) * b) ((1 - a) * b) (-1) h1ab (by simpa [sub_eq_add_neg] using hm1)
  have t4 := hterm ((1 - a) * (1 - b)) ((1 - a) * (1 - b)) 1 h1a1b (by simpa using hmm)
  have heq : (fun t ↦ (a * b + 1 * t) * Real.log ((a * b + 1 * t) / (a * b)) +
      (a * (1 - b) + -1 * t) * Real.log ((a * (1 - b) + -1 * t) / (a * (1 - b))) +
      ((1 - a) * b + -1 * t) * Real.log (((1 - a) * b + -1 * t) / ((1 - a) * b)) +
      ((1 - a) * (1 - b) + 1 * t) *
        Real.log (((1 - a) * (1 - b) + 1 * t) / ((1 - a) * (1 - b)))) = klZeroReal a b := by
    ext t; dsimp [klZeroReal]; simp only [one_mul, neg_mul, ← sub_eq_add_neg]
  refine (heq ▸ (((t1.fun_add t2).fun_add t3).fun_add t4)).congr_deriv ?_
  simp only [one_mul, neg_mul, ← sub_eq_add_neg]; ring

private lemma continuous_klZeroReal {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) : Continuous (klZeroReal a b) := by
  have ⟨h1a, h1b⟩ : 0 < 1 - a ∧ 0 < 1 - b := ⟨sub_pos.mpr ha1, sub_pos.mpr hb1⟩
  have hterm (c d s : ℝ) (hd : 0 < d) :
      Continuous (fun t ↦ (c + s * t) * Real.log ((c + s * t) / d)) := by
    rw [show (fun t ↦ (c + s * t) * Real.log ((c + s * t) / d)) =
        fun t ↦ -Real.negMulLog (c + s * t) - (c + s * t) * Real.log d by
      ext t; by_cases h : c + s * t = 0
      · simp [h, Real.negMulLog]
      · rw [Real.log_div h hd.ne', Real.negMulLog]; ring]
    exact (Real.continuous_negMulLog.comp (by fun_prop)).neg.sub (by fun_prop)
  rw [show klZeroReal a b = fun t ↦
      (a * b + 1 * t) * Real.log ((a * b + 1 * t) / (a * b)) +
      (a * (1 - b) + -1 * t) * Real.log ((a * (1 - b) + -1 * t) / (a * (1 - b))) +
      ((1 - a) * b + -1 * t) * Real.log (((1 - a) * b + -1 * t) / ((1 - a) * b)) +
      ((1 - a) * (1 - b) + 1 * t) *
        Real.log (((1 - a) * (1 - b) + 1 * t) / ((1 - a) * (1 - b))) by
    ext t; dsimp [klZeroReal]; simp only [one_mul, neg_mul, ← sub_eq_add_neg]]
  exact (((hterm _ _ 1 (mul_pos ha0 hb0)).add (hterm _ _ (-1) (mul_pos ha0 h1b))).add
    (hterm _ _ (-1) (mul_pos h1a hb0))).add (hterm _ _ 1 (mul_pos h1a h1b))

private lemma klZeroReal_second_deriv_poly_id (u rx s : ℝ) :
    (((1 - s) * rx ^ 2 * u) * (u * (1 - s * rx ^ 2)) * (rx ^ 2 * u * (u + s)) +
      (1 + s * rx ^ 2 * u) * (u * (1 - s * rx ^ 2)) * (rx ^ 2 * u * (u + s)) +
      (1 + s * rx ^ 2 * u) * ((1 - s) * rx ^ 2 * u) * (rx ^ 2 * u * (u + s)) +
      (1 + s * rx ^ 2 * u) * ((1 - s) * rx ^ 2 * u) * (u * (1 - s * rx ^ 2))) *
        (u ^ 2 * rx ^ 2 * ((1 + rx) ^ 2 - 4 * s ^ 2 * rx ^ 2)) -
      4 * ((1 + u) * (1 + rx ^ 2 * u)) *
        ((1 + s * rx ^ 2 * u) * ((1 - s) * rx ^ 2 * u) * (u * (1 - s * rx ^ 2)) *
          (rx ^ 2 * u * (u + s))) =
      rx ^ 4 * u ^ 3 * ((1 + u) * (1 + rx ^ 2 * u)) *
        ((u * (rx - 1) * (rx + 3)) * (1 - s) ^ 3 +
          (-(4 * (1 - u * rx) ^ 2 + u * (1 - rx) * (7 * rx + 5))) * (1 - s) ^ 2 * s +
          ((rx - 1) * ((2 * rx * u - 1) ^ 2 * (1 + rx) +
            u * (1 - rx) * (1 + rx ^ 2) + 3 * (1 + rx))) * (1 - s) * s ^ 2 +
          (u * (rx - 1) ^ 2 * (rx + 1) * (3 * rx + 1)) * s ^ 3) := by ring

private lemma klZeroReal_second_deriv_sign_change {a b : ℝ}
    (ha0 : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ∀ x y, x ∈ Set.Ioo 0 (a * (1 - b)) → y ∈ Set.Ioo 0 (a * (1 - b)) → x < y →
      (1 / (a * b + x) + 1 / (a * (1 - b) - x) + 1 / ((1 - a) * b - x) +
        1 / ((1 - a) * (1 - b) + x) -
        (2 / (Real.sqrt (a * (1 - a) * b * (1 - b)) + a * (1 - b))) ^ 2 /
          (1 - (2 / (Real.sqrt (a * (1 - a) * b * (1 - b)) + a * (1 - b))) ^ 2 * x ^ 2) ≥ 0) →
      1 / (a * b + y) + 1 / (a * (1 - b) - y) + 1 / ((1 - a) * b - y) +
        1 / ((1 - a) * (1 - b) + y) -
        (2 / (Real.sqrt (a * (1 - a) * b * (1 - b)) + a * (1 - b))) ^ 2 /
          (1 - (2 / (Real.sqrt (a * (1 - a) * b * (1 - b)) + a * (1 - b))) ^ 2 * y ^ 2) ≥ 0 := by
  have ⟨h1a, hb0, h1b⟩ : 0 < 1 - a ∧ 0 < b ∧ 0 < 1 - b := ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨U, hU_def⟩ : ∃ U : ℝ, U = a * (1 - b) := ⟨_, rfl⟩; rw [← hU_def]
  have hU0 : 0 < U := hU_def ▸ mul_pos ha0 h1b
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = 2 / (Real.sqrt (a * (1 - a) * b * (1 - b)) + U) := ⟨_, rfl⟩
  rw [← hc_def]; obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = (1 - a) / a := ⟨_, rfl⟩
  obtain ⟨v, hv_def⟩ : ∃ v : ℝ, v = (1 - b) / b := ⟨_, rfl⟩
  have hu0 : 0 < u := hu_def ▸ div_pos h1a ha0; have hv0 : 0 < v := hv_def ▸ div_pos h1b hb0
  have hvu : v ≤ u := by rw [hu_def, hv_def, div_le_div_iff₀ hb0 ha0]; nlinarith
  obtain ⟨rx, hrx_def⟩ : ∃ rx : ℝ, rx = Real.sqrt (v / u) := ⟨_, rfl⟩
  have hrx0 : 0 < rx := hrx_def ▸ Real.sqrt_pos.mpr (div_pos hv0 hu0)
  have hrx1 : rx ≤ 1 := by rw [hrx_def, Real.sqrt_le_one, div_le_one hu0]; exact hvu
  have h1u : 1 + u ≠ 0 := by positivity
  have h1r : 1 + rx ^ 2 * u ≠ 0 := by positivity
  have h1rx : 1 + rx ≠ 0 := by positivity
  have hv_eq : v = rx ^ 2 * u := by
    rw [hrx_def, Real.sq_sqrt (div_nonneg hv0.le hu0.le), div_mul_cancel₀ _ hu0.ne']
  have ha_eq : a = 1 / (1 + u) := by rw [hu_def]; field_simp [ha0.ne']; ring
  have hb_eq : b = 1 / (1 + rx ^ 2 * u) := by rw [← hv_eq, hv_def]; field_simp [hb0.ne']; ring
  obtain ⟨Dab, hDab_def⟩ : ∃ Dab : ℝ, Dab = (1 + u) * (1 + rx ^ 2 * u) := ⟨_, rfl⟩
  have hDab : 0 < Dab := hDab_def ▸ by positivity
  have hU_eq : U = rx ^ 2 * u / Dab := by
    rw [hU_def, hDab_def, ha_eq, hb_eq]; field_simp [h1u, h1r]; ring
  have hS_eq : Real.sqrt (a * (1 - a) * b * (1 - b)) = rx * u / Dab := by
    rw [hDab_def, ha_eq, hb_eq,
      show 1 / (1 + u) * (1 - 1 / (1 + u)) * (1 / (1 + rx ^ 2 * u)) * (1 - 1 / (1 + rx ^ 2 * u)) =
        (rx * u / ((1 + u) * (1 + rx ^ 2 * u))) ^ 2 by field_simp [h1u, h1r]; ring,
      Real.sqrt_sq (by positivity)]
  have hc_eq : c = 2 * Dab / (u * rx * (1 + rx)) := by
    rw [hc_def, hS_eq, hU_eq]; field_simp [hu0.ne', hrx0.ne', hDab.ne', h1rx]
  obtain ⟨d3, hd3⟩ : ∃ d3 : ℝ, d3 = u * (rx - 1) * (rx + 3) := ⟨_, rfl⟩
  obtain ⟨d2, hd2⟩ : ∃ d2 : ℝ, d2 = -(4 * (1 - u * rx) ^ 2 + u * (1 - rx) * (7 * rx + 5)) :=
    ⟨_, rfl⟩
  obtain ⟨d1, hd1⟩ : ∃ d1 : ℝ, d1 = (rx - 1) * ((2 * rx * u - 1) ^ 2 * (1 + rx) +
    u * (1 - rx) * (1 + rx ^ 2) + 3 * (1 + rx)) := ⟨_, rfl⟩
  obtain ⟨d0, hd0⟩ : ∃ d0 : ℝ, d0 = u * (rx - 1) ^ 2 * (rx + 1) * (3 * rx + 1) := ⟨_, rfl⟩
  have hd3_np : d3 ≤ 0 := hd3 ▸ mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hu0.le (by linarith)) (by linarith)
  have hd2_np : d2 ≤ 0 := hd2 ▸ neg_nonpos.mpr
    (add_nonneg (by positivity) (mul_nonneg (mul_nonneg hu0.le (by linarith)) (by linarith)))
  have hd1_np : d1 ≤ 0 := hd1 ▸ mul_nonpos_of_nonpos_of_nonneg (by linarith)
    (add_nonneg (add_nonneg (by positivity) (mul_nonneg (mul_nonneg hu0.le (by linarith))
      (by positivity))) (by positivity))
  have hrx2_le : rx ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hrx0.le hrx1 2
  have hsign (t : ℝ) (ht : t ∈ Set.Ioo 0 U) :
      (1 / (a * b + t) + 1 / (U - t) + 1 / ((1 - a) * b - t) +
        1 / ((1 - a) * (1 - b) + t) - c ^ 2 / (1 - c ^ 2 * t ^ 2) ≥ 0) ↔
      0 ≤ d3 * ((1 - t / U) / (t / U)) ^ 3 + d2 * ((1 - t / U) / (t / U)) ^ 2 +
        d1 * ((1 - t / U) / (t / U)) + d0 := by
    obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = t / U := ⟨_, rfl⟩; rw [← hs_def]
    have hs0 : 0 < s := hs_def ▸ div_pos ht.1 hU0
    have hs1 : s < 1 := hs_def ▸ (div_lt_one hU0).mpr ht.2
    have h1s : 0 < 1 - s := sub_pos.mpr hs1
    have ht_eq : t = s * U := by rw [hs_def, div_mul_cancel₀ t hU0.ne']
    obtain ⟨q1, hq1_d⟩ : ∃ q1 : ℝ, q1 = 1 + s * rx ^ 2 * u := ⟨_, rfl⟩
    obtain ⟨q2, hq2_d⟩ : ∃ q2 : ℝ, q2 = (1 - s) * rx ^ 2 * u := ⟨_, rfl⟩
    obtain ⟨q3, hq3_d⟩ : ∃ q3 : ℝ, q3 = u * (1 - s * rx ^ 2) := ⟨_, rfl⟩
    obtain ⟨q4, hq4_d⟩ : ∃ q4 : ℝ, q4 = rx ^ 2 * u * (u + s) := ⟨_, rfl⟩
    obtain ⟨q5, hq5_d⟩ : ∃ q5 : ℝ, q5 = u ^ 2 * rx ^ 2 * ((1 + rx) ^ 2 - 4 * s ^ 2 * rx ^ 2) :=
      ⟨_, rfl⟩
    have ⟨hq1, hq2, hq4⟩ : 0 < q1 ∧ 0 < q2 ∧ 0 < q4 :=
      ⟨hq1_d ▸ by positivity, hq2_d ▸ by positivity, hq4_d ▸ by positivity⟩
    have hq3 : 0 < q3 :=
      hq3_d ▸ mul_pos hu0 (sub_pos.mpr (lt_of_le_of_lt (mul_le_of_le_one_right hs0.le hrx2_le) hs1))
    have hsq_lt : 4 * s ^ 2 * rx ^ 2 < (1 + rx) ^ 2 := by
      rw [show 4 * s ^ 2 * rx ^ 2 = (2 * s * rx) ^ 2 by ring]
      exact pow_lt_pow_left₀ (by linarith [mul_lt_mul_of_pos_right hs1 hrx0])
        (by positivity) (by decide)
    have hq5 : 0 < q5 := hq5_d ▸ mul_pos (by positivity) (sub_pos.mpr hsq_lt)
    have hp1 : a * b + t = q1 / Dab := by
      rw [ht_eq, hU_eq, ha_eq, hb_eq, hq1_d, hDab_def]; field_simp [h1u, h1r]
    have hp2 : U - t = q2 / Dab := by
      rw [ht_eq, show U - s * U = (1 - s) * U by ring, hU_eq, hq2_d]; ring
    have hp3 : (1 - a) * b - t = q3 / Dab := by
      rw [ht_eq, hU_eq, ha_eq, hb_eq, hq3_d, hDab_def]; field_simp [h1u, h1r]; ring
    have hp4 : (1 - a) * (1 - b) + t = q4 / Dab := by
      rw [ht_eq, hU_eq, ha_eq, hb_eq, hq4_d, hDab_def]; field_simp [h1u, h1r]; ring
    have hct_eq : c * t = 2 * s * rx / (1 + rx) := by
      rw [ht_eq, hc_eq, hU_eq]; field_simp [hu0.ne', hrx0.ne', hDab.ne', h1rx]
    have hp5 : c ^ 2 / (1 - c ^ 2 * t ^ 2) = 4 * Dab ^ 2 / q5 := by
      rw [show c ^ 2 * t ^ 2 = (c * t) ^ 2 by ring, hct_eq, hc_eq, hq5_d]
      have h1ct2 : 1 - (2 * s * rx / (1 + rx)) ^ 2 ≠ 0 := by
        rw [div_pow, sub_ne_zero]; intro h
        linarith [(div_eq_one_iff_eq (by positivity)).mp h.symm,
          show (2 * s * rx) ^ 2 = 4 * s ^ 2 * rx ^ 2 by ring]
      field_simp [hu0.ne', hrx0.ne', h1rx, h1ct2, (hq5_d ▸ hq5).ne']; ring
    have hden_pos : 0 < q1 * q2 * q3 * q4 * q5 := by positivity
    have hfac_pos : 0 < Dab * rx ^ 4 * u ^ 3 * Dab * s ^ 3 := by positivity
    have hid_g : (1 / (a * b + t) + 1 / (U - t) + 1 / ((1 - a) * b - t) +
        1 / ((1 - a) * (1 - b) + t) - c ^ 2 / (1 - c ^ 2 * t ^ 2)) * (q1 * q2 * q3 * q4 * q5) =
        (Dab * rx ^ 4 * u ^ 3 * Dab * s ^ 3) *
          (d3 * ((1 - s) / s) ^ 3 + d2 * ((1 - s) / s) ^ 2 + d1 * ((1 - s) / s) + d0) := by
      have hstep1 : (1 / (a * b + t) + 1 / (U - t) + 1 / ((1 - a) * b - t) +
          1 / ((1 - a) * (1 - b) + t) - c ^ 2 / (1 - c ^ 2 * t ^ 2)) * (q1 * q2 * q3 * q4 * q5) =
          Dab * ((q2 * q3 * q4 + q1 * q3 * q4 + q1 * q2 * q4 + q1 * q2 * q3) * q5 -
            4 * Dab * (q1 * q2 * q3 * q4)) := by
        rw [hp1, hp2, hp3, hp4, hp5]
        field_simp [hq1.ne', hq2.ne', hq3.ne', hq4.ne', hq5.ne', hDab.ne']
      have hstep2 : (q2 * q3 * q4 + q1 * q3 * q4 + q1 * q2 * q4 + q1 * q2 * q3) * q5 -
          4 * Dab * (q1 * q2 * q3 * q4) = rx ^ 4 * u ^ 3 * Dab *
            (d3 * (1 - s) ^ 3 + d2 * (1 - s) ^ 2 * s + d1 * (1 - s) * s ^ 2 + d0 * s ^ 3) := by
        rw [hq1_d, hq2_d, hq3_d, hq4_d, hq5_d, hDab_def, hd3, hd2, hd1, hd0]
        exact klZeroReal_second_deriv_poly_id u rx s
      have hstep3 : d3 * (1 - s) ^ 3 + d2 * (1 - s) ^ 2 * s + d1 * (1 - s) * s ^ 2 + d0 * s ^ 3 =
          s ^ 3 * (d3 * ((1 - s) / s) ^ 3 + d2 * ((1 - s) / s) ^ 2 + d1 * ((1 - s) / s) + d0) := by
        field_simp [hs0.ne']
      rw [hstep1, hstep2, hstep3]; ring
    exact ⟨fun h ↦ nonneg_of_mul_nonneg_right (hid_g ▸ mul_nonneg h hden_pos.le) hfac_pos,
      fun h ↦ nonneg_of_mul_nonneg_left (hid_g.symm ▸ mul_nonneg hfac_pos.le h) hden_pos⟩
  intro x y hx hy hxy hgx; rw [hsign x hx] at hgx; rw [hsign y hy]
  obtain ⟨wx, hwx⟩ : ∃ wx : ℝ, wx = (1 - x / U) / (x / U) := ⟨_, rfl⟩
  obtain ⟨wy, hwy_d⟩ : ∃ wy : ℝ, wy = (1 - y / U) / (y / U) := ⟨_, rfl⟩
  rw [← hwx] at hgx; rw [← hwy_d]
  have hwy : 0 < wy := hwy_d ▸ div_pos (sub_pos.mpr ((div_lt_one hU0).mpr hy.2)) (div_pos hy.1 hU0)
  have hwy_le : wy ≤ wx := by
    rw [show wy = U / y - 1 by rw [hwy_d]; field_simp [hy.1.ne', hU0.ne'],
      show wx = U / x - 1 by rw [hwx]; field_simp [hx.1.ne', hU0.ne']]
    linarith [div_le_div_of_nonneg_left hU0.le hx.1 hxy.le]
  linarith only [hgx, mul_le_mul_of_nonpos_left hwy_le hd1_np,
    mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hwy.le hwy_le 2) hd2_np,
    mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hwy.le hwy_le 3) hd3_np]

private lemma klZeroReal_le_rhs_pos {a b θ : ℝ}
    (ha0 : 0 < a) (hab : a ≤ b) (hb : b < 1) (hθ0 : 0 ≤ θ) (hθU : θ ≤ a * (1 - b)) :
    klZeroReal a b θ ≤
      rhsEntropy (2 * θ / (Real.sqrt (a * (1 - a) * b * (1 - b)) + a * (1 - b))) := by
  set S := Real.sqrt (a * (1 - a) * b * (1 - b)); set U := a * (1 - b)
  have ⟨h1a, hb0, h1b⟩ : 0 < 1 - a ∧ 0 < b ∧ 0 < 1 - b := ⟨by linarith, by linarith, by linarith⟩
  have ⟨hU0, hS0⟩ : 0 < U ∧ 0 < S := ⟨mul_pos ha0 h1b, Real.sqrt_pos.mpr (by positivity)⟩
  have hU_le_S : U ≤ S := by
    rw [← Real.sqrt_sq hU0.le]; dsimp [S, U]; exact Real.sqrt_le_sqrt (by nlinarith)
  set c : ℝ := 2 / (S + U); have hc0 : 0 < c := div_pos (by norm_num) (by linarith)
  have hcU_le : c * U ≤ 1 := by
    dsimp [c]; rw [div_mul_eq_mul_div, div_le_one (by linarith)]; linarith
  let g : ℝ → ℝ := fun t ↦ klZeroReal a b t - rhsEntropy (c * t)
  let g' : ℝ → ℝ := fun t ↦
    (Real.log ((a * b + t) / (a * b)) - Real.log ((a * (1 - b) - t) / (a * (1 - b))) -
      Real.log (((1 - a) * b - t) / ((1 - a) * b)) +
      Real.log (((1 - a) * (1 - b) + t) / ((1 - a) * (1 - b)))) -
    c * ((Real.log (1 + c * t) - Real.log (1 - c * t)) / 2)
  let g'' : ℝ → ℝ := fun t ↦ 1 / (a * b + t) + 1 / (a * (1 - b) - t) +
    1 / ((1 - a) * b - t) + 1 / ((1 - a) * (1 - b) + t) - c ^ 2 / (1 - c ^ 2 * t ^ 2)
  have hpos (t : ℝ) (ht : t ∈ Set.Ioo 0 U) :
      0 < a * b + t ∧ 0 < a * (1 - b) - t ∧ 0 < (1 - a) * b - t ∧ 0 < (1 - a) * (1 - b) + t ∧
        c * t < 1 ∧ 0 < 1 - c ^ 2 * t ^ 2 := by
    have hct : c * t < 1 := lt_of_lt_of_le (mul_lt_mul_of_pos_left ht.2 hc0) hcU_le
    exact ⟨by nlinarith [ht.1], by linarith [ht.2], by nlinarith [ht.2], by nlinarith [ht.1],
      hct, by nlinarith [mul_pos hc0 ht.1]⟩
  have hdiff : ∀ t ∈ Set.Ioo 0 U, HasDerivAt g (g' t) t := fun t ht ↦ by
    obtain ⟨h11, h1m, hm1, hmm, hct, _⟩ := hpos t ht
    have hkl := hasDerivAt_klZeroReal h11 h1m hm1 hmm (mul_pos ha0 hb0) (mul_pos ha0 h1b)
      (mul_pos h1a hb0) (mul_pos h1a h1b)
    have hrhs := (hasDerivAt_rhsEntropy (by nlinarith [hc0, ht.1]) hct).comp t
      ((hasDerivAt_id t).const_mul c)
    exact (hkl.fun_sub hrhs).congr_deriv (by dsimp [g']; ring)
  have hdiff' : ∀ t ∈ Set.Ioo 0 U, HasDerivAt g' (g'' t) t := fun t ht ↦ by
    obtain ⟨h11, h1m, hm1, hmm, hct, h1c2⟩ := hpos t ht
    have hid : HasDerivAt (fun y : ℝ ↦ y) 1 t := hasDerivAt_id t
    have hlog_lin (A B s : ℝ) (hB : 0 < B) (hAB : 0 < A + s * t) :
        HasDerivAt (fun y ↦ Real.log ((A + s * y) / B)) (s / (A + s * t)) t :=
      ((((hasDerivAt_const t A).fun_add (hid.const_mul s)).div_const B).log
        (div_pos hAB hB).ne').congr_deriv (by field_simp [hAB.ne', hB.ne']; ring)
    have l1 := hlog_lin (a * b) (a * b) 1 (mul_pos ha0 hb0) (by simpa using h11)
    have l2 := hlog_lin (a * (1 - b)) (a * (1 - b)) (-1) (mul_pos ha0 h1b)
      (by simpa [sub_eq_add_neg] using h1m)
    have l3 := hlog_lin ((1 - a) * b) ((1 - a) * b) (-1) (mul_pos h1a hb0)
      (by simpa [sub_eq_add_neg] using hm1)
    have l4 := hlog_lin ((1 - a) * (1 - b)) ((1 - a) * (1 - b)) 1 (mul_pos h1a h1b)
      (by simpa using hmm)
    have ⟨h1ct, h1ct'⟩ : 0 < 1 + c * t ∧ 0 < 1 - c * t := ⟨by nlinarith [hc0, ht.1], by linarith⟩
    have l5 := (((hasDerivAt_const t (1 : ℝ)).fun_add (hid.const_mul c)).log h1ct.ne').congr_deriv
      (show (0 + c * 1) / (1 + c * t) = c / (1 + c * t) by ring)
    have l6 := (((hasDerivAt_const t (1 : ℝ)).fun_sub (hid.const_mul c)).log h1ct'.ne').congr_deriv
      (show (0 - c * 1) / (1 - c * t) = -c / (1 - c * t) by ring)
    have hEq : (fun y ↦ (Real.log ((a * b + 1 * y) / (a * b)) -
        Real.log ((a * (1 - b) + -1 * y) / (a * (1 - b))) -
        Real.log (((1 - a) * b + -1 * y) / ((1 - a) * b)) +
        Real.log (((1 - a) * (1 - b) + 1 * y) / ((1 - a) * (1 - b)))) -
        c * ((Real.log (1 + c * y) - Real.log (1 - c * y)) / 2)) = g' := by
      ext y; dsimp [g']; simp only [one_mul, neg_mul, ← sub_eq_add_neg]
    refine (hEq ▸ (((l1.fun_sub l2).fun_sub l3).fun_add l4).fun_sub
      (((l5.fun_sub l6).div_const 2).const_mul c)).congr_deriv ?_
    dsimp [g'']
    have hrat : c * ((c / (1 + c * t) - -c / (1 - c * t)) / 2) = c ^ 2 / (1 - c ^ 2 * t ^ 2) := by
      field_simp [h1ct.ne', h1ct'.ne', h1c2.ne']; ring
    linear_combination -hrat
  have hg0 : g 0 = 0 := by
    simp only [g, klZeroReal, rhsEntropy, add_zero, sub_zero, mul_zero]
    rw [div_self (mul_pos ha0 hb0).ne', div_self (mul_pos ha0 h1b).ne',
      div_self (mul_pos h1a hb0).ne', div_self (mul_pos h1a h1b).ne',
      Real.log_one, mul_zero, show (1 : ℝ) / 2 = 2⁻¹ by norm_num, Real.binEntropy_two_inv]; ring
  have hgU : g U ≤ 0 := by
    dsimp [g]; rw [show c * U = 2 * U / (S + U) by dsimp [c]; ring]
    linarith [klZeroReal_upper_endpoint_le ha0 hab hb]
  have hg'0 : HasDerivWithinAt g 0 (Set.Ici 0) 0 := by
    have hkl0 := hasDerivAt_klZeroReal (a := a) (b := b) (θ := 0)
      (by simpa using mul_pos ha0 hb0) (by simpa using mul_pos ha0 h1b)
      (by simpa using mul_pos h1a hb0) (by simpa using mul_pos h1a h1b)
      (mul_pos ha0 hb0) (mul_pos ha0 h1b) (mul_pos h1a hb0) (mul_pos h1a h1b)
    have hrhs0 := (hasDerivAt_rhsEntropy (t := c * 0) (by simp) (by simp)).comp 0
      (((hasDerivAt_id (0 : ℝ)).const_mul c).congr_deriv (mul_one c))
    refine ((hkl0.fun_sub hrhs0).congr_deriv ?_).hasDerivWithinAt
    simp [div_self (mul_pos ha0 hb0).ne', div_self (mul_pos ha0 h1b).ne',
      div_self (mul_pos h1a hb0).ne', div_self (mul_pos h1a h1b).ne']
  have hcont : ContinuousOn g (Set.Icc 0 U) :=
    (continuous_klZeroReal ha0 (by linarith) hb0 hb).continuousOn.sub
      (continuous_const.sub (Real.binEntropy_continuous.comp (by fun_prop))).continuousOn
  have hle := nonpos_of_single_sign_change_second_deriv hU0 hcont hdiff hdiff' hg0 hgU hg'0
    (klZeroReal_second_deriv_sign_change ha0 hab hb) θ ⟨hθ0, hθU⟩
  dsimp only [g, c] at hle; rw [show 2 / (S + U) * θ = 2 * θ / (S + U) by ring] at hle; linarith

/-- When $\rho_1 = 0$, the relaxed KL divergence against the product distribution
$P_{UV, \bm{a}, \bm{b}, \bm{z}, 0}$ does not exceed $\ln 2 - h((1 + \rho_0) / 2)$. -/
theorem klDiv_relaxedJointMeasure_zero_right_le {n : ℕ}
    {P N : Finset (Finset (Fin n))} (hP : ∀ S ∈ P, S.Nonempty) (hN : ∀ S ∈ N, S.Nonempty)
    {a b : ℝ} (ha : 1 / 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    {z : Finset (Fin n) → ℝ} (hz : z ∈ relaxedCoeffSet P N a b)
    {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1) :
    klDiv (relaxedJointMeasure a b (relaxedTheta P N z ρ₀)) (relaxedJointMeasure a b 0) ≤
      ENNReal.ofReal (Real.log 2 - Real.binEntropy ((1 + ρ₀) / 2)) := by
  have hr_symm : Real.log 2 - Real.binEntropy ((1 + ρ₀) / 2) = rhsEntropy |ρ₀| := by
    dsimp [rhsEntropy]; rcases le_or_gt 0 ρ₀ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, ← Real.binEntropy_one_sub ((1 + ρ₀) / 2),
        show 1 - (1 + ρ₀) / 2 = (1 + -ρ₀) / 2 by ring]
  rw [hr_symm]; rcases eq_or_lt_of_le hb with rfl | hb_lt
  · have hθ : relaxedTheta P N z ρ₀ = 0 := by have := hz.2.2.1 ρ₀ hρ₀; linarith
    rw [hθ, klDiv_self]; exact bot_le
  · have hrange := relaxedTheta_range_from_feasible hP hN hz hρ₀
    set S := Real.sqrt (a * (1 - a) * b * (1 - b)); set U := a * (1 - b)
    set L := (1 - a) * (1 - b); set θ := relaxedTheta P N z ρ₀
    have ⟨hθ_lo, hθ_hi⟩ := hz.2.2.1 ρ₀ hρ₀
    rw [klDiv_relaxedJointMeasure_zero_eq_ofReal ha hab hb_lt hθ_lo hθ_hi]
    refine ENNReal.ofReal_le_ofReal ?_
    have ⟨ha0, h1a, hb0, h1b⟩ : 0 < a ∧ 0 < 1 - a ∧ 0 < b ∧ 0 < 1 - b :=
      ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hS0 : 0 < S := Real.sqrt_pos.mpr (by positivity)
    have hr_mem : |ρ₀| ∈ Set.Icc (0 : ℝ) 1 := ⟨abs_nonneg ρ₀, abs_le.mpr hρ₀⟩
    rcases le_or_gt 0 θ with hθ_nn | hθ_neg
    · have hSU : 0 < S + U := add_pos hS0 (mul_pos ha0 h1b)
      have hθ_r : 2 * θ / (S + U) ≤ |ρ₀| := by rw [div_le_iff₀ hSU]; linarith [hrange.2]
      exact (klZeroReal_le_rhs_pos ha0 hab hb_lt hθ_nn hθ_hi).trans
        (monotoneOn_rhsEntropy ⟨div_nonneg (by linarith) hSU.le, hθ_r.trans hr_mem.2⟩ hr_mem hθ_r)
    · have hSL : 0 < S + L := add_pos hS0 (mul_pos h1a h1b)
      have hθ_r : 2 * (-θ) / (S + L) ≤ |ρ₀| := by rw [div_le_iff₀ hSL]; linarith [hrange.1]
      have hS_sym : Real.sqrt ((1 - a) * (1 - (1 - a)) * b * (1 - b)) = S := by
        dsimp [S]; congr 1; ring
      have hneg := klZeroReal_le_rhs_pos (a := 1 - a) (b := b) (θ := -θ) h1a (by linarith) hb_lt
        (by linarith) (by linarith)
      rw [klZeroReal_one_sub_left, neg_neg, hS_sym] at hneg; exact hneg.trans
        (monotoneOn_rhsEntropy ⟨div_nonneg (by linarith) hSL.le, hθ_r.trans hr_mem.2⟩ hr_mem hθ_r)

/-- Supremum form of the $\rho_1 = 0$ bound on the relaxed optimization problem:
$\sup_{\bm{z} \in \mathcal{Z}(\mathcal{P}, \mathcal{N}, \bm{a}, \bm{b})}
D(P_{UV, \bm{a}, \bm{b}, \bm{z}, \rho_0} \,\|\, P_{UV, \bm{a}, \bm{b}, \bm{z}, 0}) \le
\ln 2 - h((1 + \rho_0) / 2)$. -/
theorem sSup_klDiv_relaxedJointMeasure_zero_right_le {n : ℕ}
    {P N : Finset (Finset (Fin n))} (hP : ∀ S ∈ P, S.Nonempty) (hN : ∀ S ∈ N, S.Nonempty)
    {a b : ℝ} (ha : 1 / 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1) :
    sSup ((fun z : Finset (Fin n) → ℝ ↦
      klDiv (relaxedJointMeasure a b (relaxedTheta P N z ρ₀))
        (relaxedJointMeasure a b (relaxedTheta P N z 0))) '' relaxedCoeffSet P N a b) ≤
      ENNReal.ofReal (Real.log 2 - Real.binEntropy ((1 + ρ₀) / 2)) :=
  sSup_le fun _ ⟨z, hz, h⟩ ↦ by
    rw [← h]; dsimp only; rw [relaxedTheta_zero hP hN z]
    exact klDiv_relaxedJointMeasure_zero_right_le hP hN ha hab hb hz hρ₀
end IndependenceReference

end Papers.arxiv_2607_28162
