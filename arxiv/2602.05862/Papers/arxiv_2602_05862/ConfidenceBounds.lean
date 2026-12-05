module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohan Hore, Rina Foygel Barber,
   "Distribution-free certificate of similarity between distributions with blurred total
   variation distance", arXiv:2602.05862 (v3), https://arxiv.org/abs/2602.05862. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05862.EmpiricalConvergence
public import Papers.arxiv_2602_05862.Estimators

import PaperLib.Probability.Concentration.BoundedDifferences
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Fixed-Bandwidth Distribution-Free Confidence Bounds

This module proves the fixed-bandwidth McDiarmid confidence bounds
(`thm:naive_confidence_bounds`) of `arXiv:2602.05862v3`, together with shared product-space
coordinate-update and split-sample bounded-difference lemmas reused for Monte Carlo bounds.

## Main declarations

- `Papers.«arxiv-2602.05862».thm_naive_confidence_bounds_ucb`,
  `Papers.«arxiv-2602.05862».thm_naive_confidence_bounds_lcb`,
  `Papers.«arxiv-2602.05862».thm_naive_confidence_bounds`

## Source correspondence

- `main.tex` (`arXiv:2602.05862v3`):
  - `\label{thm:naive_confidence_bounds}` (`main.tex:376-387`, proof `main.tex:1204-1269`):
    `thm_naive_confidence_bounds_ucb`, `thm_naive_confidence_bounds_lcb`,
    `thm_naive_confidence_bounds`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2602_05862

section CommonHelpers

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

theorem sumPi_update_inl {E : Type*} [MeasurableSpace E] {n m : ℕ}
    (z : Fin n ⊕ Fin m → E) (i : Fin n) (w : E) :
    MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m ↦ E) (Function.update z (.inl i) w) =
      (Function.update ((MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ E) z).1) i w,
        (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ E) z).2) := by
  ext k <;> simp only [MeasurableEquiv.coe_sumPiEquivProdPi, Equiv.sumPiEquivProdPi_apply,
    Function.update_apply]
  · by_cases hki : k = i
    · subst hki; simp
    · simp [hki]
  · simp

theorem sumPi_update_inr {E : Type*} [MeasurableSpace E] {n m : ℕ}
    (z : Fin n ⊕ Fin m → E) (j : Fin m) (w : E) :
    MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m ↦ E) (Function.update z (.inr j) w) =
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ E) z).1,
        Function.update ((MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ E) z).2) j w) := by
  ext k <;> simp only [MeasurableEquiv.coe_sumPiEquivProdPi, Equiv.sumPiEquivProdPi_apply,
    Function.update_apply]
  · simp
  · by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]

theorem abs_blurredTvDist_emp_update_left {d n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d))
    (i : Fin n) (w : EuclideanSpace ℝ (Fin d)) :
    |blurredTvDist (empMeasure (Function.update x i w)) (empMeasure y) ψ h -
        blurredTvDist (empMeasure x) (empMeasure y) ψ h| ≤ (n : ℝ)⁻¹ := by
  have := isProbabilityMeasure_empMeasure hn x
  have := isProbabilityMeasure_empMeasure hn (Function.update x i w)
  have := isProbabilityMeasure_empMeasure hm y
  have h1 := blurredTvDist_triangle (empMeasure (Function.update x i w))
    (empMeasure x) (empMeasure y) hψ h
  have h2 := blurredTvDist_triangle (empMeasure x)
    (empMeasure (Function.update x i w)) (empMeasure y) hψ h
  rw [blurredTvDist_comm (empMeasure x) (empMeasure (Function.update x i w))] at h2
  have hupd := blurredTvDist_empMeasure_update_le hn x i w hψ hh
  rw [abs_sub_le_iff]
  exact ⟨by linarith, by linarith⟩

theorem abs_blurredTvDist_emp_update_right {d n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d))
    (j : Fin m) (w : EuclideanSpace ℝ (Fin d)) :
    |blurredTvDist (empMeasure x) (empMeasure (Function.update y j w)) ψ h -
        blurredTvDist (empMeasure x) (empMeasure y) ψ h| ≤ (m : ℝ)⁻¹ := by
  rw [blurredTvDist_comm (empMeasure x) (empMeasure (Function.update y j w)),
    blurredTvDist_comm (empMeasure x) (empMeasure y)]
  exact abs_blurredTvDist_emp_update_left hm hn hψ hh y x j w

theorem abs_blurredTvDist_splitEmp_update_exact {d k : ℕ} (hk : 2 ≤ k)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h)
    (x : Fin k → EuclideanSpace ℝ (Fin d)) (i : Fin k) (w : EuclideanSpace ℝ (Fin d)) :
    |blurredTvDist (splitEmpMeasure1 (Function.update x i w))
        (splitEmpMeasure2 (Function.update x i w)) ψ h -
      blurredTvDist (splitEmpMeasure1 x) (splitEmpMeasure2 x) ψ h| ≤
      if i.1 < k / 2 then ((k / 2 : ℕ) : ℝ)⁻¹ else ((k - k / 2 : ℕ) : ℝ)⁻¹ := by
  have hk1 : 1 ≤ k / 2 := Nat.div_pos hk two_pos
  have hk2 : 1 ≤ k - k / 2 := by omega
  by_cases hi : i.1 < k / 2
  · simp only [hi, ↓reduceIte]
    rw [splitEmpMeasure1_update_of_lt x hi w, splitEmpMeasure2_update_of_lt x hi w,
      splitEmpMeasure1_def, splitEmpMeasure2_def]
    exact abs_blurredTvDist_emp_update_left hk1 hk2 hψ hh
      (fun j : Fin (k / 2) ↦ x ⟨j.1, lt_of_lt_of_le j.2 (Nat.div_le_self k 2)⟩)
      (fun j : Fin (k - k / 2) ↦
        x ⟨k / 2 + j.1, by have := j.2; have := Nat.div_le_self k 2; omega⟩)
      ⟨i.1, hi⟩ w
  · have hi' : k / 2 ≤ i.1 := Nat.le_of_not_lt hi
    simp only [hi, ↓reduceIte]
    rw [splitEmpMeasure1_update_of_le x hi' w, splitEmpMeasure2_update_of_le x hi' w,
      splitEmpMeasure1_def, splitEmpMeasure2_def]
    exact abs_blurredTvDist_emp_update_right hk1 hk2 hψ hh
      (fun j : Fin (k / 2) ↦ x ⟨j.1, lt_of_lt_of_le j.2 (Nat.div_le_self k 2)⟩)
      (fun j : Fin (k - k / 2) ↦
        x ⟨k / 2 + j.1, by have := j.2; have := Nat.div_le_self k 2; omega⟩)
      ⟨i.1 - k / 2, by have := i.2; omega⟩ w

/-- Split-sample McDiarmid variance sum
`(n/2)(n⁻¹ + (n/2)⁻¹)^2 + (n - n/2)(n⁻¹ + (n - n/2)⁻¹)^2`. -/
def splitC2Sum (n : ℕ) : ℝ :=
  (n / 2 : ℕ) * ((n : ℝ)⁻¹ + ((n / 2 : ℕ) : ℝ)⁻¹) ^ 2 +
    (n - n / 2 : ℕ) * ((n : ℝ)⁻¹ + ((n - n / 2 : ℕ) : ℝ)⁻¹) ^ 2

theorem splitC2Sum_def (n : ℕ) :
    splitC2Sum n =
      (n / 2 : ℕ) * ((n : ℝ)⁻¹ + ((n / 2 : ℕ) : ℝ)⁻¹) ^ 2 +
        (n - n / 2 : ℕ) * ((n : ℝ)⁻¹ + ((n - n / 2 : ℕ) : ℝ)⁻¹) ^ 2 := by
  rfl

theorem splitC2Sum_pos {n : ℕ} (hn : 2 ≤ n) : 0 < splitC2Sum n := by
  have hn1 : 1 ≤ n / 2 := Nat.div_pos hn two_pos
  have h1 : (0 : ℝ) < (n / 2 : ℕ) := Nat.cast_pos.2 hn1
  have h2 : (0 : ℝ) < (n : ℝ)⁻¹ + ((n / 2 : ℕ) : ℝ)⁻¹ := by positivity
  have h3 : (0 : ℝ) ≤ (n - n / 2 : ℕ) * ((n : ℝ)⁻¹ + ((n - n / 2 : ℕ) : ℝ)⁻¹) ^ 2 := by
    positivity
  rw [splitC2Sum_def]
  linarith [mul_pos h1 (sq_pos_of_pos h2)]

theorem sum_fin_splitC2 (k : ℕ) :
    (∑ i : Fin k, ((k : ℝ)⁻¹ +
      (if i.1 < k / 2 then ((k / 2 : ℕ) : ℝ)⁻¹ else ((k - k / 2 : ℕ) : ℝ)⁻¹)) ^ 2) =
      splitC2Sum k := by
  let e_split : Fin (k / 2) ⊕ Fin (k - k / 2) ≃ Fin k :=
    { toFun := Sum.elim (fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 (Nat.div_le_self k 2)⟩)
        (fun j ↦ ⟨k / 2 + j.1, by have := j.2; have := Nat.div_le_self k 2; omega⟩)
      invFun := fun i ↦ if h : i.1 < k / 2 then Sum.inl ⟨i.1, h⟩
        else Sum.inr ⟨i.1 - k / 2, by have := i.2; omega⟩
      left_inv := fun s ↦ by
        rcases s with i | j
        · simp [i.2]
        · simp [show ¬ k / 2 + j.1 < k / 2 by omega]
      right_inv := fun i ↦ by
        by_cases hi : i.1 < k / 2
        · simp [hi]
        · simp only [hi, ↓reduceDIte, Sum.elim_inr, Fin.ext_iff]; omega }
  rw [← Equiv.sum_comp e_split, Fintype.sum_sum_type]
  have h1 : (∑ i : Fin (k / 2), ((k : ℝ)⁻¹ + (if (e_split (.inl i)).1 < k / 2
      then ((k / 2 : ℕ) : ℝ)⁻¹ else ((k - k / 2 : ℕ) : ℝ)⁻¹)) ^ 2) =
      (k / 2 : ℕ) * ((k : ℝ)⁻¹ + ((k / 2 : ℕ) : ℝ)⁻¹) ^ 2 := by
    have hcond (i : Fin (k / 2)) : (e_split (.inl i)).1 < k / 2 := i.2
    simp [hcond]
  have h2 : (∑ j : Fin (k - k / 2), ((k : ℝ)⁻¹ + (if (e_split (.inr j)).1 < k / 2
      then ((k / 2 : ℕ) : ℝ)⁻¹ else ((k - k / 2 : ℕ) : ℝ)⁻¹)) ^ 2) =
      (k - k / 2 : ℕ) * ((k : ℝ)⁻¹ + ((k - k / 2 : ℕ) : ℝ)⁻¹) ^ 2 := by
    have hcond (j : Fin (k - k / 2)) : ¬ (e_split (.inr j)).1 < k / 2 := by
      change ¬ (k / 2 + j.1 < k / 2); omega
    simp [hcond]
  rw [h1, h2, ← splitC2Sum_def]

theorem nine_div_sub_splitC2Sum_of_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    9 / (n : ℝ) ^ 2 ≤ 9 / ((n - 1 : ℕ) : ℝ) - splitC2Sum n := by
  rcases hodd with ⟨k, rfl⟩
  have hk1 : 1 ≤ k := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  have hsub : 2 * k + 1 - k = k + 1 := by omega
  have hpred : (2 * k + 1) - 1 = 2 * k := by omega
  set rk : ℝ := (k : ℝ)
  have hrk : 1 ≤ rk := Nat.one_le_cast.2 hk1
  have hrk0 : 0 < rk := by linarith
  have heq : 9 / ((2 * k + 1 - 1 : ℕ) : ℝ) - splitC2Sum (2 * k + 1) -
      9 / ((2 * k + 1 : ℕ) : ℝ) ^ 2 =
      (5 * rk + 7) / (2 * rk * (rk + 1) * (2 * rk + 1) ^ 2) := by
    rw [hpred, splitC2Sum_def, hdiv, hsub]
    push_cast
    change 9 / (2 * rk) -
        (rk * ((2 * rk + 1)⁻¹ + rk⁻¹) ^ 2 + (rk + 1) * ((2 * rk + 1)⁻¹ + (rk + 1)⁻¹) ^ 2) -
        9 / (2 * rk + 1) ^ 2 =
      (5 * rk + 7) / (2 * rk * (rk + 1) * (2 * rk + 1) ^ 2)
    field_simp [hrk0.ne', (by linarith : rk + 1 ≠ 0), (by linarith : 2 * rk + 1 ≠ 0)]
    ring
  have hnn : 0 ≤ (5 * rk + 7) / (2 * rk * (rk + 1) * (2 * rk + 1) ^ 2) := by positivity
  linarith

theorem splitC2Sum_le_nine_div {n : ℕ} (hn : 2 ≤ n) :
    splitC2Sum n ≤ 9 / ((n - 1 : ℕ) : ℝ) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | hodd
  · have hk1 : 1 ≤ k := by omega
    have hdiv : (k + k) / 2 = k := by omega
    have hsub : k + k - k = k := by omega
    have hpred : (k + k) - 1 = 2 * k - 1 := by omega
    set rk : ℝ := (k : ℝ)
    have hrk : 1 ≤ rk := Nat.one_le_cast.2 hk1
    have h2k_eq : splitC2Sum (k + k) = 9 / (2 * rk) := by
      rw [splitC2Sum_def, hdiv, hsub]
      push_cast
      change rk * ((rk + rk)⁻¹ + rk⁻¹) ^ 2 + rk * ((rk + rk)⁻¹ + rk⁻¹) ^ 2 = 9 / (2 * rk)
      field_simp [(by linarith : rk ≠ 0)]
      ring
    have hcast : ((k + k - 1 : ℕ) : ℝ) = 2 * rk - 1 := by
      rw [hpred]
      have h2k : 1 ≤ 2 * k := by omega
      rw [Nat.cast_sub h2k]
      push_cast; rfl
    rw [h2k_eq, hcast]
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  · have hodd' := nine_div_sub_splitC2Sum_of_odd hn hodd
    have hpos : (0 : ℝ) ≤ 9 / (n : ℝ) ^ 2 := by positivity
    linarith

private lemma exp_neg_two_mul_epsTerm_sq {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Real.exp (-2 * epsTerm n m α ^ 2 / ((n : ℝ)⁻¹ + (m : ℝ)⁻¹)) = α := by
  have hsum_pos : 0 < (n : ℝ)⁻¹ + (m : ℝ)⁻¹ := by
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
    positivity
  have hlog : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hα0).2 hα1.le)
  have hsq : epsTerm n m α ^ 2 = Real.log (1 / α) / 2 * ((n : ℝ)⁻¹ + (m : ℝ)⁻¹) := by
    rw [epsTerm_def, Real.sq_sqrt (mul_nonneg (div_nonneg hlog zero_le_two) hsum_pos.le)]
  rw [hsq]
  have heq : -2 * (Real.log (1 / α) / 2 * ((n : ℝ)⁻¹ + (m : ℝ)⁻¹)) / ((n : ℝ)⁻¹ + (m : ℝ)⁻¹) =
      -Real.log (1 / α) := by
    field_simp [hsum_pos.ne']
  rw [heq, Real.exp_neg, Real.exp_log (one_div_pos.2 hα0), one_div, inv_inv]

end CommonHelpers

/-! ### Fixed-Bandwidth Confidence Bounds (`thm:naive_confidence_bounds`) -/

section NaiveBounds

/-- **Theorem (`thm:naive_confidence_bounds`, UCB part)**: `naiveUCB` is a fixed-bandwidth `DF-UCB`
at level `1 - α` for all `d ≥ 0`, `n, m ≥ 1`, `h > 0`, `α ∈ (0, 1)`. -/
theorem thm_naive_confidence_bounds_ucb {d n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h α : ℝ} (hh : 0 < h)
    (hα0 : 0 < α) (hα1 : α < 1) :
    IsDFUCB (n := n) (m := m) (fun P Q ↦ blurredTvDist P Q ψ h) α
      (fun z ↦ naiveUCB ψ h α z.1.1 z.1.2) := by
  refine isDFUCB_of_deterministic (n := n) (m := m) (fun P Q ↦ blurredTvDist P Q ψ h) α
    (fun p ↦ naiveUCB ψ h α p.1 p.2) fun P Q _ _ ↦ ?_
  let E := Euc d
  let μ : Fin n ⊕ Fin m → Measure E := Sum.elim (fun _ ↦ P) (fun _ ↦ Q)
  have hμ_prob : ∀ k, IsProbabilityMeasure (μ k) := by
    rintro (_ | _) <;> [exact ‹IsProbabilityMeasure P›; exact ‹IsProbabilityMeasure Q›]
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m ↦ E)
  have hmp : MeasurePreserving e (Measure.pi μ) (twoSampleLaw n m P Q) := by
    rw [twoSampleLaw_def, iidLaw_def, iidLaw_def]
    exact measurePreserving_sumPiEquivProdPi μ
  let F : (Fin n → E) × (Fin m → E) → ℝ := fun p ↦
    blurredTvDist (empMeasure p.1) (empMeasure p.2) ψ h
  let f : (Fin n ⊕ Fin m → E) → ℝ := fun z ↦ F (e z)
  have hF_meas : Measurable F := measurable_blurredTvDist_emp hn hm hψ hh
  have hf_meas : Measurable f := hF_meas.comp e.measurable
  let c : Fin n ⊕ Fin m → ℝ := Sum.elim (fun _ ↦ (n : ℝ)⁻¹) (fun _ ↦ (m : ℝ)⁻¹)
  have hbd : HasBoundedDifferences f c := by
    refine hasBoundedDifferences_iff_update.2 fun k z w ↦ ?_
    rcases k with i | j
    · dsimp only [f, F, c]; rw [sumPi_update_inl, Sum.elim_inl]
      exact abs_blurredTvDist_emp_update_left hn hm hψ hh (e z).1 (e z).2 i w
    · dsimp only [f, F, c]; rw [sumPi_update_inr, Sum.elim_inr]
      exact abs_blurredTvDist_emp_update_right hn hm hψ hh (e z).1 (e z).2 j w
  have hcsum : (∑ k : Fin n ⊕ Fin m, c k ^ 2) = (n : ℝ)⁻¹ + (m : ℝ)⁻¹ := by
    simp only [c, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp [hn0, hm0]
  have htail := hbd.measureReal_sub_integral_le_neg_le μ hf_meas (epsTerm_nonneg n m α)
  rw [hcsum, exp_neg_two_mul_epsTerm_sq hn hm hα0 hα1] at htail
  have hE : blurredTvDist P Q ψ h ≤ ∫ z, f z ∂Measure.pi μ := by
    dsimp only [f]
    rw [hmp.integral_comp' F]
    exact blurredTvDist_le_integral_emp hn hm P Q hψ hh
  let S : Set ((Fin n → E) × (Fin m → E)) :=
    {p | blurredTvDist P Q ψ h ≤ naiveUCB ψ h α p.1 p.2}
  have hS_eq : S = {p | blurredTvDist P Q ψ h ≤ F p + epsTerm n m α} := by
    ext p; simp only [S, naiveUCB_def, Set.mem_ofPred_eq]; rfl
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]; exact measurableSet_le measurable_const (hF_meas.add measurable_const)
  have hcompl_sub : e ⁻¹' Sᶜ ⊆ {z | f z - ∫ y, f y ∂Measure.pi μ ≤ -epsTerm n m α} := by
    intro z hz
    simp only [S, naiveUCB_def, Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
      at hz ⊢
    change F (e z) + epsTerm n m α < blurredTvDist P Q ψ h at hz
    dsimp only [f]
    linarith
  have hcompl_le : (twoSampleLaw n m P Q).real Sᶜ ≤ α := by
    rw [← hmp.measureReal_preimage hS_meas.compl.nullMeasurableSet]
    exact (measureReal_mono hcompl_sub).trans htail
  rw [measureReal_compl hS_meas, probReal_univ] at hcompl_le
  linarith

/-- **Theorem (`thm:naive_confidence_bounds`, LCB part)**: `naiveLCB` is a fixed-bandwidth `DF-LCB`
at level `1 - α` for all `d ≥ 0`, `n, m ≥ 1`, `h > 0`, `α ∈ (0, 1)`. -/
theorem thm_naive_confidence_bounds_lcb {d n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h α : ℝ} (hh : 0 < h)
    (hα0 : 0 < α) (hα1 : α < 1) :
    IsDFLCB (n := n) (m := m) (fun P Q ↦ blurredTvDist P Q ψ h) α
      (fun z ↦ naiveLCB ψ h α z.1.1 z.1.2) := by
  refine isDFLCB_of_deterministic (n := n) (m := m) (fun P Q ↦ blurredTvDist P Q ψ h) α
    (fun p ↦ naiveLCB ψ h α p.1 p.2) fun P Q _ _ ↦ ?_
  by_cases h2 : 2 ≤ n ∧ 2 ≤ m
  swap
  · have huniv : {p : (Fin n → Euc d) × (Fin m → Euc d) |
        naiveLCB ψ h α p.1 p.2 ≤ blurredTvDist P Q ψ h} = Set.univ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, naiveLCB_def, h2, ↓reduceIte]
      exact blurredTvDist_nonneg
    rw [huniv, probReal_univ]; linarith
  rcases h2 with ⟨hn2, hm2⟩
  let E := Euc d
  let μ : Fin n ⊕ Fin m → Measure E := Sum.elim (fun _ ↦ P) (fun _ ↦ Q)
  have hμ_prob : ∀ k, IsProbabilityMeasure (μ k) := by
    rintro (_ | _) <;> [exact ‹IsProbabilityMeasure P›; exact ‹IsProbabilityMeasure Q›]
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m ↦ E)
  have hmp : MeasurePreserving e (Measure.pi μ) (twoSampleLaw n m P Q) := by
    rw [twoSampleLaw_def, iidLaw_def, iidLaw_def]
    exact measurePreserving_sumPiEquivProdPi μ
  let G : (Fin n → E) × (Fin m → E) → ℝ := fun p ↦
    blurredTvDist (empMeasure p.1) (empMeasure p.2) ψ h -
      blurredTvDist (splitEmpMeasure1 p.1) (splitEmpMeasure2 p.1) ψ h -
      blurredTvDist (splitEmpMeasure1 p.2) (splitEmpMeasure2 p.2) ψ h
  have hG_meas : Measurable G :=
    ((measurable_blurredTvDist_emp hn hm hψ hh).sub
      ((measurable_blurredTvDist_splitEmp hn2 hψ hh).comp measurable_fst)).sub
      ((measurable_blurredTvDist_splitEmp hm2 hψ hh).comp measurable_snd)
  let f : (Fin n ⊕ Fin m → E) → ℝ := fun z ↦ G (e z)
  have hf_meas : Measurable f := hG_meas.comp e.measurable
  let c : Fin n ⊕ Fin m → ℝ := Sum.elim
    (fun i : Fin n ↦ (n : ℝ)⁻¹ +
      if i.1 < n / 2 then ((n / 2 : ℕ) : ℝ)⁻¹ else ((n - n / 2 : ℕ) : ℝ)⁻¹)
    (fun j : Fin m ↦ (m : ℝ)⁻¹ +
      if j.1 < m / 2 then ((m / 2 : ℕ) : ℝ)⁻¹ else ((m - m / 2 : ℕ) : ℝ)⁻¹)
  have hbd : HasBoundedDifferences f c := by
    refine hasBoundedDifferences_iff_update.2 fun k z w ↦ ?_
    rcases k with i | j
    · dsimp only [f, c]; rw [sumPi_update_inl, Sum.elim_inl]
      have h1 := abs_blurredTvDist_emp_update_left hn hm hψ hh (e z).1 (e z).2 i w
      have h2 := abs_blurredTvDist_splitEmp_update_exact hn2 hψ hh (e z).1 i w
      have hsub : G (Function.update (e z).1 i w, (e z).2) - G (e z) =
          (blurredTvDist (empMeasure (Function.update (e z).1 i w))
              (empMeasure (e z).2) ψ h -
            blurredTvDist (empMeasure (e z).1) (empMeasure (e z).2) ψ h) -
          (blurredTvDist (splitEmpMeasure1 (Function.update (e z).1 i w))
              (splitEmpMeasure2 (Function.update (e z).1 i w)) ψ h -
            blurredTvDist (splitEmpMeasure1 (e z).1) (splitEmpMeasure2 (e z).1) ψ h) := by
        dsimp only [G]; ring
      rw [hsub]
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    · dsimp only [f, c]; rw [sumPi_update_inr, Sum.elim_inr]
      have h1 := abs_blurredTvDist_emp_update_right hn hm hψ hh (e z).1 (e z).2 j w
      have h2 := abs_blurredTvDist_splitEmp_update_exact hm2 hψ hh (e z).2 j w
      have hsub : G ((e z).1, Function.update (e z).2 j w) - G (e z) =
          (blurredTvDist (empMeasure (e z).1)
              (empMeasure (Function.update (e z).2 j w)) ψ h -
            blurredTvDist (empMeasure (e z).1) (empMeasure (e z).2) ψ h) -
          (blurredTvDist (splitEmpMeasure1 (Function.update (e z).2 j w))
              (splitEmpMeasure2 (Function.update (e z).2 j w)) ψ h -
            blurredTvDist (splitEmpMeasure1 (e z).2) (splitEmpMeasure2 (e z).2) ψ h) := by
        dsimp only [G]; ring
      rw [hsub]
      exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hcsum : ∑ k : Fin n ⊕ Fin m, c k ^ 2 = splitC2Sum n + splitC2Sum m := by
    simp only [c, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_fin_splitC2]
  have hcsum_pos : 0 < ∑ k : Fin n ⊕ Fin m, c k ^ 2 := by
    rw [hcsum]; exact add_pos (splitC2Sum_pos hn2) (splitC2Sum_pos hm2)
  have hcsum_le : ∑ k : Fin n ⊕ Fin m, c k ^ 2 ≤
      9 * (((n - 1 : ℕ) : ℝ)⁻¹ + ((m - 1 : ℕ) : ℝ)⁻¹) := by
    rw [hcsum]
    have h9 := add_le_add (splitC2Sum_le_nine_div hn2) (splitC2Sum_le_nine_div hm2)
    linarith [show 9 / ((n - 1 : ℕ) : ℝ) + 9 / ((m - 1 : ℕ) : ℝ) =
        9 * (((n - 1 : ℕ) : ℝ)⁻¹ + ((m - 1 : ℕ) : ℝ)⁻¹) by ring]
  have htail := hbd.measureReal_sub_integral_ge_le μ hf_meas
    (mul_nonneg zero_le_three (epsTerm_nonneg (n - 1) (m - 1) α))
  have hexp_le : Real.exp (-2 * (3 * epsTerm (n - 1) (m - 1) α) ^ 2 /
      ∑ k : Fin n ⊕ Fin m, c k ^ 2) ≤ α := by
    have hn1 : 1 ≤ n - 1 := by omega
    have hm1 : 1 ≤ m - 1 := by omega
    have hlog : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hα0).2 hα1.le)
    have hinv_pos : 0 < ((n - 1 : ℕ) : ℝ)⁻¹ + ((m - 1 : ℕ) : ℝ)⁻¹ := by
      have hnp : (0 : ℝ) < (n - 1 : ℕ) := Nat.cast_pos.2 hn1
      have hmp : (0 : ℝ) < (m - 1 : ℕ) := Nat.cast_pos.2 hm1
      positivity
    have hsq : (3 * epsTerm (n - 1) (m - 1) α) ^ 2 =
        (9 / 2 : ℝ) * Real.log (1 / α) * (((n - 1 : ℕ) : ℝ)⁻¹ + ((m - 1 : ℕ) : ℝ)⁻¹) := by
      rw [mul_pow, epsTerm_def, Real.sq_sqrt (mul_nonneg (div_nonneg hlog zero_le_two)
        hinv_pos.le)]
      ring
    have hlog_le : Real.log (1 / α) ≤ 2 * (3 * epsTerm (n - 1) (m - 1) α) ^ 2 /
        ∑ k : Fin n ⊕ Fin m, c k ^ 2 := by
      rw [hsq, le_div_iff₀ hcsum_pos]
      calc Real.log (1 / α) * ∑ k : Fin n ⊕ Fin m, c k ^ 2
          ≤ Real.log (1 / α) * (9 * (((n - 1 : ℕ) : ℝ)⁻¹ + ((m - 1 : ℕ) : ℝ)⁻¹)) :=
            mul_le_mul_of_nonneg_left hcsum_le hlog
        _ = 2 * ((9 / 2 : ℝ) * Real.log (1 / α) *
              (((n - 1 : ℕ) : ℝ)⁻¹ + ((m - 1 : ℕ) : ℝ)⁻¹)) := by ring
    calc Real.exp (-2 * (3 * epsTerm (n - 1) (m - 1) α) ^ 2 / ∑ k : Fin n ⊕ Fin m, c k ^ 2)
        = Real.exp (-(2 * (3 * epsTerm (n - 1) (m - 1) α) ^ 2 /
            ∑ k : Fin n ⊕ Fin m, c k ^ 2)) := by ring_nf
      _ ≤ Real.exp (-Real.log (1 / α)) := Real.exp_le_exp.2 (neg_le_neg hlog_le)
      _ = α := by rw [Real.exp_neg, Real.exp_log (one_div_pos.2 hα0), one_div, inv_inv]
  have htail_le : (Measure.pi μ).real
      {z | 3 * epsTerm (n - 1) (m - 1) α ≤ f z - ∫ y, f y ∂Measure.pi μ} ≤ α :=
    htail.trans hexp_le
  have hE : ∫ z, f z ∂Measure.pi μ ≤ blurredTvDist P Q ψ h := by
    dsimp only [f]
    rw [hmp.integral_comp' G]
    have hsplit_int : ∫ p : (Fin n → E) × (Fin m → E), G p ∂twoSampleLaw n m P Q =
        (∫ p : (Fin n → E) × (Fin m → E),
            blurredTvDist (empMeasure p.1) (empMeasure p.2) ψ h ∂twoSampleLaw n m P Q) -
          ((∫ x : Fin n → E,
              blurredTvDist (splitEmpMeasure1 x) (splitEmpMeasure2 x) ψ h ∂iidLaw n P) +
           (∫ y : Fin m → E,
              blurredTvDist (splitEmpMeasure1 y) (splitEmpMeasure2 y) ψ h ∂iidLaw m Q)) := by
      have h0 : Integrable (fun p : (Fin n → E) × (Fin m → E) ↦
          blurredTvDist (empMeasure p.1) (empMeasure p.2) ψ h) (twoSampleLaw n m P Q) :=
        Integrable.of_bound (measurable_blurredTvDist_emp hn hm hψ hh).aestronglyMeasurable 1
          (Eventually.of_forall fun p ↦ by
            have := isProbabilityMeasure_empMeasure hn p.1
            have := isProbabilityMeasure_empMeasure hm p.2
            rw [Real.norm_eq_abs, abs_of_nonneg blurredTvDist_nonneg]
            exact blurredTvDist_le_one _ _ hψ h)
      have h1 : Integrable (fun p : (Fin n → E) × (Fin m → E) ↦
          blurredTvDist (splitEmpMeasure1 p.1) (splitEmpMeasure2 p.1) ψ h)
          (twoSampleLaw n m P Q) :=
        Integrable.of_bound
          ((measurable_blurredTvDist_splitEmp hn2 hψ hh).comp measurable_fst).aestronglyMeasurable 1
          (Eventually.of_forall fun p ↦ by
            have := isProbabilityMeasure_splitEmpMeasure1 hn2 p.1
            have := isProbabilityMeasure_splitEmpMeasure2 hn2 p.1
            rw [Real.norm_eq_abs, abs_of_nonneg blurredTvDist_nonneg]
            exact blurredTvDist_le_one _ _ hψ h)
      have h2 : Integrable (fun p : (Fin n → E) × (Fin m → E) ↦
          blurredTvDist (splitEmpMeasure1 p.2) (splitEmpMeasure2 p.2) ψ h)
          (twoSampleLaw n m P Q) :=
        Integrable.of_bound
          ((measurable_blurredTvDist_splitEmp hm2 hψ hh).comp measurable_snd).aestronglyMeasurable 1
          (Eventually.of_forall fun p ↦ by
            have := isProbabilityMeasure_splitEmpMeasure1 hm2 p.2
            have := isProbabilityMeasure_splitEmpMeasure2 hm2 p.2
            rw [Real.norm_eq_abs, abs_of_nonneg blurredTvDist_nonneg]
            exact blurredTvDist_le_one _ _ hψ h)
      have hmp1 : MeasurePreserving Prod.fst (twoSampleLaw n m P Q) (iidLaw n P) :=
        ⟨measurable_fst, by simp [twoSampleLaw_def]⟩
      have hmp2 : MeasurePreserving Prod.snd (twoSampleLaw n m P Q) (iidLaw m Q) :=
        ⟨measurable_snd, by simp [twoSampleLaw_def]⟩
      have hs1 : ∫ p : (Fin n → E) × (Fin m → E), G p ∂twoSampleLaw n m P Q =
          (∫ p : (Fin n → E) × (Fin m → E),
            blurredTvDist (empMeasure p.1) (empMeasure p.2) ψ h -
              blurredTvDist (splitEmpMeasure1 p.1) (splitEmpMeasure2 p.1) ψ h
            ∂twoSampleLaw n m P Q) -
          (∫ p : (Fin n → E) × (Fin m → E),
            blurredTvDist (splitEmpMeasure1 p.2) (splitEmpMeasure2 p.2) ψ h
            ∂twoSampleLaw n m P Q) := by
        simpa only [G, Pi.sub_apply] using integral_sub (h0.sub h1) h2
      have hs2 : (∫ p : (Fin n → E) × (Fin m → E),
            blurredTvDist (empMeasure p.1) (empMeasure p.2) ψ h -
              blurredTvDist (splitEmpMeasure1 p.1) (splitEmpMeasure2 p.1) ψ h
            ∂twoSampleLaw n m P Q) =
          (∫ p : (Fin n → E) × (Fin m → E),
            blurredTvDist (empMeasure p.1) (empMeasure p.2) ψ h ∂twoSampleLaw n m P Q) -
          (∫ p : (Fin n → E) × (Fin m → E),
            blurredTvDist (splitEmpMeasure1 p.1) (splitEmpMeasure2 p.1) ψ h
            ∂twoSampleLaw n m P Q) := by
        simpa only [Pi.sub_apply] using integral_sub h0 h1
      have hi1 : ∫ p : (Fin n → E) × (Fin m → E),
          blurredTvDist (splitEmpMeasure1 p.1) (splitEmpMeasure2 p.1) ψ h
          ∂twoSampleLaw n m P Q =
          ∫ x : Fin n → E,
            blurredTvDist (splitEmpMeasure1 x) (splitEmpMeasure2 x) ψ h ∂iidLaw n P := by
        rw [← hmp1.map_eq, integral_map hmp1.measurable.aemeasurable
          (measurable_blurredTvDist_splitEmp hn2 hψ hh).aestronglyMeasurable]
      have hi2 : ∫ p : (Fin n → E) × (Fin m → E),
          blurredTvDist (splitEmpMeasure1 p.2) (splitEmpMeasure2 p.2) ψ h
          ∂twoSampleLaw n m P Q =
          ∫ y : Fin m → E,
            blurredTvDist (splitEmpMeasure1 y) (splitEmpMeasure2 y) ψ h ∂iidLaw m Q := by
        rw [← hmp2.map_eq, integral_map hmp2.measurable.aemeasurable
          (measurable_blurredTvDist_splitEmp hm2 hψ hh).aestronglyMeasurable]
      rw [hs1, hs2, hi1, hi2]
      ring
    rw [hsplit_int]
    linarith [integral_blurredTvDist_emp_le_add_split_of_two_le hn2 hm2 P Q hψ hh]
  let S : Set ((Fin n → E) × (Fin m → E)) :=
    {p | naiveLCB ψ h α p.1 p.2 ≤ blurredTvDist P Q ψ h}
  have hS_eq : S =
      {p | max (G p - 3 * epsTerm (n - 1) (m - 1) α) 0 ≤ blurredTvDist P Q ψ h} := by
    ext p; simp only [S, naiveLCB_def, hn2, hm2, and_self, ↓reduceIte, Set.mem_ofPred_eq]; rfl
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]
    exact measurableSet_le ((hG_meas.sub measurable_const).max measurable_const) measurable_const
  have hcompl_sub :
      e ⁻¹' Sᶜ ⊆ {z | 3 * epsTerm (n - 1) (m - 1) α ≤ f z - ∫ y, f y ∂Measure.pi μ} := by
    intro z hz
    simp only [S, naiveLCB_def, hn2, hm2, and_self, ↓reduceIte, Set.mem_preimage,
      Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hz ⊢
    rcases lt_max_iff.1 hz with hgt | hneg
    · change blurredTvDist P Q ψ h < G (e z) - 3 * epsTerm (n - 1) (m - 1) α at hgt
      dsimp only [f]
      linarith
    · exfalso; linarith [blurredTvDist_nonneg (P := P) (Q := Q) (ψ := ψ) (h := h)]
  have hcompl_le : (twoSampleLaw n m P Q).real Sᶜ ≤ α := by
    rw [← hmp.measureReal_preimage hS_meas.compl.nullMeasurableSet]
    exact (measureReal_mono hcompl_sub).trans htail_le
  rw [measureReal_compl hS_meas, probReal_univ] at hcompl_le
  linarith

/-- **Theorem (`thm:naive_confidence_bounds`)**: `naiveUCB` is a universal `DF-UCB` and `naiveLCB`
is a universal `DF-LCB` for `blurredTvDist`. -/
theorem thm_naive_confidence_bounds {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsKernel d ψ) {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α) (hα1 : α < 1) :
    IsUniversalDFUCB (fun P Q ↦ blurredTvDist P Q ψ h) α
        (fun n m z ↦ naiveUCB (n := n) (m := m) ψ h α z.1.1 z.1.2) ∧
      IsUniversalDFLCB (fun P Q ↦ blurredTvDist P Q ψ h) α
        (fun n m z ↦ naiveLCB (n := n) (m := m) ψ h α z.1.1 z.1.2) :=
  ⟨(isUniversalDFUCB_iff _ _ _).2 fun n m hn hm ↦
      thm_naive_confidence_bounds_ucb (n := n) (m := m) hn hm hψ hh hα0 hα1,
   (isUniversalDFLCB_iff _ _ _).2 fun n m hn hm ↦
      thm_naive_confidence_bounds_lcb (n := n) (m := m) hn hm hψ hh hα0 hα1⟩

end NaiveBounds

end Papers.arxiv_2602_05862
