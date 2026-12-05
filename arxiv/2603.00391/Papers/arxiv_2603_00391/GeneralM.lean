module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shulin Lyu, Yuanfei Lyu, "Hankel
   Determinant for a Perturbed Laguerre Weight with Pole Singularities and Generalized Painlevé
   III' Equation", arXiv:2603.00391 (v1), https://arxiv.org/abs/2603.00391. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00391.OrthogonalSystem
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# General-`m` Laurent Expansions, Difference Equations, Toda Equations, and `H_n`

Formalizes Section 6 of Lyu--Lyu (`arXiv:2603.00391v1`) for `perturbedWeight m α t` (`1 ≤ m`) on
`ValidParam m hm`: Laurent-coefficient uniqueness, Lemma 6.1, compatibility `(S_1)`/`(S_2')`
difference equations, parameter derivatives, Proposition 6.2 (general-`m` Toda-like equations),
and the logarithmic Hankel derivative `H_n(t)`.

## Main declarations

* `coeff_eq_zero_of_sum_zpow_eq_zero`, `coeff_eq_of_sum_zpow_eq`: Laurent uniqueness on `ℝ \ {0}`.
* `laurentCoeffR`, `laurentCoeffr`, `paperA_laurent_generalM`, `paperB_laurent_generalM`,
  `paperA_laurent_Icc_generalM`, `paperB_laurent_Icc_generalM`: Lemma 6.1 (`\eqref{An-m}`–
  `\eqref{Bn-m}`).
* `recAlpha_eq_generalM`, `s1_coeff_top_generalM`, `s1_coeff_mid_generalM`, `s1_step_generalM`:
  `(S_1)` difference equations (`\eqref{mS1eq1}`, `\eqref{mS1eq4}`, `\eqref{mS1eq2}`,
  `\eqref{mS1eq5}`).
* `recBeta_eq_sum_generalM`, `s2prime_z3_generalM`, `s2prime_mid_generalM`, `s2prime_m2_generalM`,
  `s2prime_high_generalM`, `s2prime_top_generalM`: `(S_2')` regimes (`2 ≤ ℓ ≤ 2m + 2`).
* `partialDeriv_log_normSq_generalM`, `partialDeriv_subleadingP_generalM`,
  `partialDeriv_log_recBeta_generalM`, `partialDeriv_recBeta_generalM`,
  `partialDeriv_recAlpha_generalM`: coordinate derivatives (`\eqref{Dhp-m}`–`\eqref{Dbtal-m}`).
* `eulerOp`, `todaOp`, `eulerOp_eulerOp_sub_eulerOp_eq_todaOp`, `toda_recAlpha_generalM`,
  `toda_log_recBeta_generalM`, `toda_secondOrder_log_recBeta_generalM`: Proposition 6.2.
* `logHankelDeriv`, `logHankelDeriv_eq_neg_sum_auxR`, `subleadingP_eq_neg_sum_auxR`,
  `subleadingP_eq_sum_auxr_sub_recBeta`, `logHankelDeriv_eq_subleadingP_add`,
  `contDiffOn_logHankelDeriv`, `partialDeriv_logHankelDeriv_generalM`,
  `recBeta_eq_eulerOp_logHankelDeriv`: `H_n(t)` identities (`\eqref{Hn-m}`–`\eqref{btHn-m}`).

## Source correspondence

`pLUEdoubletime.tex` (`arXiv:2603.00391v1`, Section 6, lines
1341–1498): Lemma 6.1 (`\eqref{An-m}`–`\eqref{Bn-m}`), Section 6.1 (`\eqref{mS1eq1}`–
`\eqref{S2'eq6-m}`), Section 6.2 (`\eqref{Dhp-m}`–`\eqref{Dbtal-m}`, Proposition 6.2,
`\eqref{Hn-m}`–`\eqref{btHn-m}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_00391

open Finset MeasureTheory Set
open scoped ContDiff Polynomial

/-! ### Laurent-expansion coefficient uniqueness -/

/-- If a finite negative-power sum `∑ k ∈ range N, c k / z ^ k` vanishes for all nonzero real `z`,
then every coefficient `c k` (`k < N`) is zero. -/
theorem coeff_eq_zero_of_sum_zpow_eq_zero {c : ℕ → ℝ} {N : ℕ}
    (h : ∀ z : ℝ, z ≠ 0 → ∑ k ∈ Finset.range N, c k / z ^ k = 0) :
    ∀ k < N, c k = 0 := by
  let P : ℝ[X] := ∑ k ∈ Finset.range N, Polynomial.C (c k) * Polynomial.X ^ k
  have hroot : ∀ u : ℝ, u ≠ 0 → P.eval u = 0 := by
    intro u hu
    have hev : P.eval u = ∑ k ∈ Finset.range N, c k / (u⁻¹) ^ k := by
      rw [← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [inv_pow]
    rw [hev]
    exact h u⁻¹ (inv_ne_zero hu)
  have hP0 : P = 0 := by
    by_contra hPne
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆ (P.roots.toFinset : Set ℝ) := fun u hu ↦ by
      simp [Multiset.mem_toFinset, Polynomial.mem_roots hPne, hroot u (ne_of_gt hu.1)]
    exact (Set.Ioo_infinite zero_lt_one) (P.roots.toFinset.finite_toSet.subset hsub)
  intro k hk
  have hcoeff : P.coeff k = 0 := by rw [hP0, Polynomial.coeff_zero]
  rw [← Polynomial.lcoeff_apply, map_sum] at hcoeff
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hcoeff
  rw [Finset.sum_ite_eq (Finset.range N) k, ite_eq_left (Finset.mem_range.mpr hk)] at hcoeff
  exact hcoeff

/-- Equality of two finite negative-power sums for all nonzero real `z` implies coefficientwise
equality on `k < N`. -/
theorem coeff_eq_of_sum_zpow_eq {a b : ℕ → ℝ} {N : ℕ}
    (h : ∀ z : ℝ, z ≠ 0 →
      ∑ k ∈ Finset.range N, a k / z ^ k = ∑ k ∈ Finset.range N, b k / z ^ k) :
    ∀ k < N, a k = b k := by
  have hdiff : ∀ z : ℝ, z ≠ 0 → ∑ k ∈ Finset.range N, (a k - b k) / z ^ k = 0 := by
    intro z hz
    simp_rw [sub_div]
    rw [Finset.sum_sub_distrib, h z hz, sub_self]
  intro k hk
  exact sub_eq_zero.mp (coeff_eq_zero_of_sum_zpow_eq_zero hdiff k hk)

/-! ### Lemma 6.1: Laurent expansions of `A_n(z)` and `B_n(z)` -/

/-- The `z^{-(d+2)}` Laurent coefficient of `paperA m α t n z` in Lemma 6.1 (`\eqref{An-m}`),
indexed by `d = ℓ - 2` (`0 ≤ d < m`). -/
noncomputable def laurentCoeffR (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (n d : ℕ) : ℝ :=
  ∑ i : Fin m, if h : i.1 + d < m then
    (((i : ℕ) + d + 1 : ℝ) * t ⟨i.1 + d, h⟩ / (((i : ℕ) + 1 : ℝ) * t i)) * auxR m α t n i
  else 0

theorem laurentCoeffR_def (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (n d : ℕ) :
    laurentCoeffR m α t n d =
      ∑ i : Fin m, if h : i.1 + d < m then
        (((i : ℕ) + d + 1 : ℝ) * t ⟨i.1 + d, h⟩ / (((i : ℕ) + 1 : ℝ) * t i)) * auxR m α t n i
      else 0 :=
  rfl

/-- The `z^{-(d+2)}` Laurent coefficient of `paperB m α t n z` in Lemma 6.1 (`\eqref{Bn-m}`),
indexed by `d = ℓ - 2` (`0 ≤ d < m`). -/
noncomputable def laurentCoeffr (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (n d : ℕ) : ℝ :=
  ∑ i : Fin m, if h : i.1 + d < m then
    (((i : ℕ) + d + 1 : ℝ) * t ⟨i.1 + d, h⟩ / (((i : ℕ) + 1 : ℝ) * t i)) * auxr m α t n i
  else 0

theorem laurentCoeffr_def (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (n d : ℕ) :
    laurentCoeffr m α t n d =
      ∑ i : Fin m, if h : i.1 + d < m then
        (((i : ℕ) + d + 1 : ℝ) * t ⟨i.1 + d, h⟩ / (((i : ℕ) + 1 : ℝ) * t i)) * auxr m α t n i
      else 0 :=
  rfl

/-- At `n = 0`, every Laurent coefficient `laurentCoeffr m α t 0 d` vanishes. -/
@[simp]
theorem laurentCoeffr_n_zero (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (d : ℕ) :
    laurentCoeffr m α t 0 d = 0 := by
  simp [laurentCoeffr_def]

private lemma shiftedSum_of_ge {m : ℕ} (t f : Fin m → ℝ) {d : ℕ} (hdm : m ≤ d) :
    (∑ i : Fin m, if h : i.1 + d < m then
      (((i : ℕ) + d + 1 : ℝ) * t ⟨i.1 + d, h⟩ / (((i : ℕ) + 1 : ℝ) * t i)) * f i
    else 0) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ dite_eq_right (by omega)

private lemma shiftedSum_zero {m : ℕ} {t : Fin m → ℝ} (ht_nz : ∀ i : Fin m, t i ≠ 0)
    (f : Fin m → ℝ) :
    (∑ i : Fin m, if h : i.1 + 0 < m then
      (((i : ℕ) + (0 : ℕ) + 1 : ℝ) * t ⟨i.1 + 0, h⟩ / (((i : ℕ) + 1 : ℝ) * t i)) * f i
    else 0) = ∑ i : Fin m, f i :=
  Finset.sum_congr rfl fun i _ ↦ by
    have hi : i.1 + 0 < m := by simp
    rw [dite_eq_left hi, show (⟨i.1 + 0, hi⟩ : Fin m) = i from Fin.ext (Nat.add_zero _),
      Nat.cast_zero, add_zero, div_self (mul_ne_zero (by positivity) (ht_nz i)), one_mul]

private lemma shiftedSum_last {m : ℕ} (hm : 1 ≤ m) (t f : Fin m → ℝ) :
    (∑ i : Fin m, if h : i.1 + (m - 1) < m then
      (((i : ℕ) + (m - 1 : ℕ) + 1 : ℝ) * t ⟨i.1 + (m - 1), h⟩ / (((i : ℕ) + 1 : ℝ) * t i)) *
        f i
    else 0) = ((m : ℝ) * t ⟨m - 1, Nat.sub_lt hm one_pos⟩ / t ⟨0, hm⟩) * f ⟨0, hm⟩ := by
  rw [Finset.sum_eq_single ⟨0, hm⟩]
  · have h0 : (0 : ℕ) + (m - 1) < m := by omega
    rw [dite_eq_left h0, show (⟨(0 : ℕ) + (m - 1), h0⟩ : Fin m) = ⟨m - 1, Nat.sub_lt hm one_pos⟩
      from Fin.ext (Nat.zero_add _)]
    have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by rw [Nat.cast_sub hm, Nat.cast_one]; ring
    simp [hm1]
  · exact fun i _ hi ↦ dite_eq_right (by have : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h); omega)
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- For `d ≥ m`, `laurentCoeffR m α t n d = 0`. -/
theorem laurentCoeffR_of_ge {m : ℕ} (α : ℝ) (t : Fin m → ℝ) (n : ℕ) {d : ℕ} (hdm : m ≤ d) :
    laurentCoeffR m α t n d = 0 := shiftedSum_of_ge t (auxR m α t n) hdm

/-- For `d ≥ m`, `laurentCoeffr m α t n d = 0`. -/
theorem laurentCoeffr_of_ge {m : ℕ} (α : ℝ) (t : Fin m → ℝ) (n : ℕ) {d : ℕ} (hdm : m ≤ d) :
    laurentCoeffr m α t n d = 0 := shiftedSum_of_ge t (auxr m α t n) hdm

/-- At `d = 0`, `laurentCoeffR m α t n 0 = ∑ i, auxR m α t n i` when all `t i ≠ 0`. -/
theorem laurentCoeffR_zero {m : ℕ} (α : ℝ) {t : Fin m → ℝ} (ht_nz : ∀ i : Fin m, t i ≠ 0) (n : ℕ) :
    laurentCoeffR m α t n 0 = ∑ i : Fin m, auxR m α t n i := shiftedSum_zero ht_nz (auxR m α t n)

/-- At `d = 0`, `laurentCoeffr m α t n 0 = ∑ i, auxr m α t n i` when all `t i ≠ 0`. -/
theorem laurentCoeffr_zero {m : ℕ} (α : ℝ) {t : Fin m → ℝ} (ht_nz : ∀ i : Fin m, t i ≠ 0) (n : ℕ) :
    laurentCoeffr m α t n 0 = ∑ i : Fin m, auxr m α t n i := shiftedSum_zero ht_nz (auxr m α t n)

/-- At `d = m - 1`, only `i = 0` contributes to `laurentCoeffR m α t n (m - 1)`. -/
theorem laurentCoeffR_last {m : ℕ} (hm : 1 ≤ m) (α : ℝ) (t : Fin m → ℝ) (n : ℕ) :
    laurentCoeffR m α t n (m - 1) =
      ((m : ℝ) * t ⟨m - 1, Nat.sub_lt hm one_pos⟩ / t ⟨0, hm⟩) * auxR m α t n ⟨0, hm⟩ :=
  shiftedSum_last hm t (auxR m α t n)

/-- At `d = m - 1`, only `i = 0` contributes to `laurentCoeffr m α t n (m - 1)`. -/
theorem laurentCoeffr_last {m : ℕ} (hm : 1 ≤ m) (α : ℝ) (t : Fin m → ℝ) (n : ℕ) :
    laurentCoeffr m α t n (m - 1) =
      ((m : ℝ) * t ⟨m - 1, Nat.sub_lt hm one_pos⟩ / t ⟨0, hm⟩) * auxr m α t n ⟨0, hm⟩ :=
  shiftedSum_last hm t (auxr m α t n)

/-! #### Internal division-free Laurent coefficients and kernel re-indexing -/

private def rawShifted (m : ℕ) (t g : Fin m → ℝ) (d : ℕ) : ℝ :=
  ∑ i : Fin m, if h : i.1 + d < m then (((i : ℕ) + d + 1 : ℝ) * t ⟨i.1 + d, h⟩) * g i else 0

private noncomputable def intR (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (n : ℕ) (i : Fin m) : ℝ :=
  (∫ y in Set.Ioi 0, ((monicPoly m α t n).eval y) ^ 2 * perturbedWeight m α t y /
      y ^ ((i : ℕ) + 1)) / normSq m α t n

private noncomputable def intr (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (n : ℕ) (i : Fin m) : ℝ :=
  if n = 0 then 0
  else (∫ y in Set.Ioi 0, (monicPoly m α t n).eval y * (monicPoly m α t (n - 1)).eval y *
      perturbedWeight m α t y / y ^ ((i : ℕ) + 1)) / normSq m α t (n - 1)

private lemma auxR_eq_mul_intR (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (n : ℕ) (i : Fin m) :
    auxR m α t n i = ((i : ℕ) + 1 : ℝ) * t i * intR m α t n i := by rw [auxR_def, intR]; ring

private lemma auxr_eq_mul_intr (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (n : ℕ) (i : Fin m) :
    auxr m α t n i = ((i : ℕ) + 1 : ℝ) * t i * intr m α t n i := by
  rw [auxr_def, intr]; split_ifs <;> ring

private lemma rawShifted_of_ge {m : ℕ} (t g : Fin m → ℝ) {d : ℕ} (hdm : m ≤ d) :
    rawShifted m t g d = 0 := Finset.sum_eq_zero fun _ _ ↦ dite_eq_right (by omega)

private lemma rawShifted_zero {m : ℕ} (t g : Fin m → ℝ) :
    rawShifted m t g 0 = ∑ i : Fin m, ((i : ℕ) + 1 : ℝ) * t i * g i :=
  Finset.sum_congr rfl fun i _ ↦ by
    have hi : i.1 + 0 < m := by simp
    rw [dite_eq_left hi, show (⟨i.1 + 0, hi⟩ : Fin m) = i from Fin.ext (Nat.add_zero _)]; simp

private lemma t_zero_mul_rawShifted_last {m : ℕ} (hm : 1 ≤ m) (t g : Fin m → ℝ) :
    t ⟨0, hm⟩ * rawShifted m t g (m - 1) =
      (m : ℝ) * t ⟨m - 1, Nat.sub_lt hm one_pos⟩ *
        ((((⟨0, hm⟩ : Fin m) : ℕ) + 1 : ℝ) * t ⟨0, hm⟩ * g ⟨0, hm⟩) := by
  unfold rawShifted
  rw [Finset.sum_eq_single ⟨0, hm⟩]
  · have h0 : (0 : ℕ) + (m - 1) < m := by omega
    rw [dite_eq_left h0, show (⟨(0 : ℕ) + (m - 1), h0⟩ : Fin m) = ⟨m - 1, Nat.sub_lt hm one_pos⟩
      from Fin.ext (Nat.zero_add _)]
    have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by rw [Nat.cast_sub hm, Nat.cast_one]; ring
    simp only [Nat.cast_zero, zero_add, hm1, one_mul]; ring
  · exact fun i _ hi ↦ dite_eq_right (by have : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h); omega)
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma rawShifted_eq_shifted {m : ℕ} {t g : Fin m → ℝ}
    (ht_nz : ∀ i : Fin m, t i ≠ 0) (d : ℕ) :
    rawShifted m t g d =
      ∑ i : Fin m, if h : i.1 + d < m then
        (((i : ℕ) + d + 1 : ℝ) * t ⟨i.1 + d, h⟩ / (((i : ℕ) + 1 : ℝ) * t i)) *
          (((i : ℕ) + 1 : ℝ) * t i * g i)
      else 0 :=
  Finset.sum_congr rfl fun i _ ↦ by
    split_ifs with h
    · have hi : ((i : ℕ) + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hi, ht_nz i]
    · rfl

private lemma rawShifted_intR_eq {m : ℕ} (α : ℝ) {t : Fin m → ℝ}
    (ht_nz : ∀ i : Fin m, t i ≠ 0) (n d : ℕ) :
    rawShifted m t (intR m α t n) d = laurentCoeffR m α t n d := by
  rw [rawShifted_eq_shifted ht_nz d, laurentCoeffR_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp_rw [auxR_eq_mul_intR]

private lemma rawShifted_intr_eq {m : ℕ} (α : ℝ) {t : Fin m → ℝ}
    (ht_nz : ∀ i : Fin m, t i ≠ 0) (n d : ℕ) :
    rawShifted m t (intr m α t n) d = laurentCoeffr m α t n d := by
  rw [rawShifted_eq_shifted ht_nz d, laurentCoeffr_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp_rw [auxr_eq_mul_intr]

private lemma laguerreKernel_eq_sum_zpow (m : ℕ) (t : Fin m → ℝ) (z y : ℝ) :
    laguerreKernel m t z y =
      1 + ∑ d ∈ Finset.range m, (1 / z ^ (d + 1)) *
        rawShifted m t (fun i ↦ 1 / y ^ ((i : ℕ) + 1)) d := by
  rw [laguerreKernel_def]
  congr 1
  have h1 : ∑ k : Fin m, ((k : ℕ) + 1 : ℝ) * t k *
      ∑ j ∈ Finset.range ((k : ℕ) + 1), 1 / (z ^ (j + 1) * y ^ ((k : ℕ) + 1 - j)) =
      ∑ k : Fin m, ∑ d ∈ Finset.range m,
        if d ≤ k.1 then
          ((k : ℕ) + 1 : ℝ) * t k * (1 / (z ^ (d + 1) * y ^ ((k : ℕ) + 1 - d)))
        else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_filter]
    have hflt : (Finset.range m).filter (fun d ↦ d ≤ k.1) = Finset.range ((k : ℕ) + 1) := by
      ext d; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hflt]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdm : d < m := Finset.mem_range.mp hd
  rw [rawShifted, Finset.mul_sum, ← Finset.sum_filter]
  have hrhs : ∑ i : Fin m, (1 / z ^ (d + 1)) *
      (if h : i.1 + d < m then (((i : ℕ) + d + 1 : ℝ) * t ⟨i.1 + d, h⟩) * (1 / y ^ ((i : ℕ) + 1))
      else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 + d < m),
        if h : i.1 + d < m then
          (1 / z ^ (d + 1)) * ((((i : ℕ) + d + 1 : ℝ) * t ⟨i.1 + d, h⟩) * (1 / y ^ ((i : ℕ) + 1)))
        else 0 := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs with h <;> simp
  rw [hrhs]
  refine Finset.sum_nbij' (fun k ↦ ⟨k.1 - d, by omega⟩)
    (fun i ↦ ⟨if i.1 + d < m then i.1 + d else 0, by split_ifs <;> omega⟩)
    (fun k hk ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; omega)
    (fun i hi ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; simp [hi])
    (fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hlt : k.1 - d + d < m := by omega
      exact Fin.ext (by simp [hlt]; omega))
    (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Fin.ext (by simp [hi]))
    (fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hlt : k.1 - d + d < m := by omega
      rw [dite_eq_left hlt, show (⟨k.1 - d + d, hlt⟩ : Fin m) = k from Fin.ext (by dsimp; omega)]
      have hcast : ((k.1 - d : ℕ) : ℝ) + (d : ℝ) + 1 = ((k : ℕ) + 1 : ℝ) := by
        rw [Nat.cast_sub hk]; ring
      rw [hcast, show k.1 - d + 1 = k.1 + 1 - d by omega]; ring)

private lemma integrableOn_poly_mul_poly_div_pow {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (P Q : ℝ[X]) (k : ℕ) :
    IntegrableOn (fun y ↦ P.eval y * Q.eval y * perturbedWeight m α t y / y ^ k) (Set.Ioi 0) := by
  have hfun : ∀ y ∈ Set.Ioi (0 : ℝ),
      P.eval y * Q.eval y * perturbedWeight m α t y / y ^ k =
        ∑ r ∈ Finset.range ((P * Q).natDegree + 1),
          (P * Q).coeff r * (y ^ ((r : ℤ) - (k : ℤ)) * perturbedWeight m α t y) := fun y hy ↦ by
    have hev : P.eval y * Q.eval y =
        ∑ r ∈ Finset.range ((P * Q).natDegree + 1), (P * Q).coeff r * y ^ r := by
      rw [← Polynomial.eval_mul, (P * Q).eval_eq_sum_range]
    rw [hev, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [zpow_sub₀ (ne_of_gt hy), zpow_natCast, zpow_natCast]; ring
  exact IntegrableOn.congr_fun
    (MeasureTheory.integrable_finsetSum (Finset.range ((P * Q).natDegree + 1)) fun r _ ↦
      (integrableOn_zpow_mul_perturbedWeight α ht ((r : ℤ) - (k : ℤ))).const_mul
        ((P * Q).coeff r))
    (fun y hy ↦ (hfun y hy).symm) measurableSet_Ioi

private lemma integral_laguerreKernel_mul {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (P Q : ℝ[X]) (z : ℝ) :
    ∫ y in Set.Ioi 0, laguerreKernel m t z y * P.eval y * Q.eval y * perturbedWeight m α t y =
      (∫ y in Set.Ioi 0, P.eval y * Q.eval y * perturbedWeight m α t y) +
        ∑ d ∈ Finset.range m, (1 / z ^ (d + 1)) *
          rawShifted m t (fun i ↦
            ∫ y in Set.Ioi 0, P.eval y * Q.eval y * perturbedWeight m α t y /
              y ^ ((i : ℕ) + 1)) d := by
  have hpt : ∀ y ∈ Set.Ioi (0 : ℝ),
      laguerreKernel m t z y * P.eval y * Q.eval y * perturbedWeight m α t y =
        P.eval y * Q.eval y * perturbedWeight m α t y +
          ∑ d ∈ Finset.range m, ∑ i : Fin m,
            if h : i.1 + d < m then
              ((1 / z ^ (d + 1)) * (((i : ℕ) + d + 1 : ℝ) * t ⟨i.1 + d, h⟩)) *
                (P.eval y * Q.eval y * perturbedWeight m α t y / y ^ ((i : ℕ) + 1))
            else 0 := fun y _ ↦ by
    rw [laguerreKernel_eq_sum_zpow, add_mul, one_mul, add_mul, add_mul, Finset.sum_mul,
      Finset.sum_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [rawShifted, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs with h <;> ring
  have hint_t : ∀ (d : ℕ) (i : Fin m),
      IntegrableOn (fun y ↦ if h : i.1 + d < m then
          ((1 / z ^ (d + 1)) * (((i : ℕ) + d + 1 : ℝ) * t ⟨i.1 + d, h⟩)) *
            (P.eval y * Q.eval y * perturbedWeight m α t y / y ^ ((i : ℕ) + 1))
        else 0) (Set.Ioi 0) := fun d i ↦ by
    split_ifs with h
    · exact (integrableOn_poly_mul_poly_div_pow α ht P Q ((i : ℕ) + 1)).const_mul _
    · exact integrableOn_zero
  have hint0 : IntegrableOn (fun y ↦ P.eval y * Q.eval y * perturbedWeight m α t y) (Set.Ioi 0) :=
    (isMonicOrthogonalOn_perturbedWeight α ht).integrableOn_eval_mul_eval_mul_weight P Q
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpt,
    MeasureTheory.integral_add hint0 (MeasureTheory.integrable_finsetSum _ fun d _ ↦
      MeasureTheory.integrable_finsetSum _ fun i _ ↦ hint_t d i),
    MeasureTheory.integral_finsetSum _ fun d _ ↦
      MeasureTheory.integrable_finsetSum _ fun i _ ↦ hint_t d i]
  congr 1
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun i _ ↦ hint_t d i, rawShifted, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · rw [MeasureTheory.integral_const_mul]; ring
  · simp

private lemma paperA_raw_laurent {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (n : ℕ) {z : ℝ} (hz : z ≠ 0) :
    paperA m α t n z =
      1 / z + ∑ d ∈ Finset.range m, rawShifted m t (intR m α t n) d / z ^ (d + 2) := by
  have hO := isMonicOrthogonalOn_perturbedWeight α ht
  have hnorm : normSq m α t n ≠ 0 := normSq_ne_zero α ht n
  let P := monicPoly m α t n
  have hker := integral_laguerreKernel_mul α ht P P z
  have hsq : ∫ y in Set.Ioi 0, laguerreKernel m t z y * (P.eval y) ^ 2 * perturbedWeight m α t y =
      ∫ y in Set.Ioi 0, laguerreKernel m t z y * P.eval y * P.eval y * perturbedWeight m α t y :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  have hsq0 : ∫ y in Set.Ioi 0, P.eval y * P.eval y * perturbedWeight m α t y =
      normSq m α t n := by simpa only [sq] using hO.integral_sq_eq n
  rw [paperA_def, hsq, hker, hsq0, add_div, div_self hnorm, mul_add, mul_one,
    Finset.sum_div, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [rawShifted, rawShifted, Finset.mul_sum, Finset.sum_div, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · simp only [P, intR, sq, pow_succ z (d + 1)]; field_simp [hz, hnorm]
  · simp

private lemma paperB_raw_laurent {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (n : ℕ) {z : ℝ} (hz : z ≠ 0) :
    paperB m α t n z =
      -(n : ℝ) / z + ∑ d ∈ Finset.range m, rawShifted m t (intr m α t n) d / z ^ (d + 2) := by
  cases n with
  | zero => simp [intr, rawShifted]
  | succ k =>
    have hO := isMonicOrthogonalOn_perturbedWeight α ht
    have hnorm : normSq m α t k ≠ 0 := normSq_ne_zero α ht k
    have hker := integral_laguerreKernel_mul α ht (monicPoly m α t (k + 1))
      (monicPoly m α t k) z
    rw [hO.integral_mul_eq_zero (Nat.succ_ne_self k), zero_add] at hker
    rw [paperB_succ, hker, mul_sub, Finset.sum_div, Finset.mul_sum,
      sub_eq_neg_add, show -(1 / z * ((k + 1 : ℕ) : ℝ)) = -((k + 1 : ℕ) : ℝ) / z by ring]
    congr 1
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [rawShifted, rawShifted, Finset.mul_sum, Finset.sum_div, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with h
    · simp only [intr, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, pow_succ z (d + 1)]
      field_simp [hz, hnorm]
    · simp

/-- **Lemma 6.1** (`\eqref{An-m}`): explicit Laurent expansion of `paperA m α t n z` in negative
powers of `z`, indexed by `d ∈ range m` (`ℓ = d + 2`). -/
theorem paperA_laurent_generalM {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (ht_nz : ∀ i : Fin m, t i ≠ 0) (n : ℕ) {z : ℝ} (hz : z ≠ 0) :
    paperA m α t n z =
      1 / z + ∑ d ∈ Finset.range m, laurentCoeffR m α t n d / z ^ (d + 2) := by
  rw [paperA_raw_laurent α ht n hz]
  congr 1
  exact Finset.sum_congr rfl fun d _ ↦ by rw [rawShifted_intR_eq α ht_nz n d]

/-- **Lemma 6.1** (`\eqref{Bn-m}`): explicit Laurent expansion of `paperB m α t n z` in negative
powers of `z`, indexed by `d ∈ range m` (`ℓ = d + 2`). -/
theorem paperB_laurent_generalM {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (ht_nz : ∀ i : Fin m, t i ≠ 0) (n : ℕ) {z : ℝ} (hz : z ≠ 0) :
    paperB m α t n z =
      -(n : ℝ) / z + ∑ d ∈ Finset.range m, laurentCoeffr m α t n d / z ^ (d + 2) := by
  rw [paperB_raw_laurent α ht n hz]
  congr 1
  exact Finset.sum_congr rfl fun d _ ↦ by rw [rawShifted_intr_eq α ht_nz n d]

private lemma sum_range_eq_sum_Icc_shift (m : ℕ) (f : ℕ → ℝ) :
    ∑ d ∈ Finset.range m, f (d + 2) = ∑ ℓ ∈ Finset.Icc 2 (m + 1), f ℓ := by
  refine Finset.sum_nbij' (· + 2) (· - 2) ?_ ?_ ?_ ?_ ?_
  · intro d hd; simp only [Finset.mem_range, Finset.mem_Icc] at hd ⊢; omega
  · intro ℓ hℓ; simp only [Finset.mem_Icc, Finset.mem_range] at hℓ ⊢; omega
  · intro d _; omega
  · intro ℓ hℓ; simp only [Finset.mem_Icc] at hℓ; omega
  · intro _ _; rfl

/-- **Lemma 6.1** (`\eqref{An-m}`, `Finset.Icc 2 (m + 1)` indexing matching the source verbatim). -/
theorem paperA_laurent_Icc_generalM {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (ht_nz : ∀ i : Fin m, t i ≠ 0) (n : ℕ) {z : ℝ} (hz : z ≠ 0) :
    paperA m α t n z =
      1 / z + ∑ ℓ ∈ Finset.Icc 2 (m + 1), laurentCoeffR m α t n (ℓ - 2) / z ^ ℓ := by
  rw [paperA_laurent_generalM α ht ht_nz n hz,
    ← sum_range_eq_sum_Icc_shift m (fun ℓ ↦ laurentCoeffR m α t n (ℓ - 2) / z ^ ℓ)]
  simp

/-- **Lemma 6.1** (`\eqref{Bn-m}`, `Finset.Icc 2 (m + 1)` indexing matching the source verbatim). -/
theorem paperB_laurent_Icc_generalM {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (ht_nz : ∀ i : Fin m, t i ≠ 0) (n : ℕ) {z : ℝ} (hz : z ≠ 0) :
    paperB m α t n z =
      -(n : ℝ) / z + ∑ ℓ ∈ Finset.Icc 2 (m + 1), laurentCoeffr m α t n (ℓ - 2) / z ^ ℓ := by
  rw [paperB_laurent_generalM α ht ht_nz n hz,
    ← sum_range_eq_sum_Icc_shift m (fun ℓ ↦ laurentCoeffr m α t n (ℓ - 2) / z ^ ℓ)]
  simp

/-! ### Section 6.1: Compatibility `(S_1)` and `(S_2')` coefficient matching -/

private noncomputable def rawA (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | k + 2 => rawShifted m t (intR m α t n) k

private noncomputable def rawB (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => -(n : ℝ)
  | k + 2 => rawShifted m t (intr m α t n) k

private noncomputable def rawV (m : ℕ) (α : ℝ) (t : Fin m → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => -α
  | k + 2 => if h : k < m then -(((k : ℝ) + 1) * t ⟨k, h⟩) else 0

private lemma rawA_of_ge {m : ℕ} (α : ℝ) (t : Fin m → ℝ) (n : ℕ) {k : ℕ} (hk : m + 2 ≤ k) :
    rawA m α t n k = 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 2 := ⟨k - 2, by omega⟩
  exact rawShifted_of_ge t _ (by omega)

private lemma rawB_of_ge {m : ℕ} (α : ℝ) (t : Fin m → ℝ) (n : ℕ) {k : ℕ} (hk : m + 2 ≤ k) :
    rawB m α t n k = 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 2 := ⟨k - 2, by omega⟩
  exact rawShifted_of_ge t _ (by omega)

private lemma rawV_of_ge {m : ℕ} (α : ℝ) (t : Fin m → ℝ) {k : ℕ} (hk : m + 2 ≤ k) :
    rawV m α t k = 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 2 := ⟨k - 2, by omega⟩
  exact dite_eq_right (by omega)

private lemma rawA_of_two_le {m : ℕ} (α : ℝ) {t : Fin m → ℝ}
    (ht_nz : ∀ i : Fin m, t i ≠ 0) (n : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    rawA m α t n k = laurentCoeffR m α t n (k - 2) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 2 := ⟨k - 2, by omega⟩
  simpa [rawA] using rawShifted_intR_eq α ht_nz n d

private lemma rawB_of_two_le {m : ℕ} (α : ℝ) {t : Fin m → ℝ}
    (ht_nz : ∀ i : Fin m, t i ≠ 0) (n : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    rawB m α t n k = laurentCoeffr m α t n (k - 2) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 2 := ⟨k - 2, by omega⟩
  simpa [rawB] using rawShifted_intr_eq α ht_nz n d

private lemma rawV_of_two_le {m : ℕ} (α : ℝ) (t : Fin m → ℝ) {k : ℕ} (hk : 2 ≤ k) :
    rawV m α t k = -(if h : k - 2 < m then ((k - 1 : ℕ) : ℝ) * t ⟨k - 2, h⟩ else 0) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 2 := ⟨k - 2, by omega⟩
  simp only [rawV, Nat.add_sub_cancel]
  split_ifs with h
  · have hc : ((d + 2 - 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by
      have : d + 2 - 1 = d + 1 := by omega
      rw [this]; push_cast; ring
    rw [hc]
  · simp

private lemma sum_range_add_two (f : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 2), f k = f 0 + f 1 + ∑ d ∈ Finset.range m, f (d + 2) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']; ring

private lemma paperA_eq_sum_rawA {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (n : ℕ) {z : ℝ} (hz : z ≠ 0) :
    paperA m α t n z = ∑ k ∈ Finset.range (m + 2), rawA m α t n k / z ^ k := by
  rw [sum_range_add_two, paperA_raw_laurent α ht n hz]; simp [rawA]

private lemma paperB_eq_sum_rawB {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (n : ℕ) {z : ℝ} (hz : z ≠ 0) :
    paperB m α t n z = ∑ k ∈ Finset.range (m + 2), rawB m α t n k / z ^ k := by
  rw [sum_range_add_two, paperB_raw_laurent α ht n hz]; simp [rawB]

private lemma potentialDeriv_eq_sum_rawV (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (z : ℝ) :
    perturbedPotentialDeriv m α t z = ∑ k ∈ Finset.range (m + 2), rawV m α t k / z ^ k := by
  rw [sum_range_add_two, perturbedPotentialDeriv_def]
  simp only [rawV, pow_zero, div_one, pow_one]
  let f : ℕ → ℝ := fun d ↦
    (if h : d < m then -(((d : ℝ) + 1) * t ⟨d, h⟩) else 0) / z ^ (d + 2)
  have hsum : ∑ d ∈ Finset.range m, f d =
      -∑ k : Fin m, ((k : ℕ) + 1 : ℝ) * t k / z ^ ((k : ℕ) + 2) := by
    rw [← Fin.sum_univ_eq_sum_range f m, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [f, dite_eq_left k.isLt, neg_div]
  change -α / z + 1 - _ = 1 + -α / z + ∑ d ∈ Finset.range m, f d
  rw [hsum]; ring

private lemma raw_s1_coeff {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (n : ℕ) :
    (recAlpha m α t n = 2 * (n : ℝ) + 1 + α + rawShifted m t (intR m α t n) 0) ∧
      ∀ d (hd : d < m),
        rawShifted m t (intr m α t (n + 1)) d + rawShifted m t (intr m α t n) d +
            recAlpha m α t n * rawShifted m t (intR m α t n) d =
          rawShifted m t (intR m α t n) (d + 1) + ((d : ℝ) + 1) * t ⟨d, hd⟩ := by
  let lhs : ℕ → ℝ := fun k ↦ rawB m α t (n + 1) k + rawB m α t n k
  let rhs : ℕ → ℝ := fun k ↦
    rawA m α t n (k + 1) - recAlpha m α t n * rawA m α t n k - rawV m α t k
  have hmatch : ∀ z : ℝ, z ≠ 0 →
      ∑ k ∈ Finset.range (m + 2), lhs k / z ^ k =
        ∑ k ∈ Finset.range (m + 2), rhs k / z ^ k := by
    intro z hz
    have hlhs : ∑ k ∈ Finset.range (m + 2), lhs k / z ^ k =
        paperB m α t (n + 1) z + paperB m α t n z := by
      simp_rw [lhs, add_div, Finset.sum_add_distrib]
      rw [← paperB_eq_sum_rawB α ht (n + 1) hz, ← paperB_eq_sum_rawB α ht n hz]
    have hzA : z * paperA m α t n z =
        ∑ k ∈ Finset.range (m + 2), rawA m α t n (k + 1) / z ^ k := by
      rw [paperA_eq_sum_rawA α ht n hz]
      conv_lhs => rw [Finset.sum_range_succ']
      conv_rhs => rw [Finset.sum_range_succ]
      rw [rawA_of_ge α t n (k := m + 1 + 1) (by omega)]
      simp only [rawA, zero_div, add_zero]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ z k]; field_simp [hz]
    have hrhs : ∑ k ∈ Finset.range (m + 2), rhs k / z ^ k =
        (z - recAlpha m α t n) * paperA m α t n z - perturbedPotentialDeriv m α t z := by
      simp_rw [rhs, sub_div, Finset.sum_sub_distrib, mul_div_assoc, ← Finset.mul_sum]
      rw [← hzA, ← paperA_eq_sum_rawA α ht n hz, ← potentialDeriv_eq_sum_rawV m α t z]
      ring
    rw [hlhs, hrhs, paper_compatibility_s1 α ht n hz]
  have hcoef := coeff_eq_of_sum_zpow_eq hmatch
  refine ⟨?_, fun d hd ↦ ?_⟩
  · have h1 := hcoef 1 (by omega)
    simp only [lhs, rhs, rawA, rawB, rawV, Nat.cast_add, Nat.cast_one] at h1
    linarith
  · have h2 := hcoef (d + 2) (by omega)
    simp only [lhs, rhs, rawA, rawB, rawV, dite_eq_left hd] at h2
    linarith

/-- `(S_1)` at `z^{-1}` (`\eqref{mS1eq1}`):
`α_n = 2 n + 1 + α + ∑_{i=1}^m R_{n,i}`. -/
theorem recAlpha_eq_generalM {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (n : ℕ) :
    recAlpha m α t n = 2 * (n : ℝ) + 1 + α + ∑ i : Fin m, auxR m α t n i := by
  rw [(raw_s1_coeff α ht n).1, rawShifted_zero]
  simp_rw [← auxR_eq_mul_intR]

/-- `(S_1)` at `z^{-(m+1)}` (`\eqref{mS1eq4}`):
`r_{n+1,1} + r_{n,1} + α_n R_{n,1} - t_1 = 0`. -/
theorem s1_coeff_top_generalM {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (n : ℕ) :
    auxr m α t (n + 1) ⟨0, hm⟩ + auxr m α t n ⟨0, hm⟩ +
        recAlpha m α t n * auxR m α t n ⟨0, hm⟩ - t ⟨0, hm⟩ = 0 := by
  have htop := (raw_s1_coeff α ht n).2 (m - 1) (Nat.sub_lt hm one_pos)
  rw [Nat.sub_add_cancel hm, rawShifted_of_ge t _ le_rfl, zero_add] at htop
  have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by rw [Nat.cast_sub hm, Nat.cast_one]; ring
  rw [hm1] at htop
  have htr1 := t_zero_mul_rawShifted_last hm t (intr m α t (n + 1))
  have htr0 := t_zero_mul_rawShifted_last hm t (intr m α t n)
  have htR := t_zero_mul_rawShifted_last hm t (intR m α t n)
  rw [← auxr_eq_mul_intr] at htr1 htr0
  rw [← auxR_eq_mul_intR] at htR
  have hmul : (m : ℝ) * t ⟨m - 1, Nat.sub_lt hm one_pos⟩ *
      (auxr m α t (n + 1) ⟨0, hm⟩ + auxr m α t n ⟨0, hm⟩ +
        recAlpha m α t n * auxR m α t n ⟨0, hm⟩) =
      (m : ℝ) * t ⟨m - 1, Nat.sub_lt hm one_pos⟩ * t ⟨0, hm⟩ := by
    linear_combination t ⟨0, hm⟩ * htop - htr1 - htr0 - recAlpha m α t n * htR
  have hpos : (m : ℝ) * t ⟨m - 1, Nat.sub_lt hm one_pos⟩ ≠ 0 :=
    mul_ne_zero (by positivity) (mem_validParam.mp ht).ne'
  linarith [mul_left_cancel₀ hpos hmul]

/-- `(S_1)` at `z^{-(d+2)}` (`\eqref{mS1eq2}`) for `0 ≤ d < m - 1` (`2 ≤ ℓ ≤ m`). -/
theorem s1_coeff_mid_generalM {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (ht_nz : ∀ i : Fin m, t i ≠ 0) (n : ℕ)
    {d : ℕ} (hd : d + 1 < m) :
    laurentCoeffr m α t (n + 1) d + laurentCoeffr m α t n d +
        recAlpha m α t n * laurentCoeffR m α t n d =
      laurentCoeffR m α t n (d + 1) + ((d : ℝ) + 1) * t ⟨d, by omega⟩ := by
  have hmid := (raw_s1_coeff α ht n).2 d (by omega)
  rwa [rawShifted_intr_eq α ht_nz (n + 1) d, rawShifted_intr_eq α ht_nz n d,
    rawShifted_intR_eq α ht_nz n d, rawShifted_intR_eq α ht_nz n (d + 1)] at hmid

private lemma sum_fin_dite_lt_eq_range {m d : ℕ} (f : (i : Fin m) → i.1 + d < m → ℝ) :
    (∑ i : Fin m, if h : i.1 + d < m then f i h else 0) =
      ∑ r ∈ Finset.range (m - d), if hr : r + d < m then f ⟨r, by omega⟩ hr else 0 := by
  let g : ℕ → ℝ := fun r ↦ if hr : r + d < m then f ⟨r, by omega⟩ hr else 0
  have h1 : (∑ i : Fin m, if h : i.1 + d < m then f i h else 0) = ∑ i : Fin m, g i.1 :=
    Finset.sum_congr rfl fun i _ ↦ rfl
  rw [h1, Fin.sum_univ_eq_sum_range g m]
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.sub_le m d)) fun r _ hnot ↦ ?_
  rw [Finset.mem_range] at hnot
  exact dite_eq_right (by omega)

/-- Backward-induction `(S_1)` step identity (`\eqref{mS1eq5}`) for every `j : Fin m` with
`1 ≤ j.1` (corresponding to `j = 2, ..., m` in 1-indexed paper notation):
`r_{n+1,j} + r_{n,j} + α_n R_{n,j} - (j t_j R_{n,j-1}) / ((j - 1) t_{j-1}) = 0`. -/
theorem s1_step_generalM {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (ht_nz : ∀ i : Fin m, t i ≠ 0) (n : ℕ)
    (j : Fin m) (hj : 1 ≤ j.1) :
    auxr m α t (n + 1) j + auxr m α t n j + recAlpha m α t n * auxR m α t n j -
      (((j : ℕ) + 1 : ℝ) * t j * auxR m α t n ⟨j.1 - 1, by omega⟩) /
        ((j : ℕ) * t ⟨j.1 - 1, by omega⟩) = 0 := by
  let S : Fin m → ℝ := fun i ↦
    auxr m α t (n + 1) i + auxr m α t n i + recAlpha m α t n * auxR m α t n i
  suffices hmain : ∀ k : ℕ, ∀ (hk1 : 1 ≤ k) (hkm : k < m),
      S ⟨k, hkm⟩ = (((k : ℝ) + 1) * t ⟨k, hkm⟩ * auxR m α t n ⟨k - 1, by omega⟩) /
        ((k : ℝ) * t ⟨k - 1, by omega⟩) by
    change S j - _ = 0
    rw [hmain j.1 hj j.isLt]; ring
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk1 hkm
    let d : ℕ := m - 1 - k
    have hd1 : d + 1 < m := by omega
    have hmid := s1_coeff_mid_generalM α ht ht_nz n hd1
    have hS0 : S ⟨0, hm⟩ = t ⟨0, hm⟩ := by
      have := s1_coeff_top_generalM α ht n
      change S ⟨0, hm⟩ - t ⟨0, hm⟩ = 0 at this; linarith
    have hlhs_fin : laurentCoeffr m α t (n + 1) d + laurentCoeffr m α t n d +
          recAlpha m α t n * laurentCoeffR m α t n d =
        ∑ i : Fin m, if h : i.1 + d < m then
          (((i : ℕ) + d + 1 : ℝ) * t ⟨i.1 + d, h⟩ / (((i : ℕ) + 1 : ℝ) * t i)) * S i
        else 0 := by
      simp only [laurentCoeffr_def, laurentCoeffR_def, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with h
      · dsimp only [S]; ring
      · ring
    rw [hlhs_fin, sum_fin_dite_lt_eq_range, laurentCoeffR_def, sum_fin_dite_lt_eq_range] at hmid
    have hLsplit : ∀ f : ℕ → ℝ, ∑ x ∈ Finset.range (k + 1), f x =
        f 0 + (∑ r ∈ Finset.range (k - 1), f (r + 1)) + f k := fun f ↦ by
      rw [Finset.sum_range_succ]
      conv_lhs => arg 1; rw [show k = (k - 1) + 1 by omega]
      rw [Finset.sum_range_succ']; ring
    have hRsplit : ∀ g : ℕ → ℝ, ∑ r ∈ Finset.range k, g r =
        (∑ r ∈ Finset.range (k - 1), g r) + g (k - 1) := fun g ↦ by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]; exact Finset.sum_range_succ g (k - 1)
    rw [show m - d = k + 1 by omega, show m - (d + 1) = k by omega, hLsplit, hRsplit] at hmid
    dsimp only at hmid
    have h0_eq : (if hr : 0 + d < m then
        (((0 : ℕ) + d + 1 : ℝ) * t ⟨0 + d, hr⟩ / (((0 : ℕ) + 1 : ℝ) * t ⟨0, by omega⟩)) *
          S ⟨0, by omega⟩ else 0) = ((d : ℝ) + 1) * t ⟨d, by omega⟩ := by
      rw [dite_eq_left (by omega : 0 + d < m),
        show (⟨0 + d, by omega⟩ : Fin m) = ⟨d, by omega⟩ from Fin.ext (Nat.zero_add d), hS0]
      simp only [Nat.cast_zero, zero_add, one_mul]; field_simp [ht_nz ⟨0, hm⟩]
    have htop_lhs : (if hr : k + d < m then
        (((k : ℕ) + d + 1 : ℝ) * t ⟨k + d, hr⟩ / (((k : ℕ) + 1 : ℝ) * t ⟨k, by omega⟩)) *
          S ⟨k, by omega⟩ else 0) =
        ((m : ℝ) * t ⟨m - 1, Nat.sub_lt hm one_pos⟩ / (((k : ℝ) + 1) * t ⟨k, hkm⟩)) *
          S ⟨k, hkm⟩ := by
      rw [dite_eq_left (by omega : k + d < m),
        show (⟨k + d, by omega⟩ : Fin m) = ⟨m - 1, Nat.sub_lt hm one_pos⟩ from
          Fin.ext (by dsimp; omega),
        show ((k : ℝ) + (d : ℝ) + 1) = (m : ℝ) from by exact_mod_cast (show k + d + 1 = m by omega)]
    have htop_rhs : (if hr : k - 1 + (d + 1) < m then
        (((k - 1 : ℕ) + (d + 1 : ℕ) + 1 : ℝ) * t ⟨k - 1 + (d + 1), hr⟩ /
          (((k - 1 : ℕ) + 1 : ℝ) * t ⟨k - 1, by omega⟩)) * auxR m α t n ⟨k - 1, by omega⟩
        else 0) =
        ((m : ℝ) * t ⟨m - 1, Nat.sub_lt hm one_pos⟩ / ((k : ℝ) * t ⟨k - 1, by omega⟩)) *
          auxR m α t n ⟨k - 1, by omega⟩ := by
      rw [dite_eq_left (by omega : k - 1 + (d + 1) < m),
        show (⟨k - 1 + (d + 1), by omega⟩ : Fin m) = ⟨m - 1, Nat.sub_lt hm one_pos⟩ from
          Fin.ext (by dsimp; omega),
        show ((k - 1 : ℕ) : ℝ) + ((d + 1 : ℕ) : ℝ) + 1 = (m : ℝ) from by
          exact_mod_cast (show k - 1 + (d + 1) + 1 = m by omega),
        show ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) from by rw [Nat.cast_sub hk1, Nat.cast_one]; ring]
    have hmid_cancel :
        (∑ r ∈ Finset.range (k - 1),
          if hr : r + 1 + d < m then
            (((r + 1 : ℕ) + d + 1 : ℝ) * t ⟨r + 1 + d, hr⟩ /
              (((r + 1 : ℕ) + 1 : ℝ) * t ⟨r + 1, by omega⟩)) * S ⟨r + 1, by omega⟩
          else 0) =
        ∑ r ∈ Finset.range (k - 1),
          if hr : r + (d + 1) < m then
            (((r : ℕ) + (d + 1 : ℕ) + 1 : ℝ) * t ⟨r + (d + 1), hr⟩ /
              (((r : ℕ) + 1 : ℝ) * t ⟨r, by omega⟩)) * auxR m α t n ⟨r, by omega⟩
          else 0 := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrk : r < k - 1 := Finset.mem_range.mp hr
      rw [dite_eq_left (by omega : r + 1 + d < m), dite_eq_left (by omega : r + (d + 1) < m),
        ih (r + 1) (by omega) (by omega) (by omega),
        show (⟨r + 1 - 1, by omega⟩ : Fin m) = ⟨r, by omega⟩ from Fin.ext (Nat.add_sub_cancel r 1),
        show (⟨r + 1 + d, by omega⟩ : Fin m) = ⟨r + (d + 1), by omega⟩ from
          Fin.ext (by dsimp; omega)]
      have h1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2 : ((r + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      push_cast; field_simp [h1, h2, ht_nz ⟨r + 1, by omega⟩, ht_nz ⟨r, by omega⟩]; ring
    rw [h0_eq, htop_lhs, htop_rhs, hmid_cancel] at hmid
    have hcore :
        ((m : ℝ) * t ⟨m - 1, Nat.sub_lt hm one_pos⟩ / (((k : ℝ) + 1) * t ⟨k, hkm⟩)) *
          S ⟨k, hkm⟩ =
        ((m : ℝ) * t ⟨m - 1, Nat.sub_lt hm one_pos⟩ / ((k : ℝ) * t ⟨k - 1, by omega⟩)) *
          auxR m α t n ⟨k - 1, by omega⟩ := by linarith
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    have htm_ne : t ⟨m - 1, Nat.sub_lt hm one_pos⟩ ≠ 0 := (mem_validParam.mp ht).ne'
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    have hmul : (m : ℝ) * t ⟨m - 1, Nat.sub_lt hm one_pos⟩ *
        (S ⟨k, hkm⟩ * ((k : ℝ) * t ⟨k - 1, by omega⟩)) =
        (m : ℝ) * t ⟨m - 1, Nat.sub_lt hm one_pos⟩ *
        ((((k : ℝ) + 1) * t ⟨k, hkm⟩) * auxR m α t n ⟨k - 1, by omega⟩) := by
      field_simp [hm_ne, htm_ne, hk_ne, hk1_ne, ht_nz ⟨k, hkm⟩, ht_nz ⟨k - 1, by omega⟩] at hcore
      linear_combination (m : ℝ) * t ⟨m - 1, Nat.sub_lt hm one_pos⟩ * hcore
    rw [eq_div_iff (mul_ne_zero hk_ne (ht_nz ⟨k - 1, by omega⟩))]
    linarith [mul_left_cancel₀ (mul_ne_zero hm_ne htm_ne) hmul]

/-! #### Unified `(S_2')` coefficient extraction and all six `z^{-ℓ}` regimes -/

private lemma cauchy_sum_zpow {f g : ℕ → ℝ} {N : ℕ}
    (hf : ∀ k, N ≤ k → f k = 0) (hg : ∀ k, N ≤ k → g k = 0) {z : ℝ} (hz : z ≠ 0) :
    (∑ p ∈ Finset.range N, f p / z ^ p) * (∑ q ∈ Finset.range N, g q / z ^ q) =
      ∑ ℓ ∈ Finset.range (2 * N),
        (∑ k ∈ Finset.range (ℓ + 1), f k * g (ℓ - k)) / z ^ ℓ := by
  rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, Finset.sum_div]
  rw [← Finset.sum_product',
    Finset.sum_sigma' (Finset.range (2 * N)) (fun ℓ ↦ Finset.range (ℓ + 1))
      (fun ℓ k ↦ f k * g (ℓ - k) / z ^ ℓ)]
  have hzero : ∀ s ∈ (Finset.range (2 * N)).sigma (fun ℓ ↦ Finset.range (ℓ + 1)),
      ¬ (s.2 < N ∧ s.1 - s.2 < N) → f s.2 * g (s.1 - s.2) / z ^ s.1 = 0 := fun s _ hnot ↦ by
    by_cases h1 : N ≤ s.2
    · simp [hf s.2 h1]
    · simp [hg (s.1 - s.2) (by omega)]
  conv_rhs =>
    rw [← Finset.sum_filter_of_ne (p := fun s ↦ s.2 < N ∧ s.1 - s.2 < N)
      (fun s hs hne ↦ by by_contra hnot; exact hne (hzero s hs hnot))]
  refine Finset.sum_nbij' (fun pq ↦ ⟨pq.1 + pq.2, pq.1⟩) (fun s ↦ (s.2, s.1 - s.2))
    (fun pq hpq ↦ by
      simp only [Finset.mem_product, Finset.mem_range] at hpq
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range]; omega)
    (fun s hs ↦ by
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hs
      simp only [Finset.mem_product, Finset.mem_range]; exact hs.2)
    (fun pq _ ↦ by ext <;> simp)
    (fun s hs ↦ by
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hs
      exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl))
    (fun pq _ ↦ by rw [Nat.add_sub_cancel_left, pow_add]; field_simp [hz])

private lemma raw_s2prime_coeff {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (n : ℕ) {ℓ : ℕ} (hℓ : ℓ ≤ 2 * m + 2) :
    (∑ k ∈ Finset.range (ℓ + 1),
        (rawB m α t n k + rawV m α t k) * rawB m α t n (ℓ - k)) +
      ∑ j ∈ Finset.range n, rawA m α t j ℓ =
    recBeta m α t n *
      ∑ k ∈ Finset.range (ℓ + 1), rawA m α t n k * rawA m α t (n - 1) (ℓ - k) := by
  let N : ℕ := m + 2
  have hBV : ∀ k, N ≤ k → rawB m α t n k + rawV m α t k = 0 := fun k hk ↦ by
    rw [rawB_of_ge α t n hk, rawV_of_ge α t hk, add_zero]
  let lhs : ℕ → ℝ := fun ℓ ↦
    (∑ k ∈ Finset.range (ℓ + 1), (rawB m α t n k + rawV m α t k) * rawB m α t n (ℓ - k)) +
      ∑ j ∈ Finset.range n, rawA m α t j ℓ
  let rhs : ℕ → ℝ := fun ℓ ↦
    recBeta m α t n *
      ∑ k ∈ Finset.range (ℓ + 1), rawA m α t n k * rawA m α t (n - 1) (ℓ - k)
  have hmatch : ∀ z : ℝ, z ≠ 0 →
      ∑ ℓ ∈ Finset.range (2 * N), lhs ℓ / z ^ ℓ =
        ∑ ℓ ∈ Finset.range (2 * N), rhs ℓ / z ^ ℓ := fun z hz ↦ by
    have hprod1 : (paperB m α t n z + perturbedPotentialDeriv m α t z) * paperB m α t n z =
        ∑ ℓ ∈ Finset.range (2 * N), (∑ k ∈ Finset.range (ℓ + 1),
          (rawB m α t n k + rawV m α t k) * rawB m α t n (ℓ - k)) / z ^ ℓ := by
      rw [paperB_eq_sum_rawB α ht n hz, potentialDeriv_eq_sum_rawV m α t z,
        ← Finset.sum_add_distrib,
        Finset.sum_congr rfl fun k _ ↦ (add_div (rawB m α t n k) (rawV m α t k) (z ^ k)).symm]
      exact cauchy_sum_zpow hBV (fun _ hk ↦ rawB_of_ge α t n hk) hz
    have hsumA : ∑ j ∈ Finset.range n, paperA m α t j z =
        ∑ ℓ ∈ Finset.range (2 * N), (∑ j ∈ Finset.range n, rawA m α t j ℓ) / z ^ ℓ := by
      have h1 : ∑ j ∈ Finset.range n, paperA m α t j z =
          ∑ j ∈ Finset.range n, ∑ ℓ ∈ Finset.range (2 * N), rawA m α t j ℓ / z ^ ℓ :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [paperA_eq_sum_rawA α ht j hz]
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun ℓ _ hnot ↦ ?_
          rw [Finset.mem_range] at hnot; rw [rawA_of_ge α t j (by omega), zero_div]
      rw [h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_div _ _ _).symm
    have hprod2 : recBeta m α t n * paperA m α t n z * paperA m α t (n - 1) z =
        ∑ ℓ ∈ Finset.range (2 * N), rhs ℓ / z ^ ℓ := by
      rw [mul_assoc, paperA_eq_sum_rawA α ht n hz, paperA_eq_sum_rawA α ht (n - 1) hz,
        cauchy_sum_zpow (fun _ hk ↦ rawA_of_ge α t n hk) (fun _ hk ↦ rawA_of_ge α t (n - 1) hk) hz,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [rhs]; ring
    have hlhs_eq : ∑ ℓ ∈ Finset.range (2 * N), lhs ℓ / z ^ ℓ =
        (paperB m α t n z) ^ 2 + perturbedPotentialDeriv m α t z * paperB m α t n z +
          ∑ j ∈ Finset.range n, paperA m α t j z := by
      simp_rw [lhs, add_div]; rw [Finset.sum_add_distrib, ← hprod1, ← hsumA]; ring
    rw [hlhs_eq, ← hprod2, paper_compatibility_s2prime α ht n hz]
  exact coeff_eq_of_sum_zpow_eq hmatch ℓ (by omega)

/-- `(S_2')` at `z^{-2}` (Section 6.1, line 1408):
`β_n = n (n + α) + ∑_{i=1}^m (∑_{j=0}^{n-1} R_{j,i} + r_{n,i})`. -/
theorem recBeta_eq_sum_generalM {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (n : ℕ) :
    recBeta m α t n =
      (n : ℝ) * ((n : ℝ) + α) +
        ∑ i : Fin m, ((∑ j ∈ Finset.range n, auxR m α t j i) + auxr m α t n i) := by
  have h2 := raw_s2prime_coeff α ht n (ℓ := 2) (by omega)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.reduceSub, rawA, rawB, rawV, rawShifted_zero] at h2
  simp_rw [← auxR_eq_mul_intR, ← auxr_eq_mul_intr] at h2
  rw [Finset.sum_add_distrib, Finset.sum_comm]; linarith

/-- `(S_2')` at `z^{-3}` (Section 6.1, line 1411). -/
theorem s2prime_z3_generalM {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (ht_nz : ∀ i : Fin m, t i ≠ 0) (n : ℕ) :
    (∑ j ∈ Finset.range n, laurentCoeffR m α t j 1) + laurentCoeffr m α t n 1 -
        (2 * (n : ℝ) + α) * (∑ i : Fin m, auxr m α t n i) + (n : ℝ) * t ⟨0, hm⟩ =
      recBeta m α t n * ∑ i : Fin m, (auxR m α t (n - 1) i + auxR m α t n i) := by
  have h3 := raw_s2prime_coeff α ht n (ℓ := 3) (by omega)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.reduceSub, rawA, rawB, rawV, rawShifted_zero] at h3
  simp_rw [dite_eq_left (by omega : 0 < m), rawShifted_intR_eq α ht_nz, rawShifted_intr_eq α ht_nz,
    ← auxR_eq_mul_intR, ← auxr_eq_mul_intr] at h3
  simp only [Nat.cast_zero, zero_add, one_mul] at h3
  rw [Finset.sum_add_distrib]; linarith

private lemma sum_range_split_ends (f : ℕ → ℝ) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    ∑ k ∈ Finset.range (ℓ + 1), f k =
      f 0 + f 1 + (∑ k ∈ Finset.Icc 2 (ℓ - 2), f k) + f (ℓ - 1) + f ℓ := by
  have h1 : Finset.range (ℓ + 1) =
      insert 0 (insert 1 (insert (ℓ - 1) (insert ℓ (Finset.Icc 2 (ℓ - 2))))) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [h1, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
    Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  ring

private lemma s2prime_mid_sum_lhs {m : ℕ} (α : ℝ) {t : Fin m → ℝ}
    (ht_nz : ∀ i : Fin m, t i ≠ 0) (n ℓ a b : ℕ) (ha : 2 ≤ a) (hb : b + 2 ≤ ℓ) :
    ∑ k ∈ Finset.Icc a b, (rawB m α t n k + rawV m α t k) * rawB m α t n (ℓ - k) =
      ∑ k ∈ Finset.Icc a b,
        (-(if h : k - 2 < m then ((k - 1 : ℕ) : ℝ) * t ⟨k - 2, h⟩ else 0) +
          laurentCoeffr m α t n (k - 2)) * laurentCoeffr m α t n (ℓ - k - 2) :=
  Finset.sum_congr rfl fun k hk ↦ by
    have hk' := Finset.mem_Icc.mp hk
    rw [rawB_of_two_le α ht_nz n (by omega), rawB_of_two_le α ht_nz n (by omega),
      rawV_of_two_le α t (by omega)]; ring

private lemma s2prime_mid_sum_rhs {m : ℕ} (α : ℝ) {t : Fin m → ℝ}
    (ht_nz : ∀ i : Fin m, t i ≠ 0) (n ℓ a b : ℕ) (ha : 2 ≤ a) (hb : b + 2 ≤ ℓ) :
    ∑ k ∈ Finset.Icc a b, rawA m α t n k * rawA m α t (n - 1) (ℓ - k) =
      ∑ k ∈ Finset.Icc a b,
        laurentCoeffR m α t n (k - 2) * laurentCoeffR m α t (n - 1) (ℓ - k - 2) :=
  Finset.sum_congr rfl fun k hk ↦ by
    have hk' := Finset.mem_Icc.mp hk
    rw [rawA_of_two_le α ht_nz n (by omega), rawA_of_two_le α ht_nz (n - 1) (by omega)]

/-- `(S_2')` at `z^{-ℓ}` for `4 ≤ ℓ ≤ m + 1` (Section 6.1, lines 1416–1418). -/
theorem s2prime_mid_generalM {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (ht_nz : ∀ i : Fin m, t i ≠ 0) (n : ℕ)
    {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hℓm : ℓ ≤ m + 1) :
    (∑ k ∈ Finset.Icc 2 (ℓ - 2),
        (-(if h : k - 2 < m then ((k - 1 : ℕ) : ℝ) * t ⟨k - 2, h⟩ else 0) +
          laurentCoeffr m α t n (k - 2)) * laurentCoeffr m α t n (ℓ - k - 2)) +
      ((∑ j ∈ Finset.range n, laurentCoeffR m α t j (ℓ - 2)) +
        laurentCoeffr m α t n (ℓ - 2)) -
      (2 * (n : ℝ) + α) * laurentCoeffr m α t n (ℓ - 3) +
      (n : ℝ) * ((ℓ - 2 : ℕ) : ℝ) * t ⟨ℓ - 3, by omega⟩ =
    recBeta m α t n *
      (laurentCoeffR m α t (n - 1) (ℓ - 3) + laurentCoeffR m α t n (ℓ - 3) +
        ∑ k ∈ Finset.Icc 2 (ℓ - 2),
          laurentCoeffR m α t n (k - 2) * laurentCoeffR m α t (n - 1) (ℓ - k - 2)) := by
  have hraw := raw_s2prime_coeff α ht n (ℓ := ℓ) (by omega)
  rw [sum_range_split_ends _ (by omega : 3 ≤ ℓ), sum_range_split_ends _ (by omega : 3 ≤ ℓ),
    s2prime_mid_sum_lhs α ht_nz n ℓ 2 (ℓ - 2) le_rfl (by omega),
    s2prime_mid_sum_rhs α ht_nz n ℓ 2 (ℓ - 2) le_rfl (by omega)] at hraw
  have hA0 : ∀ r, rawA m α t r ℓ = laurentCoeffR m α t r (ℓ - 2) := fun r ↦
    rawA_of_two_le α ht_nz r (by omega)
  have hA1 : ∀ r, rawA m α t r (ℓ - 1) = laurentCoeffR m α t r (ℓ - 3) := fun r ↦ by
    rw [rawA_of_two_le α ht_nz r (by omega), show ℓ - 1 - 2 = ℓ - 3 by omega]
  have hB1 : rawB m α t n (ℓ - 1) = laurentCoeffr m α t n (ℓ - 3) := by
    rw [rawB_of_two_le α ht_nz n (by omega), show ℓ - 1 - 2 = ℓ - 3 by omega]
  have hV1 : rawV m α t (ℓ - 1) = -(((ℓ - 2 : ℕ) : ℝ) * t ⟨ℓ - 3, by omega⟩) := by
    rw [rawV_of_two_le α t (by omega), show ℓ - 1 - 2 = ℓ - 3 by omega,
      show ℓ - 1 - 1 = ℓ - 2 by omega, dite_eq_left (by omega : ℓ - 3 < m)]
  simp only [Nat.sub_zero, Nat.sub_self, show ℓ - (ℓ - 1) = 1 by omega, hA0, hA1,
    rawB_of_two_le α ht_nz n (by omega : 2 ≤ ℓ), hB1, hV1] at hraw
  simp only [rawA, rawB, rawV] at hraw; linarith

/-- `(S_2')` at `z^{-(m+2)}` (`\eqref{S2'eq4-m}`, lines 1422–1426). -/
theorem s2prime_m2_generalM {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (ht_nz : ∀ i : Fin m, t i ≠ 0) (n : ℕ) :
    (∑ k ∈ Finset.Icc 2 m,
        (-(if h : k - 2 < m then ((k - 1 : ℕ) : ℝ) * t ⟨k - 2, h⟩ else 0) +
          laurentCoeffr m α t n (k - 2)) * laurentCoeffr m α t n (m - k)) -
      (2 * (n : ℝ) + α) *
        (((m : ℝ) * t ⟨m - 1, Nat.sub_lt hm one_pos⟩ / t ⟨0, hm⟩) * auxr m α t n ⟨0, hm⟩) +
      (n : ℝ) * ((m : ℝ) * t ⟨m - 1, Nat.sub_lt hm one_pos⟩) =
    recBeta m α t n *
      ((∑ k ∈ Finset.Icc 2 m,
          laurentCoeffR m α t n (k - 2) * laurentCoeffR m α t (n - 1) (m - k)) +
        ((m : ℝ) * t ⟨m - 1, Nat.sub_lt hm one_pos⟩ / t ⟨0, hm⟩) *
          (auxR m α t (n - 1) ⟨0, hm⟩ + auxR m α t n ⟨0, hm⟩)) := by
  have hraw := raw_s2prime_coeff α ht n (ℓ := m + 2) (by omega)
  rw [sum_range_split_ends _ (by omega : 3 ≤ m + 2),
    sum_range_split_ends _ (by omega : 3 ≤ m + 2),
    show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega,
    s2prime_mid_sum_lhs α ht_nz n (m + 2) 2 m le_rfl (by omega),
    s2prime_mid_sum_rhs α ht_nz n (m + 2) 2 m le_rfl (by omega)] at hraw
  have hA1 : ∀ r, rawA m α t r (m + 1) =
      ((m : ℝ) * t ⟨m - 1, Nat.sub_lt hm one_pos⟩ / t ⟨0, hm⟩) * auxR m α t r ⟨0, hm⟩ := fun r ↦ by
    rw [rawA_of_two_le α ht_nz r (by omega), show m + 1 - 2 = m - 1 by omega,
      laurentCoeffR_last hm α t r]
  have hB1 : rawB m α t n (m + 1) =
      ((m : ℝ) * t ⟨m - 1, Nat.sub_lt hm one_pos⟩ / t ⟨0, hm⟩) * auxr m α t n ⟨0, hm⟩ := by
    rw [rawB_of_two_le α ht_nz n (by omega), show m + 1 - 2 = m - 1 by omega,
      laurentCoeffr_last hm α t n]
  have hV1 : rawV m α t (m + 1) = -((m : ℝ) * t ⟨m - 1, Nat.sub_lt hm one_pos⟩) := by
    rw [rawV_of_two_le α t (by omega), show m + 1 - 2 = m - 1 by omega,
      show m + 1 - 1 = m by omega, dite_eq_left (Nat.sub_lt hm one_pos)]
  simp only [Nat.sub_zero, Nat.sub_self, show m + 2 - (m + 1) = 1 by omega,
    show ∀ k, m + 2 - k - 2 = m - k from fun k ↦ by omega,
    rawA_of_ge α t _ le_rfl, rawB_of_ge α t n le_rfl, hA1, hB1, hV1,
    Finset.sum_const_zero] at hraw
  simp only [rawA, rawB, rawV] at hraw; linarith

private lemma sum_range_eq_Icc_of_vanish {a b ℓ : ℕ} (hb : b ≤ ℓ) (f : ℕ → ℝ)
    (hlo : ∀ k < a, f k = 0) (hhi : ∀ k, b < k → f k = 0) :
    ∑ k ∈ Finset.range (ℓ + 1), f k = ∑ k ∈ Finset.Icc a b, f k := by
  symm
  refine Finset.sum_subset
    (fun k hk ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega) fun k _ hnot ↦ ?_
  simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
  rcases hnot with hlt | hgt
  · exact hlo k hlt
  · exact hhi k hgt

/-- `(S_2')` at `z^{-ℓ}` for `m + 3 ≤ ℓ ≤ 2 * m + 1` (`\eqref{S2'eq5-m}`, lines 1430–1431). -/
theorem s2prime_high_generalM {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (ht_nz : ∀ i : Fin m, t i ≠ 0) (n : ℕ)
    {ℓ : ℕ} (hℓ1 : m + 3 ≤ ℓ) (hℓ2 : ℓ ≤ 2 * m + 1) :
    ∑ k ∈ Finset.Icc (ℓ - (m + 1)) (m + 1),
        (-(if h : k - 2 < m then ((k - 1 : ℕ) : ℝ) * t ⟨k - 2, h⟩ else 0) +
          laurentCoeffr m α t n (k - 2)) * laurentCoeffr m α t n (ℓ - k - 2) =
      recBeta m α t n *
        ∑ k ∈ Finset.Icc (ℓ - (m + 1)) (m + 1),
          laurentCoeffR m α t n (k - 2) * laurentCoeffR m α t (n - 1) (ℓ - k - 2) := by
  have hraw := raw_s2prime_coeff α ht n (ℓ := ℓ) (by omega)
  simp only [show ∀ j, rawA m α t j ℓ = 0 from fun j ↦ rawA_of_ge α t j (by omega),
    Finset.sum_const_zero, add_zero] at hraw
  rw [sum_range_eq_Icc_of_vanish (a := ℓ - (m + 1)) (b := m + 1) (by omega) _
      (fun k hk ↦ by rw [rawB_of_ge α t n (k := ℓ - k) (by omega), mul_zero])
      (fun k hk ↦ by rw [rawB_of_ge α t n (k := k) (by omega), rawV_of_ge α t (k := k) (by omega),
        add_zero, zero_mul]),
    sum_range_eq_Icc_of_vanish (a := ℓ - (m + 1)) (b := m + 1) (by omega) _
      (fun k hk ↦ by rw [rawA_of_ge α t (n - 1) (k := ℓ - k) (by omega), mul_zero])
      (fun k hk ↦ by rw [rawA_of_ge α t n (k := k) (by omega), zero_mul]),
    s2prime_mid_sum_lhs α ht_nz n ℓ _ _ (by omega) (by omega),
    s2prime_mid_sum_rhs α ht_nz n ℓ _ _ (by omega) (by omega)] at hraw
  exact hraw

/-- `(S_2')` at `z^{-(2m+2)}` (`\eqref{S2'eq6-m}`, line 1435):
`r_{n,1} (r_{n,1} - t_1) = β_n R_{n,1} R_{n-1,1}`. -/
theorem s2prime_top_generalM {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (n : ℕ) :
    auxr m α t n ⟨0, hm⟩ * (auxr m α t n ⟨0, hm⟩ - t ⟨0, hm⟩) =
      recBeta m α t n * auxR m α t n ⟨0, hm⟩ * auxR m α t (n - 1) ⟨0, hm⟩ := by
  have hraw := raw_s2prime_coeff α ht n (ℓ := 2 * m + 2) le_rfl
  simp only [show ∀ j, rawA m α t j (2 * m + 2) = 0 from fun j ↦ rawA_of_ge α t j (by omega),
    Finset.sum_const_zero, add_zero] at hraw
  rw [sum_range_eq_Icc_of_vanish (a := m + 1) (b := m + 1) (by omega) _
      (fun k hk ↦ by rw [rawB_of_ge α t n (k := 2 * m + 2 - k) (by omega), mul_zero])
      (fun k hk ↦ by rw [rawB_of_ge α t n (k := k) (by omega), rawV_of_ge α t (k := k) (by omega),
        add_zero, zero_mul]),
    sum_range_eq_Icc_of_vanish (a := m + 1) (b := m + 1) (by omega) _
      (fun k hk ↦ by rw [rawA_of_ge α t (n - 1) (k := 2 * m + 2 - k) (by omega), mul_zero])
      (fun k hk ↦ by rw [rawA_of_ge α t n (k := k) (by omega), zero_mul]),
    Finset.Icc_self, Finset.sum_singleton, Finset.sum_singleton,
    show 2 * m + 2 - (m + 1) = m + 1 by omega] at hraw
  have hm1 : m + 1 = (m - 1) + 2 := by omega
  have hV1 : rawV m α t (m + 1) = -((m : ℝ) * t ⟨m - 1, Nat.sub_lt hm one_pos⟩) := by
    rw [rawV_of_two_le α t (by omega), show m + 1 - 2 = m - 1 by omega,
      show m + 1 - 1 = m by omega, dite_eq_left (Nat.sub_lt hm one_pos)]
  have hB1 : rawB m α t n (m + 1) = rawShifted m t (intr m α t n) (m - 1) := by rw [hm1]; rfl
  have hA1 : ∀ r, rawA m α t r (m + 1) = rawShifted m t (intR m α t r) (m - 1) := fun _ ↦ by
    rw [hm1]; rfl
  rw [hV1, hB1, hA1 n, hA1 (n - 1)] at hraw
  have htr := t_zero_mul_rawShifted_last hm t (intr m α t n)
  have htRn := t_zero_mul_rawShifted_last hm t (intR m α t n)
  have htRnm := t_zero_mul_rawShifted_last hm t (intR m α t (n - 1))
  rw [← auxr_eq_mul_intr] at htr; rw [← auxR_eq_mul_intR] at htRn htRnm
  set c : ℝ := (m : ℝ) * t ⟨m - 1, Nat.sub_lt hm one_pos⟩
  have heq : c ^ 2 * (auxr m α t n ⟨0, hm⟩ * (auxr m α t n ⟨0, hm⟩ - t ⟨0, hm⟩)) =
      c ^ 2 * (recBeta m α t n * auxR m α t n ⟨0, hm⟩ * auxR m α t (n - 1) ⟨0, hm⟩) := by
    linear_combination t ⟨0, hm⟩ ^ 2 * hraw -
      (t ⟨0, hm⟩ * rawShifted m t (intr m α t n) (m - 1) + c * auxr m α t n ⟨0, hm⟩ -
        c * t ⟨0, hm⟩) * htr +
      recBeta m α t n * (t ⟨0, hm⟩ * rawShifted m t (intR m α t (n - 1)) (m - 1)) * htRn +
      recBeta m α t n * (c * auxR m α t n ⟨0, hm⟩) * htRnm
  exact mul_left_cancel₀
    (pow_ne_zero 2 (mul_ne_zero (by positivity) (mem_validParam.mp ht).ne')) heq

/-! ### Section 6.2: Parameter derivatives, Toda-like equations, and `H_n` -/

/-- Subleading-coefficient sum identity (`\eqref{psumR-m}`):
`p(n, t) = -n (n + α) - ∑_{j < n} ∑_i R_{j,i}`. -/
theorem subleadingP_eq_neg_sum_auxR {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (n : ℕ) :
    subleadingP m α t n =
      -(n : ℝ) * ((n : ℝ) + α) - ∑ j ∈ Finset.range n, ∑ i : Fin m, auxR m α t j i := by
  have hlin : ∑ j ∈ Finset.range n, (2 * (j : ℝ) + 1 + α) = (n : ℝ) * ((n : ℝ) + α) := by
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]; ring
  have hsum := sum_recAlpha_eq_neg_subleadingP α ht n
  have hterm : ∑ j ∈ Finset.range n, recAlpha m α t j =
      (∑ j ∈ Finset.range n, (2 * (j : ℝ) + 1 + α)) +
        ∑ j ∈ Finset.range n, ∑ i : Fin m, auxR m α t j i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ recAlpha_eq_generalM α ht j
  linarith

/-- Subleading-coefficient identity (`\eqref{psumr-m}`):
`p(n, t) = ∑_i r_{n,i} - β_n`. -/
theorem subleadingP_eq_sum_auxr_sub_recBeta {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (n : ℕ) :
    subleadingP m α t n = (∑ i : Fin m, auxr m α t n i) - recBeta m α t n := by
  have h1 := subleadingP_eq_neg_sum_auxR α ht n
  have h2 := recBeta_eq_sum_generalM α ht n
  rw [Finset.sum_add_distrib, Finset.sum_comm] at h2
  linarith

private lemma zpow_neg_succ_eq (x : ℝ) (k : ℕ) :
    x ^ (-(((k : ℕ) + 1 : ℤ))) = (x ^ (k + 1))⁻¹ := by
  rw [show (-(((k : ℕ) + 1 : ℤ))) = -(((k + 1 : ℕ) : ℤ)) by push_cast; rfl,
    zpow_neg, zpow_natCast]

/-- Parameter derivative of `log h_n(t)` (`\eqref{Dhp-m}`):
`(i + 1) t_i ∂_{t_i} log h_n(t) = -R_{n,i}(t)`. -/
theorem partialDeriv_log_normSq_generalM {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (n : ℕ) (i : Fin m) :
    ((i : ℕ) + 1 : ℝ) * t i * partialDeriv i (fun s ↦ Real.log (normSq m α s n)) t =
      -auxR m α t n i := by
  have hW := hasWeightParamDeriv_perturbedWeight α ht i
  have hd := hW.deriv_log_normSq hW.eventually_isMonicOrthogonalOn_gramSchmidt n
  have hpt : (fun x ↦ ((monicPoly m α t n).eval x) ^ 2 *
        -(x ^ (-(((i : ℕ) + 1 : ℤ))) * perturbedWeight m α t x)) =
      fun x ↦ -(((monicPoly m α t n).eval x) ^ 2 * perturbedWeight m α t x /
        x ^ ((i : ℕ) + 1)) := by
    ext x; rw [zpow_neg_succ_eq, div_eq_mul_inv]; ring
  rw [partialDeriv_def]
  change ((i : ℕ) + 1 : ℝ) * t i *
      deriv (fun u ↦ Real.log (Polynomial.gramSchmidtNormSq (Set.Ioi 0)
        (perturbedWeight m α (Function.update t i u)) n)) (t i) = -auxR m α t n i
  rw [hd]; simp only [Function.update_eq_self]
  change ((i : ℕ) + 1 : ℝ) * t i *
      ((∫ x in Set.Ioi 0, ((monicPoly m α t n).eval x) ^ 2 *
        -(x ^ (-(((i : ℕ) + 1 : ℤ))) * perturbedWeight m α t x)) / normSq m α t n) =
      -auxR m α t n i
  rw [hpt, MeasureTheory.integral_neg, auxR_def]; ring

/-- Parameter derivative of the subleading coefficient `p(n, t)` (`\eqref{Dhp-m}`, line 1453):
`(i + 1) t_i ∂_{t_i} p(n, t) = r_{n,i}(t)` (for all `n : ℕ`). -/
theorem partialDeriv_subleadingP_generalM {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (n : ℕ) (i : Fin m) :
    ((i : ℕ) + 1 : ℝ) * t i * partialDeriv i (fun s ↦ subleadingP m α s n) t =
      auxr m α t n i := by
  cases n with
  | zero => simp [subleadingP_zero]
  | succ k =>
    have hW := hasWeightParamDeriv_perturbedWeight α ht i
    have hd := hW.deriv_subleadingCoeff hW.eventually_isMonicOrthogonalOn_gramSchmidt
      (Nat.succ_pos k)
    have hpt : (fun x ↦ (monicPoly m α t (k + 1)).eval x * (monicPoly m α t k).eval x *
          -(x ^ (-(((i : ℕ) + 1 : ℤ))) * perturbedWeight m α t x)) =
        fun x ↦ -((monicPoly m α t (k + 1)).eval x * (monicPoly m α t k).eval x *
          perturbedWeight m α t x / x ^ ((i : ℕ) + 1)) := by
      ext x; rw [zpow_neg_succ_eq, div_eq_mul_inv]; ring
    rw [partialDeriv_def]
    change ((i : ℕ) + 1 : ℝ) * t i *
        deriv (fun u ↦ Polynomial.subleadingCoeff
          (Polynomial.gramSchmidtMonicPoly (Set.Ioi 0)
            (perturbedWeight m α (Function.update t i u))) (k + 1)) (t i) =
        auxr m α t (k + 1) i
    rw [hd]; simp only [Function.update_eq_self]
    change ((i : ℕ) + 1 : ℝ) * t i *
        (-(∫ x in Set.Ioi 0, (monicPoly m α t (k + 1)).eval x * (monicPoly m α t k).eval x *
          -(x ^ (-(((i : ℕ) + 1 : ℤ))) * perturbedWeight m α t x)) / normSq m α t k) =
        auxr m α t (k + 1) i
    rw [hpt, MeasureTheory.integral_neg, neg_neg, auxr_succ]; ring

/-- Parameter derivative of `log β_n(t)` (`\eqref{Dbtal-m}`) for `1 ≤ n`:
`(i + 1) t_i ∂_{t_i} log β_n(t) = R_{n-1,i}(t) - R_{n,i}(t)`. -/
theorem partialDeriv_log_recBeta_generalM {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) {n : ℕ} (hn : 1 ≤ n) (i : Fin m) :
    ((i : ℕ) + 1 : ℝ) * t i * partialDeriv i (fun s ↦ Real.log (recBeta m α s n)) t =
      auxR m α t (n - 1) i - auxR m α t n i := by
  have hcongr : partialDeriv i (fun s ↦ Real.log (recBeta m α s n)) t =
      partialDeriv i (fun s ↦ Real.log (normSq m α s n) - Real.log (normSq m α s (n - 1))) t :=
    partialDeriv_congr_of_isOpen (isOpen_validParam m hm) ht (fun s hs ↦ by
      rw [recBeta_eq_normSq_div m α s hn,
        Real.log_div (normSq_ne_zero α hs n) (normSq_ne_zero α hs (n - 1))]) i
  have hdn : DifferentiableAt ℝ (fun u ↦ Real.log (normSq m α (Function.update t i u) n)) (t i) :=
    (hasDerivAt_update_of_contDiffOn (contDiffOn_log_normSq m hm α n)
      (isOpen_validParam m hm) ht i).differentiableAt
  have hdnm : DifferentiableAt ℝ
      (fun u ↦ Real.log (normSq m α (Function.update t i u) (n - 1))) (t i) :=
    (hasDerivAt_update_of_contDiffOn (contDiffOn_log_normSq m hm α (n - 1))
      (isOpen_validParam m hm) ht i).differentiableAt
  rw [hcongr, partialDeriv_sub i hdn hdnm, mul_sub,
    partialDeriv_log_normSq_generalM α ht n i,
    partialDeriv_log_normSq_generalM α ht (n - 1) i]
  ring

/-- Parameter derivative of `β_n(t)` for `1 ≤ n`:
`(i + 1) t_i ∂_{t_i} β_n(t) = β_n(t) * (R_{n-1,i}(t) - R_{n,i}(t))`. -/
theorem partialDeriv_recBeta_generalM {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) {n : ℕ} (hn : 1 ≤ n) (i : Fin m) :
    ((i : ℕ) + 1 : ℝ) * t i * partialDeriv i (fun s ↦ recBeta m α s n) t =
      recBeta m α t n * (auxR m α t (n - 1) i - auxR m α t n i) := by
  have hd : DifferentiableAt ℝ (fun u ↦ recBeta m α (Function.update t i u) n) (t i) :=
    (hasDerivAt_update_of_contDiffOn (contDiffOn_recBeta m hm α n)
      (isOpen_validParam m hm) ht i).differentiableAt
  have hlog := partialDeriv_log_recBeta_generalM α ht hn i
  rw [partialDeriv_log i hd (recBeta_ne_zero α ht hn)] at hlog
  have hβ : recBeta m α t n ≠ 0 := recBeta_ne_zero α ht hn
  field_simp [hβ] at hlog ⊢; linarith

/-- Parameter derivative of `α_n(t)` (`\eqref{Dbtal-m}`, line 1458):
`(i + 1) t_i ∂_{t_i} α_n(t) = r_{n,i}(t) - r_{n+1,i}(t)`. -/
theorem partialDeriv_recAlpha_generalM {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (n : ℕ) (i : Fin m) :
    ((i : ℕ) + 1 : ℝ) * t i * partialDeriv i (fun s ↦ recAlpha m α s n) t =
      auxr m α t n i - auxr m α t (n + 1) i := by
  have hcongr : partialDeriv i (fun s ↦ recAlpha m α s n) t =
      partialDeriv i (fun s ↦ subleadingP m α s n - subleadingP m α s (n + 1)) t :=
    partialDeriv_congr_of_isOpen (isOpen_validParam m hm) ht
      (fun s hs ↦ recAlpha_eq_subleadingP_sub α hs n) i
  have hdn : DifferentiableAt ℝ (fun u ↦ subleadingP m α (Function.update t i u) n) (t i) :=
    (hasDerivAt_update_of_contDiffOn (contDiffOn_subleadingP m hm α n)
      (isOpen_validParam m hm) ht i).differentiableAt
  have hdnp : DifferentiableAt ℝ
      (fun u ↦ subleadingP m α (Function.update t i u) (n + 1)) (t i) :=
    (hasDerivAt_update_of_contDiffOn (contDiffOn_subleadingP m hm α (n + 1))
      (isOpen_validParam m hm) ht i).differentiableAt
  rw [hcongr, partialDeriv_sub i hdn hdnp, mul_sub,
    partialDeriv_subleadingP_generalM α ht n i,
    partialDeriv_subleadingP_generalM α ht (n + 1) i]

/-! #### Euler and Toda differential operators and Proposition 6.2 -/

/-- Weighted Euler differential operator `∑_{i=1}^m i t_i ∂_{t_i}` on `(Fin m → ℝ) → ℝ`. -/
noncomputable def eulerOp (m : ℕ) (f : (Fin m → ℝ) → ℝ) (t : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ((i : ℕ) + 1 : ℝ) * t i * partialDeriv i f t

theorem eulerOp_def (m : ℕ) (f : (Fin m → ℝ) → ℝ) (t : Fin m → ℝ) :
    eulerOp m f t = ∑ i : Fin m, ((i : ℕ) + 1 : ℝ) * t i * partialDeriv i f t :=
  rfl

/-- Second-order Toda differential operator from Proposition 6.2 (line 1469):
`∑_i (i t_i)^2 ∂_{t_i t_i} + ∑_{i < k} i k t_i t_k (∂_{t_i t_k} + ∂_{t_k t_i})
  + ∑_i i (i - 1) t_i ∂_{t_i}` (in 1-indexed notation). -/
noncomputable def todaOp (m : ℕ) (f : (Fin m → ℝ) → ℝ) (t : Fin m → ℝ) : ℝ :=
  (∑ i : Fin m, (((i : ℕ) + 1 : ℝ) * t i) ^ 2 * partialDeriv₂ i i f t) +
    (∑ i : Fin m, ∑ k ∈ Finset.univ.filter (i < ·),
      ((i : ℕ) + 1 : ℝ) * ((k : ℕ) + 1 : ℝ) * t i * t k *
        (partialDeriv₂ i k f t + partialDeriv₂ k i f t)) +
    ∑ i : Fin m, ((i : ℕ) + 1 : ℝ) * ((i : ℕ) : ℝ) * t i * partialDeriv i f t

theorem todaOp_def (m : ℕ) (f : (Fin m → ℝ) → ℝ) (t : Fin m → ℝ) :
    todaOp m f t =
      (∑ i : Fin m, (((i : ℕ) + 1 : ℝ) * t i) ^ 2 * partialDeriv₂ i i f t) +
        (∑ i : Fin m, ∑ k ∈ Finset.univ.filter (i < ·),
          ((i : ℕ) + 1 : ℝ) * ((k : ℕ) + 1 : ℝ) * t i * t k *
            (partialDeriv₂ i k f t + partialDeriv₂ k i f t)) +
        ∑ i : Fin m, ((i : ℕ) + 1 : ℝ) * ((i : ℕ) : ℝ) * t i * partialDeriv i f t :=
  rfl

/-- Congruence of `eulerOp` for functions agreeing on an open set `U`. -/
theorem eulerOp_congr_of_isOpen {m : ℕ} {f g : (Fin m → ℝ) → ℝ} {U : Set (Fin m → ℝ)}
    {t : Fin m → ℝ} (hU : IsOpen U) (ht : t ∈ U) (hfg : ∀ s ∈ U, f s = g s) :
    eulerOp m f t = eulerOp m g t :=
  Finset.sum_congr rfl fun i _ ↦ by rw [partialDeriv_congr_of_isOpen hU ht hfg i]

private lemma sum_sum_eq_diag_add_lt {m : ℕ} (g : Fin m → Fin m → ℝ) :
    ∑ i : Fin m, ∑ k : Fin m, g i k =
      (∑ i : Fin m, g i i) +
        ∑ i : Fin m, ∑ k ∈ Finset.univ.filter (i < ·), (g i k + g k i) := by
  have hpart : ∀ i : Fin m, ∑ k : Fin m, g i k =
      g i i + (∑ k ∈ Finset.univ.filter (i < ·), g i k) +
        ∑ k ∈ Finset.univ.filter (· < i), g i k := fun i ↦ by
    have hsplit : ∀ k : Fin m, g i k = (if k = i then g i i else 0) +
        (if i < k then g i k else 0) + (if k < i then g i k else 0) := fun k ↦ by
      rcases lt_trichotomy k i with hlt | rfl | hgt
      · rw [ite_eq_right (ne_of_lt hlt), ite_eq_right (not_lt_of_gt hlt), ite_eq_left hlt]; ring
      · rw [ite_eq_left rfl, ite_eq_right (lt_irrefl _)]; ring
      · rw [ite_eq_right (ne_of_gt hgt), ite_eq_left hgt, ite_eq_right (not_lt_of_gt hgt)]; ring
    rw [Finset.sum_congr rfl fun k _ ↦ hsplit k]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
  simp_rw [hpart, Finset.sum_add_distrib]
  have hswap : (∑ i : Fin m, ∑ k ∈ Finset.univ.filter (· < i), g i k) =
      ∑ i : Fin m, ∑ k ∈ Finset.univ.filter (i < ·), g k i := by
    calc ∑ i : Fin m, ∑ k ∈ Finset.univ.filter (· < i), g i k
        = ∑ i : Fin m, ∑ k : Fin m, if k < i then g i k else 0 :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_filter _ _
      _ = ∑ k : Fin m, ∑ i : Fin m, if k < i then g i k else 0 := Finset.sum_comm
      _ = ∑ i : Fin m, ∑ k ∈ Finset.univ.filter (i < ·), g k i :=
          Finset.sum_congr rfl fun i _ ↦ (Finset.sum_filter _ _).symm
  rw [hswap, add_assoc]

/-- Operator identity `(E^2 - E) f = todaOp f` for any `C^∞` function `f` on an open set `U`. -/
theorem eulerOp_eulerOp_sub_eulerOp_eq_todaOp {m : ℕ} {f : (Fin m → ℝ) → ℝ}
    {U : Set (Fin m → ℝ)} {t : Fin m → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U)
    (ht : t ∈ U) :
    eulerOp m (eulerOp m f) t - eulerOp m f t = todaOp m f t := by
  have hdiff_coord : ∀ (i k : Fin m),
      DifferentiableAt ℝ (fun u ↦ Function.update t i u k) (t i) := fun i k ↦
    (hasDerivAt_update_of_contDiffOn
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k).contDiff.contDiffOn
      hU ht i).differentiableAt
  have hdiff_pd : ∀ (i k : Fin m),
      DifferentiableAt ℝ (fun u ↦ partialDeriv k f (Function.update t i u)) (t i) := fun i k ↦
    (hasDerivAt_update_of_contDiffOn (contDiffOn_partialDeriv hf hU k) hU ht i).differentiableAt
  have hstep : ∀ i : Fin m, partialDeriv i (eulerOp m f) t =
      ((i : ℕ) + 1 : ℝ) * partialDeriv i f t +
        ∑ k : Fin m, ((k : ℕ) + 1 : ℝ) * t k * partialDeriv₂ i k f t := fun i ↦ by
    rw [show partialDeriv i (eulerOp m f) t =
        ∑ k : Fin m, partialDeriv i (fun s ↦ ((k : ℕ) + 1 : ℝ) * s k * partialDeriv k f s) t from
      partialDeriv_finsetSum Finset.univ i fun k _ ↦
        ((differentiableAt_const _).mul (hdiff_coord i k)).mul (hdiff_pd i k)]
    have hterm : ∀ k : Fin m,
        partialDeriv i (fun s ↦ ((k : ℕ) + 1 : ℝ) * s k * partialDeriv k f s) t =
          (if k = i then ((i : ℕ) + 1 : ℝ) * partialDeriv i f t else 0) +
            ((k : ℕ) + 1 : ℝ) * t k * partialDeriv₂ i k f t := fun k ↦ by
      rw [show (fun s ↦ ((k : ℕ) + 1 : ℝ) * s k * partialDeriv k f s) =
          fun s ↦ ((k : ℕ) + 1 : ℝ) * (s k * partialDeriv k f s) from funext fun _ ↦ by ring,
        partialDeriv_const_mul, partialDeriv_mul i (hdiff_coord i k) (hdiff_pd i k),
        ← partialDeriv₂_def]
      by_cases hki : k = i
      · subst hki; rw [ite_eq_left rfl, partialDeriv_apply_self]; ring
      · rw [ite_eq_right hki, partialDeriv_apply_of_ne hki]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have he2 : eulerOp m (eulerOp m f) t =
      (∑ i : Fin m, (((i : ℕ) + 1 : ℝ) ^ 2 * t i) * partialDeriv i f t) +
        ∑ i : Fin m, ∑ k : Fin m,
          ((i : ℕ) + 1 : ℝ) * ((k : ℕ) + 1 : ℝ) * t i * t k * partialDeriv₂ i k f t := by
    rw [eulerOp_def]; simp_rw [hstep, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [he2, sum_sum_eq_diag_add_lt, eulerOp_def, todaOp_def]
  have h1 : (∑ i : Fin m, (((i : ℕ) + 1 : ℝ) ^ 2 * t i) * partialDeriv i f t) -
        ∑ i : Fin m, ((i : ℕ) + 1 : ℝ) * t i * partialDeriv i f t =
      ∑ i : Fin m, ((i : ℕ) + 1 : ℝ) * ((i : ℕ) : ℝ) * t i * partialDeriv i f t := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdiag : (∑ i : Fin m, ((i : ℕ) + 1 : ℝ) * ((i : ℕ) + 1 : ℝ) * t i * t i *
        partialDeriv₂ i i f t) =
      ∑ i : Fin m, (((i : ℕ) + 1 : ℝ) * t i) ^ 2 * partialDeriv₂ i i f t :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have hoff : (∑ i : Fin m, ∑ k ∈ Finset.univ.filter (i < ·),
        (((i : ℕ) + 1 : ℝ) * ((k : ℕ) + 1 : ℝ) * t i * t k * partialDeriv₂ i k f t +
          ((k : ℕ) + 1 : ℝ) * ((i : ℕ) + 1 : ℝ) * t k * t i * partialDeriv₂ k i f t)) =
      ∑ i : Fin m, ∑ k ∈ Finset.univ.filter (i < ·),
        ((i : ℕ) + 1 : ℝ) * ((k : ℕ) + 1 : ℝ) * t i * t k *
          (partialDeriv₂ i k f t + partialDeriv₂ k i f t) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdiag, hoff]; linarith

/-- **Proposition 6.2** (first equation, line 1464):
`∑_{i=1}^m i t_i ∂_{t_i} α_n = β_n - β_{n+1} + α_n`. -/
theorem toda_recAlpha_generalM {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (n : ℕ) :
    ∑ i : Fin m, ((i : ℕ) + 1 : ℝ) * t i * partialDeriv i (fun s ↦ recAlpha m α s n) t =
      recBeta m α t n - recBeta m α t (n + 1) + recAlpha m α t n := by
  have hsum : ∑ i : Fin m, ((i : ℕ) + 1 : ℝ) * t i * partialDeriv i (fun s ↦ recAlpha m α s n) t =
      (∑ i : Fin m, auxr m α t n i) - ∑ i : Fin m, auxr m α t (n + 1) i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ partialDeriv_recAlpha_generalM α ht n i
  linarith [subleadingP_eq_sum_auxr_sub_recBeta α ht n,
    subleadingP_eq_sum_auxr_sub_recBeta α ht (n + 1), recAlpha_eq_subleadingP_sub α ht n]

/-- **Proposition 6.2** (second equation, line 1465) for `1 ≤ n`:
`∑_{i=1}^m i t_i ∂_{t_i} log β_n = α_{n-1} - α_n + 2`. -/
theorem toda_log_recBeta_generalM {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) {n : ℕ} (hn : 1 ≤ n) :
    ∑ i : Fin m, ((i : ℕ) + 1 : ℝ) * t i * partialDeriv i (fun s ↦ Real.log (recBeta m α s n)) t =
      recAlpha m α t (n - 1) - recAlpha m α t n + 2 := by
  have hsum : ∑ i : Fin m, ((i : ℕ) + 1 : ℝ) * t i *
        partialDeriv i (fun s ↦ Real.log (recBeta m α s n)) t =
      (∑ i : Fin m, auxR m α t (n - 1) i) - ∑ i : Fin m, auxR m α t n i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ partialDeriv_log_recBeta_generalM α ht hn i
  have hα0 := recAlpha_eq_generalM α ht (n - 1)
  rw [show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 by rw [Nat.cast_sub hn, Nat.cast_one]] at hα0
  linarith [recAlpha_eq_generalM α ht n]

/-- **Proposition 6.2** (second-order Toda-like equation, line 1469) for `1 ≤ n`:
`todaOp m (log β_n) t = β_{n-1} - 2 β_n + β_{n+1} - 2`. -/
theorem toda_secondOrder_log_recBeta_generalM {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) {n : ℕ} (hn : 1 ≤ n) :
    todaOp m (fun s ↦ Real.log (recBeta m α s n)) t =
      recBeta m α t (n - 1) - 2 * recBeta m α t n + recBeta m α t (n + 1) - 2 := by
  have hop := eulerOp_eulerOp_sub_eulerOp_eq_todaOp (contDiffOn_log_recBeta m hm α hn)
    (isOpen_validParam m hm) ht
  have he1 : eulerOp m (fun s ↦ Real.log (recBeta m α s n)) t =
      recAlpha m α t (n - 1) - recAlpha m α t n + 2 := toda_log_recBeta_generalM α ht hn
  have hcongr : eulerOp m (eulerOp m (fun s ↦ Real.log (recBeta m α s n))) t =
      eulerOp m (fun s ↦ recAlpha m α s (n - 1) - recAlpha m α s n + 2) t :=
    eulerOp_congr_of_isOpen (isOpen_validParam m hm) ht
      fun _ hs ↦ toda_log_recBeta_generalM α hs hn
  have he2 : eulerOp m (fun s ↦ recAlpha m α s (n - 1) - recAlpha m α s n + 2) t =
      eulerOp m (fun s ↦ recAlpha m α s (n - 1)) t - eulerOp m (fun s ↦ recAlpha m α s n) t := by
    rw [eulerOp_def, eulerOp_def, eulerOp_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hd0 := (hasDerivAt_update_of_contDiffOn (contDiffOn_recAlpha m hm α (n - 1))
      (isOpen_validParam m hm) ht i).differentiableAt
    have hd1 := (hasDerivAt_update_of_contDiffOn (contDiffOn_recAlpha m hm α n)
      (isOpen_validParam m hm) ht i).differentiableAt
    rw [partialDeriv_add i (hd0.sub hd1) (differentiableAt_const _),
      partialDeriv_sub i hd0 hd1, partialDeriv_const, add_zero, mul_sub]
  have hta0 := toda_recAlpha_generalM α ht (n - 1)
  rw [Nat.sub_add_cancel hn] at hta0
  have hta1 := toda_recAlpha_generalM α ht n
  rw [← hop, hcongr, he2, he1]
  change (∑ i : Fin m, ((i : ℕ) + 1 : ℝ) * t i *
        partialDeriv i (fun s ↦ recAlpha m α s (n - 1)) t) -
      (∑ i : Fin m, ((i : ℕ) + 1 : ℝ) * t i * partialDeriv i (fun s ↦ recAlpha m α s n) t) -
      (recAlpha m α t (n - 1) - recAlpha m α t n + 2) = _
  linarith

/-! #### Logarithmic derivative `H_n(\vec{t})` of the Hankel determinant -/

/-- The weighted logarithmic derivative of the Hankel determinant (Section 6.2, line 1476):
`H_n(t) = ∑_{i=1}^m i t_i ∂_{t_i} log D_n(t)`. -/
noncomputable def logHankelDeriv (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (n : ℕ) : ℝ :=
  ∑ i : Fin m, ((i : ℕ) + 1 : ℝ) * t i * partialDeriv i (fun s ↦ Real.log (hankelDet m α s n)) t

theorem logHankelDeriv_def (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (n : ℕ) :
    logHankelDeriv m α t n =
      ∑ i : Fin m,
        ((i : ℕ) + 1 : ℝ) * t i * partialDeriv i (fun s ↦ Real.log (hankelDet m α s n)) t :=
  rfl

/-- `logHankelDeriv m α t n` is the Euler operator applied to `s ↦ log (hankelDet m α s n)`. -/
theorem logHankelDeriv_eq_eulerOp (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (n : ℕ) :
    logHankelDeriv m α t n = eulerOp m (fun s ↦ Real.log (hankelDet m α s n)) t :=
  rfl

/-- Auxiliary-sum formula for `H_n(t)` (`\eqref{Hn-m}`):
`H_n(t) = -∑_i ∑_{j < n} R_{j,i}`. -/
theorem logHankelDeriv_eq_neg_sum_auxR {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (n : ℕ) :
    logHankelDeriv m α t n = -∑ i : Fin m, ∑ j ∈ Finset.range n, auxR m α t j i := by
  rw [logHankelDeriv_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcongr : partialDeriv i (fun s ↦ Real.log (hankelDet m α s n)) t =
      partialDeriv i (fun s ↦ ∑ j ∈ Finset.range n, Real.log (normSq m α s j)) t :=
    partialDeriv_congr_of_isOpen (isOpen_validParam m hm) ht (fun s hs ↦ by
      rw [hankelDet_eq_prod_normSq α hs n, Real.log_prod fun j _ ↦ normSq_ne_zero α hs j]) i
  rw [hcongr, partialDeriv_finsetSum (Finset.range n) i fun j _ ↦
      (hasDerivAt_update_of_contDiffOn (contDiffOn_log_normSq m hm α j)
        (isOpen_validParam m hm) ht i).differentiableAt,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ partialDeriv_log_normSq_generalM α ht j i

/-- Relation between `H_n(t)` and the subleading coefficient `p(n, t)` (`\eqref{Hnpn-m}`):
`H_n(t) = p(n, t) + n (n + α)`. -/
theorem logHankelDeriv_eq_subleadingP_add {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (n : ℕ) :
    logHankelDeriv m α t n = subleadingP m α t n + (n : ℝ) * ((n : ℝ) + α) := by
  have hH := logHankelDeriv_eq_neg_sum_auxR α ht n
  have hp := subleadingP_eq_neg_sum_auxR α ht n
  rw [Finset.sum_comm] at hH
  linarith

/-- Smoothness of `t ↦ logHankelDeriv m α t n` on `ValidParam m hm`. -/
theorem contDiffOn_logHankelDeriv (m : ℕ) (hm : 1 ≤ m) (α : ℝ) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun s ↦ logHankelDeriv m α s n) (ValidParam m hm) :=
  ((contDiffOn_subleadingP m hm α n).add contDiffOn_const).congr
    fun _ hs ↦ logHankelDeriv_eq_subleadingP_add α hs n

/-- Coordinate partial derivatives of `H_n(t)` (`\eqref{Hnrn-m}`):
`(i + 1) t_i ∂_{t_i} H_n(t) = r_{n,i}(t)`. -/
theorem partialDeriv_logHankelDeriv_generalM {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (n : ℕ) (i : Fin m) :
    ((i : ℕ) + 1 : ℝ) * t i * partialDeriv i (fun s ↦ logHankelDeriv m α s n) t =
      auxr m α t n i := by
  have hcongr : partialDeriv i (fun s ↦ logHankelDeriv m α s n) t =
      partialDeriv i (fun s ↦ subleadingP m α s n + (n : ℝ) * ((n : ℝ) + α)) t :=
    partialDeriv_congr_of_isOpen (isOpen_validParam m hm) ht
      (fun _ hs ↦ logHankelDeriv_eq_subleadingP_add α hs n) i
  have hd : DifferentiableAt ℝ (fun u ↦ subleadingP m α (Function.update t i u) n) (t i) :=
    (hasDerivAt_update_of_contDiffOn (contDiffOn_subleadingP m hm α n)
      (isOpen_validParam m hm) ht i).differentiableAt
  rw [hcongr, partialDeriv_add i hd (differentiableAt_const _), partialDeriv_const, add_zero,
    partialDeriv_subleadingP_generalM α ht n i]

/-- Expression for `β_n(t)` in terms of `H_n(t)` and its Euler derivative (`\eqref{btHn-m}`):
`β_n = (∑_i i t_i ∂_{t_i}) H_n - H_n + n (n + α)`. -/
theorem recBeta_eq_eulerOp_logHankelDeriv {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (n : ℕ) :
    recBeta m α t n =
      eulerOp m (fun s ↦ logHankelDeriv m α s n) t - logHankelDeriv m α t n +
        (n : ℝ) * ((n : ℝ) + α) := by
  have heu : eulerOp m (fun s ↦ logHankelDeriv m α s n) t = ∑ i : Fin m, auxr m α t n i :=
    Finset.sum_congr rfl fun i _ ↦ partialDeriv_logHankelDeriv_generalM α ht n i
  have hp := subleadingP_eq_sum_auxr_sub_recBeta α ht n
  have hH := logHankelDeriv_eq_subleadingP_add α ht n
  linarith

end Papers.arxiv_2603_00391

end
