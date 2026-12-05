module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung Park, Sangjin Lee, Kyunghyun Baek,
   "Dual channel multi-product formulas", arXiv:2602.01713v1, https://arxiv.org/abs/2602.01713v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_01713.LogExpansion

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.CStarAlgebra.Basic

/-!
# Concrete Product Formulas and Folded Error Scaling

This module proves the order-of-accuracy theorems for the concrete product formulas reviewed
in Section 2 of Seung Park, Sangjin Lee, and Kyunghyun Baek, *"Dual channel multi-product
formulas"* (`arXiv:2602.01713`, Eq. `eq:trot_1st` and lines 73–85).

## Main results

* `firstOrderPF_isProductFormula`: the first-order Lie–Trotter formula
  `T₁(t) = ∏_{j=1}^N exp(-i t H_j)` satisfies `T₁(t) = U(t) + O(t^2)` (Eq. `eq:trot_1st`).
* `secondOrderPF_isProductFormula`: the second-order symmetric formula
  `T₂(t) = T₁(t / 2) T₁†(-t / 2)` satisfies `T₂(t) = U(t) + O(t^3)` (line 73).
* `isProductFormula_succ_of_isSymmetric`: any symmetric odd-order product formula
  automatically upgrades from order `2k + 1` to order `2k + 2`.
* `suzukiStep_isProductFormula`, `suzukiPF_isProductFormula`: Suzuki's recursive construction
  `T_{2k+2}(t) = T_{2k}(γ_k t)^2 T_{2k}((1 - 4 γ_k) t) T_{2k}(γ_k t)^2` achieves order
  `2k + 2` for every `k ≥ 1` (lines 79–82).
* `foldedPF_error_bound`, `foldedPF_isProductFormula`: the `n`-folded product formula satisfies
  the uniform bound `‖T^n(t / n) - U(t)‖ ≤ C * (|t|^(α + 1) / n^α)` for small `|t| / n`
  (line 84).
-/

public section

open Filter Topology Asymptotics Finset

noncomputable section

namespace Papers.arxiv_2602_01713

variable {A : Type*} [CStarAlgebra A]

/-! ### Helper: upgrading a symmetric odd-order PF by one order -/

/-- Any symmetric unitary product formula of odd order `α` automatically has order `α + 1`,
since its `(α + 1)`-st generator coefficient has even index and therefore vanishes. -/
theorem isProductFormula_succ_of_isSymmetric {H : A} {α : ℕ} (hα : 1 ≤ α) (hα_odd : Odd α)
    {T : ℝ → A} (hT : IsProductFormula H α T) (hSym : IsSymmetricPF T) :
    IsProductFormula H (α + 1) T where
  analyticAt_zero := hT.analyticAt_zero
  mem_unitary := hT.mem_unitary
  isBigO_sub := by
    have hdiff_an : AnalyticAt ℝ (fun t : ℝ ↦ T t - timeEvolution H t) 0 :=
      hT.analyticAt_zero.sub (timeEvolution_analyticAt H 0)
    refine (isBigO_pow_iff_pfCoeff_eq_zero hdiff_an (α + 2)).mpr fun q hq ↦ ?_
    rw [pfCoeff_sub hT.analyticAt_zero (timeEvolution_analyticAt H 0) q]
    have h1 : foldedPF T 1 = T := by
      ext t; simp [foldedPF_eq]
    rcases q with _ | q
    · have hT0 : pfCoeff T 0 = 1 := by
        have h := foldedPF_pfCoeff_zero hT 1
        rwa [h1] at h
      have hU0 : pfCoeff (timeEvolution H) 0 = 1 := by
        simp [pfCoeff_timeEvolution]
      rw [hT0, hU0, sub_self]
    · have hcoeff : pfCoeff T (q + 1) =
          pfCoeff (timeEvolution H) (q + 1) +
            ∑ p ∈ Finset.Ico α (q + 1), ((1 : ℝ)⁻¹) ^ p • errorCoeffD (logCoeff T) (q + 1) p := by
        have h := foldedPF_pfCoeff_eq hα hT (le_refl 1) (Nat.succ_pos q)
        rw [h1] at h
        simpa only [Nat.cast_one, Nat.succ_eq_add_one] using h
      rw [hcoeff, add_sub_cancel_left]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hp_mem := Finset.mem_Ico.mp hp
      have hp_eq : p = α := by omega
      subst hp_eq
      have hD0 : errorCoeffD (logCoeff T) (q + 1) p = 0 :=
        errorCoeffD_odd_eq_zero (fun k hk ↦ logCoeff_even_eq_zero_of_isSymmetric hT hSym hk) hα_odd
      rw [hD0, smul_zero]

/-! ### First-order and second-order Trotter product formulas -/

/-- `firstOrderPF Hs` is real-analytic at `0`. -/
theorem firstOrderPF_analyticAt (Hs : List A) : AnalyticAt ℝ (firstOrderPF Hs) 0 := by
  induction Hs with
  | nil =>
    have : firstOrderPF ([] : List A) = fun _ ↦ (1 : A) := by ext t; simp
    rw [this]
    exact analyticAt_const
  | cons H rest ih =>
    have : firstOrderPF (H :: rest) = fun t ↦ timeEvolution H t * firstOrderPF rest t := by
      ext t; simp
    rw [this]
    exact (timeEvolution_analyticAt H 0).mul ih

private lemma pfCoeff_const_val (c : A) (q : ℕ) :
    pfCoeff (fun _ : ℝ ↦ c) q = if q = 0 then c else 0 := by
  rw [pfCoeff_eq_coeff (hasFPowerSeriesAt_const (𝕜 := ℝ) (e := (0 : ℝ)) (c := c)) q,
    FormalMultilinearSeries.coeff]
  rcases q with _ | q
  · simp
  · simp

/-- First-order Taylor coefficients of `firstOrderPF Hs` at `0`: `0`-th is `1` and `1`-st is
`-i ∑ H_j`. -/
private theorem firstOrderPF_pfCoeff_zero_one (Hs : List A) :
    pfCoeff (firstOrderPF Hs) 0 = 1 ∧
      pfCoeff (firstOrderPF Hs) 1 = -(Complex.I • Hs.sum) := by
  induction Hs with
  | nil =>
    have heq : firstOrderPF ([] : List A) = fun _ ↦ (1 : A) := by ext t; simp
    rw [heq]
    simp [pfCoeff_const_val]
  | cons H rest ih =>
    have heq : firstOrderPF (H :: rest) = fun t ↦ timeEvolution H t * firstOrderPF rest t := by
      ext t; simp
    rw [heq]
    have hH := timeEvolution_analyticAt H 0
    have hR := firstOrderPF_analyticAt rest
    constructor
    · rw [pfCoeff_mul hH hR 0, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
        pfCoeff_timeEvolution, ih.1]
      simp
    · rw [pfCoeff_mul hH hR 1, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
        Finset.sum_singleton]
      simp only [Nat.zero_add, pfCoeff_timeEvolution, ih.1, ih.2, Nat.factorial_zero,
        Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_zero, pow_one, one_mul, mul_one,
        List.sum_cons, smul_add, neg_add]
      abel

/-- The first-order Lie–Trotter product formula `T₁(t) = ∏ exp(-i t H_j)` is a 1st-order
product formula for `H = ∑ H_j` (Section 2, Eq. `eq:trot_1st`). -/
theorem firstOrderPF_isProductFormula {Hs : List A} (hHs : ∀ H ∈ Hs, IsSelfAdjoint H) :
    IsProductFormula Hs.sum 1 (firstOrderPF Hs) where
  analyticAt_zero := firstOrderPF_analyticAt Hs
  mem_unitary := firstOrderPF_mem_unitary hHs
  isBigO_sub := by
    have hdiff : AnalyticAt ℝ (fun t : ℝ ↦ firstOrderPF Hs t - timeEvolution Hs.sum t) 0 :=
      (firstOrderPF_analyticAt Hs).sub (timeEvolution_analyticAt Hs.sum 0)
    refine (isBigO_pow_iff_pfCoeff_eq_zero hdiff 2).mpr fun q hq ↦ ?_
    rw [pfCoeff_sub (firstOrderPF_analyticAt Hs) (timeEvolution_analyticAt Hs.sum 0) q]
    have h01 := firstOrderPF_pfCoeff_zero_one Hs
    interval_cases q
    · rw [h01.1, pfCoeff_timeEvolution]
      simp
    · rw [h01.2, pfCoeff_timeEvolution]
      simp

/-- The second-order symmetric Trotter formula `T₂(t) = T₁(t / 2) T₁†(-t / 2)` is a 2nd-order
symmetric product formula for `H = ∑ H_j` (Section 2, line 73). -/
theorem secondOrderPF_isProductFormula {Hs : List A} (hHs : ∀ H ∈ Hs, IsSelfAdjoint H) :
    IsProductFormula Hs.sum 2 (secondOrderPF Hs) := by
  have hHsum : IsSelfAdjoint Hs.sum := by
    induction Hs with
    | nil => simp [IsSelfAdjoint]
    | cons H rest ih =>
      rw [List.sum_cons]
      exact (hHs H List.mem_cons_self).add
        (ih fun K hK ↦ hHs K (List.mem_cons_of_mem H hK))
  have hT1 : IsProductFormula Hs.sum 1 (firstOrderPF Hs) := firstOrderPF_isProductFormula hHs
  have hT1bar : IsProductFormula Hs.sum 1 (dualChannel (firstOrderPF Hs)) := hT1.dualChannel hHsum
  have hhalf_an : AnalyticAt ℝ (fun t : ℝ ↦ (2 : ℝ)⁻¹ * t) 0 :=
    ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ).analyticAt 0
  have h1_an : AnalyticAt ℝ (fun t : ℝ ↦ firstOrderPF Hs (t / 2)) 0 := by
    have heq : (fun t : ℝ ↦ firstOrderPF Hs (t / 2)) =
        fun t : ℝ ↦ firstOrderPF Hs ((2 : ℝ)⁻¹ * t) := by
      ext t; rw [div_eq_inv_mul]
    rw [heq]
    exact (by simpa using hT1.analyticAt_zero : AnalyticAt ℝ (firstOrderPF Hs) ((2 : ℝ)⁻¹ * 0)).comp
      hhalf_an
  have h2_an : AnalyticAt ℝ (fun t : ℝ ↦ dualChannel (firstOrderPF Hs) (t / 2)) 0 := by
    have heq : (fun t : ℝ ↦ dualChannel (firstOrderPF Hs) (t / 2)) =
        fun t : ℝ ↦ dualChannel (firstOrderPF Hs) ((2 : ℝ)⁻¹ * t) := by
      ext t; rw [div_eq_inv_mul]
    rw [heq]
    exact (by simpa using hT1bar.analyticAt_zero :
      AnalyticAt ℝ (dualChannel (firstOrderPF Hs)) ((2 : ℝ)⁻¹ * 0)).comp hhalf_an
  have hT2_an : AnalyticAt ℝ (secondOrderPF Hs) 0 := by
    have heq : secondOrderPF Hs =
        fun t : ℝ ↦ firstOrderPF Hs (t / 2) * dualChannel (firstOrderPF Hs) (t / 2) := by
      ext t; exact secondOrderPF_eq Hs t
    rw [heq]
    exact h1_an.mul h2_an
  have hT2_ord1 : IsProductFormula Hs.sum 1 (secondOrderPF Hs) := by
    refine ⟨hT2_an, secondOrderPF_mem_unitary hHs, ?_⟩
    have hdiff : AnalyticAt ℝ (fun t : ℝ ↦ secondOrderPF Hs t - timeEvolution Hs.sum t) 0 :=
      hT2_an.sub (timeEvolution_analyticAt Hs.sum 0)
    refine (isBigO_pow_iff_pfCoeff_eq_zero hdiff 2).mpr fun q hq ↦ ?_
    rw [pfCoeff_sub hT2_an (timeEvolution_analyticAt Hs.sum 0) q]
    have hmul_eq : secondOrderPF Hs =
        fun t : ℝ ↦ firstOrderPF Hs (t / 2) * dualChannel (firstOrderPF Hs) (t / 2) := by
      ext t; exact secondOrderPF_eq Hs t
    rw [hmul_eq, pfCoeff_mul h1_an h2_an q]
    have h1_c : ∀ k, pfCoeff (fun t : ℝ ↦ firstOrderPF Hs (t / 2)) k =
        ((2 : ℝ)⁻¹) ^ k • pfCoeff (firstOrderPF Hs) k := by
      intro k
      have heq : (fun t : ℝ ↦ firstOrderPF Hs (t / 2)) =
          fun t : ℝ ↦ firstOrderPF Hs ((2 : ℝ)⁻¹ * t) := by
        ext t; rw [div_eq_inv_mul]
      rw [heq, pfCoeff_comp_mul hT1.analyticAt_zero]
    have h2_c : ∀ k, pfCoeff (fun t : ℝ ↦ dualChannel (firstOrderPF Hs) (t / 2)) k =
        ((2 : ℝ)⁻¹) ^ k • pfCoeff (dualChannel (firstOrderPF Hs)) k := by
      intro k
      have heq : (fun t : ℝ ↦ dualChannel (firstOrderPF Hs) (t / 2)) =
          fun t : ℝ ↦ dualChannel (firstOrderPF Hs) ((2 : ℝ)⁻¹ * t) := by
        ext t; rw [div_eq_inv_mul]
      rw [heq, pfCoeff_comp_mul hT1bar.analyticAt_zero]
    have hT1_0 : pfCoeff (firstOrderPF Hs) 0 = 1 := (firstOrderPF_pfCoeff_zero_one Hs).1
    have hT1_1 : pfCoeff (firstOrderPF Hs) 1 = -(Complex.I • Hs.sum) :=
      (firstOrderPF_pfCoeff_zero_one Hs).2
    have hT1bar_0 : pfCoeff (dualChannel (firstOrderPF Hs)) 0 = 1 := by
      have h1 : foldedPF (dualChannel (firstOrderPF Hs)) 1 = dualChannel (firstOrderPF Hs) := by
        ext t; simp [foldedPF_eq]
      have h := foldedPF_pfCoeff_zero hT1bar 1
      rwa [h1] at h
    have hT1bar_1 : pfCoeff (dualChannel (firstOrderPF Hs)) 1 = -(Complex.I • Hs.sum) := by
      have h := pfCoeff_eq_zero_of_isBigO_pow
        (hT1bar.analyticAt_zero.sub (timeEvolution_analyticAt Hs.sum 0)) hT1bar.isBigO_sub 1
        (by norm_num)
      change pfCoeff (fun t ↦ dualChannel (firstOrderPF Hs) t - timeEvolution Hs.sum t) 1 = 0 at h
      rw [pfCoeff_sub hT1bar.analyticAt_zero (timeEvolution_analyticAt Hs.sum 0) 1,
        pfCoeff_timeEvolution] at h
      simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one, sub_neg_eq_add] at h
      exact eq_neg_of_add_eq_zero_left h
    interval_cases q
    · rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, h1_c 0, h2_c 0, hT1_0, hT1bar_0,
        pfCoeff_timeEvolution]
      simp
    · rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      simp only [h1_c, h2_c, hT1_0, hT1_1, hT1bar_0, hT1bar_1, pfCoeff_timeEvolution, pow_zero,
        pow_one, one_smul, one_mul, mul_one, Nat.factorial_one, Nat.cast_one, inv_one]
      rw [← add_smul]
      norm_num
  exact isProductFormula_succ_of_isSymmetric (le_refl 1) odd_one hT2_ord1
    (secondOrderPF_isSymmetric Hs)

/-! ### Higher-order Suzuki recursion (Section 2, lines 79–82) -/

/-- Rescaling an `α`-th order PF by `a : ℝ` yields
`T(a t) = U(a t) + (a t)^(α+1) • L_{α+1} + O(t^(α+2))`. -/
private theorem isBigO_pf_rescaled_sub {H : A} {α : ℕ} (hα : 1 ≤ α) {T : ℝ → A}
    (hT : IsProductFormula H α T) (a : ℝ) :
    (fun t : ℝ ↦ T (a * t) - (timeEvolution H (a * t) + (a * t) ^ (α + 1) • logCoeff T (α + 1)))
      =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ (α + 2) := by
  have hmul_an : AnalyticAt ℝ (fun t : ℝ ↦ a * t) 0 :=
    (a • ContinuousLinearMap.id ℝ ℝ).analyticAt 0
  have hTa : AnalyticAt ℝ (fun t : ℝ ↦ T (a * t)) 0 :=
    (by simpa using hT.analyticAt_zero : AnalyticAt ℝ T (a * 0)).comp hmul_an
  have hUa : AnalyticAt ℝ (fun t : ℝ ↦ timeEvolution H (a * t)) 0 :=
    (by simpa using timeEvolution_analyticAt H 0 : AnalyticAt ℝ (timeEvolution H) (a * 0)).comp
      hmul_an
  have hpow_an : AnalyticAt ℝ (fun t : ℝ ↦ (a * t) ^ (α + 1) • logCoeff T (α + 1)) 0 := by
    have h1 : AnalyticAt ℝ (fun t : ℝ ↦ (a * t) ^ (α + 1)) 0 := hmul_an.pow (α + 1)
    exact h1.smul analyticAt_const
  have hdiff_an : AnalyticAt ℝ
      (fun t : ℝ ↦ T (a * t) - (timeEvolution H (a * t) + (a * t) ^ (α + 1) • logCoeff T (α + 1)))
      0 :=
    hTa.sub (hUa.add hpow_an)
  refine (isBigO_pow_iff_pfCoeff_eq_zero hdiff_an (α + 2)).mpr fun q hq ↦ ?_
  have hT_eq : pfCoeff (fun t : ℝ ↦ T (a * t)) q = a ^ q • pfCoeff T q :=
    pfCoeff_comp_mul hT.analyticAt_zero a q
  have hU_eq : pfCoeff (fun t : ℝ ↦ timeEvolution H (a * t)) q =
      a ^ q • pfCoeff (timeEvolution H) q :=
    pfCoeff_comp_mul (timeEvolution_analyticAt H 0) a q
  have hpow_eq : pfCoeff (fun t : ℝ ↦ (a * t) ^ (α + 1) • logCoeff T (α + 1)) q =
      if q = α + 1 then a ^ (α + 1) • logCoeff T (α + 1) else 0 := by
    have hfun : (fun t : ℝ ↦ (a * t) ^ (α + 1) • logCoeff T (α + 1)) =
        fun t : ℝ ↦ (a ^ (α + 1) • (t ^ (α + 1) • logCoeff T (α + 1))) := by
      ext t; rw [mul_pow, smul_smul]
    have hmon_an : AnalyticAt ℝ (fun t : ℝ ↦ t ^ (α + 1) • logCoeff T (α + 1)) 0 :=
      (analyticAt_id.pow (α + 1)).smul analyticAt_const
    rw [hfun, pfCoeff_const_smul hmon_an]
    have hmon_coeff : pfCoeff (fun t : ℝ ↦ t ^ (α + 1) • logCoeff T (α + 1)) q =
        if q = α + 1 then logCoeff T (α + 1) else 0 := by
      have hts : TauCeti.taylorSeries (fun t : ℝ ↦ t ^ (α + 1) • logCoeff T (α + 1)) 0 =
          (PowerSeries.X : PowerSeries A) ^ (α + 1) * PowerSeries.C (logCoeff T (α + 1)) := by
        let f0 : ℝ → A := fun _ ↦ logCoeff T (α + 1)
        have hf0 : AnalyticAt ℝ f0 0 := analyticAt_const
        have hlin_an : AnalyticAt ℝ (fun t : ℝ ↦ t • (1 : A)) 0 :=
          (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (1 : A)).analyticAt 0
        have h1 : (fun t : ℝ ↦ t ^ (α + 1) • logCoeff T (α + 1)) =
            ((fun t : ℝ ↦ t • (1 : A)) ^ (α + 1)) * f0 := by
          ext t
          simp only [Pi.mul_apply, Pi.pow_apply, f0, smul_pow, one_pow, smul_mul_assoc, one_mul]
        rw [h1, TauCeti.taylorSeries_mul (hlin_an.pow (α + 1)) hf0,
          TauCeti.taylorSeries_pow hlin_an (α + 1), TauCeti.taylorSeries_const]
        congr 2
        ext n
        have hsmul1 : PowerSeries.coeff n (TauCeti.taylorSeries (fun t : ℝ ↦ t • (1 : A)) 0) =
            if n = 1 then (1 : A) else 0 := by
          let u : ℝ →L[ℝ] A := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (1 : A)
          have hu : (fun t : ℝ ↦ t • (1 : A)) = u := rfl
          rw [hu, (u.hasFPowerSeriesAt 0).coeff_taylorSeries n, FormalMultilinearSeries.coeff]
          rcases n with _ | _ | n <;> simp [u]
        rw [hsmul1, PowerSeries.coeff_X]
      have hp_eq : pfCoeff (fun t : ℝ ↦ t ^ (α + 1) • logCoeff T (α + 1)) q =
          PowerSeries.coeff q ((PowerSeries.X : PowerSeries A) ^ (α + 1) *
            PowerSeries.C (logCoeff T (α + 1))) := by
        have h := (pfCoeff_eq_coeff hmon_an.choose_spec q).trans
          (hmon_an.choose_spec.coeff_taylorSeries q).symm
        rw [h, hts]
      rw [hp_eq, PowerSeries.coeff_X_pow_mul']
      by_cases hge : α + 1 ≤ q
      · simp only [hge, ↓reduceIte, PowerSeries.coeff_C]
        by_cases hsub : q - (α + 1) = 0
        · have hqeq : q = α + 1 := by omega
          simp [hqeq]
        · have hqne : q ≠ α + 1 := by omega
          simp [hsub, hqne]
      · have hqne : q ≠ α + 1 := by omega
        simp [hge, hqne]
    rw [hmon_coeff]
    split_ifs <;> simp
  have hadd_an : AnalyticAt ℝ
      (fun t ↦ timeEvolution H (a * t) + (a * t) ^ (α + 1) • logCoeff T (α + 1)) 0 :=
    hUa.add hpow_an
  rw [pfCoeff_sub hTa hadd_an q]
  have hadd_c : pfCoeff (fun t ↦ timeEvolution H (a * t) +
      (a * t) ^ (α + 1) • logCoeff T (α + 1)) q =
      pfCoeff (fun t ↦ timeEvolution H (a * t)) q +
        pfCoeff (fun t ↦ (a * t) ^ (α + 1) • logCoeff T (α + 1)) q := by
    have hsum2 := pfCoeff_finset_sum (Finset.univ : Finset (Fin 2))
      (f := fun i t ↦ if i = 0 then timeEvolution H (a * t)
        else (a * t) ^ (α + 1) • logCoeff T (α + 1))
      (fun i _ ↦ by
        fin_cases i
        · simpa using hUa
        · simpa using hpow_an) q
    simpa [Fin.sum_univ_two] using hsum2
  rw [hadd_c, hT_eq, hU_eq, hpow_eq]
  have h1 : foldedPF T 1 = T := by ext t; simp [foldedPF_eq]
  rcases q with _ | q
  · have hT0 : pfCoeff T 0 = 1 := by
      have h := foldedPF_pfCoeff_zero hT 1
      rwa [h1] at h
    have hU0 : pfCoeff (timeEvolution H) 0 = 1 := by simp [pfCoeff_timeEvolution]
    simp [hT0, hU0]
  · have hT_exp : pfCoeff T (q + 1) =
        pfCoeff (timeEvolution H) (q + 1) +
          ∑ p ∈ Finset.Ico α (q + 1), errorCoeffD (logCoeff T) (q + 1) p := by
      have h := foldedPF_pfCoeff_eq hα hT (le_refl 1) (Nat.succ_pos q)
      rw [h1] at h
      simpa using h
    rw [hT_exp, smul_add]
    by_cases hq_eq : q = α
    · subst q
      simp only [↓reduceIte]
      have hIco : Finset.Ico α (α + 1) = {α} := Nat.Ico_succ_singleton α
      rw [hIco, Finset.sum_singleton]
      have hD : errorCoeffD (logCoeff T) (α + 1) α = logCoeff T (α + 1) := by
        rw [errorCoeffD_eq_sum_cFunc (logCoeff T) hα]
        have hsum_eq :
            ∑ l ∈ Finset.range (α + 2), ∑ l' ∈ Finset.Icc 1 (α + 1),
              (if α + 1 - (l + l') = α then cFunc (logCoeff T) (α + 1) l l' else 0) =
            cFunc (logCoeff T) (α + 1) 0 1 := by
          rw [Finset.sum_eq_single 0]
          · rw [Finset.sum_eq_single 1]
            · simp
            · intro l' hl' hne
              have hl'1 : 1 ≤ l' := (Finset.mem_Icc.mp hl').1
              have hcond : α + 1 - l' ≠ α := by omega
              simp [hcond]
            · intro hnot
              exfalso
              exact hnot (Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩)
          · intro l _ hl0
            refine Finset.sum_eq_zero fun l' hl' ↦ ?_
            have hl'1 : 1 ≤ l' := (Finset.mem_Icc.mp hl').1
            have hcond : α + 1 - (l + l') ≠ α := by omega
            simp [hcond]
          · intro hnot
            exfalso
            exact hnot (Finset.mem_range.mpr (by omega))
        rw [hsum_eq, cFunc_zero_one (logCoeff T) (by omega)]
      rw [hD]
      abel
    · have hIco_empty : Finset.Ico α (q + 1) = ∅ :=
        Finset.Ico_eq_empty (by omega)
      have hq_ne : q + 1 ≠ α + 1 := by omega
      rw [hIco_empty, Finset.sum_empty, smul_zero, add_zero,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hq_ne), add_zero, sub_self]

private lemma isBigO_timeEvolution_sub_one (H : A) (a : ℝ) :
    (fun t : ℝ ↦ timeEvolution H (a * t) - 1) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t := by
  have hUa : AnalyticAt ℝ (fun t : ℝ ↦ timeEvolution H (a * t)) 0 :=
    (by simpa using timeEvolution_analyticAt H 0 : AnalyticAt ℝ (timeEvolution H) (a * 0)).comp
      ((a • ContinuousLinearMap.id ℝ ℝ).analyticAt 0)
  have h1 : (fun t : ℝ ↦ timeEvolution H (a * t) - 1) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 1 := by
    refine (isBigO_pow_iff_pfCoeff_eq_zero (hUa.sub analyticAt_const) 1).mpr fun q hq ↦ ?_
    have hq0 : q = 0 := by omega
    subst hq0
    change pfCoeff (fun t : ℝ ↦ timeEvolution H (a * t) - (1 : A)) 0 = 0
    rw [pfCoeff_sub hUa analyticAt_const 0,
      pfCoeff_comp_mul (timeEvolution_analyticAt H 0) a 0, pfCoeff_timeEvolution, pfCoeff_const_val]
    simp
  simpa only [pow_one] using h1

/-- Helper for multiplying two functions matching `U(a t) + c t^m E + O(t^(m+1))`. -/
private theorem isBigO_mul_leading_error {H E : A} {m : ℕ} (hm : 1 ≤ m)
    {f g : ℝ → A} {a b c₁ c₂ : ℝ}
    (hf : (fun t : ℝ ↦ f t - (timeEvolution H (a * t) + c₁ • (t ^ m • E))) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ (m + 1))
    (hg : (fun t : ℝ ↦ g t - (timeEvolution H (b * t) + c₂ • (t ^ m • E))) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ (m + 1)) :
    (fun t : ℝ ↦ f t * g t - (timeEvolution H ((a + b) * t) + (c₁ + c₂) • (t ^ m • E)))
      =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ (m + 1) := by
  let rf : ℝ → A := fun t ↦ f t - (timeEvolution H (a * t) + c₁ • (t ^ m • E))
  let rg : ℝ → A := fun t ↦ g t - (timeEvolution H (b * t) + c₂ • (t ^ m • E))
  have hUa_sub : (fun t : ℝ ↦ timeEvolution H (a * t) - 1) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t :=
    isBigO_timeEvolution_sub_one H a
  have hUb_sub : (fun t : ℝ ↦ timeEvolution H (b * t) - 1) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t :=
    isBigO_timeEvolution_sub_one H b
  have hpow_le : ∀ d : ℕ, m + 1 ≤ d →
      (fun t : ℝ ↦ t ^ d) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ (m + 1) := by
    intro d hd
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
    rw [Metric.mem_ball, dist_zero_right] at ht
    rw [one_mul, norm_pow, norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg t) ht.le hd
  have hUa_bdd : (fun t : ℝ ↦ timeEvolution H (a * t)) =O[𝓝 (0 : ℝ)] fun _ : ℝ ↦ (1 : ℝ) :=
    (((timeEvolution_analyticAt H (a * 0)).continuousAt).comp
      (continuous_const_mul a).continuousAt :
      ContinuousAt (fun t ↦ timeEvolution H (a * t)) 0).isBigO_one ℝ
  have hUb_bdd : (fun t : ℝ ↦ timeEvolution H (b * t)) =O[𝓝 (0 : ℝ)] fun _ : ℝ ↦ (1 : ℝ) :=
    (((timeEvolution_analyticAt H (b * 0)).continuousAt).comp
      (continuous_const_mul b).continuousAt :
      ContinuousAt (fun t ↦ timeEvolution H (b * t)) 0).isBigO_one ℝ
  have hterm1 : (fun t : ℝ ↦ timeEvolution H (a * t) * rg t) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ (m + 1) := by
    simpa using hUa_bdd.mul hg
  have hterm2 : (fun t : ℝ ↦ rf t * timeEvolution H (b * t)) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ (m + 1) := by
    simpa using hf.mul hUb_bdd
  have hterm3 : (fun t : ℝ ↦ (timeEvolution H (a * t) - 1) * (c₂ • (t ^ m • E))) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ (m + 1) := by
    have hE2 : (fun t : ℝ ↦ c₂ • (t ^ m • E)) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ m := by
      refine IsBigO.of_bound (‖c₂‖ * ‖E‖) ?_
      filter_upwards with t
      rw [norm_smul, norm_smul, norm_pow]
      exact le_of_eq (by ring)
    have hmul := hUa_sub.mul hE2
    refine hmul.trans (IsBigO.of_bound 1 ?_)
    filter_upwards with t
    rw [one_mul, ← pow_succ']
  have hterm4 : (fun t : ℝ ↦ (c₁ • (t ^ m • E)) * (timeEvolution H (b * t) - 1)) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ (m + 1) := by
    have hE1 : (fun t : ℝ ↦ c₁ • (t ^ m • E)) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ m := by
      refine IsBigO.of_bound (‖c₁‖ * ‖E‖) ?_
      filter_upwards with t
      rw [norm_smul, norm_smul, norm_pow]
      exact le_of_eq (by ring)
    have hmul := hE1.mul hUb_sub
    refine hmul.trans (IsBigO.of_bound 1 ?_)
    filter_upwards with t
    rw [one_mul, ← pow_succ]
  have hterm5 : (fun t : ℝ ↦ (c₁ • (t ^ m • E)) * (c₂ • (t ^ m • E))) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ (m + 1) := by
    have hE1 : (fun t : ℝ ↦ c₁ • (t ^ m • E)) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ m := by
      refine IsBigO.of_bound (‖c₁‖ * ‖E‖) ?_
      filter_upwards with t
      rw [norm_smul, norm_smul, norm_pow]
      exact le_of_eq (by ring)
    have hE2 : (fun t : ℝ ↦ c₂ • (t ^ m • E)) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ m := by
      refine IsBigO.of_bound (‖c₂‖ * ‖E‖) ?_
      filter_upwards with t
      rw [norm_smul, norm_smul, norm_pow]
      exact le_of_eq (by ring)
    have hmul := hE1.mul hE2
    refine hmul.trans ?_
    simpa only [← pow_add] using hpow_le (m + m) (by omega)
  have hterm6 : (fun t : ℝ ↦ (c₁ • (t ^ m • E)) * rg t) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ (m + 1) := by
    have hE1 : (fun t : ℝ ↦ c₁ • (t ^ m • E)) =O[𝓝 (0 : ℝ)] fun _ : ℝ ↦ (1 : ℝ) :=
      ((continuous_pow m |>.smul continuous_const).const_smul c₁).continuousAt.isBigO_one ℝ
    simpa using hE1.mul hg
  have hterm7 : (fun t : ℝ ↦ rf t * (c₂ • (t ^ m • E))) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ (m + 1) := by
    have hE2 : (fun t : ℝ ↦ c₂ • (t ^ m • E)) =O[𝓝 (0 : ℝ)] fun _ : ℝ ↦ (1 : ℝ) :=
      ((continuous_pow m |>.smul continuous_const).const_smul c₂).continuousAt.isBigO_one ℝ
    simpa using hf.mul hE2
  have hterm8 : (fun t : ℝ ↦ rf t * rg t) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ (m + 1) := by
    refine (hf.mul hg).trans ?_
    simpa only [← pow_add] using hpow_le ((m + 1) + (m + 1)) (by omega)
  have hsum := ((((((hterm1.add hterm2).add hterm3).add hterm4).add hterm5).add hterm6).add
    hterm7).add hterm8
  refine hsum.congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
  dsimp only
  have hf_eq : f t = timeEvolution H (a * t) + c₁ • (t ^ m • E) + rf t := by
    dsimp [rf]; abel
  have hg_eq : g t = timeEvolution H (b * t) + c₂ • (t ^ m • E) + rg t := by
    dsimp [rg]; abel
  have hUab : timeEvolution H ((a + b) * t) =
      timeEvolution H (a * t) * timeEvolution H (b * t) := by
    rw [add_mul, timeEvolution_add]
  rw [hf_eq, hg_eq, hUab, add_smul]
  noncomm_ring
  simp only [smul_add, neg_zsmul, one_zsmul, smul_neg]
  abel

/-- One step of the Suzuki higher-order recursion upgrades a symmetric `(2k)`-th order
product formula (`k ≥ 1`) to a symmetric `(2k + 2)`-th order product formula
(Section 2, lines 79–82). -/
theorem suzukiStep_isProductFormula {H : A} {k : ℕ} (hk : 1 ≤ k) {T : ℝ → A}
    (hT : IsProductFormula H (2 * k) T) (hSym : IsSymmetricPF T) :
    IsProductFormula H (2 * k + 2) (suzukiStep k T) := by
  have h2k : 1 ≤ 2 * k := by omega
  let γ : ℝ := suzukiCoeff k
  let E : A := logCoeff T (2 * k + 1)
  have hT_an : AnalyticAt ℝ (suzukiStep k T) 0 := by
    have heq : suzukiStep k T = fun t : ℝ ↦
        T (γ * t) ^ 2 * T ((1 - 4 * γ) * t) * T (γ * t) ^ 2 := by
      ext t; exact suzukiStep_eq k T t
    rw [heq]
    have h1 : AnalyticAt ℝ (fun t : ℝ ↦ T (γ * t)) 0 :=
      (by simpa using hT.analyticAt_zero : AnalyticAt ℝ T (γ * 0)).comp
        ((γ • ContinuousLinearMap.id ℝ ℝ).analyticAt 0)
    have h2 : AnalyticAt ℝ (fun t : ℝ ↦ T ((1 - 4 * γ) * t)) 0 :=
      (by simpa using hT.analyticAt_zero : AnalyticAt ℝ T ((1 - 4 * γ) * 0)).comp
        (((1 - 4 * γ) • ContinuousLinearMap.id ℝ ℝ).analyticAt 0)
    exact ((h1.pow 2).mul h2).mul (h1.pow 2)
  -- Expand each factor using `isBigO_pf_rescaled_sub` and combine via `isBigO_mul_leading_error`.
  have hγ_step : (fun t : ℝ ↦ T (γ * t) - (timeEvolution H (γ * t) +
      γ ^ (2 * k + 1) • (t ^ (2 * k + 1) • E))) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ (2 * k + 2) := by
    convert isBigO_pf_rescaled_sub h2k hT γ using 1
    ext t
    rw [mul_pow, smul_smul]
  have hmid_step : (fun t : ℝ ↦ T ((1 - 4 * γ) * t) -
      (timeEvolution H ((1 - 4 * γ) * t) +
        (1 - 4 * γ) ^ (2 * k + 1) • (t ^ (2 * k + 1) • E))) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ (2 * k + 2) := by
    convert isBigO_pf_rescaled_sub h2k hT (1 - 4 * γ) using 1
    ext t
    rw [mul_pow, smul_smul]
  have hγ2 := isBigO_mul_leading_error (by omega : 1 ≤ 2 * k + 1) hγ_step hγ_step
  have h123 := isBigO_mul_leading_error (by omega : 1 ≤ 2 * k + 1) hγ2 hmid_step
  have hall := isBigO_mul_leading_error (by omega : 1 ≤ 2 * k + 1) h123 hγ2
  have hsum_a : γ + γ + (1 - 4 * γ) + (γ + γ) = 1 := by ring
  have hsum_c : γ ^ (2 * k + 1) + γ ^ (2 * k + 1) + (1 - 4 * γ) ^ (2 * k + 1) +
      (γ ^ (2 * k + 1) + γ ^ (2 * k + 1)) = 0 := by
    have hcoeff := suzukiCoeff_eq hk
    change 4 * γ ^ (2 * k + 1) + (1 - 4 * γ) ^ (2 * k + 1) = 0 at hcoeff
    linarith
  have hord_odd : IsProductFormula H (2 * k + 1) (suzukiStep k T) := by
    refine ⟨hT_an, suzukiStep_mem_unitary k hT.mem_unitary, ?_⟩
    convert hall using 1
    ext t
    rw [suzukiStep_eq, sq, hsum_a, one_mul, hsum_c, zero_smul, add_zero]
  exact isProductFormula_succ_of_isSymmetric (by omega) ⟨k, rfl⟩ hord_odd
    (suzukiStep_isSymmetric k hSym)

/-- Every recursive Suzuki–Trotter formula `suzukiPF Hs k` is a symmetric `(2k + 2)`-th order
product formula for `H = ∑ H_j` (Section 2, lines 79–82). -/
theorem suzukiPF_isProductFormula {Hs : List A} (hHs : ∀ H ∈ Hs, IsSelfAdjoint H) (k : ℕ) :
    IsProductFormula Hs.sum (2 * k + 2) (suzukiPF Hs k) := by
  induction k with
  | zero =>
    simpa only [suzukiPF_zero, mul_zero, zero_add] using secondOrderPF_isProductFormula hHs
  | succ k ih =>
    rw [suzukiPF_succ]
    have heq : 2 * (k + 1) + 2 = 2 * (k + 1) + 2 := rfl
    have hstep := suzukiStep_isProductFormula (Nat.succ_pos k) ih (suzukiPF_isSymmetric Hs k)
    simpa [Nat.mul_succ, Nat.add_assoc] using hstep

/-! ### Uniform error scaling of `n`-folded product formulas (Section 2, line 84) -/

/-- Telescoping bound `‖a^n - b^n‖ ≤ n * ‖a - b‖` for unitary elements `a, b` in a C*-algebra. -/
private theorem norm_pow_sub_pow_le_of_mem_unitary {a b : A}
    (ha : a ∈ unitary A) (hb : b ∈ unitary A) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ (n : ℝ) * ‖a - b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hdecomp : a ^ (n + 1) - b ^ (n + 1) =
        a * (a ^ n - b ^ n) + (a - b) * b ^ n := by
      rw [pow_succ', pow_succ']
      noncomm_ring
    rw [hdecomp]
    calc ‖a * (a ^ n - b ^ n) + (a - b) * b ^ n‖
        ≤ ‖a * (a ^ n - b ^ n)‖ + ‖(a - b) * b ^ n‖ := norm_add_le _ _
      _ = ‖a ^ n - b ^ n‖ + ‖a - b‖ := by
          rw [CStarRing.norm_mem_unitary_mul (a ^ n - b ^ n) ha,
            CStarRing.norm_mul_mem_unitary (a - b) (Submonoid.pow_mem (unitary A) hb n)]
      _ ≤ (n : ℝ) * ‖a - b‖ + ‖a - b‖ := by linarith
      _ = ((n + 1 : ℕ) : ℝ) * ‖a - b‖ := by push_cast; ring

/-- Uniform `n`-folded Trotter error bound: there exist `C ≥ 0` and `δ > 0` such that for every
`n ≥ 1` and `t : ℝ` with `|t| / n < δ`,
`‖T^n(t / n) - U(t)‖ ≤ C * (|t|^(α + 1) / n^α)` (Section 2, line 84). -/
theorem foldedPF_error_bound {H : A} (hH : IsSelfAdjoint H) {α : ℕ} {T : ℝ → A}
    (hT : IsProductFormula H α T) :
    ∃ C ≥ (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (n : ℕ), 1 ≤ n → ∀ t : ℝ, |t| / (n : ℝ) < δ →
      ‖foldedPF T n t - timeEvolution H t‖ ≤ C * (|t| ^ (α + 1) / (n : ℝ) ^ α) := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp hT.isBigO_sub
  rw [Metric.eventually_nhds_iff] at hC
  obtain ⟨δ, hδ_pos, hδ⟩ := hC
  refine ⟨max C 0, le_max_right C 0, δ, hδ_pos, fun n hn t ht ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hU_pow : timeEvolution H t = (timeEvolution H (t / (n : ℝ))) ^ n := by
    let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
    rw [timeEvolution_eq, timeEvolution_eq, ← NormedSpace.exp_nsmul,
      ← Nat.cast_smul_eq_nsmul ℝ n, smul_smul, mul_div_cancel₀ _ hn_pos.ne']
  rw [foldedPF_eq, hU_pow]
  have hdist : dist (t / (n : ℝ)) 0 < δ := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hn_pos]
    exact ht
  have hstep := hδ hdist
  rw [norm_pow, Real.norm_eq_abs, abs_div, abs_of_pos hn_pos] at hstep
  have hstep' : ‖T (t / (n : ℝ)) - timeEvolution H (t / (n : ℝ))‖ ≤
      max C 0 * (|t| / (n : ℝ)) ^ (α + 1) :=
    hstep.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
  calc ‖T (t / (n : ℝ)) ^ n - timeEvolution H (t / (n : ℝ)) ^ n‖
      ≤ (n : ℝ) * ‖T (t / (n : ℝ)) - timeEvolution H (t / (n : ℝ))‖ :=
        norm_pow_sub_pow_le_of_mem_unitary (hT.mem_unitary _) (timeEvolution_mem_unitary hH _) n
    _ ≤ (n : ℝ) * (max C 0 * (|t| / (n : ℝ)) ^ (α + 1)) :=
        mul_le_mul_of_nonneg_left hstep' hn_pos.le
    _ = max C 0 * (|t| ^ (α + 1) / (n : ℝ) ^ α) := by
        rw [div_pow, pow_succ (n : ℝ) α]
        field_simp [hn_pos.ne']

/-- For any fixed `n ≥ 1`, the `n`-folded PF `T^n(t / n)` is again an `α`-th order product
formula for `H`. -/
theorem foldedPF_isProductFormula {H : A} (hH : IsSelfAdjoint H) {α : ℕ} {T : ℝ → A}
    (hT : IsProductFormula H α T) {n : ℕ} (hn : 1 ≤ n) :
    IsProductFormula H α (foldedPF T n) where
  analyticAt_zero := foldedPF_analyticAt hT n
  mem_unitary := foldedPF_mem_unitary hT.mem_unitary n
  isBigO_sub := by
    obtain ⟨C, hC, δ, hδ, hbound⟩ := foldedPF_error_bound hH hT
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    refine IsBigO.of_bound (C / (n : ℝ) ^ α) ?_
    rw [Metric.eventually_nhds_iff]
    refine ⟨δ * (n : ℝ), by positivity, fun t ht ↦ ?_⟩
    rw [dist_zero_right, Real.norm_eq_abs] at ht
    have hdiv : |t| / (n : ℝ) < δ := (div_lt_iff₀ hn_pos).mpr ht
    have hb := hbound n hn t hdiv
    rw [norm_pow, Real.norm_eq_abs]
    calc ‖foldedPF T n t - timeEvolution H t‖
        ≤ C * (|t| ^ (α + 1) / (n : ℝ) ^ α) := hb
      _ = C / (n : ℝ) ^ α * |t| ^ (α + 1) := by ring

end Papers.arxiv_2602_01713

end
