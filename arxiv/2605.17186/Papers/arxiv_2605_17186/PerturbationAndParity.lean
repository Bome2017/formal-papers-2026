module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua C Chang, "Solving linear-rate ODE
   hierarchies (like master equations) using closures and operator splitting", arXiv:2605.17186,
   https://arxiv.org/abs/2605.17186. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_17186/README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2605_17186.Defs
public import Papers.arxiv_2605_17186.Models

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Duhamel Perturbation Expansion and Pairwise-Annihilation Parity Conservation

Formalizes Section 2.3 (`sec:extensions`), Appendix D (`app:perturbation`,
`eq:perturbation_expansion_app`, `eq:perturbation_correction_app`, `fig:perturbation_app`), and
Appendix G (`app:decision`) of Joshua C. Chang, *"Solving linear-rate ODE hierarchies (like master
equations) using closures and operator splitting"* (`arXiv:2605.17186`).

## Main declarations

- **Duhamel perturbation expansion (`app:perturbation`, `eq:perturbation_expansion_app`,
  `eq:perturbation_correction_app`, `fig:perturbation_app`)**:
  `Papers.arxiv_2605_17186.duhamelPerturbTerm`,
  `Papers.arxiv_2605_17186.continuous_duhamelPerturbTerm`,
  `Papers.arxiv_2605_17186.hasDerivAt_duhamelPerturbTerm_succ`,
  `Papers.arxiv_2605_17186.norm_exp_perturb_sub_partialSum_le`.
- **Pairwise annihilation parity conservation & moment coupling (`sec:extensions`,
  `app:decision`)**:
  `Papers.arxiv_2605_17186.sum_annihilationOp_even`,
  `Papers.arxiv_2605_17186.sum_annihilationOp_odd`,
  `Papers.arxiv_2605_17186.annihilation_even_mass_const`,
  `Papers.arxiv_2605_17186.annihilation_odd_mass_const`,
  `Papers.arxiv_2605_17186.sum_nat_mul_annihilationOp`,
  `Papers.arxiv_2605_17186.annihilationMatrix`,
  `Papers.arxiv_2605_17186.not_isLinearRateGenerator_annihilationMatrix`.
-/

public section

namespace Papers.arxiv_2605_17186

/-! ### 1. Duhamel Perturbation Expansion (`sec:extensions`, `app:perturbation`) -/

section DuhamelPerturbation

/-- Recursive Duhamel perturbation terms (`eq:perturbation_expansion_app`) for `L_ε = A + ε B`:
`p^{(0)}(t) = exp(t A) p₀` and `p^{(k+1)}(t) = ∫₀ᵗ exp((t - s) A) B p^{(k)}(s) ds`. -/
noncomputable def duhamelPerturbTerm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (A B : X →L[ℝ] X) (p₀ : X) : ℕ → ℝ → X
  | 0, t => NormedSpace.exp (t • A) p₀
  | k + 1, t =>
      ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) (B (duhamelPerturbTerm A B p₀ k s))

/-- Continuity of `t ↦ exp(t • A)` for a bounded linear operator `A : X →L[ℝ] X`. -/
private theorem continuous_exp_smul_clm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (A : X →L[ℝ] X) :
    Continuous (fun t : ℝ ↦ NormedSpace.exp (t • A)) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const' A t).continuousAt

/-- Factorization `exp((t - s) • A) = exp(t • A) * exp((-s) • A)` for `A : X →L[ℝ] X`. -/
private theorem exp_sub_smul_eq_mul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (A : X →L[ℝ] X) (t s : ℝ) :
    NormedSpace.exp ((t - s) • A) =
      NormedSpace.exp (t • A) * NormedSpace.exp ((-s) • A) := by
  rw [sub_eq_add_neg]
  exact A.exp_add_smul t (-s)

/-- Exponential operator norm bound `‖exp(T)‖ ≤ Real.exp ‖T‖` on `X →L[ℝ] X`. -/
private theorem norm_exp_clm_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (T : X →L[ℝ] X) :
    ‖NormedSpace.exp T‖ ≤ Real.exp ‖T‖ := by
  have hreal : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) * ‖T‖ ^ n) (Real.exp ‖T‖) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa only [smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖T‖
  rw [← (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) T).tsum_eq]
  refine tsum_of_norm_bounded hreal fun n ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  rcases n with _ | n
  · simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul]
    exact ContinuousLinearMap.norm_id_le
  · exact mul_le_mul_of_nonneg_left (norm_pow_le' T (Nat.succ_pos n)) (by positivity)

/-- Each Duhamel perturbation term `t ↦ duhamelPerturbTerm A B p₀ k t` is continuous on `ℝ`. -/
theorem continuous_duhamelPerturbTerm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (A B : X →L[ℝ] X) (p₀ : X) (k : ℕ) :
    Continuous (duhamelPerturbTerm A B p₀ k) := by
  induction k with
  | zero =>
    exact (continuous_exp_smul_clm A).clm_apply continuous_const
  | succ k ih =>
    have hg : Continuous (fun s : ℝ ↦
        NormedSpace.exp ((-s) • A) (B (duhamelPerturbTerm A B p₀ k s))) :=
      ((continuous_exp_smul_clm A).comp continuous_neg).clm_apply (B.continuous.comp ih)
    have hrew : duhamelPerturbTerm A B p₀ (k + 1) =
        fun t : ℝ ↦ NormedSpace.exp (t • A)
          (∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • A) (B (duhamelPerturbTerm A B p₀ k s))) := by
      ext t
      have hpoint : ∀ s : ℝ, NormedSpace.exp ((t - s) • A) (B (duhamelPerturbTerm A B p₀ k s)) =
          NormedSpace.exp (t • A)
            (NormedSpace.exp ((-s) • A) (B (duhamelPerturbTerm A B p₀ k s))) := fun s ↦ by
        rw [exp_sub_smul_eq_mul]; rfl
      simp_rw [duhamelPerturbTerm, hpoint]
      exact (NormedSpace.exp (t • A)).intervalIntegral_comp_comm (hg.intervalIntegrable 0 t)
    rw [hrew]
    refine (continuous_exp_smul_clm A).clm_apply ?_
    exact intervalIntegral.continuous_primitive (fun a b ↦ hg.intervalIntegrable a b) 0

/-- **Duhamel hierarchy ODE (`eq:perturbation_correction_app`)**:
`d/dt p^{(k+1)}(t) = A p^{(k+1)}(t) + B p^{(k)}(t)` for all `k : ℕ` and `t : ℝ`. -/
theorem hasDerivAt_duhamelPerturbTerm_succ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (A B : X →L[ℝ] X) (p₀ : X) (k : ℕ) (t : ℝ) :
    HasDerivAt (duhamelPerturbTerm A B p₀ (k + 1))
      (A (duhamelPerturbTerm A B p₀ (k + 1) t) + B (duhamelPerturbTerm A B p₀ k t)) t := by
  let g : ℝ → X := fun s ↦ NormedSpace.exp ((-s) • A) (B (duhamelPerturbTerm A B p₀ k s))
  let G : ℝ → X := fun u ↦ ∫ s in (0 : ℝ)..u, g s
  have hg_cont : Continuous g :=
    ((continuous_exp_smul_clm A).comp continuous_neg).clm_apply
      (B.continuous.comp (continuous_duhamelPerturbTerm A B p₀ k))
  have hrew : duhamelPerturbTerm A B p₀ (k + 1) = fun u : ℝ ↦ NormedSpace.exp (u • A) (G u) := by
    ext u
    have hpoint : ∀ s : ℝ, NormedSpace.exp ((u - s) • A) (B (duhamelPerturbTerm A B p₀ k s)) =
        NormedSpace.exp (u • A) (g s) := fun s ↦ by
      rw [exp_sub_smul_eq_mul]; rfl
    simp_rw [duhamelPerturbTerm, hpoint, G]
    exact (NormedSpace.exp (u • A)).intervalIntegral_comp_comm (hg_cont.intervalIntegrable 0 u)
  have hG : HasDerivAt G (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
  have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A)) (A * NormedSpace.exp (t • A)) t :=
    hasDerivAt_exp_smul_const' A t
  rw [hrew]
  convert hexp.clm_apply hG using 1
  have hcancel : NormedSpace.exp (t • A) (g t) = B (duhamelPerturbTerm A B p₀ k t) := by
    change (NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A))
      (B (duhamelPerturbTerm A B p₀ k t)) = B (duhamelPerturbTerm A B p₀ k t)
    rw [← exp_sub_smul_eq_mul, sub_self, zero_smul, NormedSpace.exp_zero]
    rfl
  rw [hcancel]
  rfl

/-- **Truncated Duhamel perturbation remainder bound (`fig:perturbation_app`)**: for any order
`K : ℕ` and horizon `T ≥ 0`, there exists `C ≥ 0` such that for all `|ε| ≤ 1` and `0 ≤ t ≤ T`,
`‖exp(t • (A + ε • B)) p₀ - ∑ k ≤ K, ε^k • p^{(k)}(t)‖ ≤ C * |ε|^{K + 1}`. -/
theorem norm_exp_perturb_sub_partialSum_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (A B : X →L[ℝ] X) (p₀ : X) (K : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C ≥ 0, ∀ ε : ℝ, |ε| ≤ 1 → ∀ t : ℝ, 0 ≤ t → t ≤ T →
      ‖NormedSpace.exp (t • (A + ε • B)) p₀ -
        ∑ k ∈ Finset.range (K + 1), ε ^ k • duhamelPerturbTerm A B p₀ k t‖ ≤
        C * |ε| ^ (K + 1) := by
  have hcontK : Continuous (duhamelPerturbTerm A B p₀ K) :=
    continuous_duhamelPerturbTerm A B p₀ K
  obtain ⟨M_K, hMK⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontK.continuousOn
  let M : ℝ := max M_K 0
  have hM0 : 0 ≤ M := le_max_right _ _
  let C : ℝ := T * Real.exp (T * (‖A‖ + ‖B‖)) * ‖B‖ * M
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, fun ε hε t ht0 htT ↦ ?_⟩
  let L : X →L[ℝ] X := A + ε • B
  let p : ℕ → ℝ → X := duhamelPerturbTerm A B p₀
  let r : ℝ → X := fun u ↦
    NormedSpace.exp (u • L) p₀ - ∑ k ∈ Finset.range (K + 1), ε ^ k • p k u
  have hp00 : p 0 0 = p₀ := by
    simp only [p, duhamelPerturbTerm, zero_smul, NormedSpace.exp_zero]
    rfl
  have hsum0 : ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), ε ^ k • p k 0) = p₀ := by
    intro n
    induction n with
    | zero => simp [hp00]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp [p, duhamelPerturbTerm]
  have hr0 : r 0 = 0 := by
    simp only [r, zero_smul, NormedSpace.exp_zero, hsum0 K]
    exact sub_self p₀
  have hsum_deriv : ∀ u : ℝ, HasDerivAt
      (fun x : ℝ ↦ ∑ k ∈ Finset.range (K + 1), ε ^ k • p k x)
      (L (∑ k ∈ Finset.range (K + 1), ε ^ k • p k u) - ε ^ (K + 1) • B (p K u)) u := by
    intro u
    have hterm : ∀ k ∈ Finset.range (K + 1),
        HasDerivAt (fun x : ℝ ↦ ε ^ k • p k x)
          (A (ε ^ k • p k u) + (if k = 0 then 0 else ε ^ k • B (p (k - 1) u))) u := by
      intro k _
      cases k with
      | zero =>
        have hexp : HasDerivAt (fun x : ℝ ↦ NormedSpace.exp (x • A))
            (A * NormedSpace.exp (u • A)) u := hasDerivAt_exp_smul_const' A u
        have h0 := hexp.clm_apply (hasDerivAt_const u p₀)
        rw [(NormedSpace.exp (u • A)).map_zero, add_zero] at h0
        have h0' : HasDerivAt (p 0) (A (p 0 u)) u := h0
        have h0s := h0'.const_smul (ε ^ 0)
        rw [← map_smul] at h0s
        simpa using h0s
      | succ k =>
        have hk := (hasDerivAt_duhamelPerturbTerm_succ A B p₀ k u).const_smul (ε ^ (k + 1))
        rw [smul_add, ← map_smul] at hk
        have hk' : HasDerivAt (fun x : ℝ ↦ ε ^ (k + 1) • p (k + 1) x)
            (A (ε ^ (k + 1) • p (k + 1) u) + ε ^ (k + 1) • B (p k u)) u := hk
        simpa using hk'
    have hshift : (∑ k ∈ Finset.range (K + 1),
        if k = 0 then (0 : X) else ε ^ k • B (p (k - 1) u)) =
        (ε • B) (∑ k ∈ Finset.range (K + 1), ε ^ k • p k u) - ε ^ (K + 1) • B (p K u) := by
      have hid : ∀ k ∈ Finset.range (K + 1),
          (if k = 0 then (0 : X) else ε ^ k • B (p (k - 1) u)) =
            (if k = 0 then (0 : X) else (ε • B) (ε ^ (k - 1) • p (k - 1) u)) := by
        intro k _
        cases k with
        | zero => simp
        | succ k =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pow_succ', mul_smul,
            map_smul, smul_apply]
          rw [smul_smul, mul_comm, ← smul_smul]
      rw [Finset.sum_congr rfl hid]
      have hshift_gen : ∀ n : ℕ,
          (∑ k ∈ Finset.range (n + 1),
            if k = 0 then (0 : X) else (ε • B) (ε ^ (k - 1) • p (k - 1) u)) =
            (ε • B) (∑ k ∈ Finset.range (n + 1), ε ^ k • p k u) - ε ^ (n + 1) • B (p n u) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ (n := n + 1), Finset.sum_range_succ (n := n + 1), ih, map_add]
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, smul_apply, map_smul,
            pow_succ', mul_smul]
          module
      exact hshift_gen K
    have hsum_fn : (∑ i ∈ Finset.range (K + 1), fun x : ℝ ↦ ε ^ i • p i x) =
        fun x : ℝ ↦ ∑ k ∈ Finset.range (K + 1), ε ^ k • p k x := by
      ext x
      exact Finset.sum_apply x (Finset.range (K + 1)) (fun i x ↦ ε ^ i • p i x)
    have hsum_d := HasDerivAt.sum (u := Finset.range (K + 1)) hterm
    rw [hsum_fn, Finset.sum_add_distrib, ← map_sum, hshift] at hsum_d
    convert hsum_d using 1
    simp only [L, add_apply]
    abel
  have hr_deriv : ∀ u : ℝ, HasDerivAt r (L (r u) + ε ^ (K + 1) • B (p K u)) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ ↦ NormedSpace.exp (x • L))
        (L * NormedSpace.exp (u • L)) u := hasDerivAt_exp_smul_const' L u
    have hexpL := h1.clm_apply (hasDerivAt_const u p₀)
    rw [(NormedSpace.exp (u • L)).map_zero, add_zero] at hexpL
    have hexpL' : HasDerivAt (fun x : ℝ ↦ NormedSpace.exp (x • L) p₀)
        (L (NormedSpace.exp (u • L) p₀)) u := hexpL
    convert hexpL'.sub (hsum_deriv u) using 1
    simp only [r, map_sub]
    abel
  let Φ : ℝ → X := fun s ↦ NormedSpace.exp ((t - s) • L) (r s)
  have hΦ_deriv : ∀ s : ℝ, HasDerivAt Φ
      (NormedSpace.exp ((t - s) • L) (ε ^ (K + 1) • B (p K s))) s := by
    intro s
    have hsub : HasDerivAt (fun x : ℝ ↦ t - x) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub t
    have hcomp := (hasDerivAt_exp_smul_const' L (t - s)).scomp s hsub
    rw [neg_one_smul, ← neg_mul] at hcomp
    have hexp_s : HasDerivAt (fun x : ℝ ↦ NormedSpace.exp ((t - x) • L))
        (-L * NormedSpace.exp ((t - s) • L)) s := hcomp
    convert hexp_s.clm_apply (hr_deriv s) using 1
    have hcomm : Commute L (NormedSpace.exp ((t - s) • L)) := by
      have h0 : Commute L ((t - s) • L) := Commute.smul_right (Commute.refl L) (t - s)
      exact h0.exp_right
    have hL_comm : L (NormedSpace.exp ((t - s) • L) (r s)) =
        NormedSpace.exp ((t - s) • L) (L (r s)) := by
      change (L * NormedSpace.exp ((t - s) • L)) (r s) =
        (NormedSpace.exp ((t - s) • L) * L) (r s)
      rw [hcomm.eq]
    have hneg_apply : (-L * NormedSpace.exp ((t - s) • L)) (r s) =
        -L (NormedSpace.exp ((t - s) • L) (r s)) := rfl
    rw [hneg_apply, hL_comm, map_add]
    abel
  have hint_eq : ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • L) (ε ^ (K + 1) • B (p K s)) =
      r t := by
    have hcont_int : Continuous (fun s : ℝ ↦
        NormedSpace.exp ((t - s) • L) (ε ^ (K + 1) • B (p K s))) :=
      ((continuous_exp_smul_clm L).comp (continuous_const.sub continuous_id)).clm_apply
        (continuous_const.smul (B.continuous.comp hcontK))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hΦ_deriv s) (hcont_int.intervalIntegrable 0 t)
    simpa [Φ, hr0] using hftc
  have hL_norm : ‖L‖ ≤ ‖A‖ + ‖B‖ := by
    calc ‖A + ε • B‖ ≤ ‖A‖ + ‖ε • B‖ := norm_add_le _ _
      _ = ‖A‖ + |ε| * ‖B‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖A‖ + 1 * ‖B‖ := by gcongr
      _ = ‖A‖ + ‖B‖ := by ring
  have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) t,
      ‖NormedSpace.exp ((t - s) • L) (ε ^ (K + 1) • B (p K s))‖ ≤
        Real.exp (T * (‖A‖ + ‖B‖)) * ‖B‖ * M * |ε| ^ (K + 1) := by
    rw [Set.uIoc_of_le ht0]
    intro s hs
    have hs0 : 0 ≤ s := le_of_lt hs.1
    have hst : s ≤ t := hs.2
    have hsT : s ≤ T := le_trans hst htT
    have hexp_b : ‖NormedSpace.exp ((t - s) • L)‖ ≤ Real.exp (T * (‖A‖ + ‖B‖)) := by
      calc ‖NormedSpace.exp ((t - s) • L)‖ ≤ Real.exp ‖(t - s) • L‖ := norm_exp_clm_le _
        _ ≤ Real.exp (T * (‖A‖ + ‖B‖)) := by
          apply Real.exp_le_exp.mpr
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)]
          exact mul_le_mul (by linarith) hL_norm (norm_nonneg _) hT
    have hpK_b : ‖p K s‖ ≤ M := le_trans (hMK s ⟨hs0, hsT⟩) (le_max_left _ _)
    calc ‖NormedSpace.exp ((t - s) • L) (ε ^ (K + 1) • B (p K s))‖
        ≤ ‖NormedSpace.exp ((t - s) • L)‖ * ‖ε ^ (K + 1) • B (p K s)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖NormedSpace.exp ((t - s) • L)‖ * (|ε| ^ (K + 1) * ‖B (p K s)‖) := by
          rw [norm_smul, Real.norm_eq_abs, abs_pow]
      _ ≤ ‖NormedSpace.exp ((t - s) • L)‖ * (|ε| ^ (K + 1) * (‖B‖ * ‖p K s‖)) := by
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ Real.exp (T * (‖A‖ + ‖B‖)) * (|ε| ^ (K + 1) * (‖B‖ * M)) := by
          gcongr
      _ = Real.exp (T * (‖A‖ + ‖B‖)) * ‖B‖ * M * |ε| ^ (K + 1) := by ring
  calc ‖r t‖ = ‖∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • L) (ε ^ (K + 1) • B (p K s))‖ := by
        rw [hint_eq]
    _ ≤ Real.exp (T * (‖A‖ + ‖B‖)) * ‖B‖ * M * |ε| ^ (K + 1) * |t - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = t * Real.exp (T * (‖A‖ + ‖B‖)) * ‖B‖ * M * |ε| ^ (K + 1) := by
        rw [sub_zero, abs_of_nonneg ht0]; ring
    _ ≤ C * |ε| ^ (K + 1) := by
        dsimp only [C]
        gcongr

end DuhamelPerturbation

/-! ### 2. Pairwise Annihilation Parity Conservation and Moment Coupling -/

section AnnihilationParity

/-- Telescoping even-parity sum for `annihilationOp`:
`∑_{m=0}^M (ℒ_ann p)(2m) = γ ((2M + 2)(2M + 1)/2) p(2M + 2)`. -/
theorem sum_annihilationOp_even (gamma : ℝ) (p : ℕ → ℝ) (M : ℕ) :
    ∑ m ∈ Finset.range (M + 1), annihilationOp gamma p (2 * m) =
      gamma * (((2 * M + 2 : ℕ) : ℝ) * ((2 * M + 1 : ℕ) : ℝ) / 2) * p (2 * M + 2) := by
  induction M with
  | zero =>
    simp [annihilationOp_def]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, annihilationOp_def]
    have h1 : 2 * M + 2 = 2 * (M + 1) := by omega
    have h2 : 2 * (M + 1) - 1 = 2 * M + 1 := by omega
    rw [h2, ← h1]
    ring

/-- Telescoping odd-parity sum for `annihilationOp`:
`∑_{m=0}^M (ℒ_ann p)(2m + 1) = γ ((2M + 3)(2M + 2)/2) p(2M + 3)`. -/
theorem sum_annihilationOp_odd (gamma : ℝ) (p : ℕ → ℝ) (M : ℕ) :
    ∑ m ∈ Finset.range (M + 1), annihilationOp gamma p (2 * m + 1) =
      gamma * (((2 * M + 3 : ℕ) : ℝ) * ((2 * M + 2 : ℕ) : ℝ) / 2) * p (2 * M + 3) := by
  induction M with
  | zero =>
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, mul_zero, annihilationOp_def]
    norm_num
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, annihilationOp_def]
    have h1 : 2 * M + 3 = 2 * (M + 1) + 1 := by omega
    have h2 : 2 * (M + 1) + 1 - 1 = 2 * M + 2 := by omega
    rw [h2, ← h1]
    ring

/-- **Even-parity probability conservation (`sec:extensions`, `app:decision`)**: any trajectory
solving the pairwise-annihilation master equation on `≤ 2M + 1` with `p(t, 2M + 2) = 0` preserves
total even-state mass `∑_{m=0}^M p(t, 2m)`. -/
theorem annihilation_even_mass_const (gamma : ℝ) (p : ℝ → ℕ → ℝ) (M : ℕ)
    (hode : ∀ t : ℝ, ∀ n ≤ 2 * M + 1,
      HasDerivAt (fun s ↦ p s n) (annihilationOp gamma (p t) n) t)
    (hbdry : ∀ t : ℝ, p t (2 * M + 2) = 0) (t : ℝ) :
    ∑ m ∈ Finset.range (M + 1), p t (2 * m) = ∑ m ∈ Finset.range (M + 1), p 0 (2 * m) := by
  have hd : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ ∑ m ∈ Finset.range (M + 1), p u (2 * m)) 0 s := by
    intro s
    have hsum := HasDerivAt.sum (u := Finset.range (M + 1)) fun m hm ↦
      hode s (2 * m) (by have := Finset.mem_range.mp hm; omega)
    have hfun : (∑ i ∈ Finset.range (M + 1), fun u : ℝ ↦ p u (2 * i)) =
        fun u : ℝ ↦ ∑ m ∈ Finset.range (M + 1), p u (2 * m) := by
      ext u; exact Finset.sum_apply u (Finset.range (M + 1)) (fun i u ↦ p u (2 * i))
    rw [hfun, sum_annihilationOp_even, hbdry s, mul_zero] at hsum
    exact hsum
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun s _ ↦ hd s)
    (intervalIntegrable_const (c := (0 : ℝ)))
  simp only [intervalIntegral.integral_zero] at hftc
  linarith

/-- **Odd-parity probability conservation (`sec:extensions`, `app:decision`)**: any trajectory
solving the pairwise-annihilation master equation on `≤ 2M + 1` with `p(t, 2M + 3) = 0` preserves
total odd-state mass `∑_{m=0}^M p(t, 2m + 1)`. -/
theorem annihilation_odd_mass_const (gamma : ℝ) (p : ℝ → ℕ → ℝ) (M : ℕ)
    (hode : ∀ t : ℝ, ∀ n ≤ 2 * M + 1,
      HasDerivAt (fun s ↦ p s n) (annihilationOp gamma (p t) n) t)
    (hbdry : ∀ t : ℝ, p t (2 * M + 3) = 0) (t : ℝ) :
    ∑ m ∈ Finset.range (M + 1), p t (2 * m + 1) =
      ∑ m ∈ Finset.range (M + 1), p 0 (2 * m + 1) := by
  have hd : ∀ s : ℝ,
      HasDerivAt (fun u : ℝ ↦ ∑ m ∈ Finset.range (M + 1), p u (2 * m + 1)) 0 s := by
    intro s
    have hsum := HasDerivAt.sum (u := Finset.range (M + 1)) fun m hm ↦
      hode s (2 * m + 1) (by have := Finset.mem_range.mp hm; omega)
    have hfun : (∑ i ∈ Finset.range (M + 1), fun u : ℝ ↦ p u (2 * i + 1)) =
        fun u : ℝ ↦ ∑ m ∈ Finset.range (M + 1), p u (2 * m + 1) := by
      ext u; exact Finset.sum_apply u (Finset.range (M + 1)) (fun i u ↦ p u (2 * i + 1))
    rw [hfun, sum_annihilationOp_odd, hbdry s, mul_zero] at hsum
    exact hsum
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun s _ ↦ hd s)
    (intervalIntegrable_const (c := (0 : ℝ)))
  simp only [intervalIntegral.integral_zero] at hftc
  linarith

/-- **First-moment coupling identity (`sec:extensions`, `app:decision`)**: summing
`n * (ℒ_ann p)(n)` over `0 ≤ n ≤ M` yields the boundary fluxes minus
`γ ∑_{n=0}^M n (n - 1) p(n)`. -/
theorem sum_nat_mul_annihilationOp (gamma : ℝ) (p : ℕ → ℝ) (M : ℕ) :
    ∑ n ∈ Finset.range (M + 1), (n : ℝ) * annihilationOp gamma p n =
      (M : ℝ) * (gamma * (((M + 2 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) / 2) * p (M + 2)) +
      ((M - 1 : ℕ) : ℝ) * (gamma * (((M + 1 : ℕ) : ℝ) * (M : ℝ) / 2) * p (M + 1)) -
      gamma * ∑ n ∈ Finset.range (M + 1), (n : ℝ) * ((n - 1 : ℕ) : ℝ) * p n := by
  induction M with
  | zero =>
    simp [annihilationOp_def]
  | succ M ih =>
    rw [Finset.sum_range_succ (n := M + 1), Finset.sum_range_succ (n := M + 1), ih,
      annihilationOp_def]
    simp only [Nat.add_sub_cancel]
    cases M with
    | zero =>
      norm_num
    | succ M =>
      have hsub : M + 1 - 1 = M := by omega
      rw [hsub]
      have hM1 : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := Nat.cast_succ M
      have hM2 : ((M + 2 : ℕ) : ℝ) = (M : ℝ) + 2 := by push_cast; rfl
      have hM3 : ((M + 3 : ℕ) : ℝ) = (M : ℝ) + 3 := by push_cast; rfl
      have hM4 : ((M + 4 : ℕ) : ℝ) = (M : ℝ) + 4 := by push_cast; rfl
      rw [hM1, hM2, hM3, hM4]
      ring

/-- Transition matrix `L_{m, n}` of the pairwise-annihilation master equation `2X → ∅`. -/
noncomputable def annihilationMatrix (gamma : ℝ) (m n : ℕ) : ℝ :=
  annihilationOp gamma (Pi.single n 1) m

/-- **Non-linearity obstruction for pairwise annihilation (`sec:extensions`)**: when `γ ≠ 0`,
`annihilationMatrix gamma` cannot be represented as a linear-rate generator `ℒ(A, B)`. -/
theorem not_isLinearRateGenerator_annihilationMatrix {gamma : ℝ} (hgam : gamma ≠ 0) :
    ¬ IsLinearRateGenerator (annihilationMatrix gamma) := by
  intro h
  rw [isLinearRateGenerator_iff] at h
  rcases h with ⟨A, B, hAB⟩
  rw [isLinearRateMatrix_iff] at hAB
  have h0 := hAB 0 2
  rw [annihilationMatrix, annihilationOp_def, linearRateOp_of_lt A B (by omega)] at h0
  simp only [Nat.zero_add, Nat.cast_ofNat, Pi.single_eq_same, mul_one, Pi.single_eq_of_ne
    (by omega : (0 : ℕ) ≠ 2), mul_zero, sub_zero] at h0
  apply hgam
  linarith

end AnnihilationParity

end Papers.arxiv_2605_17186

end
