module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mashkoor Ali, "Gelation and Positivity of
   Solutions to the Discrete Oort--Hulst--Safronov Coagulation Equation", arXiv:2607.26167,
   https://arxiv.org/abs/2607.26167. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_26167.Basic
public import Papers.arxiv_2607_26167.Gelation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Critical Logarithmic Regime: Finite-Time Gelation and Mass Conservation

This module formalizes Section 4 of Ali (`arXiv:2607.26167`), establishing the sharp logarithmic
threshold separating finite-time gelation from global mass conservation for the discrete
Oort--Hulst--Safronov coagulation equation.

## Main declarations

* `Papers.arxiv_2607_26167.critical_log_gelation`: finite-time gelation with upper bound
  $C_* / M_1^{\mathrm{in}}$ for $\Lambda_{i,j} \ge C(i+j)\log^\alpha(e + i\wedge j)$, $\alpha > 1$.
* `Papers.arxiv_2607_26167.discrete_jensen_x_log_add`: discrete Jensen inequality for
  $x \mapsto \log(e + x)$ weighted by $i\,\omega_i$.
* `Papers.arxiv_2607_26167.critical_log_mass_conservation`: global conservation of total mass
  $M_1(t) = M_1^{\mathrm{in}}$ for $\Lambda_{i,j} \le C_1(i+j)\log(e + i\wedge j)$ with finite
  initial second moment.

## Source correspondence

* `MA-DOHS-25JUL26.tex` (`arXiv:2607.26167`, Section 4):
  * Proposition 4.1: `critical_log_gelation`.
  * Display `\label{eq:disc-Jensen}`: `discrete_jensen_x_log_add`.
  * Proposition 4.2: `critical_log_mass_conservation`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2607_26167

/-! ### Elementary Logarithmic and Integrability Helpers -/

private lemma one_le_log_exp_add {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ Real.log (Real.exp 1 + x) := by
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.exp 1 + x) := Real.log_le_log (Real.exp_pos 1) (by linarith)

private lemma log_exp_add_pnat_pos (k : ℕ+) :
    0 < Real.log (Real.exp 1 + ((k : ℕ) : ℝ)) := by
  linarith [one_le_log_exp_add (Nat.cast_nonneg (α := ℝ) (k : ℕ))]

private lemma integrableOn_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {E : Set ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) E) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrableOn_tailFrag {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) (hω : IsSolution Λ ωIn ω) {i N : ℕ+} (hiN : i ≤ N)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntegrableOn (fun s ↦ ∑' j : ℕ+, if N ≤ j then Λ i j * ω i s * ω j s else 0)
      (Set.Icc a b) := by
  have hb : 0 ≤ b := le_trans ha hab
  have hfrag := (hω.integrableOn_fragLoss hΛ i hb).mono_set (Set.Icc_subset_Icc_left ha)
  have hfinInt : IntegrableOn (fun s ↦ ∑ j ∈ Finset.Ico i N, Λ i j * ω i s * ω j s)
      (Set.Icc a b) := by
    refine ContinuousOn.integrableOn_Icc (continuousOn_finset_sum_pnat _ _ fun j _ ↦ ?_)
    exact (continuousOn_const.mul ((hω.continuousOn i hb).mono
      (Set.Icc_subset_Icc_left ha))).mul
      ((hω.continuousOn j hb).mono (Set.Icc_subset_Icc_left ha))
  refine (hfrag.sub hfinInt).congr_fun (fun s hs ↦ ?_) measurableSet_Icc
  have hs0 : 0 ≤ s := le_trans ha hs.1
  dsimp only [Pi.sub_apply]
  rw [fragLossSum_apply, ← (hω.summable_fragLoss i hs0).sum_add_tsum_compl (s := Finset.Ico i N)]
  have hfin : ∑ j ∈ Finset.Ico i N, (if i ≤ j then Λ i j * ω i s * ω j s else 0) =
      ∑ j ∈ Finset.Ico i N, Λ i j * ω i s * ω j s :=
    Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_Ico.mp hj).1]
  have htail : (∑' j : ↥(Finset.Ico i N : Set ℕ+)ᶜ,
      if i ≤ (j : ℕ+) then Λ i j * ω i s * ω j s else 0) =
      ∑' j : ℕ+, if N ≤ j then Λ i j * ω i s * ω j s else 0 := by
    rw [tsum_subtype (Finset.Ico i N : Set ℕ+)ᶜ
      (fun j ↦ if i ≤ j then Λ i j * ω i s * ω j s else 0)]
    refine tsum_congr fun j ↦ ?_
    by_cases hj : j ∈ Finset.Ico i N
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hj)]
      simp [not_le.mpr (Finset.mem_Ico.mp hj).2]
    · rw [Set.indicator_of_mem hj]
      rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hj
      rcases hj with hij | hNj
      · simp [not_le.mpr hij, not_le.mpr (lt_of_lt_of_le hij hiN)]
      · simp [le_trans hiN hNj, hNj]
  rw [hfin, htail]; ring

private lemma intervalIntegrable_weighted_truncation {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ}
    {ω : ℕ+ → ℝ → ℝ} (hΛ : IsSymmetricNonnegKernel Λ) (hω : IsSolution Λ ωIn ω)
    (ψ : ℕ+ → ℝ) (N : ℕ+) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun s ↦
      (∑ i ∈ Finset.Ico (1 : ℕ+) N, ∑ j ∈ Finset.Icc (1 : ℕ+) i,
          fluxCoeff ψ i j * Λ i j * ω i s * ω j s) -
        ψ N * mergeLossSum Λ (fun k ↦ ω k s) N -
        ∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i *
          (∑' j : ℕ+, if N ≤ j then Λ i j * ω i s * ω j s else 0)) volume a b := by
  have hb : 0 ≤ b := le_trans ha hab
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have h1 : IntegrableOn (fun s ↦ ∑ i ∈ Finset.Ico (1 : ℕ+) N, ∑ j ∈ Finset.Icc (1 : ℕ+) i,
      fluxCoeff ψ i j * Λ i j * ω i s * ω j s) (Set.Icc a b) := by
    refine ContinuousOn.integrableOn_Icc (continuousOn_finset_sum_pnat _ _ fun i _ ↦ ?_)
    refine continuousOn_finset_sum_pnat _ _ fun j _ ↦ ?_
    exact ((continuousOn_const.mul ((hω.continuousOn i hb).mono
      (Set.Icc_subset_Icc_left ha))).mul
      ((hω.continuousOn j hb).mono (Set.Icc_subset_Icc_left ha))).congr
      fun s _ ↦ by dsimp only [Pi.mul_apply]
  have h2 : IntegrableOn (fun s ↦ ψ N * mergeLossSum Λ (fun k ↦ ω k s) N) (Set.Icc a b) :=
    ((hω.integrableOn_mergeLoss hΛ N hb).mono_set (Set.Icc_subset_Icc_left ha)).const_mul _
  have h3 : IntegrableOn (fun s ↦ ∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i *
      (∑' j : ℕ+, if N ≤ j then Λ i j * ω i s * ω j s else 0)) (Set.Icc a b) :=
    integrableOn_finset_sum_aux _ _ fun i hi ↦
      (integrableOn_tailFrag hΛ hω (Finset.mem_Icc.mp hi).2 ha hab).const_mul _
  exact (h1.sub h2).sub h3

/-! ### Monotonicity of Partial and Total Mass -/

private lemma fluxCoeff_id (i j : ℕ+) :
    fluxCoeff (fun k : ℕ+ ↦ ((k : ℕ) : ℝ)) i j = 0 := by
  simp only [fluxCoeff_apply, PNat.add_coe, PNat.val_ofNat, Nat.cast_add, Nat.cast_one]
  ring

private noncomputable def massDecayRhs (Λ : ℕ+ → ℕ+ → ℝ) (ω : ℕ+ → ℝ → ℝ) (N : ℕ+)
    (s : ℝ) : ℝ :=
  ((N : ℕ) : ℝ) * mergeLossSum Λ (fun k ↦ ω k s) N +
    ∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) *
      (∑' j : ℕ+, if N ≤ j then Λ i j * ω i s * ω j s else 0)

private lemma massDecayRhs_nonneg {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) (hω : IsSolution Λ ωIn ω) (N : ℕ+) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ massDecayRhs Λ ω N s := by
  dsimp [massDecayRhs]
  refine add_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hω.nonneg N s hs) ?_)) ?_
  · exact Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hΛ.nonneg N j)) (hω.nonneg j s hs)
  · refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun j ↦ ?_)
    split_ifs
    · exact mul_nonneg (mul_nonneg (hΛ.nonneg i j) (hω.nonneg i s hs)) (hω.nonneg j s hs)
    · exact le_rfl

private lemma partial_mass_sub_initial_eq {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) (hω : IsSolution Λ ωIn ω) (N : ℕ+) {t : ℝ} (ht : 0 ≤ t) :
    (∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) * ω i t) -
      (∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) * ωIn i) =
    -(∫ s in (0 : ℝ)..t, massDecayRhs Λ ω N s) := by
  have h := hω.partial_sum_eq hΛ (fun k : ℕ+ ↦ ((k : ℕ) : ℝ)) N ht
  rw [h, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hzero :
      ∑ i ∈ Finset.Ico (1 : ℕ+) N, ∑ j ∈ Finset.Icc (1 : ℕ+) i,
        fluxCoeff (fun k : ℕ+ ↦ ((k : ℕ) : ℝ)) i j * Λ i j * ω i s * ω j s = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [fluxCoeff_id, zero_mul, zero_mul, zero_mul]
  rw [hzero]
  dsimp [massDecayRhs]
  ring

private lemma intervalIntegrable_massDecayRhs {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) (hω : IsSolution Λ ωIn ω) (N : ℕ+) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (massDecayRhs Λ ω N) volume a b := by
  have h := (intervalIntegrable_weighted_truncation hΛ hω
    (fun k : ℕ+ ↦ ((k : ℕ) : ℝ)) N ha hab).neg
  refine h.congr fun s _ ↦ ?_
  dsimp only [Pi.neg_apply, massDecayRhs, fluxCoeff_apply, mergeLossSum_apply]
  simp only [PNat.add_coe, PNat.val_ofNat, Nat.cast_add, Nat.cast_one]
  have hzero :
      ∑ i ∈ Finset.Ico (1 : ℕ+) N, ∑ j ∈ Finset.Icc (1 : ℕ+) i,
        ((((i : ℕ) : ℝ) + 1 - ((i : ℕ) : ℝ)) * ((j : ℕ) : ℝ) - ((j : ℕ) : ℝ)) *
          Λ i j * ω i s * ω j s = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by ring
  rw [hzero]
  ring

private lemma partial_mass_anti {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) (hω : IsSolution Λ ωIn ω) (N : ℕ+)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) * ω i t ≤
      ∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) * ω i s := by
  have ht : 0 ≤ t := le_trans hs hst
  have h1 := partial_mass_sub_initial_eq hΛ hω N ht
  have h2 := partial_mass_sub_initial_eq hΛ hω N hs
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_massDecayRhs hΛ hω N le_rfl hs)
    (intervalIntegrable_massDecayRhs hΛ hω N hs hst)
  have hnonneg : 0 ≤ ∫ u in s..t, massDecayRhs Λ ω N u := by
    rw [intervalIntegral.integral_of_le hst]
    exact setIntegral_nonneg measurableSet_Ioc fun u hu ↦
      massDecayRhs_nonneg hΛ hω N (le_trans hs (le_of_lt hu.1))
  linarith

private lemma partial_mass_le_initial {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) (hω : IsSolution Λ ωIn ω) (hM1 : FiniteMass ωIn)
    (N : ℕ+) {t : ℝ} (ht : 0 ≤ t) :
    ∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) * ω i t ≤ totalMass ωIn := by
  refine le_trans (partial_mass_anti hΛ hω N le_rfl ht) ?_
  simp_rw [hω.initial]
  exact hM1.sum_le_tsum (Finset.Icc (1 : ℕ+) N) fun i _ ↦
    mul_nonneg (Nat.cast_nonneg _) (hω.initial_nonneg i)

/-! ### Proposition 4.1: Critical Logarithmic Gelation -/

private noncomputable def tailLogTerm (α : ℝ) (k : ℕ+) : ℝ :=
  1 / (((k : ℕ) : ℝ) * (Real.log (Real.exp 1 + ((k : ℕ) : ℝ))) ^ α)

private lemma tailLogTerm_pos {α : ℝ} (k : ℕ+) : 0 < tailLogTerm α k := by
  have hk : (0 : ℝ) < ((k : ℕ) : ℝ) := by exact_mod_cast k.pos
  exact div_pos zero_lt_one (mul_pos hk (Real.rpow_pos_of_pos (log_exp_add_pnat_pos k) α))

private lemma tailLogTerm_step_bound {α : ℝ} (hα : 1 < α) (k : ℕ+) :
    tailLogTerm α k ≤
      (4 / (α - 1)) * (1 / (Real.log (Real.exp 1 + (((k : ℕ) : ℝ) - 1))) ^ (α - 1) -
        1 / (Real.log (Real.exp 1 + ((k : ℕ) : ℝ))) ^ (α - 1)) := by
  let g : ℝ → ℝ := fun x ↦ ((α - 1) * (Real.log (Real.exp 1 + x)) ^ (α - 1))⁻¹
  let a : ℝ := ((k : ℕ) : ℝ) - 1; let b : ℝ := ((k : ℕ) : ℝ)
  have hk1 : (1 : ℝ) ≤ b := by dsimp [b]; exact_mod_cast (show 1 ≤ (k : ℕ) from k.pos)
  have ha0 : 0 ≤ a := by dsimp [a]; linarith
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hderiv : ∀ x ∈ Set.Icc a b,
      HasDerivAt g (-1 / ((Real.exp 1 + x) * (Real.log (Real.exp 1 + x)) ^ α)) x := by
    intro x hx
    have hL1 : 1 ≤ Real.log (Real.exp 1 + x) := one_le_log_exp_add (le_trans ha0 hx.1)
    have hLpos : 0 < Real.log (Real.exp 1 + x) := by linarith
    have hexpos : 0 < Real.exp 1 + x := by linarith [Real.exp_pos 1, le_trans ha0 hx.1]
    have hd1 : HasDerivAt (fun y : ℝ ↦ Real.log (Real.exp 1 + y)) (1 / (Real.exp 1 + x)) x := by
      simpa using ((hasDerivAt_id x).const_add (Real.exp 1)).log (ne_of_gt hexpos)
    have hd2 : HasDerivAt (fun y : ℝ ↦ (Real.log (Real.exp 1 + y)) ^ (α - 1))
        ((α - 1) * (Real.log (Real.exp 1 + x)) ^ (α - 1 - 1) * (1 / (Real.exp 1 + x))) x := by
      convert hd1.rpow_const (Or.inl (ne_of_gt hLpos)) using 1; ring
    have hden_ne : (α - 1) * (Real.log (Real.exp 1 + x)) ^ (α - 1) ≠ 0 :=
      mul_ne_zero (by linarith) (ne_of_gt (Real.rpow_pos_of_pos hLpos _))
    convert (hd2.const_mul (α - 1)).inv hden_ne using 1
    have hLne : Real.log (Real.exp 1 + x) ≠ 0 := ne_of_gt hLpos
    have hαne : α - 1 ≠ 0 := by linarith
    have hexne : Real.exp 1 + x ≠ 0 := ne_of_gt hexpos
    have hrpow_id : (Real.log (Real.exp 1 + x)) ^ (α - 1 - 1) *
        (Real.log (Real.exp 1 + x)) ^ α = ((Real.log (Real.exp 1 + x)) ^ (α - 1)) ^ 2 := by
      rw [← Real.rpow_add hLpos, ← Real.rpow_natCast ((Real.log (Real.exp 1 + x)) ^ (α - 1)) 2,
        ← Real.rpow_mul (le_of_lt hLpos)]
      congr 1; ring
    field_simp; nlinarith [hrpow_id]
  have hslope : ∀ x ∈ interior (Set.Icc a b), deriv g x ≤ -(1 / 4) * tailLogTerm α k := by
    intro x hx
    have hx' : x ∈ Set.Icc a b := interior_subset hx
    rw [(hderiv x hx').deriv]
    have hLpos : 0 < Real.log (Real.exp 1 + x) := by
      linarith [one_le_log_exp_add (le_trans ha0 hx'.1)]
    have hexpos : 0 < Real.exp 1 + x := by linarith [Real.exp_pos 1, le_trans ha0 hx'.1]
    have hrpow_le : (Real.log (Real.exp 1 + x)) ^ α ≤ (Real.log (Real.exp 1 + b)) ^ α :=
      Real.rpow_le_rpow (le_of_lt hLpos) (Real.log_le_log hexpos (by linarith [hx'.2]))
        (by linarith)
    have hexp_le : Real.exp 1 + x ≤ 4 * b := by
      have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      linarith [hx'.2]
    have hinv := one_div_le_one_div_of_le (mul_pos hexpos (Real.rpow_pos_of_pos hLpos α))
      (mul_le_mul hexp_le hrpow_le (Real.rpow_nonneg (le_of_lt hLpos) α) (by linarith))
    have hdiv_eq : (1 / 4) * tailLogTerm α k = 1 / (4 * b * (Real.log (Real.exp 1 + b)) ^ α) := by
      dsimp [tailLogTerm, b]; ring
    have hneg_eq : -1 / ((Real.exp 1 + x) * (Real.log (Real.exp 1 + x)) ^ α) =
        -(1 / ((Real.exp 1 + x) * (Real.log (Real.exp 1 + x)) ^ α)) := neg_div _ _
    linarith
  have hmvt := (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    hslope a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab
  have hba : b - a = 1 := by dsimp [a, b]; ring
  rw [hba, mul_one] at hmvt
  have hgb : g b = (1 / (α - 1)) * (1 / (Real.log (Real.exp 1 + b)) ^ (α - 1)) := by
    dsimp [g]; field_simp
  have hga : g a = (1 / (α - 1)) * (1 / (Real.log (Real.exp 1 + a)) ^ (α - 1)) := by
    dsimp [g]; field_simp
  rw [hgb, hga] at hmvt
  linarith [show (4 / (α - 1)) * (1 / (Real.log (Real.exp 1 + a)) ^ (α - 1) -
      1 / (Real.log (Real.exp 1 + b)) ^ (α - 1)) =
    4 * ((1 / (α - 1)) * (1 / (Real.log (Real.exp 1 + a)) ^ (α - 1) -
      1 / (Real.log (Real.exp 1 + b)) ^ (α - 1))) by ring]

private lemma summable_and_tsum_tailLogTerm_le {α : ℝ} (hα : 1 < α) :
    Summable (tailLogTerm α) ∧ ∑' k : ℕ+, tailLogTerm α k ≤ 4 / (α - 1) := by
  refine summable_and_tsum_le_of_sum_Icc_le (fun k ↦ le_of_lt (tailLogTerm_pos k)) fun M ↦ ?_
  let F : ℕ → ℝ := fun n ↦ 1 / (Real.log (Real.exp 1 + (n : ℝ))) ^ (α - 1)
  have hstep : ∑ k ∈ Finset.Icc (1 : ℕ+) M, tailLogTerm α k ≤
      (4 / (α - 1)) * ∑ m ∈ Finset.range (M : ℕ), (F m - F (m + 1)) := by
    rw [Finset.mul_sum]
    have hbij : ∑ k ∈ Finset.Icc (1 : ℕ+) M, tailLogTerm α k =
        ∑ m ∈ Finset.range (M : ℕ), tailLogTerm α (Nat.succPNat m) := by
      refine Finset.sum_bij (fun k _ ↦ (k : ℕ) - 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range]
        have hkM : (k : ℕ) ≤ (M : ℕ) := (Finset.mem_Icc.mp hk).2
        have hk1 : 1 ≤ (k : ℕ) := k.pos; omega
      · intro k₁ _ k₂ _ h
        have h1 : 1 ≤ (k₁ : ℕ) := k₁.pos; have h2 : 1 ≤ (k₂ : ℕ) := k₂.pos
        apply PNat.eq; omega
      · intro m hm; rw [Finset.mem_range] at hm
        refine ⟨Nat.succPNat m, Finset.mem_Icc.mpr ⟨one_le, ?_⟩, ?_⟩
        · change m + 1 ≤ (M : ℕ); omega
        · change m + 1 - 1 = m; omega
      · intro k _; congr 1; apply PNat.eq
        have hk1 : 1 ≤ (k : ℕ) := k.pos; change (k : ℕ) = (k : ℕ) - 1 + 1; omega
    rw [hbij]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hst := tailLogTerm_step_bound hα (Nat.succPNat m)
    have hc1 : (((Nat.succPNat m : ℕ+) : ℕ) : ℝ) - 1 = (m : ℝ) := by simp [Nat.cast_add]
    have hc2 : (((Nat.succPNat m : ℕ+) : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by simp
    rwa [hc1, hc2] at hst
  rw [Finset.sum_range_sub'] at hstep
  have hF0 : F 0 = 1 := by dsimp [F]; simp [Real.log_exp]
  have hFM : 0 ≤ F (M : ℕ) := div_nonneg zero_le_one
    (Real.rpow_nonneg (by linarith [one_le_log_exp_add (Nat.cast_nonneg ((M : ℕ)))]) _)
  have h4pos : 0 < 4 / (α - 1) := div_pos (by norm_num) (by linarith)
  nlinarith

private noncomputable def tailLogSum (α : ℝ) (i : ℕ+) : ℝ :=
  ∑' k : ℕ+, if i ≤ k then tailLogTerm α k else 0

private lemma tailLogSum_nonneg (α : ℝ) (i : ℕ+) : 0 ≤ tailLogSum α i := by
  refine tsum_nonneg fun k ↦ ?_; split_ifs
  · exact le_of_lt (tailLogTerm_pos k)
  · exact le_rfl

private lemma tailLogSum_le {α : ℝ} (hα : 1 < α) (i : ℕ+) :
    tailLogSum α i ≤ 4 / (α - 1) := by
  obtain ⟨hsum, hle⟩ := summable_and_tsum_tailLogTerm_le hα
  have hind : Summable (fun k : ℕ+ ↦ if i ≤ k then tailLogTerm α k else 0) :=
    (hsum.indicator {k : ℕ+ | i ≤ k}).congr fun k ↦ by simp [Set.indicator_apply]
  refine le_trans (hind.tsum_le_tsum (fun k ↦ ?_) hsum) hle
  split_ifs
  · exact le_rfl
  · exact le_of_lt (tailLogTerm_pos k)

private lemma tailLogSum_eq_add_succ {α : ℝ} (hα : 1 < α) (i : ℕ+) :
    tailLogSum α i = tailLogTerm α i + tailLogSum α (i + 1) := by
  obtain ⟨hsum, _⟩ := summable_and_tsum_tailLogTerm_le hα
  have hs1 : Summable (fun k : ℕ+ ↦ if i ≤ k then tailLogTerm α k else 0) :=
    (hsum.indicator {k : ℕ+ | i ≤ k}).congr fun k ↦ by simp [Set.indicator_apply]
  rw [tailLogSum, tailLogSum, hs1.tsum_eq_add_tsum_ite i]
  simp only [le_rfl, ↓reduceIte]; congr 1
  refine tsum_congr fun k ↦ ?_
  by_cases hki : k = i
  · subst hki; have hnot : ¬(k + 1 ≤ k) := by intro h; change (k : ℕ) + 1 ≤ (k : ℕ) at h; omega
    simp [hnot]
  · simp only [hki, ↓reduceIte]
    by_cases hik : i ≤ k
    · have hi1k : i + 1 ≤ k := by
        change (i : ℕ) + 1 ≤ (k : ℕ); have h1 : (i : ℕ) ≤ (k : ℕ) := hik
        have h2 : (i : ℕ) ≠ (k : ℕ) := fun h ↦ hki (PNat.eq h.symm); omega
      simp [hik, hi1k]
    · have hnot : ¬(i + 1 ≤ k) := fun h ↦ hik (le_trans (by change (i : ℕ) ≤ (i : ℕ) + 1; omega) h)
      simp [hik, hnot]

private lemma tailLogSum_sub_ge_sum_Icc {α : ℝ} (hα : 1 < α) {j i : ℕ+} (hji : j ≤ i) :
    ∑ k ∈ Finset.Icc j i, tailLogTerm α k ≤ tailLogSum α j - tailLogSum α (i + 1) := by
  obtain ⟨hsum, _⟩ := summable_and_tsum_tailLogTerm_le hα
  have hsj : Summable (fun k : ℕ+ ↦ if j ≤ k then tailLogTerm α k else 0) :=
    (hsum.indicator {k : ℕ+ | j ≤ k}).congr fun k ↦ by simp [Set.indicator_apply]
  have hsi : Summable (fun k : ℕ+ ↦ if i + 1 ≤ k then tailLogTerm α k else 0) :=
    (hsum.indicator {k : ℕ+ | i + 1 ≤ k}).congr fun k ↦ by simp [Set.indicator_apply]
  rw [tailLogSum, tailLogSum, ← hsj.tsum_sub hsi]
  have hdiff : ∀ k : ℕ+,
      (if j ≤ k then tailLogTerm α k else 0) - (if i + 1 ≤ k then tailLogTerm α k else 0) =
        if k ∈ Finset.Icc j i then tailLogTerm α k else 0 := by
    intro k; by_cases hk : k ∈ Finset.Icc j i
    · have hk' := Finset.mem_Icc.mp hk
      have hnot : ¬(i + 1 ≤ k) := by
        intro h; change (i : ℕ) + 1 ≤ (k : ℕ) at h; have : (k : ℕ) ≤ (i : ℕ) := hk'.2; omega
      simp [hk, hk'.1, hnot]
    · simp only [hk, ↓reduceIte]; rw [Finset.mem_Icc, not_and_or] at hk
      rcases hk with hnotjk | hnotki
      · have hnot : ¬(i + 1 ≤ k) := fun h ↦
          hnotjk (le_trans hji (le_trans (by change (i : ℕ) ≤ (i : ℕ) + 1; omega) h))
        simp [hnotjk, hnot]
      · have hi1k : i + 1 ≤ k := by
          change (i : ℕ) + 1 ≤ (k : ℕ); have : ¬((k : ℕ) ≤ (i : ℕ)) := hnotki; omega
        have hjk : j ≤ k := le_trans hji (le_trans (by change (i : ℕ) ≤ (i : ℕ) + 1; omega) hi1k)
        simp [hjk, hi1k]
  simp_rw [hdiff]
  rw [tsum_eq_sum (s := Finset.Icc j i) (fun k hk ↦ by simp [hk])]
  exact Finset.sum_le_sum fun k hk ↦ by simp [hk]

private noncomputable def psiCut (α : ℝ) (a i : ℕ+) : ℝ :=
  if i ≤ a then ((i : ℕ) : ℝ) * tailLogSum α i else 0

private lemma psiCut_nonneg (α : ℝ) (a i : ℕ+) : 0 ≤ psiCut α a i := by
  dsimp [psiCut]; split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (tailLogSum_nonneg α i)
  · exact le_rfl

private lemma psiCut_le {α : ℝ} (hα : 1 < α) (a i : ℕ+) :
    psiCut α a i ≤ (4 / (α - 1)) * ((i : ℕ) : ℝ) := by
  dsimp [psiCut]; split_ifs
  · nlinarith [tailLogSum_le hα i, Nat.cast_nonneg (α := ℝ) (i : ℕ)]
  · exact mul_nonneg (div_nonneg (by norm_num) (by linarith)) (Nat.cast_nonneg _)

private lemma log_exp_add_mul_le {k j : ℕ+} (hk : (k : ℕ) ≤ 2 * (j : ℕ)) :
    Real.log (Real.exp 1 + ((k : ℕ) : ℝ)) ≤ 2 * Real.log (Real.exp 1 + ((j : ℕ) : ℝ)) := by
  have hj1 : (1 : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ (j : ℕ) from j.pos)
  have hexp1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hk_cast : ((k : ℕ) : ℝ) ≤ 2 * ((j : ℕ) : ℝ) := by exact_mod_cast hk
  have hpos : 0 < Real.exp 1 + ((k : ℕ) : ℝ) := by
    linarith [Real.exp_pos 1, Nat.cast_nonneg (α := ℝ) (k : ℕ)]
  calc Real.log (Real.exp 1 + ((k : ℕ) : ℝ))
      ≤ Real.log ((Real.exp 1 + ((j : ℕ) : ℝ)) ^ 2) := Real.log_le_log hpos (by nlinarith)
    _ = 2 * Real.log (Real.exp 1 + ((j : ℕ) : ℝ)) := by rw [Real.log_pow]; norm_num

private lemma rpow_log_exp_add_le {α : ℝ} (hα : 1 < α) {k j : ℕ+} (hk : (k : ℕ) ≤ 2 * (j : ℕ)) :
    (Real.log (Real.exp 1 + ((k : ℕ) : ℝ))) ^ α ≤
      (2 : ℝ) ^ α * (Real.log (Real.exp 1 + ((j : ℕ) : ℝ))) ^ α := by
  calc (Real.log (Real.exp 1 + ((k : ℕ) : ℝ))) ^ α
      ≤ (2 * Real.log (Real.exp 1 + ((j : ℕ) : ℝ))) ^ α :=
        Real.rpow_le_rpow (le_of_lt (log_exp_add_pnat_pos k)) (log_exp_add_mul_le hk) (by linarith)
    _ = (2 : ℝ) ^ α * (Real.log (Real.exp 1 + ((j : ℕ) : ℝ))) ^ α :=
        Real.mul_rpow (by norm_num) (le_of_lt (log_exp_add_pnat_pos j))

private lemma harmonic_block_ge_log_two (j : ℕ+) :
    Real.log 2 ≤ ∑ k ∈ Finset.Icc j (2 * j), (1 / ((k : ℕ) : ℝ)) := by
  have hlog : ∀ k : ℕ+, Real.log (((k : ℕ) : ℝ) + 1) - Real.log ((k : ℕ) : ℝ) ≤
      1 / ((k : ℕ) : ℝ) := by
    intro k
    have hk : (0 : ℝ) < ((k : ℕ) : ℝ) := by exact_mod_cast k.pos
    have hnum_pos : (0 : ℝ) < ((k : ℕ) : ℝ) + 1 := by linarith
    have h1 := Real.log_le_sub_one_of_pos (div_pos hnum_pos hk)
    rw [Real.log_div (ne_of_gt hnum_pos) (ne_of_gt hk)] at h1
    have hsub : (((k : ℕ) : ℝ) + 1) / ((k : ℕ) : ℝ) - 1 = 1 / ((k : ℕ) : ℝ) := by field_simp; ring
    linarith
  have hsum_le : ∑ k ∈ Finset.Icc j (2 * j),
      (Real.log (((k : ℕ) : ℝ) + 1) - Real.log ((k : ℕ) : ℝ)) ≤
      ∑ k ∈ Finset.Icc j (2 * j), (1 / ((k : ℕ) : ℝ)) :=
    Finset.sum_le_sum fun k _ ↦ hlog k
  have hbij : ∑ k ∈ Finset.Icc j (2 * j),
      (Real.log (((k : ℕ) : ℝ) + 1) - Real.log ((k : ℕ) : ℝ)) =
      ∑ m ∈ Finset.Ico (j : ℕ) (2 * (j : ℕ) + 1),
        (Real.log ((m : ℝ) + 1) - Real.log (m : ℝ)) := by
    refine Finset.sum_bij (fun k _ ↦ (k : ℕ)) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_Ico]
      have h1 : (j : ℕ) ≤ (k : ℕ) := hk.1; have h2 : (k : ℕ) ≤ 2 * (j : ℕ) := hk.2; omega
    · intro k₁ _ k₂ _ h; exact PNat.eq h
    · intro m hm; rw [Finset.mem_Ico] at hm
      refine ⟨⟨m, lt_of_lt_of_le j.pos hm.1⟩, Finset.mem_Icc.mpr ⟨hm.1, ?_⟩, rfl⟩
      change m ≤ 2 * (j : ℕ); omega
    · intro _ _; rfl
  rw [hbij] at hsum_le
  have hle : (j : ℕ) ≤ 2 * (j : ℕ) + 1 := by omega
  have hsub := Finset.sum_Ico_sub (fun n : ℕ ↦ Real.log (n : ℝ)) hle
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hsub
  rw [hsub] at hsum_le
  have hjpos : (0 : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast j.pos
  rw [← Real.log_div (by linarith) (ne_of_gt hjpos)] at hsum_le
  have hge2 : (2 : ℝ) ≤ (2 * ((j : ℕ) : ℝ) + 1) / ((j : ℕ) : ℝ) := by
    rw [le_div_iff₀ hjpos]; linarith
  exact le_trans (Real.log_le_log (by norm_num) hge2) hsum_le

private lemma fluxCoeff_psiCut_upper_of_lt {α : ℝ} (hα : 1 < α) {a i j : ℕ+}
    (hji : j ≤ i) (hia : i < a) :
    fluxCoeff (psiCut α a) i j ≤
      -((Real.log 2 / (2 : ℝ) ^ α) * ((j : ℕ) : ℝ) /
        (Real.log (Real.exp 1 + ((j : ℕ) : ℝ))) ^ α) := by
  have hia' : i ≤ a := le_of_lt hia
  have hi1a : i + 1 ≤ a := by
    change (i : ℕ) + 1 ≤ (a : ℕ); have : (i : ℕ) < (a : ℕ) := hia; omega
  have hja : j ≤ a := le_trans hji hia'
  have hdiff_psi : psiCut α a (i + 1) - psiCut α a i =
      tailLogSum α (i + 1) - 1 / (Real.log (Real.exp 1 + ((i : ℕ) : ℝ))) ^ α := by
    simp only [psiCut, hi1a, hia', ↓reduceIte, PNat.add_coe, PNat.val_ofNat, Nat.cast_add,
      Nat.cast_one]
    rw [tailLogSum_eq_add_succ hα i]
    have hipos : ((i : ℕ) : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt i.pos
    dsimp [tailLogTerm]; field_simp; ring
  have hflux : -fluxCoeff (psiCut α a) i j =
      ((j : ℕ) : ℝ) * (tailLogSum α j - tailLogSum α (i + 1)) +
        ((j : ℕ) : ℝ) / (Real.log (Real.exp 1 + ((i : ℕ) : ℝ))) ^ α := by
    rw [fluxCoeff_apply, hdiff_psi]
    simp only [psiCut, hja, ↓reduceIte]; ring
  have hLj_pos : 0 < (Real.log (Real.exp 1 + ((j : ℕ) : ℝ))) ^ α :=
    Real.rpow_pos_of_pos (log_exp_add_pnat_pos j) α
  have h2α_pos : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
  have hj_pos : (0 : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast j.pos
  suffices hgoal : (Real.log 2 / (2 : ℝ) ^ α) * ((j : ℕ) : ℝ) /
      (Real.log (Real.exp 1 + ((j : ℕ) : ℝ))) ^ α ≤ -fluxCoeff (psiCut α a) i j by linarith
  rw [hflux]
  by_cases hcase : (i : ℕ) < 2 * (j : ℕ)
  · have htail_ge : 0 ≤ ((j : ℕ) : ℝ) * (tailLogSum α j - tailLogSum α (i + 1)) :=
      mul_nonneg (le_of_lt hj_pos) (le_trans (Finset.sum_nonneg fun k _ ↦
        le_of_lt (tailLogTerm_pos k)) (tailLogSum_sub_ge_sum_Icc hα hji))
    have hLi_pos : 0 < (Real.log (Real.exp 1 + ((i : ℕ) : ℝ))) ^ α :=
      Real.rpow_pos_of_pos (log_exp_add_pnat_pos i) α
    have hdiv_le : ((j : ℕ) : ℝ) / ((2 : ℝ) ^ α * (Real.log (Real.exp 1 + ((j : ℕ) : ℝ))) ^ α) ≤
        ((j : ℕ) : ℝ) / (Real.log (Real.exp 1 + ((i : ℕ) : ℝ))) ^ α :=
      div_le_div_of_nonneg_left (le_of_lt hj_pos) hLi_pos (rpow_log_exp_add_le hα (le_of_lt hcase))
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : (Real.log 2 / (2 : ℝ) ^ α) * ((j : ℕ) : ℝ) /
        (Real.log (Real.exp 1 + ((j : ℕ) : ℝ))) ^ α ≤
        ((j : ℕ) : ℝ) / ((2 : ℝ) ^ α * (Real.log (Real.exp 1 + ((j : ℕ) : ℝ))) ^ α) := by
      have heq : (Real.log 2 / (2 : ℝ) ^ α) * ((j : ℕ) : ℝ) /
          (Real.log (Real.exp 1 + ((j : ℕ) : ℝ))) ^ α =
          Real.log 2 * (((j : ℕ) : ℝ) /
            ((2 : ℝ) ^ α * (Real.log (Real.exp 1 + ((j : ℕ) : ℝ))) ^ α)) := by ring
      rw [heq]
      nlinarith [div_nonneg (le_of_lt hj_pos) (mul_nonneg (le_of_lt h2α_pos) (le_of_lt hLj_pos))]
    linarith
  · push Not at hcase
    have hsub : Finset.Icc j (2 * j) ⊆ Finset.Icc j i := by
      intro k hk; rw [Finset.mem_Icc] at hk ⊢
      refine ⟨hk.1, ?_⟩; change (k : ℕ) ≤ (i : ℕ); have : (k : ℕ) ≤ 2 * (j : ℕ) := hk.2; omega
    have hsum1 : ∑ k ∈ Finset.Icc j (2 * j), tailLogTerm α k ≤
        tailLogSum α j - tailLogSum α (i + 1) :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ le_of_lt (tailLogTerm_pos k))
        (tailLogSum_sub_ge_sum_Icc hα hji)
    have hterm_ge : ∀ k ∈ Finset.Icc j (2 * j),
        (1 / ((2 : ℝ) ^ α * (Real.log (Real.exp 1 + ((j : ℕ) : ℝ))) ^ α)) *
          (1 / ((k : ℕ) : ℝ)) ≤ tailLogTerm α k := by
      intro k hk
      have hkpos : (0 : ℝ) < ((k : ℕ) : ℝ) := by exact_mod_cast k.pos
      have hLkpos : 0 < (Real.log (Real.exp 1 + ((k : ℕ) : ℝ))) ^ α :=
        Real.rpow_pos_of_pos (log_exp_add_pnat_pos k) α
      have hprod : ((k : ℕ) : ℝ) * (Real.log (Real.exp 1 + ((k : ℕ) : ℝ))) ^ α ≤
          ((k : ℕ) : ℝ) * ((2 : ℝ) ^ α * (Real.log (Real.exp 1 + ((j : ℕ) : ℝ))) ^ α) :=
        mul_le_mul_of_nonneg_left (rpow_log_exp_add_le hα (Finset.mem_Icc.mp hk).2) (le_of_lt hkpos)
      have hdiv := one_div_le_one_div_of_le (mul_pos hkpos hLkpos) hprod
      have heq : 1 / (((k : ℕ) : ℝ) *
          ((2 : ℝ) ^ α * (Real.log (Real.exp 1 + ((j : ℕ) : ℝ))) ^ α)) =
          (1 / ((2 : ℝ) ^ α * (Real.log (Real.exp 1 + ((j : ℕ) : ℝ))) ^ α)) *
            (1 / ((k : ℕ) : ℝ)) := by ring
      rw [← heq]; exact hdiv
    have hsum2 : (Real.log 2 / (2 : ℝ) ^ α) / (Real.log (Real.exp 1 + ((j : ℕ) : ℝ))) ^ α ≤
        tailLogSum α j - tailLogSum α (i + 1) := by
      have h1 := Finset.sum_le_sum hterm_ge
      rw [← Finset.mul_sum] at h1
      have hharm := harmonic_block_ge_log_two j
      have hcoef_pos : 0 < 1 / ((2 : ℝ) ^ α * (Real.log (Real.exp 1 + ((j : ℕ) : ℝ))) ^ α) :=
        div_pos zero_lt_one (mul_pos h2α_pos hLj_pos)
      have h2 : (1 / ((2 : ℝ) ^ α * (Real.log (Real.exp 1 + ((j : ℕ) : ℝ))) ^ α)) * Real.log 2 ≤
          tailLogSum α j - tailLogSum α (i + 1) := by nlinarith
      convert h2 using 1; ring
    have hsecond_nonneg : 0 ≤ ((j : ℕ) : ℝ) / (Real.log (Real.exp 1 + ((i : ℕ) : ℝ))) ^ α :=
      div_nonneg (le_of_lt hj_pos) (Real.rpow_nonneg (le_of_lt (log_exp_add_pnat_pos i)) α)
    have h3 : (Real.log 2 / (2 : ℝ) ^ α) * ((j : ℕ) : ℝ) /
        (Real.log (Real.exp 1 + ((j : ℕ) : ℝ))) ^ α ≤
        ((j : ℕ) : ℝ) * (tailLogSum α j - tailLogSum α (i + 1)) := by
      have heq : (Real.log 2 / (2 : ℝ) ^ α) * ((j : ℕ) : ℝ) /
          (Real.log (Real.exp 1 + ((j : ℕ) : ℝ))) ^ α =
          ((j : ℕ) : ℝ) * ((Real.log 2 / (2 : ℝ) ^ α) /
            (Real.log (Real.exp 1 + ((j : ℕ) : ℝ))) ^ α) := by ring
      rw [heq]; exact mul_le_mul_of_nonneg_left hsum2 (le_of_lt hj_pos)
    linarith

private lemma sq_sum_le_two_sum_tri (b : ℕ+) (u : ℕ+ → ℝ) :
    (∑ i ∈ Finset.Icc (1 : ℕ+) b, u i) ^ 2 ≤
      2 * ∑ i ∈ Finset.Icc (1 : ℕ+) b, ∑ j ∈ Finset.Icc (1 : ℕ+) i, u i * u j := by
  induction b using PNat.recOn with
  | one =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    nlinarith [sq_nonneg (u 1)]
  | succ k ih =>
    have hIcc : Finset.Icc (1 : ℕ+) (k + 1) = insert (k + 1) (Finset.Icc (1 : ℕ+) k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]
      constructor
      · intro ⟨h1, h2⟩
        by_cases hxeq : x = k + 1
        · exact Or.inl hxeq
        · refine Or.inr ⟨h1, ?_⟩
          change (x : ℕ) ≤ (k : ℕ); have : (x : ℕ) ≤ (k : ℕ) + 1 := h2
          have : (x : ℕ) ≠ (k : ℕ) + 1 := fun h ↦ hxeq (PNat.eq h); omega
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨one_le, le_rfl⟩
        · exact ⟨h1, le_trans h2 (by change (k : ℕ) ≤ (k : ℕ) + 1; omega)⟩
    have hnotmem : (k + 1) ∉ Finset.Icc (1 : ℕ+) k := by
      rw [Finset.mem_Icc, not_and_or, not_le]; right
      intro h; change (k : ℕ) + 1 ≤ (k : ℕ) at h; omega
    rw [hIcc, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
    have hinner : ∑ j ∈ Finset.Icc (1 : ℕ+) (k + 1), u (k + 1) * u j =
        u (k + 1) * u (k + 1) + u (k + 1) * ∑ j ∈ Finset.Icc (1 : ℕ+) k, u j := by
      rw [hIcc, Finset.sum_insert hnotmem, ← Finset.mul_sum]
    rw [hinner]
    nlinarith [sq_nonneg (u (k + 1))]

private lemma integral_partial_mass_sq_le {α C : ℝ} (hα : 1 < α) (hC : 0 < C)
    {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ)
    (hΛ_lower : ∀ i j : ℕ+,
      C * (((i : ℕ) : ℝ) + (j : ℕ)) *
        (Real.log (Real.exp 1 + ((min i j : ℕ+) : ℕ))) ^ α ≤ Λ i j)
    (hω : IsSolution Λ ωIn ω) (hM1 : FiniteMass ωIn) (b : ℕ+) {t : ℝ} (ht : 0 ≤ t) :
    ((C * (Real.log 2 / (2 : ℝ) ^ α)) / 2) *
        ∫ s in (0 : ℝ)..t, (∑ i ∈ Finset.Icc (1 : ℕ+) b, ((i : ℕ) : ℝ) * ω i s) ^ 2 ≤
      (4 / (α - 1)) * totalMass ωIn := by
  let a : ℕ+ := b + 1
  let Cα : ℝ := Real.log 2 / (2 : ℝ) ^ α
  have hwid := hω.partial_sum_eq hΛ (psiCut α a) a ht
  have hlhs_nonneg : 0 ≤ ∑ i ∈ Finset.Icc (1 : ℕ+) a, psiCut α a i * ω i t :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (psiCut_nonneg α a i) (hω.nonneg i t ht)
  have hlhs_init : ∑ i ∈ Finset.Icc (1 : ℕ+) a, psiCut α a i * ωIn i ≤
      (4 / (α - 1)) * totalMass ωIn := by
    calc ∑ i ∈ Finset.Icc (1 : ℕ+) a, psiCut α a i * ωIn i
        ≤ ∑ i ∈ Finset.Icc (1 : ℕ+) a, (4 / (α - 1)) * (((i : ℕ) : ℝ) * ωIn i) :=
          Finset.sum_le_sum fun i _ ↦ by
            have := mul_le_mul_of_nonneg_right (psiCut_le hα a i) (hω.initial_nonneg i); linarith
      _ = (4 / (α - 1)) * ∑ i ∈ Finset.Icc (1 : ℕ+) a, ((i : ℕ) : ℝ) * ωIn i := by
          rw [← Finset.mul_sum]
      _ ≤ (4 / (α - 1)) * totalMass ωIn := by
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by norm_num) (by linarith))
          rw [totalMass_apply]
          exact hM1.sum_le_tsum (Finset.Icc (1 : ℕ+) a) fun i _ ↦
            mul_nonneg (Nat.cast_nonneg _) (hω.initial_nonneg i)
  have hIco_eq : Finset.Ico (1 : ℕ+) a = Finset.Icc (1 : ℕ+) b := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦
        ⟨h1, by change (x : ℕ) ≤ (b : ℕ); have : (x : ℕ) < (b : ℕ) + 1 := h2; omega⟩,
      fun ⟨h1, h2⟩ ↦
        ⟨h1, by change (x : ℕ) < (b : ℕ) + 1; have : (x : ℕ) ≤ (b : ℕ) := h2; omega⟩⟩
  have hpointwise : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ((∑ i ∈ Finset.Ico (1 : ℕ+) a, ∑ j ∈ Finset.Icc (1 : ℕ+) i,
          fluxCoeff (psiCut α a) i j * Λ i j * ω i s * ω j s) -
        psiCut α a a * mergeLossSum Λ (fun k ↦ ω k s) a -
        ∑ i ∈ Finset.Icc (1 : ℕ+) a, psiCut α a i *
          (∑' j : ℕ+, if a ≤ j then Λ i j * ω i s * ω j s else 0)) ≤
      -((C * Cα) / 2) * (∑ i ∈ Finset.Icc (1 : ℕ+) b, ((i : ℕ) : ℝ) * ω i s) ^ 2 := by
    intro s hs
    have hmerge : 0 ≤ psiCut α a a * mergeLossSum Λ (fun k ↦ ω k s) a :=
      mul_nonneg (psiCut_nonneg α a a) (mul_nonneg (hω.nonneg a s hs.1)
        (Finset.sum_nonneg fun j _ ↦
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hΛ.nonneg a j)) (hω.nonneg j s hs.1)))
    have hfrag : 0 ≤ ∑ i ∈ Finset.Icc (1 : ℕ+) a, psiCut α a i *
        (∑' j : ℕ+, if a ≤ j then Λ i j * ω i s * ω j s else 0) := by
      refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (psiCut_nonneg α a i) (tsum_nonneg fun j ↦ ?_)
      split_ifs
      · exact mul_nonneg (mul_nonneg (hΛ.nonneg i j) (hω.nonneg i s hs.1)) (hω.nonneg j s hs.1)
      · exact le_rfl
    rw [hIco_eq]
    have hterm : ∀ i ∈ Finset.Icc (1 : ℕ+) b, ∀ j ∈ Finset.Icc (1 : ℕ+) i,
        fluxCoeff (psiCut α a) i j * Λ i j * ω i s * ω j s ≤
          -(C * Cα) * ((((i : ℕ) : ℝ) * ω i s) * (((j : ℕ) : ℝ) * ω j s)) := by
      intro i hi j hj
      have hji : j ≤ i := (Finset.mem_Icc.mp hj).2
      have hia : i < a := by
        change (i : ℕ) < (b : ℕ) + 1; have : (i : ℕ) ≤ (b : ℕ) := (Finset.mem_Icc.mp hi).2; omega
      have hflux := fluxCoeff_psiCut_upper_of_lt hα hji hia
      have hΛij := hΛ_lower i j; rw [min_eq_right hji] at hΛij
      have hLj_pos : 0 < (Real.log (Real.exp 1 + ((j : ℕ) : ℝ))) ^ α :=
        Real.rpow_pos_of_pos (log_exp_add_pnat_pos j) α
      have hΛ_ge : C * ((i : ℕ) : ℝ) * (Real.log (Real.exp 1 + ((j : ℕ) : ℝ))) ^ α ≤ Λ i j :=
        le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by linarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)]) (le_of_lt hC)) (le_of_lt hLj_pos)) hΛij
      have hCα_pos : 0 < Cα :=
        div_pos (Real.log_pos (by norm_num)) (Real.rpow_pos_of_pos (by norm_num) α)
      have hneg : -(Cα * ((j : ℕ) : ℝ) / (Real.log (Real.exp 1 + ((j : ℕ) : ℝ))) ^ α) ≤ 0 := by
        have : 0 ≤ Cα * ((j : ℕ) : ℝ) / (Real.log (Real.exp 1 + ((j : ℕ) : ℝ))) ^ α :=
          div_nonneg (mul_nonneg (le_of_lt hCα_pos) (Nat.cast_nonneg _)) (le_of_lt hLj_pos)
        linarith
      have hprod1 : fluxCoeff (psiCut α a) i j * Λ i j ≤
          -(C * Cα) * (((i : ℕ) : ℝ) * ((j : ℕ) : ℝ)) := by
        have h1 : fluxCoeff (psiCut α a) i j * Λ i j ≤
            -(Cα * ((j : ℕ) : ℝ) / (Real.log (Real.exp 1 + ((j : ℕ) : ℝ))) ^ α) *
              (C * ((i : ℕ) : ℝ) * (Real.log (Real.exp 1 + ((j : ℕ) : ℝ))) ^ α) :=
          le_trans (mul_le_mul_of_nonneg_right hflux (hΛ.nonneg i j))
            (mul_le_mul_of_nonpos_left hΛ_ge hneg)
        have hcancel : -(Cα * ((j : ℕ) : ℝ) / (Real.log (Real.exp 1 + ((j : ℕ) : ℝ))) ^ α) *
            (C * ((i : ℕ) : ℝ) * (Real.log (Real.exp 1 + ((j : ℕ) : ℝ))) ^ α) =
            -(C * Cα) * (((i : ℕ) : ℝ) * ((j : ℕ) : ℝ)) := by
          have hne : (Real.log (Real.exp 1 + ((j : ℕ) : ℝ))) ^ α ≠ 0 := ne_of_gt hLj_pos
          field_simp
        linarith
      have hmul := mul_le_mul_of_nonneg_right hprod1
        (mul_nonneg (hω.nonneg i s hs.1) (hω.nonneg j s hs.1))
      linarith [show fluxCoeff (psiCut α a) i j * Λ i j * ω i s * ω j s =
          (fluxCoeff (psiCut α a) i j * Λ i j) * (ω i s * ω j s) by ring,
        show (-(C * Cα) * (((i : ℕ) : ℝ) * ((j : ℕ) : ℝ))) * (ω i s * ω j s) =
          -(C * Cα) * ((((i : ℕ) : ℝ) * ω i s) * (((j : ℕ) : ℝ) * ω j s)) by ring]
    have hdouble :
        ∑ i ∈ Finset.Icc (1 : ℕ+) b, ∑ j ∈ Finset.Icc (1 : ℕ+) i,
          fluxCoeff (psiCut α a) i j * Λ i j * ω i s * ω j s ≤
        -((C * Cα) / 2) * (∑ i ∈ Finset.Icc (1 : ℕ+) b, ((i : ℕ) : ℝ) * ω i s) ^ 2 := by
      calc ∑ i ∈ Finset.Icc (1 : ℕ+) b, ∑ j ∈ Finset.Icc (1 : ℕ+) i,
              fluxCoeff (psiCut α a) i j * Λ i j * ω i s * ω j s
          ≤ ∑ i ∈ Finset.Icc (1 : ℕ+) b, ∑ j ∈ Finset.Icc (1 : ℕ+) i,
              -(C * Cα) * ((((i : ℕ) : ℝ) * ω i s) * (((j : ℕ) : ℝ) * ω j s)) :=
            Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hterm i hi j hj
        _ = -(C * Cα) * ∑ i ∈ Finset.Icc (1 : ℕ+) b, ∑ j ∈ Finset.Icc (1 : ℕ+) i,
              (((i : ℕ) : ℝ) * ω i s) * (((j : ℕ) : ℝ) * ω j s) := by simp_rw [← Finset.mul_sum]
        _ ≤ -((C * Cα) / 2) * (∑ i ∈ Finset.Icc (1 : ℕ+) b, ((i : ℕ) : ℝ) * ω i s) ^ 2 := by
            have htri := sq_sum_le_two_sum_tri b (fun i ↦ ((i : ℕ) : ℝ) * ω i s)
            have hCCα : 0 ≤ C * Cα := mul_nonneg (le_of_lt hC)
              (div_nonneg (Real.log_nonneg (by norm_num)) (Real.rpow_nonneg (by norm_num) α))
            nlinarith
    linarith
  have hint_rhs : IntervalIntegrable
      (fun s ↦ -((C * Cα) / 2) * (∑ i ∈ Finset.Icc (1 : ℕ+) b, ((i : ℕ) : ℝ) * ω i s) ^ 2)
      volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    exact ContinuousOn.integrableOn_Icc (continuousOn_const.mul
      ((continuousOn_finset_sum_pnat _ _ fun i _ ↦
        continuousOn_const.mul (hω.continuousOn i ht)).pow 2))
  have hmono := intervalIntegral.integral_mono_on ht
    (intervalIntegrable_weighted_truncation hΛ hω (psiCut α a) a le_rfl ht) hint_rhs hpointwise
  rw [intervalIntegral.integral_const_mul] at hmono
  linarith

/-- **Proposition 4.1 (Critical logarithmic gelation)**: if
$\Lambda_{i,j} \ge C (i + j) \log^\alpha(e + i \wedge j)$ with $\alpha > 1$ and $C > 0$, then
there exists $C_* > 0$ depending only on $\alpha$ and $C$ such that every solution with
$0 < M_1^{\mathrm{in}} < \infty$ satisfies $M_1(t) < M_1^{\mathrm{in}}$ for all
$t > C_* / M_1^{\mathrm{in}}$. -/
theorem critical_log_gelation {α C : ℝ} (hα : 1 < α) (hC : 0 < C) :
    ∃ Cstar : ℝ, 0 < Cstar ∧
      ∀ {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ},
        IsSymmetricNonnegKernel Λ →
        (∀ i j : ℕ+,
          C * (((i : ℕ) : ℝ) + (j : ℕ)) *
            (Real.log (Real.exp 1 + ((min i j : ℕ+) : ℕ))) ^ α ≤ Λ i j) →
        IsSolution Λ ωIn ω →
        FiniteMass ωIn →
        0 < totalMass ωIn →
        ∀ t : ℝ, Cstar / totalMass ωIn < t → totalMass (fun i ↦ ω i t) < totalMass ωIn := by
  let Cα : ℝ := Real.log 2 / (2 : ℝ) ^ α
  let C'α : ℝ := 4 / (α - 1)
  have hCα_pos : 0 < Cα :=
    div_pos (Real.log_pos (by norm_num)) (Real.rpow_pos_of_pos (by norm_num) α)
  have hC'α_pos : 0 < C'α := div_pos (by norm_num) (by linarith)
  refine ⟨32 * C'α / (C * Cα), div_pos (by positivity) (mul_pos hC hCα_pos), ?_⟩
  intro Λ ωIn ω hΛ hΛ_lower hω hM1 hM1_pos t ht_bound
  by_contra hnot_lt
  push Not at hnot_lt
  have ht_pos : 0 < t :=
    lt_trans (div_pos (div_pos (by positivity) (mul_pos hC hCα_pos)) hM1_pos) ht_bound
  have ht_nonneg : 0 ≤ t := le_of_lt ht_pos
  have hlim := tendsto_sum_Icc_pnat (totalMass_le_initial hΛ hω hM1 ht_nonneg).1
  rw [totalMass_apply (fun i ↦ ω i t)] at hnot_lt
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp hlim).1 (totalMass ωIn / 2) (by linarith))
  have hSb_t : totalMass ωIn / 2 ≤ ∑ i ∈ Finset.Icc (1 : ℕ+) b, ((i : ℕ) : ℝ) * ω i t :=
    le_of_lt (hb b le_rfl)
  have hsq_bound := integral_partial_mass_sq_le hα hC hΛ hΛ_lower hω hM1 b ht_nonneg
  have hconst_int : ∫ _ in (0 : ℝ)..t, (totalMass ωIn / 2) ^ 2 ≤
      ∫ s in (0 : ℝ)..t, (∑ i ∈ Finset.Icc (1 : ℕ+) b, ((i : ℕ) : ℝ) * ω i s) ^ 2 := by
    refine intervalIntegral.integral_mono_on ht_nonneg intervalIntegrable_const ?_ fun s hs ↦ ?_
    · rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht_nonneg]
      exact ContinuousOn.integrableOn_Icc ((continuousOn_finset_sum_pnat _ _ fun i _ ↦
        continuousOn_const.mul (hω.continuousOn i ht_nonneg)).pow 2)
    · have hnonneg : 0 ≤ ∑ i ∈ Finset.Icc (1 : ℕ+) b, ((i : ℕ) : ℝ) * ω i s :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hω.nonneg i s hs.1)
      exact sq_le_sq' (by linarith) (le_trans hSb_t (partial_mass_anti hΛ hω b hs.1 hs.2))
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hconst_int
  have h1 : ((C * Cα) / 2) * (t * (totalMass ωIn / 2) ^ 2) ≤ C'α * totalMass ωIn :=
    le_trans (mul_le_mul_of_nonneg_left hconst_int (le_of_lt (half_pos (mul_pos hC hCα_pos))))
      hsq_bound
  have h2 : t * (totalMass ωIn) ^ 2 ≤ (8 * C'α / (C * Cα)) * totalMass ωIn := by
    have hmul : (C * Cα) * (t * (totalMass ωIn) ^ 2) ≤ 8 * C'α * totalMass ωIn := by linarith
    calc t * (totalMass ωIn) ^ 2
        = ((C * Cα) * (t * (totalMass ωIn) ^ 2)) / (C * Cα) := by
          field_simp [ne_of_gt (mul_pos hC hCα_pos)]
      _ ≤ (8 * C'α * totalMass ωIn) / (C * Cα) :=
          div_le_div_of_nonneg_right hmul (le_of_lt (mul_pos hC hCα_pos))
      _ = (8 * C'α / (C * Cα)) * totalMass ωIn := by ring
  have h3 : t ≤ (8 * C'α / (C * Cα)) / totalMass ωIn := by
    rw [le_div_iff₀ hM1_pos]; nlinarith
  have h4 : (8 * C'α / (C * Cα)) / totalMass ωIn < (32 * C'α / (C * Cα)) / totalMass ωIn :=
    div_lt_div_of_pos_right (div_lt_div_of_pos_right (by linarith) (mul_pos hC hCα_pos)) hM1_pos
  linarith

/-! ### Discrete Logarithmic Jensen Inequality -/

private lemma monotoneOn_mul_log_exp_add_div {B : ℝ} (hB : 0 ≤ B) :
    MonotoneOn (fun z : ℝ ↦ z * Real.log (Real.exp 1 + B / z)) (Set.Ioi (0 : ℝ)) := by
  let φ : ℝ → ℝ := fun z ↦ z * Real.log (Real.exp 1 + B * z⁻¹)
  have hφ_eq : (fun z : ℝ ↦ z * Real.log (Real.exp 1 + B / z)) = φ := by
    ext z; dsimp [φ]; rw [div_eq_mul_inv]
  rw [hφ_eq]
  have hderiv : ∀ z ∈ Set.Ioi (0 : ℝ),
      HasDerivAt φ (Real.log (Real.exp 1 + B / z) - (B / z) / (Real.exp 1 + B / z)) z := by
    intro z hz
    have hzne : z ≠ 0 := ne_of_gt hz
    have hpos : 0 < Real.exp 1 + B * z⁻¹ := by
      linarith [Real.exp_pos 1, mul_nonneg hB (inv_nonneg.mpr (le_of_lt hz))]
    have hd1 : HasDerivAt (fun x : ℝ ↦ Real.exp 1 + B * x⁻¹) (B * (-1 / z ^ 2)) z :=
      (((hasDerivAt_id z).inv hzne).const_mul B).const_add (Real.exp 1)
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.log (Real.exp 1 + B * x⁻¹))
        ((B * (-1 / z ^ 2)) / (Real.exp 1 + B * z⁻¹)) z :=
      hd1.log (ne_of_gt hpos)
    have hmul := (hasDerivAt_id z).mul hd2
    change HasDerivAt φ _ z at hmul
    convert hmul using 1
    dsimp only [id_eq]; field_simp; ring
  refine monotoneOn_of_deriv_nonneg (convex_Ioi (0 : ℝ))
    (fun z hz ↦ (hderiv z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ by
      rw [interior_Ioi] at hz; exact (hderiv z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ ?_)
  rw [interior_Ioi] at hz; rw [(hderiv z hz).deriv]
  have hlog : 1 ≤ Real.log (Real.exp 1 + B / z) :=
    one_le_log_exp_add (div_nonneg hB (le_of_lt hz))
  have hfrac : (B / z) / (Real.exp 1 + B / z) ≤ 1 := by
    rw [div_le_one (by linarith [Real.exp_pos 1, div_nonneg hB (le_of_lt hz)])]
    linarith [Real.exp_pos 1]
  linarith

/-- **Discrete logarithmic Jensen bound**: for any nonnegative weights
$(\omega_i)_{i=1}^N$ and $A \ge \sum_{i=1}^N i\,\omega_i$ with $A > 0$,
$$
  \sum_{i=1}^N i \log(e + i)\,\omega_i
  \le A \log\!\left(e + \frac{1}{A}\sum_{i=1}^N i^2 \omega_i\right).
$$ -/
theorem discrete_jensen_x_log_add (N : ℕ+) {ω : ℕ+ → ℝ} (hω : ∀ i : ℕ+, 0 ≤ ω i)
    {A : ℝ} (hA_pos : 0 < A)
    (hA_ge : ∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) * ω i ≤ A) :
    ∑ i ∈ Finset.Icc (1 : ℕ+) N,
        ((i : ℕ) : ℝ) * Real.log (Real.exp 1 + ((i : ℕ) : ℝ)) * ω i ≤
      A * Real.log (Real.exp 1 +
        (∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) ^ (2 : ℕ) * ω i) / A) := by
  let s := Finset.Icc (1 : ℕ+) N
  let Z : ℝ := ∑ i ∈ s, ((i : ℕ) : ℝ) * ω i
  let B : ℝ := ∑ i ∈ s, ((i : ℕ) : ℝ) ^ (2 : ℕ) * ω i
  have hZ_nonneg : 0 ≤ Z := Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hω i)
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (hω i)
  rcases eq_or_lt_of_le hZ_nonneg with hZ0 | hZ_pos
  · have hterm0 : ∀ i ∈ s, ((i : ℕ) : ℝ) * ω i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        mul_nonneg (Nat.cast_nonneg _) (hω i)).mp hZ0.symm
    have hlhs0 : ∑ i ∈ s, ((i : ℕ) : ℝ) * Real.log (Real.exp 1 + ((i : ℕ) : ℝ)) * ω i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        calc ((i : ℕ) : ℝ) * Real.log (Real.exp 1 + ((i : ℕ) : ℝ)) * ω i
            = (((i : ℕ) : ℝ) * ω i) * Real.log (Real.exp 1 + ((i : ℕ) : ℝ)) := by ring
          _ = 0 := by rw [hterm0 i hi, zero_mul]
    rw [hlhs0]
    exact mul_nonneg (le_of_lt hA_pos)
      (by linarith [one_le_log_exp_add (div_nonneg hB_nonneg (le_of_lt hA_pos))])
  · have hjensen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
      (t := s) (w := fun i ↦ ((i : ℕ) : ℝ) * ω i / Z)
      (p := fun i ↦ Real.exp 1 + ((i : ℕ) : ℝ))
      (fun i _ ↦ div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hω i)) (le_of_lt hZ_pos))
      (by rw [← Finset.sum_div]; exact div_self (ne_of_gt hZ_pos))
      (fun i _ ↦ by rw [Set.mem_Ioi]; linarith [Real.exp_pos 1, Nat.cast_nonneg (α := ℝ) (i : ℕ)])
    simp only [smul_eq_mul] at hjensen
    have hsum_arg : ∑ i ∈ s, ((i : ℕ) : ℝ) * ω i / Z * (Real.exp 1 + ((i : ℕ) : ℝ)) =
        Real.exp 1 + B / Z := by
      have hsplit : ∀ i ∈ s, ((i : ℕ) : ℝ) * ω i / Z * (Real.exp 1 + ((i : ℕ) : ℝ)) =
          Real.exp 1 * (((i : ℕ) : ℝ) * ω i / Z) + (((i : ℕ) : ℝ) ^ (2 : ℕ) * ω i) / Z :=
        fun i _ ↦ by ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
        ← Finset.sum_div, div_self (ne_of_gt hZ_pos), mul_one]
    rw [hsum_arg] at hjensen
    have hZ_step : ∑ i ∈ s, ((i : ℕ) : ℝ) * Real.log (Real.exp 1 + ((i : ℕ) : ℝ)) * ω i ≤
        Z * Real.log (Real.exp 1 + B / Z) := by
      have hmul := mul_le_mul_of_nonneg_left hjensen (le_of_lt hZ_pos)
      rw [Finset.mul_sum] at hmul
      have hne : Z ≠ 0 := ne_of_gt hZ_pos
      have heq : ∑ i ∈ s, Z * (((i : ℕ) : ℝ) * ω i / Z *
          Real.log (Real.exp 1 + ((i : ℕ) : ℝ))) =
          ∑ i ∈ s, ((i : ℕ) : ℝ) * Real.log (Real.exp 1 + ((i : ℕ) : ℝ)) * ω i :=
        Finset.sum_congr rfl fun i _ ↦ by field_simp
      linarith
    exact le_trans hZ_step (monotoneOn_mul_log_exp_add_div hB_nonneg hZ_pos hA_pos hA_ge)

/-! ### Proposition 4.2: Critical Logarithmic Mass Conservation -/

private noncomputable def psiSq (N i : ℕ+) : ℝ :=
  if i ≤ N then ((i : ℕ) : ℝ) ^ (2 : ℕ) else 0

private lemma psiSq_nonneg (N i : ℕ+) : 0 ≤ psiSq N i := by
  dsimp [psiSq]; split_ifs
  · exact sq_nonneg _
  · exact le_rfl

private lemma fluxCoeff_psiSq_le {N i j : ℕ+} (hji : j ≤ i) (hiN : i < N) :
    fluxCoeff (psiSq N) i j ≤ 2 * ((i : ℕ) : ℝ) * ((j : ℕ) : ℝ) := by
  have hiN' : i ≤ N := le_of_lt hiN
  have hi1N : i + 1 ≤ N := by
    change (i : ℕ) + 1 ≤ (N : ℕ); have : (i : ℕ) < (N : ℕ) := hiN; omega
  rw [fluxCoeff_apply]
  simp only [psiSq, hi1N, hiN', le_trans hji hiN', ↓reduceIte, PNat.add_coe, PNat.val_ofNat,
    Nat.cast_add, Nat.cast_one]
  have hj1 : (1 : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ (j : ℕ) from j.pos)
  nlinarith

private lemma partial_second_moment_integral_ineq {C₁ : ℝ} (hC₁ : 0 < C₁)
    {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ)
    (hΛ_upper : ∀ i j : ℕ+,
      Λ i j ≤ C₁ * (((i : ℕ) : ℝ) + (j : ℕ)) *
        Real.log (Real.exp 1 + ((min i j : ℕ+) : ℕ)))
    (hω : IsSolution Λ ωIn ω) (hM1 : FiniteMass ωIn) (hM1_pos : 0 < totalMass ωIn)
    (hM2 : FiniteSecondMoment ωIn) (N : ℕ+) {s : ℝ} (hs : 0 ≤ s) :
    ∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) ^ (2 : ℕ) * ω i s ≤
      (∑' i : ℕ+, ((i : ℕ) : ℝ) ^ (2 : ℕ) * ωIn i) +
      4 * C₁ * totalMass ωIn * ∫ u in (0 : ℝ)..s,
        (∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) ^ (2 : ℕ) * ω i u) *
          Real.log (Real.exp 1 +
            (∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) ^ (2 : ℕ) * ω i u) / totalMass ωIn) := by
  have hwid := hω.partial_sum_eq hΛ (psiSq N) N hs
  have hlhs_eq : ∑ i ∈ Finset.Icc (1 : ℕ+) N, psiSq N i * ω i s =
      ∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) ^ (2 : ℕ) * ω i s :=
    Finset.sum_congr rfl fun i hi ↦ by simp [psiSq, (Finset.mem_Icc.mp hi).2]
  have hinit_le : ∑ i ∈ Finset.Icc (1 : ℕ+) N, psiSq N i * ωIn i ≤
      ∑' i : ℕ+, ((i : ℕ) : ℝ) ^ (2 : ℕ) * ωIn i := by
    have heq : ∑ i ∈ Finset.Icc (1 : ℕ+) N, psiSq N i * ωIn i =
        ∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) ^ (2 : ℕ) * ωIn i :=
      Finset.sum_congr rfl fun i hi ↦ by simp [psiSq, (Finset.mem_Icc.mp hi).2]
    rw [heq]
    exact hM2.sum_le_tsum (Finset.Icc (1 : ℕ+) N) fun i _ ↦
      mul_nonneg (sq_nonneg _) (hω.initial_nonneg i)
  have hpointwise : ∀ u ∈ Set.Icc (0 : ℝ) s,
      ((∑ i ∈ Finset.Ico (1 : ℕ+) N, ∑ j ∈ Finset.Icc (1 : ℕ+) i,
          fluxCoeff (psiSq N) i j * Λ i j * ω i u * ω j u) -
        psiSq N N * mergeLossSum Λ (fun k ↦ ω k u) N -
        ∑ i ∈ Finset.Icc (1 : ℕ+) N, psiSq N i *
          (∑' j : ℕ+, if N ≤ j then Λ i j * ω i u * ω j u else 0)) ≤
      4 * C₁ * totalMass ωIn *
        ((∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) ^ (2 : ℕ) * ω i u) *
          Real.log (Real.exp 1 +
            (∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) ^ (2 : ℕ) * ω i u) / totalMass ωIn)) := by
    intro u hu
    have hmerge : 0 ≤ psiSq N N * mergeLossSum Λ (fun k ↦ ω k u) N :=
      mul_nonneg (psiSq_nonneg N N) (mul_nonneg (hω.nonneg N u hu.1)
        (Finset.sum_nonneg fun j _ ↦
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hΛ.nonneg N j)) (hω.nonneg j u hu.1)))
    have hfrag : 0 ≤ ∑ i ∈ Finset.Icc (1 : ℕ+) N, psiSq N i *
        (∑' j : ℕ+, if N ≤ j then Λ i j * ω i u * ω j u else 0) := by
      refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (psiSq_nonneg N i) (tsum_nonneg fun j ↦ ?_)
      split_ifs
      · exact mul_nonneg (mul_nonneg (hΛ.nonneg i j) (hω.nonneg i u hu.1)) (hω.nonneg j u hu.1)
      · exact le_rfl
    have hterm : ∀ i ∈ Finset.Ico (1 : ℕ+) N, ∀ j ∈ Finset.Icc (1 : ℕ+) i,
        fluxCoeff (psiSq N) i j * Λ i j * ω i u * ω j u ≤
          4 * C₁ * (((i : ℕ) : ℝ) ^ (2 : ℕ) * ω i u) *
            (((j : ℕ) : ℝ) * Real.log (Real.exp 1 + ((j : ℕ) : ℝ)) * ω j u) := by
      intro i hi j hj
      have hji : j ≤ i := (Finset.mem_Icc.mp hj).2
      have hΛij := hΛ_upper i j; rw [min_eq_right hji] at hΛij
      have hj_le_i : ((j : ℕ) : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hji
      have hΛ_le : Λ i j ≤ 2 * C₁ * ((i : ℕ) : ℝ) * Real.log (Real.exp 1 + ((j : ℕ) : ℝ)) :=
        le_trans hΛij (mul_le_mul_of_nonneg_right (by nlinarith)
          (le_of_lt (log_exp_add_pnat_pos j)))
      have hprod : fluxCoeff (psiSq N) i j * Λ i j ≤
          4 * C₁ * ((i : ℕ) : ℝ) ^ (2 : ℕ) *
            (((j : ℕ) : ℝ) * Real.log (Real.exp 1 + ((j : ℕ) : ℝ))) := by
        have h1 := le_trans (mul_le_mul_of_nonneg_right
          (fluxCoeff_psiSq_le hji (Finset.mem_Ico.mp hi).2) (hΛ.nonneg i j))
          (mul_le_mul_of_nonneg_left hΛ_le (by positivity))
        linarith [show (2 * ((i : ℕ) : ℝ) * ((j : ℕ) : ℝ)) *
            (2 * C₁ * ((i : ℕ) : ℝ) * Real.log (Real.exp 1 + ((j : ℕ) : ℝ))) =
          4 * C₁ * ((i : ℕ) : ℝ) ^ (2 : ℕ) *
            (((j : ℕ) : ℝ) * Real.log (Real.exp 1 + ((j : ℕ) : ℝ))) by ring]
      have hmul := mul_le_mul_of_nonneg_right hprod
        (mul_nonneg (hω.nonneg i u hu.1) (hω.nonneg j u hu.1))
      linarith [show fluxCoeff (psiSq N) i j * Λ i j * ω i u * ω j u =
          (fluxCoeff (psiSq N) i j * Λ i j) * (ω i u * ω j u) by ring,
        show (4 * C₁ * ((i : ℕ) : ℝ) ^ (2 : ℕ) *
            (((j : ℕ) : ℝ) * Real.log (Real.exp 1 + ((j : ℕ) : ℝ)))) * (ω i u * ω j u) =
          4 * C₁ * (((i : ℕ) : ℝ) ^ (2 : ℕ) * ω i u) *
            (((j : ℕ) : ℝ) * Real.log (Real.exp 1 + ((j : ℕ) : ℝ)) * ω j u) by ring]
    have hterm_nonneg : ∀ (i j : ℕ+),
        0 ≤ 4 * C₁ * (((i : ℕ) : ℝ) ^ (2 : ℕ) * ω i u) *
          (((j : ℕ) : ℝ) * Real.log (Real.exp 1 + ((j : ℕ) : ℝ)) * ω j u) := fun i j ↦
      mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (hω.nonneg i u hu.1)))
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (log_exp_add_pnat_pos j)))
          (hω.nonneg j u hu.1))
    have hdouble :
        ∑ i ∈ Finset.Ico (1 : ℕ+) N, ∑ j ∈ Finset.Icc (1 : ℕ+) i,
          fluxCoeff (psiSq N) i j * Λ i j * ω i u * ω j u ≤
        4 * C₁ * (∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) ^ (2 : ℕ) * ω i u) *
          (∑ j ∈ Finset.Icc (1 : ℕ+) N,
            ((j : ℕ) : ℝ) * Real.log (Real.exp 1 + ((j : ℕ) : ℝ)) * ω j u) := by
      calc ∑ i ∈ Finset.Ico (1 : ℕ+) N, ∑ j ∈ Finset.Icc (1 : ℕ+) i,
              fluxCoeff (psiSq N) i j * Λ i j * ω i u * ω j u
          ≤ ∑ i ∈ Finset.Ico (1 : ℕ+) N, ∑ j ∈ Finset.Icc (1 : ℕ+) i,
              4 * C₁ * (((i : ℕ) : ℝ) ^ (2 : ℕ) * ω i u) *
                (((j : ℕ) : ℝ) * Real.log (Real.exp 1 + ((j : ℕ) : ℝ)) * ω j u) :=
            Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hterm i hi j hj
        _ ≤ ∑ i ∈ Finset.Ico (1 : ℕ+) N, ∑ j ∈ Finset.Icc (1 : ℕ+) N,
              4 * C₁ * (((i : ℕ) : ℝ) ^ (2 : ℕ) * ω i u) *
                (((j : ℕ) : ℝ) * Real.log (Real.exp 1 + ((j : ℕ) : ℝ)) * ω j u) :=
            Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Icc_subset_Icc_right (le_of_lt (Finset.mem_Ico.mp hi).2))
              fun j _ _ ↦ hterm_nonneg i j
        _ ≤ ∑ i ∈ Finset.Icc (1 : ℕ+) N, ∑ j ∈ Finset.Icc (1 : ℕ+) N,
              4 * C₁ * (((i : ℕ) : ℝ) ^ (2 : ℕ) * ω i u) *
                (((j : ℕ) : ℝ) * Real.log (Real.exp 1 + ((j : ℕ) : ℝ)) * ω j u) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self
              fun i _ _ ↦ Finset.sum_nonneg fun j _ ↦ hterm_nonneg i j
        _ = 4 * C₁ * (∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) ^ (2 : ℕ) * ω i u) *
              (∑ j ∈ Finset.Icc (1 : ℕ+) N,
                ((j : ℕ) : ℝ) * Real.log (Real.exp 1 + ((j : ℕ) : ℝ)) * ω j u) := by
            have hrow : ∀ i ∈ Finset.Icc (1 : ℕ+) N,
                ∑ j ∈ Finset.Icc (1 : ℕ+) N,
                  4 * C₁ * (((i : ℕ) : ℝ) ^ (2 : ℕ) * ω i u) *
                    (((j : ℕ) : ℝ) * Real.log (Real.exp 1 + ((j : ℕ) : ℝ)) * ω j u) =
                (4 * C₁ * (((i : ℕ) : ℝ) ^ (2 : ℕ) * ω i u)) *
                  ∑ j ∈ Finset.Icc (1 : ℕ+) N,
                    ((j : ℕ) : ℝ) * Real.log (Real.exp 1 + ((j : ℕ) : ℝ)) * ω j u := fun i _ ↦
              (Finset.mul_sum _ _ _).symm
            rw [Finset.sum_congr rfl hrow, ← Finset.sum_mul, ← Finset.mul_sum]
    have hjensen := discrete_jensen_x_log_add N (fun j ↦ hω.nonneg j u hu.1) hM1_pos
      (partial_mass_le_initial hΛ hω hM1 N hu.1)
    have hX_nonneg : 0 ≤ ∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) ^ (2 : ℕ) * ω i u :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (hω.nonneg i u hu.1)
    have hstep2 := mul_le_mul_of_nonneg_left hjensen (mul_nonneg (by positivity) hX_nonneg)
    linarith
  have hint_rhs : IntervalIntegrable (fun u ↦
      4 * C₁ * totalMass ωIn *
        ((∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) ^ (2 : ℕ) * ω i u) *
          Real.log (Real.exp 1 +
            (∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) ^ (2 : ℕ) * ω i u) / totalMass ωIn)))
      volume 0 s := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs]
    refine ContinuousOn.integrableOn_Icc (continuousOn_const.mul ?_)
    have hXcont : ContinuousOn
        (fun u ↦ ∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) ^ (2 : ℕ) * ω i u) (Set.Icc 0 s) :=
      continuousOn_finset_sum_pnat _ _ fun i _ ↦ continuousOn_const.mul (hω.continuousOn i hs)
    refine hXcont.mul (ContinuousOn.log (continuousOn_const.add (hXcont.div_const _)) fun u hu ↦ ?_)
    have hX0 : 0 ≤ ∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) ^ (2 : ℕ) * ω i u :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (hω.nonneg i u hu.1)
    exact ne_of_gt (by linarith [Real.exp_pos 1, div_nonneg hX0 (le_of_lt hM1_pos)])
  have hmono := intervalIntegral.integral_mono_on hs
    (intervalIntegrable_weighted_truncation hΛ hω (psiSq N) N le_rfl hs) hint_rhs hpointwise
  rw [intervalIntegral.integral_const_mul] at hmono
  linarith [hlhs_eq, hwid, hinit_le, hmono]

private lemma log_gronwall_bound {T M X₀ K : ℝ} (hT : 0 ≤ T) (hM : 0 < M) (hX₀ : 0 ≤ X₀)
    (hK : 0 ≤ K) {X : ℝ → ℝ} (hX_cont : ContinuousOn X (Set.Icc 0 T))
    (hX_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) T, 0 ≤ X s)
    (hX_ineq : ∀ s ∈ Set.Icc (0 : ℝ) T,
      X s ≤ X₀ + K * ∫ u in (0 : ℝ)..s, X u * Real.log (Real.exp 1 + X u / M)) :
    ∀ s ∈ Set.Icc (0 : ℝ) T,
      X s ≤ M * Real.exp (Real.log (Real.exp 1 + X₀ / M) * Real.exp (K * T)) := by
  let g : ℝ → ℝ := fun u ↦ X u * Real.log (Real.exp 1 + X u / M)
  have hg_cont : ContinuousOn g (Set.Icc 0 T) := by
    refine hX_cont.mul (ContinuousOn.log (continuousOn_const.add (hX_cont.div_const M))
      fun u hu ↦ ?_)
    exact ne_of_gt (by linarith [Real.exp_pos 1, div_nonneg (hX_nonneg u hu) (le_of_lt hM)])
  let gExt : ℝ → ℝ := fun u ↦ g (max 0 (min T u))
  have hgExt_cont : Continuous gExt :=
    hg_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) fun u ↦
      ⟨le_max_left 0 _, max_le hT (min_le_left T u)⟩
  have hgExt_eq : ∀ u ∈ Set.Icc (0 : ℝ) T, gExt u = g u := fun u hu ↦ by
    dsimp [gExt]; rw [min_eq_right hu.2, max_eq_right hu.1]
  let Φ : ℝ → ℝ := fun s ↦ X₀ + K * ∫ u in (0 : ℝ)..s, gExt u
  have hΦ_ge_X : ∀ s ∈ Set.Icc (0 : ℝ) T, X s ≤ Φ s := by
    intro s hs
    have hint_eq : ∫ u in (0 : ℝ)..s, g u = ∫ u in (0 : ℝ)..s, gExt u :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [Set.uIcc_of_le hs.1] at hu; exact (hgExt_eq u ⟨hu.1, le_trans hu.2 hs.2⟩).symm
    dsimp [Φ]; rw [← hint_eq]; exact hX_ineq s hs
  have hΦ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) T, HasDerivAt Φ (K * g s) s := by
    intro s hs
    have hftc := intervalIntegral.integral_hasDerivAt_right (hgExt_cont.intervalIntegrable 0 s)
      hgExt_cont.stronglyMeasurable.stronglyMeasurableAtFilter hgExt_cont.continuousAt
    rw [hgExt_eq s hs] at hftc
    exact (hftc.const_mul K).const_add X₀
  let W : ℝ → ℝ := fun s ↦ Real.log (Real.log (Real.exp 1 + Φ s / M))
  have hΦ_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) T, 0 ≤ Φ s := fun s hs ↦
    le_trans (hX_nonneg s hs) (hΦ_ge_X s hs)
  have hW_deriv : ∀ s ∈ Set.Icc (0 : ℝ) T, HasDerivAt W
      ((K * g s) / ((M * Real.exp 1 + Φ s) * Real.log (Real.exp 1 + Φ s / M))) s := by
    intro s hs
    have hexpos : 0 < Real.exp 1 + Φ s / M := by
      linarith [Real.exp_pos 1, div_nonneg (hΦ_nonneg s hs) (le_of_lt hM)]
    have hLpos : 0 < Real.log (Real.exp 1 + Φ s / M) := by
      linarith [one_le_log_exp_add (div_nonneg (hΦ_nonneg s hs) (le_of_lt hM))]
    have hd1 : HasDerivAt (fun u : ℝ ↦ Real.exp 1 + Φ u / M) ((K * g s) / M) s := by
      simpa using ((hΦ_deriv s hs).div_const M).const_add (Real.exp 1)
    convert ((hd1.log (ne_of_gt hexpos)).log (ne_of_gt hLpos)) using 1
    have hMne : M ≠ 0 := ne_of_gt hM
    have hexne : Real.exp 1 + Φ s / M ≠ 0 := ne_of_gt hexpos
    have hLne : Real.log (Real.exp 1 + Φ s / M) ≠ 0 := ne_of_gt hLpos
    have hden : M * (Real.exp 1 + Φ s / M) = M * Real.exp 1 + Φ s := by field_simp
    field_simp
  have hW_slope : ∀ s ∈ interior (Set.Icc (0 : ℝ) T), deriv W s ≤ K := by
    intro s hs
    have hs' : s ∈ Set.Icc (0 : ℝ) T := interior_subset hs
    rw [(hW_deriv s hs').deriv]
    have hX0 := hX_nonneg s hs'
    have hΦ0 := hΦ_nonneg s hs'
    have hXleΦ := hΦ_ge_X s hs'
    have hLX_le : Real.log (Real.exp 1 + X s / M) ≤ Real.log (Real.exp 1 + Φ s / M) :=
      Real.log_le_log (by linarith [Real.exp_pos 1, div_nonneg hX0 (le_of_lt hM)])
        (by linarith [div_le_div_of_nonneg_right hXleΦ (le_of_lt hM)])
    have hLΦ_ge1 : 1 ≤ Real.log (Real.exp 1 + Φ s / M) :=
      one_le_log_exp_add (div_nonneg hΦ0 (le_of_lt hM))
    have hg_le : g s ≤ Φ s * Real.log (Real.exp 1 + Φ s / M) :=
      mul_le_mul hXleΦ hLX_le
        (by linarith [one_le_log_exp_add (div_nonneg hX0 (le_of_lt hM))]) hΦ0
    have hden_pos : 0 < (M * Real.exp 1 + Φ s) * Real.log (Real.exp 1 + Φ s / M) :=
      mul_pos (by linarith [mul_pos hM (Real.exp_pos 1)]) (by linarith)
    rw [div_le_iff₀ hden_pos]
    have h1 := mul_le_mul_of_nonneg_left hg_le hK
    have h2 : K * (Φ s * Real.log (Real.exp 1 + Φ s / M)) ≤
        K * ((M * Real.exp 1 + Φ s) * Real.log (Real.exp 1 + Φ s / M)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by linarith [mul_pos hM (Real.exp_pos 1)]) (by linarith)) hK
    linarith
  have hmvt := (convex_Icc (0 : ℝ) T).image_sub_le_mul_sub_of_deriv_le
    (fun s hs ↦ (hW_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hW_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    hW_slope
  intro s hs
  have hWs := hmvt 0 ⟨le_rfl, hT⟩ s hs hs.1
  have hW0 : W 0 = Real.log (Real.log (Real.exp 1 + X₀ / M)) := by dsimp [W, Φ]; simp
  rw [sub_zero, hW0] at hWs
  have hL0_pos : 0 < Real.log (Real.exp 1 + X₀ / M) := by
    linarith [one_le_log_exp_add (div_nonneg hX₀ (le_of_lt hM))]
  have hLs_pos : 0 < Real.log (Real.exp 1 + Φ s / M) := by
    linarith [one_le_log_exp_add (div_nonneg (hΦ_nonneg s hs) (le_of_lt hM))]
  have hexp1 : Real.log (Real.exp 1 + Φ s / M) ≤
      Real.log (Real.exp 1 + X₀ / M) * Real.exp (K * T) := by
    have h1 := Real.exp_le_exp.mpr
      (by linarith : W s ≤ Real.log (Real.log (Real.exp 1 + X₀ / M)) + K * s)
    dsimp [W] at h1
    rw [Real.exp_log hLs_pos, Real.exp_add, Real.exp_log hL0_pos] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hK)) (le_of_lt hL0_pos))
  have hexp2 : Real.exp 1 + Φ s / M ≤
      Real.exp (Real.log (Real.exp 1 + X₀ / M) * Real.exp (K * T)) := by
    have hex_eq : Real.exp (Real.log (Real.exp 1 + Φ s / M)) = Real.exp 1 + Φ s / M :=
      Real.exp_log (by linarith [Real.exp_pos 1, div_nonneg (hΦ_nonneg s hs) (le_of_lt hM)])
    linarith [Real.exp_le_exp.mpr hexp1]
  have hΦ_bound : Φ s ≤ M * Real.exp (Real.log (Real.exp 1 + X₀ / M) * Real.exp (K * T)) := by
    have hdiv : Φ s / M ≤ Real.exp (Real.log (Real.exp 1 + X₀ / M) * Real.exp (K * T)) := by
      linarith [Real.exp_pos 1]
    rwa [div_le_iff₀ hM, mul_comm] at hdiv
  exact le_trans (hΦ_ge_X s hs) hΦ_bound

private lemma log_exp_add_le_one_add (j : ℕ+) :
    Real.log (Real.exp 1 + ((j : ℕ) : ℝ)) ≤ 1 + ((j : ℕ) : ℝ) := by
  have hj : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
  have hexp1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have h1 : 1 + ((j : ℕ) : ℝ) ≤ Real.exp ((j : ℕ) : ℝ) := by
    linarith [Real.add_one_le_exp (((j : ℕ) : ℝ))]
  have hprod : Real.exp 1 + ((j : ℕ) : ℝ) ≤ Real.exp (1 + ((j : ℕ) : ℝ)) := by
    rw [Real.exp_add]; nlinarith
  calc Real.log (Real.exp 1 + ((j : ℕ) : ℝ))
      ≤ Real.log (Real.exp (1 + ((j : ℕ) : ℝ))) :=
        Real.log_le_log (by linarith [Real.exp_pos 1]) hprod
    _ = 1 + ((j : ℕ) : ℝ) := Real.log_exp _

private noncomputable def tailMassDom (K₀ : ℝ) (ω : ℕ+ → ℝ → ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  let N := Nat.succPNat n
  K₀ * ((((N : ℕ) : ℝ) ^ (2 : ℕ) * ω N s) +
    ∑' j : ℕ+, if N ≤ j then ((j : ℕ) : ℝ) * ω j s else 0)

private lemma massDecayRhs_le_tailMassDom {C₁ M T CT : ℝ} (hC₁ : 0 < C₁)
    {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ)
    (hΛ_upper : ∀ i j : ℕ+,
      Λ i j ≤ C₁ * (((i : ℕ) : ℝ) + (j : ℕ)) *
        Real.log (Real.exp 1 + ((min i j : ℕ+) : ℕ)))
    (hω : IsSolution Λ ωIn ω) (hM1 : FiniteMass ωIn) (hM1_eq : M = totalMass ωIn)
    (hX_unif : ∀ (N : ℕ+) (s : ℝ), 0 ≤ s → s ≤ T →
      ∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) ^ (2 : ℕ) * ω i s ≤ CT)
    {t : ℝ} (ht_le : t ≤ T) (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) t) :
    massDecayRhs Λ ω (Nat.succPNat n) s ≤ tailMassDom (2 * C₁ * (M + CT)) ω n s := by
  let N := Nat.succPNat n
  have hsT : s ≤ T := le_trans hs.2 ht_le
  obtain ⟨hMs_sum, hMs_le⟩ := totalMass_le_initial hΛ hω hM1 hs.1
  rw [← hM1_eq] at hMs_le
  have hpart1 : ∀ K : ℕ+, ∑ j ∈ Finset.Icc (1 : ℕ+) K, ((j : ℕ) : ℝ) * ω j s ≤ M := fun K ↦
    le_trans (hMs_sum.sum_le_tsum (Finset.Icc (1 : ℕ+) K) fun j _ ↦
      mul_nonneg (Nat.cast_nonneg _) (hω.nonneg j s hs.1)) hMs_le
  have hterm1 : ((N : ℕ) : ℝ) * mergeLossSum Λ (fun k ↦ ω k s) N ≤
      (2 * C₁ * (M + CT)) * (((N : ℕ) : ℝ) ^ (2 : ℕ) * ω N s) := by
    rw [mergeLossSum_apply]
    have hsum_le : ∑ j ∈ Finset.Icc (1 : ℕ+) N, ((j : ℕ) : ℝ) * Λ N j * ω j s ≤
        2 * C₁ * ((N : ℕ) : ℝ) * (M + CT) := by
      calc ∑ j ∈ Finset.Icc (1 : ℕ+) N, ((j : ℕ) : ℝ) * Λ N j * ω j s
          ≤ ∑ j ∈ Finset.Icc (1 : ℕ+) N, 2 * C₁ * ((N : ℕ) : ℝ) *
              (((j : ℕ) : ℝ) * ω j s + ((j : ℕ) : ℝ) ^ (2 : ℕ) * ω j s) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjN : j ≤ N := (Finset.mem_Icc.mp hj).2
            have hΛNj := hΛ_upper N j; rw [min_eq_right hjN] at hΛNj
            have hj_le_N : ((j : ℕ) : ℝ) ≤ ((N : ℕ) : ℝ) := by exact_mod_cast hjN
            have hΛ_b : Λ N j ≤ 2 * C₁ * ((N : ℕ) : ℝ) * (1 + ((j : ℕ) : ℝ)) :=
              le_trans hΛNj (mul_le_mul (by nlinarith) (log_exp_add_le_one_add j)
                (le_of_lt (log_exp_add_pnat_pos j)) (by positivity))
            have hmul := mul_le_mul_of_nonneg_right hΛ_b
              (mul_nonneg (Nat.cast_nonneg ((j : ℕ))) (hω.nonneg j s hs.1))
            linarith [show ((j : ℕ) : ℝ) * Λ N j * ω j s =
              Λ N j * (((j : ℕ) : ℝ) * ω j s) by ring,
              show (2 * C₁ * ((N : ℕ) : ℝ) * (1 + ((j : ℕ) : ℝ))) * (((j : ℕ) : ℝ) * ω j s) =
                2 * C₁ * ((N : ℕ) : ℝ) *
                  (((j : ℕ) : ℝ) * ω j s + ((j : ℕ) : ℝ) ^ (2 : ℕ) * ω j s) by ring]
        _ = 2 * C₁ * ((N : ℕ) : ℝ) *
              ((∑ j ∈ Finset.Icc (1 : ℕ+) N, ((j : ℕ) : ℝ) * ω j s) +
               (∑ j ∈ Finset.Icc (1 : ℕ+) N, ((j : ℕ) : ℝ) ^ (2 : ℕ) * ω j s)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ 2 * C₁ * ((N : ℕ) : ℝ) * (M + CT) :=
            mul_le_mul_of_nonneg_left (add_le_add (hpart1 N) (hX_unif N s hs.1 hsT))
              (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hsum_le
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) (N : ℕ)) (hω.nonneg N s hs.1))
    linarith [show ((N : ℕ) : ℝ) *
        (ω N s * ∑ j ∈ Finset.Icc (1 : ℕ+) N, ((j : ℕ) : ℝ) * Λ N j * ω j s) =
      (((N : ℕ) : ℝ) * ω N s) * ∑ j ∈ Finset.Icc (1 : ℕ+) N, ((j : ℕ) : ℝ) * Λ N j * ω j s by ring,
      show (((N : ℕ) : ℝ) * ω N s) * (2 * C₁ * ((N : ℕ) : ℝ) * (M + CT)) =
        (2 * C₁ * (M + CT)) * (((N : ℕ) : ℝ) ^ (2 : ℕ) * ω N s) by ring]
  have hterm2 : ∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) *
        (∑' j : ℕ+, if N ≤ j then Λ i j * ω i s * ω j s else 0) ≤
      (2 * C₁ * (M + CT)) * ∑' j : ℕ+, if N ≤ j then ((j : ℕ) : ℝ) * ω j s else 0 := by
    have hinner : ∀ i ∈ Finset.Icc (1 : ℕ+) N,
        ((i : ℕ) : ℝ) * (∑' j : ℕ+, if N ≤ j then Λ i j * ω i s * ω j s else 0) ≤
          (2 * C₁ * (((i : ℕ) : ℝ) * ω i s + ((i : ℕ) : ℝ) ^ (2 : ℕ) * ω i s)) *
            ∑' j : ℕ+, if N ≤ j then ((j : ℕ) : ℝ) * ω j s else 0 := by
      intro i hi
      have hiN : i ≤ N := (Finset.mem_Icc.mp hi).2
      rw [← tsum_mul_left, ← tsum_mul_left]
      have hs_lhs : Summable (fun j : ℕ+ ↦
          ((i : ℕ) : ℝ) * if N ≤ j then Λ i j * ω i s * ω j s else 0) :=
        (Summable.of_nonneg_of_le (fun j ↦ by
          split_ifs
          · exact mul_nonneg (mul_nonneg (hΛ.nonneg i j) (hω.nonneg i s hs.1)) (hω.nonneg j s hs.1)
          · exact le_rfl) (fun j ↦ by
          by_cases hNj : N ≤ j
          · simp [hNj, le_trans hiN hNj]
          · simp only [hNj, ↓reduceIte]; split_ifs
            · exact mul_nonneg (mul_nonneg (hΛ.nonneg i j) (hω.nonneg i s hs.1))
                (hω.nonneg j s hs.1)
            · exact le_rfl) (hω.summable_fragLoss i hs.1)).mul_left _
      have hs_rhs : Summable (fun j : ℕ+ ↦
          (2 * C₁ * (((i : ℕ) : ℝ) * ω i s + ((i : ℕ) : ℝ) ^ (2 : ℕ) * ω i s)) *
            if N ≤ j then ((j : ℕ) : ℝ) * ω j s else 0) :=
        ((hMs_sum.indicator {j : ℕ+ | N ≤ j}).congr fun j ↦ by
          simp [Set.indicator_apply]).mul_left _
      refine hs_lhs.tsum_le_tsum (fun j ↦ ?_) hs_rhs
      by_cases hNj : N ≤ j
      · simp only [hNj, ↓reduceIte]
        have hij : i ≤ j := le_trans hiN hNj
        have hΛij := hΛ_upper i j; rw [min_eq_left hij] at hΛij
        have hi_le_j : ((i : ℕ) : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hij
        have hΛ_b : Λ i j ≤ 2 * C₁ * ((j : ℕ) : ℝ) * (1 + ((i : ℕ) : ℝ)) :=
          le_trans hΛij (mul_le_mul (by nlinarith) (log_exp_add_le_one_add i)
            (le_of_lt (log_exp_add_pnat_pos i)) (by positivity))
        have hmul := mul_le_mul_of_nonneg_right hΛ_b
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) (i : ℕ)) (hω.nonneg i s hs.1))
            (hω.nonneg j s hs.1))
        linarith [show ((i : ℕ) : ℝ) * (Λ i j * ω i s * ω j s) =
          Λ i j * (((i : ℕ) : ℝ) * ω i s * ω j s) by ring,
          show (2 * C₁ * ((j : ℕ) : ℝ) * (1 + ((i : ℕ) : ℝ))) *
              (((i : ℕ) : ℝ) * ω i s * ω j s) =
            (2 * C₁ * (((i : ℕ) : ℝ) * ω i s + ((i : ℕ) : ℝ) ^ (2 : ℕ) * ω i s)) *
              (((j : ℕ) : ℝ) * ω j s) by ring]
      · simp [hNj]
    have htail_nonneg : 0 ≤ ∑' j : ℕ+, if N ≤ j then ((j : ℕ) : ℝ) * ω j s else 0 := by
      refine tsum_nonneg fun j ↦ ?_; split_ifs
      · exact mul_nonneg (Nat.cast_nonneg _) (hω.nonneg j s hs.1)
      · exact le_rfl
    calc ∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) *
          (∑' j : ℕ+, if N ≤ j then Λ i j * ω i s * ω j s else 0)
        ≤ ∑ i ∈ Finset.Icc (1 : ℕ+) N,
            (2 * C₁ * (((i : ℕ) : ℝ) * ω i s + ((i : ℕ) : ℝ) ^ (2 : ℕ) * ω i s)) *
              ∑' j : ℕ+, if N ≤ j then ((j : ℕ) : ℝ) * ω j s else 0 := Finset.sum_le_sum hinner
      _ = (2 * C₁ * ((∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) * ω i s) +
            (∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) ^ (2 : ℕ) * ω i s))) *
            ∑' j : ℕ+, if N ≤ j then ((j : ℕ) : ℝ) * ω j s else 0 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ (2 * C₁ * (M + CT)) * ∑' j : ℕ+, if N ≤ j then ((j : ℕ) : ℝ) * ω j s else 0 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (add_le_add (hpart1 N) (hX_unif N s hs.1 hsT))
              (by positivity)) htail_nonneg
  dsimp [massDecayRhs, tailMassDom, N] at hterm1 hterm2 ⊢
  linarith

private lemma tsum_Ici_pnat_eq_totalMass_sub {ω : ℕ+ → ℝ} (hω : FiniteMass ω) (N : ℕ+) :
    (∑' j : ℕ+, if N ≤ j then ((j : ℕ) : ℝ) * ω j else 0) =
      totalMass ω - ∑ j ∈ Finset.Ico (1 : ℕ+) N, ((j : ℕ) : ℝ) * ω j := by
  rw [totalMass_apply, ← hω.sum_add_tsum_compl (s := Finset.Ico (1 : ℕ+) N)]
  have hcompl : (∑' j : ↥(Finset.Ico (1 : ℕ+) N : Set ℕ+)ᶜ, ((j : ℕ+) : ℕ) * ω j) =
      ∑' j : ℕ+, if N ≤ j then ((j : ℕ) : ℝ) * ω j else 0 := by
    rw [tsum_subtype (Finset.Ico (1 : ℕ+) N : Set ℕ+)ᶜ (fun j ↦ ((j : ℕ) : ℝ) * ω j)]
    refine tsum_congr fun j ↦ ?_
    by_cases hj : j ∈ Finset.Ico (1 : ℕ+) N
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hj)]
      simp [not_le.mpr (Finset.mem_Ico.mp hj).2]
    · rw [Set.indicator_of_mem hj]
      rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hj
      rcases hj with h1 | hNj
      · exfalso; exact not_lt.mpr one_le h1
      · simp [hNj]
  rw [hcompl]; ring

private lemma tailMassDom_tendsto_zero {K₀ M T CT : ℝ} (hK₀ : 0 ≤ K₀)
    {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) (hω : IsSolution Λ ωIn ω) (hM1 : FiniteMass ωIn)
    (hM1_eq : M = totalMass ωIn)
    (hX_unif : ∀ (N : ℕ+) (s : ℝ), 0 ≤ s → s ≤ T →
      ∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) ^ (2 : ℕ) * ω i s ≤ CT)
    {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    (∀ n : ℕ, IntervalIntegrable (tailMassDom K₀ ω n) volume 0 t) ∧
      Tendsto (fun n : ℕ ↦ ∫ s in (0 : ℝ)..t, tailMassDom K₀ ω n s) atTop (𝓝 0) := by
  have hM2_unif : ∀ (s : ℝ), 0 ≤ s → s ≤ T →
      FiniteSecondMoment (fun i ↦ ω i s) ∧
        ∑' i : ℕ+, ((i : ℕ) : ℝ) ^ (2 : ℕ) * ω i s ≤ CT := fun s hs0 hsT ↦
    summable_and_tsum_le_of_sum_Icc_le
      (fun i : ℕ+ ↦ mul_nonneg (sq_nonneg _) (hω.nonneg i s hs0)) (fun N ↦ hX_unif N s hs0 hsT)
  have hsucc_atTop : Tendsto Nat.succPNat atTop atTop :=
    tendsto_atTop_atTop.mpr fun b : ℕ+ ↦ ⟨(b : ℕ), fun n hn ↦ by change (b : ℕ) ≤ n + 1; omega⟩
  have hG_meas : ∀ n : ℕ, AEStronglyMeasurable (tailMassDom K₀ ω n)
      (volume.restrict (Set.Ioc 0 t)) := by
    intro n
    let N := Nat.succPNat n
    have htot_meas : AEStronglyMeasurable (fun s ↦ totalMass (fun j ↦ ω j s))
        (volume.restrict (Set.Ioc 0 t)) := by
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun m : ℕ ↦ fun s : ℝ ↦
          ∑ j ∈ Finset.Icc (1 : ℕ+) (Nat.succPNat m), ((j : ℕ) : ℝ) * ω j s)
        (fun m ↦ ContinuousOn.aestronglyMeasurable
          ((continuousOn_finset_sum_pnat _ _ fun j _ ↦
            continuousOn_const.mul (hω.continuousOn j ht)).mono Set.Ioc_subset_Icc_self)
          measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact (tendsto_sum_Icc_pnat
        (totalMass_le_initial hΛ hω hM1 (le_of_lt hs.1)).1).comp hsucc_atTop
    have htail_meas : AEStronglyMeasurable
        (fun s ↦ ∑' j : ℕ+, if N ≤ j then ((j : ℕ) : ℝ) * ω j s else 0)
        (volume.restrict (Set.Ioc 0 t)) :=
      (htot_meas.sub (ContinuousOn.aestronglyMeasurable
        ((continuousOn_finset_sum_pnat _ _ fun j _ ↦
          continuousOn_const.mul (hω.continuousOn j ht)).mono Set.Ioc_subset_Icc_self)
        measurableSet_Ioc)).congr
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
          (tsum_Ici_pnat_eq_totalMass_sub
            (totalMass_le_initial hΛ hω hM1 (le_of_lt hs.1)).1 N).symm)
    have hfirst_meas : AEStronglyMeasurable
        (fun s ↦ ((N : ℕ) : ℝ) ^ (2 : ℕ) * ω N s) (volume.restrict (Set.Ioc 0 t)) :=
      ContinuousOn.aestronglyMeasurable
        ((continuousOn_const.mul (hω.continuousOn N ht)).mono Set.Ioc_subset_Icc_self)
        measurableSet_Ioc
    exact (hfirst_meas.add htail_meas).const_mul K₀
  have hG_dom : ∀ n : ℕ, ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 t)),
      ‖tailMassDom K₀ ω n s‖ ≤ K₀ * (CT + M) := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs0 : 0 ≤ s := le_of_lt hs.1
    let N := Nat.succPNat n
    obtain ⟨hMs_sum, hMs_le⟩ := totalMass_le_initial hΛ hω hM1 hs0
    rw [← hM1_eq] at hMs_le
    obtain ⟨hM2s_sum, hM2s_le⟩ := hM2_unif s hs0 (le_trans hs.2 htT)
    have hterm1_le : ((N : ℕ) : ℝ) ^ (2 : ℕ) * ω N s ≤ CT :=
      le_trans (hM2s_sum.le_tsum N fun j _ ↦ mul_nonneg (sq_nonneg _) (hω.nonneg j s hs0)) hM2s_le
    have hterm2_le : (∑' j : ℕ+, if N ≤ j then ((j : ℕ) : ℝ) * ω j s else 0) ≤ M := by
      calc (∑' j : ℕ+, if N ≤ j then ((j : ℕ) : ℝ) * ω j s else 0)
          ≤ totalMass (fun j ↦ ω j s) := by
            rw [totalMass_apply]
            refine ((hMs_sum.indicator {j : ℕ+ | N ≤ j}).congr fun j ↦ by
              simp [Set.indicator_apply]).tsum_le_tsum (fun j ↦ ?_) hMs_sum
            by_cases hNj : N ≤ j <;>
              simp [hNj, mul_nonneg (Nat.cast_nonneg (α := ℝ) (j : ℕ)) (hω.nonneg j s hs0)]
        _ ≤ M := hMs_le
    have hGn_nonneg : 0 ≤ tailMassDom K₀ ω n s := by
      dsimp [tailMassDom]
      refine mul_nonneg hK₀ (add_nonneg (mul_nonneg (sq_nonneg _) (hω.nonneg N s hs0)) ?_)
      refine tsum_nonneg fun j ↦ ?_; split_ifs
      · exact mul_nonneg (Nat.cast_nonneg _) (hω.nonneg j s hs0)
      · exact le_rfl
    rw [Real.norm_of_nonneg hGn_nonneg]
    dsimp [tailMassDom, N] at hterm1_le hterm2_le ⊢
    nlinarith
  have hG_tendsto : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 t)),
      Tendsto (fun n : ℕ ↦ tailMassDom K₀ ω n s) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs0 : 0 ≤ s := le_of_lt hs.1
    have hMs_sum := (totalMass_le_initial hΛ hω hM1 hs0).1
    have hM2s_sum := (hM2_unif s hs0 (le_trans hs.2 htT)).1
    have hlim1 : Tendsto (fun n : ℕ ↦
        ((Nat.succPNat n : ℕ) : ℝ) ^ (2 : ℕ) * ω (Nat.succPNat n) s) atTop (𝓝 0) :=
      (hM2s_sum.comp_injective fun a b h ↦ Nat.succPNat_inj.mp h).tendsto_atTop_zero
    have hlim2 : Tendsto (fun n : ℕ ↦
        ∑' j : ℕ+, if Nat.succPNat n ≤ j then ((j : ℕ) : ℝ) * ω j s else 0) atTop (𝓝 0) := by
      simp_rw [tsum_Ici_pnat_eq_totalMass_sub hMs_sum]
      have hsub_tendsto : Tendsto (fun n : ℕ ↦
          ∑ j ∈ Finset.Ico (1 : ℕ+) (Nat.succPNat n), ((j : ℕ) : ℝ) * ω j s)
          atTop (𝓝 (totalMass (fun j ↦ ω j s))) := by
        have hlim_Icc := (tendsto_sum_Icc_pnat hMs_sum).comp hsucc_atTop
        rw [tendsto_atTop'] at hlim_Icc ⊢
        intro U hU
        obtain ⟨N₀, hN₀⟩ := hlim_Icc U hU
        refine ⟨N₀ + 1, fun n hn ↦ ?_⟩
        let m : ℕ+ := ⟨n, by omega⟩
        have hIco_eq : Finset.Ico (1 : ℕ+) (Nat.succPNat n) = Finset.Icc (1 : ℕ+) m := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by change (x : ℕ) ≤ n; have : (x : ℕ) < n + 1 := h2; omega⟩,
            fun ⟨h1, h2⟩ ↦ ⟨h1, by change (x : ℕ) < n + 1; have : (x : ℕ) ≤ n := h2; omega⟩⟩
        rw [hIco_eq]
        have hres := hN₀ m.natPred (by change N₀ ≤ n - 1; omega)
        dsimp only [Function.comp_apply] at hres
        rwa [PNat.succPNat_natPred m] at hres
      have hsub : Tendsto (fun n : ℕ ↦
          totalMass (fun j ↦ ω j s) -
            ∑ j ∈ Finset.Ico (1 : ℕ+) (Nat.succPNat n), ((j : ℕ) : ℝ) * ω j s)
          atTop (𝓝 (totalMass (fun j ↦ ω j s) - totalMass (fun j ↦ ω j s))) :=
        tendsto_const_nhds.sub hsub_tendsto
      simpa [totalMass_apply] using hsub
    simpa [tailMassDom] using (hlim1.add hlim2).const_mul K₀
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ K₀ * (CT + M)) (Set.Ioc 0 t) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hdct := MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun _ : ℝ ↦ K₀ * (CT + M)) hG_meas hconst_int hG_dom hG_tendsto
  simp only [integral_zero] at hdct
  refine ⟨fun n ↦ ?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    exact hconst_int.mono' (hG_meas n) (hG_dom n)
  · simp_rw [intervalIntegral.integral_of_le ht]
    exact hdct

/-- **Proposition 4.2 (Critical logarithmic mass conservation)**: if
$\Lambda_{i,j} \le C_1 (i + j) \log(e + i \wedge j)$ with $C_1 > 0$ and
$M_1^{\mathrm{in}} + M_2^{\mathrm{in}} < \infty$, then every solution satisfies
$M_1(t) = M_1^{\mathrm{in}}$ for all $t \ge 0$. -/
theorem critical_log_mass_conservation {C₁ : ℝ} (hC₁ : 0 < C₁)
    {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ)
    (hΛ_upper : ∀ i j : ℕ+,
      Λ i j ≤ C₁ * (((i : ℕ) : ℝ) + (j : ℕ)) *
        Real.log (Real.exp 1 + ((min i j : ℕ+) : ℕ)))
    (hω : IsSolution Λ ωIn ω)
    (hM1 : FiniteMass ωIn)
    (hM2 : FiniteSecondMoment ωIn) :
    ∀ t : ℝ, 0 ≤ t → FiniteMass (fun i ↦ ω i t) ∧ totalMass (fun i ↦ ω i t) = totalMass ωIn := by
  intro t ht
  obtain ⟨hMt_sum, hMt_le⟩ := totalMass_le_initial hΛ hω hM1 ht
  refine ⟨hMt_sum, ?_⟩
  have hM1_nonneg : 0 ≤ totalMass ωIn :=
    tsum_nonneg fun i ↦ mul_nonneg (Nat.cast_nonneg _) (hω.initial_nonneg i)
  have hMt_nonneg : 0 ≤ totalMass (fun i ↦ ω i t) :=
    tsum_nonneg fun i ↦ mul_nonneg (Nat.cast_nonneg _) (hω.nonneg i t ht)
  rcases eq_or_lt_of_le hM1_nonneg with hM1_zero | hM1_pos
  · linarith
  · let M : ℝ := totalMass ωIn
    let M2In : ℝ := ∑' i : ℕ+, ((i : ℕ) : ℝ) ^ (2 : ℕ) * ωIn i
    have hM2In_nonneg : 0 ≤ M2In :=
      tsum_nonneg fun i ↦ mul_nonneg (sq_nonneg _) (hω.initial_nonneg i)
    let T : ℝ := t + 1
    have hT : 0 ≤ T := by dsimp [T]; linarith
    have htT : t ≤ T := by dsimp [T]; linarith
    let CT : ℝ := M * Real.exp (Real.log (Real.exp 1 + M2In / M) * Real.exp (4 * C₁ * M * T))
    have hX_unif : ∀ (N : ℕ+) (s : ℝ), 0 ≤ s → s ≤ T →
        ∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) ^ (2 : ℕ) * ω i s ≤ CT :=
      fun N s hs0 hsT ↦ log_gronwall_bound (K := 4 * C₁ * M) hT hM1_pos hM2In_nonneg (by positivity)
        (continuousOn_finset_sum_pnat _ _ fun i _ ↦ continuousOn_const.mul (hω.continuousOn i hT))
        (fun u hu ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (hω.nonneg i u hu.1))
        (fun u hu ↦ partial_second_moment_integral_ineq hC₁ hΛ hΛ_upper hω hM1 hM1_pos hM2 N hu.1)
        s ⟨hs0, hsT⟩
    obtain ⟨hdom_int, hdom_tendsto⟩ := tailMassDom_tendsto_zero
      (by positivity : 0 ≤ 2 * C₁ * (M + CT)) hΛ hω hM1 rfl hX_unif ht htT
    have hR_int_tendsto :
        Tendsto (fun n : ℕ ↦ ∫ s in (0 : ℝ)..t, massDecayRhs Λ ω (Nat.succPNat n) s)
          atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdom_tendsto
        (fun n ↦ ?_) (fun n ↦ ?_)
      · rw [intervalIntegral.integral_of_le ht]
        exact setIntegral_nonneg measurableSet_Ioc fun s hs ↦
          massDecayRhs_nonneg hΛ hω (Nat.succPNat n) (le_of_lt hs.1)
      · exact intervalIntegral.integral_mono_on ht
          (intervalIntegrable_massDecayRhs hΛ hω (Nat.succPNat n) le_rfl ht) (hdom_int n)
          fun s hs ↦ massDecayRhs_le_tailMassDom hC₁ hΛ hΛ_upper hω hM1 rfl hX_unif htT n hs
    have hsucc_atTop : Tendsto Nat.succPNat atTop atTop :=
      tendsto_atTop_atTop.mpr fun b : ℕ+ ↦ ⟨(b : ℕ), fun n hn ↦ by change (b : ℕ) ≤ n + 1; omega⟩
    have hdiff_lim : Tendsto (fun n : ℕ ↦ ∫ s in (0 : ℝ)..t, massDecayRhs Λ ω (Nat.succPNat n) s)
        atTop (𝓝 (totalMass ωIn - totalMass (fun i ↦ ω i t))) :=
      (((tendsto_sum_Icc_pnat hM1).comp hsucc_atTop).sub
        ((tendsto_sum_Icc_pnat hMt_sum).comp hsucc_atTop)).congr fun n ↦ by
        have hsub := partial_mass_sub_initial_eq hΛ hω (Nat.succPNat n) ht
        dsimp only [Function.comp_apply]; linarith
    have hzero : totalMass ωIn - totalMass (fun i ↦ ω i t) = 0 :=
      tendsto_nhds_unique hdiff_lim hR_int_tendsto
    linarith

end Papers.arxiv_2607_26167
