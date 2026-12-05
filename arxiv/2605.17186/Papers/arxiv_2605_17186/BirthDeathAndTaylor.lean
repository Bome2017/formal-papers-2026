module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua C Chang, "Operator splitting for
   exploiting linear-rate closure in solving infinite ODE hierarchies", arXiv:2605.17186v2,
   https://arxiv.org/abs/2605.17186v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_17186/README.md.
-/

public import PaperLib.Analysis.ODE.Riccati
public import PaperLib.Probability.BranchingProcess.Extinction
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.Taylor
public import Papers.arxiv_2605_17186.Models

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Binary Birth–Death Riccati Closure, Geometric Tail, and Parker–Sochacki Taylor Integration

Formalization of the binary birth–death specialization (Section 2.1, Corollary 2.3,
`eq:bd_riccati`, `eq:bd_geometric_tail`) from Joshua C. Chang, *"Operator splitting for exploiting
linear-rate closure in solving infinite ODE hierarchies"* (`arXiv:2605.17186v2`), together with
companion supplemental results on the algebraic upward recurrence and Parker–Sochacki Taylor
integration.

## Main declarations

- **Binary BD & Riccati bridge**: `coeffRhsPhi_bdPolyA`, `truncatedClosureField_bdPolyA_fst`,
  `truncatedClosureField_bdPolyA_snd`, `bdTrivialMultiplier_eq_init`,
  `hasDerivAt_binaryGWRiccatiPGF_bd`, `isRiccatiSolOn_binaryGWRiccatiPGF_bd`,
  `binaryGWExtinctionProb_eq_div_of_ne`, `tendsto_binaryGWExtinctionProb_critical`.
- **Geometric tail & Riccati ODE**: `bdRho`, `bdP1`, `bdGeomProb`,
  `summable_and_tsum_bdGeomProb_eq_one`, `hasDerivAt_bdGeomProb`.
- **Algebraic upward recurrence**: `bdUpwardRhs`, `bdGeomProb_succ_eq_bdUpwardRhs`,
  `erratum_L1042_counterexamples`, `not_forall_deriv_bdGeomProb_eq_bdUpwardRhs`.
- **Parker–Sochacki Taylor recursion & error bound**: `contDiffOn_of_bdRiccatiODE`,
  `iteratedDeriv_eq_bdTaylorCoeff`, `bdTaylorStep`, `norm_sub_bdTaylorStep_le_of_bound`,
  `exists_bdTaylorStep_remainder_bound`.
-/

public section

namespace Papers.arxiv_2605_17186

open Finset
open scoped ContDiff Topology

/-! ### 1. Binary Birth–Death Specialization and Canonical PGF Bridge -/

section BinaryBirthDeathBridge

/-- The binary birth–death polynomial `bdPolyA lam mu` has degree at most `2`. -/
theorem bdPolyA_natDegree_le_two (lam mu : ℝ) : (bdPolyA lam mu).natDegree ≤ 2 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  rw [bdPolyA_coeff]; simp [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega]

/-- Explicit expansion of `coeffRhsPhi (bdPolyA lam mu) n φ` (`eq:bd_riccati`). -/
theorem coeffRhsPhi_bdPolyA (lam mu : ℝ) (φ : ℕ → ℝ) (n : ℕ) :
    coeffRhsPhi (bdPolyA lam mu) n φ =
      -(lam + mu) * φ n + (if n = 0 then mu else 0) +
        lam * ∑ k ∈ Finset.range (n + 1), φ k * φ (n - k) := by
  rw [coeffRhsPhi_def]
  have hsum :
      (∑ m ∈ Finset.range ((bdPolyA lam mu).natDegree + 1),
        (bdPolyA lam mu).coeff m * cauchyPowCoeff φ m n) =
        ∑ m ∈ Finset.range 3, (bdPolyA lam mu).coeff m * cauchyPowCoeff φ m n := by
    refine Finset.sum_subset
      (Finset.range_mono (Nat.succ_le_succ (bdPolyA_natDegree_le_two lam mu))) fun m _ hm ↦ ?_
    rw [Finset.mem_range, not_lt] at hm
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hm, zero_mul]
  rw [hsum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    bdPolyA_coeff, bdPolyA_coeff, bdPolyA_coeff]
  simp only [Nat.reduceEqDiff, ↓reduceIte]
  rw [cauchyPowCoeff_zero, cauchyPowCoeff_one, cauchyPowCoeff_succ,
    Finset.sum_congr rfl fun k _ ↦ by rw [cauchyPowCoeff_one]]
  split_ifs <;> ring

/-- First coordinate of `truncatedClosureField (bdPolyA lam mu) 0 N` equals `bdRiccatiField`. -/
theorem truncatedClosureField_bdPolyA_fst (lam mu : ℝ) (N : ℕ)
    (st : (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :
    (truncatedClosureField (bdPolyA lam mu) 0 N st).1 = bdRiccatiField lam mu N st.1 := by
  ext n; rw [truncatedClosureField_fst, bdRiccatiField_def, coeffRhsPhi_bdPolyA, extendFin_fin]

/-- Second coordinate of `truncatedClosureField (bdPolyA lam mu) 0 N` vanishes identically. -/
theorem truncatedClosureField_bdPolyA_snd (lam mu : ℝ) (N : ℕ)
    (st : (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :
    (truncatedClosureField (bdPolyA lam mu) 0 N st).2 = 0 := by
  ext n; rw [truncatedClosureField_snd, coeffRhsKappa_def, Pi.zero_apply]
  exact Finset.sum_eq_zero fun j _ ↦ by simp [coeffRhsPhi_def]

/-- The constant Kronecker sequence `κ_n(t) = δ_{n,0}` solves the `B = 0` multiplier ODE. -/
theorem bdTrivialMultiplier_isSol (lam mu : ℝ) (N : ℕ) (φ : ℝ → Fin (N + 1) → ℝ) (t : ℝ)
    (n : Fin (N + 1)) :
    HasDerivAt (fun _ : ℝ ↦ (truncatedClosureInit N).2 n)
      ((truncatedClosureField (bdPolyA lam mu) 0 N (φ t, (truncatedClosureInit N).2)).2 n) t := by
  rw [truncatedClosureField_bdPolyA_snd, Pi.zero_apply]; exact hasDerivAt_const t _

/-- Any solution of the `B = 0` multiplier ODE with `κ(0) = δ_{·,0}` is constant `δ_{·,0}`. -/
theorem bdTrivialMultiplier_eq_init (lam mu : ℝ) (N : ℕ) (φ κ : ℝ → Fin (N + 1) → ℝ)
    (hinit : κ 0 = (truncatedClosureInit N).2)
    (hode : ∀ t n, HasDerivAt (fun r ↦ κ r n)
      ((truncatedClosureField (bdPolyA lam mu) 0 N (φ t, κ t)).2 n) t)
    (t : ℝ) (n : Fin (N + 1)) : κ t n = if (n : ℕ) = 0 then 1 else 0 := by
  have h0 : ∀ s : ℝ, HasDerivAt (fun r ↦ κ r n) 0 s := fun s ↦ by
    have hs := hode s n; rwa [truncatedClosureField_bdPolyA_snd, Pi.zero_apply] at hs
  rw [is_const_of_deriv_eq_zero (fun s ↦ (h0 s).differentiableAt) (fun s ↦ (h0 s).deriv) t 0,
    hinit, truncatedClosureInit_snd]

private lemma continuous_binaryGWDriftFactor (lam beta : ℝ) :
    Continuous (ProbabilityTheory.binaryGWDriftFactor lam beta) := by
  have hfun : ProbabilityTheory.binaryGWDriftFactor lam beta =
      if beta = lam then id else fun t ↦ (Real.exp ((beta - lam) * t) - 1) / (beta - lam) := by
    ext t; rw [ProbabilityTheory.binaryGWDriftFactor_def]; split_ifs <;> rfl
  rw [hfun]; split_ifs
  · exact continuous_id
  · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
      continuous_const).div_const _

private lemma isOpen_bdGeomDomain (lam mu : ℝ) :
    IsOpen {s : ℝ | 1 + lam * ProbabilityTheory.binaryGWDriftFactor mu lam s ≠ 0} :=
  isOpen_ne.preimage <|
    continuous_const.add (continuous_const.mul (continuous_binaryGWDriftFactor mu lam))

/-- For `0 ≤ t`, `ProbabilityTheory.binaryGWDriftFactor lam beta t` is nonnegative. -/
theorem binaryGWDriftFactor_nonneg {lam beta t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ProbabilityTheory.binaryGWDriftFactor lam beta t := by
  rw [ProbabilityTheory.binaryGWDriftFactor_def]
  by_cases h : beta = lam
  · simp [h, ht]
  · rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]
    rcases lt_or_gt_of_ne (sub_ne_zero.mpr h) with hlt | hgt
    · exact div_nonneg_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg hlt.le ht))) hlt.le
    · exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hgt.le ht))) hgt.le

/-- Positivity of `1 + λ Φ_{μ, λ}(t) (1 - z)` for `0 ≤ λ`, `0 ≤ t`, `z ≤ 1`. -/
theorem one_add_mul_binaryGWDriftFactor_pos {lam mu t z : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t)
    (hz : z ≤ 1) : 0 < 1 + lam * ProbabilityTheory.binaryGWDriftFactor mu lam t * (1 - z) :=
  add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (mul_nonneg hlam (binaryGWDriftFactor_nonneg ht)) (sub_nonneg.mpr hz))

private lemma one_add_mul_binaryGWDriftFactor_pos_zero {lam : ℝ} (mu : ℝ) {t : ℝ} (hlam : 0 ≤ lam)
    (ht : 0 ≤ t) : 0 < 1 + lam * ProbabilityTheory.binaryGWDriftFactor mu lam t := by
  simpa using one_add_mul_binaryGWDriftFactor_pos hlam ht zero_le_one

/-- Backward Riccati ODE for `ProbabilityTheory.binaryGWRiccatiPGF mu lam · z` driven by
`bdPolyA lam mu`. -/
theorem hasDerivAt_binaryGWRiccatiPGF_bd {lam mu t z : ℝ}
    (hD : 1 + lam * ProbabilityTheory.binaryGWDriftFactor mu lam t * (1 - z) ≠ 0) :
    HasDerivAt (fun r ↦ ProbabilityTheory.binaryGWRiccatiPGF mu lam r z)
      ((bdPolyA lam mu).eval (ProbabilityTheory.binaryGWRiccatiPGF mu lam t z)) t := by
  rw [bdPolyA_eval]; exact ProbabilityTheory.hasDerivAt_binaryGWRiccatiPGF hD

/-- `ProbabilityTheory.binaryGWRiccatiPGF mu lam · z` satisfies `ODE.IsRiccatiSolOn` on the
nonvanishing locus of `1 + λ Φ_{μ, λ}(r) (1 - z)`. -/
theorem isRiccatiSolOn_binaryGWRiccatiPGF_bd (lam mu z : ℝ) :
    ODE.IsRiccatiSolOn (fun _ ↦ mu) (fun _ ↦ -(lam + mu)) (fun _ ↦ lam)
      (fun r ↦ ProbabilityTheory.binaryGWRiccatiPGF mu lam r z)
      {r : ℝ | 1 + lam * ProbabilityTheory.binaryGWDriftFactor mu lam r * (1 - z) ≠ 0} := by
  rw [ODE.isRiccatiSolOn_iff]; intro t ht
  refine ((hasDerivAt_binaryGWRiccatiPGF_bd ht).hasDerivWithinAt).congr_deriv ?_
  rw [bdPolyA_eval]; ring

/-- `ProbabilityTheory.binaryGWRiccatiPGF mu lam · z` solves the Riccati ODE on `[0, ∞)` when
`0 ≤ λ` and `z ≤ 1`. -/
theorem isRiccatiSolOn_binaryGWRiccatiPGF_bd_Ici {lam mu z : ℝ} (hlam : 0 ≤ lam) (hz : z ≤ 1) :
    ODE.IsRiccatiSolOn (fun _ ↦ mu) (fun _ ↦ -(lam + mu)) (fun _ ↦ lam)
      (fun r ↦ ProbabilityTheory.binaryGWRiccatiPGF mu lam r z) (Set.Ici 0) :=
  (isRiccatiSolOn_binaryGWRiccatiPGF_bd lam mu z).mono fun _ ht ↦
    (one_add_mul_binaryGWDriftFactor_pos hlam ht hz).ne'

private lemma one_add_sub_mul_binaryGWDriftFactor_eq_exp (lam mu t : ℝ) :
    1 + (lam - mu) * ProbabilityTheory.binaryGWDriftFactor mu lam t =
      Real.exp ((lam - mu) * t) := by
  rw [ProbabilityTheory.binaryGWDriftFactor_def]
  by_cases h : lam = mu
  · simp [h]
  · rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]; field_simp [sub_ne_zero.mpr h]; ring

/-- Evaluation of `binaryGWRiccatiPGF mu lam t 0` as `binaryGWExtinctionProb mu lam t`. -/
theorem binaryGWRiccatiPGF_zero_eq_binaryGWExtinctionProb {lam mu t : ℝ}
    (hD : 1 + lam * ProbabilityTheory.binaryGWDriftFactor mu lam t ≠ 0) :
    ProbabilityTheory.binaryGWRiccatiPGF mu lam t 0 =
      ProbabilityTheory.binaryGWExtinctionProb mu lam t := by
  rw [ProbabilityTheory.binaryGWRiccatiPGF_def, ProbabilityTheory.binaryGWExtinctionProb_def]
  simp only [sub_zero, mul_one]
  have hexp := one_add_sub_mul_binaryGWDriftFactor_eq_exp lam mu t
  field_simp [hD]; linarith

/-- Closed-form exponential formula for `binaryGWExtinctionProb mu lam t` when `λ ≠ μ`
(`eq:bd_riccati`). -/
theorem binaryGWExtinctionProb_eq_div_of_ne {lam mu t : ℝ} (hne : lam ≠ mu) :
    ProbabilityTheory.binaryGWExtinctionProb mu lam t =
      (mu - mu * Real.exp (-(mu - lam) * t)) / (mu - lam * Real.exp (-(mu - lam) * t)) := by
  have hexp_eq : Real.exp (-(mu - lam) * t) = Real.exp ((lam - mu) * t) := by congr 1; ring
  have hphi : ProbabilityTheory.binaryGWDriftFactor mu lam t =
      (Real.exp ((lam - mu) * t) - 1) / (lam - mu) := by
    rw [ProbabilityTheory.binaryGWDriftFactor_def, ite_eq_right_iff.mpr fun hc ↦ (hne hc).elim]
  have hden : mu - lam * Real.exp (-(mu - lam) * t) =
      (mu - lam) * (1 + lam * ProbabilityTheory.binaryGWDriftFactor mu lam t) := by
    rw [hexp_eq, hphi]; field_simp [sub_ne_zero.mpr hne]; ring
  have hnum : mu - mu * Real.exp (-(mu - lam) * t) =
      (mu - lam) * (mu * ProbabilityTheory.binaryGWDriftFactor mu lam t) := by
    rw [hexp_eq, hphi]; field_simp [sub_ne_zero.mpr hne]; ring
  rw [ProbabilityTheory.binaryGWExtinctionProb_def, hnum, hden,
    mul_div_mul_left _ _ (sub_ne_zero.mpr hne.symm)]

/-- Critical value `p_0(t) = μ t / (1 + μ t)` when `λ = μ`. -/
@[simp, grind =]
theorem binaryGWExtinctionProb_self (mu t : ℝ) :
    ProbabilityTheory.binaryGWExtinctionProb mu mu t = mu * t / (1 + mu * t) := by
  simp [ProbabilityTheory.binaryGWExtinctionProb_def, ProbabilityTheory.binaryGWDriftFactor_def]

/-- Continuity of `λ ↦ binaryGWDriftFactor mu lam t` at the critical point `λ = μ`. -/
theorem tendsto_binaryGWDriftFactor_critical (mu t : ℝ) :
    Filter.Tendsto (fun lam ↦ ProbabilityTheory.binaryGWDriftFactor mu lam t) (𝓝 mu) (𝓝 t) := by
  have hf : HasDerivAt (fun x : ℝ ↦ Real.exp ((x - mu) * t)) t mu := by
    simpa [sub_self, zero_mul, Real.exp_zero] using
      (((hasDerivAt_id mu).sub_const mu).mul_const t).exp
  have hval : ProbabilityTheory.binaryGWDriftFactor mu mu t = t := by
    simp [ProbabilityTheory.binaryGWDriftFactor_def]
  have hne : Filter.Tendsto (fun lam ↦ ProbabilityTheory.binaryGWDriftFactor mu lam t)
      (𝓝[≠] mu) (𝓝 (ProbabilityTheory.binaryGWDriftFactor mu mu t)) := by
    rw [hval]; refine (hasDerivAt_iff_tendsto_slope.mp hf).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    have hne' : lam ≠ mu := hlam
    simp only [slope_def_field, ProbabilityTheory.binaryGWDriftFactor_def,
      ite_eq_right_iff.mpr fun hc ↦ (hne' hc).elim, sub_self, zero_mul, Real.exp_zero]
  simpa [hval] using (continuousAt_iff_punctured_nhds.mpr hne).tendsto

/-- Critical limit `lim_{λ → μ} p_0(t) = μ t / (1 + μ t)`. -/
theorem tendsto_binaryGWExtinctionProb_critical {mu t : ℝ} (hden : 1 + mu * t ≠ 0) :
    Filter.Tendsto (fun lam ↦ ProbabilityTheory.binaryGWExtinctionProb mu lam t) (𝓝 mu)
      (𝓝 (mu * t / (1 + mu * t))) := by
  have htop := (tendsto_const_nhds (x := mu)).mul (tendsto_binaryGWDriftFactor_critical mu t)
  have hbot := (tendsto_const_nhds (x := (1 : ℝ))).add
    (continuousAt_id.tendsto.mul (tendsto_binaryGWDriftFactor_critical mu t))
  simpa only [ProbabilityTheory.binaryGWExtinctionProb_def, Pi.div_def, id_eq] using
    htop.div hbot hden

/-- Critical limit of the non-critical closed-form ratio as `λ → μ` (`λ ≠ μ`). -/
theorem tendsto_bdP0Formula_critical {mu t : ℝ} (hden : 1 + mu * t ≠ 0) :
    Filter.Tendsto
      (fun lam ↦ (mu - mu * Real.exp (-(mu - lam) * t)) / (mu - lam * Real.exp (-(mu - lam) * t)))
      (𝓝[≠] mu) (𝓝 (mu * t / (1 + mu * t))) := by
  refine ((tendsto_binaryGWExtinctionProb_critical hden).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam hne
  exact binaryGWExtinctionProb_eq_div_of_ne hne

/-- `binaryGWExtinctionProb mu lam` solves the scalar Riccati ODE (`eq:bd_riccati` at `n = 0`). -/
theorem hasDerivAt_binaryGWExtinctionProb_bd {lam mu t : ℝ}
    (hD : 1 + lam * ProbabilityTheory.binaryGWDriftFactor mu lam t ≠ 0) :
    HasDerivAt (ProbabilityTheory.binaryGWExtinctionProb mu lam)
      ((bdPolyA lam mu).eval (ProbabilityTheory.binaryGWExtinctionProb mu lam t)) t := by
  have hev : (fun r ↦ ProbabilityTheory.binaryGWRiccatiPGF mu lam r 0) =ᶠ[𝓝 t]
      ProbabilityTheory.binaryGWExtinctionProb mu lam := by
    filter_upwards [(isOpen_bdGeomDomain lam mu).mem_nhds hD] with r hr
    exact binaryGWRiccatiPGF_zero_eq_binaryGWExtinctionProb hr
  have hd := (hasDerivAt_binaryGWRiccatiPGF_bd (z := 0) (by simpa using hD)).congr_of_eventuallyEq
    hev.symm
  rwa [binaryGWRiccatiPGF_zero_eq_binaryGWExtinctionProb hD] at hd

end BinaryBirthDeathBridge

/-! ### 2. Geometric Tail Formula and Forward Riccati ODE -/

section GeometricTail

/-- Geometric ratio `ρ(t) = (λ / μ) p_0(t)` (`eq:bd_geometric_tail`). -/
noncomputable def bdRho (lam mu t : ℝ) : ℝ :=
  (lam / mu) * ProbabilityTheory.binaryGWExtinctionProb mu lam t

/-- Definitional expansion of `bdRho`. -/
theorem bdRho_def (lam mu : ℝ) :
    bdRho lam mu = fun t ↦ (lam / mu) * ProbabilityTheory.binaryGWExtinctionProb mu lam t := (rfl)

/-- Pointwise evaluation of `bdRho`. -/
@[simp, grind =]
theorem bdRho_apply (lam mu t : ℝ) :
    bdRho lam mu t = (lam / mu) * ProbabilityTheory.binaryGWExtinctionProb mu lam t := (rfl)

/-- Single-particle survival prefactor `p_1(t) = (1 - p_0(t)) (1 - ρ(t))`. -/
noncomputable def bdP1 (lam mu t : ℝ) : ℝ :=
  (1 - ProbabilityTheory.binaryGWExtinctionProb mu lam t) * (1 - bdRho lam mu t)

/-- Definitional expansion of `bdP1`. -/
theorem bdP1_def (lam mu : ℝ) :
    bdP1 lam mu = fun t ↦
      (1 - ProbabilityTheory.binaryGWExtinctionProb mu lam t) * (1 - bdRho lam mu t) := (rfl)

/-- Pointwise evaluation of `bdP1`. -/
@[simp, grind =]
theorem bdP1_apply (lam mu t : ℝ) :
    bdP1 lam mu t =
      (1 - ProbabilityTheory.binaryGWExtinctionProb mu lam t) * (1 - bdRho lam mu t) := (rfl)

/-- Exact binary birth–death geometric state probability `p_n(t)` (`eq:bd_geometric_tail`). -/
noncomputable def bdGeomProb (lam mu t : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then ProbabilityTheory.binaryGWExtinctionProb mu lam t
  else bdP1 lam mu t * bdRho lam mu t ^ (n - 1)

/-- Definitional expansion of `bdGeomProb`. -/
theorem bdGeomProb_def (lam mu t : ℝ) :
    bdGeomProb lam mu t = fun n ↦ if n = 0 then ProbabilityTheory.binaryGWExtinctionProb mu lam t
      else bdP1 lam mu t * bdRho lam mu t ^ (n - 1) := (rfl)

/-- Pointwise evaluation of `bdGeomProb`. -/
theorem bdGeomProb_apply (lam mu t : ℝ) (n : ℕ) :
    bdGeomProb lam mu t n = if n = 0 then ProbabilityTheory.binaryGWExtinctionProb mu lam t
      else bdP1 lam mu t * bdRho lam mu t ^ (n - 1) := (rfl)

/-- Evaluation of `bdGeomProb` at `n = 0`. -/
@[simp, grind =]
theorem bdGeomProb_zero_idx (lam mu t : ℝ) :
    bdGeomProb lam mu t 0 = ProbabilityTheory.binaryGWExtinctionProb mu lam t := by
  rw [bdGeomProb_apply, ite_eq_left rfl]

/-- Evaluation of `bdGeomProb` at `n + 1`. -/
@[simp, grind =]
theorem bdGeomProb_succ_idx (lam mu t : ℝ) (n : ℕ) :
    bdGeomProb lam mu t (n + 1) = bdP1 lam mu t * bdRho lam mu t ^ n := by
  rw [bdGeomProb_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n))]
  simp only [Nat.add_sub_cancel]

/-- Initial distribution `p_n(0) = δ_{n, 1}`. -/
theorem bdGeomProb_at_zero (lam mu : ℝ) (n : ℕ) :
    bdGeomProb lam mu 0 n = if n = 1 then 1 else 0 := by rcases n with _ | _ | n <;> simp

/-- For `μ ≠ 0`, `ρ(t) = λ Φ_{μ, λ}(t) / (1 + λ Φ_{μ, λ}(t))`. -/
theorem bdRho_eq_drift_div {lam mu t : ℝ} (hmu : mu ≠ 0) :
    bdRho lam mu t =
      lam * ProbabilityTheory.binaryGWDriftFactor mu lam t /
        (1 + lam * ProbabilityTheory.binaryGWDriftFactor mu lam t) := by
  rw [bdRho_apply, ProbabilityTheory.binaryGWExtinctionProb_def]; field_simp [hmu]

/-- Nonnegativity `0 ≤ ρ(t)` and strict bound `ρ(t) < 1` for `0 ≤ λ`, `0 < μ`, `0 ≤ t`. -/
theorem bdRho_nonneg_and_lt_one_of_nonneg {lam mu t : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu)
    (ht : 0 ≤ t) : 0 ≤ bdRho lam mu t ∧ bdRho lam mu t < 1 := by
  rw [bdRho_eq_drift_div hmu.ne']
  have hD := one_add_mul_binaryGWDriftFactor_pos_zero mu hlam ht
  exact ⟨div_nonneg (mul_nonneg hlam (binaryGWDriftFactor_nonneg ht)) hD.le,
    (div_lt_one hD).mpr (by linarith)⟩

/-- Nonnegativity `0 ≤ p_n(t)` for all `n : ℕ` when `0 ≤ λ`, `0 < μ`, `0 ≤ t`. -/
theorem bdGeomProb_nonneg_of_nonneg {lam mu t : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu) (ht : 0 ≤ t)
    (n : ℕ) : 0 ≤ bdGeomProb lam mu t n := by
  have hD := one_add_mul_binaryGWDriftFactor_pos_zero mu hlam ht
  have ⟨h0, h1⟩ := bdRho_nonneg_and_lt_one_of_nonneg hlam hmu ht
  rcases n with _ | n
  · rw [bdGeomProb_zero_idx, ProbabilityTheory.binaryGWExtinctionProb_def]
    exact div_nonneg (mul_nonneg hmu.le (binaryGWDriftFactor_nonneg ht)) hD.le
  · rw [bdGeomProb_succ_idx, bdP1_apply, ProbabilityTheory.binaryGWExtinctionProb_def,
      one_sub_div hD.ne']
    have hexp := one_add_sub_mul_binaryGWDriftFactor_eq_exp lam mu t
    rw [show 1 + lam * ProbabilityTheory.binaryGWDriftFactor mu lam t -
        mu * ProbabilityTheory.binaryGWDriftFactor mu lam t = Real.exp ((lam - mu) * t) by linarith]
    exact mul_nonneg (mul_nonneg (div_nonneg (Real.exp_pos _).le hD.le) (sub_nonneg.mpr h1.le))
      (pow_nonneg h0 n)

/-- Summability and total mass conservation `∑' n, bdGeomProb lam mu t n = 1` when
`0 ≤ ρ(t) < 1`. -/
theorem summable_and_tsum_bdGeomProb_eq_one {lam mu t : ℝ} (h0 : 0 ≤ bdRho lam mu t)
    (h1 : bdRho lam mu t < 1) :
    Summable (bdGeomProb lam mu t) ∧ (∑' n : ℕ, bdGeomProb lam mu t n) = 1 := by
  have hs : Summable fun n : ℕ ↦ bdGeomProb lam mu t (n + 1) := by
    simpa [bdGeomProb_succ_idx] using
      (hasSum_geometric_of_lt_one h0 h1).summable.mul_left (bdP1 lam mu t)
  refine ⟨hs.comp_nat_add (k := 1), ?_⟩
  rw [tsum_eq_zero_add' hs]
  simp only [bdGeomProb_zero_idx, bdGeomProb_succ_idx, tsum_mul_left,
    tsum_geometric_of_lt_one h0 h1, bdP1_apply]
  field_simp [sub_ne_zero.mpr h1.ne']; ring

/-- Total mass conservation `∑' n, bdGeomProb lam mu t n = 1` for `0 ≤ λ`, `0 < μ`, `0 ≤ t`. -/
theorem tsum_bdGeomProb_eq_one_of_nonneg {lam mu t : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu)
    (ht : 0 ≤ t) : (∑' n : ℕ, bdGeomProb lam mu t n) = 1 :=
  let ⟨h0, h1⟩ := bdRho_nonneg_and_lt_one_of_nonneg hlam hmu ht
  (summable_and_tsum_bdGeomProb_eq_one h0 h1).2

private lemma bdGeomProb_cauchy_sum (lam mu t : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 2), bdGeomProb lam mu t k * bdGeomProb lam mu t (n + 1 - k)) =
      2 * ProbabilityTheory.binaryGWExtinctionProb mu lam t * bdGeomProb lam mu t (n + 1) +
        (n : ℝ) * bdP1 lam mu t ^ 2 * bdRho lam mu t ^ (n - 1) := by
  rcases n with _ | m
  · simp [Finset.sum_range_succ]; ring
  · rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have hcon : ∀ k ∈ Finset.range (m + 1),
        bdGeomProb lam mu t (k + 1) * bdGeomProb lam mu t (m + 2 - (k + 1)) =
          bdP1 lam mu t ^ 2 * bdRho lam mu t ^ m := fun k hk ↦ by
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show m + 2 - (k + 1) = (m - k) + 1 by omega, bdGeomProb_succ_idx, bdGeomProb_succ_idx]
      have hpow : bdRho lam mu t ^ k * bdRho lam mu t ^ (m - k) = bdRho lam mu t ^ m := by
        rw [← pow_add, Nat.add_sub_of_le hk_le]
      linear_combination (bdP1 lam mu t ^ 2) * hpow
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp only [bdGeomProb_zero_idx, Nat.sub_zero, Nat.sub_self, Nat.add_sub_cancel]; ring

/-- Exact Riccati ODE (`eq:bd_riccati`) for `bdGeomProb` for all `n : ℕ` whenever `μ ≠ 0` and
`1 + λ Φ_{μ, λ}(t) ≠ 0`. -/
theorem hasDerivAt_bdGeomProb {lam mu t : ℝ} (hmu : mu ≠ 0)
    (hD : 1 + lam * ProbabilityTheory.binaryGWDriftFactor mu lam t ≠ 0) (n : ℕ) :
    HasDerivAt (fun s ↦ bdGeomProb lam mu s n)
      (-(lam + mu) * bdGeomProb lam mu t n + (if n = 0 then mu else 0) +
        lam * ∑ k ∈ Finset.range (n + 1),
          bdGeomProb lam mu t k * bdGeomProb lam mu t (n - k)) t := by
  have hp0 := hasDerivAt_binaryGWExtinctionProb_bd hD; rw [bdPolyA_eval] at hp0
  have hp0_eq : lam * ProbabilityTheory.binaryGWExtinctionProb mu lam t ^ 2 -
      (lam + mu) * ProbabilityTheory.binaryGWExtinctionProb mu lam t + mu = mu * bdP1 lam mu t := by
    rw [bdP1_apply, bdRho_apply]; field_simp [hmu]; ring
  have hrho : HasDerivAt (fun s ↦ bdRho lam mu s) (lam * bdP1 lam mu t) t := by
    refine (hp0.const_mul (lam / mu)).congr_deriv ?_; rw [hp0_eq]; field_simp [hmu]
  have hp1 : HasDerivAt (fun s ↦ bdP1 lam mu s)
      ((-(lam + mu) + 2 * lam * ProbabilityTheory.binaryGWExtinctionProb mu lam t) *
        bdP1 lam mu t) t := by
    have h1 : HasDerivAt (fun s ↦ 1 - ProbabilityTheory.binaryGWExtinctionProb mu lam s)
        (-(mu * bdP1 lam mu t)) t := by
      convert (hasDerivAt_const t (1 : ℝ)).fun_sub hp0 using 1; rw [zero_sub, hp0_eq]
    have h2 : HasDerivAt (fun s ↦ 1 - bdRho lam mu s) (-(lam * bdP1 lam mu t)) t := by
      convert (hasDerivAt_const t (1 : ℝ)).fun_sub hrho using 1; rw [zero_sub]
    refine (h1.fun_mul h2).congr_deriv ?_; rw [bdP1_apply, bdRho_apply]; field_simp [hmu]; ring
  rcases n with _ | m
  · simp only [bdGeomProb_zero_idx, ↓reduceIte, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, Nat.sub_self]
    convert hp0 using 1; ring
  · have hfn : (fun s ↦ bdGeomProb lam mu s (m + 1)) =
        fun s ↦ bdP1 lam mu s * bdRho lam mu s ^ m := funext fun s ↦ bdGeomProb_succ_idx lam mu s m
    rw [hfn, ite_eq_right_iff.mpr fun hc ↦ absurd hc (Nat.succ_ne_zero m), bdGeomProb_cauchy_sum,
      bdGeomProb_succ_idx]
    rcases m with _ | m'
    · have hfn0 : (fun s ↦ bdP1 lam mu s * bdRho lam mu s ^ 0) = fun s ↦ bdP1 lam mu s := by
        ext s; simp
      rw [hfn0]; refine hp1.congr_deriv ?_; simp; ring
    · have hpow : HasDerivAt (fun s ↦ bdRho lam mu s ^ (m' + 1))
          (((m' + 1 : ℕ) : ℝ) * bdRho lam mu t ^ m' * (lam * bdP1 lam mu t)) t := by
        simpa using hrho.fun_pow (m' + 1)
      refine (hp1.fun_mul hpow).congr_deriv ?_
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring

/-- Exact Riccati ODE (`eq:bd_riccati`) for `bdGeomProb` for all `t ≥ 0` when `0 ≤ λ`, `0 < μ`.
-/
theorem hasDerivAt_bdGeomProb_of_nonneg {lam mu t : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu)
    (ht : 0 ≤ t) (n : ℕ) :
    HasDerivAt (fun s ↦ bdGeomProb lam mu s n)
      (-(lam + mu) * bdGeomProb lam mu t n + (if n = 0 then mu else 0) +
        lam * ∑ k ∈ Finset.range (n + 1),
          bdGeomProb lam mu t k * bdGeomProb lam mu t (n - k)) t :=
  hasDerivAt_bdGeomProb hmu.ne' (one_add_mul_binaryGWDriftFactor_pos_zero mu hlam ht).ne' n

/-- Bridge between `bdGeomProb` and `bdRiccatiField` on any finite window `Fin (N + 1)`. -/
theorem hasDerivAt_bdGeomProb_riccatiField {lam mu t : ℝ} (hmu : mu ≠ 0)
    (hD : 1 + lam * ProbabilityTheory.binaryGWDriftFactor mu lam t ≠ 0) (N : ℕ)
    (n : Fin (N + 1)) :
    HasDerivAt (fun s ↦ bdGeomProb lam mu s (n : ℕ))
      (bdRiccatiField lam mu N (fun m ↦ bdGeomProb lam mu t (m : ℕ)) n) t := by
  convert hasDerivAt_bdGeomProb hmu hD (n : ℕ) using 1
  rw [bdRiccatiField_def]; congr 2
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ (n : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [extendFin_of_le _ (hk_le.trans (Nat.le_of_lt_succ n.isLt)),
    extendFin_of_le _ ((Nat.sub_le _ _).trans (Nat.le_of_lt_succ n.isLt))]

end GeometricTail

/-! ### 3. Algebraic Upward Recurrence -/

section ErratumUpwardRecurrence

/-- Right-hand side of the algebraic upward recurrence for `bdGeomProb` with `p_{-1} = 0`. -/
noncomputable def bdUpwardRhs (lam mu : ℝ) (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 / (((n + 1 : ℕ) : ℝ) * mu)) *
    ((lam + mu) * ((n : ℝ) - 1) * p n -
      lam * ((n : ℝ) - 1) * (if n = 0 then 0 else p (n - 1)) +
      (if n = 0 then mu else 0) +
      lam * ∑ k ∈ Finset.range (n + 1), p k * p (n - k))

/-- Definitional expansion of `bdUpwardRhs`. -/
theorem bdUpwardRhs_def (lam mu : ℝ) (p : ℕ → ℝ) :
    bdUpwardRhs lam mu p = fun n ↦ (1 / (((n + 1 : ℕ) : ℝ) * mu)) *
      ((lam + mu) * ((n : ℝ) - 1) * p n -
        lam * ((n : ℝ) - 1) * (if n = 0 then 0 else p (n - 1)) +
        (if n = 0 then mu else 0) + lam * ∑ k ∈ Finset.range (n + 1), p k * p (n - k)) := (rfl)

/-- Pointwise evaluation of `bdUpwardRhs`. -/
@[simp, grind =]
theorem bdUpwardRhs_apply (lam mu : ℝ) (p : ℕ → ℝ) (n : ℕ) :
    bdUpwardRhs lam mu p n = (1 / (((n + 1 : ℕ) : ℝ) * mu)) *
      ((lam + mu) * ((n : ℝ) - 1) * p n -
        lam * ((n : ℝ) - 1) * (if n = 0 then 0 else p (n - 1)) +
        (if n = 0 then mu else 0) + lam * ∑ k ∈ Finset.range (n + 1), p k * p (n - k)) := (rfl)

/-- Algebraic upward recurrence: `p_{n+1}(t)` (without time derivative) equals
`bdUpwardRhs lam mu (bdGeomProb lam mu t) n` for all `λ : ℝ`, `μ ≠ 0`, `t : ℝ`, `n : ℕ`. -/
theorem bdGeomProb_succ_eq_bdUpwardRhs {lam mu : ℝ} (hmu : mu ≠ 0) (t : ℝ) (n : ℕ) :
    bdGeomProb lam mu t (n + 1) = bdUpwardRhs lam mu (bdGeomProb lam mu t) n := by
  rw [bdUpwardRhs_apply]
  rcases n with _ | _ | m
  · simp only [Nat.zero_add, Nat.cast_zero, zero_sub, mul_neg, mul_one, mul_zero,
      sub_zero, ↓reduceIte, Finset.sum_range_one, Nat.sub_zero, bdGeomProb_zero_idx,
      bdGeomProb_succ_idx, pow_zero, bdP1_apply, bdRho_apply]; field_simp [hmu]; ring
  · simp only [Nat.cast_one, sub_self, mul_zero, zero_mul, one_ne_zero, ↓reduceIte,
      add_zero, zero_add, Finset.sum_range_succ, Nat.sub_zero, Nat.sub_self,
      bdGeomProb_zero_idx, bdGeomProb_succ_idx, pow_zero, pow_one, bdRho_apply]
    field_simp [hmu]; ring
  · have hc := bdGeomProb_cauchy_sum lam mu t (m + 1)
    rw [show m + 1 + 1 + 1 = (m + 1) + 2 by omega, hc]
    simp only [bdGeomProb_succ_idx, Nat.add_sub_cancel, show (m + 2 : ℕ) ≠ 0 by omega, ↓reduceIte,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    have hlam_p0 : lam * ProbabilityTheory.binaryGWExtinctionProb mu lam t =
        mu * bdRho lam mu t := by rw [bdRho_apply]; field_simp [hmu]
    have hlam_p1 : lam * bdP1 lam mu t = lam - (lam + mu) * bdRho lam mu t +
        mu * bdRho lam mu t ^ 2 := by
      rw [bdP1_apply]; linear_combination -(1 - bdRho lam mu t) * hlam_p0
    field_simp [mul_ne_zero (by positivity : ((m + 1 + 2 : ℕ) : ℝ) ≠ 0) hmu]
    rw [show bdRho lam mu t ^ (m + 2) = bdRho lam mu t ^ m * bdRho lam mu t ^ 2 by rw [← pow_add],
      show bdRho lam mu t ^ (m + 1) = bdRho lam mu t ^ m * bdRho lam mu t by rw [pow_succ]]
    linear_combination -((m : ℝ) + 1) * bdP1 lam mu t * bdRho lam mu t ^ m * hlam_p1 -
      2 * bdP1 lam mu t * bdRho lam mu t ^ m * bdRho lam mu t * hlam_p0

/-- Exact initial time derivatives `ṗ_1(0) = -(λ + μ)` and `ṗ_2(0) = λ` (`eq:bd_riccati`). -/
theorem deriv_bdGeomProb_at_zero_one_two {lam mu : ℝ} (hmu : mu ≠ 0) :
    deriv (fun s ↦ bdGeomProb lam mu s 1) 0 = -(lam + mu) ∧
      deriv (fun s ↦ bdGeomProb lam mu s 2) 0 = lam := by
  have hD : 1 + lam * ProbabilityTheory.binaryGWDriftFactor mu lam 0 ≠ 0 := by simp
  exact ⟨by simpa [Finset.sum_range_succ] using (hasDerivAt_bdGeomProb hmu hD 1).deriv,
    by simpa [Finset.sum_range_succ] using (hasDerivAt_bdGeomProb hmu hD 2).deriv⟩

/-- Verification that replacing `p_{n+1}` by `\dot p_{n+1}` on the LHS of the upward recurrence
fails at `t = 0` for all `0 < λ`, `0 < μ` at both `n = 0` (`-(λ + μ) ≠ 1`) and `n = 1` (`λ ≠ 0`).
-/
theorem erratum_L1042_counterexamples {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    deriv (fun s ↦ bdGeomProb lam mu s 1) 0 ≠ bdUpwardRhs lam mu (bdGeomProb lam mu 0) 0 ∧
      deriv (fun s ↦ bdGeomProb lam mu s 2) 0 ≠ bdUpwardRhs lam mu (bdGeomProb lam mu 0) 1 := by
  obtain ⟨hd1, hd2⟩ := deriv_bdGeomProb_at_zero_one_two hmu.ne'
  have h0 : bdUpwardRhs lam mu (bdGeomProb lam mu 0) 0 = 1 := by
    rw [bdUpwardRhs_apply, bdGeomProb_at_zero]; simp [hmu.ne']
  have h1 : bdUpwardRhs lam mu (bdGeomProb lam mu 0) 1 = 0 := by
    rw [bdUpwardRhs_apply]; simp [Finset.sum_range_succ, bdGeomProb_at_zero]
  rw [hd1, hd2, h0, h1]; exact ⟨by linarith, hlam.ne'⟩

/-- Summary check: for all `0 < λ` and `0 < μ`, the upward recurrence with a time-derivative LHS
`\dot p_{n+1}` fails at `t = 0`. -/
theorem not_forall_deriv_bdGeomProb_eq_bdUpwardRhs {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    ¬ ∀ n : ℕ, deriv (fun s ↦ bdGeomProb lam mu s (n + 1)) 0 =
      bdUpwardRhs lam mu (bdGeomProb lam mu 0) n :=
  fun h ↦ (erratum_L1042_counterexamples hlam hmu).1 (h 0)

end ErratumUpwardRecurrence

/-! ### 4. Parker–Sochacki / Taylor Integration -/

section TaylorIntegration

/-- Order-`K` Parker–Sochacki Taylor step `∑_{k=0}^K (h^k / k!) p^{(k)}`. -/
noncomputable def bdTaylorStep (lam mu : ℝ) (N : ℕ) (p₀ : Fin (N + 1) → ℝ) (h : ℝ) (K : ℕ) :
    Fin (N + 1) → ℝ :=
  ∑ k ∈ Finset.range (K + 1), (h ^ k / (k.factorial : ℝ)) • bdTaylorCoeff lam mu N p₀ k

/-- Definitional expansion of `bdTaylorStep`. -/
theorem bdTaylorStep_def (lam mu : ℝ) (N : ℕ) (p₀ : Fin (N + 1) → ℝ) (h : ℝ) (K : ℕ) :
    bdTaylorStep lam mu N p₀ h K =
      ∑ k ∈ Finset.range (K + 1), (h ^ k / (k.factorial : ℝ)) • bdTaylorCoeff lam mu N p₀ k := (rfl)

/-- Componentwise evaluation of `bdTaylorStep`. -/
@[simp, grind =]
theorem bdTaylorStep_apply (lam mu : ℝ) (N : ℕ) (p₀ : Fin (N + 1) → ℝ) (h : ℝ) (K : ℕ)
    (n : Fin (N + 1)) :
    bdTaylorStep lam mu N p₀ h K n =
      ∑ k ∈ Finset.range (K + 1), (h ^ k / (k.factorial : ℝ)) * bdTaylorCoeff lam mu N p₀ k n := by
  simp [bdTaylorStep_def, Finset.sum_apply, smul_eq_mul]

private lemma bdRiccatiField_eq_attach (lam mu : ℝ) (N : ℕ) (q : Fin (N + 1) → ℝ)
    (n : Fin (N + 1)) :
    bdRiccatiField lam mu N q n =
      (-(lam + mu) * q n + (if (n : ℕ) = 0 then mu else 0)) +
        lam * ∑ i ∈ (Finset.range ((n : ℕ) + 1)).attach,
          q ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ * q ⟨(n : ℕ) - i.1, by omega⟩ := by
  rw [bdRiccatiField_def]; congr 2
  rw [← Finset.sum_attach (Finset.range ((n : ℕ) + 1))
    (fun i ↦ extendFin N q i * extendFin N q ((n : ℕ) - i))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : i.1 ≤ (n : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp i.2)
  rw [extendFin_of_le _ (hi.trans (Nat.le_of_lt_succ n.isLt)),
    extendFin_of_le _ ((Nat.sub_le _ _).trans (Nat.le_of_lt_succ n.isLt))]

/-- Smoothness bootstrap: any solution to `bdRiccatiField` on an open set `J` is `C^k` on `J`. -/
theorem contDiffOn_of_bdRiccatiODE {lam mu : ℝ} {N : ℕ} {J : Set ℝ} (hJ : IsOpen J)
    {p : ℝ → Fin (N + 1) → ℝ}
    (hp : ∀ s ∈ J, ∀ n : Fin (N + 1),
      HasDerivAt (fun r ↦ p r n) (bdRiccatiField lam mu N (p s) n) s)
    (k : ℕ) (n : Fin (N + 1)) : ContDiffOn ℝ k (fun s ↦ p s n) J := by
  induction k generalizing n with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun s hs ↦ (hp s hs n).continuousAt.continuousWithinAt
  | succ k ih =>
    rw [show ((k + 1 : ℕ) : ℕ∞ω) = (k : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hJ]
    refine ⟨fun s hs ↦ (hp s hs n).differentiableAt.differentiableWithinAt,
      fun htop ↦ absurd htop (WithTop.coe_ne_top), ?_⟩
    refine ContDiffOn.congr ?_ fun s hs ↦ (hp s hs n).deriv
    refine ContDiffOn.congr ?_ fun s _ ↦ bdRiccatiField_eq_attach lam mu N (p s) n
    exact ((contDiffOn_const.mul (ih n)).add contDiffOn_const).add
      (contDiffOn_const.mul (ContDiffOn.sum fun _ _ ↦ (ih _).mul (ih _)))

/-- Any solution to `bdRiccatiField` on an open set `J` is `C^∞` on `J`. -/
theorem contDiffOn_infty_of_bdRiccatiODE {lam mu : ℝ} {N : ℕ} {J : Set ℝ} (hJ : IsOpen J)
    {p : ℝ → Fin (N + 1) → ℝ}
    (hp : ∀ s ∈ J, ∀ n : Fin (N + 1),
      HasDerivAt (fun r ↦ p r n) (bdRiccatiField lam mu N (p s) n) s)
    (n : Fin (N + 1)) : ContDiffOn ℝ ∞ (fun s ↦ p s n) J :=
  contDiffOn_infty.mpr fun k ↦ contDiffOn_of_bdRiccatiODE hJ hp k n

/-- Exact higher-derivative identification: along any solution of `bdRiccatiField` on an open set
`J`, `iteratedDeriv k (fun s ↦ p s n) t` equals `bdTaylorCoeff lam mu N (p t) k n`. -/
theorem iteratedDeriv_eq_bdTaylorCoeff {lam mu : ℝ} {N : ℕ} {J : Set ℝ} (hJ : IsOpen J)
    {p : ℝ → Fin (N + 1) → ℝ}
    (hp : ∀ s ∈ J, ∀ n : Fin (N + 1),
      HasDerivAt (fun r ↦ p r n) (bdRiccatiField lam mu N (p s) n) s)
    (k : ℕ) (n : Fin (N + 1)) {t : ℝ} (ht : t ∈ J) :
    iteratedDeriv k (fun s ↦ p s n) t = bdTaylorCoeff lam mu N (p t) k n := by
  induction k using Nat.strong_induction_on generalizing n with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp
    · rw [iteratedDeriv_one, (hp t ht n).deriv, bdTaylorCoeff_one]
    · have hcont : ∀ (m : ℕ) (n' : Fin (N + 1)), ContDiffAt ℝ m (fun s ↦ p s n') t := fun m n' ↦
        (contDiffOn_of_bdRiccatiODE hJ hp m n').contDiffAt (hJ.mem_nhds ht)
      have hev : deriv (fun r ↦ p r n) =ᶠ[𝓝 t] fun s ↦ bdRiccatiField lam mu N (p s) n := by
        filter_upwards [hJ.mem_nhds ht] with s hs; exact (hp s hs n).deriv
      rw [iteratedDeriv_succ', hev.iteratedDeriv_eq (k + 1)]
      let f : {x // x ∈ Finset.range ((n : ℕ) + 1)} → ℝ → ℝ := fun i s ↦
        p s ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ * p s ⟨(n : ℕ) - i.1, by omega⟩
      have hcd_rhs : (fun s ↦ bdRiccatiField lam mu N (p s) n) = fun s ↦
          (-(lam + mu) * p s n + (if (n : ℕ) = 0 then mu else 0)) +
            lam * ∑ i ∈ (Finset.range ((n : ℕ) + 1)).attach, f i s :=
        funext fun s ↦ bdRiccatiField_eq_attach lam mu N (p s) n
      have hfun_sum : (fun s ↦ ∑ i ∈ (Finset.range ((n : ℕ) + 1)).attach, f i s) =
          ∑ i ∈ (Finset.range ((n : ℕ) + 1)).attach, f i := by ext s; simp
      have hcd_sum : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω)
          (fun s ↦ ∑ i ∈ (Finset.range ((n : ℕ) + 1)).attach, f i s) t :=
        ContDiffAt.sum fun _ _ ↦ (hcont (k + 1) _).mul (hcont (k + 1) _)
      have hcd1 : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) (fun s ↦ -(lam + mu) * p s n) t :=
        contDiffAt_const.mul (hcont (k + 1) n)
      rw [hcd_rhs, iteratedDeriv_fun_add (hcd1.add contDiffAt_const) (contDiffAt_const.mul hcd_sum),
        iteratedDeriv_fun_add hcd1 contDiffAt_const, iteratedDeriv_const]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero]
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, ih (k + 1) (by omega) n,
        hfun_sum, iteratedDeriv_sum fun _ _ ↦ (hcont (k + 1) _).mul (hcont (k + 1) _)]
      have hterm : (∑ i ∈ (Finset.range ((n : ℕ) + 1)).attach, iteratedDeriv (k + 1) (f i) t) =
          ∑ i ∈ (Finset.range ((n : ℕ) + 1)).attach, ∑ j ∈ Finset.range (k + 2),
            ((Nat.choose (k + 1) j : ℝ) *
              (extendFin N (bdTaylorCoeff lam mu N (p t) j) i.1 *
              extendFin N (bdTaylorCoeff lam mu N (p t) (k + 1 - j)) ((n : ℕ) - i.1))) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi_le : i.1 ≤ (n : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp i.2)
        change iteratedDeriv (k + 1)
          ((fun s ↦ p s ⟨i.1, _⟩) * (fun s ↦ p s ⟨(n : ℕ) - i.1, _⟩)) t = _
        rw [iteratedDeriv_mul (hcont (k + 1) _) (hcont (k + 1) _)]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_le : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [ih j (by omega) _, ih (k + 1 - j) (by omega) _,
          extendFin_of_le _ (hi_le.trans (Nat.le_of_lt_succ n.isLt)),
          extendFin_of_le _ ((Nat.sub_le _ _).trans (Nat.le_of_lt_succ n.isLt)), mul_assoc]
      rw [hterm, Finset.sum_comm, bdTaylorCoeff_add_two]; congr 1; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_attach (Finset.range ((n : ℕ) + 1)) fun i ↦
        (Nat.choose (k + 1) j : ℝ) * (extendFin N (bdTaylorCoeff lam mu N (p t) j) i *
          extendFin N (bdTaylorCoeff lam mu N (p t) (k + 1 - j)) ((n : ℕ) - i))

/-- Identification of Mathlib's `taylorWithinEval` with `bdTaylorStep` when `h ≠ 0`. -/
theorem taylorWithinEval_eq_bdTaylorStep {lam mu : ℝ} {N : ℕ} {J : Set ℝ} (hJ : IsOpen J)
    {p : ℝ → Fin (N + 1) → ℝ}
    (hp : ∀ s ∈ J, ∀ n : Fin (N + 1),
      HasDerivAt (fun r ↦ p r n) (bdRiccatiField lam mu N (p s) n) s)
    {t₀ h : ℝ} (hh : h ≠ 0) (ht₀ : t₀ ∈ J) (K : ℕ) (n : Fin (N + 1)) :
    taylorWithinEval (fun s ↦ p s n) K (Set.uIcc t₀ (t₀ + h)) t₀ (t₀ + h) =
      bdTaylorStep lam mu N (p t₀) h K n := by
  rw [taylor_within_apply, bdTaylorStep_apply]
  have hu := uniqueDiffOn_uIcc (show t₀ ≠ t₀ + h by intro hc; apply hh; linarith)
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcd := (contDiffOn_of_bdRiccatiODE hJ hp k n).contDiffAt (hJ.mem_nhds ht₀)
  rw [smul_eq_mul, iteratedDerivWithin_eq_iteratedDeriv hu hcd Set.left_mem_uIcc,
    iteratedDeriv_eq_bdTaylorCoeff hJ hp k n ht₀, add_sub_cancel_left]; ring

/-- Taylor truncation remainder bound: on `uIcc t₀ (t₀ + h) ⊆ J`,
`|bdTaylorCoeff lam mu N (p y) (K + 1) n| ≤ M` implies
`‖p (t₀ + h) n - bdTaylorStep lam mu N (p t₀) h K n‖ ≤ M * |h| ^ (K + 1) / (K + 1)!`. -/
theorem norm_sub_bdTaylorStep_le_of_bound {lam mu : ℝ} {N : ℕ} {J : Set ℝ} (hJ : IsOpen J)
    {p : ℝ → Fin (N + 1) → ℝ}
    (hp : ∀ s ∈ J, ∀ n : Fin (N + 1),
      HasDerivAt (fun r ↦ p r n) (bdRiccatiField lam mu N (p s) n) s)
    {t₀ h M : ℝ} (hseg : Set.uIcc t₀ (t₀ + h) ⊆ J) (K : ℕ) (n : Fin (N + 1))
    (hM : ∀ y ∈ Set.uIcc t₀ (t₀ + h), |bdTaylorCoeff lam mu N (p y) (K + 1) n| ≤ M) :
    ‖p (t₀ + h) n - bdTaylorStep lam mu N (p t₀) h K n‖ ≤
      M * |h| ^ (K + 1) / ((K + 1).factorial : ℝ) := by
  by_cases hh : h = 0
  · subst hh
    have hsum0 : (∑ k ∈ Finset.range (K + 1),
        ((0 : ℝ) ^ k / (k.factorial : ℝ)) * bdTaylorCoeff lam mu N (p t₀) k n) = p t₀ n := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [hk]
      · simp
    simp [bdTaylorStep_apply, hsum0]
  · have hcd := (contDiffOn_of_bdRiccatiODE hJ hp (K + 1) n).mono hseg
    obtain ⟨y, hy_mem, hy_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
      (show t₀ ≠ t₀ + h by intro hc; apply hh; linarith) hcd
    rw [taylorWithinEval_eq_bdTaylorStep hJ hp hh (hseg Set.left_mem_uIcc) K n,
      add_sub_cancel_left] at hy_eq
    rw [hy_eq, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast,
      iteratedDeriv_eq_bdTaylorCoeff hJ hp (K + 1) n (hseg (Set.uIoo_subset_uIcc_self hy_mem))]
    gcongr; exact hM y (Set.uIoo_subset_uIcc_self hy_mem)

/-- Existential Taylor remainder bound on any segment `uIcc t₀ (t₀ + h) ⊆ J`. -/
theorem exists_bdTaylorStep_remainder_bound {lam mu : ℝ} {N : ℕ} {J : Set ℝ} (hJ : IsOpen J)
    {p : ℝ → Fin (N + 1) → ℝ}
    (hp : ∀ s ∈ J, ∀ n : Fin (N + 1),
      HasDerivAt (fun r ↦ p r n) (bdRiccatiField lam mu N (p s) n) s)
    {t₀ h : ℝ} (hseg : Set.uIcc t₀ (t₀ + h) ⊆ J) (K : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : Fin (N + 1),
      ‖p (t₀ + h) n - bdTaylorStep lam mu N (p t₀) h K n‖ ≤
        M * |h| ^ (K + 1) / ((K + 1).factorial : ℝ) := by
  have hcont : ContinuousOn (fun y ↦ ∑ n : Fin (N + 1),
      |iteratedDeriv (K + 1) (fun s ↦ p s n) y|) (Set.uIcc t₀ (t₀ + h)) :=
    continuousOn_finsetSum Finset.univ fun n _ ↦
      ((((contDiffOn_of_bdRiccatiODE hJ hp (K + 1) n).continuousOn_iteratedDerivWithin le_rfl
        hJ.uniqueDiffOn).congr fun y hy ↦ (iteratedDerivWithin_eq_iteratedDeriv hJ.uniqueDiffOn
        ((contDiffOn_of_bdRiccatiODE hJ hp (K + 1) n).contDiffAt (hJ.mem_nhds hy))
        hy).symm).mono hseg).abs
  obtain ⟨y₀, _, hy₀_max⟩ := isCompact_uIcc.exists_isMaxOn ⟨t₀, Set.left_mem_uIcc⟩ hcont
  refine ⟨∑ n : Fin (N + 1), |iteratedDeriv (K + 1) (fun s ↦ p s n) y₀|,
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun n ↦
    norm_sub_bdTaylorStep_le_of_bound hJ hp hseg K n fun y hy ↦ by
      rw [← iteratedDeriv_eq_bdTaylorCoeff hJ hp (K + 1) n (hseg hy)]
      exact (Finset.single_le_sum (f := fun m ↦ |iteratedDeriv (K + 1) (fun s ↦ p s m) y|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ n)).trans (hy₀_max hy)⟩

/-- Specialization of `iteratedDeriv_eq_bdTaylorCoeff` to `bdGeomProb` on `[0, ∞)`
(`0 ≤ λ`, `0 < μ`). -/
theorem iteratedDeriv_bdGeomProb_eq_bdTaylorCoeff {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu)
    (N k : ℕ) (n : Fin (N + 1)) {t : ℝ} (ht : 0 ≤ t) :
    iteratedDeriv k (fun s ↦ bdGeomProb lam mu s (n : ℕ)) t =
      bdTaylorCoeff lam mu N (fun m ↦ bdGeomProb lam mu t (m : ℕ)) k n :=
  iteratedDeriv_eq_bdTaylorCoeff (isOpen_bdGeomDomain lam mu)
    (fun _ hs m ↦ hasDerivAt_bdGeomProb_riccatiField hmu.ne' hs N m) k n
    (one_add_mul_binaryGWDriftFactor_pos_zero mu hlam ht).ne'

/-- Specialization of the Taylor remainder bound to `bdGeomProb` (`0 ≤ λ`, `0 < μ`, `t₀ ≥ 0`,
`t₀ + h ≥ 0`). -/
theorem norm_bdGeomProb_sub_bdTaylorStep_le {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu)
    (N : ℕ) {t₀ h M : ℝ} (ht₀ : 0 ≤ t₀) (hth : 0 ≤ t₀ + h) (K : ℕ) (n : Fin (N + 1))
    (hM : ∀ y ∈ Set.uIcc t₀ (t₀ + h),
      |bdTaylorCoeff lam mu N (fun m ↦ bdGeomProb lam mu y (m : ℕ)) (K + 1) n| ≤ M) :
    ‖bdGeomProb lam mu (t₀ + h) (n : ℕ) -
        bdTaylorStep lam mu N (fun m ↦ bdGeomProb lam mu t₀ (m : ℕ)) h K n‖ ≤
      M * |h| ^ (K + 1) / ((K + 1).factorial : ℝ) :=
  norm_sub_bdTaylorStep_le_of_bound (isOpen_bdGeomDomain lam mu)
    (fun _ hs m ↦ hasDerivAt_bdGeomProb_riccatiField hmu.ne' hs N m)
    (fun _ hs ↦ (one_add_mul_binaryGWDriftFactor_pos_zero mu hlam
      (le_trans (le_min ht₀ hth) hs.1)).ne')
    K n hM

end TaylorIntegration

end Papers.arxiv_2605_17186

end
