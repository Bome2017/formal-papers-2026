module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abraham Lobsenz, "Density one for lattice
   point visibility along polynomials with at least two distinct roots", arXiv:2609.06309,
   https://arxiv.org/abs/2609.06309. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Exchangeability.AsymptoticDensity
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Real.Irrational

import PaperLib.Combinatorics.Additive.ProgressionDensity
import PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Sparsity of Solutions to Fixed Polynomial Ratios

Formalizes the density-zero result for the set `A_q(F) = {a ∈ ℤ_{>0} : ∃ b ∈ ℤ_{>0}, b < a,
F(b) = q F(a)}` for `F ∈ ℝ[X]` with positive leading coefficient and at least two distinct
complex roots, and `q ∈ (0, 1)`.

## Main declarations

* `Papers.arxiv_2609_06309.ratioSet`: the set `A_q(F) ⊆ ℕ` of positive integers admitting a
  smaller positive integer solution `F(b) = q F(a)`.
* `Papers.arxiv_2609_06309.hasAsymptoticDensity_ratioSet_zero_of_irrational`: irrational-ratio
  case of `A_q(F)` density zero (requiring only `2 ≤ F.natDegree` and `0 < F.leadingCoeff`).
* `Papers.arxiv_2609_06309.hasAsymptoticDensity_ratioSet_zero`: `A_q(F)` has asymptotic natural
  density `0`.

## Source correspondence

* `main_XIV.tex`, Section 4 (`\label{sec:ratios}`,
  `\label{lem:sparse}`, `\label{eq:asymptote}`, Remark after Lemma 4).
-/

@[expose] public section

open Filter Polynomial
open scoped Topology

namespace Papers.arxiv_2609_06309

/-- The set `A_q(F) = {a ∈ ℤ_{>0} : ∃ b ∈ ℤ_{>0}, b < a, F(b) = q F(a)}`. -/
def ratioSet (F : ℝ[X]) (q : ℝ) : Set ℕ :=
  {a : ℕ | 0 < a ∧ ∃ b : ℕ, 0 < b ∧ b < a ∧ F.eval (b : ℝ) = q * F.eval (a : ℝ)}

/-- Unfolding lemma for `ratioSet`. -/
lemma mem_ratioSet {F : ℝ[X]} {q : ℝ} {a : ℕ} :
    a ∈ ratioSet F q ↔
      0 < a ∧ ∃ b : ℕ, 0 < b ∧ b < a ∧ F.eval (b : ℝ) = q * F.eval (a : ℝ) :=
  Iff.rfl

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha _ => simp [Finset.sum_insert ha]

private lemma poly_tendsto_atTop {P : ℝ[X]} (hdeg : 0 < P.natDegree) (hlc : 0 < P.leadingCoeff) :
    Tendsto (fun x : ℝ ↦ P.eval x) atTop atTop := by
  have h1 : (1 : ℝ[X]).degree < P.degree := by
    rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree (by rintro rfl; simp at hdeg)]
    exact Nat.cast_pos.mpr hdeg
  have hpos : 0 < P.leadingCoeff / (1 : ℝ[X]).leadingCoeff := by simpa using hlc
  simpa using Polynomial.div_tendsto_atTop_of_degree_gt' h1 hpos

private lemma coeff_linear_pow_top (α γ : ℝ) (i : ℕ) :
    ((C α * X + C γ) ^ i).coeff i = α ^ i := by
  induction i with
  | zero => simp
  | succ m ih =>
    have hdeg_le : ((C α * X + C γ) ^ m).natDegree ≤ m := by compute_degree!
    rw [pow_succ, mul_add, Polynomial.coeff_add, ← mul_assoc, Polynomial.coeff_mul_X,
      Polynomial.coeff_mul_C, Polynomial.coeff_mul_C, ih]
    have hzero : ((C α * X + C γ) ^ m).coeff (m + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hzero]
    ring

private lemma coeff_linear_pow_sub_one (α γ : ℝ) (d : ℕ) (hd : 1 ≤ d) :
    ((C α * X + C γ) ^ d).coeff (d - 1) = (d : ℝ) * α ^ (d - 1) * γ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  simp only [Nat.succ_sub_one]
  induction m with
  | zero => simp
  | succ k ih =>
    have hdeg_le : ((C α * X + C γ) ^ (k + 1)).natDegree ≤ k + 1 := by compute_degree!
    rw [pow_succ, mul_add, Polynomial.coeff_add, ← mul_assoc, Polynomial.coeff_mul_X,
      Polynomial.coeff_mul_C, Polynomial.coeff_mul_C, ih (by omega), coeff_linear_pow_top]
    push_cast
    ring

private lemma coeff_comp_linear_of_gt {F : ℝ[X]} {k : ℕ} (hk : F.natDegree < k) (α γ : ℝ) :
    (F.comp (C α * X + C γ)).coeff k = 0 := by
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  have hdeg_le :
      (F.comp (C α * X + C γ)).natDegree ≤ F.natDegree * (C α * X + C γ).natDegree :=
    Polynomial.natDegree_comp_le
  have hlin : (C α * X + C γ).natDegree ≤ 1 := by compute_degree!
  nlinarith

private lemma coeff_comp_linear_top (F : ℝ[X]) (α γ : ℝ) :
    (F.comp (C α * X + C γ)).coeff F.natDegree = F.leadingCoeff * α ^ F.natDegree := by
  let d := F.natDegree
  have hcomp : F.comp (C α * X + C γ) =
      (∑ i ∈ Finset.range (d + 1), monomial i (F.coeff i)).comp (C α * X + C γ) :=
    congrArg (fun P : ℝ[X] ↦ P.comp (C α * X + C γ)) F.as_sum_range
  rw [hcomp, Polynomial.sum_comp, coeff_finset_sum]
  rw [Finset.sum_eq_single d]
  · simp only [Polynomial.monomial_comp, Polynomial.coeff_C_mul]
    dsimp [d]
    rw [coeff_linear_pow_top, Polynomial.leadingCoeff]
  · intro i hi hid
    rw [Finset.mem_range] at hi
    simp only [Polynomial.monomial_comp, Polynomial.coeff_C_mul]
    have hzero : ((C α * X + C γ) ^ i).coeff d = 0 := by
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hdeg_i : ((C α * X + C γ) ^ i).natDegree ≤ i := by compute_degree!
      omega
    rw [hzero, mul_zero]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self d))).elim

private lemma coeff_comp_linear_sub_one {F : ℝ[X]} (hd : 2 ≤ F.natDegree) (α γ : ℝ) :
    (F.comp (C α * X + C γ)).coeff (F.natDegree - 1) =
      F.leadingCoeff * (F.natDegree : ℝ) * α ^ (F.natDegree - 1) * γ +
        F.coeff (F.natDegree - 1) * α ^ (F.natDegree - 1) := by
  let d := F.natDegree
  have hcomp : F.comp (C α * X + C γ) =
      (∑ i ∈ Finset.range (d + 1), monomial i (F.coeff i)).comp (C α * X + C γ) :=
    congrArg (fun P : ℝ[X] ↦ P.comp (C α * X + C γ)) F.as_sum_range
  rw [hcomp, Polynomial.sum_comp, coeff_finset_sum]
  have hd_mem : d ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
  have hd1_mem : d - 1 ∈ (Finset.range (d + 1)).erase d :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  rw [← Finset.add_sum_erase _ _ hd_mem, ← Finset.add_sum_erase _ _ hd1_mem]
  have hsum0 : ∑ x ∈ ((Finset.range (d + 1)).erase d).erase (d - 1),
      ((monomial x (F.coeff x)).comp (C α * X + C γ)).coeff (d - 1) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_range] at hi
    rcases hi with ⟨hid1, hid, hi⟩
    simp only [Polynomial.monomial_comp, Polynomial.coeff_C_mul]
    have hzero : ((C α * X + C γ) ^ i).coeff (d - 1) = 0 := by
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hdeg_i : ((C α * X + C γ) ^ i).natDegree ≤ i := by compute_degree!
      omega
    rw [hzero, mul_zero]
  rw [hsum0, add_zero]
  simp only [Polynomial.monomial_comp, Polynomial.coeff_C_mul]
  dsimp [d]
  rw [coeff_linear_pow_sub_one α γ F.natDegree (by omega), coeff_linear_pow_top,
    Polynomial.leadingCoeff]
  ring

private lemma exists_strictMonoOn_Ici {F : ℝ[X]} (hd : 2 ≤ F.natDegree)
    (hlc : 0 < F.leadingCoeff) :
    ∃ B : ℝ, 1 ≤ B ∧ StrictMonoOn F.eval (Set.Ici B) := by
  have hd_deg : 0 < F.derivative.natDegree := by
    rw [Polynomial.natDegree_derivative]
    omega
  have hd_lc : 0 < F.derivative.leadingCoeff := by
    rw [Polynomial.leadingCoeff_derivative]
    have hd_cast : (0 : ℝ) < (F.natDegree : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp ((poly_tendsto_atTop hd_deg hd_lc).eventually_gt_atTop 0)
  let B : ℝ := max 1 B₀
  refine ⟨B, le_max_left _ _, ?_⟩
  refine strictMonoOn_of_deriv_pos (convex_Ici B) F.continuous.continuousOn fun x hx ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hx
  rw [Polynomial.deriv]
  exact hB₀ x (le_trans (le_max_right _ _) hx.le)

private lemma asymptotic_linear_approx {F : ℝ[X]} (hd : 2 ≤ F.natDegree)
    (hlc : 0 < F.leadingCoeff) {q : ℝ} (hq0 : 0 < q) :
    let d := F.natDegree
    let α := q ^ (1 / (d : ℝ))
    let β := F.coeff (d - 1) * (α - 1) / ((d : ℝ) * F.leadingCoeff)
    ∀ η : ℝ, 0 < η → ∃ a₀ : ℕ, 1 ≤ a₀ ∧ ∀ a b : ℕ,
      a₀ < a → 0 < b → b < a → F.eval (b : ℝ) = q * F.eval (a : ℝ) →
        |(b : ℝ) - α * (a : ℝ) - β| < η := by
  intro d α β η hη
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hq0 _
  have hα_pow : α ^ d = q := by
    dsimp [α]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le, one_div, inv_mul_cancel₀ hd_pos.ne',
      Real.rpow_one]
  have hcoeff_formula : ∀ (γ : ℝ), γ ≠ β →
      let P := F.comp (C α * X + C γ) - C q * F
      P.natDegree = d - 1 ∧
        P.leadingCoeff = F.leadingCoeff * (d : ℝ) * α ^ (d - 1) * (γ - β) := by
    intro γ hγ P
    have hgt : ∀ k : ℕ, d - 1 < k → P.coeff k = 0 := by
      intro k hk
      by_cases hkd : k = d
      · subst hkd
        simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        rw [coeff_comp_linear_top, Polynomial.leadingCoeff]
        dsimp [d]
        rw [hα_pow]
        ring
      · have hgt_d : d < k := by omega
        simp [P, coeff_comp_linear_of_gt hgt_d,
          Polynomial.coeff_eq_zero_of_natDegree_lt hgt_d]
    have hsub1 : P.coeff (d - 1) = F.leadingCoeff * (d : ℝ) * α ^ (d - 1) * (γ - β) := by
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      dsimp [d]
      rw [coeff_comp_linear_sub_one hd α γ]
      have hq_split : q = α ^ (d - 1) * α := by
        rw [← hα_pow, ← pow_succ]
        congr 1
        omega
      have hβ_cancel : F.leadingCoeff * (d : ℝ) * β = F.coeff (d - 1) * (α - 1) := by
        dsimp [β]
        field_simp [hlc.ne', hd_pos.ne']
      rw [hq_split]
      calc F.leadingCoeff * (F.natDegree : ℝ) * α ^ (F.natDegree - 1) * γ +
            F.coeff (F.natDegree - 1) * α ^ (F.natDegree - 1) -
            α ^ (d - 1) * α * F.coeff (d - 1)
          = α ^ (d - 1) * (F.leadingCoeff * (d : ℝ) * γ - F.coeff (d - 1) * (α - 1)) := by
              dsimp [d]
              ring
        _ = α ^ (d - 1) * (F.leadingCoeff * (d : ℝ) * γ - F.leadingCoeff * (d : ℝ) * β) := by
              rw [hβ_cancel]
        _ = F.leadingCoeff * (d : ℝ) * α ^ (d - 1) * (γ - β) := by ring
    have hne0 : P.coeff (d - 1) ≠ 0 := by
      rw [hsub1]
      exact mul_ne_zero (by positivity) (sub_ne_zero.mpr hγ)
    have hdegP : P.natDegree = d - 1 :=
      Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
        (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hgt) hne0
    exact ⟨hdegP, by rw [Polynomial.leadingCoeff, hdegP, hsub1]⟩
  let Pplus := F.comp (C α * X + C (β + η)) - C q * F
  let Pminus := C q * F - F.comp (C α * X + C (β - η))
  have hPplus_spec := hcoeff_formula (β + η) (by linarith)
  have hPminus_spec := hcoeff_formula (β - η) (by linarith)
  have hPplus_pos : ∀ᶠ x : ℝ in atTop, 0 < Pplus.eval x := by
    refine (poly_tendsto_atTop
      (by rw [hPplus_spec.1]; omega : 0 < Pplus.natDegree) ?_).eventually_gt_atTop 0
    rw [hPplus_spec.2]
    have : β + η - β = η := by ring
    rw [this]
    positivity
  have hPminus_pos : ∀ᶠ x : ℝ in atTop, 0 < Pminus.eval x := by
    have hneg : Pminus = -(F.comp (C α * X + C (β - η)) - C q * F) := by
      dsimp [Pminus]
      ring
    have hdegM : Pminus.natDegree = d - 1 := by
      rw [hneg, Polynomial.natDegree_neg]
      exact hPminus_spec.1
    refine (poly_tendsto_atTop
      (by rw [hdegM]; omega : 0 < Pminus.natDegree) ?_).eventually_gt_atTop 0
    rw [hneg, Polynomial.leadingCoeff_neg, hPminus_spec.2]
    have : β - η - β = -η := by ring
    rw [this]
    nlinarith [show 0 < F.leadingCoeff * (d : ℝ) * α ^ (d - 1) by positivity]
  obtain ⟨B, hB1, hmono⟩ := exists_strictMonoOn_Ici hd hlc
  let Bnat := Nat.ceil B
  have hBnat_pos : 1 ≤ Bnat := Nat.one_le_ceil_iff.mpr (by linarith)
  let M_small : ℝ := (Finset.Icc 1 Bnat).sup'
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hBnat_pos⟩⟩ fun j ↦ F.eval (j : ℝ)
  have hF_tendsto : Tendsto (fun x : ℝ ↦ F.eval x) atTop atTop :=
    poly_tendsto_atTop (by omega) hlc
  have hqF_gt : ∀ᶠ x : ℝ in atTop, M_small < q * F.eval x := by
    have hdiv : ∀ᶠ x : ℝ in atTop, M_small / q < F.eval x :=
      hF_tendsto.eventually_gt_atTop (M_small / q)
    refine hdiv.mono fun x hx ↦ ?_
    rw [mul_comm q]
    exact (div_lt_iff₀ hq0).mp hx
  have harg_ge : ∀ᶠ x : ℝ in atTop, B ≤ α * x + β - η := by
    have hlin : Tendsto (fun x : ℝ ↦ α * x + β - η) atTop atTop :=
      Tendsto.atTop_add (Tendsto.atTop_add
        (Tendsto.const_mul_atTop hα_pos tendsto_id) tendsto_const_nhds) tendsto_const_nhds
    exact hlin.eventually_ge_atTop B
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    (hPplus_pos.and (hPminus_pos.and (hqF_gt.and harg_ge)))
  let a₀ : ℕ := max 1 (Nat.ceil X₀ + 1)
  refine ⟨a₀, le_max_left _ _, fun a b ha hb0 hba hrel ↦ ?_⟩
  have ha_ge_X₀ : X₀ ≤ (a : ℝ) := by
    have h1 : X₀ ≤ (Nat.ceil X₀ : ℝ) := Nat.le_ceil X₀
    have h2 : (Nat.ceil X₀ + 1 : ℕ) ≤ a := (lt_of_le_of_lt (le_max_right _ _) ha).le
    have h3 : ((Nat.ceil X₀ + 1 : ℕ) : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr h2
    push_cast at h3
    linarith
  rcases hX₀ (a : ℝ) ha_ge_X₀ with ⟨hp_plus, hp_minus, hqF_a, harg_B⟩
  have hlt_plus : q * F.eval (a : ℝ) < F.eval (α * (a : ℝ) + β + η) := by
    have : 0 < F.eval (α * (a : ℝ) + β + η) - q * F.eval (a : ℝ) := by
      simpa [Pplus, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, add_assoc] using hp_plus
    linarith
  have hlt_minus : F.eval (α * (a : ℝ) + β - η) < q * F.eval (a : ℝ) := by
    have : 0 < q * F.eval (a : ℝ) - F.eval (α * (a : ℝ) + β - η) := by
      simpa [Pminus, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, add_sub_assoc] using hp_minus
    linarith
  have hb_gt_Bnat : Bnat < b := by
    by_contra hb_le
    push Not at hb_le
    have hmem : b ∈ Finset.Icc 1 Bnat := Finset.mem_Icc.mpr ⟨hb0, hb_le⟩
    have hFb_le : F.eval (b : ℝ) ≤ M_small := by
      exact Finset.le_sup' (fun j : ℕ ↦ F.eval (j : ℝ)) hmem
    linarith
  have hb_ge_B : B ≤ (b : ℝ) := by
    have h1 : B ≤ (Bnat : ℝ) := Nat.le_ceil B
    have h2 : (Bnat : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hb_gt_Bnat
    linarith
  have harg_plus_B : B ≤ α * (a : ℝ) + β + η := by linarith
  have hlo : α * (a : ℝ) + β - η < (b : ℝ) := by
    by_contra hnot
    push Not at hnot
    have hle := hmono.monotoneOn (Set.mem_Ici.mpr hb_ge_B) (Set.mem_Ici.mpr harg_B) hnot
    linarith
  have hhi : (b : ℝ) < α * (a : ℝ) + β + η := by
    by_contra hnot
    push Not at hnot
    have hle := hmono.monotoneOn (Set.mem_Ici.mpr harg_plus_B) (Set.mem_Ici.mpr hb_ge_B) hnot
    linarith
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma abs_sub_round_le (x : ℝ) (k : ℤ) : |x - round x| ≤ |x - (k : ℝ)| := by
  by_cases h : |x - (k : ℝ)| < 1 / 2
  · have hr0 : round (x - (k : ℝ)) = 0 := by
      have h1 : |(round (x - (k : ℝ)) : ℝ)| < 1 := by
        calc |(round (x - (k : ℝ)) : ℝ)|
            = |(x - (k : ℝ)) - ((x - (k : ℝ)) - (round (x - (k : ℝ)) : ℝ))| := by ring_nf
          _ ≤ |x - (k : ℝ)| + |(x - (k : ℝ)) - (round (x - (k : ℝ)) : ℝ)| := abs_sub _ _
          _ < 1 / 2 + 1 / 2 := add_lt_add_of_lt_of_le h (abs_sub_round _)
          _ = 1 := by norm_num
      by_contra hnz
      have hge1 : (1 : ℝ) ≤ |(round (x - (k : ℝ)) : ℝ)| := by exact_mod_cast Int.one_le_abs hnz
      linarith
    rw [round_sub_intCast] at hr0
    have hrk : round x = k := sub_eq_zero.mp hr0
    rw [hrk]
  · exact (abs_sub_round x).trans (not_lt.mp h)

/-- Irrational-ratio case of `lem:sparse`: for `F ∈ ℝ[X]` of degree at least `2` with positive
leading coefficient and `q > 0` such that `q^(1 / deg F)` is irrational, `A_q(F)` has asymptotic
natural density `0` (without requiring two distinct complex roots). -/
theorem hasAsymptoticDensity_ratioSet_zero_of_irrational {F : ℝ[X]}
    (hd : 2 ≤ F.natDegree) (hlc : 0 < F.leadingCoeff) {q : ℝ} (hq0 : 0 < q)
    (hirr : Irrational (q ^ (1 / (F.natDegree : ℝ)))) :
    ProbabilityTheory.HasAsymptoticDensity (ratioSet F q) 0 := by
  classical
  apply ProbabilityTheory.hasAsymptoticDensity_zero_of_upper_eq_zero
  refine le_antisymm ?_ (Dynamics.upperNaturalDensity_nonneg _)
  by_contra hpos
  push Not at hpos
  let u := Dynamics.upperNaturalDensity (ratioSet F q)
  let L : ℕ := max 1 (Nat.ceil (1 / u) + 1)
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL_lt : 1 / ((L : ℝ) + 1) < u := by
    have h1 : 1 / u ≤ (Nat.ceil (1 / u) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (1 / u) + 1 : ℕ) ≤ L := le_max_right _ _
    have h3 : ((Nat.ceil (1 / u) + 1 : ℕ) : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr h2
    push_cast at h3
    have hL_gt : 1 / u < (L : ℝ) + 1 := by linarith
    exact (div_lt_comm₀ hpos (by positivity)).mp hL_gt
  let d := F.natDegree
  let α := q ^ (1 / (d : ℝ))
  let β := F.coeff (d - 1) * (α - 1) / ((d : ℝ) * F.leadingCoeff)
  let distFin : Finset ℝ := (Finset.Icc 1 L).image fun j : ℕ ↦ |(j : ℝ) * α - round ((j : ℝ) * α)|
  have hne_dist : distFin.Nonempty :=
    ⟨|(1 : ℝ) * α - round ((1 : ℝ) * α)|,
      Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL1⟩, by simp⟩⟩
  let δ := distFin.min' hne_dist
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_min'_iff]
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    rw [Finset.mem_Icc] at hj
    have hj_irr : Irrational ((j : ℝ) * α) :=
      irrational_natCast_mul_iff.mpr ⟨by omega, hirr⟩
    exact abs_pos.mpr
      (sub_ne_zero.mpr fun h ↦ hj_irr ⟨round ((j : ℝ) * α), by exact_mod_cast h.symm⟩)
  obtain ⟨a₀, ha₀1, hasymp⟩ := asymptotic_linear_approx hd hlc hq0 (δ / 3) (by positivity)
  have hblock : ∀ m : ℕ,
      ((Finset.Icc (a₀ + 1 + m * (L + 1)) (a₀ + (m + 1) * (L + 1))).filter
        fun a ↦ a ∈ ratioSet F q).card ≤ 1 := by
    intro m
    rw [Finset.card_le_one]
    have hlt_aux : ∀ a a' b b' : ℕ,
        a₀ + 1 + m * (L + 1) ≤ a → a ≤ a₀ + (m + 1) * (L + 1) →
        a₀ + 1 + m * (L + 1) ≤ a' → a' ≤ a₀ + (m + 1) * (L + 1) →
        a < a' → 0 < b → b < a → F.eval (b : ℝ) = q * F.eval (a : ℝ) →
        0 < b' → b' < a' → F.eval (b' : ℝ) = q * F.eval (a' : ℝ) → False := by
      intro a a' b b' ha_lo ha_hi ha'_lo ha'_hi hlt hb0 hba hrel hb'0 hb'a' hrel'
      let j := a' - a
      have hmul : (m + 1) * (L + 1) = m * (L + 1) + L + 1 := by ring
      have hj_mem : j ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hδ_le : δ ≤ |(j : ℝ) * α - round ((j : ℝ) * α)| :=
        Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j, hj_mem, rfl⟩)
      have h1 := hasymp a b (by omega) hb0 hba hrel
      have h2 := hasymp a' b' (by omega) hb'0 hb'a' hrel'
      have hjR : (j : ℝ) = (a' : ℝ) - (a : ℝ) := Nat.cast_sub hlt.le
      have hround_le : |(j : ℝ) * α - round ((j : ℝ) * α)| ≤
          |(j : ℝ) * α - ((b' : ℤ) - (b : ℤ) : ℤ)| :=
        abs_sub_round_le ((j : ℝ) * α) ((b' : ℤ) - (b : ℤ))
      have hdiff_eq : (j : ℝ) * α - ((b' : ℤ) - (b : ℤ) : ℤ) =
          ((b : ℝ) - α * (a : ℝ) - β) - ((b' : ℝ) - α * (a' : ℝ) - β) := by
        rw [hjR]
        push_cast
        ring
      have habs_lt : |(j : ℝ) * α - ((b' : ℤ) - (b : ℤ) : ℤ)| < δ := by
        rw [hdiff_eq]
        calc |((b : ℝ) - α * (a : ℝ) - β) - ((b' : ℝ) - α * (a' : ℝ) - β)|
            ≤ |(b : ℝ) - α * (a : ℝ) - β| + |(b' : ℝ) - α * (a' : ℝ) - β| := abs_sub _ _
          _ < δ / 3 + δ / 3 := add_lt_add h1 h2
          _ < δ := by linarith
      linarith
    intro a ha a' ha'
    rw [Finset.mem_filter, Finset.mem_Icc] at ha ha'
    rcases ha with ⟨⟨ha_lo, ha_hi⟩, _, b, hb0, hba, hrel⟩
    rcases ha' with ⟨⟨ha'_lo, ha'_hi⟩, _, b', hb'0, hb'a', hrel'⟩
    rcases lt_trichotomy a a' with hlt | rfl | hgt
    · exact (hlt_aux a a' b b' ha_lo ha_hi ha'_lo ha'_hi hlt hb0 hba hrel hb'0 hb'a' hrel').elim
    · rfl
    · exact (hlt_aux a' a b' b ha'_lo ha'_hi ha_lo ha_hi hgt hb'0 hb'a' hrel' hb0 hba hrel).elim
  have hprefix_bound : ∀ N : ℕ, 1 ≤ N →
      (Dynamics.prefixCardIcc (ratioSet F q) N : ℝ) / (N : ℝ) ≤
        ((a₀ + 1 : ℝ) / (N : ℝ)) + 1 / ((L : ℝ) + 1) := by
    intro N hN1
    let Q := N / (L + 1) + 1
    have hsub : (Finset.Icc 1 N).filter (fun a ↦ a ∈ ratioSet F q) ⊆
        Finset.Icc 1 a₀ ∪
          (Finset.range Q).biUnion fun m ↦
            (Finset.Icc (a₀ + 1 + m * (L + 1)) (a₀ + (m + 1) * (L + 1))).filter
              fun a ↦ a ∈ ratioSet F q := by
      intro a ha
      rw [Finset.mem_filter, Finset.mem_Icc] at ha
      rcases ha with ⟨⟨ha1, haN⟩, ha_ratio⟩
      rw [Finset.mem_union]
      by_cases ha_le : a ≤ a₀
      · exact Or.inl (Finset.mem_Icc.mpr ⟨ha1, ha_le⟩)
      · push Not at ha_le
        refine Or.inr (Finset.mem_biUnion.mpr ⟨(a - (a₀ + 1)) / (L + 1), ?_, ?_⟩)
        · rw [Finset.mem_range]
          have : (a - (a₀ + 1)) / (L + 1) ≤ N / (L + 1) := Nat.div_le_div_right (by omega)
          omega
        · rw [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨?_, ?_⟩, ha_ratio⟩
          · have := Nat.div_mul_le_self (a - (a₀ + 1)) (L + 1)
            omega
          · have hdm := Nat.div_add_mod (a - (a₀ + 1)) (L + 1)
            rw [mul_comm (L + 1)] at hdm
            have hrem := Nat.mod_lt (a - (a₀ + 1)) (by omega : 0 < L + 1)
            have hmul : ((a - (a₀ + 1)) / (L + 1) + 1) * (L + 1) =
                ((a - (a₀ + 1)) / (L + 1)) * (L + 1) + (L + 1) := by ring
            omega
    have hcard_le : Dynamics.prefixCardIcc (ratioSet F q) N ≤ a₀ + Q := by
      rw [Dynamics.prefixCardIcc_eq_card_filter]
      calc ((Finset.Icc 1 N).filter (fun a ↦ a ∈ ratioSet F q)).card
          ≤ (Finset.Icc 1 a₀ ∪
              (Finset.range Q).biUnion fun m ↦
                (Finset.Icc (a₀ + 1 + m * (L + 1)) (a₀ + (m + 1) * (L + 1))).filter
                  fun a ↦ a ∈ ratioSet F q).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 a₀).card +
              ((Finset.range Q).biUnion fun m ↦
                (Finset.Icc (a₀ + 1 + m * (L + 1)) (a₀ + (m + 1) * (L + 1))).filter
                  fun a ↦ a ∈ ratioSet F q).card := Finset.card_union_le _ _
        _ ≤ a₀ + ∑ _m ∈ Finset.range Q, 1 := by
              have h1 : (Finset.Icc 1 a₀).card ≤ a₀ := by simp
              have h2 : ((Finset.range Q).biUnion fun m ↦
                  (Finset.Icc (a₀ + 1 + m * (L + 1)) (a₀ + (m + 1) * (L + 1))).filter
                    fun a ↦ a ∈ ratioSet F q).card ≤ ∑ _m ∈ Finset.range Q, 1 :=
                le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun m _ ↦ hblock m)
              omega
        _ = a₀ + Q := by simp
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hQ_cast : (Q : ℝ) ≤ (N : ℝ) / ((L : ℝ) + 1) + 1 := by
      dsimp [Q]
      push_cast
      have hdiv : ((N / (L + 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((L + 1 : ℕ) : ℝ) := Nat.cast_div_le
      push_cast at hdiv
      linarith
    calc (Dynamics.prefixCardIcc (ratioSet F q) N : ℝ) / (N : ℝ)
        ≤ ((a₀ + Q : ℕ) : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) hN_pos.le
      _ = ((a₀ : ℝ) + (Q : ℝ)) / (N : ℝ) := by push_cast; rfl
      _ ≤ ((a₀ : ℝ) + ((N : ℝ) / ((L : ℝ) + 1) + 1)) / (N : ℝ) := by gcongr
      _ = ((a₀ + 1 : ℝ) / (N : ℝ)) + 1 / ((L : ℝ) + 1) := by
          have hL0 : (L : ℝ) + 1 ≠ 0 := by positivity
          field_simp
          ring
  have hlim_bound : Tendsto (fun N : ℕ ↦ ((a₀ + 1 : ℝ) / (N : ℝ)) + 1 / ((L : ℝ) + 1))
      atTop (𝓝 (1 / ((L : ℝ) + 1))) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat ((a₀ + 1 : ℝ))).add tendsto_const_nhds
  have hu_le : u ≤ 1 / ((L : ℝ) + 1) :=
    Dynamics.upperNaturalDensity_le_of_eventually_le_limsup
      hlim_bound.isBoundedUnder_le hlim_bound.limsup_eq.le
      ((eventually_ge_atTop 1).mono hprefix_bound)
  linarith

private lemma hasAsymptoticDensity_ratioSet_zero_of_not_irrational {F : ℝ[X]}
    (hlc : 0 < F.leadingCoeff)
    (hroots : 2 ≤ (F.map Complex.ofRealHom).roots.toFinset.card)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hnot_irr : ¬ Irrational (q ^ (1 / (F.natDegree : ℝ)))) :
    ProbabilityTheory.HasAsymptoticDensity (ratioSet F q) 0 := by
  by_cases hfin : (ratioSet F q).Finite
  · exact hfin.hasAsymptoticDensity_zero
  · exfalso
    have hinf : (ratioSet F q).Infinite := hfin
    let FC : ℂ[X] := F.map Complex.ofRealHom
    have hF0 : F ≠ 0 := by rintro rfl; simp at hlc
    have hFC0 : FC ≠ 0 := Polynomial.map_ne_zero hF0
    have hFCdeg : FC.natDegree = F.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective F
    have hd : 2 ≤ F.natDegree := by
      have h1 : 2 ≤ FC.roots.card :=
        le_trans hroots (Multiset.toFinset_card_le _)
      have h2 : FC.roots.card ≤ FC.natDegree := Polynomial.card_roots' FC
      omega
    let d := F.natDegree
    let α := q ^ (1 / (d : ℝ))
    let β := F.coeff (d - 1) * (α - 1) / ((d : ℝ) * F.leadingCoeff)
    have hα_pos : 0 < α := Real.rpow_pos_of_pos hq0 _
    have hα_lt_one : α < 1 := Real.rpow_lt_one hq0.le hq1 (by positivity)
    obtain ⟨r, hr⟩ : ∃ r : ℚ, (r : ℝ) = α := by
      simpa [Irrational, Set.mem_range, α] using hnot_irr
    let D : ℕ := r.den
    have hD_pos : 0 < D := r.pos
    have hD_real : (D : ℝ) * α = (r.num : ℝ) := by
      rw [← hr]
      exact_mod_cast r.den_mul_eq_num
    obtain ⟨a₀, _, hasymp0⟩ := asymptotic_linear_approx hd hlc hq0
      (1 / (3 * (D : ℝ))) (by positivity)
    obtain ⟨a₁, ha₁_mem, ha₁_gt⟩ := hinf.exists_gt a₀
    rcases ha₁_mem with ⟨_, b₁, hb₁0, hb₁a₁, hrel₁⟩
    let m : ℤ := (D : ℤ) * (b₁ : ℤ) - r.num * (a₁ : ℤ)
    have hm1_diff : (m : ℝ) - (D : ℝ) * β = (D : ℝ) * ((b₁ : ℝ) - α * (a₁ : ℝ) - β) := by
      dsimp [m]
      push_cast
      rw [← hD_real]
      ring
    have h1 := hasymp0 a₁ b₁ ha₁_gt hb₁0 hb₁a₁ hrel₁
    have hm_approx : ∀ a b : ℕ, a₀ < a → 0 < b → b < a →
        F.eval (b : ℝ) = q * F.eval (a : ℝ) →
          (D : ℤ) * (b : ℤ) - r.num * (a : ℤ) = m ∧ (b : ℝ) = α * (a : ℝ) + β := by
      intro a b ha_gt hb0 hba hrel
      have h2 := hasymp0 a b ha_gt hb0 hba hrel
      have hm2_diff : (D : ℝ) * (b : ℝ) - (r.num : ℝ) * (a : ℝ) - (D : ℝ) * β =
          (D : ℝ) * ((b : ℝ) - α * (a : ℝ) - β) := by
        rw [← hD_real]
        ring
      have hdiff_int : |(((D : ℤ) * (b : ℤ) - r.num * (a : ℤ) - m : ℤ) : ℝ)| < 1 := by
        push_cast
        have hsplit : (D : ℝ) * (b : ℝ) - (r.num : ℝ) * (a : ℝ) - (m : ℝ) =
            ((D : ℝ) * (b : ℝ) - (r.num : ℝ) * (a : ℝ) - (D : ℝ) * β) -
              ((m : ℝ) - (D : ℝ) * β) := by ring
        rw [hsplit, hm2_diff, hm1_diff, ← mul_sub, abs_mul, abs_of_pos (Nat.cast_pos.mpr hD_pos)]
        calc (D : ℝ) * |((b : ℝ) - α * (a : ℝ) - β) - ((b₁ : ℝ) - α * (a₁ : ℝ) - β)|
            ≤ (D : ℝ) * (|(b : ℝ) - α * (a : ℝ) - β| + |(b₁ : ℝ) - α * (a₁ : ℝ) - β|) :=
              mul_le_mul_of_nonneg_left (abs_sub _ _) (Nat.cast_nonneg D)
          _ < (D : ℝ) * (1 / (3 * (D : ℝ)) + 1 / (3 * (D : ℝ))) :=
              mul_lt_mul_of_pos_left (add_lt_add h2 h1) (Nat.cast_pos.mpr hD_pos)
          _ = 2 / 3 := by field_simp [show (D : ℝ) ≠ 0 by positivity]; ring
          _ < 1 := by norm_num
      have hm_eq : (D : ℤ) * (b : ℤ) - r.num * (a : ℤ) = m := by
        have hzero : ((D : ℤ) * (b : ℤ) - r.num * (a : ℤ) - m) = 0 := by
          by_contra hnz
          have hge1 : (1 : ℝ) ≤ |(((D : ℤ) * (b : ℤ) - r.num * (a : ℤ) - m : ℤ) : ℝ)| := by
            exact_mod_cast Int.one_le_abs hnz
          linarith
        omega
      have hm_eq_Dβ : (m : ℝ) = (D : ℝ) * β := by
        refine eq_of_abs_sub_lt_all fun ε hε ↦ ?_
        obtain ⟨a', _, hasymp'⟩ := asymptotic_linear_approx hd hlc hq0
          (ε / (D : ℝ)) (div_pos hε (Nat.cast_pos.mpr hD_pos))
        obtain ⟨a₂, ha₂_mem, ha₂_gt⟩ := hinf.exists_gt (max a₀ a')
        rcases ha₂_mem with ⟨_, b₂, hb₂0, hb₂a₂, hrel₂⟩
        have h2' := hasymp' a₂ b₂ (lt_of_le_of_lt (le_max_right _ _) ha₂_gt) hb₂0 hb₂a₂ hrel₂
        have h2₀ := hasymp0 a₂ b₂ (lt_of_le_of_lt (le_max_left _ _) ha₂_gt) hb₂0 hb₂a₂ hrel₂
        have hm2'_diff : (D : ℝ) * (b₂ : ℝ) - (r.num : ℝ) * (a₂ : ℝ) - (D : ℝ) * β =
            (D : ℝ) * ((b₂ : ℝ) - α * (a₂ : ℝ) - β) := by
          rw [← hD_real]
          ring
        have hdiff2 : |(((D : ℤ) * (b₂ : ℤ) - r.num * (a₂ : ℤ) - m : ℤ) : ℝ)| < 1 := by
          push_cast
          have hsplit : (D : ℝ) * (b₂ : ℝ) - (r.num : ℝ) * (a₂ : ℝ) - (m : ℝ) =
              ((D : ℝ) * (b₂ : ℝ) - (r.num : ℝ) * (a₂ : ℝ) - (D : ℝ) * β) -
                ((m : ℝ) - (D : ℝ) * β) := by ring
          rw [hsplit, hm2'_diff, hm1_diff, ← mul_sub, abs_mul, abs_of_pos (Nat.cast_pos.mpr hD_pos)]
          calc (D : ℝ) * |((b₂ : ℝ) - α * (a₂ : ℝ) - β) - ((b₁ : ℝ) - α * (a₁ : ℝ) - β)|
              ≤ (D : ℝ) * (|(b₂ : ℝ) - α * (a₂ : ℝ) - β| + |(b₁ : ℝ) - α * (a₁ : ℝ) - β|) :=
                mul_le_mul_of_nonneg_left (abs_sub _ _) (Nat.cast_nonneg D)
            _ < (D : ℝ) * (1 / (3 * (D : ℝ)) + 1 / (3 * (D : ℝ))) :=
                mul_lt_mul_of_pos_left (add_lt_add h2₀ h1) (Nat.cast_pos.mpr hD_pos)
            _ = 2 / 3 := by field_simp [show (D : ℝ) ≠ 0 by positivity]; ring
            _ < 1 := by norm_num
        have hm2_eq : (D : ℤ) * (b₂ : ℤ) - r.num * (a₂ : ℤ) = m := by
          have hzero : ((D : ℤ) * (b₂ : ℤ) - r.num * (a₂ : ℤ) - m) = 0 := by
            by_contra hnz
            have hge1 : (1 : ℝ) ≤ |(((D : ℤ) * (b₂ : ℤ) - r.num * (a₂ : ℤ) - m : ℤ) : ℝ)| := by
              exact_mod_cast Int.one_le_abs hnz
            linarith
          omega
        have hm2_real : (m : ℝ) = (D : ℝ) * (b₂ : ℝ) - (r.num : ℝ) * (a₂ : ℝ) := by
          have := congrArg (Int.cast : ℤ → ℝ) hm2_eq
          push_cast at this
          exact this.symm
        rw [hm2_real, hm2'_diff, abs_mul, abs_of_pos (Nat.cast_pos.mpr hD_pos)]
        exact (lt_div_iff₀' (Nat.cast_pos.mpr hD_pos)).mp h2'
      refine ⟨hm_eq, ?_⟩
      have hD0 : (D : ℝ) ≠ 0 := by positivity
      apply mul_left_cancel₀ hD0
      have hmR : ((D : ℤ) * (b : ℤ) - r.num * (a : ℤ) : ℝ) = (m : ℝ) := by exact_mod_cast hm_eq
      push_cast at hmR
      rw [hm_eq_Dβ, ← hD_real] at hmR
      linarith
    let P₀ : ℝ[X] := F.comp (C α * X + C β) - C q * F
    have hP₀_zero : P₀ = 0 := by
      by_contra hP₀_ne
      have hinf_above : ({a : ℕ | a₀ < a ∧ a ∈ ratioSet F q}).Infinite := by
        have heq : {a : ℕ | a₀ < a ∧ a ∈ ratioSet F q} = ratioSet F q \ Set.Iic a₀ := by
          ext a
          simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_Iic, not_le]
          exact and_comm
        rw [heq]
        exact hinf.sdiff (Set.finite_Iic a₀)
      obtain ⟨S, hS_sub, hS_card⟩ := hinf_above.exists_subset_card_eq (P₀.natDegree + 1)
      let SR : Finset ℝ := S.image (fun a : ℕ ↦ (a : ℝ))
      have hSR_card : SR.card = P₀.natDegree + 1 := by
        rw [Finset.card_image_of_injective _ Nat.cast_injective, hS_card]
      have hSR_roots : ∀ x ∈ SR, x ∈ P₀.roots.toFinset := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨a, haS, rfl⟩
        rcases hS_sub haS with ⟨ha_gt, _, b', hb'0, hb'a', hrel'⟩
        have hb'_eq : (b' : ℝ) = α * (a : ℝ) + β :=
          (hm_approx a b' ha_gt hb'0 hb'a' hrel').2
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP₀_ne, Polynomial.IsRoot]
        simp only [P₀, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ← hb'_eq, hrel', sub_self]
      have hle_deg : SR.card ≤ P₀.natDegree := by
        calc SR.card ≤ P₀.roots.toFinset.card := Finset.card_le_card hSR_roots
          _ ≤ P₀.roots.card := Multiset.toFinset_card_le _
          _ ≤ P₀.natDegree := Polynomial.card_roots' P₀
      omega
    have hFC_inv : ∀ z : ℂ,
        FC.eval ((α : ℂ) * z + (β : ℂ)) = (q : ℂ) * FC.eval z := by
      intro z
      have hmap0 : P₀.map Complex.ofRealHom = 0 := by simp [hP₀_zero]
      have heval0 := congrArg (Polynomial.eval z) hmap0
      simp only [P₀, Polynomial.map_sub, Polynomial.map_comp, Polynomial.map_add,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Complex.ofRealHom_eq_coe,
        Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, sub_eq_zero] at heval0
      exact heval0
    let R : Finset ℂ := FC.roots.toFinset
    let T : ℂ → ℂ := fun z ↦ (α : ℂ) * z + (β : ℂ)
    have hT_maps : Set.MapsTo T (R : Set ℂ) (R : Set ℂ) := by
      intro z hz
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hFC0, Polynomial.IsRoot]
        at hz ⊢
      dsimp [T]
      rw [hFC_inv, hz, mul_zero]
    have hT_inj : Set.InjOn T (R : Set ℂ) := by
      intro z₁ _ z₂ _ hTeq
      dsimp [T] at hTeq
      have hαC0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
      exact mul_left_cancel₀ hαC0 (add_right_cancel hTeq)
    have hT_bij : Set.BijOn T (R : Set ℂ) (R : Set ℂ) :=
      (R.finite_toSet.injOn_iff_bijOn_of_mapsTo hT_maps).mp hT_inj
    have hT_image : T '' (R : Set ℂ) = (R : Set ℂ) := hT_bij.image_eq
    have hdist_T : ∀ z₁ z₂ : ℂ, dist (T z₁) (T z₂) = α * dist z₁ z₂ := by
      intro z₁ z₂
      dsimp [T]
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : ((α : ℂ) * z₁ + (β : ℂ)) - ((α : ℂ) * z₂ + (β : ℂ)) =
          (α : ℂ) * (z₁ - z₂) := by ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα_pos.le]
    have hdiam_eq : Metric.diam (R : Set ℂ) = α * Metric.diam (R : Set ℂ) := by
      have hle1 : Metric.diam (T '' (R : Set ℂ)) ≤ α * Metric.diam (R : Set ℂ) := by
        refine Metric.diam_le_of_forall_dist_le (mul_nonneg hα_pos.le Metric.diam_nonneg) ?_
        rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩
        rw [hdist_T]
        exact mul_le_mul_of_nonneg_left
          (Metric.dist_le_diam_of_mem R.finite_toSet.isBounded hz₁ hz₂) hα_pos.le
      have hle2 : Metric.diam (R : Set ℂ) ≤ α⁻¹ * Metric.diam (T '' (R : Set ℂ)) := by
        refine Metric.diam_le_of_forall_dist_le
          (mul_nonneg (inv_nonneg.mpr hα_pos.le) Metric.diam_nonneg) ?_
        intro z₁ hz₁ z₂ hz₂
        have h1 : dist z₁ z₂ = α⁻¹ * dist (T z₁) (T z₂) := by
          rw [hdist_T, inv_mul_cancel_left₀ hα_pos.ne']
        rw [h1]
        exact mul_le_mul_of_nonneg_left
          (Metric.dist_le_diam_of_mem (R.finite_toSet.image T).isBounded
            ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩)
          (inv_nonneg.mpr hα_pos.le)
      rw [hT_image] at hle1 hle2
      have hle2' : α * Metric.diam (R : Set ℂ) ≤ Metric.diam (R : Set ℂ) := by
        have := mul_le_mul_of_nonneg_left hle2 hα_pos.le
        rwa [mul_inv_cancel_left₀ hα_pos.ne'] at this
      exact le_antisymm hle1 hle2'
    have hdiam_zero : Metric.diam (R : Set ℂ) = 0 := by
      have hfac : (1 - α) * Metric.diam (R : Set ℂ) = 0 := by linarith
      exact (mul_eq_zero.mp hfac).resolve_left (by linarith)
    obtain ⟨z₁, hz₁, z₂, hz₂, hne⟩ := Finset.one_lt_card.mp hroots
    have hdist_pos : 0 < dist z₁ z₂ := dist_pos.mpr hne
    have hdist_le : dist z₁ z₂ ≤ Metric.diam (R : Set ℂ) :=
      Metric.dist_le_diam_of_mem R.finite_toSet.isBounded hz₁ hz₂
    linarith

/-- **Sparsity of fixed ratios (`lem:sparse`)**: For every `F ∈ ℝ[X]` with positive leading
coefficient and at least two distinct complex roots, and every `q ∈ (0, 1)`, the set
`A_q(F) = {a ∈ ℤ_{>0} : ∃ b ∈ ℤ_{>0}, b < a, F(b) = q F(a)}` has asymptotic natural density
`0`. -/
theorem hasAsymptoticDensity_ratioSet_zero {F : ℝ[X]} (hlc : 0 < F.leadingCoeff)
    (hroots : 2 ≤ (F.map Complex.ofRealHom).roots.toFinset.card)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ProbabilityTheory.HasAsymptoticDensity (ratioSet F q) 0 := by
  let FC : ℂ[X] := F.map Complex.ofRealHom
  have hF0 : F ≠ 0 := by rintro rfl; simp at hlc
  have hFC0 : FC ≠ 0 := Polynomial.map_ne_zero hF0
  have hFCdeg : FC.natDegree = F.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective F
  have hd : 2 ≤ F.natDegree := by
    have h1 : 2 ≤ FC.roots.card := le_trans hroots (Multiset.toFinset_card_le _)
    have h2 : FC.roots.card ≤ FC.natDegree := Polynomial.card_roots' FC
    omega
  by_cases hirr : Irrational (q ^ (1 / (F.natDegree : ℝ)))
  · exact hasAsymptoticDensity_ratioSet_zero_of_irrational hd hlc hq0 hirr
  · exact hasAsymptoticDensity_ratioSet_zero_of_not_irrational hlc hroots hq0 hq1 hirr

end Papers.arxiv_2609_06309
