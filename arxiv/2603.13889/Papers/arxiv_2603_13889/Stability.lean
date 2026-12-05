module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Kaczorowski, Alberto Perelli, "A note
   on the invariants of the $L$-functions", arXiv:2603.13889v1, https://arxiv.org/abs/2603.13889v1,
   DOI: https://doi.org/10.7169/facm/240908-15-9. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13889.Defs

import PaperLib.Analysis.SpecialFunctions.GammaMultiplication
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Stability of Rational Extensions Under Multiplication and Factorial Formulae

Establishes admissibility preservation along elementary transformation steps, Raabe's
multiplication identity for Bernoulli polynomials, the affine-scaled Legendre–Gauss Gamma
multiplication identity, and proves that the extended invariants $H^*(n; R\gamma)$ together with
$\omega^*$ and $q$ (packaged as `RationalGammaFactor.basicInvariants`) are invariant under both the
Legendre–Gauss multiplication formula and the expanding and contracting Euler factorial formulae,
corresponding to Section 2 of J. Kaczorowski and A. Perelli, *A note on the invariants of the
$L$-functions* (`arXiv:2603.13889v1`).

## Main declarations

- `FormulaStep.isAdmissible`, `FormulaReachable.isAdmissible`,
  `IsStableUnderFormulae.eq_of_formulaReachable`: admissibility preservation and invariance along
  chains of elementary moves.
- `aeval_bernoulli_natCast_mul`: Raabe's multiplication theorem
  $B_n(m x) = m^{n - 1} \sum_{j=0}^{m-1} B_n(x + j/m)$ for $m \ge 1$ and $n \ge 0$.
- `gamma_eq_multFormulaConst_mul_prod`, `inv_gamma_eq_inv_multFormulaConst_mul_prod`,
  `gamma_scale_add_eq_multFormulaConst_mul_prod`: Legendre–Gauss multiplication identities on all
  of $\mathbb{C}$ in the normalization of `multFormulaConst`.
- `hStarInvariant_eq_of_multStep`, `basicInvariants_eq_of_multStep`,
  `eval_eq_const_mul_of_multStep`: invariance of $H^*(n; R\gamma)$ and `basicInvariants` and scalar
  evaluation relation $R(s)\gamma(s) = c\,R(s)\gamma'(s)$ under the multiplication formula.
- `hStarInvariant_eq_of_factExpandStep`, `basicInvariants_eq_of_factExpandStep`:
  invariance of $H^*(n; R\gamma)$ and `basicInvariants` under the expanding factorial formula.
- `hStarInvariant_eq_of_factContractStep`, `basicInvariants_eq_of_factContractStep`:
  invariance of $H^*(n; R\gamma)$ and `basicInvariants` under the contracting factorial formula.
- `basicInvariants_eq_of_formulaReachable`: invariance of `basicInvariants` along arbitrary chains
  of multiplication and factorial moves.

## Source correspondence

- `note-invar.tex` (`arXiv:2603.13889v1`):
  - Section 1 (`B_n(mx) = m^{n-1} \sum_{j=0}^{m-1} B_n(x + j/m)`):
    `aeval_bernoulli_natCast_mul`.
  - Section 1 (Legendre–Gauss multiplication formula):
    `gamma_eq_multFormulaConst_mul_prod`, `gamma_scale_add_eq_multFormulaConst_mul_prod`,
    `eval_eq_const_mul_of_multStep`.
  - Section 2 (`\label{eq:Hstar}`, stability of $H^*(n)$ under multiplication and expanding /
    contracting factorial formulae): `hStarInvariant_eq_of_multStep`,
    `hStarInvariant_eq_of_factExpandStep`, `hStarInvariant_eq_of_factContractStep`.

## Formalization Notes

None.
-/

public section

open Complex Filter Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2603_13889

open SelbergClass

/-! ### 1. Admissibility Preservation and Reachability Invariance -/

/-- Admissibility is preserved forward along `MultStep`. -/
theorem MultStep.isAdmissible {rg rg' : RationalGammaFactor} (h : MultStep rg rg')
    (hadm : rg.IsAdmissible) : rg'.IsAdmissible := by
  rw [multStep_def] at h
  obtain ⟨lam, mu, M, m, hlam, hmu, hm, hf, hlead, _, _, hω, hQ, hf'⟩ := h
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hc_ne : multFormulaConst m mu ≠ 0 := multFormulaConst_ne_zero hm mu
  rw [RationalGammaFactor.isAdmissible_def]
  refine ⟨hlead ▸ hadm.leadCoeff_ne_zero, (GammaFactor.isAdmissible_def _).mpr ⟨?_, ?_, ?_⟩⟩
  · rw [hω, norm_div, norm_mul, hadm.gamma_isAdmissible.norm_omega, one_mul, Complex.norm_conj,
      div_self (norm_ne_zero_iff.mpr hc_ne)]
  · rw [hQ]; exact mul_pos hadm.gamma_isAdmissible.conductor_pos (Real.rpow_pos_of_pos hm_pos lam)
  · intro p hp
    rw [hf', Multiset.mem_add] at hp
    rcases hp with hp | hp
    · obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hp
      refine ⟨div_pos hlam hm_pos, ?_⟩
      change 0 ≤ ((mu + (k : ℂ)) / (m : ℂ)).re
      rw [← Complex.ofReal_natCast m, div_eq_mul_inv, mul_comm, ← Complex.ofReal_inv,
        Complex.re_ofReal_mul]
      exact mul_nonneg (inv_nonneg.mpr hm_pos.le) (by simp; linarith [Nat.cast_nonneg (α := ℝ) k])
    · exact ⟨hadm.gamma_isAdmissible.scale_pos (by rw [hf]; exact Multiset.mem_cons_of_mem hp),
        hadm.gamma_isAdmissible.shift_re_nonneg (by rw [hf]; exact Multiset.mem_cons_of_mem hp)⟩

/-- Admissibility is preserved backward along `MultStep`. -/
theorem MultStep.isAdmissible_of_right {rg rg' : RationalGammaFactor} (h : MultStep rg rg')
    (hadm : rg'.IsAdmissible) : rg.IsAdmissible := by
  rw [multStep_def] at h
  obtain ⟨lam, mu, M, m, hlam, hmu, hm, hf, hlead, _, _, hω, hQ, hf'⟩ := h
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hc_ne : multFormulaConst m mu ≠ 0 := multFormulaConst_ne_zero hm mu
  rw [RationalGammaFactor.isAdmissible_def]
  refine ⟨hlead ▸ hadm.leadCoeff_ne_zero, (GammaFactor.isAdmissible_def _).mpr ⟨?_, ?_, ?_⟩⟩
  · have h1 := hadm.gamma_isAdmissible.norm_omega
    rw [hω, norm_div, norm_mul, Complex.norm_conj,
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hc_ne)] at h1
    exact h1
  · have h1 := hadm.gamma_isAdmissible.conductor_pos
    rw [hQ] at h1
    exact (mul_pos_iff_of_pos_right (Real.rpow_pos_of_pos hm_pos lam)).mp h1
  · intro p hp
    rw [hf, Multiset.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨hlam, hmu⟩
    · have hp' : p ∈ rg'.gamma.factors := by rw [hf']; exact Multiset.mem_add.mpr (Or.inr hp)
      exact ⟨hadm.gamma_isAdmissible.scale_pos hp', hadm.gamma_isAdmissible.shift_re_nonneg hp'⟩

/-- Admissibility is preserved forward along `FactExpandStep`. -/
theorem FactExpandStep.isAdmissible {rg rg' : RationalGammaFactor} (h : FactExpandStep rg rg')
    (hadm : rg.IsAdmissible) : rg'.IsAdmissible := by
  rw [factExpandStep_def] at h
  obtain ⟨lam, mu, M, hlam, hmu, hf, hlead, _, _, hω, hQ, hf'⟩ := h
  rw [RationalGammaFactor.isAdmissible_def]
  refine ⟨?_, (GammaFactor.isAdmissible_def _).mpr ⟨?_, ?_, ?_⟩⟩
  · rw [hlead]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hlam.ne') hadm.leadCoeff_ne_zero
  · rw [hω]; exact hadm.gamma_isAdmissible.norm_omega
  · rw [hQ]; exact hadm.gamma_isAdmissible.conductor_pos
  · intro p hp
    rw [hf', Multiset.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨hlam, by simp; linarith⟩
    · have hp0 : p ∈ rg.gamma.factors := by rw [hf]; exact Multiset.mem_cons_of_mem hp
      exact ⟨hadm.gamma_isAdmissible.scale_pos hp0, hadm.gamma_isAdmissible.shift_re_nonneg hp0⟩

/-- Admissibility is preserved backward along `FactExpandStep`. -/
theorem FactExpandStep.isAdmissible_of_right {rg rg' : RationalGammaFactor}
    (h : FactExpandStep rg rg') (hadm : rg'.IsAdmissible) : rg.IsAdmissible := by
  rw [factExpandStep_def] at h
  obtain ⟨lam, mu, M, hlam, hmu, hf, hlead, _, _, hω, hQ, hf'⟩ := h
  rw [RationalGammaFactor.isAdmissible_def]
  refine ⟨?_, (GammaFactor.isAdmissible_def _).mpr ⟨?_, ?_, ?_⟩⟩
  · have h1 := hadm.leadCoeff_ne_zero; rw [hlead] at h1; exact right_ne_zero_of_mul h1
  · rw [← hω]; exact hadm.gamma_isAdmissible.norm_omega
  · rw [← hQ]; exact hadm.gamma_isAdmissible.conductor_pos
  · intro p hp
    rw [hf, Multiset.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨hlam, by linarith⟩
    · have hp' : p ∈ rg'.gamma.factors := by rw [hf']; exact Multiset.mem_cons_of_mem hp
      exact ⟨hadm.gamma_isAdmissible.scale_pos hp', hadm.gamma_isAdmissible.shift_re_nonneg hp'⟩

/-- Admissibility is preserved forward along `FactContractStep`. -/
theorem FactContractStep.isAdmissible {rg rg' : RationalGammaFactor} (h : FactContractStep rg rg')
    (hadm : rg.IsAdmissible) : rg'.IsAdmissible := by
  rw [factContractStep_def] at h
  obtain ⟨lam, mu, M, hlam, hmu, hf, hlead, _, _, hω, hQ, hf'⟩ := h
  rw [RationalGammaFactor.isAdmissible_def]
  refine ⟨?_, (GammaFactor.isAdmissible_def _).mpr ⟨?_, ?_, ?_⟩⟩
  · rw [hlead]
    exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hlam.ne')) hadm.leadCoeff_ne_zero
  · rw [hω]; exact hadm.gamma_isAdmissible.norm_omega
  · rw [hQ]; exact hadm.gamma_isAdmissible.conductor_pos
  · intro p hp
    rw [hf', Multiset.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨hlam, by simp; linarith⟩
    · have hp0 : p ∈ rg.gamma.factors := by rw [hf]; exact Multiset.mem_cons_of_mem hp
      exact ⟨hadm.gamma_isAdmissible.scale_pos hp0, hadm.gamma_isAdmissible.shift_re_nonneg hp0⟩

/-- Admissibility is preserved backward along `FactContractStep`. -/
theorem FactContractStep.isAdmissible_of_right {rg rg' : RationalGammaFactor}
    (h : FactContractStep rg rg') (hadm : rg'.IsAdmissible) : rg.IsAdmissible := by
  rw [factContractStep_def] at h
  obtain ⟨lam, mu, M, hlam, hmu, hf, hlead, _, _, hω, hQ, hf'⟩ := h
  rw [RationalGammaFactor.isAdmissible_def]
  refine ⟨?_, (GammaFactor.isAdmissible_def _).mpr ⟨?_, ?_, ?_⟩⟩
  · have h1 := hadm.leadCoeff_ne_zero; rw [hlead] at h1; exact right_ne_zero_of_mul h1
  · rw [← hω]; exact hadm.gamma_isAdmissible.norm_omega
  · rw [← hQ]; exact hadm.gamma_isAdmissible.conductor_pos
  · intro p hp
    rw [hf, Multiset.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨hlam, hmu⟩
    · have hp' : p ∈ rg'.gamma.factors := by rw [hf']; exact Multiset.mem_cons_of_mem hp
      exact ⟨hadm.gamma_isAdmissible.scale_pos hp', hadm.gamma_isAdmissible.shift_re_nonneg hp'⟩

/-- Admissibility is preserved along any `FormulaStep`. -/
theorem FormulaStep.isAdmissible {rg rg' : RationalGammaFactor} (h : FormulaStep rg rg')
    (hadm : rg.IsAdmissible) : rg'.IsAdmissible := by
  rw [formulaStep_def] at h
  rcases h with h | h | h | h | h | h
  · exact h.isAdmissible hadm
  · exact h.isAdmissible_of_right hadm
  · exact h.isAdmissible hadm
  · exact h.isAdmissible_of_right hadm
  · exact h.isAdmissible hadm
  · exact h.isAdmissible_of_right hadm

/-- Admissibility is preserved along `FormulaReachable`. -/
theorem FormulaReachable.isAdmissible {rg rg' : RationalGammaFactor} (h : FormulaReachable rg rg')
    (hadm : rg.IsAdmissible) : rg'.IsAdmissible := by
  rw [formulaReachable_def] at h
  induction h with
  | refl => exact hadm
  | tail _ hstep ih => exact hstep.isAdmissible ih

/-- Stability under elementary moves implies equality along any `FormulaReachable` chain. -/
theorem IsStableUnderFormulae.eq_of_formulaReachable {IStar : RationalGammaFactor → ℂ}
    (hstab : IsStableUnderFormulae IStar) {rg rg' : RationalGammaFactor}
    (hadm : rg.IsAdmissible) (hreach : FormulaReachable rg rg') :
    IStar rg = IStar rg' := by
  rw [isStableUnderFormulae_def] at hstab
  rw [formulaReachable_def] at hreach
  induction hreach with
  | refl => rfl
  | @tail b c h_ab h_bc ih =>
    have hadm_b : b.IsAdmissible :=
      FormulaReachable.isAdmissible ((formulaReachable_def _ _).mpr h_ab) hadm
    rw [formulaStep_def] at h_bc
    have h_bc_eq : IStar b = IStar c := by
      rcases h_bc with h | h | h | h | h | h
      · exact hstab.1 hadm_b h
      · exact (hstab.1 (h.isAdmissible_of_right hadm_b) h).symm
      · exact hstab.2.1 hadm_b h
      · exact (hstab.2.1 (h.isAdmissible_of_right hadm_b) h).symm
      · exact hstab.2.2 hadm_b h
      · exact (hstab.2.2 (h.isAdmissible_of_right hadm_b) h).symm
    exact ih.trans h_bc_eq

/-! ### 2. Bernoulli Polynomial Multiplication Identity -/

private noncomputable def bernoulliGenSeries (t : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ Polynomial.aeval t ((1 / (n.factorial : ℚ)) • Polynomial.bernoulli n)

private lemma coeff_bernoulliGenSeries (t : ℚ) (n : ℕ) :
    PowerSeries.coeff n (bernoulliGenSeries t) =
      (Polynomial.bernoulli n).eval t / (n.factorial : ℚ) := by
  simp [bernoulliGenSeries, PowerSeries.coeff_mk, Algebra.smul_def, div_eq_mul_inv, mul_comm]

private lemma rescale_X_rat (a : ℚ) :
    PowerSeries.rescale a (PowerSeries.X : PowerSeries ℚ) = PowerSeries.C a * PowerSeries.X := by
  ext n
  rcases n with _ | _ | k <;> simp

private lemma rescale_rescale_rat (a b : ℚ) (f : PowerSeries ℚ) :
    PowerSeries.rescale b (PowerSeries.rescale a f) = PowerSeries.rescale (a * b) f := by
  ext n
  simp only [PowerSeries.coeff_rescale]
  rw [mul_pow]
  ring

private lemma rescale_exp_pow (a : ℚ) (k : ℕ) :
    (PowerSeries.rescale a (PowerSeries.exp ℚ)) ^ k =
      PowerSeries.rescale ((k : ℚ) * a) (PowerSeries.exp ℚ) := by
  induction k with
  | zero =>
    ext n
    cases n with
    | zero => simp
    | succ m => simp
  | succ k ih =>
    rw [pow_succ, ih, PowerSeries.exp_mul_exp_eq_exp_add]
    congr 1
    rw [Nat.cast_add_one, add_one_mul]

private lemma exp_sub_one_rat_ne_zero : (PowerSeries.exp ℚ - 1 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h1 := congrArg (PowerSeries.coeff 1) h
  simp at h1

private lemma rescale_exp_sub_one_ne_zero {a : ℚ} (ha : a ≠ 0) :
    (PowerSeries.rescale a (PowerSeries.exp ℚ) - 1 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h1 := congrArg (PowerSeries.coeff 1) h
  simp [ha] at h1

private lemma eval_bernoulli_natCast_mul_rat {m : ℕ} (hm : m ≠ 0) (n : ℕ) (x : ℚ) :
    (Polynomial.bernoulli n).eval ((m : ℚ) * x) =
      (m : ℚ) ^ ((n : ℤ) - 1) *
        ∑ j ∈ Finset.range m, (Polynomial.bernoulli n).eval (x + (j : ℚ) / m) := by
  set q : ℚ := (m : ℚ)
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr hm
  let E : PowerSeries ℚ := PowerSeries.rescale q⁻¹ (PowerSeries.exp ℚ)
  have hEm : E ^ m = PowerSeries.exp ℚ := by
    dsimp [E]
    rw [rescale_exp_pow, mul_inv_cancel₀ hq]
    ext k
    simp
  have hgeom :
      (∑ j ∈ Finset.range m, PowerSeries.rescale ((j : ℚ) / q) (PowerSeries.exp ℚ)) * (E - 1) =
        PowerSeries.exp ℚ - 1 := by
    have hsum :
        (∑ j ∈ Finset.range m, PowerSeries.rescale ((j : ℚ) / q) (PowerSeries.exp ℚ)) =
          ∑ j ∈ Finset.range m, E ^ j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [E]
      rw [rescale_exp_pow, div_eq_mul_inv]
    rw [hsum, geom_sum_mul, hEm]
  have hgen : ∀ t : ℚ,
      bernoulliGenSeries t * (PowerSeries.exp ℚ - 1) =
        PowerSeries.X * PowerSeries.rescale t (PowerSeries.exp ℚ) := fun t ↦
    Polynomial.bernoulli_generating_function t
  have hLHS :
      (∑ j ∈ Finset.range m, bernoulliGenSeries (x + (j : ℚ) / q)) *
          (PowerSeries.exp ℚ - 1) * (E - 1) =
        PowerSeries.X * PowerSeries.rescale x (PowerSeries.exp ℚ) * (PowerSeries.exp ℚ - 1) := by
    rw [Finset.sum_mul]
    simp_rw [hgen]
    have hsplit :
        (∑ j ∈ Finset.range m,
            PowerSeries.X * PowerSeries.rescale (x + (j : ℚ) / q) (PowerSeries.exp ℚ)) =
          PowerSeries.X * PowerSeries.rescale x (PowerSeries.exp ℚ) *
            ∑ j ∈ Finset.range m, PowerSeries.rescale ((j : ℚ) / q) (PowerSeries.exp ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← PowerSeries.exp_mul_exp_eq_exp_add, mul_assoc]
    rw [hsplit, mul_assoc, hgeom]
  have hRHS :
      (PowerSeries.C q * PowerSeries.rescale q⁻¹ (bernoulliGenSeries (q * x))) *
          (PowerSeries.exp ℚ - 1) * (E - 1) =
        PowerSeries.X * PowerSeries.rescale x (PowerSeries.exp ℚ) * (PowerSeries.exp ℚ - 1) := by
    have h1 :
        PowerSeries.rescale q⁻¹ (bernoulliGenSeries (q * x)) * (E - 1) =
          PowerSeries.C q⁻¹ * PowerSeries.X * PowerSeries.rescale x (PowerSeries.exp ℚ) := by
      calc PowerSeries.rescale q⁻¹ (bernoulliGenSeries (q * x)) * (E - 1)
          = PowerSeries.rescale q⁻¹ (bernoulliGenSeries (q * x) * (PowerSeries.exp ℚ - 1)) := by
              simp [E, map_mul, map_sub, map_one]
        _ = PowerSeries.rescale q⁻¹
              (PowerSeries.X * PowerSeries.rescale (q * x) (PowerSeries.exp ℚ)) := by
              rw [hgen]
        _ = (PowerSeries.C q⁻¹ * PowerSeries.X) *
              PowerSeries.rescale (q * x * q⁻¹) (PowerSeries.exp ℚ) := by
              rw [map_mul, rescale_X_rat, rescale_rescale_rat]
        _ = PowerSeries.C q⁻¹ * PowerSeries.X * PowerSeries.rescale x (PowerSeries.exp ℚ) := by
              rw [mul_comm q x, mul_assoc x q q⁻¹, mul_inv_cancel₀ hq, mul_one]
    calc (PowerSeries.C q * PowerSeries.rescale q⁻¹ (bernoulliGenSeries (q * x))) *
            (PowerSeries.exp ℚ - 1) * (E - 1)
        = PowerSeries.C q * (PowerSeries.rescale q⁻¹ (bernoulliGenSeries (q * x)) * (E - 1)) *
            (PowerSeries.exp ℚ - 1) := by ring
      _ = (PowerSeries.C q * PowerSeries.C q⁻¹) * PowerSeries.X *
            PowerSeries.rescale x (PowerSeries.exp ℚ) * (PowerSeries.exp ℚ - 1) := by
            rw [h1]; ring
      _ = PowerSeries.X * PowerSeries.rescale x (PowerSeries.exp ℚ) *
            (PowerSeries.exp ℚ - 1) := by
            rw [← map_mul, mul_inv_cancel₀ hq, map_one, one_mul]
  have hseries :
      (∑ j ∈ Finset.range m, bernoulliGenSeries (x + (j : ℚ) / q)) =
        PowerSeries.C q * PowerSeries.rescale q⁻¹ (bernoulliGenSeries (q * x)) := by
    have hE0 : (E - 1 : PowerSeries ℚ) ≠ 0 := rescale_exp_sub_one_ne_zero (inv_ne_zero hq)
    exact mul_right_cancel₀ exp_sub_one_rat_ne_zero (mul_right_cancel₀ hE0 (hLHS.trans hRHS.symm))
  have hcoeff := congrArg (PowerSeries.coeff n) hseries
  rw [map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale] at hcoeff
  simp_rw [coeff_bernoulliGenSeries] at hcoeff
  have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [← Finset.sum_div, div_eq_iff hfac] at hcoeff
  have hmul :
      ∑ j ∈ Finset.range m, (Polynomial.bernoulli n).eval (x + (j : ℚ) / q) =
        q * (q⁻¹ ^ n * (Polynomial.bernoulli n).eval (q * x)) := by
    calc ∑ j ∈ Finset.range m, (Polynomial.bernoulli n).eval (x + (j : ℚ) / q)
        = q * (q⁻¹ ^ n * ((Polynomial.bernoulli n).eval (q * x) / (n.factorial : ℚ))) *
            (n.factorial : ℚ) := hcoeff
      _ = q * (q⁻¹ ^ n * (Polynomial.bernoulli n).eval (q * x)) := by field_simp [hfac]
  have hzpow : q * q⁻¹ ^ n = (q ^ ((n : ℤ) - 1))⁻¹ := by
    rw [zpow_sub₀ hq, zpow_natCast, zpow_one, inv_div, inv_pow, div_eq_mul_inv, mul_comm]
  rw [← mul_assoc, hzpow] at hmul
  exact ((eq_inv_mul_iff_mul_eq₀ (zpow_ne_zero _ hq)).mp hmul).symm

/-- **Raabe's multiplication theorem for Bernoulli polynomials**: for every integer $m \ge 1$,
$n \in \mathbb{N}$, and $x \in \mathbb{C}$,
$$B_n(m x) = m^{n - 1} \sum_{j=0}^{m-1} B_n\left(x + \frac{j}{m}\right).$$ -/
theorem aeval_bernoulli_natCast_mul {m : ℕ} (hm : m ≠ 0) (n : ℕ) (x : ℂ) :
    Polynomial.aeval ((m : ℂ) * x) (Polynomial.bernoulli n) =
      (m : ℂ) ^ ((n : ℤ) - 1) *
        ∑ j ∈ Finset.range m, Polynomial.aeval (x + (j : ℂ) / m) (Polynomial.bernoulli n) := by
  let P : Polynomial ℚ := (Polynomial.bernoulli n).comp (Polynomial.C (m : ℚ) * Polynomial.X)
  let Q : Polynomial ℚ :=
    Polynomial.C ((m : ℚ) ^ ((n : ℤ) - 1)) *
      ∑ j ∈ Finset.range m,
        (Polynomial.bernoulli n).comp (Polynomial.X + Polynomial.C ((j : ℚ) / m))
  have hPQ : P = Q := by
    refine Polynomial.funext fun r ↦ ?_
    simp only [P, Q, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_finsetSum, Polynomial.eval_add]
    exact eval_bernoulli_natCast_mul_rat hm n r
  have heval := congrArg (Polynomial.aeval x) hPQ
  simpa [P, Q, Polynomial.aeval_comp, map_sum, Polynomial.aeval_add] using heval

/-! ### 3. Legendre–Gauss Multiplication Identities and Stability Under `MultStep` -/

/-- Legendre–Gauss multiplication formula in the normalization of Section 1 of
`arXiv:2603.13889v1`: for every $m \ne 0$ and $z \in \mathbb{C}$,
$$\Gamma(z) = m^{z - 1/2} (2\pi)^{(1 - m)/2}
  \prod_{k=0}^{m-1} \Gamma\!\left(\frac{z + k}{m}\right).$$ -/
theorem gamma_eq_multFormulaConst_mul_prod {m : ℕ} (hm : m ≠ 0) (z : ℂ) :
    Complex.Gamma z =
      multFormulaConst m z * ∏ k ∈ Finset.range m, Complex.Gamma ((z + k) / m) := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hgauss := Complex.prod_range_Gamma_add_div hm_pos (z / m)
  rw [mul_div_cancel₀ z hm_ne] at hgauss
  have hprod :
      (∏ k ∈ Finset.range m, Complex.Gamma (z / (m : ℂ) + (k : ℂ) / m)) =
        ∏ k ∈ Finset.range m, Complex.Gamma ((z + k) / m) :=
    Finset.prod_congr rfl fun k _ ↦ by rw [add_div]
  rw [hprod] at hgauss
  have hm_cancel :
      (m : ℂ) ^ (z - 1 / 2) * (m : ℂ) ^ ((1 : ℂ) / 2 - z) = 1 := by
    rw [← Complex.cpow_add _ _ hm_ne, show (z - 1 / 2) + ((1 : ℂ) / 2 - z) = 0 by ring,
      Complex.cpow_zero]
  have hpi_cancel :
      (2 * Real.pi : ℂ) ^ ((1 - (m : ℂ)) / 2) * (2 * Real.pi : ℂ) ^ (((m : ℂ) - 1) / 2) = 1 := by
    rw [← Complex.cpow_add _ _ h2pi_ne,
      show (1 - (m : ℂ)) / 2 + ((m : ℂ) - 1) / 2 = 0 by ring, Complex.cpow_zero]
  rw [multFormulaConst_def, hgauss]
  calc Complex.Gamma z
      = ((m : ℂ) ^ (z - 1 / 2) * (m : ℂ) ^ ((1 : ℂ) / 2 - z)) *
          ((2 * Real.pi : ℂ) ^ ((1 - (m : ℂ)) / 2) *
            (2 * Real.pi : ℂ) ^ (((m : ℂ) - 1) / 2)) *
          Complex.Gamma z := by rw [hm_cancel, hpi_cancel, one_mul, one_mul]
    _ = _ := by ring

/-- Entire-reciprocal form of the Legendre–Gauss multiplication formula on all of $\mathbb{C}$. -/
theorem inv_gamma_eq_inv_multFormulaConst_mul_prod {m : ℕ} (hm : m ≠ 0) (z : ℂ) :
    (Complex.Gamma z)⁻¹ =
      (multFormulaConst m z)⁻¹ * ∏ k ∈ Finset.range m, (Complex.Gamma ((z + k) / m))⁻¹ := by
  have h := congrArg Inv.inv (gamma_eq_multFormulaConst_mul_prod hm z)
  rw [mul_inv, ← Finset.prod_inv_distrib] at h
  exact h

/-- Affine-scaled Legendre–Gauss multiplication formula for $\Gamma(\lambda s + \mu)$. -/
theorem gamma_scale_add_eq_multFormulaConst_mul_prod {m : ℕ} (hm : m ≠ 0) (lam : ℝ)
    (mu s : ℂ) :
    Complex.Gamma ((lam : ℂ) * s + mu) =
      multFormulaConst m mu * (((m : ℝ) ^ lam : ℝ) : ℂ) ^ s *
        ∏ k ∈ Finset.range m, Complex.Gamma (((lam / m : ℝ) : ℂ) * s + (mu + k) / m) := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have h := gamma_eq_multFormulaConst_mul_prod hm ((lam : ℂ) * s + mu)
  have hpow :
      (m : ℂ) ^ ((lam : ℂ) * s + mu - 1 / 2) =
        (m : ℂ) ^ (mu - 1 / 2) * (((m : ℝ) ^ lam : ℝ) : ℂ) ^ s := by
    rw [show (lam : ℂ) * s + mu - 1 / 2 = (mu - 1 / 2) + (lam : ℂ) * s by ring,
      Complex.cpow_add _ _ hm_ne, ← Complex.ofReal_natCast m,
      Complex.cpow_mul_ofReal_nonneg (Nat.cast_nonneg m) lam s]
  have hprod :
      (∏ k ∈ Finset.range m, Complex.Gamma (((lam : ℂ) * s + mu + k) / m)) =
        ∏ k ∈ Finset.range m, Complex.Gamma (((lam / m : ℝ) : ℂ) * s + (mu + k) / m) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    congr 1
    push_cast
    ring
  rw [h, multFormulaConst_def, multFormulaConst_def, hpow, hprod]
  ring

private lemma multiset_range_map_sum {α : Type*} [AddCommMonoid α] (m : ℕ) (f : ℕ → α) :
    ((Finset.range m).val.map f).sum = ∑ k ∈ Finset.range m, f k := rfl

private lemma multiset_range_map_prod {α : Type*} [CommMonoid α] (m : ℕ) (f : ℕ → α) :
    ((Finset.range m).val.map f).prod = ∏ k ∈ Finset.range m, f k := rfl

private lemma ofReal_rpow_cpow {r : ℝ} (hr : 0 < r) (z : ℂ) :
    (r : ℂ) ^ z = Complex.exp ((Real.log r : ℂ) * z) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'), Complex.ofReal_log hr.le]

/-- Stability of `degree` under `MultStep`. -/
theorem degree_eq_of_multStep {rg rg' : RationalGammaFactor} (h : MultStep rg rg') :
    rg.gamma.degree = rg'.gamma.degree := by
  rw [multStep_def] at h
  obtain ⟨lam, mu, M, m, _, _, hm, hf, _, _, _, _, _, hf'⟩ := h
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [GammaFactor.degree_def, GammaFactor.degree_def, hf, hf',
    Multiset.map_cons, Multiset.sum_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, multiset_range_map_sum]
  simp only [Function.comp_apply, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hm_ne]

/-- Stability of $H^*(n; R\gamma)$ under the Legendre–Gauss multiplication formula. -/
theorem hStarInvariant_eq_of_multStep {rg rg' : RationalGammaFactor} (h : MultStep rg rg')
    (n : ℕ) : rg.hStarInvariant n = rg'.hStarInvariant n := by
  cases n with
  | zero =>
    rw [RationalGammaFactor.hStarInvariant_zero, RationalGammaFactor.hStarInvariant_zero,
      degree_eq_of_multStep h]
  | succ k =>
    rw [multStep_def] at h
    obtain ⟨lam, mu, M, m, _, _, hm, hf, _, hz, hp, _, _, hf'⟩ := h
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    rw [RationalGammaFactor.hStarInvariant_succ, RationalGammaFactor.hStarInvariant_succ, hz, hp]
    congr 1
    rw [GammaFactor.hInvariant_succ, GammaFactor.hInvariant_succ, hf, hf']
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_add, Multiset.sum_add,
      Multiset.map_map, Function.comp_apply]
    rw [multiset_range_map_sum]
    congr 2
    have hbern := aeval_bernoulli_natCast_mul hm (k + 1) (mu / (m : ℂ))
    rw [mul_div_cancel₀ _ hm_ne] at hbern
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, zpow_natCast] at hbern
    rw [hbern]
    simp_rw [← add_div]
    have hdiv_pow : ((lam / m : ℝ) : ℂ) ^ k = (lam : ℂ) ^ k / (m : ℂ) ^ k := by
      push_cast
      rw [div_pow]
    rw [hdiv_pow, ← Finset.sum_div, div_div_eq_mul_div, mul_comm]

/-- Stability of `structuralConductor` under `MultStep`. -/
theorem structuralConductor_eq_of_multStep {rg rg' : RationalGammaFactor}
    (h : MultStep rg rg') :
    rg.gamma.structuralConductor = rg'.gamma.structuralConductor := by
  have hdeg := degree_eq_of_multStep h
  rw [multStep_def] at h
  obtain ⟨lam, mu, M, m, hlam, _, hm, hf, _, _, _, _, hQ, hf'⟩ := h
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  rw [GammaFactor.structuralConductor_def, GammaFactor.structuralConductor_def, hdeg, hQ,
    GammaFactor.archLambdaProd_def, GammaFactor.archLambdaProd_def, hf, hf']
  simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.map_add, Multiset.prod_add,
    Multiset.map_map, Function.comp_apply]
  rw [multiset_range_map_prod, Finset.prod_const, Finset.card_range,
    ← Real.rpow_natCast ((lam / (m : ℝ)) ^ (2 * (lam / (m : ℝ)))) m,
    ← Real.rpow_mul (div_nonneg hlam.le hm_pos.le)]
  have hexp : 2 * (lam / (m : ℝ)) * (m : ℝ) = 2 * lam := by field_simp [hm_pos.ne']
  rw [hexp, Real.div_rpow hlam.le hm_pos.le, mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ lam) 2,
    ← Real.rpow_mul hm_pos.le]
  have hmpow : (m : ℝ) ^ (lam * (2 : ℕ)) = (m : ℝ) ^ (2 * lam) := by ring_nf
  rw [hmpow]
  have hm_rpow_ne : (m : ℝ) ^ (2 * lam) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
  field_simp [hm_rpow_ne]

/-- Stability of `invRootNumber` under `MultStep`. -/
theorem invRootNumber_eq_of_multStep {rg rg' : RationalGammaFactor} (h : MultStep rg rg') :
    rg.gamma.invRootNumber = rg'.gamma.invRootNumber := by
  rw [multStep_def] at h
  obtain ⟨lam, mu, M, m, hlam, _, hm, hf, _, _, _, hω, _, hf'⟩ := h
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hconj_c :
      starRingEnd ℂ (multFormulaConst m mu) / multFormulaConst m mu =
        (m : ℂ) ^ (-(2 * Complex.I * (mu.im : ℂ))) := by
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have h2pi_c : ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by push_cast; rfl
    rw [multFormulaConst_def, ← Complex.ofReal_natCast m, ← h2pi_c,
      ofReal_rpow_cpow hm_pos, ofReal_rpow_cpow h2pi, map_mul,
      ← Complex.exp_conj, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_sub, ofReal_rpow_cpow hm_pos]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, map_sub, map_div₀, map_one, map_ofNat]
    have hmu_conj : starRingEnd ℂ mu - mu = -(2 * Complex.I * (mu.im : ℂ)) := by
      apply Complex.ext <;> simp [Complex.conj_re, Complex.conj_im]; ring
    calc (Real.log m : ℂ) * (starRingEnd ℂ mu - 1 / 2) +
            (Real.log (2 * Real.pi) : ℂ) * ((1 - (m : ℂ)) / 2) -
          ((Real.log m : ℂ) * (mu - 1 / 2) +
            (Real.log (2 * Real.pi) : ℂ) * ((1 - (m : ℂ)) / 2))
        = (Real.log m : ℂ) * (starRingEnd ℂ mu - mu) := by ring
      _ = (Real.log m : ℂ) * -(2 * Complex.I * (mu.im : ℂ)) := by rw [hmu_conj]
  rw [GammaFactor.invRootNumber_def, GammaFactor.invRootNumber_def, hω, hf, hf']
  simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.map_add, Multiset.prod_add,
    Multiset.map_map, Function.comp_apply]
  rw [multiset_range_map_prod]
  have him_k : ∀ k : ℕ, ((mu + (k : ℂ)) / ((m : ℝ) : ℂ)).im = mu.im / (m : ℝ) := by
    intro k
    rw [div_eq_mul_inv, mul_comm, ← Complex.ofReal_inv, Complex.im_ofReal_mul]
    simp [div_eq_mul_inv, mul_comm]
  have hprod_k :
      (∏ k ∈ Finset.range m,
          ((lam / (m : ℝ) : ℝ) : ℂ) ^ (-(2 * Complex.I * (((mu + (k : ℂ)) / (m : ℂ)).im : ℂ)))) =
        (lam : ℂ) ^ (-(2 * Complex.I * (mu.im : ℂ))) *
          (m : ℂ) ^ (2 * Complex.I * (mu.im : ℂ)) := by
    have hterm :
        (∏ k ∈ Finset.range m,
            ((lam / (m : ℝ) : ℝ) : ℂ) ^
              (-(2 * Complex.I * (((mu + (k : ℂ)) / (m : ℂ)).im : ℂ)))) =
          ∏ _k ∈ Finset.range m,
            ((lam / (m : ℝ) : ℝ) : ℂ) ^ (-(2 * Complex.I * ((mu.im / (m : ℝ) : ℝ) : ℂ))) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [← Complex.ofReal_natCast m, him_k k]
    rw [hterm, Finset.prod_const, Finset.card_range,
      ofReal_rpow_cpow (div_pos hlam hm_pos), ofReal_rpow_cpow hlam,
      ← Complex.ofReal_natCast m, ofReal_rpow_cpow hm_pos,
      ← Complex.exp_nsmul, ← Complex.exp_add]
    congr 1
    rw [Real.log_div hlam.ne' hm_pos.ne', Complex.ofReal_sub, nsmul_eq_mul]
    push_cast
    field_simp [hm_ne]
    ring
  rw [mul_div_assoc rg.gamma.omega, hconj_c, hprod_k]
  have hm_cancel :
      (m : ℂ) ^ (-(2 * Complex.I * (mu.im : ℂ))) * (m : ℂ) ^ (2 * Complex.I * (mu.im : ℂ)) = 1 := by
    rw [← Complex.cpow_add _ _ hm_ne]
    simp
  set rest : ℂ := (M.map fun p ↦ (p.1 : ℂ) ^ (-(2 * Complex.I * (p.2.im : ℂ)))).prod
  calc rg.gamma.omega * ((lam : ℂ) ^ (-(2 * Complex.I * (mu.im : ℂ))) * rest)
      = rg.gamma.omega *
          ((m : ℂ) ^ (-(2 * Complex.I * (mu.im : ℂ))) *
            (m : ℂ) ^ (2 * Complex.I * (mu.im : ℂ))) *
          (lam : ℂ) ^ (-(2 * Complex.I * (mu.im : ℂ))) * rest := by
        rw [hm_cancel, mul_one]; ring
    _ = rg.gamma.omega * (m : ℂ) ^ (-(2 * Complex.I * (mu.im : ℂ))) *
          ((lam : ℂ) ^ (-(2 * Complex.I * (mu.im : ℂ))) *
            (m : ℂ) ^ (2 * Complex.I * (mu.im : ℂ)) * rest) := by ring

/-- Complete invariance of `RationalGammaFactor.basicInvariants` under `MultStep`. -/
theorem basicInvariants_eq_of_multStep {rg rg' : RationalGammaFactor} (h : MultStep rg rg') :
    rg.basicInvariants = rg'.basicInvariants := by
  ext n
  · simpa using invRootNumber_eq_of_multStep h
  · simpa using structuralConductor_eq_of_multStep h
  · simpa using hStarInvariant_eq_of_multStep h n

/-- Scalar transformation $R(s)\gamma(s) = c\,R(s)\gamma'(s)$ ($c \ne 0$,
$\omega' = \omega \overline{c} / c$) under `MultStep`, matching Section 1 of `arXiv:2603.13889v1`.
-/
theorem eval_eq_const_mul_of_multStep {rg rg' : RationalGammaFactor} (hadm : rg.IsAdmissible)
    (h : MultStep rg rg') :
    ∃ c : ℂ, c ≠ 0 ∧ (∀ s : ℂ, rg.eval s = c * rg'.eval s) ∧
      rg'.gamma.omega = rg.gamma.omega * starRingEnd ℂ c / c := by
  rw [multStep_def] at h
  obtain ⟨lam, mu, M, m, _, _, hm, hf, hlead, hz, hp, hω, hQ, hf'⟩ := h
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  refine ⟨multFormulaConst m mu, multFormulaConst_ne_zero hm mu, fun s ↦ ?_, hω⟩
  have hmult := gamma_scale_add_eq_multFormulaConst_mul_prod hm lam mu s
  rw [RationalGammaFactor.eval_def, RationalGammaFactor.eval_def, hlead, hz, hp,
    GammaFactor.eval_def, GammaFactor.eval_def, hQ, hf, hf']
  simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.map_add, Multiset.prod_add,
    Multiset.map_map, Function.comp_apply]
  rw [multiset_range_map_prod, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg hadm.gamma_isAdmissible.conductor_pos.le
      (Real.rpow_nonneg hm_pos.le lam) s, hmult]
  ring

/-! ### 4. Stability Under the Expanding and Contracting Factorial Formulae -/

private lemma aeval_bernoulli_add_one (n : ℕ) (x : ℂ) :
    Polynomial.aeval (x + 1) (Polynomial.bernoulli n) =
      Polynomial.aeval x (Polynomial.bernoulli n) + (n : ℂ) * x ^ (n - 1) := by
  have h := congrArg (Polynomial.aeval x) (Polynomial.bernoulli_comp_one_add_X n)
  rw [Polynomial.aeval_comp] at h
  simpa [add_comm 1 x] using h

/-- Stability of $H^*(n; R\gamma)$ under the expanding factorial formula. -/
theorem hStarInvariant_eq_of_factExpandStep {rg rg' : RationalGammaFactor}
    (h : FactExpandStep rg rg') (n : ℕ) :
    rg.hStarInvariant n = rg'.hStarInvariant n := by
  rw [factExpandStep_def] at h
  obtain ⟨lam, mu, M, _, _, hf, _, hz, hp, _, _, hf'⟩ := h
  cases n with
  | zero =>
    rw [RationalGammaFactor.hStarInvariant_zero, RationalGammaFactor.hStarInvariant_zero,
      GammaFactor.degree_def, GammaFactor.degree_def, hf, hf']
    simp
  | succ k =>
    rw [RationalGammaFactor.hStarInvariant_succ, RationalGammaFactor.hStarInvariant_succ,
      GammaFactor.hInvariant_succ, GammaFactor.hInvariant_succ, hf, hf', hz, hp]
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have hbern := aeval_bernoulli_add_one (k + 1) (mu - 1)
    rw [sub_add_cancel, Nat.add_sub_cancel_right] at hbern
    have hpow : ((1 - mu) / (lam : ℂ)) ^ k =
        (-1 : ℂ) ^ k * (mu - 1) ^ k / (lam : ℂ) ^ k := by
      rw [div_pow, show 1 - mu = (-1 : ℂ) * (mu - 1) by ring, mul_pow]
    have hsign : (-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ k = -1 := by
      rw [← pow_add, show k + 1 + k = 2 * k + 1 by omega]
      exact Odd.neg_one_pow ⟨k, rfl⟩
    rw [hbern, hpow]
    calc 2 * ((Polynomial.aeval (mu - 1) (Polynomial.bernoulli (k + 1)) +
              (↑(k + 1) : ℂ) * (mu - 1) ^ k) / (lam : ℂ) ^ k +
            (M.map fun p ↦ Polynomial.aeval p.2 (Polynomial.bernoulli (k + 1)) /
              (p.1 : ℂ) ^ k).sum) +
          (-1 : ℂ) ^ (k + 1) * (2 * (↑(k + 1) : ℂ)) *
            ((rg.poles.map fun β : ℂ ↦ β ^ k).sum - (rg.zeros.map fun α : ℂ ↦ α ^ k).sum)
        = 2 * (Polynomial.aeval (mu - 1) (Polynomial.bernoulli (k + 1)) / (lam : ℂ) ^ k +
              (M.map fun p ↦ Polynomial.aeval p.2 (Polynomial.bernoulli (k + 1)) /
                (p.1 : ℂ) ^ k).sum) +
            (-1 : ℂ) ^ (k + 1) * (2 * (↑(k + 1) : ℂ)) *
              ((rg.poles.map fun β : ℂ ↦ β ^ k).sum -
                ((-1 : ℂ) ^ k * (mu - 1) ^ k / (lam : ℂ) ^ k +
                  (rg.zeros.map fun α : ℂ ↦ α ^ k).sum)) +
            2 * (↑(k + 1) : ℂ) * (mu - 1) ^ k / (lam : ℂ) ^ k *
              (1 + (-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ k) := by ring
      _ = _ := by rw [hsign]; ring

/-- Complete invariance of `RationalGammaFactor.basicInvariants` under `FactExpandStep`. -/
theorem basicInvariants_eq_of_factExpandStep {rg rg' : RationalGammaFactor}
    (h : FactExpandStep rg rg') : rg.basicInvariants = rg'.basicInvariants := by
  have hh := hStarInvariant_eq_of_factExpandStep h
  rw [factExpandStep_def] at h
  obtain ⟨lam, mu, M, _, _, hf, _, _, _, hω, hQ, hf'⟩ := h
  ext n
  · rw [RationalGammaFactor.basicInvariants_invRootNumber,
      RationalGammaFactor.basicInvariants_invRootNumber,
      GammaFactor.invRootNumber_def, GammaFactor.invRootNumber_def, hω, hf, hf']
    simp
  · rw [RationalGammaFactor.basicInvariants_structuralConductor,
      RationalGammaFactor.basicInvariants_structuralConductor,
      GammaFactor.structuralConductor_def, GammaFactor.structuralConductor_def,
      GammaFactor.degree_def, GammaFactor.degree_def,
      GammaFactor.archLambdaProd_def, GammaFactor.archLambdaProd_def, hQ, hf, hf']
    simp
  · simpa using hh n

/-- Stability of $H^*(n; R\gamma)$ under the contracting factorial formula. -/
theorem hStarInvariant_eq_of_factContractStep {rg rg' : RationalGammaFactor}
    (h : FactContractStep rg rg') (n : ℕ) :
    rg.hStarInvariant n = rg'.hStarInvariant n := by
  rw [factContractStep_def] at h
  obtain ⟨lam, mu, M, _, _, hf, _, hz, hp, _, _, hf'⟩ := h
  cases n with
  | zero =>
    rw [RationalGammaFactor.hStarInvariant_zero, RationalGammaFactor.hStarInvariant_zero,
      GammaFactor.degree_def, GammaFactor.degree_def, hf, hf']
    simp
  | succ k =>
    rw [RationalGammaFactor.hStarInvariant_succ, RationalGammaFactor.hStarInvariant_succ,
      GammaFactor.hInvariant_succ, GammaFactor.hInvariant_succ, hf, hf', hz, hp]
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have hbern := aeval_bernoulli_add_one (k + 1) mu
    rw [Nat.add_sub_cancel_right] at hbern
    have hpow : (-mu / (lam : ℂ)) ^ k = (-1 : ℂ) ^ k * mu ^ k / (lam : ℂ) ^ k := by
      rw [div_pow, neg_eq_neg_one_mul, mul_pow]
    have hsign : (-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ k = -1 := by
      rw [← pow_add, show k + 1 + k = 2 * k + 1 by omega]
      exact Odd.neg_one_pow ⟨k, rfl⟩
    rw [hbern, hpow]
    calc 2 * (Polynomial.aeval mu (Polynomial.bernoulli (k + 1)) / (lam : ℂ) ^ k +
            (M.map fun p ↦ Polynomial.aeval p.2 (Polynomial.bernoulli (k + 1)) /
              (p.1 : ℂ) ^ k).sum) +
          (-1 : ℂ) ^ (k + 1) * (2 * (↑(k + 1) : ℂ)) *
            ((rg.poles.map fun β : ℂ ↦ β ^ k).sum - (rg.zeros.map fun α : ℂ ↦ α ^ k).sum)
        = 2 * ((Polynomial.aeval mu (Polynomial.bernoulli (k + 1)) +
              (↑(k + 1) : ℂ) * mu ^ k) / (lam : ℂ) ^ k +
            (M.map fun p ↦ Polynomial.aeval p.2 (Polynomial.bernoulli (k + 1)) /
              (p.1 : ℂ) ^ k).sum) +
          (-1 : ℂ) ^ (k + 1) * (2 * (↑(k + 1) : ℂ)) *
            (((-1 : ℂ) ^ k * mu ^ k / (lam : ℂ) ^ k +
                (rg.poles.map fun β : ℂ ↦ β ^ k).sum) -
              (rg.zeros.map fun α : ℂ ↦ α ^ k).sum) -
          2 * (↑(k + 1) : ℂ) * mu ^ k / (lam : ℂ) ^ k *
            (1 + (-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ k) := by ring
      _ = _ := by rw [hsign]; ring

/-- Complete invariance of `RationalGammaFactor.basicInvariants` under `FactContractStep`. -/
theorem basicInvariants_eq_of_factContractStep {rg rg' : RationalGammaFactor}
    (h : FactContractStep rg rg') : rg.basicInvariants = rg'.basicInvariants := by
  have hh := hStarInvariant_eq_of_factContractStep h
  rw [factContractStep_def] at h
  obtain ⟨lam, mu, M, _, _, hf, _, _, _, hω, hQ, hf'⟩ := h
  ext n
  · rw [RationalGammaFactor.basicInvariants_invRootNumber,
      RationalGammaFactor.basicInvariants_invRootNumber,
      GammaFactor.invRootNumber_def, GammaFactor.invRootNumber_def, hω, hf, hf']
    simp
  · rw [RationalGammaFactor.basicInvariants_structuralConductor,
      RationalGammaFactor.basicInvariants_structuralConductor,
      GammaFactor.structuralConductor_def, GammaFactor.structuralConductor_def,
      GammaFactor.degree_def, GammaFactor.degree_def,
      GammaFactor.archLambdaProd_def, GammaFactor.archLambdaProd_def, hQ, hf, hf']
    simp
  · simpa using hh n

/-- Invariance of `RationalGammaFactor.basicInvariants` along any finite sequence of
multiplication and factorial moves. -/
theorem basicInvariants_eq_of_formulaReachable {rg rg' : RationalGammaFactor}
    (hreach : FormulaReachable rg rg') :
    rg.basicInvariants = rg'.basicInvariants := by
  rw [formulaReachable_def] at hreach
  induction hreach with
  | refl => rfl
  | @tail b c _ h_bc ih =>
    rw [formulaStep_def] at h_bc
    have h_bc_eq : b.basicInvariants = c.basicInvariants := by
      rcases h_bc with h | h | h | h | h | h
      · exact basicInvariants_eq_of_multStep h
      · exact (basicInvariants_eq_of_multStep h).symm
      · exact basicInvariants_eq_of_factExpandStep h
      · exact (basicInvariants_eq_of_factExpandStep h).symm
      · exact basicInvariants_eq_of_factContractStep h
      · exact (basicInvariants_eq_of_factContractStep h).symm
    exact ih.trans h_bc_eq

end Papers.arxiv_2603_13889
