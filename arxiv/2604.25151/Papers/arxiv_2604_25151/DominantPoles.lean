module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Rivin, "Linear recurrences and
   rational Lambert series", arXiv:2604.25151v1, https://arxiv.org/abs/2604.25151v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2604_25151.RationalSeries

import PaperLib.Algebra.LinearRecurrence.Closure
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Dominant Poles and Root-of-Unity Obstructions for Rational Power Series

This module formalizes the second consequence of the Skolem–Mahler–Lech theorem from Section 3 of
Igor Rivin, *Zero coefficients of rational power series and rational Lambert series*
(`arXiv:2604.25151`), together with its polynomial boundary clarification and irrational-pole
example.

If a complex rational power series `F(z) = ∑ a_n z^n` has infinitely many zero coefficients, then
every finite pole `p₁` of `F` admits a distinct pole `p₂` of equal modulus with `p₁ / p₂` a root
of unity; in particular, whenever `F` is not a polynomial, at least two minimum-modulus poles have
quotient a root of unity. For polynomials (e.g., `F(z) = 1 + z`), infinitely many coefficients
vanish while the pole set is empty.

## Main declarations

* `Papers.«arxiv-2604.25151».poleSet`, `Papers.«arxiv-2604.25151».IsMinModulusPole`: finite poles
  and minimum-modulus poles of a rational function `F : RatFunc K`.
* `Papers.«arxiv-2604.25151».exists_mem_poleSet_ne_and_norm_eq_and_isOfFinOrder`,
  `Papers.«arxiv-2604.25151».exists_isMinModulusPole_ne_and_isOfFinOrder`,
  `Papers.«arxiv-2604.25151».exists_ne_isMinModulusPole_and_isOfFinOrder_of_forall_algebraMap_ne`,
  `Papers.«arxiv-2604.25151».exists_ne_isMinModulusPole_and_isOfFinOrder_iff`,
  `Papers.«arxiv-2604.25151».exists_ne_isMinModulusPole_and_isOfFinOrder_of_infinite_ne_zero`,
  `Papers.«arxiv-2604.25151».not_exists_minModulusPole_isOfFinOrder_one_add_X`: root-of-unity
  pole pairing, sharp non-polynomial existence characterization, and polynomial counterexample
  `1 + X`.
* `Papers.«arxiv-2604.25151».irrationalPolesSeq`,
  `Papers.«arxiv-2604.25151».irrationalPolesRatFunc`,
  `Papers.«arxiv-2604.25151».coe_mk_irrationalPolesSeq`,
  `Papers.«arxiv-2604.25151».poleSet_irrationalPolesRatFunc`,
  `Papers.«arxiv-2604.25151».isMinModulusPole_irrationalPolesRatFunc`,
  `Papers.«arxiv-2604.25151».not_isOfFinOrder_one_div_exp_neg_I_mul`,
  `Papers.«arxiv-2604.25151».irrationalPoles_root_of_unity_pairs`: rational series with coexisting
  irrationally related and root-of-unity-related minimum-modulus poles.

## Source correspondence

* `\label{prop:dominant-poles}`: `exists_mem_poleSet_ne_and_norm_eq_and_isOfFinOrder`,
  `exists_isMinModulusPole_ne_and_isOfFinOrder`,
  `exists_ne_isMinModulusPole_and_isOfFinOrder_of_forall_algebraMap_ne`,
  `exists_ne_isMinModulusPole_and_isOfFinOrder_iff`,
  `exists_ne_isMinModulusPole_and_isOfFinOrder_of_infinite_ne_zero`,
  `not_exists_minModulusPole_isOfFinOrder_one_add_X`
* `\label{ex:irrational-poles}`: `irrationalPolesSeq`, `irrationalPolesRatFunc`,
  `irrationalPolesSeq_two_mul`, `infinite_zeroSet_irrationalPolesSeq`,
  `coe_mk_irrationalPolesSeq`, `poleSet_irrationalPolesRatFunc`,
  `isMinModulusPole_irrationalPolesRatFunc`, `not_isOfFinOrder_one_div_exp_neg_I_mul`,
  `irrationalPoles_root_of_unity_pairs`
-/

public section

namespace Papers.arxiv_2604_25151

open Finset LinearRecurrence Polynomial
open scoped PowerSeries LaurentSeries RatFunc

/-! ### 1. Finite poles and minimum-modulus poles -/

section PoleSet

variable {K : Type*} [Field K]

/-- The set of finite poles in `K` of a rational function `F : RatFunc K`, defined as the root set
in `K` of its normalized monic denominator `F.denom`. -/
noncomputable def poleSet (F : RatFunc K) : Set K :=
  F.denom.rootSet K

/-- Definitional unfolding of `poleSet`. -/
theorem poleSet_def (F : RatFunc K) : poleSet F = F.denom.rootSet K := by
  rfl

@[simp, grind =]
theorem mem_poleSet_iff {F : RatFunc K} {p : K} :
    p ∈ poleSet F ↔ F.denom.eval p = 0 := by
  rw [poleSet_def, Polynomial.mem_rootSet_of_ne F.denom_ne_zero, Polynomial.coe_aeval_eq_eval]

/-- Every rational function has only finitely many finite poles in `K`. -/
theorem finite_poleSet (F : RatFunc K) : (poleSet F).Finite :=
  F.denom.rootSet_finite K

@[simp]
theorem poleSet_algebraMap (P : K[X]) : poleSet (algebraMap K[X] (RatFunc K) P) = ∅ := by
  ext p; simp

@[simp]
theorem poleSet_zero : poleSet (0 : RatFunc K) = ∅ := by
  simpa using poleSet_algebraMap (0 : K[X])

@[simp]
theorem poleSet_one : poleSet (1 : RatFunc K) = ∅ := by
  simpa using poleSet_algebraMap (1 : K[X])

@[simp]
theorem poleSet_C (c : K) : poleSet (RatFunc.C c) = ∅ := by
  rw [← RatFunc.algebraMap_C]; exact poleSet_algebraMap (Polynomial.C c)

@[simp]
theorem poleSet_X : poleSet (RatFunc.X : RatFunc K) = ∅ := by
  rw [← RatFunc.algebraMap_X]; exact poleSet_algebraMap Polynomial.X

end PoleSet

section MinModulusPole

variable {K : Type*} [NormedField K]

/-- A point `p : K` is a pole of minimum modulus of `F : RatFunc K` if `p` belongs to `poleSet F`
and `‖p‖ ≤ ‖q‖` for every `q ∈ poleSet F`. -/
def IsMinModulusPole (F : RatFunc K) (p : K) : Prop :=
  p ∈ poleSet F ∧ ∀ q ∈ poleSet F, ‖p‖ ≤ ‖q‖

/-- Definitional unfolding of `IsMinModulusPole`. -/
theorem isMinModulusPole_def (F : RatFunc K) (p : K) :
    IsMinModulusPole F p = (p ∈ poleSet F ∧ ∀ q ∈ poleSet F, ‖p‖ ≤ ‖q‖) := by
  rfl

@[grind =]
theorem isMinModulusPole_iff {F : RatFunc K} {p : K} :
    IsMinModulusPole F p ↔ p ∈ poleSet F ∧ ∀ q ∈ poleSet F, ‖p‖ ≤ ‖q‖ := by
  rfl

@[simp]
theorem not_isMinModulusPole_algebraMap (P : K[X]) (p : K) :
    ¬ IsMinModulusPole (algebraMap K[X] (RatFunc K) P) p := by
  rw [isMinModulusPole_iff, poleSet_algebraMap]; simp

end MinModulusPole

/-! ### 2. Dominant-pole root-of-unity obstruction -/

private lemma reflect_monic_and_natDegree {K : Type*} [Field K] {D : K[X]} {d : ℕ}
    (hD0 : D.coeff 0 = 1) (hDd : D.natDegree = d) :
    (Polynomial.reflect d D).Monic ∧ (Polynomial.reflect d D).natDegree = d := by
  set P := Polynomial.reflect d D
  have hdeg_le : P.natDegree ≤ d := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [Polynomial.coeff_reflect, revAt_eq_self_of_lt hk]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (hDd ▸ hk)
  have hcoeff_d : P.coeff d = 1 := by
    rw [Polynomial.coeff_reflect, revAt_le le_rfl, Nat.sub_self, hD0]
  have hd_le : d ≤ P.natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_d]; exact one_ne_zero)
  have hdeg : P.natDegree = d := le_antisymm hdeg_le hd_le
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcoeff_d], hdeg⟩

private lemma pow_mul_eval_reflect_inv {K : Type*} [Field K] {D : K[X]} {d : ℕ}
    (hDd : D.natDegree = d) {z : K} (hz : z ≠ 0) :
    z ^ d * (Polynomial.reflect d D).eval z⁻¹ = D.eval z := by
  set P := Polynomial.reflect d D
  have hP_deg : P.natDegree ≤ d := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [Polynomial.coeff_reflect, revAt_eq_self_of_lt hk]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (hDd ▸ hk)
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP_deg),
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hDd.le), Finset.mul_sum]
  have hterms :
      ∑ k ∈ Finset.range (d + 1), z ^ d * (P.coeff k * (z⁻¹) ^ k) =
        ∑ k ∈ Finset.range (d + 1), D.coeff (d - k) * z ^ (d - k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Polynomial.coeff_reflect, revAt_le hk_le,
      show z ^ d = z ^ k * z ^ (d - k) by rw [← pow_add, Nat.add_sub_of_le hk_le]]
    have hinv : z ^ k * (z⁻¹) ^ k = 1 := by rw [← mul_pow, mul_inv_cancel₀ hz, one_pow]
    calc (z ^ k * z ^ (d - k)) * (D.coeff (d - k) * (z⁻¹) ^ k)
        = D.coeff (d - k) * (z ^ k * (z⁻¹) ^ k) * z ^ (d - k) := by ring
      _ = D.coeff (d - k) * z ^ (d - k) := by rw [hinv, mul_one]
  rw [hterms]
  simpa only [Nat.add_succ_sub_one, add_zero] using
    Finset.sum_range_reflect (fun j ↦ D.coeff j * z ^ j) (d + 1)

private lemma coeff_poly_ne_zero_at_reciprocal_pole {E : LinearRecurrence ℂ} {F : RatFunc ℂ}
    {R_rem : ℂ[X]} {v : ℕ → ℂ} {P : ℂ → ℂ[X]} {lam₁ : ℂ}
    (hcop_R : IsCoprime R_rem F.denom)
    (hmul_v : (F.denom : ℂ⟦X⟧) * PowerSeries.mk v = (R_rem : ℂ⟦X⟧))
    (hE_deg : E.charPoly.natDegree = F.denom.natDegree)
    (hP_lt : ∀ θ ∈ E.charPoly.roots, (P θ).degree < E.charPoly.rootMultiplicity θ)
    (hv_closed : ∀ n : ℕ, v n = ∑ θ ∈ E.charPoly.roots.toFinset, (P θ).eval (n : ℂ) * θ ^ n)
    (hlam₁_roots : lam₁ ∈ E.charPoly.roots) :
    P lam₁ ≠ 0 := by
  classical
  intro hP0
  let m : ℕ := E.charPoly.rootMultiplicity lam₁
  have hm_pos : 0 < m :=
    (Polynomial.rootMultiplicity_pos E.charPoly_monic.ne_zero).mpr
      ((Polynomial.mem_roots E.charPoly_monic.ne_zero).mp hlam₁_roots)
  obtain ⟨Q_drop, hfac⟩ := E.charPoly.pow_rootMultiplicity_dvd lam₁
  have hpow_monic : ((Polynomial.X - Polynomial.C lam₁) ^ m).Monic :=
    (Polynomial.monic_X_sub_C lam₁).pow m
  have hQ_drop_monic : Q_drop.Monic := hpow_monic.of_mul_monic_left (hfac ▸ E.charPoly_monic)
  have hdeg_sum : F.denom.natDegree = m + Q_drop.natDegree := by
    rw [← hE_deg, hfac, Polynomial.natDegree_mul hpow_monic.ne_zero hQ_drop_monic.ne_zero,
      Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  let E' : LinearRecurrence ℂ := LinearRecurrence.ofMonic Q_drop
  have hv_sol' : E'.IsSolution v := by
    rw [E'.is_sol_iff_mem_solSpace]
    have hv_sum : v = ∑ θ ∈ E.charPoly.roots.toFinset.erase lam₁,
        fun n : ℕ ↦ (P θ).eval (n : ℂ) * θ ^ n := by
      ext n
      rw [Finset.sum_apply, hv_closed n,
        ← Finset.add_sum_erase _ _ (Multiset.mem_toFinset.mpr hlam₁_roots),
        hP0, Polynomial.eval_zero, zero_mul, zero_add]
    rw [hv_sum]
    refine Submodule.sum_mem _ fun θ hθ ↦ ?_
    obtain ⟨hθ_ne, hθ_in⟩ := Finset.mem_erase.mp hθ
    have hrm_eq : E.charPoly.rootMultiplicity θ = Q_drop.rootMultiplicity θ := by
      rw [hfac, Polynomial.rootMultiplicity_mul
        (mul_ne_zero hpow_monic.ne_zero hQ_drop_monic.ne_zero)]
      have hnot_root : ¬ Polynomial.IsRoot ((Polynomial.X - Polynomial.C lam₁) ^ m) θ := by
        rw [Polynomial.IsRoot.def, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        exact pow_ne_zero m (sub_ne_zero.mpr hθ_ne)
      rw [Polynomial.rootMultiplicity_eq_zero hnot_root, zero_add]
    refine E'.isSolution_eval_mul_pow ?_
    rw [LinearRecurrence.charPoly_ofMonic hQ_drop_monic, ← hrm_eq]
    exact hP_lt θ (Multiset.mem_toFinset.mp hθ_in)
  have hmul_E' : (E'.denomPoly : ℂ⟦X⟧) * PowerSeries.mk v = (E'.numeratorPoly v : ℂ⟦X⟧) :=
    (E'.isSolution_iff_coe_denomPoly_mul_mk_eq_coe_numeratorPoly v).mp hv_sol'
  have hpoly_eq : E'.denomPoly * R_rem = E'.numeratorPoly v * F.denom := by
    apply Polynomial.coe_inj.mp
    rw [Polynomial.coe_mul, Polynomial.coe_mul, ← hmul_v, ← mul_assoc,
      mul_comm (E'.denomPoly : ℂ⟦X⟧) (F.denom : ℂ⟦X⟧), mul_assoc, hmul_E', mul_comm]
  have hdvd_denom : F.denom ∣ E'.denomPoly :=
    hcop_R.symm.dvd_of_dvd_mul_left ⟨E'.numeratorPoly v, by linear_combination hpoly_eq⟩
  have hE'_denom_ne : E'.denomPoly ≠ 0 := fun h0 ↦
    one_ne_zero (α := ℂ) (by simpa [h0] using E'.denomPoly_coeff_zero.symm)
  have hd_le_E' : F.denom.natDegree ≤ E'.denomPoly.natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd_denom hE'_denom_ne
  have hE'_deg_le : E'.denomPoly.natDegree ≤ Q_drop.natDegree :=
    E'.denomPoly_natDegree_le.trans (LinearRecurrence.ofMonic_order Q_drop).le
  omega

private lemma exists_ne_pow_eq_of_arithProg_eq_zero {S : Finset ℂ} {P : ℂ → ℂ[X]} {v : ℕ → ℂ}
    {lam₁ : ℂ} {r M : ℕ} (hM_pos : 0 < M) (hS_ne : ∀ θ ∈ S, θ ≠ 0) (hlam₁_S : lam₁ ∈ S)
    (hPlam₁_ne : P lam₁ ≠ 0)
    (hv_closed : ∀ n : ℕ, v n = ∑ θ ∈ S, (P θ).eval (n : ℂ) * θ ^ n)
    (hv_prog : ∀ n : ℕ, v (r + M * n) = 0) :
    ∃ θ₂ ∈ S, θ₂ ≠ lam₁ ∧ θ₂ ^ M = lam₁ ^ M := by
  classical
  let aff : ℂ[X] := Polynomial.C (M : ℂ) * Polynomial.X + Polynomial.C (r : ℂ)
  let Q_term : ℂ → ℂ[X] := fun θ ↦ Polynomial.C (θ ^ r) * (P θ).comp aff
  have hQ_lam₁_ne : Q_term lam₁ ≠ 0 := by
    refine mul_ne_zero (Polynomial.C_ne_zero.mpr (pow_ne_zero r (hS_ne lam₁ hlam₁_S)))
      fun hcomp0 ↦ hPlam₁_ne ?_
    have hM_C : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
    let aff_inv : ℂ[X] := Polynomial.C (M : ℂ)⁻¹ * (Polynomial.X - Polynomial.C (r : ℂ))
    have hinv : aff.comp aff_inv = Polynomial.X := by
      dsimp only [aff, aff_inv]
      rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.C_comp,
        Polynomial.X_comp, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hM_C, Polynomial.C_1,
        one_mul, sub_add_cancel]
    calc P lam₁ = (P lam₁).comp (aff.comp aff_inv) := by rw [hinv, Polynomial.comp_X]
      _ = ((P lam₁).comp aff).comp aff_inv := (Polynomial.comp_assoc _ _ _).symm
      _ = 0 := by rw [hcomp0, Polynomial.zero_comp]
  let U : Finset ℂ := S.image fun θ ↦ θ ^ M
  have hU_ne : ∀ μ ∈ U, μ ≠ 0 := fun μ hμ ↦ by
    obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.mp hμ; exact pow_ne_zero M (hS_ne θ hθ)
  let R_poly : ℂ → ℂ[X] := fun μ ↦ ∑ θ ∈ S with θ ^ M = μ, Q_term θ
  have hsum_U_zero (n : ℕ) : ∑ μ ∈ U, (R_poly μ).eval (n : ℂ) * μ ^ n = 0 := by
    have hfib : ∑ μ ∈ U, (R_poly μ).eval (n : ℂ) * μ ^ n =
        ∑ θ ∈ S, (Q_term θ).eval (n : ℂ) * (θ ^ M) ^ n := by
      trans ∑ μ ∈ U, ∑ θ ∈ S with θ ^ M = μ, (Q_term θ).eval (n : ℂ) * (θ ^ M) ^ n
      · refine Finset.sum_congr rfl fun μ _ ↦ ?_
        change (Polynomial.evalRingHom (n : ℂ)) (∑ θ ∈ S with θ ^ M = μ, Q_term θ) * μ ^ n = _
        rw [map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun θ hθ ↦ by
          rw [Polynomial.coe_evalRingHom, (Finset.mem_filter.mp hθ).2]
      · exact Finset.sum_fiberwise_of_maps_to (fun θ hθ ↦ Finset.mem_image_of_mem _ hθ) _
    rw [hfib]
    calc ∑ θ ∈ S, (Q_term θ).eval (n : ℂ) * (θ ^ M) ^ n
        = ∑ θ ∈ S, (P θ).eval ((r + M * n : ℕ) : ℂ) * θ ^ (r + M * n) := by
          refine Finset.sum_congr rfl fun θ _ ↦ ?_
          dsimp only [Q_term, aff]
          rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_X,
            show ((M : ℂ) * (n : ℂ) + (r : ℂ)) = ((r + M * n : ℕ) : ℂ) by push_cast; ring,
            ← pow_mul, mul_assoc, mul_comm ((P θ).eval _), ← mul_assoc, ← pow_add, mul_comm]
      _ = v (r + M * n) := (hv_closed (r + M * n)).symm
      _ = 0 := hv_prog n
  have hR_zero : ∀ μ ∈ U, R_poly μ = 0 :=
    TauCeti.eq_zero_of_sum_eval_mul_pow_eq_zero hU_ne hsum_U_zero
  by_contra hno; push Not at hno
  have hsingle : R_poly (lam₁ ^ M) = Q_term lam₁ := Finset.sum_eq_single lam₁
    (fun θ hθ hne ↦ (hno θ (Finset.mem_filter.mp hθ).1 hne (Finset.mem_filter.mp hθ).2).elim)
    (fun hnot ↦ (hnot (Finset.mem_filter.mpr ⟨hlam₁_S, rfl⟩)).elim)
  exact hQ_lam₁_ne (hsingle ▸ hR_zero (lam₁ ^ M) (Finset.mem_image_of_mem _ hlam₁_S))

/-- **Pole pairing under infinitely many zero coefficients.** If `F : RatFunc ℂ` has power-series
expansion `∑ a_n X^n` at `0` with infinitely many zero coefficients, then for every pole
`p₁ ∈ poleSet F`, there exists a pole `p₂ ∈ poleSet F` with `p₂ ≠ p₁`, `‖p₂‖ = ‖p₁‖`, and
`IsOfFinOrder (p₁ / p₂)`. -/
theorem exists_mem_poleSet_ne_and_norm_eq_and_isOfFinOrder {a : ℕ → ℂ} {F : RatFunc ℂ}
    (hF : ((PowerSeries.mk a : ℂ⟦X⟧) : ℂ⸨X⸩) = (F : ℂ⸨X⸩))
    (hinf : {n : ℕ | a n = 0}.Infinite) {p₁ : ℂ} (hp₁ : p₁ ∈ poleSet F) :
    ∃ p₂ ∈ poleSet F, p₂ ≠ p₁ ∧ ‖p₂‖ = ‖p₁‖ ∧ IsOfFinOrder (p₁ / p₂) := by
  classical
  obtain ⟨hreg, hmul_a⟩ := coe_powerSeries_eq_coe_iff_mul_eq.mp hF
  rw [isRegularAtZero_iff] at hreg
  have hp₁_eval : F.denom.eval p₁ = 0 := mem_poleSet_iff.mp hp₁
  have hp₁_ne : p₁ ≠ 0 := by
    rintro rfl
    exact hreg (coeff_zero_eq_eval_zero F.denom ▸ hp₁_eval)
  set d : ℕ := F.denom.natDegree
  let Q_poly : ℂ[X] := F.num /ₘ F.denom
  let R_rem : ℂ[X] := F.num %ₘ F.denom
  have hdiv_mod : F.num = Q_poly * F.denom + R_rem := by
    have h := Polynomial.modByMonic_add_div F.num F.denom
    dsimp only [Q_poly, R_rem]; linear_combination -h
  have hR_deg : R_rem.degree < d := by
    have h := Polynomial.degree_modByMonic_lt F.num F.monic_denom
    rwa [Polynomial.degree_eq_natDegree F.denom_ne_zero] at h
  have hcop_R : IsCoprime R_rem F.denom := by
    obtain ⟨u, w, huw⟩ := F.isCoprime_num_denom
    exact ⟨u, u * Q_poly + w, by linear_combination huw - u * hdiv_mod⟩
  let v : ℕ → ℂ := fun n ↦ a n - Q_poly.coeff n
  have hmul_v : (F.denom : ℂ⟦X⟧) * PowerSeries.mk v = (R_rem : ℂ⟦X⟧) := by
    have hmk_v : PowerSeries.mk v = PowerSeries.mk a - (Q_poly : ℂ⟦X⟧) := by ext n; simp [v]
    rw [hmk_v, mul_sub, hmul_a, ← Polynomial.coe_mul, ← Polynomial.coe_sub,
      show F.num - F.denom * Q_poly = R_rem by linear_combination hdiv_mod]
  let c : ℂ := (F.denom.coeff 0)⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero hreg
  let D : ℂ[X] := Polynomial.C c * F.denom
  have hD0 : D.coeff 0 = 1 := by rw [Polynomial.coeff_C_mul]; exact inv_mul_cancel₀ hreg
  have hDd : D.natDegree = d := Polynomial.natDegree_C_mul hc_ne
  set P_char : ℂ[X] := Polynomial.reflect d D
  obtain ⟨hP_monic, hP_deg⟩ := reflect_monic_and_natDegree hD0 hDd
  let E : LinearRecurrence ℂ := LinearRecurrence.ofMonic P_char
  have hE_ord : E.order = d := (LinearRecurrence.ofMonic_order P_char).trans hP_deg
  have hE_char : E.charPoly = P_char := LinearRecurrence.charPoly_ofMonic hP_monic
  have hE_denom : E.denomPoly = D := by
    rw [E.denomPoly_eq_reflect, hE_ord, hE_char]
    ext k; rw [Polynomial.coeff_reflect, Polynomial.coeff_reflect, revAt_invol]
  have hE_c0 : E.charPoly.coeff 0 ≠ 0 := by
    rw [hE_char, Polynomial.coeff_reflect, revAt_zero]
    change (Polynomial.C c * F.denom).coeff d ≠ 0
    rw [Polynomial.coeff_C_mul, show F.denom.coeff d = 1 from F.monic_denom.coeff_natDegree,
      mul_one]
    exact hc_ne
  have hv_sol : E.IsSolution v := by
    rw [E.isSolution_iff_exists_degree_lt_coe_denomPoly_mul_mk_eq]
    refine ⟨Polynomial.C c * R_rem, ?_, ?_⟩
    · rw [hE_ord, Polynomial.degree_C_mul hc_ne]; exact hR_deg
    · rw [hE_denom, Polynomial.coe_mul, Polynomial.coe_mul, mul_assoc, hmul_v]
  obtain ⟨P, hP_lt, hv_closed⟩ :=
    E.exists_eq_sum_eval_mul_pow (IsAlgClosed.splits E.charPoly) hE_c0 hv_sol
  let lam₁ : ℂ := p₁⁻¹
  have hlam₁_ne : lam₁ ≠ 0 := inv_ne_zero hp₁_ne
  have hlam₁_roots : lam₁ ∈ E.charPoly.roots := by
    rw [Polynomial.mem_roots E.charPoly_monic.ne_zero, Polynomial.IsRoot.def, hE_char]
    have hid := pow_mul_eval_reflect_inv hDd hp₁_ne
    have hD_p₁ : D.eval p₁ = 0 := by simp [D, hp₁_eval]
    exact (mul_eq_zero.mp (hD_p₁ ▸ hid)).resolve_left (pow_ne_zero d hp₁_ne)
  have hPlam₁_ne : P lam₁ ≠ 0 :=
    coeff_poly_ne_zero_at_reciprocal_pole hcop_R hmul_v (hE_char ▸ hP_deg) hP_lt hv_closed
      hlam₁_roots
  obtain ⟨F_fin, P_prog, hP_pos, hZ_eq⟩ :=
    (isSkolemZeroSet_iff _).mp (isSkolemZeroSet_zeroSet_of_coe_mk_eq hF)
  have hP_nonempty : P_prog.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl; exact hinf (by rw [hZ_eq]; simp)
  obtain ⟨⟨a₀, M⟩, hpP⟩ := hP_nonempty
  have hM_pos : 0 < M := hP_pos (a₀, M) hpP
  let K₀ : ℕ := Q_poly.natDegree + 1
  let r : ℕ := a₀ + M * K₀
  have hv_prog (n : ℕ) : v (r + M * n) = 0 := by
    have ha_zero : a (r + M * n) = 0 := by
      have hmem : a₀ + M * (K₀ + n) ∈ {k : ℕ | a k = 0} := by
        rw [hZ_eq]; exact Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨(a₀, M), hpP, ⟨K₀ + n, rfl⟩⟩)
      rwa [show r + M * n = a₀ + M * (K₀ + n) by dsimp only [r]; ring]
    have hQ_zero : Q_poly.coeff (r + M * n) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by dsimp only [r, K₀]; nlinarith)
    simp [v, ha_zero, hQ_zero]
  set S : Finset ℂ := E.charPoly.roots.toFinset
  have hS_ne : ∀ θ ∈ S, θ ≠ 0 := by
    rintro θ hθ rfl
    have hev : E.charPoly.eval 0 = 0 :=
      (Polynomial.mem_roots E.charPoly_monic.ne_zero).mp (Multiset.mem_toFinset.mp hθ)
    exact hE_c0 (coeff_zero_eq_eval_zero E.charPoly ▸ hev)
  obtain ⟨θ₂, hθ₂_S, hθ₂_ne, hθ₂_pow⟩ :=
    exists_ne_pow_eq_of_arithProg_eq_zero hM_pos hS_ne (Multiset.mem_toFinset.mpr hlam₁_roots)
      hPlam₁_ne hv_closed hv_prog
  have hθ₂_nz : θ₂ ≠ 0 := hS_ne θ₂ hθ₂_S
  let p₂ : ℂ := θ₂⁻¹
  have hp₂_nz : p₂ ≠ 0 := inv_ne_zero hθ₂_nz
  have hp₂_pole : p₂ ∈ poleSet F := by
    rw [mem_poleSet_iff]
    have hθ₂_eval : P_char.eval θ₂ = 0 := by
      rw [← hE_char]
      exact (Polynomial.mem_roots E.charPoly_monic.ne_zero).mp (Multiset.mem_toFinset.mp hθ₂_S)
    have hid := pow_mul_eval_reflect_inv hDd hp₂_nz
    rw [show p₂⁻¹ = θ₂ from inv_inv θ₂, hθ₂_eval, mul_zero] at hid
    exact (mul_eq_zero.mp (by simpa [D] using hid.symm : c * F.denom.eval p₂ = 0)).resolve_left
      hc_ne
  have hp₂_ne_p₁ : p₂ ≠ p₁ := fun heq ↦ hθ₂_ne <| by
    calc θ₂ = p₂⁻¹ := (inv_inv θ₂).symm
      _ = lam₁ := by rw [heq]
  have hnorm_eq : ‖p₂‖ = ‖p₁‖ := by
    have hnorm_θ : ‖θ₂‖ = ‖lam₁‖ :=
      (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hM_pos.ne').mp
        (by rw [← norm_pow, ← norm_pow, hθ₂_pow])
    calc ‖p₂‖ = ‖θ₂‖⁻¹ := norm_inv θ₂
      _ = ‖lam₁‖⁻¹ := by rw [hnorm_θ]
      _ = ‖p₁‖ := by simp [lam₁]
  have hfin_ord : IsOfFinOrder (p₁ / p₂) := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨M, hM_pos, ?_⟩
    have hdiv_eq : p₁ / p₂ = θ₂ / lam₁ := by
      dsimp only [p₂, lam₁]; field_simp [hp₁_ne, hθ₂_nz]
    rw [hdiv_eq, div_pow, hθ₂_pow, div_self (pow_ne_zero M hlam₁_ne)]
  exact ⟨p₂, hp₂_pole, hp₂_ne_p₁, hnorm_eq, hfin_ord⟩

/-- **Unconditional universal dominant-pole root-of-unity theorem.** If `F : RatFunc ℂ` has
power-series expansion `∑ a_n X^n` at `0` with infinitely many zero coefficients, then every pole
`p₁` of `F` of minimum modulus admits a distinct pole `p₂` of `F` of minimum modulus whose ratio
`p₁ / p₂` is a root of unity (`IsOfFinOrder (p₁ / p₂)`). -/
theorem exists_isMinModulusPole_ne_and_isOfFinOrder {a : ℕ → ℂ} {F : RatFunc ℂ}
    (hF : ((PowerSeries.mk a : ℂ⟦X⟧) : ℂ⸨X⸩) = (F : ℂ⸨X⸩))
    (hinf : {n : ℕ | a n = 0}.Infinite) {p₁ : ℂ} (hp₁ : IsMinModulusPole F p₁) :
    ∃ p₂ : ℂ, p₂ ≠ p₁ ∧ IsMinModulusPole F p₂ ∧ IsOfFinOrder (p₁ / p₂) := by
  obtain ⟨hp₁_pole, hp₁_min⟩ := isMinModulusPole_iff.mp hp₁
  obtain ⟨p₂, hp₂_pole, hp₂_ne, hnorm, hord⟩ :=
    exists_mem_poleSet_ne_and_norm_eq_and_isOfFinOrder hF hinf hp₁_pole
  exact ⟨p₂, hp₂_ne, isMinModulusPole_iff.mpr ⟨hp₂_pole, fun q hq ↦ hnorm ▸ hp₁_min q hq⟩, hord⟩

/-- **Existential dominant-pole root-of-unity theorem for non-polynomial rational functions.** If
`F : RatFunc ℂ` is not a polynomial, has power-series expansion `∑ a_n X^n` at `0`, and satisfies
`a n = 0` for infinitely many `n`, then `F` has at least two distinct poles of minimum modulus whose
quotient is a root of unity. -/
theorem exists_ne_isMinModulusPole_and_isOfFinOrder_of_forall_algebraMap_ne {a : ℕ → ℂ}
    {F : RatFunc ℂ} (hF : ((PowerSeries.mk a : ℂ⟦X⟧) : ℂ⸨X⸩) = (F : ℂ⸨X⸩))
    (hinf : {n : ℕ | a n = 0}.Infinite)
    (hnonpoly : ∀ P : ℂ[X], algebraMap ℂ[X] (RatFunc ℂ) P ≠ F) :
    ∃ p₁ p₂ : ℂ,
      p₁ ≠ p₂ ∧ IsMinModulusPole F p₁ ∧ IsMinModulusPole F p₂ ∧ IsOfFinOrder (p₁ / p₂) := by
  have hdenom_ne_one : F.denom ≠ 1 := fun h1 ↦ hnonpoly F.num <| by
    conv_rhs => rw [← F.num_div_denom, h1, map_one, div_one]
  have hdeg_pos : 0 < F.denom.natDegree := by
    by_contra hle
    exact hdenom_ne_one
      (Polynomial.eq_one_of_monic_natDegree_zero F.monic_denom (Nat.eq_zero_of_not_pos hle))
  have hdeg_ne_zero : F.denom.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree F.denom_ne_zero]; exact_mod_cast hdeg_pos.ne'
  obtain ⟨p₀, hp₀_root⟩ := IsAlgClosed.exists_root F.denom hdeg_ne_zero
  let S_fin : Finset ℂ := (finite_poleSet F).toFinset
  obtain ⟨p₁, hp₁_mem, hp₁_min⟩ := S_fin.exists_min_image (fun q : ℂ ↦ ‖q‖)
    ⟨p₀, (finite_poleSet F).mem_toFinset.mpr (mem_poleSet_iff.mpr hp₀_root)⟩
  have hp₁_minPole : IsMinModulusPole F p₁ :=
    isMinModulusPole_iff.mpr ⟨(finite_poleSet F).mem_toFinset.mp hp₁_mem,
      fun q hq ↦ hp₁_min q ((finite_poleSet F).mem_toFinset.mpr hq)⟩
  obtain ⟨p₂, hp₂_ne, hp₂_minPole, hord⟩ :=
    exists_isMinModulusPole_ne_and_isOfFinOrder hF hinf hp₁_minPole
  exact ⟨p₁, p₂, hp₂_ne.symm, hp₁_minPole, hp₂_minPole, hord⟩

/-- **Sharp characterization of the existential dominant-pole property.** For `F : RatFunc ℂ` with
power-series expansion `∑ a_n X^n` at `0` having infinitely many zero coefficients, `F` possesses
two distinct minimum-modulus poles with finite-order quotient if and only if `F` is not a
polynomial. -/
theorem exists_ne_isMinModulusPole_and_isOfFinOrder_iff {a : ℕ → ℂ} {F : RatFunc ℂ}
    (hF : ((PowerSeries.mk a : ℂ⟦X⟧) : ℂ⸨X⸩) = (F : ℂ⸨X⸩))
    (hinf : {n : ℕ | a n = 0}.Infinite) :
    (∃ p₁ p₂ : ℂ,
      p₁ ≠ p₂ ∧ IsMinModulusPole F p₁ ∧ IsMinModulusPole F p₂ ∧ IsOfFinOrder (p₁ / p₂)) ↔
      (∀ P : ℂ[X], algebraMap ℂ[X] (RatFunc ℂ) P ≠ F) := by
  refine ⟨?_, exists_ne_isMinModulusPole_and_isOfFinOrder_of_forall_algebraMap_ne hF hinf⟩
  rintro ⟨p₁, -, -, hp₁, -, -⟩ P rfl
  exact not_isMinModulusPole_algebraMap P p₁ hp₁

/-- If `F : RatFunc ℂ` has power-series expansion `∑ a_n X^n` at `0` with both infinitely many zero
coefficients and infinitely many nonzero coefficients, then `F` has at least two distinct poles of
minimum modulus whose quotient is a root of unity. -/
theorem exists_ne_isMinModulusPole_and_isOfFinOrder_of_infinite_ne_zero {a : ℕ → ℂ}
    {F : RatFunc ℂ} (hF : ((PowerSeries.mk a : ℂ⟦X⟧) : ℂ⸨X⸩) = (F : ℂ⸨X⸩))
    (hinf_zero : {n : ℕ | a n = 0}.Infinite) (hinf_nz : {n : ℕ | a n ≠ 0}.Infinite) :
    ∃ p₁ p₂ : ℂ,
      p₁ ≠ p₂ ∧ IsMinModulusPole F p₁ ∧ IsMinModulusPole F p₂ ∧ IsOfFinOrder (p₁ / p₂) := by
  refine exists_ne_isMinModulusPole_and_isOfFinOrder_of_forall_algebraMap_ne hF hinf_zero
    fun P hP ↦ hinf_nz ?_
  rw [← hP, ← RatFunc.coePolynomial_eq_algebraMap, ← RatFunc.coe_coe] at hF
  have hmk : PowerSeries.mk a = (P : ℂ⟦X⟧) := HahnSeries.ofPowerSeries_injective hF
  refine (Finset.range (P.natDegree + 1)).finite_toSet.subset fun n hn ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hge
  have ha_eq : a n = P.coeff n := by simpa using congrArg (PowerSeries.coeff n) hmk
  exact hn (ha_eq.trans (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)))

/-- **Polynomial boundary witness (`F = 1 + X`).** The polynomial `1 + X ∈ RatFunc ℂ` has
power-series coefficients `a n = (1 + X).coeff n` vanishing for infinitely many `n`, yet has empty
finite pole set and therefore no pair of minimum-modulus poles. -/
theorem not_exists_minModulusPole_isOfFinOrder_one_add_X :
    let F : RatFunc ℂ := 1 + RatFunc.X
    let a : ℕ → ℂ := fun n ↦ (1 + Polynomial.X : ℂ[X]).coeff n
    ((PowerSeries.mk a : ℂ⟦X⟧) : ℂ⸨X⸩) = (F : ℂ⸨X⸩) ∧
      {n : ℕ | a n = 0}.Infinite ∧
      poleSet F = ∅ ∧
      ¬ ∃ p₁ p₂ : ℂ,
          p₁ ≠ p₂ ∧ IsMinModulusPole F p₁ ∧ IsMinModulusPole F p₂ ∧ IsOfFinOrder (p₁ / p₂) := by
  intro F a
  have hF_alg : F = algebraMap ℂ[X] (RatFunc ℂ) (1 + Polynomial.X) := by simp [F]
  have hmk : PowerSeries.mk a = ((1 + Polynomial.X : ℂ[X]) : ℂ⟦X⟧) := by
    ext n; rw [PowerSeries.coeff_mk, Polynomial.coeff_coe]
  have hcoe : ((PowerSeries.mk a : ℂ⟦X⟧) : ℂ⸨X⸩) = (F : ℂ⸨X⸩) := by
    rw [hmk, hF_alg, ← RatFunc.coePolynomial_eq_algebraMap]
    exact RatFunc.coe_coe (1 + Polynomial.X)
  have hinf : {n : ℕ | a n = 0}.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ k + 2)
      (fun x y h ↦ by dsimp only at h; omega) fun k ↦ ?_
    change (1 + Polynomial.X : ℂ[X]).coeff (k + 2) = 0
    rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
      ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  refine ⟨hcoe, hinf, hF_alg ▸ poleSet_algebraMap _, ?_⟩
  rintro ⟨p₁, -, -, hp₁, -, -⟩
  exact not_isMinModulusPole_algebraMap (1 + Polynomial.X) p₁ (hF_alg ▸ hp₁)

/-! ### 3. Coexisting irrationally related dominant poles -/

private lemma coe_mk_geom_pow_poles {K : Type*} [Field K] (α : K) :
    ((PowerSeries.mk (fun n ↦ α ^ n) : K⟦X⟧) : K⸨X⸩) =
      (((1 - RatFunc.C α * RatFunc.X)⁻¹ : RatFunc K) : K⸨X⸩) := by
  let Q : K[X] := 1 - Polynomial.C α * Polynomial.X
  have hQ0 : Q.coeff 0 = 1 := by simp [Q]
  have hmul : (Q : K⟦X⟧) * PowerSeries.mk (fun n ↦ α ^ n) = (1 : K⟦X⟧) := by
    ext n
    cases n with
    | zero => simp [Q]
    | succ m =>
      have hcoe : (Q : K⟦X⟧) = 1 - PowerSeries.C α * PowerSeries.X := by simp [Q]
      rw [hcoe, sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, mul_assoc,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
        PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m), pow_succ', sub_self]
  have hQ_ne : Q ≠ 0 := fun h ↦ one_ne_zero (α := K) (by simpa [h] using hQ0.symm)
  have hQ_laurent : ((Q : K⟦X⟧) : K⸨X⸩) ≠ 0 := fun h0 ↦ by
    rw [← PowerSeries.coe_zero] at h0
    exact hQ_ne (Polynomial.coe_eq_zero_iff.mp (HahnSeries.ofPowerSeries_injective h0))
  have hR_eq : ((1 - RatFunc.C α * RatFunc.X)⁻¹ : RatFunc K) =
      algebraMap K[X] (RatFunc K) 1 / algebraMap K[X] (RatFunc K) Q := by simp [Q, one_div]
  rw [hR_eq]
  change (PowerSeries.mk (fun n ↦ α ^ n) : K⸨X⸩) = algebraMap (RatFunc K) K⸨X⸩ _
  rw [map_div₀, ← RatFunc.coePolynomial_eq_algebraMap,
    ← RatFunc.coePolynomial_eq_algebraMap, ← RatFunc.coe_coe, ← RatFunc.coe_coe,
    eq_div_iff hQ_laurent, mul_comm, ← PowerSeries.coe_mul, hmul, Polynomial.coe_one]

/-- The sequence `a_n = (1 - (-1)^n) * (1 + exp (i * n * θ))` attached to an angle `θ : ℝ`. -/
noncomputable def irrationalPolesSeq (θ : ℝ) (n : ℕ) : ℂ :=
  (1 - (-1 : ℂ) ^ n) * (1 + Complex.exp (Complex.I * ↑n * ↑θ))

/-- Definitional unfolding of `irrationalPolesSeq`. -/
theorem irrationalPolesSeq_def (θ : ℝ) :
    irrationalPolesSeq θ =
      fun n : ℕ ↦ (1 - (-1 : ℂ) ^ n) * (1 + Complex.exp (Complex.I * ↑n * ↑θ)) := by
  rfl

@[simp, grind =]
theorem irrationalPolesSeq_apply (θ : ℝ) (n : ℕ) :
    irrationalPolesSeq θ n = (1 - (-1 : ℂ) ^ n) * (1 + Complex.exp (Complex.I * ↑n * ↑θ)) := by
  rfl

/-- The rational generating function
`(1 - X)⁻¹ + (1 - e^{iθ} X)⁻¹ - (1 + X)⁻¹ - (1 + e^{iθ} X)⁻¹` in `RatFunc ℂ`. -/
noncomputable def irrationalPolesRatFunc (θ : ℝ) : RatFunc ℂ :=
  (1 - RatFunc.X)⁻¹ +
    (1 - RatFunc.C (Complex.exp (Complex.I * ↑θ)) * RatFunc.X)⁻¹ -
    (1 + RatFunc.X)⁻¹ -
    (1 + RatFunc.C (Complex.exp (Complex.I * ↑θ)) * RatFunc.X)⁻¹

/-- Definitional unfolding of `irrationalPolesRatFunc`. -/
theorem irrationalPolesRatFunc_def (θ : ℝ) :
    irrationalPolesRatFunc θ =
      (1 - RatFunc.X)⁻¹ +
        (1 - RatFunc.C (Complex.exp (Complex.I * ↑θ)) * RatFunc.X)⁻¹ -
        (1 + RatFunc.X)⁻¹ -
        (1 + RatFunc.C (Complex.exp (Complex.I * ↑θ)) * RatFunc.X)⁻¹ := by
  rfl

/-- Every even-index term `irrationalPolesSeq θ (2 * m)` vanishes. -/
theorem irrationalPolesSeq_two_mul (θ : ℝ) (m : ℕ) :
    irrationalPolesSeq θ (2 * m) = 0 := by
  rw [irrationalPolesSeq_apply, pow_mul]; norm_num

/-- For every `θ : ℝ`, the sequence `irrationalPolesSeq θ` vanishes infinitely often. -/
theorem infinite_zeroSet_irrationalPolesSeq (θ : ℝ) :
    {n : ℕ | irrationalPolesSeq θ n = 0}.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ 2 * m)
    (fun x y h ↦ by dsimp only at h; omega) (irrationalPolesSeq_two_mul θ)

/-- Generating-function identity for `irrationalPolesSeq θ` and `irrationalPolesRatFunc θ` in
`ℂ⸨X⸩`. -/
theorem coe_mk_irrationalPolesSeq (θ : ℝ) :
    ((PowerSeries.mk (irrationalPolesSeq θ) : ℂ⟦X⟧) : ℂ⸨X⸩) =
      (irrationalPolesRatFunc θ : ℂ⸨X⸩) := by
  let w : ℂ := Complex.exp (Complex.I * ↑θ)
  have hmk : PowerSeries.mk (irrationalPolesSeq θ) =
      PowerSeries.mk (fun n ↦ (1 : ℂ) ^ n) + PowerSeries.mk (fun n ↦ w ^ n) -
        PowerSeries.mk (fun n ↦ (-1 : ℂ) ^ n) - PowerSeries.mk (fun n ↦ (-w) ^ n) := by
    ext n
    simp only [map_sub, map_add, PowerSeries.coeff_mk, irrationalPolesSeq_apply]
    have hw_pow : w ^ n = Complex.exp (Complex.I * ↑n * ↑θ) := by
      dsimp only [w]; rw [← Complex.exp_nat_mul]; exact congrArg Complex.exp (by ring)
    have hneg_w : (-w) ^ n = (-1 : ℂ) ^ n * w ^ n := by rw [← mul_pow, neg_one_mul]
    rw [one_pow, hneg_w, hw_pow]; ring
  rw [hmk, PowerSeries.coe_sub, PowerSeries.coe_sub, PowerSeries.coe_add,
    coe_mk_geom_pow_poles (1 : ℂ), coe_mk_geom_pow_poles w, coe_mk_geom_pow_poles (-1 : ℂ),
    coe_mk_geom_pow_poles (-w), irrationalPolesRatFunc_def,
    map_sub (algebraMap (RatFunc ℂ) ℂ⸨X⸩), map_sub (algebraMap (RatFunc ℂ) ℂ⸨X⸩),
    map_add (algebraMap (RatFunc ℂ) ℂ⸨X⸩)]
  congr 3
  · simp
  · simp [sub_eq_add_neg]
  · simp [w, sub_eq_add_neg]

private lemma exp_mul_I_pow_ne_one_of_irrational {θ : ℝ} (hθ : Irrational (θ / Real.pi))
    {m : ℕ} (hm : 0 < m) :
    Complex.exp (Complex.I * ↑θ) ^ m ≠ 1 := by
  intro h1
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
  obtain ⟨k, hk⟩ := h1
  have hI_cancel : (↑m * ↑θ : ℂ) = ↑k * (2 * ↑Real.pi) :=
    mul_right_cancel₀ Complex.I_ne_zero (by linear_combination hk)
  have hreal : (m : ℝ) * θ = (k : ℝ) * (2 * Real.pi) := by exact_mod_cast hI_cancel
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hdiv : θ / Real.pi = ((2 * k : ℤ) : ℝ) / ((m : ℤ) : ℝ) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    push_cast; field_simp [hm_ne, hpi]; linarith
  exact hθ.ne_rational (2 * k) (m : ℤ) hdiv

/-- When `θ / π` is irrational, the finite pole set of `irrationalPolesRatFunc θ` consists of the
four points `1`, `-1`, `exp (-i * θ)`, and `-exp (-i * θ)`. -/
theorem poleSet_irrationalPolesRatFunc {θ : ℝ} (hθ : Irrational (θ / Real.pi)) :
    poleSet (irrationalPolesRatFunc θ) =
      {1, -1, Complex.exp (-Complex.I * ↑θ), -Complex.exp (-Complex.I * ↑θ)} := by
  let w : ℂ := Complex.exp (Complex.I * ↑θ)
  let u : ℂ := Complex.exp (-Complex.I * ↑θ)
  have hwu : w * u = 1 := by dsimp only [w, u]; rw [← Complex.exp_add]; simp
  have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
  have hw2_ne_one : w ^ 2 ≠ 1 := exp_mul_I_pow_ne_one_of_irrational hθ (by omega)
  have hu2_ne_one : u ^ 2 ≠ 1 := fun hu2 ↦ hw2_ne_one <| by
    have hprod : w ^ 2 * u ^ 2 = 1 := by rw [← mul_pow, hwu, one_pow]
    rwa [hu2, mul_one] at hprod
  let N_poly : ℂ[X] :=
    2 * Polynomial.X * (1 - Polynomial.C w ^ 2 * Polynomial.X ^ 2) +
      2 * Polynomial.C w * Polynomial.X * (1 - Polynomial.X ^ 2)
  let D_poly : ℂ[X] :=
    ((1 - Polynomial.X) * (1 + Polynomial.X)) *
      ((1 - Polynomial.C w * Polynomial.X) * (1 + Polynomial.C w * Polynomial.X))
  have hlin_alg_ne (α : ℂ) :
      algebraMap ℂ[X] (RatFunc ℂ) (1 - Polynomial.C α * Polynomial.X) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (RatFunc.algebraMap_injective ℂ)]
    exact fun h0 ↦ one_ne_zero (α := ℂ) (by simpa using congrArg (fun p : ℂ[X] ↦ p.coeff 0) h0)
  have h1ne : (1 - RatFunc.X : RatFunc ℂ) ≠ 0 := by simpa using hlin_alg_ne 1
  have h2ne : (1 + RatFunc.X : RatFunc ℂ) ≠ 0 := by
    simpa [sub_eq_add_neg] using hlin_alg_ne (-1)
  have h3ne : (1 - RatFunc.C w * RatFunc.X : RatFunc ℂ) ≠ 0 := by simpa using hlin_alg_ne w
  have h4ne : (1 + RatFunc.C w * RatFunc.X : RatFunc ℂ) ≠ 0 := by
    simpa [sub_eq_add_neg] using hlin_alg_ne (-w)
  have hD_map : algebraMap ℂ[X] (RatFunc ℂ) D_poly =
      ((1 - RatFunc.X) * (1 + RatFunc.X)) *
        ((1 - RatFunc.C w * RatFunc.X) * (1 + RatFunc.C w * RatFunc.X)) := by
    dsimp only [D_poly]; simp
  have hD_alg_ne : algebraMap ℂ[X] (RatFunc ℂ) D_poly ≠ 0 := by
    rw [hD_map]; exact mul_ne_zero (mul_ne_zero h1ne h2ne) (mul_ne_zero h3ne h4ne)
  have hF_frac : irrationalPolesRatFunc θ =
      algebraMap ℂ[X] (RatFunc ℂ) N_poly / algebraMap ℂ[X] (RatFunc ℂ) D_poly := by
    have hN_map : algebraMap ℂ[X] (RatFunc ℂ) N_poly =
        2 * RatFunc.X * (1 - RatFunc.C w ^ 2 * RatFunc.X ^ 2) +
          2 * RatFunc.C w * RatFunc.X * (1 - RatFunc.X ^ 2) := by
      dsimp only [N_poly]; simp [map_ofNat]
    have hpair1 : (1 - RatFunc.X : RatFunc ℂ)⁻¹ - (1 + RatFunc.X)⁻¹ =
        2 * RatFunc.X / ((1 - RatFunc.X) * (1 + RatFunc.X)) := by
      rw [inv_sub_inv h1ne h2ne]; congr 1; ring
    have hpair2 :
        (1 - RatFunc.C w * RatFunc.X)⁻¹ - (1 + RatFunc.C w * RatFunc.X)⁻¹ =
          2 * RatFunc.C w * RatFunc.X /
            ((1 - RatFunc.C w * RatFunc.X) * (1 + RatFunc.C w * RatFunc.X)) := by
      rw [inv_sub_inv h3ne h4ne]; congr 1; ring
    have hrearr : irrationalPolesRatFunc θ =
        ((1 - RatFunc.X)⁻¹ - (1 + RatFunc.X)⁻¹) +
          ((1 - RatFunc.C w * RatFunc.X)⁻¹ - (1 + RatFunc.C w * RatFunc.X)⁻¹) := by
      rw [irrationalPolesRatFunc_def]; dsimp only [w]; ring
    rw [hrearr, hpair1, hpair2, div_add_div _ _ (mul_ne_zero h1ne h2ne) (mul_ne_zero h3ne h4ne),
      hN_map, hD_map]
    congr 1; ring
  set F := irrationalPolesRatFunc θ
  have hF_denom_alg : algebraMap ℂ[X] (RatFunc ℂ) F.denom ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr F.denom_ne_zero
  have hcross : F.num * D_poly = N_poly * F.denom := by
    apply RatFunc.algebraMap_injective ℂ
    rw [map_mul (algebraMap ℂ[X] (RatFunc ℂ)) F.num D_poly,
      map_mul (algebraMap ℂ[X] (RatFunc ℂ)) N_poly F.denom,
      ← div_eq_div_iff hF_denom_alg hD_alg_ne, F.num_div_denom, hF_frac]
  have hD_roots (z : ℂ) : D_poly.eval z = 0 ↔ z = 1 ∨ z = -1 ∨ z = u ∨ z = -u := by
    dsimp only [D_poly]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero]
    have h1 : (1 - z = 0) ↔ z = 1 := by rw [sub_eq_zero, eq_comm]
    have h2 : (1 + z = 0) ↔ z = -1 := ⟨fun h ↦ by linear_combination h, fun h ↦ by rw [h]; ring⟩
    have h3 : (1 - w * z = 0) ↔ z = u :=
      ⟨fun h ↦ mul_left_cancel₀ hw_ne (by linear_combination -h - hwu),
        fun h ↦ by rw [h, hwu, sub_self]⟩
    have h4 : (1 + w * z = 0) ↔ z = -u :=
      ⟨fun h ↦ mul_left_cancel₀ hw_ne (by linear_combination h + hwu),
        fun h ↦ by rw [h, mul_neg, hwu, add_neg_cancel]⟩
    rw [h1, h2, h3, h4]; tauto
  have hN_ne_zero : ∀ z : ℂ, (z = 1 ∨ z = -1 ∨ z = u ∨ z = -u) → N_poly.eval z ≠ 0 := by
    have hN_eval (z : ℂ) :
        N_poly.eval z = 2 * z * (1 - w ^ 2 * z ^ 2) + 2 * w * z * (1 - z ^ 2) := by
      dsimp only [N_poly]; simp
    have h1mw2 : 1 - w ^ 2 ≠ 0 := sub_ne_zero.mpr hw2_ne_one.symm
    have h1mu2 : 1 - u ^ 2 ≠ 0 := sub_ne_zero.mpr hu2_ne_one.symm
    have hw2u2 : w ^ 2 * u ^ 2 = 1 := by rw [← mul_pow, hwu, one_pow]
    rintro z (rfl | rfl | rfl | rfl) <;> rw [hN_eval]
    · rw [show 2 * (1 : ℂ) * (1 - w ^ 2 * 1 ^ 2) + 2 * w * 1 * (1 - 1 ^ 2) =
        2 * (1 - w ^ 2) by ring]
      exact mul_ne_zero two_ne_zero h1mw2
    · rw [show 2 * (-1 : ℂ) * (1 - w ^ 2 * (-1) ^ 2) + 2 * w * (-1) * (1 - (-1) ^ 2) =
        (-2 : ℂ) * (1 - w ^ 2) by ring]
      exact mul_ne_zero (by norm_num) h1mw2
    · rw [show 2 * u * (1 - w ^ 2 * u ^ 2) + 2 * w * u * (1 - u ^ 2) =
        2 * (1 - u ^ 2) by linear_combination -2 * u * hw2u2 + 2 * (1 - u ^ 2) * hwu]
      exact mul_ne_zero two_ne_zero h1mu2
    · rw [show 2 * (-u) * (1 - w ^ 2 * (-u) ^ 2) + 2 * w * (-u) * (1 - (-u) ^ 2) =
        (-2 : ℂ) * (1 - u ^ 2) by linear_combination 2 * u * hw2u2 - 2 * (1 - u ^ 2) * hwu]
      exact mul_ne_zero (by norm_num) h1mu2
  ext z
  rw [mem_poleSet_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  have hcross_z : F.num.eval z * D_poly.eval z = N_poly.eval z * F.denom.eval z := by
    have hev := congrArg (Polynomial.evalRingHom z) hcross
    simpa only [map_mul, Polynomial.coe_evalRingHom] using hev
  constructor
  · intro hden_z
    have hnum_nz : F.num.eval z ≠ 0 := fun hnum_z ↦ by
      obtain ⟨a_c, b_c, hab⟩ := F.isCoprime_num_denom
      have hev := congrArg (Polynomial.eval z) hab
      simp [hnum_z, hden_z] at hev
    rw [hden_z, mul_zero] at hcross_z
    exact (hD_roots z).mp ((mul_eq_zero.mp hcross_z).resolve_left hnum_nz)
  · intro hz_mem
    rw [(hD_roots z).mpr hz_mem, mul_zero] at hcross_z
    exact (mul_eq_zero.mp hcross_z.symm).resolve_left (hN_ne_zero z hz_mem)

/-- When `θ / π` is irrational, the four points `1`, `-1`, `exp (-i * θ)`, and `-exp (-i * θ)` are
pairwise distinct minimum-modulus poles of `irrationalPolesRatFunc θ`, all of modulus `1`. -/
theorem isMinModulusPole_irrationalPolesRatFunc {θ : ℝ} (hθ : Irrational (θ / Real.pi)) :
    let u : ℂ := Complex.exp (-Complex.I * ↑θ)
    let F : RatFunc ℂ := irrationalPolesRatFunc θ
    ([1, -1, u, -u] : List ℂ).Nodup ∧
      IsMinModulusPole F 1 ∧
      IsMinModulusPole F (-1) ∧
      IsMinModulusPole F u ∧
      IsMinModulusPole F (-u) ∧
      ∀ q ∈ poleSet F, ‖q‖ = 1 := by
  intro u F
  have hpole : poleSet F = {1, -1, u, -u} := poleSet_irrationalPolesRatFunc hθ
  have hu_norm : ‖u‖ = 1 := by
    rw [show u = Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) by dsimp only [u]; push_cast; ring_nf]
    exact Complex.norm_exp_I_mul_ofReal (-θ)
  have hnorm_one : ∀ q ∈ poleSet F, ‖q‖ = 1 := by
    intro q hq; rw [hpole] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact norm_one
    · rw [norm_neg, norm_one]
    · exact hu_norm
    · rw [norm_neg, hu_norm]
  have hmin_of_mem {p : ℂ} (hp : p ∈ poleSet F) : IsMinModulusPole F p :=
    isMinModulusPole_iff.mpr ⟨hp, fun q hq ↦ by rw [hnorm_one p hp, hnorm_one q hq]⟩
  have hw2_ne_one : Complex.exp (Complex.I * ↑θ) ^ 2 ≠ 1 :=
    exp_mul_I_pow_ne_one_of_irrational hθ (by omega)
  have hu2_ne_one : u ^ 2 ≠ 1 := fun hu2 ↦ hw2_ne_one <| by
    have hprod : (Complex.exp (Complex.I * ↑θ) * u) ^ 2 = 1 := by
      dsimp only [u]; rw [← Complex.exp_add]; simp
    rwa [mul_pow, hu2, mul_one] at hprod
  have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
  have hnodup : ([1, -1, u, -u] : List ℂ).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨?_, ?_, ?_, ⟨not_false, List.nodup_nil⟩⟩
    · rintro (h | h | h)
      · norm_num at h
      · exact hu2_ne_one (by rw [← h]; norm_num)
      · have hu1 : u = -1 := by linear_combination h
        exact hu2_ne_one (by rw [hu1]; norm_num)
    · rintro (h | h)
      · exact hu2_ne_one (by rw [← h]; norm_num)
      · have hu1 : u = 1 := neg_inj.mp h.symm
        exact hu2_ne_one (by rw [hu1]; norm_num)
    · intro hunu
      exact hu_ne (mul_left_cancel₀ (two_ne_zero' ℂ) (by linear_combination hunu))
  exact ⟨hnodup, hmin_of_mem (by rw [hpole]; simp), hmin_of_mem (by rw [hpole]; simp),
    hmin_of_mem (by rw [hpole]; simp), hmin_of_mem (by rw [hpole]; simp), hnorm_one⟩

/-- When `θ / π` is irrational, the ratio `1 / exp (-i * θ)` between the minimum-modulus poles `1`
and `exp (-i * θ)` of `irrationalPolesRatFunc θ` is not a root of unity. -/
theorem not_isOfFinOrder_one_div_exp_neg_I_mul {θ : ℝ} (hθ : Irrational (θ / Real.pi)) :
    ¬ IsOfFinOrder ((1 : ℂ) / Complex.exp (-Complex.I * ↑θ)) := by
  intro hfin
  obtain ⟨m, hm_pos, hm_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  rw [one_div, neg_mul, Complex.exp_neg, inv_inv] at hm_pow
  exact exp_mul_I_pow_ne_one_of_irrational hθ hm_pos hm_pow

/-- The minimum-modulus pole pairs `(1, -1)` and `(exp (-i * θ), -exp (-i * θ))` of
`irrationalPolesRatFunc θ` each have ratio `-1`, hence finite multiplicative order. -/
theorem irrationalPoles_root_of_unity_pairs (θ : ℝ) :
    IsOfFinOrder ((1 : ℂ) / (-1 : ℂ)) ∧
      IsOfFinOrder (Complex.exp (-Complex.I * ↑θ) / (-Complex.exp (-Complex.I * ↑θ))) := by
  have hneg1 : IsOfFinOrder (-1 : ℂ) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by omega, by norm_num⟩
  refine ⟨by simpa using hneg1, ?_⟩
  rw [div_neg, div_self (Complex.exp_ne_zero _)]
  exact hneg1

/-! ### 4. Concrete non-vacuity check on `θ = √2 * π` -/

/-- Non-vacuity witness at `θ = √2 * π`: `θ / π = √2` is irrational, so `irrationalPolesRatFunc θ`
simultaneously exhibits infinitely many zero coefficients, four distinct modulus-`1` poles, an
infinite-order ratio `1 / exp (-i * θ)`, and finite-order pairs `(1, -1)` and
`(exp (-i * θ), -exp (-i * θ))`. -/
theorem irrationalPoles_sqrt_two_witness :
    let θ : ℝ := √2 * Real.pi
    Irrational (θ / Real.pi) ∧
      {n : ℕ | irrationalPolesSeq θ n = 0}.Infinite ∧
      ((PowerSeries.mk (irrationalPolesSeq θ) : ℂ⟦X⟧) : ℂ⸨X⸩) =
        (irrationalPolesRatFunc θ : ℂ⸨X⸩) ∧
      ¬ IsOfFinOrder ((1 : ℂ) / Complex.exp (-Complex.I * ↑θ)) ∧
      IsOfFinOrder ((1 : ℂ) / (-1 : ℂ)) := by
  intro θ
  have hθ : Irrational (θ / Real.pi) := by
    rw [mul_div_cancel_right₀ (√2) Real.pi_ne_zero]
    exact irrational_sqrt_two
  exact ⟨hθ, infinite_zeroSet_irrationalPolesSeq θ, coe_mk_irrationalPolesSeq θ,
    not_isOfFinOrder_one_div_exp_neg_I_mul hθ, (irrationalPoles_root_of_unity_pairs θ).1⟩

end Papers.arxiv_2604_25151

end
