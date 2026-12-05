module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mélodie Andrieu, "Infinite Words with very
   Low Factor Complexity: an introduction to Combinatorics on Words", arXiv:2603.07816,
   https://arxiv.org/abs/2603.07816. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2603_07816.Defs

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Pisot Root and Brauer Irreducibility of the `d`-bonacci Polynomial

This module establishes the spectral and algebraic properties of the `d`-bonacci characteristic
polynomial `P_d(X) = X^d - ∑_{j < d} X^j ∈ ℤ[X]` for `d ≥ 2`: existence of the real Pisot root
`λ ∈ (1, 2)`, strict interiority `‖α‖ < 1` of every conjugate root `α ≠ λ` via Rouché's theorem
(`TauCeti.rouche_add`), Brauer irreducibility of `P_d(X)` over `ℤ` and `ℚ`, and rational
independence of `(λ^{-(j + 1)})_{j : Fin d}`, supporting the tightness proof of Tijdeman's theorem
(`th:Tijdeman`, Chapter 2, Section 4) in `arXiv:2603.07816`, under standard Lean axioms.

## Main declarations

* `dbonacciPoly`, `dbonacciPoly_def`, `dbonacciPoly_monic`, `natDegree_dbonacciPoly`,
  `coeff_zero_dbonacciPoly`, `aeval_dbonacciPoly`, `sub_one_mul_dbonacciPoly`,
  `sub_one_mul_aeval_dbonacciPoly`.
* `exists_dbonacciRoot`, `dbonacciRoot`, `one_lt_dbonacciRoot`, `dbonacciRoot_lt_two`,
  `aeval_dbonacciRoot`.
* `norm_lt_one_of_aeval_dbonacciPoly_eq_zero`, `aeval_complex_ofReal_int`,
  `aeval_derivative_dbonacciPoly_ne_zero`.
* `irreducible_dbonacciPoly`, `irreducible_dbonacciPoly_rat`,
  `areRationallyIndependent_dbonacciRoot_zpow`.

## Source correspondence

Corresponds to `Valpo_Lecture.tex` lines 1303–1315
(`arXiv:2603.07816`):
* Ch. 2 §4, Theorem `th:Tijdeman` (L1310–1312): Pisot and irreducibility ingredients for the
  `d`-bonacci Arnoux–Rauzy witness.

## Formalization Notes

None.
-/

public section

open Filter Metric Polynomial Set Topology

namespace Papers.arxiv_2603_07816

/-! ### 4. Pisot Root and Brauer Irreducibility via Rouché's Theorem -/

section PisotAndIrreducibility

/-- The `d`-bonacci characteristic polynomial `P_d(X) = X^d - ∑_{j < d} X^j ∈ ℤ[X]`. -/
noncomputable def dbonacciPoly (d : ℕ) : Polynomial ℤ :=
  Polynomial.X ^ d - ∑ j ∈ Finset.range d, Polynomial.X ^ j

/-- Definitional expansion of `dbonacciPoly`. -/
theorem dbonacciPoly_def (d : ℕ) :
    dbonacciPoly d = Polynomial.X ^ d - ∑ j ∈ Finset.range d, Polynomial.X ^ j := by rfl

private lemma coeff_finset_sum_poly {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Polynomial.coeff_add, ih]

/-- `dbonacciPoly d` is monic for every `d ≥ 1`. -/
theorem dbonacciPoly_monic (d : ℕ) (_hd : 1 ≤ d) : (dbonacciPoly d).Monic := by
  rw [dbonacciPoly_def]; refine (Polynomial.monic_X_pow d).sub_of_left ?_
  rw [Polynomial.degree_X_pow]
  refine (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr
    fun j hj ↦ ?_)
  rw [Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hj)

/-- `dbonacciPoly d` has degree `d` for every `d ≥ 1`. -/
theorem natDegree_dbonacciPoly (d : ℕ) (hd : 1 ≤ d) : (dbonacciPoly d).natDegree = d := by
  rw [dbonacciPoly_def]
  have hle : (∑ j ∈ Finset.range d, (Polynomial.X : Polynomial ℤ) ^ j).natDegree ≤ d - 1 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ by
      rw [Polynomial.natDegree_X_pow]; exact Nat.le_pred_of_lt (Finset.mem_range.mp hj)
  have hlt : (∑ j ∈ Finset.range d, (Polynomial.X : Polynomial ℤ) ^ j).natDegree <
      ((Polynomial.X : Polynomial ℤ) ^ d).natDegree := by
    rw [Polynomial.natDegree_X_pow]; omega
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

/-- The constant coefficient of `dbonacciPoly d` is `-1` for every `d ≥ 1`. -/
theorem coeff_zero_dbonacciPoly (d : ℕ) (hd : 1 ≤ d) : (dbonacciPoly d).coeff 0 = -1 := by
  rw [dbonacciPoly_def, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    ite_eq_right_iff.mpr (fun h0 ↦ by omega), coeff_finset_sum_poly, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj0
    rw [Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0.symm hj0)]
  · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0

/-- Evaluation of `dbonacciPoly d` at an element `x` of any commutative ring `R`. -/
theorem aeval_dbonacciPoly {R : Type*} [CommRing R] (d : ℕ) (x : R) :
    Polynomial.aeval x (dbonacciPoly d) = x ^ d - ∑ j ∈ Finset.range d, x ^ j := by
  simp [dbonacciPoly_def]

/-- Polynomial identity `(X - 1) * P_d(X) = X^(d + 1) - 2 * X^d + 1` in `ℤ[X]`. -/
theorem sub_one_mul_dbonacciPoly (d : ℕ) : (Polynomial.X - 1) * dbonacciPoly d =
    Polynomial.X ^ (d + 1) - 2 * Polynomial.X ^ d + 1 := by
  rw [dbonacciPoly_def, mul_sub,
    show (Polynomial.X - 1) * ∑ j ∈ Finset.range d, (Polynomial.X : Polynomial ℤ) ^ j =
      Polynomial.X ^ d - 1 by rw [mul_comm]; exact geom_sum_mul _ d, pow_succ]
  ring

/-- Ring evaluation of `(x - 1) * aeval x (dbonacciPoly d) = x^(d + 1) - 2 * x^d + 1`. -/
theorem sub_one_mul_aeval_dbonacciPoly {R : Type*} [CommRing R] (d : ℕ) (x : R) :
    (x - 1) * Polynomial.aeval x (dbonacciPoly d) = x ^ (d + 1) - 2 * x ^ d + 1 := by
  simpa [map_mul, map_sub, map_add, map_pow, map_one, map_ofNat] using
    congrArg (Polynomial.aeval x) (sub_one_mul_dbonacciPoly d)

/-- Existence of a real root of `dbonacciPoly d` in `(1, 2)` for `d ≥ 2`. -/
theorem exists_dbonacciRoot (d : ℕ) (hd : 2 ≤ d) :
    ∃ r : ℝ, 1 < r ∧ r < 2 ∧ Polynomial.aeval r (dbonacciPoly d) = 0 := by
  let f : ℝ → ℝ := fun x ↦ Polynomial.aeval x (dbonacciPoly d)
  have hc : ∀ n : ℕ, Continuous fun x : ℝ ↦ ∑ j ∈ Finset.range n, x ^ j := fun n ↦ by
    induction n with
    | zero => simpa using continuous_const
    | succ n ih => simp_rw [Finset.sum_range_succ]; exact ih.add (continuous_pow n)
  have hf_cont : ContinuousOn f (Set.Icc 1 2) := by
    rw [show f = fun x : ℝ ↦ x ^ d - ∑ j ∈ Finset.range d, x ^ j from funext (aeval_dbonacciPoly d)]
    exact ((continuous_pow d).sub (hc d)).continuousOn
  have hf1 : f 1 < 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    simp only [f, aeval_dbonacciPoly, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]; linarith
  have hf2 : 0 < f 2 := by
    have h := sub_one_mul_aeval_dbonacciPoly d (2 : ℝ)
    rw [pow_succ'] at h; dsimp only [f]; linarith
  obtain ⟨r, ⟨hr1, hr2⟩, hfr⟩ :=
    intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2) hf_cont ⟨hf1, hf2⟩
  exact ⟨r, hr1, hr2, hfr⟩

/-- The canonical real Pisot root `λ ∈ (1, 2)` of `dbonacciPoly d` for `d ≥ 2`. -/
noncomputable def dbonacciRoot (d : ℕ) (hd : 2 ≤ d) : ℝ := (exists_dbonacciRoot d hd).choose

/-- Lower bound `1 < dbonacciRoot d hd`. -/
theorem one_lt_dbonacciRoot (d : ℕ) (hd : 2 ≤ d) : 1 < dbonacciRoot d hd :=
  (exists_dbonacciRoot d hd).choose_spec.1

/-- Upper bound `dbonacciRoot d hd < 2`. -/
theorem dbonacciRoot_lt_two (d : ℕ) (hd : 2 ≤ d) : dbonacciRoot d hd < 2 :=
  (exists_dbonacciRoot d hd).choose_spec.2.1

/-- Root property `Polynomial.aeval (dbonacciRoot d hd) (dbonacciPoly d) = 0`. -/
theorem aeval_dbonacciRoot (d : ℕ) (hd : 2 ≤ d) :
    Polynomial.aeval (dbonacciRoot d hd) (dbonacciPoly d) = 0 :=
  (exists_dbonacciRoot d hd).choose_spec.2.2

/-- **Brauer's root-separation theorem** (via `TauCeti.rouche_add`): every complex root
`α ≠ dbonacciRoot d hd` of `dbonacciPoly d` lies strictly inside the open unit disc `‖α‖ < 1`. -/
theorem norm_lt_one_of_aeval_dbonacciPoly_eq_zero (d : ℕ) (hd : 2 ≤ d) {α : ℂ}
    (hα : Polynomial.aeval α (dbonacciPoly d) = 0) (hne : α ≠ (dbonacciRoot d hd : ℂ)) :
    ‖α‖ < 1 := by
  let lam : ℝ := dbonacciRoot d hd; have hlam1 : 1 < lam := one_lt_dbonacciRoot d hd
  have hlam_pos : 0 < lam := by linarith
  have hα0 : α ≠ 0 := by
    rintro rfl
    have hz : Polynomial.aeval (0 : ℂ) (dbonacciPoly d) = (-1 : ℂ) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero,
        coeff_zero_dbonacciPoly d (by omega)]; simp
    rw [hz] at hα; exact neg_ne_zero.mpr one_ne_zero hα
  let Q : ℂ → ℂ := fun z ↦ 1 - ∑ k ∈ Finset.range d, z ^ (k + 1)
  have hQ_inv : ∀ w : ℂ, w ≠ 0 →
      w ^ d * Q w⁻¹ = Polynomial.aeval w (dbonacciPoly d) := fun w hw ↦ by
    rw [aeval_dbonacciPoly]; simp only [Q, mul_sub, mul_one, Finset.mul_sum]
    congr 1; rw [← Finset.sum_range_reflect (fun j ↦ w ^ j) d]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have := Finset.mem_range.mp hk
    rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hw), ← pow_add]; congr 1; omega
  have hQ_mul : ∀ z : ℂ, (1 - z) * Q z = (-2 : ℂ) * z + (1 + z ^ (d + 1)) := fun z ↦ by
    have hgeom : (1 - z) * ∑ k ∈ Finset.range d, z ^ (k + 1) = z * (1 - z ^ d) := by
      have h1 : ∑ k ∈ Finset.range d, z ^ (k + 1) = z * ∑ k ∈ Finset.range d, z ^ k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']
      rw [h1, show (1 - z) * (z * ∑ k ∈ Finset.range d, z ^ k) =
          -(z * ((∑ k ∈ Finset.range d, z ^ k) * (z - 1))) by ring, geom_sum_mul]; ring
    dsimp only [Q]; rw [mul_sub, mul_one, hgeom, pow_succ']; ring
  have hQ_z : Q α⁻¹ = 0 :=
    (mul_eq_zero.mp ((hQ_inv α hα0).trans hα)).resolve_left (pow_ne_zero d hα0)
  have hQ_lam : Q ((lam : ℂ)⁻¹) = 0 := by
    have hlamC : Polynomial.aeval (lam : ℂ) (dbonacciPoly d) = 0 := by
      have h := aeval_dbonacciRoot d hd; rw [aeval_dbonacciPoly] at h ⊢; exact_mod_cast h
    exact (mul_eq_zero.mp ((hQ_inv (lam : ℂ) (Complex.ofReal_ne_zero.mpr hlam_pos.ne')).trans
      hlamC)).resolve_left (pow_ne_zero d (Complex.ofReal_ne_zero.mpr hlam_pos.ne'))
  by_contra hge; push Not at hge
  have hz_le : ‖α⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hge
  have hz_ne : α⁻¹ ≠ (lam : ℂ)⁻¹ := fun h ↦ hne (inv_injective h)
  rcases lt_or_eq_of_le hz_le with hz_lt | hz_eq
  · have hlam_inv_lt : ‖(lam : ℂ)⁻¹‖ < 1 := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]
      exact inv_lt_one_of_one_lt₀ hlam1
    have hR_ex : ∃ R : ℝ, max ‖α⁻¹‖ ‖(lam : ℂ)⁻¹‖ < R ∧ R < 1 ∧ 1 + R ^ (d + 1) < 2 * R := by
      let ψ : ℝ → ℝ := fun x ↦ 2 * x - 1 - x ^ (d + 1)
      have hderiv : HasDerivAt ψ (2 - ((d + 1 : ℕ) : ℝ)) 1 :=
        (((hasDerivAt_id (1 : ℝ)).const_mul (2 : ℝ)).sub_const 1 |>.sub
          (hasDerivAt_pow (d + 1) (1 : ℝ))).congr_deriv (by ring)
      have hneg : 2 - ((d + 1 : ℕ) : ℝ) < 0 := by
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        push_cast; linarith
      have hev := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).eventually (gt_mem_nhds hneg)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hball⟩ := hev
      let r := max ‖α⁻¹‖ ‖(lam : ℂ)⁻¹‖; have hr : r < 1 := max_lt hz_lt hlam_inv_lt
      let t : ℝ := -min (δ / 2) ((1 - r) / 2)
      have ht_neg : t < 0 := by linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr hr))]
      have hq : t⁻¹ * ψ (1 + t) < 0 := by
        have ht_mem : dist t 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_neg ht_neg]
          linarith [min_le_left (δ / 2) ((1 - r) / 2)]
        have hψ1 : ψ 1 = 0 := by dsimp only [ψ]; ring
        simpa [slope_def_module, hψ1, smul_eq_mul] using hball ht_mem ht_neg.ne
      have hψ_pos : 0 < ψ (1 + t) := by have := inv_lt_zero.mpr ht_neg; nlinarith
      have := min_le_right (δ / 2) ((1 - r) / 2)
      exact ⟨1 + t, by linarith, by linarith, by dsimp only [ψ] at hψ_pos; linarith⟩
    obtain ⟨R, hrR, _, hRineq⟩ := hR_ex
    have hzR : ‖α⁻¹‖ < R := (le_max_left _ _).trans_lt hrR
    have hlamR : ‖(lam : ℂ)⁻¹‖ < R := (le_max_right _ _).trans_lt hrR
    have hRpos : 0 < R := (norm_nonneg _).trans_lt hzR
    let f : ℂ → ℂ := fun w ↦ (-2 : ℂ) * w; let g : ℂ → ℂ := fun w ↦ 1 + w ^ (d + 1)
    let h : ℂ → ℂ := fun w ↦ f w + g w
    have hf_an : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) R) :=
      analyticOnNhd_const.mul analyticOnNhd_id
    have hg_an : AnalyticOnNhd ℂ g (closedBall (0 : ℂ) R) :=
      analyticOnNhd_const.add (analyticOnNhd_id.pow (d + 1))
    have hh_an : AnalyticOnNhd ℂ h (closedBall (0 : ℂ) R) := hf_an.add hg_an
    have hf_cnt : (∑ᶠ w ∈ ball (0 : ℂ) R, analyticOrderNatAt f w) = 1 := by
      have hRmem : (R : ℂ) ∈ closedBall (0 : ℂ) R := by
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hRpos.le]
      have hfR : f (R : ℂ) ≠ 0 := by
        dsimp only [f]; exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hRpos.ne')
      obtain ⟨Sf, hSf, hsf⟩ := hf_an.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum
        (a := (R : ℂ)) hRmem hfR
      have hSfeq : Sf = {0} := by
        ext w; rw [hSf, Finset.mem_singleton]
        exact ⟨fun ⟨_, hw0⟩ ↦ by simpa [f] using hw0,
          fun hw ↦ by subst hw; exact ⟨mem_ball_self hRpos, by simp [f]⟩⟩
      rw [hsf, hSfeq, Finset.sum_singleton]
      have hord : analyticOrderAt f 0 = 1 := by
        change analyticOrderAt ((fun _ : ℂ ↦ (-2 : ℂ)) * id) 0 = 1
        rw [analyticOrderAt_mul analyticAt_const analyticAt_id,
          analyticAt_const.analyticOrderAt_eq_zero.mpr (by norm_num), analyticOrderAt_id, zero_add]
      simp [analyticOrderNatAt, hord]
    have hrouche := TauCeti.rouche_add hf_an hg_an fun w hw ↦ by
      rw [mem_sphere_zero_iff_norm] at hw
      have h1 : ‖g w‖ ≤ 1 + R ^ (d + 1) :=
        (norm_add_le (1 : ℂ) (w ^ (d + 1))).trans_eq (by rw [norm_one, norm_pow, hw])
      have h2 : ‖f w‖ = 2 * R := by simp [f, hw]
      linarith
    rw [hf_cnt] at hrouche
    have h0_mem : (0 : ℂ) ∈ closedBall (0 : ℂ) R := mem_closedBall_self hRpos.le
    have hh0 : h 0 ≠ 0 := by simp [h, f, g]
    obtain ⟨S, hS, hsum⟩ := hh_an.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum h0_mem hh0
    have hcard_le : S.card ≤ 1 := by
      calc S.card = ∑ _w ∈ S, 1 := by simp
        _ ≤ ∑ w ∈ S, analyticOrderNatAt h w := Finset.sum_le_sum fun w hw ↦ by
            obtain ⟨hwb, hw0⟩ := (hS w).mp hw
            have htop : analyticOrderAt h w ≠ ⊤ :=
              hh_an.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall _ _).isPreconnected
                h0_mem (ball_subset_closedBall hwb)
                (by simp [(hh_an 0 h0_mem).analyticOrderAt_eq_zero.mpr hh0])
            have hne0 : analyticOrderAt h w ≠ 0 := fun h0 ↦
              ((hh_an w (ball_subset_closedBall hwb)).analyticOrderAt_eq_zero.mp h0) hw0
            have : analyticOrderNatAt h w ≠ 0 := by
              simp [analyticOrderNatAt, ENat.toNat_eq_zero, htop, hne0]
            omega
        _ = 1 := hsum.symm.trans hrouche.symm
    exact hz_ne (Finset.card_le_one.mp hcard_le _
      ((hS α⁻¹).mpr ⟨by simpa [mem_ball_zero_iff] using hzR,
        by dsimp only [h, f, g]; rw [← hQ_mul, hQ_z, mul_zero]⟩) _
      ((hS (lam : ℂ)⁻¹).mpr ⟨by simpa [mem_ball_zero_iff] using hlamR,
        by dsimp only [h, f, g]; rw [← hQ_mul, hQ_lam, mul_zero]⟩))
  · have hz1 : α⁻¹ ≠ 1 := fun h1 ↦ by
      have hQ1 : Q 1 = 1 - (d : ℂ) := by simp [Q]
      rw [h1, hQ1] at hQ_z
      have hd1 : d = 1 := by exact_mod_cast (sub_eq_zero.mp hQ_z).symm
      omega
    have heq : 1 + (α⁻¹) ^ (d + 1) = 2 * α⁻¹ := by
      have hm := hQ_mul α⁻¹; rw [hQ_z, mul_zero] at hm; linear_combination -hm
    set w : ℂ := (α⁻¹) ^ (d + 1)
    have hsq1 : w.re ^ 2 + w.im ^ 2 = 1 := by
      have := Complex.sq_norm w; rw [Complex.normSq_apply, norm_pow, hz_eq, one_pow] at this
      nlinarith
    have hsq2 : (1 + w.re) ^ 2 + w.im ^ 2 = 4 := by
      have h2 : ‖(1 : ℂ) + w‖ = 2 := by rw [heq, norm_mul, hz_eq, mul_one]; norm_num
      have := Complex.sq_norm ((1 : ℂ) + w); rw [Complex.normSq_apply, h2] at this
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add] at this
      nlinarith
    have hw1 : w = 1 := Complex.ext (by simp only [Complex.one_re]; nlinarith)
      (by simp only [Complex.one_im]; nlinarith)
    rw [hw1] at heq
    exact hz1 (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (by linear_combination -heq))

/-- Compatibility of `Polynomial.aeval` of an integer polynomial between `ℝ` and `ℂ`. -/
theorem aeval_complex_ofReal_int (p : Polynomial ℤ) (r : ℝ) :
    Polynomial.aeval (r : ℂ) p = ((Polynomial.aeval r p : ℝ) : ℂ) := by
  have h : Complex.ofRealHom.comp (algebraMap ℤ ℝ) = algebraMap ℤ ℂ := by ext; simp
  rw [Polynomial.aeval_def, Polynomial.aeval_def, ← h]
  exact (Polynomial.hom_eval₂ p (algebraMap ℤ ℝ) Complex.ofRealHom r).symm

/-- The derivative of `dbonacciPoly d` does not vanish at `dbonacciRoot d hd`. -/
theorem aeval_derivative_dbonacciPoly_ne_zero (d : ℕ) (hd : 2 ≤ d) :
    Polynomial.aeval (dbonacciRoot d hd) (dbonacciPoly d).derivative ≠ 0 := by
  let lam : ℝ := dbonacciRoot d hd
  have hlam_pos : 0 < lam := by linarith [one_lt_dbonacciRoot d hd]
  intro hder0
  have hH := congrArg Polynomial.derivative (sub_one_mul_dbonacciPoly d)
  rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_one, sub_zero, one_mul, Polynomial.derivative_add,
    Polynomial.derivative_sub, Polynomial.derivative_one, add_zero, Polynomial.derivative_mul,
    Polynomial.derivative_ofNat, zero_mul, zero_add, Polynomial.derivative_X_pow,
    Polynomial.derivative_X_pow] at hH
  have hHev := congrArg (Polynomial.aeval lam) hH
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_natCast,
    Polynomial.aeval_X, Nat.add_sub_cancel] at hHev
  rw [aeval_dbonacciRoot d hd, hder0, mul_zero, zero_add] at hHev
  have hpow : lam ^ d = lam * lam ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hlin : ((d + 1 : ℕ) : ℝ) * lam - 2 * (d : ℝ) = 0 :=
    (mul_eq_zero.mp (by rw [hpow] at hHev; linear_combination -hHev :
      lam ^ (d - 1) * (((d + 1 : ℕ) : ℝ) * lam - 2 * (d : ℝ)) = 0)).resolve_left
        (pow_ne_zero _ hlam_pos.ne')
  have hd1_pos : (0 : ℝ) < (d + 1 : ℕ) := by positivity
  have hlam_val : lam = (2 * (d : ℝ)) / ((d + 1 : ℕ) : ℝ) := by
    rw [eq_div_iff hd1_pos.ne']; linarith
  have hprod : lam ^ d * (2 - lam) = 1 := by
    have hroot := sub_one_mul_aeval_dbonacciPoly d lam
    rw [aeval_dbonacciRoot d hd, mul_zero, pow_succ] at hroot; linarith
  have h2sub : 2 - lam = 2 / ((d + 1 : ℕ) : ℝ) := by
    rw [hlam_val]; push_cast; field_simp [hd1_pos.ne']; ring
  rw [h2sub, hlam_val, div_pow, div_mul_div_comm, ← pow_succ,
    div_eq_one_iff_eq (pow_ne_zero _ hd1_pos.ne')] at hprod
  have hnat : (2 * d) ^ d * 2 = (d + 1) ^ (d + 1) := Nat.cast_injective (R := ℝ) (by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hprod)
  have hdvd : d ∣ (d + 1) ^ (d + 1) :=
    hnat ▸ dvd_mul_of_dvd_left (dvd_pow (dvd_mul_left d 2) (by omega)) 2
  have hcop : Nat.Coprime d ((d + 1) ^ (d + 1)) :=
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right d)).pow_right (d + 1)
  have : d ≤ 1 := Nat.le_of_dvd Nat.zero_lt_one
    (by have := Nat.dvd_gcd (dvd_refl d) hdvd; rwa [hcop.gcd_eq_one] at this)
  omega

/-- **Brauer's irreducibility theorem**: `dbonacciPoly d` is irreducible in `ℤ[X]` for `d ≥ 2`. -/
theorem irreducible_dbonacciPoly (d : ℕ) (hd : 2 ≤ d) : Irreducible (dbonacciPoly d) := by
  have hmon : (dbonacciPoly d).Monic := dbonacciPoly_monic d (by omega)
  refine ⟨?_, fun A B hAB ↦ ?_⟩
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [natDegree_dbonacciPoly d (by omega)] at this
    omega
  have hlead : A.leadingCoeff * B.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hAB, hmon.leadingCoeff]
  have hA_lc : IsUnit A.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨B.leadingCoeff, hlead⟩
  have hB_lc : IsUnit B.leadingCoeff :=
    isUnit_iff_exists_inv.mpr ⟨A.leadingCoeff, by rwa [mul_comm]⟩
  by_cases hA0 : A.natDegree = 0
  · left; rw [Polynomial.eq_C_of_natDegree_eq_zero hA0]
    exact Polynomial.isUnit_C.mpr (by simpa [Polynomial.leadingCoeff, hA0] using hA_lc)
  · by_cases hB0 : B.natDegree = 0
    · right; rw [Polynomial.eq_C_of_natDegree_eq_zero hB0]
      exact Polynomial.isUnit_C.mpr (by simpa [Polynomial.leadingCoeff, hB0] using hB_lc)
    · exfalso; let lam : ℝ := dbonacciRoot d hd
      have hprod_lt1 : ∀ s : Multiset ℂ, s ≠ 0 → (∀ z ∈ s, ‖z‖ < 1) → ‖s.prod‖ < 1 := by
        intro s; induction s using Multiset.induction_on with
        | empty => intro h; exact absurd rfl h
        | cons a t ih =>
          intro _ h1; rw [Multiset.prod_cons, norm_mul]
          have ha1 := h1 a (Multiset.mem_cons_self a t)
          by_cases ht : t = 0
          · simpa [ht] using ha1
          · have := ih ht fun z hz ↦ h1 z (Multiset.mem_cons_of_mem hz)
            have := norm_nonneg a; have := norm_nonneg t.prod; nlinarith
      have hcontra : ∀ (F G : Polynomial ℤ), dbonacciPoly d = F * G → F.natDegree ≠ 0 →
          IsUnit F.leadingCoeff → Polynomial.aeval (lam : ℂ) F ≠ 0 → False :=
        fun F G hFG hFdeg hFlc hFlam ↦ by
          let Fc : Polynomial ℂ := F.map (algebraMap ℤ ℂ)
          have hFc_deg : Fc.natDegree = F.natDegree :=
            Polynomial.natDegree_map_eq_of_injective Int.cast_injective F
          have hFc_lc : Fc.leadingCoeff = (F.leadingCoeff : ℂ) :=
            Polynomial.leadingCoeff_map_of_injective Int.cast_injective F
          have hF0_u : IsUnit (F.coeff 0) := isUnit_iff_exists_inv.mpr ⟨-G.coeff 0, by
            have : F.coeff 0 * G.coeff 0 = -1 := by
              rw [← Polynomial.mul_coeff_zero, ← hFG, coeff_zero_dbonacciPoly d (by omega)]
            linarith⟩
          have hnorm_u : ∀ u : ℤ, IsUnit u → ‖(u : ℂ)‖ = 1 := fun u hu ↦ by
            rcases Int.isUnit_iff.mp hu with rfl | rfl <;> simp
          have hsplits : Fc.Splits := IsAlgClosed.splits Fc
          have hcoeff := congrArg norm hsplits.coeff_zero_eq_leadingCoeff_mul_prod_roots
          have hFc_c0 : Fc.coeff 0 = (F.coeff 0 : ℂ) := by simp [Fc]
          rw [hFc_c0, hFc_lc, hnorm_u _ hF0_u, norm_mul, norm_mul, norm_pow, norm_neg, norm_one,
            one_pow, one_mul, hnorm_u _ hFlc, one_mul] at hcoeff
          have hlt1 : ‖Fc.roots.prod‖ < 1 :=
            hprod_lt1 Fc.roots (hsplits.roots_ne_zero (by omega)) fun r hr ↦ by
              have hFr : Polynomial.aeval r F = 0 := by
                have h0 := (Polynomial.mem_roots
                  (fun h0 ↦ hFdeg (by rw [h0] at hFc_deg; exact hFc_deg.symm))).mp hr
                rwa [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] at h0
              exact norm_lt_one_of_aeval_dbonacciPoly_eq_zero d hd
                (by rw [hFG, map_mul, hFr, zero_mul]) (fun heq ↦ hFlam (heq ▸ hFr))
          linarith
      by_cases hA_lam : Polynomial.aeval (lam : ℂ) A = 0
      · exact hcontra B A (hAB.trans (mul_comm A B)) hB0 hB_lc fun hB_lam ↦ by
          have hder := congrArg (fun p ↦ Polynomial.aeval (lam : ℂ) p.derivative) hAB
          rw [Polynomial.derivative_mul, map_add, map_mul, map_mul, hA_lam, hB_lam, mul_zero,
            zero_mul, add_zero, aeval_complex_ofReal_int, Complex.ofReal_eq_zero] at hder
          exact aeval_derivative_dbonacciPoly_ne_zero d hd hder
      · exact hcontra A B hAB hA0 hA_lc hA_lam

/-- `dbonacciPoly d` is irreducible over `ℚ` for every `d ≥ 2`. -/
theorem irreducible_dbonacciPoly_rat (d : ℕ) (hd : 2 ≤ d) :
    Irreducible ((dbonacciPoly d).map (Int.castRingHom ℚ)) :=
  (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (dbonacciPoly_monic d (by omega)).isPrimitive).mp (irreducible_dbonacciPoly d hd)

/-- Rational independence of `(λ^{-(j + 1)})_{j : Fin d}` for `λ = dbonacciRoot d hd`. -/
theorem areRationallyIndependent_dbonacciRoot_zpow (d : ℕ) (hd : 2 ≤ d) :
    AreRationallyIndependent (fun j : Fin d ↦ dbonacciRoot d hd ^ (-(j.1 + 1 : ℤ))) := by
  let lam : ℝ := dbonacciRoot d hd
  have hlam_pos : 0 < lam := by linarith [one_lt_dbonacciRoot d hd]
  let Pq : Polynomial ℚ := (dbonacciPoly d).map (Int.castRingHom ℚ)
  have hPq_irr : Irreducible Pq := irreducible_dbonacciPoly_rat d hd
  have hPq_deg : Pq.natDegree = d := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
      natDegree_dbonacciPoly d (by omega)]
  have hPq_root : Polynomial.aeval lam Pq = 0 := by
    have hcomp : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = algebraMap ℤ ℝ := by ext; simp
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.aeval_def]
    exact aeval_dbonacciRoot d hd
  rw [areRationallyIndependent_iff, Fintype.linearIndependent_iff]; intro c hc
  let q : Polynomial ℚ := ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (d - 1 - j.1)
  have hq_root : Polynomial.aeval lam q = 0 := by
    have hmul := congrArg (fun x : ℝ ↦ x * lam ^ (d : ℤ)) hc
    rw [zero_mul, Finset.sum_mul] at hmul; rw [← hmul]
    simp only [q, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
      Rat.smul_def, eq_ratCast]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ hlam_pos.ne']; congr 2; omega
  have hq_zero : q = 0 := by
    by_contra hq_ne
    have hq_deg : q.natDegree < d := by
      have hle : q.natDegree ≤ d - 1 :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
          (Polynomial.natDegree_mul_le).trans (by
            rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]; omega)
      omega
    have hg_unit : IsUnit (EuclideanDomain.gcd Pq q) := by
      obtain ⟨r, hr⟩ := EuclideanDomain.gcd_dvd_left Pq q
      rcases hPq_irr.isUnit_or_isUnit hr with hg | ⟨u, hu⟩
      · exact hg
      · have hP_dvd_g : Pq ∣ EuclideanDomain.gcd Pq q := ⟨↑u⁻¹, by
          calc EuclideanDomain.gcd Pq q = EuclideanDomain.gcd Pq q * (↑u * ↑u⁻¹) := by simp
            _ = (EuclideanDomain.gcd Pq q * r) * ↑u⁻¹ := by rw [← hu, mul_assoc]
            _ = Pq * ↑u⁻¹ := by rw [← hr]⟩
        have := Polynomial.natDegree_le_of_dvd
          (dvd_trans hP_dvd_g (EuclideanDomain.gcd_dvd_right Pq q)) hq_ne; omega
    have hgev : Polynomial.aeval lam (EuclideanDomain.gcd Pq q) = 0 := by
      rw [EuclideanDomain.gcd_eq_gcd_ab Pq q, map_add, map_mul, map_mul, hPq_root, hq_root,
        zero_mul, zero_mul, add_zero]
    obtain ⟨a, ha⟩ := Polynomial.isUnit_iff.mp hg_unit
    rw [← ha.2, Polynomial.aeval_C] at hgev
    exact ((map_ne_zero_iff (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective).mpr ha.1.ne_zero) hgev
  intro j
  have hcoeff := congrArg (fun p : Polynomial ℚ ↦ p.coeff (d - 1 - j.1)) hq_zero
  rw [Polynomial.coeff_zero, coeff_finset_sum_poly, Finset.sum_eq_single j] at hcoeff
  · simpa [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hcoeff
  · intro i _ hij; have hne : d - 1 - j.1 ≠ d - 1 - i.1 := fun h ↦ hij (Fin.ext (by omega))
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
  · intro hj; exact absurd (Finset.mem_univ j) hj

end PisotAndIrreducibility

end Papers.arxiv_2603_07816
